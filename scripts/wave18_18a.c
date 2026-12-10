/* Wave 18A: Exact-integer 1-to-1 mirror of the compressed Lean 11-slot corridor checker
 * `Collatz.Wave18.SeventyThreeCorridorAndDensity.scan73` / `shard73`, plus ablation benchmark
 * comparing against the naive Wave 17D 11-slot baseline.
 *
 * Caps for m = 73: <= (2, 3, 4, 5, 6, 7, 11) below (2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84).
 *
 * Four verified compressions over Wave 17D's naive 167.57M baseline:
 *   1. Tightened reciprocal-sum ceiling: n < 45,757,000,000 (vs 2^36 = 68,719,476,736),
 *      proved unconditionally from `seventy_three_valley_profile` + `individual_reciprocal_gap`.
 *   2. Exact O(1) multi-bit valley jump (`tryJumpP`): on valley arrival with updated dead
 *      threshold Z2, computes t = guessT(w+1, Z2), certifies 3^t * (w+1) <= 2^(t+1) * Z2,
 *      solves u + sh * j0 = 0 (mod 2^t) for odd sh via fast modular inverse mod 2^t, and
 *      either bulk-kills the entire class (j0 >= cnt) or jumps t+1 odd steps in O(1).
 *   3. Exact mod-3 minimal-valley filter (`soloMod3`): every minimal valley of a nontrivial
 *      Collatz cycle satisfies n % 12 in {7, 11} (in particular n % 3 != 0), killing 1/3
 *      of all solo leaves in O(1) without duplicating the upper 2-adic tree.
 *   4. Kernel-optimal solo threshold `SOLO_MAX = 4` (minimizing Lean kernel wall time).
 *
 * Usage:
 *   wave18_18a bench
 *   wave18_18a count LO HI MODE M c
 *     MODE: 0 = naive Wave 17D, 1 = compressed Wave 18A
 *   wave18_18a plan LO HI BUDGET [M c]
 *     Adaptive binary-split partition of odd residues in [LO, HI) for compressed Wave 18A.
 *
 * Exact unsigned __int128 arithmetic with explicit overflow guards; O(depth) memory.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static const u128 ONE = 1;
static const u64 RAW_FLOOR = 6174023680ULL;
static const u64 OLD_CEIL  = 68719476736ULL; /* 2^36 */
static const u64 NEW_CEIL  = 45757000000ULL; /* proved tight reciprocal-sum ceiling */

static const int FUEL = 200;
static const int SOLO_FUEL = 600;
static const u64 COMP_SMAX = 4;

static u64 g_nodes, g_solo_steps, g_solo_calls;
static u64 g_jumps, g_jump_kills, g_mod3_kills, g_kills_z, g_kills_drop, g_kills_slot, g_fails;
static u64 g_maxdepth, g_max_solo, g_max_t;

static void die(const char *msg) {
  fprintf(stderr, "wave18_18a: %s\n", msg);
  exit(2);
}

static void reset_stats(void) {
  g_nodes = g_solo_steps = g_solo_calls = 0;
  g_jumps = g_jump_kills = g_mod3_kills = 0;
  g_kills_z = g_kills_drop = g_kills_slot = g_fails = 0;
  g_maxdepth = g_max_solo = g_max_t = 0;
}

static unsigned band_mask_73(u128 w) {
  if (w <= 17179869183ULL) return 3;
  if (w <= 34359738367ULL) return 7;
  if (w <= 68719476735ULL) return 15;
  if (w <= 274877906943ULL) return 31;
  if (w <= 4398046511103ULL) return 63;
  if (w <= 562949953421311ULL) return 127;
  if (w < (ONE << 84)) return 2047;
  return 0;
}

static u128 z_of_73(unsigned R) {
  if (R % 4 != 0) return 0;
  if (R % 8 != 0) return ONE << 34;
  if (R % 16 != 0) return ONE << 35;
  if (R % 32 != 0) return ONE << 36;
  if (R % 64 != 0) return ONE << 38;
  if (R % 128 != 0) return ONE << 42;
  if (R % 2048 != 0) return ONE << 49;
  return ONE << 84;
}

static unsigned take_73(unsigned R, unsigned M) {
  unsigned av = R & M, top = 1;
  while ((top << 1) <= av) top <<= 1;
  return R - top;
}

static u64 nat_log2(u128 x) {
  if (x <= 1) return 0;
  if (x >> 64) return 64 + (63 - (u64)__builtin_clzll((u64)(x >> 64)));
  return 63 - (u64)__builtin_clzll((u64)x);
}

static u128 nat_pow3(u64 t) {
  u128 r = 1;
  for (u64 i = 0; i < t; i++) r *= 3;
  return r;
}

/* Exact mirror of Lean `invPow2Fast` */
static u64 inv_pow2_fast(u64 u, u64 p2, u64 t) {
  if (t <= 3) return u;
  u64 inv = u;
  for (int i = 0; i < 3; i++) {
    u128 ui = ((u128)u * (u128)inv) % (u128)p2;
    u128 term = ((u128)p2 + 2 - ui);
    inv = (u64)(((u128)inv * term) % (u128)p2);
  }
  return inv;
}

/* Exact mirror of Lean `guessT` */
static u64 guess_t(u128 w1, u128 Z) {
  u128 q = (2 * Z) / w1;
  if (q <= 1) {
    return (3 * w1 <= 4 * Z) ? 1 : 0;
  }
  u64 t = (nat_log2(q) * 17) / 10;
  if (t > 28) t = 28; /* keep 3^(t+1) and 2^(t+1) well inside u128 */
  return t;
}

static int solo73(u128 a, u128 b, int prev, unsigned R, u128 Z, int use_mod3) {
  g_solo_calls++;
  if (use_mod3 && (a % 3 == 0)) { g_mod3_kills++; return 1; }
  for (int fuel = SOLO_FUEL; fuel > 0; fuel--) {
    g_solo_steps++;
    if ((u64)(SOLO_FUEL - fuel) > g_max_solo) g_max_solo = SOLO_FUEL - fuel;
    if (b >> 120) die("overflow guard hit in solo73");
    if ((b & 1) == 0) {
      b >>= 1;
      if (b < Z) { g_kills_z++; return 1; }
      if (b < a) { g_kills_drop++; return 1; }
      prev = 0;
      continue;
    }
    if (!prev) {
      unsigned M = band_mask_73(b);
      if ((R & M) == 0) {
        if (M != 0) { g_kills_slot++; return 1; }
        g_fails++;
        return 0;
      }
      R = take_73(R, M);
      Z = z_of_73(R);
    }
    b = (3 * b + 1) >> 1;
    prev = 1;
  }
  g_fails++;
  return 0;
}

static int node73(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z,
                  int fuel, int use_jump, int use_mod3, u64 smax);

static int up73(u128 a, u128 m, u128 b, u128 sh, u64 cnt, unsigned R, u128 Z,
                int fuel, int use_jump, int use_mod3, u64 smax) {
  return node73(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R, Z, fuel, use_jump, use_mod3, smax);
}

static int step73(u128 a, u128 m, u128 b, u128 sh, u64 cnt, int prev, unsigned R, u128 Z,
                  int fuel, int use_jump, int use_mod3, u64 smax) {
  if (b >> 120 || m >> 80 || sh >> 80) die("overflow guard hit in step73");
  if ((b & 1) == 0) {
    u128 b2 = b >> 1, w = b2 + sh * (cnt - 1);
    if (w < Z) { g_kills_z++; return 1; }
    int drop = (sh <= m) ? (b2 < a) : (w < a + m * (cnt - 1));
    if (drop) { g_kills_drop++; return 1; }
    return node73(a, m, b2, sh, cnt, 0, R, Z, fuel, use_jump, use_mod3, smax);
  }
  if (prev) return up73(a, m, b, sh, cnt, R, Z, fuel, use_jump, use_mod3, smax);
  u128 w = b + 2 * sh * (cnt - 1);
  unsigned M = band_mask_73(w);
  if ((R & M) == 0) {
    if (M != 0) { g_kills_slot++; return 1; }
    g_fails++;
    return 0;
  }
  unsigned R2 = take_73(R, M);
  u128 Z2 = z_of_73(R2);
  if (use_jump) {
    u128 w1 = w + 1;
    u64 t = guess_t(w1, Z2);
    if (t > 0 && (sh & 1) == 1) {
      u128 p2 = ONE << t;
      u128 p3 = nat_pow3(t);
      if (p3 * w1 <= 2 * p2 * Z2) {
        u128 u = (b + 1) >> 1;
        u64 sh_mod = (u64)(sh % p2);
        u64 inv = inv_pow2_fast(sh_mod, (u64)p2, t);
        u64 j0 = (u64)((p2 - ((u * inv) % p2)) % p2);
        if ((u + sh * j0) % p2 == 0) {
          g_jumps++;
          if (t > g_max_t) g_max_t = t;
          if (cnt <= j0) { g_jump_kills++; return 1; }
          u128 p3n = 3 * p3;
          u128 b_start = b + 2 * sh * j0;
          u128 b_new = ((b_start + 1) / (2 * p2)) * p3n - 1;
          u64 cnt_new = (u64)((cnt - 1 - j0) / (u64)p2 + 1);
          return node73(a + m * j0, m * p2, b_new, sh * p3n, cnt_new, 1, R2, Z2,
                        fuel, use_jump, use_mod3, smax);
        }
      }
    }
  }
  return up73(a, m, b, sh, cnt, R2, Z2, fuel, use_jump, use_mod3, smax);
}

static int node73(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z,
                  int fuel, int use_jump, int use_mod3, u64 smax) {
  if (fuel == 0) { g_fails++; return 0; }
  g_nodes++;
  if ((u64)(FUEL - fuel) > g_maxdepth) g_maxdepth = FUEL - fuel;
  if (cnt <= smax) {
    for (u64 j = cnt; j-- > 0;)
      if (!solo73(a + m * j, b + s * j, prev, R, Z, use_mod3)) return 0;
    return 1;
  }
  if (s & 1)
    return step73(a, 2 * m, b, s, (cnt + 1) / 2, prev, R, Z, fuel - 1, use_jump, use_mod3, smax) &&
           step73(a + m, 2 * m, b + s, s, cnt / 2, prev, R, Z, fuel - 1, use_jump, use_mod3, smax);
  return step73(a, m, b, s / 2, cnt, prev, R, Z, fuel - 1, use_jump, use_mod3, smax);
}

static u64 last_nodes, last_solo;
static int class_ok(u64 LO, u64 HI, u64 M, u64 c, int use_jump, int use_mod3, u64 smax, u64 *used) {
  u64 before = g_nodes, solo_before = g_solo_steps;
  u64 lo = (LO + (M - 1) - c) / M;
  u64 hi = (HI + (M - 1) - c) / M;
  u128 a = (u128)c + (u128)M * lo;
  u64 cnt = hi > lo ? hi - lo : 0;
  int ok = node73(a, M, a, M, cnt, 0, 2047, 0, FUEL, use_jump, use_mod3, smax);
  last_nodes = g_nodes - before;
  last_solo = g_solo_steps - solo_before;
  *used = last_nodes + last_solo / 2;
  return ok;
}

static u64 plan_leaves, plan_cost, plan_bad, plan_worst;
static void plan(u64 LO, u64 HI, u64 M, u64 c, u64 budget) {
  u64 used;
  int ok = class_ok(LO, HI, M, c, 1, 1, COMP_SMAX, &used);
  if (used <= budget || M >= (1ULL << 40)) {
    printf("%llu %llu %llu %d %llu %llu\n", (unsigned long long)M, (unsigned long long)c,
           (unsigned long long)used, ok, (unsigned long long)last_nodes,
           (unsigned long long)last_solo);
    plan_leaves++;
    plan_cost += used;
    if (used > plan_worst) plan_worst = used;
    if (!ok) plan_bad++;
    return;
  }
  plan(LO, HI, 2 * M, c, budget);
  plan(LO, HI, 2 * M, c + M, budget);
}

static double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void run_bench_row(const char *label, u64 LO, u64 HI, int use_jump, int use_mod3, u64 smax) {
  reset_stats();
  double t0 = now_sec();
  u64 used;
  int ok = class_ok(LO, HI, 2, 1, use_jump, use_mod3, smax, &used);
  double dt = now_sec() - t0;
  printf("%-44s ok=%d cost=%9llu (nodes=%8llu solo=%9llu) j=%7llu(k=%7llu,t<=%2llu) m3=%7llu depth=%2llu solo_max=%2llu fails=%llu time=%.3fs\n",
         label, ok, (unsigned long long)used, (unsigned long long)g_nodes,
         (unsigned long long)g_solo_steps, (unsigned long long)g_jumps,
         (unsigned long long)g_jump_kills, (unsigned long long)g_max_t,
         (unsigned long long)g_mod3_kills, (unsigned long long)g_maxdepth,
         (unsigned long long)g_max_solo, (unsigned long long)g_fails, dt);
}

int main(int argc, char **argv) {
  if (argc < 2) die("usage: wave18_18a bench | count LO HI MODE M c | plan LO HI BUDGET [M c]");
  if (strcmp(argv[1], "bench") == 0) {
    run_bench_row("0. Wave 17D naive [6.17B, 2^36)", RAW_FLOOR, OLD_CEIL, 0, 0, 1);
    run_bench_row("1. + Tight ceiling [6.17B, 45.757B)", RAW_FLOOR, NEW_CEIL, 0, 0, 1);
    run_bench_row("2. + Leaf mod-3 filter (smax=1)", RAW_FLOOR, NEW_CEIL, 0, 1, 1);
    run_bench_row("3. + O(1) Valley Jump (smax=1)", RAW_FLOOR, NEW_CEIL, 1, 1, 1);
    run_bench_row("4. + smax=4 (Wave 18A Lean checker!)", RAW_FLOOR, NEW_CEIL, 1, 1, 4);
    run_bench_row("5. Wave 18A checker on full [6.17B, 2^36)", RAW_FLOOR, OLD_CEIL, 1, 1, 4);
    run_bench_row("6. Wave 18A in-file [6.17B, 6.50B)", RAW_FLOOR, 6500000000ULL, 1, 1, 4);
    run_bench_row("7. Wave 18A in-file [6.17B, 6.60B)", RAW_FLOOR, 6600000000ULL, 1, 1, 4);
    run_bench_row("8. Wave 18A in-file [6.17B, 6.75B)", RAW_FLOOR, 6750000000ULL, 1, 1, 4);
    run_bench_row("9. Wave 18A in-file [6.17B, 7.00B)", RAW_FLOOR, 7000000000ULL, 1, 1, 4);
    run_bench_row("10. Wave 18A residual [6.60B, 45.757B)", 6600000000ULL, NEW_CEIL, 1, 1, 4);
    run_bench_row("11. Wave 18A residual [6.75B, 45.757B)", 6750000000ULL, NEW_CEIL, 1, 1, 4);
    return 0;
  }
  if (strcmp(argv[1], "count") == 0) {
    if (argc < 7) die("count LO HI MODE M c");
    u64 LO = strtoull(argv[2], 0, 10), HI = strtoull(argv[3], 0, 10);
    int mode = atoi(argv[4]);
    u64 M = strtoull(argv[5], 0, 10), c = strtoull(argv[6], 0, 10);
    reset_stats();
    u64 used;
    int ok = class_ok(LO, HI, M, c, mode, mode, mode ? COMP_SMAX : 1, &used);
    printf("LO=%llu HI=%llu mode=%d M=%llu c=%llu ok=%d cost=%llu nodes=%llu solo_steps=%llu jumps=%llu jump_kills=%llu mod3_kills=%llu maxdepth=%llu max_solo=%llu fails=%llu\n",
           (unsigned long long)LO, (unsigned long long)HI, mode,
           (unsigned long long)M, (unsigned long long)c, ok,
           (unsigned long long)used, (unsigned long long)g_nodes,
           (unsigned long long)g_solo_steps, (unsigned long long)g_jumps,
           (unsigned long long)g_jump_kills, (unsigned long long)g_mod3_kills,
           (unsigned long long)g_maxdepth, (unsigned long long)g_max_solo,
           (unsigned long long)g_fails);
    return ok ? 0 : 1;
  }
  if (strcmp(argv[1], "plan") == 0) {
    if (argc < 5) die("plan LO HI BUDGET [M c]");
    u64 LO = strtoull(argv[2], 0, 10), HI = strtoull(argv[3], 0, 10);
    u64 budget = strtoull(argv[4], 0, 10);
    u64 M = argc >= 7 ? strtoull(argv[5], 0, 10) : 2;
    u64 c = argc >= 7 ? strtoull(argv[6], 0, 10) : 1;
    reset_stats();
    plan_leaves = plan_cost = plan_bad = plan_worst = 0;
    plan(LO, HI, M, c, budget);
    fprintf(stderr, "plan [%llu,%llu) mod %llu=%llu budget=%llu: leaves=%llu cost=%llu worst=%llu bad=%llu maxdepth=%llu max_solo=%llu\n",
            (unsigned long long)LO, (unsigned long long)HI, (unsigned long long)M,
            (unsigned long long)c, (unsigned long long)budget,
            (unsigned long long)plan_leaves, (unsigned long long)plan_cost,
            (unsigned long long)plan_worst, (unsigned long long)plan_bad,
            (unsigned long long)g_maxdepth, (unsigned long long)g_max_solo);
    return plan_bad ? 1 : 0;
  }
  die("unknown subcommand");
  return 1;
}
