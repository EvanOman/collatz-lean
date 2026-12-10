/* Wave 16A: exact-integer mirror of the Lean corridor checker `Collatz.Wave16A.scan`.
 *
 * A class is the set of candidate minimal valleys n = a + m*j, j < cnt, together with the
 * current shortcut-trajectory value x = b + s*j, a phase bit (prev = 1: odd run of a
 * circuit, prev = 0: even run), the mask R of free valley slots and the dead threshold Z.
 * A class with a single member is finished by `solo`, the plain trajectory of that member.
 * The checker returns 1 when every member of the class violates the Wave 14A corridor
 * (a later valley below n, or more valleys below a threshold than the profile allows).
 *
 * Usage:  wave16_16a count LO HI KBITS [v]
 *   Checks all odd residue classes c mod 2^KBITS of n in [LO, HI) and prints node counts.
 *         wave16_16a plan LO HI BUDGET [M c]
 *   Prints an adaptive partition "M c cost ok class_nodes solo_steps" of the odd n in
 *   [LO, HI) into residue classes c mod M of cost at most BUDGET (the leaves of the Lean
 *   file); the cost of a class is class_nodes + solo_steps / 2.
 * Exact arithmetic only (unsigned __int128 with explicit overflow guards); memory O(depth).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static const u128 ONE = 1;
static u64 nodes, steps, solo_steps, solo_members, arrivals;
static u64 kills_z, kills_drop, kills_slot, fails;
static u64 maxdepth, max_solo;
static int FUEL = 200, SOLO_FUEL = 600;
static const u64 SOLO_MAX = 1; /* classes of at most this many members go to `solo` */

static void die(const char *msg) {
  fprintf(stderr, "wave16_16a: %s\n", msg);
  exit(2);
}

/* slots 0..5 have lower bounds 0, 2^34, 2^35, 2^36, 2^38, 2^42; slots 6..9 have 2^49 */
static unsigned band_mask(u128 w) {
  if (w < (ONE << 34)) return 1;
  if (w < (ONE << 35)) return 3;
  if (w < (ONE << 36)) return 7;
  if (w < (ONE << 38)) return 15;
  if (w < (ONE << 42)) return 31;
  if (w < (ONE << 49)) return 63;
  if (w < (ONE << 84)) return 1023;
  return 0;
}

static u128 z_of(unsigned R) {
  if (R & 1) return 0;
  if (R & 2) return ONE << 34;
  if (R & 4) return ONE << 35;
  if (R & 8) return ONE << 36;
  if (R & 16) return ONE << 38;
  if (R & 32) return ONE << 42;
  if (R & 960) return ONE << 49;
  return ONE << 84;
}

static unsigned take(unsigned R, unsigned M) {
  unsigned av = R & M, top = 1;
  while ((top << 1) <= av) top <<= 1;
  return R - top;
}

/* `solo`: the shortcut trajectory of the single candidate a, current value b. */
static int solo(u128 a, u128 b, int prev, unsigned R, u128 Z) {
  solo_members++;
  for (int fuel = SOLO_FUEL; fuel > 0; fuel--) {
    solo_steps++;
    if ((u64)(SOLO_FUEL - fuel) > max_solo) max_solo = SOLO_FUEL - fuel;
    if (b >> 120) die("overflow guard hit");
    if ((b & 1) == 0) {
      b >>= 1;
      if (b < Z) { kills_z++; return 1; }
      if (b < a) { kills_drop++; return 1; }
      prev = 0;
      continue;
    }
    if (!prev) {
      arrivals++;
      unsigned M = band_mask(b);
      if ((R & M) == 0) {
        if (M != 0) { kills_slot++; return 1; }
        fails++;
        return 0;
      }
      R = take(R, M);
      Z = z_of(R);
    }
    b = (3 * b + 1) >> 1;
    prev = 1;
  }
  fails++;
  return 0;
}

static int node(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z,
                int fuel);

/* the members are a + m*j with values b + 2*sh*j, j < cnt, cnt >= 1 */
static int step(u128 a, u128 m, u128 b, u128 sh, u64 cnt, int prev, unsigned R, u128 Z,
                int fuel) {
  steps++;
  /* cnt < 2^36 (checked in main), so every product below stays under 2^116 */
  if (b >> 120 || m >> 80 || sh >> 80) die("overflow guard hit");
  if ((b & 1) == 0) {
    u128 b2 = b >> 1, w = b2 + sh * (cnt - 1);
    if (w < Z) { kills_z++; return 1; }
    int drop = (sh <= m) ? (b2 < a) : (w < a + m * (cnt - 1));
    if (drop) { kills_drop++; return 1; }
    return node(a, m, b2, sh, cnt, 0, R, Z, fuel);
  }
  if (prev) return node(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R, Z, fuel);
  arrivals++;
  unsigned M = band_mask(b + 2 * sh * (cnt - 1));
  if ((R & M) == 0) {
    if (M != 0) { kills_slot++; return 1; }
    fails++;
    return 0;
  }
  unsigned R2 = take(R, M);
  return node(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R2, z_of(R2), fuel);
}

static int node(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z,
                int fuel) {
  if (fuel == 0) { fails++; return 0; }
  nodes++;
  if ((u64)(FUEL - fuel) > maxdepth) maxdepth = FUEL - fuel;
  if (cnt <= SOLO_MAX) {
    /* few members: follow each one separately, last member first (as the Lean checker) */
    for (u64 j = cnt; j-- > 0;)
      if (!solo(a + m * j, b + s * j, prev, R, Z)) return 0;
    return 1;
  }
  if (s & 1)
    return step(a, 2 * m, b, s, (cnt + 1) / 2, prev, R, Z, fuel - 1) &&
           step(a + m, 2 * m, b + s, s, cnt / 2, prev, R, Z, fuel - 1);
  return step(a, m, b, s / 2, cnt, prev, R, Z, fuel - 1);
}

static u64 last_nodes, last_solo;
static int class_ok(u64 LO, u64 HI, u64 M, u64 c, u64 *used) {
  u64 before = nodes;
  u64 lo = (LO + (M - 1) - c) / M, hi = (HI + (M - 1) - c) / M;
  u64 solo_before = solo_steps;
  u128 a = (u128)c + (u128)M * lo;
  int ok = node(a, M, a, M, hi > lo ? hi - lo : 0, 0, 1023, 0, FUEL);
  /* cost unit: one class node, or two single-candidate steps (kernel time ratio) */
  last_nodes = nodes - before;
  last_solo = solo_steps - solo_before;
  *used = last_nodes + last_solo / 2;
  return ok;
}

/* Adaptive partition of the odd residues into classes of at most `budget` checker nodes. */
static u64 plan_leaves, plan_nodes, plan_bad, plan_worst;
static void plan(u64 LO, u64 HI, u64 M, u64 c, u64 budget) {
  u64 used;
  int ok = class_ok(LO, HI, M, c, &used);
  if (used <= budget || M >= (1ULL << 40)) {
    printf("%llu %llu %llu %d %llu %llu\n", (unsigned long long)M, (unsigned long long)c,
           (unsigned long long)used, ok, (unsigned long long)last_nodes,
           (unsigned long long)last_solo);
    plan_leaves++;
    plan_nodes += used;
    if (used > plan_worst) plan_worst = used;
    if (!ok) plan_bad++;
    return;
  }
  plan(LO, HI, 2 * M, c, budget);
  plan(LO, HI, 2 * M, c + M, budget);
}

int main(int argc, char **argv) {
  if (argc >= 4 && strtoull(argv[3], 0, 10) >> 36) die("HI must be below 2^36");
  if (argc >= 5 && argv[1][0] == 'p') {
    u64 LO = strtoull(argv[2], 0, 10), HI = strtoull(argv[3], 0, 10);
    u64 budget = strtoull(argv[4], 0, 10);
    u64 M0 = argc > 6 ? strtoull(argv[5], 0, 10) : 2;
    u64 c0 = argc > 6 ? strtoull(argv[6], 0, 10) : 1;
    plan(LO, HI, M0, c0, budget);
    fprintf(stderr, "plan [%llu, %llu) budget %llu: leaves=%llu cost=%llu worst=%llu "
                    "failed=%llu maxdepth=%llu max_solo=%llu\n",
            (unsigned long long)LO, (unsigned long long)HI, (unsigned long long)budget,
            (unsigned long long)plan_leaves, (unsigned long long)plan_nodes,
            (unsigned long long)plan_worst, (unsigned long long)plan_bad,
            (unsigned long long)maxdepth, (unsigned long long)max_solo);
    return plan_bad ? 1 : 0;
  }
  if (argc < 5 || argv[1][0] != 'c')
    die("usage: wave16_16a count LO HI KBITS [v] | wave16_16a plan LO HI BUDGET [M c]");
  u64 LO = strtoull(argv[2], 0, 10), HI = strtoull(argv[3], 0, 10);
  int k = atoi(argv[4]);
  u64 P = 1ULL << k, bad = 0, worst = 0, worst_c = 0, total = 0;
  for (u64 c = 1; c < P; c += 2) {
    u64 used;
    int ok = class_ok(LO, HI, P, c, &used);
    total += used;
    if (used > worst) { worst = used; worst_c = c; }
    if (!ok) bad++;
    if (argc > 5)
      printf("%llu %llu %d %llu %llu\n", (unsigned long long)c, (unsigned long long)used, ok,
             (unsigned long long)last_nodes, (unsigned long long)last_solo);
  }
  printf("window [%llu, %llu) classes mod 2^%d: class_nodes=%llu class_steps=%llu "
         "solo_steps=%llu solo_members=%llu arrivals=%llu "
         "kills(z/drop/slot)=%llu/%llu/%llu maxdepth=%llu "
         "max_solo=%llu worst_class=%llu(cost %llu) total_cost=%llu failed_classes=%llu "
         "fails=%llu\n",
         (unsigned long long)LO, (unsigned long long)HI, k, (unsigned long long)nodes,
         (unsigned long long)steps, (unsigned long long)solo_steps,
         (unsigned long long)solo_members, (unsigned long long)arrivals,
         (unsigned long long)kills_z,
         (unsigned long long)kills_drop, (unsigned long long)kills_slot,
         (unsigned long long)maxdepth, (unsigned long long)max_solo,
         (unsigned long long)worst_c, (unsigned long long)worst, (unsigned long long)total,
         (unsigned long long)bad, (unsigned long long)fails);
  return bad ? 1 : 0;
}
