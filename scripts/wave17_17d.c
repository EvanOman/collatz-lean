/* Wave 17D: exact-integer analyzers for:
 *   1. `count` / `plan`: pure minimal-valley drop-checker (`dropScan`)
 *   2. `corridor73`: 11-slot Wave-18 corridor cost estimator for m = 73 circuits
 *      (valley caps <= (2, 3, 4, 5, 6, 7, 11) below (2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84),
 *      minimal valley in [6,174,023,680, 2^36)).
 *
 * Exact arithmetic only (unsigned __int128 with explicit overflow guards); memory O(depth).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static const u128 ONE = 1;
static u64 nodes, steps, solo_steps, solo_members, kills_drop, kills_z, kills_slot, fails;
static u64 maxdepth, max_solo;
static int FUEL = 200, SOLO_FUEL = 600;
static const u64 SOLO_MAX = 1;

static void die(const char *msg) {
  fprintf(stderr, "wave17_17d: %s\n", msg);
  exit(2);
}

/* --- Mode 1: Pure drop-checker --- */

static int drop_solo(u128 a, u128 b) {
  solo_members++;
  for (int fuel = SOLO_FUEL; fuel > 0; fuel--) {
    solo_steps++;
    if ((u64)(SOLO_FUEL - fuel) > max_solo) max_solo = SOLO_FUEL - fuel;
    if (b >> 120) die("overflow guard hit in drop_solo");
    if ((b & 1) == 0) {
      b >>= 1;
      if (b < a) { kills_drop++; return 1; }
    } else {
      b = (3 * b + 1) >> 1;
    }
  }
  fails++;
  return 0;
}

static int drop_node(u128 a, u128 m, u128 b, u128 s, u64 cnt, int fuel);

static int drop_step(u128 a, u128 m, u128 b, u128 sh, u64 cnt, int fuel) {
  steps++;
  if (b >> 120 || m >> 80 || sh >> 80) die("overflow guard hit in drop_step");
  if ((b & 1) == 0) {
    u128 b2 = b >> 1;
    int drop = (sh <= m) ? (b2 < a) : (b2 + sh * (cnt - 1) < a + m * (cnt - 1));
    if (drop) { kills_drop++; return 1; }
    return drop_node(a, m, b2, sh, cnt, fuel);
  }
  return drop_node(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, fuel);
}

static int drop_node(u128 a, u128 m, u128 b, u128 s, u64 cnt, int fuel) {
  if (fuel == 0) { fails++; return 0; }
  nodes++;
  if ((u64)(FUEL - fuel) > maxdepth) maxdepth = FUEL - fuel;
  if (cnt <= SOLO_MAX) {
    for (u64 j = cnt; j-- > 0;)
      if (!drop_solo(a + m * j, b + s * j)) return 0;
    return 1;
  }
  if (s & 1)
    return drop_step(a, 2 * m, b, s, (cnt + 1) / 2, fuel - 1) &&
           drop_step(a + m, 2 * m, b + s, s, cnt / 2, fuel - 1);
  return drop_step(a, m, b, s / 2, cnt, fuel - 1);
}

/* --- Mode 2: 11-slot m = 73 corridor checker ---
 * Caps: <= (2, 3, 4, 5, 6, 7, 11) below (2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84).
 * Sorted 11 slots have lower bounds:
 *   slot 0: 0
 *   slot 1: 0
 *   slot 2: 2^34
 *   slot 3: 2^35
 *   slot 4: 2^36
 *   slot 5: 2^38
 *   slot 6: 2^42
 *   slots 7..10: 2^49
 */

static unsigned band_mask_73(u128 w) {
  if (w < (ONE << 34)) return 3;     /* bits 0..1 */
  if (w < (ONE << 35)) return 7;     /* bits 0..2 */
  if (w < (ONE << 36)) return 15;    /* bits 0..3 */
  if (w < (ONE << 38)) return 31;    /* bits 0..4 */
  if (w < (ONE << 42)) return 63;    /* bits 0..5 */
  if (w < (ONE << 49)) return 127;   /* bits 0..6 */
  if (w < (ONE << 84)) return 2047;  /* bits 0..10 */
  return 0;
}

static u128 z_of_73(unsigned R) {
  if (R & 3) return 0;
  if (R & 4) return ONE << 34;
  if (R & 8) return ONE << 35;
  if (R & 16) return ONE << 36;
  if (R & 32) return ONE << 38;
  if (R & 64) return ONE << 42;
  if (R & 1920) return ONE << 49;
  return ONE << 84;
}

static unsigned take_slot(unsigned R, unsigned M) {
  unsigned av = R & M, top = 1;
  while ((top << 1) <= av) top <<= 1;
  return R - top;
}

static int solo73(u128 a, u128 b, int prev, unsigned R, u128 Z) {
  solo_members++;
  for (int fuel = SOLO_FUEL; fuel > 0; fuel--) {
    solo_steps++;
    if ((u64)(SOLO_FUEL - fuel) > max_solo) max_solo = SOLO_FUEL - fuel;
    if (b >> 120) die("overflow guard hit in solo73");
    if ((b & 1) == 0) {
      b >>= 1;
      if (b < Z) { kills_z++; return 1; }
      if (b < a) { kills_drop++; return 1; }
      prev = 0;
      continue;
    }
    if (!prev) {
      unsigned M = band_mask_73(b);
      if ((R & M) == 0) {
        if (M != 0) { kills_slot++; return 1; }
        fails++;
        return 0;
      }
      R = take_slot(R, M);
      Z = z_of_73(R);
    }
    b = (3 * b + 1) >> 1;
    prev = 1;
  }
  fails++;
  return 0;
}

static int node73(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z, int fuel);

static int step73(u128 a, u128 m, u128 b, u128 sh, u64 cnt, int prev, unsigned R, u128 Z, int fuel) {
  steps++;
  if (b >> 120 || m >> 80 || sh >> 80) die("overflow guard hit in step73");
  if ((b & 1) == 0) {
    u128 b2 = b >> 1, w = b2 + sh * (cnt - 1);
    if (w < Z) { kills_z++; return 1; }
    int drop = (sh <= m) ? (b2 < a) : (w < a + m * (cnt - 1));
    if (drop) { kills_drop++; return 1; }
    return node73(a, m, b2, sh, cnt, 0, R, Z, fuel);
  }
  if (prev) return node73(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R, Z, fuel);
  unsigned M = band_mask_73(b + 2 * sh * (cnt - 1));
  if ((R & M) == 0) {
    if (M != 0) { kills_slot++; return 1; }
    fails++;
    return 0;
  }
  unsigned R2 = take_slot(R, M);
  return node73(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R2, z_of_73(R2), fuel);
}

static int node73(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z, int fuel) {
  if (fuel == 0) { fails++; return 0; }
  nodes++;
  if ((u64)(FUEL - fuel) > maxdepth) maxdepth = FUEL - fuel;
  if (cnt <= SOLO_MAX) {
    for (u64 j = cnt; j-- > 0;)
      if (!solo73(a + m * j, b + s * j, prev, R, Z)) return 0;
    return 1;
  }
  if (s & 1)
    return step73(a, 2 * m, b, s, (cnt + 1) / 2, prev, R, Z, fuel - 1) &&
           step73(a + m, 2 * m, b + s, s, cnt / 2, prev, R, Z, fuel - 1);
  return step73(a, m, b, s / 2, cnt, prev, R, Z, fuel - 1);
}

static void reset_stats(void) {
  nodes = steps = solo_steps = solo_members = kills_drop = kills_z = kills_slot = fails = 0;
  maxdepth = max_solo = 0;
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: %s count|corridor73 LO HI [M c]\n", argv[0]);
    return 1;
  }
  const char *mode = argv[1];
  u64 LO = strtoull(argv[2], NULL, 10);
  u64 HI = strtoull(argv[3], NULL, 10);
  u64 M = argc >= 6 ? strtoull(argv[4], NULL, 10) : 2;
  u64 c = argc >= 6 ? strtoull(argv[5], NULL, 10) : 1;
  u64 lo = (LO + (M - 1) - c) / M;
  u64 hi = (HI + (M - 1) - c) / M;
  u128 a = (u128)c + (u128)M * lo;
  u64 cnt = hi > lo ? hi - lo : 0;

  reset_stats();
  int ok = 0;
  if (strcmp(mode, "count") == 0) {
    ok = drop_node(a, M, a, M, cnt, FUEL);
  } else if (strcmp(mode, "corridor73") == 0) {
    ok = node73(a, M, a, M, cnt, 0, 2047, 0, FUEL);
  } else {
    die("unknown mode");
  }
  u64 cost = nodes + solo_steps / 2;
  printf("mode=%s LO=%llu HI=%llu M=%llu c=%llu ok=%d nodes=%llu solo_members=%llu solo_steps=%llu cost=%llu kills_drop=%llu kills_z=%llu kills_slot=%llu maxdepth=%llu max_solo=%llu fails=%llu\n",
         mode, (unsigned long long)LO, (unsigned long long)HI,
         (unsigned long long)M, (unsigned long long)c, ok,
         (unsigned long long)nodes, (unsigned long long)solo_members,
         (unsigned long long)solo_steps, (unsigned long long)cost,
         (unsigned long long)kills_drop, (unsigned long long)kills_z,
         (unsigned long long)kills_slot, (unsigned long long)maxdepth,
         (unsigned long long)max_solo, (unsigned long long)fails);
  return ok ? 0 : 1;
}
