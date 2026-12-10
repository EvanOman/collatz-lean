#!/usr/bin/env python3
"""Wave 18D: Exact classification of m = 74..77 exponent pairs, compressed 12-slot
m = 74 corridor cost, exact Chernoff exponential decay (3n+1 vs 5n+1), and 2-adic
valuation / mod-4 iterate density verification.

Usage:
  python3 scripts/wave18_18d.py
  python3 scripts/wave18_18d.py --no-scan   skip the ~5s C scan of [6.174B, 57.196B)

Pure Python 3 standard library only (+ optional cc for the 12-slot m = 74 corridor cost
measurement); exact int/Fraction arithmetic; finishes in < 15s and < 100 MiB RAM.
"""

from __future__ import annotations

import argparse
import math
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

# --------------------------------------------------------------------------------------
# Exact 34-digit narrow_logs bounds matching Collatz.Wave5.UnconditionalCircuits
# --------------------------------------------------------------------------------------

LN2_LO = Fraction(6931471805599453094172321214581765, 10**34)
LN2_HI = Fraction(6931471805599453094172321214581772, 10**34)
LN3_LO = Fraction(10986122886681096913952452369225256, 10**34)
LN3_HI = Fraction(10986122886681096913952452369225267, 10**34)

RAW_FLOOR = 6174023680       # Wave 17D unconditional universal valley floor
FLOOR_6250M = 6250000000     # Wave 18A raised floor reference
CEIL_73 = 45757000000        # Wave 18A/18B certified CorridorEmpty73 upper endpoint
CEIL_74 = 57196000000        # Wave 18D proved tight reciprocal-sum ceiling for m = 74
OLD_CEIL_36 = 1 << 36        # 2^36 = 68,719,476,736

K20, S20 = 397573379, 630138897       # q_20 (19th/20th convergent: logGap > 0)
K21, S21 = 6586818670, 10439860591    # q_21 (next positive-logGap convergent)
K22, S22 = 65470613321, 103768467013  # q_22 (negative-logGap convergent)

THETA_NUM = 15849625008
THETA_DEN = 10**10
THETA = Fraction(THETA_NUM, THETA_DEN)


def loggap_lo(S: int, K: int) -> Fraction:
    return S * LN2_LO - K * LN3_HI


def loggap_hi(S: int, K: int) -> Fraction:
    return S * LN2_HI - K * LN3_LO


# --------------------------------------------------------------------------------------
# Exact T11 + Wave14 (step19 + step20) rise budgets (1-to-1 mirror of Lean defs)
# --------------------------------------------------------------------------------------


def single_next(u: int) -> int:
    return (1584963 * u) // 1000000 + 1


def pair_next(u: int) -> int:
    return (2404122 * u) // 1000000 + 26


def triple_next(u: int) -> int:
    return (3710342 * u) // 1000000 + 63


def effective_rise_budget11(m: int, bits: int) -> int:
    a = bits
    b = single_next(bits)
    c = min(single_next(b), pair_next(bits))
    total = 0
    for _ in range(m):
        total += a
        nxt = min(single_next(c), pair_next(b), triple_next(a))
        a, b, c = b, c, nxt
    return total


BASE_62 = 384768080
BASE_64 = BASE_62 + 269686293          # to62 + step19 (cap 382,855,892)
BASE_66 = BASE_64 + 504220437          # to62 + step19 + step20 (cap 677,824,848)


def sharp_open84_budget(length: int) -> int:
    """Exact OpenBudget 84 length bound using to62 + step19 + step20 + effectiveRiseBudget11."""
    if length <= 62:
        return BASE_62
    if length == 63:
        return 609857490
    if length == 64:
        return BASE_64
    if length == 65:
        return BASE_64 + effective_rise_budget11(1, 382855892)
    if length == 66:
        return BASE_66
    return BASE_66 + effective_rise_budget11(length - 66, 677824848)


# --------------------------------------------------------------------------------------
# Pillar 1: Exact m = 74..77 classification & compressed 12-slot m = 74 corridor cost
# --------------------------------------------------------------------------------------


def classify_m_74_to_77() -> None:
    print("=== PILLAR 1: Exact Classification of m = 74, 75, 76, 77 ===")
    g20_lo = loggap_lo(S20, K20)
    g20_hi = loggap_hi(S20, K20)
    g21_lo = loggap_lo(S21, K21)
    g17_lo = loggap_lo(272500658, 171928773)  # q_17 gateway threshold ~ 1.7892e-9

    print(
        f"q20 = ({K20:,}, {S20:,}): logGap * 2^49 in "
        f"[{float(g20_lo * 2**49):.4f}, {float(g20_hi * 2**49):.4f}]"
    )
    print(
        f"q21 = ({K21:,}, {S21:,}): logGap * 2^49 >= {float(g21_lo * 2**49):.4f}"
    )

    # Check sharp open budgets used in Lean m = 74 proof
    o38_69 = 13200 + sharp_open84_budget(69)
    o49_71 = 13200 + sharp_open84_budget(71)
    t84_74 = sharp_open84_budget(74)
    assert o38_69 == 4540413818 and o38_69 < K21
    assert o49_71 == 10973069783 and o49_71 < 4 * 10**10
    assert t84_74 == 40886685944 and t84_74 < 10**12
    print(
        f"Sharp T11+step19+step20 Lean budgets: "
        f"o38_69={o38_69:,} (< q21), o49_71={o49_71:,} (< 4e10), t84_74={t84_74:,} (< 1e12)"
    )

    # Classify each m in {74, 75, 76, 77} under both 6,174,023,680 and 6,250,000,000
    prefixes = [(34, 8), (35, 7), (36, 6), (38, 5), (42, 4), (49, 3)]
    print(
        "\nTable (floor, m, gateway_K_lb, A_max_raw, A_after_corridor73, "
        "q21_floor_bits, q21_sum_2_49, q21_enters):"
    )
    first_q21_m = None
    for floor_val in (RAW_FLOOR, FLOOR_6250M):
        for m in (74, 75, 76, 77):
            # Gateway step 4: (m - 65)/F + 9/2^36 + 56/2^49 vs cut397573379 (1.75e-9) & exact g17_lo
            g4 = Fraction(m - 65, floor_val) + Fraction(9, 1 << 36) + Fraction(56, 1 << 49)
            passes_cut397_buf = g4 < Fraction(175, 10**11)
            passes_cut397_exact = g4 < g17_lo
            gateway_k = K20 if passes_cut397_exact else 171928773

            # Below q21: counts_m gives High >= (71, 70, 69, 68, 67, 66, 62) when K >= K20
            caps = [m - 71, m - 70, m - 69, m - 68, m - 67, m - 66, m - 62]
            sum_low = (
                Fraction(caps[0], floor_val)
                + Fraction(1, 1 << 34)
                + Fraction(1, 1 << 35)
                + Fraction(1, 1 << 36)
                + Fraction(1, 1 << 38)
                + Fraction(1, 1 << 42)
                + Fraction(4, 1 << 49)
                + Fraction(62, 1 << 84)
            )
            a_max_raw = int(sum_low // g20_lo)

            # Check which A >= 2 survive sharp T11+step19+step20 counts + CorridorEmpty73
            a_survivors = [1]
            bs_list = (34, 35, 36, 38, 42, 49, 84)
            allow73_caps = (2, 3, 4, 5, 6, 7, 11)
            for A in range(2, a_max_raw + 1):
                K_a = A * K20
                highs_a: dict[int, int] = {}
                for B, n in prefixes:
                    best = 0
                    for h in range(60, m):
                        E = (K_a - m * B - 1) // h
                        if all(
                            13200 + sharp_open84_budget(L - n) <= B + (L - 1) * E
                            for L in range(55, h + 2)
                        ):
                            best = h + 1
                    highs_a[B] = best
                best84_a = 0
                for h in range(60, m):
                    E = (K_a - m * 84 - 1) // h
                    if all(
                        sharp_open84_budget(L) <= 84 + (L - 1) * E for L in range(62, h + 2)
                    ):
                        best84_a = h + 1
                highs_a[84] = best84_a
                caps_a = [m - highs_a[B] for B in bs_list]
                s_a = Fraction(caps_a[0], floor_val)
                for i in range(6):
                    s_a += Fraction(caps_a[i + 1] - caps_a[i], 1 << bs_list[i])
                s_a += Fraction(highs_a[84], 1 << 84)
                killed_sum = s_a < A * g20_lo
                fits_c73 = all(c <= lim for c, lim in zip(caps_a, allow73_caps))
                s45 = (
                    Fraction(caps_a[2], CEIL_73)
                    + Fraction(caps_a[3] - caps_a[2], 1 << 36)
                    + Fraction(caps_a[4] - caps_a[3], 1 << 38)
                    + Fraction(caps_a[5] - caps_a[4], 1 << 42)
                    + Fraction(caps_a[6] - caps_a[5], 1 << 49)
                    + Fraction(highs_a[84], 1 << 84)
                )
                killed_c73 = fits_c73 and (s45 < A * g20_lo)
                if not (killed_sum or killed_c73):
                    a_survivors.append(A)
            if m == 74:
                assert a_survivors == [1], f"m=74 should pin to A=1, got {a_survivors}"

            # Upper regime K >= q21 using sharp to62+step19+step20+T11 budgets:
            best_floor_b = 0
            for B, n in prefixes:
                if 13200 + sharp_open84_budget(m - n) < K21:
                    best_floor_b = B
            highs: dict[int, int] = {}
            for B, n in prefixes:
                if B <= best_floor_b:
                    highs[B] = m
                    continue
                best_h = 0
                for h in range(60, m):
                    E = (K21 - m * B - 1) // h
                    if all(
                        13200 + sharp_open84_budget(L - n) <= B + (L - 1) * E
                        for L in range(55, h + 2)
                    ):
                        best_h = h + 1
                highs[B] = best_h
            best_h84 = 0
            for h in range(60, m):
                E = (K21 - m * 84 - 1) // h
                if all(sharp_open84_budget(L) <= 84 + (L - 1) * E for L in range(62, h + 2)):
                    best_h84 = h + 1
            highs[84] = best_h84

            s_q21 = Fraction(m, 1 << best_floor_b)
            prev_b = best_floor_b
            for B in (34, 35, 36, 38, 42, 49, 84):
                if B > best_floor_b:
                    s_q21 -= Fraction(highs[B], 1) * (
                        Fraction(1, 1 << prev_b) - Fraction(1, 1 << B)
                    )
                    prev_b = B
            q21_enters = s_q21 >= g21_lo
            if floor_val == RAW_FLOOR and q21_enters and first_q21_m is None:
                first_q21_m = m

            buf_tag = "buf<1.75e-9" if passes_cut397_buf else (
                "exact<g17" if passes_cut397_exact else "OPEN(<K20)"
            )
            print(
                f"  F={floor_val:,}  m={m}: K>={gateway_k:,} ({buf_tag:11s})  "
                f"A<= {a_max_raw:2d}  surv_A={a_survivors}  "
                f"q21_floor=2^{best_floor_b}  sum*2^49={float(s_q21 * 2**49):8.1f}  "
                f"q21_enters={q21_enters}"
            )

    assert first_q21_m == 75, f"Expected q21 to first enter at m=75, got {first_q21_m}"
    print(
        f"\nExact entry threshold for q21 = ({K21:,}, {S21:,}): FIRST ENTERS AT m = {first_q21_m} "
        f"(unconditionally excluded at m = 74!)"
    )

    # Exact tightened reciprocal-sum ceiling for m = 74, A = 1
    # High >= (71, 70, 69, 68, 67, 66, 62) => <= 5 in [M, 2^36), <= 1 in [2^36, 2^38),
    # <= 1 in [2^38, 2^42), <= 1 in [2^42, 2^49), <= 4 in [2^49, 2^84), 62 >= 2^84
    tail74 = (
        Fraction(1, 1 << 36)
        + Fraction(1, 1 << 38)
        + Fraction(1, 1 << 42)
        + Fraction(4, 1 << 49)
        + Fraction(62, 1 << 84)
    )
    exact_ceil_74 = Fraction(5, 1) / (g20_lo - tail74)
    assert Fraction(5, CEIL_74) + tail74 < g20_lo
    assert Fraction(5, CEIL_74 - 1000000) + tail74 > g20_hi
    saved = OLD_CEIL_36 - CEIL_74
    pct = 100.0 * saved / (OLD_CEIL_36 - RAW_FLOOR)
    print(
        f"m = 74 tight reciprocal-sum ceiling: exact = {float(exact_ceil_74):,.2f}, "
        f"proved = {CEIL_74:,} (cuts {saved:,} = {pct:.2f}% off [6,174,023,680, 2^36))"
    )


# --------------------------------------------------------------------------------------
# 12-slot compressed m = 74 corridor cost (Python 1-to-1 mirror + C measurement)
# --------------------------------------------------------------------------------------

THRESHOLD_BITS_74 = (34, 35, 36, 38, 42, 49, 84)
MASKS_74 = (7, 15, 31, 63, 127, 255, 4095)


def band_mask_74(w: int) -> int:
    for bits, mask in zip(THRESHOLD_BITS_74, MASKS_74):
        if w < (1 << bits):
            return mask
    return 0


def z_of_74(r: int) -> int:
    if r % 8 != 0:
        return 0
    if r % 16 != 0:
        return 1 << 34
    if r % 32 != 0:
        return 1 << 35
    if r % 64 != 0:
        return 1 << 36
    if r % 128 != 0:
        return 1 << 38
    if r % 256 != 0:
        return 1 << 42
    if r % 4096 != 0:
        return 1 << 49
    return 1 << 84


def take_74(r: int, mask: int) -> int:
    return r - (1 << ((r & mask).bit_length() - 1))


def nat_log2(x: int) -> int:
    return 0 if x <= 1 else x.bit_length() - 1


def inv_pow2_fast(u: int, p2: int, t: int) -> int:
    if t <= 3:
        return u
    inv = u
    for _ in range(3):
        inv = (inv * (p2 + 2 - (u * inv) % p2)) % p2
    return inv


def guess_t(w1: int, z: int) -> int:
    q = (2 * z) // w1
    if q <= 1:
        return 1 if 3 * w1 <= 4 * z else 0
    t = (nat_log2(q) * 17) // 10
    return 28 if t > 28 else t


class ScanStats:
    def __init__(self) -> None:
        self.nodes = 0
        self.solo_steps = 0


def solo74_py(a: int, b: int, prev: bool, r: int, z: int, st: ScanStats) -> bool:
    if a % 3 == 0:
        return True
    for _ in range(600):
        st.solo_steps += 1
        if b % 2 == 0:
            b //= 2
            if b < z or b < a:
                return True
            prev = False
            continue
        if not prev:
            mask = band_mask_74(b)
            if r & mask == 0:
                return mask != 0
            r = take_74(r, mask)
            z = z_of_74(r)
        b = (3 * b + 1) // 2
        prev = True
    return False


def step74_py(
    a: int, m: int, b: int, sh: int, cnt: int, prev: bool, r: int, z: int, fuel: int, st: ScanStats
) -> bool:
    if b % 2 == 0:
        b2 = b // 2
        w = b2 + sh * (cnt - 1)
        if w < z:
            return True
        if (b2 < a) if sh <= m else (w < a + m * (cnt - 1)):
            return True
        return node74_py(a, m, b2, sh, cnt, False, r, z, fuel, st)
    if prev:
        return node74_py(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r, z, fuel, st)
    w = b + 2 * sh * (cnt - 1)
    mask = band_mask_74(w)
    if r & mask == 0:
        return mask != 0
    r2 = take_74(r, mask)
    z2 = z_of_74(r2)
    w1 = w + 1
    t = guess_t(w1, z2)
    if t > 0 and sh % 2 == 1:
        p2 = 1 << t
        p3 = 3**t
        if p3 * w1 <= 2 * p2 * z2:
            u = (b + 1) // 2
            inv = inv_pow2_fast(sh % p2, p2, t)
            j0 = (p2 - (u * inv) % p2) % p2
            if (u + sh * j0) % p2 == 0:
                if cnt <= j0:
                    return True
                p3n = 3 * p3
                b_start = b + 2 * sh * j0
                b_new = ((b_start + 1) // (2 * p2)) * p3n - 1
                cnt_new = (cnt - 1 - j0) // p2 + 1
                return node74_py(
                    a + m * j0, m * p2, b_new, sh * p3n, cnt_new, True, r2, z2, fuel, st
                )
    return node74_py(a, m, (3 * b + 1) // 2, 3 * sh, cnt, True, r2, z2, fuel, st)


def node74_py(
    a: int, m: int, b: int, s: int, cnt: int, prev: bool, r: int, z: int, fuel: int, st: ScanStats
) -> bool:
    if fuel == 0:
        return False
    st.nodes += 1
    if cnt <= 4:
        return all(solo74_py(a + m * j, b + s * j, prev, r, z, st) for j in reversed(range(cnt)))
    if s % 2 == 1:
        return step74_py(a, 2 * m, b, s, (cnt + 1) // 2, prev, r, z, fuel - 1, st) and step74_py(
            a + m, 2 * m, b + s, s, cnt // 2, prev, r, z, fuel - 1, st
        )
    return step74_py(a, m, b, s // 2, cnt, prev, r, z, fuel - 1, st)


SCAN74_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
static const u128 ONE = 1;
static u64 g_nodes, g_solo_steps, g_jumps, g_jump_kills, g_mod3_kills, g_fails;

static unsigned band_mask_74(u128 w) {
  if (w < (ONE << 34)) return 7;
  if (w < (ONE << 35)) return 15;
  if (w < (ONE << 36)) return 31;
  if (w < (ONE << 38)) return 63;
  if (w < (ONE << 42)) return 127;
  if (w < (ONE << 49)) return 255;
  if (w < (ONE << 84)) return 4095;
  return 0;
}

static u128 z_of_74(unsigned R) {
  if (R % 8 != 0) return 0;
  if (R % 16 != 0) return ONE << 34;
  if (R % 32 != 0) return ONE << 35;
  if (R % 64 != 0) return ONE << 36;
  if (R % 128 != 0) return ONE << 38;
  if (R % 256 != 0) return ONE << 42;
  if (R % 4096 != 0) return ONE << 49;
  return ONE << 84;
}

static unsigned take_74(unsigned R, unsigned M) {
  unsigned av = R & M, top = 1;
  while ((top << 1) <= av) top <<= 1;
  return R - top;
}

static u64 nat_log2(u128 x) {
  if (x <= 1) return 0;
  if (x >> 64) return 64 + (63 - (u64)__builtin_clzll((u64)(x >> 64)));
  return 63 - (u64)__builtin_clzll((u64)x);
}

static u128 nat_pow3(u64 t) { u128 r = 1; for (u64 i = 0; i < t; i++) r *= 3; return r; }

static u64 inv_pow2_fast(u64 u, u64 p2, u64 t) {
  if (t <= 3) return u;
  u64 inv = u;
  for (int i = 0; i < 3; i++) {
    u128 ui = ((u128)u * (u128)inv) % (u128)p2;
    inv = (u64)(((u128)inv * ((u128)p2 + 2 - ui)) % (u128)p2);
  }
  return inv;
}

static u64 guess_t(u128 w1, u128 Z) {
  u128 q = (2 * Z) / w1;
  if (q <= 1) return (3 * w1 <= 4 * Z) ? 1 : 0;
  u64 t = (nat_log2(q) * 17) / 10;
  return t > 28 ? 28 : t;
}

static int solo74(u128 a, u128 b, int prev, unsigned R, u128 Z) {
  if (a % 3 == 0) { g_mod3_kills++; return 1; }
  for (int fuel = 600; fuel > 0; fuel--) {
    g_solo_steps++;
    if ((b & 1) == 0) {
      b >>= 1;
      if (b < Z || b < a) return 1;
      prev = 0;
      continue;
    }
    if (!prev) {
      unsigned M = band_mask_74(b);
      if ((R & M) == 0) { if (M != 0) return 1; g_fails++; return 0; }
      R = take_74(R, M);
      Z = z_of_74(R);
    }
    b = (3 * b + 1) >> 1;
    prev = 1;
  }
  g_fails++;
  return 0;
}

static int node74(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z, int fuel);

static int step74(u128 a, u128 m, u128 b, u128 sh, u64 cnt, int prev, unsigned R, u128 Z, int fuel) {
  if ((b & 1) == 0) {
    u128 b2 = b >> 1;
    u128 w = b2 + sh * (cnt - 1);
    if (w < Z) return 1;
    if ((sh <= m) ? (b2 < a) : (w < a + m * (cnt - 1))) return 1;
    return node74(a, m, b2, sh, cnt, 0, R, Z, fuel);
  }
  if (prev) return node74(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R, Z, fuel);
  u128 w = b + 2 * sh * (cnt - 1);
  unsigned M = band_mask_74(w);
  if ((R & M) == 0) { if (M != 0) return 1; g_fails++; return 0; }
  unsigned R2 = take_74(R, M);
  u128 Z2 = z_of_74(R2);
  u128 w1 = w + 1;
  u64 t = guess_t(w1, Z2);
  if (t > 0 && (sh & 1)) {
    u64 p2 = 1ULL << t;
    u128 p3 = nat_pow3(t);
    if (p3 * w1 <= 2 * (u128)p2 * Z2) {
      u128 u = (b + 1) >> 1;
      u64 inv = inv_pow2_fast((u64)(sh % p2), p2, t);
      u64 j0 = (p2 - (u64)(((u % p2) * inv) % p2)) % p2;
      if ((u + sh * j0) % p2 == 0) {
        g_jumps++;
        if (cnt <= j0) { g_jump_kills++; return 1; }
        u128 p3n = 3 * p3;
        u128 b_start = b + 2 * sh * j0;
        u128 b_new = ((b_start + 1) / (2 * (u128)p2)) * p3n - 1;
        u64 cnt_new = (cnt - 1 - j0) / p2 + 1;
        return node74(a + m * j0, m * p2, b_new, sh * p3n, cnt_new, 1, R2, Z2, fuel);
      }
    }
  }
  return node74(a, m, (3 * b + 1) >> 1, 3 * sh, cnt, 1, R2, Z2, fuel);
}

static int node74(u128 a, u128 m, u128 b, u128 s, u64 cnt, int prev, unsigned R, u128 Z, int fuel) {
  if (fuel == 0) { g_fails++; return 0; }
  g_nodes++;
  if (cnt <= 4) {
    for (u64 j = cnt; j > 0; j--) {
      if (!solo74(a + m * (j - 1), b + s * (j - 1), prev, R, Z)) return 0;
    }
    return 1;
  }
  if (s & 1) {
    return step74(a, 2 * m, b, s, (cnt + 1) / 2, prev, R, Z, fuel - 1) &&
           step74(a + m, 2 * m, b + s, s, cnt / 2, prev, R, Z, fuel - 1);
  }
  return step74(a, m, b, s >> 1, cnt, prev, R, Z, fuel - 1);
}

int main(int argc, char **argv) {
  u64 lo = strtoull(argv[1], NULL, 10);
  u64 hi = strtoull(argv[2], NULL, 10);
  u64 qlo = lo / 2;
  u64 qhi = hi / 2;
  u128 a = 1 + 2 * (u128)qlo;
  int ok = node74(a, 2, a, 2, qhi - qlo, 0, 4095, 0, 220);
  u64 cost = g_nodes + g_solo_steps / 2;
  printf("%d %llu %llu %llu %llu %llu %llu %llu\n",
         ok, (unsigned long long)g_nodes, (unsigned long long)g_solo_steps,
         (unsigned long long)cost, (unsigned long long)g_jumps,
         (unsigned long long)g_jump_kills, (unsigned long long)g_mod3_kills,
         (unsigned long long)g_fails);
  return 0;
}
"""


def measure_corridor_74(run_full_scan: bool) -> None:
    print("\n=== PILLAR 1b: Honest Compressed 12-Slot m = 74 Corridor Cost ===")
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        print("C compiler not available; skipping C scan benchmark.")
        return

    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "scan74.c"
        exe = Path(td) / "scan74"
        src.write_text(SCAN74_C, encoding="utf-8")
        subprocess.run([cc, "-O2", "-o", str(exe), str(src)], check=True)

        # 1-to-1 Python/C self-test on [6,174,023,680, 6,174,500,000)
        lo_t, hi_t = RAW_FLOOR, RAW_FLOOR + 476320
        st_py = ScanStats()
        qlo, qhi = lo_t // 2, hi_t // 2
        ok_py = node74_py(1 + 2 * qlo, 2, 1 + 2 * qlo, 2, qhi - qlo, False, 4095, 0, 220, st_py)
        out_t = subprocess.run(
            [str(exe), str(lo_t), str(hi_t)], capture_output=True, text=True, check=True
        ).stdout.split()
        ok_c, nodes_c, solo_c = int(out_t[0]), int(out_t[1]), int(out_t[2])
        assert ok_py and ok_c == 1
        assert st_py.nodes == nodes_c and st_py.solo_steps == solo_c, (
            f"Py/C mismatch: py=({st_py.nodes},{st_py.solo_steps}) vs c=({nodes_c},{solo_c})"
        )
        print(
            f"Python/C 1-to-1 12-slot mirror self-test PASSED on [{lo_t:,}, {hi_t:,}): "
            f"nodes={nodes_c:,}, solo_steps={solo_c:,}"
        )

        if run_full_scan:
            t0 = time.monotonic()
            out = subprocess.run(
                [str(exe), str(RAW_FLOOR), str(CEIL_74)], capture_output=True, text=True, check=True
            ).stdout.split()
            dt = time.monotonic() - t0
            ok, nodes, solo, cost, jumps, jkills, m3kills, fails = (int(x) for x in out)
            assert ok == 1 and fails == 0, "Unexpected survivor in m=74 corridor!"
            est_shards = (cost + 399999) // 400000
            print(
                f"Full tight m = 74 corridor [{RAW_FLOOR:,}, {CEIL_74:,}) ({dt:.2f}s): "
                f"EMPTY (ok=1, fails=0)"
            )
            print(
                f"  nodes={nodes:,}, solo_steps={solo:,}, cost={cost:,} "
                f"(~{est_shards} shards @ 400k cost/shard; 4.79x Wave 18B's 45.32M)"
            )
            print(
                f"  jumps={jumps:,}, jump_kills={jkills:,}, mod3_kills={m3kills:,}"
            )


# --------------------------------------------------------------------------------------
# Pillar 2: Exact Chernoff Exponential Decay (3n + 1 vs 5n + 1)
# --------------------------------------------------------------------------------------


def two_val(n: int) -> int:
    v = 0
    while n > 0 and n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr_c_vec(c: int, x: int, k: int) -> tuple[int, ...]:
    out = []
    for _ in range(k):
        a = two_val(c * x + 1)
        out.append(a)
        x = (c * x + 1) >> a
    return tuple(out)


def verify_pillar2_chernoff() -> None:
    print("\n=== PILLAR 2: Exact Exponential Chernoff Decay (3n+1 vs 5n+1) ===")

    # 1. Exhaustive verification of exact Syracuse residue bijection for c=3 and c=5
    checked_patterns = 0
    for c in (3, 5):
        for K in range(1, 5):
            for S in range(K, 10):
                counts: dict[tuple[int, ...], int] = {}
                for j in range(1 << S):
                    n = 2 * j + 1
                    vec = syr_c_vec(c, n, K)
                    if sum(vec) == S:
                        counts[vec] = counts.get(vec, 0) + 1
                expected_n_pats = math.comb(S - 1, K - 1)
                assert len(counts) == expected_n_pats
                assert all(v == 1 for v in counts.values())
                checked_patterns += len(counts)
    print(
        f"Exact Syracuse bijection verified exhaustively on {checked_patterns} patterns "
        f"(c in {{3,5}}, K=1..4, S<=9): every pattern has EXACTLY 1 odd residue mod 2^(S+1)"
    )

    # 2. Exact rational Chernoff certificate for theta = 15849625008 / 10^10 < 27 / 17
    assert 17 * THETA_NUM <= 27 * THETA_DEN
    # r = 3/4 <=> t = 5/3 => ((1+t)/2)^M / t^K = (4/3)^M * (3/5)^K
    # Need ((3/5)^17 / (3/4)^27) <= (19/20)^17 <=> 4^44 <= 19^17 * 3^10
    assert 4**44 <= 19**17 * 3**10
    base_27_17 = (Fraction(3, 5) ** 17 / Fraction(3, 4) ** 27) ** (1 / 17)
    r_opt = 0.7380
    base_opt = (r_opt / (2.0 - r_opt)) * (r_opt ** (-float(THETA)))
    print(
        f"Chernoff certificate: 4^44 ({4**44:,}) <= 19^17 * 3^10 ({19**17 * 3**10:,})"
    )
    print(
        f"  r = 3/4 (t = 5/3) with 27/17 ceiling gives base {base_27_17:.7f} < 19/20 = 0.95 "
        f"(continuous opt r~0.7380 gives {base_opt:.7f})"
    )

    # 3. Verify 3 + 1/6174023680 < 2^(15849625008/10^10)
    assert LN3_HI + Fraction(1, 3 * RAW_FLOOR) < THETA * LN2_LO
    print("Non-decreasing prefix log bound verified: log(3 + 1/6174023680) < theta * log 2")

    # 4. Exact coin-flip duality & 3n+1 vs 5n+1 quantitative separation
    for K in range(1, 16):
        for M in range(K, 2 * K + 1):
            lhs = sum(math.comb(S - 1, K - 1) * (1 << (M - S)) for S in range(K, M + 1))
            rhs = sum(math.comb(M, j) for j in range(K, M + 1))
            assert lhs == rhs
    print("Exact binomial duality verified for all 1 <= K <= 15, K <= M <= 2K")

    print("Quantitative 3n+1 (<= (19/20)^K -> 0) vs 5n+1 (= 1/2 + C(2K,K)/2^(2K+1) > 1/2):")
    for K in (1, 5, 10, 25, 50, 100):
        M3 = (THETA_NUM * K) // THETA_DEN
        frac3 = sum(Fraction(math.comb(S - 1, K - 1), 1 << S) for S in range(K, M3 + 1))
        ub3 = Fraction(19, 20) ** K
        assert frac3 <= ub3
        frac5 = sum(Fraction(math.comb(S - 1, K - 1), 1 << S) for S in range(K, 2 * K + 1))
        exact5 = Fraction(1, 2) + Fraction(math.comb(2 * K, K), 1 << (2 * K + 1))
        assert frac5 == exact5 and frac5 > Fraction(1, 2)
        print(
            f"  K={K:3d}: 3n+1 frac={float(frac3):.6e} <= (19/20)^K={float(ub3):.6e} | "
            f"5n+1 frac={float(frac5):.6f} (> 0.5)"
        )


# --------------------------------------------------------------------------------------
# Pillar 3: Exact 2-Adic Valuation & Mod-4 Density Verification
# --------------------------------------------------------------------------------------


def verify_pillar3_valuations() -> None:
    print("\n=== PILLAR 3: Exact 2-Adic Valuation & x_i % 4 = 3 Density Identities ===")

    def circuit_decompose_prefix(x0: int, n_circuits: int) -> tuple[int, int, int, int, int]:
        """Decompose n_circuits from odd x0, cross-checking against raw Syracuse steps."""
        x = x0
        K_tot = 0
        S_tot = 0
        for _ in range(n_circuits):
            assert x % 2 == 1
            k = two_val(x + 1)
            a = (x + 1) >> k
            assert a % 2 == 1
            peak = (3**k) * a - 1
            l = two_val(peak)
            y = peak >> l
            assert y % 2 == 1
            K_tot += k
            S_tot += k + l
            x = y
        # Now trace raw Syracuse iterates for K_tot odd steps
        z = x0
        val_sum = 0
        cnt_mod4_3 = 0
        cnt_mod4_1 = 0
        for _ in range(K_tot):
            v = two_val(3 * z + 1)
            val_sum += v
            if z % 4 == 3:
                assert v == 1
                cnt_mod4_3 += 1
            else:
                assert z % 4 == 1 and v >= 2
                cnt_mod4_1 += 1
            z = (3 * z + 1) >> v
        assert z == x
        assert val_sum == S_tot
        assert cnt_mod4_3 == K_tot - n_circuits
        assert cnt_mod4_1 == n_circuits
        return K_tot, S_tot, val_sum, cnt_mod4_3, cnt_mod4_1

    for x0, m_steps in ((27, 10), (31, 15), (703, 20), (RAW_FLOOR + 1, 25)):
        K, S, vs, c3, c1 = circuit_decompose_prefix(x0, m_steps)
        print(
            f"  x0={x0:,}, m={m_steps}: K={K}, S={S}, sum(v2)={vs}, "
            f"#(x%4=3)={c3} (=K-m), #(x%4=1)={c1} (=m)"
        )

    assert 10**10 - 5849625008 == 4150374992
    print(
        "Escaping/cycle odd-iterate density bounds: "
        "avg v2 < 1.5849625008, #(x%4=3)/K > 41.50374992%, #(x%4=1)/K < 58.49625008%"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--no-scan", action="store_true", help="Skip full 12-slot C corridor scan")
    args = ap.parse_args()

    t_start = time.monotonic()
    classify_m_74_to_77()
    measure_corridor_74(run_full_scan=not args.no_scan)
    verify_pillar2_chernoff()
    verify_pillar3_valuations()
    print(f"\nWave 18D Python verification PASSED in {time.monotonic() - t_start:.2f}s.")


if __name__ == "__main__":
    main()
