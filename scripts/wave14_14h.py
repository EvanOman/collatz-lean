#!/usr/bin/env python3
"""
Wave 14H — Exact integer census and verification for Global Residue Obstructions
on F(w) mod (2^S - 3^K) across all m >= 3 circuits.

Zero floating-point decisions; 100% exact Python integer arithmetic; RAM < 100 MiB.
"""

from __future__ import annotations

import math
import resource
import time
from collections import Counter
from typing import Iterable, List, Sequence, Tuple

Circuit = Tuple[int, int]  # (rise k >= 1, fall l >= 1)


def circuit_odds(w: Sequence[Circuit]) -> int:
    return sum(k for k, _ in w)


def circuit_steps(w: Sequence[Circuit]) -> int:
    return sum(k + l for k, l in w)


def cut_den_signed(w: Sequence[Circuit]) -> int:
    return (1 << circuit_steps(w)) - (3 ** circuit_odds(w))


def circuit_offset(w: Sequence[Circuit]) -> int:
    """Exact circuitOffset(w) matching Collatz.Theory.SyracuseAndCircuits."""
    acc = 0
    k_after = 0
    # Compute from right to left to match recursive def:
    # offset(c :: cs) = 3^(odds cs) * (3^k - 2^k) + 2^(k+l) * offset(cs)
    for k, l in reversed(w):
        acc = (3 ** k_after) * ((3 ** k) - (1 << k)) + ((1 << (k + l)) * acc)
        k_after += k
    return acc


def fall_sum(w: Sequence[Circuit]) -> int:
    """Exact circuitFallSum(w) matching Collatz.Wave11.ArchimedeanSignAndPadicBaker."""
    acc = 0
    k_after = 0
    for k, l in reversed(w):
        acc = (3 ** k_after) * (1 << k) * ((1 << l) - 1) + ((1 << (k + l)) * acc)
        k_after += k
    return acc


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def v3(n: int) -> int:
    assert n > 0
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


def crt_lattice_params(k0: int, l_last: int) -> Tuple[int, int]:
    """
    For any CircuitPath x w x (d = 1), q = x + 1 = 2^k0 * a0 where a0 is odd and
    q % 3 == 0 (if l_last even) or 2 (if l_last odd).
    Returns (q_min, step) where allowed q = q_min + t * step (t >= 0),
    with step = 6 * 2^k0.
    """
    step = 6 << k0
    if l_last % 2 == 0:
        a0_min = 3
    elif k0 % 2 == 1:
        a0_min = 1
    else:
        a0_min = 5
    return (a0_min << k0, step)


def in_crt_open_gap(F: int, D: int, k0: int, l_last: int, nontrivial: bool = True) -> Tuple[bool, str]:
    """
    Check if F/D is strictly excluded by the CRT lattice q = q_min + t * step (step = 6 * 2^k0).
    For nontrivial cycles with k0 == 1 and l_last odd, q == 2 gives x == 1 (trivial loop),
    so effective q_min rises from 2 to 14.
    Returns (excluded, reason) where reason in {'below_qmin', 'open_gap', 'on_lattice'}.
    """
    q_min, step = crt_lattice_params(k0, l_last)
    if nontrivial and q_min == 2:
        q_min = 14
    if F < q_min * D:
        return True, "below_qmin"
    rem = (F - q_min * D) % (step * D)
    if rem == 0:
        return False, "on_lattice"
    return True, "open_gap"


def in_integer_open_gap_any_cut(w: Sequence[Circuit], D: int, nontrivial: bool = True) -> Tuple[bool, str]:
    """
    Check whether ANY cyclic rotation of w has F(rot w) < q_min * D (strictly below minimum)
    or strictly inside an open CRT lattice gap.
    """
    m = len(w)
    best_reason = "on_lattice"
    for rot in range(m):
        wr = tuple(w[rot:]) + tuple(w[:rot])
        F = fall_sum(wr)
        k0 = wr[0][0]
        l_last = wr[-1][1]
        excl, reason = in_crt_open_gap(F, D, k0, l_last, nontrivial=nontrivial)
        if reason == "below_qmin":
            return True, "below_qmin"
        if excl:
            best_reason = "open_gap"
    return (best_reason != "on_lattice"), best_reason


def gen_compositions(total: int, parts: int) -> Iterable[Tuple[int, ...]]:
    """Yield all tuples of `parts` positive integers summing to `total`."""
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in gen_compositions(total - first, parts - 1):
            yield (first,) + rest


def is_trivial_word(w: Sequence[Circuit]) -> bool:
    return all(k == 1 and l == 1 for k, l in w)


def small_prime_failure(F: int, D: int, primes: Sequence[int]) -> int | None:
    """Return smallest p in `primes` with p | D and p ∤ F, else None."""
    for p in primes:
        if D % p == 0 and F % p != 0:
            return p
    return None


def census_for_m(m: int, s_max: int) -> dict:
    """Exact census of ALL valid m-circuit words with total steps S <= s_max."""
    small_primes = (5, 7, 11, 13, 17, 19, 23)
    stats = {
        "m": m,
        "s_max": s_max,
        "total_words": 0,
        "pos_sign": 0,
        "neg_sign": 0,
        "trivial_words": 0,
        "pos_nontrivial": 0,
        "d1_cycles": 0,
        "neg_d1_cycles": 0,
        "d5_cycles": 0,
        "d13_cycles": 0,
        "d439_cycles": 0,
        "cut0_below_qmin": 0,
        "cut0_open_gap": 0,
        "anyrot_below_qmin": 0,
        "anyrot_open_gap": 0,
        "anyrot_below_2k0": 0,
        "anyrot_contractive_2": 0,
        "anyrot_fall_surplus": 0,
        "fail_small_prime": Counter(),
        "fail_any_small_prime": 0,
        "gcd_gt_1": 0,
        "nearest_int_hits_2k0": 0,
        "nearest_int_hits_3not1": 0,
        "nearest_int_hits_both": 0,
        "tiny_frac_lt_1pct": 0,
        "tiny_frac_lt_1permille": 0,
        "closest_miss": None,  # (num, den, w, D, F) minimizing min(F%D, D-F%D)/D
        "smallest_dmin": None,  # (dmin, w, D, F)
        "dmin_counter": Counter(),
        "v2_exact_checks": 0,
        "mod3_exact_checks": 0,
        "offset_ceiling_checks": 0,
        "survivor_ks": Counter(),
    }

    for S in range(2 * m, s_max + 1):
        pow2S = 1 << S
        for comp in gen_compositions(S, 2 * m):
            w = tuple((comp[2 * i], comp[2 * i + 1]) for i in range(m))
            stats["total_words"] += 1
            K = circuit_odds(w)
            pow3K = 3 ** K
            F = fall_sum(w)

            # Exact valuation checks on EVERY word
            k0 = w[0][0]
            l_last = w[-1][1]
            assert v2(F) == k0, f"v2 mismatch on {w}"
            stats["v2_exact_checks"] += 1
            if l_last % 2 == 1:
                assert F % 3 != 0, f"mod3 odd-fall mismatch on {w}"
            else:
                assert F % 3 == 0, f"mod3 even-fall mismatch on {w}"
            stats["mod3_exact_checks"] += 1

            # Offset ceiling check on EVERY word
            off = circuit_offset(w)
            assert off + (pow2S - pow3K) == F
            assert off <= (1 << (S - K - l_last)) * (pow3K - (1 << K))
            stats["offset_ceiling_checks"] += 1

            if pow3K > pow2S:
                stats["neg_sign"] += 1
                Dneg = pow3K - pow2S
                if F % Dneg == 0:
                    stats["neg_d1_cycles"] += 1
                continue

            # Positive sign: 3^K < 2^S
            stats["pos_sign"] += 1
            D = pow2S - pow3K
            if is_trivial_word(w):
                stats["trivial_words"] += 1
                assert F == 2 * D
                continue

            stats["pos_nontrivial"] += 1
            if F % D == 0:
                stats["d1_cycles"] += 1

            g = math.gcd(F, D)
            dmin = D // g
            if g > 1:
                stats["gcd_gt_1"] += 1
            if dmin <= 20:
                stats["dmin_counter"][dmin] += 1
            if 5 % dmin == 0:
                stats["d5_cycles"] += 1
            if 13 % dmin == 0:
                stats["d13_cycles"] += 1
            if 439 % dmin == 0:
                stats["d439_cycles"] += 1

            if stats["smallest_dmin"] is None or dmin < stats["smallest_dmin"][0]:
                stats["smallest_dmin"] = (dmin, w, D, F)

            # Fractional distance to nearest integer
            rem = F % D
            dist = min(rem, D - rem)
            if dist * 100 < D:
                stats["tiny_frac_lt_1pct"] += 1
            if dist * 1000 < D:
                stats["tiny_frac_lt_1permille"] += 1
            if stats["closest_miss"] is None or dist * stats["closest_miss"][1] < stats["closest_miss"][0] * D:
                stats["closest_miss"] = (dist, D, w, F)

            # Nearest integer modular checks (illustrating how often nearest int even passes CRT)
            q_near = (F + D // 2) // D
            hit2 = (q_near % (1 << k0) == 0) and (q_near % (1 << (k0 + 1)) != 0)
            hit3 = (q_near % 3 != 1)
            if hit2:
                stats["nearest_int_hits_2k0"] += 1
            if hit3:
                stats["nearest_int_hits_3not1"] += 1
            if hit2 and hit3:
                stats["nearest_int_hits_both"] += 1

            # Cut 0 CRT check
            excl0, r0 = in_crt_open_gap(F, D, k0, l_last, nontrivial=True)
            if r0 == "below_qmin":
                stats["cut0_below_qmin"] += 1
            elif r0 == "open_gap":
                stats["cut0_open_gap"] += 1

            # Any-rotation checks
            excl_any, r_any = in_integer_open_gap_any_cut(w, D, nontrivial=True)
            if r_any == "below_qmin":
                stats["anyrot_below_qmin"] += 1
            elif r_any == "open_gap":
                stats["anyrot_open_gap"] += 1
                stats["survivor_ks"][(K, S, D)] += 1

            # Check F(rot w) < 2^k0 * D at some rotation
            below_2k0 = False
            for rot in range(m):
                wr = w[rot:] + w[:rot]
                if fall_sum(wr) < (1 << wr[0][0]) * D:
                    below_2k0 = True
                    break
            if below_2k0:
                stats["anyrot_below_2k0"] += 1

            # Check all-fall >= rise contraction condition
            if all(l >= k for k, l in w):
                stats["anyrot_contractive_2"] += 1
                assert F < 2 * D

            # Check global max-fall surplus condition: 2^(S - K - l_max) * (3^K - 2^K) < D
            l_max = max(l for _, l in w)
            if (1 << (S - K - l_max)) * (pow3K - (1 << K)) < D:
                stats["anyrot_fall_surplus"] += 1

            # Small-prime failure
            pf = small_prime_failure(F, D, small_primes)
            if pf is not None:
                stats["fail_small_prime"][pf] += 1
                stats["fail_any_small_prime"] += 1

    return stats


def trace_d_cycle(d: int, start: int) -> Tuple[List[Circuit], List[int]]:
    """Trace a positive odd cycle of 3n + d starting at odd valley `start`."""
    x = start
    circuits: List[Circuit] = []
    valleys: List[int] = []
    while True:
        valleys.append(x)
        # Maximal odd run: x + d = 2^k * a with a odd
        k = v2(x + d)
        a = (x + d) >> k
        peak = (3 ** k) * a - d
        l = v2(peak)
        y = peak >> l
        assert y % 2 == 1
        circuits.append((k, l))
        x = y
        if x == start:
            break
        assert len(circuits) < 500, "Cycle trace exceeded 500 circuits"
    return circuits, valleys


def verify_theorems_and_countermodels() -> int:
    """Verify exact identities, infinite families, and Wave 13D countermodels."""
    checks = 0

    # 1. Exact adjacent transposition formula across all 3- and 4-circuit test cases
    test_circuits = [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (1, 3), (3, 2), (2, 3), (4, 1)]
    for a in test_circuits:
        for b in test_circuits:
            p = [(1, 2)]
            q = [(2, 1)]
            w1 = p + [a, b] + q
            w2 = p + [b, a] + q
            diff = fall_sum(w2) - fall_sum(w1)
            fa = fall_sum([a])
            fb = fall_sum([b])
            da = cut_den_signed([a])
            db = cut_den_signed([b])
            expected = (1 << circuit_steps(p)) * (3 ** circuit_odds(q)) * (fa * db - fb * da)
            assert diff == expected
            assert (diff == 0) == (a == b)
            checks += 2

    # 2. All-m single-spike family: w(k, m) = (k, 1) :: [(1, 1)]^(m-1)
    for k in range(2, 10):
        for m in range(2, 25):
            w = [(k, 1)] + [(1, 1)] * (m - 1)
            F = fall_sum(w)
            assert F == (1 << k) * ((4 ** m) - (3 ** m))
            D = cut_den_signed(w)
            if ((3 ** (k - 1)) - 1) * (3 ** m) < ((1 << (k - 1)) - 1) * (4 ** m):
                assert D > 0
                assert F < (1 << k) * D
            checks += 1

    # 3. Rotated single-spike gap family: [(1, 1)]^(m-1) ++ [(2, 1)]
    for m in range(2, 40):
        w = [(1, 1)] * (m - 1) + [(2, 1)]
        F = fall_sum(w)
        D = cut_den_signed(w)
        assert 2 * F == 11 * (4 ** m) - 12 * (3 ** m)
        assert 2 * D < F < 14 * D
        checks += 1

    # 4. Mod-M homomorphism & permutation invariance for p = 5, 7, 13
    # p = 5: 4 | (2k + l)
    p5_pool = [(1, 2), (3, 2), (5, 2), (2, 4), (4, 4), (1, 6)]
    for m in range(3, 8):
        w = [p5_pool[i % len(p5_pool)] for i in range(m)]
        K = circuit_odds(w)
        D = cut_den_signed(w)
        F = fall_sum(w)
        assert D % 5 == 0
        odd_k = sum(1 for k, _ in w if k % 2 == 1)
        rhs = (pow(3, K, 5) * 2 * odd_k) % 5
        assert F % 5 == rhs
        checks += 2

    # p = 7: k = 2t even and 3 | (t + l)
    p7_pool = [(2, 2), (4, 1), (6, 3), (2, 5), (4, 4)]
    for m in range(3, 8):
        w = [p7_pool[i % len(p7_pool)] for i in range(m)]
        K = circuit_odds(w)
        D = cut_den_signed(w)
        F = fall_sum(w)
        assert D % 7 == 0
        c1 = sum(1 for _, l in w if l % 3 == 1)
        c2 = sum(1 for _, l in w if l % 3 == 2)
        rhs = (pow(2, K // 2, 7) * (4 * c1 + 6 * c2)) % 7
        assert F % 7 == rhs
        checks += 2

    # p = 13: 12 | (l - 3k)
    p13_pool = [(1, 3), (2, 6), (3, 9), (5, 3), (9, 3), (4, 12)]
    for m in range(3, 7):
        w = [p13_pool[i % len(p13_pool)] for i in range(m)]
        K = circuit_odds(w)
        D = cut_den_signed(w)
        F = fall_sum(w)
        assert D % 13 == 0
        s = sum((1 - pow(2, -l, 13)) % 13 for _, l in w) % 13
        rhs = (pow(3, K, 13) * s) % 13
        assert F % 13 == rhs
        checks += 2

    # 4b. Quadratic reciprocity / order characterizations on 2^S - 3^K (K <= 25, S <= 40)
    for K in range(1, 26):
        p3 = 3 ** K
        for S in range(1, 41):
            p2 = 1 << S
            if p3 >= p2:
                continue
            D = p2 - p3
            assert (D % 5 == 0) == ((S + K) % 4 == 0)
            assert (D % 7 == 0) == (K % 2 == 0 and (S + K) % 3 == 0)
            assert (D % 13 == 0) == ((S + 8 * K) % 12 == 0)
            if D % 11 == 0:
                assert S % 2 == 0
            if D % 17 == 0:
                assert K % 2 == 0
            if D % 19 == 0:
                assert (S + K) % 2 == 0
            checks += 6

    # 4c. Boundary theorems: convergent-close reopening and mod-p blindness
    w_conv = [(5, 1), (7, 4), (5, 5)]
    D_conv = cut_den_signed(w_conv)
    assert D_conv == 5077565 and D_conv % 5 == 0 and fall_sum(w_conv) % 5 != 0
    for rot in range(3):
        wr = w_conv[rot:] + w_conv[:rot]
        qmin, _ = crt_lattice_params(wr[0][0], wr[-1][1])
        assert fall_sum(wr) >= qmin * D_conv
        checks += 1
    for t in range(1, 6):
        w5 = [(1, 2)] * (5 * t)
        assert cut_den_signed(w5) % 5 == 0 and fall_sum(w5) % 5 == 0
        w7 = [(2, 2)] * (7 * t)
        assert cut_den_signed(w7) % 7 == 0 and fall_sum(w7) % 7 == 0
        checks += 2

    # 5. Audit all 5 Wave 13D countermodels!
    print("=== WAVE 13D COUNTERMODEL AUDIT ===")
    # CM1: 3n - 1 cycles (valleys 1, 5, 17)
    for name, w in [
        ("3n-1 valley 5 [(1,1)]? no [(2,1)]", [(2, 1)]),
        ("3n-1 valley 17 [(4,1),(3,3)]", [(4, 1), (3, 3)]),
    ]:
        D_signed = cut_den_signed(w)
        F = fall_sum(w)
        print(f"  CM1 {name}: K={circuit_odds(w)}, S={circuit_steps(w)}, D_signed={D_signed} (<0), F={F}, |D| | F? {F % (-D_signed) == 0}")
        assert D_signed < 0
        assert F % (-D_signed) == 0
        checks += 2

    # CM2: 3n + 5 cycles (23, 187, 347) and 3n + 13 cycles (251, 283, 341)
    for d, x0, label in [
        (5, 23, "3n+5 (23)"),
        (5, 187, "3n+5 (187)"),
        (5, 347, "3n+5 (347)"),
        (13, 251, "3n+13 (251)"),
        (13, 283, "3n+13 (283)"),
        (13, 341, "3n+13 (341)"),
        (439, 4513, "3n+439 (4513)"),
    ]:
        w, valleys = trace_d_cycle(d, x0)
        K = circuit_odds(w)
        S = circuit_steps(w)
        D = cut_den_signed(w)
        F = fall_sum(w)
        assert D * (x0 + d) == d * F
        g = math.gcd(D, F)
        dmin = D // g
        k0, l_last = w[0][0], w[-1][1]
        q_min, step = crt_lattice_params(k0, l_last)
        excl0, r0 = in_crt_open_gap(F, D, k0, l_last, nontrivial=True)
        excl_any, r_any = in_integer_open_gap_any_cut(w, D, nontrivial=True)
        # Also check how many rotations have F < q_min * D
        below_cnt = 0
        max_k = max(k for k, _ in w)
        for rot in range(len(w)):
            wr = w[rot:] + w[:rot]
            _, rr = in_crt_open_gap(fall_sum(wr), D, wr[0][0], wr[-1][1], nontrivial=True)
            if rr == "below_qmin":
                below_cnt += 1
        print(
            f"  {label}: m={len(w)}, K={K}, S={S}, k0={k0}, l_last={l_last}, max_k={max_k}, "
            f"dmin={dmin}, F/D={(x0+d)/d:.4f}, q_min={q_min}, step={step}, "
            f"cut0={r0}, anyrot={r_any} ({below_cnt}/{len(w)} cuts below q_min)"
        )
        assert excl0 and excl_any
        checks += 2

    # CM4: Rational family (40,1),(1,23) -> D = 2^65 - 3^41
    w_rat = [(40, 1), (1, 23)]
    D_rat = cut_den_signed(w_rat)
    F_rat = fall_sum(w_rat)
    q_min_rat, step_rat = crt_lattice_params(40, 23)
    excl_rat, r_rat = in_crt_open_gap(F_rat, D_rat, 40, 23, nontrivial=True)
    print(
        f"  CM4 rational [(40,1),(1,23)]: K={circuit_odds(w_rat)}, S={circuit_steps(w_rat)}, "
        f"F/D={F_rat/D_rat:.4f}, q_min={q_min_rat}, cut0={r_rat}, dmin={D_rat // math.gcd(D_rat, F_rat)}"
    )
    assert r_rat == "below_qmin"
    checks += 1

    return checks


def main() -> None:
    t0 = time.perf_counter()
    thm_checks = verify_theorems_and_countermodels()

    print("\n=== EXACT ALL-WORD CENSUS (m = 3, 4, 5) ===")
    configs = [(3, 28), (4, 22), (5, 20)]
    total_checks = thm_checks
    for m, s_max in configs:
        tc = time.perf_counter()
        st = census_for_m(m, s_max)
        dt = time.perf_counter() - tc
        total_checks += st["v2_exact_checks"] + st["mod3_exact_checks"] + st["offset_ceiling_checks"]
        n = st["pos_nontrivial"]
        print(f"\n--- m = {m}, S <= {s_max} ({dt:.2f}s) ---")
        print(f"  total_words={st['total_words']:,}  pos_sign={st['pos_sign']:,}  neg_sign={st['neg_sign']:,}  trivial={st['trivial_words']}  pos_nontrivial={n:,}")
        print(f"  d=1 cycles: {st['d1_cycles']}  |  3n-1 cycles (neg sign): {st['neg_d1_cycles']}")
        print(f"  3n+5 cycles: {st['d5_cycles']}  |  3n+13 cycles: {st['d13_cycles']}  |  3n+439 cycles: {st['d439_cycles']}")
        print(f"  Cut-0 CRT filter:   below_qmin={st['cut0_below_qmin']:,} ({100*st['cut0_below_qmin']/n:.2f}%),  open_gap={st['cut0_open_gap']:,} ({100*st['cut0_open_gap']/n:.2f}%)")
        print(f"  Any-rot CRT filter: below_qmin={st['anyrot_below_qmin']:,} ({100*st['anyrot_below_qmin']/n:.2f}%),  open_gap={st['anyrot_open_gap']:,} ({100*st['anyrot_open_gap']/n:.2f}%)")
        print(f"  Any-rot F < 2^k0*D: {st['anyrot_below_2k0']:,} ({100*st['anyrot_below_2k0']/n:.2f}%)")
        print(f"  All-fall >= rise:   {st['anyrot_contractive_2']:,} ({100*st['anyrot_contractive_2']/n:.2f}%)")
        print(f"  Global l_max bound: {st['anyrot_fall_surplus']:,} ({100*st['anyrot_fall_surplus']/n:.2f}%)")
        print(f"  Small-prime fail (p<=23): {st['fail_any_small_prime']:,} ({100*st['fail_any_small_prime']/n:.2f}%)  breakdown={dict(sorted(st['fail_small_prime'].items()))}")
        print(f"  gcd(F, D) > 1:      {st['gcd_gt_1']:,} ({100*st['gcd_gt_1']/n:.2f}%)")
        print(f"  Nearest-int CRT pass: v2={st['nearest_int_hits_2k0']:,} ({100*st['nearest_int_hits_2k0']/n:.2f}%), mod3!=1={st['nearest_int_hits_3not1']:,} ({100*st['nearest_int_hits_3not1']/n:.2f}%), both={st['nearest_int_hits_both']:,} ({100*st['nearest_int_hits_both']/n:.2f}%)")
        print(f"  Fractional near-misses: <1%={st['tiny_frac_lt_1pct']:,} ({100*st['tiny_frac_lt_1pct']/n:.2f}%),  <0.1%={st['tiny_frac_lt_1permille']:,} ({100*st['tiny_frac_lt_1permille']/n:.2f}%)")
        if st["closest_miss"]:
            dist, D, w, F = st["closest_miss"]
            print(f"  Closest F/D miss: dist/D = {dist}/{D} = {dist/D:.3e}, w={w}")
        if st["smallest_dmin"]:
            dmin, w, D, F = st["smallest_dmin"]
            print(f"  Smallest d_min>1: d_min={dmin}, w={w}, D={D}, F={F}")
        print(f"  d_min <= 20 counts: {dict(sorted(st['dmin_counter'].items()))}")
        print(f"  below_qmin survivors by (K, S, D): {dict(sorted(st['survivor_ks'].items()))}")

    elapsed = time.perf_counter() - t0
    vm_hwm_kb = 0
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    vm_hwm_kb = int(line.split()[1])
                    break
    except OSError:
        vm_hwm_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"\nALL EXACT CHECKS PASSED ({total_checks:,} checks) in {elapsed:.2f}s, peak RSS (VmHWM) {vm_hwm_kb / 1024:.1f} MiB")


if __name__ == "__main__":
    main()
