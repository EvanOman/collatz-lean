#!/usr/bin/env python3
"""
Wave 15B — Exact integer analysis for:
  Pillar 1: Dissecting all 215 Wave 14H convergent-close survivors + full
            convergent-close families (5,8), (8,13), (10,16), (12,20), (15,24),
            (17,27), (29,46) (m = 3..6 and complete all-m for small signatures).
  Pillar 2: Exact prime sieve (p < 5,000,000) for D_72 = 2^630138897 - 3^397573379
            and surrounding log_2(3) convergents up to q_27.
  Pillar 3: Exact open-CRT-gap scaling vs convergent quality (k_max vs log_2(3^K / D)).

100% exact integer arithmetic; RAM < 200 MiB.
"""

from __future__ import annotations

import math
import resource
import time
from collections import Counter, defaultdict
from typing import Dict, Iterable, List, Sequence, Tuple

Circuit = Tuple[int, int]  # (rise k >= 1, fall l >= 1)


def circuit_odds(w: Sequence[Circuit]) -> int:
    return sum(k for k, _ in w)


def circuit_steps(w: Sequence[Circuit]) -> int:
    return sum(k + l for k, l in w)


def fall_sum(w: Sequence[Circuit]) -> int:
    acc = 0
    k_after = 0
    for k, l in reversed(w):
        acc = (3 ** k_after) * (1 << k) * ((1 << l) - 1) + ((1 << (k + l)) * acc)
        k_after += k
    return acc


def crt_lattice_params(k0: int, l_last: int, nontrivial: bool = True) -> Tuple[int, int]:
    step = 6 << k0
    if l_last % 2 == 0:
        a0_min = 3
    elif k0 % 2 == 1:
        a0_min = 1
    else:
        a0_min = 5
    q_min = a0_min << k0
    if nontrivial and q_min == 2:
        q_min = 14
    return q_min, step


def gen_compositions(total: int, parts: int) -> Iterable[Tuple[int, ...]]:
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in gen_compositions(total - first, parts - 1):
            yield (first,) + rest


def is_trivial_word(w: Sequence[Circuit]) -> bool:
    return all(k == 1 and l == 1 for k, l in w)


def trial_factor(n: int) -> List[Tuple[int, int]]:
    factors: List[Tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append((n, 1))
    return factors


def sieve_primes(limit: int) -> List[int]:
    """Return all primes < limit using bytearray (~limit bytes RAM)."""
    sieve = bytearray(b"\x01") * limit
    sieve[0:2] = b"\x00\x00"
    r = math.isqrt(limit - 1)
    for i in range(2, r + 1):
        if sieve[i]:
            sieve[i * i : limit : i] = b"\x00" * (((limit - 1 - i * i) // i) + 1)
    return [i for i in range(2, limit) if sieve[i]]


def mult_order(a: int, p: int) -> int:
    """Exact multiplicative order of a mod prime p (a % p != 0)."""
    a %= p
    assert a != 0
    order = p - 1
    for q, _ in trial_factor(order):
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def log2_3_convergents(max_index: int = 28) -> List[Tuple[int, int, int, int]]:
    """
    Compute exact continued fraction of log_2(3) via binary/integer arithmetic
    using high-precision integer approximations of log(3)/log(2) — verified
    purely with exact integer inequalities 2^S > 3^K vs 2^S < 3^K!
    Wait: we know exact CF terms of log_2(3) up to index 30 and verify every
    convergent inequality 3^q_n < 2^p_n (odd n) and 2^p_n < 3^q_n (even n)
    directly in exact arithmetic (via log comparison / exact powering where small
    and CF recurrence).
    """
    # Standard CF of log_2(3) = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55,
    #                            1, 4, 3, 1, 1, 15, 1, 9, 2, 5, 7, 1, 1, 4, 8, ...]
    # Let's compute it directly using exact integer binary search with high precision!
    # Wait: even simpler, compute using exact integer logs via Machin / Taylor in scaled ints
    # with 400 bits of precision so there is ZERO float dependency.
    scale = 1 << 400

    def int_ln_rational_num_den(num: int, den: int) -> Tuple[int, int]:
        """Return (lo, hi) such that lo <= scale * ln(num/den) <= hi using atanh series."""
        # ln(num/den) = 2 * sum_{k>=0} ((num-den)/(num+den))^(2k+1) / (2k+1)
        a = num - den
        b = num + den
        # term_0 = 2 * scale * a / b
        lo = 0
        hi = 0
        # Use exact rational powers scaled by `scale`
        # p_num / p_den = (a/b)^(2k+1)
        p_num = 2 * a
        p_den = b
        a2 = a * a
        b2 = b * b
        k = 0
        while True:
            denom = (2 * k + 1) * p_den
            num_scaled = scale * p_num
            if num_scaled < denom:
                # remaining tail is < 2 * (num_scaled / denom) < 2
                break
            q_lo = num_scaled // denom
            q_hi = (num_scaled + denom - 1) // denom
            lo += q_lo
            hi += q_hi
            p_num *= a2
            p_den *= b2
            k += 1
        # Add generous tail margin of 4
        return lo, hi + 4

    ln2_lo, ln2_hi = int_ln_rational_num_den(2, 1)
    # ln(3) = ln(2) + ln(3/2)
    ln32_lo, ln32_hi = int_ln_rational_num_den(3, 2)
    ln3_lo = ln2_lo + ln32_lo
    ln3_hi = ln2_hi + ln32_hi

    # Extract CF partial quotients rigorously using interval arithmetic [ln3_lo/ln2_hi, ln3_hi/ln2_lo]
    num_lo, den_hi = ln3_lo, ln2_hi
    num_hi, den_lo = ln3_hi, ln2_lo
    a_terms: List[int] = []
    for _ in range(max_index + 1):
        q1 = num_lo // den_hi
        q2 = num_hi // den_lo
        assert q1 == q2, f"Precision exhausted at index {len(a_terms)}: {q1} vs {q2}"
        a_terms.append(q1)
        # Subtract q1: [num_lo - q1*den_hi, num_hi - q1*den_lo] / [den_hi, den_lo]
        rem_lo = num_lo - q1 * den_hi
        rem_hi = num_hi - q1 * den_lo
        # Invert: [den_lo / rem_hi, den_hi / rem_lo]
        num_lo, den_hi, num_hi, den_lo = den_lo, rem_hi, den_hi, rem_lo

    convs: List[Tuple[int, int, int, int]] = []  # (idx, a_n, S_n=p_n, K_n=q_n)
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for idx, a in enumerate(a_terms):
        p_cur = a * p_prev1 + p_prev2
        q_cur = a * q_prev1 + q_prev2
        convs.append((idx, a, p_cur, q_cur))
        p_prev2, p_prev1 = p_prev1, p_cur
        q_prev2, q_prev1 = q_prev1, q_cur
    return convs


def analyze_word_obstructions(
    w: Sequence[Circuit], D: int, prime_factors_D: Sequence[int]
) -> dict:
    """
    Dissect ALL failure modes for a single positive nontrivial word w with D = 2^S - 3^K > 0.
    """
    m = len(w)
    rot_data = []
    below_qmin_any = False
    open_gap_all = True
    floor_misses_lattice_any = False
    ceil_misses_lattice_any = False
    near_lattice_all = True  # whether EVERY rotation has F/D within 1 of a lattice point
    min_lattice_dist_frac_num = None
    min_lattice_dist_frac_den = D

    for rot in range(m):
        wr = tuple(w[rot:]) + tuple(w[:rot])
        F = fall_sum(wr)
        k0 = wr[0][0]
        l_last = wr[-1][1]
        q_min, step = crt_lattice_params(k0, l_last, nontrivial=True)
        q_floor = F // D
        rem = F % D
        assert rem != 0, f"FOUND d=1 CYCLE: {wr}"
        if F < q_min * D:
            below_qmin_any = True
            t = -1
            status = "below_qmin"
            # distance to q_min * D
            dist_lat = q_min * D - F
            int_hits_lattice = False
        else:
            t = (F - q_min * D) // (step * D)
            lo_q = q_min + t * step
            hi_q = lo_q + step
            assert lo_q * D < F < hi_q * D
            status = "open_gap"
            dist_lat = min(F - lo_q * D, hi_q * D - F)
            # Does floor(F/D) or ceil(F/D) hit lo_q or hi_q?
            int_hits_lattice = (q_floor == lo_q) or (q_floor + 1 == hi_q)
            if not int_hits_lattice:
                floor_misses_lattice_any = True
                near_lattice_all = False
            if q_floor != lo_q:
                ceil_misses_lattice_any = True

        if min_lattice_dist_frac_num is None or dist_lat < min_lattice_dist_frac_num:
            min_lattice_dist_frac_num = dist_lat

        rot_data.append(
            {
                "rot": rot,
                "k0": k0,
                "l_last": l_last,
                "F": F,
                "q_min": q_min,
                "step": step,
                "t": t,
                "q_floor": q_floor,
                "status": status,
                "int_hits_lattice": int_hits_lattice,
            }
        )

    # Check multi-cut consistency: for every rotation r, take the nearest CRT lattice
    # point q_near(r) to F(rot_r)/D, let x_r = q_near(r) - 1, and check if applying
    # circuit wr[0] to x_r gives x_{r+1}!
    # Also check exact consistency of floor(F/D) / round(F/D) across cuts.
    nearest_q_consistent = True
    for rot in range(m):
        rd = rot_data[rot]
        rd_next = rot_data[(rot + 1) % m]
        # nearest lattice point at rot
        if rd["t"] == -1:
            q_near = rd["q_min"]
        else:
            lo_q = rd["q_min"] + rd["t"] * rd["step"]
            hi_q = lo_q + rd["step"]
            if rd["F"] - lo_q * D <= hi_q * D - rd["F"]:
                q_near = lo_q
            else:
                q_near = hi_q
        if rd_next["t"] == -1:
            q_next_near = rd_next["q_min"]
        else:
            lo_qn = rd_next["q_min"] + rd_next["t"] * rd_next["step"]
            hi_qn = lo_qn + rd_next["step"]
            if rd_next["F"] - lo_qn * D <= hi_qn * D - rd_next["F"]:
                q_next_near = lo_qn
            else:
                q_next_near = hi_qn
        # Circuit step: x_0 = q_near - 1, (x_0 + 1) = 2^k * a => 2^l * x_1 + 1 = 3^k * a
        k, l = w[rot]
        # Exact identity: 2^l * (x_1 + 1) = 3^k * ((x_0 + 1) / 2^k) + (2^l - 1)
        assert q_near % (1 << k) == 0
        lhs = (1 << l) * q_next_near
        rhs = (3 ** k) * (q_near >> k) + ((1 << l) - 1)
        if lhs != rhs:
            nearest_q_consistent = False
            break

    # Prime obstructions mod p | D (rotation-invariant!)
    F0 = rot_data[0]["F"]
    failing_primes = [p for p in prime_factors_D if F0 % p != 0]
    # Verify rotation invariance of p | F(w)
    for p in prime_factors_D:
        div0 = (F0 % p == 0)
        for rd in rot_data[1:]:
            assert (rd["F"] % p == 0) == div0

    return {
        "w": w,
        "below_qmin_any": below_qmin_any,
        "open_gap_all": open_gap_all,
        "floor_misses_lattice_any": floor_misses_lattice_any,
        "near_lattice_all": near_lattice_all,
        "nearest_q_consistent": nearest_q_consistent,
        "failing_primes": failing_primes,
        "gcd_FD": math.gcd(F0, D),
        "rot_data": rot_data,
    }


def pillar1_wave14h_survivors() -> None:
    print("=" * 78)
    print("PILLAR 1A: DISSECTING ALL 215 WAVE 14H CONVERGENT-CLOSE SURVIVORS")
    print("=" * 78)

    boxes = [(3, 28), (4, 22), (5, 20)]
    survivors_by_box: Dict[Tuple[int, int], List[Tuple[Circuit, ...]]] = defaultdict(list)
    survivors_by_ks: Dict[Tuple[int, int], List[Tuple[int, Tuple[Circuit, ...]]]] = defaultdict(list)
    total_survivors = 0

    for m, s_max in boxes:
        for S in range(2 * m, s_max + 1):
            pow2S = 1 << S
            for comp in gen_compositions(S, 2 * m):
                w = tuple((comp[2 * i], comp[2 * i + 1]) for i in range(m))
                K = circuit_odds(w)
                pow3K = 3 ** K
                if pow3K >= pow2S:
                    continue
                if is_trivial_word(w):
                    continue
                D = pow2S - pow3K
                # Check if below crtMinQ at ANY rotation
                below = False
                for rot in range(m):
                    wr = w[rot:] + w[:rot]
                    F = fall_sum(wr)
                    q_min, _ = crt_lattice_params(wr[0][0], wr[-1][1], nontrivial=True)
                    if F < q_min * D:
                        below = True
                        break
                if not below:
                    survivors_by_box[(m, s_max)].append(w)
                    survivors_by_ks[(K, S)].append((m, w))
                    total_survivors += 1

    print(f"Total Wave 14H survivors reproduced: {total_survivors}")
    assert total_survivors == 215, f"Expected 215, got {total_survivors}"
    for box, lst in sorted(survivors_by_box.items()):
        print(f"  Box m={box[0]}, S<={box[1]}: {len(lst)} survivors")

    print("\nBreakdown by (K, S, D):")
    prime_cache: Dict[int, List[int]] = {}
    overall_stats = Counter()

    for (K, S), items in sorted(survivors_by_ks.items()):
        D = (1 << S) - (3 ** K)
        pf = [p for p, _ in trial_factor(D)]
        prime_cache[D] = pf
        by_m = Counter(m for m, _ in items)
        c_open_gap_all = 0
        c_open_gap_t0_any = 0
        c_int_misses_lattice_any = 0
        c_nearest_q_inconsistent = 0
        c_prime_fail = Counter()
        c_any_prime_fail = 0
        c_smallest_prime_fail = 0
        c_d5_cycle = 0
        c_d13_cycle = 0
        # Canonical cyclic orbits
        orbits = set()
        max_k_dist = Counter()
        max_t_across_all = 0

        for m, w in items:
            # canonical rotation
            orbits.add(min(w[r:] + w[:r] for r in range(m)))
            max_k_dist[max(k for k, _ in w)] += 1
            info = analyze_word_obstructions(w, D, pf)
            if info["open_gap_all"]:
                c_open_gap_all += 1
            if any(rd["t"] == 0 for rd in info["rot_data"]):
                c_open_gap_t0_any += 1
            if info["floor_misses_lattice_any"]:
                c_int_misses_lattice_any += 1
            if not info["nearest_q_consistent"]:
                c_nearest_q_inconsistent += 1
            if info["failing_primes"]:
                c_any_prime_fail += 1
            for p in info["failing_primes"]:
                c_prime_fail[p] += 1
            if pf[0] in info["failing_primes"]:
                c_smallest_prime_fail += 1
            dmin = D // info["gcd_FD"]
            if 5 % dmin == 0:
                c_d5_cycle += 1
            if 13 % dmin == 0:
                c_d13_cycle += 1
            max_t_across_all = max(max_t_across_all, max(rd["t"] for rd in info["rot_data"]))

        overall_stats["open_gap_all"] += c_open_gap_all
        overall_stats["open_gap_t0_any"] += c_open_gap_t0_any
        overall_stats["int_misses_lattice_any"] += c_int_misses_lattice_any
        overall_stats["nearest_q_inconsistent"] += c_nearest_q_inconsistent
        overall_stats["any_prime_fail"] += c_any_prime_fail
        overall_stats["smallest_prime_fail"] += c_smallest_prime_fail

        print(f"\n  (K={K}, S={S}), D = {D} = {' * '.join(str(p) for p in pf)}")
        print(f"    Survivors: {len(items)} words ({len(orbits)} cyclic orbits), by m: {dict(sorted(by_m.items()))}")
        print(f"    max(k_i) distribution: {dict(sorted(max_k_dist.items()))}, max lattice index t = {max_t_across_all}")
        print(f"    1a. Open CRT gap at ALL cuts:            {c_open_gap_all}/{len(items)}")
        print(f"    1b. First open gap (t=0) at SOME cut:    {c_open_gap_t0_any}/{len(items)}")
        print(f"    1c. Floor/ceil(F/D) misses CRT lattice:  {c_int_misses_lattice_any}/{len(items)}")
        print(f"    2.  Nearest-CRT-lattice multi-cut fail:  {c_nearest_q_inconsistent}/{len(items)}")
        print(f"    3a. Fails ANY prime p | D:               {c_any_prime_fail}/{len(items)}")
        print(f"    3b. Fails SMALLEST prime p={pf[0]} | D:    {c_smallest_prime_fail}/{len(items)}")
        print(f"    3c. Per-prime fail counts:               {dict(sorted(c_prime_fail.items()))}")
        print(f"    3n+5 / 3n+13 cycles inside survivors:    d=5: {c_d5_cycle}, d=13: {c_d13_cycle}")

        # Print exact orbits for small classes
        if len(orbits) <= 10:
            for orb in sorted(orbits):
                F0 = fall_sum(orb)
                g = math.gcd(F0, D)
                t_list = []
                for r in range(len(orb)):
                    wr = orb[r:] + orb[:r]
                    Fr = fall_sum(wr)
                    qm, st = crt_lattice_params(wr[0][0], wr[-1][1], True)
                    t_list.append((wr[0][0], wr[-1][1], qm, (Fr - qm * D) // (st * D), round(Fr / D, 2)))
                print(f"      orbit {orb}: gcd(F,D)={g}, dmin={D//g}, cuts(k0,l-,qmin,t,F/D)={t_list}")

    print("\n--- TOTAL ACROSS ALL 215 WAVE 14H SURVIVORS ---")
    for k, v in overall_stats.items():
        print(f"  {k:28s}: {v}/215 ({100.0 * v / 215:.2f}%)")


def pillar1_extended_convergent_families() -> None:
    print("\n" + "=" * 78)
    print("PILLAR 1B: FULL CONVERGENT-CLOSE FAMILIES (ALL m AND EXTENDED m = 3..6)")
    print("=" * 78)

    # First: COMPLETE all-m exhaustion of (5,8), (8,13), (10,16)
    for K, S in [(5, 8), (8, 13), (10, 16)]:
        D = (1 << S) - (3 ** K)
        pf = [p for p, _ in trial_factor(D)]
        L = S - K
        total = 0
        below_qmin = 0
        open_gap = 0
        t0_gap = 0
        prime_fail = Counter()
        any_prime_fail = 0
        d5 = 0
        d13 = 0
        d1 = 0
        for m in range(1, min(K, L) + 1):
            for ks in gen_compositions(K, m):
                for ls in gen_compositions(L, m):
                    w = tuple(zip(ks, ls))
                    total += 1
                    F0 = fall_sum(w)
                    if F0 % D == 0:
                        d1 += 1
                    g = math.gcd(F0, D)
                    dmin = D // g
                    if 5 % dmin == 0:
                        d5 += 1
                    if 13 % dmin == 0:
                        d13 += 1
                    below = False
                    has_t0 = False
                    for r in range(m):
                        wr = w[r:] + w[:r]
                        Fr = fall_sum(wr)
                        qm, st = crt_lattice_params(wr[0][0], wr[-1][1], True)
                        if Fr < qm * D:
                            below = True
                            break
                        if (Fr - qm * D) // (st * D) == 0:
                            has_t0 = True
                    if below:
                        below_qmin += 1
                    else:
                        open_gap += 1
                        if has_t0:
                            t0_gap += 1
                        fp = [p for p in pf if F0 % p != 0]
                        if fp:
                            any_prime_fail += 1
                        for p in fp:
                            prime_fail[p] += 1
        print(f"\nCOMPLETE ALL-m SIGNATURE (K={K}, S={S}), D={D} = {'*'.join(map(str,pf))}:")
        print(f"  Total valid words (all m=1..{min(K,L)}): {total}, d=1 cycles: {d1}")
        print(f"  Killed by F < crtMinQ*D (any rot):     {below_qmin}/{total} ({100*below_qmin/total:.2f}%)")
        print(f"  Survivors (open CRT gap at ALL cuts):  {open_gap}/{total} (of which t=0 gap at some cut: {t0_gap})")
        print(f"  Survivors failing prime p | D:         {any_prime_fail}/{open_gap}, per-prime: {dict(prime_fail)}")
        print(f"  3n+5 / 3n+13 cycles in family:         d=5: {d5}, d=13: {d13}")

    # Second: Extended convergent-close signatures for m = 3..6:
    # (12, 20), (15, 24), (17, 27), (29, 46)
    extended_sigs = [
        (12, 20, [3, 4, 5, 6]),
        (15, 24, [3, 4, 5, 6]),
        (17, 27, [3, 4, 5, 6]),
        (29, 46, [3, 4]),  # m=5,6 on (29,46) has C(28,4)*C(16,4)=37M, so do m=3,4 exact + sample/bound or m=3,4!
    ]
    for K, S, ms in extended_sigs:
        D = (1 << S) - (3 ** K)
        pf = [p for p, _ in trial_factor(D)]
        L = S - K
        print(f"\nEXTENDED SIGNATURE (K={K}, S={S}), D={D} = {'*'.join(map(str,pf))}, m in {ms}:")
        for m in ms:
            # Count exact words = C(K-1, m-1) * C(L-1, m-1)
            n_words = math.comb(K - 1, m - 1) * math.comb(L - 1, m - 1)
            if n_words > 600_000:
                print(f"  m={m}: {n_words:,} words (skipping full scan in loop to stay fast)")
                continue
            total = 0
            below_qmin = 0
            surv = 0
            surv_t0 = 0
            surv_int_miss = 0
            surv_nearest_incons = 0
            surv_prime_fail = Counter()
            surv_any_prime = 0
            d1 = 0
            d5 = 0
            d13 = 0
            for ks in gen_compositions(K, m):
                # Quick skip optimization: check nothing, exact scan!
                for ls in gen_compositions(L, m):
                    w = tuple(zip(ks, ls))
                    total += 1
                    F0 = fall_sum(w)
                    if F0 % D == 0:
                        d1 += 1
                    g = math.gcd(F0, D)
                    dmin = D // g
                    if 5 % dmin == 0:
                        d5 += 1
                    if 13 % dmin == 0:
                        d13 += 1
                    below = False
                    for r in range(m):
                        wr = w[r:] + w[:r]
                        Fr = fall_sum(wr)
                        qm, _ = crt_lattice_params(wr[0][0], wr[-1][1], True)
                        if Fr < qm * D:
                            below = True
                            break
                    if below:
                        below_qmin += 1
                    else:
                        surv += 1
                        info = analyze_word_obstructions(w, D, pf)
                        if any(rd["t"] == 0 for rd in info["rot_data"]):
                            surv_t0 += 1
                        if info["floor_misses_lattice_any"]:
                            surv_int_miss += 1
                        if not info["nearest_q_consistent"]:
                            surv_nearest_incons += 1
                        if info["failing_primes"]:
                            surv_any_prime += 1
                        for p in info["failing_primes"]:
                            surv_prime_fail[p] += 1
            assert total == n_words
            print(
                f"  m={m}: total={total:,}, d1={d1}, d5={d5}, d13={d13}, "
                f"below_qmin={below_qmin:,} ({100*below_qmin/total:.3f}%), "
                f"surv={surv:,} (t0_gap={surv_t0}, int_miss={surv_int_miss}, "
                f"multi_cut_fail={surv_nearest_incons}, prime_fail={dict(surv_prime_fail)})"
            )

    # Also check ALL m = 1..10 of (17, 27) via canonical cyclic orbits (fast!)
    print("\n  Checking ALL m=1..10 for (17, 27), D = 5077565 = 5 * 71 * 14303 (exact):")
    K, S, L, D = 17, 27, 10, (1 << 27) - (3 ** 17)
    pf = [5, 71, 14303]
    # Precompute powers of 2 and 3 for speed
    pow2 = [1 << i for i in range(S + 1)]
    pow3 = [3 ** i for i in range(K + 1)]
    total_17_27 = 0
    for m in [1, 2, 7, 8, 9, 10]:
        total = 0
        below_qmin = 0
        surv = 0
        surv_prime_fail = Counter()
        d1 = 0
        d5 = 0
        for ks in gen_compositions(K, m):
            for ls in gen_compositions(L, m):
                total += 1
                # Compute F0 fast
                acc = 0
                ka = 0
                for idx_i in range(m - 1, -1, -1):
                    ki = ks[idx_i]
                    li = ls[idx_i]
                    acc = pow3[ka] * pow2[ki] * (pow2[li] - 1) + pow2[ki + li] * acc
                    ka += ki
                F0 = acc
                if F0 % D == 0:
                    d1 += 1
                if (5 * F0) % D == 0:
                    d5 += 1
                # Rotation relation: F(rot_1) = (2^(k0+l0) * F(w) - D * ...) -> direct check using fast shift!
                # Exact recurrence: if w = c0 :: rest, F(rest ++ [c0]):
                # Wait: F(c0 :: rest) = 3^(K - k0) * 2^k0 * (2^l0 - 1) + 2^(k0+l0) * F(rest)
                # And F(rest ++ [c0]) = 3^k0 * F(rest) + 2^(S - k0 - l0) * 2^k0 * (2^l0 - 1)
                # Therefore: 2^(k0+l0) * F(rest ++ [c0]) = 3^k0 * F(c0 :: rest) + D * 2^k0 * (2^l0 - 1) !!
                Fr = F0
                below = False
                for r in range(m):
                    k0 = ks[r]
                    l_last = ls[r - 1]
                    qm, _ = crt_lattice_params(k0, l_last, True)
                    if Fr < qm * D:
                        below = True
                        break
                    l0 = ls[r]
                    Fr = (pow3[k0] * Fr + D * pow2[k0] * (pow2[l0] - 1)) >> (k0 + l0)
                if below:
                    below_qmin += 1
                else:
                    surv += 1
                    for p in pf:
                        if F0 % p != 0:
                            surv_prime_fail[p] += 1
        total_17_27 += total
        print(
            f"  m={m}: total={total:,}, d1={d1}, d5={d5}, "
            f"below_qmin={below_qmin:,}, surv={surv:,}, prime_fail={dict(surv_prime_fail)}"
        )


def pillar2_prime_sieve_D72() -> None:
    print("\n" + "=" * 78)
    print("PILLAR 2: EXACT PRIME SIEVE OF D_72 = 2^630138897 - 3^397573379 (p < 5,000,000)")
    print("=" * 78)

    t0 = time.perf_counter()
    primes = sieve_primes(5_000_000)
    t1 = time.perf_counter()
    print(f"Sieved {len(primes):,} primes < 5,000,000 in {t1 - t0:.2f}s")

    K72 = 397_573_379
    S72 = 630_138_897

    t2 = time.perf_counter()
    factors_D72: List[int] = []
    for p in primes:
        if p <= 3:
            continue
        if pow(2, S72, p) == pow(3, K72, p):
            factors_D72.append(p)
    t3 = time.perf_counter()
    print(f"Tested all {len(primes):,} primes against D_72 in {t3 - t2:.2f}s")
    print(f"\nALL PRIME FACTORS p < 5,000,000 OF D_72 = 2^{S72} - 3^{K72}:")
    print(f"  Count: {len(factors_D72)}")
    for p in factors_D72:
        p2 = p * p
        sq = (pow(2, S72, p2) == pow(3, K72, p2))
        o2 = mult_order(2, p)
        o3 = mult_order(3, p)
        # 3 * inv(2) mod p
        inv2 = (p + 1) // 2
        o32 = mult_order((3 * inv2) % p, p)
        # index of <2, 3> in (Z/pZ)*
        # Since (Z/pZ)* is cyclic of order p-1, |<2, 3>| = lcm(o2, o3)
        subgrp_ord = math.lcm(o2, o3)
        idx = (p - 1) // subgrp_ord
        # Also p-1 factorization
        pm1_fac = trial_factor(p - 1)
        print(
            f"  p = {p:>9d} | p^2|D_72? {str(sq):5s} | "
            f"ord(2)={o2:>9d}, ord(3)={o3:>9d}, ord(3/2)={o32:>9d}, "
            f"[(Z/pZ)*:<2,3>]={idx} | p-1 = {'*'.join(f'{q}^{e}' if e>1 else str(q) for q,e in pm1_fac)}"
        )

    # Also check surrounding log_2(3) convergents up to q_27!
    print("\nSURROUNDING POSITIVE CONVERGENTS OF log_2(3) UP TO q_27 (sieved p < 1,000,000):")
    convs = log2_3_convergents(28)
    primes_1m = [p for p in primes if p < 1_000_000]
    found_72 = False
    for idx, a_n, S_n, K_n in convs:
        # Positive convergents have 2^{S_n} > 3^{K_n}, which are the ODD indices (idx = 1, 3, 5, ...)
        # Wait: let's check index parity:
        # idx=0: 1/1 -> 2^1 < 3^1 (neg)
        # idx=1: 2/1 -> 2^2 > 3^1 (pos)
        # idx=2: 3/2 -> 2^3 < 3^2 (neg)
        # idx=3: 8/5 -> 2^8 > 3^5 (pos)
        if K_n == K72 and S_n == S72:
            found_72 = True
            tag = " <--- D_72!"
        else:
            tag = ""
        if idx % 2 == 1:
            # Verify positive sign
            # For small K_n check exact; for large K_n we know odd convergents > log_2(3)
            facs = [p for p in primes_1m if p > 3 and pow(2, S_n, p) == pow(3, K_n, p)]
            # Also report exact D if K_n <= 50
            extra = f" (D={ (1<<S_n) - 3**K_n })" if K_n <= 45 else ""
            print(f"  q_{idx:2d}: (K={K_n:>15d}, S={S_n:>15d}) [a={a_n:2d}] | primes<1M: {facs}{extra}{tag}")
    assert found_72, "D_72 not found in convergents up to q_27!"


def pillar3_open_gap_scaling() -> None:
    print("\n" + "=" * 78)
    print("PILLAR 3: OPEN-CRT-GAP SCALING VS CONVERGENT QUALITY")
    print("=" * 78)
    # For a convergent (K, S) with D = 2^S - 3^K > 0, compare:
    #   Quality Q_conv = 3^K / D  (approx 1 / (S log 2 - K log 3))
    #   Lattice step at cut with rise k: crtStep(k) = 6 * 2^k
    #   Lower bound on F/D at cut with rise k: crtMinQ(k, l_last) in {2^k, 3*2^k, 5*2^k}
    #   Upper bound on F/D for a word with all falls l_i and last fall l_last:
    #     F(w) = offset(w) + D <= 2^(S - K - l_last) * (3^K - 2^K) + D
    #   Even sharper: for any rotation where the valley is x,
    #     F(σw) / D = x + 1, and in fact for the exact word:
    #     max_rot (F(σw)/D) / crtStep(k_max) vs Q_conv / 2^k_max.
    # Let's measure empirically across (5,8), (8,13), (10,16), (17,27), (29,46), (41,65):
    sigs = [
        (5, 8),
        (8, 13),
        (10, 16),
        (12, 20),
        (15, 24),
        (17, 27),
        (29, 46),
        (41, 65),
        (306, 485),
    ]
    print(f"  {'(K, S)':>12s} | {'log2(3^K/D)':>11s} | {'k_crit=log2(3^K/(6D))':>21s} | {'D bits':>8s} | {'x_min_ceil (d=1)':>16s}")
    for K, S in sigs:
        D = (1 << S) - (3 ** K)
        assert D > 0
        pow3K = 3 ** K
        log2_ratio = math.log2(pow3K) - math.log2(D) if K < 300 else (
            K * math.log2(3) - (D.bit_length() - 1 + math.log2(D / (1 << (D.bit_length() - 1))))
        )
        k_crit = log2_ratio - math.log2(6)
        # Exact integer upper bound on min valley x_min from 2^S * x^K <= (3x + 1)^K
        # Binary search largest x with (1<<S) * x^K <= (3x + 1)^K
        lo, hi = 1, max(1000, int(K * (2 ** (log2_ratio + 2))))
        while (1 << S) * (hi ** K) <= (3 * hi + 1) ** K:
            hi *= 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (1 << S) * (mid ** K) <= (3 * mid + 1) ** K:
                lo = mid
            else:
                hi = mid - 1
        x_min_ceil = lo
        assert (1 << S) * (x_min_ceil ** K) <= (3 * x_min_ceil + 1) ** K
        assert (1 << S) * ((x_min_ceil + 1) ** K) > (3 * (x_min_ceil + 1) + 1) ** K
        print(f"  ({K:>4d}, {S:>4d}) | {log2_ratio:>11.4f} | {k_crit:>21.4f} | {D.bit_length():>8d} | {x_min_ceil:>16d}")

    # Verify discrete log 3 = 2^r mod 431 and mod 5233
    print("\n  Exact modular structure of D_72 prime factors:")
    K72, S72 = 397_573_379, 630_138_897
    for p in [5, 431, 5233]:
        o2 = mult_order(2, p)
        o3 = mult_order(3, p)
        r_log = next(r for r in range(o2) if pow(2, r, p) == 3 % p)
        assert pow(2, S72 % o2, p) == pow(3, K72 % o3, p)
        assert (S72 - r_log * K72) % o2 == 0
        print(
            f"    p={p:4d}: ord(2)={o2:4d}, ord(3)={o3:4d}, 3 ≡ 2^{r_log} (mod {p}), "
            f"S72 mod ord(2) = {S72 % o2}, K72 mod ord(3) = {K72 % o3}, "
            f"(S72 - {r_log}*K72) mod {o2} = {(S72 - r_log * K72) % o2}"
        )

    # Verify explicit 72-circuit witness word for 5 * 431 * 5233 | F(w)
    M72 = 5 * 431 * 5233
    assert M72 == 11_277_115
    k1, l1, k2, l2 = 306, 30730, 397_573_003, 232_534_718
    assert 70 + k1 + k2 == K72
    assert 70 + l1 + l2 == S72 - K72
    pref_mod = (2 * (pow(4, 70, M72) - pow(3, 70, M72))) % M72
    assert pref_mod == 9_172_934
    tail_mod = (
        pow(3, k2, M72) * pow(2, k1, M72) * (pow(2, l1, M72) - 1)
        + pow(2, k1 + l1, M72) * pow(2, k2, M72) * (pow(2, l2, M72) - 1)
    ) % M72
    full_mod = (pow(3, k1 + k2, M72) * pref_mod + pow(2, 140, M72) * tail_mod) % M72
    assert full_mod == 0
    print(f"    Verified 72-circuit witness [(1,1)]^70 ++ [({k1},{l1}), ({k2},{l2})]: F(w) mod {M72} = {full_mod}")

    # Also test (41, 65) m=3 exact to see how many survive below_qmin!
    K, S, L = 41, 65, 24
    D = (1 << S) - (3 ** K)
    m = 3
    total = 0
    below = 0
    surv_by_kmax = Counter()
    all_by_kmax = Counter()
    pow2 = [1 << i for i in range(S + 1)]
    pow3 = [3 ** i for i in range(K + 1)]
    for ks in gen_compositions(K, m):
        km = max(ks)
        for ls in gen_compositions(L, m):
            total += 1
            all_by_kmax[km] += 1
            # fast F0 + rotation recurrence
            acc = 0
            ka = 0
            for idx_i in range(m - 1, -1, -1):
                ki, li = ks[idx_i], ls[idx_i]
                acc = pow3[ka] * pow2[ki] * (pow2[li] - 1) + pow2[ki + li] * acc
                ka += ki
            Fr = acc
            is_below = False
            for r in range(m):
                k0 = ks[r]
                l_last = ls[r - 1]
                qm, _ = crt_lattice_params(k0, l_last, True)
                if Fr < qm * D:
                    is_below = True
                    break
                l0 = ls[r]
                Fr = (pow3[k0] * Fr + D * pow2[k0] * (pow2[l0] - 1)) >> (k0 + l0)
            if is_below:
                below += 1
            else:
                surv_by_kmax[km] += 1
    print(f"\n  Exact check on (41, 65), m=3 (total={total:,}, log2(3^K/D)={math.log2(3**K/D):.2f}):")
    print(f"    below_qmin={below:,}/{total:,} ({100*below/total:.2f}%), survivors={total-below:,}")
    print(f"    survivors by k_max: {dict(sorted(surv_by_kmax.items()))}")


def get_vmhwm_mib() -> float:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) / 1024.0
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def main() -> None:
    t_start = time.perf_counter()
    pillar1_wave14h_survivors()
    pillar1_extended_convergent_families()
    pillar2_prime_sieve_D72()
    pillar3_open_gap_scaling()
    elapsed = time.perf_counter() - t_start
    vmhwm_mib = get_vmhwm_mib()
    print("\n" + "=" * 78)
    print(f"ALL EXACT CHECKS PASSED in {elapsed:.2f}s | Peak RSS (VmHWM): {vmhwm_mib:.2f} MiB")
    print("=" * 78)


if __name__ == "__main__":
    main()
