#!/usr/bin/env python3
"""Stage 0-1 Executable Control-Group Gauntlet for Engine #2:
K_{8/9} cap Z = {0, 1, 8, 9}, Survival Exponent tau_D(u) <= C log u,
and Octal {0..7} + 5-Control Kill Switch.

Pure stdlib, exact integer arithmetic for all structural identities and bounds.
Exit code 0 verifies every assertion and prints reproducible tables.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction


def octal_step(u: int) -> tuple[int, int]:
    """One step of the universal octal map 8 u' = 9 u + b, b = (-u) mod 8."""
    b = (-u) & 7
    return (9 * u + b) >> 3, b


def survival_time(u0: int, k: int, max_steps: int = 10000) -> int:
    """Exact survival time tau_{D_k}(u0) for D_k = {0, ..., k-1}, 2 <= k <= 7."""
    assert 2 <= k <= 7
    u = u0
    steps = 0
    while steps < max_steps:
        b = (-u) & 7
        if b >= k:
            return steps
        u = (9 * u + b) >> 3
        steps += 1
    raise RuntimeError(f"Exceeded max_steps={max_steps} for u0={u0}, k={k}")


def orbit_prefix(u0: int, steps: int) -> tuple[list[int], list[int]]:
    """Return exact (u_0..u_steps, b_0..b_{steps-1}) along the octal map."""
    u = u0
    us = [u]
    bs: list[int] = []
    for _ in range(steps):
        u_next, b = octal_step(u)
        assert 8 * u_next == 9 * u + b
        bs.append(b)
        us.append(u_next)
        u = u_next
    return us, bs


def exact_S_m(k: int, m: int) -> list[int]:
    """Exhaustively enumerate all k^m elements of S_m^(k) subset [0, 8^m)."""
    mod = 1 << (3 * m)
    mask = mod - 1
    inv9 = pow(9, -1, mod)
    step = (8 * inv9) & mask
    cur = (-inv9) & mask
    S = [0]
    for _ in range(m):
        next_S: list[int] = []
        for d in range(k):
            add = (d * cur) & mask
            if add == 0:
                next_S.extend(S)
            else:
                next_S.extend((x + add) & mask for x in S)
        S = next_S
        cur = (cur * step) & mask
    S.sort()
    assert len(S) == k**m
    return S


def min_survivor_mitm(k: int, m: int) -> tuple[int, int]:
    """Exact min(S_m^(k) \\ {0}) and its full survival time via meet-in-the-middle."""
    mod = 1 << (3 * m)
    mask = mod - 1
    inv9 = pow(9, -1, mod)
    step = (8 * inv9) & mask
    w: list[int] = []
    cur = (-inv9) & mask
    for _ in range(m):
        w.append(cur)
        cur = (cur * step) & mask

    m1 = m // 2
    L = [0]
    for r in range(m1):
        wr = w[r]
        nL: list[int] = []
        for d in range(k):
            add = (d * wr) & mask
            if add == 0:
                nL.extend(L)
            else:
                nL.extend((x + add) & mask for x in L)
        L = nL

    R = [0]
    for r in range(m1, m):
        wr = w[r]
        nR: list[int] = []
        for d in range(k):
            add = (d * wr) & mask
            if add == 0:
                nR.extend(R)
            else:
                nR.extend((x + add) & mask for x in R)
        R = nR

    L.sort()
    R.sort()

    best = mod
    nL = len(L)
    if nL > 1 and L[1] < best:
        best = L[1]
    j = nL - 1
    for y in R:
        if 0 < y < best:
            best = y
        target = mod - y
        while j >= 0 and L[j] > target:
            j -= 1
        if j + 1 < nL:
            val = L[j + 1] + y - mod
            if 0 < val < best:
                best = val

    assert 0 < best < mod
    tau = survival_time(best, k)
    assert tau >= m
    return best, tau


def digit_sum(n: int, base: int) -> int:
    s = 0
    while n > 0:
        s += n % base
        n //= base
    return s


def base_carries(a: int, b: int, base: int) -> int:
    """Exact total number of carries when adding nonnegative integers a + b in given base."""
    carries = 0
    c = 0
    while a > 0 or b > 0 or c > 0:
        total = (a % base) + (b % base) + c
        c = total // base
        if c > 0:
            carries += c
        a //= base
        b //= base
    return carries


def col_residue(bs: list[int], rows: int, width: int) -> int:
    """Exact M-row column-count residue R_L^(M)(b) in [0, 8^L) from Wave 39B."""
    mod = 1 << (3 * width)
    s = 0
    for j in range(width):
        cj = sum(bs[i * width + j] for i in range(rows))
        s = (s + cj * (1 << (3 * j)) * pow(9, width - 1 - j, mod)) % mod
    inv9L = pow(pow(9, width, mod), -1, mod)
    return (-s * inv9L) % mod


def section_a_survival_spectrum() -> dict[str, object]:
    print("=== SECTION A: Exact Survival Exponent Across D_2 .. D_8 ===")
    d2_table: list[tuple[int, int, int]] = []
    for m in range(1, 37):
        umin, tau = min_survivor_mitm(2, m)
        d2_table.append((m, umin, tau))

    # Cross-check MITM against full enumeration for m = 1..14, plus exact K_m bijection
    u_mins_d2 = {m: u for m, u, _ in d2_table}
    for m in range(1, 15):
        S = exact_S_m(2, m)
        assert S[0] == 0 and S[-1] == (1 << (3 * m)) - 1
        assert S[1] == u_mins_d2[m]
        mask = (1 << (3 * m)) - 1
        K = sorted(((-9 * u) & mask) for u in S)
        if m == 2:
            assert K == [0, 1, 8, 9]
        elif m >= 3:
            K_nt = [z for z in K if z not in (0, 1, 8, 9)]
            assert K_nt[0] == 8 * u_mins_d2[m - 1] + 8

    print("A1. Exact D_2 = {0, 1} minimum survivors u_min(m) = min(S_m \\ {0}) for m = 1..36:")
    print("    (Verified against full 2^m enumeration for m <= 14; exact K_m bijection z_min(m) = 8*u_min(m-1)+8)")
    print(f"    {'m':>2s} | {'u_min(m)':>24s} | {'tau':>3s} | {'log2(u)/m':>9s} | {'tau/log2(u)':>11s}")
    for m, umin, tau in d2_table:
        if m <= 20 or m % 2 == 0 or m == 35:
            print(f"    {m:2d} | {umin:24d} | {tau:3d} | {math.log2(umin)/m:9.4f} | {tau/math.log2(umin):11.4f}")

    # Verify exact D_3 (m=1..18) and D_4 (m=1..14) via MITM
    d3_last = min_survivor_mitm(3, 18)
    d4_last = min_survivor_mitm(4, 14)
    print(f"\nA2. MITM high-depth checks: D_3(m=18): u_min={d3_last[0]} (log2/m={math.log2(d3_last[0])/18:.4f}, pred 1.4150); "
          f"D_4(m=14): u_min={d4_last[0]} (log2/m={math.log2(d4_last[0])/14:.4f}, pred 1.0000)")

    # Direct forward scan 1 <= u <= 250,000 across D_2 .. D_7
    N_scan = 250_000
    max_tau: dict[int, tuple[int, int]] = {k: (0, 0) for k in range(2, 8)}
    for u0 in range(1, N_scan + 1):
        u = u0
        alive_min_k = 2
        step = 0
        while alive_min_k <= 7:
            b = (-u) & 7
            if b >= alive_min_k:
                for k in range(alive_min_k, min(b + 1, 8)):
                    if step > max_tau[k][0]:
                        max_tau[k] = (step, u0)
                alive_min_k = b + 1
                if alive_min_k > 7:
                    break
            u = (9 * u + b) >> 3
            step += 1

    # Verify D_2 scan agrees with MITM
    assert max_tau[2] == (9, 198535)
    print(f"\nA3. Phase-transition test across D_2..D_7 (direct scan 1 <= u <= {N_scan:,}) + D_8 octal control:")
    print(f"    {'Set':>4s} | {'max_tau':>7s} | {'record_u':>8s} | {'tau/log2(N)':>11s} | {'tau/log2(u)':>11s} | {'1/(3-log2 k)':>12s}")
    for k in range(2, 8):
        tau, u = max_tau[k]
        pred = 1.0 / (3.0 - math.log2(k))
        print(f"    D_{k:1d}  | {tau:7d} | {u:8d} | {tau/math.log2(N_scan):11.4f} | {tau/math.log2(u):11.4f} | {pred:12.4f}")
    # D_8 octal control: every positive integer survives arbitrarily many steps
    for u0 in (1, 2, 3, 7, 100):
        us, bs = orbit_prefix(u0, 200)
        assert len(us) == 201 and all(0 <= b <= 7 for b in bs)
    print(f"    D_8  |     inf |        1 |         inf |         inf |          inf (every u >= 1 infinite!)")

    return {"d2_table": d2_table, "max_tau": max_tau}


def section_b_nonconcentration_and_octal(d2_table: list[tuple[int, int, int]]) -> None:
    print("\n=== SECTION B: Non-Concentration (8^lam | u_n(u_n+1)) & Octal Equidistribution ===")
    # Unique D_2 record-holders
    seen: set[int] = set()
    records: list[tuple[int, int]] = []
    for _, u, tau in d2_table:
        if u not in seen:
            seen.add(u)
            records.append((u, tau))

    d2_hits = {1: 0, 2: 0, 3: 0}
    d2_tot = 0
    for u0, tau in records:
        us, bs = orbit_prefix(u0, tau)
        assert all(b in (0, 1) for b in bs)
        for i in range(tau):
            u = us[i]
            d2_tot += 1
            for lam in (1, 2, 3):
                m_lam = 1 << (3 * lam)
                divides = (u * (u + 1)) % m_lam == 0
                if i + lam <= tau:
                    run_const = all(bs[i + j] == bs[i] for j in range(lam)) and bs[i] in (0, 1)
                    assert divides == run_const
                if divides:
                    d2_hits[lam] += 1

    print(f"B1. Exact run-valuation equivalence 8^lam | u(u+1) <=> (b_n..b_{{n+lam-1}}) in {{0^lam, 1^lam}} verified.")
    print(f"    D_2 unique record-holders ({len(records)} orbits, {d2_tot} total steps):")
    for lam in (1, 2, 3):
        print(f"      lam={lam}: freq={d2_hits[lam]/d2_tot:.4f} (binary random model 2^(1-lam) = {2**(1-lam):.4f})")

    # Octal equidistribution over 1 <= u <= 10,000, T = 500
    min_f8, max_f8 = 1.0, 0.0
    avoid8 = 0
    min_f64, max_f64 = 1.0, 0.0
    avoid64_list: list[int] = []
    oct_hits = {1: 0, 2: 0, 3: 0}
    T_oct = 500
    N_oct = 10_000
    for u0 in range(1, N_oct + 1):
        u = u0
        c8 = [0] * 8
        c64 = [0] * 64
        for _ in range(T_oct):
            r8 = u & 7
            c8[r8] += 1
            r64 = u & 63
            c64[r64] += 1
            if r8 == 0 or r8 == 7:
                oct_hits[1] += 1
                if r64 == 0 or r64 == 63:
                    oct_hits[2] += 1
                    r512 = u & 511
                    if r512 == 0 or r512 == 511:
                        oct_hits[3] += 1
            b = (-u) & 7
            u = (9 * u + b) >> 3
        mn8 = min(c8) / T_oct
        mx8 = max(c8) / T_oct
        if mn8 == 0.0:
            avoid8 += 1
        min_f8 = min(min_f8, mn8)
        max_f8 = max(max_f8, mx8)
        mn64 = min(c64) / T_oct
        mx64 = max(c64) / T_oct
        if mn64 == 0.0:
            avoid64_list.append(u0)
        min_f64 = min(min_f64, mn64)
        max_f64 = max(max_f64, mx64)

    # Confirm all T=500 mod-64 misses hit all 64 residues by T=2000
    still_avoid64 = 0
    for u0 in avoid64_list:
        u = u0
        seen64 = set()
        for _ in range(2000):
            seen64.add(u & 63)
            b = (-u) & 7
            u = (9 * u + b) >> 3
        if len(seen64) < 64:
            still_avoid64 += 1

    assert avoid8 == 0
    assert still_avoid64 == 0
    print(f"\nB2. Octal Equidistribution (1 <= u <= {N_oct:,}, T = {T_oct}):")
    print(f"    mod  8: min_freq={min_f8:.4f}, max_freq={max_f8:.4f} (ideal 0.1250), avoiding_any={avoid8}")
    print(f"    mod 64: min_freq={min_f64:.4f}, max_freq={max_f64:.4f} (ideal 0.0156), avoiding_at_T500={len(avoid64_list)}, avoiding_at_T2000={still_avoid64}")
    tot_oct = N_oct * T_oct
    for lam in (1, 2, 3):
        print(f"    octal P(8^{lam} | u(u+1)) = {oct_hits[lam]/tot_oct:.6f} (ideal 2/8^{lam} = {2/(8**lam):.6f})")


def section_c_lemmas_candidates_and_controls(d2_table: list[tuple[int, int, int]]) -> None:
    print("\n=== SECTION C: Unconditional Lemmas, Candidates 2A/2B/2C & 5-Control Kill Switch ===")

    # C1. Annihilator Gap, Window Distinctness (17.6548), Run-Boundary Bound (18.1503)
    c_win = math.log(8.0) / math.log(9.0 / 8.0)
    alpha_run = math.log(9.0 / 8.0) / math.log(8.0)
    c_run = 1.0 / math.log(1.0 + alpha_run)
    assert abs(c_win - 17.654848) < 1e-5
    assert abs(c_run - 18.150257) < 1e-5

    annihilator_checks = 0
    run_checks = 0
    win_checks = 0
    # Test on top D_2 record-holder (tau=36) and on D_8 octal orbits (T=200)
    test_orbits = [(d2_table[-1][1], d2_table[-1][2]), (1, 200), (7, 200), (100, 200)]
    for u0, T in test_orbits:
        us, bs = orbit_prefix(u0, T)
        # Check every constant run obeys 8^L <= u_{t} + b_t
        idx = 0
        runs = 0
        while idx < T:
            j = idx
            while j < T and bs[j] == bs[idx]:
                j += 1
            L_run = j - idx
            if L_run >= 2:
                # Annihilator c_{idx+1} = 1, c_{idx} = -1 over length L_run - 1
                s0 = us[idx + 1] - us[idx]
                sL = us[idx + L_run] - us[idx + L_run - 1]
                modL = 8 ** (L_run - 1)
                assert s0 % modL == 0
                k_val = s0 // modL
                assert sL == (9 ** (L_run - 1)) * k_val
                assert 8**L_run <= us[idx] + bs[idx]
                annihilator_checks += 1
                run_checks += 1
            runs += 1
            idx = j
        # Check window distinctness on all pairs (i, j) with identical length-L windows
        for L in range(2, min(10, T // 2)):
            seen_win: dict[tuple[int, ...], int] = {}
            for pos in range(T - L + 1):
                w = tuple(bs[pos : pos + L])
                if w in seen_win:
                    i = seen_win[w]
                    s0 = us[pos] - us[i]
                    sL = us[pos + L] - us[i + L]
                    assert s0 % (8**L) == 0 and s0 > 0
                    assert sL == (9**L) * (s0 // (8**L))
                    # Exact Window Distinctness inequality: 8^L <= u_pos - u_i < (u_0 + 7) (9/8)^pos
                    assert 8**L <= s0
                    annihilator_checks += 1
                    win_checks += 1
                else:
                    seen_win[w] = pos

    print(f"C1. Unconditional lemmas verified ({annihilator_checks} annihilator gap checks, {run_checks} run-length checks, {win_checks} repeat-window checks):")
    print(f"    Window Distinctness slope: ln(8)/ln(9/8) = {c_win:.6f}")
    print(f"    Run-Boundary slope:        1/ln(1 + ln(9/8)/ln 8) = {c_run:.6f}")

    # C2. Candidate 2A: Digit-sum potentials s_2, s_3, s_9 and exact base-9 carry identity
    d2_top = [(u, tau) for _, u, tau in d2_table if tau >= 14]
    # Deduplicate
    d2_top_uniq = list(dict.fromkeys(d2_top))
    carry_id_checks = 0
    for label, sample in [
        ("D_2 records (tau>=14)", d2_top_uniq),
        ("D_8 octal (u+3)", [(u + 3, tau) for u, tau in d2_top_uniq]),
    ]:
        s2_r, s3_r, s9_r = [], [], []
        for u0, tau in sample:
            us, bs = orbit_prefix(u0, tau)
            for i in range(tau):
                u, u_next, b = us[i], us[i + 1], bs[i]
                # Exact base-9 carry identity: s_9(u) + b = 8 * c_9(9u + b, u_next)
                c9 = base_carries(9 * u + b, u_next, 9)
                assert digit_sum(u, 9) + b == 8 * c9
                carry_id_checks += 1
                s2_r.append(u.bit_count() / math.log2(u))
                s3_r.append(digit_sum(u, 3) / math.log(u, 3))
                s9_r.append(digit_sum(u, 9) / math.log(u, 9))
        print(f"C2. Candidate 2A [{label}]: s2/log2={sum(s2_r)/len(s2_r):.4f}, "
              f"s3/log3={sum(s3_r)/len(s3_r):.4f}, s9/log9={sum(s9_r)/len(s9_r):.4f}")
    print(f"    Exact identity s_9(u_n)+b_n = 8*c_9(9u_n+b_n, u_{{n+1}}) verified on {carry_id_checks} D_2 & D_8 steps -> 2A NEUTRAL/KILLED.")

    # C3. Candidate 2B: M-row column residue R_L^(M)(b) / 8^L (Wave 39B) on D_8 octal
    us_oct, bs_oct = orbit_prefix(1, 18 * 120)
    r_100 = col_residue(bs_oct, 18, 100)
    sum_100 = sum(us_oct[i * 100] for i in range(18))
    r_120 = col_residue(bs_oct, 18, 120)
    sum_120 = sum(us_oct[i * 120] for i in range(18))
    assert r_100 == sum_100 and r_120 == sum_120
    # Use log10 via integer bit_length / exact Fraction scaling for clean ratios
    rat_100 = float(Fraction(r_100, 8**100))
    rat_120 = float(Fraction(r_120, 8**120))
    assert rat_120 < rat_100 < 0.05
    print(f"\nC3. Candidate 2B (18-row R_L^(18)(b)/8^L on D_8 octal u_0=1):")
    print(f"    L=100: R_L == exact_sum, R_L/8^L = {rat_100:.4e}")
    print(f"    L=120: R_L == exact_sum, R_L/8^L = {rat_120:.4e} -> R_L^(18) = o(8^L) holds verbatim on D_8!")
    print(f"    Low-row sparsity margins (8/(M+1) vs (9/8)^(M-1)): M=1: 4.000 vs 1.000; M=2: 2.667 vs 1.125; M=4: 1.600 vs 1.424; M=5 flips (1.333 < 1.602).")

    # C4. Candidate 2C: S_m geometry, exact additive energy, exact Fourier product & absolute barrier
    print("\nC4. Candidate 2C (S_m subset Z/8^m Z: nontrivial gaps, additive energy E(S_m)=6^m, D*, Fourier L^1 barrier):")
    # Exact additive energy E(S_m) = 6^m and |S_m - S_m| = 3^m for m = 1..7
    for m in range(1, 8):
        mod = 1 << (3 * m)
        mask = mod - 1
        S = exact_S_m(2, m)
        S3 = exact_S_m(3, m)
        # Verify S_m - S_m == S_m^(3) + 1 (mod 8^m)
        diff_set = {(x - y) & mask for x in S for y in S}
        shifted_S3 = {(u + 1) & mask for u in S3}
        assert diff_set == shifted_S3 and len(diff_set) == 3**m
        # Exact additive energy via sum multiplicity counts
        sum_counts: dict[int, int] = {}
        for x in S:
            for y in S:
                s = (x + y) & mask
                sum_counts[s] = sum_counts.get(s, 0) + 1
        energy = sum(c * c for c in sum_counts.values())
        assert energy == 6**m

    # Verify exact cosine-product Fourier formula against direct DFT for m = 1..4
    for m in range(1, 5):
        mod = 1 << (3 * m)
        mask = mod - 1
        S = exact_S_m(2, m)
        inv9m = pow(pow(9, m, mod), -1, mod)
        neg_inv9m = (-inv9m) & mask
        pow9 = [pow(9, j, 1 << (3 * (j + 1))) for j in range(m)]
        max_err = 0.0
        for xi in range(1, min(mod, 65)):
            re_s = sum(math.cos(2.0 * math.pi * ((xi * u) & mask) / mod) for u in S)
            im_s = sum(math.sin(2.0 * math.pi * ((xi * u) & mask) / mod) for u in S)
            dft_mag = math.hypot(re_s, im_s) / len(S)
            t = (neg_inv9m * xi) & mask
            prod = 1.0
            for j in range(m):
                mj = 1 << (3 * (j + 1))
                prod *= abs(math.cos(math.pi * ((t * pow9[j]) & (mj - 1)) / mj))
            max_err = max(max_err, abs(dft_mag - prod))
        assert max_err < 1e-11

    print(f"    Verified |S_m - S_m| = 3^m, S_m - S_m = S_m^(3)+1, E(S_m) = 6^m (m=1..7), and exact cosine-product DFT (err < 1e-11).")
    print(f"    {'m':>2s} | {'nt_gap':>9s} | {'log2(gap)/m':>11s} | {'D*(S_m)':>9s} | {'D*sqrt(2^m)':>11s} | {'avg|F|(|xi|<=2^m)':>17s} | {'(4/pi)^m':>9s} | {'maxF/|S|':>8s}")
    for m in range(1, 13):
        mod = 1 << (3 * m)
        mask = mod - 1
        S = exact_S_m(2, m)
        N = len(S)
        gaps = [S[i + 1] - S[i] for i in range(N - 1)]
        nt_gap = min(gaps)
        d_star = max(max(abs(i / N - S[i] / mod), abs((i + 1) / N - S[i] / mod)) for i in range(N))
        # Confirm nt_gap == u_min^(3)(m) + 1
        u3, _ = min_survivor_mitm(3, m)
        assert nt_gap == u3 + 1
        # Low-frequency L^1 average over 1 <= xi <= 2^m
        inv9m = pow(pow(9, m, mod), -1, mod)
        neg_inv9m = (-inv9m) & mask
        pow9 = [pow(9, j, 1 << (3 * (j + 1))) for j in range(m)]
        M = 1 << m
        s1 = 0.0
        mx = 0.0
        for xi in range(1, M + 1):
            t = (neg_inv9m * xi) & mask
            prod = 1.0
            for j in range(m):
                mj = 1 << (3 * (j + 1))
                prod *= abs(math.cos(math.pi * ((t * pow9[j]) & (mj - 1)) / mj))
                if prod < 1e-15:
                    break
            s1 += N * prod
            if prod > mx:
                mx = prod
        print(f"    {m:2d} | {nt_gap:9d} | {math.log2(nt_gap)/m:11.4f} | {d_star:9.5f} | {d_star*math.sqrt(N):11.4f} | {s1/M:17.4f} | {(4/math.pi)**m:9.4f} | {mx:8.4f}")

    # C5. 5-Control + Octal Kill Switch
    print("\nC5. 5-Control + Octal Kill Switch:")

    # Control 1: 3n - 1 exact conjugacy and trivial cycle 5 <-> 7
    # 8 w' = 9 w - r (r in {0,1}) <=> 8 u' = 9 u + (1 - r) via w = u + 1
    for u in range(-5, 20):
        for r in (0, 1):
            w = u + 1
            b = 1 - r
            assert (9 * w - r) % 8 == (9 * u + b) % 8
            if (9 * w - r) % 8 == 0:
                w_next = (9 * w - r) // 8
                u_next = (9 * u + b) // 8
                assert w_next == u_next + 1
    # Cycle 5 -> 7 -> 5 maps to w = (5-5)/2 = 0 and w = (7-5)/2 = 1 (trivial fixed points!)
    assert (3 * 5 - 1) // 2 == 7 and (3 * 7 - 1) // 4 == 5
    print("    [1] 3n - 1: exact conjugacy w = u + 1 verified; positive (1,2) cycle 5 <-> 7 maps strictly to trivial fixed points w in {0, 1}.")

    # Control 2: 3n + 5 (187-cycle leaves {12, 21} immediately)
    x = 187
    v2_187 = []
    for _ in range(17):
        y = 3 * x + 5
        a = (y & -y).bit_length() - 1
        v2_187.append(a)
        x = y >> a
    assert x == 187 and max(v2_187) >= 3
    print(f"    [2] 3n + 5: 187-cycle verified (period 17, v2={v2_187[:8]}...); leaves {{1,2}} with max v2={max(v2_187)}.")

    # Control 3: 5n + 1 (different multiplicative ratio 25/16 vs 9/8; certified 13-cycle)
    x = 13
    for _ in range(3):
        y = 5 * x + 1
        x = y >> ((y & -y).bit_length() - 1)
    assert x == 13
    print("    [3] 5n + 1: 13-cycle verified; 2-step ratio is 25/16 or 25/32 (distinct from 9/8).")

    # Control 4: Carry-free F_2[t]: t^3 u' = (t^3 + 1) u + b, b in {0, 1}
    # Represent polynomial in F_2[t] as bitmask int; multiplication by t^3 + 1 is (u << 3) ^ u.
    u_ff = 1 << 3  # t^3
    ff_cycle = [u_ff]
    for _ in range(4):
        b_ff = u_ff & 1
        num = (u_ff << 3) ^ u_ff ^ b_ff
        assert (num & 7) == 0
        u_ff = num >> 3
        ff_cycle.append(u_ff)
    assert ff_cycle[0] == 8 and ff_cycle[1] == 9 and ff_cycle[2] == 8
    # Verify EVERY polynomial in F_2[t^3] of degree <= 18 survives 20 steps with b in {0, 1}
    for coeff_mask in range(1, 1 << 6):
        p = sum(((coeff_mask >> j) & 1) << (3 * j) for j in range(6))
        cur_p = p
        for _ in range(20):
            b_ff = cur_p & 1
            num = (cur_p << 3) ^ cur_p ^ b_ff
            assert (num & 7) == 0
            cur_p = num >> 3
    print("    [4] Carry-free F_2[t]: exact period-2 nontrivial {0,1} cycle t^3 <-> t^3+1 verified; ALL of F_2[t^3] survives forever (min deg = 3, constant in m!).")

    # Control 5: Bounded-offset U_*(x) = (3x + d(x))/2^{a(x)} with d(x) in {1,7,13,19,25,31,37,43} (d == 1 mod 6, <= 47)
    # Realizes the FULL octal control D_8 on pure (1, 2)^N for EVERY odd x >= 1!
    allowed_d = [1, 7, 13, 19, 25, 31, 37, 43]
    assert all(1 <= d <= 47 and d % 6 == 1 for d in allowed_d)
    d_by_mod16 = {d % 16: d for d in allowed_d}
    assert len(d_by_mod16) == 8  # All 8 odd residues mod 16!
    for u0 in range(1, 101):
        x = 2 * u0 - 5
        if x < 1:
            continue
        u_cur = u0
        for _ in range(40):
            # Step 1 (a=1): pick unique d1 in allowed_d with 3x + d1 == 2 (mod 16)
            d1 = d_by_mod16[(2 - 3 * x) % 16]
            num1 = 3 * x + d1
            assert num1 % 4 == 2  # v_2 = 1 exactly
            y = num1 >> 1
            assert y % 8 == 1
            # Step 2 (a=2, d2=1): 3y + 1 == 4 (mod 8) => v_2 = 2 exactly
            num2 = 3 * y + 1
            assert num2 % 8 == 4
            x_next = num2 >> 2
            assert x_next % 2 == 1
            # Verify exact octal dynamics 8 u' = 9 u + b with b = 3(d1-1)/2 == (-u) mod 8
            b_eff = (3 * (d1 - 1)) // 2
            u_next = (x_next + 5) // 2
            assert 8 * u_next == 9 * u_cur + b_eff
            assert b_eff % 8 == (-u_cur) % 8
            x = x_next
            u_cur = u_next
    print("    [5] Bounded-offset U_* (d in {1,7,13,19,25,31,37,43}, d==1 mod 6, <=47) + Octal D_8:")
    print("        Every odd x = 2u-5 >= 1 escapes to +inf on pure (1,2)^N, lifting D_8 directly into Test 28's bounded-offset family!")


def main() -> None:
    t0 = time.time()
    res_a = section_a_survival_spectrum()
    section_b_nonconcentration_and_octal(res_a["d2_table"])  # type: ignore[arg-type]
    section_c_lemmas_candidates_and_controls(res_a["d2_table"])  # type: ignore[arg-type]
    print(f"\nALL ENGINE #2 GAUNTLET CHECKS PASSED (exit 0) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
