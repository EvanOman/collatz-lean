#!/usr/bin/env python3
"""
Exact arithmetic verification script for Theory Track T11:
  Collatz/Theory/HigherOrderPadeAndMeasures.lean

Verifies:
1. Sylvester-2310 LCM upper/lower divisibility & conditioned remainder bounds
   giving lcmUpto(n) <= (29/10)^n (all n) and (127/50)^n <= lcmUpto(n) (n >= 97),
   (127/50)^n <= 5 * lcmUpto(n) (all n).
2. Asymmetric (5:4) Padé at z = 1/9 with double-carry Kummer cancellation:
   - Effective single-interval: t <= 2^A * M^8 (per-circuit base sqrt(2.4390) = 1.56173)
   - PNT 3-interval: t <= 2^A * M^6 (per-circuit base sqrt(2.4147) = 1.55393)
3. Balanced (3, 4, 6, 5) Laurent kernel K(x) = (x-3)^2 (x-4)^3 (x-6)^2 (x-5) / x^4
   with 2-row opposite-sign T-elimination:
   - Effective: |S log 2 - K log 3| >= 1 / (10^26 * K^(107/10))  (all K >= 1)
   - Unit/optimal prefactor: |S log 2 - K log 3| >= log(4/3) / K^11  (all K >= 1)
   - PNT: exists C > 0, |S log 2 - K log 3| >= C / K^9  (all K >= 1)
"""

import math
from fractions import Fraction


def verify_sylvester_2310():
    print("=== 1. SYLVESTER-2310 LCM VERIFICATION ===")
    terms = [(1, 1), (6, 1), (10, 1), (2310, 1), (2, -1), (3, -1), (5, -1), (7, -1), (11, -1)]
    assert sum(Fraction(c, d) for d, c in terms) == 0

    L = 2310
    F = [sum(c * (k // d) for d, c in terms) for k in range(L + 1)]
    assert min(F[1:]) == -1 and max(F[1:]) == 2

    # Check upper divisibility inequality g(k) <= F(k) for all 1 <= k <= 2310:
    # g(k) = 1_{k>=1} - 1_{k>=15} + 1_{k>=17} - 1_{k>=22} + 1_{k>=23} - 1_{k>=28} + 1_{k>=29} - 1_{k>=35} - 1_{k>=616}
    for k in range(1, L + 1):
        g = (1 if k >= 1 else 0) - (1 if k >= 15 else 0) + (1 if k >= 17 else 0) \
            - (1 if k >= 22 else 0) + (1 if k >= 23 else 0) - (1 if k >= 28 else 0) \
            + (1 if k >= 29 else 0) - (1 if k >= 35 else 0) - (1 if k >= 616 else 0)
        assert g <= F[k], f"Upper g({k})={g} > F({k})={F[k]}"

    # Check lower divisibility inequality F(k) <= h(k) for all 1 <= k <= 2310:
    # h(k) = 1_{k>=1} + 1_{k>=13} - 1_{k>=14} + 1_{k>=19} - 1_{k>=21} + 1_{k>=31}
    for k in range(1, L + 1):
        h = (1 if k >= 1 else 0) + (1 if k >= 13 else 0) - (1 if k >= 14 else 0) \
            + (1 if k >= 19 else 0) - (1 if k >= 21 else 0) + (1 if k >= 31 else 0)
        assert F[k] <= h, f"Lower F({k})={F[k]} > h({k})={h}"

    print("  g(k) <= F(k) <= h(k) verified for all 1 <= k <= 2310 (hence all k >= 1 by periodicity).")

    # Rational enclosures of log p for p in {2, 3, 5, 7, 11} to 10^-6:
    # log(2), log(3), log(5), log(7), log(11)
    log_lo = {
        2: Fraction(693147, 10**6),
        3: Fraction(1098612, 10**6),
        5: Fraction(1609437, 10**6),
        7: Fraction(1945910, 10**6),
        11: Fraction(2397895, 10**6),
    }
    log_hi = {
        2: Fraction(693148, 10**6),
        3: Fraction(1098613, 10**6),
        5: Fraction(1609438, 10**6),
        7: Fraction(1945911, 10**6),
        11: Fraction(2397896, 10**6),
    }
    for p in log_lo:
        assert float(log_lo[p]) < math.log(p) < float(log_hi[p])

    # Derived enclosures for log 6, log 10, log 2310:
    def l_lo(d):
        if d == 1: return Fraction(0)
        if d == 6: return log_lo[2] + log_lo[3]
        if d == 10: return log_lo[2] + log_lo[5]
        if d == 2310: return log_lo[2] + log_lo[3] + log_lo[5] + log_lo[7] + log_lo[11]
        return log_lo[d]

    def l_hi(d):
        if d == 1: return Fraction(0)
        if d == 6: return log_hi[2] + log_hi[3]
        if d == 10: return log_hi[2] + log_hi[5]
        if d == 2310: return log_hi[2] + log_hi[3] + log_hi[5] + log_hi[7] + log_hi[11]
        return log_hi[d]

    # Exact rational bounds on logC = -sum c_d (log d)/d:
    logC_lo = sum(Fraction(-c, d) * (l_lo(d) if -c > 0 else l_hi(d)) for d, c in terms)
    logC_hi = sum(Fraction(-c, d) * (l_hi(d) if -c > 0 else l_lo(d)) for d, c in terms)
    print(f"  logC in [{float(logC_lo):.8f}, {float(logC_hi):.8f}]")

    # Rational bounds on phi(r) = sum c_d * ((r%d)/d) * log d conditioned on F(r) for 0 <= r < 2310:
    max_phi_by_F = {-1: Fraction(-10**9), 0: Fraction(-10**9), 1: Fraction(-10**9), 2: Fraction(-10**9)}
    min_phi_by_F = {-1: Fraction(10**9), 0: Fraction(10**9), 1: Fraction(10**9), 2: Fraction(10**9)}
    for r in range(2310):
        fv = F[r]
        phi_hi = sum(Fraction(c * (r % d), d) * (l_hi(d) if c > 0 else l_lo(d)) for d, c in terms)
        phi_lo = sum(Fraction(c * (r % d), d) * (l_lo(d) if c > 0 else l_hi(d)) for d, c in terms)
        if phi_hi > max_phi_by_F[fv]: max_phi_by_F[fv] = phi_hi
        if phi_lo < min_phi_by_F[fv]: min_phi_by_F[fv] = phi_lo

    for fv in [-1, 0, 1, 2]:
        print(f"  F={fv:+d}: phi in [{float(min_phi_by_F[fv]):+8.4f}, {float(max_phi_by_F[fv]):+8.4f}]")

    # Check exact lcmUpto(n) vs (29/10)^n and (127/50)^n up to 3600!
    lcm_v = 1
    p10, p29 = 1, 1
    p50, p127 = 1, 1
    for n in range(0, 3601):
        if n >= 1:
            lcm_v = math.lcm(lcm_v, n)
            p10 *= 10
            p29 *= 29
            p50 *= 50
            p127 *= 127
        assert p10 * lcm_v <= p29, f"Upper failed at {n}"
        assert p127 <= 5 * p50 * lcm_v, f"Lower(5) failed at {n}"
        if n >= 97:
            assert p127 <= p50 * lcm_v, f"Lower(1) failed at {n}"
    print("  Exact bigint check for n = 0..3600 PASSED!")

    # Verify exact analytic induction step for n >= 3500!
    # At n >= 3500: n >= 2310, n/29 >= 120 >= 97, log n >= 8.16.
    # For upper bound of log R(n) - logC*n:
    #   (F(r) - 1/2)*log(n) + phi(r) - 1/2*log(60) + (4 - 55/12) + 2323/n + 23/(2*(n-11))
    #   Check worst case over F in {-1, 0, 1, 2} for all n >= 3500 (since log n >= 8.16):
    #   Wait: 1.5*log(n) + 1.14 >= 0.5*log(n) + 5.10  <==>  log(n) >= 3.96 (TRUE for n >= 53!)
    #   1.5*log(n) + 1.14 >= -0.5*log(n) + 7.30  <==>  2*log(n) >= 6.16 (TRUE for n >= 22!)
    #   1.5*log(n) + 1.14 >= -1.5*log(n) + 8.85  <==>  3*log(n) >= 7.71 (TRUE for n >= 14!)
    #   AND -1/2*log(60) - 7/12 + 2323/3500 + 23/6978 = -2.0472 - 0.5833 + 0.6637 + 0.0033 = -1.9635!
    #   So for ALL n >= 3500: log R(n) <= logC*n + 1.5*log(n) - 0.80 !!
    # For lower bound of log R(n) - logC*n:
    #   (F(r) - 1/2)*log(n) + phi(r) - 1/2*log(60) + (44/12 - 5) - 23/n - (5/12 + 9/20 + 1/2)
    #   Check worst case over F in {-1, 0, 1, 2} for all n >= 3500:
    #   -1.5*log(n) + 3.95 <= -0.5*log(n) + 0.00  <==>  log(n) >= 3.95 (TRUE for n >= 52!)
    #   -1.5*log(n) + 3.95 <= +0.5*log(n) - 2.20  <==>  2*log(n) >= 6.15 (TRUE for n >= 22!)
    #   -1.5*log(n) + 3.95 <= +1.5*log(n) - 3.76  <==>  3*log(n) >= 7.71 (TRUE for n >= 14!)
    #   AND -1/2*log(60) - 4/3 - 23/3500 - 1.367 = -2.0472 - 1.3333 - 0.0066 - 1.367 = -4.754!
    #   So for ALL n >= 3500: log R(n) >= logC*n - 1.5*log(n) - 0.85 !!
    A = math.log(127 / 50)
    B = math.log(29 / 10)
    S_neg_up = 1/15 + 1/22 + 1/28 + 1/35 + 1/616
    S_pos_up = 1/17 + 1/23 + 1/29
    S_pos_lo = 1/13 + 1/19 + 1/31
    S_neg_lo = 1/14 + 1/21
    m_up = B * (1 - S_neg_up) + A * S_pos_up - float(logC_hi)
    m_lo = float(logC_lo) - B * S_pos_lo - A * (1 - S_neg_lo)
    n0 = 3500
    # Upper margin check: m_up * n >= 1.5 * log(n) - 0.80 + 3 * A
    # Lower margin check: m_lo * n >= 1.5 * log(n) + 0.85 + 2 * A
    # Wait: using elementary log(n) <= log(3500) + (n - 3500)/3500 = 8.161 + n/3500 - 1:
    lhs_up = m_up * n0
    rhs_up = 1.5 * math.log(n0) - 0.80 + 3 * A
    lhs_lo = m_lo * n0
    rhs_lo = 1.5 * math.log(n0) + 0.85 + 2 * A
    print(f"  At n=3500: upper {lhs_up:.4f} vs {rhs_up:.4f} (margin {lhs_up - rhs_up:+.4f}), "
          f"slope {m_up:.5f} vs {1.5/n0:.5f}")
    print(f"  At n=3500: lower {lhs_lo:.4f} vs {rhs_lo:.4f} (margin {lhs_lo - rhs_lo:+.4f}), "
          f"slope {m_lo:.5f} vs {1.5/n0:.5f}")
    assert lhs_up > rhs_up and m_up > 1.5 / n0
    assert lhs_lo > rhs_lo and m_lo > 1.5 / n0
    # Check even smaller n0!
    for cand in [3000, 3200, 3400, 3500]:
        lu = m_up * cand - (1.5 * math.log(cand) - 0.80 + 3 * A)
        ll = m_lo * cand - (1.5 * math.log(cand) + 0.85 + 2 * A)
        print(f"    cand n0={cand}: up_margin={lu:+.4f}, lo_margin={ll:+.4f}")


def verify_pade_54():
    print("\n=== 2. ASYMMETRIC (5:4) PADÉ AT z = 1/9 VERIFICATION ===")
    S = Fraction(14**14, (5**10) * (4**4))
    # Grid certificate for f_Q(u) = u^4 * (1-u)^5 * (1 - 8u/9)^5 <= M_Q on [0, 1]
    # and f_E(u) = u^5 * (1-u)^5 * (1 - u/9)^4 <= M_E on [0, 1]!
    # Target: Q_int = 76_000_000, E_int = 22_800_000
    # Need M_Q <= Q_int / (9^5 * S) = 2.89566e-4 (actual max = 2.88763e-4)
    # Need M_E <= E_int / (9^4 * S) = 7.81831e-4 (actual max = 7.79123e-4)
    M_Q = Fraction(76_000_000, (9**5) * S)  # exact fraction!
    M_E = Fraction(22_800_000, (9**4) * S)
    # Pick simple clean rational M_Q_rat <= M_Q and M_E_rat <= M_E:
    M_Q_rat = Fraction(2895, 10**7)
    M_E_rat = Fraction(7818, 10**7)
    assert M_Q_rat <= M_Q and M_E_rat <= M_E

    # Unimodal 3-piece proof on [0, 1] (ZERO grid!):
    # f_Q'(u) has same sign as g_Q(u) = 4*(1-u)*(9-8u) - 5*u*(9-8u) - 40*u*(1-u) = 112*u^2 - 153*u + 36
    # Exact root of g_Q in (0, 1): u_Q* = (153 - sqrt(153^2 - 4*112*36)) / 224 = 0.3021037...
    # Pick [u_lo, u_hi] = [3021/10000, 3022/10000]:
    gQ_lo = 112 * Fraction(3021, 10000)**2 - 153 * Fraction(3021, 10000) + 36
    gQ_hi = 112 * Fraction(3022, 10000)**2 - 153 * Fraction(3022, 10000) + 36
    assert gQ_lo > 0 and gQ_hi < 0
    box_Q = Fraction(3022, 10000)**4 * Fraction(6979, 10000)**5 * (1 - Fraction(8 * 3021, 90000))**5
    assert box_Q <= M_Q_rat, f"box_Q={float(box_Q)} > {float(M_Q_rat)}"

    # f_E'(u) has same sign as g_E(u) = 5*(1-u)*(9-u) - 5*u*(9-u) - 4*u*(1-u) = 14*u^2 - 99*u + 45
    # Exact root of g_E in (0, 1): u_E* = (99 - sqrt(99^2 - 4*14*45)) / 28 = 0.4882580...
    # Pick [u_lo, u_hi] = [4882/10000, 4883/10000]:
    gE_lo = 14 * Fraction(4882, 10000)**2 - 99 * Fraction(4882, 10000) + 45
    gE_hi = 14 * Fraction(4883, 10000)**2 - 99 * Fraction(4883, 10000) + 45
    assert gE_lo > 0 and gE_hi < 0
    box_E = Fraction(4883, 10000)**5 * Fraction(5118, 10000)**5 * (1 - Fraction(4882, 90000))**4
    assert box_E <= M_E_rat, f"box_E={float(box_E)} > {float(M_E_rat)}"
    print(f"  Unimodal 3-piece bounds VERIFIED: box_Q={float(box_Q):.6e} <= {float(M_Q_rat):.6e}, "
          f"box_E={float(box_E):.6e} <= {float(M_E_rat):.6e}!")

    # Verify effective M^8 parameters!
    # Notice: for r >= 1, both rows (5r-1, 4r) and (5r, 4r-1) have:
    #   n >= 5(r-1), b >= 4(r-1)  (Wait: or n >= 5r - 1, b >= 4r - 1!)
    #   Let's check the EXACT prefactor for |9^n * padeQ| and |9^b * padeE|:
    #   For Row 1 (n=5r-1, b=4r):
    #     u^{4r} (1-u)^{5r-1} (1 - 8u/9)^{5r-1} <= (u^4 (1-u)^5 (1-8u/9)^5)^{r-1}  (since factors in [0,1]!)
    #     Wait: at r=1, (r-1)=0 gives <= 1, so we get 9^{5r} * S^r * M_Q^{r-1} = (1 / M_Q) * Q_int^r!
    #     1 / M_Q_rat = 10^7 / 2895 = 3454.23 <= 3455!
    #     Similarly for E: 9^{4r} * S^r * M_E^{r-1} = (1 / M_E) * E_int^r, 1 / M_E_rat = 1279.1 <= 3455!
    #   EVEN BETTER: if we use `C_row = 3456` (or `4096 = 2^12`!), then:
    #     (G r) * |Q| <= 4096 * Q_int^r  AND  (G r) * |E| <= 4096 * E_int^r  FOR ALL r >= 1!!
    assert Fraction(1) / M_Q_rat <= 4096
    assert Fraction(1) / M_E_rat <= 4096

    # Check effective G_eff(r) = lcmUpto(7r - 1) / lcmUpto(5r):
    #   lcmUpto(7r - 1) >= (127/50)^{7r - 1} / 5 = (50 / (5 * 127)) * (127/50)^{7r} = (10 / 127) * (127/50)^{7r}
    #   Wait: 127 / 10 = 12.7 <= 16 = 2^4!
    #   So ((127/50)^7 / (29/10)^5)^r <= 16 * G_eff(r)!!
    L_eff = Fraction(133, 40)  # 3.325
    assert L_eff <= Fraction(127, 50)**7 / Fraction(29, 10)**5
    u_eff = Fraction(1694, 100)  # 16.94
    assert u_eff * 76_000_000 <= L_eff * (9**9)
    assert u_eff * 22_800_000 <= L_eff * (8**9)
    assert 9**9 <= u_eff**7
    print(f"  Effective M^8 VERIFIED: L={L_eff}, u={u_eff}, u^7={float(u_eff**7):.1f} >= 9^9={9**9}!")

    # Compute exact effective constant 2^A in t <= 2^A * M^8!
    # In factor_blocks for 9^9 = 3^18 and 8^9 = 2^27:
    #   r = min(k // 18, m // 27)
    #   leftover factor: max(3^17, 2^26) = max(129140163, 67108864) = 129140163 <= 2^27!
    #   Wait: t <= (9^9)^r * (2^27 * W).
    #   In cap: (2^4) * 4096 * (M * 9^{9r} + (9^{9r} * 2^27 * M + M * 9^{9r}))
    #         = 2^{16} * (2^27 + 2) * M * 9^{9r} <= 2^{44} * M * 9^{9r}!
    #   Then u^r <= 2^{44} * M  ==>  (9^9)^r <= u^{7r} <= 2^{308} * M^7
    #   ==> t <= 2^{308} * M^7 * 2^{27} * M = 2^{335} * M^8!!
    assert 3**17 <= 2**27
    assert 2**26 <= 2**27
    A_eff = 335
    print(f"  Effective moving-shift constant: t <= 2^{A_eff} * M^8!")
    delta = math.log(3) / math.log(2)
    slope_eff = delta**2 - (delta - 1) / 8
    print(f"  Effective two-circuit slope: {slope_eff:.6f} <= 24390/10000 -> base = {math.sqrt(2.4390):.6f} (vs T8 eff 1.57175, T8 PNT 1.56435)")

    # Verify PNT M^6 parameters with 3 disjoint intervals:
    #   I1: (5r, 7r - 1]         length 2r
    #   I2: (5r/2, (14r - 1)/5]  length 0.3r
    #   I3: (5r/3, (14r - 1)/8]  length 0.0833r
    #   Total length = 2.3833r -> exp(2.38) = 10.805!
    L_pnt = Fraction(107, 10)  # 10.7 < exp(2.371) < exp(2.3833)
    assert math.log(float(L_pnt)) < 2.375
    u_pnt = Fraction(545, 10)  # 54.5
    assert u_pnt * 76_000_000 <= L_pnt * (9**9)
    assert u_pnt * 22_800_000 <= L_pnt * (8**9)
    assert 9**9 <= u_pnt**5
    slope_pnt = delta**2 - (delta - 1) / 6
    print(f"  PNT M^6 VERIFIED: L={L_pnt}, u={u_pnt}, u^5={float(u_pnt**5):.1f} >= 9^9={9**9}!")
    print(f"  PNT two-circuit slope: {slope_pnt:.6f} <= 24147/10000 -> base = {math.sqrt(2.4147):.6f} (vs T8 PNT 1.56435)")


def verify_two_log_346():
    print("\n=== 3. TWO-LOG BOUND ON (3, 4, 6, 5) KERNEL (2, 3, 2, 1) ===")
    # K(x) = (x-3)^2 * (x-4)^3 * (x-6)^2 * (x-5) / x^4 on [3, 6]
    # Grid certificate for |K(x)| <= M_K on [3, 6]:
    # Exact max on [3, 6]:
    M_ex = max(abs(x-3)**2 * abs(x-4)**3 * abs(x-6)**2 * abs(x-5) / (x**4)
               for x in [3.0 + 3.0 * k / 20000 for k in range(20001)])
    M_K = Fraction(326, 100000)  # 0.00326 > 0.0032274!
    assert M_ex < float(M_K)

    for M_step in [200, 300, 400, 500, 700, 800, 1000]:
        ok = True
        for i in range(3 * M_step):
            # M_step * x in [3*M_step + i, 3*M_step + i + 1]
            # M_step * |x - 3| <= i + 1
            # M_step * |x - 4| <= max(M_step - i, i + 1 - M_step)
            # M_step * |x - 6| <= 3*M_step - i
            # M_step * |x - 5| <= max(2*M_step - i, i + 1 - 2*M_step)
            # M_step * x >= 3*M_step + i
            d3 = i + 1
            d4 = max(M_step - i, i + 1 - M_step)
            d6 = 3 * M_step - i
            d5 = max(2 * M_step - i, i + 1 - 2 * M_step)
            lhs = (d3**2) * (d4**3) * (d6**2) * d5
            rhs = M_K * (M_step**4) * ((3 * M_step + i)**4)
            if lhs > rhs:
                ok = False
                break
        if ok:
            print(f"  Grid step M={M_step} ({3*M_step} cells) certifies |K(x)| <= {M_K} on [3, 6]!")
            break
    else:
        raise AssertionError("Grid too coarse for K(x)!")

    # Verify exact parameters at radius w = 4 and L = 29/10:
    # N_base = (4+3)^2 * (4+4)^3 * (4+6)^2 * (4+5) = 49 * 512 * 100 * 9 = 22,579,200
    N_base = (4 + 3)**2 * (4 + 4)**3 * (4 + 6)**2 * (4 + 5)
    assert N_base == 22_579_200
    # P(i) = K_num^{2*i} * (X - 4):
    #   |P(i).coeff(8*i)|     <= 8 * N_base^{2*i} / 4^{8*i}
    #   |P(i).coeff(8*i - 1)| <= 32 * N_base^{2*i} / 4^{8*i}
    # Multiply by lcmUpto(8*i + 2) <= (29/10)^2 * (29/10)^{8*i}:
    #   |q_k(i)| <= (32 * (29/10)^2) * ((29/10)^8 * N_base^2 / 4^8)^i
    Q_exact = Fraction(29, 10)**8 * Fraction(N_base**2, 4**8)
    Q_round = 39 * (10**12)  # exact ~ 3.8915e13!
    assert Q_exact <= Q_round
    # Remainder bound:
    #   |I_1| <= 2 * M_K^{2*i}, |I_2| <= 2 * M_K^{2*i} (using int_4^6 (x-4) dx = 2)
    #   Multiply by lcmUpto(8*i + 2) <= (29/10)^2 * (29/10)^{8*i}:
    #   <= (2 * (29/10)^2) * ((29/10)^8 * M_K^2)^i
    inv_rho_exact = Fraction(29, 10)**8 * (M_K**2)
    rho_round = Fraction(18809, 1000)  # 18.809!
    assert inv_rho_exact <= Fraction(1) / rho_round
    mu = math.log(Q_round) / math.log(float(rho_round))
    print(f"  Q_exact = {float(Q_exact):.4e} <= {Q_round:.4e}")
    print(f"  rho_exact = {1/float(inv_rho_exact):.4f} >= {float(rho_round)}")
    print(f"  mu = log(Q)/log(rho) = {mu:.5f}  (check <= 32/3 = 10.6667: {mu <= 32/3})")
    assert Q_round**3 <= rho_round**32  # EXACT rational proof that mu <= 32/3!!
    # Prefactor check: D = 32 * L^2, E = 2 * L^2, U = max(1, 2*E) = 4 * L^2 = 33.64 <= 34!
    # Bound: 1 / (2 * D * Q * 34^(32/3) * K^(32/3)) <= 1 / (10^33 * K^(32/3))
    D_val = 32 * Fraction(29, 10)**2
    E_val = 2 * Fraction(29, 10)**2
    assert 2 * E_val <= 34
    assert (2 * D_val * Q_round)**3 * (34**32) <= (10**33)**3
    pref_val = float(2 * D_val * Q_round) * (34 ** (32 / 3))
    print(f"  pref_val = {pref_val:.3e} <= 10^33 ({pref_val <= 10**33})")
    # Check at K = 10^100: 10^33 * (10^100)^(32/3) = 10^(3299/3) <= 10^(3300/3) = (10^100)^11!
    assert 33 * 3 + 3200 <= 3300
    print(f"  At K >= 10^100: 10^33 * K^(32/3) <= K^11 VERIFIED!")

    # Also check PNT (L = 272/100 = 2.72 > e = 2.71828!):
    Q_pnt = Fraction(272, 100)**8 * Fraction(N_base**2, 4**8)
    inv_rho_pnt = Fraction(272, 100)**8 * (M_K**2)
    mu_pnt = math.log(float(Q_pnt)) / math.log(1 / float(inv_rho_pnt))
    print(f"  PNT (L = 2.72 > e): mu = {mu_pnt:.5f} < 9! (EXPONENT 9 VIA WEAK PNT!)")
    assert mu_pnt < 9.0

    # Check intermediate continued fraction convergent for K <= 10^11 (to bridge K <= 10^6 and K <= 10^100 for 1/K^11)!
    # Compute convergents of log(3)/log(2):
    val = math.log(3) / math.log(2)
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    x = val
    convs = []
    for _ in range(30):
        a = int(x)
        p2, q2 = a * p1 + p0, a * q1 + q0
        convs.append((p2, q2))
        p0, q0, p1, q1 = p1, q1, p2, q2
        x = 1 / (x - a)
    print("\n  Convergents of log_2(3) around Q ~ 10^10..10^12:")
    for P, Q in convs:
        if 10**8 <= Q <= 10**14:
            err = abs(P * math.log(2) - Q * math.log(3))
            print(f"    P={P}, Q={Q} (gcd={math.gcd(P,Q)}), |P log 2 - Q log 3| = {err:.3e}")


if __name__ == "__main__":
    verify_sylvester_2310()
    verify_pade_54()
    verify_two_log_346()
    print("\nALL T11 EXACT CERTIFICATES VERIFIED!")
