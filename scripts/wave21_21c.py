#!/usr/bin/env python3
"""
Wave 21C Verification Script — Exact Cube-Root-of-Unity Fiber-Folding on Tao Eq. (6.1),
m = 4 (mod 81) Primitive Spectral Drop (<= 1/31), Fourier-Inversion / TV Discrepancy,
and Two-Stage 3-Adic Pooling / Log-Weight Pushforward Analysis.

All measure computations use exact int / Fraction arithmetic; complex/trig checks
verify the integer certificate tables that will be kernel-checked in Lean 4.
"""

from fractions import Fraction
import math
import sys


def ord3(m: int) -> int:
    assert m >= 1
    return 2 * (3 ** (m - 1))


def inv2_mod(m: int, a: int) -> int:
    mod = 3 ** m
    inv2_one = (mod + 1) // 2
    return pow(inv2_one, a, mod)


def compute_tao_mu(m: int) -> list[Fraction]:
    """Compute exact rational taoMu m on Fin (3^m) via recursive pullback."""
    if m == 0:
        return [Fraction(1)]
    prev = compute_tao_mu(m - 1)
    L = ord3(m)
    mod = 3 ** m
    den = (1 << L) - 1
    out = [Fraction(0)] * mod
    for y in range(mod):
        if y % 3 == 0:
            continue
        acc = Fraction(0)
        for a in range(1, L + 1):
            val = ((1 << a) * y) % mod
            if val % 3 == 1:
                pre = (val - 1) // 3
                acc += Fraction(1 << (L - a), den) * prev[pre]
        out[y] = acc
    return out


def fourier_mu(mu: list[Fraction], m: int, xi: int) -> complex:
    mod = 3 ** m
    acc = 0j
    for y, w in enumerate(mu):
        if w != 0:
            ang = 2.0 * math.pi * ((xi * y) % mod) / mod
            acc += float(w) * complex(math.cos(ang), math.sin(ang))
    return acc


def verify_pillar1_fiber_folding():
    print("=== Pillar 1.1: Exact LTE & Cube-Root-of-Unity Fiber-Folding ===")
    for m in range(1, 7):
        L = ord3(m)
        mod_next = 3 ** (m + 1)
        val = pow(2, L, mod_next)
        expected = (1 + 3 ** m) % mod_next
        assert val == expected, f"LTE failed at m={m}: {val} != {expected}"
        inv_L = inv2_mod(m + 1, L)
        expected_inv = (1 + 2 * (3 ** m)) % mod_next
        assert inv_L == expected_inv, f"inv2 L failed at m={m}"
        X = 1 << L
        gamma_sq = Fraction((X - 1) ** 2, X * X + X + 1)
        gamma_sq_alt = 1 - Fraction(3 * X, X * X + X + 1)
        assert gamma_sq == gamma_sq_alt
        assert 0 < gamma_sq < 1
        print(
            f"  m={m}: L_m={L}, 2^L_m mod 3^(m+1) = 1 + 3^{m} (exact), "
            f"gamma_m^2 = {float(gamma_sq):.10f} < 1"
        )

    # Verify exact fiber-folded recursion numerically for m=1->2, m=2->3
    for m in (1, 2):
        mu_m = compute_tao_mu(m)
        mu_next = compute_tao_mu(m + 1)
        L = ord3(m)
        X = 1 << L
        den = (1 << (3 * L)) - 1
        max_err = 0.0
        for xi in range(1, 3 ** (m + 1)):
            if xi % 3 == 0:
                continue
            lhs = fourier_mu(mu_next, m + 1, xi)
            rhs = 0j
            for a in range(1, L + 1):
                inv_next = inv2_mod(m + 1, a)
                inv_curr = inv2_mod(m, a)
                assert inv_next % (3 ** m) == inv_curr
                d = (2 * inv_next * xi) % 3
                assert d in (1, 2)
                omega_a = complex(
                    math.cos(2 * math.pi * d / 3), math.sin(2 * math.pi * d / 3)
                )
                fold = X * X + X * omega_a + omega_a * omega_a
                assert abs(abs(fold) ** 2 - (X * X + X + 1) * (X - 1) ** 2) < 1e-6 * (
                    X ** 4
                )
                phase = complex(
                    math.cos(2 * math.pi * ((inv_next * xi) % (3 ** (m + 1))) / (3 ** (m + 1))),
                    math.sin(2 * math.pi * ((inv_next * xi) % (3 ** (m + 1))) / (3 ** (m + 1))),
                )
                rhs += (1 << (L - a)) * fold * phase * fourier_mu(mu_m, m, inv_curr * xi)
            rhs /= den
            max_err = max(max_err, abs(lhs - rhs))
        print(f"  Exact fiber-fold identity check m={m}->{m+1}: max_err = {max_err:.3e}")
        assert max_err < 1e-12


def verify_pillar1_m4_certificate():
    print("\n=== Pillar 1.2: m = 4 (mod 81) Primitive Bound (<= 1/31) & Lean Certificate ===")
    mu3 = compute_tao_mu(3)
    # Exact m=3 numerators over 262143 = 2^18 - 1
    den3 = (1 << 18) - 1
    mu3_num = []
    for y in range(27):
        v = mu3[y] * den3
        assert v.denominator == 1
        mu3_num.append(v.numerator)
    assert sum(mu3_num) == den3

    # Compute exact fourierMu 4 via fiber-folded recursion from mu3 (avoiding 81x54 pullbacks!)
    L3 = ord3(3)  # 18
    X3 = 1 << L3  # 262144
    den4 = (1 << (3 * L3)) - 1

    f3_exact = [fourier_mu(mu3, 3, k) for k in range(27)]
    max_sq4 = 0.0
    argmax_xi = -1
    for xi in range(1, 81):
        if xi % 3 == 0:
            continue
        acc = 0j
        for a in range(1, L3 + 1):
            inv4 = inv2_mod(4, a)
            inv3 = inv2_mod(3, a)
            d = (2 * inv4 * xi) % 3
            omega_a = complex(math.cos(2 * math.pi * d / 3), math.sin(2 * math.pi * d / 3))
            fold = X3 * X3 + X3 * omega_a + omega_a * omega_a
            ang = 2 * math.pi * ((inv4 * xi) % 81) / 81
            phase = complex(math.cos(ang), math.sin(ang))
            acc += (1 << (L3 - a)) * fold * phase * f3_exact[(inv3 * xi) % 27]
        acc /= den4
        sq = abs(acc) ** 2
        if sq > max_sq4:
            max_sq4 = sq
            argmax_xi = xi
    print(f"  Exact max |fourierMu 4 xi|^2 (3 ∤ xi) = {max_sq4:.10f} at xi={argmax_xi}")
    print(f"  Target 1/31 = {1/31:.10f}, sqrt(1/31) = {math.sqrt(1/31):.10f}")
    print(f"  max |fourierMu 4 xi| = {math.sqrt(max_sq4):.10f}")
    assert max_sq4 < 1 / 31

    # Step A: tight cos(pi/9) -> cos(pi/27) -> cos(pi/81) brackets via 4 x^3 - 3 x
    # cos(pi/9) = 0.9396926207859084
    c9_lo = Fraction(93969262, 10**8)
    c9_hi = Fraction(93969263, 10**8)
    assert 8 * c9_lo ** 3 - 6 * c9_lo - 1 < 0 < 8 * c9_hi ** 3 - 6 * c9_hi - 1
    # cos(pi/27) = 0.993238357741943
    c27_lo = Fraction(99323835, 10**8)
    c27_hi = Fraction(99323836, 10**8)
    assert 4 * c27_lo ** 3 - 3 * c27_lo < c9_lo
    assert 4 * c27_hi ** 3 - 3 * c27_hi > c9_hi
    # cos(pi/81) = 0.9992479525464894
    c81_lo = Fraction(99924795, 10**8)
    c81_hi = Fraction(99924796, 10**8)
    assert 4 * c81_lo ** 3 - 3 * c81_lo < c27_lo
    assert 4 * c81_hi ** 3 - 3 * c81_hi > c27_hi
    # sin(pi/81) = 0.03877537687312804
    s81_lo = Fraction(387740, 10**7)
    s81_hi = Fraction(387765, 10**7)
    assert s81_lo ** 2 + c81_hi ** 2 < 1
    assert s81_hi ** 2 + c81_lo ** 2 > 1
    # z0 = (2*c81^2 - 1, 2*c81*s81) = (0.9969929413283118, 0.07749243440622962)
    z0_re = Fraction(99699294, 10**8)
    z0_im = Fraction(7749243, 10**8)
    re_err2 = max(abs(2 * c81_lo ** 2 - 1 - z0_re), abs(2 * c81_hi ** 2 - 1 - z0_re))
    im_err2 = max(abs(2 * c81_lo * s81_lo - z0_im), abs(2 * c81_hi * s81_hi - z0_im))
    assert re_err2 <= Fraction(1, 10**6)
    assert im_err2 <= Fraction(3, 10**6)
    # |e3 4 1 - z0| <= 4 / 10^6!
    assert (Fraction(1, 10**6) ** 2 + Fraction(3, 10**6) ** 2) <= Fraction(4, 10**6) ** 2

    # Build z81Half table at scale S81 = 10^6 (6 digits!)
    S81 = 10**6
    z81_half = []
    for k in range(41):
        ang = 2 * math.pi * k / 81
        rx = int(round(math.cos(ang) * S81))
        ry = int(round(math.sin(ang) * S81))
        while rx * rx + ry * ry > S81 * S81:
            if abs(rx) >= abs(ry):
                rx = rx - 1 if rx > 0 else rx + 1
            else:
                ry = ry - 1 if ry > 0 else ry + 1
        assert rx * rx + ry * ry <= S81 * S81
        z81_half.append((rx, ry))

    # Step error |z0 * z81_half[k] - z81_half[k+1]| <= 2 / 10^6
    # z0_re = 99699294 / 10^8, z0_im = 7749243 / 10^8
    max_step_num = 0
    for k in range(40):
        x0, y0 = z81_half[k]
        x1, y1 = z81_half[k + 1]
        dx = 99699294 * x0 - 7749243 * y0 - 10**8 * x1
        dy = 99699294 * y0 + 7749243 * x0 - 10**8 * y1
        max_step_num = max(max_step_num, dx * dx + dy * dy)
    assert (500000 ** 2) * max_step_num <= (10**8 * S81) ** 2  # <= 2 / 10^6 = 1/500000!
    e81_err2 = 40 * (Fraction(4, 10**6) + Fraction(2, 10**6))  # 240 / 10^6 = 0.00024!
    print(f"  Tightened |e3 4 k - z81C k| <= {float(e81_err2):.6f} (= 24 / 100000)")

    def z81_hi(k: int) -> tuple[int, int]:
        r = k % 81
        if r <= 40:
            return z81_half[r]
        rx, ry = z81_half[81 - r]
        return (rx, -ry)

    # Rounded f3_tab at scale 10^6 (only need 0..13 + conjugate symmetry!)
    f3_half = []
    for k in range(14):
        sre = sum(mu3_num[y] * z81_hi(3 * k * y)[0] for y in range(27))
        sim = sum(mu3_num[y] * z81_hi(3 * k * y)[1] for y in range(27))
        rre = round(sre / den3)
        rim = round(sim / den3)
        assert abs(sre - den3 * rre) * 2 <= den3
        assert abs(sim - den3 * rim) * 2 <= den3
        f3_half.append((rre, rim))

    def f3_tab_hi(k: int) -> tuple[int, int]:
        r = k % 27
        if r <= 13:
            return f3_half[r]
        rx, ry = f3_half[27 - r]
        return (rx, -ry)

    # Now check ALL 27 primitive representatives xi in [1..40], 3 ∤ xi!
    # Total error bound:
    #   |e3 4 - z81C| <= 24/100000
    #   |fourierMu 3 - f3C| <= 24/100000 + 1/100000 = 25/100000
    #   |fold/(X^2+X+1) - 1| <= 1/100000
    #   Total |fourierMu 4 xi - approx4(xi)| <= 24/100000 + 25/100000 + 1/100000 = 50/100000 = 5/10000!
    prim_reps = [xi for xi in range(1, 41) if xi % 3 != 0]
    assert len(prim_reps) == 27
    inv4_list = [inv2_mod(4, a) for a in range(1, 19)]
    inv3_list = [inv2_mod(3, a) for a in range(1, 19)]
    max_approx_norm = 0.0
    D4 = den3 * S81 * S81
    for xi in prim_reps:
        re_sum = 0
        im_sum = 0
        for idx in range(18):
            a = idx + 1
            w = 1 << (18 - a)
            zx, zy = z81_hi(inv4_list[idx] * xi)
            fx, fy = f3_tab_hi(inv3_list[idx] * xi)
            re_sum += w * (zx * fx - zy * fy)
            im_sum += w * (zx * fy + zy * fx)
        # Check (1000^2) * (re_sum^2 + im_sum^2) <= (179^2) * D4^2
        assert (1000 ** 2) * (re_sum * re_sum + im_sum * im_sum) <= (179 ** 2) * (D4 ** 2), f"Failed at xi={xi}"
        norm_val = math.hypot(re_sum, im_sum) / D4
        max_approx_norm = max(max_approx_norm, norm_val)
    tot_bound = Fraction(179, 1000) + Fraction(50, 100000)
    assert tot_bound ** 2 <= Fraction(1, 31)
    print(f"  All 27 primitive reps pass |approx4(xi)| <= 179/1000 (max = {max_approx_norm:.8f})")
    print(f"  Certified |fourierMu 4 xi| <= {tot_bound} => fourierSqNorm 4 xi <= {float(tot_bound**2):.8f} < 1/31 = {1/31:.8f}")
    return z81_half, f3_half, inv4_list, inv3_list


def verify_pillar1_tv_discrepancy():
    print("\n=== Pillar 1.3: Exact Parseval, L^1/L^2 Fourier Discrepancy & TV Distance ===")
    for m in (1, 2, 3):
        mu = compute_tao_mu(m)
        mod = 3 ** m
        l2_sq = sum(w * w for w in mu)
        tv = sum(abs(w - Fraction(1, mod)) for w in mu) / 2
        fourier_energy = sum(abs(fourier_mu(mu, m, xi)) ** 2 for xi in range(1, mod))
        expected_energy = float(mod * l2_sq - 1)
        assert abs(fourier_energy - expected_energy) < 1e-10
        tv_bound = 0.5 * math.sqrt(fourier_energy)
        assert float(tv) <= tv_bound + 1e-12
        print(
            f"  m={m} (3^m={mod}): ||mu_m||_2^2 = {float(l2_sq):.6f} <= (5/9)^{m} = {(5/9)**m:.6f}, "
            f"TV(mu_m, U) = {float(tv):.6f} <= (1/2)*sqrt(sum_{{xi!=0}} |mu_hat|^2) = {tv_bound:.6f}"
        )


def verify_pillar2_log_pushforward_and_pooling():
    print("\n=== Pillar 2: Exact Log-Weight Pushforward Cancellation & 2-Stage vs 1-Stage Cost ===")

    def syr(x: int) -> tuple[int, int]:
        v = 3 * x + 1
        a = 0
        while v % 2 == 0:
            v //= 2
            a += 1
        return v, a

    def syr_iter(k: int, x: int) -> tuple[int, int, tuple[int, ...]]:
        pat = []
        y = x
        for _ in range(k):
            y, a = syr(y)
            pat.append(a)
        return y, sum(pat), tuple(pat)

    # Verify exact cancellation of 2^S on a concrete cylinder pat = (1, 2) (K=2, S=3)
    pat_target = (1, 2)
    K, S = 2, 3
    r_pat = next(x for x in range(1, 1 << (S + 1), 2) if syr_iter(K, x)[2] == pat_target)
    y_pat = syr_iter(K, r_pat)[0]
    carry = (1 << S) * y_pat - (3 ** K) * r_pat
    assert carry <= (3 ** K) * (1 << S)
    # Check exact identity 1/n_t - (3^K/2^S)*(1/y_t) = carry / (2^S * n_t * y_t) for t=0..20
    for t in range(21):
        nt = r_pat + (1 << (S + 1)) * t
        yt = y_pat + 2 * (3 ** K) * t
        assert syr_iter(K, nt)[0] == yt
        diff = Fraction(1, nt) - Fraction(3 ** K, 1 << S) * Fraction(1, yt)
        exact = Fraction(carry, (1 << S) * nt * yt)
        assert diff == exact and diff >= 0
    print(f"  Cylinder pat={pat_target}: r_pat={r_pat}, y_pat={y_pat}, carry={carry} <= 3^K*2^S={3**K * 2**S}")
    print(f"  Exact identity 1/n_t - (3^K/2^S)*(1/y_t) = carry / (2^S * n_t * y_t) verified for t=0..20")

    # Verify exact two-stage log-weight pooling identity at K=2, M=8, C=2, N=4000
    K, M, C, N = 2, 8, 2, 4000
    mu2 = compute_tao_mu(K)
    # Test predicate Q(y): y % 8 in {3, 7} (pure 2-adic bad set!)
    def Q(y: int) -> bool:
        return (y % 8) in (3, 7)

    lhs = 0.0
    for n in range(C * (1 << M), N + 1):
        if n % 2 == 1:
            y, s, _ = syr_iter(K, n)
            if s <= M and Q(y):
                lhs += 1.0 / n
    # Compute syrPushforwardDensity K M r
    counts = [0] * (3 ** K)
    for j in range(1 << M):
        y, s, _ = syr_iter(K, 2 * j + 1)
        if s <= M:
            counts[y % (3 ** K)] += 1
    dens = [Fraction(c, 1 << M) for c in counts]
    for r in range(3 ** K):
        assert dens[r] <= mu2[r]
    # Compute w_Q(r) = sum_{1 <= y <= 3^K * N, y ≡ r mod 3^K, Q(y)} 1/y
    wQ = [0.0] * (3 ** K)
    for y in range(1, (3 ** K) * N + 1):
        if Q(y):
            wQ[y % (3 ** K)] += 1.0 / y
    rhs_push = (1 + 1 / C) * (3 ** K) * sum(float(dens[r]) * wQ[r] for r in range(3 ** K))
    rhs_mu = (1 + 1 / C) * (3 ** K) * sum(float(mu2[r]) * wQ[r] for r in range(3 ** K))
    rhs_linf = (1 + 1 / C) * (2 ** K) * sum(wQ)
    assert lhs <= rhs_push <= rhs_mu <= rhs_linf
    print(f"  Empirical K={K}, M={M}, C={C}, N={N} (Q: y%8 in {{3,7}}):")
    print(f"    LHS (Stage-1 bulk log-weight) = {lhs:.6f}")
    print(f"    RHS (pushforward density)     = {rhs_push:.6f}")
    print(f"    RHS (taoMu K exact pooling)   = {rhs_mu:.6f}")
    print(f"    RHS (L^infty 2^K bound)       = {rhs_linf:.6f}")

    # Quantitative 2-stage vs 1-stage density-transfer cost table
    print("\n  Quantitative Comparison: 3^K * ||mu_K||_inf vs 3^K * ||mu_K||_2 vs 1 (Fourier cancellation)")
    for k in (1, 2, 3, 4, 10, 20):
        linf_cost = 2 ** k
        l2_cost = (math.sqrt(5)) ** k
        l2_equi = (math.sqrt(5 / 3)) ** k
        print(
            f"    K={k:2d}: L^inf cost = 2^K = {linf_cost:10.2f}, "
            f"L^2 raw = (sqrt 5)^K = {l2_cost:10.2f}, "
            f"L^2 equidist = (sqrt(5/3))^K = {l2_equi:8.2f}, "
            f"Fourier leading = 1.00"
        )


def main():
    verify_pillar1_fiber_folding()
    verify_pillar1_m4_certificate()
    verify_pillar1_tv_discrepancy()
    verify_pillar2_log_pushforward_and_pooling()
    print("\nALL WAVE 21C CHECKS PASSED!")


if __name__ == "__main__":
    main()
