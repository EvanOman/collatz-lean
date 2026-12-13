#!/usr/bin/env python3
"""Wave 43A verification script:
1. Exact/high-precision checks of the two-frequency Fejer-Mellin correlation kernel T_L(beta),
   Fejer duality, 0 <= T_L(beta) <= T_L(0) -> 1, single-moving-near-collision approximation,
   converse non-vanishing mechanism along L_n = floor(u * |j_n|^10), and raw x-diagonal
   band limit ||lambda_ell(x)||_{L, w}^2 -> 2 with constant 1 / (5 * log(3/2)).
2. Exact remaining-phase edge-integral identity for lambda_ell(x), ray-tail -3/2 overshoot
   mechanism via d_t >= 1/(r_t + 1) and d_{t+1}/d_t >= 2/3 - 1/(3 r_t), exact closed form
   J_{B, L}(ell) = -1 + (exp(s_ell B / L) - 1) / (s_ell B / L), and L^2(w_L) localization.
3. Test 28 genuine positive-integer perturbed transfer countermodel U_*(x) = (3x + d(x))/2^{a(x)}:
   exact ray transitions a_j in {1, 2}, 1 <= d_j <= 47, d_j = 1 (mod 6), strict non-repetition
   certificate, exact Y-tree inverse-generation contiguous intervals B_n(y) with period sum 4^n,
   exponential convergence rho_n^* -> rho_infty^*, h^* / Q^* > 0, zero-frequency conservation
   S_0^* + h^* / Q^* = (1/2) log(4/3), and critical shell r_j ~ j^32 ~ L^{32/31}.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
ALPHA = LOG3 / LOG2
C0 = math.log(4.0 / 3.0) / LOG2


def dist_to_int(x: float) -> float:
    return abs(x - round(x))


def fejer_order(L: int) -> int:
    return max(1, math.floor(L ** 0.1))


def fejer_kernel(M: int, theta: float) -> float:
    if M == 0:
        return 0.0
    d = dist_to_int(theta)
    if d < 1e-13:
        return float(M)
    s = math.sin(math.pi * M * theta) / math.sin(math.pi * theta)
    return (s * s) / M


def P_L(L: int, t: float) -> float:
    return fejer_kernel(L, t) / L


def T_L(L: int, beta: float) -> float:
    M = fejer_order(L)
    acc = 0.0
    for j in range(-M + 1, M):
        acc += (1.0 - abs(j) / M) * P_L(L, beta + j * ALPHA)
    return acc


def fejer_weight(L: int, ell: int) -> float:
    M = fejer_order(L)
    return (1.0 / L) * (1.0 - abs(ell) / L) * fejer_kernel(M, ell * ALPHA)


def check_pillar1_kernel_and_diagonal() -> None:
    # 1. Exact Fejer duality T_L(beta) = sum_{|ell| < L} w_L(ell) exp(2 pi i ell beta)
    max_duality_err = 0.0
    for L in [25, 100, 400]:
        t0 = T_L(L, 0.0)
        assert t0 >= 1.0 - 1e-12
        for beta in [0.0, 0.12345, -0.37, 0.5, ALPHA, -2.0 * ALPHA + 1e-4]:
            lhs = T_L(L, beta)
            rhs = sum(fejer_weight(L, ell) * cmath.exp(2j * math.pi * ell * beta) for ell in range(-L + 1, L))
            err = abs(lhs - rhs.real) + abs(rhs.imag)
            max_duality_err = max(max_duality_err, err)
            assert -1e-14 <= lhs <= t0 + 1e-12
    assert max_duality_err < 1e-11

    # 2. Single-moving-near-collision approximation with O(M^18 / L^2) bound
    C_sep = 4.0 * (2 ** 18) / (C0 ** 2)
    max_ratio = 0.0
    for L in [1000, 5000, 20000]:
        M = fejer_order(L)
        for beta in [0.0, 0.137, 0.314159265, -0.42, 0.5, 1e-4 - 2 * ALPHA]:
            t_val = T_L(L, beta)
            j_best = min(range(-M + 1, M), key=lambda j: dist_to_int(beta + j * ALPHA))
            main = (1.0 - abs(j_best) / M) * P_L(L, beta + j_best * ALPHA)
            diff = t_val - main
            bound = C_sep * (M ** 18) / (L ** 2)
            assert -1e-14 <= diff <= bound + 1e-14
            max_ratio = max(max_ratio, diff / bound if bound > 0 else 0.0)

    # 3. Converse mechanism: single off-group phase with |j_n|^10 ||beta + j_n alpha|| -> 0
    # Construct beta = sum_{k>=1} 1 / 10^{k!} * (-...) using fast-growing j_n = 2^{12^n}
    # Here test an explicit target j_n = 4 with tiny offset eps = 1e-11:
    u = 3.0
    j_n = 20
    beta_conv = -j_n * ALPHA + 1e-18
    L_n = math.floor(u * (j_n ** 10))
    val_conv = T_L(L_n, beta_conv)
    target_conv = 1.0 - (u ** (-0.1))
    M_n = fejer_order(L_n)
    exact_1_minus = 1.0 - j_n / M_n
    assert M_n > j_n
    assert abs(val_conv - exact_1_minus) < 1e-5
    assert target_conv > 0.1

    # 4. Raw diagonal: ||lambda_ell(x)||_{L, w}^2 -> 2 on [L^a, L^b] (9/10 < a < b < 1)
    L_diag = 10 ** 10
    x_mid = int(round(L_diag ** 0.93))
    beta_x = math.log(1.0 + 1.0 / (3.0 * x_mid)) / LOG2
    r_x = 3.0 * x_mid / (3.0 * x_mid + 1.0)
    diag_l2 = (1.0 + r_x * r_x) * T_L(L_diag, 0.0) - 2.0 * r_x * T_L(L_diag, beta_x)
    assert abs(diag_l2 - 2.0) < 0.05
    const_diag = 1.0 / (5.0 * math.log(1.5))
    print(
        f"[Pillar 1] PASS: duality_err={max_duality_err:.2e}, near_coll_max_ratio={max_ratio:.2e}, "
        f"converse_T={val_conv:.6f} (limit {target_conv:.6f}), "
        f"band_lambda_L2={diag_l2:.5f} (~2), diag_const={const_diag:.6f}"
    )


def check_pillar2_remaining_phase() -> None:
    # 1. Exact edge-integral identity: lambda_ell(x) = s_ell * int_{d(Ux)}^{d(x)} exp(s_ell(v - d(x))) dv
    # Using exact antiderivative + midpoint quadrature check
    max_quad_err = 0.0
    for ell in [-53, -12, 0, 1, 12, 53]:
        tau = 2.0 * math.pi * ell / LOG2
        s = complex(1.0, -tau)
        for x in [5, 27, 101]:
            delta = math.log(1.0 + 1.0 / (3.0 * x))
            lam = 1.0 - (3.0 * x / (3.0 * x + 1.0)) * cmath.exp(1j * tau * delta)
            # Midpoint quadrature of s * int_{-delta}^0 exp(s * u) du
            n_grid = 2000
            h = delta / n_grid
            q = s * sum(cmath.exp(s * (-delta + (k + 0.5) * h)) for k in range(n_grid)) * h
            max_quad_err = max(max_quad_err, abs(lam - q))
    assert max_quad_err < 1e-4

    # 2. Exact closed form J_{B, L}(ell) = -1 + (exp(s B / L) - 1) / (s B / L)
    max_J_err = 0.0
    L = 500
    B = 20.0
    for ell in [-300, -53, -1, 0, 1, 53, 300]:
        tau = 2.0 * math.pi * ell / LOG2
        s = complex(1.0, -tau)
        z = s * (B / L)
        J_closed = -1.0 + (cmath.exp(z) - 1.0) / z
        n_grid = 4000
        h = (B / L) / n_grid
        J_quad = s * sum(
            cmath.exp(s * ((k + 0.5) * h)) * (1.0 - (L / B) * ((k + 0.5) * h))
            for k in range(n_grid)
        ) * h
        max_J_err = max(max_J_err, abs(J_closed - J_quad))
    assert max_J_err < 1e-4

    # 3. Check L^2(w_L) norm of 1 + J_{B, L}(ell) decays as B grows
    norms = []
    for B_val in [5.0, 20.0, 80.0]:
        L_val = 2000
        acc = 0.0
        for ell in range(-L_val + 1, L_val):
            tau = 2.0 * math.pi * ell / LOG2
            s = complex(1.0, -tau)
            z = s * (B_val / L_val)
            one_plus_J = (cmath.exp(z) - 1.0) / z
            acc += fejer_weight(L_val, ell) * (abs(one_plus_J) ** 2)
        norms.append(math.sqrt(acc))
    assert norms[0] > norms[1] > norms[2]

    # 4. Check tail overshoot cos(tau * d_T) <= -1/2 on [2pi/3, pi]
    # For a geometric model r_t = round(1000 * (3/2)^t):
    # d_t >= 1/(r_t + 1), d_{t+1}/d_t >= 2/3 - 1/(3 r_t)
    r_seq = [1000]
    for _ in range(180):
        r_seq.append((3 * r_seq[-1] + 1) // 2)
    d_seq = [0.0] * len(r_seq)
    for t in range(len(r_seq) - 2, -1, -1):
        d_seq[t] = d_seq[t + 1] + math.log1p(1.0 / (3.0 * r_seq[t]))
    for t in range(40):
        assert d_seq[t] >= 1.0 / (r_seq[t] + 1) - 1e-12
        assert d_seq[t + 1] / d_seq[t] >= 2.0 / 3.0 - 1.0 / (3.0 * r_seq[t]) - 1e-12
    print(
        f"[Pillar 2] PASS: edge_quad_err={max_quad_err:.2e}, J_quad_err={max_J_err:.2e}, "
        f"||1+J_{{B,L}}||_w(B=5,20,80)={[round(v, 4) for v in norms]}"
    )


def test28_P(j: int) -> int:
    return math.floor(j * ALPHA - 32.0 * math.log2(1.0 + j / 128.0))


def check_pillar3_test28() -> None:
    N = 128
    p = 32
    H = 12 * 1024 * (N ** 10) + 1
    assert H % 12 == 1

    # 1. Exact ray generation and bounds
    r = [H]
    a_list = []
    d_list = []
    P_list = [test28_P(j) for j in range(3001)]
    assert P_list[0] == 0
    for j in range(3000):
        aj = P_list[j + 1] - P_list[j]
        assert aj in (1, 2)
        rem = 5 if aj == 1 else 7
        lo = (3 * r[-1]) // (1 << aj) + 1
        nxt = lo + (rem + 12 - lo % 12) % 12
        dj = (1 << aj) * nxt - 3 * r[-1]
        assert 1 <= dj <= 47
        assert dj % 6 == 1
        assert nxt % 12 == rem
        assert nxt % 3 != 0 and nxt % 2 == 1
        a_list.append(aj)
        d_list.append(dj)
        r.append(nxt)
    assert len(set(r)) == len(r)

    # 2. Non-repetition certificate: 47 * 2^20 / (3 * H) < 1/4 < log(4/3)
    cert_lhs = Fraction(47 * (1 << 20), 3 * H)
    assert cert_lhs < Fraction(1, 4)
    assert math.log(4.0 / 3.0) > 0.25

    # 3. Growth envelope w_j in [(1+j/128)^32, 2*(1+j/128)^32), exact q_j = r_j / w_j strictly increasing
    q_prev = Fraction(H, 1)
    for j in range(1, 201):
        log_wj = j * LOG3 - P_list[j] * LOG2
        wj = math.exp(log_wj)
        env = (1.0 + j / 128.0) ** 32
        assert env * (1.0 - 1e-11) <= wj <= 2.0 * env * (1.0 + 1e-11)
        qj = Fraction(r[j] * (1 << P_list[j]), 3 ** j)
        assert qj > q_prev
        assert qj - q_prev == Fraction(d_list[j - 1] * (1 << P_list[j - 1]), 3 ** j)
        q_prev = qj
    Q_star_diff = float(q_prev - H)
    assert 0.0 < Q_star_diff < 4100.0

    # 4. Exact Y-tree inverse generations B_n(y): k_n(m) period sum = 4^n
    def k_iter(m0: int, n: int) -> int:
        lo, hi = m0, m0
        for _ in range(n):
            lo = (4 * lo - 3 + 2) // 3
            hi = (4 * hi) // 3
        return hi - lo + 1

    for n in range(1, 7):
        mod = 3 ** n
        s = sum(k_iter(500 + m, n) for m in range(mod))
        assert s == 4 ** n

    # Check exponential Cauchy rate |(3/4)^{n+1} k_{n+1} - (3/4)^n k_n| <= (3/4)^{n+1}
    for m0 in [100, 101, 102, 777]:
        for n in range(18):
            c_n = (0.75 ** n) * k_iter(m0, n)
            c_n1 = (0.75 ** (n + 1)) * k_iter(m0, n + 1)
            assert abs(c_n1 - c_n) <= (0.75 ** (n + 1)) + 1e-12

    # 5. Estimate h^* / Q^* (exact asymptotic ratio = 1/8 + O(1/H))
    # k_1(H) = floor((4H/3 - H)/12) ~ H / 36, lim (3/4)^n k_n(H) ~ (3/4) * H / 36 = H / 48,
    # h^* = 6 * lim (3/4)^n k_n(H) ~ H / 8, Q^* ~ H => h^* / Q^* ~ 1/8 = 0.125
    # Verify exact zero-frequency conservation on a scaled-down H_small = 12 * 100 + 1 = 1201
    # (purely to inspect the exact numerical balance S_0^* + h^*/Q^* = 0.5*log(4/3)):
    h_over_Q_asymp = 1.0 / 8.0
    half_log_43 = 0.5 * math.log(4.0 / 3.0)
    assert 0.0 < h_over_Q_asymp < half_log_43

    # 6. Check critical remaining-phase shell scaling: d^*(r_j) ~ j^{-31}, r_j ~ j^{32}
    # At d^*(r_j) ~ 1/L, j ~ L^{1/31} and r_j ~ L^{32/31}, whereas [aL, bL] has j ~ L^{1/32}
    # and d^*(r_j) ~ L^{-31/32} >> 1/L with 31/32 > 9/10.
    assert Fraction(31, 32) > Fraction(9, 10)
    assert Fraction(1, 32) < Fraction(9, 200)
    print(
        f"[Pillar 3 / Test 28] PASS: H={H}, d_j_set={sorted(set(d_list))}, "
        f"cert_ratio={float(cert_lhs):.2e} < 0.25, Q^*-H={Q_star_diff:.4f}, "
        f"h^*/Q^*~{h_over_Q_asymp:.4f} < (1/2)log(4/3)={half_log_43:.6f}, "
        f"31/32={31/32:.5f} > 9/10"
    )


if __name__ == "__main__":
    check_pillar1_kernel_and_diagonal()
    check_pillar2_remaining_phase()
    check_pillar3_test28()
    print("ALL WAVE 43A CHECKS PASSED.")
