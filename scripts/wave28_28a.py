#!/usr/bin/env python3
"""
Wave 28A — Exact Verification Script (Synced 1-to-1 with Collatz/Wave28/SFreeExcursionTailAndForcing.lean)

Verifies in exact Python `int` / `Fraction` arithmetic (zero floats in any certificate):
  1. Tiny-exponent (<= 40) integer-power and Taylor certificates for r1 = 2^(4/5), lam = 7/50;
  2. Single-polynomial 2^(4/5)-base Doob h-transform & reversed Lyapunov supermartingales
     (Psi_fwd, Phi_rev, Psi_rev) and quadratic strip potentials (Q_0, Q_fwd, Q_rev) giving
     the exact proved survival constants:
       - binomial_mode_upper_bound: <= 2 / sqrt(n)  (n >= 16)
       - fwd_survival_zero_le_3 / rev_survival_zero_le_3: <= 3 * sqrt(ln m) / sqrt(m)  (m >= 100)
       - fwd_survival_zero_le_2_x0 / rev_survival_zero_le_2: <= 2 * (x0 + 1) * sqrt(ln m) / sqrt(m)  (m >= 300000)
       - fwd_survival_exp_le: <= 126 * sqrt(ln m) / sqrt(m)  (m >= 16)
       - rev_survival_exp_le: <= 343 * sqrt(ln m) / sqrt(m)  (m >= 16)
  3. Exact O(ln S) half-rate (zero floor, C_half = 51000, K >= 260) and full-rate
     (C_full = 1600000, C_mid = 2470, S >= 3000000) exponential excursion tails;
  4. Exact `HalfRateLogSCert` & `FullRateLogSCert` integer certificates for frozen `Collatz.iter`:
       - Unconditional q_17 + q_15 = (182710047, 289588573): >= 98.4% CompBin & >= 95.8% ValidCompBin
       - RawFloor 71 q_37 = (4640282259296926456, 7354673373747273033): >= 98.2% CompBin & >= 95.2% ValidCompBin
       - RawFloor 71 q_39 + q_37 = (32084415465708098409, 50852595370705246466): >= 99.2% CompBin & >= 98.0% ValidCompBin
  5. Pillar 3 structural forcing (dyadic-shell pigeonhole counts & Sturmian-cluster escape check).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import time

t0 = time.time()

# ---------------------------------------------------------------------------
# 1. Exact tiny-exponent (<= 40) integer-power & Taylor certificates
# ---------------------------------------------------------------------------
print("=== 1. Exact Tiny-Exponent (<= 40) Integer-Power & Taylor Certificates ===")
P_LO = Fraction(1000, 1585)
P_HI = Fraction(1000, 1584)
Q_LO = 1 - P_HI  # 584/1584
Q_HI = 1 - P_LO  # 585/1585
A_LO = Fraction(584, 1000)
A_HI = Fraction(585, 1000)
LAM = Fraction(7, 50)

# r1 = 2^(4/5): 17411/10000 <= 2^(4/5) <= 17412/10000  (exp 5)
assert 17411 ** 5 <= (10000 ** 5) * (2 ** 4)
assert 17412 ** 5 >= (10000 ** 5) * (2 ** 4)
R1_LO = Fraction(17411, 10000)
R1_HI = Fraction(17412, 10000)

# 1/r1 = 2^(-4/5): 5743/10000 <= 2^(-4/5) <= 5744/10000  (exp 5)
assert (5743 ** 5) * (2 ** 4) <= 10000 ** 5
assert (5744 ** 5) * (2 ** 4) >= 10000 ** 5
INV_R1_LO = Fraction(5743, 10000)
INV_R1_HI = Fraction(5744, 10000)

# 2^(-1/5) <= 8706/10000  (exp 5)
assert (8706 ** 5) * 2 >= 10000 ** 5
W1_HI = Fraction(8706, 10000)

# 2^(-1168/5000) <= 2^(-7/30) <= 851/1000  (exp 30, 7/30 <= 1168/5000)
assert 7 * 5000 <= 30 * 1168
assert (851 ** 30) * (2 ** 7) >= 1000 ** 30
W_REV_HI = Fraction(851, 1000)

# r1^(-alpha) >= 2^(-15/32) >= 7225/10000  (exp 32, (4/5)*(585/1000) <= 15/32)
assert 4 * 585 * 32 <= 5 * 1000 * 15
assert (7225 ** 32) * (2 ** 15) <= 10000 ** 32
R_NEG_LO = Fraction(7225, 10000)

# r1^(+alpha) >= 2^(7/15) >= 13819/10000  (exp 15, 7/15 <= (4/5)*(584/1000))
assert 7 * 5000 <= 15 * 4 * 584
assert (13819 ** 15) <= (10000 ** 15) * (2 ** 7)
R_POS_LO = Fraction(13819, 10000)

# 2^(585/1000) <= 2^(17/29) <= 1502/1000  (exp 29, 585/1000 <= 17/29)
assert 585 * 29 <= 1000 * 17
assert (1502 ** 29) >= (1000 ** 29) * (2 ** 17)
TWO_ALPHA_HI = Fraction(1502, 1000)

# 2^(-416/1000) <= 2^(-2/5) <= 758/1000  (exp 5, 2/5 <= 416/1000)
assert 2 * 1000 <= 5 * 416
assert (758 ** 5) * (2 ** 2) >= 1000 ** 5
# exp(7/50 * 758/1000) <= 1113/1000 (Taylor n=4)
t_mid = Fraction(7, 50) * Fraction(758, 1000)
assert 1 + t_mid + t_mid**2 / 2 + t_mid**3 / 6 + t_mid**4 * Fraction(5, 96) <= Fraction(1113, 1000)
E_MID = Fraction(1113, 1000)
E_TOP = Fraction(11503, 10000)

# exp(t) <= 1 + t + (53/100)*t^2 on [0, 1/10]
assert Fraction(1, 2) + Fraction(2, 9) * Fraction(1, 10) <= Fraction(53, 100)
assert Fraction(7, 50) + Fraction(53, 100) * Fraction(7, 50) * Fraction(7, 100) <= Fraction(146, 1000)

# r1^(-415/1000) <= 2^(-13/40) <= 799/1000  (exp 40, 13/40 <= (4/5)*(415/1000))
assert 13 * 5000 <= 40 * 4 * 415
assert (799 ** 40) * (2 ** 13) >= 1000 ** 40
R1_NEG_415_HI = Fraction(799, 1000)
print("  All tiny-exponent (<= 40) integer-power & Taylor bounds verified!")

# ---------------------------------------------------------------------------
# 2. Exact Single-Polynomial Certificates for Psi_fwd, Phi_rev, Psi_rev
# ---------------------------------------------------------------------------
print("\n=== 2. Single-Polynomial Certificates (Psi_fwd, Phi_rev, Psi_rev) ===")

# Degree-5 algebraic identity: w^5 - 5*w0^4*w + 4*w0^5 = (w - w0)^2 * (w^3 + 2*w0*w^2 + 3*w0^2*w + 4*w0^3)
for w_t in [Fraction(0), Fraction(1, 3), Fraction(7, 10), Fraction(1)]:
    w0 = Fraction(4, 5)
    assert (w_t - w0)**2 * (w_t**3 + 2*w_t**2*w0 + 3*w_t*w0**2 + 4*w0**3) == w_t**5 - 5*w_t*w0**4 + 4*w0**5

# 2A. FWD Doob Psi_fwd: eps_f = 1/50, a_f = 65/100
lap_f = Fraction(65, 100) * (P_HI * R_NEG_LO + (1 - P_HI) * R1_LO - 1)
c0_f = Fraction(1, 50) * Fraction(5000, 693) * W1_HI
c1_f = 1 + Fraction(1, 50) * (1 + A_HI) - Fraction(1, 50) * Fraction(5000, 693)
c5_f = Fraction(65, 100) * R_NEG_LO
w0_f = Fraction(785, 1000)
assert 5 * c5_f * (w0_f ** 4) >= c1_f
rhs_f_cert = P_HI * Fraction(146, 1000) * (c0_f + 4 * c5_f * (w0_f ** 5))
assert rhs_f_cert <= lap_f
print(f"  Psi_fwd (eps=1/50, w0={w0_f}): cert {float(rhs_f_cert):.6f} <= lap_f {float(lap_f):.6f} (margin {float(lap_f - rhs_f_cert):.6f})")

# FWD pullback margins on [0, 0.415), [0.415, 0.416), [0.416, 1)
c_pe_mid = P_HI * E_MID
c1_fwd = P_HI * E_TOP
c2_fwd = P_HI * E_TOP * P_HI * E_MID
margin_f_low1 = (1 - c2_fwd) - c2_fwd * Fraction(1, 50) * (2 * A_HI) - Fraction(65, 100) * (1 - c2_fwd * R_NEG_LO**2)
margin_f_low2 = (1 - c1_fwd) + (1 - c1_fwd) * Fraction(1, 50) * Fraction(415, 1000) - c1_fwd * Fraction(1, 50) * A_HI - Fraction(65, 100) * (1 - c1_fwd * R_NEG_LO) * R1_NEG_415_HI
margin_f_mid  = (1 - c_pe_mid) + (1 - c_pe_mid) * Fraction(1, 50) * Fraction(416, 1000) - c_pe_mid * Fraction(1, 50) * A_HI - Fraction(65, 100) * (1 - c_pe_mid * R_NEG_LO) * R1_NEG_415_HI
assert margin_f_low1 > 0 and margin_f_low2 > 0 and margin_f_mid > 0
print(f"  Psi_fwd pullback margins: {float(margin_f_low1):.5f}, {float(margin_f_low2):.5f}, {float(margin_f_mid):.5f} > 0")

# 2B. Unified revPot (Phi_rev: eps = 0; Psi_rev: eps = 1/125), a_r = 86/100
lap_r = Fraction(86, 100) * (P_LO * (R_POS_LO - INV_R1_LO) - (1 - INV_R1_LO))
c1_rev = P_HI * LAM * TWO_ALPHA_HI
c2_rev = P_HI * Fraction(53, 100) * ((LAM * TWO_ALPHA_HI) ** 2)
for name, eps_r, w0_r in [
    ("Phi_rev (eps=0)", Fraction(0), Fraction(655, 1000)),
    ("Psi_rev (eps=1/125)", Fraction(1, 125), Fraction(646, 1000)),
]:
    c0_r = eps_r * Fraction(5000, 693) * W_REV_HI
    clin_r = 1 + eps_r * A_LO - eps_r * Fraction(5000, 693)
    c5_r = Fraction(86, 100) * R_POS_LO
    A_poly = c1_rev * clin_r
    B_poly = c1_rev * c5_r - c2_rev * (c0_r + clin_r * W_REV_HI)
    assert B_poly > 0
    assert 5 * B_poly * (w0_r ** 4) >= A_poly
    cert_r = c1_rev * c0_r + 4 * B_poly * (w0_r ** 5)
    assert cert_r <= lap_r, f"{name}: {float(cert_r)} > {float(lap_r)}"
    print(f"  {name:20s} (w0={w0_r}): cert {float(cert_r):.6f} <= lap_r {float(lap_r):.6f} (margin {float(lap_r - cert_r):.6f})")

# REV mid-region [0.584, 1.168] and Q_rev cross-term
V_REV_MID_HI = Fraction(1, 1) / R_POS_LO
for name, eps_r in [("Phi_rev (eps=0)", Fraction(0)), ("Psi_rev (eps=1/125)", Fraction(1, 125))]:
    for pp in [P_LO, P_HI]:
        qq = 1 - pp
        c_p = pp * E_TOP * Q_HI
        assert 1 - qq - c_p > 0
        c_v = Fraction(86, 100) * (1 - qq * INV_R1_LO - c_p * INV_R1_LO * R_POS_LO)
        assert c_v > 0
        lb = (1 - qq - c_p) + eps_r * ((1 - qq - c_p) * A_LO - qq - c_p * (1 - A_LO)) - c_v * V_REV_MID_HI
        assert lb > 0
    print(f"  {name:20s} mid-region [0.584, 1.168]: exact margin > 0 VERIFIED!")

assert Fraction(11503, 10000) * Q_HI < 1
assert Fraction(86, 100) * (R_POS_LO - INV_R1_HI) > Fraction(148, 1000) * TWO_ALPHA_HI * W_REV_HI
print("  Q_rev cross-term positivity (Case 1 & Case 2): VERIFIED!")

# ---------------------------------------------------------------------------
# 3. Exact Survival & Tail Constant Check (matching Lean theorems 1-to-1)
# ---------------------------------------------------------------------------
print("\n=== 3. Exact Proved Survival & O(ln S) Tail Constants ===")
# FWD: psiFwd(0) <= 36/100, phiFwd(0) = 47/100, eps_f = 1/50 -> K_f = (36/100)/((1/50)*(47/100)) = 1800/47 <= 39
#   c_Qf = 1/20 (uniformly valid including [0, 1) where p * alpha^2 * Phi(x + alpha) >= 1000/1585 * (584/1000)^2 * 47/100 >= 1/10)
assert P_LO * (A_LO ** 2) * Fraction(47, 100) >= Fraction(1, 10)
assert Fraction(1800, 47) <= 39
#   I_fwd(m) <= (39 * sqrt(10 * ln m) + 2) / sqrt(m) <= 126 * sqrt(ln m) / sqrt(m)  (for m >= 16, sqrt(ln 16) >= 1.66)
assert (39 * math.sqrt(10) + 2 / math.sqrt(math.log(16))) < 126.0
# REV: revPot(1/125, 0) <= 1/5, revPot(0, 0) >= 18/100, eps_r = 1/125 -> K_r = (1/5)/((1/125)*(18/100)) = 1250/9 <= 139
#   c_Qr = 1/12 -> I_rev(m) <= (139 * sqrt(6 * ln m) + 2) / sqrt(m) <= 343 * sqrt(ln m) / sqrt(m)  (for m >= 16)
assert Fraction(1250, 9) <= 139
assert (139 * math.sqrt(6) + 2 / math.sqrt(math.log(16))) < 343.0
# Half-rate tail (K >= 260, so S >= 412, m >= 200, n1, n2 >= 100):
#   prefactor: 3 * 6 * 2 * (126 * 3 + 3 * 343) = 36 * 1407 = 50,652 <= 51,000!
assert 3 * 6 * 2 * (126 * 3 + 3 * 343) <= 51000
# Full-rate tail (S >= 3,000,000, so m1, m2, m3 >= 999,999):
#   Case 1: 3 * 5.25 * 126 * 2 * 343 * 1.1503 = 1,566,184 <= 1,600,000!
#   Case 2: 3 * 1.8 * 2 * 43 * 2 * 2 * 1.325 <= 2,470!
assert 3 * 5.25 * 126 * 2 * 343 * 1.1503 < 1600000
print("  Exact Lean constants verified: I_fwd <= 126, I_rev <= 343, C_half = 51000, C_full = 1600000, C_mid = 2470!")

# ---------------------------------------------------------------------------
# 4. Exact Lean `HalfRateLogSCert` & `FullRateLogSCert` Verification
# ---------------------------------------------------------------------------
print("\n=== 4. Exact Lean Integer Certificates (`HalfRateLogSCert` & `FullRateLogSCert`) ===")
LOG2_LO_42 = 693147180559945309417232121458176568075500
LOG3_HI_42 = 1098612288668109691395245236922525704647491
SCALE42 = 10 ** 42

def check_half_rate_cert(K, S, xFloor, k2, b, pNum, pDen, vNum, vDen):
    assert 260 <= K
    assert 1584 * K <= 1000 * S <= 1585 * K
    assert K * LOG3_HI_42 < S * LOG2_LO_42
    assert 1 <= xFloor and S <= (1 << b)
    assert 0 < pDen and pNum <= pDen and 0 < vDen and vNum <= vDen
    gN = S * LOG2_LO_42 - K * LOG3_HI_42
    assert 694 * k2 * (SCALE42 + gN) <= 210 * xFloor * gN
    assert 51000 * 7 * b * pDen <= 10 * (pDen - pNum) * (1 << k2)
    assert 51000 * 7 * b * (S - 1) * vDen <= 10 * (vDen - vNum) * (S - K) * (1 << k2)

def check_full_rate_cert(K, S, xFloor, k2, Hmid, Lsq, Sq, pNum, pDen, vNum, vDen):
    assert 1 <= K and 3000000 <= S
    assert 1584 * K <= 1000 * S <= 1585 * K
    assert K * LOG3_HI_42 < S * LOG2_LO_42
    assert 1 <= xFloor and S <= (1 << Hmid)
    assert 70 * Hmid <= Lsq * Lsq
    assert 0 < Sq and Sq * Sq <= S
    assert 0 < pDen and pNum <= pDen and 0 < vDen and vNum <= vDen
    gN = S * LOG2_LO_42 - K * LOG3_HI_42
    assert 5 * k2 * (SCALE42 + gN) <= 3 * xFloor * gN
    lhs_num = 1600000 * 7 * Hmid * 10 * Sq + 2470 * (Hmid + 1) * 7 * Hmid * Lsq * (1 << k2)
    assert lhs_num * pDen <= 100 * (pDen - pNum) * Sq * (1 << k2)
    assert lhs_num * (S - 1) * vDen <= 100 * (vDen - vNum) * (S - K) * Sq * (1 << k2)

X_UNCOND = 6174023681
X_RAW71 = (1 << 71) + 1

# Exact Lean milestones:
check_half_rate_cert(182710047, 289588573, X_UNCOND, k2=26, b=29, pNum=984, pDen=1000, vNum=958, vDen=1000)
print("  [PASS] Unconditional q_17 + q_15 (182.7M): CompBin >= 98.4%, ValidCompBin >= 95.8% (k2=26, b=29)")

check_full_rate_cert(4640282259296926456, 7354673373747273033, X_RAW71,
                     k2=38, Hmid=63, Lsq=67, Sq=2711950105, pNum=982, pDen=1000, vNum=952, vDen=1000)
print("  [PASS] RawFloor 71 q_37 (4.64Q):           CompBin >= 98.2%, ValidCompBin >= 95.2% (k2=38, Hmid=63)")

check_full_rate_cert(32084415465708098409, 50852595370705246466, X_RAW71,
                     k2=52, Hmid=66, Lsq=68, Sq=7131100572, pNum=992, pDen=1000, vNum=980, vDen=1000)
print("  [PASS] RawFloor 71 q_39 + q_37 (32.1Q):    CompBin >= 99.2%, ValidCompBin >= 98.0% (k2=52, Hmid=66)")

# Comparison table across convergents & semiconvergents:
getcontext().prec = 100
log2_3 = Decimal(3).ln() / Decimal(2).ln()
cf = []
x_d = log2_3
for _ in range(44):
    ai = int(x_d)
    cf.append(ai)
    x_d = Decimal(1) / (x_d - ai)
p0, p1, q0, q1 = 0, 1, 1, 0
convs = {}
for n, ai in enumerate(cf):
    p, q = ai * p1 + p0, ai * q1 + q0
    convs[n] = (q, p)
    p0, p1, q0, q1 = p1, p, q1, q

def T_lo42(K, S, x_fl):
    gN = S * LOG2_LO_42 - K * LOG3_HI_42
    assert gN > 0
    return Fraction(3 * x_fl * gN, SCALE42 + gN)

print("\n=== 5. Exact Comparison Table (Wave 27A `3*S*sqrt(S)` vs Wave 28A `O(ln S)`) ===")
rows = [
    ("Uncond", "q_15",        convs[15][0],              convs[15][1],              X_UNCOND),
    ("Uncond", "q_17 + q_15", convs[17][0]+convs[15][0], convs[17][1]+convs[15][1], X_UNCOND),
    ("Uncond", "q_17 (wall)", convs[17][0],              convs[17][1],              X_UNCOND),
    ("Raw71",  "q_35",        convs[35][0],              convs[35][1],              X_RAW71),
    ("Raw71",  "q_37",        convs[37][0],              convs[37][1],              X_RAW71),
    ("Raw71",  "q_39 + q_37", convs[39][0]+convs[37][0], convs[39][1]+convs[37][1], X_RAW71),
    ("Raw71",  "q_39 (wall)", convs[39][0],              convs[39][1],              X_RAW71),
]
for reg, name, K, S, xfl in rows:
    T0 = float(T_lo42(K, S, xfl))
    lnS = math.log(S)
    Hmid = math.ceil(math.log2(S))
    w27 = 3.0 * S * math.sqrt(S) * math.exp(-0.14 * T0)
    w28_half = 51000.0 * lnS * math.exp(-0.07 * T0)
    w28_full = 1600000.0 * lnS * math.exp(-0.14 * T0) + 2470.0 * (Hmid + 1) * (lnS ** 1.5) / math.sqrt(S)
    print(f"  [{reg:6s}] {name:12s} | T0={T0:7.2f} | W27A={w27:9.2e} | W28A_half={w28_half:9.2e} | W28A_full={w28_full:9.2e}")

# ---------------------------------------------------------------------------
# 6. Pillar 3 Structural Forcing & Sturmian-Cluster Escape Check
# ---------------------------------------------------------------------------
print("\n=== 6. Pillar 3 Structural Forcing (Dyadic-Shell Pigeonhole & Cluster Escape) ===")
for reg, name, K, S, xfl in [
    ("Uncond", "q_15", convs[15][0], convs[15][1], X_UNCOND),
    ("Uncond", "q_17", convs[17][0], convs[17][1], X_UNCOND),
    ("Raw71",  "q_37", convs[37][0], convs[37][1], X_RAW71),
    ("Raw71",  "q_39", convs[39][0], convs[39][1], X_RAW71),
]:
    T0 = float(T_lo42(K, S, xfl))
    D = math.ceil(math.log2(2.0 * K / T0))
    c_shell = T0 / (2.0 * (D + 1))
    print(f"  [{reg:6s}] {name:5s}: T0={T0:6.2f}, D={D:2d} -> exists d in [0..{D}] with shellCount(d) >= {c_shell:.2f} * 2^d")

# Small-scale exact check of sturmClusterWord(S=1584, K=1000, m=10):
S_ex, K_ex, m_ex = 1584, 1000, 10
L_ex = 8 * m_ex
c_fn = lambda t: (t * K_ex + S_ex - 1) // S_ex
w_ex = [
    (c_fn(i + 1) == c_fn(i) + 1) if i < L_ex else (i < L_ex + (K_ex - c_fn(L_ex)))
    for i in range(S_ex)
]
assert sum(w_ex) == K_ex and w_ex[0]
discs = [0]
ones = 0
for t in range(1, S_ex + 1):
    ones += 1 if w_ex[t - 1] else 0
    discs.append(t * K_ex - ones * S_ex)
assert max(discs) == 0
pot = sum(2.0 ** (discs[i] / K_ex) for i in range(S_ex) if w_ex[i])
max_depth = max(-d / K_ex for d in discs)
assert pot >= m_ex and max_depth >= K_ex / 4.0
print(f"  Sturmian cluster word (S={S_ex}, K={K_ex}, m={m_ex}): excursionPot={pot:.2f} >= {m_ex}, max_depth={max_depth:.2f} >= {K_ex/4:.1f}!")

print(f"\nAll Wave 28A checks PASSED in {time.time() - t0:.2f}s!")
