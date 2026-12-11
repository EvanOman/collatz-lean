#!/usr/bin/env python3
"""
Wave 27B Exact Verification Script
Verifies all numerical bounds, identities, witnesses, and countermodels for:
  Collatz/Wave27/SublinearAperiodicDivergenceAndCarryCoupling.lean

Uses exact int / Fraction arithmetic (plus high-precision checks for log2(3)).
"""

from fractions import Fraction
import math
import time

t0 = time.perf_counter()

# ---------------------------------------------------------------------------
# 0. Exact Syracuse & patCarry primitives
# ---------------------------------------------------------------------------

def two_val(n: int) -> int:
    assert n > 0
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v

def syr_val(x: int) -> int:
    return two_val(3 * x + 1)

def syr(x: int) -> int:
    v = syr_val(x)
    return (3 * x + 1) >> v

def pat_carry(u: list[int]) -> int:
    if not u:
        return 0
    a, rest = u[0], u[1:]
    return 3 ** len(rest) + (1 << a) * pat_carry(rest)

def bit_len(n: int) -> int:
    return n.bit_length()

def is_msb_carry_step(n: int) -> bool:
    return (n % 2 == 1) and ((1 << (bit_len(n) + 1)) <= 3 * n + 1)

def odd_carry(n: int) -> int:
    return 2 * (n & (n >> 1)) + 1

# Verify patCarry append identity on sample words
for u, v in [([1, 2], [2, 1]), ([1, 1, 2], [2, 1, 1]), ([1, 2, 1], [3, 1])]:
    lhs = pat_carry(u + v)
    rhs = (3 ** len(v)) * pat_carry(u) + (1 << sum(u)) * pat_carry(v)
    assert lhs == rhs, f"patCarry append mismatch: {lhs} != {rhs}"

# ---------------------------------------------------------------------------
# 1. Pillar 1A & 1B: Exact log2(3) enclosures, 7x sharper cap, denseGapSeq
# ---------------------------------------------------------------------------

# Check exact integer power inequalities for log2(3)
assert 3 ** 200 < 2 ** 317          # log2(3) < 317/200 = 1.585
assert 2 ** 3 < 3 ** 2              # log2(3) > 3/2 = 1.5
assert 3 ** 5 < 2 ** 8              # log2(3) < 8/5 = 1.6
assert 2 ** 84 < 3 ** 53            # log2(3) > 84/53 = 1.584905...
assert 3 ** 100 < 2 ** 159          # log2(3) < 159/100 = 1.59
assert 11 ** 8 > 2 * (10 ** 8)      # (11/10)^8 = 2.14358881 > 2

log2_3 = math.log(3) / math.log(2)
cap_26b = (log2_3 - 1.0) / 3.0
cap_27b = (log2_3 - 1.5) / 3.0
print(f"log2(3)           = {log2_3:.12f}")
print(f"Wave 26B [1,2] cap = {cap_26b:.12f}  (formal: 0.196)")
print(f"Wave 27B [1,2] cap = {cap_27b:.12f}  (formal: 0.0284)")
print(f"Sharpening factor  = {cap_26b / cap_27b:.4f}x  (formal: {0.196 / 0.0284:.4f}x)")
assert 0.0283 < cap_27b < 0.0283333334 < 0.0284

# Define denseDefect recurrence: d_0 = 20, d_{m+1} = d_m + 2 * (d_m // 20 + 1)
def dense_defect_list(M: int) -> list[int]:
    ds = [20]
    for _ in range(M):
        d = ds[-1]
        ds.append(d + 2 * (d // 20 + 1))
    return ds

ds = dense_defect_list(120)
for m in range(len(ds) - 1):
    assert ds[m] % 2 == 0
    assert ds[m] < ds[m + 1]
    assert 10 * ds[m + 1] >= 11 * ds[m] + 1
    assert ds[m + 1] - ds[m] == 2 * (ds[m] // 20 + 1)
    assert ds[m] < 10 * (ds[m + 1] - ds[m])
    assert ds[m + 1] - ds[m] <= ds[m] // 10 + 2

for m in range(len(ds) - 8):
    assert ds[m + 8] >= 2 * ds[m], f"doubling failed at m={m}"

for t in range(15):
    assert ds[8 * t] >= 20 * (1 << t)

defect_set = set(ds)

def dense_gap_seq(k: int) -> int:
    if k % 2 == 0 and k not in defect_set:
        return 2
    return 1

# Verify denseGapSeq [1,2]-runs between defects and evasion of Wave 26B's 0.196 K cap
for m in range(40):
    dm = ds[m]
    dm1 = ds[m + 1]
    L = dm // 20
    # Verify exact [1,2]^L run starting at dm + 1
    for j in range(L):
        assert dense_gap_seq(dm + 1 + 2 * j) == 1
        assert dense_gap_seq(dm + 1 + 2 * j + 1) == 2
    # Next index is dm + 1 + 2*L = dm + 1 + 2*(dm//20) = dm1 - 1 (odd -> 1), then dm1 (even defect -> 1)
    assert dm + 1 + 2 * L == dm1 - 1
    assert dense_gap_seq(dm1) == 1
    ratio = L / (dm + 1)
    if dm >= 500:
        assert 0.048 < ratio < 0.0501

# Exhaustively verify max [1]-run, [1,2]-run, and [2,1]-run in denseGapSeq up to K = 5000
max_1_run = 0
for K in range(5000):
    r1 = 0
    while dense_gap_seq(K + r1) == 1:
        r1 += 1
    max_1_run = max(max_1_run, r1)
    r12 = 0
    while dense_gap_seq(K + 2 * r12) == 1 and dense_gap_seq(K + 2 * r12 + 1) == 2:
        r12 += 1
    r21 = 0
    while dense_gap_seq(K + 2 * r21) == 2 and dense_gap_seq(K + 2 * r21 + 1) == 1:
        r21 += 1
    assert r12 <= K // 20 + 12, f"r12 bound failed at K={K}: {r12}"
    assert r21 <= K // 20 + 12, f"r21 bound failed at K={K}: {r21}"
    if K >= 100:
        assert 1000 * r12 < 195 * K, f"r12 failed Wave 26B evasion at K={K}: {r12}"
        assert 1000 * r21 < 195 * K, f"r21 failed Wave 26B evasion at K={K}: {r21}"

assert max_1_run == 3
print(f"denseGapSeq verified: max [1]-run = {max_1_run}, all [1,2]/[2,1]-runs <= K/20 + 12 < 0.195 K for K >= 100")
print(f"  At m=30: d_m={ds[30]}, L={ds[30]//20}, L/(d_m+1) = {(ds[30]//20)/(ds[30]+1):.6f} > 0.0284")

# Verify aperSeq run structure for Pillar 1A kill on sub-exponential orbits
def aper_seq(k: int) -> int:
    s = math.isqrt(k)
    if k % 2 == 0 and s * s != k:
        return 2
    return 1

for m in range(1, 40):
    K = 4 * m * m + 1
    L = 4 * m + 1
    for j in range(L):
        assert aper_seq(K + 2 * j) == 1
        assert aper_seq(K + 2 * j + 1) == 2
    assert aper_seq(K + 2 * L + 1) == 1  # (2m+2)^2 = 4m^2 + 8m + 4 = K + 2*L + 1
print("aperSeq exact run witness verified: L = 4m + 1 at K = 4m^2 + 1 for m = 1..39")

# ---------------------------------------------------------------------------
# 2. Pillar 2: G_M reduced-subword integrality locks on valuation words
# ---------------------------------------------------------------------------

def val_block_word(A: list[int], B: list[int], bits: list[bool]) -> list[int]:
    out = []
    for b in bits:
        out.extend(B if b else A)
    return out

def val_comp_pair_word(A: list[int], B: list[int], bits: list[bool]) -> list[int]:
    return val_block_word(A, B, bits) + val_block_word(A, B, [not b for b in bits])

def thue_morse_bits(n: int) -> list[bool]:
    if n == 0:
        return [False]
    prev = thue_morse_bits(n - 1)
    return prev + [not b for b in prev]

def geom_pow_nat(a: int, b: int, m: int) -> int:
    if m == 0:
        return 0
    return (b ** (m - 1)) + a * geom_pow_nat(a, b, m - 1)

def bit_weight(a: int, b: int, bits: list[bool]) -> int:
    if not bits:
        return 0
    head, tail = bits[0], bits[1:]
    return ((b ** len(tail)) if head else 0) + a * bit_weight(a, b, tail)

for name, A, B in [
    ("[1,2]/[2,1]", [1, 2], [2, 1]),
    ("[1,1,2]/[2,1,1]", [1, 1, 2], [2, 1, 1]),
    ("len7", [1, 2, 1, 2, 1, 1, 2], [2, 1, 2, 1, 1, 2, 1]),
]:
    k, s = len(A), sum(A)
    assert len(B) == k and sum(B) == s and A != B
    a, b = 1 << s, 3 ** k
    DA = b - a
    assert DA > 0
    CA, CB = pat_carry(A), pat_carry(B)
    assert CA != CB
    c_min, c_max = min(CA, CB), max(CA, CB)
    for M in range(1, 6):
        GM = geom_pow_nat(a, b, M)
        assert DA * GM == b ** M - a ** M
        # Check all 2^M bitstrings for M <= 4, and Thue-Morse for M = 4
        if M <= 4:
            for mask in range(1 << M):
                bits = [bool((mask >> i) & 1) for i in range(M)]
                T = val_comp_pair_word(A, B, bits)
                DT = (3 ** len(T)) - (1 << sum(T))
                CT = pat_carry(T)
                D0 = DA * (b ** M + a ** M)
                P = bit_weight(a, b, bits)
                C0 = (b ** M) * CA + (a ** M) * CB + DA * (CB - CA) * P
                assert DT == GM * D0
                assert CT == GM * C0
                assert c_min * (b ** M + a ** M) <= C0 <= c_max * (b ** M + a ** M)
                assert math.gcd(DT, CT) % GM == 0
    # Compute exact unconditional linear cap slope for M / K
    slope = (log2_3 - 1.0) / (2 * s - k * log2_3)
    print(f"Pillar 2 pair {name}: k={k}, s={s}, D_A={DA}, C_A={CA}, C_B={CB}, "
          f"2s - k*log2(3) = {2*s - k*log2_3:.6f}, M/K cap = {slope:.6f}")

# Verify exact reduced divergent lock on real Syracuse orbits!
# Pick an odd x0 realizing a Thue-Morse word T = valCompPairWord([1,2], [2,1], thue_morse_bits(2))
A, B = [1, 2], [2, 1]
tm_bits = thue_morse_bits(2)  # M = 4 -> T has length 4*2*2 = 16, sum = 24
T = val_comp_pair_word(A, B, tm_bits)
DT = 3 ** len(T) - (1 << sum(T))
CT = pat_carry(T)
GM = geom_pow_nat(8, 9, 4)
D0 = DT // GM
C0 = CT // GM
# Solve 2^(sum(T)) * y = 3^(len(T)) * x + CT -> x ≡ -CT * (3^len(T))^{-1} mod 2^(sum(T) + 1)
mod = 1 << (sum(T) + 1)
inv3 = pow(3 ** len(T), -1, mod)
# Actually we need exact syrValVec x (len T) = T: construct backward from y = 1 (or solve residue)
# Solve (D0 * x + C0) ≡ 0 mod 2^(sum(T) + 1)
invD0 = pow(D0, -1, mod)
x_witness = (-C0 * invD0) % mod
if x_witness % 2 == 0:
    x_witness += mod
# Verify syrValVec and exact reduced lock
cur = x_witness
vals = []
for _ in range(len(T)):
    vals.append(syr_val(cur))
    cur = syr(cur)
assert vals == T, f"Witness mismatch: {vals} != {T}"
assert (1 << sum(T)) * (D0 * cur + C0) == (3 ** len(T)) * (D0 * x_witness + C0)
assert (D0 * x_witness + C0) % (1 << (sum(T) + 1)) == 0
assert (1 << (sum(T) + 1)) <= D0 * x_witness + C0
print(f"Exact Thue-Morse valuation witness verified: len={len(T)}, sum={sum(T)}, G_4={GM}, x={x_witness}")

# ---------------------------------------------------------------------------
# 3. Pillar 3: Uniform O(1) MSB-carry window rigidity & 3n - 1 5-cycle contrast
# ---------------------------------------------------------------------------

# Check 3n - 1 on the 5-cycle: 5 -> 7 -> 5
def syr_minus_val(y: int) -> int:
    return two_val(3 * y - 1)

def syr_minus(y: int) -> int:
    v = syr_minus_val(y)
    return (3 * y - 1) >> v

def is_msb_carry_minus(y: int) -> bool:
    return (y % 2 == 1) and ((1 << (bit_len(y) + 1)) <= 3 * y - 1)

assert syr_minus(5) == 7 and syr_minus(7) == 5
assert syr_minus_val(5) == 1 and syr_minus_val(7) == 2
assert is_msb_carry_minus(5) is False
assert is_msb_carry_minus(7) is True

y = 5
m_count = 0
for K in range(1, 51):
    if is_msb_carry_minus(y):
        m_count += 1
    assert m_count == K // 2
    y = syr_minus(y)
print("3n - 1 5-cycle verified: M_K^{(-)} = K // 2, drift = -0.08496 K -> -infty")

# Check honest wall threshold for aperSeq vs 0.0284 K cap:
# 10000 * (2 * isqrt(K) + 2) < 284 * K  (even < 283 * K!)
first_284 = None
first_283 = None
for K in range(1, 10000):
    Lmax = 2 * math.isqrt(K) + 2
    if 10000 * Lmax < 284 * K and first_284 is None:
        first_284 = K
    if 10000 * Lmax < 283 * K and first_283 is None:
        first_283 = K
    if K >= 5500:
        assert 10000 * Lmax < 283 * K
        assert 10000 * Lmax < 284 * K
print(f"Honest wall verified: 10000*(2*isqrt(K)+2) < 284*K from K={first_284}, < 283*K from K={first_283}")

# Also check sparse-carry & MSB-carry window bounds constants:
assert 1 / (log2_3 - 1) < 2.0        # since log2(3) - 1 = 0.58496 > 1/2
assert 1 / (2 - log2_3) < 2.5        # since 2 - log2(3) = 0.41503 > 2/5
print(f"Window syndeticity constants: 1/(log2(3)-1) = {1/(log2_3-1):.4f} < 2, "
      f"1/(2-log2(3)) = {1/(2-log2_3):.4f} < 5/2")

print(f"\nALL Wave 27B checks PASSED in {time.perf_counter() - t0:.3f}s")
