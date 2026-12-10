# Wave 19C — Lagarias (1985) & Bernstein (1994) 2-Adic Shift Conjugacy, Böhm–Sontacchi (1978) Equivalence & Complete `ℤ`-Cycle Sign-Duality

## Summary

Wave 19C delivers **18 kernel-verified public theorems** in `Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **16.44 s** wall time, **1.91 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 18/18 public theorems audited via `#print axioms` as `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` verification in `scripts/wave19_19c.py` (**0.23 s** wall time, **12.25 MiB** peak RSS).

Built directly on frozen `Collatz.Statement` (`Collatz.iter`) with strictly targeted lightweight imports (zero monolithic `import Mathlib`, zero measure theory or `p`-adic completion bloat — pure elementary `ℕ`/`ℤ`/`ℚ` arithmetic), Wave 19C establishes three orthogonal classical foundations:

1. **Pillar 1 — Lagarias (1985) & Bernstein (1994) Exact 2-Adic Shift Conjugacy, Isometry & Density of Rational Cycles:**
   - Exact compressed-to-frozen step bridge `T_iter K n = Collatz.iter (K + onesCount K n) n` and affine identity `2^K · T_iter K n = 3^(onesCount K n) · n + compressedCarry K n`.
   - **Lagarias (1985) Theorem B:** For every `K : ℕ`, `parityVec K` is `2^K`-periodic and restricts to a bijection on `Fin (2^K)`.
   - **Exact 2-Adic Isometry:** `parityVec K m = parityVec K n ↔ m ≡ n [MOD 2^K] ↔ 2^K ∣ |m - n|`, and whenever `m % 2^K ≠ n % 2^K`, the first bit where `parityVec K m` and `parityVec K n` differ is exactly `twoVal |m - n|`.
   - **Exact Shift Conjugacy:** `parityVec K (T n) = parityVec (K + 1) n / 2` and `parityVec K (T_iter t n) = parityVec (K + t) n / 2^t`.
   - **Bernstein (1994) Rational Cycle Conjugacy & 2-Adic Density:** Every nonempty binary word `w` of length `L ≥ 1` generates `bernsteinRat w = wordBohmNum w / (2^L - 3^k) ∈ ℤ_{(2)}` (odd nonzero denominator for ALL `L ≥ 1`) satisfying `TRat_iter t (bernsteinRat w) = bernsteinRat (w.rotate t)` and `TRat_iter L (bernsteinRat w) = bernsteinRat w`. Every `n : ℕ` and every precision `K ≥ 1` is approximated mod `2^K` in `ℤ_{(2)}` (matching all `K` parity bits of `n`) by both a minimal `K`-periodic rational cycle and a strictly positive (`x_w > 0`) rational `3n + 1` cycle.

2. **Pillar 2 — Böhm–Sontacchi (1978) Equivalence, Valuations & Levi ben Gerson / Catalan Obstructions on Frozen `Collatz.iter`:**
   - **Böhm–Sontacchi (1978) Theorem:** Directly on frozen `Collatz.iter`, an odd integer `n ≥ 1` lies on a periodic orbit (`∃ t ≥ 1, Collatz.iter t n = n`) if and only if there exist `L ≥ 1`, `k ≥ 1`, and strictly increasing `0 ≤ d_0 < ... < d_{k-1} < L` with `3^k < 2^L` and `(2^L - 3^k) · n = ∑_{j=0}^{k-1} 3^{k-1-j} · 2^{d_j}`.
   - Exact characterization of nontrivial odd cycles (`n > 1 ↔ ∀ r, w ≠ [true, false]^r`), exact valuations `twoVal (bohmNum k d) = d_0` and `3 ∤ bohmNum k d`, and parity-vector uniqueness (`n₁ ≡ n₂ [MOD 2^L]` on length-`L` cycles forces `n₁ = n₂` and identical `(k, d)`).
   - Purely elementary classification of `|2^L - 3^k| = 1`: `2^L - 3^k = 1 ↔ (k, L) = (1, 2)` (mod 8) and `3^k - 2^L = 1 ↔ (k, L) ∈ {(1, 1), (2, 3)}` (mod 4 + difference of squares).
   - Consequences: zero nontrivial cycles with denominator `2^L - 3^k = 1`, zero integer cycles with `2^L - 3^k = 5` for `k ≤ 3, L ≤ 5` (all 10 triples at `(3, 5)` plus `(1, 3)`), and zero nontrivial compressed cycles of period `1 ≤ L ≤ 5`.

3. **Pillar 3 — Complete `ℤ`-Extension of `3n + 1`, Sign-Duality with `3n - 1` & Certification of All Five Known `ℤ`-Cycles:**
   - Exact sign duality `TInt_iter k (-n) = -(TMinus_iter k n)` on `ℕ`/`ℤ` and `TRat_iter k (-q) = -(TMinusRat_iter k q)` on `ℚ`.
   - Exact denominator sign dichotomy: for `k ≥ 1`, `3^k < 2^L → bernsteinRat w > 0`, whereas `2^L < 3^k → bernsteinRat w < 0` with `-bernsteinRat w > 0` forming a positive rational `3n - 1` cycle under `TMinusRat`.
   - Full kernel certification of all five known pairwise-disjoint `ℤ`-cycles `{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`, and `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}`, their 10 pairwise disjointness relations, their exact Bernstein rational formulas `x_w`, and the three positive `3n - 1` dual cycles `{1}`, `{5, 7, 10}`, and `{17, ..., 34}`.

---

## Pillar 1 — Lagarias (1985) & Bernstein (1994) 2-Adic Shift Conjugacy

### Algebraic Architecture

1. **Exact Affine Translation & Bijection (`terras_compressed_bridge`, `lagarias_parity_vector_bijection`, `lagarias_two_adic_isometry`):**
   Inducting on `K` establishes simultaneously:
   $$T^K(n + 2^K t) = T^K(n) + 3^{c_K(n)} t, \qquad 2^K T^K(n) = 3^{c_K(n)} n + C_K(n),$$
   where `c_K(n) = onesCount K n` and `C_K(n) = compressedCarry K n`. If `parityVec K m = parityVec K n`, base-2 uniqueness forces identical parity bits for all `i < K`, hence identical `c_K` and `C_K`. Subtracting the affine identities yields `3^{c_K} m ≡ 3^{c_K} n (mod 2^K)`; since `gcd(3^{c_K}, 2^K) = 1`, we obtain `m ≡ n (mod 2^K)`. Injectivity on the finite type `Fin (2^K)` immediately yields full bijectivity (`Finite.injective_iff_bijective`), and `m ≡ n [MOD 2^j] ↔ 2^j ∣ |m - n|` pinpoints the first differing parity bit at `v = twoVal |m - n|`.

2. **Exact Cyclic-Rotation Law on `ℤ_{(2)}` (`bernstein_periodic_rational_cycle`, `every_nat_two_adic_limit_of_rational_cycles`):**
   Defining `wordBohmNum` recursively by `wordBohmNum (false :: w) = 2 · wordBohmNum w` and `wordBohmNum (true :: w) = 3^{w.count true} + 2 · wordBohmNum w`, and noting that `wordDen w = 2^L - 3^k` is **always odd and nonzero** for every `L ≥ 1`, every fraction `a / b` with odd `b` lies in `ℤ_{(2)}` (`q.den % 2 = 1`) with `q.num % 2 = a % 2`. A direct algebraic check on both head bits `b ∈ {false, true}` proves
   $$T_{\mathbb{Q}}(\mathrm{bernsteinRat}(w)) = \mathrm{bernsteinRat}(w.\mathrm{rotate}\ 1),$$
   yielding exact `L`-step periodicity `TRat_iter L (bernsteinRat w) = bernsteinRat w`.

   For ANY `n : ℕ` and `K ≥ 1`, taking `w = parityWord K n` gives `wordBohmNum w = compressedCarry K n`, so the affine identity immediately rearranges to
   $$(2^K - 3^{c_K(n)}) n - \mathrm{wordBohmNum}(w) = 2^K \bigl(n - T^K(n)\bigr) \equiv 0 \pmod{2^K}.$$
   Padding to `w_pos = w ++ [true] ++ replicate (2K) false` (length `L = 3K + 1`, `k' = c_K(n) + 1 ≤ K + 1`, so `3^{k'} < 4^{K+1} ≤ 2^{3K+1}`) preserves the congruence mod `2^K` and all `K` initial parity bits while guaranteeing a **strictly positive** rational `3n + 1` cycle `bernsteinRat w_pos > 0`. This proves rigorously why no purely finite 2-adic congruence mod `2^K` can ever separate an arbitrary integer `n` from a genuine positive rational `3n + 1` cycle.

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `terras_compressed_bridge` | `T_iter K n = Collatz.iter (K + onesCount K n) n`, `2^K · T_iter K n = 3^(onesCount K n) · n + compressedCarry K n`, `T_iter K (n + 2^K t) = T_iter K n + 3^(onesCount K n) · t`, and `T_iter K (n % 2^(K+1)) % 2 = T_iter K n % 2`. |
| `lagarias_parity_vector_bijection` | `2^K`-periodicity of `parityVec K`, bijectivity of `parityVecFin K : Fin (2^K) → Fin (2^K)`, injectivity on `< 2^K`, and unique existence `∀ v < 2^K, ∃! n < 2^K, parityVec K n = v`. |
| `lagarias_two_adic_isometry` | `parityVec K m = parityVec K n ↔ m ≡ n [MOD 2^K]`, `∀ j ≤ K, parityVec j m = parityVec j n ↔ 2^j ∣ |m - n|`, and exact first differing bit `v = twoVal |m - n| < K`. |
| `lagarias_shift_conjugacy` | `parityVec (K + 1) n = n % 2 + 2 · parityVec K (T n)`, `parityVec K (T n) = parityVec (K + 1) n / 2`, and `parityVec K (T_iter t n) = parityVec (K + t) n / 2^t`. |
| `bernstein_periodic_rational_cycle` | For every `w` (`w.length ≥ 1`): odd nonzero `wordDen w`, `bernsteinRat w ∈ ℤ_{(2)}`, `TRat_iter t (bernsteinRat w) = bernsteinRat (w.rotate t)`, periodic parity realization `w[t % L]`, `TRat_iter L (bernsteinRat w) = bernsteinRat w`, and `wordBohmNum w = bohmNum ...`. |
| `every_nat_two_adic_limit_of_rational_cycles` | For every `n : ℕ` and `K ≥ 1`: both `w = parityWord K n` and a strictly positive `w_pos` (`bernsteinRat w_pos > 0`) give periodic rational cycles satisfying `wordDen · n ≡ wordBohmNum [ZMOD 2^K]` and matching all `K` parity bits of `n`. |

---

## Pillar 2 — Böhm–Sontacchi (1978) Equivalence & Catalan Obstruction on `Collatz.iter`

### Proof Highlights

- **Frozen-to-Compressed Alignment:** Whenever `Collatz.iter t n` is odd, `t` cannot land on an intermediate `3x + 1` even state, so there exists `L` with `L + onesCount L n = t` and `T_iter L n = Collatz.iter t n`. Conversely, any Böhm–Sontacchi solution `(L, k, d)` yields `(n : ℚ) = bernsteinRat (wordFromIndices L k d)`, whence Pillar 1's rational periodicity and `TRat_iter t (n : ℚ) = (T_iter t n : ℚ)` force `T_iter L n = n` and `Collatz.iter (L + onesCount L n) n = n`.
- **Exact Valuations & Uniqueness:** Factoring `2^{d_0}` out of `bohmNum k d = 2^{d_0} (3^{k-1} + 2 R)` gives `twoVal (bohmNum k d) = d_0`; isolating the final term `2^{d_{k-1}}` gives `3 ∤ bohmNum k d`.
- **Elementary Levi ben Gerson / Catalan Classification:**
  - `2^L = 3^k + 1` (`k, L ≥ 1`): `3^k % 8 ∈ {1, 3}` rules out all `L ≥ 3` immediately, leaving only `(k, L) = (1, 2)`.
  - `3^k = 2^L + 1` (`k, L ≥ 1`): `L = 1` gives `(1, 1)`; `L ≥ 2` forces `k = 2m` mod 4, so `(3^m - 1)(3^m + 1) = 2^L` yields two powers of 2 differing by 2 (`2` and `4`), uniquely forcing `(k, L) = (2, 3)`.

### Pillar 2 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `bohm_sontacchi_equivalence` | For odd `n`: `(∃ t ≥ 1, Collatz.iter t n = n) ↔ ∃ L k d, 1 ≤ L ∧ 1 ≤ k ∧ StrictMonoOn d ∧ (∀ j < k, d j < L) ∧ 3^k < 2^L ∧ (2^L - 3^k) · n = bohmNum k d`. |
| `bohm_sontacchi_nontrivial_correspondence` | For odd `n` with `bernsteinRat w = n`: `T_iter w.length n = n`, `w = parityWord w.length n`, `n = 1 ↔ ∃ r ≥ 1, w = [true, false]^r`, and `1 < n ↔ ∀ r, w ≠ [true, false]^r`. |
| `bohm_num_two_and_three_adic_valuations` | For `k ≥ 1` and strictly increasing `d`: `twoVal (bohmNum k d) = d 0`, `bohmNum k d % 2 = 1 ↔ d 0 = 0`, and `¬ (3 ∣ bohmNum k d)`. |
| `bohm_sontacchi_cycle_uniqueness` | On length-`L` cycles (`L ≥ 1`), `n₁ ≡ n₂ [MOD 2^L]` implies `parityWord L n₁ = parityWord L n₂ ∧ n₁ = n₂`; any two Böhm–Sontacchi representations of `n` at length `L` agree on `k` and all `d j`. |
| `catalan_two_pow_sub_three_pow_eq_one` | For `1 ≤ k, 1 ≤ L`: `(2^L - 3^k = 1 ∧ 3^k < 2^L) ↔ (k = 1 ∧ L = 2)`. |
| `catalan_three_pow_sub_two_pow_eq_one` | For `1 ≤ k, 1 ≤ L`: `3^k = 2^L + 1 ↔ (k = 1 ∧ L = 1) ∨ (k = 2 ∧ L = 3)`. |
| `no_nontrivial_cycle_denominator_one` | No odd `n > 1` satisfies the Böhm–Sontacchi cycle equation with `2^L - 3^k = 1`. |
| `no_cycle_denominator_five_small_cases` | For all `1 ≤ k ≤ 3`, `1 ≤ L ≤ 5` with `2^L - 3^k = 5` (i.e. `(1, 3)` and all 10 triples at `(3, 5)`), `¬ (5 ∣ bohmNum k d)`. |
| `no_nontrivial_cycle_period_le_five` | No odd `n > 1` satisfies `T_iter L n = n` for any period `1 ≤ L ≤ 5`. |

---

## Pillar 3 — Complete `ℤ`-Extension & Exact Negative-Integer / `3n - 1` Cycle Sign-Duality

| Cycle | Period `L` | Odd steps `k` | `wordDen = 2^L - 3^k` | `wordBohmNum` | Exact `x_w` | `TMinus` Dual |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `{0}` | 1 | 0 | `+1` | `0` | `0` | — |
| `{1, 2}` | 2 | 1 | `+1` | `1` | `+1` | — |
| `{-1}` | 1 | 1 | `-1` | `1` | `-1` | `{1}` |
| `{-5, -7, -10}` | 3 | 2 | `-1` | `5` | `-5` | `{5, 7, 10}` |
| `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}` | 11 | 7 | `-139` | `2363` | `-17` | `{17, 25, ..., 34}` |

### Pillar 3 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `compressed_int_neg_duality` | `TInt_iter k (n : ℤ) = (T_iter k n : ℤ)`, `TInt_iter k (-(n : ℤ)) = -(TMinus_iter k n : ℤ)`, and `TRat_iter k (-q) = -(TMinusRat_iter k q)`. |
| `bernstein_denominator_sign_dichotomy` | For nonempty `w`: `k ≥ 1 → 0 < wordBohmNum w`; `3^k < 2^L → 0 < bernsteinRat w`; `2^L < 3^k → bernsteinRat w < 0 ∧ 0 < -bernsteinRat w ∧ TMinusRat_iter L (-bernsteinRat w) = -bernsteinRat w`; `k = 0 → bernsteinRat w = 0`. |
| `five_known_int_collatz_cycles_certified` | Kernel certification of all five nodup `TInt`-cycles, all 10 pairwise `List.Disjoint` relations, exact Bernstein formulas (`wordBohmNum`, `wordDen`, `bernsteinRat`) for all five, and exact `TMinus_iter` closure on `{1}`, `{5, 7, 10}`, and `{17, ..., 34}`. |

---

## Verification & Hygiene Audit

- **Lean kernel check:**
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`
  - Result: **exit 0**, **0 errors**, **0 warnings**, **16.44 s** wall time, **2,002,500 KiB (1.91 GiB)** peak RSS.
  - Axiom audit: **18 / 18** public theorems verified via EOF `#print axioms` as strictly `[propext, Classical.choice, Quot.sound]`; zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
- **Python exact check:**
  - Command: `timeout 30 /usr/bin/time -v python3 scripts/wave19_19c.py`
  - Result: **exit 0**, **0.23 s** wall time, **12,544 KiB (12.25 MiB)** peak RSS.
