# Wave 19A — Full Terras (1976) & Korec (1994) Power-Saving Almost-All Theorems, Universal All-Words Two-Circuit Envelopes & Finite-`N` `3n + 1` vs. `5n + 1` Separation

## Summary

Wave 19A delivers **16 kernel-verified public theorems** in `Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **48.66 s** wall time, **7.19 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and every public theorem audited via `#print axioms` as a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` verification in `scripts/wave19_19a.py` (**3.21 s** wall time, **12.5 MiB** peak RSS).

Built directly on Wave 18D (`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`) with strictly targeted imports (zero monolithic `import Mathlib`, zero measure theory), Wave 19A advances three orthogonal frontiers:

1. **Pillar 1 — Full Terras (1976) & Korec (1994) Almost-All Theorems with Explicit Power-Saving `O(N^{1 - η})` on Frozen `Collatz.iter`:** upgrades Wave 18D's residue-class decay to actual integer counts over ALL `n ∈ Finset.Icc 1 N` (both even and odd) directly on frozen `Collatz.iter`:
   - **Terras (1976) / Everett (1977):** `∀ N ≥ 1`, `(terrasBadCount N : ℝ) ≤ 3 * (N : ℝ) ^ (23 / 24)` AND `(terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23` (`η = 1 / 24`), yielding natural density `0`.
   - **Korec (1994) `c = 4 / 5 = 0.80`:** `∀ N ≥ 1`, `(korecBadCount 4 5 N : ℝ) ≤ 8 * (N : ℝ) ^ (24999 / 25000)` (`η = 1 / 25000`).
   - **Full General Korec (1994):** for EVERY `p q : ℕ` with `0 < q` and `3 ^ q < 2 ^ (2 * p)` (i.e., `p / q > log₂(3) / 2 ≈ 0.79248125`), there exist `η ∈ (0, 1/2]` and `C > 0` such that `(korecBadCount p q N : ℝ) ≤ C * (N : ℝ) ^ (1 - η)` for ALL `N ≥ 1`, yielding natural density `0`.
   - **Cycle & Escaping-Orbit Inclusion:** every minimal valley of a nontrivial Collatz cycle and arbitrarily large tail minima of every escaping orbit fail both `HasFiniteStoppingTime` and `DropsBelowPower p q` (`p ≤ q`), placing them inside the `O(N^{1 - η})` exceptional set.
2. **Pillar 2 — Universal All-Words Two-Circuit Rearrangement Envelopes & Exact Algebraic Reduction on `{A, B}^m`:** moves beyond Christoffel words and bounded `t`-swap chains to ALL `binom(a + b, a)` words over any two circuits `{A, B}`:
   - **Global Rearrangement Envelope:** whenever `0 ≤ cocycleDet [A] [B]`, EVERY word `w` with `a` copies of `A` and `b` copies of `B` obeys `cycleNum (A^a ++ B^b) ≤ cycleNum w ≤ cycleNum (B^b ++ A^a)`.
   - **Universal Bilinear-Cocycle Identity & Smooth Divisibility:** on ALL `2^m` words `w ∈ {A, B}^m`, `cutDenZ [A] * cycleNum w = cycleNum [A] * cutDenZ w - cocycleDet [A] [B] * wordOtherWeight A w`, forcing `cutDen w ∣ wordOtherWeight A w` and `cutDen w ∣ wordOtherWeight B w` for ALL `binom(a + b, a)` words whenever `|cocycleDet [A] [B]|` is `{2, 3}`-smooth.
   - **Unconditional All-Words Exclusions:** whenever `cycleNum (B^b ++ A^a) < 6,174,023,680 * cutDen (B^b ++ A^a)`, NO word among all `binom(a + b, a)` permutations can form a nontrivial cycle — instantiated unconditionally on infinite families over both flat `{⟨2, 1⟩, ⟨1, 1⟩}` (`a = 1`, all `b ≥ 1`; all `1 ≤ a ≤ 170` with `2 * 9^a * 3^b ≤ 8^a * 4^b`) and non-flat `{⟨4, 2⟩, ⟨3, 2⟩}` (`a = 1`, all `b ≥ 1`; all `1 ≤ a ≤ 84` with `2 * 81^a * 27^b ≤ 64^a * 32^b`).
3. **Pillar 3 — Sharp Finite-`N` `3n + 1` vs. `5n + 1` Natural-Density Separation (`0` vs. `> 1 / 2` on `{1, ..., N}`):** upgrades Wave 18D's residue-class separation to actual finite-`N` integer counts on `Finset.Icc 1 N`: for EVERY `K ≥ 1` and EVERY `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)` (as well as every exact block multiple `N = m * 2 ^ (2 * K + 1)`), strictly `> 1 / 2` of all odd integers `n ∈ Icc 1 N` satisfy exponential `5n + 1` growth `5^K * n < 4^K * syr5Iter K n`, contrasted directly against Pillar 1's `O(N^{1 - η})` power-saving drop on `3n + 1`.

---

## Pillar 1 — Terras (1976) & Korec (1994) Power-Saving Almost-All Theorems

### Proof Architecture (Zero Measure Theory)

1. **Exact Affine Carry Decomposition (`syracuse_affine_identity`, `syracuse_carry_upper_bound`):**
   Defining `syrCarry n 0 = 0` and `syrCarry n (K + 1) = 3 * syrCarry n K + 2 ^ (syrValSum n K)`, every odd `n` satisfies:
   $$2^{S_K} x_K = 3^K n + \text{syrCarry}(n, K), \qquad \text{syrCarry}(n, K) \le 2^{S_K - K} (3^K - 2^K), \qquad x_K = \text{Collatz.iter}(S_K + K, n).$$
   Multiplying by `2^K` eliminates the `S_K`-dependence in the carry ratio:
   $$2^K \cdot 2^{S_K} x_K \le 2^K \cdot 3^K n + 2^{S_K} (3^K - 2^K).$$
   Whenever `M < S_K`, `n^{q - p} 3^{q K} ≤ 2^{q M}`, and `2^q 3^{q K} ≤ 2^{q K} n^p`, both RHS terms are bounded by `(1/2) 2^K 2^{S_K} n^{p/q}` (strictly for the carry term), forcing `x_K^q < n^p` and hence `DropsBelowPower p q n`.

2. **General Rational-Slope & Analytical Chernoff Bounds (`syracuse_short_sum_general_chernoff`):**
   - For ANY rational slope `a / b < 2` (`0 < b < a < 2 b`), setting `t = b / (a - b) > 1` yields `log(((1 + t)/2)^a / t^b) < 0` directly from `Real.log_lt_sub_one_of_pos`, giving `ρ ∈ (0, 1)` with `syrShortCount c K M / 2^M ≤ ρ^K` whenever `b * M ≤ a * K`.
   - For the sharp family `a = 2 b - 1` (`b ≥ 2`), the identity `((2b - 1)/(2b - 2))^2 * (b - 1)/b = 1 + 1/(4b(b - 1))` together with `Real.add_one_le_exp` gives the clean closed-form decay:
     $$\left(\frac{\text{syrShortCount}(c, K, M)}{2^M}\right)^b \le \exp\!\left(-\frac{2b - 3}{4(b - 1)(2b - 1)} K\right).$$
   - Concrete certificates: at `θ = 8 / 5` (`3^5 = 243 < 256 = 2^8`), `((syrShortCount c (5r) (8r)) / 2^{8r})^3 ≤ (65536 / 84375)^{3r} ≤ (1 / 2)^r`; at `θ = 127 / 64` (`3^{320} < 2^{508}`), `syrShortCount c (64r) (127r) / 2^{127r} ≤ exp(-(125 / 32004) r)`.

3. **Even-Integer Reduction & Finite-`N` Power-Saving Bounds:**
   - For Terras, every even `n ≥ 2` satisfies `Collatz.iter 1 n = n / 2 < n`, so the exceptional set is purely odd. Picking `r = (⌊log₂ N⌋ - 1) / 8` gives `terrasBadCount N ≤ 2^{3r} + (syrShortCount / 2^{8r}) N ≤ 3 N^{23/24}` for ALL `N ≥ 1`.
   - For Korec (`p < q`), writing `n = 2^j m` with `m` odd shows that if `m` satisfies `DropsBelowPower p q m` then `Collatz.iter (j + k) n = Collatz.iter k m` satisfies `(iter (j + k) n)^q < m^p ≤ n^p`. Thus `korecBadCount p q N ≤ ∑_{j=0}^{⌊log₂ N⌋} korecBadOddCount p q (N / 2^j)`, and for any `η ∈ (0, 1/2]` the geometric tail `∑ (2^{-(1-η)})^j ≤ ∑ (3/4)^j ≤ 4` preserves the exact power-saving exponent `1 - η` with constant factor `4`.

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `syracuse_affine_identity` | `2 ^ syrValSum n K * syrIter K n = 3 ^ K * n + syrCarry n K ∧ K ≤ syrValSum n K ∧ syrIter K n = Collatz.iter (syrValSum n K + K) n` for all odd `n`, `K : ℕ`. |
| `syracuse_carry_upper_bound` | `syrCarry n K ≤ 2 ^ (syrValSum n K - K) * (3 ^ K - 2 ^ K)` and the `2^K`-scaled affine inequality for all odd `n`, `K : ℕ`. |
| `syracuse_short_sum_general_chernoff` | General rational-slope decay `≤ ρ^K` (`a < 2b`), sharp `a = 2b - 1` `exp` family, concrete `θ = 8/5` (`(1/2)^r` cube bound), and concrete `θ = 127/64` (`exp(-125r/32004)`). |
| `terras_explicit_power_saving` | `∀ N ≥ 1`, `(terrasBadCount N : ℝ) ≤ 3 * N ^ (23 / 24) ∧ (terrasBadCount N) ^ 24 ≤ 3 ^ 24 * N ^ 23`. |
| `terras_almost_all_finite_stopping_time` | `∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, (terrasBadCount N : ℝ) < ε * N`. |
| `korec_four_fifths_power_saving` | `∀ N ≥ 1`, `(korecBadCount 4 5 N : ℝ) ≤ 8 * N ^ (24999 / 25000)`. |
| `korec_general_power_saving` | `∀ p q, 0 < q → 3 ^ q < 2 ^ (2 * p) → ∃ η C, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C ∧ ∀ N ≥ 1, korecBadCount p q N ≤ C * N ^ (1 - η)`. |
| `korec_almost_all_drop_below_power` | Full Korec (1994): `∀ p q, 0 < q → 3 ^ q < 2 ^ (2 * p) → ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, (korecBadCount p q N : ℝ) < ε * N`. |
| `cycle_min_and_escaping_tail_in_korec_exceptional` | Every minimal valley of a nontrivial `CircuitPath` cycle and arbitrarily large tail minima of every escaping orbit fail `HasFiniteStoppingTime` and `DropsBelowPower p q` (`p ≤ q`), belonging to the `O(N^{1 - η})` exceptional sets. |

---

## Pillar 2 — Universal All-Words Two-Circuit Rearrangement Envelopes & Algebraic Reduction

### Exact Algebraic Structure on ALL `binom(a + b, a)` Words

With `cycleNum w := circuitOffset w` (satisfying `cutDen w * x = cycleNum w` on closed paths) and `wordOtherWeight A w := ∑_{i : w_i ≠ A} 2^{S(w_{<i})} 3^{K(w_{>i})}`:

1. **Global All-Words Envelope (`two_circuit_all_words_num_envelope`):** Using `defectZ_block_swap` and the nonnegativity of the geometric block factor `circuitGeomSum C n ≥ 0`, structural induction on `w` proves that for ANY circuits `A, B` with `0 ≤ cocycleDet [A] [B]` and EVERY permutation `w` of `A^a ++ B^b`:
   $$\text{cycleNum}(A^a B^b) \le \text{cycleNum}(w) \le \text{cycleNum}(B^b A^a).$$
2. **All-Words Bilinear-Cocycle Identity & Smooth Divisibility (`two_circuit_all_words_cocycle_identity`, `two_circuit_smooth_det_all_words_divisibility`):**
   On EVERY word `w ∈ {A, B}^m` (all `2^m` words):
   $$D_A \cdot \text{cycleNum}(w) = r_A \cdot D(w) - \Delta_{A, B} \cdot \text{wordOtherWeight}_A(w),$$
   $$D_B \cdot \text{cycleNum}(w) = r_B \cdot D(w) + \Delta_{A, B} \cdot \text{wordOtherWeight}_B(w),$$
   where `Δ_{A, B} = cocycleDet [A] [B]`. Whenever `w` closes a cycle and `|Δ_{A, B}|` is `{2, 3}`-smooth (`oddCoprime3 |Δ_{A, B}| = 1`, e.g., `Δ = +6` on `{⟨2,1⟩, ⟨1,1⟩}` or `Δ = +648` on `{⟨4,2⟩, ⟨3,2⟩}`), coprimality `gcd(cutDen w, 6) = 1` forces `cutDen w ∣ wordOtherWeight A w` and `cutDen w ∣ wordOtherWeight B w` for ALL `binom(a + b, a)` words.
3. **Unconditional All-Words Exclusions (`two_circuit_all_words_excluded_of_envelope`, `two_circuit_all_words_concrete_infinite_families`):**
   Coupling `cycleNum w ≤ cycleNum (B^b ++ A^a)` with Wave 17D's universal floor `universal_min_valley_ge_6174023680` kills ALL `binom(a + b, a)` words simultaneously whenever `cycleNum (B^b ++ A^a) < 6,174,023,680 * cutDen (B^b ++ A^a)`:
   - **Flat `{⟨2, 1⟩, ⟨1, 1⟩}`:** all `b ≥ 1` at `a = 1`, and all `1 ≤ a ≤ 170` whenever `2 * 9^a * 3^b ≤ 8^a * 4^b` (certified by `12 * 9^170 < 6174023679 * 8^170`).
   - **Non-flat smooth `{⟨4, 2⟩, ⟨3, 2⟩}`:** all `b ≥ 1` at `a = 1`, and all `1 ≤ a ≤ 84` whenever `2 * 81^a * 27^b ≤ 64^a * 32^b` (certified by `1296 * 81^84 < 85 * 6174023680 * 64^84`).

### Pillar 2 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `two_circuit_all_words_num_envelope` | Exact adjacent-swap identity and global envelope `cycleNum (A^a ++ B^b) ≤ cycleNum w ≤ cycleNum (B^b ++ A^a)` for all `binom(a + b, a)` permutations when `0 ≤ cocycleDet [A] [B]`. |
| `two_circuit_all_words_cocycle_identity` | Exact linear and bilinear cocycle identities relating `cycleNum w`, `cutDenZ w`, `cocycleDet [A] [B]`, and `wordOtherWeight` on ALL `2^m` words `w ∈ {A, B}^m`. |
| `two_circuit_smooth_det_all_words_divisibility` | For any `{2, 3}`-smooth pair (`oddCoprime3 |cocycleDet [A] [B]| = 1`), any closing word `w ∈ {A, B}^m` satisfies `cutDen w ∣ wordOtherWeight A w ∧ cutDen w ∣ wordOtherWeight B w`; verified on `{⟨2,1⟩, ⟨1,1⟩}` and `{⟨4,2⟩, ⟨3,2⟩}`. |
| `two_circuit_all_words_excluded_of_envelope` | `cycleNum (B^b ++ A^a) < 6,174,023,680 * cutDen (B^b ++ A^a)` excludes nontrivial cycles across ALL `binom(a + b, a)` permutations simultaneously. |
| `two_circuit_all_words_concrete_infinite_families` | Unconditional all-words exclusions for infinite families over `{⟨2, 1⟩, ⟨1, 1⟩}` (`a = 1`, all `b ≥ 1`; `1 ≤ a ≤ 170` with `2 * 9^a * 3^b ≤ 8^a * 4^b`) and `{⟨4, 2⟩, ⟨3, 2⟩}` (`a = 1`, all `b ≥ 1`; `1 ≤ a ≤ 84` with `2 * 81^a * 27^b ≤ 64^a * 32^b`). |

---

## Pillar 3 — Sharp Finite-`N` `3n + 1` vs. `5n + 1` Natural-Density Separation

Using `syrCValSum` periodicity mod `2 ^ (2 * K + 1)` together with Wave 18D's exact binomial identity `2 * syrShortCount 5 K (2 * K) = 2 ^ (2 * K) + Nat.choose (2 * K) K` and the strict central binomial inequality `2 ^ (2 * K) < (2 * K + 1) * Nat.choose (2 * K) K` (for `K ≥ 1`), across `q = N / 2 ^ (2 * K + 1)` complete periods we obtain:
$$2 \cdot \text{fiveGrowCount}(K, N) \ge q \cdot 2^{2K} + q \binom{2K}{K} > (q + 1) \cdot 2^{2K} \ge \text{oddCount}(N)$$
whenever `q ≥ 2 * K + 1`, i.e., `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)`. For exact block multiples `N = m * 2 ^ (2 * K + 1)` (`m ≥ 1`), the odd growth fraction is at least `1 / 2 + C(2K, K) / 2 ^ (2K + 1) > 1 / 2`.

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `five_n_plus_one_finite_N_growth_density` | `oddCount N < 2 * fiveGrowCount K N` and `(1 / 2 : ℝ) < fiveGrowCount K N / oddCount N` for all `K ≥ 1`, `N ≥ (2 * K + 1) * 2 ^ (2 * K + 1)` (and exact `≥ 1/2 + C(2K,K)/2^{2K+1}` on all multiples `m * 2^{2K+1}`). |
| `terras_korec_vs_five_n_plus_one_finite_N` | Unified finite-`N` contrast: `3n + 1` fails Terras on `≤ 3 N^{23/24}` and Korec `4/5` on `≤ 8 N^{24999/25000}` integers in `Icc 1 N` (`→ 0`), while `5n + 1` grows exponentially by `(5/4)^K` on `> 1 / 2` of odd integers in `Icc 1 N`. |

---

## Verification & Audit Summary

- **Python verification (`scripts/wave19_19a.py`):** exit code `0`, **3.21 s** wall time, **12.5 MiB** peak RSS (`timeout 30`). Verified affine carry identity & `Collatz.iter` bridge, Chernoff certificates (`θ = 8/5`, `θ = 127/64`, `a = 2b - 1`), Terras/Korec small-`N` bad sets, all-words envelopes & bilinear cocycle identities across all `510` words (`m = 1..8`) on 4 circuit pairs, infinite-family integer certificates (`a ≤ 170` flat, `a ≤ 84` non-flat), and finite-`N` `5n + 1` densities (`K = 1..5`).
- **Lean kernel verification (`Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean`):** single-file `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean`, exit code `0`, **48.66 s** wall time, **7.19 GiB** peak RSS (`7,538,232` KiB), **0 errors**, **0 warnings**.
- **Axiom & Hygiene Audit:** all **16/16** public theorems depend solely on `[propext, Classical.choice, Quot.sound]`; zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `import Mathlib`, and zero non-public metadata.
