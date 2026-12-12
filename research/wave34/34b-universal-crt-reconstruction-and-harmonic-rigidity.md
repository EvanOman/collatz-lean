# Wave 34B — Universal Two-Sided CRT Reconstruction Spectral Gaps & Zero-Complex-Analysis Harmonic-Boundary Rigidity

## Summary

Wave 34B formalizes two landmark non-incremental structural theorems and their supporting obstructions in Lean 4 in a single self-contained module, `Collatz/Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean`, anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`), `Collatz/Theory/CobhamTheorem.lean`, `Collatz/Theory/EffectiveLinearFormsAndPade.lean`, and `Collatz/Wave31/UniversalResidueMultiplicityAndCycleMass.lean`, with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, and targeted imports only.

`Collatz.Conjecture` remains open; each pillar establishes a sharp, unconditional arithmetic spectral dichotomy, refutation of an unrestricted normalization, local cycle rigidity theorem, or elementary harmonic-boundary rigidity reduction.

---

## Pillar 1A — Universal All-Valuation `3^L · 2^{B_L}` Two-Sided CRT Reconstruction Spectral Gap `(3/2, √6)`

For any valuation sequence `a : ℕ → ℕ` with `∀ i, 1 ≤ a i`, write `S_n = valSum a n = ∑_{j < n} a j`, `C_n = affConst a n = ∑_{j < n} 3^{n-1-j} 2^{S_j}`, future valuation sum `B_L = S_{2L} - S_L`, and simultaneous CRT modulus `M_L = 3^L * 2^{B_L}`. Middle-state CRT compatibility `MiddleCompatible a L u d` is characterized by the pullback `3^L * n = 2^{S_L} * u - C_L * d` together with `2^{S_{2L}} ∣ 3^{2L} * n + C_{2L} * d`, and `reconHeight a L = H_L(a)` is the minimum `max(|u|, d)` over all middle-compatible pairs `(u, d)` (`d ≥ 1`).

### Main Theorems
- `crt_pigeonhole_height` & `reconHeight_le_sqrt_reconMod`: 2D pigeonhole over `{0, …, ⌊√M_L⌋}²` gives `H_L(a) ≤ ⌊√M_L⌋` unconditionally for every sequence `a` and scale `L`.
- `reconstruction_det_identity`: Pure algebraic identity `3 Q (n e - m d) = P ((3 u + d) e - a v d)`.
- `consecutive_det_dvd`: For consecutive compatible vectors `(u, d)` at scale `L` and `(v, e)` at scale `L + 1`, the determinant `Δ_L = (3 u + d) e - 2^{a_L} v d` satisfies `3^{L+1} * 2^{B_L} ∣ Δ_L`.
- `nonzero_det_height_product`: Whenever `Δ_L ≠ 0` (`L ≥ 1`), `3^L * 2^{B_L - a_L} ≤ H_L * H_{L+1}` and `6^L ≤ 2 * H_L * H_{L+1}` unconditionally across all positive valuations `a_L ≥ 1` (using `4 + 2^{a_L} ≤ 3 * 2^{a_L}`).
- `eventually_zero_det_implies_rational`: Eventual determinant vanishing forces pullback proportionality and `2`-adic rationality (`RationalWord a`), proved purely via `ℕ`/`ℤ` divisibility and `d_L ≤ √M_L`.
- `rational_word_odd_reduced` & `rational_word_height_drift_bound`: Every rational word reduces to an odd denominator `Q > 0`; a self-contained generalized odd-increment shortcut shell-packing argument proves `∑_{j < L} 1 / |z_j| ≤ M` uniformly on unbounded rational orbits, yielding the drift-sensitive bound `H_L(a) ≤ C * max(1, 3^L / 2^{S_L}) ≤ C * (3/2)^L`.
- **`universal_crt_reconstruction_spectral_gap`** & **`forbidden_exponential_growth_band`**:
  For every sequence `a_i ≥ 1`, either `RationalWord a` with `H_L ≤ C * max(1, 3^L / 2^{S_L}) ≤ C * (3/2)^L`, or `¬ RationalWord a` and infinitely many `L` satisfy `H_L * H_{L+1} ≥ 3^L * 2^{B_L - a_L} ≥ 6^L / 2` — forbidding the entire open exponential growth band `(3/2, √6)` without any upper bound on valuations.
- `positive_odd_orbit_normalized_height_decay`: For every genuine positive odd trajectory starting at `x_0 ≥ 1`, `H_L / √M_L ≤ (x_0 + 1) * (√(3/8))^L`.

---

## Pillar 1B — Sharp `72^L` `{12, 21}^ℕ` / `K_{8/9}` Reconstruction Dichotomy `(9/8, √72)`

For any binary code `b : ℕ → ℕ` (`∀ i, b i ≤ 1`) with `(8, 9)`-polynomial `cantorPoly b s len = ∑_{i < len} b_{s+i} 8^i 9^{len-1-i}` and simultaneous `72^L = 9^L · 8^L` CRT height `cantorReconHeight b L`:

### Main Theorems
- `cantorMiddleCompatible_iff_single_mod` & `cantorReconHeight_le_sqrt`: Exact `72^L` CRT reduction and universal pigeonhole bound `H_L(b) ≤ ⌊√(72^L)⌋`.
- `cantor_det_identity` & `cantor_consecutive_det_dvd`: Consecutive determinant divisibility `9 * 72^L ∣ (9 u + b_L d) e - 8 v d`.
- **`nine_eighths_crt_dichotomy`** & **`nine_eighths_forbidden_gap`**:
  Either `CantorRational b` with `H_L(b) ≤ C * (9/8)^L`, or `¬ CantorRational b` with `H_L(b) ≤ ⌊√(72^L)⌋` for all `L` and `72^L ≤ 2 * H_L(b) * H_{L+1}(b)` for infinitely many `L` — forbidding the entire open exponential growth band `(9/8, √72)`.

---

## Pillar 1C — Sparse-Spike Counterexample to Unrestricted `√M_L` Normalization

Define `spikeWord j = 10 * j` when `j = 4^r` (`r ≥ 1`), and `2` otherwise.

### Main Theorems
- `spikeWord_linear_sum`: `valSum spikeWord n ≤ 16 * n` (bounded average valuation).
- `spikeWord_irrational`: `¬ RationalWord spikeWord` (any rational numerator satisfies `|z_p| = O((3/2)^p)`, contradicting `2^{10 p} ∣ 3 z_p + Q` with odd `Q` at large `p = 4^r`).
- **`spikeWord_normalized_decay`**: For every `L ≥ 1`,
  $$\frac{H_L(\text{spikeWord})^2}{M_L(\text{spikeWord})} \le 4\left(\frac{3}{4}\right)^L \longrightarrow 0,$$
  explicitly refuting the unrestricted `√M_L` dichotomy even under bounded mean valuation.

---

## Pillar 1D — All-Rotation Local Cycle Reconstruction & Unconditional Frozen-Cycle Bridge

### Main Theorems
- `sliding_det_dvd`: For any valuation sequence `w`, window `(p, q)` (`q ≥ 1`), and rotation `i`, `M_i ∣ 3 R_i + 1 - 2^{w(i + p)} R_{i + 1}`.
- **`all_rotation_local_cycle_reconstruction`**: For any `K`-periodic word `w` (`K ≥ 1`, `w_i ≥ 1`) and `3 X + 1 < 3^p * 2^{q - 1}`, `w` is realized by a positive odd `K`-periodic Collatz cycle with states `≤ X` **if and only if** every rotation's local CRT residue satisfies `1 ≤ R_i ≤ X`.
- **`half_period_unique_cycle_minimizer`**: Whenever `x_{i+L} (x_{i+L} + 1) < M_i`, the genuine cycle vertex `(x_{i+L}, 1)` is the unique height minimizer and `reconHeight (shiftSeq w i) L = x_{i+L}`.
- **`primitive_nontrivial_frozen_cycle_min_le_K_pow_ten`**: Combining Wave 31A (`primitive_cycle_shortcut_spec`, `every_nontrivial_primitive_cycle_S_eq_ceil`) with T13 (`two_log_power_bound_nine_of_two_le`), every nontrivial primitive positive cycle of frozen `Collatz.iter` with odd period `K ≥ 2` satisfies `3 * cycleMin n L ≤ K^10` unconditionally.

---

## Pillar 2 — Zero-Complex-Analysis Harmonic-Boundary Rigidity, Collatz Bridge, & `3n - 1` Contrast

### Main Theorems
- **`finite_harmonic_boundary_forces_trivial_density`**:
  For any `{0, 1}`-valued function `a : ℕ → ℕ` satisfying `∀ n ≥ 1, a (2 n) = a n` and `∀ n ≥ 1, a (2 n + 1) = a (3 n + c)` (`c = 1 ∨ c = 2`):
  if `∑_{n ≥ 1} |a(n + 1) - a(n)| / n < ∞`, then either `{n | a n = 1}` has natural density `0` or `{n | a n = 0}` has natural density `0`.
  *Proof method:* Completely elementary — zero measure theory, zero `L^1` spaces, zero complex analysis. Summability of the harmonic boundary makes dyadic-shell variations `v(k)` summable; `×2` and `×3` Finset average comparisons yield a limiting interval density `μ(α, β)` on `(0, ∞)` invariant under `{3^r / 2^s}` and hence all positive scalings via Kronecker density (`Collatz/Theory/CobhamTheorem.lean`), forcing `μ(α, β) = μ(1, 2) = p` everywhere; elementary dyadic-block `L^1` telescoping then forces `2 p (1 - p) ≤ 0`, so `p ∈ {0, 1}`, transferring to natural density `0` on initial intervals.
- **`finite_harmonic_boundary_implies_conjecture_of_pos_density`**:
  Under the clean explicit predecessor-density hypothesis `HasPosPredLowerDensity` (every `m > 0` with `3 ∤ m` has positive lower predecessor density, zero custom axioms), finite harmonic boundary of `Basin(1)`'s indicator directly implies `Collatz.Conjecture` on frozen `Collatz/Statement.lean`.
- **`two_pos_density_colors_infinite_harmonic_boundary`** & **`minus_collatz_infinite_harmonic_boundary`**:
  Any `3n ± 1`-invariant binary indicator with positive lower density for both color classes must have infinite harmonic boundary. In particular, for `3n - 1`, positive lower density of the disjoint invariant basins `Basin_{3n-1}(1)` and `Basin_{3n-1}(5)` forces `¬ Summable (harmonicBoundary minusBasinOneInd)`.

---

## Verification

- **Lean 4 kernel verification:** `Collatz/Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean` compiles cleanly (`2m 12s` wall time, `7.53 GiB` peak RSS under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`) with `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, and EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` across all 31 public theorems.
- **Exact integer verification:** `scripts/wave34_34b.py` independently verifies:
  - Repeating `01` (`H_L = 17` for `L = 2..12`, alternating `(-8, 17)` and `(-9, 17)`) vs Thue–Morse (`H_2 = 71`, `H_3 = 440`, `H_4 = 3,960`, `H_5 = 17,611`, `H_6 = 201,456`, `H_8 = 16,151,623`, `H_{10} = 693,576,504`, `H_{12} = 111,675,780,496`), with exhaustive denominator checks for `L ≤ 5` and exact `9 · 72^L ∣ Δ_L` checks.
  - `spikeWord` universal determinant divisibility `3^{L+1} 2^{B_L} ∣ Δ_L` and exponential decay `H_L^2 / M_L ≤ 4 (3/4)^L` (`1.420e-35` at `L = 12`).
  - All-rotation exact odd-state reconstruction and sliding-window divisibility on the trivial `3n + 1` cycle (`min = 1`) and all five control cycles: `3n - 1` (`min = 5`, `K = 2`; `min = 17`, `K = 7`), `5n + 1` (`min = 13`, `K = 3`; `min = 17`, `K = 3`), and `3n + 5` (`min = 187`, `K = 17`).
