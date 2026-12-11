# Wave 28B — Exact Sturmian–Mahler Orbit-Top-Bit Rigidity via T13 Irrationality, Benford Leading-Bit Laws & Multi-Defect `2`-Adic Diophantine Locks

**Lean module:** `Collatz/Wave28/SturmianMahlerCarryAndMultiDefect.lean`  
**Verification script:** `scripts/wave28_28b.py` (`0.105s`, exact `int` / `Fraction`, peak RSS `12.8 MB`)  
**Build & Audit:** `110.23s` (`1:50.23`, peak RSS `7.95 GB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`; **8 public theorems**, **0 errors**, **0 warnings**, **0 `sorry`/`admit`/`native_decide`/custom axioms**; every public theorem audited strictly within `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

Wave 28B deepens Wave 25R's **Test 15 (Aperiodic Integrality Gate)** directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) along two complementary pillars — sharpening Wave 27B's `± W₀` MSB-carry window rigidity to **exact `± 1` bit-for-bit Sturmian agreement** on exponentially growing windows and establishing exact **multi-defect `2`-adic / Archimedean Mahler-`Z` Diophantine locks** on exponentially growing sublinear-gap shadows such as `aperSeq`:

1. **Pillar 1 — Exact Sturmian–Mahler Orbit-Top-Bit Rigidity, T13 Exponential-Window Coupling & Exact Benford Leading-Bit Law:**
   - **Exact Log-Phase & MSB-Carry Characterization (`divergent_log_phase_and_msb_carry_iff`):**
     - On every odd `x ≥ 1`, `isMsbCarryStep x = true` holds **if and only if** `2 - log₂ 3 ≤ {log₂ x}` **or** the exact power-of-`2` edge case `3 x + 1 = 2^{bitLen x + 1}` occurs (i.e., `x = (4^k - 1) / 3 = 10101…1₂`, where `Collatz.iter (bitLen x + 2) x = 1`).
     - Because `Collatz.iter` reaching `1` is impossible on any divergent orbit `IsDivergentOrbit x₀`, every divergent orbit enjoys a **zero-margin exact equivalence**:
       $$\mathrm{isMsbCarryStep}(x_K) = \mathrm{true} \iff 2 - \log_2 3 \le \{\log_2 x_K\}.$$
     - For every odd orbit with `c_∞ < ∞` (`Summable (syrTerm x₀)`), writing `R_K = c_∞ - syrScaled x₀ K > 0`, the exact logarithmic phase error `ε_K := log₂(c_∞ / syrScaled x₀ K) = -log₂(1 - R_K / c_∞)` obeys:
       $$\log_2 x_K = K \log_2 3 - S_K + \log_2 c_\infty - \varepsilon_K, \qquad 0 < \varepsilon_K \to 0,$$
       and whenever `R_K ≤ c_∞ / 2`, `ε_K ≤ 2 R_K / (c_∞ \ln 2) < 3 R_K / c_∞`.
   - **Sturmian Boundary-Lock Theorem (`divergent_sturmian_boundary_lock`):**
     - Defining the exact irrational Sturmian rotation word `sturmianMsb θ K := decide (2 - log₂ 3 ≤ Int.fract (K * log₂ 3 + θ))`, at every step `K` of a finite-`c_∞` divergent orbit where `Int.fract (K * log₂ 3 + log₂ c_∞)` avoids the shrinking boundary strip `[0, ε_K) ∪ [2 - log₂ 3, 2 - log₂ 3 + ε_K)`, we have **exact bit-for-bit equality**:
       $$\mathrm{isMsbCarryStep}(\mathrm{syrOdd}\, x_0\, K) = \mathrm{sturmianMsb}(\log_2 c_\infty)\, K.$$
   - **Landmark Coupling with Theory T13 (`divergent_exp_t13_sturmian_windows_and_balance`):**
     - Any sub-`log₂ 3` valuation drift (`∃ p q K₀, q > 0 ∧ 2^p < 3^q ∧ ∀ K ≥ K₀, q S_K ≤ p K` — covering all exponentially growing shadows including `aperSeq`) forces exponential orbit growth `x_K ≥ C β^K` (`β > 1`).
     - On **every** exponentially growing divergent orbit (`x_K ≥ C β^K`, `β > 1`), `Summable (syrTerm x₀)` holds automatically and `ε_K ≤ C' β^{-K}` decays exponentially.
     - Combining `ε_K ≤ C' β^{-K}` with Theory T13's effective two-log irrationality bound (`two_log_power_bound_nine`: `|S \ln 2 - K \ln 3| ≥ \ln(4/3) / K^9`), any two hits `K₀ ≤ K₁ < K₂` into the same boundary strip satisfy **exponential exception separation**:
       $$K_2 - K_1 \ge c_{\mathrm{sep}} \cdot \beta^{K_1 / 9} \ge c_{\mathrm{sep}} \cdot \beta^{K_1 / 10}.$$
     - **Sharp Consequence:** For every `K ≥ K₁`, there exists a contiguous window `[K', K' + W')` (`K' ≥ K`, `W' ≥ c_win · β^{K / 9} ≥ c_win · β^{K / 10}`) on which:
       1. `isMsbCarryStep (syrOdd x₀ (K' + j)) = sturmianMsb (log₂ c_∞) (K' + j)` **100% bit-for-bit**;
       2. **Exact `± 1` Sturmian balance** `|(syrMsbWindow x₀ a L : ℤ) - (syrMsbWindow x₀ b L : ℤ)| ≤ 1` for all subwindows `[a, a + L), [b, b + L) ⊆ [K', K' + W')` (collapsing Wave 27B's `2 W₀` bound to `1`);
       3. **Exact Sturmian factor complexity `P(L) ≤ L + 1`** on `[K', K' + W')`.
   - **Exact Benford Leading-Bit Law & Syndeticity (`divergent_benford_leading_prefix_law_and_syndeticity`):**
     - Using Theory T14C's Kronecker density (`CobhamTheorem.kronecker_small_pos_linear_comb`) and an elementary telescoping equidistribution proof for irrational rotations, on **every** finite-`c_∞` divergent orbit, **every** bit-length `b ≥ 1` and **every** leading `b`-bit binary prefix `w ∈ [2^{b-1}, 2^b)` occurs **syndetically** (uniformly bounded gaps `G`) and with **exact Benford asymptotic density**:
       $$\lim_{N \to \infty} \frac{\mathrm{benfordCount}(x_0, b, w, N)}{N} = \log_2\!\Bigl(1 + \frac{1}{w}\Bigr).$$
     - In particular, taking `w = 2^b - 1 = 11…1₂` (`b ≥ 2`), arbitrarily long leading `1`-bit carry chains triggering MSB-carry steps with `oddCarry ≥ 3` occur syndetically with exact density `log₂(1 + 1 / (2^b - 1))`.

2. **Pillar 2 — Exact Mahler-`Z` Exponential Approximation Locks, Multi-Defect `2`-Adic Pinning, `aperSeq` Shrinking-Cantor Rigidity & Honest Wall:**
   - **Exact Mahler-`Z` Exponential Approximation Law (`divergent_mahler_z_exponential_lock`):**
     - At any expanding block run `p^L` (`D = 3^{|p|} - 2^{S(p)} > 0`, `C = patCarry p`, `N_K = (D x_K + C) / 2^{L S(p)}`), combining `2^{L S(p)} N_K = D x_K + C` with the exact Mahler-tail contraction `T_K - C/D = (2^{S(p)} / 3^{|p|})^L (T_{K + L|p|} - C/D)` yields the **exact exponential-denominator Mahler-`Z` identity**:
       $$\Bigl|N_K - \frac{D \cdot 3^K}{2^{S_K + L \cdot S(p)}} \, c_\infty\Bigr| = \frac{|C - D \cdot \mathrm{mahlerTail}\, x_0\, (K + L |p|)|}{3^{L \cdot |p|}}.$$
     - For `p = [1, 2]`, the denominator is **`9^L`**.
   - **Fixed-Point Uniqueness & Exact Multi-Defect `2`-Adic Pinning (`multi_defect_two_adic_pinning_and_fp_uniqueness`):**
     - Defining the integer defect discriminant `defectDisc p e := D(p) C(e) - C(p) D(e)`, we prove via cyclic rotation `3 C(a :: rest) - D(a :: rest) = 2^a C(rest ++ [a])` that for all nonempty positive valuation blocks `p, e` with `2^{S(p)} < 3^{|p|}`:
       $$\mathrm{defectDisc}(p, e) = 0 \iff p \mathbin{++} e = e \mathbin{++} p.$$
       Thus **no two distinct primitive expanding blocks share a `3n - 1` fixed point** (confirmed exhaustively in Python across all 529 expanding pairs up to length 4, finding 39 commuting pairs and 0 non-commuting collisions), and every genuine defect `e` has `defectDisc p e ≠ 0`.
     - Across any multi-defect configuration `p^{L₁} ++ e ++ p^{L₂}` with `ν := twoVal |defectDisc p e| < L₂ S(p) + S(e) + 1`, the exact affine jump `(2 : ℤ)^{S(e)} (D x₂ + C) = (3 : ℤ)^{|e|} (D x₁ + C) + defectDisc p e` forces **exact `2`-adic valuation pinning** `twoVal (D x_K + C) = L₁ S(p) + ν` and the exact odd-quotient congruence
       $$2^{L_2 S(p) + S(e) + 1 - \nu} \;\Bigm|\; \bigl(3^{L_1 |p| + |e|} q + \mathrm{defectDisc}(p, e) / 2^\nu\bigr).$$
     - **Concrete Instantiations for `p = [1, 2]`:**
       - `e = [1]` (`defectDisc = -4`, `ν = 2`, `L₂ ≥ 1`): `twoVal (x_K + 5) = 3 L₁ + 2`, `q % 8 = 3`, `x_{after} + 5 = 2 (3 · 9^{L₁} q - 1)`, `2^{3 L₂} ∣ (3 · 9^{L₁} q - 1)`.
       - `e = [1, 1]` (`defectDisc = -20`, `ν = 2`, `L₂ ≥ 1`): `twoVal (x_K + 5) = 3 L₁ + 2`, `q % 8 = 5`, `x_{after} + 5 = 9^{L₁ + 1} q - 5`, `2^{3 L₂ + 1} ∣ (9^{L₁ + 1} q - 5)`.
   - **Exact `aperSeq` Multi-Defect Recurrence, Two-Scale Mahler-`Z` Lock & Shrinking-Cantor Zero-Outer-Measure Rigidity (`aperSeq_multidefect_mahler_z_and_cantor_rigidity`):**
     - Between consecutive `[1, 2]`-runs at `K_m = 4m² + 1` (`L_m = 4m + 1`) and `K_{m+1} = 4(m+1)² + 1` in `aperSeq`, the defect is **always** `e = [1, 1]`, and the tail satisfies `aperTail(4m² + 1) < 5` and `20/9 < 5 - aperTail(4m² + 8m + 3) < 4`.
     - Consequently, **every** odd orbit `x₀` realizing `aperSeq` from any shift `K₀` automatically has `c_∞ < ∞`, `mahlerTail x₀ (K₀ + k) = aperTail k`, and for every `m ≥ 1` (with `q_m = (x_{K_m} + 5) / 2^{3 L_m + 2}`):
       - **Exact valuation & mod-8 lock:** `twoVal (x_{K_m} + 5) = 3 L_m + 2 = 12m + 5` and `q_m % 8 = 5`;
       - **Exact coupled two-run Diophantine recurrence:** `9^{L_m + 1} q_m = 2^{3 L_{m+1} + 2} q_{m+1} + 5` (i.e., `9^{4m+2} q_m = 2^{12m+17} q_{m+1} + 5`);
       - **Exact two-scale Mahler-`Z` fractional-part lock:** setting `α_m = (3^{K_m} / 2^{S_{K_m} + 3 L_m + 2}) c_∞` and `α'_m = 4 α_m`,
         $$\frac{5}{9 \cdot 9^{L_m}} < q_m - \alpha_m < \frac{1}{9^{L_m}}, \qquad \forall n \in \mathbb{Z},\; |\alpha_m - n| > \frac{5}{9 \cdot 9^{L_m}}, \qquad \frac{20}{9 \cdot 9^{L_m}} < 4 q_m - \alpha'_m < \frac{4}{9^{L_m}}.$$
     - **Shrinking-Cantor Zero-Outer-Measure Rigidity:** For any `K₀, s₀`, any bounded interval `[A, B]` (`0 ≤ A < B`), and any `ε > 0`, there exist `m ≥ 1` and a finite list of real intervals of total length `< ε` covering every `c ∈ [A, B]` compatible with the level-`m` `aperSeq` Mahler-`Z` lock.
   - **Honest Wall & `3n - 1` Contrast (`wave28b_honest_wall`):**
     - **`3n - 1` `5`-Cycle Benford Contrast:** Along `5 → 7 → 5` (`101₂ → 111₂ → 101₂`), 3-bit prefixes `4 (100₂)` and `6 (110₂)` occur **zero** times forever, while `5 (101₂)` occurs with count `(N + 1) / 2` and exact density `1 / 2 ≠ log₂(1 + 1 / 5)`.
     - **Finite-Horizon Survival Wall on `aperSeq`:** For **every** finite `M ≥ 1`, there exists an odd integer `x₀` and `c_M := x₀ + aperTail 0` realizing `aperSeq` through horizon `4(M + 1)² + 3` that simultaneously satisfies **all `M`** exact `2`-adic locks (`twoVal = 3 L_m + 2`, `q_m % 8 = 5`), **all `M - 1`** coupled two-run recurrences `9^{L_m + 1} q_m = 2^{3 L_{m+1} + 2} q_{m+1} + 5`, and **all `M`** two-sided Mahler-`Z` exponential locks `5 / (9 · 9^{L_m}) < q_m - α_m < 1 / 9^{L_m}`. (Note also why a naive claim excluding dyadic or `{2, 3}`-smooth `c_∞` from the level-`m` lock fails: the denominator `2^{S_{K_m} + 3 L_m + 2} ≈ 2^{6 m^2}` grows quadratically in the exponent, dwarfing `9^{L_m} ≈ 2^{12.68 m}`.) Thus no finite-horizon slice of multi-defect or Cantor-measure locks can refute `aperSeq`, cleanly isolating **infinite-horizon global `2`-adic / Archimedean carry coupling** as the exact remaining Test-15 wall.

---

## Theorem Inventory (`Collatz.Wave28.SturmianMahlerCarryAndMultiDefect`)

| # | Public Theorem | Pillar | Key Content |
|---|---|---|---|
| 1 | `divergent_log_phase_and_msb_carry_iff` | 1 | Exact odd MSB-carry iff (`{log₂ x} ≥ 2 - log₂ 3` or `3x+1 = 2^{d+1}`), zero-margin iff on every divergent orbit, and exact log-phase identity `log₂ x_K = K log₂ 3 - S_K + log₂ c_∞ - ε_K` with `0 < ε_K → 0` and `ε_K ≤ 2 R_K / (c_∞ ln 2)` |
| 2 | `divergent_sturmian_boundary_lock` | 1 | Exact bit-for-bit agreement `isMsbCarryStep (syrOdd x₀ K) = sturmianMsb (log₂ c_∞) K` whenever `Int.fract (K log₂ 3 + log₂ c_∞)` avoids `[0, ε_K) ∪ [2 - log₂ 3, 2 - log₂ 3 + ε_K)` |
| 3 | `divergent_exp_t13_sturmian_windows_and_balance` | 1 | Sub-`log₂ 3` drift ⇒ exponential growth `C β^K`; exponential decay `ε_K ≤ C' β^{-K}`; T13 exception separation `K₂ - K₁ ≥ c_sep β^{K₁/9}`; exponentially growing windows (`W' ≥ c_win β^{K/9} ≥ c_win β^{K/10}`) with 100% bit-for-bit Sturmian agreement, exact `± 1` balance, and exact factor complexity `P(L) ≤ L + 1` |
| 4 | `divergent_benford_leading_prefix_law_and_syndeticity` | 1 | Bounded-gap syndeticity + exact Benford leading-bit density `log₂(1 + 1 / w)` for all `b ≥ 1`, `w ∈ [2^{b-1}, 2^b)`, plus syndetic arbitrarily long `11…1₂` carry chains (`oddCarry ≥ 3`) for all `b ≥ 2` |
| 5 | `divergent_mahler_z_exponential_lock` | 2 | Exact Mahler-tail contraction across `p^L` + exact Mahler-`Z` exponential approximation law `|N_K - (D · 3^K / 2^{S_K + L S(p)}) c_∞| = |C - D · mahlerTail x₀ (K + L |p|)| / 3^{L |p|}` |
| 6 | `multi_defect_two_adic_pinning_and_fp_uniqueness` | 2 | Fixed-point uniqueness `defectDisc p e = 0 ↔ p ++ e = e ++ p`, exact affine jump & general `2`-adic valuation pinning `twoVal (D x_K + C) = L₁ S(p) + ν` + quotient congruence on `p^{L₁} ++ e ++ p^{L₂}`, and explicit `[1, 2]` instantiations for `e = [1]` (`disc = -4`, `q % 8 = 3`) and `e = [1, 1]` (`disc = -20`, `q % 8 = 5`) |
| 7 | `aperSeq_multidefect_mahler_z_and_cantor_rigidity` | 2 | Exact `aperSeq` tail bounds (`20/9 < 5 - aperTail(4m²+8m+3) < 4`), automatic `c_∞ < ∞`, exact `twoVal (x_{K_m} + 5) = 12m + 5`, `q_m % 8 = 5`, coupled recurrence `9^{L_m+1} q_m = 2^{3 L_{m+1}+2} q_{m+1} + 5`, two-scale Mahler-`Z` locks `5/(9·9^{L_m}) < q_m - α_m < 1/9^{L_m}`, and shrinking-Cantor zero-outer-measure interval cover |
| 8 | `wave28b_honest_wall` | 2 | Exact `3n - 1` `5`-cycle Benford contrast (prefixes `4, 6` count `0`, prefix `5` density `1/2 ≠ log₂(6/5)`) + exact finite-horizon survival witnesses `(x₀, c_M)` satisfying all `M` `aperSeq` multi-defect locks, recurrences, and two-sided Mahler-`Z` locks simultaneously for every `M ≥ 1` |

---

## Verification & Hygiene Checklist

- **Lean build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave28/SturmianMahlerCarryAndMultiDefect.lean` — exit code `0`, `110.23s` (`1:50.23`), peak RSS `7.95 GB`, `0` errors, `0` warnings.
- **Axiom audit:** All 8 public theorems printed via `#print axioms` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Exact Python script:** `timeout 30 python3 scripts/wave28_28b.py` — exit code `0`, `0.105s`, peak RSS `12.8 MB`, verifying:
  - MSB-carry exact equivalence (including `(4^k - 1)/3` edge cases), Sturmian `± 1` balance & `P(L) = L + 1` (`L ≤ 20`), telescoping Benford equidistribution, and `3n - 1` `5`-cycle contrast;
  - Exhaustive `defectDisc(p, e) = 0 ↔ p ++ e = e ++ p` check on all **529** expanding block pairs up to length 4 (**39** commuting pairs, **0** non-commuting collisions);
  - Exact multi-defect `v_2`-pinning & mod-8 congruences for `p = [1, 2]` with `e = [1]` (`disc = -4`) and `e = [1, 1]` (`disc = -20`);
  - Exact `aperSeq` `M = 4` finite-horizon witness (`aperTail(0) ≈ 1.96989226211`, all `q_m ≡ 5 (mod 8)`, exact `9^{4m+2} q_m - 2^{12m+17} q_{m+1} = 5`, and two-sided Mahler-`Z` lock `5/(9·9^{L_m}) < q_m - α_m < 1/9^{L_m}`).
- **Frozen statement & existing files untouched:** Only the three new Wave 28B files were created; no existing modules or status files were modified.
