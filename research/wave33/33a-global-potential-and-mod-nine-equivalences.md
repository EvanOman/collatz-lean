# Wave 33A — Global Potential & Mod-9 Test-Function Equivalences and Positive-Entropy `{12, 21}^ℕ` Kill

**Status:** 100% formally verified in Lean 4 (`Collatz/Wave33/GlobalPotentialAndModNineEquivalences.lean`, 3,147 lines), **exit code 0**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only on all 26 public theorems), **zero compiler warnings**, targeted Mathlib imports only (no `import Mathlib`).

- **Lean Build (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean`):** `0:28.98` wall-clock (`28.98s`), Peak RSS `2,791,300 KiB` (`2.66 GiB`).
- **Python Verification (`timeout 30 python3 scripts/wave33_33a.py`):** `0.18s` wall-clock, Peak RSS `12,288 KiB` (`12.0 MiB`), all exact `int`/`Fraction` checks passed.

---

## Executive Summary

Wave 33A formally establishes three global structural reductions and exclusions anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`):

### Pillar 1 — Nonlinear Ternary Transfer Potential `p_{k,m}(y)` & Global `Collatz.Conjecture` Reduction

1. **Finite-Depth, Finite-Exponent Rational Recurrence:**
   - Define `potentialNum k m y : ℚ` (`p_{k,m}(y)`) by `p_{0,m}(y) = 1_{3 ∤ y}` and
     $$p_{k+1,m}(y) = \max\left\{\mathbf{1}_{3 \nmid y},\; \sum_{\substack{1 \le a \le m \\ 2^a y \equiv 1 \pmod 3}} \frac{3}{2^a} \, p_{k,m}\!\left(\frac{2^a y - 1}{3}\right)\right\}, \qquad V_{k,m}(y) = \frac{p_{k,m}(y)}{y}.$$
   - Proved `potentialNum_nonneg`, `potential_nonneg`, `potentialNum_mono_depth` / `potential_mono_depth`, `potentialNum_mono_exponent` / `potential_mono_exponent`, exact ternary periodicity modulo `3^{k+1}` (`potentialNum_periodic`), and the uniform depth bound `p_{k,m}(y) ≤ 2^k` (`potentialNum_le_two_pow`).
2. **Exact Sibling Propagation Inequality (`finite_sibling_potential_bound`, `sibling_potential_propagation`):**
   - For every odd `x` (`2^{a_0} y = 3x + 1`), retaining the child `x` and blocks of 3 larger siblings `z_j = 4^j x + (4^j - 1)/3` (`z_j ≡ x + j (mod 3)`, so at least two of every three consecutive siblings satisfy `3 ∤ z_j`) yields the finite rational bound
     $$V_{k+1, \max(m_x, a_0 + 6B)}(U x) \ge \frac{3x}{3x+1} V_{k, m_x}(x) + \frac{5}{21(3x+1)}\left(1 - 64^{-B}\right),$$
     and in purely rational upper-envelope form (`PotentialAtLeast`):
     $$V(U x) - \frac{5}{21} \ge \frac{3x}{3x+1}\left(V(x) - \frac{5}{21}\right).$$
3. **All-`K`, All-`m` Universal Cycle Forcing (`syrContractionProd_eq_ratio`, `cycle_forces_potential_ge_5_21`):**
   - Along any Syracuse orbit, `∏_{j < K} (3 x_j / (3 x_j + 1)) = (3^K / 2^S) · (x_0 / x_K)` (so `3^K / 2^S < 1` around a cycle).
   - Iterating sibling propagation around any positive cycle of frozen `Collatz.iter` cancels the cycle contraction factor `1 - 3^K / 2^S` completely and forces **`PotentialAtLeast x (5 / 21)`** at EVERY odd point `x` on EVERY positive cycle, independent of cycle length `K`, minimum `x_min`, or logarithmic defect `Λ`.
4. **All-Growth-Rate Divergence Forcing (`divergent_forces_dyadic_potential_peak`):**
   - Every unbounded orbit of frozen `Collatz.iter` visits an odd unit `u_0` (`3 ∤ u_0`) with `c = min(1 / u_0, 5 / 21) > 0`, preserves `PotentialAtLeast (syrIter k u_0) c` forward along the entire orbit, and since `U(x) < 2x` for odd `x ≥ 1`, visits every dyadic shell `[Y, 2Y)` (`Y > u_0`) at its first crossing, forcing a uniform positive peak `≥ c` on every sufficiently large dyadic shell regardless of divergence rate.
5. **Global Reduction (`conjecture_of_potential_criterion`):**
   - Directly on frozen `Collatz/Statement.lean`:
     $$\texttt{PotentialCoreVerified} \;\land\; \texttt{DyadicPotentialDecay} \;\Longrightarrow\; \texttt{Collatz.Conjecture}.$$

---

### Pillar 2 — Exact Mod-9 Signed Test-Function Equivalence `L ↔ Collatz.Conjecture` & Control-Map Discrimination

1. **Descending Finite-Ramp Test Functions (`finite_ramp`, `conjecture_of_test_caps`):**
   - For any `H : ℕ`, `Test H f` ranges over finitely supported `f : ℕ → ℕ` with `f(1) = 0`, `f(x) ≤ H`, and `f(x) ≤ f(Collatz.step x) + 1`.
   - Any start avoiding `1` for `H` steps supports a test function `f` with `f(n) = H`; hence pointwise test-function caps imply `Collatz.Conjecture`.
2. **Unconditional Mod-9 Arithmetic Transfer Estimate (`modNineConstA_bound`, `mod9_test_weight_ineq`):**
   - Put `U = {m > 1 : odd, 3 ∤ m}`, `B = {m ∈ U : m ≡ 2, 8 (mod 9)}`, `M(f) = ∑_{m ∈ U} f(m)/(m+1)^2`, and `B(f) = ∑_{m ∈ B} f(m)/(m+1)^2`.
   - Uniform elementary bound (`modNineConstA_bound`): `∑_{m ∈ U, m ≤ N} (1 + v_2(3m + 1))/(m + 1)^2 ≤ 7` for all `N` (via `1/(m+1)^2 ≤ 9/(4^j q^2)` on `2^j q = 3m + 1`).
   - Exact inverse-transfer coefficient bounds (`K(h) ≤ 209/300` for `h = 7`, `h ≥ 13` with `h ≡ 1 (mod 3)`, and `h ≡ 5 (mod 9)`; `K(h) ≤ 9/4 + 27/125 < 209/300 + 9/5` for `h ≡ 2, 8 (mod 9)`) yield the unconditional inequality for every `Test H f`:
     $$M(f) \le 300 \cdot 7 + 90 \bigl(6 B(f) - M(f)\bigr).$$
3. **Exact Bi-Implication (`mod9_signed_sublinear_iff_conjecture`):**
   - Directly on frozen `Collatz/Statement.lean`:
     $$\Bigl(\forall \varepsilon > 0,\; \exists H_0,\; \forall H \ge H_0,\; \forall f,\; \texttt{Test}\; H\; f \to 6 B(f) - M(f) \le \varepsilon H\Bigr) \;\Longleftrightarrow\; \texttt{Collatz.Conjecture}.$$
4. **Control-Map Discrimination (`mod9_control_map_violations`):**
   - Holding the exact same functional `6 B(f) - M(f)` and mod-9 sets fixed while replacing only the step map, all three standard control maps violate `L` linearly in `H` via their cycle indicator test functions:
     - `3n - 1` (`17`-cycle, 18 states, `17 ∈ B`): `6 B(f) - M(f) ≥ (1/100) H` (exact slope `≈ 0.011996`).
     - `5n + 1` (`17`-cycle, 10 states, `17 ∈ B`, `27 ∉ U`): `6 B(f) - M(f) ≥ (1/100) H` (exact slope `5/18^2 - 1/44^2 ≈ 0.014916`).
     - `3n + 5` (`23`-cycle, 8 states, `29 ∈ B`): `6 B(f) - M(f) ≥ (1/500) H` (exact slope `5/30^2 - 1/24^2 - 1/38^2 ≈ 0.003127`).

---

### Pillar 3 — Exact `9/8` Centered-Window Equivalence & Unconditional Positive-Entropy `{12, 21}^ℕ` Kill

1. **Exact 5-Step Collatz Pairing (`paired_five_steps`):**
   - Whenever `3 ≤ u`, `b ≤ 1`, and `8 v = 9 u + b`, frozen `Collatz.iter` satisfies `Collatz.iter 5 (2 u - 5) = 2 v - 5` (realizing valuation block `[1, 2]` for `b = 0` and `[2, 1]` for `b = 1`).
2. **Exact Centered-Window Equivalence (`nine_eighths_orbit_iff_centered_window`):**
   - Existence of a positive integer orbit `8 u_{n+1} = 9 u_n + b_n` (`b_n ∈ {0, 1}`, `u_n ≥ 3`) is equivalent to existence of `η > 0` satisfying
     $$\left|\eta \left(\frac{9}{8}\right)^n - \operatorname{round}\!\left(\eta \left(\frac{9}{8}\right)^n\right)\right| \le \frac{1}{9} \qquad (\forall n \ge 0).$$
   - The reverse implication eliminates the boundary equality `|e_n| = 1/9` unconditionally via infinite `8^k`-divisibility of a positive integer.
3. **Unconditional Positive-Entropy Balanced-Column Kill (`balanced_18_column_excludes_nine_eighths`):**
   - Whenever a binary word `b : ℕ → {0, 1}` satisfies `∑_{i=0}^{17} b(i L + j) = 9` (`0 ≤ j < L`) at arbitrarily large block widths `L`, the shifted column sum `V_j = ∑_{i=0}^{17} u(i L + j)` obeys `8^L (V_L + 9) = 9^L (V_0 + 9)`, forcing `8^L ∣ V_0 + 9` and contradicting `8^L ≤ V_0 + 9 ≤ 18 (u_0 + 1)(9/8)^{17 L} + 9` via the exact sharp arithmetic threshold `9^{17} = 16,677,181,699,666,569 < 18,014,398,509,481,984 = 8^{18}` (while `8^{19} < 9^{18}` fails at 19 rows).
4. **Branching Count, Information Rate, Hausdorff Inequalities & Bounded-Run Variant (`balanced_18_branching_and_entropy_certificate`, `thueDouble_preserves_balanced_18_and_bounded_runs`):**
   - Exact column-completion count `D = C(17, 8) = C(17, 9) = 24,310`.
   - Pure-integer power certificate `2^{14569} < 24310^{1000}` certifying information rate `(log₂ D) / 17 > 14569 / 17000 = 0.857` bits/symbol (and `> 0.4285` bits/symbol after doubling).
   - All 18 exact Hausdorff-dimension cylinder inequalities `C(s, ⌊s/2⌋)^{17} ≤ 24310^s` (`0 ≤ s ≤ 17`).
   - Constant-length substitution `thueDouble` (`0 ↦ 01, 1 ↦ 10`) preserves balanced 18-row columns at doubled widths `2L`, guarantees every run has length `≤ 2` and every aligned pair sums to `1`, and excludes all `9/8` trajectories unconditionally.

---

## Honest Scope & Open Gaps

- **Collatz remains open.** Pillar 1 reduces `Collatz.Conjecture` to `PotentialCoreVerified ∧ DyadicPotentialDecay` (controlling `sup_{k,m} p_{k,m}(x) / x` on positive integer representatives); Pillar 2 proves an exact equivalence with sublinearity of `6 B(f) - M(f)` over finite descending-ramp test functions. Neither global upper bound is proved here.
- **Unrestricted `9/8` remains open.** Pillar 3 pins down the exact centered torus confinement target `‖η (9/8)^n‖ ≤ 1/9` and unconditionally excludes an uncountable positive-entropy (`> 0.857` bits/symbol, and `> 0.4285` bits/symbol with runs `≤ 2`) family via multiscale balanced 18-row columns; excluding arbitrary binary words (or the full shift avoiding `000` and `111`) remains open.

---

## Public Theorem Inventory & Axiom Audit

All 26 public theorems in `Collatz/Wave33/GlobalPotentialAndModNineEquivalences.lean` were kernel-verified via `#print axioms` to depend ONLY on `[propext, Classical.choice, Quot.sound]` (with `finite_ramp` and `paired_five_steps` using only `[propext, Quot.sound]`):

- **Pillar 1 (14 theorems):**
  1. `potentialNum_nonneg`
  2. `potential_nonneg`
  3. `potentialNum_mono_depth`
  4. `potential_mono_depth`
  5. `potentialNum_mono_exponent`
  6. `potential_mono_exponent`
  7. `potentialNum_periodic`
  8. `potentialNum_le_two_pow`
  9. `finite_sibling_potential_bound`
  10. `sibling_potential_propagation`
  11. `syrContractionProd_eq_ratio`
  12. `cycle_forces_potential_ge_5_21`
  13. `divergent_forces_dyadic_potential_peak`
  14. `conjecture_of_potential_criterion`
- **Pillar 2 (6 theorems):**
  15. `finite_ramp`
  16. `conjecture_of_test_caps`
  17. `modNineConstA_bound`
  18. `mod9_test_weight_ineq`
  19. `mod9_signed_sublinear_iff_conjecture`
  20. `mod9_control_map_violations`
- **Pillar 3 (5 theorems):**
  21. `paired_five_steps`
  22. `nine_eighths_orbit_iff_centered_window`
  23. `balanced_18_column_excludes_nine_eighths`
  24. `balanced_18_branching_and_entropy_certificate`
  25. `thueDouble_preserves_balanced_18_and_bounded_runs`
- **Master Capstone (1 theorem):**
  26. `wave33a_master`
