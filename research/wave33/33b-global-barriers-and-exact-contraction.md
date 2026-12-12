# Wave 33B — Global Barriers, Automatic Rewriting No-Go & Exact Contraction

## Summary

Wave 33B formalizes three non-incremental global structural theorems in Lean 4 in a single self-contained module, `Collatz/Wave33/GlobalBarriersAndExactContraction.lean`, anchored directly to the repository's existing 11-rule mixed-radix Collatz string rewriting system (`Collatz.Wave2.Rewriting`, `Collatz.Wave4.RewritingAndTiles.Matrices.TaggedStep`) and primitive-root infrastructure (`Collatz.Theory.ValuationsAndOrders`), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and targeted Mathlib imports only.

`Collatz.Conjecture` remains open; each pillar establishes a sharp, unconditional global barrier or exact structural reduction.

---

## Pillar 1 — Universal Synchronously Automatic Rewriting No-Go (`∀ b ≥ 2`, All 11 Rules)

### Main Theorems
- `syncPairDFA_exists_universal_word`: Every deterministic finite automaton `A : SyncPairDFA b` reading padded base-`b` digit pairs possesses a single finite digit word `U : List (Fin b)` such that any right-tape-only path containing `U` as a factor forces `AllFactors` between its endpoints.
- `syncPairDFA_rich_left` & `syncPairDFA_rich_right`: Whenever `A` accepts `(x, y)` and `U` occurs inside the unmatched leading digits (left-padded units-aligned, equivalent to right-padded LSB-first) or unmatched trailing digits (right-padded MSD-aligned) of `repMSB b hb y`, the successor language `{z | R x z}` is base-`b` rich (`Rich b hb`).
- `marked_witness_466019_6377291`: Certified kernel verification that `466019` reaches `6377291` in 20 compressed Collatz steps and 291 literal SRS rewrite steps, firing all 11 rule tags `0..10`.
- `simultaneous_expanding_marked_segment`: For every base `b ≥ 2`, every rich language `D`, and every finite word `U`, simultaneous arithmetic-progression refinement over all bounded suffix completions yields an actual integer trajectory `x → y` with `D x`, firing all 11 SRS rules (`∀ tag : Fin 11, MarkedCanonicalSegment tag x y`), while exposing `U` internally inside both the unmatched leading prefix and the unmatched trailing suffix of `repMSB b hb y`.
- **`no_synchronous_automatic_wf_collatz_srs`**:
  For every integer base `b ≥ 2` and every rule tag `tag : Fin 11`, there is **no** synchronously automatic well-founded relation `R` (under either left-padded or right-padded encoding) satisfying `∀ x y, MarkedCanonicalSegment tag x y → R x y`.

### Key Proof Techniques
- **Elementary leading-rule firing without circle compactness**: Any `n ≥ 128` with `n ≡ 99 (mod 128)` fires all six internal swap rules (tags `2..7`) plus `odd` (tag `1`) in one step and `even` (tag `0`) on step 3; appending 14 consecutive odd steps advances the normalized binary mantissa in hops of `9/8` with `(9/8)^6 > 2`, deterministically hitting all three leading-rule intervals `(1, 4/3)`, `(4/3, 5/3)`, and `(5/3, 2)` (tags `8, 9, 10`).
- **Simultaneous modular + Archimedean steering**: Factoring `b^{|U|+1} = 2^e 3^f m` with `gcd(m, 6) = 1`, we control `mod m` via the commutator translation word `OE ∘ (EO)^{-1}(x) = x + 4⁻¹`, `mod 3^f` via `O^u E^v` (`u ≥ f`) and primitive-root generation of `2 mod 3^f`, `mod 2^e` via the finite Bernstein parity bijection, and leading base-`b` digits via shifted Kronecker density of `((3/2)^{d_O})^k / b^{E_0}`.

---

## Pillar 2 — Exact Sign-Sensitive Variation Contraction, Hilbert Defect Valuation Parity & Reciprocal Cycle Identities

### Main Theorems
- **`weighted_variation_koopman_exact`** & `weighted_variation_koopman_exact_range`:
  For every finitely supported coefficient sequence `a : ℕ → ℝ` and either sign `σ : Bool` (`c_true = 2` for `3n + 1`, `c_false = 1` for `3n - 1`),
  $$\mathcal{W}(U_\sigma a) = \frac{1}{4}\mathcal{W}(a) + \mathcal{M}_\sigma(a),$$
  isolating the entire sign dependence (`a_{3m+2}` vs `a_{3m+1}`) inside the nonnegative mismatch energy `mismatchTerm σ a`.
- **`weighted_variation_contraction_uniform_bound`**:
  If `P_{j+1} = U_+ P_j` satisfies `mismatchTerm true (P j) ≤ (3/4 - η) * weightedVar (P j) + C` for some `η > 0`, then `weightedVar (P j)` is uniformly bounded by `max (weightedVar (P 0)) (max C (C / η))` for all `j`.
- **`hilbert_defect_valuation_parity`**:
  For all `D > 0`, `C > 0`, and every prime `p ∣ D`,
  $$v_p(D^2 + \operatorname{rad}(D) C^2) = \min(2 v_p(D),\, 1 + 2 v_p(C)).$$
- **`dvd_iff_forall_even_hilbert_defect`** & **`dvd_iff_forall_coprime_jacobi_hilbert_defect`**:
  For `D > 0`, `D ∣ C` holds iff `v_p(D^2 + rad(D) C^2)` is even for every prime `p ∣ D`; for odd `D > 0`, equivalently iff `∏_{p ∣ D} (u / p)^{v_p(D^2 + rad(D) C^2)} = 1` for every `u` coprime to `D`.
- **`cycle_reciprocal_power_identity`** & **`cycle_increasing_domination`**:
  For every positive cycle `2^{a_i} x_{i+1} = p x_i + d` and every `r : ℕ`,
  $$\sum_i \frac{2^{r a_i} - p^r}{x_i^r} = \sum_i \frac{(p x_i + d)^r - (p x_i)^r}{x_i^r x_{i+1}^r},$$
  and when `d > 0`, `∑ f(p / x_i) < ∑ f(2^{a_i} / x_i)` for every strictly increasing `f : ℝ → ℝ`.
- **`cycle187_countermodel`** (`cycle187_step`, `cycle187_sum_exps`):
  Explicit `3n + 5` `187`-cycle with `K = 17`, `S = 27`, `D = 2^{27} - 3^{17} = 5077565`, `C = 189900931`, `5 * C = 187 * D`, `gcd(C, D) = D / 5 = 1015513`, `¬ (D ∣ C)`, and global Jacobi symbol `(C / D) = 0`.

---

## Pillar 3 — Critical Second-Moment Lower Bound & Transported `3`-Adic Singularities of `p_k`

### Main Theorems
- **`ternary_transfer_sign_reflection`**:
  Exact sign conjugacy `p_k^+(y) = p_k^-(-y)` on `ZMod (3^{k+1})` for all depths `k : ℕ`, proved purely via exact finite-level folded geometric weights `transferWeight k a = 3 * 2^{P - a} / (2^P - 1)` (`P = 2 * 3^{k+1}`).
- **`ternary_transfer_second_moment_lower`**:
  For every `k : ℕ`,
  $$\frac{1}{3^{k+1}} \sum_{y \in \mathbb{Z}/3^{k+1}\mathbb{Z}} p_k^+(y)^2 \ge \frac{2}{3} + \frac{k}{8},$$
  proved via exact fiber bijection for each inverse branch (`∑ w_a^2 = 3(2^P + 1)/(2^P - 1) ≥ 3`) plus the `(a = 1, b = 3)` cross-term gain `≥ (9/8) * 3^k` on `y ≡ 2 (mod 9)`.
- **`transported_minus_one_singularity_lower`** & **`transported_singularities_pairwise_distinct`**:
  For every `j < k`, the transported `-1` singularity `q_j = -1 + (1/2)(3/2)^j ∈ ZMod (3^{k+1})` satisfies
  $$p_k^+(q_j) \ge \frac{1}{2}\left(\frac{3}{2}\right)^k,$$
  and `q_0, q_1, ..., q_k` are pairwise distinct modulo `3^{k+1}`, demonstrating infinitely many transported `3`-adic singularities obstructing finite negative-cycle supersolutions.

---

## Verification

- **Lean 4 kernel verification**: `Collatz/Wave33/GlobalBarriersAndExactContraction.lean` compiles cleanly with 0 errors, 0 warnings, 0 `sorry`/`admit`/`native_decide`, and EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` on all 24 public theorems.
- **Independent Python exact-arithmetic check**: `scripts/wave33_33b.py` verifies the `466019 → 6377291` 291-step SRS trace, `99 (mod 128)` + 14-odd-step 11-rule firing, Koopman weighted variation identity, Hilbert defect valuation parity, the `3n + 5` `187`-cycle (`D = 5077565`, `C = 189900931`, `gcd(C, D) = D / 5`), and finite-level `p_k` reflection symmetry, second-moment lower bound, and transported singularities.
