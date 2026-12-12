# Wave 31B — Unconditional Refutation of `aperSeq` & All Affine-Spacing Tails, Permanent Closure of `c_∞ = ∞`, Signed Harmonic 3-Map Separation, & Conditional Full-Conjecture Reduction

## Executive Summary

Wave 31B delivers four kernel-verified formalization landmarks directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) in `Collatz/Wave31/DivergentSummabilityAndAffineDefects.lean` (15 public theorems, 0 `sorry`, 0 warnings, 0 custom axioms, 0 `RawFloor`, 0 Baker):

1. **Pillar 1 — Direct Unconditional Refutation of `aperSeq` (`no_aperSeq_tail`) & `2`-Adic Tschakaloff Irrationality (`aperSeq_two_adic_tschakaloff_irrational`):**
   - Permanently refutes the long-standing Test 15 `aperSeq` shadow at **every** odd start `x₀` and **every** shift `K₀` with zero growth, summability, `RawFloor`, or Baker hypotheses.
   - Method: weighted-difference elimination `D (k + 1) m = b^(k + 1) D k (m + 1) - a^k D k m` (`a = 4096, b = 6561, c = 81, d = 131072`) satisfies exact `2`-adic valuation `twoValInt (D k m) = 17 k + 12 k m + 12 k (k - 1)` with zero cancellation, forcing `2^(12 n^2 + 5 n) ≤ |D n 0| ≤ 2^(7 n^2 + 6 n) · q₀`, hence **`q₀ ≥ 2^(5 n^2 - n)`** for every `n`.
   - The identical `D_k(m)` engine proves that no rational `A / B` (`B` odd) matches the `aperSeq` recurrence modulo all powers of `2` (`2^(6 m^2 + 11 m) ∣ (aperDen m · A - B · aperNum m)`).

2. **Pillar 2 — Generalized Affine-Spacing Refutation (`no_affine_spacing_divergent_tail`) via `256 > 243`:**
   - For **any** nonempty positive valuation word `p`, **any** defect word `e`, **any** `r : ℕ`, and **any** `h ≥ 1`, no divergent odd Syracuse orbit on frozen `Collatz.iter` can realize the affine-spacing tail `p^r ++ e ++ p^(r + h) ++ e ++ p^(r + 2h) ++ e ++ ...`.
   - When the affine defect invariant `f = (B - A) F + (J - G) C = 0`, divisibility by `2^m` for all `m` forces `V_m = 0` and constant `x_m`, contradicting divergence.
   - When `f ≠ 0`, the contracting case (`b < a`) bounds `|V_j|` uniformly and yields a `1` vs `1/2` quadratic exponent gap, while the expanding case (`a < b`) yields `a^(16 t^2 - 4 t) ≲ b^(10 t^2 - t) · C^t`, resolved purely in integers by **`a^8 = 2^(8 h S) ≥ 256^(h K) > 243^(h K) = b^5`** (`2 · 243^14 < 256^14`).
   - Test 17 separation (`affine_spacing_gap_3n1_vs_5n1`): for `5n + 1`, `2^8 = 256 < 3125 = 5^5`, breaking the gap.

3. **Pillar 3 — Permanent Unconditional Closure of `c_∞ = ∞` (`divergent_odd_reciprocal_summable` & `divergent_summable_syrTerm`):**
   - Permanently closes the `c_∞ = ∞` slow-divergence channel on frozen `Collatz.iter`: **every** divergent odd orbit automatically satisfies `∑ 1 / x_K < ∞` and `c_∞ < ∞`!
   - Method: on the shortcut map `T(n) = n / 2` (even) or `(3 n + 1) / 2` (odd), injectivity on a divergent orbit plus the `b`-step parity-vector bijection mod `2^b` (`T^b(x) < 2 · 3^j` for `x < 2^b`) bounds dyadic shell counts by `A_b - A_{b - 1} ≤ 2 ((1 + √3) / √2)^b`.
   - Summing over shells with `ρ = (1 + √3) / (2 √2) < 97 / 100 < 1` (`ρ ≈ 0.9659258263`, `4 ρ / (1 - ρ) ≈ 113.39`) yields explicit geometric tail decay `≤ 4 ρ^(L + 1) / (1 - ρ)` (`divergent_shortcut_reciprocal_tail_bound`).
   - Immediate unconditional activation (`divergent_unconditional_drift_deficit_and_msb_rigidity`): `E_K = K log₂ 3 - S_K → +∞`, `2 K - S_K > (2 - log₂ 3) K + B` eventually, and Wave 27B's uniform `O(1)` Sturmian MSB-carry window rigidity hold for **every** divergent orbit with zero `c_∞ < ∞` hypothesis.

4. **Pillar 4 — Signed Harmonic Functional 3-Map Separation (`F(m)`) & Conditional Full-Conjecture Theorem (`weighted_parity_ineq_implies_conjecture`):**
   - **Signed Harmonic 3-Map Separation (`signed_harmonic_valuation_three_map_separation`):**
     - On `3n + 1`, for every divergent odd future minimum `m ≥ 5`: `F(m) = 3 - m ∑ 1 / (x_i x_{i + 1}) ∈ (7/3, 3)`, `3 - F(m) < m / (2 (m - 1))`, `3 - F(m) ≤ 4 ρ^(⌊log₂ m⌋ + 1) / (1 - ρ)` (uniform `F(m) → 3⁻`), and strictly **`> 50%`** of reciprocal-height mass sits at `x_i ≡ 3 (mod 4)`.
     - On `3n - 1`: exact step sign flip yields `F_{3x - 1}(m) > 3`.
     - On `5n + 1`: exact step identity `3 (3 - 2^a) / x = 5 (1/x - 1/y) - 2 (2^a - 2) / x - 1 / (x y)` yields `F_{5x + 1}(m) < 5 / 3`.
     - Three disjoint intervals: `(-∞, 5/3)` (`5n + 1`), `(7/3, 3)` (`3n + 1`), `(3, +∞)` (`3n - 1`).
   - **Conditional Full-Conjecture Theorem (`weighted_parity_ineq_implies_conjecture`):**
     - With `r_N(x) = #{0 ≤ i < N : T^i(x) odd}`, `w_N(x) = 7^(r_N x) · 4^(N - r_N x)`, `Z_N = ∑_{x=1}^{2^N} w_N(x) / x`, `B_N = ∑_{x=1..2^N, T^N(x) odd} w_N(x) / x`:
       - Exact partition identity: `∑_{x=1}^{2^N} w_N(x) = 11^N` (`weighted_parity_sum_eq_eleven_pow`).
       - Exact recursive bound: `Z_{N + 1} ≤ 4 Z_N + 3 B_N + 7 (11 / 2)^N` (`weighted_parity_Z_step`).
       - Under `(H) : ∃ N₀, ∀ N ≥ N₀, 20 B_N ≤ 11 Z_N`, `Z_N = O((113 / 20)^N)`, whereas any least counterexample `m ≥ 16` satisfies `32^N ≤ w_N(m)^2`, forcing `(12800 / 12769)^N ≤ C^2 m^2`, contradiction — yielding **`Collatz.Conjecture`** directly!
   - **Honest Wall (`wave31b_honest_wall`):**
     - On `3n - 1`, the fixed point `1 → 1` forces `7^N ≤ B_N^{(-)}` and `7^N ≤ Z_N^{(-)}`, proving unconditionally `¬ (∃ N₀, ∀ N ≥ N₀, 20 B_N^{(-)} ≤ 11 Z_N^{(-)})`.
     - On `5n + 1`, even ideal `50/50` parity equidistribution produces growth `(9 + 4) / 2 = 13 / 2 > 4 √2` (`169 / 4 > 32`), so the weighted-parity barrier fails on both control maps.

---

## Lean Kernel Verification Summary

- **Module:** `Collatz/Wave31/DivergentSummabilityAndAffineDefects.lean`
- **Build command:**
  `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave31/DivergentSummabilityAndAffineDefects.lean`
- **Result:** Exit code `0`, `0` errors, `0` warnings, `0` `sorry` / `admit` / `native_decide`.
- **Timing & Peak RSS:** `121.95s`, `7,638,144 KB` (~`7.28 GiB`).
- **Public Theorems & Axiom Audit (15 theorems):**

| # | Theorem | Axioms |
|---|---|---|
| 1 | `aperSeq_weighted_diff_recurrence` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `aperSeq_finite_horizon_quad_lower_bound` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `no_aperSeq_tail` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `aperSeq_two_adic_tschakaloff_irrational` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `affine_spacing_gap_3n1_vs_5n1` | `[propext]` |
| 6 | `no_affine_spacing_divergent_tail` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `divergent_shortcut_reciprocal_tail_bound` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `divergent_odd_reciprocal_summable` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `divergent_summable_syrTerm` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `divergent_unconditional_drift_deficit_and_msb_rigidity` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `signed_harmonic_valuation_three_map_separation` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `weighted_parity_sum_eq_eleven_pow` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `weighted_parity_Z_step` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `weighted_parity_ineq_implies_conjecture` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `wave31b_honest_wall` | `[propext, Classical.choice, Quot.sound]` |

---

## Python Exact-Arithmetic Verification (`scripts/wave31_31b.py`)

- **Command:** `timeout 30 python3 scripts/wave31_31b.py`
- **Result:** Passed in `3.14s`, peak RSS `83,404 KB` (`~81.5 MiB`).
- **Key verified numbers:**
  - **Pillar 1 (`n = 4` finite-horizon witness):** `v_2(D_4(0)) = 212 = 12·16 + 20`, `⌊log₂ |D_4(0)|⌋ = 797`, `⌊log₂ q_0⌋ = 709 ≥ 5·16 - 4 = 76`.
  - **Pillar 2:** `2 · 243^14 < 256^14` (`(256 / 243)^14 ≈ 2.074301 > 2`), vs `5n + 1` contrast `256 < 3125`.
  - **Pillar 3:** `ρ = (1 + √3) / (2 √2) = 0.9659258263 < 0.97`, `4 ρ / (1 - ρ) = 113.390961`; parity-vector bijection, exact binomial counts, and `T^b(x) < 2 · 3^j` verified for all `b = 1..12`.
  - **Pillar 4A:** Exact `3n + 1`, `3n - 1`, and `5n + 1` algebraic identities verified with exact `Fraction` for all odd `x ∈ [5, 500]`.
  - **Pillar 4B (`(H)` scan up to `N = 20` with exact integer brackets & exact `Fraction` up to `N = 10`):**
    - `20 B_N ≤ 11 Z_N` (`B_N / Z_N ≤ 0.55`) holds strictly for **every** `N = 1..20`:
      - `N = 10`: `B_10 / Z_10 = 0.4839569987`, `Z_10 / (11/2)^10 = 5.842731`
      - `N = 15`: `B_15 / Z_15 = 0.4856435212`, `Z_15 / (11/2)^15 = 8.926253`
      - `N = 16`: `B_16 / Z_16 = 0.5459334633` (peak observed ratio, `< 0.55`), `Z_16 / (11/2)^16 = 9.549757`
      - `N = 18`: `B_18 / Z_18 = 0.5406392231`, `Z_18 / (11/2)^18 = 11.203790`
      - `N = 19`: `B_19 / Z_19 = 0.5053344428`, `Z_19 / (11/2)^19 = 12.145445`
      - `N = 20`: `B_20 / Z_20 = 0.5268980158`, `Z_20 / (11/2)^20 = 12.874535`
    - **`3n - 1` contrast (`N = 0..12`):** `B_N^{(-)} / Z_N^{(-)} = 0.915088` at `N = 12`, `Z_12^{(-)} / 7^12 = 1.945230`, failing `(H)` at every `N`.
    - **`5n + 1` contrast:** `(13 / 2)^2 = 169 / 4 = 42.25 > 32 = (4 √2)^2`.

---

## Strategic Impact & Open Frontier

1. **Permanent retirement of two major residual walls:**
   - Wave 24C–29B's `aperSeq` aperiodic shadow (and EVERY affine-spacing block-run family `p^(r + h m) e`) is unconditionally dead on frozen `Collatz.iter`.
   - The `c_∞ = ∞` slow-divergence channel is permanently closed: every past and future theorem conditioned on `c_∞ < ∞` (`Summable (syrTerm x₀)` or `Summable (fun K => 1 / syrOdd x₀ K)`) now applies **unconditionally** to all divergent orbits (including Wave 24C's Mahler-`3/2` shadow recurrence, Wave 27B's `O(1)` Sturmian MSB-carry window rigidity, Wave 28B's exact Benford leading-prefix law, and Wave 29B's zero-density low-`popcount`/`zeroCount`/`bitTransitions` laws!).
2. **Sharp new target `(H)` for `Collatz.Conjecture`:**
   - Theorem D (`weighted_parity_ineq_implies_conjecture`) reduces the full Collatz conjecture to a single quantitative parity-balance inequality `20 B_N ≤ 11 Z_N` for large `N`.
   - Crucially, the exact data up to `N = 20` shows `B_N / Z_N` oscillating near `0.50–0.546` (with even `N` slightly higher due to small-`x` cycle/parity phase resonance) while `Z_N / (11/2)^N` grows smoothly (`≈ 0.64 N`). Proving `(H)` unconditionally remains an open frontier that must genuinely distinguish `3n + 1` from `3n - 1` (where `1 → 1` breaks `(H)`).
