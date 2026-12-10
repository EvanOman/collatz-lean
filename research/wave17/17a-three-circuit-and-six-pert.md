# Wave 17A: Joint T17 Potential (`87`/`136` All-Height Floors), Exact 3-Circuit Game, Complete `r = 6` (`47/64`) & All-`r` `q = 3, 4` Adjacent Exclusions, and All-`m` 1-Swap Almost-Christoffel Families

**Deliverables:**
- `Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean` (2,901 lines, **43 public theorems**, zero `sorry`, zero custom axioms, zero warnings)
- `scripts/wave17_17a.py` (495 lines, 34/34 exact rational/integer checks, `0.03s` wall, `13.3 MiB` peak RSS)

**Lean verification (single-file, memory-capped):**
- Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean`
- Wall time: **66.09s** (`1:06.09`, target `≤ 90s`)
- Peak RSS: **7.19 GiB** (`7,542,808 KiB`, target `≤ 8 GiB`)
- Axiom audit: every one of the 43 public theorems has an explicit EOF `#print axioms` check confirming dependence strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

---

## 1. Pillar 1a: Breaking Past `86`/`135` to `87`/`136` (All Heights to `∞`)

Building on `Collatz.Theory.PrimeCancellationPadeAndPairWall` (T16: `86` circuits at `2^71`, `135` at `2^100`) and `Collatz.Wave16.AlternatingFourPertAndFloorTable`, we combine four independent improvements into a unified T17 potential and budget:

1. **7-digit `δ = log₂ 3` enclosure (`delta_enclosure_seven`):** Using Mathlib's `log_two_*_d9` and `log_three_*_d9`, we prove `1.5849624 < δ < 1.5849626` (`D₁₇ = 15849626 / 10⁷`, `E₁₇ = 5849624 / 10⁷`), tightening the rational pair growth base to
   $$\lambda_{17} = 1.54136 \quad (\lambda_{17}^2 = 2.3757906496 < 1.5414^2 = 2.37591396).$$
2. **Tighter additive shift `S₀ = 67` (`potR17_step`, `potR17_le_lam_add`):** Exploiting the strict uncovered margin `u = D₁₇ h - E₁₇ c > D₁₇ A` (`A = 416.6`, `L = 6.8`), the potential `potR17 h c = max(λ₁₇ (h - c) + S₀, h - (E₁₇/L) c + (S₀ + ε₁₇ A / L))` satisfies `potR17_step` with `S₀ = 67` (down from T16's `75`), and gains a factor `D / λ₁₇ ≈ 1.0283` on every rise via `potR17_ge_lam_rise` (`λ₁₇ · r ≤ potR17 (r + c) c`).
3. **5-step zero-shift warmup split (`t17_budget`):** Bounding the first 5 circuit rises by the shift-free growth bound `h₀, ..., h₅ ≤ D₁₇^5 h₀` and applying `overlap_chain17` only from `x₅` onward reduces the additive constant by `6×` (from T16's `85.02` down to `14.18`):
   $$K \le 16\,h(x) + \bigl(2.124\,h(x) + 14.18\bigr)\cdot 1.54136^m.$$
4. **New kernel-certified window `one_sided_window_101` (`idx = 53, j = 2`):** Certifies `Qlim = 11322003431549588082278945047` and `R = 12686397495170207228883199689` to close `[2^101, 2^107)` at `m = 136`, bridging `one_sided_window_100` (`[2^100, 2^101)`) directly to `closes17 82 136 107` (`[2^107, 2^1000)`) and the Padé `K^9` tail (`[2^1000, ∞)`).

### Headline Pillar 1a Theorems

| Theorem | Result | Upgrade over T16 |
|---|---|---|
| `t17_exact_82K_ceilings` | `closes17 82 81 71` & `¬ closes17 82 82 71`; `closes17 82 126 100` & `¬ closes17 82 127 100` | `80 → 81` at `2^71`, `125 → 126` at `2^100` |
| `one_sided_window_101` | Kernel-certified one-sided window for `x ∈ [2^101, 2^107)` | New bridge window (`idx = 53, j = 2`) |
| `t17_one_sided_floor_71` | No nontrivial cycle of `m ≤ 87` circuits with `min x ≥ 2^71` (ALL `x` to `∞`) | **`86 → 87` circuits** (unconditional to `∞`) |
| `t17_one_sided_floor_100` | No nontrivial cycle of `m ≤ 136` circuits with `min x ≥ 2^100` (ALL `x` to `∞`) | **`135 → 136` circuits** (unconditional to `∞`) |

---

## 2. Pillar 1b: Exact Resolution of the T16 §5.3 3-Circuit Overlapping Game & 2-Step Composed Shift

We settle both open structural questions from T16 §5.3 rigorously:

1. **Exact sharpness of the pairwise rate (`three_circuit_overlap_game_tight`):** Any 3-circuit consecutive trajectory satisfying the three edge-cost equations `h_{i+1} = D₁₇ h_i - E₁₇ c_i` (`i = 0, 1, 2`) and all three pairwise moving-shift windows `h_i - c_i ≤ A ∨ h_i - c_i ≤ h_{i+1} / L` admits an exact period-2 alternating solution `(c₀, c₁, c₂) = (0, (D₁₇ - 1/L) h₁, 0)` with `h₂ = D₁₇ (D₁₇ - E₁₇ / L) h₀` and `h₃ = D₁₇ (D₁₇ - E₁₇ / L) h₁`. Hence **no 3-circuit potential built purely on pairwise constraints can beat the asymptotic rate `√(D (D - ε/L)) ≈ 1.5413587`**.
2. **Exact 2-step composed S-unit identity and vacuity (`two_circuit_composed_sunit_identity`, `two_step_composed_shift_vacuous`):** Composing two consecutive circuits `(k₁, l₁), (k₂, l₂)` yields the exact integer identity
   $$3^{k_1 + k_2} d_1 + \bigl(3^{k_2}(2^{l_1} - 1) + 2^{l_1 + k_2}(2^{l_2} - 1)\bigr) = 2^{l_1 + k_2 + l_2 + k_3} d_3.$$
   Because `1 + D₁₇ < 2 · D₁₇ < (34/5) · D₁₇`, the naive composed-step ratio `(1 + δ)/δ ≈ 1.6309` lies strictly below `2 < 6.8 = L`, so any two-step moving shift `μ ≥ 2` on the composed 2-step identity is asymptotically vacuous on alternating `c₀ = 0` trajectories. Breaking past `√(D (D - ε/L))` therefore requires genuinely new Diophantine input (e.g., sharper linear forms in 2 logarithms or multi-term S-unit separation on the 3-term composite above).

---

## 3. Pillar 2: Complete `r = 6` Closure (`47 / 64` Sign Classes) & All-`r` `q = 3, 4` Adjacent Exclusions

### 3.1 Breaking the `++++++` Resonance via `lg(3/2) < 10/17`

Under the coarse bound `lg(3/2) < 3/5`, the all-positive 6-perturbation word `++++++` hits an exact `(5/3)·(3/5) = 1` contraction resonance. We break this resonance unconditionally via:
- `lg_three_halves_lt_ten_seventeenths`: `lg(3/2) < 10/17` (from `3^17 = 129140163 < 134217728 = 2^27`),
- asymmetric subset splits (`|A| = 3` for `nᵢ`, `|A| = 4` for `kᵢ`), and
- positive weights `u_n = 29`, `u_k = 49`, giving contraction ratio `ρ = 490 / 493 < 1` and `24A + B = 51272 < 79335` (`six_perturbation_all_pos_no_cycle`).

### 3.2 All-`r` `q = 3` and `q = 4` Adjacent Positive-Defect Exclusions

By collapsing the `(r - q)` adjacent non-positive segments into a single linear boundary term (`nonpos_block_linear_sum`) and weighting the remaining `(q - 1)` interior gaps `nᵢ` and `q` rises `kᵢ` via explicit LP certificates:
- **`q = 3` adjacent (`three_adj_pos_defect_K_bound`, `three_adj_pos_defect_no_cycle_le_260`):** 4-variable core `(n₁, n₂, k₀, k₁)` with weights `[4, 7, 7, 7]` achieves `ρ = 55/84 < 1`, giving `K ≤ (2429/145 + (7788/725) · |M|) L + (7142/87 + (2831/58) · |M|)` and ruling out ALL nontrivial cycles on `+++---...---` for **`r ≤ 260`** (every `|M| ≤ 257`).
- **`q = 4` adjacent (`four_adj_pos_defect_K_bound`, `four_adj_pos_defect_no_cycle_le_62`):** 6-variable core `(n₁, n₂, n₃, k₀, k₁, k₂)` with weights `[18, 21, 35, 35, 27, 42]` achieves `ρ = 156/175 < 1`, giving `K ≤ (12013/162 + 44 · |M|) L + (71668/165 + (138689/550) · |M|)` and ruling out ALL nontrivial cycles on `++++---...---` for **`r ≤ 62`** (every `|M| ≤ 58`).

### 3.3 Complete `r = 6` Classification (`47 / 64` Closed, `17 / 64` Exact Open Barrier)

Combining `six_perturbation_all_pos_no_cycle` (`++++++`), `six_perturbation_three_pos_adj_no_cycle` (`+++---` and all `q ≤ 2` with 3 adjacent `-`), `six_perturbation_four_pos_adj_no_cycle` (`++++--`), `six_perturbation_two_one_neg1_no_cycle` (`++-+--`, `ρ = 49/50`), `six_perturbation_two_one_neg2_no_cycle` (`++--+-`, `ρ = 49/50`), and `two_pos_defect_no_cycle_le_512` (`+--+--`), theorem `six_perturbation_47_of_64_no_cycle` unconditionally closes **every one of the `47 / 64` sign classes** outside the 4 exact open spectral-barrier orbits:
- `+-+-+-` (orbit size 2),
- `+++-+-` (orbit size 6),
- `++-++-` (orbit size 3),
- `+++++-` (orbit size 6),
totalling `2 + 6 + 3 + 6 = 17` open tuples (`47 + 17 = 64`). On each of these 4 orbits, the 1-step subset-drop LP has spectral radius `≥ 1` because every 2-element drop leaves at least one positive-defect pair separated by an unconstrained gap.

---

## 4. Pillar 3: Universal Smooth-Pair 1-Swap S-Unit Reductions, Three Infinite All-`m` Exclusions, and Exact `3n + d` Structure

Generalizing Wave 16B's `one_swap_christoffel_sunit_congruence` (`Collatz.Wave16.ChristoffelCocycleAndFourPert`), we establish:

1. **Universal smooth-pair 1-swap reductions (`one_swap_smooth_pair_u_reduction`, `one_swap_smooth_pair_v_reduction`, `one_swap_unit_det_sunit_reduction`):**
   For ANY smooth seed pair `(s₁, s₂)` (`oddCoprime3 |cocycleDet [s₁] [s₂]| = 1`), ANY concatenation `w₀ = u ++ v = a ++ [c₁, c₂] ++ b` with `{c₁, c₂} = {s₁, s₂}` and smooth determinant `cocycleDet u (u ++ v) = 2^{Xu} 3^{Yu} cocycleDet [s₁] [s₂]` (or dual `cocycleDet (u ++ v) v = 2^{Xv} 3^{Yv} cocycleDet [s₁] [s₂]`), and **ANY divisor `d ∣ cutDen w₁`**, the divisibility `(d : ℤ) ∣ defectZ w₁` on the 1-swap word `w₁ = a ++ [c₂, c₁] ++ b` is **if and only if** `d` divides the `{2, 3}`-cancelled reduced expression:
   $$E_{\mathrm{red}}^{(u)} = 2^{S(a) - p_2}\,3^{K(b) - p_3}\,\mathrm{cutDenZ}(u) + \mathrm{sgn}\cdot 2^{X_u - p_2}\,3^{Y_u - p_3}$$
   where `p₂ = min(S(a), X_u)` and `p₃ = min(K(b), Y_u)` (and analogously for the dual `v`-form). When `|cutDenZ u| = 1`, this reduces directly to a pure 2-term `{2, 3}` S-unit divisibility (`one_swap_unit_det_sunit_reduction`).

2. **Three infinite all-`m` (`m ≥ 0`, all `K → ∞`, ZERO floor, ZERO Baker) 1-swap exclusions:**
   Because `p ∈ {5, 47}` is prime (`p ≠ 2, 3`) and divides the first term of `E_red` while the second term is a signed `{2, 3}`-unit, `E_red ≠ 0` unconditionally (`prime_add_pow23_ne_zero`). An elementary ratio bound then proves `0 < |E_red| < cutDen w₁` for every swap position, every cyclic rotation, and every periodic power `r ≥ 1`:
   - **Family A (`one_swap_left_family_no_cycle`):** `w₀(m) = [(1,1),(2,1)]^{m+1} ++ [(2,1)]` (`cutDenZ u = 5`; `m = 1` is Wave 16B's `3n + 233` witness; `m = 0` reduces to `13 ∤ -27`).
   - **Family B (`one_swap_right_family_no_cycle`):** `w₀(m) = [(1,1)] ++ [(1,1),(2,1)]^{m+1}` (dual `v`-form, `cutDenZ v = 5`).
   - **Family C (`one_swap_det47_family_no_cycle`):** `w₀(m) = [(1,1),(1,1),(2,1)]^{m+1} ++ [(1,1),(2,1)]` (`cutDenZ u = 47`).

3. **Exact `3n + d` 1-swap cycle structure & Bezout-certified divisor witnesses (`one_swap_3n_plus_d_structure`):**
   Although no `3n + 1` cycle exists anywhere in Family A (`one_swap_left_family_no_cycle`), genuine nontrivial divisors `d ∣ gcd(|E_red|, D)` DO arise and produce `3n + (D/d)` cycles:
   - `m = 1`: `D = 2^13 - 3^8 = 1631 = 7 · 233`, `gcd(|5 · 3^3 - 2^10|, D) = 7` (carrying Wave 16B's `3n + 233` Strip-Flat cycle);
   - `m = 7`: `D = 2^43 - 3^26 = 6254227193879`, with `gcd(|5 · 3^21 - 2^40|, D) = 7` (`pos = 0`) and `gcd(5 · 3^17 + 2^33, D) = 17` (`pos = 3`), all certified instantaneously via explicit integer Bezout identities.

---

## 5. Complete Public Theorem Inventory (43 Theorems)

- **Pillar 1a (21 theorems):** `delta_enclosure_seven`, `edge_cost_rational17`, `potR17_step`, `potR17_ge_lam_rise`, `potR17_le_lam_add`, `pot17_step`, `rise_le_pot17_div_lam`, `pot17_nonneg`, `overlap_chain17`, `t17_budget`, `closes17_sound`, `budget17Le_sound`, `shell_budget17_mono`, `closes17_succ`, `closes17_mono`, `budget17Le_anti`, `t17_window_excludes_shell`, `t17_exact_82K_ceilings`, `one_sided_window_101`, `t17_one_sided_floor_71`, `t17_one_sided_floor_100`.
- **Pillar 1b (4 theorems):** `t17_pair_factor_strictly_tighter`, `three_circuit_overlap_game_tight`, `two_circuit_composed_sunit_identity`, `two_step_composed_shift_vacuous`.
- **Pillar 2 (11 theorems):** `lg_three_halves_lt_ten_seventeenths`, `three_adj_pos_defect_K_bound`, `three_adj_pos_defect_no_cycle_le_260`, `four_adj_pos_defect_K_bound`, `four_adj_pos_defect_no_cycle_le_62`, `six_perturbation_all_pos_no_cycle`, `six_perturbation_three_pos_adj_no_cycle`, `six_perturbation_four_pos_adj_no_cycle`, `six_perturbation_two_one_neg1_no_cycle`, `six_perturbation_two_one_neg2_no_cycle`, `six_perturbation_47_of_64_no_cycle`.
- **Pillar 3 (7 theorems):** `one_swap_smooth_pair_u_reduction`, `one_swap_smooth_pair_v_reduction`, `one_swap_unit_det_sunit_reduction`, `one_swap_left_family_no_cycle`, `one_swap_right_family_no_cycle`, `one_swap_det47_family_no_cycle`, `one_swap_3n_plus_d_structure`.

---

## 6. Honest Limits & Next Frontiers

1. **Circuit floor ceiling under `1/(82K)`:** `t17_one_sided_floor_71` (`87`) and `t17_one_sided_floor_100` (`136`) push the pairwise moving-shift method essentially to its theoretical limit (`three_circuit_overlap_game_tight`); reaching `88+` at `2^71` or `137+` at `2^100` requires either a sharper linear-form constant than `1/(82K)` / tighter `oneSidedCheck` coverage past `2^75` / `2^107`, or a non-pairwise multi-circuit constraint.
2. **Remaining `17 / 64` open orbits of `r = 6`:** Closing `+-+-+-`, `+++-+-`, `++-++-`, and `+++++-` requires going beyond 1-step subset-drop LPs (analogous to Wave 16C's `+-+-` barrier at `r = 4`).
3. **General 1-swap almost-Christoffel words:** Families A, B, and C close all `m ≥ 0` because `|cutDenZ u|` (or `|cutDenZ v|`) is fixed (`5` or `47`) while `cutDen(u ++ v)` grows exponentially in `m`. Extending this to arbitrary balanced continued-fraction convergents `w₀(a₁, ..., a_t)` where both `u` and `v` grow with `t` requires bounding the relative size of `|cutDenZ u| · 3^{K(b)-p₃}` against `2^{S(u++v)} - 3^{K(u++v)}` via continued-fraction height inequalities.
