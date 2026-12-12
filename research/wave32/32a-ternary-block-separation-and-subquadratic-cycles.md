# Wave 32A — Ternary Block Separation (`x_max / x_min > 2.8` & `> 2.23`) & Sub-Quadratic Distinguished-Residue Cycle Bounds (`N_0^{odd} < 145 K^{39/20}`)

**Status:** 100% formally verified in Lean 4 (`Collatz/Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean`, 5,199 lines), **exit code 0**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only on all 13 public theorems), **zero compiler warnings**, **zero `RawFloor`**, **zero shards**, **zero measure theory**, **zero Stirling**.

- **Lean Build (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean`):** `2:21.43` wall-clock (`141.43s`), Peak RSS `9,138,192 KiB` (`8.71 GiB`).
- **Python Verification (`timeout 30 python3 scripts/wave32_32a.py`):** `0.084s` script time (`0.33s` total wall-clock), Peak RSS `12,160 KiB` (`11.9 MiB`), all exact `int`/`Fraction` checks passed.

---

## Executive Summary

Wave 32A formalizes two landmark unconditional theorems anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`):

### Pillar 1 — Ternary Block Separation & Unconditional All-Height Bounded-Ratio Cycle Exclusion (`Theorem B`)

For any primitive cyclic positive valuation word `a : List ℕ` (`a.length = K ≥ 1`, `∀ v ∈ a, 1 ≤ v`, `S = a.sum`, `D = 2^S - 3^K > 0`, no proper cyclic period), let `d = D / gcd(D, C(a))` be the reduced rational-cycle denominator, `y_i = d · C(rot_i a) / D` the positive odd cycle states (`2^{a_i} y_{i+1} = 3 y_i + d`), `X = min_i y_i / d`, and `R = (max_i y_i) / (min_i y_i)`:

1. **Exact Two-Sided Binary–Ternary Block Separation (`equal_factor_two_three_separation`, `factor_card_eq_period_of_small_span`):**
   - Along any length-`t` block starting at `i`, `2^{s_{i,t}} y_{i+t} = 3^t y_i + d · C_{i,t}`.
   - If two distinct positions `i ≠ j` share the exact same length-`t` valuation factor, then `2^{s_{i,t}} (y_{i+t} - y_{j+t}) = 3^t (y_i - y_j)`. Since all `y_k` are odd, differences are even, and `gcd(2, 3) = 1` forces a nonzero integer `ℓ` with:
     $$y_i - y_j = 2^{s_{i,t} + 1} \cdot \ell, \qquad y_{i+t} - y_{j+t} = 2 \cdot 3^t \cdot \ell.$$
   - Consequently, whenever `y_max - y_min < 2 · 3^t`, all `K` cyclic length-`t` factors are strictly distinct: **`p_a(t) = K`**.
2. **Discrepancy-Lift Upper Bound (`factor_card_le_discrepancy_lifts`):**
   - Put `α = log₂ 3`. Along any length-`t` factor, `z_j = j α - s_j` (`0 ≤ j ≤ t`) obeys `max z_j - min z_j ≤ log₂ R + t / (3 X log 2)`.
   - Whenever `R · exp(t / (3 X)) ≤ B` (`2 < B < 4`), choosing the unique index `i ∈ {0, …, t}` minimizing `z_i` (uniqueness from irrationality of `α = log₂ 3`), every difference `z_j - z_i ∈ [0, log₂ B]` has prescribed fractional part `{(j - i) α}`, permitting at most `2` integer lifts when `{(j - i) α} ≤ log₂(B / 2)` and a unique lift otherwise:
     $$p_a(t) \le P_B(t) := \sum_{i = 0}^{t} 2^{E_B(t, i)}, \qquad E_B(t, i) = \#\{j \in [0, t] \setminus \{i\} : \{(j - i)\alpha\} \le \log_2(B / 2)\}.$$
3. **Exact Finite & Asymptotic Complexity Certificates (`bounded_ratio_denom_lower_bound_windows`, `bounded_ratio_denom_lower_bound_all_height`):**
   - **Window 1 (`190537 ≤ K ≤ 10^{105}`, `R ≤ 14/5 = 2.8` ⇒ `62500 d^2 > K`):** T13 `two_log_window_sharp_nat` gives `X < (82/3) K^2`; minimal `t` with `100 · 3^{2t} ≥ K^5` has `t ≥ 26`, `B = 2801/1000`. For `26 ≤ t ≤ 57`, all 32 exact pure-`ℕ` inequalities `P_{2.801}(t)^5 < 100 · 3^{2t - 2}` pass (tightest at `t = 26`: `P_{2.801}(26) = 137,216`, ratio `0.677581 < 1`). For `t ≥ 58`, 6-shift pairing (`1/2 < {6 α} < 51/100 < 1 - 243/500`) yields `E_{2.801}(t, i) ≤ (t + 1)/2 + 2` and `(t + 1)^{10} 2^{5(t + 5)} < 10000 · 3^{4(t - 1)}`.
   - **Window 2 (`10^{105} < K ≤ 10^{3500}`, `R ≤ 14/5 = 2.8` ⇒ `62500 d^2 > K`):** T13 `two_log_window_10_3500_nat` gives `X < 4000 K^2`; minimal `t` with `3^t ≥ 15 K^{5/2}` has `t ≥ 100` and `(t + 1)^{10} 2^{5(t + 5)} 15^4 < 3^{4(t - 1)}`.
   - **All-Height Extension (`K > 10^{3500}`, `R ≤ 223/100 = 2.23` ⇒ `d^{20} > K`):** T13 `two_log_power_bound_sub_nine_of_two_le` (`Λ ≥ K^{-179/20}`) gives `X < (1/3) K^{199/20}`; minimal `t` with `3^t ≥ K^{10}` has `t > 70,000`, `B = 22305/10000` (`log₂(B / 2) < 63/400`). Circle-grid pigeonhole with `0 < 665 α - 1054 < 10^{-4}` (`≤ 105` hits per `665`) and `0 < 53 α - 84 < 1/250` (`≤ 9` hits per `53`) yields `E_{2.2305}(t, i) ≤ 3(t + 1)/19 + 17`, `n^{4000} ≤ 2^n`, and `2^{198} < 3^{125}` ⇒ `P_{2.2305}(t)^{10} < 3^{t - 1} < K^{10}`.
4. **Frozen-`Collatz.iter` Corollaries (`d = 1`):**
   - **`nontrivial_cycle_height_ratio_gt_28_below_10_3500`:** Every nontrivial primitive positive cycle of frozen `Collatz.iter` with odd length `K ≤ 10^{3500}` satisfies **`14 * x_min < 5 * x_odd_max`** (`x_max / x_min > 2.8`).
   - **`nontrivial_cycle_height_ratio_gt_223_all_height`:** Every nontrivial primitive positive cycle of frozen `Collatz.iter` at **ALL heights (`K → ∞`)** satisfies **`223 * x_min < 100 * x_odd_max`** (`x_max / x_min > 2.23`).

### Pillar 2 — Sub-Quadratic Distinguished-Residue Bound (`Theorem A`)

1. **Periodic Odd-Set Recurrence (`periodic_odd_count_recurrence`):**
   - For any finite `syrC 3`-bijective set `P` of odd integers above `F = 6,174,023,680` with `∀ x ∈ P, ¬ (3 ∣ x)`, define `A_m = #{x ∈ P : x < 3 · 2^m}` (`A_m = 0` for `m ≤ 30`).
   - Using `(3 F + 1)^{200} < 2^{317} F^{200}` and Wave 18D's `syracuse_short_sum_exact_binomial` (at most `2` non-multiples of `3` per odd residue class mod `2^m` below `3 · 2^m`), for every `m ≥ 31` and `h ∈ {1, 2, 3, 4}`:
     $$A_m \le A_{m - h} + 2 \sum_{j = \lfloor 200(m - h) / 317 \rfloor}^{m - 1} \binom{m - 1}{j}.$$
2. **Elementary Tilted Binomial Tail (`tilted_binom_tail_bound`):**
   - For all `m ≥ 160`, `B(m, 2) / 2^m ≤ (1/5) · 2^{-m / 20}` (so `2 B(m, 2) / 2^m ≤ (2/5) · 2^{-m / 20}`), proved via Pascal convex-combination induction on `Bin(n, 12/19)` (mode `≤ 1/15` for `n ≥ 159`, verified at `n = 159, j = 101` via `Nat.descFactorial 159 58 / Nat.factorial 58`) and exact integer certificates `28^{317} 12^{717} < 95^{317} 7^{717}` and `2^{317} (19^{317} 7^{200})^{20} < (14^{317} 12^{200})^{20}`.
3. **129-Entry Pascal Certificate & Fractional Gap-Sum Bound (`periodic_gap_sum_pow_one_twentieth`):**
   - Exact pure-`ℕ` Pascal recurrence `Z_{31..159}` (`checkZTableCert = true := by decide +kernel`) verifies `Z_{158}, Z_{159} ≤ (11/20) · 2^{19m/20}` and all 129 scaled tail sums strictly below `(35/2) · 2^{-M/20}` (tightest ratio `17.281588 < 17.5` at `M = 32`).
   - Strong induction (`(11/20)(27/25)/4 + 2/5 = 0.5485 < 0.55`) and summation by parts give `∑_{x ∈ P} 1/x < (35/6) · 2^{-(M+1)/20}` whenever `∀ x ∈ P, 3 · 2^M ≤ x`.
   - For every finite collection `C` of distinct nontrivial primitive frozen cycles with `∀ c ∈ C, Λ_c ≤ u`:
     $$\sum_{c \in C} (S_c \log 2 - K_c \log 3) < \frac{11}{5} u^{1/20}.$$
4. **Breaking the Quadratic Exponent (`subquadratic_zero_fiber_cycle_count`):**
   - For every signature `(S, K)` with `190537 ≤ K ≤ 10^{105}` and `S = ⌈K · log₂ 3⌉` (`Λ = S log 2 - K log 3`):
     - **`N_0^{odd}(S, K) < (11/5) · K · Λ^{-19/20} < 145 · K^{39/20}`**
     - **`N_0^{bin}(S, K) < 230 · K^{39/20}`**
   - Strictly improves Wave 31A's `49.2 K^2`:
     - Unrounded constant `(11/5) · 82^{19/20} ≈ 144.725761`: beats `49.2 K^2` for all `K ≥ 2,352,961,150`, by **`60,453×`** at `K = 10^{105}`.
     - Rounded constant `145`: beats `49.2 K^2` for all `K ≥ 2,443,756,835`, by **`60,339×`** at `K = 10^{105}`.

---

## Honest Wall & Control Families (`wave32a_honest_wall`)

1. **Low-Ratio Rational Cycle Witness (`3n + 7`):** The primitive positive valuation word `a = [1, 3]` realizes the `3n + 7` cycle `{5, 11}` (`d = 7`, `K = 2`, `3 · 5 + 7 = 2 · 11`, `3 · 11 + 7 = 8 · 5`) with ratio `R = 11 / 5 = 2.2 < 2.23`, proving that `d = 1` (and the large-`K` lower bound) are genuinely necessary for Theorem B's ratio exclusions.
2. **High-Excursion Concentrated-Valley Survivors:** Theorem B rules out all bounded-ratio cycles (`x_max / x_min ≤ 2.8` for `K ≤ 10^{3500}`, `≤ 2.23` for all `K`), leaving concentrated-valley high-excursion `3n + 1` cycles (`x_max / x_min > 2.8`) as the surviving open regime.
3. **`3n - 1` & `5n + 1` Controls:** `3n - 1` admits positive cycles `{5}` and `{17}`; `5n + 1` admits positive cycles `{13}` and `{17}` with `2^8 < 5^5` breaking the Syracuse binomial tail contraction.

---

## Public Theorem Inventory & Axiom Audit

All 13 public theorems in `Collatz/Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean` were verified via `#print axioms` to depend ONLY on `[propext, Classical.choice, Quot.sound]`:

- **Pillar 1 (`Theorem B`):**
  1. `equal_factor_two_three_separation`
  2. `factor_card_eq_period_of_small_span`
  3. `factor_card_le_discrepancy_lifts`
  4. `bounded_ratio_denom_lower_bound_windows`
  5. `bounded_ratio_denom_lower_bound_all_height`
  6. `nontrivial_cycle_height_ratio_gt_28_below_10_3500`
  7. `nontrivial_cycle_height_ratio_gt_223_all_height`
- **Pillar 2 (`Theorem A`):**
  8. `periodic_odd_count_recurrence`
  9. `tilted_binom_tail_bound`
  10. `periodic_gap_sum_pow_one_twentieth`
  11. `subquadratic_zero_fiber_cycle_count`
- **Honest Wall & Capstone:**
  12. `wave32a_honest_wall`
  13. `wave32a_master`
