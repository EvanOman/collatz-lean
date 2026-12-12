# Wave 31A — Universal Modular Multiplicity (`0.000000` Cycle Entropy Rate) & Global Simultaneous Reciprocal-Mass / Gap Bound `∑ Λ_c < 3/5` Forcing `S = ⌈K log₂ 3⌉` on Frozen `Collatz.iter`

**Status:** 100% formally verified in Lean 4 (`Collatz/Wave31/UniversalResidueMultiplicityAndCycleMass.lean`), **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only), **zero compiler warnings**, **zero `RawFloor`**, **zero measure theory**, **zero Stirling**.

---

## Executive Summary

Wave 31A establishes two landmark unconditional theorems anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`):

1. **Theorem A (Pillar 1 — Universal Modular Multiplicity & Zero Cycle Entropy Rate):**
   - `binOffset S K` is **100% injective** on `BinWord S K` (`binOffset_injective_on_binWord`), proved via 2-adic valuation at the first differing index (`binOffset_sub_twoVal_first_diff`: `(C(w) - C(v)) % 2^{t+1} = 2^t`).
   - Every Raney-nonpositive word `v ∈ BinWord S K` satisfies `3 * binOffset S K v ≤ K * 2^S` (`raney_nonpos_binOffset_le`, pure `ℕ`).
   - Setting `D := 2^S - 3^K > 0` and `B := (K * 2^S) / (3 * D)`:
     - **Zero-residue fiber (`universal_zero_residue_card_le`):**
       $$N_0(S, K) = \#\{w \in \mathrm{CompBin}(S, K) : D \mid C(w)\} \le K \cdot B.$$
     - **Arbitrary-residue fiber (`universal_arbitrary_residue_card_le`):**
       $$\forall a \in \mathbb{N},\quad N_a(S, K) = \#\{w \in \mathrm{CompBin}(S, K) : C(w) \equiv a \pmod{D}\} \le S \cdot K \cdot (B + 1).$$
   - Combining with T13 (`two_log_power_bound_nine_of_two_le` and `two_log_window_sharp_nat` via `2^S ≤ D * (1 + 1 / Λ)`):
     - **Unconditionally for ALL `2 ≤ K < S` (`3^K < 2^S`):**
       $$N_0(S, K) \le \frac{K^2 (K^9 + 1)}{3} \le K^{11}, \qquad \frac{\log N_0(S, K)}{K} \le \frac{11 \log K}{K} \longrightarrow 0.$$
     - **For ALL `1 ≤ K < S`, `K ≤ 10^{105}` (`3^K < 2^S`):**
       $$N_0(S, K) \le \frac{K^2 (82 K + 1)}{3}.$$
   - This collapses the surviving cycle word count from exponential `~ 2^{1.5056 K}` (and collapses Wave 29R's entire `2^{K/4}` `dualViseSurvivor` / `sturmConcat` clusters and every subset `T ⊆ CompBin S K`) down to **`O(K^{11})`** (`O(K^3)` through `K ≤ 10^{105}`), achieving **asymptotic Shannon entropy rate `0.000000` bits/odd-step** (`zero_entropy_rate_cycle_survivors`) — breaking Wave 30A's `O(1 / √K)` polynomial-density / entropy-rate wall.

2. **Theorem B (Pillar 2 — Global Simultaneous Reciprocal Mass & Logarithmic Gap Bound):**
   - For ANY finite collection `C` of distinct nontrivial primitive positive cycles of frozen `Collatz.iter`, let `P = cycleUnionStates C` be the union of their shortcut cycle states under `T(x) = shortStep x = if x % 2 = 0 then x / 2 else (3 x + 1) / 2`.
   - Using our repository's unconditional verified floor `F = 6,174,023,680` (`raw_floor_6174023680` / `frozen_cycle_exact_step_ratio_and_min`), every `x ∈ P` satisfies `x > F`, `¬ (3 ∣ x)`, `T` bijects `P` onto `P`, and `T^[n]` is injective on `P` (`periodic_union_properties`).
   - Exact shortcut counting recurrence (`periodic_count_step_bound`) for `A(Z) := #(P ∩ [1, Z])`, `X = F + g · 2^n` (`g ≥ 3`), and `Y < X`:
     $$A(X) \le A(Y) + (g - 1) \sum_{\substack{0 \le k \le n \\ 3^k (3 X + 2^n) > 3 Y 2^n}} \binom{n}{k}.$$
   - A 514-row exact pure-`ℕ` kernel certificate (`n = 0..256`, `g ∈ {3, 4}`, `Q = 2^{32}`, `max_off = 6`, verified via `certValid514_true : certValid514 = true := by decide +kernel`) proves:
     $$\sum_{\substack{x \in P \\ x \le F + 4 \cdot 2^{256}}} \frac{1}{x} \le \frac{9{,}773{,}166{,}475 + 97{,}432}{2^{32}} = \frac{9{,}773{,}263{,}907}{2^{32}} \approx 2.275515 < \frac{231}{100}.$$
   - An elementary geometric tail (`n ≥ 257`, `3^5 < 2^8`, binomial generating function at `t = 5/3` with 8th-power integer elimination) proves:
     $$A(Y_n) - A(Y_{n-1}) \le 6 \left(\frac{194}{100}\right)^n \implies \sum_{n \ge 257} \frac{A(Y_n) - A(Y_{n-1})}{2 \cdot 2^n} \le 100 \left(\frac{97}{100}\right)^{257} \approx 0.039842 < \frac{4}{100}.$$
   - Combining both parts gives **`∑_{x ∈ P} 1 / x < 235 / 100`** (`periodic_reciprocal_mass_lt_235`).
   - Permutation invariance of `T` on `P` gives `E = ∑_{x ∈ P_odd} (1/x - 2/(3x+1)) ≥ O / 3`, hence:
     $$\sum_{c \in C} (S_c \log 2 - K_c \log 3) = \sum_{x \in P_{\text{odd}}} \log\!\left(1 + \frac{1}{3x}\right) \le \frac{O}{3} \le \frac{E + O}{4} < \frac{235}{400} = 0.5875 < \frac{3}{5} < \log 2$$
     (`global_primitive_cycle_gap_sum_lt_three_fifths`).
   - **Corollary 1 (`every_nontrivial_primitive_cycle_S_eq_ceil`):** EVERY nontrivial primitive positive cycle of frozen `Collatz.iter` satisfies **`2^{S - 1} < 3^K ∧ 3^K < 2^S`** and **`S = ⌈K · log₂ 3⌉` EXACTLY**.
   - **Corollary 2A (`sharper_zero_fiber_cycle_count`):** For every `1 ≤ K < S`, `3^K < 2^S`, the nontrivial zero-fiber count satisfies `N_0^{nt}(S, K) < 3 K / (5 Λ)` (equal to ALL of `ZeroResidueCompBin S K` whenever `S ≠ 2 K`), giving `N_0^{nt} < (3/5) K^{10}` unconditionally and `N_0^{nt} < 49.2 K^2` for `K ≤ 10^{105}` — improving Theorem A by a full factor of `K`.
   - **Corollary 2B (`global_primitive_odd_periods_sparse`):** The count `r(N)` of distinct odd periods `K_c ≤ N` across ALL nontrivial primitive cycles satisfies:
     - `r(N) < √((492 / 5) · N) = √(98.4 · N)` for all `1 ≤ N ≤ 10^{105}`,
     - `r(N) < 4 · N^{9/10}` unconditionally for ALL `N ≥ 1`.

---

## Convergent Benchmarks (Verified in `scripts/wave31_31a.py` & `wave31a_convergent_survivor_caps`)

| Convergent | `K` | `S` | `CompBin` Rate (bits/odd-step) | Theorem A Cap (`K ≤ 10^{105}`) | Theorem A Entropy Rate | Theorem B Cap `N_0^{nt}` (`K ≤ 10^{105}`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `q_13` | `190,537` | `301,994` | `1.505644` | `≤ 1.891 × 10^{17}` | `≤ 3.01 × 10^{-4}` | `< 1.786 × 10^{12}` |
| `q_19` | `397,573,379` | `630,138,897` | `1.505644` | `≤ 1.718 × 10^{27}` | `≤ 2.28 × 10^{-7}` | `< 7.777 × 10^{18}` |
| `q_21` | `6,586,818,670` | `10,439,860,591` | `1.505644` | `≤ 7.811 × 10^{30}` | `≤ 1.56 × 10^{-8}` | `< 2.135 × 10^{21}` |
| `q_43` | `205,632,218,873,398,596,256` | `325,919,355,854,421,968,365` | `1.505644` | `≤ 2.377 × 10^{62}` | `≤ 1.01 × 10^{-18}` | `< 2.080 × 10^{42}` |

---

## Honest Wall & Control Families (`wave31a_honest_wall`)

1. **Single-Quotient Obstruction:** Both Theorem A (`N_0 ≤ K · B`) and Theorem B (`∑ Λ_c < 3/5`) still leave room for a single exceptional cycle at a super-close signature `S = ⌈K log₂ 3⌉` (for example, at `q_19, q_21, q_43`, where `Λ < 10^{-10} ≪ 3/5`). Ruling out the final single quotient `q ≥ 6,174,023,681` requires arithmetic/Diophantine structure beyond counting and reciprocal-mass bounds alone.
2. **`3n - 1` Control:** `3n - 1` exhibits positive nontrivial cycles (`5`-cycle: `K = 2, S = 3, D_- = 1, binOffset = 5`; `17`-cycle: `K = 7, S = 11, D_- = 139, binOffset = 2363 = 139 · 17`), confirming that pure counting multiplicity (Theorem A) cannot exclude cycles without `3n + 1`'s verified convergence floor `F = 6,174,023,680`.
3. **`5n + 1` Control:** The shortcut map `T_5(x) = if x % 2 = 0 then x / 2 else (5 x + 1) / 2` admits nontrivial positive cycles at `13` (`K = 3, S = 7, 5^3 = 125 < 128 = 2^7`) and `17` (`K = 3, S = 7`). Crucially, Theorem B's geometric tail relies on `3^5 = 243 < 256 = 2^8` (`log₂ 3 < 8/5 < 2`), which fails decisively for multiplier `5` (`5^5 = 3125 > 2^8`, `5 > 2^2`).

---

## Theorem Inventory (`Collatz/Wave31/UniversalResidueMultiplicityAndCycleMass.lean`)

All 22 public theorems verified with `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`:
- Pillar 1 (`Theorem A`): `binOffset_sub_twoVal_first_diff`, `binOffset_injective_on_binWord`, `raney_nonpos_binOffset_le`, `universal_zero_residue_card_le`, `universal_arbitrary_residue_card_le`, `two_pow_le_diff_mul_one_add_of_gap`, `polynomial_cycle_survivors_all_K`, `zero_entropy_rate_cycle_survivors`, `wave31a_convergent_survivor_caps`.
- Pillar 2 (`Theorem B`): `primitive_cycle_shortcut_spec`, `periodic_union_properties`, `shortIter_affine_bound`, `mod_two_pow_eq_of_shortParVec_eq`, `periodic_count_step_bound`, `periodic_reciprocal_mass_fin_lt_231`, `periodic_reciprocal_mass_lt_235`, `global_primitive_cycle_gap_sum_lt_three_fifths`, `every_nontrivial_primitive_cycle_S_eq_ceil`, `sharper_zero_fiber_cycle_count`, `global_primitive_odd_periods_sparse`.
- Controls & Capstone: `wave31a_honest_wall`, `wave31a_master`.
