# Wave 26A — Raney-Excursion Typical-Word Cycle Exclusions (First Cycle Theorem Passing Test 14)

## Executive Summary

Wave 26A proves the **first cycle-exclusion theorem in `collatz-lean` to pass Wave 25R's Test 14 (Typical-Word Entropy Gate)**: instead of excluding exponentially thin subword families or low-discrepancy corridors that miss `> 99.998%` of all `binom(S - 1, K - 1)` parity words, we prove a **universal `O(1)` average bound (`E[excursionPot] ≤ 105`, completely independent of `K` and `S` and requiring ZERO coprimality, ZERO measure theory, and ZERO Stirling asymptotics)** over ALL `binom(S - 1, K - 1)` compositions in `CompBin S K` across the Collatz corridor `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K`.

Combined with the exact Raney-rotation cycle inequality on frozen `Collatz.iter`, Markov's inequality on `Finset` eliminates a **positive fraction (`> 53.5%` up to `> 99.999999%`) of ALL parity words**:

- **Unconditionally on frozen `Collatz.iter`** (`x_min ≥ 6,174,023,681` via Wave 17D):
  - `q_11 = (79335, 125743)`: `≥ 99.84%` of `CompBin`, `≥ 99.58%` of `ValidCompBin`
  - `q_13 = (190537, 301994)`: `≥ 91.2%` of `CompBin`, `≥ 76.1%` of `ValidCompBin`
  - `q_13 + q_11 = (269872, 427737)` (non-convergent): `≥ 99.84%` of `CompBin`, `≥ 99.58%` of `ValidCompBin`
  - `q_15 = (10781274, 17087915)`: **`≥ 53.5% > 50%`** of `CompBin` (**unconditional Test 14 victory!**)
  - `q_15 + q_13 = (10971811, 17389909)` (non-convergent): `≥ 92.6%` of `CompBin`, `≥ 79.9%` of `ValidCompBin`
- **Under `RawFloor 71`** (`x_min ≥ 2^71 + 1`, all the way past Hercher's `q_23` through **`q_35` = 397.5 quadrillion odd steps!**):
  - `q_21 = (6586818670, 10439860591)`: `≥ 99.999999%` (`CompBin` & `ValidCompBin`)
  - `q_21 + q_22 = (72057431991, 114208327604)` (Hercher): `≥ 99.999999%` (`CompBin` & `ValidCompBin`)
  - `q_23 = (137528045312, 217976794617)`: `≥ 99.999998%` (`CompBin`), `≥ 99.999995%` (`ValidCompBin`)
  - `q_25 = (5409303924479, 8573543875303)`: `≥ 99.99997%` (`CompBin`), `≥ 99.99993%` (`ValidCompBin`)
  - `q_27 = (11571718688839, 18340740190704)`: `≥ 99.9998%` (`CompBin`), `≥ 99.9996%` (`ValidCompBin`)
  - `q_29 = (431166034846567, 683381996816440)`: `≥ 99.998%` (`CompBin`), `≥ 99.996%` (`ValidCompBin`)
  - `q_31 = (5750934602875680, 9115015689657667)`: `≥ 99.98%` (`CompBin`), `≥ 99.96%` (`ValidCompBin`)
  - `q_33 = (130441933147714940, 206745572560704147)`: `≥ 99.1%` (`CompBin`), `≥ 97.7%` (`ValidCompBin`)
  - `q_35 = (397560349370386783, 630118245525664765)`: `≥ 90.2%` (`CompBin`), `≥ 73.5%` (`ValidCompBin`)

---

## Architecture & Mathematical Pillars

### Pillar 1 — Binary Parity-Word Spaces, Raney `B = 0` Rotation & Exact Excursion Cycle Bound

We represent positive odd-step valuation words `a : Fin K → ℕ` (`∑ a = S`, `a_i ≥ 1`) directly as binary words `b : Fin S → Bool` of weight `K` anchored at `b 0 = true` (`CompBin S K`, cardinality `Nat.choose (S - 1) (K - 1)`), with valley-anchored subset `ValidCompBin S K` (`b 0 = true ∧ b (S - 1) = false`, cardinality `Nat.choose (S - 2) (K - 1)`, matching Wave 25R's `ValidWord`).

For any `b : Fin S → Bool`, define the integer walk discrepancy `binDisc S K b t := t * K - onesBefore b t * S`, its maximum `maxBinDisc S K b := max_{t < S} binDisc S K b t`, and the **Raney Excursion Potential**:

$$\mathrm{excursionPot}(S, K, b) := \sum_{\substack{t \in \mathrm{Fin}\,S \\ b(t) = \mathrm{true}}} 2^{-\frac{\mathrm{maxBinDisc}(S, K, b) - \mathrm{binDisc}(S, K, b, t)}{K}}.$$

1. **Exact Raney `B = 0` Rotation (`exists_raney_nonpos_rotation`):** For EVERY `1 ≤ K ≤ S` and EVERY `b ∈ BinWord S K`, there exists a cyclic rotation `r : Fin S` with `b r = true`, `rotBin r b ∈ CompBin S K`, and `maxBinDisc S K (rotBin r b) = 0`.
2. **Exact Coprimality-Free Cyclic Involution (`sum_excursionPot_eq_mul_sum_maxDisc`):** Under the bijection `(b, t) ↦ (rotBin t b, (S - t) % S)` on `{(b, t) : b ∈ CompBin S K, b t = true}`, for EVERY `1 ≤ K ≤ S` (NO `Nat.Coprime K S` needed!):
   $$\sum_{b \in \mathrm{CompBin}(S, K)} \mathrm{excursionPot}(S, K, b) = K \sum_{b \in \mathrm{CompBin}(S, K)} 2^{-\mathrm{maxBinDisc}(S, K, b) / K}.$$
3. **Exact Raney-Excursion Cycle Inequality (`cycle_raney_excursion_lower_bound`, `realizesBinWord_excursionPot_lower`):** For EVERY nontrivial periodic orbit `IsNontrivialFrozenCycle n L` of frozen `Collatz.iter` with `K = oddCount L n`, `S = evenCount L n`, and minimum odd element `x_min`, at the Raney rotation `b_r` of its Syracuse word `valListToBin S (syrPath K x_min)`:
   $$\frac{3 \, x_{\min} \, (2^S - 3^K)}{2^S} \le \mathrm{excursionPot}(S, K, b_r) = \mathrm{excursionPot}(S, K, b).$$
   Setting the trivial bound `excursionPot ≤ K` recovers Eliahou/Hercher's `3 x_min D ≤ K · 2^S`; replacing `K` by `excursionPot` slashes the RHS from `K` to `O(1)` on typical words.

---

### Pillar 2 — Pure-Combinatorial `Finset` Universal Average Bound (`C_universal = 105`)

Rather than invoking Brownian excursion theory or Stirling asymptotics, we prove `∑_{b ∈ CompBin S K} excursionPot S K b ≤ 105 * Nat.choose (S - 1) (K - 1)` for EVERY `(K, S)` in `1586 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K` via four completely elementary `ℕ`/`Finset` ingredients:

1. **Exact Universal Binomial Growth (`choose_growth_universal`):** Pure Pascal induction in `ℕ`:
   $$K \binom{S + L - 1}{K + M - 1} K^M (S - K)^{L - M} \le (K + M) \binom{S - 1}{K - 1} S^L.$$
2. **Self-Delimiting First-Passage Sandwich DP (`first_passage_level_bound`, `dpSchedule_rows_valid`):** For each threshold `tm = 250 * q4` (`q4 ∈ {2, ..., 80}`, covering `0 < x ≤ 20`), inject disjointly across ALL `(sp, m)` into `StrictRaneyBin (S + L) (K + M)` via `w = bp ++ ba ++ rev(bq)` where `bp ∈ PHitSet tm sp m` hits `≥ sp * 1000 + tm` for the **first** time at `sp` (guaranteeing unique recovery of `(sp, m)`), `ba ∈ DiscLevel S K tm`, and `bq ∈ QValidSet (L - sp) (M - m)`. A shared-table banded `BandRow` DP (`W_Q = 18`, 36 deduplicated rows, proved sound against exact `fpConvSpec`) certifies the DP contribution `≤ 102.6` (`102.5194` exact) via `decide +kernel`.
3. **Skip-Free Generalized Cycle Lemma & Pure-`ℕ` Monotone Binomial Tail (`tail_level_bound`):** For integer depths `d ≥ 21`, a `(18d, 12d) + (9d, 5d)` binary sandwich coupled with exact monotone polynomial lower bounds for `m · binom(3m, 2m)^2` and `d · binom(9d, 5d)^2` (15 nonnegative polynomial coefficients proved by `ring`) gives:
   $$K \cdot |\mathrm{DiscLevel}(S, K, 1000 d)| \le 1800 \, d \, (6/5)^d \binom{S - 1}{K - 1}.$$
   Multiplying by `2^{-d}` yields `∑_{d = 21}^{S} 1800 · d · (3/5)^d ≤ 2.3` (`2.2211` exact via telescoping `g(d) = (5/2)(d + 3/2)(3/5)^d`).
4. **Pointwise Summation-by-Parts Assembly (`excursionPot_sum_le_105`):** Combining DP (`≤ 102.6`), analytic tail (`≤ 2.3`), and `K · 2^{-S} ≤ 0.1` proves **`E[excursionPot] ≤ 105`** uniformly across the entire Collatz corridor.

---

### Pillar 3 — Test 14 Victories, `3n - 1` Calibration & Honest Dual-Vise Wall

1. **Markov Typical-Word Exclusion (`markov_typical_word_exclusion`, `typical_word_exclusion_of_cert`):** Translates `E[excursionPot] ≤ 105` into simultaneous lower bounds on `ExcludedCompBin` (`≥ 1 - 105 / T`) and `ExcludedValidCompBin` (`≥ 1 - (105 / T) · (S - 1) / (S - K)`), coupled with a 42-digit enclosure of `log 2, log 3` (`log_two_three_enclosure_42`, derived from `log_two_three_enclosure 46 52 40`) and `1 - 3^K / 2^S ≥ g / (1 + g)`.
2. **`3n - 1` Control-Map Contrast (`wave26a_three_n_minus_one_contrast`):** Certifies the exact `3n - 1` `5`-cycle (`excursionPot ≤ 2`, exact `≈ 1.7071`) and `17`-cycle (`excursionPot ≤ 17/4 = 4.25`, exact `≈ 3.3025`), demonstrating why `3n - 1` survives inside the `O(1)` typical regime (`≤ 105`) while `3n + 1`'s `6.174B` floor excludes typical words.
3. **Honest Dual-Vise Wall (`wave26a_honest_wall`):** Explicitly constructs the lower Christoffel word `christoffelBin S K ∈ ValidCompBin S K ⊆ CompBin S K` for every `1 ≤ K < S`, proves `maxBinDisc = 0`, and proves strictly **`(K : ℝ) / 2 < excursionPot S K (christoffelBin S K)` (`= Θ(K)`)**. Flat/Christoffel words **survive** any `O(1)` Raney-excursion filter — formally certifying that Wave 26A (eliminates `> 90%–99.99999%` typical high-excursion words) and Waves 24A–25A (eliminate flat/low-excursion/structured words) form the two complementary jaws of the parity-word vise.

---

## Verification & Audit

- **Lean module:** `Collatz/Wave26/RaneyExcursionTypicalWordCycles.lean` (19 public theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings).
- **Exact Python script:** `scripts/wave26_26a.py` (exact `int`/`Fraction` verification of expectation, DP, analytic tail, 42-digit log enclosure, `q_11..q_35` fractions, `3n - 1` cycles, and Christoffel wall; runtime `< 1s`).
- **Axiom audit:** Every public theorem verified via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
