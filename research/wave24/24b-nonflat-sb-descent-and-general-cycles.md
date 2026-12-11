# Wave 24B — Non-Flat & Arbitrary-Parity-Word `SBState` Stern–Brocot Modular Descent & T13 `O(log K)` Arc Compression

**Date:** 2026-12-11  
**Module:** `Collatz/Wave24/NonFlatSBDescentAndGeneralCycles.lean` (**40 public theorems**, **9 public definitions**)  
**Companion Script:** `scripts/wave24_24b.py` (stdlib `int`/`Fraction` only, 21,065/21,065 exact assertions in 0.630s)  
**Build & Audit:** **0 errors, 0 warnings**, elapsed wall time **0:25.70**, peak RSS **7.21 GiB** (`7,562,644` KiB under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`, 0 swaps). All **40/40 public theorems** verified via `#print axioms` to depend strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, or custom axioms).

---

## 1. Executive Summary

Wave 24A (`Collatz/Wave24/SmallQuotientAndSemiconvergentExclusions.lean`) smashed Wave 23A's linear `K(v)` single-residue barrier via Stern–Brocot modular descent (`SBState`), compressing the fixed Christoffel arc to `O(log² K)` (`M = 729` at `q_13` through `M = 3,017` at `q_23`), **but suffered from two structural limitations**:

1. **Flat-word restriction (`FlatWord`):** Every Wave 24A exclusion required `X'` to be flat (rises `k_i ∈ {1, 2}`, falls `l_i = 1`), leaving arbitrary Collatz circuit/parity words (`k_i ≥ 3` or `l_i ≥ 2`) completely untouched.
2. **Exponent-9 Padé flip cost (`K^9 + 1`):** Every `L ↔ R` direction flip multiplied the descent bound by `K^9 + 1` (`~3^{210}` per flip at `q_23`), inflating the fixed Christoffel arc `M` to `729–3,017`.

**Wave 24B breaks BOTH barriers simultaneously:**

- **Pillar 1 — Generalized Non-Flat `SBState` Descent for ARBITRARY Collatz Circuit/Parity Words (ZERO `FlatWord`!):**
  - Proves the exact universal identity `defectZ w = (circuitOffset w : ℤ) - cutDenZ w` for **every** `w : List Circuit` (`defectZ_eq_circuitOffset_sub_cutDenZ`), together with dual-mode (`u`-form `redGen` and symmetric `v`-form `redGenV`) factor-of-2 reductions that enter Wave 24A's exact `SBState` invariant at `M = K(Mw) - 1` with **zero flatness hypothesis** (`sbState_init_nonflat_L`, `sbState_init_nonflat_R`).
  - **Sub-Pillar 1A (Arbitrary Non-Flat Bounded Discrepancy `B`):** For ANY valid circuit word `X'` (arbitrary rises `k_i ≥ 1` and arbitrary falls `l_i ≥ 1`!) of upper discrepancy `≤ B`, `|defectZ X'| ≤ (K(X') + 1) · 2^(B + 1) · 3^K(X')` (`nonflat_bounded_disc_defectZ_bound`). Plugged into T13 dual-mode `SBState` descent (`sb_descent_nonflat_bounded_disc_no_dcycle`, `sb_descent_nonflat_bounded_disc_a0_no_cycle`), this excludes **`99.925%` to `99.9999995%`** of ALL non-flat `B = 1` circuit words — certified on exponentially large **strictly non-flat (`¬ FlatWord w`)** witness families (`≥ 2^{23,369,453,187}` strictly non-flat words at `q_23`, `≥ 2^{12,244,359,129}` at Eliahou `q_21 + q_22`).
  - **Sub-Pillar 1B (COMPLETELY UNRESTRICTED Arbitrary Circuit Words — ZERO Flatness, ZERO Rise Cap, ZERO Fall Cap, ZERO Discrepancy Cap!):** We prove the sharp 4-line universal theorem
    $$2 \cdot \mathrm{circuitOffset}(X') \le 2^{S(X') - K(X')} \cdot 3^{K(X')} \qquad \bigl(\forall c \in X',\; 1 \le c.\mathrm{fall}\bigr)$$
    (`nonflat_unrestricted_circuitOffset_bound`), yielding `|defectZ X'| ≤ 2^(S(X') - K(X')) · 3^K(X') ≤ 12 · 3^((137 · K(X')) / 100)` via `3^63 < 2^100` (`nonflat_unrestricted_defectZ_bound`, `nonflat_unrestricted_exp_bound`). Because `log₃(9 / 2) = 2 - log₃ 2 ≈ 1.36907`, this beats the naive `50%` (`2^S · 3^K`) estimate by **+11 to +22 percentage points**, establishing the **first linear-density cycle exclusion (`60.8%–71.7%` of `K`) with ZERO flatness, ZERO rise/fall caps, and ZERO discrepancy caps** — certified on strictly non-flat (`¬ FlatWord w`) run-length families reaching **`≥ 2^{27,954,637,703}`** arbitrary non-flat words at Eliahou `q_21 + q_22` and **`≥ 2^{55,909,275,434}`** at `q_23`!
- **Pillar 2 — T13 Exponent-1 CF Window (`82 K + 1` through `10^{105}`) Arc Compression & Arbitrary-Position Subword-Anchor Theorems:**
  - Replacing `K^9 + 1` with T13's `two_sided_gap_bound_t13` (`3^K ≤ (82 K + 1) · |2^S - 3^K|` for `1 ≤ K ≤ 10^{105}`) slashes the fixed Christoffel arc `M` by **`4.3×–7.1×`** across `q_13..q_23` (`729 → 141` at `q_13`, `1,865 → 264` at `q_19`, `2,211 → 312` at `q_21`, `2,602 → 610` at `q_21 + q_22`, `3,017 → 640` at `q_23`).
  - By non-flat cyclic rotation & power closure (`no_cycle_rotation_power_closed_nonflat`), **ANY** Collatz cycle word `w = A ++ Mw ++ B` containing the Christoffel subword `Mw` **anywhere** inside its period is excluded on frozen `Collatz.iter` (`nonflat_bounded_disc_subword_anywhere_no_cycle`, `nonflat_unrestricted_subword_anywhere_no_cycle`, `wave24b_classes_anchored_to_frozen_iter`).
- **Pillar 3 — Mandatory Wave 17F Tests 8–10 & Explicit Two-Part Honest Wall (`wave24b_honest_wall`):**
  - Proves `nonflat_extremal_lower_bound`: `w := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]` genuinely attains `Θ(2^(S - K) · 3^K) = Θ((9 / 2)^K)`, proving `1 / (2 - log₃ 2) ≈ 73.04%` is the **exact sharp ceiling** of unrestricted `|defectZ|`-based `SBState` exclusions, and proves `M = 0` remains algebraically unreachable inside `SBState` alone.

---

## 2. Headline Results Tables

### 2.1 T13 Exponent-1 Arc Compression (`82 K + 1` vs Wave 24A's `K^9 + 1`)

| Target `(K, S)` | Type | Wave 24A `M` (`K^9+1`) | **Wave 24B Flat `M` (`82K+1`)** | **Compression** | **Wave 24B Non-Flat `B=1` `M_nf`** | **Strictly Non-Flat (`¬ FlatWord`) Words (`≥ 2^m`)** |
|---|---:|---:|---:|---:|---:|---:|
| `q_13 = (190,537, 301,994)` | Odd convergent | `729` | **`141`** | **`5.17×`** | **`143`** (`99.925%`) | **`≥ 2^{32,351}`** |
| `q_15 = (10,781,274, 17,087,915)` | Odd convergent | `960` | **`178`** | **`5.39×`** | **`180`** (`99.9983%`) | **`≥ 2^{1,831,976}`** |
| `q_19 = (397,573,379, 630,138,897)` | Odd convergent | `1,865` | **`264`** | **`7.06×`** | **`266`** (`99.99993%`) | **`≥ 2^{67,557,610}`** |
| `q_21 = (6,586,818,670, 10,439,860,591)` | Odd convergent | `2,211` | **`312`** | **`7.09×`** | **`315`** (`99.999995%`) | **`≥ 2^{1,119,265,117}`** |
| **`q_21 + q_22 = (72,057,431,991, 114,208,327,604)`** | **Eliahou unique `< q_23`** | `2,602` | **`610`** | **`4.27×`** | **`612`** (`99.9999991%`) | **`≥ 2^{12,244,359,129}`** |
| **`q_23 = (137,528,045,312, 217,976,794,617)`** | **Odd convergent** | `3,017` | **`664`** *(flat `u`)* / **`640`** *(nf `v`)* | **`4.54×`–`4.71×`** | **`640`** (`99.9999995%`) | **`≥ 2^{23,369,453,187}`** |
| `q_13 + q_11 = (269,872, 427,737)` | Positive-cone (`D(v)>0`) | `732` | — | — | **`144`** (`99.947%`) | **`≥ 2^{45,832}`** |

### 2.2 COMPLETELY UNRESTRICTED Arbitrary Non-Flat Circuit Words (ZERO Flatness, ZERO Rise/Fall Cap, ZERO Discrepancy Cap!)

| Target `(K, S)` | Entry Mode (`initL`) | **Unrestricted Prefix `n`** | **Density `n / K`** | Flips | **Certified Strictly Non-Flat (`¬ FlatWord`) Words (`≥ 2^m`)** |
|---|---:|---:|---:|---:|---:|
| `q_13 = (190,537, 301,994)` | `u`-form (`true`) | `115,791` | **`60.77%`** | `0` | **`≥ 2^{67,730}`** |
| `q_15 = (10,781,274, 17,087,915)` | `v`-form (`false`) | `7,730,433` | **`71.70%`** | `0` | **`≥ 2^{4,522,010}`** |
| `q_19 = (397,573,379, 630,138,897)` | `u`-form (`true`) | `250,990,873` | **`63.13%`** | `0` | **`≥ 2^{146,820,246}`** |
| `q_21 = (6,586,818,670, 10,439,860,591)` | `v`-form (`false`) | `4,517,697,252` | **`68.59%`** | `0` | **`≥ 2^{2,642,683,479}`** |
| **`q_21 + q_22 = (72,057,431,991, 114,208,327,604)`** | **`v`-form (`false`)** | **`47,788,768,804`** | **`66.32%`** | **`0`** | **`≥ 2^{27,954,637,703}`** |
| **`q_23 = (137,528,045,312, 217,976,794,617)`** | **`v`-form (`false`)** | **`95,577,537,651`** | **`69.50%`** | **`0`** | **`≥ 2^{55,909,275,434}`** |

*(Note: Every unrestricted word count above is lower-bounded via `2^{min(S_x - K_x - 1, K_x - 3)} ≤ Nat.choose (S_x - 4) (K_x - 3)`; the exact certified cardinality `Nat.choose (S_x - 4) (K_x - 3)` in `nonflat_words_with_signature_exact` is asymptotically `≈ 2^{1.5056 · n} ≈ 2^{1.046 · K}` at `q_23`!)*

---

## 3. Mathematical Mechanisms Proved in Lean

### 3.1 Sharp Universal Non-Flat Bound (`2 · circuitOffset X' ≤ 2^(S - K) · 3^K`)
By induction on any `X' : List Circuit` with `∀ c ∈ X', 1 ≤ c.fall` (ZERO flatness, ZERO rise cap, ZERO discrepancy cap!):
- At step `c :: rest` (`c = ⟨k, l⟩`, `l ≥ 1`), setting `Δ' := S(rest) - K(rest)` and `Δ := S(c :: rest) - K(c :: rest) = l + Δ' ≥ 1` (so `2^Δ ≥ 2`):
  $$2 \cdot \mathrm{circuitOffset}(c :: \mathrm{rest}) \le 3^{K(\mathrm{rest})}\bigl(2(3^k - 2^k) + 2^\Delta \cdot 2^k\bigr) \le 3^{K(\mathrm{rest})}\bigl(2^\Delta(3^k - 2^k) + 2^\Delta \cdot 2^k\bigr) = 2^\Delta \cdot 3^{K(c :: \mathrm{rest})}.$$
- Combined with `defectZ w = (circuitOffset w : ℤ) - cutDenZ w` (`defectZ_eq_circuitOffset_sub_cutDenZ`), this yields `|defectZ X'| ≤ 2^(S(X') - K(X')) · 3^K(X')`.
- On any Christoffel-matched prefix (`2^{S(X)} ≤ 4 · 3^{K(X)}`), `3^63 < 2^100` converts `2^(S - K) · 3^K ≤ 4 · (9 / 2)^K` into `12 · 3^((137 · K(X)) / 100)` (`nonflat_unrestricted_exp_bound`), matching the exact sharp theoretical exponent `log₃(9 / 2) = 2 - log₃ 2 ≈ 1.36907` to within `0.05%`.

### 3.2 Dual-Mode Non-Flat `SBState` Entry (`redGen` & `redGenV`)
- **`u`-form (`redGen`):** `redB u [] X X' = 2 · redGen u X X'` where `redGen u X X' = 3^(K(X) + K(u)) + 4 · D(u) · (defectZ X' - defectZ X)`. Reducing modulo `D(u)` and cancelling `3^K(u)` enters Wave 24A's exact `SBState u v true (K(Mw) - 1) Meff d (d · Gw · (1 + 4 · A))` (`sbState_init_nonflat_L`).
- **`v`-form (`redGenV`):** From Wave 24A's `standardFlatPair_det_v_exact`, multiplying by `4` cancels `3^K(Mw)` with zero remainder:
  $$\mathrm{redGenV}(v, X, X') := -2^{S(v)} \cdot 3^{K(X)} + 4 \cdot D(v) \cdot (\mathrm{defectZ}(X') - \mathrm{defectZ}(X)).$$
  Since `2^{S(v)} = D(v) + 3^{K(v)}` and `2^{S(v)} ≤ 2 · 3^{K(v)}` (from `TightBounds`), reducing modulo `D(v)` enters `SBState u v false (K(Mw) - 1) Meff d (d · Gw · (2 + 4 · A))` (`sbState_init_nonflat_R`) — saving a top flip whenever the top step is `.right` (e.g. `q_23`, `q_17 + 2 · v_17`) and enabling zero-flip unrestricted non-flat exclusions whenever `K(v) > K(u)` (`q_15`, `q_21`, `q_21 + q_22`, `q_23`).

### 3.3 T13 Exponent-1 Descent (`82 K + 1`) & Arbitrary-Position Subword Anchoring
- `two_sided_gap_bound_t13` proves `3^K ≤ (82 K + 1) · |2^S - 3^K|` for both signs across `1 ≤ K ≤ 10^{105}` directly from T13's `two_log_window_sharp_nat`.
- Because `CircuitPath` is invariant under cyclic rotation on **any** valid `List Circuit` (not just `FlatWord`), `w = A ++ Mw ++ B` rotates to `(B ++ A) ++ Mw` (`nonflat_bounded_disc_subword_anywhere_no_cycle`, `nonflat_unrestricted_subword_anywhere_no_cycle`), and `no_cycle_rotation_power_closed_nonflat` anchors all rotations and powers `r ≥ 1` directly to frozen `Collatz.iter` (`wave24b_classes_anchored_to_frozen_iter`).

---

## 4. Honest Wall & Wave 17F Tests 8–10

- **Honest Wall (`wave24b_honest_wall`):**
  1. **Unrestricted non-flat `1 / (2 - log₃ 2) ≈ 73.04%` ceiling:** For all `k ≥ 4, l ≥ 2`, `w := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]` is strictly non-flat (`¬ FlatWord w`), valid, has signature `(k, k + l)`, and satisfies `2^l · (3^k - 3 · 2^(k - 1)) ≤ 3 · circuitOffset w`. Thus any exclusion bounding `|defectZ X'|` alone without discrepancy control cannot exceed `K(X) / K ≤ 1 / (2 - log₃ 2) ≈ 73.04%`.
  2. **`M = 0` Christoffel anchor impossibility:** Even with T13's `82 K + 1`, `G · (C + d) · 3^kmul < 3^0` is impossible for `G, C, d, kmul ≥ 1`, so a nonempty Christoffel subword anchor `M > 0` remains structurally required inside `SBState`.
- **Tests 8 & 10 (Sign-Only Non-Vacuity & Convergent/Semiconvergent Witnesses):**
  - `wave24b_t13_compression_witnesses` (6 targets `q_13..q_23`), `wave24b_nonflat_bounded_disc_witnesses` (7 targets, every word explicitly proved `¬ FlatWord w`), `wave24b_nonflat_unrestricted_witnesses` (6 targets `60.8%–71.7%`, every word explicitly proved `¬ FlatWord w`), and `wave24b_classes_anchored_to_frozen_iter`.
- **Test 9 (Non-Flat Hypothesis Deletion / Necessity):**
  - `wave24b_nonflat_tail_and_offset_deletion_witness`: Certified strictly non-flat (`¬ FlatWord`, containing `⟨3, 2⟩`) coprime `3n + 5077565` whole-word (`M = 0`) cycle through `640,342,427` on `(17, 27)`.
  - `wave24b_nonflat_small_countermodel_witness`: Minimal 2-circuit strictly non-flat coprime `3n + 13` cycle `[⟨3, 2⟩, ⟨2, 1⟩]` through `331` on `(5, 8)`.
  - `wave24b_discrepancy_cap_deletion_witness`: Strictly non-flat coprime `3n + 13` cycle `[⟨1, 2⟩, ⟨4, 1⟩]` through `601` on `(5, 8)` violating `PrefixDiscrepancyLe24 5 8 1`.
  - `wave24b_positive_fall_deletion_witness`: `[⟨1, 0⟩, ⟨1, 0⟩]` violates `2 · circuitOffset ≤ 2^(S - K) · 3^K` (`10 > 9`).

---

## 5. Complete Public Theorem Inventory (40 Theorems, Standard Axioms Only)

| Section | Public Theorems |
|---|---|
| **Section 1: T13 Gap Bound & Descent** (4) | `two_sided_gap_bound_t13`, `three_pow_div_t13_mono`, `sbState_descend_t13_a0`, `sbState_refute_t13_all_M` |
| **Section 2: Non-Flat `defectZ` Algebra** (8) | `circuitOffset_append`, `defectZ_eq_circuitOffset_sub_cutDenZ`, `nonflat_bounded_disc_circuitOffset_le`, `nonflat_bounded_disc_defectZ_bound`, `nonflat_unrestricted_circuitOffset_bound`, `nonflat_unrestricted_defectZ_bound`, `nonflat_unrestricted_exp_bound`, `nonflat_extremal_lower_bound` |
| **Section 3: Dual-Mode Non-Flat `SBState`** (9) | `redB_eq_two_mul_redGen`, `prefix_redGen_dvd`, `prefix_redGenV_dvd`, `sbState_init_nonflat_L`, `sbState_init_nonflat_R`, `sb_descent_flat_B1_t13_a0_no_cycle`, `sb_descent_nonflat_bounded_disc_no_dcycle`, `sb_descent_nonflat_bounded_disc_a0_no_cycle`, `sb_descent_nonflat_unrestricted_a0_no_cycle` |
| **Section 4: Anywhere Subword & `Collatz.iter`** (7) | `no_cycle_rotation_power_closed_nonflat`, `nonflat_bounded_disc_subword_anywhere_no_cycle`, `nonflat_unrestricted_subword_anywhere_no_cycle`, `t13_flat_B1_class_no_cycle`, `nonflat_bounded_disc_class_no_cycle`, `nonflat_unrestricted_class_no_cycle`, `wave24b_classes_anchored_to_frozen_iter` |
| **Section 5: Strictly Non-Flat Cardinality** (4) | `t13_flat_B1_class_large`, `nonflat_bounded_disc_class_large`, `nonflat_words_with_signature_exact`, `nonflat_unrestricted_class_large` |
| **Section 6: Honest Wall & Tests 8–10** (8) | `wave24b_honest_wall`, `wave24b_t13_compression_witnesses`, `wave24b_nonflat_bounded_disc_witnesses`, `wave24b_nonflat_unrestricted_witnesses`, `wave24b_nonflat_tail_and_offset_deletion_witness`, `wave24b_nonflat_small_countermodel_witness`, `wave24b_discrepancy_cap_deletion_witness`, `wave24b_positive_fall_deletion_witness` |
