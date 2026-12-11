# Wave 24A — Breaking the `K(v)` Residue Wall via Stern–Brocot Modular Descent & Eliahou Semiconvergent Linear-Density Exclusions

**Date:** 2026-12-10  
**Module:** `Collatz/Wave24/SmallQuotientAndSemiconvergentExclusions.lean` (4,114 lines, **55 public theorems**, **13 public definitions/structures**)  
**Companion Script:** `scripts/wave24_24a.py` (stdlib `int`/`Fraction` only, 877/877 exact assertions in 0.015s)  
**Build & Audit:** **0 errors, 0 warnings**, elapsed wall time **0:59.81**, peak RSS **7.52 GiB** (`7,882,020` KiB under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`, 0 swaps). All **55/55 public theorems** verified via `#print axioms` to depend strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, or custom axioms).

---

## 1. Executive Summary

Wave 23A (`Collatz/Wave23/TwoWindowAndDiscrepancyExclusions.lean`) reached linear-density sign-sensitive cycle exclusions up to `94.0%` at `q_21` (`≥ 2^{1,051,707,471}` words) and `98.2%` at `q_15`, but hit two explicit structural walls:

1. **`wave23a_residue_bound_wall` (`K(X) + K(Y) < K(v)`, fixed middle `K(M) > K(u)`):** A single `u`-form inequality `0 < |redTwo| < D` cannot cross `K(X) + K(Y) = K(v)` because `D < redTwo` even at zero perturbation. At convergents with balanced split `K(v) ≈ K/2` (`q_13`, `q_19`, `q_23`), Wave 23A was capped at `58.2%`, `56.8%`, and `< 50%` respectively.
2. **Single convergent coverage only:** Wave 20B/23A only instantiated odd convergents `q_{2n+1}`, whereas Eliahou–Hercher (Wave 19G) showed every nontrivial Collatz cycle below `q_23 = 137,528,045,312` lies in the **semiconvergent corridor** `a · q_{2n+1} + b · q_{2n}` (including the unique `< q_23` signature `q_21 + q_22 = (72,057,431,991, 114,208,327,604)`) and positive-cone combinations / composite multiples `g · q_{2n+1}`.

**Wave 24A smashes BOTH barriers simultaneously:**

- **Pillar 1 — Generalized Stern–Brocot Modular Descent (`SBState`):** Instead of stopping at `q = 0` (`|red| < D`), we allow exponentially large quotients `q` in `d · redSix u X X' = q · D(u ++ v)` and descend the **entire Stern–Brocot tree** `sbBuild p u₀ v₀` down to a small base pair `(u₀, v₀)` (e.g. `q_9/q_{10}` with `K ≈ 306`–`665`), reducing `q · D(u ++ v) = d · redSix` modulo `D(u)` or `D(v)` at every step. Same-direction peels preserve `(q, C)` with **zero multiplicative cost** (even across partial quotient `a_{15} = 55`); direction flips (`L ↔ R`) multiply the bound by the universal two-sided Padé factor `K^9 + 1` (`two_sided_gap_bound`). This reduces the required fixed tail from **`K(M) > K(u)`** (linear in `K`) all the way down to **`K(M) = O(log² K)`** (`M = 729` at `q_13`, `M = 2,211` at `q_21`, `M = 3,017` at `q_23` — smashing `wave23a_residue_bound_wall` to **`99.62%`–`99.999998%`**!).
- **Pillar 2 — Unified Eliahou Semiconvergent Corridor + Unrestricted Flat Past-`K(v)` + Composite Multiples `g · (u ++ v)`:**
  - `TightBounds` propagates backwards along **both** `.left` and `.right` Stern–Brocot steps from the top slope condition `3^K < 2^S ≤ 2 · 3^K` alone — requiring **no sign assumption on `v`**. Thus the exact same descent covers odd convergents, straddling semiconvergents (`q_21 + q_22`, `q_17 + 2 · v_17`), **and** non-straddling positive-cone Eliahou semiconvergents (`q_13 + q_11`, `2 · q_13 + q_11`).
  - Even with **ZERO discrepancy cap** (arbitrary flat prefix rearrangements `DescentFlatClass`), descent pushes unrestricted flat exclusions past `K(v)` to **`93.0%`–`95.25%` of `K`** (`≥ 2^{22,260,175,188}` words at `q_23`, where Wave 23A was `< 46%`).
  - For **composite multiples `g · (u ++ v)` (`g ≥ 2`)**, factoring `D(w₀^g) = D(w₀) · geomPow(2^{S₀}, 3^{K₀}, g)` together with `IsCoprime (geomPow ...) (2^i · 3^j)` (`geomPow_coprime_smooth`) and strict weight drop under block flips (`blockFlipSet24_strictly_decreases_weight`) certifies **`(g - 1) / g`** linear-density exclusions (`50%` at `2 · q_21` with `≥ 2^{1,119,265,168}` words; `98.18%` at `55 · q_21` with **`≥ 2^{60,440,319,284}`** words).
- **Pillar 3 — Wave 17F Tests 8–10, Frozen `Collatz.iter` Anchoring, and Explicit Honest Wall (`wave24a_honest_wall`):** All three excluded classes (`DescentB1Class`, `DescentFlatClass`, `CompositeMultipleClass`) are directly anchored to frozen `Collatz.iter` (`wave24a_classes_anchored_to_frozen_iter`), accompanied by 17 certified exponential positive-sign witnesses (Tests 8 & 10), 4 explicit hypothesis-deletion witnesses (Test 9), and an explicit theorem proving why `M = 0` (100% whole-word) and `|D(mul₀)| = 1` remain unreachable by this mechanism.

---

## 2. Headline Comparison: Wave 20B vs Wave 23A vs Wave 24A

### 2.1 Bounded-Discrepancy (`B = 1`) Convergents & Eliahou Semiconvergents

| Target `(K, S)` | Type | `K(v)/K` (Wave 23A Wall) | Wave 23A Fraction / Words | **Wave 24A Fixed Tail `M`** | **Wave 24A Fraction** | **Wave 24A Certified Words (`≥ 2^m`)** |
|---|---:|---:|---:|---:|---:|---:|
| `q_13 = (190,537, 301,994)` | Odd convergent | `58.36%` | `58.23%` / `2^{18,852}` | **`729`** | **`99.62%`** | **`≥ 2^{32,252}`** |
| `q_15 = (10,781,274, 17,087,915)` | Odd convergent | `98.23%` | `98.23%` / `2^{1,799,587}` | **`960`** | **`99.991%`** | **`≥ 2^{1,831,844}`** |
| `q_19 = (397,573,379, 630,138,897)` | Odd convergent | `56.76%` | `56.76%` / `2^{38,342,616}` | **`1,865`** | **`99.9995%`** | **`≥ 2^{67,557,339}`** |
| `q_21 = (6,586,818,670, 10,439,860,591)` | Odd convergent | `93.96%` | `93.96%` / `2^{1,051,707,471}` | **`2,211`** | **`99.99997%`** | **`≥ 2^{1,119,264,795}`** |
| **`q_21 + q_22 = (72,057,431,991, 114,208,327,604)`** | **Eliahou unique `< q_23`** | `90.86%` | *(not covered)* | **`2,602`** | **`99.999996%`** | **`≥ 2^{12,244,358,792}`** |
| **`q_23 = (137,528,045,312, 217,976,794,617)`** | **Odd convergent** | `47.61%` | `< 50%` *(not covered)* | **`3,017`** | **`99.999998%`** | **`≥ 2^{23,369,452,784}`** |
| `q_17 + 2 · v_17 = (171,928,773, 272,500,658)` | Straddling semiconvergent | `31.24%` | *(not covered)* | **`1,855`** | **`99.9989%`** | **`≥ 2^{29,214,681}`** |
| `q_13 + q_11 = (269,872, 427,737)` | Positive-cone (`D(v) > 0`) | `70.60%` | *(not covered)* | **`732`** | **`99.73%`** | **`≥ 2^{45,733}`** |
| `2 · q_13 + q_11 = (460,409, 729,731)` | Positive-cone (`D(v) > 0`) | `41.38%` | *(not covered)* | **`1,245`** | **`99.73%`** | **`≥ 2^{78,023}`** |

### 2.2 Unrestricted Flat Windows (NO Discrepancy Cap!) Past `K(v)`

| Target `(K, S)` | Wave 23A Fraction / Words | **Wave 24A Fraction** | **Wave 24A Prefix `n`** | **Wave 24A Certified Words (`≥ 2^m`)** |
|---|---:|---:|---:|---:|
| `q_13 = (190,537, 301,994)` | `55.58%` / `2^{17,995}` | **`95.00%`** | `181,010` | **`≥ 2^{30,757}`** |
| `q_19 = (397,573,379, 630,138,897)` | `54.05%` / `2^{36,516,818}` | **`93.00%`** | `369,743,242` | **`≥ 2^{62,828,620}`** |
| `q_21 + q_22 = (72,057,431,991, 114,208,327,604)` | *(not covered)* | **`95.00%`** | `68,454,560,391` | **`≥ 2^{11,632,141,272}`** |
| `q_23 = (137,528,045,312, 217,976,794,617)` | `~45.3%` *(not covered)* | **`95.25%`** | `131,000,000,000` | **`≥ 2^{22,260,175,188}`** |

### 2.3 Composite Multiples `g · (u ++ v)` (`g ≥ 2`)

| Target `(g · K₀, g · S₀)` | Density `(g - 1) / g` | **Wave 24A Certified Words (`≥ 2^m`)** |
|---|---:|---:|
| `2 · q_13 = (381,074, 603,988)` | `50.00%` | **`≥ 2^{32,374}`** |
| `55 · q_13 = (10,479,535, 16,609,670)` | `98.18%` | **`≥ 2^{1,748,355}`** |
| `2 · q_21 = (13,173,637,340, 20,879,721,182)` | `50.00%` | **`≥ 2^{1,119,265,168}`** |
| `55 · q_21 = (362,275,026,850, 574,192,332,505)` | `98.18%` | **`≥ 2^{60,440,319,284}`** |

---

## 3. Mathematical Mechanisms Proved in Lean

### 3.1 `redSix`, Mod-8 Obstruction, and Symmetric `v`-Form Determinant (Section 2)

For a prefix rewrite `u ++ v = X ++ Mw` to `X' ++ Mw` preserving `(K, S)`:
- Dividing Wave 20B's `redB u [] X X'` by `6` gives the exact integer residue (`redB_eq_six_mul_redSix`, `prefix_redSix_dvd`):
  $$\mathrm{redSix}(u, X, X') = 3^{K(X) + K(u) - 1} + 8 \cdot D(u) \cdot \bigl(W(X') - W(X)\bigr), \qquad D(u ++ v) \mid d \cdot \mathrm{redSix}(u, X, X').$$
- Mod-8 analysis (`redSix_quotient_mod_eight`): whenever `d = 1` and `redSix u X X' = q · D(u ++ v)`, reducing modulo `8` yields `q % 8 = 5 ∨ q % 8 = 7` (in particular, `q = 0, ±1, ±2, ±3, ±4` are all immediately obstructed by parity/mod-8 before any descent).
- Exact symmetric `v`-form determinant (`standardFlatPair_det_v_exact`):
  $$\mathrm{defectZ}(u ++ v) \cdot D(v) - \mathrm{defectZ}(v) \cdot D(u ++ v) = -2^{S(v) - 2} \cdot 3^{K(u ++ v)}.$$
- Crucial observation on why naive `x ≥ 6.174B` does *not* beat `K(v)` by itself: in `redSix / D = -(cutDenZ u · x - ...) / ...` with `x` positive, the large term `cutDenZ u · x` cancels against `defectZ u · ...` on the same order as `W(X') - W(X)` (verified explicitly in `scripts/wave24_24a.py`). The genuine breakthrough is instead **multi-level Stern–Brocot modular descent on `q`**.

### 3.2 Generalized Stern–Brocot Modular Descent (`SBState`, Section 3)

Write `d · redSix u X X' = q · D(u ++ v)`. Using the exact cut-denominator recurrence (`cutDenZ_append_L`, `cutDenZ_append_R`)
$$D(u ++ v) = D(u) \cdot 2^{S(v)} + 3^{K(u)} \cdot D(v) = D(v) \cdot 2^{S(u)} + 3^{K(v)} \cdot D(u),$$
eliminating `D(u)` in `d · redSix ≡ q · D(u ++ v) (mod D(u))` enters the invariant `SBState u v isL M Meff d C` (`sbState_init`):
- Setting `eZ := (K(u) + K(v) - M - 1 : ℤ)`, `a := (-eZ).toNat`, `b := eZ.toNat`:
  - **`isL = true`:** `D(u) ∣ (q · 3^a · D(v) - s · d · 3^b)` and `|q| · 3^{Meff} ≤ C · 3^{K(u)}` for some `s ∈ {1, -1}`.
  - **`isL = false`:** `D(v) ∣ (q · 3^a · D(u) - s · d · 3^b)` and `|q| · 3^{Meff} ≤ C · 3^{K(v)}` for some `s ∈ {1, -1}`.

Descending a top-down Stern–Brocot path `p : List Bool` (`sbBuild p u₀ v₀`):
1. **Zero-cost same-direction peel (`sbState_peel_left_same`, `sbState_peel_right_same`):**
   - From `(u, u ++ v)` with `isL = true`, `D(u ++ v) ≡ 3^{K(u)} · D(v) (mod D(u))` keeps the **same** `(q, C)` verbatim!
   - Symmetrically from `(u ++ v, v)` with `isL = false`, `D(u ++ v) ≡ 3^{K(v)} · D(u) (mod D(v))` keeps `(q, C)` verbatim!
   - Thus a partial quotient of `55` (like `a_{15} = 55`) incurs **zero** multiplicative overhead.
2. **Direction flip with universal Padé factor (`sbState_flip_L_to_R`, `sbState_flip_R_to_L`):**
   - When `m` disagrees with `isL`, write `q · 3^a · D(mul) - s · d · 3^b = q' · D(mod)`.
   - Substituting the complementary cut-denominator recurrence produces `D(mul) ∣ (q' · 3^{a'} · D(mod') - (-s) · d · 3^{b'})`, flipping `isL ↔ !isL` and replacing `C` by `(K(mod)^9 + 1) · (C + d)` via `two_sided_gap_bound` (`3^K ≤ (K^9 + 1) · |2^S - 3^K|`, proved for both signs directly from Wave 20B's Rhin/Padé bound).
3. **Sign-free `TightBounds` propagation (`tightBounds_of_top`, `tightBounds_step_left`, `tightBounds_step_right`):**
   - `TightBounds u v` asserts `2^{S(u)} ≤ 2 · 3^{K(u)} ∧ 2^{S(v)} ≤ 2 · 3^{K(v)} ∧ 3^{K(u)} < 2^{S(u)}` — with **no sign constraint on `v`**.
   - It holds at the top whenever `3^K < 2^S ≤ 2 · 3^K` and propagates backwards along BOTH `.left` and `.right` steps, unifying straddling and non-straddling positive-cone semiconvergents.
4. **Universal termination (`sbState_contradiction_a0`, `sbState_contradiction_apos`, `sbState_refute_all_M`):**
   - At the base `(u₀, v₀)` (with `a = 0`, i.e., `M + 1 ≤ K(u₀) + K(v₀)`), if `((kmod)^9 + 1) · (C + d) · 3^{kmul} < 3^{Meff}`, then `q' = 0` is forced, yielding `D(mul₀) ∣ d · 3^b`. Since `gcd(D(mul₀), 3) = 1`, `|D(mul₀)| ≤ d`, contradicting `d < |D(mul₀)|` (guaranteed for `d = 1` whenever `K, S ≥ 3` by `abs_two_pow_sub_three_pow_gt_one`).
   - For arbitrarily large `M` (`M + 1 > K(u₀) + K(v₀)`), `sbState_refute_all_M` automatically triggers an early `a > 0` stop (`sbState_contradiction_apos`) at the first flip node where `K(u') + K(v') < M + 1`, using monotonicity of `n ↦ 3^n / (n^9 + 1)` (`three_pow_div_poly_mono`) — giving **zero upper bound on `M`** in `sb_descent_B1_no_cycle` and `sb_descent_bounded_disc_no_dcycle`!

### 3.3 Composite Multiples `g · (u ++ v)` (`g ≥ 2`, Section 4)

- Define `geomPow a b g = ∑_{i=0}^{g-1} a^i b^{g-1-i}`. Then (`cutDenZ_wordPow`, `defectZ_wordPow`):
  $$D(w_0^g) = D(w_0) \cdot G, \qquad \mathrm{defectZ}(w_0^g) = \mathrm{defectZ}(w_0) \cdot G, \qquad G := \mathrm{geomPow}(2^{S_0}, 3^{K_0}, g).$$
- `geomPow_coprime_smooth` proves `IsCoprime G (2^i · 3^j)` for all `i, j ≥ 0` whenever `S₀, K₀, g ≥ 1`.
- `geomPow_ge_mul_three_pow` proves `G ≥ g · 3^{(g - 1) · K₀}` whenever `3^{K₀} ≤ 2^{S₀}`.
- Therefore, for ANY prefix rewrite `w₀^g = X ++ Mw → X' ++ Mw` with `flatDefectWeight X' ≠ flatDefectWeight X`, `D(w₀^g) ∣ defectZ(X' ++ Mw)` forces `G ∣ (flatDefectWeight X' - flatDefectWeight X)`, so `|W(X') - W(X)| ≥ g · 3^{(g-1)K₀}` (`composite_multiple_prefix_no_cycle`).
- Combined with `composite_multiple_identity_no_cycle` (when `X' = X`) and the strict monotonicity of `flatDefectWeight` under block flips (`blockFlipSet24_strictly_decreases_weight`: every non-identity word in `blockFlipSet24 b₁` has strictly smaller `flatDefectWeight` than `expandBlocks24 b₁`), `composite_multiple_block_flip_large` certifies `≥ 2^m` distinct excluded words across `(g - 1) / g` of the full length!

---

## 4. Honest Wall & Mandatory Wave 17F Tests 8–10

### 4.1 Honest Wall (`wave24a_honest_wall`)
Explicitly proved in Lean with two sharp clauses:
1. **`M = 0` (100% whole-word) is unreachable:** For every `G ≥ 1`, `C ≥ 1`, `d ≥ 1`, `kmul ≥ 1`, `¬ (G · (C + d) · 3^{kmul} < 3^0)`. The descent mechanism **must** retain a nonempty fixed Christoffel arc of length `K(M) ≥ kmul + d_exp = Ω(log² K)` (specifically `O(depth · log K)` flips × `O(log K)` per flip, where `depth` is the number of Stern–Brocot direction alternations).
2. **Unit-denominator base `|D(mul₀)| = 1` is algebraically solvable:** At `v₀ = [⟨2, 1⟩]` (`D(v₀) = -1`), `q · D(v₀) = 3^e` admits the exact integer solution `q = -3^e` for every `e : ℕ`, so the descent must terminate at an anchor pair with `|D(mul₀)| > d`.

### 4.2 Wave 17F Tests 8, 9, and 10
- **Test 8 (Sign-Only Non-Vacuity) & Test 10 (Convergent/Semiconvergent/Composite Witnesses):**
  - `wave24a_convergent_past_Kv_witnesses`: 5 convergents (`q_13, q_15, q_19, q_21, q_23`), all with `3^K < 2^S`, `K ≥ 190,537`, and explicit exponential cardinalities up to **`2^{23,369,452,784}`**.
  - `wave24a_eliahou_semiconvergent_witnesses`: 4 Eliahou semiconvergents (`q_21 + q_22`, `q_17 + 2 · v_17`, `q_13 + q_11`, `2 · q_13 + q_11`), up to **`2^{12,244,358,792}`**.
  - `wave24a_unrestricted_flat_past_Kv_witnesses`: 4 unrestricted-flat past-`K(v)` witnesses (`q_13`, `q_19`, `q_21 + q_22`, `q_23`), up to **`2^{22,260,175,188}`**.
  - `wave24a_composite_multiple_witnesses`: 4 composite multiples (`2 · q_13`, `55 · q_13`, `2 · q_21`, `55 · q_21`), up to **`2^{60,440,319,284}`**.
  - `wave24a_classes_anchored_to_frozen_iter`: Directly proves that no word in `DescentB1Class`, `DescentFlatClass`, or `CompositeMultipleClass` can realize a nontrivial periodic orbit of frozen `Collatz.iter`.
- **Test 9 (Hypothesis Deletion / Necessity):**
  - `wave24a_tail_and_offset_deletion_witness`: Deleting `M ≥ Mmin` and `d = 1` admits a certified coprime `3n + 71515` whole-word (`M = 0`) cycle through `x = 12,672,571` on the `(17, 27)` straddling pair where `SBState` holds at `M = 0` without contradiction.
  - `wave24a_base_modulus_deletion_witness`: Deleting `1 < |D(mul₀)|` admits `q · D([⟨2, 1⟩]) = 3^e` for all `e`.
  - `wave24a_slope_cap_deletion_witness`: Deleting `2^S ≤ 2 · 3^K` admits `[⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]` (`K = 3, S = 6`) with `|D| = 37 > 27 = 3^K`.
  - `wave24a_anchor_deletion_witness`: Deleting the `StandardPair` Christoffel anchor admits a certified coprime `3n + 5` cycle through `29` on `((1,1)(2,1))^4`.

---

## 5. Complete Public Theorem Inventory (55 Theorems, All Standard Axioms Only)

| Section | Public Theorems |
|---|---|
| **Section 1: Two-Sided Padé Gap & `TightBounds`** (10) | `two_sided_gap_bound`, `cutDenZ_append_L`, `cutDenZ_append_R`, `abs_cutDenZ_le_three_pow`, `abs_two_pow_sub_three_pow_gt_one`, `tightBounds_of_top`, `tightBounds_step_left`, `tightBounds_step_right`, `tight_pair_slope_bound`, `three_pow_div_poly_mono` |
| **Section 2: `redSix`, Mod-8 Obstruction & `v`-Form** (4) | `redB_eq_six_mul_redSix`, `prefix_redSix_dvd`, `redSix_quotient_mod_eight`, `standardFlatPair_det_v_exact` |
| **Section 3: Stern–Brocot Modular Descent** (15) | `sbState_init`, `sbState_peel_left_same`, `sbState_peel_right_same`, `sbState_flip_L_to_R`, `sbState_flip_R_to_L`, `sbState_contradiction_a0`, `sbState_contradiction_apos`, `sbBuild_standard`, `sbBuild_sig`, `sbState_descend_a0`, `sbState_refute_all_M`, `sb_descent_bounded_disc_no_dcycle`, `sb_descent_B1_no_cycle`, `sb_descent_B1_a0_no_cycle`, `sb_descent_unrestricted_flat_no_cycle` |
| **Section 4: Composite Multiples `g · (u ++ v)`** (9) | `geomPow_mul_sub`, `wordPow_odds`, `wordPow_steps`, `cutDenZ_wordPow`, `defectZ_wordPow`, `geomPow_ge_mul_three_pow`, `geomPow_coprime_smooth`, `composite_multiple_prefix_no_cycle`, `composite_multiple_identity_no_cycle` |
| **Section 5: Classes, Frozen `Collatz.iter` & Cardinality** (8) | `blockFlipSet24_strictly_decreases_weight`, `descent_B1_class_no_cycle`, `descent_flat_class_no_cycle`, `composite_multiple_class_no_cycle`, `wave24a_classes_anchored_to_frozen_iter`, `descent_B1_class_large`, `descent_flat_class_large`, `composite_multiple_block_flip_large` |
| **Section 6: Honest Wall & Tests 8–10** (9) | `wave24a_honest_wall`, `wave24a_convergent_past_Kv_witnesses`, `wave24a_eliahou_semiconvergent_witnesses`, `wave24a_unrestricted_flat_past_Kv_witnesses`, `wave24a_composite_multiple_witnesses`, `wave24a_tail_and_offset_deletion_witness`, `wave24a_base_modulus_deletion_witness`, `wave24a_slope_cap_deletion_witness`, `wave24a_anchor_deletion_witness` |
