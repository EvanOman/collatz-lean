# Wave 24D — Universal Convergent-Free & Christoffel-Free Periodic-Subword Cycle Exclusions

**Date:** 2026-12-11  
**Module:** `Collatz/Wave24/UniversalPeriodicSubwordExclusions.lean` (**36 public theorems**, **13 public definitions**)  
**Companion Script:** `scripts/wave24_24d.py` (stdlib `int`/`Fraction` only, 0.06s wall time, 13.6 MiB peak RSS)  
**Build & Audit:** **0 errors, 0 warnings**, elapsed wall time **0:17.53**, peak RSS **7.14 GiB** (`7,489,844` KiB under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`, 0 swaps). All **36/36 public theorems** verified via `#print axioms` to depend strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, or custom axioms).

---

## 1. Executive Summary

Wave 24A/24B (`SmallQuotientAndSemiconvergentExclusions`, `NonFlatSBDescentAndGeneralCycles`) achieved `SBState` Stern–Brocot modular descent exclusions (`99.9999995%` non-flat `B = 1` and `60.8%–71.7%` unrestricted non-flat), **but still relied on two rigid structural anchors**:
1. a convergent/semiconvergent signature `(K, S)` built from `StandardPair`, and
2. an exact `143..640`-step Christoffel subword `Mw` (with a sharp `1 / (2 - log₃ 2) ≈ 73.04%` wall on unrestricted non-flat words).

**Wave 24D eliminates BOTH anchors completely**, building a **convergent-free, Christoffel-free, `SBState`-free** universal cycle exclusion engine valid on **EVERY signature `(K, S)` in `ℕ`** via the exact 5-line periodic-subword cancellation identity — smashing Wave 24B's `73.04%` unrestricted ceiling (`77.37%–87.24%+`!) and banning `O(log K)` periodic subwords `p^L` (`28–123` odd steps!) on **both convergent (`q_13..q_23`) and non-convergent (`200,000`, `1,000,000`) signatures**, anchored directly to frozen `Collatz.iter`:

- **Pillar 1 — Exact Universal Periodic-Subword Cancellation Identity (ZERO Convergent / Christoffel / `FlatWord` / `SBState`!):**
  - Defining the `2 × 2` determinant residue `periodicResidue p X' := cutDenZ p * circuitOffset X' - circuitOffset p * cutDenZ X'`, we prove for **every** `X', p : List Circuit` and `L : ℕ`:
    $$\mathrm{periodicResidue}(p,\; X' \mathbin{+\!+} p^L) = 3^{L \cdot K(p)} \cdot \mathrm{periodicResidue}(p, X')$$
    (`periodic_subword_exact_elim`, plus the symmetric prefix identity with `2^{L \cdot S(p)}`, `periodic_subword_exact_elim_prefix`).
  - On ANY closed `DPath d x (A ++ wordPow p L ++ B) x`, rotation invariance and `gcd(cutDenZ w, 3) = 1` yield:
    $$D(w) \cdot \bigl(D(p) \cdot x - d \cdot C(p)\bigr) = d \cdot 3^{L \cdot K(p)} \cdot R(p, B \mathbin{+\!+} A), \qquad D(w) \mid d \cdot R(p, B \mathbin{+\!+} A)$$
    (`periodic_subword_cycle_equation`, `periodic_subword_cycle_dvd`).
  - **Three-regime universal non-vanishing (`periodic_subword_residue_ne_zero`):**
    1. **Expanding blocks (`D(p) < 0 < C(p)`):** `D(p) * x ≤ 0 < d * C(p)` kills `R(p, X') = 0` with **ZERO `x_min` floor** (all `x : ℕ, d ≥ 1`) — and **genuinely breaks `3n + 1` vs `3n - 1` sign symmetry**!
    2. **Strictly contracting blocks (`0 < D(p)` and `C(p) < D(p)`, e.g. `v_2 ≥ 3`):** `D(p) * x ≥ D(p) > C(p)` kills `R(p, X') = 0` with **ZERO `x_min` floor** (excluding even `x = 1`)!
    3. **General contracting blocks (`0 < D(p)` and `C(p) < 6,174,023,680 * D(p)`):** Wave 17D's unconditional valley floor `universal_min_valley_ge_6174023680` kills `R(p, X') = 0` on every nontrivial cycle (`x ≠ 1`).
  - **Rising-run `v_2 = 1` identity (`rising_run_exact_elim`, `rising_run_cycle_dvd_and_pos`):** exact `2^r` elimination on `⟨r, f⟩ :: X'` with **ZERO `x_min` floor**.

- **Pillar 2 — Universal `77.37%–87.24%+` COMPLETELY UNRESTRICTED Arbitrary-Parity-Word Exclusions on *EVERY* Signature `(K, S)` (Smashing Wave 24B's `73.04%` Wall!):**
  - Combining `nonflat_unrestricted_circuitOffset_bound` (`2 * C(X') ≤ 2^(S(X') - K(X')) * 3^K(X')`) with `|D(X')| ≤ 2^(S(X') - K(X')) * 3^K(X')` gives the 5-line unconditional bound:
    $$2 \cdot |R(p, X')| \le \bigl(|D(p)| + 2 C(p)\bigr) \cdot 2^{S(X') - K(X')} \cdot 3^{K(X')}$$
    (`periodicResidue_unrestricted_bound`), yielding the universal master exclusion (`universal_unrestricted_block_no_cycle`, all-`K` `K^9 + 1` and T13 `82 K + 1`):
    $$G(K) \cdot \bigl(|D(p)| + 2 C(p)\bigr) \cdot 2^{S - K} < 2 \cdot \bigl(2^{S(p) - K(p)} \cdot 3^{K(p)}\bigr)^L \implies \neg\,\mathrm{CircuitPath}\;x\;(A \mathbin{+\!+} p^L \mathbin{+\!+} B)\;x.$$
  - Closed-form general `v_2 = f + 1` (`p = [⟨1, f⟩]`, `f ≥ 1`) theorem (`universal_unrestricted_run_1f_no_cycle`) with divisor `(3 · 2^f)^L`, pushing the unrestricted fraction `1 - (log₂ 3 - 1) / (log₂ 3 + f) → 100%` as `f → ∞`.
  - Combined with `nontrivial_cycle_ratio_bound_317_200` (`190537 ≤ K` and `200 * S ≤ 317 * K` unconditionally for EVERY nontrivial Collatz cycle), we obtain pure-rational **ALL-`K`** exclusions (ZERO `K` cap!):
    - `v_2 = 2` (`1000 L ≥ 227 K`, **`77.3%` unrestricted**),
    - `v_2 = 3` (`1000 L ≥ 164 K`, **`83.6%` unrestricted**),
    - `v_2 = 4` (`1000 L ≥ 128 K`, **`87.2%` unrestricted**),
    - `v_2 = 1` rising run (`1000 r ≥ 370 K`, **`63.0%` unrestricted**, 0-floor),
    - `(2, 3)` expanding block (`500 L ≥ 141 K`, **`71.8%` unrestricted**, 0-floor).

- **Pillar 3 — Universal `O(log K)` Periodic-Subword Ban on Bounded-Discrepancy Non-Flat Cycles Across *ALL* Signatures `(K, S)`:**
  - Under `PrefixDiscrepancyLe24 K S B (B_suf ++ A)` and `2^S ≤ 2 · 3^K`, `universal_bounded_disc_periodic_subword_no_cycle` bans `p^L` once `G(K) · (|D(p)| · K + C(p)) · 2^(B + 1) < 3^(L · K(p))` — both unconditionally for ALL `K ≥ 2` (`G = K^9 + 1`) and under T13's `82 K + 1` window (`K ≤ 10^{105}`), across **every** signature `(K, S)` (convergent OR non-convergent!).
  - At `q_23` (`K = 137.5B`), expanding `(2, 3)` (`D = -1`) is banned at **`L = 28` (`56` odd steps vs Wave 24B's `640`!)**, `(17, 27)` at **`L = 4` (`68` odd steps)**, `(12, 19)` at **`L = 6` (`72` odd steps)**, and `(41, 65)` at **`L = 3` (`123` odd steps)** — and on **non-convergent `(200,000, 316,993)`**, `v_2 = 2`, `(2, 3)`, `(5, 8)`, `(7, 11)`, `(12, 19)`, and `(17, 27)` are all banned at **`28–51` odd steps**!

---

## 2. Headline Results Tables

### 2.1 Pillar 2: Unrestricted Arbitrary-Parity-Word Exclusions (Smashing Wave 24B's `73.04%` Wall!)

| Block `p` | Divisor Base | Pure-Rational ALL-`K` Bound | **Unrestricted Fraction** | Non-Vanishing Floor | Excess Halving Share `f · c_f / (log₂ 3 - 1)` |
|---|---:|---:|---:|---|---:|
| `v_2 = 1` run (`⟨r, f⟩`) | `3^r` | `1000 r ≥ 370 K` | **`63.09%`** (`63.0%` all-`K`) | **ZERO floor** (`x ≥ 0`) | `0` |
| `(2, 3)` exp (`[⟨2, 1⟩]`) | `18^L` | `500 L ≥ 141 K` | **`71.94%`** (`71.8%` all-`K`) | **ZERO floor** (`D = -1 < 0`) | `0.2398 < 1` |
| **`v_2 = 2` (`[⟨1, 1⟩]`)** | **`6^L`** | **`1000 L ≥ 227 K`** | **`77.37%`** (`77.3%` all-`K`) | `x ≠ 1` (or `∃ c ≠ ⟨1,1⟩`) | **`0.3869 < 1`** |
| **`v_2 = 3` (`[⟨1, 2⟩]`)** | **`12^L`** | **`1000 L ≥ 164 K`** | **`83.68%`** (`83.6%` all-`K`) | **ZERO floor** (`C = 1 < 5 = D`) | **`0.5579 < 1`** |
| **`v_2 = 4` (`[⟨1, 3⟩]`)** | **`24^L`** | **`1000 L ≥ 128 K`** | **`87.24%`** (`87.2%` all-`K`) | **ZERO floor** (`C = 1 < 13 = D`) | **`0.6543 < 1`** |
| General `v_2 = f + 1` (`[⟨1, f⟩]`) | `(3 · 2^f)^L` | `L > (S - K) / (log₂ 3 + f) + O(log K)` | **`1 - 0.585 / (1.585 + f) → 100%`** | **ZERO floor** (`f ≥ 2`) | **`f / (1.585 + f) < 1`** |

#### Certified Strictly Non-Flat (`¬ FlatWord w`) Unrestricted Cardinality Witnesses (`wave24d_unrestricted_nonflat_witnesses`, Convergent AND Non-Convergent!)

| Signature `(K, S)` | Type | `v_2 = 2` (`77.37%` free) `L` / `≥ 2^m` | `v_2 = 3` (`83.68%` free) `L` / `≥ 2^m` | `v_2 = 4` (`87.24%` free) `L` / `≥ 2^m` |
|---|---|---:|---:|---:|
| `q_13 = (190,537, 301,994)` | Convergent | `43,128` / **`≥ 2^{68,328}`** | `31,098` / **`≥ 2^{49,260}`** | `24,316` / **`≥ 2^{38,508}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `45,269` / **`≥ 2^{71,723}`** | `32,642` / **`≥ 2^{51,708}`** | `25,523` / **`≥ 2^{40,423}`** |
| **`(1,000,000, 1,584,963)`** | **NON-CONVERGENT** | `226,306` / **`≥ 2^{358,656}`** | `163,180` / **`≥ 2^{258,602}`** | — |
| `q_21 + q_22 = (72,057,431,991, 114,208,327,604)` | Eliahou `< q_23` | `16,306,192,313` / **`≥ 2^{25,844,703,299}`** | — | — |
| `q_23 = (137,528,045,312, 217,976,794,617)` | Convergent | `31,121,824,525` / **`≥ 2^{49,326,924,779}`** | `22,440,611,118` / **`≥ 2^{35,567,527,068}`** | `17,546,217,519` / **`≥ 2^{27,810,096,747}`** |

*(Note: Every entry also carries the exact certified cardinality `W.card = Nat.choose (S - L * S(p) - 4) (K - L * K(p) - 3)` from `universal_unrestricted_periodic_large`, e.g. `≈ 2^{140.28B}` for `v_2 = 2` at `q_23`!)*

---

### 2.2 Pillar 3: Universal `O(log K)` Periodic-Subword Bans Across Convergent & Non-Convergent Signatures (`wave24d_ologk_periodic_nonflat_witnesses`)

| Signature `(K, S)` | Type | Block `p` | Sign / Floor | `L` (**Odd Steps**) | `B` | **Certified Strictly Non-Flat Words (`≥ 2^m`)** |
|---|---|---|---|---:|---:|---:|
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `v_2 = 2` `[⟨1, 1⟩]` | Contracting (`D = 1`) | `28` (**`28`**) | `1` | **`≥ 2^{33,957}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `(2, 3)` `block23` | **Expanding (`D = -1`, 0-floor)** | `15` (**`30`**) | `4` | **`≥ 2^{33,985}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `(5, 8)` `block58` | Contracting (`D = 13`) | `6` (**`30`**) | `1` | **`≥ 2^{33,979}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `(7, 11)` `block711` | **Expanding (`D = -139`, 0-floor)** | `5` (**`35`**) | `2` | **`≥ 2^{33,980}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `(12, 19)` `block1219` | **Expanding (`D = -7153`, 0-floor)** | `4` (**`48`**) | `2` | **`≥ 2^{33,977}`** |
| **`(200,000, 316,993)`** | **NON-CONVERGENT** | `(17, 27)` `block1727` | Contracting (`D = 5,077,565`) | `3` (**`51`**) | `1` | **`≥ 2^{33,976}`** |
| **`(1,000,000, 1,584,963)`** | **NON-CONVERGENT** | `(2, 3)` `block23` | **Expanding (`D = -1`, 0-floor)** | `17` (**`34`**) | `4` | **`≥ 2^{169,925}`** |
| **`(1,000,000, 1,584,963)`** | **NON-CONVERGENT** | `(7, 11)` `block711` | **Expanding (`D = -139`, 0-floor)** | `6` (**`42`**) | `2` | **`≥ 2^{169,919}`** |
| `q_13 = (190,537, 301,994)` | Convergent | `(2, 3)` `block23` | **Expanding (`D = -1`, 0-floor)** | `15` (**`30`**) | `4` | **`≥ 2^{32,376}`** |
| **`q_23 = (137.5B, 217.9B)`** | **Convergent** | **`(2, 3)` `block23`** | **Expanding (`D = -1`, 0-floor)** | **`28` (`56`)** | `6` | **`≥ 2^{23,369,453,297}`** |
| **`q_23 = (137.5B, 217.9B)`** | **Convergent** | **`(12, 19)` `block1219`** | **Expanding (`D = -7153`, 0-floor)** | **`6` (`72`)** | `2` | **`≥ 2^{23,369,453,285}`** |
| **`q_23 = (137.5B, 217.9B)`** | **Convergent** | **`(17, 27)` `block1727`** | Contracting (`D = 5,077,565`) | **`4` (`68`)** | `1` | **`≥ 2^{23,369,453,285}`** |
| **`q_23 = (137.5B, 217.9B)`** | **Convergent** | **`(41, 65)` `block4165`** | Contracting (`D = 4.205 × 10^{17}`) | **`3` (`123`)** | `1` | **`≥ 2^{23,369,453,276}`** |

*(The convergent-free Bresenham block scheduler `bresenhamBlocks24d a b` uses the unimodular basis `{(3, 5), (2, 3)}` (`a = 2 S_x - 3 K_x`, `b = 5 K_x - 3 S_x`) to achieve exact `B_0 = 1` upper discrepancy relative to `(K_x, S_x)` on EVERY `(K, S)` in `ℕ × ℕ`, replacing any nonempty subset of `[⟨1, 1⟩, ⟨2, 1⟩]` blocks with `[⟨3, 2⟩]` to guarantee `¬ FlatWord w` and cardinality `2^{a - 1}`!)*

---

## 3. Mandatory Wave 17F Tests 8–10, `3n - 1` Sign-Breaking & Honest Wall

- **Test 8 (Sign-Only Non-Vacuity on Convergent & Non-Convergent Signatures):**
  - `wave24d_unrestricted_nonflat_witnesses` (12 families across `v_2 = 2, 3, 4` on `q_13`, non-convergent `200,000` & `1,000,000`, `q_21 + q_22`, and `q_23`; every word explicitly proved `¬ FlatWord w`).
  - `wave24d_ologk_periodic_nonflat_witnesses` (13 families across expanding & contracting blocks on non-convergent `200,000` & `1,000,000`, `q_13`, and `q_23`; every word explicitly proved `¬ FlatWord w`).
- **Test 9 (`3n - 1` Sign-Breaking & Hypothesis-Deletion Countermodels):**
  - `wave24d_three_n_minus_one_sign_breaking`: formally certifies `3n - 1`'s `5`-cycle on `block23 = [⟨2, 1⟩]` (`D = -1, C = 5`, `(-1) · (-5) = 5`) and `17`-cycle on `block711 = [⟨4, 1⟩, ⟨3, 3⟩]` (`D = -139, C = 2363 = 17 · 139`, `(-139) · (-17) = 2363`), together with `∀ L, periodicResidue p (wordPow p L) = 0`. This proves expanding-block non-vanishing (`D(p) < 0 < C(p)`) **genuinely breaks `3n + 1` vs `3n - 1` sign symmetry**.
  - `wave24d_deletion_countermodels`: certifies strictly non-flat coprime `3n + 269` cycles when `L` is below threshold / `d = 1` is deleted:
    - `w₁ = [⟨3, 2⟩] ++ wordPow [⟨1, 1⟩] 2` (`K = 5, S = 9`, `DPath 269 395 w₁ 395`, `Nat.Coprime 395 269`),
    - `w₂ = [⟨1, 2⟩] ++ wordPow block23 2` (`K = 5, S = 9`, `DPath 269 761 w₂ 761`, `Nat.Coprime 761 269`).
- **Test 10 (Frozen `Collatz.iter` Anchoring):**
  - `wave24d_classes_anchored_to_frozen_iter` anchors all three Wave 24D classes across all cyclic rotations and all powers `r ≥ 1` directly to frozen `Collatz.iter`.
- **Honest Wall (`wave24d_honest_wall`):**
  1. **Aperiodic (`L = 0`) wall:** For every `G, Dp, Cp, K ≥ 1`, `¬ (G · (Dp · K + Cp) · 2^(B + 1) < 3^(0 · Kp))` — completely aperiodic words avoiding all `O(log K)` periodic subwords `p^L` and all `O(log K)` Christoffel subwords remain open.
  2. **Excess-halving budget wall for `p = [⟨1, f⟩]` (`f ≥ 1`):** Every nonempty valid `X'` enforces `f · L + 1 ≤ S - K` (capping `L ≤ (S - K - 1) / f`), while `2^f < 3 · 2^f` ensures the threshold excess-halving share `f / (log₂ 3 + f) < 1` remains strictly non-vacuous for all `f ≥ 1` (with shrinking excess-halving share `log₂ 3 / (log₂ 3 + f) → 0` as `f → ∞`).

---

## 4. Complete Public Theorem Inventory (36 Theorems, Standard Axioms Only)

| Section | Public Theorems |
|---|---|
| **Section 0: Unconditional Cycle Ratio** (1) | `nontrivial_cycle_ratio_bound_317_200` |
| **Section 1: Exact Periodic-Subword Elimination** (8) | `circuitOffset_wordPow`, `periodic_subword_exact_elim`, `periodic_subword_exact_elim_prefix`, `periodic_subword_cycle_equation`, `periodic_subword_cycle_dvd`, `periodic_subword_residue_ne_zero`, `rising_run_exact_elim`, `rising_run_cycle_dvd_and_pos` |
| **Section 2: Unrestricted `77.4%–87.2%+` Exclusions** (11) | `periodicResidue_unrestricted_bound`, `universal_unrestricted_block_no_cycle`, `universal_unrestricted_block_no_cycle_allK`, `universal_unrestricted_block_no_cycle_t13`, `universal_unrestricted_run_1f_no_cycle`, `universal_unrestricted_rising_run_no_cycle`, `universal_unrestricted_run_21_no_cycle`, `universal_unrestricted_run_31_no_cycle`, `universal_unrestricted_run_41_no_cycle`, `universal_unrestricted_run_11_no_cycle`, `universal_unrestricted_expanding_23_no_cycle` |
| **Section 3: Universal `O(log K)` Periodic-Block Bans** (5) | `periodicResidue_bounded_disc_bound`, `universal_bounded_disc_periodic_subword_no_cycle`, `universal_bounded_disc_periodic_subword_no_cycle_allK`, `universal_bounded_disc_periodic_subword_no_cycle_t13`, `universal_block_catalog_nonvanishing_and_ologk_bans` |
| **Section 4: Classes & Frozen `Collatz.iter`** (4) | `universal_unrestricted_periodic_class_no_cycle`, `universal_unrestricted_rising_run_class_no_cycle`, `universal_bounded_disc_periodic_class_no_cycle`, `wave24d_classes_anchored_to_frozen_iter` |
| **Section 5: Convergent & Non-Convergent Cardinality** (2) | `universal_unrestricted_periodic_large`, `universal_bounded_disc_periodic_large` |
| **Section 6: Tests 8–10, `3n - 1` & Honest Wall** (5) | `wave24d_unrestricted_nonflat_witnesses`, `wave24d_ologk_periodic_nonflat_witnesses`, `wave24d_three_n_minus_one_sign_breaking`, `wave24d_deletion_countermodels`, `wave24d_honest_wall` |
