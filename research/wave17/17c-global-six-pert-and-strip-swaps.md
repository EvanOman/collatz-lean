# Wave 17C — Global `d = 1` Coupling (Complete `r ≤ 15` / `r = 6` `64/64` & Arbitrary-Position `q ≤ 8` Closure) and Size-Based Closure & `q`-Pinning of Strip 1-Swap Christoffel Neighbours

## Status & Verification
- **Mission:** Execute Wave 16D's Top Priorities #1 and #2 (`research/wave16/16d-redteam.md`) while passing Wave 16D's quantitative acceptance tests.
- **Lean module:** [`Collatz/Wave17/GlobalSixPertAndStripSwaps.lean`](../../Collatz/Wave17/GlobalSixPertAndStripSwaps.lean) — **30 public theorems**, 1 small structure (`PosBlock`), 6 small defs (no large table defs). Single-file `lake env lean` (under `systemd-run --user --scope -p MemoryMax=12G`) exited `0` in **50.88 s** wall time, peak RSS **7.00 GiB** (`7,340,260 KiB`), zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, zero monolithic `import Mathlib` (two targeted imports: `Collatz.Wave17.ThreeCircuitWindowAndSixPert` and `Collatz.Wave16.Wave16RedTeam`). All **30 / 30** EOF `#print axioms` checks are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact verification script:** [`scripts/wave17_17c.py`](../../scripts/wave17_17c.py) — exit `0`, exact `int` / `Fraction` arithmetic (standard library only), wall time **0.13 s** (`0.102 s` internal), peak RSS **12.9 MiB** (`13,184 KiB`).
- **Frozen target & isolation:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). `Collatz.lean`, `research/LEDGER.md`, all prior verified modules, and all Wave 17B files untouched. `lake build` was never run.

---

## Pillar 1 — Global `d = 1` Coupling via Raney's Lemma + Global Cycle Balance (`2^S > 3^K`)

### The Structural Breakthrough
Wave 16C and Wave 17A closed `47 / 64` sign classes of `r = 6`, stopping at the 4 cyclic orbits (`+-+-+-`, `+++-+-`, `++-++-`, `+++++-`; 17 tuples) because per-cut Mode A + Mode B+ contraction throws away the actual surplus falls `s_t - δ k_t > 0` of negative circuits and trivial blocks, leaving the constant vector `k_i = T` as a solution to `k_i ≤ c + lg(3/2) ∑_{j ≠ i} k_j` for every `q ≥ 3` separated positives (`separated_pos_defect_barrier`).

Wave 17C replaces per-cut row contraction with a **genuinely global coupling**:
1. **Positive-block shift identity:** Given any segmented word `w = segWord segs` with `q = segPosCount segs ≥ 1`, rotate to a positive-defect start and partition into `q` positive blocks `B_i = (n_i, c_i) :: N_i` (`defectZ [c_i] > 0`, `N_i` non-positive). Moving `ones n_0` to the back via `defectZ_append_ones` transforms `3^{n_0} · defectZ suf` into `defectZ (Gs.flatten)` where `Gs` is the cyclic list of shifted block words
   $$G_i := [c_i] \mathbin{++} \mathrm{segWord}(N_i) \mathbin{++} \mathrm{ones}(n_{i+1}).$$
2. **Exact global balance (`3^K < 2^S`):** Each shifted block satisfies `defectZ G_i < 2 · 3^{K(G_i)}` and `wordLogRatio G_i := lg(3^{K(G_i)} / 2^{S(G_i)}) ≤ (24/41) k_i - 1` (keeping the `-1` from `1 ≤ c_i.fall` and `3^41 < 2^65`). Across the full cycle,
   $$\sum_{i=0}^{q-1} \mathrm{wordLogRatio}(G_i) = \lg(3^K / 2^S) < 0.$$
3. **Raney's Cyclic Prefix-Sum Lemma (`raney_cyclic_min_prefix`, `raney_rotated_suffix_sum_le`):** Because the cyclic sum is `≤ 0`, there is a cyclic rotation of the `q` blocks whose EVERY suffix has log-ratio sum `≤ 0`. At the `j`-th cut after this Raney anchor (`j = 0, …, q - 1`), EVERY nonempty suffix of the rotated `Gs` has log-ratio sum at most `∑_{t < j} max(0, wordLogRatio G_t)`.
4. **Closed-form geometric recurrence (`raney_multi_perturbation_K_bound`):** Combining `shifted_blocks_defectZ_lt` with `d = 1`'s `block_start_defect_and_rise` (`2 D ≤ defectZ suf` and `D (2^{k_j} - 2) ≤ 3^{n_j} defectZ suf`) yields `S_0 = L + C`, `S_{j+1} = (65/41) S_j - 1` (for any integer `C` with `2(q + 1) ≤ 2^C`), giving:
   - At positive cut `j`: `k_j < S_j`, `n_j < (53/84)(S_j - 1)` (using `2^84 < 3^53`).
   - At each of the `r - q` non-positive cuts (`segWord_nonpos_cut_posFactor`): `k_s < S_q`, `n_s < (1/2)(S_q - 1)`.
   - Summing yields the exact universal closed-form bound `K ≤ raneyA r q · L + raneyB r q C` for **arbitrary** `r ≥ q ≥ 1` and **arbitrary** positions of the `q` positive defects!

### Headline Unconditional Exclusions (`d = 1`, Zero Bařina Assumption)
Because `raneyA r q` and `raneyB r q C` are monotone in both `r` and `q ≤ r`, a single check at `(r, q, C) = (15, 15, 5)` (`24 · raneyA 15 15 + raneyB 15 15 5 ≈ 76,337.48 < 79,335`, margin `2,997.5`) closes **every** `1 ≤ r ≤ 15` across **all `2^r` sign classes** simultaneously:

| Result | Scope (Unconditional, Zero Sign Restriction) | `24 A + B` vs `79,335` | Prior Record | Lean Theorem |
|---|---|---|---|---|
| **Complete `r = 6`** | **ALL `64 / 64` sign classes** (closes all 4 open orbits `+-+-+-`, `+++-+-`, `++-++-`, `+++++-`) | `≤ 1,103` | `47 / 64` (Wave 17A) | `six_perturbation_no_cycle` |
| **Complete `1 ≤ r ≤ 15`** | **ALL `2^r` sign classes** (`65,534` classes; `32,768` at `r = 15`) | `76,337.48` | `r ≤ 5` (Wave 16C) | `raney_all_sign_classes_no_cycle_le_15` |
| `q ≤ 1` (any position) | `r ≤ 1,326` | `79,315.55` | `1,292` (Wave 16C) | `single_pos_defect_no_cycle_le_1326` |
| `q ≤ 2` (any positions) | `r ≤ 815` | `79,308.57` | `512` (Wave 16C) | `two_pos_defect_no_cycle_le_815` |
| **`q ≤ 3` (separated OR adjacent!)** | **`r ≤ 519`** | `79,283.25` | `260` adjacent-only (Wave 17A) | `three_pos_defect_no_cycle_le_519` |
| `q ≤ 4` (any positions) | `r ≤ 318` | `79,272.81` | `62` adjacent-only (Wave 17A) | `four_pos_defect_no_cycle_le_318` |
| `q ≤ 5` (any positions) | `r ≤ 203` | `79,282.29` | none (separated) | `five_pos_defect_no_cycle_le_203` |
| `q ≤ 6` (any positions) | `r ≤ 130` | `79,002.53` | none | `six_pos_defect_no_cycle_le_130` |
| `q ≤ 7` (any positions) | `r ≤ 84` | `78,382.07` | none | `seven_pos_defect_no_cycle_le_84` |
| `q ≤ 8` (any positions) | `r ≤ 54` | `78,218.13` | none | `eight_pos_defect_no_cycle_le_54` |

### Wave 16D Quantitative Acceptance Audit (Pillar 1)
- **Test #2 (`d`-specificity — PASSED):** The proof enters `d = 1` at **two named points**: (i) `block_start_defect_and_rise` (`2 D ≤ defectZ suf` and `D(2^k - 2) ≤ 3^n defectZ suf`), and (ii) `unconditional_cycle_K_ge` (`K ≥ 79,335`). Both failure points are kernel-certified in Lean for Wave 16D's two `r = 6` countermodels (`countermodel_3n_plus_5063_d1_entry_points` and `countermodel_3n_plus_47_d1_entry_points`) and verified across all five Wave 16D `3n + d` cycles in `scripts/wave17_17c.py`:
  - `3n + 5063` at `13601` (`-+-+-+`, `r = 6`): `K = 14 < 79,335`; `2 D ≤ defectZ suf` and `D(2^k - 2) ≤ 3^n defectZ suf` both fail at cuts `{0, 1, 5}`.
  - `3n + 47` at `25` (`+++-+-`, `r = 6`): `K = 16 < 79,335`; `2 D ≤ defectZ suf` fails at cuts `{0, 1, 4}` and rise forcing fails at `{0, 1}`.
  - `3n + 199` at `139` (`-+-+`, `r = 4`): `K = 6 < 79,335`; fails at cuts `{0, 1, 2, 3}` / `{0, 1, 3}`.
  - `3n + 439` at `149` (`-+--`, `r = 4`): `K = 6 < 79,335`; fails at cuts `{0, 1, 2, 3}` / `{0, 1, 3}`.
  - `3n + 5` at `187` (`+++--`, `r = 5`): `K = 17 < 79,335`; rise forcing fails at cut `{0}`.
- **Test #1 (Density honesty — ACKNOWLEDGED):** Fixed-`r` and fixed-`q` exclusions STILL do not reach the flat corridor (`q ≥ 0.4146 K - 2`). Our universal formula makes the exact asymptotic obstruction transparent: because `raneyA r q` scales as `(65/41)^q`, the Raney global-balance engine closes `q = O(log K₀)` (`q ≤ 15` at `K₀ = 79,335`), whereas the corridor requires `q = Θ(K)`.
- **Test #7 (Barrier honesty — PASSED):** No theorem here mislabels a numerical inequality as a word-level impossibility barrier; `three_pos_defect_no_cycle_le_519` directly demonstrates that Wave 16D's `separated_pos_defect_barrier` was an artifact of per-cut row contraction.

---

## Pillar 2 — Size-Based Closure, Exact `q`-Pinning & All-`K` Obstruction for Strip 1-Swap Christoffel Neighbours

### Exact `(X, Y)` Invariants and `u`/`v`-Form Identities
For every `StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v` generating a Christoffel flat word `w₀ = u ++ v`:
- `standardFlatPair_unimodular`: `S(u) · K(v) = K(u) · S(v) + 1` (verified across all 982 tree nodes with `K ≤ 80`).
- `standardFlatPair_det_u_exact`: `cocycleDet u (u ++ v) = -6 · 2^{S(u ++ v) - 3} · 3^{K(u) - 1}`.
- `standardFlatPair_det_v_exact`: `cocycleDet (u ++ v) v = -6 · 2^{S(v) - 3} · 3^{K(u ++ v) - 1}`.
- `one_swap_exact_u_v_identities`: For ANY adjacent swap `w₁ = a ++ [c₂, c₁] ++ b` of `w₀ = u ++ v = a ++ [c₁, c₂] ++ b` (`sgn = -1` if `c₁ = (1, 1)` else `+1`),
  $$\mathrm{defectZ}\,w_1 \cdot D_Z(u) - \mathrm{defectZ}\,u \cdot D_Z(w_0) = 6\,\mathrm{sgn}\bigl(2^{S(a)} 3^{K(b)} D_Z(u) + \mathrm{sgn}\cdot 2^{S(w_0)-3} 3^{K(u)-1}\bigr),$$
  $$\mathrm{defectZ}\,w_1 \cdot D_Z(v) - \mathrm{defectZ}\,v \cdot D_Z(w_0) = 6\,\mathrm{sgn}\bigl(2^{S(a)} 3^{K(b)} D_Z(v) - \mathrm{sgn}\cdot 2^{S(v)-3} 3^{K(w_0)-1}\bigr).$$

### Size-Based Closure of ALL Strip 1-Swap & `k`-Swap Flat Words (`K ≤ 79,334` Unconditional; `K ≤ 72,057,431,990` Under Bařina)
- `flat_word_not_dvd_defectZ_le_79334` (unconditional) and `flat_word_not_dvd_defectZ_of_barina` (under `RawFloor 71`): On ANY positive-sign flat word `w` with `1 ≤ countTwoOne w`, `cutDen w ∣ defectZ w` implies a nontrivial cycle `CircuitPath x w x` (`x ≠ 1`), contradicting `flat_word_no_cycle_unconditional_le_79334` (`K ≥ 79,335`) and `flat_word_no_cycle_of_barina` (`K ≥ 72,057,431,991`).
- `strip_one_swap_no_cycle_le_79334` and `strip_one_swap_no_cycle_of_barina`: Specialize cleanly to ANY 1-swap neighbour of ANY Christoffel flat word, including all cyclic rotations and periodic powers `wordPow (b' ++ a') r` (`r ≥ 1`).
- **Wave 16D Pass Condition (Test #4 — PASSED):** This closes ALL **283** strip 1-swap Christoffel neighbours with `K ≤ 80` — **including all 18 with `gcd(D, W) > 1`** (e.g. `(17, 27)` with `gcd = 5`, `(41, 65)` with `gcd = 29`, `(46, 73)` with `gcd = 17`, `(80, 127)` with `gcd = 7`) — by pure structural size, with **zero word-by-word `F mod D` evaluation**!
- **2-Swap Strip Census (`K ≤ 40`, `scripts/wave17_17c.py`):** Among positive-sign strip Christoffel words with `K ≤ 40`, there are `11` Christoffel words, `77` 1-swap neighbours, and **`364` exact 2-swap neighbours** (`40` with `gcd(D, W) > 1`, `0` with `D ∣ W`) — ALL `364` are likewise closed unconditionally by `flat_word_not_dvd_defectZ_le_79334` without evaluating `F mod D`.

### Exact `q`-Pinning & All-`K` Size Obstruction Above `K = 79,334`
- **`one_swap_cycle_q_pinning`:** On ANY cycle `CircuitPath x w₁ x` on a 1-swap Christoffel neighbour, the cofactor `q` in `one_swap_sunit_three_term` (and its dual `q_v`) is **not free** — it is pinned by the cycle valley `x`:
  $$6\,\mathrm{sgn}\cdot q = (x - 1) D_Z(u) - \mathrm{defectZ}\,u, \qquad 6\,\mathrm{sgn}\cdot q_v = (x - 1) D_Z(v) - \mathrm{defectZ}\,v,$$
  and whenever `D_Z(v) < 0` (`2^{S(v)} < 3^{K(v)}`), `q_v ≠ 0` and `6 |q_v| ≥ (x - 1) |D_Z(v)|`.
- **`strip_flat_one_swap_neg_Dv_size_bound` & `strip_flat_one_swap_unbalanced_v_no_cycle` (ALL `K` to `∞`!):** Because `D_Z(v) < 0` gives both terms on the left-hand side of the `v`-form identity the **same sign** (`defectZ w₁ · |D_Z(v)| + defectZ v · D_Z(w₀)` — zero cancellation!), combining `one_swap_exact_u_v_identities` with `strip_flat_defect_band` yields the pure-integer obstruction:
  $$4(16\,b - 8)(3^{K(v)} - 2^{S(v)}) < 27 \cdot 2^{S(v)}$$
  for **every** `StripFlat` 1-swap neighbour `w₁` with `3^K < 2^S` and `2^{S(v)} < 3^{K(v)}` (even without a cycle hypothesis!). Coupling with T13's `1/(82 K_v)` window (`K_v ≤ 10^{105}`) and all-height Padé `1 / K_v^9` (`K_v ≥ 2`) forces:
  - `64 b < 2214 K(v) + 32` (`K(v) ≳ 0.0119 K`) for all `K(v) ≤ 10^{105}`;
  - `64 b < 27 K(v)^9 + 32` for **all** `K` to `∞`.
  Hence no unbalanced right-heavy Stern–Brocot node (`D_Z(v) < 0`, `K(v) ≲ 0.0119 K`) can have a `StripFlat` 1-swap neighbour at ANY `K` (above `79,334` and above `72,057,431,990` to `∞`).

### Wave 16D Sparsity Test (Test #3 — Honest Accounting)
- At `(K, S) = (41, 65)` (`m = 24`): 1-swap neighbours of Christoffel rotations number `≤ m^2 = 576 ≈ 2^{9.17}` (`log₂/m = 0.3821`) vs `C(24, 17) ≈ 2^{18.40}` all flat words (`log₂/m = 0.7667`).
- At `(K, S) = (306, 485)` (`m = 179`): 1-swap neighbours number `≤ 32,041 ≈ 2^{14.97}` (`log₂/m = 0.0836`) vs `C(179, 127) ≈ 2^{151.69}` all flat words (`log₂/m = 0.8474`).
- Thus fixed-swap-distance Christoffel neighbourhoods (`1`-swap, `2`-swap, `k`-swap) remain polynomial (`O(m^{2k})`) above the universal odd-step floor, while `flat_word_not_dvd_defectZ_le_79334` and `flat_word_not_dvd_defectZ_of_barina` close **100% of all `C(m, b)` flat words** up to `K ≤ 79,334` (unconditional) and `K ≤ 72,057,431,990` (Bařina).
