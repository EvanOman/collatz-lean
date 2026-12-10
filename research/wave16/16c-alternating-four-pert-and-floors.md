# Wave 16C — Complete `r = 4` & `r = 5` Multi-Perturbation Exclusions, Linear `q ≤ 2` Exclusions (`r ≤ 512`), Exact `r = 6` Spectral Barrier, and T16 Full-Floor Upgrades (`86` at `2^71`, `135` at `2^100`)

## Summary

Wave 16C delivers four unconditional Lean 4 breakthroughs in `Collatz/Wave16/AlternatingFourPertAndFloorTable.lean`, verified alongside the standalone exact-arithmetic script `scripts/wave16_16c.py`:

1. **Smashing the `r = 4` Alternating Barrier (`four_perturbation_no_cycle`, All 16/16 Sign Classes):**
   Introduces the **`2^S`-dual negative-drop contraction** (`neg_defect_three_le_two`: every circuit with `defectZ [c] ≤ 0` obeys `3^{c.rise} ≤ 2^{c.rise + c.fall}`, so arbitrary negative-defect blocks contract with factor `1` on the `2^S`-dual side). This collapses the Method-B Perron eigenvalue on alternating `(-, +, -, +)` from `1.412 > 1` down to `lg(3/2) < 3/5 < 1`, unconditionally closing the final 2 of 16 sign classes (`four_perturbation_alternating_no_cycle`) and combining with Wave 16B's `four_perturbation_non_alternating_no_cycle` to prove **`four_perturbation_no_cycle`** (all 16/16 sign classes, all trivial block lengths, all rises and falls).

2. **Linear-in-`r` Positive-Defect Exclusions (`q ≤ 1` up to `r ≤ 1,292`; `q ≤ 2` up to `r ≤ 512`):**
   Because negative-defect blocks contract with factor `1` (`neg_segs_three_le_two`), the odd-step bound `K ≤ A(r) lg(cycleU w) + B(r)` grows **linearly** in `r` rather than exponentially like `(8/5)^r`:
   - `single_pos_defect_K_bound_linear` & **`single_pos_defect_no_cycle_le_1292`**: `K ≤ (5/3 + (12/5)(r - 1)) L + (2 + (19/5)(r - 1))`, closing all `r ≤ 1,292` perturbations with `≤ 1` positive defect (an **86×** upgrade over Wave 15C's `r ≤ 15`).
   - `two_pos_defect_K_bound` & **`two_pos_defect_no_cycle_le_512`**: `K ≤ (6r - 9/2) L + (11r - 9)`, unconditionally closing all `r ≤ 512` perturbations with `≤ 2` positive defects in arbitrary positions.

3. **Complete `r = 5` Multi-Perturbation Exclusion (`five_perturbation_no_cycle`, All 32/32 Sign Classes) & Exact `r = 6` Spectral Barrier:**
   Combining the sign-aware Method B+ defect bound (`neg_aware_methodB_defect_bound`, universal factor `3`) with the all-positive prefix Mode A bound (`methodA_pos_defect_bound`) into a single hybrid split-cut engine (`segWord_split_cut`), and solving the resulting 10-variable monotone max-linear contractions via Collatz–Wielandt integer weight certificates (`exists_max_ratio_10`), closes **all 4 remaining cyclic classes of `r = 5`**:
   - `(+, +, +, +, +)` (`five_perturbation_all_pos_no_cycle`): breaks the Method-A barrier `(4/3)^4 > 3` by splitting 4 Mode-A terms + 1 Mode-B term; weights `u_n = [5,5,5,5,5], u_k = [7,7,7,7,7]`, `ρ = 25/28`, `K ≤ 80 L + 560` (all-height!).
   - `(+, +, +, -, -)` (`five_perturbation_three_pos_adj_no_cycle`): weights `u_n = [24,20,29,43,43], u_k = [31,29,47,75,75]`, `ρ = 107/125`, `K ≤ 40 L + 200` (all-height!).
   - `(+, +, +, +, -)` (`five_perturbation_four_pos_no_cycle`): weights `u_n = [24,20,23,36,56], u_k = [37,28,42,68,109]`, `ρ = 105/109`, `K ≤ 148 L + 780` (all-height!).
   - `(+, +, -, +, -)` (`five_perturbation_two_one_pos_no_cycle`): weights `u_n = [10,16,25,16,25], u_k = [19,31,49,31,49]`, `ρ = 243/245`, `K ≤ (1355/2) L + 2710` (`24 A + B = 18,970 < 79,335`).
   - Together with the 16 `q ≤ 2` tuples closed by `two_pos_defect_no_cycle_le_512`, this yields **`five_perturbation_no_cycle` (ALL 32/32 sign classes of `r = 5`, 100% unconditional)**.
   - Exact spectral analysis of all 64 tuples of `r = 6` (`scripts/wave16_16c.py`) shows `47/64` tuples close (including all-positive `(+,+,+,+,+,+)` at `ρ ≈ 0.9271 < 1`), while the **first truly irreducible spectral barrier** of hybrid Mode A + Mode B+ occurs at `r = 6` alternating `(-, +, -, +, -, +)` (`q = 3` isolated positives, exact Perron eigenvalue `2 lg(3/2) ≈ 1.1699 > 1`, formalized in `six_perturbation_alternating_barrier`), alongside `+++-+-`, `++-++-`, and `+++++-` (`17/64` open tuples across 4 cyclic classes).

4. **T16 Full-Floor Upgrades (`t16_one_sided_floor_71` (`86`) & `t16_one_sided_floor_100` (`135`), Unbounded Height):**
   Upgrades T16's full-floor circuit ceilings from `80 → 86` above `2^71` and from `125 → 135` above `2^100`, while **simultaneously removing the `H ≤ 10^{80}` upper cap** (holding unconditionally for all `x ≥ 2^71` and all `x ≥ 2^100` to `∞`!):
   - `t16_one_sided_floor_71` (`≤ 86` circuits, all `x ≥ 2^71`): bridge `[2^71, 2^75)` via `one_sided_window_71` + `t16_budget`; window `[2^75, 2^700)` via `closes16 82 86 75` + `closes16_mono` + `budget16Le 86 700 (10^105)`; unbounded tail `[2^700, ∞)` via all-height Padé `two_log_power_bound_nine_of_two_le` + `t16_budget`.
   - `t16_one_sided_floor_100` (`≤ 135` circuits, all `x ≥ 2^100`): bridge `[2^100, 2^106)` via `one_sided_window_100` + `t16_budget`; window `[2^106, 2^1000)` via `closes16 82 135 106` + `closes16_mono` + `budget16Le 135 1000 (10^105)`; unbounded tail `[2^1000, ∞)` via all-height Padé `two_log_power_bound_nine_of_two_le` + `t16_budget`.

---

## Core Mechanism: `2^S`-Dual Negative-Drop Contraction

For any circuit `c = (k, l)`, the single-circuit defect is `defectZ [c] = 2 · 3^k - 2^k - 2^{k+l}`. Whenever `defectZ [c] ≤ 0`, since `2^k ≤ 3^k`, we immediately obtain
$$3^k \le 2^{k + l}.$$
Combined with `3^n ≤ 4^n = 2^{2n}` on trivial blocks `ones n`, any segment list `M` whose circuits all satisfy `defectZ [c] ≤ 0` obeys both `defectZ (segWord M) ≤ 0` and
$$3^{\mathrm{circuitOdds}(\mathrm{segWord}\,M)} \le 2^{\mathrm{circuitSteps}(\mathrm{segWord}\,M)}.$$
Thus on the `2^S`-dual side, negative-defect circuits drop from the defect sum **and** contribute factor `≤ 1` to the tail exponent of earlier positive circuits. Defining `segPosOdds segs` to sum `c.rise` strictly over segments with `0 < defectZ [c]`:
- `neg_aware_tail_bound`: `(3 : ℝ)^K(M) ≤ (2 : ℝ)^S(M) · (3/2)^{\mathrm{segPosOdds}(M)}`,
- `neg_aware_methodB_defect_bound`: `(defectZ (segWord M) : ℝ) ≤ 3 · (2 : ℝ)^S(M) · (3/2)^{\mathrm{segPosOdds}(M)}`.

For `q = 2` positive defects `(n_A, c_A)` and `(n_B, c_B)` separated by arbitrary negative blocks `M₁, M₂`:
- At Cut A, `c_A` uses the `3^K`-side (`2 · 3^K < 2 U D`) and `c_B` uses the `2^S`-dual side (`4^{-n_A} (3/2)^{k_B} U D`), yielding `k_A < 2 + L + (3/5) k_B`.
- Symmetrically at Cut B, `k_B < 2 + L + (3/5) k_A`.
- The `2 × 2` system contracts with `α = 3/5 < 1` (independent of `r`, `M₁`, `M₂`): `k_A + k_B < 5 L + 10` and `n_A, n_B < (5/4) L + 3/2`.
- At every negative cut `(n_i, c_i)`, all negative blocks contract with factor `1`, so ONLY `c_A` and `c_B` contribute, giving `n_i < 2 L + 3` and `k_i < 4 L + 8`, hence `n_i + k_i < 6 L + 11` per negative segment.
- Summing over all `r = |M₁| + |M₂| + 2` segments gives `K ≤ (6r - 9/2) L + (11r - 9)`, which closes `master_two_regime_contradiction` (`24 A + B < 79335`) for every `r ≤ 512` (`24(6·512 - 9/2) + (11·512 - 9) = 79,243 < 79,335`).

---

## Complete `r = 5` & `r = 6` Spectral Frontier Table

| Perturbation count `r` | Cyclic class | Multiplicity | `q` (`+` count) | Exact monotone `ρ` | Lean status / certified `K` bound |
|---:|---|---:|---:|---:|---|
| `r = 4` | All 6 classes (`16/16`) | 16 | 0–4 | `≤ 0.585` | **PROVED** (`four_perturbation_no_cycle`, 16/16) |
| `r = 5` | `-----`, `+----`, `++---`, `+-+--` | 16 | 0–2 | `≤ 0.585` | **PROVED** via `two_pos_defect_no_cycle_le_512` |
| `r = 5` | `+++++` | 1 | 5 | `0.7856` | **PROVED** (`K ≤ 80 L + 560`, all-height) |
| `r = 5` | `+++--` | 5 | 3 | `0.6008` | **PROVED** (`K ≤ 40 L + 200`, all-height) |
| `r = 5` | `++++-` | 5 | 4 | `0.8649` | **PROVED** (`K ≤ 148 L + 780`, all-height) |
| `r = 5` | `++-+-` | 5 | 3 | `0.9465` | **PROVED** (`K ≤ (1355/2) L + 2710`, two-regime) |
| **`r = 5` total** | **All 8 classes (`32/32`)** | **32** | **0–5** | **`< 1`** | **PROVED (`five_perturbation_no_cycle`, 32/32!)** |
| `r = 6` | 10 classes (`47/64`) | 47 | 0–4, 6 | `≤ 0.9465` | Closable (`++++++` has `ρ = 0.9271`) |
| `r = 6` | `+-+-+-` | 2 | 3 | `1.1699` | **OPEN — First spectral barrier** (`2 lg(3/2) > 1`) |
| `r = 6` | `+++-+-` | 6 | 4 | `1.2564` | OPEN (hybrid Mode A + Mode B+) |
| `r = 6` | `++-++-` | 3 | 4 | `1.4122` | OPEN (hybrid Mode A + Mode B+) |
| `r = 6` | `+++++-` | 6 | 5 | `1.1401` | OPEN (hybrid Mode A + Mode B+) |

Note on `r = 6` open classes: `+-+-+-` (`q = 3` isolated positives) is the exact analogue of `r = 4` alternating `+-+-` one level up — eliminating `q = 3` isolated positives requires a new mechanism beyond single-cut `3^K` / `2^S`-dual domination (e.g., multi-cut cancellation or 2-adic/3-adic coupling across positive circuits).

---

## Verification & Proof-Audit Metrics

- **Lean file:** `Collatz/Wave16/AlternatingFourPertAndFloorTable.lean`
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave16/AlternatingFourPertAndFloorTable.lean`
  - Exit status: `0` (zero errors, zero warnings)
  - Wall time: `45.45s` (`≤ 90s` target)
  - Peak RSS: `7,471,796 kB` (`7.13 GiB`, `≤ 8 GiB` target)
  - Public theorems: **24** (`segPosOdds_nil`, `segPosOdds_cons`, `segPosOdds_append`, `segPosOdds_eq_zero_of_nonpos`, `neg_defect_three_le_two`, `neg_segs_three_le_two`, `neg_aware_tail_bound`, `defect_pos_dual_ratio`, `single_pos_defect_K_bound_linear`, `single_pos_defect_no_cycle_le_1292`, `two_pos_defect_K_bound`, `two_pos_defect_no_cycle_le_512`, `four_perturbation_alternating_no_cycle`, `four_perturbation_no_cycle`, `neg_aware_methodB_defect_bound`, `methodA_pos_defect_bound`, `five_perturbation_all_pos_no_cycle`, `five_perturbation_three_pos_adj_no_cycle`, `five_perturbation_four_pos_no_cycle`, `five_perturbation_two_one_pos_no_cycle`, `five_perturbation_no_cycle`, `six_perturbation_alternating_barrier`, `t16_one_sided_floor_71`, `t16_one_sided_floor_100`).
  - Axiom audit: all 24 public theorems checked at EOF via `#print axioms`; every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`).
- **Python verification script:** `scripts/wave16_16c.py`
  - Command: `timeout 30 /usr/bin/time -v python3 scripts/wave16_16c.py`
  - Result: all 29 checks passed (27 exact, 2 float) in `0.66s`, peak RSS `12.8 MiB`.
