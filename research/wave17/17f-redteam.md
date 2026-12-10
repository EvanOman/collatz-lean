# Wave 17F (Red-Team Wave 17, `17A`–`17E`): Silent Multi-Swap Bounds, the Logarithmic Raney Ceiling, the Corridor-Shard Scaling Wall, `5n + 1` Escape Analogues & the Wave 18 Elimination Filter

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it. **No theorem of Wave 17 was found unsound or drifted from the frozen statement.** The findings are about reach: three "no-cycle" theorems of 17C/17E exclude only words that the sign test already excludes, one engine has a logarithmic ceiling, one engine has a measured cost wall, and the structural escape theorems of 17E hold verbatim for `5n + 1`.
- **Audited modules:** 17A `ThreeCircuitWindowAndSixPert`, 17B `SeventyTwoCore` + `SeventyTwoShards/Shard00..54` + `SeventyTwoExcluded`, 17C `GlobalSixPertAndStripSwaps`, 17D `DropFloorCore` + `DropFloorShards/Shard0..7` + `OddFloor190537AndSeventyThree`, 17E `MultiSwapCorridorAndEscapeDensity`.
- **Lean module:** [`Collatz/Wave17/Wave17RedTeam.lean`](../../Collatz/Wave17/Wave17RedTeam.lean) — **62 public theorems**, 27 private lemmas/defs, 10 small defs (1,597 lines). Single-file `lake env lean` under `systemd-run --user --scope -p MemoryMax=12G`: exit 0 in **17.3 s** wall, peak RSS **6.93 GiB** (import mapping), zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, no `import Mathlib` (one targeted import). All 62 public theorems have an EOF `#print axioms`, each a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact script:** [`scripts/wave17_17f.py`](../../scripts/wave17_17f.py) — exit 0 under `timeout 30`, **63,852 checks / 965,764 exact evaluations** in 1.7 s, peak RSS 27 MiB, `int` / `Fraction` only, standard library only.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three owned files were written. `lake build` was never run. The module is **not** registered in `Collatz.lean` (off-limits to this wave); registration is an integration step, and `scripts/ci_audit.py` reports exactly that until it is done.
- **Evidence classes used below.** *Lean*: kernel-checked in the module above. *Script*: exact arithmetic in the script above. *Measured*: counts produced by a C generalisation of `scripts/wave17_17d.c` run outside the repository; these are computational evidence only, transcribed into the script as a table.

## Headline findings
1. **The "unbalanced `v`" exclusions of 17C and 17E exclude nothing that the sign test does not.** On every positive-sign `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`, unimodularity `S(u)K(v) = K(u)S(v) + 1` alone gives `K·(3^{K(v)} − 2^{S(v)}) < 2^{S(v)}` (`christoffel_neg_v_gap_lt`). With `12b < 5K` this yields the first conclusion of `wide_band_multi_swap_neg_Dv_size_bound` and `strip_flat_multi_swap_neg_Dv_size_bound` **strictly, for every `t`, with `BandFlat` / `StripFlat` / `BandSwapPrefixes` deleted** (`multi_swap_size_bounds_hold_unconditionally`). With T13 and Padé it gives `K < 82·K(v)` and `K < K(v)^9`, hence `64b < 2214·K(v)` and `64b < 27·K(v)^9` (`christoffel_twoOne_lt_balance`). So the hypothesis `hunbal` of `strip_flat_multi_swap_unbalanced_v_no_cycle` (17E) and of `strip_flat_one_swap_unbalanced_v_no_cycle` (17C) is unsatisfiable on positive-sign pairs (`multi_swap_unbalanced_v_hypotheses_unsatisfiable`, `one_swap_unbalanced_v_hypotheses_unsatisfiable`); every word in the "excluded" class has `2^S ≤ 3^K` (`multi_swap_unbalanced_v_class_has_nonpositive_sign`). The symmetric `u`-side theorem uses the cycle hypothesis only through its sign as well (`one_swap_unbalanced_u_class_has_nonpositive_sign`).
2. **17E's `2^(0.2905 m)` coverage figure counts words the bound does not constrain.** The words are real; the bound on them is implied by unimodularity. On the convergent pairs `q_3 … q_27` the exact quantity `64b·(3^{K(v)}/2^{S(v)} − 1)` never exceeds `18.23` against the threshold `27`, and `64b / (2214·K(v)) ≤ 0.2815` (script). The pairs at `q_5`, `q_13`, `q_19`, `q_21` are kernel-checked members of the silent class (`convergent_pairs_are_silent`).
3. **The Raney all-sign engine has a logarithmic ceiling.** The criterion `L·A(r,r) + B(r,r,C) < K₀` forces `(65/41)^r < K₀ + 1`, so `r ≤ 2·log₂(K₀ + 1) + 1` (`raney_logarithmic_r_ceiling`, `raney_r_ceiling_nat`). Exact ceilings: **`r = 17` at `K₀ = 190,537`** and **`r = 43` at `K₀ = 72,057,431,991`** (`raney_ceiling_190537_exact`, `raney_fails_above_17_at_190537`, `raney_ceiling_barina_exact`, `raney_fails_above_43_at_barina`). Every admissible `r` is below the number of positive-defect segments of every flat corridor word with `K ≥ K₀` (`raney_admissible_r_blind_to_flat_corridor`): the engine needs `q ≥ 0.4146·K₀ ≈ 79,001` and delivers `17`.
4. **Corridor shards hit a cost wall at `m = 76`, and `q_21` enters at `m = 74`.** The 17D budget gate that pins `m = 73` to the single pair `q_19` holds with six trailing circuits and fails with seven (`corridor_shard_scaling_wall`). `q_21 = (6,586,818,670, 10,439,860,591)` has linear form in `(5698, 5699)/2^49` against `(59584, 59585)/2^49` for `q_19` (`logGap_q21_enclosure`, `logGap_q19_enclosure`), so its valley window is `10.5×` wider. Measured corridor cost in 17B units: `2.15e7` (`m = 72`), `1.68e8` (73), `4.57e8` (74), `1.44e9` (75), `8.08e9` (76), `1.34e10` (77).
5. **The three structural escape theorems of 17E are theorems about `(d + 2)n + 1` for every odd `d`.** The 2-adic expanding-tail obstruction, "infinitely many positive-defect circuits" and "not eventually periodic" are proved once, generically (`no_expanding_periodic_tail_ctl`, `unbounded_valleys_inf_pos_defect_ctl`, `unbounded_valleys_not_eventually_periodic_ctl`); the 17E statements are the `d = 1` instance (`escape_structure_from_generic`); they hold for `5n + 1`, which has a nontrivial cycle at `13` (`five_n_plus_one_escape_analogs`). The only `3n + 1`-specific ingredient of 17E Pillar 2 is `raw_floor_6174023680` (`three_n_plus_one_specific_ingredient`).
6. **The 2-adic obstruction passes the `3n − 1` control test only because of an offset sign.** The cycles of `3n − 1` at `5` and `17` are expanding periodic circuit tails (`2^3 < 3^2`, `2^11 < 3^7`); in valley coordinates the cycle at `5` is the constant solution of `2^3·x' + 5 = 3^2·x` (`three_n_minus_one_expanding_periodic_tail`).
7. **Both flagships are anchored and non-vacuous.** A positive periodic point of `Collatz.iter` either reaches `1` or has at least `73` circuits, `K ≥ 190,537`, period `≥ 492,221` and never drops below `6,174,023,680` (`seventy_two_anchored_to_frozen_iter`); the trivial cycle satisfies the hypotheses of `seventy_two_circuits_excluded` at every length `1 … 72` (`flagship_hypotheses_nonvacuous`).

---

## Soundness audit of Wave 17

Static audit (script, Strike 1a): no `sorry` / `admit` / `native_decide` / custom `axiom` / `import Mathlib` in any of the 70 files; every public theorem of every assembly module has an EOF `#print axioms`; no module defines `step`, `iter` or `Conjecture` in namespace `Collatz`.

| Module | Files / lines / public thms | Flagships audited | Verdict | Exact reach / failure boundary (this wave) |
|---|---|---|---|---|
| 17A | 1 / 2,901 / 43 | `t17_one_sided_floor_71`, `t17_one_sided_floor_100`, `six_perturbation_47_of_64_no_cycle`, `one_swap_*_family_no_cycle` | sound | `r = 6` superseded by 17C's `six_perturbation_no_cycle`; every fixed `r` is blind to the corridor: `raney_admissible_r_blind_to_flat_corridor` |
| 17B | 57 / 16,411 / 5 | `seventy_two_circuits_excluded`, `min_nontrivial_cycle_circuits_ge_73`, `collatz_no_nontrivial_cycle_le_72_circuits` | sound, anchored, non-vacuous | `trivial_cycle_satisfies_flagship_hypotheses`, `flagship_hypotheses_nonvacuous`, `seventy_two_anchored_to_frozen_iter`; next step costs `7.8×`: `corridor_shard_scaling_wall` + measured table |
| 17C | 1 / 2,668 / 30 | `raney_all_sign_classes_no_cycle_le_15`, `six_perturbation_no_cycle`, `strip_flat_one_swap_unbalanced_v_no_cycle`, `one_swap_cycle_q_pinning` | sound; one flagship has an empty positive-sign class | Raney ceiling: `raney_logarithmic_r_ceiling`; `one_swap_unbalanced_v_hypotheses_unsatisfiable` |
| 17D | 10 / 2,836 / 30 | `raw_floor_6174023680`, `universal_min_valley_ge_6174023680`, `unconditional_min_odds_ge_190537`, `raney_all_sign_classes_no_cycle_le_17`, `seventy_three_exponents_pinned`, `seventy_three_low_valley` | sound, anchored | `raw_floor_frozen_form`, `conjecture_iff_above_floor`; exact ceiling `r = 17`: `raney_fails_above_17_at_190537`; `m = 73` pinning does not extend to `m = 74`: `corridor_shard_scaling_wall` |
| 17E | 1 / 2,388 / 30 | `wide_band_multi_swap_neg_Dv_size_bound`, `strip_flat_multi_swap_unbalanced_v_no_cycle`, `strip_flat_one_swap_unbalanced_u_no_cycle`, `no_orbit_with_expanding_periodic_circuit_tail`, `escaping_orbit_not_eventually_periodic`, `escaping_orbit_inf_pos_defect` | sound; Pillar 1 `v`-side bounds are implied by unimodularity; Pillar 2 structure is map-general | `band_flat_multi_swap_silent_on_convergents`, `multi_swap_unbalanced_v_class_has_nonpositive_sign`, `one_swap_unbalanced_u_class_has_nonpositive_sign`, `five_n_plus_one_escape_analogs`, `escape_structure_from_generic` |

Hygiene findings (none affects soundness):
- **Private-name hooks.** 17D reaches 14 private declarations of Waves 5–17C through `Lean.mkPrivateNameCore` (`g9%`, `p17c%`, … elaborators). Everything is kernel-checked, but a rename in any of those waves breaks 17D at compile time, and the dependency is invisible to `import` graphs.
- **Name shadow.** `SeventyTwoCore.lean` defines a namespaced `step` for the corridor checker. No flagship statement mentions it; the flagships are stated with `Collatz.iter` (`frozen_definitions_pinned` pins the three frozen definitions used here).
- **Report drift.** The 17D report quotes the `r = 17` Raney value as `183,461`. The value of the Lean expression `24·raneySD_A 17 17 + raneySD_B 17 17 6` is `183,011.08` (script; `raney_ceiling_190537_exact` proves `< 190537`). The theorem is unaffected.
- **A counting charge with slack 52.** 17D's `2^84` charge `m·84 + 61·6517495 < 397573379` holds at `m = 73` with slack exactly `52` and fails at `m = 74` (`corridor_shard_scaling_wall`, fourth conjunct). Any reuse at `m = 74` needs a new constant; `E = 6307673` works through `m = 77` (script).

---

## Strike 1 — 72 circuits, the raw floor, and the corridor-shard scaling wall

**Anchoring and non-vacuity (Lean).**
- `frozen_definitions_pinned`: `Collatz.step n = if n % 2 = 0 then n / 2 else 3 * n + 1`, `Collatz.iter` by recursion on it, `Collatz.Conjecture ↔ ∀ n, 0 < n → ∃ k, Collatz.iter k n = 1` — all by `rfl`.
- `trivial_cycle_satisfies_flagship_hypotheses`: `CircuitPath 1 [⟨1, 1⟩] 1`, nonempty, length `≤ 72`, `circuitTicks = 3`, `Collatz.iter 3 1 = 1`. `flagship_hypotheses_nonvacuous`: the same at every length `m ≥ 1`.
- `raw_floor_frozen_form`: `∀ n, 0 < n → n < 6174023680 → ∃ k, Collatz.iter k n = 1`. `conjecture_iff_above_floor`: the conjecture is equivalent to convergence of every `n ≥ 6174023680`. `non_convergent_orbit_ge_floor`: an orbit that never reaches `1` never drops below the floor.
- `seventy_two_anchored_to_frozen_iter` and `frozen_short_period_reaches_one`: every positive periodic point with period below `492,221` reaches `1`. The period bound uses `pos_sign_ratio` (`3^K < 2^S → 19K < 12S`).

**What the two flagships do not say.** They constrain cycles only. `conjecture_iff_above_floor` shows the floor is a statement about finitely many starting values; nothing in 17B/17D bears on unbounded orbits.

**Entry of `q_21` (Lean + script).** The 17B/17D chain bounds the odd steps of a tail of `k` circuits by `13200 + (384768080 + effectiveRiseBudget (k − 62) 225089410)`.

| tail `k` | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 |
|---|---|---|---|---|---|---|---|---|
| budget | 2.38e9 | 3.73e9 | 5.83e9 | 9.12e9 | 1.43e10 | 2.23e10 | 3.49e10 | 5.46e10 |
| vs `K_21 = 6.59e9` | below | below | below | **above** | above | above | above | above |

`tail_budget_table` proves the ten values `k = 66 … 75` in the kernel; they grow by `×1.5625–1.5675` per circuit. The gate `budget(68) < K_21 ≤ budget(69)` is the first conjunct of `corridor_shard_scaling_wall`. Consequence: at `m = 73` (prefix 5 + tail 68) the exponents are pinned to `q_19`; at `m = 74` the pair `q_21` survives the budget and must be scanned separately.

**Why `q_21` is expensive (Lean).** `q21_uniform_floor_bound`: on a closed path with the exponents of `q_21`, a uniform valley floor `N` is only constrained by `5698·N < 2^49·m`. `corridor_shard_scaling_wall`, third conjunct: `2^42·logGap(q_21) < 74` (a floor of `2^42` is not excluded at `m = 74`) while `73 < 2^40·logGap(q_19)` (a floor of `2^40` is already excluded at `m = 73`).

**Valley profiles (script).** `caps` = allowed number of valleys below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`.

| `m` | `q_19` caps | `q_19` valley ceiling | `q_21` caps (model) | `q_21` corridor |
|---|---|---|---|---|
| 72 | 1,2,3,4,5,6,10 | `2^35` | — | — |
| 73 | 2,3,4,5,6,7,11 | `2^36` | 0,0,0,0,1,2,5 | excluded |
| 74 | 3,4,5,6,7,8,12 | `2^36` | 0,0,0,1,2,3,6 | `[2^36, 2^38)` |
| 75 | 4,5,6,7,8,9,13 | `2^36` | 0,0,1,2,3,4,7 | `[2^35, 2^42)` |
| 76 | 5,6,7,8,9,10,14 | `2^38` | 0,1,2,3,4,5,8 | `[2^34, 2^42)` |
| 77 | 6,7,8,9,10,11,15 | `2^38` | 1,2,3,4,5,6,9 | `[X₀, 2^42)` |

The `q_19` ceiling stays at `2^36` through `m = 75` by a margin of `0.1%` (`59524 < 59584.6` in units of `2^-49`) and jumps to `2^38` at `m = 76`.

**Measured cost (measured; transcribed into the script).** One unit is one node or one solo step of the 17B corridor checker. CPU-hours use the 17B rate (`2,211 s` for `21,620,606` units).

| pair | `m` | min valley in | tree nodes | solo steps | cost units | ratio | CPU-h |
|---|---|---|---|---|---|---|---|
| `q_19` | 72 | `[5e9, 2^35)` | 13,789,469 | 15,469,749 | 21,524,343 | — | 0.6 |
| `q_19` | 73 | `[X₀, 2^36)` | 99,861,999 | 135,410,869 | **167,567,433** | ×7.79 | 4.8 |
| `q_19` | 74 | `[X₀, 2^36)` | 247,948,696 | 415,111,431 | 455,504,411 | ×2.72 | 12.9 |
| `q_19` | 75 | `[X₀, 2^36)` | 481,470,548 | 989,293,238 | 976,117,167 | ×2.14 | 27.7 |
| `q_19` | 76 | `[X₀, 2^38)` | 2,763,848,026 | 7,384,235,957 | 6,455,966,004 | ×6.61 | 183.4 |
| `q_19` | 77 | `[X₀, 2^38)` | 3,415,904,142 | 11,478,238,170 | 9,155,023,227 | ×1.42 | 260.1 |
| `q_21` | 74 | `[2^36, 2^38)` | 566,209 | 981,438 | 1,056,928 | — | 0.03 |
| `q_21` | 75 | `[2^35, 2^42)` | 281,343,919 | 361,634,087 | 462,160,962 | ×437 | 13.1 |
| `q_21` | 76 | `[2^34, 2^42)` | 882,578,422 | 1,474,312,374 | 1,619,734,609 | ×3.50 | 46.0 |
| `q_21` | 77 | `[X₀, 2^42)` | 2,097,878,474 | 4,321,465,991 | 4,258,611,469 | ×2.63 | 121.0 |

Totals (`q_19 + q_21`): `0.6`, `4.8`, `13.0`, `40.9`, `229.4`, `381.0` CPU-hours for `m = 72 … 77`. Every run reported an empty corridor. The `m = 72` row matches 17B's `21,620,606` units to `0.4%` (17B used an adaptive partition) and the `m = 73` row reproduces 17D's estimate exactly. The script cross-checks the estimator on an exact pure-Python port over the window `[X₀, X₀ + 2^21)`.

**Reading the wall.**
- `m = 73` is a `7.8×` 17B job: about 430 shards at 17B's packing (55 shards for `2.16e7` units).
- `m = 74` and `75` are `2.7×` and `3.2×` further steps, but both need new Lean lemmas first (below).
- `m = 76` costs `5.6×` more than `m = 75` for one circuit, because the `q_19` ceiling jumps to `2^38` and the `q_21` corridor reaches `2^34`.
- Over five circuits the cost grows `623×`, a geometric mean of `×3.6` per circuit.

**Limits of this strike.**
- The `q_19` caps for `m ≥ 74` and all `q_21` caps are a **model**: they assume valley-count lemmas analogous to the ones 17D proves at `m = 73` only (its hypotheses are `73 ≤ cs.length ≤ 73`). The cost rows for `m ≥ 74` are estimates of what a proof would have to scan, conditional on those lemmas.
- The emptiness reports for `m ≥ 73` come from unverified C; they are not exclusions.
- The next positive convergent `q_23 = (137,528,045,312, 217,976,794,617)` has linear form `505.9·2^-49`, a window `11×` wider again. It passes the budget gate at tail 76 (`budget(75) = 1.33e11 < K_23 ≤ budget(76)`, script), i.e. at `m = 81` with the same prefix.

---

## Strike 2 — the Raney ceiling and the silent multi-swap bounds

### 2a. Raney (17C/17D)

`raney_all_sign_classes_no_cycle_le_17` closes all sign classes by checking `24·A(17,17) + B(17,17,6) < 190537` and using monotonicity in `(r, q)`. The red-team question is how far that check can go.

- `raneySD_A_diag_ge`: `(65/41)^r − 1 ≤ raneySD_A r r`.
- `raney_logarithmic_r_ceiling`: for `L ≥ 1`, `C ≥ 2`, admissibility forces `(65/41)^r < K₀ + 1` and `2^r < (K₀ + 1)^2`. `raney_r_ceiling_nat`: `r ≤ 2·Nat.log 2 (K₀ + 1) + 1`.
- `raney_criterion_mono`, `raney_diag_criterion_mono`: the criterion is monotone in `L`, `C` and along the diagonal, so failure at the smallest admissible constants is failure everywhere.

| floor `K₀` | smallest `L` (`83·K₀ < 2^L`) | exact `r_max` | value at `r_max` | value at `r_max + 1` | corridor needs `q ≥` |
|---|---|---|---|---|---|
| 79,335 (17C constants) | 24 | 15 | — | — | 32,893 |
| 190,537 | 24 | **17** | 183,011.08 | 290,161.28 | 79,001 |
| 72,057,431,991 (`RawFloor 71`) | 43 | **43** | 4.990e10 | 7.912e10 | 2.99e10 |
| `10^20` | 73 | 88 | — | — | 4.15e19 |
| `10^100` | 339 | 484 | — | — | 4.15e99 |

Rows 2 and 3 are Lean (`raney_ceiling_190537_exact`, `raney_fails_above_17_at_190537`, `raney_ceiling_barina_exact`, `raney_fails_above_43_at_barina`); the others are script.

- `raney_ceiling_blind_inequality`: `2^r < (K₀ + 1)^2` and `K₀ ≥ 27` give `41r + 81 < 17K₀` (the threshold `27` is sharp, script).
- `raney_admissible_r_blind_to_flat_corridor`: composing with 16D's `fixed_q_blind_to_flat_corridor`, every segmentation of every flat word with `2^S ≤ (4/3)·3^K` and `K ≥ K₀` has more than `r` positive-defect segments.

**Limits.** The ceiling is a property of this criterion (geometric growth `65/41` per positive segment), not of Raney's lemma. The third row is conditional in the sense that no master theorem at that floor exists in the repository; it is the value of the same criterion with `K₀` replaced.

### 2b. Multi-swap size bounds (17C/17E)

The chain of Lean results, all for `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` with `3^{K(u++v)} < 2^{S(u++v)}`:

1. `christoffel_unimodular_word`: `S(u++v)·K(v) = K(u++v)·S(v) + 1`.
2. `christoffel_neg_v_gap_lt`: `K·(3^{K(v)} − 2^{S(v)}) < 2^{S(v)}` — from `(3^{K(v)})^K < 2·(2^{S(v)})^K` and Bernoulli.
3. `flat_twoOne_lt_of_pos_sign`: `12b < 5K`.
4. `multi_swap_size_bounds_hold_unconditionally`: for every swap chain `w` and every `t`, `(64b − 36t)·(3^{K(v)} − 2^{S(v)}) < 27·2^{S(v)}` and `4(16b − 8t)·(…) < 27·2^{S(v)}`.
5. `christoffel_twoOne_lt_balance`: `K < 82·K(v)` (for `K(v) ≤ 10^105`), `K < K(v)^9`, `64b < 2214·K(v)`, `64b < 27·K(v)^9`.
6. `band_flat_multi_swap_silent_on_convergents`: all three conclusions of the 17E theorems, strictly, for every `t`, with no band, strip or prefix hypothesis.
7. `multi_swap_unbalanced_v_hypotheses_unsatisfiable`, `one_swap_unbalanced_v_hypotheses_unsatisfiable`, `multi_swap_unbalanced_v_class_has_nonpositive_sign`.
8. `one_swap_unbalanced_u_class_has_nonpositive_sign`: for the `u` side the strip hypothesis is needed, but the cycle hypothesis is still used only through `closed_path_sign`; 17E's own `strip_flat_one_swap_pos_Du_size_bound` (which has no cycle hypothesis) already empties the class.
9. `sbPair_standard`, `sbPair_sig`, `convergent_pairs_are_silent`: the pairs at `q_5`, `q_13`, `q_19`, `q_21` (Stern–Brocot paths of length 6, 43, 108, 124) are standard pairs with positive `u ++ v` and negative `v`; signs come from a certified 30-digit enclosure of `log 2`, `log 3`.

Script evidence around the theorems:
- Of the 10,299 standard pairs with `K ≤ 260`, exactly 9 have positive `u ++ v` and negative `v` — the pairs on the path of `log₂ 3`. On them `64b(3^{K(v)} − 2^{S(v)}) / (27·2^{S(v)}) ≤ 0.593`, `2214·K(v) / 64b ≥ 17.46`, `K / K(v) ≤ 4.77`.
- All odd convergents `q_3 … q_27` are silent: `64b / 2214K(v) ≤ 0.2815` (at `q_9`, partial quotient 23), exact left side `≤ 18.23 < 27`.
- A convergent pair can only be touched if its odd-index partial quotient exceeds `82`; the first such are `a_243 = 88`, `a_363 = 196`, `a_381 = 85`, where `K > 10^105` and the T13 branch is unavailable.
- The general `BandFlat l_n/l_d … u_n/u_d` bound is also slack at the strongest admissible lower edge `l_n = l_d`: `8b·(3^{K(v)} − 2^{S(v)}) < 3·2^{S(v)}` on all of the above (script only; the Lean theorems cover the two named specialisations with lower edge `8/9`).
- The `u`-side hypothesis `82·K(u)(32·b(u) + 27) + 24 ≤ 48b` is satisfiable — first in the family `u = (1,1)(2,1)`, `v = u^301 (2,1)` (`K = 908`, `b = 303`) — but only where `2^S / 3^K` is far above `4/3`, so no `StripFlat` neighbour exists.

**What survives of 17C/17E Pillar 1.** The exact identities (`multi_swap_defectZ_jump`, `multi_swap_exact_u_v_identities`, `multi_swap_cycle_q_pinning`, `one_swap_cycle_q_pinning`) are untouched: they use the cycle equation itself. The size bounds are true and carry no information on the corridor; the "unbalanced" no-cycle corollaries should not be counted as exclusions.

---

## Strike 3 — escaping orbits against `5n + 1` and `3n − 1`

**The control family (Lean).** `ctlStep d n = if n % 2 = 0 then n / 2 else (d + 2)·n + 1`; `ctlStep 1 = Collatz.step` and `ctlIter 1 = Collatz.iter` (`ctlStep_one`, `ctlIter_one`). A circuit is `CtlFits d c x y`: `d·x + 1 = 2^k·a`, `d·(2^l·y) + 1 = (d + 2)^k·a`, `y` odd; `ctlFits_one_iff` identifies `d = 1` with `Circuit.Fits`. For odd `d` a fitted circuit is `2k + l` steps of the map (`CtlFits.iter_eq`, `CtlPath.iter_eq`).

**One proof, every odd `d` (Lean).**
- `CtlFits.affine`, `CtlPath.affine`: in the coordinate `ξ = d·x + 1`, `2^S·ξ' = (d + 2)^K·ξ + G` with `G ≥ 0`.
- `no_expanding_periodic_tail_ctl`: no sequence follows a word with `2^S < (d + 2)^K` forever.
- `CtlFits.le_of_nonpos_defect`, `unbounded_valleys_inf_pos_defect_ctl`: with `ctlDefect d c = (d+1)(d+2)^k − 2^k − d·2^{k+l}` (equal to `defectZ [c]` at `d = 1`, `ctlDefect_one`), unbounded valleys force infinitely many positive-defect circuits.
- `periodic_tail_bounded_ctl`, `eventually_periodic_valleys_bounded_ctl`, `unbounded_valleys_not_eventually_periodic_ctl`: an eventually periodic circuit sequence has bounded valleys.
- `valley_seq_is_orbit_ctl`, `unbounded_valleys_escape_ctl`: valley sequences are orbits of the map.
- `escape_structure_from_generic`: for odd escaping `n`, the conclusions of 17E's `escaping_orbit_inf_pos_defect` and `escaping_orbit_not_eventually_periodic` follow from the generic theorems; the escape hypothesis enters only through `escape_circuit_decomposition`.

**`5n + 1` (Lean + script).** `five_n_plus_one_escape_analogs` instantiates all of the above at `d = 3` and records the cycle `CtlFits 3 ⟨3, 4⟩ 13 13`, `ctlIter 3 10 13 = 13`, `∀ t, ctlIter 3 t 13 ≠ 1` (`five_n_plus_one_cycle_13`). Script: cycles through `1` (period 7), `13` and `17` (period 10); the least start that does not reach `1` is `5`; the orbit of `7` over 600 circuits has valley size growing from 3 to 370 bits, 404 positive-defect circuits, 209 records, `S/K = 2.011 < log₂ 5`. The circuit equations, the step count and the contraction of non-positive-defect circuits are checked for `d ∈ {1, 3, 5}` and all odd `x ≤ 4000`.

**The one `3n + 1`-specific ingredient (Lean).** `three_n_plus_one_specific_ingredient`: the raw floor holds for `d = 1` and fails for `d = 3` at `z = 13`. Everything in 17E Pillar 2 that is not a consequence of the floor is an instance of a map-general theorem.

**`3n − 1` (Lean).** `three_n_minus_one_expanding_periodic_tail`: `iterMinus 5 5 = 5`, `iterMinus 18 17 = 17`, neither orbit reaches `1`, `2^3 < 3^2`, `2^11 < 3^7`, and `2^3·x' + 5 = 3^2·x` has the constant positive solution `x = 5`. The invariant `E·ξ + G` of the 2-adic argument becomes `E·x − F` and vanishes on the cycle.

**Two notes on 17E's own separation certificate.**
- `control_map_separation_wave17e` tests `nonpos_defect_circuit_strictly_decreases` against `3n + 9`, where it fails. Against the family `(d + 2)n + 1` it holds verbatim (`CtlFits.le_of_nonpos_defect`): what the lemma uses is the offset `+1`, not the multiplier `3`.
- The quantitative theorems (`escaping_orbit_step_ratio_inf_often`, `escaping_flat_orbit_twoOne_density`, `divergent_orbit_step_ratio_liminf`) depend on the map only through the floor constant. The script checks the underlying window inequality `2^S·(dX)^m < (d+2)^K·(dX + 1)^m` on rising windows for `d = 1, 3, 5`; their generic form is not formalised here.

**Limits.** That `5n + 1` has a divergent orbit is not known; the control used in Lean is the nontrivial cycle at `13`, and the escape of `7` is numerical evidence. The conclusion drawn is the weaker, sufficient one: no argument built only from the three structural theorems can prove "no escape" for `3n + 1`, because the same argument would apply to a map for which the floor-free part of the conclusion is not available.

---

## Wave 18 Elimination Filter

**Dead (do not fund).**

| Route | Killed by |
|---|---|
| Raising `r` in the Raney all-sign closure as a route to the corridor | `raney_logarithmic_r_ceiling`, `raney_r_ceiling_nat`, `raney_admissible_r_blind_to_flat_corridor`, `raney_fails_above_17_at_190537`, `raney_fails_above_43_at_barina` |
| Floor raising as a way to make the Raney engine reach the corridor | `raney_r_ceiling_nat` (`r` is logarithmic in `K₀`, the corridor needs `0.4146·K₀`) |
| `D_Z(v) < 0` size bounds on swap neighbours of Christoffel words (any `t`, any band) as corridor exclusions | `christoffel_neg_v_gap_lt`, `multi_swap_size_bounds_hold_unconditionally`, `band_flat_multi_swap_silent_on_convergents`, `convergent_pairs_are_silent` |
| Counting `strip_flat_*_unbalanced_*_no_cycle` as cycle exclusions | `multi_swap_unbalanced_v_hypotheses_unsatisfiable`, `one_swap_unbalanced_v_hypotheses_unsatisfiable`, `multi_swap_unbalanced_v_class_has_nonpositive_sign`, `one_swap_unbalanced_u_class_has_nonpositive_sign` |
| Widening the band (`4/3 → 3/2 → …`) or adding swaps to enlarge the covered word count | `multi_swap_size_bounds_hold_unconditionally` (no band or prefix hypothesis is used) |
| Aperiodicity, "infinitely many positive-defect circuits" or the 2-adic tail obstruction as a route to "no escape" | `no_expanding_periodic_tail_ctl`, `unbounded_valleys_inf_pos_defect_ctl`, `unbounded_valleys_not_eventually_periodic_ctl`, `five_n_plus_one_escape_analogs`, `escape_structure_from_generic`, `three_n_plus_one_specific_ingredient` |
| Presenting the 2-adic obstruction as passing the `3n − 1` control test on its merits | `three_n_minus_one_expanding_periodic_tail` |
| One circuit per wave by corridor shards beyond `m = 75` | `corridor_shard_scaling_wall`, `tail_budget_table`, `logGap_q21_enclosure`, `q21_uniform_floor_bound`; measured table (`×5.6` at `m = 76`, `229` CPU-h) |
| Reusing 17D's `m = 73` constants at `m = 74` | `corridor_shard_scaling_wall` (budget gate and `2^84` charge both fail at 74) |

Still dead from 16D (unchanged): fixed-`r` / fixed-`q` caps as corridor work, per-cut contraction for `q ≥ 3`, perturbation arguments that never use `d = 1`, Christoffel coverage, `gcd(W, D)` filters, two-term closure of the one-swap class, wider max-windows and moving-shift exponents toward `116`, three-logarithm bounds at Collatz floors, citing a `*_barrier` theorem as impossibility.

**Alive.**
- **`m = 73` in the kernel.** 17D reduced it to one exponent pair and one corridor: `1.68e8` units, about `4.8` CPU-hours, `7.8×` the 17B job. No new mathematics is needed.
- **`m = 74` and `m = 75`.** `13` and `41` CPU-hours, after two Lean prerequisites: valley-count lemmas for `K ≥ K_21` (the analogue of `counts73_triple`) and a repaired `2^84` charge. This is where the corridor line stops being cheap.
- **Raw floor raising for the cycle engines that are linear in it.** The odd-step floor, the flat-word floor `m ≥ 111,457` and the fixed-`q` caps are linear in `K₀`. The Raney engine is not (logarithmic).
- **The exact swap identities.** `multi_swap_cycle_q_pinning` and `one_swap_cycle_q_pinning` use the cycle equation; nothing here weakens them. The open object is the class of swap neighbours of the Christoffel words on the path of `log₂ 3`, at all `K`.
- **Density-form exclusions.** Still nothing in the repository has a hypothesis of the form `q ≤ c·K`, `c > 0`. The corridor threshold is `c ≥ 0.4146`.
- **Quantitative escape statements that separate multipliers.** Structure is map-general; a statement that is true for `3` and false for `5` at a named constant has not been ruled out by anything here.

**Quantitative acceptance tests for any Wave 18 proposal.** Tests 1–7 of 16D stand. New:

8. *Sign-only test.* For a claimed "no-cycle" theorem, replace `CircuitPath x w x` by `3^K < 2^S`. If the remaining hypotheses are contradictory, the theorem excludes nothing. Benchmarks that fail: `strip_flat_one_swap_unbalanced_v_no_cycle`, `strip_flat_multi_swap_unbalanced_v_no_cycle`, `strip_flat_one_swap_unbalanced_u_no_cycle`.
9. *Hypothesis-deletion test.* For each structural hypothesis (strip, band, prefix bound) the proposal must exhibit a word on which the conclusion fails without it. Benchmark that fails: the first conclusion of `wide_band_multi_swap_neg_Dv_size_bound` (`multi_swap_size_bounds_hold_unconditionally`).
10. *Convergent test.* A corridor obstruction must be evaluated on the Christoffel pairs at `q_13`, `q_19`, `q_21` (`convergent_pairs_are_silent`) and must beat the free bounds `K < 82·K(v)` and `64b·(3^{K(v)}/2^{S(v)} − 1) ≤ 18.23`.
11. *Ceiling test.* An all-sign or all-class closure must state its reach as a function of the floor. The bar is `r ≥ 0.4146·K₀`; the Raney criterion gives `r ≤ 2·log₂(K₀ + 1) + 1` (`17` at `190,537`, `43` at `72,057,431,991`).
12. *Control-family test (extends test 2).* An escape argument must fail, at a named step, on `5n + 1` (cycle at `13`; orbit of `7`) and on `3n − 1` (cycles at `5`, `17`). Any argument phrased for circuit sequences `(X, c)` with `CtlFits d` and using only `CtlFits.affine` holds for every odd `d` and is rejected.
13. *Corridor cost test.* A per-circuit corridor proposal must list every exponent pair that survives its budget gate, prove its valley caps in Lean for each, and state cost units and CPU-hours at the 17B rate. Reference points: `1.68e8` (`m = 73`), `4.57e8` (74), `1.44e9` (75), `8.08e9` (76).

**Top 3 highest-leverage Wave 18 attacks.**

1. **Close `m = 73`, then prepare `m = 74`–`75`; stop there.** `m = 73` is a pure compute job on a corridor 17D already isolated (`seventy_three_low_valley`: a valley below `2^36`; `1.68e8` units). For `m = 74`: prove the `K ≥ K_21` valley counts, replace the `2^84` charge constant, scan `q_19` on `[X₀, 2^36)` with three free slots (`4.55e8` units) and `q_21` on `[2^36, 2^38)` (`1.06e6` units). `m = 75` costs `41` CPU-hours. `m = 76` costs `229` CPU-hours for one circuit and is the place to stop unless the valley ceiling `2^38` is first lowered by a sharper window. Pass condition: test 13.
2. **An all-`K` exclusion on the swap neighbours of the convergent Christoffel words that uses the cycle equation.** This is the target 17C and 17E aimed at and missed: the size route is silent exactly there. Start from `one_swap_cycle_q_pinning` and 16D's three-term unit congruence; the first honest goal is the one-swap neighbours of the Christoffel word at every odd convergent, with `K` unbounded. Pass conditions: tests 8, 9, 10, and 16D's sparsity test on a class that is not emptied by the sign test.
3. **A multiplier-separating escape statement.** The only `3n + 1`-specific input in 17E is the floor. Target: a quantitative bound on rising windows (frequency or length of windows with `S/K < log₂ 3`) that is false for `5n + 1`, where the orbit of `7` has `S/K = 2.011 < log₂ 5` over 600 circuits. Pass condition: test 12, with the failing step on `5n + 1` named in the statement.
