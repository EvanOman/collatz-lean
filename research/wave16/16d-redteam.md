# Wave 16D (Red-Team Wave 15, Wave 16 & Theory T15/T16): Reach of the Perturbation Engine, Christoffel Sparsity, Overlap-Window Ceilings & the Wave 17 Elimination Filter

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it. **No theorem of the seven audited modules was found unsound**, vacuous, or drifted from the frozen statement. The findings are about reach, naming and vacuous gain.
- **Audited modules:** T15 `ThreeLogZeroEstimateAndBaker`, 15B `ConvergentCloseCorridor`, 15C `MultiPerturbationExclusion`, 15D `FlatWordCorridorAndBoundedRise`, T16 `PrimeCancellationPadeAndPairWall`, 16B `ChristoffelCocycleAndFourPert`, 16C `AlternatingFourPertAndFloorTable`.
- **Lean module:** [`Collatz/Wave16/Wave16RedTeam.lean`](../../Collatz/Wave16/Wave16RedTeam.lean) — **75 public theorems**, 18 private lemmas, 10 small defs (1,867 lines). Single-file `lake env lean` exit 0 in **9.5 s** wall, peak RSS **7.26 GiB** (import mapping), zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, no `import Mathlib` (two targeted imports). All 75 EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`. No large table defs.
- **Exact script:** [`scripts/wave16_16d.py`](../../scripts/wave16_16d.py) — exit 0, **56,729 checks / 103,904 exact integer-rational evaluations** in 0.6 s, peak RSS 30 MiB, standard library only.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three owned files were written. `lake build` was never run. The module is **not** registered in `Collatz.lean` (that file is off-limits to this wave); registration is an integration step.

## Headline findings
1. **Fixed-`r` and fixed-`q` exclusions do not touch the flat corridor, at any `r`, `q`.** On a flat word with `2^S ≤ (4/3)·3^K` every segmentation of every rotation has at least `b ≥ (17K − 81)/41 ≈ 0.4146·K` segments, all of positive defect (`fixed_r_blind_to_flat_corridor`, `fixed_q_blind_to_flat_corridor`), and such strip-flat words exist for every size (`fixed_r_q_blind_corridor_family`). The complete `r = 4`, `r = 5` theorems and the linear `q ≤ 2` theorems of 16C are sound and cover a set of words of density zero on the corridor.
2. **Every perturbation exclusion of 15C/16C is a statement about `d = 1`.** Each one fails verbatim on a small map `3n + d`: strictly alternating `r = 4` on `3n + 199`, strictly alternating `r = 6` on `3n + 5063`, one positive defect at `r = 4` on `3n + 439`, `r = 5` on `3n + 5`, an open `r = 6` class on `3n + 47` (all kernel-checked cycles). Every positive-sign segmented word is a cycle of `3n + D(w)` (`segmented_word_cycle_at_cutDen`).
3. **`six_perturbation_alternating_barrier` is the inequality `1 < 2·lg(3/2)` and nothing else.** It is the same real-number fact as the first conjunct of 15C's `four_perturbation_alternating_barrier`, which 16C overcame one wave later (`four_perturbation_no_cycle`, 16/16). The honest content is `separated_pos_defect_barrier`: the *per-cut inequality system* is unbounded for every `q ≥ 3` separated positives and bounded for `q = 2`. It is not an impossibility result about words.
4. **Christoffel words are one word per signature.** Over any two seeds with independent signatures, `(K, S)` determines the Christoffel word (`christoffel_unique_of_signature`); among the `C(a+b, b) ≥ 2^min(a,b)` flat words of a signature at most `a + b` are rotations of Christoffel words (`christoffel_exponentially_sparse`). At `(K, S) = (306, 485)` that is `179` words out of `2^151.7`.
5. **Coprimality `gcd(W, D) = 1` dies one swap away, for infinitely many `K`.** Three explicit infinite families of flat words, each one adjacent swap from a Christoffel word and with the same `D`, have `p | D` and `p | W` for `p = 7, 13, 5` (`K = 18t + 8`, `36t + 41`, `20t + 17`). Common factors pump under insertion of neutral blocks (`common_factor_pumping`).
6. **The T16 overlap window stops below `116`, with any potential and any two-log window.** The constraint system of `potR_step` has an explicit orbit from height `71` on which no `m ≥ 91` is excludable (`overlap_ceiling_below_116`); the exact game ceiling is `87` (script), T16 proves `86`. Even if *every* circuit paid its own window the ceiling is `93` at `μ = 6.8` and `96` at `μ = 5.44` (script; Lean: fails from `98` and `101`). **At the conditional floor `2^71`, T16's `86` adds nothing to 14A's `116`** (`t16_floor_71_dominated_by_14A`); its content is that it needs no convergence hypothesis.
7. **The three-log bound of T15/T16 loses at least `2^96` bits.** Every admissible instance of `three_log_baker_window_sharp` has `n ≥ 295`, `m > 2^294` and exponent `> 2^96` (`t16_three_log_bit_loss_wall`). It beats T14's `2^-400·X^-6` wherever it applies and is silent at every floor `2^F`, `F ≤ 2^96`.

---

## Soundness audit of the seven modules

| Module | Flagships audited | Verdict | Exact reach / failure boundary (Lean, this wave) |
|---|---|---|---|
| T15 | `three_log_baker_unconditional` and the window forms | sound | exponent `≥ 2^96`, `n ≥ 295`: `t16_three_log_bit_loss_wall`, `t16_three_log_gap_to_floor` |
| 15B | `circuitPath_reaches_one_eq_one`, six `convergent_*_complete_exclusion` | sound | finite convergent signatures `(5,8) … (41,65)`; used here as the anchor lemma of Strike 4 |
| 15C | `two_`/`three_perturbation_no_cycle`, `four_perturbation_alternating_barrier` | sound; "barrier" is an inequality | fixed `r`: `fixed_r_blind_to_flat_corridor`; `d = 1` only: `segmented_word_cycle_at_cutDen` |
| 15D | `christoffel_flat_rotation_no_cycle`, `christoffel_flat_power_no_cycle`, `christoffel_coprime_weight_cutDen`, `flat_corridor_open_frontier` | sound; frontier theorem is honest | one word per signature: `christoffel_flat_unique`, `christoffel_orbit_card_le` |
| T16 | `t16_pair_factor`, `overlap_game_tight`, `t16_local_shell_71/100`, `three_log_baker_window_sharp` | sound | `overlap_ceiling_below_116`, `three_circuit_ceiling_below_116`, `overlap_shape_wall_116` |
| 16B | `cocycleDet_zero_iff`, `christoffel_all_circuit_pairs_le_30000_no_cycle`, `christoffel_smooth_singleton_families_no_cycle`, `one_swap_christoffel_sunit_congruence` | sound; "ALL `K`" is true and covers `≤ a + b` words per signature | `christoffel_unique_of_signature`, `christoffel_exponentially_sparse`, `one_swap_common_factor_family_*`, `one_swap_sunit_three_term` |
| 16C | `four_`/`five_perturbation_no_cycle`, `single_pos_defect_no_cycle_le_1292`, `two_pos_defect_no_cycle_le_512`, `six_perturbation_alternating_barrier`, `t16_one_sided_floor_71/100` | sound; barrier name overstates; `86` is dominated at the conditional floor | `fixed_q_blind_to_flat_corridor`, `linear_r_caps_exact`, `separated_pos_defect_barrier`, `t16_floor_71_dominated_by_14A` |

Static audit (script): 300 public theorems across the seven modules, every one with an EOF `#print axioms` line; no `sorry` / `admit` / `native_decide` / custom `axiom`; no monolithic `import Mathlib`; none redefines `step`, `iter` or `Conjecture`.

---

## Strike 1 — Multi-perturbation exclusions (15C, 16B, 16C)

**Segment counts are word invariants.** With `nontrivCount`, `posDefectCount`, `segPosCount`:
- `segments_ge_nontrivCount`: any `segWord segs = w` has `segs.length ≥ #{c ∈ w : c ≠ (1,1)}`.
- `segPosCount_eq_posDefectCount`: the number of positive-defect segments equals the number of positive-defect circuits of `w`, in every segmentation.
- `flat_nontrivCount`, `flat_posDefectCount`: on a flat word both equal `b = 2K − S`.

**Linear growth on the corridor.**
| Statement | Lean |
|---|---|
| flat, `2^S ≤ (4/3)·3^K` ⟹ `17K ≤ 41b + 81` (from `3^41 < 2^65`) | `flat_strip_twoOne_linear` |
| flat, `(8/9)·3^K < 2^S` ⟹ `K ≤ 6a + 2` | `flat_strip_oneOne_linear` |
| `41r + 81 < 17K` ⟹ every segmentation has more than `r` segments | `fixed_r_blind_to_flat_corridor` |
| `41q + 81 < 17K` ⟹ more than `q` positive-defect segments | `fixed_q_blind_to_flat_corridor` |
| for all `r, q, N`: a `StripFlat` positive-sign word with `K ≥ N`, blind at every rotation | `fixed_r_q_blind_corridor_family` |
| `(2,1)^n`: `r ≥ n = K/2`, `q ≥ n` | `all_twoOne_segments` |
| `((1,2)(2,1))^n`: `r ≥ 2n`, `q = n = K/3` | `alternating_word_segments` |

Script: all 7,019 strip signatures with `K ≤ 12000` satisfy both linear bounds; `min b/K = 0.41463` for `K ≥ 1000`; 6,480 segmentations brute-forced against the two invariants. On six ordinary orbits (2,053 circuits; starts `27`, `2^71 + 1`, `2^100 + 7`, `3^60 + 2`, `2^500 + 3^200 + 1`, `7^300 + 2`) 71.4% of circuits are nontrivial and 31.8% have positive defect: typical words also have `r` and `q` linear in `K`.

**The caps are multiples of the odd-step floor.** `linear_r_caps_exact`: `24A + B < 79335` holds exactly for `r ≤ 1292` (`q ≤ 1`: `42 + 61.4(r−1)`) and `r ≤ 512` (`q ≤ 2`: `155r − 117`). The caps are `79335/61.4` and `79335/155`: they move only with the floor.

**The barrier, stated as what it is.**
- `separated_pos_defect_barrier`: for `q ≥ 3`, `(q − 1)·lg(3/2) > 1` and the constant vector `k_i = T` satisfies `k_i ≤ c + lg(3/2)·Σ_{j≠i} k_j` for every `T ≥ 0`. The per-cut Mode A + Mode B+ system cannot bound the positive rises.
- `separated_pos_defect_contracts_two`: for `q = 2` the same system gives `x + y ≤ 5c`.
- This explains why `r = 4` (two separated positives) closed and `r = 6` alternating (three) does not close *by that system*. It is silent on whether another argument closes it.

**`3n + d` realisations** (all `DPath` cycles checked by the Lean kernel; `x` coprime to `d`).
| Map | Valley | Word | Signs | What fails verbatim | Lean |
|---|---|---|---|---|---|
| `3n + 199` | 139 | `(1,2)(2,1)(1,5)(2,1)` | `− + − +` | `four_perturbation_no_cycle` | `alternating_four_cycle_3n_plus_199` |
| `3n + 5063` | 13601 | `(3,3)(4,1)(2,2)(2,1)(1,2)(2,1)` | `− + − + − +` | the `r = 6` "barrier" class is a real cycle | `alternating_six_cycle_3n_plus_5063` |
| `3n + 439` | 149 | `(2,2)(2,1)(1,2)(1,2)` | `− + − −` | `single_pos_defect_no_cycle_le_1292` | `one_positive_four_cycle_3n_plus_439` |
| `3n + 29` | 11 | `(3,1)(1,1)(2,1)(2,2)(1,3)` | `+ + − −` | `four_perturbation_no_cycle` | `four_cycle_3n_plus_29` |
| `3n + 5` | 187 | `(6,1)(3,1)(2,1)(1,2)(1,1)(4,4)` | `+ + + − −` | `five_perturbation_no_cycle` | `five_cycle_3n_plus_5` |
| `3n + 47` | 25 | `(3,2)(5,1)(2,1)(2,2)(1,1)(2,1)(1,4)` | `+ + + − + −` | one of 16C's four open `r = 6` classes | `open_class_six_cycle_3n_plus_47` |

Script census (starts below 4000): `3n + 5` has `r = 5` cycles at 187 and 347; `3n + 13` an `r = 5` cycle at 131; `3n + 439` cycles with `r = 2, 3, 4, 5, 13`; `3n + 17`, `3n + 23`, `3n + 47` have `r = 6`. **`3n − 1` realises only `r = 1` (cycle 5, word `(2,1)`) and `r = 2` (cycle 17, word `(4,1)(3,3)`)**; no `r ≥ 3` cycle of `3n − 1` exists below 4000, consistent with its three known cycles. `199` is the least `d` carrying a strictly alternating `r = 4` word in the box `k ≤ 4`, `l ≤ 5`. All 3,299 positive-sign four-circuit words over an 8-letter pool are cycles of `3n + D/gcd(D, F)`.

**Limits.**
- No 16C theorem is contradicted: each uses `d = 1` through the floor `K ≥ 79335` and `x − 1`. The countermodels show the *statements* are not word-combinatorial facts.
- `separated_pos_defect_barrier` is about the inequality system. It does not show that `r = 6` alternating cycles of `3n + 1` exist or that the class cannot be closed.
- The blind family is flat. Non-flat corridor words are covered only by the general invariants `segments_ge_nontrivCount`, `segPosCount_eq_posDefectCount`.

## Strike 2 — Christoffel cocycle algebra (15D, 16B)

**Uniqueness and sparsity.**
- `sbPair`, `sbMult`, `standardPair_exists_path`: every `StandardPair` is the end of a Stern–Brocot path; `sbPair_odds`, `sbPair_steps` give `(K, S)` of the word as `α·sig(u₀) + β·sig(v₀)`.
- `sbMult_injective`: the multiplicities `(α, β)` determine the path (Euclid).
- `christoffel_unique_of_signature`: if `K(u₀)·S(v₀) ≠ K(v₀)·S(u₀)`, two Christoffel words over `(u₀, v₀)` with the same `(K, S)` are equal. `christoffel_flat_unique` is the flat case.
- `christoffel_orbit_card_le`: any set of rotations of Christoffel flat words of signature `(K, S)` has at most `S − K = a + b` elements.
- `flat_words_with_signature`, `two_pow_min_le_choose`, `christoffel_exponentially_sparse`: a set of `C(a+b, b) ≥ 2^min(a,b)` flat words of signature `(a + 2b, 2a + 3b)` in which Christoffel rotations number at most `a + b`.

| `(K, S)` | circuits `m` | Christoffel rotations `≤` | flat words |
|---|---|---|---|
| (41, 65) | 24 | 24 | `2^18.4` |
| (306, 485) | 179 | 179 | `2^151.7` |
| (15601, 24727) | 9126 | 9126 | `2^7926.9` |

Script: the 4,095 Christoffel words of the depth-11 tree have pairwise distinct `(a, b)`.

**Pumping.**
- `cocycleDet_wordPow_right`: `cocycleDet u (u^n) = 0`.
- `insert_block_mod_invariant`: if `M | 2^S(X) − 1`, `M | 3^K(X) − 1`, `M | defectZ X`, then inserting `X` anywhere changes neither `defectZ` nor `D` modulo `M`.
- `neutral_power_block`, `neutral_block_exists`: for `M` prime to `6·D(u)`, the blocks `u^(φ(M)·t)` are neutral.
- `common_factor_pumping`: `M | D(w₀)` and `M | defectZ w₀` imply both for `u^(φ(M)·t) ++ w₀`.
- `one_swap_pumped_family`: the flat version, with the Christoffel neighbour, equal `D`, positivity and non-Christoffel-ness (via 15D's `christoffel_coprime_weight_cutDen`).

| `p` | `u` | Word `w_t` | `K` | Christoffel neighbour | Lean |
|---|---|---|---|---|---|
| 7 | `(1,1)(2,1)` | `u^(6t)·(1,1) · (1,1)(2,1) · (2,1)(2,1)` | `18t + 8` | `u^(6t+1)·(1,1)(2,1)(2,1)` | `one_swap_common_factor_family_seven` |
| 13 | `(1,1)(2,1)` | `u^(12t+8)·(1,1) · (1,1)(2,1) · (2,1)(1,1)(2,1)(1,1)(2,1)(1,1)(2,1)(2,1)` | `36t + 41` | `u^(12t+12)·(1,1)(2,1)(2,1)` | `one_swap_common_factor_family_thirteen` |
| 5 | `(1,1)(2,1)(2,1)` | `u^(4t+1)·(1,1)(2,1) · (1,1)(2,1) · (2,1)(2,1)(2,1)` | `20t + 17` | `u^(4t+2)·(1,1)(2,1)(2,1)(2,1)` | `one_swap_common_factor_family_five` |

In each row the middle pair is the swapped pair; the theorem gives `IsChristoffelFlat w₀`, `FlatWord w`, `¬ IsChristoffelFlat w`, positive sign, `cutDen w = cutDen w₀`, `p | cutDen w`, `p | flatDefectWeight w`. The `t = 0` member of the `p = 7` family is 16B's own `one_swap_breaks_coprimality`.

**Term count of the one-swap congruence.** `one_swap_sunit_three_term`: for a one-swap neighbour `w₁` of a positive-sign Christoffel flat word `u ++ v = a ++ [c₁, c₂] ++ b`,

`D | defectZ w₁  ⟺  ∃ q, 2^(S_a+S_u)·3^(K_b) − 2^(S_a)·3^(K_b+K_u) ± 2^X·3^Y = q·(2^S − 3^K)`,

and each of the three monomials is coprime to `D`. Modulo `D` it is a three-term unit relation with coefficients `+1, −1, ±1`; over `ℤ` it is a five-term `S`-unit equation with free cofactor `q`. Script: 207 instances checked; among the 283 strip one-swap neighbours with `K ≤ 80`, 18 have `gcd(D, W) > 1` and none has `D | W`.

**Limits.**
- The three pumped families have unbounded `K` and positive sign but **leave the strip** (`S/K → 5/3` and `8/5`). They refute "one swap preserves coprimality" for all `K`; they are not corridor words. Inside the strip the evidence is the finite script census (18 of 283).
- Only one-swap families are formalised. `common_factor_pumping` applies to any base word, including two-swap ones, but no two-swap family is stated.
- No pumped word is a cycle: `p | gcd(D, W)` removes the coprimality obstruction; it does not give `D | W`.
- Sparsity counts words, not cycles. It measures coverage of the method, not likelihood of a counterexample.

## Strike 3 — Overlapping windows (T16) and three logarithms (T15/T16)

**The game, globally.** `overlapOrbit h₀` is the two-circuit period with cofactors `0, c'`, falls `1`. `overlap_game_orbit`: for every `h₀ ≥ 0` and every period, both edge costs and both pair windows of `potR_step` hold, the height grows by `D(D − ε/μ)` per period (`D = 1.584963`, `ε = 0.584962`, `μ = 6.8`), and `R^j·h₀ ≤` height. This extends T16's own `overlap_game_tight` (one period, `h ≥ 416.6`) to a full orbit from any start.

**Ceilings at `2^71`.** The form `S·log 2 − K·log 3` with `(S, K_w) = (7354673373747273033, 4640282259296926456)` is positive and below `m/2^71` for every `m ≥ 87` (`small_gap_witness_from_87`, kernel certificate via T16's `smallFormCheck`). `K_w` is exactly the bound of T16's `one_sided_window_71`.

| Game | Window per circuit | Exact ceiling (script) | Lean: not excludable from | Lean |
|---|---|---|---|---|
| pairwise, `μ = 6.8` (T16) | one of two consecutive pays | **87** (T16 proves 86) | `m ≥ 91` | `overlap_ceiling_below_116` |
| pairwise, `μ = 5.44` | same | 89 | — | script |
| one in three pays, `μ = 6.8` | `max` over three | 86 | — | script |
| every circuit pays, `μ = 6.8` | own cofactor | 93 | `m ≥ 98` | `three_circuit_ceiling_below_116` |
| every circuit pays, `μ = 5.44` | own cofactor | 96 | `m ≥ 101` | `three_circuit_ceiling_below_116` |

- `every_circuit_game_orbit`: for every `μ ≥ 1` the orbit in which each circuit satisfies `h ≤ 416.6 + μ·c` with `0 ≤ c ≤ h` satisfies every window `h ≤ 416.6 + μ·max(c, c', c'')`, and circuit `j` has rise `≥ (1 − 1/μ)(D − ε/μ)^j·h₀`.
- Widening a max-window from two to three circuits is a *relaxation*: its extremal orbit pays once in three and the ceiling drops to 86. The only max-type gain is denser cover, bounded by the every-circuit game: **at most `+7` circuits over T16 at `μ = 6.8`, `+10` at `μ = 5.44`.**
- Script: `116` circuits need `μ ≤ 1.51` in the pairwise game and `μ ≤ 2.82` in the every-circuit game (pair factor about `1.90` in both).

**Walls for `116`.**
| Shape | Requirement for `116` at `2^71` | Current | Lean |
|---|---|---|---|
| 14D's pair-factor wall `1.5925`, pairwise shape `δ(δ − (δ−1)/μ)` | `μ ≤ 1.01`; `> 2.04` for every `μ ≥ 2` | `μ = 6.8` | `overlap_shape_wall_116` |
| same wall, every-circuit shape `(δ − (δ−1)/μ)²` | `μ ≤ 1.82` | `> 2.2467` at `6.8`, `> 2.1828` at `5.44` | `every_circuit_shape_wall_116` |
| T16 chain `82·m·(1.953(F+1) + 85.02)·b^m ≤ 2^F` | `b ≤ 1.3479` (pair `1.8169`) | `b = 1.5414` (pair `2.3759`) | `t16_chain_shape_base_for_116` |

The three walls differ because the prefactors differ (T13 shape, T16 chain, exact game with a one-sided window). All are far below every pair factor available at `μ ≥ 5.44`.

**Vacuous gain at the conditional floor.** `t16_floor_71_dominated_by_14A`: under raw convergence below `2^71`, no cycle with at most `116` circuits has a valley `≥ 2^71` (14A, `hundred_sixteen_of_raw_two_pow_71`). `t16_one_sided_floor_71` excludes at most `86` there. T16's result is strictly stronger only as an *unconditional* statement (no convergence hypothesis, unbounded height).

**Three logarithms.**
- `t16_three_log_bit_loss_wall`: `4 ≤ H`, `m < 2^n`, `656·450^8·n^24·H^9 < m` force `n ≥ 295`, `42000000·n^8·H^3 > 2^96`, `m > 2^294`.
- `t16_three_log_beats_t14_at_295`: above the threshold, `2^(−400)·X^(−6) ≤ (2^(−E))^7`, i.e. T16's bound is at least as strong as `inhomogeneous_three_log_two_sided`. At `(n, H) = (295, 4)`: `E ≈ 2^96.96` against T14's `≈ 2^294.6` bits.
- `t16_three_log_gap_to_floor`: for `n ≥ 295`, `H ≥ 4`, `F ≤ 2^96`, `m ≥ 1`: `2^(−E) < m/2^F`. The bound cannot contradict a cycle gap at any reachable floor.

**Limits.**
- All ceilings are statements about the *constraint system* (edge costs, windows, non-negative cofactors) with a two-logarithm window. They are not statements about real trajectories; an argument using an additional constraint is not covered.
- The Lean thresholds `91`, `98`, `101` come from a single-rise lower bound `R^j·h₀`; the exact values `87`, `93`, `96` (cumulative rise against `K_w`) are script-only.
- The `μ ≤ 1.51` / `2.82` thresholds are script-only; Lean has the shape walls.
- The three-log wall is for `three_log_baker_window_sharp` as stated (constants `656`, `450`, `42000000`). A different auxiliary construction is not covered.

## Strike 4 — Anchoring to the frozen statement

- `flagships_follow_from_conjecture`: `Collatz.Conjecture → CircuitPath x w x → w ≠ [] → x = 1`. Every `x = 1` conclusion of the audited cycle flagships is a consequence of the frozen statement (through 15B's `circuitPath_reaches_one_eq_one` and `CircuitPath.iter_eq` on `Collatz.iter`).
- `frozen_cycle_reduction`: if every closed circuit path has `x = 1`, then every periodic point of `Collatz.iter` reaches `1` (through `periodic_circuit_decomposition`). The union of the flagship conclusions over all words is exactly the no-nontrivial-cycle half of the conjecture; none of them addresses divergence.
- `trivial_word_path`, `multi_perturbation_hypothesis_satisfiable`: the hypotheses of the multi-perturbation flagships hold at `x = 1` for all block lengths. The theorems are not vacuous.
- Flagships concluding `False` (`t16_one_sided_floor_71/100`, 16B's Christoffel theorems) have hypotheses that exclude the trivial cycle (`2^71 ≤ x`, or two distinct letters in the word); they too follow from the frozen statement.
- **Name/content drift found (three items, none a soundness defect):** (i) `six_perturbation_alternating_barrier` proves `1 < 2·lg(3/2)`; (ii) "ALL `K`" in `christoffel_all_circuit_pairs_le_30000_no_cycle` is true for one word per signature; (iii) `86` at `2^71` is a gain only in the unconditional reading.

---

## Wave 17 Elimination Filter

**Dead (do not fund).**
| Route | Killed by |
|---|---|
| Raising `r` in fixed-`r` perturbation exclusions (`r = 6, 7, …`) as a route to the corridor | `fixed_r_blind_to_flat_corridor`, `fixed_r_q_blind_corridor_family`, `alternating_word_segments` |
| Raising the linear `q ≤ 2` caps, or a `q = 3` cap, as a route to the corridor | `fixed_q_blind_to_flat_corridor`, `segPosCount_eq_posDefectCount`, `linear_r_caps_exact` |
| Closing `q ≥ 3` separated positives by per-cut Mode A + Mode B+ contraction | `separated_pos_defect_barrier` |
| Any perturbation argument that never uses `d = 1` | `segmented_word_cycle_at_cutDen`, `alternating_four_cycle_3n_plus_199`, `alternating_six_cycle_3n_plus_5063`, `one_positive_four_cycle_3n_plus_439`, `five_cycle_3n_plus_5`, `open_class_six_cycle_3n_plus_47` |
| More Christoffel seed pairs or larger pair bounds as coverage | `christoffel_unique_of_signature`, `christoffel_orbit_card_le`, `christoffel_exponentially_sparse` |
| `gcd(W, D) = 1` or prime-of-`D` obstructions as a filter beyond Christoffel words | `one_swap_common_factor_family_seven` / `_thirteen` / `_five`, `common_factor_pumping`, 16B `one_swap_breaks_coprimality` |
| A two-term (Catalan-type) closure of the one-swap class | `one_swap_sunit_three_term` |
| Wider max-windows (three or more circuits) at `μ ≥ 5.44` as a route to `116` | `three_circuit_ceiling_below_116`, `every_circuit_game_orbit`, `every_circuit_shape_wall_116` |
| Better moving-shift exponents in the pairwise overlap game | `overlap_ceiling_below_116`, `overlap_shape_wall_116`, `small_gap_witness_from_87` |
| The T16 chain as a route past 14A at the conditional floor | `t16_chain_shape_base_for_116`, `t16_floor_71_dominated_by_14A` |
| Three-logarithm bounds at Collatz floors | `t16_three_log_bit_loss_wall`, `t16_three_log_gap_to_floor` |
| Citing a `*_barrier` theorem as evidence of impossibility | 15C `four_perturbation_alternating_barrier` → 16C `four_perturbation_no_cycle`; `separated_pos_defect_barrier` |

Still dead from 14D (unchanged): CRT quotient-gap census, small-prime uniform filters, sign-of-defect beyond one perturbation, automaton search, finite-depth backward-tree invariants, `ThreeLogZeroEstimate` as a feeder.

**Alive.**
- **Floor raising.** It is the one lever with a proved linear return in all three engines: perturbation caps are `K₀/61.4` and `K₀/155` in the odd-step floor `K₀` (`linear_r_caps_exact`); T16's unconditional local count goes `86 → 135` from `2^71` to `2^100` (about 1.7 circuits per bit); 14D measured about 1.44 circuits per bit for the T13/T14 chain.
- **Unconditional local floors.** T16's `86` at `2^71` and `135` at `2^100` need no convergence hypothesis. Room left in the max-window class at `μ = 6.8`: at most `93` at `2^71`.
- **The one-swap class inside the strip.** The three-term unit congruence is exact and small: 283 neighbours with `K ≤ 80`, none a cycle, 18 not separated by coprimality.
- **Density-form exclusions.** Nothing here excludes an argument whose hypothesis is `q ≤ c·K` with `c > 0`. The corridor threshold is `c ≥ 0.4146`.
- **A global (not per-cut) coupling for `q ≥ 3`.** The barrier is a property of row-wise contraction only.

**Quantitative acceptance tests for any Wave 17 proposal.**
1. *Density test.* A combinatorial exclusion must apply to words with `q ≥ 0.4146·K − 2` positive-defect circuits, i.e. to the family of `fixed_r_q_blind_corridor_family`. Hypotheses with bounded `r` or `q` are rejected as corridor work.
2. *`d`-specificity test.* The proof must break, at a named step, on each of: `3n + 199` at 139 (`− + − +`), `3n + 5063` at 13601 (`− + − + − +`), `3n + 439` at 149 (`q = 1`), `3n + 5` at 187 (`r = 5`). If its hypotheses hold verbatim for `DPath d`, it is false.
3. *Sparsity test.* A word-class exclusion must report `log₂(#words covered)/m` at `(41, 65)` and `(306, 485)`. Christoffel-type classes cover `2^4.6` of `2^18.4` words and `2^7.5` of `2^151.7`; a proposal must cover a number of words exponential in `m`.
4. *Common-factor test.* A filter built on `gcd(D, W)` or on primes of `D` must be evaluated on the three pumped families and on the 18 strip one-swap neighbours with `gcd > 1`. Silent there means census noise.
5. *Pair-factor test (replaces 14D's test 4).* A linear-forms input must be stated as (exponent `μ`, cover density, window constant) and compared with: `μ ≤ 1.51` (pairwise) or `μ ≤ 2.82` (every circuit) for `116` at `2^71`; chain base `≤ 1.3479`. For the unconditional reading the bar is `> 86` at `2^71` and `> 135` at `2^100`, with at most `93` available at `μ = 6.8`. Any proposal with `μ ≥ 2.82` claiming `116` is an automatic reject.
6. *Bit-loss test.* A three-log (or higher) bound must state its exponent `E` in `|Λ| ≥ 2^(−E)`. `E ≥ 2^96` is an automatic reject; relevance at floor `2^F` needs `E` of order `F`.
7. *Barrier test.* A theorem named "barrier" must exhibit a countermodel in the object class it speaks about (a word, a `DPath` cycle, or an orbit of a fully listed constraint system), not a numeric inequality.

**Top 3 highest-leverage next attacks.**
1. **A global coupling for three separated positives, with `d = 1` explicit.** Target: `r = 6` alternating `(− + − + − +)` for `3n + 1`. The per-cut system admits the constant solution (`separated_pos_defect_barrier`), so the proof must add one constraint that the constant vector violates — the candidates are the simultaneous defect identity `D(x − 1) = defectZ w` at all three positive cuts and 14D's `4^n | x − 1` at trivial blocks. Pass condition: tests 2 and 7; the argument must fail on `3n + 5063` at 13601 exactly where `d = 1` enters.
2. **Close the one-swap Christoffel class in the strip by size, not by primes.** Use `one_swap_sunit_three_term`: after removing the common monomial the relation is `m₁·D(u) ± m₃ ≡ 0 (mod D)` with unit monomials; combine with the valley test of T13 as 16B did for `christoffel_any_pair_K_bound`. Pass condition: all 283 strip neighbours with `K ≤ 80`, including the 18 with `gcd > 1`, closed without evaluating `F mod D` word by word; then two swaps. This is the first non-sparse step into `flat_corridor_open_frontier`.
3. **Raise the floors; stop tuning `μ`.** Every proved count is linear in a floor and every `μ`-refinement is capped (`+7` circuits at best at `2^71`). Priorities: the unconditional `72` of Wave 16A, then the odd-step floor `K₀ = 79335` that fixes the caps `1292` and `512`. If the linear-forms line continues, the only parameter that moves the ceiling materially is cover density together with `μ ≤ 2.82`, and no known Padé construction is near it.
