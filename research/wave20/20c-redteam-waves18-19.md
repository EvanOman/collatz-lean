# Wave 20C (Red-Team Waves 18A–18D and 19A–19G): Silent Non-Flat Swap Bounds, the Multiplier-Blind Chernoff Count, Signature-Only Envelope Families, the Mass Inequality Behind the `3^k` LP Ceiling & the Updated Elimination Filter

## Status & Verification

- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it. **No theorem of Waves 18–19 or T17 was found unsound or drifted from the frozen statement.** Every finding below is about reach: hypotheses or conclusions that carry no information, statements whose names promise more than they prove, and methods with an exact ceiling.
- **Audited modules:** 18A `SeventyThreeCorridorAndDensity`, 18B `SeventyThreeExcluded`, 18C `EscapeDriftAndUniversalMultiSwap`, 18D `SeventyFourPinningAndEscapeDecay`, 19A `TerrasKorecPowerSavingAndEnvelopes`, 19B `ReachOnePowerLowerBound`, 19C `TwoAdicConjugacyAndBohmSontacchi`, 19D `ConwayFractranAndStoppingBounds`, 19E `TaoSyracuseMarkovAndLogDensity`, 19F `KrasikovLagariasLPAndReachOne81`, 19G `EliahouHercherCyclesAndThreeNPlusD`, T17 `SharperThreeLogBaker`.
- **Lean module:** [`Collatz/Wave20/Wave20RedTeam.lean`](../../Collatz/Wave20/Wave20RedTeam.lean) — **34 public theorems**, 17 private lemmas, 1 small def, 1,127 lines, namespace `Collatz.Wave20C`. Single-file `lake env lean` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`: **0 errors, 0 warnings, 15.2 s wall, 7.45 GiB peak RSS**. Targeted imports only (five Wave 19 modules and Wave 20D). No `sorry`, `admit`, `native_decide` or custom `axiom`.
- **Axiom audit:** EOF `#print axioms` on all 34 public theorems. 27 use `[propext, Classical.choice, Quot.sound]`, 2 use `[propext, Quot.sound]`, 4 use `[propext]`, 1 uses no axioms. Nothing outside the standard three.
- **Exact script:** [`scripts/wave20_20c.py`](../../scripts/wave20_20c.py) — exit 0 under `timeout 30`, **118/118 checks** in 2.1 s, peak RSS 33 MiB, `int` / `Fraction` only, standard library only. It parses the audited `.lean` sources directly, including the eighteen packed tables of the 19F certificate.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three Wave 20C files were written. `lake build` was never run.
- **Not done:** the module is **not registered in `Collatz.lean`** (that file is outside this wave's write set), so `scripts/ci_audit.py` reports it as unreachable until a maintainer adds `import Collatz.Wave20.Wave20RedTeam`. The Elimination Filter rows below are proposals; `docs/STATUS.md` and `research/LEDGER.md` were not edited.
- **Evidence classes.** *Lean*: kernel-checked in the module above. *Script*: exact arithmetic in the script above. *Reading*: a statement about what a theorem says, taken from its source text and not separately mechanised.

## Headline findings

1. **"Every periodic point `n > 1` has at least 74 circuits" is false as worded; the exclusion set is `{1, 2, 4}`.** The points `2` and `4` are periodic points above `1` on the one-circuit trivial cycle (`trivial_cycle_periodic_points_above_one`). The 18B theorems themselves are correct because they assume `∀ k, iter k n ≠ 1`. The gap-free anchored form is `seventy_three_anchored_to_frozen_iter`: a positive periodic point of `Collatz.iter` is `1`, `2` or `4`, or its orbit has at least `74` circuits, `K ≥ 190,537`, `S ≥ 301,994`, period at least `492,531`, period exactly `1,027,712,276` if it has exactly `74` circuits, and no element below `6,174,023,680` (*Lean*).
2. **The non-flat `{(3,2), (4,2)}` band-strip swap bound of 18C excludes nothing.** Every standard pair over those seeds has determinant `S(u)K(v) − K(u)S(v) = 2`. Together with the sign condition `3^K < 2^S` and a quadratic Bernoulli estimate this gives `112·K·(3^{K(v)} − 2^{S(v)}) < 243·2^{S(v)}`, and since each circuit carries at least three odd steps the 18C conclusion holds *strictly*, for every number of swaps, with `BandWord` weakened to `l_n ≤ l_d` and `UnivBandSwapPrefixes` deleted (`nonflat_32_42_size_bound_holds_unconditionally`, *Lean*). This is the 17F `hunbal` phenomenon reappearing with determinant `2` in place of `1`. The hypothesis class is not empty and the alphabet reaches the `q_19` signature, so the `q_v`-pinning and `S`-unit parts of 18C are not vacuous.
3. **The `3n + 1` versus `5n + 1` Chernoff contrast of 18D compares two thresholds, not two maps.** The residue count `syrShortCount c K M` equals `Σ_{j ≥ K} C(M, j)` for every odd multiplier `c` (`syrShortCount_multiplier_blind`). So `5n + 1` has the same `(19/20)^K` decay at `M = ⌊1.5849625008·K⌋`, and `3n + 1` has the same "more than one half" at `M = 2K` (`chernoff_separation_is_a_threshold_not_a_map`). The map enters only through `log₂ 3 < 1.5849625008 < 2 < log₂ 5` (`chernoff_threshold_constants`). The threshold lies *above* `log₂ 3`, not below it.
4. **`escaping_set_zero_upper_density` does not bound the density of escaping integers.** Its membership hypothesis is `n ≤ syrIter K n`. If one odd integer escapes, then for every `K` there is an escaping odd integer with the same Syracuse orbit from step one that violates that hypothesis (`escaping_integers_outside_every_nondecreasing_cylinder`, via `x ↦ 4x + 1`). The theorem bounds the starting points that have not dropped by step `K`, which is the Terras/Everett statement. Zero density of the escaping set is an open problem and is not what is proved.
5. **Below explicit sizes the 19A, 19B and 19F power bounds say less than counting.** The Terras bound `3·N^{23/24}` is at least `N` for all `N ≤ 3^24`, the Korec bound `8·N^{24999/25000}` for all `N ≤ 2^75000` (*Lean*). The explicit 19B bound is below `1` until `N ≈ 1.0·10^28` and below what the kernel floor already certifies until `N ≈ 3.6·10^40`; for 19F the two crossings are `N = 176,572,984` and `N ≈ 8.0·10^19` (*Script*). Both exceptional counts equal `1` below the floor, and "count `= 1` for all `N`" (Terras) and "count `= N` for all `N`" (reach-`1`) are each equivalent to the conjecture (*Lean*).
6. **19A's concrete all-words envelope families are decided by the signature alone.** Their defining condition is `2·3^K ≤ 2^S`. Any nontrivial cycle with that property has `K > 10^10` (`doubling_gap_forces_odds_gt_1e10`), and the 18A pin then excludes the flat family for `a ≤ 4·10^9` and the non-flat family for `a ≤ 1.2·10^9`, for *every* word with that signature and with no alphabet, permutation or envelope hypothesis (19A proves `a ≤ 170` and `a ≤ 84`). The class sits at `2^S/3^K ≥ 2`, disjoint from the convergent corridor.
7. **The `3^k` LP ceiling has a one-line integer cause.** Summing 19F's dual inequalities over all residues prime to `3` gives `3·D·ΣQ + 3·E·|R| ≤ (A + 3·B)·ΣQ` (`krasikov_dual_cert_mass_inequality`), so any certificate with `E > 0` needs `3·D < A + 3·B`, which the exponent-`1` constraints `2A ≤ 3D`, `2B ≤ D` forbid. The `k = 11` certificate has `A + 3B = 3,081,706` against `3D = 3,000,000`. This is the integer core of Wave 21A's `krasikov_lp_all_k_strictly_below_one`, proved here directly on 19F's definitions.
8. **The 19F certificate is correct and tight.** All `118,098` inequalities were re-verified from the Lean source by an independent parser; the minimum slack is `0`, `max Q = Qmax`, and raising `A` or `B` by one breaks the scalar constraints (*Script*).

---

## Soundness and non-vacuity audit

Static audit (*Script*, section 0): no `sorry` / `admit` / `native_decide` / custom `axiom` / monolithic `import Mathlib` in any of the twelve audited files, and every public theorem in each has an EOF `#print axioms` line.

| Module | Public thms | Flagships audited | Verdict | Exact reach / limit found this wave | Class |
|---|---|---|---|---|---|
| 18A | 23 | `cycle_step_ratio_tight_pinning` | sound | The `10⁻¹⁰` pin is the engine behind findings 1 and 6. The density corollaries of 18A were not individually stress-tested. | structural foundation |
| 18B | 5 | `seventy_three_circuits_excluded`, `min_nontrivial_cycle_circuits_ge_74`, `collatz_no_nontrivial_cycle_le_73_circuits` | sound, anchored, non-vacuous | Hypotheses met at every length by the all-`(1,1)` word. Exclusion set is `{1,2,4}`. | structural foundation |
| 18C | 21 | `universal_smooth_multi_swap_sunit_reduction`, `mixed_sign_smooth_32_42_multi_swap_obstruction`, `five_n_plus_one_escape_drift_separation` | sound; one conclusion carries no information | Part 3 size bound follows from sign and determinant `2` (Test 9 fails). Parts 1–2 are cycle-equation identities with a non-empty sign-only class (Test 8 passes). Drift separation is `3 < 4 < 5`. | part structural, part dead end |
| 18D | 19 | `syracuse_short_sum_exact_binomial`, `escaping_and_cycle_prefix_exp_decay`, `escaping_set_zero_upper_density`, `five_n_plus_one_no_chernoff_decay`, `seventy_four_exponents_pinned` | sound; two names overstate | Count is multiplier-blind. "Zero upper density" is a cylinder count for non-decreasing prefixes. The `74`-circuit pin is exact. Header calls the pinned pair `q_20`; 17F and 19G index it `q_19`. | pin: structural; decay: literature benchmark |
| 19A | 16 | `terras_explicit_power_saving`, `korec_four_fifths_power_saving`, `korec_general_power_saving`, `two_circuit_all_words_concrete_infinite_families` | sound, anchored | Counts range over all `n ∈ [1, N]` with frozen `Collatz.iter`. `n = 1` is always counted. Bounds trivial below `3^24` and `2^75000`. Envelope families signature-only. | literature benchmark; envelope families dead end |
| 19B | 12 | `collatz_reaches_one_power_lower_bound_78`, `sublinear_reach_one_barrier_on_five_n_plus_one` | sound | Count equals `N` below the floor. Explicit constant about `1.4·10⁻²²`. | literature benchmark |
| 19C | 18 | `bohm_sontacchi_equivalence`, `every_nat_two_adic_limit_of_rational_cycles`, `terras_compressed_bridge`, `no_nontrivial_cycle_period_le_five` | sound | Equivalence is for odd `n` and holds trivially at `n = 1`. Period range `L ≤ 5` superseded by `L ≥ 246,266`. `five_known_int_collatz_cycles_certified` certifies the five known cycles and does not assert the list is complete (*Reading*). | bridge: structural; density theorem: obstruction |
| 19D | 17 | `conway_counter_machine_to_fractran`, `conway_universal_collatz_reach_one` | sound | Compiled maps are homogeneous and fix `1`. `CMWellFormed` asks only for a non-empty program with in-range jump targets. Minsky universality and undecidability are not formalised (*Reading*). | literature benchmark |
| 19E | 15 | `tao_stationary_measure_mod_3_and_9_explicit`, `log_density_zero_collatz_step_preimage` | sound | `taoMu 1`, `taoMu 2`, `syr5Mu` recomputed from Tao's definition (*Script*). Log-density lemma is for each fixed `k`; Tao's almost-all theorem is not formalised (*Reading*). | literature benchmark |
| 19F | 12 | `krasikov_lagarias_cert11_verified`, `krasikov_lagarias_reach_one_power_lower_bound_84` | sound, certificate re-verified | Stated for all `N ≥ 1`, no `N = 1` gap. Tables are `private def` rather than `private noncomputable def` (AGENTS.md rule 5). File name says `ReachOne81`; flagship is `0.84`. Duplicates 19B's `ReachesOne` / `reachOneCount` (equal by `rfl`). | literature benchmark |
| 19G | 15 | `unconditional_frozen_cycle_length_ge_492531`, `eliahou_hercher_barina_cycle_length_ge_186_billion` | sound | `186,265,759,595` is conditional on `RawFloor 71`. Docstring advertises `x_max ≥ 2^71 + 144,114,863,981`; the statement proves `…980`. `collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one` is an equivalent reformulation with no new leverage (*Reading*). | structural foundation |
| T17 | 56 | `t17_gap_to_floor`, `t17_bit_loss_wall` | sound, self-limited | Static audit and reading only. Its own wall theorems state that the bound does not reach `2^71`. | permanent theory |

---

## Strike 1 — Waves 18A–18D

### 1a. Anchoring of the 74-circuit bound (18A, 18B, 18D)

`collatz_no_nontrivial_cycle_le_73_circuits` assumes `∀ k, iter k n ≠ 1`. The audit question was whether "periodic point `n > 1`" can replace that hypothesis. It cannot: `iter 3 2 = 2` and `iter 3 4 = 4`.

| Theorem (*Lean*) | Statement |
|---|---|
| `periodic_point_reaching_one_is_trivial` | `0 < p`, `iter p n = n`, orbit meets `1` ⟹ `n ∈ {1, 2, 4}` |
| `seventy_three_anchored_to_frozen_iter` | positive periodic `n` ⟹ `n ∈ {1,2,4}`, or `≥ 74` circuits ∧ `K ≥ 190,537` ∧ `S ≥ 301,994` ∧ `p ≥ 492,531` ∧ (`74` circuits ⟹ `p = 1,027,712,276`) ∧ every orbit element `≥ 6,174,023,680` |
| `frozen_short_period_is_trivial` | period `< 492,531` ⟹ `n ∈ {1, 2, 4}` |
| `seventy_three_flagship_hypotheses_nonvacuous` | for every `m ≥ 1` the all-`(1,1)` word of length `m` is a non-empty closed path at `1` |

**Limit.** The period bound `492,531` is `190,537 + 301,994`; it moves only when the kernel floor or the odd-step floor moves.

### 1b. Tests 8, 9 and 10 on the non-flat `{(3,2), (4,2)}` multi-swap theorems (18C)

| Test | Result | Evidence |
|---|---|---|
| Test 8 (sign-only class non-empty) | **passes** | `u = (3,2)`, `v = (3,2)(4,2)`: `3^10 < 2^16`, `2^11 < 3^7` (*Lean*); 7 of 4,095 enumerated pairs lie in the class (*Script*) |
| Test 9 (hypothesis deletion) on the band-strip size bound | **fails** | conclusion holds strictly with `BandWord` reduced to `l_n ≤ l_d` and `UnivBandSwapPrefixes` removed, for every swap count (*Lean*) |
| Test 10 (convergent reach) | **passes at signature level** | `3·67,557,657 + 4·48,725,102 = 397,573,379` and `5·67,557,657 + 6·48,725,102 = 630,138,897` (*Lean*) |

The chain of *Lean* facts is `standardPair_32_42_det_two` → `nonflat_32_42_neg_v_gap_lt` → `nonflat_32_42_size_bound_holds_unconditionally` → `mixed_sign_32_42_band_strip_bound_is_silent`. On the enumerated class the left side `112·|w|·gap / 2^{S(v)}` never exceeds `38.1` against the bound `81` (*Script*).

**Limit.** Test 10 was checked for the signature only. Whether a positive-sign standard pair with negative `v` exists at the `q_19` signature was not checked.

### 1c. Test 12 on the escape statements (18C, 18D)

- `five_n_plus_one_escape_drift_separation` (18C) is a genuine named-constant separation: `4y ≤ 3x + 1 < 4x` against `4y = 5x + 1 > 4x`. It is the inequality `3 < 4 < 5` (*Reading*).
- `five_n_plus_one_no_chernoff_decay` (18D) passes Test 12 only through its choice of threshold. See headline finding 3.
- `escaping_set_zero_upper_density` (18D) is `∀ ε, ∃ K` over a fixed-`K` cylinder, and never mentions `Escapes`. See headline finding 4.

**Limit.** The counting side of 18D carries no information about the multiplier. Any use of it must bring the drift constant in from outside.

---

## Strike 2 — Wave 19A

### 2a. Exactness and anchoring of the density statements

`terrasBadCount N` and `korecBadCount p q N` are cardinalities of filters on `Finset.Icc 1 N` defined with frozen `Collatz.iter`. There is no hidden hypothesis, residue restriction or lower cut-off.

| Theorem (*Lean*) | Statement |
|---|---|
| `one_is_always_terras_and_korec_bad` | `1` has no finite stopping time and never drops below `1^p` |
| `terras_and_korec_bad_counts_eq_one_below_floor` | `1 ≤ N < 6,174,023,680` ⟹ both counts equal `1` (Korec for every `p ≥ 1`) |
| `terrasBadCount_eq_one_iff_conjecture` | `(∀ N ≥ 1, terrasBadCount N = 1) ↔ Collatz.Conjecture` |
| `terras_korec_bounds_are_trivial_below_thresholds` | counts `≤ N`; `N ≤ 3·N^{23/24}` for `N ≤ 3^24`; `N ≤ 8·N^{24999/25000}` for `N ≤ 8^25000` |

Consequence for `cycle_min_and_escaping_tail_in_korec_exceptional`: its conclusions `1 ≤ terrasBadCount N` and `1 ≤ korecBadCount 4 5 N` hold for every `N ≥ 1` because of `n = 1`. They do not detect a cycle minimum.

### 2b. Korec's exponent wall

`korec_exponent_wall` (*Lean*): for `K ≥ 1`, `q ≥ 1` and `2^{2p} ≤ 3^q`, more than half of the odd residue classes mod `2^{2K+1}` have `syrValSum ≤ 2K`, and every odd `n ≥ 4^K` in such a class has `n^p < (syrIter K n)^q`. The second half is Wave 20D's `korec_cylinder_entropy_wall`; this wave adds the measure of the class. `4/5` is above the wall (`2^8 > 3^5`), `19/24` is below it (`2^38 ≤ 3^24`).

**Limit.** This is a wall for `K`-step cylinder counting. It is not a statement that orbits fail to drop further.

### 2c. Tests 8 and 10 on the envelope families

| Family | Signature | Pin window (*Lean*) | With `2·3^K ≤ 2^S` (*Lean*) | 19A range |
|---|---|---|---|---|
| flat `{(2,1),(1,1)}` | `(2a + b, 3a + 2b)` | `1,699,250,014·a < 4,150,374,993·b` and `4,150,374,992·b < 1,699,250,016·a`; `a ≠ 1` | `a > 4·10^9` (least admissible `a = 4,150,374,993`, *Script*) | `a ≤ 170` |
| non-flat `{(4,2),(3,2)}` | `(4a + 3b, 6a + 5b)` | `3,398,500,028·a < 2,451,124,979·b` and `2,451,124,976·b < 3,398,500,032·a`; `a ≠ 1` | `a > 1.2·10^9` (least admissible `a = 1,225,562,489`, *Script*) | `a ≤ 84` |

Test 8 passes (`a = 1`, `b = 3`: `3^5 < 2^9`, `486 ≤ 512`). Test 10 fails: the `q_19` signature is a member of the flat signature family (`a = 165,007,861`, `b = 67,557,657`) but violates the doubling condition, because a convergent has `2^S/3^K` within `10⁻¹⁰` of `1`.

**Limit.** The envelope mechanism needs a multiplicative gap of `2`. The corridor has a gap below `1 + 10⁻⁹`.

---

## Strike 3 — Waves 19B–19G

### 3a. Reach-`1` counts (19B, 19F)

| Theorem (*Lean*) | Statement |
|---|---|
| `reachOneCount_eq_self_below_floor` | `N < 6,174,023,680` ⟹ `reachOneCount N = N` |
| `reachOneCount_eq_self_iff_conjecture` | `(∀ N, reachOneCount N = N) ↔ Collatz.Conjecture` |
| `duplicate_reach_one_counts_agree` | the 19B and 19F counts are the same function |

| Explicit bound (*Script*) | first `N` with bound `≥ 1` | first `N` where it exceeds the floor count |
|---|---|---|
| 19B, `cTree78·N^{39/50}` | `10,067,460,488,797,990,850,807,895,026` | `≈ 3.59·10^40` |
| 19F, `cKL84·N^{21/25}` | `176,572,984` | `79,866,140,412,144,953,207` |

`cKL84` is the constant 19F proves for the count of reach-`1` integers prime to `3`; the flagship existentially quantifies its constant.

### 3b. The `3^k` difference-inequality barrier (19F)

| Theorem (*Lean*) | Statement |
|---|---|
| `krasikov_dual_cert_mass_inequality` | `k ≥ 2`, dual inequalities on `nonMult3Set k` ⟹ `3·D·ΣQ + 3·E·|R| ≤ (A + 3·B)·ΣQ` |
| `krasikov_lp_saturates_below_exponent_one` | with `E > 0`: `3·D < A + 3·B`, `3·E·|R| ≤ (A + 3·B − 3·D)·ΣQ`, and not both `2A ≤ 3D` and `2B ≤ D` |
| `krasikov_cert11_mass_margin` | `3,000,000 < 3,081,706`; the certified table obeys the mass inequality |

In terms of the exponent the excess is `(3/2)^α + 3·2^{−α} − 3`. It is positive for `α < 1`, zero at `α = 1` and at `α = 2`, negative between. The mass inequality alone therefore rules out `1 ≤ α ≤ 2`; exponents above `2` are ruled out by the trivial count bound, which is how Wave 21A closes the full range (*Reading*).

Why the method cannot reach density one (*Script*): the `k = 2` dual weighted inequality holds, for twelve pseudo-random weight vectors and every `x < 2000`, for the counting function of the backward tree of `5`, a backward-closed set that omits `1, 2, 4, 8, 16`. It fails on a set that is not backward closed. The inequalities use backward closure only, so they hold equally for the basin of any other cycle or of a divergent orbit if one existed.

**Limit.** The barrier is a property of the inequality system, not of the certificate size. Larger `k` moves the exponent toward `1` and never to it.

### 3c. Böhm–Sontacchi and the `2`-adic density obstruction (19C)

- `bohm_sontacchi_equivalence` is correct for odd `n`. At `n = 1` its right side is met by `L = 2`, `k = 1`, `d = 0` (`bohm_sontacchi_trivial_instance`). The periodic points `2` and `4` are outside its scope.
- `two_adic_congruences_cannot_separate_rational_cycles` (*Lean*) restates the density theorem as an obstruction: for every `n` and `K ≥ 1` there is a positive Bernstein rational periodic point with odd positive denominator that agrees with `n` modulo `2^K`.
- `compressed_cycle_period_ge_246266` (*Lean*): a positive periodic point of the compressed map is `1`, `2`, `4`, or has compressed period at least `246,266`.

**Limit.** Any argument that reads a parity-vector prefix, or finitely many binary digits, applies to a rational cycle.

### 3d. Conway universality (19D)

`conway_compiled_maps_are_never_the_frozen_map` (*Lean*): for every well-formed machine `M`, `genCollatzStep (conwayCollatz M) 1 = 1` and `b ≡ 0`, while `Collatz.step 1 = 4` and `standardCollatz.b 1 = 2`; so no compiled map equals `Collatz.step`.

**Epistemic boundary.** 19D proves a reduction from `cmHalts` to reach-`1` for homogeneous generalized Collatz maps. It does not formalise that two-counter machines are universal, and it transfers nothing to the frozen map.

### 3e. Constants of 19E and 19G (*Script*)

- `taoMu 1 = (0, 1/3, 2/3)`, `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)` and `syr5Mu = (0, 1/15, 2/15, 8/15, 4/15)` were recomputed from Tao's Syracuse random variable and match the Lean source.
- Convergents of `log₂ 3` through `q_13 = 190,537` were verified with exact powers; `q_19`, `q_21`, `q_22`, `q_23` follow from the recurrence with determinant `±1` (not independently verified by powers at that size).
- `72,057,431,991 = q_21 + q_22`, `114,208,327,604 = p_21 + p_22`, sum `186,265,759,595`. Conditional on `RawFloor 71`.

---

## Updated Elimination Filter

Rows marked *new* are proposed additions to Section 1 of [`docs/STATUS.md`](../../docs/STATUS.md). Rows marked *sharpened* already exist there and gain a theorem.

### Dead

| Route | Why it fails | Theorem(s) in `Wave20RedTeam.lean` | Status |
|---|---|---|---|
| Band-strip `t`-swap size bounds on the non-flat `{(3,2),(4,2)}` alphabet | Determinant `2` and the sign give the bound; the cycle, band and prefix hypotheses are not used | `standardPair_32_42_det_two`, `nonflat_32_42_neg_v_gap_lt`, `nonflat_32_42_size_bound_holds_unconditionally` | *new* (extends the `hunbal` row) |
| Short-valuation / Chernoff residue counts as a `3n + 1`-specific mechanism | The count is the same binomial tail for every odd multiplier | `syrShortCount_multiplier_blind`, `chernoff_separation_is_a_threshold_not_a_map` | *new* |
| Density of the escaping set from fixed-`K` non-decreasing cylinders | `x ↦ 4x + 1` moves every escaping orbit out of the cylinder | `escaping_integers_outside_every_nondecreasing_cylinder` | *new* |
| Two-circuit all-words envelopes with a doubling gap | Decided by `(K, S)`; needs `K > 10^10`; disjoint from the corridor | `doubling_gap_forces_odds_gt_1e10`, `envelope_families_are_signature_only` | *new* |
| Power-saving density bounds read as progress below their crossing size | Weaker than counting for `N ≤ 3^24`, `N ≤ 2^75000`; weaker than the floor until `10^19`–`10^40` | `terras_korec_bounds_are_trivial_below_thresholds`, `reachOneCount_eq_self_below_floor` | *new* |
| Conway / FRACTRAN universality as leverage on the frozen map | Compiled maps are homogeneous and fix `1` | `conway_compiled_maps_are_never_the_frozen_map` | *new* |
| `3^k` Krasikov–Lagarias LP at `α ≥ 1` | Mass inequality `3D < A + 3B` | `krasikov_dual_cert_mass_inequality`, `krasikov_lp_saturates_below_exponent_one` | *sharpened* (Wave 21A row) |
| Finite `2`-adic congruence and parity-prefix arguments | Positive rational cycles are dense modulo every `2^K` | `two_adic_congruences_cannot_separate_rational_cycles` | *sharpened* (Wave 19C/20D row) |
| Pure cylinder counting below `log₂ 3 / 2` | Wall class has density above one half | `korec_exponent_wall` | *sharpened* (Wave 20D row) |
| Reformulations equivalent to the conjecture | "Terras count `= 1`", "reach-`1` count `= N`", reduced Böhm modulus `> 1` are restatements | `terrasBadCount_eq_one_iff_conjecture`, `reachOneCount_eq_self_iff_conjecture` | *new* |

### Alive

| Route | Why it survives | Tests passed |
|---|---|---|
| Cycle-equation `q_v`-pinning and `S`-unit reduction on non-flat alphabets (18C parts 1–2) | Uses the cycle equation; sign-only class non-empty; alphabet reaches `q_19` | 8, 10 (signature level) |
| The `74`-circuit shard at the single pinned signature `(397,573,379, 630,138,897)` | 18D reduces `m = 74` to one explicit `(K, S)`; nothing here weakens it | 8, 10 |
| Signature pin as a filter | Pin width scales like the reciprocal of the floor; every signature family outside the window dies without word-level work | not tested this wave |
| Tao renewal coupling that uses the drift constant | Must bring in `3 < 4` explicitly; the counting side alone is multiplier-blind | pending Test 14 |

### Acceptance tests added by this wave

- **Test 14 (multiplier-blindness).** Replace `3` by another odd multiplier in every counting lemma. If the count does not change, the lemma carries no information about the map and the claimed separation must be located in an explicit constant.
- **Test 15 (crossing size).** For an asymptotic bound with explicit constant, compute the first `N` at which it beats the trivial bound and the first `N` at which it beats what the kernel floor certifies. Report both.
- **Test 16 (signature-only).** For a word-level exclusion, check whether the 18A pin already excludes the signature `(K, S)`. If it does, the word-level hypotheses are not doing the work.
- **Test 17 (backward closure).** A statement about the escaping set or a basin must be invariant under `x ↦ 2x` and `x ↦ 4x + 1`. A hypothesis class that is not invariant is a statement about starting points, not about the set.

---

## Top 3 next attacks

1. **Close `m = 74` on the one pinned signature.** 18D leaves exactly `(K, S) = (397,573,379, 630,138,897)`, period `1,027,712,276`. Apply the cycle equation (18C `q_v`-pinning, `S`-unit reduction) to that single signature. Tests 8 and 10 hold by construction, since the signature is a positive-sign convergent. Success would move the anchored bound in finding 1 from `74` to `75`.
2. **Raise the kernel-checked floor.** Every quantitative statement audited here scales with `6,174,023,680`: the pin width, `K ≥ 190,537`, the period bound, and the crossing sizes of Test 15. A floor near `10^12` would exclude `K = 190,537` and move the odd-step floor to the next convergent from above, `q_15 = 10,781,274`. The `10^12` figure is an estimate from the approximation quality `1/(q_13·q_14)` of `301994/190537` and was not checked.
3. **A density statement that passes Tests 14 and 17.** State the Tao renewal step with the drift constant as an explicit hypothesis and with a hypothesis class closed under `x ↦ 2x` and `x ↦ 4x + 1`. This is the part of STATUS target 4 that the multiplier-blind count cannot supply.
