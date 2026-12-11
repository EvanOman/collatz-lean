# Technical Status Dossier & Open PR Roadmap

> **Current Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN** — neither proved nor disproved.
>
> **Verified Baseline:** **5,913 kernel-checked public theorems** across **132 primary Lean 4.36.0 + Mathlib4 modules** (+ 271 zero-import/pure-core shard files = **403 Lean files**; standalone `Collatz/Theory/` = **1,174 permanent theorems**), unified `lake build` passing with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and every EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.

---

## 1. The Elimination Filter (Formally Killed Proof Routes)

Before proposing a new theorem or proof strategy, check this table. Every mechanism below has been **formally refuted or bounded inside Lean 4** (typically via sign-symmetric control maps such as `3n - 1`, `3n + d`, `5n + 1`, or explicit countermodels):

| Killed / Sealed Proof Mechanism | Why It Fails | Key Lean Theorem(s) | Module |
|---|---|---|---|
| **Four-property density route** (positivity + modular irreducibility + Tao 1.3 + KL `0.84`) | All 4 properties hold simultaneously for `3n - 1`, which has nontrivial cycles `5` and `17` | `tao_theorem_1_3_minus`, `four_property_route_sealed`, `minus_no_thin_class` | [`Wave12/SignSensitiveTaoAndThinClass.lean`](../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean) |
| **Pure finite-quotient / 2-adic / Mahler spectral gaps** | `3n + 1`, `3n - 1`, and `3n + 5` have conjugate transfer operators and identical Mahler eigenvalues `2^{k-1}(1+3^{-k})` | `two_adic_sign_involution_conjugacy`, `no_dilation_invariant_proof`, `Phi_nowhere_differentiable` | [`Wave10/TwoAdicConjugacyAndTransfer.lean`](../Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean), [`Wave10/Wave10RedTeam.lean`](../Collatz/Wave10/Wave10RedTeam.lean) |
| **Finite-modulus residue filters & fixed-horizon joining** | No finite-modulus residue filter separates `3n + 1` from cycling `3n + d` maps; no bounded joining horizon exists | `no_residue_filter_separates`, `no_uniform_standard_join_horizon`, `no_bounded_residueMonotone_descent` | [`Wave12/Wave12RedTeam.lean`](../Collatz/Wave12/Wave12RedTeam.lean), [`Wave1/ReverseTree.lean`](../Collatz/Wave1/ReverseTree.lean), [`Wave1/AdversarialBarriers.lean`](../Collatz/Wave1/AdversarialBarriers.lean) |
| **Finite-depth backward root-tree invariants** | Any invariant computed from a depth-`D` root tree agrees with a non-coalescing graft fixing `c > max(B, 2^71)` | `finite_depth_root_tree_blind`, `positivity_block_is_label_dependent` | [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean) |
| **Searching for a nontrivial `k`-automaton for `Basin(1)`** | Exact equivalence (`Collatz.Conjecture ↔ IsKAutomatic k collatzInd`), but circular: an automaton exists iff it is the trivial positivity indicator | `kAutomatic_iff_trivial_indicator`, `scaled_root_basin_automatic_iff`, `periodic_classifier_cannot_separate_counterexample` | [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean) |
| **Base-6 local cellular automaton / blind Lyapunov ranks** | Zero-carry base-`2p` locality and light-cone package hold identically for `3n - 1` and `5n + 1` | `locality_barrier`, `no_blind_lyapunov`, `window_sign_blind` | [`Wave10/BaseSixCAAndWavefrontForcing.lean`](../Collatz/Wave10/BaseSixCAAndWavefrontForcing.lean), [`Wave10/Wave10RedTeam.lean`](../Collatz/Wave10/Wave10RedTeam.lean) |
| **Chamberland entire Fatou/Julia sign asymmetry alone** | Perturbing `f(x) + λ sin(πx)` at `λπ ≈ 2.075` flips every positive cycle repelling and every negative cycle attracting | `perturbed_fatou_julia_sign_reversal`, `chamberland_critical_points_infinite_and_unbounded_values` | [`Wave11/Wave11RedTeam.lean`](../Collatz/Wave11/Wave11RedTeam.lean), [`Wave11/AnalyticAndUndecidability.lean`](../Collatz/Wave11/AnalyticAndUndecidability.lean) |
| **Naive ABC triple & single-block Ideal Waring** | Effective T8 two-log beats naive ABC by `10^8169×` at `K = 190,537`; multi-circuit Waring ceilings hold unconditionally and fail to separate `3n+5`/`3n+13` | `abc_triple_weaker_than_t8`, `multi_circuit_waring_valley_ceiling_unconditional`, `waring_blind_countermodels` | [`Wave11/Wave11RedTeam.lean`](../Collatz/Wave11/Wave11RedTeam.lean), [`Wave12/Wave12RedTeam.lean`](../Collatz/Wave12/Wave12RedTeam.lean) |
| **Quotient-gap CRT filter (`F < crtMinQ·D`) & small-prime evasion** | Silent on the entire convergent-close flat-word corridor (`5D ≤ 3^{K-k₀}`); arbitrarily close signatures satisfy `D ≡ 1 (mod p)` for all primes with `(p-1) ∣ L` | `crt_gap_filter_systematic_failure`, `crt_gap_filter_failure_census_primes`, `valley_mod_gap_iff_not_dvd` | [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean) |
| **Binary–ternary reset-color / bounded-lookahead rewriting** | 130-step `27 → 890` trace kills reset-color relative ranks for all 11 rules in all dimensions & arbitrary state spaces; bounded lookahead leaves an uncovered odd ray | `no_reset_color_relative_rule`, `uncovered_rank_ray` | [`Wave5/Wave5RedTeam.lean`](../Collatz/Wave5/Wave5RedTeam.lean), [`Wave6/StatefulRewritingAndTiles.lean`](../Collatz/Wave6/StatefulRewritingAndTiles.lean), [`Wave7/Wave7RedTeam.lean`](../Collatz/Wave7/Wave7RedTeam.lean) |
| **Matveev-shape / naive 3-log bounds vs. 2-circuit pair wall** | Matveev-shape 3-log and T14/T15 3-log (`κ ≥ 405`) cannot beat T13's `1.5584` base (requires height exponent `κ < 11.1`) | `matveev_shape_no_gain`, `three_log_height_exponent_wall_large`, `three_log_no_gain_over_pair_wall` | [`Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](../Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean), [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean) |
| **Pure Method-B per-cut coupling on `r = 4` alternating `(-,+,-,+)`** | Perron eigenvalue `log₂(3/2)·(1 + √2) > 1.41 > 1` blocks pure per-cut Method-B defect upper bounds | `four_perturbation_alternating_barrier` | [`Wave15/MultiPerturbationExclusion.lean`](../Collatz/Wave15/MultiPerturbationExclusion.lean) |
| **Fixed-base scalar envelopes for arbitrary `m`** | Any fixed base `β > 1` leaves finite circuit ceilings even at `2^71` (`t14_no_gain_below_163`, `roth_wall_at_two_pow_71`) | `circuit_ceiling_finite`, `roth_wall_at_two_pow_71`, `t14_no_gain_below_163` | [`Wave12/Wave12RedTeam.lean`](../Collatz/Wave12/Wave12RedTeam.lean), [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean) |
| **Raney all-sign closure & fixed-`r`/`q` as corridor route** | Exact Raney ceiling `r ≤ 2 log₂(K₀ + 1) + 1` (`17` at `190,537`, `43` at `72.05B`) is logarithmic in `K₀`, while the flat corridor requires `0.4146·K₀` | `fixed_r_blind_to_flat_corridor`, `raney_logarithmic_r_ceiling`, `raney_fails_above_17_at_190537`, `raney_fails_above_43_at_barina` | [`Wave16/Wave16RedTeam.lean`](../Collatz/Wave16/Wave16RedTeam.lean), [`Wave17/Wave17RedTeam.lean`](../Collatz/Wave17/Wave17RedTeam.lean) |
| **`D_Z(v) < 0` swap size bounds & vacuous `hunbal` exclusions** | On positive-sign Christoffel pairs, unimodularity forces `K(3^{K(v)} - 2^{S(v)}) < 2^{S(v)}`, emptying `hunbal` by sign alone (caught in Wave 17F; 17C/17E `hunbal` corollaries are NOT counted as cycle exclusions) | `christoffel_neg_v_gap_lt`, `multi_swap_unbalanced_v_hypotheses_unsatisfiable`, `convergent_pairs_are_silent` | [`Wave17/Wave17RedTeam.lean`](../Collatz/Wave17/Wave17RedTeam.lean) |
| **Qualitative 2-adic / aperiodicity escape arguments** | Infinite positive-defect circuits & aperiodicity hold verbatim for EVERY `(d+2)n + 1` map (including `5n + 1`, which cycles at `13`); `3n - 1` has expanding periodic tails `5, 17` | `no_expanding_periodic_tail_ctl`, `five_n_plus_one_escape_analogs`, `three_n_minus_one_expanding_periodic_tail` | [`Wave17/Wave17RedTeam.lean`](../Collatz/Wave17/Wave17RedTeam.lean) |
| **Pure `2`-adic cylinders beyond Korec's `log₂(3)/2` wall** | Every `n ∈ ℕ` is a `2`-adic limit of positive rational `3n + 1` cycles, and fitting `2^S ≤ N` cylinders (`S ≤ 2K`) satisfy `(syrIter K n)^q > n^p` for all `p/q ≤ log₂(3)/2` | `every_nat_two_adic_limit_of_rational_cycles`, `korec_cylinder_entropy_wall` | [`Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`](../Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean), [`Wave20/SyracusePushforwardAndSpectralGap.lean`](../Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean) |
| **Sub-linear reach-1 lower bounds (`α < 1`) & `p`-adic Fourier decay alone** | Even at `α = 0.86`, both nontrivial cycle basins `{5}` and `{17}` of `3n - 1` individually grow `≥ c · N^{43/50}`; on `5n + 1`, three disjoint basins grow `≥ c · N^{1/4}` (`5n + 1` LP has universal `< 0.652` ceiling); `ℤ₅` Fourier decay `(17/45)^m` is *faster* than `ℤ₃`'s `(5/9)^m` | `krasikov_lagarias_minus_basin5_86`, `krasikov_lagarias_minus_basin17_86`, `sublinear_reach_one_barrier_on_five_n_plus_one`, `three_vs_five_adic_fourier_parity` | [`Wave22/KrasikovThirteenAndComparativeLP.lean`](../Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean), [`Wave19/ReachOnePowerLowerBound.lean`](../Collatz/Wave19/ReachOnePowerLowerBound.lean), [`Wave20/TaoThreeAdicMeasureAndFourier.lean`](../Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean) |
| **Corridor sharding beyond `m = 75`, 3-log Baker at `2^71` & `3^k` LP at `α ≥ 1`** | Corridor costs jump `×5.6` at `m = 76` (`229` CPU-h); T18's `1.98M n^2 H` 3-log bound sits `6.44×10^8×` above `2^71`; real primal weak duality proves NO `3^k` Krasikov–Lagarias LP (`∀ k ≥ 2`) can reach `α ≥ 1` | `corridor_shard_scaling_wall`, `t18_bit_loss_wall`, `krasikov_lp_all_k_strictly_below_one_real` | [`Wave17/Wave17RedTeam.lean`](../Collatz/Wave17/Wave17RedTeam.lean), [`Theory/SharperZeroEstimateAndFeldman.lean`](../Collatz/Theory/SharperZeroEstimateAndFeldman.lean), [`Wave22/KrasikovThirteenAndComparativeLP.lean`](../Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean) |
| **Carry-free `𝔽_2[t]` / parity-vector / degree-boundedness arguments** | Carry-free `3n + b` (`b = 13, 31, 35`) in `𝔽_2[t]` has zero divergence, exact `X`-adic parity bijection, and exact Böhm–Sontacchi equations yet certified nontrivial primitive cycles; carry-free `5n + 1` has infinitely many primitive cycles of every period `2^m` | `carry_blindness_barrier`, `ffStepB_certified_nontrivial_cycles`, `ffStep5_infinitely_many_primitive_cycles` | [`Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean) |
| **Universal AP sufficiency / backward-tree transitivity alone** | Monks AP sufficiency & backward-tree transitivity hold identically on `3n - 1` and `5n + 1`, where every arithmetic progression `A ℕ + B` hits all three disjoint basins infinitely often | `ap_sufficiency_basin_mixing_barrier`, `three_n_minus_one_ap_hits_all_three_basins`, `five_n_plus_one_ap_hits_all_three_basins` | [`Wave22/MonksAPSufficiencyAndInverseSemigroup.lean`](../Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean) |
| **Wave 18C band-strip sign-only bounds, 18D threshold comparisons & Terras horizon counts** | 18C's non-flat `{(3,2),(4,2)}` band-strip bound is sign-only silent (same 17F `hunbal` effect; `q_v`-pinning & `S`-unit parts remain non-vacuous); 18D Chernoff compares thresholds not maps; `escaping_set_zero_upper_density` counts non-dropping starts by horizon (`x ↦ 4x + 1` shifts escaping orbits) | `mixed_sign_32_42_band_strip_bound_is_silent`, `chernoff_separation_is_a_threshold_not_a_map`, `seventy_three_anchored_to_frozen_iter` | [`Wave20/Wave20RedTeam.lean`](../Collatz/Wave20/Wave20RedTeam.lean) |

---

## 2. High-Leverage Open PR Targets

All Wave 15 targets AND Wave 17F/Wave 20 targets #1 (all-`K` convergent 1-swaps), #2 (first non-vacuous linear-density exclusion — up to 47% of odd steps at `q_21`), #3 (`q_7 = (306, 485)` zero-Baker exclusion), #5 (3D Bézout `n^2 H` + Feldman normalization), and #6 (surpassing KL `0.84` to `0.86` + all-`k` real `< 1` wall) are now **CLOSED**. The next high-leverage open targets pass the full Wave 17F + Wave 20C Elimination Filter ([`research/wave20/20c-redteam-waves18-19.md`](../research/wave20/20c-redteam-waves18-19.md)):

1. **Extend Linear-Density Window Exclusions Beyond 50% (Whole-Word & Two-Window Flat Rearrangements):**
   - Wave 20B (`christoffel_half_window_no_cycle`) excluded all flat rearrangements of a prefix window up to half the odd steps of `v` (`47%` at `q_21`, `≥ 2^{525M}` words) by bounding the cycle residue `< D`.
   - **PR Goal:** Push past the single half-`v` window to two-window / global bounded-discrepancy flat rearrangements (e.g., all flat words within bounded `L^∞` mechanical discrepancy `≤ B` from a Christoffel word, or `> 50%` window rearrangements), accompanied by explicit Tests 8–10 witnesses.
   - *Relevant files:* [`Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean`](../Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean), [`Collatz/Wave20/Wave20RedTeam.lean`](../Collatz/Wave20/Wave20RedTeam.lean).

2. **Pointwise Super-Polynomial `3`-Adic Fourier Decay (`|\widehat{\mu}_m(\xi)| \le C_A m^{-A}`) & Quantitative Tao Renewal Coupling:**
   - Waves 20A, 20D, and 21C proved exact Eq. (6.1) cube-root-of-unity fiber-folding, uniform `≤ 1/√3`, strict primitive drops `≤ 1/7` (`m ≥ 2`), `≤ 1/15` (`m ≥ 3`), `≤ 1/31` (`m ≥ 4`), and Stage-1 → Stage-2 log-weight transfer.
   - **PR Goal:** Formalize Tao (2022) §7 pointwise `m^{-A}` decay on primitive frequencies `3 ∤ ξ` cleanly in the new Wave 20–21 pipeline and tighten explicit `3`-adic renewal constants.

3. **Asymptotic Krasikov–Lagarias `lim_{k → ∞} α*(k)` Separation (Does `α*(k) → 1` or `< β < 1`?):**
   - Wave 22A proved `α*(13) > 0.86` (`0.8630`), tight `0.01`-wide brackets for `k = 2..8`, `∀ k ≥ 2, α*(k) < 1`, and a universal `< 0.652` ceiling for `5n + 1`.
   - **PR Goal:** Either prove a uniform `k`-independent primal ceiling `α*(k) ≤ β < 1` for `3n + 1` (resolving Krasikov–Lagarias 2003's asymptotic question negatively) OR prove `lim_{k → ∞} α*(k) = 1` constructively via explicit lifting/mixing dual families.

4. **Push `P^+(2^S - 3^K)` & Multi-Prime `p`-Adic Obstructions Past `1013` / Beyond Smooth Denominators:**
   - Wave 22D proved `P^+(2^S - 3^K) ≥ 1013` unconditionally on frozen `Collatz.iter` (using T19 + T20 + 2D Gauss lattices, zero shards).
   - **PR Goal:** Handle Wieferich primes (`1093`, `3511`), tighten T20's `p`-adic Baker constant `192 (p-1)(p-2)` toward linear-in-`p` Yu-style bounds, or combine `p`-adic valuations across multiple primes with Archimedean sign/cycle-numerator divisibility `D ∣ C_w` (which breaks `3n + 1` vs `3n - 1` sign symmetry!).

5. **3-Log Baker Polynomial-Degree Push (`n^2 H → n H`) & Explicit Binary-Carry Coupling on Frozen `Collatz.iter`:**
   - T18 reached `1,980,000 n^2 H` (`n = 76`, still `6.44×10^8×` above `2^71`); Wave 22B proved `> 58.49%` MSB-carry density on nontrivial cycles and `≥ 1/3` MSB-carry rate on divergent peaks.
   - **PR Goal:** Push T18 toward `n H` via Matveev-style multi-zero / Kummer-descent estimates, or couple Wave 22B's integer MSB-carry conservation directly to `2`-adic / base-6 carry automata to rule out structured carry-sparse divergence or cycle classes.

---

## 3. Complete Thematic Index of All 132 Primary Lean Modules (+ 271 Shard Files = 403 Files)

### A. Core Target (2 modules)
| Module | Role |
|---|---|
| [`Collatz/Statement.lean`](../Collatz/Statement.lean) | **Frozen canonical target** (`Collatz.step`, `Collatz.iter`, `Collatz.Conjecture`) |
| [`Collatz/Basic.lean`](../Collatz/Basic.lean) | Base library entry point |

### B. Standalone Theory Tower (`Collatz/Theory/`, 22 modules, 1,174 public theorems)
| Track | Module | Key Formalized Infrastructure |
|---|---|---|
| T1 | [`ValuationsAndOrders.lean`](../Collatz/Theory/ValuationsAndOrders.lean) | General `padicVal`/`padicValInt`, all 4 LTE theorems, `ord_{3^k}(2) = 2·3^{k-1}`, `DyadicRat` (`ℤ_{(2)}` `CommRing`), Bézout & `crtTwoThree` |
| T2 | [`ContinuedFractionsAndWords.lean`](../Collatz/Theory/ContinuedFractionsAndWords.lean) | CF convergents, Farey minimality, certified `log₂ 3` brackets, Christoffel/mechanical words, **Morse–Hedlund theorem**, Lyndon rotations |
| L1 | [`SyracuseAndCircuits.lean`](../Collatz/Theory/SyracuseAndCircuits.lean) | Syracuse map, mod-`3^k` residue law (`syrResidue`), `periodic_circuit_decomposition`, Simons–de Weger/Hercher `m`-circuit identity, Eliahou bounds |
| T3 | [`KrasikovLagariasAndDensity.lean`](../Collatz/Theory/KrasikovLagariasAndDensity.lean) | Asymptotic natural & logarithmic density API, Abel summation, abstract retarded-inequality growth, unconditional `π₁(x) ≥ x^{0.506}/25` |
| T4 | [`FourierAndRenewal.lean`](../Collatz/Theory/FourierAndRenewal.lean) | Finite Fourier analysis on `ZMod (3^k)`, Plancherel, fiber smoothing, `syrLaw`, Tao §7 pair-splitting Gaussian cancellation |
| T5 | [`EffectiveIrrationality.lean`](../Collatz/Theory/EffectiveIrrationality.lean) | First unconditional two-log bounds (`K^{-22}`, `K^{-600}`), unconditional Steiner 1-circuit, 2-circuit & 5-circuit exclusions, measures for `log 2` & `log(3/2)` |
| T6 | [`SmoothPartsAndSUnits.lean`](../Collatz/Theory/SmoothPartsAndSUnits.lean) | `S`-smooth/`S`-rough factorization, optimal-prefactor `log(4/3)·K^{-48}`, unconditional Størmer theorem for `{2,3}`-smooth pairs, shifted-smooth cutoff |
| T7 | [`PadeSmoothSeparation.lean`](../Collatz/Theory/PadeSmoothSeparation.lean) | Unconditional Bennett–Filaseta–Trifonov `s=2` Padé row at `1/9`, moving-shift `M^{47}`, first unconditional sub-`δ` multi-circuit base `(√(5/2))^m` |
| T8 | [`ChebyshevAndSharpPade.lean`](../Collatz/Theory/ChebyshevAndSharpPade.lean) | Hanson/Nair Chebyshev LCM (`lcm(1..n) ≤ 3^n`), optimal-prefactor `log(4/3)·K^{-18}`, moving-shift `M^{14}` (Weak-PNT `M^9`) |
| T9 | [`KrasikovLagariasLP.lean`](../Collatz/Theory/KrasikovLagariasLP.lean) | **Kernel-verified Krasikov–Lagarias `0.84` (`21/25`)** on `Collatz.iter` (`krasikov_lagarias_root_explicit` & `krasikov_lagarias_any_target`, 59,049-weight level-11 LP) |
| T10 | [`InterpolationDeterminantTwoLogs.lean`](../Collatz/Theory/InterpolationDeterminantTwoLogs.lean) | Laurent–Mignotte–Nesterenko interpolation determinant in Lean 4: `exp(-145000 (log K + 1)^2)` + reusable two-block zero lemma |
| T11 | [`HigherOrderPadeAndMeasures.lean`](../Collatz/Theory/HigherOrderPadeAndMeasures.lean) | Sylvester-2310 LCM (`2.54^n .. 2.90^n`), effective `log(4/3)/K^{11}`, first single-digit Weak-PNT `C/K^9`, asymmetric `(5:4)` Kummer Padé `M^8` (`M^6` PNT) |
| T12 | [`RhinWuTwoLogAndHermitePade.lean`](../Collatz/Theory/RhinWuTwoLogAndHermitePade.lean) | First completely effective single-digit two-log exponent (`K^{-8.84}`, no PNT), Weak-PNT `C/K^{8.1}`, Sylvester-30030 LCM, Kummer–Lucas cancellation |
| T13 | [`EffectiveLinearFormsAndPade.lean`](../Collatz/Theory/EffectiveLinearFormsAndPade.lean) | All-height `log(4/3)/K^{8.95}` (no PNT), exponent-one CF windows `1/(82 K)` to `10^{105}` & `1/(12000 K)` to `10^{3500}`, moving-shift `M^7` (`1.55840^m`) |
| T14C | [`CobhamTheorem.lean`](../Collatz/Theory/CobhamTheorem.lean) | **From-scratch Cobham's 1969 Theorem** (`cobham_theorem`, `cobham_theorem_general`) for all multiplicatively independent bases `p, k ≥ 2` |
| T14 | [`SymmetricPadeAndThreeVarDet.lean`](../Collatz/Theory/SymmetricPadeAndThreeVarDet.lean) | Two-sided moving-shift `M^{6.8}` (`1.55759^m`), unit-constant `2.85^n` Sylvester, all-height `log(4/3)/K^{8.89}`, 3-log interpolation determinant + 2D Schwarz engine |
| T15 | [`ThreeLogZeroEstimateAndBaker.lean`](../Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean) | **From-scratch unconditional 3-log Baker theorem** (`three_log_baker_unconditional`) via resultant-based planar zero estimates (`planar_zero_estimate`, `exists_eliminant`) |
| T16 | [`PrimeCancellationPadeAndPairWall.lean`](../Collatz/Theory/PrimeCancellationPadeAndPairWall.lean) | Overlapping-window potential `Φ(h, c)` breaking `2.3958 → 2.3759` (`86`/`135` floors) & T15 3-log threshold collapse `n = 1740 → 295` |
| T17 | [`SharperThreeLogBaker.lean`](../Collatz/Theory/SharperThreeLogBaker.lean) | **`2.4 × 10^{13}×` 3-log Baker collapse** (`63,600,000 n^3 H`, `n = 128`), cap-free `three_log_baker_global_unconditional`, all-`m` `three_log_all_m_global`, & `t17_bit_loss_wall` |
| T18 | [`SharperZeroEstimateAndFeldman.lean`](../Collatz/Theory/SharperZeroEstimateAndFeldman.lean) | **3D Bézout on `ℙ¹ × ℙ¹ × ℙ¹` (Krull's height theorem) + Feldman binomial polynomials (`99` thms):** collapses 3-log Baker to **`1,980,000 n^2 H`** (`n = 76`, `log₂ E = 35.41`, `2.236×10^{17}×` sharper than T15) & `t18_bit_loss_wall` |
| T19 | [`PadicLinearFormsAndPrimePowerDens.lean`](../Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean) | **Exact `p`-adic logarithm & linear-form valuation theory on `1 + p ℤ`** + unconditional zero-floor/zero-Baker exclusion of square & **`62.5%` (`5/8`) of prime-power Collatz denominators** (`{1, 7, 11, 17, 19} mod 24`) |
| T20 | [`PadicBakerAndInterpolation.lean`](../Collatz/Theory/PadicBakerAndInterpolation.lean) | **From-scratch Non-Archimedean `p`-adic Baker theorem (`O((log B)^2)` for every prime `p ≥ 5` & arbitrary coprime bases)** via pure-integer `p`-adic interpolation determinant; conquers `{5, 13, 23} mod 24` & effective `P`-smooth finiteness |

### C. Cycle Exclusions & Diophantine Rigidity (33 primary modules + 215 zero-import shard files)
- [`Wave1/DiophantineCycles.lean`](../Collatz/Wave1/DiophantineCycles.lean) — Exact cycle equation, `short_cycle` (`1 ≤ k ≤ 16`), mixed-block exclusions
- [`Wave2/CycleRigidity.lean`](../Collatz/Wave2/CycleRigidity.lean) — Superlinear cycle-span (`cycle_span_power_twenty`), `short_cycle_305`, 1-circuit `k ≥ 10,590,737`
- [`Wave3/TwoSidedCycles.lean`](../Collatz/Wave3/TwoSidedCycles.lean) — Unconditional 1–5 circuit cutoff `> 2.90 × 10²⁹`, denominator-free stopping depth, arc-splitting bound
- [`Wave4/CycleArcStability.lean`](../Collatz/Wave4/CycleArcStability.lean) — Unconditional 20-circuit lower bound `> 7.27 × 10³¹`, joint height+ternary exclusion
- [`Wave5/UnconditionalCircuits.lean`](../Collatz/Wave5/UnconditionalCircuits.lean) — Unconditional **33-circuit exclusion**, `K < 10³⁰` ceiling through 100 circuits
- [`Wave6/HighCircuitExclusions.lean`](../Collatz/Wave6/HighCircuitExclusions.lean) — Unconditional **46-circuit exclusion**, packed SIMD-in-`Nat` descent floor `2^28`, all-`m` `K ≥ 47,468`
- [`Wave7/FiftyPlusCircuits.lean`](../Collatz/Wave7/FiftyPlusCircuits.lean) — Unconditional **56-circuit exclusion**, packed raw descent floor `2^30`, T7 overlap `1.581054^m`
- [`Wave8/SixtyPlusCircuits.lean`](../Collatz/Wave8/SixtyPlusCircuits.lean) — Unconditional **64-circuit exclusion**, universal all-`m` `K ≥ 79,335`, raw floor `1.34B`
- [`Wave9/SimonsDeWegerAndCoupling.lean`](../Collatz/Wave9/SimonsDeWegerAndCoupling.lean) — Unconditional **66-circuit exclusion**, universal all-`m` `K ≥ 190,537`, kernel raw floor `> 4.56B`
- [`Wave11/ArchimedeanSignAndPadicBaker.lean`](../Collatz/Wave11/ArchimedeanSignAndPadicBaker.lean) — Ideal Waring sign-breaking (`3n+1` vs `3n-1`), complete `|2^S - 3^K| ≤ 23` classification, LTE moment congruences
- [`Wave12/SimonsDeWegerAndT11Wiring.lean`](../Collatz/Wave12/SimonsDeWegerAndT11Wiring.lean) — Unconditional **68- & 69-circuit exclusions** (surpassing Simons–de Weger 2005), Bařina `2^71` ceiling `112`
- [`Wave13/GlobalCutCouplingAndSignAsymmetry.lean`](../Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean) — **Unconditional 70- & 71-circuit exclusions (`≥ 72`)**, Bařina `2^71` ceiling `114`, global cut coupling (`dpath_cycle_iff_cut_dvd`)
- [`Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](../Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean) — **`m = 72` pinned to `(397573379, 630138897)`**, Bařina `2^71` ceiling **`116`**, `single_perturbation_no_cycle`, `periodic_word_no_cycle`
- [`Wave14/GlobalResidueObstructions.lean`](../Collatz/Wave14/GlobalResidueObstructions.lean) — Exact CRT lattice, all-`m` fall-surplus & single-spike exclusions, QR/order criteria
- [`Wave15/ConvergentCloseCorridor.lean`](../Collatz/Wave15/ConvergentCloseCorridor.lean) — All 215 Wave 14H survivors closed, zero-Baker all-`m` through `(41, 65)`, `5 · 431 · 5233 ∣ D_72`
- [`Wave15/MultiPerturbationExclusion.lean`](../Collatz/Wave15/MultiPerturbationExclusion.lean) — **Unconditional `r = 2`, `r = 3` (all 8 sign classes), single-positive `1 ≤ r ≤ 15`**, `r = 4` all-pos + Perron barrier
- [`Wave15/FlatWordCorridorAndBoundedRise.lean`](../Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean) — **All-`K` Christoffel/Sturmian flat-word exclusion to `∞`**, mod-432 automaton, Bařina `2^71` `K ≥ 72.05B` (`m ≥ 42.15B` flat)
- [`Wave16/ChristoffelCocycleAndFourPert.lean`](../Collatz/Wave16/ChristoffelCocycleAndFourPert.lean) — `cocycleDet_zero_iff`, all-`K` Christoffel pairs `≤ 30,000` + 4 infinite smooth families, 14/16 `r = 4`
- [`Wave16/AlternatingFourPertAndFloorTable.lean`](../Collatz/Wave16/AlternatingFourPertAndFloorTable.lean) — Complete `r = 4` (16/16) & `r = 5` (32/32) unconditional, linear `q ≤ 2`, T16 unbounded floors `86`/`135`
- [`Wave16/SeventyTwoUnconditional.lean`](../Collatz/Wave16/SeventyTwoUnconditional.lean) — Symbolic 7-threshold minimal-valley corridor checker (`scan`/`scan_sound`, floor `5B`)
- [`Wave17/ThreeCircuitWindowAndSixPert.lean`](../Collatz/Wave17/ThreeCircuitWindowAndSixPert.lean) — Unbounded full floors `87`/`136`, `47/64` of `r = 6`, 3 infinite 1-swap families
- [`Wave17/SeventyTwoExcluded.lean`](../Collatz/Wave17/SeventyTwoExcluded.lean) (+ `SeventyTwoCore.lean` + 55 shards) — **Unconditional 72-circuit exclusion (`≥ 73` circuits)**
- [`Wave17/GlobalSixPertAndStripSwaps.lean`](../Collatz/Wave17/GlobalSixPertAndStripSwaps.lean) — **Raney `1 ≤ r ≤ 15`** (`65,534` classes), `q ≤ 8` caps, exact 1-swap `q`-pinning
- [`Wave17/OddFloor190537AndSeventyThree.lean`](../Collatz/Wave17/OddFloor190537AndSeventyThree.lean) (+ `DropFloorCore.lean` + 8 SWAR SIMD shards) — Universal floor `6,174,023,680`, **Raney `1 ≤ r ≤ 17`** (`262,142` classes), unique `m = 73` pinning
- [`Wave17/MultiSwapCorridorAndEscapeDensity.lean`](../Collatz/Wave17/MultiSwapCorridorAndEscapeDensity.lean) — Additive `t`-swap defect-jump identities & frozen-`iter` escaping-orbit bounds
- [`Wave18/SeventyThreeCorridorAndDensity.lean`](../Collatz/Wave18/SeventyThreeCorridorAndDensity.lean) — Compressed `m = 73` corridor (`< 45.757B`, floor `6.25B`) & global `> 41.5037%` high-rise density
- [`Wave18/SeventyThreeExcluded.lean`](../Collatz/Wave18/SeventyThreeExcluded.lean) (+ `SeventyThreeCore.lean` + 149 shards) — **LANDMARK: Unconditional 73-circuit exclusion (`≥ 74` circuits, zero external axioms)**
- [`Wave18/EscapeDriftAndUniversalMultiSwap.lean`](../Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean) — `3n+1` vs `5n+1` escape-drift separation, smooth multi-swap algebra, **Bařina `2^71` Raney `1 ≤ r ≤ 43`** (`> 17.59T` classes)
- [`Wave18/SeventyFourPinningAndEscapeDecay.lean`](../Collatz/Wave18/SeventyFourPinningAndEscapeDecay.lean) — **`m = 74` unique pinning** (`q_21` enters at `m = 75`), algebraic Chernoff decay (`0` vs `> 1/2`), `> 41.5037%` `x ≡ 3 (mod 4)` density
- [`Wave19/EliahouHercherCyclesAndThreeNPlusD.lean`](../Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean) — **Frozen-`iter` Eliahou–Hercher `L ≥ 492,531` unconditional & `L ≥ 186,265,759,595` under `RawFloor 71`**, unique decomposition below `q_23`, & 25 certified primitive `3n + d` cycles
- [`Wave20/ConvergentSwapAndDensityObstruction.lean`](../Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean) — **All-`K` convergent 1-swap exclusion & first genuine non-vacuous linear-density cycle exclusion (up to 47% of odd steps at `q_21`, `≥ 2^{525M}` words, passing Tests 8–10!)**
- [`Wave21/HigherConvergentsAndStubbornPrimes.lean`](../Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean) — Zero-Baker/zero-`RawFloor` all-`m` exclusions through `q_7 = (306, 485)` & `K ≤ 970`, plus complete `< 2M` prime-order anatomy & small-prime insufficiency witnesses for `D(q_7)..D(q_21)` & `D(q_21 + q_22)`
- [`Wave22/UnconditionalSmoothDenominatorExclusion.lean`](../Collatz/Wave22/UnconditionalSmoothDenominatorExclusion.lean) — **Unconditional `P^+(2^S - 3^K) ≥ 1013` (`> 1000`, zero `RawFloor`, zero shards)** & `1009`-smooth / all `m ≤ 1012` prime-power exclusion on frozen `Collatz.iter` via T19 + T20 + 2D Gauss lattices

*(33 primary modules in Section C + 215 zero-import shard files.)*

### D. Density, Tao's Theorem 1.3, Escape, Rewriting, Backward Tree, APs & Function-Field Controls (40 primary modules + 56 pure-core `k = 12, 13` shards)
- [`Wave1/AdelicSpectral.lean`](../Collatz/Wave1/AdelicSpectral.lean) — `ParityBijection`, modular periodicity, finite-quotient spectral obstruction
- [`Wave1/ReverseTree.lean`](../Collatz/Wave1/ReverseTree.lean) — Stopping-time equivalences, residual-8 reduction, fixed-horizon impossibility
- [`Wave2/EscapeObstruction.lean`](../Collatz/Wave2/EscapeObstruction.lean) — `no_escape_iff_infinite_jumps`, expanding-block divisibility, factor-dictionary growth (kills Sturmian escape)
- [`Wave2/AdaptiveDescent.lean`](../Collatz/Wave2/AdaptiveDescent.lean) — Coalescence asymmetry (depth 6 vs 29), Monks strongly sufficient reductions, 6-rule rewriting termination
- [`Wave3/DensityAmplification.lean`](../Collatz/Wave3/DensityAmplification.lean) — Mazur fixed-target density reduction (`conjecture_iff_upperDensity_one`), basin-vs-barrier race
- [`Wave3/AperiodicEscape.lean`](../Collatz/Wave3/AperiodicEscape.lean) — Superlinear critical complexity (`P_w(b)/b → ∞`), forced-cube density, mod-243 tile equivalence
- [`Wave4/DensityAndRenewal.lean`](../Collatz/Wave4/DensityAndRenewal.lean) — `primitive_fourier_three_sevenths`, Tao §7 renewal-triangle geometry, survivor decay bridge
- [`Wave4/RewritingAndTiles.lean`](../Collatz/Wave4/RewritingAndTiles.lean) — 10-of-11 binary–ternary rewriting termination, `f2` quadratic budget, linked-survivor Hausdorff dim 0
- [`Wave5/TaoProp117AndTransfer.lean`](../Collatz/Wave5/TaoProp117AndTransfer.lean) — **Kernel-verified Tao Proposition 1.17**, shifted TV decay, first-passage exact transfer
- [`Wave5/CarryRewritingAndHeight.lean`](../Collatz/Wave5/CarryRewritingAndHeight.lean) — Single-rule finite-firing equivalences, carry cutoff, low-complexity exponential height, global 7-tile min
- [`Wave6/TaoFineScaleAndMeetings.lean`](../Collatz/Wave6/TaoFineScaleAndMeetings.lean) — **Kernel-verified Tao Proposition 1.14** (fine-scale TV equidistribution), `X^{0.5251}/100` root growth
- [`Wave6/StatefulRewritingAndTiles.lean`](../Collatz/Wave6/StatefulRewritingAndTiles.lean) — Arbitrary-state rewriting barrier, restored `0f0` fragment, global least 8-tile start (129-bit)
- [`Wave7/TaoFullTheorem13.lean`](../Collatz/Wave7/TaoFullTheorem13.lean) — **Kernel-verified full Tao Theorem 1.3** (`tao_theorem_1_3`, 361 theorems) on frozen `Collatz.iter`
- [`Wave7/NonMonotoneRewritingAndNineTiles.lean`](../Collatz/Wave7/NonMonotoneRewritingAndNineTiles.lean) — `7·2^a` rewrite restoration, verified 9-tile starts `< 2^{148}`
- [`Wave8/HarmonicMeetingsAndQuantTao.lean`](../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean) — Quantitative Tao Theorem 1.3 (`44 x^{-c}`), scalar harmonic discrepancy
- [`Wave8/InfiniteCoreRewritingAndTiles.lean`](../Collatz/Wave8/InfiniteCoreRewritingAndTiles.lean) — Infinite-odd-core terminating rewrite guard, sharp grammar-forced tile spread
- [`Wave9/MultiscaleBanksAndEffectiveTao.lean`](../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean) — Explicit numerical Tao constants, unconditional fixed-root shell reduction via KL `0.84`
- [`Wave9/SymbolicGuardsAndNineTileMin.lean`](../Collatz/Wave9/SymbolicGuardsAndNineTileMin.lean) — Bounded-delay rewrite termination, all 14 nine-tile starts `< 2^{147}` kernel-verified
- [`Wave10/TwoAdicConjugacyAndTransfer.lean`](../Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean) — Bernstein–Lagarias isometry `Φ_d : ℤ_[2] ≃ᵢ ℤ_[2]`, nowhere differentiability, Mahler transfer conjugacy (162 `#print axioms`)
- [`Wave10/IrreducibilityAndShellDecay.lean`](../Collatz/Wave10/IrreducibilityAndShellDecay.lean) — Root irreducibility for `3n+1` & `3n-1`, `conjecture_of_thin_class`, cofinal dyadic shells
- [`Wave10/BaseSixCAAndWavefrontForcing.lean`](../Collatz/Wave10/BaseSixCAAndWavefrontForcing.lean) — Exact zero-carry base-6 CA, `no_periodic_base6_divergent_wavefront`, `locality_barrier`
- [`Wave11/AnalyticAndUndecidability.lean`](../Collatz/Wave11/AnalyticAndUndecidability.lean) — Chamberland entire `chamberlandC : ℂ → ℂ`, Fatou/Julia sign asymmetry, FRACTRAN → `ConwayMap` compiler
- [`Wave12/SignSensitiveTaoAndThinClass.lean`](../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean) — **Tao 1.3 on `3n-1` (`tao_theorem_1_3_minus`)**, `four_property_route_sealed`, `minus_no_thin_class` (165 theorems)
- [`Wave13/MersenneCoalescenceAndCarryRenewal.lean`](../Collatz/Wave13/MersenneCoalescenceAndCarryRenewal.lean) — Mersenne-core affine coalescence automaton, LTE crash law, `every_word_reaches_one_above`, Terras exponential decay
- [`Wave14/DilationInvarianceAndAutomaticity.lean`](../Collatz/Wave14/DilationInvarianceAndAutomaticity.lean) — All-base automaticity equivalence `conjecture_iff_kAutomatic_all_bases` (`k ≥ 2`), made unconditional by T14C Cobham
- [`Wave14/SignSensitiveBackwardTree.lean`](../Collatz/Wave14/SignSensitiveBackwardTree.lean) — `pos_odd_no_positivity_block_iff`, `five_and_seventeen_exact_cycle_boundaries`, `mersenne_pred_coalesce`
- [`Wave19/TerrasKorecPowerSavingAndEnvelopes.lean`](../Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean) — **Full Terras (1976) (`≤ 3 N^{23/24}`) & Full Korec (1994) (`∀ 3^q < 2^{2p}`)** on frozen `Collatz.iter`, all-words two-circuit envelopes, finite-`N` `3n+1` vs `5n+1` separation
- [`Wave19/ReachOnePowerLowerBound.lean`](../Collatz/Wave19/ReachOnePowerLowerBound.lean) — Applegate–Lagarias `π_1(N) ≥ c · N^{39/50}` (`0.78`) & `5n + 1` three-disjoint-`N^{1/4}`-basins barrier
- [`Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`](../Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean) — Lagarias–Bernstein 2-adic conjugacy & rational-cycle density, Böhm–Sontacchi equivalence, Levi ben Gerson/Catalan `|2^L - 3^k| = 1`, all 5 known `ℤ`-cycles
- [`Wave19/ConwayFractranAndStoppingBounds.lean`](../Collatz/Wave19/ConwayFractranAndStoppingBounds.lean) — Conway (1972) 4-prime `CounterMachine → FRACTRAN → GenCollatz` reach-1 reduction & frozen-`iter` Mersenne-glide / stopping-time bounds
- [`Wave19/TaoSyracuseMarkovAndLogDensity.lean`](../Collatz/Wave19/TaoSyracuseMarkovAndLogDensity.lean) — Tao `3`-adic Syracuse Markov chain (`m`-step nilpotent mixing, `11:1` non-uniform `μ_2`) & Abel-summation logarithmic-density calculus
- [`Wave19/KrasikovLagariasLPAndReachOne81.lean`](../Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean) — **Zero-floor-loss discrete Abel-summation Krasikov–Lagarias `π_1(N) ≥ c · N^{21/25}` (`0.84`)** (all `118,098` classes mod `3^{11}`)
- [`Wave20/TaoThreeAdicMeasureAndFourier.lean`](../Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean) — Tao (2022) projective `ℤ₃` measure (`L^∞ ≤ (2/3)^m`, `L^2 ≤ (5/9)^m`), exact Eq. (6.1) Fourier recursion, Parseval & `ℤ₅` comparison
- [`Wave20/SyracusePushforwardAndSpectralGap.lean`](../Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean) — Uniform spectral gaps `≤ 1/√3` (`m ≥ 1`), `≤ 1/7` (`m ≥ 2`), `≤ 1/15` (`m ≥ 3`), Syracuse AP bijection, pushforward multiplicity & Korec entropy wall
- [`Wave21/KrasikovBeyond84AndPrimalWall.lean`](../Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean) (+ `Krasikov12Core.lean` + 18 pure-core shards) — **NEW WORLD RECORD `π_1(N) ≥ c · N^{17/20}` (`0.85` > Krasikov–Lagarias `0.84`!)** & universal all-`k` primal ceiling (`< 1`)
- [`Wave21/TaoPrimitiveDecayAndRenewal.lean`](../Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean) — Exact cube-root-of-unity fiber-folding on Eq. (6.1), `≤ 1/31` (`m ≥ 4`) primitive Fourier bound & two-stage `3`-adic log-weight transfer
- [`Wave21/SyracuseConcentrationAndBoundedGlides.lean`](../Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean) — Exact Syracuse independence (`E = Var = 2K`), two-sided `(3/4)^K` vs `(5/4)^K` drift LLN & almost-all bounded peak glides (`≤ n^{1+ε}`) before `< n^{4/5}`
- [`Wave22/KrasikovThirteenAndComparativeLP.lean`](../Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean) (+ `Krasikov13Core.lean` + 36 pure-core shards) — **NEW WORLD RECORD `π_1(N) ≥ c · N^{43/50}` (`0.86`)**, `k = 2..8` LP brackets, real `< 1` wall, `3n - 1` `0.86` mirror barriers on `basin{5}`/`{17}`, & universal `< 0.652` separation on `5n + 1`
- [`Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean) — Full `𝔽_2[t]` Collatz conjecture (`ff_collatz_conjecture`), carry-free `3n + b` / `5n + 1` Freshman's-Dream cycles (`carry_blindness_barrier`), & quantitative integer MSB-carry forcing (`≥ 1/3` peak rate, `> 58.49%` cycle density)
- [`Wave22/MonksAPSufficiencyAndInverseSemigroup.lean`](../Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean) — Full Monks (2006) universal AP sufficiency, `N^{0.85}` reach-1 density in EVERY AP `A ℕ + B`, Farkas (2005) solvable inverse-semigroup twins, & `3n - 1` / `5n + 1` universal AP 3-basin mixing barrier

### E. Cycle & Divergence Forcing (18 modules)
- [`Wave5/CycleForcingAlgebraic.lean`](../Collatz/Wave5/CycleForcingAlgebraic.lean) — 1,081,456-step primitive rational cycle (99.24% cancellation), common-rise ceiling, prefix obstruction
- [`Wave5/CycleForcingLatticeAndGluing.lean`](../Collatz/Wave5/CycleForcingLatticeAndGluing.lean) — 200-circuit `> 2^82` primitive rational loop, `cycle_iff_modular_knapsack`, `two_arc_gluing_iff_cycle`
- [`Wave6/CycleForcingPrefixTwists.lean`](../Collatz/Wave6/CycleForcingPrefixTwists.lean) — 32 astronomical starts `≥ 2^71` drop `< 2^71`, `5.73×10²²`-step `> 2^77` rational orbit (99.9997% cancellation)
- [`Wave6/CycleForcingSphereGluing.lean`](../Collatz/Wave6/CycleForcingSphereGluing.lean) — Mod-11 repair on `> 2^82` loop, 3-tail-fall gluing, exact affine sphere decoding
- [`Wave7/CycleForcingTwoEnded.lean`](../Collatz/Wave7/CycleForcingTwoEnded.lean) — Two-ended astronomical forcing, dual-pulse `Φ_p` cancellation (99.9998%)
- [`Wave7/CycleForcingModLockedSphere.lean`](../Collatz/Wave7/CycleForcingModLockedSphere.lean) — Mod-385 locked gluing, prefix-capped sphere decoding
- [`Wave8/CycleForcingTriplePulse.lean`](../Collatz/Wave8/CycleForcingTriplePulse.lean) — 1,034-step `> 2^71` excursion, triple-pulse `Φ_{3p}` six-nines cancellation (`99.999902%`)
- [`Wave8/CycleForcingOrderEightRepair.lean`](../Collatz/Wave8/CycleForcingOrderEightRepair.lean) — `B²+A²` factor-17 repair, `76/76` outgoing-locked gluing, 163-bit bidirectional sphere decoding
- [`Wave9/CycleForcingSevenNines.lean`](../Collatz/Wave9/CycleForcingSevenNines.lean) — 2,074-step `> 2^71` rank-64 lock, nearly eight-nines cancellation (`99.99999898%`)
- [`Wave9/CycleForcingThreePairGluing.lean`](../Collatz/Wave9/CycleForcingThreePairGluing.lean) — 3-rise binary-gauge obstruction, `80/80` mod-85,085 gluing, 171-bit unrestricted-shift sphere decoding
- [`Wave11/CunninghamCRTForcing.lean`](../Collatz/Wave11/CunninghamCRTForcing.lean) — Aurifeuillean factorizations, non-periodic `g`-block CRT, sharp all-`g` period-collapse wall
- [`Wave11/SmoothFactorAndChamberlandForcing.lean`](../Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean) — `split_word_cycle_iff`, Chamberland non-integer 2-cycle & `no_int_in_noninteger_cycle_basin`
- [`Wave12/UnbalancedBlockAndExactForcing.lean`](../Collatz/Wave12/UnbalancedBlockAndExactForcing.lean) — All-words `Q_g` walls, all-`g` closures for 4 convergent slopes, Bařina-scale SLP knapsack witnesses
- [`Wave12/ShadowTrackingAndDivergence.lean`](../Collatz/Wave12/ShadowTrackingAndDivergence.lean) — Multi-stage 2-adic shadow chaining, `mersenne_dominates`, `no_eternal_negative_shadow`
- [`Wave13/TwoSwitchCollisionsAndValleyForcing.lean`](../Collatz/Wave13/TwoSwitchCollisionsAndValleyForcing.lean) — **Kernel-certified Bařina `2^71` SLP floor evaluator** (`slp_floor_ge_two_pow_71`), `g2_all_words_wall`
- [`Wave13/CarryAutomatonAndDriftForcing.lean`](../Collatz/Wave13/CarryAutomatonAndDriftForcing.lean) — `padic_lightcone`, `horizon_base6_coupling`, `budget_conservation`, `wavefront_exhaustion`
- [`Wave14/HalfPeriodDescentAndSpreadForcing.lean`](../Collatz/Wave14/HalfPeriodDescentAndSpreadForcing.lean) — `gfold_cyclotomic_collision_iff`, kernel-certified aperiodic Bařina SLPs (`≥ 2^74`), sharp square-escape bounds
- [`Wave14/UnsteeredCarryCorrelation.lean`](../Collatz/Wave14/UnsteeredCarryCorrelation.lean) — `block_carry_isolation`, `zeroRun_window_parity_decoupled`, `controls_post_horizon_zero_bias`

### F. Adversarial Red-Team & Barrier Modules (17 modules)
- [`Wave1/AdversarialBarriers.lean`](../Collatz/Wave1/AdversarialBarriers.lean)
- [`Wave2/DisproofAndMetaBarriers.lean`](../Collatz/Wave2/DisproofAndMetaBarriers.lean)
- [`Wave3/Wave3RedTeam.lean`](../Collatz/Wave3/Wave3RedTeam.lean)
- [`Wave4/Wave4RedTeam.lean`](../Collatz/Wave4/Wave4RedTeam.lean)
- [`Wave5/Wave5RedTeam.lean`](../Collatz/Wave5/Wave5RedTeam.lean)
- [`Wave6/Wave6RedTeam.lean`](../Collatz/Wave6/Wave6RedTeam.lean)
- [`Wave7/Wave7RedTeam.lean`](../Collatz/Wave7/Wave7RedTeam.lean)
- [`Wave8/Wave8RedTeam.lean`](../Collatz/Wave8/Wave8RedTeam.lean)
- [`Wave9/Wave9RedTeam.lean`](../Collatz/Wave9/Wave9RedTeam.lean)
- [`Wave10/Wave10RedTeam.lean`](../Collatz/Wave10/Wave10RedTeam.lean)
- [`Wave11/Wave11RedTeam.lean`](../Collatz/Wave11/Wave11RedTeam.lean)
- [`Wave12/Wave12RedTeam.lean`](../Collatz/Wave12/Wave12RedTeam.lean)
- [`Wave13/Wave13RedTeam.lean`](../Collatz/Wave13/Wave13RedTeam.lean)
- [`Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean)
- [`Wave16/Wave16RedTeam.lean`](../Collatz/Wave16/Wave16RedTeam.lean)
- [`Wave17/Wave17RedTeam.lean`](../Collatz/Wave17/Wave17RedTeam.lean)
- [`Wave20/Wave20RedTeam.lean`](../Collatz/Wave20/Wave20RedTeam.lean)

*(Module count check: 2 Core + 22 Theory + 33 Cycle Exclusions + 40 Density/Tao/Escape/Rewriting/AP/Function-Field + 18 Cycle/Divergence Forcing + 17 Red-Team = **132 primary modules** + **271 zero-import/pure-core shard files** = **403 Lean files**.)*
