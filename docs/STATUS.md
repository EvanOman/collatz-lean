# Technical Status Dossier & Open PR Roadmap

> **Current Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN** — neither proved nor disproved.
>
> **Verified Baseline:** **4,826 kernel-checked public theorems** across **94 integrated Lean 4.36.0 + Mathlib4 modules** (164,142 lines of Lean), unified `lake build` passing with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and every EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.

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

---

## 2. High-Leverage Open PR Targets

These are concrete, well-scoped open problems directly anchored to existing verified modules. External contributors and coding agents should place new work under `Collatz/Contrib/<Handle>/Wave<k>/`, log their wave in [`research/CONTRIB_LEDGER.md`](../research/CONTRIB_LEDGER.md), and follow the wave-based Red-Team & Two-Stage Reconciliation workflow in [`AGENTS.md`](../AGENTS.md) and [`CONTRIBUTING.md`](../CONTRIBUTING.md).

1. **Unconditional 72-Circuit Closure (`m ≥ 73`):**
   - Wave 14A (`seventy_two_exponents_pinned`) already pinned every hypothetical `≤ 72`-circuit cycle to the single exponent pair `(K, S) = (397,573,379, 630,138,897)` with valley `< 2^35`, and provides the exact hooks `seventy_two_of_raw_two_pow_35` and `seventy_two_of_stubborn_cut`.
   - **PR Goal:** Either prove a kernel-checked `RawFloor 35` (via packed inverse-prefix / SIMD-in-`Nat` sieve extending Wave 9A's `4.56 × 10⁹` floor) or tighten the stubborn-cut inequality on `(397573379, 630138897)` to drop the required valley floor below Wave 9A's already-proved `4,563,410,944`.
   - *Relevant files:* [`Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean`](../Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean), [`Collatz/Wave9/SimonsDeWegerAndCoupling.lean`](../Collatz/Wave9/SimonsDeWegerAndCoupling.lean).

2. **Generalize Wave 15D's Christoffel Smooth Determinant to Arbitrary Two-Circuit Alphabets `{c₁, c₂}`:**
   - Wave 15D (`christoffel_det_smooth`) proved `W(u) D_Z(v) - W(v) D_Z(u) = -2^X · 3^Y` on `{(1,1), (2,1)}`, unconditionally excluding all Christoffel/Sturmian flat words to `∞`.
   - **PR Goal:** Generalize the `2 × 2` cocycle determinant identity to arbitrary two-circuit alphabets `{c₁, c₂}` (`det = ± 2^X 3^Y Δ(c₁, c₂)`), classifying exactly which pairs `(c₁, c₂)` yield all-`K` coprimality exclusions for Sturmian words, and investigate non-Christoffel balanced/almost-Sturmian flat words (where `d = 233` shows `gcd(W, D) = 7 > 1` is possible).
   - *Relevant files:* [`Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean`](../Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean), [`research/wave15/15d-flat-word-corridor.md`](../research/wave15/15d-flat-word-corridor.md).

3. **Port `r = 4` Non-Alternating `(-, -, +, +)` & `(-, +, +, +)` Multi-Perturbation Exclusions to Lean 4 (and Attack `(-, +, -, +)`):**
   - [`scripts/wave15_15c.py`](../scripts/wave15_15c.py) already verified exact rational linear-log bounds closing both `(-, -, +, +)` (`118A + B = 2042.1 < 7460`) and `(-, +, +, +)` (`2845.2 < 7460`) unconditionally.
   - **PR Goal (Quick Win):** Formalize both non-alternating `r = 4` cases in Lean 4 using Wave 15C's `master_all_height_contradiction` machinery.
   - **PR Goal (Deep):** Break the `r = 4` alternating `(-, +, -, +)` Perron barrier (`four_perturbation_alternating_barrier`) using a genuinely global constraint (e.g., joint 2-adic/3-adic valuation or two-cut coupling) beyond per-cut Method A/B bounds.
   - *Relevant files:* [`Collatz/Wave15/MultiPerturbationExclusion.lean`](../Collatz/Wave15/MultiPerturbationExclusion.lean), [`scripts/wave15_15c.py`](../scripts/wave15_15c.py).

4. **Lower Theory T15's 3-Log Threshold & Exponents (`Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean`):**
   - T15 proved the first from-scratch unconditional 3-log Baker theorem in Lean 4, valid above `Thr(n, H) = 8192 · 450^40 · n^120 · H^41` (`n ≈ 1740` for `H = 4`) with bit exponent `42,000,000 n^8 H^3`.
   - **PR Goal:** Lower the non-degeneracy level from `2ν²` toward `√ν` (or handle small relations `ak + b = cm` directly via two-log bounds) to bring the threshold near `n ≈ 290`; remove the factor `L` from the eliminant degree or introduce Feldman polynomials to lower `(8, 3)` toward Matveev-style `(1, 1)`.
   - *Relevant files:* [`Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean`](../Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean), [`research/theory/t15-three-log-baker.md`](../research/theory/t15-three-log-baker.md).

5. **Beat the `2.3958` Joint Pair-Factor Wall at `2^71`:**
   - Wave 14D (`t14_exact_ceilings`) proved that T13 (`2.4286`) and T14 (`2.4261`) both close `64` circuits at `2^71` via Padé chains, and closing even **one** more circuit at `2^71` requires pair factor `≤ 2.3958` (reaching 72 requires `≤ 2.1883`; beating Wave 14A's `116` requires `≤ 1.5925`).
   - **PR Goal:** Improve the moving-shift Padé / Hermite–Padé separation exponent below `M^{6.8}` (or tighten 3-circuit joint cofactor overlap) to break `2.3958`.
   - *Relevant files:* [`Collatz/Theory/SymmetricPadeAndThreeVarDet.lean`](../Collatz/Theory/SymmetricPadeAndThreeVarDet.lean), [`Collatz/Wave14/Wave14RedTeam.lean`](../Collatz/Wave14/Wave14RedTeam.lean).

6. **Push Zero-Baker Convergent Exclusions to `q_7 = (306, 485)` & `q_9 = (15601, 24727)`:**
   - Wave 15B (`ConvergentCloseCorridor.lean`) completed zero-Baker all-`m` exclusions through `(41, 65)` and kernel-verified `5 · 431 · 5233 ∣ D_72`.
   - **PR Goal:** Extend all-`m` zero-Baker exclusions to higher convergents `(306, 485)` and `(15601, 24727)` using refined prime-order / CRT-lattice obstructions that survive the Wave 14D corridor filter.
   - *Relevant files:* [`Collatz/Wave15/ConvergentCloseCorridor.lean`](../Collatz/Wave15/ConvergentCloseCorridor.lean), [`research/wave15/15b-convergent-close-corridor.md`](../research/wave15/15b-convergent-close-corridor.md).

---

## 3. Complete Thematic Index of All 94 Lean Modules

### A. Core Target (2 modules)
| Module | Role |
|---|---|
| [`Collatz/Statement.lean`](../Collatz/Statement.lean) | **Frozen canonical target** (`Collatz.step`, `Collatz.iter`, `Collatz.Conjecture`) |
| [`Collatz/Basic.lean`](../Collatz/Basic.lean) | Base library entry point |

### B. Standalone Theory Tower (`Collatz/Theory/`, 17 modules, 924 public theorems)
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

### C. Cycle Exclusions & Diophantine Rigidity (17 modules)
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

*(Note: 17 modules total in Section C — including `ConvergentCloseCorridor`, `MultiPerturbationExclusion`, `FlatWordCorridorAndBoundedRise`.)*

### D. Density, Tao's Theorem 1.3, Escape, Rewriting, Backward Tree & Automaticity (26 modules)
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

### F. Adversarial Red-Team & Barrier Modules (14 modules — one per Wave 1–14)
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

*(Module count check: 2 Core + 17 Theory + 17 Cycle Exclusions + 26 Density/Tao/Escape/Rewriting/Automaticity + 18 Cycle/Divergence Forcing + 14 Red-Team = **94 modules**.)*
