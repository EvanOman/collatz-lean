# collatz-lean

**A Lean 4 + Mathlib4 formal research program on the Collatz conjecture: 6,731 kernel-checked public theorems across 160 primary modules (+ 271 zero-import/pure-core shard files = 431 Lean files).**

> **Epistemic Status: `Collatz.Conjecture` remains OPEN.**
> Nothing in this repository proves or disproves the Collatz conjecture. Every result is classified transparently into kernel-verified Lean theorems, exact-arithmetic computational evidence, formalized proof barriers, and open bottlenecks.

---

## Frozen Canonical Target

All theorems target the unmodified canonical statement in [`Collatz/Statement.lean`](Collatz/Statement.lean) (**SHA-256:** `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`):

```lean
namespace Collatz

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def Conjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, iter k n = 1

end Collatz
```

**Trust Policy:** Every public theorem is checked by the Lean `v4.36.0` kernel (`lake build`) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** — every EOF `#print axioms` check uses only subsets of the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Headline Verified Milestones

### 1. Unconditional & Conditional Cycle Exclusions
- **LANDMARK — GLOBAL FULL-CONJECTURE EQUIVALENCES, DECOUPLED `ℓ²` ESCAPE-ENERGY / CYCLE-PROJECTION OPERATORS, UNIVERSAL `(3/2, √6)` CRT SPECTRAL GAP & ZERO-COMPLEX-ANALYSIS HARMONIC-BOUNDARY RIGIDITY:**
  - **Wave 33A** ([`Wave33/GlobalPotentialAndModNineEquivalences.lean`](Collatz/Wave33/GlobalPotentialAndModNineEquivalences.lean), 26 thms) proves three global non-incremental reductions on frozen `Collatz.iter`: (i) nonlinear ternary transfer potential `V(U x) - 5/21 ≥ (3x/(3x+1))(V(x) - 5/21)` forcing `V ≥ 5/21` on all cycles and dyadic peaks on all divergent orbits (`conjecture_of_potential_criterion`); (ii) exact signed mod-9 equivalence `mod9_signed_sublinear_iff_conjecture` (`sup_{Test H f} (6 B(f) - M(f)) = o(H) ↔ Collatz.Conjecture`, with explicit linear control-map violations on `3n - 1`, `5n + 1`, `3n + 5`); and (iii) exact `{12, 21}^ℕ` / `9/8` centered-window equivalence (`‖η (9/8)^n‖ ≤ 1/9`) + unconditional `> 0.857`-dim (`> 0.4285`-dim run-`≤ 2`) balanced-column kill (`9^{17} < 8^{18}`, zero sparsity!).
  - **Wave 33B** ([`Wave33/GlobalBarriersAndExactContraction.lean`](Collatz/Wave33/GlobalBarriersAndExactContraction.lean), 24 thms) seals three sweeping global barriers: (i) universal all-base (`∀ b ≥ 2`) synchronous-automatic rewriting no-go across all 11 Collatz SRS rules; (ii) exact sign-sensitive variation contraction `W(U_σ F) = (1/4) W(F) + M_σ(F)`, exact Hilbert defect valuation parity `v_p(D^2 + rad(D) C^2) = min(2 v_p(D), 1 + 2 v_p(C))` + global Jacobi classification + `3n + 5` `187`-cycle (`gcd(C,D) = D/5`) countermodel; and (iii) exact `p_k^+(y) = p_k^-(-y)` reflection, critical second-moment lower bound `(1/3^{k+1}) ∑ p_k^2 ≥ 2/3 + k/8`, and infinitely many transported `-1` singularities `q_j = -1 + (1/2)(3/2)^j`.
  - **Wave 34A** ([`Wave34/DecoupledEscapeEnergyAndCycleProjection.lean`](Collatz/Wave34/DecoupledEscapeEnergyAndCycleProjection.lean), 42 thms) proves an unconditional uniform unit atom floor `β > 0` (`syracuse_density_uniform_unit_floor`), pointwise absolute convergence `∀ y odd, ∑_n |ρ_{n+1}(y) - ρ_n(y)| < ∞`, existence of the stationary integer trace `h(y) = lim_n ρ_n(y) ≥ β > 0`, and **decoupled `ℓ²` global equivalences directly on frozen `Collatz.iter`**: **`escape_energy_vanishes_iff_all_orbits_bounded`** (`E_n → 0 ↔` all orbits bounded), **`cycle_projection_vanishes_iff_no_nontrivial_cycles`** (`‖W_n‖_{ℓ²(y>1)}^2 → 0 ↔` no nontrivial cycles), `collatz_conjecture_iff_escape_and_cycle_energy_vanish`, and the exact mod-9 coboundary identity + `3n - 1` contrast!
  - **Wave 34B** ([`Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean`](Collatz/Wave34/UniversalCRTReconstructionAndHarmonicRigidity.lean), 31 thms) proves the universal all-valuation (`∀ a_i ≥ 1`) `3^L · 2^{B_L}` CRT reconstruction spectral gap forbidding `(3/2, √6)`, the sharp `72^L` `(9/8, √72)` dichotomy, the `spikeWord` irrational counterexample to `√M_L` normalization, all-rotation local cycle reconstruction + unconditional `3 x_min ≤ K^{10}` on frozen `Collatz.iter`, and **100% elementary zero-complex-analysis harmonic-boundary rigidity** (`finite_harmonic_boundary_forces_trivial_density` & `finite_harmonic_boundary_implies_conjecture_of_pos_density` + `3n - 1` contrast)!
- **LANDMARK — ZERO ASYMPTOTIC CYCLE ENTROPY RATE (`N_0^{odd} < 145 K^{39/20}`), EXACT `S = ⌈K log₂ 3⌉`, GLOBAL SIMULTANEOUS CYCLE MASS (`∑ Λ_c < 0.5875 < log 2`), & ALL-HEIGHT BOUNDED-RATIO EXCLUSION (`x_max / x_min > 2.23`, `> 2.8` THROUGH `10^{3500}`):**
  - **Wave 31A** ([`Wave31/UniversalResidueMultiplicityAndCycleMass.lean`](Collatz/Wave31/UniversalResidueMultiplicityAndCycleMass.lean)) annihilates Test 16's full-entropy wall completely (`0.000000` cycle entropy rate, zero `RawFloor`, zero shards): proves exact binary-offset injectivity (`v_2(C(w) - C(v)) = t`) ⇒ `N_0 ≤ K^2(K^9 + 1)/3` unconditionally (`≤ K^2(82K + 1)/3` for `K ≤ 10^{105}`), `max_a N_a ≤ S K(B + 1)` across ALL residues mod `D`, **global simultaneous reciprocal mass `∑_{x ∈ P} 1/x < 2.35` & gap budget `∑_{c ∈ C} (S_c log 2 - K_c log 3) < 0.5875 < log 2`** across ALL distinct nontrivial primitive cycles combined, forcing **`S = ⌈K log₂ 3⌉` (`2^{S-1} < 3^K < 2^S`) unconditionally** and global odd-period sparsity `r(N) < √(98.4 N)` (`N ≤ 10^{105}`) & `< 4 N^{9/10}` unconditionally!
  - **Wave 32A** ([`Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean`](Collatz/Wave32/TernaryBlockSeparationAndSubquadraticCycles.lean)) proves two-sided ternary block separation (`y_i - y_j = 2^{s+1} ℓ`, `y_{i+t} - y_{j+t} = 2 · 3^t ℓ`), forcing **`x_max / x_min > 2.8` (`K ≤ 10^{3500}`) and `x_max / x_min > 2.23` at ALL heights** on frozen `Collatz.iter` (plus rational-cycle bounds `62500 d^2 > K` & `d^{20} > K`), and sharpens zero-fiber multiplicity via a 129-entry Pascal certificate to **`N_0^{odd}(S, K) < 145 K^{39/20}`** (`N_0^{bin} < 230 K^{39/20}`, `K ≤ 10^{105}`).
  - **Wave 30A** ([`Wave30/ModularCycleDivisibilityAndClusterSuppression.lean`](Collatz/Wave30/ModularCycleDivisibilityAndClusterSuppression.lean)) breaks Wave 29R's **Test 16 `q_21`/`q_43` shutoff wall** via exact adjacent-pair switch-hypercube linearity + 5-line algebraic `ZMod m` Fourier + AM–GM anti-concentration: proves `D ∣ C(w)` unconditionally excludes `≥ 1 - 7 / √K → 100%` across every corridor signature `K ≥ 100` to `∞` (`> 99.99%` at `q_21`, `> 99.9999999%` at `q_43`) and suppresses Wave 29R's entire `2^{K/4}` Test-16 clusters.
  - **Waves 26A–28A** ([`Wave26/RaneyExcursionTypicalWordCycles.lean`](Collatz/Wave26/RaneyExcursionTypicalWordCycles.lean), [`Wave27/ExponentialRaneyExcursionTail.lean`](Collatz/Wave27/ExponentialRaneyExcursionTail.lean), [`Wave28/SFreeExcursionTailAndForcing.lean`](Collatz/Wave28/SFreeExcursionTailAndForcing.lean)) pass **Test 14** with zero measure theory and zero Stirling (`O(ln S)` prefactor): `≥ 99.3%` at unconditional `q_17 + q_15 = 182.7M`, `≥ 98.2%` at `q_37 = 4.64Q`, and `≥ 99.2%` at `q_39 + q_37 = 32.08Q` under `RawFloor 71`.
- **LANDMARK: Universal Aperiodic Reduced-Subword Cancellation (`2^M` Aperiodic & Cube-Free Thue–Morse Bans!), Periodic-Subword & Non-Flat `SBState` Descent:**
  - **Wave 25A** ([`Wave25/AperiodicReducedSubwordExclusions.lean`](Collatz/Wave25/AperiodicReducedSubwordExclusions.lean)) generalizes cancellation to **ANY** nonempty subword `T` (periodic or completely aperiodic) via `g = gcd(|D(T)|, C(T))`: proves exponential cancellation `G_M ∣ gcd(|D(T)|, C(T))` across **`2^M` strictly aperiodic, non-square, non-Sturmian complemented-pair subwords `w(ε) ++ w(¬ε)`**, general `r`-fold balanced tuples, and **overlap-free / cube-free Thue–Morse subwords `T_n`** — banning them at `O(log K)` length (`70–126` odd steps) and proving **`68.0%–71.6%` completely unrestricted linear-density aperiodic exclusions** (`≥ 2^{25.64B}` words at `q_23`) across **every** signature `(K, S)` on frozen `Collatz.iter` (passing Tests 8–10, with `D₀ < 0` breaking `3n + 1` vs `3n - 1` sign symmetry).
  - **Wave 24D** ([`Wave24/UniversalPeriodicSubwordExclusions.lean`](Collatz/Wave24/UniversalPeriodicSubwordExclusions.lean)) proves convergent-free, Christoffel-free periodic-subword exclusions (`77.3%–87.2%` unrestricted & `28–56`-step `O(log K)` bans on 8 blocks); **Wave 24A–24B** ([`Wave24/SmallQuotientAndSemiconvergentExclusions.lean`](Collatz/Wave24/SmallQuotientAndSemiconvergentExclusions.lean), [`Wave24/NonFlatSBDescentAndGeneralCycles.lean`](Collatz/Wave24/NonFlatSBDescentAndGeneralCycles.lean)) prove non-flat `SBState` modular descent (`M = 143..640` out of `137.5B`, `99.925%–99.9999995%` non-flat `B = 1` & `60.8%–71.7%` unrestricted).
- **LANDMARK — UNCONDITIONAL `∑ 1/x_K < ∞` & `c_∞ < ∞` (CLOSING SLOW DIVERGENCE FOREVER!), FULL `aperSeq` & AFFINE-SPACING REFUTATION, & THREE-MAP HARMONIC SEPARATION:** **Wave 31B** ([`Wave31/DivergentSummabilityAndAffineDefects.lean`](Collatz/Wave31/DivergentSummabilityAndAffineDefects.lean)) permanently closes the `c_∞ = ∞` slow-divergence loophole by proving **`∑_{x ≥ 2^L} 1/x ≤ 4 ρ^{L+1}/(1 - ρ)` (`ρ = (1 + √3)/(2√2) < 0.97`) and `Summable (syrTerm x_0)` unconditionally for EVERY divergent orbit** (activating `c_∞ < ∞`, `E_K → +∞`, and uniform `O(1)` Sturmian MSB-carry rigidity unconditionally!), **unconditionally refutes `aperSeq`** (zero growth assumption, zero Baker!) and proves `2`-adic irrationality of the Tschakaloff series `ξ ∉ ℚ` via weighted integer finite differences, **unconditionally refutes ALL affine-spacing repeated-block tails `p^r e p^{r+h} e p^{r+2h} e ...`** (`256 > 243`, failing for `5n + 1`), proves signed harmonic valuation separation `F(m) ∈ (7/3, 3)` (`→ 3^-`, vs `> 3` on `3x - 1` & `< 5/3` on `5x + 1`), and proves `(∃ N₀, ∀ N ≥ N₀, 20 B_N ≤ 11 Z_N) → Collatz.Conjecture` directly on frozen `Collatz/Statement.lean`. Builds on **Waves 24C, 26B, 27B, 28B, 29B & 29R** ([`Wave24/CoupledTwoAdicDivergenceAndMahler.lean`](Collatz/Wave24/CoupledTwoAdicDivergenceAndMahler.lean), [`Wave26/GlobalIntegralityAndCarryDivergence.lean`](Collatz/Wave26/GlobalIntegralityAndCarryDivergence.lean), [`Wave27/SublinearAperiodicDivergenceAndCarryCoupling.lean`](Collatz/Wave27/SublinearAperiodicDivergenceAndCarryCoupling.lean), [`Wave28/SturmianMahlerCarryAndMultiDefect.lean`](Collatz/Wave28/SturmianMahlerCarryAndMultiDefect.lean), [`Wave29/BenfordPopcountAndCriticalDriftObstructions.lean`](Collatz/Wave29/BenfordPopcountAndCriticalDriftObstructions.lean), [`Wave29/Wave29RedTeam.lean`](Collatz/Wave29/Wave29RedTeam.lean)).
- **Unconditional 73-circuit exclusion (`≥ 74` maximal circuits), `m = 74` pinning, & Eliahou–Hercher frozen-`iter` cycle lengths (`≥ 492,531` unconditional; `≥ 186.26B` under `RawFloor 71`):** `seventy_three_circuits_excluded`, `min_nontrivial_cycle_circuits_ge_74`, and `seventy_three_anchored_to_frozen_iter` ([`Collatz/Wave18/SeventyThreeExcluded.lean`](Collatz/Wave18/SeventyThreeExcluded.lean), [`Wave20/Wave20RedTeam.lean`](Collatz/Wave20/Wave20RedTeam.lean)) unconditionally exclude every nontrivial positive cycle (`∉ {1, 2, 4}`) with `≤ 73` maximal circuits — **6 full circuits past Simons–de Weger (2005, 68 circuits)** completely inside Lean's kernel via 149 import-free shards; Wave 18D (`seventy_four_exponents_pinned`) uniquely pins `m = 74` to `(397,573,379, 630,138,897)`. Wave 19G ([`Wave19/EliahouHercherCyclesAndThreeNPlusD.lean`](Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean)) proves zero-flatness frozen-`iter` period floors `L ≥ 492,531` unconditional and **`L ≥ 186,265,759,595`** under `RawFloor 71`.
- **Unconditional `P⁺(2^S - 3^K) ≥ 4001` (Past Both Known Wieferich Primes `1093` & `3511`!) & All-`ℕ` `popcount ≤ 6` Stopping-Time Floor (`popcount(x_min) ≥ 7`):** Combining T19's `p`-adic logarithm, **Theory T21**'s true `O(p / (log₃ p)²)` Yu/Bugeaud–Laurent-style `p`-adic Baker theorem (`49,963×` sharper than T20 at `p = 4001`, formalizing `wieferich_prime_1093`, `wieferich_prime_3511`, `mirimanoff_prime_11`, [`Collatz/Theory/SharpPadicBakerAndWieferich.lean`](Collatz/Theory/SharpPadicBakerAndWieferich.lean)), and Wieferich-safe 2D Gauss lattices, `collatz_cycle_den_largest_prime_ge_4001` proves every nontrivial Collatz cycle denominator has a prime factor **`q ≥ 4001`** (zero `RawFloor`, zero shards, all 548 odd primes `5 ≤ p ≤ 3989` excluded). Wave 23D ([`Wave23/HammingWeightStoppingAndBranching.lean`](Collatz/Wave23/HammingWeightStoppingAndBranching.lean)) proves every `n > 1` with `popcount n ≤ 6` strictly drops in `≤ 349` steps (`collatz_popcount_le_6_finite_stopping_time`), forcing **`popcount(x_min) ≥ 7`** on every nontrivial cycle and divergent orbit and separating `3n + 1` from both `3n - 1` (`5, 17`) and `5n + 1` (`17, 13`) already at `popcount = 2`.
- **LANDMARK — SUPERPOLYNOMIAL KRASIKOV–LAGARIAS CONVERGENCE (`1 - α*(k) ≪_A k^{-A}` ⇒ `lim_{k → ∞} α*(k) = 1` ⇒ `∀ ε > 0, π_1(N) ≥ c_ε N^{1 - ε}`, ZERO LP SHARDS!), GROWING-MODULUS `3^{⌊n^θ⌋}` COALESCENCE, `p = 3` UNIQUENESS & MONKS AP DENSITY:** **Wave 32B** ([`Wave32/SuperpolynomialKrasikovAndCoalescence.lean`](Collatz/Wave32/SuperpolynomialKrasikovAndCoalescence.lean), 128 theorems) proves joint clock-retaining Syracuse mixing (`joint_affine_sublinear_extra_precision`), arithmetic smoothing (`grouped_transport_sup_bound`), and common short-cylinder minorants (`common_short_cylinder_minorant`) directly from Wave 5/6's renewal machinery — proving **`1/(32 · 7^{k-2}) ≤ 1 - alphaStar k ≤ C_A k^{-A}` for EVERY `A > 0`**, **`lim_{k → ∞} alphaStar k = 1`**, **`∀ ε > 0, ∃ c > 0, ∀ N ≥ 1, π_1(N) ≥ c · N^{1 - ε}` on frozen `Collatz.iter`**, AND **simultaneous equal-clock coalescence across `3^{⌊n^θ⌋}` residue classes** covering all but `O(H / (log H)^A)` odd starts in every interval `(L, L + H]`! *(Note: externally, Mazur (Sept 2026) proved positive lower natural density `π_1(N) ≥ c · N`, while Wave 32B resolves the asymptotic Krasikov–Lagarias `α*(k) → 1` rate superpolynomially inside Lean 4.)* Builds on our level-13 explicit LP milestone `krasikov_lagarias_reach_one_86` (`N^{0.86}`, [`Wave22/KrasikovThirteenAndComparativeLP.lean`](Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean)), Wave 23C ([`Wave23/AsymptoticKrasikovAndTransferSpectrum.lean`](Collatz/Wave23/AsymptoticKrasikovAndTransferSpectrum.lean)) proving `p = 3` is the unique odd multiplier reaching `1` and `1 - alphaStar k ≥ 1/(32 · 7^{k-2})`, and Wave 22C ([`Wave22/MonksAPSufficiencyAndInverseSemigroup.lean`](Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean)) proving full Monks (2006) universal AP sufficiency.
- **Full Terras (1976), Full Korec (1994), Almost-All Bounded Peak Glides, Function-Field `𝔽_2[t]` Collatz & Integer Carry-Forcing, Conway (1972) & Full Super-Polynomial Tao (2022) `ℤ₃` Fourier Decay:** Directly on frozen `Collatz.iter`: Terras (`≤ 3 N^{23/24}`), full Korec (`∀ 3^q < 2^{2p}`), almost-all bounded peak glides (`≤ n^{1+ε}`, [`Wave19/TerrasKorecPowerSavingAndEnvelopes.lean`](Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean), [`Wave21/SyracuseConcentrationAndBoundedGlides.lean`](Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean)); **complete polynomial Collatz conjecture over `𝔽_2[t]`** (`ff_collatz_conjecture`), `carry_blindness_barrier`, and quantitative integer carry-forcing (`≥ 1/3` MSB-carry peak rate; **`> 58.49%` MSB-carry cycle density**, [`Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean)); zero-Baker exclusions through `q_7` & `K ≤ 970` ([`Wave21/HigherConvergentsAndStubbornPrimes.lean`](Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean)); Böhm–Sontacchi, Conway 1972 `GenCollatz`, and Tao `ℤ₃` projective measure + **all-`m` pointwise super-polynomial `O_A(m^{-A})` decay**, exact `m = 5` Mersenne breakdown (`1/63 < |μ̂_5(32)|^2 ≤ 1/59`), and `ℤ₅` spectral inversion (`Θ(m^{-1/2})`) vs. `3n - 1` identical moduli ([`Wave20/TaoThreeAdicMeasureAndFourier.lean`](Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean), [`Wave21/TaoPrimitiveDecayAndRenewal.lean`](Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean), [`Wave23/TaoSuperPolynomialDecayAndRenewal.lean`](Collatz/Wave23/TaoSuperPolynomialDecayAndRenewal.lean)).

### 2. Standalone Theory Tower ([`Collatz/Theory/`](Collatz/Theory/), 23 modules, 1,197 public theorems)
- **From-scratch Non-Archimedean `p`-Adic Baker (`O(p / (log₃ p)²)`) & Formalized Wieferich Primes (`1093`, `3511`):** T20 ([`Collatz/Theory/PadicBakerAndInterpolation.lean`](Collatz/Theory/PadicBakerAndInterpolation.lean)) and T21 ([`Collatz/Theory/SharpPadicBakerAndWieferich.lean`](Collatz/Theory/SharpPadicBakerAndWieferich.lean)) formalize the first from-scratch effective `p`-adic linear forms in two logarithms in Lean 4 via pure-integer `p`-adic interpolation determinants + 2D Gauss-reduced principal-unit lattices, achieving true Yu/Bugeaud–Laurent linear-in-`p` scaling (`49,963×` sharper at `p = 4001`), certifying `wieferich_prime_1093`, `wieferich_prime_3511`, and `mirimanoff_prime_11`, and proving `P⁺(2^S - 3^K) ≥ 4001` unconditionally on frozen `Collatz.iter`.
- **Cobham's 1969 Theorem from scratch in Lean 4:** `cobham_theorem` & `cobham_theorem_general` for all multiplicatively independent bases `p, k ≥ 2` via Kronecker density, Hansel's syndeticity, and Morse–Hedlund overlap periodicity ([`Collatz/Theory/CobhamTheorem.lean`](Collatz/Theory/CobhamTheorem.lean)), yielding unconditional all-base Collatz automaticity equivalences (`conjecture_iff_kAutomatic_unconditional`).
- **From-scratch unconditional 3-log Baker-type lower bound (exponent collapsed `2.236 × 10¹⁷×` across T15 → T17 → T18!):** T18 ([`Collatz/Theory/SharperZeroEstimateAndFeldman.lean`](Collatz/Theory/SharperZeroEstimateAndFeldman.lean), 99 theorems) formalizes a full 3D tri-homogeneous Bézout zero estimate on `ℙ¹ × ℙ¹ × ℙ¹` via Krull's height theorem + reusable Feldman binomial polynomials, collapsing the exponent from `42M n^8 H^3` (T15) → `63.6M n^3 H` (T17) → **`1,980,000 n^2 H`** (T18, first admissible `n = 1,740 → 295 → 128 → 76`, `log₂ E = 35.41`), with cap-free and all-`m` upgrades and honest Lean floor-gap walls (`t18_bit_loss_wall`).
- **Exact `p`-adic logarithm & linear-form valuation theory + `62.5%` prime-power denominator exclusion:** T19 ([`Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean`](Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean)) proves pure `ℤ / p^N ℤ` logarithm homomorphism & valuation isometry, exact `p`-adic linear-form valuation laws, and unconditional zero-floor/zero-Baker exclusion of all square denominators, even prime powers, and `5/8` (`62.5%`) of all odd prime-power denominators (`{1, 7, 11, 17, 19} mod 24`) on frozen `Collatz.iter`.
- **Effective two-log bounds, Padé separation & overlapping-window potential (`2.3759`):** All-height optimal-prefactor `log(4/3)/K^{8.89}` (no PNT), `1/(82 K)` CF window up to `K ≤ 10^{105}`, Weak-PNT `C / K^{8.1}`, Laurent–Mignotte–Nesterenko determinant, two-sided moving-shift Padé `M^{6.8}`, and T16's overlapping-window potential `Φ(h, c)` breaking the `2.3958` pair-factor wall to `2.37591396` ([`EffectiveLinearFormsAndPade.lean`](Collatz/Theory/EffectiveLinearFormsAndPade.lean), [`SymmetricPadeAndThreeVarDet.lean`](Collatz/Theory/SymmetricPadeAndThreeVarDet.lean), [`PrimeCancellationPadeAndPairWall.lean`](Collatz/Theory/PrimeCancellationPadeAndPairWall.lean)).
- **Tao's Theorem 1.3 & Krasikov–Lagarias `0.84` on both `3n+1` and `3n-1`:** Full kernel-verified Terence Tao Theorem 1.3 (`tao_theorem_1_3`, [`Collatz/Wave7/TaoFullTheorem13.lean`](Collatz/Wave7/TaoFullTheorem13.lean)) and Krasikov–Lagarias exponent `21/25 = 0.84` (`krasikov_lagarias_root_explicit`, [`Collatz/Theory/KrasikovLagariasLP.lean`](Collatz/Theory/KrasikovLagariasLP.lean)) — together with the exact mirrored theorems for `3n-1` ([`Collatz/Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)).

### 3. Formalized Barriers & Red-Team Elimination Filter
Every research wave includes an adversarial Red-Team track that formally kills blind, vacuous, or insufficient proof routes inside Lean so future contributors don't rediscover dead ends:
- **`four_property_route_sealed`** ([`Wave12/SignSensitiveTaoAndThinClass.lean`](Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)): Positivity + modular root irreducibility + Tao's Theorem 1.3 + Krasikov–Lagarias `0.84` all hold simultaneously on `3n - 1` (which has nontrivial cycles `5` and `17`).
- **`no_residue_filter_separates`** ([`Wave12/Wave12RedTeam.lean`](Collatz/Wave12/Wave12RedTeam.lean)), **`every_nat_two_adic_limit_of_rational_cycles`** ([`Wave19/TwoAdicConjugacyAndBohmSontacchi.lean`](Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean)) & **`finite_depth_root_tree_blind`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)): Finite-modulus residue filters, finite `2`-adic congruences (every `n ∈ ℕ` is a `2`-adic limit of positive rational `3n + 1` cycles), and finite-depth root trees cannot separate `3n + 1` from cycling/non-coalescing maps.
- **`kAutomatic_iff_trivial_indicator`** ([`Wave14/Wave14RedTeam.lean`](Collatz/Wave14/Wave14RedTeam.lean)) & **`korec_cylinder_entropy_wall`** ([`Wave20/SyracusePushforwardAndSpectralGap.lean`](Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean)): Automaticity of `Basin(1)` is circular as a search route, and pure `2`-adic cylinders hit an exact information-theoretic wall at `n^{log₂(3)/2}`.
- **`fixed_r_blind_to_flat_corridor`, `christoffel_exponentially_sparse` & `overlap_ceiling_below_116`** ([`Wave16/Wave16RedTeam.lean`](Collatz/Wave16/Wave16RedTeam.lean)): Fixed-`r`/`q` exclusions miss linear-density corridors (`q ≥ 0.4146 K`), Christoffel words are exponentially sparse, and pairwise/3-circuit overlap chains at `μ ≥ 5.44` stop strictly below `116` at `2^71`.
- **Wave 17F, 20C, 25R & 29R Vacuity, Reach, Entropy, Dual-Vise (`Test 16`) & `5n + 1` Divergence-Mirror (`Test 17`) Audits ([`Wave17/Wave17RedTeam.lean`](Collatz/Wave17/Wave17RedTeam.lean), [`Wave20/Wave20RedTeam.lean`](Collatz/Wave20/Wave20RedTeam.lean), [`Wave25/Wave25RedTeam.lean`](Collatz/Wave25/Wave25RedTeam.lean), [`Wave29/Wave29RedTeam.lean`](Collatz/Wave29/Wave29RedTeam.lean)):** Independently audited all 28 post-20B modules (**0 unsound theorems, 0 statement drift**); established the **17-Test Elimination Filter** adding **Test 14 (Typical-Word Entropy Gate)**, **Test 15 (Aperiodic Integrality Gate)**, **Test 16 (`dual_vise_full_entropy_survival_wall` & `q_21`/`q_43` shutoff)** showing sublinear `T_0 = o(K)` preserves full Shannon entropy & `2^{K/4}` subword-avoiding clusters, and **Test 17 (`five_n_plus_one_benford_and_sturmian_mirror_barrier`)** proving Benford leading-bit equidistribution, low-complexity zero-density, and Sturmian top-bit rigidity hold verbatim on `5n + 1` divergent orbits while opposite `2`-adic expanding weight (`≤ (19/20)^K` vs `≥ 1 - (99/100)^K`) separates `3n + 1` from `5n + 1`.

See [`docs/STATUS.md`](docs/STATUS.md) and [`research/wave17/17f-redteam.md`](research/wave17/17f-redteam.md) for the full module catalog, Elimination Filter table, and open PR roadmap.

---

## Repository Map

```text
collatz-lean/
├── Collatz.lean                 # Root Lake library reaching all 431 Lean files (160 primary + 271 shard files)
├── Collatz/
│   ├── Statement.lean           # Frozen canonical Collatz.Conjecture target
│   ├── Basic.lean               # Base namespace entry
│   ├── Theory/                  # 23 reusable Lean 4 + Mathlib4 theory modules (T1–T21, T14C, L1; 1,197 thms)
│   ├── Wave1/ .. Wave34/        # 135 primary wave modules + 271 zero-import/pure-core shard files
│   └── Contrib/<Handle>/Wave<k>/# Collision-free namespace for external contributor & agent waves
├── docs/
│   └── STATUS.md                # Full module index, Elimination Filter & Open PR Targets
├── research/
│   ├── README.md                # Guide to research write-ups & epistemic status tags
│   ├── LEDGER.md                # Core chronological wave-by-wave research & proof ledger
│   ├── CONTRIB_LEDGER.md        # Append-only ledger for external Contrib waves (conflict-free)
│   ├── theory/                  # Technical reports for Theory tracks T1–T21 & T14C
│   ├── wave1/ .. wave34/        # Core wave research reports & red-team audits
│   ├── contrib/<handle>/wave<k>/# External contributor wave reports & red-team audits
│   └── literature/              # Audited 2019–2026 literature survey
├── scripts/
│   ├── README.md                # Guide to exact-arithmetic Python/C scripts & CI audit
│   ├── ci_audit.py              # Fast static + axiom verification script (stdlib only)
│   └── *.py, *.c                # Reproducible exact integer/rational verification scripts
├── .github/workflows/           # Lean build + axiom audit CI & lint CI
├── CONTRIBUTING.md              # PR requirements for human contributors
├── AGENTS.md                    # Concise contract for PR-submitting coding agents
└── LICENSE                      # MIT License
```

---

## Quick Start

**Prerequisites:** [`elan`](https://github.com/leanprover/elan) (manages Lean `v4.36.0` automatically from [`lean-toolchain`](lean-toolchain)), Python 3.10+.

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 olean cache (avoids rebuilding Mathlib from source)
lake exe cache get

# 2. Run fast static & hygiene checks (< 2s)
python3 scripts/ci_audit.py --check-links

# 3. Build and kernel-verify all 160 primary modules (+ 271 shards)
lake build

# 4. Single-file verification (fast iteration when working on one module)
lake env lean Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean
```

> **Memory note:** Checking a single module that imports Mathlib typically uses 6–9 GiB RSS; a full parallel `lake build` uses up to ~16–18 GiB RSS. On Linux systems with limited RAM, consider wrapping builds in `systemd-run --user --scope -p MemoryMax=18G lake build`.

---

## Contributing (Humans & AI Coding Agents Welcome)

Pull requests that add kernel-checked Lean 4 theorems, close open targets, sharpen existing bounds, or formalize new proof barriers are warmly welcomed from both human mathematicians and autonomous coding agents:

1. **Read the current frontier & killed routes first:** [`docs/STATUS.md`](docs/STATUS.md) lists every module, the complete **Elimination Filter** of dead-end proof mechanisms, and concrete **High-Leverage Open PR Targets**.
2. **Use the collision-free wave workflow (`Collatz/Contrib/`):**
   - Run orthogonal tracks in tension (positive proof, permanent theory, control-map disproof, and mandatory red-team), place modules under `Collatz/Contrib/<Handle>/Wave<k>/`, register imports in [`Collatz.lean`](Collatz.lean), and log a row in [`research/CONTRIB_LEDGER.md`](research/CONTRIB_LEDGER.md). Merged `Contrib` waves are reconciled into core waves, `docs/STATUS.md`, and `research/LEDGER.md` via our Two-Stage Reconciliation Protocol.
   - Humans: [`CONTRIBUTING.md`](CONTRIBUTING.md)
   - Coding agents & multi-agent teams: [`AGENTS.md`](AGENTS.md)
3. **Pass CI before opening a PR:** `python3 scripts/ci_audit.py --check-links` and clean `lake env lean <your_module>` / `lake build` with zero `sorry`, zero warnings, targeted Mathlib imports, and standard-only `#print axioms`.

---

## License & Upstream Attributions

- Repository code and documentation are released under the [MIT License](LICENSE).
- Selected proofs include Apache-2.0 licensed upstream ideas/adaptations with explicit attribution notices preserved in their respective modules and reports (including Trevor Morris's `tao-collatz` in Wave 7B and Justin Alick / Lee Marshall's `collatz-m-cycles` notice in Theory T5).
