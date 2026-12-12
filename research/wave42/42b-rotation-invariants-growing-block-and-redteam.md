# Wave 42B: Independent Red-Team Audit of Waves 40A–41B, Multi-Rotation Word-Recovery Theory, Exponential-Height (`M · r ≤ V^{1 - δ}`) Cyclotomic Resultants, & General Odd-Multiplier (`q x + 1`) Obstructions

- **Lean module:** `Collatz/Wave42/RotationInvariantsGrowingBlockAndRedTeam.lean` (`21` public theorems, `1` public definition `rotProj`, `9` private helpers, `1,820` lines, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, targeted imports only, all `21/21` EOF `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, build time `0:47.28`, peak RSS `7,312,556 KiB` (`6.97 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave42_42b.py` (`566` lines, automated 4-module Wave 40A–41B + Wave 42B audit, frozen `Statement.lean` SHA-256 check, exact `ord_{71}(2) = 35` & `ord_{14303}(2) = 7151` Test 27 word-recovery + reflection-persistence checks, exponential-height `M · r ≤ V^{2/3}` verification up to `321`-bit `M`, exhaustive `1,332` primitive `2..5`-block `5x + 1` verification, and `7x + 1` verification, exit code `0`)
- **Audit Scope:** All `4` Lean modules shipped across Waves 40A–41B (`18,581` total lines, `127` public theorems/lemmas, `154` private helpers, `127/127` (`100%`) EOF `#print axioms` coverage), anchored against frozen `Collatz/Statement.lean` (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

`Collatz.Conjecture` remains **OPEN** — neither proved nor disproved.

---

## 1. Executive Summary & Audit Verdict

**Overall Soundness Verdict for Waves 40A–41B: SOUND (`4/4` modules, `127/127` public theorems/lemmas verified with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`/`opaque`, ZERO monolithic `import Mathlib`, `100%` (`127/127`) EOF `#print axioms` coverage, ZERO public-hygiene leaks, and frozen `Collatz/Statement.lean` untouched).**

Alongside the full adversarial Red-Team audit of Waves 40A–41B, Wave 42B delivers **three new kernel-verified global pillars**:

1. **Pillar 1 — 15-Way No-Divergence Rosetta Stone & Audited Wave 40A–41B Summary:**
   - `collatz_no_divergence_fifteen_way_rosetta_stone`: upgrades Wave 40B's 10-way No-Divergence `List.TFAE` directly on frozen `Collatz.iter` to a **15-way `List.TFAE`**, incorporating Wave 40A's 3 Mellin-spectrum conditions (`∀ ℓ, atomicFourierCoeff ℓ = 0`, `atomicFourierCoeff 0 = 0`, `‖atomicFourierCoeff ℓ‖ → 0`) and Wave 41A's 2 resonant/Fejér criteria (`0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ)`, `fejerEnergy → 0`).
   - `wave40_41_audited_global_summary`: bundles the 15-way No-Divergence Rosetta Stone, Wave 40A's complex-frequency conservation law & `ℓ = 0` reduction, Wave 41A's cutoff/defect unboundedness & Fejér energy bounds, Wave 40B's multi-map (`3x + 1`, `5x + 1`, `3x - 1`) cancellation + unbounded denominator growth, Wave 41B's global bounded-dictionary resultant divergence, and Elimination Filter Tests 26–27.

2. **Pillar 2 — Complete Multi-Rotation Projection Theory & Step-by-Step Word Recovery (Conceptually Explaining Test 27):**
   - Defines `rotProj q m a (j : Fin a.length) : ZMod m := (cycQ q (a.rotate j.1) : ZMod m)` for any positive odd multiplier `q`, nonempty positive word `a`, and divisor `m ∣ (cycD q a).natAbs`.
   - Proves exact zero-detection invariance across rotations (`rotProj_zero_iff`: `m ∣ |cycQ q a| ↔ ∀ j, rotProj q m a j = 0 ↔ ∃ j, rotProj q m a j = 0`), the exact step-by-step multiplicative ratio law with cyclic wraparound (`rotProj_step_law`: `(2 : ZMod m) ^ (a.get j) * rotProj q m a (j + 1) = (q : ZMod m) * rotProj q m a j`), and the **Prime-Conductor Word-Recovery Theorem** (`rotProj_prime_ratio_formula`, `rotProj_prime_word_recovery`): when prime `p ∣ |cycD q a|, |cycD q b|`, `p ∤ |cycQ q a|`, `rotProj q p a = rotProj q p b`, and every letter is `< orderOf (2 : ZMod p)`, **`a = b` identically**!
   - Proves the **Exact Reflection-Persistence Law** (`rotProj_reflection_persistence_law`): if `Q(b) ≡ c - Q(a) (mod p)`, then
     $$Q(\mathrm{rot}_j\,b) \equiv c \cdot q^j \cdot 2^{-S_j(b)} - 2^{S_j(a) - S_j(b)}\, Q(\mathrm{rot}_j\,a) \pmod{p},$$
     so reflection persists at rotation `j` (`Q(rot_j b) + Q(rot_j a) ≡ c · q^j · 2^{-S_j(b)} (mod p)`) **if and only if** `S_j(a) ≡ S_j(b) (mod ord_p(2))` (assuming `p ∤ |cycQ q a|`).
   - Certifies `orderOf (2 : ZMod 71) = 35` (`test27_order_two_mod_71_and_recovery_mechanism`), exceeding every letter `≤ 5` of all 8 Test 27 words — giving the exact algebraic explanation of why Test 27 matched at `j = 1` (`S_1 = 1`) and collapsed at `j = 2` (`S_2(Row 3) = 3 ≢ 2 = S_2(Row 5) (mod 35)`).

3. **Pillar 3 — Exponential-Height (`M · r ≤ V_q^{1 - δ}`) Cyclotomic Resultants & General Odd-Multiplier (`q x + 1`) Obstructions:**
   - Generalizes Wave 41B's two-sided cyclotomic resultant sandwich (`global_odd_multiplier_denom_sandwich`) to **every odd multiplier `q ≥ 3`** (e.g., `5x + 1`, `7x + 1`):
     $$\left(\frac{V_q \sqrt{e}}{M r}\right)^e \;\le\; \mathrm{redDenom}\;q\;a \;\le\; \Delta_q \cdot R_h(U, V_q) \;\le\; \Delta_q \cdot (U + V_q)^e, \qquad V_q = q^\ell < U = 2^s.$$
   - **Shatters Wave 41B's constant-`M` hypothesis** (`exponential_height_denom_lower_bound_odd_q`, `exponential_height_unconditional_divergence_r`, `exponential_height_unconditional_divergence_ell`, `exponential_height_collatz_corridor_divergence`): for ANY odd `q ≥ 3`, ANY fixed `δ ∈ (0, 1)`, and ANY exponentially growing height `M` obeying **`M · r ≤ V_q^{1 - δ}`** (allowing `M ~ q^{(1 - δ) ℓ} / r`), proves unconditionally
     $$\bigl(V_q^{\delta}\sqrt{e}\bigr)^e \;\le\; \mathrm{redDenom}\;q\;a$$
     and **`redDenom q a → ∞` unconditionally** as **`r → ∞`** OR as **`ℓ → ∞`**!
   - Generalizes Wave 41B's pure zero-spectral-estimate ordered-difference obstruction (`pure_ordered_difference_block_obstruction_odd_q`, `pure_ordered_difference_redDenom_odd_q`) to **every odd `q ≥ 3`**, automatically deducing block-entry nonconstancy from `∃ i j < r, q_i ≠ q_j` and proving
     $$\mathrm{redDenom}\;q\;a \cdot \bigl(\max_{i < r} q_i - \min_{i < r} q_i\bigr) \;\ge\; (2^s + q^\ell) \cdot \mathrm{lcm}(T, 2).$$

---

## 2. Pillar 1 — Independent Red-Team Audit of Waves 40A–41B

### 2.1 Complete 4-Module Audit Scoreboard (+ Wave 42B)

Automated audit via `scripts/wave42_42b.py` verified frozen `Collatz/Statement.lean` (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) and inspected all 4 Wave 40A–41B modules (plus Wave 42B itself):

| Wave | Module | Lines | Public Thms/Lemmas | Private Helpers | EOF `#print axioms` | `sorry`/`admit`/`native_decide`/Custom Ax | `import Mathlib` | Direct `Collatz.*` Anchor | Verdict |
|---|---|---:|---:|---:|---:|---|---|---|---|
| **40A** | `Wave40/TwistedHarmonicConservationAndMellinSpectrum.lean` | 3,240 | 28 | 39 | 28 / 28 (100%) | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** |
| **40B** | `Wave40/Wave40RedTeamAndMultiMapCancellation.lean` | 2,738 | 7 | 31 | 7 / 7 (100%) | 0 / 0 / 0 / 0 | No | `Collatz.iter` & `Collatz.Conjecture` | **PASS** |
| **41A** | `Wave41/ResonantTwistedConservationAndFejerEnergy.lean` | 7,506 | 45 | 57 | 45 / 45 (100%) | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** |
| **41B** | `Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean` | 5,097 | 47 | 27 | 47 / 47 (100%) | 0 / 0 / 0 / 0 | No | `import Collatz.Statement` (cycle anchor via `RealizesCycle`) | **PASS** |
| **Subtotal** | **4 audited modules (Waves 40A–41B)** | **18,581** | **127** | **154** | **127 / 127 (100%)** | **0 / 0 / 0 / 0** | **0** | **3 direct `Collatz.iter`, 1 via `RealizesCycle`** | **ALL SOUND** |
| **42B** | `Wave42/RotationInvariantsGrowingBlockAndRedTeam.lean` | 1,820 | 21 | 9 | 21 / 21 (100%) | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** |

### 2.2 Honest Red-Team Caveat, Vacuity, & Scope Inspection (Waves 40A–41B)

Every single one of the `127` public declarations across Waves 40A–41B is kernel-sound, free of forbidden axioms, and cleanly stated. Our adversarial inspection records **six precise scope and caveat observations**:

1. **Wave 40A (`TwistedHarmonicConservationAndMellinSpectrum.lean`) — Signed vs. Nonnegative Atomic Measure Honesty:**
   - The limiting atomic measure `μ` is a finite **signed** atomic measure whose total integral equals `∑_B F_B ≥ 0`, while individual atoms can carry negative sign. Wave 40A handles this with full honesty: `twisted_spectrum_parseval_energy_bound` proves the unconditional bounds against total variation `‖μ‖_TV = ∑_α |atomicMass α|`, isolates the `∑_B F_B` specialization under the explicit hypothesis `∀ α, 0 ≤ atomicMass α`, and proves unconditional single-phase rigidity. All 4-way Mellin-spectrum equivalences (`all_orbits_bounded_iff_mellin_spectrum_vanishes`) bind directly to frozen `Collatz.iter`.
2. **Wave 40B (`Wave40RedTeamAndMultiMapCancellation.lean`) — Multi-Map Interlacing Scope:**
   - `strict_raney_interlaced_denom_lower_bound` requires explicit arithmetic preconditions (`7 ≤ ℓ`, `ℓ + 3 ≤ s`, `2 ≤ p`, `2 ≤ h`, `Nat.Coprime p h`, `3^ℓ < 2^s`) and delivers `F_p F_h ∣ 5771 · redDenom 3 a`. Together with `quintic_additive_rectangle_exact` (`5x + 1`) and `minus_collatz_lower_convergent_subexp_denom_family` (`3x - 1`), it establishes simultaneous `b ≤ |D|^ε` and `b → ∞` without closing `min_a b(a) → ∞`.
3. **Wave 41A (`ResonantTwistedConservationAndFejerEnergy.lean`) — Vacuity Check on `DivComp` Quantifiers:**
   - Pillar 2 (`divergent_ray_uniform_twisted_resonance` and `compAmplitude_eq_tsum_phaseMass_diff`) universally quantifies over `B : DivComp` (divergent Syracuse components); if `Collatz.Conjecture` is true, `DivComp` is empty and that quantifier is vacuously satisfied, whereas under negation of No-Divergence it is genuinely non-vacuous. Crucially, Pillar 1 (`twistedCutoffConst_cesaroMean_tendsto_one`, `twistedCutoffConst_not_bddAbove`, `twistedHarmonicDefectLim_not_bddAbove`) is **100% unconditional even if all orbits are bounded**, and Pillar 3 (`all_orbits_bounded_iff_resonant_liminf_re_nonneg`, `all_orbits_bounded_iff_fejerEnergy_tendsto_zero`) provides genuine bidirectional `↔` characterizations directly on frozen `Collatz.iter`.
4. **Wave 41B (`CyclotomicResultantPrimorialAndOrderedReflection.lean`) — Anchor Indirection & `gcd(T, D) = 1` Scope:**
   - Wave 41B imports `Collatz.Statement` but does not mention `Collatz.iter` verbatim; its cycle statements anchor via Wave 36B's `RealizesCycle` and `redDenom` (which Wave 36B links to `Collatz.iter`).
   - In `global_bounded_dictionary_denom_sandwich` and `pure_ordered_difference_block_obstruction`, the step coprimality hypothesis `Nat.Coprime T.natAbs (cycD 3 a).natAbs` is essential: on Test 26's 4-prefix step `T = 540 · 3^{ℓ - 7}`, the prime `5 ∣ T` can divide `D` (for example whenever `4 ∣ r` by Fermat's theorem!). Test 26 avoided this cleanly by proving `Nat.Coprime (cycQ 3 a).natAbs (Φ_r(U, V)).natAbs` directly for admissible primorials `r ≥ 105` (where every prime `p ∣ Φ_r(U, V)` satisfies `p > 5`).
5. **Wave 41B Scope Limits Closed by Wave 42B Pillar 3:**
   - Wave 41B's resultant sandwich and divergence theorem held only for **fixed constant `M`** and **`q = 3`**, and its pure ordered-difference theorem required explicit nonconstancy of block entries `n_i`. Wave 42B Pillar 3 shatters all three limitations: allowing **exponentially growing `M` (`M · r ≤ V_q^{1 - δ}`)**, generalizing both the cyclotomic resultant sandwich and pure ordered-difference obstruction to **all odd `q ≥ 3`**, and deriving block-entry nonconstancy automatically from `∃ i j < r, q_i ≠ q_j`!
6. **Wave 41B Test 27 Mechanism Closed by Wave 42B Pillar 2:**
   - Wave 41B verified the concrete `rot j = 2` mod `71` separation on the 8 Test 27 words without proving a general multi-rotation recovery or reflection-persistence theorem. Wave 42B Pillar 2 supplies the complete algebraic theory explaining why `rotProj` recovers words whenever letters `< ord_p(2)` and why reflection persists at step `j` iff `S_j(a) ≡ S_j(b) (mod ord_p(2))`.

### 2.3 Fifteen-Way No-Divergence Rosetta Stone (`collatz_no_divergence_fifteen_way_rosetta_stone`)

`List.TFAE` proves pairwise equivalence among all fifteen characterizations directly on frozen `Collatz.iter`:
- **(1)–(10):** Wave 40B's 10-way No-Divergence Rosetta Stone (`Collatz.iter` boundedness, `escapeEnergy → 0`, `gammaDefect → 0`, `movingSpike → 0`, `ker B_arith = {0}`, aperiodic sublinear trace `liminf = 0`, `escapeDefectFrac = 0`, negative rational periodic approximant escape, `signedWindowMax → 0`, `liminf sup window = 0`).
- **(11)–(13):** Wave 40A's Mellin-spectrum criteria (`∀ ℓ, atomicFourierCoeff ℓ = 0`, `atomicFourierCoeff 0 = 0`, `‖atomicFourierCoeff ℓ‖ → 0`).
- **(14)–(15):** Wave 41A's resonant one-sided target (`0 ≤ liminf_{ℓ ∈ R} Re(twistedTotalDefectLim ℓ)`) and phase-free Fejér energy (`fejerEnergy → 0`).

---

## 3. Pillar 2 — Complete Multi-Rotation Projection Theory & Step-by-Step Word Recovery

For any positive odd multiplier `q`, nonempty positive word `a`, and divisor `m ∣ (cycD q a).natAbs`, define
$$\mathrm{rotProj}\;q\;m\;a\;(j : \mathrm{Fin}\;a.\mathrm{length}) \;:=\; \bigl(\mathrm{cycQ}\;q\;(a.\mathrm{rotate}\;j) : \mathrm{ZMod}\;m\bigr).$$

### 3.1 Core Pillar 2 Lean Theorems

| Theorem | Formal Statement |
|---|---|
| `coprime_two_and_q_of_dvd_cycD` | `m ∣ (cycD q a).natAbs ⇒ Nat.Coprime 2 m ∧ Nat.Coprime q.natAbs m ∧ 0 < m`. |
| `cycQ_rotate_congruence_gen` | `(2 : ZMod m) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod m) = (q : ZMod m) ^ j * (cycQ q a : ZMod m)` (`∀ j ≤ a.length`). |
| `rotProj_step_law` | `(2 : ZMod m) ^ (a.get j) * rotProj q m a (j + 1) = (q : ZMod m) * rotProj q m a j` (cyclic wraparound on `Fin a.length`). |
| `rotProj_zero_iff` | 3-way `List.TFAE`: `m ∣ (cycQ q a).natAbs ↔ (∀ j, rotProj q m a j = 0) ↔ (∃ j, rotProj q m a j = 0)`. |
| `rotProj_prime_ratio_formula` | For prime `p ∣ |cycD q a|` with `p ∤ |cycQ q a|`: `rotProj q p a j ≠ 0` and `(2 : ZMod p) ^ (a.get j) = (q : ZMod p) * rotProj q p a j * (rotProj q p a (j + 1))⁻¹`. |
| `rotProj_prime_word_recovery` | If prime `p ∣ |cycD q a|, |cycD q b|`, `p ∤ |cycQ q a|`, `a.length = b.length`, `rotProj q p a = rotProj q p b`, and all letters of `a, b` are `< orderOf (2 : ZMod p)`, then **`a = b`**. |
| `rotProj_equality_iff_prefix_sum_mod_order` | If `Q(a) ≡ Q(b) ≢ 0 (mod p)`, then `Q(rot_j a) ≡ Q(rot_j b) (mod p) ↔ S_j(a) ≡ S_j(b) [MOD orderOf (2 : ZMod p)]`. |
| `rotProj_reflection_persistence_law` | If `Q(b) ≡ c - Q(a) (mod p)`, then `Q(rot_j b) = c · q^j · (2^{S_j(b)})⁻¹ - 2^{S_j(a) - S_j(b)} Q(rot_j a)` in `ZMod p`; assuming `p ∤ |cycQ q a|`, `Q(rot_j b) + Q(rot_j a) = c · q^j · (2^{S_j(b)})⁻¹ ↔ S_j(a) ≡ S_j(b) [MOD orderOf (2 : ZMod p)]`. |
| `test27_order_two_mod_71_and_recovery_mechanism` | `orderOf (2 : ZMod 71) = 35`, all letters of all 8 Test 27 rows are `≤ 5 < 35`, `S_1(Row 3) ≡ S_1(Row 5) [MOD 35]`, `¬ (S_2(Row 3) ≡ S_2(Row 5) [MOD 35])`, and `rotProj 3 71` uniquely recovers `test27Row 3` among all length-17 words with letters `< 35`. |

### 3.2 Exact Verification on Test 27 (`scripts/wave42_42b.py`)

- Multiplicative orders: `ord_{71}(2) = 35` and `ord_{14303}(2) = 7,151`; maximum letter across all 8 genuine strict Raney Test 27 words is `5 < 35 < 7,151`.
- **100% step-by-step word recovery** verified on all 4 nonzero-mod-71 rows (`Rows 1, 3, 5, 7`) and all 6 nonzero-mod-14303 rows (`Rows 2, 3, 4, 5, 6, 7`).
- **Exact reflection persistence** verified at every `j = 0..16` on the reflection pairs `(Row 3, Row 4)` and `(Row 5, Row 2)` mod `14303` (`c = 411974 ≡ 11490 (mod 14303)`): reflection persists at `j = 1` (`S_1 = 1 = 1`) and breaks at `j = 2` (`S_2(Row 3) = 3 ≢ 2 = S_2(Row 4) (mod 7151)`). Mod `71`, `Row 3` and `Row 5` share `Q ≡ 32 (mod 71)` and `S_1 = 1` (so `Q(rot 1) ≡ 48`), then split immediately at `j = 2` because `S_2(Row 3) = 3 ≢ 2 = S_2(Row 5) (mod 35)`, yielding `36 ≠ 1`.

---

## 4. Pillar 3 — Exponential-Height (`M · r ≤ V_q^{1 - δ}`) Cyclotomic Resultants & General Odd-Multiplier (`q x + 1`) Obstructions

### 4.1 Core Pillar 3 Lean Theorems

| Theorem | Formal Statement |
|---|---|
| `ordered_block_recursion_exact_gen` | General-`q` exact ordered block recursion `cycQ q a = q_0 · lucasQuot (2^s) (q^ℓ) r + T · homogEval (coeffPoly r c) (r - 1) (2^s) (q^ℓ)`. |
| `cyclotomic_resultant_divisibility_odd_q` | For every odd `q ≥ 3`, `gcd(|cycQ q a|, |R_h(2^s, q^ℓ)|) ∣ |Res(activePoly r c, coeffPoly r c)|` under `Nat.Coprime T D`. |
| `global_odd_multiplier_denom_sandwich` | For every odd `q ≥ 3` (`V_q = q^ℓ < U = 2^s`, `Δ_q = U - V_q`): `V_q^e ≤ R_h ≤ (U + V_q)^e`, `redDenom q a ∣ Δ_q · R_h`, and `(V_q √e / (M r))^e ≤ redDenom q a ≤ Δ_q · R_h ≤ Δ_q · (U + V_q)^e`. |
| `exponential_height_denom_lower_bound_odd_q` | For every odd `q ≥ 3` and `δ > 0`, if `M · r ≤ V_q^{1 - δ}` then **`(V_q^δ √e)^e ≤ redDenom q a`**; in the ceiling corridor `2^{r s} < 2 q^{r ℓ}`, `r < V_q` gives `(r^δ √e)^e < (V_q^δ √e)^e ≤ redDenom q a`. |
| `exponential_height_unconditional_divergence_r` | For every odd `q ≥ 3`, `δ ∈ (0, 1)`, and target `N`, `∃ r₀ ≥ 2` such that all primitive `r`-block words (`r ≥ r₀`) with `M · r ≤ V_q^{1 - δ}` satisfy **`N < redDenom q a`**. |
| `exponential_height_unconditional_divergence_ell` | For every odd `q ≥ 3`, `δ ∈ (0, 1)`, and target `N`, `∃ ℓ₀` such that all primitive `r`-block words (`r > 1`, `ℓ ≥ ℓ₀`) with `M · r ≤ V_q^{1 - δ}` satisfy **`N < redDenom q a`** (even for fixed `r = 2`!). |
| `exponential_height_collatz_corridor_divergence` | `q = 3` ceiling-corridor specialization: pointwise `((3^ℓ)^δ √e)^e ≤ redDenom 3 a` and `(r_n → ∞ ∨ ℓ_n → ∞) → Tendsto (redDenom 3 (a n)) atTop atTop`. |
| `pure_ordered_difference_block_obstruction_odd_q` | For every odd `q ≥ 3`, `b > 0` with `D ∣ b · Q_q(a)`, `q_i ≡ q_0 (mod T)`, `gcd(T, D) = 1`, and nonconstant `q_i`: `∃ i₁ i₂ < r, (2^s + q^ℓ) · lcm(T, 2) ≤ b · (q_{i₂} - q_{i₁})`. |
| `pure_ordered_difference_redDenom_odd_q` | Direct `redDenom q a` & `max - min` form: `(2^s + q^ℓ) · lcm(T, 2) ≤ redDenom q a · (sup' q_i - inf' q_i)`. |
| `wave42b_master_package` | Single capstone uniting all three pillars of Wave 42B. |

### 4.2 Exact Arbitrary-Precision Verification Table (`scripts/wave42_42b.py`)

#### Exponentially Growing Height `M · r ≤ V^{1 - δ}` (`q = 3`, `δ = 1/3`, `r = 6`, `e = 5`)

| Ceiling Convergent `(ℓ, s)` | `bits(M)` (`M = ⌊V^{2/3} / 6⌋`) | `bits((V^{1/3} √5)^5)` | `bits(redDenom 3 a)` | Resultant & Sandwich |
|---|---:|---:|---:|---|
| `(17, 27)` | `16` bits | `50` bits | **`154` bits** | Exact PASS |
| `(41, 65)` | `41` bits | `114` bits | **`387` bits** | Exact PASS |
| `(306, 485)` | **`321` bits** | `814` bits | **`2,896` bits** | Exact PASS |

#### General Odd Multipliers `5x + 1` & `7x + 1`

- **`5x + 1` exhaustive check (`(ℓ, s) = (59, 137)`, Wave 40B's 4 certified 3-letter prefixes `Q_5 ∈ {39, 43, 77, 81}`, `T_5 = 2 · 5^{56}` unconditionally coprime to `D`):** all **`1,332`** primitive `r`-block orderings (`r = 2`: `12`, `r = 3`: `60`, `r = 4`: `240`, `r = 5`: `1,020`) verified for exact cyclotomic resultant divisibility, Parseval–AM–GM bound, two-sided denominator sandwich, AND pure ordered-difference obstruction!
- **`7x + 1` check (`(r, ℓ, s) = (3, 4, 12)`, `T_7 = 2 · 7^2 = 98`):** exact `b_7 = 54,878,189,535`, passing both the two-sided resultant sandwich and the pure ordered-difference obstruction.

---

## 5. Verification Log & Isolation Check

- **Lean verification:**
  ```bash
  systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 \
    /usr/bin/time -f "ELAPSED=%E MAX_RSS_KB=%M" \
    lake env lean Collatz/Wave42/RotationInvariantsGrowingBlockAndRedTeam.lean
  ```
  - Exit status: **`0`**
  - Line count: **`1,820`** lines (`21` public theorems, `1` public `def`, `9` private helpers)
  - Elapsed wall-clock time: **`0:47.28`**
  - Peak RSS: **`7,312,556 KiB` (`6.97 GiB`)**
  - Errors / Warnings: **`0` / `0`**
  - `#print axioms` on all **`21/21`** public theorems: strictly **`[propext, Classical.choice, Quot.sound]`**
- **Python verification:** `python3 scripts/wave42_42b.py` — exit status **`0`**
- **Isolation & Hygiene:** Zero modifications to `Collatz.lean`, `README.md`, `docs/STATUS.md`, `research/LEDGER.md`, or `Collatz/Statement.lean`; zero public-hygiene leaks across all 3 deliverables.
