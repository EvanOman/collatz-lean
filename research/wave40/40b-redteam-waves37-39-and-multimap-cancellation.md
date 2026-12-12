# Wave 40B: Adversarial Red-Team Audit of Waves 37A–39B, Expanded Rosetta Stone, 25-Test Elimination Filter, & Multi-Map (`5x + 1`, `3x - 1`) Additive-Rectangle Cancellation

- **Lean module:** `Collatz/Wave40/Wave40RedTeamAndMultiMapCancellation.lean` (`7` public theorems, `2,738` lines, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, all `7/7` EOF `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, build time `1m57.89s`, peak RSS `7,724,144 KiB` (`7.37 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave40_40b.py` (automated 6-module Wave 37A–39B + Wave 40B audit, frozen `Statement.lean` SHA-256 check, and exact arbitrary-precision verification of the `5x + 1`, `3x - 1`, and `3x + 1` strict Raney cancellation families, exit code `0`, `0` failures)
- **Audit Scope:** All `6` Lean modules shipped across Waves 37A–39B (`35,737` total lines, `182` public theorems/lemmas, `455` private helper theorems/lemmas, `175` EOF `#print axioms` lines), anchored against frozen `Collatz/Statement.lean` (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

`Collatz.Conjecture` remains **OPEN** — neither proved nor disproved.

---

## 1. Executive Audit Verdict

**Overall Soundness Verdict: SOUND (`6/6` Wave 37A–39B modules, `182/182` public theorems/lemmas verified with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`/`opaque`, ZERO monolithic `import Mathlib`, ZERO public-hygiene leaks, and frozen `Collatz/Statement.lean` untouched).**

Alongside the full adversarial Red-Team audit of Waves 37A–39B, Wave 40B delivers four permanent formal milestones inside Lean 4:

1. **Master 10-Way No-Divergence Rosetta Stone & 25-Test Capstone Synthesis (Directly on Frozen `Collatz.Statement`):**
   - `collatz_no_divergence_ten_way_rosetta_stone`: a single **10-way `List.TFAE`** directly on frozen `Collatz.iter` boundedness (`∀ n > 0, BddAbove (Set.range (Collatz.iter · n))`), upgrading Wave 38A's 7-way No-Divergence Rosetta Stone with Wave 38B's simultaneous Archimedean + `2`-adic negative-rational-periodic-approximant escape characterization and both of Wave 39A's finite-depth signed restriction criteria (`signedWindowMax → 0` and `liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0`).
   - `collatz_master_rosetta_and_25_test_synthesis`: a single master capstone theorem uniting the **11-way Full-Conjecture `List.TFAE`**, **10-way No-Divergence `List.TFAE`**, **4-way No-Nontrivial-Cycles `List.TFAE`**, all **Tests 18–25** of the Elimination Filter across Waves 37–39, and Pillar 2's multi-map cancellation + unbounded-denominator theorems.
2. **Unbounded Denominator Growth Along Wave 39B's `3x + 1` `D^{1 - o(1)}` Strict Raney Family (`strict_raney_interlaced_denom_lower_bound` & `strict_raney_interlacing_denom_still_diverges`):**
   - Wave 39B proved the upper divisibility `redDenom 3 a ∣ (2^s - 3^ℓ) · F_p · F_h`, achieving `b(a) ≤ D(a)^ε` and permanently refuting `log b ≥ c K`.
   - Wave 40B proves the matching **unconditional lower divisibility** for EVERY valid member `(ℓ, s, p, h)` (`7 ≤ ℓ`, `ℓ + 3 ≤ s`, `2 ≤ p`, `2 ≤ h`, `Nat.Coprime p h`, `3^ℓ < 2^s`):
     $$F_p \cdot F_h \;\mid\; 5771 \cdot b(a), \qquad (2^s)^{p + h - 2} \;\le\; 5771 \cdot b(a)$$
     (where `5771 = 199 · 29`, the exact product of the `{2, 3}`-coprime cores of the additive-rectangle steps `c_p = 398 · 3^{ℓ - 6}` and `c_h = 174 · 3^{ℓ - 6}`).
   - Consequently, `redDenom 3 a → ∞` uniformly along Wave 39B's entire interlacing family, and for every `(ε > 0, K₀, M)` there exist primitive strict Raney ceiling-corridor words simultaneously satisfying `b(a) ≤ D(a)^ε` AND `M < b(a)` — formally establishing why the `D^{1 - o(1)}` family kills positive-proportion height lower bounds `log b ≥ c K` **without** refuting `min_a b(a) → ∞`.
3. **Exact `5x + 1` Additive Rectangle (`39 + 81 = 77 + 43`) & Infinite Strict Raney `D^{1 - o(1)}` Cancellation Family (`quintic_additive_rectangle_exact`):**
   - Certifies the exact 3-letter `5x + 1` additive rectangle (`[1, 1, 4], [2, 3, 1], [1, 2, 3], [3, 1, 2]` with `cycQ 5` values `39, 77, 43, 81` and `39 + 81 = 77 + 43 = 120`), proves the exact two-sided Lucas-quotient sandwich
     $$F_p \cdot F_h \;\mid\; 19 \cdot b_5(a) \quad\text{and}\quad b_5(a) \;\mid\; (2^s - 5^\ell) \cdot F_p \cdot F_h$$
     (unique discrepancy maximum at position `1` of block `0`), and proves that for every `(ε > 0, K₀, M)` there exist primitive strict Raney `5x + 1` ceiling-corridor words (`S = ⌈K log₂ 5⌉`) with `0 < cycD 5 a`, `M < redDenom 5 a`, and `redDenom 5 a ≤ (cycD 5 a)^ε`.
4. **Exact `3x - 1` Lower-Convergent Infinite Strict Raney `D^{1 - o(1)}` Cancellation Family (`minus_collatz_lower_convergent_subexp_denom_family`):**
   - Constructs infinitely many arbitrarily sharp lower convergents `2^s < 3^ℓ` (`3^{r ℓ} < 2 · 2^{r s}`, so `S = ⌊K log₂ 3⌋` and `cycD 3 a = 2^S - 3^K < 0`, matching the positive-cycle sign condition `(-1) · D > 0` for `3x - 1`), proves the exact two-sided sandwich with `U = 3^ℓ > V = 2^s`:
     $$F_p(3^\ell, 2^s) \cdot F_h(3^\ell, 2^s) \;\mid\; 5771 \cdot b(a) \quad\text{and}\quad b(a) \;\mid\; (3^\ell - 2^s) \cdot F_p(3^\ell, 2^s) \cdot F_h(3^\ell, 2^s),$$
     and produces primitive strict Raney lower-corridor words with `cycD 3 a < 0`, `M < redDenom 3 a`, and `redDenom 3 a ≤ |cycD 3 a|^ε` for every `(ε > 0, K₀, M)`.

---

## 2. Pillar 3 — Module-by-Module Red-Team Audit of Waves 37A–39B

### 2.1 Complete 6-Module Audit Scoreboard (+ Wave 40B)

Automated audit via `scripts/wave40_40b.py` inspected all 6 modules shipped across Waves 37A–39B (and Wave 40B itself):

| Wave | Module | Lines | Public Thms/Lemmas | Private Helpers | EOF `#print axioms` | `sorry`/`admit`/`native_decide`/Custom Ax | `import Mathlib` | Frozen Anchor (`Collatz.*`) | Sound? |
|---|---|---:|---:|---:|---:|---|---|---|---|
| **37A** | `Wave37/GramHankelPositivityAndMahlerBergman.lean` | 6,360 | 23 | 70 | 23 / 23 | 0 / 0 / 0 / 0 | No | `Collatz.iter` & `Collatz.Conjecture` | **PASS** *(see §2.2.1)* |
| **37B** | `Wave37/Wave37RedTeamAndRosettaStone.lean` | 5,712 | 15 | 121 | 15 / 15 | 0 / 0 / 0 / 0 | No | `Collatz.iter` & `Collatz.Conjecture` | **PASS** *(closed 35B caveat)* |
| **38A** | `Wave38/SliceEquidistributionAtomicDimensionAndElevenWayRosetta.lean` | 7,039 | 34 | 48 | 34 / 34 | 0 / 0 / 0 / 0 | No | `Collatz.iter` & `Collatz.Conjecture` | **PASS** *(closed 36A caveat)* |
| **38B** | `Wave38/PositiveEntropyShiftExclusionsAndRationalApproximants.lean` | 6,182 | 58 | 50 | 58 / 58 | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** |
| **39A** | `Wave39/FiniteDepthSignedRestrictionAndDyadicMellin.lean` | 5,787 | 22 | 107 | 22 / 22 | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** |
| **39B** | `Wave39/AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean` | 4,657 | 30 | 59 | **23 / 30** *(7 helper lemmas omitted)* | 0 / 0 / 0 / 0 | No | `Collatz.iter` | **PASS** *(minor hygiene note, §2.2.4)* |
| **Subtotal** | **6 audited modules (Waves 37A–39B)** | **35,737** | **182** | **455** | **175 / 182** | **0 / 0 / 0 / 0** | **0** | **6/6 direct frozen anchors** | **ALL SOUND** |
| **40B** | `Wave40/Wave40RedTeamAndMultiMapCancellation.lean` | 2,738 | 7 | 31 | 7 / 7 | 0 / 0 / 0 / 0 | No | `Collatz.iter` & `Collatz.Conjecture` | **PASS** |

### 2.2 Honest Red-Team Findings Across Waves 37A–39B

Every single theorem across all 6 audited modules is kernel-sound, free of forbidden axioms, and faithfully anchored to frozen `Collatz/Statement.lean`. Our adversarial audit records **six concrete precision, scope, and hygiene observations**:

1. **Wave 37A Conditional Arc-Energy Rigidity (`local_bergman_arc_energy_rigidity`) — Properly Scoped & Explicit:**
   - In `Wave37/GramHankelPositivityAndMahlerBergman.lean`, `local_bergman_arc_energy_rigidity` derives `Collatz.Conjecture` under two explicit named hypotheses: `HasPositiveUpperDyadicDensity` and `∃ α β, α < β ∧ HasArcJumpLowerBound (fun n => if basinComp n then 1 else 0) α β`. Both are standard theorem hypotheses (zero custom axioms) and are transparently documented in the module header and capstone `wave37a_master`. All Gram–Hankel equivalences (`collatz_conjecture_iff_gram_hankel_vanishes`, `collatz_conjecture_iff_det_ratio_vanishes`), universal finite-`N` Hankel strict positivity (`finite_hankel_strictly_positive_all_controls`), `2`-adic Cantor target `K_{8/9} ∩ ℤ = {0, 1, 8, 9}`, and mod-9 dual recurrence (`mod9_pointwise_dual_recurrence_iff_conjecture`) are **100% unconditional**.
2. **Closure of Both Prior Conditional Caveats (Wave 35B & Wave 36A):**
   - Wave 37B (`quintic_syracuse_entropy_floor_unconditional`) completely closed Wave 35B's conditional quintic entropy caveat by constructing `quinticPMF n` on `ZMod (5^n)` and proving `8 log(5/4)/(5 log 5) ≤ quinticFineScaleTV n` unconditionally.
   - Wave 38A (`positive_phase_summable_iff_finite_slice_entropy_unconditional`) completely closed Wave 36A's bounded-discrepancy caveat via negative-time `2^a 3^b` Haar equidistribution and summable crossing-zone discrepancies, leaving **zero** open conditional caveats among Waves 30A–36B's global characterizations.
3. **Wave 38B Positive-Entropy Shift Exclusions & `9/8` Limitation Honesty:**
   - Wave 38B (`no_nine_eighths_orbit_without_triple_runs`, `nine_eighths_active_push`, `critical_drift_shift_invariant_exclusion`) establishes closed, shift-invariant exclusions with true infinite-orbit topological entropy approaching `1` bit/symbol (`{12, 21}^ℕ`) and `H_2(1 / log₂ 3) ≈ 0.949956` bits/shortcut step (arbitrary valuations). As Wave 39B's analysis clarifies, integer-realizable orbits are countable, so full symbolic Hausdorff/topological dimension does not by itself eliminate a single exceptional integer unless an arithmetic obstruction (such as Wave 39B's all-word `R_L = o(8^L)` dichotomy) applies directly to it.
4. **Wave 39B EOF `#print axioms` Coverage Gap (`23/30`):**
   - All `23` public `theorem` declarations in `Wave39/AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean` have explicit EOF `#print axioms` checks, while `7` auxiliary public `lemma`s (`bitNat_le_one`, `nineEighthsGapConst_pos`, `coprime_nine_eight_pow`, `nine_pow_mul_inv_zmod`, `card_nonConstBlocks`, `card_blockChoices_nonReserved`, `card_blockChoices_reserved`) were omitted from the EOF block. All `7` are pure elementary arithmetic/combinatorial lemmas used inside the audited theorems (whose `#print axioms` transitively check every dependency), and the file contains zero `sorry`/`admit`/`native_decide`/custom axioms.
5. **Wave 39B `D^{1 - o(1)}` Cancellation Upper-Bound-Only Scope — NOW COMPLETED IN WAVE 40B:**
   - Wave 39B (`infinite_strict_raney_subexponential_denom_family`) chose `p = max 2 N0`, `h = p + 1` and proved the upper divisibility `redDenom 3 a ∣ (2^s - 3^ℓ) F_p F_h`, establishing `b(a) ≤ D(a)^ε` and `gcd(D, Q) ≥ D^{1 - ε}` without formalizing a matching lower bound on `redDenom 3 a`.
   - Wave 40B Pillar 2A closes this gap completely by proving the unconditional lower divisibility `F_p · F_h ∣ 5771 · redDenom 3 a` and `(2^s)^{p + h - 2} ≤ 5771 · redDenom 3 a` for every valid member of Wave 39B's `strictRaneyInterlaced` family, proving `redDenom 3 a → ∞` rigorously inside Lean 4.
6. **Non-Vacuity & Frozen-Anchor Fidelity:**
   - All `6/6` audited modules directly reference frozen `Collatz.iter` (and `37A`, `37B`, `38A`, plus `40B`, directly reference frozen `Collatz.Conjecture`). Every equivalence in the 11-way Full-Conjecture, 10-way No-Divergence, and 4-way No-Nontrivial-Cycles Rosetta Stones binds verbatim to `Collatz/Statement.lean` without quantifier weakening or proxy definitions.

---

## 3. Pillar 1 — Master Expanded Rosetta Stone (11-Way Full Conjecture, 10-Way No-Divergence, 4-Way No-Cycles)

### 3.1 Ten-Way No-Divergence Rosetta Stone (`collatz_no_divergence_ten_way_rosetta_stone`)

`List.TFAE` proves pairwise equivalence among all ten characterizations directly on frozen `Collatz.iter`:

| # | No-Divergence Characterization | Originating Wave / Theorem |
|---:|---|---|
| 1 | Frozen No-Divergence: `∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n))` | `Collatz/Statement.lean` |
| 2 | Escape-energy vanishing: `Tendsto escapeEnergy atTop (nhds 0)` | Wave 34A (`escape_energy_vanishes_iff_all_orbits_bounded`) |
| 3 | Harmonic-defect vanishing: `Tendsto gammaDefect atTop (nhds 0)` | Wave 35A (`gammaDefect_vanishes_iff_all_orbits_bounded`) |
| 4 | Cancellation-free moving-spike vanishing: `Tendsto movingSpike atTop (nhds 0)` | Wave 35A (`moving_spike_vanishes_iff_all_orbits_bounded`) |
| 5 | Trivial arithmetic divergence-operator kernel: `ker B_arith = {0}` on `ℓ²` | Wave 35B (`div_operator_injective_iff_all_orbits_bounded`) |
| 6 | Aperiodic sublinear stationary trace: `liminf syrLimit(U^t x) / U^t x = 0` | Wave 35A (`all_orbits_bounded_iff_aperiodic_sublinear_liminf`) |
| 7 | Exact escape-defect fraction vanishing: `escapeDefectFrac = 0` | Wave 36A (`divergent_escape_defect_dirichlet_bridge`) |
| 8 | Simultaneous Archimedean + `2`-adic escape of negative rational periodic approximants | Wave 38B (`rational_periodic_approximant_escape_iff_no_divergence`) |
| 9 | Finite-depth signed restriction: `Tendsto signedWindowMax atTop (nhds 0)` | Wave 39A (`finite_depth_signed_restriction_iff_all_orbits_bounded`) |
| 10 | Finite-depth signed restriction: `liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0` | Wave 39A (`finite_depth_signed_restriction_iff_all_orbits_bounded`) |

### 3.2 Eleven-Way Full-Conjecture & Four-Way No-Cycles Rosetta Stones

Packaged together inside `collatz_master_rosetta_and_25_test_synthesis`:
- **11-Way Full-Conjecture `List.TFAE`** (Wave 38A): frozen `Collatz.Conjecture`, mod-9 signed sublinear flow (33A), `escapeEnergy → 0 ∧ cycleEnergy → 0` (34A), root-arrival saturation `A_n → (1/2) log(4/3)` (35A), pair-collision sublinear growth `P_n / n → 0` (35A), pair-collision first-difference vanishing `P_{n+1} - P_n → 0` (35A), `ker B = {0} ∧ ker J = {0}` (35B), electrical-network Poincaré inequality (35B), De Mol 3-symbol deletion-2 tag halting (36B), Gram–Hankel determinant ratio `det H_N / det M_N → 0` (37A), and mod-9 pointwise dual recurrence `‖x_H‖_{ℓ¹} / H → 0` (37A).
- **4-Way No-Nontrivial-Cycles `List.TFAE`** (Wave 37B): no nontrivial positive cycles on frozen `Collatz.iter`, `cycleEnergy → 0` (34A), `lateLoss → 0` (35A), and `ker J = {0}` on `ℓ¹` (35B).

---

## 4. Pillar 2 — Multi-Map (`5x + 1`, `3x - 1`) Additive-Rectangle Cancellation & Unbounded Growth of `redDenom`

### 4.1 Unified Two-Sided Block-Interlacing Divisibility Sandwich

For any odd `q > 1`, coprime `p, h ≥ 2`, `r = p h`, `U = max(2^s, q^ℓ) > V = min(2^s, q^ℓ)`, and uniform blocks `B_i` of length `ℓ` and sum `s` obeying the additive-rectangle decomposition
$$Q_q(B_i) \;=\; Q_0 + c_p \mathbf{1}_{p \mid i} + c_h \mathbf{1}_{h \mid i},$$
writing `F_j = lucasQuot U V j = (U^j - V^j) / (U - V)` and `G = F_r / (F_p F_h)`, exact geometric summation yields
$$|D_q(w)| = (U - V) F_p F_h G, \qquad Q_q(w) = G \cdot \bigl(Q_0 F_p F_h + c_p (q^\ell)^{p - 1} F_h + c_h (q^\ell)^{h - 1} F_p\bigr).$$
Because `gcd(F_p, F_h) = 1` and `gcd(F_j, 2) = gcd(F_j, q) = 1`, factoring `c_p = c_{p,\text{core}} \cdot u_p` and `c_h = c_{h,\text{core}} \cdot u_h` with `u_p, u_h` supported strictly on `{2, q}` yields the universal two-sided divisibility sandwich (`block_interlace_denom_sandwich`):
$$b_q(w) \;\mid\; (U - V)\, F_p\, F_h \qquad\text{AND}\qquad F_p\, F_h \;\mid\; (c_{p,\text{core}}\, c_{h,\text{core}})\cdot b_q(w).$$

| Map | Corridor | Additive-Rectangle Prefixes | `Q_q` Values & Identity | `c_p, c_h` Cores (`c_{p,\text{core}} \cdot c_{h,\text{core}}`) | Rotation Index | Lean Theorem |
|---|---|---|---|---:|---:|---|
| **`3x + 1`** | Ceiling `S = ⌈K log₂ 3⌉` (`D > 0`) | `112212, 211221, 211122, 122211` | `977 + 1549 = 1375 + 1151 = 2526` | `199 · 29 = 5771` | `4` | `strict_raney_interlaced_denom_lower_bound`, `strict_raney_interlacing_denom_still_diverges` |
| **`5x + 1`** | Ceiling `S = ⌈K log₂ 5⌉` (`D > 0`) | `114, 231, 123, 312` | `39 + 81 = 77 + 43 = 120` | `19 · 1 = 19` | `1` | `quintic_additive_rectangle_exact` |
| **`3x - 1`** | Lower `S = ⌊K log₂ 3⌋` (`D < 0`) | `112212, 211221, 211122, 122211` | `977 + 1549 = 1375 + 1151 = 2526` | `199 · 29 = 5771` | `4` | `minus_collatz_lower_convergent_subexp_denom_family` |

### 4.2 Exact Arbitrary-Precision Verification Table (`scripts/wave40_40b.py`)

Every row below was verified with exact integer arithmetic, strict Raney + primitivity checks, and exact two-sided `F_p F_h ∣ C · b` and `b ∣ (U - V) F_p F_h` divisibility checks (plus full step-by-step reduced-cycle replay for all instances up to `K = 2,065`):

| Map | `(ℓ, s, p, h)` | `K` | `S` | `sign(D)` | `bits(|D|)` | `bits(gcd)` | `bits(b)` | `log b / log |D|` | `F_p F_h ∣ b` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`3x + 1`** | `(41, 65, 2, 3)` | 246 | 390 | `+1` | 387 | 130 | **257** | `0.6641` | Exact |
| **`3x + 1`** | `(41, 65, 5, 7)` | 1,435 | 2,275 | `+1` | 2,274 | 1,560 | **714** | `0.3140` | Exact |
| **`3x + 1`** | `(306, 485, 13, 17)` | 67,626 | 107,185 | `+1` | 107,183 | 93,120 | **14,063** | `0.1312` | Exact |
| **`5x + 1`** | `(59, 137, 5, 7)` | 2,065 | 4,795 | `+1` | 4,793 | 3,288 | **1,505** | `0.3140` | Exact |
| **`3x - 1`** | `(53, 84, 5, 7)` | 1,855 | 2,940 | `-1` | 2,937 | 2,017 | **921** | `0.3136` | Exact |

> **Structural Meaning:** Across all three maps (`3x + 1`, `5x + 1`, `3x - 1`), additive-rectangle block interlacing produces primitive strict Raney corridor families whose cancellation fraction `log gcd(|D|, Q) / log |D|` approaches `1` (`log b / log |D| → 0`), **permanently killing uniform linear logarithmic height lower bounds `log b ≥ c K`**. Yet at the very same time, the unconditional lower divisibility `F_p F_h ∣ C · b` forces `b(a)` itself to diverge exponentially in `s (p + h - 2)` (`257 → 714 → 14,063` bits on `3x + 1`), leaving the true target **`min_{a ∈ primCorridor K} b(a) → ∞`** (equivalent to all-fixed-`d` cycle finiteness by Wave 36B) completely open!

---

## 5. Updated 25-Test Elimination Filter (Tests 1–25)

Every future Collatz proof proposal must clear **all 25 kernel-verified barrier gates** inside Lean 4:

| Test # | Sealed / Refuted Mechanism | Core Barrier Reason | Canonical Lean Witness |
|---:|---|---|---|
| **1** | Four-property density route (`positivity + irreducibility + Tao 1.3 + KL 0.84`) | Holds verbatim on `3n - 1` (cycles `5, 17`) | `Wave12`: `four_property_route_sealed` |
| **2** | Pure finite-quotient / `2`-adic / Mahler spectral gaps | `3n + 1`, `3n - 1`, `3n + 5` share conjugate transfer operators & Mahler spectra | `Wave10`: `two_adic_sign_involution_conjugacy` |
| **3** | Finite-modulus residue filters & fixed-horizon joining | Blind to cycling `3n + d` maps; no bounded joining horizon | `Wave12RedTeam`: `no_residue_filter_separates` |
| **4** | Finite-depth backward root-tree invariants | Matches non-coalescing graft fixing `c > max(B, 2^71)` | `Wave14RedTeam`: `finite_depth_root_tree_blind` |
| **5** | Nontrivial `k`-automata for `Basin(1)` | Circular: `IsKAutomatic k collatzInd` holds iff trivial indicator | `Wave14RedTeam`: `kAutomatic_iff_trivial_indicator` |
| **6** | Base-6 local CA / blind Lyapunov ranks | Zero-carry locality holds verbatim on `3n - 1` and `5n + 1` | `Wave10RedTeam`: `locality_barrier` |
| **7** | Chamberland Fatou/Julia sign asymmetry alone | `f(x) + λ sin(πx)` flips positive/negative cycle stability at `λπ ≈ 2.075` | `Wave11RedTeam`: `perturbed_fatou_julia_sign_reversal` |
| **8** | Naive ABC triple & single-block Ideal Waring | T8 two-log beats naive ABC by `10^{8169}×`; Waring blind to `3n+5`/`3n+13` | `Wave11/12RedTeam`: `waring_blind_countermodels` |
| **9** | Quotient-gap CRT filter & small-prime evasion | Silent on convergent-close flat corridor; `D ≡ 1 (mod p)` evasion | `Wave14RedTeam`: `crt_gap_filter_systematic_failure` |
| **10** | Reset-color / bounded-lookahead / all-base sync-automatic SRS | `27 → 890` trace kills reset-color; no base-`b` sync-automatic SRS order | `Wave5/33B`: `no_sync_auto_all_base_srs` |
| **11** | Matveev-shape 3-log, pure Method-B `r=4`, fixed-base scalar envelopes | Perron `> 1.41`; finite circuit ceilings even at `2^71` | `Wave14/15`: `three_log_no_gain_over_pair_wall` |
| **12** | Raney all-sign closure, fixed-`r`/`q`, & vacuous `hunbal` exclusions | Logarithmic Raney ceiling `r ≤ 2 log₂(K₀+1) + 1`; unimodularity empties `hunbal` | `Wave16/17RedTeam`: `raney_logarithmic_r_ceiling` |
| **13** | Qualitative `2`-adic escape, Korec `log₂(3)/2` wall, sublinear KL LP (`α < 1`) | Rational `2`-adic density; `3n - 1` has `N^{0.86}` basins; all `3^k` LP `< 1` | `Wave19/22`: `krasikov_lp_all_k_strictly_below_one_real` |
| **14** | Carry-free `𝔽_2[t]` / parity-vector & Monks AP sufficiency alone | `𝔽_2[t]` `3n+b` cycles without divergence; AP transitivity holds on `3n-1`/`5n+1` | `Wave22`: `carry_blindness_barrier`, `ap_sufficiency_basin_mixing_barrier` |
| **15** | Non-overlap critical-drift `S_K/K → log₂ 3` & `Γ_n ≥ 0` / subcritical `ℓ²(n^α)` | `Γ_{13} < 0`; `B` has zero gap on `ℓ²(n^α)` (`α ≤ 1`); finite-support Hardy trap | `Wave35A/B`: `gammaDefect_thirteen_neg`, `subcritical_weighted_l2_no_gap` |
| **16** | Dual-Vise sublinear Raney excursions (`T_0 = o(K)`), absolute Fourier, small-CRT sieves | Full entropy `H(K/S)` survives (`q_21`/`q_43` shutoff); `‖f̂‖_1 ≥ 2^{S/50}`; `log m log log m = o(K)` equidistribution | `Wave29R/36B`: `dual_vise_full_entropy_survival_wall`, `absolute_fourier_exponential_barrier` |
| **17** | `5n + 1` Benford / Sturmian / low-complexity divergence mirror & `c_∞ = ∞` wall | Finite-`c_∞` `5n + 1` orbits mirror Benford/Sturmian verbatim; global Sturmian breaks at `c_∞ = ∞` | `Wave29R`: `five_n_plus_one_benford_and_sturmian_mirror_barrier` |
| **18** | Martingale + Haar-mean-`1` + exponential `L^1` + all-`L^q` moments + scalar conservation & Test-18 first-period control | Explicit depth-13-matching ternary martingale has `∀ q ≥ 1, sup_n ⟨ρ̃_n^q⟩ < ∞` and `Γ̃_n = D̃_n - C_3` yet `lim Γ̃_n < 0`, AND its first-period excess blows up exponentially `≥ c k 2^{k/3}` (plus finite-`N` Hankel `det H_N > 0` holds across all 4 control maps) | `Wave37A/37B/39A`: `finite_hankel_strictly_positive_all_controls`, `martingale_moment_conservation_barrier`, `test18_martingale_period_excess_exp_blowup` |
| **19** | Unconditional `5x + 1` fine-scale mixing / entropy-deficit wall | Actual quintic offset law on `ZMod (5^n)` obeys `H_n ≤ n log 4`, chord bound, and antitonicity, forcing `τ_n^{(5)} ≥ 8 log(5/4)/(5 log 5) > 0` for all `n` | `Wave37B`: `quintic_syracuse_entropy_floor_unconditional` |
| **20** | Purely local coalescing phase-flow rigidity (decoupled binary/ternary coordinates) | Explicit `DecoupledNode` unrolling `-5 → -7 → -5` satisfies exact inverse transfer, synchronous coalescence, `P(t-1)-P(t)=q(t)`, `∑ |q(t)| < ∞`, `P(t) → 0`, `P(-m) → F > 0`, `2/7 ≤ P(t-1)/P(t) ≤ 11/7`, `μ_t({u}) ≤ 3/4` | `Wave37B`: `decoupled_phase_flow_countermodel` |
| **21** | Natural Bernstein–Ridout / Subspace-Theorem 6-form truncation | For every triple of linearly independent pairs of linear forms at `{∞, 2, 3}`, the 6-form product at `(3^K, syrCarry x K)` is bounded below by `c > 0` for all `K ≥ K₀` (canonical product `≥ 1`), ruling out `< H^{-ε}` power saving | `Wave38B`: `bernstein_ridout_product_lower_bound_barrier` |
| **22** | Signed-block averaging over subexponential multiplicative blocks followed by triangle-inequality inversion | Block-averaged exponential sum over `h` units satisfies `‖G‖_1 ≥ 2^{S/50} · h^{-3/2}` (and `‖G‖_2^2 ≥ M/h`, `‖G‖_4^4 ≤ E_D`) | `Wave39B`: `signed_block_averaging_exponential_barrier` |
| **23** | BGK multiplicative-subgroup expansion alone | For every prime `p`, `∑_{t ≠ 0} G_U(t) = p Z_p - |A|` is strictly invariant under any `U`-averaging; even maximal `U = (ZMod p)ˣ` yields `G(t) = (p Z_p - |A|)/(p - 1)` | `Wave39B`: `bgk_trivial_mode_invariance_barrier` |
| **24** | All proper signed conductors + all Fourier magnitudes (for general residue sets) | For every `D > 1` coprime to `6`, explicit equicardinal reflection sets `A, B ⊂ ZMod D` (`0 ∈ A, 0 ∉ B`) match all nonprimitive signed Fourier coefficients AND all Fourier magnitudes (explicit 4-element witness mod `1,015,513 = 71 · 14,303`) | `Wave39B`: `all_proper_conductors_and_magnitudes_reflection_barrier`, `cycle187_conductor_reflection_witness` |
| **25** | Uniform positive-proportion reduced-denominator height lower bounds `log b ≥ c K` (on `3x + 1`, `5x + 1`, & `3x - 1`) | Infinite primitive strict Raney corridor families achieve `b(a) ≤ |D(a)|^ε` (`gcd(|D|, Q) ≥ |D|^{1 - ε}`) across `3x + 1`, `5x + 1`, and `3x - 1` via exact additive rectangles — while `F_p F_h ∣ C · b(a)` forces `b(a) → ∞` | `Wave39B/40B`: `infinite_strict_raney_subexponential_denom_family`, `refutes_uniform_positive_proportion_height_bound`, `quintic_additive_rectangle_exact`, `minus_collatz_lower_convergent_subexp_denom_family`, `strict_raney_interlacing_denom_still_diverges` |

### Strategic Surviving Attack Surface (Clearing All 25 Tests)

1. **No-Divergence:** Finite-depth signed restriction (`liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0`, Wave 39A) in the delayed-transport window `B_k < n ≤ 3^k`, demodulated dyadic Mellin high-frequency decay (`‖atomicFourierCoeff ℓ‖ → 0`, Wave 39A), or simultaneous Archimedean + `2`-adic periodic-approximant escape (Wave 38B).
2. **`{12, 21}^ℕ` / `9/8` Confinement:** Wave 39B's all-word 18-row arithmetic dichotomy (`RealizesNineEighths b ↔ R_L(b) / 8^L → 0`), targeting the exact simultaneous `2`-adic + Archimedean all-scale constraint `R_L = O((9/8)^{17 L})`.
3. **Cycle Finiteness:** Sublinear-yet-unbounded reduced-denominator rigidity (`min_a b(a) → ∞` despite `D^{1 - o(1)}` cancellation) exploiting the ordered `Q_3(a)` word recursion across primitive frequencies, or global mod-9 dual / electrical-network / `ker J = {0}` obstructions.

---

## 6. Wave 40B Formalized Theorem Inventory (`Collatz/Wave40/Wave40RedTeamAndMultiMapCancellation.lean`)

All `7` public theorems compile with `0` errors, `0` warnings, and strictly `[propext, Classical.choice, Quot.sound]`:

| # | Public Theorem | Pillar | What It Formally Proves |
|---:|---|---|---|
| 1 | `collatz_no_divergence_ten_way_rosetta_stone` | Pillar 1 | Single **10-way `List.TFAE`** directly on frozen `Collatz.iter` boundedness uniting Waves 34A, 35A (×3), 35B, 36A, 38B, and 39A (×2) |
| 2 | `redDenom_rotate_gen` | Pillar 2 | Exact rotation invariance `redDenom q (a.rotate k) = redDenom q a` for every positive odd `q` and nonempty positive valuation word `a` |
| 3 | `strict_raney_interlaced_denom_lower_bound` | Pillar 2A | Exact two-sided Lucas-quotient sandwich `redDenom 3 a ∣ (2^s - 3^ℓ) F_p F_h`, `F_p F_h ∣ 5771 · redDenom 3 a`, and `(2^s)^{p + h - 2} ≤ 5771 · redDenom 3 a` along Wave 39B's `strictRaneyInterlaced` family |
| 4 | `strict_raney_interlacing_denom_still_diverges` | Pillar 2A | Uniform unbounded growth `redDenom 3 a → ∞` along Wave 39B's `strictRaneyInterlaced` family AND simultaneous `(M < redDenom 3 a ∧ redDenom 3 a ≤ (cycD 3 a)^ε)` primitive strict Raney ceiling-corridor witnesses |
| 5 | `quintic_additive_rectangle_exact` | Pillar 2B | Certified `5x + 1` additive rectangle (`39 + 81 = 77 + 43`), exact two-sided sandwich `F_p F_h ∣ 19 · redDenom 5 a` and `redDenom 5 a ∣ (2^s - 5^ℓ) F_p F_h`, and infinite `5x + 1` primitive strict Raney ceiling-corridor `D^{1 - o(1)}` cancellation family with `M < redDenom 5 a` |
| 6 | `minus_collatz_lower_convergent_subexp_denom_family` | Pillar 2C | Exact `3x - 1` lower-convergent (`S = ⌊K log₂ 3⌋`, `cycD 3 a < 0`) two-sided sandwich `F_p F_h ∣ 5771 · redDenom 3 a` and `redDenom 3 a ∣ (3^ℓ - 2^s) F_p F_h`, and infinite primitive strict Raney `D^{1 - o(1)}` cancellation family with `M < redDenom 3 a` |
| 7 | `collatz_master_rosetta_and_25_test_synthesis` | Capstone | Single master synthesis uniting the 11-way Full-Conjecture `List.TFAE`, 10-way No-Divergence `List.TFAE`, 4-way No-Cycles `List.TFAE`, and Elimination Filter Tests 18–25 (including multi-map cancellation and `redDenom → ∞`) |

---

## 7. Verification Log

- **Lean verification:**
  ```bash
  systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 \
    /usr/bin/time -f "ELAPSED=%E MAX_RSS_KB=%M" \
    lake env lean Collatz/Wave40/Wave40RedTeamAndMultiMapCancellation.lean
  ```
  - Exit status: `0`
  - Line count: `2,738` lines (`7` public theorems, `31` private helpers)
  - Elapsed wall-clock time: `1:57.89`
  - Peak RSS: `7,724,144 KiB` (`7.37 GiB`, strictly `< 9 GiB`)
  - Errors / warnings: `0` / `0`
  - `#print axioms` on all `7/7` public theorems: strictly `[propext, Classical.choice, Quot.sound]`
- **Python verification:**
  ```bash
  python3 scripts/wave40_40b.py
  ```
  - Exit status: `0` (frozen `Statement.lean` SHA-256 verified, all 6 Wave 37A–39B modules + Wave 40B audited, exact multi-map `5x + 1`, `3x - 1`, and `3x + 1` cancellation & unbounded-growth verifications passed)
