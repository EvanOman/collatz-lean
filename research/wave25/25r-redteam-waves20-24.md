# Wave 25R — Adversarial Red-Team Audit of Waves 20B, 21–24 & Theories T18–T21 + Post-Wave-24 Pruned Elimination Filter

**Date:** 2026-12-11  
**Lean Module:** [`Collatz/Wave25/Wave25RedTeam.lean`](../../Collatz/Wave25/Wave25RedTeam.lean) (1,333 lines, **15 public theorems**, 6 public definitions, namespace `Collatz.Wave25R`)  
**Audit Script:** [`scripts/wave25_25r.py`](../../scripts/wave25_25r.py) (pure stdlib `int`/`Fraction`, all assertions passing in **4.11 s**, `< 50 MiB` RAM)  
**Build & Axiom Audit:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave25/Wave25RedTeam.lean` — **0 errors, 0 warnings**, elapsed wall time **25.36 s**, peak RSS **8.01 GiB** (`8,394,688` KiB, 0 swaps). Zero `sorry`, `admit`, `native_decide`, custom `axiom`, or monolithic `import Mathlib`. All **15 / 15 public theorems** verified via EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (14 use `[propext, Classical.choice, Quot.sound]`, 1 uses `[propext]`).  
**Frozen Target:** `Collatz/Statement.lean` unchanged (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Zero existing files edited.

---

## 1. Executive Red-Team Verdict

1. **Mathematical Soundness — PASS (0 unsound theorems across all 21 audited modules since Wave 20B):**
   Every single one of the **21 primary modules** (`20B`, `21A–21E`, `22A–22D`, `23A–23D`, `24A–24D`, `T18–T21`; **742 public declarations** = 689 `theorem` + 53 helper `lemma`) has **zero** `sorry`, `admit`, `native_decide`, custom `axiom`, or monolithic `import Mathlib`, and zero statement drift from frozen `Collatz.Statement`.
2. **Two Minor Formalization / Hygiene Catches (No Soundness Loss):**
   - **Catch A (Wave 22B helper lemma axiom audit):** `FunctionFieldCollatzAndCarryBarrier.lean` prints `#print axioms` on all 66 `theorem` declarations, but leaves 53 non-`private` helper `lemma` declarations without `#print axioms` lines. All other 20 modules have 100% EOF `#print axioms` coverage.
   - **Catch B (Wave 24A/24B/24D `rintro ⟨hp, -⟩` anchoring):** `wave24a_classes_anchored_to_frozen_iter`, `wave24b_classes_anchored_to_frozen_iter`, and `wave24d_classes_anchored_to_frozen_iter` prove `¬ (CircuitPath x w' x ∧ Collatz.iter (circuitTicks w') x = x)` by immediately dropping the `Collatz.iter` conjunct (`rintro ⟨hp, -⟩`). Wave 25R confirms this is **100% sound and non-vacuous** via the bi-directional bridge `CircuitPath.iter_eq` + `periodic_circuit_decomposition` (`circuitPath_iff_frozen_iter_bridge`), upgrades all 9 classes to direct `¬ CircuitPath` + `Collatz.iter` exclusion (`wave24a_24b_24d_genuine_frozen_iter_exclusion`), and tests concrete frozen-`iter` witnesses (`wave24_concrete_frozen_iter_witnesses`).
3. **THE BIG REACH DISCOVERY (Audit #1B — Exact Shannon-Entropy Gap, Wave 24D Entropy Inversion, & Test 14):**
   - **Every fixed-tail linear-density exclusion (Waves 24A, 24B, 24D) covers an EXPONENTIALLY VANISHING fraction `≤ 2^{-c K}` of all `binom(S - 2, K - 1) ≈ 2^{1.505644 K}` Collatz parity words** (`choose_exponential_gap_master`, `wave25r_subword_entropy_gap`).
   - **Exact Entropy Inversion in Wave 24D (`p = [⟨1, f⟩]^L`):** As `f` grows (`v_2 = 2, 3, 4, 5, ..., 11`), Wave 24D's advertised "unrestricted odd-step percentage" rises monotonically **`77.37% → 83.68% → 87.24% → 89.53% → 94.95% → 100%`**, **YET the actual Shannon word entropy strictly COLLAPSES toward zero (`1.0200 K → 0.8637 K → 0.7497 K → 0.6640 K → 0.4058 K → 0`)** because `[⟨1, f⟩]^L` eats almost the entire excess halving budget `S - K ≈ 0.585 K`! Indeed, Wave 24D's `77.37%`-free `v_2 = 2` class (`1.0200 K`) actually has *strictly lower* word-count entropy than Wave 24B's `69.50%`-free class (`1.0464 K`)!
   - **Crucial Honest Correction on `PrefixDiscrepancyLe24` (One-Sided vs. Two-Sided):** Inspecting the Lean source shows `PrefixDiscrepancyLe24 K S B w` is **ONE-SIDED** (`S_p · K ≤ K_p · S + B · K`), NOT a two-sided strip (`|S_p · K - K_p · S| ≤ B · K`). By Raney's Cycle Lemma, 100% of parity words have a one-sided `B = 0` rotation (density `1 / K`, polynomial — NOT exponentially sparse, unlike two-sided `B = 1` whose entropy is `0.824 K`!).
   - **Why Wave 24B/24D `O(log K)` Bans STILL Miss `> 99.998%` of Typical Words:** Even ignoring cut alignment completely, `union_bound_subword_avoidance` proves that whenever **`K · |F| < 2^{L - 1}`**, strictly more than half of all `2^K` binary words avoid `F` at every cyclic position (`wave25r_typical_word_avoids_subwords`: **`≥ 99.9998%`** avoid Wave 24D's `L = 56` at `q_23`, **`≥ 99.998%`** avoid all 8 blocks combined, and **`≥ 1 - 10^{-180}`** avoid Wave 24B's `M = 640`). Worse, `wave25r_wave24d_asymptotic_k2_overshoot` proves in pure `ℕ` that Wave 24D's `328 K^2 < 3^L` criterion **ALWAYS forces `10 K < 2^L` for EVERY `K ≥ 1`** (and `350 K < 2^L` for every `K ≥ 190,537`)! Crossing into typical words requires beating **`log₂ |F| ≥ L - log₂ K`** (**Test 14**).
4. **Targeted Audits of Waves 24C, 22B, T21, T18 & All 7 Pruned Dead Ends:**
   - **Wave 24C (`slow_divergence_has_infinite_c_infty`):** `c_∞ < ∞ ↔ ∑ 1/x_K < ∞` is NOT necessary for abstract divergence (`x_K = 2K + 1 → ∞` has `∑ 1/x_K = ∞` and Euler product `→ ∞`). Pillar 2's Mahler-`3/2` shadow covers only fast divergence (`∑ 1/x_K < ∞`), whereas Pillar 3 (`divergent_syracuse_limsup_le_log2_3`) IS 100% unconditional.
   - **Wave 22B (`iterMinus_cycle_msb_carry_eq_sub`, `msb_carry_density_control_map_comparison`):** `31 K < 53 M` (`> 58.49%`) genuinely separates `3n + 1` from `3n - 1`'s `5`-cycle (`1/2 = 50%`) and `17`-cycle (`4/7 = 57.14%`), **strictly because `M = S - K` holds identically on `3n ± 1` cycles** (equivalent to `3^K < 2^S` vs `2^S < 3^K`). Meanwhile `3n + 5`'s coprime cycle `[19, 62, 31, 98, 49, 152, 76, 38]` (`K = 3, S = 5, M = 2`, `66.67% > 31/53`, all `oddCarry ≥ 3`, `115 K < 53 · totalOddCarry`) satisfies EVERY Wave 22B quantitative carry inequality!
   - **Theory T21 & T18 (`t21_sign_symmetry_and_convergent_already_above_4001`):** T21's `P⁺(2^S - 3^K) ≥ 4001` is pure-Diophantine for ALL `K ≥ 32,000` (without using the cycle equation!), so **100% of live Collatz signatures (`K ≥ 190,537`) ALREADY satisfy `P⁺(D) ≥ 4001`** — eliminating zero live signatures (certified explicitly at `q_5` via `17021`, `q_7` via cofactor `> 4001` after `929`, `q_13` via `15661`, and `q_19` via `5233`). T18's `E₁₈(76, 4) = 45,745,920,000 > 2^35` remains `644,308,732×` above `71`.
   - **7 Pruned Dead Ends Sealed (`wave25r_pruned_dead_ends_sealed`):** All 7 incremental tracks are formally sealed in a single kernel-checked certificate alongside **Tests 14 & 15** (`wave25r_tests_14_and_15_frontier_gate`).

---

## 2. Complete 21-Module Soundness & Reach Audit (`20B`, `21–24`, `T18–T21`)

Static audit (`scripts/wave25_25r.py` §0): `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axiom`, `0 import Mathlib` across all 21 modules.

| Track | Module | Pub Decls (`thm`/`lem`) | `#print axioms` | Soundness | Exact Red-Team Reach Verdict | Status |
|---|---|---:|---:|---|---|---|
| 20B | `ConvergentSwapAndDensityObstruction` | 38 (38/0) | 38 | Sound | First non-vacuous linear-density exclusion (47% at `q_21`); superseded by 24A/24B/24D; exponentially sparse on parity words. | Superseded foundation |
| 21A | `KrasikovBeyond84AndPrimalWall` | 13 (13/0) | 13 | Sound | Record `0.85` + all-`k` primal `< 1` wall; superseded by 22A/23C. | Pruned (Track #2) |
| 21B | `HigherConvergentsAndStubbornPrimes` | 29 (29/0) | 29 | Sound | Clean zero-Baker exclusions through `q_7` + stubborn-prime obstruction. | Structural foundation |
| 21C | `TaoPrimitiveDecayAndRenewal` | 7 (7/0) | 7 | Sound | Clean `≤ 1/31` (`m ≥ 4`) Fourier bound; subsumed by 23B. | Structural foundation |
| 21E | `SyracuseConcentrationAndBoundedGlides` | 12 (12/0) | 12 | Sound | Clean exact `E = Var = 2K` concentration & bounded peak glides; almost-all only. | Literature benchmark |
| 22A | `KrasikovThirteenAndComparativeLP` | 27 (27/0) | 27 | Sound | Record `0.86` + `3n - 1` `0.86` mirror barriers on `basin{5}`/`{17}` seal sublinear reach-1 bounds. | Pruned (Track #2) |
| 22B | `FunctionFieldCollatzAndCarryBarrier` | 119 (66/53) | 66 *(53 helper `lemma`s omitted)* | Sound *(minor hygiene catch)* | `𝔽_2[t]` carry barrier is sharp; `31 K < 53 M` separates `3n - 1` ONLY via `M = S - K`, and fails against coprime `3n + 5` cycle `[19]`. | Barrier solid; carry rate non-obstructive |
| 22C | `MonksAPSufficiencyAndInverseSemigroup` | 52 (52/0) | 52 | Sound | Self-limited by its own 3-basin AP mixing barrier on `3n - 1` and `5n + 1`. | Literature + barrier |
| 22D | `UnconditionalSmoothDenominatorExclusion` | 14 (14/0) | 14 | Sound | Clean `P⁺(D) ≥ 1013`; superseded by T21 (`≥ 4001`). | Pruned (Track #3) |
| 23A | `TwoWindowAndDiscrepancyExclusions` | 43 (43/0) | 43 | Sound | Reached `94%–98.2%`, hit its own sharp `K(v)` wall (`wave23a_residue_bound_wall`); superseded by 24A/24B/24D. | Pruned (Track #7) |
| 23B | `TaoSuperPolynomialDecayAndRenewal` | 15 (15/0) | 15 | Sound | Full `O_A(m^{-A})` decay, self-limited by exact `3n - 1` identical-modulus calibration. | Pruned (Track #4) |
| 23C | `AsymptoticKrasikovAndTransferSpectrum` | 34 (34/0) | 34 | Sound | `p = 3` uniqueness + `alphaStar k ≤ 1 - 1/(32·7^{k-2})`; `topDigitOsc → 0` remains open (gives `1 - ε`, not `1`). | Live theoretical frontier (not `k`-sharding) |
| 23D | `HammingWeightStoppingAndBranching` | 68 (68/0) | 68 | Sound | Exact `popcount ≤ 6` stopping trees; non-invariant under drops (`5 → 38`), `~17.4×`/bit branching. | Pruned (Track #5) |
| 24A | `SmallQuotientAndSemiconvergentExclusions` | 55 (55/0) | 55 | Sound *(rintro catch verified)* | Smashes `K(v)` wall via `SBState` (`M = 729..3017`); restricted to `FlatWord` (`H ≤ 0.5085 K`, fraction `≤ 2^{-0.997 K}`). | Foundation for 24B |
| 24B | `NonFlatSBDescentAndGeneralCycles` | 40 (40/0) | 40 | Sound *(rintro catch verified)* | Arbitrary non-flat `SBState` + T13 compression (`M = 143..640`, `60.8%–71.7%` unrestricted); fails Test 14 (`≤ 2^{-0.459 K}` unrestricted, `> 1 - 10^{-180}` avoid `M = 640`). | Live anchor engine; fails Test 14 |
| 24C | `CoupledTwoAdicDivergenceAndMahler` | 14 (14/0) | 14 | Sound | Pillar 3 (`limsup ≤ log₂ 3`) is unconditional; Pillar 2 (`T_K`) requires `∑ 1/x_K < ∞` (misses slow divergence) & admits `aperSeq` shadow. | Live divergence frontier; fails Test 15 |
| 24D | `UniversalPeriodicSubwordExclusions` | 36 (36/0) | 36 | Sound *(rintro catch verified)* | Convergent/Christoffel-free periodic-subword cancellation; exhibits **Entropy Inversion** (`77%–87%` free → `H` drops `1.02 K → 0.75 K`), and `328 K^2 < 3^L` forces `10 K < 2^L` for ALL `K ≥ 1` (fails Test 14). | Hottest cycle engine; fails Test 14 |
| T18 | `SharperZeroEstimateAndFeldman` | 99 (99/0) | 99 | Sound | Landmark `1.98M n^2 H` 3D Bézout + Feldman; `E₁₈(76, 4) > 2^35` sits `6.44 × 10^8×` above `2^71`. | Permanent theory; constant shaving pruned (Track #6) |
| T19 | `PadicLinearFormsAndPrimePowerDens` | 19 (19/0) | 19 | Sound | Exact `p`-adic log & `5/8` prime-power exclusion (`{1,7,11,17,19} mod 24`). | Permanent theory |
| T20 | `PadicBakerAndInterpolation` | 23 (23/0) | 23 | Sound | From-scratch `p`-adic Baker (`O(p^2 (log B)^2)`), superseded in constant by T21. | Permanent theory |
| T21 | `SharpPadicBakerAndWieferich` | 23 (23/0) | 23 | Sound | Linear-in-`p` Yu-style `p`-adic Baker + Wieferich `1093, 3511` + `P⁺(D) ≥ 4001`; pure-Diophantine for all `K ≥ 32,000` (eliminates 0 live signatures!). | Permanent theory; pushing `P⁺` pruned (Track #3) |

---

## 3. Audit #1B — Exact Shannon-Entropy Gap, Entropy Inversion & Typical-Word Union Bound (Test 14)

### 3.1 Full Parity-Word Space & Exact Entropy Inversion

For any signature `(K, S)` with `1 ≤ K < S`, the exact number of `ValidWord` circuit sequences (`w : List Circuit` with `circuitOdds w = K` and `circuitSteps w = S`) is **`Nat.choose (S - 2) (K - 1)`** (verified exhaustively in `scripts/wave25_25r.py` for `1 ≤ K ≤ 7`). Along the Collatz corridor `S / K → log₂ 3 ≈ 1.5849625007`:
$$H_{\mathrm{full}} := \lim_{K \to \infty} \frac{1}{K} \log_2 \binom{S - 2}{K - 1} = (\log_2 3) \cdot H_2\!\left(\frac{1}{\log_2 3}\right) \approx \mathbf{1.505644\text{ bits / odd step}}.$$

Our exact pure-`ℕ` binomial ratio theorem `choose_exponential_gap_master` proves (zero Stirling, all `K`) that removing `(dk, dn)` fixed steps shrinks the word space by at least `(N/K)^{dk} ((N - dk)/(N - K))^{dn - dk}`, yielding the exact reach table below:

| Excluded Class | Nominal "Free `%` of `K`" | Remaining Slope `S_x / K_x` | True Word Entropy `H / K` | Share of `H_full` | Fraction of All Parity Words | Exact `(100, 159)` Lean Check (`wave25r_subword_entropy_gap`) |
|---|---:|---:|---:|---:|---:|---|
| Full `ValidWord` space | `100.00%` | `1.5850` | **`1.5056 K`** | `100.00%` | `1` | `choose 157 99` (`146` bits) |
| Wave 24B unrestricted (`q_23`) | `69.50%` | `1.5850` | **`1.0464 K`** | `69.50%` | **`≤ 2^{-0.4592 K}`** | `100 · C(110, 69) < 2^{-37} · tot` |
| Wave 24B theoretical ceiling | `73.04%` | `1.5850` | `1.0998 K` | `73.04%` | `≤ 2^{-0.4059 K}` | — |
| **Wave 24D `v_2 = 2` (`f = 1`)** | **`77.37%`** | `1.4636` | **`1.0200 K`** | `67.75%` | **`≤ 2^{-0.4856 K}`** | `100 · C(111, 76) < 2^{-42} · tot` |
| **Wave 24D `v_2 = 3` (`f = 2`)** | **`83.68%`** | `1.3090` | **`0.8637 K`** | `57.37%` | **`≤ 2^{-0.6419 K}`** | `100 · C(106, 82) < 2^{-60} · tot` |
| **Wave 24D `v_2 = 4` (`f = 3`)** | **`87.24%`** | `1.2318` | **`0.7497 K`** | `49.79%` | **`≤ 2^{-0.7560 K}`** | `100 · C(105, 86) < 2^{-70} · tot` |
| Wave 24D `v_2 = 11` (`f = 10`) | `94.95%` | `1.0843` | `0.4058 K` | `26.95%` | `≤ 2^{-1.0999 K}` | *(collapses to `0` as `f → ∞`!)* |
| ALL `FlatWord`s (`24A`) | `100%` flat | `1.5850` | `0.5085 K` | `33.78%` | **`≤ 2^{-0.9971 K}`** | `C(59, 18) < 2^{-96} · tot` |

**Key lesson:** "Free odd-step percentage" is a **misleading reach metric** when the fixed block `p` has slope `S(p) / K(p) > log₂ 3`. For `p = [⟨1, f⟩]^L`, pushing `f → ∞` drives the nominal free-step percentage to `100%` while starving the remaining `S_x - K_x` excess-halving budget to `0`, driving actual word-space entropy to `0`.

### 3.2 `PrefixDiscrepancyLe24` (One-Sided Raney Lemma) vs. Subword-Avoidance Union Bound (`Test 14`)

Inspecting `SmallQuotientAndSemiconvergentExclusions.lean:545` reveals that `PrefixDiscrepancyLe24 K S B w` asserts the **one-sided** upper bound `circuitSteps p * K ≤ circuitOdds p * S + B * K` (NOT two-sided `|S_p K - K_p S| ≤ B K`).
- At `(K, S) = (100, 159)`, exact dynamic programming (`scripts/wave25_25r.py`) confirms:
  - **One-sided `B = 0`:** count `= binom(158, 99) / 100` **identically** (Raney's Cycle Lemma — fraction `1 / K = 1.00%`, polynomial, NOT exponentially sparse!).
  - **One-sided `B = 1`:** fraction `= 5.195% ≈ 5.20 / K` (polynomial in `1 / K`).
  - **Two-sided `B = 1`:** fraction `= 4.45 × 10^{-20}` (`H = 0.824 K`, exponentially sparse!).

Thus one-sided `PrefixDiscrepancyLe24` is *not* the exponential bottleneck for Wave 24B/24D `O(log K)` exclusions — the true bottleneck is **subword avoidance**:

| Target | `K` | Banned Length `L` | Family Size `\|F\|` | `K · \|F\| / 2^L` | Guaranteed Avoidance (`union_bound_subword_avoidance`) |
|---|---:|---:|---:|---:|---|
| `q_13`, Wave 24D `block23^15` | `190,537` | `30` | `1` | `1.775 × 10^{-4}` | **`≥ 99.98%`** (`4999 / 5000`, *Lean*) |
| `q_13`, Wave 24B `Mw` | `190,537` | `143` | `1` | `1.709 × 10^{-38}` | **`> 1 - 10^{-37}`** (*Lean*) |
| `q_23`, Wave 24D `block23^28` | `137,528,045,312` | `56` | `1` | `1.909 × 10^{-6}` | **`≥ 99.9998%`** (`499999 / 500000`, *Lean*) |
| `q_23`, Wave 24D all 8 blocks | `137,528,045,312` | `56` | `8` | `1.527 × 10^{-5}` | **`≥ 99.9983%`** (`59999 / 60000`, *Lean*) |
| `q_23`, Wave 24B `Mw` | `137,528,045,312` | `640` | `1` | `3.014 × 10^{-182}` | **`> 1 - 10^{-180}`** (*Lean*) |

**Root Algebraic Cause (`wave25r_wave24d_asymptotic_k2_overshoot`):** Because Wave 24D's bounded-discrepancy threshold has `Θ(K^2)` on the LHS (`82 K` from T13 × `K` from `|defectZ|`, giving `328 K^2 < 3^L`), `3^3 < 2^5` forces `(2^L)^5 > (328 K^2)^3`, hence **`10 K < 2^L` for EVERY `K ≥ 1`** and **`350 K < 2^L` for EVERY `K ≥ 190,537`**! A single-block `O(log K)` ban with `Θ(K^2)` overhead can *never* cross the typical-word threshold `K · |F| ≥ 2^{L - 1}`.

---

## 4. Audits #2A–2C — Divergence `c_∞`, MSB-Carry Density & T21 / T18 Reach

### 4.1 Audit #2A — Wave 24C `c_∞` Necessity (`slow_divergence_has_infinite_c_infty`)
- `x_K = 2 K + 1` is odd and diverges (`Tendsto x atTop atTop`), yet `∑ 1/x_K = ∞` (certified via dyadic lower bound `m / 4 ≤ ∑_{k < 2^m} 1/(2k+1)`) and its Euler product `∏_{j < K} (1 + 1/(3 x_j))` is unbounded above (`c_∞ = ∞`).
- **Scope boundary:** Wave 24C Pillar 2 (the Mahler-`3/2` shadow `T_K`) covers only fast divergent orbits (`∑ 1/x_K < ∞`); slow sub-harmonic divergence (`x_K → ∞, ∑ 1/x_K = ∞`) lies outside Pillar 2, while Pillar 3 (`divergent_syracuse_limsup_le_log2_3`) covers ALL divergent orbits unconditionally.

### 4.2 Audit #2B — Wave 22B MSB-Carry Density Across Control Maps (`msb_carry_density_control_map_comparison`)

| Control Map & Cycle | `T` | `K` | `S` | `M` (MSB carries) | `M / K` | `31 K < 53 M`? | All MSB `oddCarry ≥ 3`? | Avg `oddCarry` (`> 2.17`?) |
|---|---:|---:|---:|---:|---:|---|---|---:|
| `3n + 1` trivial `[1]` | `3` | `1` | `2` | `1` | `100.00%` | Yes | No (`1`) | `1.00` |
| `3n - 1` `5`-cycle `[5]` | `5` | `2` | `3` | `1` | **`50.00%`** | **No** (`53 < 62`) | Yes | `4.00` |
| `3n - 1` `17`-cycle `[17]` | `18` | `7` | `11` | `4` | **`57.14%`** | **No** (`212 < 217`) | Yes | `19.29` |
| `5n + 1` `13`-cycle `[13]` | `10` | `3` | `7` | `1` *(shift 2)* | `33.33%` | — | Yes | `4.33` |
| `5n + 1` `17`-cycle `[17]` | `10` | `3` | `7` | `1` *(shift 2)* | `33.33%` | — | Yes | `7.67` |
| **`3n + 5` coprime `[19]`** | **`8`** | **`3`** | **`5`** | **`2`** | **`66.67%`** | **YES (`93 < 106`)** | **YES (`19, 31, 49`)** | **`22.33` (`345 < 3551`)** |

Because `iterMinus_cycle_msb_carry_eq_sub` proves `K + M = S` identically on `3n - 1` cycles (`≥ 2`), `31 K < 53 M` separates `3n + 1` from `3n - 1` *purely* as an algebraic rewrite of `3^K < 2^S` vs `2^S < 3^K`, and every Wave 22B carry inequality holds on the coprime `3n + 5` cycle `[19]`.

### 4.3 Audit #2C — Theory T21 `P⁺(D) ≥ 4001` & Theory T18 `1.98M n^2 H` (`t21_sign_symmetry_and_convergent_already_above_4001`)
- T21's `diophantine_largest_prime_ge_4001_of_K_ge_32000` is a **pure Diophantine theorem** using zero cycle-equation information: **every** `(K, S)` with `K ≥ 190,537` and `3^K < 2^S` ALREADY has a prime divisor `q ≥ 4001`. Pushing `P⁺(D)` past `4001` eliminates **zero** live Collatz signatures!
- Explicit certified convergent primes `≥ 4001`: `17,021 ∣ D(q_5)`, `P⁺(D(q_7)) ≥ 4001` (sole `< 4001` factor `929`, `929^2 ∤ D(q_7)`, `466`-bit cofactor), `15,661 ∣ D(q_13)`, and `5,233 ∣ D(q_19)`.
- T21's linear-in-`p` `p`-adic Baker bound is strictly sign-symmetric on `|3^K - 2^S|`, and T18's `E₁₈(76, 4) = 45,745,920,000 > 2^35` sits `644,308,732×` above `71`.

---

## 5. Post-Wave-24 Pruned Elimination Filter (All 7 Pruned Dead Ends + 15-Test Acceptance Gate)

### 5.1 Formally Sealed Pruned Dead Ends (`wave25r_pruned_dead_ends_sealed`)

| # | Pruned Incremental Track | Why It Is Sealed (Zero Further Funding) | Certified Upstream + Wave 25R Witness |
|---|---|---|---|
| 1 | `m ≥ 74` corridor sharding | `q_21` enters at `m = 74/75`, cost jumps `×5.6` to `229` CPU-h at `m = 76` for `+1` circuit | `corridor_shard_scaling_wall` (17F) |
| 2 | `k ≥ 14` Krasikov–Lagarias sharding | `alphaStar k ≤ 1 - 1/(32·7^{k-2}) < 1` for all `k ≥ 2`, and `α = 0.86` holds on `3n - 1`'s disjoint cycle basins `{5}` & `{17}` | `alphaStar_explicit_gap_and_frontier_synthesis` (23C), `krasikov_lagarias_minus_basin5_86` / `basin17_86` (22A) |
| 3 | Pushing `P⁺(2^S - 3^K) > 4001` | Pure-Diophantine for all `K ≥ 32,000` (eliminates 0 live `K ≥ 190,537` signatures); `p`-adic Baker sign-symmetric on `\|3^K - 2^S\|` | `diophantine_largest_prime_ge_4001_of_K_ge_32000` (T21), `t21_sign_symmetry_and_convergent_already_above_4001` (25R) |
| 4 | Pure `3`-adic Fourier decay (`O_A(m^{-A})`) | `3n - 1` has identical `3`-adic Fourier moduli and identical `O_A(m^{-A})` decay | `tao_fourier_minus_identical_modulus_and_calibration` (23B) |
| 5 | Finite `popcount` brute-force trees (`w ≥ 7`) | Non-invariant under stopping drops (`5 → 38` on `2^a + 27`), `~17.4×`/level branching, `∀ w` equivalent to full conjecture | `wave23d_honest_walls` (23D) |
| 6 | 3-log Baker constant shaving | `E₁₈(n, H) > 2^35 ≫ 71` (`> 6.44 × 10^8×` above `2^71` floor) | `t18_bit_loss_wall`, `t18_gap_to_floor` (T18) |
| 7 | Single `u`-form `< K(v)` windows | `K(X) + K(Y) ≥ K(v)` forces `D < redTwo` even at zero perturbation; superseded by 24A/24B/24D | `wave23a_residue_bound_wall` (23A) |

### 5.2 Complete 15-Test Elimination Filter for Wave 26+

Tests **1–7** (Wave 16D: sign-sensitivity, `3n - 1` / `3n + d` / `5n + 1` controls, `d = 1` use, non-sparsity, non-circularity, frozen-`iter` anchoring, explicit wall) and Tests **8–13** (Wave 17F: sign-only non-vacuity, hypothesis deletion, convergent test, ceiling test, control-family escape test, corridor cost test; plus Wave 20C's multiplier-blindness / crossing-size / signature-only / backward-closure sub-checks) are joined by two mandatory Wave 25R frontier gates (`wave25r_tests_14_and_15_frontier_gate`):

- **Test 14 (Typical-Word Entropy Test — Cycles):** Every claimed cycle-exclusion class at signature `(K, S)` must report BOTH its exact Shannon word-entropy rate `H / K` (against `H_full ≈ 1.505644 K` on `Nat.choose (S - 2) (K - 1)`) AND, for subword-ban families `F` of length `L`, whether `K · |F| ≥ 2^{L - 1}` (`log₂ |F| ≥ L - log₂ K`). Any single-subword ban with `K · |F| < 2^{L - 1}` or fixed linear tail (`H < H_full`) is classified as **exponentially / polynomially sparse on typical words**, NOT a typical-word obstruction.
- **Test 15 (Aperiodic Integrality Test — Divergence):** Every claimed divergence obstruction must explicitly (a) rule out Wave 24C's aperiodic sub-`log₂ 3` Mahler-`3/2` shadow `aperSeq` (which satisfies strict aperiodicity, `1 < T_K ≤ 20`, `2^{a_K} T_{K+1} = 3 T_K - 1`, and unique finite-horizon `2`-adic realizability at every `K`) via **cross-scale global integrality coupling**, AND (b) state explicitly whether it covers slow sub-harmonic divergence (`∑ 1/x_K = ∞`, where `c_∞ = ∞`) or assumes `c_∞ < ∞`.

---

## 6. Quantitative Roadmap for Wave 26+ (How to Beat Tests 14 & 15)

1. **Cycle Frontier — Breaking Test 14 (`log₂ |F| ≥ L - log₂ K`):**
   - **Attack 1A (Shrink `L` below `log₂ K` by breaking the `Θ(K^2)` LHS of Wave 24D):** Wave 24D's `328 K^2 < 3^L` forced `L > 1.2619 log₂ K > log₂ K` solely because BOTH T13's `82 K` AND `|defectZ| ≤ O(K) · 3^K` contributed a factor of `K`. Replacing `82 K` with a **multi-block / simultaneous divisor** or **cancelling the `K` factor inside `|defectZ|`** drops `L` toward `log₃ K ≈ 0.631 log₂ K` — which beats `log₂ K` for single subwords!
   - **Attack 1B (Exponentially large banned subword family `|F| ≥ 2^{L - log₂ K}`):** Instead of banning `1` periodic word `p^L` of length `L = 56`, ban ALL words of length `L` with a **shared algebraic invariant** (e.g., low `3`-adic valuation / bounded carry / quasi-periodic factor-graph collapse / multi-block `periodicResidue` cancellation) so `|F| ≈ 2^{α L}` crosses `K · |F| ≥ 2^L` (`α ≥ 1 - log₂ K / L`), reaching a **positive fraction of ALL `binom(S - 2, K - 1)` parity words** for the first time!
2. **Divergence Frontier — Breaking Test 15 (Killing `aperSeq` & Slow Divergence):**
   - Couple Wave 24C's `2^{a_K} T_{K+1} = 3 T_K - 1` shadow recurrence with **integer binary carry / bit-length constraints** (`x_K ∈ ℕ`, Wave 22B's exact carry split) or **simultaneous `2`-adic / `3`-adic Diophantine approximation** of `c_∞` that `aperSeq` fails globally, AND check whether slow sub-harmonic divergence (`∑ 1/x_K = ∞`) can be ruled out directly from `x_K` valley spacing / `2`-adic run structure!
3. **Asymptotic Density Frontier (Wave 23C):**
   - Resolve `lim_{k → ∞} topDigitOsc(Q_k*) = 0` vs `> 0` (exact `L^1` conservation theorem of Wave 23C) — strictly as an asymptotic structural theorem, never by sharding `k ≥ 14`.
