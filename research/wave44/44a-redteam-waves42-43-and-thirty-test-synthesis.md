# Wave 44A: Independent Red-Team Audit (Waves 42A–43B), Master 30-Test & Rosetta Stone Capstone, Real-Collatz vs. Test 28 Structural Separation, & Unconditional Coprime Cyclotomic / Binomial-GCD Reductions

- **Lean module:** `Collatz/Wave44/Wave44RedTeamThirtyTestSynthesisAndSeparation.lean` (`1,646` lines, `15` public theorems, `16` private helper lemmas, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, targeted imports only, all `15/15` EOF `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`, build time `0:11.58`, peak RSS `7,270,604 KiB` (`6.93 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Verification & audit script:** `scripts/wave44_44a.py` (automated audit of Waves 42A–43B + Wave 44A, exact `ZMod (3^n)` real-Collatz density tables & preimage towers, Test 28 ray/preimage/non-periodicity checks, and exact verification of `2,194` `(0 < v < K, u ≤ S)` halving cases, `3,371` unrestricted halving cases, `3,371` Bézout collapses, and `K = 514, S = 815` sparse-lag checks; exit code `0`)
- **Frozen Statement Anchor:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

`Collatz.Conjecture` remains **OPEN** — neither proved nor disproved.

---

## 1. Pillar 1 — Complete Independent Red-Team Audit of Waves 42A–43B (`4` Modules, `74` Public Theorems/Lemmas, `22,319` Lines)

### 1.1 Automated Structural, Axiom, Anchoring & Hygiene Audit

| Wave | Module | Lines | Public Thms/Lemmas | Private Helpers | EOF `#print axioms` | Bad Tokens / `import Mathlib` | Direct `Statement` / `iter` / `Conjecture` | Hygiene |
|---|---|---:|---:|---:|---:|---|---|---|
| **42A** | `Collatz/Wave42/ResonantShellAnalysisAndUnboundedRunNineEighths.lean` | `2,453` | `11` | `32` | `11 / 11` (100%) | `0` / `0` | `False` / `True` / `False` | PASS |
| **42B** | `Collatz/Wave42/RotationInvariantsGrowingBlockAndRedTeam.lean` | `1,820` | `21` | `9` | `21 / 21` (100%) | `0` / `0` | `True` / `True` / `False` | PASS |
| **43A** | `Collatz/Wave43/FejerAutocorrelationAndPerturbedTransferBarrier.lean` | `12,882` | `13` | `167` | `13 / 13` (100%) | `0` / `0` | `False` / `False` / `False` | PASS |
| **43B** | `Collatz/Wave43/AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean` | `5,164` | `29` | `50` | `29 / 29` (100%) | `0` / `0` | `True` / `False` / `False` | PASS |
| **Total (42A–43B)** | **4 Audited Modules** | **`22,319`** | **`74`** | **`258`** | **`74 / 74` (100%)** | **`0` / `0`** | — | **PASS** |
| **44A** | `Collatz/Wave44/Wave44RedTeamThirtyTestSynthesisAndSeparation.lean` | `1,646` | `15` | `16` | `15 / 15` (100%) | `0` / `0` | `True` / `True` / `True` | PASS |

All four Wave 42–43 companion Python scripts (`scripts/wave42_42a.py`, `scripts/wave42_42b.py`, `scripts/wave43_43a.py`, `scripts/wave43_43b.py`), all four companion research notes (`research/wave42/*.md`, `research/wave43/*.md`), and all three Wave 44A deliverables pass zero-leak hygiene checks (zero emails, zero absolute home/user paths, zero private identifiers). Frozen `Collatz/Statement.lean` matches its canonical SHA-256 identically.

### 1.2 Honest Vacuity, Scope, and Prose-vs-Lean Findings

1. **Wave 42A (`ResonantShellAnalysisAndUnboundedRunNineEighths.lean`, `11` public):**
   - **Anchoring:** References frozen `Collatz.iter` directly in `collatz_no_divergence_fourteen_way_rosetta_stone` (via transitive import of Waves 40–41), without a direct `import Collatz.Statement` line.
   - **Vacuity/Scope:** `divergent_ray_telescoping_and_shell_localization` is universally quantified over `B : DivComp`; since `DivComp` is nonempty if and only if a divergent Collatz orbit exists, that theorem is an unconditional structural implication about any hypothetical divergent component. All remaining Pillar 2–3 results—`twistedLoss_re_eq_and_pos`, `one_add_twistedTrace_of_dvd_three`, `twistedDefect_shell_tail_bound`, `realizesPairedCollatz_iff_realizesNineEighths`, `unbounded_run_nine_eighths_full_entropy_exclusion`, and `closed_shift_invariant_bounded_run_entropy_one_limit`—are unconditionally non-vacuous and inhabited.
   - **Honest distinction confirmed:** The uniform-in-`ℓ` `O(1/A)` ray-tail bound holds unconditionally at the polynomial threshold `r_t ≥ 2^{23k} ≍ (A(1 + |τ_ℓ|))^{23}`, not yet at the linear threshold `r_t > A(1 + |τ_ℓ|)` without an extra `∑_{r_t > Y} 1/r_t = O(1/Y)` hypothesis.

2. **Wave 42B (`RotationInvariantsGrowingBlockAndRedTeam.lean`, `21` public):**
   - **Anchoring:** Directly imports `Collatz.Statement` and anchors the 15-way No-Divergence `List.TFAE` directly to frozen `Collatz.iter`.
   - **Vacuity/Scope:** All multi-rotation recovery theorems (`rotProj_prime_word_recovery`, `rotProj_reflection_persistence_law`, `test27_order_two_mod_71_and_recovery_mechanism`) and exponential-height `M · r ≤ V_q^{1 - δ}` odd-`q` resultant / ordered-difference theorems are unconditionally non-vacuous.
   - **Structural limitation:** Every equal-signature `r`-block resultant theorem (`r ≥ 2`, `(B i).length = ℓ`, `(B i).sum = s`) requires `r ∣ gcd(K, S)`, and therefore applies ONLY when `gcd(K, S) > 1`—a structural boundary made formally explicit by Wave 44A's `no_equal_signature_block_decomposition_of_coprime`!

3. **Wave 43A (`FejerAutocorrelationAndPerturbedTransferBarrier.lean`, `13` public, `12,882` lines):**
   - **Anchoring:** Does not directly import `Collatz.Statement` or state a `Collatz.iter`/`Collatz.Conjecture` equivalence; its Pillar 1–2 objects (`fejerEnergy`, `rawDiagonal`, `twistedTotalDefectLim`) connect to frozen `Collatz.iter` through Waves 41A/42B (united in Wave 44A's `wave42_43_audited_global_summary` and `collatz_thirty_test_and_rosetta_capstone`).
   - **Minor prose-vs-Lean discrepancy identified:** `research/wave43/43a-fejer-autocorrelation-and-perturbed-transfer-barrier.md` (line 44) summarized the ray-height upper bound as `$H < Q^* < H + 128$`, whereas the kernel-proved theorem `test28_ray_properties_and_non_repetition` (line 6130) proves `test28H < test28RayQ ∧ test28RayQ ≤ test28H + 4100`. Both inequalities are numerically true (`Q^* - H ≈ 14.16`), but the formal Lean guarantee is `≤ H + 4100`.
   - **Scope caveats on Test 28 (`test28Map`):**
     1. The additive defect satisfies `1 ≤ d_*(x) ≤ 47` on the ray and whenever `3x ≥ 4H`, while on the initial finite segment `3x < 4H` (`test28OffMap x = H`) the bound is `d_*(x) = 4H - 3x ≤ 4H ≈ 5.80 × 10^{25}` (still a finite global constant independent of `x`, and `d_*(x) ≡ 1 (mod 6)` everywhere).
     2. **Crucial structural separation (proved formally in Pillar 3A below):** Although `test28Map` reproduces multiple-of-`3` pinning, positive real attenuation, zero-frequency conservation `S_0^* + h^*/Q^* = (1/2) log(4/3)`, and exponential transfer convergence, it **completely breaks** real Collatz's exact `3^n`-periodicity of transfer densities AND its infinite `1`-step preimage tower. Thus any Collatz proof using exact `3^n`-periodicity of `syrDensity n` or infinite geometric preimage towers is **not** blocked by Test 28.

4. **Wave 43B (`AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean`, `29` public, `5,164` lines):**
   - **Anchoring:** Directly imports `Collatz.Statement`; cycle-projection and symbolic-survivor theorems connect to frozen `Collatz.iter` via Waves 36–42 (united in Wave 44A).
   - **Vacuity/Scope:** Every headline theorem—Test 29 (`K = 68` seed, infinite coprime ceiling lift at `M = 71 · 14303`, unbounded binary `{1, 2}` semiprimes `M = 5q`), positive `high_order_joint_rotation_rigidity`, Test 30 (`K = 514, S = 815, M = 7 · 17 · 41 = 4879` joint-vector counterexample), sparse-lag nonvanishing, unequal-power internal-boundary nonvanishing, `9/8` innovation `v_2 = 3T`, and `survWord`—is completely non-vacuous and inhabited.
   - **Lean-stronger-than-prose note:** In `research/wave43/43b-all-rotation-ambiguity-joint-rigidity-and-coprime-algebra.md` (line 112), the prose sketch of `unequal_power_internal_boundary_nonzero` listed `∀ j < J, D(B_j) ≠ 0` among the hypotheses, whereas the actual Lean theorem (line 3973) does not need that hypothesis because `B_k ≠ []` and positivity automatically enforce `2^{S_k} ≠ 3^{K_k}`.
   - **Scope caveats on Tests 29–30:** Both counterexamples operate modulo a **proper composite divisor** `M ∣ D = 2^S - 3^K` rather than `M = D`. In Test 30 (`K = 514`), `max letter = 84` exceeds `ord_7(2) = 3`, `ord_{17}(2) = 8`, and `ord_{41}(2) = 20`—which is precisely what certifies sharpness of the `∀ v ∈ w, v < orderOf (2 : ZMod p)` hypothesis in `high_order_joint_rotation_rigidity`.

---

## 2. Pillar 2 — Unified Rosetta Stone & Complete 30-Test Elimination Filter (`collatz_thirty_test_and_rosetta_capstone`)

`collatz_thirty_test_and_rosetta_capstone` directly anchors all three global Rosetta Stones and the entire audited Tests 18–30 Elimination Filter to frozen `Collatz.Conjecture` and `Collatz.iter`:

- **11-Way Full-Conjecture Rosetta Stone** (Wave 38A): `Collatz.Conjecture` `↔` mod-`9` test inequality `↔` `(escapeEnergy → 0 ∧ cycleEnergy → 0)` `↔` `rootArrival → (1/2) log(4/3)` `↔` `pairCollision n / n → 0` `↔` `pairCollision (n+1) - pairCollision n → 0` `↔` `(ker B_arith = {0} ∧ ker J_cycle = {0})` `↔` Dirichlet-energy Poincaré inequality `↔` De Mol tag-system halting `↔` Hankel determinant ratio `→ 0` `↔` dual-iterate average `→ 0`.
- **15-Way No-Divergence Rosetta Stone** (Wave 42B): `∀ n > 0, BddAbove (range (Collatz.iter · n))` `↔` `escapeEnergy → 0` `↔` `gammaDefect → 0` `↔` `movingSpike → 0` `↔` `ker B_arith = {0}` `↔` aperiodic sublinear `liminf` `↔` `escapeDefectFrac = 0` `↔` negative rational periodic approximant escape `↔` `signedWindowMax → 0` `↔` `liminf sup_{√k-window} signedWindowMax = 0` `↔` `∀ ℓ, atomicFourierCoeff ℓ = 0` `↔` `atomicFourierCoeff 0 = 0` `↔` `‖atomicFourierCoeff ℓ‖ → 0` `↔` `0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ)` `↔` `fejerEnergy → 0`.
- **4-Way No-Nontrivial-Cycles Rosetta Stone** (Wave 37B): `∀ x > 0, (∃ k > 0, Collatz.iter k x = x) → x ∈ {1, 2, 4}` `↔` `cycleEnergy → 0` `↔` `lateLoss → 0` `↔` `ker J_cycle = {0}`.

| Test | Wave | Formal Barrier / Dichotomy Anchored in `collatz_thirty_test_and_rosetta_capstone` |
|---|---|---|
| **Test 18** | 37B / 38B | Martingale defect conservation barrier (`< 0` limit) + exponential `c k 2^{k/3}` first-period excess blowup |
| **Test 19** | 37B | Unconditional `5x + 1` Syracuse fine-scale TV entropy floor `≥ 8 log(5/4) / (5 log 5) > 0` |
| **Test 20** | 37B | Decoupled coalescing phase-flow countermodel obeying all local slice laws with `F > 0` |
| **Test 21** | 38B | Bernstein–Ridout 6-form `(∞, 2, 3)` product lower-bound barrier (`≥ c > 0`) on any divergent orbit |
| **Test 22** | 39B | Signed-block averaging exponential `‖G‖₁ ≥ 2^{S/50} |U|^{-3/2}` barrier |
| **Test 23** | 39B | BGK trivial-mode invariance `∑_{t ≠ 0} G_U(t) = p Z_p - |A|` |
| **Test 24** | 39B | All-proper-conductors + all-Fourier-magnitudes reflection barrier modulo every `D > 1` coprime to `6` |
| **Test 25** | 39B / 40B | Infinite strict Raney `D^{1 - o(1)}` cancellation refuting `log b ≥ c K` on `3x + 1`, `5x + 1`, `3x - 1` while `b(a) → ∞` |
| **Test 26** | 41B | Infinite primitive-only primorial `D^{1 - o(1)}` family defeating all proper-period decompositions |
| **Test 27** | 41B / 42B | Genuine ordered strict Raney 187-cycle reflection (`rot 0, 1` match; `rot 2 mod 71` separates; `ord_{71}(2) = 35`) |
| **Test 28** | 43A | Bounded positive-integer perturbed transfer countermodel `test28Map`: exact `S_0^* + h^*/Q^* = (1/2) log(4/3)` yet `liminf Re(S_ℓ^*) = -h^*/Q^* < 0`, `E_L^* → (h^*/Q^*)^2 > 0`, and vanishing `[aL, bL]` band projection |
| **Test 29** | 43B | All-rotation proper-conductor marginal ambiguity (`K = 68` seed, infinite coprime ceiling lift at `M = 71 · 14303`, and unbounded binary `{1, 2}` semiprimes `M = 5q`) |
| **Test 30 + Rigidity** | 43B | **Positive dichotomy:** `high_order_joint_rotation_rigidity` (`∀ v ∈ w, v < ord_p(2)` forces exact `0 mod M` count rigidity) **vs.** sharp coprime `K = 514, S = 815, M = 7 · 17 · 41 = 4879` joint-vector counterexample when `max v ≥ ord_p(2)` |

---

## 3. Pillar 3A — Formal Structural Separation of Real Collatz from Test 28

Inside Lean 4 (`real_collatz_syrDensity_periodic_and_infinite_preimage`, `test28_preimg_classification_and_bounded_intervals`, `test28_density_zero_below_H_and_pos_on_H_and_ray`, `test28_density_not_eventually_periodic_any_depth`, and `real_collatz_vs_test28_formal_separation`), we prove a complete structural separation between real Collatz and Test 28:

| Structural Property | Real Collatz (`syrDensity`, `syrOdd`, `Collatz.iter`) | Test 28 (`test28Density`, `test28Map`) |
|---|---|---|
| **Depth-`n` transfer periodicity** | Exact-periodic modulo **`3^n` and `2 · 3^n`** for EVERY `n : ℕ` (`∀ n y, syrDensity n (y + 2 * 3^n) = syrDensity n y`) | **NEITHER periodic NOR eventually periodic** of ANY period `P ≥ 1` at ANY depth `n ≥ 1`, even restricted to odd integers (`∀ n ≥ 1, ∀ P ≥ 1, ∀ Y₀, ∃ y ≥ Y₀, y odd, test28Density n (y + 2P) ≠ test28Density n y`) |
| **Depth-`1` support** | `3/4 ≤ syrDensity 1 y` (exact values `1` on `1 mod 3`, `2` on `2 mod 3`) for EVERY odd `y` with `3 ∤ y` | `test28Density n y = 0` for EVERY `n ≥ 1` and EVERY `y < test28H` (and every `y ∉ Y ∪ range test28Ray`), while `3/4 ≤ test28Density 1 test28H` and `0 < test28Density n (test28Ray (j + n))` |
| **`1`-step odd preimages** | **Infinite geometric tower** `x_k = (2^{a_0 + 2k} y - 1)/3` (`k : ℕ`) for EVERY odd `y` with `3 ∤ y`, anchored directly to `syrOdd x 1 = y` and `Collatz.iter (a + 1) x = y` | **Finite bounded intervals** for EVERY `y : ℕ`: `card = 0` below `H` and off `Y ∪ range test28Ray`; `card = 1` (`{test28Ray j}`) on ray successors `test28Ray (j + 1)`; **`card ≤ 8`** (inside `4(y - 12) ≤ 3x < 4y`, width `≤ 16`) on `Y \ {H}` |

**Proof mechanism for non-eventual-periodicity at arbitrary depth `n ≥ 1`:** If `test28Density n` were eventually `2P`-periodic on odd integers above `Y₀`, then shifting by `Q := 12 P` from a ray successor `y₀ = test28Ray (j₀ + n) ≥ Y₀` (`y₀ % 12 ∈ {5, 7}`, `test28Density n y₀ > 0`) would force every point `y₀ + k Q` (`k : ℕ`) to retain `(y₀ + k Q) % 12 ∈ {5, 7}` and positive density, hence to lie in `range test28Ray`. By pigeonhole on `M = 128(y₀ + Q + 2) + 1` distinct ray indices, some `k < M` must have index `t ≥ M - 1 = 128(y₀ + Q + 2)`, forcing `y₀ + M Q ≥ test28Ray t ≥ H · (1 + t / 128)^{32} ≥ 256 (y₀ + Q + 2)^2 > y₀ + M Q`, a contradiction.

---

## 4. Pillar 3B — Unconditional No Algebraic Cyclotomic Factor & Coprime Binomial-GCD Reductions

1. **No Algebraic Cyclotomic Power Factorization (`no_cyclotomic_power_factor_of_coprime`):** For ANY `K, S, r, U, V : ℕ` with `Nat.Coprime K S`, `U ^ r = 2 ^ S`, and `V ^ r = 3 ^ K` (without assuming `U = 2^s` or `V = 3^ℓ` ahead of time), unique prime factorization of `2` and `3` forces **`r = 1 ∧ U = 2 ^ S ∧ V = 3 ^ K`**. Consequently, no nontrivial `Φ_r(U, V)` cyclotomic factor of `2^S - 3^K` exists when `gcd(K, S) = 1`, and (`no_equal_signature_block_decomposition_of_coprime`) no valuation word with `Nat.Coprime a.length a.sum` admits an equal-signature `r`-block decomposition with `r > 1`.
2. **Unified `(ZMod g)ˣ` Binomial-GCD Engine (`binomial_gcd_coprime_two_three_and_complement`, `binomial_gcd_halving_of_lt`, `binomial_gcd_general_halving_reduction`, `binomial_gcd_bezout_collapse`, `coprime_sparse_lag_gcd_halving`):** For any `K, S ≥ 1` and `u, v : ℕ`, let `g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs`. Then `Nat.Coprime g 2 ∧ Nat.Coprime g 3`, so in `(ZMod g)ˣ`, `2^S = 3^K` and `2^u = 3^v`, yielding `2^{a S + b u} = 3^{a K + b v}` for all `a, b ∈ ℤ`. Instantiating `(a, b)` yields four unconditional reductions:
   - **Exact complement (`(a, b) = (1, -1)`):** For `v ≤ K`, `g ∣ |2^{S - u} - 3^{K - v}|` when `u ≤ S`, and `g ∣ |2^{u - S} · 3^{K - v} - 1|` when `S ≤ u`.
   - **Exponent halving with zero `2`-exponent blowup (`0 < v < K`, `u ≤ S`):** `∃ u' v', 0 < v' ≤ K / 2 ∧ u' ≤ S ∧ 2^{u'} - 3^{v'} ≠ 0 ∧ g ∣ |2^{u'} - 3^{v'}|`. Directly bridges to Wave 43B's sparse-lag multiplier `3^r - 2^u` in `coprime_sparse_lag_gcd_halving`.
   - **Unrestricted general halving (arbitrary `u, v : ℕ`):** Whenever `¬ K ∣ v`, `g` divides a strictly nonzero `|2^{u'} - 3^{v'}|` or `|2^{u'} · 3^{v'} - 1|` with `0 < v' ≤ K / 2`; whenever `K ∣ v` and `u · K ≠ v · S`, `g` divides `2^{u'} - 1` for some `u' > 0`.
   - **Bézout `gcd(K, v)`-collapse (`(a, b) = (Nat.gcdA K v, Nat.gcdB K v)`):** With `d = Nat.gcd K v`, `g` divides `|2^{|w|} - 3^d|` (if `w ≥ 0`) or `|2^{|w|} · 3^d - 1|` (if `w ≤ 0`); in particular, when `Nat.Coprime K v`, `g` collapses all the way to degree `d = 1` (`|2^{|w|} - 3|` or `|2^{|w|} · 3 - 1|`).

---

## 5. Complete Wave 44A Public Declaration & Axiom Audit (`15 / 15` Verified)

| Pillar | Public Theorem | Axioms (`#print axioms`) |
|---|---|---|
| **Pillar 1** | `wave42_43_audited_global_summary` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 2** | `collatz_thirty_test_and_rosetta_capstone` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3A** | `real_collatz_syrDensity_periodic_and_infinite_preimage` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3A** | `test28_preimg_classification_and_bounded_intervals` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3A** | `test28_density_zero_below_H_and_pos_on_H_and_ray` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3A** | `test28_density_not_eventually_periodic_any_depth` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3A** | `real_collatz_vs_test28_formal_separation` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `no_cyclotomic_power_factor_of_coprime` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `no_equal_signature_block_decomposition_of_coprime` | `[propext, Quot.sound]` |
| **Pillar 3B** | `binomial_gcd_coprime_two_three_and_complement` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `binomial_gcd_halving_of_lt` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `binomial_gcd_general_halving_reduction` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `binomial_gcd_bezout_collapse` | `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3B** | `coprime_sparse_lag_gcd_halving` | `[propext, Classical.choice, Quot.sound]` |
| **Master** | `wave44a_master_package` | `[propext, Classical.choice, Quot.sound]` |

### Reproducibility
- **Lean kernel build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 /usr/bin/time -v lake env lean Collatz/Wave44/Wave44RedTeamThirtyTestSynthesisAndSeparation.lean` (`0` errors, `0` warnings, `0:11.58`, `7,270,604 KiB` / `6.93 GiB` peak RSS).
- **Python audit & arithmetic suite:** `python3 scripts/wave44_44a.py` (exit code `0`).
