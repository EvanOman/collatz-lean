# Wave 45B — Exponential-Modulus Covering Theorem (`log₂ m ≤ (2/3 (log₂ 3 - 1) - η) K`), `r ≤ 4` Almost-Primality Consequence, & Test 31 Critical Weighted-Current Threshold (`b ≤ 2` vs `b > 2`)

`Collatz.Conjecture` remains **open**. Every theorem in `Collatz/Wave45/ExponentialModulusCoveringAndCriticalCurrentTest31.lean` is kernel-verified in Lean `v4.36.0` + Mathlib4 `v4.36.0` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and **zero warnings** (all 32 public theorems/lemmas strictly `⊆ [propext, Classical.choice, Quot.sound]`; Pillar 3 takes the weak-`L²` ternary tail as the explicit zero-axiom `Prop` hypothesis `HasTernaryWeakL2Tail`).

---

## Summary of the Three Pillars

### Pillar 1 — Exponential-Modulus Covering Theorem, `r ≤ 4` Almost-Primality Consequence, & `K = 41, S = 65, b = 29` Dispersed Witness

1. **Stage 1 (Low-Fourier-Energy Block Family `𝒜`):**
   - For even `n = 2k` (`k ≥ 1`), compositions of `n` into `k` positive parts are bijectively parameterized by `compSubsets k` (`|compSubsets k| = C(2k - 1, k - 1)`), and `comp_cycQ_injective` proves exact injectivity of `a ↦ cycQ 3 a` at fixed `(k, n)`.
   - `hypergeom_moment_le` proves the exact hypergeometric moment bound `E[(√3)^{N_d}] ≤ ((1 + √3)/2)^d`, and `expected_sqrt_cycQ_le` proves `E[√(Q / 2^{2k})] ≤ stage1ExpConst < 25` via the convergent geometric series `∑ ((1 + √3)/(2√2))^d` (ratio `≈ 0.965926 < 1`).
   - Combining `choose_two_k_pred_ge`, `expected_bigPartCount_le`, and Markov's inequality, `goodBlockSet_card_ge` constructs `𝒜 = goodBlockSet k B` with `|𝒜| ≥ 2^{2k} / (12 √k)`, `Q(a) ≤ C · 2^{2k}`, and no part `> B`.
   - By Parseval on `ZMod m` for `2^{2k} < 4 m`, `block_fourier_l2_le` proves `∑_{t : ZMod m} ‖F(t)‖² ≤ C₁ √k`.

2. **Stage 2 (Three Independent Blocks + Moving Spacer + `12 ↔ 21` Switches + Dispersed Marker):**
   - Using `cycQ 3 (u ++ v) = 3^{|v|} cycQ 3 u + 2^{u.sum} cycQ 3 v`, insert `w = ⌈n^{19/20}⌉` `12 ↔ 21` switches (`switchBlock`) and a moving spacer of length `h + i`, sum `3 h + u` (`0 ≤ i, u < h`, `h = ⌊n^{9/10}/4⌋`) between blocks 2 and 3, together with a dispersed `{B + 1, B + 2}` marker interval (`exists_dispersed_binary_pattern`, `isPrimitive_of_isDispersed`).
   - `high_conductor_spacer_injective` proves that every frequency of conductor `q > 2^{n^{9/10}}` produces `h²` distinct arguments `2^u 3^{-i} t` in `ZMod m`, and `high_conductor_avg_bound` proves via Cauchy–Schwarz that their spacer-averaged Fourier contribution is `≤ C₂ n^{3/4} / h → 0`.

3. **Stage 3 (Low-Conductor Switch Killing & Full Residue Covering):**
   - `switchPhase_le_cos_pi_div_17` proves `‖(1 + e(y))/2‖ ≤ cos(π/17)` whenever `dist(y, ℤ) ≥ 1/17`.
   - `low_conductor_run_escape` proves that for every nonzero frequency of conductor `q ≤ 2^{n^{9/10}}`, every run of `L₀ = ⌈n^{9/10}⌉ + 2` consecutive powers `(8/9)^j t / m` contains one at distance `≥ 1/17` from `ℤ` (otherwise `9 r_{j+1} = 8 r_j` forces `9^{L₀ - 1} ∣ r₀`), yielding `low_conductor_switch_prod_le`: switch product `≤ cos(π/17)^{⌊w / L₀⌋}`.
   - Summing low- and high-conductor Fourier contributions gives `∑_{t ≠ 0} ‖μ̂(t)‖ < 1` for some spacer `(i, u)`, so Fourier inversion proves **`exponential_modulus_covering_theorem`**: for every `η > 0`, there exist `K₀` and `c_η > 0` such that for every `K ≥ K₀`, every `m` with `Nat.Coprime m 6` and `log₂ m ≤ (2/3 (log₂ 3 - 1) - η) K`, and every `r : ZMod m`, there exists a strict Raney ceiling-corridor word `a` that is `IsPrimitiveWord a`, `IsDispersed c_η a` (`≥ c_η K` exceptions at EVERY nonzero cyclic lag `1 ≤ r < K`), and satisfies `(cycQ 3 a : ZMod m) = r`.

4. **Stage 4 (`r ≤ 4` Almost-Primality Consequence & Dispersed Coprime Witness):**
   - **`almost_primality_of_dispersed_height_lower`:** Proves unconditionally that if every dispersed coprime ceiling-corridor word satisfied `redDenom 3 a ≥ (cycD 3 a)^{1 - o(1)}`, then for every `θ ∈ (1/5, 2/3 (1 - log₃ 2))` (`≈ (0.2, 0.246047)`) and every `ε > 0`, for all sufficiently large coprime `K` (`Nat.Coprime K (ceilS K)`), `D = 2^{ceilS K} - 3^K` factors as `smoothPart D (D^θ) * roughPart D (D^θ) = D` with `smoothPart D (D^θ) ≤ D^ε` (`D^{o(1)}`) and **`roughPrimeCount D (D^θ) ≤ 4`** (at most `4` prime factors strictly exceeding `D^θ`).
   - **`dispersed_coprime_witness_41_65_29`:** Kernel-certifies the explicit dispersed coprime ceiling-corridor word `witness41` with `K = 41`, `S = ceilS 41 = 65`, `Nat.Coprime 41 65`, `D = 420491770248316829`, `Q = 55258418497115015011`, `29 * Q = 3811 * D`, `redDenom 3 witness41 = 29`, `29^12 < D` (`b < D^{1/12}`), `min Raney gap = 24`, and `≥ 17` (`≥ 13`) exceptions at ALL 40 nonzero cyclic lags.

---

### Pillar 2 — Test 31 Positive Theorem (`b ≤ 2` Critical Weighted-Current Kernel Equivalence Directly on Frozen `Collatz.iter`)

For the shortcut map `T(n) = if n % 2 = 0 then n / 2 else (3n + 1)/2`, grounded conserved-current operator `currOp j m = j m - j (2 m) - (if m % 3 = 2 then j ((2 m - 1)/3) else 0)` (`IsGroundedConserved j` requiring `j 0 = 0`, `j 1 = 0`, `∀ m ≥ 1, currOp j m = 0`), and weighted quadratic energy
`energyENN b j = ∑'_{n ≥ 16} (n : ℝ) * |j n|² / (Real.log n * (Real.log (Real.log n))^b)`:

1. **Exact Ternary Second-Moment Growth (`M_k ≥ 1 + c₁ k`) vs Quintic Supercriticality:**
   - **`syrDensity_shortcut_step`:** Exact shortcut recurrence `ρ_{k+1}(y) = (1/2) ρ_{k+1}(2 y) + (3/2) 1_{y ≡ 2 mod 3} ρ_k((2 y - 1)/3)` (the critical balance `1/4 + 3/4 = 1`).
   - **`ternary_second_moment_increment` & `ternary_second_moment_exact_values`:** Exact increment formula `M_{k+1} - M_k = (2 / 3^{k+1}) ∑_{y ≡ 2 mod 3} ρ_{k+1}(2y) ρ_k((2y - 1)/3)` and exact values `M_0 = 1`, `M_1 = 5/3`, `M_2 = 15/7`.
   - **`ternary_second_moment_linear_lower`:** Combining the increment identity with Wave 34A's `syracuse_density_uniform_unit_floor` yields `M_k ≥ 1 + c₁ * k` (`c₁ > 0`).
   - **`quinticDensity_shortcut_step` & `quintic_second_moment_supercritical`:** Contrasts `5x + 1` where `1/4 + 5/4 = 3/2`, proving `M_1^{(5)} = 17/9` and exponential supercritical growth `M_k^{(5)} ≥ (5/3)^k`.

2. **Critical Off-Cycle Shell Energy (`E_N ≥ c_v N log N`):**
   - **`critical_off_cycle_shell_energy_lower`:** For any grounded conserved current `j` with `j v ≠ 0` at a nonperiodic shortcut vertex `v` (`IsNonperiodicShortcut v`), restricts `j` to `InConeT v`, tests against the log-shell functional with piecewise-linear `tentPsi` and `rampPhi` at scales `l = 64 ⌈log₂ N⌉`, `m = ⌊N^{2/3}⌋`, `k = ⌊(log₂ N)/8⌋` using the binary parity-vector bijection (`parityVec`, `vecOddCnt`, `vecConst`), Cesàro shift, and Cauchy–Schwarz against `ρ_k` to prove `shellEnergy j N = ∑_{2^N ≤ n < 2^{2N}} n |j n|² ≥ c_v * N * Real.log N` for all large `N`.

3. **Exact Equivalence for ALL `b ≤ 2` on Frozen `Collatz.iter`:**
   - **`test31_critical_weighted_current_iff_no_nontrivial_cycles`:** Summing disjoint shells `N = 2^r` (where `∑ r^{1 - b} = ∞` for `b ≤ 2`) and constructing a finitely supported nonzero cycle current in the converse proves unconditionally:
     `∀ b : ℝ, b ≤ 2 → ((∀ j, IsGroundedConserved j → energyENN b j < ⊤ → j = 0) ↔ NoNontrivialCollatzCycles)`.

---

### Pillar 3 — Test 31 Barrier (`b > 2` Infinite-Dimensional Spurious Conserved Currents Inside `Basin(1)`)

1. **Infinite Twin Basin-of-`1` Family (`twin_basin_of_one_properties`, `twin_cones_pairwise_disjoint`):**
   - For `v_r = 2^{6r + 3}`, `u_r = (2 v_r - 1)/3`, `w_r = (32 v_r - 1)/3`, and 4-node bridge `twinBridge r = {2 v_r, 4 v_r, 8 v_r, 16 v_r}`: certifies unconditionally that `Odd (twinU r)`, `Odd (twinW r)`, `¬ 3 ∣ twinU r`, `¬ 3 ∣ twinW r`, `T (twinU r) = twinV r`, `T (twinW r) = 16 * twinV r`, both `twinU r, twinW r ∈ InBasinOfOne` directly on frozen `Collatz.iter`, both are nonperiodic, every vertex of `InConeT (twinU r) ∪ InConeT (twinW r) ∪ twinBridge r` lies in `InBasinOfOne`, and all inverse cones and bridges are pairwise disjoint across all `r, s : ℕ`.

2. **General Sustainable-Capacity Inverse-Flow Theorem (`sustainable_capacity_inverse_flow`):**
   - For any nonnegative capacity `W` vanishing on `3 ∣ n` with `Summable (defPlus W)` and a uniform positive Syracuse-layer floor `inf_l ∑_{U^l x = v} W(x) > 0`, the monotone capacity iteration `C_0 = W`, `C_{r+1}(y) = min(W(y), (pushT C_r)(y))` converges to `C = capLim W` with `0 < C(v)`, generating an exact positive inverse-tree flow `f` supported in `InConeT v` with `f(v) = 1`, `0 ≤ f(n) ≤ W(n) / C(v)`, and `currOp f m = 0` on all of `InConeT v`.

3. **Sharp Supercritical Barrier for ALL `b > 2` (`test31_supercritical_infinite_dim_basin_currents`):**
   - Under the explicit zero-axiom weak-`L²` tail hypothesis `HasTernaryWeakL2Tail` (`∀ k ≥ 1, ∀ t > 0, Pr(ρ_k > t) ≤ C / t²`), the shell-truncated capacity `truncCap` satisfies `energyENN b truncCap < ⊤` for all `b > 2`, `Summable (defPlus truncCap)` (combining `HasTernaryWeakL2Tail` with Wave 6B's `tao_prop_1_14 2`), and the uniform Syracuse-layer floor (from Wave 34A's `syracuse_density_uniform_unit_floor`).
   - Routing `+1` down `twinU r`, `-1` down `twinW r`, and `-1` across `twinBridge r` yields an infinite `LinearIndependent ℝ` family `J : ℕ → (ℕ → ℝ)` of nonzero grounded conserved currents supported **strictly inside `InBasinOfOne`** on frozen `Collatz.iter`, each with `energyENN b (J r) < ⊤`.

---

## Independent Verification (`scripts/wave45_45b.py`)

Running `python3 scripts/wave45_45b.py` exits with code `0` and verifies:
- **Pillar 1:** Covering exponent `(2/3)(log₂ 3 - 1) ≈ 0.389975`, almost-primality window `(1/5, 2/3(1 - log₃ 2)) ≈ (0.2, 0.246047)`, Stage 1 ratio `(1 + √3)/(2√2) ≈ 0.965926 < 1`, Stage 3 factor `cos(π/17) ≈ 0.982973 < 1`, and the exact `K = 41, S = 65, b = 29` witness (`29 * Q = 3811 * D`, `29^12 < D`, `min Raney gap = 24`, `min lag exceptions = 17 ≥ 13`).
- **Pillar 2:** Exact ternary second moments `M_1 = 5/3`, `M_2 = 15/7`, `M_3 = 177005/67963` versus supercritical quintic moments `M_1^{(5)} = 17/9`, `M_2^{(5)} = 37247/11439`.
- **Pillar 3:** Twin basin-of-`1` vertices `v_r = 2^{6r+3}`, `u_r`, `w_r` for `r = 0..10` (oddness, coprimality to `3`, exact shortcut and frozen `Collatz.iter` trajectories to `1`, and disjoint bridges).
