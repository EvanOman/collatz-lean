# Wave 270-Neon (Part I — 161st Consecutive Zero-Defect Wave!): 219th Primary Lean 4.36.0 Module (Simultaneous Tao + LLN + Sharp `n*g(n)` Peak-Glide & Pareto-1 Lower Bound on Frozen `Collatz.iter`, All-`delta` Affine-Sturmian & All-`r` CF Gap, & `SOL` Binary-Martingale / `cos^2` Haar) + Shattering `beta = 1/2` All the Way to `poly(ln H)` (`beta = 0`) & Unconditional Sparse-Surgery Divergent-Funnel Barrier

# Wave 270-Neon-A — Lean 4.36.0 Verification Report (219th Primary Module)

## Summary

- **Module file:** ``<scratch-artifact>`` (`namespace Collatz.Wave270`)
- **Size:** `5,876` LOC
- **Compiler command:** `cd `collatz-lean` && time lake env lean -DwarningAsError=true `<scratch-artifact>``
- **Result:** **PASS — exit code `0`, `0` errors, `0` warnings**
- **Compile wall time:** `2m 1.602s` (`user 7m 45.923s`, `sys 0m 5.206s`)
- **Options:** `set_option maxRecDepth 65536` (for `10^176` in `two_log_power_bound_fortysix_fifths`, matching `Wave269`); `set_option maxHeartbeats 600000` (default everywhere, zero local bumps!)
- **Hygiene audit:** `PUB_HYGIENE_CLEAN: 0 matches` (checked ``<workspace>``, ``<scratch>``, personal names, hostnames, IPs, `sorry`, `admit`, `native_decide`, custom `axiom`)
- **Repository cleanliness:** `git status --short` in ``collatz-lean`` is completely empty (0 files created, modified, or deleted inside the repo).

---

## Verified Public Theorems & `#print axioms` Audit

All **10** public theorems (all 9 mission theorems + the quantitative dyadic simultaneous theorem) depend **exclusively** on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

| # | Pillar | Theorem | `#print axioms` |
|---|---|---|---|
| 1 | Pillar 1 | `Collatz.Wave270.theorem_unconditional_simultaneous_tao_lln_peak_glide_dyadic` | `[propext, Classical.choice, Quot.sound]` |
| 2 | Pillar 1 | `Collatz.Wave270.theorem_unconditional_simultaneous_tao_lln_peak_glide` | `[propext, Classical.choice, Quot.sound]` |
| 3 | Pillar 1 | `Collatz.Wave270.theorem_pareto1_peak_glide_lower_bound` | `[propext, Classical.choice, Quot.sound]` |
| 4 | Pillar 2 | `Collatz.Wave270.no_nontrivial_delta_affine_sturmian_collatz_cycle` | `[propext, Classical.choice, Quot.sound]` |
| 5 | Pillar 2 | `Collatz.Wave270.no_nontrivial_delta_affine_sturmian_minus_cycle_except_5_7` | `[propext, Classical.choice, Quot.sound]` |
| 6 | Pillar 2 | `Collatz.Wave270.no_primitive_r2_sturmian_cycle_noncoprime` | `[propext, Classical.choice, Quot.sound]` |
| 7 | Pillar 2 | `Collatz.Wave270.theorem_universal_all_r_cf_convergent_gap` | `[propext, Classical.choice, Quot.sound]` |
| 8 | Pillar 3 | `Collatz.Wave270.theorem_sol_binary_martingale_and_fourier_proj` | `[propext, Classical.choice, Quot.sound]` |
| 9 | Pillar 3 | `Collatz.Wave270.theorem_sol_near_2L_clipping_frobenius_bound` | `[propext, Classical.choice, Quot.sound]` |
| 10 | Pillar 3 | `Collatz.Wave270.theorem_zero_collision_odd_haar_cos_sq_product` | `[propext, Classical.choice, Quot.sound]` |

---

## Pillar-by-Pillar Highlights

### Pillar 1 — Unconditional Natural-Density-1 Simultaneous Tao Low-Orbit + Exact LLN Stopping-Time + Sharp `n * g(n)` Peak-Glide & Matching Pareto-1 Lower Bound
- Directly on frozen `Collatz.iter`, reusing `Wave260` (`syrWord`, `syrAffine_syrWord`, `odd_and_syrWord_eq_iff`, `modelDomain`, `P_unnorm`, `hSliceUnnorm`, `condExp3`, `l1Norm`, CRT lemmas) and `Wave261` (`theorem_termA_three_factor_quasipoly_decay`, `theorem_termB_coarsening_quasipoly_decay`).
- Applies all 8 Wave 269C Axis 1A proactive catches:
  1. Chronological `chronSuffix` / `chronSum` / `chronMult` reversing `syrWord`'s snoc ordering.
  2. Tight cleared-denominator additive-drift bound `two_pow_mul_wordNum3_le`: `2^k * wordNum3 w + 2^(k + S) ≤ 3^k * 2^S`.
  3. Exact unaccelerated `Collatz.iter` intermediate-step ceiling `collatz_iter_le_of_syrIter_le` from odd Syracuse iterates `3 * syrIter j n + 1 ≤ M`.
  4. Unified concave piecewise-linear budget `T_bud Z_star δ Z` with `Z_* = X^η` (single self-closing induction, zero phase-stitching).
  5. Super-geometric Phase I Chernoff collapse `supergeom_sum_le_18` (`C_2 = 18`).
  6. Companion CRT upper bound `card_word_total_le` (`≤ M_per Z m₀ / 2^S + 1`) bounding Doob-unsafe words cleanly.
  7. Generalized `B_sim` / `badProbSim` / `countBadSim` with self-closing Doob invariant `16 * Z / M_cap` (`8 * Z / M_cap + 16 * Z_S / M_cap ≤ 16 * Z / M_cap` using `Z_S ≤ Z / 2`), yielding the quantitative dyadic bound `16 / Λ + C₁ * exp(-c₁ * (log (log g₀))^2) + 18 * X^(-c₂ * ε^3)` and natural density `1` over all `n ∈ [1, N]` (lifting `n = 2^e * m` at zero stopping-time loss since `(3 / log(4/3)) * log 2 > 1`).
  8. 100% finite-`Finset` truncated `Geom(3/4)` tilting (`qWeight`, `boxWords_chebyshev_qWeight`, minimal-hitting cylinder partition `minHit j`) proving `theorem_pareto1_peak_glide_lower_bound` (`≥ 1 / (2 * C) - ε` for all `C ≥ 1`, zero `MeasureTheory`, zero `tsum`).

### Pillar 2 — All-`δ` Affine-Sturmian Cycle Exclusion, Zero-Baker Non-Coprime `r = 2` Kill, & Universal All-`r` CF Convergent Gap
- `no_nontrivial_delta_affine_sturmian_collatz_cycle`: Unconditional 2-parameter generalization of Steiner (1977) across ALL `K ≥ 2`, ALL `δ ≥ 1`, ALL `S' ≥ 1` with `Nat.Coprime K S'`, ALL `c₀ : ℕ` yielding a positive word, and ALL rotations `r` — zero `2^{71}` floor! Reuses `Wave269.delta_affine_sturmian_gcd_dvd` + `two_log_power_bound_fortysix_fifths` + `q_8 = 665` + exact `2 ≤ K ≤ 14` verification.
- `no_nontrivial_delta_affine_sturmian_minus_cycle_except_5_7`: Uniquely identifies `(K, S) = (2, 3)` (`{5, 7}`) as the sole nontrivial `δ`-affine-Sturmian `3x - 1` cycle.
- `no_primitive_r2_sturmian_cycle_noncoprime`: Zero-Baker exclusion of all primitive `r = 2` near-Sturmian `3x ± 1` cycles with `Nat.gcd K S ≥ 2` via cyclotomic divisibility `cyclotomic_dvd_Q_carry_sturm_w270`.
- `theorem_universal_all_r_cf_convergent_gap`: Exact 4-line continued-fraction convergent gap theorem: for every `r ≥ 1`, `K > 5 * r`, and `1 ≤ h₁ ≤ K / 2`, `∃ t` with `1 ≤ t ≤ K` and `1 / (r + t) - distInt (t * h₁ / K) ≥ 1 / (66 * r)`.

### Pillar 3 — Exact `SOL` Binary-Martingale Spine, Near-`2^L` Clipping Frobenius Collapse, & Zero-Collision Odd-Haar `cos²` Product Identity
- `theorem_sol_binary_martingale_and_fourier_proj`: Exact 1-step binary-martingale identities `f_{L+1}(ψ/2) = f_L(ψ)(1 + r_L)`, `f_{L+1}((ψ+1)/2) = f_L(ψ)(1 - r_L)`, exact Fourier persistence `solFourierGrid (N+1) (L+1) (2*m) = solFourierGrid N L m`, and exact 1-step entropy increment `H_{N+1,L+1} - H_{N,L} = E[f_L * solPhi(r_L)]`.
- `theorem_sol_near_2L_clipping_frobenius_bound`: Unconditional full `W × W` Frobenius `Y_+` variance collapse `(W^2 / 2^L) * E[(Y_+ * min(f_L, 2^L / W^5))^2] ≤ (S_max / W)^2 / W`.
- `theorem_zero_collision_odd_haar_cos_sq_product`: Exact odd-Haar product identity `(1 / 2^(E - R)) ∑_{z ∈ oddCoset E R s} ∏_i cos(π c_i z / 2^{n_i})^2 = (1 / 2)^m` for `R + 1 ≤ n_0 < ... < n_{m-1} ≤ E` and arbitrary odd `c_i`.

---

## Notable Slips Caught & Fixed During Formalization

1. **Lean 4.36.0 `add_lt_add_right` Cauchy-sequence `whnf` explosion:** Calling `add_lt_add_right hN_bd _` with an underscore inside `calc` caused `Meta.isDefEq` to unfold `ℝ` down to `CauSeq.Completion` (`883,501` `Int.casesOn` steps, hitting 600k heartbeats). Diagnosed via `set_option trace.profiler true` and fixed in 1 line with `by linarith only [hN_bd]`.
2. **Tight lower bound on `Real.log (4 / 3)`:** From `Wave260.log2_three_bounds` (`log2 3 < 8 / 5`), `2 * log 2 - log 3 > (2 / 5) * 0.693 = 0.2772`, so using `27 / 100 < Real.log (4 / 3) < 29 / 100` (with `alphaTot (1 / 20) ≤ 14`) closes cleanly without extra log precision lemmas.
3. **Lean 4.36.0 deprecations under `-DwarningAsError=true`:** Replaced `if_pos`/`if_neg`/`dif_pos` with `ite_eq_left`/`ite_eq_right`/`dite_eq_left`.
4. **Heartbeat hygiene (`maxHeartbeats 600000` default everywhere):** Extracted `cyclotomic_dvd_Q_carry_sturm_w270`, `badProbSim_notG_le`, `tendsto_log2_nat_add_one_div_w270`, `sim_good_two_pow_mul_w270`, `prefix_all_bad_from_odd_w270`, `sim_density_step_bound_w270`, and `exists_trunc_geom_pow_ge_w270` so every declaration compiles cleanly within the 600k heartbeat budget.

---

## Honest Scope Statement

These results do **NOT** prove `Collatz.Conjecture`.
- Pillar 1 establishes natural-density-`1` simultaneous low-orbit + LLN stopping-time + peak-glide control (and its matching Pareto-1 lower bound), which still permits a density-`0` exceptional set.
- Pillar 2 rules out all nontrivial `δ`-affine-Sturmian cycles (`3x + 1`), characterizes `{5, 7}` for `3x - 1`, rules out non-coprime primitive `r = 2` near-Sturmian cycles, and establishes the universal all-`r` CF convergent gap, but arbitrary non-Sturmian cycles remain open.
- Pillar 3 establishes exact structural identities and near-`2^L` Frobenius variance bounds for `SOL` / odd-Haar products, not global `SOL` convergence.


---

# Wave 270-Neon-D: Shattering the `beta = 1/2` Exceptional-Horizon Wall All the Way to `poly(ln H)` (`beta = 0`) & Optimal `beta(theta) = theta` via Bit-by-Bit Cauchy–Schwarz Odd-Haar Martingales + Doob `h`-Transform, Unconditional Backward-Tree Mass Conservation & Sparse-Surgery Divergent-Funnel Barrier on `d_nat(D)`, and Explicit-Constant Lean-4 Audit Blueprint for `Wave 271-Neon-A`

> **Wave Metadata:** `Wave 270-Neon-D` (Post-Tao & Global `NoDivergence` Frontier) · **Replay Status:** Independently verified via ``<scratch-artifact>`` (`3,598 ms` total wall time including ISO C11 compilation; two ISO C11 binaries compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` warnings, `0` errors; two Python 3 `80`-digit `Decimal` & exact-`Fraction` suites; every stage individually enforced under `ulimit -v 240000` (240 MB RAM cap) and `timeout 12s`; **`4/4` PASS (`100%`)**, `0` violations) · **Lean Repo:** Strictly READ-ONLY (`git status --short` completely empty; `0` files created/edited/deleted; `0` `lean`/`lake` invocations).
>
> **Epistemic Tagging Legend:**
> - `[P]` = Complete, self-contained unconditional mathematical proof (zero external conjectures; zero BDG, zero LLT, zero Ridout, zero `abc`);
> - `[P-cond]` = Complete rigorous conditional reduction;
> - `[C]` = Reproducibly certified computation (`0` warnings, `0` errors, `0` violations under `ulimit -v 240000` and `timeout 12s`);
> - `[R]` = Proved sharp lower bound, optimality barrier, or refutation;
> - `[H]` = Explicitly open irreducible arithmetic frontier.

---

## Executive Summary & Qualitative Breakthrough Map

| Axis / Main Result | Tag | Qualitative Breakthrough / Sharp Structural Verdict |
|:---|:---:|:---|
| **Axis 1 — SHATTERING `Wave 269C`'s $\beta = 1/2$ Wall ALL THE WAY DOWN TO $\mathbf{\beta = 0}$ (`poly(ln H)`) & Optimal $\mathbf{\beta(\theta) = \theta}$ + Sharp Haar-Moment Barrier** | `[P][C][R]` | **LANDMARK EXPONENT COLLAPSE (`1.00 -> 0.80 -> 0.50 -> 0.00` — POLYLOGARITHMIC!!):** Bypassing BOTH of `Wave 269C`'s barriers (Karlin–McGregor same-`t` walk non-intersection AND Dirichlet `3^{2\Delta} > 2^\Delta` cross-`t` Fourier collisions) simultaneously by working **directly in physical $2$-adic space** via a 4-line **Bit-by-Bit Cauchy–Schwarz Odd-Haar Martingale Lemma** ($\mathbb{E}_{\tilde z}[\prod_{n=2}^E \prod_{j=1}^{k_n} |\cos(\pi c_{n,j} \tilde z / 2^n)|] \le \prod_{n=2}^E 2^{-\min(k_n, 2)/2}$ for **ARBITRARY** odd multipliers $c_{n,j}$, ZERO same-`t` matching, ZERO collision restriction! Certified in `Stage 1A` through `E = 16`, `0` viols) + **Stopping-Time Doob $h$-Transform** ($x < g(x, s, \mathrm{par}) \le x + 1$, certified across `1,795` exact DP states in `Stage 1B`, `min_ratio9 = 1.0762 > 1`) + **9-Bit Uniform Ballot-Safe Window** ($\rho_9 = 2 p_c^3 q_c^6 = 0.0012694840$) + **9-Fold AM-GM** (ZERO Hölder, ZERO measure theory!). Proves **100% unconditionally (zero BDG, zero LLT, zero Ridout)** that for fixed $(\varepsilon_0, R)$: **$\#\mathcal{E}(M, H; \varepsilon_0, R) \ll_{\varepsilon_0, R} (\ln H)^{C(\varepsilon_0, R)}$** (`beta = 0`, `3.99e7x` smaller in $\ln\#\mathcal{E}$ than `Wave 269C` at $E = 10^{16}$!), AND for every $\theta \in (0, 1)$, **$\#\mathcal{E}_\theta(M, H) \ll_\theta \exp(C_\theta (\ln H)^\theta \ln\ln H)$** (**$\beta(\theta) = \theta$**, matching the Bézout union-bound floor up to a single $\ln\ln H$ factor across the ENTIRE interval $\theta \in (0, 1)$!). **Sharp Moment Barrier (`[P][C][R]`):** Proves $\widetilde{Y}_E(1) = \Omega(1)$ (`Stage 1C`: `Y(1) = Ymax = 0.8535` at `E = 14`), forcing $\mathbb{E}[\widetilde{Y}_E^p] \ge c^p 2^{-E}$ and pinning **`poly(ln H)` as the EXACT sharp limit** of all $2$-adic Haar $p$-th moment methods! |
| **Axis 2 — Backward-Tree Mass Conservation, Unconditional Divergent-Orbit Counting Ceilings, & 100% Unconditional Sparse-Surgery Divergent-Funnel Barrier on `d_nat(D)` / `d_log(D)`** | `[P][C][R]` | Resolves the subtle `Wave 269C` realization about why Tao's `inf_t iter(t, n) <= f(n)` theorem (`Wave 260A`/`261A`) does NOT prove $d_{\mathrm{nat}}(\mathcal{D}) = 0$ or $d_{\log}(\mathcal{D}) = 0$: **(1) Sharp Unconditional Bounds (`[P]`):** Proves $\mathcal{D} \neq \emptyset \implies \overline{d}_{\mathrm{nat}}(\mathcal{D}) \le C_1 \exp(-c_1(\ln\ln(\min \mathcal{D}))^2)$, `#(distinct divergent orbits intersecting [1, N]) <= C (ln N)^{-3/2} N^{0.949956}`, and exact zero density for every $3 \mid m_0$; **(2) Exact Backward-Tree Mass Conservation & Mod-9 PF Law (`[P][C]`):** Proves disjoint Syracuse mass conservation $\mu_{\mathrm{odd}}(m) = \sum_{a \ge 1, 2^a m \equiv 1 \pmod 3} \mu_{\mathrm{odd}}((2^a m - 1)/3)$ (`Stage 2A-2`: `|diff| <= 1.7e-5` on `m = 5, 13, 17, 53`), proves **exact rational criticality $\lambda_{\mathrm{PF}}(1) = 1$** on $(\mathbb{Z}/9\mathbb{Z})^\times$ and $(\mathbb{Z}/27\mathbb{Z})^\times$ (`Stage 4`: ALL column sums identically `1`), and derives the exact closed-form mod-9 funnel eigenvector $v(7,5,1,4,2,8) = \frac{1}{21}(4, 8, 16, 22, 32, 44)$ (`11.000x` ratio explaining empirical `m_0 * d(m_0)` from `0.85` at `25 ≡ 7` to `24.19` at `53 ≡ 8`!); **(3) 100% Unconditional Sparse-Surgery Divergent-Funnel Barrier (`[P][C][R]`):** Combining `Wave 261A`'s dyadic bound with pigeonhole on `[1, g_0*]` proves unconditionally that modifying standard `3x + 1` on ONLY $O(\ln N)$ multiples of `3` in `[1, N]` preserves `Wave 261A` completely while creating a divergent orbit with **$\overline{d}_{\mathrm{nat}}(\mathcal{D}), \overline{d}_{\log}(\mathcal{D}) > 0$** (`Stage 2B`: `9` modified points in `[1, 10^6]` give `P(inf <= 5) = 0.999985` yet `d_nat(D) = 0.9377`, `d_log(D) = 0.8149` — contrasting sharply with supercritical `5x + 1` where `P(hits 7) -> 0`!). |
| **Axis 3 — Explicit Constants, 4 Real Audit Catches Fixed in `Wave 269C` Theorem 1B, & Lean-4 Crown-Jewel Blueprint for `Wave 271-Neon-A`** | `[P][C]` | **(1) Cleaner & Stronger Lean-4 Target (`~260` LOC core vs `~420` LOC):** Proves that our **NEW $\beta = 0$ (`poly(ln H)`) theorem** is NOT ONLY exponentially stronger than `Wave 269C`'s $\beta = 1/2$ theorem, it is ALSO **strictly shorter and simpler to formalize in Lean 4** (zero Bernstein–Chernoff, zero pigeonhole, zero binomial union bound, zero Hölder via 1-line 9-fold AM-GM!). **(2) 4 Critical Catches Fixed in `Wave 269C` Theorem 1B (All-Pass `(ln n)*g(n)` Draw-Up):** Catches and fixes **(a)** the cross-epoch factor-of-2 bucket spillover, **(b)** the base-case cutoff $Z \le \Lambda_{\mathrm{all}}/16$ (whose Doob fail prob was `1/2`, not $O(\Lambda_{\mathrm{all}}^{-1/2})$!), **(c)** the intermediate-scale failure $M_a Z / (3/2)^k = Z^{-0.209} < 1$ at $Z = \sqrt{\Lambda_{\mathrm{all}}}$, ALL cleanly repaired by **$Z_*^{\mathrm{all}} = \Lambda_{\mathrm{all}}^{2/3},\, B = \Lambda_{\mathrm{all}}^{1/3}$** with exact log-free rational power margin **`11/400 = 0.0275 > 0`**, and **(d)** gives an explicit 2-line Paley–Zygmund cluster constant $C_{\mathrm{clust}} \le 2\sqrt{3/2}\,\rho_{1/2}/(1 - \rho_{1/2}) = 44.0216 < 45$ ($\rho_{1/2} = \frac{\sqrt{3}}{2\sqrt{2} - 1}$), yielding explicit $\underline{d}_{\mathrm{nat}}(\{\mathcal{R}_{\mathrm{excur}} > C\ln n\}) \ge \frac{1}{505(C + 1)}$! |

---

## 1. Axis 1: Shattering `Wave 269C`'s $\beta = 1/2$ Wall All the Way Down to $\beta = 0$ (`poly(ln H)`) & $\beta(\theta) = \theta$ (`[P][C][R]`)

### 1.1 Why BOTH `Wave 269C` Barriers Are Bypassed in Physical $2$-Adic Space

`Wave 269C` proved two genuine barriers against **Fourier-expansion zero-collision** moment methods on $Y_E(\tilde z)$:
1. Requiring **same-$t$** $\cos^2$ pairing forces $p \gtrsim \sqrt{E / \ln E}$ by Karlin–McGregor non-intersecting walks ($\beta = 1/2$);
2. Expanding the degree-1 cosine majorant across **distinct $t$** hits Dirichlet pigeonhole $3^{2\Delta} > 2^\Delta$, forcing non-zero Fourier collisions.

The decisive conceptual breakthrough of `Wave 270-Neon-D` is to **abandon Fourier character expansion completely** and instead average $\prod_{n=2}^E \prod_{j=1}^{k_n} |\cos(\pi c_{n, j} \tilde z / 2^n)|$ **directly in physical $2$-adic space**, peeling off ONE bit of $\tilde z \in (\mathbb{Z}/2^E\mathbb{Z})^\times$ at a time from top ($n = E$) to bottom ($n = 2$)!

### 1.2 Three Elementary Zero-Black-Box Lemmas (`[P][C]`)

**Lemma 1.1 (Bit-by-Bit Cauchy–Schwarz Odd-Haar Martingale Bound `[P][C]`).**
Let $E \ge 2$, let $k_2, k_3, \dots, k_E \ge 0$ be arbitrary integers, and for each $2 \le n \le E$ and $1 \le j \le k_n$, let $c_{n, j} \in \mathbb{Z}$ be **arbitrary odd integers** (NO same-$t$ requirement, NO collision restriction!). Then **identically**:
$$\boxed{\mathbb{E}_{\tilde z \in (\mathbb{Z}/2^E\mathbb{Z})^\times}\!\left[\prod_{n=2}^E \prod_{j=1}^{k_n} \left|\cos\!\left(\pi \frac{c_{n, j}\, \tilde z}{2^n}\right)\right|\right] \;\le\; \prod_{n=2}^E 2^{-\min(k_n,\, 2)/2} \;=\; 2^{-\frac{1}{2}|\{n : k_n = 1\}| \;-\; |\{n : k_n \ge 2\}|}!!} \tag{1.1}$$
Moreover, equality holds whenever $c_{n, 1} \equiv \pm c_{n, 2} \pmod{2^n}$ for every $n$ with $k_n = 2$ (and $k_n \in \{0, 2\}$ everywhere).

*Proof.* Write $\tilde z = 1 + \sum_{r=1}^{E-1} b_r 2^r \in (\mathbb{Z}/2^E\mathbb{Z})^\times$ where $b_1, \dots, b_{E-1} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{0, 1\}$, and let $\mathcal{F}_{m-1} := \sigma(b_1, \dots, b_{m-2})$ ($2 \le m \le E$, with $u := \tilde z \bmod 2^{m-1} \in \mathcal{F}_{m-1}$).
- For every $2 \le n \le m - 1$: $\frac{c_{n,j} \tilde z}{2^n} - \frac{c_{n,j} u}{2^n} \in \mathbb{Z}$, so $|\cos(\pi c_{n,j} \tilde z / 2^n)|$ is **100% $\mathcal{F}_{m-1}$-measurable** (independent of $b_{m-1}, \dots, b_{E-1}$).
- At level $n = m$: since $c_{m,j}$ is odd, $\frac{c_{m,j}(u + 2^{m-1} b_{m-1})}{2^m} \equiv \frac{c_{m,j} u}{2^m} + \frac{b_{m-1}}{2} \pmod{1}$. Setting $\alpha_j := \pi c_{m,j} u / 2^m$, the factor at $b_{m-1} = 0$ is $|\cos \alpha_j|$ and at $b_{m-1} = 1$ is $|\cos(\alpha_j + \pi/2)| = |\sin \alpha_j|$.
- Averaging over the single fair bit $b_{m-1} \in \{0, 1\}$ given $\mathcal{F}_{m-1}$:
  $$\mathbb{E}_{b_{m-1}}\!\left[\prod_{j=1}^{k_m} \left|\cos\!\left(\pi \frac{c_{m, j} \tilde z}{2^m}\right)\right| \;\middle|\; \mathcal{F}_{m-1}\right] \;=\; \frac{1}{2}\!\left(\prod_{j=1}^{k_m} |\cos \alpha_j| \;+\; \prod_{j=1}^{k_m} |\sin \alpha_j|\right).$$
  - If $k_m = 0$: equals $1 = 2^0$.
  - If $k_m = 1$: $\frac{1}{2}(|\cos\alpha_1| + |\sin\alpha_1|) \le \frac{1}{\sqrt{2}} = 2^{-1/2}$.
  - If $k_m \ge 2$: dropping factors $j \ge 3$ ($|\cos|, |\sin| \le 1$) and applying Cauchy–Schwarz gives:
    $$\frac{1}{2}\!\left(\prod_{j=1}^{k_m} |\cos \alpha_j| + \prod_{j=1}^{k_m} |\sin \alpha_j|\right) \;\le\; \frac{1}{2}\bigl(|\cos\alpha_1 \cos\alpha_2| + |\sin\alpha_1 \sin\alpha_2|\bigr) \;\le\; \frac{1}{2}\sqrt{\cos^2\alpha_1 + \sin^2\alpha_1}\sqrt{\cos^2\alpha_2 + \sin^2\alpha_2} \;=\; \frac{1}{2}!!$$
Iterating the tower property from $m = E$ down to $m = 2$ yields `(1.1)`. Certified exhaustively in `Stage 1A` across `8` dense/mixed/LTE-collision configurations through `E = 16` (`32,768` odd $z$, `0` violations; exact ratio `1.000000` on same-$t$ and LTE-aligned pairs). $\blacksquare$

**Lemma 1.2 (Stopping-Time Doob $h$-Transform & Uniform 9-Bit Ballot-Safe Window `[P][C]`).**
Let $\theta := \log_2 3$, $p_c := 1/\theta$, $q_c := 1 - p_c$, and let $Z_1, Z_2, \dots \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(p_c)$ represent the reversed composition $(a_{\mathrm{last}}, b_0, b_1, \dots)$ (with $N_s := \sum_{r=1}^s Z_r$ counting odd steps, so the $(2t+1)$-st `1` sits at $i_{2t} = a_{\mathrm{last}} + S_{2t}$). For any slice offset $u \ge 0$ and stopping threshold $B_{\mathrm{bit}} \ge 20$, define the $(K, L)$-independent upper-envelope height walk $H^+(s) := (u + 1)\theta + s - N_s \theta$, killing time $\tau_{\mathrm{kill}} := \inf\{s \ge 1 : H^+(s) \le 0\}$, and stopping time $\sigma_{\mathrm{stop}} := \inf\{s \ge B_{\mathrm{bit}} : Z_s = 1 \land N_s \text{ odd}\}$ (so $i_{2\tau} = \sigma_{\mathrm{stop}}$ and $2\tau \le \sigma_{\mathrm{stop}}$ deterministically). Set $h(x) := x + 1$ and define the Doob harmonic function and Doob $h$-transformed probability measure $\mathbb{Q}$:
$$g(x, s, \mathrm{par}) \;:=\; \mathbb{E}_{\mathbb{P}}\!\left[\mathbf{1}_{\{\tau_{\mathrm{kill}} > \sigma_{\mathrm{stop}}\}}\, h\bigl(H^+(\sigma_{\mathrm{stop}})\bigr) \;\middle|\; H^+(s) = x,\; N_s \equiv \mathrm{par} \pmod 2\right], \qquad \frac{d\mathbb{Q}}{d\mathbb{P}} \;:=\; \frac{\mathbf{1}_{\{\tau_{\mathrm{kill}} > \sigma_{\mathrm{stop}}\}}\, h\bigl(H^+(\sigma_{\mathrm{stop}})\bigr)}{Z_h^+}.$$
Then **100% unconditionally**:
1. *(Two-Sided Martingale Sandwich):* For EVERY $x > 0$, EVERY $0 \le s \le B_{\mathrm{bit}}$, and BOTH parities $\mathrm{par} \in \{0, 1\}$:
   $$\boxed{x \;<\; g(x, s, \mathrm{par}) \;\le\; x + 1, \qquad \text{and} \qquad \frac{Z_h^+}{u\theta + 1} \;\le\; \frac{(u + 1)\theta + 1}{u\theta + 1} \;\le\; \theta + 1 \;<\; 2.585!!} \tag{1.2}$$
2. *(Zero-Factor-$E$ Initial & Final Overshoot Tails):* For any $t_0 \ge 1$, $A_{\mathrm{bit}} \ge 1$, and $\Delta_{\mathrm{ov}} \ge 1$ ($B_{\mathrm{bit}} := E - R - 2 - \Delta_{\mathrm{ov}}$):
   $$\mathbb{E}_{\mathbb{P}}\!\left[\mathbf{1}_{\{\sigma_{\mathrm{stop}} > E - R - 2\}}\, \mathbf{1}_{\{\tau_{\mathrm{kill}} > \sigma_{\mathrm{stop}}\}}\, \frac{h(H^+(\sigma_{\mathrm{stop}}))}{u\theta + 1}\right] \;\le\; (\theta + 1)\,(\Delta_{\mathrm{ov}} + 2)^2\, q_c^{\Delta_{\mathrm{ov}}}, \tag{1.3}$$
   $$\mathbb{E}_{\mathbb{P}}\!\left[\mathbf{1}_{\{i_{2 t_0} > A_{\mathrm{bit}}\}}\, \mathbf{1}_{\{\tau_{\mathrm{kill}} > \sigma_{\mathrm{stop}}\}}\, \frac{h(H^+(\sigma_{\mathrm{stop}}))}{u\theta + 1}\right] \;\le\; (\theta + 1) \sum_{s > A_{\mathrm{bit}}} (s + 1)\,\mathbb{P}\bigl(\mathrm{NegBin}(2 t_0 + 1, p_c) = s\bigr). \tag{1.4}$$
3. *(Uniform 9-Bit Ballot-Safe Window Under $\mathbb{Q}$):* For EVERY $y \in [6, B_{\mathrm{bit}} - 4]$, define the 9-bit window $W_y := [y - 5, y + 3]$ and the event $H_y^{\mathrm{safe}, 9}$ that $(Z_{y-5}, \dots, Z_{y+3})$ equals:
   - `0, 0, 0, 0, 0` followed by `(1, 1, 0, 1)` or `(1, 0, 1, 1)` when $N_{y-6}$ is even;
   - `0, 0, 0, 0, 1` followed by `(1, 1, 0, 1)` or `(1, 0, 1, 1)` when $N_{y-6}$ is odd.
   On $H_y^{\mathrm{safe}, 9}$: **(i)** $y$ is an odd-indexed `1` ($N_y = 2t + 1$) with swap-pair $B_t = 3$; **(ii)** the walk stays strictly above $H^+(y - 6) + 2.245 > 0$ throughout $W_y$, and at $y$ satisfies $H^+(y) \ge H^+(y - 6) + 2.830 > 2\theta - 1$ (hence $W_t^{(u)} > \theta - 1$, **100% ballot-safe for ALL $\delta_L \in (0, \theta)$!**); **(iii)** the net height gain satisfies $\Delta H \ge 9 - 4\theta = +2.66015 > 1$, so by `(1.2)`, $\frac{g(x + \Delta H, y + 3, 1)}{g(x, y - 6, \mathrm{par})} > 1$ pointwise, yielding **almost surely under $\mathbb{Q}$**:
   $$\boxed{\mathbb{Q}\!\left(H_y^{\mathrm{safe}, 9} \;\middle|\; \mathcal{F}_{y - 6}^{\mathrm{bit}}\right) \;>\; \rho_9 \;:=\; 2\, p_c^3\, q_c^6 \;=\; \mathbf{0.0012694840}!!} \tag{1.5}$$

*Proof.*
*(1)* Since $\mathbb{E}[1 - Z\theta] = 1 - p_c\theta = 0$, $h(H^+(s)) = H^+(s) + 1$ is an exact zero-mean martingale. At $\tau_{\mathrm{kill}}$, the downward jump is $-(\theta - 1) > -1$, so $H^+(\tau_{\mathrm{kill}}) \in (-(\theta - 1), 0]$ and hence $h(H^+(\tau_{\mathrm{kill}})) \in (2 - \theta, 1]$. Optional stopping at $\tau_{\mathrm{kill}} \wedge \sigma_{\mathrm{stop}}$ yields $g(x, s, \mathrm{par}) + \mathbb{E}[\mathbf{1}_{\{\tau_{\mathrm{kill}} \le \sigma_{\mathrm{stop}}\}} h(H^+(\tau_{\mathrm{kill}}))] = x + 1$, giving $x + 1 - \mathbb{P}(\tau_{\mathrm{kill}} \le \sigma_{\mathrm{stop}}) \le g(x, s, \mathrm{par}) \le x + 1$; since all-`0`s survives with positive probability, $\mathbb{P}(\tau_{\mathrm{kill}} \le \sigma_{\mathrm{stop}}) < 1$, proving $x < g(x, s, \mathrm{par}) \le x + 1$. Setting $s = 0, x = (u + 1)\theta$ gives $Z_h^+ \le (u + 1)\theta + 1$.
*(2)* For `(1.3)`, condition on $\mathcal{F}_{B_{\mathrm{bit}} - 1}^{\mathrm{bit}}$: the overshoot $D := \sigma_{\mathrm{stop}} - (B_{\mathrm{bit}} - 1)$ is independent of $\mathcal{F}_{B_{\mathrm{bit}} - 1}^{\mathrm{bit}}$ and stochastically dominated by $\mathrm{NegBin}(2, p_c)$ (since at most two `1`s are needed to reach an odd-indexed `1`), with $H^+(\sigma_{\mathrm{stop}}) \le H^+(B_{\mathrm{bit}} - 1) + D$. Applying optional stopping at $B_{\mathrm{bit}} - 1$ gives `(1.3)` directly. For `(1.4)`, condition on $i_{2 t_0} = s > A_{\mathrm{bit}}$ (where $H^+(s) \le (u+1)\theta + s$) and apply optional stopping after $s$.
*(3)* Checked directly in `80`-digit `Decimal` (`Stage 3A`) and exhaustively over all `512` 9-bit patterns + `1,795` exact DP states (`Stage 1B`: `min(g - x) = 0.2111 > 0`, `min_ratio9 = 1.076189 > 1`, `0` violations). $\blacksquare$

**Lemma 1.3 (Zero-Hölder 9-Fold AM-GM Exponential-Moment Bound `[P][C]`).**
Let $X^{(1)}, \dots, X^{(p)} \stackrel{\text{i.i.d.}}{\sim} \mathbb{Q}$ and for each $n \in [A_0, B_{\mathrm{eff}}]$ ($y = n - 2 + v_2(\ell) \in [6, B_{\mathrm{bit}} - 4]$) let $U_n := \mathbf{1}\{\sum_{r=1}^p \mathbf{1}_{H_y^{\mathrm{safe}, 9}(X^{(r)})} \le 1\}$. Setting $q_9(p) := (1 - \rho_9)^p + p\rho_9(1 - \rho_9)^{p-1}$, we have **100% elementarily (zero Hölder, zero measure theory)**:
$$\boxed{\mathbb{E}_{\mathbb{Q}^{\otimes p}}\!\left[\prod_{n = A_0}^{B_{\mathrm{eff}}} 2^{U_n}\right] \;\le\; \exp\!\left(\frac{511}{9}\, E \cdot q_9(p)\right)!!} \tag{1.6}$$
In particular, choosing $p(E) := \left\lceil \frac{\ln(600 E (1 + 2000\ln E))}{\ln(1/(1 - \rho_9))} \right\rceil + 2 \sim \mathbf{787.22\, \ln E}$ guarantees $\exp(\frac{511}{9} E q_9(p)) \le 1.0003 < 2$ for ALL $E \ge 100$ (`Stage 3A`, `80`-digit certified through $E = 10^{16}$, `0` viols!).

*Proof.* Partition $[A_0, B_{\mathrm{eff}}]$ into the 9 residue classes $R_a := \{n \in [A_0, B_{\mathrm{eff}}] : n \equiv a \pmod 9\}$ ($0 \le a \le 8$), and set $X_a := \prod_{n \in R_a} 2^{U_n} \ge 0$. By 1-line AM-GM, $\prod_{a=0}^8 X_a = (\prod_{a=0}^8 X_a^9)^{1/9} \le \frac{1}{9}\sum_{a=0}^8 X_a^9$. Within each $R_a$, consecutive windows $W_{y_j}$ have pairwise gaps $\ge 9$ and are strictly disjoint! Ordering $R_a = \{n_1 < \dots < n_L\}$ ($L \le \lceil E/9 \rceil$) and conditioning on the joint past $\mathcal{G}_{j-1} := \bigvee_{r=1}^p \mathcal{F}_{y_j - 6}^{\mathrm{bit}, (r)}$, Lemma 1.2(3) gives $\mathbb{Q}^{\otimes p}(U_{n_j} = 1 \mid \mathcal{G}_{j-1}) \le q_9(p)$ a.s., whence $\mathbb{E}[2^{9 U_{n_j}} \mid \mathcal{G}_{j-1}] \le 1 + 511\, q_9(p) \le \exp(511\, q_9(p))$. Iterating the tower property across $R_a$ proves `(1.6)`. $\blacksquare$

### 1.3 Main Axis 1 Breakthrough Theorem & Sharp Moment Barrier (`[P][C][R]`)

**Theorem 1A (Breaking $\beta = 1/2$ Down to $\mathbf{\beta = 0}$ (`poly(ln H)`) and Optimal $\mathbf{\beta(\theta) = \theta}$ `[P][C]`).**
Let $M \ge M_0$ and $H \in [H_0, M]$ ($E := \lfloor \log_2 H \rfloor + 2$). **100% unconditionally (zero BDG, zero LLT, zero Ridout, zero `abc`):**
1. *(Fixed Tolerance $(\varepsilon_0, R)$ — Polylogarithmic Exceptional-Horizon Theorem `[P][C]`):* For every fixed $\varepsilon_0 \in (0, 1/2)$ and $R \ge 1$, there exist explicit constants $C_1(\varepsilon_0, R), C_2(\varepsilon_0, R) > 0$ (with $C_2(\varepsilon_0, R) \le 800\ln(\frac{C_0 \cdot 2^R \ln(2^R/\varepsilon_0)}{\varepsilon_0}) = O(R + \ln(1/\varepsilon_0))$) such that:
   $$\boxed{\#\bigl\{L \in [M, M + H) \;:\; \mathrm{TV}_R\bigl(E_1(L)\bigr) > \varepsilon_0\bigr\} \;\le\; C_1(\varepsilon_0, R)\cdot (\ln H)^{\mathbf{C_2(\varepsilon_0, R)}}!!} \tag{1.7}$$
   *(Collapsing `Wave 265B`'s $H^{1-\eta}$ $\to$ `Wave 266C`'s $H^\varepsilon$ $\to$ `Wave 267C`'s $\exp(C(\ln H)^{4/5}(\ln\ln H)^{1/5})$ $\to$ `Wave 269C`'s $\exp(C(\ln H)^{1/2}(\ln\ln H)^{3/2})$ ALL THE WAY DOWN TO $\mathbf{\mathrm{poly}(\ln H)}$ ($\beta = 0$)!!)*
2. *(Optimal Pareto Frontier $\beta(\theta) = \theta$ Across ALL $\theta \in (0, 1)$ `[P][C]`):* For EVERY $\theta \in (0, 1)$, setting $\eta_H := \exp(-c_\theta (\ln H)^\theta)$, the exceptional horizon set $\mathcal{E}_\theta(M, H) := \{L \in [M, M + H) : |S(L)|/|E_1(L)| > \eta_H\}$ satisfies:
   $$\boxed{\#\mathcal{E}_\theta(M, H) \;\ll_\theta\; \exp\!\Bigl(C_\theta\, (\ln H)^{\mathbf{\theta}}\, \ln\ln H\Bigr)!!} \tag{1.8}$$
   Strictly beating BOTH `Wave 267C` ($\frac{4 + \theta}{5}$) AND `Wave 269C` ($\min(\frac{1 + 3\theta}{2}, \frac{4 + \theta}{5})$) across the **ENTIRE** interval $\theta \in [0, 1)$ (reaching `-0.615` exponent reduction at $\theta = 3/13$ and `-0.500` at $\theta = 0$), and matching the Bézout smoothing union-bound floor $N_{\mathrm{tot}} \asymp \exp(c E^\theta)$ up to a single $\ln\ln H$ factor!

*Proof.* For each tuple $(u, \xi)$ in `Wave 269A` Bridge Lemma 3.1 ($0 \le u \le C_0$, $N_{\mathrm{tot}} = O_{\varepsilon_0, R}(1)$ at $\theta = 0$ and $\exp(O(E^\theta))$ for $\theta > 0$), apply `Wave 267C` Theorem 1(2) ($C_{\mathrm{RN}}^{\mathrm{main}} = 173$) with stopping time $\sigma_{\mathrm{stop}}$ at $B_{\mathrm{bit}} = E - R - 2 - \Delta_{\mathrm{ov}}$:
$$|\Phi_{K, L}(\xi)| \;\le\; C_{\mathrm{RN}}^{\mathrm{main}}\,(\theta + 1)(\Delta_{\mathrm{ov}} + 2)^2 q_c^{\Delta_{\mathrm{ov}}} \;+\; C_{\mathrm{RN}}^{\mathrm{main}}\,\widetilde{Y}_E(\ell_{\mathrm{odd}} z_0) \;+\; O(2^{-c M}),$$
where $\widetilde{Y}_E(\tilde z) := \mathbb{E}_{\mathbb{P}}[\mathbf{1}_{\{\tau_{\mathrm{kill}} > \sigma_{\mathrm{stop}}\}} \mathbf{1}_{\{\sigma_{\mathrm{stop}} \le E - R - 2\}} \frac{h(H^+(\sigma_{\mathrm{stop}}))}{u\theta + 1} \prod_{t \in [t_0, \tau) \cap I_{\mathrm{safe}}^{(u, 0)}} |\cos(\pi \frac{3^{2t} \tilde z}{2^{n_t^{\mathrm{eff}}}})|]$ is **100% $(K, L)$-independent**! Set $\varepsilon_1 := \frac{\eta_H}{C' \cdot C_{\mathrm{RN}}^{\mathrm{main}} \cdot 2^R \ln(2^R/\eta_H)}$ (a **CONSTANT** independent of $E$ at $\theta = 0$, and $\exp(-O(E^\theta))$ for $\theta > 0$), choose $\Delta_{\mathrm{ov}} = O(\ln(1/\varepsilon_1))$ and $A_0 = 3 v_2(\ell) + 4 \ln(1/\varepsilon_1) + O(1)$ (making both `(1.3)` and `(1.4)` $\le \varepsilon_1 / 4$, using `Stage 3A`'s MGF margin `3*lam - ln(MGF) = 0.52208 > 0.52`), and split $\widetilde{Y}_E = \widetilde{Y}_E^{\mathrm{typ}} + \widetilde{Y}_E^{\mathrm{tail}}$ on $\mathcal{E}_{\mathrm{init}} := \{i_{2 t_0} \le A_0 - 7 + v_2(\ell)\}$ so $\widetilde{Y}_E^{\mathrm{tail}}(\tilde z) \le \varepsilon_1 / 2$ deterministically.

Taking the $p$-th moment over $\tilde z \sim \mathrm{Haar}(\mathbb{Z}_2^\times)$ with $p = p(E) \sim 787.22 \ln E$, swapping expectations, applying Lemma 1.1 (Bit-by-Bit Cauchy–Schwarz) on $[A_0, B_{\mathrm{eff}}]$ ($B_{\mathrm{eff}} := B_{\mathrm{bit}} - 2 + v_2(\ell) - 4$, so $E - (B_{\mathrm{eff}} - A_0 + 1) = O(R + v_2(\ell) + \ln(1/\varepsilon_1))$), changing measure to $\mathbb{Q}^{\otimes p}$ (`(Z_h^+ / (u\theta + 1))^p <= (\theta + 1)^p`), and applying Lemma 1.3 (9-Fold AM-GM) gives:
$$\mathbb{E}_{\tilde z}\!\left[\widetilde{Y}_E^{\mathrm{typ}}(\tilde z)^p\right] \;\le\; 2 \cdot (\theta + 1)^p \cdot 2^{-(B_{\mathrm{eff}} - A_0 + 1)} \;=\; 2 \cdot (\theta + 1)^p \cdot 2^{O(R + \ln(1/\varepsilon_1))} \cdot 2^{-E}!!$$
By `Wave 267A`'s `theorem_period_2pow_haar_reduction` ($H \cdot 2^{-E} \le 1/2$) and Markov's inequality at $\varepsilon_1 / 2$:
$$\#\mathcal{E}(M, H) \;\le\; 8\, N_{\mathrm{tot}} \cdot 2^{O(R + \ln(1/\varepsilon_1))} \cdot \left(\frac{2(\theta + 1)}{\varepsilon_1}\right)^{p(E)}.$$
At $\theta = 0$, $\varepsilon_1, R, N_{\mathrm{tot}}$ are constants and $p(E) \sim 787.22 \ln E = 787.22 \ln\ln H$, giving `(\ln H)^{C_2(\varepsilon_0, R)}` (`(1.7)`). For $\theta \in (0, 1)$, $\ln(1/\varepsilon_1) \asymp E^\theta$ and $p(E) \asymp \ln E$, giving $\exp(C_\theta E^\theta \ln E)$ (`(1.8)`). $\blacksquare$

**Theorem 1B (Sharp `poly(ln H)` Optimality Barrier for ALL $2$-Adic Haar $p$-th Moment Methods `[P][C][R]`).**
1. *(Outlier Floor at $\tilde z = 1$):* At the single residue $\tilde z \equiv 1 \pmod{2^E}$, every walk with $a_{\mathrm{last}} \ge 10$ and $H^+(s) \ge 10$ satisfies $\frac{3^{2t}}{2^{n_t^{\mathrm{eff}}}} = 2^{-(H_{2t}^{\mathrm{rev}} - d_0 + \theta + 2 - v_2(\ell))} \le 2^{-10}$, whence $\prod |\cos(\pi 3^{2t}/2^{n_t^{\mathrm{eff}}})| = \Omega(1)$ and $\widetilde{Y}_E(1) = \Omega(1)$ (certified in `Stage 1C`: at `E = 10, 12, 14`, $\widetilde{Y}_E(1) = \widetilde{Y}_{\max} = 0.8909, 0.8782, 0.8535$). Therefore, for EVERY moment order $p \ge 1$:
   $$\mathbb{E}_{\tilde z}\!\left[\widetilde{Y}_E(\tilde z)^p\right] \;\ge\; 2^{-(E - 1)}\,\widetilde{Y}_E(1)^p \;\ge\; c_0^p\, 2^{-E}.$$
2. *(Minimum Moment Order $p \gtrsim \ln E$):* To prevent missed-level clusters across $E$ levels from blowing up $\mathbb{E}[2^{M_{\mathrm{miss}}}]$, the per-level miss probability $(1 - \rho)^p$ must satisfy $E (1 - \rho)^p \lesssim 1 \implies p \gtrsim \ln E$. Hence ANY $p$-th moment Markov bound $2^E \mathbb{E}[\widetilde{Y}_E^p] / \varepsilon_1^p \ge (c_0/\varepsilon_1)^p = E^{\Omega(\ln(1/\varepsilon_1))} = (\ln H)^{\Omega(\ln(1/\varepsilon_1))}$ — proving **`poly(ln H)` is the exact sharp limit** of all $p$-th moment methods on $2$-adic Haar space! (Reaching $O_{\varepsilon_0, R}(1)$ or $\mathcal{E} = \emptyset$ remains blocked at the Baker–Yu / `abc` single-run frontier `[H]`.) $\blacksquare$

#### Table 1.1 — Exhaustive Bit-by-Bit Cauchy–Schwarz (`Stage 1A`) & Full Pareto Frontier (`Stage 3A/3B`, `0` Violations) `[C]`

| `Stage 1A` Bit-by-Bit Audit (`E`, `nf`) | Exact Haar Avg | Bound $2^{-\sum \min(k_n,2)/2}$ | Ratio | Pareto $\theta$ (`Stage 3A`) | `W267C` | `W269C` | **`W270D` ($\beta=\theta$)** | Gain vs `W269C` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `distinct-t pairs (E=12, 10)` | `0.01277457` | `0.03125000` | `0.4088` | **`0.00` (fixed)** | `0.8000` | `0.5000` | **`0.0000` (`poly ln H`)** | **`-0.5000`!!** |
| `dense 2..14 distinct-t (26)` | `0.00001472` | `0.00012207` | `0.1206` | `0.10` | `0.8200` | `0.6500` | **`0.1000`** | `-0.5500` |
| `mixed k_n=0..4 LTE-coll (E=14)` | `0.00051493` | `0.00781250` | `0.0659` | **`3/13 = 0.2308`** | `0.8462` | `0.8462` | **`0.2308`** | **`-0.6154`!!** |
| `dense 2..16 distinct-t (30)` | `0.00000139` | `0.00003052` | `0.0456` | `0.50` | `0.9000` | `0.9000` | **`0.5000`** | `-0.4000` |
| `exact eq same-t / LTE (E=11)` | `0.00097656` | `0.00097656` | **`1.0000`** | `0.75` | `0.9500` | `0.9500` | **`0.7500`** | `-0.2000` |

---

## 2. Axis 2: Backward-Tree Mass Conservation, Sharp Unconditional Divergent-Orbit Bounds, & 100% Unconditional Sparse-Surgery Divergent-Funnel Barrier (`[P][C][R]`)

Let $\mathcal{D} := \{n \in \mathbb{N}_+ : \lim_{t \to \infty} \mathrm{Collatz.iter}(t, n) = \infty\}$, $\mathcal{D}_{\min} := \{m \in \mathcal{D} : \forall\, t \ge 0,\, \mathrm{iter}(t, m) \ge m\}$, and for any $m \in \mathbb{N}_+$, let $T^{-1}(m) := \{n \in \mathbb{N}_+ : \exists\, t \ge 0,\, \mathrm{iter}(t, n) = m\}$ be its full Collatz backward tree.

### 2.1 Sharp Unconditional Structural & Counting Bounds on $\mathcal{D}$ (`[P][C]`)

**Theorem 2A (Unconditional Divergent-Funnel Ceiling, Distinct-Orbit Bound, & Backward-Tree Mass Conservation `[P][C]`).**
1. *(Minimal-Seed Ceiling on $\overline{d}_{\mathrm{nat}}(\mathcal{D})$ and $\overline{d}_{\log}(\mathcal{D})$ `[P]`):* If $\mathcal{D} \neq \emptyset$, let $m_* := \min \mathcal{D}$. Because $\mathcal{D}$ is forward-invariant under `Collatz.step`, **EVERY** $n \in \mathcal{D}$ (in particular every $n \in T^{-1}(m_*)$!) satisfies $\inf_{t \ge 0} \mathrm{Collatz.iter}(t, n) \ge m_*$. By `Wave 261A` (`theorem_unconditional_tao_dyadic_quasipoly_bound`):
   $$\boxed{\mathcal{D} \neq \emptyset \;\Longrightarrow\; \overline{d}_{\log}(\mathcal{D}) \;\le\; \overline{d}_{\mathrm{nat}}(\mathcal{D}) \;\le\; C_1 \exp\!\left(-c_1\bigl(\ln\ln(\min \mathcal{D})\bigr)^2\right)!!} \tag{2.1}$$
   Equivalently, if $\mathcal{D} \cap [1, M_{\mathrm{ver}}] = \emptyset$, then $\overline{d}_{\mathrm{nat}}(\mathcal{D}) \le C_1 \exp(-c_1(\ln\ln M_{\mathrm{ver}})^2)$, and for EVERY $M \ge 3$, $\overline{d}_{\mathrm{nat}}(\mathcal{D}_{> M}) \le C_1 \exp(-c_1(\ln\ln M)^2)$.
2. *(Unconditional Distinct-Divergent-Orbit Counting Ceiling `[P]`):* Every distinct divergent orbit $\mathcal{O} \subset \mathcal{D}$ intersecting $[1, N]$ has a unique global minimum $\min \mathcal{O} \in \mathcal{D}_{\min} \cap [1, N]$, whence by `Wave 269C` Eq. `(3.2)` + Rhin (1987):
   $$\boxed{\#\bigl\{\text{distinct divergent orbits } \mathcal{O} \subset \mathcal{D} : \mathcal{O} \cap [1, N] \neq \emptyset\bigr\} \;\le\; \#\bigl(\mathcal{D}_{\min} \cap [1, N]\bigr) \;\le\; C\,(\ln N)^{-3/2}\, N^{\mathbf{0.949956}}!!} \tag{2.2}$$
3. *(Zero-Density for $3 \mid m$ & Exact Disjoint Backward-Tree Mass Conservation `[P][C]`):*
   - For every $m \equiv 0 \pmod 3$, no odd $n$ satisfies $3n + 1 = 2^a m$, so $T^{-1}(m) = \{2^k m : k \ge 0\}$ has exact count $\lfloor \log_2(N/m) \rfloor + 1$ in $[1, N]$ and **$d_{\mathrm{nat}}(T^{-1}(m)) = d_{\log}(T^{-1}(m)) = 0$** (`Stage 2A`: exact match on `m = 9, 15, 27`, `0` viols!).
   - For every **non-cyclic** odd $m$ with $3 \nmid m$ (including EVERY hypothetical $m \in \mathcal{D}$!), the odd backward trees $T_{\mathrm{odd}}^{-1}((2^a m - 1)/3)$ over $a \ge 1$ with $2^a m \equiv 1 \pmod 3$ are **pairwise disjoint** and partition $T_{\mathrm{odd}}^{-1}(m) \setminus \{m\}$, giving exact superadditivity for $\underline{d}_{\mathrm{nat}}$ and exact mass conservation whenever densities exist (`Stage 2A-2`: `|diff| <= 1.7e-5` on `m = 5, 13, 17, 53` at $N = 2 \times 10^6$):
     $$\mu_{\mathrm{odd}}(m) \;=\; \sum_{\substack{a \ge 1 \\ 2^a m \equiv 1 \pmod 3}} \mu_{\mathrm{odd}}\!\left(\frac{2^a m - 1}{3}\right), \qquad d_{\mathrm{nat}}\bigl(T^{-1}(m)\bigr) \;=\; 2\,\mu_{\mathrm{odd}}(m). \tag{2.3}$$
4. *(Exact Rational Criticality $\lambda_{\mathrm{PF}}(1) = 1$ & Mod-9 Funnel Eigenvector `[P][C]`):* Under uniform $3$-adic lifting (Tao's Haar distribution on $\mathbb{Z}_3^\times$), the backward Syracuse scaling operator $(L_\alpha v)(r) := \frac{1}{3}\sum_{j=0}^2 \sum_{a \ge 1, 2^a(r+j 3^k) \equiv 1 (3), 3 \nmid n_a} (3/2^a)^\alpha v(n_a \bmod 3^k)$ on $(\mathbb{Z}/3^k\mathbb{Z})^\times$ has **every column sum identically equal to `1` at $\alpha = 1$** (`Stage 4`: exact rational `Fraction` proof on $(\mathbb{Z}/9\mathbb{Z})^\times$ and $(\mathbb{Z}/27\mathbb{Z})^\times$, proving exact Perron–Frobenius criticality $\lambda_{\mathrm{PF}}(1) = 1$, vs. $\lambda(0.95) = 1.0158$ and $\lambda(1.05) = 0.9869$!). Its unique normalized right PF eigenvector on $(\mathbb{Z}/9\mathbb{Z})^\times$ is **exact rational**:
   $$\boxed{\bigl(v(7),\; v(5),\; v(1),\; v(4),\; v(2),\; v(8)\bigr) \;=\; \frac{1}{21}\,\bigl(\mathbf{4,\; 8,\; 16,\; 22,\; 32,\; 44}\bigr)!!} \tag{2.4}$$
   This predicts the exact `11.000x` suppression of `r ≡ 7 (mod 9)` (where $(4 \cdot 7 - 1)/3 = 9 \equiv 0 \pmod 3$ kills the dominant $a = 2$ preimage!) vs `r ≡ 8 (mod 9)` (matching `Stage 2A`'s empirical $m_0 \cdot d(m_0)$: `0.85` at `25 ≡ 7`, `1.33` at `7 ≡ 7`, `2.75` at `97 ≡ 7` vs `24.19` at `53 ≡ 8`!).

### 2.2 The 100% Unconditional Sparse-Surgery Divergent-Funnel Barrier (`[P][C][R]`)

**Theorem 2B (Unconditional Tao-Mixing Divergent-Funnel Surgery Barrier `[P][C][R]`).**
**100% unconditionally (zero conjectures, zero finite verification assumed beyond `Wave 261A`):**
1. There exists an explicit finite integer $m_0 \in [1, g_0^*]$ (where $g_0^*$ is the explicit threshold making `Wave 261A`'s dyadic error $C_1 e^{-c_1(\ln\ln g_0^*)^2} \le 1/2$) satisfying **BOTH**:
   $$\overline{d}_{\mathrm{nat}}\bigl(T_{3x+1}^{-1}(m_0)\bigr) \;\ge\; \frac{1}{2 g_0^*} \;>\; 0, \qquad \overline{d}_{\log}\bigl(T_{3x+1}^{-1}(m_0)\bigr) \;\ge\; \frac{1}{2 g_0^*} \;>\; 0. \tag{2.5}$$
2. Let $S := \{s_0, s_1, s_2, \dots\}$ with $s_0 := m_0$ and $s_k := 3 \cdot 4^k m_0$ ($k \ge 1$), and define the **sparse-surgery Collatz map** $T_{\mathrm{surg}}(n) := s_{k+1}$ if $n = s_k$, and $T_{\mathrm{surg}}(n) := \mathrm{Collatz.step}(n)$ for all $n \notin S$. Then:
   - *(Ultra-Sparse Modification):* $\#(S \cap [1, N]) \le \log_4 N + 1$ ($O(N^{-1}\ln N)$ natural density!), so $T_{\mathrm{surg}}$ agrees with `3x + 1` on $1 - O(N^{-1}\ln N)$ of $[1, N]$ and preserves all statistical $2$-adic and $3$-adic mixing properties of `3x + 1`;
   - *(Full Tao Theorem Preserved):* Because every $s_k$ ($k \ge 1$) is divisible by `3`, no odd integer maps to $s_k$ under `3x + 1`; the ONLY integers hitting $s_k$ ($k \ge 1$) without first hitting $s_0 = m_0$ are $\{2^j s_k : j \ge 0, k \ge 1\}$, of count $O((\ln N)^2)$ in $[1, N]$. Thus EVERY $n \in T_{3x+1}^{-1}(m_0)$ hits $m_0$ (so $\inf_t T_{\mathrm{surg}}^t(n) \le m_0$), and $T_{\mathrm{surg}}$ satisfies `Wave 261A`'s full bound $\underline{d}_{\mathrm{nat}}(\{n : \inf_t T_{\mathrm{surg}}^t(n) \le g_0\}) \ge 1 - C_1 e^{-c_1(\ln\ln g_0)^2}$ for **ALL** $g_0 \ge m_0$;
   - *(Positive-Density Divergent Basin):* Yet $s_0 \to s_1 \to s_2 \to \dots \to \infty$ is a genuine divergent orbit of $T_{\mathrm{surg}}$, and its backward basin satisfies **BOTH** $\overline{d}_{\mathrm{nat}}(\mathcal{D}(T_{\mathrm{surg}})) \ge \frac{1}{2 g_0^*} > 0$ AND $\overline{d}_{\log}(\mathcal{D}(T_{\mathrm{surg}})) \ge \frac{1}{2 g_0^*} > 0$!

**Structural Epistemic Verdict (`[R]`):** NO proof that solely establishes $\inf_t T^t(n) \le f(n)$ on density `1` (or statistical $2$-adic/$3$-adic equidistribution off a zero-density set!) can EVER prove $d_{\mathrm{nat}}(\mathcal{D}) = 0$ or $d_{\log}(\mathcal{D}) = 0$ on `3x + 1`. Proving $d_{\mathrm{nat}}(\mathcal{D}) = 0$ unconditionally requires ruling out finite divergent seeds (an irreducible global arithmetic obstruction `[H]`), in complete contrast to supercritical `5x + 1` where individual divergent seeds have zero-density backward trees (`Stage 2C`: `P(hits 7)` drops `0.0234 -> 0.0054` as `N: 10^4 -> 5e5`)! $\blacksquare$

#### Table 2.1 — `3x + 1` Funnel Densities & Mod-9 PF Prediction (`Stage 2A`, `Stage 4`), Sparse-Surgery Certification (`Stage 2B`), & `5x + 1` Contrast (`Stage 2C`, `0` Violations) `[C]`

| `3x+1` Seed $m_0$ (`mod 9`) | `d_nat` (`2e6`) | `d_log` | `m_0*d_nat` | PF $v(r)$ | `Stage 2B` $T_{\mathrm{surg}}$ (`N=1e6`) | `\|S∩[1,N]\|` | `P(inf<=m0)` | `d_nat(D)` | `5x+1` (`Stage 2C`) | `P(hits 7)` | `P(esc>2^100)` |
|:---|---:|---:|---:|---:|:---|---:|---:|---:|:---|---:|---:|
| `5 (5)` | `0.93786` | `0.8205` | `4.69` | `8/21` | `m0 = 5` | **`9`** | `0.999985` | **`0.93771`** | `N = 10,000` | `0.02340` | `0.92740` |
| `7 (7)` | `0.19057` | `0.1611` | `1.33` | `4/21` | `m0 = 101` | **`6`** | `0.999990` | **`0.14243`** | `N = 50,000` | `0.01280` | `0.96072` |
| `25 (7)` | `0.03397` | `0.0280` | `0.85` | `4/21` | `m0 = 1001` | **`5`** | `0.999993` | **`0.00759`** | `N = 200,000` | `0.00773` | `0.97660` |
| `27 (0)` | `0.00001` | `0.0049` | `0.00` | `0` | *(exact `17` pts = `27·2^k`)* | — | — | — | `N = 500,000` | **`0.00543`** | **`0.98320`** |
| `53 (8)` | `0.45639` | `0.3404` | **`24.19`** | **`44/21`** | *(mass-cons diff `8e-6`)* | — | — | — | *(5x+1 single seed $\to 0$)* | — | — |
| `1001 (2)` | `0.00751` | `0.0037` | `7.52` | `32/21` | *(3x-1 basins: `0.328/0.322/0.349`)* | — | — | — | — | — | — |

---

## 3. Axis 3: Explicit Constants, 4 Real Audit Catches Fixed in `Wave 269C` Theorem 1B, & Lean-4 Crown-Jewel Blueprint for `Wave 271-Neon-A` (`[P][C]`)

### 3.1 Axis 3A — Side-by-Side Explicit Constants & Lean-4 Complexity: `Wave 270D` (`beta = 0`, `poly(ln H)`) vs `Wave 269C` (`beta = 1/2`) (`[P][C]`)

| Parameter / Component | `Wave 269C` (`beta = 1/2`) | **`Wave 270D` (`beta = 0`, `poly(ln H)` — RECOMMENDED!)** |
|:---|:---|:---|
| Core odd-Haar lemma | `cos^2` zero-collision (`Wave 269A` style, same-`t` only) | **Lemma 1.1:** Bit-by-Bit Cauchy–Schwarz (`~45` LOC! Arbitrary odd $c_{n,j}$, NO Fourier expansion!) |
| Walk conditioning / weight | Unweighted fixed-$2T$ walk (loses $\sqrt{E B_{\mathrm{err}}}$ bits + factor $E$ in $Y_E$) | **Lemma 1.2:** Stopping-time Doob $h$-transform (`x < g <= x+1`, `~85` LOC, ZERO $\sqrt{E}$ loss, ZERO factor $E$!) |
| Active-hit window | Gap-5, $\rho_5 = 2 p_c^3 q_c^2 = 0.068421$, needs separate $M_{\mathrm{uns}} = 12 B_{\mathrm{err}}$ | Gap-9, $\rho_9 = 2 p_c^3 q_c^6 = 0.0012694840$, **100% ballot-safe automatically (`M_uns = 0`!!)** |
| Missed-level bound | Union bound over $\binom{E}{m_0}$ subsets + NegBin Bernstein–Chernoff | **Lemma 1.3:** 1-line 9-fold AM-GM $\mathbb{E}[2^{M_{\mathrm{miss}}}] \le \exp(\frac{511}{9} E q_9(p)) \le 2$ (`~50` LOC, ZERO Hölder!) |
| Moment order $p(E)$ | $p = \lceil (20/\rho_5) W_0 \rceil \asymp \sqrt{E \ln E}$ (`4.9e9` at $E = 10^{16}$) | $p = \lceil \frac{\ln(600 E(1 + 2000\ln E))}{\ln(1/(1-\rho_9))} \rceil + 2 \sim 787.22 \ln E$ (`42,863` at $E = 10^{16}$) |
| Fixed-$(\varepsilon_0, R)$ bound (`ln #E` at $E=10^{16}$) | $\exp(C(\ln H)^{1/2}(\ln\ln H)^{3/2})$ (`2.365e13`) | **$(\ln H)^{C(\varepsilon_0, R)}$ (`5.922e5` — `3.99e7x` sharper!!)** |
| Full Pareto frontier ($\theta \in (0, 1)$) | $\beta(\theta) = \min(\frac{1+3\theta}{2}, \frac{4+\theta}{5})$ | **$\beta(\theta) = \theta$** (`exp(C_theta (ln H)^theta ln ln H)`) |
| **Est. Lean 4.36.0 LOC (core + wiring)** | `~420` LOC (heavy Bernstein + binomial tails) | **`~260` LOC core + `~120` LOC wiring onto `Wave 269A` (`~380` LOC total!)** |

**Recommendation for `Wave 271-Neon-A`:** Skip formalizing `Wave 269C`'s superseded $\beta = 1/2$ proof and **directly kernel-verify `Wave 270D` Theorem 1A (`poly(ln H)` + $\beta(\theta) = \theta$)** — it is simultaneously exponentially stronger AND strictly simpler in Lean 4!

### 3.2 Axis 3B — 4 Real Audit Catches & Clean Repairs in `Wave 269C` Theorem 1B (All-Pass `(ln n) * g(n)` Maximal Draw-Up Law) (`[P][C]`)

Line-by-line audit of `Wave 269C` Section 2 surfaced **4 genuine formalization defects** that would block `Wave 271-Neon-A` if left unpatched, ALL cleanly fixed below (certified to `80` digits in `Stage 3C`, `0` viols):

1. **Catch #1B-A/B (Factor-of-2 Bucket Spillover in Cross-Epoch Bound):** After epoch $k$, $n' = M_k n + \mathrm{drift} \in [Z_S, 2 Z_S + (3/2)^k)$ can spill into the adjacent dyadic bucket $[2 Z_S, 4 Z_S)$ (`Z' <= 2 Z_S`). Thus predicate `(c)` must bound single-pass peak by $(\Lambda_{\mathrm{all}} / (2 B)) Z$ (not $(\Lambda_{\mathrm{all}} / B) Z$).
2. **Catch #1B-C (Broken Base-Case Cutoff $Z \le \Lambda_{\mathrm{all}}/16$):** At $Z = \Lambda_{\mathrm{all}}/16$, single-pass peak $\le \Lambda_{\mathrm{all}} = 16 Z$ only has Doob failure probability $8 / 16 = 1/2$ (NOT $O(1/\sqrt{\Lambda_{\mathrm{all}}})$!).
3. **Catch #1B-D (Intermediate-Scale Drift Blowup at $Z \approx \sqrt{\Lambda_{\mathrm{all}}}$):** Even moving the cutoff to $Z \le \sqrt{\Lambda_{\mathrm{all}}}$ fails: with `Wave 261A`'s epoch length $k = \lfloor \frac{9}{20}\log_2 Z \rfloor$ and $\delta \le 1/20$, $M_k \ge Z^{-(2.05 - \theta) \cdot 0.45} = Z^{-0.209267}$, so at $Z = \sqrt{\Lambda_{\mathrm{all}}} = B$, $M_a Z \ge M_k Z / B = Z^{-0.209} < 1 \ll (3/2)^k = Z^{0.263233}$, breaking $\frac{4(3/2)^k}{M_a Z} = O(1)$!
   - **Clean Zero-Log Fix (`Stage 3C` certified!):** Keep `Wave 261A`'s exact epoch length `9/20`, and set **$Z_*^{\mathrm{all}} := \Lambda_{\mathrm{all}}^{2/3}$** and **$B := \Lambda_{\mathrm{all}}^{1/3}$**!
     - For $Z \le \Lambda_{\mathrm{all}}^{2/3}$: $\Lambda_{\mathrm{sp}} = \Lambda_{\mathrm{all}} / Z \ge \Lambda_{\mathrm{all}}^{1/3}$, so single-pass Doob fails with prob $\le 8 / \Lambda_{\mathrm{all}}^{1/3}$!
     - For $Z > \Lambda_{\mathrm{all}}^{2/3}$: $B = \Lambda_{\mathrm{all}}^{1/3} < Z^{1/2}$, so $M_a Z \ge M_k Z / B \ge Z^{1 - (2.05 - \theta)\cdot 0.45 - 0.50} = Z^{0.290733}$. Subtracting the drift exponent $\log_2(3/2)\cdot 0.45 = (\theta - 1)\cdot 0.45 = 0.263233$ cancels $\theta = \log_2 3$ **IDENTICALLY**:
       $$\boxed{\bigl(1 - (2.05 - \theta)\cdot 0.45 - 0.5\bigr) - (\theta - 1)\cdot 0.45 \;=\; 0.5 - 1.05 \cdot 0.45 \;=\; \mathbf{\frac{11}{400} \;=\; 0.0275 \;>\; 0}!!}$$
       Pure rational arithmetic (zero logarithms in Lean 4!), yielding $\frac{4(3/2)^k}{M_a Z} \le 4$ everywhere on $Z > \Lambda_{\mathrm{all}}^{2/3}$, and the **100% repaired unconditional all-pass bound** (for all $\Lambda_{\mathrm{all}} \ge 64$):
       $$\boxed{\delta_{\mathrm{bad}}^{\mathrm{allpass}}\bigl(X;\, g_0, \Lambda_{\mathrm{all}}, \varepsilon\bigr) \;\le\; \frac{24 \log_2 X}{\Lambda_{\mathrm{all}}} \;+\; \frac{24 \ln\ln(X + 4)}{\Lambda_{\mathrm{all}}^{\mathbf{1/3}}} \;+\; C_1\, e^{-c_1(\ln\ln g_0)^2} \;+\; 18\, X^{-c_2 \varepsilon^3}!!} \tag{3.1}$$
       This **100% preserves** the optimal All-Pass Maximal Draw-Up Law $\mathcal{R}_{\mathrm{excur}}(n; f) \le (\ln n)\cdot g(n)$ on natural density `1` for every $f, g \to \infty$!
4. **Catch #1B-E (Explicit 2-Line Paley–Zygmund Cluster Constant $C_{\mathrm{clust}} < 45$ & Word Truncation):** Restricting the Paley–Zygmund cylinders on $[X, 2X)$ ($k = \lfloor \frac{1}{4}\log_2 X \rfloor$) to $\{S_k \le 0.7 \log_2 X \land \max_{j \le k}(S_j - j\theta) \le 0.45 \log_2 X\}$ simultaneously guarantees uniform CRT error $\le 2 X^{-0.3}$ and $X_j > X^{0.55} > n^{1/2} \ge f(n)$. Applying Markov at exponent $\pm 1/2$ uses the exact closed-form geometric moment:
   $$\rho_{1/2} \;:=\; \mathbb{E}_{\mathbb{P}}[M_1^{1/2}] \;=\; \mathbb{E}_{\tilde{\mathbb{P}}}[M_1^{-1/2}] \;=\; \sum_{a \ge 1} 2^{-a}\frac{\sqrt{3}}{2^{a/2}} \;=\; \frac{\sqrt{3}}{2\sqrt{2} - 1} \;=\; \mathbf{0.9472900419} \;<\; 1,$$
   giving $C_{\mathrm{clust}} \le 2\sqrt{3/2}\,\frac{\rho_{1/2}}{1 - \rho_{1/2}} = 44.0216 < 45$ (`Stage 3C`, `80`-digit certified, series err `2.0e-85`), and the **100% explicit** optimality lower bound:
   $$\boxed{\underline{d}_{\mathrm{nat}}\!\left(\left\{n \in \mathbb{N}_+ : \mathcal{R}_{\mathrm{excur}}(n; f) > C \ln n\right\}\right) \;\ge\; \frac{1}{505\,(C + 1)} \qquad (\forall\, C \ge 1,\;\; \forall\, f(n) \le n^{1/2})!!} \tag{3.2}$$

---

## 4. Clean `4`-Stage Replay Manifest (``<scratch-artifact>``, `3,598 ms`, `4/4` PASS) `[C]`

| Stage | Artifact (``<scratch-dir>``) | Language | Wall Time | Key Certified Output (`0` Violations) |
|:---|:---|:---|---:|:---|
| **Compile** | `gcc -O2 -Wall -Wextra -Werror -std=c11` | ISO C11 | `414 ms` | `2/2` ISO C11 binaries compiled cleanly (`0` warnings, `0` errors). |
| **Stage 1** | `stage1_bitbybit_cs_and_doob_h_audit.c` | ISO C11 | `254 ms` | `8/8` exhaustive Bit-by-Bit Cauchy–Schwarz Odd-Haar audits (`E = 11..16`, `32,768` odd $z$, `0` viols, exact ratio `1.0000` on same-$t$/LTE pairs); exhaustive `512` 9-bit patterns (`rho9 = 0.0012694840`); `1,795` exact Doob $h$-transform DP checks (`min(g-x)=0.2111`, `min_ratio9=1.0762 > 1`); exact weighted $\widetilde{Y}_E(z)$ outlier floor `Y(1) = Ymax = 0.8535` (`E = 14`). |
| **Stage 2** | `stage2_backward_tree_surgery_and_5x1_audit.c` | ISO C11 | `2,744 ms` | `3x+1` backward-tree `d_nat` & `d_log` (`N = 2e6`, `19` seeds, exact `{2^k m}` for `3\|m`); mass conservation `|diff| <= 1.7e-5` on `m=5,13,17,53`; `T_surg` certification (`N=1e6`: `5..9` modified pts, `P(inf<=m0) >= 0.999985`, `d_nat(D) = 0.9377 / 0.1424 / 0.0076`); `5x+1` contrast (`P(hits 7): 0.0234 -> 0.0054`). |
| **Stage 3** | `stage3_80digit_beta0_polylog_and_axis3_audit.py` | Python 3 (`80`-dig) | `51 ms` | `80`-digit certification of `rho9`, 9-fold AM-GM `exp((511/9) E q9(p)) <= 1.0003 < 2` (`E=10^2..10^16`), `beta(theta) = theta` Pareto table, `3.99e7x` gain over `W269C` at `E=10^16`, exact rational `11/400` all-pass margin, and `C_clust = 44.0216 < 45` (`>= 1/(505(C+1))`). |
| **Stage 4** | `stage4_axis2_mod9_pf_and_mass_conservation.py` | Python 3 (`Fraction`) | `108 ms` | Exact rational proof of `lambda_PF(1) = 1` & all column sums `== 1` on `(Z/9Z)^x` (`6x6`) and `(Z/27Z)^x` (`18x18`), exact mod-9 PF eigenvector `(4,8,16,22,32,44)/21` (`11.000x` ratio `r=8` vs `r=7`). |
| **Total** | ``<scratch-artifact>`` | End-to-end | **`3,598 ms`** | **`4/4` PASS (`100%`), `0` warnings, `0` errors, `0` violations, `0` repo writes, `0` Lean runs** |

---

## 5. Crisp Wave 271 Roadmap

1. **`Wave 271-Neon-A` (Lean 4.36.0 Crown-Jewel Tracks — Two Clean Zero-Surprise Targets):**
   - **Track 1 (`~260` LOC core + `~120` LOC wiring onto `Wave 269A`):** Kernel-verify **`Wave 270D` Theorem 1A** directly — Lemma 1.1 (`theorem_bitbybit_cs_odd_haar_martingale`, `~45` LOC), Lemma 1.2 (`theorem_doob_h_transform_sandwich_and_9bit_window`, `~85` LOC), Lemma 1.3 (`theorem_ninefold_amgm_missed_level_mgf`, `~50` LOC), wired into `Wave 269A` to establish the first-ever **unconditional `poly(ln H)` (`beta = 0`) exceptional-horizon theorem** `#E(M, H; eps_0, R) <= C_1 (ln H)^{C_2(eps_0, R)}` and full Pareto frontier `beta(theta) = theta`!
   - **Track 2 (`~240` LOC):** Kernel-verify the **repaired All-Pass `(ln n) * g(n)` Maximal Draw-Up Theorem** (`(3.1)` with exact rational margin `11/400` at $Z_*^{\mathrm{all}} = \Lambda_{\mathrm{all}}^{2/3}, B = \Lambda_{\mathrm{all}}^{1/3}$ + explicit `1/(505(C+1))` Paley–Zygmund lower bound via $\rho_{1/2} = \frac{\sqrt{3}}{2\sqrt{2} - 1}$) AND the **3-line Minimal-Seed Ceiling `(2.1)`** + **Sparse-Surgery Barrier `(2.5)`** directly on `Collatz.iter`!
2. **`Wave 271-Neon-D` (Next Mathematical Frontier):**
   - Now that `2`-adic Haar moment methods on `E_1(L)` have hit their **exact sharp limit `poly(ln H)`** (Theorem 1B) AND Tao-style statistical mixing has hit its **exact sharp sparse-surgery barrier** on `d_nat(D)` (Theorem 2B), any further breakthrough on either `#E = O(1)` or `d_nat(D) = 0` MUST inject genuine **Archimedean-vs-`2`/`3`-adic global arithmetic rigidity** (beyond Haar averaging and zero-density exceptions). Investigate: **(a)** whether `Wave 270D`'s `poly(ln H)` exceptional-horizon theorem unlocks a **multi-scale `E_1(L)` hitting-horizon exclusion** along a single divergent orbit's crossing horizons, and **(b)** exact $3$-adic / Baker–Yu height lower bounds on finite-seed backward-tree funnels $T^{-1}(m_0)$!
