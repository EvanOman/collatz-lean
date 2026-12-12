# Wave 41A: Resonant Twisted Conservation, Unconditional Cutoff Unboundedness, Uniform Divergent-Ray Resonance, One-Sided Resonant Target, and Phase-Free Fejér Energy

**Module:** `Collatz/Wave41/ResonantTwistedConservationAndFejerEnergy.lean` (7,506 lines, 45 public theorems)  
**Verification script:** `scripts/wave41_41a.py` (223 lines, exact and high-precision numerical verification, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave41/ResonantTwistedConservationAndFejerEnergy.lean` — `4m24.80s` (`261.43s` user, `3.56s` sys), `7.62 GiB` peak RSS (`7,990,072 KB`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, all 45 public theorems strictly within `[propext, Classical.choice, Quot.sound]`.

`Collatz.Conjecture` remains **open**. Every theorem in this wave is an unconditional structural barrier, uniform resonance law, or global no-divergence equivalence anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`).

---

## Executive Summary

Building directly on Wave 40A's complex-frequency conservation law family at $s_\ell = 1 - i\tau_\ell$ ($\tau_\ell = 2\pi\ell/\log 2$, $\omega_\ell = 3^{-i\tau_\ell}$),
$$C_3(\ell) = S_\ell + \widehat{\mu}(\ell), \qquad S_\ell := \operatorname{twistedTotalDefectLim}(\ell), \qquad W_\ell := \operatorname{twistedHarmonicDefectLim}(\ell) = I_0(\ell) - \widehat{\mu}(\ell),$$
and on the repository's verified effective two-logarithm irrationality measure (`EffectiveLinearFormsAndPade.two_log_power_bound_nine`), Wave 41A establishes three global theorems that simultaneously seal naive high-frequency decay attacks and construct two genuinely new global no-divergence criteria directly on frozen `Collatz.iter`:

1. **Pillar 1 — Exact Geometric Boundary Decay vs. Unconditional Unboundedness of $C_3(\ell)$ and $W_\ell$:**
   - Defines the exact geometric boundary `geometricBoundary ℓ` ($B_3(0) = \frac{1}{2}\log\frac{4}{3}$, $B_3(\ell) = (\omega_\ell - 1)/(2i\tau_\ell)$ for $\ell \ne 0$), proves the zero-oscillation identity $\omega_\ell^n (2 \cdot 3^n)^{i\tau_\ell} = 1$ (`geometricBoundary_zero_oscillation`), and proves $O(1/|\ell|)$ decay $\|B_3(\ell)\| \le 1/|\tau_\ell|$ (`geometricBoundary_norm_le`, `geometricBoundary_tendsto_zero`).
   - Proves the elementary Euler–Maclaurin factorization $C_3(\ell) = (1 - \omega_\ell)\, Z_{\rho_1}(\ell)$ for every $\ell \ne 0$ (`twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1`) together with the sharp logarithmic bound $\|Z_{\rho_1}(\ell)\| \le 33 \log(2 + |\ell|)$ (`norm_zetaRho1Lim_le`) and $\|C_3(\ell)\| \le 66\pi\,\|\ell\log_2 3\|_{\mathbb{R}/\mathbb{Z}}\log(2 + |\ell|)$ (`norm_twistedCutoffConst_le`).
   - Proves **unconditionally** that $C_3(\ell)$ does **not** decay as $|\ell| \to \infty$: its Cesàro mean converges to $1 \ne 0$ (`twistedCutoffConst_cesaroMean_tendsto_one`):
     $$\lim_{L \to \infty} \frac{1}{2L+1}\sum_{|\ell| \le L} C_3(\ell) = 1.$$
   - Using the nonnegative prime-product trigonometric polynomial $P_{\mathcal{P}}(\ell) := \prod_{p \in \mathcal{P}} (1 + \cos(\tau_\ell \log p))$ over finite sets $\mathcal{P}$ of primes $p > 3$ (`primeProductPoly_nonneg`, `primeProductPoly_cesaroMean_tendsto_one`), proves **unconditionally** that BOTH $C_3(\ell)$ and $W_\ell$ are **unbounded**:
     $$\neg \operatorname{BddAbove}\bigl(\operatorname{range}(\ell \mapsto \|C_3(\ell)\|)\bigr), \qquad \neg \operatorname{BddAbove}\bigl(\operatorname{range}(\ell \mapsto \|W_\ell\|)\bigr)$$
     (`twistedCutoffConst_not_bddAbove`, `twistedHarmonicDefectLim_not_bddAbove`), including under the assumption that every Collatz orbit is bounded.

2. **Pillar 2 — Uniform Twisted Resonance Across ALL $\ell \in \mathbb{Z}$ on Any Divergent Component:**
   - For any divergent component $B \in \mathrm{DivComp}$ with representative $r \in B$ and forward ray $r_t = U^t r$, defines the signed phase coordinate `compPhase r z : ℤ` ($t = j_z - k_z$ where $U^{k_z} z = U^{j_z} r$) and the absolutely convergent unit-circle Laurent amplitude
     $$A_B(r, w) := \sum_{m=0}^{\infty} \sum_{\substack{z < 3^{m+1} \\ z \in B}} g_m(z)\, R_\infty(z)\, w^{m + 1 - \operatorname{compPhase}(r, z)}.$$
   - Proves $A_B(r, 1) = F_B > 0$ (`compAmplitude_one_eq_divFlux`) and the exact component Fourier factorization $\widehat{\mu}_B(\ell) = Q(r)^{i\tau_\ell} A_B(r, \omega_\ell)$ (`compFourierCoeff_eq_dyadicPhase_mul_compAmplitude`), with $\widehat{\mu}(\ell) = \sum'_B \widehat{\mu}_B(\ell)$ (`atomicFourierCoeff_eq_tsum_compFourierCoeff`).
   - Proves the exact Test-20 phase-slice difference identity linking $A_B(r, w)$ directly to Wave 36A/38A's phase-slice masses $P_B(t)$ (`phaseMass_diff_eq_tsum_source`, `compAmplitude_eq_tsum_phaseMass_diff`):
     $$\sum_{j \in \mathbb{Z}} |P_B(-j-1) - P_B(-j)| < \infty, \qquad A_B(r, w) = \sum_{j \in \mathbb{Z}} \bigl(P_B(-j-1) - P_B(-j)\bigr)\, w^j.$$
   - Proves **uniform twisted resonance across ALL $\ell \in \mathbb{Z}$** (`divergent_ray_uniform_twisted_resonance`):
     $$\lim_{t \to \infty} \sup_{\ell \in \mathbb{Z}} \left\|\omega_\ell^{-t}\, R_\infty(r_t)\,\frac{H_\ell(r_t)}{r_t} - A_B(r, \omega_\ell)\right\| = 0.$$

3. **Pillar 3 — One-Sided Resonant Target ($\liminf_{\ell \in R} \operatorname{Re}(S_\ell) = -F$) and Phase-Free Fejér Energy ($E_L \to 0 \iff$ Bounded Orbits):**
   - Defines the resonant frequency set
     $$R := \left\{\ell \in \mathbb{Z} \;\middle|\; 2 \le \ell \;\wedge\; \|\ell \log_2 3\|_{\mathbb{R}/\mathbb{Z}} < \frac{1}{(\log(2 + \ell))^2}\right\}$$
     and filter `resonantFilter = atTop ⊓ principal R` (`resonantFilter_neBot`), and proves `twistedCutoffConst ℓ → 0` along $R$ (`twistedCutoffConst_tendsto_zero_along_resonant`).
   - Proves the uniform $\omega_\ell \to 1$ coupling between $\widehat{\mu}(\ell)$ and the untwisted flux sum $G(\ell) := \sum'_B F_B Q(r_B)^{i\tau_\ell}$ (`atomicFourierCoeff_sub_unTwisted_le_eps`) and, via simultaneous Dirichlet approximation, obtains the exact resonant extremal laws (`resonant_twisted_defect_limsup_and_liminf`):
     $$\limsup_{\ell \in R} \|S_\ell\| = F, \qquad \liminf_{\ell \in R} \operatorname{Re}(S_\ell) = -F \qquad \left(F := \sum_{B \in \mathrm{DivComp}} F_B\right),$$
     yielding the **purely one-sided no-divergence criterion** directly on frozen `Collatz.iter` (`all_orbits_bounded_iff_resonant_liminf_re_nonneg`):
     $$\bigl(\forall n > 0,\ \operatorname{BddAbove}(\operatorname{range}(k \mapsto \operatorname{Collatz.iter}\, k\, n))\bigr) \iff 0 \le \liminf_{\ell \in R} \operatorname{Re}(S_\ell).$$
   - Defines the **phase-free Fejér-weighted mean-square energy** with $M(L) := \max(1, \lfloor L^{1/10} \rfloor)$:
     $$E_L := \frac{1}{L}\sum_{|\ell| < L} \left(1 - \frac{|\ell|}{L}\right) K_{M(L)}(\ell \log_2 3)\, \|S_\ell\|^2, \qquad W_L := \frac{1}{L}\sum_{|\ell| < L} \left(1 - \frac{|\ell|}{L}\right) K_{M(L)}(\ell \log_2 3).$$
   - Converting `EffectiveLinearFormsAndPade.two_log_power_bound_nine` into $\|\, j \log_2 3\,\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{\log(4/3)}{\log 2}\, |j|^{-9}$ for every $j \in \mathbb{Z} \setminus \{0\}$ (`distToInt_mul_log2_three_ge_pow_nine`), proves $1 \le W_L \le 1 + O(L^{-1/10}) \to 1$ (`fejerWeightSum_tendsto_one`), proves the exact asymptotic sandwich (`fejerEnergy_bounds`):
     $$\sum_{B \in \mathrm{DivComp}} F_B^2 \le \liminf_{L \to \infty} E_L \le \limsup_{L \to \infty} E_L \le \left(\sum_{B \in \mathrm{DivComp}} F_B\right)^2,$$
     and deduces the **phase-free no-divergence equivalence** directly on frozen `Collatz.iter` (`all_orbits_bounded_iff_fejerEnergy_tendsto_zero`):
     $$\bigl(\forall n > 0,\ \operatorname{BddAbove}(\operatorname{range}(k \mapsto \operatorname{Collatz.iter}\, k\, n))\bigr) \iff \lim_{L \to \infty} E_L = 0.$$

---

## Pillar-by-Pillar Catalog of Verified Theorems

### Section 0 — Distance to Nearest Integer & Fejér Kernel Infrastructure

| Theorem | Mathematical Content |
|---|---|
| `distToInt_nonneg`, `distToInt_le_half`, `distToInt_le_abs_sub_int`, `distToInt_add_int`, `distToInt_neg` | Core properties of $\|x\|_{\mathbb{R}/\mathbb{Z}} = |x - \operatorname{round}(x)|$. |
| `fejerKernel_nonneg`, `fejerKernel_zero_phase`, `fejerKernel_le_order` | Nonnegativity, $K_M(0) = M$, and uniform bound $K_M(\theta) \le M$ for $M \ge 1$. |
| `fejerKernel_eq_sum` | Exact trigonometric expansion $K_M(\theta) = \sum_{|j| < M} (1 - |j|/M) e^{2\pi i j \theta}$. |
| `fejerKernel_mul_norm_sub_one_sq_le` | Exact algebraic cancellation $K_M(\theta)\|1 - e^{2\pi i \theta}\|^2 \le 4/M$ for all $\theta \in \mathbb{R}$, $M \ge 1$. |
| `fejerKernel_le_inv_dist_sq` | Off-resonance decay $K_M(\theta) \le 1/(4 M \|\theta\|_{\mathbb{R}/\mathbb{Z}}^2)$ for $\|\theta\|_{\mathbb{R}/\mathbb{Z}} > 0$. |

### Pillar 1 — Exact Geometric Boundary vs. Unconditional Unboundedness

| Theorem | Mathematical Content |
|---|---|
| `geometricBoundary_zero`, `geometricBoundary_zero_oscillation` | $B_3(0) = \frac{1}{2}\log\frac{4}{3}$ and $\omega_\ell^n (2 \cdot 3^n)^{i\tau_\ell} = 1$ for all $\ell \in \mathbb{Z}$, $n \in \mathbb{N}$. |
| `geometricBoundary_norm_le`, `geometricBoundary_tendsto_zero` | $\|B_3(\ell)\| \le 1/|\tau_\ell|$ for $\ell \ne 0$ and $\lim_{\ell \to \infty} B_3(\ell) = 0$. |
| `twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1` | Elementary Euler–Maclaurin factorization $C_3(\ell) = (1 - \omega_\ell) Z_{\rho_1}(\ell)$ for $\ell \ne 0$. |
| `norm_zetaRho1Lim_le`, `norm_twistedCutoffConst_le` | $\|Z_{\rho_1}(\ell)\| \le 33\log(2 + |\ell|)$ and $\|C_3(\ell)\| \le 66\pi \|\ell\log_2 3\|_{\mathbb{R}/\mathbb{Z}} \log(2 + |\ell|)$ for $\ell \ne 0$. |
| `twistedCutoffConst_cesaroMean_tendsto_one` | Unconditional Cesàro mean $\frac{1}{2L+1}\sum_{|\ell| \le L} C_3(\ell) \to 1$ ($\ne 0$). |
| `primeProductPoly_nonneg`, `primeProductPoly_le_two_pow`, `primeProductPoly_cesaroMean_tendsto_one` | Nonnegativity, bound $\le 2^{|\mathcal{P}|}$, and Cesàro mean $\to 1$ of $P_{\mathcal{P}}(\ell)$ for finite prime sets $\mathcal{P} \subset \{p > 3\}$. |
| `twistedCutoffConst_not_bddAbove` | Unconditional unboundedness $\neg \operatorname{BddAbove}(\operatorname{range}(\ell \mapsto \|C_3(\ell)\|))$ via $\prod_{p \in \mathcal{P}}(1 + 1/(2p)) \to \infty$. |
| `twistedHarmonicDefectLim_not_bddAbove` | Unconditional unboundedness of both $I_0(\ell)$ and $W_\ell = \operatorname{twistedHarmonicDefectLim}(\ell)$ via phase-shifted $\omega_\ell P_{\mathcal{P}}(\ell)$ and total-variation boundedness of $\widehat{\mu}(\ell)$. |

### Pillar 2 — Uniform Twisted Resonance Across ALL $\ell \in \mathbb{Z}$

| Theorem | Mathematical Content |
|---|---|
| `inDivComp_iff_exists_phase`, `inPhaseSliceZ_compPhase_of_inDivComp`, `compPhase_eq_of_inPhaseSliceZ`, `compPhase_syrOdd` | Existence, uniqueness, and forward shift $\operatorname{compPhase}(r, U^k z) = \operatorname{compPhase}(r, z) + k$ of the relative phase coordinate. |
| `compAmplitude_abs_summable`, `compAmplitude_one_eq_divFlux` | Row-by-row `sourceL1Norm` domination of $A_B(r, w)$ for $\|w\| = 1$ and exact evaluation $A_B(r, 1) = F_B > 0$. |
| `compFourierCoeff_eq_dyadicPhase_mul_compAmplitude`, `atomicFourierCoeff_eq_tsum_compFourierCoeff` | Exact factorization $\widehat{\mu}_B(\ell) = Q(r)^{i\tau_\ell} A_B(r, \omega_\ell)$ and componentwise sum $\widehat{\mu}(\ell) = \sum'_B \widehat{\mu}_B(\ell)$. |
| `phaseMass_diff_eq_tsum_source`, `compAmplitude_eq_tsum_phaseMass_diff` | Exact Test-20 phase-slice difference expansion $A_B(r, w) = \sum'_j (P_B(-j-1) - P_B(-j)) w^j$ with unconditional $\ell^1(\mathbb{Z})$ summability. |
| `divergent_ray_uniform_twisted_resonance` | Uniform convergence $\lim_{t \to \infty} \sup_{\ell \in \mathbb{Z}} \|\omega_\ell^{-t} R_\infty(r_t)(H_\ell(r_t)/r_t) - A_B(r, \omega_\ell)\| = 0$. |

### Pillar 3 — One-Sided Resonant Target & Phase-Free Fejér Energy

| Theorem | Mathematical Content |
|---|---|
| `distToInt_mul_log2_three_ge_pow_nine` | Effective irrationality measure $\|j\log_2 3\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{\log(4/3)}{\log 2}|j|^{-9}$ for $j \ne 0$ from `two_log_power_bound_nine`. |
| `resonantFilter_neBot`, `twistedCutoffConst_tendsto_zero_along_resonant` | Nontriviality of `resonantFilter` via simultaneous Dirichlet approximation and vanishing $C_3(\ell) \to 0$ along $R$. |
| `atomicFourierCoeff_sub_unTwisted_le_eps` | Uniform coupling $\|\widehat{\mu}(\ell) - G(\ell)\| \le \varepsilon + C_\varepsilon \|1 - \omega_\ell\|$ for all $\ell \in \mathbb{Z}$. |
| `resonant_twisted_defect_limsup_and_liminf` | Exact extremal laws $\limsup_{\ell \in R} \|S_\ell\| = F$ and $\liminf_{\ell \in R} \operatorname{Re}(S_\ell) = -F$. |
| `all_orbits_bounded_iff_resonant_liminf_re_nonneg` | One-sided no-divergence equivalence on frozen `Collatz.iter`: bounded orbits $\iff 0 \le \liminf_{\ell \in R} \operatorname{Re}(S_\ell)$. |
| `fejerWeightSum_tendsto_one` | $1 \le W_L$ for $L \ge 1$ and $W_L \to 1$ as $L \to \infty$ via $M(L) = \max(1, \lfloor L^{1/10} \rfloor)$ and $M^{19}/L^2 \le L^{-1/10}$. |
| `fejerEnergy_bounds` | Unconditional asymptotic sandwich $\sum'_B F_B^2 \le \liminf_L E_L \le \limsup_L E_L \le F^2$ plus eventual upper boundedness. |
| `all_orbits_bounded_iff_fejerEnergy_tendsto_zero` | Phase-free no-divergence equivalence on frozen `Collatz.iter`: bounded orbits $\iff E_L \to 0$. |
| `wave41a_master_package` | Single bundled statement uniting Pillars 1, 2, and 3. |

---

## Key Proof Techniques

1. **Elementary Euler–Maclaurin Regularization (Zero Contour Integration):** Rather than importing analytic continuation of $\zeta(s)$, Pillar 1 defines `zetaResidueLim r ℓ` for $r \in \{1, 3, 5\}$ directly via the $O(k^{-2})$ Euler–Maclaurin step differences of $(6k+r)^{-s_\ell}$. This yields both the exact algebraic factorization $C_3(\ell) = (1 - \omega_\ell)(Z_1(\ell) + 2 Z_5(\ell))$ and the explicit bound $\|Z_{\rho_1}(\ell)\| \le 33 \log(2 + |\ell|)$ completely inside elementary real/complex analysis.
2. **Fejér-Weighted $L^2$ Mean-Value Bound for Dirichlet Polynomials:** To pass the Cesàro mean of $C_3(\ell) P_{\mathcal{P}}(\ell)$ inside the infinite sum defining $Z_r(\ell)$ without losing uniformity in the cutoff $L^2$, Section 0 proves a self-contained Fejér-weighted $L^2$ large-sieve estimate (`fejer_l2_odd_dirichlet_bound_41a`) for odd Dirichlet polynomials on dyadic blocks, bounding the intermediate block $[N, L^2)$ by $O(1/\sqrt{N})$.
3. **Ray-Concentration Annihilation of the Exterior Cut (Test-20):** In `phaseMass_diff_eq_tsum_source`, choosing $n(t) = t + j$ places the ray point $r_t = U^t r \le 2^t r < 3^{t+j} = 3^{n(t)}$ strictly inside the exterior cutoff $3^{n(t)}$ for all large $t$. Thus `extCut (n t) r_t = 0`, and all remaining points $y \in S_t(r) \setminus \{r_t\}$ carry total $h$-weighted mass $1 - \nu_t(\{r_t\}) \to 0$ by Wave 36A's ray-concentration theorem.
4. **Aperiodicity & Fubini Collapse (Uniform Resonance):** Because a divergent ray is aperiodic (`divergent_aperiodic_41a`), each localized source $(m, z)$ hits $r_t$ at most once. The exterior cut on $r_t$ is bounded uniformly in $\ell$ by $6 (2/3)^{\lfloor \log_3 r_t \rfloor} \to 0$, and the unreached sources vanish by dominated convergence with majorant `sourceL1Norm`.
5. **Fejér Duality + Effective Two-Log Exponent `9`:** Applying Fejér duality to $E_L(G)$ turns the off-diagonal component cross terms into a double sum of **nonnegative** Fejér kernels $K_L(\alpha_{B_1} - \alpha_{B_2} + j\log_2 3)/L$, yielding $\sum'_B F_B^2 \le E_L(G)$ for every $L \ge 1$ simply by retaining the diagonal $B_1 = B_2, j = 0$ terms. Meanwhile, `two_log_power_bound_nine` gives $1/\|j\log_2 3\|^2 = O(|j|^{18})$, so choosing $M(L) = \lfloor L^{1/10} \rfloor$ makes the off-zero weight error $O(M^{19}/L^2) = O(L^{-1/10}) \to 0$ while simultaneously crushing $C_3(\ell)$ in weighted $L^2$ via $K_M(\theta)\|1 - e^{2\pi i\theta}\|^2 \le 4/M$ to $O((\log L)^2 / L^{1/10}) \to 0$.

---

## Numerical Verification (`scripts/wave41_41a.py`)

Running `python3 scripts/wave41_41a.py` (exit code `0`) independently confirms all five quantitative mechanisms:

- **Geometric boundary:** $|B_3(\ell)| \le 1/|\tau_\ell|$ holds tightly across $\ell \in \{1, 2, 5, 12, 41, 53\}$ (e.g., $|B_3(53)| = 1.97 \times 10^{-5} \le 1/|\tau_{53}| = 2.08 \times 10^{-3}$), with zero-oscillation identity $\omega_\ell^n (2 \cdot 3^n)^{i\tau_\ell} = 1$ verified to machine precision.
- **Exact factorization:** Direct truncated summation of $C_3(\ell)$ matches $(1 - \omega_\ell) Z_{\rho_1}(\ell)$ to $\sim 10^{-5}$ at truncation $N = 15{,}000$.
- **Cesàro mean & prime-product growth:** Over $|\ell| \le 250$, the Cesàro mean of $C_3(\ell)$ is $1.0025$ (target $1.0$); for $\mathcal{P} = \{5, 7, 11, 13\}$, $\operatorname{mean}(P_{\mathcal{P}}) = 0.9940$, $\operatorname{Re}\,\operatorname{mean}(C_3 P_{\mathcal{P}}) = 1.4367 \ge \prod_{p \in \mathcal{P}}(1 + 1/(2p)) = 1.2795$, and $\operatorname{Re}\,\operatorname{mean}(I_0 \omega P_{\mathcal{P}}) = -0.4257$ (target $-\frac{1}{3}\prod_{p \in \mathcal{P}}(1 + 1/(2p)) = -0.4265$).
- **Resonant set decay:** Along convergent denominators $\ell \in \{12, 41, 53, 306, 665, 15601\} \subset R$, $|C_3(\ell)|$ drops monotonically from $1.23 \times 10^{-1}$ down to $8.52 \times 10^{-5}$, with $|C_3(\ell)| / (\|\ell \log_2 3\| \log(2 + \ell)) \in [0.33, 2.38]$.
- **Fejér kernel cancellation & weight sum:** $\max_\theta K_M(\theta)|1 - e^{-2\pi i\theta}|^2$ matches $4/M$ to 4+ digits for $M \in \{5, 12, 25\}$, and $W_L = 1.00000001$ at $L = 5000$, $M = 2$.
