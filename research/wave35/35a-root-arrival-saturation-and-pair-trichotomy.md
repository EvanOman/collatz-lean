# Wave 35A: Global Harmonic Conservation, Certified $\Gamma_{13} < 0$, Root-Arrival Saturation, Exact Pair-Collision Trichotomy, Cancellation-Free Moving Spike, Phase-Slice Fatou Equality, & Ordinary Cesàro-Mean Excess

**Module:** `Collatz/Wave35/RootArrivalSaturationAndPairTrichotomy.lean`  
**Verification script:** `scripts/wave35_35a.py`  
**Status:** Kernel-verified in Lean 4 (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, targeted imports only).

---

## 1. Executive Summary

Building on Wave 34A's unconditional uniform ternary atom floor ($\rho_n(y) \ge \beta > 0$ on units) and pointwise limit $h(y) = \lim_{n \to \infty} \rho_n(y)$, this module proves three major pillars of sharp global conservation laws, single-scalar equivalences on frozen `Collatz.Conjecture` (`Collatz/Statement.lean`), certified finite-depth sign-flip refutations, and phase-slice / Cesàro-mean diagnostics:

### Pillar 1 — Exact Positive-Integer Transport, Global Harmonic Conservation, Certified $\Gamma_{13} < 0$, & Root-Arrival Saturation
1. **Exact positive-integer transport (zero negative wraparound):** For every $n \ge 0$ and odd $y \ge 1$,
   $$a_n(y) = \frac{\rho_n(y)}{y} = \sum_{\substack{x \text{ odd}\\ U^n x = y}} \frac{R_n(x)}{x}, \qquad d_n(y) = \frac{\rho_{n+1}(y) - \rho_n(y)}{y} = \sum_{\substack{x \text{ odd}\\ U^n x = y}} \chi_3(x)\,\frac{R_n(x)}{x}$$
   (`syrRecip_eq_tsum_preimages`, `syrRecipDiff_eq_tsum_chi3`), where $R_n(x) = \prod_{k < n} \frac{3 U^k x}{3 U^k x + 1}$ and $\chi_3(0, 1, 2) = (-1, 0, +1)$ on $x \bmod 3$.
2. **Global harmonic conservation & defect limit:** Define
   $$D_n := \sum_{\substack{x \ge 1\\ x \text{ odd}}} \frac{\rho_n(x)}{x(3x+1)}, \qquad D_\infty := \sum_{\substack{x \ge 1\\ x \text{ odd}}} \frac{h(x)}{x(3x+1)}, \qquad \Gamma_n := D_n - \tfrac{1}{2}\log\tfrac{4}{3}.$$
   Then $\sum_{n \ge 0} |D_{n+1} - D_n| < \infty$ (`harmonicDefectSum_diff_abs_summable`), $D_n \to D_\infty$ (`harmonicDefectSum_tendsto`), $\Gamma_n \to -\sum_{B \text{ div}} F_B$ (`gammaDefect_tendsto_neg_divFlux`), and the exact global conservation law holds unconditionally (`global_harmonic_conservation`):
   $$\tfrac{1}{2}\log\tfrac{4}{3} = \sum_{\substack{x \ge 1\\ x \text{ odd}}} \frac{h(x)}{x(3x+1)} + \sum_{B \text{ div}} F_B,$$
   where $F_B = \lim_{k \to \infty} h(U^k x) / U^k x > 0$ is the strictly positive asymptotic flux of each divergent odd coalescence component $B$. Consequently, $\Gamma_n \to 0$ iff all positive `Collatz.iter` orbits are bounded (`gammaDefect_vanishes_iff_all_orbits_bounded`).
3. **Kernel-certified sign flip $\Gamma_{13} < 0$ (zero `native_decide`):** Using a GMP-packed ternary tree (`PT`) super-solution hierarchy for depths $n = 0 \dots 8$, a certified coarse-ratio domination bound $\rho_{8+m}(y) \le (1516/1000)^m u_8(y \bmod 3^8)/10^7$, a 5-step sparse exact-expansion hierarchy for $n = 9 \dots 13$, and a degree-5 Taylor lower bound $(14383/100000) < \frac{1}{2}\log(4/3)$, we kernel-verify (`gammaDefect_thirteen_neg`, `not_all_gammaDefect_nonneg`):
   $$\Gamma_{13} < 0, \qquad \neg \bigl(\forall n \in \mathbb{N},\ 0 \le \Gamma_n\bigr),$$
   refuting all-depth positivity of $\Gamma_n$. Exact integer/rational arithmetic in `scripts/wave35_35a.py` further certifies $\Gamma_{12} \in [+0.00862518, +0.00862566] > 0$, $\Gamma_{13} \in [-0.00066879, -0.00066862] < 0$, and $\Gamma_{14} \in [-0.00731771, -0.00731764] < 0$.
4. **Single-scalar root-arrival saturation on frozen `Collatz.Conjecture`:** For raw reciprocal pushforward $b_n = Q^n(1_{\text{odd}}/x)$ and first-arrival root mass
   $$A_n := b_{n+1}(1) - b_n(1) = \sum_{\substack{x \text{ odd}\\ U^{n+1} x = 1,\ U^n x > 1}} \frac{1}{x},$$
   we prove $\sum_{n \ge 0} |A_{n+1} - A_n| < \infty$ (`rootArrival_diff_abs_summable`), $A_n \to G_{\mathcal{B}_1} = \sum_{x \in \mathcal{B}_1} \frac{h(x)}{x(3x+1)}$ (`rootArrival_tendsto_rootBasinMass`), and the single-scalar equivalence (`root_arrival_saturation_iff_conjecture`):
   $$\operatorname{Collatz.Conjecture} \iff \lim_{n \to \infty} A_n = \tfrac{1}{2}\log\tfrac{4}{3}.$$
   We also prove the sharpened difference equivalences `collatz_conjecture_iff_root_minus_gamma` ($A_n - \Gamma_n \to \frac{1}{2}\log\frac{4}{3} \iff \operatorname{Collatz.Conjecture}$), `no_nontrivial_cycles_iff_root_minus_gamma_of_bounded` (under boundedness, $A_n - \Gamma_n \to \frac{1}{2}\log\frac{4}{3} \iff$ no nontrivial cycles), and the unconditional single-scalar cycle detector `no_nontrivial_cycles_iff_lateLoss_vanishes` ($\operatorname{lateLoss}_n := D_n - A_n - \sum_{B \text{ div}} F_B \to 0 \iff$ no nontrivial cycles).

### Pillar 2 — Exact Pair-Collision Asymptotic Trichotomy
For the odd non-root pair-collision energy $P_n := \sum_{y > 1\text{ odd}} b_n(y)^2$:
1. **Quadratic regime (nontrivial cycles):** `pair_collision_quadratic_limit` proves
   $$\lim_{n \to \infty} \frac{P_n}{n^2} = \sum_{C \ne \{1\}} \frac{G_{\mathcal{B}_C}^2}{|C|},$$
   which is strictly positive iff a nontrivial cycle exists.
2. **Linear and first-difference regime (divergent orbits):** Assuming no nontrivial cycles, `pair_collision_linear_and_diff_limit` proves both
   $$\lim_{n \to \infty} \frac{P_n}{n} = \sum_{B \text{ div}} G_B^2 \qquad \text{and} \qquad \lim_{n \to \infty} (P_{n+1} - P_n) = \sum_{B \text{ div}} G_B^2.$$
3. **Sublinear and vanishing-difference equivalences to `Collatz.Conjecture`:**
   $$\operatorname{Collatz.Conjecture} \iff \lim_{n \to \infty} \frac{P_n}{n} = 0 \qquad (\text{\texttt{collatz\_conjecture\_iff\_pair\_collision\_sublinear}}),$$
   $$\operatorname{Collatz.Conjecture} \iff \lim_{n \to \infty} (P_{n+1} - P_n) = 0 \qquad (\text{\texttt{collatz\_conjecture\_iff\_pair\_collision\_diff\_vanishes}}).$$

### Pillar 3 — Cancellation-Free Moving Spike, Phase-Slice Fatou Equality, & Ordinary Cesàro-Mean Excess
1. **Cancellation-free positive-increment moving spike:** For $J_n := \sup_{\substack{1 \le x \le \lfloor (3/2)^n \rfloor\\ x \text{ odd}}} \frac{(\rho_{n+1}(x) - \rho_n(x))_+}{x}$, `moving_spike_vanishes_iff_all_orbits_bounded` proves
   $$\lim_{n \to \infty} J_n = 0 \iff \forall n > 0,\ \operatorname{BddAbove}\bigl(\operatorname{range}(k \mapsto \operatorname{Collatz.iter}\, k\, n)\bigr).$$
2. **Uniform domination, fixed-point law, phase-slice Fatou equality, & subsequence equivalence:**
   - Using Wave 34A's uniform unit floor $\beta > 0$, `syrDensity_le_two_div_beta_mul_syrLimit` proves $\rho_k(y) \le (2/\beta) h(y)$ for all $k \ge 1$ and odd $y$.
   - This yields the exact fixed-point identities $L h = h$ (`syrLimit_fixed_point`) and $A H = H$ (`syrRecipLimit_fixed_point`), the exact linear spike $h(U^t r) / U^t r \to F_B$ along every divergent ray (`divergent_ray_linear_spike`), the exact phase-slice Fatou equality
     $$\sum_{y \in S_t(r)} \frac{h(y)\, R_\infty(y)}{y} = F_B \qquad (\text{\texttt{phase\_slice\_fatou\_eq}}),$$
     and the exact subsequence equivalence (`all_orbits_bounded_iff_aperiodic_sublinear_liminf`): all positive `Collatz.iter` orbits are bounded iff every odd integer with a not-eventually-periodic Syracuse orbit satisfies $\liminf_{t \to \infty} h(U^t x) / U^t x = 0$.
3. **Ordinary Cesàro-mean excess:** For $\operatorname{cesaroMeanLimit}(X) := \frac{1}{X} \sum_{y \le X,\ y \text{ odd}} h(y)$, every finite set $S$ of distinct divergent components forces (`cesaro_mean_excess_of_divergent`, `cesaro_mean_liminf_excess_of_divergent`):
   $$\forall \varepsilon > 0,\ \forall^\infty X,\ \frac{1}{X} \sum_{\substack{y \le X\\ y \text{ odd}}} h(y) \ge \tfrac{1}{2} + 2 \sum_{B \in S} F_B - \varepsilon,$$
   hence if $\operatorname{cesaroMeanLimit}(X) \le 1/2 + \varepsilon$ holds frequently for every $\varepsilon > 0$, then all positive orbits are bounded (`ordinary_mean_le_half_implies_all_orbits_bounded`).

---

## 2. Mathematical Sharpenings Discovered During Formalization

Three subtle mathematical points emerged during strict Lean 4 formalization and are recorded precisely in the theorems:

1. **Unconditional vs. conditional meaning of $A_n - \Gamma_n \to \frac{1}{2}\log\frac{4}{3}$:**
   Since $A_n \to G_{\mathcal{B}_1}$ and $\Gamma_n \to -\sum_{B \text{ div}} F_B$, the limit of $A_n - \Gamma_n$ is
   $$G_{\mathcal{B}_1} + \sum_{B \text{ div}} F_B = \tfrac{1}{2}\log\tfrac{4}{3} - \sum_{C \ne \{1\}} G_{\mathcal{B}_C} - \sum_{B \text{ div}} G_B.$$
   Because every divergent component $B$ contains infinitely many odd units $y$ with $\Lambda(y) \ge \beta / (y(3y+1)) > 0$, its harmonic mass $G_B = \sum_{y \in B} \Lambda(y)$ is **strictly positive** (not zero!). Therefore $A_n - \Gamma_n \to \frac{1}{2}\log\frac{4}{3}$ unconditionally implies **both** no nontrivial cycles and no divergent orbits (`collatz_conjecture_iff_root_minus_gamma`). Under the hypothesis that all orbits are bounded, it specializes to no nontrivial cycles (`no_nontrivial_cycles_iff_root_minus_gamma_of_bounded`); unconditionally, the exact single-scalar detector for no nontrivial cycles alone is `lateLoss` (`no_nontrivial_cycles_iff_lateLoss_vanishes`).
2. **Not-eventually-periodic hypothesis in the subsequence equivalence:**
   An odd number such as $x = 3$ is not purely periodic ($\forall k > 0, U^k 3 \ne 3$), yet its orbit enters the fixed point $1$ where $h(1)/1 = h(1) > 0$. Thus the true equivalence `all_orbits_bounded_iff_aperiodic_sublinear_liminf` quantifies over odd $x$ whose Syracuse orbit is **not eventually periodic** ($\forall j, \forall k > 0, U^{j+k} x \ne U^j x$).
3. **Nested last-exit thresholds in the Cesàro-mean excess:**
   Along a divergent orbit $r_t = U^t r$, a single step can drop by $v_2(3 r_t + 1) \ge 2$ and jump past a naive threshold $(2/3)^i X$. Defining nested last-exit indices $t_i(X) = \max\{t : r_t \le R_i\}$ with $R_i = (2/3)^i (X + 1) - 1$ guarantees that $3 r_{t_i} + 1 > 2 r_{t_i + 1} > 2 R_i$, hence $r_{t_i} \ge \frac{2}{3} R_i - \frac{1}{3}$ and the $J+1$ last-exit indices $t_0, \dots, t_J$ are strictly decreasing and disjoint from the periodic-minorant floor on $[1, X]$, summing cleanly to $\ge \frac{1}{2} + 2 \sum_{B \in S} F_B - \varepsilon$.

---

## 3. Exact Rational & Control-Map Verification (`scripts/wave35_35a.py`)

`scripts/wave35_35a.py` (exit status `0`) verifies all exact integer/rational benchmarks:

- **Exact $\Gamma_n$ sign flip** (via exact dyadic Syracuse recurrence on $\mathbb{Z}/3^n\mathbb{Z}$ with certified interval bounds on $\frac{1}{2}\log(4/3)$ and tail sums):
  - $n = 12$: $\Gamma_{12} \in [+0.0086251861,\ +0.0086256581] > 0$
  - $n = 13$: $\Gamma_{13} \in [-0.0006687875,\ -0.0006686261] < 0$
  - $n = 14$: $\Gamma_{14} \in [-0.0073177057,\ -0.0073176405] < 0$
- **Root first-arrival mass $A_0 \dots A_8$** vs. $C_3 = \frac{1}{2}\log(4/3) \approx 0.1438410362$:
  - $A_0 \approx 0.263293$, $A_1 \approx 0.453326$, $A_2 \approx 0.145947$, $A_3 \approx 0.204503$, $A_4 \approx 0.310256$, $A_5 \approx 0.275864$, $A_6 \approx 0.167084$, $A_7 \in [0.150685, 0.150901] > C_3$, $A_8 \in [0.135246, 0.136479] < C_3$, certifying the oscillation $A_8 < \frac{1}{2}\log(4/3) < A_7$.
- **Control maps (`3x - 1`, `3x + 5`, `5x + 1`):**
  - First-arrival masses $A_0 \dots A_6$ decay strictly below their respective saturation ceilings because of nontrivial cycles (`3x - 1`: $\{5, 7\}$ and length-7 cycle at $17$; `3x + 5`: cycles at $1, 5, 19, 23, \dots$) and divergent orbits (`5x + 1`).
- **Exact positive-integer $\chi_3$ transport identities:** Verified to full rational precision for $a_n(y)$ and $d_n(y)$ at small depths.

---

## 4. Complete Public Theorem Inventory (55 Theorems)

| Section | Public Theorem | Mathematical Content |
|---|---|---|
| 0 | `rDiscInf_nonneg`, `rDiscInf_le_rDiscProd`, `rDiscInf_le_one`, `rDiscProd_tendsto_rDiscInf`, `rDiscInf_eq_rDiscProd_mul` | Infinite discount product $R_\infty(x) = \prod_{k \ge 0} r(U^k x)$ basic properties |
| 0 | `rDiscInf_pos_of_divergent`, `rDiscInf_tendsto_one_of_divergent`, `rDiscInf_eq_zero_of_not_divergent` | $R_\infty(z) > 0$ and $R_\infty(U^k z) \to 1$ on divergent orbits; $R_\infty(z) = 0$ on bounded orbits |
| 1 | `syrDensity_one_eq`, `syrDiff_zero_eq_chi3`, `syrRecip_add_hasSum` | Depth-1 density, $\Delta_0 = \chi_3$, and $m+n$-step semigroup pushforward |
| 1 | `syrRecip_eq_tsum_preimages`, `syrRecipDiff_eq_tsum_chi3` | Exact positive-integer transport for $a_n(y)$ and signed increment $d_n(y)$ |
| 2 | `harmonicDefectSum_eq`, `harmonicDefectLim_eq`, `lambdaStep_diff_l1_summable` | Exact harmonic defect sum identities and $\sum_n \|\Lambda_{n+1} - \Lambda_n\|_1 < \infty$ |
| 2 | `harmonicDefectSum_diff_abs_summable`, `gammaDefect_diff_abs_summable`, `harmonicDefectSum_tendsto` | Absolute summability of $D_{n+1} - D_n$ and convergence $D_n \to D_\infty$ |
| 2 | `inDivComp_unique`, `inDivComp_iff_coalesce`, `syrRecipLimit_ray_tendsto_divFlux`, `divFlux_pos`, `divFlux_summable_and_tsum_eq` | Divergent coalescence components, ray flux $F_B > 0$, and summability $\sum_B F_B < \infty$ |
| 2 | `syrRecipDiff_partial_sum_tendsto`, `gammaDefect_tendsto_neg_divFlux`, `global_harmonic_conservation`, `gammaDefect_vanishes_iff_all_orbits_bounded` | Exact global conservation $\frac{1}{2}\log\frac{4}{3} = D_\infty + \sum_{B \text{ div}} F_B$ and $\Gamma_n \to 0 \iff$ boundedness |
| 3 | `rawMass_eq_tsum_preimages`, `rootArrival_eq_first_arrival_tsum`, `rawMass_diff_eq`, `rootArrival_diff_abs_summable`, `rootArrival_tendsto_rootBasinMass` | Exact first-arrival series for $A_n$, $\sum_n |A_{n+1} - A_n| < \infty$, and $A_n \to G_{\mathcal{B}_1}$ |
| 3 | `root_arrival_saturation_iff_conjecture` | Single-scalar equivalence `Collatz.Conjecture` $\iff A_n \to \frac{1}{2}\log\frac{4}{3}$ |
| 3 | `collatz_conjecture_iff_root_minus_gamma`, `no_nontrivial_cycles_iff_root_minus_gamma_of_bounded`, `lateLoss_tendsto`, `no_nontrivial_cycles_iff_lateLoss_vanishes` | Exact $A_n - \Gamma_n$ and unconditional `lateLoss` cycle-detection equivalences |
| 4 | `pair_collision_quadratic_limit` | $P_n / n^2 \to \sum_{C \ne \{1\}} G_{\mathcal{B}_C}^2 / |C|$ |
| 4 | `pair_collision_linear_and_diff_limit` | Under no nontrivial cycles: $P_n / n \to \sum_{B \text{ div}} G_B^2$ and $P_{n+1} - P_n \to \sum_{B \text{ div}} G_B^2$ |
| 4 | `collatz_conjecture_iff_pair_collision_sublinear`, `collatz_conjecture_iff_pair_collision_diff_vanishes` | `Collatz.Conjecture` $\iff P_n / n \to 0 \iff P_{n+1} - P_n \to 0$ |
| 5 | `moving_spike_vanishes_iff_all_orbits_bounded` | Cancellation-free moving spike $J_n \to 0 \iff$ all orbits bounded |
| 6 | `syrDensity_le_two_div_beta_mul_syrLimit`, `syrLimit_fixed_point`, `syrRecipLimit_fixed_point` | Uniform domination $\rho_k \le (2/\beta) h$ and exact fixed-point laws $L h = h$, $A H = H$ |
| 6 | `divergent_ray_linear_spike`, `phase_slice_fatou_eq`, `all_orbits_bounded_iff_aperiodic_sublinear_liminf` | Linear ray spike, exact phase-slice Fatou equality, and subsequence equivalence |
| 7 | `syrLimit_periodic_minorant`, `cesaro_mean_excess_of_divergent`, `cesaro_mean_liminf_excess_of_divergent`, `ordinary_mean_le_half_implies_all_orbits_bounded` | Periodic minorant, Cesàro-mean excess $\ge 1/2 + 2 \sum_{B \in S} F_B$, and boundedness criterion |
| 8 | `gammaDefect_thirteen_neg`, `not_all_gammaDefect_nonneg` | Kernel-verified sign flip $\Gamma_{13} < 0$ (zero `native_decide`) refuting $\forall n, 0 \le \Gamma_n$ |

---

## 5. Verification Metrics

- **Python verification (`scripts/wave35_35a.py`):** Exited with status `0`.
- **Lean 4 kernel verification:**
  - Command: `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave35/RootArrivalSaturationAndPairTrichotomy.lean`
  - Result: **exit status `0`, `0` errors, `0` warnings**, `0` `sorry` / `admit` / `native_decide`, strictly targeted import (`Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection`).
  - Line count: **`11,155` lines**, **`55` public theorems**.
  - Wall-clock compile time: **`11m51.22s`**.
  - Peak RSS: **`12,644,072 KB`** (`12.06 GB`, verified under `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2`).
  - EOF `#print axioms` audit: all **55** public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
