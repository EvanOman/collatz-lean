# Wave 39A: Finite-Depth Signed Restriction Equivalence, Certified Negative Period Excess, Test-18 Blowup, and the Demodulated Dyadic Mellin Atomic Transform

**Module:** `Collatz/Wave39/FiniteDepthSignedRestrictionAndDyadicMellin.lean` (5,787 lines, 22 public theorems)  
**Verification script:** `scripts/wave39_39a.py` (exact integer/rational arithmetic, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave39/FiniteDepthSignedRestrictionAndDyadicMellin.lean` — `3m17.76s`, `7.53 GiB` peak RSS (`7,896,060 KB`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, all 22 public theorems strictly within `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

Wave 39A kernel-verifies three structural pillars governing the period excess $\Delta_k$ and the single-period primitive increments
$$W_{k, n} := \frac{1}{2 \cdot 3^k} \sum_{\substack{y < 2 \cdot 3^k \\ y \text{ odd}}} \bigl(h_{n+1}(y) - h_n(y)\bigr) = \sum_{\substack{y < 2 \cdot 3^k \\ y \text{ odd}}} \varphi_k(y)\, d_n(y), \qquad \varphi_k(y) := \frac{y}{2 \cdot 3^k}\mathbf{1}_{\{y < 2 \cdot 3^k,\ y \text{ odd}\}},$$
all anchored directly to the frozen Collatz map `Collatz.iter` in `Collatz/Statement.lean`:

1. **Pillar 1 — Exact Single-Period Identities, Certified Negative Enclosures ($\Delta_0, \Delta_1, \Delta_2 < 0$), and Test-18 Exponential Blowup:**
   - Proves the exact backward-tree identity (`single_period_increment_backward_tree_eq`), the exact finite-horizon source decomposition with strictly vanishing exterior term $\langle E_n, \varphi_k \rangle = 0$ for all $n > k$ (`single_period_increment_source_decomp`), and the exact odd-sampled Dirichlet-kernel Fourier identity on $\mathbb{Z}/3^{n+1}\mathbb{Z}$ (`single_period_increment_fourier_eq`).
   - Certifies unconditional negative infinite-depth period excesses (`period_excess_certified_neg_0_1_2`) via Wave 35A's global harmonic conservation $\sum_{y \text{ odd}} h(y)/(y(3y+1)) \le \frac{1}{2}\log(4/3)$ and exact stationary entrance-flow maxima $4$, $35/4$, $27041/512$ on the forward-closed chain $7 \to 11 \to 17 \to 13 \to 5 \to 1$:
     $$-\tfrac{1}{2} < \Delta_0 < -\tfrac{21}{100}, \qquad -\tfrac{1}{2} < \Delta_1 < -\tfrac{29}{100}, \qquad -\tfrac{1}{2} < \Delta_2 < -\tfrac{7}{100}.$$
   - Proves that on Wave 37B's Test-18 martingale countermodel, the period excess blows up exponentially (`test18_martingale_period_excess_exp_blowup`):
     $$\exists c > 0,\ \exists k_0,\ \forall k \ge k_0,\quad c \cdot k \cdot 2^{k/3} \le \widetilde{\Delta}_k, \qquad \widetilde{\Delta}_k \to +\infty,$$
     permanently establishing that the Test-18 martingale invariants alone cannot bound $\Delta_k$.

2. **Pillar 2 — Early-Tail Absolute Vanishing ($n \le B_k + C$) and Exact Finite-Depth Signed Restriction Equivalence:**
   - Upgrades Wave 34A's $\ell^1$ source summability to first-moment summability $\sum_{m=0}^\infty (m+1)\|g_m\|_{\ell^1} < \infty$ (`source_l1_first_moment_summable`) using `tao_prop_1_14` at power $4$.
   - Defines the maximal-growth crossing depth $B_k := \lfloor \log(2 \cdot 3^k) / \log(3/2) \rfloor \approx 2.7095\,k$ and proves that the entire early primitive tail up to $B_k + C$ vanishes in absolute value for every fixed $C \in \mathbb{N}$ (`early_primitive_tail_abs_vanishes`).
   - Defines the single-step signed restriction maximum over the active finite-depth window $B_k < n \le 3^k$:
     $$M_k := \max\!\left(0,\ \max_{B_k < n \le 3^k} W_{k, n}\right)$$
     and proves the exact 3-way equivalence directly on `Collatz.iter` (`finite_depth_signed_restriction_iff_all_orbits_bounded`):
     $$\bigl(\forall n > 0,\ \text{orbit of } n \text{ is bounded}\bigr) \iff \lim_{k \to \infty} M_k = 0 \iff \liminf_{k \to \infty} \max_{k - \lfloor \sqrt{k} \rfloor \le j \le k} M_j = 0.$$

3. **Pillar 3 — Demodulated Dyadic Mellin Atomic Transform and Wiener High-Frequency Criterion:**
   - For the dyadic resonance frequencies $\tau_\ell := 2\pi\ell / \log 2$ ($\ell \in \mathbb{Z}$), defines the demodulated dyadic Mellin transform
     $$\widehat{\mathcal{M}}_n(\ell) := e^{-i n \tau_\ell \log 3} \sum_{\substack{y < 2 \cdot 3^n \\ y \text{ odd}}} \frac{h_{n+1}(y) - h_n(y)}{y}\, e^{i \tau_\ell \log y}$$
     and proves exact pointwise convergence for every $\ell \in \mathbb{Z}$ (`dyadic_mellin_tendsto_atomic_fourier`):
     $$\lim_{n \to \infty} \widehat{\mathcal{M}}_n(\ell) = \widehat{\mu}(\ell), \qquad \widehat{\mu}(0) = \sum_{B \in \mathrm{DivComp}} F_B,$$
     where $\mu$ is the finite signed atomic measure supported on the fractional dyadic phases $\alpha(m, z) = \{\log_2 Q(z) - (m+1)\log_2 3\} \in [0, 1)$.
   - Proves discrete Cesàro–Wiener orthogonality (`dyadic_mellin_wiener_orthogonality`),
     $$\lim_{L \to \infty} \frac{1}{2L+1} \sum_{\ell = -L}^{L} |\widehat{\mu}(\ell)|^2 = \sum_{\alpha \in [0,1)} |\mu(\{\alpha\})|^2,$$
     and deduces the unconditional high-frequency sufficiency criterion (`dyadic_mellin_high_freq_decay_implies_all_orbits_bounded`):
     $$\lim_{\ell \to \infty} |\widehat{\mu}(\ell)| = 0 \implies \forall n > 0,\ \text{orbit of } n \text{ under } \mathrm{Collatz.iter} \text{ is bounded}.$$

---

## Pillar-by-Pillar Summary of Verified Theorems

### Pillar 1A — Single-Period Backward-Tree, Source, and Fourier Identities

| Theorem | Mathematical Content |
|---|---|
| `periodTest_nonneg`, `periodTest_le_one` | $0 \le \varphi_k(y) \le 1$ for all $k, y \in \mathbb{N}$. |
| `singlePeriodInc_eq_sum_syrRecipDiff` | $W_{k, n} = \sum_{y \in \mathrm{oddBelow}(2 \cdot 3^k)} \varphi_k(y)\, d_n(y)$. |
| `periodExcess_eq_tsum_singlePeriodInc` | Exact telescoping series $\Delta_k = \sum_{j=0}^\infty W_{k, k+j}$ (`HasSum`). |
| `single_period_increment_backward_tree_eq` | Backward-tree representation $W_{k, n} = \sum'_{x \text{ odd}} \frac{\chi_3(x)\, R_n(x)}{x}\, \varphi_k(U^n x)$ (`HasSum`). |
| `single_period_increment_source_decomp` | Exact source decomposition $W_{k, n} = \langle E_n, \varphi_k \rangle + \sum_{m < n} \sum_{z < 3^{m+1}} g_m(z) R_{n-1-m}(z) \varphi_k(U^{n-1-m} z)$ (and as $\sum'_z$), with $\langle E_n, \varphi_k \rangle = 0$ for all $n > k$. |
| `single_period_increment_fourier_eq` | Exact odd-sampled Dirichlet-kernel Fourier identity on $\mathbb{Z}/3^{n+1}\mathbb{Z}$ supported exclusively on primitive frequencies $3 \nmid \xi$. |

### Pillar 1B — Certified Negative Infinite-Depth Enclosures ($\Delta_0, \Delta_1, \Delta_2 < 0$)

| Theorem | Mathematical Content |
|---|---|
| `periodExcess_gt_neg_half` | Strict lower bound $-\frac{1}{2} < \Delta_k$ for every $k \in \mathbb{N}$ (from $h(1) > 0$). |
| `period_excess_certified_neg_0_1_2` | Unconditional enclosures $-\frac{1}{2} < \Delta_0 < -0.21$, $-\frac{1}{2} < \Delta_1 < -0.29$, and $-\frac{1}{2} < \Delta_2 < -0.07$ via stationary inflow nonnegativity on $\{1, 5, 7, 11, 13, 17\}$ with exact entrance coefficients $G_2(1)=4$, $G_6(5)=35/4$, $G_{18}(7)=27041/512$, combined with $\log(4/3) < 2877/10000$. |

Exact finite-depth truncations verified independently in `scripts/wave39_39a.py`:

| Truncation | Exact Rational | Decimal |
|---|---:|---:|
| $\Delta_{0, 2}$ | $1/14$ | $+0.0714285714$ |
| $\Delta_{1, 2}$ | $-3/14$ | $-0.2142857143$ |
| $\Delta_{0, 3}$ | $-11/2774$ | $-0.0039653929$ |
| $\Delta_{1, 3}$ | $-3621/19418$ | $-0.1864764651$ |
| $\Delta_{2, 3}$ | $214/9709$ | $+0.0220414049$ |
| $\Delta_{2, 4}$ | $-1557646985673/63542851885298$ | $-0.0245133314$ |

### Pillar 1C — Test-18 Martingale Countermodel Exponential Blowup

| Theorem | Mathematical Content |
|---|---|
| `code27_block_bounds` | Block $t \ge 0$ of $2^t$ integers $j \in [2^t, 2^{t+1})$ satisfies $2 \cdot 27^t \le C(j) < \frac{53}{26} \cdot 27^t$ and epoch length $L_j = 3t + 1$. |
| `test18_martingale_invariants` | Re-verifies nonnegativity, exact martingale conservation, period-mean conservation $= 1/2$, and harmonic-defect conservation $= \frac{1}{2}\log(4/3)$ for the Wave 37B Test-18 countermodel sequence `test18Rho`. |
| `test18_martingale_period_excess_exp_blowup` | Proves $\exists c > 0,\ \exists k_0,\ \forall k \ge k_0,\ c \cdot k \cdot 2^{k/3} \le \widetilde{\Delta}_k$ and $\widetilde{\Delta}_k \to +\infty$, showing that all Test-18 martingale and harmonic invariants are strictly insufficient to prevent exponential growth of $\Delta_k$. |

### Pillar 2 — Early-Tail Absolute Vanishing & Finite-Depth Signed Restriction Equivalence

| Theorem | Mathematical Content |
|---|---|
| `sourceL1Norm_nonneg` | $0 \le \|g_m\|_{\ell^1}$ for every $m \in \mathbb{N}$. |
| `source_l1_first_moment_summable` | $\sum_{m=0}^\infty (m+1)\|g_m\|_{\ell^1} < \infty$ via `tao_prop_1_14 4`. |
| `early_primitive_tail_abs_vanishes` | For every fixed $C \in \mathbb{N}$, $\frac{1}{2 \cdot 3^k} \sum_{n=k}^{B_k + C} \sum_{y \in \mathrm{oddBelow}(2 \cdot 3^k)} |h_{n+1}(y) - h_n(y)| \to 0$ as $k \to \infty$. |
| `signedWindowMax_nonneg`, `singlePeriodInc_le_signedWindowMax` | Basic nonnegativity and majorization properties of $M_k = \max(0, \max_{B_k < n \le 3^k} W_{k,n})$. |
| `finite_depth_signed_restriction_iff_all_orbits_bounded` | Exact 3-way equivalence directly on `Collatz.iter`: boundedness of all positive orbits $\iff M_k \to 0 \iff \liminf_{k \to \infty} \max_{j \in [k-\lfloor\sqrt{k}\rfloor, k]} M_j = 0$. |

### Pillar 3 — Demodulated Dyadic Mellin Atomic Transform & Wiener Criterion

| Theorem | Mathematical Content |
|---|---|
| `dyadic_mellin_tendsto_atomic_fourier` | Pointwise convergence $\widehat{\mathcal{M}}_n(\ell) \to \widehat{\mu}(\ell)$ for all $\ell \in \mathbb{Z}$, with exact zero-frequency identity $\widehat{\mu}(0) = \sum_{B \in \mathrm{DivComp}} F_B$. |
| `dyadic_mellin_wiener_orthogonality` | Exact discrete Wiener identity $\frac{1}{2L+1}\sum_{|\ell| \le L} |\widehat{\mu}(\ell)|^2 \to \sum_{\alpha} |\mu(\{\alpha\})|^2$. |
| `dyadic_mellin_high_freq_decay_implies_all_orbits_bounded` | High-frequency decay $|\widehat{\mu}(\ell)| \to 0$ ($\ell \to \infty$) implies every positive orbit of `Collatz.iter` is bounded. |
| `wave39a_master_package` | Single conjunctive theorem bundling Pillars 1, 2, and 3. |

---

## Proof Architecture Notes

- **Avoiding `Equiv.sigmaFiberEquiv` `whnf` blowup:** Grouping the doubly-indexed atomic weights $w(m, z)$ by fractional dyadic phase $\alpha(m, z) \in [0, 1)$ in `atomicMass_decomposition` is proved via `summable_of_sum_le` and direct finite-box $\varepsilon/4$ approximation $F = [0, M) \times [0, 3^M)$, $S = \varphi(F)$, avoiding heavy fiber-equivalence reductions and keeping compilation fast.
- **Modular decomposition of Pillar 2.3:** Splitting `finite_depth_signed_restriction_iff_all_orbits_bounded` into helper lemmas (`signedWindowMax_tendsto_zero_of_all_bounded`, `liminf_signedBlockMax_eq_zero_of_tendsto_zero`, `crossing_time_bounds_39a`, `interval_shift_diff_le_39a`, and `all_bounded_of_liminf_signedBlockMax_eq_zero`) keeps every lemma well within default heartbeat budgets and holds peak RSS to `7.53 GiB`.
- **Target-only imports:** The module imports only `Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta` (no `import Mathlib`).
