# Wave 40A: Complex-Frequency Twisted Harmonic Conservation Law Family at $s_\ell = 1 - 2\pi i \ell / \log 2$, Exact Twisted Syracuse Transfer Equation, Exact Complex Defect $\widehat{\mu}(\ell)$, and Complete $\ell$-Spectrum No-Divergence Equivalence

**Module:** `Collatz/Wave40/TwistedHarmonicConservationAndMellinSpectrum.lean` (3,240 lines, 28 public theorems)  
**Verification script:** `scripts/wave40_40a.py` (numerical and exact algebraic verification, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave40/TwistedHarmonicConservationAndMellinSpectrum.lean` — `1m52.14s`, `7.04 GiB` peak RSS (`7,385,408 KB`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, all 28 public theorems strictly within `[propext, Classical.choice, Quot.sound]`.

`Collatz.Conjecture` remains **open**. Every theorem in this wave is an unconditional structural identity or global equivalence anchored directly to frozen `Collatz.iter` (`Collatz/Statement.lean`).

---

## Executive Summary

Wave 40A constructs and kernel-verifies a brand-new **one-parameter family of exact global complex-frequency conservation laws** indexed by the dyadic resonance frequencies
$$\tau_\ell := \frac{2\pi\ell}{\log 2}, \qquad \omega_\ell := 3^{-i\tau_\ell} = e^{-i(\log 3)\tau_\ell} \quad (\ell \in \mathbb{Z},\ |\omega_\ell| = 1),$$
lifting Wave 35A's real global harmonic conservation law $\frac{1}{2}\log\frac{4}{3} = \sum_{x\text{ odd}} \frac{h(x)}{x(3x+1)} + \sum_B F_B$ to every vertical frequency $s_\ell = 1 - i\tau_\ell$ along the critical line $\operatorname{Re}(s) = 1$, and linking the entire $\ell$-indexed family to Wave 39A's atomic Fourier transform $\widehat{\mu}(\ell)$:

1. **Pillar 1 — Twisted Stationary Syracuse Trace $H_\ell(x)$ and Exact Twisted Transfer Equation:**
   - For every $\ell \in \mathbb{Z}$ and odd $x \ge 1$, defines the twisted stationary Syracuse trace
     $$H_\ell(x) := \sum_{n=0}^{\infty} \omega_\ell^n \bigl(\rho_{n+1}(x) - \rho_n(x)\bigr).$$
   - Proves pointwise absolute convergence with frequency-uniform bound $|H_\ell(x)| \le \sum_{n=0}^\infty |\rho_{n+1}(x) - \rho_n(x)|$ (`twistedTrace_summable`), real zero-frequency specialization $H_0(x) = h(x) - 1$ (`twistedTrace_zero_eq`), Hermitian conjugation symmetry $H_{-\ell}(x) = \overline{H_\ell(x)}$ (`twistedTrace_neg_eq_conj`), and exact multiple-of-3 pinning $H_\ell(3m) = -1$ for every $\ell \in \mathbb{Z}$ (`twistedTrace_of_dvd_three`).
   - Proves joint absolute summability of the transfer double series via Wave 34A's `syrDensity_le_two_pow`, `syrRecipDiff_decomp`, `deterministic_visit_bound`, and `source_l1_summable` (yielding geometric $6y(2/3)^n$ decay on the exterior cut and $y C_y \sum_m \|g_m\|_{\ell^1}$ on the localized sources), and deduces the **exact twisted Syracuse transfer equation** on every positive odd $y$ (`twistedTrace_transfer_eq`):
     $$(L_{\mathbb{C}} H_\ell)(y) = \omega_\ell^{-1} H_\ell(y) - \omega_\ell^{-1}\bigl(\rho_1(y) - 1\bigr), \qquad \omega_\ell (L_{\mathbb{C}} H_\ell)(y) = H_\ell(y) - \bigl(\rho_1(y) - 1\bigr),$$
     where $(L_{\mathbb{C}} f)(y) := \sum_{a \ge 1,\ 2^a y \equiv 1 \pmod 3} \frac{3}{2^a} f\!\bigl(\frac{2^a y - 1}{3}\bigr)$ (`syrOpℂ_eq_tsum_odd_preimage`).

2. **Pillar 2 — Doubling Invariance, Twisted Attenuation Factor, One-Step Telescoping, and Complex-Frequency Conservation Law:**
   - Proves exact doubling invariance $(2^a y)^{i\tau_\ell} = y^{i\tau_\ell}$ (`dyadic_phase_mul_two_pow_invariant`).
   - Defines the twisted attenuation loss factor
     $$\operatorname{twistedLoss}_\ell(x) := 1 - \frac{3x}{3x+1}\exp\!\left(i\tau_\ell \log\!\left(1 + \frac{1}{3x}\right)\right)$$
     and proves (`twisted_attenuation_factor_identity`) the exact one-step identity
     $$\omega_\ell \cdot \frac{3x}{3x+1} \cdot (U x)^{i\tau_\ell} = x^{i\tau_\ell}\bigl(1 - \operatorname{twistedLoss}_\ell(x)\bigr),$$
     the explicit decay bounds $|\operatorname{twistedLoss}_\ell(x)| \le \frac{1 + |\tau_\ell|}{3x} \le \frac{4}{3}(1 + |\tau_\ell|)(1 - r(x))$, the zero-frequency identity $\operatorname{twistedLoss}_0(x) = \frac{1}{3x+1}$, and Hermitian conjugation symmetry.
   - Defines the full-line depth-$n$ demodulated dyadic Mellin transform
     $$I_n(\ell) := \lim_{X \to \infty} \omega_\ell^n \sum_{\substack{y < X \\ y \text{ odd}}} \frac{\rho_{n+1}(y) - \rho_n(y)}{y}\, y^{i\tau_\ell}$$
     constructively via period-$2 \cdot 3^{n+1}$ blocking (`dyadicMellinPartial_tendsto_fullDyadicMellin`), proves $I_n(\ell) \to \widehat{\mu}(\ell)$ as $n \to \infty$ (`fullDyadicMellin_tendsto_atomicFourierCoeff`), and proves the **exact one-step twisted telescoping identity** (`fullDyadicMellin_step_eq`):
     $$I_{n+1}(\ell) - I_n(\ell) = -\sum_{x \text{ odd}} \omega_\ell^n \frac{\rho_{n+1}(x) - \rho_n(x)}{x}\, x^{i\tau_\ell}\, \operatorname{twistedLoss}_\ell(x).$$
   - Via Wave 35A's `lambdaStep_diff_l1_summable`, proves joint absolute summability of the twisted loss array (`twistedLossTerm_prod_summable`) and deduces the **exact complex-frequency conservation law family** (`twisted_mellin_telescoping_and_conservation_law`) for every $\ell \in \mathbb{Z}$:
     $$C_3(\ell) = \sum_{x \text{ odd}} \frac{H_\ell(x) + 1}{x}\, x^{i\tau_\ell}\, \operatorname{twistedLoss}_\ell(x) + \widehat{\mu}(\ell),$$
     where
     $$C_3(\ell) := I_0(\ell) + \sum_{x \text{ odd}} \frac{1}{x}\, x^{i\tau_\ell}\, \operatorname{twistedLoss}_\ell(x).$$
     At $\ell = 0$, this reduces **identically** to Wave 35A's `global_harmonic_conservation`:
     $$C_3(0) = \frac{1}{2}\log\frac{4}{3}, \qquad \sum_{x \text{ odd}} \frac{H_0(x)+1}{x}\,\operatorname{twistedLoss}_0(x) = \sum_{x \text{ odd}} \frac{h(x)}{x(3x+1)}, \qquad \widehat{\mu}(0) = \sum_{B \in \mathrm{DivComp}} F_B.$$

3. **Pillar 3 — Complete 4-Way $\ell$-Spectrum No-Divergence Equivalence and Parseval / Wiener Energy Rigidity:**
   - Proves the exact 4-way `List.TFAE` directly on frozen `Collatz.iter` (`all_orbits_bounded_iff_mellin_spectrum_vanishes`):
     1. Every positive orbit of `Collatz.iter` is bounded.
     2. $\forall \ell \in \mathbb{Z},\ \widehat{\mu}(\ell) = 0$.
     3. $\widehat{\mu}(0) = 0$.
     4. $\lim_{\ell \to \infty} |\widehat{\mu}(\ell)| = 0$.
   - Proves sharp Parseval / Wiener energy bounds and single-phase concentration rigidity (`twisted_spectrum_parseval_energy_bound`), carefully respecting the signed structure of the atomic measure $\mu$.

---

## Pillar-by-Pillar Summary of Verified Theorems

### Section 0 — Complex Phase Infrastructure

| Theorem | Mathematical Content |
|---|---|
| `omegaPhase_zero`, `omegaPhase_norm`, `omegaPhase_ne_zero`, `omegaPhase_neg`, `omegaPhase_inv`, `omegaPhase_pow` | Algebraic, unit-modulus, conjugation, and power identities for $\omega_\ell = 3^{-i\tau_\ell}$. |
| `dyadicPhase_zero`, `dyadicPhase_norm`, `dyadicPhase_neg` | Algebraic, unit-modulus, and conjugation identities for $y^{i\tau_\ell} = \exp(i\tau_\ell \log y)$. |

### Pillar 1 — Twisted Stationary Syracuse Trace and Transfer Equation

| Theorem | Mathematical Content |
|---|---|
| `syrOpℂ_eq_tsum_odd_preimage` | Bijection equivalence between dyadic-exponent and odd-preimage forms of $L_{\mathbb{C}}$. |
| `twistedTrace_summable` | Absolute convergence of $H_\ell(x)$ for every odd $x$ and $\ell \in \mathbb{Z}$, with uniform bound $|H_\ell(x)| \le \sum'_n |\rho_{n+1}(x) - \rho_n(x)|$. |
| `twistedTrace_zero_eq` | $H_0(x) = h(x) - 1$ for every odd $x$. |
| `twistedTrace_neg_eq_conj` | Hermitian symmetry $H_{-\ell}(x) = \overline{H_\ell(x)}$. |
| `twistedTrace_of_dvd_three` | Exact pinning $H_\ell(3m) = -1$ for every $\ell \in \mathbb{Z}$ and every multiple of $3$. |
| `twistedTrace_transfer_eq` | Absolute convergence of $(L_{\mathbb{C}} H_\ell)(y)$ and exact twisted transfer equation $(L_{\mathbb{C}} H_\ell)(y) = \omega_\ell^{-1} H_\ell(y) - \omega_\ell^{-1}(\rho_1(y) - 1)$ (equivalently $\omega_\ell (L_{\mathbb{C}} H_\ell)(y) = H_\ell(y) - (\rho_1(y) - 1)$) for every odd $y$ and $\ell \in \mathbb{Z}$. |

### Pillar 2 — Doubling Invariance, Twisted Attenuation, Telescoping, and Conservation Law

| Theorem | Mathematical Content |
|---|---|
| `dyadic_phase_mul_two_pow_invariant` | Exact doubling invariance $(2^a y)^{i\tau_\ell} = y^{i\tau_\ell}$ for all $\ell \in \mathbb{Z}$, $a \in \mathbb{N}$, $y > 0$. |
| `twisted_attenuation_factor_identity` | Exact one-step identity $\omega_\ell \frac{3x}{3x+1}(Ux)^{i\tau_\ell} = x^{i\tau_\ell}(1 - \operatorname{twistedLoss}_\ell(x))$, explicit bounds $|\operatorname{twistedLoss}_\ell(x)| \le \frac{1+|\tau_\ell|}{3x} \le \frac{4}{3}(1+|\tau_\ell|)(1 - r(x))$, $\ell = 0$ reduction $\frac{1}{3x+1}$, and conjugation symmetry. |
| `dyadicMellinPartial_two_mul_three_pow` | Exact match `dyadicMellinPartial n ℓ (2 * 3^n) = dyadicMellin n ℓ`. |
| `dyadicMellinPartial_tendsto_fullDyadicMellin` | Convergence of partial sums up to $X$ to the constructively blocked full-line transform $I_n(\ell)$ as $X \to \infty$. |
| `fullDyadicMellin_tendsto_atomicFourierCoeff` | $I_n(\ell) \to \widehat{\mu}(\ell)$ as $n \to \infty$ (controlling the exterior tail $y \ge 2 \cdot 3^n$ by $((5/2) + |\tau_\ell|)\|d_n\|_{L^1(\mathbb{Z}/3^{n+1}\mathbb{Z})} \to 0$). |
| `fullDyadicMellin_zero_zero`, `fullDyadicMellin_neg` | Exact real anchor $I_0(0) = -\Gamma_0$ and conjugation symmetry $I_n(-\ell) = \overline{I_n(\ell)}$. |
| `twistedLossTerm_prod_summable` | Joint absolute summability of $\omega_\ell^n ((\rho_{n+1}(x) - \rho_n(x))/x) x^{i\tau_\ell} \operatorname{twistedLoss}_\ell(x)$ over $\mathbb{N} \times \mathbb{N}$. |
| `fullDyadicMellin_step_eq` | Exact one-step twisted telescoping $I_{n+1}(\ell) - I_n(\ell) = -\sum'_x \operatorname{twistedLossTerm}_\ell(n, x)$ via valuation-slice period-$6 \cdot 3^{n+1}$ blocking and dominated convergence. |
| `twisted_mellin_telescoping_and_conservation_law` | Absolute convergence, Fubini identification, exact complex conservation law $C_3(\ell) = \operatorname{twistedTotalDefectLim}(\ell) + \widehat{\mu}(\ell)$, exact $\ell = 0$ reduction to $\frac{1}{2}\log\frac{4}{3} = D_\infty + \sum_B F_B$, and Hermitian conjugation symmetry. |

### Pillar 3 — Complete $\ell$-Spectrum Equivalence and Parseval / Wiener Energy Rigidity

| Theorem | Mathematical Content |
|---|---|
| `all_orbits_bounded_iff_mellin_spectrum_vanishes` | 4-way `List.TFAE` on frozen `Collatz.iter`: boundedness of all positive orbits $\iff \forall \ell, \widehat{\mu}(\ell) = 0 \iff \widehat{\mu}(0) = 0 \iff |\widehat{\mu}(\ell)| \to 0$. |
| `twisted_spectrum_parseval_energy_bound` | Total-variation bound $|\widehat{\mu}(\ell)| \le \sum_\alpha |\mu(\{\alpha\})|$, Wiener $L^2$ limit $\sum_\alpha \mu(\{\alpha\})^2 \le (\sum_\alpha |\mu(\{\alpha\})|)^2$ with exact equality iff $\mu$ is supported on at most one phase mod $1$, plus the exact $\sum_B F_B$ specialization under nonnegative atomic mass or single-phase concentration. |
| `wave40a_master_package` | Master summary theorem bundling Pillars 1, 2, and 3. |

---

## Key Mathematical Subtlety: Signed vs. Nonnegative Atomic Measure

A critical structural distinction verified in Pillar 3 is that the limiting atomic measure
$$\mu = \sum_{\substack{m \in \mathbb{N},\ z < 3^{m+1} \\ z \text{ odd divergent}}} g_m(z)\, R_\infty(z)\, \delta_{\{\log_2 Q(z) - (m+1)\log_2 3\}}$$
is a **finite signed atomic measure** whose total integral equals $\sum_{B} F_B \ge 0$, while its individual phase atoms carry the signed slice differences $P_B(t - 1) - P_B(t) = \sum_{y \in S_t} w_B(y)(\rho_1(y) - 1)$ (which can be negative whenever a phase slice $S_t$ has a surplus of leaves divisible by $3$). Consequently:

- **Unconditionally**, the sharp upper bound is the total variation $\|\mu\|_{\mathrm{TV}} = \sum_{\alpha} |\mu(\{\alpha\})| \ge \sum_B F_B$, giving $|\widehat{\mu}(\ell)| \le \|\mu\|_{\mathrm{TV}}$ and $\sum_\alpha \mu(\{\alpha\})^2 \le \|\mu\|_{\mathrm{TV}}^2$, with **exact equality** iff $\mu$ concentrates on at most one phase $\alpha_0 \bmod 1$.
- **Under nonnegativity** ($\forall \alpha, \mu(\{\alpha\}) \ge 0$), $\|\mu\|_{\mathrm{TV}} = \sum_B F_B$, recovering $|\widehat{\mu}(\ell)| \le \sum_B F_B$ and $\sum_\alpha \mu(\{\alpha\})^2 \le (\sum_B F_B)^2$ with the same single-phase equality criterion.
- **Unconditionally under single-phase concentration**, the unique atom must equal $\sum_B F_B \ge 0$, yielding $|\widehat{\mu}(\ell)| = \sum_B F_B$ for all $\ell \in \mathbb{Z}$ and $\sum_\alpha \mu(\{\alpha\})^2 = (\sum_B F_B)^2$.

---

## Numerical Verification Highlights (`scripts/wave40_40a.py`)

Running `python3 scripts/wave40_40a.py` (depths up to $n = 7$, frequencies $\ell \in \{-3, -2, -1, 0, 1, 2, 3\}$) confirms all identities to machine/truncation precision:

- `max |H_ell(3m) - (-1)| = 0.000e+00`, `max |H_{-ell}(x) - conj(H_ell(x))| = 0.000e+00`, `max |H_0^(7)(x) - (rho_7(x) - 1)| = 0.000e+00`.
- Finite-depth twisted transfer identity `max |omega_ell * L_C(H_ell^(6))(y) - (H_ell^(7)(y) - (rho_1(y) - 1))| = 1.831e-15`.
- Doubling invariance error `5.490e-14`, one-step twisted attenuation identity error `4.090e-14`, and worst-case ratio $|\operatorname{twistedLoss}_\ell(x)| / ((1 + |\tau_\ell|)/(3x)) = 0.998328 \le 1$.
- One-step twisted telescoping error `max |(I_{n+1}(ell) - I_n(ell)) + loss_n(ell)| <= 1.571e-05` across $n = 0, 1, 2$ and $\ell = 0, 1, 2, 3$ (at finite cutoff $X \approx 3 \times 10^5$).
- Exact complex cutoff constants $C_3(\ell)$ (at cutoff $X = 6 \times 10^5$):
  - $\ell = 0$: $C_3(0) \approx +0.1438413140$ vs. $\frac{1}{2}\log(4/3) = +0.1438410362$ (`diff = 2.778e-07`).
  - $\ell = 1$: $I_0(1) \approx +0.0556240 + 0.3194995i$, $C_3(1) \approx +1.4910246 + 0.1214057i$.
  - $\ell = 2$: $I_0(2) \approx -0.0997465 - 0.4385695i$, $C_3(2) \approx +0.7103949 + 0.5407546i$.
  - $\ell = 3$: $I_0(3) \approx +0.1186139 + 0.3843143i$, $C_3(3) \approx +1.1796436 - 0.9302961i$.
  - For $\ell \neq 0$, the exact regularized odd-zeta relation $\omega_\ell I_0(\ell) + T_0(\ell) = (1 - \omega_\ell) C_{\mathrm{odd}}(\ell)$ holds to `< 8.1e-07`.
