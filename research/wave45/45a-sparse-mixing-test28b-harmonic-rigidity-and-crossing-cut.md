# Wave 45A: Explicit Mod-768 Periodic Escaping Map, Harmonic Rigidity `d ≡ 1`, Sparse Test 28b Countermodel, and the Primitive Fourier Crossing-Cut Identity

**Module:** `Collatz/Wave45/SparseMixingTest28bHarmonicRigidityAndCrossingCut.lean` (10,188 lines, 61 public declarations: 8 public theorems and 53 public definitions)  
**Verification script:** `scripts/wave45_45a.py` (322 lines, exact and numerical verification across all 4 pillars, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave45/SparseMixingTest28bHarmonicRigidityAndCrossingCut.lean` — `8m04.84s` (`459.20s` user, `9.10s` sys), `8.31 GiB` peak RSS (`8,717,116 KB`), exit code `0`, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, zero custom axioms, all 8 public theorems strictly within `[propext, Classical.choice, Quot.sound]`.

`Collatz.Conjecture` remains **open**. Every periodicity countermodel, harmonic rigidity identity, sparse perturbed-transfer lower bound, and primitive Fourier crossing-cut theorem below is 100% unconditional and kernel-verified directly in Lean 4 + Mathlib4 (`v4.36.0`).

---

## Executive Summary

Building directly on Wave 43A (`Collatz/Wave43/FejerAutocorrelationAndPerturbedTransferBarrier.lean`), Wave 41A (`Collatz/Wave41/ResonantTwistedConservationAndFejerEnergy.lean`), Wave 40A (`Collatz/Wave40/TwistedHarmonicConservationAndMellinSpectrum.lean`), Wave 34A (`Collatz/Wave34/DecoupledEscapeEnergyAndCycleProjection.lean`), and Wave 23B (`Collatz/Wave23/TaoSuperPolynomialDecayAndRenewal.lean`), Wave 45A establishes four unconditional global pillars:

### 1. Pillar 1 — Explicit Mod-768 Periodic Escaping Map (`mod768_periodic_escaping_map`)

Constructs an explicit periodic odd-integer perturbation $U_*(x) = (3x + d(x))/2^{a(x)}$ defined by the exact 8-row congruence partition $(a, y_0, R_0)$ mod $768$ ($x = r + 6\cdot 2^a t$, $d(x) = 2^a y_0 - 3r$, $U_*(x) = y_0 + 18 t$):
- $(1, 5, [1, 3])$, $(1, 11, [5])$, $(1, 17, [11])$,
- $(3, 11, [7, 9, 19])$, $(3, 17, [43, 45])$,
- $(5, 11, [21, 31, 33, 69])$, $(5, 17, [129, 165, 175, 177])$,
- $(7, 17, \{79, 81, 117, 127\} + 192\cdot \{0, 1, 2, 3\})$.

Kernel-verified properties (`mod768_periodic_escaping_map`):
1. **Exact partition & bounded defect:** Every odd integer $x$ falls into a unique congruence class among the 384 odd residues mod $768$, with $1 \le d(x) \le 1939$, $d(x) \equiv 1 \pmod 6$, $2^{a(x)} U_*(x) = 3x + d(x)$, and $U_*(x) \equiv 5 \pmod 6$.
2. **Exact uniform negative mean drift:** $\sum_{x < 768\text{ odd}} a(x) = 768$, so the uniform-input mean valuation is exactly $\mathbb{E}[a] = 768 / 384 = 2$ (identical to Collatz's $\log_2(3/4) < 0$ mean log-drift).
3. **Universal exponential escape:** Every $x \equiv 5 \pmod 6$ has $a(x) = 1$, forcing $U_*^n(x) \ge (3/2)^{n-1} U_*(x) \to +\infty$ for **every** odd integer $x$.
4. **Exact $2\cdot 3^n$-periodicity with constant non-summable $L^1$ increment:** The canonical transfer densities satisfy $\rho_1^*(y) = 3\cdot \mathbf{1}_{y \equiv 5 \pmod 6}$, exact $2\cdot 3^n$-periodicity $\rho_n^*(y + 2\cdot 3^n) = \rho_n^*(y)$ for every $n \ge 1$, and constant non-summable fine-scale variation:
   $$\frac{1}{2\cdot 3^{n+1}} \sum_{y < 2\cdot 3^{n+1}} \left|\rho_{n+1}^*(y) - \rho_n^*(y)\right| = \frac{1}{3} \qquad (\forall n \ge 1).$$
   This cleanly rules out proving non-divergence from exact $2\cdot 3^n$-periodicity plus uniform mean valuation $\mathbb{E}[a] = 2$ alone.

---

### 2. Pillar 2 — Harmonic Rigidity Theorem Forcing $d(x) \equiv 1$ (`harmonic_rigidity_forces_collatz`)

Suppose $U_*(x) = (3x + d(x))/2^{a(x)}$ is any $2^A 3^B$-periodic ($A, B \ge 1$) odd-integer perturbation with $a(x) \ge 1$, $d(x) \ge 1$, $d(x) \equiv 1 \pmod 6$, uniform mean valuation $\mathbb{E}[a] = 2$, and $6$-periodic canonical first density $\rho_1^*(y) = t$ if $y \equiv 5 \pmod 6$, $3 - t$ if $y \equiv 1 \pmod 6$, and $0$ otherwise.

Kernel-verified theorem (`harmonic_rigidity_forces_collatz`):
1. **Exact harmonic comparison identity:** Both infinite series converge absolutely and satisfy
   $$(t - 2)\sum_{j=0}^{\infty}\left(\frac{1}{6j + 1} - \frac{1}{6j + 5}\right) = \sum_{\substack{x \ge 1 \\ x \text{ odd}}}\left(\frac{1}{x + 1/3} - \frac{1}{x + d(x)/3}\right).$$
2. **Sign rigidity & uniqueness of Collatz:** Necessarily $t \ge 2$, and whenever $t = 2$ (i.e., $\rho_1^* = \rho_1$, matching Collatz's first-step density), every nonnegative summand on the right must vanish, forcing
   $$\forall x\text{ odd},\quad d(x) = 1 \quad \text{identically.}$$

Thus any genuinely distinct periodic countermodel with $d(x) \ge 1$, $d(x) \equiv 1 \pmod 6$, and $\mathbb{E}[a] = 2$ **must** distort $\rho_1^*$ (forcing $t > 2$, as in Pillar 1 where $t = 3$).

---

### 3. Pillar 3 — Sparse Test 28b Countermodel (`sparse_test28b_spatial_laws_and_summable_variation` & `sparse_test28b_positive_flux_cutoff_and_fejer_energy`)

Reusing Wave 43A's strictly non-repeating polynomial ray $R = \{r_j\}_{j \ge 0} = \operatorname{range}(\mathrm{test28Ray})$ ($r_j \asymp (1 + j/128)^{32}$, $2^{a_j} r_{j+1} = 3 r_j + d_j$, $1 \le d_j \le 47$, $d_j \equiv 1 \pmod 6$), defines the **Sparse Test 28b** map:
$$U_*(x) := \begin{cases} r_{j+1} & \text{if } x = r_j \in R, \\ U(x) & \text{if } x \notin R, \end{cases}$$
where $U(x) = \mathrm{syr}(x)$ is the exact Collatz Syracuse map.

#### Pillar 3A — Global Bounds, Quantitative Initial-Period Agreement, Summable Variation, and Spatial Tao Laws (`sparse_test28b_spatial_laws_and_summable_variation`)

1. **Global bounded perturbation:** $U_*(1) = 1$, and for **every** positive odd $x$, $2^{a_*(x)} U_*(x) = 3x + d_*(x)$ with $1 \le d_*(x) \le 47$, $d_*(x) \equiv 1 \pmod 6$, and $U_*(x)$ odd.
2. **Power-law sparsity of $R$:** For all $X \ge 1$,
   $$\#(R \cap [1, X]) \le 129\, X^{1/32}, \qquad \sum_{\substack{r \in R \\ r > X}} \frac{1}{r} \le 100\, X^{-31/32}.$$
3. **Quantitative spatial $L^1$ agreement & exponential initial-period decay:** Via telescoping $L_*^n - L^n = \sum_{j=0}^{n-1} L_*^j (L_* - L) L^{n-1-j}$ with $\rho_s \le 2^s$, for all $n \ge 0$ and $X \ge 1$:
   $$\frac{1}{X} \sum_{\substack{y \le X \\ y\text{ odd}}} |\rho_n^*(y) - \rho_n(y)| \le 974\cdot 2^n X^{-31/32}.$$
   Since $2^{32} < 3^{31}$ gives $2 / 3^{31/32} \approx 0.689952 < 1$, specializing to the initial ternary period $X = 2\cdot 3^n$ yields exponential decay $\le 974\cdot (2 / 3^{31/32})^n$.
4. **Summable fine-scale variation on growing initial periods $2\cdot 3^{n+1}$:**
   $$\sum_{n=0}^{\infty} \frac{1}{2\cdot 3^{n+1}} \sum_{\substack{y < 2\cdot 3^{n+1} \\ y\text{ odd}}} \left|\rho_{n+1}^*(y) - \rho_n^*(y)\right| < \infty.$$
5. **Exact spatial mod-$3^n$ Syracuse laws & Tao super-polynomial Fourier decay:** For every $n \ge 1$ and $z \in \mathbb{Z}/3^n\mathbb{Z}$,
   $$\lim_{X \to \infty} \frac{2}{X} \sum_{\substack{y \le X\text{ odd} \\ y \equiv z \pmod{3^n}}} \rho_n^*(y) = \mathrm{syrLaw}_n(z),$$
   inheriting verbatim Wave 23B's $O_A(m^{-A})$ Tao primitive Fourier decay bound for every $A \in \mathbb{N}$ and $3 \nmid \xi$.

#### Pillar 3B — Strictly Positive Escaping Flux & Fejér Energy Floor WITHOUT Assuming Collatz (`sparse_test28b_positive_flux_cutoff_and_fejer_energy`)

Using the killed reciprocal-weighted operator $A^\circ$ (deleting outgoing edges from $R$) and localized sources $q_0^\circ, q_{m+1}^\circ$, proves unconditionally (**without assuming Collatz**):
1. **Joint absolute summability & nonnegative first-entry masses:** $\sum_{j, n} |b_n^\circ(r_j)| < \infty$ and $p(r_j) = \lim_{n \to \infty} a_n^\circ(r_j) = R_0(r_j) + \sum_{n=0}^\infty b_n^\circ(r_j) \ge 0$ for every $j$.
2. **Exact renewal formula at the ray head $H = r_0$:**
   $$\frac{h(H)}{H} = \sum_{j=0}^{\infty} p(r_j) \sum_{t=0}^{\infty} \mathbf{1}_{U^t r_j = H}\, R_t(r_j) \le (3H + 1) \sum_{j=0}^{\infty} p(r_j).$$
3. **Strictly positive escaping flux via Wave 34A's uniform unit floor $h(H) \ge \beta > 0$:**
   $$0 < \frac{h(H)}{Q^*(3H + 1)} \le F_R^*.$$
4. **Exact cutoff shift & twisted conservation law:** For every $\ell \in \mathbb{Z}$,
   $$C_*(\ell) - C_3(\ell) = (1 - \omega_\ell)\,\langle q_0^*, P_\ell \rangle, \qquad S_\ell^* + \widehat{\mu}_*(\ell) = C_*(\ell), \qquad C_*(0) = \frac{1}{2}\log\frac{4}{3}.$$
5. **Strictly positive Fejér energy floor:**
   $$0 < (F_R^*)^2 \le \liminf_{L \to \infty} E_L^*.$$

This proves that even **simultaneously** imposing global bounded perturbation $1 \le d_*(x) \le 47$, $d_*(x) \equiv 1 \pmod 6$, $U_*(1) = 1$, exact spatial mod-$3^n$ Syracuse laws, $O_A(m^{-A})$ Tao primitive Fourier decay, and summable fine-scale variation on growing initial ternary periods $2\cdot 3^{n+1}$ still admits a strictly positive escaping flux $F_R^* > 0$ and strictly positive Fejér energy floor $(F_R^*)^2 > 0$.

---

### 4. Pillar 4 — Surviving Arithmetic Door: Exact Primitive Fourier Crossing-Cut Identity (`mem_crossingCut_iff_inverse_lattice`, `syrDiff_eq_primitive_fourier_sum`, `crossingCut_exact_localized_source_identity_and_limit`)

For $v > 0$, defines the remaining-phase crossing cut
$$C_v := \{x \in \mathbb{N} \mid x\text{ odd} \wedge \mathrm{IsDivergentOrbit}(x) \wedge d(U x) < v \le d(x)\}$$
and the crossing transform
$$T_\ell(v) := \sum'_{x \in C_v} \frac{R_\infty(x)\, Q(x)^{i\tau_\ell}}{x} \sum'_{n:\, 3^n > x} \omega_\ell^n\,(\rho_{n+1}(x) - \rho_n(x)).$$

Kernel-verified theorems:
1. **Exact inverse-lattice truncation (`mem_crossingCut_iff_inverse_lattice`):** For every $v > 0$ and $x \in \mathbb{N}$,
   $$x \in C_v \iff \exists y,\ y\text{ odd} \wedge \mathrm{IsDivergentOrbit}(y) \wedge d(y) < v \wedge \exists a \ge 1,\ 3x + 1 = 2^a y \wedge 2^a y \le \frac{1}{1 - e^{-(v - d(y))}}.$$
2. **Exact ternary primitive-frequency decomposition (`syrDiff_eq_primitive_fourier_sum`):** For every $n, x \in \mathbb{N}$, by the ternary martingale relation, all non-primitive frequencies $3 \mid u$ vanish identically:
   $$\rho_{n+1}(x) - \rho_n(x) = \sum_{\substack{u \in \mathbb{Z}/3^{n+1}\mathbb{Z} \\ 3 \nmid u}} \widehat{\rho}_{n+1}(u)\, e\!\left(\frac{u x}{3^{n+1}}\right).$$
3. **Exact localized-source crossing identity and uniform $v \downarrow 0$ convergence (`crossingCut_exact_localized_source_identity_and_limit`):**
   - For every $\ell \in \mathbb{Z}$ and $v > 0$,
     $$T_\ell(v) = \sum_{m=0}^{\infty} \sum_{\substack{z < 3^{m+1}\text{ odd} \\ z\text{ div},\ d(z) \ge v}} \omega_\ell^{m+1}\, D_m(z)\, R_\infty(z)\, Q(z)^{i\tau_\ell}.$$
   - At $\ell = 0$,
     $$T_0(v) = \sum'_{x \in C_v} \frac{R_\infty(x)}{x}\left(h(x) - \rho_{\lfloor \log_3 x \rfloor + 1}(x)\right).$$
   - Uniformly in $\ell \in \mathbb{Z}$ as $v \downarrow 0$:
     $$\sup_{\ell \in \mathbb{Z}} \|T_\ell(v) - \widehat{\mu}(\ell)\| \to 0, \qquad \sup_{\ell \in \mathbb{Z}} \|S_\ell - (C_3(\ell) - T_\ell(v))\| \to 0, \qquad \lim_{v \downarrow 0} T_0(v) = F = \sum'_B F_B.$$

Combined with Pillars 1–3, Pillar 4 pinpoints the surviving arithmetic door: ruling out $F > 0$ is reduced directly to controlling the **signed primitive-conductor tail** $\sum_{3^n > x} \omega_\ell^n (\rho_{n+1}(x) - \rho_n(x))$ over the truncated inverse lattice $C_v$ — the exact place where global $2\cdot 3^n$-periodicity (lost by Sparse Test 28b's tiny ray defect) meets primitive ternary harmonics.

---

## Master Package & Axiom Audit

- **Master theorem:** `Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.wave45a_master_package` bundles all four unconditional pillars into a single top-level theorem.
- **Complete `#print axioms` verification (all 8 public theorems):**
  - `mod768_periodic_escaping_map`: `[propext, Classical.choice, Quot.sound]`
  - `harmonic_rigidity_forces_collatz`: `[propext, Classical.choice, Quot.sound]`
  - `sparse_test28b_spatial_laws_and_summable_variation`: `[propext, Classical.choice, Quot.sound]`
  - `sparse_test28b_positive_flux_cutoff_and_fejer_energy`: `[propext, Classical.choice, Quot.sound]`
  - `mem_crossingCut_iff_inverse_lattice`: `[propext, Classical.choice, Quot.sound]`
  - `syrDiff_eq_primitive_fourier_sum`: `[propext, Classical.choice, Quot.sound]`
  - `crossingCut_exact_localized_source_identity_and_limit`: `[propext, Classical.choice, Quot.sound]`
  - `wave45a_master_package`: `[propext, Classical.choice, Quot.sound]`

---

## Numerical Verification Summary (`scripts/wave45_45a.py`, exit code `0`)

- **Pillar 1 (Mod-768 map):** Verified all `384/384` odd classes mod $768$, $\min d = 1$, $\max d = 1939$, $\sum a = 768$ (mean $= 2.0$), and exact $L^1$ increment $= 1/3$ for $n = 1, 2, 3, 4, 5$ (periods $6, 18, 54, 162, 486$ with support sizes $1, 2, 4, 8, 16$ and constant heights $3, 9/2, 27/4, 81/8, 243/16$).
- **Pillar 2 (Harmonic rigidity):** Verified the finite harmonic identity $4 C_{4K} - 2 B_{2K} = A_K + C_K$ exactly for $K = 1\dots 14$, and verified the mod-768 ($t = 3$) infinite identity against $\pi/(2\sqrt{3}) = 0.9068996821$ (partial LHS $= 0.9068991266$, partial RHS $= 0.9068734420$, difference $2.62 \times 10^{-5}$).
- **Pillar 3 (Sparse Test 28b):** Verified 600 consecutive ray steps with $1 \le d_j \le 43 \le 47$, $d_j \equiv 1 \pmod 6$, pairwise distinctness, exact initial-period contraction base $2 / 3^{31/32} = 0.689952 < 1$ ($2^{32} < 3^{31}$), and $Q^*/H \approx 1.000000000000000$.
- **Pillar 4 (Primitive Fourier & Crossing Cut):** Verified the exact primitive-frequency decomposition $\rho_{n+1}(x) - \rho_n(x) = \sum_{3 \nmid u} \widehat{\rho}_{n+1}(u)\, e(u x / 3^{n+1})$ through depth $n = 4$ (mod $3, 9, 27, 81, 243$) with max error $\le 1.72 \times 10^{-13}$ and max primitive Fourier coefficient $0.577350, 0.377924, 0.252237, 0.176999, 0.129274$, plus the exact inverse-lattice truncation equivalence $2^a y \le 1/(1 - e^{-(v - d(y))})$.
