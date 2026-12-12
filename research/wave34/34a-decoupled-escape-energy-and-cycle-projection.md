# Wave 34A: Decoupled Escape-Energy & Cycle-Projection Equivalences to `Collatz.Conjecture`, Unconditional Uniform Ternary Atom Floor, and Exact Mod-9 Coboundary Identity

**Module:** `Collatz/Wave34/DecoupledEscapeEnergyAndCycleProjection.lean`  
**Verification script:** `scripts/wave34_34a.py`  
**Status:** Kernel-verified in Lean 4 (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, targeted imports only).

---

## 1. Executive Summary

This module proves, directly on the frozen `Collatz.iter` definition (`Collatz/Statement.lean`), **two completely decoupled, purely arithmetic $\ell^2$ equivalences** to the two halves of `Collatz.Conjecture`:

1. **Boundedness half (Escape Energy, Theorem 2):** Define the normalized ternary Syracuse density $\rho_n(y) = 3^n \Pr(\beta_n \equiv y \pmod{3^n})$ and the purely arithmetic escape energy
   $$\mathcal{E}_n := \sum_{\substack{y \ge 1 \\ y \text{ odd}}} \frac{(\rho_{n+1}(y) - \rho_n(y))^2}{y^2}.$$
   Then the ordinary limit $\lim_{n \to \infty} \mathcal{E}_n$ exists (`escape_energy_limit_exists`), and
   $$\lim_{n \to \infty} \mathcal{E}_n = 0 \iff \forall n > 0,\ \operatorname{BddAbove}\bigl(\operatorname{range}(k \mapsto \operatorname{Collatz.iter}\, k\, n)\bigr)$$
   (`escape_energy_vanishes_iff_all_orbits_bounded`). Every periodic orbit of arbitrary length (both trivial and hypothetical nontrivial cycles) contributes **zero** to $\lim_n \mathcal{E}_n$; only escaping components contribute strictly positively.

2. **No-nontrivial-cycles half (Cycle Projection, Theorem 3):** Let $(Q f)(y) = \sum_{x \text{ odd},\, U x = y} f(x)$ be the undiscounted odd Syracuse pushforward, $W_n(y) = \frac{1}{n} (Q^n (1_{\text{odd}}/x))(y)$, and
   $$\mathcal{C}_n := \sum_{\substack{y > 1 \\ y \text{ odd}}} W_n(y)^2.$$
   Then $W_n \to \Pi(\Lambda) = \sum_C \frac{M_C}{|C|} \mathbf{1}_C$ strongly in $\ell^2(\mathbb{N})$ (`cycle_projection_strong_l2_convergence`), where $\Lambda(y) = \frac{h(y)}{y(3y+1)} \in \ell^1$ and $M_C = \sum_{z \in \mathcal{B}_C} \Lambda(z) > 0$ unconditionally for every odd cycle $C$ (`cycleProjLim_pos_iff_isPeriodicOdd`). Consequently (`cycle_projection_vanishes_iff_no_nontrivial_cycles`):
   $$\lim_{n \to \infty} \mathcal{C}_n = 0 \iff \forall x > 4,\ \forall k > 0,\ \operatorname{Collatz.iter}\, k\, x \ne x$$
   (equivalently, every positive periodic point under `Collatz.iter` lies in $\{1, 2, 4\}$).

3. **Combined Equivalence (`collatz_conjecture_iff_escape_and_cycle_energy_vanish`):**
   $$\operatorname{Collatz.Conjecture} \iff \bigl(\lim_{n \to \infty} \mathcal{E}_n = 0\bigr) \;\land\; \bigl(\lim_{n \to \infty} \mathcal{C}_n = 0\bigr).$$

4. **Unconditional Uniform Ternary Atom Floor & Pointwise Absolute Convergence (Theorem 1):**
   Using growing-block `wordTransport` telescoping built on Wave 6B (`tao_prop_1_14`) and Wave 32B (`grouped_transport_sup_bound`), together with a 1-step primitive-root lift via $2$ generating $(\mathbb{Z}/3^m\mathbb{Z})^\times$, we prove completely unconditionally (`syracuse_density_uniform_unit_floor`):
   $$\exists \beta > 0,\ \forall n \ge 1,\ \forall y \in \mathbb{Z}/3^n\mathbb{Z},\ 3 \nmid y \implies \rho_n(y) \ge \beta.$$
   Combined with scale-$3^n$ localization (`source_l1_summable`, `exterior_l2_decay`) and the deterministic visit bound (`deterministic_visit_bound`), every odd integer $y$ satisfies $\sum_{n \ge 0} |\rho_{n+1}(y) - \rho_n(y)| < \infty$ (`syracuse_density_pointwise_abs_summable`), so the ordinary pointwise limit $h(y) = \lim_{n \to \infty} \rho_n(y)$ exists everywhere without Cesàro averaging and satisfies $h(y) \ge \beta > 0$ on all odd units $3 \nmid y$ (`syracuse_density_pointwise_limit_exists`).

5. **Exact Mod-9 Coboundary Identity & `3n - 1` Contrast (Theorem 4):**
   For the raw Collatz pushforward $(P f)(m) = f(2m) + \mathbf{1}_{m \equiv 4 \pmod 6} f((m-1)/3)$, cost $C(n) = (n+1)^{-2}$, odd-unit restriction $q(n) = \mathbf{1}_{\gcd(n,6)=1} C(n)$, and mod-9 forcing $c(m) = \mathbf{1}_{3 \nmid m} (6 \mathbf{1}_{m \equiv 2, 8 \pmod 9} - 1) C(m)$:
   - Exact two-step identity: $\frac{8}{3} (P^2 q)(m) = 6 C(m) \mathbf{1}_{m \equiv 2, 8 \pmod 9}$ for $m \ge 1$, $3 \nmid m$ (`mod9_exact_push_sq`).
   - Exact coboundary decomposition: $c(m) = g(m) + (P u)(m) - u(m)$ (`mod9_coboundary_identity`), with strictly positive source floor $g(x) \ge \frac{1}{3(x+1)^2}$ on odd units (`mod9_sourceG_pos_floor`), nonnegative summable potential $u \in \ell^1$ (`mod9_coboundaryU_nonneg_and_summable`), and exact trivial-cycle forcing $c(1) + c(4) + c(2) = 239/900$ (`mod9_trivial_cycle_forcing`).
   - Exact `3n - 1` contrast (`three_n_minus_one_visit_contrast`): every discount factor satisfies $r_-(x) = \frac{3x}{3x-1} > 1$, the $\{5, 7\}$ cycle has exact multiplier $9/8 > 1$, the length-7 cycle $[17, 25, 37, 55, 41, 61, 91]$ has multiplier $> 1$, and the discounted visit sum at $5$ diverges.

---

## 2. Proof Architecture & Key Technical Innovations

### 2.1 Scale-$3^n$ Localization and Finite-Support Transport
Set $R_n(y) = \mathbf{1}_{y \text{ odd}} \rho_n(y) / y$, $b_n = R_{n+1} - R_n$, and discounted pushforward $(A f)(y) = \sum_{x \text{ odd},\, U x = y} r(x) f(x)$ with $r(x) = \frac{3x}{3x+1} \in (0, 1)$.
- Exact recurrences $R_{n+1} = A R_n$ (`syrRecip_step`) and $b_{n+1} = A b_n$ (`syrRecipDiff_step`) follow from the ternary Syracuse density transfer equation (`syrDensity_step`).
- Cutting at scale $3^n$ via $E_n = \mathbf{1}_{y \ge 3^n} b_n$ and $D_n = A E_n - E_{n+1}$ yields the exact localization $D_n = \mathbf{1}_{y < 3^{n+1}} A E_n$ (`locSource_eq_ite`), so every source $D_n$ is **finitely supported** on odd integers $< 3^{n+1}$, and
  $$b_n = E_n + \sum_{m < n} A^{n - 1 - m} D_m \qquad (\text{\texttt{syrRecipDiff\_decomp}}).$$
- Splitting the sum for $\|D_n\|_1$ at $3^{4(n+1)}$ combines Wave 6B's superpolynomial $L^1(\mathbb{Z}_3)$ convergence (`tao_prop_1_14`) on $[3^n, 3^{4(n+1)})$ with the pointwise bound $\rho_n \le 2^n$ (`syrDensity_le_two_pow`) and the reciprocal tail beyond $3^{4(n+1)}$ to prove $\sum_n \|D_n\|_1 < \infty$ (`source_l1_summable`). Period-by-period summation yields $\|E_n\|_2^2 \le 24 (2/3)^n$ (`exterior_l2_decay`).

### 2.2 Unconditional Uniform Atom Floor ($\beta > 0$)
Rather than assuming an external density floor, we prove `syracuse_density_uniform_unit_floor` directly inside the repository:
1. Build growing block lengths $m_k = h_0 + k$ and cumulative scales $L_0 = 100 h_0$, $L_{k+1} = L_k + m_k$.
2. On each block, apply Wave 32B's `grouped_transport_sup_bound` with real back-offset threshold $m_k^7$ and Wave 6B's `tao_prop_1_14` (at exponent $A = 6$) to obtain a telescoping ratio bound $\rho_{L_{k+1}} \ge (1 - \epsilon_k) \rho_{L_k}$ with $\sum_k \epsilon_k < \infty$.
3. Anchor the base scale $L_0$ by a 1-step primitive-root lift using `two_pow_surj_mod_pow` (for the primitive root $2$ modulo $3^m$), showing every unit residue mod $3^{L_0}$ receives strictly positive mass at depth $L_0$.
4. Propagate down to all intermediate scales $1 \le n \le L_k$ by projectivity (`syrDensityMod_proj_sum`).

### 2.3 Ruling Out Signed Cancellation in the Converse of Theorem 2
Suppose some orbit diverges (`¬ BddAbove (range (Collatz.iter · n₀))`). Stepping once to an odd unit $x_1 = U(n_0 / 2^{v_2(n_0)})$ on the same divergent orbit:
- Wave 31B's `divergent_odd_reciprocal_summable` ($\sum_i 1/U^i x_1 < \infty$) implies $r_\infty(x_1) = \prod_{i \ge 0} r(U^i x_1) > 0$.
- By Fatou/monotonicity $H(U x) \ge r(x) H(x)$ and our unconditional atom floor $H(x_1) \ge \beta / x_1 > 0$, we obtain $\liminf_k H(U^k x_1) \ge r_\infty(x_1) H(x_1) > 0$.
- Dominated convergence along the eventual-coalescence component $\mathcal{C}$ identifies this strictly positive limit $L_{\mathcal{C}} = \lim_k H(U^k x_1) = \sum_{m \ge 0} \sum_{z \in \mathcal{C},\, z < 3^{m+1}} D_m(z) r_\infty(z) > 0$, which is also the limiting component mass of the transported sum $T_n = \sum_{m < n} A^{n-1-m} D_m$.
- Fixing $M$ so $\sum_{m \ge M} \|D_m\|_1 < L_{\mathcal{C}} / 4$, the head support $P_n$ has uniformly bounded cardinality $|P_n| \le N_M$, while outside $P_n$ the mass of $T_n$ is bounded by the tail $\le L_{\mathcal{C}} / 4$. Applying Cauchy–Schwarz directly to $T_n$ on $P_n$ forces $\|T_n\|_2 \ge L_{\mathcal{C}} / (4 \sqrt{N_M}) > 0$ for all large $n$, contradicting $\mathcal{E}_n \to 0$ once $\|E_n\|_2 \to 0$.

### 2.4 Strong $\ell^2$ Convergence of the Cycle Projection (Theorem 3)
- Exact induction on $Q - A = Q(1 - r)$ proves `undiscPushIter_syrRecip_zero_eq`:
  $$Q^n R_0 = R_n + \sum_{j < n} Q^{n-j} \Lambda_j, \qquad \Lambda_j = (1 - r) R_j.$$
- Telescoping $(1 - r(U^k z)) r_k(z) = r_k(z) - r_{k+1}(z)$ together with the exterior bound $(1 - r(x)) |E_j(x)| \le 2^j / x^2$ gives $\sum_j \|\Lambda_{j+1} - \Lambda_j\|_1 < \infty$, hence $\Lambda \in \ell^1$ and $\|\Lambda_j - \Lambda\|_1 \to 0$.
- Summing `syrRecipDiff_decomp` over depths proves $R_n / n \to 0$ in $\ell^2$ via orthogonality on nonrepeating orbits and Cesàro decay of $r_k(z) \to 0$ on eventually periodic orbits.
- For each point mass $\delta_z$, $(1/n) \sum_{k=1}^n Q^k \delta_z$ converges in $\ell^2$ to $0$ (at rate $n^{-1/2}$) if $U^k z$ is nonrepeating, or to $\frac{1}{|C|} \mathbf{1}_C$ (at rate $O(1/n)$) if $z$ enters cycle $C$. Finite-support approximation in $\ell^1(\Lambda)$ yields strong $\ell^2$ convergence $W_n \to \Pi(\Lambda)$, and the uniform atom floor guarantees $M_C \ge \Lambda(y) \ge \beta / (y(3y+1)) > 0$ on every odd cycle.

---

## 3. Complete Public Theorem Inventory (42 Theorems)

| Section | Public Theorem | Mathematical Content |
|---|---|---|
| 1 | `syrDensityMod_zero`, `syrDensity_zero` | Base case $\rho_0 \equiv 1$ |
| 1 | `syrDensityMod_nonneg`, `syrDensity_nonneg` | Nonnegativity $\rho_n \ge 0$ |
| 1 | `syrDensityMod_zero_of_dvd_three`, `syrDensity_zero_of_dvd_three` | Vanishing $\rho_n(y) = 0$ when $n \ge 1$ and $3 \mid y$ |
| 1 | `syrDensity_step_exp`, `syrDensity_step` | Exact ternary Syracuse transfer equation for $\rho_{n+1}$ |
| 1 | `rDisc_ratio_eq` | Exact ratio identity $r(x)/x = (3 / 2^{v_2(3x+1)}) / U(x)$ |
| 1 | `syrRecip_step_hasSum`, `syrRecip_step` | Exact discounted pushforward $R_{n+1} = A R_n$ |
| 1 | `syrRecipDiff_step_hasSum`, `syrRecipDiff_step` | Exact increment pushforward $b_{n+1} = A b_n$ |
| 1 | `syrDensity_le_two_pow`, `syrDensityMod_le_two_pow`, `abs_syrDiff_le` | Pointwise bounds $\rho_n \le 2^n$ and $|\Delta_n| \le 3 \cdot 2^n$ |
| 1 | `locSource_eq_ite`, `locSource_eq_zero_of_ge`, `locSource_eq_zero_of_even` | Exact finite-support localization $D_n = \mathbf{1}_{y < 3^{n+1}} A E_n$ |
| 1 | `discPush_eq_sum_of_support_lt`, `discPushIter_eq_sum_of_support_lt` | Finite-sum formulas for $A$ and $A^k$ on finitely supported inputs |
| 1 | `syrRecipDiff_decomp` | Exact decomposition $b_n = E_n + \sum_{m < n} A^{n-1-m} D_m$ |
| 1 | `source_l1_summable` | Global $\ell^1$ summability $\sum_{n \ge 0} \|D_n\|_1 < \infty$ |
| 1 | `exterior_l2_decay` | Geometric exterior decay $\|E_n\|_2^2 \le 24 (2/3)^n$ |
| 2 | `syracuse_density_uniform_unit_floor` | Unconditional uniform atom floor $\exists \beta > 0, \rho_n(y) \ge \beta$ on units |
| 2 | `deterministic_visit_bound` | Uniform discounted visit bound $\sup_z \sum_{j \ge 0} (A^j \delta_z)(y) \le C_y$ |
| 2 | `syracuse_density_pointwise_abs_summable` | Theorem 1A: $\sum_n |\rho_{n+1}(y) - \rho_n(y)| < \infty$ at every odd $y$ |
| 2 | `syracuse_density_pointwise_limit_exists` | Theorem 1B: pointwise limit $h(y) = \lim_n \rho_n(y)$ exists and $h(y) \ge \beta > 0$ on odd units |
| 3 | `escape_energy_limit_exists` | Theorem 2A: $\exists L,\ \lim_{n \to \infty} \mathcal{E}_n = L$ |
| 3 | `escape_energy_vanishes_iff_all_orbits_bounded` | Theorem 2B: $\mathcal{E}_n \to 0 \iff$ every positive `Collatz.iter` orbit is bounded |
| 4 | `undiscPushIter_syrRecip_zero_eq` | Equation (28): $Q^n R_0 = R_n + \sum_{j < n} Q^{n-j} \Lambda_j$ |
| 4 | `cycle_projection_strong_l2_convergence` | Theorem 3A: strong $\ell^2$ convergence $W_n \to \Pi(\Lambda)$ |
| 4 | `cycleProjLim_pos_iff_isPeriodicOdd` | Strict positivity $\Pi(\Lambda)(y) > 0 \iff y$ is odd-Syracuse periodic |
| 4 | `cycleEnergy_tendsto_limit` | $\mathcal{C}_n \to \sum_{y > 1 \text{ odd}} \Pi(\Lambda)(y)^2$ |
| 4 | `cycle_projection_vanishes_iff_no_nontrivial_cycles` | Theorem 3B: $\mathcal{C}_n \to 0 \iff$ no nontrivial positive `Collatz.iter` cycles |
| 4 | `collatz_conjecture_iff_escape_and_cycle_energy_vanish` | Crown-jewel corollary: `Collatz.Conjecture` $\iff (\mathcal{E}_n \to 0) \land (\mathcal{C}_n \to 0)$ |
| 5 | `mod9_exact_push_sq` | Exact identity $\frac{8}{3} (P^2 q)(m) = 6 C(m) \mathbf{1}_{m \equiv 2, 8 \pmod 9}$ |
| 5 | `mod9_trivial_cycle_forcing` | Exact trivial-cycle forcing $c(1) + c(4) + c(2) = 239 / 900$ |
| 5 | `mod9_coboundary_identity` | Theorem 4A: exact coboundary $c = g + P u - u$ on $3 \nmid m$ |
| 5 | `mod9_sourceG_pos_floor` | Theorem 4B: strict source floor $g(x) \ge \frac{1}{3(x+1)^2}$ on odd units |
| 5 | `mod9_coboundaryU_nonneg_and_summable` | Theorem 4C: $u \ge 0$ and $\sum_m u(m) < \infty$ |
| 5 | `three_n_minus_one_visit_contrast` | Theorem 4D: `3n - 1` expansion ($r_- > 1$, $\{5, 7\}$ multiplier $9/8$, `17`-cycle, diverging visit sum) |

---

## 4. Exact Rational Verification & Verification Metrics

- **Python verification (`scripts/wave34_34a.py`):** Exited with status `0`. Verified exact rational `syrLaw` distributions for $n \le 5$, $R_{n+1} = A R_n$, $D_n = A E_n - E_{n+1} = \mathbf{1}_{y < 3^{n+1}} A E_n$, $b_n = E_n + \sum_{m < n} A^{n-1-m} D_m$, $c = g + P u - u$ with $c(1) + c(4) + c(2) = 239/900$, and the `3n - 1` cycle multipliers $q_{\{5,7\}} = 9/8$ and $q_{17} > 1$.
- **Lean 4 kernel verification:**
  - Command: `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave34/DecoupledEscapeEnergyAndCycleProjection.lean`
  - Result: **exit status `0`, `0` errors, `0` warnings**, `0` `sorry` / `admit` / `native_decide`, strictly targeted imports (`Collatz.Wave31.DivergentSummabilityAndAffineDefects`, `Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence`).
  - Wall-clock compile time: **`2m25.09s`** (user `140.89s`, sys `3.81s`).
  - Peak RSS: **`7,820,936 KB`** (`7.46 GB`, within `12G` cap).
  - EOF `#print axioms` audit: all **42** public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
