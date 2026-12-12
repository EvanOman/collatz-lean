# Wave 36A: Divergent-Component Logarithmic Density, Exact $\ell^2(n^\alpha)$ Admissibility Threshold, Phase-Slice Structural Rigidity, & Three-Coordinate Diagonal Ratio Lock

**Module:** `Collatz/Wave36/DivergentLogDensityAndThreeCoordinateRigidity.lean`  
**Verification script:** `scripts/wave36_36a.py`  
**Status:** Kernel-verified in Lean 4 (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, targeted imports only). `Collatz.Conjecture` remains **open**.

---

## 1. Executive Summary

Building directly on Wave 31B's unconditional divergent reciprocal tail bound, Wave 34A's uniform ternary unit floor ($\rho_n(y) \ge \beta > 0$ on units), and Wave 35A's global harmonic conservation and phase-slice Fatou equality, this module kernel-verifies three pillars of global arithmetic and spectral rigidity for any hypothetical divergent Syracuse component $B$:

### Pillar 1 — Non-Summability, Strictly Positive Lower Logarithmic Density, Exact $\ell^2(n^\alpha)$ Threshold, & Escape-Defect Bridge

For a hypothetical divergent component $B \in \mathrm{DivComp}$, define the canonical odd weight and full-$\mathbb{N}$ witness
$$w_B(x) := \mathbf{1}_{x \in B}\frac{R_\infty(x)}{x}, \qquad f_B(n) := \mathbf{1}_{n > 0}\, 2^{-v_2(n)} w_B\!\left(\frac{n}{2^{v_2(n)}}\right),$$
satisfying $0 \le f_B(n) \le 1/n$, $2 f_B(2r) = f_B(r)$, $2 f_B(2r-1) = 3 f_B(3r-1)$ (`divWitness_spec`), and exact $k$-step backward-fiber mass (`divWeight_backward_fiber_hasSum`):
$$\sum_{\substack{x \text{ odd}\\ U^k x = y}} w_B(x) = w_B(y)\,\rho_k(y) \qquad (y \in B,\ k \ge 0).$$

1. **Failure of $\ell^1$ summability (`divergent_witness_not_summable`):** Taking $y_1 = U r \in B$ (so $3 \nmid y_1$ and $y_1$ is non-periodic), the inverse generations $G_k = \{x \text{ odd} : U^k x = y_1\}$ are pairwise disjoint and each carries $w_B$-mass $\ge w_B(y_1)\beta > 0$ for every $k \ge 1$. Hence
   $$w_B \notin \ell^1 \qquad \text{and} \qquad f_B \notin \ell^1.$$
2. **Logarithmic lower bound & strictly positive lower logarithmic density (`divergent_witness_log_lower_bound`, `divergent_component_pos_lower_log_density`):** Using an unconditional tilted exponential moment bound
   $$\sum_{\substack{x \text{ odd}\\ U^k x = y}} 3^k \left(\frac{3}{4}\right)^{S_k(x)} \le 9^k$$
   and a Markov cutoff at $S_k(x) \ge 6k + L_0$ (with $(2/3)^6 \cdot 9 = 64/81 < 1$), every generation $G_k$ ($k \ge 1$) retains at least $\frac{1}{2} w_B(y_1)\beta$ of $w_B$-mass inside $[1, M_0 \cdot 64^k]$. Summing over disjoint generations $1 \le k \le \lfloor \log_{64}(X/M_0) \rfloor$ proves unconditionally:
   $$\exists\, c_B > 0,\ \exists\, C \in \mathbb{R},\ \forall X \ge 1,\quad \sum_{n=1}^X f_B(n) \ge \sum_{x=1}^X w_B(x) \ge c_B \log X - C.$$
   Consequently, every hypothetical divergent component $B$ has strictly positive lower logarithmic density, both on odd integers (`inDivComp B`) and on all positive integers (`inFullDivComp B`):
   $$\liminf_{X \to \infty} \frac{1}{\log X} \sum_{\substack{1 \le n \le X\\ n \in B}} \frac{1}{n} \ge \frac{c_B}{2} > 0.$$
3. **Exact $\ell^2(n^\alpha)$ admissibility threshold & logarithmic endpoint (`divergent_witness_weighted_l2_threshold`, `divergent_witness_weighted_l2_log_endpoint`):** Combining the logarithmic lower bound with Finset Cauchy–Schwarz gives $\sum_{n=1}^X n f_B(n)^2 \ge c_1 \log X$ eventually, and super-dyadic block condensation on $(2^{M^j}, 2^{M^{j+1}}]$ (for $\beta \ge -1$) plus dyadic condensation on $[2^k, 2^{k+1})$ (for $\beta < -1$) proves the complete sharp thresholds:
   $$\sum_{n=1}^\infty n^\alpha f_B(n)^2 < \infty \iff \alpha < 1, \qquad \sum_{n=1}^\infty n (\log(n+2))^\beta f_B(n)^2 < \infty \iff \beta < -1.$$
   Together with Wave 35B's `subcritical_weighted_l2_no_gap` (which rules out any spectral gap for $I - P$ whenever $\alpha \le 1$), this seals the $\ell^2(n^\alpha)$ weighted spectral-gap phase diagram: the canonical witness $f_B$ lives strictly in $\alpha < 1$, outside every coercive regime $\alpha > 1$.
4. **Global escape-defect bridge (`divergent_escape_defect_dirichlet_bridge`):** For `escapeDefectFrac` $c_o := \bigl(\sum_{B \text{ div}} F_B\bigr) / \log(4/3)$, we prove $0 \le c_o \le 1/2$,
   $$\sum_{\substack{y \ge 1\\ y \text{ odd}}} \frac{h(y)}{y(3y+1)} = \log\!\left(\frac{4}{3}\right)\!\left(\frac{1}{2} - c_o\right),$$
   and $c_o = 0 \iff$ every positive orbit of `Collatz.iter` is bounded.

---

### Pillar 2 — Phase-Slice Structural Rigidity ($\mu_t$ vs $\nu_t$, Sibling $3$-Adic Isometry, & $2/7 \le P(t-1)/P(t) \le 11/7$)

For a divergent component $B$ with basepoint $r \in B$, define the bi-infinite phase slices $S_t(r) := \{x \text{ odd} : \exists a, b \in \mathbb{N},\ b - a = t \wedge U^a x = U^b r\}$ ($t \in \mathbb{Z}$), total slice mass $P_B(t) := \sum_{x \in S_t(r)} w_B(x)$, unweighted probability measure $\mu_t(\{x\}) := \mathbf{1}_{x \in S_t(r)} w_B(x) / P_B(t)$, and $h$-weighted probability measure $\nu_t(\{x\}) := \mathbf{1}_{x \in S_t(r)} w_B(x) h(x) / F_B$.

1. **Bi-infinite Fatou equality, finite positive slice mass, & conserved $h$-flow (`phase_slice_fatou_eq_int`, `phaseMass_spec`, `h_weighted_flow_pushforward_and_ray_concentration`):**
   For every $t \in \mathbb{Z}$, $\sum_{y \in S_t(r)} w_B(y) h(y) = F_B$, $0 < P_B(t) < \infty$, $P_B(t - 1) = \sum_{y \in S_t(r)} w_B(y) \rho_1(y)$, $U_* \nu_t = \nu_{t+1}$, and along the forward ray $r_t = U^t r$:
   $$\lim_{t \to \infty} \nu_t(\{r_t\}) = 1.$$
2. **Sibling geometric weights & non-concentration of $\mu_t$ (`sibling_fiber_geometric_weights`, `unweighted_phase_atom_le_three_fourths`):**
   Every nonempty odd fiber $U^{-1}(y)$ ($3 \nmid y$) is bijectively enumerated by $x_j = (2^{a_0(y) + 2j} y - 1)/3$ ($a_0(y) \in \{1, 2\}$, $x_{j+1} = 4x_j + 1$), with exact conditional fiber probability $\Pr(j \mid y) = 3 / 4^{j+1}$. Consequently, for every $t \in \mathbb{Z}$ and every $x \in S_t(r)$,
   $$\mu_t(\{x\}) \le \frac{3}{4}.$$
   In particular, $\mu_t(\{r_t\}) \le 3/4$ for all $t \ge 0$: unlike $\nu_t$, the unweighted measure $\mu_t$ always keeps at least $1/4$ of its mass off the forward ray.
3. **Sibling $3$-adic isometry & exact mod-$3^m$ bounds (`padicValNat_three_four_pow_sub_one`, `sibling_three_adic_valuation_isometry`, `phase_slice_mod_three_pow_bounds`):**
   From Lifting The Exponent $v_3(4^d - 1) = 1 + v_3(d)$ ($d \ge 1$), every nonempty fiber satisfies the exact $3$-adic isometry
   $$v_3(x_j - x_i) = v_3(j - i) \qquad (i < j),$$
   so $x_j \bmod 3^m$ permutes $\mathbb{Z}/3^m\mathbb{Z}$ with period $3^m$. Summing the geometric weights over each residue class yields, for every $m \ge 1$, every $t \in \mathbb{Z}$, and every residue $b$,
   $$\frac{3}{4^{3^m} - 1} \le \mu_t(b \bmod 3^m) \le \frac{3 \cdot 4^{3^m - 1}}{4^{3^m} - 1}.$$
4. **Mod-$3$ cyclic hull & exact universal step-ratio bounds (`phase_slice_mod_three_hull`, `phase_slice_ratio_bounds`):**
   Because $x_{j+1} = 4x_j + 1 \equiv x_j + 1 \pmod{3}$, the mod-$3$ distribution $(\mu_t(0), \mu_t(1), \mu_t(2))$ lies in the convex hull of the three cyclic rotations of $\frac{1}{21}(16, 4, 1)$, whose $\rho_1$-expectations are exactly $\frac{2}{7}, \frac{8}{7}, \frac{11}{7}$. Hence for EVERY $t \in \mathbb{Z}$,
   $$\frac{2}{7} \le \frac{P_B(t - 1)}{P_B(t)} \le \frac{11}{7}.$$

---

### Pillar 3 — Three-Coordinate Diagonal Ratio Lock, Uniform Discount Floor & Slice Entropy Bridge, & $-1$ Ternary Shadow Spike

1. **Real Bernstein height & three-coordinate diagonal lock (`bernsteinHeight_eq_syrCInfty`, `bernsteinHeight_step`, `three_coordinate_dyadic_ratio_lock`, `three_coordinate_diagonal_incompatibility_package`):**
   Define $Q(x) := x / R_\infty(x)$. On every divergent odd $x \in B$, $Q(x)$ agrees with Wave 24C's `syrCInfty x`, satisfies the exact Bernstein series and reciprocal weight identities
   $$Q(x) = x + \sum_{j=0}^\infty \frac{2^{S_j(x)}}{3^{j+1}} = \frac{1}{w_B(x)}, \qquad Q(U x) = \frac{3}{2^{a(x)}} Q(x),$$
   and synchronous coalescence within any phase slice $S_t(r)$ locks every pair onto one multiplicative dyadic lattice:
   $$\forall t \in \mathbb{Z},\ \forall x, y \in S_t(r),\ \exists z \in \mathbb{Z},\quad Q(x) = 2^z\, Q(y).$$
   Along the forward ray $r_t = U^t r$, this holds simultaneously with the linear ternary spike $h(r_t) / r_t \to F_B$ and exact ratio tracking $h(r_{t+1}) / h(r_t) - 3 / 2^{a(r_t)} \to 0$.
2. **Uniform discount floor, exact single-slice Shannon entropy equivalence, & positive-phase bridge (`rDiscInf_uniform_pos_floor_of_divergent`, `slice_log_moment_iff_shannon_entropy`, `syr_log_drift_eq`, `syrOp_val_sub_two_eq`, `phase_mass_abel_sum_eq`, `positive_phase_summable_iff_finite_slice_entropy_of_bounded_discrepancy`):**
   - **Unconditional:** From Wave 31B's `divergent_shortcut_reciprocal_tail_bound` at $L = 0$, there is a universal constant $c_R = \exp(-8\rho/(1-\rho)) > 0$ such that $c_R \le R_\infty(x) \le 1$ for every divergent odd $x$. Hence $-\log \mu_t(x) = \log x + O_t(1)$ uniformly on $S_t(r)$, proving unconditionally for every $t \in \mathbb{Z}$:
     $$\sum_{x \in S_t(r)} w_B(x)\log x < \infty \iff H(\mu_t) := \sum_{x \in S_t(r)} \bigl(-\mu_t(x)\log \mu_t(x)\bigr) < \infty.$$
   - **Unconditional drift & Abel identities:** We verify $\log x - \log(U x) = a(x)\log 2 - \log 3 - \log(1 + 1/(3x))$, the exact mean-zero fiber drift $L(a - 2)(y) \in \{0, 2/3, -2/3\}$ on $y \bmod 3 \in \{0, 1, 2\}$, and the exact Abel first-moment identity $\sum_{t < N} P_B(t) = \sum_{s=1}^N s(P_B(s-1) - P_B(s)) + N P_B(N)$ with $P_B(s-1) - P_B(s) = \sum_{y \in S_s} w_B(y)\chi_3(y)$.
   - **Conditional positive-phase bridge:** Assuming uniform $O(1)$ boundedness in $X$ of the logarithmic cutoff discrepancy $|M_0(X) - \log(4/3)\, A(X)|$, we deduce $\sum_{t \ge 0} P_B(t) < \infty \iff H(\mu_0) < \infty$. (Formalizing the full joint-affine last-crossing cutoff bound that discharges this discrepancy hypothesis unconditionally is left for future work.)
3. **$-1$ ternary shadow spike contrast (`minus_one_shadow_spike_lower_bound`):**
   By induction using the exact preimage $x = 4 \cdot 3^n - 1 \equiv 2 \cdot 3^n - 1 \pmod{3^n}$ with $a(x) = 1$ and $U x = 2 \cdot 3^{n+1} - 1$, we prove unconditionally for all $n \ge 0$:
   $$\rho_n(2 \cdot 3^n - 1) \ge \left(\frac{3}{2}\right)^n,$$
   and for $n \ge 1$, $\rho_n(2 \cdot 3^n - 1) \ge \bigl((2 \cdot 3^n - 1)/2\bigr)^{1 - \log 2 / \log 3}$ (exponent $1 - \log_3 2 \approx 0.36907$), contrasting sharply with the linear $F_B \cdot r_t$ spike forced on divergent rays.

---

## 2. Exact Arithmetic Verification (`scripts/wave36_36a.py`)

`scripts/wave36_36a.py` independently verifies all finite exact integer and rational identities with `fractions.Fraction`:
- LTE $v_3(4^d - 1) = 1 + v_3(d)$ for $1 \le d \le 120$ and sibling isometry $v_3(x_j - x_i) = v_3(j - i)$ across $11{,}583$ sibling pairs plus mod-$3^1, 3^2, 3^3$ bijections;
- Exact mod-$3^m$ geometric weights ($m = 1 \dots 4$), the $(16, 4, 1)/21$ mod-$3$ cyclic hull, and the sharp ratio set $\{2/7, 8/7, 11/7\}$;
- Exact fiber drift expectation $L(a - 2)(y) = (0, 2/3, -2/3)$;
- Exact finite-depth Bernstein height identity $Q_K(x) = x / R_K(x) = (2^{S_K}/3^K) U^K x = x + \sum_{j < K} 2^{S_j}/3^{j+1}$ and dyadic ratio lock $Q_K(x_1)/Q_K(x_2) = 2^{S_K(x_1) - S_K(x_2)}$ across $486$ synchronously coalescing depth-2 pairs;
- Exact rational transfer table for $\rho_n$ at depths $n = 1 \dots 5$, verifying $\rho_n(2 \cdot 3^n - 1) / (3/2)^n \in \{1.3333, 1.3968, 1.4212, 1.4358, 1.4456\}$ and confirming $-1 \bmod 3^n$ is the unique global maximizer at every depth $1 \dots 5$.

---

## 3. Lean Kernel Verification & Axiom Hygiene

- **File:** `Collatz/Wave36/DivergentLogDensityAndThreeCoordinateRigidity.lean`
- **Public theorems:** 49 theorems, all checked by `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, targeted imports only.**
- **Honest status:** Every theorem proved here is either an unconditional structural constraint on any hypothetical divergent component, a sharp spectral admissibility boundary, or an exact reformulation. `Collatz.Conjecture` remains open.
