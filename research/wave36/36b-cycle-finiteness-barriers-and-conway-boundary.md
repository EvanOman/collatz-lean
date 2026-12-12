# Wave 36B: Cycle-Finiteness Barriers, Absolute-Fourier & Switch-Carry Obstructions, Bernstein $\mathrm{Basin}(1)$, De Mol's $2$-Tag Simulation, & Modulus-$2$ Negative-Drift Classification

**Module:** `Collatz/Wave36/CycleFinitenessBarriersAndConwayBoundary.lean`  
**Verification script:** `scripts/wave36_36b.py`  
**Status:** Kernel-verified in Lean 4 (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, targeted imports only). `Collatz.Conjecture` remains **open**.

---

## 1. Executive Summary

This module kernel-verifies three complementary pillars delineating what pure local, Fourier, Raney, $2$-adic, and modulus-$2$ methods can and cannot achieve on generalized $qx + d$ cycles and the Collatz totality boundary, anchored directly to frozen `Collatz.Statement`:

### Pillar 1 — Reduced Rational-Cycle Denominators, Simultaneous Fixed-$d$ Finiteness, & Sharp Counterexamples

For a positive valuation word $a = (a_0, \dots, a_{K-1})$ with $S = \sum_j a_j$, partial sums $S_j = \sum_{i < j} a_i$, cycle numerator $Q_q(a) = \sum_{j < K} q^{K-1-j} 2^{S_j}$, signed denominator $D_q(a) = 2^S - q^K$, and reduced denominator
$$b_q(a) := \frac{|D_q(a)|}{\gcd(|D_q(a)|,\, Q_q(a))}:$$

1. **Exact rotation identity & divisibility characterization (`general_cycle_rotation_identity`, `reduced_denom_dvd_iff_integer_cycle`):**
   For every odd $q > 0$, odd $d \in \mathbb{Z}$, and positive valuation word $a$, $a$ realizes a positive odd integer cycle $q x_i + d = 2^{a_i} x_{i+1}$ (`RealizesCycle q d a`) if and only if
   $$b_q(a) \mid |d| \qquad \text{and} \qquad d \cdot (2^S - q^K) > 0.$$
   When this holds, the exact cycle vertices are $x_i = d\, Q_q(\sigma^i a) / D_q(a)$.
2. **Simultaneous fixed-$d$ equivalence on the ceiling corridor (`min_reduced_denom_tendsto_iff_all_fixed_d_finitely_many`):**
   On the primitive ceiling corridor $\mathrm{primCorridor}(K)$ ($S = \lceil K \log_2 3 \rceil$, $3^K < 2^S < 2 \cdot 3^K$), the minimum reduced denominator $\min_{a \in \mathrm{primCorridor}(K)} b_3(a)$ diverges to $\infty$ as $K \to \infty$ if and only if **every** positive odd $d$ admits only finitely many primitive ceiling-corridor $3x + d$ cycles. Proving $\min b_3(a) \to \infty$ therefore simultaneously resolves cycle finiteness across all fixed odd shifts $3x + d$.
3. **Valid Raney bound & two sharp counterexamples (`valid_raney_upper_bound`, `raney48_strict_counterexample`, `two_three_subgroup_mod_65_not_cyclic`, `valid_raney_upper_bound_and_counterexamples`):**
   - **Valid upper bound:** Every nonempty Raney word $a$ with $2^S < 2 \cdot 3^K$ satisfies $Q_3(a) < 2K \cdot 3^{K-1}$.
   - **Sharp counterexample to $Q_3(a) \le K \cdot 3^{K-1}$:** At $(K, S) = (48, 77)$ ($S = \lceil 48 \log_2 3 \rceil$), the Sturmian/Christoffel word `raney48` ($a_j = \lfloor 77(j+1)/48 \rfloor - \lfloor 77j/48 \rfloor$) is primitive and **strictly** Raney yet satisfies $Q_3(\text{raney48}) > 48 \cdot 3^{47}$ (ratio $\approx 1.002942$).
   - **Non-cyclic subgroup counterexample:** At $(K, S) = (20, 32)$ ($S = \lceil 20 \log_2 3 \rceil$), $65 \mid 2^{32} - 3^{20}$ and $\langle 2, 3 \rangle \subset (\mathbb{Z}/65\mathbb{Z})^\times$ has order $48$ with maximum element order $12$, so $\langle 2, 3 \rangle$ is **not cyclic**, ruling out cyclic-generator assumptions modulo composite divisors of $2^S - 3^K$.
4. **Certified control cycles (`eight_control_cycles_realized`):**
   All eight classic control cycles across $3x + 1$ ($1$), $3x - 1$ ($5, 17$), $3x + 5$ ($19, 23, 187$), and $5x + 1$ ($13, 17$) are kernel-certified via `reduced_denom_dvd_iff_integer_cycle`, including the length-$17$ ceiling-corridor $3x + 5$ cycle at $187$ ($D = 2^{27} - 3^{17} = 5{,}077{,}565 = 5 \cdot 1{,}015{,}513$, reduced denominator $b = 5$).

---

### Pillar 2 — Absolute-Fourier Energy Barrier & Switch-Carry Block Equidistribution

1. **Four-fold $2$-adic carry contraction & additive-energy bound (`bernoulli_four_fold_carry_bound`, `four_fold_collision_count_bound`, `additive_energy_bound`):**
   In the Bernoulli($p$) binary-word model on $\{0, 1\}^S$, any odd-triangular $2$-adic map $X$ satisfies the four-fold collision bound
   $$\mathbb{E}_p\!\bigl[\mathbf{1}_{X(b_1) + X(b_2) \equiv X(b_3) + X(b_4) \pmod{2^S}}\bigr] \le \left(\frac{1 + (1 - 2p)^4}{2}\right)^S.$$
   Applying this to the $2$-adic encoding of $Q_3(a)$ bounds the additive energy $E(A)$ of $Q_3$ on any corridor family $A$ of $(K, S)$ words.
2. **Parseval, $L^1$–$L^2$–$L^4$ interpolation, & exponential absolute-Fourier barrier (`expSum_second_moment`, `l1_l2_l4_interpolation`, `absolute_fourier_energy_barrier`, `absolute_fourier_explicit_barrier`, `absolute_fourier_exponential_barrier`):**
   Combining the additive-energy upper bound with Parseval and the $L^1$–$L^2$–$L^4$ inequality forces an unconditional exponential lower bound on the mean absolute Fourier mass of $F(t) = \sum_{a \in A} e(t\, Q_3(a)/D)$ ($D = 2^S - 3^K$). For any polynomial-density Raney ceiling-corridor family ($\binom{S}{K} \le S^c |A|$), once $S \ge S_0(c)$:
   $$\frac{1}{D} \sum_{t \in \mathbb{Z}/D\mathbb{Z}} |F(t)| \ge 2^{S/50},$$
   backed by the certified rational entropy margin $17 \cdot \bigl((1 + (131/500)^4)/2\bigr)^{100} \le (63/100)^{63}(37/100)^{37}$ (limiting exponent $\frac{1 - H_2(p) - \log_2(1 + (1 - 2p)^4)}{2} \approx 0.021638 > \frac{1}{50}$ at $p = \log 2 / \log 3$). Any pure triangle-inequality / absolute-Fourier cycle-counting method therefore fails exponentially.
3. **Switch-carry block equidistribution for growing CRT moduli (`switch_carry_equation`, `switch_carry_nonzero_seventh`, `carry_vector_injective`, `block_phase_moment_bound`, `switch_subset_sums_cover`, `switch_pair_linearity`, `switch_carry_block_equidistribution`, `switch_carry_equidistribution_instance`):**
   For any modulus $m$ coprime to $6$ and $g = 4/3 \in (\mathbb{Z}/m\mathbb{Z})^\times$, the centered residues $x_j = (t g^j)_{\mathrm{minAbs}}$ satisfy the exact carry equation $3 x_{j+1} - 4 x_j = m c_j$ ($c_j \in \{-3, \dots, 3\}$), with $c_j \ne 0 \implies \max(|x_j|, |x_{j+1}|) \ge m/7$ and phase contraction $\cos^2(\pi/7) \le 6/7$. Carry vectors of length $L \ge \log_4 m$ uniquely determine the frequency $t$, proving full subset-sum coverage on $\mathbb{Z}/m\mathbb{Z}$ and showing that $Q_3(a) \bmod m$ attains **every** residue class on primitive strict-Raney ceiling-corridor switch words (explicitly for every $m \le 4^{10}$ coprime to $6$ once $K \ge 6165$). Pure modular obstructions coprime to $6$ therefore cannot separate $Q_3(a) \equiv 0 \pmod{m}$ from other residues on the ceiling corridor.

---

### Pillar 3 — Bernstein $\mathrm{Basin}(1)$, De Mol's $2$-Tag Simulation, & Modulus-$2$ Negative-Drift Classification

1. **Exact $2$-adic & Bernstein characterization of $\mathrm{Basin}(1)$ (`reaches_one_collatz_iff_shortcut`, `bernstein_basin_one_characterization`):**
   For every positive integer $n \ge 1$, the following five statements are kernel-proved equivalent:
   - $\exists k,\ \mathrm{Collatz.iter}\, k\, n = 1$;
   - $\exists r,\ T^r(n) = 1$;
   - $\exists r,\ \forall j,\ T^{r+j}(n) \bmod 2 = (j + 1) \bmod 2$ (eventually alternating parity tail $1, 0, 1, 0, \dots$);
   - $\exists z \in \mathbb{Z},\ \forall K,\ 2^K \mid 3\, \mathrm{parityVec}(K, n) - z$ (exact $2$-adic integrality $3\Phi(n) \in \mathbb{Z}$, with the finite quotient automaton $2 q_{K+1} = q_K + 3 b_K$ on $\{0, 1, 2, 3\}$ eliminating the $0$ and $-1$ tails);
   - $\exists r,\ 3^{\mathrm{onesCount}(r, n)} n + \mathrm{compressedCarry}(r, n) = 2^r$.
2. **De Mol's 3-symbol, deletion-$2$ tag system (`de_mol_tag_system_simulates_shortcut_collatz`, `collatz_conjecture_iff_de_mol_tag_halting`):**
   With alphabet $\{\alpha, c, y\}$ and productions $\alpha \mapsto cy$, $c \mapsto \alpha$, $y \mapsto \alpha\alpha\alpha$, unary configurations obey the exact step-count transitions
   $$\alpha^{2m} \rightsquigarrow^{2m} \alpha^m \quad (m \ge 1), \qquad \alpha^{2m+1} \rightsquigarrow^{2m+2} \alpha^{3m+2} \quad (m \ge 1),$$
   with halting state $[\alpha]$. Determinism plus terminal splitting gives the exact equivalence on frozen `Collatz.Statement`:
   $$\mathrm{Collatz.Conjecture} \iff \forall n \ge 1,\ \alpha^n \rightsquigarrow^* [\alpha] \iff \forall n \ge 1,\ \text{De Mol's tag system halts from }\alpha^n.$$
3. **Complete classification of positive-slope, modulus-$2$, negative-drift affine maps (`control_cycle_witnesses_mod2`, `modulus_two_negative_drift_classification`):**
   Every positive-integer-preserving, positive-slope, negative-drift modulus-$2$ affine map $F(2k) = ak + b$, $F(2k + 1) = ck + d$ ($a, c \ge 1$, $ac < 4$, $1 - a \le b$, $1 \le d$) falls into one of five pairs $(a, c) \in \{(1, 1), (1, 2), (2, 1), (3, 1), (1, 3)\}$:
   - **Unconditionally total (3 maps):** $(1, 0, 1, 1)$, $(1, 0, 2, 2)$, and $(2, -1, 1, 1)$ (each contracting in $1$ or $2$ steps).
   - **Canonical open case (1 map):** $(1, 0, 3, 2)$ is identically shortcut Collatz $T$, so totality is equivalent to frozen `Collatz.Conjecture`.
   - **Unconditionally non-total (every other admissible tuple):** Obstructed uniformly by explicit fixed points, $2$-cycles, odd/even invariant rays, or the certified $3n - 1$ cycle $\{5, 7, 10\}$ (plus certified $3n - 1$ cycle at $17$ and $3n + 5$ cycles at $5, 19, 23, 187$).
   In particular, the totality set for the entire negative-drift modulus-$2$ family has cardinality $3$ or $4$ and cannot be $\Pi^0_2$-complete.

---

## 2. Exact Arithmetic Verification (`scripts/wave36_36b.py`)

`scripts/wave36_36b.py` independently verifies all finite integer and rational claims with exact arithmetic (exit code `0`):
- All 8 primary control cycles (plus 5 auxiliary cycles) across $3n + 1$, $3n - 1$, $3n + 5$, and $5n + 1$: exact $Q_q(a)$, $D_q(a)$, $b_q(a)$, and cycle vertex identities;
- The $(48, 77)$ strict Raney counterexample ($Q_3(\text{raney48}) / (48 \cdot 3^{47}) \approx 1.002942 \in (1, 2)$);
- The $(20, 32)$ non-cyclic $\langle 2, 3 \rangle \subset (\mathbb{Z}/65\mathbb{Z})^\times$ witness ($|\langle 2, 3 \rangle| = 48$, max element order $12$);
- The absolute-Fourier exponent $\alpha \approx 0.021638481 > 1/50$ and exact `Fraction` entropy margin ratio $\approx 1.122820 \ge 1$;
- Switch-carry equations, seventh-bound, carry-vector injectivity, and full $\mathbb{Z}/m\mathbb{Z}$ subset-sum coverage for $m \in \{5, 7, 11, 13, 17, 25, 35, 65\}$;
- Bernstein $\mathrm{Basin}(1)$ parity-tail and finite-prefix identities on $n = 1 \dots 200$;
- De Mol's $2$-tag exact unary transitions on $n = 2 \dots 500$ and full halting match on $n = 1 \dots 100$;
- Parameter sweep across $1{,}245$ admissible negative-drift modulus-$2$ tuples ($3$ total, $1$ Collatz, $1{,}241$ explicitly obstructed).

---

## 3. Lean Kernel Verification & Axiom Hygiene

- **File:** `Collatz/Wave36/CycleFinitenessBarriersAndConwayBoundary.lean`
- **Public theorems:** 61 theorems, every single one checked by `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, zero `import Mathlib`.**
- **Honest status:** Every theorem proved here is an unconditional barrier, exact equivalence, sharp counterexample, or classification result. `Collatz.Conjecture` remains open.
