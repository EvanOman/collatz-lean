# Wave 37A — Exact Gram–Hankel Global Determinant-Ratio Equivalence & Positivity Barrier, `(z^2, z^3)` Mahler / Local Bergman Arc-Energy Rigidity, and `2`-Adic `K_{8/9}` & Mod-9 Dual Flow

## Executive Summary

`Collatz.Conjecture` remains **open**. Nothing in Wave 37A proves or disproves it. Instead, Wave 37A kernel-verifies three exact global bridges and structural barriers in Lean 4 (`v4.36.0` + Mathlib4 `v4.36.0`), anchored directly to the frozen conjecture statement (`Collatz/Statement.lean`), Wave 33A (`Collatz/Wave33/GlobalPotentialAndModNineEquivalences.lean`), and Wave 35B (`Collatz/Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean`):

1. **Pillar 1 — Exact Global Gram–Hankel Variational / Determinant-Ratio Equivalence & Universal Finite-`N` Positivity Barrier**:
   - On the Hilbert space $H = \ell^2(\mathbb{N} \oplus \mathbb{N})$ with block-diagonal bounded operator $A = \operatorname{diag}(B, J)$, positive semidefinite Gram operator $G = A^\dagger A$, probe vector $v = ((2^{-n})_{n \ge 1}, (2^{-n})_{n \ge 2})$, and moments $m_k = \langle v, G^k v \rangle$, the variational Hankel ratio
     $$\Delta_N = \inf_{\deg p \le N,\, p(0) = 1} \|p(G) v\|^2 = \frac{\det H_N}{\det M_N}$$
     converges monotonically to $\|P_{\ker G} v\|^2$ (proved elementarily via $p_N(t) = (1 - t/R)^N$, without any spectral theorem) and satisfies the exact global equivalence
     $$\mathrm{Collatz.Conjecture} \iff \lim_{N \to \infty} \Delta_N = 0 \iff \lim_{N \to \infty} \frac{\det H_N}{\det M_N} = 0.$$
   - **Exact defect decomposition**: every divergent shortcut component and every nontrivial shortcut cycle contributes a strictly positive lower bound inside $\|P_{\ker G} v\|^2$.
   - **Universal finite-`N` positivity barrier**: on **all four control maps** ($3n+1$, $3n-1$, $5n+1$, $3n+5$) and **every finite $N \in \mathbb{N}$**, the Krylov vectors $v, Gv, \dots, G^N v$ are linearly independent (via the $a \cdot 2^r$ ray asymptotic with leading coefficient $(-1/2)^k$), so every finite Hankel matrix $H_N$ is strictly positive definite (`PosDef`, $\det H_N > 0$). Thus finite-order Hankel positivity cannot distinguish `3n + 1` from the cycling control maps; only the $N \to \infty$ asymptote $\Delta_N \to 0$ separates them.
   - **Exact certified moments**:
     - $m_0 = \frac{5}{12}$,
     - $\langle v_{\mathrm{div}}, B^* B v_{\mathrm{div}} \rangle = \frac{11}{372}$ ($3n+1$), $\frac{185}{2604}$ ($3n-1$), $\frac{205901}{3637788}$ ($5n+1$), $\frac{1937}{10416}$ ($3n+5$),
     - $\langle v_{\mathrm{cur}}, J^* J v_{\mathrm{cur}} \rangle = \frac{1875811097}{240279621120}$,
     - $m_1 = \frac{8980853657}{240279621120}$.

2. **Pillar 2 — Exact `(z^2, z^3)` Mahler / Berg–Meinardus Functional Equations, Mirror-Error Equivalence & Local Bergman Arc-Energy Rigidity**:
   - For any bounded sequence $a : \mathbb{N} \to \mathbb{C}$ with $a_0 = 0$ and generating function $F_a(z) = \sum_{n \ge 1} a_n z^n$ on $|z| < 1$, exact $T$-invariance is equivalent to the four unit-disk functional equations:
     - Single `(FE)`: $z(F_a(z^3) - F_a(z^6)) = P_4^{(6)} F_a(z)$,
     - Doubling: $F_a(z) + F_a(-z) = 2 F_a(z^2)$,
     - Berg–Meinardus `(z^2, z^3)`: $3 z (F_a(z^3) - F_a(z^6)) = F_a(z^2) + \xi F_a(\xi z^2) + \xi^2 F_a(\xi^2 z^2)$ ($\xi = e^{2\pi i / 3}$),
     - Odd projection: $z(F_a(z^3) - F_a(-z^3)) = 2 P_4^{(6)} F_a(z)$.
   - Applied to $F_1(z)$ (`Basin(1)`) and $F_E(z)$ ($E = \mathbb{N}_{>0} \setminus \mathrm{Basin}(1)$): $F_1(z) + F_E(z) = z / (1 - z)$ and $\mathrm{Collatz.Conjecture} \iff F_E \equiv 0$ on $|z| < 1$.
   - **Unconditional barriers and diagnostics**:
     - Every nonempty $T$-invariant set (and explicitly the $3n-1$ `5`-cycle complement) exhibits unconditional radial $H^2$ blowup as $r \to 1^-$, and every eventually periodic binary $T$-invariant sequence is constant on $\mathbb{N}_{>0}$.
     - Using the 3-adic lifting $3^L \mid 2^{3^L} + 1$, we construct explicit binary approximate fixed points inside `Basin(1)` whose radial $L^2$ defect ratio is $\le 1 / L$ uniformly in $r \in (0, 1)$, refuting any uniform anchored spectral gap in radial $L^2$ norms.
     - **Mirror-error comparison**: for every binary $T$-invariant sequence, the logarithmic jump energy $J(X) = \sum_{n=1}^X (a_{n+1} - a_n)^2 / n$ and mirror discrepancy energy $K(X) = \sum_{k=1}^X (a_{3k+2} - a_{3k+1})^2 / k$ satisfy $J(X) \le 3 K(X)$ and $K(X) \le 4 J(3X + 1)$.
   - **Unconditional Jump-Energy Dichotomy & Conditional Arc-Energy Rigidity**:
     - Unconditionally, if $J(\infty) < \infty$ for a binary $T$-invariant sequence $a$, then its dyadic-shell density $2^{-k} \sum_{j < 2^k} a(2^k + j)$ converges to **$0$ or $1$** (proved completely self-contained without measure theory, via telescoping $L^1$ Cauchy bounds and density of $\{3^p / 2^q\}$ in $(0, \infty)$).
     - Consequently, any $T$-invariant set whose dyadic density converges to neither $0$ nor $1$ has unbounded $J(X)$ and unbounded $K(X)$.
     - Under the two explicit named hypotheses `HasArcJumpLowerBound` (finite local Bergman energy on one open arc $\alpha < \beta$ forces $J(\infty) < \infty$) and `HasPositiveUpperDyadicDensity` (every nonempty $T$-invariant subset of $\mathbb{N}_{>0}$ has non-vanishing dyadic density), finite local Bergman energy of $F_E$ on a single nontrivial open arc implies **`Collatz.Conjecture`** (zero custom axioms).

3. **Pillar 3 — Exact `2`-Adic Cantor Target `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` & Exact Pointwise Mod-9 Dual Flow**:
   - In the ring of $2$-adic integers $\mathbb{Z}_2$ (where $\|8/9\|_2 = 1/8 < 1$), define $K_{8/9} = \{ \sum_{k \ge 0} b_k (8/9)^k \mid b : \mathbb{N} \to \{0, 1\} \} \subset \mathbb{Z}_2$.
     - Unconditionally, $K_{8/9} \cap \{0, 1, \dots, 9\} = \{0, 1, 8, 9\}$.
     - Globally, $K_{8/9} \cap \mathbb{Z} = \{0, 1, 8, 9\}$ is **exactly equivalent** to the non-existence of integer $9/8$ trajectories $8 u_{n+1} = 9 u_n + b_n$ ($u_n \ge 3$, $b_n \in \{0, 1\}$), and hence (via Wave 33A's `nine_eighths_orbit_iff_centered_window`) to the non-existence of any real $\eta > 0$ satisfying $|\eta (9/8)^n - \operatorname{round}(\eta (9/8)^n)| \le 1/9$ for all $n \ge 0$.
     - Note the crucial $2$-adic distinction: in $\mathbb{R}$, $\sum_{k \ge 0} b_k (8/9)^k$ fills the entire interval $[0, 9]$ (containing all integers $\{0, \dots, 9\}$), whereas in $\mathbb{Z}_2$ the dyadic congruence $u \equiv b_0 \pmod 8$ immediately carves out $\{2, 3, 4, 5, 6, 7\}$ and links integers outside $[0, 9]$ bijectively to integer $9/8$ orbits.
   - **Exact Pointwise Mod-9 Dual Recurrence**:
     - Define the signed charge $c(m) = +5/(m+1)^2$ on $m \in B$, $-1/(m+1)^2$ on $m \in U \setminus B$, and $0$ otherwise; the `Collatz.step` transfer operator $(P x)(n) = x(2n) + \mathbf{1}_{n \equiv 4 \pmod 6,\, n \ge 10}\, x((n-1)/3)$; and the finite-height recurrence $x_0 = 0$, $x_{h+1}(n) = \max(0, c(n) + (P x_h)(n))$ for $n \ge 2$.
     - **Exact strong duality**: for every $H \in \mathbb{N}$, $\sup_{\mathrm{Test}\, H\, f} (6 B(f) - M(f)) = \|x_H\|_{\ell^1}$, with exact attainment on every finite subset $S \subseteq \mathbb{N}_{\ge 2}$ via the layered preimage test function $f(m) = \sum_{j < H} \mathbf{1}_{m \in A_j}$ (requiring no nesting among the layers $A_j$).
     - Combining strong duality with Wave 33A's `mod9_signed_sublinear_iff_conjecture` yields the exact global equivalence
       $$\mathrm{Collatz.Conjecture} \iff \lim_{H \to \infty} \frac{\|x_H\|_{\ell^1}}{H} = 0.$$
     - **Pointwise Syracuse `(5/169)` certificate**: with $D(m) = (8 \text{ if } m \in B \text{ else } 2) / (m + 1)^2$, every $m \in U$ with $S(m) > 1$ satisfies
       $$c(m) \ge D(m) - D(S(m)) + \frac{5}{169 (m + 1)^2}.$$
     - **Certified control-map cut charges**: exact positive rational sums on forward-closed cuts of $3n-1$ ($\frac{94510182902747}{7878327658883136}$), $5n+1$ ($\frac{2339}{156816}$), and $3n+5$ ($\frac{177671}{5760000}$).

---

## Kernel-Verified Theorem Inventory

File: `Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean`

| Pillar | Public Theorem | Summary | Epistemic Status |
|---|---|---|---|
| 1 | `gram_hankel_quadratic_form_eq` | `‖evalOp p G v‖² = ∑ c_i c_j m_{i+j}` | Unconditional |
| 1 | `gram_hankel_tendsto_proj_ker` | `gramHankelRatio N → ‖P_{ker G} v‖²` via `(1 - t/R)^N` | Unconditional |
| 1 | `gram_hankel_exact_defect_formula` | Positive defect lower bounds per divergent component & nontrivial cycle | Unconditional |
| 1 | `collatz_conjecture_iff_gram_hankel_vanishes` | `Collatz.Conjecture ↔ gramHankelRatio → 0` | Exact equivalence |
| 1 | `finite_hankel_strictly_positive_gen` | Linear independence & `PosDef` / `det > 0` for all `a ≥ 1, a ∤ s, N` | Unconditional barrier |
| 1 | `finite_hankel_strictly_positive_all_controls` | Finite-`N` `PosDef` & `det > 0` on `3n+1, 3n-1, 5n+1, 3n+5` | Unconditional barrier |
| 1 | `gram_hankel_ratio_eq_det_ratio` | `gramHankelRatio N = det H_N / det M_N` (Schur complement) | Unconditional |
| 1 | `collatz_conjecture_iff_det_ratio_vanishes` | `Collatz.Conjecture ↔ det H_N / det M_N → 0` | Exact equivalence |
| 1 | `exact_first_moments_certified` | `m_0 = 5/12`, all four `⟨v_div, B^* B v_div⟩`, `⟨v_cur, J^* J v_cur⟩`, `m_1` | Exact rational cert. |
| 2 | `mahler_functional_eq_iff_invariant` | `T`-invariance ↔ `(FE)` & doubling & Berg–Meinardus `(z^2, z^3)` & odd proj. | Exact equivalence |
| 2 | `basin_one_mahler_functional_eq` | All four functional equations for `F_1, F_E`; `F_1 + F_E = z/(1-z)`; `Conjecture ↔ F_E ≡ 0` | Exact equivalence |
| 2 | `hardy_l2_blowup_and_nonperiodicity_unconditional` | Radial `H^2` blowup for all nonempty `T`-invariant sets & `3n-1` `5`-cycle; non-periodicity | Unconditional |
| 2 | `basin_one_approx_fixed_points_no_spectral_gap` | Constructive binary approx. fixed points in `Basin(1)` (`≤ 1/L` uniformly in `r`) | Unconditional barrier |
| 2 | `mirror_error_jump_energy_equivalence` | `J(X) ≤ 3 K(X)` and `K(X) ≤ 4 J(3X + 1)` | Unconditional |
| 2 | `finite_jump_energy_forces_density_zero_or_one` | `J < ∞ → dyadicDensity → 0 ∨ dyadicDensity → 1` | Unconditional |
| 2 | `local_bergman_arc_energy_rigidity` | Unconditional `J, K` blowup off density `{0,1}`; conditional arc-energy → `Conjecture` | Uncond. + explicit cond. |
| 3 | `cantor_eight_ninths_bounded_int_intersection` | `K_{8/9} ∩ {0,…,9} = {0, 1, 8, 9}` in `ℤ_[2]` | Unconditional |
| 3 | `cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit` | `K_{8/9} ∩ ℤ = {0,1,8,9}` ↔ no `9/8` orbit ↔ no `1/9` centered window | Exact equivalence |
| 3 | `dualIter_sup_eq_norm_l1` | Exact weak duality, finite-subset attainment, and `sSup = ‖x_H‖₁` | Unconditional |
| 3 | `mod9_pointwise_dual_recurrence_iff_conjecture` | `Collatz.Conjecture ↔ ‖x_H‖₁ / H → 0` | Exact equivalence |
| 3 | `mod9_pointwise_syracuse_certificate` | `c(m) ≥ D(m) - D(S(m)) + (5/169)/(m+1)^2` on `U` with `S(m) > 1` | Unconditional |
| 3 | `mod9_control_map_cut_charges_certified` | Exact positive cut charges on `3n-1`, `5n+1`, `3n+5` | Exact rational cert. |
| All | `wave37a_master` | Master capstone bundling all three pillars | Master summary |

---

## Companion Verification Script

File: `scripts/wave37_37a.py` (exact `fractions.Fraction` / integer arithmetic, exit code `0`):
- Independently verifies `m_0 = 5/12`, all four `⟨v_div, B^* B v_div⟩`, `⟨v_cur, J^* J v_cur⟩`, `m_1 = 8980853657/240279621120`, and the `a · 2^r` ray leading coefficients `(-1/2)^k` for `k = 1..5`.
- Independently verifies the `3n - 1` `5`-cycle basin indicator `(FE)`, mirror-error bounds `J(X) ≤ 3 K(X)` and `K(X) ≤ 4 J(3X + 1)`, and the `3^L ∣ 2^(3^L) + 1` approximate fixed points in `Basin(1)`.
- Independently verifies `K_{8/9} ∩ {0..9} = {0, 1, 8, 9}` modulo `8^k` (`k = 1..8`), the Syracuse `(5/169)` pointwise certificate for `m < 5000`, all three exact control-map cut charges, and finite-height dual attainment on the truncated Collatz graph (`M = 40, H = 8`, exact primal = dual `= 209/1620`).

---

## Verification Metrics

- **Lean module**: `Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean` (`6,360` lines, `23` public theorems, targeted imports only — zero `import Mathlib`).
- **Build check**: `lake env lean Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2` — **exit code 0**, **0 errors**, **0 warnings**, `ELAPSED=3:46.65`, `MAX_RSS_KB=8082588` (~7.71 GiB).
- **Axiom audit**: `#print axioms` on all `23` public theorems confirms every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Python verification**: `python3 scripts/wave37_37a.py` — **exit code 0**, all exact rational/integer assertions passing.
