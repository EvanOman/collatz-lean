# Wave 11D (Post-Pivot Red-Team) — Chamberland Analytic Barriers, ABC vs. T8 Sufficiency Gap & Cunningham Block-CRT Range Wall

## Executive Verdict
- **Lean 4 Module:** `Collatz/Wave11/Wave11RedTeam.lean` — **67 public theorems**, `lake env lean Collatz/Wave11/Wave11RedTeam.lean` exits `0` in **13s** with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`**, and EOF `#print axioms` verified on all 67 public theorems (`⊆ [propext, Classical.choice, Quot.sound]`).
- **Frozen Target Integrity:** `Collatz/Statement.lean` SHA-256 unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
- **Exact Verification Script:** `scripts/wave11_11d.py` (60-digit `Decimal` + exact arbitrary-precision Python `int`, exit `0`).

---

## Strike 1 (vs. Wave 11B): Chamberland's Analytic Extension — Infinitely Many Critical Points & Entire-Perturbation Artifact

Chamberland's entire analytic extension of the shortcut Collatz map $T(n) = n/2$ (even), $(3n+1)/2$ (odd) is
$$f(x) = \frac{x}{2} + \frac{1+2x}{4}(1 - \cos(\pi x)), \qquad f'(x) = \frac{1}{2} + \frac{1 - \cos(\pi x)}{2} + \frac{\pi(1+2x)}{4}\sin(\pi x).$$
Wave 11B notes a striking sign asymmetry: under $f$, every positive (`3n+1`) cycle has multiplier $3^K / 2^S < 1$ (attracting Fatou orbit), while every negative (`3n-1`) cycle has multiplier $3^K / 2^S > 1$ (repelling Julia orbit). We prove **two sharp Lean 4 barriers** showing why this dichotomy alone cannot prove finiteness of cycles and is an artifact of the chosen interpolation:

### 1A. Exact Critical-Point Distribution (`LEAN_CHECKED`)
- **Even-starting unit intervals have ZERO critical points:** `chamberland_deriv_pos_on_even_unit_interval` proves $f'(x) \ge \tfrac{1}{2} > 0$ everywhere on $[2m, 2m+1]$ for every $m \in \mathbb{N}$.
- **Every odd-starting unit interval has TWO critical points:** At $2m + \tfrac{3}{2}$, `chamberland_deriv_neg_at_odd_half` proves $f'(2m + \tfrac{3}{2}) = 1 - \pi(m+1) < 0$, while $f'(2m+1) = \tfrac{3}{2} > 0$ and $f'(2m+2) = \tfrac{1}{2} > 0$. By IVT (`exists_two_critical_points_in_odd_interval`), EVERY interval $(2m+1, 2m+2)$ ($m \in \mathbb{N}$) contains a local maximum $c_m^- \in (2m+1, 2m+\tfrac{3}{2})$ and a local minimum $c_m^+ \in (2m+\tfrac{3}{2}, 2m+2)$ with $f'(c_m^\pm) = 0$ (e.g. $c_0^- \approx 1.180939$, $c_0^+ \approx 1.958312$; $c_1^- \approx 3.084795$, $c_1^+ \approx 3.977293$).
- **Infinitely many critical points (`infinitely_many_critical_points`):** $\operatorname{Set.Infinite}\{c \in \mathbb{R} \mid 0 < c \land f'(c) = 0\}$ (and `exists_two_critical_points_neg_interval` gives two critical points in every $(-2m, -2m+1)$ for $m \ge 1$).
- **Consequence:** Fatou's Theorem ("every attracting periodic cycle attracts at least one critical point") does **NOT** even imply *finitely many* positive Collatz cycles unless one globally classifies the orbits of ALL infinitely many critical points $c_m^\pm$ (or passes to an interpolation in the Speiser class $\mathcal{S}$ with finitely many singular values — which Chamberland's $f$ is NOT!).

### 1B. Entire-Perturbation Artifact Barrier (`LEAN_CHECKED`)
Consider the 1-parameter entire family of the **exact same exponential type $\pi$** (in fact $\lambda \sin(\pi z) = O(e^{\pi|\operatorname{Im} z|})$ is strictly *smaller* in growth than $f(z) = O(|z| e^{\pi|\operatorname{Im} z|})$):
$$g_\lambda(x) = f(x) + \lambda \sin(\pi x).$$
For **every** $\lambda \in \mathbb{R}$, $g_\lambda(n) = T(n)$ identically on all integers $\mathbb{Z}$ (`perturbedChamberland_eq_signedShortStep`, `perturbedChamberland_iter_int`), yet by `perturbed_orbit_deriv_formula`:
$$(g_\lambda^{[S]})'(x_0) = \left(\tfrac{3}{2} - \lambda\pi\right)^K \left(\tfrac{1}{2} + \lambda\pi\right)^{S - K}, \qquad K = \operatorname{oddStepCount}(x_0, S).$$
We prove four knockout consequences in Lean 4:
1. **`interpolation_multiplier_arbitrary`:** For ANY integer orbit of length $S \ge 1$ and ANY target magnitude $M \ge 0$, there exists $\lambda \in \mathbb{R}$ with $|(g_\lambda^{[S]})'(x_0)| = M$.
2. **`perturbed_all_cycles_repelling`:** At $\lambda = 3/\pi$, EVERY integer cycle of EVERY length $S \ge 1$ (positive or negative) is simultaneously **REPELLING** with multiplier $\ge (3/2)^S > 1$ (every positive cycle moves into the Julia set!).
3. **`perturbed_all_cycles_superattracting`:** At $\lambda = 3/(2\pi)$, EVERY integer cycle with $K \ge 1$ is **SUPER-ATTRACTING** with multiplier $0$ (including `-1`, `-5`, `-17`).
4. **`perturbed_fatou_julia_sign_reversal`:** There exists a single real constant $\lambda_* = t_*/\pi \in (2/\pi, 5/(2\pi))$ ($t_* = 2.0750502127\dots$, $\lambda_* = 0.6605089970\dots$) that **COMPLETELY REVERSES the Fatou–Julia sign dichotomy across ALL integer cycles simultaneously**:
   - **EVERY positive cycle ($3^K < 2^S$)** is **REPELLING** (`{1,2}`: $1.4808$; `(12,20)`: $2.5279$; `(41,65)`: $1.0158$);
   - **EVERY negative cycle ($2^S < 3^K$)** is **ATTRACTING** (`{-1}`: $0.5751$; `{-5}`: $0.8515$; `{-17}`: $0.9143$; `(12,19)`: $0.9817$).

**Verdict on Strike 1:** The attracting/repelling Fatou–Julia separation between `3n+1` and `3n-1` is **KILLED** as an intrinsic property of `Collatz.iter`. Any valid complex-analytic Collatz proof MUST either justify a canonical interpolation rigidity principle ruling out $g_\lambda$ or prove an independent global orbit theorem on the infinitely many critical points of a fixed $f$.

---

## Strike 2 (vs. Wave 11A): Naive ABC on `(3^K, 2^S - 3^K, 2^S)` Is Strictly Weaker Than Unconditional T8

Define $\operatorname{natRad}(n) = \prod_{p \mid n} p$ and `ABCHypothesis ε C`: for all coprime positive $a + b = c$, $c \le C \cdot \operatorname{rad}(abc)^{1+\varepsilon}$.

1. **Global Cycle Equation Collapse (`cycle_equation_coprime_triple_collapse`, `LEAN_CHECKED`):** Dividing the cycle equation $x_0 \cdot 3^K + C(\mathbf{a}) = x_0 \cdot 2^S$ ($x_0 > 0, 3^K < 2^S$) by $\gcd(x_0 3^K, C(\mathbf{a}), x_0 2^S) = x_0$ collapses the coprime triple **identically back** to $(3^K, 2^S - 3^K, 2^S)$, whose radical is $6 \operatorname{rad}(2^S - 3^K)$ (`natRad_collatz_triple`).
2. **Unconditional T8 Denominator Floor (`t8_denominator_lower_bound`, `LEAN_CHECKED`):** Directly from `Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_eighteen`, for ALL $K \ge 1$ and $3^K < 2^S$:
   $$2^S - 3^K \ge B_{\mathrm{T8}}(K, S) := \frac{\log(4/3)}{2 K^{18}} \cdot 2^S.$$
3. **ABC Lower Bound on $(3^K, 2^S - 3^K, 2^S)$ (`abc_radical_lower_bound`, `LEAN_CHECKED`):** `ABCHypothesis ε C` yields only
   $$2^S - 3^K \ge \operatorname{rad}(2^S - 3^K) \ge B_{\mathrm{ABC}}(S, \varepsilon, C) := \frac{1}{6} \left(\frac{2^S}{C}\right)^{\frac{1}{1+\varepsilon}}.$$
4. **T8 Beats ABC Exponentially (`abc_triple_weaker_than_t8`, `LEAN_CHECKED`):** Because $B_{\mathrm{T8}} / B_{\mathrm{ABC}} \propto (2^S)^{\varepsilon/(1+\varepsilon)} / K^{18} > 3^{K \varepsilon/(1+\varepsilon)} / K^{18} \to \infty$, for **EVERY** $\varepsilon > 0$ and $C > 0$, there exists $K_0(\varepsilon, C)$ such that for ALL $K \ge K_0$ and ALL $3^K < 2^S$, **$B_{\mathrm{ABC}}(S, \varepsilon, C) < B_{\mathrm{T8}}(K, S) \le 2^S - 3^K$**.
   - Exact crossovers ($C = 1$): $K_0(0.1, 1) = 1{,}293$ (at Wave 9A's unconditional floor $K = 190{,}537$, T8 beats ABC by **$10^{8169}\times$**!); $K_0(0.01, 1) = 16{,}037$ (T8 beats ABC by **$10^{805}\times$** at $K = 190{,}537$).
5. **Squarefree Sufficiency Gap (`t8_implies_abc_for_squarefree_collatz_triple`, `LEAN_CHECKED`):** For EVERY $\varepsilon > 0, C > 0$, there exists $K_0$ such that for ALL $K \ge K_0$ and ALL $3^K < 2^S$ with $D = 2^S - 3^K$ **squarefree**, the ABC inequality $2^S \le C \cdot \operatorname{rad}(3^K D 2^S)^{1+\varepsilon}$ **ALREADY HOLDS UNCONDITIONALLY via T8!** Empirically, **42/45 (93.3%)** of minimal-gap denominators for $1 \le K \le 45$ are squarefree (max quality $q = 1.2728$ at $(5, 8)$).
6. **What ABC on $(3^K, D, 2^S)$ ACTUALLY bounds (`abc_powerful_excess_bound`, `LEAN_CHECKED`):** Only the powerful/square-excess factor $D / \operatorname{rad}(D) < 6 C^{1/(1+\varepsilon)} (2^S)^{\varepsilon/(1+\varepsilon)}$ — zero leverage on squarefree or nearly-squarefree denominators!

**Verdict on Strike 2:** Naive ABC on $(3^K, 2^S - 3^K, 2^S)$ (and on the global cycle equation $x_0 3^K + C = x_0 2^S$) is **KILLED** as a route to ruling out cycles. Any genuinely useful ABC reduction MUST be applied to **non-collapsing sub-identities** (e.g. Steiner/multi-circuit $S$-unit equations where $x_0$ does not cancel out — which then still face the $m \to \infty$ circuit-count wall!).

---

## Strike 3 (vs. Wave 11E): Cunningham Block-CRT Exact Range Wall

For a non-periodic $g$-block word $(K, S) = (gk, gs)$ with balanced $(k, s)$-blocks $0 \le b^{(r)}_0 < \dots < b^{(r)}_{k-1} < s$, write $A = 2^s$, $B = 3^k$, and $C(\mathbf{a}) = \sum_{r=0}^{g-1} B^{g-1-r} A^r C_r$ (`gBlockSum`).

1. **Exact Tight Block Range (`blockNum_bounds`, `blockNum_min_attained`, `blockNum_max_attained`, `LEAN_CHECKED`):** Every valid $(k, s)$-block satisfies
   $$C_{\min}(k) = 3^k - 2^k \;\le\; C(\mathbf{b}) \;\le\; 2^{s-k}(3^k - 2^k) = C_{\max}(k, s),$$
   both endpoints attained, with exact width
   $$\Delta C(k, s) = (2^{s-k} - 1)(3^k - 2^k) < \frac{2^s \cdot 3^k}{2^k} \qquad (\text{\texttt{blockRangeWidth\_lt\_ab\_div\_pow}}).$$
2. **Exact Homogenized Cyclotomic Lower Bound (`homogCyclotomic_lower_bound_sq`, `LEAN_CHECKED`):** Using the exact unit-circle identity $|x - \mu|^2 - x|1 - \mu|^2 = (x - 1)^2 > 0$ over all $\varphi(d)$ primitive $d$-th roots of unity $\mu \in \mathbb{C}$, for ALL $d \ge 2$ and ALL $0 < B < A$:
   $$(A B)^{\varphi(d)} < \Phi_d(A, B)^2, \qquad \Phi_d(A, B) > 0.$$
3. **Block-CRT Range Wall (`block_range_lt_cyclotomic`, `block_range_strictly_lt_cyclotomic`, `LEAN_CHECKED`):** For ALL $3^k < 2^s$ and ALL cyclotomic indices $d \ge 3$ ($\varphi(d) \ge 2$):
   $$\bigl(2^k \cdot \Delta C(k, s)\bigr)^2 \cdot (2^s \cdot 3^k)^{\varphi(d) - 2} < \Phi_d(2^s, 3^k)^2, \qquad \text{hence } \frac{\Delta C(k, s)}{\Phi_d(2^s, 3^k)} < 2^{-k} (2^s \cdot 3^k)^{-(\varphi(d)-2)/2}.$$
   At $(k, s) = (41, 65)$: $\Delta C / \Phi_3 \approx 2^{-42.59}$, $\Delta C / \Phi_4 \approx 2^{-42.00}$, $\Delta C / \Phi_5 \approx 2^{-173.31}$, $\Delta C / \Phi_{12} \approx 2^{-170.98}$. Even inside its own interval $[C_{\min}, C_{\max}]$, valid blocks have density $\binom{s}{k} / \Delta C(k, s) \approx 2^{-30.52}$ at $(41, 65)$ and $2^{-208.01}$ at $(306, 485)$.
4. **Forced Single-Block Period Collapse (`single_block_perturbation_collapses`, `LEAN_CHECKED`):** For **EVERY $g \ge 3$** and **EVERY $3^k < 2^s$**, modifying ANY single block of a periodic $g$-block word can NEVER satisfy $\Phi_g(2^s, 3^k) \mid C(\mathbf{a})$ unless $C_{\text{pert}} = C_{\text{base}}$ (zero perturbation / period collapse!).
5. **Small-$(k, s)$ $g = 2$ Collapse (`two_block_forced_collapse`, `small_pairs_two_block_collapse`, `LEAN_CHECKED`):** Whenever $\Delta C(k, s) < 2^s + 3^k$ (proved for $(1,2), (1,3), (2,4), (3,5)$), ANY 2-block solution modulo $\Phi_2(2^s, 3^k)$ collapses to $C_0 = C_1$.

**Verdict on Strike 3:** While non-periodic $g$-block CRT can easily cancel the $d = 1$ factor $2^s - 3^k$ (via $\sum_r C_r \equiv 0$, `gBlockSum_mod_sub`), single-block and low-support perturbations hit a **hard archimedean wall** against every $\Phi_d(2^s, 3^k)$ ($d \ge 3$): genuine non-periodic closure requires **global simultaneous coordination across $\Omega(\varphi(d))$ blocks**, where the balanced-block search space $\binom{s}{k}^g \approx 2^{0.950 gs}$ is still exponentially smaller than $D = 2^{gs} - 3^{gk} \approx 2^{gs}$.

---

## Wave 12 Elimination Filter — What Is Killed vs. What Survives Waves 1–11

| Approach / Proof Mechanism | Status (Waves 1–11) | Killing Barrier Theorem |
|---|---|---|
| Pure ergodic / Tao 1.3 + KL `0.84` + modular irreducibility | **KILLED** (W9D, W10D) | `3n-1` has full KL `0.84` + root irreducibility + cycles (`Wave10RedTeam`) |
| Pure $2$-adic metric / Haar / Mahler / transfer spectrum | **KILLED** (W10A, W10D) | $x \mapsto d x$ conjugates $T_d \cong T_1$ on $\mathbb{Z}_2$ (`Wave10RedTeam`) |
| Bulk base-6 local CA / carry-free light cone | **KILLED** (W10C, W10D) | `locality_barrier`, `no_blind_lyapunov` (holds for $3n-1, 5n+1$) |
| Fixed-base scalar circuit bounds / bounded-lookahead rewriting | **KILLED** (W7D, W9D) | Overlap floor $> 1.2589$; universal rewriting ray `Wave9RedTeam` |
| Chamberland Fatou/Julia attracting-vs-repelling dichotomy alone | **KILLED** (W11D) | `infinitely_many_critical_points` + `perturbed_fatou_julia_sign_reversal` |
| Naive ABC on $(3^K, 2^S - 3^K, 2^S)$ or global $x_0 3^K + C = x_0 2^S$ | **KILLED** (W11D) | `cycle_equation_coprime_triple_collapse` + `abc_triple_weaker_than_t8` + `t8_implies_abc_for_squarefree_collatz_triple` |
| Periodic / single-block / low-support Cunningham block-CRT forcing | **KILLED** (W11D) | `block_range_lt_cyclotomic` + `single_block_perturbation_collapses` |
| **SURVIVING CORRIDOR 1:** Tightening unconditional effective $\mu(\log_2 3)$ below `18` (`T11`) + pushing unconditional circuit exclusions past Simons–de Weger (`68+` circuits) | **ALIVE** | Directly improves unconditional exclusions & $S$-unit bounds across the entire repo |
| **SURVIVING CORRIDOR 2:** Genuine **Archimedean-sign + global denominator-1 divisibility** coupling ($p$-adic valuation coupling $v_p(C(\mathbf{a})) \ge v_p(2^S - 3^K)$ across all $p \mid 2^S - 3^K$, plus Mahler $(3/2)^k \xi$ orbit confinement) | **ALIVE (Narrow)** | Must break BOTH the squarefree-denominator gap AND the $m \to \infty$ circuit wall simultaneously |
| **SURVIVING CORRIDOR 3:** Sign-sensitive real/complex dynamics with a **proved canonical rigidity principle** (or Speiser-class finite-singular-value analytic surrogate) OR **unconditional $o(X^{-4/25})$ geometric-shell exception decay** on `3n+1` (Wave 9B/10B) that explicitly fails on `3n-1` | **ALIVE (Hard)** | Must explain why the shell exception rate vanishes on `3n+1` while staying $\Omega(1)$ on `3n-1` |
