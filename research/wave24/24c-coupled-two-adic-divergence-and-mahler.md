# Wave 24C — Coupled Archimedean + `2`-Adic `c_∞` / Mahler-`3/2` Divergent-Orbit Obstructions on Frozen `Collatz.iter`

**Date:** 2026-12-11  
**Module:** `Collatz/Wave24/CoupledTwoAdicDivergenceAndMahler.lean` (2,618 lines, **14 public flagship theorems**, **17 public definitions/abbreviations**)  
**Companion Script:** `scripts/wave24_24c.py` (stdlib `int`/`Fraction`/`math` only, exact verification in `0.011s`)  
**Build & Audit:** **0 errors, 0 warnings**, elapsed wall time **0:36.83**, peak RSS **7.10 GiB** (`7,445,860` KiB under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`, 0 swaps). All **14/14 public theorems** verified via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, or custom axioms; strictly targeted imports with zero monolithic `import Mathlib`).

---

## 1. Executive Summary

While Wave 24A/24B attack nontrivial cycles via Stern–Brocot modular descent (`SBState`), **divergent orbits** (`IsDivergentOrbit n := ∀ B, ∃ k, B < Collatz.iter k n`) remain the other half of `Collatz.Conjecture`. Any genuine structural obstruction on divergent orbits must:
1. separate `3n + 1` (negative drift $\log_2 3 < 2$) from `5n + 1` (positive drift $\log_2 5 > 2$),
2. capture the exact sign asymmetry of `3n + 1` versus `3n - 1`, and
3. couple Archimedean growth with `2`-adic valuation constraints directly on frozen `Collatz.iter`.

**Wave 24C formalizes the complete coupled Archimedean + `2`-adic `c_∞` / Mahler-`3/2` theory of divergent orbits across three kernel-verified pillars:**

- **Pillar 1 — Exact Dual Product-Sum Identity, `c_∞ < ∞ ↔ ∑ 1 / x_j < ∞`, & `3n - 1` Monotonicity Reversal:**
  - Directly on frozen `Collatz.iter` (`syrOdd x₀ K = Collatz.iter (syrValSum x₀ K + K) x₀`), the scaled sequence $c_K(x_0) := \frac{2^{S_K}}{3^K} x_K$ satisfies simultaneously the multiplicative Euler-like product $x_0 \prod_{j < K}(1 + \frac{1}{3 x_j})$ and the additive series $x_0 + \sum_{j < K} \frac{2^{S_j}}{3^{j+1}} = x_0 + \frac{\mathrm{syrCarry}(x_0, K)}{3^K}$, and is strictly increasing (`syr_scaled_product_eq_sum`).
  - Four-way exact convergence equivalence (`divergent_c_infty_exists_iff`): $c_K$ converges to a finite limit $c_\infty \in (x_0, \infty)$ $\iff$ $c_K$ is bounded above $\iff$ $\sum_{j=0}^\infty 2^{S_j}/3^{j+1} < \infty$ $\iff$ $\sum_{j=0}^\infty 1/x_j < \infty$. Every quadratically growing orbit ($x_j \ge C(j+1)^2$) or exponentially drifting orbit ($\limsup S_K / K < \log_2 3$) automatically has a finite positive limit $c_\infty > x_0$ (`divergent_poly_growth_has_finite_c_infty`).
  - On `3n - 1`, the exact same scaled product $c_K^{(-)}(y_0) = y_0 \prod_{j < K}(1 - \frac{1}{3 y_j}) = y_0 - \sum_{j < K} 2^{S_j^{(-)}} / 3^{j+1}$ is **strictly decreasing** and unconditionally converges to a limit in $[0, y_0)$ (`c_infty_monotonicity_reverses_on_3n_minus_1`).

- **Pillar 2 — Exact Mahler-`3/2` Tail `T_K`, Exact `3n - 1` Shadow Recurrence, Strict `T_K > 1` Law & Coupled `2`-Adic/Archimedean Obstructions:**
  - Defining $T_K := \frac{3^K}{2^{S_K}} c_\infty - x_K = \sum_{r=0}^\infty \frac{2^{S_{K+r} - S_K}}{3^{r+1}}$, the `3n + 1` orbit $x_K$ and its Archimedean tail $T_K$ are **exact dual complements** adding up to the pure Mahler-`3/2` geometric orbit $\frac{3^K}{2^{S_K}} c_\infty$:
    $$2^{a_K} x_{K+1} = 3 x_K + 1, \qquad 2^{a_K} T_{K+1} = 3 T_K - 1$$
    with the **exact same** `2`-adic valuations $a_K = v_2(3 x_K + 1)$ (`mahler_tail_series_and_three_n_minus_one_recurrence`)!
  - **Exact Strict Mahler-`3/2` Floor (`divergent_mahler_tail_gt_one`):** For every $K \in \mathbb{N}$, $T_K > 1$ (so $x_K + 1 < \frac{3^K}{2^{S_K}} c_\infty$), sharpened to BOTH the exact valuation-run floor $T_K > 1 + (2/3)^{v_2(x_K + 1)}$ and the upcoming-valuation floor $T_K > (2^{a_K} + 1)/3$.
  - **Simultaneous `2`-Adic / Archimedean Lock (`divergent_simultaneous_two_adic_archimedean_lock`):** The exact same rational partial sum $P_K = \mathrm{syrCarry}(x_0, K) / 3^K$ satisfies $0 < c_\infty - x_0 - P_K = \frac{2^{S_K}}{3^K} T_K \to 0$ (Archimedean) and $2^{S_K} \mid (3^K x_0 + \mathrm{syrCarry}(x_0, K))$ (`2`-adic).
  - **Rational `c_∞` `2`-Adic Denominator Explosion (`divergent_rational_c_infty_forces_unbounded_2adic_denom`):** If $c_\infty = p/q \in \mathbb{Q}$, then every $T_K$ is a positive rational $r_K \in \mathbb{Q}$ whose reduced denominator satisfies $2^{S_K + v_2(q) - v_2(p)} \mid r_K.\mathrm{den}$ for all $K$ with $v_2(p) < S_K + v_2(q)$ (in particular $r_K.\mathrm{den} \ge 2^{K - v_2(p)}$ for all $K > v_2(p)$).
  - **No Bounded-Denominator, Repeated-Value-Infinitely-Often, or Periodic Shadow (`divergent_no_bounded_denom_or_periodic_shadow`):** Without assuming $c_\infty \in \mathbb{Q}$, any single repetition $T_{K_1} = T_{K_2}$ ($K_1 < K_2$) forces $c_\infty \in \mathbb{Q}$; hence for every fixed $D \ge 1$, $D \cdot T_K \in \mathbb{Z}$ holds for at most finitely many $K$, every real value $t \in \mathbb{R}$ is attained at most finitely often, and neither $T_K$ nor $a_K$ can be eventually periodic.
  - **Bounce-Back Obstruction (`divergent_no_monotone_a1_dominance`):** Every dip $T_K < 1 + (2/3)^M$ forces $2^{M+1} \mid (x_K + 1)$ and at least $M$ consecutive $a = 1$ steps climbing geometrically by $(3/2)^{L-1}$ to $T_{K + L - 1} > 5/3$, ruling out $T_K \to 1$.

- **Pillar 3 — Unconditional `lim sup S_K / K ≤ log₂ 3`, Explicit `2`-Adic Box-Counting Dimension `≤ 21/22 < 1`, `3n + 1` vs `5n + 1` Separation, & Honest Mahler Wall:**
  - **Permanent Escape & Unconditional Aperiodicity (`divergent_syrIter_tendsto_atTop`):** Via pigeonhole on frozen `Collatz.iter`, every divergent odd orbit permanently exits every finite bound ($\mathrm{Tendsto}\, (\mathrm{syrOdd}\, x_0)\, \mathrm{atTop}\, \mathrm{atTop}$) and unconditionally has non-eventually-periodic valuations (even without assuming $c_\infty < \infty$).
  - **Unconditional Drift Ceiling (`divergent_syracuse_limsup_le_log2_3`):** For EVERY divergent orbit on frozen `Collatz.iter` (without assuming $c_\infty < \infty$) and every rational $p/q > \log_2 3$ ($3^q < 2^p$), eventually $q \cdot S_K < p \cdot K$ (explicitly $5 S_K < 8 K$ and $17 S_K < 27 K$); when $c_\infty < \infty$, eventually $2^{S_K} < 3^K$ and $2^{S_K}/3^K \to 0$.
  - **Quantitative `3n + 1` vs `5n + 1` Separation (`divergent_two_adic_box_dim_and_5n1_separation`):** At $M = \lfloor 1.5849625008 \cdot K \rfloor$, the `3n + 1` divergent-tail residue filter satisfies $(\mathrm{syrShortCount}\; 3\; K\; M)^{22} \le (2^M)^{21}$ (explicit `2`-adic box-counting dimension $\le 21/22 < 1$, certified via $256 \cdot 19^{110} < 20^{110}$), while on `5n + 1` strictly $> 1/2$ of all $2^{2K}$ odd classes mod $2^{2K+1}$ obey exponential growth $(5/4)^K n < \mathrm{syr5Iter}\; K\; n$ with an exact product-sum identity and finite $c_\infty^{(5)} > x_0$.
  - **Honest Mahler-`3/2` Wall (`wave24c_honest_wall`):** Explicitly proves that the aperiodic sub-$\log_2 3$ sequence `aperSeq` ($2$ at even non-squares, $1$ otherwise) satisfies `1 < aperTail K ≤ 20`, exact `3n - 1` shadow recurrence `2^{aperSeq K} * aperTail (K + 1) = 3 * aperTail K - 1`, uniform drift `2 * (aperSum (K + r) - aperSum K) ≤ 3 * r + 1`, and unique odd `2`-adic realization at every finite horizon $K$.

---

## 2. Complete Theorem Inventory (14 Public Theorems)

| # | Theorem | Pillar | Key Mathematical Content |
|---|---|---|---|
| 1 | `syr_scaled_product_eq_sum` | 1 | Frozen `Collatz.iter` anchor; exact dual product-sum & carry identity; strict monotonicity of $c_K$ |
| 2 | `divergent_c_infty_exists_iff` | 1 | Four-way equivalence: $\exists \lim c_K \iff \mathrm{BddAbove}(c_\bullet) \iff \sum 2^{S_j}/3^{j+1} < \infty \iff \sum 1/x_j < \infty$ |
| 3 | `divergent_poly_growth_has_finite_c_infty` | 1 | Automatic finite $c_\infty \in (x_0, \infty)$ under quadratic growth $C(j+1)^2 \le x_j$ OR sub-$\log_2 3$ drift $q S_j \le p j$ |
| 4 | `c_infty_monotonicity_reverses_on_3n_minus_1` | 1 | Exact `3n - 1` product-sum identity; strict anti-monotonicity $c_{K+1}^{(-)} < c_K^{(-)}$ and universal convergence to $L \in [0, y_0)$ |
| 5 | `mahler_tail_series_and_three_n_minus_one_recurrence` | 2 | Tail series $T_K = \sum_{r=0}^\infty 2^{S_{K+r}-S_K}/3^{r+1}$ AND exact `3n - 1` shadow recurrence $2^{a_K} T_{K+1} = 3 T_K - 1$ |
| 6 | `divergent_mahler_tail_gt_one` | 2 | Strict Mahler-`3/2` floor $1 < T_K$, exact valuation-run floor $1 + (2/3)^{v_2(x_K + 1)} < T_K$, and $(2^{a_K} + 1)/3 < T_K$ |
| 7 | `divergent_simultaneous_two_adic_archimedean_lock` | 2 | Simultaneous $0 < c_\infty - x_0 - P_K = (2^{S_K}/3^K) T_K \to 0$ and $2^{S_K} \mid (3^K x_0 + \mathrm{syrCarry}(x_0, K))$ |
| 8 | `divergent_rational_c_infty_forces_unbounded_2adic_denom` | 2 | Rational $c_\infty = p/q$ forces $2^{S_K + v_2(q) - v_2(p)} \mid r_K.\mathrm{den}$ for all $v_2(p) < S_K + v_2(q)$ and rules out fixed $D$ |
| 9 | `divergent_no_bounded_denom_or_periodic_shadow` | 2 | Single repeat $T_{K_1} = T_{K_2} \implies c_\infty \in \mathbb{Q}$; $D \cdot T_K \in \mathbb{Z}$ finitely often; every $t \in \mathbb{R}$ hit finitely often; no periodic $T_K$ or $a_K$ |
| 10 | `divergent_no_monotone_a1_dominance` | 2 | Exact $L = v_2(x_K + 1)$ run law, bounce-back $T_{K+L-1} > 5/3$, near-`1` dip $2^{M+1} \mid (x_K + 1)$, and $T_K \not\to 1$ |
| 11 | `divergent_syrIter_tendsto_atTop` | 3 | Frozen `Collatz.iter` equivalence, pigeonhole permanent escape $x_K \to \infty$, odd-part reduction, unconditional non-periodicity of $a_K$ |
| 12 | `divergent_syracuse_limsup_le_log2_3` | 3 | Unconditional $\limsup S_K/K \le \log_2 3$ for all divergent orbits ($q S_K < p K$ for every $3^q < 2^p$), plus $2^{S_K} < 3^K$ when $c_\infty < \infty$ |
| 13 | `divergent_two_adic_box_dim_and_5n1_separation` | 3 | `3n + 1` box-counting dimension $\le 21/22 < 1$ covering every divergent tail vs `5n + 1` $> 1/2$ exponential-growth density & finite $c_\infty^{(5)}$ |
| 14 | `wave24c_honest_wall` | 3 | Explicit aperiodic sub-$\log_2 3$ sequence `aperSeq` with $1 < T_K \le 20$, $2^{a_K} T_{K+1} = 3 T_K - 1$, and unique finite-horizon `2`-adic realizations |

---

## 3. Structural Findings & Open Frontier

### 3.1 The Exact `3n + 1` / `3n - 1` Real-Shadow Duality
The central structural discovery of Wave 24C is the exact one-line algebraic duality:
$$x_K + T_K = \frac{3^K}{2^{S_K}} c_\infty, \qquad 2^{a_K} x_{K+1} = 3 x_K + 1, \qquad 2^{a_K} T_{K+1} = 3 T_K - 1.$$
Because `syrVal x_K` drives BOTH the integer `3n + 1` trajectory $x_K$ and the real `3n - 1` shadow trajectory $T_K$, every `2`-adic constraint on $x_K$ immediately constrains $T_K$ (e.g., $2^L \parallel (x_K + 1)$ forces $L - 1$ multiplicative $(3/2)$-climbs of $T_K - 1$ followed by a bounce above $5/3$), while every Archimedean or rationality constraint on $c_\infty$ forces rigid `2`-adic denominator dynamics in $T_K$ (exponential `2`-adic denominator growth $2^{S_K + v_2(q) - v_2(p)} \mid r_K.\mathrm{den}$).

### 3.2 Exact Separation of `3n + 1` from `3n - 1` and `5n + 1`

| Property | `3n + 1` | `3n - 1` | `5n + 1` |
|---|---|---|---|
| Scaled sequence $c_K$ | Strictly **increasing** ($c_K > x_0$) | Strictly **decreasing** ($0 < c_K^{(-)} < y_0$) | Strictly **increasing** ($c_K^{(5)} > x_0$) |
| Limit $c_\infty$ existence | Finite iff $\sum 1/x_j < \infty$ | **Always** converges in $[0, y_0)$ | Finite whenever $S_j^{(5)} \le 2j$ eventually |
| Drift threshold | $\log_2 3 \approx 1.585 < 2$ | $\log_2 3 \approx 1.585 < 2$ | $\log_2 5 \approx 2.322 > 2$ |
| Finite-`2^M` growth density | $\le (19/20)^K$, box-dim $\le 21/22 < 1$ | Same valuation distribution as `3n + 1` | Strictly **$> 1/2$** for every $K \ge 1$ |

### 3.3 The Honest Mahler-`3/2` Wall
`wave24c_honest_wall` proves rigorously that the following combination of properties is **consistent**:
- strict aperiodicity of the valuation sequence $(a_K)$,
- uniform sub-$\log_2 3$ drift $S_{K+r} - S_K \le \frac{3r + 1}{2}$,
- bounded Mahler tail $1 < T_K \le 20$ obeying $2^{a_K} T_{K+1} = 3 T_K - 1$, and
- exact `2`-adic realizability by a unique odd residue class mod $2^{S_K + 1}$ at **every** finite horizon $K$.

What distinguishes a genuine divergent `Collatz.iter` orbit from an arbitrary sub-$\log_2 3$ `2`-adic sequence is the **global Diophantine integrality coupling**: the `2`-adic series $-\sum_{j=0}^\infty 2^{S_j}/3^{j+1} \in \mathbb{Z}_2$ must collapse to a **positive natural number** $x_0 \in \mathbb{N}$ while the identical terms simultaneously sum in $\mathbb{R}$ to $c_\infty - x_0 > 1$. Ruling out this global coupling for irrational $c_\infty$ and aperiodic $(a_K)$ is the exact `2`-adic/Archimedean analogue of Mahler's open `Z`-number problem, and remains the genuine open frontier for proving non-existence of divergent Collatz orbits.

---

## 4. Verification Summary

1. **Python exact-arithmetic check:** `python3 scripts/wave24_24c.py` passed all assertions in `0.011s` (`3n + 1`, `3n - 1`, and `5n + 1` product-sum identities; one-way `2`-adic denominator explosion on rational $c_\infty$; aperiodic Mahler-`3/2` witness and long `a = 1` run bounce-back; exact `256 * 19^110 < 20^110` box-dimension certificate).
2. **Lean kernel check:**
   ```bash
   systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 \
     /usr/bin/time -v lake env lean Collatz/Wave24/CoupledTwoAdicDivergenceAndMahler.lean
   ```
   - Exit status: `0` (0 errors, 0 warnings)
   - Wall time: `0:36.83`, peak RSS: `7,445,860` KiB (`7.10` GiB), `0` swaps
   - Axiom audit: all 14/14 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
