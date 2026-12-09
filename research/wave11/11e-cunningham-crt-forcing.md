# Wave 11E (Post-Pivot Cycle Forcing XIII): Non-Periodic CRT Forcing on Cunningham / Aurifeuillean-Factored $2^{gs} - 3^{gk}$ ($x_{\min} \ge 2^{71}$)

## Executive Summary & Honest Status
- **Counterexample found?** **NO** (`Collatz.Conjecture` remains unrefuted; every positive integer lift tested dropped strictly below the Bařina $2^{71}$ floor and was immediately pruned, and exhaustive/MITM non-periodic block-CRT attacks produced zero nontrivial positive integer cycles).
- **Lean 4 formalization (`Collatz/Wave11/CunninghamCRTForcing.lean`):** **55 public theorems/lemmas**, verified by `lake env lean Collatz/Wave11/CunninghamCRTForcing.lean` (`EXIT = 0`, ~16s, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero warnings, EOF `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`).
- **Frozen target integrity:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
- **Core Post-Pivot Breakthrough:** Non-periodic $g$-block CRT **completely breaks the periodic $d = 1$ cancellation wall** of Waves 5–9 — cancelling **100% of the base factor $D_1 = 2^s - 3^k$** even when **zero** periodic words divide $D_1$ (all 9 base pairs from $(2,4)$ through **41-bit $2^{46}-3^{29}$** and **59-bit $2^{65}-3^{41}$**!), while simultaneously cancelling large cyclotomic factors ($\Phi_2, \Phi_3, \Phi_6$) with **zero period collapse** (`Function.minimalPeriod = g * s`). At the Bařina-clearing ($> 2^{71}$) convergent $n = 27$, we explicitly cancel **100% of $\Phi_2 \cdot \Phi_3 \cdot \Phi_6$** (41.67% of the $2.2 \times 10^{14}$-bit denominator) **plus all 4 known base-factor primes `23, 563, 1907, 18661`** (`460,809,938,123`) while maintaining strict primitive period $12 s$ and keeping every rational state strictly $> 2^{76} \gg 2^{71}$.
- **Core Structural Obstruction (Lean-Proved):** Why can non-periodic block-CRT cancel $d = 1$ AND proper subsets of $d > 1$ easily, yet still fails to close a full integer cycle? We proved the **Exact State-Lattice Bijection** and the **Sharp All-$g$ Range-vs-Cyclotomic Obstruction Theorem** (`sharp_all_g_period_collapse`): cancelling ALL $d > 1$ factors simultaneously ($Q_g(A, B) \mid P_g(A, B; C)$) **without** total period collapse forces $\max_r C_r - \min_r C_r \ge A + B = 2^s + 3^k$ (attained sharply for every $g \ge 2$), AND symbolic polynomial divisibility in $\mathbb{Z}[X]$ forces total period collapse (`polynomial_divisibility_forces_constant`).

---

## Pillar 1 — Exact Cyclotomic & Aurifeuillean Block-CRT Decomposition (Lean 4)

For $g$ balanced parity blocks $b_0, \dots, b_{g-1}$ each of length $s$ and odd count $k$, with $A = 2^s$, $B = 3^k$, and $C_r = \mathrm{ghostSum}(b_r)$:

1. **Exact Non-Periodic $g$-Block Decomposition (`ghostSum_balanced_blocks`):**
   $$C(b_0 \mathbin{+\!+} \dots \mathbin{+\!+} b_{g-1}) = P_g(A, B; C) := \sum_{r=0}^{g-1} B^{g-1-r} A^r C_r,$$
   with sharp block numerator range (`ghostSum_lower_bound`, `ghostSum_upper_bound`, `balanced_block_diff_bound`):
   $$3^k - 2^k \le C_r \le 2^{s-k}(3^k - 2^k), \qquad |C_{r_1} - C_{r_2}| \le W(k, s) := (2^{s-k} - 1)(3^k - 2^k).$$

2. **Homogeneous Cyclotomic & All Three Aurifeuillean Factorizations:**
   - `homCyclotomic_prod`: $\prod_{d \mid g} \Phi_d^{\mathrm{hom}}(A, B) = A^g - B^g$, with `geomQuot_eq_prod_cyclotomic`: $Q_g(A, B) = \prod_{d \mid g, \, d > 1} \Phi_d^{\mathrm{hom}}(A, B)$.
   - Every parity class $(k \bmod 2, s \bmod 2)$ admits an exact algebraic Aurifeuillean factorization of $2^{gs} - 3^{gk}$:
     - **2-Aurifeuillean** (`aurifeuillean_two`, $k = 2v$ even, $s = 2u+1$ odd, $M = 2^{u+1} 3^v$):
       $\Phi_4^{\mathrm{hom}}(A, B) = A^2 + B^2 = (A + B - M)(A + B + M)$.
     - **3-Aurifeuillean** (`aurifeuillean_three`, $k = 2v+1$ odd, $s = 2u$ even, $M = 2^u 3^{v+1}$):
       $\Phi_6^{\mathrm{hom}}(A, B) = A^2 - AB + B^2 = (A + B - M)(A + B + M)$.
     - **6-Aurifeuillean** (`aurifeuillean_six`, $k = 2v+1$ odd, $s = 2u+1$ odd, $M = 2^{u+1} 3^{v+1}$):
       $\Phi_{12}^{\mathrm{hom}}(A, B) = A^4 - A^2 B^2 + B^4 = (A^2 + 3AB + B^2 - M(A+B))(A^2 + 3AB + B^2 + M(A+B))$.

3. **Exact CRT Separation & Cyclotomic DFT Equivalences:**
   - **Unconditional $d = 1$ sum condition** (`sub_dvd_twistedPolyZ_iff`): $(A - B) \mid P_g(A, B; C) \iff (A - B) \mid \sum_{r=0}^{g-1} C_r$.
   - **Unconditional $d = 2$ alternating-sum condition** (`add_dvd_twistedPolyZ_iff`, $g = 2m$): $(A + B) \mid P_{2m}(A, B; C) \iff (A + B) \mid \sum_{r=0}^{2m-1} (-1)^r C_r$.
   - **Exact $g = 2$ CRT split** (`crt_split_two`, unconditional since $\gcd(2^s - 3^k, 2^s + 3^k) = 1$ via `coprime_two_pow_sub_add_three_pow`):
     $$(A^2 - B^2) \mid (B C_0 + A C_1) \iff (A - B) \mid (C_0 + C_1) \;\land\; (A + B) \mid (C_1 - C_0).$$
   - **Exact general-$g$ CRT split** (`crt_split_general`, whenever $\gcd(A - B, g) = 1$):
     $$(A^g - B^g) \mid P_g(A, B; C) \iff (A - B) \mid \sum_{r=0}^{g-1} C_r \;\land\; Q_g(A, B) \mid P_g(A, B; C).$$
   - **Exact $\Phi_3, \Phi_4, \Phi_6$ DFT equivalences** (`phi3_dvd_twistedPolyZ_iff`, `phi4_dvd_twistedPolyZ_iff`, `phi6_dvd_twistedPolyZ_iff`).
   - **Symbolic half-repeat cancellation family** (`half_repeat_symbolic_factor`, `half_repeat_cancels_base_and_cyclotomics`): for $g = 2m$ and $C = (a^m, b^m)$ with $a \ne b$ and $(A - B) \mid (a + b)$, **100% of $A - B$ AND 100% of $Q_m(A, B) = \prod_{d \mid m, \, d > 1} \Phi_d^{\mathrm{hom}}(A, B)$** divide $P_{2m}$ simultaneously without period collapse.

4. **Strict Primitivity & Zero Period Collapse (`balanced_block_period_multiple`, `strict_primitivity_of_aperiodic_blocks`, `ghost_orbit_minimal_period_eq_length`):**
   When $\gcd(k, s) = 1$, ANY divisor period $t \mid gs$ of a balanced $g$-block concatenation MUST satisfy $s \mid t$. Hence if the block-numerator sequence $(C_0, \dots, C_{g-1})$ has no proper cyclic period $m \mid g$, the rational ghost orbit has **exact `Function.minimalPeriod = g * s`**.

---

## Pillar 2 — Exact Arbitrary-Precision Calibrations & Non-Periodic CRT Attacks (`scripts/wave11_11e.py`)

All computations use 100% exact Python `int` / `Fraction` arithmetic (zero floats, zero `int64`) with immediate Bařina $2^{71}$ floor pruning.

### 2.1 Blind Recovery Calibration on Control Maps
- **Composite $(K, S) = (gk, gs)$ balanced $g$-block CRT blind recovery** (given ONLY $(d, k, s, g)$):
  - `3n + 7`, $(k=1, s=2, g=2)$: blindly recovered `min = 5` (Lean-verified in `control_calibration_composite_block_crt`).
  - `3n + 11`, $(k=1, s=3, g=2)$: blindly recovered `min = 1`.
  - `3n + 11`, $(k=4, s=7, g=2)$: blindly recovered `min = 13`.
  - `3n + 25`, $(k=1, s=2, g=4)$: blindly recovered `min = 17` (Lean-verified in `control_calibration_composite_block_crt`).
  - `3n + 37`, $(k=1, s=2, g=3)$: blindly recovered balanced composite cycles `min = 23, 29` (while `min = 19` on `3n + 37` and `min = 131` on `3n + 13` at $(15, 24)$ are genuinely *unbalanced* across 3 blocks — a sharp calibration confirming that balanced $g$-block decomposition is a proper subset of all composite-length cycles!).
- **Canonical control maps via blind split-word CRT MITM:**
  - `3n - 1`: blindly recovered `min = 5` at $(2, 3)$ and `min = 17` at $(7, 11)$.
  - `3n + 5`: blindly recovered `min = 19, 23` at $(3, 5)$.
  - `3n + 13`: blindly recovered all 7 cycles `min = 211, 227, 251, 259, 283, 287, 319` at $(5, 8)$.
  - `3n + 29`: blindly recovered `min = 11` at $(9, 17)$.

### 2.2 Genuine $3n + 1$: 100% Non-Periodic Base-Factor Cancellation Across All 9 Base Pairs

| Base $(k, s)$ | $D_1 = 2^s - 3^k$ | $W(k, s)$ vs $A + B$ | Periodic $D_1$ hits | Aurifeuillean family | Best Non-Periodic Primitive Cancellation (`g`, cancelled factors, bits) | Full $3n+1$ Cycle? |
|---|---|---|---:|---|---|---|
| $(2, 4)$ | `7` (3b) | `15 < 25` (**WALL**) | 2 | $\Phi_1$ square | $g=6$: $\Phi_1 \Phi_3$ (**12/24b = 50.0%**) | **No** (all $g$ proved) |
| $(3, 5)$ | `5` (3b) | `57 < 59` (**WALL**) | **0** | $\Phi_{12}$ ($6$-Aur) | $g=4$: $\Phi_1 \Phi_2$ (**9/19b = 47.4%**); $g=2$ Lean witness (`minPer = 10`) | **No** (all $g$ proved) |
| $(4, 7)$ | `47` (6b) | `455 > 209` | **0** | $\Phi_4$ ($2$-Aur) | $g=4$: $\Phi_1 \Phi_2$ (**16/28b = 57.1%**) | **No** |
| $(5, 8)$ | `13` (4b) | `1477 > 499` | **0** | $\Phi_6$ ($3$-Aur) | $g=6$: $\Phi_1 \Phi_2 \Phi_3$ (**31/47b = 65.95%**, Lean-verified `minPer = 48`!) | **No** |
| $(7, 12)$ | `1909` (11b) | `63829 > 6283` | **0** | $\Phi_6$ ($3$-Aur) | $g=6$: $\Phi_1 \Phi_2 \Phi_3$ (**49/72b = 68.05%**) | **No** |
| $(12, 20)$ | `517135` (19b) | `1.34e8 > 1.58e6` | **0** | $\Phi_1$ square | $g=2$: $D_1$ + extra (**25/40b = 62.5%**); $g=6$: $\Phi_1 \Phi_3$ (**66/120b**) | **No** |
| $(17, 27)$ | `5077565` (23b) | `1.32e11 > 2.63e8` | **0** | $\Phi_{12}$ ($6$-Aur) | $g=4$: $\Phi_1 \Phi_2$ (**51/106b**); $g=6$: $\Phi_1 \Phi_3$ (**78/160b**) | **No** |
| $(29, 46)$ | `1,738,366,812,781` (**41b**) | $\sim 2^{63} > 2^{47}$ | **0** | $\Phi_6$ ($3$-Aur) | 4-blk MITM (1.1s): **100% of 41b $D_1$**; $g=8$: $\Phi_1\Phi_2$ (**88/366b**, Lean!); $g=12$: $\Phi_1\Phi_3$ (**138/551b**) | **No** |
| $(41, 65)$ | `420,491,770,248,316,829` (**59b**) | $\sim 2^{89} > 2^{66}$ | **0** | $\Phi_{12}$ ($6$-Aur) | 4-list Wagner 8-blk (13.8s): **100% of 59b $D_1$**; $g=16$: $\Phi_1\Phi_2$ (**125/1038b**) | **No** |

Key takeaways:
- For **8 of 9** base pairs, **ZERO** periodic blocks divide $D_1 = 2^s - 3^k$, yet non-periodic multi-block CRT cancelled **100% of $D_1$** in **ALL 9 cases** (including 41-bit $2^{46}-3^{29}$ and 59-bit $2^{65}-3^{41}$!).
- For $(5, 8)$ and $(7, 12)$ at $g = 6$, six all-distinct balanced blocks cancel **100% of $\Phi_1 \cdot \Phi_2 \cdot \Phi_3$** (**65.95%** and **68.05%** of the entire denominator $D$!) with exact minimal period $6 s$ (`witness_5_8_g6_phi1_phi2_phi3`).

### 2.3 Bařina-Clearing Composite Signatures ($x_{\min} \ge 2^{71}$, $K = gk \ge 1.375 \times 10^{11}$)
By `barina_scaling_invariance`, any composite signature $(gk, gs)$ clearing Bařina's $2^{71}$ floor MUST have its base pair $(k, s)$ already clear $0 < s/k - \log_2 3 < 2.0367 \times 10^{-22}$. Exact 120-digit integer continued fractions of $\log_2 3$ identify the first three Bařina-clearing upper convergents — which remarkably hit **all three Aurifeuillean families**:

| Conv. $n$ | Base $(k, s)$ | Max $x_{\min}$ | Aurifeuillean Type | Primes $\le 200\text{k}$ dividing $D_1$ | Primes $\le 200\text{k}$ dividing Aurifeuillean $\Phi$ (half split) |
|---:|---|---|---|---|---|
| 23 | $(137{,}528{,}045{,}312,\; 217{,}976{,}794{,}617)$ | $\sim 2^{76}$ | $\Phi_4$ ($2$-Aur) | `[]` | `5 (M4), 61 (L4), 137 (L4), 613 (M4)` |
| 25 | $(5{,}409{,}303{,}924{,}479,\; 8{,}573{,}543{,}875{,}303)$ | $\sim 2^{85}$ | $\Phi_{12}$ ($6$-Aur) | `[]` | `13 (M12), 37 (M12), 229 (L12), 25309 (L12), 94009 (M12)` |
| 27 | $(11{,}571{,}718{,}688{,}839,\; 18{,}340{,}740{,}190{,}704)$ | $\sim 2^{88}$ | $\Phi_6$ ($3$-Aur) | **`[23, 563, 1907, 18661]`** | **`7 (L6), 79 (L6), 691 (M6)`** |

- **Exact $O(\log k)$ Christoffel Non-Periodic $> 2^{71}$ Witness at $n = 27, g = 12$** ($K = 138{,}860{,}624{,}266{,}068$, $S = 220{,}088{,}882{,}288{,}448$):
  Using exact $O(\log k)$ Euclidean recurrence for $C(b^*) \bmod M_{D_1}$ and 2-stage CRT zero-gadgets (`0.16s`, `< 2 MB` RAM), we constructed a strictly primitive half-repeat 12-block word `(a^6, b^6)` where $a$ and $b$ shift 67 and 58 disjoint gap-$\ge 2$ odd positions of the Christoffel word by $+1$:
  - Cancels **100% of $\Phi_2 \cdot \Phi_3 \cdot \Phi_6$** (`5/12 = 41.67%` of the $2.2 \times 10^{14}$-bit denominator) **symbolically**,
  - Simultaneously cancels **all 4 base-factor primes `23, 563, 1907, 18661`** (`M = 460,809,938,123`, 39 bits, Lean-verified in `barina_n27_cunningham_and_aurifeuillean_primes`),
  - Keeps $p_i \le p'_i \le p_i + 1$ at every odd index, so every rational state stays within $[1/2, 2]$ of the mechanical orbit (**strictly $> 2^{76} \gg 2^{71}$**), with **zero period collapse** (`minimalPeriod = 12 * s`).
- **Bařina $2^{71}$ Exact Integer Lift Pruning:** Every mechanical and perturbed 2-adic integer lift ($\ge 2^{71}$, 189-bit prefix) dropped strictly below $2^{71}$ (base lift crossed at shortcut step **747** to `1751660388524764141675 < 2^71`; all 16 perturbed non-periodic lifts crossed between steps **307 and 507**) and was immediately pruned.

---

## Pillar 3 — Exact Structural Obstructions (Why Simultaneous $d = 1$ AND ALL $d > 1$ Fails)

We isolated and **formally proved in Lean 4** four sharp obstructions governing non-periodic block-CRT:

1. **Exact State-Lattice & Offset-Lattice Bijections (`dvd_pow_sub_pow_iff_state_lattice`, `dvd_geomQuot_iff_offset_lattice`):**
   $$(A^g - B^g) \mid P_g(A, B; C) \iff \exists x : \mathbb{Z}/g\mathbb{Z} \to \mathbb{Z},\quad C_r = A x_{r+1} - B x_r,$$
   $$Q_g(A, B) \mid P_g(A, B; C) \iff \exists M \in \mathbb{Z},\ \exists y : \mathbb{Z}/g\mathbb{Z} \to \mathbb{Z},\quad y_0 = 0 \;\land\; C_r = M + A y_{r+1} - B y_r.$$
   Thus cancelling ALL $d > 1$ cyclotomic factors simultaneously forces integer block-boundary offset jumps $y_r \in \mathbb{Z}$!

2. **Sharp All-$g$ Range-vs-Cyclotomic Period-Collapse Wall (`sharp_all_g_period_collapse`, `universal_period_collapse_of_narrow_range`, `period_collapse_bound_sharp`):**
   Any **non-periodic** solution to $Q_g(A, B) \mid P_g(A, B; C)$ (for ANY $g \ge 2$) MUST span at least:
   $$\max_r C_r - \min_r C_r \ge A + B = 2^s + 3^k$$
   (sharp for every $g \ge 2$!). Two immediate corollaries:
   - **Small-gap total exclusion (`no_primitive_balanced_cycle_2_4`, `no_primitive_balanced_cycle_3_5`):** Because $W(2,4) = 15 < 25$ and $W(3,5) = 57 < 59$, **ZERO** primitive balanced $g$-block cycles exist at $(2, 4)$ or $(3, 5)$ for **ANY** $g \ge 2$.
   - **High-floor local-perturbation wall:** At Bařina-clearing signatures ($A = 2^s \approx 2^{1.83 \times 10^{13}}$), ANY sparse/local perturbation $\delta_r = C_r - C^*$ around a $> 2^{71}$ mechanical block with $|\delta_r| < (A + B)/2$ **CANNOT** cancel $Q_g(A, B)$ non-periodically — it MUST leave at least one cyclotomic factor $\Phi_d^{\mathrm{hom}}(A, B)$ uncancelled (or collapse to period $s$)!

3. **Symbolic Polynomial-Degree Wall (`polynomial_divisibility_forces_constant`) & Individual $\Phi_3, \Phi_4$ Narrow Walls (`phi3_narrow_collapse`, `phi4_narrow_collapse`):**
   In $\mathbb{Z}[X]$, $\deg(F_C) \le g - 1 = \deg(Q_g)$, so $Q_g(X) \mid F_C(X)$ in $\mathbb{Z}[X]$ forces $C_0 = \dots = C_{g-1}$. Hence symbolic cyclotomic identities can NEVER cancel all $d > 1$ factors simultaneously without period collapse; non-periodic cancellation of $Q_g$ (and even single factors $\Phi_3, \Phi_4$ via `phi3_narrow_collapse`, `phi4_narrow_collapse`) strictly requires **mixed-radix carry** across the full scale $A + B = 2^s + 3^k$.

4. **Bařina Scaling-Invariance Wall (`barina_scaling_invariance`):**
   Composite scaling $(k, s) \mapsto (gk, gs)$ leaves the ratio $S/K = s/k$ invariant, so non-Bařina small bases can NEVER be lifted above $2^{71}$ by taking large $g$; one must start from a base with $k \ge 1.375 \times 10^{11}$, where $A + B \approx 2^{2.18 \times 10^{11}}$ makes full-scale mixed-radix carry searches computationally exponential in $s$.

---

## Wave 12 Priorities
1. **Unbalanced Block-CRT ($k_r$ varying across blocks):** Our calibration on `3n + 13` (`min = 131`, $(15, 24)$) and `3n + 37` (`min = 19`, $(3, 6)$) showed that genuine composite-signature cycles often distribute odd counts *unequally* across blocks ($k_r \ne k$), breaking the uniform-$B$ symmetry of $P_g(A, B; C)$ and evading the balanced-block wall $W(k, s) < 2^s + 3^k$.
2. **State-Lattice Direct Forcing (`C_r = A x_{r+1} - B x_r`):** Rather than searching over $C_r$ and hoping $Q_g \mid P_g$, parameterize directly by integer state jumps $y_r \in \mathbb{Z}$ (which automatically guarantee 100% cancellation of $Q_g(A, B)$!) and search for valid parity blocks realizing $C_r = M + A y_{r+1} - B y_r$ — reducing the full problem to a single base-factor congruence $(A - B) \mid M$ plus block realizability!
3. **Connecting State-Lattice Range Bounds to Proof Track (Wave 11A / T11):** Combine `sharp_all_g_period_collapse` with effective two-log irrationality bounds on $2^s - 3^k$ and circuit-height bounds to restrict composite-length cycles in the proof corridor.
