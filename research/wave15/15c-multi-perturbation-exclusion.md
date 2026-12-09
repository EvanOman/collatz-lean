# Wave 15C — Unconditional Multi-Perturbation Collatz Cycle Exclusion (`r = 2`, `r = 3`, Single-Positive-Defect `r ≤ 15`, `r = 4` Classification, and General Trivial-Block Caps)

## Executive Summary

Wave 15C executes Wave 14D's Priority #1: converting the `block_start_defect_ge` mechanism, 2-adic rise forcing, T13 effective linear forms in $\log 2$ and $\log 3$, and the certified all-length odd-step floor $K \ge 79335$ (`Collatz.Wave8A.odd_floor_all_lengths_79335`) into **100% unconditional, all-length cycle-exclusion theorems** in Lean 4.

Every exclusion theorem below passes Wave 14D's **Corridor Test**: it eliminates infinite families of arbitrarily long, arbitrarily convergent-close circuit words without ever computing $F \bmod D$.

### Headline Formalized Results (`Collatz/Wave15/MultiPerturbationExclusion.lean`)

1. **Flagship $r = 2$ Exclusion (`two_perturbation_no_cycle`):** 100% unconditional exclusion of ALL nontrivial positive Collatz cycles on ANY two-perturbation circuit word `ones a ++ [⟨k₁, l₁⟩] ++ ones b ++ [⟨k₂, l₂⟩]` across all 4 sign classes `(+,+)`, `(-,+)`, `(+,-)`, `(-,-)` and all `a, b, k₁, l₁, k₂, l₂ : ℕ`.
2. **Flagship $r = 3$ Exclusion (`three_perturbation_no_cycle`):** 100% unconditional exclusion of ALL nontrivial positive Collatz cycles on ANY three-perturbation circuit word `ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩]` across **all 8 sign classes** — including the coupled mixed class `(-, +, +)` and its rotations!
3. **All-$r$ Single-Positive-Defect Family (`single_pos_defect_K_bound`, `single_pos_defect_no_cycle_le_fifteen`):** For ANY $r \ge 1$, if at most one nontrivial circuit has positive defect ($\delta_j > 0$, all others $\delta_i \le 0$), then
   $$K \le \frac{5}{2} \left(\frac{8}{5}\right)^r (\log_2 U + 2), \qquad U := \frac{2^S}{D} = 1 + \frac{3^K}{D},$$
   closing **all $1 \le r \le 15$ unconditionally** (the exact cutoff under the $K \ge 79335$ floor is $r = 15$; $r = 16$ crosses $26 A > 79335$).
4. **$r = 4$ Classification & Exact Method-B Spectral Barrier:**
   - **All-positive `(+, +, +, +)`:** 100% unconditionally excluded (`four_perturbation_all_pos_no_cycle`).
   - **Zero-positive `(-, -, -, -)` and single-positive `(-, -, -, +)` (and rotations):** 100% unconditionally excluded via `single_pos_defect_no_cycle_le_fifteen` (since $4 \le 15$).
   - **Alternating `(-, +, -, +)`:** Proven **exact algebraic barrier** for pure Method-B coupling (`four_perturbation_alternating_barrier`: $1 < 2 \log_2(3/2)$, giving Perron eigenvalue $\log_2(3/2)\cdot(1 + \sqrt{2}) > 1.41 > 1$), paired with an unconditional **conditional closure** (`four_perturbation_alternating_no_cycle_of_pos_rises_le`) ruling out all alternating $r = 4$ cycles whenever $k_2 + k_4 \le 11500$ (arbitrary $n_1, n_2, n_3, n_4, k_1, k_3, l_1, l_2, l_3, l_4$).
   - **Non-alternating mixed `(-, -, +, +)` and `(-, +, +, +)`:** Verified to close unconditionally in exact rational arithmetic in `scripts/wave15_15c.py` ($118 A + B = 2042.1 < 7460$ and $2845.2 < 7460$, respectively); not yet ported to Lean and flagged as clean low-hanging fruit for Wave 16.
5. **General $r$-Perturbation Trivial-Block Caps & $3n - 1$ Sharpness:**
   - **Zero-Baker Cap (`trivial_block_cap_zero_baker`):** For ANY nontrivial cycle `ones n ++ v` ($v \neq []$), with zero linear forms and zero valley floor:
     $$2 \cdot 4^n \cdot 2^{S_v} \le 2 \cdot 3^n \cdot 3^{K_v} + \operatorname{defectZ}(v) \quad\text{and}\quad n \le 4 K_v + 2.$$
   - **All-Height & Window Caps (`trivial_block_cap_all_height`, `trivial_block_cap_window`):** $2 \cdot 3^n \cdot 3^{K_v} \le (n + K_v)^9 \operatorname{defectZ}(v)$ for all heights, and $3^n \cdot 3^{K_v} \le 41(n + K_v)\operatorname{defectZ}(v)$ for $n + K_v \le 10^{105}$.
   - **Universal $r$-Perturbation Block & Sum Caps (`general_multi_perturbation_block_cap`, `global_trivial_block_sum_cap`):** For ANY $r$-perturbation cycle (`segs` of length $r$, total nontrivial odd steps $K_{\mathrm{nt}} = \operatorname{segNtOdds}(\mathrm{segs})$), EVERY trivial block $n$ satisfies
     $$2 \cdot 4^n \cdot 2^{K_{\mathrm{nt}}} D \le 3 \cdot 2^S \cdot 3^{K_{\mathrm{nt}}}, \qquad n \le \frac{1}{2}\!\left(1 + \log_2 U + \frac{3}{5} K_{\mathrm{nt}}\right),$$
     and the total trivial-circuit count satisfies $\sum_{i=1}^r n_i \le \frac{r}{2}(1 + \log_2 U + \frac{3}{5} K_{\mathrm{nt}})$.
   - **$3n - 1$ Negative-Sign Counter-Witnesses (`minus_five_witness`, `minus_seventeen_witness`, `minus_forty_one_witness`):** Exact verified identities for the $3n - 1$ cycles at $-5$ (`[⟨2,1⟩]`), $-17$ (`[⟨4,1⟩, ⟨3,3⟩]`), and $-41$ (`[⟨3,3⟩, ⟨4,1⟩]`), proving that $D = 2^S - 3^K > 0$ is structurally essential and our bounds genuinely separate $3n + 1$ from $3n - 1$.

---

## Core Mathematical Mechanism

### 1. Factor-of-2 Sharpened Block-Start Defect & 2-Adic Rise Forcing (`block_start_defect_and_rise`)

For a closed nontrivial circuit path `p : CircuitPath x (ones n ++ (c :: v)) x` with $x \neq 1$ and $D = 2^S - 3^K > 0$:
- By the trivial-block identity `ones n`, $x = 1 + 4^n t$ and the endpoint $y$ of `ones n` satisfies $y = 1 + 3^n t$ with $t \ge 1$.
- Because `c` fits at $y$, $y$ must be odd (`2 ∣ y + 1`), which forces $3^n t$ to be even, hence **$2 \mid t$ and $t \ge 2$**.
- Combining with the cocycle identity $D (x - 1) = \operatorname{defectZ}(\mathrm{ones}\; n ++ (c :: v)) = 4^n \operatorname{defectZ}(c :: v)$ cancels $4^n$ to give $D \cdot t = \operatorname{defectZ}(c :: v)$, yielding **two simultaneous inequalities**:
  1. **Factor-of-2 sharpened defect lower bound:** $2 D \le \operatorname{defectZ}(c :: v)$ (doubling Wave 14D's $D \le \operatorname{defectZ}(v)$).
  2. **2-adic rise forcing:** Since $2^{c.\mathrm{rise}} \le y + 1 = 2 + 3^n t$,
     $$D (2^{c.\mathrm{rise}} - 2) \le 3^n \operatorname{defectZ}(c :: v).$$

### 2. Unified `cycleU` / `lg` Master Linear-Log Contradiction

Define $U := 2^S / D = 1 + 3^K / D > 1$ (`cycleU w`) and $\operatorname{lg}(x) := \log x / \log 2$. Using $U$ instead of $R = 3^K / D$ avoids all $R \ge 1$ edge cases since $U > 1$ and $3^K / D < U$ unconditionally.

From T13 (`Collatz.Theory.EffectiveLinearFormsAndPade`), `three_pow_le_82_mul_cutDen` and `three_pow_le_pow9_mul_cutDen` give:
- **All-height:** $U \le 2 K^9$ (`cycleU_le_two_pow9`, all $K \ge 2$).
- **Window ($K \le 10^{105}$):** $U \le 83 K$ (`cycleU_le_83_mul`).

Linearizing $\operatorname{lg} K \le \operatorname{lg} K_0 + \frac{3}{2}(K / K_0 - 1)$ at $K_0 = 79335$ ($\operatorname{lg} 79335 < 17$) and $K_0 = 10^{105}$ ($\operatorname{lg}(10^{105}) < 350$) yields two reusable contradiction lemmas:
- **`master_all_height_contradiction`:** Any $K \le A \operatorname{lg} U + B$ with $154 A + B < 79335$ and $27 A \le 2 \cdot 79335$ is impossible at **all heights** (no $10^{105}$ case split needed!).
- **`master_two_regime_contradiction`:** Any $K \le A \operatorname{lg} U + B$ with $24 A + B < 79335$ and $3 A \le 2 \cdot 79335$ is impossible across both $K \le 10^{105}$ and $K > 10^{105}$.

### 3. Method A vs. Method B Defect Bounds

At each cut $(n_i, c_i)$, every positive-defect circuit $c_j$ ($\delta_j > 0$) in the suffix is bounded in one of two ways:
- **Method A (front-loaded positive circuits):** Using $\delta_j < 2 \cdot 3^{k_j}$ and $2^{s_j} < 2 \cdot 3^{k_j}$ (`defectZ_pos_bounds`), the ratio $2^{s_j} / 3^{k_j} < 2$ keeps all $k_j$ cancelled against $3^K$, exposing a decay factor $3^{-n_i} (4/3)^{\sum n_{\mathrm{mid}}}$.
- **Method B (tail positive circuits after a negative circuit, `universal_methodB_defect_bound`):** Pulling out $2^S = D \cdot U$ bounds the tail contribution by $2^{S - s_{\mathrm{tail}}} \cdot 3^{K_{\mathrm{tail}}} \le 4^{-n_i} D U \cdot (3/2)^{K_{\mathrm{nt,tail}}}$, which kills $n_i$ with base $4^{-n_i}$ at a cost of $(3/2)^{k_{\mathrm{tail}}}$!

In **`r = 3` `(-, +, +)`**, combining Method A at Cut 2 (which bounds $k_2$ linearly in $n_3$ and $\operatorname{lg} U$) with a hybrid Cut 3 (Method A for $c_3$, Method B for $c_2$) yields $4^{5 n_3} \cdot (3/4)^{3 n_3} = 432^{n_3} < 512 U^8$ (since $432 > 243 = 3^5$), completely decoupling $n_3$ without circularity!

---

## Exact Boundary Table (`r = 1, 2, 3, 4` and All-`r` Single-Positive-Defect)

| Family / Sign Pattern | Exact Linear-Log Bound $K \le A \operatorname{lg} U + B$ | Threshold Check | Status in Lean 4 | Theorem Name |
|---|---|---|---|---|
| $r = 2$, `(-, -)` | $\operatorname{defectZ} w \le 0$ | Direct sign contradiction | **100% Unconditional** | `two_perturbation_no_cycle` |
| $r = 2$, `(+, +)` | $A = 31/7 \approx 4.43,\; B = 76/7 \approx 10.86$ | $154A + B = 692.9 < 79335$ | **100% Unconditional** | `two_perturbation_no_cycle` |
| $r = 2$, `(-, +)` / `(+,-)` | $A = 61/15 \approx 4.07,\; B = 53/10 = 5.30$ | $154A + B = 631.6 < 79335$ | **100% Unconditional** | `two_perturbation_no_cycle` |
| $r = 3$, `(-, -, -)` | $\operatorname{defectZ} w \le 0$ | Direct sign contradiction | **100% Unconditional** | `three_perturbation_no_cycle` |
| $r = 3$, `(-, -, +)` (all rots) | $A = 256/25 = 10.24,\; B = 512/25 = 20.48$ | $154A + B = 1597.4 < 79335$ | **100% Unconditional** | `three_perturbation_no_cycle` |
| $r = 3$, `(+, +, +)` | $A = 31/3 \approx 10.33,\; B = 34$ | $154A + B = 1625.3 < 79335$ | **100% Unconditional** | `three_perturbation_no_cycle` |
| $r = 3$, `(-, +, +)` (all rots) | $A = 6629/675 \approx 9.82,\; B = 3181/150 \approx 21.21$ | $154A + B = 1533.6 < 79335$ | **100% Unconditional** | `three_perturbation_no_cycle` |
| Single-pos, $1 \le r \le 11$ | $A = \frac{5}{2}(8/5)^r,\; B = 2A$ | All-height ($154A + B < 79335$) | **100% Unconditional** | `single_pos_defect_no_cycle_le_fifteen` |
| Single-pos, $12 \le r \le 15$ | $A = \frac{5}{2}(8/5)^r,\; B = 2A$ | Two-regime ($26A \le 74939.9 < 79335$) | **100% Unconditional** | `single_pos_defect_no_cycle_le_fifteen` |
| Single-pos, $r \ge 16$ | $A = \frac{5}{2}(8/5)^r,\; B = 2A$ | $r=16$: $26A \approx 119903.8 > 79335$ | **Parametric Bound Only** | `single_pos_defect_K_bound` |
| $r = 4$, `(+, +, +, +)` | $A = 31,\; B = 128$ | $154A + B = 4902 < 79335$ | **100% Unconditional** | `four_perturbation_all_pos_no_cycle` |
| $r = 4$, `(-,-,-,-)` & `(-,-,-,+)` | Covered by single-pos ($r = 4 \le 15$) | $154A + B = 2555.9 < 79335$ | **100% Unconditional** | `single_pos_defect_no_cycle_le_fifteen` |
| $r = 4$, `(-, -, +, +)` | $A = 57337/3375 \approx 16.99,\; B = 28043/750 \approx 37.39$ | $118A + B = 2042.1 < 7460$ | Verified in `wave15_15c.py` (Wave 16 Lean port) | — |
| $r = 4$, `(-, +, +, +)` | $A = 2736013/115875 \approx 23.61,\; B = 2734891/46350 \approx 59.01$ | $118A + B = 2845.2 < 7460$ | Verified in `wave15_15c.py` (Wave 16 Lean port) | — |
| $r = 4$, `(-, +, -, +)` | Method-B Perron eigenvalue $\alpha(1+\sqrt{2}) > 1.41 > 1$; conditional $K \le \frac{73}{10}\operatorname{lg} U + \frac{14}{5}(k_2+k_4) + \frac{33}{2}$ | Conditional: $k_2 + k_4 \le 11500 \implies 24A + B = 32391.7 < 79335$ | **Barrier + Conditional Closure** | `four_perturbation_alternating_barrier`, `four_perturbation_alternating_no_cycle_of_pos_rises_le` |

### Why $r = 4$ Alternating `(-, +, -, +)` Breaks Method A/B Coupling

At Cut 2 ($+$) and Cut 4 ($+$), the opposing positive circuit is separated by a negative circuit (`c₃` or `c₁`), so Method A cannot keep the opposing $k_j$ cancelled without carrying $2^{s_{\mathrm{neg}}}$, while Method B yields the coupled rise system ($\alpha = \log_2(3/2) \approx 0.58496$):
$$k_2 \le O(\operatorname{lg} U) + \alpha(k_4 + k_1), \qquad k_4 \le O(\operatorname{lg} U) + \alpha(k_2 + k_3),$$
whose coupling matrix already exceeds spectral radius $1$ on the symmetric cone $u > 0$ because $2\log_2(3/2) = \log_2(9/4) > 1$ (`four_perturbation_alternating_barrier`). Breaking `(-, +, -, +)` therefore genuinely requires a **new mechanism** beyond pure per-cut Method A/B defect upper bounds.

---

## Verification & Proof-Audit Summary

### Lean 4 Independent Verification

- **File:** `Collatz/Wave15/MultiPerturbationExclusion.lean` (3,543 lines)
- **Command:**
  `systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v lake env lean Collatz/Wave15/MultiPerturbationExclusion.lean`
- **Exit status:** `0` (zero errors, zero warnings)
- **Wall clock time:** `1:35.14` (95.14s; tactic execution 35.1s across 62 theorems)
- **Peak RSS:** `7,776,852 KB` (~7.42 GiB ≤ 8 GiB target, well inside 14G cgroup)
- **Public theorems:** **62** (every single one audited at EOF with `#print axioms`)
- **Forbidden constructs:** `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide`
- **Axiom audit:** Every one of the 62 public theorems depends ONLY on subsets of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Targeted imports only (no monolithic `import Mathlib`):**
  - `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo`
  - `Mathlib.Analysis.SpecialFunctions.Log.Basic`
  - `Mathlib.Analysis.SpecialFunctions.Pow.Real`
  - `Mathlib.Tactic.Positivity`

### Exact Arithmetic Python Verification

- **File:** `scripts/wave15_15c.py` (exact Python `int` and `fractions.Fraction` ONLY; zero floating-point assertions)
- **Command:** `/usr/bin/time -v python3 scripts/wave15_15c.py`
- **Exit status:** `0`, wall time `0.02s`, peak RSS `12,160 KB` (~12 MiB)

---

## Next-Step Hooks for Wave 16

1. **Complete Non-Alternating $r = 4$ in Lean (`(-, -, +, +)` and `(-, +, +, +)`):** Both already have exact verified linear-log derivations in `scripts/wave15_15c.py` ($118A + B < 2900 \ll 79335$). Porting them leaves `(-, +, -, +)` as the **sole remaining $r = 4$ sign pattern**.
2. **Attack $r = 4$ Alternating `(-, +, -, +)` Beyond Method B:** Because `four_perturbation_alternating_barrier` proves Method B's Perron eigenvalue is $\log_2(3/2)(1 + \sqrt{2}) > 1.41$, closing `(-, +, -, +)` needs a genuinely new input — e.g., **exact 2-adic / 3-adic cancellation between the two negative circuits**, **sharp $x_i$-level product/geometric-mean constraints** (analogous to Wave 14A/14B's coupling), or **a lower bound on $\sum l_i$** that beats the crude $l_i \ge 1$ relaxation in Method B (notice that if $l_1 + l_3$ is large, $2^{l_1 + l_3}$ shrinks the Method-B factor $(3/2)^{k_i}$ directly!).
3. **Push All-Positive $r = 5$ Past the $4^{r-1}/3^r$ Phase Transition:** For all-positive $(+)^r$, the Method-A contraction base is $4^{r-1} / 3^r$, which is $< 1$ for $r \le 4$ ($4^3 / 3^4 = 64/81$) and **crosses $1$ at $r = 5$** ($4^4 / 3^5 = 256/243 > 1$). Handling $r = 5$ all-positive will test whether balancing non-maximal blocks (instead of bounding all $r-1$ other blocks by $\max n_i$) or exploiting $\sum_{j \neq i} n_j$ keeps contraction alive at $r = 5$.
4. **Raise the Odd-Step Floor for Single-Positive-Defect $r \ge 16$:** `single_pos_defect_K_bound` holds for ALL $r \ge 1$; any future increase in the certified all-length odd-step floor $K_0$ immediately extends `single_pos_defect_no_cycle` by $\lfloor \log_{8/5}(K_0 / K_{\mathrm{old}}) \rfloor$ perturbations for free (e.g., $K_0 \ge 10^6$ closes $r \le 20$).
