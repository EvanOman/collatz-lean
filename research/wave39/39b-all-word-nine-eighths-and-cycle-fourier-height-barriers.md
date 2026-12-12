# Wave 39B — All-Word 18-Row `9/8` Arithmetic Dichotomy, Signed-Block/Reflection Fourier Barriers, and Infinite Strict Raney `D^{1 - o(1)}` Cancellation

## Overview

Wave 39B kernel-verifies three structural theorems governing the two flagship obstructions in Collatz dynamics: (i) the `9/8` paired-orbit realization problem for `{12, 21}^ℕ` words, and (ii) global cycle-finiteness barriers for additive-combinatorial, Fourier, and reduced-denominator height approaches.

- **Lean module:** `Collatz/Wave39/AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean` (4,657 lines; 23 public theorems + 7 public helper lemmas; 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 warnings; every public theorem verified with `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`; compiles in 38.09s at 7.11 GiB peak RSS).
- **Exact arithmetic verification script:** `scripts/wave39_39b.py` (exact integer/rational checks; exit code 0).

---

## Pillar 1 — All-Word 18-Row `9/8` Arithmetic Dichotomy & Full-Dimension (`dim → 1`) Bounded-Run Exclusion

### 1.1 Zero Nearest-Integer Innovations Genuinely Occur on Collatz Orbits

Earlier bounded-run arguments on `8 u_{n+1} = 9 u_n + b_n` could not rule out zero nearest-integer innovations `8 v_{n+1} - 9 v_n = 0` for the first differences `v_n = u_{n+1} - u_n`. Theorem `nine_eighths_zero_innovation_witness_121` certifies an explicit length-3 Collatz orbit witness:

- `Collatz.iter 5 121 = 137`, `Collatz.iter 5 137 = 155`, `Collatz.iter 5 155 = 175`
- Paired `9/8` states `u = (63, 71, 80, 90)` with `8 u_{n+1} = 9 u_n + b_n`, bit pattern `(b_0, b_1, b_2) = (1, 1, 0)`
- Differences `v = (8, 9, 10)` satisfying `8 · 9 - 9 · 8 = 0` and `8 · 10 - 9 · 9 = -1` (via `nine_eighths_innovation_identity`).

### 1.2 All-Word 18-Row Column-Count Residue and Sharp Dichotomy

For any binary word `b : ℕ → Bool` and width `L ≥ 1`, define the 18-row column sums
$$C_{L,j}(b) = \sum_{i=0}^{17} \mathbf{1}_{b(iL+j)=\mathrm{true}} \qquad (0 \le j < L)$$
and the unique least residue $R_L(b) \in [0, 8^L)$ solving
$$9^L R_L(b) \equiv -\sum_{j=0}^{L-1} 8^j 9^{L-1-j} C_{L,j}(b) \pmod{8^L}.$$

- **Column-permutation invariance (`colResidue_congr_colCount`, `colResidue_perm_invariant`):** $R_L(b)$ depends only on the column counts $(C_{L,j}(b))_{j < L}$, hence is invariant under arbitrary independent permutations of rows within every column $j < L$.
- **All-word 18-row dichotomy (`all_word_18_row_arithmetic_dichotomy`):** For every nonzero binary word `b : ℕ → Bool`:
  1. Either `b` is integer-realizable (`RealizesNineEighths b`, i.e., `∃ u₀ ≥ 1, ∀ t, 8 u_{t+1} = 9 u_t + b_t`), in which case
     $$R_L(b) \le 18 \cdot (u_0 + 1) \cdot \left(\frac{9}{8}\right)^{17L} \quad (\text{`realizesNineEighths_colResidue_bound`}),$$
  2. Or its normalized 18-row residue stays uniformly bounded away from zero along an infinite sequence of widths:
     $$\limsup_{L \to \infty} \frac{R_L(b)}{8^L} \ge \frac{1}{9 \prod_{i=1}^{17} (8^{i+1} + 9^i)}.$$
- **Exact characterization (`realizable_nine_eighths_iff_column_residue_little_o`):** For every nonzero `b : ℕ → Bool`,
  $$\mathrm{RealizesNineEighths}(b) \iff \lim_{L \to \infty} \frac{R_L(b)}{8^L} = 0.$$
  In particular, integer realizability of a nonzero `9/8` word is completely equivalent to the single analytic condition $R_L(b) = o(8^L)$ on its 18-row column sums, with an explicit universal gap separating $o(8^L)$ from non-realizable words.

### 1.3 Full-Dimension (`dim → 1`) Bounded-Run Excluded Family

Theorem `full_dimension_bounded_run_nine_eighths_exclusion` constructs, for every block length $m \ge 3$, an explicit family of binary words `b : ℕ → Bool` obtained by partitioning $\mathbb{N}$ into blocks of length $m$, allowing all $2^m - 2$ non-constant $m$-bit blocks freely outside a sparse reserved set of positions $\{18 \cdot 2^j - 1 : j \ge 1\}$ where the final bit of the block is forced so that the top octal digit of $R_{m 2^j}(b)$ satisfies $R_{m 2^j}(b) \ge 8^{m 2^j - 1}$.

Every word in this family satisfies:
1. **Bounded runs:** No run of identical bits exceeds length $2m - 2$.
2. **Large column residue:** $R_{m 2^j}(b) \ge 8^{m 2^j - 1}$ for all $j \ge 1$, hence excluded from positive integer `9/8` orbits (`¬ RealizesNineEighths b`) and therefore from `{12, 21}^ℕ` Collatz orbits.
3. **Full binary Hausdorff dimension as $m \to \infty$:** The prefix growth rate equals $(2^m - 2)^{N/m}$ (modulo the $O(\log N)$ reserved blocks), yielding binary dimension $\frac{\log_2(2^m - 2)}{m} \to 1$, with certified numerical witnesses:
   - $m = 5$: $\dim = 0.98137812\ldots > 981/1000$ (runs $\le 8$),
   - $m = 8$: $\dim = 0.99858559\ldots > 998/1000$ (runs $\le 14$),
   - $m = 12$: $\dim = 0.99994128\ldots > 9999/10000$ (runs $\le 22$, kernel-certified in Lean as `9999 / 10000 < Real.logb 2 (2^12 - 2) / 12`).

---

## Pillar 2 — Signed-Block Averaging, BGK Trivial-Mode, and All-Proper-Conductors Reflection Barriers

### 2.1 Exponential Lower Bound Against Subexponential Signed-Block Averaging

For any finite set $A$ of cardinality $M$ mapped into $\mathbb{Z}/D\mathbb{Z}$ and any nonempty subset of units $U \subseteq (\mathbb{Z}/D\mathbb{Z})^\times$ with $|U| = h$, define the signed block-averaged exponential sum
$$G(t) = \frac{1}{h} \sum_{u \in U} F(u t), \qquad F(t) = \sum_{a \in A} e_D(t \cdot g(a)).$$

- **Second moment (`blockAvgExpSum_second_moment_ge`):** $\frac{1}{D} \sum_{t \in \mathbb{Z}/D\mathbb{Z}} \|G(t)\|^2 \ge M / h$.
- **Fourth moment (`blockAvgExpSum_fourth_moment_le`):** $\frac{1}{D} \sum_{t \in \mathbb{Z}/D\mathbb{Z}} \|G(t)\|^4 \le E_D(A)$ (by Jensen's inequality on $\| \cdot \|^4$ and unit-dilation invariance of $\ell^4$).
- **Hölder $L^1$ lower bound (`blockAvgExpSum_l1_lower`):**
  $$\|G\|_1 := \frac{1}{D} \sum_t \|G(t)\| \ge \frac{(M/h)^{3/2}}{\sqrt{E_D(A)}}.$$
- **Exponential corridor barrier (`signed_block_averaging_exponential_barrier`):** Combining this with Wave 36B's carry-kernel additive energy bound yields, for every polynomial density loss $c \in \mathbb{N}$ and all sufficiently large ceiling-corridor parameters $(K, S)$,
  $$2^S \le \|G\|_1^{50} \cdot h^{75}, \qquad \text{equivalently} \qquad \|G\|_1 \ge 2^{S/50} \cdot h^{-3/2}.$$
  Thus any signed-block averaging scheme with subexponential block size $h = 2^{o(S)}$ still faces an exponential $L^1$ Fourier obstruction.

### 2.2 BGK Trivial-Mode Invariance Barrier

Theorem `bgk_trivial_mode_invariance_barrier` proves that for any prime modulus $p$, any finite family $A$ with zero-count $Z_p = |\{a \in A : g(a) = 0\}|$, and any nonempty $U \subseteq (\mathbb{Z}/p\mathbb{Z})^\times$:
1. $\sum_{t \ne 0} F(t) = p Z_p - |A|$,
2. $\sum_{t \ne 0} G_U(t) = p Z_p - |A|$ (strictly invariant under multiplicative averaging over any subgroup or subset $U$),
3. At maximal expansion $U = (\mathbb{Z}/p\mathbb{Z})^\times$, $G_U(t) = \frac{p Z_p - |A|}{p - 1}$ for every $t \ne 0$.

Consequently, Bourgain–Glibichuk–Konyagin multiplicative subgroup expansion cannot distinguish $Z_p = 0$ from $Z_p > 0$ via averaged off-zero cancellation alone without first knowing the trivial-mode total $p Z_p - |A|$.

### 2.3 All-Proper-Conductors and Full-Magnitude Reflection Barrier

Theorem `all_proper_conductors_and_magnitudes_reflection_barrier` proves that for **every** odd integer $D > 1$ coprime to $6$, there exist equicardinal sets $A, B \subseteq \mathbb{Z}/D\mathbb{Z}$ with:
- $0 \in A$ and $0 \notin B$,
- **Exact signed Fourier agreement at every nonprimitive frequency:** for all $t \in \mathbb{Z}/D\mathbb{Z}$ with $\gcd(t, D) > 1$,
  $$\sum_{a \in A} e_D(t a) = \sum_{b \in B} e_D(t b),$$
- **Exact Fourier magnitude agreement at every frequency:** for all $t \in \mathbb{Z}/D\mathbb{Z}$ (including all primitive frequencies!),
  $$\left\|\sum_{a \in A} e_D(t a)\right\| = \left\|\sum_{b \in B} e_D(t b)\right\|.$$

The construction partitions the prime factors $P$ of $D$ into two parity cases:
- If $|P|$ is odd, take signed cube $\prod_{p \in P} (\delta_0 - \delta_{D/p})$, splitting into even-cardinality ($A$) and odd-cardinality ($B$) subsets; reflection $a \mapsto (\sum_{p \in P} D/p) - a$ swaps $A$ and $B$.
- If $|P|$ is even, replace one prime factor $p_0 \in P$ by the 4-point symmetric difference $(\delta_0 + \delta_{3 D/p_0}) - (\delta_{D/p_0} + \delta_{2 D/p_0})$ (which is well-defined because $p_0 \ge 5$ as $\gcd(D, 6) = 1$) and multiply by $\prod_{p \in P \setminus \{p_0\}} (\delta_0 - \delta_{D/p})$; reflection $a \mapsto (3 D/p_0 + \sum_{p \in P \setminus \{p_0\}} D/p) - a$ swaps $A$ and $B$.

**Concrete witness (`cycle187_conductor_reflection_witness`):** For $D = 1{,}015{,}513 = 71 \times 14{,}303$ (which equals $D_{\mathrm{cyc}}/5$ for the $3n+5$ cycle starting at $187$), the 4-element reflection pair
$$A = \{0, 14374, 28677, 42909\}, \qquad B = \{71, 14303, 28606, 42980\} \pmod{1015513}$$
satisfies $B = 42980 - A$, $0 \in A$, $0 \notin B$, identical projections mod $71$ and mod $14303$, identical signed Fourier sums at all nonprimitive frequencies, and identical Fourier magnitudes at every frequency.

---

## Pillar 3 — Infinite Strict Raney Family with `D^{1 - o(1)}` Cancellation

### 3.1 Additive-Rectangle Cyclotomic Interlacing Construction

To refute every uniform positive-proportion lower bound $\log b \ge c K$ on the reduced cycle denominator $b = \mathrm{redDenom}(3, a) = |D| / \gcd(|D|, |Q|)$ for primitive strict Raney ceiling-corridor words, we construct an infinite family `strictRaneyInterlaced ell s p h`:

1. **Four 6-letter additive-rectangle prefixes (`rectPrefix_additive_rectangle`):**
   - `rectPrefix false false = [1, 1, 2, 2, 1, 2]` with $Q_3 = 977$,
   - `rectPrefix true false  = [2, 1, 1, 2, 2, 1]` with $Q_3 = 1375$,
   - `rectPrefix false true  = [2, 1, 1, 1, 2, 2]` with $Q_3 = 1151$,
   - `rectPrefix true true   = [1, 2, 2, 2, 1, 1]` with $Q_3 = 1549$,
   all having length $6$, sum $9$, and satisfying the exact additive rectangle identity
   $$977 + 1549 = 1375 + 1151 = 2526 \quad (\Delta_p = 398,\; \Delta_h = 174).$$
2. **Floor-increment suffix (`floorSuffix ell s`):** length $\ell - 6$ and sum $s - 9$ with all entries $\ge 1$ and prefix sums $\lfloor k(s-9)/(\ell-6) \rfloor$.
3. **Interlacing and Raney rotation:** For coprime $p, h \ge 2$ and an upper convergent $(\ell, s)$ satisfying $3^\ell < 2^s$ and $2^{phs} < 2 \cdot 3^{ph\ell}$, concatenate $r = ph$ blocks where block $i$ uses prefix $(\mathbf{1}_{p \mid i}, \mathbf{1}_{h \mid i})$, then rotate by $4$ to the unique strict discrepancy maximum at index $4$ of block $0$.
4. **Denominator collapse:** Writing $U = 2^s$, $V = 3^\ell$, and Lucas quotients $F_j = (U^j - V^j)/(U - V)$, the additive rectangle decomposes $Q_3(w)$ into three geometric sums divisible by $G = F_{ph} / (F_p F_h)$. Since $\gcd(F_p, F_h) = 1$ for coprime $p, h$ and `redDenom` is rotation-invariant (`redDenom_rotate`), we obtain
   $$\mathrm{redDenom}(3, a) \mid (U - V) F_p F_h \le U^{p+h}, \qquad D = U^{ph} - V^{ph} \ge U^{ph - 1}.$$

### 3.2 Main Theorems and Refutation

- **`infinite_strict_raney_subexponential_denom_family`:** For every $\varepsilon > 0$ and every threshold $K_0 \in \mathbb{N}$, there exist $K \ge K_0$ and a primitive strict Raney ceiling-corridor word $a$ (`IsStrictRaney a`, `IsCorridorWord K a`, `IsPrimitiveWord a`) with $D = \mathrm{cycD}(3, a) > 0$ such that
  $$\mathrm{redDenom}(3, a) \le D^\varepsilon \qquad \text{and} \qquad \gcd(|D|, |Q|) \ge D^{1 - \varepsilon}.$$
- **`refutes_uniform_positive_proportion_height_bound`:** For every constant $c > 0$, there is **no** threshold $K_0$ such that all primitive strict Raney ceiling-corridor words of length $K \ge K_0$ satisfy $\log(\mathrm{redDenom}(3, a)) \ge c K$.

### 3.3 Exact Verified Numerical Instances (`scripts/wave39_39b.py`)

| Parameters $(\ell, s, p, h)$ | $K = ph\ell$ | $S = phs = \mathrm{ceilS}(K)$ | $\mathrm{bits}(D)$ | $\mathrm{bits}(\gcd(D,Q))$ | $\mathrm{bits}(b)$ | Cancellation ratio $\frac{\log b}{\log D}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $(41, 65, 5, 7)$ | $1{,}435$ | $2{,}275$ | $2{,}274$ | $1{,}560$ | $714$ | $0.314$ |
| $(306, 485, 13, 17)$ | $67{,}626$ | $107{,}185$ | $107{,}183$ | $93{,}120$ | $14{,}063$ | $0.131$ |

Both instances satisfy exact strict Raney primitivity and exact divisibility $F_p F_h \mid b \mid (U - V) F_p F_h$.

---

## Lean Theorem Inventory

All 23 public theorems in `Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers`:

| Pillar | Public Theorem | Summary |
| --- | --- | --- |
| 1 | `nine_eighths_innovation_identity` | Exact second-difference identity $8 v_{n+1} - 9 v_n = b_{n+1} - b_n$ |
| 1 | `nine_eighths_zero_innovation_witness_121` | Certified Collatz orbit `121 → 137 → 155 → 175` with zero innovation |
| 1 | `colResidue_lt`, `colResidue_spec` | Well-definedness and congruence defining $R_L(b) \in [0, 8^L)$ |
| 1 | `colResidue_congr_colCount`, `colResidue_perm_invariant` | Dependence on column counts alone and column-permutation invariance |
| 1 | `realizesNineEighths_ge_seven` | Lower bound $u_0 \ge 7$ for nontrivial positive integer `9/8` orbits |
| 1 | `realizesNineEighths_colResidue_bound` | $R_L(b) \le 18(u_0+1)(9/8)^{17L}$ for realizable words |
| 1 | `all_word_18_row_arithmetic_dichotomy` | Exact all-word dichotomy with explicit universal gap constant |
| 1 | `realizable_nine_eighths_iff_column_residue_little_o` | Realizability $\iff R_L(b)/8^L \to 0$ |
| 1 | `full_dimension_bounded_run_nine_eighths_exclusion` | Excluded bounded-run family with $\dim \to 1$ and $> 9999/10000$ at $m=12$ |
| 2 | `blockAvgExpSum_second_moment_ge` | $\ell^2$ lower bound $M/h$ for unit-averaged Fourier sums |
| 2 | `blockAvgExpSum_fourth_moment_le` | $\ell^4$ upper bound $E_D(A)$ for unit-averaged Fourier sums |
| 2 | `blockAvgExpSum_l1_lower` | Hölder $L^1$ lower bound $(M/h)^{3/2}/\sqrt{E_D(A)}$ |
| 2 | `signed_block_averaging_exponential_barrier` | Exponential $2^S \le \|G\|_1^{50} h^{75}$ barrier on ceiling corridors |
| 2 | `bgk_trivial_mode_invariance_barrier` | Invariance of $\sum_{t \ne 0} G_U(t) = p Z_p - |A|$ and maximal-subgroup flattening |
| 2 | `all_proper_conductors_and_magnitudes_reflection_barrier` | Universal equicardinal $(A, B)$ reflection barrier for all odd $D > 1$ coprime to $6$ |
| 2 | `cycle187_conductor_reflection_witness` | Certified 4-element reflection witness modulo $1{,}015{,}513 = 71 \times 14{,}303$ |
| 3 | `redDenom_rotate` | Rotation invariance of `redDenom 3 a` |
| 3 | `rectPrefix_additive_rectangle` | Certified 6-letter additive rectangle $977 + 1549 = 1375 + 1151$ |
| 3 | `infinite_strict_raney_subexponential_denom_family` | Infinite primitive strict Raney family with $b \le D^\varepsilon$ and $\gcd(D,Q) \ge D^{1-\varepsilon}$ |
| 3 | `refutes_uniform_positive_proportion_height_bound` | Refutation of every uniform $\log b \ge c K$ height lower bound |
| All | `wave39b_master` | Master capstone bundling all three Wave 39B pillars |
