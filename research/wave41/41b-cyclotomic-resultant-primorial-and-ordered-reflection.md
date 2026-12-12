# Wave 41B: Global Cyclotomic Resultant Classification, Primorial `D^{1 - o(1)}` Cancellation (Test 26), & Genuine Ordered Strict Raney Reflection (Test 27)

- **Lean module:** `Collatz/Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean` (`47` public theorems/lemmas, `5,097` lines, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, targeted imports only, all `47/47` EOF `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, build time `1m00.54s`, peak RSS `7,918,072 KiB` (`7.55 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave41_41b.py` (exact arbitrary-precision verification of all `5,352` primitive `2..6`-block orderings, the `r = 105, ℓ = 306, s = 485` (`K = 32,130`) primorial strict Raney word including `gcd(Q, Φ_{105}(U, V)) = 1`, and the 8-word `187`-cycle ordered reflection + `rot j = 2` mod `71` separation, exit code `0`)
- **Builds directly on:** Wave 36B (`cycQ`, `cycD`, `redDenom`, `IsStrictRaney`, `IsPrimitiveWord`, `IsCorridorWord`, `RealizesCycle`), Wave 39B (`lucasQuot`, `redDenom_rotate`, `cycle187_conductor_reflection_witness`), and Wave 40B (`redDenom_rotate_gen`, additive-rectangle lower divisibility).

`Collatz.Conjecture` remains **OPEN** — neither proved nor disproved.

---

## 1. Executive Summary

Wave 41B settles three structural questions left open by Waves 39B–40B on all-`K` reduced cycle denominators `redDenom 3 a = D / gcd(D, Q(a))` and ordered word-recursion invariants:

1. **Pillar 1 — Global Cyclotomic Resultant Classification & Pure Ordered-Difference Obstruction:**
   For **any** primitive `r`-block valuation word (`r > 1`) partitioned into `r` blocks of equal length `ℓ ≥ 1` and equal exponent sum `s ≥ 1` (`U = 2^s > V = 3^ℓ`, `Δ = U - V > 0`, `D = U^r - V^r`) whose block numerators lie in an arithmetic progression `q_i = q_0 + T c_i` with `|c_i| ≤ M` and `gcd(T, D) = 1`, the active nontrivial `r`-th roots of unity `E = {ζ : ζ^r = 1, ζ ≠ 1, C(ζ) ≠ 0}` form a Galois-invariant union of primitive orders `d ∈ activeDivisors r c`, yielding an integer homogenized active polynomial `R_h(U, V) = ∏_{d ∈ activeDivisors r c} Φ_d(U, V) ∈ ℤ` of degree `e = |E| = ∑_{d ∈ activeDivisors r c} φ(d)` and the **global two-sided denominator sandwich** (`global_bounded_dictionary_denom_sandwich`):
   $$\left(\frac{V \sqrt{e}}{M r}\right)^e \;\le\; \mathrm{redDenom}\;3\;a \;\le\; \Delta \cdot R_h(U, V) \;\le\; \Delta \cdot (U + V)^e.$$
   In the ceiling corridor `U^r < 2 V^r`, Bernoulli's inequality forces `r < V` unconditionally, which yields two global corollaries with zero extra growth hypotheses:
   - **Unconditional denominator divergence across ALL bounded-dictionary equal-signature block orderings** (`unconditional_bounded_dictionary_denom_divergence`): regardless of how the `r` blocks are scrambled, primitivity forces `lcm(activeDivisors r c) = r`, hence `e → ∞`, forcing `redDenom 3 a → ∞`.
   - **Exact quantitative classification of near-total cancellation** (`near_total_cancellation_iff_sublinear_active_modes`): `log(redDenom 3 a) / log D → 0` if and only if `e / r → 0` (i.e. `gcd(D, Q) = D^{1 - o(1)} ↔ e = o(r)`).
   - **Pure zero-spectral-estimate ordered-difference obstruction** (`pure_ordered_difference_block_obstruction`): for any nonconstant cyclic block sequence with `q_i ≡ q_0 (mod T)`, `gcd(T, D) = 1`, and `L = lcm(T, 2)`, the reduced denominator `b = redDenom 3 a` satisfies `b · (max q_i - min q_i) ≥ (U + V) · L`.

2. **Pillar 2 (Test 26) — Infinite Primitive-Only Strict Raney `D^{1 - o(1)}` Family Defeating EVERY Proper-Period Additive Decomposition:**
   Wave 39B–40B's `D^{1 - o(1)}` cancellation families relied on 2-factor proper-period additive rectangles `q_i = q_0 + c_p 1_{p ∣ i} + c_h 1_{h ∣ i}`. Wave 41B eliminates every proper-period mode completely. Using four certified 7-letter prefixes of length `7` and sum `11` (`Q = 2971, 3511, 4051, 4591 = 3511 + 540 c` for `c ∈ {-1, 0, 1, 2}`) and the CRT Möbius-like sum `c(i) = c_+(i) + c_-(i)` over any admissible squarefree odd product `r` (starting at `r = 3·5·7 = 105` and containing all odd primorials `∏_{3 ≤ p ≤ P} p`), rotated by `2` after appending the common floor-increment suffix `floorSuffix7`:
   - Every word is **primitive, strictly Raney, and in the ceiling corridor** (`strictRaneyPrimorial_raney_and_prim`);
   - Every proper-divisor Fourier mode vanishes identically (`activeDivisors r c = {r}`, `e = φ(r)`, `primorial_activeDivisors_eq_singleton`);
   - `Nat.Coprime (cycQ 3 a).natAbs (Φ_r(U, V)).natAbs` holds unconditionally, giving the **exact reduced denominator** `redDenom 3 a = Φ_r(U, V) · (Δ / gcd(q_0, Δ))` (`strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom`);
   - By Euler's product `φ(r)/r = ∏_{p ∣ r} (1 - 1/p) → 0`, for every `ε > 0`, `K₀`, and `M`, there exist words in the family with `K₀ ≤ K`, `M < redDenom 3 a`, and `redDenom 3 a ≤ (cycD 3 a)^ε` (`test26_infinite_primorial_strict_raney_family`);
   - For reduced convergents `gcd(ℓ, s) = 1`, **every** rotation and **every** homogeneous reblocking into `t > 1` equal-signature blocks satisfies `t ∣ r` and **cannot** be written as any sum of proper-period functions `∑_{d ∣ t, d < t} f_d(i mod d)` (`strictRaneyPrimorial_defeats_all_proper_period_decompositions`).

3. **Pillar 3 (Test 27) — Genuine Ordered Strict Raney Reflection Counterexample (`187`-Cycle Conductor `M = 71 · 14303`) & Exact `rot j = 2` Invariant:**
   Wave 39B's reflection witness worked on abstract subsets of `ZMod M`. Wave 41B lifts it to **8 genuine primitive strict Raney 17-letter words** at `(K, S, D) = (17, 27, 5077565)`, `M = D / 5 = 1015513 = 71 · 14303`, partitioned into two 4-word ensembles `A` and `B` where `A` contains the actual `3x + 5` `187`-cycle (`Row 0`, `Q = 189900931 = 187 M`):
   - `Q(B) ≡ 411974 - Q(A) (mod M)` as multisets;
   - `A` and `B` match identically on all proper CRT projections mod `71` and mod `14303`, all Fourier magnitudes `‖∑_{w ∈ A} e^{2πi k Q(w)/M}‖ = ‖∑_{w ∈ B} e^{2πi k Q(w)/M}‖` (`∀ k : ZMod M`), all ordered difference multisets mod `M`, AND the `rot j = 1` projection mod `71` (`{0, 0, 48, 48}`), yet `0 ∈ Q(A) mod M` while `0 ∉ Q(B) mod M`;
   - The exact **rotation-conditioned congruence** `2^{prefixSum a j} · Q(a.rotate j) ≡ 3^j · Q(a) (mod m)` (`∀ m ∣ D`, `cycQ_rotate_congruence`) breaks the reflection at **`j = 2` mod `71`**:
     $$R_{71, 2}(A) = \{0, 0, 1, 36\} \;\ne\; \{0, 0, 1, 1\} = R_{71, 2}(B).$$

---

## 2. Pillar 1 — Global Cyclotomic Resultant Classification & Ordered-Difference Obstruction

### 2.1 Homogenized Cyclotomic Infrastructure & Active Spectral Support

Given a polynomial `P ∈ ℤ[X]` of degree `≤ d`, define its degree-`d` homogenization
$$\mathrm{homogEval}(P, d, U, V) \;=\; \sum_{i=0}^{d} P_i\, U^i V^{d - i},$$
and for `d ≥ 1` define the homogenized `d`-th cyclotomic value
$$\Phi_d(U, V) \;=\; \mathrm{homogCyclo}\;d\;U\;V \;=\; \mathrm{homogEval}(\Phi_d, \varphi(d), U, V).$$
For any `0 < V < U` (`homogCyclo_ge_pow`, `homogCyclo_le_add_pow`, `prod_homogCyclo_eq_lucasQuot`):
- `0 < Φ_d(U, V)` and `V^{φ(d)} ≤ Φ_d(U, V) ≤ (U + V)^{φ(d)}` (the lower bound is proved via `‖x - ζ‖² - ‖1 - ζ‖² = (x - 1)(x + 1 - 2 Re ζ) ≥ 0` for `x = U/V > 1, ‖ζ‖ = 1` combined with `1 ≤ Φ_d(1)`),
- `∏_{d ∣ r, d > 1} Φ_d(U, V) = lucasQuot U V r = (U^r - V^r) / (U - V)`,
- `Φ_{m t}(U, V) ∣ Φ_t(U^m, V^m)` (`homogCyclo_dvd_homogCyclo_pow`).

For a sequence `c : ℕ → ℤ` of length `r > 1`, define `C(X) = ∑_{i=0}^{r-1} c_i X^i ∈ ℤ[X]`, and split the proper-and-top nontrivial divisors of `r` into:
- `activeDivisors r c = {d ∈ r.divisors.erase 1 | ¬ Φ_d ∣ C}`,
- `inactiveDivisors r c = {d ∈ r.divisors.erase 1 | Φ_d ∣ C}`,
- `R(X) = ∏_{d ∈ activeDivisors r c} Φ_d(X)`, `S(X) = ∏_{d ∈ inactiveDivisors r c} Φ_d(X)`,
- `e = activeModeCount r c = ∑_{d ∈ activeDivisors r c} φ(d)`,
- `R_h(U, V) = activeHomog r c U V = ∏_{d ∈ activeDivisors r c} Φ_d(U, V)`.

Because each `Φ_d` is irreducible over `ℚ` (`Polynomial.cyclotomic_eq_minpoly_rat`), `activeRoots_spec` proves that the set `E = {ζ ∈ ℂ | ζ^r = 1, ζ ≠ 1, C(ζ) ≠ 0}` is **exactly** the root set of `R`, with `|E| = e` and `R_h(U, V) = V^e ∏_{ζ ∈ E} (U/V - ζ) ∈ ℤ`.

### 2.2 Core Pillar 1 Lean Theorems

| Lean Declaration | Statement Summary |
|---|---|
| `ordered_block_recursion_exact` | Exact integer identity `cycQ 3 w = q_0 · lucasQuot U V r + T · homogEval (coeffPoly r c) (r - 1) U V` for any `r` equal-signature blocks with `q_i = q_0 + T c_i`. |
| `inactivePoly_dvd_coeffPoly` | `S(X) ∣ C(X)` in `ℤ[X]` (via coprimality of distinct cyclotomic polynomials over `ℚ` and Gauss's lemma for monic factors). |
| `cyclotomic_resultant_divisibility` | For `gcd(T, D) = 1`, `gcd((cycQ 3 w).natAbs, R_h(U, V).natAbs) ∣ |Res(R, C)|` (combining Bézout identity `A R + B C = Res(R, C)` in `ℤ[X]` with homogenization). |
| `resultant_parseval_amgm_bound` | For `|c_i| ≤ M` and `e ≥ 1`, `|Res(R, C)| ≤ (M r / √e)^e` (via `Res(R, C) = ∏_{ζ ∈ E} C(ζ)`, AM–GM on `‖C(ζ)‖²`, and exact DFT Parseval `∑_{ζ^r = 1} ‖C(ζ)‖² = r ∑ |c_i|² ≤ M² r²`). |
| `global_bounded_dictionary_denom_sandwich` | Global two-sided sandwich `(V √e / (M r))^e ≤ redDenom 3 a ≤ Δ · R_h(U, V) ≤ Δ · (U + V)^e` (and `redDenom 3 a ∣ Δ · R_h(U, V)`). |
| `primitive_seq_lcm_activeDivisors` & `activeModeCount_gt_of_primitive` | For any primitive sequence `c`, `lcm(activeDivisors r c) = r`; consequently `∀ B, ∃ R₀, ∀ r ≥ R₀, B < e` (bounding `lcm` by `∏_{φ(d) ≤ B} d`). |
| `unconditional_bounded_dictionary_denom_divergence` | In the ceiling corridor `U^r < 2 V^r` (`r < V`), for any fixed `M ≥ 1` and `B`, there exists `R₀` such that **every** primitive `r`-block ordering (`r ≥ R₀`) obeys `B < redDenom 3 a`. |
| `near_total_cancellation_iff_sublinear_active_modes` | Exact quantitative equivalence in the ceiling corridor: `log(redDenom 3 a) / log D → 0 ↔ e / r → 0` (via explicit universal constants bounding `e/r` above and below in terms of `log b / log D`). |
| `pure_ordered_difference_block_obstruction` | Zero-spectral-estimate obstruction: for any nonconstant cyclic block sequence with `q_i ≡ q_0 (mod T)`, `gcd(T, D) = 1`, `L = lcm(T, 2)`, `redDenom 3 a · (max q_i - min q_i) ≥ (U + V) · L`. |

### 2.3 Exhaustive Verification Over All 5,352 Primitive `2..6`-Block Orderings (`scripts/wave41_41b.py`)

Using the four certified Pillar 2 prefixes (`c ∈ {-1, 0, 1, 2}`, `M = 2`) padded to ceiling-corridor convergent `(ℓ = 41, s = 65)` (`U = 2^{65}, V = 3^{41}`, `T = 540 · 3^{34}`), `scripts/wave41_41b.py` checked **every single primitive ordering** for `r = 2, 3, 4, 5, 6`:

| `r` | Primitive Orderings | Exact Recursion | `V^e ≤ R_h ≤ (U+V)^e` | Resultant Divisibility & Parseval Bound | Two-Sided Sandwich | Pure Ordered-Difference Obstruction |
|---:|---:|---|---|---|---|---|
| `2` | `12` | 12 / 12 PASS | 12 / 12 PASS | 12 / 12 PASS | 12 / 12 PASS | 12 / 12 PASS |
| `3` | `60` | 60 / 60 PASS | 60 / 60 PASS | 60 / 60 PASS | 60 / 60 PASS | 60 / 60 PASS |
| `4` | `240` | 240 / 240 PASS | 240 / 240 PASS | 240 / 240 PASS | 240 / 240 PASS | 240 / 240 PASS |
| `5` | `1,020` | 1,020 / 1,020 PASS | 1,020 / 1,020 PASS | 1,020 / 1,020 PASS | 1,020 / 1,020 PASS | 1,020 / 1,020 PASS |
| `6` | `4,020` | 4,020 / 4,020 PASS | 4,020 / 4,020 PASS | 4,020 / 4,020 PASS | 4,020 / 4,020 PASS | 4,020 / 4,020 PASS |
| **Total** | **`5,352`** | **5,352 / 5,352 PASS** | **5,352 / 5,352 PASS** | **5,352 / 5,352 PASS** | **5,352 / 5,352 PASS** | **5,352 / 5,352 PASS** |

---

## 3. Pillar 2 (Test 26) — Infinite Primitive-Only Strict Raney `D^{1 - o(1)}` Primorial Family

### 3.1 Certified 4-Prefix Arithmetic Progression (`primorialPrefix_exact_values`)

All four prefixes have length `7`, exponent sum `11`, all letters `≥ 1`, and step `540 = 2² · 3³ · 5`:

| `c` | Prefix `primorialPrefix c` | `cycQ 3` | Arithmetic Progression |
|---:|---|---:|---|
| `-1` | `[1, 1, 1, 3, 1, 1, 3]` | `2,971` | `3,511 - 540` |
| `0` | `[1, 2, 1, 2, 1, 1, 3]` | `3,511` | `3,511` |
| `+1` | `[1, 1, 2, 1, 3, 2, 1]` | `4,051` | `3,511 + 540` |
| `+2` | `[1, 3, 1, 1, 1, 1, 3]` | `4,591` | `3,511 + 2 · 540` |

### 3.2 Primorial Coefficient Construction & Exact CRT Factorization

Call an integer `r` an **admissible primorial** (`IsAdmissiblePrimorial r`) if `1 < r`, `Odd r`, `Squarefree r`, `3 ≤ r.primeFactors.card`, and `∀ p ∈ r.primeFactors, p - 1 < r / p`. The smallest admissible value is `r = 3 · 5 · 7 = 105`, and every odd primorial `∏_{3 ≤ p ≤ P} p` (`P ≥ 7`) is admissible (`oddPrimorial_admissible`).

For `i ∈ {0, ..., r - 1}`, define
$$c_+(i) = \prod_{p \mid r} \bigl(\mathbf{1}_{p \mid i} - \mathbf{1}_{i \equiv 1 \pmod p}\bigr), \quad c_-(i) = \prod_{p \mid r} \bigl(\mathbf{1}_{p \mid i} - \mathbf{1}_{i \equiv -1 \pmod p}\bigr), \quad c(i) = c_+(i) + c_-(i).$$
- `primorialCoeff_values_and_unique_two`: `c(i) ∈ {-1, 0, 1, 2}` for all `i`, and `c(i) = 2 ↔ i = 0` on `{0, ..., r - 1}` (since `r` is odd, `i ≡ 0, 1, -1 (mod p)` are pairwise disjoint; `c(i) = 2` requires `c_+(i) = c_-(i) = 1`, which forces `p ∣ i` for every `p ∣ r`, hence `r ∣ i`).
- `primorial_poly_eval_root_of_unity`: in **any** commutative ring `R` and any `ζ ∈ R` with `ζ^r = 1`, letting `m_p` be the CRT idempotent (`m_p ≡ 1 (mod p)`, `m_p ≡ 0 (mod r/p)`):
  $$\zeta \cdot C(\zeta) \;=\; \bigl(\zeta + (-1)^{\omega(r)}\bigr) \prod_{p \mid r} \bigl(1 - \zeta^{m_p}\bigr).$$
- `primorial_activeDivisors_eq_singleton`: if `ζ ∈ ℂ` has exact order `d ∣ r` with `d < r`, some prime `p ∣ (r/d)` forces `d ∣ m_p`, hence `1 - ζ^{m_p} = 0`, killing `C(ζ)`. Conversely, for a primitive `r`-th root `ζ`, every factor `1 - ζ^{m_p} ≠ 0` and `ζ ≠ ±1` (since `r ≥ 105 > 2`), so `C(ζ) ≠ 0`. Thus `activeDivisors r c = {r}` and `activeModeCount r c = φ(r)`.

### 3.3 Exact Coprimality, Exact Denominator, & Defeat of All Proper-Period Decompositions

Appending the common `floorSuffix7 ell s` (length `ℓ - 7`, sum `s - 11`) to each prefix `primorialPrefix (c i)` and rotating left by `2` yields `strictRaneyPrimorial ell s r`:
- `strictRaneyPrimorial_raney_and_prim`: every word in the family is **strictly Raney** (because position `2` of block `0`, inside the unique `c(0) = 2` prefix `[1, 3, 1, 1, 1, 1, 3]`, achieves the unique strict global maximum of the discrepancy walk `s · j - ℓ · prefixSum(j)`!) and **primitive** (because `c(0) = 2` is unique).
- `strictRaneyPrimorial_coprime_cyclotomic_and_exact_denom`: every prime `q ∣ Φ_r(U, V)` satisfies `q ∤ r` (if `q ∣ r`, then `Φ_r(X) ∣ Φ_{r/q}(X^q)` and Fermat `ζ^q = ζ` in `ZMod q` would force `r/q = orderOf ζ ∣ q - 1`, contradicting `q - 1 < r/q`!), hence `ζ = U/V ∈ (ZMod q)ˣ` has exact multiplicative order `r` (`r ∣ q - 1`). In particular `q > 5`, so `540 ≢ 0 (mod q)`, `ζ ≠ ±1`, and `1 - ζ^{m_p} ≠ 0` in `ZMod q`, proving `Nat.Coprime (cycQ 3 a).natAbs (Φ_r(U, V)).natAbs` and the **exact denominator identity**:
  $$\mathrm{redDenom}\;3\;a \;=\; \Phi_r(U, V) \cdot \frac{\Delta}{\gcd(|q_0|, \Delta)}.$$
- `strictRaneyPrimorial_defeats_all_proper_period_decompositions`: when `Nat.Coprime ℓ s`, for **every** rotation `k` and **every** homogeneous reblocking of `(strictRaneyPrimorial ell s r).rotate k` into `t > 1` equal-signature blocks `B'_0, ..., B'_{t-1}`:
  1. `t ∣ r`, AND
  2. `i ↦ cycQ 3 (B'_i)` **cannot** equal any proper-period additive sum `∑_{d ∣ t, d < t} f_d(i mod d)` (because any such sum would force `Φ_t(U^{r/t}, V^{r/t}) ∣ Q(a.rotate k)`, hence `Φ_r(U, V) ∣ Q(a.rotate k)` via `homogCyclo_dvd_homogCyclo_pow`, contradicting `gcd(Q(a), Φ_r(U, V)) = 1`!).
- `test26_infinite_primorial_strict_raney_family`: combining Euler's product `φ(r)/r → 0` (from divergence of `∑ 1/p`) with reduced upper convergents (`exists_reduced_upper_convergent`), for every `ε > 0`, `K₀`, and `M`, there exist `(ℓ, s, r)` with `a = strictRaneyPrimorial ell s r` strictly Raney, primitive, in the ceiling corridor, `K₀ ≤ a.length`, `M < redDenom 3 a`, `redDenom 3 a ≤ (cycD 3 a)^ε`, `activeDivisors r c = {r}`, and defeating every proper-period additive decomposition at every homogeneous reblocking and rotation.

### 3.4 Exact Verification at `r = 105, ℓ = 306, s = 485` (`K = 32,130`)

`scripts/wave41_41b.py` verified the first admissible primorial word (`r = 3 · 5 · 7 = 105`, `ℓ = 306`, `s = 485`, `gcd(306, 485) = 1`) in full arbitrary-precision arithmetic:

| Parameter | Exact Value |
|---|---|
| `(r, ℓ, s)` | `(105, 306, 485)` |
| `(K, S)` | `(32,130, 50,925)` (`3^K < 2^S < 2 · 3^K`) |
| `bit_length(D)` | `50,922` bits |
| `bit_length(Φ_{105}(U, V))` | `23,280` bits |
| `bit_length(redDenom 3 a)` | `23,756` bits |
| `gcd(Q, Φ_{105}(U, V))` | **`1`** (exact coprimality) |
| `gcd(q_0, Δ)` | **`1`** |
| `redDenom == Φ_{105} · (Δ / gcd(q_0, Δ))` | **`True`** |
| `log(b) / log(D)` vs `φ(105) / 105` | `0.466501` vs `0.457143` (`48 / 105`) |
| Strict Raney / Primitive / Zero nonprimitive modes | **`True` / `True` / `True`** |

---

## 4. Pillar 3 (Test 27) — Genuine Ordered Strict Raney Reflection Counterexample & Exact `rot j = 2` Invariant

### 4.1 The Eight Genuine Primitive Strict Raney 17-Letter Words (`(K, S, D) = (17, 27, 5077565)`)

At `(K, S) = (17, 27)`, `D = 2^{27} - 3^{17} = 5,077,565 = 5 · 1,015,513`, with `M = D / 5 = 1,015,513 = 71 · 14,303`. All 8 words below are kernel-verified (`test27_rows_genuine_strict_raney_primitive`) to have length `17`, sum `27`, strict Raney property, and primitivity:

| Row | Set | Word (`K = 17, S = 27`) | `Q(w)` | `Q(w) mod M` | `Q(w) mod 71` | `Q(w) mod 14303` | `Q(rot 1) mod 71` | `Q(rot 2) mod 71` |
|---:|:---:|---|---:|---:|---:|---:|---:|---:|
| **0** | **`A`** | `[1,1,1,1,1,2,1,1,2,1,2,3,2,1,1,1,5]` | `189,900,931 = 187 M` | **`0`** | `0` | `0` | `0` | `0` |
| **3** | **`A`** | `[1,2,1,1,1,2,1,2,3,1,2,1,1,1,2,3,2]` | `191,063,304` | `146,860` | `32` | `3,830` | `48` | `36` |
| **5** | **`A`** | `[1,1,2,1,1,2,1,1,1,1,4,1,1,1,1,2,5]` | `190,180,348` | `279,417` | `32` | `7,660` | `48` | `1` |
| **6** | **`A`** | `[1,2,1,2,1,2,2,1,1,2,1,2,1,2,1,2,3]` | `190,298,602` | `397,671` | `0` | `11,490` | `0` | `0` |
| **1** | **`B`** | `[1,1,1,1,1,1,2,3,1,2,2,1,3,1,1,2,3]` | `190,930,747` | `14,303` | `32` | `0` | `48` | `1` |
| **2** | **`B`** | `[1,1,1,1,1,1,1,2,2,3,1,1,4,1,1,2,3]` | `191,049,001` | `132,557` | `0` | `3,830` | `0` | `0` |
| **4** | **`B`** | `[1,1,2,1,1,1,1,1,1,1,3,2,2,3,1,1,4]` | `191,181,558` | `265,114` | `0` | `7,660` | `0` | `0` |
| **7** | **`B`** | `[1,1,2,1,1,1,1,1,1,4,3,1,1,3,1,2,2]` | `191,328,418` | `411,974` | `32` | `11,490` | `48` | `1` |

### 4.2 Exact Invariance vs. Exact Rotation-`j = 2` Separation

1. **Exact Rotation-Conditioned Congruence (`cycQ_rotate_congruence`):**
   For every word `a` (`∀ v ∈ a, 1 ≤ v`), every modulus `m ∣ (cycD 3 a).natAbs`, and every `j : ℕ`:
   $$2^{\mathrm{prefixSum}(a, j)} \cdot Q(a.\mathrm{rotate}\;j) \;\equiv\; 3^j \cdot Q(a) \pmod{m}.$$
   At `j = 1`, `a_0 = 1` for every strict Raney word (`17 · a_0 < 27 ⇒ a_0 = 1`), so `2 · Q(a.rotate 1) ≡ 3 · Q(a) (mod 71)` determines `Q(a.rotate 1) mod 71` purely as a function of `Q(a) mod 71`! Thus `rot j = 1` **cannot** break the reflection (`R_{71, 1}(A) = R_{71, 1}(B) = {0, 0, 48, 48}`).
2. **Exact Separation at `j = 2` (`test27_genuine_ordered_reflection_and_rot2_separation`):**
   At `j = 2`, the second letter `a_1` varies between `1` and `2` across the 8 genuine strict Raney words (`Row 3` has `a_0 = 1, a_1 = 2`, giving `2^3 · Q(rot 2) ≡ 9 · 32 (mod 71) ⇒ Q(rot 2) ≡ 36 (mod 71)`, whereas `Row 1, 5, 7` have `a_0 = a_1 = 1`, giving `2^2 · Q(rot 2) ≡ 9 · 32 (mod 71) ⇒ Q(rot 2) ≡ 1 (mod 71)`). Consequently, while `A` and `B` are **100% indistinguishable** by:
   - proper CRT projections mod `71` (`{0, 0, 32, 32}`) and mod `14303` (`{0, 3830, 7660, 11490}`),
   - all Fourier magnitudes `‖∑_{w ∈ A} e^{2πi k Q(w)/M}‖ = ‖∑_{w ∈ B} e^{2πi k Q(w)/M}‖` (`∀ k : ZMod M`),
   - all ordered difference multisets `{(Q(w_1) - Q(w_2)) mod M}`,
   - and `rot j = 1` projections mod `71` (`{0, 0, 48, 48}`),

   the `j = 2` rotation-conditioned invariant **cleanly separates** the `187`-cycle ensemble `A` from the zero-free ensemble `B`:
   $$R_{71, 2}(A) = \{0, 0, 1, 36\} \;\ne\; \{0, 0, 1, 1\} = R_{71, 2}(B).$$

---

## 5. Elimination Filter Additions (Tests 26–27)

Wave 41B appends **two new kernel-verified barrier gates** to the 25-Test Elimination Filter:

| Test # | Sealed / Refuted Mechanism | Core Barrier Reason | Canonical Lean Witness |
|---:|---|---|---|
| **26** | Any cycle-finiteness or denominator lower-bound method assuming `log b ≥ c K`, bounded-order modes, or proper-period additive block decompositions | Infinite primitive strict Raney ceiling-corridor primorial family achieves `b ≤ D^ε` (`∀ ε > 0`) with `activeDivisors = {r}` (ZERO nonprimitive modes), `redDenom = Φ_r(U, V) · (Δ / gcd(q_0, Δ)) → ∞`, and defeats EVERY proper-period additive decomposition at EVERY homogeneous reblocking and rotation | `Wave41`: `test26_infinite_primorial_strict_raney_family`, `strictRaneyPrimorial_defeats_all_proper_period_decompositions` |
| **27** | Any unordered residue-multiset, proper-factor CRT, Fourier-magnitude, ordered-difference, or `rot j = 1` zero-exclusion argument on genuine strict Raney ensembles | Explicit 8-word genuine primitive strict Raney ensemble (`A` vs `B`) at `(17, 27, 5077565)`, `M = 71 · 14303`: `A` realizes the `3x + 5` `187`-cycle (`0 ∈ Q(A) mod M`) while `0 ∉ Q(B) mod M`, yet `A` and `B` match on mod `71`, mod `14303`, all Fourier magnitudes on `ZMod M`, all ordered differences mod `M`, and `rot j = 1` mod `71`; separation first occurs via ordered prefix-sum rotation congruence at `j = 2` (`{0,0,1,36} ≠ {0,0,1,1}`) | `Wave41`: `test27_genuine_ordered_reflection_and_rot2_separation`, `cycQ_rotate_congruence` |

---

## 6. Verification & Axiom Audit Summary

- **Lean compile:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean`
  - Exit status: **`0`**
  - Wall clock: **`1m00.54s`**
  - Peak RSS: **`7,918,072 KiB` (`7.55 GiB`)**
  - Errors / Warnings: **`0` / `0`**
  - Lines: **`5,097`**
  - Public theorems & lemmas: **`47`** (`47/47` verified by EOF `#print axioms`, every single one strictly `⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms)
- **Python verification:** `python3 scripts/wave41_41b.py` — exit code **`0`** (`5,352` primitive `2..6`-block orderings + `K = 32,130` `r = 105` primorial word + `8`-word `187`-cycle reflection & `rot j = 2` mod `71` separation).
- **Isolation & Hygiene:** Zero modifications to `Collatz.lean`, `README.md`, `docs/STATUS.md`, `research/LEDGER.md`, or `Collatz/Statement.lean`; zero public-hygiene leaks across all 3 deliverables.
