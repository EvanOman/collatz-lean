# Stage-2 Certified Permanent-Theory Dossier #9 — Divergent-Orbit Atoms, Superlinear Parity Complexity & Elementary Two-Prime Hankel Exclusions

> **Epistemic Status:** **`STAGE-2 CERTIFIED`** (Stage-1 Waves 102A & 103A; independent hostile cross-model referee certification Wave 104, `112/112` exact integer/rational checks passing, errata `E1–E12` absorbed). Mathematical paper proofs; 0 lines of Lean. Theorems 9.1, 9.2, and 9.5 are elementary (Theorem 9.2 uses non-ergodic Shannon–McMillan–Breiman); Theorems 9.3 and 9.4 use Schlickewei's `p`-adic Subspace Theorem (Bilu, Bourbaki 967, *arXiv:0907.2098*, Thm 2.3′) and, for Theorem 9.4, finiteness of nondegenerate `S`-unit solutions (Evertse 1984 / van der Poorten–Schlickewei 1982).
> **Scope Boundary:** Permanent structure theory for any *hypothetical* divergent orbit. Provides no cycle exclusion, no proof of `NoDivergence`, no fixed-map bound `μ({-1}) ≤ c < 1`, and no universal superquadratic complexity bound. All statements hold verbatim for `3x - 1` and `3x + 5` (Meta-Barrier `F1`); the archimedean margins of Theorem 9.5 fail for `5x + 1` (`c_2 < 0`) and `7x + 1` (`c_1 < 0`).

---

## 0. Setting & Haar Ergodicity (`Lemma 0`)

Work in shortcut time throughout. A **finite Haar table** of level `a ≥ 1` (`D = 2^{a - 1}`) is the map
$$T(x) = \begin{cases} x/2 & \text{if } x \text{ is even,} \\ (3x + r_i)/2 & \text{if } x \equiv i \pmod{2^a} \text{ is odd,} \end{cases}$$
with odd integer offsets `|r_i| ≤ B` such that `τ : i ↦ (3i + r_i)/2 \bmod D` is a bijection from the `D` odd classes mod `2^a` onto `ℤ/Dℤ`. Ordinary Collatz is `a = 1, r_1 = 1` (contracting one forced halving in [`Collatz/Statement.lean`](../../Collatz/Statement.lean); standard-time empirical measures transfer via `(μ + (3x+1)_* μ|_{\text{odd}})/(1 + p)`, and standard parity words via `1 ↦ 10, 0 ↦ 0`, preserving nonzero atoms bijectively and linear complexity up to factor `2`).

Set `λ = \log_2 3`, `g = λ - 1`, `θ = 1/λ`. Let `(x_t)_{t ≥ 0} ⊂ ℤ` be a divergent orbit (`|x_t| → ∞`), `K(t)` its odd count before `t`, and let `Γ` be a weak-* cluster point of `N^{-1} ∑_{t < N} δ_{(x_t, x_t)}` on `ℤ_2 × ℤ_3` with marginals `μ` (`T`-invariant) and `ν`; set `p := μ(\text{odd}) ≥ θ`.

> **Lemma 0 (Haar Mixing for Every Finite Haar Table, `[P]`):**
> For every finite Haar table `T` of level `a ≥ 1`, normalized `ℤ_2`-Haar measure is mixing with Kolmogorov–Sinai entropy `1` bit.

*Proof.* Legal slot words of length `n + 1` biject with residue classes mod `2^{a + n}`, so the slot coding sends `ℤ_2`-Haar measure to the Markov chain on `ℤ/2^aℤ` in which every slot has two equiprobable successors. Projecting to `ℤ/Dℤ` gives a `2`-regular balanced digraph (in-edges of `y`: from `2y \bmod D` and from `τ^{-1}(y)`). Every class connects to `0` via `y → 2y → 4y → \cdots → 2^{a - 1} y ≡ 0 \pmod D`, so the balanced digraph is weakly—hence strongly—connected. Because both lifts of every class mod `D` appear together as successors, the chain on `ℤ/2^aℤ` is irreducible; the self-loop `0 → 0` makes it aperiodic. Hence Haar is mixing with entropy `1` bit, and the Lebesgue decomposition is `T`-equivariant because affine branches preserve null sets. `∎`

---

## 1. Theorem 9.1 — Exact `2`-Adic/`3`-Adic Atom Matching & Resolution of Dossier #6 Erratum `E2` (`[P]`)

> **Theorem 9.1 (`[P]`):** Let `Γ` be a weak-* cluster point of `N^{-1} ∑_{t < N} δ_{(x_t, x_t)}` on `ℤ_2 × ℤ_3` with marginals `μ, ν`.
> - **(a) Nonzero Atom Matching:** Every atom of `μ` other than `0`, and every atom of `ν`, is a rational periodic point `a ∉ \{0\}` of `T` with odd, `3`-free denominator, and `μ(\{a\}) = ν(\{a\}) = Γ(\{(a, a)\})`.
> - **(b) Unit-Offset `0`-Fiber & Full `E2` Resolution:** If all offsets `r_i` are prime to `3` (e.g., `3x ± 1`, `3x + 5`), then `ν(3 ℤ_3) = 0` and
>   $$\Gamma\big|_{\{0\} \times \mathbb{Z}_3} = \mu(\{0\}) \cdot \mathrm{Haar}_{\mathbb{Z}_3^\times}.$$
>   Consequently `ν` is uniquely determined by `μ`, `ν(\{-1\}) = μ(\{-1\})`, and `ν_{\mathrm{atom}}(\mathbb{Z}_3) = μ_{\mathrm{atom}}(\mathbb{Z}_2) - μ(\{0\})`.

*Proof.*
**(a, `⇒`)** Let `μ(\{a\}) > 0` with `a ≠ 0`. By Poincaré recurrence, `a` lies on a finite periodic orbit of length `l` containing `k ≥ 1` odd steps (the sole all-even cycle is `\{0\}`), so `a = c/(2^l - 3^k)` is rational with odd, `3`-free denominator. Invariance makes `μ` constant along the cycle and forces the second `T`-preimage of every cycle point to be `μ`-null. Hence the skew map `S(x, z) = (T x, β_{x \bmod 2^a}(z))` carries `Γ|_{\{a_j\} × ℤ_3}` to `Γ|_{\{a_{j+1}\} × ℤ_3}`. The return map on the fiber over `a` is `z ↦ (3^k z + c)/2^l`, a `3`-adic contraction of factor `3^{-k} < 1` with unique fixed point `a`, forcing the fiber law to be `δ_a`.

**(a, `⇐`)** Conversely, if `ν(\{z\}) > 0`, Poincaré recurrence on `ℤ_2 × \{z\}` gives infinitely many returns `(2^l - 3^k) z = c ∈ ℤ` with `x' - z = 3^k 2^{-l}(x - z) ∈ ℤ_2`, hence `v_2(x - z) ≥ l → ∞`, forcing `x = z` `Γ`-a.e. on `ℤ_2 × \{z\}`.

**(b)** With ternary-unit offsets (`3 \nmid r_i`), after the first odd step `x_{t+1} = (3 x_t + r)/2 ≡ r/2 \not\equiv 0 \pmod 3` and halving preserves `3 \nmid x`, so `ν(3 ℤ_3) = 0`. *(Unit offsets are load-bearing: `3x + 3` is a `D = 1` Haar table with `3 ∣ x_t` after every odd step.)* On `\{0\}`, `T^{-1}\{0\} = \{0, -r_{i_*}/3\}` where the second preimage is `μ`-null; hence the fiber measure `ρ := Γ(\{0\} × \cdot)` satisfies `ρ(E) = ρ(2E)` on `ℤ_3^\times`. Since `2` is a primitive root mod `3^k` (`\operatorname{ord}_{3^k}(2) = φ(3^k)`), `×2` is uniquely ergodic on `ℤ_3^\times`, forcing `ρ = μ(\{0\}) \mathrm{Haar}_{ℤ_3^\times}`. Passing to the natural extension of `(ℤ_2 × ℤ_3, S, Γ)`, an all-even past is null off `x = 0` by Poincaré recurrence on `\{v_2 = v\}`, while on pasts with infinitely many odd steps `z \bmod 3^k` is a function of the last `k` odd branches; hence `μ` uniquely determines `ν`. `∎`

*(General odd `q` strengthening: for `T_{q, d}` with `\gcd(d, 2q) = 1`, `H_q := \overline{\langle 2 \rangle}` is an open subgroup of `ℤ_q^\times`, so `ρ_0` is always absolutely continuous with constant density on the `[ℤ_q^\times : H_q]` cosets of `H_q`—never contributing singular mass—and equals `μ(\{0\}) \mathrm{Haar}_{ℤ_q^\times}` iff `H_q = ℤ_q^\times`, which holds for `q = 3, 5, 9, 11, 13, 19, 25, 27, 29` and fails for `q = 7, 15, 17, 21, 23, 31`.)*

---

## 2. Theorem 9.2 — Entropy-Refined `Theorem Div-Sing` (`[P][R]`)

> **Theorem 9.2 (`[P][R]`):** With Kolmogorov–Sinai entropy `h = h_{\mathrm{KS}}(μ)` in bits and `p_c = p_c(3) ∈ (0.60908976, 0.60908977)` (the unique root of `H_2(p) = p λ`):
> $$\nu_{\mathrm{sing}}(\mathbb{Z}_3) \;\ge\; \max\left\{ p - \frac{h}{\lambda},\ \frac{p - p_c}{1 - p_c},\ \sum_{\mathcal{O} \neq \{0\}} \mu(\mathcal{O}) \right\}.$$
> If `h = 0` and all offsets are prime to `3`, then **`ν_{\mathrm{sing}}(\mathbb{Z}_3) = 1 - μ(\{0\}) ≥ p ≥ θ`**, the non-atomic part of `ν_{\mathrm{sing}}` has upper local dimension `0` a.e., and `μ` is fully singular (by Lemma 0). Subexponential parity complexity forces `h = 0`. *(Qualitative strictness of the lower bound gives no uniform increase in `c_*(3)`.)*

*Proof.* The slot partition generates and each parity word of length `L` has at most `D` slot lifts, so `H(\text{slot}^L) ≤ H(\text{parity}^L) + \log_2 D` and every ergodic component `e` obeys `h_e ≤ H_2(p_e)`. Non-ergodic Shannon–McMillan–Breiman (Barron 1985; Algoet–Cover 1988) and Birkhoff's theorem on past slots, combined with Dossier #6 Steps 2–4, give `\overline{\dim}_{\mathrm{loc}}(ν, π(ω)) ≤ h_e / (λ p_e)` for `p_e > 0`, while the maximal-ball lemma makes `\{\overline{\dim}_{\mathrm{loc}} < 1\}` Haar-null. Letting `G = \{e : h_e < λ p_e\}` in the ergodic decomposition `μ = ∫ μ_e \, dη(e)` (with `h = ∫ h_e \, dη`), we get `p ≤ η(G) + ∫_{G^c} (h_e/λ) \, dη ≤ η(G) + h/λ`, and every `e ∉ G` satisfies `λ p_e ≤ h_e ≤ H_2(p_e) ⟹ p_e ≤ p_c`, yielding both entropy/singularity bounds; the third bound is Theorem 9.1(a). When `h = 0`, every component with `p_e > 0` lies in `G`, while the `p_e = 0` components are `δ_0` of total weight `μ(\{0\})`, which project to the absolutely continuous measure `μ(\{0\}) \mathrm{Haar}_{ℤ_3^\times}` by Theorem 9.1(b). `∎`

---

## 3. Theorem 9.3 — Schlickewei `r`-Interval Periodic Cap (`[P][R]`)

> **Theorem 9.3 (`[P][R]`):** Fix a finite Haar table and a divergent orbit `(x_t)`. If `[0, N)` contains at most a fixed number `r` of disjoint intervals on which the parity word is periodic with periods `o(N)`, of total length `A`, and `K_{\mathrm{out}}` counts odd steps outside those intervals, then
> $$A \le g K_{\mathrm{out}} + o(N), \qquad A \le (1 - \theta) N + o(N).$$
> For all-ones intervals, `A ≤ (1 - θ) K(N) + o(N)`.

*Proof.* Suppose along a subsequence that the bound fails by `ε N`. Pass to a further subsequence on which both the normalized interval endpoints and the surviving interval count `r' ≤ r` are constant. Convert parity-periodic stretches to slot-periodic stretches at `o(N)` cost, attach the unique rational periodic anchors `Q` (height `2^{o(N)}`), extend each interval to its first discrepancy (`v_2(x_{b_i} - Q_i^{\mathrm{out}}) < a`), and merge or trim overlaps via Fine–Wilf at `o(N)` cost. Setting `W_i = 2^{b_i} 3^{-K(b_i)} (x_{b_i} - Q_i^{\mathrm{out}}) ≠ 0`, we have `b_i ≤ v_2(W_i) < b_i + a` on nonfinal intervals and gap differences `W_i - W_{i-1} = 2^{b_{i-1}} 3^{-K(a_i)} n_i` with `|J n_i| ≤ 2^{d_i + g k_i + o(N)}` (`J = 2^{o(N)}` common denominator). Apply Schlickewei's `S`-integer Subspace Theorem (Bilu, Bourbaki 967, Thm 2.3′) with `S = \{∞, 2, 3\}` to `(J W_i)` (coordinate forms at `2`, successive differences at `∞` and `3`). The form product is `≤ 2^{-A + g ∑ k_i + o(N)} ≤ H(J W)^{-ε'}` with projective height `H(J W) ≤ 2^{O(N)}`, forcing infinitely many points into a fixed proper subspace `∑ c_i W_i = 0`. No such fixed relation (including any relation supported on a subset) can hold because the `2`-adic valuations `v_2(W_i)` have linearly growing gaps `≥ c N - a`, eventually exceeding `\max |v_2(c_i) - v_2(c_j)|`. In dimension `1`, use the product formula directly. `∎`

---

## 4. Theorem 9.4 — Universal Superlinear Parity Complexity on All Finite Haar Tables (`[P][R]`)

> **Theorem 9.4 (`[P][R]`):** If integers `(x_t)` satisfy `x_{t+1} = x_t/2` or `(3 x_t + r_t)/2` with bounded odd offsets `|r_t| ≤ B` and `|x_t| → ∞`, then the branch word (`0` on even steps, `r_t` on odd steps) has superlinear factor complexity `P_{\mathrm{br}}(L)/L → ∞`. Consequently, **every divergent orbit on every finite Haar table has parity complexity `P(L)/L → ∞`** (since `P_{\mathrm{br}}(L) ≤ D \cdot P(L)`), unconditionally excluding automatic, Sturmian, `1`-balanced, finite-interval rotation-coding, and Arnoux–Rauzy-recoded divergent orbits.

*Proof sketch (complete structure verified in Wave 104, architecture credit to Weaver 2026):* Assuming `P_{\mathrm{br}}(L) ≤ C L`, shift to the minimum after the last visit below `2^n` (`2^n ≤ |x| < 2^{n+1}`) and pick a scale `l ∈ [n/2, n)` with `P(l + 1) - P(l) ≤ 2 C`. In the Rauzy graph of order `l`, there are `O_C(1)` branching vertices, unmarked paths have length `O(n)`, and Fine–Wilf compresses short-string overlaps into periodic stretches whose inverse-composition parameters `(R_j, Q_j)` come from a bounded list independent of the stretch count. With `Y_0 := J \cdot m(t_0) \cdot x_{t_0}` (`E2` fix; `Y_0 ∈ ℤ[1/3]`, `α(Y_0) = 1`), telescoping `M_j x_{t_j} - M_{j+1} x_{t_{j+1}} = M_j R_j - M_{j+1} Q_j` gives the exact `S`-integer identity whose right-hand side has `2`-adic valuation `≥ c u n`. Combining finiteness of nondegenerate `S`-unit solutions (Evertse 1984 / van der Poorten–Schlickewei 1982) with two applications of Bilu Thm 2.3′ (rate lemma + triangular box replacement on a maximal-determinant Cramer basis) forces a fixed linear relation contradicting minimal-basis independence. `∎`

---

## 5. Theorem 9.5 — Elementary Two-Prime Hankel Determinant Exclusions (`[P][C]`)

**ZERO Baker or Subspace-Theorem input!**

> **Theorem 9.5 (`[P][C]`):**
> - **Part B (Periodic Phase Changes & Varying Interruptions):** Let integers `(y_t)` satisfy
>   $$y_{t+1} = 3^{k_t} 2^{-m_t} y_t + C_t, \qquad m_t = \alpha t + e_t,\quad k_t = \beta t + b_t,$$
>   with `m_t, k_t ≥ 0`, `α > 0`, `β ≥ 0`, and `e, b, C` `h`-periodic with `C \not\equiv 0`. Put `H = h + 1`, `ρ = β/α`, and
>   $$c_h(\rho) := \frac{H + 1 + \lambda \rho H^2 (H + 3)/(H + 2)^2 - (\lambda \rho - 1)_+ H^2}{6}.$$
>   Executing `(H + 1) r + O(h)` transitions forces `\log_2(1 + |y_0|) ≥ α c_h(ρ) r^2 - O(r)`. Hence **`c_h(ρ) > 0` forbids an infinite integer realization**. In particular, for all-odd `3x + 1` (`ρ = 1`), `c_h(1) = 0.440225\ldots, 0.359809\ldots, 0.095265\ldots > 0` for **`h = 1, 2, 3`** (flipping negative `-0.359137\ldots` at `h = 4`), unconditionally excluding `U^{f(t)} V_t` with `f(t + h) = f(t) + a` (`a ≥ 1`) for `h ≤ 3` (including `⌊a j / h⌋` and periodically varying interruptions `V_t`).
> - **Part C (Superlinear Block-Affine Schedules):** For `U = 1, V = 0`, if for arbitrarily large `N` one has `f(j) = s_N j` on `N ≤ j < 4N` (`s_N ≥ 1`) and `∑_{j < N} f(j) ≤ s_N N^2/2 + o(s_N N^2)`, then no infinite integer realization exists (margin `1 + 5λ/24 - 13g/6 > 0.062781 > 0`). Examples include `\Theta(j^d)` (`f(j) = 4^{b(d - 1)} j` on `[4^b, 4^{b+1})`) and `\Theta(j \log j)` (`f(j) = (b + 1) j`).

*Proof of Part B.*
1. **Exact `2`-adic valuation of `D_r = \det(y_{h i + j})_{0 ≤ i, j < r}`:** Exact back-substitution (`E1` fix) gives
   $$y_t = -\sum_{s=1}^r C_{t + s - 1} R_s(t) + R_{r+1}(t) (y_{t + r + 1} - C_{t + r}), \qquad R_s(t) := \prod_{u=t}^{t+s-1} 2^{m_u} 3^{-k_u}.$$
   Each low label `s ∈ \{1, \ldots, r\}` has rank `≤ 1` (`R_s(hi + j) = R_s(j) (2^{\alpha h} 3^{-\beta h})^{i s}`, `C_{t+s-1}` independent of `i`), so repeated labels cancel in the multilinear column expansion. Because `y_{t+r+1} - C_{t+r} ∈ ℤ`, every remainder has `v_2 ≥ F(t + r + 1) - F(t)`, strictly exceeding any missing low label `s'` for large `r`. Shift time by `< h` so `r` lies at a phase minimizing the periodic residual `φ` of `G(t) = F(t) + v_2(C_{t-1})` (penalizing zero phases; ties among minimizing phases are harmless because `G(t) - G(r) - G'(r)(t - r) ≥ α(t - r)^2/2 > 0` for `t ≠ r`). Then the unique least-valuation term occurs at `i = j = r - s`, proving `D_r ≠ 0` and exact `v_2(D_r) = α(H + 1) r^3 / 6 + O(r^2)`.
2. **Forward `3`-adic lower bound on the same `D_r`:** Continuing the coefficient formulas formally to negative indices with cutoff `B = \lfloor H r / (H + 2) \rfloor` and `J = \max(0, -\min b_t)`, each low label has `v_3 ≥ β(s t - s^2/2) - (β/2 + J) B`, and remainders obey the same bound at `s = B` even for `t < B` (since `s t - s^2/2` decreases for `s ≥ t`). Sorting labels (`s_i ≥ u_i = \min(i, B)`) and rearranging gives `v_3(D_r) ≥ β H^2 (H + 3) r^3 / (6 (H + 2)^2) - O(r^2)`.
3. **Real comparison:** Inductively `|y_t| ≤ (|y_0| + t \max |C|) 2^{\sum_{u < t} (\lambda k_u - m_u)_+}`, and `\max_\pi \sum (h i + \pi(i))^2 = H^2 \sum i^2`. Comparing `\log_2 |D_r| ≥ v_2(D_r) + λ v_3(D_r)` and dividing by `r` yields Part B. Part C follows by taking `r = N, h = 1, C = 1, k_t = s(N + t), m_t = k_t + 1` (`v_2 = s N^3 + O(s N^2)`, `v_3 ≥ (5/24) s N^3 - O(s N^2)`, real cost `≤ (13/6) g s N^3 + o(s N^3)`). `∎`

*(Banked barriers, Wave 103A §4: arbitrary-gap Vandermonde fails for `r ≥ 4`; strictly convex powers `f(t) ~ c t^d` (`d ≥ 2`) have exact two-prime Hankel valuations `\Theta(r^{d+1})` vs real diagonal dominance `\Theta(r^{d+2})`; staircase `b + ⌊t^{1/p}⌋` has exact `v_2 = \Theta(r^{3/2})` vs `\Theta(r^{5/2})` at `p = 2`.)*
