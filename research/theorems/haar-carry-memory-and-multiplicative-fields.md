# Stage-2 Certified Permanent-Theory Dossier #11 — Finite-Haar Memory: Width Separators, the Exact Ternary-Carry Rate, Grammar Exclusions, and the Universality of Multiplicative Basin Fields

> **Epistemic Status:** **`STAGE-2 CERTIFIED`** (Stage-1 Wave 105B, Continents 85–86; independent cross-model hostile referee, Wave 106, `52/52` exact checks passing, errata `E1–E11` absorbed, `0` fatal errors). Paper proofs; 0 lines of Lean.
> **External Dependency Map (`[R]`):**
> - **Theorem 11.1(d) (`d = 595`):** rational-avoidance property of the Wave 104B `d = 595` stream (Wave 104B; escape certified in Dossier #10, [`nilsequence-disjointness-and-haar-escape.md`](nilsequence-disjointness-and-haar-escape.md), Theorem 10.3c).
> - **Theorems 11.2, 11.3, 11.4:** none. They are fully elementary: Shannon calculus, CFG normal forms, Kronecker–Weyl and Fejér, all proved inline.
> - **Context only (not used in any proof):** necessity of (12) for exact `3x ± 1` = Dossier #10 Theorem 10.2a (Petojević–Tamura Cor. 13.41).
>
> **Scope Boundary:**
> - A fixed finite joint Haar table remembers at most `D` label histories per parity word. Its forward parity transducer nonetheless needs `2^{(β_* + o(1)) l}` states, with `β_* ∈ [0.96532, 0.96540]` (`≈ 0.9654`), which is exactly Wave 104B's one-cut exponent. So one-cut distinctness cannot be improved, and finite-state synchronous evaluation is **FAST-KILLED**.
> - Context-free parity and register descriptions of an escape force positive entropy.
> - Every stationary law of multiplicative dilations of a basin label is realizable with eight positive offsets, `o(X)` edits and two components, in either cycle or escape mode. So control-uniform multiplicative rigidity is **FAST-KILLED**.
> - **Open:** an escape for a single finite joint Haar table (`F11`), and exact-`+1` Gap `G`.

---

## 0. Setting

Shortcut maps are `T(2u) = u` and `2T(x) = 3x + r_x` for odd `x`. Let `M = 2^a m = 2D`, `m` odd, `D = 2^{a-1}m`, domain `G = ℤ_2 × ℤ/m` with diagonal integer inputs, cells = classes mod `D`, edges = classes mod `2D`, and `B = max|r_i|`. Write `λ = log_2 3` and `H_2(p) = −p log_2 p − (1−p) log_2(1−p)`.

- **Edge lift.** `T(i + 2Du) = T(i) + D q_i u`, where `q_i = 1` on even edges and `3` on odd edges.
- **Joint Haar criterion.** Joint Haar ⇔ `i ↦ (3i + r_i)/2 mod D` permutes the odd slots onto all cells.
- **Reverse controller.** For bit 0 the previous cell is `2s mod D`. For bit 1 it is the source of the unique odd edge into `s`. Each pair (word `w` of length `l` with `k` ones, terminal cell `s`) is exactly one input class mod `D2^l`, and for its representative `0 ≤ x < D2^l`, `y = T^l x`:
$$T^l(x + D2^l u) = y + D3^k u. \tag{1}$$

---

## Theorem 11.1 — Finite-Haar Width Separator, Exact Dyadic Converse, and the Wave 104B Separations `[P]` (`(d)` `d = 595`: `[P][R]`)

For a parity word `w`, `k = |w|_1`, let `W_T(w)` be the number of distinct label words above `w` (label `0` on even steps, the actual offset on odd steps) over a specified domain. Let `Z_T(w)` be the number of terminal residues mod `3^k` over integer starts.

**(a) Separator.** `Z_T(w) ≤ W_T(w) ≤ D` for every joint Haar table and every `w`. Consequently, `b` distinguishable offset histories under one parity readout require `2^{a-1}m ≥ b`, i.e. `a ≥ 1 + max(0, ⌈log_2(b/m)⌉)`.
*Proof.* There are `D` classes per word, each with one label word. `T^l x = 3^k 2^{-l} x + A` with `A ∈ ℤ[1/2] ⊂ ℤ_3`, so `T^l x ≡ A (mod 3^k)` for integer `x`. ∎

**(b) Exact dyadic converse (`m = 1`).** A non-permutation table omits some finite parity word. Hence its maximum width over length-`l` words is at least `(2^h/(2^h − 1))^{⌊l/h⌋} 2^{-h}`, which is exponential.
*Proof.*
1. **Width from an omitted word.** An omitted word of length `h` leaves at most `2^h (2^h − 1)^{⌊l/h⌋}` length-`l` parity words. A label word fixes `x mod 2^l`, so there are at least `2^l` label words.
2. **Path counts.** Let `M_u(t)` be the number of input classes spelling `u` and ending at cell `t`. The recursion is `M_{u0}(t) = M_u(2t)` and `M_{u1}(t) = ∑_{odd i → t} M_u(i mod D)`, with `M_∅ = 𝟙`.
3. **Reset.** Since `D = 2^{a-1}`, `M_{u0^{a-1}} ≡ M_u(0)`.
4. **Fullness gives `M_u(0) ≥ 1`.** Suppose every word occurs. Then `D·M_u(0) = ∑_t M_{u0^{a-1}}(t) ≥ 1`, so `M_u(0) ≥ 1` for all `u`.
5. **Doubling block.** By linearity on the reset vector, `M_{v·0^{a-1}u0^{a-1}}(0) = M_v(0)·M_u(0)`. If `M_u(0) ≥ 2`, the block `β = 0^{a-1}u0^{a-1}` (of length `b`) doubles. With `M_σ(0) ≥ 1` on the intervening strings, summing over the `2^{bn}` words on an `n`-chunk grid gives `∑_w M_w(0) ≥ (2^b + 1)^n > D 2^{bn} ≥ ∑_{w,t} M_w(t)` for large `n`. This is impossible, so `M_u(0) = 1` for all `u`.
6. **Closure.** `S = {t : M_u(t) = 1 ∀u}` contains `0`. Each `t ∈ S` has exactly one even and one odd in-edge, both from `S`. Degree balance (out-degree 2) makes `S` forward closed, and the even edges from `0` reach every cell. So `S` is every cell and the odd slots form a permutation. ∎

**(c) Powers force a rational centre.** Let `v` (length `b`, `k > 0` ones) occur as `v^n`. Discard the `e ≤ D − 1` rightmost blocks, where the backward cell map is transient. The retained labels are then periodic with period `bd`, `d ≤ D`, with fixed phases `z_j ∈ ℤ_{(2)} ∩ ℤ_{(3)}` taken from a finite list. For diagonal integer inputs:
$$x_j − z_j = 3^{K_j} 2^{-j}(x_0 − z_0), \quad v_2(x_j − z_j) ≥ L − j, \quad v_3(x_j − z_j) ≥ K_j. \tag{2}$$
So an orbit whose odd states eventually avoid a 2-adic neighbourhood of each rational contains only bounded powers of any fixed word with a 1. The argument uses only labels, not a table.

**(d) Separations from Wave 104B (Dossier #10, Theorem 10.3c).**
- **`d = 163` (integer-transposition map, `163` elsewhere on `ℤ_2`).**
  - Take a centre `x_h` after a gap of 2 with `≥ L` odd steps ahead. Then `x_h ≡ 1 mod 3`.
  - Its constant-rule odd predecessors `y_j = (2y_{j−1} − 163)/3` are untouched non-integers with 3-adic denominator exactly `3^j`.
  - Starting at `y_j` for `j = 0, …, L` gives `L + 1` records over `1^L`. Centre offsets differ from 163 because `3 ∤ x_i`. So `W(1^L) ≥ L + 1` on `ℤ_2 ∩ ℚ`.
  - Hence this map agrees on `ℤ_{(2)} ∩ ℚ` with **no finite joint Haar table whose register modulus is prime to 3**. For `3 ∣ m` the witnesses have no register value. No all-length bound on the isolated integer orbit of 163 is claimed.
- **`d = 595` `[R]` (rational avoidance).**
  - On all-odd runs, `g = 1`, so offsets lie in a finite alphabet.
  - Diagonal extraction at the midpoints of increasingly long all-odd runs gives a two-sided word `ω`, every factor of which occurs on the integer escape.
  - A periodic right tail of `ω` would, by (2), force arbitrarily late 2-adic approach to one of finitely many rationals, contrary to avoidance.
  - By two-sided Morse–Hedlund, `p(L) ≤ L` would make `ω` periodic. (Some `p(m+1) = p(m)` with `m < L` gives unique right extensions, and a bi-infinite path in a finite functional graph lies on a cycle.)
  - Hence `W(1^L) ≥ L + 1` **on the integer trajectory itself**, and no fixed finite joint Haar table, pure or mixed, realizes it.

**(e) Non-Haar controls** (`[C]`, exact). The tables `M20`, `M36`, `W8`, and `T_crit` (offsets listed in the Reproduction section) have two-lift self-loops or two distinct cell loops, giving `W(1^L) ≥ 2^{⌊L/2⌋}` (`2^L` for `M20` and `M36`).

---

## Theorem 11.2 — Exact Ternary-Carry Shannon Rate and Exponential Transducer Memory `[P]`

**Theorem 85.1.** Fix a finite joint Haar table and a terminal cell `s`. Draw uniformly one of the `\binom{l}{k}` length-`l` words with `k` ones, and let `Y` be the terminal integer of its representative in (1). Uniformly in `s`, along every sequence `k/l → p ∈ [0,1]`:
$$\frac{1}{l} H_{\mathrm{bits}}(Y \bmod 3^k) \to f(p) = \min\{H_2(p), \lambda p\}. \tag{3}$$
The number of distinct terminal residues and the number of distinct integer endpoints both have `\log_2` equal to `l f(p) + o(l)`. No independence of offsets, common residue, positivity or small lift is assumed.

*Proof (entropies in trits; `H_j(X) = H(X mod 3^j)`).*

1. **Random series.** Take reverse bits i.i.d. `Bernoulli(p)`, `0 < p < 1`, and group them into gaps.
   - The gaps are i.i.d. `Geom(p)`, independent of the cells, which are a deterministic function of `s` and the gaps.
   - Gap `g` acts by `z ↦ (3z + r)/2^g`.
   - `X_s ∈ ℤ_3` is the infinite composition, first gap outermost. After `n` gaps, `X_s = A_n + 3^n 2^{-S} X'_{s'}`, where the tail is independent of the past given `s'`.
   - One gap carries `a_p = H_2(p)/(pλ)` trits.
2. **Separation.** Write `E = (S, s')`.
   - Distinct gap words with equal `(S, s')` have distinct `A_n ∈ ℚ`. Equal translations give one dyadic preimage `2^S 3^{-n}(y − A)` of a fixed terminal point with the same register, hence one forward word.
   - `2^S A_n ∈ ℤ` and `|A_n| ≤ B((3/2)^n − 1)`. So for `S ≤ C_0 n`, `C_0 > 1/p`, the translations are distinct mod `3^{Cn}` for a fixed integer `C`.
   - `S ~ NegBin(n,p)`, so `E[S 1_{S > C_0 n}] = O(√n)`. Also `H(S) = O(\log n)`.
   - Therefore
     $$H(A_n \bmod 3^{Cn} \mid E) \ge n a_p - o(n). \tag{4}$$
3. **Uniform slope.** Put `h_j(s) = H_{j+1}(X_s) − H_j(X_s)`.
   - Conditioning on the first gap gives `h_{j+1} ≥ P h_j`.
   - On a closed irreducible class with stationary `π`, the scalars `π h_j` increase to `h`.
   - Window averages satisfy `v ≥ Pv − 𝟙/J`, and every limit is harmonic, hence constant.
   - So `H_{j+J}(X_s) − H_j(X_s) = J(h + o(1))` uniformly in `j ≥ 0` and in the cells of the class, and `h ≤ min(1, a_p)`.
4. **Carry gain.** Suppose `h < min(1, a_p)`. Fix `J` and `δ > 0` with every `J`-window increment `≤ J − δ`. This also holds for unit multiples and translates.
   - **Decomposition.** Write `A = A_n` and `Z = 3^n 2^{-S} X'_{s'}`. These are independent given `E`, and `A ≡ X_s mod 3^n`.
   - **Good digits.** By (4), `[n, Cn)` carries `≥ (a_p − h)n − o(n)` trits of `H(A ∣ E, A mod 3^n)`. With `ε = (a_p − h)/(2(C − 1))`, at least `(a_p − h)n/2 − o(n)` indices `j` have `H(\mathrm{digit}_j A \mid E, A \bmod 3^j) ≥ ε`. Choose `≥ (a_p − h)n/(2J) − o(n)` disjoint windows starting at such indices.
   - **The window as a convolution.** Condition on `E`, `A mod 3^j` and `Z mod 3^j`. This fixes the carry, and the window of `X_s` is `U + V + \mathrm{carry}`, with `U` and `V` conditionally independent.
   - **Uniform gain.** `H(U + V) ≥ H(V)`. On `{H(U mod 3) ≥ ε/2, H(V) ≤ J − δ/2}` the gain is at least `γ_J > 0`. Equality would force `V` to be invariant under a unit difference, hence uniform; compactness then gives a positive minimum.
   - **Probability of the good event.** The first event has probability `≥ ε/2` (Markov). The second has probability `≥ δ/(2J)` for every `E`, by step 3 applied to `2^{-S} X_{s'}` at start `j − n ≥ 0`. Conditional independence makes both hold with probability `≥ εδ/(4J)`.
   - **Telescoping.** Since `X_s mod 3^j` is a function of the conditioning, `H(X_s[j, j') \mid X_s \bmod 3^j) ≥ E[H_{j'−n}(X_{s'}) − H_{j−n}(X_{s'})]`, plus the gain on selected windows. Telescoping over a tiling of `[n, Cn)` gives `H_{Cn}(X_s) ≥ H_n(X_s) + E H_{(C−1)n}(X_{s'}) + Ω_J(n)`.
   - **Contradiction.** This is incompatible with the common slope `h`. So `h = min(1, a_p)` on closed classes. Transient cells follow by a geometric entrance time and the strong Markov property.
5. **Exact `k`.** For length `L`, `K ~ Bin(L, p)`, put `e_{s,L}(k) = H(A^{[L]} \bmod 3^k \mid K = k, s)` and `c_L(k) = \min(k, \log_3 \binom{L}{k})`.
   - `H_{⌊pL⌋}(X_s) ≤ H(K) + E e_{s,L}(K) + E|⌊pL⌋ − K|`, together with `e ≤ c_L` and concentration `E c_L(K) = L \min(p, H_2(p)/λ) + o(L)`, gives `∑_s E[c_L(K) − e_{s,L}(K)] = o(L)`.
   - Cut a uniform exact-`(l,k)` word in reverse order into length-`L` blocks and condition on the block counts. Given the earlier blocks, block `i` determines its `k_i` trits up to a known translate and unit. Each count is hypergeometric and tends to `Bin(L,p)`.
   - Letting `l → ∞` and then `L → ∞` gives the lower bound. The upper bound is `c_l(k)`.
6. **Endpoints.** `|Y| ≤ D 3^k + B((3/2)^k − 1)`, so each residue has `O_T(1)` endpoints. ∎

*Limits.* (3) is an entropy statement. It gives no total-variation bound, no hitting of any particular residue (`+1` after an odd input never ends in `3ℤ`), and no single-orbit typicality.

**Theorem 85.2 (forward-transducer memory).** Let `R_l` count the distinct continuation functions `u ↦ Φ_T(T^l(x + D2^l u))`, `0 ≤ x < D2^l`, where `Φ_T` is the parity sequence. Then
$$\log_2 R_l = (\beta_* + o(1))\,l, \qquad \beta_* = H_2(p_*) = \lambda p_*, \qquad p_* \in \left(\frac{12181}{20000}, \frac{12182}{20000}\right), \qquad \beta_* \in [0.96532, 0.96540].$$
*Proof.*
- **Upper bound.** `(k, y)` determines the function, with `≤ \min(D \binom{l}{k}, O(D 3^k))` values per slice.
- **Lower bound.** At most `D` integers share an infinite parity sequence: `D + 1` of them would give `D + 1` classes mod `D2^h` with one word. Evaluating at `u = 0` and applying (3) at the maximizing `p` gives the bound. `H_2 − λp` is strictly decreasing on `[1/2, 1]`, so the crossing is unique.
- **Consequence.** No finite-state synchronous transducer computes `Φ_T`, even with constant lag or extra input lookahead (pad with zeros). The example `r = (7, 5, 1, 7)` at `a = 3` is Haar with distinct fixed points `−7` and `−5`, both reading `1^∞`.
- **Error tolerance.** With success fraction `c ∈ (0,1)`, the optimal rate is `λ/2`. With failure `2^{-δl}`, it is `\max_{1 − H_2(p) ≤ δ} f(p)`.
- **Sharpness.** Dossier #10 Theorem 10.3a's optimized one-cut exponent `\inf_{1/2 < p < 1/λ} \max\{H_2, λp\}` equals `β_*`, and `2^{β_* l + o(l)}` distinct endpoints exist. One-cut distinctness alone cannot improve it (**FAST-KILLED**). ∎

---

## Theorem 11.3 — Context-Free Parity and Register Exclusions `[P]`

An escape of a finite joint Haar table has a non-ultimately-periodic parity sequence: the period-sampled states would lie in one fibre of size `≤ D`.

**(a)** If the exact factor language of an escape's parity sequence is context-free, it has positive exponential growth.
*Proof.* Remove useless variables.
- **Noncommuting returns.** If some variable `A` has noncommuting left returns `u_1, u_2` (or right returns), the contexts `u_1u_2·A·v_2v_1` and `u_2u_1·A·v_1v_2` have equal-length distinct left blocks. Iterating them `j` times inside a fixed accessible context gives `2^j` factors of one length `O(j)`. Factor counts are non-decreasing and submultiplicative.
- **Commuting returns.** Otherwise each variable's returns are powers of one primitive word (`xu = ux ⇒ |x|` is a period of `u^∞`). Deepest-occurrence induction puts the language inside a finite union of `u_1^* ⋯ u_t^*`. A word all of whose prefixes lie there is ultimately periodic: take the first unbounded exponent along a subsequence. That is a contradiction. ∎

**(b)** Let `E` be a set of absolute odd values from one escape whose most-significant-first binary strings form a context-free language, visited at a positive upper proportion of odd times. Then for some `c_E > 0` and all large `l`:
$$\#(E \cap [1, 2^l)) \ge 2^{c_E l}, \qquad P(l) \ge \frac{2^{c_E l}}{D}. \tag{5}$$
So no zero-entropy escape, no escape with `\log|x_t|/\log(t+2) → ∞`, and no chronologically strictly increasing chain at positive frequency (at any delays) admits such a description.
*Proof.*
- **Summability.** `∑ 1/|x_t| < ∞`. Long-odd starts in `[−2^l, 2^l]` number `O((l+1) 2^{l H_2(p)})`, and the rest have distinct endpoints `≤ 2·3^{pl} + B(3/2)^l`, with `1/2 < p < 1/λ`.
- **Log formula.** Hence `\log_2|x_{t_j}| = c + jλ − t_j + o(1)`, and Weyl gives `≥ (δ_E/O(1))·2^h` length-`h` prefixes.
- **Completion.** In Chomsky normal form a realized length-`h` prefix completes within length `Ch`. Keep the ancestors of the first `h` leaves: there are `h − 1` forks. Unary nodes lie on the path to leaf `h`, and repeated variables in a unary chain can be excised. Each omitted subtree has minimal yield.
- **Counts.** `[1, 2^l)` meets each class mod `D2^l` at most once, which gives the bound on `P(l)`.
- **Increasing chains.** (5) gives `\log y_j = O(\log j)`. Positive frequency gives `O(j)` steps, so at least half the ratios come from bounded delays and equal `3^k/2^b + o(1) ≠ 1`. A uniform positive log gain contradicts `O(\log j)`. ∎

*Not covered:* arbitrary sparse subsequences, languages merely containing the observations, and unrestricted multi-register encodings.

---

## Theorem 11.4 — Universality of Stationary Multiplicative Basin Fields on `Γ = ℚ_{>0}^× / ⟨2, 3⟩` `[P]`

Write `f ∼ g` for equality off a set of natural density zero. The relations are
$$F(n+1) \sim F(n), \qquad F(2n) \sim F(n), \qquad F(3n) \sim F(n). \tag{12}$$
Every subsequential joint law of `(F(d_1 n), …, F(d_r n))` for `F` satisfying (12) is a stationary law on `Γ` (`A(aX) − A(X) → 0` for `a = 2, 3`, density of `2^ℤ 3^ℤ`, residue splitting).

**Theorem 86.1.** Every stationary binary law on `Γ`, ergodic or not, is realized by one deterministic `F` satisfying (12), with genuine natural limits for every pattern.
*Proof.*
- **Cyclic models.** At stage `j`, with the primes `p_1, …, p_j ≥ 5` and `B_j = (j+1)^5`, approximate the law on the `B_j^j`-site box, to within `1/j` in total variation, by equally weighted samples. Concatenate them in base `B_j` into a cyclic word of length `D_j` with strides `b_i = B_j^{i−1}`.
- **Phase reading.** `F_j(n)` reads cell `⌊D_j \{k_j \log_2 n\}⌋`, where `k_j` is an integer with `‖k_j \log_2 3‖, ‖k_j \log_2 p_i − b_i/D_j‖ ≤ ((j+1)^4 D_j)^{-1}` (Kronecker).
- **Errors in one stage.**
  - Box multipliers misread on a phase set of measure `≤ 2(j+j^2)/(j+1)^4`.
  - Factor 2 is exact.
  - The fraction near the box boundary is `≤ j^2/B_j`.
  - Octave weighting `2^s \ln 2\,ds` contributes `O(1/k_j)`, and integer discretization contributes `O((P+1) 2^{-h})`.
  - The phase functions are octave-independent because `k_j` is an integer.
- **Stage switching.** Choose integers `q_j` with `‖q_j \log_2 p‖ ≤ (j+1)^{-3}` for `p = 3, p_1, …, p_j`. Infinitely many exist, so take `q_j` large enough that `\{q_j t\} < u` samples every stage pattern to within `1/j` of the fraction `u`.
  - Switch over `j` octaves with thresholds `i/j`, keeping `≥ j` pure octaves afterwards.
  - Delay each switch until the discretization and discontinuity counts are `< 1/j`.
- **Verification.** A fixed multiplier list crosses at most one switch. Selector disagreement, including wrap-around at `0`, has measure `o(1)`. Neighbour changes are `o(2^h)` per octave. Both stages approach the law. ∎

**Theorem 86.2.** For every binary `F` satisfying (12) there are two maps with exact halving and
$$2T(x) = 3x + r(x), \quad r(x) \in \{1, 7, 13, 19, 25, 31, 37, 43\}, \quad \#\{x \le X : r(x) \ne 1\} = o(X),$$
each with exactly two components and `1_{\{\text{never hits } 1\}} ∼ F`. In the first, the second component ends in a cycle. In the second, it escapes along an explicit increasing odd ray. Any finite set of ordinary paths to 1 can be protected in both.

*Proof.* Let `G(n) = F(\mathrm{oddpart}(n))`, so `G ∼ F`, `G` satisfies (12), and `G` is exactly halving-invariant.

1. **Routing.**
   - **Growth classes.** Colour 0 grows in `11 mod 12` and colour 1 in `5 mod 12`. For a class `c` and odd `x`, the children are `(3x + r_0)/2` and `(3x + r_0 + 24)/2`, with `r_0 = (2c − 3x) \bmod 24 ∈ \{1, 7, 13, 19\}`.
   - **Full progressions.** Start with the larger child `u > (3x+1)/2`. Reachable sets are full class progressions with low end `≤ (3/2)^h(u+19) − 19` and high end `≥ (3/2)^h(u+25) − 25`.
   - **Final edge.** For a target `z`, `3 ∤ z`, irrational rotation by `\log_2(3/2)/2` gives arbitrarily large `h, g` (the parity of `g` fixed by `2^g z ≡ 1 \pmod 3`) with `u + 20 < 2^g z/(3(3/2)^h) < u + 24`. The class point `v ≤ (2^g z − 1)/3` nearest to it is reachable, and `2^g z − 3v ∈ \{1, 7, 13, 19, 25, 31\}`.
   - **Shape.** Route interiors strictly increase by factors `> 3/2`. The case `z = x` gives cycles.
2. **Sweep.**
   - **Roots.** The `1`-loop has colour 0. Colour 1 uses either the loop `3·5 + 25 = 2^3·5` or the larger-child class-5 ray from 5. Roots, reserved interiors and the ray are certified.
   - **Landings.** For odd `x > 1`: the default is `d(x) = \mathrm{oddpart}(3x+1)`. The spare `b(x) = (3x + r)/4`, `r ∈ \{1, 7, 13, 19\}`, is unique, `≡ 1 \pmod 3` and `> 1`, so it is never reserved.
   - **Flags.** Flag `x` when `G(d(x)) ≠ G(x)` or `G(b(x)) ≠ G(x)`. This happens for `o(X)` inputs, because `G(d) = G(3x+1)` and `G(b) = G(3x+r)`.
   - **Processing.** Process unreserved odd `x` in increasing order. Each keeps `G(x)`. Without a route it takes the default if that landing is unreserved and the spare otherwise. With a route it uses colour `G(x)` toward 1 or 5 and stops at the first reserved vertex, which has the same class and hence the same colour.
   - **No overwrite.** Later interiors exceed `(3x'+1)/2 ≥ d(x)` for `x < x'`, spares are never reserved, and interiors exceed every processed departure.
3. **Corrections.**
   - **(i) Cycle test.** Route instead of closing an uncertified cycle.
   - **(ii) Frontier.** Route the tracked least uncertified start's frontier `x` when `x ≥ 2^{j+1}`, where `j` counts the earlier type-(ii) corrections. Order: flags, then (ii), then (i).
   - **Everything is certified.** The minimal permanently uncertified start is eventually tracked. Its frontier strictly increases while the counter is frozen, so it eventually passes the threshold and is routed.
   - **Cost of (ii).** `O(\log X)`.
   - **Cost of (i).** Provisional cycles are disjoint: vertices of earlier ones are certified, and their paths avoid later departures. `2^S = ∏(3 + r_i/x_i) ≤ 46^k`, and each affine word has `≤ 1` fixed point, so there are finitely many cycles of each length. Hence `o(X)`.
4. **Density.**
   - Routes from departures `≤ 2X` contribute `O(1)` interiors to `[X, 2X]`, and the ray contributes `O(\log X)`. So the reserved set and its halving saturation have density zero.
   - Spares are used only when `3x+1` lies in that saturation. This gives the edit bound.
   - Labels differ from `G` only on the saturation. Every edge preserves colour, so there are exactly two components.
5. **Protected floor.**
   - Choose `H` above the protected paths and a colour-1 root `z > H` in class 5. Use the self-route `z → z` or the class-5 ray from `z`.
   - Recolour the odd vertices `≤ H` to 0. This is finite on odd vertices, and its halving saturation has density zero.
   - Preassign the protected paths. Route the remaining vertices `≤ H` through class 11 to 1, stopping at assigned colour-0 vertices.
   - Sweep above `H` verbatim. ∎

**Gate decision (FAST-KILL).**
- I.i.d. fair colours on `Γ` give `E|J^{-1} ∑_{i ≤ J} (Y_{q^i} − p)|^2 = V/J` at every prime `q ≥ 5`. A single shared fair bit gives `V`. Both are realized by Theorems 86.1 and 86.2, in both modes and with the same eight offsets.
- So neither half of the proposed persistent-component / vanishing-variance dichotomy holds uniformly over density-zero edits. **Control-uniform multiplicative rigidity is FAST-KILLED.**
- Gap `G` for the unedited `+1` map remains open: an exact-`+1` argument must use how particular edges attach.

---

## Reproduction

`[C]` Independent cross-model referee suite (Wave 106; `52/52` exact checks, `3.07 s`, `30.6 MB`), verifying:
- the `M_u(0)` dyadic converse exhaustively for `a = 2, 3` and sampled at `a = 4`;
- the width table at `l = 10`, and `Z ≤ W ≤ D` on `H3*` and on a mixed `(a, m) = (2, 3)` table;
- exact slices at `l = 10–12`, and the `l = 16` rows for `3x + 1` and `H3*`;
- the exact `p_* ∈ (12181/20000, 12182/20000)` and `β_* ∈ [0.96532, 0.96540]` brackets;
- the spare-landing and `r_0` invariants for odd `x < 2·10^5`;
- the hole-free progressions of Theorem 86.2;
- `298` replayed growth-and-drop routes;
- the online sweep for five colourings × two modes, plus the protected floor, with `0` overwrites, exact colours, and offset alphabet `{1, 7, 13, 19, 25, 31, 37, 43}`.

Control offsets (odd residue order):
- `H3* = 7, 5, 1, 7`
- `T_crit = 7, 9, 7, 11`
- `W8 = 3, 13, 3, 11, 1, 9, 15, 9`
- `M20 = 7, 1, 5, 13, 9, 11, 1, 15, 3, 9`
- `M36 = 25, 35, 5, 17, 27, 7, 19, 17, 17, 25, 5, 1, 13, 9, 19, 31, 23, 31`
