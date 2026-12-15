# Stage-2 Certified Permanent-Theory Dossier #18 — Extremal Records on the Positive Integers and Logarithmic Cutoff of the Modular Shortcut Walk

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile referee re-derived every proof. It reproduced 323 exact checks with 0 failures and replayed the certificate bundle (113/113 data hashes). Errata E1–E11 are absorbed, with 0 fatal. These are paper proofs. No Lean.
>
> **Markers:** [P] paper proof given here; [C] exact integer or rational computation; [R] cited input; [H] open.
>
> **Dependency map ([R]):**
> - Theorem A uses Theorem 85.1 of [`haar-carry-memory-and-multiplicative-fields.md`](haar-carry-memory-and-multiplicative-fields.md) (§11.2).
> - Theorem B uses L. Weaver, *Stationary inverse laws, optimal window limits, and slow terminating Collatz families* (rStation, collatz paper 127 v1), Theorem 5.
> - The external benchmark 9.935… is Weaver's Corollary 10 applied to fourier_wren's W = 20 certificate (rStation, collatz paper 109 v1).
> - Theorem C uses the S-adic Subspace Theorem (Schmidt–Schlickewei), as surveyed in Y. F. Bilu, *The many faces of the subspace theorem*, Sém. Bourbaki exp. 967, Astérisque 317 (2008), 1–38.
> - The large-sieve statements in §5 use H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973).
> - Theorem E is **conditional on the convergence of the ordinary map**.
> - Everything else is elementary and proved inline.
>
> **Scope boundary:** these are record and random-walk theorems. Neither track gives a control-sensitive obstruction to a positive-integer counterexample. No cycle or divergence exclusion follows. The frozen conjecture remains open.

---

## 0. Setting

* **Shortcut map.** `T(2x) = x` and `T(x) = (3x+1)/2` for odd `x`. A shortcut segment with `K` odd departures and length `S` unfolds to `S + K` raw steps. First hits of 1 are preserved.
* **Statistics.** `τ` is the first hit of 1. `g` is the first strict drop below the start after positive time. `P` is the supremum of the orbit including time zero. A missing hit costs ∞. `M_f(X) = max_{2≤n≤X} f(n)`, and `L = log₂X`.
* **Constants.** `λ = log₂3`, `δ = 1 − λ/2`, `H` is binary entropy and `I = 1 − H`.
* **Word formula.** A length-`s` parity word of weight `k` acts by
  `2^s y = 3^k x + Q`, with `Q = Σ_{b_i=1} 2^i 3^{#{j>i : b_j=1}}`. (1)
  Each word specifies one class of `x mod 2^s`. At fixed `(s,k)`, `Q` is injective, and `0 ≤ Q ≤ 2^{s−k}(3^k − 2^k)`.

## 1. Independent-model constants [P,C]

* Start `2^{L+O(1)}` independent fair walks at height `L` with increments `−1` and `λ−1`.
* Equating the survival costs `cI((1−1/c)/λ)` and `cI(1/λ)` to 1, and using the tilted coin 3/4 for peaks (`I(p) − (λp−1) = D₂(p‖3/4)`), gives
  `H(p_*) = λp_*`, `c_tot = (1−λp_*)⁻¹`, `c_glide = 1/I(1/λ)`, `c_peak = 2`. (2)
* The root `p_*` is unique in `(1/2, 1/λ)`, by concavity of `H(p) − λp`.
* Enclosures `[z, z + 10⁻¹⁰]`:

| Quantity | Lower endpoint |
|---|---:|
| λ | 1.5849625007 |
| p_* | 0.6090897679 |
| β_* = λp_* | 0.9653844417 |
| I(1/λ) | 0.0500444728 |
| c_tot (shortcut steps per bit) | 28.8887439648 |
| c_tot per natural log | 41.6776476556 |
| c_glide | 19.9822266839 |
| c_peak | 2 (exact) |
| peak-optimal duration per bit | 5.2988027865 |
| typical total time per bit, 1/δ | 4.8188416793 |

These are **model** values. [H] Independence across starts does not follow from parity coding. The true extremal constants are open.

## 2. Theorem A — endpoint counting [P,R]

**Theorem A.**
`liminf_{X→∞} M_τ(X)/log₂X ≥ 1 + β_*/δ = 5.6520347843…`. (3)
At least `2^{β_* l − o(l)}` starts in `[2^l, 2^{l+1})` achieve this coefficient up to `o(1)`. Infinite times are allowed.

**Proof.**

1. **Stage one.** Let `k = ⌊p_* l⌋`. By Theorem 85.1 of the Haar-carry dossier, the endpoints at step `l` take `2^{λk+o(l)}` distinct values mod `3^k`. Lift each representative by `2^l`. The endpoints then lie in `[3^k, 3·3^k)`, because `Q/2^l ≤ (3/2)^k − 1`, and they remain distinct. No start reaches 1 before step `l`, because `T(z) ≥ z/2`.
2. **Multistage step.** Take a set of `2^{b−o(b)}` distinct integers of bit length `b + o(b)` and run `s = ⌊b⌋` steps.
   * **Retain balanced paths.** All but `2^{b−Ω_η(b)}` integers of that size have every partial odd count within `ηb` of half. This follows from parity coding and a binomial union bound. Retained paths stay above `2^{(λ/2)b−o(b)}`.
   * **Fiber bound.** Balanced partial counts give `Q ≤ 2^{s+o(b)}`. Hence for a fixed endpoint and fixed weight, the inputs lie in an interval of length `2^{δb+o(b)}`. The new set therefore has `2^{(λ/2)b−o(b)}` distinct members.
   * **Pullback.** Exceptional sets pulled back through these fibers remain exponentially smaller than the retained sets.
3. **Conclusion.** Fix finitely many rounds and diagonalize. The times sum to `b/δ` with `b = λk`. ∎

**Remarks.**
* For `1 < a < 1 + λ/2`, a start of size `Y` hitting 1 by time `a·log₂Y` has at most `(a−1)log₂Y/λ + O(1)` ones among its first `log₂Y` steps. Such starts number at most `Y^{H((a−1)/λ)+o(1)}`.
* Even a sharp iid fast-descent count, compared through cardinalities alone, cannot beat (3). The chain `aI(q) ≤ 4δr²/(λ²(1+r)) < r/(1+r) ≤ 1 − H(p)/(λp)` holds for `r ≤ 1/p_* − 1 < 2/3`. This is a ceiling for that comparison, not for the true record.

**[C]** For `(l,k) = (8,5), (12,7), (16,10)` the lifted slices have 56, 792 and 8008 words. They have 36, 417 and 4458 distinct endpoints, which equal the distinct residues mod `3^k`.

## 3. Theorem B — the inverse-policy entropy identity [P,R]

**Inverse steps.** On `ℤ₃^×` an inverse odd step is `I_e(x) = (2^e x − 1)/3`, where `1 ≤ e ≤ r` and `2^e x mod 9 ∈ {4, 7}`.

**Input (Weaver, Theorem 5).** Suppose `r ≥ 5` and the legal probabilities are strictly positive and constant mod `3^{M+1}`. Then there is a unique stationary law (for `r ≥ 6`) with density constant mod `3^M`, and empirical convergence holds from each supplied state.

**Notation.** `A` is the stationary mean of `e` and `h` the mean conditional policy entropy in bits. Put `p = 1/A`, `c = A/(A−λ)` and `b = h/(A−λ)`.

**Theorem B.**
* **Count.** For every `ε > 0` and all large `X`, at least `X^{b−ε}` terminating starts below `X` have `τ ≥ (c−ε)log₂X`. This statement specializes Weaver's Theorems 6–7.
* **Identity.** Moreover
  `b = 1 − cI(p) − 𝒟/(A−λ)`, with `𝒟 = lim j⁻¹ D₂(𝓛(E₁..E_j) ‖ Geom(p)^{⊗j}) = AH(p) − λ − h > 0`. (4)
  So the inverse-policy frontier lies strictly below the iid curve at every fixed cap. Approaching `c_tot` forces both `b → 0` and `𝒟 → 0`.

**Proof.**
* **Label entropy.** Legality pins the starting point mod `3^j`, and word probabilities depend on `j + O(1)` trits. Hence the label entropy is `j(λ + h) + O(1)`.
* **Identity.** The geometric cross-entropy per label is `AH(p)`. Substitution gives (4). Support in `{1..r}^j` gives `𝒟 ≥ −log₂(1 − (1−p)^r) > 0`.
* **Integer realization.** Start the inverse path at 5. Distinct histories give distinct odd integers, by exact valuations. The clock is `jA + o(j)` and the negative log-probability is `jh + o(j)`, by stationarity and bounded martingale differences. Bit length grows as `j(A−λ) + o(j)`. ∎

**Witness [C] with input [R].**
* **Policy.** Read seven trits, with cap 12; exactly four exponents are legal at each state. With probability `f/4096` choose uniformly. Otherwise minimize `e + V(I_e x mod 3^6)`, breaking ties by least `e`.
* **Bracket.** Exact rational Bellman residuals bracket `A` to width below `10⁻¹³`. Displayed values are floors at width `10⁻⁸`.

| f | A | c | b | 𝒟 |
|---:|---:|---:|---:|---:|
| 1 | 1.87312713 | 6.50019789 | 0.00981250 | 0.27913336 |
| 64 | 1.95442254 | 5.28994288 | 0.29923974 | 0.25813614 |
| 256 | 2.19897770 | 3.58130821 | 0.56556575 | 0.25374374 |
| 1024 | 3.12788093 | 2.02724970 | 0.64384008 | 0.24943885 |

**External benchmark [R].**
* fourier_wren certifies the window-20 odd fraction `θ₂₀ = 567427/10⁶`, with 598,486,420 selected odd states.
* Weaver's Corollary 10 applies Weaver's Theorem 9 to this certificate. It gives every coefficient below 14.3338544462… per natural log, i.e. below `(1−λθ₂₀)⁻¹ = 9.9354707959…` per bit, with polynomially many terminating starts in every large octave.
* This exceeds the window paper's own coefficient, 7.695086… per natural log.
* For comparison, Applegate and Lagarias (arXiv math/0103054) proved `σ∞(n) > 6.14316 ln n` for infinitely many terminating `n`.

## 4. Peak and glide; Theorem C — the simple-prefix obstruction [P,R]

**Lower bounds.**
* From `x = 2^l − 1` the first `l` steps are `2^{l−j}3^j − 1`. Hence `liminf M_g/L ≥ λ`, `liminf M_{log₂P}/L ≥ λ` and `liminf M_τ/L ≥ 1 + λ`.
* **Extra runs.** For `a ≥ 4` there is `l ≡ 2 mod 4` with `3^l ≡ −7 mod 2^a`, by `v₂(3^{2^b} − 1) = b + 2`. Then `3^l − 1` halves exactly three times and is followed by `a − 3` odd steps. The least such `l` at `a = 8, 12, 16` are 46, 174 and 1198 [C].
* Glide cardinality comparison cannot force a coefficient above `λ`. For `d = λ − 1 + η` and next-word densities `q = 0.49, 0.30, 0` on `[1/λ, 0.69], [0.69, 0.82], [0.82, 1]`, both `λp − d(1−H(q)) > H(p)` and `λp − d(1−λq) < 1` hold. The last range needs `η > 0`.

**Theorem C.** Suppose length-`s` positive orbit segments (`s → ∞`) have no repeated vertex, and their parity words split into at most a fixed number `b` of consecutive periodic pieces of period `o(s)`. Then
`log₂x ≥ s − o(s)`. (5)

Consequences:
* The peak exponent in this class is exactly `λ`.
* The longest simple-prefix coefficient is exactly 1.
* A glide certified by prescribing such a prefix and then using `T(z) ≥ z/2` has coefficient at most `λ`.

**Proof.**
1. **S-unit expansion.**
   * A block of period `d`, weight `k`, repeated `u` times contributes `Q_period(3^{ku} − 2^{du})/(3^k − 2^d)`. This is two S-unit monomials `c·2^{a}3^{(ones after a)}`, one at each block boundary.
   * Clearing denominators by `D = 2^{o(s)}` turns (1) into `D2^t y = z₀ + Σ z_i`, where `z₀ = D3^K x`, `z_i = c_i 2^{a_i}3^{b_i}` and `0 < |c_i| ≤ 2^{o(s)}`. The number of terms is bounded.
2. **Non-degenerate basis.** Minimize the basis size over subsequences, so that no fixed linear relation holds infinitely often.
3. **Linear forms.** At ∞ and at 3 use coordinate forms. At 2 use coordinate forms but replace the used coordinate of least `v₂` by the sum form.
4. **Small product.** Suppose `log₂x ≤ t − c₁s` with output `log₂y ≥ c₀s`.
   * If `z₀` is used, the product of forms is at most `x·2^{o(s)−t}`.
   * If `z₀` is not used, the output size forces a boundary with `t − a_i ≫ s`.

   In either case the product is `2^{−Ω(s)}`, which contradicts the Subspace Theorem at `{∞, 2, 3}`.
5. **Final cut.** Cut `ηs` symbols before the end of the last long piece. Then `(2^d − 3^k)y − Q_period` is a nonzero multiple of `2^{ηs}`; it is nonzero by simplicity. This gives the required output size. Let `η → 0`. ∎

The bounded number of pieces is essential. Long general meanders and repeated cycle tours are not covered.

**Records [C]** (exhaustive, `n ≤ 2^24`): `M_τ = 441` at 15733191, `M_g = 287` at 13421671 (glide omits 1), `M_P = 30171305459816` at 6631675 (13 ties).

| Normalized record | Proved liminf lower bound | At 2²⁴ | Model |
|---|---:|---:|---:|
| Total | 5.65203478 (Thm A); 9.93547079 with Weaver Cor. 10 and Wren θ₂₀ | 441/24 | 28.88874396 |
| Glide (above 1) | 1.58496250 | 287/24 | 19.98222668 |
| Log peak | 1.58496250 | 1.8657600980… | 2 |

Finite ratios bound no limiting coefficient.

## 5. Arbitrarily slow convergence and the cost of editing [P,C]

**Edited maps.**
* Odd sources use offsets from `𝒟 = {1 + 6j : 0 ≤ j ≤ 7}`, departing to `(3x+r)/2`. Evens halve.
* An edit is a departure with `r ≠ 1`. `E(X)` counts edits at sources `≤ X`.

**Reverse steering.**
* **Construction.** For `B > 43` and large even `g` with `2^g > 10B`, there is a start `B < x ≤ 2B` with a strictly increasing chain of `5 mod 6` odd sources exiting to `2^{g−1}`. Prefer `r = 1`, then a predecessor `≡ 17 mod 18`, then `≡ 11 mod 18`.
* **Free edges.** A free edge occurs iff `y ≡ 17 mod 18`. Every three backward decisions include one.
* **Cost.** The added count is `≤ (2/(3(λ−1)))(ℓ(X) − ℓ(B))_+ + O(1)`. (6)
* **Uniform steering.** The optimal cost per edge over all terminal residues is `inf_h b_h/h`, with `b₁..b₁₂ = 1,2,2,3,4,4,5,6,6,7,8,8`. It lies between the root `0.26659…` of `H(u) + u·log₂7 = λ` and `2/3`.
* **[C] Routes.**

| B | g | x | odd departures | edits | total |
|---:|---:|---:|---:|---:|---:|
| 100 | 128 | 191 | 204 | 92 | 331 |
| 1024 | 1024 | 1367 | 1731 | 774 | 2754 |
| 10000 | 4096 | 13451 | 6977 | 3030 | 11072 |
| 4294967296 | 8192 | 6193047815 | 13947 | 6139 | 22138 |

**Theorem D (exact reduction).** For any verified floor the following are equivalent:
1. some globally converging edited map preserving the floor has `E(X) = O(log X)`;
2. for every computable increasing `F` there is such a map with `M_τ(X)/F(X) → ∞` and `M_{log₂P}(X)/F(X) → ∞` along a common sequence.

**Proof.**
* At stage `j`, protect the finite paths of all starts `≤ j`.
* Choose `B_j` above every protected vertex, with all previous edits `≤ ℓ(B_j)/j`. Choose `g_j − 1 > j(1 + F(2B_j))`.
* Insert a reverse chain. Its sources are new, so no assignment is ever revised.
* Any cycle would need an edited source, and every edited source routes to 1.
* (6) bounds the extra cost. ∎

**Cycle count and repair.**
* Let `C(X)` count ordinary nontrivial cycles with all odd vertices `≤ X`. Then `C(X) ≤ E(X)` for every successful repair. (7)
* Unconditionally, `E(X) = O((1 + C(X))log(2X))`. (8)
* **Routing.** Children of a class-`5 mod 12` parent use offsets `r₀, r₀ + 24` with `r₀ ∈ {7, 19}`. Consecutive parents have contiguous children. Density of `h·log₂(3/2)/2 mod 1` gives an exit `2^g − 3v ∈ {1, 7, …, 31}`.
* **Charging.** Cycle repairs are charged to distinct cycles. Threshold routes occupy disjoint increasing height intervals.
* **Cycle bound.** `C(X) ≪ X^{H(1/λ)+o(1)}` with `H(1/λ) = 0.94995…`.
* [H] Logarithmic feasibility is unsettled when the number of cycles is unbounded.

**Theorem E (conditional on ordinary convergence).**
* **Definitions.** `𝒫(r,B)` is the family of simple legal paths to 1 with no edits at sources `≤ B` and with at most `rℓ(X)` own edits through every `X`. Call `r` rich if, for every `B`, the log-peaks in `𝒫(r,B)` admit no computable majorant in the start. Put `r_* = inf{rational rich r}`.
* **Result.** `0 ≤ r_* ≤ 2/(3(λ−1)) = 1.1396741942…`, and `r_*` is the exact infimum of limsup edit coefficients achieving both record assertions for every computable `F`.
* **Bounded edits.** Paths with a bounded number of edits have a computable peak envelope. Hence bounded edit counts never suffice.

**FAST-KILL.** If the logarithmic class is nonempty, no single computable function bounds finite total times or peaks across that converging class.

## 6. The modular walk: Fourier and singular spectrum [P,C]

**Walk.** `A₀(x) = x/2` and `A₁(x) = (3x+d)/2` on `ℤ/m`, with `U_i f = f∘A_i` and `P = (U₀ + U₁)/2`. This is a random choice of branches, not a sample of positive integers with prescribed futures.

**Theorem F.** Let `(m,6) = 1` and `d` be a unit.
1. **Fourier formulas.**
   `Pe_ξ = ½e_{ξ/2} + ½e_{ξ/2}(d)e_{3ξ/2}`, `P*e_η = ½e_{2η} + ½Σ_{3ξ=2η} conj(e_{ξ/2}(d))e_ξ`. (9)

   The invariant blocks at conductor `q` are the cosets of `⟨2,3⟩` in `(ℤ/q)^×`. At a prime, `|H_p| = lcm(ord_p 2, ord_p 3)`.
2. **Unit conjugacy.** `x ↦ d′d⁻¹x` intertwines the walks for unit offsets `d, d′`. This also holds on `ℤ/3^k`.
3. **Gram identity.** `P*P = ½I + ¼(V + V⁻¹)` with `Vf = f∘(3x + d/2)`. The corresponding affine map for `PP*` is `3x + d`. The fixed centres `−d/4 ≠ −d/2` prove nonnormality.
4. **Singular multiset.** It consists of one 1 and, for each `q | m` with `q > 1`, `φ(q)/l_q` copies of `{|cos(πj/l_q)| : 0 ≤ j < l_q}`, where `l_q = ord_q(3)`. (10)

   At primes the value 1 has multiplicity `1 + (p−1)/l_p`. Hence `s₂ = ‖P|₀‖ = 1` always.
5. **Two-step contraction.**
   `‖P²|₀‖² ≤ 1 − ¼sin²(π/m)`, `½ ≤ ρ_m ≤ (1 − ¼sin²(π/m))^{1/4}`. (11)
6. **Resonance trace.**
   `tr((2P)^s|₀) = Σ_{k : p | 2^s−3^k} [p·N_{s,k}(p) − C(s,k)]`. (12)

   For composite `m`, each word contributes `g·1_{g|Q} − 1`, where `g = gcd(2^s − 3^k, m)`. Newton's identities determine the exact characteristic polynomial. At 5 it is `z⁴ − 2z² + z`, so `ρ₅ = (1+√5)/4`.

**Theorem F′.** For every fixed `ε > 0`, uniformly for `2 ≤ t ≤ (1−ε)log₂m`,
`1 − ‖P^t|₀‖² ≍_ε t/(log m)²`. (11a)

**Proof.**
* **Lower bound.** Set `a = d/4`. A mean-zero unit `f` with `D = 1 − ‖P²f‖²` is within `4√D` of invariance under `R(z) = 3z + a` and `S(z) = z + a`. Since `RSR⁻¹ = S³`, every `S^j` is a word of length `≤ 4⌈log₃m⌉`. Averaging over `j` gives `2 ≤ 256⌈log₃m⌉²D`.
* **Upper bound.** Use a sine packet on frequencies `2^t3^j`, `j < w ≍ ε log m`. The shift error is `O(t/w²)`. The phase error is `O(t·m^{−ε/2})`, using `EQ = t·2^{t−2}`. ∎

## 7. Uniform logarithmic cutoff [P,C,R]

**Notation.** `d_op(s) = ‖P^s|₀‖`, with `d₂` and `d_TV` the worst-start relative-L² and total-variation distances. Put `n = ⌈log₂m⌉`.

**Theorem G.** For `m → ∞` with `(m,6) = 1` and unit `d`:
`d_op(⌊(1−ε)n⌋) → 1`, `d_op(⌈(1+ε)n⌉) ≪_ε n^{−1/4}(log n)^{3/2}`. (13)
* At primes, `d_op(n + r) → 0` for every `r → ∞`, and `d_op(n − r) → 1` whenever `r/√n → ∞`.
* With both logarithms to the same base,
  `liminf (−log ρ_m)·log₂m / log log₂m ≥ 1/4`. (14)
* For the forward and the reverse walk,
  `(1−o(1))n ≤ t_TV ≤ (3+o(1))n`, `(1−o(1))n ≤ t₂ ≤ (8+o(1))n`, `⌈log₂(m+1)⌉ − 1 ≤ diam ≤ (6+o(1))n`. (15)
* There are no exceptional moduli, including primes dividing `2^S − 3^K`.

**Proof outline** (each step re-derived by the referee).
1. **Moment bound.** `Z = Q/2^N` satisfies
   `E Z^a ≤ 2^{−a−1}/(1 − (2^{−a} + (3/2)^a)/2)`. (16)
2. **Truncated Hilbert–Schmidt bound.** Restrict to primitive frequencies at conductor `q`, with `N = ⌈log₂q⌉`, `|k − N/2| ≤ N^{2/3}` and `Z ≤ N^{10}`. Then
   `‖T_u‖²_HS ≤ q·2^{−N}w_u(1 + 2^N u/q) ≪ u·w_u`, (17)
   so `K = ‖T‖_HS ≪ (log N)^{3/2}`.
3. **Disjoint supports in time.** For `0 ≤ i ≤ R ≤ N/10` the ratios `2^{−N−i}3^j` are distinct mod `q`, because `2^R3^{R+2N^{2/3}+2} < q`. So the `B_i = TP^i` are Hilbert–Schmidt orthogonal.
4. **Bessel.** This gives `Σ_i‖T*B_i v‖² ≤ K⁴` and `‖T*B_i v‖ ≥ ‖B_i v‖²`, hence
   `‖P^{N+R}‖ ≤ η + K(R+1)^{−1/4}`. (18)
5. **Composite moduli.** Maximize over conductors.
6. **Lower side.** A uniform packet on `2^t3^j` stays nearly invariant.
7. **TV, L² and diameter.**
   * Group the paths at time `n` by weight and by dyadic `Z`-band. This gives relative norms `O(n^{3/2})` in L² and `O(n^{1/4}(log n)²)` in TV after discarding mass `o(1)`.
   * Apply (13) seven times for L² and twice for TV.
   * Support counting gives the lower bounds.
   * Forward and reverse TV balls of mass above 1/2 intersect, which bounds the diameter. ∎

**Typical primes.**
* For almost all primes in `(Q₀, 2Q₀]`, both worst-start distances have cutoff at `log₂p` with an `O(log log p)` upper window. This uses the separated-frequency large sieve at time `s = ⌈log₂Q₀ + 5log₂log₂Q₀⌉` with support `3^s = o(Q₀²)`.
* Fair-coin TV cutoff for almost all primes, with window `O(√log p)`, is Theorem 2 of konan108, *Mixing and cutoff of the coupled affine Collatz walk modulo p* (rStation, collatz paper 262 v3). The new content here is the `O(log log p)` window, the worst-start L² distance and the reverse direction.

**Exceptional primes for the eigenvalues.** For fixed `0 < u < 1`,
`#{Q₀ < p ≤ 2Q₀ : ρ_p ≥ u} ≪_u (log Q₀)³ Q₀^{4log₂(1/u)}`. (19)
* **Proof.** `ρ_p^s ≤ ‖P^s|₀‖_HS ≤ d₂(s;p)` and `Σ_p d₂(s;p)² ≪ s³` at `s = ⌈2log₂Q₀⌉`.
* Consequently `ρ_p ≤ 2^{−1/4} + o(1)` off a density-zero set of primes, and any sequence with `ρ_p → 1` has `Q₀^{o(1)}` members up to `Q₀`.
* [H] Whether `sup_p ρ_p < 1` remains open.

## 8. The ramified tower ℤ/3^k (Theorem H) [P,C]

Let `3 ∤ d`, `h_j = 2·3^{j−1}` and `h = h_k`.

**Theorem H.**
1. **Characteristic polynomial.** The full transition matrix has characteristic polynomial
   `(z−1)·Π_{j=1}^k (z^{h_j} − 2^{−h_j})`. (20)

   All nonstationary eigenvalues have modulus exactly 1/2.
2. **Unit class.** The multiples of 3 are transient, and the units form one closed irreducible class `U`. On `U` the characteristic polynomial is `(z−1)(z^h − 2^{−h})/(z − ½)`, and
   `P_U^h = 2^{−h}I + (1 − 2^{−h})𝟏π_U`. (21)
3. **Proof.** The matrix is block-triangular by conductor. 2 is a primitive root mod `3^j`. The nonunit block is ½ times halving on `ℤ/3^{k−1}`. All roots on `U` are simple. ∎
4. **Counting-measure singular values.** Factor `P = (I + U_A)U₀/2`, with `A(x) = 3x + d` and `Vf(x) = f(3x)`. The singular values are those of `B/2` over the following blocks:
   * one block of size `k+1`, with diagonal `(2, 1, …, 1)` and superdiagonal `(√2, √3, …, √3)`;
   * for each `j = 1, …, k`, `h_j − h_{j−1}` blocks of size `k−j+1`, with diagonal 1 and superdiagonal `√3` (`h₀ = 1`).

   They can exceed 1.
5. **Mixing.**
   * The synchronous coupling tail is exactly `Pr(Bin(t, ½) < k)`.
   * Entropy (via Theorem 85.1 at `p = ½`) gives `(λ − o(1))k ≤ t_TV(ε) ≤ 2k + O_ε(√k)`.
   * The unit diameter lies between `⌈log₂(|U|+1)⌉ − 1` and `4k`. The full directed diameter is infinite.

| k | 3^k | h | TV (all starts) | TV (units) | diameter (units) |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 2 | 2 | 2 | 1 |
| 2 | 9 | 6 | 4 | 4 | 5 |
| 3 | 27 | 18 | 5 | 5 | 8 |
| 4 | 81 | 54 | 7 | 7 | 10 |
| 5 | 243 | 162 | 8 | 8 | 12 |
| 6 | 729 | 486 | 10 | 10 | 15 |

(Tolerance 1/4, d = 1.)

## 9. Exact prime census [C]

**Conventions.**
* Forward walk `P` with `d = 1`. TV and relative-L² first passage at tolerance 1/4 from the worst start. Shortest-path diameter.
* `S,K` is the lexicographically first pair with `1 ≤ K < S`, `2^S > 3^K` and `p | 2^S − 3^K`.
* `a` in the radius column means `a/10⁷ < ρ_p < (a+1)/10⁷`. The brackets are certified by exact root-squaring with outward error, and for `p ≤ 167` independently by Weierstrass inclusion disks.

| p | ord₃ | \|H\| | S,K | 10⁷ρ floor | TV | L² | diam |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 4 | 3,1 | 8090169 | 6 | 10 | 4 |
| 7 | 6 | 6 | 4,2 | 7138606 | 5 | 7 | 5 |
| 11 | 5 | 10 | 6,2 | 6692042 | 5 | 8 | 5 |
| 13 | 3 | 12 | 4,1 | 6692723 | 6 | 8 | 6 |
| 17 | 16 | 16 | 7,2 | 7002451 | 6 | 9 | 8 |
| 19 | 18 | 18 | 8,2 | 6880986 | 7 | 9 | 7 |
| 23 | 11 | 11 | 5,2 | 7280276 | 7 | 9 | 8 |
| 29 | 28 | 28 | 5,1 | 6805223 | 7 | 10 | 8 |
| 31 | 30 | 30 | 14,6 | 7244574 | 7 | 10 | 7 |
| 37 | 18 | 36 | 6,3 | 6735226 | 7 | 9 | 8 |
| 41 | 8 | 40 | 10,4 | 6698466 | 7 | 10 | 8 |
| 43 | 42 | 42 | 11,3 | 7314373 | 8 | 11 | 9 |
| 47 | 23 | 23 | 7,4 | 7035661 | 8 | 10 | 9 |
| 53 | 52 | 52 | 15,7 | 6853592 | 8 | 11 | 9 |
| 59 | 29 | 58 | 10,6 | 6831980 | 8 | 10 | 9 |
| 61 | 10 | 60 | 6,1 | 6765345 | 8 | 11 | 10 |
| 67 | 22 | 66 | 12,2 | 6618871 | 8 | 11 | 9 |
| 71 | 35 | 35 | 10,5 | 7434132 | 9 | 11 | 10 |
| 73 | 12 | 36 | 12,4 | 7561966 | 9 | 12 | 9 |
| 79 | 78 | 78 | 20,2 | 6764580 | 9 | 11 | 10 |
| 83 | 41 | 82 | 12,7 | 6955894 | 9 | 11 | 10 |
| 89 | 88 | 88 | 17,8 | 6821850 | 9 | 11 | 9 |
| 97 | 48 | 48 | 9,3 | 6998640 | 9 | 11 | 10 |
| 101 | 100 | 100 | 7,3 | 7286620 | 9 | 12 | 10 |
| 103 | 34 | 102 | 18,2 | 6732599 | 10 | 12 | 10 |
| 107 | 53 | 106 | 26,14 | 6972616 | 9 | 12 | 10 |
| 109 | 27 | 108 | 16,3 | 7005804 | 9 | 12 | 10 |
| 113 | 112 | 112 | 19,4 | 6822908 | 9 | 12 | 10 |
| 127 | 126 | 126 | 30,18 | 6883047 | 9 | 12 | 11 |
| 131 | 65 | 130 | 14,2 | 6921586 | 9 | 12 | 11 |
| 137 | 136 | 136 | 14,4 | 7020149 | 9 | 12 | 10 |
| 139 | 138 | 138 | 26,4 | 7085825 | 10 | 12 | 11 |
| 149 | 148 | 148 | 17,7 | 7195338 | 10 | 13 | 11 |
| 151 | 50 | 150 | 18,10 | 6851197 | 10 | 12 | 10 |
| 157 | 78 | 156 | 28,12 | 6830987 | 10 | 12 | 11 |
| 163 | 162 | 162 | 19,5 | 6857029 | 10 | 12 | 11 |
| 167 | 83 | 83 | 13,2 | 6964325 | 10 | 12 | 11 |
| 173 | 172 | 172 | 17,7 | 7101594 | 10 | 12 | 11 |
| 179 | 89 | 178 | 38,2 | 6686755 | 10 | 13 | 12 |
| 181 | 45 | 180 | 20,10 | 7091288 | 10 | 12 | 11 |
| 191 | 95 | 95 | 23,12 | 7153811 | 10 | 13 | 12 |
| 193 | 16 | 96 | 18,5 | 7246428 | 10 | 12 | 11 |
| 197 | 196 | 196 | 31,11 | 6940168 | 10 | 13 | 11 |
| 199 | 198 | 198 | 15,6 | 6988398 | 10 | 13 | 11 |
| 211 | 210 | 210 | 43,1 | 7305544 | 11 | 14 | 12 |
| 223 | 222 | 222 | 21,6 | 6967824 | 10 | 13 | 11 |
| 227 | 113 | 226 | 46,1 | 7171319 | 10 | 13 | 11 |
| 229 | 57 | 228 | 8,3 | 7157461 | 11 | 13 | 12 |
| 233 | 232 | 232 | 13,8 | 7046912 | 10 | 13 | 12 |
| 239 | 119 | 119 | 25,3 | 6955921 | 11 | 13 | 11 |
| 241 | 120 | 120 | 25,5 | 6961915 | 11 | 13 | 12 |
| 251 | 125 | 250 | 28,5 | 6938686 | 11 | 13 | 12 |
| 257 | 256 | 256 | 27,16 | 6711312 | 10 | 13 | 12 |

* The smallest radius in the sample is at 67 and the largest at 5.
* At 257, despite `ord₂₅₇(2) = 16` and `2^27 − 3^16 = 257·354751`, `ρ ∈ (0.6711312, 0.6711313)`.
* Finite trends do not prove a uniform gap.

## 10. Controls and filter

| Control | Exact witness | Where an obstruction fails |
|---|---|---|
| 3x − 1 | 5 and 17 have shortcut periods 3 and 11 | Dilation by −1 preserves every branch statistic |
| 3x + 5 | 187 has period 27 | Dilation by 5 preserves the walk for 5 ∤ m |
| 5x + 1 | 13 and 17 have period 7 | The permutation mechanism survives; the drift identities change |
| Carry-free 𝔽₂[t] | 1 has periods 3, 4, 5 at b = 13, 31, 35 | Parity coding misses valuations and carries |
| Positive edits | 5 → 11 → 20 → 10 → 5 (offset 7) | Edited maps admit cycles and returning detours |

**Filter.**
* Exact unit dilation survives the entire modular tower, so profinite tests are blind to `3x ± 1` (**FAST-KILL**).
* Typical-prime, stationary-law and power-saving statements cannot exclude a single exceptional start, path or modulus.
* Theorem C needs boundedly many pieces.
* A Fourier error that is small in L² or total variation does not control a single residue at scale `1/m` inside a sparse slice of size `2^{(1−I(1/λ)+o(1))S}`.

## 11. Open gaps

| Gap | Proved boundary | Missing |
|---|---|---|
| A1 Integer total records | (3); 6.50019789; 9.93547079 via Weaver Cor. 10 | Reaching the model constant 28.888… |
| A2 Peak and glide | `λ`; Theorem C | A strict exponent improvement beyond bounded-piece words |
| B1 Logarithmic feasibility | Theorem D, (7), (8) | Unconditional repair when `C(X)` is unbounded |
| B2 Sublogarithmic cost | Theorem E (conditional) | Evaluate `r_*` |
| G1 Eigenvalues | (11), (12), (14), (19) | `sup_p ρ_p < 1`, or a sequence with `ρ_p → 1` |
| G2 Point-mass cutoff | Uniform Θ(log m); typical primes | Sharp constants or cutoff for every prime |
| H1 Ternary mixing | (20)–(21) | The worst-start TV constant and window |

## Reproduction

The accompanying certificate bundle contains:
* `records.c`: exhaustive scan;
* `inverse.py`, `constants.py`: policy and constants;
* `detour.py`: reverse steering;
* `modular.py`, `radius.py`, `table.py`: prime census and root-squaring brackets;
* `ternary.py`, `checks.py`;
* `run.sh`, which runs each job under a 240 MB / 12 s cap, and a `reference.sha256` manifest of 113 data files.

The referee replayed the bundle with 113/113 hashes matching and byte-identical text outputs. Independent referee reimplementations confirmed every table above, apart from the radii for 173 ≤ p ≤ 257, which only the bundle certifies. Python 3 standard library and C11 only. No Lean.
