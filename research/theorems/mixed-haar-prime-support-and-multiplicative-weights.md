# Stage-2 Certified Permanent-Theory Dossier #16 — Mixed-Slope Haar Drift, Amortized Prime Support, and Multiplicative Weights on Basin Labels

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 108B, Continents 99–100; independent cross-model hostile referee, Wave 111; `182/182` independent exact checks plus `105/105` independently recomputed census entries; Stage-1 scripts replayed byte-identically with `5/5` checksums; errata `E1–E14` absorbed; `0` fatal errors). Paper proofs; 0 lines of Lean. Theorem 99.4 is certified at proof-sketch level, the same standard as Dossier #9 Theorem 9.4.
>
> **External Dependency Map (`[R]`):**
> - **(Bilu)** Bilu, *The many faces of the Subspace Theorem*, Séminaire Bourbaki 967, arXiv:0907.2098, Thm 2.3′ (Schlickewei `S`-integer Subspace Theorem). Theorem 99.4.
> - **(ESS)** Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. of Math. 155 (2002), arXiv:math/0409604, Thm 1.1 (finite rank `r` ⇒ at most `exp((6n)^{3n}(r+1))` nondegenerate solutions). Theorem 99.4.
> - **(Weaver)** L. Weaver, *Finite descent and superlinear factor complexity in rational Collatz dynamics*, rStation paper 173 v1 (unrefereed). Architecture of Theorem 99.4, as in Dossier #9.
> - **(Evertse)** Evertse's bound `3·7^{2s+3}` for primitive `S`-unit triples, `s` the number of finite primes, as recorded in Lagarias–Soundararajan, arXiv:1102.4911, §1, p. 6. Theorem 99.5 (time-uniform part).
> - **(Pasten)** Pasten, as reproduced in Pasten–Sepúlveda-Manzo, arXiv:2406.05083, Thm 1.2: for coprime `a+b=c` with `a ≤ c^{1−η}`, `log c ≤ η^{−1}exp(κ√(log rad(abc)·log*₂ rad(abc)))`. Theorem 99.6.
> - **(ABC)** The abc conjecture, used only as an explicit hypothesis in Theorem 99.6 (conditional parts).
> - **(MR16)** Matomäki–Radziwiłł, *Multiplicative functions in short intervals*, arXiv:1501.04585, Thm 1 (real `f : ℕ → [−1, 1]`, uniform in `f`). Theorems 100.2(1) and 100.7.
> - **(MR-II)** Matomäki–Radziwiłł, *Multiplicative functions in short intervals II*, arXiv:2007.04290, Def. 1.6 (p. 6) and Thm 1.7 (p. 7; `2 ≤ h ≤ X^{1/2}`). Theorems 100.2–100.3.
> - **(GHS)** Granville–Harper–Soundararajan, *A new proof of Halász's theorem, and its consequences*, arXiv:1706.03749, Cor. 1.2. Theorems 100.2(2) and 100.3.
> - **(Merge)** Petojević–Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*, arXiv:2611.39424 (2026 preprint, not kernel-checked here). Cor. 13.41 (p. 105) via Dossier #10 Theorem 10.2a for relation (12). Thm 13.19 (p. 87), the balanced non-coalescence bound `f_n(c) ≤ min{1, C√(L_c/(n+1))}` with `L_c = 1 + log(2+|c|)` (credited there to Leen, Thm 2.11, for `(2,3)`), for Theorem 100.4. Lemma 12.48 for sieve weights.
> - **(Selberg)** Selberg's RH mean square `∫₁^x |Ψ(t+h) − Ψ(t) − h|² dt ≪ xh log² x`, as Lemma 1 of Bhowmik–Schlage-Puchta, arXiv:0806.3295. Theorem 100.5.
> - **(BS)** Banks–Sinha, arXiv:2209.11768, Prop. 3.4 (RH: `(ζ′/ζ)(s) ≪ log(xτ) log τ` for `σ ≥ 1/2 + 1/log x`, `|s − 1| > 1/100`). Theorem 100.5.
> - **(Landau)** `#{n ≤ X : Ω(n) = k} ∼ X d_k(X)` for fixed `k` (statement as in Elboim–Gorodetsky, arXiv:2008.05778, §1.1). **(Dickman)** `Ψ(x, x^{1/u}) ∼ ρ(u)x` for fixed `u` (Lichtman–Pomerance, arXiv:1705.02442, (1.1)).
> - **Internal:** Dossier #7 Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md)); Dossier #9 Theorem 9.4 ([`divergent-orbit-atoms-complexity-hankel.md`](divergent-orbit-atoms-complexity-hankel.md)); Dossier #10 Theorems 10.2a, 10.3b ([`nilsequence-disjointness-and-haar-escape.md`](nilsequence-disjointness-and-haar-escape.md)); Dossier #11 Theorem 11.4, proved there as Theorem 86.2 ([`haar-carry-memory-and-multiplicative-fields.md`](haar-carry-memory-and-multiplicative-fields.md)); Dossier #12 Theorem 91.3 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)).
> - **Zero `[R]`:** Theorems 99.1, 99.2, 99.3, 99.7, 100.1.
>
> **Scope Boundary:**
> - Joint `G`-Haar is the odd-slot permutation for **all** odd slopes. Negative global drift does not control closed classes: the entire `5x+1` map lives on `3ℤ` inside a negative-drift joint table at `D = 3`, and the geometric mean dilutes to `1`.
> - On joint tables, finite-congruence expansion locks are **FAST-KILLED**, and every integer escape over a finite odd-slope alphabet has superlinear complexity.
> - Prime-support growth (`s ≫ H/log H`, `J ≫ log H`, Pasten radicals, and their ABC upgrades) is a necessary law with zero separating margin. An `O(log X)`-edit positive escape visits `5^{k_j}` infinitely often, **FAST-KILLING** pointwise `P⁺ → ∞` and eventual primitive-divisor routes.
> - Multiplicative weights see basin labels only through the archimedean wave `p_X X^{it}/(1+it)`. Real weights (`μ`, `λ`, smooth indicators) decouple, while a **complex** weakly nonpretentious `g` can reach the sharp binary correlation `1/π`.
> - On `{Ω = k}` the programming threshold is exactly `X d_k(X)` edits, unconditionally. Under RH the same order is sharp for complete separation.
> - **Open:** an escaping integer for a finite joint table; an unconditional relative-equality law (13) at intermediate densities; equidistribution on the fixed-`y` exponent simplex for the unedited maps. **The Collatz conjecture remains open.**

---

## 0. Conventions

- **Shortcut maps.** Shortcut time on positive integers: `T(x) = x/2` for even `x`, and `T(x) = (m_i x + r_i)/2` for odd `x ≡ i (mod 2D)`, with `m_i` positive odd, `r_i` odd, and `m_i i + r_i ≥ 2` (positivity).
- **Register.** `D = Nm`, `N = 2^{a−1}`, `m` odd, `G = ℤ₂ × ℤ/m` with diagonal integer inputs. Cells are classes mod `D`; edges are classes mod `2D`.
- **Odd slots.** `τ(i) = (m_i i + r_i)/2 mod D` on odd slots.
- **Edge lift.** `T(i + 2Du) = T(i) + D q_i u`, where `q_i = 1` on even edges and `q_i = m_i` on odd edges. Each `q_i` is a dyadic unit.
- **Equivalence.** `f ∼ g` means equality off a set of natural density zero.
- **Relation (12)** (Dossier #11; Dossier #10 Theorem 10.2a for `3x ± 1` with density-zero edits):
$$F(n+1)\sim F(n),\qquad F(2n)\sim F(n),\qquad F(3n)\sim F(n),\qquad p_X=X^{-1}\textstyle\sum_{n\le X}F(n). \tag{12}$$
  Except when constructing binary labels, only Cesàro mean absolute errors `→ 0` are needed.
- **Densities.** For the unedited signs and finite edits, ordinary component densities exist (Dossier #12 Theorem 91.3). For the minus cycles `1, 5, 17` they are positive (Dossier #7 Theorem B).
- **Almost primes.** `𝒜_k = {n : Ω(n) = k}`, `L = log X`, `ℓ = log L`, `δ = d_k(X) = ℓ^{k−1}/((k−1)! L)`.

---

## Theorem 99.1 — Three Haar criteria `[P][C]`, zero `[R]`

1. **Joint Haar.** The joint product Haar law on `G` is preserved **iff** `τ` permutes the `D` odd slots onto the `D` cells. No coprimality of `m_i` with `m` is required.
2. **One-step dyadic marginal.** Starting from product Haar, the one-step dyadic marginal is Haar iff each `t mod N` occurs exactly `m` times among `τ(i) mod N`. This says nothing about later times.
3. **Continuous extension.** A continuous map of `ℤ₂` agreeing with `T` on integers exists iff, for each odd class mod `2^a`, the pair `(m_i, r_i)` is independent of the register. In that case Haar means that the reduced dyadic table permutes its `N` odd slots onto the `N` cells.

**All-time visibility.** Let `U_{ts}` count edges from `s` to `t`, and let `B` sum cells over each dyadic class mod `N`. Then
$$BU^j(U\mathbf 1-2\cdot\mathbf 1)=0\quad (0\le j<D)$$
is exact, by propagation of conditional uniformity and Cayley–Hamilton.

*Proof.*
- The edge lift sends the normalized law of an edge onto the normalized law of one cell, because `q_i` is a dyadic unit; this holds even if `m_i` is a zero divisor mod `m`.
- Each cell receives exactly one even edge (from `2c mod 2D`). This proves 1 and 2.
- For 3, approach a fixed dyadic point through every register by CRT. Two distinct affine maps agree at no more than one point of a dyadic ball. ∎

**Separating traps `[C]`.** Pairs are listed in increasing odd-residue order.

| Trap | Pairs | Odd-mass numerators (`t = 0..4`) | Invariant class (all odd, factor `> 3/2`) | Product | Tests |
|---|---|---|---|---|---|
| `D = 6` | `(1,11),(3,9),(1,7),(1,5),(3,3),(1,3)` | `3, 6, 13, 32, 75` over `6·2^t` | `3 mod 6` | 9 | passes test 2 only |
| `D = 10` | `(1,9),(1,7),(1,15),(3,13),(1,7),(1,13),(1,7),(1,5),(3,3),(1,7)` | `5, 10, 20, 40, 80` (exactly 1/2 for all `t`) | `7 mod 10` | 9 | passes all-time visibility, fails tests 1 and 3 |

These are proved integer escapes **only for the weaker readings**.

**Minimality.**
- `6` is least for test 2: odd `D` gives fair opposite-parity lifts, and dyadic `D` makes test 2 equal to joint Haar.
- `10` is least for all-time visibility (cf. Dossier #10 Theorem 10.3b). For even `D`, let `b_i` count edges from odd cell `i` into odd cells and `c_i` count odd arrivals at `i`. Visibility forces `Σb_i = D/2` and `Σb_i(1+c_i) = D`. A closed odd set of `s` cells contributes `≥ 4s` to `Σb_i c_i = D/2`, so `D ≥ 8s`.
- `[C]` This is confirmed exhaustively at `D = 6`. Of all `46,656` odd-edge target maps, `6,284` are visible and `5,022` have a closed odd set, but **none** has both. Both identities hold on all `6,284` visible maps.

## Theorem 99.2 — Component drift split and exact dilution `[P][C]`, zero `[R]`

**Components and drift.**
- For joint Haar the cell graph is balanced (in-degree = out-degree = 2), so weak components are strongly connected.
- Each cell has one incoming edge of each parity, so a component `C` carries `|C|` odd edges.
- Its exponent is
$$\gamma_C=-1+\frac1{2|C|}\sum_{\text{odd }i\in C}\log_2 m_i\ne 0 .$$
- In the dyadic case the graph is connected. In general, the components are unions of doubling orbits of the odd register, joined by odd edges.

**Concentration.** For `0 < c < 1`, `l = ⌊c log₂ X⌋` and uniform `x ∈ [X, 2X] ∩ C` (or any fixed compatible progression in `C`), `log₂(T^l x/x)/l → γ_C` in probability.
- Edge words of length `l` are cylinders mod `D2^l`, with counting error `O(2^l/X)`.
- A Poisson-equation martingale on the doubly stochastic walk gives exponential concentration.
- Offsets cost `O(2^l/X)`.

**Phase split at `D = 3`.**
- The table `(1,1),(5,3),(1,5)` is joint and positive, with product `5 < 4³` (negative global drift).
- Its components are `{0}` with `γ = −1 + ½log₂5 > 0` and `{1,2}` with `γ = −1`.
- It satisfies `T(3y) = 3T_{5,+1}(y)` identically, so the **entire `5x+1` map** lives on `3ℤ`.
- `D = 3`, maximum numerator `5` and product `5` are each least possible: `D = 1, 2` are connected, and a positive class needs `m_i ≥ 5`.

**Dilution.**
- For odd `h ≥ 3`, multiplier `5` (offset `h`) on slot `h` and `(1, i)` elsewhere embeds `5x+1` on `hℤ`. The geometric mean is `5^{1/h} → 1`, and the infimum is unattained.
- More generally, every positive joint table on `D₀` embeds on `hℤ` in a joint table on `hD₀`. Scale the old offsets by `h` and pair the remaining slots and cells with multiplier 1.
  - The product is unchanged, and the complement is invariant and contracting.
  - So if any joint escape exists, there is no minimum geometric mean for joint escapes. The reduction does not preserve a pure dyadic period.

**Controls `[C]`.**
- The `21`-lift (offset `27·21` on slot 3) keeps the table joint and has a 5-step return of 21. Start 21 has 1,259 bits after 8,192 steps.
- The dyadic tables `((1,3),(5,3))` and `((7,1),(1,3))` repeat for every start up to 2048, with at most 105 and 69 distinct states.
- Joint-table counts with multipliers in `{1,3,5,7}`:

| `D` | all | joint | joint with product `< 4^D` |
|---:|---:|---:|---:|
| 1 | 4 | 4 | 2 |
| 2 | 64 | 32 | 20 |
| 3 | 1728 | 384 | 264 |
| 4 | 65536 | 6144 | 4464 |

## Theorem 99.3 — Congruence obstruction for joint tables `[P][C]`, zero `[R]`

Let `T` be a **joint `G`-Haar table**.

1. **Reverse uniqueness.** Each (parity word of length `l`, terminal cell) pair is exactly one input class mod `D2^l`. Hence:
   - parity is fair Bernoulli under Haar;
   - at most `D` integers share an infinite parity word;
   - an eventually periodic parity word cannot escape.
2. **Blocks in progressions.** Every nonempty arithmetic progression of starts contains, after some prefix, every finite parity block.
   - The progression's dyadic ball × register residue has positive Haar mass in `G`.
   - Haar-a.s. parity sequences contain every block.
   - A finite occurrence depends on finitely many bits and lifts into the progression by CRT.
3. **All-even cycles.** Let `Q` be a multiple of `2D`, and form the transition graph mod `Q` from integer transitions. Then every nonempty closed set of classes contains a cycle of pure halvings, of slope `2^{−b} < 1`. Every finite repetition of it is realized on arbitrarily large integers.
   - Proof: take an even run longer than the closed set, by 2. Along the resulting halving cycle `c ≡ 2^b c (mod 2^{v₂(Q)})`, so every cycle class is `≡ 0 mod 2^{v₂(Q)}`. Realize the cycle by CRT with `0 mod 2^{kb+v₂(Q)}`.
   - **Consequence (FAST-KILL).** No uniform positive cycle weight, class-weighted expanding potential, or forced parity-pattern avoidance certifies expansion on a joint table, including within positive-drift classes and on refined invariant progressions.
   - It does **not** exclude divergence with unbounded drawdowns.
4. **First-return sparsity.** In a negative component, a checkpoint set with an injective, everywhere-defined first positive return has `O(X^{1−η})` members through `X`. Apply Theorem 99.2 at horizon `l`, then recover the first checkpoint at or after `l` from `(T^l x, j)` with `j ≤ l`. This applies to the distinct states of any escaping orbit in that component, and to negative-drift dyadic tables.

The joint hypothesis is necessary: the `D = 6` trap of Theorem 99.1 has the closed all-odd set `{3, 9} mod 12`.

`[C]` Reverse uniqueness was checked at `l = 4, 7`, and the all-even cycle (with 3-fold CRT realization) on every closure mod `Q ∈ {2D, 4D, 6D, 10D}`. The tables were the `D = 3` table, both dyadic controls, and nine random mixed-slope joint tables with `D ∈ {5, 6, 12}`.

## Theorem 99.4 — Superlinear complexity for mixed odd slopes `[P][R: Bilu, ESS, Weaver]`

Suppose `2x_{j+1} = q_j x_j + r_j`, where the **pairs `(q_j, r_j)` range over a fixed finite set** with `q_j` positive odd, and `|x_j| → ∞`. Then the pair word satisfies
$$\lim_{n\to\infty}P_{\rm pair}(n)/n=\infty .$$
Since `P_pair(l) ≤ D·P_parity(l)` by reverse uniqueness, every integer escape of a finite joint table, of either drift sign, has superlinear parity complexity. Automatic, Sturmian and every other linear-complexity description is excluded. No positive entropy is asserted.

*Proof sketch* (Dossier #9 Theorem 9.4 with the two-prime unit group replaced by the `S`-units for `S = {∞, 2} ∪ {p | some q_j}`):
- **Normalization.** Assume `P_pair(n) ≤ Cn` along a sequence of scales. Restart at the smallest state after the last visit below `2^n`. Put `m(t) = 2^t/∏_{j<t}q_j`, a positive `S`-unit with `v₂(m(t)) = t`; on `O(n)` horizons, `x_t m(t) = x₀(1 + O(n2^{−n}))`.
- **Periodic tails.** An eventually periodic tail forces the dyadically attracting rational fixed point, which has a periodic orbit. That contradicts escape.
- **Bounded list.** Rauzy-graph cuts at a scale `l ∈ [n/2, n)` with bounded complexity increment, plus Fine–Wilf, give a bounded list of grouped inverse data `(R, Q)` of log height `O(n)`. Group boundaries satisfy `t_{j+1} − t_j ≥ cn`.
- **Identity.** Telescoping gives the `S`-integer identity `Y₀ − Σ_{j<u} M_j Y_{R_j} + Σ_{j<u} M_{j+1} Y_{Q_j} = JM_u x_{t_u}`, whose right-hand side has 2-adic valuation `≥ cun`.
- **Contradiction.** ESS finiteness of nondegenerate unit solutions, a rate lemma, and a triangular box replacement on a maximal-determinant Cramer basis, with two applications of Bilu Thm 2.3′, force a fixed linear relation. This contradicts minimal-rank independence.
- **Inputs.** Only the bound `|r_j| ≤ B` and `|x_j| → ∞` enter; positivity and boundedness of orbits are not used. ∎

*(Certified at sketch level. A full write-up is recommended before any downstream result relies on it.)*

## Theorem 99.5 — Charging lemma and support growth `[P]`; time-uniform part `[R: Evertse]`

**Setting.** Odd states `x₀, …, x_N` of a positive divergent path with `2^{a_i}x_{i+1} = q x_i + d_i`, fixed odd `q ≥ 3`, and bounded odd `d_i` of one sign (`B = max|d_i|`, `C = 2qB`). Put
- `H = max_{i≤N} log x_i`;
- `s = ω(∏_{i≤N} x_i)`;
- `J = #{i : x_i has a prime absent from all x_j, j < i}`.

On an interval `I`, let `A_I` be its halving count and `e_p = max_I v_p(x_i)`. Then
$$\sum_{i\in I}\log x_i\le\sum_{p\in S_I}\Big[e_p\log p+A_I\log C\sum_{k=1}^{e_p}\tfrac1k\Big],\qquad \sum_{i\in I}\log\operatorname{rad}x_i\le\sum_{p\in S_I}(\log p+A_I\log C). \tag{2}$$

*Proof.*
- The carry `2^{A_{[i,j]}}x_j − q^{j−i}x_i = Σ_{i≤r<j} q^{j−1−r}2^{A_{[i,r]}}d_r` is nonzero, and `|carry| ≤ C^{A_{[i,j]}}` because `A_{[i,r]} ≤ A_{[i,j]} − (j−r)`.
- A common `p^k` divides the carry. Charge `k log p` to the disjoint intervals between successive occurrences of `p^k`. ∎

**Consequences.**
- On the window of `⌊H/(2b)⌋` steps before a record (`b = log((q+B)/2)`):
$$s\gg H/\log H,\qquad \max_{i\le N}P^+(x_i)\gg H, \tag{3}$$
  and a positive fraction of the window has a prime `> cH`.
- One index introduces `O(h/log h)` new primes, since a product of `r` distinct odd primes is `≥ (r+1)!`. Hence `J ≫ log(s+1) ≫ log H`.
- **Time-uniform (Evertse).** The `N` distinct primitive triples, reduced by the bounded gcd, give `N ≤ 3·7^{2(s+O(1))+3}`. So `s ≫ log N`, the prefix maximum prime is `≫ log N log log N`, and `J ≫ max{log(s+1), s log H/H}`.
- This gives a waiting bound for a new prime, not a Zsigmondy theorem at each index.

## Theorem 99.6 — Radicals: Pasten unconditionally, ABC conditionally `[P][R: Pasten; ABC]`

**Unconditional.** Let `L = log log x_i` and `R_i = rad(x_i x_{i+1})`. Then
$$\log R_i\gg L^2/\log L,\qquad \max(P^+(x_i),P^+(x_{i+1}))\gg L^2/\log L. \tag{4}$$
- Place the bounded term `|d_i|/g ≤ c^{1/2}` first in the primitive triple; the gcd `g` divides `d_i`, and a negative offset moves to the other side.
- Apply Pasten with `η = 1/2`: `log log c ≤ log 2 + κ√(log R log log R)`, with `R ≤ 2qB R_i` and `c ≍ x_i`.

**Under ABC.**
- `R_i ≥ x_i^{1−o(1)}` and `max P⁺ ≥ (1 − o(1)) log x_i`.
- On record windows, `s ≫ H`, the prefix maximum prime is `≫ H log H`, and `J ≫ (log(s+2))² ≫ (log H)²`.
- All but `o(H)` record-window states satisfy `log rad x_i ≥ (1/2 − o(1)) log x_i`, by `√H`-wide cost bins with carry `≤ C^{√H}`.
- With bin width `log H` and Pasten, the order (4) holds for all but `o(H)` individual states.

These are necessary laws with zero separating margin (Theorem 99.7).

## Theorem 99.7 — Power-ray countermodel `[P][C]`, zero `[R]`

There is a positive map `T(x) = (3x + r(x))/2` on odds with exact halving and `r ∈ {1, 7, 13, 19, 25, 31, 37, 43}`. It is ordinary (`r = 1`) off `O(log X)` inputs through `X`, and has an increasing all-odd escape from 5 that visits exact powers `5^{k_j}` infinitely often. Thus `P⁺` and the individual radical equal 5 at infinitely many indices, while `Σ 1/x_i < ∞`.

*Proof.*
- **Children.** From `x ≡ 5 mod 12` the children are `(3x+r)/2` and `(3x+r)/2 + 12`, with `r = (10 − 3x) mod 24 ∈ {1, 7, 13, 19}`. Both are `≡ 5 mod 12` and `> 3x/2`.
- **Levels.** Lower children of adjacent class points are spaced 12 or 24, so the reachable levels are full step-12 progressions `[l_h, u_h]`, with `l_h ≤ (3/2)^h(x+19) − 19` and `u_h ≥ (3/2)^h(x+25) − 25`.
- **Hitting a power.** For infinitely many odd `k` (by irrationality of `log 5/log(3/2)`), some `h` has `(2·5^k/3)(2/3)^h ∈ (x+20, x+24)`. Then the largest class point `v < 2·5^k/3` is reachable, and `2·5^k − 3v ∈ {1, 7, …, 31}`.
- **Iteration.** `5^k ≡ 5 mod 12`, so iterate with increasing `k`. Growth `> 3/2` prevents collisions and bounds the edits by `O(log X)`. ∎

**Data `[C]`.**
- The ray begins `5, 17, 41, 77, 125`, reaches `5³` at index 4 and `5^{15} = 30517578125` at index 51 (52 states).
- An independent construction reproduces the same path, and the edited map's orbit of 5 replays it exactly.

**Remark (sparsity).** The level-`h` window has relative width `≈ 4/(x+22)`, so successive exponents grow tower-fast. From `5^{15}` the next checkpoint needs about `10^{10}` candidates. "Infinitely often" is unaffected.

**Arithmetic controls `[C]`.** `s`, `J`, maximum prime, minimum adjacent radical, and repeat charges; each row passes all carry, bound and charge checks exactly.

| rule, start | states | `s` | `J` | max prime | min adjacent radical | repeat charges |
|---|---:|---:|---:|---:|---:|---:|
| `3x−1`, 5 | 2 | 2 | 2 | 7 | 35 | 0 |
| `3x−1`, 17 | 7 | 8 | 7 | 61 | 85 | 1 |
| `3x+5`, 187 | 17 | 21 | 17 | 2081 | 52921 | 2 |
| `5x+1`, 13 | 3 | 4 | 3 | 83 | 429 | 0 |
| `5x+1`, 17 | 3 | 3 | 3 | 43 | 129 | 0 |
| `3x+1`, 27 | 42 | 36 | 35 | 1619 | 5 | 22 |
| `5x+1`, 7 (to `2^{44}`) | 90 | 123 | 90 | 85076412077 | 21 | 80 |
| W8, 1 | 86 | 123 | 82 | 381878458939 | 3 | 110 |
| simple ray, 109 | 64 | 102 | 64 | 482158841573 | 18203 | 52 |
| power ray, 5 | 52 | 67 | 48 | 104537561 | 85 | 53 |

---

## Theorem 100.1 — Exact archimedean main terms `[P]`, zero `[R]`

For `F` satisfying (12), fixed real `t`, and fixed periodic `w` with period mean `w̄`:
$$X^{-1}\sum_{n\le X}F(n)w(n)n^{it}=p_X\,\bar w\,\frac{X^{it}}{1+it}+o(1). \tag{6}$$

Consequences:
- Every nonprincipal character twist `χ(n)n^{it}` tends to `0` (any modulus, including `t = 0`).
- A principal character gives the factor `φ(q)/q`.
- For `w = F = 1` the magnitude tends to `(1+t²)^{−1/2}`, so **uncentered `n^{it}`-vanishing is false**.

*Proof.*
- (12) gives `p_{aX} = p_X + o(1)` for `a = 2, 3`, hence for all fixed `a > 0`, by density of `2^ℤ3^ℤ` and `|F| ≤ 1`.
- Pass to Riemann-integrable weights on `[ε, 1]`, freeze periodic blocks by shifts, and integrate `s^{it}`. ∎

## Theorem 100.2 — Short-interval factorization and the moving-frequency criterion `[P][R: MR16, MR-II, GHS]`

Let `g` be 1-bounded multiplicative, let `t_X` be an MR-II minimizer on `[−X, X]`, and put `A_X = X⁻¹Σ_{X<n≤2X} g(n)n^{−it_X}`.

1. **Real `g`** (uniformly in families `g = g_X`, by MR16 Thm 1):
$$X^{-1}\sum_{n\le X}F(n)g(n)=p_X\,X^{-1}\sum_{n\le X}g(n)+o(1). \tag{7}$$
   In particular the Möbius and Liouville correlations tend to `0`. Shift invariance alone suffices for these two.
2. **Strong nonpretence** (`min_{|t|≤X}` distance `→ ∞`) forces correlation `→ 0`. Apply GHS Cor. 1.2 (`κ = 1`) to `g(n)n^{−it_X}`; its window `|τ| ≤ log X` lies inside `|t| ≤ X`.
   **Fixed pretence** to `χ(n)n^{it}` gives (7) for complex `g`. The mean is `o(1)` for nonprincipal `χ`; a nonzero archimedean twist of a principal character need not vanish.
3. **Exact criterion.** For fixed `g`, consider triples `(a, v, 𝒳)` with `|A_X| → a > 0` and
$$|t_X|=o(X),\qquad 2^{i(t_X-v)}\to1,\qquad 3^{i(t_X-v)}\to1,\tag{8}$$
   with either `t_X → v` or `|t_X| → ∞`. The supremum over binary `F ∈ {0,1}` satisfying (12) of `limsup |X⁻¹Σ_{n≤X}F(n)g(n)|` equals the supremum of
$$\frac{a}{\sqrt{1+v^2}}\begin{cases}1,&t_X\to v,\\ 1/\pi,&|t_X|\to\infty,\end{cases}\tag{9}$$
   which is `0` if no such triple exists. For complex `|F| ≤ 1`, replace `1/π` by `1`.

*Proof.*
- **Reduction.** Average over `h` shifts (cost `o(X)` per fixed `h`). MR-II Thm 1.7 (`h ≤ X^{1/2}`) replaces short means by `A_X h⁻¹∫u^{it_X}du`; let `X → ∞`, then `h → ∞`. If `|t_X| ≫ X`, the wave cancels against `F` by shift averaging.
- **Localization.** Overlapping shells force a single active wave.
- **Weak-* limits.** A local weak-* limit `V` of `F(⌊Xs⌋)s^{it_X}` satisfies `V(bs) = ζ_b V(s)` for `b = 2, 3`. This gives a continuous character of the dense group `2^ℤ3^ℤ`, so `V = c₀ s^{iv}` and (8) holds.
- **The constant `1/π`.** For rotating phases, `|∫_A e^{iφ}dφ| = ∫_A cos(φ − φ₀) ≤ ∫cos⁺ = 2` over a period `2π`. So `|c₀| ≤ 1/π`, with equality for a half circle.
- **Sufficiency.** Use the banded sign test `cos((t_X − v) log(n/X)) > 0`. ∎

`[C]` For `M = 4, …, 16` equally spaced phases, the maximum over all `2^M` binary selections is the contiguous half, `1/sin(π/M)`. The normalized values `1/(M sin(π/M))` decrease strictly to `1/π`.

## Theorem 100.3 — A sharp weakly nonpretentious complex weight `[P][R: MR-II, GHS; Dossier #11]`

There is a **completely multiplicative unimodular** `g : ℕ → S¹`, at infinite pretentious distance from every fixed `χ(n)n^{iu}`, and a binary `F` of natural density `1/2` satisfying (12), such that
$$\limsup_{X\to\infty}\Big|X^{-1}\sum_{n\le X}F(n)g(n)\Big|=\frac1\pi,$$
and `1/π` is the largest possible value for binary `F`.

*Construction.*
- **Frequencies.** Set `g(2) = g(3) = 1`. At stage `j`, use Kronecker (prime logarithms are ℚ-independent) to choose `t_j > 2j` with `|p^{it_j} − g(p)| ≤ 2^{−j}/(1 + log X_{j−1})` for `p ≤ X_{j−1}`. Put `g(p) = p^{it_j}` on `(X_{j−1}, X_j]`.
- **Distance.** Choose `X_j` so large that the block adds distance `≥ 1` from every `χ n^{iu}` with modulus `≤ j` and `|u| ≤ j`. This holds because `|t_j − u| > j`, the oscillatory integral is bounded, and `Σ1/p` diverges.
- **Approximation.** On `n ≤ X_j`, `g` is within mean distance `O(2^{−j})` of `n^{it_j}`.
- **The label `F`.** `F` reads the half circle `cos(t_j log n) > 0` on the last `j` octaves before `X_j`. It switches stages through a selector `b_j` with `2^{ib_j}, 3^{ib_j}` within `1/j` of 1, delayed until all frequencies are `o(n)`. This gives (12) and density `1/2`.
- **Value.** Integrating the half circle gives `1/π` along `X_j`.
- **Upper bound.** (9) gives `limsup ≤ 1/π`. A bounded active frequency is excluded because the distance from every fixed `n^{iu}` diverges (GHS Cor. 1.2 and compactness).
- **Realization.** Dossier #11 Theorem 11.4 (Theorem 86.2) realizes `F` up to density zero as the basin label of a two-component positive map with `o(X)` edits and offsets in `{1, …, 43}`. Bounded weights preserve the correlation. ∎

**Corollary 100.3′ (real weights decouple).** If `g` is real-valued multiplicative with values in `[−1, 1]` and `Σ_p (1 − g(p))/p = ∞`, then `X⁻¹Σ_{n≤X}F(n)g(n) → 0` for every `F` satisfying (12). The mean of `g` tends to `0` (Wirsing–Hall–Tenenbaum), and (7) applies. In particular **no `{−1, +1}`-valued analogue of Theorem 100.3 exists**: the `1/π` phenomenon requires a rotating complex phase.

`[N]` One-stage diagnostic (not a certificate).
- Setup: `t = 2π·665/ln 2` (`2^{it} = 1`, `|3^{it} − 1| = 4·10⁻⁴`) and `X = 3·10⁵`.
- `|X⁻¹ΣFg| = 0.3186`, against `1/π = 0.3183`.
- The Liouville control gives `−8.5·10⁻⁴`.
- Distance squared from fixed twists with `|u| ≤ 3` and modulus `≤ 4` is `≥ 1.69`.

## Theorem 100.4 — Short-shift continuity below `X d_k(X)` `[P][R: Merge Thm 13.19, Landau]`

Let `k ≥ 1` be fixed, and let `|F| ≤ 1` be invariant along the ordinary shortcut edges of `3x+1` or `3x−1`, except on `E(Y) = o(Y d_k(Y))` sources through `Y`. Then, uniformly for `|h| ≤ L^B`,
$$\sum_{X<n\le2X,\ n\in\mathcal A_k}|F(n+h)-F(n)|=o(X\delta). \tag{10}$$
Consecutive members of `𝒜_k` have mean color variation `→ 0`, so alternating labels are impossible below this budget.

*Proof.*
- **Typical population.** Use `n = ap` with `Ω(a) = k−1` and `a ≤ X^{1/10}`; the loss is `o(Xδ)`.
- **Sieve inputs.**
  - Brun–Titchmarsh mod `2^t`, `t ≤ C₀ℓ`, gives `O(Xδ/2^t)` members per class.
  - A two-form Selberg sieve gives `≪ XL^{−2}(1+ℓ)^{O(1)}` ordered pairs at a fixed distance `r ≤ L^{C₁}` (11).
- **Coalescence.** Balanced non-coalescence by time `t` has Haar probability `≤ C√((1 + log(2+|h|))/(1+t))` (Merge Thm 13.19; minus sign by `x ↦ −x`). It is a cylinder mod `2^t`, so at `t = ⌊C₀ℓ⌋` it costs `O(√((1+B)/C₀))`.
- **Edits.** Follow ordinary paths to the first defect:
  - drop clocks with `w > 0.57j` at cost `O(e^{−cJ₀})`;
  - drop intercepts `> L^{1/4}` (bounded `θ`-moment, since `½(2^{−θ} + (3/2)^θ) < 1`);
  - Cauchy–Schwarz against the defect set, with `Σm_y² ≪ Xδ + (L^{1/4}/α)XL^{−2}(1+ℓ)^{O(1)}`, gives loss `O(√(ε_X α) + √ε_X L^{−3/8}(1+ℓ)^{O(1)})`, summable over clocks.
- **Limits.** Let `X → ∞`, then `J₀, C₀ → ∞`. Forward means over `L³` shifts give the variation statement. ∎

`[C]` For both signs at time 13, there are `2,883` distinct (count, endpoint) pairs, and the balanced-merge counts are `3012 / 672 / 78` at shifts `1 / 8 / 64`.

## Theorem 100.5 — Relative equality under RH `[P][R: Selberg, BS; RH]`

Under the hypotheses of Theorem 100.4 and RH,
$$\frac{\sum_{n\le X,\ \Omega(n)=k}F(n)}{\#\mathcal A_k(X)}=p_X+o(1). \tag{13}$$

*Proof.*
- Smooth `Σ (ap)⁻¹δ_{log(ap)}` at width `η = L^{30}/X`.
- Under RH, `Σ_p W(p/P)p^{−1−it} = ∫W(y/P)y^{−1−it}dy/log y + O(P^{−1/2}L³)` for `|t| ≤ X²`. This uses Mellin inversion against `ζ′/ζ` on `σ = 1/2 + 1/L`, with BS Prop. 3.4.
- With `∫_{−T}^{T}|Σ_{a≍A} a^{−1−it}|² ≪ T/A + log 2A` and Plancherel, the total `L¹` error is `O(L^{−11}) = o(δ)`.
- Remove the smoothing with (10) at `B = 30`.
- For `k = 1` it suffices that normalized prime counts in windows `L⁴` converge in mean to 1; this follows from Selberg's mean square (error `O(L^{−2})`). ∎

`[H]` Unconditional (13) at intermediate densities remains open.

## Theorem 100.6 — Two-component programming at `O(X d_k(X))` `[P][R: Landau; Dossier #11]`

Given `k ≥ 1` and arbitrary binary colors on the odd members of `𝒜_k`, there is a positive map with exact halving, default `3x+1`, exactly two components each of density `1/2`, and `E(X) = O(X d_k(X))` edits, that realizes the prescription:
- with relative error `→ 0` using only offsets `{1, 7, …, 43}`;
- **exactly**, using a larger fixed alphabet of positive offsets `≡ 1 mod 6`, simultaneously with compatible colors on the odd `y`-smooth numbers for any fixed `y` (with `1` fixed).

With Theorem 100.4 this is the **sharp unconditional order for arbitrary relative programming**. A constant color gives complete separation; by Theorem 100.5 that order is also sharp under RH.

*Proof.*
- **Step 1, background.**
  - `F₀` reads `{k_j log₂ n} < 1/2`, with integer `k_j` and `‖k_j log₂ 3‖ ≤ 1/L_j`, switched by a selector `b_j`.
  - It has density `1/2` and `O(X/log X)` shift, doubling and tripling defects.
  - Set `G = F₀ ∘ oddpart` and prescribe odd colors with their doubling towers, at cost `O(X d_k)`.
- **Step 2, protected growth classes.**
  - Take `P > max(3, y)` prime and `M = 12P^{k+1}`. The two classes are those divisible by `P^{k+1}` and `≡ 11` or `5 mod 12`; they avoid `𝒜_k` and `y`-smooth numbers.
  - Children are `(3x+r)/2` and `(3x+r+2M)/2`, with `r ≡ 1 mod 6` and `r ≤ 2M − 5`. Reachable sets are full step-`M` progressions.
  - Irrational rotation gives the final edge `2^g z′ − 3v ≤ 3M` onto either root: `1`, or `z` with loop `3z + 5z = 8z`.
- **Step 3, sweep and cost.**
  - Landings: the default `oddpart(3x+1)`, or the unique spare `(3x+r)/4` (`≡ 1 mod 3`, never reserved). Flags number `O(X d_k)`.
  - Corrections: cycle and frontier corrections number `O(X^{1/2} + X/log X)` and `O(log X)`. Each departure contributes `O(1)` interiors per octave.
- **Small alphabet** (`M = 12`).
  - Avoid `𝒜_k` for `⌊log(x+1)⌋` steps where possible. Forced collisions are distance-12 pairs, `o(Xδ)` by (11).
  - Deep interiors come from departures `≤ 2X(2/3)^{J₀}`. ∎

`[C]` Checked exactly:
- the progression and spacing invariants for `M ∈ {12, 300, 1500, 588, 15972}`;
- spare uniqueness for odd `x < 2·10⁵`;
- `604` explicit small-alphabet routes, all legal.

The thin-window phenomenon of Theorem 99.7 makes routes long, without affecting the counts.

## Theorem 100.7 — The smoothness dichotomy `[P][R: MR16, Dickman]`

- **Positive power cutoff.** For fixed `u ≥ 1` and `y = X^{1/u}`,
$$\Psi(X,y)^{-1}\sum_{n\le X,\ P^+(n)\le y}F(n)=p_X+o(1).$$
  The indicator is real and completely multiplicative, so the uniform (7) and `Ψ(X, y) ∼ ρ(u)X > 0` apply. The same holds whenever `liminf Ψ/X > 0`.
- **Moving cutoff.** For `y = X^{o(1)}`, the single null set `S = {n : P⁺(n) ≤ sup_{n≤z≤n^{b(n)}} y(z)}` covers relative mass `1 − O(1/K) − o(1)` of every sample. So one density-zero recoloring gives relative mass `0` or `1` on every such sample while keeping (12).
- **Fixed `y`.** Exact halving reduces the count to odd cores weighted by `1 + ⌊log₂(X/m)⌋`. Theorem 100.6 programs any limiting smooth fraction through an irrational-rotation interval in the exponent of 3.
- `[H]` For the unedited maps the fixed-`y` frequencies remain undetermined.

---

## Exact census through `10^7` `[C]`

All starts `1 ≤ n ≤ 10^7` were resolved in three shortcut maps, with zero unresolved starts:
- `3x−1` (cycle minima `1, 5, 17`);
- `3x+1` planted at `109 → 7`, `167 → 31`, `133 → 37` (cycles `1`, `109`);
- `3x+1` planted at `1009` (offsets 7 at `1009, 1517, 5129, 7697, 11549`; 19 at `13003`; 31 at `17327, 7327, 5503, 4135`; 37 at `9757, 3109, 2341, 1765, 1333`), giving cycles `1`, `1009`.

The 105 integer entries were recomputed by an independent implementation. Smooth columns use `P⁺(1) = 1`; `Ω = 2` includes prime squares; `χ_p` are Legendre symbols and `χ₄` is the nontrivial character mod 4.

| basin | size | Möbius | Liouville | primes | `Ω=2` | 5-sm | 7-sm | 11-sm | 29-sm | 100-sm | `χ₃` | `χ₄` | `χ₅` | `χ₇` | `≤10⁶` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| minus 1 | 3273791 | 1095 | 985 | 217145 | 624100 | 243 | 674 | 1399 | 12224 | 88894 | −33 | −550 | 223 | 3168 | 327679 |
| minus 5 | 3244985 | 156 | −157 | 216065 | 617874 | 277 | 713 | 1510 | 12305 | 87454 | 833 | 1535 | −9 | −3278 | 323351 |
| minus 17 | 3481224 | −214 | −1670 | 231369 | 662350 | 248 | 768 | 1611 | 13098 | 93534 | −799 | −985 | −214 | 111 | 348970 |
| 109-map, 1 | 6518632 | −696 | −2104 | 433664 | 1241396 | 544 | 1532 | 3255 | 24793 | 175533 | −348 | −2353 | 142 | 1344 | 651028 |
| 109-map, 109 | 3481368 | 1733 | 1262 | 230915 | 662928 | 224 | 623 | 1265 | 12834 | 94349 | 349 | 2353 | −142 | −1343 | 348972 |
| 1009-map, 1 | 9490903 | 1246 | −647 | 630560 | 1807372 | 755 | 2089 | 4380 | 35853 | 256645 | 88 | 599 | −113 | −1077 | 949417 |
| 1009-map, 1009 | 509097 | −209 | −195 | 34019 | 96952 | 13 | 66 | 140 | 1774 | 13237 | −87 | −599 | 113 | 1078 | 50583 |
| all | 10000000 | 1037 | −842 | 664579 | 1904324 | 768 | 2155 | 4520 | 37627 | 269882 | 1 | 0 | 0 | 1 | 1000000 |

These tables make no inference about inputs above the cutoff.

---

## Control audit

| Control | Finding |
|---|---|
| `3x−1` | Negative drift, joint dyadic Haar, coalescence, charging and orthogonality all survive. Cycles 5 and 17 coexist with every test here. |
| `3x+5` | The bounded term changes gcds only boundedly. The 187-cycle passes the charge checks. |
| `5x+1` | Embeds exactly as a positive class of a negative-drift joint table. The short-time contraction used in (10) fails for it. |
| Carry-free `𝔽₂[t]` | Height, real order, prime number theory and carry positivity do not transfer. |
| Power ray, W8 | The power ray refutes pointwise fresh-prime growth. W8 fails the odd-slot permutation, so joint-table conclusions do not apply to it. |

**Gate decisions.**
1. **FAST-KILL.** Finite AP or residue locks forcing expansion on a joint table (all-even cycle). Linear-complexity parity escapes (Theorem 99.4).
2. **FAST-KILL.** Support, radical and ABC growth laws as separators of `3x+1` from positive sparse escapes (Theorem 99.7 satisfies them all). Pointwise `P⁺ → ∞` and eventual primitive divisibility.
3. **FAST-KILL.** Uncentered `n^{it}` vanishing, `μ`/`λ`/real-weight bias as second-basin detectors, and fixed positive-power smoothness separation.
4. **Surviving `[H]`.** Remove RH from (13) at intermediate densities, or construct a sub-budget map with prime separation. Exhibit or exclude an escaping integer in a finite joint table.

---

## Errata absorbed (Wave 111 referee)

- `E1` Theorem 100.3 stated for unimodular complex `g`; Corollary 100.3′ added (real weights decouple, so no `±1` version).
- `E2` Theorem 99.4 hypothesis made exact (finite set of pairs, bounded `r_j`); Weaver title corrected; sketch status recorded.
- `E3` Halász input re-sourced to GHS Cor. 1.2 with the `|t| ≤ X` window argument.
- `E4` Theorem 99.3 stated for joint tables, with the `D = 6` counterexample; the progression lemma proved in `G`.
- `E5` Negative drift added to the dyadic first-return remark.
- `E6` (7) attributed to MR16 Thm 1; MR-II Def. 1.6 is on p. 6, Thm 1.7 on p. 7.
- `E7` Merge √-bound pinned to Thm 13.19, with the Leen credit.
- `E8` Evertse via Lagarias–Soundararajan §1, p. 6.
- `E9` Selberg and Banks–Sinha forms quoted.
- `E10` Thin-window sparsity remark (Theorems 99.7 and 100.6).
- `E11` Internal cross-references fixed.
- `E12` Unrefereed ABC link and local paths removed.
- `E13` "Tend to 0", not "vanish identically".
- `E14` Exhaustive `D = 6` minimality certificate added.

---

## Reproduction

`[C]` Independent cross-model referee suite (Wave 111):
- `182/182` exact checks in `4.2 s` and `45 MB`, using only the standard library.
- An independent C recount of the `10^7` census (`1.9 s`, `50 MB`), matching all 105 integer entries.

The suite covers:
- the `D = 3, 6, 10` tables, the dilution family and general embeddings;
- exhaustive `D = 2, 4, 6` minimality and the `D ≥ 8s` identities;
- the count table for `D ≤ 4`, and reverse uniqueness and all-even cycles on 12 joint tables;
- an independent power-ray construction and orbit replay;
- exact carry, bound and charge checks with all ten arithmetic rows;
- the binary phase extremality behind `1/π`;
- fresh exact `3x ± 1` basin arithmetic at `2·10⁵`;
- routing invariants with 604 explicit routes, and the coalescence counts.

The Stage-1 pipeline was also replayed byte-identically, with `5/5` checksums.
