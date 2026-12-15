# Dossier #17 · Two-adic Mahler layers and additive structure of exact Collatz levels

**Status:** Stage-2 CERTIFIED WITH ERRATA (errata E1–E11 absorbed). `[P]` paper proof, `[C]` finite exact computation, `[R]` attributed input, `[H]` open step. No kernel verification. `Collatz.Conjecture` remains **open**.

## 0. Conventions and attribution

`T(2x)=x`, `T(x)=(qx+d)/2` on odds, `q∈{3,5}` unless stated, `d` odd. `e=v₂(q−1)`, `r₀=q^{−1}`, `u=−d/q`, `δ=r₀−1`. The forward code `Φ` (parity word, low bit first) is Lagarias' `Q_∞`, i.e. the inverse of the Bernstein–Lagarias conjugacy; its inverse is
`Ψ(w)=−dΣ_{i≥1}2^{l_i}q^{−i}` for `w=Σ2^{l_i}`, `l_1<l_2<⋯`, which is the Bernstein–Lagarias map. Both are isometries of `ℤ₂`.

**[R]** Bernstein–Lagarias, *The 3x+1 conjugacy map* (Canad. J. Math. 1996), for the conjugacy and solenoidal = isometric. **[R]** rStation paper 304 v1, Theorem 1: `v₂(a_n(f))≥⌊log₂((4n−1)/3)⌋+e` for `f∈{Φ,Ψ}`, with equality at `n=3·2^{k−1}` and the tail minimum. This is the lower-layer inequality of Theorem 17.1 and eq. (7) on the unit ball. Theorem 4 of the same paper gives a half-cube sum of Ψ. Nowhere-differentiability is classical (Müller 1991). rStation paper 347 is background for max/min-over-lifts operators. No priority is claimed for these inputs.

Sections (1): `Ψ(a+2^hz)=Ψ(a)+2^hq^{−pc(a)}Ψ(z)`, `Φ(x+2^hz)=(Φ(x) mod 2^h)+2^hΦ(T^hx+q^{K_h(x)}z)`. Rooted van der Put: `c_n(Ψ)=−d2^mq^{−pc(n)}`, `v(c_n)=m` for both maps (`n=2^m+t`).

## Part I · Mahler layers

### Theorem 17.1 (101.1) · Minimal layer and its equality sets [P][R]
`a_0=a_2=0`, `v(a_1)=0`. For `m≥1`, `n=2^m+t`: `v(a_n)≥m+e` **[R: rStation 304 Thm 1]**, and the inequality is strict for `t>2^{m−1}`. **New:** for Ψ, equality holds **iff** `t=2^{m−1}`. For Φ, equality holds iff `⊕_{j⊆t}b_{m−1}(Φ(j))=1` (submask XOR).
*Proof.* Compatible `H` satisfy `v(Δ^nH)≥⌊log₂n⌋`. Reducing `D_m=E^{2^m}−1` gives `2^{−m}a_{2^m+t}(H)≡Δ^t(h_m+h_{m−1})(0) mod 2`. With `Ψ=u(id+δG)` and `Φ=u^{−1}id−δG∘Φ`, the `h_m` count low ones mod 2; expand `(E−1)^t` mod 2 over submasks. ∎ [C: all shells `m≤12`, 16 `(q,d)` pairs, both maps.]

### Theorem 17.2 (101.2) · Powers, localization, forward offsets [P][C]
(4) `v(a_{2^m})=m+e+1` for `m≥2`, both maps, every odd `q,d`. Inverse excess `v(a_{2^m+1}(Ψ))−m` (q=3,5): `2e+1` for `m>e+1`; `e,e+1` at `m=1,2`; `6` at `q=5,m=3`. Small identities `a_3(g)=2δ`, `a_5=12a_3`, `a_9=(72δ+352)a_3` with `g=Ψ/u`.
**Localization (5):** `2^{−m}Δ^{2^m}H≡2^{−m}D_h^{2^J}H (mod 2^J)` for compatible `H`, `m≥J≥3`, `h=m−J`. **Rule (6)** decides `v(a_{2^m+t})≥m+J` from `2J` local bits.
**Forward `2^m+1` excesses [C]** (initial values `m<J`, then cyclic from `m=J`):

| q,d | initial | J | cycle |
|---|---|---:|---|
| 3,1 | 1,2,1 | 4 | 3,1,2,1 |
| 3,−1 | 1,1,1 | 4 | 1 |
| 3,5 | 1,6,5,1,3,2 | 7 | 1,4,4,1,3,2,1,4,5,1,3,2,1,4,4,1,3,2,1,4,6,1,3,2 |
| 5,1 | 2,2,3 | 4 | 3,3,2,2,3 |

These are certified for all `m` by a finite-state congruence certificate (state `(T^h1,q^{K_h(1)} mod 2^{2J})`) and independently confirmed by direct binomial sums through `m=25` (`m=27` for (3,5)).

### Theorem 17.3 (101.3) · Terminating inverse bound and separated bits [P][C]
For `n≥3`, `b=⌊log₂(n+1)⌋`: `(−1)^na_n(g)≥n−2>0` and `v(a_n(Ψ))≤n−1+⌊log₂(nq^{b−1})⌋`. In particular `a_n(Ψ)≠0`. If `n` has `w` set bits with consecutive gaps `≥J+1`, `J=ew+2`, and top index `m≥J`, then `v(a_n(Ψ))=m+ew+1`, so the excess is unbounded.

### Theorem 17.4 (101.4) · Popcount bound and Fibonacci/linear equality language [P][C]
For every odd `q≥3`, odd `d`, `n=2^m+t≥2`, `w=pc(n)`:
`v(a_n(Ψ))≥m+e+w−2`. Equality requires leading bits `11`, and then holds iff
- `q≡3 (mod 4)`: the word after deleting the first leading 1 has no two adjacent ones;
- `q≡1 (mod 4)`: the ones form one initial run (`t=2^m−2^j`, `0≤j<m`).

Equality counts per shell are `F_m` (`F_1=F_2=1`) and `m`. Proof via `g(x)=x+Σ_{|S|≥2}2^{max S}δ^{|S|−1}B_S(x)`, the generating function `Σa_n(B_S)z^n=Π_{i∈S}z^{2^i}/((1+z)^{2^i}+z^{2^i})`, the cost count `m+e+w−2+(I+c−m)+(e−1)(|S|−2)`, and the parity cancellation of tilings. [C: `m=1..12`, `q∈{3,5,7,9,11,13,17}`.] The bound is inverse-specific: forward `q=3,d=1,n=11` has valuation 4 < 5.

### 17.5 · Balls, regularity, Monna geometry [P][R]
(7) For `D≥1`, `m=⌊log₂(D+1)⌋`, on every ball `a+2^lℤ₂`: `inf_{deg P≤D}‖f−P‖=2^{−l−m−e−1[D+1>3·2^{m−1}]}` (`2^{−l}` for `D=0`). The unit-ball case is rStation 304's tail minimum; transport uses (1). The Mahler `B^α_{∞,∞}` range is `[0,1]` and the `C^α` range is `[0,1)`. Schikhof divided differences of order `≥2` are unbounded on every ball.
**Monna:** the graph has box and Hausdorff dimension 1 with `1≤𝓗^1≤√2`. With `L=e+2`, every cylinder contains a jump of rescaled size `≥2^{−L}`, so total variation is infinite and `p`-variation is finite exactly for `p>1`.

### 17.6 · Walsh, correlations [P][C]
Bit `j` is supported on masks with top bit `j`. For `d≡1 mod 4`, `j≥2`, every top-mask coefficient has valuation exactly `1−j`. For `q=3,d=−1`, `j≥3`, exactly half have valuation `2−j`. Cyclic Fourier: odd frequencies have valuation `1−j−2^{−j}`. Monna correlation `ρ=3Σ4^{−j−1}R_j`, partial sums through `j=12` (error `≤4^{−13}`):

| q,d | ρ₁₃ | supports at bit 12 (fwd, inv) |
|---|---|---|
| 3,1 | 133482221895/2³⁷ | 4096, 4096 |
| 3,−1 | 25531853157/2³⁵ | 3991, 3966 |
| 3,5 | 132512666997/2³⁷ | 4096, 4096 |
| 5,1 | 106863041073/2³⁷ | 4096, 4096 |

### 17.7 · Haar is weaker than isometry; the H3* control [P][C]
A finite odd-slot table is isometric iff `d_x≡d_y mod 2^{v(x−y)+1}`. No finite Haar table with fixed odd `q>1` is differentiable at any point. **H3\*** (offsets `7,5,1,7` on `1,3,5,7 mod 8`) is Haar and sharply 2-Lipschitz, and has no global inverse (`−7,−5` both have code `−1`). Its forward layer is `v(a_{2^m+t})≥m−1`, with last equality at `2^{m+1}−3`. Its terminating-word inverse `I` has `v(a_n(I))=1` exactly for `n∈{3·2^l−1,2^{l+2}−1}∖{2}`, so no continuous section extends `I`. Exact van der Put rules hold for both directions. The forward `ρ₁₃=116656967601/2³⁷` (error `≤2^{−13}`).

### 17.8 · Periodic probes; FAST-KILL 101 [P][C]
For `y=−w/(2^S−1)`: `Ψ_d(y)=dQ/D`, `Q=Σ2^{l_i}q^{K−i}`, `D=2^S−q^K`. `Ψ_d=dΨ_1`, so inverse valuations are sign- and unit-invariant. Every cylinder contains rational periodic points of both signs and, for `+1`, positive nonintegral ones. Finite 2-adic tests cannot isolate a positive integral cycle.

## Part II · Exact positive levels `A_k=T^{−k}(r)`

Models `(q,d,r)` with period and low-first word: `(3,1,1)` 2/1; `(3,−1,1)` 1/1; `(3,−1,5)` 3/3; `(3,−1,17)` 11/239; `(3,5,187)` 27/8018879; `(5,1,1)` 5/3. Recursion: `A_{k+1}=2A_k⊔{(2x−d)/q: x∈A_k, 2x≡d (q), 2x>d}`; `max A_k=r2^k`. The overlap `|A_k∩2^jA_k|` is nonzero iff `P|j`.

### Proposition 17.9 (102.1) · Uniform Bellman bounds [P][C]
Upper/lower operators over the `q` lifts on units mod `q^h` give, uniformly in the starting unit, `cL_z^n≤` (z-weighted unit paths) `≤CU_z^n`:

| q | h | z | L_z | U_z |
|---:|---:|---|---|---|
| 3 | 8 | 1 | 1.3312 | 1.3364 |
| 3 | 8 | 1/2 | | 1.1668 |
| 3 | 8 | 5/8 | | 1.2086 |
| 3 | 8 | 4/3 | | 1.4700 |
| 3 | 8 | 13/10 | 1.4267 | |
| 5 | 9 | 1 | 1.1972 | 1.2053 |
| 5 | 9 | 6/5 | | 1.2666 |
| 5 | 6 | 1/2 | | 1.1007 |

Hence `cL^k≤N_k≤CU^k`. For any `B⊂A_k` with `|B|≥2^{ck}`: `|BB|=|B|^{2+o(1)}` and `E^×(B)=|B|^{2+o(1)}`.

### Theorem 17.10 (102.2–102.3) · Sumset exponents [P][C]
For all five ternary models, for sums and differences,
`1−(log₂3)/6 ≤ liminf k^{−1}log₂|A_k±A_k| ≤ limsup ≤ 0.758`.
The upper bound uses a two-scale height cut with `(a,b,s)=(310,207,483)/1000`, `z=1/2,5/8`. The lower bound uses the homogeneous block `(l,s)=(300,50)` mod `3^7` with `D=2838241707155452169234063017436767` (`D²3^{50}>2^{300}`, so `δ>1/2`), a discretized projection-entropy estimate for independent Frostman clouds, and dense tree-realized slopes `2^{jP}q^{−v}`. The block bound is a minimum over all units, so it is root-independent; no fixed-root `4/3` asymptotic is used.
**Truncated exponent:** if `X_k→∞` and `limsup k^{−1}log₂X_k≤1−(log₂3)/6`, then `|A_k(X)±A_k(X)|=X^{1+o(1)}`.

### Theorem 17.11 (102.4–102.5) · Additive energy [P][C]
For the five ternary models and all large `k`: `N_k^{2.51}≤E^+(A_k)≤N_k^{3−ε}` (in particular `N_k^{2.46}≤E^+`). The lower bound comes from `x^{−1/4}`-weighted octave Cauchy–Schwarz with `L_{13/10}`. The upper bound comes from bit-block conditional entropies: a near-cubic energy forces coset laws whose free high bits make half the parity digits odd, contradicting (10) through (14). `E^+≤N_k^{3−ε}` also holds for `(5,1,1)`.

### 17.12 · Conditional sharp formula [P under H]
Under uniform tilted growth (weight `2^{n(log₂(1+z/q)+o(1))}` uniformly for `0<z≤1`), the `q=3` sumset rate equals the max–min formula (15), numerically ≈ 0.7549, and the `q=5` rate is `2log₂(6/5)`. *Note (non-load-bearing):* a later, not yet refereed, manuscript (Continent 105) claims to prove this hypothesis on `0<z≤q/(q−1)` and evaluates (15) ≈ 0.7549175611.

### Theorem 17.13 (102.6) · Exponential sums [P][C]
`S_{k+1}(α)=S_k(2α)+q^{−1}Σ_{j<q}e(−d(α+j)/q)S_k(2(α+j)/q)`, `S_k(1/2)=2N_{k−1}−N_k`, `∫|S_k|^4=E^+`. On the complement of arcs of radius `2^{−k+o(k)}` about rationals of height `2^{o(k)}`, `sup|S_k|/N_k=1−O(2^{−ck})`. On compact strips away from `‖dα‖=0` (from `ℤ` for `q=5`) the supremum is of constant order and `<1`. At `(3,1,1)`, `3∉A_k+A_k` for every `k`.

### Theorem 17.14 · FAST-KILL 102: all-depth root invisibility [P][C]
Two halving rules with odd offsets in `{1,7,…,43}` (color = odd part mod 3; non-black: least offset with `v₂(3x+d)=2`, exceptions `7,13,19↦43,25,7`; black: valuation 3 vs 1) have **identical** labeled levels at 1 for every `k`, hence identical `S_k(α)`. One rule has only bounded orbits; the other has exponentially escaping black orbits.

## Census and reproduction [C]
Depth-34 tree census (84 rows: six models × depths 28–34 × full/`⌊r2^{k/2}⌋`-truncated) of `N`, `|A±A|`, `E^+`, `|AA|` and `E^×`; depth-34 major arcs; spectra for `0≤n≤4096`. The reproduction bundle uses `ulimit -v 240000`, `timeout 12s` per job, 128-bit integer arithmetic, and SHA-256 manifests. Stage-2 replay: 68/68 checksums, 555/555 shards byte-identical. Independent referee code: about 2.2 million exact checks, 0 failures.

## Gaps
- **G1:** an unconditional all-index finite upper valuation formula for Φ.
- **G2:** the exact full-level sumset/energy rates (conditional on tilted growth here) and effective-scale minor-arc estimates.
- **G3:** any implication for reachability of a particular positive integer. No exclusion of nontrivial cycles or divergent orbits follows (meta-barriers F1, F2, F4, F5a, F7, F10).
