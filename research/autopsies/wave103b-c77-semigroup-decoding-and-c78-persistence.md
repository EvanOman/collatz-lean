# Wave 103B Autopsy · Continents 77 & 78 (`Tests 104–105`): Numerical-Semigroup `⟨K, S - K⟩` Residual Dictionary, Levin Sparse Congruence, Nearest-Integer Cyclic Decoding, & Weighted Orbit-Window Persistent First Homology

**Status:** `[P][C][R]` — **Continent 77 (`Test 104`):** banks **FIVE** major exact theorems on coprime critical signatures — (1) exact normalized semimodule bijection for `Γ = ⟨K, S - K⟩` and `H(t) = 1 + (t - 1) ∑_{i ∉ E} t^i`, (2) zero-prior typicality theorems **`q/K → ∞`** and **`b ≥ (c - ε) K`** whp (`c = γ \log_2 γ - (γ - 1)\log_2(γ - 1) ≈ 0.949956`), (3) **Folded Norm Bound** breaking Wave 102B's short-binomial ceiling (excluding ALL trinomials and a dense linear-`q = b` family reaching `R → 3`), (4) **Levin Sparse Congruence Lemma** resolving exceptional cosets (`\log M = o(K)` for every bounded-`q` family and every bounded positive-weight decoding family `1 ≤ h_c ≤ h_0`), and (5) **Sharp One-Sided Record Theorem** (`h_c ≥ 3` for all nonintegral one-sided record cycles) — while **fast-killing** positive-weight decoding as a zero test (`h_c = 0 ⟺ d = 1` is logically compatible with arbitrary `d > 1 ⟹ h_c ≥ f(K)`). **Continent 78 (`Test 105`, FAST-KILLED):** proves the **Exact Weighted-Window Persistence Theorem** (`b_* = 2`, `2^p ≤ d_* ≤ \sqrt{2} \cdot 2^p` on `3n + 1` cycles with sharp pure-halving equality), shows polynomial filling `H_1(X_{B^A}[B, N]) = 0` is circular (`⟺ FiniteCycles`), and builds an **exponential (`2^{⌊K/3⌋ - 2}`) wide-cycle (`R → 2^{4/3}`) bounded-offset integer adversary** (`d_j ∈ {7, 13, 19, 25, 31, 37, 43}`, stitchable into a single `O(\sqrt{X})`-edit rule preserving any finite prefix) defeating blind polynomial filling for every `A > 0`. Zero Lean written (per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).

> **Epistemic markers:** `[P]` paper proof verified by exact algebra; `[C]` exact integer/rational/polynomial computation; `[R]` cited literature; `[H]` open gap. All step counts use the shortcut map (contracting forced halvings after odd steps), preserving the reach-1 question on frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean).

---

## 1. Continent 77 · Residual Semimodules, Typicality, Folded Norms & Cyclic Decoding (`Test 104`)

### 1.1 Exact `⟨K, p⟩` Semimodule Boundary Dictionary `[P]`
Let `w = (a_0, \ldots, a_{K-1})` (`a_i ≥ 1`), `A_j = ∑_{i < j} a_i`, `S = A_K`, `p = S - K`, `D = 2^S - 3^K`, `Q = ∑_{j < K} 3^{K-1-j} 2^{A_j}`, `M = \gcd(|D|, Q)`, `d = |D|/M`, and let `b = \deg B` be the noncyclotomic degree of the residual polynomial `H(t)`. Assume `0 < p < K` and `\gcd(K, p) = 1`.

Set `e_j = K A_j - S j`, `m = \min_j e_j`, `z_j = e_j - m`, `W = \max_j z_j`. Then `z_{j+1} - z_j = K(a_j - 1) - p` cyclically, the `z_j` cover each residue mod `K` exactly once, and their upward `K`-rays form a normalized **semimodule `E`** of the numerical semigroup `Γ = ⟨K, p⟩` (`0 ∈ E`, `E + K ⊆ E`, `E + p ⊆ E`). Note `E` need not be additively closed (e.g. `{0, 1} ∪ [3, ∞)` at `(5, 3)` omits `1 + 1`).

Conversely, every normalized `Γ`-semimodule uniquely recovers a necklace (with rotation fixed by `0 ∈ E`) via `a_j = 1 + (z_{j+1} + p - z_j)/K ≥ 1`. Writing `F(t) = ∑ t^{z_j}` and `G_K(t) = (1 - t^K)/(1 - t)`:
- Minimal irredundant `Γ`-generators of `E` are precisely `z_{j+1}` with `a_j > 1`.
- Exact polynomial identities:
  $$(1 - t^p) F(t) = \sum_{a_j > 1} (t^{z_{j+1}} - t^{z_j + K(a_j - 1)}), \qquad H(t) = \frac{F(t)}{G_K(t)} = 1 + (t - 1) \sum_{i \notin E} t^i.$$
- Hence `H` has alternating nonzero `±1` coefficients starting and ending at `+1`, `H(0) = H(1) = 1`, conductor `L = \deg H = W - K + 1`, support `q = 1 + 2 \#\{\text{gap intervals}\}`, every gap interval has length `< p`, and **`L ≤ p(q - 1)/2`**.
- For `2 ≤ L ≤ p`, any subset of `[1, L - 2]` together with `L - 1` is legal, giving `\binom{L - 1}{q - 2}` choices at odd support `q`. In particular **every trinomial is `1 - t^u + t^L` (`1 ≤ u < L ≤ p`)**.
- For `α S + β K = 1`, `τ = 3^α 2^β \bmod |D|` satisfies `τ^K ≡ 2, τ^S ≡ 3 \pmod{|D|}`, `(τ - 1) G_K(τ) ≡ 1`, and **`M = \gcd(|D|, H(τ))`**.

### 1.2 Exact Real Witnesses & Compressed Joint Law `[P][C]`
Exact replay of primitive odd `3n ± d` cycles (`m_8 = ⌊10^8 \mathcal{M}(B)⌋` certified via integer factorization and enclosing root balls):

| Offset, `X_{\min}` | `K, S` | Odd max/min | Minimal generators | `L, q, b` | Cyclotomic part | `m_8` | `M` |
|---|---:|---|---|---|---:|---:|---:|
| `+5`, `187` | `17, 27` | `2773 / 187` | `0,3,7,8,16,31` | `50, 23, 46` | `\Phi_{12}` | `195627913` | `1015513` |
| `+5`, `347` | `17, 27` | `3397 / 347` | `0,7,14,16,42,45,49` | `40, 23, 40` | `1` | `196000339` | `1015513` |
| `+29`, `3811` | `41, 65` | `2277097 / 3811` | `13` generators (`0..320`) | `338, 131, 338` | `1` | `296154465` | `14499716215459201` |
| `-1`, `17` | `7, 11` | `91 / 17` | `0, 5` | `11, 7, 11` | `1` | `142746671` | `139` |
| `+851`, `4109` | `31, 50` | `150511 / 4109` | `12` generators | `131, 63, 131` | `1` | `271275037` | `597210940727` |
| `+851`, `4193` | `31, 50` | `84739 / 4193` | `15` generators | `102, 43, 102` | `1` | `242790244` | `597210940727` |
| `+31727`, `78865` | `23, 37` | — | `0,2,19,32,34,43` | `134, 59, 134` | `1` | `224436092` | `1364635` |

A finite generating circuit `P_{ij}(X) = X^{m_{ij}} ∑_{a ≤ j} P_{i-1, a}(X)` encodes every non-Christoffel gap mask exactly once (`N = \binom{S}{K}/S - 1`). Exact `(L, q)` totals and trinomial breakdowns:

| `K, S` | `N` | `∑ L` | Median/max `L` | `∑ q` | Max `q` | Trinomials (`b=0` / `b=L`) |
|---|---:|---:|---:|---:|---:|---:|
| `17, 27` | `312,454` | `15,071,738` | `47 / 144` | `7,430,500` | `71` | `45` (`5` / `38`) |
| `23, 37` | `165,056,399` | `14,194,500,276` | `83 / 286` | `5,708,226,599` | `109` | `91` (`7` / `80`) |
| `31, 50` | `608,118,867,663` | `88,734,143,264,968` | `141 / 540` | `40,417,902,291,535` | `287` | `171` (`9` / `154`) |
| `41, 65` | `6,113,392,816,333,319` | `1,385,679,725,803,833,182` | `219 / 920` | `552,034,891,848,277,487` | `407` | `276` (`12` / `248`) |

At `K = 17`, all `312,454` masks occupy `2,191` `(L, q, b)` bins with `∑ b = 14,943,938`, `288,653` full-degree (`b = L`), and only `84` purely cyclotomic (`b = 0`). At `12` deterministic quantile ranks per signature (`K = 17, 23, 31, 41`), `47/48` are full-degree (`b = L`), with `m_8 ∈ [1.749, 3.133] × 10^8`.

### 1.3 Zero-Prior Typicality Theorems `[P]`
1. **Sliding-Window Support Law (`q/K → ∞` whp):** For `h = (-p)^{-1} \bmod K ∈ [1, K - 1]`, `u = (hp + 1)/K`, and cyclic sums `T_j = ∑_{i=j}^{j+h-1} (a_i - 1)`,
   $$q = \sum_j |T_j - u|, \qquad q_{\max} = h(p - u) + (K - h) u.$$
   Along coprime critical signatures `K → ∞`, `r = \min(h, K - h) → ∞` (by irrationality of `\log_2 3`), the marginal two-binomial window law has peak atom `O(r^{-1/2})`, and hence **`q/K → ∞` in probability** under the uniform word law.
2. **Linear Noncyclotomic Degree (`b ≥ (c - ε) K` whp):** With `γ = \log_2 3` and `c = γ \log_2 γ - (γ - 1)\log_2(γ - 1) ≈ 0.949956`:
   - Negative pairwise covariance on a grid of `O(K^{1/4})` sites gives `L = O(K^{7/4})` with probability `1 - O(K^{-1/4})`.
   - Using `\varphi(n) ≫ n^{4/5}`, the number of cyclotomic products of degree `≤ X = O(K^{7/4})` is `\exp(O(K^{35/36})) = \exp(o(K))`.
   - Since signs alternate from `+1`, **`H \bmod 2` uniquely recovers `H`**, leaving `≤ 2^{m + 1}` monic binary reductions of `B` of degree `≤ m`. Comparing against `N = 2^{cK + o(K)}` proves **`b ≥ (c - ε) K` whp** (even conditioned on `R > 2.23`, since `|\log_2 R - W/K| ≤ |S - Kγ|`).

### 1.4 Breaking the Short-Binomial Ceiling: Folded Norms & Dense Linear-`q = b` Exclusion `[P][C][R]`
- **Folded Norm Bound `[P]`:** For ANY relation `B_0 τ^n = A_0` (`A_0 ≠ B_0` positive coprime `2, 3`-powers, `n > 0`) and monic `J = ∑ c_i t^i` with `J(0) = 1`, `\deg J = l`, `M ∣ J(τ)`, `ρ = (A_0/B_0)^{1/n}`:
  $$M^2 \le B_0^{2l} \left(\sum_{r < n} \rho^{2r} \left|\sum_{j \ge 0} c_{r + jn} (A_0/B_0)^j\right|^2\right)^n$$
  (by Sylvester resultant, character orthogonality after folding, and AM–GM — **no `l < n` restriction**!).
- **All Trinomials Excluded (`R → 3`) `[P][C][R]`:** Taking `n = K`, `J = H = 1 - t^u + t^L` (`L ≤ p`) gives `M^2 ≤ 2^{2p} 3^K` (limiting base `4^{γ - 1} = 9/4 < 3`). Combined with Baker–Wüstholz (`\log |D| = K \log 3 + O(\log K)`), this excludes **all trinomials** for all large critical `K` (and exact first norms exclude every trinomial at `K = 17, 23, 31, 41`, where `\max M = 71, 5, 851, 551`), reaching limiting rational span **`R → 3`**.
- **Dense Full-Degree Linear-`q = b` Family Excluded (`R → 3`) `[P][C]`:** For odd `3 ≤ l ≤ p`, `H = ∑_{i=0}^{l-2} (-t)^i + t^l` has `q = b = l` (only unit-circle root of `J = (1+t)H = 1 - t^{l-1} + t^l + t^{l+1}` is `-1`, simply) and `K`-norm `M^2 ≤ (1 + 3 \cdot 4^{(l+1)/K})^K`, limiting base `31/4 < 9` for `l = p + O(1)`, excluding a linear-generator, linear-`q = b`, `R → 3` family (`M = 1, 1, 23, 1` at `K = 17, 23, 31, 41`).

### 1.5 Levin Sparse Congruence Lemma (Exceptional Cosets Resolved) `[P][R]`
Using Levin's fixed-polynomial gcd theorem (Levin–Wang, *arXiv:1902.09109*, Thm 1.1) on `(2^ℤ 3^ℤ)^r`:
- **Sparse Congruence Lemma `[P]`:** Along coprime critical pairs (`U = 2^S 3^{-K}`), if `m_0 ∣ |D|`, `\log m_0 ≫ K`, and `m_0 ∣ ∑_{i=1}^t c_i X_i` in `ℤ[1/6]` (`t, c_i` fixed nonzero integers, `X_i = 2^{A'_i} 3^{B'_i}` with `O(K)` exponents), then on an infinite subsequence the indices partition into blocks with `X_i / X_{i_0} = C_i U^{n_i}` (`C_i ∈ 2^ℤ 3^ℤ`, `n_i ∈ ℤ` fixed) and `∑_{\text{block}} c_i C_i = 0`. *(Proof minimizes the rank of `⟨U, X_i⟩` modulo constants, writes `U = c Y_1^a` with `\gcd(a, u, v) = 1` forcing `f = c Y_1^a - 1` irreducible over `ℚ`, rules out exceptional torus cosets by minimal-rank character independence, and reduces mod `f`.)*
- **Real Comparison at `r = 2^{1/K}` (`\log M = o(K)` for all bounded-`q` families) `[P]`:** Lifting `J(τ)` (`O(1)` support and coefficients, `\deg J = O(K^2)`) gives `|J(r)| / r^{\deg J} = O(|S - Kγ|/K)` from block cancellation. Since `H(r) ≥ 1`, this forces **`\log M = o(K)` (`d = |D|^{1 - o(1)}`) for EVERY bounded-`q` family**, and for any `J = T H` (`T ≥ 0`, `L = O(K)`), dropping `L = O(K)` along `S - Kγ → 0`. (Still nonquantitative and subject to Test 36's fixed-rank wall on generic growing `q`.)

### 1.6 Nearest-Integer Cyclic Decoding & Kill Verdict (`Test 104`) `[P][C]`
On `S` shortcut steps (`2 x_{i+1} = p_i x_i ± η_i`, `p_i = 1 + 2 η_i`), let `n_i` be the nearest integer to `x_i = X_i / d`, `ε_i = x_i - n_i`, `r_i = d ε_i`, and define decoding defects `c_i = 2 n_{i+1} - p_i n_i ∓ η_i = (p_i r_i - 2 r_{i+1})/d ∈ \{0, ±1, ±2\}` with Hamming weight `h_c = \#\{i : c_i ≠ 0\}`:
- **Denominator-`5` Rigidity `[P]`:** Every reduced-denominator-`5` cycle has `S - K` even and exact weight `h_c = (S + K)/2` (verified on `187` and `347`: both `h_c = 22` at `(17, 27)`).
- **Small-Denominator Floor `[P]`:** With `V = (d - 1)/2 > 0`, `h_c ≥ \max(\lceil S/(1 + \lfloor \log_2 V \rfloor) \rceil, \lceil K/(1 + \lfloor \log_3 V \rfloor) \rceil)`.
- **Sharp One-Sided Record Theorem `[P][C]`:** On any one-sided record signature (`3^j / 2^a ∉ (1, P)` for `0 < j < K`, no coprimality needed), every nonintegral cycle has **`h_c ≥ 3`**. Sharp at upper one-sided record `(17, 27)` (`h_c = 3`, `d = 5,077,565`); fails at non-records `(6, 10)`, `(10, 16)`, and lower `(14, 22)` (`h_c = 2`).
- **Bounded Positive Weight Forces `d = |D|^{1 - o(1)}` `[P]`:** Cutting in a longest clean gap gives `C = ∑_{c_i ≠ 0} c_i 2^i 3^{k_i} = -D ε_0` (`0 < |C| < |D|/2`, `\gcd(C, D) = M`); diameter `≤ S - S/h_0 + O(1)` forces `n = 0` in the Sparse Congruence Lemma, giving `C = 0` contradiction unless `\log M = o(K)`.
- **Typical Linear Weight `[P]`:** Since `x_{\min} ≤ K/(3 Λ) = \operatorname{poly}(K)`, `(n_0, \{c_i\})` uniquely determines the word, so weight `≤ δ S` covers exponentially few necklaces (`\operatorname{poly}(K) ∑_{j ≤ δ S} \binom{S}{j} 4^j ≪ \binom{S}{K}/S`).
- **Exact Exhaustive Census (`K = 3..19`, both sides) & Witnesses (`K = 20..41`) `[C]`:** Exhaustive scan of all `\binom{S - 1}{K - 1}` odd-rooted compositions through `K = 19` (`S = 31`, independently cross-checked in Python through `K = 12`) confirms primitive upper minimum `h_c ∈ [2, 6]` (at `K = 12`, all `6` upper roots attaining `h_c = 4` are imprimitive; primitive min is `5`; at `K = 16`, primitive min is `6` with `39` necklaces). Upper `d_{\min}` witnesses through `K = 34` + targeted `K = 38, 41` have `h_c = 20..42`.
- **Kill Verdict (`Test 104` — Positive-Only Defect Bounds) `[P]`:** `h_c = 0 ⟺ d = 1` (integral cycle). Any bound of the form `d > 1 ⟹ h_c ≥ f(K)` (even linear `f`) is logically compatible with `d = 1, h_c = 0`; `3n - 1` controls (`5, 17`) attain `h_c = 0`, and rescaling `d` back into `3n + d` makes every scaled control integral with `h_c = 0`. Thus positive-weight decoding cannot rule out integer cycles without an independent integrality obstruction.

---

## 2. Continent 78 · Weighted Orbit-Window Persistent First Homology (`Test 105`, FAST-KILLED)

### 2.1 Encoder & Exact Persistence Window Theorem `[P]`
For `0 < B ≤ N`, form the induced partial shortcut map on `[B, N]` with directed edge weights `w(x → y) = \max(y/x, x/y) ≥ 1`. At radius `r ≥ 1`, let `X_r[B, N]` be the simplicial complex generated by all consecutive directed orbit windows whose **product** of edge weights is `≤ r`, and compute persistent `H_1(X_r[B, N]; \mathbb{F}_2)`.

- **Exact Window Theorem `[P]`:** On ANY finite partial function with edge weights `≥ 1`, acyclic components and fixed points contribute no bars, and each simple cycle `C` of length `≥ 2` contributes the exact persistence bar `[b_*, d_*)`:
  $$b_* = \max_{e \in C} w_e, \qquad d_* = \min_{i \neq j \in C} \max\left\{\prod_{e \in i \leadsto j} w_e,\ \prod_{e \in j \leadsto i} w_e\right\},$$
  with `\sqrt{W_*} ≤ d_* ≤ \sqrt{W_* b_*}` (`W_* = \prod_C w_e`). *(Proof: inductively retract indegree-`0` vertices to their successors via straight-line simplex homotopy, commuting with filtration inclusions; on a cycle, before both complementary arcs fit, replacing every affordable chord by its unique affordable oriented arc defines a chain map killing triangle boundaries and preserving the perimeter.)*
- **Arithmetic Specialization on `3n + 1` `[P]`:** For every cycle with `p = S - K > 0`, `W_* = 4^p`, `b_* = 2`, and **`2^p ≤ d_* ≤ \sqrt{2} \cdot 2^p`** (`\log_2(d_*/b_*) ∈ [p - 1, p - 1/2]`), with equality `d_* = 2^p` iff `C` contains a single pure halving run of all `p` halvings.

### 2.2 Logical Ceiling & Exponential Wide-Cycle Bounded-Offset Adversary (`Test 105`) `[P][C]`
- **Logical Ceiling `[P]`:** By Baker–Wüstholz, a high `3n + 1` cycle with minimum `B` has `B ≪ K^{C + 1}` while `d_* ≥ 2^p` is exponential in `K`. Hence polynomial filling **`H_1(X_{B^A}[B, N]) = 0` for all `N ≥ B ≥ B_0`** (for any fixed `A > 0`) is **logically equivalent to `FiniteCycles`** (`F6`-circular on the genuine map; simple escaping rays create no `H_1` bar).
- **Stronger Integer Adversary (`2^{⌊K/3⌋ - 2}` Wide Cycles, Bounded Offsets, `O(\sqrt{X})` Edits) `[P][C]`:**
  - Along arbitrarily large coprime upper convergents `0 < λ = S - Kγ < 1/K` (elementary continued-fraction recursion), lift any subset of positive residues `u_j = (-jp \bmod K) < ⌊K/3⌋` by `K` (keeping `0` fixed and lifting `⌊K/3⌋ - 1`). For large `K`, lifted phases have unlifted neighbors, producing **`2^{⌊K/3⌋ - 2}` distinct critical `{1, 2}`-step words** with `W/K → 4/3` and odd span **`R → 2^{4/3} > 2.23`**.
  - Solving the real constant-offset-`24` cycle `Y_j` yields uniform state separation `Y_j - Y_i ≥ 2 \ln 2 / (2^λ - 1) → ∞`. Rounding `Y_j` to the nearest integer `X_j ≡ 5` or `1 \pmod 6` (error `≤ 3`) preserves distinctness and realizes each prescribed word as an integer cycle with **`d_j = 2^{a_j} X_{j+1} - 3 X_j ∈ \{7, 13, 19, 25, 31, 37, 43\}`** (`|d_j - 24| ≤ 21`, `d_j ≡ 1 \pmod 6`).
  - Stitching one cycle per doubling scale gives a single fixed zero-density rule (`O(\sqrt{X})` edits, preserving any finite prefix) violating polynomial filling for EVERY `A > 0`.
- **Gate-0 Exact Gauntlet `[C]`:** Verified `d_*/2^p` across `3n + 1` (`1`), `3n - 1` (`5, 17`), `3n + 5` (`187, 347`), `3n + 29` (`3811`), `5n + 1` (`13, 17`), `T_{\mathrm{crit}}` (`1603`, `27971/44333`), Wave 100A/101A junction edits (`109, 1009, 3001, 100003`), carry-free `𝔽_2[t]` controls (`13, 31, 35`), and new rounded-offset wide cycles at `K = 41` (`X_{\min} = 18,391`, all `2,048` lifted masks verified), `K = 306` (`1,526,005`), and `K = 15,601` (`4,364,306,857`, `d_*/2^p = 1.088662101`), plus direct `𝔽_2` boundary-rank checks on `160` weighted polygons and all short cycles (`S < 45`).
- **Verdict (`Test 105` — FAST-KILLED):** Exact persistence is completely solved, blind polynomial filling is defeated by arbitrarily high bounded-offset wide cycles, and restricting to genuine `3n + 1` is circular. Retain the semimodule bijection, typicality theorems, folded norm, Levin sparse congruence lemma, one-sided record theorem, and wide-cycle adversary; discard positive-only defect bounds and weighted-window persistent `H_1` as cycle obstructions.
