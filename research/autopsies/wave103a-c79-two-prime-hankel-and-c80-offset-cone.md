# Wave 103A Autopsy · Continents 79 & 80 (`Tests 106–107`): Controlled `-1`-Atom Dimension Spectrum, Two-Prime Hankel Determinant Engine, Auxiliary Padé Separation, & Offset-Cone Degree Blindness

**Status:** `[P][C][R]` — **Continent 79 (`Test 106`):** proves **FOUR** major original divergence-structure theorems: (1) **`Theorem A`** gives the **exact Hausdorff dimension `d(a) = \min\{1, \log_2(3)(1 - a)\}`** for bounded-offset controlled `-1`-atom mass (`1 - a` for unedited `+1`) AND constructs a **literal positive-integer escape** (offsets in `\{1, 7, \ldots, 43\}`, `O(\log X)` edits) with arbitrary prescribed maximal `+1` run lengths `L_j` (e.g. `L_j ≍ t_j^{d/(d+1)}`), exact mass **`μ(-1) = ν(-1) = 1 - \log_3 2 ≈ 0.36907`**, and topological entropy `≥ 1/3`; (2) **`Theorem B`** (simultaneous backward `2`-adic + forward `3`-adic expansion of the **same** integer Hankel determinant `D_r = \det(y_{hi+j})`, **ZERO Baker/Subspace input!**) excludes up to `h = 3` interleaved affine phases (`⌊aj/h⌋`, `h ≤ 3`) and periodically varying interruptions `V_t`; (3) **`Theorem C`** excludes strictly superlinear schedules (`\Theta(j^d)` and `\Theta(j \log j)`) containing dyadic affine pieces; and (4) **exact determinant barriers (`§4`)** prove ordinary two-prime Hankel comparison fails for strictly convex powers `f(t) ~ c t^d` (`d ≥ 2`, exact valuations `\Theta(r^{d+1})` vs real diagonal dominance `\Theta(r^{d+2})`) and staircase `b + ⌊t^{1/p}⌋` (`\Theta(r^{3/2})` vs `\Theta(r^{5/2})`), while **`§5` Padé `(6)–(7)`** reduces pure-atom (`μ(-1) > 0.9802`) exclusion to a single short-vector evaluation lower bound `|P(2/3)| > 2^{-g τ n + o(n)}`. **Continent 80 (`Test 107`, Verdict B — Permanent Theory + Macroscopic Asymmetry Kill):** establishes the exact offset-cone reflection equivalence `1 ∈ L ⟺ B_0(t) = t^T B_0(t^{-1}) ⟺ [t^T] B_0 = 1`, proves **`Theorem D`** (all `< K` coordinate projections and `< K` moments are residue-blind, and pair-sum coupling `(10)` forces **`\max_{z, z'} \|P_z - P_{z'}\|_{\mathrm{TV}} ≤ ((M^2 - 1)/(2 M^2))^m`**, collapsing critical reflection defects below `2^{-(3 - \log_2 3)K/4 + O(1)}`), and kills every subexponential macroscopic reflection mechanism. Zero Lean written (per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).

> **Epistemic markers:** `[P]` paper proof; `[C]` exact integer/rational check; `[R]` cited literature; `[H]` open gap. Shortcut time `T(x) = x/2` (even), `(3x + d)/2` (odd) preserves reach-1 on frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean). Write `λ = \log_2 3`, `g = λ - 1`, `θ = 1/λ`.

---

## 1. Continent 79 · `-1`-Atom Spectrum, Two-Prime Hankel Engine & Auxiliary Padé Test (`Test 106`)

### 1.1 Exact Controlled Atom Dimension & Literal Integer Escape (`Theorem A`) `[P][C]`
For unedited `d = 1`, `Y = x + 1` evolves by `3Y/2` or `(Y + 1)/2`, and nonzero atom matching (Wave 102A §5) gives `μ(-1) = ν(-1)` on every simultaneous subsequential empirical limit `(μ, ν)` on `(ℤ_2, ℤ_3)`.

- **`Theorem A` (Sharp Controlled Dimension Spectrum) `[P]`:** Among `x ∈ ℤ_2` admitting a deterministic choice of odd offsets `1 + 6k` (`0 ≤ k ≤ 7`), the set with dyadic cluster mass at `-1` at least `a` (or exact mass `a` with converging fixed-depth frequencies) has **exact Hausdorff dimension**:
  $$d(a) = \min\{1, \lambda(1 - a)\}, \qquad 0 \le a \le 1$$
  (and **`1 - a`** for the unedited `+1` map). In particular, for Haar-a.e. `x ∈ ℤ_2`, every allowed controller has `μ(-1) ≤ 1 - θ`, while `d(1) = 0` cannot discard a specified integer.
- **Literal Positive-Integer Escape with Prescribed Maximal `+1` Runs `[P][C]`:** Starting at `101` with `O(\log X)` edits in `\{1, 7, 13, 19, 25, 31, 37, 43\}`:
  - Steering steps on `12X + 5` expand attainable consecutive intervals by `≥ 3/2` per step, hitting the unique mod-`2^{L+2}` residue `6Z + 2 = 2^L u` (`3^L u ≡ 3 \pmod 8`) in `n = \lceil (L + 2)/g \rceil` steps, followed by `L` **honest `+1` odd steps** and a single reset odd step.
  - Choosing `L_j → ∞` with `L_j = o(∑_{i < j} L_i)` yields a single deterministic map on `ℕ` (unused offsets set to `1`) with exponential growth, no repeated odd states, and exact joint atom mass **`μ(-1) = ν(-1) = 1/(1 + 1/g) = 1 - θ ≈ 0.36907`**.
  - Taking `L_j = j^d + 2` gives `L_j ≍ t_j^{d/(d+1)}` (beating `C \ln t_j` and every `t_j^ε` for `ε < 1`). Inserting `o(L_j)` controlled triples `111`/`110` before each reset achieves **topological entropy `≥ 1/3`** simultaneously with `μ(-1) = ν(-1) = 1 - θ`! *(Kill lesson: bounded-offset run-length rates or positive-entropy constraints alone cannot force `μ(-1) = 0`.)*

### 1.2 Elementary Two-Prime Hankel Determinant Engine (`Theorems B & C`) `[P][C]`
**ZERO Baker / Subspace-Theorem input!** Both `v_2(D_r)` and `v_3(D_r)` are extracted from the **same** integer Hankel determinant `D_r = \det(y_{hi + j})_{0 ≤ i, j < r}`:

- **`Theorem B` (Periodic Phase Changes & Varying Interruptions) `[P][C]`:** Suppose integers `y_t` satisfy `y_{t+1} = 3^{k_t} 2^{-m_t} y_t + C_t` with `m_t = α t + e_t`, `k_t = β t + b_t` (`α > 0, β ≥ 0`, `e, b, C` `h`-periodic, `C` integral and not identically `0`). With `H = h + 1`, `ρ = β/α`, and
  $$c_h(\rho) = \frac{H + 1 + \lambda \rho H^2 (H + 3)/(H + 2)^2 - (\lambda \rho - 1)_+ H^2}{6},$$
  executing `(H + 1) r + O(h)` transitions forces `\log(1 + |y_0|) ≥ α c_h(ρ) r^2 - O(r + \log r)`. Thus **`c_h(ρ) > 0` forbids an infinite integer realization**!
  - *Backward expansion at `2`:* Minimizing the periodic residual of `G(t) = F(t) + v_2(C_{t-1})` isolates a unique minimum-valuation permutation (`i = j = r - s`), proving `D_r ≠ 0` and exact `v_2(D_r) = α(H + 1) r^3 / 6 + O(r^2)`.
  - *Forward expansion at `3` on the same `D_r`:* Truncating at optimal rank-one cutoff `B = ⌊Hr/(H + 2)⌋` (handling negative top-left valuations via decreasing `st - s^2/2`) yields `v_3(D_r) ≥ β r^3 H^2(H + 3)/(6(H + 2)^2) - O(r^2)`.
  - *Application to `U^{f(t)} V_t` (`f(t + h) = f(t) + a`):* At `ρ = 1` (all-odd `3n + 1`), `c_h(1) = 0.440225, 0.359809, 0.095265` for **`h = 1, 2, 3`** (`> 0`!), excluding `⌊aj/h⌋` (`h ≤ 3`), staggered linear runs, and periodically varying interruptions `V_t` (flipping negative at `h = 4`: `-0.359137`; at `ρ = 3/4, h = 8`, `c_8 = 0.710433 > 0`; on all-odd `5n + 1`, `c_1 = 0.102449 > 0`, `c_2 = -0.480331`; on `7n + 1`, `c_1 = -0.120037`).
- **`Theorem C` (Superlinear Schedules with Dyadic Affine Pieces) `[P][C]`:** For `U = 1, V = 0`, if `f(j) = s_N j` on `N ≤ j < 4N` (`s_N ≥ 1`) with `∑_{1 ≤ j < N} f(j) ≤ s_N N^2/2 + o(s_N N^2)` for arbitrarily large `N`, then `v_2 + λ v_3` beats real growth by **`1 + 5λ/24 - 13g/6 > 0.062781 > 0`**, unconditionally excluding `\Theta(j^d)` (`d ≥ 2`) and `\Theta(j \log j)` block-affine schedules after any fixed prefix.

### 1.3 Exact Boundaries of Ordinary Determinant Growth (`§4`) `[P][C][R]`
- **Arbitrary-gap Vandermonde fails for `r ≥ 4` `[P]`:** Real growth allowance `≥ r V / 2` exceeds the exact valuation `V = ∑_{i < j} \min(L_i, L_j)` for every `r ≥ 4`.
- **Geometric schedules killed via Schlickewei (`A ≤ (1 - θ) N + o(N)`) `[P][R]`:** Excludes `f(j) = 2^j` (already by single-run `L ≤ (g + ε) t`) and every eventually uniformly geometric schedule with fixed interruptions.
- **Strictly convex powers (`f(t) ~ c t^d, d ≥ 2`) — EXACT Valuation & Real Dominance Barrier `[P][C]`:** Proves exact valuations `v_2 D_r = r(m_{n+r-1} + v_2 C)` and `v_3 D_r = r v_3 C + (r - 1) k_{n+r-3}` (`\Theta(r^{d+1})`), AND proves via swap-sorting dominance that all off-diagonal permutations sum to `< 1/2` of the diagonal (`\log |D_r| = \Theta(r^{d+2})`), permanently closing ordinary two-prime Hankel comparison for `t^d` (`d ≥ 2`).
- **Staircase Theorem (`f(t) = b + ⌊t^{1/p}⌋, p ≥ 2`) `[P][C]`:** Exact `v_2 \det(y_{i+j}) = r(mb + v + v_2 C) + m ∑_{j < q} j d_j` (`\Theta(r^{3/2})` vs `\Theta(r^{5/2})` at `p = 2`).

### 1.4 Word-Independent Auxiliary-Polynomial / Padé Test (`§5`) & Complexity Gap (`§6`) `[P][C][H]`
- For zero positions `e_j` and `z = 2/3`, let `S(X) = ∑_{e_j ≤ M} 3^j X^{e_j}` (`Z` zeros, `R = S(1)`). Telescoping gives `Y_0 + S(z) = 2^{M+1} 3^{-K(M+1)} Y_{M+1} ≤ (M + 2) Y_0`.
- For `n < M < 2n + 1`, pigeonholing yields `P ≠ 0` (`\deg P, \deg Q ≤ n`, `\|P\|_\infty ≤ B`) with `P S = Q + X^{M+1} T`. Whenever `3^{n+1} B (M + 2) Y_0 < 2^{M+1}`, integrality forces:
  $$Y_0 P(2/3) + Q(2/3) = 0, \qquad |P(2/3)| \le \frac{3 B R (2/3)^{M+1}}{Y_0 + S(2/3)}.$$
- With `M/n → τ ∈ (λ, 2)`, this wins whenever zero density `δ = Z/M < (τ - λ)(2 - τ)/(λ τ (τ - 1))` (`> 0.0198` at `τ = 7/4`), so **any atom `μ(-1) > 0.9802` forces the Padé identity along its subsequence** (and a pure atom `μ(-1) = 1` forces it with subexponential `B`).
- **Open Diophantine Gap `[H]`:** Lower-bounding `\max |P(2/3)| > 2^{-g τ n + o(n)}` among these short forms (avoiding trivial `(3X - 2)` roots and beating the bare `3^{-n}` denominator bound).
- **Complexity Gap (`§6`) `[P]`:** `\max_{t < N} \log x_t = o(\sqrt{N}) ⟹ P(L)/L^2 → ∞`, and `f(j) = j^d` has exact complexity `\Theta(L^{1 + 1/d})` (`\Theta(L^2)` for `⌊\sqrt{j}⌋`), all with limiting all-ones word measure.

---

## 2. Continent 80 · Offset-Cone Degree Distribution & Reflection Blindness (`Test 107`)

### 2.1 Exact Reflection Equivalence `[P]`
For odd `p ≥ 3` and cycle exponents `(a_0, \ldots, a_{K-1})` (`M = |D| = |2^S - p^K|`, `w_i = p^{K-1-i} 2^{A_i}`, `Q = ∑ w_i`), the lattice `L = \{2^{a_i} x_{i+1} - p x_i : x ∈ ℤ^K\}` equals `\{d ∈ ℤ^K : w \cdot d ≡ 0 \pmod M\}`. Defining the box degree polynomial
$$B_z(t) = \sum_{\substack{0 \le d_i < M \\ w \cdot d \equiv z \bmod M}} t^{\sum d_i}, \qquad T = K(M - 1), \qquad P_z(s) = [t^s] B_z / M^{K-1},$$
digit complementation gives `t^T B_z(t^{-1}) = B_{-Q - z}(t)`, hence the **exact Gorenstein/reflection criterion**:
$$\mathbf{1} \in L \quad \Longleftrightarrow \quad B_0(t) = t^T B_0(t^{-1}) \quad \Longleftrightarrow \quad [t^T] B_0 = 1.$$

### 2.2 `Theorem D` — Moment Blindness & Exponential TV Contraction (`Test 107`) `[P][C]`
- **Moment & Projection Blindness `[P]`:** Because every `w_i` is a unit mod `M`, every projection onto `< K` digits is uniform independent of `z`. Thus **every polynomial statistic of degree `< K`** (including the first `K - 1` moments of `∑ d_i`) is **IDENTICAL** across all cosets (`(1 - t)^K ∣ (B_z - B_{z'})`).
- **`Theorem D` (Pair-Sum Coupling Contraction — ZERO spectral input!) `[P]`:** If there are `m` disjoint pairs of coordinates with unit weight differences and at least one spare coordinate, then for `M > 1`:
  $$\max_{z, z'} \|P_z - P_{z'}\|_{\mathrm{TV}} \le \left(\frac{M^2 - 1}{2 M^2}\right)^m.$$
  *(Proof conditions on each pair sum `s` and couples the uniform residue interval of length `l = M - |s - (M - 1)|` via its translate overlap `(2l - M)_+/l`, averaging `\min(l, M - l)` over `l/M^2` to `(M^2 - 1)/(2 M^2)`.)*
- **Critical Scaling & Macroscopic Asymmetry Kill `[P][C]`:** For `p = 3`, every `a_i ∈ \{1, 2\}` gives a unit adjacent weight difference, so greedy matching yields `m ≥ (3K - S - 4)/4`, collapsing the normalized reflection defect below **`2^{-(3 - λ)K/4 + O(1)} ≈ 2^{-0.3538 K}`** (`< 2^{-13206}` on `T_{\mathrm{crit}}` `1603`, `K = 27,971`!). Arbitrarily long primitive single-long-gap words `(S - K + 1, 1, \ldots, 1)` are provably nonintegral (`b = M > 1`) yet obey the same exponential collapse, while testing the top corner `[t^T] B_0 = 1` (mass `M^{1 - K}`) merely restates `D ∣ Q`.
- **Gate-0 Verification `[C]`:** Verified `(8)–(10)` and all `< K` moments via exact integer DP across `48` small boxes (`2 ≤ K ≤ 5`, `1 < M ≤ 15`), plus `3x + 1` (`1`), `3x - 1` (`5, 17`), `3x + 5` (`19, 187`), `3x + 29` (`3811`), `5x + 1` (`13, 17`), `3x + 7` (`5`), `T_{\mathrm{crit}}` (`1603`), single-long-gap closure (`2 ≤ K ≤ 199`), and `5` carry-free `𝔽_2[t]` cycles (`13, 31, 35`).
- **Verdict (`Test 107` — Permanent Theory + Macroscopic Mechanism Killed):** Bank `Theorem D`, the exact `< K` moment obstruction, and the exponential TV bound; discard every macroscopic/low-moment offset-cone reflection approach.
