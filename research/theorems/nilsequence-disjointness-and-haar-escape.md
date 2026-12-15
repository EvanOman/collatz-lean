# Stage-2 Certified Permanent-Theory Dossier #10 — Domain-Blind All-Orders Nilsequence Disjointness, Complete Nonparallel Linear-Pattern Independence, & Haar-Escape Obstructions

> **Epistemic Status:** **`STAGE-2 CERTIFIED`** (Stage-1 Wave 104B; independent cross-model hostile referee certification Wave 105, `68/68` exact checks passing, errata `E1–E10` absorbed, `0` fatal errors). Paper proofs modulo the explicitly listed `[R]` inputs; 0 lines of Lean.
> **External Dependency Map (`[R]`):**
> - **Theorem 10.1:** Green–Tao (*arXiv:0709.3562*, Thm 2.9 + §§2, 6, App. A lattice facts) for `(7)`; Green–Tao–Ziegler (*arXiv:1009.3998*, Thm 1.3 + erratum) only for the `U^s` corollary.
> - **Theorem 10.2:** Petojević–Tamura (*arXiv:2611.39424*, Cor. 13.41; for `±1` equivalently Said Duran Cor. C / Leen Thm 2.11, and for `3x + d` equivalently Leen Thm 7.3 by scaling); Dossier #7 Theorems A & B (hence Tao Prop. 1.14 & Prop. 7.3).
> - **Theorem 10.3:** `10.3a` (except the Baker–Wüstholz drawdown refinement), `10.3b`, `10.3d`, and the construction/growth/complexity/singularity clauses of `10.3c` are **fully elementary**; `10.3c(4)` uses Tao (*arXiv:1909.03562*, Prop. 1.14 & Prop. 7.3 (7.10)); `10.3c(5)` uses Tao Prop. 1.14 only; escaping tails use Dossiers #6 and #9 (Thm 9.4).
>
> **Scope Boundary:** Permanent structure theory. Theorem 10.1 applies uniformly to both signs `3x ± 1` and all zero-density edits; by `3x - 1` (`10.2c`), no control-uniform bounded-complexity nilsequence or additive-pattern witness can rule out a second basin. Theorem 10.3 proves Haar preservation, fixed `{1/2, 3/2}` slopes, exact odd-slot matching, and all five Haar-table consequences together do **not** imply `NoDivergence` once periodicity is dropped. Open: finite-table `F11`, unrestricted affine checkpoints, and exact-map Gap `G`.

---

## 0. Setting

Work with shortcut maps `T(2u) = u`, `2T(x) = 3x + r_x` (odd `x`). For register period `M = 2^a m = 2 N m` (`m` odd, `N = 2^{a - 1}`), joint `ℤ_2 × ℤ/m`-Haar preservation is equivalent to:
$$i \longmapsto (3i + r_i)/2 \bmod Nm \quad \text{permutes the odd slots onto all } Nm \text{ cells.} \tag{1}$$
Write `P(L)` for the number of length-`L` factors of a parity word. Natural densities use all positive integers `[1, N]`.

---

## 1. Theorem 10.1 — Domain-Blind All-Orders Polynomial Nilsequence Orthogonality (`[P][R]`)

> **Theorem 10.1 (`[P][R]`):** Let `F : ℕ → [-1, 1]` satisfy, in Cesàro `L^1` mean,
> $$F(n + 1) - F(n) \to 0, \qquad F(u n) - F(n) \to 0, \qquad F(v n) - F(n) \to 0 \tag{6}$$
> for fixed multiplicatively independent integers `u, v > 1`, and set `p_N = \mathbb{E}_{n ≤ N} F(n)`. Then for every fixed nilmanifold `G/Γ`, polynomial log-degree bound, and Lipschitz bound:
> $$\sup_{g, \Phi} \left| \frac{1}{N} \sum_{n=1}^N (F(n) - p_N) \Phi(g(n)\Gamma) \right| \longrightarrow 0, \tag{7}$$
> where `g` ranges over polynomial sequences in log coordinates (possibly depending on `N`) and `\|\Phi\|_\infty ≤ 1`. Consequently, **`\|F - p_N\|_{U^s[N]} → 0` for every fixed Gowers order `s ≥ 2`** (either cube-averaged or GTZ normalization, agreeing up to `O_s(1)` factors). Extends to sequences of functions along scales `N` whenever the three errors are `o(N)` on every `[1, C N]`.

*Proof.*
1. **Scale centering:** Setting `B_N(t) = F(\max(1, \lfloor N t \rfloor))`, telescoped shifts and `(6)` give `B_N(r t) - B_N(t) → 0` in `L^1_{\mathrm{loc}}(0, ∞)` for every `r ∈ u^{\mathbb{Z}} v^{\mathbb{Z}}` (dense in `(0, ∞)`). Every local weak-* limit is constant (`= \lim p_N`). Hence `f_N := F - p_N` sums to `o(N)` uniformly on subintervals of `[1, C N]` and on fixed progressions, and `∑_{n ≤ C N} |f_N(a n + r) - f_N(n)| = o(N)` for all `a ∈ u^{\mathbb{N}} v^{\mathbb{N}}`, `r ∈ ℤ` `(8)`.
2. **Factorization lemma:** Along a subsequence, `g_N = ε_N h_N γ_N` where `ε_N` is slow (degree-`j` log coefficients `O(N^{-j})`), `γ_N` is a polynomial sequence of bounded-denominator rational points (absorbing integer binomial parts along Mal'cev basis directions into `Γ` on the right, so `γ_N(n)\Gamma` has fixed period and finitely many values), and `h_N` lies in a fixed rational connected `H ≤ G` with horizontal monomial coefficients `α_{j, N}` such that NO nonzero rational covector `ξ` and `Q` satisfy `ξ α_{j, N} ∈ Q^{-1} ℤ + O(N^{-j})` for all `j ≥ 1` along any further subsequence `(10)`. *(Iterative peeling passes to `K = \ker ξ` with lattice `Γ ∩ K` and horizontal characters of `K`, dropping dimension.)* By Green–Tao Thm 2.9, `h_N` is Haar-equidistributed in `H` on every fixed progression and macroscopic interval, for every commensurable lattice.
3. **Distinct affine sampling lemma:** Let `h_N` obey `(10)` in `H` of step `c ≥ 1`, `Z = H_c`, and let `\Phi_1, \Phi_2` be continuous with the same nonzero vertical character `χ` on `Z`. For distinct positive integers `a, b`, arbitrary `r, s ∈ ℤ`, and any macroscopic interval:
   $$\frac{1}{N} \sum_n \Phi_1(h_N(a n + r)) \overline{\Phi_2(h_N(b n + s))} = o(1). \tag{11}$$
   *Proof of `(11)`:* Extract so `N^j \operatorname{dist}(ξ α_{j, N}, ℤ)` converges in `[0, ∞]` for all `(j, ξ)`. Let `B_j` be the rational subspace of degree-`j` resonant covectors and `V_j = B_j^\perp`; by `(10)`, `∑_j V_j = V`. Factor `(h_N(a n + r), h_N(b n + s))` in `H^2` with middle subgroup `J` and `W := π(\operatorname{Lie} J)`. Any rational `(ξ, η) ⊥ W` satisfies
   $$\sum_{l \ge j} \binom{l}{j} (a^j r^{l - j} ξ + b^j s^{l - j} η) α_{l, N} \in Q^{-1} \mathbb{Z} + O(N^{-j}). \tag{12}$$
   If moreover `ξ, η` vanish on `V_{>j}`, the `l > j` terms are separately admissible, so `a^j ξ + b^j η ∈ B_j = V_j^\perp`. By rationality of `W + V_{>j}^2`, **`(a^j v, b^j v) ∈ W + (V_{>j} × V_{>j})` for all real `v ∈ V_j`** `(13)`. Choose `v_i ∈ V_{j_i}` with `dχ([v_1, \ldots, v_c]) ≠ 0` maximizing `D = ∑ j_i` (so `dχ` kills every nested `c`-bracket of elements of `V_{l_i}` with `∑ l_i > D`; `V_l = 0` past the degree bound). Lifting `(13)` to `w_i ∈ \operatorname{Lie} J` and setting `ζ = [w_1, \ldots, w_c] ∈ \operatorname{Lie} J ∩ (\mathfrak{h}_c × \mathfrak{h}_c)` gives `(dχ, -dχ)(ζ) = (a^D - b^D) dχ([v_1, \ldots, v_c]) ≠ 0` (for `c = 1`, the bracket is `v_1`). Translating by the continuous central one-parameter subgroup `\exp(t ζ) ⊂ J` (which commutes with frozen `ε_0`) multiplies the integrand on `J/(J ∩ γ Γ^2 γ^{-1})` by `e(t(a^D - b^D) dχ(z))` for all `t ∈ ℝ`, forcing every limiting integral to vanish.
4. **Completion:** If `(7)` fails along a subsequence, factor, freeze `ε` on a fine mesh and fix a residue `n = q t + r`, replace `f_N(q t + r)` by `f_N(q t)` at `o(N)` cost, and Fejér-approximate on `Z` (zero frequency descends to `H/Z`; class `1` dies by centering) to obtain nonzero-frequency `Ψ_N(t) = \Phi(h_N(q t + r))` with `|∑_{t ∈ N I} (F(q t) - p_N) Ψ_N(t)| ≥ ε N`. Fix `η = η(ε, |I|)` so `δ := ε/((1 + η)|I|) - O(η/|I|) > 0`, pick `K > 4/δ^2` distinct `a_i ∈ u^{\mathbb{N}} v^{\mathbb{N}} ∩ [A, (1 + η) A]`, pass to fixed residues `s_i`, and let `N → ∞`. By `(11)`, the `K` vectors `m ↦ Ψ_N(a_i m + s_i)` are asymptotically orthonormal-bounded, so the Gram bound yields `K δ^2 M^2 ≤ (1 + K \cdot o(1)) \cdot 4 M^2`, contradiction. Applying GTZ Thm 1.3 yields `\|F - p_N\|_{U^s[N]} → 0`. `∎`

*(Hypotheses are necessary: `\varphi(\log_u n \bmod 1)` satisfies shift + `u`-dilation with interval bias; `1_{p ∣ n}` (`p \nmid uv`) is dilation-invariant and correlates with `e(n/p)`.)*

---

## 2. Theorem 10.2 — Transfer, Complete Nonparallel Linear-Pattern Law, & Control Fast-Kill (`[P][R]`)

- **10.2a (Transfer):** Let `T` be `3x + 1` or `3x - 1` on `ℕ`, possibly edited on a set of odd inputs of natural density zero (halving preserved), and let `F` be a bounded label constant along edges outside a density-zero set. Then `F` satisfies `(6)` with `(u, v) = (2, 3)`. For `3x + d` with `d > 0`, `\gcd(d, 6) = 1`, each `G_r(n) := F(d n + r)` satisfies `(6)` with `(u, v) = (2^l, 3^l)` (`2^l ≡ 3^l ≡ 1 \pmod d`), covering `d = 5, 29, 163`. *(Proof: Petojević–Tamura Cor. 13.41 gives balanced Haar-a.s. merger of `β, β + c` whenever `d_r ∣ c`; starts hitting a density-zero set within `t` steps number `≤ ∑_{j ≤ t} 2^j \cdot o(N)`; let `N → ∞` then `t → ∞`. Halving gives `u = 2`, and `F(2n + 1) = F(3n + (3 + d)/2)` gives `v = 3`.)*
- **10.2b (Complete Nonparallel Linear-Pattern Law):** For fixed pairwise nonproportional integer linear forms `L_1, \ldots, L_r` on `ℤ^k`, positive on the interior of bounded Jordan-measurable `Ω`, shifts `b_i ∈ ℤ`, and `F_i` obeying `(6)`:
  $$N^{-k} \sum_{\mathbf{n} \in N\Omega \cap \mathbb{Z}^k} \prod_{i=1}^r F_i(L_i(\mathbf{n}) + b_i) = |\Omega| \prod_{i=1}^r p_{i, N} + o(1). \tag{14}$$
  *(Proof: generalized von Neumann in `ℤ/pℤ`, `p > 2(r + 2) C_0 N`, with zero extension outside `[1, C_0 N]` and trigonometric box cutoff, bounded by `\|f_1 1_{[1, C_0 N]}\|_{U^s} → 0` via Theorem 10.1.)*
  Parallel classes `{a_i L + b_i}` (`a_i > 0`) pool into `G_C(m) = \prod_{i ∈ C} F_i(a_i m + b_i)`, obeying `(14)` with joint class masses. For `3x ± 1`, the countable component partition may be retained: components missing `[1, B]` have combined upper density `→ 0` as `B → ∞` (by Dossier #7 Theorem A + diagonal `f`), and each form has `O(N^{k - 1})` preimages per value. Thus fixed-length nondegenerate `k`-APs have asymptotically independent component colors.
- **10.2c (Control Fast-Kill):** On `3x - 1`, cycles `5` and `17` have positive lower natural density basins (Dossier #7 Theorem B, `v_3(r_*) = 0`), while by `10.2a` and `10.1` every centered basin label has vanishing fixed-order Gowers norms and vanishing nilsequence correlations. Hence **no control-uniform argument converts two populated components into a bounded-step nilsequence or additive-pattern witness** (`FAST-KILLED`).

---

## 3. Theorem 10.3 — Haar-Escape Obstructions & Nonperiodic Countermodel (`[P][C][R]`)

- **10.3a (`Theorem 81.1`, Arbitrary-Delay Checkpoint Sparsity `[P]`):** Under `(1)` with bounded offsets, if `E ⊂ ℤ` has an injective first-positive-return map `J : E → E`, then for every `1/2 < p < 1/\log_2 3` and `\beta = \max(H_2(p), p \log_2 3) < 1`:
  $$\#(E \cap [-X, X]) \ll_{T, p} (1 + \log X) X^\beta. \tag{2}$$
  *(Proof: starts with `> p L` odds in `L = ⌊\log_2 X⌋` steps number `O_T(2^{L H_2(p)})`; for the rest `z = T^L x` has `|z| ≪ X^{p \log_2 3}` and the first checkpoint at or after `L` is `J^j(x)` with `0 ≤ j ≤ L`, recovering `x` uniquely from `(z, j)`.)* Consequently, no binary regular language forming an injective checkpoint set can cover a positive upper proportion of odd values of an escape, and any affine clock `y_{j+1} = A y_j + B_0` (`A ≥ 2`, `|y_j| ≍ A^j`) obeys `∑ |k_j \log 3 - ℓ_j \log 2 - \log A| < ∞` (forbidding polynomial delays and forcing Baker–Wüstholz drawdowns `b_j ≪ (1 + ℓ_j)^{C_A + 1}` whenever `ℓ_j = \exp(o(j))`).
- **10.3b (Visible Stationarity vs. Joint Haar `[P][C]`):** Requiring only a uniform dyadic marginal at every deterministic time `t ≥ 0` allows positive-probability all-odd escape cylinders (`P(L) = 1`, purely singular `3`-adic limits) at minimal moduli **`M = 20`** (`7 \bmod 10` trapped, `U^2 v = 2 v`, offsets `7, 1, 5, 13, 9, 11, 1, 15, 3, 9`) among all even moduli and **`M = 36`** (`9 \bmod 18` trapped, `U v = v`, offsets `25, 35, 5, 17, 27, 7, 19, 17, 17, 25, 5, 1, 13, 9, 19, 31, 23, 31`) among `2^a 3^b`.
- **10.3c (`Theorem 81.2`, Nonperiodic Haar Permutation Countermodel `[P][C][R]`):** With `d = 163`, `x_0 = 2^{20} + 1`, and 6-step odd-gap blocks `(1, 1, 1, 1, 1, 1 + b)` enumerating all finite nonempty binary words, transposing `(x_i, z_i)` (`r ≡ 2^g - 3 x_i \pmod{2^{g+3}}`, `r ≡ d - 3 x_i \pmod 9`, `z_i = x_i + (r - d)/3 ≡ 0 \pmod 3`, `r` at `x_i`, `2d - r` at `z_i`, `d = 163` elsewhere on `ℤ_2`) yields a single computable, positive, bounded (`r ∈ [7, 319]`), `ℤ_2`-Haar-preserving **odd-slot permutation** (`O(1)` edits per octave, `7 \bmod 8` untouched) satisfying ALL FIVE Haar-table consequences simultaneously:
  1. Explicit escape `X_t^{1/t} → 3^{12/13}/2`, `∑ 1/X_t < ∞`;
  2. Purely singular `3`-adic limits (`ν_{\mathrm{sing}} = 1`, box dim `≤ \log 192 / \log 729`, masses `12/13, 1/13` on `5, 7 \bmod 9`);
  3. Exponential parity complexity `P(L) ≍ β^L` (`β^{-6} + β^{-7} = 1`), plus Dossier #6/#9 summability, Div-Sing, and `P(L)/L → ∞` on all other escaping tails (which follow `T_{163}`);
  4. Natural-density-`1` `O(\log n)` Tao descent (Dossier #7 Thm A coupling with per-block mark-hit probability `O(L^2 2^{2.1k} 3^m / Y) = O(2^{-0.7 L})`);
  5. Positive lower natural density of predecessors for every positive `3`-unit (clean `2^h`-leaf unedited `7 \bmod 8` seed tree + Dossier #7 §4.2 with `O(e^{-c' n})` mark deletions).
  Hence dropping ONLY periodicity breaks `NoDivergence` while preserving Haar, `{1/2, 3/2}` slopes, odd-slot bijection, and all five consequences. *(Rational-locally-constant variant `d = 595` also proved to escape; density assertions open there.)*
- **10.3d (`Theorem 81.3`, Sharp `Θ(\log k)` Finite Imitation `[P][C]`):** Genuine `2^a`-periodic Haar tables (`r ∈ [1, 1183]`) realize every `k`-bit block list at `a ≤ 224 + 16 \lceil \log_2 k \rceil` (and one computable sequence simultaneously at `a ≤ 232 + 24 \lceil \log_2 k \rceil`), matching the counting lower bound `a ≥ 1 + \log_2(k / \log_2 592)`.
