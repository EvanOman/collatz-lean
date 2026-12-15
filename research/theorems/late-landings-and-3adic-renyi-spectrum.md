# Stage-2 Certified Permanent-Theory Dossier #15 — Late Landings at Moving Floors and the Complete 3-adic Rényi Spectrum

> **Epistemic Status:** **`STAGE-2 CERTIFIED`** (Stage-1 manuscript plus independent hostile referee certification, errata `E1–E11` absorbed; 61/61 independent exact checks; 38/38 Stage-1 checksums replayed). These are paper proofs. There are 0 lines of Lean. The Collatz conjecture remains open.
> **Explicit dependency map (`[R]`):**
> - **(D12)** Dossier #12 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)) §6.3, conditional transport lemma (12): natural-density block reset. Load-bearing for Lemma 15.2 and hence Theorems 15.3 and 15.4. Tao's theorem itself is stated in *logarithmic* density and is **not** a substitute.
> - **(Tao)** Tao 2019, arXiv:1909.03562: Prop. 1.14 (fine-scale mixing, absolute continuity of the fair law), §7 Lemma 7.2 and Prop. 7.3, (7.10) (pair-sum Fourier decay). Used in Lemma 15.2 and Theorem 15.11(b).
> - **(Merge)** Petojević–Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*, arXiv:2611.39424 v1, Cor. 13.41 (p. 105): for `T_r` with `r` odd and `d_r = |r|/3^{v_3(r)}`, Haar-a.e. `N` and `N + c` merge with equal multiplication counts when `d_r | c`. For `r = ±1`, `d_r = 1`. Same input as Dossier #10 Thm 10.2a. Used only in Theorem 15.3(c).
> - **(D6, D9)** Dossier #6 ([`divergent-orbit-3adic-singularity.md`](divergent-orbit-3adic-singularity.md)) Clause 2 and Steps 3–4; Dossier #9 ([`divergent-orbit-atoms-complexity-hankel.md`](divergent-orbit-atoms-complexity-hankel.md)) Theorem 9.1(b). Used in Theorem 15.7.
> - **Zero `[R]`:** Theorems 15.1, 15.5, 15.6, 15.8, 15.9 and 15.10, and Theorem 15.11(a) and (c).
>
> **Scope Boundary:** Permanent theory and barriers. Every statement transfers verbatim to `3x − 1` (Meta-Barrier `F1`), and Part II transfers to `3x + 5` by unit scaling. **No** cycle exclusion and **no** `NoDivergence` leverage: Theorem 15.7 is a necessary condition on a hypothetical divergent orbit.

---

## 0. Conventions

For `d = ±1`, `T_d(2x) = x` and `T_d(2x+1) = (3(2x+1)+d)/2`. `λ = log_2 3`, `γ = 2 − λ`, `β = log_2 5`. For a start `n` uniform on `{1, …, X}` put `L = log_2 X`. For a floor `B`, `y_B(x)` is the first odd `T_d`-state `≤ B` (time zero included), `r_B(x)` is the first state `≤ B`, `k_B` is the odd count and `τ_B` is the shortcut time. For `x > B`, `r_B ∈ (B/2, B]` and `y_B = oddpart(r_B)`. A *table* is `F = g ∘ y_B`, with a specified value on a miss.

For Part II, logarithms are natural. `m` is Haar probability on `ℤ_3`, `w_e = p(1−p)^{e−1}` (`e ≥ 1`), `G_j` are iid with law `w`, `S_j = G_1 + … + G_j`, and

$$X = \sum_{j\ge1} 3^{j-1}2^{-S_j},\quad \mu_p = \mathcal L(X),\quad \mu_n = \mathcal L(X \bmod 3^n),\quad W_n = 3^n\mu_n(\cdot \bmod 3^n).$$

Then `X = A_n + 3^n 2^{−S_n} X'` (5), with `A_n = Σ_{j≤n} 3^{j−1}2^{−S_j}` and `X'` an independent copy. `μ_p` is the projection of `Bernoulli(p)` past parity sequences under the Dossier #6 map `π_3` (offset 1). Unit scaling, including by `−1`, preserves everything below. Put

$$b_q = \log(1-(1-p)^q) - q\log p,\quad r_q = 3^{q-1}e^{-b_q},\quad \psi(q) = \log r_q,\quad h(p) = -\log p - \tfrac{1-p}{p}\log(1-p).$$

`p_c` is the unique root of `h(p) = log 3`; this is the `p_c(3)` of Dossier #6. `q_*(p) > 1` is the unique root of `ψ = 0` when `1/3 < p < p_c`.

---

## Part I — Late landings

### Theorem 15.1 (Asynchronous decoding) `[P]`

For a shortcut word `w` of length `t` with ones at `i_1 < … < i_k`, put `C(w) = Σ_j 3^{k−j}2^{i_j}`. Then `2^t T_d^t(x) = 3^k x + dC(w)`, and the parity map on `ℤ/2^tℤ` is a bijection.

(a) If `an` (`a ∈ {1,5}`) has word `w` and landing `y` at time `t`, then `n = (2^t y − dC(w))/(a3^k)`.

(b) Uniformly for `B ≤ X^{1/20}`, outside probability `O(X^{−c})` the word of the first coordinate to land, together with its orientation (ties resolved toward `a = 1`), determines `n` with no landing value supplied.

(c) On any event with remaining lag `≥ s` and a decoded input, the next `s` bits of the other path have conditional TV distance exactly `1 − 2^{−s}` from fresh fair bits.

*Proof.* (a) is the identity, proved by induction on steps. For (b): with `j = ⌊L/2⌋`, outside `O(e^{−cL} + 2^j/X + X^{−0.1})` we have `n ≥ X^{0.9}` and at least `j/3` odd steps among the first `j`. Since each odd step satisfies `T(x)/(x/2) = 3 + d/x ≥ 2`, we get `B ≥ an·2^{j/3−t}`, i.e. `t ≥ 0.9L + L/6 − log_2 B − O(1) > log_2(aX) + 1`. No hit occurs before step `j`, because `X^{0.4} > B`. The parity bijection gives `an mod 2^t`, which has a unique representative in `[1, aX]`. Take a union bound over the two starts. (c) holds because a point mass has TV `1 − 2^{−s}` from the uniform law. `∎`

Two consequences: an odd landing divisible by 3 forces `k = 0`, so only the two unit classes mod 3 are meaningful colors; and the lag cannot be charged as fresh fair bits in inverse-tree counts.

### Lemma 15.2 (One-coordinate marginals at moving floors) `[P][R: D12 §6.3; Tao 1.14, §7]`

Let `B → ∞` with `B ≤ X^{1/2}`, fix an odd multiplier `a` and either sign. Uniformly in that range:

1. A hit occurs with probability `1 − o(1)`. Moreover `k_B(an) = (L − log_2 B)/γ + O_Pr(√L)` and `τ_B(an) = 2(L − log_2 B)/γ + O_Pr(√L)`.
2. `log_2 y_B(an) = log_2(an) + λk_B − τ_B + O_Pr(1/B)`. (1)
3. For any sets `E_B ⊂ [1, B]` with `|E_B| = o(B)`, `Pr(y_B(an) ∈ E_B) = o(1)`, and likewise for `r_B`.

*Proof outline (complete in the Stage-1 record; audited).* Reduce to odd octaves `[Y, 2Y)` with `log_2 Y = L + O(1)`. Apply the D12 transport lemma (12) with `k = 2⌊ℓ/20⌋` odd returns per block. Central clocks give `ℓ'/ℓ ∈ [0.9485, 0.9685]`. Each block reset costs `O(ℓ^{−1/4})` in TV, using Tao §7 pair-sum decay to erase high ternary digits and a local-CLT clock resampling at cost `O(√(b/k))`. Iterate while `ℓ > 1.06 log_2 B`. The errors sum to `O((log B)^{−1/4})`. On the final octave run `K = ⌊ℓ/4⌋` returns without reset (`1 − γ/4 < 1/1.06`).

For (1): the reciprocal-state error from the reset blocks is geometric, `O(log B · B^{−1.007}) = o(1/B)`. In the last block, visits of the partial walk `D_i = S_i − λi` to bounded intervals have a bounded second moment, which gives `O_Pr(1/B)` and a tight entry overshoot. The clocks follow from the variance maximal inequality on `O(L)` iid gaps, together with `λ + γ = 2`.

For (3): the union bound over potential hit indices gives `C_A E[sup_{j≤K+m} f_j(Z) · #visits]` with `f_j(z) = 3^j B^{−1}#{u ∈ E_B : u ≡ z (3^j)} ≤ 2`. The maximal inequality gives `sup f_j → 0` in Haar probability, hence in the law of the fair `Z`, which is absolutely continuous by Tao Prop. 1.14. Cauchy–Schwarz with the visit second moment finishes the argument. `∎`

### Theorem 15.3 (Late record with few partners; fixed-color predictor) `[P][R]`

Take `a_1 = 1`, `a_2 = 5`, `r_i = r_B(a_in)`, `k_i = k_B(a_in)` and `Δ = k_2 − k_1`.

(a) `Δ = O_Pr(√L)` and `‖log_2(r_2/r_1) − β − λΔ‖_{ℝ/ℤ} = O_Pr(1/B)`. (2)

(b) Off probability `η`, `(r_1, r_2)` lies in a relation of degree `O_η(1 + √L)` in each direction, and of degree `O_η(1)` given `Δ`. If `B/√L → ∞` and `B ≤ X^{1/2}`, the TV distance between the joint law of `(r_1, r_2)` (equivalently `(y_1, y_2)`) and the product of its marginals tends to 1.

(c) Let `F` be a fixed binary table at a fixed smaller floor `B_0`, or a component label with finitely many defects. Let `z ∈ (B/2, B]` be the unique real with `log_2 z ≡ log_2 r_1 + β + λΔ (mod 1)`. Then `Pr(F(⌊z⌉) ≠ F(5n)) → 0`. The reciprocal predictor uses `−Δ`. Either orientation may be chosen from the data.

*Proof.* (a) is (1) for `a = 5` minus (1) for `a = 1`, using `τ_2 − τ_1 ∈ ℤ`. An arc of log-phase width `C/B` contains `O(C)` integers of `(B/2, B]`. Taking the union over the `O_η(√L)` values of `Δ` gives (b)'s degree bound. Under the product law, given `r_1`, the partner must lie in a set of size `o(B)`. By Lemma 15.2(3) applied to maximizing sets, the probability of that is `o(1)`, while the joint law gives it mass `≥ 1 − η`.

For (c), discard a fixed-width neighborhood of the endpoints (negligible by 15.2(3)). Then `|⌊z⌉ − r_2| ≤ C_η`. By (Merge), for each fixed shift `j`, the set of integers `x` with `F(x+j) ≠ F(x)` lies in {no balanced merger by time `t`} `∪ {x ≤ B_0 2^t}`. The first is a dyadic cylinder union of Haar mass `→ 0` as `t → ∞`. So the exceptional set has density zero, and 15.2(3) removes it at `r_2`. Edge invariance above `B_0` gives `F(5n) = F(r_2)`. Let `η → 0`. `∎`

The data in (c) carry `½log_2 L + O_η(1)` bits beyond the intermediate landing. At `B = 2^{L^{1/3}}`, both paths have already used far more than `L` parity bits.

### Theorem 15.4 (Extremal landing tables) `[P][R]`

(+) For `√L = o(B)`, `B ≤ X^{1/2}`, there are odd tables `g` with `Cov(g(y_B(n)), g(y_B(5n))) → 1/4` for both signs. A single table serves both signs.

(−) For fixed `0 < ε < 1/2` and `2^{L^{1/2+ε}} ≤ B ≤ X^{1/2}`, there are tables with covariance `→ −1/4`. Any target angle is attainable.

*Proof.* Use `g(y) = 1{ {h log_2 y} < 1/2 }`. By (1) and Lemma 15.2, modulo 1,

$$h\log_2 y_B(an) = h\log_2 n + h\log_2 a + e_h k_0 + o_{\Pr}(1), \tag{4}$$

provided `h = o(B)` and `√L‖hλ‖ → 0` (here `e_h` is the signed remainder of `hλ`). `{h log_2 n}` is asymptotically uniform after any deterministic rotation, because its Fourier coefficients are `|1 + 2πijh/ln 2|^{−1} → 0`. For (+) also require `‖hβ‖ → 0`. Pigeonhole on the `A × D` grid with `A = ⌈w√L⌉`, `D = ⌈w⌉` and `w^2√L = o(B)` gives such `h`, and `h → ∞` by irrationality. The two decisions then agree with probability `→ 1`.

For (−) require `‖hβ − 1/2‖ → 0`. Average Fejér weights over `|h| ≤ H = ⌊√B⌋` against nonnegative-coefficient bumps of radius `u = L^{−1/2−ε/4}` about `hλ ≡ 0` and `v = L^{−ε/4}` about `hβ ≡ 1/2`. The `b = 0` frequencies contribute `≥ c uv`. Frequencies with `max(|a|, |b|) > T = L^{1/2+ε/2}` contribute `o(uv)`. For retained `b ≠ 0`, `‖aλ + bβ‖ ≥ e^{−C(1+|a|+|b|)}`, from `3^a5^b ≠ 2^j` by clearing denominators. So the Fejér factor is `≤ e^{4CT}/B = o(T^{−2})`. A positive average yields `h ≠ 0`.

*Why the threshold.* The only linear-form input is this exponential bound, so `H^2 ≍ B` must beat `e^{CT}` with `T ≈ L^{1/2+}`. A polynomial lower bound for linear forms in `log 2, log 3, log 5` (Baker–Wüstholz) would allow `B ≥ L^K` in the same computation. This is a remark, not a certified claim. `∎`

*Uniform version.* Given `η`, one `h_B` per large `B` (`A = ⌊c_1B⌋`, `D = ⌈c_2⌉`) gives covariance `≥ 1/4 − η` for every `B^2 ≤ X ≤ 2^{c_3B^2}`. For fixed `h` and fixed `B`, the mismatch `‖hλ‖ > 0` and the error `h/B` persist. **Fixed-table, fixed-floor independence remains open.**

*Finite data `[C]`* (exact integer counts; rows reproduce by checksum). For the minus five-basin covariance at multiplier 5, the values at `N = 10^3, …, 10^7` are `.035282, .036633, .015827, .006710, .002964`. The `N = 10^5` value was independently recomputed as `158267648/10^{10}`. The half-circle test of `53 log_2 y` at `B = 1000`, fitted on `[1, 10^6]` and evaluated on `(10^6, 10^7]`, gives `0.160112` (minus) and `0.145804` (plus). Exact brackets: `2^{84003} < 3^{53000} < 2^{84004}` and `2^{123062} < 5^{53000} < 2^{123063}`. An exact `−1/4`-type frequency is `h = 306` (`frac(306λ) < 1/128`, `|frac(306β) − 1/2| < 5/128`), with finite covariance `−0.0436` at `B = 1000`, `n ≤ 6·10^4`. These are finite effects only; no limit inferior is claimed.

---

## Part II — The 3-adic Rényi spectrum

### Theorem 15.6 (Exact spectrum) `[P]`, zero `[R]`

For every `p ∈ (0,1)` and every real `q > 1`,

$$D_q := \lim_{n\to\infty}\frac{-\log\sum_x\mu_n(x)^q}{(q-1)n\log 3} = \min\Big(1, \frac{b_q}{(q-1)\log 3}\Big),\qquad \lim_{n\to\infty}\frac{1}{n}\log\int W_n^q\,dm = (\log r_q)_+. \tag{6}$$

The collision-rate transition is at `p = 1/2`, since `r_2 = 3p/(2−p)`.

*Step 1 (variational identity).* For a reference law `M`, a finite output `Z` and `Q ≪ M`,

$$qD(Q\|M) + (q-1)H_Q(Z) \ \ge\ P(M_Z) := -\log\textstyle\sum M_Z^q, \tag{7}$$

with equality exactly for the output power tilt `dQ/dM ∝ M_Z(Z)^{q−1}`. (The difference is `qE[D(\text{fibers})] + D(Q_Z‖M_Z^q/ΣM_Z^q)`.)

*Step 2 (bounds).* `P_n = P(μ_n)` is superadditive. The conditional law after an `i`-trit cylinder is a mixture of affine unit images of `μ_j`, and `v ↦ Σv^q` is convex and permutation invariant. Hence `P = lim P_n/n = sup P_n/n`, and the diagonal and counting bounds give `0 ≤ P ≤ min((q−1)log 3, b_q)`. (8)

*Step 3 (budgets).* Suppose both bounds in (8) are strict. Fix an integer `C` (chosen below), `N = Cn` and `m' = (C−1)n`. Let `W` be the first `n` gaps, `S` their total, `R = A_n mod 3^n`, `U = (A_n − R)/3^n mod 3^{m'}`, `V = 2^{−S}X' mod 3^{m'}` and `Z = U + V`. The output `(R, Z)` has law `μ_N`. Under the equality tilt `Q` of (7),

$$P_N = \underbrace{qD(Q_W\|w^{\otimes n}) + (q-1)H(R)}_{A\ \ge P_n} + \underbrace{qE\,D(Q_{V|W}\|v_S) + (q-1)H(V|W)}_{B\ \ge P_{m'}} + (q-1)I(Z;W|R). \tag{9}$$

Since `P_N − P_n − P_{m'} = o(n)`, we get `A = nP + o(n)`, `B = m'P + o(n)` and `I(Z;W|R) = o(n)`. Replacing `W` by `(R,S)` in `B` lowers it by exactly `(q − (q−1))I(V;W|R,S)` and keeps it `≥ P_{m'}`, so `I(V;W|R,S) = o(n)`. Under the tilt, prefix and tail are **not** assumed independent; only these budgets are used. From (7) with output `W`, `(q−1)H(W|R) ≥ nb_q − A`.

*Step 4 (decoding the prefix; all `p ∈ (0,1)`, `q > 1`).* By Hölder and Step 2,

$$\frac{dQ_W}{dw^{\otimes n}} = e^{P_N}\mu_n(R)^{q-1}\sum_v v_S(v)\,v_R(U+v)^{q-1} \le e^{P_N - P_{m'}} \le e^{\kappa n},\qquad \kappa = (q-1)\log 3 + 1, \tag{10}$$

for large `n`, with `κ` independent of `C`. The Cramér rate of geometric(`p`) gaps at mean `K_0` grows linearly in `K_0`, with slope `log(1/(1−p))`. So there is a finite `K_0 = K_0(p, κ)` with `E_Q[S·1_{S>K_0n}] = o(1)`, and `E_QS = O(n)`, `H(S) = O(log n)`. Choose `C` with `C log 3 > K_0 log 2 + log(3/2)`. The integer `b = 2^SA_n < 2^S(3/2)^n` decodes the word (`b − 3^{n−1} = 2^{G_n}b'`, `b'` odd), so `(R, U, S)` determine `W` on `{S ≤ K_0n}`. Therefore `H(U|R,S) ≥ cn` with `c = (b_q − P)/(q−1) − o(1) > 0`. (11)

*Step 5 (windows on `ℤ/3^J`).* Put `E = (R,S)` and `δ = log 3 − P/(q−1) > 0`. Since `H(U|E,V) ≥ cn − o(n)`, a fraction `ρ > 0` (independent of `J`) of digit positions have mean conditional entropy `≥ ε_0`. Cut the upper digits into windows of size `J` at an offset placing `≥ ρm'/J` such positions first. With `𝒟_i = (E, U_<, V_<)`, the first trit of `U_i` has conditional entropy `≥ ε_0/2` with probability `≥ ρ'`.

Expanding `B` by window, each local cost is `≥ P_J`. Conditioning on `𝒟_i` instead of `(W, V_<)` costs `I(V_i;W|𝒟_i)`, and these sum to `≤ I(V;W|E) = o(n)`. A window with `H(V_i|𝒟_i = 𝔡) > J(log 3 − δ/2)` has excess cost `≥ (q−1)Jδ/2`. Since `P_J/J → P`, for large `J` the total probability of such windows is `< ρρ'm'/(3J)`. Also `Σ_i I(U_i;V_i|𝒟_i) ≤ Σ_i I(W;V_i|𝒟_i) = o(n)`.

For independent `U, V` on `ℤ/3^J` with `H(U mod 3) ≥ ε_0/2` and `H(V) ≤ J(log 3 − δ/2)`, compactness gives `H(U+V) − H(V) ≥ γ_J > 0`. Equality would make `V` invariant under a unit translation, hence uniform. By continuity, `H(U+V) − H(V|U) ≥ γ_J/2` whenever `I(U;V) ≤ η_J`.

Finally `I(Z;W|R) = H(Z|R) − H(V|W) ≥ Σ_i [H(Z_i|𝒟_i) − H(V_i|U_i,𝒟_i)]`. The carry is fixed given `𝒟_i`, and every term is `≥ 0`. This gives `Ω_J(n)`, contradicting (9). Hence `P = min((q−1)log 3, b_q)`. `∎`

No Euclidean inverse theorem, no Hochman-type entropy-growth theorem and no Fourier estimate is used. The only additive-combinatorial input is the fixed-`J` compactness on the finite cyclic group `ℤ/3^J`.

### Theorem 15.5 (Bounded prefactor) `[P]`

If `E_*(2^G/3)^{q−1} < 1` (12), where `w^*_e = w_e^q/Σw^q`, then `∫W_n^q dm / r_q^n` increases (non-strictly) to a finite positive constant. Condition (12) by itself forces `r_q > 1`. It holds for every `q = 2`, `p > 1/2`, since `E_*(2^G/3) = 2(1−r^2)/(3(1−2r^2)) < 1 ⇔ r = 1−p < 1/2`, with equality `E_* = 1` at `p = 1/2`.

*Proof.* The lower bound `M_{n+1} ≥ r_qM_n` comes from keeping separate branch powers. For the upper bound: `(Σ_s r^s l_s)^q ≤ C_{r,q,ξ}Σ_s r^{qs}l_s^{q+ξ}`. Within a (total, residue) fiber the points `z = 2^sA_n/3^n` are spaced `≥ 1`, so `l^{q+ξ} ≤ (q+ξ)Σ(1+z)^{q−1+ξ}`. Hence `∫W_n^q ≤ Cr_q^nE_*(1+z)^{q−1+ξ}`, where `z = ⅓Σ_{j<n}Π_{i≤j}(2^{G_i}/3)` under `w^*`. This is bounded by (12) at a slightly larger exponent, using subadditivity or Minkowski. If `r_q ≤ 1`, this would contradict `∫W_n^q ≥ 1` or Theorem 15.8. `∎`

### Theorem 15.11 (Integrability wall) `[P]`; (b) `[P][R: Tao]`

(a) If `r_q = 1`, `μ_p` has no `L^q` density. Write `f = Σw_ef_e`. Then `∫(Σw_ef_e)^q ≥ r_q∫f^q`, with equality only for a.e.-disjoint supports. But `f_{e+2·3^j}` is `f_e` rotated by the unit `4^{−3^j} → 1`, and a positive-measure set meets its small unit rotations. If `r_q > 1`, the diagonal alone excludes `L^q`.

(b) At `p = 1/2` (`q_* = 2`), `f ∈ L^q` for every `1 < q < 2`, by interpolating `‖W_n − W_{n−1}‖_1 = O_A(n^{−A})` (Tao 1.14) with `∫W_n^2 = O(n^2)`. There is no `L^2` density.

(c) Classification of exponential rates, using convex `ψ` with `ψ(1) = 0`, `ψ'(1) = log 3 − h(p)` and `ψ'(∞) = log(3p)`:

| `p` | Rate for `q > 1` |
|---|---|
| `0 < p ≤ 1/3` | zero for every `q` |
| `1/3 < p < p_c` | zero for `q ≤ q_*(p)`, positive above, no `L^{q_*}` density |
| `p = 1/2` | `q_* = 2`, `L^q` exactly for `q < 2` |
| `1/2 < p < p_c` | `1 < q_* < 2` |
| `p ≥ p_c` | positive for every `q > 1`; singular (Thm 15.10) |

A zero rate does not imply bounded moments. In addition, `lim n^{−1}log‖W_n‖_∞ = max(0, log(3p))`.

### Theorem 15.9 (Upper-tail law) `[P]`

For `1/3 < p < p_c`, write `q_0 = q_*(p)`, `v_0 = ψ'(q_0) > 0` and `v_∞ = log(3p)`. For `0 < t < v_∞`,

$$\lim_{n\to\infty} -\frac1n\log m\{W_n \ge e^{nt}\} = \begin{cases} q_0t, & 0 < t \le v_0,\\ qt - \psi(q),\ \psi'(q) = t, & v_0 < t < v_\infty.\end{cases} \tag{13}$$

*Proof.* The upper bound is Markov plus (6), optimized over `q`. For the lower bound, the `q`-tilted law is geometric with parameter `1 − (1−p)^q` and entropy `h_* = log 3 − (qv − ψ(q)) < log 3`. Its typical `k`-cells (Theorem 15.10) number `e^{k(h_*−o(1))}`, and each contains a word of original weight `e^{k(ℓ_*+o(1))}`. Take `k = ⌊an⌋`. The tail cost is `e^{−o(n)}` because `d_p = 1`. Let `a ↓ t/v_0` at `q = q_0`, or `a = 1`, `v ↓ t`. No differentiability at the corner is needed. `∎`

### Theorem 15.10 (Exact dimension; critical singularity) `[P]`

(a) For `μ_p`-a.e. `x`, `lim −log μ_n(x mod 3^n)/(n log 3) = d_p := min(1, h(p)/log 3)`. Hence `dim_H μ_p = d_p`. Every `p > p_c` gives a purely singular law, and there is no dimension drop at or below `p_c`.

(b) `μ_{p_c}` is singular, with full dimension. Under the coding law `M_n = Σ_{j≤n}log(3w_{G_j})` is a mean-zero nondegenerate random walk, so `sup M_n = ∞` a.s. Also `W_n(X) ≥ e^{M_n}`, whereas `m(sup_n W_n > u) ≤ 1/u`.

### Theorem 15.7 (Strict pointwise Div-Sing improvement) `[P][R: D6, D9]`

For every divergent positive `3x ± 1` trajectory and every weak-* cluster point `ν` of its ternary empirical measures,

$$\nu_{\mathrm{sing}}(\mathbb Z_3)\ \ge\ \nu(D_\nu)\ \ge\ \tilde\mu(P \ge p_c)\ >\ c_* = \frac{\theta-p_c}{1-p_c} \approx 0.0558695676285,\qquad \theta = \frac{\log 2}{\log 3}. \tag{15}$$

Here `μ̃` is the shift-invariant parity limit of Dossier #6 Clause 2 and `P` is its almost-sure past odd frequency.

*Proof.* By Dossier #6 Step 3, `μ̃`-a.e. `ω` has `\overline{\dim}_{loc}(ν, π_3ω) ≤ h(ω)/(P(ω)log_2 3)`, where `h(ω)` is the entropy of its ergodic component. Points where this is `< 1` lie in `D_ν`, which is Haar-null by the Dossier #6 maximal-ball lemma. That covers every `ω` with `P > p_c` (since `h ≤ H_2(P) < P log_2 3`), and every `ω` with `P = p_c` whose component has entropy `< H_2(p_c)`.

The remaining components have `P = p_c` and entropy exactly `H_2(p_c)`. Such a component is the single measure `Bern(p_c)`: maximal entropy forces `ω_0` to be independent of the past. The corresponding part of `μ̃` is `α·Bern(p_c)`, which projects to `α·μ_{p_c}` (up to the unit `d`). By Theorem 15.10(b), `ν(B_n(z))3^n ≥ αe^{M_n}` is unbounded on it, so these points lie in `D_ν` too. Therefore `ν(D_ν) ≥ μ̃(P ≥ p_c)`.

Markov on `1 − P` with `E P ≥ θ` gives `μ̃(P > p_c) ≥ c_*`. Equality would force `P ∈ {1, p_c}` a.s. (in particular `μ̃(0^ℤ) = 0`), hence `μ̃(P ≥ p_c) = 1 > c_*`. `∎`

No ergodicity, atom or absolute-continuity assumption is made. The `μ({0})` component projects to the absolutely continuous `μ({0})·Haar_{ℤ_3^×}` (Dossier #9 Thm 9.1(b)) and is excluded in the equality case. The extremal mixture `(1−c_*)Bern(p_c) + c_*δ_{1^ℤ}` projects to a purely singular law. This shows that the sharpness discussion in Dossier #6 §3 concerns only what that method *certifies*.

**No uniform increment.** If `p_j ↑ p_c` had absolutely continuous `μ_{p_j}`, the stationary mixtures `(1−a_j)Bern(p_j) + a_jδ_{1^ℤ}`, with `a_j = (θ−p_j)/(1−p_j) ↓ c_*`, would have singular mass exactly `a_j`. These are abstract stationary laws, not claimed to arise from orbits. `[H]`

### Theorem 15.8 (Linear divergence on the whole critical curve) `[P]`

For `1/3 < p < p_c` and `q = q_*(p)`, `∫W_n^q dm ≥ 1 + c_{p,q}n`, with no absolute-continuity input.

*Proof.* Exactly,

$$M_n(q) - r_qM_{n-1}(q) = \int W_n^q\Big(1 - \sum_{e\ge1}\Pr(G_1 = e \mid X \bmod 3^n)^q\Big)dm. \tag{17}$$

We have `H(G_1 | X mod 3^n) = h(p) − (H_n − H_{n−1}) ≥ h(p) − log 3 > 0`. Truncating at a fixed `K` costs less than half of this. With `μ_n`-probability `≥ a > 0`, the posterior has entropy `≥ (h − log 3)/4`, so `1 − Σb^q ≥ κ > 0`. Hölder gives `∫_E W_n^q ≥ μ_n(E)^q`. At `r_q = 1`, sum the increments starting from `M_0 = 1`. For `r_q < 1` the same argument gives `M_n ≥ r_q^n + c(1−r_q^n)/(1−r_q)`. `∎`

At `p = 1/2`, `q = 2`, the exact increments are `0.6667, 0.4762, 0.4616, 0.4642, 0.4655, 0.4662` for `n = 1, …, 6`.

### Theorem 15.12 (Absolute continuity and Fourier) `[P]`

(a) If `μ_p` is absolutely continuous, its density lies in some `L^{1+ε}`. The argument uses uniform integrability of affine unit copies, stopping at density `K` times the parent density with overshoot `≤ 3`, and `μ(≥ j\text{ stops}) ≤ 2^{−j}`.

(b) A nonzero absolutely continuous part forces pure absolute continuity, because the branches preserve the Lebesgue decomposition and the fixed point is unique.

(c) Uniformly in `3 ∤ ξ`, `|\hat\mu_n(ξ)| ≤ n^{−D_2/4+o(1)}`, and `O_p(n^{−D_2/4})` for `p > 1/2`. Split off `j = ⌊½log_3 n⌋` final gaps. Atoms of `S_{n−j} mod M` (`M = 2·3^{j−1}`) are `O_p(1/M)`, `2^s` runs over all units mod `3^j`, and Cauchy–Schwarz with Parseval gives `≤ C(3^j/M)^{1/2}(Σμ_j^2)^{1/2}` with `3^j/M = 3/2`. This decay is too weak to decide absolute continuity: singularity holds at `p_c`.

**Open `[H]`.** For each `p ∈ (0.550024, p_c)`, it is open whether some `1 < q < q_*` has bounded `M_n(q)`, or whether every such `q` has `M_n(q) ↑ ∞` subexponentially; the latter would mean pure singularity of dimension one. The threshold `0.550024` is quoted from Leen (Zenodo 23268832 v1, source MD5 `d840e0999956e080e9ab1f6eed96ad85`). The full `L^2` region below `1/2` is also open.

---

## Certified constants and brackets `[C]`

| Quantity | Exact rational enclosure |
|---|---|
| `θ = log 2/log 3` | `[0.6309297535714, 0.6309297535715]` |
| `p_c` (`h(p_c) = log 3`) | `[0.6090897679238, 0.6090897679239]` |
| `c_*` | `[0.0558695676283, 0.0558695676285]` |
| `q_*(0.45)`, `q_*(0.51)`, `q_*(0.55)`, `q_*(0.57)`, `q_*(0.60)` | `(3.088, 3.089)`, `(1.855, 1.856)`, `(1.413, 1.414)`, `(1.249, 1.250)`, `(1.051, 1.052)` |
| `q_*(1/2)` | `2` exactly (`(3/2)^2 + 3/4 = 3`) |

Each `q_*` bracket was certified by a sign change of `(3p)^q + 3(1−p)^q − 3` at `q = m/1000`, using interval logs and exponentials.

Monotone-floor DP enclosures (scale `2^{60}`; rigorous lower bounds, with the unassigned mass certifying the error):

| `p` | `d_{13}` | `M_8(2)` | `M_{13}(2)` |
|---:|---:|---:|---:|
| 0.25 | [0.96836, 0.96838] | [1.63719, 1.63720] | [1.63725, 1.63726] |
| 0.50 | [0.92179, 0.92181] | [4.93174, 4.93175] | [7.27251, 7.27252] |
| 0.61 | [0.83066, 0.83067] | [19.81315, 19.81316] | [87.76357, 87.76358] |
| 0.75 | [0.61761, 0.61763] | [147.01946, 147.01947] | [2978.16511, 2978.16512] |

Finite `d_j` values approach `d_p` from below (`H_n − H_{n−1}` is nondecreasing). They cannot certify a dimension deficit.

---

## Controls and scope

| Control | Effect |
|---|---|
| `3x − 1` (cycles 5, 17) | All of Part I and Part II hold verbatim. No exclusion can follow from these features alone. |
| `3x + 5` (cycle 187) | Unit scaling by 5 preserves Haar measure. Theorem 15.7 transfers. |
| `5x + 1` | The downward drift of Lemma 15.2 fails (`2 − log_2 5 < 0`). The entropy argument has a base-5 analogue with a different threshold. |
| Carry-free `𝔽_2[t]` | The parity bijection persists. The real-log estimate (1) and the integer spacing of Theorem 15.5 fail. |
| Bounded positive edits | The fixed additive digit in (5) fails on an explicit odd-to-odd growth ray. |

**Gate.** There is no positive-integer exclusion at `2^{71}` or any other floor. Retain these results as theory and barriers. They are not stand-alone proof engines.

## Reproduction

All `[C]` claims are reproduced by a standard-library verification script with exact `int`/`Fraction` arithmetic, organized in sections (decode, census, tables, dp, brackets). Each section runs in under 3 s and 15 MB. Of its 61 checks, 48 are exact and 13 are floating-point diagnostics. The Stage-1 C programs (exact 64-bit orbit caches to `5·10^7` and monotone 128-bit DP) reproduce all archived data by SHA-256 checksum (38/38).
