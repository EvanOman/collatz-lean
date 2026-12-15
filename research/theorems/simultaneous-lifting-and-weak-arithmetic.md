# Stage-2 Certified Permanent-Theory Dossier #13 — Simultaneous Lifting Norms, Radial Failure, and the Bounded-Arithmetic Cost of a Collatz Run

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`**. Stage-1: Wave 106A, Continents 89–90. Independent hostile referee: Wave 108. `29/29` independent exact checks pass. Errata `E1–E11` are absorbed; there are `0` fatal errors. Paper proofs; 0 lines of Lean.
>
> **External Dependency Map (`[R]`):**
> - **(Sh)** J. C. Shepherdson, *A nonstandard model for a free variable fragment of number theory*, Bull. Acad. Polon. Sci. 12 (1964) 79–86: the explicit Puiseux model satisfies IOpen. See also Glivická–Glivický, arXiv:1701.02001, for the characterization "models of IOpen = integer parts of real closures". Used in Theorem 90.1 only.
> - **(Buss)** S. Buss, *First-Order Proof Theory of Arithmetic* (Handbook of Proof Theory, Ch. II), §1.2.7.1 (Parikh's theorem) and §1.3.1 (`IΔ₀`, `Ωₙ`). Definitions for 90.3–90.4. Parikh is used only for an alternative proof.
> - **(Sat)** Existence of countably saturated elementary extensions of `(ℕ, +, ·)` (standard model theory). Used in 90.2 and 90.4.
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi 10 (2022) e12 (arXiv:1909.03562): Thm 1.3, Lemma 2.2, Lemmas 7.2–7.9, Prop. 7.3, (7.8)–(7.10). Used in 90.6 only.
> - **(D9)** Dossier #9 Theorem 9.5 (internal, certified). Used in 90.5(d).
> - **Zero `[R]`:** Theorems 89.1–89.4, 89.6, 90.5(a)–(c). Theorem 89.5 uses only textbook probability (local CLT, Donsker-type bridge limits, Littlewood–Offord antichain bounds).
>
> **Scope Boundary:**
> - **Radial data is insufficient.** At infinitely many coprime upper signatures, two legal residuals with identical degree and identical root moduli have `K`-norms exponentially below and above `|D|`. A purely radial threshold is **FAST-KILLED**.
> - **Typical norms are walls.** For uniform necklaces the `K`-norm has log-size `W log 2 ≍ K^{3/2}`. At bounded linear conductor every exact single-resultant size test has log-size `(n/2) log K + O_P(K)`. Typical size exclusion is **FAST-KILLED**.
> - **A simultaneous norm survives.** The nonzero skew norm `Z` excludes a coprime-necklace family of full exponential counting rate `2^{c_γ K − o(K)}`, and dense bounded-span families with `R_odd → 3`. The counting rate gives **no** lower bound on the covered fraction. A fractional arc gap alone does **not** exclude (see the `(7, 11)` minus control).
> - **Weak arithmetic, for the Gödel-β-coded sentences only:** `IΔ₀ ⊢ Ω₁ ↔` every power of two has a β-run to 1, and `IΔ₀ ⊢ Tot^β ↔ Exp`, the latter already from input 4 over `Ω₁`. These thresholds measure the **representation** of a run, not Collatz dynamics. None of the models contains a standard escaping integer, and nothing here bears on the truth of the conjecture.
> - **Open:** uniform control of the supports left uncovered by `Z` (Gap 1); turning prime-order detection into exclusion at growing simultaneous moduli (Gap 2); the strength of full `Φ^β` and coded repetition over `Ω₁` (Gap 3); minimal subsystems for the general logarithm theorem and for Tao 1.3.

---

## 0. Conventions

**Signatures and the cycle data.**
- Odd-to-odd exponents are `a_j ≥ 1` (`j < K`), with `S = Σa_j`, `p = S − K`, `A_j = Σ_{i<j} a_i`, and `0 < p < K`, `gcd(K, S) = 1`.
- `D = 2^S − 3^K`, `Q = Σ_{j<K} 3^{K−1−j}2^{A_j}`, `M = gcd(|D|, Q)`.
- `γ = log₂ 3`, `λ = S − γK`, `c_γ = γ log₂ γ − (γ − 1) log₂(γ − 1)`.
- A positive `+1` cycle needs `D > 0` and `M = D`. *Upper* signatures have `0 < λ < 1`.

**The residual polynomial.**
- `e_j = KA_j − Sj` (`K`-periodic), `z_j = e_j − min e`, `W = max z_j`, `L = W − K + 1`.
- `E` is the union of the rays `z_j + Kℕ`. It is closed under `+p` and `+K`.
- `F = Σ_j t^{z_j} = G_K H`, with `G_K = Σ_{i<K} t^i` and `H = (1 − t)Σ_{i∈E} t^i = 1 + (t − 1)Σ_{i∉E} t^i`.
- `H` is monic of degree `L`, has alternating `±1` coefficients starting at `+1`, and has support size `q`.

**τ and logarithms.** For `uS + vK = 1`, `τ = 3^u 2^v mod |D|` satisfies `τ^K = 2` and `τ^S = 3`. Logs are natural unless marked.

## 1. Theorem 89.1 — Encoder and logarithmic potential `[P]`, zero `[R]`

**(a)** `F(τ) = τ^{−min e} 3^{−(K−1)} Q` and `(τ − 1)G_K(τ) = 1` mod `|D|`. Hence `M = gcd(|D|, H(τ))`.

**(b)** For a relation `Bτⁿ = A` with `2,3`-smooth `A ≠ B`, put `r = (A/B)^{1/n}` and `R_n = |Res(Bt^n − A, H)| = B^L ∏_{ζⁿ=1} |H(rζ)|`. Then `R_n ≠ 0`, `M ∣ R_n`, and
$$\log R_n = L\log B + n\log\mathcal M_r(H) + \log E_n,\quad E_n=\prod_{|\alpha|\le r}|1-(\alpha/r)^n|\prod_{|\alpha|>r}|1-(r/\alpha)^n|,\tag{1}$$
with `𝓜_r(H) = ∏ max(r, |α|)`. The word is excluded iff `R_n < |D|`; equality does not exclude.

**(c)** `R_n ≤ (A + B)^L 𝓜₁(H)^n` (2). In particular the `K` relation excludes `𝓜₁(H) < (|D|/3^L)^{1/K}`.

**(d)** For `r ∈ {2^{1/K}, 3^{1/S}, (3/2)^{1/p}}`: `r^L ≤ 𝓜_r(H) ≤ r^L √K` and `1 ≤ 𝓜₁(H) ≤ √K`.

**(e)** `log|D| = K log 3 + O(log K)` for `|λ| < 1` (by Theorem 90.5(b)).

**Proof.**
- (a): `τ^{e_j} = 2^{A_j}3^{−j}`, and `τ^K − 1 = 1`.
- (b): `|Bα^n − A| = B max(r, |α|)^n |1 − (·)^n|`. Roots of `H` are units, so they are not roots of `Bt^n − A`.
- (c): `|A − Bα^n| ≤ (A + B) max(1, |α|)^n`.
- (d): Jensen's formula and Parseval on the circle of radius `r` give `log 𝓜_r(F) ≤ ½ log Σ r^{2z_j}`. Then use `𝓜_r(G_K) = r^{K−1}`. ∎

## 2. Theorem 89.2 — Same radial data, opposite answers `[P][C]`, zero `[R]`

Let
$$C(t) = 1 + (t − 1)\sum_{j:\ \mathrm{bit}_j(\texttt{0x20366c6baff7f6})=1} t^j,\qquad f = 1 − t^{192} + t^{384},\qquad g = \sum_{j=0}^{6}(−t^{64})^j.$$
For odd `v` and `K = 1152v`, put
$$H_- = \frac{1 + t^v}{1 + t}\,(Cf)(t^v),\qquad H_+ = \frac{1 + t^v}{1 + t}\,(Cg)(t^v).$$

**Theorem 89.2.** `H_±` are legal residuals of degree `L = 439v − 1 < p` with identical multisets of root moduli. Their `K`-norms are `b^v` and `(127^{64}b)^v`, where `b = |Res(t^{1152} − 2, C)|` satisfies `(5/2)^{1152} < b < (29/10)^{1152}` and `127^{64}b > 3^{1152}`. For infinitely many coprime upper signatures with `K ≡ 1152 (mod 2304)` the two norms lie exponentially below and above `|D|`. Concrete examples are `v = 9, 13, 15` with `S = ⌈γK⌉`.

**Proof.**
- *Root moduli.* `f = Φ₆(t^{192})` and `g = Φ₁₄(t^{64})` have all roots on the unit circle, and so does `(1 + t^v)/(1 + t)`. The factor `C(t^v)` is common to both. So the root moduli of `H_±` agree, with multiplicity.
- *Legality.* `C`, `Cf` and `Cg` are alternating (`q = 25, 75, 175`). Odd-length blocks `c(1, −1, …, c)` preserve alternation. Since `L < p`, every gap is below `p`, and `E ⊇ [p, ∞)` is closed.
- *Norms.*
  - `Res(t^K − 2, (1 + t^v)/(1 + t)) = ±1`.
  - `Res(t^{1152} − 2, f) = ±1`, since `α^{1152} = 1`.
  - `Res(t^{1152} − 2, g) = ±∏_{ζ^7=1, ζ≠1}(2 − ζ^{18})^{64} = ±127^{64}`.
  - Substitution `t ↦ t^v` raises norms to the `v`-th power.
  - `b` is an exact integer, computed in two independent ways.
- *Infinitely many signatures.* Combine consecutive convergents `(K₁, S₁)` (above `γ`) and `(K₂, S₂)` (below) as `x(K₁, S₁) + y(K₂, S₂)`, with `x > 0 > y` bounded and coprime and with `(K, S) ≡ (1152, 1) (mod 2304)`. Then `gcd(K, S) = gcd(x, y) = 1` and `0 < λ → 0`. Finally, `|D| = 3^K(2^λ − 1)` lies strictly between the two norms for large `K`. ∎

**Consequence.** No cutoff depending only on `(K, S)`, `L` and the full radial potential `r ↦ 𝓜_r(H)` decides the `K`-size test. The angular factor `E_n` in (1) changes the answer at exponential scale.

## 3. Theorem 89.3 — Simultaneous Lifting Theorem `[P]`, zero `[R]`

Fix `m ≥ 1` with `gcd(m, K) = 1` and a shift `c ∈ ℤ`. For each `j` with `h_j ≠ 0` put `a(j) = [m(j + c)S^{−1}]_K` and `b(j) = (m(j + c) − Sa(j))/K`. Let `A_* = max a(j)` and `B_* = −min b(j)`. Choose `r₀ ∈ [0, m)` with `r₀K ≡ S (mod m)`, and put `n = (S − r₀K)/m`.

**Theorem 89.3.** The integer
$$Z = 2^{B_*}\prod_{\xi^m=1}\ \sum_j h_j\,\xi^{a(j)}3^{a(j)/m}2^{b(j)/m}\tag{3}$$
is **nonzero**, is divisible by `M`, and satisfies
$$M \le |Z| \le q^m\,2^{B_* + m(c+L)/K + (−λ)_+A_*/K} \le q^m\,2^{(A_*S + mL + (−λ)_+A_*)/K}.\tag{4}$$

**Proof.**
- *Ring.* `2^{r₀}Y^m − 3` is Eisenstein at 3, hence irreducible. `b ≡ −r₀a (mod m)`, so `J(Y) = Σ_j h_j 2^{(b(j)+r₀a(j))/m} Y^{a(j)} ∈ ℤ[1/2][Y]`. `Z = 2^{B_*}N(J)`, where `N` is the norm from `ℚ(Y)`, `Y^m = 3·2^{−r₀}`.
- *Integrality.* `∏_ξ J(ξY)` is invariant under `Y ↦ ζ_m Y`, so it lies in `ℤ[1/2][Y^m]`. After substituting `Y^m = 3·2^{−r₀}`, every surviving term has 2-exponent `Σb/m ≥ −B_*`.
- *Divisibility.* `Y ↦ τⁿ` is a ring map to `ℤ/|D|` sending `J ↦ τ^c H(τ)`, by the identity `na + K(b + r₀a)/m = j + c`. Also `N(J) ∈ (J)` by the adjugate. Hence `M ∣ Z`.
- *Bound.* `3^{a/m}2^{b/m} = 2^{(j+c)/K − λa/(mK)}` gives the first form. `B_* ≤ (SA_* − mc)/K` gives the second, for every `c`.
- *Nonvanishing.* (Uniform in `m`, `c` and `L`.)
  - Extend `s: t^j ↦ ξ^{a(j)}3^{a/m}2^{b/m}` linearly. Then `s(t^{j+K}) = 2s(t^j)`, and `(1 − t^K)H = (1 − t)F` gives `s(H) = s(tF) − s(F)`.
  - Every column `a ∈ [0, K)` receives exactly one term of `F` and one of `tF`.
  - Along a class `a = a₀ + mu`, the word index decreases by one and `b` decreases by `m a_{i−1}`. This uses `z_{i+1} + p = z_i + K(a_i − 1)`, valid **cyclically** because `e` is `K`-periodic.
  - The `Y^{a₀}`-coefficients of the two lists are `Σ_u 3^u 2^{v_u}` and `Σ_u 3^u 2^{v′_u}` over the same `u`-range, with strictly decreasing exponents.
  - If `J` vanished at one conjugate it would vanish identically modulo the irreducible polynomial. All such pairs would then agree, and peeling 2-adic valuations would force `v = v′` everywhere.
  - Then `F` and `tF` would have equal exponent sets, which is impossible since `min F = 0` and `min tF = 1`. ∎

**Optimal cut and the win condition.** Let `G(m)` be the largest cyclic gap of the support columns `{[mjS^{−1}]_K : h_j ≠ 0}`. Choosing `c` to put this gap on top gives `min_c A_* = K − G(m)`. Hence
$$\log_2|Z| \le m\log_2 q + \{(K − G(m))(S + (−λ)_+) + mL\}/K .$$
For upper signatures the bound wins iff
$$G(m)S/K > m(\log_2 q + L/K) + S − \log_2 D .$$
A fixed fractional gap does not suffice by itself. Degree and conductor costs remain, and a full hit `M = |D|` can never be beaten.

*Example (minus control).* `x = 17` under `3x − 1` has `(K, S) = (7, 11)`, `D = −139`, `M = |D|`, and `α = 1 − max_m G(m)/K = 4/7`. Every `|Z| ≥ 139`, and no `(m, c)` makes (4) win.

## 4. Theorem 89.4 — Full-rate and bounded-span exclusions `[P]`, zero `[R]`

**Theorem 89.4.** Along upper coprime signatures with `K → ∞`, put `T = ⌈log₂ K⌉` and `η = T^{−1/2}`. There are `2^{c_γ K − o(K)}` coprime necklaces with
$$\log_2 M \le (1 − η)S + O(K/T),\qquad \log_2(D/M) \ge (γ − o(1))K/\sqrt T ,$$
so each is excluded. (Use `m = 1`, or `m ≍ K/T²` coprime to `K`, with `c = 0`.)

For every fixed cap `C > 0`, the exclusions keep the full exponential counting rate of the legal masks with `L ≤ CK`. On the free band `L ≤ p` they leave `2^{p−o(K)}` masks, almost all with `q = Θ(K)`. These masks can be chosen with `L = p − o(K)`, hence `R_odd → 3`. The full-rate count gives no lower bound on the fraction of necklaces covered.

**Proof.**
- *Pinning.* Forbid the `O(ηK)` columns `a > (1 − η)K`. Pinning the least representatives at residues `j` and `j − 1` kills the `j`-class of `(1 − t)F = (1 − t^K)H` (`j ≠ 0`).
- *Intervals.* Break the cyclic index line at the `o(K)` pins and at the endpoints of intervals of length `≤ ⌊√T⌋`.
  - On an interval of length `l`, the letters minus one form a weak composition of `P = (lp + u_end − u_start)/K`.
  - By the cycle lemma, a fraction `≥ 1/l` of these compositions keep `z ≥ 0`. Legality is automatic.
  - Stirling and concavity give `2^{c_γ K − o(K)}`, which matches `C(S, K)/S`. The normalization `z₀ = 0` prevents overcounting.
- *Bound.* `z = O(K√T)`, so (4) gives the bound on `log₂ M`.
- *Two-log input.* Theorem 90.5(b) gives `λ ≥ K^{−O(1)}`, hence `log₂ D ≥ S − O(log K)`.
- *Bounded span.* Pinning changes `O_C(1)` predetermined bits per pin.
- *`R_odd`.* `|log₂ R_odd − W/K| ≤ |λ|`, because the cumulative correction minus its linear share varies by at most `λ`. ∎

*Finite instances* (`m = 11`, dense masks). At `K = 306`, `|Z|` has 412 bits and `|D|` has 476, while the raw `K, S, p, K − p` norms have 814/1294/671/609 bits. At `K = 1009` the figures are 1290 bits against 1599.

## 5. Theorem 89.5 — Typical and extremal sizes `[P, proof sketch; numerically corroborated]`

**(5) Uniform necklaces.** Along any coprime critical sequence,
$$\frac{\mathcal M_1(H)}{\sqrt K}\xrightarrow{\Pr} e^{−γ_E/2}\sqrt{\frac{γ−1}{γ}}\approx 0.4552,\qquad \log R_K = W\log 2 + O_{\Pr}(K\log K),$$
and `W/K^{3/2}` converges in law to `√(γ(γ − 1))` times the range of a standard Brownian bridge. For the `S`, `p` and `K − p` relations, replace `W log 2` by `L log A`.

**(6) Bounded conductor.** Uniform on legal masks with `L ≤ CK`:
$$\log\mathcal M_1(H),\ \log\mathcal M_r(H) = \tfrac12\log K + O_{\Pr}(1),\qquad \log R_n = \tfrac n2\log K + O_{\Pr}(K).$$

**Free band.** With independent fair gaps at sites `1 ≤ i < cK` (`0 < c ≤ γ − 1`) and `r = e^{a_K/K}`, `a_K → a ≥ 0`:
$$\log\mathcal M_r(H) − \tfrac12\log K \to J_c(a) = \tfrac12\log\Big(\tfrac14\int_0^c e^{2ax}\,dx\Big) − γ_E/2 .$$
The fraction of roots inside radius `e^{a/K}` tends to `∫₀^c xe^{2ax}dx / (c∫₀^c e^{2ax}dx)`.

**Extrema.**
- The minima are 0, attained at `H = 1`.
- `max log 𝓜₁ = ½ log K + O(1)`.
- `max log R_K` is `(K/2) log K + O_C(K)` under the cap. It is `(K − 1)(p − 1) log 2 + O(K)` without the cap, attained by `F = G_K(t^p)`, whose norm is `(2^p − 1)^{K−1}`.

**Proof outline.**
- *Constants.* Words are iid geometrics (mean `μ = p/K`) conditioned on their sum. `Z_j = e(e_jθ)` is a multiplicative Markov sum with step mean `φ = e(−v)/(1 + μ − μe(u))`. A martingale CLT gives `|F|²/K → V|G|²` with `V = (1 − |φ|²)/|1 − φ|²`. Then `E log|G| = −γ_E/2`, `∫ log|1 − φ| = 0` and `∫ log V = log(μ₀/(1 + μ₀))`.
- *Norm law.* `log R_K` follows from `F(rζ) = r^W F̃(ζ)`, `|G_K(rζ)| ∈ [Θ(1), O(K)]`, and a paired-switch Littlewood–Offord small-ball bound uniform over the `K` grid points.
- *Bounded conductor.* (6) uses monotone closure structure: `O_C(1)` comparable sites, packed free stencils, and 24 nested binary stencils for the deep tail.

The full details are compressed in the Stage-1 report. Monte Carlo corroborates the constants:
- `K = 101`: `𝓜₁/√K = 0.4614`.
- Free-band ratio at `K = 100, 400, 1600, 6400`: excess over `exp J_c(0)` of `7.9, 6.6, 2.4, 1.0 %`, i.e. `≈ 0.9/√K`.

These laws are distributional. They assert nothing about any individual word.

## 6. Theorem 89.6 — Local exactness and Prime-`K` Exactness `[P][C]`, zero `[R]`

**(a)** Let `ℓ^e ∥ |D|`, and let `ℓ ∤ n` with `ℓ ∤ 6`. Then `(R_n, ℓ^e) = (H(τ), ℓ^e)` unless `H(τξ) ≡ 0` for some nonidentity `n`-th root `ξ` in `𝔽̄_ℓ`. Consequently `gcd(|D|, R_{n_1}, …, R_{n_{L+2}}) = M` for any `L + 2` admissible relations with pairwise coprime `n_i`.

**(b) Prime-`K` Exactness.** Let `K` be prime, `S < 2K`, and `ℓ ∣ D` with `ord_K(ℓ) = K − 1`. Then for every legal word the `K`-norm is exact at `ℓ`: `v_ℓ(gcd(R_K, ℓ^e)) = v_ℓ(gcd(H(τ), ℓ^e))`. The hypothesis is sufficient, not necessary.

**(c)** With `N` independent fair gap bits, each atom of `H(τ) mod d` deviates from `1/d` by at most `((d − 1)/d) cos(π/d)^N`.

**Proof.**
- (a): Hensel gives `Bt^n − A ≡ B(t − τ)G(t)`, and resultants are multiplicative. The nonidentity root sets are disjoint for coprime `n`, `H mod ℓ` has at most `L` roots, and at most one `n` is ramified.
- (b): `Φ_K` is irreducible over `𝔽_ℓ`. If `F(τξ) = 0`, then `F(τX) mod (X^K − 1)`, which has the single coefficient `τ^{z(r)}` at each residue, is a multiple of `Φ_K`. All its coefficients are then equal, so every ratio `τ^{Ka_i − S} = 2^{a_i}/3` equals 1. But some `a_i = 1`, and `2 ≢ 3`.
- (c): each nontrivial character gains `|cos(πku/d)| ≤ cos(π/d)` per bit, because `(τ − 1)τ^j` is a unit. ∎

**Census `[C]`.** At `(17, 27)`, `|D| = 5·71·14303` and all three primes have order 16 mod 17. An exhaustive enumeration of all 312,455 necklaces finds:
- **0 extra `K`-hits**;
- true hits `61347 / 4260 / 23`;
- `M = 1, 5, 71, 355, 14303, 71515, 1015513, 5077565` with counts `247675, 60499, 3415, 843, 16, 5, 2, 0`.

The `S`, `p` and `K − p` norms do pick up extra factors. For example, at 5 they have `10097`, `60346` and `0` extras. At `(7, 11)`, `ord₇ 139 = 2` and yet no extra factor occurs.

## 7. Theorem 90.1 — Shepherdson's model admits no positive nonstandard-length β-run `[P][R: Sh]`

**Coding.** `L_A = {0, 1, +, ·, <}`. `m_i = 1 + (i + 1)d`. `B(c, d, i, z) :≡ z < m_i ∧ ∃q ≤ c (c = m_iq + z)`. `Run_U(c, d, k, x, y)` holds when:
- `B(c, d, 0, x)`, `B(c, d, k, y)` and `d > 0`;
- for every `i < k` there are `0 < z, w ≤ c` with `B(i, z)`, `B(i + 1, w)` and `U(z, w)`.

`U` is the frozen map `C` or the shortcut `T`.

**Sentences.**
- `Φ^β_U: ∀x > 0 ∃k, c, d Run_U(c, d, k, x, 1)`.
- `NC^β_U` (`Π⁰₁`) forbids positive-length runs `x → x` outside the trivial cycle.
- `ND^β_U` (`Π⁰₂`, coded repetition) asks every `x` for a run whose final entry already occurred.

In `IΔ₀ + Exp`, `Φ ↔ NC ∧ ND`.

**Model.** `R = ℤ + ⋃_N t^{1/N}ℝ_alg[t^{1/N}]`, with `t` infinite. `R_{≥0} ⊨ IOpen` [Sh]. `R` is not normal, since `(√2 t)/t` is integral over `R` but not in it.

**Lemma (eventual rationality).** For `c, d ∈ R_{≥0}` with `d > 0`, at all sufficiently large standard `i` the remainder of `c` modulo `m_i` is a polynomial in `u = t^{1/N}` of bounded degree whose coefficients are fixed rational functions of `i`.

**Theorem 90.1.** No positive β-run of nonstandard length exists in `R_{≥0}`, from any start. Consequently
$$R_{\ge0}\models \neg\Phi^\beta_T\wedge\neg\Phi^\beta_C\wedge\neg\mathrm{ND}^\beta_T\wedge\neg\mathrm{ND}^\beta_C,$$
witnessed at `t − 1`. Meanwhile `NC^β` holds in `R` iff it holds in `ℕ`.

**Proof.**
- *Lemma.* Divide over `ℝ_alg(I)` by `1 + (I + 1)d`. The quotient coefficients are `O(1/I)`. Round the constant term by `⌊P₀(i)⌋ ∈ {−1, 0}`, which is eventually fixed, since each rational function has eventually constant sign. If `d` is standard, the remainder is the integer constant or that constant plus `m_i`.
- *Positive-degree entries.* Leading coefficients of consecutive entries have ratio in `{1/2, 3/2}` (`T`) or `{1/2, 3}` (`C`). Values of one rational function at `i + 1` and `i` have ratio tending to 1, a contradiction.
- *Standard entries.* A bounded rational function is eventually constant, and there is no positive fixed point. An unbounded one again forces the ratio to 1.
- *At `t − 1`.* Every standard-length run ends at `(3/2)^k t − 1 ≠ 1`, and its standard prefixes are repetition-free. ∎

## 8. Theorem 90.2 — The quadratic β-cost of halving and a cut refuting `Φ^β` `[P][R: Sat]`

**Lemma (7).** If `c mod (1 + (i + 1)d) = 2^{n−i}` for `0 ≤ i ≤ n` and `d > 0`, then `d ≥ 2ⁿ` and `d^{j+1} ≤ 6^j c` for `2j + 1 ≤ n`. So every β-code of the halving run from `2ⁿ` has `Ω(n²)` bits, which is sharp in order.

**Proof.** Put `f_i = 1 + (i + 1)d`, `q_i = ⌊c/f_i⌋`, `P(X) = 1 − 3X + 2X²`, and `U_j = P(E)^j q`.
- `P(E)(fq) = 0`, and `[P(E)^j, f] = jdEP′(E)P(E)^{j−1}`. This gives (8): `f_iU_j(i) = −jd(−3U_{j−1}(i + 1) + 4U_{j−1}(i + 2))`.
- Hence `d^j ∣ U_j`, using `(f_i, d) = 1`.
- If `U_j ≡ 0` on two consecutive indices, then `4v₂ = 3v₁`, `4v₃ = 3v₂` and `v₁ − 3v₂ + 2v₃ = 0` force `U_{j−1} ≡ 0`. Since `q ≢ 0`, some `U_j ≠ 0`.
- `|U_j| ≤ 6^j c/d`.

For `2ⁿ − 1` use `(X − 1)(2X − 3)` and `10^j`. ∎

**Theorem 90.2.** Let `A` be a countably saturated elementary extension of `ℕ`, `n` infinite, `X = 2ⁿ`, and `I = {z : z < X^b` for some standard `b}`. Then `I ⊨ IΔ₀ + BΣ₁ + Normal` and `I ⊨ ¬Φ^β_U ∧ ¬ND^β_U` for both maps, witnessed at `X`, and also at `X − 1`. The cut contains no nonstandard cycle that is not a cycle of `A`.

**Proof.**
- *`IΔ₀`.* `I` is closed under multiplication, so it satisfies `IΔ₀` by absoluteness of bounded formulas.
- *Normality.* By transfer of the rational root theorem.
- *`BΣ₁`.* The type `{u < a} ∪ {∀w < X^b ¬φ(u, w) : b ∈ ℕ}` would be realized by saturation.
- *Failure of `Φ^β`.* A run in `I` is a run in `A`, so it contains the halving prefix. (7) with `j = b` then gives `c > X^b`.

Independently, Parikh's theorem [Buss 1.2.7.1] gives `IΔ₀ ⊬ Φ^β`, because (7) contradicts any polynomial bound. ∎

## 9. Theorem 90.3 — The Ω₁ threshold for β-coded reachability `[P][R: Buss]`

**Theorem 90.3.** In `IΔ₀`, for either map,
$$\Omega_1 \iff \text{every existing power of two admits a β-run to }1.\tag{9}$$

**Proof.**
- *(⇒)* For `x = 2ⁿ`, the moduli `1 + (i + 1)d` with `d = (x + 1)(n + 1)!` are pairwise coprime. Successive CRT gives a code of `O(n² log n)` bits and a table of `poly(n)` bits, available by iterated Ω₁. Bézout is obtained by bounded minimization.
- *(⇐)* Let `ℓ = |c|` and `m = ⌊√ℓ⌋`. If `n ≥ 2m + 1`, prove (7) through `j = m` **on the window `i ≤ 2m + 1` only, never storing vectors**:
  - each `U_j(i)` is a separately `Δ₀`-defined value of `O(ℓ)` bits;
  - the coefficients of `P^j` are read from `(1 + 3Z + 2Z²)^j` at `Z = 2^{4m+4}`;
  - sums of `O(m)` summands are formed blockwise in base `2^{m+1}`, with carry lists of `O(m²)` bits;
  - nonvanishing propagates upward in `j` by the contrapositive of the two-equation argument;
  - `d^j` is replaced by a witness `V` whose prime factors divide `d`, with `V ≥ 2^{n(j−1)}`.

  (Storing whole arrays would need `O(ℓ²)` bits and presuppose Ω₁.) This yields `n(m + 1) ≤ ℓ + 3m`, so `n² = O(ℓ + 1)` and `2^{n²} ≤ poly(c)`. Apply this with `x = 2^{|z|}`. ∎

**Scope.** (9) calibrates the β-presentation. A compressed description ("halve `n` times") needs no Ω₁.

## 10. Theorem 90.4 — Arbitrary-horizon β-totality is Exp, already at input 4 `[P][R: Buss, Sat]`

Let `Tot^β_U: ∀x > 0 ∀k ∃c, d, y Run_U(c, d, k, x, y)`.

**Theorem 90.4.** `IΔ₀ ⊢ Tot^β_U ↔ Exp` for `U ∈ {C, T}`. Moreover, `IΔ₀ + Ω₁ + ∀k ∃c, d, y Run_U(c, d, k, 4, y) ⊢ Exp`. In the cut `J = {z < 2^{n^b}}` of a saturated `A`, which satisfies `J ⊨ IΔ₀ + Ω₁ + BΣ₁ + Normal`, the cofinal-visits sentence `Visit^β_U` fails at 4.

**Proof.**
- *Tail recurrence.* Use the periodic tail (`C`: from 0 with period 3; `T`: from 1 with period 2). Put `V_j = (E^r − 1)^j q`. Then `f_iV_j(i) = −jrdV_{j−1}(i + r)`, so `d^j ∣ V_j`, `V_j ≢ 0` on any window of `≥ r` entries, and, since `d ≥ 4`,
$$4^{j+1} \le d^{j+1} \le 2^j c\qquad(a + rj + r − 1 \le k).$$
  A horizon-`k` code therefore has `c ≥ 2^{k/r − O(1)}`, exponential in the **number** `k`. This forces Exp, not merely Ω₂.
- *Over `Ω₁`.* Take `k = a + r(N + 1)`. If `|c| > N`, then `2^N ≤ c`. Otherwise run the window argument to `j = |c|` with `O(|c|³)` bits, available via Ω₁, and obtain the contradiction `2^{|c|+2} ≤ c`.
- *Ω₁ from totality.* Totality at `2ⁿ` with horizon `n` is a run to 1, which gives Ω₁ by (9).
- *Converse.* Use the CRT budget.
- *The cut `J`.* `J` is smash-closed, and `Visit^β` at 4 would need `c ≥ 2^{2ⁿ/3} ∉ J`. ∎

## 11. Theorem 90.5 — Elementary-arithmetic upper bounds `[P][C]`; (d) uses D9

**(a) Korec.** For every rational `θ > γ/2`, EA proves the finite-horizon density estimate: all but a fraction `O(1/h)` of `x ∈ [2^{h−1}, 2^h)` reach a value below `x^θ` within `2h` steps of `C`.
*Proof.* Use the bijection of parity strings, the variance `h/4` of the odd count, and `T^h x ≤ 3^{(1/2+ε)h} + (3/2)^h`.

**(b) Two logarithms.** There is an absolute `C″` with `|S log 2 − K log 3| ≥ H₀^{−C″}` for `(S, K) ≠ (0, 0)`, `H₀ = 2 + |S| + |K|`, provable in EA. For `|λ| < 1` this gives `|2^S − 3^K| ≥ 3^K H₀^{−O(1)}`.

*Proof.*
- *Kernel.* `P(x) = (x−8)^{14}(x−9)^{23}(x−10)^5(3x−32)^3(x−11)(x−12)^{26}` and `U = P/x^{36}`.
- *Sup bound.* `|U| ≤ 121·10^{−27}` on `[8, 12]`, certified by 2000 rational cells; the true maximum is `≈ 1.131·10^{−25}`.
- *Integrals.* For even `n`, integrate `Uⁿw dx/x` (`w = 1, x − 9`) over `[8, 9]` and `[9, 12]`. With `D_n = lcm(1..36n + 1) ≤ 4^{36n+1}`, this gives `D_n(I_w, J_w) = a_w(A, B) + (b_w, c_w)`, where `A = log(9/8)`, `B = log(4/3)` and all coefficients are integers.
- *Denominators.* The coefficient of `x^{36n−j}` in `Pⁿw` is divisible by `72^j`. The constants contribute valuations `114n` at 2 and `72n` at 3, and each choice of `x` costs at most 5 at 2 (on at most `3n` factors), at most 3 otherwise, and at most 2 at 3.
- *Sizes and signs.* `|D_n I| ≤ 4·(5.72·10^{−4})^n`. Restricting to zero-free subintervals gives a lower bound `2^{−C′n}`. The signs are `(+, +)` for `w = 1` and `(−, +)` for `w = x − 9`.
- *Conclusion.* With `(u, v) = (S − 2K, 2S − 3K)` and `n = 2⌈log₂ H₀⌉ + 2`, the reinforcing row gives the bound. Every integral is read in EA as a finite rational sum with mesh-controlled error. ∎

*Exact check:* `n = 2, 4` reproduce all divisibilities, integral `b_w` and `c_w`, and agreement with independent quadrature to `10^{−6}`.

**(c) Finite-`m` cycle cutoff.** For each `m`, a `T`-cycle with `m` local minima has `K ≤ (8C2^m)²` and minimum `x + 1 ≤ (2K + 2)^C`. Hence EA proves, by finite search, every true exclusion at a fixed `m`.
*Proof.*
- `2^{k_i} ∣ x_i + 1` and `x_{i+1} + 1 ≤ (x_i + 1)²`, so `K ≤ 2^m log₂(x + 1)`.
- `0 < S log 2 − K log 3 ≤ K/(3x)`, which combined with (b) bounds `x`.
- `log₂(2K + 2) ≤ 8√K`.

Cf. Simons and de Weger, Acta Arith. 117 (2005), for the published numerical analysis.

**(d) Dossier 9, Theorem 9.5, finite form.** For periodic integral data with rational slopes `α > 0` and `β ≥ 0`, and any rational `0 < d < c_h(ρ)`, an integral prefix of `(H + 1)r + h` transitions forces `log₂(1 + |y₀|) ≥ αdr²` for large `r`.
- The exact Hankel valuations `v₂D_r = α(H + 1)r³/6 + O(r²)` and `v₃D_r ≥ βH²(H + 3)r³/(6(H + 2)²) − O(r²)`, and the archimedean bound, all have elementary error terms.
- The slacks at `ρ = 1` are `2113/4800`, `10793/30000` and `257/2700` for `h = 1, 2, 3`, and the bound at `h = 4` is `≤ −523/1470`.
- The Part C margin is `≥ 301/4800`.
- 40 exact determinants were replayed.

## 12. Theorem 90.6 — Tao 1.3: quantifier forms `[P][R: Tao]`; subsystem route `[H]`

**(10).** The tightness sentence
$$\forall a\ \exists B, N_0\ \forall N \ge N_0\ \exists t:\ \sum_{x\le N,\ \forall i\le t\ C^ix > B} 1/x \le H_N/a$$
is `Π⁰₄` with elementary matrix. In ACA₀ it is equivalent to Tao's Theorem 1.3, stated for arbitrary `f → ∞`.

**(11).** A finite inverse-power mixing hypothesis `(11)` implies a `Π⁰₃` sufficient form of (10) by an elementary-arithmetic counting argument (sketch). `(11)` follows from Tao's Proposition 7.3 by the pair-switch argument (Lemma 7.2) and Parseval.

**`[H]`.** The claim that the analytic content of Tao §7 interprets in ACA₀ is a plausible, unverified upper bound. No subsystem reversal and no EA, `IΣ₁` or WKL₀ proof is claimed.

## 13. Calibration table and elimination filter

| Theory | Conclusion for the β-coded sentences |
|---|---|
| IOpen | `Φ^β`, `ND^β` fail in Shepherdson's model (90.1) |
| IOpen + Normal, IE₁, `IΔ₀`, `IΔ₀ + BΣ₁` | `Φ^β`, `ND^β` fail in the cut `I` (90.2) |
| `IΔ₀ + Ω₁` | the halving obstruction disappears; `Visit^β` fails at 4 in `J` (90.4); full `Φ^β`, `ND^β` open |
| EA | finite horizons total; a proof of `Φ` would give an elementary bound in `x` |
| `IΣ₁`, RCA₀, WKL₀ | a proof would give a primitive-recursive bound |
| ACA₀ | arithmetic consequences are those of PA; no independence obtained |

All negative results are one-sided nonderivability. None refutes the conjecture, and the countermodels agree with the true termination of their witness family.

| Claim under test | Disposition |
|---|---|
| Cutoff from signature, degree and full radial potential | **Eliminated** (89.2) |
| Jensen main term in place of the sampled norm | **Eliminated** at exponential precision; sufficient bound (2) survives |
| Typical exact `K`-norm exclusion; raw size tests on the free band | **Eliminated** (89.5) |
| Nonzero skew norm with reduced height | **Survives** on full-rate subfamilies (89.3–89.4). Gap 1: uniform control of the remaining supports |
| Prime orders force cancellation | Orders force exact **detection** (89.6). Gap 2: detection to exclusion at growing moduli |
| Standard-time growth in an elementary extension refutes `Φ` | **Eliminated**; the β argument works via missing codes |
| Coded reach, coded repetition and cofinal visits have equal strength without Exp | **Eliminated** as a coding principle (90.3, 90.4). Gap 3: dynamics once coding is available |

## 14. Errata absorbed (Wave 108 referee)

- E1: Theorem 89.5 relabelled as a numerically corroborated proof sketch.
- E2: the ACA₀ audit for Tao relabelled `[H]`.
- E3: integrality via `ℤ[1/2][Y^m]`-invariance.
- E4: the two-log input to 89.4 made explicit.
- E5: optimal-cut form, win condition, and the `(7, 11)` minus control added.
- E6: nonvanishing proof stated as uniform in `m`.
- E7: Prime-`K` hypotheses `S < 2K`, `ℓ ∤ 6K` stated, with a non-necessity example.
- E8: primary citation for Shepherdson's model.
- E9: lemma pointer to Simons–de Weger dropped.
- E10: window and no-stored-vector principle in 90.3–90.4.
- E11: every weak-arithmetic statement qualified as β-coded.
