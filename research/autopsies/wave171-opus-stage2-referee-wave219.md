# Stage-2 Referee Report

**Manuscript A:** *Joint Brownian paths, counted mergers and multiplicative orthogonality for tripling maps.* This is a resubmission intended to close the four obligations (a)–(d) of the previous Stage-2 report.
**Manuscript B:** *Rational Collatz dynamics, a bounded stationary density and two arithmetic time scales.*

**Standard.** The review was hostile and line by line. Every exponent and margin that the brief names was recomputed. Both supplementary replays were re-run in an isolated copy, and both reported `0 errors`. I also wrote an independent standard-library script, `verify.py`, which shares no code with either supplement. It was run with a 240,000 KiB virtual-memory limit and a 12-second timeout, finished in about 6 seconds, and printed `ALL PASS`. No repository files were modified.

## Verdict summary

| Claim | Verdict | One-line reason |
|---|---|---|
| **A1** (joint invariance principle, ⟨2,3⟩ classification, rate (3)) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Each of the previous obligations (a)–(d) now has a stated proposition with a proof, and every exponent in the chain from (7) to (3) checks. The revisions are expository; they also record that the constants are ineffective. |
| **A2** (merger tail (4); uniform orthogonality (5)) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The §12 inequality is correct and uniform in g. The primes 2 and 3 cause no leakage. The finite entries for n^i and μ² are the marginal bias, which the theorem permits. Finite data do not yet show the s^(−1/2) regime. |
| **B1** (bounded density, Goldie constant, log-periodic lower tail, dense oscillation) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Boundedness is *not* obtained by Fourier inversion. It comes from L² shell energy, an L¹ modulus of continuity and a self-similar telescoping identity, and that route is valid. Two passages need expansion. |
| **B2** (radius 1/2, exponent 2d, subpower windows, Fréchet scale, census) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Every numerical constant is reproduced independently. The exponent 0.1000889456… is 2d, a large-deviation rate for seeds below −1. It is not derived from the radius 1/2, and no passage between the two is needed. |

No blocking gap was found in either manuscript.

---

## Part A

### A1. Closure of the previous obligations (a)–(d)

| Previous obligation | Where it is addressed | Referee finding |
|---|---|---|
| (a) An explicit common-experiment lemma, with its conditioning | §6, Proposition A | **Closed.** See the first list below. |
| (b) A stated and proved order-preservation and fusion lemma for the reverse thresholds | §6, Proposition O and (O) | **Closed.** See the second list below. |
| (c) The multiscale error summation, with all exponents fixed | §§7–10: (7), (8), (9), (10), (11) and the concatenation | **Closed.** Every exponent was recomputed; see below. |
| (d) A self-contained one-dimensional moving-floor CLT in natural density | §§4–5: (D1)–(D6) | **Closed.** See the third list below. |
| Earlier dependency: the scalar merger lemma | §2, bound (M) | **Closed.** It is proved, not cited. |

**(a) Common experiment.**
- V = PU is decomposed as ρ + DH + ξ. Given (ρ, ξ), the integer H is exactly uniform on at least cP/D − 1 consecutive integers. H mod 2^J is therefore within 2^J/(cP/D − 1) of uniform. This is O(2^(−0.2m)) because J ≤ 0.175m + o(m) and 0.175 + 0.2 < γ = 0.415.
- Each rounded entry has the exact form b_j + D·a·3^e·⌊H/2^j⌋. Adding 2^j to H adds the integer D·a·3^e, which preserves the residue class and commutes with rounding, so no conditioning on a rounded value occurs.
- Under ideal bits, every arm reads a predictable sign times **one** common fair sign. Word independence is never asserted. The flaw of the previous version, applying a marginal endpoint comparison with the other arm frozen, is explicitly diagnosed and avoided (§6 [R]).

**(b) Order and fusion.**
- Two entries on one arm have equal coefficients in (A) at their first position equality. Their difference is then a prefix-known integer, divisible by D and of size at most 2m^40.
- Bound (M) at level zero gives fusion within w₀ = m^(1/4) steps, with failure O(m^(−1/8)·√(ln m)).
- The deterministic implications that follow (a reversal passes through equality and overshoots by at most w₀) need no monotonicity of the rounded map.

**(d) Scalar law.** The architecture is sound: marked trit (§4), one-step replacement (D1), binomial clock (D2), hybrid coupling (D3), the finite budget (D4), and the clock proxy (D5). I checked these margins:
- 0.54λ = 0.856 < 0.9;
- R − 2⌊15R/32⌋ ∈ [R/16, R/16 + 2];
- 1.8·(11/12) = 1.65 > λ;
- p = 0.98/λ = 0.618 > 0.61, with exp(−2·0.11²·m) ≤ 2^(−0.03m);
- C₀ ≥ 4.82 suffices in (D4), and 30 is used;
- the three coefficients of P_N divided by σ_T, σ_U, σ_C all equal √(2γ) = 2√μ, as (D5) asserts;
- the proxy variance is 4μ/t · j\*/4 = μ·(2/γ) = 1.

**The two-filtration argument (A, O, R1, R2, R3, G).** This is the heart of the repair, and it works.
- The reverse values R_ij are adapted to the *increasing* cell filtration 𝒟_(l_j), whose coarsest field is 𝒟_m.
- The final test is multiplied by an arbitrary 𝒟_m-measurable weight W with |W| ≤ 1. Linear and diagonal Taylor terms are controlled only by the scalar conditional law (D6), applied through (8).
- Mixed terms are controlled only by an **unconditional** second moment, (9), after block freezing. This is legitimate because |W·∂²f| ≤ ‖∇²f‖ is pulled out before taking expectations.
- Choosing W as the sign of the conditional discrepancy converts the result into the L¹ statement (7). No Haar property is asserted for bits conditioned on a cell. This genuinely removes the defect that conditioning destroys the Haar bits.

**Exponent audit for (7) through (3).** Every item below was recomputed.

| Step | Claimed | Check |
|---|---|---|
| Grid, paths | Δ = K^(−100); O(K^(102)) paths | (K+1)·(2K^(101)/16 + 1) ✔ |
| Mesh vs. displacement | separation > 3m^0.42 | √m·K^(−100) = m^(0.5−10^(−5)) ≫ m^0.42 ✔ |
| Strip union | K^(102)(√K·m^(−0.08) + m^(−0.01)) = O(K^(−1000)) | m ≥ K^(10^7) gives m^(−0.01) ≤ K^(−10^5) ✔ |
| (D6) applicability | m^0.97 ≤ v ≤ m/40 | v ≥ c₀m^(1−10^(−7)) ✔; 0.97·0.9 = 0.873 > 0.8 ✔ |
| (8b) | m^(−0.14) + m^(−0.95)ℓ | m^0.86/(4m); ℓ ≍ m^(1/3) ✔ |
| Third moments | m^(−0.025) | m^0.05 pieces × (m^(−0.05))^(3/2) ✔ |
| R2 smoothing | K^(600)(…) + K^(1/2−200) = O(K^(−100)) | ε^(−3) = K^(600) against m^(−0.025) = K^(−250000) ✔ |
| (9) | s²K⁴K^(−90) ≤ K^(−84) | ✔ |
| R3 freezing | K·K^(−1/4)·(1/K)‖∇³f‖ | ✔ |
| R3 blocks | ⌈K/√K⌉·(K^(1/4)/K) = K^(−1/4) | ✔ |
| Orthant smoothing | radius K^(−1/32); losses K^(−5/32), K^(−1/2+3/32), boundary K^(−1/32) | ✔; final K^(−1/32) |
| β | K^(−1/32) = m^(−1/(32·10^7)) | ✔ |
| (10) | R^(2r)·m^(−β) with ρ = β/(4(r+1)) | exponent −β(r+2)/(2(r+1)) ≤ −ρ ✔ |
| (11) | R^(−1) + R²·m^(−0.01) + R²·m^(−1/8) | all O(m^(−ρ)) ✔ |
| Concatenation | Σ m^(−ρ) ≪ l\*^(−ρ) = N\*^(−0.9ρ); index drift N\*^(1/2−ρ) = o(N\*^0.55) | geometric levels ✔ |
| Rate | 0.9ρ = 1/(1.42·10⁹·(r+1)) > δ_r = 1/(10^(11)·(r+1)) | ✔ |
| |k_i| ≤ N\*^0.55 | = m^(11/18) < m^(2/3) since m ≥ N\*^0.9 | ✔ |
| Fresh parameter U′ | uniform in the same 𝒟_m cell | Same-cell resampling keeps U′ uniform and independent of the Gaussian history; an integer entry determines the downstream path ✔ |

**External inputs.** Theorem 1 uses no external Collatz theorem.
- The merger bound (M), the sign-block estimate (B) and the scalar law (D) are all proved in the text.
- The cited manuscripts serve as provenance only.
- The remaining inputs are standard: maximal inequalities, Stirling, the reflection principle and Lindeberg replacement.

**Minor revisions for A1.**
1. **Effective range.** State plainly that K = m^(10^(−7)) must be large, which needs m ≥ 2^(10^7) or more. The rate (3) is therefore asymptotic, with ineffective constants and no numerically meaningful regime. The concluding [R] of §14 says this only indirectly.
2. **Same-arm separated case.** It is advertised in §1 and in (7), but I could not locate where §§10–11 consume it. Either cite the use or drop it from the statement.
3. **Marked-trit lemma.** §4 is the densest step for obligation (d). The choice of "first or second head" so that 2i is even, and the claim that 9^⌊H/2⌋ is uniform on units ≡ 1 (mod 8), deserve a displayed lemma each. Both are correct, but each is compressed into a single sentence.
4. **Conditioning in §10.** After (10), say in one sentence that the left-endpoint fusion event is charged under U, while all later transitions read only U′. This makes it explicit that no success event is conditioned upon.

### A2. Theorem 2 and Theorem 3

**Theorem 2: the counted-merger tail.**
- *Locking within a class.* The ⟨2,3⟩ locking statement follows from unique factorization of the adjusted slopes, as in §2.
- *Equality in other classes.* The count of early accidental equalities is Σ_(s,t≤h) 2^max(s,t) = O(h·2^h), which is correct.
- *Tail asymptotic.* Physical survival is 2k/√(πn), obtained as jump survival k√(2/(πj)) at j ≈ n/2. The departure term follows from the truncated-mean argument with dominated convergence and monotonicity, which needs only A_(k,b′) < ∞. The epoch bound O(1 + √|b|) gives that finiteness.
- *Independent checks.* All counts below come from my own exact census and Monte Carlo, sharing no code with the supplement.
  - At depths 5, 9 and 13 the exact survivor counts are 31, 439 and 6,570 for (n, 3n), and 32, 511 and 8,025 for (n, 9n). These are identical to the manuscript's table.
  - The worked example 15/45 is reproduced, as is the identity T(3x) = 3T(x) − 1_(x odd).
  - (5n, 7n) shows no state equality by depth 20 in 3,000 starts near 2^40.
  - A Monte Carlo of the chain was run with 1,200 runs. It gives survival 0.703, 0.624, 0.470 and 0.316 at s = 40, 100, 400 and 1,600. The depth-40 value is consistent with the exact 0.6883.
- **Finding: the asymptotic regime starts late.** The local log–log slope is −0.13 on [20, 40] in the exact table and −0.29 on [400, 1600] in the Monte Carlo. It is steepening toward −1/2 but is still far from it. If (4) already held at s = 1600, it would imply 1 + A_(1,0) ≈ 11. Finite tables therefore do not corroborate the exponent, and the proof alone carries it.
  - *Revision:* report an estimate of A_(1,0), or state the depth at which the s^(−1/2) regime is expected to start.
  - *Revision:* also note that the full-period count correlation for (n, 9n) is non-monotone between depths 20 and 40. The manuscript already concedes this.

**Theorem 3: probe 1, the primes 2 and 3.** The §12 inequality is the standard Turán–Kubilius / Kátai argument. Every line checks:
- E(S − w)² ≤ S − T₂ + 2S·r₀/X;
- replacing g(pj) by g(p)g(j) costs at most 2T₂, because the multiples with p | j number at most X/p²;
- Cauchy–Schwarz in j gives the bilinear root, whose diagonal is at most S;
- the result is limsup ≤ 2/√S + 2T₂/S, *uniformly in g*.

The set 𝒫 consists of primes ≥ 5, and j ranges over **all** integers, including every 2-smooth and 3-smooth one. The value of g at 2 and 3 never enters, and no factorization through 2 or 3 is used, so no uncancelled smooth contribution can arise. The exclusion of 2 and 3 is needed only because p/q ∈ ⟨2,3⟩ would make the pair locked under (2). A numerical check with X = 10⁴ and 𝒫 the primes in [5, 150] confirms the moment bounds on w. It also confirms the displayed inequality for three random bounded F and four weights: μ, μ², n^i and a random unimodular multiplicative g.

**Theorem 3: probe 2, why n^i and μ² sit near 0.1 at finite X.** The explanation is the finite-X bias of the statistic itself, as the brief suspects.
- Write β_X = E_(n≤X)[e^(iZ_f(n)) − e^(−1/2)]. Then E_X[g(ψ − c_ψ)] = (E_X g)·β_X plus the part that Kátai's bilinear form controls.
- At X = 10⁴ my independent computation reproduces the manuscript's μ, n^i and μ² entries to all seven places. The bias for g = 1 is β = −0.0604 − 0.2055i, and the mean of Z is −0.25. That negative mean comes from the moving floor f = ⌊log₂ n⌋: log₂ f ≈ 4 is not small against √L ≈ 3.6.
- **n^i.** Here (1/X)·Σ n^i ≈ X^i/(1 + i), so the entry should be about |β|/√2 = 0.151, with phase rotating as ln X. The observed value is 0.146. This explains the sign changes across 10⁴, 10⁵ and 10⁶.
- **μ².** The product (6/π²)·β = −0.037 − 0.125i, against an observed −0.029 − 0.086i, in the same direction. The remainder reflects the finite-X correlation between square-freeness (v₂(n) ≤ 1) and the early clock. That correlation also vanishes as L → ∞.
- **Conclusion.** The theorem proves uniform convergence to 0 with an ineffective rate. For weights whose mean does not vanish, the rate is bounded below by the decay of β_X, which is O((1 + log f)/√L) by (3). That bound is of order one at X = 10⁶. The table therefore cannot test (5), and it is not evidence against it.
- *Revision:* add the g = 1 row and the decomposition above to §13.

---

## Part B

### B1. Bounded density, Goldie tail, log-periodic lower tail and oscillations

**The Fourier step (1).** The two-bit composition has four maps: (1/4, 0), (3/4, 1/4), (3/4, 1/2) and (9/4, 5/4). I verified this exactly. The two mixed maps share the multiplier 3/4, and their translations differ by 1/4. Hence |e(u) + e(2u)|/2 = |cos πu|, which gives the inequality with J ~ Bin(2, ½).

The block construction checks:
- The large-divisibility branch uses (3^1.1/4)^s → 0 and the bound log₂ u_n ≥ ¼·log₂ u.
- The bounded-divisibility branch uses distance at least 1/4 and an error of at most (3/4)^s/8.
- The supermartingale is stopped below a fixed threshold, where W is bounded below.

**The probe: polylogarithmic decay is not integrable.** The brief is right that (1 + log⁺|t|)^(−A) ∉ L¹, so (1) alone cannot give boundedness. **The manuscript does not use (1) that way.**
1. *L² density.* The self-similar identity φ(2^n·v) = 2^(−n)·Σ_k φ(3^k·v)·Σ_b e(bv) holds. Orthogonality of the distinct integers b on [1, 2] bounds the **shell energy** ∫ from 2^n to 2^(n+1) of |φ|² by (n + 1)·Σ_k 2^(−n)·C(n,k)·sup|φ(3^k·v)|², which is ≪ n^(1−2A). This is summable, whereas the pointwise bound would only give 2^n·n^(−2A). Plancherel then gives g ∈ L².
2. *Modulus of continuity.* Splitting the multiplier 1 − e(−δt) at δ^(−1/2) gives ‖g − g(· − δ)‖₂ ≪ k^(−(A−1)) for δ = 3^(−k). Cauchy–Schwarz on [0, k^(A+2)], together with the tail bound S(t) = O(1/t), gives (2) in L¹.
3. *L^∞ bound.* This is purely combinatorial.
   - Stationarity gives the exact identity (4): h_(2^(−n)) − h_(2^(1−n)) = Σ_w 3^(−k)·d_k(y). I rederived it.
   - The bound (3), δ·Σ_y |d_k(y)| ≤ ½‖g − g(· − δ)‖₁, holds on δ-separated sets.
   - The digit-count lemma holds because popcount is subadditive, b₀ is odd, and the trailing-zero argument bounds the admissible positions ν. It leaves O((1 + k² + L)²) values of ν per (k, L), uniformly in x.
   - The small-z terms telescope **across levels n**. This is legitimate because the outer sum over n ≤ D is finite and signed.
   - Together these give sup over D and x of h_(2^(−D))(x) < ∞, so g ∈ L^∞ by Lebesgue differentiation.

**Goldie constant.**
- The value C = E[B]/E[A·log A] = (1/4)/((1/4)·ln(27/16)) = 1/ln(27/16) = 1.911139125703199516488… was verified to 40 digits.
- α = 1 holds because λ_s = (1 + 3^s)/2^(s+1) has roots 0 and 1 only.
- The non-lattice condition holds: the log-multipliers lie in a translate of a lattice but in no lattice hℤ.
- The regrouping cross-check multiplies E[B] and E[A·log A] by the same factor 3/2, which I verified.

**Nonconstancy of F(x)/x.** Assume F(x) = cx on (0, 1]. Propagating F(t) = 2F(t/2) − F((t − 1)/3) in exact rational arithmetic gives slopes of exactly 2c/3, c/3, c/9 and 0 on (1, 2), (2, 4), (4, 7) and (8, 13). The slope 0 on (8, 13) contradicts full support. This was verified at six interior points per interval.

**Dense one-sided oscillation.**
- At x₀ = b₀/2^ν in ℰ, terms with b > b₀ vanish.
- Terms with b < b₀ sit at points with odd reduced denominator, which lie outside ℰ, so the continuity of g there gives limits.
- The b = b₀ terms carry weights 3^(−k), and the leading weight exceeds the sum of all later ones. Since the periodic profile is nonconstant, the limsup and liminf differ by at least 3^(−k₁)·(P_max − P_min)/2.

A coarse independent CDF iteration on a 1/128 grid gives a maximum secant slope of 0.337, consistent with the supplement's enclosures.

**Minor revisions for B1.**
1. State at the head of §3 that (1) is used only through shell energy and (2). It is not used for Fourier inversion.
2. Expand the continuity-off-ℰ paragraph of §3.3 into a lemma. The step "for bounded ν, a sequence with j → ∞ and bounded y forces z → 0", with the cutoffs chosen first, is correct but compressed.
3. The digit-count lemma should spell out the case of a large integer part of x. The lemma still holds there, with zero admissible ν.

### B2. Negative survival, the doubled horizon, windows, maxima and the census

**Radius 1/2 on (−1, 0).**
- An exact enumeration from x = 1 − 10^(−30), i.e. r = −1 + ε, gives **exactly 2n surviving words for every n = 1, …, 14**.
- For uniform x the exact survival measure equals 2^(−n)·(Σ_(a≤n)(2/3)^a + ⅓·Σ_(a≤n−2)(2/3)^a) for n ≤ 10, computed by exact interval propagation.
- Hence ‖P_kill^n‖ = 2n·2^(−n), and ρ_neg = 1/2.
- I also reproduced the supplement's denominator-499 row independently: 50,700 reduced seeds, with failure counts 42,248, 30,979, 10,457, 610, 10, 10 and 10 at n = 1, 2, 4, 8, 16, 32 and 64.

**The exponent 0.1000889456… and the alleged passage from radius 1/2.**
- Here d = 1 − h₂(log₃2) = 0.050044472811669…, and min_s λ_s = λ_(s\*) = 2^(−d) with s\* = 0.488077. Both were verified numerically, and the minimizer was also found by a grid search.
- **No passage from the radius 1/2 to this exponent exists or is needed.**
  - The radius 1/2 governs seeds in (−1, 0). It contributes O(n·2^(−n)) = X^(−2+o(1)) at n = 2·log₂X.
  - The rate X^(−2d) comes from seeds **below −1**. There the fair product must stay at least 1/|x|, so P ≤ |x|^(s\*)·λ^n by Markov at s\*.
  - The doubling is the horizon n = 2·log₂X, and 2^(−dn) = X^(−2d).
- **The shell sum.**
  - Split q into shells (X/2Y, X/Y], with magnitude at most 2Y, and test only the first l = min(n, log₂(X²/Y)) bits.
  - The rectangle endpoint bound gives O(1 + X²/(Y·2^l)) primitive points per word.
  - Each shell contributes Y^(s\*−1)·2^(−dl). This sums because s\* − 1 + d = −0.462 < 0.
  - Two further points hold. Survival is monotone in the starting magnitude, since both branches increase, so the worst case 2Y bounds every start in a shell. The endpoint bound does not need (6) to be small.
- **No hidden gap.** The estimate is an upper bound, and the manuscript correctly does not claim it is sharp.

**The lattice count and the doubled horizon.**
- The Möbius sum over odd d of μ(d)/d² equals 8/π². |B_256| = 53,127, against 8X²/π² = 53,121.
- The total-variation distance of length-n parity words from uniform on B_256 is 0.0076, 0.075, 0.174 and 0.263 at n = 8, 12, 14 and 16. Divided by √m·log(2X)/X, these stay below 0.06, consistent with (6).
- The lattice argument is correct: Σ_a 1/ℓ_a ≪ √m by counting short vectors grouped by (q, m).

**Subpower windows (§6.2).**
- The multiplicity identity behind (10) is correct: 2^t·z ≡ (3^k/u)·p (mod q/u), and 3^k/u is a unit mod q/u in both cases, k < v₃(q) and k ≥ v₃(q). Each z therefore has O((M + 1)·u) lifts, and u cancels whenever 2^l ≤ q/u. This holds because q/u ≥ q₀ ≥ 2^L ≥ 2^ℓ.
- Condition (9), with ℓ = min(N, L/2) and log N = o(L), admits some ε → 0. This gives every N = X^(o(1)), as claimed. The excursion and block-concentration bounds check at the level of the stated exponents.

**Fréchet scale.**
- Identity (12) is correct. The increments a_n − a_(n−1) = E(1 − max_(1≤j≤n) Π_j)_+ follow from E[A] = 1. Under the Π-tilt, which makes odd steps have probability 3/4, the arg-max decomposition gives the product of two survival probabilities.
- An independent exact dynamic program at n = 880 gives θ = 0.10881436591 and C·θ = 0.20795939213, inside the stated enclosures.
- A direct Monte Carlo of E(1 − sup_j Π_j)_+ gives 0.1108 ± 0.0035, consistent with the identity.

**Census.**
- The supplement's height-501 census (8,243 positive points, 123 negative and zero as a fixed point) was re-run and reproduced.
- **An independent census of every reduced p/q with q odd, q ≤ 61 and |p| ≤ 61** finds 221 positive periodic points, 15 negative, the zero fixed point, and no unresolved seeds. This matches exactly the points obtained by expanding the supplement's cycles.
- The asymmetry is strong: about 15 : 1 at height 61 and 67 : 1 at height 501.
- The height-ball count is genuinely complete. Any cycle meeting the ball has a point with |p| ≤ 501 ≤ 600q, so the census with bounded minimum captures it, provided no orbit aborted, and the replay reported no abort.

**Minor revisions for B2.**
1. In the abstract and the principal results, attribute the doubled-horizon exponent to the seeds below −1, as 2d with d = 1 − h₂(log₃2). Readers otherwise conflate it with the radius 1/2.
2. Make the completeness argument for the height-ball census explicit, as in the census paragraph above. The current "[H] Limits of the census" paragraph reads as if the exact counts were not certified.
3. In (13), note that the bounds do not establish an asymptotic ordering between P₊ and P₋. They give X ≪ P₊ and X^0.95 ≪ P₋. The census asymmetry is finite evidence only.
4. In the transfer step of §6.2, state once that Hoeffding is applied to the iid fair block coupling, not to the original words, which are dependent. The text implies this but does not say it.

---

## Independent verification

The script `verify.py` uses only the standard library. Its command line is `python3 -I -B verify.py cycles.csv`, run with `ulimit -v 240000` and `timeout 12s`. The output, abridged:

```
PASS exact survivors depth 5/9/13: (n,3n)=31/439/6570 (n,9n)=32/511/8025 match manuscript table
PASS worked example 15 / 45 paths through six steps
PASS T(3x)=3T(x)-1_{x odd}
   chain MC survival (n,3n): s=40:0.703, s=100:0.624, s=400:0.470, s=1600:0.316
   local log-log slope on [400,1600]: -0.287 ; exact table slope on [20,40]: -0.130
PASS (5n,7n): no state equality by depth 20 in 3000 starts near 2^40
PASS E w >= S-r0/X and E w^2 <= S+S^2-T2
PASS Sec.12 inequality for 3 random F x 4 weights (mu, mu^2, n^i, random unimodular)
   X=1e4: g=1 bias -0.0603896-0.2054643i ; mean Z = -0.2505
   mu^2 : -0.0293225-0.0855389i  vs  E[mu^2]*bias = -0.0367-0.1250i
   n^i  : +0.1402242+0.0395566i  |.|=0.1457 vs |bias|/sqrt2 = 0.1514
PASS reproduces manuscript mu^2, n^i, Moebius entries at 1e4
PASS Goldie constant 1/ln(27/16)=1.911139125703199516488...
PASS propagated slopes on (1,2),(2,4),(4,7),(8,13) are exactly 2c/3, c/3, c/9, 0
PASS two-bit composition: mixed maps share multiplier 3/4, translations differ by 1/4
PASS |e(u)+e(2u)|/2 = |cos pi u|
PASS approximate CDF: bounded secant slopes (0.337), F(1) near enclosure
PASS x=1-1e-30: exactly 2n surviving words for n=1..14 -> rho_neg=1/2
PASS uniform x: exact survival measure equals the closed formula, n<=10
PASS unit-interval failure counts match (50700; 42248,30979,10457,610,10,10,10)
   d=0.050044472811669 2d=0.1000889456233 s*=0.488077 lambda(s*)=2^-d=0.965906553233
PASS min_s lambda_s = 2^{-d}; 2d = 0.1000889456...; s*-1+d<0
PASS |B_256|=53127 ~ 8X^2/pi^2=53121
PASS TV <= sqrt(m) log(2X)/X shape of (6) (constant 0.056)
PASS theta = 0.10881436591, C*theta = 0.20795939213
PASS product formula (12) agrees with Monte Carlo (0.1108 +- 0.0035)
   height<=61: positive 221, negative 15, zero 1, unresolved 0 (matches supplement cycles)
PASS periodic census asymmetry
ALL PASS
```

**Not checked.**
- Every probabilistic sub-step of the marked-trit lemma (§4 of A) and of the sign-block counting (§3 of A). The architecture and all margins were checked.
- The Hoeffding and excursion constants in §6.2 of B.
- The source text of Goldie's original theorem, beyond the restatement the authors cite.

Finite computations cannot certify any of the asymptotic statements. They test the algebra, the constants and the plausibility of each regime.

## Required actions

| Claim | Required action |
|---|---|
| A1 | State that the constants are ineffective and the effective range astronomically large. Locate or drop the same-arm separated case. Give the two §4 sub-claims as lemmas. Add one sentence on how the §10 fusion event is charged. |
| A2 | Report an estimate of A_(1,0) or the onset depth of the s^(−1/2) regime, noting finite slopes of −0.13 and −0.29. Add the g = 1 row and the decomposition E_X[g(ψ − c)] = (E_X g)·β_X + (bilinear part) to the §13 table. |
| B1 | State that (1) is used only through shell energy and (2). Expand the continuity-off-ℰ argument and the large-integer-part case of the digit count. |
| B2 | Attribute 2d to the seeds below −1 in the abstract. State that the height-ball census is complete. Clarify that (13) gives no ordering between P₊ and P₋. State where Hoeffding is applied in §6.2. |
