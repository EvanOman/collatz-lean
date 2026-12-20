# Stage-2 Referee Report

**Manuscript A:** *Progressions, energy and perfect powers in odd Collatz trajectories* (additive energy, sumsets, arithmetic progressions, multiplicative expansion, perfect powers).
**Manuscript B:** *Shared parity bits and independent Collatz stopping times* (Möbius/Liouville disjointness of fixed basins, prime-dilation independence, joint Erdős–Kac law).

**Referee standard:** hostile, line by line, at the standard of a top journal's second-stage review. Every cited external theorem that could be obtained was checked against its source text. Every exponent was recomputed. Finite claims were replayed with an independent standard-library script, run with a virtual-memory limit of 240,000 KiB and a 12-second limit. The script printed `ALL PASS`.

## Verdict summary

| Claim | Verdict | One-line reason |
|---|---|---|
| **A1** (energy, sumsets, AP length) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | Every step and exponent checks. Revisions concern citation precision and the presentation of uniformity. |
| **A2** (products/ratios, GP, rank-one pairs, squares, powers) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The unconditional core is correct, including the two-step square theorem. The claim for all mixed exponents must be relabelled as conditional on *abc*. |
| **B1** (Möbius/Liouville disjointness, rate (ln X)^(−1/100)) | **STAGE-2 CERTIFIED WITH MINOR REVISIONS** | The MRT Theorem A.1 input and the exponent 1/100 are verified. Two dependencies must be stated explicitly: the cited scalar merger lemma and a Vinogradov–Korobov justification for the distance bound. |
| **B2** (prime-dilation Gaussian independence; Collatz × Erdős–Kac) | **STAGE-2 REJECTED / BLOCKING GAP FOUND** | The central two-coordinate scale-transfer estimate (7) and its proof in §5.2 are not established to a checkable standard. The authors label the proof informal. The sub-results listed in §B2.4 below survive. The gap is repairable in principle. |

---

## Manuscript A

### A1. Unrestricted additive energy, sumsets and AP length

**Statement audited.** With c* = 1/30,000,000, the manuscript claims E₊(B) ≪ n^(3−c*), |B ± B| ≫ n^(1+c*), P₃ ≪ n^(2−c*/2), and L_AP ≪ min{n^(1−c*), (X/M)^(log₃2), 2^(a_max)}. The bounds are stated uniformly in the source, and for each fixed odd offset D.

**Independence from the odd-step count.** Section 3 never uses the division budget S or the number of odd steps. Its only inputs are listed below. The bound is therefore genuinely free of that parameter, and the claim of uniformity in the source is correct.
- a low-state count, uniform in the source;
- the diophantine property of γ = log₂3;
- Heath-Brown's k-th derivative test;
- a Fourier/kernel incidence bound.

**§3.1, low-state count O_D(V^0.967).**
- A k-bit parity word determines the residue modulo 2^k, so each word accounts for at most three starts at most V.
- Words with p ≥ 0.61k contribute at most 2^(k·H₂(0.61)). H₂(0.61) = 0.96480 < 0.967.
- For the other words, the endpoints are distinct positive integers at most 3^p(V/2^k + |D|). This count is ≪ V^(0.61·log₂3) = V^0.96683 < 0.967.

Both margins are tight but correct. They were recomputed in the script.

The block bookkeeping also checks. The blocks have length m = n^0.031. The discarded positions number m·n^0.967 = n^0.998 and m·n^(1.001−0.033) = n^0.999, for a total of n^0.999. The cost is O(n^2.999) quadruples, which is below n^(3−c*).

**§3.2, the uniform rotation estimate (5).**
- *Diophantine input.* The manuscript cites ‖qγ‖ ≫ q^(−8), "from Rhin via Lagarias–Soundararajan (5.11)". I checked the source. Equation (5.11) there reads |u₀ + u₁ log 2 + u₂ log 3| ≥ C·max(|u₁|,|u₂|)^(−7.616), and u₀ = 0 is permitted. This gives ‖qγ‖ ≫ q^(−7.616), which implies the claimed q^(−8). Numerically, ‖qγ‖·q^7.616 ≥ 0.41 on the first 29 convergents, up to q ≈ 10^14.
- *Choice of q′.* q ≤ ⌈4H⌉, and the multiplier is ≪ H^(−1)·q^8 ≪ H^7, so q′ ≪ H^8. Then q′H ≪ H^9 = n^0.03, which is below m = n^0.031. The relative cost n^(−0.001) is correct. Each run of length H moves the phase by at most 1/2, so it wraps at most once. The loss from discarding short pieces is H^(−0.01) = n^(−1/30000), which is much smaller than ρ = n^(−c*).
- *Heath-Brown, Theorem 1.* The cited bound is J^(1+ε)(λ^(1/K) + J^(−1/K) + J^(−2/K)·λ^(−2/(kK))) with K = k(k−1), which is the correct shape. With λ = H^(−β) and H^0.99 ≤ J ≤ H, the normalized saving is min(β, 0.99, 1.98 − 2β/k)/(k(k−1)) − 10^(−7).
  - I minimized this over every k from 3 to 303 and over the stated β-ranges: β ∈ [1, 2.9] for k = 3 and β ∈ [1, 2] for k ≥ 4.
  - The minimum is 1.0719·10^(−5), attained at k = 303. This exceeds 10^(−5).
  - The range of f = log_H|F| is [0.15, 300.3], inside the stated [0.1, 301].
  - Finally, H^(−10^(−5)) = n^(−10^(−5)/300) = n^(−1/(3·10^7)) = n^(−c*). **The constant 1/30,000,000 is correct, and it is essentially sharp for this argument at k = 303.**

**§3.3, incidence bound (6).** The level-set decomposition is correct: the number of (w, w′) pairs is at most min(m_u, m_v) = Σ_j 1[u, v ∈ D_j], with Σ_j |D_j| = |W| and Σ_j |D_j|² ≤ |W|².
- The Fejér kernel has a nonnegative, compactly supported transform and is bounded below on the window.
- On the low band |t| < T₀ the mass bound gives n²·δ·T₀·|D_j|².
- On the high band, ρ² times the integral of the squared δℤ-grid sum over |t| ≤ 1/δ gives 2|D_j|/δ.
- The resulting bound n²(δT₀|W|² + ρ²|W|) is correct. Since δT₀n = n^(−0.0005) ≤ ρ², this yields E₊(A) ≪ n²ρ²|A|.

**§3.4, summing the octaves.** If a + b = c + d with all four terms positive, then the largest entry and the largest entry on the opposite side differ by at most a factor of 2. Hence E₊(Z)^(1/2) ≪ Σ_j E₊(Z_j)^(1/2).

Using E₊(Z_j) ≤ min(m_j³, n²ρ²m_j) ≤ m_j²·nρ gives E₊(Z) ≪ nρ|Z|² ≤ n^(3−c*). The final exponent is c*, not 2c*, because of this geometric-mean step. The manuscript's statement is consistent with that. The consequences |B ± B| ≥ n⁴/E₊ and (2P₃ + n)² ≤ n·E₊ are standard Cauchy–Schwarz.

**L_AP, all three branches.**
- **n^(1−c*).** A long AP has an upper half in one factor-2 window with |A′ + A′| ≤ 2L. Then L³ ≪ E₊(A′) ≪ n²ρ²L, so L ≪ nρ. ✔
- **2^(a_max).**
  - The common-word stripping is correct: while v₂(3Y₀ + 1) < z, all terms share a valuation, and the step's 2-adic valuation strictly drops.
  - After stripping, T_j = (3Y_j + 1)/2^z is an AP with odd step, so it hits every residue modulo 2^t.
  - The *prefix boundary lemma* is correct. Overlap makes the common word both p-periodic and q-periodic on a length r ≥ p + q, so w_p·w_q = w_q·w_p. The two affine maps then commute and, since λ ≠ 1, share a fixed point. This gives (c − b)/(b − a) = λ_p(λ_q − 1)/(λ_p − 1), whose 3-adic valuation is p ≥ 1. For three equally spaced integers the ratio lies in {1, −2, −1/2}, which has 3-adic valuation 0, a contradiction.
  - Hence one of the b = 3 representatives has its edge inside the prefix, with valuation ≥ z + t. This gives L < b·2^(a_max). ✔
- **(X/M)^(log₃2), and why the exponent is log₃2 rather than 1.**
  - The class T ≡ 0 (mod 2^t) forces a drop: M ≤ T_i/2^t.
  - The class T ≡ −1 (mod 2^t) forces t − 1 consecutive valuation-1 steps, using U(w) + 1 = 3(w + 1)/2 for w ≡ −1 (mod 4). This forces a rise: X + 1 ≥ (3/2)^(t−1)·(T_j + 1).
  - Together these give (X + 1)/M ≥ 2·3^(t−1). Since L ≍ 2^t, the bound is L ≪ 2^(log₃(X/M)) = (X/M)^(log₃2). The exponent reflects the base-3 growth forced by 2^t-adic residue control. ✔

**Minor revisions required for A1.**
1. State the Rhin input as ‖qγ‖ ≫ q^(−7.616) and note that it implies q^(−8). The current wording suggests (5.11) is itself a q^(−8) statement.
2. State that the implied constant in (5) depends on the Heath-Brown constants for every k ≤ 303, and record that the 10^(−5) margin is tight at k = 303: the minimum is 1.07·10^(−5).
3. In §3.3, say explicitly that atoms with j = ±1 are included only to cover endpoint wrap. The positivity argument tolerates the extra atoms, but this should be stated rather than left to inference.
4. The paper's own [R] note concedes that an unrestricted power saving already appears in prior literature. The contribution should be framed as an explicit-exponent variant.

### A2. Multiplicative expansion, GP, rank-one pairs, squares and perfect powers

**|BB|, |B/B| ≫_ε n^(4/3−ε)** (§4.3). This result is unconditional and does not use S. It splits into two cases.
- *Graph case: at most n^(1/3) states lie below n^40.*
  - Since 2^a·P′ = 3P + z with 0 < z ≤ P, the endpoints determine a, then z, then x, so the graph is simple.
  - Any directed cycle has length at most |BZ| ≤ n². Telescoping gives ‖tγ‖ ≪ t/n^40, contradicting ‖tγ‖ ≫ t^(−8). The graph is therefore acyclic.
  - A path crosses each topological cut at most once. With at most n(l + 1) monotone runs, Σ_v d_v²/2 ≤ V·n(l + 1). Combined with e ≥ n(n − 1 − 2l), this gives V ≫ n^(4/3). ✔
- *Many states below n^40.* Hölder gives E_×(L, Z) ≤ (∫|f|^(2h))^(1/h)·(∫|g|^(2h/(h−1)))^(1−1/h).
  - The first factor is at most l·n^(o(1)), by the h-fold divisor bound below n^(40h).
  - The second factor is at most n^(1+1/h). I verified the exponent identity (1 + 2/(h−1))·(h−1)/h = 1 + 1/h for h = 2, …, 50.
  - Hence |LZ| ≥ l²n²/E_× ≥ n^(4/3−1/h−o(1)). ✔
- **On the "Solymosi/Rudnev coupling" requested in the brief:** the 4/3 bound does *not* come from Solymosi's sum–product inequality. That inequality appears only as a complementary product estimate, |B + B|²·min(|BB|, |B/B|) ≫ n⁴/log n. The manuscript correctly warns that it cannot be inverted.

**E_× ≪ n³·exp(−c·√log n).** The chain is as follows.
1. Reiher–Schoen gives a subset of size ≫ n/√K with difference doubling O(K⁴).
2. The Ruzsa-type conversion gives sum doubling of at most the square of that. The proof of the minimal-growth inequality given in the manuscript is correct.
3. A torsion-free weak PFR theorem gives affine dimension O(log K) on a K^(−O(1)) fraction.
4. The coset bound h_max ≤ (Crn)^(r/(r+1)) then gives log n ≪ log²K.

This is correct **on cycles and fixed-source prefixes**, where S = O(n), and the scope is stated correctly.
- *Revision:* confirm the theorem number for the ℤ^d (torsion-free) weak-PFR statement in the cited Gowers–Green–Manners–Tao paper. I could not confirm that "Theorem 1.3" is the ℤ^d version.

**GP = O(√n) and O(n log n) rank-one pairs.**
- (7) is correct. In each coset, the selected r valuation coordinates in [0, T) give at most T^r points. Multiples of p^T number at most 1 + S/(T·log₃p), because d | Q < 3^A in every gap between hits.
- (8) and (9) follow. For the GP bound, the middle half of the terms share the factor (pq)^(⌊L/4⌋), so L² log(pq) ≪ S. ✔

**The two-step square chain.** The manuscript proves a stronger statement than the one in the brief: x_i = u² and x_(i+2) = w² force u = w = 1, *for an arbitrary middle state*. The brief's chain 3u² + 1 = 2^(2a)·v², 3v² + 1 = 2^(2b)·w² is the special case in which the middle state is also a square.
- *First edge.* For odd u, u² ≡ 1 (mod 8), so 3u² + 1 ≡ 4 (mod 8). The outgoing valuation is exactly 2, so Q = 3 + 2² = 7. There is no other parity case.
- *Second edge.* Any incoming edge to a square has even valuation. From 2^e·w² = 3v + 1 we get 2^e·w² ≡ 1 (mod 3). This forces 3 ∤ w, so w² ≡ 1 (mod 3) and 2^e ≡ 1 (mod 3), hence e is even. Write e = 2b.
- *Conclusion.* (1) with r = 2 gives 2^(2+2b)·w² = 9u² + 7, so (2^(1+b)·w − 3u)(2^(1+b)·w + 3u) = 7. Both factors are positive, so they are 1 and 7. Hence 2^(1+b)·w = 4 and 3u = 3, giving u = w = 1, b = 1, and middle state 1.

No sign case, valuation case, or 3-divisibility case escapes. This argument needs no simultaneous Pell equations, no Bennett/Ljunggren/Cohn results, and no Lucas sequences. ✔ **Certified.**
- *Single edge.* For a = 2, the equation is the Pell equation X² − 3Y² = 1 with X = 2v and Y = u. Descent by 2 − √3 is correct. Odd-index solutions give odd u and odd v. The seven root pairs up to u ≤ 10^7 match the manuscript exactly.
- *Independent search.*
  - I generated all 35 odd-index Pell edges with u < 10^40, which far exceeds the requested 10^12. No v is itself a Pell root except at (1, 1), so no consecutive square chain exists other than 1 → 1 → 1.
  - A brute force over all odd u ≤ 2·10^5 confirms that every square-to-square edge has a = 2.
  - A direct two-step iteration from u² for all odd u ≤ 4·10^5 finds only u = 1.

**Common exponent m ≥ 3 on one edge.** I checked BGMP Theorem 1.1 in the source. With S = {p, q} for primes 2 ≤ p, q ≤ 13, it covers A < B S-units and any n ≥ 3, with no condition that the coefficients be m-th-power-free. Its only exceptions with xy > 1 have A ∈ {1, 3, 5}, and A = 3 occurs only with x = 2.
- The smaller coefficient is 2 when a = 1 and 3 when a ≥ 2. Exponent reduction is not needed, and that observation is correct.
- With A = 3 the variable attached to A is the odd number u, so x = 2 is impossible.
- Hence the only solution is (u, v, a) = (1, 1, 2). ✔ A brute force for m = 3, 4, 5 agrees.

**Perfect-power counts: segregation of conditional claims.**
- **Unconditional results.**
  - *§6.2: each fixed finite family of exponent classes is O_m(n/log n).* The coloring by (time mod m, division count mod m) gives Q = D[(2^(A/m)·v)^m − (3^(r/m)·u)^m] ≥ x^(1−1/m) together with Q < 3^A. Combined with log P! ≤ Σ log x, the bound follows. ✔
  - *(12), squares, coefficient 2 log₂3.* The three hits give a two-variable unit equation λ + (1 − λ) = 1 in ℚ(√2, √3), and the Evertse–Schlickewei–Schmidt theorem bounds the number of solutions. Fixed words determine the triple through the monotonicity identity. ✔
- **Conditional results.** These are the bound O_S(n/log n) for all numbers powerful outside S (*including all mixed perfect powers*) and the bound (13) on total height. Section 7 rests on the fixed-degree number-field *abc* inequality (14), with a field-independent constant. §7.4 (coefficient (γ − 1)/(k − 2)) rests on rational *abc*. The derivation given those inputs is correct:
  - (15) follows from the radical bound rad(Z) ≤ (∏_T p)·√(Z/D_Z);
  - the discriminant bound for F = ℚ(√A, √B′, √C) is ≤ 2ηL + O(H);
  - u = (√C + √B′)/(√C − √A) gives h(u) ≥ (L − log(c + d))/8;
  - since 4/100 < 1/8, L ≪ H.

  Both inputs are externally announced results that I could not verify. They are not part of the refereed literature that this review can rely on.
- **Required revision.** The *Main results* paragraph tags the claim "including all mixed perfect powers … O_S(n/log 2n)" as [P]. It must be relabelled as conditional on the external *abc* inputs (the number-field form for §7, the rational form for §7.4).
  - The unconditional statement is that fixed finite exponent sets give O(n/log n), and squares have coefficient 2 log₂3 + o(1).
  - As an unconditional theorem, "all mixed-exponent perfect powers occupy O(n/log n) positions" is **not certified**.
  - The same relabelling applies to the finiteness of all-powerful cycles in §7.3.

**Verdict for A2: certified with minor revisions.** All unconditional components check, including the two-step square theorem, the 4/3 expansion, GP = O(√n), and the rank-one O(n log n) bound. The required change is to relabel the *abc*-dependent statements and to confirm the PFR theorem citation.

---

## Manuscript B

### B1. Quantitative Möbius/Liouville disjointness of fixed basins and of first-hit parity

**Mechanism.**
1. **Merger bound (1)–(2).** Fix shifts n ↦ n + Dh. Equal-time coalescence fails by step s with probability ≪ √((1 + ln(2 + |b|))/s). With s = ⌊(log₂X)/2⌋, this gives E|A(n + Dh) − A(n)| ≪ √((1 + ln 2H)/ln X).
   - The transfer from Haar measure to integers costs 2^s/X ≤ X^(−1/2). Both orbits stay above any fixed target through step s, since T(x) ≥ x/2. ✔
2. **Averaging identity (3).** Averaging g·A over a shift window and replacing A(n + h) by A(n) reduces the problem to E|H^(−1)·Σ_h g(n + h)|. ✔
3. **Short-interval input.** I checked the source text of MRT Theorem A.1. For X ≥ h ≥ 10 it bounds the *raw* mean square, with no main term subtracted:

   (1/X)∫_X^{2X} |(1/h)·Σ_{x≤n≤x+h} f(n)|² dx ≪ exp(−M)·M + (log log h/log h)² + (log X)^(−1/50).

   The manuscript quotes this correctly.
4. **Exponent 1/100.**
   - With h = H = exp(√ln X), the term (log log h/log h)² is ≍ (ln ln X)²/ln X.
   - With M ≥ ¼ ln ln X, the term M·e^(−M) is ≪ (ln X)^(−1/4+o(1)).
   - So (ln X)^(−1/50) dominates, and Cauchy–Schwarz gives (ln X)^(−1/100).
   - The merger term √(√ln X/ln X) = (ln X)^(−1/4) is smaller.
   - **The rate (ln X)^(−1/100) is correct, and it is inherited exactly from the 1/50 in MRT Theorem A.1.**
   - On the question in the brief: MRT/MR save a power of log h, not a power of h, together with an absolute (log X)^(−1/50). This is why H must be quasi-polynomial in ln X rather than (ln X)^A. With H = (ln X)^A, the term (log log h/log h)² would be only (ln ln ln X/ln ln X)², and the rate would collapse to a power of 1/ln ln X. The manuscript's choice H = exp(√ln X) avoids this, and it is still compatible with the merger term.
5. **Offset 5.**
   - Merger holds only for shifts divisible by 5.
   - On nonzero classes, the character expansion modulo 5 turns local progression sums into twisted interval sums of length 5H.
   - For n = 5m, use λ(5m) = −λ(m) and μ(5m) = −μ(m)·1_{5∤m}.
   - All twists have fixed modulus. ✔
6. **First-hit parity.** Synchronization here is *equal-time* coalescence: T^s(n) = T^s(n + Dh) at the same s. It therefore preserves τ^y exactly, not merely its parity, and (2) applies verbatim to (−1)^(τ^y)·1_{τ^y<∞}. ✔
   - The manuscript also correctly shows, in §7.3, that parity *fails* for adversarial moving floors. Its construction attains Liouville correlation 1, and Möbius correlation 6/π². That counterexample is valid, and it correctly limits the claim to fixed targets.

**Independence from the prime-pair argument.** §2.1 uses only the merger bound and MRT. It uses neither the dilation decoupling nor Chowla-type input. ✔

**Spot check.** For the 3x − 1 Basin(17) with the shortcut map, my independent count at X = 10⁴ is |Basin| = 3543, Σμ = 19, Σλ = 15. This matches the manuscript's row exactly. At X = 5·10⁴ the count is 17,445, with Σμ = 70 and Σλ = 47. The Liouville average is 0.0009, and Σλ/√X is 0.21.

These are compatible with the claim, but such small averages cannot test a (ln X)^(−1/100) asymptotic. At ln X = 10⁴ the bound's own terms are still ≈ 0.9. The rate is purely qualitative at accessible sizes, and the manuscript says as much.

**Minor revisions required for B1.**
1. The bound M(μχ; X), M(λχ; X) ≥ ¼ ln ln X − O(1) is justified in the manuscript only by "both functions equal −1 on primes". That is insufficient. Cite the Vinogradov–Korobov bound, as in MRT (1.12), which gives M ≥ (1/3 − ε)·log log X for λ twisted by characters of bounded conductor, and its analogue for μ.
2. The entire rate rests on the scalar merger estimate (1), which is imported from a recent, unrefereed source (Weaver, Lemma 2). Either include a proof or state B1 as conditional on it. Numerically, the probability that (n, n + 1) has not merged by step s decreases: 0.82, 0.68 and 0.65 at s = 4, 8, 11. This is consistent with an s^(−1/2) tail with a large constant, but it does not establish one.
3. State explicitly that (3a) is for fixed tests and fixed targets. Uniformity is lost for input-dependent floors, as §7.3 shows.

### B2. Prime-dilation Gaussian independence and Collatz × Erdős–Kac

**B2.1. What is correct.**
- *The 2-adic diagonal obstruction is correctly identified.* The joint parity words of pn and qn form a permutation graph, with total variation distance 1 − 2^(−s) from independence. The manuscript does not claim word independence. It claims that the *counts* decorrelate, through the quantity s(h) = v₂(1 − (q/p)·3^h), which is finite for every h when p/q ∉ 3^ℤ.
  - The bracket bound (4) is plausible and consistent with Mahler's preprint for the first (1 − ε)·log₂X steps.
  - Empirically, the standardized correlation corr(Z(5n), Z(7n)) is +0.008 at X = 5·10⁴, against +0.169 for (n, 3n), which locks slowly as §2.2 predicts.
- *The 3x + 5 refutation is correct and elementary.* 5 | T₅(x) ⇔ 5 | x, so divisibility by 5 is orbit-invariant.
  - For primes p, q ≠ 5, the event 5 | pn coincides with 5 | qn.
  - Conditionally on the sector the dilations are independent, so Cov = Var(1_{5|n})·Δρ₁·Δρ₂ = (4/25)·Δρ₁·Δρ₂. This is (15).
  - Every +5 cycle lies in a single sector. The census totals are consistent: the basin counts sum to 10⁶, and the basin of 5 is exactly the multiples of 5. So global centering fails for every individual +5 cycle. ✔
- *Collatz × Erdős–Kac, via the "second proof" of §8, conditional on the one-dimensional clock law.*
  - With H = X^(1/L) and z = X^(1/L²), the error in the truncated moments is 2^r·z^r/H = 2^r·X^(r/L² − 1/L) = o(1) for each fixed r.
  - The omitted primes have mean 2 ln L = o(√L).
  - The merger error is √(ln H/ln X) = L^(−1/2).
  - This is a clean, essentially elementary argument. Given a Gaussian limit for Z_f alone, it proves (Z_f, W) ⇒ N(0, I₂). Uniformity over squarefree divisors d ≤ X^(o(1)) follows from (21). The bound O(√((1 + ln 2r)/ln X) + r·X^(−2/3)) is correct, and the manuscript correctly notes that d ≤ X^ε leaves an O(√ε) loss.
  - Empirically, corr(Z, W) is −0.040 at 5·10⁴. This agrees with the manuscript's −0.042 at 10⁶. Var W is 0.35, which shows the slow ln ln convergence the manuscript acknowledges.

**B2.2. Blocking gap.** The main theorem (Z_f(pn), Z_f(qn)) ⇒ N(0, I₂) needs the joint law to survive past the information horizon. The total lifetime is about 4.82·log₂X steps, while the input supplies only log₂X bits. The manuscript concedes in §3 [R] that the Brownian bracket argument does not reach the end of the lifetime. The whole weight then falls on the reverse-scale transfer estimate **(7)** and its proof in **§5.2**. That proof is not verifiable as written:
1. The authors themselves state: "The proof below is informal … The asymptotic arguments require mathematical review" (§1, tag key).
2. §5.2 imposes K^(10^7) ≤ m and introduces several further quantitative ingredients:
   - a mesh of width K^(−100);
   - an "eight-observation" Gaussian comparison to O(K^(−90));
   - smoothing at radius K^(−200);
   - blocks of ⌊√K⌋ reverse steps with frozen mixed derivatives.

   Each is asserted in one or two sentences. In particular, (8) asserts that the reverse threshold R_{ij} "agrees with the forward threshold test outside reversals of the size just bounded". That requires a quantitative order-preservation property of the descent map in the starting index. The manuscript reduces it to first-equality fusion via (1), but never states it as a lemma with a proof.
3. The forward mixed-moment bounds (9) use the §3 block sign sums at dates where the inputs are rounded multiples of a *common* real parameter U across two arms. The §3 estimate was proved for Haar binary input on a single scale. The claim that "the next 2q + O(m^(3/4)) + m/8 low binary digits … have Haar law up to exponentially small variation by CRT", applied simultaneously to two arms with entry discontinuities, is asserted without proof.
4. The single-coordinate moving-floor CLT, in natural density, is used throughout. It is itself a substantial result: it goes beyond log-density "almost bounded orbits" theorems and is attributed to recent, unrefereed preprints. It is reproved here only in the same sketch style (§4–§6.3).

No step is shown to be *false*, and the numerics are consistent with the claim. The step that fails is the proof of estimate (7) for distinct multiplier classes. Without (7), neither (11), (14) nor the joint terminal law of §6.3 follows, and the Kátai criterion (19) cannot be fed with dilation-pair input.

**B2.3. Repairability.** The gap is repairable in principle. A complete write-up of §5 would need four lemmas:
- (a) an explicit common-experiment lemma, with its conditioning;
- (b) a stated and proved order-preservation and fusion lemma for the reverse thresholds;
- (c) the multiscale error summation, with all exponents fixed;
- (d) a self-contained proof, or a refereed citation, for the one-dimensional moving-floor CLT in natural density.

**B2.4. What survives B2.**
- The 3x + 5 obstruction (15), unconditionally.
- Collatz × Erdős–Kac (20) and the arithmetic-progression uniformity (21), conditional only on the one-dimensional clock CLT and the merger bound (1).
- The parity counterexample of §7.3.
- B1, which is independent of B2.

---

## Independent verification

The script is a single standard-library Python file, run with a virtual-memory limit of 240,000 KiB and a 12-second limit. It produces the following output, abridged.

```
PASS H=n^(1/300), saving H^(-1e-5) = n^(-c*)
PASS Heath-Brown saving > 1e-5 for all 3<=k<=303  min=1.0719e-05 at k=303
PASS H2(0.61) < 0.967  0.96480
PASS 0.61*log2(3) < 0.967  0.96683
PASS q' H ~ H^9 = n^0.03 < m = n^0.031
PASS delta*T0*n = n^-0.0005 <= rho^2 = n^-2c*
PASS AP span exponent log_3 2 = 0.630930
PASS Holder: (1+2/(h-1))(h-1)/h == 1+1/h
PASS abc step: 4/100 < 1/8
PASS rate: sqrt((lnX)^-1/50) = (lnX)^-1/100; merger (lnX)^-1/4 smaller
PASS ||q gamma|| q^7.616 bounded below on 29 convergents  min=0.415
PASS consecutive square chain u^2->v^2->w^2 (35 Pell edges, u<1e40): only (1,1,1)
PASS Pell list for u<=1e7 matches manuscript
PASS brute force odd u<=2e5: square-to-square edge forces a=2
PASS lag-two square return for odd u<=4e5: only u=1
PASS 3u^m+1=2^a v^m (m=3,4,5): only (1,1,a=2)
PASS 3x-1 Basin(17) at 1e4: 3543 / 19 / 15 (matches manuscript)
   X=50000: |Basin17|=17445  sum mu=70  sum lambda=47
   (5n,7n): corr(tau)=+0.0514 corr(Z)=+0.0078  basin17 joint-minus-product=+0.00287
   (7n,11n): corr(tau)=+0.0690 corr(Z)=+0.0265  basin17 joint-minus-product=+0.00279
   (n,3n):  corr(tau)=+0.2108 corr(Z)=+0.1691  basin17 joint-minus-product=+0.04985
   Erdos-Kac x clock at X=50000: corr(Z,W)=-0.0404  var W=0.347
   (n,n+1) non-merger by step s: 0.816 (s=4), 0.683 (s=8), 0.653 (s=11)
ALL PASS
```

**Cited external statements checked against their source text.**
- Rhin's bound, as reported in Lagarias–Soundararajan Lemma 5.3, equation (5.11): exponent 7.616, with u₀ = 0 allowed.
- MRT Theorem A.1: a raw mean square with a (log X)^(−1/50) term, no main term subtracted, and h ≥ 10.
- MRT (1.12): M ≥ (1/3 − ε)·log log X.
- BGMP Theorem 1.1: hypotheses and the complete exceptional list.

**Not checked.**
- The theorem number of the torsion-free PFR statement.
- The externally announced Lean-verified *abc* releases, both rational and fixed-degree number-field.
- The scalar merger lemma.
- The prior joint-Brownian preprint.

These are flagged above as dependencies.

## Required actions

| Claim | Required action |
|---|---|
| A1 | Make the citation and margin clarifications in items 1–4 of A1. |
| A2 | Relabel every statement covering all mixed exponents or all powerful numbers, and the finiteness of all-powerful cycles, as **conditional on the external *abc* inputs**. Keep "fixed finite exponent sets, O(n/log n)" and "squares, coefficient 2 log₂3" as unconditional. Confirm the PFR theorem citation. |
| B1 | Add the Vinogradov–Korobov citation for the bound on M. Either prove the scalar merger lemma (1) or state B1 as conditional on it. |
| B2 | Supply complete proofs of (7) and of the one-dimensional moving-floor CLT (lemmas (a)–(d) above), or downgrade the prime-dilation independence to a conjecture supported by the surviving results and numerics. |
