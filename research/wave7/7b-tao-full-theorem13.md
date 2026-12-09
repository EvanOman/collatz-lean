# Wave 7B · Tao’s first-passage theorem and height-matched bank meetings

`Collatz.Wave7.Tao.tao_theorem_1_3` proves that for every natural-valued $f$ tending to infinity, the positive starts $n$ whose ordinary Collatz orbit visits an integer at most $f(n)$ have logarithmic density one. In the integer experiment, at one million starts per map, a modulus exceeding both endpoint and bank heights removed every false match. The ordinary map retained all 102,038 exact bank hits and eliminated 825,299 false modular hits.

## Proof and provenance

```lean
theorem tao_theorem_1_3 (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ, Collatz.iter k n ≤ f n} 1
```

Here `HasLogDensity` means convergence of the reciprocal weight of successful starts through $X$, divided by `Real.log X`. The time can depend on the start. The constant function 1 fails the divergence hypothesis, so the fixed-target conjecture remains open. [Frozen map](../../Collatz/Statement.lean) · [Density definition](../../Collatz/Theory/KrasikovLagariasAndDensity.lean) · [Tao, Theorem 1.3](https://arxiv.org/html/1909.03562v7#S1)

The long proofs of the dyadic valuation estimate, first-passage comparison and logarithmic-density reduction are adaptations of **Trevor Morris’s existing formalization**, commit `907302e6dcf796ad64261d668b18b12fecdd7096`. The new file incorporates their source so that the requested standalone Lean invocation can replay them. Both manifests pin Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The file includes the upstream Apache 2.0 license, source-module headings, and the local proofs identifying the two developments’ maps and probability laws. [Pinned upstream source](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096) · [Upstream Section 5](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096/TaoCollatz/Sec5) · [Theorem 1.3 in Lean](../../Collatz/Wave7/TaoFullTheorem13.lean#L12808)

| Result | What the proof compares |
| --- | --- |
| Proposition 1.9 | An odd input approximately uniform modulo $2^{n'}$, with $n'\ge (2+c_0)n$, gives an $n$-tuple of actual valuations exponentially close to independent positive geometric waits. The constants are uniform in the input law and $n,n'$ after fixing the precision margin and the input error constant. |
| Propositions 1.17 and 1.14 | Wave 5’s Fourier decay supplies Wave 6’s full fine-scale estimate. `syracZ_toReal_eq_syrLaw` identifies each probability of the replayed offset law with the corresponding repository mass. `fine_scale_mixing_at` applies Wave 6 to the fiber oscillation that Section 5 actually uses. |
| Proposition 1.11 | For $\alpha=1.001$, the probability of never crossing $x$ is $O(x^{-c})$ on each of two odd logarithmic intervals. The integer first-landing laws from $[x^\alpha,x^{\alpha^2}]$ and $[x^{\alpha^2},x^{\alpha^3}]$ differ by $O((\log x)^{-c})$. There is a separate nonpassage term because the totalized landing map assigns 1 on failure. |
| Theorem 1.3 | Section 3 sums the scale errors and transfers from odd to all positive starts. The local conversion proves that the natural-valued orbit minimum is attained, identifies every raw iterate, uses the strict threshold $f(n)+1$, and changes the harmonic normalization using $H_X/\log X\to1$. |

The first-passage estimate compares two distributions on integers. The proof evaluates harmonic sums of ternary residue classes after stepping back from the first crossing. Proposition 1.14 enters this estimate with a bound uniform over the landing event. `tao_passLoc_eq_frozen` gives the exact raw time of a successful odd landing as its Syracuse time plus the sum of its intervening valuations. The finite inequality `logDensityRatio_of_stopped_residues` also permits direct testing of a proposed bank and an arbitrary raw stopping clock. It charges the discrepancy between the stopped residue histogram and `syrLaw`, plus the harmonic weight of the start-indexed aliases. [Stopped pushforward inequality](../../Collatz/Wave7/TaoFullTheorem13.lean#L854) · [Tao, §3](https://arxiv.org/html/1909.03562v7#S3) · [Tao, §4](https://arxiv.org/html/1909.03562v7#S4) · [Tao, §5](https://arxiv.org/html/1909.03562v7#S5) · [Wave 6 fine-scale proof](../../Collatz/Wave6/TaoFineScaleAndMeetings.lean)

For the finite inequality, let $P$ be the empirical stopped-residue law weighted by $1/n$ and normalized by $H_X$. Let $R$ be the residues of a bank whose members can continue to the target, and let $D$ contain the starts giving a false bank match. Then

$$
\operatorname{logDensityRatio}(\mathrm{hits}(f),X)
\;\ge\;
\frac{H_X\bigl(\mu_k(R)-\sum_r |\mu_k(r)-P(r)|\bigr)
      -\sum_{n\in D}1/n}{\log X},\qquad X>1,
$$

where $\mu_k=\mathrm{syrLaw}(k)$. Both distributions have total mass one, so the displayed discrepancy is twice half-TV. If both endpoint and bank heights fit, Lean permits $D=\varnothing$. This finite inequality accepts a stopping time chosen separately for each start.

## Which modular matches are integer meetings?

For a finite bank $B$ and $M=3^k$, write $y=r+Mq$ with $r=y\bmod M$. The set
$$
Q_B(r)=\{\lfloor b/M\rfloor:b\in B,\ b\bmod M=r\}
$$
records **all** bank levels at $r$. An integer hit is exactly $q\in Q_B(r)$. A false match has $Q_B(r)\ne\varnothing$ and $q\notin Q_B(r)$. A singleton fiber gives the requested test against a single bank quotient. These equivalences preserve distinct starts that share an endpoint.

If each $b\in B$ has $b<M$, every alias has $y\ge M$. Consequently its count is at most the size of the endpoint height tail, and $M\cdot\#\mathrm{aliases}\le\sum_{n\in S}Y(n)$. When every observed endpoint is also below $M$, a residue match certifies an integer hit. An endpoint bound alone fails even for $M=9$, $y=5$, $B=\{1,23\}$. Here the endpoint has quotient zero and the only matching bank element has quotient two. [Quotient and height proofs](../../Collatz/Wave7/TaoFullTheorem13.lean#L457)

## Nine exhaustive censuses

Every integer start from 1 through $X$ has weight one. The reference bank is the set of odd integers reaching 1 in at most $D=2\lceil\log_2 X\rceil$ **raw** steps with the entire path in $[1,X]$. Strip initial twos, exclude starts that hit the bank at odd observations 0 through 4, then stop at the first bank hit in the following six odd steps or take the sixth endpoint. Thus comparisons across moduli use the same starting cohort, clock and integer endpoints. The model at precision $k$ is the signed $k$-wait offset law, the pushforward of `syrLaw(k)` under multiplication by $d$. For $k>6$ the six-step cohort still retains information about its warm starts at that resolution. [Experiment](../../scripts/wave7_7b.py) · [Wave 6 baseline](../wave6/6b-tao-finescale-and-meetings.md)

In the table, $k_*$ is the least exponent for which every recorded bank member and endpoint is strictly below $3^{k_*}$. **All nine matched alias counts are zero.** Each TV entry is the upper endpoint of an integer-certified half-ℓ¹ interval of width 0.000001. The formal paper uses full ℓ¹.

| X | d | Survivors | Largest endpoint | $k_*$ | Aliases at $k=6$ | Exact hits at either precision | TV at 6 | TV at $k_*$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | +1 | 7,865 | 472,391 | 12 | 355 | 1,724 | 0.390668 | 0.982452 |
| 10,000 | −1 | 8,682 | 472,393 | 12 | 1,526 | 902 | 0.446783 | 0.982454 |
| 10,000 | +991 | 9,858 | 589,499 | 13 | 292 | 232 | 0.232903 | 0.992844 |
| 100,000 | +1 | 88,569 | 5,668,703 | 15 | 37,975 | 13,868 | 0.192511 | 0.993348 |
| 100,000 | −1 | 92,526 | 5,668,705 | 15 | 44,459 | 7,635 | 0.219727 | 0.993352 |
| 100,000 | +991 | 99,187 | 5,785,811 | 15 | 9,941 | 1,204 | 0.107342 | 0.993146 |
| 1,000,000 | +1 | 939,300 | 57,631,823 | 17 | 825,299 | 102,038 | 0.093737 | 0.992649 |
| 1,000,000 | −1 | 959,882 | 57,631,825 | 17 | 838,031 | 57,002 | 0.102064 | 0.992617 |
| 1,000,000 | +991 | 996,013 | 57,630,833 | 17 | 234,018 | 7,519 | 0.046072 | 0.992598 |

At $X=10^6$ the $+991$ baseline includes 27,263 aliases with certified nonroot fate. The corresponding counts are zero for $+1$ and 625,054 for $−1$. Keeping only endpoints below 729 while allowing the full bank still leaves 95,053, 132,977, and 21,506 false matches respectively for $+1,−1,+991$. Clipping **both** sides to $[0,729)$ retains 128,324, 153,082, and 89,552 starts, with 33,271, 14,929, and 4,352 exact hits. Raising the modulus to $3^{17}=129{,}140{,}163$ instead retains the full cohorts.

### Cost in backward depth

Each row now holds the six-step stopped endpoints fixed and re-tests them against nested banks with the same path-height cap $X$. Exhaustion means a full reverse breadth-first search inside $[1,X]$. A half-coverage depth is the least raw depth capturing half the survivor multiplicity. An unattainable value means even the exhausted height-capped bank covers less than half. The final column gives the first exponent with no *observed* false matches in the reference bank, sometimes well below $k_*$.

| X | d | D | Hits at D/2 | Hits at D | Hits at 3D/2 | Hits after exhaustion | Half-coverage depth | First alias-free k |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | +1 | 28 | 5 | 1,724 | 2,544 | 6,023 | 87 | 9 |
| 10,000 | −1 | 28 | 29 | 902 | 1,236 | 1,377 | unattainable | 12 |
| 10,000 | +991 | 28 | 28 | 232 | 374 | 1,588 | unattainable | 9 |
| 100,000 | +1 | 34 | 65 | 13,868 | 25,333 | 65,403 | 97 | 12 |
| 100,000 | −1 | 34 | 28 | 7,635 | 13,053 | 17,027 | unattainable | 14 |
| 100,000 | +991 | 34 | 2 | 1,204 | 2,463 | 20,451 | unattainable | 10 |
| 1,000,000 | +1 | 40 | 93 | 102,038 | 221,692 | 708,882 | 112 | 15 |
| 1,000,000 | −1 | 40 | 67 | 57,002 | 117,847 | 216,685 | unattainable | 16 |
| 1,000,000 | +991 | 40 | 8 | 7,519 | 19,622 | 666,237 | 313 | 13 |

### Increasing the stopping budget along with the modulus

This control retains the warm survivor cohort and reference bank. For each $k=1,2,\dots$, it stops after at most $k$ odd steps and tests the strict common height bound. The table gives the first passing $k$. Exact hits can now increase because the clock gives the orbit more chances to meet the bank. Every reported row again has zero aliases.

| X | d | Clock and k | Largest endpoint | Exact hits | Half-TV interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | +1 | 14 | 1,785,311 | 3,216 | [0.998576, 0.998577] |
| 10,000 | −1 | 13 | 548,047 | 1,516 | [0.995877, 0.995878] |
| 10,000 | +991 | 13 | 645,763 | 597 | [0.994620, 0.994621] |
| 100,000 | +1 | 17 | 60,293,645 | 35,231 | [0.999466, 0.999467] |
| 100,000 | −1 | 17 | 108,962,011 | 17,783 | [0.999400, 0.999401] |
| 100,000 | +991 | 17 | 81,723,143 | 5,361 | [0.999398, 0.999399] |
| 1,000,000 | +1 | 20 | 1,699,000,271 | 355,799 | [0.995779, 1.000000] |
| 1,000,000 | −1 | 21 | 1,532,278,297 | 187,256 | [0.995995, 1.000000] |
| 1,000,000 | +991 | 21 | 6,284,820,275 | 50,713 | [0.996165, 1.000000] |

At $X=10^6$ in this second control, projection to $3^{17}$ certifies the lower TV endpoints and 1 is the universal upper bound. All other tabled intervals come from evaluating the comparison law at the measured modulus. High TV here describes a finite, uniformly weighted, survival-conditioned cohort. Tao’s Proposition 1.11 uses reciprocal weights on growing odd intervals and the first crossing of a height threshold.

### Reproduction

```sh
lake env lean Collatz/Wave7/TaoFullTheorem13.lean
python3 -B scripts/wave7_7b.py
```

The script writes one JSON object per cutoff and offset to stdout. It computes integer counts exactly. For model probabilities it applies the geometric kernel on the doubling orbit, with $2^{60}$ grid units and a 64-term seed. Rounding down leaves a per-bin deficit bounded by $2k$ grid units at level $k$. The code uses those bounds and the overlap identity for TV to round both endpoints outwards. It compares the grid against the independent exact rational calculation in every bin through level 6. [Kernel and checks](../../scripts/wave7_7b.py)

The specified Lean 4.36.0 command exited 0 with zero warnings. All 361 public theorems and theorem aliases have matching end-of-file axiom checks. The only reported axioms were `propext`, `Classical.choice`, and `Quot.sound`, including for `tao_theorem_1_3`. A source scan found no proof placeholders, new axiom declarations, or native decision shortcuts. The Python command exited 0 for the nine censuses and reproduced the Wave 6 survivor, exact-hit, alias and certified nonroot-alias counts, as well as its stopped TV values to the reported precision.

## Wave 8 priorities

1. Bound the harmonic weight of wrong quotient levels for the ordinary map at an intermediate modulus. At $X=10^6$, the gap between the first observed alias-free exponent 15 and the guaranteed exponent 17 gives a concrete test range. Use the signed controls and retain exact integer witnesses.
2. Prove a coverage bound for a growing, height-capped inverse bank. Measure the loss from endpoints above the bank’s path-height cap separately from the loss from finite depth. The ordinary map’s six-step cohort needs raw depth 112 for half coverage at $X=10^6$.
3. Test a bank-specific harmonic event discrepancy against the full-TV penalty in the finite pushforward inequality. Give each observed start its reciprocal weight, compare the resulting bank-event probability with the mass assigned by `syrLaw`, and report the certified lower bound for actual hits.

