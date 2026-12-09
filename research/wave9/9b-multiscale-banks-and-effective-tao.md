# Wave 9B · Conditional bank contraction, an effective Tao prefactor, and fixed-root density

The all-positive-start finite-prefix Tao estimate now has a numerical prefactor, including for the binary logarithm and its iterate. A single counterexample would force at least $c_a X^{21/25}$ counterexamples at every cutoff $X\ge a$ for some positive $a$ coprime to three. The numerical Tao bound at the verified floor is at least four in logarithmic-density units. The conjecture remains open. [Frozen statement](../../Collatz/Statement.lean) · [Effective estimates and density proofs](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean)

## Effective all-start Tao estimate

Let $E_f=\{n:\forall k,\ f(n)<\mathrm{iter}(k,n)\}$, $L_f(X)=\sum_{n\in E_f\cap[1,X]}n^{-1}/\log X$ and $c=1/(640000000\log 2)$. All logarithms are natural except the integer binary logarithms in the targets. The earlier $44x^{-c}$ estimate concerns two odd-start bands with a threshold that varies with the band. The following estimates hold on the whole positive prefix. [Earlier band and prefix statements](../../Collatz/Wave8/HarmonicMeetingsAndQuantTao.lean)

One integer $K$ works in all three rows. It is enormous but specified entirely by integer arithmetic. Set
$$
\begin{aligned}
Q&=10^{56},& W&=160Q+2,& P&=4\cdot10^9\,2^W+2\cdot10^{11},\\
S&=\max(11264,P^2+100(W+20)+10),& R&=440(32Q+4),& N&=S+1,\\
l&=10^{56}4^N,& U&=R+N+lN+40(lN+2),& K&=10^{1002}(U+2)^6 .
\end{aligned}
$$

Write $m=\lfloor\sqrt{\lfloor\log_2 X\rfloor}\rfloor$ and $D=(1+m\log 2)/\log X$. The finite bounds are

| Target $f(n)$ | Domain | Bound on $L_f(X)$ |
|:---|:---|:---|
| Constant $B$ | $B,X\ge2$ | $K/(\log B)^c$ |
| $\lfloor\log_2 n\rfloor$ | $X\ge16$ | $D+K/(\log m)^c$ |
| $\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$ | $X\ge65536$ | $D+K/(\log\lfloor\log_2 m\rfloor)^c$ |

Lean proves all three inequalities both with the sharper closed constant `prefixConstant` and with the integer $K$ displayed here. For this prefactor, $\log_{10}\log_{10} K$ is about $9.63\cdot10^{57}$. This magnitude estimate is arithmetic outside Lean. [Numerical prefix bound](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1081) · [Moving-target bounds](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1090)

**Where the missing constant came from.** Wave 7 takes an unspecified witness for Proposition 1.14 and uses it at $A=17/10$ in the harmonic bridge. Wave 6 asks for the adjacent-digit estimate at $\lceil17/10\rceil+2=4$ and the binary exposure raises the primitive Fourier exponent to $6$. An upper bound on one valid witness cannot bound Lean’s previously chosen witness. [Choice in Wave 7](../../Collatz/Wave7/TaoFullTheorem13.lean#L2228) · [Its use at 1.7](../../Collatz/Wave7/TaoFullTheorem13.lean#L10444) · [Adjacent-digit reduction](../../Collatz/Wave6/TaoFineScaleAndMeetings.lean#L780)

The new renewal proof uses phase tolerance $10^{-24}$, quota $Q$, explicit slab costs and a nine-tenths block contraction of $10^{-6}$ above $U$. Strong induction on the remaining time gives a valid primitive Fourier prefactor $C_6=\max(1,3^6(U+2)^6)$. For the adjacent-digit tail, $b^4 p^b\le25^4$ for $p=(3/2)^{32}/2^{19}$. This yields the full ℓ¹ fine-scale prefactor
$$F=2\,40^4\bigl(1+1105 C_6+(3/2)^{32}25^4\bigr).$$
The proof supplies $F$ at the harmonic comparison itself. A local elaborator substitutes that comparison, its scalar coefficient, and positivity into the affected Wave 7 and 8 proof terms. Lean checks the resulting declarations. The statements about the frozen map still use its original `iter`. [Explicit deep estimate](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L217) · [Primitive Fourier bound](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L446) · [Full ℓ¹ comparison](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L640) · [Specialization](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L743)

## Fixed root and terminal windows

Write $E=\{n>0:\forall k,\ \mathrm{iter}(k,n)\ne1\}$. If one start fails, its forward orbit reaches a positive bad $a$ coprime to three. Halving away the initial powers of two reaches an odd value, whose odd update is $1\bmod 3$. Every predecessor of this $a$ also fails. Applying the T9 certificate to that entire component gives a constant $c_a>0$ with $\#(E\cap[1,X])\ge c_aX^{21/25}$ for **every** $X\ge a$. The root floor includes $F_0=1,342,185,472$. Wave 8A checks every smaller positive start, and the endpoint halves to $671,092,736$. Thus $E=E_{F_0}$. [Bad-component theorem](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1283) · [Coprime target](../../Collatz/Wave3/DensityAmplification.lean#L114) · [Krasikov–Lagarias on every target](../../Collatz/Theory/KrasikovLagariasLP.lean) · [Wave 8A exclusive endpoint](../../Collatz/Wave8/SixtyPlusCircuits.lean#L2828)

At every $X\ge\max(a,2)$, both bounds apply to exactly the same quantity:
$$
\frac{c_a X^{21/25}}{X\log X}\ \le\ L_{F_0}(X)\ \le\
\frac{\mathtt{prefixConstant}}{(\log F_0)^c}.
$$
The right side is independent of $X$ and Lean proves it is at least four. The left side tends to zero. For a divergent moving target, Tao gives a vanishing upper bound but a bad start can cross the moving threshold above the floor, so the exceptional set changes. A sublinear lower bound for a backward tree supplies no positive lower natural density. [Same-set comparison](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1425) · [Floor bound](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1448) · [Wave 8D prime barrier](../wave8/8d-redteam.md)

Let $T(A,X)=\sum_{n\in E\cap(A,X]}1/n$. Three distinct sufficient conditions follow.

- **Cofinal counts, unconditional implication.** For each $\epsilon>0$, a count $<\epsilon X^{21/25}$ at arbitrarily large $X$ rules out every bad component. [Cofinal count theorem](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1360)
- **One shell ratio, unconditional implication.** Fix any integer $J\ge2$. If $T(J^k,J^{k+1})=o((J^{k+1})^{-4/25})$, then Collatz holds. At $X=J^{k+1}$ the shell adds at most $X T(X/J,X)$ starts. Summing bounds $\epsilon(X^{21/25}-(X/J)^{21/25})$ telescopes. A finite initial prefix is absorbed at large $X$. [Geometric-shell theorem](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1370)
- **Upper natural density, conditional on Mazur’s predecessor hypothesis.** The conjecture is equivalent to upper natural density one of reaching $F_0$. It also follows if, for each fixed ratio $J$, the terminal mass is arbitrarily small along a cofinal sequence, which may depend on $J$. Both implications use positive lower natural density for every coprime predecessor component. T9 supplies the weaker exponent $21/25$. [Upper-density theorem](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1330) · [Cofinal terminal windows](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1401)

## Conditional bank contraction

Let $S_0$ be the initial cohort, $S_{j+1}$ the starts whose stage-$j$ integer endpoint misses $B_j$, and $H(S)=\sum_{n\in S}1/n$. With stage-$j$ quantities measured **conditional on $S_j$**, assume $|p_j-P_j|\le\varepsilon_j$ and conditional wrong-level weight at most $w_j$. Then
$$
H(S_J)\le H(S_0)\prod_{j<J}\max\{0,1-(p_j-\varepsilon_j-w_j)\}.
$$
Each factor may also be capped at one. Empty or zero-weight cohorts need no conditional estimates. For actual iterate clocks and root-certified integer banks, every start in $E$ survives. Choosing $S_0=(A,X]$ places the product directly above the terminal mass in the shell criterion. This finite theorem assumes neither independence across stages nor a supply of useful future banks. On an invariant nonroot cohort, any positive model mass must be paid for by discrepancy or aliases. [Survivor product](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1126) · [Terminal bank bound](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1264) · [Invariant obstruction](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean#L1209)

## Exhaustive two-stage census

At ten million, the two-stage product certifies that the ordinary map captures **at least 64.7761571%** of the warm-up survivors' harmonic weight when the second bank doubles its depth. On the same experiment, the negative map captures 13.6961% and the +991 map captures 14.4779%. Each fraction concerns this finite cohort. The controls both contain starts permanently excluded from the root. [Census and reproduction command](../../scripts/wave9_9b.py)

For each signed offset, let $u=\lceil\log_2 X\rceil$ and let $B_f$ contain odd integers with a raw first-hit path to 1 of length at most $fu$ wholly in $[1,X]$. Strip the initial twos. Exclude starts hitting $B_2$ at odd observations 0–4. Stage 1 stops at its first $B_2$ hit in observations 5–10, or at observation 10. Only its exact integer misses advance. Stage 2 starts at their observation 10 and stops at the first bank hit through observation 16, or at 16. We measure $B_2$ and $B_4$ separately as alternative second banks. A start retains its original weight $1/n$ throughout. For $R=B_f\bmod 3^k$, $P$ is the stopped conditional harmonic probability, $\mu$ is the signed pushforward of the Wave 8B Syracuse law, and $w$ is the conditional probability of a residue match with an incorrect integer lift. [Wave 8B protocol](../wave8/8b-harmonic-meetings-and-quant-tao.md) · [Stage construction](../../scripts/wave9_9b.py#L234)

The following table uses $B_2$ at both stages. Signed errors $\delta=\mu(R)-P(R)$ and actual conditional hit probabilities are rounded to nearest. The $k=6$ certificate $[\mu-|\delta|-w]_+$ is rounded **down**. The last two columns give every precision with a strictly positive certificate among $k=4,\ldots,12$.

| $X$ | Offset | Stage 1 $\delta_6$ | Stage 2 $\delta_6$ | Stage 2 $\delta_9$ | Stage 2 hits | Stage 2 $k=6$ certificate | Positive $k$, stage 1 | Positive $k$, stage 2 |
|---:|---:|---:|---:|---:|---:|---:|:---|:---|
| $10^4$ | +1 | −.12386 | −.03947 | −.14442 | .14983 | .07089 | 4 | 4–6 |
| | −1 | −.11563 | −.08996 | −.01967 | .02653 | 0 | 4,5,7 | 4,5,7,8 |
| | +991 | −.02090 | −.15378 | −.07797 | .07873 | 0 | 5 | ∅ |
| $10^5$ | +1 | −.01934 | +.01046 | −.12383 | .15077 | .15077 | 4–7 | 4–7 |
| | −1 | −.14716 | −.19687 | −.01089 | .03412 | 0 | 4,5,8 | 4,5,8,9 |
| | +991 | +.00091 | −.14810 | −.06175 | .06457 | 0 | 4,6 | ∅ |
| $10^6$ | +1 | −.00618 | −.00775 | −.04501 | .14171 | .12620 | 4–9 | 4–9 |
| | −1 | −.00763 | −.01262 | +.04173 | .03737 | .01211 | 4–10 | 4–10 |
| | +991 | −.02595 | −.08691 | −.03937 | .04717 | 0 | 4 | 4,7 |
| $10^7$ | +1 | 0 | 0 | +.02754 | .13060 | .13060 | 4–9 | 4–9 |
| | −1 | 0 | 0 | +.14936 | .03715 | .03715 | 4–11 | 4–12 |
| | +991 | +.00515 | −.00867 | −.03745 | .01797 | .00062 | 4–8 | 4–7 |

At $10^7$ the ordinary and negative $B_2$ each occupy **all 486 unit residues** modulo $3^6$. Each observed endpoint is a unit, so $P=\mu=1$ exactly. The resulting certificate then requires the measured wrong-level weight and recovers the measured hit weight. At precision 9 the ordinary bank occupies 7,046 of 13,122 units and its second-stage signed gap is +.02754. At $10^4$ the corresponding gap is −.14442. The data give no uniformly tiny second-stage error across these cutoffs and precisions. [Integer event and mass computation](../../scripts/wave9_9b.py#L145)

Starting at each second-stage endpoint, follow the raw path until its first root visit, first box exit, or first enclosed repetition. An exit includes endpoints already above $X$. Within each cell, values follow $X=10^4,10^5,10^6,10^7$. Percentages weight starts by $1/n$. The median is the first depth reaching half of **all** second-stage starts by count. A dash means that even the exhausted in-box tree captures fewer than half. The last column measures integer hits using the enlarged $B_4$ second bank on the same fresh cohort.

| Map | Median in-box depth, $B_2$ | Eventual in-box root (%) | Escape (%) | Confined nonroot (%) | $B_4$ stage 2 capture (%) |
|:---|:---|:---|:---|:---|:---|
| +1 | 78, 85, 97, 115 | 91.73, 90.85, 93.22, 94.85 | 8.27, 9.15, 6.78, 5.15 | 0, 0, 0, 0 | 32.61, 44.96, 54.84, 59.56 |
| −1 | —, —, —, — | 3.41, 5.97, 9.79, 11.84 | 7.06, 5.91, 4.15, 3.60 | 89.53, 88.12, 86.06, 84.56 | 3.41, 5.62, 8.26, 9.66 |
| +991 | —, —, 284, 308 | 25.01, 29.35, 86.37, 86.02 | 74.95, 70.60, 3.59, 3.20 | .04, .05, 10.04, 10.77 | 9.77, 9.62, 11.60, 10.54 |

The negative map does gain some hits in stage 2. At $10^7$, however, at least 84.56% of its fresh cohort's harmonic mass already has an in-box certificate of permanent exclusion. No subsequent root bank can capture those starts. At $10^7$ the ordinary stage 1 has 9,640,912 survivors and captures 710,081. Its 8,930,831 misses yield 937,192 hits under $B_2$ or 3,534,181 under $B_4$. The best two-stage product over the tested precisions bounds the remaining harmonic share by .757265824 or .352238429 respectively. The +991 control retains 10.77% certified nonroot mass at its short-bank second-stage endpoint. Slower capture alone fails to explain this control. [In-box classification](../../scripts/wave9_9b.py#L54) · [Wave 8 control barriers](../wave8/8d-redteam.md)

**The $3/7$ toy.** Use Wave 8D's distinct, basin-aware clock and its singleton bank. A root-class start stops on first reaching 1, and every other start stops immediately. All endpoints fit below $3^{X+1}$. At the four cutoffs the exact root counts are 4,287, 42,858, 428,572 and 4,285,715. Their unconditioned harmonic shares are 50.34%, 48.92%, 47.95% and 47.25%, tending to $3/7$. Every other start is in the invariant complement of the classes $1,2,4\bmod7$. Thus stage 2 has zero integer hits, zero aliases, zero box exits, and conditional error **exactly $3/7$** against the old model mass. A model conditioned on this complement instead has $p_2=0$. Either choice gives contraction factor 1. [Verified root basin and sharp bank](../../Collatz/Wave8/Wave8RedTeam.lean#L1304) · [Toy census](../../scripts/wave9_9b.py#L285)

Run `python3 -B scripts/wave9_9b.py` with NumPy installed. The complete run took 29.05 s and 230 MiB peak RSS here. It emits exact counts, outward rational enclosures in billionths, and cumulative raw first-hit counts at $u,2u,4u,8u,16u$ for starts and both stages. Add `--histogram` for all depths. Integer floor sums of $2^{58}/n$ and a per-bin $2k/2^{60}$ model enclosure certify decimal rounding. A separate $X=200$ direct raw-orbit replay with exact rational weights checks the stage populations, signed errors, alias counts and certificates for all three signed maps. The $10^6$ ordinary run independently recovers Wave 8B's .138134 lower bound. These finite computations use Python, outside the Lean kernel. [Cross-check against exact fractions](../../scripts/wave9_9b.py#L308)

## Verification and Wave 10 priorities

The Lean file was checked as a standalone import with `lake env lean Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean` on Lean and Mathlib 4.36.0. All 35 public theorems have EOF axiom audits. Each lists only `propext`, `Classical.choice`, and `Quot.sound`. The check produced zero warnings. The frozen statement’s SHA-256 is `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The census can be reproduced with `python3 -B scripts/wave9_9b.py`. [Lean file](../../Collatz/Wave9/MultiscaleBanksAndEffectiveTao.lean) · [Census](../../scripts/wave9_9b.py)

1. Bound conditional discrepancies and wrong-level weights **before measuring the conditional hits**, especially at nonsaturated precisions. The two-stage certificate reuses observed aliases. A proof needs uniform control on every surviving cohort in a scale schedule.
2. Test and then bound the bank product directly on geometric terminal shells. The unconditional KL target is a shell harmonic mass of order little-$o(X^{-4/25})$. The global fixed-floor Tao bound gives no decay in $X$.
3. Reduce the renewal cutoff and geometric-series loss if a finite numerical Tao bound is needed for observation. Even a substantially smaller prefactor would leave the fixed-floor versus moving-target issue.
