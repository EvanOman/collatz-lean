# Wave 7A · Closed circuits, packed descent, and a third boundary

**Every nontrivial closed path has at least 57 maximal circuits. Every positive raw start below $2^{30}=1{,}073{,}741{,}824$ reaches one.** The circuit exclusion reaches 50 using the inherited $2^{28}$ floor alone, 55 at $2^{29}$ and 56 at $5\cdot2^{27}=671{,}088{,}640$.

Write $m$ for the number of maximal odd runs in a nonempty closed shortcut path, $K$ for the total number of odd steps, and $S$ for its shortcut length. The circuit exclusion concludes $x=1$ for the starting valley. It covers every rotation and repeated returns. The frozen conjecture quantifies over all positive raw starts, including trajectories that never return. It remains open. [Formalization](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Frozen conjecture](../../Collatz/Statement.lean)

## From an open-path budget to a closed-path contradiction

A pair of successive rises at incoming bit cap $B$ costs at most $M-1$ odd steps. Group the first rises in blocks of $s$. At one endpoint of each block, Wave 5A’s cell theorem checks the Newton-lifted inverse by modular multiplication and verifies its dyadic windows. The grouping lemma transfers the bound to the other rises in that block. Wave 7A adds the following rows. Their last column bounds the endpoint height after the pair. [Pair checker](../../Collatz/Wave5/UnconditionalCircuits.lean) · [New rows](../../Collatz/Wave7/FiftyPlusCircuits.lean)

| Incoming $B$ | Group size $s$ | Two-rise cap $M-1$ | Outgoing bit cap |
|---:|---:|---:|---:|
| 287,000 | 22,000 | 332,000 | 482,000 |
| 482,000 | 57,000 | 600,000 | 834,000 |
| 834,000 | 54,000 | 946,000 | 1,388,000 |
| 1,388,000 | 70,000 | 1,530,000 | 2,284,000 |
| 2,284,000 | 99,000 | 2,485,000 | 3,738,000 |
| 3,738,000 | 185,000 | 4,110,000 | 6,143,000 |

Together the six rows have 98 modular groups and six elementary endpoint groups. From a starting valley below $2^{36}$, the first five rows control 47 circuits and the sixth controls 49. From below $2^{49}$ the six-row prefix controls 48. The remaining circuits use the Padé height recurrence with integer rounding at each step. For lengths 49, 51 and 53 the resulting open budgets below $2^{36}$ are respectively 10,492,388, 40,163,675 and 100,459,988.

Rotate to a valley below $T$ and cut the cycle into excursions. If a low valley followed by $t$ high valleys costs at most $B+tE$ and there are at most $h$ high valleys in total, then $K\le mB+hE$. Violating that inequality forces at least $h+1$ high terms in the reciprocal sum, saving $1/F-1/T$ per term against the common floor $F$. If every valley is already high, use $m/T$ directly. The table gives the resulting reciprocal bounds for a path through 55 circuits. The first row works through 66 circuits. [Excursion proofs](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Directed determinant](../../Collatz/Wave4/CycleArcStability.lean)

| Previous lower bound on $K$ | Reciprocal estimate | New lower bound on $K$ |
|---:|---|---:|
| 190,537 | $34/2^{29}+32/2^{40}$ | 10,781,274 |
| 10,781,274 | $6/2^{29}+49/2^{36}$ | 64,497,107 |
| 64,497,107 | $4/2^{29}+51/2^{36}$ | 118,212,940 |
| 118,212,940 | $2/2^{29}+53/2^{36}$ | 171,928,773 |
| 171,928,773 | $55/2^{36}$ | 397,573,379 |
| 397,573,379 | $55/2^{49}$ | $>10^{12}$ |
| $>10^{12}$ | $55/2^{84}$ | $>2\cdot10^{14}$ |

The 55-circuit open budget from below $2^{36}$ is 165,098,310, and the budget from below $2^{49}$ is 261,053,337. Each is smaller than the preceding lower bound on $K$, forcing the respective floor at every valley. The final rotation through 56 circuits gives $K<276{,}000{,}000{,}000\cdot373=102{,}948{,}000{,}000{,}000$, contradicting $K>2\cdot10^{14}$. At the inherited floor $2^{28}$, the same argument through 50 circuits first uses 33 high terms and then 49 high terms at $2^{36}$. This gives $K\ge64{,}497{,}107$, above the 50-circuit open budget of 26,371,773 from a valley below $2^{49}$. [Complete chains](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Exact arithmetic replay](../../scripts/wave7_7a.py)

### Combining the two high-valley counts for circuit 56

At $m=56$ and $F=671{,}088{,}640$, the same three 36-bit excursions use 49, 51 and 53 high terms. They force $K\ge171{,}928{,}773$. Now count valleys above **two thresholds on the same cycle**. At least 55 valleys are at least $2^{36}$ and at least 54 are at least $2^{49}$. The worst admissible reciprocal sum is therefore
$$
\frac{1}{F}+\frac{1}{2^{36}}+\frac{54}{2^{49}}
=1.5047639578\ldots\times10^{-9}.
$$
This crosses the next directed gap, giving $K\ge397{,}573{,}379$. A 56-circuit path starting below $2^{36}$ would cost at most 261,053,380 odd steps, so every valley is now at least $2^{36}$. At least 55 are at least $2^{49}$. The window $1/2^{36}+55/2^{49}$ gives $K\ge6{,}586{,}818{,}670$, above the full 49-bit open budget of 412,794,008. This puts every valley at or above $2^{49}$ and completes the same final contradiction. The proof shows both high counts are invariant under rotation before combining them. [56-circuit proof](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Rational replay](../../scripts/wave7_7a.py)

## Raw descent past 268 million

The new certificate starts from Wave 6A's hitting theorem below $2^{28}$. Split the next band into three residue classes modulo 3. Within each class, 15 shortcut parity decisions give affine progressions of starts $a+mi$ and images $b+si$. If $b<a$ and $s\le m$, every image is strictly smaller than its start. There is a second way to discharge a progression. If every image $y$ is 2 modulo 3 and $2y\le3(a+mi)$, then $(2y-1)/3$ is a smaller positive odd predecessor of $y$. Strong induction on the starting integer transfers its visit to one to $y$ and hence to the start. This includes the predecessor 1. [Raw-step induction](../../Collatz/Wave7/FiftyPlusCircuits.lean)

Ten tabulated inverse paths discharge further progressions. For example, 47 reaches 182 after six shortcut steps and the affine lift sends $47+64i$ to $182+243i$. The checker proves the seed orbit and its slope, verifies that each lifted preimage is smaller, and transfers its visit to one by strong induction. Each of the other nine rows uses the same proof.

The grid covers $[2^{28},2^{30})$ exactly. Of its 805,306,368 starts, 495,861,760 descend in the affine test, 284,688,384 use the single odd predecessor, 11,616,256 use a tabulated inverse, and 13,139,968 go to the packed checker. The latter form 1,604 packets with 8,192 lanes each. Every lane has 54 bits with two guard bits for the update. After a guard failure the current lanes may finish using Wave 5A’s eight-step lookup. The replay records 372,739 packed updates, a longest packet of 374 updates and 21 guard fallbacks. At those fallbacks 17,158 lanes need 54,258 eight-step jumps. [Kernel certificate](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Independent replay](../../scripts/wave7_7a.py)

A separate forward-only Python run covered $[2^{28},2^{30})$. At depth 21, the pointwise test removed 97.777% of parity classes. The remaining 46,611 packets took 7,149,513 packed updates. This uses ordinary forward descent and gives an independent comparison with the shorter inverse-prefix certificate.

## What the higher floor buys

The weighted gap gives $9F\Lambda\le2K+m\le S+K$. To exclude an upper Farey parent $(S_0,K_0)$ by this inequality, the comparison is $9F(S_0\log2-K_0\log3)>S_0+K_0$. Exact rational log enclosures put the first integer crossing at **1,247,401,429** for $(75{,}235,47{,}468)$ and **6,217,784,782** for $(125{,}743,79{,}335)$. The resulting all-length lower bounds are respectively 79,335 and 190,537. Among powers of two, $2^{31}$ is the first crossing for 79,335 and $2^{33}$ for 190,537. For nontrivial closed paths the current all-length conclusion is $K\ge47{,}468$. At $2^{30}$, the elementary reciprocal test gives $K\ge79{,}335$ for $m\le11{,}735$ and $K\ge190{,}537$ for $m\le3{,}934$. The 32-term excursion at $2^{40}$ strengthens this to $K\ge10{,}781{,}274$ for $m\le101$. [Weighted gap](../../Collatz/Wave6/HighCircuitExclusions.lean) · [Threshold theorems](../../Collatz/Wave7/FiftyPlusCircuits.lean)

## Three overlapping circuits and the six rotation ceilings

For a circuit path starting at a positive valley, let $H(x)=\log_2(x+1)$, $q=1.581054$, and $\delta=\log_2 3$. Apply T7’s unconditional moving-shift row to both adjacent pairs of a triple. Wave 6A’s overlap theorem then gives $H(w)\le q^3H(x)+319$. On a path of any length, including length zero,
$$
H(x_m)\le C H(x_0)q^m,\qquad K\le C m H(x_0)q^m,\qquad
C=\delta^2\left(1+\frac{319}{q^3-1}\right).
$$
The strict comparison $q<\sqrt{5/2}$ is kernel-checked. The starting-height factor and the additive cost matter for using this asymptotic improvement at finite lengths. [Padé input](../../Collatz/Theory/PadeSmoothSeparation.lean) · [Composed proof](../../Collatz/Wave7/FiftyPlusCircuits.lean)

The rotation calculation bounds the sum of the rises by taking the minimum of the one-, two-, and three-circuit height estimates at every position. All rounding is upward. An initial elementary rotation supplies a T6 bit cap. A coprime approximant chosen for the resulting $K$ range then gives a second, smaller bit cap. This also covers $m=500$, where the T6 ceiling is above $10^{100}$. The displayed decimals approximate the integer *strict upper caps* in the theorem. [Exact six-row theorem](../../Collatz/Wave7/FiftyPlusCircuits.lean)

| Maximum $m$ | T6 bits | T6 cap | Refined bits | Determinant cap | T6 cap / pair-only cap at same bits |
|---:|---:|---:|---:|---:|---:|
| 100 | 3,806 | $5.15342\,10^{23}$ | 90 | $1.24881\,10^{22}$ | 0.99450 |
| 150 | 5,427 | $6.50497\,10^{33}$ | 123 | $1.50763\,10^{32}$ | 0.99166 |
| 200 | 7,041 | $7.47307\,10^{43}$ | 157 | $1.69944\,10^{42}$ | 0.98890 |
| 300 | 10,259 | $8.54067\,10^{63}$ | 223 | $1.89102\,10^{62}$ | 0.98351 |
| 400 | 13,469 | $8.79649\,10^{83}$ | 291 | $1.93178\,10^{82}$ | 0.97820 |
| 500 | 16,675 | $8.54391\,10^{103}$ | 358 | $1.86104\,10^{102}$ | 0.97291 |

At 400 circuits the new T6 ceiling is about 0.3393 of the original Wave 6A ceiling. Most of this reduction comes from the T7 pair. Adding the overlap reduces the equal-bit pair-only ceiling by a further 2.18%. [Wave 6A table](../wave6/6a-high-circuit-exclusions.md) · [Pair-only replay](../../scripts/wave7_7a.py)

## Three synchronized boundaries

Keep the old endpoint $u$ and the old comparison phase $v$. Choose $w$ one quarter beyond $v$. For sign $s\in\{-1,+1\}$ the two displacements are $3v+s-4u$ and $3w+s-4u$. Any common triple of integer representatives forces their difference to lie in $3\mathbb Z$. For arcs $d w=a v+b$ and $g v=e w+f$, elimination yields
$$
(dg-ae)(w-v)=(g-e)b+(a-d)f.
$$
If $dg-ae=0\pmod p$ and three times the right side is nonzero modulo $p$, both displacements cannot be represented by one integer triple. This calculation works directly with rational phases. [General obstruction and signed control](../../Collatz/Wave7/FiftyPlusCircuits.lean)

| Quarter sizes and edits (zero-based) | $v$ and $w$ | Prime | Forward/return maps modulo the prime | Required congruence for integer $W-V$ |
|---|---|---:|---|---|
| $(1,2,1,2)$, edits 0 and 2 | End of quarters 2 and 3 (one-based) | 19 | $11v+10$, $7w+14$ | $0\,(W-V)\equiv 4$ |
| $(14,1,1,39)$, edits 0 and 1 | End of quarters 1 and 2 (one-based) | 23 | $13v+19$, $16w+3$ | $0\,(W-V)\equiv 4$ |

The module uses the 241-digit convergent exponents from Wave 6D and evaluates their powers modulo the primes by period reduction. Modulo 11 the two lap determinants are nonzero, giving rational fixed points for both words. On the repeated half, the rational displacement at the old opposite boundary is exactly zero. For the additional cut the congruence is exact. [Original ghost construction](../wave6/6d-redteam.md) · [Exact coefficient and existence proofs](../../Collatz/Wave7/FiftyPlusCircuits.lean)

The separate outward-rational replay also rejects the ghosts with *coarse* strips. The old strip contains the sole integer zero. The third strip can be widened to $(6,9)$ or $(15,18)$, respectively. Both widened strips contain integers and neither contains a multiple of three. The old $u,v$ integer witness still passes its two local windows. All 53 choices of secondary cuts after an anchor gap of length two on the signed 5- and 17-cycles retain their exact integer triples. The generic Lean signed-control theorem covers all genuine integer endpoints. These are obstructions to two specified rational itineraries. [Replay](../../scripts/wave7_7a.py)

## Reproduction

The complete $2^{30}$ module passed in **189.61 seconds elapsed** on one pinned logical core (174.26 seconds user and 14.10 seconds system, 188.36 CPU seconds total). All 26 public theorems have individual end-of-file dependency reports. Every report lists exactly `propext`, `Classical.choice` and `Quot.sound`. Lean emitted zero warnings. A source audit also checked the 30 transitive local Collatz modules for unfinished proofs, added axioms and native decision procedures.

The repository pins Lean and Mathlib to v4.36.0. Run the following checks from the repository root. The Python default covers the exact finite arithmetic, both ghost fixtures, the signed controls, the six high-circuit ceilings and the inverse-prefix probe. The two descent commands reproduce the kernel grid and the forward-only comparison respectively.

```sh
lake env lean Collatz/Wave7/FiftyPlusCircuits.lean
python3 -B scripts/wave7_7a.py all
python3 -B scripts/wave7_7a.py descent
python3 -B scripts/wave7_7a.py descent --forward-only
```

## Wave 8 priorities

1. **Test the next all-length threshold at 1,247,401,429.** Verifying the next 173,659,605 starts would raise the unconditional lower bound to 79,335 odd steps. At depth 17, the Python inverse-prefix probe found smaller affine preimages for 1,729 of the 4,228 packets left by forward descent alone. Formalize these preimage witnesses, then measure whether they still save time beyond the one-step and ten tabulated inverse paths already in the kernel. A second approach at $2^{30}$ is to use 36 consecutive odd phases. Normalizing the powers of three into $[1,2)$ gives a worst mean reciprocal of 0.736866625 or less in the exact finite replay. Proving that the same estimate survives the accumulated $+1$ terms and cyclic summation could exclude the 47,468 denominator already at $2^{30}$. The transfer to actual cycles is open.
2. **Test the 57-circuit budget.** With 55 valleys at or above $2^{36}$ and 54 at or above $2^{49}$, a 57-circuit path still gets two terms at $1/F$ in the mixed estimate. The present count needs roughly $1.127\times10^9$ at that step. Compare the cost of raising the floor to the first all-length threshold with that of a seventh grouped row at 6,143,000 incoming bits that forces one more high valley.
3. **Classify families of third-cut obstructions.** For the repeated and unequal patterns, vary the quarter sizes modulo the multiplicative orders used at 19 and 23. Prove the resulting residue conditions uniformly and rerun the signed controls for every new choice of cuts. A family theorem would extend the present two individual certificates.
