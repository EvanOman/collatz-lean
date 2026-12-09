# Wave 5A · Unconditional circuit exclusions and effective two-circuit growth

## Unconditional exclusions and odd-step lower bounds

**LEAN_CHECKED.** Every nonempty closed maximal-circuit path with at most **33 circuits** starts at 1. The starting valley is arbitrary and the path may repeat a shorter period. Independently, every closed path of length $1\le m\le100$ has fewer than $10^{30}$ odd shortcut steps. Write $K$ for this odd-step count and $S$ for the total shortcut-step count. [Theorems `thirty_three_circuit_exclusion` and `hundred_circuit_odd_ceiling`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**PAPER_CONDITIONAL.** Hercher's published paper excludes nontrivial cycles through 91 local minima. The journal also hosts the 2026 correction to its Theorem 21. The 33-circuit milestone here concerns a complete proof inside this repository's Lean kernel. [Hercher, Journal of Integer Sequences](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) · [Corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)

**OPEN_OBSTRUCTION.** Arbitrarily long closed paths and possible unbounded orbits are outside this exclusion. The frozen conjecture remains open. [Frozen statement](../../Collatz/Statement.lean)

**LEAN_CHECKED.** At $m\le100$ the geometric chain has weight at most $10^{22}$ using slope $8/5$. Rotation makes every valley at least $N=2^{\lfloor K/10^{22}\rfloor}-1$. If $K\ge10^{30}$, the checked exponential–polynomial comparison gives
$$
0<\Lambda=S\log 2-K\log 3 < 100/N
 \le 10^{-1300} K^{-600} \le \Lambda .
$$
For $m\le20$ this contradicts Wave 4A's independent $K\ge72{,}722{,}580{,}972{,}698{,}292{,}428{,}980{,}549{,}124{,}384$. The large absolute prefactor in T5 is accounted for in this comparison. [Wave 4A cutoff](../../Collatz/Wave4/CycleArcStability.lean) · [T5 polynomial floor](../../Collatz/Theory/EffectiveIrrationality.lean)

**LEAN_CHECKED.** The extended descent check covers every positive integer below $9\cdot2^{19}=4{,}718{,}592$. On a dyadic class it proves descent for all its lifts when the image's slope and intercept allow it. At a remaining singleton it tests jumps of eight shortcut steps. The kernel checks both coefficients of the affine jump for all 256 input residues. The packed lookup is used only after proving its agreement with iteration. Strong induction turns descent into a hit of 1. A nontrivial closed path can therefore have no valley below this floor. [Theorem `floor_nine_times_two_pow_nineteen`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**LEAN_CHECKED.** To count high positions, fix $T=2^B$, a verified common floor $F$, and $b=65/41>\delta$. A position is high when its valley is at least $T$. A low position has at most $B$ odd steps in its rise and leaves at most $bB$ bits for its successor. After rotation to such a position, if at most $h$ positions are high, then
$$
 K\le mB+bB\sum_{j=0}^{h-1} b^j .
$$
A larger $K$ forces at least $h+1$ reciprocals to cost at most $1/T$. When all valleys are high, the common bound $m/T$ suffices. This gives a uniform bound on the sum over **positions**, including repeats. With $m\le33$ and $F=4{,}718{,}592$, first $33/F$ crosses the upper gap at $75{,}235/47{,}468$, giving $K\ge79{,}335$. At $B=28$, fifteen high positions would give too few rises. Thus
$$
 \Lambda < \frac{17}{4{,}718{,}592}+\frac{16}{2^{28}}
 = \frac{8848}{9\cdot2^{28}}
 < 125{,}743\log 2-79{,}335\log 3 .
$$
The unimodular lower neighbor $176{,}251/111{,}202$ raises $K$ to at least $190{,}537$. With the previous floor $2^{22}$ this same 33-position comparison gives a window larger than the target gap. The earlier $2^{20}$ floor already fails the common-floor comparison at 21 circuits, since $21/2^{20}>24{,}727\log 2-15{,}601\log 3$. With that same old floor, counting high positions still proves $K\ge15{,}601$ through 64 circuits, $K\ge47{,}468$ through 31 and $K\ge79{,}335$ through 25. [Theorem `many_high_gap` and its numerical applications](../../Collatz/Wave5/UnconditionalCircuits.lean)

**LEAN_CHECKED.** With no restriction on $m$, the normalized Eliahou window puts $S/K$ strictly between the Farey neighbors $1054/665$ and $12079/7621$, giving $K\ge8286$. The bounded-length rows use the indicated reciprocal windows. Each applies to a hypothetical nontrivial closed path without an assumed upper limit on $K$. [Theorem `high_circuit_lower_bounds`](../../Collatz/Wave5/UnconditionalCircuits.lean)

| Maximum circuit count | Minimum odd steps | Reciprocal window used |
|---:|---:|---|
| Any | 8,286 | Normalized Eliahou window at $9\cdot2^{19}$ |
| 259 | 15,601 | $259/2^{22}$ |
| 88 | 47,468 | $76/2^{22}+12/2^{28}$ |
| 59 | 79,335 | $45/2^{22}+14/2^{27}$ |
| 33 | 190,537 | $17/(9\cdot2^{19})+16/2^{28}$ |

**LEAN_CHECKED.** The bridge from $K\ge190{,}537$ to the $2^{29}$ valley floor uses both ends of the path. Rotate to a putative $x<2^{29}$. A parity-prefix tree with at most four parity changes gives at most 36 odd steps in the first three circuits and an endpoint below $2^{49}$. For each later pair, proposed first and second rises $k,h$ force the odd cofactor $d$ to satisfy
$$
d\equiv 3^{-k}(1-2^\ell)\pmod{2^h},\qquad 1\le d\le2^{B-k}
$$
when the starting valley is below $2^B$. All first falls $\ell\ge h$ give the same residue. The large tables group nearby values of $k$ by absorbing a power of three in the cofactor and checking the enlarged starting bound. Ruling out these small representatives bounds the pair's total rise and hence its endpoint. Thirteen pairs and the remaining three geometric steps give at most 189,058 odd steps in the first 32 circuits. Starting instead below $2^{49}$, the analogous 33-circuit budget is 10,426,162. Thus $K\ge10{,}781{,}274$ already forces the $2^{49}$ floor. [Finite pair and middle floor proofs](../../Collatz/Wave5/UnconditionalCircuits.lean)

**LEAN_CHECKED.** In the remaining band $190{,}537\le K<10{,}781{,}274$, Eliahou's product inequality at floor 1 gives $S\le2K$, so every fall is at most $K$. If the last rise were at least 1024, its fall would satisfy $2^\ell x\equiv-1\pmod{3^{1024}}$. Write $\ell=1536j+r$. For the 7,020 possible blocks the kernel checks the least residue of $-2^{-1536j}$ modulo $3^{1024}$ is at least $2^{1565}$. But $2^r x<2^{1565}$. The last rise consequently contributes at most 1,023, and the entire path has at most $189{,}058+1{,}023=190{,}081$ odd steps. That contradicts $K\ge190{,}537$. [Theorem `finite_pair_floor`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**LEAN_CHECKED.** Once every valley is at least $2^{29}$, even $34/2^{29}$ is less than the upper gap at $301{,}994/190{,}537$. Its lower neighbor $16{,}785{,}921/10{,}590{,}737$ forces $K\ge10{,}781{,}274$. At a $2^{49}$ floor and $m\le45$, the determinant formed with $1{,}193{,}652{,}440{,}098/753{,}110{,}839{,}881$ forces $K>10^{12}$. The geometric chain weight is at most $2{,}600{,}000{,}000$, forcing a floor of $2^{380}-1$. Since $K<10^{30}$, T5's independent finite-gap bound then gives $10^{-110}\le\Lambda<45/(2^{380}-1)$, a contradiction. Two small rational Taylor certificates for $\log(9/8)$ and $\log(256/243)$ supply the 34 decimal places for these directed comparisons. [Theorems `large_odd_count_of_floor_29` and `impossible_at_floor_49`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**COMPUTATIONAL_EVIDENCE.** At $m=34$ the best single threshold in this position-count estimate is again $B=28$. It forces sixteen high positions and gives $65/2^{24}$, about 5.72% above the $79{,}335$-denominator gap. Even $18/F$ alone exceeds the gap. The script checks every eligible $23\le B\le28$ exactly. For $B\ge29$ monotonicity of the rise budget forces at most fifteen positions by this estimate. The smallest integer descent floor that repairs this comparison is 4,992,905. The three-rise cap of 36 is also attained below $2^{29}$. Starting at 125,687,199 gives rises $(5,2,29)$ with unit falls, ending at 34,315,188,682,441. [Exact reciprocal comparison](../../scripts/wave5_5a.py)

## Effective growth with unrestricted first fall

**PAPER_CONDITIONAL.** For two consecutive maximal positive integer circuits, write
$H(x)=\log_2(x+1)$ and $\delta=\log_2 3$. Applying Bennett, Filaseta and Trifonov's explicit Padé estimates gives, at every height and for every first fall,
$$
H(z)\le \alpha H(x)+68,\qquad
\alpha=\delta^2-\frac{\delta-1}{11}=2.4589277195\ldots .
$$
This label identifies the published number-theoretic input outside the Lean kernel. All constants are explicit. The argument below gives a second, shorter route with a smaller saving using Győry and Yu. [Bennett–Filaseta–Trifonov, §§2, 5 and 7](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf) · [Győry, Theorem A](https://arxiv.org/pdf/1901.11289#page=3)

**LEAN_CHECKED.** Let the first rise and fall be $k,\ell$, the next rise be $h$, and define the positive odd cofactors by $x+1=2^k d$, $y+1=2^h e$. Exact circuit factors give
$$
t=3^k d=2^\ell y+1,\qquad D=2^\ell-1,\qquad V=t+D=2^{\ell+h}e .
$$
Set $u=\log_2 d, v=\log_2 e$. The two loss identities give
$$
H(z)\le\delta^2H(x)-(\delta-1)(\ell+u+v)+\delta .
$$
The theorem `tabulated_pair_bound` proves the displayed affine estimate from the single explicit alternative $H(x)\le1208+8\ell$ or $H(x)\le11\max(u,v)$. In either case $H(x)\le1208+11(\ell+u+v)$. The allowed constant is $\delta+1208(\delta-1)/11<68$. [Lean module](../../Collatz/Wave5/UnconditionalCircuits.lean)

### How much of the first fall suffices on its own?

**LEAN_CHECKED.** For every target $1<\alpha<\delta^2$,
$$
\frac{\ell}{H(x)}\ \ge\ \frac{\delta^2-\alpha}{\delta}
\quad\Longrightarrow\quad H(z)<\alpha H(x).
$$
At $\alpha=9/4$ the threshold is $0.16537055518\ldots$. Equality in the threshold still gives the strict conclusion. For $y\ge5$ the first update costs at most $1/y\le1/5$ in natural logarithms beyond its full fall. The second fall saves at least $\log(3/2)>\delta/5$, because $2z+1\ge(3/2)(z+1)$. Together these give $H(z)<\delta^2 H(x)-\delta\ell$. For the only smaller odd valleys, $y=1,3$, the next valley is 1. The coefficient is the exact crossing of this elementary linear upper envelope. [Theorems `full_first_fall` and `large_first_fall`](../../Collatz/Wave5/UnconditionalCircuits.lean)

### A uniform moving-gap calculation

**PAPER_CONDITIONAL.** Use Theorem 2.4 of Bennett–Filaseta–Trifonov with seed $9-8=1$, $s=c/d_{\rm P}=2/1$, $z_0=1/9$, and $\varepsilon=1/40$. Here $d_{\rm P}$ is the Padé denominator parameter. Proposition 5.1 supplies $L_1=1.9377$ at $m_0=150$. For $0\le w\le1$ the two maxima in their definitions reduce to
$$
Q=27\max w(1-w)(1-w+w/9),\qquad E=27\max w(1-w)(1-w/9).
$$
Evaluating at $1/3,1/2$ and using $\max w(1-w)^2=\max w^2(1-w)=4/27$ gives $4\le Q\le40/9$, $51/8\le E\le27/4$. Thus $\Omega_3=9L_1/Q>2$, $2<\Omega_4=64 L_1/(9E)<3$, and $1/8<\lambda_3=\log\Omega_4/\log(81\Omega_4)<1/5$. In particular $\lambda_3-\varepsilon>1/10$. [Theorem 2.4](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=7) · [Proposition 5.1](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=11)

**PAPER_CONDITIONAL.** Both $C_1$ integrands are bounded above by one. The two $C_2$ integrals are $1/6$ and $17/18$. Substitution in the prefactors gives $C_{1,j}\le54$, $1/100\le C_{2,j}\le54$, so $\kappa_1\le108D$. Both $\kappa_2$ and $\kappa_2/2$ lie between $10^{-3}$ and $10^3$. In the paper's maximum defining $M$, the first entry is at most $7+\log_2 D$. The next two are bounded above by $48\log(81000)/\log(81)<150$. Hence $M\le150+\log_2 D$ and
$$
\log_2 x_0(D)=\frac{2(M+1)\log_2 9}{1-\lambda_3}
  \le 8(M+1)\le1208+8\log_2 D.
$$
If $t<x_0(D)$, use $H(x)\le\log_2 t$ and $D<2^\ell$ to get the first alternative. [Definitions preceding Theorem 2.4](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=8)

**PAPER_CONDITIONAL.** For $t\ge x_0(D)$, write $W=\max(d,e)$. The conclusion following (2.11) repeats the first cofactor in its minimum. Even this reading gives $W\ge(t/W)^{1/10}$ when $t/W\ge1$, since both $3^k d=t$ and $2^{\ell+h}d=Vd/e$ are at least $t/W$. If $t/W<1$, $W>t$ gives the desired inequality directly. Consequently $H(x)\le\log_2 t\le11\log_2 W$. The orientation in the proof can also be checked directly. Equation (7.4) takes the absolute difference. The bounds leading to (7.5) only need $t\le\min(t,V)$. The comparison of the reduced cofactors in (7.7) acquires the factor $t/V>1/2$, since $D<t$. Keeping the factor $(9/8)^{cm}$ in (7.6) cancels its reciprocal in (7.7). This replaces $\kappa_2$ by $\kappa_2/2$, already covered above. These steps use the nonzero integer determinant and divisibility by the extracted powers. Any extra prime divisibility of $d,e$ preserves them. [Proof of Theorem 2.4, especially (7.4)–(7.7)](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=25)

**PAPER_CONDITIONAL.** An independent S-unit check handles the moving shift by putting it in the coefficients. Use $(e/D)2^{\ell+h}-(d/D)3^k=1$ over $\mathbb Q$, with places $S=\{\infty,2,3\}$. The S-unit unknowns are the two pure powers. The parameters in Győry–Yu's theorem have degree 1, $s=3, P_S=3, R_S=(\log2)(\log3)<1$. Its coefficient multiplying the maximum of one and the two logarithmic coefficient heights is at most $6\cdot48^{12}<10^{21}$. Reducing a rational coefficient only lowers its height. Since $\log3>1$, this gives $k\le10^{21}(2+\ell+u+v)$. The checked transfer `pair_of_rise_bound` gives exponent $\delta^2-(\delta-1)/(10^{21}+1)$ and additive constant $3\delta-2$. This argument uses no Padé parameter table. [Győry, Theorem A and definitions](https://arxiv.org/pdf/1901.11289#page=3)

### T5 and iteration

**LEAN_CHECKED.** When $d=3^a w$ and $e=3^b w$, the common factor cancels. The positive integer $J=k+a-b$ satisfies $3^k d=3^J e$. The ratio $V/t=2^{\ell+h}/3^J$ is strictly between 1 and $1+1/y$, so both T5 bounds apply to the *same* positive form. Thus $y<\min(10^{1300}J^{600},10^{28200}J^{22})$. For example, the path $15\to5\to1$ has $d=1,e=3,J=3$. More generally $J\log 3\le\log t\le H(x)\log 3$. Composing this cap with the one-edge height estimate $H(z)\le\delta H(y)$ gives the corollary $H(z)\le\delta\log_2(1+10^{28200}H(x)^{22})$ on this subset. For arbitrary $d,e$, cancellation with the additional term $\log(e/d)$ falls outside the homogeneous T5 estimate. [Lean circuit statements](../../Collatz/Wave5/UnconditionalCircuits.lean) · [T5](../../Collatz/Theory/EffectiveIrrationality.lean)

**LEAN_CHECKED.** Given $\alpha>1,C\ge0$ and the pair inequality on all consecutive circuits, set $t_0=C/(\alpha-1)$. Each pair multiplies $H+t_0$ by at most $\alpha$. A remaining single circuit multiplies it by at most $\delta$, and each rise costs at most its starting height. For any open path of $m$ circuits the kernel gives
$$
H(x_m)\le \delta(H(x_0)+t_0)(\sqrt\alpha)^m,\qquad
K\le m\,\delta(H(x_0)+t_0)(\sqrt\alpha)^m .
$$
This includes empty paths and odd lengths. For $x_0>0$ one has $H(x_0)\ge1$, yielding $K\le\delta(1+t_0)mH(x_0)(\sqrt\alpha)^m$. [Theorems `affine_pair_chain` and `affine_pair_odd_ceiling`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**PAPER_CONDITIONAL.** With the tabulated pair estimate this gives the explicit per-circuit base $1.56809684635\ldots < \delta=1.5849625007\ldots$, and the coefficient $\delta(1+68/(\alpha-1))=75.45939000\ldots<76$. These constants make a uniform asymptotic improvement. The finite cycle exclusion uses its own smaller, kernel-checked two-rise budgets. [Padé parameters](https://people.math.sc.edu/filaseta/papers/BFTpaper0207.pdf#page=8)

## Synchronized endpoints and signed controls

**COMPUTATIONAL_EVIDENCE.** Wave 4D's high-minimum fixture has four enormous quarters, each with 31,150,961,018,190,238,869,556 odd inputs and 49,373,105,075,258,054,570,781 shortcut steps. The eight-circuit figure describes the tested window. The script encloses the marked minimum between $11\cdot10^{24}$ and $2^{84}$ using rational intervals. All replay decisions use integer or rational arithmetic. [Replay](../../scripts/wave5_5a.py) · [Original fixture](../wave4/4d-redteam.md)

**PAPER_CONDITIONAL.** For quarter counts $(k_0,s_0)$ put $A=2k_0-s_0$, $L=2s_0-3k_0$, and $r=3^{k_0}/2^{s_0}\in(0,1)$. An ordinary quarter is $A$ repetitions of the odd-gap pair $(1,2)$, then $L$ twos. A pair maps $X+5\mapsto(9/8)(X+5)$, and a two maps $X-1\mapsto(3/4)(X-1)$. Thus a quarter maps $X\mapsto rX+C$ with $C=1+5r-6(3/4)^L$. Switching the first pair to $(2,1)$ in one quarter adds $2r/9$ to that quarter's intercept. Let $X_0$ start the switched quarter and $v=X_1$ start the next. The first switched gap reaches $u=(3X_0+1)/4$. Regular pairs increase at their boundaries and the tails decrease to the next quarter start. The four affine equations place $X_1>X_2>X_3>X_0>u$, making $u$ the global odd minimum. This word-to-affine identification is elementary and is the paper step for this compressed fixture. [Quarter construction](../wave4/4d-redteam.md)

**LEAN_CHECKED.** For the four affine equations the exact displacement is
$$
(1+r+r^2+r^3)(v-X_0)=\frac{2r}{9}(1+r+r^2).
$$
Hence $0<3v+1-4u<2/3$. Two integer endpoints cannot satisfy this strip. The formal theorem assumes the affine quarter equations and the marked-minimum relation derived above for this word. [Theorem `quarter_endpoint_obstruction`](../../Collatz/Wave5/UnconditionalCircuits.lean)

**COMPUTATIONAL_EVIDENCE.** Both separate half-strips have integer witnesses for the same $u=4722369880686634642087$. The two comparison values $v=6296490500916007403515$ and $6296503500590460960763$ put $3v+1-4u$ on opposite sides of the strip. Both realize the pertinent eight circuits and 18-digit ternary residue at each endpoint. All witness valleys inside those two eight-circuit windows lie between the shared $u$ and $2^{77}$, below the ghost caps. Thus each one-sided coupled cap passes, while their conjunction fails. [Two half-strip ablations](../../scripts/wave5_5a.py)

**COMPUTATIONAL_EVIDENCE.** At the marked minimum the future rises are $3,2,2,\ldots$, with unit falls and 18 arriving gaps of two. A chain of $r$ exact circuits gives $3x+11\equiv0\pmod{2^{3r+2}}$ and $x\equiv1\pmod{3^{18}}$. Every exact chain through 18 circuits has an eligible lift satisfying the measured caps. At 19 circuits the least lift is 38,877,412,606,270,057,472,502,439, above $2^{84}$. In a split into 12 and 7 circuits, retaining either exact shape alone leaves a witness. The single integer 3,345,545,367,360,661,036,216,735 even passes both *rise-sum* lower requirements (26 and 14 versus 25 and 14), both residues, every measured endpoint cap and the shared-minimum comparison. This records exactly which synchronization excludes the fixture. All 270 signed $3n-1$ tests retain the actual integer paths of 5 and 17, checking two adjacent windows and their concatenation. [Exact witnesses and signed controls](../../scripts/wave5_5a.py)

**PAPER_CONDITIONAL.** Along upper convergents approaching $\log_2 3$, the same positive rational quarters have $r\to1, A,L\to\infty, C\to6$. Their marked minima tend to infinity. For fixed arriving depth and fixed future span at that minimum the prescribed words eventually stabilize. Their CRT class has a fixed positive representative that realizes the entire local shape, with increasing future valleys, below all the eventual measured caps. The past gap-two maps invert to larger integers when the prescribed residue holds. The distant-quarter strip continues to exclude simultaneous integrality at every size. Its phase separation grows with $k_0$. [Growing-width construction](../wave3/3d-redteam.md) · [CRT realization](../../Collatz/Wave4/Wave4RedTeam.lean)

**OPEN_OBSTRUCTION.** The strip exploits four repeated affine maps and one controlled edit. A universal obstruction for arbitrary rational words, or a fixed-depth criterion exposing all such ghosts at every phase, remains open.

## Verification

**LEAN_CHECKED.** `lake env lean Collatz/Wave5/UnconditionalCircuits.lean` exited successfully with zero warnings on Lean and Mathlib v4.36.0. The 28 end-of-file `#print axioms` commands cover every public theorem. Their dependency union is exactly `{propext, Classical.choice, Quot.sound}`. The source contains zero occurrences of `sorry`, `admit`, `axiom` or `native_decide` as tokens. The source checksum matched before and after the check. [Proof and audit](../../Collatz/Wave5/UnconditionalCircuits.lean)

**COMPUTATIONAL_EVIDENCE.** The final invocation used about 292 seconds of Lean CPU time and 16.7 GiB peak resident memory. Wall time was 696.73 seconds on the shared host, including a period of severe memory pressure. The measured runtime therefore exceeded a few minutes of wall time on this run.

**COMPUTATIONAL_EVIDENCE.** `python3 -B scripts/wave5_5a.py` replays the 33/34 reciprocal boundary, the exact three-rise witness, the terminal ternary blocks, both ghost ablations, all 270 signed controls and the rational Padé parameter inequalities. The script handles the enormous quarter words through compressed maps and rational log intervals. [Replay script](../../scripts/wave5_5a.py)

## Wave 6 priorities

1. **OPEN_OBSTRUCTION.** At $m=34$, close the $79{,}335$-denominator window by certifying a seventeenth large position, or by raising the descent floor from 4,718,592 to 4,992,905. Then extend the closed-arc budget to the first 33 circuits plus the terminal rise. These are distinct requirements for a 34-circuit exclusion.
2. **OPEN_OBSTRUCTION.** Formalize the specialized Padé row at $9-8=1$, $s=2$ in Lean. Its verification target is the explicit small-height or cofactor alternative in `tabulated_pair_bound`. This would remove the remaining external dependency from the unrestricted exponent and its 76-coefficient chain.
3. **OPEN_OBSTRUCTION.** Test compressed words with two independently placed swaps or unequal quarter lengths. Derive the attainable integer interval for their synchronized endpoint displacement and run both half-strip ablations against the signed controls. The equal-quarter calculation supplies the exact regression case.
