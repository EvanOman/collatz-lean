# Wave 3D · What survives the control maps and the cycle search

**Fixing both initial valuations still gives no finite joining horizon.** For every horizon and every lower bound on the seed, Lean produces a larger seed with exactly $v_2(n+1)=v_3(n)=3$ that avoids every smaller seed on both bounded clocks. Fixed-depth two-sided CRT also fails on positive rational cycles, even across all odd phases. At $(k,S)=(41,65)$ the least reduced denominator among all cycles is **29**. We also obtained strict natural-matrix interpretations for **ten** and **eight** of the eleven positive rewrite rules. None of these results decides the frozen conjecture. [Lean declarations](../../Collatz/Wave3/Wave3RedTeam.lean) · [Exact experiments](../../scripts/wave3_3d.py) · [Frozen statement](../../Collatz/Statement.lean)

## 1. Fixed targets, disjoint basins and the exponent race

Let $P_f(a)=\{n>0:\exists j\ge0,\ f^j(n)=a\}$. The census uses ordinary steps, including each intermediate even value. Two targets visited from the same start must be ordered along its deterministic orbit. If $a$ reaches $b$, then $P_f(a)\subseteq P_f(b)$. Two incomparable targets have disjoint predecessor sets even if they later merge. On a cycle, all phases have the same basin. Only under an incomparability hypothesis can one sum the masses of distinct targets without double counting. With $J$ incomparable targets one gets a bound of $1/J$ on their **average** lower density. This supplies no pointwise upper bound at a specified cycle or target.

Mazur's proof gives $c_a=3/(256 R\,3^m)$, with $m=132RC_*+1$ and a suitable nonperiodic predecessor $R$ chosen before the height cutoff. It gives no target-uniform rate for this choice. Nashida proves an upper bound $K B^{-c'}$ on the proportion avoiding $[1,B]$, with $c'$ about $3.5\cdot10^{-6}$. If $m_*$ is the **least bad start**, every ancestor of every phase it visits is bad and stays at least $m_*$. One can use $a=m_*$ when it is coprime to 3, or $a=3m_*+1$ for an odd multiple of 3. A least bad start is odd since any even bad start has a smaller bad successor. A cycle minimum by itself has no such implication for its ancestors. In the $5n+1$ control the cycle minimum is 13, yet $5\to26\to13$, certified by `five_control_smaller_ancestor`. [Mazur, Theorem 1.1 and (4.6)](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf) · [Nashida, exact Lean endpoint](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/976fffb160744c56f1f26912f7bd23d195fe02d2/CollatzND/Core/Explicit.lean)

Valbuena's Proposition 24 reports existence of the ordinary-map density and the stronger uniform bound with $c=3/(128 K_{\rm seed})>0$. The constant is choice-defined. Using that $\underline d(P(a))\ge c/a$, the comparison at $a\asymp m_*$ has lower-to-upper ratio of order $m_*^{c'-1}$, which tends to zero. These bounds are compatible with a least counterexample at arbitrarily large heights. With the reciprocal floor, a uniform tail exponent strictly greater than one would instead win for sufficiently large minima; one would still need verification up to the constants-dependent crossover. At exponent one, the constants decide the comparison. The actual mass at a bad target could be larger, and the actual tail could be smaller. Valbuena’s formalization is external to this module. A separate manuscript derives a count bound using averaged joint mixing. [Proposition 24 and its Lean record](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/basin-lean-claims.md) · [Uniform predecessor manuscript, v3](https://rstation.ai/problems/collatz/papers/10/v3)

There is a direct check on a proposed *two-sided* reciprocal law. For every odd $k\ge1$, put $b=2^k-1$ and $a=(3^k-1)/2$. Both are odd units modulo 3. The $k$ odd shortcut steps from $b$, followed by a halving, reach $a$. Lean proves $P(b)\subseteq P(a)$ on the ordinary map in `plus_climb_basin_inclusion`. Consequently a uniform lower bound $c/b$ would give $a\,\underline d(P(a))\ge c(3^k-1)/(2(2^k-1))\to\infty$. A single pointwise upper bound $C/a$ on **all** eligible targets would then be false. This family does not determine the density on a hypothetical high-minimum cycle.

### Counts on every target from 1 through 500

The program counts the inclusive prefix $1\le n\le X$. At $X=10^6$ the following entries are numerators over one million. Intervals on the $5n+1$ column allow for future visits after a first exit above $2^{80}$. For $3n\pm1$ every trajectory in the census closed, making its counts exact for unlimited time.

| Target | $3n+1$ | $3n-1$ | $5n+1$ |
|---:|---:|---:|---:|
| 1 | 1,000,000 | 327,679 | 4,324–991,002 |
| 5 | 937,711 | 323,351 | 18 |
| 7 | 190,546 | 323,351 | 4,265–986,678 |
| 11 | 443,738 | 133,172 | 452–986,678 |
| 13 | 474,695 | 128,726 | 7,327–994,005 |
| 17 | 459,496 | 348,970 | 1,671–988,349 |
| 19 | 178,369 | 197,019 | 841–987,519 |
| 23 | 434,193 | 45,680 | 8,185–986,678 |
| 25 | 33,650 | 348,970 | 16 |
| 97 | 28,316 | 49,976 | 453–987,131 |
| 251 | 341,921 | 20,907 | 1,711–986,678 |
| 499 | 18,715 | 2,735 | 1,510–986,678 |
| 500 | 24,429 | 77,887 | 11 |

| $X$ | Minus basin of 1 | Minus basin of 5 | Minus basin of 17 | Unresolved $5n+1$ starts |
|---:|---:|---:|---:|---:|
| 6 | 5 | 1 | 0 | 0 |
| 1,000 | 349 | 306 | 345 | 833 |
| 10,000 | 3,244 | 3,213 | 3,543 | 9,274 |
| 100,000 | 33,030 | 32,104 | 34,866 | 96,968 |
| 1,000,000 | 327,679 | 323,351 | 348,970 | 986,678 |

The signed counts exhaust each listed prefix. Checking the sixteen starts below 17 shows that none visits 17, and all four starts below 5 enter the root cycle. Thus the orbit minimum of any start in each of these three basins is exactly 1, 5 or 17, respectively. On the million-start census the fixed-barrier tail is exactly 672,321 for integer barriers 1 through 4, 348,970 for barriers 5 through 16, and zero from 17 onward. A small tail at large barriers can coexist with a large exceptional fraction for reaching 1. The known three cycles need not exhaust the infinite domain for any argument here. For $5n+1$, the lower count includes every witnessed hit, even on a trajectory that later exits. The upper count adds unresolved trajectories that have not already hit the target. If $5\mid a$, only even inputs can lead into $a$ or its doubling predecessors. Its exact basin is $\{2^j a:j\ge0\}$, and its count is the bit length of $\lfloor X/a\rfloor$. At $X=6$ even the $5n+1$ result is exact for all 500 targets. A second uncached direct traversal reproduced all 500 pairs of endpoints on four smaller runs with varied ceilings.

For eligible odd targets in $[256,500]$, the observed range of $a\#P(a)/10^6$ is **0.543095–176.593854** for the plus map and **0.410256–35.677866** for the minus map. A large plus target can inherit mass from much smaller starts. For example 251 attracts 341,921 starts in the prefix. Restricting the same band to targets with no smaller predecessor leaves 24 plus targets and 25 minus targets. Their scaled minimum, median and maximum are 0.543095, 1.8141985, 12.966037 and 0.410256, 2.994778, 9.525057 respectively. The first-hit test for this restriction is exact because every smaller starting orbit closed. Empirical shares do not establish a limiting density or the scaling of an unknown bad component.

<details>
<summary>All 500 target counts at X = 1,000,000</summary>

Each entry counts starts from 1 through 1,000,000. A range gives inclusive bounds.

| Target | 3n+1 | 3n−1 | 5n+1 |
|---:|---:|---:|---:|
| 1 | 1,000,000 | 327,679 | 4,324–991,002 |
| 2 | 1,000,000 | 327,679 | 4,324–991,002 |
| 3 | 19 | 19 | 4,324–991,002 |
| 4 | 1,000,000 | 327,677 | 4,324–991,002 |
| 5 | 937,711 | 323,351 | 18 |
| 6 | 18 | 18 | 4,324–991,002 |
| 7 | 190,546 | 323,351 | 4,265–986,678 |
| 8 | 999,997 | 327,676 | 4,324–991,002 |
| 9 | 17 | 17 | 5,553–986,678 |
| 10 | 937,710 | 323,351 | 17 |
| 11 | 443,738 | 133,172 | 452–986,678 |
| 12 | 17 | 17 | 1,245–987,923 |
| 13 | 474,695 | 128,726 | 7,327–994,005 |
| 14 | 190,545 | 323,351 | 4,264–986,678 |
| 15 | 17 | 17 | 17 |
| 16 | 999,996 | 327,656 | 4,324–991,002 |
| 17 | 459,496 | 348,970 | 1,671–988,349 |
| 18 | 16 | 16 | 5,552–986,678 |
| 19 | 178,369 | 197,019 | 841–987,519 |
| 20 | 937,690 | 323,351 | 16 |
| 21 | 16 | 16 | 684–986,678 |
| 22 | 443,737 | 133,171 | 451–986,678 |
| 23 | 434,193 | 45,680 | 8,185–986,678 |
| 24 | 16 | 16 | 1,244–987,922 |
| 25 | 33,650 | 348,970 | 16 |
| 26 | 474,694 | 128,725 | 7,327–994,005 |
| 27 | 16 | 16 | 1,671–988,349 |
| 28 | 190,544 | 267,025 | 4,263–986,678 |
| 29 | 237,713 | 17,856 | 8,722–986,678 |
| 30 | 16 | 16 | 16 |
| 31 | 93,325 | 32,882 | 4,644–986,678 |
| 32 | 62,284 | 327,655 | 3,072–989,750 |
| 33 | 15 | 15 | 7,327–994,005 |
| 34 | 459,495 | 348,970 | 1,671–988,349 |
| 35 | 450,940 | 113,868 | 15 |
| 36 | 15 | 15 | 5,551–986,678 |
| 37 | 175,072 | 348,970 | 2,977–986,678 |
| 38 | 178,368 | 197,018 | 840–987,518 |
| 39 | 15 | 15 | 7,146–986,678 |
| 40 | 937,689 | 56,321 | 15 |
| 41 | 57,647 | 348,970 | 3,431–986,678 |
| 42 | 15 | 15 | 683–986,678 |
| 43 | 68,810 | 188,974 | 1,671–988,349 |
| 44 | 253,190 | 133,170 | 450–986,678 |
| 45 | 15 | 15 | 15 |
| 46 | 434,192 | 45,679 | 8,184–986,678 |
| 47 | 187,847 | 26,871 | 1,654–986,678 |
| 48 | 15 | 15 | 1,243–987,921 |
| 49 | 138,786 | 175,628 | 8,022–986,678 |
| 50 | 33,649 | 348,970 | 15 |
| 51 | 15 | 15 | 727–987,405 |
| 52 | 474,693 | 128,707 | 7,327–994,005 |
| 53 | 456,527 | 87,027 | 3,342–986,678 |
| 54 | 15 | 15 | 1,671–988,349 |
| 55 | 54,861 | 348,970 | 15 |
| 56 | 190,526 | 267,024 | 4,262–986,678 |
| 57 | 15 | 15 | 2,855–986,678 |
| 58 | 237,712 | 17,855 | 8,721–986,678 |
| 59 | 75,919 | 101,355 | 2,868–986,678 |
| 60 | 15 | 15 | 15 |
| 61 | 412,318 | 348,970 | 1,985–986,678 |
| 62 | 93,324 | 32,881 | 4,643–986,678 |
| 63 | 14 | 14 | 624–986,678 |
| 64 | 62,283 | 194,482 | 3,071–989,749 |
| 65 | 136,525 | 19,351 | 14 |
| 66 | 14 | 14 | 7,327–994,005 |
| 67 | 97,246 | 42,562 | 557–986,678 |
| 68 | 15,756 | 348,970 | 1,671–988,349 |
| 69 | 14 | 14 | 2,272–986,678 |
| 70 | 450,939 | 113,867 | 14 |
| 71 | 196,281 | 81,467 | 1,721–986,678 |
| 72 | 14 | 14 | 1,285–986,678 |
| 73 | 45,524 | 181,481 | 9,506–986,678 |
| 74 | 175,071 | 348,970 | 2,976–986,678 |
| 75 | 14 | 14 | 14 |
| 76 | 178,367 | 68,291 | 839–987,517 |
| 77 | 53,409 | 76,467 | 11,762–986,678 |
| 78 | 14 | 14 | 7,145–986,678 |
| 79 | 6,776 | 97,993 | 1,026–986,678 |
| 80 | 462,993 | 56,320 | 14 |
| 81 | 14 | 14 | 946–986,678 |
| 82 | 57,646 | 348,970 | 3,430–986,678 |
| 83 | 68,271 | 9,502 | 7,327–994,005 |
| 84 | 14 | 14 | 682–986,678 |
| 85 | 23,737 | 17,190 | 14 |
| 86 | 68,809 | 188,973 | 1,671–988,349 |
| 87 | 14 | 14 | 2,309–986,678 |
| 88 | 253,189 | 133,152 | 449–986,678 |
| 89 | 95,049 | 44,672 | 2,005–986,678 |
| 90 | 14 | 14 | 14 |
| 91 | 284,504 | 348,970 | 1,075–986,678 |
| 92 | 434,174 | 45,678 | 2,630–986,678 |
| 93 | 14 | 14 | 3,207–986,678 |
| 94 | 187,846 | 26,870 | 1,653–986,678 |
| 95 | 53,255 | 32,757 | 14 |
| 96 | 14 | 14 | 1,242–987,920 |
| 97 | 28,316 | 49,976 | 453–987,131 |
| 98 | 138,785 | 175,627 | 8,021–986,678 |
| 99 | 14 | 14 | 1,517–986,678 |
| 100 | 33,648 | 54,888 | 14 |
| 101 | 142,422 | 17,500 | 5,606–986,678 |
| 102 | 14 | 14 | 726–987,404 |
| 103 | 305,731 | 59,270 | 4,611–986,678 |
| 104 | 15,196 | 128,706 | 7,327–994,005 |
| 105 | 14 | 14 | 14 |
| 106 | 456,526 | 87,026 | 3,341–986,678 |
| 107 | 201,185 | 28,276 | 471–986,678 |
| 108 | 14 | 14 | 1,671–988,349 |
| 109 | 49,253 | 188,191 | 2,816–986,678 |
| 110 | 54,860 | 348,970 | 14 |
| 111 | 14 | 14 | 960–986,678 |
| 112 | 190,525 | 70,004 | 3,809–986,678 |
| 113 | 20,083 | 35,860 | 3,207–986,678 |
| 114 | 14 | 14 | 2,854–986,678 |
| 115 | 6,850 | 169,080 | 14 |
| 116 | 59,342 | 17,854 | 8,720–986,678 |
| 117 | 14 | 14 | 2,114–986,678 |
| 118 | 75,918 | 101,354 | 2,867–986,678 |
| 119 | 40,527 | 19,251 | 8,141–986,678 |
| 120 | 14 | 14 | 14 |
| 121 | 205,523 | 14,668 | 321–986,678 |
| 122 | 412,317 | 348,970 | 1,984–986,678 |
| 123 | 13 | 13 | 11,400–986,678 |
| 124 | 93,323 | 32,864 | 4,642–986,678 |
| 125 | 92,702 | 77,889 | 13 |
| 126 | 13 | 13 | 623–986,678 |
| 127 | 29,144 | 29,340 | 2,145–986,678 |
| 128 | 62,266 | 194,481 | 3,070–989,748 |
| 129 | 13 | 13 | 5,270–986,678 |
| 130 | 136,524 | 19,350 | 13 |
| 131 | 22,166 | 85,024 | 649–986,678 |
| 132 | 13 | 13 | 2,713–989,391 |
| 133 | 10,001 | 49,974 | 5,485–986,678 |
| 134 | 97,245 | 42,561 | 556–986,678 |
| 135 | 13 | 13 | 13 |
| 136 | 15,755 | 348,970 | 1,671–988,349 |
| 137 | 300,923 | 4,682 | 1,241–987,919 |
| 138 | 13 | 13 | 2,271–986,678 |
| 139 | 11,177 | 13,023 | 2,124–986,678 |
| 140 | 16,745 | 113,866 | 13 |
| 141 | 13 | 13 | 785–986,678 |
| 142 | 196,280 | 81,466 | 1,720–986,678 |
| 143 | 73,726 | 25,226 | 3,207–986,678 |
| 144 | 13 | 13 | 1,284–986,678 |
| 145 | 36,172 | 54,329 | 13 |
| 146 | 45,523 | 181,480 | 9,505–986,678 |
| 147 | 13 | 13 | 754–986,678 |
| 148 | 175,070 | 34,918 | 2,975–986,678 |
| 149 | 10,704 | 55,631 | 8,523–986,678 |
| 150 | 13 | 13 | 13 |
| 151 | 19,696 | 31,496 | 12,323–986,678 |
| 152 | 144,716 | 68,290 | 821–987,499 |
| 153 | 13 | 13 | 2,787–986,678 |
| 154 | 53,408 | 76,466 | 11,761–986,678 |
| 155 | 316,058 | 7,166 | 13 |
| 156 | 13 | 13 | 7,144–986,678 |
| 157 | 62,562 | 28,211 | 1,802–986,678 |
| 158 | 6,775 | 97,992 | 1,025–986,678 |
| 159 | 13 | 13 | 2,223–986,678 |
| 160 | 462,992 | 56,303 | 13 |
| 161 | 203,803 | 35,934 | 129–986,678 |
| 162 | 13 | 13 | 945–986,678 |
| 163 | 11,153 | 192,790 | 441–987,119 |
| 164 | 57,629 | 348,970 | 3,429–986,678 |
| 165 | 13 | 13 | 13 |
| 166 | 68,270 | 9,501 | 7,327–994,005 |
| 167 | 338,971 | 65,513 | 3,928–986,678 |
| 168 | 13 | 13 | 681–986,678 |
| 169 | 21,723 | 45,098 | 416–986,678 |
| 170 | 23,736 | 17,189 | 13 |
| 171 | 13 | 13 | 220–986,678 |
| 172 | 68,808 | 171,116 | 1,309–987,987 |
| 173 | 65,369 | 13,889 | 2,607–986,678 |
| 174 | 13 | 13 | 2,308–986,678 |
| 175 | 318,174 | 77,399 | 13 |
| 176 | 15,475 | 133,151 | 448–986,678 |
| 177 | 13 | 13 | 3,895–986,678 |
| 178 | 95,048 | 44,671 | 2,004–986,678 |
| 179 | 42,369 | 38,779 | 3,488–986,678 |
| 180 | 13 | 13 | 13 |
| 181 | 12,632 | 21,975 | 328–987,006 |
| 182 | 284,503 | 348,970 | 1,074–986,678 |
| 183 | 13 | 13 | 9,680–986,678 |
| 184 | 434,173 | 12,795 | 2,629–986,678 |
| 185 | 8,868 | 11,385 | 13 |
| 186 | 13 | 13 | 3,206–986,678 |
| 187 | 4,107 | 83,128 | 2,048–986,678 |
| 188 | 94,520 | 26,869 | 1,652–986,678 |
| 189 | 13 | 13 | 12,751–986,678 |
| 190 | 53,254 | 32,756 | 13 |
| 191 | 32,418 | 4,988 | 1,332–986,678 |
| 192 | 13 | 13 | 400–987,078 |
| 193 | 17,018 | 9,770 | 12,044–986,678 |
| 194 | 28,315 | 49,975 | 452–987,130 |
| 195 | 13 | 13 | 13 |
| 196 | 138,784 | 175,611 | 8,020–986,678 |
| 197 | 34,085 | 12,593 | 163–986,678 |
| 198 | 13 | 13 | 1,516–986,678 |
| 199 | 24,740 | 52,609 | 3,801–986,678 |
| 200 | 33,632 | 54,887 | 13 |
| 201 | 13 | 13 | 746–986,678 |
| 202 | 142,421 | 17,499 | 5,605–986,678 |
| 203 | 13,804 | 24,027 | 1,973–986,678 |
| 204 | 13 | 13 | 725–987,403 |
| 205 | 45,341 | 91,188 | 13 |
| 206 | 305,730 | 59,269 | 4,610–986,678 |
| 207 | 13 | 13 | 802–986,678 |
| 208 | 15,195 | 14,837 | 7,327–994,005 |
| 209 | 39,178 | 2,730 | 4,086–986,678 |
| 210 | 13 | 13 | 13 |
| 211 | 26,827 | 9,047 | 422–987,100 |
| 212 | 5,585 | 87,025 | 2,656–986,678 |
| 213 | 13 | 13 | 796–986,678 |
| 214 | 201,184 | 28,275 | 470–986,678 |
| 215 | 76,166 | 31,808 | 13 |
| 216 | 13 | 13 | 1,671–988,349 |
| 217 | 8,654 | 55,962 | 415–986,678 |
| 218 | 49,252 | 188,190 | 2,815–986,678 |
| 219 | 13 | 13 | 552–987,230 |
| 220 | 54,859 | 5,265 | 13 |
| 221 | 11,661 | 16,044 | 1,793–986,678 |
| 222 | 13 | 13 | 959–986,678 |
| 223 | 3,616 | 64,154 | 2,704–986,678 |
| 224 | 15,452 | 70,003 | 3,808–986,678 |
| 225 | 13 | 13 | 13 |
| 226 | 20,082 | 35,859 | 3,206–986,678 |
| 227 | 36,022 | 11,265 | 1,677–986,678 |
| 228 | 13 | 13 | 2,853–986,678 |
| 229 | 18,188 | 17,291 | 9,951–986,678 |
| 230 | 6,849 | 169,079 | 13 |
| 231 | 13 | 13 | 848–986,678 |
| 232 | 59,341 | 17,838 | 534–986,678 |
| 233 | 317,456 | 78,247 | 3,851–986,678 |
| 234 | 13 | 13 | 2,113–986,678 |
| 235 | 16,240 | 31,169 | 13 |
| 236 | 75,902 | 101,353 | 2,866–986,678 |
| 237 | 13 | 13 | 1,153–986,678 |
| 238 | 40,526 | 19,250 | 8,140–986,678 |
| 239 | 21,062 | 27,169 | 1,460–986,678 |
| 240 | 13 | 13 | 13 |
| 241 | 2,472 | 41,684 | 388–986,678 |
| 242 | 205,522 | 14,667 | 320–986,678 |
| 243 | 13 | 13 | 665–987,343 |
| 244 | 412,316 | 197,309 | 1,983–986,678 |
| 245 | 20,137 | 15,863 | 12 |
| 246 | 12 | 12 | 11,399–986,678 |
| 247 | 11,749 | 8,006 | 538–986,678 |
| 248 | 35,675 | 32,863 | 4,641–986,678 |
| 249 | 12 | 12 | 4,786–986,678 |
| 250 | 92,701 | 77,888 | 12 |
| 251 | 341,921 | 20,907 | 1,711–986,678 |
| 252 | 12 | 12 | 606–986,678 |
| 253 | 45,265 | 47,294 | 5,839–986,678 |
| 254 | 29,143 | 29,339 | 2,144–986,678 |
| 255 | 12 | 12 | 12 |
| 256 | 62,265 | 5,506 | 3,069–989,747 |
| 257 | 14,931 | 22,690 | 526–986,678 |
| 258 | 12 | 12 | 5,269–986,678 |
| 259 | 6,130 | 28,527 | 856–986,678 |
| 260 | 67,713 | 19,349 | 12 |
| 261 | 12 | 12 | 102–986,678 |
| 262 | 22,165 | 85,023 | 648–986,678 |
| 263 | 327,999 | 2,943 | 1,157–987,835 |
| 264 | 12 | 12 | 2,712–989,390 |
| 265 | 20,096 | 6,070 | 12 |
| 266 | 10,000 | 49,973 | 5,484–986,678 |
| 267 | 12 | 12 | 3,868–986,678 |
| 268 | 97,244 | 42,545 | 555–986,678 |
| 269 | 44,612 | 9,474 | 715–987,393 |
| 270 | 12 | 12 | 12 |
| 271 | 39,184 | 23,176 | 213–986,678 |
| 272 | 15,739 | 348,970 | 72–986,750 |
| 273 | 12 | 12 | 2,975–986,678 |
| 274 | 300,922 | 4,681 | 1,240–987,918 |
| 275 | 7,887 | 56,591 | 12 |
| 276 | 12 | 12 | 2,270–986,678 |
| 277 | 4,552 | 61,415 | 4,046–986,678 |
| 278 | 11,176 | 13,022 | 2,123–986,678 |
| 279 | 12 | 12 | 3,550–986,678 |
| 280 | 16,744 | 86,994 | 12 |
| 281 | 26,309 | 33,897 | 382–986,678 |
| 282 | 12 | 12 | 784–986,678 |
| 283 | 344,020 | 3,556 | 3,524–986,678 |
| 284 | 8,432 | 81,465 | 1,719–986,678 |
| 285 | 12 | 12 | 12 |
| 286 | 73,725 | 25,225 | 3,206–986,678 |
| 287 | 34,169 | 28,441 | 945–986,678 |
| 288 | 12 | 12 | 1,283–986,678 |
| 289 | 6,634 | 18,258 | 2,953–986,678 |
| 290 | 36,171 | 54,328 | 12 |
| 291 | 12 | 12 | 899–986,678 |
| 292 | 45,522 | 5,851 | 782–986,678 |
| 293 | 4,866 | 11,748 | 2,335–986,678 |
| 294 | 12 | 12 | 753–986,678 |
| 295 | 1,841 | 14,789 | 12 |
| 296 | 36,283 | 34,917 | 2,974–986,678 |
| 297 | 12 | 12 | 569–986,678 |
| 298 | 10,703 | 55,630 | 8,522–986,678 |
| 299 | 36,065 | 17,274 | 1,855–986,678 |
| 300 | 12 | 12 | 12 |
| 301 | 7,718 | 7,237 | 191–986,678 |
| 302 | 19,695 | 31,495 | 12,322–986,678 |
| 303 | 12 | 12 | 607–986,678 |
| 304 | 144,715 | 68,274 | 820–987,498 |
| 305 | 17,354 | 5,561 | 12 |
| 306 | 12 | 12 | 2,786–986,678 |
| 307 | 25,559 | 92,028 | 350–987,028 |
| 308 | 53,392 | 76,465 | 11,760–986,678 |
| 309 | 12 | 12 | 624–986,678 |
| 310 | 316,057 | 7,165 | 12 |
| 311 | 3,632 | 65,972 | 517–986,678 |
| 312 | 12 | 12 | 2,499–986,678 |
| 313 | 5,467 | 26,089 | 600–986,678 |
| 314 | 62,561 | 28,210 | 1,801–986,678 |
| 315 | 12 | 12 | 12 |
| 316 | 6,774 | 10,964 | 1,024–986,678 |
| 317 | 32,965 | 19,079 | 1,722–986,678 |
| 318 | 12 | 12 | 2,222–986,678 |
| 319 | 363,168 | 25,601 | 1,332–986,678 |
| 320 | 6,464 | 56,302 | 12 |
| 321 | 12 | 12 | 668–986,678 |
| 322 | 203,802 | 35,933 | 128–986,678 |
| 323 | 77,654 | 9,811 | 5,524–986,678 |
| 324 | 12 | 12 | 944–986,678 |
| 325 | 409,093 | 57,760 | 12 |
| 326 | 11,152 | 192,789 | 440–987,118 |
| 327 | 12 | 12 | 4,343–986,678 |
| 328 | 57,628 | 3,047 | 3,428–986,678 |
| 329 | 10,225 | 37,229 | 1,404–988,082 |
| 330 | 12 | 12 | 12 |
| 331 | 6,595 | 22,384 | 296–986,678 |
| 332 | 13,408 | 9,500 | 724–987,402 |
| 333 | 12 | 12 | 10,224–986,678 |
| 334 | 338,970 | 65,512 | 3,927–986,678 |
| 335 | 11,292 | 17,896 | 12 |
| 336 | 12 | 12 | 680–986,678 |
| 337 | 40,019 | 4,422 | 783–986,678 |
| 338 | 21,722 | 45,097 | 415–986,678 |
| 339 | 12 | 12 | 784–986,678 |
| 340 | 23,735 | 17,173 | 12 |
| 341 | 37,911 | 21,030 | 378–986,678 |
| 342 | 12 | 12 | 219–986,678 |
| 343 | 14,401 | 20,307 | 1,781–988,459 |
| 344 | 68,792 | 171,115 | 1,308–987,986 |
| 345 | 12 | 12 | 12 |
| 346 | 65,368 | 13,888 | 2,606–986,678 |
| 347 | 2,894 | 4,730 | 299–986,678 |
| 348 | 12 | 12 | 2,307–986,678 |
| 349 | 3,858 | 88,646 | 3,628–986,678 |
| 350 | 318,173 | 77,398 | 12 |
| 351 | 12 | 12 | 1,563–986,678 |
| 352 | 15,474 | 31,795 | 432–986,678 |
| 353 | 17,881 | 1,531 | 1,218–986,678 |
| 354 | 12 | 12 | 3,894–986,678 |
| 355 | 5,804 | 3,838 | 12 |
| 356 | 19,128 | 44,670 | 2,003–986,678 |
| 357 | 12 | 12 | 2,182–986,678 |
| 358 | 42,368 | 38,778 | 3,487–986,678 |
| 359 | 23,682 | 8,342 | 1,030–986,678 |
| 360 | 12 | 12 | 12 |
| 361 | 35,917 | 43,036 | 237–986,678 |
| 362 | 12,631 | 21,974 | 327–987,005 |
| 363 | 12 | 12 | 1,292–986,678 |
| 364 | 284,502 | 5,724 | 1,073–986,678 |
| 365 | 14,582 | 64,108 | 12 |
| 366 | 12 | 12 | 9,679–986,678 |
| 367 | 7,441 | 55,870 | 658–986,678 |
| 368 | 21,854 | 12,794 | 2,628–986,678 |
| 369 | 12 | 12 | 310–986,678 |
| 370 | 8,867 | 11,384 | 12 |
| 371 | 26,476 | 5,073 | 264–986,678 |
| 372 | 12 | 12 | 228–986,678 |
| 373 | 14,289 | 17,958 | 8,801–986,678 |
| 374 | 4,106 | 83,127 | 2,047–986,678 |
| 375 | 12 | 12 | 12 |
| 376 | 94,519 | 26,854 | 1,651–986,678 |
| 377 | 342,873 | 10,572 | 959–986,678 |
| 378 | 12 | 12 | 12,750–986,678 |
| 379 | 21,686 | 48,238 | 1,031–986,678 |
| 380 | 53,239 | 32,755 | 12 |
| 381 | 12 | 12 | 345–986,678 |
| 382 | 32,417 | 4,987 | 1,331–986,678 |
| 383 | 6,718 | 25,983 | 3,033–986,678 |
| 384 | 12 | 12 | 399–987,077 |
| 385 | 2,287 | 33,846 | 12 |
| 386 | 17,017 | 9,769 | 12,043–986,678 |
| 387 | 12 | 12 | 242–986,678 |
| 388 | 28,314 | 30,623 | 451–987,129 |
| 389 | 16,667 | 3,373 | 1,008–986,678 |
| 390 | 12 | 12 | 12 |
| 391 | 4,187 | 10,612 | 1,004–986,678 |
| 392 | 2,258 | 175,610 | 873–986,678 |
| 393 | 12 | 12 | 2,240–986,678 |
| 394 | 34,084 | 12,592 | 162–986,678 |
| 395 | 329,276 | 33,541 | 12 |
| 396 | 12 | 12 | 1,515–986,678 |
| 397 | 7,438 | 7,365 | 265–986,943 |
| 398 | 24,739 | 52,608 | 3,800–986,678 |
| 399 | 12 | 12 | 1,396–986,678 |
| 400 | 33,631 | 12,324 | 12 |
| 401 | 3,204 | 15,192 | 692–986,678 |
| 402 | 12 | 12 | 745–986,678 |
| 403 | 1,796 | 12,908 | 507–986,678 |
| 404 | 45,174 | 17,498 | 5,604–986,678 |
| 405 | 12 | 12 | 12 |
| 406 | 13,803 | 24,026 | 1,972–986,678 |
| 407 | 47,076 | 1,008 | 10,541–986,678 |
| 408 | 12 | 12 | 724–987,402 |
| 409 | 19,561 | 4,406 | 4,416–986,678 |
| 410 | 45,340 | 91,187 | 12 |
| 411 | 12 | 12 | 92–986,678 |
| 412 | 305,729 | 59,254 | 1,178–986,678 |
| 413 | 9,182 | 8,381 | 195–986,678 |
| 414 | 12 | 12 | 801–986,678 |
| 415 | 14,092 | 65,380 | 12 |
| 416 | 15,180 | 14,836 | 7,327–994,005 |
| 417 | 12 | 12 | 343–987,021 |
| 418 | 39,177 | 2,729 | 4,085–986,678 |
| 419 | 6,638 | 21,627 | 479–986,678 |
| 420 | 12 | 12 | 12 |
| 421 | 2,719 | 43,702 | 433–986,678 |
| 422 | 26,826 | 9,046 | 421–987,099 |
| 423 | 12 | 12 | 590–986,678 |
| 424 | 5,584 | 5,557 | 2,655–986,678 |
| 425 | 359,822 | 3,033 | 12 |
| 426 | 12 | 12 | 795–986,678 |
| 427 | 26,426 | 26,621 | 3,833–986,678 |
| 428 | 4,902 | 28,274 | 469–986,678 |
| 429 | 12 | 12 | 1,870–988,548 |
| 430 | 76,165 | 31,807 | 12 |
| 431 | 34,835 | 8,307 | 484–986,678 |
| 432 | 12 | 12 | 280–986,958 |
| 433 | 407,838 | 20,377 | 2,938–986,678 |
| 434 | 8,653 | 55,961 | 414–986,678 |
| 435 | 12 | 12 | 12 |
| 436 | 49,251 | 6,708 | 2,814–986,678 |
| 437 | 6,726 | 7,014 | 1,224–986,678 |
| 438 | 12 | 12 | 551–987,229 |
| 439 | 2,869 | 35,835 | 1,665–986,678 |
| 440 | 9,334 | 5,264 | 12 |
| 441 | 12 | 12 | 123–986,678 |
| 442 | 11,660 | 16,043 | 1,792–986,678 |
| 443 | 15,413 | 3,646 | 3,954–986,678 |
| 444 | 12 | 12 | 958–986,678 |
| 445 | 330,653 | 7,361 | 12 |
| 446 | 3,615 | 64,153 | 2,703–986,678 |
| 447 | 12 | 12 | 997–986,678 |
| 448 | 15,451 | 69,988 | 3,807–986,678 |
| 449 | 38,656 | 9,398 | 1,130–986,678 |
| 450 | 12 | 12 | 12 |
| 451 | 5,045 | 8,762 | 706–986,678 |
| 452 | 20,067 | 35,858 | 3,190–986,678 |
| 453 | 12 | 12 | 1,143–987,821 |
| 454 | 36,021 | 11,264 | 1,676–986,678 |
| 455 | 10,176 | 3,981 | 12 |
| 456 | 12 | 12 | 2,852–986,678 |
| 457 | 2,244 | 7,609 | 1,025–987,703 |
| 458 | 18,187 | 17,290 | 9,950–986,678 |
| 459 | 12 | 12 | 783–986,678 |
| 460 | 6,848 | 92,611 | 12 |
| 461 | 29,629 | 1,540 | 145–986,678 |
| 462 | 12 | 12 | 847–986,678 |
| 463 | 5,621 | 3,503 | 95–986,773 |
| 464 | 5,931 | 17,837 | 533–986,678 |
| 465 | 12 | 12 | 12 |
| 466 | 317,455 | 78,246 | 3,850–986,678 |
| 467 | 8,392 | 76,398 | 726–986,678 |
| 468 | 12 | 12 | 2,112–986,678 |
| 469 | 13,209 | 26,741 | 2,861–986,678 |
| 470 | 16,239 | 31,168 | 12 |
| 471 | 12 | 12 | 346–986,678 |
| 472 | 75,901 | 3,359 | 1,211–986,678 |
| 473 | 3,306 | 44,496 | 15,390–986,678 |
| 474 | 12 | 12 | 1,152–986,678 |
| 475 | 3,376 | 24,990 | 12 |
| 476 | 33,749 | 19,249 | 8,139–986,678 |
| 477 | 12 | 12 | 5,474–986,678 |
| 478 | 21,061 | 27,168 | 1,459–986,678 |
| 479 | 366,220 | 2,648 | 3,250–986,678 |
| 480 | 12 | 12 | 12 |
| 481 | 33,206 | 11,069 | 734–986,678 |
| 482 | 2,471 | 41,683 | 387–986,678 |
| 483 | 12 | 12 | 12,182–986,678 |
| 484 | 205,521 | 14,652 | 319–986,678 |
| 485 | 78,499 | 6,857 | 12 |
| 486 | 12 | 12 | 664–987,342 |
| 487 | 10,227 | 63,586 | 6,590–986,678 |
| 488 | 412,301 | 197,308 | 1,982–986,678 |
| 489 | 11 | 11 | 1,113–986,678 |
| 490 | 20,136 | 15,862 | 11 |
| 491 | 5,664 | 10,567 | 192–986,870 |
| 492 | 11 | 11 | 3,376–986,678 |
| 493 | 2,732 | 49,228 | 331–986,678 |
| 494 | 11,748 | 8,005 | 537–986,678 |
| 495 | 11 | 11 | 11 |
| 496 | 35,674 | 23,360 | 4,640–986,678 |
| 497 | 13,565 | 3,027 | 429–986,678 |
| 498 | 11 | 11 | 4,785–986,678 |
| 499 | 18,715 | 2,735 | 1,510–986,678 |
| 500 | 24,429 | 77,887 | 11 |

</details>

### What Lean proves for the signed control

- `minus_three_disjoint` and `minus_invariant` certify three pairwise disjoint, completely invariant subsets of the positive integers. The checked ordinary return periods used are 2, 5 and 18. `minus_count_budget` bounds their summed counts by $X$ at every cutoff.
- `minus_ladder_mem` proves $2^j a\in P_-(a)$. This geometric progression has zero natural density. `minus_branching_count` gives a stronger unconditional count for every positive odd unit $a$. At every depth $d$ there are at least $2^d$ distinct odd unit ancestors no larger than $22^d a$. Among the powers $2^1,\ldots,2^6$, at least two give distinct odd units $(2^e a+1)/3$ by inspection modulo nine. Distinct odd parents have disjoint sets of such children because the odd part of $3x-1$ recovers the parent. This is a power-law count, with exponent $\log_{22}2$.
- `minus_basin_meets_progression` proves that every $r+2^h3^b\mathbb N$, including an arbitrarily late tail, meets **each** eligible basin. Powers of two generate the units modulo $3^{b+1}$, so a single odd inverse step after doublings can realize any ternary class. Induction on $h$ fixes the initial binary digits. The disjointness theorem then yields `minus_no_residue_certificate`. No binary–ternary residue class can be contained in one of these three basins. More generally, Monks explicitly notes sufficiency of every nonconstant arithmetic progression on negative integers. Negation transfers that result to the positive minus map, where any such progression must meet all three components. [Monks, p. 2](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf#page=2)
- `minus_density_gap` turns eventual lower fractions $\delta_5,\delta_{17}$ into the eventual upper fraction $1-\delta_5-\delta_{17}$ for the root. **The analytic lower-density input is external.** El Jaouhari's 71-module signed port proves positivity for every positive target prime to 3. Its map, iterate and positivity condition match ours. Its strict-cutoff count is bounded by our inclusive count. Combining its endpoint with the local counting inequality gives a strict upper-density gap. This file does not give a standalone positive numerical $\delta_5$ or $\delta_{17}$. The external source uses Lean 4.30.0-rc2 and packages outside the requested imports. Its theorem was inspected, not replayed here. [Signed map](https://github.com/neljaouh/ConjectureA/blob/afe7f873d648e6f69e073526684279af4c93831f/ThreeXMinusOne/Map.lean) · [Counting convention](https://github.com/neljaouh/ConjectureA/blob/afe7f873d648e6f69e073526684279af4c93831f/ThreeXMinusOne/Count.lean) · [Signed density theorem](https://github.com/neljaouh/ConjectureA/blob/afe7f873d648e6f69e073526684279af4c93831f/ThreeXMinusOne/PositiveDensity.lean)

## 2. Two-sided CRT and the active cycle search

A shortcut word of length $S$ with $k>0$ odd letters acts by $x\mapsto(3^k x+N)/2^S$. Its positive periodic point has reduced denominator $d=D/\gcd(D,N)$ with $D=2^S-3^k>0$. Genuine parity is checked along the orbit. At an odd phase, $t$ future gaps with sum $s$ and $h$ past gaps specify a residue modulo $M=2^{s+1}3^h$. The interval used below is the common hull of the odd phases. Each phase is allowed its own integer representative, as in the single-phase CRT test.

**A kernel-checked family for arbitrary fixed depth.** For any modulus ceiling $M_0$, let $j=2M_0+2$, $A=2^j,B=3^j,C=8^j$, and use the shortcut word $1^j(100)^j$. Put
$$
 q=5(AC-B^2),\qquad p=A(C-B)+5B(B-A),\qquad y=B(C-B)+5C(B-A).
$$
Lean checks a trace from $p/q$ to $y/q$ and back, $0<p<q$, and $\gcd(q,6)=1$. Both endpoints are odd phases of the trace. The odd-phase hull contains $[1,M_0]$, hence every residue of every modulus up to $M_0$. Every fixed pair $(s,h)$ is covered by taking $M_0=2^{s+1}3^h$. If depth counts future *gaps*, all gaps are at most three, so $M_0=2^{3t+1}3^h$ works simultaneously at every phase. This tests congruence and interval membership separately at each phase. It leaves open a test requiring compatible integer assignments across phases.

There is a denominator-dependent lower bound on detection depth for this family. Its width $W\ge(3/2)^j-1$ follows from the initial odd run. Also $d\le q\le5\,16^j$ and $p/q-1/5=6(9^j-6^j)/(5(16^j-9^j))\to0^+$, forcing $d\to\infty$. Every failed test must have $M>W$. With $n=t+h$, $M\le 2\cdot8^n$, so rejection needs $n\ge (\log_2(3/2)/12)\log_2 d-O(1)$ along the family. Conversely $M>dW$ excludes a nonintegral phase since its nonzero numerator difference from any candidate integer is a multiple of $M$. The two inequalities leave a substantial gap.

**A high-minimum witness.** The first family has a subunit phase. A second construction retains large minimum height. Take $k=4(31\,150\,961\,018\,190\,238\,869\,556)$, $S=4(49\,373\,105\,075\,258\,054\,570\,781)$, $A=2k-S, B=S-k$. In odd-gap notation use $1^{A-1},2,1,2^{B-1}$. Since $A,B$ are multiples of four, the numerator for $1^A2^B$ and the determinant are divisible by 5. Swapping the boundary gaps changes one summand by a unit modulo 5. Thus 5 survives in the reduced denominator. With $\tau=S\log2-k\log3>0$, every cyclically rotated numerator is at least $3^{k-1}$. Every odd phase exceeds $(1-\tau)/(3\tau)>2^{77}$. The initial rise gives width exceeding $2^{\lfloor(A-1)/2\rfloor}$. With all gaps at most two, every phase passes every split with
$$
 t+h\le12\,928\,816\,961\,122\,423\,168\,330.
$$
The script checks the parameters, the swap modulo 5, and the logarithm bounds using exact rational partial sums and remainders. The word has about $10^{23}$ letters and is specified by run lengths. The all-rotation inequality and affine-word argument are mathematical deductions rather than an enumerated orbit or a Lean proof for this particular word. Taking successively closer upper convergents to $\log_2 3$ in the same construction makes both height and surviving depth arbitrarily large.

### Exact denominator coverage

At a cycle minimum $p/d$, which is odd on the fixed-denominator numerator clock, multiplication of the odd-step ratios gives $(3p+d)^k\ge2^S p^k$. The script finds the last possible $p$ by integer binary search. It filters the first 14 bits for a phase below the proposed minimum, then checks the full orbit. At an odd cycle phase $3\nmid p$ because the previous odd update has numerator $3x+d$, with $3\nmid d$. The complete small-denominator scans allow all positive gaps.

| Pair | Unrestricted minimum search | Result |
|---|---|---|
| $(41,65)$ | All divisors $d\le29$ are 1, 19, 29. Their numerator caps are 1,192, 22,649, 34,570 and their sieve survivors are 40, 633, 990. | Global minimum **29**. Two cycles attain it, with minima $3811/29$ and $7055/29$. `denominator_twenty_nine` checks both complete 65-letter, 41-odd traces. |
| $(53,84)$ | $D=-40,432,553,845,953,101,497,907$. | Positive cycles impossible for this pair. |
| $(53,85)$ | $D=963226723\cdot20039290957242383$, both factors certified prime by the script. At $d=1$ the numerator cap is 25, with only 1 surviving the sieve. | Global minimum **963,226,723**, attained by the four-list search. |
| $(306,485)$ | For $d=1,929$ the caps are 99,780 and 92,696,355, with 2,983 and 2,765,726 survivors. Neither scan returns a cycle. The least factor above 1 of $D/929$ is 84,958,721 by exhaustive trial division. | Every word has $d\ge84,958,721$. Best sampled $d=D/(929\cdot84,958,721)$, **439 bits**. The global minimum is unknown. |

The new denominator-29 cycles first fail at total gap depth six. For $3811/29$, phase 37, $(t,h,s)=(4,2,14)$ gives residue 158,741 mod 294,912 against the integer interval $[132,78520]$. For $7055/29$, phase 26, $(2,4,8)$ gives 37,685 mod 41,472 against $[244,36254]$. All splits through depth five pass at every odd phase. These two modest-denominator witnesses can be replayed letter by letter; they serve a different test from the high-minimum construction.

The four-list search matches partial affine numerators modulo a target factor of $D$. At $(53,85)$, the four chunk sizes are 203,490, 203,490, 203,490 and 300,000, with four buckets of 131,072. The joins cover **589,113,086,683** same-bucket combinations and give 8 marked hits. At $(306,485)$ the four lists each contain 8,192 fixed-weight chunks with four buckets of 8,192. The joins cover **263,851,011** combinations and give 27 marked hits. The script prints the best parity mask and replays each hit with exact integers. The counts exclude unexamined cross-bucket products. Finding no $d=1$ adds no new global integer cycle cutoff. [Wave 2 search coverage](../wave2/2d-disproof-metabarriers.md)

## 3. Exact obstruction with both valuations fixed

`fixed_three_no_shortcut_horizon` and `fixed_three_no_standard_horizon` have quantifiers
$$
 \forall H,N\ \exists n>N:\ n\equiv7\pmod{16},\quad 27\mid n,\quad81\nmid n,\quad
 \forall m,s,t,\ s,t\le H\ \land\ F^s(m)=F^t(n)\implies n\le m.
$$
Here $F$ is respectively the shortcut map $T$ and the frozen ordinary step. The two clocks in each conclusion are independent, include time zero and may differ. The incoming seed can be any natural number. The residues express both requested valuations exactly. The input may depend on the horizon.

**Construction.** The small reference trajectory begins $135,203,305,458,229$. Put $D=2H+4$ and use CRT to select arbitrarily large $K$ with $3^D\mid K$ and $2^H L=230+27K$. The seed $n=135+16K$ retains the fixed valuations. Its fourth shortcut state is $229+27K$, followed by at least $H$ odd steps. Its endpoint satisfies $T^{4+H}(n)+1=3^H L$. Extending any alleged meeting to this endpoint uses at most $2H+4$ incoming steps. The large power of three is in the **translation** $K$.

**Removing incoming steps.** The proof maintains an incoming value $x$ with $x+q=3^r L'$, $2^rL'=2^e(230+27K)$, and $1\le q\le2^e$. Initially $r=H,e=0,q=1$. An even inverse doubles $q,L'$ and increments $e$. An integral odd inverse at $r>0$ replaces $q$ by $(2q+1)/3$, doubles $L'$ and decrements $r$. Exhausting the incoming clock first gives $m\ge n$. On reaching $r=0$, the remaining $u$ steps lead into the translated strip
$$
 2^e(229+27K)\le T^u(m)<2^e(230+27K).
$$
Since $3^u\mid K$, the same incoming parity choices lift from a positive reference integer $m_0$ ending in $[229\cdot2^e,230\cdot2^e)$. Writing $m=m_0+\ell$ and $o$ for its incoming odd count gives $3^o\ell=2^{u+e}27K$.

**The finite check that controls all horizons.** For $m_0\ge137$, the affine numerator gives $137\cdot3^o\le2^uT^u(m_0)<230\cdot2^{u+e}$, hence $3^o/2^{u+e}<27/16$. For $0\le m_0\le136$, the kernel checks the orbits until they enter $\{0,1,2\}$. The only hits $(m_0,u,e,z)$ are $(135,3,1,458)$ and $(135,4,0,229)$, each attaining equality in the slope bound. Thus $m_0\ge135$, $\ell\ge16K$, and $m\ge n$. A common endpoint on the ordinary clock is aligned to the same shortcut endpoint by halving it once if even. This costs at most one extra shortcut tick per clock. The standard-clock theorem invokes the shortcut result at $H+1$.

A separate Python traversal checks 3,333 seed–time pairs in the finite certificate; its maximum state is 4,616 and its latest first arrival at the closed set is time 76. Independent inverse-tree searches find no bounded shortcut join for constructed seeds at $H=12,24,36,48,56,64$. At $H=12$ one witness is $215956920774831975$. All six are printed exactly. An adaptive clock can still grow with further orbit information. [Wave 2C obligation 1](../wave2/2c-adaptive-descent.md) · [Proof and finite checker](../../Collatz/Wave3/Wave3RedTeam.lean)

## 4. Strict natural matrices for eight and ten rules

There are eleven positive rules, including the two right-boundary updates, three left-boundary conversions and six internal swaps. Both certificates contain Wave 2C's six rules. The **ten-rule** certificate contains every rule except `f2 → 1f`, so it includes `t0 → 1t`. The **eight-rule** certificate contains `fR → R`, `tR → 2R`, all three leading rules, and `f1 → 0t`, `t1 → 2f`, `f2 → 1f`. Thus each of the two problematic swaps can be oriented individually in a strictly larger subsystem. They have not been oriented together with the original six by a single certificate here.

The homogeneous state column consists of a natural score and a one-hot state vector. For each digit $d$, a matrix updates the score to $K_d S+c_{q,d}$ and the state to the digit's color. Word orientation agrees with the existing binary–ternary encoding. Lean checks strict decrease in every permitted context, inclusion in the full rewrite relation, and well-foundedness on arbitrary digit words. The matrix entries, in column order $f,t,0,1,2$, are given here so that either certificate can be reconstructed without a solver.

| Dimension | Multipliers $K$ | State behavior |
|---|---|---|
| 3 | $(2,2,4,4,2)$ | Internal costs $(7,1,18,10,0)$, initial costs $(7,17,18,22,16)$. All digits enter the internal state. |
| 5 | $(1,1,1,1,1)$ | Four states, initially 3. The five digits enter states $(0,1,1,2,0)$. Cost rows in order are `(8,19,23,24,18)`, `(1,1,8,15,0)`, `(1,12,16,17,11)`, and `(1,22,23,17,21)`. |

The pure-Python LP search ranges over all $4^5=1024$ multiplier vectors in $\{1,2,3,4\}^5$ and all 31 strict extensions of the six-rule set for its first-position template. Positive row solutions are replayed with integers; rejected LPs have exact infeasibility certificates for the generated constraints. Counts below are **template–subsystem pairs**, so the same subsystem can contribute many solutions.

| Rules selected | LPs after multiplier check | Feasible pairs |
|---:|---:|---:|
| 7 | 816 | 393 |
| 8 | 1,036 | 173 |
| 9 | 582 | 18 |
| 10 | 135 | 1 |
| 11 | 10 | 0 |

A further color-dependent search tried 3, 3, 45 and 75 templates in dimensions 2, 3, 4 and 5, respectively, for each of two targets. Adding `f2` and the missing leading rule yielded one feasible 5D template. Adding both `f2` and `t0` yielded none. The restrictions on multiplier vectors, state transitions and monotonicity tests matter. This search leaves other natural matrices and tropical interpretations open. Yolcu, Aaronson and Heule already reported termination results for single-rule deletions via sequences of interpretations. The contribution here is a *single* explicit matrix for each displayed subsystem and a kernel proof against the repository's rewrite relation. [Original paper, Table 1](https://arxiv.org/pdf/2105.14697#page=30) · [Exact matrix search](../../scripts/wave3_3d.py)

**Two necessary conditions on any infinite full rewrite.** Write $W_{10},W_8$ for the two scores. For a full trace of length $N$, let $e$ count uses of `f2 → 1f` and let $b$ count uses of the three swaps `f0 → 0f`, `t0 → 1t`, `t2 → 2t`. Lean proves the finite inequalities
$$
 N-e+W_{10}(\mathrm{end})\le4^e W_{10}(\mathrm{start}),\qquad
 N+W_8(\mathrm{end})\le W_8(\mathrm{start})+19b.
$$
The first exceptional swap can inflate the ten-rule score by a factor of at most four. Each of the other three exceptional swaps can increase the additive eight-rule score by at most 18. Consequently any infinite full trace uses `f2` infinitely often and has lower limiting **combined** frequency at least $1/19$ for the other three swaps. The individual frequencies may differ. The finite inequalities are kernel-checked; their limiting consequences follow by letting the trace length increase.

## Wave 4 elimination filter

| Direction | Requirement after these tests |
|---|---|
| Density amplification | At a least bad component, derive a sign-sensitive lower mass exceeding the actual barrier upper bound. A uniform reciprocal lower bound by itself loses the exponent race. To sum sharper local masses, certify disjointness of the counted starting sets. Any fixed-target bootstrap must account for the three signed basins, each of which meets every binary–ternary class. |
| Two-sided CRT | Use depth growing with the word or impose compatible integer lifts at multiple phases. Any claimed uniform test based only on single-phase interval membership must handle the high-minimum, bounded-gap family. Even eventual detection once $d>1$ is known supplies no proof that an integer candidate has $d>1$. |
| Cycle disproof | Exhibit a primitive non-root positive return with reduced denominator **one**, and replay it on the frozen map. At $(306,485)$ the small-denominator search rules out the entire interval below 84,958,721; at $(41,65)$ the small named witnesses have denominator 29. |
| Adaptive joining | A two-clock horizon that is a function only of $(v_2(n+1),v_3(n))$ is impossible. An argument may use unbounded input-dependent search, provided it proves the search succeeds, or measure progress by a different well-founded quantity. |
| Rewriting | Exclude an infinite trace with infinitely many `f2` steps and combined lower frequency at least $1/19$ for `f0,t0,t2`, or give a rank that handles them jointly. Combining two separate subsystem termination theorems requires a proved common order or a recurrence bound for the full relation. The signed control loop remains a discriminator. |
| Escape disproof | Supply a single positive integer that provably leaves every finite set. The arbitrary-horizon joining witnesses use different seeds. The censored $5n+1$ paths and large rational cycles supply no such positive $3n+1$ orbit. |

## Reproduction

From the repository root run

```sh
lake env lean Collatz/Wave3/Wave3RedTeam.lean
python3 -B scripts/wave3_3d.py all
python3 -B scripts/wave3_3d.py basins --table
```

Lean 4.36.0 exited 0 without warnings on the specified file. All **27 public theorems** have individual `#print axioms` commands. The union of their dependencies is `propext`, `Classical.choice` and `Quot.sound`. The file contains no proof placeholders, custom axioms or native decision proofs. The combined Python run exited 0.

The Python modes `basins`, `cycles`, `joint` and `matrix` can also run separately. The manifest and umbrella module are untouched. The canonical statement retains SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. This track treats the conditional density comparison, analytic input from external manuscripts, paper CRT estimates and exact finite searches at their respective evidence levels.
