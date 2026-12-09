# Wave 8A · Sixty-four circuits and the all-length 79,335 bound

A nonempty closed path of at most 64 maximal circuits starts at 1. Every nontrivial closed path, of any length, has at least **79,335 odd steps**. The raw descent certificate covers every positive start below **1,342,185,472**, including the entire interval below \(5\cdot2^{28}\). These results concern finite starts and closed paths. The frozen conjecture also quantifies over trajectories that could escape without returning. [Lean module](../../Collatz/Wave8/SixtyPlusCircuits.lean) · [Frozen statement](../../Collatz/Statement.lean)

## Raw starts and all circuit lengths

Here \(m\) counts maximal odd runs, \(K\) sums their lengths, and \(S\) counts shortcut steps. Lean's `totalOddSteps` names the existing `circuitOdds` sum. Nonempty paths have positive rises and falls. The all-length theorem allows repeated traversals and places no bound on \(m\).

Starting at Wave 7A's exclusive endpoint \(2^{30}\), the new grid comprises three classes modulo three, 13 binary splits and 10,923 lanes. It adds exactly \(3\cdot2^{13}\cdot10{,}923=268{,}443{,}648\) starts. The independent replay accounts for 165,002,838 by forward descent, 94,462,104 by a smaller odd predecessor, and 3,691,974 by tabulated inverse paths. The other 5,286,732 starts occupy 484 packets. These took 117,295 packed updates, with a longest packet of 389. Thirteen packets used scalar completion. Strong induction transfers every successful progression to a raw visit to one. The kernel replays the imported Wave 7A checker on the new coordinates. [Wave 7A checker](../../Collatz/Wave7/FiftyPlusCircuits.lean) · [Independent replay](../../scripts/wave8_8a.py)

Every valley of a nontrivial closed path lies above the certified interval. This gives the new floor at every valley and discharges the exact 1,247,401,429 hypothesis in Wave 7A's weighted Farey theorem. The same grid gives \(K\ge190{,}537\) for \(m\le4{,}918\) and \(K\ge10{,}781{,}274\) for \(m\le117\). The latter estimate discounts 31 high valleys.

### The independent 36-phase calculation

For 36 consecutive odd sources write \(2^{s_j}x_{j+1}=3x_j+1\) and let \(F\le x_j\). Rescaling \(x_j\) by the product of the remaining factors \(1+1/(3x_i)\) gives \(Y_j\ge F\) with exact ratio \(Y_{j+1}/Y_j=3/2^{s_j}\). Every rescaling factor is at most \(E=(1+1/(3F))^{35}\). Choose the smallest \(Y_i\) in the block. Each \(Y_j/Y_i\ge1\) is a dyadic multiple of the representative of \(3^{j-i}\) in \([1,2)\). Taking reciprocals and averaging gives the worst anchor at \(i=11\), with exact mean
\[
 C=1963999721309783479/2665339502805909504.
\]
The module verifies the rescaling and the finite maximum. Summing the 36-position windows around an odd cycle counts every source 36 times, giving the mathematical bound \(S\log2-K\log3<CEK/(3F)\). The cyclic transfer here is a paper argument. The Lean proof of the all-length result uses the raw grid. For an upper Farey parent \((P,Q)\), the comparison is \(3F(P\log2-Q\log3)>CEQ\). Outward rational log bounds give first integer crossings **1,066,748,732** for \((75{,}235,47{,}468)\) and **5,317,305,095** for \((125{,}743,79{,}335)\). Thus the first phase cut already works at \(2^{30}\). The second lies beyond \(2^{31}\). [Exact threshold replay](../../scripts/wave8_8a.py)

## Excluding closed paths through 64 circuits

Four new grouped rows bound the sum of two successive rises. With the six inherited rows, they take a 54-circuit path from below 84 bits to below 58,509,000 bits and charge at most 100,002,300 odd steps. The T8 overlap estimate controls the remaining circuits. The bit transfers use \(3^{1000}\le2^{1585}\).

| Incoming bits | Group stride | Maximum sum of two rises | Outgoing bits |
|---:|---:|---:|---:|
| 6,143,000 | 550,000 | 7,380,000 | 10,461,000 |
| 10,461,000 | 1,040,000 | 12,730,016 | 17,909,000 |
| 17,909,000 | 4,200,000 | 26,400,000 | 33,354,000 |
| 33,354,000 | 4,800,000 | 43,000,000 | 58,509,000 |

Starting below \(2^{36}\), five circuits cost at most 130 odd steps and end below \(2^{84}\). The open-path calculation rounds that charge up to 150. The finite certificate covers 197 dyadic progressions across five calibration rows. Its 84,076 nodes either use a previously proved endpoint bound, bound the largest rise on the progression, verify an exact circuit factorization, or split the progression by parity. The kernel checks each branch selected by the certificate generator. Combining the five-circuit result with the ninth grouped row gives open-path budgets of **143,221,306**, **224,891,753**, **352,372,397** and **552,350,255** for paths of at most 59, 60, 61 and 62 circuits, respectively.

A low *returning* valley permits a sharper charge for its incoming edge. For a return to \(x<2^{49}\) with incoming fall \(f\le553{,}000{,}000\), a rise of at least 32,768 would give \(2^f x\equiv-1\pmod{3^{32768}}\). Testing 11,061 blocks of 50,000 possible falls excludes that congruence. The last rise therefore costs at most 32,767. The proof also applies this bound to the last edge of a completed excursion between low valleys. [Closing and excursion proofs](../../Collatz/Wave8/SixtyPlusCircuits.lean)

The directed Farey cutoffs first raise \(K\) from 10,781,274 to 64,497,107, then to 118,212,940 and 171,928,773. At the limiting length of 62, the excursion bounds force at least 60 valleys at or above \(2^{36}\) and 56 at or above \(2^{49}\) in the case below the next cutoff. Even at the smaller sufficient raw floor \(F=1{,}247{,}401{,}429\), the reciprocal bound
\[
 2/F+4\cdot2^{-36}+56\cdot2^{-49}
 <1.75\times10^{-9}
\]
forces \(K\ge397{,}573{,}379\). A return below \(2^{36}\) would then spend at most 352,372,397 on its first 61 circuits and 32,767 on its last rise. Thus every valley is at or above \(2^{36}\). At least 57 are at or above \(2^{49}\), which gives
\[
 5\cdot2^{-36}+57\cdot2^{-49}
 =41017/2^{49}
 <630138897\log 2-397573379\log 3.
\]
This forces \(K\ge6{,}586{,}818{,}670\), above the open budget from a valley below \(2^{49}\). Rotating again through the 84-bit floor forces \(K>13\cdot10^{21}\), contradicting the new 100-circuit ceiling. The proof handles shorter lists separately wherever a count would require more valleys than the list contains. [Exact arithmetic replay](../../scripts/wave8_8a.py)

At 63 circuits the tenth row gives a 62-circuit prefix budget of 394,510,905 and a full budget of 618,135,191 from below \(2^{36}\). On a cycle whose valleys are all at least four, Eliahou’s bound and \(13^4<2^{15}\) give \(4S\le7K\). The sum of the fall lengths, \(S-K\), is consequently at most \(3K/4\). The full budget puts every individual fall within the range of the terminal-fall certificate. Charging the final rise separately gives \(394{,}510{,}905+32{,}767<397{,}573{,}379\), so a return to a valley below \(2^{36}\) is impossible at this stage.

For 64 circuits the proof also uses the **six-circuit** prefix from below \(2^{34}\). If the first rise is at most five, its positive fall puts the next valley below \(2^{36}\), where the five-circuit certificate applies. A longer rise forces the start to be \(63\bmod64\). Another 189 certified progressions and 57,074 replay nodes cover that class. Six circuits cost at most 150 odd steps and end below \(2^{84}\).

At length 64 the first mixed count uses at least 62 valleys at \(2^{34}\), 61 at \(2^{36}\), and 56 at \(2^{49}\), with each threshold inclusive. With the certified floor \(F=1{,}342{,}185{,}472\), the sum of reciprocals is at most \(2/F+2^{-34}+5\cdot2^{-36}+56\cdot2^{-49}\). After the next cutoff, every valley is at least \(2^{34}\). The proof charges the open part of a completed excursion and then adds 32,767 for its terminal rise. This gives 63 valleys at \(2^{36}\) and 60 at \(2^{49}\), enough for the final comparison
\[
 2^{-34}+3\cdot2^{-36}+60\cdot2^{-49}
 =14351/2^{47} <630138897\log 2-397573379\log 3.
\]
Since 6,586,818,670 exceeds the 64-circuit open budget of 3,711,966,725 from below \(2^{49}\), the final rotation argument applies. The 100-circuit ceiling closes the contradiction. [Circuit and excursion certificates](../../Collatz/Wave8/SixtyPlusCircuits.lean)

## T8 overlap and seven rotation ceilings

Write \(H(x)=\log_2(x+1)\), \(\delta=\log_2 3\), and \(x+1=2^k d\). Applying the exponent-15 branch of T8's window directly to Wave 6A's three-circuit formula gives a cube-root base of approximately 1.571856. A stronger transfer keeps the cofactor in the exact identity
\[
 \log_2(3^kd)=\delta H(x)-(\delta-1)\log_2 d.
\]
T8's power-14 estimate then gives a window with additive constant 110 and slope 9.21 on the largest of the fall and the two adjacent cofactor heights. The power-nine PNT estimate gives slope 6.05 with a uniform leading constant. Applying the window to both adjacent pairs gives
\[
 H(w)\le1.563503^3H(x)+21.
\]
Iterating over triples and handling the final zero, one or two circuits yields the effective open-path base **1.563503** and PNT base **1.552056**. Only the effective constants enter the numerical ceilings. [T8 power bounds](../../Collatz/Theory/ChebyshevAndSharpPade.lean) · [Overlap and iteration](../../Collatz/Wave8/SixtyPlusCircuits.lean)

For \(K\ge2\), T8 gives \(K^{-18}\le|S\log2-K\log3|\). A cycle with every valley at least \(N\) also satisfies \(S\log2-K\log3<m/N\), hence \(N<mK^{18}\). Iterating this integer test from the inherited elementary rotation bound reduces the height cap. The rise budget takes the minimum of the one-, two- and three-circuit height bounds at each position and rounds upwards. A final coprime determinant comparison refines each row. The numbers shown below approximate the **strict integer upper bounds** in `t8_rotation_ceilings`.

| Maximum circuits | T8 bits | T8 cap | Refined bits | Determinant cap | Wave 7A / new determinant cap |
|---:|---:|---:|---:|---:|---:|
| 100 | 1,370 | \(6.2881\times10^{22}\) | 89 | \(4.3515\times10^{21}\) | 2.87 |
| 150 | 1,961 | \(4.5576\times10^{32}\) | 120 | \(2.9319\times10^{31}\) | 5.14 |
| 200 | 2,548 | \(3.0000\times10^{42}\) | 154 | \(1.8912\times10^{41}\) | 8.99 |
| 300 | 3,719 | \(1.1240\times10^{62}\) | 218 | \(6.7853\times10^{60}\) | 27.87 |
| 400 | 4,887 | \(3.7915\times10^{81}\) | 282 | \(2.2406\times10^{80}\) | 86.22 |
| 500 | 6,054 | \(1.2075\times10^{101}\) | 349 | \(7.0919\times10^{99}\) | 262.42 |
| 600 | 7,219 | \(3.6988\times10^{120}\) | 412 | \(2.1441\times10^{119}\) | new row |

## Infinite families at the third boundary

Represent the two rational arcs by \(dw=av+b\) and \(gv=ew+f\). Elimination gives \((dg-ae)(w-v)=(g-e)b+(a-d)f\). Common integer representatives for the old and new displacements require an integer multiple of three for their difference. The uniform modular test checks that the left coefficient vanishes and three times the right-hand side survives. The reduced quarter maps depend only on the edit and the length modulo 18 at 19, or modulo 11 at 23.

| Prime | Original edits (zero based) | Independently variable length residues | Rejected tuples in the Python enumeration |
|---:|---|---|---:|
| 19 | 0, 2 | \((1,2,1,2)\bmod18\) | 22,109 of \(18^4\) |
| 23 | 0, 1 | \((3,1,1,6)\bmod11\) | 1,210 of \(11^4\) |

Each displayed tuple gives infinitely many positive lifts. The counts cover all residue tuples for the named edits. Lean proves a general test for arbitrary edits, both displayed infinite subfamilies, existence of rational fixed laps for nonzero total quarter length, and zero displacement at the original opposite boundary for the repeated-half subfamily. Its signed-control theorem quantifies over **all** genuine integer arcs and both selected cut positions. An independent replay retained all 352 tested triples on the signed 1-, 5- and 17-cycles at both primes, including all 53 earlier gap-two controls. Uniform coarse real strips for the lifts remain open. [Family theorems](../../Collatz/Wave8/SixtyPlusCircuits.lean) · [Signed controls](../../scripts/wave8_8a.py)

## Reproduction

From the repository root, use the pinned Lean and Mathlib v4.36.0 environment. The independent Python grouped-pair replay uses the system GMP library.

```sh
lake env lean Collatz/Wave8/SixtyPlusCircuits.lean
python3 -B scripts/wave8_8a.py all
```

The complete Lean command finished on one pinned core in **173.84 seconds elapsed** (156.32 user and 17.44 system) with zero errors and zero warnings. All **29 public theorems** have an EOF `#print axioms` entry. Every entry reported exactly `propext`, `Classical.choice`, and `Quot.sound`. A source scan of the 32 project modules in the import closure found none of the prohibited proof constructs. The independent `all` replay passed in 119.78 seconds.

## Wave 9 priorities

1. For 65 circuits, formalize the seven-circuit prefix from below \(2^{35}\) to below \(2^{84}\). The opt-in `next-prefix` replay checks 1,337,965 nodes and bounds the total charge by 1,600 odd steps. Then prove at least 63 valleys at \(2^{36}\) and 60 at \(2^{49}\). Those counts and a uniform \(2^{35}\) floor clear the last determinant cutoff. The current 64-edge budget is 618,135,191 against an allowance of 397,540,611. Even an idealized eleventh pair with rise charge 58,509,000 gives 398,232,557 in the same calculation.
2. For the next all-length cutoff of 190,537, formalize cyclic summation of the rescaled odd phases and target the first sufficient floor of 5,317,305,095. Test the scalar completion cost on the larger band before selecting a lane width.
3. For the modular families, determine which positive residue lifts retain both coarse real displacement strips. For growth, carry the first cofactor through a four-circuit block and measure the improvement over 1.563503.
