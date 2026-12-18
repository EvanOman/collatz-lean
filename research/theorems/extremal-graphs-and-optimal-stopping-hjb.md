# Stage-2 Certified Dossier #52 — Extremal Graphs and Optimal Stopping: Chromatic, Independence and Tutte Spectra of Shortcut Graphs; Snell Envelopes, Prophet Gaps and Discrete HJB for Offset Control (Continents 171–172)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 126A and Cross-Model Hostile Referee Certification Wave 148; errata `E1–E5` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves.
>
> **External dependency map (`[R]`):**
> - **Load-bearing inputs:** [Stage-2 Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Theorem 113.1 (tail coefficient \(C_W=A/\mathbb E_*H\), §172.1; unconditional). The stop-now basin statement of §172.1 additionally uses Dossier #23 Theorem 113.3, which is **conditional**: positivity of the basin density rests on [Dossier #7](./haar-table-natural-density-mazur.md) Theorem B (external-review flag), and existence of the basin density \(p\) (Dossier #23 §4.2, shared with Dossier #21) carries an external-review recommendation (Dossier #23 `E2`). That statement is used only as a labelled conditional remark (`E2`). Everything else is proved inline.
> - **Repository context only (not proof inputs, `E2`):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §1. Tests 97 and 180–195 are cited for scope and prior art, and Tests 53–54, 59, 64, 76, 93, 116–117, 133 and 153 for the `Theorem M` row labels. Several cited rows carry flags: the rows of Tests 182–183 and 194 contain sub-results conditional on Lemma 19.1, and the rows of Tests 116–117, 133 and 153 contain conditional or `[R]` sub-results. None of these is used as an input here.
> - **Prior art (`E1`):**
>   - **[Stage-2 Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) (Theorems 113.1–113.2).** The prophet transform \(\mathbb E W^\gamma=A/(1-F_\gamma)\) for \(\gamma<1\), the constant \(\rho=2^{H_2(\log_32)-1}\) and the \(j^{-3/2}\rho^j\) ladder estimate with the same factorial argument. §172.1 re-derives them as ingredients.
>   - **[Stage-2 Dossier #29](./ramsey-posets-and-affine-ggt.md) (Test 152, Theorems 2 and 4).** The bare-graph chromatic formula for partial functions with the first odd-cycle cutoffs \(10,4,8\), and the bare matching and independence limits with **tighter** enclosures than §171.3, including the strict decrease from multiplier 3 to 5.
>   - **[Stage-2 Dossier #45](./strategic-games-and-tropical-amoebas.md) (Theorems 159.5–159.7, Proposition 159.9).** The \(\{1,7\}\) robust budget \(1/4\) at the same growth rate \(12/19\), the counting obstruction \(\rho_0\), the \(x'+7\le\frac32(x+7)\) bound, the free-run funding to 7 and the lift-update search. The budget is measured identically there (edits per odd input, asymptotic, every odd start, hostile lifts), so \(1/6<1/4\) is a like-for-like improvement.
>   - **[Stage-2 Dossier #46](./model-theory-and-algebraic-topology.md) (Theorem 158.4).** Spanning-tree entropy limits on \(G_N^+\), non-convergence for CF1 by the same shell-half comparison, and the edge bound capping arboricity at 2.
>   - **[Stage-2 Dossier #48](./diophantine-geometry-and-affine-group.md) (§164.3).** Girth 10 at \(q=3\) and 12 for odd \(q\ge5\) of the affine two-generator group, which underlies the cycle lengths \(L=10,12\) of §171.2 and the absence of reduced relations of length 3–6 in §171.4.
>   - **[Stage-2 Dossier #51](./holomorphic-dynamics-and-boolean-coding.md) (§170.6).** The \(G_N^+\) triangles, the bridge criterion for \(3{+}\), connectivity of \(S_p\) via \(AB(BA)^{-1}\) and the eventual simple girth 3 of \(S_p\).
>   - **New here.** Eventual \(\chi=\chi_\ell=\chi_f=3\) and \(\chi'=\Delta\) on all fusion families with the CF1 Alon–Tarsi certificate through 1023; the three-moment cut lemma, arboricity, 3-core, near-perfect matching and colouring spectra of simple \(S_p\); the random-cut partition and wired-boundary limit theorems (including totally cyclic orientations and large fixed flow groups); the sixth-cycle offset separation in large-palette chromatic entropy; CF1 oscillations; the successor-path loss bounds; the exact critical preview value \(V_r(1)=2^r\), the boundary layer, the sharp subcritical preview and record-catching gaps; the closed three-bit HJB and sharp last prices; the scalar robust-escape dual and the \(1/6\) paired-block certificate.
>
> **Stage-1 autopsy:** [`wave126a-c171-extremal-graphs-and-c172-optimal-stopping-hjb.md`](../autopsies/wave126a-c171-extremal-graphs-and-c172-optimal-stopping-hjb.md). Where its summary differs from this dossier, this dossier governs (`E5`).

**Continents 171 and 172 · Paper proofs and reproducible finite certificates**

**[H] The Collatz conjecture remains open.** [P][C] Neither global engine survives Gate 0. The strongest positive results concern graphs, information and controlled dynamics. There is no deduction of termination, cycle exclusion or boundedness for every unedited positive start.

[P] denotes a paper proof in this report, [C] a bounded exact computation, [R: source] a borrowed input, [H] an unresolved assertion. A tag governs the following argument until replaced. Combined tags identify computer-assisted steps. No claim carries a Lean verification label. Decimal endpoints are rationals. The computational appendix is part of the report.

## 0. Conventions and Gate 0

[P] The target is reachability of 1 from each positive start under halving at evens and \(3x+1\) at odds. Its shortcut replaces an odd step by that step and the forced halving. This preserves the target since a skipped output is even and greater than one. All lengths, peaks and finite boxes below use the **shortcut**. Even in the root orbit the uncompressed peak can differ.

[P] Put \(T(x)=x/2\) on evens, \((qx+d)/2\) on odds. Use labels \(3+,3-,3d5,5+\) for \((q,d)=(3,1),(3,-1),(3,5),(5,1)\). CF1 reads bits as coefficients over the binary field, with odd rule \(((1+z)x+1)/z\), equivalently \(x\mathbin{\rm xor}\lfloor x/2\rfloor\). On \([1,N]\) keep in-box arrows as undirected simple edges to form \(G_N\). Add successor edges to form \(G_N^+\). The path with just the doubling chords is \(D_N^+\) (also \(D\)). \(S_p\) on the prime field keeps one undirected edge per source per permutation \(A(x)=x/2,B(x)=(qx+d)/2\), \(p\nmid 2qd\). We distinguish the literal Schreier multigraph from its simple shadow. Graphs for coloring and extremal sets use the latter unless stated. The symbol \(q\) is the odd multiplier, and \(Q\) or \(K\) the palette size. Notation within proofs is local.

### Engine specifications and immediate kill tests

[P] **G, parity and extensive graph obstruction.** An extra cycle gives a recurrent component and escape gives an injective ray. Attempt to force a parity defect on each of arbitrarily many large scales, or a defect \(\ge\epsilon N\) in a normalized statistic before division by \(N\), against respectively zero defects or an \(o(N)\) error. A domain-blind exclusion would be bipartiteness or a strict extremal bound. Gap G1 is forcing odd length from a directed cycle. G2 is deriving a discrepancy of positive density from one anomalous component. G3 is proving the target inequality without assuming the basin structure. It remains unsettled whether the parity premise holds simultaneously for all bare \(3+\) boxes. Even granting it, G1 and G2 fail for the proposed class.

[P] **V, stochastic domination or priced control.** A non-root recurrent or escaping orbit avoids the goal for all \(t\). Seek a potential bounded below with a uniform decrement \(\epsilon>0\) per surviving step, or a summable error with divergent cumulative decrement. On the probe, telescoping would force an impossible loss \(\epsilon t-O(1)\). A cycle already violates strict descent in one turn. V1 is a bound at the actual next lift instead of its conditional average. V2 is summable control of the offset error on the exceptional orbit. V3 is uniformity in horizon and precision. V1 fails even at the formal all-one itinerary (the fixed binary integer \(-1\) for \(3+\)), which is approximated to arbitrary depth by positive starts. No bounded residue correction can make its multiplier log drift negative. The priced alternative must show positive cost for the individual **unedited** exceptional path. A relative-entropy cost for changing a probability distribution cannot do that.

[P][C] The controls below test the proposed implications before the permanent results. The exact witness words, 12-bit permutations and edit checks are in **gate**.

|Control|Graph test|Stopping and control test|
|---|---|---|
|\(3+\)|Root period 2 collapses to one simple edge. The fusion triangle appears at 4.|Both pure clocks are critical. Long initial growth and the favorable mean coexist.|
|\(3-\)|Periods 3 and 11 at 5 and 17 give odd cycles. The limiting fused graph statistics covered by the reflection proof below agree with \(3+\).|All binary multiplicative Snell values coincide at every precision. Actual cycles violate pointwise strict descent.|
|\(3d5\)|Period 27 at 187, also a triangle from 1. Sixth-cycle density does separate this offset.|Again identical pure values. Moreover \(T_{3,5}(5x)=5T_{3,1}(x)\).|
|\(5+\)|Periods 7 at 13 and 17. The fused graph is still 3-colorable.|Positive fair log drift separates the multiplier, while the tripling controls already refute sufficiency. No integer divergence assumption is needed.|
|CF1 and polynomial offsets|CF1 eventually reaches label 1. Replacing the binary polynomial offset by 13, 31, 35 gives periods 3, 4, 2 at starts 1, 1, 13.|Every tested polynomial has the same full fair itinerary law. Its degree norm has different real rewards.|
|Two-image swap|A directed 2-cycle that simplifies to one edge at arbitrarily high floor, with zero asymptotic edit density.|Fixed finite word limits survive. A global decreasing potential cannot.|
|Sparse bounded steering|A genuinely escaping odd ray. No new directed cycle is required.|The same finite-window limits, yet every step of the ray grows. The control can use only offsets 1 and 7.|

[P] For the swap of Test 97 take \(h=(4^j-1)/3\), \(j\ge4,\ j\equiv1\bmod 3\), \(z=(4h-1)/3\). Both are odd integers (use \(4^3\equiv1\bmod9\)). Swap their images \(2^{2j-1},2h\). Then \(h\to2h\to h\). The replay uses \(j=52\) and \(h>2^{71}\). No other new cycle is created since the other changed arrow goes to a power of two. For the ray start at \(h\), choose at each odd point the unique one of \(1,7\) giving an odd successor, and use 1 elsewhere. This is an admissible offset \(1\bmod6\), bounded by 47. Each step grows by more than \(3/2\), so up to \(X\) only \(O(1+\log X)\) sources change. A new cycle cannot meet this ray. Any pre-existing cycle intersecting a modified site may be destroyed.

[P] Either construction changes \(O(1+\log N)\) edges in each box up to a constant factor. The same bound with a horizon-dependent factor holds for affected prefixes from \([1,N]\), by following the **original** path to the first edit, using the two-preimage bound and the fixed-horizon height bound \(O_t(N)\). Hence local distributions and additive bounded-edit densities survive. Exact finite invariants, pointwise hitting probabilities and infinite-horizon integer peaks need not. For the swap, odd images remain distinct and congruent to \(2\bmod3\), and both new images exceed the respective inputs by more than one (the smaller gap is \((h+5)/6\)). Thus the peeling proof below still applies. On the ray an edited image could also have its old preimage. We make no uniform coloring inference for that edit.

[R: Methodology, Status Tests 180–195 and related earlier work] The baseline here includes C125's bare integer independence and matching limits (with tighter numerical enclosures there), C156's small-activity analysis, C158's topology and tree entropy, C159's game budgets, C164 and C168's affine local limit, C166's geometry, and Dossier 23's peak and ladder law. We rederive the bare limits and the transform as ingredients, without claiming those as discoveries. (Stage 2, `E1`.) The bare chromatic formula is Dossier #29 Theorem 4, the prophet transform and ladder rate are Dossier #23 Theorems 113.1–113.2, the tree-entropy oscillation and arboricity bound are Dossier #46 Theorem 158.4, the girths behind \(L=10,12\) are Dossier #48 §164.3, the \(G_N^+\) triangles, \(3{+}\) bridge criterion and \(S_p\) connectivity are Dossier #51 §170.6, and the \(\{1,7\}\) funding, extremizer bound and lift-update search are Dossier #45 Theorems 159.5–159.7; see the dependency map. The extensions include the fused and CF1 spectra, separation at six-cycles, entropy limits and oscillations, sharp preview loss, and a smaller certified robust control budget.

### Main results after the kill tests

* [P] In the four integer fusion families the eventual chromatic, list and fractional numbers are all 3. Per-vertex independence and theta have limits, with the two signs agreeing. Nevertheless sixth cycles and sufficiently large palettes separate offsets 1 and 5. CF1 exhibits actual oscillation in independence, theta, forest, connected, acyclic and large-palette counts after the appropriate normalization.
* [P][C] Simple modular shadows have near-perfect matchings. Wiring sparse boundaries proves convergence even for totally cyclic orientations and sufficiently large fixed flow groups. The exceptional-vertex certificates give explicit group-size thresholds.
* [P] For tripling the preview gap at each fixed subcritical power has order \(r^{-3/2}2^{-r(1-H_2(\log_3 2))}\). At the critical power the gambler already earns \(2^r\) in expectation. The same subcritical gap order governs the best-choice failure probability. Positive log drift at multiplier 5 precludes any positive critical power.
* [P][C] The fair-carry price curve, its worst-lift counterpart and the exact-height equations answer different control questions. For offsets 1 and 7 a finite-memory strategy reading 39 bits guarantees sustained growth with asymptotic edit fraction at most \(1/6\) of odd steps. All 116,150 supporting action words are checked directly.

## 171.1 Color spectra and the three-moment cut lemma

[P] Use simple graphs in this section. Write \(d_*\) for degeneracy (largest minimum degree of a nonempty subgraph), \(a\) for arboricity and \(\Delta\) for maximum degree. A vertex of current degree at most \(k\) can be peeled and restored from any list of size \(k+1\). Hence \(\chi_\ell\le d_*+1\). Fractional coloring uses nonnegative weights on independent sets, covering each vertex to weight at least one and minimizing total weight. A clique needs its order in total weight.

**The unaugmented graph.** [P] Each connected component has at most one cycle, by counting outgoing edges in the sampled functional graph. Loops and returning pairs contribute no simple cycle. For \(N=1\) we have \(\chi=\chi_\ell=\chi_f=1\) and \(\chi'=d_*=a=0\). Otherwise \(d_*=a=1+\mathbf1_{\text{some cycle}}\), by deleting one edge from each cycle into a matching and peeling leaves. Write \(g\) for the shortest odd cycle length, possibly infinite. Then
\[
 \chi=\chi_\ell=2+\mathbf1_{g<\infty},\qquad
 \chi_f=2+2/(g-1),\qquad
 \chi'=\max(\Delta,3\mathbf1_{g<\infty}).
\]
Indeed an even cycle takes two-element lists. If two consecutive lists differ, start at one endpoint with a color absent at the other and finish greedily there. Constant lists alternate. Edge colors alternate on even cycles and use one extra on odd cycles, then extend down trees. For a \((2k+1)\)-cycle, rotate a maximum independent \(k\)-set and give each rotation weight \(1/k\). The total is optimal by counting coverage. Equivalently assign finite unions of subintervals of total length one on a common palette interval, adjacent sets disjoint, subdividing by finitely many endpoints to recover weights. Trees extend greedily on any interval of length at least two. This proves all assertions, including the maximum over components.

[P][C] In the order \((3,1),(3,-1),(3,5),(5,1),\mathrm{CF1}\), \(\Delta\) first reaches 1 at 2, reaches 2 at \((4,4,4,3,3)\) and reaches 3 at \((10,8,8,8,4)\). These follow by inspection through 10 and the two injective branches. The middle three maps first have an odd cycle at \(N=10,4,8\), respectively, from starts \(5,1,1\). The latter two cycles are \((1,4,2)\) and \((1,3,8,4,2)\). Smaller prefixes are forests by direct inspection. The first map retains the unknown cycle indicator. CF1 is a forest. Indeed on odd inputs its image is the Gray permutation \(x\oplus (x\!>\!>1)\). For bit length \(h+1\), \(h\ge1\), write this linear operation as \(I+R\) with right shift \(R\) over the binary field. If a label stayed odd for \(h+1\) successive observations, the bottom coordinates of \((I+R)^j x\), \(0\le j\le h\), would all equal one. The triangular binomial system forces bits 1 through \(h\) zero. Thus every such level is eventually left by halving.

**The path augmentation.** [P] For \(D_N^+\) and all five \(G_N^+\), put \(b=4\) except \(b=3\) for \((5,1)\). At \(N=1\) use the preceding singleton convention. For \(N\ge2\),
\[
 \chi=\chi_f=2+\mathbf1_{N\ge b},\qquad
 a=1+\mathbf1_{N\ge b},\qquad
 d_*=a+\mathbf1_{\mathrm{CF1},\ N\ge13}.
\]
(Stage 2, `E3`.) The display is proved for \(D_N^+\) and the four integer maps at every \(N\). For CF1 the \(a\) and \(d_*\) entries hold at every \(N\), but the chromatic and fractional equalities are asserted only through 1023 [C]. For larger CF1 prefixes both numbers lie between 3 and 4. The list number equals \(\chi\) throughout for the integer maps and \(D^+\). For CF1 it equals \(\chi\) through 1023 [C], and lies in \([3,4]\) thereafter. The edge number always equals \(\Delta\), except \((5,1),N=3\) where it equals 3. Maximum degree starts at 1 for \(N=2\), 2 at 3, 3 at 4. The 'peak degree' rows of `color` [C] give the remaining first occurrences as degree:index, with \(-1\) coding \(D^+\) and 0 coding CF1. Once 4 for \(D^+\) or 5 otherwise is reached, the branch bound makes it permanent. For edge coloring, split into path edges and remaining functional edges. These take two plus three colors, or two plus two for the doubling chains. Below these thresholds through 13 the certificate checks colorings directly, with the triangle exception immediate.

[P] The triangle \(2,3,4\) is common. Before it there is only a path, except the indicated early triangle. For the integer graphs, peel a maximum label \(n\) from the prefix. Its only possible lower neighbors are \(n-1\), the halving target if even and an odd preimage. If three occur, \(n\) is even and \(n-1\) cannot also have an odd preimage because consecutive odd images are \(q\) apart. For \(n\ge6\) the odd step from \(n-1\) exceeds \(n\). Thus peel \(n-1\) then \(n\), keeping connectivity via \(n/2\). For \(n\le5\) the only instance with three lower neighbors is \((3,5)\) at \(n=4\), where 3 also peels first. The same argument without odd edges works for \(D^+\). Each peeled vertex can put its surviving incident edges in separate forests. For CF1 two forests are given directly by the path and the functional forest. Two forests force \(d_*\le3\) by edge count. The interval \([4,13]\) induces minimum degree 3 and peeling through 12 exhausts the graph [C].

[P] Write \(m=|E|\) and \(Q\ge3\). Connected peeling in the integer and dyadic cases uses \(m-N+1\) two-neighbor removals, by summing degrees at deletion. Thus
\[
 Q(Q-1)^{2N-2-m}(Q-2)^{m-N+1}\le P(G;Q)\le Q(Q-1)^{N-1}.
\]
In particular the logarithmic entropy per vertex has lower limit at least \((2-\mu)\log(Q-1)+(\mu-1)\log(Q-2)\), with \(\mu=3/2\) for the doubling graph and \(3/2+1/q\) for the integer augmentations, by counting in-range edges (bounded coincidences). For \(Q\ge4\), concavity of \(\log(Q-j)\) on \([0,3]\) gives the bound
\[
 N^{-1}\log P(G;Q)\ge (1-m/(3N))\log Q+(m/(3N))\log(Q-3)
\]
for every CF1 prefix from any 3-degeneracy order.

**Modular graph.** [P] Let \(q=3,5\), \(p\) odd prime, \(p\nmid qd\). Normalize \(d=1\) by scaling and set \(A(x)=x/2,B(x)=(qx+1)/2\). The literal Schreier multigraph has loops, so no proper vertex or ordinary proper edge coloring, and no cover by forests. Its degeneracy counting loops twice is 4 by regularity. Its simple shadow is connected because \(AB(BA)^{-1}\) is a nonzero translation. The following results concern the shadow.

[P] **Three-moment cut lemma.** For \(p>19\) the only two-edge cuts in the full multigraph isolate a single fixed point of a generator. Indeed each generator contributes twice its number of departures from the set \(X\). One generator must preserve \(X\) and the other have one departure. Center at the preserving generator's fixed point. Its multiplier has order greater than three by inspecting \(1-2^j,q^j-2^j\), \(1\le j\le3\). Thus \(\sum_{x\in X} x^j=0\) for those three powers. The other map is \(cx+t\) with \(t\ne0\), and replaces one element \(z\) by \(y\). For \(s=|X|\),
\[
 (y/t)^j-(z/t)^j=s\pmod p,\qquad j=1,2,3.
\]
The first two force \(y/t=(1+s)/2,z/t=(1-s)/2\), and the third gives \(s(s^2-1)=0\). Either side therefore has size one or co-size one, proving the claim.

[P][C] It follows that \(a=2\) for every such simple shadow, including small primes. Indeed every nonempty induced \(s\)-set spans at most \(2s-2\) edges. A cut of at least four suffices in the multigraph. A singleton is immediate, its complement loses at least one loop, and the whole set loses both. For primes through 19 replay tests all subsets. The graph contains a cycle. For clarity, the edge inequality suffices by this short exchange argument. Pack two edge-disjoint forests with maximum total size. From an unused edge start a search. From a reached edge outside a given forest, succeed if it can be inserted, else reach every edge on the unique forest path between its ends. A shortest success path permits augmentation backwards, first inserting its last edge and then replacing each successor by its predecessor. Each needed original forest path is still present at replacement, since deleting any of its edges at a later position on the search path would give a shortcut. The resulting forests remain acyclic and finally disjoint. If there is no success, in the reached-edge component containing the initial edge both forests connect all its vertices using reached edges, by the search rule. Together with the unused edge this violates the inequality.

[P][C] Degeneracy is 2 below \(p=23\) for \(q=3\), respectively below \(p=17\) for \(q=5\), and 3 thereafter. The maximum degree is 4 except at \((q,p)=(3,5),(5,7)\) where it is 3 and \((5,3)\) where it is 2. Small cases are checked by peeling. For larger primes delete
\[
 X_3=\{0,-1,-1/2,-1/4\},\qquad X_5=\{0,-1/3\}
\]
respectively. The exterior neighbors, counting each simple crossing once, are
\[
 (1/2,-1/3,-2,-2/3,1/8,-1/8),\qquad
 (1/2,-1/5,-1/6,-2/3).
\]
In each case these are distinct degree-four vertices. To check, the only possible defects outside the deleted set from equating two of \(A,A^{-1},B,B^{-1}\) are \(1,2\) or \(-1/4,-1/8,-1,-2\), respectively. Cross-multiplication gives no collision in the stated ranges. This leaves minimum degree three. Connectivity and the fixed-point defects rule out a 4-core. The two fixed points peel immediately and in the first case \(-1/2,-1/4\) peel next, so the remaining set is exactly the 3-core.

[P][C] Except at \((3,5)\), a triangle forces \(\chi,\chi_f,\chi_\ell\ge3\). For \(p>3\), take \(x,Ax,A^2x\) with \((8-q)x=4\), so \(BA^2x=x\), and for \(p=3,q=5\) the translation gives a triangle. At \((3,5)\) there is just a square with a pendant edge, all three numbers 2. The upper bound is 4 by peeling. Through \(p=257\) both \(\chi\) and \(\chi_f\) attain these lower bounds, as does \(\chi_\ell\) through 43. Also \(\chi'=\Delta\) through 257 except the triangle at \(p=3\) requiring 3. The certificate directly verifies every returned vertex and edge coloring (including the small augmented graphs). Deterministic tie-breaking in the conflict search is merely a witness generator.

[P] In general \(\Delta\le\chi'\le\Delta+1\). For completeness inductively color all but \(uv_0\) with \(\Delta+1\) colors. Extend a sequence of distinct neighbors \(v_0,\ldots,v_k\) of \(u\) greedily with the color on each new spoke missing at the previous neighbor. Take \(\alpha\) missing at \(u\), \(\beta\) missing at \(v_k\). If \(\beta\) is missing at \(u\), shift spoke colors one position back and use \(\beta\) at the end. Otherwise \(uv_j\) bears \(\beta\) for some \(j\ge1\) by maximality. Both \(v_{j-1}\) and \(v_k\) miss \(\beta\). Interchange the two colors in the component of \(v_{j-1}\) in their two-color subgraph if it avoids \(u\). Otherwise interchange in the component of \(v_k\), which must avoid the path from \(u\) to \(v_{j-1}\). In each case shift spokes up to the chosen vertex and finish with \(\alpha\). All needed missing colors persist, including \(\beta\) at \(v_{j-1}\) when the longer shift is used.

[P] An order test also gives an edge coloring beyond the tables. When both nonidentity multipliers \(1/2,q/2\) have even order, both permutations off their fixed points are unions of even cycles. Alternate two separate pairs of colors and then simplify. This gives \(\chi'=4\) whenever \(\Delta=4\) under this order condition.

**List certificates.** [P] For a graph with ordered vertices form \(F=\prod_{i<j,ij\in E}(x_i-x_j)\). A nonzero coefficient of \(\prod x_i^{b_i}\) proves colorability from arbitrary lists of sizes \(b_i+1\). Give distinct colors distinct rational names. Sum evaluations over the Cartesian product with weight \(\prod_i\prod_{s\in L_i\setminus\{x_i\}}(x_i-s)^{-1}\). Interpolating in one variable gives 0 below its designated degree and 1 at that degree. Total degree therefore makes this sum the coefficient. A nonzero summand is proper. For the modular graph use as \(b_i\) the number of distinct retained spokes generated at \(i\), scanning vertices in increasing order and \(A\) before \(B\), retaining the first copy only. This is at most two.

[P][C] For CF1, start with the 2-degenerate prefix through 7. Extend over complete levels \([m,2m)\), \(m=8,16,\ldots,512\). Each even vertex loses at most one list color from its halving parent and the first loses at most one more across the level boundary. Take \(b_m=0\), 1 at other even labels and 2 at odd labels. Their sum equals the level edge count \(3m/2-1\). Replay computes nonzero residues modulo \(2^{32}\) in the 'level' and 'sch' rows of `color`. Each edge bit chooses its lower endpoint when one, higher when zero, the latter with sign minus. Each vertex array accepts exactly \(b_i\) choices of that vertex with the corresponding local sign. Contract neighboring arrays by summing over shared bits and multiplying entries. Induction on contractions proves the final scalar is the required coefficient. Only unsigned modular operations are used for this scalar.

[P] A single Gray level even admits a polynomial-size contraction schedule. For every leading prefix length \(j\), group all blocks of labels whose prefixes lie in one orbit under the \(j\)-bit Gray permutation. These partitions refine with \(j\). Orbit length is at most \(2j\) since \((I+R)^{2^k}=I+R^{2^k}\). Gray edges never leave a group and fewer than \(4j\) path edges cross its boundary. Each group has at most two children since a lifted orbit projects onto the entire parent orbit. Start with the full-length orbits, each on \(O(\log m)\) vertices, by brute force and contract siblings upwards. Every step sums over only \(O(\log m)\) binary indices. Replay instead uses a greedy order over the tested range.

[P] **Exact finite criteria outside the tables.** Write \(I_J=\sum_{S\text{ independent in }J}\prod_{i\in S}x_i\). For an unresolved 3 versus 4 list test on \(n\) vertices, take the minimum of
\[
 [x_1\cdots x_n]\prod_{B\subseteq V} I_{J[B]}^{u_B}
\]
over nonnegative integer counts with \(\sum u_B\le n-1\) and \(\sum_{B\ni i}u_B=3\) for every vertex. Positivity is equivalent to 3-choosability. Each factor is one color with support \(B\). If a bad assignment uses at least \(n\) colors, take a vertex subset with maximum positive deficiency (size minus union of lists), which exists by the distinct-representative criterion. Outside it distinct representatives avoiding that union exist by maximality, so this subset itself is bad and the other lists can be copied from within it. The representative criterion follows by growing alternating paths from an unmatched vertex in a maximum matching. All reached colors are matched into reached vertices, fewer colors than vertices, unless the matching covers all vertices. Ordinary \(k\)-colorability is the single test with \(I_J^k\), and edge colorability uses the line graph instead. Fractional optima on finite graphs are rational by enumerating vertices of the covering polytope truncated at weight one per set, which loses no optimum.

[H] The finite criteria do not settle universal stabilization at the lower values for CF1 or all-prime colorings of the simple modular graphs. In particular coloring each even dyadic level monochromatically can overlook that an odd label also meets its double. For every integer augmentation the infinite fractional and ordinary numbers equal 3 [P], since a nested sequence of extendible finite colorings exists by the infinite pigeonhole principle, and the triangle persists. The same compactness gives CF1 ordinary number in \(\{3,4\}\), with fractional number in \([3,4]\).


## 171.2 A common partition theorem for the entropy and extremal limits

[P] Use natural logs with \(\log 0=-\infty\). For the integer graphs (dyadic, bare and fused) take \(N\to\infty\). For CF1 take any sequence with \(N/H\to s\in[1,2]\), \(H\) a power of two tending to infinity. For modular graphs take primes tending to infinity at fixed \(q,d\), excluding divisors of \(2qd\). In each case we have the following results.

* Every isomorphism invariant additive on components with bounded change under one edge edit has a per-vertex limit. Examples include independence, matching, and the logs of spanning forests, acyclic orientations on loopless graphs, and proper color counts at palette size \(Q>\Delta\) (maximum degree bound).
* The same holds for the log of the number of subgraphs spanning and connected **in each component**, thus for \(T(1,2)\). In fact all \(\log T(x,y)\) for fixed real \(x,y>1\) converge after normalization, as does \(\log T(2,1)\). The Tutte results at these arguments apply also with the modular edge copies and loops. The acyclic count there is zero.
* The limits for these examples are effective at computable phases and weights. They are independent of \(d\) in the bare integer and modular cases. Successor edges can break this independence.

[P] **Proof by random cuts.** An edge is a restriction of a generator from a finite list of invertible affine transformations on an ambient field. For integers use the rationals and for primes the finite field. Include the needed maps from \(X+1,X/2,(qX+d)/2\) and inverses. At each vertex \(x\) form the multiset \(F x\) with
\[
 F=\{u X+b:\ u=2^i q^j,\ -K\le i,j\le K,\quad b\in (2q)^{-K-2}[-B,B]_{\mathbb Z}\}.
\]
Use formal multiplicity even on reduction. For each generator \(g\), \(Fg\) and \(F\) agree to proportion \(1-O(1/K)\) by first taking \(K\) large and then \(B\) large. Indeed composition shifts exponent boxes by bounded amounts and the translations by boundedly many grid positions for fixed \(K\). For bare integer graphs use the grid multiplied by \(d\).

Replace multiplicities by labels \((y,j),1\le j\le\mathrm{mult}(y)\). Give distinct labels independent continuous priorities, shared everywhere, and group vertices by the label of least priority. Adjacent vertices have common minimum except with probability \(O(1/K)\), by counting the symmetric difference in their union. A label is used at most \(|F|\) times by injectivity. Delete edges crossing groups. The expected number cut is \(O(n/K)\) for \(n\) vertices. Components have size at most \(|F|\).

[P] For CF1 identify bits with polynomials in \(z\), in the field of rational functions over the two-element field. The odd move is \(((1+z)X+1)/z\). Discard successor edges toggling more than \(J\) low bits, costing \(O(n2^{-J}+1)\). The remaining list is finite, including inverses. Take slopes \(z^i(1+z)^j\) in the same box and for \(b\) take the finite vector space spanned by all products of a box slope with a generator translation. Now the translation sets agree exactly at overlapping slopes.

[P] **Computing local averages.** For fixed boxes inspect a ball of radius \(|F|+1\), including all equalities among candidate labels in it. Average over the finitely many priority orders. In the integer case each path tests congruences and interval endpoints \(aN+O(1)\) with rational \(a\), and compares affine forms. Nonidentities cost at most one root per equality. Congruences are counted by a common modulus. In a bare graph all constants scale by \(d\), a unit at both 2 and \(q\), so residue frequencies and identically equal paths are unchanged. In the modular case distinct rational forms coincide at most once outside finitely many primes. This gives also the rooted Cayley limit, since the surviving equalities are precisely the group identities. Scaling removes \(d\) there.

In the polynomial case all integrality, parity and truncated carry tests are congruences modulo a fixed \(z^a(1+z)^b\) after clearing divisors. Equalities of distinct forms cost at most one input each. For clipping inspect \(l\) leading bits at scale \(H\), obtainable by division from above in Laurent series at infinity with a bounded additional number of bits. Ambiguity in comparison with \(sH\) costs \(O(2^{-l}H+1+|N-sH|)\) inputs per test by injectivity on integral outputs. Leading blocks and residues are independent before clipping for large \(H\) because in each complete leading block the free low polynomial runs uniformly modulo the fixed monic divisor. This gives an arbitrarily small truncation error. The same fixed-radius assertions without labels hold by letting \(J\) grow, since each deleted edge affects only boundedly many roots.

[P] Sum a component statistic divided by its size at each root. For bounded edit cost the expected error per vertex tends uniformly to zero as the boxes expand. Adding one edge multiplies forest and loopless acyclic counts by a factor in \([1,2]\) by restriction and extension (take a topological ordering). For \(Q>\Delta\) after conditioning off one endpoint the fraction retaining a proper coloring is at least \(1-1/(Q-\Delta+1)\). The rank expansion for \(x,y>1\) changes by a bounded factor on inserting one edge, since each exponent changes by at most one for each choice of that edge.

For componentwise connected counts, write \(k\) for the number deleted and \(m\) for the original edge count. Every solution after deletion extends injectively by restoring all deleted edges. Conversely a restricted original solution can be repaired by adding at most \(k\) retained edges within components. Recording those repairs and original cut bits bounds the ratio by \(2^k\sum_{j\le k}\binom mj\). Its log is \(O(k\log(e(m+1)/k))\) for \(k>0\), by the binomial theorem with parameter \(k/m\). Concavity gives vanishing normalized expected error. ∎

### A wired boundary theorem for modular orientations and flows

[P] For both versions of the modular graph, \(n^{-1}\log T(0,2)\) has a common finite limit. So does \(n^{-1}\log F(k)\) for every sufficiently large **fixed** integer \(k\). The threshold below is constructive and need not be minimal.

[P] First there is a constant \(L(q)\) such that every edge lies on a cycle of length at most \(L\) for all sufficiently large primes, even after simplification. Normalize \(d=1\). In the rational affine group generated by \(A=X/2,B=(qX+1)/2\), translations form a nonzero additive subgroup \(D\) stable under division by 2 (use the commutator and conjugation). In its left Cayley graph and on each rational orbit, a set with finite edge boundary is finite or cofinite. Indeed its indicator changes only finitely often under each fixed group element, by telescoping a word. Along lines of any fixed nonzero translation \(t\) there are only finitely many changes in total. The two tail values on a line must agree. Otherwise translating by all \(t/2^j\) gives infinitely many different lines with the same discrepancy. Thus the indicator is constant on lines up to a finite exceptional set. Any translation in \(D\) preserves these constants by the same finite-change argument. The resulting constants on \(D\)-orbits agree under both generators by normality, hence agree by transitivity. Every such orbit is infinite. No finite proper nonempty set can have just one simple boundary edge. A generator crossing the cut has to return by a distinct edge because neither generator has a two-cycle. This proves absence of bridges.

Find a finite simple cycle for each generator edge at the Cayley identity. The same words applied to a variable root give simple cycles except at a finite list of rational roots of affine equalities and finitely many bad primes. At each exceptional rational root find a finite simple cycle for each nonloop edge using the preceding orbit argument. These preserve all required inequalities outside finitely many primes. This finite breadth-first search gives \(L\), enlarged to include loops and parallel pairs.

[P][C] In fact one can take \(L=10\) at \(q=3,\ p>93\) and \(L=12\) at \(q=5,\ p>1379\). Thus the flow conclusion applies already at \(k\ge11,13\), respectively. The **cycles** certificate uses a second path with the same endpoints as each generator edge, with uppercase direct letters and lowercase inverses. It verifies distinct generic affine vertices and lists all rational roots where a pair coincides. At each root it verifies a replacement path with distinct vertices or an empty path for a loop. The prime cutoffs dominate the denominators of the exceptional inputs and the absolute numerators of nonzero slope differences, constant differences for equal slopes, and all pairwise differences on the replacement paths. All other denominator factors divide powers of \(2q\). This suffices for specialization, with no primality or factorization assumptions beyond those stated.

[P] Partition as above, and wire all endpoints of crossing edges into a single vertex, keeping **every** edge, even induced loops. With no cut leave the graph alone. On the wired graph log counts are sums of local component contributions (each piece has its own marked vertices identified, crossing edges are loops). Indeed a circulation conserves at the common vertex on each piece separately, and a directed cycle can be split there. A totally cyclic orientation supports a real circulation positive on its arrows by summing cycles, and conversely such a circulation splits into cycles by following positive flow and subtracting directed cycles until empty. Wiring preserves such circulations and preserves nowhere-zero flows. It therefore gives an upper bound.

To bound the cost of unwiring take a maximal net of points at pairwise distances greater than \(2R\). Its radius-\(R\) balls are disjoint, and apart from \(O_R(1)\) exceptions each contains at least \(2^R\) points. Indeed the positive words of length \(R\) give distinct maps. After multiplying the intercept by \(2^R\), an odd letter at position \(i\) starting at zero contributes \(2^i q^{\#\text{ later odd letters}}\). First difference wins modulo \(2^{i+1}\) if total slopes agree, and different slopes are already distinct. Connect net points by a tree with links of length \(\le4R+1\) using the covering property and connectedness (a nonzero translation acts transitively modulo \(p\)). Join each marked vertex to the net. Thicken every used edge by a short cycle as above. The connected subgraph obtained has
\[
 b=O(LR(n2^{-R}+k_c+O_R(1)))
\]
edges for \(k_c\) cuts.

Fix any wired solution off this subgraph. The imbalances for extension sum to zero on it, so solve on a tree by leaf elimination. Over the reals perturb by a generic combination of the covering cycles to make all entries nonzero, keeping the outside signs. Over \(\mathbb Z/k\) add a multiple of each covering cycle in turn. When a cycle is processed avoid zeros on edges it covers for the last time. At most \(L\) multiples are forbidden, so \(k>L\) suffices. Thus the ratio of counts is at most \(2^b\) or \((k-1)^b\). Positivity follows also by applying the cycle procedure to the whole graph. With \(R\) fixed take the cut fraction arbitrarily small and then increase \(R\). The local wired sums have limits by the same finite inspection, and agree in the simple and raw limits since their marked local pictures agree away from bounded exceptions. ∎

### Strict oscillations for the carry-free fusion graph

[P] CF1 entropies of forests, acyclic orientations and connected spanning subgraphs **all fail to converge**. Their cluster sets are nondegenerate closed intervals by boundedness and \(O(\log N)\) change of the logs per vertex insertion. Chromatic entropy fails to converge at every \(Q\ge4\).

[P] Compare the consecutive additions of the halves of \([H,2H)\), \(H=2^h\) large. Gray flips the second leading bit and preserves the first. In the first half each new vertex has the preceding path edge and, for even labels, its doubling edge. Thus forests and acyclic orientations multiply by at most \(2^{3H/4}\). In the second half each vertex has its path edge and **one** earlier doubling or outgoing Gray edge. Half also have an incoming Gray edge, since parity of inverse Gray is bit sum modulo two. These edges are distinct. Gray joins different halves, a Gray two-cycle would require \(x\) shifted right twice to vanish, and Gray of \(3H/2-1\) is \(7H/4\), avoiding coincidence at the path boundary. Thus the earlier degrees are 2 and 3 equally often. At degree \(a\) one can extend a forest in at least \(1+a\) ways by adding at most one edge, or an acyclic orientation in as many ways by inserting the vertex at each cut of its earlier neighbors in a topological order. The second log increment per added vertex is at least \(\log\sqrt{12}>\log\sqrt8\). For connected counts there are at least \(2^a-1\) extensions, hence an increment at least \(\log\sqrt{21}>\log4\), whereas overall entropy is at most \(\log4\) by the edge count. A common limit would force both increments per vertex to equal that limit.

For colorings the first increment per vertex is at least \(\log\sqrt{(Q-1)(Q-2)}\) by greedy extension. In the second half, even retaining just one fixed earlier anchor outside that half per vertex gives a path with lists of size \(Q-1\). Prefix counts satisfy \(b_i\le(Q-2)b_{i-1}+b_{i-2}\), as at most \(b_{i-2}\) prefixes end with the next banned color. The positive characteristic root is strictly below \(\sqrt{(Q-1)(Q-2)}\) for \(Q\ge4\) by substitution. This separates the increments again. ∎

[P] For all simple graphs at any admissible palette, additional bounds are
\[
 \max\left(1,\prod_i(Q-a_i)_+\right)\le P(G;Q)\le Q^{c}(Q-1)^{n-c}
\]
with earlier degrees \(a_i\) in any ordering, \(c\) components, by greedy coloring and a spanning forest. For a 3-colorable graph and \(Q\ge4\), splitting the largest color class gives also \((Q-2)^{\lceil n/3\rceil}\) as a lower bound. [H] These estimates leave some small-palette limits and small-flow spectra open.

[P] **Reflection refinement.** For fused integer graphs changing \(d\) to \(-d\) preserves all these limits. Reflect the root residue modulo the common modulus, interchange the two successor directions and negate every translation in \(F\). Affine slopes and macroscopic clipping tests are unchanged, all intercepts reverse and every equality and congruence is preserved. Keep the macroscopic coordinate fixed. This couples the finite marked calculations, even though reflection itself leaves the positive interval.

## 171.3 Independence, matching and the theta function

[P] All graphs in this section are simple. Use the convention
\[
 \vartheta(X)=\max\sum_i |\langle c,u_i\rangle|^2,
 \quad \|c\|=\|u_i\|=1,\qquad u_i\perp u_j\quad(ij\in E).
\]
Real vectors suffice here. The Gram matrix has order at most \(|V|+1\), so this is a compact optimization in bounded dimension. Taking the handle \(c\) on an independent set and mutually orthogonal auxiliary directions elsewhere gives \(\alpha\le\vartheta\). Each edge costs at most one in the sum. Thus \(\vartheta\le |V|-\nu\). The parameter adds across components by identifying their handles and using orthogonal complementary spaces. It changes by at most one per edge insertion, by sacrificing one endpoint to a new orthogonal direction.

### Leaf reduction and exact spectra

[P] The following formulas give arbitrary-box answers for **bare** \(G_N\), even with unknown cycles. While a leaf exists, pair it with its neighbor and delete both. Keep isolated vertices aside. A maximum matching can use the pair by exchange. A largest independent set can take the leaf instead of its neighbor. Theta decreases by precisely one, by the edge bound and the induced disjoint union of the leaf with the remainder. The simple graph of a partial function is a pseudoforest since each internal edge uses a distinct source, so the residue consists of isolated points and cycles. Let \(b\) count residual odd cycles and let \(L\) list their lengths with multiplicity. Then
\[
 \alpha=N-\nu-b,\qquad
 \vartheta=\alpha+\sum_{l\in L}
 \left(\frac{l\cos(\pi/l)}{1+\cos(\pi/l)}-\frac{l-1}2\right).
\]
Each cycle contributes \(\lfloor l/2\rfloor\) to matching and independence. For even cycles these bounds squeeze theta. For an odd cycle the adjacency eigenvalues are \(2\cos(2\pi j/l)\), by applying the matrix to the cyclic Fourier vectors. For any \(d\)-regular graph with smallest eigenvalue \(-s<0\), put \(v_i=\langle c,u_i\rangle u_i\), \(w_i=\|v_i\|^2=\langle c,v_i\rangle\). Applying the spectral lower bound to each coordinate perpendicular to the constant vector in vertex space gives the Hoffman bound
\[
 0=\sum_{ij}A_{ij}\langle v_i,v_j\rangle
 \ge (d+s)\|\sum_i v_i\|^2/|V|-s\sum_i w_i,
 \qquad \vartheta\le |V|s/(d+s),
\]
by projection on \(c\). For the odd cycle take \(u_j=\sqrt w\,c+\sqrt{1-w}\,e_j\) with \(e_j\) on a perpendicular unit circle at angles \(j(\pi-\pi/l)\), \(w=\cos(\pi/l)/(1+\cos(\pi/l))\). Consecutive vectors are orthogonal and the bound is met.

[P] A linear implementation removes incoming branches first. A vertex is **blocked** if at least one child is free (unblocked). Match it to one such child. Other free children become isolated. This is exactly leaf reduction. Delete self-loops and process zero-indegree vertices in a queue. On the remaining directed cycles, blocked vertices use their off-cycle children. Runs of free vertices then yield their path matchings. Count an odd cycle only when it is entirely free. A free two-cycle supplies just one edge. Removing the successor path *by provenance*, retaining coincident dynamical edges, therefore gives these bare formulas. If instead deleting every edge of length one, apply the same algorithm after dropping those arrows. This changes only boundedly many arrows for these maps, since \(|T(x)-x|\) grows on both affine branches and the following argument covers CF1. For odd inputs, adjacent labels differing by one have XOR \(2^j-1\), so \(x\mathbin{\rm xor}T(x)=\lfloor x/2\rfloor=2^j-1\) forces \(x=2^{j+1}-1\), whose Gray image is \(2^j\). Only bounded \(j\) work.

[P] For \(D_N^+\), all odds are independent and the successor path gives
\(\alpha=\vartheta=\lceil N/2\rceil\).
Both \(D_N^+\) and **every** \(G_N^+\) have \(\nu=\lfloor N/2\rfloor\), by alternating successor edges. For the doubling graph alone, without successors, write \(H_j=N/4^j\). Match each even \(z\in(H_j/2,H_j]\) to \(z/2\), from the top down. This is leaf reduction, leaving precisely the odd labels in these upper halves isolated. Its matching size is \(N/3+O(\log(2N))\) and \(\alpha=\vartheta=N-\nu\).

### Exponentially convergent bare densities and a strict multiplier gap

[P] On the integer maps let \(m_q=\lim\nu(G_N)/N\). Then
\[
 \lim\alpha(G_N)/N=\lim\vartheta(G_N)/N=1-m_q,\qquad
 \frac7{20}\le m_5\le\frac{311}{800}<\frac{32}{81}\le m_3\le\frac49 .
\]
In particular all three tripling offsets agree in the limit. Here is an effective rational formula independent of the partition theorem. At a uniform root \(y\), unfold incoming arrows to depth \(r\), assign boundary vertices free, and compute the blocked indicator upwards. Let \(M_r\) be its limiting mean. To compute it, take a uniform residue of \(y\) modulo \(q^r\) and independent uniform \(t=y/N\) on \((0,1)\). Use child rules \(2y,(2y-d)/q\), the latter when integral (hence odd). Track real coordinates by multipliers \(2,2/q\), discarding exits from \((0,1]\). Each division spends one digit of precision. Integrate on intervals split by the finitely many rational cutoffs. This is the limiting computation since fixed-length affine offsets alter endpoints by \(O_r(1)\) labels, and residues equidistribute on each interval. Omitting loops changes a negligible set. Scaling residues by \(d^{-1}\) removes the unit offset.

[P] Let \(B_r\) be binomial with parameters \(r,1/2\). One has
\[
 |M_r-m_3|\le(27/32)^{r/5}+\Pr(B_r>3r/5),\qquad
 |M_r-m_5|\le(2^{20}/5^9)^{r/20}+\Pr(B_r<9r/20),
\]
using the matching \(q\) in \(M_r\). Indeed, only roots with an incoming walk of length \(r\) can be unresolved. These include cyclic vertices. The discrepancy between matching and the truncated sum on that set is at most its size by the queue algorithm. Each parity word occurs in one residue modulo \(2^r\), since each branch loses exactly one bit and is invertible on the remaining bits. Tripling paths outside the displayed tail end below \(N(27/32)^{r/5}+O_r(1)\). Quintuple paths outside the tail must *start* below \(N(2^{20}/5^9)^{r/20}+O_r(1)\) to remain in range. Count exceptional starts once each. Both tails decay exponentially by applying Markov to \(z^{B_r}\) with \(z\) just above or below one, since \((1+z)/(2z^a)\) has derivative \(1/2-a\) at one. Hence upper and lower limits coincide and cyclic vertices have density zero. This also proves the independence and theta limits.

[P] For the strict gap, start with the doubling matching above. Describe positions in units of \(H_j\), ignoring boundedly many boundary labels per band (trim the endpoints by a fixed large constant to absorb all offsets).

* At \(q=3\) match odd \(x\) in \((1/2,2/3)\) to odd \(T(x)\) in \((3/4,1)\), gaining \(H_j/24+O(1)\). Also take odd \(x\in(16/27,2/3)\) with \(z=T(x)\) even, \(y=z/2\) odd and \(w=T(y)\) odd. Replace \(zy\) by \(xz,yw\). Here \(w\in(2/3,3/4)\), and the congruences select exactly one class modulo 16 since \(3x+d=4y\) with \(y\) in one odd class modulo four. These disjoint augmentations gain another \(H_j/216+O(1)\). Injectivity on each branch and the indicated ranges separate all endpoints. Summing gives \(1/3+(4/3)(1/24+1/216)=32/81\). Odd sinks above \(2N/3+O(1)\) outside the odd-image class \(2x\equiv d\pmod3\) are isolated, a fraction \(1/9+o(1)\).
* At \(q=5\) use odd \(x\in(1/5,1/4)\) with odd image in \((1/2,5/8)\), gaining \(H_j/80+O(1)\). The source lies in the next band's unmatched set, above that band's target range. Conversely odd labels above \(N/2\) outside the odd-image class are isolated, a fraction \(1/5+o(1)\). Additionally take odd \(y/N\in(1/4,2/5)\) with odd \(T(y)\) and neither \(y\) nor \(2y\) in the image class modulo five. Then \(2y,y,T(y)\) form a whole three-vertex component, since \(T(y)>N/2\) is a sink and the odd preimage is unique. These disjoint components have density \((3/20)(1/4)(3/5)=9/400\) per vertex, by the coprime congruences. Each leaves one unmatched. Hence \(m_5\le(1-1/5-9/400)/2\).

### Carry-free instability of the bare graph

[P] Write \(H=2^k\), \(k\ge2\). The bare CF1 graph is a forest. Degrees in the polynomial coordinate never increase, and a cycle would have solely odd steps. In the coordinate \(u=x+1\) over \(\mathbb F_2[t]\), an odd step multiplies by \((1+t)/t\), precluding a return unless \(u=0\). The loop at 1 is omitted. Consequently \(\alpha=\vartheta=N-\nu\). There are separated limits
\[
 \nu(G_{3H/2-1})=H/2-\mathbf1_{2\mid k},
 \qquad \frac{271}{576}\le\lim_{k\to\infty}\nu(G_{H-1})/(H-1)\le\frac{283}{576}.
\]
For the first formula, the added half-shell has leading bits 10. Its labels are all free, since odd Gray arrows toggle the second leading bit and there are no even children. In the shell below, every 10 is blocked by its double, every 11 is free because any odd child is blocked. Descending each further shell swaps these roles by the same argument. Summing half-shell sizes and accounting for the child 2 of root 1 gives the formula.

[P] For the second, call a vertex with two free children a collision. Each collision leaves one free child unmatched, and the root contributes one extra if free. Set \(s=1+t\) and let \(v\) denote the valuation at \(s\) of \(u=x+1\). In depth \(h\) below the full top shell, the even child has coordinate \(E(u)=tu+s\) at depth \(h-1\) if \(h>0\). The odd child exists for \(v>0\), with coordinate \(tu/s\) at depth \(h\), away from the root. The limiting blocked and collision probabilities at fixed depth exist. Indeed the low \(s\)-digits are uniform in each full shell as its length grows, by polynomial division. For independent fair infinite digits the recursion terminates almost surely, because consecutive divisions by \(s\) are finite except at zero, each fixed composition has at most one preimage of zero, and the number of even moves is bounded. A finitely branching recursion without infinite paths is finite (otherwise repeatedly choose an infinite subtree). Truncating the computation to finitely many digits therefore approximates its law with arbitrarily small error, also for all sufficiently large finite shells. Summing by the shell weights \(2^{-h-1}\) proves existence.

[P] At depth zero the blocked status is \(v\bmod2\). For \(v=0\) it is \(h\bmod2\) since \(E\) preserves units. No odd depth admits a collision. For \(v=1\) the odd child is then blocked. For \(v>1\), \(E\) has valuation one at even depth and is blocked by its unit odd child. At depth two only \(v=1\) can collide. For \(v=2\) the odd child is blocked, and for \(v>2\) the even child has valuation one with its own even child \(E^2(u)=t^2u+s^2\) of valuation two, thus free at depth zero. Conditional on \(v=1\), the odd child is free and \(E(u)\) is uniform in \(s^2\mathbb F_2[[s]]\). Its valuation \(j\ge2\) has probabilities \(2^{1-j}\). At depth one a vertex of valuation one is free with probability \(1/3\) since its odd child is blocked at depth one and its even child must have odd valuation at depth zero. For valuations above one the even child at depth zero is blocked, so status alternates down the odd chain to valuation one. The unit part remains uniform. Thus the probability of freedom given \(j\) is \(2/3\) for even \(j\), \(1/3\) for odd \(j\). The depth-two collision probability is \((1/4)((2/3)^2+(1/3)^2)=5/36\). All remaining even depths from four on have total weight \(1/24\), proving the bounds by \(N-2\nu=\#\text{collisions}+O(1)\).

### A strict loss from the successor path

[P] For integer fusion graphs, the partition theorem of this report gives limits \(a_{q,d}=\lim\alpha/N\) and \(t_{q,d}=\lim\vartheta/N\). We obtain
\[
 \frac{q}{2(q+1)}\le a_{q,d}\le\frac12-\frac1{8q},\qquad
 a_{q,d}\le t_{q,d}\le\frac12-\frac1{192q}.
\]
[P] By the sign symmetry of the marked partitions, \(a_{3,1}=a_{3,-1}\) and \(t_{3,1}=t_{3,-1}\). For CF1 the respective bounds are \(1/3\le\liminf\alpha/N\le\limsup\alpha/N\le17/36\) and \(\limsup\vartheta/N\le1/2-1/576\). Neither normalized parameter converges for CF1.

[P] First restrict to odd vertices. On integer maps their induced graph consists of paths since these arrows strictly increase away from ignored loops, with indegree and outdegree at most one. Let \(A_j\) count directed walks of length \(j\) there, including singletons at zero. Independence equals \(A_0-A_1+A_2-\cdots\), by summing on each path. The truncation error is at most the next term. For fixed \(j\), requiring \(j+1\) odd labels selects one residue modulo \(2^{j+1}\) and the cutoff is \((2/q)^j N+O_j(1)\), up to bounded exceptions. Hence \(A_j/N\to1/(2q^j)\), giving the lower bound.

[P] In a complete CF1 shell \([H,2H)\) the odd graph also consists of paths, from injectivity of Gray and absence of cycles. The analogous walk counts divided by \(H\) tend to \(2^{-j-1}\) by the parity bijection, giving independence \(H/3+o(H)\). Summing geometrically gives \(H/3+o(H)\) over all smaller shells as well. For a partial shell ending before \(3H/2\), add all new odds. For a longer prefix, choose on each complete-shell path the more numerous of the two leading-bit classes, preferring 10 in a tie, and then restrict. A vertex of class 11 is chosen precisely when odd and both its forward and backward path lengths are even. On any fixed fractional subinterval of that half-shell the two lengths, conditional on being odd, have limiting independent tails \(2^{-j}\) at length \(j\). Indeed on \(u=x+1\) these lengths are respectively the valuation at \(t\) minus one and the valuation at \(1+t\). The two coprime polynomial residues are independent in the limit by division on complete blocks of low bits. Thus the chosen fraction there is \((1/2)(2/3)^2=2/9\). Removing the missing upper interval loses at most \(2/9\) of its length plus \(o(H)\), by first using a finite grid of fractional endpoints and then refining. This proves the asserted uniform lower bound.

[P] Count \(m\) arrows between odd labels, omitting loops and labels within a fixed bounded distance of either endpoint to make the windows below fit. On the integers \(m/N\to 1/(2q)\). CF1 has \(m/N\ge1/6-o(1)\). The shells below \(H\) contribute \(H/4+O(1)\). The additional \(L\) labels after \(3H/2-1\), if any, contribute \(L/4+O(1)\) outgoing to and \(L/4+O(1)\) incoming from the first half of this shell. The outgoing count is one class modulo four. Incoming targets are odd labels of odd digit sum, exactly one per aligned block of four, since \(ty+1\) is divisible by \(1+t\) precisely for those labels among the odds. The cutoff changes these estimates by bounded amounts.

[P] For the integral upper bound, if necessary reflect labels by \(n\mapsto -n\) so odd-to-odd emitters are \(3\bmod4\). This preserves doubling and path adjacency. Group the path into pairs indexed by \(j\), with members \((2j,2j+1)\), leaving at most two endpoints. An odd label \(x=2j+1\) is forced in an independent set if every pair in the following window contributes one vertex.
\[
 j=2i+1:\ \{2i+1,2i,i\},\qquad
 j=2i:\ \{2i,2i-1,2i-2,i-1\}.
\]
Indeed if \(2j\) is selected, path adjacency propagates the even choice backwards through the consecutive pairs. This selects the doubles of both members of the last listed pair.

[P] Each counted arrow demands an empty pair in at least one endpoint's window. An empty pair at index \(l\) occurs among the consecutive indices of windows for at most three odd labels. If \(l=2k\) they are \(4k+1,4k+3,4k+5\), and if \(l=2k+1\) only the last two. It occurs as last listed index for \(4l+3,4l+5\). Each group has at most one emitter and, on the integers, at most one target, since targets are spaced by \(2q\). For CF1 each group has at most two targets since any three consecutive odd labels contain a pair \(4b+1,4b+3\) of opposite digit parity in the original coordinates. Thus an empty pair accounts for at most four arrows for integers and six for CF1, giving the claimed bounds.

[P] For theta, use positive labels and the vectors above. Write \(d_j=1-w_j-w_{j+1}=\|c-v_j-v_{j+1}\|^2\) and \(D=\sum d_j=N-2\vartheta+O(1)\) at the optimum. For \(x\in\{4i+1,4i+3\}\) the even predecessor \(e=x-1\) is a double. The two doubles obey
\[
 \|v_{4i}-v_{4i+2}\|\le\sqrt{d_{4i}}+\sqrt{d_{4i+1}}.
\]
Project \(c=v_{2i}+v_{2i+1}+\text{error}\) onto \(v_e\) by inner product. One term vanishes by doubling and the other is bounded by the displayed difference since it vanishes against the other double. Hence
\[
 1-w_x=d_e+w_e\le\sqrt{d_e}+\sqrt{d_{2i}}+\sqrt{d_{4i}}+\sqrt{d_{4i+1}}.
\]
At most two arrow endpoints counted with multiplicity lie in each pair \(4i+1,4i+3\), by the emitter and target conditions. Each edge forces endpoint deficits summing to at least one. Summing and applying Cauchy gives \(m^2\le8m\cdot6D\), because each residual occurs at most twice as \(d_e\), twice as \(d_{2i}\) and twice among the other two roles. This proves the theta gaps.

[P] Finally, for CF1 and \(H\ge4\), adding the first half-shell \([H,3H/2)\) to \([1,H)\) increases both independence and theta by **exactly** \(H/4\). The new path gives the upper bound. All its odd labels are independent with no edges to old vertices, giving equality. A limit for either density would have to be \(1/2\), excluded above. [H] The sharp fusion constants, the effect of changing the offset from 1 to 5 at tripling and the ordering of tripling versus quintupling remain unresolved by these bounds.

### Deficiency and simple Schreier graphs

[P] In any graph the deficiency \(n-2\nu\) equals \(\max_U(o(X-U)-|U|)\), where \(o\) counts odd-order components. The lower bound follows by counting components that need to be matched out. For completeness, if the maximum is zero, \(n\) is even. Suppose a counterexample is edge-maximal. Adding edges never increases odd-component counts, so adding any missing edge produces a perfect matching. Let \(U\) be all universal vertices. If every component outside \(U\) is a clique, match one vertex of each odd clique to a different vertex of \(U\) and pair within the remaining cliques, including the unused vertices of \(U\). Otherwise take an induced path \(x,y,z\) outside \(U\) and a nonneighbor \(w\) of \(y\). Superpose perfect matchings obtained by adding respectively \(xz\) and \(yw\). The two added edges must lie on the same alternating cycle or we can avoid both by selecting the appropriate matching on each cycle. Removing the added edges leaves two even-length paths joining the two endpoint pairs, since each starts and ends with opposite matching types. Match \(y\) to the endpoint among \(x,z\) on the other path, then pair the remaining vertices along the paths. This contradiction proves the zero case. If the maximum is \(k>0\), add \(k\) universal vertices. The new order is even by parity. Deleting all added vertices satisfies the zero-case inequality by definition. Retaining one leaves a connected graph with at most one odd component and even order if nothing was deleted. Remove the added vertices from a perfect matching to finish. For a bipartite graph with parts \(A,B\), the one-sided Hall deficit is \(|A|-\nu\). Indeed an alternating search from unmatched \(A\) cannot reach an unmatched \(B\), by augmentation. Every reachable \(B\) is matched to a reachable \(A\), and reachable \(A\)'s neighborhood is exactly the reachable \(B\), attaining that deficit. The converse is immediate by counting.

[P][C] For the simple \(S_p\) with \(q=3,5\), \(p\nmid2qd\), one has \(\nu=(p-1)/2\), deficiency one. Rescale by \(d^{-1}\). For \(p>19\) apply the three-moment cut lemma in the coloring section to the original permutation multigraph. For nonempty \(U\) each remaining component requires at least four crossing incidences except singleton fixed points or their complements, which require two. At most two exceptions occur, since a co-singleton component would be alone. Hence \(4o-4\le4|U|\). For empty \(U\) use connectedness. Loops and repeated edges do not affect components. Smaller primes are covered by the exact matching search in the appendix. In the excluded offset case \(q=3,d=p=5\), the simple graph is an isolated point plus \(K_4\) by multiplication by \(3,-1\), giving \(\alpha=\vartheta=\nu=2\).

[P] Both \(\alpha/p\) and \(\vartheta/p\) tend to \(1/2\) for the nondegenerate family. Indeed every bounded ball of the limiting Cayley graph is bipartite by parity of the 2-adic valuation of the affine slope. The partition theorem leaves bounded components after deleting arbitrarily few edges per vertex. All but a vanishing fraction of vertices have bipartite balls at that fixed component-size radius. Take the larger class on each good component and pay at most one vertex per deleted edge to restore independence. The matching bound supplies the reverse inequality.

[C] The **extrema** appendix implements the queue reduction, checks the full-shell collision identity at \(k=20\), and computes fusion and modular independence by exact branching. At degree zero or one an optimal solution may take the vertex by exchange. Otherwise the two branches remove either that vertex alone or its closed neighborhood with one unit gained. The last modular column gives a deleted label for which the rest pairs perfectly, checked recursively by trying every partner of the first remaining vertex. These searches impose no extrapolation from the finite rows.


## 171.4 Short cycles and Tutte evaluations

### Short cycles detect the offset

[P][C] Write \(C_j\) for the number of unoriented simple \(j\)-cycles, with no distinguished vertex. For \(D_N^+\) and the four integer fusion graphs, in the order \(D,3{+},3{-},3d5,5{+}\),
\[
 C_3,C_4=O(1),\qquad C_5=N/2+O(1),\qquad
 C_6=N\,(0,1/3,1/3,1/6,1/10)+O(1)
\]
where the last expression lists five separate counts. Thus even the **local** fusion limit can distinguish the offsets \(+1,+5\) at fixed multiplier 3. In CF1 put \(g(x)=x\mathbin{\mathrm{xor}}\lfloor x/2\rfloor\), \(B=2^{\lfloor\log_2 N\rfloor}\), \(J=\#\{1\le x\le N:g(x)\le N\}\). Then
\[
\begin{split}
 J&=B-1+2\max(0,N-3B/2+1)\quad (N\ge2),\\
 C_3,C_4&=\log_2 N+O(1)\quad\text{each},\\
 C_5&=N/2+3J/8+O(1),\\
 C_6&=3J/8+\log_2 N+O(1).
\end{split}
\]
Consequently the joint accumulation set for \((C_5,C_6)/N\) is the segment \((1/2+t,t)\) for \(1/4\le t\le3/8\). Odd girth is 3 from \(N=4\) onward in every case by \(2,3,4\). Below that it is infinite except for \(5{+}\) at 3, by inspecting \(1,2,3\).

[P] **Common enumeration.** Use the alphabet `P p h D g G` for successor, predecessor, halving, doubling, odd image and inverse odd image. Read left to right. For a cycle, forbid cyclically adjacent inverse letters and also a letter in `D G` followed by one in `h g`. The latter would require two outgoing function edges at a single vertex. Retain one representative under rotation and reversal with inversion. A solution count rooted at this representative must be divided by its stabilizer size under these \(2j\) operations. Indeed the rooted, oriented descriptions of a simple cycle have exactly this multiplicity for the chosen word. This applies away from finitely many duplicated edge names. For integer maps, the three increasing-scale affine edge families have distinct slopes except for coincidences between an odd edge and a doubling edge at a single source value, or other isolated coincidences. More explicitly, comparing the six affine maps gives at most one equality per pair. For CF1, \(g\) preserves each binary shell and interchanges its two halves when \(B\ge2\), whereas halving changes the shell. Also \(g^2(x)=x\mathbin{\mathrm{xor}}\lfloor x/4\rfloor\). An odd \(x\) with \(g(x)=x-1\) must have \(\lfloor x/2\rfloor=1\), and \(g(x)=x+1\) would require \(\lfloor x/2\rfloor=2^{1+v_2(x+1)}-1\), inconsistent with that valuation. A bounded number of labels affects \(O(1)\) short cycles by bounded degree.

[P][C] **Integer computation.** Every prefix gives a normalized affine triple \((a,b,c)\) representing \((ax+b)/c\), with \(a,c>0\). A nonidentity word closes at at most one point. For an identity word drop those with repeated proper prefix maps, including the empty prefix. Distinct maps agree at only finitely many starts. Integrality at every prefix enforces exactly the needed branch constraints because \(q,d\) are odd. Intersect the congruences \(ax+b=0\pmod c\) to get one class modulo \(h\) or the empty set. The clipped count divided by \(N\) therefore has leading term
\[
 \frac{\min_{\rm prefixes} c/a}{h\,|\mathrm{Stab}(w)|}
\]
with \(O(1/N)\) error. The `tutte` certificate prints **every** nonzero term, after scanning respectively 19, 63, 215 and 832 representative words. Only `PPhpD` contributes at length five.

[P][C] **CF1 exhaustion.** A synchronous automaton proves that the short list of unbounded families below is exhaustive. For a word of length \(j\), read one column of \(j\) bits at a time, least significant first. For each edge use its forward direction, swapping the two bits for an inverse letter. If its source and target bits are \(a,b\), the old and new memory bits must be
\[
 (a\oplus b,\ a(a\oplus b))\quad\text{for successor},\qquad
 (a,b)\quad\text{for halving},\qquad
 (a,a\oplus b)\quad\text{for Gray}.
\]
The first is the addition carry, the other two predict the next source bit. Initialize to 1, 0, 1 respectively to enforce successor, even and odd. End at the zero vector for zero extension. Thus a transition matrix \(T\) with multiplicities counts all closed tuples below \(2^l\) by \((T^l)_{s,0}\). It may include zero and repeated vertices. Both will be addressed explicitly in unbounded families.

[P][C] On states reachable from \(s\) and able to reach zero, a strongly connected component having at most one outgoing internal edge per vertex, counting multiplicity, is an isolated noncyclic singleton or a directed cycle. With at most one cyclic component on a path, the number of paths of specified length is bounded because the entry and exit choices determine the number of full turns. The certificate computes transitive closure and reports the maximum number of cyclic components on a path as depth, flagging any internal branching separately. Depth two has exactly six words. In each, on the reachable states, the certificate verifies
\[
 T^a(T-I)^2e_0=0,\qquad (T^a(T-I)e_0)_s=1
\]
with \(0\le a\le3\), printing \(a,(T^ae_0)_s,1\) on the `affine` lines. This proves \(l+O(1)\) tuples for each such word. For \(L=2^i\) large, the following starting values realize that many tuples up to \(O(1)\), by direct substitution using \(g(L-1)=L/2\).

| word | start | simple |
|---|---:|---|
| `PhG` | \(L-1\) | yes |
| `PgpD` | \(L-2\) | yes |
| `PPPhpG` | \(L-1\) | yes |
| `PPhhGD` | \(2L-2\) | yes |
| `PhhGPG` | \(L-1\) | no, repeats \(L/2\) |
| `PhGPhG` | \(L-1\) | no, repeats a triangle |

[P] Indeed each displayed tuple has maximum between constant multiples of \(L\). The four simple words have trivial stabilizer. Taking the enclosing dyadic box shows that only \(O(1)\) other tuples can occur for arbitrary \(N\).

[P][C] The five branching cases, all with trivial stabilizer, have these complete parametrizations before clipping, ignoring bounded initial labels. Each row lists successive vertices without the closing repeat. Write \(v=g(u)\).

| word | condition | vertices |
|---|---|---|
| `PPhpD` | all \(u\) | \(2u,2u+1,2u+2,u+1,u\) |
| `PPgpG` | \(4\mid u\) | \(2u+1,2u+2,2u+3,2v+2,2v+1\) |
| `PghGD` | odd \(u\) | \(2u,2u+1,2v,v,u\) |
| `PhpgDG` | odd \(u\) | \(2u+1,2u+2,u+1,u,v,2v\) |
| `PhgDpG` | \(4\mid u\) | \(2u+1,2u+2,u+1,v+1,2v+2,2v+1\) |

[P] To check necessity use \(g(2u+1)=2v+\mathbf1_{2\mid u}\). In the second row \(g(2u+3)=g(2u+1)+1\) rules out odd \(u\) by injectivity, and for even \(u\) requires \(g(u+1)=v+1\), equivalent to \(4\mid u\) since the last Gray bit then changes from 0 to 1. The third row requires halving \(g(2u+1)\), the fourth requires odd \(u\) after decrement, and the fifth requires odd \(u+1\) and \(g(u+1)=v+1\). The same formulas give sufficiency. For large \(u\), \(u,v\) are distinct in the same shell and \(2v>u,2u>v\). In rows two and five \(u,v\) are both even. In row four \(v=u+1\) was excluded above. Thus the only remaining collision is \(2v=u+1\) in row four. It occurs exactly at \(u=L-1\) since \(2v\) lies in the next shell. It removes \(\log_2N+O(1)\) tuples.

[P] Apart from row one each range restriction reduces to \(x,g(x)\le N\) on the starting label \(x\), up to \(O(1)\) exceptions by injectivity and bounded shifts. Complete shells contribute all labels. In the final shell, once the upper half is reached, both the included upper segment and its Gray preimage in the lower half contribute equally. This gives the formula for \(J\). In either segment the counts modulo 8 are uniform up to \(O(1)\), since every aligned block of eight Gray outputs has a preimage that is an aligned block of eight inputs by invertibility from the high end. The congruence proportions for rows two through five are \(1/8,1/4,1/4,1/8\). Adding the simple depth-two terms gives the claimed counts.

### Modular cycles and girth

[P] Work over odd primes with \(p\nmid qd\), odd \(q\ge3\). Conjugating by multiplication by \(d\) reduces to \(d=1\). The raw graph has odd girth one from the halving loop. Its simplification has odd girth three except for \((p,q\bmod p)=(3,1),(5,3)\), where it is bipartite. Indeed \(x,2x,4x\) form a triangle for \(p>3\) if either \((8-q)x=1\) or \((2-4q)x=1\) is soluble. Both coefficients vanish only at primes dividing 30. For \(p=5,q\equiv3\) the graph is a square with a leaf. At \(p=3\) the second permutation is either a transposition giving a path together with halving, or a translation giving a triangle.

[P][C] For any fixed such multiplier all four densities vanish. A reduced cyclic word in \(A:x\mapsto x/2,B:x\mapsto(qx+1)/2\) and their inverses of lengths 3–6 cannot be the identity over \(\mathbb Q\). Slope one requires both exponents balanced by oddness. One letter type then occurs exactly twice, with opposite signs. Cyclic reduction forces a commutator with a nonzero power of the other, impossible since the affine maps have distinct unique fixed points and neither power is the identity. Thus each word contributes at most one start for all sufficiently large primes. The eventual counts are obtained **exactly** by solving the affine fixed-point equations over the rationals, dropping repeated vertices, dividing by stabilizers for the multigraph and deduplicating edge sets for the simplification. All these finite equality tests persist modulo all but finitely many primes by clearing denominators. The `eventual S` columns give multigraph/simple counts for \(q=3,5,7\), respectively. In particular at \(q=3\) the four eventual counts are \((4,8,22,52)\) in either convention.

### Chromatic entropy sees the sixth cycle

[P] For any **simple** graph above, write \(n=|V|\), \(m=|E|\), \(K\) for palette size and \(t=1/(K-1)\). For \(0<t\le R=2^{-14}\),
\[
 \frac1n\log\frac{P(G;K)}{K^n(1-1/K)^m}
 =-\frac{C_5}n t^4+\frac{C_6}n t^5+O\!\left(\frac{(1+\log n)^2}n\right)+E,\qquad
 |E|\le 2(t/R)^6 .
\]
In particular for every \(K-1>24 R^{-6}\), the limiting per-vertex log count for \(3{+}\) is strictly greater than for \(3d5\). The edge densities coincide by counting \(N-1\) path edges, \(N/2+O(1)\) dyadic edges and \(N/3+O(1)\) odd edges in both maps, with only bounded duplications. The gap at order five is \(t^5/6\). Existence here follows from the partition theorem. This explicit threshold is conservative.

[P] **Proof.** Color vertices independently and uniformly. The ratio inside the logarithm is the expectation of the product of \(1+H_e\) with \(H_e=(1-K\mathbf1_{\text{equal ends}})/(K-1)\). In its subset expansion, an edge set having a leaf vanishes by conditioning. A set \(A\) contributes at order at least its graphic rank \(r(A)\), since expansion over \(B\subseteq A\) gives \(t^{|A|}(-1)^{|B|}K^{|B|-r(B)}\) and nullity is monotone. A cycle of length \(j\) contributes \((-1)^j t^{j-1}\) by taking the trace of the \(j\)-th power of the matrix \(H/K\) on colors, with eigenvalues 0 once and \(-t\) otherwise. A connected leafless support of rank at most five has at most six vertices. If it lacks triangles and squares it is a cycle, since a vertex of degree at least three would have three distinct neighbors and three further distinct second neighbors. Sets meeting the short-cycle exceptions in a connected component of rank at most five have \(O(1+\log n)\) choices for that component by bounded degree. With two nontrivial components of total rank at most five both must be exceptions, and three are impossible. Thus products from the formal logarithm through degree five contribute at most \(O((1+\log n)^2)\) beyond the displayed terms, as each individual coefficient is bounded at these degrees.

[P] For the tail, measure a power series by the sum of the absolute coefficients weighted by \(R^{\rm degree}\), a submultiplicative norm. Put \(z=1/K=t/(1+t)\), of norm below \(1/8192\). Inclusion-exclusion expresses \(Z(V)=P(G;K)/K^n\) as a sum over disjoint connected vertex sets \(S\) of size at least two, multiplying weights \(z^{|S|-1}\sum_A(-1)^{|A|}\) over connected spanning subsets \(A\) on each \(S\). The sign sum has absolute value at most \(6^{|S|}\) since maximum degree is at most five. There are at most \(25^{s-1}\) connected \(s\)-sets containing a given vertex by a doubled spanning-tree walk. For every induced graph, \(Z(V)/Z(V-v)-1\) has norm at most \(1/2\) by induction. Indeed select the set containing \(v\) and bound \(Z(V-S)/Z(V-v)\) by \(2^{s-1}\) via the smaller reciprocal series. The resulting norm is bounded by \(6\sum_{j\ge1}(300/8192)^j<1/2\). Summing logs of the ratios bounds the norm of \(n^{-1}\log Z\) by \(\log 2\), and adding \((m/n)\log(1+t)\) keeps it below 2. This proves the stated tail bound and justifies the series.

### Tutte counts and an oscillating flow obstruction

[P] For a connected graph, retaining all copies if specified, set \(r(A)=n-c(A)\) with isolated vertices included in the component count. Then
\[
 T(x,y)=\sum_{A\subseteq E}(x-1)^{n-1-r(A)}(y-1)^{|A|-r(A)},\quad
 P(G;K)=(-1)^{n-1}K T(1-K,0),\quad
 F(G;k)=(-1)^{m-n+1}T(0,1-k).
\]
For colors, inclusion-exclusion forces equal endpoints on \(A\) with \(K^{c(A)}\) assignments. For flows over any abelian group of order \(k\), orient edges once and require conservation. On \(A\), choose arbitrary values off a spanning forest and solve uniquely on it by peeling leaves. Inclusion-exclusion for nonzero values gives the flow identity, including loops. At \((2,1),(1,2),(1,1)\) the surviving subsets are spanning forests, connected spanning sets, and spanning trees, respectively.

[P] For clarity, acyclic and totally cyclic orientation counts obey the same deletion-contraction recurrence as \(T\), evaluated at \((2,0),(0,2)\). Grouping subsets by use of a chosen edge proves that recurrence, with loop factor \(y\), bridge factor \(x\), and otherwise deletion plus contraction. Loops prohibit acyclicity and allow either direction for total cyclicity, with the reverse behavior for bridges. For an ordinary edge, each acyclic orientation of its deletion extends one way plus a second way exactly when its ends are incomparable, precisely the acyclic orientations of the contraction. Total cyclicity means strong connectivity in each component. Among orientations of the remaining edges that are strong after contraction, those strong before contraction extend both ways. Otherwise the condensation into strongly connected components before contraction has just one source and one sink, containing opposite ends of the chosen edge. Indeed every source and sink must contain an endpoint, and the deletion is connected. The only successful direction joins sink to source. This proves the recurrence including parallel copies.

[P][C] **Finite polynomial certificate.** The `tutte` table uses the path graphs with their indicated extra edges at 12 and 20 vertices and modular graphs with \(q=3,5\), \(d=1\), \(p=5,7,11,13\) when admissible. Suffix `s` denotes simplification, `m` keeps all edge copies. They are connected since the affine commutator is a nonzero translation. Columns `Txy`, `Fk`, `PK` have exactly the meanings above. The algorithm computes the entire polynomial. Keep the partition by connectivity on live vertices incident to seen and future edges. Introduce new endpoints as singletons, branch on omitting or including each edge, merge on inclusion if blocks differ, then forget vertices with no future incidence. Each merge increments rank, each other inclusion increments nullity. Store counts as digits of a single integer in base \(2^{m+1}\) at positions \(r(m-n+2)+\text{nullity}\). No digit can carry, and partial nullity never exceeds \(m-n+1\). The final digit sum is checked against \(2^m\).

[P] **Bridges and growth.** For \(D,3{+},3{-},\mathrm{CF1}\), vertex 1 is pendant for \(N\ge2\), so \(T(0,2)=F(G;k)=0\). For \(3d5,5{+}\) at \(N\ge4\) the exact bridgeless criterion is
\[
 N\text{ even}\qquad\text{or}\qquad q\mid 2N-d .
\]
In fact put \(M=\lfloor N/2\rfloor\). The first chord from 1 covers the first successor cut, and dyadic chords \((i,2i)\), \(2\le i\le M\), cover cuts 2 through \(2M-1\), numbering a cut by its smaller path endpoint. At odd \(N\), the last cut requires an odd chord into \(N\), exactly the divisibility test. Every chord belongs to a cycle and a path edge is a bridge exactly at an uncovered cut.

[P] On the bridgeless subsequence orient the path forward and a covering family of chords backward. One may use the first chord, dyadic chords at powers of two up to \(M\), the chord at \(M\), and the last odd chord if needed. Thus \(O(\log N)\) chords suffice. The oriented subgraph is strong since every adjacent pair now communicates both ways. All remaining orientations are free, giving
\[
 T(0,2)\ge2^{m-N+1-O(\log N)},\qquad
 F(G;k)\ge (k-1)^{m-N+1-(M-1)}(k-3)^{M-1}\quad (k\ge4).
\]
For the second inequality orient chords forward, and determine the path flow by the negative of the sum of crossing chords at each cut. Give all nondyadic chords arbitrary nonzero values. Cuts 1 and, if applicable, \(2M\) are already nonzero by uniqueness of the crossing chord. Assign dyadic chords in **decreasing** order of \(i\). At this stage cuts \(2i-2,2i-1\) both contain this chord and no smaller dyadic chord. Avoiding zero and the two possible cancellations leaves at least \(k-3\) choices. This also deals with a coincident odd and dyadic chord by counting it once as dyadic. The bounds are exponential on even sizes while infinitely many odd sizes have a bridge, so neither normalized log has a limit, even in the extended reals. For raw \(S_p\) the two permutations alone give a totally cyclic orientation and a unique nowhere-zero flow at \(k=2\), since every degree is even.

[P] **Limits along the bridgeless sizes.** The preceding oscillation has a stronger form. For each of \(3d5,5{+}\), along *all* sizes satisfying the bridgeless criterion, the normalized logs of \(T(0,2)\) and \(F(G;k)\) for each fixed \(k\ge5\) have finite positive limits. Apply the wired boundary argument of the partition theorem with the following connector for \(b\) marked vertices.

[P] In the even prefix \([1,2M]\) take the first chord and its path cycle, and the triangle \((2,3,4)\). The available pentagons are
\[
 L_i=(i,i+1,2i+2,2i+1,2i),\qquad 2\le i<M.
\]
They cover every remaining vertex. Choose one for each uncovered mark, and include all its ancestors by repeatedly taking \(i\mapsto\lfloor i/2\rfloor\) until the index is below 2. Each pentagon shares its edge \((i,i+1)\) with its parent or with the triangle. When \(N\) is odd include both edges at \(N\) and add their opposite endpoints to the marked list before this construction. This makes a connected union of cycles. At generation \(j\) at most \(\min(b+2,M/2^j)\) pentagons arise, so the cost is \(O((b+2)\log(eN/(b+2)))\) edges. The normalized expected cost vanishes with the cut fraction by concavity.

[P] Unwiring for real circulations now follows directly. Over a group of order \(k\), if \(N\) is odd give the extra two-edge path any nonzero through-flow first, as it has no other edges incident at \(N\). Solve the remaining imbalances on the even connector. Process pentagons in decreasing index, then the two initial cycles. At most four edges on each cycle are being covered for the last time because a pentagon shares an edge with a later cycle. Each such edge forbids just one additive correction, leaving a choice for \(k\ge5\). This proves the required sublinear cost of unwiring. The local limit calculation works along the entire subsequence.

[P] **A small-flow limit on raw modular graphs.** The normalized log of \(F(S_p;3)\) converges and its limit is at least \(\log(3/2)\). Indeed a flow modulo three is a choice of signs on edges. At a 4-valent vertex the resulting imbalance is even and at most four in absolute value, so conservation modulo three forces exact balance. A loop has two signs. For a 4-regular multigraph choose independently a pairing of the four half-edges at every vertex in any of three ways. If \(l(\pi)\) is the number of closed trails these pairings form, then
\[
 F(3)=2^{-n}\sum_\pi 2^{l(\pi)} .
\]
Orient each trail in either direction and count each balanced orientation by its two compatible pairings per vertex. This proves the lower bound. In the partition theorem delete the crossing edges and re-pair their freed half-edges **within** each piece. Their number in a piece is even by degree parity. Any such repair changes the trail count for each fixed vertex pairing by at most the number of edges cut, since only trails touching those edges are affected. Thus the change in log count is at most that number times \(\log 2\). Maximize over the finitely many repairs per piece to get a local isomorphism invariant and apply the same approximation argument.

[P] The same raw graphs have \(F(2h)\ge h^{p+1}\), by taking a full-support binary flow and any unrestricted flow over a group of order \(h\) in the other coordinate. They have \(T(0,2)\ge 2^{p-o(p)}\). Orient all halving cycles coherently, then contract them. Their number is \(1+(p-1)/\operatorname{ord}_p2=o(p)\) because \(2^{\operatorname{ord}_p2}\ge p+1\). The second permutation in its natural orientation makes the quotient strong, as it is weakly connected and balanced. Retain just directed paths from and to a root in two spanning trees, found by forward and reverse searches. Every other edge of the second permutation can be oriented freely.

[C] **Independent checks.** The final graph rows use direct simple-path enumeration, taking the least vertex first and accepting a closing edge only when the second vertex is less than the last. This tests both CF1 phases and compares the simplified counts at prime 2003 with the rational fixed-point calculations. The 30 subset audits compare every rank-nullity entry from the live-partition code to a full rescan of every edge subset in small cases including raw modular loops.

[P] **A small-palette supplement.** In any proper 3-coloring on \(n\) vertices with \(m\) edges, the sum of component counts in the three two-color induced graphs is at least \(2n-m\), by counting vertices minus edges. Interchanging the two colors independently on the components of the best pair gives
\(P(G;3)\ge2^{(2n-m)/3}\)
whenever such a coloring exists. This bound does not rely on peelability.

## 172.1 What exactly the gambler sees

[P] Write \(S_t=\sum_{i=1}^t Z_i\), \(Y_t=e^{S_t}\), \(Y_0=1\), \(Z_i=B_i\log q-\log2\), for independent fair bits \(B_i\). At time \(t\) the gambler knows bits through \(t+r\). The next \(r\) bits in chronological order are the **word** \(w\), encoded least significant bit first. This is precisely observation of the current low \(r\) bits of the Haar input to the shortcut dynamics, after a permutation of states. Each specified parity branch has an inverse (\(2y\) or \((2y-d)/q\)) fixing one low bit and contracting differences by two in the binary metric. Composing gives one input cylinder per word and the next bit is fair even given the whole observed history. In formal power series use \(z\) instead of 2 and \(1+z\) for the odd multiplier before division. No real size on binary integers is implicit.

[P] **Identifiability boundary.** With full exact positive heights the entire future is measurable already at time zero. With residue observations only, a finite prior on starts gives a posterior on possible heights and starts, updated by the deterministic step and the next observation. The exact finite-horizon recursion compares the conditional mean of the current reward with the conditional mean of next posterior values, with terminal stopping enforced. Backward induction proves it. Neither heights nor posterior reduce in general to residues. Even for one step the odd reward factor is \(((q+d/x)/2)^\gamma\), different on two positive odd representatives of the same residue. For fixed horizons and \(r\), under uniform starts through \(N\), every fixed residue policy has the multiplier-model value in the limit because word frequencies converge as above and relative size error is \(O_{t,q,d}(1/x_0)\) by affine composition. This holds for the optimum too if only residue history is observed, by finiteness of the deterministic policy set. Infinite-horizon transfer needs separate tail control.

### Two clocks, the exact prophet transform and its singularity

[P] For \(q=3\), \(m(\gamma)=\mathbb E e^{\gamma Z}=(1+3^\gamma)/2^{1+\gamma}\). At successive one bits the gaps \(G\) are independent with \(\Pr(G=j)=2^{-j}\), \(j\ge1\). The multipliers on this clock are \(3/2^G\) and \(m_{\rm Syr}(\gamma)=3^\gamma/(2^{1+\gamma}-1)\). The pure-walk peaks **coincide pathwise**, since intervening zero steps decrease. At \(\gamma=1\) both expectations are one. Strict concavity gives a strict supermartingale for \(0<\gamma<1\). At either clock, for any a.s. finite stopping time without preview, truncate at time \(n\), telescope conditional expectations and use Fatou. Thus \(V_0=1\) is attained immediately, also at criticality. For \(0<\gamma<1\) any positive chance of continuing loses strictly by the first step.

[P] At \(q=5\) both log drifts are **positive** (\((\log5)/2-\log2\) and \(\log5-2\log2\)). Convexity gives growth of every positive moment at deterministic times. There is **no positive critical exponent**. Both clocks have the same second zero of log moment, the unique solution of \(1+5^\gamma=2^{1+\gamma}\) in \((-1,0)\). The equation follows by setting either multiplier moment to one. Strict convexity, positive derivative at zero and a positive excess at the left endpoint (infinite there on the gap clock) prove existence and uniqueness. For CF1 the degree norm \(2^{\deg}\) has ratios \(1/2,1\), peak 1 after normalization and optimal immediate stop at every resolution. A fair parity statistic assigning \(3/2\) on odd letters would simply recreate the tripling experiment. Ordinary binary-label ratios for Gray are neither of these multiplier laws.

[P] Return to tripling. Let \(W=\sup Y_t\), \(\tau=\inf\{t>0:S_t>0\}\), \(H=S_\tau\) on success, and \(F\) the defective law of \(H\), \(A=1-\int dF\). Put \(F_\gamma=\int e^{\gamma h}\,dF(h)\). Tilting word probabilities by \(Y_t\) makes the success bit probability \(3/4\). Then \(\Pr_*(S_t\le0)\le m(1/2)^t\), so the first crossing occurs a.s. and \(e^h dF\) is a probability. Thus \(A>0\) and \(0<H\le\log(3/2)\) on success. Under the original law \(S_t\to-\infty\) almost surely by the geometric bound on exceeding any fixed lower level and summing tails. Distinct times have distinct heights by unique factorization. Restart independently on every strict record (partition by its finite word). Therefore, for \(0<\gamma<1\),
\[
 \mathcal L(\log W)=A\sum_{j\ge0}F^{*j},\qquad
 V_{\rm proph}(\gamma)=\frac A{1-F_\gamma}
 =\exp\!\left[\sum_{n\ge1}\frac1n\mathbb E\big((e^{\gamma S_n}-1)\mathbf1_{S_n>0}\big)\right].
\]
Sum the expectation over \(3^j>2^n\) with terms \(\binom nj 2^{-n}((3^j/2^n)^\gamma-1)\). On the other clock use gap totals \(l\) with weights \(\binom{l-1}{n-1}2^{-l}\) and ratio \(3^n/2^l\).

[P] To prove the exponential identity, mark time by \(z\) and endpoint by additive convolution. The unrestricted path series is \((1-z\mathcal L(Z))^{-1}\). Split at the unique maximum and reverse the first part. This factors the series into the series for strictly positive and strictly negative partial sums, each including the empty path. In the logarithm every nonconstant term from each factor has its indicated endpoint sign. Projecting onto positive endpoints gives the log of the positive factor, with coefficient \(n^{-1}\mathcal L(S_n)|_{(0,\infty)}\). These are finite measure calculations coefficient by coefficient, also for unbounded gaps. Reversing again identifies the positive series with record endpoints, whose transform at \(z=1\) is \(1/(1-F_\gamma)\). Take its ratio to the transform at zero exponent. This proves the formula by monotone limits, and \(A=\exp(-\sum_{n\ge1}\Pr(S_n>0)/n)\).

[P] Taylor expansion with bounded tilted overshoot gives, for \(\epsilon\downarrow0\),
\[
 V_{\rm proph}(1-\epsilon)=\frac{A}{\epsilon\,\mathbb E_*H}
 +\frac{A\,\mathbb E_*H^2}{2(\mathbb E_*H)^2}+O(\epsilon).
\]
At criticality the geometric sum is infinite, so the prophet/gambler ratio is infinite. [R: Dossier 23, Theorem 113.1, repository paper proof] The independently identified tail coefficient \(C_W=\lim_{u\to\infty}u\Pr(W>u)\) is \(A/\mathbb E_*H\). [P] One also sees equality with any such tail limit by integrating \(\gamma u^{\gamma-1}\Pr(W>u)\) above 1 and squeezing beyond a fixed cutoff. No integer basin theorem is used.

[P][C] **Enclosures in walk.** Through date 1100 extend negative-prefix counts in the binomial array by both bits and remove the crossing cell. There is at most one since \(\log(3/2)<\log3\). The remaining tilted probability by exact subtraction bounds every omitted mass at exponents 0 through 1 and the omitted tilted first moment. Radical floors use integer powering and bisection at scale \(10^{30}\). For the log use \(2\sum_{j<24}t^{2j+1}/(2j+1)\), \(t=(e^H-1)/(e^H+1)\le1/5\). The geometric remainder is below one scale unit and each recursively floored power errs by at most two units, by induction using \(t^2\le1/25\). The allowance of 200 units covers all log errors weighted by total mass at most one, plus separate rounding per summand.

### Exact preview law and the critical jump

[P] Put \(a_i=\beta e^{\gamma(i\log q-\log2)}\), \(0<\beta\le1\), \(m_a=(a_0+a_1)/2\). For \(r\ge1\) let \(P\) delete the first bit and append a fair bit. In residue coordinates this is the uniform choice of two lifts of the next state mod \(2^{r-1}\). With \(i\) the first bit, \(h(w)=\prod_{j=1}^r a_{w_j}\), the value in units of the current discounted reward solves
\[
 v(w)=\max(1,a_i Pv(w)),\quad
 V_r=2^{-r}\sum_w v(w),\quad
 \frac{v(w)}{h(w)}=\max\!\left(\frac1{h(w)},m_a P_* (v/h)(w)\right)
\]
where the appended bit under \(P_*\) has masses \(a_j/(2m_a)\). Condition for bounded horizons and cancel common word factors. Equivalently the probability of an observed word through \(t+r\) is tilted by the product of its \(a\)'s divided by \(m_a^{t+r}\). Sum over disjoint stopped cylinders to obtain the same transformed objective for any finite stopping rule, allowing subprobability under the tilted measure.

[P] For \(m_a<1\) there is a unique solution by contraction in transformed coordinates. Stop at the first state with \(a_iPv\le1\). These include a minimizer of \(h\), since \(v/h\le1/\min h\). Such a word arrives a.s. under either law by disjoint independent blocks. The recursion attains the value by vanishing discounted residual. For an exact description including ties, choose a nonempty subset \(D\) of words, set \(v_D=1\) there and solve the remaining linear equations by geometric inverse. Accept if continuation is at most one throughout \(D\) and strictly larger elsewhere. Exactly one subset passes. Pull it back by the parity permutation to recover \(S_r\) on residues. Increasing any bit cannot decrease continuation by induction from terminal reward 1, so the stop set is a down-set in word order. For \(m_a>1\) deterministic times give infinite supremum.

[P] At \(m_a=1\), \(v=h/\min h\) by hitting a minimizing word and the stopped-cylinder bound. It is the least nonnegative solution (larger transformed constants are spurious). Thus for \(\beta=1,\gamma=1,q=3\),
\[
 \boxed{V_r(1)=2^r,\qquad v(w)=3^{\#1(w)}.}
\]
Stop at the first window of \(r\) zeros. Waiting for a rare word is costless under the critical tilt. At \(r=0\) the scalar value is 1 if \(m_a\le1\) and infinity otherwise. At fixed \(r\) as \(\gamma\uparrow1\) the minimizing-word policy attains the limiting lower bound by Fatou and \(V_r(\gamma)\le V_r(1)^\gamma\) by concavity.

[P] **Log rewards.** With \(z_i=i\log q-\log2-c\), \(\mu=(z_0+z_1)/2\), \(L(w)=\sum_j z_{w_j}\), the value of additional gain satisfies \(u=\max(0,z_i+Pu)\). Subtracting \(L\) gives \(f=\max(-L,\mu+Pf)\). For \(\mu<0\) this is a bounded stopping problem on a finite chain with a holding penalty. Iteration from \(-L\) increases to a fixed point bounded by \(-\min L\). Any fixed point contacts its obstacle at a maximum, since strict continuation there would decrease it. A minimizing word for \(L\) is thus a stopping state, and first contact has a geometric block tail. Iterating to that hit proves attainment and uniqueness. For the original optimization over possibly nonintegrable times, finite-horizon truncation gives the same upper bound by reverse Fatou, since the positive supremum is integrable by exponential Markov at a small positive exponent and negative drift. For bounded times the transformation also follows by telescoping. For \(\mu>0\) or \(\mu=0\) with nonconstant steps and arbitrary a.s. finite times the value is infinite. In the centered case a symmetric walk hits every high level a.s., by exiting an interval with endpoints \(-b,a\) in step units (geometric block tail), where fair expectation gives upper-exit probability \(b/(a+b)\), then sending \(b\) to infinity. Restricting to bounded horizons at zero drift gives instead transformed value \(-\min L\) by waiting for the minimizing word. With \(r=0\) and negative drift stop immediately. With CF1 degree and \(c\ge0\) immediate stop always works.

### A sharp two-sided information rate

[P] For each fixed \(0<\gamma<1\), \(\beta=1,q=3\), let \(c_0=\log_3 2\), \(\rho=2^{H_2(c_0)-1}<1\), with \(H_2\) binary entropy in bits. Then
\[
 \boxed{V_{\rm proph}(\gamma)-V_r(\gamma)
       \asymp_\gamma r^{-3/2}\rho^r.}
\]
The values increase weakly with information. The same gap order holds for log peak versus optimal log gain at zero cost. Constants need not be uniform at the martingale boundary.

[P] Here are the required path estimates. Put \(D_r=\{S_j<0,\ 1\le j\le r\}\). Then
\[
 \mathbb E[e^{S_r};D_r]\asymp r^{-3/2}\rho^r .
\]
Use the negative factor in the preceding formal logarithm, weighted by the endpoint exponential. Its log coefficient is \(r^{-1}\Pr_*(S_r<0)\). The last binomial term at \(\lfloor c_0 r\rfloor\) for success probability \(3/4\) has order \(r^{-1/2}\rho^r\) since its tilt is in \([1/3,1]\). Earlier ratios are at most \(c_0/(3(1-c_0))<1\). For clarity the factorial estimate follows by summing the trapezoid approximation to \(\log x\) on unit intervals with errors \(O(j^{-2})\) by the second derivative. This gives \(\log n!=(n+1/2)\log n-n+O(1)\). Exponentiating the series preserves that coefficient order since for \(b_j=j^{-3/2}, j\ge1\), \((b*b)_j\le C b_j\) by splitting at half, and the exponential has factorial divisors. The linear term gives the reverse bound.

[P] Stop at the first time with all \(r\) previewed heights lower. This occurs by the global peak and must be a record, since otherwise the greatest earlier height would already qualify (its next \(r\) positions end no later than the current window). Given the window with \(S_r=-b\) relative to this record, the conditional extra power payoff in current units is \(\mathbb E[(e^{-\gamma b}W^\gamma-1)_+]\le e^{-b}\gamma/(1-\gamma)\). Indeed \(\Pr(W>u)\le1/u\) by stopping at the first crossing in bounded time and passing to the limit. For log payoff the corresponding integral is at most \(e^{-b}\). Drop the first-hit restriction, sum over record times and use independence of the next block. The expected sum of record weights is \(1/(1-F_\gamma)\), or \(1/A\) for unit weights in the log case. This proves the upper bound.

[P] Require a first zero followed by \(r-1\) strictly negative partial sums relative to that first position, ending within \([-\log3,0)\) relative to it. The mass is at least a constant times \(r^{-3/2}\rho^r\). Indeed prescribe \(\lfloor c_0(r-1)\rfloor\) ones and rotate each word to start after its maximum prefix (including the empty prefix). The total is negative, so this gives all negative partial sums, with at most \(r-1\) original words per output. The binomial estimate applies with fair weights too. On each such observed word an immediate stop loses a fixed amount if the next six bits are all ones, since \((3/2)^6>6\). Any continuation loses a fixed amount if the fresh tail never rises above its own start, an event of probability \(A\), since every subsequent height is then at most \(1/2\). Both losses apply to log as well as power, even with randomized actions. ∎

### Catching the exact record

[P] Write \(p_r\) for the optimal chance to catch the ultimate maximum in the pure tripling walk. In particular \(p_0=A\) on either clock. For the binary clock put \(G(b)=\Pr(\log W\le b)\), given exactly by the ladder convolutions above. Then
\[
 p_r\Pr(D_r)=\mathbb E[\mathbf1_{D_r}
        \max\{G(-S_r),(1-G(-S_r))p_r\}],\qquad
 1-p_r\asymp r^{-3/2}\rho^r .
\]
Only records can win. At a record with a visible higher point wait for the first crossing. Integrated over such windows its value is \(\Pr(\tau\le r)p_r\), since the event of a first crossing at each date uses only bits through that date, and all older previews are contained in the history and new preview. With no visible crossing the conditional chance of success now is \(G(-S_r)\). If waiting, the first future crossing is beyond the observed window, and supplies a fresh record problem with probability \(1-G(-S_r)\). These recursions are exact by first allowing finitely many record renewals and then passing to the limit, since the chance of more decays geometrically. The uncollected right hand operator including visible crossings contracts by \(1-A\). For \(r=0\) stop immediately. For the upper loss bound use the first qualifying window as above and the crossing probability at most \(e^{-b}\). The two continuations in the lower bound force a miss with fixed probability. This gives the sharp order.

[P] Here declining a record and never seeing another earns zero, and the value is a supremum if finite stopping is compulsory. Truncate a rule deterministically and only successes after the cutoff can be lost. On true integer inputs with no computational restriction an exact-height observer can simulate until a repeat and select the **first** maximum on every bounded trajectory. This defines a time-zero measurable rule, possibly failing to halt on an escape. Even with a total algorithm and a finite deadline, stop now gives a positive lower limiting success fraction for the three tripling maps **conditional on the following repository input**. [R: Dossier 23, Theorem 113.3, relying on the marked transfer, the externally unconfirmed positivity claim of Dossier 7, and the existence of the basin density, for which Dossier 23 `E2` recommends external review (Stage 2, `E2`)] In any fixed unedited periodic basin of density \(p\), the density of starts attaining their maximum at time zero is \(pA\), with \(p>0\) under that input. Within the basin the asymptotic success probability is \(A\). [H] The unconditional all-start density does not follow from a finite-word limit, nor is it asserted that all starts belong to the chosen basins.

### A boundary layer missed by fixed-exponent estimates

[P] For binary tripling, \(r\ge1\), \(0<\gamma\le1,\beta=1\), put \(m=m(\gamma)\), \(b=2^{-1-\gamma}\). The policy of stopping only at all zeros is optimal **if and only if**
\[
 D=\frac{b^r(1-b)}{1-m+(m-b)b^r}\ \ge 3^{-\gamma}.
\]
In that region \(V_r=2^{\gamma r}D\). Under the tilted law in the preview equation let \(T\) be the first completion date of a run of \(r\) zeros starting with no current streak. Its discounted transform is \(D\). Either the first \(r\) are zeros, or \(j<r\) zeros precede a one and give a restart of weight \(b^j(m-b)\). With a preview already present and nonzero, waiting under this policy gives at least \(D\) in units of the maximal transformed obstacle, by coupling streaks. Stopping gives at most \(3^{-\gamma}\), and a single one **last** realizes equality in both comparisons. At the all-zero word stopping is always optimal. The criterion follows, and averaging over initial tilted words gives the formula since \(T\ge r\), leaving \(T-r\) further steps.

[P] In particular for \(\gamma=1-\lambda 4^{-r}\), fixed \(0\le\lambda<3/(2m'(1))\),
\[
 2^{-r}V_r(\gamma)\ \longrightarrow\
 \frac{3/4}{3/4+\lambda m'(1)},\qquad m'(1)=\tfrac34\log3-\log2>0 .
\]
Indeed \(4^rb^r\to1\) and \(4^r(1-m)\to\lambda m'(1)\), putting the limit strictly inside the criterion. This resolves an explicit joint scaling regime without interchanging the two limits.

### Arithmetic certificates and held-out measurements

[P][C] **catch.** Reverse prefixes to count strict records at date \(n\) by positive-prefix multiplicities. Each is the ultimate peak with fresh probability \(A\). Retain through \(n=1250\), including zero, and normalize. The missing peak probability is bounded by \(\sum_{n>1250}(967/1000)^n<10^{-16}\), since each record at a positive date has \(S_n>0\) and \(m(1/2)<967/1000\) by squaring. Thus the normalized CDF differs everywhere by at most this much. Count \(D_r\) by negative prefixes and evaluate the scalar equation with truncated masses. Solving by testing each initial segment of possible one-counts is valid because \(G(-S_r)\) decreases weakly in that count. Substitution with endpoints perturbed both ways checks opposite residual signs and strict decisions. In the table the cutoff applies **only at a record with \(D_r\)**. Other records are passed.

[P][C] **snell and preview.txt.** Rows \(r=1,\ldots,15\) have nine columns. In order, indexed from zero, they are powers \(1/4,1/2,3/4,9/10\), then power \(1/2\) with \(\beta=9/10\), then log with \(c=0,1/16\). The last two additional columns use \(q=5\) with square root and \(\beta=4/5\), then log and \(c=1/2\). Each cell gives the number of stop words followed by outward integer endpoints for the uniform value at scale \(2^{24}\). The accompanying state file contains all 589,806 rows of wordwise lower and upper integers at scale \(2^{34}\) and a stop flag. The first seven columns apply after permuting to **each** tripling offset. For \(q=5\) the first seven settings give infinity at every state (even the discounted power has \(\beta m(1/2)>1\), by squaring, and \(\log(5/4)>1/8\) by integrating \(1/x\)). For CF1 degree every power column is identically one and every log column zero. Stop everywhere in the latter convention. Each finite horizon still has finite value.

[P] Initialize the power intervals with 1 and \(11\cdot512\). Indeed \((3/2)^{15}<512\), and the remaining conditional peak moment beyond the window is bounded by \(1/(1-\gamma)\le10\) times the current endpoint power via the crossing inequality. For the extra quintuple power column use \((4/5)\sqrt{5/2}<4/3,\ m_a<11/12\) by squaring, and the bound \(1/(1-m_a)\) on the expected future supremum by summing expected rewards. Thus \(13(4/3)^{15}<11\cdot512\) suffices. For the extra log case \(e^{1/2}>3/2\) gives the same unit-exponent crossing bound as in tripling. Initialize log gains with 0 and \(r+1\) by integrating the same bound. Apply the Bellman operator with outward intervals. Radical coefficients are floored at scale \(2^{42}\), log coefficients from 40 terms of the same odd series with \(t=1/3,1/5,3/7\), scale \(2^{84}\) then rounded out. The remainder is below one fine unit and the two possible coarsened floors are checked equal. Multiplication uses 21-bit limbs, summing cross terms and the high carry of the low product before the final shift to include division by two. Input guards bound the high product below \(2^{62}\) and the cross sum below \(2^{62}\). Addition, summation and shifts stay in range (in particular \(8192\cdot2^{34}\cdot 2^{15}=2^{62}\)). No convergence tolerance decides an action. Every comparison is strict in the final interval and iteration fails closed if unresolved. The code also checks the down-set condition by clearing each possible single bit at every stop word. Mean interval widths before final rounding are at most \(300/2^{34}\).

[P][C] **Census.** Apply the precomputed square-root policy to the current residue without retraining, for **all** \(1\le n\le10^6\) in each of the three tripling maps. Ascending starts reuse the peak and first policy stop at the first smaller label. A return to the start closes a cycle. After 512 steps without such an exit the code verifies a return within 256 steps from the current label and includes that full turn unless it can reuse a smaller solution first. A missed return aborts. Non-stopping on a cycle is scored zero and counted explicitly. The census column \(r=0\) denotes the offline peak, not the no-preview policy. With \(y\) the selected label (or zero), the integer sum is \(\sum\lfloor10^4\sqrt{y/n}\rfloor\) by integer division and Newton square roots. Divide by \(10^{10}\) for a lower endpoint of the mean, add \(10^{-4}\) for an upper endpoint.

[C] For \(3{+}\) at 14 bits the empirical mean lies in \([1.7260,1.7262]\), versus the predicted \([1.7338,1.7340]\) and empirical prophet \([1.8002,1.8004]\). The pure prophet exceeds 1.8272. The policy catches 880,130 of the million actual peaks. The small differences in means across offsets do not certify convergence of untrimmed moments. In particular the non-stop column shows why blindly transferring almost-sure stopping is invalid.

## 172.2 Offset control, price duality and sustained escape

[P] Three information models matter. On positive integers the next state is determined by the current height and action. For a Haar start the next unobserved bit is fair. For a uniform guarantee on binary cylinders the next bit can be hostile. Averaging this bit, optimizing it and guarding against it are different Bellman equations. All logs in this section are natural. Write \(K_n,E_n\) for the counts of odd inputs and paid edits in \(n\) calendar steps.

### Fair carries and the exact price curve

[P] Use \(s\bmod 2^r\), \(r\ge1\), and \(m=2^{r-1}\). At even \(s\) the sole move has \(y=s/2\), zero cost. At odd \(s\) take \(y=(qs+d)/2\) for an action from a finite list of odd offsets with free action 1. The kernel \(P_d\) averages the lifts of \(j=y\bmod m\), namely \(j,j+m\). Conditional on the observation history and the action, this is exact for Haar input. A change of lift at the original start by \(2^{r+t}\) changes the current full input by \(2^r q^{K_t}\), so it toggles exactly the new bit after division. For \(r=0\) with no parity preview one must choose the contingent odd action before knowing the bit. A paid offset cannot help the fair multiplier law then.

[P] Normalize by pricing an edit at \(\lambda\log q\), \(\lambda\ge0\), and let \(f=\mathbf1_{s\text{ odd}}-\lambda\mathbf1_{\text{edit}}\). A normalized mean \(g\) gives net multiplier growth \(g\log q-\log2\). For arbitrary costs replace the charge by \(c(d)/\log q\). The solutions for discount \(0<\delta<1\), mean price and exponential pressure at \(a>0\) satisfy
\[
 U=\max_d(f+\delta P_dU),\qquad
 g+h=\max_d(f+P_d h),\qquad
 Rv=\max_d e^{af} P_d v,\quad v>0 .
\]
The last two are additive and multiplicative eigenproblems. The net log-MGF rate at \(\theta>0\) is \(\log R-\theta\log2\) with \(a=\theta\log q\).

[P] Here are explicit solution procedures at **every** precision. For the first equation take the componentwise maximum of \((I-\delta P_\pi)^{-1}f_\pi\) over deterministic stationary selectors \(\pi\). For the second, minimize \(g\) subject to all Bellman upper inequalities and \(h(0)=0\). An equality selector and its bias can be obtained by enumerating active rows with all remaining inequalities imposed. For the third,
\[
 R=\max_\pi \operatorname{spr}(\operatorname{diag}(e^{af_\pi})P_\pi).
\]
Solve for a positive eigenvector using the same active-row test at this value. Thus algebraic weights require only real algebraic calculations.

[P] Proof. The discounted operator contracts the sup norm by \(\delta\), and the series for each fixed policy gives the inverse above. Choosing active actions at the fixed point attains the maximum simultaneously. For the other two equations use discounted continuation \(\delta w\) inside \(P_d\) or \(\log P_d\exp\) respectively, with rewards \(f\) or \(af\) bounded in magnitude by \(B\). Both discounted maps contract by monotonicity and translation. Their solutions satisfy \(\|w\|_\infty\le B/(1-\delta)\). Under \(r\) free steps the terminal law is uniform from every start, by odd slope and successive fair lifts. Thus in the additive case
\(w(s)\ge-rB+\delta^r\bar w\), bounding the span by \(2^{r+1}rB\) since \(\bar w-\min w\le2rB\) and the maximum has weight at least \(2^{-r}\). In the logarithmic case follow one such route to a maximizer to get \(w(s)\ge-r(B+\log2)+\delta^r\max w\). Subtract \(w(0)\) and pass to a convergent subsequence as \(\delta\uparrow1\), also taking the limit of \((1-\delta)w(0)\). Telescoping the additive inequalities gives an upper bound on all limiting means with equality under an active selector. The multiplicative inequalities bound every horizon's optimal exponential moment between \(R^n v(s)/\max v\) and \(R^n v(s)/\min v\). Diagonal conjugation by \(v\) gives row sums at most \(R\) for every policy and exactly \(R\) for an active one, proving the spectral formula.

[P] The full price curve is a finite LP. Let \(\mathcal B_r\) be the projection to odd and edit rates \((p,e)\) of nonnegative masses \(z_{sd}\) of sum one with
\(\sum_d z_{id}=\sum_{sd}z_{sd}P_d(s,i)\). Then
\[
 g_r(\lambda)=\max_{\mathcal B_r}(p-\lambda e),\qquad
 p_r(\rho)=\max_{\mathcal B_r,\ e\le\rho p} p
 =\inf_{b\ge0}(1+b\rho)g_r\!\left(\frac b{1+b\rho}\right).
\]
Indeed, expected empirical masses satisfy balance up to \(1/n\). Conversely the stationary randomized kernel given by row normalization realizes those masses under its prescribed starting law. From any state sample that target, then move freely until first reaching it, with expected wait at most \(r2^r\) by testing disjoint blocks. This transient does not affect expected rates. The dual formula follows by supporting the finite convex polygon in coordinates \((e-\rho p,p)\) at a constrained maximum, allowing a limiting vertical support. With an almost-sure budget one can also realize the supported mixtures in the certificate below. Each listed policy has a bounded Poisson bias for each count separately, hence cumulative errors are a bounded boundary term and bounded martingale differences. Use batches of lengths \(1,2,\ldots\) split in the desired proportions, losing \(O(\sqrt n)\) at switches. The martingale divided by \(n\) tends to zero by its linear second-moment bound and Chebyshev along squares, interpolating by bounded increments. The same argument applies to empirical transition errors for the upper bound.

[C] The appendix gives the complete supported corners for \(q=3\), \(d=7,-1\), through six bits. At one bit the sole efficient point is \((1/2,0)\). Both three-bit polygons have corners \((1,1/2),(5/6,1/6),(1/2,0)\). Thus the infimal fair budget for positive growth there is \((1-1/(2p_*))/2\), \(p_*=\log_3 2\). Signs separate at four bits. The algorithm averages paired biases \(h_j,h_{j+m}\) to reduce the linear systems to size \(m\). Fraction-free elimination proposes the two count biases, and exact substitution checks both and the maximizing inequalities at each test price. Starting with zero price and a price supporting free play, test the price where two known lines meet. If another line wins there, subdivide. Otherwise their chord is certified by that supporting inequality. No extrapolation of policy iteration is needed.

[P][C] **Sharp last price.** For \(q=3\), free play is optimal exactly when \(\lambda\ge L_r(d)\), where
\[
 L_r(-1)=r-1,\qquad
 L_r(7)=\begin{cases}0,1,2,2,2,2& r=1,\ldots,6\text{ respectively},\\ r-4&r\ge7.\end{cases}
\]
Indeed, let \(K_j(y)\) count unedited odd inputs for \(j\) steps, with lifts arbitrary. A free bias is \(K_r(s)-r/2\) by the fair next bit. The largest incentive before cost is
\(\max_y[K_{r-1}(y+(d-1)/2)-K_{r-1}(y)]\) since the free successors of odd states exhaust the lower residues. A strict improvement in any row pays strictly in mean by testing just that row every \(r+1\) steps with \(r\) intervening free moves, restoring uniformity. For the minus sign take \(y=0\). For 7 the first six positions lose at least three from the trivial bound six, by the 64-residue check in the appendix. Every further position adds at most one. Equality follows at every length at least six from \(y=-16/3\) in the binary integers, whose parity sequence is \(00001000\ldots\), while \(y+3=-7/3\) gives \(11001111\ldots\). The finite initial cases are enumerated as well. In particular **every fixed finite price** is beaten by some finite lookahead, even though this cannot force positive net growth at arbitrary prices.

### Closed three-bit HJB and the entropy cost of drift

[P] At \(q=3,r=3\) both paid choices give the same kernel. Write \(u_j=(U_j+U_{j+4})/2\), \(D=u_2-u_0\). The optimal discounted edit sets in increasing price order are \(\{1,5\},\{5\},\varnothing\), split at \(\delta/(1+\delta),\delta(1+\delta)\) with ties allowed. In that order,
\[
 D=\frac{\delta(2-\lambda)}{2-\delta},\quad
 \frac{\delta(4+\delta-\lambda)}{4-\delta^2},\quad \delta .
\]
Recover \(u_0=\delta D/(2(1-\delta))\), \(u_2=u_0+D\), \(u_3=1+u_2\), \(u_1=2u_2/\delta-u_3\), then \(U_s=\max_d(f+\delta u_j)\). To verify, the free low successors at \(1,5,3,7\) are \(2,0,1,3\), paid successors one less modulo 4. At 3 and 7 the free choice wins since \(u_1\ge u_0,u_3\ge u_2\). At 1 and 5 the pre-cost gains are \(\delta((2-\delta)D/\delta-1)\) and \(\delta(1+D)\). Comparing these to \(\lambda\) gives the two splits, and averaging the selected rows yields exactly the three displayed solutions.

[P] The risk-sensitive solution has splits **independent of the exponent** at \(1/2,2\) with the same three policies. Put \(z=e^a,t=e^{-a\lambda},A=2R\). In the same order
\[
 A=z(1+t),\qquad
 \frac{z+\sqrt{z^2+4z(1+tz)}}2,\qquad 1+z .
\]
The paired means of \(v\) indexed \(0,1,2,3\) are \(1,(A-z)(A-1),A-1,z(A-1)\). Retrieve \(v_s\) by the eigen-equation. Indeed \(A\ge1+z\), so the free actions at 3 and 7 win. At 1 and 5 editing requires respectively \(t(A-z)\ge1\) and \(tz(A-1)\ge1\). The middle branch increases with \(t\), matching its neighbors at \(t=z^{-1/2},z^{-2}\). The paired row at 1 is
\[
 A(A-z)(A-1)=z\big[(A-1)\max(1,t(A-z))+\max(1,tz(A-1))\big].
\]
Substitution gives the three formulas, and the other paired rows hold identically.

[P] For the uncontrolled binary walk \(\Lambda(\theta)=-\theta\log2+\log((1+q^\theta)/2)\). At drift \(v=p\log q-\log2\), \(0<p<1\), its convex conjugate is exactly
\[
 I(v)=p\log(2p)+(1-p)\log(2(1-p)).
\]
The maximizing \(\theta\) is \(\log(p/(1-p))/\log q\). For any adaptive bit law the expected log-likelihood cost versus fair bits is the sum of the expected conditional binary divergences by multiplying conditional probabilities. Convexity gives at least \(nI(v)\) for mean drift \(v\), attained by iid bias \(p\). This is also the exponential cost of forcing empirical drift near \(v\). At count \(k\) the fair mass lies between \(e^{-nI}/(n+1)\) and \(e^{-nI}\) at the corresponding drift, by changing to bias \(k/n\) where \(k\) is a mode. Endpoints follow by limits, and the cost outside the range is infinite.

[P] At finite precision the exact pressure dual permits both edits and alternative lift kernels \(Q\). Maximize
\[
 \sum_{sd} z_{sd}\big(af(s,d)-D_{\rm KL}(Q_{sd}\Vert P_d(s,\cdot))\big)
\]
over balanced masses as above using \(Q\) for balance. The answer is \(\log R\). Indeed \(\log P_d v\) equals the maximum of \(Q\log v-D_{\rm KL}(Q\Vert P_d)\), by subtracting the divergence to the probability proportional to \(P_d v\) (nonnegative by \(\log x\le x-1\)). Sum the log eigen-inequalities to cancel the potential. Take maximizing actions and tilted rows and any stationary distribution, obtained by subsequential Cesàro averaging, for equality. Paying for an offset changes the kernel's support, while an entropy tilt has infinite cost off its original support.

### A scalar dual for robust escape and a uniform one-sixth policy

[P] Now take \(q=3,\ \mathcal D=\{1,7\}\). Let \(\rho_{\rm rob}\) be the infimum over all fixed finite observation precisions and strategies that guarantee \(\liminf K_n/n>p_*=\log_3 2\) and \(\limsup E_n/K_n\le\rho\) from **every odd start** against arbitrary successive lifts. For a binary integer \(x\) odd, a block is any nonempty finite action word ending at odd input again. Define
\[
 B(s)=\inf_{x\text{ odd in }\mathbb Z_2}\ 
 \sup_{\text{blocks from }x}\frac{K-sE}{h},\qquad s\ge0,
 \qquad
 \boxed{\rho_{\rm rob}=\max_{s>0}\frac{p_*-B(s)}{s p_*}} .
\]
Here \(h\) is calendar length. This is a price dual **after allowing arbitrary finite precision**, without a convexity assumption on a fixed adversarial game's value. Its upper approximants use the same expression with \(h\le H\) and supremum instead of maximum over prices, computing the inner minimum on odd residues mod \(2^{H+1}\).

[P] Proof. \(B\) is 1-Lipschitz and \(B(0)=1\) by choosing the odd successor. Also \(B(s)>0\) at every finite price. A free trajectory with infinitely many odd inputs permits arbitrarily long free blocks. Otherwise its last odd input must be \(-1/3\) since halving forever requires zero. Edit there to reach 3 and hence infinitely many odd visits on a positive free trajectory. In either case some block has \(K>sE\). The witness holds on an open cylinder, so compactness gives a uniform positive bound. Here and below compactness of binary sequences follows by diagonal extraction. A robust strategy also works on each fixed infinite input, so using arbitrarily late odd returns gives \(B(s)\ge p_*(1-s\rho)\) when \(s\rho\le1\), automatic otherwise.

[P] Conversely choose \(\rho>0\) strictly above the supremum in the box. Then \(B(s)>p_*(1-s\rho)\) throughout \([0,1/\rho]\), including zero. Increase \(p_*\) to a rational \(p>p_*\) preserving strictness by compactness. Every pair \((x,s)\) has a finite witness, stable under small changes in both arguments, so finitely many suffice. In each resulting common odd cylinder the finite block vectors
\[
 (K-ph,\rho K-E)
\]
have a convex combination strictly positive in both coordinates. Indeed any nonzero supporting weights \(a,b\ge0\) give a positive dot product for some block by taking \(s=b/(a+b\rho)\). The maximum dot product has positive minimum on \(a+b=1\). If the convex hull missed the quadrant translated by half this minimum in both coordinates, the shortest vector from the hull to that quadrant would have nonnegative coordinates and separate them, contradicting the dot-product bound. Use rational mixing proportions within the strict margins. On successive visits to each cylinder cycle through the corresponding finite multiset, executing a selected block in full. Each partial multiset contributes at worst bounded deficits and there are finitely many cylinders. This gives the two asymptotic requirements with finite memory. A block of length \(H\) uses at most \(H+1\) bits even for hostile lifts, since each division loses just one known bit.

[P] The upper approximants converge even on optimizing over unbounded prices. At any prescribed \(S\) every \(x\) has a block with \(K>SE\), hence \(E/h<1/S\), uniformly at some finite horizon by the same cylinder cover. Consequently the truncated function at that horizon is at least \(-s/S\) for **all** \(s\), so the ratio for \(s\ge S\) is at most \((1+1/p_*)/S\). On any compact price interval the functions converge uniformly by finite covers, and near zero the length-one odd block gives \(B_H(s)\ge1-s\). These facts justify the stated approximation.

[P] The supremum is a positive maximum. To see positivity directly, let \(H_2\) denote binary entropy in bits and choose the smaller root \(\rho_0\in(0,1/2)\) of \(H_2(\rho_0)=(1-H_2(p_*))/p_*\). A given parity word and edit positions determine exactly one start mod \(2^n\) by lifting. Thus for odd fraction \(p\) and edit fraction \(u=E/K\) the Haar mass permitting such a trajectory is at most
\(2^{n(H_2(p)+pH_2(u)-1)}\), by binomial expansion at the empirical biases. At \(p=p_*,u=\rho_0\) the exponent vanishes and its \(p\)-derivative is negative, since multiplying that derivative by \(p_*\) gives \(1+\log_2(1-p_*)<0\). Concavity now gives exponential decay uniformly for \(p\ge p_*\) and \(u\) bounded strictly below \(\rho_0\). Summing over the polynomially many counts and over all sufficiently large horizons excludes a robust policy at any such budget, even with full foresight. This is the counting obstruction of C159. Hence the supremum is at least \(\rho_0>0\), and continuity with the endpoint bounds gives attainment.

[P][C] **Uniform constructive upper bound.** The dual can be certified simultaneously at all prices by pairing blocks. In fact there is a 39-bit finite-memory rule with
\[
 19K_n-12n\ge-O(1),\qquad K_n-6E_n\ge-O(1).
\]
In particular \(\rho_0\le\rho_{\rm rob}\le1/6\). This strengthens the one-quarter guarantee of [Dossier #45](./strategic-games-and-tropical-amoebas.md) Theorem 159.7, measured identically, and for every positive integer start, gives sustained growth at least \((12/19)\log3-\log2>0\) since \(3^{12}>2^{19}\). Strip initial evens for integer starts, and use \(x_n/x_0\ge3^{K_n}2^{-n}\).

[P] Here is the certificate invariant. On each odd cylinder retain blocks with vectors \((U,V)=(19K-12h,K-6E)\). Close on one nonnegative vector or on a pair \((A,-B),(-C,D)\) with \(A,B,C,D>0\) and \(AD\ge BC\). Taking \(D\) copies of the first and \(B\) of the second gives both guarantees on each complete multiset. The two witnesses can end at **different** times. Cycle per cylinder as above. A partial cycle has fewer than \(6\cdot38\) blocks since \(B\le5\cdot38,D\le38\). This gives an explicit uniform bound on the deficits by summing the worst partial loss over all leaves and one unfinished block.

[C] The C certificate starts at representative 1 mod 2. At depth \(h\) a stored triple comprises current height, \(K,E\) after \(h\) steps from the representative mod \(2^{h+1}\). The second lift adds exactly \(2\cdot3^K\) to that height before the next step. Branch on both lifts, then on legal offsets, retaining the best ratios \(A/B\) and \(C/D\) (largest and smallest respectively) for all odd returns on that branch, including earlier ones. Defaults zero and infinity cannot certify a spurious pair. For the next step one may discard paths arbitrarily. The implementation merges equal height and odd count at minimum edit count and keeps at most 64 paths by \(K-2E\). Every retained witness is genuine. Overflow is checked, depth is capped at 38, and the code verifies the exact Kraft sum. There are 61,736 internal nodes, 7,324 single leaves and 54,413 paired leaves. The code retains a calendar edit mask for each witness. At every leaf it runs each chosen mask afresh on the least representative, checking legality, length, the odd endpoint and both scores, independently of the search updates. There are 116,150 direct checks. The two masks and their multiplicities at each paired leaf specify the policy.

[P] Even the strict integer prefix constraint \(6E_n\le K_n\) can be imposed with a full-height initialization. Run freely until \(K_n/6\ge1+\log_{4/3}x_n\). If this never happens, \(x_n\le x_0 2^{2K_n-n}\) gives lower log rate at least \(\log(4/3)/12>(12/19)\log3-\log2\). Otherwise force even outputs above 7 on odd inputs, then halve. Each pair shrinks the excess over 7 by at least the factor \(3/4\) in the sense \(x'-7\le3(x-7)/4\), and extra halvings help. The credit suffices by integrality. All starts through 7 freely reach 1, as seen on \(7,11,17,26,13,20,10,5,8,4,2,1\) and \(3,5\) or by halving. Wait on free laps at 1 for the finite reserve just proved and then run the block policy. This initial funding uses positive heights and does not assert the corresponding adversarial prefix result.

### Full integer HJB and what the dual does not decide

[P] On positive integers set \(F_d(x)=x/2\) at evens, \((3x+d)/2\) at odds for either offset pair above, with zero cost on even moves. Here the true reward is \(b(x,d)=\log(F_d(x)/x)-c(d)\). It is bounded, say by \(M\) in absolute value. For discount \(\delta\) the exact solution is
\[
 U_\delta(x)=\lim_{N\to\infty}\mathcal A_\delta^N 0(x),\quad
 \mathcal A_\delta U(x)=\max_d\{b(x,d)+\delta U(F_d(x))\},
 \qquad |\text{error}_N|\le M\delta^N/(1-\delta).
\]
This follows by truncation and the geometric tail bound. An active selector is optimal by iteration. The \(1/x\) correction cannot be removed from this equation.

[P] For the liminf of expected averages there is also an exact, generally non-effective, nested finite-horizon solution. For \(1\le k\le N\) take a probability vector \(w\) on \([k,N]\). Set \(U_N^w=0\), and compute backwards
\[
 U_i^w(x)=\max_d\left\{b(x,d)\sum_{n>i}\frac{w_n}{n}
                   +U_{i+1}^w(F_d(x))\right\}.
\]
Then, allowing randomized policies, the answer is
\[
 \sup_\pi\liminf_n\frac{\mathbb E_\pi[\log(x_n/x_0)-\sum_{i<n}c(d_i)]}{n}
 =\sup_k\inf_{N\ge k}\min_w U_0^w(x_0).
\]
Indeed the finite vectors of prefix averages have convex hull equal to the vectors of expected averages. Maximizing their least coordinate equals minimizing the supporting value over probability weights by the same nearest-quadrant separation argument in finite dimension. The weighted maximum is precisely the recursion by interchanging two finite sums. For fixed \(k\), feasibility of all lower bounds through every \(N\) implies simultaneous feasibility by diagonal extraction of consistent prefix masses, realized as conditional action probabilities. Taking the supremum over \(k\) commutes with the policy supremum. For pure paths replace the weight minimization and recursion by the maximum over length-\(N\) paths of the least average on \([k,N]\), using the identical prefix compactness argument without convexification.

[P] The **pathwise** minimum budget on a fixed integer has a separate exact survival test. Take the infimum of rational \(\rho\ge0\) admitting integers \(A>B>0,C\ge1\) for which at every depth there survives some path satisfying, at every prefix \(i\),
\[
 C B^i x_i\ge A^i x_0,\qquad E_i\le\rho K_i+C .
\]
This is a Boolean HJB on height and accumulated counts, retaining a node iff its tests pass and some child survives the remaining horizon. The finitely branching tree gives an infinite path by always keeping a child of unbounded remaining depth. Conversely any exponentially escaping path works with a slightly smaller growth rate and slightly larger budget after absorbing its finite transient. Such paths have infinitely many odds. This proves equality of the **infima**, without asserting boundary attainment.

[P] For \(\{1,7\}\) and edit cost \(c\), the expected net value is between \(\max(0,(12/19)\log3-\log2-c/6,\log(3/2)-c)\) and \(\log(3/2)\), by free play, the paired policy, always choosing the odd successor, and \(x'+7\le(3/2)(x+7)\). For \(\{1,-1\}\) powers of two instead have net value zero since they enter the closed set \(\{1,2\}\) and free play costs nothing. From any other start the odd successor stays above 1 once initial evens are stripped and \(x'-1\ge(3/2)(x-1)\) on this strategy, giving the lower bound \(\max(0,\log(3/2)-c)\). The same upper bound holds. Thus the uncharged deterministic optima follow exactly. Along any genuinely exponential integer path the sum of the log multiplier corrections is absolutely convergent, by comparison to \(\sum 1/x_i\). This argument cannot certify exponential growth on the signed rule from parity frequency alone.

[H] The formulas leave the numerical robust infimum, the fixed-integer minimum cost in general, and a closed expression for the charged integer ergodic value unresolved. The cylinder lower bound uses Haar inputs and cannot be imposed on an individual positive integer. The upper certificate allows edits at odd times, with no implication of escape for the unedited map.

## M. Control-uniformity audit and adversarial checks

[R: Theorem M, Wave 60 §2, Status Tests 53–54 and amendments in Status Tests 59, 64, 76, 93, 116, 117, 133 and 153; several of these rows carry conditional sub-results, none used here (Stage 2, `E2`)] The logical test concerns a derivation using premises valid throughout a control family. A countermodel refutes that implication. It does not refute every possible use of a graph or stopping time. [P] The audit applies this test separately to the two proposed implications.

|Class|171 · Graph obstruction|172 · Stopping or control obstruction|
|---|---|---|
|F0 · periodic linear families|Even fixed affine rules with the same color bound can cycle. No appeal to variable-table undecidability is necessary.|Finite-state solvability does not decide the integer system. The minus map already violates the proposed conclusion.|
|F1 · closed local conditions|The actual finite graph retains positive order. The modular limit loses it, and even the reflected fused limits agree.|Finite positive inputs realize every parity cylinder. The formal all-one itinerary survives all closed finite-register tests.|
|F2 · edit stability|A finite swap or logarithmic set costs zero in any density with bounded edit cost. Bridge-sensitive counts are excluded from that claim.|Finite-window expectations of bounded tests see zero limiting edit mass. There is no exchange of the edit and infinite-horizon limits.|
|F3 · bounded offsets|A ray already works at offsets 1 and 7. Exact fixed-offset congruences are used in the positive theorems, without proving a basin constraint.|The paired policy gives a uniform constructive counterexample if an edit budget of one sixth is allowed. Even sparse steering invalidates uniform multiplier drift.|
|F4 · exceptional mass|Sublinear graph error can hide one ray. No theorem here determines density one of the root basin.|A fair-bit null set can contain the whole bad itinerary. A conditional peak law or a good census does not give the missing basin mass.|
|F5a · rational closure|The word odd, even, even fixes \(1/5\), since its composition is \((3x+1)/8\). Multiplication by 5 gives an integral shifted cycle.|The multiplier \(3/8\) contracts on that very period. A real average with the additive term discarded cannot exclude its repetition.|
|F5b · rank uniformity|Short-cycle enumeration bounds only specified lengths. No upper bound for arbitrary circuit rank follows.|The rate proof is uniform in preview length at fixed exponent. Its constants are not a uniform inequality over arithmetic circuit ranks.|
|F6 · circularity|Reading every directed component would require the unproved global statement. Even bipartiteness does not see even cycles or escape.|Assigning every label its finite hitting time would insert the answer. The exact nested integer HJB keeps its infinite tests visible.|
|F7 · spectral or sieve detection|Hoffman and theta bound sets. They do not isolate the zero residue of a cycle numerator with a sub-square-root error.|Pressure and exponential tilting sum over itineraries. No Fourier bound on one divisibility class is supplied.|
|F8 · information capacity|Schreier local limits and sparse partitions do not encode an injective transport to a uniform odd-adic target.|Quintupling reverses the drift. The KL identity prices biased bits, and does not make their odd-adic images uniform.|
|F9 · lift blindness|A clipped edge can remember its full lift. A residue graph alone cannot, even if scanned at many fixed depths.|For example changing only the offset at 5 to 65 preserves it modulo 64 yet gives \(5\to40\to20\to10\to5\). The single newly exposed lift is exactly where a fair average differs from a worst case.|
|F10 · switchable data|The swap preserves image slots, not every adjacency or every depth of inverse counts. The leading statistics used here cannot restore those attachments.|Histograms of multiplicative decisions do not determine which starting label reaches which basin.|
|F11-NF · norm analogues|Integer order, clipping and ordinary carries add data beyond two local norms. They still permit the reflected control comparison.|Formal polynomial degree gives a different peak despite full binary itineraries. A norm pair supplies no ordered positive orbit proof.|
|F12-GGT · affine geometry|The same group controls local wire repairs at different unit offsets. A relation of group elements does not determine integrality of an affine fixed point.|The slope character supplies log drift and omits the translation that decides the denominator.|
|F-REC · repeated arithmetic records|Root residues and incident paths are counted jointly. Independent probabilities for linked labels would double-count information.|The two clocks share the same peak, so multiplying their probabilities would double-count the record. Fresh increments are used only after ordinary stopping epochs, or via conditional windows. Overlapping previews and proportional integer starts are not independent trials.|
|F-LOC · fixed radii|Only boundedly many centers per changed edge see an edit at fixed radius. The entropy proof extends this to global parameters with an explicit repair bound.|Arbitrarily large fixed previews still miss later surprises with the proved positive gap. Infinite precision on a single integer is a different information model.|

[P] **Adversarial checks.** A 2-cycle is one simple edge. An isolated loop kills proper colorings and acyclic orientations in the raw convention. Critical optional sampling uses stopped cylinders, avoiding a uniform-integrability assumption. The additive zero-drift case explicitly separates bounded horizons. The pure walk uses the clock ending on a one, and the integer census counts the entire terminal lap. The robust pressure construction charges edits per odd input, not per calendar step. It never supplies free positive drift. The rate \(12/19\) is on the growing side of the threshold since \(3^{12}>2^{19}\).

|Disposition|Scope|
|---|---|
|[P][C] Killed at Gate 0|The two proposed global implications. Neither gives a positive bridge or a reason for Lean work.|
|[P][C] Retain|Color and matching criteria, cycle counts, partition and wiring arguments, entropy distinctions, preview and best-choice laws, dual control and paired blocks.|
|[H] Unresolved|Unedited convergence, CF1 all-size 3-colorability, all-prime simple color formulas, remaining low-palette and small-flow limits, ordering of all fusion constants, and the exact numerical least robust budget.|

## Reproduction

[C] The Stage-1 verification bundle contains `replay.sh`, `render.sh`, a SHA-256 manifest, four C11 programs (`color.c`, `extrema.c`, `snell.c`, `hjb.c`), six Python standard-library programs (`gate.py`, `tutte.py`, `cycles.py`, `walk.py`, `catch.py`, `hjb.py`), the nine section sources of this text and the full state table `preview.txt` (589,806 state rows). Run it from the bundle directory under a 240 MB address-space cap and a 12 s timeout:

~~~~sh
(ulimit -v 240000 && timeout 12s ./replay.sh)
~~~~

The only repository input is the frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. The runner checks the manifest, compiles the C programs, regenerates every table and the full state file, rerenders the Stage-1 text and compares both byte for byte. Every fenced table below is byte-identical to the regenerated transcripts. A matching digest authenticates the inputs relative to the manifest. The arguments marked [P] are mathematical proofs for inspection.

**Relocation (`E4`).** The individual jobs relocate byte-identically. The Stage-1 runner, however, pins the bundle and the statement to absolute scratch and home locations, so a relocated copy verifies the original location rather than itself: a tampered relocated copy still reported PASS. Before archiving, derive the bundle root from the script location and the statement path from the repository root, or run the jobs individually as the Stage-2 referee did.

[C] **Reading the outputs.** The gate rows list multiplier (0 for polynomial), offset, start, period and orbit. The swap row gives the sources and planted partner, and the ray row gives the label after 256 steps. The sections above specify the graph convention and normalization of every table. All numbers in the generated blocks are exact integers or rationals, including numerator pairs for outward intervals. (Stage 2.) In **walk**, `residue` is the coefficient \(A/\mathbb E_*H=C_W\) of the pole of \(V_{\rm proph}\) at \(\gamma=1\). In **color**, the third field of an `sch` row is the 3-core size; the residue is the Alon–Tarsi coefficient of the **whole** simple graph with the exponents of the list-certificate paragraph. The `12-bit permutations` row counts maps whose 12-step parity word is a bijection on \(1,\ldots,4096\), each asserted. The listed price-curve corners are strict extreme points. In **catch**, the threshold binds only in rows 2, 5, 8, 10 and 13; elsewhere every \(D_r\) window stops.

### gate [C]

```text
3 1 1 2 1 2
3 -1 5 3 5 7 10
3 -1 17 11 17 25 37 55 82 41 61 91 136 68 34
3 5 187 27 187 283 427 643 967 1453 2182 1091 1639 2461 3694 1847 2773 4162 2081 3124 1562 781 1174 587 883 1327 1993 2992 1496 748 374
5 1 13 7 13 33 83 208 104 52 26
5 1 17 7 17 43 108 54 27 68 34
0 1 1 1 1
0 13 1 3 1 7 2
0 31 1 4 1 14 7 11
0 35 13 2 13 26
12-bit permutations 8
swap 6760803201217223474649083762005 9014404268289631299532111682673 13521606402434446949298167524010
ray 8116347118510932544332729297155054716379756620578850303906342299116068440365
```

### color [C]

```text
peak degree -1 1 starts 3:4 4:8
peak degree 3 1 starts 3:4 4:6 5:10
peak degree 3 -1 starts 3:4 4:8 5:14
peak degree 3 5 starts 3:4 4:5 5:8
peak degree 5 1 starts 3:4 4:6 5:8
peak degree 0 1 starts 3:4 4:7 5:8
level 8 4294967294
level 16 4294967292
level 32 4294967295
level 64 4294967292
level 128 162
level 256 29779
level 512 3760835850
sch 3 23 19 165
sch 3 29 25 38
sch 3 31 27 24
sch 3 37 33 4294967128
sch 3 41 37 4294966323
sch 3 43 39 4294966816
sch 5 17 15 9
sch 5 19 17 4
sch 5 23 21 4294967288
sch 5 29 27 4294967268
sch 5 31 29 4294967283
sch 5 37 35 212
sch 5 41 39 4294967077
sch 5 43 41 4294967024
simple S 3 through 257: 53 vertex + edge pairs
simple S 5 through 257: 53 vertex + edge pairs
```

### extrema [C]

```text
bare: map N alpha nu deficiency freeOddCycles
3+ 64 39 25 14 0
3+ 65536 38984 26552 12432 0
3+ 1048575 623636 424939 198697 0
3- 64 37 27 10 0
3- 65536 38978 26558 12420 0
3- 1048575 623633 424942 198691 0
3d5 64 38 25 14 1
3d5 65536 38981 26555 12426 0
3d5 1048575 623637 424938 198699 0
5+ 64 41 23 18 0
5+ 65536 41813 23723 18090 0
5+ 1048575 668932 379643 289289 0
CF1 64 34 30 4 0
CF1 65536 33538 31998 1540 0
CF1 1048575 536675 511900 24775 0
CF1 786431 524287 262144 262143 0
CF1 full shell k=20: collisions by depth 0..19
0 0 18195 0 5101 0 1104 0 286 0 61 0 19 0 6 0 2 0 0 0
fusion alpha: N 3+ 3- 3d5 5+ CF1
32 13 14 14 14 13
48 20 20 20 21 21
64 27 27 27 29 26
80 33 35 34 35 34
96 41 40 40 42 42
112 48 48 47 49 46
simple Schreier: q p alpha nu unmatched
3 5 3 2 0
3 7 3 3 0
3 11 5 5 0
3 13 5 6 0
3 17 7 8 0
3 19 7 9 0
3 23 10 11 0
3 29 12 14 0
3 31 12 15 0
3 37 15 18 0
3 41 16 20 0
3 43 17 21 0
3 47 19 23 0
3 53 22 26 0
3 59 24 29 0
3 61 24 30 0
3 67 27 33 0
5 3 1 1 0
5 7 3 3 0
5 11 5 5 0
5 13 5 6 0
5 17 7 8 0
5 19 8 9 0
5 23 10 11 0
5 29 12 14 0
5 31 12 15 0
5 37 15 18 0
5 41 17 20 0
5 43 17 21 0
5 47 18 23 0
5 53 22 26 0
5 59 24 29 0
5 61 25 30 0
5 67 27 33 0
```

### tutte [C]

```text
short cycles | k | representatives | CF depths 0,1,2,branch
CF 3 19 10 8 1 0
  affine PhG 1 0 1
integer 3 D 3+ 3- 3d5 5+
eventual S mult/simple 3 4/4 4/4 4/4
CF 4 63 47 15 1 0
  affine PgpD 0 0 1
integer 4 D 3+ 3- 3d5 5+
eventual S mult/simple 4 8/8 8/8 8/8
CF 5 215 173 39 0 3
  branch PPhpD
  branch PPgpG
  branch PghGD
integer 5 D 3+ 3- 3d5 5+
  PPhpD 1/2 1/2 1/2 1/2 1/2
eventual S mult/simple 5 22/22 24/24 24/24
CF 6 832 703 123 4 2
  affine PPPhpG 3 2 1
  affine PPhhGD 2 0 1
  branch PhpgDG
  affine PhhGPG 2 0 1
  branch PhgDpG
  affine PhGPhG 1 0 1
integer 6 D 3+ 3- 3d5 5+
  PhgpDG 0 1/6 0 0 0
  PhgDpG 0 0 1/6 0 0
  PhGDPg 0 0 0 1/6 0
  PDGphg 0 0 1/6 0 1/10
  PgphGD 0 1/6 0 0 0
eventual S mult/simple 6 52/52 54/54 52/52
graph n m T21 T12 T20 T02 T11 F2 F3 F4 F5 P3 P4 P5
D 12 16 46408 2000 33804 0 752 0 0 0 0 540 147744 6443280
3+ 12 19 202016 37264 94716 0 5993 0 0 0 0 60 45216 2775600
3- 12 18 122696 13608 65160 0 2864 0 0 0 0 120 68400 3712320
3d5 12 18 130876 18668 71658 2538 4117 0 2 192 2700 150 68448 3689820
5+ 12 18 128580 17560 71118 1962 3812 0 10 348 3924 162 68928 3695220
CF1 12 18 116136 12804 59112 0 2603 0 0 0 0 120 62352 3487680
D 20 28 164430896 1239464 106142184 0 265188 0 0 0 0 20808 291730464 170270341920
3+ 20 34 3956754088 472712528 1385168400 0 24897663 0 0 0 0 864 37656000 37522787040
3- 20 33 2422824920 177804432 962920008 0 12113214 0 0 0 0 1416 56829888 50286756960
3d5 20 33 2274731436 240982692 740389302 15688710 14381264 0 10 32400 6345684 1362 50728032 46115706780
5+ 20 32 1414876588 82172480 597860298 3845070 6767650 0 14 24180 2813292 2934 79435968 63724741740
CF1 20 34 3169561864 357496840 872152416 0 15177906 0 0 0 0 576 28768176 31805651520
S3s 5 5 30 5 28 0 4 0 0 0 0 36 252 1040
S3m 5 10 87 348 0 112 20 1 48 567 3328 0 0 0
S3s 7 10 616 220 378 54 79 0 2 24 108 18 672 7020
S3m 7 14 1213 4752 0 1288 191 1 120 3213 35776 0 0 0
S5s 7 8 196 16 144 0 9 0 0 0 0 48 1296 11520
S5m 7 14 819 3168 0 448 84 1 192 5103 53248 0 0 0
S3s 11 18 111128 43108 55944 9840 7624 0 8 540 9528 48 17136 739800
S3m 11 22 222929 923280 0 255568 18828 1 688 86913 3476608 0 0 0
S5s 11 18 111128 43108 55944 9840 7624 0 8 540 9528 48 17136 739800
S5m 11 22 222929 923280 0 255568 18828 1 688 86913 3476608 0 0 0
S3s 13 22 1448304 566894 633462 115890 68384 0 22 3120 102468 126 95928 7916100
S3m 13 26 2883283 12045592 0 2994472 166625 1 1720 487107 37034560 0 0 0
S5s 13 22 1282252 518776 472518 98766 54302 0 26 3636 111132 54 63792 6302700
S5m 13 26 2524899 10993632 0 2527912 130188 1 1944 544887 39588544 0 0 0
direct edge-subset audits 30
direct cycles graph n C3 C4 C5 C6
D 512 1 1 255 2
3+ 512 4 7 269 202
3- 512 3 7 271 205
3d5 512 5 7 265 101
5+ 512 3 6 262 66
CF1 512 12 14 459 244
CF1 767 12 14 586 245
CF1 1023 12 15 906 437
CF1 1535 13 15 1162 439
CF1 2047 13 16 1802 822
S3s 2003 4 8 22 52
S5s 2003 4 8 24 54
```

### cycles [C]

```text
q gen generic edges exceptional roots max-special L safe-p-greater-than
3 A 10 17 8 10 93
3 B 10 17 8 10 93
5 A 12 30 9 12 1361
5 B 12 30 10 12 1379
```

### walk [C]

```text
outward /10^14
no-rise 28631539653000 28631539653001
residue 83183756852216 83183756852217
1/4 127499229023213 127499229023214
1/2 182724324549032 182724324549033
3/4 348859265178868 348859265178869
9/10 847821479053422 847821479053423
```

### snell [C]

```text
r   1/4   1/2   3/4   9/10   discounted   log   log-cost   q5-discount   q5-log-cost  (count/lo-hi; scale 2^24)
1 1/18780786-18780787 1/21640896-21640897 1/26027449-26027450 1/29980555-29980556 1/18688495-18688496 1/6802575-6802576 1/5753999-5754000 1/22823382-22823383 1/6984199-6984200
2 1/19598834-19598835 1/24510719-24510720 1/34716278-34716280 1/48305197-48305199 2/18688495-18688496 1/8778647-8778648 2/5753999-5754000 2/22823382-22823383 2/6984199-6984200
3 3/19789207-19789208 3/24668019-24668020 2/34716278-34716280 1/59707809-59707810 4/18688495-18688496 3/9728791-9728792 3/7282114-7282115 3/24729848-24729849 3/7295836-7295837
4 4/20075196-20075197 4/26141115-26141116 4/40276731-40276732 3/63433561-63433562 8/18688495-18688496 4/10061949-10061950 6/7282114-7282115 7/24798218-24798219 7/8115500-8115502
5 10/20319454-20319455 10/26528077-26528078 7/40481292-40481294 5/73572604-73572606 15/18746595-18746596 10/11104463-11104464 13/7379585-7379586 13/24925427-24925428 14/8115500-8115502
6 18/20332955-20332956 15/26973425-26973426 15/44079753-44079754 15/76892072-76892073 31/18781502-18781503 20/11104463-11104464 25/7828580-7828581 25/25468387-25468388 28/8115500-8115501
7 37/20572128-20572129 35/27542565-27542566 35/44531964-44531965 21/83343578-83343580 62/18781502-18781503 37/11688966-11688967 50/7848901-7848902 53/25567588-25567589 53/8285375-8285376
8 77/20607059-20607060 70/27606048-27606050 58/46409065-46409066 56/88014487-88014489 124/18781502-18781503 77/11853332-11853333 101/7919560-7919561 101/25598176-25598177 109/8390326-8390327
9 139/20710996-20710997 139/28176312-28176313 133/47463028-47463029 86/90174513-90174514 248/18781502-18781503 146/11979853-11979854 200/8106091-8106092 200/25796526-25796527 218/8390326-8390327
10 301/20796322-20796324 291/28325433-28325434 244/47932341-47932342 217/96363152-96363153 495/18782059-18782060 301/12321926-12321927 400/8131142-8131143 412/25891308-25891309 436/8390326-8390327
11 595/20807947-20807948 526/28501102-28501104 526/49458027-49458028 437/97365486-97365488 987/18789981-18789982 618/12345145-12345146 799/8166938-8166939 812/25893852-25893853 857/8464028-8464029
12 1158/20906677-20906678 1158/28788906-28788907 1075/49747151-49747153 873/102512636-102512637 1979/18791019-18791020 1158/12552310-12552312 1593/8258630-8258631 1605/25956284-25956285 1729/8487449-8487450
13 2390/20934717-20934718 2332/28837987-28837988 2031/50738663-50738664 1934/104521282-104521283 3958/18791019-18791020 2436/12684273-12684274 3186/8283204-8283205 3277/26035959-26035960 3458/8487449-8487450
14 4566/20962220-20962221 4467/29089123-29089124 4361/51351549-51351550 3418/106732614-106732615 7916/18791019-18791020 4809/12709868-12709869 6382/8298839-8298840 6585/26045570-26045571 6892/8490072-8490073
15 9473/21021298-21021299 9222/29196517-29196518 8347/51606362-51606363 7679/110111971-110111972 15827/18791098-18791099 9473/12880758-12880759 12691/8346614-8346615 13072/26064576-26064577 13741/8522170-8522171
d r (0=peak) exact-hits never sum-floor-10000-sqrt max-peak
1 1 574659 0 12898371787 28495741760
1 4 669002 2 15558863834 28495741760
1 8 787527 2 16468824139 28495741760
1 14 880130 0 17260937897 28495741760
1 0 1000000 0 18002684039 28495741760
-1 1 575357 1 12898133410 39246157990
-1 4 670424 9 15568962380 39246157990
-1 8 788028 42 16482524378 39246157990
-1 14 880060 104 17329214210 39246157990
-1 0 1000000 0 18146860559 39246157990
5 1 573897 0 12898465537 336487075618
5 4 668359 29 15583884859 336487075618
5 8 786020 31 16460481315 336487075618
5 14 877585 37 17351584885 336487075618
5 0 1000000 0 18365013664 336487075618
```

### catch [C]

```text
r peak-catch /10^14  stop if D_r and ones <= k
0 28631539653000 28631539653001 0
1 57263079306000 57263079306001 0
2 59061520370765 59061520370766 0
3 76350772408000 76350772408001 1
4 76350772408000 76350772408001 2
5 79744026657730 79744026657731 2
6 83291751717818 83291751717819 3
7 83291751717818 83291751717819 4
8 85861740128800 85861740128801 4
9 86741705930982 86741705930983 5
10 88732573325123 88732573325124 5
11 90769958528396 90769958528397 6
12 90769958528396 90769958528397 7
13 91988361627332 91988361627333 7
14 92799039698269 92799039698270 8
15 92799039698269 92799039698270 9
```

### hjb [C]

```text
direct word checks=116150
uniform block cover: internal=61736 single=7324 paired=54413 H=38 bits=39
three bits: discounted=10 pressure=5 paired-row checks passed
r d count (odd/calendar,edit/calendar) supported corners
2 7 2 1,1/2 1/2,0
2 -1 2 1,1/2 1/2,0
3 7 3 1,1/2 5/6,1/6 1/2,0
3 -1 3 1,1/2 5/6,1/6 1/2,0
4 7 4 1,1/2 13/14,2/7 5/6,1/6 1/2,0
4 -1 4 1,1/2 5/6,1/6 5/7,1/14 1/2,0
5 7 5 1,1/2 13/14,2/7 7/8,5/24 5/6,1/6 1/2,0
5 -1 8 1,1/2 17/18,1/3 49/54,7/27 5/6,1/6 19/24,1/8 5/7,1/14 19/30,1/30 1/2,0
6 7 8 1,1/2 33/34,13/34 113/118,41/118 13/14,2/7 25/28,13/56 7/8,5/24 5/6,1/6 1/2,0
6 -1 12 1,1/2 37/38,15/38 17/18,1/3 49/54,7/27 101/114,25/114 19/24,1/8 43/56,3/28 5/7,1/14 21/31,3/62 19/30,1/30 18/31,1/62 1/2,0
r free-cutoff(+7) free-cutoff(-1)
1 0 0
2 1 1
3 2 2
4 2 3
5 2 4
6 2 5
7 3 6
8 4 7
9 5 8
10 6 9
11 7 10
12 8 11
13 9 12
14 10 13
```

---

## Referee Certification Record (Wave 148)

**Verdict.** `STAGE-2 CERTIFIED WITH ERRATA`: 0 fatal errors, 5 errata (`E1–E5`) absorbed, 11 minor notes (`M1–M11`).

**Replay and integrity.**
- **Digests.** All 23 Stage-1 SHA-256 manifest entries verify: 9 section sources, 6 Python programs, 4 C programs, the two shell scripts, the state table and the manuscript. The frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) digest is confirmed independently.
- **Bounded replay.** Under `ulimit -v 240000` and `timeout 12s` the full runner exits 0 in 6.5 s at 58 MB peak and reports PASS on all integer certificates, the 589,806 state rows and the manuscript bytes.
- **Per-job replay.** Each of the 15 jobs (four compilations with `-std=c11 -pedantic -O3 -Wall -Wextra -Werror`, eleven generators) reproduces its transcript byte for byte from a relocated copy under the same caps. Each takes at most 1.9 s and 58 MB.
- **Tamper detection.** Altering any of `hjb.c`, `gate.py`, a section source or `preview.txt` in place makes the runner fail. **Relocation of the runner fails** (`E4`).

**Independent recomputation.** All referee code was written from the mathematical definitions, without reusing Stage-1 programs. Every job ran under the same caps. There are **564 independent check families (39 for C171, 512 for C172, 13 for Gate 0) plus 230,336 big-integer block executions in two escape certificates, with 0 numerical discrepancies.**
- **Gate 0 (13 checks).** All six integer control cycles, the four CF1 offset cycles, the \(j=52\) swap with \(h>2^{71}\) and gap \((h+5)/6\), the 256-step ray (120 edits, terminal label equal), and the eight 12-bit parity bijections.
- **C171 graph spectra (39 families, more than 500 table entries).** The work below covers degeneracy, arboricity, chromatic numbers, edge colouring, Alon–Tarsi coefficients, cuts, matchings, cycle counts, Tutte rows and independence.
  - **Colouring and degeneracy.**
    - \(d_*\), \(a\), \(\chi\) and the peak-degree rows hold for every \(N\le4096\) and at \(2^{20}\) on all six graphs.
    - The CF1 3-core of \(G_{13}^+\) is exactly \([4,13]\).
    - A verified 3-colouring of CF1 \(G_{1023}^+\) was found, and CF1 is also 3-colourable at 2047 and 4095.
    - \(\chi'=\Delta\) holds exhaustively for \(N\le120\) and via a verified decomposition at \(N=65536\). The only exception is \((5,1),N=3\).
  - **Alon–Tarsi certificates.**
    - The CF1 level reduction was re-derived. All seven `level` residues were reproduced mod \(2^{32}\) by an exact frontier DP and by an independent Gray-orbit tensor network. The \(m=512\) coefficient is nonzero modulo two further primes.
    - All 14 `sch` residues were reproduced.
  - **Simple \(S_p\) (106 graphs, \(p\le257\)).**
    - Connectivity, \(\Delta\), degeneracy, the 3-core, \(a=2\) (all subsets for \(p\le19\), two-forest decompositions beyond), \(\chi=3\) and \(\chi'=\Delta\) all hold.
    - An exhaustive 2-cut enumeration confirms the three-moment cut lemma. It holds from \(p\ge11\) and fails only at \((3,5),(3,7),(5,7)\).
    - Blossom matching gives \(\nu=(p-1)/2\) for every \(p\le1100\).
    - All 34 Schreier \(\alpha\)/\(\nu\) rows match.
  - **Short cycles.**
    - All 12 direct-cycle rows match, including \(p=2003\).
    - \(C_5-N/2\) and \(C_6-N\cdot(0,\frac13,\frac13,\frac16,\frac1{10})\) stay bounded, with no \(\log N\) drift, up to \(N=3\cdot10^6\).
    - The CF1 formulas for \(J,C_3,\ldots,C_6\) hold up to \(N=4.19\cdot10^6\) in both phases.
  - **Tutte rows and bridges.**
    - All 26 Tutte rows (12 values each) were brute-forced over every edge subset.
    - The bridgeless criterion holds for \(N\le2000\).
    - The pairing formula for \(F(S_p;3)\) holds 7 of 7.
  - **Independence.**
    - The 16 bare `extrema` rows match, as does the CF1 half-shell formula for \(k\le21\).
    - All 30 fusion-\(\alpha\) entries match.
    - The rational identities for 32/81, 311/800, 9/400 and 5/36 check exactly.
- **C172 stopping and control (512 checks).**
  - **Critical and boundary-layer cases.** \(3^{\#1(w)}\) solves the critical equation and is the least solution, giving \(V_r(1)=2^r\) for \(r\le10\). Exact policy values hold for \(r\le6\).
    - The all-zeros criterion holds in 86 cases.
    - The boundary-layer limit and the range \(\lambda<3/(2m'(1))\approx11.4668\) are confirmed.
  - **Snell table and state file.** All 135 `snell` cells were reproduced with own outward fixed-point Bellman iteration: equal stop counts, enclosures inside the printed ones, and the down-set property.
    - **All** 589,806 rows of `preview.txt` were compared, with 0 disjoint intervals and 0 flag differences.
  - **Walk, catch and census.** All six `walk` constants, all 16 `catch` rows and thresholds, and all 15 census rows match exactly, including **880,130** exact peak catches at \(r=14\) for \(3{+}\).
  - **Three-bit HJB and prices.**
    - The three-bit discounted and risk-sensitive closed forms and splits match (160 cases).
    - The 20 sharp last-price rows match, and both 2-adic witnesses \(-16/3,-7/3\) were confirmed.
    - Exact MDP thresholds hold for \(r\le8\).
    - All 11 supported-corner lists match, from exact policy iteration.
- **The 1/6 paired-block certificate (hostile).**
  - **Leaf-by-leaf check.** The 61,737 leaves were extracted from the Stage-1 search, used only as a witness generator, and every one was re-checked by an independent big-integer verifier:
    - the leaf cylinders are prefix-free with Kraft sum exactly 1, so they partition the odd 2-adic integers;
    - every one of the **116,150** blocks has length at most precision minus one, edits only at odd inputs, an odd endpoint, and identical parity words under four large lifts;
    - every single leaf has \(U,V\ge0\), and every pair has \(A,B,C,D>0\) and \(AD\ge BC\). The minimum slack is 0, so the cone condition is tight at some leaves.
    - The counts 61,736 / 7,324 / 54,413 and 39 bits are confirmed.
  - **Composed policy, simulated.** The finite-memory policy was simulated on all integer starts \(1\ldots2000\), on 1,001 starts near \(10^6\) and on 360 random 4096-bit odd 2-adic inputs, for up to 30,000 steps. Prefix deficits stay bounded and \(K_n/n\ge0.72>12/19\).
  - **Explicit constants.** From the certificate alone, \(19K_n-12n\ge-1{,}473{,}369\) and \(K_n-6E_n\ge-326{,}984\) at every prefix.
  - **Independent search.** A from-scratch search with a different beam score found a **second, independent certificate at 38 bits**: 60,597 leaves and 114,186 verified blocks.

**Proof audit.** Every [P] argument in C171 and C172 was read line by line, with quantifiers and edge cases.
- **§171.1.** Re-derived:
  - the peeling bounds and level reduction;
  - the three-moment cut lemma (the moment identities, \(Y+Z=1\), \(Y^3-Z^3=s(3+s^2)/4\), and the exclusions \(\{3,7\},\{5,19\},\{3,7,13\}\));
  - the arboricity and Tutte–Berge counts;
  - the triangle conditions.
- **§171.3–171.4.** Re-derived:
  - the Hoffman/theta formula and the leaf reduction;
  - the CF1 half-shell non-convergence argument;
  - the cluster-norm bound \(6\sum(300/8192)^j<1/2\) and the separation threshold \(K-1>24R^{-6}\).
- **§172.1.** Re-derived:
  - the stopped-cylinder argument and the choice of least solution at \(m_a=1\);
  - the Wiener–Hopf identity and Taylor expansion;
  - the two-sided rate, including the cycle-lemma rotation and loss events valid for randomized rules;
  - the catch recursion.
- **§172.2, robust dual.** Re-derived:
  - both directions of \(\rho_{\rm rob}=\max_s(p_*-B(s))/(sp_*)\), including the separating-quadrant step and finite cylinder covers;
  - the counting obstruction with \(\rho_0\approx0.00978\);
  - the paired-block invariant \(D(A,-B)+B(-C,D)=(AD-BC,0)\);
  - the integer funding argument \(x'-7\le\frac34(x-7)\).

The sections were audited to different depths:
- The partition, wiring and oscillation theorems of §171.2 were audited at the level of their stated estimates. Their numerical consequences are confirmed by the limit-consistent finite rows.
- The CF1 collision-by-depth convention and the short-cycle word-scan counts are corroborated only indirectly, through the cycle densities.

No gap breaks a theorem.

**Absorbed errata.**
- **`E1`.** Substantial prior certified results were reused without credit:
  - Dossier #23 Theorems 113.1–113.2 (prophet transform, \(\rho\), ladder rate);
  - Dossier #29 Theorems 2 and 4 (bare chromatic formula and cutoffs; tighter bare enclosures and the strict 3-versus-5 gap);
  - Dossier #45 Theorems 159.5–159.7 and Proposition 159.9;
  - Dossier #46 Theorem 158.4;
  - Dossier #48 §164.3 (girths 10 and 12);
  - Dossier #51 §170.6.

  Attribution is added, and the new content is identified. The \(1/6\) versus \(1/4\) comparison was checked to be like-for-like.
- **`E2`.** Two dependency disclosures were incomplete:
  - The stop-now basin remark cites Dossier #23 Theorem 113.3 with only the Dossier #7 flag. It omits the external-review recommendation on existence of the basin density (Dossier #23 `E2`).
  - The cited status ranges contain undisclosed flagged rows: Lemma 19.1 conditionality in Tests 182–183 and 194, and conditional sub-results in Tests 116–117, 133 and 153.

  Both are now disclosed. None is a proof input beyond the labelled conditional remark.
- **`E3`.** The path-augmentation display asserted \(\chi=\chi_f=3\) for CF1 at every \(N\), while the text proves it only through 1023. The display is now restricted. Beyond 1023 the CF1 values stay in \([3,4]\), and the status remains [H].
- **`E4`.** The replay runner and manuscript pinned absolute scratch and home locations, and a tampered relocated copy reported PASS. The public text is now repository-relative and documents the repair. The individual jobs relocate unchanged.
- **`E5`.** The Stage-1 autopsy and status row overstate novelty for the prophet transform, the bare 3-versus-5 gap and the bare chromatic formula. They also omit caveats:
  - the conditional status of the stop-now basin statement;
  - the range \(0\le\lambda<3/(2m'(1))\) of the boundary layer;
  - the \((q,p)=(3,5)\) exception, where all three colouring numbers equal 2;
  - the fact that the strict integer prefix result uses positive heights and is not an adversarial statement.

  This dossier governs.

**Minor notes.**
- **`M1`.** The 39-bit precision is not minimal. An independent certificate at 38 bits exists. Minimality was never claimed.
- **`M2`.** The third field of the `sch` rows is the 3-core size, but the coefficient is for the whole graph. This is now stated under Reproduction.
- **`M3`.** The orbit-length bound in the CF1 contraction schedule is \(\le2j\), not \(<2j\). Equality occurs at \(j=1,2,4,8\). Corrected.
- **`M4`.** The cut-lemma threshold \(p>19\) is conservative; the conclusion holds for every admissible \(p\ge11\).
- **`M5`.** The `walk` label `residue` denotes the pole coefficient \(A/\mathbb E_*H\), whose sign is opposite to the residue. Clarified.
- **`M6`.** The `catch` threshold binds only in rows 2, 5, 8, 10 and 13. Clarified.
- **`M7`.** The \(r\le15\) tables give no numerical support for the asymptotic rate. Normalized ratios are still rising at \(r=15\), so the statement rests on the proof, and "≍" (not "∼") is essential.
- **`M8`.** The listed price-curve corners are strict extreme points. A parametric oracle can also return a supported non-corner point (for example \((157/192,29/192)\) at \(r=6\), \(d=-1\)). Clarified.
- **`M9`.** Two output labels are not self-explanatory. The `hjb` counters "discounted=10 pressure=5" are undefined in the text. The `12-bit permutations 8` row prints a literal count, though every case behind it is asserted.
- **`M10`.** For \(3d5\) some census starts need up to 539 steps before the 512/256-step cycle protocol settles. The `walk` truncation (date 1100) differs from that of `catch` (1250). Both have no effect on the printed values.
- **`M11`.** The manifest authenticates bytes, not semantics. A coordinated edit of a program and its manifest line would still pass, which is inherent to the design. The explicit \(O(1)\) deficit constants of the paired-block policy are large (see above).

**Scope.** These are paper proofs with exact replayed finite certificates. No Lean work is proposed. Both proposed engines fail the Gate 0 amplification test:
- the parity and extensive graph obstruction;
- the stochastic-domination and priced-control engine.

The \(1/6\) escape certificate concerns **edited** dynamics and implies nothing for the unedited map. The swap, the sparse ray and the \(3{-}\), \(3d5\) and \(5{+}\) controls keep every certified local statistic while changing the orbit question. No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **`Collatz.Conjecture` remains open; neither direction is established here, and no numerical floor, including \(2^{71}\), improves.**
