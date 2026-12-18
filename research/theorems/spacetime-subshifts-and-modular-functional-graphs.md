# Stage-2 Certified Dossier #59 — Spacetime Subshifts, Minimal Wang Tiles, Directional Entropy and Haar Damage of Collatz-Type Maps; Image Laws, Legendre Switching and Carry-Free Trees in Modular Functional Graphs (Continents 185–186)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`**
> - Stage-1 is Wave 130B. Cross-model hostile referee certification is Wave 155. There are `0` fatal errors; errata `E1–E6` and minor notes `M1–M12` are absorbed (see the Referee Certification Record).
> - These are paper proofs with an exact computational replay. No Lean work (0 lines).
> - `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor improves.
> - Both proposed global contradiction engines are **eliminated at Gate 0** (**Tests 212 and 213**).
> - Stage-1 autopsy: [`../autopsies/wave130b-c185-2d-subshifts-and-c186-modular-functional-graphs.md`](../autopsies/wave130b-c185-2d-subshifts-and-c186-modular-functional-graphs.md). Where it differs in scope or attribution, this dossier governs (`E6`).

**Reading key.** [P] gives an argument in the text. [C] marks an exact finite certificate. [R: source] identifies an input, convention or prior result. [H] marks a proposal or open question. No finite table is extrapolated to an infinite family. Referee additions are marked with their erratum or note label.

## Prior-Art Crosswalk

**Read this before citing any item below as new.** No statement of this dossier contradicts Dossiers #1–#58.

| Claim family (section) | Classification | Prior source |
|---|---|---|
| No autonomous digit CA (§1) | **re-derivation** (`E2`) | [Dossier #40](./formal-languages-and-word-polynomials.md) §147.1, “No raw local rule”, same witness \(2b^r,2b^r+1\) |
| Translated bulk languages, strict soficity, \(3d5\) spike, effective-subshift soficity (§1) | new | #40 §147.1 anticipates the \(d=5\) carry chain; [#27](./stopping-dirichlet-and-drawdown-subshift.md) has 1D finite-type thresholds |
| CF1 radix conversion to the full shift (§1.3) | new | CF1 background: [#54](./furstenberg-chaos-and-rcwa-groupoids.md), [#57](./itinerary-permutations-and-rational-base.md) |
| Minimal Wang tiles and colour symmetries (§2) | new | related minimal transducers: #40; [#11](./haar-carry-memory-and-multiplicative-fields.md) Thm 85.2 |
| Directional entropy, nonexpansive interval (§3) | new | #40's \(\log 2\) is a boundary trace, a different object (`M6`) |
| CA speeds, XOR density (9) (§4.1) | extension | [#38](./cumulative-syracuse-and-damage-spreading.md) Part II (Thm 142.1, pre-impact finite support) |
| Haar coalescence for \(3\pm1\); never for \(3d5\) (§4.2) | **re-proof by a new route** (`E3`) | [#32](./coalescence-and-entire-dynamics.md) \(p_{3,d}(h)=1_{d\mid h}\); #38 Thm 142.3; [#20](./real-floor-parity-and-shift-synchronization.md) Thms 20.10, 20.10′ |
| One-step law, \(I_k\) formulas, residue-dependent limits (§§5–6.1) | extension | [#30](./canonical-wraps-and-rational-denominators.md) Prop 127.1 |
| Random circle map and stationary density (§6.2) | **acknowledged re-derivation** (`E4`) | #30 Thms 127.2, 127.3 |
| Uniform contraction (13) (§6.3) | **strict quantitative strengthening** (`E4`) | #30 Cor 127.4 (\(o(N)\)) |
| Single-wrap cycles after (17) (§7.1) | re-derivation (`E4`) | #30 Thm 127.5 |
| Legendre switching, \(\chi(2)\) dichotomy, \(9/(2k)\) law (§7) | new | related two-branch modular graphs: #18, #49, #53, #56 |
| CF1 trees, (18), (19) (§8) | new formula and rate | CF1 reaches 1: #38, #54, #57 |
| Random-mapping EGFs, slot model (§9) | extension (`E4`) | #30 §127.7 benchmark \((N)_l/(lN^l)\) |
| Census of 17,795 graphs (§10) | extension (`E4`) | #30 §127.7 (4,028 graphs). The 1,204 shared graphs agree exactly with #30's census |
| Gate-0 controls (§0.2) | **standard controls** (`E5`) | [#55](./unramified-padic-and-percolation-bootstrap.md) Gate 0; high swap in [#50](./acsv-terras-and-coarse-geometry.md), [#52](./extremal-graphs-and-optimal-stopping-hjb.md), [#56](./quantum-info-and-optimal-transport.md), #57, [#58](./galois-towers-and-ehrhart-lattices.md); sign/offset cycles in #32, #38 |

**Three apparent tensions are consistent:**

- **Entropy.** The bulk vertical rate \(\log(q+1)\) is not #40's boundary-trace \(\log 2\).
- **Quintic \(M_k\to0\).** This holds for the union measure. #30's absolutely continuous density is a multiplicity measure.
- **Infinite XOR at time 1.** This is post-impact damage with \(D_t\ne0\). #38's finite XOR support is pre-impact.

## External Dependency Map

| Imported fact | Source | Used in | Verified by referee |
|---|---|---|---|
| A 1D effectively closed subshift, extended constantly in the vertical direction, is 2D sofic | Durand–Romashchenko–Shen, arXiv:1012.1329 Thm 1.1; LNCS 6300 (2010) | §1.2 (soficity of the \(3d5\) bulk) | statement checked against the primary text |
| Expansive subspaces; directional entropy | Boyle–Lind, Trans. AMS 349 (1997), §2 and Def. 6.1; Milnor, Complex Systems 2 (1988) | §3 | definitions checked against the primary text |
| Lyapunov exponents and propagation speeds of CA | Tisseur, Nonlinearity 13 (2000) / arXiv math/0312136 | §4 | checked |
| \(\lvert\sum_y\chi(f(y))\rvert\le(r-1)\sqrt p\) for \(r\) distinct linear factors | Weil (1948); Lidl–Niederreiter, *Finite Fields*, Thm 5.41 | §7.2 | standard; the Stage-1 secondary citation was replaced (`M3`) |
| Uniform random mapping statistics | Flajolet–Odlyzko, EUROCRYPT ’89, LNCS 434 | §9 | checked; finite values brute-forced at \(m=5,7\) |
| Canonical wraps, stationary density, \(o(N)\) periodic population, single-wrap cycles, census benchmark | Dossier #30 | §§0, 6.2, 6.3, 7.1, 9–10 | cross-checked, including the 1,204 shared census graphs |
| Phase classification \(1_{d\mid h}\); healing for both signs | Dossiers #32, #38, #20 | §4.2 | cross-checked |
| No raw local rule | Dossier #40 §147.1 | §1 | cross-checked |

No result depends on an unproved hypothesis. Every [H] item is an explicit open question.

## Findings at a glance

- **Symbolic dynamics (C185).**
  - The translated digit diagrams of \(3\pm1\), \(3d5\) and \(5+\) are strictly sofic in bases 2, 3 and 6 (and 10 for \(5+\)). The \(3+\) and \(3-\) bulk languages are identical.
  - The \(3d5\) carry spike needs a temporal compatibility test, which is supplied by the effective-subshift theorem.
  - CF1 is strictly sofic in its binary coefficient coding. Radix-3 or radix-6 coding of the mask value gives the full shift.
- **Tiles.** Minimal synchronous Wang tile sets have \((6,36)\), \((7,42)\) quadrant / \((8,48)\) bulk, \((8,80)\) and \((4,8)\) colours/tiles. Language-only fooling sets certify minimality (`M11`). The colour symmetries are exactly \(\{\mathrm{id},\text{complement}\}\) or trivial.
- **Entropy and damage.**
  - Every direction is nonexpansive for the switched systems. Directional entropy has the explicit closed forms (7) and (8).
  - Frozen branches are nonexpansive on a whole closed interval of slopes.
  - Post-impact XOR density is \((1-q^{-|D_t|})/2\).
  - Haar bottom-bit neighbours coalesce almost surely for \(3\pm1\) (new proof of a known result, `E3`). For \(3d5\) they almost surely never meet, with disagreement density having liminf 0 and limsup \(1/2\).
- **Images (C186).**
  - Image fractions keep a \(q\)-adic residue parameter, and \(I_2/2^K\) oscillates between \(19/36\) and \(5/9\).
  - Uniform contraction (13) strengthens Dossier #30's \(o(N)\).
  - Legendre switching splits on \(\chi(2)\): a half-field permutation when \(\chi(2)=+1\), and \(I_k/p\sim9/(2k)\) when \(\chi(2)=-1\). The binary slot model gives \(4/k\) and the uniform model \(2/k\).
  - The CF1 layer formula (18) and the variational rate (19) hold.
- **Gate 0.** Both global engines fail. A stable cycle forces only itself, and \(r\) edits change \(k\)-images by at most \(2kr\).

## Corrected Numerical Summary

Every number below was recomputed by the referee from independently written code. No Stage-1 number changed; the corrections are attributions, citations, notation and reproducibility.

| Quantity | Value | Status |
|---|---|---|
| Width-2 bulk window counts, heights 2/3/4, radix 6 | \(3\pm1\): 208/1080/5296; \(3d5\): 244/1188/5652; \(5+\): 272/1840/11712 | confirmed exactly |
| Same, radix 10, \(5+\) | 784/5424/35272 | confirmed exactly |
| Radix-2/3 strip sets (`strip.txt`) | 72 sets | 72/72 identical |
| Wang tiles (colours, tiles) | quadrant \(3\pm1\) (6,36), \(3d5\) (8,48), \(5+\) (8,80), CF1 (4,8); bulk \(3\pm1\) (6,36), \(3d5\) (7,42), \(5+\) (8,80) | upper = lower bound |
| Vertical entropy | \(\log4\) (\(q=3\)), \(\log6\) (\(q=5\)), \(\log4\) (CF1, wide strips; narrow width-2 strips grow like \(3^t\), `M10`) | exact sums, \(n\le20\) |
| XOR density at time 1 | \(1/3,\ 2/5,\ 1/2\) for \(q=3,5\), CF1 | confirmed |
| Typical right front per step | \(\log_61.5=0.2263\) (\(q=3\)), \(\log_{10}2.5=0.3979\) (\(q=5\)) | simulation 0.2230, 0.3959 |
| Lyapunov constant | \(\rho(1/32)=0.99566<1\) | confirmed |
| \(I_2/2^K\) (C, \(3\pm1\)) | alternates \(19/36,\ 5/9\) | confirmed |
| U limits | \(5/6\); \(3/4\) vs \(25/36\) | confirmed |
| Legendre recursion | \(3/4,\ 5/8,\ 17/32\) (\(\chi(2)=-1\)); \(3/4,5/8,9/16\) (\(+\)) | confirmed |
| \(k(u_k+v_k)/2\) at \(k=2\cdot10^6\) | 4.49995 \(\to9/2\) | confirmed |
| Distinct rational root tests through depth 16 | 4180 \(=F_{19}-1\) (a [C] corroboration; distinctness is proved for all depths, `E6`) | confirmed |
| CF1 layers, \(k=24\) | \(B_{24}=46197\), \(S_{24}=178222\) | confirmed |
| Rate constants | \(\theta=0.7729078\), \(2^{\theta-1}=0.85436\), \(B_{24}^{1/24}/2=0.78222\) | confirmed |
| Finite random-mapping values | \(432751/117649\), \(1960/429\), \(4737986/823543\), \(148529/27027\) | brute force over all maps |
| Depth-16 constants (\(\times10^{-15}\)) | uniform 106537478005364.38…, slot 183254883412050.04… | inside stated enclosures |
| Census | 17,795 graphs, 485 small-graph checks; prime totals 2924623 / 2811763 over classes of 623 / 603 | 587,235/587,235 fields identical |

---

**[H] The Collatz conjecture remains open.** [P] Both proposed global arguments fail at Gate 0. The proofs below concern symbolic systems, damage and finite functional graphs. None excludes an exceptional positive orbit of the original map.

[P] Labels apply to the entire paragraph, display, table or proof they introduce. [P] denotes a paper argument, [C] a bounded exact computation, [R: source] an imported fact or convention, and [H] an open assertion or a proposed hypothesis. All logarithms are natural unless a base is displayed. Directions use **increasing significance to the right**. A line means both points on the unit circle.

### Main findings

* [P] For the four integer maps the translated digit diagrams are strictly sofic in bases 2, 3 and 6, also in base 10 for the quintic. A single exceptional transition for the offset 5 needs a temporal compatibility test. The binary carry-free diagram is strictly sofic too. Encoding the **integer value of the mask** in radix 3 or 6 instead gives the entire full shift.
* [P] No autonomous digit CA on the indicated full shifts implements the shortcut. The genuine switched digit systems have **every direction nonexpansive** and explicit directional entropy. The frozen integer branch automorphisms have a whole closed interval of nonexpansive slopes, despite only three linear forms in their entropy. At a random cut their right front is usually much slower than its supremum.
* [P] Flipping the bottom bit of a Haar input gives infinitely many disagreements immediately. For the ternary multipliers with offsets \(1,-1\) the paired trajectories nevertheless meet almost surely. With offset 5 they almost surely never meet and the spatial densities of disagreement oscillate between liminf 0 and limsup \(1/2\).
* [P] Canonical image laws retain a \(q\)-adic modulus parameter even after rescaling. The two-step image fraction need not converge even for powers of two. A uniform loss argument proves contraction across modulus parameters. Binary CF1 has an exact image-counting formula and an exact variational exponential rate.
* [P] Legendre parity has two different inverse processes. Along primes with \(\chi(2)=+1\) a permutation already covers half the field. For \(\chi(2)=-1\) the large-depth survival constant is \(9/2\), in a joint range specified below. The matching binary random model has constant 4.
* [C] The accompanying 17,795 graph records give the entire image-loss sequence and cycle spectrum, with 485 independent small-graph checks. The last section is a reproducibility guide.

## 0. Target, control tests and stopping decisions

[R: `Collatz/Statement.lean`, namespace `Collatz`] The target is that every positive natural reaches 1 under halving on even inputs and \(3n+1\) on odd inputs. [C] The replay verifies the frozen SHA-256
`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`.

[P] Write
\[
 T(2u)=u,\qquad T(2u+1)=qu+c,\qquad c=(q+d)/2.
\]
The labels \(3+,3-,3d5,5+\) mean \((q,d)=(3,1),(3,-1),(3,5),(5,1)\). At \(3+\) the skipped state is even, hence never 1. An avoiding trajectory either repeats or tends to infinity since infinitely many returns to a bounded set force repetition. For CF1 a mask represents a polynomial over \(\mathbb F_2\), low coefficient first. Its rule is \(P/z\) on even masks and \(((1+z)P+1)/z\) on odd masks, with addition by XOR. Thus an odd integer mask goes to \(x\mathbin{\mathrm{xor}}\lfloor x/2\rfloor\). CF with offset \(D\) substitutes the odd mask \(D\) for 1.

[R: `docs/METHODOLOGY.md` §§1–3, `docs/STATUS.md` §§1–2, especially the base-six locality barrier, Tests 28/28b, 97, 154 and 194–209] The separation sought here must survive sign, offset, carry-free and sparse-edit controls. [R: [Dossier #30](./canonical-wraps-and-rational-denominators.md)] The canonical wrap family is certified in Dossier #30: Proposition 127.1, Theorems 127.2, 127.3 and 127.5, and Corollary 127.4. In particular the scaled random trajectory (Thm 127.2, re-derived in §6.2), the stationary-density series (Thm 127.3; only the uniqueness argument of §6.2 is new), the sublinear periodic population (Cor 127.4, \(o(N)\); §6.3 strengthens it quantitatively), the single-wrap cycles (Thm 127.5; the example after (17)) and the census with a random-mapping benchmark (§127.7; extended in §§9–10) are antecedents (`E4`). The image-support problem below requires additional arithmetic information.

### 0.1 Two one-page engine specifications and autopsies

[H] **185.** Encode an avoider as supported rows with a persistent boundary or advancing front. Try to force at least \(\exp((h(v)+\epsilon)L)\) different width-bounded strips of length \(L\) by defect proliferation, against the language bound \(\exp(h(v)L+o(L))\). Gaps are (1) producing independent defects from one marked trajectory and (2) showing that even a periodic positive defect forces excess strip growth using the actual offset.

[P] **Kill.** Repeating an allowed supported cycle has no such proliferation. Even the entire unmarked translated language for \(3+\) agrees with \(3-\), as proved below. A bounded boundary change at every odd step can drive escape while the interior still satisfies a finite carry equation. The inference from a single mark to positive excess entropy fails before any entropy estimate. A rule that explicitly checks the boundary can see these edits, but still needs a new argument about the marked orbit.

[H] **186.** A cycle below the lift cutoff persists in every larger canonical graph. An escaping prefix survives until the first wrap. Try to amplify these witnesses to at least \(\epsilon m\) vertices of depth \(k(m)\to\infty\) in the image, against an \(o(m)\) bound. Gaps are (1) amplification of a stable cycle, (2) uniformity of unwrapped survival over a positive fraction of starts and (3) an encoder for character parity.

[P] **Kill.** A stable cycle forces only its own vertices. Fixed-depth image losses are insensitive to a sparse set of outgoing edits, even if the edits are met at every step on the ray. Specifically, if \(r\) outgoing edges differ, the two \(k\)-images have symmetric difference at most \(2kr\), by iterating the nonexpansion of set difference in cardinality under a common function and changing at most \(r\) sources. The all-depth contraction below for \(3-\) coexists with its cycles. Character parity already sends 1 to \(1/2\bmod p\) rather than 2 for \(p>3\). Moreover reduction modulo \(m>1\) never intertwines the shortcut on all integers, since \(0,m\) fail for every \(m>1\) and all four maps: \(T(0)=0\) but \(T(m)\ne0\bmod m\) whenever \(m\) is even, while for odd \(m\) the images \(0\) and \(c\ne0\bmod m\) differ (`M8`; the restriction to \(3+\) in Stage 1 was unnecessary). No amplification follows from a genuine stable cycle or a small image fraction.

### 0.2 Executable common gauntlet

[R: [Dossiers #55](./unramified-padic-and-percolation-bootstrap.md) Gate 0, [#50](./acsv-terras-and-coarse-geometry.md), [#52](./extremal-graphs-and-optimal-stopping-hjb.md), [#56](./quantum-info-and-optimal-transport.md), [#57](./itinerary-permutations-and-rational-base.md), [#58](./galois-towers-and-ehrhart-lattices.md), [#30](./canonical-wraps-and-rational-denominators.md), [#32](./coalescence-and-entire-dynamics.md), [#38](./cumulative-syracuse-and-damage-spreading.md)] These are standard repository controls, not new theory (`E5`). The two-edit cycle and the high swap at \(r=52\) appear verbatim in Dossier #55. The high swap family is in #50, #52, #56, #57 and #58. The sparse \(\{1,7\}\) ray is the control of Dossiers #43 and #44. The \(3-\) and \(3d5\) cycles are the standard sign and offset controls. [C] `gate.py` gives the following exact witnesses. A pair in the second column is (period, maximum) for shortcut time. The fixed integer cycles survive reduction at \(2^{24},2^{25}-1,2^{26}\).

| Control | Witness | What it tests |
|---|---|---|
| \(3-\) | \(5:(3,10),\ 17:(11,136)\) | same unmarked bulk, small periodic set compatible with recurrence |
| \(3d5\) | \(187:(27,4162)\) | the carry spike does not prevent cycles |
| \(5+\) | \(13:(7,208),\ 17:(7,108)\) | local branch arithmetic, exact modular persistence |
| CF | \(D=1\) fixes 1, \(13,31,35\) give \(1,7,2\), \(1,14,7,11\), \(1,16,8,4,2\) cyclically | transfer of the binary parity code alone |
| Two edits | \(d(5)=d(11)=7\) gives \(5,11,20,10\) cyclically | same slopes, two modified edges |
| High swap | \(h=(4^{52}-1)/3,\ w=(4h-1)/3\) | \(w>h>2^{71}\), swap the two targets |
| Sparse ray | from 101, use 1 for \(x=3\bmod4\), 7 otherwise on the odd ray | 512 strict increases, 6, 6, 7 edits below 4096, 8191, 16384 |

[P] The two high sources are odd, \(T(w)=2h\), and \(T(2h)=h\). Their exchange preserves the **entire indegree vector** for any cutoff including both sources and plants the high two-cycle when it includes \(2h\) too. This is a target permutation, outside the bounded-offset control. Each ray successor is odd and exceeds \(3x/2\), so the edit count through \(X\) is \(O(1+\log X)\) by geometric growth. The CF1 control itself has no nontrivial polynomial cycle, proved in §8. Its offset variants test cycle blindness of the common encoding. [C] At mask 35 the cycles \(13,26\) and \(7,21,14\) also avoid 1. None of these examples is a counterexample to the frozen problem. [C] No Lean code was written and the repository was left untouched.

# Part I. Continent 185

## 1. Three different objects and the exact translated language

[P] Put \(D_b=\{0,\ldots,b-1\}\). The supported **quadrant** of \(n>0\) is
\[
 x_{j,i}=\lfloor T^i(n)/b^j\rfloor\bmod b,\qquad j,i\ge0 .
\]
Its rows eventually vanish to the right. This family has a distinguished left edge and is not shift invariant. A limit in the quadrant may lose finite support. Define the **bulk** \(\Sigma_b\subset D_b^{\mathbb Z^2}\) by allowing exactly arrays whose every finite window occurs arbitrarily far from both edges in supported quadrants, with the starting integer allowed to vary. Equivalently take all limits of translates with both distances tending to infinity. Vertical depth is free since \(2^i n\) reaches \(n\) in \(i\) steps. We use the same convention for the auxiliary digit and state arrays. No conclusion about a single fixed orbit's orbit closure is intended.

[R: [Dossier #40](./formal-languages-and-word-polynomials.md) §147.1, “No raw local rule”] [P] **No claimed autonomous full-row CA exists** (re-derivation, `E2`). Dossier #40 already refutes any bounded-radius raw-digit rule with the same witness pair \(2b^r,2b^r+1\). New here are only the CF1 and base-10 instances. On an integer input \(2b^J\) and its odd neighbor, the outputs are \(b^J\) and \(qb^J+c\). They differ at a digit at or above \(J\), however large \(J\) is. For CF1 use \(2^J,2^J+1\). More simply, \(T(bn)\ne bT(n)\) for even \(b\) and odd \(n\). Even in the bulk a single input row has several successors. Thus one cannot assign the requested map \(F_6,F_{10},F_{\rm CF1}\) a unique CA exponent. We compute the actual shift action and its canonical branch CAs separately.

[P] **Parity lemma.** Prescribing \(t\) branch bits gives exactly one residue \(r\bmod 2^t\). Indeed the two lifts at each next bit lead to opposite next parities, because the current multiplier after removing the common denominator is odd. In CF1 the corresponding multiplier has constant coefficient 1. For the integer maps put
\[
 e_i=T^i(r)\bmod2,\quad p_i=q^{e_i},\quad
 a_i=\sum_{j<i}e_j,\quad A_i=T^i(r),\quad L_i=2^{t-i}q^{a_i}.
\]
Then \(T^i(r+2^t w)=A_i+L_iw\) through \(i=t\).

### 1.1 Window theorem for every integer base

[P] For width \(m\) and \(t+1\) rows, let \(M=b^m\). Form the following set of vectors, removing duplicates. For every \(r\), let \(u\) run over the union of the grids \(j/L_i,\ 0\le j<L_i\), and let \(Z=0,\ldots,M-1\). Include
\[
 \boxed{ \big( L_i Z+\lfloor L_i u\rfloor\bmod M\big)_{0\le i\le t} } . \tag{1}
\]
The reduction applies to the whole entry. For \(3d5\) only, also consider each odd transition \(s\) with both \(L_su,L_{s+1}u\) integral and
\[
                b^J L_su\equiv A_s+1\pmod {L_s}\quad\text{for arbitrarily large }J. \tag{2}
\]
In (1) subtract 1 before reduction at each tied row \(i\le s\), where tied means \(L_i u\in\mathbb Z\). The resulting union is the **exact** rectangle language. Its size is \(p_b(m,t+1)\).

[P] **Proof.** Cut at digit \(J\), put \(B=b^J\), and divide \(w\) by \(B\). Away from endpoints, the quotient vector is (1) with \(u\) the fractional part and \(Z\) the integral part modulo \(M\). Every open cell is attained for large \(J\), and gives the same floors as its left endpoint. In a limit at a grid point, take \(w=B(Z+u)+\eta\), allowing adjustment modulo \(BM\) and using the nearby integer side of \(u=0\) if necessary. Here \(\eta=o(B)\). At a tie the signed correction \(R_i=A_i+L_i\eta\) is integral. A negative sign rounds down, a nonnegative sign rounds up. The tied indices are an interval since the exponent of 2 in \(L_i\) decreases and the exponent of \(q\) increases. On consecutive ties \(2R_{i+1}=p_iR_i+de_i\). A nonnegative integer cannot become negative, even at \(d=-1\), by integrality. A negative one can become nonnegative only at \(3d5\), with \(-1\mapsto1\). Thus uniform rounding is already in neighboring cells. A mixed rounding needs
\[
 B(L_s Z+L_su)\equiv A_s+1\pmod {L_s}.
\]
[P] This is (2). Conversely set \(\eta=-(A_s+1)/L_s\) and take \(Z\) sufficiently large in its residue class. Then \(w\) is integral along the indicated sequence and the tied corrections have the asserted signs by the same recurrence. Membership in the eventual cycle of multiplication by \(b\) modulo \(L_s\) is a finite test. In particular, using only the part of \(L_s\) supported on primes of \(b\) can give a wrong answer.

### 1.2 SFT covers, including the exceptional phase

[P] An SFT is specified by finitely many forbidden finite patterns. A sofic system is a sliding-block image of an SFT. Use horizontal colors \((p_i,c_{i,j})\) and vertical digits \(x_{j,i}\). The color \(p_i\) is constant across a row. With \(c_i=c_{i,j}\) require
\[
 p_i x_{j,i}+c_i=2x_{j,i+1}+b c_{i,j+1},\qquad -1\le c_i\le p_i-1. \tag{3}
\]
In a supported diagram the initial carry is \(de_i\). At a remote cut it is the low input times \(p_i\), plus \(de_i\), minus twice the low output, divided by \(b^J\). This gives (3) except that \(3d5\) can also have \(c_i=3\), necessarily with low input \(b^J-1\) and low output 1 for large \(J\). Directly, \(3\ell+2y=5\) for the positive input deficit \(\ell\) and low output \(y\). This spike occurs at most once in a finite time word in the bulk by the tie argument.

[P] **Completeness of the ordinary SFT.** At any cut write \(u_i=\sum_{r\ge1}x_{j-r,i}b^{-r}\in[0,1]\), \(Y_i=\sum_{r\ge0}x_{j+r,i}b^r\in\mathbb Z_b\), where the latter means compatible residues modulo powers of \(b\). Summing (3) gives \(p_i u_i-2u_{i+1}=c_i=2Y_{i+1}-p_iY_i\). For a finite time word, \(\gcd_i L_i=1\). Choose integers \(h_i\) with \(\sum h_i L_i=1\), put \(u=\sum h_i u_i,\ Z=\sum h_iY_i\). Then
\[
 k_i=L_i u-u_i\in\mathbb Z,\qquad Y_i=L_iZ+k_i .
\]
Indeed \(L_i u_l-L_lu_i\) is integral by iterating the recurrence and clearing \(2^{|l-i|}\) with the earlier \(L\). The corresponding difference for \(Y\) has the opposite sign, by the same identity. Changing \(u\) by an integer with the opposite change in \(Z\) normalizes it. At ties \(u_i=0\) or 1. Opposite adjacent choices would require \(c_i=-2\) or \(c_i=p_i\), both excluded. With consistent rounding the vector is in (1), as are its carries by the recurrence. This proves exactness for the ordinary part. It also proves that equal branch labels plus all carries are an SFT presentation for \(3\pm1,5+\). Arbitrary rows of this SFT are allowed only when their common edges match.

[P] **The spike guard.** We give the details because freely stacking the individual \(3d5\) transducers overgenerates. With the extra color 3 allowed, \(c_s=3\) forces \(u_s=1,u_{s+1}=0\) and forces the same spike at every cut farther left. There can be only one such transition in the plane, since two would be seen at a common cut. Use one temporal marker at \(s\) if a spike is present. At that marker define the rational orbit \(R_s=-1,\ 2R_{i+1}=p_iR_i+5e_i\), solving backwards as necessary. It starts its future at 1. It has only powers of 3 in past denominators and powers of 2 in future denominators. For each finite word containing the marker,
\[
 R_i=A_i-L_i(A_s+1)/L_s .
\]
At a cut with a spike, the condition (2) is exactly
\[
            b^J u_i+R_i\in\mathbb Z \quad\hbox{for all rows of the word} \tag{4}
\]
for arbitrarily large common \(J\). Indeed \(u_i\equiv L_i u\bmod1\), and the Bézout identity makes these simultaneous congruences equivalent to \(b^J u-(A_s+1)/L_s\in\mathbb Z\).

[P] For clarity, here is a finite-label implementation of (4) for the required bases. In the past read away from the marker by \(u_i=(2u_{i+1}+c_i)/p_i\), in the future by \(u_{i+1}=(p_i u_i-c_i)/2\). Before the first nonintegral value they must be respectively 1 and 0 by the tie rule. Once nonintegral, the denominator in the past only increases on odd inverse steps, in the future it doubles at every step. The same denominator growth applies to \(R\) after its first failure of integrality.

* [P] On a side whose denominator prime divides \(b\), all \(R_i\) on that side must be integral. No further condition on \(u_i\) is needed there.
* [P] In radix 2 on the past side the first failures for \(u_i\) and \(R_i\) must coincide, including no failure. This suffices. At the deepest past denominator \(3^a\), two units can be matched by a power of 2. The order of 2 is \(2\cdot3^{a-1}\), since \(4=1+3\) and cubing raises the valuation of the difference from 1 by exactly one. Matching at that index propagates toward the marker by invertibility of 2 modulo powers of 3.
* [P] In radix 3 on the future side require simultaneous first failure and check the next two positions as well. At denominator \(2^a\) the required ratio of the numerators of \(-R_i\) and \(u_i\) must be a power of 3. For \(a=1,2\) this is automatic for units. For \(a\ge3\) the subgroup consists exactly of units \(1,3\bmod8\), since \(9=1+8\) and squaring raises that valuation by one. The ratio modulo 8 is unchanged after denominator 8 by the two recurrences. Matching the deepest denominator propagates back by odd \(p_i\). Thus the test at 8 suffices.

[P] In these tests the side supported on primes of \(b\) imposes only a lower bound on \(J\). The other side, if present, allows an unbounded progression. The first-failure checks compare finitely many symbols locally, propagating a flag in the column from each actual 3 until failure, then at most two more steps. The required pre-failure transitions are exactly \(c_i=p_i-2\) in the past and \(c_i=0\) in the future. A first differing transition computes the new fraction from the previous 1 or 0. A bounded flag can store the first three future fractions. The temporal labels consist of branch, marker, prescribed integral stretch and first failure, with the next two unit numerators when needed. Require at most one marker. For every finite word containing it, compute the prescribed labels out from it and reject any discrepancy or forbidden denominator. Words without a marker need no arithmetic restriction. This is an effectively closed one-dimensional condition, since violations have finite witnesses. A 3 forces the row marker, while the marker need not force a 3. Propagation is by implications from the active flags, so a column with no spike can have all flags inactive.

[R: B. Durand, A. Romashchenko and A. Shen, “Effective closed subshifts in 1D can be implemented in 2D”, in *Fields of Logic and Computation*, LNCS 6300, Springer (2010), 208–226; extended version “1D effectively closed subshifts and 2D tilings”, [arXiv:1012.1329, Theorem 1.1](https://arxiv.org/pdf/1012.1329) (`M4`)] A one-dimensional effectively closed subshift copied constantly in the perpendicular direction is two-dimensional sofic. [P] Apply this once to the temporal labels, add the column checks and (3), then project. This proves soficity of the actual \(3d5\) bulk, even retaining its raw branch and carry symbols. The raw marked system with just (3) and the extra 3 would be an SFT but a proper overestimate. For example take whole rows of maximal digits before and at the spike and zero after. Prescribe even branches throughout the past and the genuine \(1,4,2\) future after the spike. Now change a remote future bit. All small windows occur, since the altered area alone is an ordinary marked zero diagram, yet (4) fails with every \(u_i=0\) there. Thus even the exact raw branch-and-carry closure here is not SFT. The full auxiliary simulation is SFT.

### 1.3 The carry-free alternatives

[P] In coefficient coordinates put \((Sx)_j=x_{j+1}\). Away from the boundary the two transitions are \(S\) and \(S+I\) over \(\mathbb F_2\). Every schedule and every finite input word can coexist by the parity lemma. Both maps are onto, since solving \(x_j+x_{j+1}=y_j\) needs only a seed and propagation in both directions. The branch-marked system is SFT. The same coefficient embedding in a larger alphabet just forbids the extra letters.

[P] **Radix conversion theorem.** In contrast, for digits of the ordinary nonnegative integer mask in base \(b\) with an odd prime factor, the unmarked bulk is the full \(b\)-shift in two dimensions. Fix \(t+1\) rows, width \(m\), and force the first \(t\) steps odd by starting with the low mask 1. Add widely separated high bit blocks. A block \(V\) shifted by \(h+t\) contributes to row \(i\) the integer mask value of
\[
             z^h P_i V,\qquad P_i=z^{t-i}(1+z)^i .
\]
There is no overlap between different blocks or the low 1, so their integer contributions add.

[P] The vectors \((\mathrm{val}(P_i V))_{i=0}^t\) span all residues modulo every odd integer \(D\). For each \(k=0,\ldots,t\) take the alternating Boolean difference over the subset of input positions in the support of \((1+z)^k\), setting other bits to zero. The input range has diameter \(k\). For \(i<k\) no output bit sees all these inputs. At \(i=k\) exactly one output bit sees them all (align the two extremes), and the difference of their XOR is \((-2)^{r-1}\) for \(r\) inputs, multiplied by a power of 2 for the position. This gives a triangular matrix with unit diagonal modulo \(D\). Choose shifts \(h\) arbitrarily high with \(2^h=1\bmod D\) and repeat disjoint copies to realize coefficients, including negatives modulo \(D\). Write \(b=2^v b_o\) and take \(D=b_o^{J+m}\). The low residues modulo \(2^{v(J+m)}\) can all remain 1. Every digit window at position \(J\) leaves an interval of length \(b^J\) for each lower part, longer than \(2^{v(J+m)}\) for large \(J\). Choose residues with the required low congruence there and fit their odd parts independently. Since any input has an arbitrarily long even prehistory, this proves the claim. In these bases area entropy is \(\log b\) and directional entropy is infinite on every nonzero vector. A literal digit-only Wang presentation of this full shift can simply use free site labels on one constant edge color.

### 1.4 Why the unmarked arithmetic closures are strictly sofic

[P] **Two-island proof.** For any proposed test radius \(R\), use at time 0 two widely separated identical digit islands for the integer \(2^{2R+4}\), shifted apart by \(N\) digits. At time 1 halve the first and apply \(q/2\) to the second. In the past double both, and after time 1 halve their sum. Use ordinary terminating real expansions when possible, and floor digits at every integer position otherwise. Outside the seam any finite stack of halving rows is legal by (1), using a common positive rounding perturbation. Near the seam the islands remain disjoint by choosing \(N\) large compared with \(R\). Each radius-\(R\) window sees only one rule and is legal by the same argument. Yet summing the carry equation for the finite-support pair across space forces \(2Y=pX\) with **one** \(p\), impossible. The left zero tail excludes any spike and the carries vanish outside the pair by boundedness and the zero low fractions. For binary CF1 use two isolated ones on a zero background with \(S\) at one island and \(S+I\) at the other, shifts at other times. This proves non-SFT without appealing to a one-dimensional follower test. Together with the covers it gives **strictly sofic** for all four integer maps at all requested bases and for CF1 in binary.

[P] For comparison, the literal supports of positive rows are not a closed subshift, so they have no SFT/sofic classification in that category. A prescribed boundary and a right-zero tail are external conditions. A memoryless site factor of a finite-state cover need not retain the cover's finite type. No separate two-dimensional notion of “synchronized” is needed here. The row devices below read one pair of digits per edge and synchronize their state when the mode and a sufficiently long digit pair are known.


## 2. Literal Wang tiles and minimality

[P] **Encoding contract.** Vertical colors are the actual digits. A horizontal path must recognize exactly one adjacent row pair, with no help from other rows, one tile per column, no rotation or recoding. In the quadrant use a set of allowed west colors, zero-padded input and output, and eventual zero carry. In the bulk test bi-infinite row pairs. These are intrinsic minima for that synchronous interface. Asking for a minimum independent of the interface leaves unspecified the projection, block size, boundary and whether extra rows can validate a pair.

[P] For \(b=2q\), take all tiles with south digit \(x\), north digit \(y\), west \((p,c)\), east \((p,v)\), where \(p=1,q\), \(c=-1,\ldots,p-1\), with 3 added on the odd \(3d5\) branch. For the \(3d5\) quadrant also add 5 there as a west-only color. The complete enumeration is
\[
 x\equiv c\bmod2,\quad
 v\in\left\{\left\lfloor\frac{px+c}{b}\right\rfloor,
                 \left\lfloor\frac{px+c}{b}\right\rfloor-1\right\},\qquad
 y=(px+c-bv)/2 .
\]
Start in \((1,0)\) or \((q,d)\). In CF1 take west \((e,x)\), east \((e,x')\), south \(x\), north \(x'\oplus ex\), and start with \(e=x\). This uses 8 tiles. In either case summation or bit comparison gives the correct supported rule, and the only initial mode consistent with parity is the correct one.

[P][C] The counts below are (vertical colors, horizontal colors, tiles). The two row counts at \(3d5\) differ because an unrestricted stack of its bulk row tiles still needs §1.2's guard to realize the full translated system.

| Map | Bulk pair | Quadrant pair |
|---|---|---|
| \(3+\), \(3-\) | \(6,6,36\) | \(6,6,36\) |
| \(3d5\) | \(6,7,42\) | \(6,8,48\) |
| \(5+\) | \(10,8,80\) | \(10,8,80\) |
| CF1 | \(2,4,8\) | \(2,4,8\) |

[P] **Lower bounds.** Each state has a left context forcing its mode and carry. In the quadrant the first digit determines the mode. Ordinary states are reachable at large cuts. For \(B=b^J\) vary a low input \(n\) of the prescribed parity and the parity of its higher quotient. The carry is one of \(\lfloor(pn+de)/B\rfloor\) and that number minus 1, with the choice toggled by the high parity. Each ordinary floor \(0,\ldots,p-1\) occurs on an interval of positive proportional length. The spike uses \(n=B-1\), and the initial 5 uses the empty prefix. For bulk ordinary states the two modes have distinct graphs. In a far-left block one may impose a mode-separating island as in §1.4, independently of the low fraction to any fixed accuracy at the chosen cut. Equivalently the ordinary formulas in §3 below are local, and a separating island can be placed farther left than their radii. The spike uses an infinite maximal-to-zero tail which excludes halving. For a fixed mode the last paired digit determines the incoming-to-that-digit carry modulo \(b\), hence uniquely on the bulk range, and then the outgoing one.

[P] Every listed edge admits a right continuation, since the next input parity alone selects the required outgoing carry among the two choices. In the quadrant take the higher input arbitrarily large, then terminate. For a bulk right context, equality of digit tails \(X,Y\) at a cut implies \(2Y=pX+c\) in the compatible residue ring. Choose \(X\) avoiding the finitely many coincidences of two such affine expressions, possible even after the current digits are prescribed. This forces the cut color from the right. If two such contexts shared a presentation color, splicing at the cut would accept a forbidden pair. The empty prefix at west color 5 also separates it, because starting any of the other odd carries with its distinguishing suffix gives a wrong output, and its own suffix cannot start after an interior prefix. For CF1 an island with input 1 fixes the mode and the last equation recovers the next input. The suffix forces both by its first input and a later 1. Thus distinct states require distinct colors. To count **tiles** even in a presentation splitting states, take a witnessing path for each edge, forcing the incoming state from the left and outgoing from the right. Sharing the very same tile would allow splicing on either side, so both states and both digits would have to agree. Each vertical digit occurs. This proves the bounds.

[P] **Why extra validation is unavoidable in the full plane at offset 5.** Even an arbitrary horizontally complicated strip recognizer using only the bare input/output digits on vertical edges cannot impose a condition across more than one transition. For a concrete counterexample in base 6, take a row with all digits 5 at negative positions and zero elsewhere, except that its units digit is 1. Its low fractional value is 1, so with the incoming spike the next row can be the ordinary integer 3 (low fraction 0). Indeed the translated inputs are \(2\cdot6^J-1\), whose next values are \(3\cdot6^J+1\). Now demand the ordinary halving successor of that 3, the terminating expansion of \(3/2\). Each pair separately occurs. Give the first row a backwards halving history and the last one a forwards halving history. The pair with left tails \(5\to0\) forces a spike. Since 2 divides the base, the following transition must be odd by (4), whereas the finite nonzero pair \(3\to3/2\) forces halving. Stacking independently accepted pairs would accept this illegal array. This explains why the bulk pair count is an exact minimum for its stated problem but cannot be a digit-edge-only presentation of the whole offset-5 plane.

[P] **Color symmetries.** Use the same digit permutation on both vertical sides, a permutation of horizontal colors, and preserve orientation. For ordinary integer tiles the two mode components have different sizes (their ordinary graphs are strongly connected, by freely joining separated input blocks under the local rule). The extra transient/spike colors are distinguished by reachability. Thus a symmetry must commute with halving. Halving's constant fixed rows are 0 and \(b-1\), since \(x=\lfloor x/2\rfloor+q(x\bmod2)\). If the permutation fixes 0, pairing a digit with next digit 0 forces commutation with floor-halving. Induct on the binary parent tree, where the two children could still be swapped, but the output of a pair with first digit 0 forces preservation of parity (0 and \(q\) cannot be interchanged). Hence the permutation is identity. The other possibility is digit complement, which sends \(c\) to \(p-2-c\), as substitution shows. It is a symmetry of the ordinary bulk, destroyed by the spike and by the west condition (even 0 would become \(-1\)). Once digits are fixed the horizontal colors are forced by the distinguishing contexts. CF1 complement fails on the all-ones odd transition, so its symmetry is trivial. The two ordinary ternary bulk languages coincide at all sizes, while the boundary output at input 1 is respectively 2, 1, 4 for the three offsets. The spike separates the third bulk language already on short words.

## 3. Directional entropy and expansiveness

[P] **Reconciliation with Dossier #40 (`M6`).** The [Dossier #40](./formal-languages-and-word-polynomials.md) value \(h_{\rm top}=\log 2\) is the entropy of the time trace of the first \(j\) digits at the boundary of a supported quadrant. The vertical rate \(\log(q+1)\) below counts bulk strips with a free unmarked branch. These are different objects, so there is no contradiction.

[R: J. Milnor, “On the entropy geometry of cellular automata”, *Complex Systems* 2 (1988), 357–385, for the notion of directional entropy (`M5`); M. Boyle and D. Lind, “Expansive subdynamics”, *Trans. Amer. Math. Soc.* 349 (1997), 55–102, [§§2 and 6, Definition 6.1](https://sites.math.washington.edu/~lind/Papers/ExpansiveSubdynamics.pdf)] A line is expansive here when a bounded-width strip about it determines the whole diagram. Directional entropy counts patterns in fixed-width neighborhoods of \([0,Lv]\), taking \(\limsup L^{-1}\log\) of their number and then the supremum over widths. [P] For \(v=(x,t)\), reverse both signs to take \(t\ge0\). Horizontal entropy is \(|x|\log b\) in the arithmetic and binary systems below, since any fixed number of rows costs only bounded extra information over the horizontal input. Their area entropy is zero by (1), with at most exponentially many grids in time, and by the finite binary cones. Positive area entropy in the radix-converted CF system was handled separately.

### 3.1 Integer branches, \(b=2q\)

[P] On the ordinary bulk let \(H\) be division by 2 and \(M\) multiplication by \(q\), with
\[
 (Hx)_j=\lfloor x_j/2\rfloor+q(x_{j+1}\bmod2),\qquad
 (Mx)_j=q(x_j\bmod2)+\lfloor x_{j-1}/2\rfloor .
\]
These are invertible by separating the two digit parts. They commute, by checking finite digit strings representing nonnegative reals with terminating expansions and then continuity. The two modes are \(F_e=M^e H\), \(e=0,1\). Their Bernoulli product measure is invariant since each splits independent uniform digits into independent uniform factors, moves one stream, and recombines. The other realization, the boundary rule, uses **one** choice for the whole row. For \(c<q\) the odd injection at the units digit fills the vacant residue. \(c=4,q=3\) can ripple through arbitrarily many digits, as \(6^J-1\mapsto3\cdot6^J/2+1\) illustrates.

[P] **Frozen mode theorem.** Put \(A=-(t+x)\log2,\ B=(et-x)\log q\). Then
\[
 h_e(x,t)=(A+B)_++(-A)_++(-B)_+
          =\tfrac12(|A+B|+|A|+|B|).
 \tag{5}
\]
The nonexpansive lines are exactly
\[
                    -t\le x\le et,\qquad t>0 .
\]
All nonzero directions have positive entropy. There is an interior change of entropy formula at \(x=t\log_b(q^e/2)\).

[P] **Strip proof of expansiveness.** For \(t>0\) cut row \(i\) at \(j_i=\lfloor ix/t\rfloor\). Between successive cuts the multiplier is \(r_i=(q^e/2)b^{j_i-j_{i+1}}\). The pair of coordinates \((u_i,Y_i)\) as in §1.2 transforms to \((r_i u_i-\ell_i,r_iY_i+\ell_i)\) with \(\ell_i\) in a fixed discrete rational lattice (bounded denominators). This follows from (3) followed by a bounded change of digit cut. Two diagrams agreeing on a wide strip have small differences of \(u_i\), so the two \(\ell_i\)'s coincide at each step. Differences then scale by \(r_i\) in the real, 2-adic and \(q\)-adic components, the last two given by CRT on \(Y_i\). A bounded two-sided orbit of such differences is zero in each component with nonzero log growth. The three growth rates per unit of the scaling parameter are \(A+B,-A,-B\) in the \(L\) parametrization. Outside the closed cone these rates are all nonzero. One must still handle the two real expansions of a terminating number. There is a simpler direct proof there. The forward dependency range is \([-e,1]\), and the inverse range is \([-1,e]\), by the inverse digit splittings. For a line moving faster to the right than \(e\), a discrepancy to its right admits a forward chain of discrepancies moving at most \(e\) per step, by the inverse rule. It must cross a sufficiently wide strip. A discrepancy to its left has a backward chain and likewise crosses. Reverse the argument for speed below \(-1\). The horizontal case follows by invertibility.

[P] Inside the cone the expansion ambiguity is decisive. Take the two digit expansions of \(b^{-N}\) and evolve in both directions. They remain the upper and lower expansions of \(b^{-N}(q^e/2)^i\), by continuity from the two sides, also for inverse time. The rightmost difference is at
\[
                  -N+\min(-i,ei).
\]
This follows by extracting the largest integral power of \(b\) dividing that terminating rational. For **every** slope between \(-1\) and \(e\) this half-line of differences stays arbitrarily far to the left of the observation strip when \(N\) is large. Thus just counting zero growth rates on a solenoid quotient would miss an interval of nonexpansiveness.

### 3.2 A strip-counting lemma and the entire unmarked integer action

[P] For \(t>0\) set \(v=x/t,\ n=\lfloor Lt\rfloor,\ j_i=\lfloor vi\rfloor\). Use \(m\) consecutive digits starting at \(j_i\) in each row, \(0\le i\le n\). Fixed shifts of the cuts, bounded thickening, and a bounded number of extra end rows are absorbed by widening or lengthening the strip by constants. For each command word put
\[
 \lambda_i=2^{-i}q^{a_i}b^{-j_i},\quad
 D=2^{\max_i(i+j_i)}q^{\max_i(j_i-a_i)},\quad
 W=D\max_i\lambda_i .
\]
Both maxima in \(D\) include 0. Thus \(D\) is the least denominator clearing all the \(\lambda_i\).

[P] For fixed large \(m\) the ordinary strip patterns are
\[
          \big(\lfloor\lambda_i s\rfloor\bmod b^m\big)_{i=0}^n,
                   \qquad 0\le s< D b^m . \tag{6}
\]
Indeed put all rows over a common cut at the smallest \(j_i\) and apply (1), then discard lower digits. Varying a common positive real input gives the same floors, with the indicated period. A mixed rounding contributes only at a grid boundary of (6), with at most \(n+1\) possible splits there. Hence an upper bound is \(O((n+1)^2 b^m W)\), including the exceptional offset.

[P] For a lower bound under uniform \(s\), each strip word has probability at most \(1/(b^mW)\) up to an inessential factor of 2. Indeed two parameters giving the same word have \(\lambda_i(s-s')=b^m k_i+\delta_i,\ |\delta_i|<1\). The ratios \(\lambda_{i+1}/\lambda_i\) run through a fixed finite set of rational numbers for fixed slope. Clearing their denominators forces \(k_{i+1}=(\lambda_{i+1}/\lambda_i)k_i\) once \(b^m\) exceeds each sum of numerator and denominator. Thus \(D\mid k_0\), and modulo the period the parameter set lies within \(1/\max\lambda_i\) of any representative. Taking a constant word yields (5).

[P] To remove the marks, choose a word with probability proportional to \(W\), then use (6) with uniform parameter. Each displayed row is uniform on its digit block because \(D\lambda_i\) is integral. Both candidate successors can match only if \(H\) and \(MH\) agree on a common inner interval of length \(m-O_v(1)\). Its probability tends exponentially to zero uniformly over schedules since these distinct local functions disagree on a fixed input block, and disjoint trials are independent. Thus the conditional entropy of the command given the displayed pair is at most this probability times \(\log2\), because a nonambiguous pair identifies the command. The entropy chain rule gives
\[
 \log\#\{\text{strips}\}\ge \log\sum_{\rm words} W
                     - n\,o_m(1)-O(1).
\]
The polynomial upper bound gives the reverse exponential rate. This also proves that the unique exceptional event contributes no added directional entropy.

[P] **Closed form for every integer offset at \(b=2q\).** Define \(a=-(1+v)\log 2,\ c=-v\log q\). Then
\[
 \boxed{\frac{h(x,t)}t=\log2+(-a)_+
       +\max\left(0,\ a,\ a+c+\log\frac{1+q}{2},\
                         -c+\log\frac{1+q^{-1}}2\right).} \tag{7}
\]
To see this, up to bounded rounding errors the remaining logarithm in \(W\) after \(n(-a)_+\) is
\(\max_{i,j}\{ia+(i-j)c+(a_i-a_j)\log q\}\).
Replace the maximum of exponentials by the sum at polynomial cost. Summing over independent fair bits contributes \(2^n\) and the mean factor \((1+q)/2\) per index for \(i>j\), or \((1+1/q)/2\) in the opposite order. The resulting linear forms maximize at the four corners of the two index triangles. This proves (7), including irrational slopes. In particular the vertical entropy is \(\log(q+1)\).

[P] **Every line is nonexpansive for the unmarked bulk.** Swap consecutive commands \(01,10\). Since the branch maps commute, the two histories can differ on a single row only. A shifted finite island gives a nonzero discrepancy away from any prescribed finite-width intersection of a nonhorizontal strip with that row. For a horizontal strip put the changed row outside it. The ordinary subsystem alone supplies these witnesses. Thus the entropy can be positive in all directions without a single expansive line.

### 3.3 Binary CF1

[P] With only \(S\), the nonexpansive line is \(x=-t\) and entropy is \(|x+t|\log2\). With only \(S+I\), take its **two-sided spacetime**, since it has no single-valued inverse. Then
\[
 h(x,t)=((x+t)_+-\min(x,0))\log2 .
\]
The nonexpansive lines are \(t=0,\ x=0,\ x=-t\). Indeed every site of the defining triangle determines the missing value given the other two. A strip parallel to no edge has unique extreme vertices in each normal direction. Translating the equation to solve at each extreme enlarges the strip in both directions by at least the minimum positive projection gap, hence codes everything. For the horizontal line take a constant-one row mapping to zero with a backward history. The other two lines follow by affine lattice symmetries permuting the three vertices of this unimodular triangle.

[P] More generally a strip of a fixed word has binary rank
\[
         m+\max_i(j_i+i)-\min_i(j_i+i-a_i)
\]
for sufficiently large fixed \(m\). Its measurements on the first row are translates by \(0,\ldots,m-1\) of the Laurent polynomials \(u^{j_i+i-a_i}(1+u)^{a_i}\). To prove the rank, after any prefix their span equals the entire monomial interval between its extreme exponents. It starts so. When adding a row the two endpoints change by bounded amounts. Use the leftmost translates with new lower exponents and the rightmost translates with new upper exponents as triangular pivots. A left pivot cannot visit an uncovered right exponent since the top of the previous row already reaches within a bounded distance of the new top, and \(m\) is large. The right pivots likewise miss the uncovered left end. This proves induction and the frozen formulas.

[P] In the switched case sum \(2^{\mathrm{rank}}\) over words. As in (6), independent uniform initial bits make each row uniform and command ambiguity has exponentially small probability. Replacing the maximum by the sum over its possible indices now gives
\[
 \boxed{ h(x,t)/t=\log2+(1+v)_+\log2+
             \max(0,-(1+v)\log2+\log(3/2)). } \tag{8}
\]
In particular the vertical rate is \(\log4\). Every direction is nonexpansive by the same commuting swap proof, with shifts for the past. The rank argument is for a sufficiently **wide** strip. For a narrow rectangle the exact formula is the cardinality of the union of the displayed linear images over schedules, not the sum of their ranks.

## 4. Propagation and damage

[R: P. Tisseur, [Cellular automata and Lyapunov exponents, §§3–4](https://arxiv.org/pdf/math/0312136)] We distinguish worst perturbations with a supremum over positions from the typical cut and the averaged required protection radius. [P] Report speeds as nonnegative displacements toward smaller and larger digit indices, in that order. For a typical cut, protect all sites on one side and measure the furthest penetration by changing the other side, through time \(n\). Equivalently for the averaged protection version, vary the entrance cut and protect a specified half-line. Spatial stationarity and monotonicity in the cut identify their same threshold probabilities up to an endpoint convention of one site.

| [P] Rule | Worst and spatial supremum, almost surely | Fixed cut a.s. and mean protection speed |
|---|---|---|
| \(H\) | \(1,0\) | \(1,0\) |
| \(MH\) | \(1,1\) | \(1,\log_{2q}(q/2)\) |
| \(S\), \(S+I\) | \(1,0\) | \(1,0\) |

[P] **Proof.** The radius bounds follow by composition. Changing position \(n\) by a unit changes position 0 at time \(n\) since \(b^n q^{a_n}/2^n=q^{n+a_n}\) is nonzero modulo \(b\). This works at every input (change by \(+1\) or \(-1\) within range), and the leading binary coefficient is 1 as well. For the odd branch, move the input across the real threshold
\(b^{n-1}(2/q)^n=2^{2n-1}/q\)
by changing only digit \(-1\), keeping the integer part. The fractional threshold has denominator \(q\) and is an interior multiple of \(1/b\). This flips output digit \(n-1\), attaining right displacement \(n\). The finite witnessing blocks occur almost surely somewhere for each \(n\) by independent disjoint trials.

[P] For the typical right front with multiplier \(r^n=(q/2)^n\), the varying low fraction fills an interval of length \(r^n\) in output units. For any \(k\) with \(b^k<r^n\) it can cross a multiple of \(b^k\), changing the tail at or above \(k\). Conversely a change there requires the actual low fraction of the output at that cut to be within \(r^n/b^k\) of either endpoint, since the high input was fixed. This follows first for terminating strings by real division and then by limits (or by truncating each pair on a common high interval). Uniform output digits give probability at most \(2r^n/b^k\). Summing this bound through time \(n\) at \(k\ge n(\log_b r+\epsilon)\) gives a summable error. The same bounds apply to shifted protection cuts. The claimed a.s. and mean limits follow by summability and bounded speeds. Halving and the two binary linear rules do not propagate right. No invariant choice of the boundary mode follows from Bernoulli digits alone on a two-sided row. In particular, these numbers cannot be assigned to an autonomous Collatz digit CA.


### 4.1 The genuine bottom-bit perturbation

[P] Couple \(2U,2U+1\) with \(U\) Haar on the 2-adics. After \(t\ge1\) steps, conditioning on the low \(t\) input bits leaves states
\[
                 A+q^a V,\qquad B+q^{a'}V,
\]
where \(V\) is a fresh common Haar tail, \(a,a'\) the respective odd counts. Write \(D_t=a'-a\). Almost surely simultaneously for every \(t\) the natural density in bit positions of the XOR support is
\[
                \frac{1-q^{-|D_t|}}2 . \tag{9}
\]
If \(D_t=0\) the difference is an integer and the support is finite almost surely. In CF1 the corresponding densities are 0 for equal counts and \(1/2\) otherwise.

[P] Indeed the fractions \((V\bmod 2^{j+1})/2^{j+1}\) are equidistributed almost surely. Every fixed finite leading block has the correct frequency by splitting its overlapping occurrences into disjoint arithmetic progressions and applying the independent strong law. Fixed offsets divided by \(2^{j+1}\) affect only zero density near the finitely many discontinuities. Rescale by the smaller odd power, a measure-preserving circle multiplier. Compare the half-interval indicators at \(s\) and \(q^{|D_t|}s\bmod1\) by partitioning each half into \(q^{|D_t|}\) equal pieces. This gives (9). Adding a fixed integer only carries through finitely many random bits almost surely. For CF1, the nonzero multiplier \((1+z)^a+(1+z)^{a'}\) sends Haar onto a finite-codimension ideal with Haar law, giving the claimed density.

[P] At time one there is **no finite rightward speed**. The densities are \(1/3,2/5,1/2\) for \(q=3,5,\mathrm{CF1}\). This concerns the cumulative front, not every subsequent row. For uniform positive pairs \(1\le U\le N\) the highest changed bit is exactly \(\lfloor\log_2(qU+c)\rfloor\) because \(qU+c>2U\). Its CDF at \(j\) is
\[
  N^{-1}\max(0,\min(N,\lfloor(2^{j+1}-1-c)/q\rfloor)).
\]
For CF1 the XOR is \(2U+1\), so substitute \(q=2,c=1\). There is no uniform probability on all positive integers. A fixed positive pair has finite rows and its cumulative highest-bit limsup divided by time is at most \(\log_2(q/2)\) by the affine growth bound, zero for bounded orbits and for CF1. [H] No universal sharp growth law for unbounded positive starts is inferred. [P] A flip at index \(j>0\) reaches the units bit at exactly time \(j\), since valuation drops by one at each common-parity step.

### 4.2 Recurrence in the count difference and a Haar coalescence theorem

[P] **Active clock.** At time \(t\ge1\), whether the next parities differ is determined by the low \(t\) input bits because both parities contain the same fresh bit with coefficient 1. When they differ, the increment of \(D_t\) is a fresh fair sign. This also works for CF1. Preallocate separate independent bit stacks for active and inactive steps and flip signs predictably as needed. If activity stops the states coincide, since an infinite parity stream specifies a unique 2-adic input. On noncoalescence the active stack is exhausted, so \(D_t\) visits every integer infinitely often almost surely by simple walk recurrence (the probability of hitting 0 before \(N\) from 1 is \(1-1/N\), by the linear difference equation). This argument uses no independence after conditioning on survival. For \(3d5\) at equal counts the difference multiplied by \(2^t\) is \(3^a\bmod5\) on the low representatives, hence nonzero. At unequal counts equality selects at most one Haar tail, a null event. Therefore the two limits 0 and \(1/2\) in (9) occur as liminf and limsup almost surely, and all the discrete intermediate levels recur.

[R: [Dossier #32](./coalescence-and-entire-dynamics.md), phase classification \(p_{3,d}(h)=1_{d\mid h}\); [Dossier #38](./cumulative-syracuse-and-damage-spreading.md) Thm 142.3; [Dossier #20](./real-floor-parity-and-shift-synchronization.md) Thms 20.10, 20.10′] **Attribution (`E3`).** The following theorem is the \(h=1\) case of Dossier #32's classification, after conditioning on the parity of the input. The \(3d5\) never-meet statement is the same classification at \(5\nmid1\). Dossier #38 proves almost-sure healing for both signs. What is new here is the proof route (active clock, \(s=1/32\) Lyapunov drift, finite-set hitting), the density law (9), and the liminf/limsup/time-mean statements for \(3d5\).

[P] **Theorem (re-proof; cf. Dossiers #32, #38).** For \(q=3,d=\pm1\), Haar bottom-bit neighbors coalesce in finite time almost surely.

[P] **Proof.** Wait for \(D=0\), which occurs almost surely by the active clock unless they have already met. Equality with unequal counts has probability zero. At an equal-count stopping epoch the conditional pair has the form \(X,X+\delta\), with \(X\) Haar and \(\delta\in\mathbb Z\) determined by the exposed input prefix. This follows cylinder by cylinder since the common coefficient is a 2-adic unit. Stop next at the first positive return to equal counts and call the elapsed time \(L\). For even \(\delta\), \(L=1\). The following estimates are uniform in \(\delta\) and in the past.

[P] For odd \(\delta\), the active walk starts moving immediately. The probability its first return takes more than \(m\) active steps is \(O(m^{-1/2})\) since reflection at the first zero after the initial sign gives the central binomial probability \(\binom{2l}l4^{-l}\) through \(2l\) steps, bounded by the product \(\prod_{j=1}^l(1-1/(2j))\). At a nonzero count difference \(D\), agreement of the next \(h\) parities means congruence of the current states modulo \(2^h\) by the parity lemma. The affine tail formula bounds its conditional probability by
\[
           2^{\nu_2(3^{|D|}-1)-h}\le 4|D|\,2^{-h}.
\]
For odd exponents the valuation is 1, and successive squarings give \(2+\nu_2(|D|)\) for even exponents. If return needs at most \(\lfloor\sqrt n\rfloor\) active steps but takes more than \(n\) ticks, one of the first \(n\) positions begins an inactive stretch of at least \(\lfloor\sqrt n\rfloor-2\) with \(0<|D|\le\sqrt n\). A union bound yields \(\Pr(L>n)=O(n^{-1/4})\).

[P] At return the signed displacement is
\[
 \delta'=M_L\delta+E_L,\qquad M_l=3^{a_l}/2^l,
\]
using the first trajectory's local odd count and the difference of the two affine offset terms. For \(s=1/32\), \(M_l^s\) is a nonnegative supermartingale with conditional mean factor \(\rho=(1+3^s)/2^{1+s}<1\) by strict concavity, since each marginal fresh parity is fair. Stopping first at \(L\wedge n\ge1\) and applying Fatou gives \(\mathbb E M_L^s\le\rho\). Each deterministic-time offset has absolute expectation at most \(l/2\). Expand the sum of injections, each at most \(1/2\) times a suffix product with mean 1 by marginal independent parity bits. Thus
\[
 \Pr(|E_L|>u)\le\Pr(L>u^{1/4})+
        \sum_{l\le u^{1/4}} l/u=O(u^{-1/16}).
\]
Consequently \(\mathbb E|\delta'|^s\le\rho|\delta|^s+C\). Outside a fixed finite set this gives drift at most \(-1\) in \(|\delta|^s\). Summing the stopped inequality gives finite expected return in epoch units to that set from every finite displacement. On nonabsorption there are infinitely many visits.

[P] Finally take \(d=1\). For an even displacement choose both states even to halve it. For \(\delta=1\bmod4\) take \(X=1\bmod4\), giving branch words \(10,01\) and displacement \((3\delta+1)/4\). For \(\delta=-1\bmod4\) take \(X=2\bmod4\) for \(01,10\) and \((3\delta-1)/4\). These reduce \(|\delta|>1\). At absolute displacement 1 take the smaller translate \(2\bmod16\). Inputs 2 and 3 reach 2 after four steps with equal counts, so every common high extension coalesces. Reflection \(X\mapsto-X\) handles \(d=-1\). All prescriptions have positive conditional probability. On a fixed finite set there is a uniform positive success probability within a bounded number of epochs. Restart on visits separated by that many epochs. The failure probability after \(r\) trials is at most \((1-\epsilon)^r\). This proves the theorem. [C] The two-letter prescriptions were checked through absolute displacement 2048 and the final equal-count collision at 2 and 3 was checked directly. [P] No conclusion about a specified integer follows from a Haar-null exceptional set.

[P] **Additional contrast for \(3d5\).** The time mean of (9) tends to \(1/2\) almost surely. At bounded nonzero \(|D|\le K\), the waiting estimate above and summability give holding times \(O_K(\log t)\). At zero the nonzero integral displacement is at most polynomial in \(t\) almost surely. Expand it as \(3^a/2^t\) plus offset differences, with expected absolute upper bound \(O(t+1)\) even with the initial prescribed parity. Apply Markov at \(t^3\) and sum. Its valuation, hence the next agreement length, is \(O(\log t)\). The active walk spends \(O_K(n^{3/4})\) visits in \([-K,K]\) up to \(n\) almost surely, by the central binomial bound on expected visits \(O_K(\sqrt n)\), Markov and dyadic summation. Multiplying by the holding bound still gives zero time proportion. Let \(K\) increase in (9).

### 4.3 Finite certificates

[C] The following counts are for width 2 and heights 2, 3, 4. `space.txt` gives the larger table, the tile counts and joint histograms of signed count difference, coalescence and Hamming distance over the 2,048 pairs \(2U,2U+1,\ 0\le U<2048\), at times 1–12.

| map | radix 2 | radix 3 | radix 6 | radix 10 |
|---|---|---|---|---|
| \(3+,3-\) each | 16,56,200 | 46,216,972 | 208,1080,5296 | — |
| \(3d5\) | 16,60,224 | 53,237,1049 | 244,1188,5652 | — |
| \(5+\) | 16,64,256 | 60,368,2158 | 272,1840,11712 | 784,5424,35272 |
| CF1 | 12,36,108 | full | full | full |

[P][C] `strip.py` independently constructs the height-\(t+1\) column automaton. From a vector of carries try \(b2^t\) representatives of the high input, since an increment by \(b2^t\) leaves every next digit unchanged and the subsequent carry is determined by the current digits. Every compatible column extends to a positive input by increasing the high part. A higher continuation can be substituted whenever the carries match, by (3). Peeling sources of indegree zero in the reachable state graph retains exactly states reachable arbitrarily late. All 72 sets of rectangles at radices 2 and 3, four integer maps, widths 1–3, heights 2–4 agree **as sets** with (1)–(2).

# Part II. Continent 186

## 5. Definitions and one-step correction

[P] Use \(m\) for cardinality, \(K\) for bit width and \(k\) for iterate depth. Let \(I_k=|f^k(X)|\). A and S use the consecutive lift interval \([l,l+m)\cap\mathbb Z\), respectively \(l=0,\ 1-\lceil m/2\rceil\). Reduce \(T(x)\) into this interval. C is A with \(m=2^K\). U is the specified comparison interpreted as inserting **one on the even shift**, retaining the ordinary odd update. CF1 in C uses polynomial division **before** reduction, equivalently the Gray update on odd masks. Reducing the numerator modulo \(z^K\) first would discard a necessary bit. The same warning applies to ordinary powers of two.

[P] Family B uses the quadratic character with \(\chi(0)=0\), sending squares including 0 through \(A(x)=x/2\), nonsquares through \(B(x)=(qx+d)/2\) over the field. For \(p\nmid 2qd\) the polynomial
\[
     x/2+ ((q-1)x+d)(x^{p-1}-x^{(p-1)/2})/4
\]
is correct at 0 as well. The often quoted degree \((p+1)/2\) for the whole field fails here because reducing \(x^p=x\) leaves degree \(p-1\) from the nonzero offset. On the punctured field one may replace \(x^{p-1}\) by 1. The graphs at \(p=5\) with \(p\mid qd\) are included separately by the piecewise definition, outside the regular hypotheses.

[P] There is no characteristic-two coefficient arithmetic intrinsic to \(\mathbb F_p\) for odd \(p\), or canonical signed polynomial mask. For completeness the extra CF1 rows use ordinary nonnegative masks for A, infinite two's-complement bits on the centered representatives for S, and for B use the nonnegative representative, field halving on squares and the mask \((x\mathbin{\rm xor}2x\mathbin{\rm xor}1)\) divided by 2 **in the field** on nonsquares. This last comparator depends on representatives and is not an intrinsic Legendre-polynomial result.

### 5.1 Closed one-step law

[P] Let \(E\) be the interval of values of \(u\) with \(2u\) in the lift, \(O=[a,a+n)\) those with \(2u+1\) in the lift. For U translate \(E\) by \(m/2\) in the output. Write \(E=[e,e+h)\) after translation. Put \(g=\gcd(q,m),\ P=m/g\), and \(r=\min(n,P)\). The odd output list \(qu+c\) has period \(P\). For \(j\in\mathbb Z\) set
\[
 C_j=\left[\min\left(a+r,\left\lceil\tfrac{e+h+jm-c}{q}\right\rceil\right)
 -\max\left(a,\left\lceil\tfrac{e+jm-c}{q}\right\rceil\right)\right]_+ .
\]
Then
\[
 \boxed{ I_1=h+r-\sum_j C_j . } \tag{10}
\]
Only \(O(q+1)\) translated intervals can meet the progression. For the requested positive odd \(m\), simply take \(a=e=0,\ n=(m-1)/2,\ h=(m+1)/2\). This counts collisions **after** deduplicating odd images. In C, \(a=e=0,\ n=h=r=2^{K-1}\). In U the two collision counts partition the \(r\) distinct odd targets.

[P] More explicitly write \(n=sP+v,\ 0\le v<P\). Every output congruent to \(c\bmod g\) receives \(s\) odd arrows and the first \(v\) distinct progression targets receive one extra. Add \({\bf1}_E\). Thus the exact spectrum follows from the four counts \(m/g,\ v,\ \#(E\cap(c+g\mathbb Z)),\ \sum C_j\) with \(r\) replaced by \(v\) for the last count, plus \(h,m\), by splitting these nested classes inside and outside \(E\). For \(g=1\) the counts of degrees \(0,1,2\) are \(m-I_1,2I_1-m,m-I_1\). Without coprimality the sharp general bound here is \(1+\lceil n/P\rceil\). For odd \(m=3M,\ q=3,d=1\) the first \((M-1)/2\) odd targets \(2,5,\ldots\) have two odd parents and are in \(E\). All remaining congruent targets have one odd parent and are outside \(E\). This gives
\[
 (N_0,N_1,N_2,N_3)=(M-1,(3M+3)/2,0,(M-1)/2).
\]
[C] At \(3^{12}\) this gives \(177146,265722,0,88573\). At \(5^8\) for \(5+\) the vector is \(156249,156251,39063,0,39062\). Both counterexamples are in the requested ranges.


## 6. Exact \(k\)-images and the residue-dependent continuum law

### 6.1 Finite floor formulas, including \(k=2\)

[P] The following formula has cost independent of \(m\) for fixed \(k\). Start with \(x=2^k h+r,\ 0\le r<2^k\). Index the sum by \(r\) and at most \(k\) wrap integers \(j_i\in[-q-2,q+2]\), zero on even steps. Put
\[
 a_0=2^k,\ C_0=r,\quad e_i=C_i\bmod2,\quad
 a_{i+1}=q^{e_i}a_i/2,\quad
 C_{i+1}=(q^{e_i}C_i+d e_i)/2-j_i m+\gamma_i m .
\]
Here \(\gamma_i=1/2\) only on U's even step, otherwise 0. The bound on the wraps follows from the lift interval and \(|d|\le5\). Intersect all the integer half-open intervals
\[
     [L,H)=\bigcap_{i=0}^k
 \left[\left\lceil(l-C_i)/a_i\right\rceil,
             \left\lceil(l+m-C_i)/a_i\right\rceil\right).
\]
Discard empty terms. Each remaining box \(B\) has output interval \([a_k L+C_k,a_k H+C_k)\), modulus \(a_k\) and residue \(C_k\). For any nonempty set \(J\) of boxes let \(D_J\) be their largest modulus, \(c_J\) the corresponding residue, \(U_J,V_J\) the maximum left and minimum right endpoint. Give zero weight to inconsistent residues modulo the smaller powers of \(q\). Otherwise define
\[
 W_J=\left[\left\lceil(V_J-c_J)/D_J\right\rceil-
             \left\lceil(U_J-c_J)/D_J\right\rceil\right]_+ .
\]
Then
\[
           I_k=\sum_{J\ne\varnothing}(-1)^{|J|+1}W_J . \tag{11}
\]
For an explicit **two-step closed sum**, use the same \(W_J\) just on the following list with \(0\le r<4,\ |j|,|h'|\le q+2\), with zero wraps on evens.
\[
 (a_i,C_i)= (4,r),\
 (2p,\ C=(pr+de)/2-jm+\gamma_0 m),\
 (pp',\ (p'C+de')/2-h'm+\gamma_1m)
\]
where \(e=r\bmod2,\ p=q^e,\ e'=C\bmod2,\ p'=q^{e'}\). No iterated traversal of the finite graph is required. Splitting at the box endpoints and counting residues modulo the largest active power instead computes every \(k\)-step multiplicity, as in `paths.py`.

[P] **Proof.** Before step \(i<k\), the multiplier \(a_i\) is even. Thus the prescribed parity is exactly the constant's parity on that piece. Induction gives the affine expression and the lift inequalities are necessary and sufficient. Projection gives a single arithmetic progression, and the moduli are nested by divisibility, so intersection and inclusion-exclusion give (11). This also gives an exact formula at the diagonal \(k=K\) of C. For large depth the all-depth linear-time census in §10 is preferable.

### 6.2 Trajectories and stationary distributions

[P] No pointwise deterministic map of a real scaled coordinate describes the two branches. Consecutive lifts near a generic fixed \(u\) have limits \(u/2\) and \(\{qu/2\}\). For a uniform A start and any **fixed** \(k\), the limit instead iterates
\[
             u\longmapsto\{\beta u\},\qquad
             \Pr(\beta=1/2)=\Pr(\beta=q/2)=1/2
\]
independently at each step. The same holds with centered reduction for S, or with \(1/2\) added on the even branch for U. Indeed in each fixed real cylinder of branches and wraps precisely one initial residue modulo \(2^k\) works, by successive lifting, regardless of wraps at odd \(m\). The small affine offsets displace only finitely many endpoints by \(O_k(1/m)\). Riemann sums prove the path statement. The randomness concerns a uniform initial ensemble at each modulus.

[P] For A with \(q=3\) the unique stationary law is \(\delta_0\). For sufficiently small \(s>0\), \(\mathbb E\beta^s<1\) by the derivative at 0. Nonnegative fractional reduction cannot increase a positive power, so the stationary \(s\)-moment vanishes. For \(q=5\), \(\delta_0\) remains stationary and the unique absolutely continuous stationary probability has the following exact density, reproducing the series of Dossier #30 Thm 127.3. Put \(v_0=1,\ v_{i+1}=\{\beta_{i+1}v_i\},\ P_i=\prod_{j=1}^i\beta_j\). Then
\[
        h(x)=\frac{\sum_{i\ge0}\mathbb E[P_i^{-1}{\bf1}_{[0,v_i)}(x)]}
                         {\sum_{i\ge0}\mathbb E[P_i^{-1}v_i]} .
\]
Indeed \(P_i^{-1}v_i\le P_i^{-s}\) for \(0<s<1\), and \(\mathbb E\beta^{-s}<1\) for small \(s>0\). Each term under the density transfer maps to the next plus a constant from complete wraps. Conservation of the integral makes the sum of those constants exactly 1. For uniqueness, the positivity set of any invariant density is forward invariant modulo null sets under \(x\mapsto\{5x/2\}\). Almost every point belongs to arbitrarily small full cylinders of this map. An interval cylinder maps linearly onto \([0,a)\) up to endpoints and has at most one child not mapping onto the full interval. Paths eventually taking only those exceptional children are countable. At a Lebesgue density point, the relative measure in these full cylinders tends to 1, so the positivity set has full measure. Two different invariant probability densities would yield disjoint positive invariant parts of their difference by equality in the integral triangle inequality, impossible. This argument asserts uniqueness among densities only.

### 6.3 The missing residue coordinate and a uniform contraction theorem

[R: [Dossier #30](./canonical-wraps-and-rational-denominators.md) Cor 127.4] The bound (13) is a quantitative strengthening of the \(o(N)\) periodic-population statement of Dossier #30 (`E4`).

[P] For fixed \(k\), keep \(m\bmod q^k\). Then \(I_k/m\) has a rational limit on that progression, with error \(O_{q,d,k}(1/m)\). To compute it, in (11) scale intervals by \(m\), drop bounded intercepts in the real coordinate, and keep the full congruences. Replace each progression count by length divided by modulus. Although successive parities in the \(r\)-parametrization appear to depend on \(m\bmod 2^k\), reindex by branch and wrap words. Each has a unique \(r\). The final residue modulo \(q^{\sum e_i}\) is independent of \(r\) since the initial term is multiplied by \(q^{\sum e_i}\) and 2 is invertible there. Thus the leading coefficient needs only the indicated \(q\)-adic information. U is restricted to even \(m\). The same proof gives eventual affine quasipolynomials. With the finite word and residue choices fixed, every endpoint is a rounded rational affine expression in \(m\), whose eventual ordering is fixed on a refinement of the progressions.

[P][C] Exact leading coefficients from (11), with \(r=m\bmod q\), are as follows. The entries give \(I_1/m,\ I_2/m\) in that order, up to \(O(1/m)\).

| A or C | first | second |
|---|---|---|
| \(3+\) | \(2/3\) | \(5/9\) for \(r=2\), otherwise \(19/36\) |
| \(3-,3d5\) | \(2/3\) | \(5/9\) for \(r=1\), otherwise \(19/36\) |
| \(5+\) | \(3/5\) for \(r=0\), otherwise \(7/10\) | \(9/20\) for 0, \(51/100\) for 2, \(14/25\) otherwise |

[P] For a direct check of the first column, the entire lower half is covered. Above it each complete odd wrap contributes one residue per \(q\), with \((q-1)/2\) wraps, all coinciding when \(q\mid m\) and distinct otherwise. The endpoint errors are bounded. The second column uses the four initial residues in §6.1. Along dyadic moduli for \(3+\) the second fraction has two distinct subsequential limits. Along odd moduli the same distinction persists. Even at one step S for \(3+\) gives \(5/6\) off multiples of 3 and \(2/3\) on them. U for \(3+\) at powers of two gives first limit \(5/6\), second \(3/4\) for \(r=1\) and \(25/36\) for \(r=2\). Thus an interval transfer of probability alone loses essential support information.

[P] **Uniform contraction, canonical A.** For every compatible modulus parameter \(\mu\in\mathbb Z_q\) let \(M_k(\mu)\) be the above limiting image fraction. On \([0,1)\times\mathbb Z_q\) with product Lebesgue–Haar probability, start with the entire space \(K_0\). Form \(K_{k+1}\) by union of the two images of \(K_k\) under
\[
 (x,z)\mapsto
 \left(\{p x/2\},\ (pz+ed)/2-\lfloor p x/2\rfloor\mu\right),
                    \qquad p=q^e,\quad e=0,1. \tag{12}
\]
Then \(M_k=|K_k|\). This follows by the cylinder argument in §6.1. The real image is the scaled interval and the second image is its output residue ball. Write \(F_k(a)=|K_k\cap\{x<a\}|\) and \(\Delta_k=M_k-M_{k+1}\). Each branch on each fixed-wrap piece multiplies product volume by \(1/2\), since its real factor \(p/2\) cancels the local factor \(1/p\). Thus the total excess of counts with multiplicity over the union is just \(\Delta_k\). Also \(K_{k+1}\subset K_k\). In particular for \(0<a\le1/2\),
\[
 F_k(a)\ \ge\ F_k(2a)/2+F_k(2a/q)/2-\Delta_k .
\]
With \(\kappa=\lceil\log_2 q\rceil\) (renamed from \(r\) to avoid a clash with the residue \(r=m\bmod q\), `M7`), iterating just the first term gives \(F_k(2a/q)\ge 2^{-\kappa} F_k(2a)-2\Delta_k\). Consequently for \(c=(1+2^{-\kappa})/2\),
\[
 2^{-j}\ \ge\ F_k(2^{-j})\ \ge\ c^j M_k-2\Delta_k/(1-c).
\]
Choose \(2^{-j}\) comparable to \(\Delta_k\), or let \(j\) tend to infinity if the loss vanishes. We obtain
\[
  M_k\ll_q\Delta_k^\alpha,\qquad
  \sup_\mu M_k(\mu)\ll_q (1+k)^{-\alpha/(1-\alpha)},\qquad
  \alpha=\log_2(1+2^{-\kappa}). \tag{13}
\]
For the second bound, \(M_{k+1}\le M_k-c_qM_k^{1/\alpha}\) implies a positive constant increment of \(M_k^{-(1-\alpha)/\alpha}\) until zero by convexity. This is uniform even for the positive-log-drift quintic. For \(q=3\) one can strengthen to exponential decay. The multiplicity measure of (12) after \(k\) steps is the random real trajectory law in its first coordinate and dominates the union measure. Hence \(M_k\le a+a^{-s}(\mathbb E\beta^s)^k\), optimized by \(a=(\mathbb E\beta^s)^{k/(1+s)}\).

[P] **Uniformity back at finite size.** In these estimates one can take the error in the scaled image formula at most \(C^k/m\) for some constant \(C=C(q,d)>1\), increasing it for small \(k\). Indeed the branch/wrap list has at most \((2(2q+5))^k\) entries. On each list item real iterates of the affine formula with the same wraps differ from their homogeneous counterparts by \(O((q+1)^k/m)\), and solving the lift inequalities magnifies this by at most \(2^k\). Moving back to output intervals and rounding endpoints costs at most another \(O((q+1)^k)\) factor. A union changes by no more than the sum of these endpoint errors, including empty intervals becoming nonempty. On each interval between endpoints there are at most \(q^k\) residues to round. This avoids the double-exponential inclusion-exclusion estimate. Taking \(k=\lfloor c_0\log m\rfloor\) with \(c_0\log C<1/2\) gives, for some \(\epsilon>0\),
\[
 |\operatorname{Per}(f_m)|\le I_k\ll
 \begin{cases}
 m^{1-\epsilon}&q=3,\\
 m/(\log m)^{\alpha/(1-\alpha)}&q=5 .
 \end{cases}
\]
This applies also to \(I_K\) on C for large \(K\) by monotonicity, choosing \(c_0\) small enough. These are upper bounds, not exact equivalents. Formula (11) and the loss spectrum give the exact values.

## 7. Legendre switching on prime fields

### 7.1 Exact collisions, two steps and periods

[P] Throughout this section \(p\nmid 2qd,\ p\ge5\), and \(\sigma=\chi(2)\). Put \(N(x)=(1-\chi(x)-{\bf1}_{x=0})/2,\ P=1-N\), and \(C(y)=(2y-d)/q\). The indegree is \(P(2y)+N(Cy)\). Its number of doubles is
\[
       \boxed{4n_2=p+\chi(q)-\chi(d)-\chi(-d/q)},\qquad
       n_0=n_2,\quad n_1=p-2n_2,\quad I_1=p-n_2 . \tag{14}
\]
Indeed expand \(\sum_x P(x)N((x-d)/q)\). Each linear character sums to 0 and the paired sum is \(-\chi(q)\), since \(x/(x-d)\) runs over the field except 1 as \(x\ne d\). The delta terms contribute \(-\chi(d)-\chi(-d/q)\). This proves error \(O(1/p)\) in the fraction. A square dilation conjugates any two maps with the same \(q\) whose offsets differ by that square factor.

[P] For all \(k\) let \(J_0(y)=1\) and
\[
  J_{k+1}(y)=1-(1-P(2y)J_k(2y))(1-N(Cy)J_k(Cy)).
 \tag{15}
\]
Then \(I_k=\sum_y J_k(y)\) by taking the union of the two possible parents. In particular, the following closed character sums give \(I_2\).
\[
\begin{array}{ll}
 \sigma=+1:&(p+1)/2+\sum_y N(y)N(Cy)N(C^2y),\\
 \sigma=-1:&(p+1)/2-N(C0)+\sum_y N(y)N(C(2y))P(Cy).
\end{array} \tag{16}
\]
For positive sign the squares permute. For negative sign every nonsquare parent has a square parent. A nonzero target therefore survives two steps if it has a nonsquare \(C\)-parent, or if it is nonsquare and \(2y\) has a nonsquare \(C\)-parent. Add the surviving zero. The formulas handle repeated roots too. For distinct roots \(l_i(y)=a_i(y-r_i)\), a triple product with signs \(\eta_i=+1\) for \(P\), \(-1\) for \(N\), has sum equal to one eighth of
\[
 p-\sum_{i<j}\eta_i\eta_j\chi(a_i a_j)
 +\Big(\prod_i\eta_i\Big)\sum_y\chi\Big(\prod_i l_i(y)\Big)
 +\sum_i\eta_i\prod_{j\ne i}(1+\eta_j\chi(l_j(r_i))).
\]
This is direct expansion using the paired sum above. A cubic character trace remains, so independence alone cannot give the exact integer.

[P] **Square case.** Write \(o=\operatorname{ord}_p2,\ R=\operatorname{ord}_p(q/2),\ c_*=d/(2-q)\). The square sector has 0 and \((p-1)/(2o)\) cycles of length \(o\). The nonsquare cycles are exactly \(c_*\) if nonsquare, and the translates \(c_*+a\langle q/2\rangle,\ a\ne0\), wholly contained in the nonsquares, each of length \(R\). In fact
\[
       I_k=(p+1)/2+\sum_y\prod_{j=0}^k N(C^j y),
       \qquad |\operatorname{Per}|=I_{R-1}.
\]
An orbit staying nonsquare for \(R\) consecutive values is cyclic, so the maximum tail is at most \(R-1\). This follows from conjugating \(B\) by translation to multiplication and the impossibility of leaving the square sector. These facts give exact component counts after counting the surviving cosets.

[P] **All signs and all lifts.** For any branch word of length \(l\), a fixed point of its composite must satisfy
\[
 (2^l-q^{a_l})x=
 \sum_{i<l}2^i q^{a_l-a_{i+1}}
           \big(de_i-2m j_i+2m\gamma_i\big). \tag{17}
\]
Use the field and drop the wraps for B. Test the candidate's entire branch word in the appropriate convention. A zero field denominator with zero numerator means testing all field elements, a zero denominator alone with nonzero numerator means none. For the integer lifts use exact division, interval and wrap tests. The real denominator cannot vanish. Induction proves (17), and every fixed point has unique decorations. Subtracting counts of proper divisor periods and dividing by \(l\) gives the spectrum. This is a classification by finite congruences for each fixed period, including prime powers and Mersenne moduli. For example (Dossier #30 Thm 127.5, `E4`) for \(q=3,d=1\), an all-odd orbit with just the last transition wrapped once requires \(x+1=2^l m/(3^l-2^l)\) by writing \(T(x)+1=3(x+1)/2\). For \(l\ge3\) and \(3^l-2^l\mid m\) this indeed gives \(x_i+1=2^{l-i}3^i m/(3^l-2^l)\) before the wrap. The largest is at most \(m\) since \(3^{l-1}\ge2^l\), and all are even before subtracting 1. For Mersenne \(m=2^r-1\) this is exactly \(\operatorname{ord}_{3^l-2^l}(2)\mid r\). At \(l=3\) the modulus is 19 and the order 18, explaining the extra length-three orbit at \(r=18\). No universal collapse of the ternary-power or Mersenne graphs is implied.


### 7.2 A two-type inverse law with a growing-depth range

[R: A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann (1948); in the form of R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1997), Theorem 5.41 (`M3`)] For a product of \(r\) distinct linear factors over \(\mathbb F_p\) the absolute quadratic-character sum is at most \((r-1)\sqrt p\). [P] Expand the product of sign indicators. For any prescribed signs on \(l\) affine forms with distinct roots the probability for uniform \(y\) is \(2^{-l}+O(l/\sqrt p)\), including a correction at at most \(l\) zeros. We apply this only after checking distinctness.

[P] For \(\sigma=+1\) the roots of the \(k+1\) tests are \(B^j(0)\). They are distinct for \(k<R\). Therefore \(I_k/p=1/2+2^{-k-1}+O((k+1)/\sqrt p)\) in this range. Taking \(k=\lfloor\log_q p\rfloor\) works since \(0<q^j-2^j<p\) through that depth. In particular
\[
        |\operatorname{Per}|=(p+1)/2+
         O_q(p^{1-\log_q2}+\sqrt p\log p).
\]

[P] For \(\sigma=-1\), ignore for the moment any zero encountered in the tested tree. An A-parent exists precisely at a negative target and then is positive. A B-parent is accepted when its independently tested sign is negative. Two successive A steps cannot occur. To justify the independence limit, include the root test \(y\) and all B-parent tests. The roots of the latter are forward images of 0 along chronological words beginning with B and containing no AA. A word of length \(n\) gives \(dD/2^n\), where \(D\) is odd, starting with 1 at length 1. Appending A leaves \(D\) untouched, appending B at step \(n\) gives \(qD+2^{n-1}\). The reduced denominator records length. At fixed length the last B is at \(n\) or \(n-1\), detected modulo \(q\) by the distinct residues \(2^{n-1},2^{n-2}\). Peel that B and a possible last A, then repeat. The roots are distinct over the rationals. Clearing powers of 2 shows they remain distinct for \(p>2|d|(2q)^{k+1}\), for example by \(D\le\sum_{j=0}^{n-1}q^{n-1-j}2^j\le q^n\). [C] The rational-root test gives 4180 distinct tests including the root through depth 16 for each multiplier. [P] The excluded zero events have total probability \(O(2^k/p)\).

[P] Thus at fixed \(k\) the conditional survival probabilities \(u_k,v_k\) for positive and negative types in the limiting tree obey
\[
 u_0=v_0=1,\qquad u_{k+1}=v_k/2,\qquad
 v_{k+1}=u_k+v_k/2-u_kv_k/2,\qquad
 I_k/p=(u_k+v_k)/2+O_k(p^{-1/2}).
\]
At negative targets the two successful subtrees use disjoint test sets by the decoding just proved. The first two densities are \(3/4,5/8\) for **both** character classes. The third is \(17/32\) for negative sign against \(9/16\) for positive sign.

[P] **Sharp tail.** The sequences decrease to zero by survival and the fixed point equations. For \(k\ge1\),
\[
 v_{k+1}=(v_k+v_{k-1})/2-v_kv_{k-1}/4,\qquad
 w_k=(2v_k+v_{k-1})/3,\quad
 w_k-w_{k+1}=v_kv_{k-1}/6.
\]
Monotonicity gives \(1-v_k/4\le v_{k+1}/v_k\le1\). Hence \(1/w_{k+1}-1/w_k\to1/6\) and \((u_k+v_k)/2\sim9/(2k)\).

[P] **Simultaneous range.** Explore only reached vertices, stopping after \(L=\lfloor(\log_2 p)/4\rfloor\) sign tests. For an initially fair type the expected positive and negative population at each generation in the ideal tree is \((1/2,1/2)\) since each negative gives one positive parent and each vertex gives one negative parent with probability \(1/2\). Expected tests through depth \(k\) are at most \(1+k\). The stopped decision tree has at most \(2^L\) leaves, each with probability error \(O(L/\sqrt p)\) by the character bound on that path. Applying this also to the truncated event, and bounding ideal truncation by Markov, bounds the total error by
\[
 O\big((1+k)/L+2^L L/\sqrt p+2^k/p\big).
\]
This proves \(I_k/p\sim 9/(2k)\) whenever \(\sigma=-1,\ k\to\infty,\ k=o(\sqrt{\log p})\). At depth \(\lfloor\sqrt{\log p}\rfloor\) it gives \(|\operatorname{Per}|\ll p/\sqrt{\log p}\). This argument does not interchange the infinite-depth and finite-field limits.

## 8. The carry-free truncated tree and its exponential rate

[P] With ordinary zero-filled truncation, the two fixed points are 0 and 1 for **every** \(K\ge1\). The component of 0 is a singleton. All \(2^K-1\) other masks lead to 1. Indeed the odd map preserves degree, the even map lowers it. A run of \(h\) odd steps forces \(P\equiv1\bmod z^h\) by the parity lemma applied to fixed point 1. Therefore a positive-degree polynomial of degree \(l\) has at most \(l\) consecutive odd steps. This gives a tail bound \(\sum_{l=1}^{K-1}(l+1)\). The indegree of \(Y\) is
\[
          {\bf1}_{\deg Y<K-1}+{\bf1}_{Y(1)=1}
\]
with \(\deg0=-\infty\). The candidates are \(zY\) and \((zY+1)/(1+z)\), the latter integral exactly at the stated condition. For \(K\ge2\) the leading coefficient and evaluation at 1 are independent linear forms, giving histogram \(2^{K-2}(1,2,1)\). For \(K=1\) both degrees are 1. U reverses the top-coefficient test on the even parent and keeps the second test. In A with arbitrary \(m\ge2\) a wrap of a positive CF1 mask strictly decreases bit length because its unreduced length is at most the input length and \(m\) exceeds the input. Thus the only cycles there too are 0 and 1, though the zero basin can grow. For \(m=2^r-1,\ r\ge2\), exactly one extra source maps to 0 when the inverse Gray mask of \(m\) is odd and below \(m\). Its bits alternate from leading 1 by successive XOR inversion, so this happens precisely at odd \(r\). At \(r=1\) the graph is a singleton.

[P] **Exact formulas for the mask comparators.** The following short parent lists also give one- and two-step closed counts for the optional mixed conventions. Write \(G(x)=x\mathbin{\rm xor}(x\!\gg\!1)\) on nonnegative masks, so \(G^{-1}(u)\) is the XOR of all right shifts of \(u\), including shift zero, by telescoping. In A and S, for a target representative \(y\), include all even parents \(2(y+jm)\) in the lift and, for \(0\le u=y+jm<2m\) (the integer \(j\) ranges over all values meeting the constraint, **including negative ones**, `M12`), all odd parents in the lift among \(G^{-1}(u),-1-G^{-1}(u)\). This works because the signed Gray output of a negative input equals the Gray output of its bitwise complement. For C and U use the nonnegative odd list with \(j=0\) and the even candidate \(2(y-\gamma m)\) if in range, where \(\gamma=0,1/2\), respectively. For the B comparator keep the square candidate \(2y\bmod p\) if square or zero. For each \(0\le 2y+jp<2^{1+\lceil\log_2 p\rceil}\), interpret the mask \((2y+jp)\mathbin{\rm xor}1\) as a polynomial. If divisible by \(1+z\), include its quotient mask when below \(p\) and nonsquare. These lists have bounded length and no duplicate sources, since each source has one unreduced output. With list \(D_y\) the degree histogram is \(N_j=\sum_y{\bf1}_{|D_y|=j}\), and
\[
 I_1=m-N_0,\qquad I_2=m-\sum_y\prod_{x\in D_y}{\bf1}_{|D_x|=0}.
\]
The empty product is 1. Replacing the missing-parent indicator by its depth-\(k\) counterpart iterates the same test. In particular the two shifted-in-bit conventions can differ despite identical first histograms.

[P] **Layer formula.** Set \(s=1+z\), \(R_{k,a}=\{T^k(r):\deg r<k,\ a_k(r)=a\}\), \(r_{k,a}=|R_{k,a}|\). Here \(T\) denotes CF1 and \(a_k\) counts odd letters. The outputs in \(R_{k,a}\) have degree \(<a\) because after \(k-a\) even shifts the length is at most \(a\). They are distinct residues modulo \(s^a\). Appending an arbitrary high polynomial gives
\[
       T^k(r+z^k V)=T^k(r)+s^a V .
\]
Thus for \(k\le K\) the image is the union over \(a\) of the congruences \(Y\bmod s^a\in R_{k,a}\) subject to \(\deg Y<K-k+a\).

[P] These congruences are nested after forgetting the degree condition. If \(a+1\) odd reverse operations are possible in \(k\) steps, stop just before the last such operation, and fill the remaining time by even preimages \(Y\mapsto zY\). This realizes \(a\) odd operations. Every residue representative has a polynomial witness, so reduction of \(R_{k,a+1}\) modulo \(s^a\) lies in \(R_{k,a}\). The low-degree layer \(\deg Y<K-k\) is unrestricted. At degree \(K-k+a-1\), \(a\ge1\), the first possible congruence is exactly the test at \(a\). Each residue contributes \(2^{K-k-1}\) monic choices if \(K>k\). Hence
\[
 \boxed{
 I_k=\begin{cases}
 2^{K-k-1}\left(1+\sum_{a=0}^k r_{k,a}\right)&0\le k<K,\\
 |\bigcup_a R_{K,a}|& k=K .
 \end{cases}} \tag{18}
\]
For \(k>K\) the loss formula in §10 applies, or take the union of \(T^{k-K}(R_{K,a})\). In particular \(I_1=3\cdot2^{K-2}\) for \(K\ge2,\ I_2=2^{K-1}\) for \(K\ge2\). At \(K=1\) both equal 2. To compute the residue sets from \(R_{0,0}=\{0\}\), for each entry \(X\) take \(X\) and \(X+s^a\). The even one halved contributes at \(a\), the odd one after the Gray rule at \(a+1\). This is precisely the next free high bit.

[P] **Rate theorem.** Define \(B_k=\max_a r_{k,a}\), \(S_k=\sum_a r_{k,a}\). Then \(B_{k+l}\ge B_k B_l\). Indeed fix counts \(a,b\) on the first \(k\) and last \(l\) steps. For each of the \(r_{l,b}\) possible last residues select **one** last word. Its possible inputs are a coset modulo \(z^l\). Independently prescribe any first-block output residue modulo \(s^a\) at this joining point by CRT. Such an intermediate polynomial is a genuine first-block output by the high-tail formula. Distinct first residues yield distinct final residues modulo \(s^{a+b}\), since the final difference is \(s^b/z^l\) times the intermediate difference. Distinct chosen last residues already separate modulo \(s^b\). This proves the lower bound without assuming that two last words with equal residue induce the same inverse translate.

[P] Consequently
\[
 \lim_{\substack{k\to\infty\\ K\ge k}} (I_k/2^K)^{1/k}
     =\tfrac12\sup_{j\ge1} B_j^{1/j}
     \ \le\ 2^{\theta-1}<1,\qquad H_2(\theta)=\theta,\quad 1/2<\theta<1 . \tag{19}
\]
Indeed \(B_k\le S_k\le(k+1)B_k\) and \(B_k\le I_k\le S_k\) at \(K=k\). The supermultiplicative limit follows by dividing long words into equal blocks and a remainder. For the upper estimate \(r_{k,a}\le\min(2^a,\binom{k}{a})\) by counting residues and branch words. The bound \(\binom{k}{a}\le2^{kH_2(a/k)}\) follows from one term of the binomial theorem, with \(H_2(u)=-u\log_2u-(1-u)\log_2(1-u)\). Maximizing the minimum gives (19). [C] At 24 the maximum layer size is 46,197 and the sum 178,222. Thus \((46197)^{1/24}/2\) is a certified lower bound on (19). [H] No closed algebraic evaluation of the supremum is asserted.

## 9. Two random benchmarks, finite and limiting

[R: [Dossier #30](./canonical-wraps-and-rational-denominators.md) §127.7] The uniform random-mapping benchmark \((N)_l/(lN^l)\) and a 4,028-graph census are antecedents. §§9–10 extend them with the slot model, exact EGFs and 17,795 graphs (`E4`).

[R: P. Flajolet and A. M. Odlyzko, “Random mapping statistics”, EUROCRYPT ’89, LNCS 434 (1990), pp. 329–354, [authors' bibliography and paper entry](https://www-users.cse.umn.edu/~odlyzko/doc/old3/complete.html)] The uniform random mapping is the classical comparator. [P] The following derivation states explicitly what is finite. At size \(m\), a target has \(\mathrm{Binomial}(m,1/m)\) indegree and the expected first image fraction is \(1-(1-1/m)^m\). In the **slot model**, uniformly inject the \(m\) labeled sources into \(2m\) labeled slots, two per target. Then the indegree has the hypergeometric law of occupied slots at one target. Its first-image expectation is \(1-m(m-1)/(2m(2m-1))\). This matches the binomial limit on two slots requested in the question. A model constrained to only zero and two parents would instead have a different generating function.

[P] At every fixed depth, expose the parents of a uniform target. In the uniform model, after exposing finitely many queried targets, the remaining labeled sources are conditionally uniform among unqueried targets. A query has asymptotically Poisson(1) count. For the slots, remaining selected slots are uniform and the next two are asymptotically independent fair bits. Identities of assigned sources are uniform without replacement in either case. For a bounded exploration the probability of meeting an already seen label is \(O(1/m)\) with a bound depending on the truncation. The expected size of each inverse generation counted as distinct vertices at that depth is exactly 1 by averaging over the root. Truncating the work and applying Markov therefore justifies passing to the limiting trees. With \(s_0=1\), their limiting image fractions obey
\[
 s_{k+1}=1-\exp(-s_k)\quad\hbox{or}\quad
 s_{k+1}=s_k-s_k^2/4 .
\]
They decrease to 0. Differences of reciprocals tend to \(1/2,1/4\), proving \(s_k\sim2/k,4/k\) respectively. This is a sequential limit. Neither recurrence is the exact finite-\(m\) expectation for all depths.

[P] **Exact finite comparison of all census statistics.** Below all series are exponential generating functions, with the displayed products understood as ordinary products of power series. Give a vertex with \(i\) children weight \(w_i=1\) for uniform maps or \(w_i=(2)_i\) (falling factorial) for slots. Let \(\Phi(u)=\sum w_i u^i/i!\), hence \(e^u\) or \((1+u)^2\). Set
\[
 T_0=0,\ T_{j+1}=z\Phi(T_j),\ T=\lim T_j,\ R=z\Phi'(T),\
 C=\sum_{l\ge1} R^l/l,\ F=\exp C=1/(1-R).
\]
A noncycle vertex bears an unordered set of labeled subtrees. At a cycle vertex one input is already reserved for its predecessor, explaining the derivative. A directed cycle up to rotation contributes \(R^l/l\), and components form an unordered set. Thus \(m![z^m]F=m^m\) or \((2m)_m\) respectively. Write \(\langle U\rangle=[z^m]U/[z^m]F\).

* [P] The expected number of length-\(l\) cycles is \(\langle FR^l/l\rangle\). Summing, or summing weighted by \(l\), gives component count or periodic population.
* [P] The probabilities of longest cycle, largest component and longest tail each being at most \(j\) are respectively \(\langle\exp(\sum_{l=1}^jR^l/l)\rangle,\ \langle\exp([C]_{\le j})\rangle,\ \langle(1-z\Phi'(T_j))^{-1}\rangle\), where brackets truncate degree. Sum the complementary probabilities from 0 to \(m-1\) to obtain expectations. Divide largest component by \(m\) for its fraction.
* [P] \(\mathbb E I_k=m-\langle z\Phi''(T)F^3T_k\rangle\). Mark one omitted vertex. It must be off-cycle with reverse subtree height \(<k\). Its own subtree contributes \(T_k\). Each possible sequence of ancestors below the cycle contributes \(F\). Differentiating \(F\) with respect to \(T\) attaches it at a cycle vertex and supplies \(z\Phi''(T)F^2\).

[C] `randomlaw.txt` contains exact fractions at every prime 5–31 for both models. At \(m=7\), the B \(3+\) graph has 3 components, 5 periodic vertices, largest component 5, maximum cycle 3, tail 2 and \(I_2=5\). The corresponding uniform expected \(I_2\) is \(432751/117649\). The slot expectation is \(1960/429\). The expected largest component sizes are \(4737986/823543\) and \(148529/27027\). The finite averages have no obligation to round to the observed values.

## 10. Exact census, anomalies and adversarial audit

### 10.1 Method and extent

[P] For any finite function, remove indegree-zero vertices in queue order. When removing \(x\), add its accumulated mass to \(f(x)\) and maximize the height at \(f(x)\) with \(1+\mathrm{height}(x)\). Initially the masses are 1 and heights 0. By induction each removed vertex has accumulated precisely its reverse subtree, with height the maximum path length reaching it. Vertices left over form disjoint directed cycles, since the remaining outdegree and indegree both equal one. Each cycle's mass sum is exactly its component size. The maximum height entering a cycle is the longest tail. A vertex drops from \(f^{j-1}(X)\) to outside \(f^j(X)\) precisely when its finite reverse height is \(j-1\). Hence, with \(L_j\) the number removed at that height,
\[
                   I_k=m-\sum_{1\le j\le k} L_j .
\]
In particular the loss list certifies **every** iterate including stabilization, and peeling plus the cycle walk is linear in \(m\). The per-graph integer bounds are at most \(m\) for counts, mass and height, \(5m+5\) for affine numerators, and \(10^8\) for the prime square table. The independent two-step check uses products smaller than \(5\cdot10^8\). The signed CF1 odd comparator XORs unsigned encodings of \(x\) and \(2x\) whose sign bits agree, so the resulting small mask is representable. All arithmetic relevant to the census is exact.

[C] `graphs.csv` includes A and S at primes \(5\le p\le4001\), \(6p\) over the same primes, \(3^1,\ldots,3^{12}\), \(5^1,\ldots,5^8\), and \(2^r-1,\ 1\le r\le18\). B covers **all** primes 5–10,000. C, U and S cover \(2^1,\ldots,2^{20}\). Labels of size 1 are retained for the Mersenne series. A at powers of two is exactly C. The nonintrinsic CF1 comparisons and the two exceptional prime-5 B rows remain explicitly distinguishable by family, map and modulus. Every group was checked against its expected set of keys.

[C] Selected C rows at \(2^{20}\) follow. The exact giant fraction is the giant column divided by 1,048,576. The cycle notation is length followed by multiplicity.

| map | components | giant | periodic | longest | tail | \(I_1\) | \(I_2\) | \(I_{16}\) | \(I_{20}\) | cycles |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| \(3+\) | 2 | 1048575 | 3 | 2 | 225 | 699051 | 553416 | 80908 | 59167 | 1×1, 2×1 |
| \(3-\) | 4 | 362084 | 16 | 11 | 185 | 699050 | 582542 | 96940 | 69561 | 1×2, 3×1, 11×1 |
| \(3d5\) | 7 | 517431 | 70 | 27 | 196 | 699051 | 582543 | 94305 | 67696 | 1×1, 2×1, 3×1, 5×2, 27×2 |
| \(5+\) | 7 | 904364 | 175 | 101 | 2344 | 734003 | 587202 | 148549 | 122065 | 1×1, 5×1, 7×3, 47×1, 101×1 |
| CF1 | 2 | 1048575 | 2 | 1 | 68 | 786432 | 524288 | 23864 | 11503 | 1×2 |

[C] The corresponding U rows have 11, 8, 5, 6, 9 components and 4242, 3167, 2590, 1639, 31899 periodic vertices. The CF1 U longest cycle has length 28219. For \(3+\) the C graph has an extra cycle of length 14 at width 8 and of length 37 at widths 10 and 11. Its A graphs at \(3^5,3^6,3^7\) have extra cycles of lengths 11, 15, 30 respectively. These facts refute uniform low-period collapse. [P] At every odd modulus S for \(3+\) and \(3-\) are conjugate by reflection of representatives. At even modulus the unpaired positive endpoint obstructs that argument. For instance [C] at \(2^{20}\) their giants are 520329 and 520327. None of the tabulated exceptions implies a lifted cycle outside its actual cutoff.

### 10.2 Prime-field aggregation

[C] The following are **sums** over regular primes \(7\le p\le10000\), with class sizes \(623,603\) for \(-,+\), respectively, and total vertex counts \(2924623,2811763\). Divide population columns by the appropriate total for vertex-weighted fractions. Divide count and length columns by the number of primes for per-graph means. No averaging over the two signs is implicit.

| map | \(\chi(2)\) | components | giant mass | periodic | max cycle | max tail | \(I_2\) | \(I_{16}\) |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|
| \(3+\) | − | 2965 | 2211243 | 73647 | 47344 | 96430 | 1827925 | 577310 |
| \(3+\) | + | 3271 | 1946069 | 1406491 | 969442 | 6568 | 1757499 | 1406515 |
| \(3-\) | − | 2940 | 2255465 | 72913 | 47044 | 97312 | 1827770 | 575778 |
| \(3-\) | + | 2963 | 1946487 | 1406183 | 969442 | 6513 | 1757326 | 1406202 |
| \(3d5\) | − | 3225 | 2210805 | 73409 | 47216 | 97751 | 1827860 | 576343 |
| \(3d5\) | + | 3270 | 1946010 | 1406490 | 969442 | 6556 | 1757332 | 1406511 |
| \(5+\) | − | 3244 | 2242742 | 72281 | 45265 | 99305 | 1827933 | 576833 |
| \(5+\) | + | 3273 | 1945841 | 1406514 | 969442 | 6570 | 1757708 | 1406537 |

[C] At depth 16 the uniform limiting benchmark lies in \([106537478005362,106537478005367]10^{-15}\), the slot benchmark in \([183254883412047,183254883412053]10^{-15}\). The negative-character limiting recursion gives \(\lfloor10^{15}s_{16}\rfloor=196862879204216\). The positive one gives \(500007629394531\). `verify.py` uses alternating Taylor bounds on \(1-e^{-x}\) through even and odd neighbors, with outward integer rounding and monotonicity on \([0,1]\). Its slot bounds use the same grid with exact polynomial arithmetic. The table is a finite observation. The asymptotics follow from the inverse-tree proof.

### 10.3 Red-team findings and scope

| Status | Mechanism | Decisive test |
|---|---|---|
| [P] Killed | unmarked entropy as an integer impossibility criterion | identical \(3\pm1\) languages, hidden commuting swap |
| [P] Killed | arbitrary stacking of spike tiles | the modular phase and future compatibility in (2)–(4) |
| [P] Killed | replacing the digit action by a smooth multiplier for expansiveness | two terminating expansions hide an interval of directions |
| [P] Killed | universal indegree two | odd progressions repeat on ramified moduli |
| [P] Killed | a deterministic single real limit for distinct images | incompatible depth-two residue limits |
| [P] Killed | binary offspring independence from a single histogram | the square permutation and the two-type inverse process |
| [P] Killed | deep-image sparsity or indegrees forbid an exceptional positive orbit | sign cycles, target swap and geometric sparse ray |
| [H] Open | pointwise positive-orbit bridge | neither Haar coalescence nor macroscopic image loss amplifies one exceptional start |
| [H] Open | further exact constants | algebraic evaluation of (19), sharp large-depth general A laws, and unrestricted giant/tail asymptotics are not deduced from the census |

[P] There is no implication at the \(2^{71}\) floor for the frozen target. The counts of Wang tiles are minimal under the stated synchronous row contract. A minimum over arbitrary two-dimensional factor encodings is a different optimization problem. Field degree, slot versus two-to-one, the treatment of signed masks, the ordinary-versus-shortcut clock and whether integer or coefficient digits are observed all affect the statements.

## 11. Reproduction and data dictionary

[C] Run the following from the bundle directory (or invoke `sh <bundle>/replay.sh` from anywhere; the driver changes to its own directory). It reads the pinned statement and otherwise uses only the bundle, a C11 compiler, a POSIX shell, the Python standard library and standard file/checksum utilities. A relocated frozen file can be supplied via `STATEMENT`.

```sh
(ulimit -v 240000 && timeout 12s ./replay.sh)
```

[C] The bundle includes a byte-for-byte text snapshot of the frozen target. When the repository copy `Collatz/Statement.lean` is supplied through `STATEMENT`, the live file is checked. The Stage-1 driver defaulted to a host-specific absolute path and created scratch space with a fixed `mktemp` prefix. A re-released driver should default to the snapshot and honour `TMPDIR`; the shipped driver is otherwise unchanged and remains hash-pinned (`E1`). When the default path is absent and no override is given, the script prints a notice and verifies the snapshot instead. The driver verifies `SHA256SUMS`, compiles with `-std=c11 -O3 -Wall -Wextra -pedantic -Werror`, recomputes all data in a fresh temporary directory and compares the regenerated files byte for byte. The independent checks cover the key sets, total degree, loss identities, period masses, one- and two-step character formulas, square cycles, conjugacies, layer formula, and all graphs of size at most 67 by direct successor iteration. The following files are plain text.

| File | Interpretation |
|---|---|
| `gate.md`, `gate.py`, `gate.txt` | [C] Gate specifications, exact witnesses and finite perturbation tests |
| `space.py`, `space.txt` | [C] Tile and rectangle counts, then `pair map t D/e/h/n` frequencies for count difference, equality flag, Hamming distance, multiplicity |
| `strip.py`, `strip.txt` | [C] Independent column automaton comparisons, map/base/width/height/count |
| `paths.py`, `paths.txt` | [C] Leading rational fractions grouped by modulus residue modulo \(q^k\), then CF depth, maximum, sum and layer sizes |
| `census.c`, `graphs.csv` | [C] One record per key. `giant` is a mass. `indegree` lists counts starting at degree 0. `I1`–`I20` are cardinalities. `cycles` lists `length:multiplicity` and `loss` starts at depth 1. Lists use vertical bars. Empty loss means a permutation. |
| `randomlaw.py`, `randomlaw.txt` | [C] Model and size, exact expectations of components, periodic population, longest cycle, giant mass, longest tail, 16 images, then expected cycle counts for each length |
| `verify.py`, `verify.txt` | [C] Independent graph checks, prime totals and model rows with depth, uniform lower/upper, slot lower/upper and the two character floors \((-,+)\), on the \(10^{15}\) grid |

[P] The manuscript supplies mathematical arguments, not kernel certificates. The replay verifies only the explicit finite assertions and arithmetic identities it tests. It does not establish the conjecture.

---

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 fatal errors, 6 errata, 12 minor notes. No mathematical statement, number or conditionality flag changed.

### Checks performed

| Check family | Result |
|---|---|
| `SHA256SUMS` manifest of the relocated bundle | 18/18 |
| Frozen statement vs repository `Collatz/Statement.lean` | identical bytes |
| Relocated replay under `ulimit -v 240000` and `timeout 12s` | exit 0 in 4.11 s; live-target, `STATEMENT` override and snapshot-fallback paths all pass |
| Byte-identical regeneration of all seven data outputs | 7/7, under both `-O3` and `-O2` with `-Wall -Wextra -pedantic -Werror` |
| Tamper detection | 4/4 (unhashed output edit, rehashed data edit, source edit, rehashed semantic script edit); no scratch directory leaked |
| Independent clean-room programs (zero code reuse), each under the same memory and time caps | 71/71 runs pass |
| Clean-room assertions | 152,240,783, 0 failures |
| Independent census comparison | 17,795 graphs × 33 fields = 587,235/587,235 identical |
| Cross-dossier census comparison with Dossier #30 | 1,204/1,204 shared graphs identical (components, longest cycle, indegree histogram) |
| Prior-art sweep | Dossiers #1–#58, 0 contradictions |

### Independent verification highlights

- **Definition-level enumeration.**
  - Rectangle languages were enumerated directly from the definition (breakpoint scan over all cuts, for 36–40 consecutive cut depths), not from the paper's grid formula.
  - The \(3d5\) spike makes window sets periodic in the cut (period 6 at radix 2), and the eventual-cycle test handles this correctly.
- **Tiles.**
  - Tile soundness and completeness were checked for every input below \(b^4\) (base 6) and \(10^3\) (base 10).
  - Minimality was certified by fooling sets computed from the row-pair language alone (`M11`).
  - Automorphism groups were found by exhaustive search.
- **Entropy and coalescence.**
  - Directional entropy closed forms were compared with exact sums over all \(2^n\) command words, \(n\le20\).
  - The coalescence lemmas (valuation formula, reduction steps for \(|\delta|\le6000\), terminal pairs) were verified exactly, and simulation behaved as the theorem predicts.
- **Image and field formulas.**
  - Formulas (10), (11), (14), (16) and (18) were implemented literally from the text and compared with direct iteration.
  - The limit table was checked for both parities of \(m\) near \(6\cdot10^5\).
  - The Legendre statements were checked for every regular prime \(5\le p\le10^4\).
- **Random benchmarks.** These were brute-forced over all \(m^m\) maps for \(m=5,7\) in both models.

### Errata (absorbed)

- **`E1` Reproducibility hygiene.** The Stage-1 driver defaulted to a host-specific absolute statement path, created scratch space with a fixed prefix, and the run command named a fixed bundle location.
  - Absorbed in §11: run from the bundle directory with `./replay.sh` and supply the repository statement through `STATEMENT`.
  - The scratch directory should honour `TMPDIR`.
- **`E2` Uncredited re-derivation.** The no-autonomous-CA kill is Dossier #40 §147.1, with the same witness. Credited in §1.
- **`E3` Known theorem presented as new.** Haar coalescence for \(3\pm1\) and never-meeting for \(3d5\) follow from Dossier #32's \(1_{d\mid h}\) classification and Dossier #38 Thm 142.3 (also #20). The theorem is restated in §4.2 as a re-proof by a new route.
- **`E4` Antecedent mis-cited.** Stage 1 cited only an uncertified autopsy and called Corollary 127.4 a theorem. Dossier #30 is now cited throughout §§0, 6.2, 6.3, 7.1 and 9–10.
- **`E5` Uncredited controls.** The Gate-0 controls are standard repository controls (#55, #50, #52, #56, #57, #58, #30, #32, #38). Credited in §0.2.
- **`E6` Autopsy logic misstated.** The Stage-1 autopsy implied that the asymptotic \(9/(2k)\) law rests on 4,180 depth-16 root tests. In fact, distinctness is proved at every depth (over \(\mathbb Q\), and modulo \(p>2|d|(2q)^{k+1}\)). The count \(4180=1+\sum_{n=1}^{16}F_{n+1}=F_{19}-1\) is only a corroboration. The autopsy's "\(m=5..31\)" means primes \(5..31\).

### Minor notes (absorbed or recorded)

- **`M1`** The manuscript text is hash-pinned but not regenerated by the replay. Every quoted number was independently recomputed by the referee.
- **`M2`** The Stage-1 driver's exit trap can race background jobs after a failure. This is harmless in all observed runs; the recommended form is `trap 'wait; cleanup' EXIT`.
- **`M3`** The secondary Weil citation was replaced by Weil (1948) and Lidl–Niederreiter Thm 5.41.
- **`M4`** Full Durand–Romashchenko–Shen bibliographic data was added.
- **`M5`** Milnor (1988) is credited for directional entropy.
- **`M6`** The \(\log(q+1)\) vs \(\log2\) reconciliation with Dossier #40 was added (§3).
- **`M7`** \(\kappa=\lceil\log_2q\rceil\) replaces \(r\) in (13).
- **`M8`** The §0.1 failure of reduction to intertwine the map holds for all four maps, not only \(3+\).
- **`M9`** Computational coverage of the CF1 full shift: radix 3 and 6 through height 4, radix 10 through height 3. The general proof of §1.3 carries the claim.
- **`M10`** Narrow CF1 strips grow like \(3^t\) at width 2. The rate \(\log4\) is a wide-strip supremum.
- **`M11`** The prose minimality argument of §2 is backed by explicit language-only fooling-set certificates. Lower bound equals upper bound in every row of the tile table.
- **`M12`** In the §8 comparator parent lists the integer \(j\) may be negative.

### Scope

Stage-2 certification attests that the proofs were read line by line, that every finite claim was reproduced by independent code, and that attributions now match the certified record. It does not supply kernel-checked proofs. Every [H] item remains open. `Collatz.Conjecture` remains open.
