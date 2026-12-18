# Wave 129A Autopsy — Continent 183 (Galois Groups, Local Wild Ramification, & Denominator Kummer Towers) & Continent 184 (Pitman–Stanley Staircases, Toric Contact Geometry, & Congruence Lattices)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), while producing substantial permanent-theory results, now **Stage-2 CERTIFIED WITH ERRATA** (`0` fatal errors, `E1–E7`, `M1–M21`; `564,664` clean-room assertions, `0` failures) in **Dossier #58** ([`research/theorems/galois-towers-and-ehrhart-lattices.md`](../theorems/galois-towers-and-ehrhart-lattices.md)). Where this Stage-1 summary differs in scope, attribution, or wording, the Stage-2 certified dossier governs. Note on prior art (`E2–E3`): Dossiers #40 (Newton-chain dictionary and factorization census), #45 (seven cycle polygons), #48 (`g = I`, smoothness, and the `v = (u-1)^2` example), and #50 (first-descent growth and half-slope Catalan count) predate Stage-1 here; the high swap is from Dossiers #50, #56, and #57 (not Test 97).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 210–211`)

1. **Continent 183 (`Test 210` — Word Polynomials `R(X), P(X)`, Splitting Fields, & Denominator Radical Towers):**
   - **Kill (`[P][C]`):** A splitting field determines possible cycle types, not the Frobenius element at the particular primes dividing `M = |D|/\gcd(|D|, d)` nor whether the designated evaluation `R(3) = P(2) = Q` (marked point `(u, v) = (2, q)` on `F`) is a root. On `p187` (`M = 71 \cdot 14303`), BOTH `R` and `P` achieve maximal symmetric groups (`S_{16}` and `S_{22}`) while BOTH primes `71, 14303` yield Frobenius pattern `(1, 2, 13)` on `R` with unique fixed root `3`. Meanwhile the high swap at `h = (4^{52}-1)/3 > 2^{71}` (Dossiers #50, #56, #57; not Test 97) creates `h \to 2h \to h` with identical trivial word `10`, and the sparse `O(\log X)`-edit ray (`d \in \{1, 7\}`) destroys constant-`d` word equations while changing only `O_k(\log X)` fixed-depth windows.
2. **Continent 184 (`Test 211` — Terras Staircases, Cycle Newton Polygons, & Congruence Lattices `\Lambda_{S, K}`):**
   - **Kill (`[P][C]`):** Neither lattice successive minima, covering radii, nor BKK mixed areas force avoidance of the single ordered power-of-two vector `z = (2^{i_1}, \dots, 2^{i_K})` (which has `\|z\|_2 \asymp 2^{i_K}` and normal fraction `< \frac{q}{q-2} 2^{-(K-1)}`). Even combining full `S_n`, arbitrary `7^r`-adic marked depth with good reduction, arbitrarily high rational orbit minimum, and arbitrarily large last Euclidean lattice minimum `\lambda_{K,2}` still fails to force integral closure (Joint Obstruction below).

---

## 2. Permanent Theory Banked (Candidate Dossier #58)

### Part I — Continent 183: Galois Groups, Wild Inertia, & Denominator Kummer Towers

- **Sharp `2`-Adic & `3`-Adic Discriminant Laws and Joint Area–Valuation Theorem (`[P][C]`):**
  - On the lower convex hull of `(j, a_j)` (`a_j = i_{j+1}`), `v_2(\operatorname{disc} R) \ge L = 2(n-1)a_0 + \sum_{[l,r]} (2n-l-r-1)(a_r-a_l)`, with **equality iff every face polynomial `H_{lr} \bmod 2` is squarefree**.
  - Exact elementary-divisor power-sum algorithm computes `v_p(\operatorname{disc} R)` at every prime `p` (the `a_0` term only at `p = 2`, including all excess) with zero root approximation, cross-checked against fraction-free Sylvester determinants for all `2^S - S - 1` binary words of length `S \le 12` and weight `\ge 2` (`E7a,d`).
  - **Joint Area–Valuation Theorem (`[P][C]`):** For odd-initial words (`K \ge 2`), twice the cycle-polygon area `A_2 = 2\operatorname{Area}(\Delta)` satisfies:
    - `A_2 + v_2(\operatorname{disc} R) \ge KS - i_K`,
    - `A_2 + v_q(\operatorname{disc} P) \ge KS - K + 1`,
    with equality iff `K i_j \le Sj` for all `j` AND every lower-face residual polynomial is squarefree (`p187`: `A_2 = 146`, geometric excess `0`, arithmetic excesses `14` and `6`).
- **Control Galois Groups, Wild Inertia on `p187`, & Complete Classifications (`[P][C]`):**
  - **All ten control polynomials `(R, P)`** for `m5, m17, p187, q13, q17` are irreducible with **full symmetric group** (`S_1, S_1`; `S_6, S_7`; **`S_{16}, S_{22}`** for `p187`; `S_2, S_2`; `S_2, S_4`).
  - Exact local splitting fields of `R` at `3` (`(e, f) = (1,1), (1,6), (1,12), (2,1), (2,1)`) and at `2` (`(1,1), (3,2), (12,2), (1,2), (1,1)`). For `R_{\mathrm{p187}}` at `p = 2`, the wild inertia subgroup is **`C_2^2`** with exact lower ramification filtration orders **`12` (at `0`), `4` (`1..3`), `2` (`4..9`), `1` (`\ge 10`)** (`22`-digit `\pi`-adic quadratic Hensel lifts).
  - **Infinite Christoffel Classification (`[P][C]`):** For `S = 3m+2, K = 2m+1` (`m \ge 1`), `R` is irreducible **iff `m \not\equiv 2 \pmod 4` and `m \not\equiv 9 \pmod{12}`** (at `m \equiv 2 \pmod 4` a `\mathbb{Q}(i)` quadratic splits off; at `m \equiv 9 \pmod{12}` a `\mathbb{Q}(\sqrt 3, i)` quartic splits off); **every** irreducible case `m \ge 2` is imprimitive (paired by `X \mapsto 8/X`, certified exact wreath product `B_m = C_2 \wr S_m` for `m = 3, 4, 5`).
  - **Complete Small-Word Census (`[P][C]`):** Across all `1,012` normalized supports (`K \le 6`, last `\le 11`), `157` are reducible, `818` have full `S_n`, and **exact `37` irreducibles have smaller Galois group**: `2 C_4`, `4 V_4` (the only irreducible square discriminants), `30 D_4`, and **`1` solvable affine quintic `F_{20} = \mathrm{AGL}(1, 5)`** at support `(0, 2, 6, 7, 8, 10)` (certified via pentagon resolvent value `52` across split primes) — zero pure `A_n` cases.
- **Denominator Radical Kummer Tower (`[P][C]`):**
  - Through `1 \le K \le S \le 40` (`820` inputs), the multiquadratic field `\mathbb{Q}(\{\sqrt{|2^S - 3^K|}\})` has **exact degree `J = 2^{742}`** (`810` distinct square classes, `20` unordered pair collisions, `78` independent kernel relations, `913` odd-exponent ramified primes each with `(e, f) = (2, 2)`, exact global discriminant `2^J(\prod_{p\in B} p)^{J/2}`).
  - **Unconditional Odd-Multiplicity Primitive-Divisor Theorem (`[P]`):** Without any squarefreeness or Wieferich hypothesis, explicit families (`3^j - 2^j` for odd primes `j`, `3^{2^{a-1}}+2^{2^{a-1}}`, `(3^l+2^l)/5`, and positive-`D` `4^l - 3^l \equiv 5 \pmod 8`) produce infinitely many independent square classes, proving the full countable tower has profinite Galois group `\prod_{\mathbb{N}} C_2`.

### Part II — Continent 184: Staircase Polytopes, Toric Intersections, & Congruence Lattices

- **Terras Staircases, Exponential Volume Gap, & All-Dimension `h^*`-Unimodality (`[P][C][R]`):**
  - Distinguishes the three ceilings `F` (first descent), `T` (stipulated), and `H` (unshifted real), proving exact Pitman–Stanley face polynomial `\sum f_j z^j = \prod_u ((1+z)^{r_u+1}-1)/z`, Kreweras/Pitman–Stanley determinants, and exact `h^*` degree.
  - **Exact Exponential Volume Gap (`[P]`):** On the active subsequence `n = n_k`, all three ceilings satisfy `E(1), c_n = \Theta_\delta(B^k k^{-3/2})` and `V = \Theta_\delta((e\delta)^k k^{-3/2})`, giving exact `n`-th root ratio **`(c_n/V)^{1/n} \to e^{-a}/(1-a) > 1`**.
  - **Refutes the Narayana identification (`[P]`):** Already at `F` (`k=4`) / `T` (`k=3`), caps `(1, 2, 3)` give `h^* = (1, 10, 5, 0)` (sum `16`, not Catalan).
  - **All-Dimension Unimodality (`[P][C]`):** Self-contained binomial positivity proves real-rootedness (and log-concavity) of `h^*` for `q = 5, 4` at every active length; for `q = 3` (where caps repeat up to twice), a Fourier-analytic central estimate (`d \ge 117`) plus exact anchor verification (`8 \le d \le 118`) proves **unimodality of `h^*` for ALL dimensions `d`** (transfer induction repaired by the per-`i` telescoping step, `E4`; all `90/90` finite cases certified simple negative real roots; general real-rootedness for `q = 3` remains `[H]`).
- **Cycle Polygons, Toric Smoothness, Exact Contact Corrections, & All Logarithmic Polars (`[P][C]`):**
  - Independently certifies nondegeneracy on torus and all faces for all 7 canonical cycle curves (`m5, m17, p187, q13, q17, f2, f4`), recovering exact geometric genera `g = I \in \{1, 15, 66, 5, 5, 3, 3\}` (re-derivation of Dossier #48 §163.4).
  - Proves exact toric intersection formula `N(F, G) = M(\Delta, U) - \sum_E c_E(G)` via unimodular edge charts, showing BKK mixed area overcounts torus intersections by **up to `7`** (`q13` vs. `q17`: mixed volume `17`, actual count `10`; `f2` vs. `f4`: actual count `5`).
  - Determines exact polar losses in **every** complex direction `w = (\alpha, \beta)` (subtracting exact edge-layer orders only on edges normal to `w`, revealing an order-`3` loss on a length-`1` edge of `m17`).
- **Exact Successive Minima, Refutation of Proposed Euclidean Collapse, & Joint `C183+C184` Obstruction (`[P][C]`):**
  - Proves an exact bounded signed-digit recurrence computing **all** successive minima `\lambda_1, \dots, \lambda_K` (both `\ell_2` and `\ell_\infty`) for every `(S, K, q)` in the **unweighted** lattice without lattice reduction (weighted rows certified by enumeration and the referee's weighted recurrence, `E5`), plus exact HKZ-reduced bases & covering-radius bounds.
  - **Refutation of the proposed Euclidean-collapse conjecture (`[P]`):** Along the positive critical corridor `S_K = \lceil K\log_2 q \rceil`, on a set of `K` of **natural density `1`** (including a subsequence with `\eta_K = N/q^K \to 0`),
    - `\lambda_{1,2} = \dots = \lambda_{K-1,2} = \sqrt{q^2+1}`, yet **`\lambda_{K,2}^2 \gg_q \log K`**.
  - **Joint `C183+C184` Simultaneous Obstruction (`[P]`):** For any `r \ge 2`, any height floor, and any threshold on `\lambda_{K,2}`, constructs infinitely many primitive two-run critical words (`K = n+1, S = \lceil K\log_2 3 \rceil`) simultaneously achieving full `S_n`, good reduction of `R` at `7`, `7^r \mid D` and `7^r \mid R(3) = P(2)` with simple marked roots, every positive rational cycle point above the floor, `\lambda_{1,2} = \dots = \lambda_{K-1,2} = \sqrt{10}`, and `\lambda_{K,2}` above the threshold — yet `D \nmid Q`.

---

## 3. Reproducibility & Verification Summary

- Stage-1: frozen `Collatz/Statement.lean` digest verified, manifest 34/34 (one entry outside the bundle), 8 tables + manuscript byte-identical.
- Stage-2 (Wave 154): the Stage-1 driver is not relocation-safe (`E1`); a path-safe relocated replay passes in 5.33 s (50.7 MB) under `(ulimit -v 240000; timeout 12s …)`, 3/3 tamper checks fail closed. Independent clean-room recomputation: 564,664 exact assertions, 0 failures, 0 numerical mismatches. See Dossier #58 ([`research/theorems/galois-towers-and-ehrhart-lattices.md`](../theorems/galois-towers-and-ehrhart-lattices.md)).
