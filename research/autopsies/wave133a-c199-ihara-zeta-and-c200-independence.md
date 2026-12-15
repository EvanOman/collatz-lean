# Wave 133A Autopsy: Continent 199 (Ihara–Bass, Hashimoto, & Bartholdi Graph Zeta Functions) & Milestone Continent 200 (200-Continent Simultaneous Independence & Joint Obstruction Theorem)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 226–227`, Milestone Continent 200):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #66 banked** with full executable verification (`PASS`, `2.19 s`, `34,144 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the control suite (`3+`, `3-`, `3d5`, `5+`, binary carry-free `CF13/31/35` & mixed-slope table, positive bounded offsets, high swap `J` above `2^{71}`, infinite swaps `H`, periodic Haar table `P`, and overflow control `W`):

- **Graph-Zeta Engine (`Continent 199`, `Test 226`, `[P][C]`):**
  - On `S_p`, scaling by `d'/d` conjugates both colored permutations including the dart reversal `J`, identifying all unmarked Ihara, Hashimoto, Bartholdi, and `2`-out-regular directed zeta functions across `3+`, `3-`, and `3d5` (`p \nmid 2qd`).
  - Modifying `r` edges in a bounded-degree graph alters at most `O_j(r)` closed walks of fixed length `j`, shifting normalized log-zeta germs on compact subsets of `|u|(\Delta - 1 + |t|) < 1` by `O(r/N)` and spanning-tree log-complexity by `O(r \log N)`.
  - High-swap `2`-cycles (`h, 2h`) traverse a single undirected edge back and forth, failing to project to a legal non-backtracking walk.
- **Simultaneous-Coupling Engine (`Milestone Continent 200`, `Test 227`, `[P][C][R]`):**
  - **Rigidity Correction (`§200.1`):** Full marked dyadic parity data `\Phi_F = \Phi_T` (or literal prime reductions at infinitely many primes, or continuity + density-1 integer agreement) determine `F = T` uniquely — so no unrestricted simultaneous countermodel can exist, yet pointwise injectivity yields zero termination proof.
  - **Restricted Joint Blindness (`Theorem 200.2`):** Passing to the audited cross-continent invariant profile `\mathcal{B}^\circ(B, J_0, K_0)` (density-1 modular laws, Haar/continuous dyadic laws, bulk statistics & centered Gowers/nilsequence limits, finite `[1, B]`/`A_k` observations, qualitative Tao/Mazur density, and real/ternary drift + singularity) admits **both** cycling (`C, J`) and exponentially escaping (`S, H`) positive-integer imitators above `2^{71}` simultaneously in the exact fiber of `3+`.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #66)

### Continent 199 — Ihara–Bass, Hashimoto, & Bartholdi Graph Zeta Functions (`Test 226`, `[P][C][R]`)

1. **Multigraph Bartholdi–Bass Determinant & Spanning-Tree Complexity (`§199.1`):**
   - Proves the loop- and multiedge-valid two-variable **Bartholdi–Bass determinant**
     $$Z_G(u, t)^{-1} = \det(I - u B_t) = (1 - a^2 u^2)^{e-v}\det\big(I - u M + a u^2(D - aI)\big), \qquad a = 1 - t,$$
     the exact Möbius prime-geodesic inversion `L\pi_G(L) = \sum_{j\mid L}\mu(L/j)\operatorname{tr}B_G^j`, and the exact **complexity derivative** `F^{(r)}(1)/r! = -(-2)^r(r-1)\kappa(G)` (`r = e - v + 1`), independently cross-checked against `49` graphs (`18` clips + `31` prime representatives through length `8`) and against C191/C193 spanning-tree & weighted metric determinants.

2. **Maximal Eventual Graph Riemann Hypothesis Failure on `S_p` (`Theorem 199.1`, `§199.2`):**
   - Proves via `O(\log p)` binary-Horner commutator words and an `s \times s` `(2^i q^j)` frequency tent that both adjacency spectral edges of `S_p` obey
     $$4 - \alpha_2 \asymp_q 4 + \alpha_p \asymp_q (\log p)^{-2},$$
     and via Bass conversion proves for all sufficiently large primes `p \nmid 2qd`:
     $$3 - \lambda_2(B(S_p)) \asymp_q 3 - \beta_p \asymp_q (\log p)^{-2}, \qquad u_2 = \lambda_2^{-1} = \frac{1}{3} + \Theta_q((\log p)^{-2}),$$
     establishing **maximal eventual failure of the Graph Riemann Hypothesis** (real poles piling up at `\pm 1/3`, far off the Ramanujan circle `|u| = 1/\sqrt 3`).
   - Completes the exact real/nonreal pole census across all admissible primes `5 \le p \le 61`: **`(q, p) = (5, 7)` is the ONLY small prime with an additional real Hashimoto outlier** (`\lambda_2 \in 10^{-10}[20486985724, 20486985725]`), demonstrating that small primes give a misleading forecast of asymptotic GRH failure.

3. **Exact Interval Perron Radii of Exhaustions (`Theorem 199.2`, `§199.3`):**
   - Proves monotone convergence `\rho(B_N) \uparrow R` to a sharp scalar variational constant `(4)` on the infinite union graph, with certified rational enclosures:
     $$D^+: (2.43, 2.45],\quad 3+, 3-, 3d5: (3.24, 3.27],\quad 5+: (3.08, 3.12],\quad \mathrm{CF1}: (3.42, 3.50],$$
     together with certified `10^{-10}` finite radii, spanning trees `\kappa_{32}`, and prime-geodesic counts `\pi_{32}(3, 4, 8, 12)`.

4. **Cover Factorizations & Directed Zetas (`§199.4`):**
   - Proves the CRT cover `S_{pl} \to S_p` is **not regular abelian** (trivial deck group) and factors as `Z_{S_{pl}} = Z_{S_p} L_{\mathrm{aug}}` (certified in three independent ways on `S_{35} \to S_5` and the bipartite double cover of `S_5`).
   - Contrasts the two directed zetas: the Legendre-switch functional zeta `\zeta_f^{-1} = \prod_{c}(1 - u^{|c|})` (which separates `3+` `(1,1,3)` from `3-` `(1,3)` at `p = 7`) vs. the `2`-out-regular permutation zeta `\zeta_{\mathrm{dir}}^{-1} = \det(I - u(M_A + M_B)) = \prod_j (1 - 2u\lambda_j(P))` (conjugate at unit offsets).

---

### Milestone Continent 200 — The 200-Continent Simultaneous Independence & Joint Obstruction Theorem (`Test 227`, `[P][C][R]`)

1. **Rigidity Obstruction to Unrestricted Independence (`§200.1`):**
   - Proves that full marked dyadic parity data `\Phi_F = \Phi_T` (or literal prime reductions at infinitely many primes, or `2`-adic continuity + density-`1` integer agreement, or bounded-offset residue-table compatibility at arbitrarily high depth) force `F = T` pointwise — ruling out an unrestricted simultaneous countermodel and sharpening the exact boundary between marked rigidity and unmarked/bulk blindness.

2. **Relative Simultaneous Independence (`Theorem 200.1`, `§200.1`):**
   - Over the explicit decidable class of bounded-offset positive-integer shortcut presentations, formulates six clean conditions `A_1` (positive offsets), `A_2` (`|r(1)| = 1`), `A_3` (negative nominal drift `q < 4`), `A_4` (exact unbounded integer arithmetic), `A_5` (periodic offset table), and `A_6` (zero odd relative density of `r(x) \ne r(1)`), proving `A_1 \wedge \cdots \wedge A_6` selects `T_{3,1}` uniquely while deleting ANY single `A_i` admits an explicit executable countermodel (`3-`, `3d5`, `5+`, overflow `W` mod `256` with `14`-cycle at `47`, sparse bounded-offset escape `S` above `2^{72}`, and periodic Haar table `P` with `4`-cycle at `11`) violating termination while satisfying all five remaining axioms.

3. **Audited Cross-Continent Joint Obstruction (`Theorem 200.2`, `Lemma 200.3`, `Corollary 200.4`, `§200.2`):**
   - For EVERY fixed finite floor `B`, forward horizon `J_0`, and inverse horizon `K_0`, constructs explicit cycling (`C, J`) and exponentially escaping (`S, H`) positive-integer maps above `2^{71}` (`J, H` preserving **every odd indegree** and Haar-preserving on `\mathbb{Z}_2`) that lie in the **exact fiber** of `T_{3,1}` under the six-coordinate audited cross-continent profile `\mathcal{B}^\circ(B, J_0, K_0)`:
     1. density-`1` modular `S_p` colored graphs and all their spectral/Potts/sandpile/Ihara/matching invariants;
     2. Haar `2`-adic joint laws and continuous-representative invariants;
     3. bulk carry/window/BS local weak limit/positive-regime Tutte-matching-metric-Ihara germs and centered Gowers/nilsequence limits (`[R: Dossier 10]`);
     4. exact transitions on `[1, B]` through horizon `J_0`, exact labeled root levels `A_k` (`k \le K_0`), and exact inverse-tree growth rate `\lim |F^{-n}(1)|^{1/n} = 4/3` (**`Corollary 200.4`**, via **`Lemma 200.3`** `2^s` disjoint protected odd-unit ancestors, `[R: Dossier 19]`);
     5. qualitative density-`1` `O(\log n)` Tao descent and exact `3 \nmid y` Mazur predecessor-density classification (`[R: Dossiers 7, 8]`);
     6. real branch slopes/drift, bulk ternary laws, and `c_*(3)` singular ternary empirical-limit floor on escaping orbits (`[R: Dossier 6]`).
   - Thus NO Boolean, algebraic, analytic, or arbitrary predicate of `\mathcal{B}^\circ(B, J_0, K_0)` can separate `3+` from cycling and escaping countermodels above `2^{71}`.

4. **Sharp Separating Observables, Concrete `C^*`-Compacts, & High Periodic Haar Countermodel (`§200.3`):**
   - Certifies the full `11 \times (6 + 12)` Independence & Observable Truth Matrix (`M D H U F K N L R I C G`) across `3+, 3-, 3d5, 5+, W, S, P, C, J, H, P*`, including exact first unequal marked prefix lengths.
   - **`Proposition 200.5`:** Proves **both** infinite-edit maps `S` and `H` (even though `H` preserves every odd indegree!) contain explicit **rank-one compact projections** inside their concrete inverse-branch `C^*`-algebras on `\ell^2(\mathbb{N}_{>0})`, strictly distinguishing them from `3+` (zero compacts, Dossier #14).
   - **`Proposition 200.6`:** Constructs a genuine **periodic** finite-modulus Haar table `P*` (`M = 2^a`, `Y = (M-1)/3`, `D_* = (M-3)Y`) agreeing with `3+` on `[1, 2^{71}]`, matching all-depth compatible parity bijections AND ANY finite list of exact prime reductions (`a = 74`: verified `74`-step cycle at `Y > 2^{71}`; `a = 182`: simultaneous exact reductions at `p \in \{5, 7, 11, 13\}` and mod `9` with verified `182`-step cycle!).

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all `6` transcripts (`PASS`) in `2.19 s` (`34,144 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Milestone 200 Status:** **200 mathematical continents explored (`227` Elimination Filter tests)**; Candidate Dossier #66 queued for cross-model Stage-2 refereeing; Post-200 frontier (Wave 134B `C201–C202`) already launched.
