# Wave 134B Autopsy: Continent 201 (Discrete Ricci Curvature & Sharp Log-Sobolev Law) & Continent 202 (Non-Abelian Representation Theory & Cayley Dynamics of `G_m`)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 228–229`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #67 banked** with full executable verification (`PASS`, `2.78 s`, `35,072 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the full control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, finite two-edit cycles, high swap above `2^{71}`, and `O(\log X)` sparse escape):

- **Discrete-Curvature Engine (`Continent 201`, `Test 228`, `[P][C]`):**
  - Modifying `r` arrows in bounded degree changes only `O(r)` edge/vertex records determined by radius-`2` balls (covering Forman, Ollivier–Ricci, Lin–Lu–Yau, and local Bakry–Émery `CD` invariants). Hence a finite edit, high swap, or `O(\log X)` sparse escape shifts normalized curvature densities by `o(1)`.
  - On `S_p`, scaling by `d'/d` conjugates both generators with colors intact, identifying all curvature distributions and Gross log-Sobolev constants across `3+`, `3-`, and `3d5` (`p \nmid 2qd`).
- **Affine-Representation / Cayley-Walk Engine (`Continent 202`, `Test 229`, `[P][C]`):**
  - Unit-offset scaling conjugates the full affine group `G_p = \langle A, B \rangle \le \mathrm{Aff}(\mathbb{F}_p)` identically across `3+`, `3-`, and `3d5` (`p \nmid 2qd`).
  - Every deterministic word acts unitarily even where random-word averages contract rapidly, so group-walk mixing cannot exclude an exceptional deterministic cycle or ray.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #67)

### Continent 201 — Discrete Ricci Curvature & Sharp Gross Log-Sobolev Geometry (`Test 228`, `[P][C]`)

1. **Exact Pentagon Transport Formula & Complete Integer/CF1 Limiting Curvature Laws (`§§201.1–201.3`):**
   - Proves the exact **Pentagon Formula `(1)`** (`\kappa_0 = -2z + \min(z, M)`, `2\kappa_{1/2} = \kappa_L = -2z + M`) showing pentagons (`I, II, III`) govern optimal transport even where triangles and squares have zero asymptotic density.
   - Derives the complete finite rational limiting distributions of `(\kappa_0, \kappa_{1/2}, \kappa_L, F, F^\#)` and Bakry–Émery pencils across `D_N^+`, `3+/3-/3d5` (all three tripling limiting laws **coincide identically**, refuting strict tripling mean separation!), and `5+`, with exact mean Forman limits:
     $$D^+: -\frac{7}{3}, \qquad 3+, 3-, 3d5: -\frac{124}{33}, \qquad 5+: -\frac{279}{85},$$
     exact piecewise-linear `CF1` phase laws (knots `a \in \{1, 3/2, 7/4, 2\}`; first two mean Forman limits `-17/4, -43/11`), complete triangle classifications across all six families, and global unnormalized Bakry–Émery minima stabilizing at `-2` (`D^+`) and `-3` (all augmented fusions).
   - Independent primal min-cost flow vs. dual Kantorovich potentials agree across **`9,227` nonloop edges** (`0` mismatches).

2. **Complete Modular Atlas & Exhaustive Positive-Edge Classification (`§201.4`):**
   - Proves generic `S_p` edges (both `A` and `B`, simple shadow and multigraph) have limiting point mass at **`(\kappa_0, \kappa_{1/2}, \kappa_L, F, F^\#) = (-1, -1/2, -1, -4, -4)`** and unnormalized Bakry–Émery `K = -2` (walk-speed `-1/2`).
   - By exact rational-root factorization of all `26` radius-`2` affine words (`134–139` rational roots per branch), proves the **exhaustive all-prime positive-edge classification**: **the LAST positively curved edges in `S_p` occur at `p = 211` (`q = 3`) and `p = 1031` (`q = 5`)** (`150,75` at `(3,211)` and `179,605` at `(5,1031)` both have `(1/4, 1/8, 1/4)`).
   - Certifies the exact global Bakry–Émery constant for every admissible prime (`-2` everywhere above `136`; exact minimal polynomials for all `9` exceptional cases `p \le 19`, proving `CD < 0` for all `p \ge 5`), and treats the nonunit `3d5` collapse at `p = 5` (`K_4` on units, positive curvature `(2/3, 2/3, 4/3)`).

3. **Infinite First-Hit Tree `\mathcal{T}_1` (`§201.5`) & Sharp Gross Log-Sobolev Law (`§201.6`):**
   - Computes exact tree curvature atoms (`(1,2)\to(0,1/2,1)`, `(2,2)\to(0,0,0)`, `(2,3)\to(-1/3,-1/6,-1/3)`, `(3,3)\to(-2/3,-1/3,-2/3)`) and all five exact Haar/stationary sampling-ensemble edge frequencies.
   - Proves on `S_p` (both multigraph walk and simple-shadow random walk):
     $$\operatorname{diam}(S_p) \asymp_q \log p, \qquad \lambda_1(S_p) \asymp_q (\log p)^{-2}, \qquad \rho_{\mathrm{LS}}(S_p) \asymp_q (\log p)^{-3},$$
     establishing a **full extra logarithmic factor** separating Gross log-Sobolev from the spectral gap via a localized affine-group tent pushed forward onto support size `\le p^{1/2}`.

---

### Continent 202 — Non-Abelian Representation Theory & Cayley Dynamics of `G_m` (`Test 229`, `[P][C][R]`)

1. **Exact Group Structure, Prime-Power Tower, Mackey Decomposition, & Word Laws (`§§202.1–202.2`):**
   - Proves `G_m = g(\mathbb{Z}/m) \rtimes H_m` (`g = \gcd(m, d)`, `R = m/g`, `H_m = \langle 2, q \rangle`), commutator width `1`, exact prime-power tower lifting `h_{p^k} = \operatorname{lcm}(r_2, r_q) p^{(k-e)_+}` (`e = \min(e_2, e_q)` — single-generator Wieferich delay need not delay the joint group), exact Mackey decomposition (`h_p` linear characters + `(p-1)/h_p` induced `h_p`-dimensional blocks, each occurring with multiplicity `1` on `\mathbb{F}_p` and `h_p` in `L^2(G_p)`), and exact Frobenius word laws `(9)` for `[X, Y]` and `X^2 Y^2`.
   - Certifies exact regular/quotient/induced spectral polynomials, diameters, and gap brackets across all **`63` map-prime cases `5 \le p \le 61`** (`20` abelian-dominated, `42` induced-dominated, `1` collapse at `(3d5, 5)`).

2. **Eventual Symmetric Gap Separation & Two-Scale Mixing (`§202.3`):**
   - Links the abelian quotient gap and diameter to the longer reduced vector `t = h/l \gg \sqrt h` of the relation lattice `\Lambda`: `\lambda_{\mathrm{ab}} \sim \pi^2/t^2`, `\operatorname{diam}(H, S) \asymp t`.
   - Using **Corvaja–Zannier** (`Proposition 2`) on multiplicatively independent `{∞, 2, q}`-unit pairs, proves unconditionally `t/\log p \to \infty`, `h/\log^2 p \to \infty`, and **`\lambda_{\mathrm{Cay}}(G_p) = \lambda_{\mathrm{ab}}(H_p) = o((\log p)^{-2})`** for every sufficiently large admissible prime (so the abelian quotient **eventually always dominates** the `(\log p)^{-2}` Schreier gap!).
   - Proves sharp continuous-time relative `L^2` mixing time `\asymp_q (\log p)^3` on the translation complement (and `\asymp_q \max(t^2, \log^3 p)` on the full group).

3. **Directed Singular Spectra, Moving-Coset Diffusive Mixing, & Observed-Count Logarithmic Mixing (`§§202.4–202.5`):**
   - Computes exact directed singular spectra `(|\cos(\pi j/L_p)|)` and proves the directed multiplier lands in a deterministic coset of `\langle q \rangle` of period `b = h_m/L_m`, mixing diffusively inside that moving coset in **`\Theta(L_m^2)`** steps (refuting linear-time heuristics).
   - **Theorem `(W)` (`[P][R: Baker–Wüstholz]`):** Proves via adjacent pair-swaps and two-sided small-run scoring that **even revealing the exact odd count `K`**, the directed translation `T \in \mathbb{Z}/R` mixes to uniform in **logarithmic time `N \ge C_{q,a}\log(2R)`** in joint TV (`\ll_{q,a} (\log(2R))^{-a}`) for **both `q = 3` and `q = 5`** (handling positive real drift as well as negative drift!), confirmed explicitly at `p = 61, N = 24`.

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all `7` transcripts (`PASS`) in `2.78 s` (`35,072 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #67 queued for cross-model Stage-2 refereeing; both curvature and affine-representation proof engines permanently retired (`Tests 228–229`).
