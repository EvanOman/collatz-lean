# Wave 130A Autopsy — Continent 187 (Potts, XY, & Arithmetic Spin-Glass Statistical Field Theory) & Continent 188 (Semilinear Invariants, Synchronized Reachability, VASS, & Ranking Impossibility)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), while producing substantial permanent-theory results (Candidate Dossier #60, queued for cross-model Stage-2 refereeing).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 214–215`)

1. **Continent 187 (`Test 214` — Statistical-Physics Partition Functions, Fisher Zeros, & Signed Frustration):**
   - **Kill (`[P][C]`):** Every open path admits a gauge erasing all edge signs, and an even-odd-count cycle (such as the two-edit cycle `5, 11, 20, 10, 5` with `d(5)=d(11)=7`) has positive sign product and costs zero violations. Inserting one edge alters the real log partition function by `O(1)`, optimal violations by `\le 1`, and every fixed-order high-temperature cumulant by `O_k(1)` in bounded degree — so the high swap (`h = (4^{52}-1)/3 > 2^{71}`) and the `O(1+\log X)`-edit escape ray leave the full real pressure curve and all limiting high-temperature coefficients invariant.
2. **Continent 188 (`Test 215` — Semilinear Inductive Separators, VASS Coverability, & Finite-Modulus Lexicographic Ranks):**
   - **Kill (`[P][C]`):** Every fixed-modulus quotient graph retains all original edges with infinitely many witnesses; concrete edited runs survive every sound overapproximation, while even the unedited quotient admits spurious upward odd loops that break every finite-modulus monotone lexicographic rank (even on the terminating `CF1` control!).

---

## 2. Permanent Theory Banked (Candidate Dossier #60)

### Part I — Continent 187: Potts, XY, Complex Zeros, & Arithmetic Spin Glasses

- **Inverse-Tree Branching & `Q`-State Potts Phase Diagram (`§§187.1–187.2`, `[P][C][R: Dossier #19]`):**
  - Integer inverse trees have exact branching number `c = 1 + 1/q` (`4/3` for tripling, `6/5` for quintupling); for `CF1`, `16`-bit operator iteration certifies `1.4999436344 \le c_{\mathrm{CF}} \le 1.50005837762`.
  - Proves exact equality of uniqueness and wired ordering thresholds `v_u = v_c` (via FK random-cluster heat-bath coupling), exact variational characterization `v_c = \inf_x \sup_i v_i(x)`, and certified outer brackets for `v_c` and free-state reconstruction `v_{\mathrm{rec}}` across `Q = 2, 3, 4, 5` and all three tree families (`3, 5, \mathrm{CF1}`).
  - **Strict Separation from Linear Instability (`[P][C]`):** Proves `v_c(Q) < Q/(c-1)` for **every `Q \ge 3`** across all trees (forcing a first-order jump in the descendant-supremum magnetization; fixed-root continuity/jump remains `[H]`).
  - **Antiferromagnetic Uniqueness Theorem (`[P]`):** For **every `Q \ge 3`**, Gibbs uniqueness holds throughout `-1 \le v \le 0` (down to zero-temperature proper colorings!) on all five trees (`Q = 2` has threshold `-2/(c+1)`).
  - **Large-Palette Phase-Transition Separation (`§187.2a`, `[P][C]`):** Proves `1 + v_c(Q) \asymp Q^\gamma` (`\gamma = 1/(1+\iota)` from one-sided downward subtree boundary expansion `\iota`) with **strictly disjoint certified exponent intervals**:
    - tripling: `\gamma \in [47/57, 5/6]`,
    - quintupling: `\gamma \in [89/99, 10/11]`,
    - `CF1`: `\gamma \in [289/389, 3/4]`,
    while reconstruction grows **linearly** (`\lim_{Q\to\infty} v_{\mathrm{rec}}(Q)/Q = 1/(c-1)` via a block majority-repeat decoder), so `v_c/v_{\mathrm{rec}} \to 0`.
- **Exact `O(2)` XY Branching Threshold & Fusion Ordering (`§187.3`, `[P][C]`):**
  - Via Fourier log-concavity (`I_{|n|}/I_0`) and replica domination, proves coexistence on `\mathcal{T}_1` **iff** `\exists` conserved unit flow with `\sup_\xi \sum_{i\in\xi} (r^{-|i|} f_i)^2 < \infty` (`r = I_1(\beta)/I_0(\beta)`), giving `c r(\beta_c) = 1` certified to **`10^{-22}`**:
    - `c = 4/3` (tripling): `\beta_c \in [2.3693011773084303847002, 2.3693011773084303847003]`,
    - `c = 6/5` (quintupling): `\beta_c \in [3.3580943844044800049126, 3.3580943844044800049127]`,
    - `CF1`: `\beta_c \in [1.8239642563735150241986, 1.8242325496056376467202]`.
  - **Finite XY Ordering Temperature on Every Fusion Graph (`[P]`):** Embedding a subdivided binary tree inside the even vertices of `D_\infty^+` proves `0 < \beta_c^{\mathrm{XY}}(G_\infty^+) \le r^{-1}((\sqrt 5 - 1)/2) < \infty` (with Dobrushin lower bound `\Delta(e^{4\beta}-1) < 1`).
- **Fisher/Chromatic Zeros, Modular Frustration `\Theta(p/\log p)`, & Griffiths Kill (`§§187.4–187.5`, `[P][C]`):**
  - Proves uniform bivariate zero-free region `|Q| > 6\Delta^2 |v| \max(1, |1+v|)^\Delta` on all finite clips (`10^{-18}` certified root multisets for `30` polynomials at `N = 8`).
  - For deterministic couplings `J_e = +1` (halving/successor) and `-1` (odd), proves:
    - Integer fusions: `\Omega(\log N) \le L(G_N^+) \le O(N/\log N)` and **`\lim e_0(G_N^+) = -(3/2 + 1/q)`** (all three tripling offsets coincide in the limit; `CF1` has no limit, oscillating over `[-2, -11/6]`).
    - Modular graphs `S_p` (simple and raw, including polynomial `CF` fields): **`L(S_p) = \Theta(p/\log p)`**, `e_0 = -2 + \Theta(1/\log p)` (`103` independently scored ground-state certificates, `46` exhaustive branch-and-bound optima).
  - **1D Griffiths Kill (`[P]`):** Gauge invariance forces `Z_n = 2(2\cosh\beta)^{n-1}` on any open chain with `J_i = (-1)^{w_i(x)}`, so free energy `\log(2\cosh\beta)` is real-analytic for **every** parity stream (zero-field Griffiths singularities impossible).

### Part II — Continent 188: Semilinear Invariants, Synchronized Reachability, VASS, & Ranking Impossibility

- **Theorem 188.1 (Complete Semilinear Invariant Classification, `§188.1`, `[P][C]`):**
  - Proves the exact SCC decomposition of the two-lift quotient on `\mathbb{Z}/M\mathbb{Z}` for ALL `M = 2^a q^b u` (single `q`-unit sink per sector, with `3d5` splitting into `5\mid x` and `5\nmid x`; remaining SCCs are doubling orbits on `q`-multiples with `2^a \mid x` plus singletons; every sink contains both an all-odd and an all-even cycle; independently audited across all `4,000` moduli `M = 1..1000`).
  - Completely classifies **all** Presburger/semilinear forward- and backward-invariant subsets: in each sector, either (1) a finite union of cycles plus finite predecessor trees, or (2) all `q`-units plus eventually periodic initial segments of `2^j y` chains (`q \mid y` odd) whose infinite chains correspond exactly to a union of doubling orbits mod some odd `m` divisible by `q|d|`. Backward invariants are exact complements (`3+` has infinitely many proper coinfinite examples, every infinite one containing `1`; `CF1` is strongly connected at every `M`, so every infinite semilinear forward invariant is all of `\mathbb{N}_{>0}`).
- **Theorem 188.2 (Non-Context-Free Synchronized Reachability & Inductive Interpolation Barrier, `§188.2`, `[P][C]`):**
  - Synchronized reachability `R_T` is **NOT even context-free in ANY base `b \ge 2`** (hence neither Presburger nor definable in `(\mathbb{N}, +, V_b)`), proved directly via the exact `q \mid y` slice `x = 2^k y` (`\Omega_b(b^n)` automaton states; `w\#w` pushdown pumping).
  - **Inductive Interpolation Barrier (`[P]`):** Any Presburger right-inductive relation `I(x, y)` containing all first steps above any floor must contain **ALL** sufficiently large same-sector pairs `(x, y)` with `q \nmid y` (forcing spurious returns at arbitrary heights even above `2^{71}`, and extending to polynomial+congruence tests).
  - Exact `t`-step graph requires `2^t` minimal linear rays, and `T^t(x) \bmod M` has exact least period `2^t M` (`M > 1`).
- **Theorem 188.3 (All-Dimension Lexicographic Ranking Impossibility, `§188.3`, `[P][C]`):**
  - **NO** finite-dimensional lexicographic tuple that is eventually monotone on each congruence class of any common modulus `M \ge 1` (covering piecewise-affine, arbitrary-degree piecewise-polynomial, real exponential-polynomial, and Presburger-defined functions, with no sign restriction!) can strictly decrease under all sufficiently high steps — holding for **all four integer maps AND terminating `CF1`**.
  - Constructs a minimal `2`-counter Minsky machine (`7+q+c` states, `10+q+c` arcs; proves 1 counter impossible) and `3`-place clean-exit transfer net, proves direct VASS path-translation pumping creates **simple macro cycles of every length `l \ge 2` above every floor `F`** (certified `l = 2..64` above `2^{71}`), while refuting universal trivial coverability via sector-splitting nets.

---

## 3. Reproducibility & Verification Summary

- Verified under `(ulimit -v 240000 && timeout 12s ...)` in **5.95 seconds** (`32,712 KiB` peak RAM) with zero repository/Lean modifications: frozen `Collatz/Statement.lean` SHA-256 verified, all `9/9` regenerated certificate tables matched byte-for-byte (`4,000` quotient audits, `4,200` sink cycles, `103` signed ground-state scores, `46` exhaustive optima, `30` isolated root multisets), and full manuscript reconstructed byte-for-byte.
