# Wave 136A Autopsy: Continent 209 (Discrete Exterior Calculus, Simplicial Hodge `1`-Laplacians, & Flag-Complex Cohomology) & Continent 210 (Combinatorial Game Theory: Impartial Sprague–Grundy, Loopy Draws, & Partizan Surreal Games)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 236–237`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #71 banked** with full executable verification (`PASS`, `5.68 s`, `29,940 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global proof engines fail Gate 0 immediately on the reference map `3+` itself and across the full 13-map control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, two-edit cycle, high swap above `2^{71}`, `O(\log X)` sparse escape from `101`, Test 28b, and the even-edge edit `T(2) = 4`):

- **Hodge Gradient-Projection Engine (`Continent 209`, `Test 236`, `[P][C]`):**
  - Seeking a uniform positive gradient projection `f_N(Tx) - f_N(x) \ge 1/100` on every internal arrow with `x > 1` already fails at `N = 32` on `3+` itself (`11 \to 17` has exact rational gradient increment `-121095579207 / 331449568796 < 0`), fails on every integer and `CF13/31/35` control, and even on terminating `CF1` drops below `1/100` (`574884147921 / 80557455735149` at `13 \to 11`).
  - Furthermore, the even edit `T(2) = 4` traps `\{2, 4\}` while leaving every simple undirected fusion graph and all unmarked Hodge spectra literally unchanged.
- **Downward Mex-Color Lyapunov Engine (`Continent 210`, `Test 237`, `[P][C]`):**
  - Seeking finite color weights `V(x) = x a_{g(x)}` with strict descent `V(Tx) \le (99/100) V(x)` fails immediately on `3+`: the two arrows `3 \to 5` and `11 \to 17` exchange final downward mex colors with combined size ratio `85/33 > 1`, cancelling all color weights identically (with matching color-swap kills on `3-, 3d5, 5+, CF1/13/31/35`, high swap, sparse escapes, and `2 \leftrightarrow 4`).

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #71)

### Continent 209 — Discrete Exterior Calculus, Simplicial Hodge `1`-Laplacians, & Flag-Complex Cohomology (`Test 236`, `[P][C][R]`)

1. **Flag-Complex Collapse, Systole `4`, & Sharp Cycle-Generator Bounds (`§209.1`):**
   - **Flag Theorem:** Across **every cutoff `N` and every admissible prime `p`**, all flag complexes `X(D_N^+), X(G_N^+), X(S_p)` contain **zero tetrahedra (`K_4`) and zero octahedra** — every triangle-adjacency graph is a forest, so every complex collapses to a connected graph with free integral homology (`b_0 = 1`, `b_1 = e - v + 1 - t`, `b_{j\ge 2} = 0`).
   - Whenever `b_1 > 0`, the homological systole is **exactly `4`** (`b_1/N \to 1/2` on `D^+`, `1/2 + 1/q` on integer augmentations, dyadic phase `[5/6, 1]` on `CF1`, and `b_1(S_p) = p - 7` eventually).
   - Proves **sharp uniform generating cycle lengths** for integral `H_1`: **`5, 6, 7, 7, 8, 8`** on `D^+, 3+, 3-, 3d5, 5+, \mathrm{CF1}`, and **exact `12`** on `S_p` for both `q = 3, 5` — plus a sharp **short-cycle rank jump**: for `q = 5`, `r_{11}(p) = O(1)` jumps to `r_{12}(p) = b_1`, whereas for `q = 3`, `r_9(p) = O(1)` jumps at length `10` to **`p - O(p/\log p) \le r_{10}(p) \le r_{11}(p) \le b_1 - [\mathbb{F}_p^\times : \langle 2, 3\rangle] + O(1)`** (unbounded deficit at length `11`!).

2. **Triangle Atlas, Hodge Spectrum, & Finite-vs-Infinite Gap Split (`§§209.1–209.2, 209.5`):**
   - Classifies all triangles across all 6 fusions and all admissible primes, proving **four isolated triangles (`4 P_1`) persist on `S_p`** for all `p > 53` (`q = 3`) and `p > 113` (`q = 5`), and computing the exact up-Laplacian `B_2 B_2^\top` spectrum (`P_j` and `K_{1,3}` blocks, sharp universal positive floor **`3 - \sqrt{3}`**).
   - Certifies exact integer characteristic polynomials `V(t), W(t)`, traces, pseudodeterminants, Hodge splits, and `4096`-bracketed gaps across `140` graphs (`N \le 32`, `p \le 61`).
   - Proves the down-Laplacian always dominates asymptotically: `N \lambda_+(\Delta_1(X(D_N^+))) = \Theta(1)`, **`N \lambda_+(\Delta_1(X(G_N^+))) \to \infty`** on all five augmentations (via trace collapse from C207), and `\lambda_+(\Delta_1(X(S_p))) = \Theta_q((\log p)^{-2})`.
   - Contrasts finite cutoffs with infinite counting `\ell^2`: on **every infinite fusion `X(G_\infty^+)`**, `\ker \Delta_1` is infinite-dimensional AND **`0` is isolated in `\sigma(\Delta_1)`** (`(\sqrt 2 - 1)^2/3` lower bound on exact part), whereas on the first-hit tree `\mathcal{T}_1`, `B^\top B` has an infinite-dimensional `0`-eigenspace while `BB^\top` has no `0`-eigenvector and both spectra contain `[0, 4]`.

3. **Exact Limiting Hodge Decompositions & Strict `CF1`/Modular Separations (`§§209.3–209.4`):**
   - Proves the unit fusion arrow current converges in `(exact, coexact, harmonic)` energy fractions to `(1, 0, 0)` on `D^+` and exact variational `(1 - R/M, 0, R/M)` on integer augmentations (`R_{3+} = R_{3-}`), with certified strict harmonic enclosures **`0.2803 < R/M < 0.6748`** (`q = 3`) and **`0.3364 < R/M < 0.7215`** (`q = 5`), and proves **strict `CF1` dyadic-phase oscillation**:
     $$\left.\frac{R}{M}\right|_{s=1} \ge \frac{1}{3} > \frac{22}{67} \ge \left.\frac{R}{M}\right|_{s=3/2}.$$
   - On `S_p`, proves the canonical two-arrow current is divergence-free (`(0, 0, 1)`, exact eventual coexact energy `20/3`), while the deterministic cubic single-arrow selector `bit` has exact affine-group limit `(\gamma_q, 0, 1 - \gamma_q)` with `\gamma_q = R_\Gamma(A, B)/4`, strictly separated across slopes via radius-`11` integer dipole voltages (`148,135` / `214,021` vertices):
     $$0.166640 < \gamma_3 < 0.166645 \quad < \quad 0.166659 < \gamma_5 < 0.166662.$$

---

### Continent 210 — Combinatorial Game Theory (Impartial, Loopy, Partizan, & Valuation Subtraction Games) (`Test 237`, `[P][C][R]`)

1. **Downward-DAG Impartial Classification & Automaticity Dichotomy (`§210.1`):**
   - Proves exact `2`-automaticity on `D^+` (`g(x) \in \{0, 1, 2\}`, losing density `1/2`, misère differs only on `1, 2, 3`) and on `CF1` (certified **49-state binary automaton** for `(g, g^-)` via closed `277`-tuple product induction, exact dyadic-phase oscillation between `L_{10} = (1/2, 1/3, 1/6, 0)` and `L_{11} = (23/96, 21/64, 61/192, 11/96)`).
   - Proves **NONE of the four arithmetic augmentations (`3+, 3-, 3d5, 5+`) is automatic in ANY integer base `b \ge 2`** (even for losing bits alone!).
   - Proves exact finite-pattern densities exist for all four integer rules via Haar contraction (exact losing densities `3/8` for `3+`, `2/5` for `3-`, `(2+a)/6` for `3d5` with `22314/59049 \le a \le 22719/59049`, and `(4+a)/10` for `5+` certified via `13`-step contraction `80767557553651712 < 20^{13}`), and proves normal vs. misère outcomes differ finitely (`1,2,3,(5)`) on `D^+, 3+, 3-, CF1` vs. **infinitely often with density `0`** on `3d5, 5+`.

2. **Loopy Smith–Fraenkel Draw Transitions & Unconditional `3+` Floor-Game Finiteness (`§210.2`):**
   - Proves `{T(x), x - 1}` leaves EVERY `x \ge 3` drawn on `3+, 3-, 3d5, 5+` (and sparse/edit controls), whereas `CF1` has exact P-positions `2^j - 1` and a **discontinuous 1-vertex clipping jump** at `N = 3H/2 + 1` (turning `H/2` decisive entries into draws; clipped draw limit set `[2/3, 1]`).
   - Solves directed modular loopy games on `S_p` for ALL primes: exact draw fractions `1 - 2/p` (terminal `0`) and `1 - 5/p` (terminals `0, d`) beyond exact sharp exceptional cutoffs **`p = 41` (`q = 3`)** and **`p = 107` (`q = 5`)**.
   - **No-Draws Theorem for `\{T(x), \lfloor x/2 \rfloor\}` on `3+`:** Proves **unconditionally** (with zero assumption on Collatz!) that **every `x \ge 1` has a finite generalized Smith–Grundy value `G(x) \in \{0, 1, 2\}`** (via a 5-level `7^6` label identity `G(2^k m - 1) = G(3 \cdot 2^{k-2} m - 1)` and three forced excursions `512 \mid x + 5` forcing contradictory adjacent P positions at `9k/2` and `9k/4`), separating `3+` from `3-, 3d5`, and the two-edit control (all drawing at `x = 5`).

3. **Partizan Conway Surreal Values & Thermography (`§210.3`):**
   - Solves **Model P1** (even Left / odd+downward-shortcut Right) completely in closed form for all `x` across all 6 families: proves **all three tripling rules (`3+, 3-, 3d5`) share the EXACT SAME limiting temperature distribution** (average positive heat `1/12`, `\max_{x\le N} t = \frac12\log_3 N + O(1)`) despite **opposite spatial mean values (`+1/4` vs. `-1/4, -1/4`)**, while `5+` has mean `17/32` / heat `9/160`, and `CF1` is **100% cold (all surreal dyadic numbers)** with strict dyadic mean oscillation `[1/3, 5/9]` (`\sum_{x<2^j} m = 2^j/3 + j - 3 + 8/(3\cdot 2^j)`).
   - Solves **Model P2** (parity-bit games): chronological order collapses to cold/unit switches (`t \le 1/2`), whereas **reversing bit order** makes the entire tree canonical with exponential temperature **`t = 2^{k-2}`** (`512` at `k = 11`).

4. **Descending/Reverse-Preimage Games & Universal Valuation Subtraction Constant (`§§210.4–210.5`):**
   - Classifies descending (`F, F+path, F+half`) and truncated reverse-preimage games (exponentially shrinking undecided mass, `O(N^{1-\delta})` infinite labels, exact `CF1` phase jump `2/3` vs `\le 5/8`).
   - Proves across **all 13 Gate-0 controls** that the valuation subtraction games `U` (`x \mapsto x - a(x)`) and `V` (`x \mapsto x - a(x), x - 1`) share the **exact same universal finite-pattern law** governed by `\rho = \sum_{t\ge 1} h(t) 2^{-t-1} = 0.364705882352941176497693289606\ldots`, proving **`\mu(\rho) = 8` (hence transcendental & non-automatic in every base)** and transcendental `k`-heap Nim-sum P-densities for all `k \ge 2`.

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all `11` transcripts and assembled manuscript (`PASS`) in `5.68 s` (`29,940 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #71 queued for cross-model Stage-2 refereeing; both Hodge-gradient and mex-color Lyapunov proof engines permanently retired (`Tests 236–237`).
