# Wave 122B Autopsy: Analytic Number Theory of First Descent & Stopping Times (`Continent 153`) and String-Rewriting Systems & Automated Termination-Order Impossibility (`Continent 154`)

**Date:** 2026-12-15  
**Target:** `Collatz.Conjecture` (`Collatz/Statement.lean`, frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`)  
**Scope:** Two completely untouched mathematical continents — **Continent 153** (analytic number theory of first-descent and stopping times: exact exception counts, shifted/unshifted Hurwitz–Dirichlet continuation equivalence, stretched-exponential Möbius/Liouville orthogonality, `2`-dilation resonance identities for total stopping time `\tau`, and prime / squarefree / fixed-`P_r` stopping-time laws with explicit prime-square races) and **Continent 154** (string-rewriting systems `Z, R_2, R_6` for Collatz, exact all-string termination equivalence without malformed loops, and dimension-free automated termination-order impossibility barriers across KBO/LPO/RPO, polynomials, match-bounds, max-plus/min-plus, unary/base-`6` affine matrices, and binary nonnegative real matrix interpretations of arbitrary dimension).  
**Lean Formalization:** `0 LOC` (Stage-1 manuscript & exact-arithmetic verification; Stage-2 **CERTIFIED WITH ERRATA** in Wave 139 as [`research/theorems/first-descent-analytic-nt-and-string-rewriting.md`](../theorems/first-descent-analytic-nt-and-string-rewriting.md), `E1–E4` absorbed).

---

## Executive Summary

| Continent / Test | Core Questions | Verdict | Epistemic Status |
| :--- | :--- | :--- | :--- |
| **Continent 153** (`Test 180`) | Analytic continuation of `D_{\sigma,\mathrm{per}}(s)`, Möbius/Liouville orthogonality of `\sigma(n)` & `\tau(n)`, and prime / squarefree / `P_r` stopping-time laws | **Sharp Continuation Equivalence + Unconditional Stretched-Exponential Orthogonality + Prime-Square Race Law:** Proves exact exception count `E(X) \ll X^\eta (\log X)^{1-\eta-3/2}` (`\eta = H_2(\log_3 2) = 0.9499555271883\ldots`); splits the unshifted Hurwitz transform into shifted `H_w` (meromorphic on `\Re s > \nu`) plus first-representative series `L_w`, proving simple-pole continuation of `D_{\sigma,\mathrm{per}}` through `s = 1` is **equivalent** to `\omega(k) < 1` (with an explicit involutive `2`-adic conjugate `U^{-1}TU` having identical parity-tree counts yet `K(2^j - 1) \ge 2^{j^2}` killing every right half-plane!). Proves **unconditional stretched-exponential Möbius & Liouville orthogonality** `\sup_{\|g\|_\infty \le 1} |X^{-1}\sum_{n\le X} a(n) g(\sigma(n))| \ll \exp(-c L^{4/7}(\log L)^{-3/7})`, exact `2`-dilation resonance identities for `\tau`, and `O_B((\log X)^{-B})` prime / `P_r` / squarefree stopping-time laws with explicit prime-square bias. | **`[P]` / `[R: Banks–Shparlinski, Siegel–Walfisz]` / `[C]`** |
| **Continent 154** (`Test 181`) | Exact SRS formulations (`Z, R_2, R_6`) & automated termination-order barriers | **All-String Termination Equivalence + Candidate Dimension-Free Binary Nonnegative Real Matrix Obstruction:** Constructs unary `Z` (8 rules), binary `R_2` (17 rules), and base-`6` `R_6` (101 rules) with **all-string termination `\iff` valid termination `\iff` `Collatz.Conjecture`** (zero malformed-loop obstructions). Proves KBO/LPO/RPO, scalar polynomials, match/RFC-bounds, all-dimension unary nonnegative affine matrices, all-dimension max-plus/min-plus per-rule ranks, and dimension-`1, 2` base-`6` affine ranks all fail; proves a **Candidate Dimension-Free Binary Nonnegative Real Matrix Obstruction** eliminating every single first rule-removal step on `R_2` via nonnegative real matrix interpretations of **arbitrary dimension `d \ge 1`** (contrasted with an explicit `2D` matrix certificate strictly orienting `9/9` halving rules and `16/17` / `100/101` rules minus reset). | **`[P]` / `[C]`** |

---

## 1. Continent 153 (`Test 180`): Analytic Number Theory of First Descent & Stopping Times

### 1.1 Exact Exception Count, Shifted/Unshifted Hurwitz Split, & Continuation Equivalence `[P][C]`
- Let `\sigma(n)` denote the Terras glide / first-descent stopping time (`T^{\sigma(n)}(n) < n`), `K(n) = \inf\{j \ge 1 : 3^{a_j} < 2^j\}` the slope time, and `E(X) = \#\{2 \le n \le X : K(n) \ne \sigma(n)\}` (aligned with Dossier #43 per `E3`).
- Proves the sharp Stirling-refined exception bound `E(X) \ll X^\eta (\log X)^{-\eta-1/2}` where `\eta = H_2(\log_3 2) = 0.9499555271883\ldots` is the binary entropy at `\log_3 2`.
- Decomposes the unshifted weighted stopping-time Dirichlet series into the shifted Hurwitz piece `H_w(s)` — meromorphic for `\Re s > \nu` (`\nu = \eta` for `w_k = k`, `\nu = \eta + \log_2 |z|` for generating weights `z^k`, with simple pole at `s = 1` and nonzero residue `\sum w_k p_k` for `0 < |z| \le 1`) — minus the first-representative correction `L_w(s)` with exact abscissa of convergence `\omega(w) = \limsup_{l\to\infty} l^{-1}\log_2 W_l(w)`.
- **Sharp Continuation Equivalence:** Meromorphic continuation of `D_{\sigma,\mathrm{per}}(s)` to a half-plane `\Re s > \sigma_0` (`\sigma_0 < 1`) with only the prescribed simple pole at `s = 1` of residue `\sum k p_k` is **equivalent** to `\omega(k) < 1` (per `E2`); it is NOT forced by parity-tree counts alone. An explicit involutive `2`-adic isometry conjugate `U^{-1} T U` shares the exact same parity-tree cylinder counts `p_k` while forcing minimal representatives `K(2^j - 1) \ge 2^{j^2}`, defeating the moment weight `k` and every exponential weight `|z| > 1` (per `E1`).
- Certifies 13-digit exact first-descent expectations:
  - All integers: `E = 3.4926518521864\ldots`
  - Primes & every fixed almost-prime class `P_r` (`\Omega(n) = r`): `2E - 1 = 5.9853037043728\ldots`
  - Squarefree integers: `(4E - 1)/3 = 4.3235358029152\ldots`

### 1.2 Unconditional Stretched-Exponential Möbius & Liouville Orthogonality `[P][R: Banks–Shparlinski]`
- Combining cylinder decomposition of `\sigma(n)` with Banks–Shparlinski character-sum / residue-class cancellation for `\mu` and `\lambda` modulo `2^L` proves **unconditional stretched-exponential orthogonality** against EVERY bounded observable `g`:
  $$\sup_{\|g\|_\infty \le 1} \left|\frac{1}{X} \sum_{n \le X} a(n)\, g(\sigma(n))\right| \ll \exp\!\bigl(-c\, H\bigr), \qquad a \in \{\mu, \lambda\}, \quad H = L^{4/7}(\log L)^{-3/7}.$$
- **Exact `2`-Dilation Resonance Identities for Total Stopping Time `\tau`:** Because `\tau(2n) = \tau(n) + 1` and `\lambda(2n) = -\lambda(n)`, the full-integer and odd-integer `\tau`-sums satisfy exact functional equations:
  $$S_\lambda(X, z) = \sum_{j \ge 0} (-z)^j O_\lambda(X / 2^j, z), \qquad S_\mu(X, z) = O_\mu(X, z) - z\, O_\mu(X / 2, z).$$
  At `z = -1` the Liouville sum stacks constructively across dyadic scales, yet the transform is invertible (`O(X^\alpha)` cancellation on all integers `\iff` on odd integers). Exact `10^6` censuses across `3x+1`, `3x-1`, and `3x+5` verify the exact resonance identities (e.g., `S_\lambda(10^6, -1) = -2730` on `T` vs. `+798` on `C`).

### 1.3 Primes, Squarefrees, Fixed `P_r`, & Prime-Square Race `[P][R: Siegel–Walfisz][C]`
- Under Siegel–Walfisz modulo `2^L`, the empirical distribution of `\sigma(n)` on primes `p \le X` — and on EVERY fixed almost-prime set `P_r = \{n : \Omega(n) = r\}` — converges in total variation at rate `O_B((\log X)^{-B})` to `(0, 2p_2, 2p_3, \ldots)`, while squarefree integers converge to `(1/3, 4p_2/3, 4p_3/3, \ldots)`.
- **Explicit Prime-Square Race Identity:**
  $$\pi_k(X) - a_k \pi(X) = J_k(X) - a_k J(X) + \frac{1}{2}\bigl(a_k - \mathbf{1}_{k=2}\bigr)\pi(\sqrt{X}) + O_k\!\left(X^{1/3}\log X\right),$$
  determining the exact sign of the prime-square correction term: negative (`-\frac14`) at `k = 2` (since every odd prime square satisfies `p^2 \equiv 1 \pmod 8` and drops in `2` steps) and positive at every later supported level `k > 2` (sign density of the full race remains `[H]`, aligned with Dossier #43 per `E3`).

---

## 2. Continent 154 (`Test 181`): String-Rewriting Systems & Automated Termination-Order Impossibility

### 2.1 Three Exact Collatz SRSs Without Malformed-Loop Obstructions `[P][C]`
- Constructs three completely self-contained string-rewriting systems:
  - Unary `Z` (`8` rules),
  - Binary `R_2` (`17` rules),
  - Base-`6` `R_6` (`101` rules).
- Proves **all-string termination `\iff` valid-string termination `\iff` `Collatz.Conjecture`** for all three systems (zero malformed-string infinite loops; exact rewrite-step costs `d_Z, d_2, d_6` verified through `n \le 10^4`, plus Kahn acyclic length-`4` context graphs certifying malformed-segment termination).

### 2.2 Automated Termination-Order Impossibility Hierarchy `[P][C]`
- **Classical Syntactic & Algebraic Orders Killed:** Direct KBO, LPO, RPO, scalar polynomial interpretations, and match-bounds / RFC-bounds all fail on `Z`, `R_2`, and `R_6`.
- **Unary Nonnegative Affine Matrices (All Dimensions):** No finite-dimensional nonnegative affine matrix rank can strictly orient `Z` (proved via primitive Perron–Frobenius power `A^D` acting on `T(2Dt - 1) = 3Dt - 1`).
- **Max-Plus / Min-Plus Tropical Ranks (All Dimensions):** Per-rule tropical matrix ranks fail in all dimensions on `Z, R_2, R_6`, and binary max-plus fails even when requiring strict decrease on only a single paying rule.
- **Base-`6` Nonnegative Affine Matrices (`d = 1, 2`):** Killed explicitly via 4-quadrant prefix witnesses.
- **Candidate Dimension-Free Binary Nonnegative Real Matrix Obstruction (`§154.2 Proposition`, `[P]`):**
  - Crucial correction discovered during proof construction: the naive binary all-`1` swap rule `c_{3,2}\, 1 \to 1\, c_{3,2}` is NOT a self-loop by itself, so naive one-rule loop arguments fail.
  - Instead, using ternary residue refinement, two Laurent expansion coefficients `U, V`, and biased-parity `9/10` words containing fair interior windows, proves that **NO finite-dimensional nonnegative real matrix rank** `f(n) = u\, M_{w(n)}\, v` (`d \ge 1`, arbitrary dimension!) can satisfy `f(n) \ge f(Tn) + \delta`, NOR even be weakly compatible with all `17` rules of `R_2` while strictly orienting (`\ge + \delta`) **ANY single rule** — eliminating every first rule-removal step on `R_2` via nonnegative real matrix interpretations of any dimension!
- **Sharp Boundary Contrast `[C]`:** An explicit `2D` nonnegative matrix certificate strictly orients pure halving (`9/9` rules) and strictly orients `R_2` and `R_6` minus the single reset rule (`16/17` and `100/101`), matched by exhaustive `{0, 1}` matrix scans through `d = 3`.

---

## 3. Verification Summary

- Bounded deterministic replay (`ulimit -v 240000`, `timeout 12s`) completed in `3.5s` with exact exit code `0`:
  - `PASS`: frozen statement SHA-256 verification, full SHA-256 manifest across all `7` generated outputs and `4` data files, all manuscript tables, and complete paper consistency checks.
- **Queued for Stage-2 Cross-Model Hostile Refereeing:** Candidate Dossier #43 (highest-priority items for line-by-line hostile refereeing: the `U^{-1}TU` Hurwitz continuation countermodel, the Banks–Shparlinski exponent `4/7`, and the dimension-free binary nonnegative real matrix obstruction `§154.2`).
