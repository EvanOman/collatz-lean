# Wave 135B Autopsy: Continent 205 (Commutative Algebra of Collatz Graphs: `I(G)`, `J_G`, & Toric `k[G]`) & Continent 206 (Transcendence, Toeplitz Valuation CFs, Hankel Nonsingularity, & `2`-Adic Liouville Jumps)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 234–235`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #70 banked** with full executable verification (`PASS`, `4.23 s`, `32,844 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the full control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, two-edit cycles, high swap above `2^{71}`, and `O(1 + \log X)` sparse escape from `101`):

- **Commutative-Algebra Graph Engine (`Continent 205`, `Test 234`, `[P][C]`):**
  - Undirected shadows erase direction and legality; every single edge edit changes induced matching `m`, monomial edge-ideal regularity `r`, independence `\alpha`, and binomial Krull dimension `\dim S/J_G` by at most `1`, and at fixed bidegree `(i, j)` even `n^{-(j-1)}`-normalized Hochster Betti ranks are insensitive to `o(n)` edits.
  - Toric non-normality holes already grow exponentially (`2^{\Omega(N)}`) inside the common base doubling subgraph `D_N^+` (even after `o(N)` edits), `3+` and `3-` share identical asymptotic densities, and unit-offset scaling conjugates every modular shadow `J_p` at fixed multiplier `q` up to relabeling.
- **Transcendence / Irrationality-Exponent Engine (`Continent 206`, `Test 235`, `[P][C]`):**
  - The valuation continued fraction `c` lists odd starts in spatial order (`a_k = v_2(q(2k-1)+d)`): transcendence, exact `\mu(c) = 2`, Khinchin mean `K`, and Lévy rate `L` hold identically across `3+, 3-, 3d5, 5+` AND survive `O(\log X)` sparse adversaries (including the two-edit, high-swap, and sparse-escape controls).
  - Similarly, `O(m 3^{m/2})` altered tokens leave both normality and exact `\mu = 16` / `\mu = \infty` repetition exponents intact, and `2`-adic Liouville jumps/preservations live on the full Cantor space `\mathbb{Z}_2` without witnessing any exceptional positive-integer orbit.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #70)

### Continent 205 — Commutative Algebra of Collatz Graphs (`I(G)`, `J_G`, & `k[G]`) (`Test 234`, `[P][C][R]`)

1. **Complete All-Order Edge-Ideal Classification, Betti Tables, & First-Order Densities (`§205.1`):**
   - Classifies **all positive orders** (over every field `k`) where `I(G)` is unmixed, Cohen–Macaulay, nonpure shellable/vertex-decomposable, or `2`-linear across all six fusion families:
     - `2`-linear **iff `N \le 5`** across all six families (permanent induced `2K_2` on `\{1,2,5,6\}` from `N = 6`).
     - Unmixedness coincides with Cohen–Macaulayness **except at `(3+, 8)`** (pure with `a = 3`, `h = (1, 5, 3, -1)`, yet quotient depth `2`).
     - **Nonpure shellability/VD repeatedly returns after first failure** (`D^+/3-`: `1–5, 7–9, 11–13`; `3+`: `1–7, 9, 11, 13, 15–16`; `3d5`: `1–9, 11–12, 14`; `5+`: `1–9, 11–17, 19–21`; `CF1`: `1–5, 8`) before permanent link obstructions take over (`M = 14, 24, 24, 26, 24`).
   - Certifies complete characteristic-independent Hochster Betti tables and Hilbert numerators for all `1 \le N \le 12` and admissible primes `p \le 11` (all integer pivots `\pm 1`).
   - Proves sharp **`c n + O(n/\log n)`** first-order laws for `(m, r, a)` across all integer fusions (`3+` and `3-` coincide), `D^+`, prime shadows `J_p`, and Lipschitz dyadic-phase profiles `c(N/H)` for `CF1`, via explicit convergent finite quadratures `Q_k` with certified enclosures (`c_m \le c_r \le (1 + c_m)/3 < 1/2`; `1/4 \le c_m(J_p) \le 2/7`).

2. **Binomial Edge Ideals `J_G`: Closedness, Universal Dimension `n + 1`, & Prime Regularity (`§205.2`):**
   - Classifies **all closed orders** (existence of a quadratic Gröbner basis): `D^+, 3+, 3-, 3d5, 5+, \mathrm{CF1}` are closed up to `5, 7, 5, 4, 5, 5` respectively; modular shadows `J_p` are closed **iff `(q, p) = (5, 3), (5, 7)`** (explicit claw `1; \{2, 1/2, 1/q\}` for all large primes).
   - Proves **exact universal Krull dimension `\dim S/J_G = n + 1`** across **every** fusion and **every** admissible prime shadow `J_p` (via three-moment cut rigidity for `p > 19` + exhaustive masks `p \le 19`), with explicit linear gap `(\dim S/J_G - 2\alpha)/n \ge 1/(10q)` on integer fusions (`\ge 1/40` on `CF1`, strictly nonconstant phase profile).
   - Proves sharp prime bipartization & independence-deficit orders:
     $$b(J_p) = \Theta(p/\log p), \qquad p - 2\alpha(J_p) = \Theta(p/\log p),$$
     proves maximum induced linear forest size **`2p/3 + O(p/\log p)`** on `J_p` (hence **`2p/3 - O(p/\log p) \le \operatorname{reg}(S/J_{J_p}) \le p - 1`**), and proves single induced path **`\Omega(p/\log p) \le \ell(J_p) \le 2p/3 + O(1)`**.

3. **Ohsugi–Hibi Toric Edge Subrings `k[G]`: Exact Normality Atlas & Exponential Normalization Defects (`§205.3`):**
   - Determines the **exact first loss of toric normality** across all six path families (`D^+: 20`, `3+: 14`, `3-: 13`, `3d5: 14`, `5+: 13`, `CF1: 13`) AND **classifies all normal admissible primes**:
     - `q = 3`: normal **iff `p \in \{5, 7, 11, 13\}`** (permanent failure from **`p = 17`**);
     - `q = 5`: normal **iff `p \in \{3, 7, 11\}`** (permanent failure from **`p = 13`**),
     certified for all unbounded primes via three explicit rational triangles per multiplier!
   - Proves **exponential `2^{\Omega(N)}`** minimal module-generator lower bounds for the normalization of every path family (pentagon packing, surviving `o(N)` edits) and **superpolynomial `2^{\Omega(p/(\log p)^2)}`** lower bounds on `J_p` (`\Omega(p/(\log p)^2) \le r_{\max} \le O(p/\log p)`).
   - Computes exact minimal binomial generating sets of `k[G]` (without degree guesses, via induced cycles in the bipartite double cover) through `N \le 12` and `p \le 11`, including the explicit degree-`6` generator for `(3d5, 12)`.

---

### Continent 206 — Transcendence, Valuation CFs, Hankel Nonsingularity, & `2`-Adic Liouville Jumps (`Test 235`, `[P][C][R]`)

1. **Shifted Toeplitz Valuation CFs: Transcendence, `\mu = 2`, & Sharp `\pm 1/2` Fluctuations (`§206.1`):**
   - For all four integer rules (`a_k = v_2(q(2k-1)+d) = 1 + v_2(k - h)`, `c = [0; a_1, a_2, \ldots]`), proves `c` is square-free yet has `w = 3/2` pure prefix repetitions, establishing via Adamczewski–Bugeaud that **all four `c` are transcendental with exact irrationality exponent `\mu(c) = 2`** and exact refined approximation law
     $$\liminf_{r\to\infty}(\log\log r)\, r\|rc\| = \log 2.$$
   - Proves all four share the **identical geometric mean** `K = \prod_{j\ge 1} j^{2^{-j}} \in (1.661687949633594121, \ldots)` (vs. classical Khinchin `K_0 \in (2.685452001065306445, \ldots)`) and **identical Lévy rate** `L \in (0.765579181077038055, \ldots)`, proves **`|E_N - D_N| \le 38` for EVERY `N \ge 1`**, and proves both `E_N/\log\log N` and `D_N/\log\log N` have exact **`\limsup = +1/2` and `\liminf = -1/2`**.
   - Proves `O(\log X)` sparse adversaries preserve transcendence, `\mu = 2`, `K`, and `L`.

2. **Borel-Normal Repeated Horizons & Dyadic-Period Bound (`§206.2`):**
   - Proves for the repeated parity-horizon constant `\alpha_{\mathrm{rep}}` (`R_m = 2^{3m}`) the **exact irrationality exponent `\mu(\alpha_{\mathrm{rep}}) = 16`** (not Liouville!), while `\alpha_{\mathrm{Liouv}} = \xi((2^{m^2})_m)` is simultaneously base-`2` normal and Liouville across every rule (with both theorems surviving `O(m 3^{m/2})` planted bad-orbit edits!).
   - Proves for unrepeated `\alpha_{\mathrm{hor}}` the sharp dyadic-period approximation bound `-\log_2|\alpha_{\mathrm{hor}} - a/b| \le (1 + o(1))(u + \operatorname{ord}_{b_0}(2))` (leaving ordinary `\mu(\alpha_{\mathrm{hor}})` open).

3. **Universal Hankel Nonsingularity & Mahler Transcendence (`§206.3`):**
   - Proves by simultaneous rank-one induction (`0 < s_r(n) \le 1, s_r(n) \ne s_r(n-1)`) that **every Hankel matrix `H_r(n) = (1 + v_2(q(i+j)+r))_{0\le i,j<n}` is nonsingular over `\mathbb{Q}` for ALL odd `q > 0` and ALL `r \ge 1`**!
   - Deduces via Bugeaud–Han–Wen–Yao that **every valuation series `\sum_{j\ge 0} h_r(j) b^{-j-1}` (`b \ge 2`) is transcendental with `\mu = 2`** and has the unit circle as natural boundary.
   - Contrasts rational integer first-descent series `\Gamma_L(1/2)` with `CF1`, where already **`\Gamma_1(1/b)` (`b \ge 2`) is transcendental with `\mu = 2`** and natural boundary `|z| = 1`, and proves non-rationality of the `3+` inverse-tree generating function `A_k` (radius `3/4`).

4. **`2`-Adic Rational Height & Universal / Reverse Liouville Jumps (`§206.4`):**
   - Proves simultaneous `\mu_2(x) = \mu_2(\Phi(x)) = \infty` on `y = \sum 2^{2^{j^2}}` across all five rules.
   - **Universal Liouville-to-Finite Jump:** Constructs ONE computable `y \in \mathbb{Z}_2` with `\mu_2(y) = \infty` such that **all five inverses `\Psi(y)` (`3+, 3-, 3d5, 5+, \mathrm{CF1}`) are irrational with `\mu_2(\Psi(y)) \le 128`**, using a mod-`2` Thue–Morse quadratic Padé-contact obstruction (`\operatorname{ord}_Z(DC - A) \le 2r + 16`)!
   - **Reverse Jump in `CF1`:** Constructs a computable `CF1` address `x` with `\mu_2(x) = \infty` whose parity image `\Phi(x)` is **irrational with `\mu_2(\Phi(x)) \le 128`** (leaving the integer forward Liouville-to-finite jump open).

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all `11` transcripts and assembled manuscript (`PASS`) in `4.23 s` (`32,844 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #70 queued for cross-model Stage-2 refereeing; both commutative-algebra graph and transcendence/exponent proof engines permanently retired (`Tests 234–235`).
