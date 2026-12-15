# Wave 118A Autopsy: `q`-Adic Independent-Offset Operator `U_p` (Continent 137) & Bijective Collatz / Prime-Swapping `\mathrm{RCWA}(\mathbb{Z})` Permutations (Continent 138)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #35 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 137 (`Test 164`):** `q`-adic independent-offset Markov operator `(U_p f)(x) = \sum_{g\ge 1} p(1-p)^{g-1} f(qx + 2^{-g})` (`q \in \{3, 5\}`) — separation from cumulative-gap Syracuse, exact complex disk spectra on `L^a`, `H^s`, and `C^\gamma` with interior eigenvalues, finite-matrix spectral radius enclosures `\rho`, primitive Fourier-maximum polynomial floor, non-Archimedean `\mathbb{C}_q` Tate-algebra `(z; q)_\infty` Fredholm determinant & Appell eigenpolynomials, and continuous-space `\sigma(U)` on `C(\mathbb{Z}_q, \mathbb{C}_q)`.
- **Continent 138 (`Test 165`):** Bijective Collatz (`f(2k)=3k, f(4k+1)=3k+1, f(4k+3)=3k+2`) and minimal prime-swapping `\mathrm{RCWA}(\mathbb{Z})` permutations — bilateral full-shift conjugacy on `\mathbb{Z}_P \times \mathbb{Z}_Q`, resolution of the bidirectional positive-drift paradox via directed KL divergences, exact finite-level Markov matrices, effective fixed-circuit finiteness, universal affine embedding of `f` inside every index-`0` normalized `(2, 3)` swap, and `10^6`-start / `2,136`-table exact censuses.

---

## 1. Continent 137 — Spectral Theory of the `q`-Adic Independent-Offset Operator `U_p`

### Verified Theorems & Certified Computations
1. **Separation from Cumulative Syracuse & Exact Finite-Matrix Spectral Radii (`Theorem 137.1`, `§1–4`, `[P][C]`):**
   - Separates `Y_n = \sum q^j 2^{-G_{j+1}}` from Tao's cumulative-gap Syracuse already mod `9` (`8/21` vs. `16/63` at residue `2`) and mod `25` (`10112/1048575` vs. `70592/1048575`).
   - Exact Haar norms `\|U^n\|_{L^a} = \|T^n\|_{L^a/\mathbb{C}} = N_{n,a}` (including exact `\|T^n\|_2^2 = B_n`, with nonzero rows attaining supremum `B_n` even though `B_n - 1` sits in row `0`).
   - **`Theorem 137.1`:** `\rho_a = \inf N_{n,a}^{1/n} \ge 1` is computable to arbitrary relative precision via finite rational carry matrices `K_L` (`\rho = \sup_L \sqrt{r(K_L)}`, two-sided bracket `(8)`). **Fast-kills** `\rho = 1` at fairness via the exact two-letter coincidence `(1, 3) = (3, 2) = 7/8`, forcing `\rho^4 \ge 265/256 > 1` (`1.036971 \le \rho < 1.042161` at `q=3, p=1/2`; `1.292317 \le \rho < 1.294842` at `q=5, p=1/2`).
2. **Complete Complex Disk Spectra & Interior Eigenvalues (`Theorem 137.2`, `§5`, `[P]`):**
   - Modulo constants, `\sigma(T)` is the closed disk `\overline{\mathbb{D}}_{q^{-\gamma}}` on `C^\gamma`, `\overline{\mathbb{D}}_{q^{-s}\rho}` on `H^s` for **every real `s`** (Sobolev spectral gap iff `s > \log_q \rho > 0` at fairness!), and `\overline{\mathbb{D}}_{\rho_a}` on `L^a`.
   - **Fast-kills** quasinilpotence despite finite character termination: **every** strictly interior point of each disk is a nonconstant eigenvalue (constructed via dyadic rays and record-index chains).
3. **Primitive Fourier Maxima (`§6`, `[P][C]`):**
   - `M_n = \max_{q \nmid r} \prod_{k=1}^n |\psi(r/q^k)| \to 0` for all `p \in (0, 1)`, yet at `p = 1/2` satisfies the polynomial floor **`M_n \ge c_q n^{-5 \log_q 2}`** (**fast-killing** superpolynomial, stretched-exponential, & exponential decay!).
   - Certified exhaustive scans through `3^{16}` (`14.35M` pairs) and `5^{11}` (`19.53M` pairs) find unique maximizers `\pm 64` at both largest depths.
4. **Non-Archimedean `\mathbb{C}_q` Spectrum, Fredholm Determinant, & Appell Eigenpolynomials (`Theorems 137.3–137.4`, `§7–9`, `[P][C]`):**
   - Over `\mathbb{C}_q`, the literal fair series diverges even on `1` (converges iff `|h|_q < 1`). For convergent laws on `A_r` (`r \ge 1`) and for the rational analytic regularization `b_j = 1/(2^{j+1}-1)` on `A_r` (`r > 1`), `U` is completely continuous with `\sigma(U) = \{0\} \cup \{q^j : j \ge 0\}` and exact Serre Fredholm determinant `\det(1 - zU) = (z; q)_\infty`, with explicit Appell eigenpolynomials `P_{k,p}`, closed-form moments `m_1, \dots, m_8`, and exact regularized valuation `v_3(m_k) = -1 - v_3(k+1)` (`k` odd) / `-1` (`k \ge 2` even).
   - **`Theorem 137.4`:** On `C(\mathbb{Z}_q, \mathbb{C}_q)` (`|h|_q < 1`), `U` is non-compact with `\sigma(U) = \{1\} \cup \{\lambda : |\lambda|_q < 1\}` (every spectral value an eigenvalue).

---

## 2. Continent 138 — Bijective Collatz & Minimal Prime-Swapping `\mathrm{RCWA}(\mathbb{Z})` Permutations

### Verified Theorems & Certified Computations
1. **Classification, Bilateral Full-Shift Conjugacy, & Exact Bidirectional KL Drift (`Theorem 138.1`, `§10–11`, `[P]`):**
   - Minimal `(P, Q)` prime swaps correspond to full `P`-ary leaf trees with `Q` leaves (`Q \equiv 1 \bmod (P-1)`, giving `2, 14, 3` trees for `(2, 3), (2, 5), (3, 5)` and `12` normalized `(2, 3)` maps).
   - On `Z = \mathbb{Z}_P \times \mathbb{Z}_Q`, every minimal swap is a homeomorphism topologically conjugate to the **full bilateral `Q`-shift**. Product Haar is mutually singular to every invariant probability, placing distinct Bernoulli laws `\alpha_i = 1/m_i` on future symbols and `\beta_i = 1/Q` on past symbols.
   - **Exact Bidirectional Positive-Drift Law `(18)`:** For every normalized swap fixing `0`,
     $$\Delta_k(F) = k\, D(\alpha \| \beta) > 0, \qquad \Delta_k(F^{-1}) = k\, D(\beta \| \alpha) > 0$$
     (for `f`: `\frac{k}{2}\log(9/8)` forward and `\frac{k}{3}\log(32/27)` backward), completely resolving the bidirectional positive-drift paradox.
2. **Finite-Level Markov Stationarity, Rational Periodic Points, & Fixed-Circuit Finiteness (`Theorems 138.2–138.3`, `§12–14`, `[P][C][R]`):**
   - Exact finite-level transition matrices mod `P^a Q^b` become stationary in `a + b` steps; proves at most `C X^{1-\delta}` starts in `[1, X]` belong to cycles wholly contained in `[0, X]`.
   - Exact rational cycle formula `(21)–(22)` (`Q^S` rational fixed points of `F^S`, converging to backward stationary law `\beta`).
   - **`Theorem 138.3`** (`[R: Bugeaud–Mignotte–Siksek Thm 9.4]`): Effective finiteness of all positive integer cycles of `f` with a fixed number `m` of strict local minima (and for general tables with fixed cyclic branch-run count).
3. **Crossing-Index Escape & Universal Affine Embedding (`Theorem 138.4`, `§15`, `[P][C]`):**
   - Nonzero crossing index `J = \sum b_i \ne 0` forces at least `|J|` infinite integer orbits (e.g., `f(x) + 1` sends `-1 \mapsto 0` from `-\infty` to `+\infty`); every swap has infinite order on `\mathbb{Z}`.
   - **`Theorem 138.4` (Universal Embedding):** Every orientation-preserving index-`0` minimal `(2, 3)` swap (all `12` normalized maps collapse to `3` centered forms `d \in \{1, 5, -7\}`) contains an **exact bilateral affine copy of `f`**: `F^j(|d| n - t) = |d| f^j(n) - t` (`\forall j \in \mathbb{Z}`), coupling their escape/boundedness problems directly.
   - Explains sharp loss of Syracuse/Mazur tools under invertibility (predecessor count is identically `1`, and `Q`-residue density has `L^2` norm `(9/8)^k` at TV `\to 1` from uniform).
4. **Exact Orbit & Twin Censuses (`§16`, `[C]`):**
   - Across `1 \le n \le 10^6` up to period `600`, `f` has exactly `4` cycles (`1`, `2`, `4`, `44`; `20` periodic starts).
   - **`n = 8`:** All `200,001` vertices at `-100,000 \le t \le 100,000` are distinct (ruling out period `\le 200,000`; `8` is the minimum on the segment; heights reach `8,817` bits forward and `8,066` bits backward).
   - Scanned `2,136` prime-swap twin tables across `(2, 3), (3, 5), (2, 5)` (`9,222` cycles independently replayed).

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 164–165`):**
  1. Finite character termination makes `U_p` quasinilpotent (`[P]` rejected: full closed disks with every interior point an eigenvalue).
  2. Fair `U_{1/2}` shares cumulative Syracuse's `\rho = 1` or superpolynomial Fourier decay (`[P][C]` rejected: `\rho \in [1.036971, 1.042161]` and `M_n \ge c_q n^{-5 \log_q 2}`).
  3. Literal fair `U_{1/2}` is trace-class over `\mathbb{C}_3` (`[P]` rejected: series diverges even on `1`; requires `|h|_q < 1` or analytic regularization on `r > 1`).
  4. Bidirectional positive KL drift decides a single integer orbit (`[P]` rejected via `O(\log X)`-transposition permutations preserving `(18)` and all fixed-horizon laws with either escape or infinite cycles).
- **Remaining Open Gaps:**
  1. Fate of `n = 8` under `f` beyond `|t| \le 10^5` and existence of a two-ended positive infinite orbit (or complete cycle finiteness) for normalized minimal prime swaps.
  2. Sharp polynomial exponent of `M_n` and exact `p`-phase boundary for `\rho(p) = 1`.
