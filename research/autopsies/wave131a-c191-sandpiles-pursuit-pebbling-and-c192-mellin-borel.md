# Wave 131A Autopsy — Continent 191 (Abelian Sandpile Critical Groups, Cops-and-Robbers Pursuit, & Graph Pebbling) & Continent 192 (Mellin–Perron Fluctuations, Flip-Weight Bias Dichotomy, & Borel-Plane Resurgence)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), while producing substantial permanent-theory results (Candidate Dossier #62, queued for cross-model Stage-2 refereeing).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 218–219`)

1. **Continent 191 (`Test 218` — Critical-Group Ranks, Sandpile Avalanches, & Pursuit-Evasion):**
   - **Kill (`[P][C]`):** Editing `r` sites up to `N` changes `\le 2r` edges, altering each reduced Laplacian by rank `\le 1` per edge over every field, `\log \tau` by `\le \log N`, and ordinary cop number by at most `O(\log(2N) + r)` (guarding the edited endpoints while running the moving-team strategy). The high swap (`h = (4^j - 1)/3, z = (4h - 1)/3`) adds no new simple edge at all and turns a doubling edge into the `h \to 2h \to h` cycle.
2. **Continent 192 (`Test 219` — Mellin–Perron Poles & Borel Exponential Types):**
   - **Kill (`[P][C]`):** Under the `O(1 + \log X)`-edit escape ray from `101` (`d \in \{1, 7\}`), every bounded `k`-step observable changes in sum by `O_k(1 + \log X)`, leaving a Dirichlet difference holomorphic on `\Re s > 0`. Rational-length and first-passage slope theories are completely independent of `d` and hold verbatim on cycling controls (`3x-1, 3x+5, 5x+1`).

---

## 2. Permanent Theory Banked (Candidate Dossier #62)

### Part I — Continent 191: Abelian Sandpiles, Pursuit-Evasion, & Graph Pebbling

- **Critical Groups `K(G)`, Logarithmic `D_N^+` Presentation, & Directed Modular `2`-Rank (`[P][C]`):**
  - Proves exact interval-overlap presentation `K \simeq \operatorname{coker}(\delta_{ij} + (\min(b_i, b_j) - \max(a_i, a_j))_+)` (`K(D_{2m+1}) = K(D_{2m})`), and constructs an exact **`2L \times 2L` logarithmic presentation of `\mathbb{Z} \oplus K(D_N^+)`** (`L = \lfloor \log_2 N \rfloor`, `\le 2L - 2` generators, fixed-modulus rank in `O(L^4)` bit-polynomial time; e.g. `r_2(D_{2^{34}}) = 8`, `r_2(D_{2^{51}}) = 10`, `r_2(D_{2^{72}}) = 4`).
  - **Directed Eulerian Modular Jacobian (`[P][C]`):** For `p \ge 5, p \nmid qd`, proves **exact `2`-rank `r_2(K^{\mathrm{dir}}(S_p)) = (p - 1)/\operatorname{ord}_p(q)`** (so cyclicity requires `q` primitive mod `p`), exact `4`-rank via orbit-incidence nullity, exact defining-prime test via upper-triangular polynomial matrix `M`, and unified `H = \langle 2, q \rangle`-coset determinant factorization linking `p |K^{\mathrm{dir}}|` (`t = 2`) with C174's Bowen–Franks determinant (`t = 1`). Complete Smith normal form census certified across `N \le 64` and `5 \le p \le 101`, plus sharp minimum recurrent mass `m - n + 1` and worst toppling bounds `O(n \log n)` peak / `O(n^2 \log n)` total.
- **Cops-and-Robbers Pursuit-Evasion (`Theorems 191.1–191.2`, `[P][C]`):**
  - **Theorem 191.1 (Exact Dyadic Cop Number):** **`c(D_N^+) = 2` for every `N \ge 6`** (`1` for `N \le 5`), with an explicit `O(\log N)`-round capture strategy.
  - **Theorem 191.2 (Polylogarithmic Fusion Pursuit & Modular Bounds):** Proves **`2 \le c(G_N^+) \ll \log(2N)`** for all 4 integer fusions (`N \ge 30`, ruling out `N^\epsilon` growth via simultaneous log-scale forecast tracking; lazy bounds `O(\sqrt{N\log(2N)})` for integers, `O(\sqrt N \log(2N))` for `CF1`). For modular graphs `S_p`, proves **`4 \le c(S_p) \ll_q p^{1 - (\log_q 2)/5} \log^5 p`** and `c_L(S_p) \ll_q p/\log p` (two-valuation expansion + `51/55`-vertex rational evasion certificate).
- **Graph Pebbling & Exact Spiral Exponent (`§191.3`, `[P]`):**
  - **Exact Spiral Law:** **`\operatorname{diam}(D_N^+) = 3\log_2 N + O(1)`** and **`\pi(D_N^+) = \Theta(N^3)`** (pebbling exponent **exactly `3`**!). Proves optimal pebbling linear density **`\pi^*(D_N^+) = \delta N + O(\log^2(2N))`** (`1/32 \le \delta \le 4/7`) with bounded-stack integer optimization formula.
  - Proves fusion lower exponents `\log_2 \pi(G_N^+) \ge (7/3)L` (tripling), `(13/7)L` (`5+`), `(8/7)L` (`CF1`) — **all 5 families eventually fail Class-0** — and modular radix routing bounds `\log_3((p+1)/2) \le d_{\max}(S_p) \le 2\lceil\log_2 p\rceil + 1` and **`p \le \pi(S_p) = O(p^2)`**.

### Part II — Continent 192: Mellin–Perron Fluctuations, Flip-Weight Bias, & Borel Resurgence

- **Exact AFS Rational-Length Fluctuations & Mellin Poles (`[P][C]`):**
  - Certifies both AFS threshold constants to **28 decimal places**: `C_3 = 1.6222705028847673159569509828\ldots` and `C_5 = 1.2832560531219809208904351838\ldots`, proving `L_{q/2}(X) = X\log_b X + X\Psi_q(\log_b X) + O(\log(2X))` with exact piecewise-concave `\Psi_q` and every nonzero Fourier mode `\widehat\Psi_q(k) = e^{-2\pi ikc}\frac{\lambda}{2\pi ik(\lambda+2\pi ik)}` surviving.
  - Proves fixed-horizon integer stopping/record sums have only a real simple pole (bounded periodic remainder, no complex poles), whereas **`CF1` exhibits exact leading log-periodic oscillations** (as do `CF1` edge counts in `[11/6, 2]` and `D_N^+` root-transmission sums with exact Mellin transform `(2/(s-1) + \mathcal{E}(s))/(1 - 2^{-s} - 2 \cdot 4^{-s})`).
- **Flip-Weight Bias Dichotomy (`[P][C]`):**
  - **`CF1` (Refutes common `\rho < 2` bound!):** Proves exact `D_{2^m+1} = -2^{m+1}`, superpolynomial normalized decay `|D_n| \ll_A 2^n(1+n)^{-A}`, **YET `\limsup n^{-1}\log_2|D_n| = 1`** (full exponential rate `2`!), plus two-sided quadratic-log fluctuation bounds `2^{-\beta(\log_2 n)^2}` (`\beta < 1/4`) vs. `2^{-(3/4)(\log_2 M)^2 - O(\log M)}` along dyadic windows!
  - **All 4 Integer Maps:** Via a self-contained **Two-Clock Cancellation Lemma**, proves stretched-exponential normalized decay **`|2w_k - 2^k| \le C 2^k \exp(-c (\log(2+k))^{3/2})`**.
- **Fractional-Order First-Passage Obstruction & Borel-Plane Geometry (`[P][C][R]`):**
  - **Obstruction to Uniform Gevrey-1 Expansion (`[P][R: Baker–Wüstholz]`):** Proves via lower convergent denominators that **no** bounded left-continuous `B(u_n)` achieves `Q_n = KS(u_n) + B(u_n)/n + o(n^{-3/2})` for actual first-passage counts `c_n` (refuting the naive uniform Gevrey-1 ansatz; by contrast, the free log-binomial saddle IS Gevrey-1 with exact Stokes rays at `\pm 2\pi i \min(a, b)`!).
  - **Pólya Conjugate Diagrams & Arithmetic Inner Disk Test (`[P][R: Dossier #19]`):** Proves `\mathcal{B}[T_q](\zeta)` has **exact circular conjugate diagram `K_T = \{|z| \le R^{-1}\}`** (`h_T(\theta) \equiv R^{-1}`), and proves via nonzero integer Hankel determinants + conformal capacity `(H1)` an unconditional arithmetic lower bound on `h_B(\theta)` for `\mathcal{B}[B_q]`: for `q = 5`, `K_B` contains a **strictly positive-radius disk about `0`**, and for `q = 3`, `h_B(\theta) > -2/3` in every direction.
  - **Multiplicative Peak Complex Mellin Poles (`[P]`):** Proves genuine complex Mellin poles accumulating in real part at `1` for the fair multiplicative peak `W`, precluding any power-saving remainder after the linear `s \log s + c_1 s` terms.

---

## 3. Reproducibility & Verification Summary

- Verified under `(ulimit -v 240000 && timeout 12s ...)` in **7.71 seconds** (`42,240 KiB` peak RSS; offline replay `7.84s`) with zero repository/Lean modifications: frozen `Collatz/Statement.lean` SHA-256 verified, full `SHA256SUMS` manifest matched, and all `10` reproduced certificate tables + full manuscript matched byte-for-byte.
