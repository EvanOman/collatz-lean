# Wave 110B: Floor-Parity Real Half-Line Dynamics & Macroscopic Shift Synchronization / Equal-Run Scaling (Continents 107–108)

> **Status:** Unformalized research manuscript (`[P]` proof, `[C]` exact integer/rational/radical verification, `[R]` attributed external result, `[H]` open/unproven). `Collatz.Conjecture` (`Collatz/Statement.lean`, SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Queued as **Candidate Dossier #20** for independent Stage-2 adversarial refereeing.

---

## Executive Summary

Wave 110B attacks two maximally orthogonal fronts:

1. **Continent 107 (`Test 134` — Exact Real-Line Floor-Parity Dynamics `T_{\mathbb{R}, d}` on `[0, \infty)`):**
   - **Zero extra attracting cycles & complete invariant-probability classification (`[P][R]`):** Writing `x = n + f` (`0 \le f < 1`), fractional transport `f_t = A_t(f_0 - \sum_{i < t} c_i / A_{i+1})` proves that for **every** positive odd offset `d > 0` (even varying positive odd offsets), any periodic orbit satisfies `A_S < 1 \implies f_0 = 0`: **zero non-integer cycles exist** (unit case = Konstadinidis), every invariant probability on `[0, \infty)` is a convex combination of integer cycle measures and `\delta_0`, and every positive integer cycle `C` has exact basin `B(C) = \bigcup_{j \ge 0} T_{\mathbb{R}, d}^{-j}(\bigcup_{n \in C} [n, n + 1/M(n)))` (`M(n) = \max_{t \ge 0} A_t(n)`). By contrast, `d = -1` admits infinitely many repelling non-integer cycles (`x_j = 1 + 2^j/(3^j - 2^{j+1})` for `j \ge 5`; exact necklace census `S \le 27` finds `262` non-integer cycles for `-1` vs. `0` for `+1, +5`), nonatomic ergodic measures, and an explicit symbolic parametrization `(3)` of **all** ergodic probabilities.
   - **Weighted Increasing Full-Image Graph & Zero-or-Infinite Measure Dichotomy (`[P][C]`):** Replaces the false unit-cell Markov partition (`1 \to 3 \to 6` impossible) with an exact strictly-increasing weighted full-image graph `P` whose infinite rays biject with unbounded real orbits (`[0, \infty)`). Proves the exact escape mass `e_n = \lim_{B \to \infty}\lim_{k \to \infty}\lim_{j \to \infty} (P^k P_B^j \mathbf{1})(n)` satisfies `e = Pe`, yielding **`\operatorname{Leb}(E_{\mathbb{R}}) \in \{0, +\infty\}`** (with `\limsup_n e_n = 1` in the `+\infty` case, and `E_{\mathbb{R}}` nowhere dense whenever all positive integers are eventually cyclic). Notes Mahler's `Z`-problem sits inside `E_{\mathbb{R}}` (`\dim_H = 0`). Certifies via a finite rational interval tree (`18,031` full labels, max label `1,670,784,503,940,344,907,440`) that **every real `x \in [1, 8193)` converges to `{1, 2}`**.
   - **Sharp Real-Lift Barrier Theorem (`§107.5`, `[P][C]`):** Over bounded positive floor-dependent offsets `d(n) \equiv 1 \bmod 6` (periodic outside a finite trap) with **every positive integer reaching `1`**, `\sup \dim_H(E_{\mathbb{R}}) = 1` (explicit CRT register witness `(k, a, b, P) = (10, 6, 12, 53)`, `B = 40704`, finite trap `44,097` states, certified `\dim_H(E_{\mathbb{R}}) > 9/10`). **FAST-KILLS** inferring small real escape sets from integer termination + bounded positive offsets alone. Existence, dimension, and measure of `E_{\mathbb{R}}` for constant `+1` remain `[H]`.

2. **Continent 108 (`Test 135` — Consecutive Equal Stopping Times & Macroscopic Shift Coalescence):**
   - **Two-Sided Disagreement Theorem `(17)` (`[P][R]`):** For both signs `d = \pm 1` (`F = \{1\}` for `+1`; known cycles `1, 5, 17` for `-1`), `L = \log_2 X`, `r = \lfloor 10^{-8} L \rfloor`, and `1 \le h \le X^{c_0}`:
     $$D(X; h) = X^{-1}\#\{n \le X : \tau(n) \ne \tau(n+h)\} \asymp \frac{A_r(h)}{\sqrt{L}}, \qquad A_r(h) = 2^{-r}\sum_{n=0}^{2^r-1} |K_r(n+h) - K_r(n)|.$$
     In particular, every fixed nonzero shift `h` and every fixed `k`-tuple has extended-time disagreement **`\Theta_h((\log X)^{-1/2})`** (and finite-only agreement density `p = \delta(\{\tau < \infty\})`, avoiding circular assumption `p = 1`). Relies on `[R]` Leen/Petojević–Tamura (`arXiv:2611.39424`), Dossiers #7/#12, and the high-precision marginal transport input `C1355`.
   - **Exact Arcsine Typical-Shift Law `(18)` (`[P][R]`):** For typical `h \in [H, 2H)` (`R = \log_2 H`, `\mu = 1 - \frac{1}{2}\log_2 3`), the binary Haar balanced-merger clock `B_h` obeys in probability over `h`:
     $$\Pr_{\mathrm{Haar}}(B_h > \lfloor s R \rfloor) \longrightarrow \begin{cases} 1 & s \le 1/\mu, \\ \frac{2}{\pi}\arcsin\sqrt{1/(\mu s)} & s > 1/\mu, \end{cases}$$
     proved via an adaptation of Dossier #12 Theorem 91.2 showing the empirical mismatch clock runs at speed `1/2` away from level `0`.
   - **No-Jump / Non-Vanishing Power-Shift Merger Theorem `(20)` (`[P][R]`):** **REFUTES** any universal `1 \to 0` phase jump inside the power-shift regime `h = X^\alpha` (`0 < \alpha < 1`)! For **every** fixed `0 < \alpha < 1`,
     $$\inf_{1 \le h \le X^\alpha} \Pr_X\big(B_h < \tau(n) = \tau(n+h) < \infty\big) \ge c_\alpha > 0$$
     (proved using two independent auxiliary comparison trajectories `Z_\pm = \lfloor a_\pm U \rfloor` so marginal transport is applied to only one actual arm at a time, respecting Dossier #12 Theorem 91.1), while simultaneously `D(X; \lfloor X^\alpha \rfloor) \gg_\alpha 1` on a density-`1` set of integer cutoffs `X`.
   - **Maximal Equal-Run Bounds `(21)` & `2^{24}` Exact Census (`[P][R][C]`):** Proves `\exp(c L^{1/8}) \le R_{\mathrm{fin}}(X) \ll X/L` (lower bound via Weaver rStation 124 Theorem 1; upper bound via Dirichlet approximation to `\log_2 3`) and `R_{\mathrm{eq}}(X) \ll X/q_X = o(X)` (`q_X` = largest continued-fraction denominator of `\log_2 3` at most `L/100`), refuting any `O(\log X)` ceiling. Exact `2^{24}` census: longest equal run is **`77`** at `13,019,668` (`\tau = 138`) for `+1` and **`90`** at `13,567,910` (`\tau = 114`) for `-1`; horizon-`24` exact maximum balanced block size is **`25`** for both signs (`6,966,495` balanced adjacent residues each); exact population correlations for `h = 2^j` (`j = 0..18`) range from `0.408452` (`j = 0`) down to `0.146477` (`j = 12`) and rebound to `0.189614` (`j = 18`) for `+1`.

---

## 1. Continent 107: Exact Certificates & Real-Lift Structure

- **Exact primitive necklace census (`S \le 27`, `[C]`):** `d = +1`: `2` cycles (`0, 1`), `0` non-integer; `d = -1`: `266` cycles (`262` non-integer, first at `(6, 5)` with minimum `211/179`; integer minima `1, 5, 17`); `d = +5`: `7` cycles (`0` non-integer; integer minima `1, 5, 19, 23, 187, 347`).
- **Continuous interval coverage (`[C]`):** `real.py 8192` closes `18,031` full labels (degrees `0..7` counts `4947, 8617, 3817, 546, 89, 13, 1, 1`; longest row `437` steps), proving `[1, 8193) \subset B(\{1, 2\})` by descending induction with zero sampling mesh.
- **High-dimension real escape with global integer convergence (`[P][C]`):** Using `(k, a, b, P) = (10, 6, 12, 53)`, `B = 40704`, trap `44,097` states (max `61,058`), exact contraction sum `30,421,811,200 / 31,381,059,609` and integer-rounded `\sum p_i^{9/10} \ge 1.170802 > 1` certify `\dim_H(E_{\mathbb{R}}) > 9/10` while every positive integer reaches `1`.

---

## 2. Continent 108: Key Quantitative Results & Census Highlights

- **Exact `2^{24}` equal-run & horizon capacity census (`[C]`):**
  - Max equal-run length through `2^L`: `L = 12`: `14` (`+`) / `7` (`-`); `L = 16`: `25 / 17`; `L = 20`: `40 / 37`; `L = 24`: **`77` (`13,019,668`, `\tau = 138`) / `90` (`13,567,910`, `\tau = 114`)**.
  - Exact horizon-`t` maximum balanced block `B(t)` (`t = 1..24`, identical for `\pm 1`): `B(8) = 5`, `B(16) = 11`, `B(20) = 23`, `B(22..24) = 25` (`+1` witness `819,202`, `-1` witness `2,267,750`).
  - Adjacent disagreement at `N = 2^{24}`: `8,384,170 / 2^{24} \approx 0.4997` (`+1`) and `8,349,324 / 2^{24} \approx 0.4977` (`-1`).
  - Non-balanced equal-time strict merger exists already at `7, 23` (`+1`, `\tau = 11` via `2`, odd counts `5` vs. `4`) and `65, 193` (`-1`, `\tau = 25` via `2`, odd counts `12` vs. `11`).
- **External dependency audit (`[R]`):** Equations `(6)–(11)`, `(13)–(14)`, and the run bounds `(21)` use only Petojević–Tamura/Leen (`arXiv:2611.39424` / `Zenodo 23268751`) + Weaver (`rStation 124`). Marginal transport (`§108.4`), the two-sided lower bound `(17)`, and the power-shift theorem `(20)` additionally depend on the high-precision one-block estimate `C1355` (`rStation 355`) and Dossiers #7/#12; a Stage-2 refereeing must verify `C1355` verbatim before promoting Dossier #20.

---

## 3. Elimination Filter & Open Gap Ledger

| Item | Verdict | Exact Status / Remaining Issue |
|---|---|---|
| Real-line unit-cell Markov partition & integer-termination `\implies` small `\dim_H(E_{\mathbb{R}})` | **FAST-KILL `[P][C]`** | `1 \to 3 \to 6` breaks unit Markov; bounded positive-offset maps with all integers reaching `1` attain `\sup \dim_H(E_{\mathbb{R}}) = 1` (`> 9/10` explicit witness). |
| Real-line attracting cycles as a global Collatz proof engine | **FAST-KILL `[P][C]`** | Zero non-integer cycles & atomic invariant-law classification hold identically on `3n + 5` (`6` positive integer cycles) and finite-edit cycles. |
| Universal `1 \to 0` coalescence jump at `h = X^\alpha` (`0 < \alpha < 1`) | **FAST-KILL `[P][R]`** | Refuted by `(20)` (strictly positive `\inf \ge c_\alpha > 0` for all `\alpha < 1`) combined with `D(X; \lfloor X^\alpha \rfloor) \gg_\alpha 1` on density-1 cutoffs. |
| `O(\log X)` upper bound on maximal equal-time runs `R_{\mathrm{eq}}(X)` | **FAST-KILL `[P][R]`** | Refuted by `\exp(c L^{1/8}) \le R_{\mathrm{fin}}(X) \ll X/L` and `R_{\mathrm{eq}}(X) \ll X/q_X`. |
| Permanent structure results (Full-image graph + `0/\infty` dichotomy, `(17)`, `(18)`, `(20)`, `(21)`) | **SURVIVES as Candidate Dossier #20 `[P][C][R]`** | Requires Stage-2 refereeing (including verbatim audit of `C1355`, `arXiv:2611.39424`, & `rStation 124`) before promotion. |
| `G1`: Real escape `E_{\mathbb{R}}` for constant `d = +1` | **`[H]`** | Existence, dimension, and `0` vs. `+\infty` Lebesgue measure of `E_{\mathbb{R}}` remain unresolved (contains Mahler's `Z`-set). |
| `G2`: Exact growth rate of `R_{\mathrm{eq}}(X)` & pointwise law at `h = \lfloor X^\alpha \rfloor` | **`[H]`** | Large gap between `\exp(c L^{1/8})` and `X/L`; pointwise terminal law at prescribed power shifts and linear shifts `h = \Theta(X)` remain open. |
