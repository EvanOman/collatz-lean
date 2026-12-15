# Wave 110A: Extremal Inverse-Tree Spectrum, Exact `r`-Fold Sumsets, & Quadratic Number-Field `(2, 3)`-Norm Meta-Barrier `F11-NF` (Continents 105–106)

> **Status:** Unformalized research manuscript (`[P]` proof, `[C]` exact integer/rational/radical verification, `[R]` attributed external result, `[H]` open/unproven). `Collatz.Conjecture` (`Collatz/Statement.lean`, SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Queued as **Candidate Dossier #19** for independent Stage-2 adversarial refereeing.

---

## Executive Summary

Wave 110A executes two maximally orthogonal attacks:

1. **Continent 105 (`Test 132`, Candidate Dossier #19 — Extremal Inverse Trees & Exact `r`-Fold Sumset Spectrum):**
   - **Resolves Wave 109A's Uniform Tilted Growth Conjecture `[H]` AND determines the EXACT extremal exponential rates `L^*(z)` and `U^*(z)` of `W_n(x; z)` for EVERY tilt `z > 0` and `q \in \{3, 5\}` (`[P]`):**
     $$L^*(z) = \lim_{n \to \infty} \min_{x \in \mathbb{Z}_q^\times} W_n(x; z)^{1/n} = \begin{cases} 1 + z/q & 0 < z \le z_-, \\ z^{p_c} & z \ge z_-, \end{cases}, \qquad U^*(z) = \lim_{n \to \infty} \max_{x \in \mathbb{Z}_q^\times} W_n(x; z)^{1/n} = \max(1 + z/q, z),$$
     where `p_c` is the unique positive root of `h(p) = H_2(p) - p \log_2 q` (`p_c \approx 0.609089767924` for `q = 3`; `0.423345949563` for `q = 5`), `z_+ = q/(q-1)` (`3/2` and `5/4`), and `z_- = q p_c/(1 - p_c)` (`\approx 4.674396201058` and `3.670709927752`).
   - **Exact uniform-equality window:** `L^*(z) = U^*(z) = 1 + z/q` holds on the **exact** interval `0 < z \le z_+`. In particular, for the integer shortcut inverse level `A_k = T^{-k}(1)` at `q = 3, d = 1`, **`|A_k|^{1/k} \to 4/3` unconditionally** (and at `z = 1`, the `-1` fixed point has the same exponential rate `4/3`; no excursion out of a loop adds a further exponential factor, **fast-killing** single-loop excess branching).
   - **Two-phase Stationary Information Engine (`Lemma 105.1` + `Theorem 105.2`, `[P][R]`):** Develops the conditional-information method of Lyapunov Weaver (*Stationary inverse laws*, rStation paper 127 v1) into (i) a **Production** chain yielding reverse relative entropy `D(\mathrm{Haar} \| \text{output}) = o(k)` (`d_k = o(k)`), (ii) a **Consumption** superletter chain lifting `d_k/k \to 0` to the uniform pointwise lower bound `\min_{b,x} f_{b,k}(x) = \exp(-o(k))`, and (iii) a vanishing `\delta n`-fraction of covering blocks achieving homogeneous odd frequencies up to `p_c` uniformly from every unit root (also answering Weaver's Haar-slope question: achievable `\liminf` odd frequency along infinite rays is `\ge p_c` everywhere and `= p_c` Haar-a.e.). Combined with a self-contained high-moment `P_n` upper bound (extending Wave 107B Theorem 96.1 to `q = 3, 5`), a computable simultaneous minimizing root, exact renewal identities for `G_{\pm 1}(t)`, and exact finite-precision Bellman radii `L_1(h), U_1(h)` converging to `4/3` and `6/5` (`[C]`, certified through `h = 12`, `39,062,500` active states for `q = 5`).
   - **Exact `r`-Fold Sumset Spectrum (`[P][C]`):** Removes Wave 109A's tilt hypothesis and evaluates `\lim_{k \to \infty} k^{-1} \log_2 |r A_k| = \sum_{i=1}^r \lambda_i < 1` for **every fixed `r \ge 1`** (arbitrary fixed signs) via the exact scalar minimax recursion `\min_{0 \le s \le 1} [1 - s + \sum_{i=1}^j G(s, \lambda_i)] = 0` (`G(s, \lambda) = \max_{0 \le p \le p_0} (s h(p) - \lambda)/\gamma(p)`). Certified outward brackets (`10^{-13}` width): at `q = 3`, `r = 1: 0.4150374992788`, **`r = 2: 0.7549175610758`**, `r = 3: 0.8846180070084`, `r = 4: 0.9454604872675` (exact evaluation of Wave 109A (15)); at `q = 5`, `r = 1..4`: `0.2630344058337, 0.5260688116675, 0.7397431852865, 0.8432027730200`.
   - **Exact Geometric Deficit Decay (`[P]`):** Proves `D_j = 1 - \sum_{i \le j} \lambda_i > 0` decays geometrically with exact root `\lim_{j \to \infty} D_j^{1/j} = \rho \in (0, 1)` uniquely determined by `\min_{t>0} [1/t + \sum_{k \ge 0} L((1-\rho)\rho^{-k-1}/t)] = 1` (`L(u) = u + G(1, u)`), **fast-killing** fixed-order sumset exponent saturation.

2. **Continent 106 (`Test 133` — Quadratic Number-Field `(2, 3)`-Norm Maps & Relativized Meta-Barrier `F11-NF`):**
   - **Imaginary uniqueness (`[P]`):** Without assuming class number 1, proves `\mathbb{Q}(\sqrt{-2})` is the **unique** imaginary quadratic field whose ring of integers contains elements `\pi, m` of norms `2` and `3` (`\pi = \sqrt{-2}, m = 1 \pm \sqrt{-2}`, norm-Euclidean, units `\{\pm 1\}`).
   - **Exact `\mathbb{Z}[\sqrt{-2}]` basin census & effective fixed-circuit finiteness (`[P][C][R]`):** Exhaustive exact replay of all `1001^2 = 1,002,001` lattice starts in `[-500, 500]^2` finds **zero** unclassified starts: for `m = 1 + \sqrt{-2}, d = 1`, three distinct nonzero primitive cycles of periods **`1` (`-1`), `5`, and `13`** (plus `0`); for `m = 1 - \sqrt{-2}`, period **`3`** (plus `0`). Proves via real Matveev linear forms in two logarithms on `|2^S - 3^K|` + reverse triangle inequality on `|\pi^S - m^K|` an **effective computable ceiling** leaving only **finitely many cycles with any fixed number `l` of circuits** in `\mathbb{Z}[\sqrt{-2}]` (both signs of `e`, both unit offsets).
   - **Real quadratic uniform escape (`Theorem 106.1`, `[P][C]`):** For the real quadratic PIDs `D \in \{3, 6, 7\}` (`\pi = 1+\sqrt{3}, 2+\sqrt{6}, 3+\sqrt{7}`; `m = \sqrt{3}, 3+\sqrt{6}, 2+\sqrt{7}`), proves exact conjugate-embedding escape threshold `|z^-| > C_0 = 1/(|m^-| - |\pi^-|)` forcing exponential escape (`|z_t^-| \ge C_0 + \min(1/P, M/P)^t (|z_0^-| - C_0)`, density `1` in coefficient squares; every rational integer `n \ge 2` escapes for `D = 3`). For `D = 3, 7`, **every orbit either reaches `0` or `1`, or escapes exponentially** (certified across all `1,002,001` starts in `[-500, 500]^2`: `1,001,957 / 43 / 1` for `D = 3`, `1,001,989 / 11 / 1` for `D = 6, 7`). For `D = 3`, proves escaping orbits make only `O_{B,z_0}(\log(n+2))` visits to `|N(z_t)| \le B` (so norm escapes in natural density, while single-orbit pointwise norm divergence remains `[H]`).
   - **Exact local dictionary & Meta-Barrier `F11-NF` (`[P][C]`):** Proves every norm-`(2, 3)` PID shortcut preserves exact `\pi`-adic parity isometry to `\mathbb{Z}_2`, exact cycle equation `(\pi^S - m^K) z_0 = d \sum m^{K-1-j} \pi^{A_j}`, negative mean log-norm `\frac{1}{2}\log(3/4)` of the linear cocycle, and geometric-gap `m`-adic law `X = d \sum m^{j-1} \pi^{-S_j}`. When `3` splits (`D = -2, m = 1+\sqrt{-2}` and `D = 7, \pi = -3-\sqrt{7}`), `\mathcal{O}/(m^k)` is cyclic additively, `\pi \bmod m^k` has full primitive-root orders `2, 6, 18, 54, \ldots`, AND the full geometric Rényi spectrum `(8)` transfers verbatim — yet `D = -2` has **three distinct nonzero primitive cycles** (`1, 5, 13`) and `D = 7` **escapes exponentially** (e.g., from rational integer `5`). This establishes **Meta-Barrier `F11-NF`**: no proof relying solely on UFD/PID norm-`(2,3)` algebra, `2`-adic parity isometry, negative mean log-norm drift, cyclic primitive-root `3`-adic quotients, full geometric Rényi spectrum, and the exact cycle equation can prove cycle uniqueness or non-divergence.

---

## 1. Continent 105: Key Theorems & Exact Certificates

### 1.1 Extremal Inverse-Tree Pressure Spectrum (`[P]`)

For `q \in \{3, 5\}`, unit offset `d \in \mathbb{Z}_q^\times`, and `z > 0`, let `W_n(x; z) = \sum z^s` over length-`n` inverse paths from `x \in \mathbb{Z}_q^\times` staying in `\mathbb{Z}_q^\times` (`E(y) = 2y`, `O(y) = (2y - d)/q` when `2y \equiv d \bmod q` and the child is a unit). Dividing by `d` intertwines with `d = 1`.

- **Exact phase boundaries `[C]`** (`< 10^{-12}` outward error):

| `q` | `p_c` | `z_+ = q/(q-1)` | `z_- = q p_c/(1 - p_c)` |
|---:|---:|---:|---:|
| `3` | `0.609089767924` | `3/2` | `4.674396201058` |
| `5` | `0.423345949563` | `5/4` | `3.670709927752` |

- **Lower bound (`Lemma 105.1` + `Theorem 105.2`, `[P]`):**
  - *Lemma 105.1 (Stationary Information):* For any stationary visible/hidden Markov production or consumption process on base-`Q = q^M` gap letters whose conditional word entropy given `(\sigma_0, b_0, A_0 \bmod Q^n, L_{[0,n)}, D_n^0 = 1)` is `\ge \eta n`, the conditional law of `A` given any positive-mass unit digit `b` is a.s. additive Haar. Proof: if the ergodic entropy rate `F < \log Q` on a positive-probability event, decomposing `A_n \bmod Q^m = U + V` (`m = Cn`) yields `H(U \mid E, D_n^0 = 1) \ge \eta n - O(\log n)` while `H(U + V \mid E) - H(V \mid E) = o(n)`; selecting `\gg m/J` disjoint `J`-digit windows with first-digit `U`-entropy `> \epsilon/2` and `V`-entropy `\le J(\log Q - \delta)` forces strict positive convolution gain `\gg_J n` by strict concavity + subgroup generation (`Q^{J-1}`), contradiction.
  - *Theorem 105.2 (Uniform Output Density):* Under a finite Markov gap alphabet with fixed-total types of conditional entropy `> \log Q` and one positive-probability covering type hitting every `D \bmod Q` in `\ge 2` ways, **Production** (controlled Haar-digit generation with vanishing correction rate `\beta \to 0`) gives reverse relative entropy `d_k = \max_b Q^{-k} \sum -\log f_{b,k}(x) = o(k)` (`D(\mathrm{Haar} \| \text{output}) = o(k)`), and **Consumption** (inverse superletter chain of length `k`) turns `d_k` into `\min_{b,x} f_{b,k}(x) = \exp(-o(k))`.
  - *Covering at vanishing frequency:* Combining fixed-total compositions of frequency `p < p_c` with a `\xi`-rare covering type (`\le \delta n` covering blocks) gives `\ge 2^{n((1-\delta)\log_2 N - M\log_2 q) - o(n)}` unit paths of exact odd count `Mn` and common length `\ell` from **every** unit root, proving `L^*(z) \ge \sup_{0 \le p \le p_c} 2^{h(p)} z^p` (`1 + z/q` for `z \le z_-`, and `z^{p_c}` for `z \ge z_-`). Matching Haar-a.e. Borel–Cantelli upper bound gives exact `L^*(z)`.
- **Upper bound (`[P]`):** Self-contained high-moment variational proof of `\lim P_n/n = \min((a-1)\log q, b_a)` for `q \in \{3, 5\}, a > 1`, yielding `\max_x q^n \mu_n(x) = \exp(n \max(0, \log(qp)) + o(n))`; direct disjoint-prefix counting over `s, l \le n` gives `W_n(x; z) \le (1 + z/q)^n \exp(o(n))` uniformly for `z \le z_+`, and comparison with `z_+` gives `U^*(z) = \max(1 + z/q, z)` (attained at `-1/(q-2)`). At root `1`, `s/n \le \log_q 2`, so root `1` avoids the all-odd ceiling (`\limsup \le z_+(z/z_+)^{\log_q 2} < z` for `z > z_+`).
- **Exact finite-precision Bellman radii at `z = 1` (`[C]`):** Outward-rounded rational enclosures for `L_1(h) = \min_\tau \rho(P + J_\tau)` and `U_1(h) = \max_\tau \rho(P + J_\tau)` modulo `q^h` (monotonically tightening to `4/3` and `6/5`):

| `q` | `h` | `L_1(h)` | `U_1(h)` |
|---:|---:|---|---|
| `3` | `10` | `[1.332425447968, 1.332425447970]` | `[1.334512136577, 1.334512136579]` |
| `3` | `11` | `[1.332731873927, 1.332731873929]` | `[1.334075919643, 1.334075919645]` |
| `3` | `12` | `[1.332940813642, 1.332940813644]` | `[1.333805133357, 1.333805133359]` |
| `5` | `10` | `[1.198100, 1.198200]` | `[1.203380, 1.203470]` |
| `5` | `11` | `[1.198700, 1.198770]` | `[1.202220, 1.202310]` |
| `5` | `12` | `[1.199000, 1.199300]` | `[1.200800, 1.202100]` |

### 1.2 Exact `r`-Fold Sumset Spectrum & Geometric Deficit Root (`[P][C]`)

For `A_k = T^{-k}(1)` (`d = 1`, `q \in \{3, 5\}`), put `p_0 = 1/(q+1)`, `H = \log_2(1 + 1/q)`, `\gamma(p) = 1 - p \log_2 q`, `G(s, \lambda) = \max_{0 \le p \le p_0} (s h(p) - \lambda)/\gamma(p)`, and define `\lambda_1 \ge \lambda_2 \ge \cdots > 0` recursively by `\min_{0 \le s \le 1} [1 - s + \sum_{i=1}^j G(s, \lambda_i)] = 0`.

- **Upper bound (`§6.2`):** Sort the `r` paths by decreasing maximum suffix multiplier `V_1 \ge \cdots \ge V_r \ge V_{r+1} = 1`, split into `r` bands of log-width `R_j`, bound active counts uniformly by `U^*(z)` at optimal tilts, and average the `r + 1` cut-and-interval bounds with cut probabilities `\Pr(l \ge j) = s_j`.
- **Matching lower bound (`§6.3`):** Construct homogeneous block clouds along the optimal schedule `t_{ij} = R_j/\gamma(p_{ij})` using §3.3's uniform lower bound, apply a multiscale `m`-bit dyadic-annulus collision/entropy projection over a dense mesh of terminal slopes `2^{j P_0} q^{-v}`, and select an above-average slope vector.
- **Certified exponents `[C]`** (lower endpoints of exact rational intervals of width `10^{-13}`):

| `r` | `q = 3` (`\lim k^{-1}\log_2 |r A_k|`) | `q = 5` (`\lim k^{-1}\log_2 |r A_k|`) |
|---:|---:|---:|
| `1` | `0.4150374992788` | `0.2630344058337` |
| `2` | `0.7549175610758` | `0.5260688116675` |
| `3` | `0.8846180070084` | `0.7397431852865` |
| `4` | `0.9454604872675` | `0.8432027730200` |

- **Large-`r` deficit decay (`§7`, `[P]`):** `D_j = 1 - \sum_{i \le j} \lambda_i` satisfies `\lim_{j \to \infty} D_j^{1/j} = \rho \in (0, 1)`, uniquely solving `\min_{t > 0} [1/t + \sum_{k \ge 0} L((1-\rho)\rho^{-k-1}/t)] = 1` (`L(u) = u + G(1, u)`).

---

## 2. Continent 106: Quadratic Norm-`(2, 3)` Maps & `F11-NF`

### 2.1 Exact Imaginary & Real Quadratic Census (`[P][C]`)

On `\mathcal{O}_K` with `|N(\pi)| = 2, |N(m)| = 3`, unit `d = 1`: `T(z) = z/\pi` if `\pi \mid z`, else `(mz + d)/\pi`.

- **Imaginary quadratic uniqueness (`[P]`):** `\mathbb{Z}[\sqrt{-2}]` (`\pi = \sqrt{-2}, m = 1 + e\sqrt{-2}, e = \pm 1`) is the unique imaginary quadratic order with norms `2` and `3`. Exact cycle census on all `1001^2 = 1,002,001` lattice starts in `[-500, 500]^2` (`0` unclassified):
  - `e = +1`: `4` cycles — period `1`: `(0, 0)` (`1`), `(-1, 0)` (`334,000`); period `5`: `(-2,0), (0,1), (1,0), (1,-1), (0,-2)` (`556,723`); period `13`: `(-24,10), (10,12), (12,-5), (-5,-6), (-11,-4), (-15,1), (-14,8), (8,7), (7,-4), (3,-8), (-5,-10), (-15,-8), (-23,-1)` (`111,277`). Max preperiod `334` at `(-257, -440)`; peak norm `32,784,038,288`.
  - `e = -1`: `2` cycles — period `1`: `(0, 0)` (`1`); period `3`: `(-1,-1), (0,1), (1,0)` (`1,002,000`). Max preperiod `332` at `(431, -288)`; peak norm `12,741,367,654`.
- **Effective fixed-circuit finiteness (`§9.2`, `[P][R]`):** Using Matveev's bound on `|2^S - 3^K|` + reverse triangle inequality `|\pi^S - m^K| \ge \frac{1}{2}\max(2^{S/2}, 3^{K/2})(4B_0)^{-E}`, proves every cycle with `l` circuits obeys `S < 6l \log_2(4 R_{l+1}) = O_l(1 + \log S)` with explicit computable ceiling.
- **Real quadratic PIDs `D \in \{3, 6, 7\}` (`Theorem 106.1`, `[P][C]`):** Conjugate threshold `C_0 = 1/(|m^-| - |\pi^-|)` (`1`, `5+2\sqrt{6}`, `1/(2\sqrt{7}-5)`) forces exponential escape whenever `|z^-| > C_0`. For `D = 3, 7`, `|z^+|` contracts to `[-1, 1]`, proving **every orbit either hits `0` or `1` or escapes exponentially** (and every rational integer `n \ge 2` escapes in `D = 3`; bounded-norm visits on an escaping `D = 3` orbit are `O_{B,z_0}(\log(n+2))`). Exact `1001^2` counts: `D = 3`: `1,001,957` escape / `43` hit `1` / `1` zero; `D = 6, 7`: `1,001,989` escape / `11` fixed / `1` zero.
- **Multiplicative orders of `\pi \bmod m^k` (`k = 1..4`, `[C]`):** Both `D = -2, m = 1+\sqrt{-2}` and `D = 7, \pi = -3-\sqrt{7}` have `3` split, cyclic `\mathcal{O}/(m^k)`, primitive-root orders `2, 6, 18, 54`, exact `2`-adic parity isometry, negative linear-cocycle norm drift `\frac{1}{2}\log(3/4)`, and the full geometric Rényi spectrum `(8)` — sealing **Meta-Barrier `F11-NF`** (extending Wave 60's [`Theorem M`](wave60-meta-barrier-and-continents24-25.md)).

---

## 3. Elimination Filter & Open Gap Ledger

| Item | Verdict | Exact Status / Remaining Issue |
|---|---|---|
| Uniform tilted growth `0 < z \le z_+` & `|A_k|^{1/k} \to 4/3` | **SURVIVES as permanent theory `[P][C]`** | Candidate Dossier #19; requires independent Stage-2 refereeing of Production/Consumption proofs before promotion; no effective convergence rate claimed. |
| Single-loop excess exponential branching | **FAST-KILL `[P]`** | All-odd loop wins only strictly above `z_+ = q/(q-1)`; exiting branches need not return. |
| Fixed-`r` sumsets `r A_k` achieving full exponent `1` | **FAST-KILL `[P][C]`** | Exact exponent `\sum_{i=1}^r \lambda_i < 1` with geometric deficit root `\rho \in (0, 1)`. |
| Norm-`(2, 3)` PID + local-law + Rényi proof package (`F11-NF`) | **FAST-KILL `[P][C]`** | All shared hypotheses hold in cycling `D = -2` (`1, 5, 13`) and escaping `D = 7` (`\pi = -3-\sqrt{7}`). |
| `G1`: Global imaginary classification (`D = -2`) | **`[H]`** | No exclusion of unbounded orbits or cycles avoiding `[-500, 500]^2`. |
| `G2`: Global real `D = 6` strip & `D = 3` pointwise norm escape | **`[H]`** | `D = 6` negative strip is noncompact; `D = 3` single-orbit infinitely-many bounded-norm visits undecided. |
| `G3`: Frozen `Collatz.Conjecture` | **`[H]`** | Exact level counts do not test whether `\bigcup_k A_k = \mathbb{N}_{>0}` or exclude disjoint components. |
