# Wave 115A Autopsy: Canonical Wrap-Collatz Graphs (Continent 127) & Exact Odd-Denominator Rational Cycles (Continent 128)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #30 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 127 (`Test 154`):** Canonical modular wrap-Collatz functional graphs `T_N(x) = T(x) \bmod N` on `[0, N)` for `(a, d) \in \{(3, 1), (3, -1), (3, 5), (5, 1)\}` — exact incoming-degree floor sums, random circle-map continuum limit `U_{i+1} = \{\beta_{i+1} U_i\}`, singular ACIM & weighted spectral gap for `5x+1`, deterministic `o(N)` cyclic vertices, exact fixed-period wrap-cycle arithmetic classification, moving-measure TV terminal law, and positive-density wrap-basin obstruction for `3x+1` escapes.
- **Continent 128 (`Test 155`):** Full positive odd-denominator rational Collatz system `\mathbb{Q}_+^{(2)}` — exact `3`-valuation collapse strata, fixed-weight prescribed-cancellation sieve (`\Pr((Q, D) = m) = \frac{1}{m}(\frac{\varphi(D/m)}{D/m} + O_A(S^{-A}))`), sub-unit marked-word law, exact multiplicity & support lower bounds (`\max_{q\le X} C^+(q) \gg X/(\log X)^{3/2}`, `\log\log B(X) \ge (\log 2 - o(1))\log\log X/\log\log\log X`), Baker-truncated upper law `X^{1+o(1)}`, and exhaustive `q \le 1009` census.

---

## 1. Continent 127 — Canonical Wrap-Collatz Functional Graphs `T_N`

### Verified Theorems & Certified Computations
1. **Exact Incoming-Degree Histogram & Continuum Limit (`Proposition 127.1`, `Theorem 127.2`, `[P]`):**
   - Incoming degree `b(y)` on `[0, N)` is given by an exact short floor sum `(1)` across intervals split at `\lceil N/2\rceil` and wrap cutoffs.
   - For any fixed horizon `t`, under uniform or Riemann-integrable starting density, the scaled path, parity bits, and wrap indices converge jointly in law to `U_{i+1} = \{\beta_{i+1} U_i\}` with independent fair `\beta \in \{1/2, a/2\}`. For `a = 3`, `\delta_0` is the unique stationary probability.
2. **Quintuple `5x+1` Singular ACIM, Weighted Spectral Gap, & Certified First Moment (`Theorem 127.3`, `[P][C]`):**
   - For `a = 5`, `h = H/Z` (`H = \sum_{n\ge 0} \mathbb{E}[A_n^{-1} 1_{[0, t_n)}]`) is the unique stationary probability density, with all power moments given by `(4)`, exact power-law singularity `h(x) \asymp x^{-(1 - s_*)}` at `0` (`\rho(s_*) = \frac12(2^{s_*} + (2/5)^{s_*}) = 1`), and dense downward jumps (`L^p` iff `p(1 - s_*) < 1`).
   - **Fast-kills** smooth/BV/unweighted-`L^1` spectral-gap conjectures: `h` has no BV representative, the BV spectral radius is `6/5`, and unweighted `L^1` has no gap. Instead, on the weighted tail-measure Banach space `\int t^{1-s}\,d|\nu|(t)` (`0 < s < s_*`), `L` has a spectral gap (certified zero-integral bound `(1 + 10^{-14})^{-1}` at `s = 1/4`, `\rho < 993/1000`).
   - Using an exact deterministic integer piecewise-affine coboundary `G` on `M = 40,000` grid cells (zero Monte Carlo), the first moment `\int_0^1 x h(x)\,dx` is strictly certified inside `(143/1000, 147/1000)`.
3. **Universal `o(N)` Cyclic Population (`Corollary 127.4`, `[P]`):**
   - For all four maps (`3x\pm 1, 3x+5, 5x+1`), the number of cyclic vertices (hence component count and longest cycle length) is `o(N)`.
4. **Exact Fixed-Period Wrap-Cycle Classification (`Theorem 127.5`, `[P][C]`):**
   - Decorated primitive necklaces `(b_i, j_i)` with `D_a \mid A_0` and `0 \le x_i < N` classify all positive wrap cycles at every fixed period `S` via linear congruences in `N`.
   - Single-wrap all-odd `3x+1` cycles of period `S` exist iff `S \ge 3` and `3^S - 2^S \mid N`, with minimum `\asymp N` (**fast-killing** universal sublinear entry under negative drift).
   - Complete classification through `S \le 6` gives exact tests `19, 65, 211 \mid N` (`S = 3, 4, 5`) and `N \equiv 1, 80, 120 \bmod 179` (`S = 6`, with `179t + 1` yielding infinitely many prime moduli with period-`6` wrap cycles).
   - **Exact `4,028`-graph census (`[C]`):** across all `1,000` odd `3 \le N \le 2001` plus `7` large primes up to `999,983`, `684/1000` odd moduli have only the standard cycles `{0}, {1, 2}` and `447/1000` send every positive start to `1`; all seven large primes through `999,983` have only the two standard cycles for `3x+1`, while `5x+1` hosts cycles up to length `758` (basin `532,990` at `N = 999,983`).
5. **Exact First-Wrap Ladder Constant, Joint Terminal TV Law, & Positive-Density Escape Obstruction (`Lemma 127.6`, `Theorems 127.7–127.8`, `[P][C][R]`):**
   - Integer recurrence (`L = 1200`) certifies `c = \mathbb{E}[1/W] \in (0.59298260011018, 0.59298260011019)` and exact no-wrap `1`-basin fraction `pc`.
   - Using the orbit-height law (Wave 112A Theorem 113.3) and Dossier #7 Theorems A–B (`[R]`), proves the moving-measure total-variation terminal law `(10)` and first-wrap law `g_3(v)\,dv + c \sum_E p_E \delta_{z_E(N)/N}` `(11)` (**fast-killing** the assumption that the continuum density `g_3/(1-c)` automatically accounts for all first wraps without ruling out escape).
   - **`Theorem 127.8` (Positive-Density Wrap-Basin Obstruction):** If even one ordinary `3x+1` orbit escapes, then for some `\epsilon > 0`, a set of moduli of **positive lower density within each parity** sends at least an `\epsilon`-fraction of positive starts to a single wrap cycle. Consequently, convergence `b_N \to 1` of the `1`-basin fraction along a relative-density-`1` set of odd moduli (or all odd moduli, or all integers) is **equivalent** to `Collatz.Conjecture`.

---

## 2. Continent 128 — Exact Odd-Denominator Rational Collatz `\mathbb{Q}_+^{(2)}` & `C^+(q)` Frontier

### Verified Theorems & Certified Computations
1. **Exact `3`-Valuation Collapse (`Theorem 128.1`, `[P]`):**
   - For reduced `p/q` with `q = 3^e q_0` (`(q_0, 6) = 1`), `q_0` is invariant and after `j` odd steps the reduced denominator is `3^{\max(e-j, 0)} q_0` (explicit a priori entrance bound; no cycle has `3 \mid q`). Each `3`-free stratum conjugates by `q_0` to `3m + q_0` on coprime numerators.
2. **Fixed-Weight Prescribed-Cancellation Sieve (`Theorem 128.2`, `[P]`, zero `[R]`):**
   - For `\epsilon S \le K \le (1-\epsilon)S`, `D \le e^{c_1 S}` coprime to `6`, `m \mid D`, and `\log m \le S^{1/2-\delta}`:
     $$\Pr((Q(w), D) = m) = \frac{1}{m}\left(\frac{\varphi(D/m)}{D/m} + O_{A,\epsilon,\delta,c_1}(S^{-A})\right) \qquad (\forall A > 0),$$
     proved elementarily via right-to-left disjoint-pair Fourier mixing `(15)` (`O((S+1)\exp(-c S/\log(2M)))`), prefix-injectivity large-modulus bound `(16)`, and truncated Bonferroni inclusion-exclusion.
   - **`Theorem 128.3` (`[P]`):** For `K/S \to \alpha \in (0, \log_3 2)`, coprime marked words with `0 < Q < D` number `(\pi_\alpha + o(1))\frac{\varphi(D)}{D}\binom{S}{K}` (`0 < \pi_\alpha < 1`), and `1 - o(1)` of coprime necklaces visit `(0, 1)`.
3. **Multiplicity, Support, & Baker-Truncated Upper Law (`Theorems 128.4–128.5`, `(24)`, `[P][R]`):**
   - For prime `k \to \infty`, `C^+(4^k - 3^k) \gg D_k / (\log D_k)^{3/2}`, proving `\max_{q \le X} C^+(q) \gg X/(\log X)^{3/2}` (simultaneously on `\gg \sqrt{\log X}` denominators) and `\sum_{q \le X} C^+(q) \gg X/\log X`, establishing the unrestricted limsup exponent `\theta_{\mathrm{cyc}} \ge 1`.
   - From a single central slice `S = 2k, K = k` (with explicit Zsigmondy-style primitive prime divisors `r_d \mid 4^d - 3^d`), proves `\log\log B(X) \ge (\log 2 - o(1))\frac{\log\log X}{\log\log\log X}` distinct realized denominators, each with multiplicity `q^{1-o(1)}`.
   - Using Lagarias's two-log lower bound `|S\log 2 - K\log 3| \gg S^{-C}` (`[R]`), proves exact period-truncated asymptotics `\sum_{q\le X} C^+_{\le \beta\log_2 X}(q) = X^{1+o(1)}` and `\max_{q\le X} C^+_{\le \beta\log_2 X}(q) = X^{1+o(1)}` (`\forall \beta \ge 1`), while proving only `X^{o(1)}` denominators appear below `\beta\log_2 X` (showing divisibility coverage coexists with sparse short-period exact coverage).
4. **Exact Denominator Census (`[C]`):**
   - Exhaustive search through coprime numerators `\le 100,000` across all `337` admissible `1 \le q \le 1009` finds **`1,230`** positive primitive cycles (`594` across all `167` primes `5 \le p \le 1009`; `51` primes with one detected cycle; max `52` cycles at `q = 499`; period `426` with `417`-bit cancellation at `q = 563`). Independent word-slice census verified through `2 \le S \le 24`.

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 154–155`):**
  1. Negative drift forces universal sublinear entry or wrap-free moduli (`[P]` rejected: `19 \mid N` stays macroscopic).
  2. Quintuple `5x+1` wrap ACIM is smooth or BV (`[P]` rejected: `x^{-(1-s_*)}` singularity, dense jumps, BV radius `6/5`).
  3. Continuum first-wrap density `g_3/(1-c)` automatically accounts for all integer first wraps (`[P][R]` rejected: late mass `c P_e` from escapes).
  4. Prime divisor `p \mid D` forces exact denominator `p`, or `Q < D` is an exact gcd test (`[P][C]` rejected: `D = 119, Q = 5`; both directions fail at `(8, 4)` and `(16, 10)`).
  5. Fixed-period coprime abundance controls the single integer fiber `q = 1` (`[P]` rejected: `O(S^{-A})` relative error on exponentially many words cannot exclude one full cancellation `D \mid Q`; passes `F1, F4, F5a, F7`).
- **Remaining Open Gaps:**
  1. Proving `o(1)` mean missing `1`-basin fraction across odd moduli `N` (would settle `Collatz.Conjecture` via `Theorem 127.8`).
  2. Bounding the unrestricted period tail `S > \beta \log_2 q` of `C^+(q)` (needed for finiteness of `C^+(q)` or `\theta_{\mathrm{cyc}} = 1`).
  3. Proving `C^+(p) \ge 1` for every prime `p \ge 5` (or excluding extra `D \mid Q` at `q = 1`).
