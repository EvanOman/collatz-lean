# Wave 116A Autopsy: `2`-Adic Algebraic Coalescence & Genealogical Trees (Continent 131) & Transcendental Entire Dynamics of `F_d(z)` (Continent 132)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #32 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 131 (`Test 158`):** `2`-adic algebraic coalescence `p_{a,d}(h) = \mu_{\mathbb{Z}_2}(\mathcal{C}_h)`, exact individual first-hit exponent `c_n(h) = n^{-3/2 + o(1)}`, high-altitude shifted merger law, and independent `k`-particle genealogical coalescent tree / tree-metric scaling / pair-LCA altitude obstruction on `(\mathcal{B}_1, d_{\mathrm{Col}})`.
- **Continent 132 (`Test 159`):** Transcendental entire dynamics of the canonical Collatz extensions `F_d(z) = \frac{1}{4}((4z+d) - (2z+d)\cos(\pi z))` (`d \in \{1, -1, 5\}`) and quintuple `G(z)` — exact critical-point & singular-value classification, simply connected uniformly bounded Fatou components (`0` Baker domains), exact conformal radius `r(n) \asymp n / \sum n_j^2`, full-dimension maximal-rate real Julia escape, forced noninteger companion cycles for high integer cycles, escaping wandering-domain equivalence for integer divergence, and certified MPFR critical-orbit census.

---

## 1. Continent 131 — `2`-Adic Algebraic Coalescence & `k`-Particle Genealogical Scaling

### Verified Theorems & Certified Computations
1. **Exact Balanced-Merger Phase Classification (`§1–2`, `[P][C]`):**
   - On `\mathbb{Z}_2`, local agreement `T^{s_1}(x) = T^{s_2}(x + h)` on any open ball forces `s_1 = s_2` and `k_1 = k_2` (`Q_d(w_1) - Q_d(w_2) = a^k h`); unbalanced meetings contribute at most countably many rational points (so `\mathcal{C}_h` can be nonempty even when `d \nmid h`).
   - **Triple maps (`a = 3, d \in \{1, -1, 5\}`):** Exact `(m, b)` state chain `(2)` combines a recurrent symmetric walk on `m = |K_Y - K_X|` with a contracting scaled intercept `Z = |b|/3^m` (`\mathbb{E}[L_t^\theta] = \frac12(2^{-\theta} + (3/2)^\theta) < 1`), proving **`p_{3,d}(h) = \mathbf{1}_{d \mid h}`** for every nonzero integer `h` (hence `1` for every `h \ne 0` on `3x \pm 1`, and `1` iff `5 \mid h` on `3x + 5`), with `1 \le A(h) < \infty` and `\Pr_h(B > n) \sim 2 A(h)/\sqrt{\pi n}`.
   - **Quintuple (`5x + 1`) & carry-free (`\mathbb{F}_2[[z]]`) controls:** For `5x + 1`, `0 < p_{5,1}(h) \le \min(1 - 2^{-33}, 60 |h|^{-1/4})` for every `h \ne 0` (first positive mass at `n = 11` for `h = 1`); for `\mathbb{F}_2[[z]]` (`(1+z)f + 1`), the first walk return gives `p(1) = 1`.
2. **Exact Individual First-Hit Exponent (`Theorem 131.1`, `[P]`):**
   - Via a multi-scale descent through checkpoints `(Mr)^2 \to r^2` with killed-walk kernel `(8)` and explicit fixed-time absorption padding, proves for every fixed `h \ne 0` on `3x \pm 1` (and `5 \mid h` on `3x + 5`):
     $$\lim_{n\to\infty} \frac{\log \Pr_h(B = n)}{\log n} = -\frac{3}{2} \qquad (c_n(h) = n^{-3/2 + o(1)}).$$
   - Certified exact first-hit numerators tabulated through `s = 56` (`a = 3, h = 1`: cumulative numerator `34,318,495,333,206,287 / 2^{56}`) and `s = 32` (`a = 5`), plus exact `10^7`-start census for `h = 1..12`.
3. **Shifted High-Altitude Collapse & Independent `k`-Particle Coalescent (`§4–5`, `[P][R: Dossier #8 Thm 1, Tao Prop. 7.3]`):**
   - Because `p_{3,1}(h) = 1`, fixed-shift pairs `(x, x+h)` have **only** the high-altitude law `(B, H/X, d_{\mathrm{Col}}) \Rightarrow \sum_{s,k} 2^{-s} N_{s,k} \mathcal{L}(s, 3^k 2^{-s} U, 2s)` (`\Pr(H \le L) \to 0` for every fixed `L`, **fast-killing** a positive-mass low-altitude component for fixed shifts).
   - Proves a **Uniform Path Lemma** (avoidance of any simple path `\Gamma` strictly before `[1, B]` has error `O(B^{-\eta})` uniformly in `\Gamma, X`), yielding for `k` independent starts conditioned on `\mathcal{B}_1`:
     - Exact discrete recursive binary genealogy on `\mathcal{T}_+` with `\pi(v) = 2 m(2v) m((2v-1)/3)` (`v > 2, v \equiv 2 \bmod 3`), finite-sample star-metric convergence `d_{ij}/\log_2 X \to 2/\mu` with joint Gaussian fluctuations `(d_{ij} - 2h/\mu)/\sqrt h \Rightarrow Z_i + Z_j` (`Z_i` i.i.d. `N(0, \sigma^2)`), and **vanishing Pearson correlation** `\operatorname{Corr}(\tau_1 - D, \tau_2 - D) \to 0` (`\mathbb{E} D^2 = o(\operatorname{Var}\tau)`).
     - Exact altitude-tail record equivalence: `\Pr_\pi(L \le H \le 2L) \gg L^{-1}` (`\mathbb{E}_\pi H = \infty`) and `c b_L^{-2} \le T_L \le C b_L^{-\eta}`, so a positive power upper bound on `T_L` holds **iff** the maximum numerical LCA of distinct successful units `\le N` is `O(N^A)`.

---

## 2. Continent 132 — Transcendental Entire Dynamics of `F_d(z)`

### Verified Theorems & Certified Computations
1. **Complete Critical-Point & Singular-Value Classification (`Theorem 132.1`, `§6, §8`, `[P][C]`):**
   - Each canonical map (`F_1, F_{-1}, F_5, G`) has exactly one simple real critical point `c_n` per `n \ne 0` (`n \ne -2` for `F_5`, with convergent all-orders `1/N` expansion `(21)`), **exactly one simple nonreal conjugate pair** (`-.15170104 \pm .19283136i` for `F_1`; `-.07992307 \pm .16025928i` for `G`), and **zero finite asymptotic values** (`F_d \notin \mathcal{B}`, singular values = critical values).
   - For `F_1, F_{-1}, G`, both nonreal critical values land inside `|z| \le 1/10` and contract to `0`, proving **zero attracting cycles off the real line**!
   - Classifies all real fixed points (`\xi_1 \approx 0.2777`, `\xi_2 \approx 1.5774`, `\xi_3 \approx 2.4457`) and certifies Chamberland's invariant trapping interval `[0, \xi_3]`.
2. **Simply Connected Uniformly Bounded Fatou Components & Zero Baker Domains (`Theorem 132.2`, `§7–8`, `[P]`):**
   - Constructs an embedded `\{-1, 1\}^{\mathbb{N}} \times [T, \infty)` family of nonreal escaping Julia hairs, proving **every Fatou component is simply connected and uniformly bounded** (with sharp decay `R(w) \ll (1 + |w|)^{-1}`), the Julia set is connected, and **no Baker domains or multiply connected wandering domains exist**.
   - For `F_1`, a positive integer `n` lies in `\mathcal{F}(F_1)` **iff** `n` is eventually periodic (any divergent integer lies in `\mathcal{J}(F_1)`), and no Fatou component contains two distinct positive integers.
3. **Exact Conformal Radius & Right/Left Asymmetry (`§9`, `[P][C]`):**
   - Proves for every `n \in \mathcal{B}_1` (absolute constants):
     $$r(n) \asymp \frac{n}{\sum_{0 \le j \le \tau} n_j^2}, \qquad \frac{c n}{P_n^2} \le \delta_n^- \le \frac{C}{n}, \qquad \delta_n^+ \asymp \frac{1}{n},$$
     with **both** left bounds sharp on explicit equal-`(K, \tau, \Lambda)` families `n_A, n_B` (**fast-killing** `r(n) \asymp g(\Lambda_n)/n`), and proves the exact rescaled limit `\pi^2 n(\delta_n^-, \delta_n^+) \to (8, 6)` along `2^k m` converging to the immediate basin of `P(z) = z/4 + z^2/8`.
4. **Full-Dimension Real Escape, Forced Companion Cycles, & Wandering-Domain Equivalence (`Theorem 132.3`, `§10`, `[P]`):**
   - Real Julia points with `F_1^j(x)/(3/2)^j \to c \in (0, \infty)` have **Hausdorff dimension `1`** and infinite Euclidean Bowen entropy.
   - **`Theorem 132.3` (Forced Noninteger Companions):** For every sufficiently high positive integer cycle of `F_1` or `F_5`, each right interval `[n, n + h/n]` contains exactly three fixed points of `F^S`: the attracting integer, a separating repeller, and an **attracting noninteger companion cycle** of the same period `S` capturing every odd vertex's right critical point (while an even left critical point enters the integer cycle's immediate basin).
   - **Wandering-Domain Equivalence (`§10.3`):** If a positive integer orbit of `F_1` escapes, open right intervals `0 < n(x - n) < h` along its tail lie in **escaping wandering Fatou components**; conversely, existence of a divergent positive `3x+1` integer is **equivalent** to escape of some sufficiently high odd crest `c_{2m+1}`.
5. **Certified MPFR Critical-Orbit Census & Interpolation Barrier (`§10.4, §11.2`, `[C][P]`):**
   - Outward-rounded MPFR interval tracking of `4,002` positive critical points of `F_1` certifies `100%` capture (`3,964` to `{1, 2}`, `38` to the attracting noninteger `2`-cycle `id 2`); `F_5` distributes across its integer cycles and their noninteger companions (`c_{187}, c_{347}` enter the noninteger period-`27` companions while `c_{582}, c_{1436}` enter the integer `187, 347` cycles); `G` (`5x+1`) captures `327` and leaves `7,677` unclassified at Stage-2 256-bit precision (up from `321 / 7,683` at Stage 1 per erratum `E6`, reaching `> 2.46 \times 10^8`).
   - Explicit entire interpolants matching all integer jets through first order (`F_{d,\alpha}` and `\operatorname{sinc}^4` local-quadratic lifts) plant high attracting cycles with local captured critical points at arbitrary scale `5q`, sealing local critical-capture / jet-only exclusions.

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 158–159`):**
  1. Positive-mass low-altitude merger component for fixed shifts `(x, x+h)` on `3x+1` (`[P]` rejected: `p_{3,1}(h) = 1` forces `100%` high-altitude mergers).
  2. Fixed-shift merger laws detect disconnected integer basins (`[P]` rejected: `3x-1` and two-point edits share `p(h) = 1` and density-zero fixed-shift boundaries).
  3. Conformal radius `r(n)` or left interval `\delta_n^-` scales as `g(\Lambda_n)/n` (`[P]` rejected by equal-`\Lambda` sharp families `n_A, n_B`).
  4. Baker domains or nonreal attracting cycles of `F_1` (`[P][C]` rejected: all Fatou components are simply connected and uniformly bounded; both nonreal critical values contract to `0`).
  5. Critical-point budget / local capture rules out high positive integer cycles (`[P][C]` rejected by `F_5`, `Theorem 132.3`, and arbitrary-height jet-preserving interpolants).
- **Remaining Open Gaps:**
  1. Selecting the specific attractor `{1, 2}` for every high odd crest `c_{2m+1}` (or ruling out the escaping wandering Fatou components of `§10.3`).
  2. Determining the exact numerical pair-LCA altitude abscissa `\liminf -\log T_L / \log L \le 1` (equivalent to a polynomial pair-LCA record bound).
  3. Local leading constant for `c_n(h) \sim A(h) n^{-3/2}/\sqrt\pi` and ultimate fate of the `7,677` unclassified `5x+1` critical orbits.
