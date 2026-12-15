# Wave 117B Autopsy: Post-Horizon Peak Extremes (Continent 133) & Parity-Isometry Dynamics / Boolean Portraits (Continent 134)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #34 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 133 (`Test 160`):** Post-horizon peak-height extremes `M_{\max}(X)` and `M_{\mathrm{fin}}(X)` — exact `p = 3/4` variational law (`\beta_{\max} = 2`, `u_* = 4/(3\lambda - 4) \approx 5.298803`), sharp pre-horizon ceiling `M_L(n) \le X^\lambda`, sharp centered sliding-window variance test (`\beta_2 \approx 1.595566`), unconditional fixed-map density-`1` logarithmic surplus `3^L L^\gamma` past horizon `L`, terminating progression theorem (`\liminf \log_X M_{\mathrm{fin}}(X) \ge \lambda`), and forced-partner incompatibility refuting naive Fréchet-`1` / Poisson point-process limits for `\Gamma(n) = M(n)/n^2`.
- **Continent 134 (`Test 161`):** Full dynamical and Boolean/ANF theory of the parity isometry `\Phi : \mathbb{Z}_2 \to \mathbb{Z}_2` and `\Psi = \Phi^{-1}` across `3x+1, 3x-1, 3x+5, 5x+1`, and carry-free `\mathbb{F}_2[[z]]` — exact closed-form orders `\operatorname{ord}(\Phi_t)`, carry-free upper bound `e(t) \le t/2 + O(\log^* t)`, Haar-nullity `\mu_{\mathrm{Haar}}(\operatorname{Per}(\Phi)) = 0`, zero box dimension of affine coincidences `\Phi(x) = vx + c`, exact all-`k` `\mathbb{F}_2`-ANF degrees `\deg g_k, \deg h_k`, Fibonacci monomial asymptotic, and all-depth Walsh sign separation.

---

## 1. Continent 133 — Post-Horizon Peak-Height Extremes & Champion-Glide Obstructions

### Verified Theorems & Certified Computations
1. **Exact Variational & Pre-Horizon Laws (`Theorems 133.1–133.2`, `§2`, `[P][C]`):**
   - Excess cost identity `I(p) - (\lambda p - 1) = D_2(p \| 3/4) \ge 0` uniquely optimizes upward climbs at `p = 3/4` (`u_* = 4/(3\lambda - 4) \approx 5.2988027865`), yielding model spectrum `E(\beta) = 2 - \beta` on `[1, 2]` and critical peak exponent `\beta_{\max} = 2`. For `5x + 1`, the returning-walk exponent is `1/\theta \approx 2.864661` (`\theta \approx 0.349081`).
   - Exact binary-horizon ceiling: `M_L(n) \le X^\lambda` for all `1 \le n \le X` (`L = \lfloor \log_2 X \rfloor`), with exact time-capped spectrum `1 - J_1(\beta - 1)` on `[1, \lambda)` (linear `2 - \beta` on `[1, 3\lambda/4]`).
2. **Sharp Centered-Variance Boundary & Unconditional Post-Horizon Surplus (`Theorems 133.3–133.5`, `§3`, `[P][C]`):**
   - **`Theorem 133.3`:** Centered sliding-window variance `V_Y \le m_Y X^{o(1)}` guarantees hits iff `B/K^2 \to \infty` (`u < 2/(2 - H(p))`), with sharp exponential threshold `\beta_2 \approx 1.595566` (`p \approx 0.975619`; `\beta_2(3/4) \approx 1.317521`), proved tight via an explicit tree-isometry empty-box construction.
   - **`Theorem 133.4`:** For all but `o(X^{0.999})` odd offsets `d \le X^{0.999}`, `3x + d` reaches `\gg X^{1.585283}` (strictly beating `\lambda`).
   - **`Theorem 133.5` (Fixed-Map Post-Horizon Surplus, zero `[R]`):** For every `0 < \gamma < \frac{\lambda - 1}{2}\log_2(1 + 2^{-2\lambda/(\lambda - 1)})`, outside `O(H_0^{1-\eta})` scales `L \in [H_0, 2H_0)` (density `1` of bit lengths), a positive power of `L` starts below `2^L` reach `\ge 3^L L^\gamma` in `L + O(\log L)` steps (same for `3x - 1, 3x + 5`).
   - Explicit tree-isometry obstruction (`§3.3`): a single tree isometry moving only `O_\delta(e^{-c_\delta L_0})` of every interior shell still caps all formal positive heights at `O(2^{\lambda l})`, proving approximate shell laws alone cannot certify post-horizon power peaks.
3. **Terminating Progressions & Forced-Partner Point-Process Refutation (`Theorems 133.6–133.9`, `Corollary 133.7`, `[P][C][R]`):**
   - **`Theorem 133.6` & `Corollary 133.7`** (`[R: Bilu Subspace, Weaver sync, Dossier #7/Wave 112A density, coalescing-flow C1356–1357]`): Every progression `3^k v + r` (`Y \le v < 2Y, k \le C \log_2 Y`) has `\ge c(C) Y` terminating starts, yielding the exact terminating time-capped spectrum `1 - J_1(\beta - 1)` on `[1, \lambda)` and `\liminf \log_X M_{\mathrm{fin}}(X) \ge \lambda`. (An independent weaker power gain `1 + v(\lambda - 1)` holds with only `[R: P, D]`.)
   - **`Theorem 133.9` (Forced Partners):** Every even start `n = 2^v m` with `\Gamma(n) > (9/4 + \epsilon)z` forces a distinct partner `2^v T(m)` (or its half) exceeding `z` in the **same** dyadic block, giving `\limsup K^{-1}\sum_{k<K} 1_{\{A_k(z)>0\}} \le \frac{17}{18}\frac{c}{z}` and **fast-killing** simultaneous mean `c/z` + uncorrected Fréchet-`1` / shift-stable Poisson point-process laws for `\Gamma(n) = M(n)/n^2`.
   - Certified `5 \times 10^7`-start census (`[C]`): `39` strict height records (last: `237,318,849,425,546` at `n = 38,595,583`, `t = 109, s = 83`), only `2` strict `\Gamma` champions (`1` and `27`, `4616/729`).

---

## 2. Continent 134 — Full Dynamics & `\mathbb{F}_2`-ANF Portraits of `\Phi_t, \Psi_t`

### Verified Theorems & Certified Computations
1. **Exact Permutation Orders, Orbit Closures, & Carry-Free Order Wall (`Proposition 134.1`, `Theorems 134.2 & 134.4`, `[P][C]`):**
   - Exact sign formula `\operatorname{sgn}(F_t) = (-1)^{\sigma_{t-1}(F)}` (no quotient by prior sign!) and exact closed-form orders: `\operatorname{ord}(\Phi_t) = 2^{t-4}` (`t \ge 6`, `3x+1`), `2^{t-5}` (`t \ge 10`, `3x-1, 3x+5`), and `2^{t-3}` (`t \ge 4`, `5x+1`), via exact permanent-doubling criterion `(20)`; at depth `26`, `66,032,510 / 2^{26}` (`98.4%`) of `3x+1` vertices are already certified in open adding-machine giant-cycle components.
   - **`Theorem 134.4` (Carry-Free Order Wall):** For conditional `\mathbb{F}_2[[z]]`, **`e(t) \le t/2 + O(\log^* t)`**, `c(\Phi_t) \ge 2^{t/2 - O(\log^* t)}`, and every orbit closure has upper box dimension `\le 1/2` (Haar measure `0`, **zero** giant cycles). Complete exact cycle histograms certified through depth `30` across all five maps.
2. **Haar-Nullity of `\operatorname{Per}(\Phi)` & Affine-Coincidence Zero Dimension (`§7`, `Theorem 134.3`, `[P][C]`):**
   - Uniform depth-`3 \cdot 2^m` holes (and depth `5` for `5x+1`, whose only finite periods are `1, 2`) prove **`\mu_{\mathrm{Haar}}(\operatorname{Per}(\Phi)) = 0`** for all five maps (including carry-free, proving infinite order `2^{e(t)} > \lfloor t/3 \rfloor`).
   - **`Theorem 134.3`:** Bounds `h_n = n^{-1}\log \#\operatorname{Fix}(\Phi_n^r)` by averaged slope mutual information `I(S_i; S_{-i})/l + O_r(\log\log\log n / \log\log n)`, and proves **zero upper box dimension** for EVERY affine coincidence set `\{x : \Phi(x) = vx + c\}` uniformly in `v \in \mathbb{Z}_2^\times, c \in \mathbb{Z}_2`.
3. **Complete All-`k` `\mathbb{F}_2`-ANF Degrees, Fibonacci Monomial Law, & Walsh Sign Separation (`Theorem 134.5`, `Proposition 134.6`, `§9.3`, `[P][C]`):**
   - Exact `\mathbb{F}_2`-ANF degrees for all `k \ge 1`:
     - `3x+1, 3x+5`: `\deg g_k = \deg h_k = k` (`-1` at `k = 1`).
     - `3x-1`: `\deg g_k = \deg h_k = \max(1, k - 1)` (exact codimension-`1` defect for all `k \ge 3`), and inverse Walsh nonlinearity differs from `3x+1` by **exactly `1`** for all `k \ge 2` (all-depth sign separator!).
     - `5x+1`: `\deg g_k = \deg h_k = k`.
     - Carry-free `\mathbb{F}_2[[z]]`: **`\deg g_k = k - \max\{r \ge 0 : 2^r + r \le k\}`** (logarithmic defect) vs. **`\deg h_k = 1 + \lfloor k/2 \rfloor`** (linear half-degree defect), with exact Fibonacci monomial asymptotic `A_k / F_{k+1} \to \prod_{j\ge 0}(1 + \varphi^{-2^j}/2)`.
   - Worst-case XOR differential uniformity `2^t` and graph algebraic immunity `1` (`y_0 + x_0 = 0`); full Boolean spectra verified through `k = 22` and isolated portrait annihilator ranks through `k = 11`.

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 160–161`):**
  1. Uncentered Parseval energy or approximate shell laws yield post-horizon power peaks beyond `\lambda` (`[P]` rejected by empty-box tree isometry and `§3.3` formal-height cap).
  2. Simultaneous Cesàro mean `c/z` and uncorrected Fréchet-`1` / shift-stable Poisson point-process law for `\Gamma(n) = M(n)/n^2` (`[P]` rejected by `Theorem 133.9` forced partners).
  3. Coding-permutation periodicity, order, or maximal ANF degree enforces shortcut cycle uniqueness or no-escape (`[P][C]` rejected by `3x+5`, `5x+1`, and arbitrary-depth constant-offset lifts `d = (2^t - 3)n`).
- **Remaining Open Gaps:**
  1. Obtaining a fixed power improvement `\liminf \log_X M_{\max}(X) > \lambda` (first benchmark: centered variance `\beta_2 \approx 1.59557`) or proving the quadratic upper exponent `\limsup \log_X M_{\mathrm{fin}}(X) \le 2`.
  2. Controlling the slope mutual information `I(S_i; S_{-i})/l` in `Theorem 134.3` to decide whether `\dim_H \operatorname{Per}(\Phi) = 0`.
  3. Determining the exact limiting carry-free order exponent `\lim e(t)/t \le 1/2`.
