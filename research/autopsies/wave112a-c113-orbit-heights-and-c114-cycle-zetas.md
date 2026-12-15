# Wave 112A: Heavy-Tailed Orbit Heights `M(n)/n \Rightarrow W`, Natural Boundaries of Positive Rational-Cycle Zetas, & Exact Reduced-Denominator Pressures (Continents 113–114)

> **Status:** Unformalized research manuscript (`[P]` proof, `[C]` exact integer/rational verification, `[R]` attributed external result, `[H]` open/unproven). `Collatz.Conjecture` (`Collatz/Statement.lean`, SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Queued as **Candidate Dossier #23** for independent Stage-2 adversarial refereeing.

---

## Executive Summary

Wave 112A proves exact probabilistic, analytic, and Diophantine structure theorems across two orthogonal continents:

1. **Continent 113 (`Test 140`, Candidate Dossier #23 — Orbit Peak Heights `M(n)/n`, Excursion Counts, & Peak Mantissas):**
   - **Exact Martingale / Cramér–Lundberg Law of `W = \sup_{j \ge 0} 3^{S_j}/2^j` (`Theorem 113.1`, `[P][C]`):** Because `\mathbb{E}[3^{B_1}/2] = 1`, `Y_j = 3^{S_j}/2^j` is a positive martingale with exact Lundberg exponent **`\theta_* = 1`**. Proves via nonlattice renewal on the tilted ladder heights that `W` has a pure point law with exact Pareto-`1` tail `\lim_{u \to \infty} u \Pr(W > u) = C_W = \alpha / \mathbb{E}_* H`, exact strict-record count `R \sim \mathrm{Geom}(\alpha)`, and certified `14`-digit outward rational enclosures (`[C]`, scale `10^{48}`):
     - `C_W \in (0.83183756852216, 0.83183756852217)`,
     - `\alpha = \Pr(W = 1) \in (0.28631539653000, 0.28631539653001)`,
     - `\mathbb{E}[W^{-1}] \in (0.59298260011018, 0.59298260011019)` (certifying the clipped `1`-component density coefficient of Wave 111A `(13a)`),
     - `\mathbb{E}[\log W] \in (0.82273388733180, 0.82273388733181)`, `\mathbb{E}[R] \approx 2.49265185`, `\mathbb{E}[N] = \mathbb{E}[J] \approx 7.26068941`.
   - **Bijective Occupation–Peak-Time Identity (`Theorem 113.2`, `[P]`):** Proves via an exact finite-word bijection that the occupation time above the start `N = \#\{i \ge 1 : X_i > 0\}` and the first peak attainment time `J` have the **exact same marginal distribution** (`N \stackrel{\mathrm{law}}{=} J`), with `\Pr(J = j) \asymp \Pr(J > j) \asymp j^{-3/2} 2^{j(\eta - 1)}` (`\eta = H_2(\log_3 2)`).
   - **Joint Transfer, `q = 1` Moment Boundary, & Mantissa Rotation (`Theorem 113.3`, `[P][C][R]`):** Using Tao §7.1 marked white-point Fourier decay and late-visit control `(8)–(9)` (ruling out late secondary excursions on `B`), proves joint weak convergence `X^{-1}\sum_{n \le X, n \in B} \delta_{(n/X, M(n)/n, J_n, N_n, R_n)} \Rightarrow p\,\mathcal{L}(U, W, J, N, R)` for every fixed periodic basin of `3x \pm 1, 3x + 5` and `O(\log(2X))`-edit maps retaining the cycle. Proves:
     - All empirical moments `q \ge 1` diverge when `p > 0`; a single explicit trim `k_X = \lfloor (\log_2 X)/10 \rfloor` yields convergence for every `0 < q < 1` and for `\log(M(n)/n)`; sub-exponential peak growth `\log(2M(n)) \le C(1 + \log n)^b` is sufficient for untrimmed log-moment convergence (while `2^{n_j^2}` edits show untrimmed moments fail inside the unrestricted transfer class).
     - Strict peaks satisfy `M \equiv 2 \bmod 6` (`3x + 1`) vs. `4 \bmod 6` (`3x - 1, 3x + 5`), have **rotating nonuniform mantissas** `\nu * ((\log 2) 2^t dt)` under natural counting along `\{\log_2 X\} \to \xi`, and become **exact Benford uniform** under logarithmic (`1/n`) counting! Verified by an exhaustive `10^7` C census across `+1, -1, +5`, and two `O(\log X)`-edit escaping rays (`seed = 27, 1009`).

2. **Continent 114 (`Test 141`, Candidate Dossier #23 — Positive Rational-Cycle Zeta Functions, Transfer Spectra, & Reduced-Denominator Pressures):**
   - **Exact Meromorphic Natural Boundary on the Entropy Circle (`Theorem 114.1`, `[P]`, zero `[R]`):** For every real tilt `\beta \in \mathbb{R}` and either sign `d \ne 0`, the positive rational-cycle Ruelle zeta function `\zeta_d^+(z, \beta) = \exp(\sum_{n \ge 1} Z_n^+(d; \beta) z^n / n)` has an **impenetrable natural boundary for meromorphic continuation on the entire entropy circle `|z| = R_* = 2^{-\eta} \approx 0.51764842`** (proved by fractional radial divergence `\sqrt{1-r} z(\zeta_d^+)'/\zeta_d^+ \to \pm 1/(\sqrt{2}\sigma(t + 2\pi i m)) \ne 0` along the dense irrational-rotation rays `z = r E^{-1} e^{-2\pi i m c}`, `m \ne 0`, including the critical sawtooth at `\beta_c = \log_3(\log_2 3 - 1) \approx -0.48807713` where the positive radius also has a `(1 - Ez)^{-1/2}` singularity). Inside `|z| < R_*`, `\zeta_d^+` has a **single simple pole** at `P^{-1} = (2^\beta + (2/3)^\beta)^{-1}` on the bulk side (`\beta > \beta_c` for `d > 0`, `\beta < \beta_c` for `d < 0`) and is holomorphic on the tail side.
   - **Exact Transfer-Operator Spectra (`§8`, `[P]`):** On complex `C^\gamma(\mathbb{Z}_2)`, `\mathcal{L}_\beta` has spectrum `\{P\} \cup \{|z| \le P 2^{-\gamma}\}` with exact essential spectral radius `P 2^{-\gamma}` (independent of the positivity natural boundary). Over `\mathbb{C}_2` on Mahler spaces `M_r`, `\mathcal{L}_{u,v}` is compact (essential radius `0`) with spectrum `\{0\} \cup \{u 2^j + v (2/a)^j : j \ge 0\}` for `r > 1`, and has spectral and essential radius `\max(|u|_2, |v|_2)` at `r = 1`.
   - **Exact Reduced-Denominator Pressures (`Theorem 114.2`, `[P][C][R]`):** For `D_n(s) = \sum_{T^n x = x, x > 0} b(x)^{-s}` and `\Phi(s) = \limsup n^{-1}\log_2 D_n(s)` (using Matveev's two-log separation on `|a^K 2^{-n} - 1|` and exact least-point/prefix counting):
     $$\Phi_{3,1}(s) = \Phi_{3,5}(s) = (1 - s)_+, \qquad \Phi_{3,-1}(s) = (\eta - s)_+ \qquad (\forall s \ge 0),$$
     with `(\eta_5 - s)_+ \le \Phi_{5,1}(s) \le \eta_5 (1 - s)_+` (proving exact `(\eta_5 - s)_+` on all cycles of binary log-span `\le n^{3/4}`), and proving `\log_2 b(x)/n \to 1` in probability in both tripling ensembles! Exact complete Dirichlet polynomials `D_n(s)` tabulated for all `1 \le n \le 24` (`2^{25} - 2` words per multiplier) across `3x + 1, 3x - 1, 3x + 5, 5x + 1`.

---

## Elimination Filter & Open Gap Ledger

| Item | Verdict | Exact Status / Remaining Issue |
|---|---|---|
| Conditional peak / excursion / record laws force convergence | **FAST-KILL `[P][R]`** | Identical laws on `3x - 1`, `3x + 5`, and `O(\log X)`-edit escaping rays; total mass `p` is separate (`F4`). |
| Weak convergence implies subcritical `q`-moment convergence | **FAST-KILL `[P]`** | Vanishing fractions carry unbounded weight; explicit `k_X = \lfloor (\log_2 X)/10 \rfloor` trim works without a global peak ceiling. |
| Rational-cycle zeta continuation or denominator pressure excludes integral cycles | **FAST-KILL `[P][R]`** | Dilation `x \mapsto 5x` preserves `\zeta_d^+(z, \beta)` and `\Phi(s) = (1 - s)_+` identically while creating `3x + 5` integral cycles (`F1/F5a/F6`). |
| Tiny raw gap `|2^n - 3^K|` creates an extra tripling pressure phase | **FAST-KILL `[P][R]`** | Matveev + single-denominator counts force exact `(1 - s)_+` and `(\eta - s)_+`. |
| Permanent structure theorems (`113.1–113.3`, `114.1–114.2`, transfer spectra, `14`-digit constants, `n \le 24` Dirichlet tables) | **SURVIVES as Candidate Dossier #23 `[P][C][R]`** | Queued for independent Stage-2 hostile refereeing before promotion. |
| Open gaps `[H]` | **`[H]`** | Basin mass `p` (`p = 1 \iff \text{Collatz}` via §4.3 positivity), untrimmed subcritical/log moments on unedited `+1`, and interior `0 < s < 1` pressure for `5x + 1` (reduced to exponential-span cycles). |
