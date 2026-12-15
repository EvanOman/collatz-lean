# Wave 118B Autopsy: Optimal Transport & Curvature of Collatz Walks (Continent 139) & Universal Normality / Continued Fractions of Cycle Points (Continent 140)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #36 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 139 (`Test 166`):** Wasserstein-`r` contraction, Ollivier–Ricci curvature, exact raw and subsequential modular transport profiles (`D_{\mathrm{cyc}}, D_G, D_{\mathrm{KL}}`), continuous-time MLSI & spectral gap, discrete relative-entropy non-contraction, and stationary entropy production across `\mathbb{Z}_3`, `(\mathbb{R}_+, d_\alpha)`, wrapped circle maps, and `\mathbb{Z}/m\mathbb{Z}`.
- **Continent 140 (`Test 167`):** Strengthened Fourier decay `\exp(-c \log^2 \log |\xi|)` of `Y_p, Z_p`, universal simultaneous base-`b` normality with exact LIL discrepancy order across both open drift chambers, Gauss–Kuzmin / Khinchin / Lévy / `\mu_{\mathrm{irr}} = 2` laws (including singular regimes), exponential exclusion of sublinear Euclidean depth, full fair-slice Euclidean length & digit laws (`m(w)/\log D \to 12\log 2/\pi^2`), and `30.3M`-word exact CF & Christoffel censuses.

---

## 1. Continent 139 — Optimal Transport, Ollivier–Ricci Curvature, & Irreversibility

### Verified Theorems & Certified Computations
1. **Strict Finite-Order vs. Sharp `W_\infty` Contraction on `(\mathbb{Z}_3, d_3)` (`Theorem 139.1`, `§1–2`, `[P][C]`):**
   - For the additive geometric Syracuse kernel `K_x = \mathcal{L}(3x + 2^{-G})`:
     - Every distinct pair satisfies **`W_r(\mu K, \nu K) < \frac{1}{3} W_r(\mu, \nu)` strictly** for all `1 \le r < \infty` (with supremum ratio `1/3` and curvature `\kappa(x, y) > 2/3` everywhere, infimum `2/3`; **fast-killing** equality at finite order, e.g. `W_1 \le 17/63 < 1/3` at `p = 1/2, x=0, y=1`).
     - At order `\infty`, **`W_\infty(\mu K, \nu K) = \frac{1}{3} W_\infty(\mu, \nu)` holds with exact equality** for every pair, proved via a cyclotomic ramified-prime resultant theorem `\varpi^{1-L} F(1 + \varpi T) \equiv (T - 1)^{L-1} \bmod \varpi` `(2)` establishing finite-level invertibility.
   - Proves sharp `T_1` bound `W_1^2 \le D/2` (sharp uniformly in `p`, ruling out `T_r` for `r > 1`), exact finite-tree optimal subgaussian constant `(3)`, and everywhere discontinuity of the deterministic odd Syracuse map on `\mathbb{Z}_3`.
2. **Real `d_\alpha` & Wrapped-Circle Transport (`Theorem 139.2`, `§3`, `[P]`):**
   - Exact global `W_1(d_\alpha)` Lipschitz coefficient `\rho(\alpha) = (1-p)2^{-\alpha} + p(a/2)^\alpha` (`0 < \alpha \le 1`), with infimal curvature `1 - \rho` transitioning at the moment root (`\alpha = 1` for fair `3x+1`, strictly negative for all `\alpha > 0` on `5x+1`), while crossing makes pairwise curvature positive at `y = ax+1` even for `5x+1` (`\sqrt{3}/2 < 1` at `\alpha = 1/2`).
   - Exact `d_{\log}` curvature `\kappa(x, y) \in (0, p)` (infimum `0`), and wrapped-circle seam curvature `-\infty` at `u = 0, v \uparrow 1` for both `a = 3, 5`.
3. **Modular Curvature, Subsequential Cycle Profiles, Graph/KL Ramps, & MLSI (`Theorems 139.3–139.6`, `§4–6`, `[P][C]`):**
   - **`Theorem 139.3`:** Exact modular Ollivier–Ricci curvature formulas: min cycle curvature `1 - (m-2)/2`, min graph curvature `-1` (`m \ge 13`) / `-1/2` (`m \in \{5, 7, 11\}`), with all three signs present (certified across `948,580` pairs on all `85` admissible odd `m \le 257`).
   - **`Theorem 139.4` (Complete Subsequential Classification of `D_{\mathrm{cyc}}(t)/m`):** Along `m \to M \in \mathbb{Z}_2^\times`, irrational `M` yields limit `0` at every diverging `t`, whereas rational `M = a/b` with `s = v_2(bm - a)` yields an exact positive plateau `W^\circ(\Lambda * H_{2^l}, H) \in (0, 2^{-l}/4]` when `l = (t - s)_+` stays fixed (**fast-killing** raw `\log_2 m` cycle cutoff on `m = 2^N - 1`, where `D_{\mathrm{cyc}}(t) \gg m 2^{N-t}` through `(2-\epsilon)N`).
   - **`Theorem 139.5` & `(9)`:** Graph-metric `D_G(t)/\mathrm{diam}(G) \to 0 \iff (\lceil \log_2 m \rceil - t)_+ = o(\log m)` and `D(P_x^t \| \pi) = (\log m - t\log 2)_+ + O(\log\log m)` (linear ramps, no macroscopic step cutoff; raw graph & KL cutoff at `\log_2 m` on almost all primes via additive large sieve).
   - **`Theorem 139.6` & `§6.1`:** Continuous-time MLSI constant `\rho_R \asymp (\log m)^{-3}` and symmetric spectral gap `1 - \lambda_2(S) \asymp (\log m)^{-2}` (`R \in \{P, P^*, S\}`), while discrete one-step relative-entropy contraction equals `1` (`s_2(P) = 1`), and stationary entropy production is `+\infty` with exact one-way label count `L_m = 2m - 3 - (5, m) + 1_{m=5}`.

---

## 2. Continent 140 — Universal Normality, Diophantine Laws, & Continued Fractions of `Q(w)/(2^S - 3^K)`

### Verified Theorems & Certified Computations
1. **Strengthened Fourier Decay & Universal Base-`b` Normality with LIL Discrepancy (`Lemma 140.A`, `Theorem 140.1`, `§7–9`, `[P]`):**
   - **`Lemma 140.A`:** Upgrades Wave 117A's `(\log |\xi|)^{-A}` to `|\phi(\xi)| \le C \exp[-c (\log(1 + \log(2 + |\xi|)))^2]` across **both** open drift chambers `(0, p_0)` and `(p_0, 1)`.
   - **`Theorem 140.1`:** Self-contained DEL + growing-moment transfer (`d = O(\log\log N)`) proves that for **every** `p \in (0, 1) \setminus \{p_0\}` (including arbitrarily small singular Hausdorff dimension), `Y_p` and `Z_p` are almost surely **simultaneously normal in every integer base `b \ge 2`** with exact LIL discrepancy order `0 < \limsup \sqrt{N/\log\log N}\, D_N^* < \infty`.
2. **Continued-Fraction & Diophantine Laws Across Both Chambers (`Theorem 140.2`, `§10`, `[P][C][R]`):**
   - Self-contained proof of `\mu_{\mathrm{irr}}(X) = 2` (and zero Liouville mass) across **both** open chambers including singular regimes via affine stopping + small-ball bounds (zero Diophantine black box!).
   - At fair bias `p = 1/2`, `Y_{1/2} \ll \mathrm{Leb}` gives TV convergence to Gauss measure `\gamma`, exact Gauss–Kuzmin, Khinchin (`2.68545 < K_0 < 2.68546`), Lévy (`e^{\pi^2/(12\log 2)}`), and reduced Duffin–Schaeffer (`[R: Koukoulopoulos–Maynard]`).
   - Across both open chambers (including singular tails), `[R: Simmons–Weiss Thm 8.9; Bénard–He–Zhang Thm 1.1]` yield pathwise Gauss frequencies, Khinchin, Lévy, and monotone Khintchine dichotomy (`X \notin \mathrm{BA}`); explicit Fourier-decay counterexamples (`[R: Polasek–Rela; Queffélec–Ramaré]`) prove stationarity (not decay alone) is load-bearing.
3. **Rational Cycle Continued Fractions: Linear Prefixes, Exponential Exclusion of Shallow Depths, & Full Fair-Slice Law (`Theorems 140.3–140.5`, `§11–14`, `[P][C][R]`):**
   - **`Theorem 140.3`:** For `K/S \to p \in (0, p_0)` (with or without `(Q, D) = 1` sieving), every fixed prefix `(a_0, \dots, a_r)` converges in TV to `Y_p`, and when `K - pS = O(\sqrt S)`, a linear prefix of `\lfloor cS \rfloor` digits (`c < (\log 2 - p\log 3)/(2\mathcal{L})`) obeys Gauss/Khinchin/Lévy in probability (`A_{\max} \to \infty`).
   - **`Theorem 140.4`:** Exponential exclusion `\#\{w : m(w) \le cS\} \le e^{-c'S} \binom{S}{K}` of sublinear Euclidean depth across every compact subinterval of `(0, p_0)` (plus critical Baker–Wüstholz bound `(16)`).
   - **`Theorem 140.5` (Full Fair-Slice Euclidean Law, zero `[R]`):** For **every** `K/S \to 1/2` (with or without sieving), with exponential exception probability `O(e^{-cS})`:
     $$\frac{m(w)}{\log D} \to \frac{12 \log 2}{\pi^2}, \qquad \frac{1}{m}\sum_{j=1}^m \log a_j \to \log K_0, \qquad \frac{\log(1 + A_{\max})}{\log D} \to 0,$$
     plus exact Gauss block frequencies across the **entire** expansion (proved via a self-contained bidirectional power-saving grid lemma).
   - Certified exact CF census (`[C]`): `30,299,716` words across all `177` positive slices `2 \le S \le 24` (`24, 12` mean/`\log D = 0.821925`, `24, 15`: `0.863221` vs. `0.842766`) plus `50` exact Christoffel expansions through `S/K = 7863/4961` (`0.816–0.865`, digit-`1` frequency `0.39–0.45`).

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 166–167`):**
  1. Exact `1/3` equality of `W_r` on `\mathbb{Z}_3` for finite `r` or uniform negative pairwise curvature on `5x+1` (`[P][C]` rejected: strict `< 1/3` for all `r < \infty`, equality only at `r = \infty`; crossing gives positive curvature `\sqrt{3}/2 < 1` at `y = 5x+1`).
  2. Metric-independent modular `\log_2 m` Wasserstein cutoff (`[P]` rejected by `2`-adic subsequential plateaus, graph ramp `(8)`, and `m = 2^N - 1` raw lower bound `m 2^{N-t}`).
  3. Log-Fourier decay alone implies Diophantine normality/non-Liouville/non-BA (`[P][R]` rejected by Polasek–Rela and Queffélec–Ramaré measures; affine stationarity is essential).
  4. Typical Gauss–Kuzmin / Heilbronn CF depth excludes the `m(w) = 0` integer fiber (`[P]` rejected: `O(e^{-cS})` tolerates integers; `3x+5` promotes `187/5 = [37; 2, 2]` from depth `2` to depth `0`).
- **Remaining Open Gaps:**
  1. Full Euclidean length constant at fixed non-fair bias `p \ne 1/2` (where the slice has an exponential deficit against the `D`-grid) and limiting law of `A_{\max}`.
  2. All-modulus fixed-raw-tolerance graph or KL cutoff (beyond almost-all-primes large sieve).
