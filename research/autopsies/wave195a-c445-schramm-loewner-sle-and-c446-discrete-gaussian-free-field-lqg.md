# Wave 195A Autopsy & Candidate Dossier #189 — Continents C445 & C446 (Elimination Filter Tests 472 & 473)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C445`: `10.45 s`, `0` failures; `C446`: `8.99 s`, `0` failures).
- **Part I — Continent C445 (Test 472):** Schramm–Loewner Evolution ($\mathrm{SLE}_\kappa$), Exact Chordal Loewner Zipper, Half-Plane Capacity, Winding Angle, Schramm Left-Passage & Conformal Welding.
- **Part II — Continent C446 (Test 473):** Discrete Gaussian Free Field (DGFF), Green Functions $G = (-\Delta)^{-1}$, Spatial-Markov Harmonic Split & Liouville Quantum Gravity (LQG) Multiplicative Chaos.

---

## Part I — Continent C445 (Test 472)

# Wave 195A-A (`C445`, Elimination Filter Test `472`): Schramm–Loewner Evolution ($\mathrm{SLE}_\kappa$), Exact Chordal Loewner Zipper Inversion, Half-Plane Capacity, Effective Diffusivity $\hat{\kappa}$, Winding Angle, Schramm Left-Passage Formula & Conformal Welding

**Continent:** `C445` — Schramm–Loewner Evolution & Exact Chordal Loewner Conformal Geometry (Exact Vertical-Slit Zipper Inversion $\partial_t g_t = 2/(g_t - U_t)$, Half-Plane Capacity $\mathrm{hcap}(K) = 2t$, Kager–Nienhuis–Kadanoff Tilted-Ray Schwarz–Christoffel Map, Forward–Backward $\mathrm{SLE}_\kappa$ Round-Trip, Schramm Left-Passage Probability $P_4(\phi) = 1 - \phi/\pi$, Exact Harmonic-Measure Barycenter Enclosure $|\bar{U}_T| \le \max |\mathrm{Re}(z)|$, Winding Angle & Conformal Welding $\varphi_\pm$; virgin `[0-HIT]` continent completely orthogonal to `C1–C444`, including `C425` polyominoes and `C426` circle packings)  
**Elimination Filter Entry:** **Test `472` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`10.462 s`** total wall time (`inst1_loewner_core`: `3.252 s`, `inst2_bulk_sle`: `1.802 s`, `inst3_cycle_sle`: `4.553 s`) with **`0` benchmark, round-trip, Schramm, duality, bijection, conjugacy, Sturmian-tube, overflow, or cyclic-rotation failures**.  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `472` KILLED, `0` LOC Lean):** No chordal Loewner / $\mathrm{SLE}_\kappa$ / conformal-welding invariant — half-plane capacity $\mathrm{hcap}$, Loewner driving displacement $U(T)$, time-averaged Loewner barycenter $\bar{U}_T = a_2/\mathrm{hcap}$, effective quadratic-variation diffusivity $\hat{\kappa}_{\mathrm{QV}}$, driving range $\mathrm{range}(U)$, discrete slit winding-angle variance $\mathrm{Var}(\theta_k)$, conformal welding log-asymmetry $\ln(\varphi_+/|\varphi_-|)$, or normalized welding spread $(\varphi_+ + |\varphi_-|)/(2\sqrt{2\,\mathrm{hcap}})$ — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, `IID-Carry` RW) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Analytic Loewner Engine, Tilted-Ray Welding, $\mathrm{SLE}_\kappa$ Round-Trip & Mirror Duality (`[P0]`, `[P1a]`, `[C]`):** First-principles vertical-slit zipper inversion $g_k(z) = x_k + \sqrt{(z - x_k)^2 + y_k^2}$ ($\Delta\mathrm{hcap}_k = y_k^2/2$, $\Delta t_k = y_k^2/4$) certifies the vertical slit (`max_err = 4.441e-14`), exact Kager–Nienhuis–Kadanoff tilted-ray driving $c(\alpha) = 2(1-2\alpha)/\sqrt{\alpha(1-\alpha)}$ (`max_err = 3.938e-05`), exact Schwarz–Christoffel welding ratio $\varphi_+/|\varphi_-| = (1-\alpha)/\alpha$ (`max_err = 8.976e-05`), exact unit-ray capacity $\frac{1}{2}\alpha^{1-2\alpha}(1-\alpha)^{2\alpha-1}$ (`max_err = 5.344e-06`), exact forward–backward $\mathrm{SLE}_\kappa$ round-trip for $\kappa \in \{2, 4, 6\}$ (`max|U_rec - U_in| = 1.030e-13`, $\hat{\kappa}_{\mathrm{QV}} = 1.984, 3.985, 6.008$), Schramm's left-passage formula $P_4(\phi) = 1 - \phi/\pi$ across `7` angles (`N = 10,000`/angle, `max_err = 0.0099`, `max_z = 2.09`), and exact mirror-reflection duality (`0.000e+00` across `65` asymmetric slits).
   - **Exact $2$-Adic & Prime-Affine Chordal-Slit Loewner Rigidity (`[P1b]`, `[C]`, `[R]`):** By Terras–Lagarias–Bernstein bijectivity on $\mathbb{Z}/2^k\mathbb{Z}$ ($k = 4..10$), the entire $2$-adic parity-walk Loewner capacity, diffusivity, driving, and conformal-welding distribution is **100% $(q, d)$-invariant** across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`; `bij_errs = 0`, `max_5map_diff = 7.105e-14`), with exact zero signed mean $\mathbb{E}[U(T)] = \mathbb{E}[\ln(\varphi_+/|\varphi_-|)] = 0$ (`3.938e-16`). On prime-affine Legendre-character walks across all `12` primes $p \in [11, 53]$, the affine conjugacy $\psi_d(r) \equiv d r \pmod p$ combines with `[P1a]` mirror-reflection duality to lock every mirror-even Loewner invariant **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`, `pa_pt_errs = 0`, `max_rel_diff = 9.462e-16`), while signed odd invariants obey the exact quadratic-reciprocity law $\mathcal{O}_{q,d,p} = \left(\frac{d}{p}\right)\mathcal{O}_{q,1,p}$ (`3.120e-16`), and Abelian degeneration $3x + p$ separates cleanly.
   - **Bulk High-Altitude Chordal Slits & Exact Sturmian $\mathrm{SLE}_0$ Barycenter Collapse (`[P2]`, `[C]`, `[R]`):** Over `N = 2,000` independent length-$T = 64$ slits per ensemble from exact `512`-bit odd starts in `1024`-bit registers (`12` ensembles, `0` overflows, `MinBits >= 406`), **Theorem `[P2]`** proves that the centered Sturmian MSB-carry slit stays strictly inside $|\mathrm{Re}(\gamma_n^{\mathrm{carry}})| < 1$ (`0` violations across `768,000` steps of the `6` `3x+d` maps, `max|X| = 0.99699`), forcing the exact harmonic-measure Loewner barycenter bound $|\bar{U}_T| = |a_2/\mathrm{hcap}| < 1$ (`0` violations across `12,000` slits, `max|\bar{U}| = 0.50421`) and hyper-rigid $\mathrm{SLE}_0$ collapse **$\mathrm{Var}(\bar{U}_T)/\mathrm{hcap} = O(1/T^2)$** and **$\mathrm{Var}(\ln(\varphi_+/|\varphi_-|)) = O(1/T^2)$** — achieving **`121.9x`** suppression in $\mathrm{Var}(\bar{U}_T)$ (`622.7x` at $T = 256$) and **`78.3x`** suppression in $\mathrm{Var}(\ln(\varphi_+/|\varphi_-|))$ (`371.0x` at $T = 256$) relative to rate-matched `IID-Carry` RW. Conformal square-root tip magnification also reveals a clean two-sided autocorrelation signature: positive lag-1 persistence (`SyncVM3(0.25)`) inflates macroscopic valuation-slit variance `1.50x` (`Var(U): 332.45 vs 222.14`) while lowering microscopic $\hat{\kappa}_{\mathrm{QV}}$ `0.83x` (`0.9479 vs 1.1447`), whereas negative Sturmian lag-1 correlation crushes macroscopic $\mathrm{Var}(\bar{U})$ `121.9x` while raising microscopic $\hat{\kappa}_{\mathrm{QV}}$ (`0.3659 vs 0.2681`). Despite sharp sensitivity to `SyncVM3(0.25)`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$ (exact $\mathrm{SLE}_0$ vertical slit $\mathrm{hcap} = 2048.00, \hat{\kappa}_{\mathrm{QV}} = 0$), and `IID-Carry` RW, all six `3x+d` maps remain **100% bulk $d$-blind** across every Loewner and conformal-welding observable (`6`-map carry `hcap` spread `0.034`, `kap_QV` spread `0.00019`).
   - **Real-Cycle Vervaat Chordal-Slit Loewner / Welding Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$, empty negative-$d$ `3x+d` Stratum A), all `8` canonical Vervaat Loewner / $\mathrm{SLE}$ / conformal-welding observables pass exact arrangement sensitivity (`8/8` shift strictly on the test permutation pair; `403–413 / 413` active vs $\mathcal{P}(\mathbf{v})$), exact tube & sign bounds (`0 / 212,932` violations of $0 \le \bar{U} \le 1$ and $\varphi_- < 0 < \varphi_+$), and **bit-exact cyclic-rotation invariance** across all **`6,017` non-trivial shifts** (`rot_errs = 0`, `max_rot_diff = 0.0e+00`). Across all **`128`** disjoint `(stratum x observable x null)` cells (`R = 250`/cycle), **`0 / 128`** pass the $\alpha = 0.01$ Bonferroni threshold `3.57`: global disjoint `max |Z| = 2.79` vs $\mathcal{P}(\mathbf{v})$ and `2.62` vs $\mathcal{G}(L, S)$, while pooled Collatz-relevant `3x+d ALL StratB` (`N = 120`) lies completely inside `[-1.16, +0.88]` vs $\mathcal{P}(\mathbf{v})$ and `[-1.08, +0.54]` vs $\mathcal{G}(L, S)$.

2. **Summary of Proved Theorems (`[P0]`, `[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P0** | `[P][C]` | Exact Conformal-Welding Sign Theorem ($\varphi_- < 0 < \varphi_+$ for every hull anchored at $0$) & Exact Harmonic-Measure Loewner Barycenter Enclosure ($|\bar{U}_T| = |a_2(K_T)/\mathrm{hcap}(K_T)| \le \max_{z \in K_T} |\mathrm{Re}(z)|$, holding identically for both continuous hulls and discrete vertical-slit zippers). | `0` violations across all tilted rays (`inst1`), `12,000` Sturmian slits (`inst2`, `max|\bar{U}| = 0.50421`), and `212,932` cycle slits (`inst3`, `0 <= U_bar <= 1`). |
| **P1a** | `[P][C]` | Exact analytic Loewner benchmarks (vertical slit, Schwarz–Christoffel tilted ray $c(\alpha) = 2(1-2\alpha)/\sqrt{\alpha(1-\alpha)}$, welding ratio $(1-\alpha)/\alpha$, capacity $\frac{1}{2}\alpha^{1-2\alpha}(1-\alpha)^{2\alpha-1}$), forward–backward zipper round-trip identity, 3-line Itô martingale proof of Schramm's $P_4(\phi) = 1 - \phi/\pi$, and exact mirror-reflection duality. | Vertical `4.44e-14`; tilted `c(a)` `3.94e-5`, weld `8.98e-5`, `hcap` `5.34e-6`; round-trip `1.03e-13`; Schramm `max_err = 0.0099` (`max_z = 2.09`); mirror `0.00e+00`. |
| **P1b** | `[P][C]` | Exact $2$-adic depth-$k$ $(q,d)$-invariance across all odd $(q,d)$ (`5` maps) with exact mirror-zero signed means; exact prime-affine conjugacy $\psi_d(r) = dr \bmod p$ + mirror duality forcing $100\%$ $d$-invariance of mirror-even Loewner invariants (`3x+1 == 3x-1 == 3x+5`) and exact Legendre sign law $\mathcal{O}_{q,d,p} = (d/p)\mathcal{O}_{q,1,p}$. | `bij_errs = 0`, `5`-map `diff = 7.11e-14`, zero-mean `3.94e-16` ($k=4..10$); `pa_pt_errs = 0`, `3`-map rel `diff = 9.46e-16`, QR sign `err = 3.12e-16` ($12$ primes). |
| **P2** | `[P][C]` | Exact Sturmian MSB-carry tube confinement ($|X_n^{\mathrm{carry}}| < 1$) implies exact Loewner barycenter collapse $|\bar{U}_T| < 1$, $\mathrm{Var}(\bar{U}_T)/\mathrm{hcap} = O(1/T^2) \to 0$, $\mathrm{Var}(\ln(\varphi_+/|\varphi_-|)) = O(1/T^2)$ (vs $\Theta(1/T)$ on `IID-Carry` RW), exact $\mathrm{SLE}_0$ collapse on $\mathbb{F}_2[t]$, and $100\%$ bulk $d$-blindness on `3x+d`. | `0` tube/`U_bar` viols across `12,000` `3x+d` slits; `121.9x` (`T=64`) to `622.7x` (`T=256`) `Var(Ub)` suppression; `F_2[t]` exact `0`; `SyncVM3` `1.50x` `Var(U)` / `0.83x` `kap_QV`. |
| **P3** | `[P][C]` | Canonical Vervaat chordal-slit lift $z_j = (\widetilde{W}_j / R) + i(j/L)$ is strictly simple in $[0,1]\times(0,1]$, obeys $0 \le \bar{U} \le 1$ and $\varphi_- < 0 < \varphi_+$, is bit-exact cyclic-rotation invariant across all `8` Loewner/welding observables, and is strictly arrangement-sensitive. | `8/8` test shifts (`403–413/413` active); `0/6,017` rotation errs (`0.0e+00`); `0/212,932` Vervaat/tube errs; `0/128` Bonferroni hits (`3x+d StratB` `max|Z| = 1.16`). |

---

## 1. Exact Chordal Loewner Zipper, Conformal-Welding Sign Theorem & Harmonic-Measure Barycenter Enclosure (`[P0]`, `[C]`)

In the upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}(z) > 0\}$, the chordal Loewner differential equation driven by a real function $U_t$ is
$$\partial_t g_t(z) = \frac{2}{g_t(z) - U_t}, \qquad g_0(z) = z, \qquad g_t(z) = z + \frac{2t}{z} + \frac{a_2(t)}{z^2} + O(z^{-3}) \quad (z \to \infty),$$
where $\mathrm{hcap}(K_t) = 2t$ is the half-plane capacity of the hull $K_t$. For an elementary vertical slit $[x_k, x_k + i y_k]$ ($x_k \in \mathbb{R}$, $y_k > 0$), the unique hydrodynamically normalized conformal map $g_k : \mathbb{H} \setminus [x_k, x_k + i y_k] \to \mathbb{H}$ and its inverse $f_k = g_k^{-1}$ are
$$g_k(z) = x_k + \sqrt{(z - x_k)^2 + y_k^2}, \qquad f_k(w) = x_k + \sqrt{(w - x_k)^2 - y_k^2},$$
with branch $\mathrm{Im}\sqrt{\zeta} \ge 0$ and $\mathrm{sgn}(\mathrm{Re}\sqrt{\zeta}) = \mathrm{sgn}(\mathrm{Re}(z - x_k))$, exact half-plane capacity increment $\Delta\mathrm{hcap}_k = y_k^2 / 2$, exact Loewner time increment $\Delta t_k = y_k^2 / 4$, and driving sample $U_k = x_k$. Given a discrete simple curve anchored at $z_0 = 0$ with vertices $z_1, \dots, z_M \in \mathbb{H}$, vertical-slit zipper inversion iteratively sets $x_k + i y_k = w_k^{(k-1)}$, updates $w_j^{(k)} = g_k(w_j^{(k-1)})$ ($j > k$), and tracks the conformal welding endpoints of $0^\pm$ starting from $\varphi_-^{(0)} = \varphi_+^{(0)} = 0$ via
$$\varphi_-^{(k)} = x_k - \sqrt{(\varphi_-^{(k-1)} - x_k)^2 + y_k^2}, \qquad \varphi_+^{(k)} = x_k + \sqrt{(\varphi_+^{(k-1)} - x_k)^2 + y_k^2}.$$

**Proposition `[P0]` (Exact Conformal-Welding Sign Theorem & Harmonic-Measure Loewner Barycenter Enclosure):**
1. **Strict Welding Separation ($\varphi_- < 0 < \varphi_+$):** For every compact $\mathbb{H}$-hull $K$ with $0 \in \overline{K}$ (and identically at every step $k \ge 1$ of the vertical-slit zipper above), the conformal welding images $\varphi_- = g_K(0^-)$ and $\varphi_+ = g_K(0^+)$ satisfy $\varphi_- < 0 < \varphi_+$ strictly.
2. **Exact Harmonic-Measure Barycenter Enclosure:** Let $\bar{U}_T = \frac{1}{T}\int_0^T U_s\, ds$ for a continuous Loewner flow (or $\bar{U}_M = \frac{1}{T_M}\sum_{k=1}^M U_k \Delta t_k$ for the discrete vertical-slit zipper hull $K_M$). Then $a_2(K_T) = \mathrm{hcap}(K_T)\,\bar{U}_T$ **identically** in both continuous and discrete settings, and
   $$\left|\bar{U}_T\right| = \frac{|a_2(K_T)|}{\mathrm{hcap}(K_T)} \le \max_{z \in K_T} |\mathrm{Re}(z)|.$$

**Proof `[P0]`:**  
(1) For any compact $\mathbb{H}$-hull $K$ with $0 \in \overline{K}$, $h(w) = f_K(w) - w$ ($f_K = g_K^{-1}$) is holomorphic on $\mathbb{H}$, vanishes at $\infty$, and has boundary imaginary part $\mathrm{Im}(f_K(s)) \ge 0$ supported on $[\varphi_-, \varphi_+]$ (strictly positive on $(\varphi_-, \varphi_+)$). By the Poisson–Herglotz representation,
$$f_K(w) - w = \frac{1}{\pi}\int_{\varphi_-}^{\varphi_+} \frac{\mathrm{Im}(f_K(s))}{s - w}\, ds.$$
Letting $w \downarrow \varphi_+$ gives $0 - \varphi_+ < 0 \implies \varphi_+ > 0$; letting $w \uparrow \varphi_-$ gives $0 - \varphi_- > 0 \implies \varphi_- < 0$. In the discrete vertical-slit zipper, $y_1 > 0$ gives $\varphi_-^{(1)} = x_1 - \sqrt{x_1^2 + y_1^2} < 0 < x_1 + \sqrt{x_1^2 + y_1^2} = \varphi_+^{(1)}$, and inductively $\varphi_-^{(k)} < x_k - |x_k - \varphi_-^{(k-1)}| \le \varphi_-^{(k-1)} < 0 < \varphi_+^{(k-1)} \le x_k + |\varphi_+^{(k-1)} - x_k| < \varphi_+^{(k)}$.  
(2) Expanding $\partial_t g_t(z) = \frac{2}{g_t(z) - U_t} = \frac{2}{z} + \frac{2 U_t}{z^2} + O(z^{-3})$ yields $\dot{a}_2(t) = 2 U_t$, hence $a_2(T) = 2\int_0^T U_s\, ds = \mathrm{hcap}(K_T)\,\bar{U}_T$. For the discrete zipper, each elementary map expands as $g_k(w) = w + \frac{c_k}{w} + \frac{x_k c_k}{w^2} + O(w^{-3})$ ($c_k = y_k^2/2 = 2\Delta t_k$), and composing $G_k = g_k \circ G_{k-1}$ preserves exact additivity of both $z^{-1}$ and $z^{-2}$ coefficients: $C_M = \sum c_k = \mathrm{hcap}(K_M)$ and $A_M = \sum x_k c_k = \mathrm{hcap}(K_M)\,\bar{U}_M$. Next, consider the bounded harmonic function $H(z) = \mathrm{Im}(g_K(z)^2 - z^2)$ on $\mathbb{H} \setminus K$. Since $g_K(z)^2 = z^2 + 2\,\mathrm{hcap}(K) + \frac{2 a_2(K)}{z} + O(z^{-2})$, evaluating at $z = i y \to i\infty$ gives $H(i y) = -\frac{2 a_2(K)}{y} + O(y^{-2})$. On $\mathbb{R} \setminus K$, $H \equiv 0$; on $K$, $g_K(z) \in \mathbb{R}$, so $H(z) = -\mathrm{Im}(z^2) = -2\,\mathrm{Re}(z)\,\mathrm{Im}(z)$. Stopping planar Brownian motion $B_s$ at $\tau_K = \inf\{s : B_s \in \mathbb{R} \cup K\}$ yields
$$a_2(K) = \lim_{y \to \infty} y\,\mathbb{E}^{iy}\!\left[\mathrm{Re}(B_{\tau_K})\,\mathrm{Im}(B_{\tau_K})\right], \qquad \mathrm{hcap}(K) = \lim_{y \to \infty} y\,\mathbb{E}^{iy}\!\left[\mathrm{Im}(B_{\tau_K})\right].$$
Since $\mathrm{Im}(B_{\tau_K}) \ge 0$ everywhere on $\mathbb{H}$, $|a_2(K)| \le (\max_{z \in K} |\mathrm{Re}(z)|)\,\mathrm{hcap}(K)$, giving $|\bar{U}_T| \le \max_{z \in K_T} |\mathrm{Re}(z)|$. $\blacksquare$

---

## 2. Instrument 1 — Analytic Loewner Benchmarks, $\mathrm{SLE}_\kappa$ Round-Trip, Schramm Left-Passage & $2$-Adic / Prime-Affine Rigidity (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact Analytic Loewner Benchmarks, Forward–Backward Round-Trip, Schramm Left-Passage at $\kappa = 4$ & Mirror-Reflection Duality):**
1. **Vertical Slit $[0, i h]$:** For every partition $0 < h_1 < \dots < h_M = h$, vertical-slit zipper inversion telescopes identically to $\mathrm{hcap} = h^2/2$, $U(t) \equiv 0$, $\varphi_+ = -\varphi_- = h$, $\ln(\varphi_+/|\varphi_-|) = 0$, and normalized welding spread $(\varphi_+ + |\varphi_-|)/(2\sqrt{2\,\mathrm{hcap}}) = 1$.
2. **Kager–Nienhuis–Kadanoff Tilted Ray $[0, e^{i\alpha\pi}]$ ($\alpha \in (0, 1)$):** The Schwarz–Christoffel map $f_t(w) = (w - \varphi_-)^{1-\alpha}(w - \varphi_+)^\alpha$ satisfies hydrodynamic normalization $f_t(w) = w - \frac{2t}{w} + O(w^{-2})$ and the reverse Loewner PDE $\partial_t f_t = -2 f'_t/(w - U_t)$ iff $\varphi_-(t) = -\alpha C\sqrt{t}$, $\varphi_+(t) = (1-\alpha)C\sqrt{t}$ with $C = 2/\sqrt{\alpha(1-\alpha)}$, yielding exact closed forms:
   $$\frac{U(t)}{\sqrt{t}} = c(\alpha) = \frac{2(1 - 2\alpha)}{\sqrt{\alpha(1 - \alpha)}}, \qquad \frac{\varphi_+}{|\varphi_-|} = \frac{1 - \alpha}{\alpha}, \qquad \frac{\varphi_+ + |\varphi_-|}{2\sqrt{2\,\mathrm{hcap}}} = \frac{1}{2\sqrt{\alpha(1 - \alpha)}},$$
   and exact unit-ray capacity $\mathrm{hcap}([0, e^{i\alpha\pi}]) = \frac{1}{2}\alpha^{1-2\alpha}(1-\alpha)^{2\alpha-1}$.
3. **Forward–Backward Round-Trip & Schramm Left-Passage at $\kappa = 4$:** Since $g_k \circ f_k = \mathrm{id}_{\mathbb{H}}$, forward vertical-slit generation $z_k = (f_1 \circ \dots \circ f_k)(U_k)$ followed by backward zipper inversion recovers $(U_k, y_k, \Delta t_k)$ identically. For chordal $\mathrm{SLE}_4$ ($U_t = 2 B_t$), $Z_t = g_t(e^{i\phi}) - U_t$ satisfies $d(\ln Z_t) = \frac{4-\kappa}{2 Z_t^2} dt - \frac{\sqrt{\kappa}}{Z_t} dB_t = -\frac{2}{Z_t} dB_t$, so $\Theta_t = \arg(Z_t) \in (0, \pi)$ is an exact bounded martingale with $\Theta_\infty \in \{0, \pi\}$ ($\Theta_\infty = 0 \iff \gamma$ passes left of $e^{i\phi}$); Optional Stopping gives $P_4(\phi) = 1 - \phi/\pi$.
4. **Exact Mirror-Reflection Duality:** For $-\bar{\gamma} = (-\bar{z}_1, \dots, -\bar{z}_M)$, $\sqrt{\bar{\zeta}} = -\overline{\sqrt{\zeta}}$ implies $g'_k(-\bar{z}) = -\overline{g_k(z)}$ inductively, forcing $U(-\bar{\gamma}; t_k) = -U(\gamma; t_k)$, $\mathrm{hcap}(-\bar{\gamma}) = \mathrm{hcap}(\gamma)$, $\varphi_\pm(-\bar{\gamma}) = -\varphi_\mp(\gamma)$, $\hat{\kappa}_{\mathrm{QV}}(-\bar{\gamma}) = \hat{\kappa}_{\mathrm{QV}}(\gamma)$, $\ln(\varphi'_+/|\varphi'_-|) = -\ln(\varphi_+/|\varphi_-|)$, and identical welding spread.

**Proof `[P1a]`:**  
(1) Directly by induction: $g_k(i y) = i\sqrt{y^2 - y_k^2}$ preserves $x_k = 0$ and telescopes $\sum_{k=1}^M y_k^2 = h^2$ and $(\varphi_\pm^{(M)})^2 = \sum y_k^2 = h^2$.  
(2) Expanding $\ln(f_t(w)/w) = -\frac{(1-\alpha)\varphi_- + \alpha\varphi_+}{w} - \frac{(1-\alpha)\varphi_-^2 + \alpha\varphi_+^2}{2 w^2} + O(w^{-3})$ gives zero constant term iff $(1-\alpha)\varphi_- + \alpha\varphi_+ = 0 \iff \varphi_+/|\varphi_-| = (1-\alpha)/\alpha$. Setting $\varphi_- = -\alpha C\sqrt{t}$, $\varphi_+ = (1-\alpha)C\sqrt{t}$ maximizes $|f_t(w)|$ on $(\varphi_-, \varphi_+)$ at $U_t = (1-\alpha)\varphi_+ + \alpha\varphi_- = (1-2\alpha)C\sqrt{t}$, gives $\mathrm{hcap} = \frac{1}{2}\alpha(1-\alpha)C^2 t$, and yields $\frac{\partial_t f_t}{f_t} = \frac{-\alpha(1-\alpha)C^2}{2(w-\varphi_-)(w-\varphi_+)}$ vs $-\frac{2}{w-U_t}\frac{f'_t}{f_t} = \frac{-2}{(w-\varphi_-)(w-\varphi_+)}$; equating gives $C = 2/\sqrt{\alpha(1-\alpha)}$ and $\mathrm{hcap} = 2t$. Setting unit tip length $|f_t(U_t)| = (1-\alpha)^{1-\alpha}\alpha^\alpha C\sqrt{t} = 1$ yields $\mathrm{hcap}([0, e^{i\alpha\pi}]) = \frac{1}{2}\alpha^{1-2\alpha}(1-\alpha)^{2\alpha-1}$ and spread $\frac{C\sqrt{t}}{2\sqrt{4t}} = \frac{1}{2\sqrt{\alpha(1-\alpha)}}$.  
(3) Induction on $k$ gives $w_k^{(k-1)} = (g_{k-1} \circ \dots \circ g_1)(f_1 \circ \dots \circ f_k(U_k)) = f_k(U_k) = U_k + i y_k$; the Itô calculation for $\ln Z_t$ directly gives $P_4(\phi) = 1 - \mathbb{E}[\Theta_\infty]/\pi = 1 - \phi/\pi$.  
(4) Follows immediately by induction from $(-\bar{z} + x_k)^2 + y_k^2 = \overline{(z - x_k)^2 + y_k^2}$ and $\sqrt{\bar{\zeta}} = -\overline{\sqrt{\zeta}}$. $\blacksquare$

**Theorem `[P1b]` (Exact $2$-Adic & Prime-Affine Chordal-Slit Loewner Rigidity):**
1. **$2$-Adic Depth-$k$ Parity-Walk Rigidity (`5` Maps):** For any odd $q \ge 3$, odd $d$, and $k \ge 4$, embed each $x \in \mathbb{Z}/2^k\mathbb{Z}$ via its compressed parity vector $\mathbf{b}_k^{(q,d)}(x) \in \{0, 1\}^k$ as the simple chordal slit $\gamma_n(x) = (\sum_{j=0}^{n-1}(2 b_j - 1),\; n) \in \mathbb{H}$ ($n = 1..k$). By the Terras–Lagarias–Bernstein bijection $\mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0, 1\}^k$ (and $(\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\sim} \{1\} \times \{0, 1\}^{k-1}$), the multiset of slits is **identically independent of $(q, d)$**, locking every Loewner and conformal-welding statistic **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`. Moreover, bitwise complementation $\mathbf{b} \mapsto \mathbf{1} - \mathbf{b}$ induces $\gamma \mapsto -\bar{\gamma}$, forcing $\mathbb{E}[U(T)] \equiv \mathbb{E}[\ln(\varphi_+/|\varphi_-|)] \equiv 0$ on $\mathbb{Z}/2^k\mathbb{Z}$.
2. **Prime-Affine Legendre-Character Conjugacy (`3x+1 == 3x-1 == 3x+5`):** For any prime $p \ge 11$ ($p \nmid q$, $p \nmid d$) and any deterministic branch schedule $(v_j)_{j=0}^{M-1}$, define $r_{j+1} = (q r_j + d) 2^{-v_j} \bmod p$ and embed $\gamma_n^{(q,d,p)}(r_0) = (\sum_{j=0}^{n-1} \chi_p(r_j),\; n) \in \mathbb{H}$, where $\chi_p(r) = \left(\frac{r}{p}\right)$ is the Legendre symbol. The bijection $\psi_d(r) = d r \bmod p$ satisfies $r_j^{(q,d)}(\psi_d(r_0)) \equiv d\, r_j^{(q,1)}(r_0) \pmod p$ for all $j$, hence $\chi_p(r_j^{(q,d)}(\psi_d(r_0))) = \left(\frac{d}{p}\right)\chi_p(r_j^{(q,1)}(r_0))$. By `[P1a]` Mirror-Reflection Duality, every mirror-even Loewner invariant ($\mathrm{hcap}, \hat{\kappa}_{\mathrm{QV}}, |U(T)|, \mathrm{range}(U), \text{spread}, |\ln(\varphi_+/|\varphi_-|)|$) is **100% $d$-invariant** for all $p \nmid d$, while every mirror-odd invariant ($U(T)$, $\ln(\varphi_+/|\varphi_-|)$) satisfies the exact quadratic-reciprocity sign law $\mathcal{O}_{q,d,p} = \left(\frac{d}{p}\right)\mathcal{O}_{q,1,p}$. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst1_loewner_core.c`, `3.252 s`, `0` Failures)

- **Vertical Slit `[P1a-1]` ($h \in \{1, 2, 5\}$, $M \in \{1, 50, 500\}$):** `max_err = 4.441e-14` (`<= 1e-13`), `U_max = 0.00e+00`, `spread = 1.000000000000`.
- **Mirror-Reflection Duality `[P1a-4]` (`65` asymmetric slits):** `max|U(-conj)+U| = 0.000e+00`, `max|dhcap| = 0.000e+00`, `max|phi_pm+phi_mp| = 0.000e+00`, `max|dkappa| = 0.000e+00`.

**Table 1A — Kager–Nienhuis–Kadanoff Tilted Ray $[0, e^{i\alpha\pi}]$ (`[P1a-2]`, $M = 2{,}000$, Capacity-Uniform):**

| $\alpha$ | $U/\sqrt{\bar{t}}$ (Exact $c(\alpha)$) | Err | $\varphi_+/|\varphi_-|$ (Exact $\frac{1-\alpha}{\alpha}$) | Err | $\mathrm{hcap}$ (Err) | Spread (Err) | $\|\bar{U}\| \le \|\cos\alpha\pi\|$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1/4` | `+2.309440` (`+2.309401`) | `3.94e-05` | `3.000090` (`3.000000`) | `8.98e-05` | `0.288670` (`5.34e-06`) | `1.154704` (`3.55e-06`) | `0.58493 <= 0.70711` |
| `1/3` | `+1.414231` (`+1.414214`) | `1.74e-05` | `2.000028` (`2.000000`) | `2.75e-05` | `0.396848` (`2.63e-06`) | `1.060661` (`9.90e-07`) | `0.41998 <= 0.50000` |
| `1/2` | `+0.000000` (`+0.000000`) | `1.56e-16` | `1.000000` (`1.000000`) | `2.22e-16` | `0.500000` (`3.77e-15`) | `1.000000` (`0.00e+00`) | `0.00000 <= 0.00000` |
| `2/3` | `-1.414231` (`-1.414214`) | `1.74e-05` | `0.499993` (`0.500000`) | `6.89e-06` | `0.396848` (`2.63e-06`) | `1.060661` (`9.90e-07`) | `0.41998 <= 0.50000` |
| `3/4` | `-2.309440` (`-2.309401`) | `3.94e-05` | `0.333323` (`0.333333`) | `9.97e-06` | `0.288670` (`5.34e-06`) | `1.154704` (`3.55e-06`) | `0.58493 <= 0.70711` |

**Table 1B — Forward–Backward Synthetic $\mathrm{SLE}_\kappa$ Round-Trip (`M = 256`, `N = 200`/$\kappa$) & Schramm Left-Passage at $\kappa = 4$ (`N = 10,000`/Angle):**
- **Round-Trip (`[P1a-3a]`):** $\kappa = 2.0$: `max|U_rec-U_in| = 6.795e-14`, `max|hcap-2| = 5.995e-15`, $\hat{\kappa}_{\mathrm{QV}} = 1.9838 \pm 0.0122$ (`0.81%`); $\kappa = 4.0$: `1.030e-13`, `4.663e-15`, $3.9853 \pm 0.0252$ (`0.37%`); $\kappa = 6.0$: `6.128e-14`, `5.329e-15`, $6.0075 \pm 0.0382$ (`0.12%`).
- **Schramm Left-Passage at $\kappa = 4$ (`[P1a-3b]`, `0` undecided across `70,000` paths):**

| Angle $\phi$ | $\pi/6$ | $\pi/4$ | $\pi/3$ | $\pi/2$ | $2\pi/3$ | $3\pi/4$ | $5\pi/6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact $P_4(\phi) = 1 - \phi/\pi$ | `0.8333` | `0.7500` | `0.6667` | `0.5000` | `0.3333` | `0.2500` | `0.1667` |
| Empirical $\hat{P}_4(\phi)$ | `0.8372` | `0.7553` | `0.6568` | `0.5019` | `0.3271` | `0.2495` | `0.1657` |
| Error ($z$-score) | `0.0039` (`1.04`) | `0.0053` (`1.22`) | `0.0099` (`2.09`) | `0.0019` (`0.38`) | `0.0062` (`1.32`) | `0.0005` (`0.12`) | `0.0010` (`0.26`) |

**Table 1C — $2$-Adic Depth-$k$ Parity-Walk Loewner Rigidity (`[P1b-1]`, `5` Maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `bij_errs = 0`):**

| $k$ | $2^k$ | $\mathbb{E}[\mathrm{hcap}]$ | $\mathbb{E}[\hat{\kappa}_{\mathrm{QV}}]$ | $\mathbb{E}[\|U(T)\|]$ | $\mathbb{E}[\mathrm{range}(U)]$ | $\mathbb{E}[\text{spread}]$ | $\mathbb{E}[\|\ln(\varphi_+/\|\varphi_-\|)\|]$ | Max 5-Map Diff (`full` / `odd`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 16 | `8.6589` | `1.36687` | `1.83550` | `2.49888` | `1.10818` | `0.53451` | `2.22e-16` / `4.44e-16` |
| 6 | 64 | `19.4587` | `1.16849` | `2.36742` | `3.63988` | `1.07882` | `0.42642` | `1.42e-14` / `3.55e-15` |
| 8 | 256 | `34.4499` | `1.08140` | `2.80219` | `4.65589` | `1.06350` | `0.36563` | `1.42e-14` / `1.42e-14` |
| 10 | 1024 | `53.5967` | `1.03380` | `3.17717` | `5.60308` | `1.05385` | `0.32633` | `7.11e-14` / `7.11e-15` |

*(Mirror-zero signed means across all $k = 4..10$ and all `5` maps: `max_sym_zero_mean = 3.938e-16`.)*

**Table 1D — Prime-Affine Legendre-Character Slit Rigidity (`[P1b-2]`, `12` Primes $p \in [11, 53]$, $M = 24$, `pa_pt_errs = 0`):**

| $p$ | `3x+1 == 3x-1 == 3x+5` $\mathrm{hcap}$ | $\hat{\kappa}_{\mathrm{QV}}$ | $\|U(T)\|$ | Spread | 3-Map Rel Diff | QR Sign Err | Abelian `3x+p` ($\mathrm{hcap}$, $\hat{\kappa}_{\mathrm{QV}}$) |
|---:|---:|---:|---:|---:|---:|---:|---|
| 11 | `303.943` | `0.7753` | `3.9634` | `1.0335` | `3.74e-16` | `1.39e-16` | (`294.080`, `1.2580`) |
| 17 | `301.992` | `0.8669` | `4.0947` | `1.0255` | `2.17e-16` | `7.63e-17` | (`294.295`, `1.3024`) |
| 23 | `300.902` | `0.9391` | `3.0955` | `1.0229` | `4.34e-16` | `1.35e-16` | (`329.031`, `0.2059`) |
| 31 | `301.635` | `0.9138` | `4.1105` | `1.0242` | `2.22e-16` | `1.57e-16` | (`294.473`, `1.3392`) |
| 43 | `301.592` | `0.9400` | `4.6932` | `1.0243` | `9.46e-16` | `1.23e-16` | (`329.899`, `0.2103`) |
| 53 | `301.875` | `0.9374` | `3.7835` | `1.0251` | `4.99e-16` | `1.26e-16` | (`330.087`, `0.2112`) |

*(All `12` primes $p \in [11, 53]$: `max_3map_even_rel_diff = 9.462e-16`, `max_QR_sign_err = 3.120e-16`, `pa_pt_errs = 0`.)*

---

## 3. Instrument 2 — Bulk High-Altitude Chordal Loewner Slits & Exact Sturmian $\mathrm{SLE}_0$ Barycenter Collapse (`[P2]`, `[C]`, `[R]`)

### 3.1 Proved Structural Theorem (`[P2]`)

**Theorem `[P2]` (Exact Sturmian $\mathrm{SLE}_0$ Sub-Diffusive Loewner Barycenter Collapse & Bulk $d$-Blindness):**  
Along any high-altitude Syracuse orbit $x_{j+1} = (q x_j + d)/2^{v_j}$ ($x_j \gg T|d|$, odd $q \ge 3$), let $b(x) = \lfloor \log_2 x \rfloor$, $m_j = \{\log_2 x_j\} \in [0, 1)$, and $c_j = b(q x_j + d) - b(x_j) \in \{\lfloor \log_2 q \rfloor, \lfloor \log_2 q \rfloor + 1\}$. Consider the centered Sturmian MSB-carry chordal slit $\gamma_n^{\mathrm{carry}} = (X_n^{\mathrm{carry}}, n) \in \mathbb{H}$ ($n = 1, \dots, T$) with $X_n^{\mathrm{carry}} = \sum_{j=0}^{n-1}(c_j - \log_2 q)$. Then:
1. **Exact Vertical-Tube Confinement & Loewner Barycenter $\mathrm{SLE}_0$ Collapse ($O(1/T^2)$):** Telescoping $b(x_{j+1}) - b(x_j) = c_j - v_j$ against $\log_2 x_{j+1} - \log_2 x_j = \log_2 q - v_j + \epsilon_j$ ($\epsilon_j = \log_2(1 + d/(q x_j))$) cancels $v_j$ identically, giving
   $$X_n^{\mathrm{carry}} = m_0 - m_n + \sum_{j=0}^{n-1} \epsilon_j \in (-1, 1)$$
   whenever $\sum_{j=0}^{T-1}|\epsilon_j| < \min(m_0, 1 - m_0)$ (holding on $100\%$ of `512`-bit high-altitude orbits). Applying **Proposition `[P0]`** yields the uniform Loewner barycenter bound $|\bar{U}_T^{\mathrm{carry}}| = |a_2/\mathrm{hcap}| < 1$ for all $T \ge 1$, while $\mathrm{hcap}(\gamma_T^{\mathrm{carry}}) = \frac{1}{2}T^2 + O(T)$, forcing
   $$\frac{\mathrm{Var}(\bar{U}_T^{\mathrm{carry}})}{\mathrm{hcap}(\gamma_T^{\mathrm{carry}})} \le \frac{2}{T^2} = O\!\left(\frac{1}{T^2}\right) \to 0, \qquad \mathrm{Var}\!\left(\ln\frac{\varphi_+}{|\varphi_-|}\right) = O\!\left(\frac{1}{T^2}\right) \to 0,$$
   in stark contrast to rate-matched i.i.d. Bernoulli carry walks (`IID-Carry` RW), where $X_n = \Theta(\sqrt{n})$ produces $\mathrm{Var}(\bar{U}_T) = \Theta(T)$ and $\mathrm{Var}(\bar{U}_T)/\mathrm{hcap} = \Theta(1/T)$.
2. **Conformal Tip-Magnification Dichotomy & Exact $\mathbb{F}_2[t]$ Collapse:** Because the slit-tip map $g_{[0, iT]}(iT + \Delta z) \approx \sqrt{2T}\sqrt{i\Delta z}$ magnifies unit-scale tip steps $\Delta X_T$ by $\sqrt{T}$, Sturmian anti-correlation produces sub-diffusive endpoint scaling $\mathrm{Var}(U(T))/\mathrm{hcap} = \Theta(1/T) \to 0$ with $O(1)$ microscopic $\hat{\kappa}_{\mathrm{QV}}$ (higher than i.i.d. carry RW), whereas positive persistence (`SyncVM3(0.25)`) reverses both signs on $\gamma^{\mathrm{val}}$ (inflating macroscopic $\mathrm{Var}(U), \mathrm{Var}(\bar{U}), \mathrm{Var}(\ln(\varphi_+/|\varphi_-|))$ while reducing microscopic $\hat{\kappa}_{\mathrm{QV}}$). On carry-free $\mathbb{F}_2[t]$ ($c_j \equiv 1 = \log_2 2$), $\gamma^{\mathrm{carry}}$ collapses identically to the vertical slit $[0, iT]$ ($\mathrm{hcap} \equiv T^2/2$, $U \equiv \bar{U} \equiv \hat{\kappa}_{\mathrm{QV}} \equiv 0$).
3. **100% Bulk $d$-Blindness:** As $x_0 \to \infty$, $(v_j)$ converges in distribution to i.i.d. $\mathrm{Geom}(1/2)$ identically for all odd $(q, d)$, and $(c_j)$ converges to the pure $q$-dependent Sturmian Weyl rotation $m_{j+1} = (m_j + \log_2 q) \bmod 1$, locking all `3x+d` valuation-slit and carry-slit Loewner distributions identically independent of $d$. $\blacksquare$

### 3.2 Computational Verification (`[C]` — `inst2_bulk_sle.c`, `1.802 s`, `0` Failures)

All `12` ensembles ran `N = 2,000` independent length-$T = 64$ slits (`512`-bit odd starts in `1024`-bit registers, `0` overflows, `MinBits >= 406`, `f2t_carry_errs = 0`, **`0` Sturmian tube violations** and **`0` Loewner barycenter violations** across all `6 x 2,000 = 12,000` `3x+d` slits).

**Table 2A — Bulk Centered Valuation-Walk Slit $\gamma_n^{\mathrm{val}} = (\sum_{j=0}^{n-1}(2 - v_j),\; n)$ (`N = 2,000`, `T = 64`):**

| Ensemble | MinB | $\mathrm{hcap}$ | $\hat{\kappa}_{\mathrm{QV}}$ | $\mathrm{Var}(U)$ | $\mathrm{Var}(\bar{U})$ | $\mathrm{Var}(U)/\mathrm{hcap}$ | $\mathrm{Var}(\theta)$ | $\mathrm{Var}(\ln\frac{\varphi_+}{|\varphi_-|})$ | Spread |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 431 | `2146.09` | `1.14471` | `222.141` | `98.728` | `0.10351` | `0.54015` | `0.05400` | `1.02361` |
| `3x-1` | 434 | `2146.38` | `1.13936` | `215.326` | `96.490` | `0.10032` | `0.54018` | `0.05299` | `1.02371` |
| `3x+5` | 439 | `2145.18` | `1.13859` | `216.413` | `93.467` | `0.10088` | `0.54093` | `0.05131` | `1.02330` |
| `3x-5` | 438 | `2144.33` | `1.13279` | `204.908` | `90.002` | `0.09556` | `0.54014` | `0.04922` | `1.02326` |
| `3x+7` | 431 | `2145.55` | `1.12676` | `221.724` | `96.269` | `0.10334` | `0.53977` | `0.05305` | `1.02363` |
| `3x+11` | 443 | `2145.70` | `1.14042` | `213.829` | `96.332` | `0.09965` | `0.54361` | `0.05274` | `1.02386` |
| `5x+1` | 477 | `2144.21` | `1.13280` | `212.266` | `96.046` | `0.09899` | `0.53888` | `0.05303` | `1.02351` |
| `7x+1` | 497 | `2147.91` | `1.13632` | `240.317` | `103.689` | `0.11188` | `0.53950` | `0.05643` | `1.02417` |
| `F_2[t]` | 406 | `2145.71` | `1.14081` | `222.166` | `95.338` | `0.10354` | `0.53993` | `0.05252` | `1.02363` |
| **`SyncVM3(.25)`** | — | **`2168.93`** | **`0.94785`** | **`332.451`** | **`153.824`** | **`0.15328`** | `0.53250` | **`0.08249`** | **`1.03187`** |
| `Geom(1/2)RW` | — | `2146.23` | `1.13711` | `219.075` | `91.971` | `0.10207` | `0.54015` | `0.05048` | `1.02343` |
| `IID-CarryRW` | — | `2145.84` | `1.13168` | `231.557` | `103.934` | `0.10791` | `0.53872` | `0.05693` | `1.02411` |

**Table 2B — Bulk Centered Sturmian MSB-Carry Slit $\gamma_n^{\mathrm{carry}} = (\sum_{j=0}^{n-1}(c_j - \log_2 q),\; n)$ (`N = 2,000`, `T = 64`):**

| Ensemble | $\mathrm{hcap}$ | $\hat{\kappa}_{\mathrm{QV}}$ | $\mathrm{Var}(U)$ | $\mathrm{Var}(\bar{U})$ | $\mathrm{Var}(\bar{U})/\mathrm{hcap}$ | $\mathrm{Var}(\ln\frac{\varphi_+}{|\varphi_-|})$ | $\max\|X\|$ | $\max\|\bar{U}\|$ | Tube Viols (`X` / `Ub`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `2055.60` | `0.36594` | `4.3355` | **`0.09432`** | `4.589e-05` | `8.575e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `3x-1` | `2055.60` | `0.36592` | `4.3514` | **`0.09389`** | `4.567e-05` | `8.523e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `3x+5` | `2055.62` | `0.36602` | `4.3847` | **`0.09316`** | `4.532e-05` | `8.456e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `3x-5` | `2055.59` | `0.36604` | `4.2916` | **`0.09712`** | `4.725e-05` | `8.826e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `3x+7` | `2055.60` | `0.36585` | `4.3678` | **`0.09316`** | `4.532e-05` | `8.400e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `3x+11` | `2055.62` | `0.36599` | `4.3847` | **`0.09360`** | `4.554e-05` | `8.502e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `5x+1` | `2055.30` | **`0.31348`** | `3.8197` | `0.09089` | `4.422e-05` | `8.439e-05` | `0.99376` | `0.52832` | **`0` / `0`** |
| `7x+1` | `2054.01` | **`0.19777`** | `3.2394` | `0.08323` | `4.052e-05` | `8.131e-05` | `0.99123` | `0.52610` | **`0` / `0`** |
| **`F_2[t]`** | **`2048.00`** | **`0.00000`** | **`0.0000`** | **`0.00000`** | **`0.000e+00`** | **`0.000e+00`** | **`0.00000`** | **`0.00000`** | **`0` / `0`** |
| `SyncVM3(.25)` | `2055.66` | `0.36628` | `4.2997` | `0.09671` | `4.705e-05` | `8.802e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| `Geom(1/2)RW` | `2055.66` | `0.36616` | `4.3111` | `0.09668` | `4.703e-05` | `8.807e-05` | `0.99699` | `0.50421` | **`0` / `0`** |
| **`IID-CarryRW`** | **`2065.17`** | **`0.26814`** | **`31.5768`** | **`11.50044`** | **`5.569e-03`** | **`6.711e-03`** | **`15.56240`** | **`12.61602`** | **`2000` / `1552`** |

**Table 2C — Exact $O(1/T^2)$ Sturmian $\mathrm{SLE}_0$ Scaling Verification (`3x+1` vs `IID-CarryRW`, `N = 400`/Length):**

| $T$ | `3x+1` $\mathrm{Var}(\bar{U})$ | $\frac{\mathrm{Var}(\bar{U})}{\mathrm{hcap}}$ | $T^2 \frac{\mathrm{Var}(\bar{U})}{\mathrm{hcap}}$ | $T^2 \mathrm{Var}(\ln\frac{\varphi_+}{|\varphi_-|})$ | `IID` $\mathrm{Var}(\bar{U})$ | $\mathrm{Var}(\bar{U})$ Suppression | Welding Suppression |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | `0.09141` | `1.77e-04` | `0.1817` | `0.3561` | `6.3595` | **`69.6x`** | **`42.4x`** |
| 64 | `0.09769` | `4.75e-05` | `0.1947` | `0.3638` | `11.8090` | **`120.9x`** | **`79.1x`** |
| 128 | `0.08202` | `9.99e-06` | `0.1637` | `0.3347` | `22.0214` | **`268.5x`** | **`156.0x`** |
| 256 | `0.07681` | `2.34e-06` | `0.1534` | `0.3077` | `47.8286` | **`622.7x`** | **`371.0x`** |

*(Across all `6` `3x+d` maps at $T = 64$: valuation-slit `d_hcap = 2.05`, `d_kap = 0.01795`; carry-slit `d_hcap = 0.034`, `d_kap = 0.00019` — pure Monte Carlo noise.)*

---

## 4. Instrument 3 — Canonical Vervaat-Excursion Chordal-Slit Loewner / Welding Atlas on Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Cyclic-Rotation Invariance, Strict Simplicity, Tube Enclosure & Arrangement Sensitivity of Vervaat Chordal-Slit Loewner Invariants):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$) be any aperiodic cyclic valuation word, $W_r = r S - L\sum_{i=0}^{r-1} v_i$, and $j^* \in \arg\min_{0 \le r < L} W_r$ the unique global minimizer broken by lexicographic minimality of the rotated word $\mathbf{v}^{(r)}$. Define the canonical Vervaat excursion $\widetilde{W}_j = \sum_{i=0}^{j-1}(S - L v_{(j^* + i)\bmod L}) \ge 0$ ($j = 0..L$, $\widetilde{W}_0 = \widetilde{W}_L = 0$, $R = \max_j \widetilde{W}_j > 0$) and lift it to the chordal slit
$$z_j = \frac{\widetilde{W}_j}{R} + i \cdot \frac{j}{L} \in \mathbb{H} \qquad (j = 1, \dots, L), \qquad z_0 = 0.$$
Then:
1. **Strict Simplicity & Conformal Tube Bounds:** Because $\mathrm{Im}(z_j) = j/L$ is strictly increasing from $0$ to $1$ and $\mathrm{Re}(z_j) = \widetilde{W}_j/R \in [0, 1]$, the piecewise-linear curve $\gamma_{\mathrm{Verv}}$ is strictly simple in $[0, 1] \times [0, 1]$ with zero self-intersections, and by **Proposition `[P0]`** satisfies $0 \le \bar{U}(\gamma_{\mathrm{Verv}}) \le 1$ and $\varphi_- < 0 < \varphi_+$ identically.
2. **Bit-Exact Cyclic-Rotation Invariance & Arrangement Sensitivity:** Under any cyclic shift $\mathrm{rot}_k(\mathbf{v})$, $W_r$ shifts by a constant and $\arg\min W_r$ translates by $-k \bmod L$, preserving the lex-minimal word $\mathbf{v}^{(j^*)}$ verbatim. Consequently, all `8` vertical-slit Loewner / $\mathrm{SLE}$ / conformal-welding observables (`O1`: $\mathrm{hcap}$, `O2`: $U(T)$, `O3`: $\hat{\kappa}_{\mathrm{QV}}$, `O4`: $\mathrm{range}(U)$, `O5`: $\bar{U}$, `O6`: $\mathrm{Var}(\theta_k)$, `O7`: $\ln(\varphi_+/|\varphi_-|)$, `O8`: $(\varphi_+ + |\varphi_-|)/(2\sqrt{2\,\mathrm{hcap}})$) are **bit-exact cyclic-rotation invariant**, while genuinely sensitive to non-cyclic permutations of the multiset $\mathbf{v}$. $\blacksquare$

### 4.2 Computational Verification (`[C]` — `inst3_cycle_sle.c`, `4.553 s`, `0` Failures)

- **Primitive Cycle Atlas ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` real primitive cycles** ($\max L = 167$) — `3x+d (d>0)`: `92` StratA ($x_{\min} < d$), `41` StratB ($x_{\min} \ge d$); `3x+d (d<0)`: **`0` StratA** (exact, since $x_{\min} < |d| \implies (3x_{\min} - |d|)/2^v < x_{\min}$), `79` StratB (`120` pooled `3x+d ALL StratB`); `5x+d (d>0)`: `34` StratA, `74` StratB; `5x+d (d<0)`: `10` StratA, `21` StratB; `7x+d`: `62` (`14` StratA, `48` StratB).
- **Self-Tests (`0` Failures across `212,932` Real + Null Chordal Slits):**
  - Arrangement sensitivity on concrete permutation pair `wA = {1,2,3,4,1,2,1,3,2}` vs `wB = {1,1,2,3,4,3,2,2,1}` ($L = 9, S = 19$): **`8 / 8` observables shift strictly** (`O1: 0.7405 vs 0.7016`, `O2: -0.2633 vs -0.2848`, `O3: 4.8491 vs 3.0024`, `O4: 1.3775 vs 1.3866`, `O5: 0.4078 vs 0.3579`, `O6: 1.1496 vs 1.0053`, `O7: 0.6460 vs 0.6271`, `O8: 1.2282 vs 1.2304`). Across the `413` real cycles, `sd_P > 0` for `[413, 410, 409, 413, 408, 403, 407, 412] / 413` and `sd_G > 0` for `[413, 412, 412, 413, 412, 413, 412, 413] / 413`.
  - Bit-exact cyclic-rotation invariance across all **`6,017` non-trivial shifts**: **`rot_errs = 0`**, `max_rot_diff = [0.0e+00, ..., 0.0e+00]`.
  - Exact Vervaat & `[P0]` tube/sign bounds across all **`212,932` slits**: **`verv_errs = 0`, `tube_errs = 0`**.

**Table 3-1 — Stouffer $Z$-Scores vs Exact Aperiodic Permutation Null $\mathcal{P}(\mathbf{v})$ (`R = 250`/Cycle):**

| Stratum | $N$ | `O1`: $\mathrm{hcap}$ | `O2`: $U(T)$ | `O3`: $\hat{\kappa}_{\mathrm{QV}}$ | `O4`: $\mathrm{range}(U)$ | `O5`: $\bar{U}$ | `O6`: $\mathrm{Var}(\theta)$ | `O7`: $\ln\frac{\varphi_+}{\|\varphi_-\|}$ | `O8`: Spread |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.05` | `-0.36` | `-2.48` | `-0.25` | `+0.11` | `-1.96` | `+0.45` | `-0.82` |
| `3x+d d>0 StratB` | 41 | `-0.46` | `+0.48` | `+1.04` | `-0.60` | `-0.55` | `+1.31` | `-0.70` | `+0.43` |
| `3x+d d<0 StratB` | 79 | `+0.51` | `+0.07` | `-0.04` | `-1.00` | `+0.16` | `+0.14` | `-0.06` | `+0.29` |
| **`3x+d ALL StratB`** | **120** | **`+0.15`** | **`+0.34`** | **`+0.58`** | **`-1.16`** | **`-0.19`** | **`+0.88`** | **`-0.46`** | **`+0.49`** |
| `5x+d d>0 StratA` | 34 | `+0.60` | `-1.00` | `-0.27` | `-0.28` | `+0.50` | `-0.34` | `+1.46` | `-0.80` |
| `5x+d d>0 StratB` | 74 | `-1.30` | `-0.31` | `-1.23` | `-0.76` | `-1.16` | `-1.30` | `-0.92` | `-0.28` |
| `5x+d d<0 StratA` | 10 | `-0.33` | `+1.77` | `+0.86` | `-0.64` | `-0.57` | `+0.70` | `-1.21` | `+0.41` |
| `5x+d d<0 StratB` | 21 | `-1.45` | `+0.42` | `-2.48` | `-1.07` | `-1.13` | `-2.79` | `+0.06` | `+0.25` |
| `7x+d all` | 62 | `-1.41` | `+1.29` | `-1.16` | `-0.78` | `-1.38` | `-1.49` | `-1.62` | `-1.11` |

**Table 3-2 — Stouffer $Z$-Scores vs Exact Aperiodic Uniform Composition Null $\mathcal{G}(L, S)$ (`R = 250`/Cycle):**

| Stratum | $N$ | `O1`: $\mathrm{hcap}$ | `O2`: $U(T)$ | `O3`: $\hat{\kappa}_{\mathrm{QV}}$ | `O4`: $\mathrm{range}(U)$ | `O5`: $\bar{U}$ | `O6`: $\mathrm{Var}(\theta)$ | `O7`: $\ln\frac{\varphi_+}{\|\varphi_-\|}$ | `O8`: Spread |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.13` | `-0.56` | `-2.62` | `-0.08` | `+0.28` | `-1.36` | `+0.64` | `-0.14` |
| `3x+d d>0 StratB` | 41 | `-0.00` | `+1.12` | `+0.60` | `-0.44` | `+0.20` | `-0.48` | `-0.96` | `-0.00` |
| `3x+d d<0 StratB` | 79 | `+0.55` | `-0.14` | `-0.05` | `-1.02` | `+0.20` | `+0.14` | `+0.20` | `+0.41` |
| **`3x+d ALL StratB`** | **120** | **`+0.45`** | **`+0.54`** | **`+0.31`** | **`-1.08`** | **`+0.28`** | **`-0.16`** | **`-0.40`** | **`+0.33`** |
| `5x+d d>0 StratA` | 34 | `+1.08` | `-0.80` | `-0.51` | `+0.05` | `+1.03` | `-1.40` | `+0.86` | `-0.86` |
| `5x+d d>0 StratB` | 74 | `-1.99` | `+0.14` | `-1.94` | `-1.59` | `-1.92` | `+0.11` | `-0.20` | `-0.10` |
| `5x+d d<0 StratA` | 10 | `-0.62` | `+1.56` | `+0.35` | `-0.81` | `-0.66` | `-0.01` | `-0.62` | `-0.63` |
| `5x+d d<0 StratB` | 21 | `-1.20` | `+0.89` | `-2.24` | `-1.08` | `-0.65` | `-1.65` | `+0.16` | `+0.16` |
| `7x+d all` | 62 | `-0.86` | `-0.11` | `-1.52` | `-0.13` | `-0.91` | `-0.04` | `-0.45` | `-0.73` |

*(Across all `128` disjoint `(stratum x observable x null)` cells, $\alpha = 0.01$ Bonferroni threshold `3.57`: **`0 / 128` cells survive** — global disjoint `max |Z| = 2.79` vs $\mathcal{P}(\mathbf{v})$ and `2.62` vs $\mathcal{G}(L, S)$; pooled Collatz-relevant `3x+d ALL StratB` sits entirely inside `[-1.16, +0.88]` across all `16` observable $\times$ null pairs.)*

---

## 5. Autopsy Verdict & Elimination Filter Entry (`[R]`)

**Elimination Filter Test `472` (`C445` — Schramm–Loewner Evolution $\mathrm{SLE}_\kappa$, Exact Chordal Loewner Zipper Inversion, Half-Plane Capacity, Effective Diffusivity $\hat{\kappa}$, Winding Angle, Schramm Left-Passage Formula & Conformal Welding): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Exact Modular & Algebraic Conformal Rigidity Forces Complete $d$-Blindness (`[P1a]`, `[P1b]`, `[R]`):** Terras–Lagarias–Bernstein $2$-adic parity bijectivity renders the entire finite-depth chordal-slit Loewner and conformal-welding law **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`diff <= 7.11e-14`), while prime-affine conjugacy $\psi_d(r) = dr \bmod p$ coupled with exact mirror-reflection duality (`0.000e+00`) forces **100% $d$-invariance** (`3x+1 == 3x-1 == 3x+5`, `rel_diff <= 9.46e-16`) on all mirror-even Loewner invariants and an exact Legendre sign law $\left(\frac{d}{p}\right)$ on all mirror-odd invariants across all `12` primes $p \in [11, 53]$.
2. **Bulk Conformal Geometry Separates Controls Sharply Yet Is 100% $d$-Blind (`[P0]`, `[P2]`, `[R]`):** The Loewner zipper suite cleanly detects positive lag-1 correlation (`SyncVM3(0.25)`: `1.50x` $\mathrm{Var}(U)$ inflation + `0.83x` $\hat{\kappa}_{\mathrm{QV}}$ drop), irrational multiplier $q$ (`5x+1`/`7x+1` carry $\hat{\kappa}_{\mathrm{QV}} = 0.3135 / 0.1978$ vs `0.3659`), carry-free $\mathbb{F}_2[t]$ (exact $\mathrm{SLE}_0$ vertical slit $\mathrm{hcap} = 2048.00, \hat{\kappa}_{\mathrm{QV}} = 0$), and Sturmian anti-correlation (`121.9x` $\mathrm{Var}(\bar{U})$ and `78.3x` welding suppression at $T = 64$, scaling to `622.7x` / `371.0x` at $T = 256$ via exact `[P0]` barycenter confinement $|\bar{U}_T| < 1$). Yet all six `3x+d` maps remain 100% indistinguishable across every Loewner capacity, diffusivity, winding, and conformal-welding statistic.
3. **Complete Nullity on Real Primitive Cycles (`[P3]`, `[R]`):** On all `413` primitive cycles ($L \ge 5$, $|d| \le 199$), every bit-exact rotation-invariant, arrangement-sensitive Vervaat chordal-slit Loewner, winding, and conformal-welding observable collapses squarely into both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (`0 / 128` Bonferroni hits; pooled `3x+d ALL StratB` `max |Z| = 1.16`). Planar conformal maps and Loewner driving functionals of valuation excursions cannot perceive the global Diophantine divisibility constraint $(2^S - 3^L) \mid d \cdot C(\mathbf{v})$.

---

## Part II — Continent C446 (Test 473)

# Wave 195A-B (`C446`, Elimination Filter Test `473`): Discrete Gaussian Free Field (DGFF), Green-Function Logarithmic Correlations $G = (-\Delta)^{-1}$, Spatial-Markov Harmonic Decomposition, Gaussian Multiplicative Chaos / Liouville Quantum Gravity (LQG) Measures & Thick-Point Extrema

**Continent:** `C446` — Discrete Gaussian Free Field (DGFF), Green-Function Logarithmic Correlations $G = (-\Delta)^{-1}$, Spatial-Markov Harmonic Decomposition, Gaussian Multiplicative Chaos / Liouville Quantum Gravity (LQG) Measures & Thick-Point Extrema  
**Elimination Filter Entry:** **Test `473` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`8.89 s`** total wall time (`inst1`: `0.24 s`, `inst2`: `1.44 s`, `inst3`: `5.99 s`) with **`0` self-test, theorem, identity, or rotation-invariance failures** (`max_res_LG <= 3.997e-15`, `max_res_Pyth = 1.569e-15`, `max_hub_err = 9.714e-17`).  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `473` KILLED, `0` LOC Lean):** No Discrete Gaussian Free Field (DGFF), Green-function logarithmic correlation $G = \mathcal{L}^+$, effective-resistance, log-determinant free energy $\ln\det'(\mathcal{L})$, Gaussian Multiplicative Chaos / Liouville Quantum Gravity (LQG) partition function $Z(\gamma)$ or quenched free energy, Spatial-Markov harmonic decomposition, or thick-point extremum invariant separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `IID(1/2)`, $\mathrm{Ab}_3^*$, `RandP`) or detects any arithmetic obstruction on real primitive cycles relative to exact permutation ($\mathcal{P}(\mathbf{v})$) and composition ($\mathcal{G}(L, S)$) null ensembles:
   - **$2$-Adic Syracuse Graphs (`[P1a]`, `[C]`, `[R]`):** On $U(H_k^{(q,d)}) = K_2 \vee \widetilde{H}_k^{(q,d)}$ ($k = 3..7$, $N = 2^{k-1} \in \{4, 8, 16, 32, 64\}$), parallel conductance $C_{\mathrm{eff}}(u_0, u_1) = 1 + (N - 2)/2 = N/2$ proves the exact DGFF hub-pair variance law $\mathbb{E}[(h_{u_0} - h_{u_1})^2] = R_{\mathrm{eff}}(u_0, u_1) \equiv 2/N$ and $G_{u_0, z} \equiv G_{u_1, z}$ ($\forall z \notin \{u_0, u_1\}$) for all $k \ge 3$ and all odd $(q, d)$ (`max_hub_err = 9.714e-17`). Lagarias–Bernstein $k$-bit parity conjugacy locks the entire DGFF Green matrix spectrum, $\ln\det'(\mathcal{L})$, exact 2nd-moment annealed LQG susceptibility $\frac{1}{N^2}\mathbb{E}[Z(1)^2]$, and quenched LQG free energy **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` on both $U(H_k)$ and hub-punctured $\widetilde{H}_k$ (`max_5map_diff = 5.684e-14`, `max_res_LG = 3.997e-15`, `0` failures).
   - **Prime-Affine Schreier Graphs (`[P1b]`, `[C]`, `[R]`):** Across all `10` odd primes $p \in [11, 43]$ on $\mathcal{S}_p^{(q,d)}(4)$, scaling $\psi_d(x) \equiv dx \pmod p$ locks the full Green matrix $G$, $\max G_{xx}$, $\ln\det'(\mathcal{L})$, and LQG partition invariants **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`, entrywise `max_d_iso_err = 2.842e-14`, `0` failures). Vertex-transitive Abelian controls $\mathrm{Ab}_3^*(p)$ collapse to exact spatial homogeneity $G_{xx} \equiv \frac{1}{|H|}\mathrm{tr}(\mathcal{L}_H^+) = \frac{1}{p-1}\mathrm{tr}(G)$ on every non-zero component (`max_Ab_std = 1.091e-16`, `G_bar == G_max == 0.156893`, with $c_0 = 3$ coset splitting at $p = 23$), while non-Abelian `3x+d` (`G_bar = 0.157981`, `G_max = 0.227976`, `lnDet'/p = 1.798110`), `5x+1`, and `7x+1` closely track random permutation expanders `RandP` (`0.164166 / 0.252117 / 1.762840`).
   - **2D Bulk Bit-Plane DGFF & LQG Multiplicative Chaos + 1D Valuation Bridge-GFF (`[P2a]`, `[P2b]`, `[C]`, `[R]`):** On $M \times M$ ($M = 16, 24$, `N = 2,000` aligned 512-bit space-time bit-planes per ensemble across `11` ensembles), exact carry-suppressed temporal bit-flip rate $p_v = (q-1)/(2q)$ and horizontal bit independence prove the exact closed-form Dirichlet energy density $\mathbb{E}[\mathcal{E}(B)] / M^2 = 4 - \frac{2}{q}(1 - \frac{1}{M})$ (`3.375000 / 3.361111` for `3x+d`, `3.625000 / 3.616667` for `5x+1`, `3.732143 / 3.726190` for `7x+1`, `4.000000` for $\mathbb{F}_2[t]$ and `IID(1/2)`, `3.062500 / 3.041667` for sticky `SyncVM3(0.25)`). Because $p_v(q=3) = 1/3 < 1/2$, low-frequency DGFF projection $\Phi = (-\Delta_D)^{-1/2} B$ exhibits a massive variance and LQG chaos boost on `3x+d` vs `IID(1/2)` (`M = 16`: `Var(Phi) +39.50%`, `E[Z(1.5)] +24.09%`; `M = 24`: `Var(Phi) +45.08%`, `E[Z(1.5)] +33.45%`, with `E[ln Z(1.5)]` flipping sign from `-0.111` to `+0.104`), yet remains **100% bulk $d$-blind** across all six `3x+d` maps (`M = 24` spreads: `dE = 0.00957`, `dVar = 0.02362`, `dZ15 = 0.04500`). On `2,000` length-`64` 512-bit valuation orbits, $W_t = \sum_{s<t}(2-v_s)$ and its pinned 1D Dirichlet Bridge-GFF $B_t = W_t - \frac{t}{64}W_{64}$ match exact $2\min(s, t)$ and $2(\min(s,t) - st/64)$ identically across all six `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `IID(1/2)` (`relFrob_W <= 0.074`, `relFrob_B <= 0.066`), while `SyncVM3(0.25)` separates massively (`D_hat = 2.790` vs exact `2.653` vs `2.000`, `relFrob_W = 0.377`) and log-altitude drift cleanly separates $q \in \{3, 5, 7\}$ and $\mathbb{F}_2[t]$.
   - **Real-Cycle Cyclic NVG DGFF, Spatial-Markov Harmonic Split & LQG Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$, empty negative-$d$ `3x+d` Stratum A), exact SPD Cholesky $G = \mathcal{L}_{\mathrm{NVG}}^+$ satisfies $\|\mathcal{L}G - (I - \frac{1}{L}J)\|_{\max} \le 2.665 \times 10^{-15}$, the **Spatial-Markov Pythagorean Identity** $\mathcal{E}(\tilde{\mathbf{v}}) = \mathcal{E}(h_{\mathrm{harm}}) + \mathcal{E}(\tilde{\mathbf{v}} - h_{\mathrm{harm}})$ holds to `1.569e-15` on all `413` cycles, all `8` DGFF/LQG observables are arrangement-sensitive (`8/8` shift on test pair; `401–407 / 413` real cycles with $\mathrm{Var}_{\mathcal{P}} > 0$), and cyclic-rotation invariance is **bit-exact (`0.000e+00`)** canonically and `<= 4.619e-14` raw across all **`6,017` non-trivial shifts**. Every single stratum collapses squarely to null against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$: **pooled `3x+d` Stratum B ($N = 120$) gives `max |Z_P| = 1.43`, `max |Z_G| = 1.53`**; all `3x+d` strata give `max |Z_P| = 2.16`, `max |Z_G| = 2.61`; across all **`128`** disjoint `(stratum x observable x null)` cells, **`0 / 128`** reach the $\alpha = 0.01$ Bonferroni threshold `3.57` (`max |Z_P| = 3.43`, `max |Z_G| = 3.41`).

2. **Summary of Proved Theorems (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact $2$-adic hub effective-resistance law $R_{\mathrm{eff}}(u_0, u_1) = \mathbb{E}[(h_{u_0}-h_{u_1})^2] \equiv 2/N$ & $G_{u_0,z} \equiv G_{u_1,z}$ on $U(H_k^{(q,d)}) = K_2 \vee \widetilde{H}_k^{(q,d)}$ + complete $5$-map $(q, d)$-invariance of $G$, $\ln\det'(\mathcal{L})$, and LQG partition functions on $U(H_k)$ and $\widetilde{H}_k$. | `max_hub_err = 9.714e-17`; `max_res_LG = 3.997e-15`; `max_5map_diff = 5.684e-14` across $k=3..7$ full & $k=4..7$ punctured (`0` fails). |
| **P1b** | `[P][C]` | Exact prime-affine Schreier $d$-isomorphism ($p \nmid d$) of $G = \mathcal{L}^+$ and all DGFF/LQG invariants (`3x+1 == 3x-1 == 3x+5`) + exact spatial homogeneity $G_{xx} \equiv \frac{1}{|H|}\mathrm{tr}(\mathcal{L}_H^+)$ (`std = 0`) on every vertex-transitive Abelian component $\mathrm{Ab}_q^*(p)$. | `10` primes $p \in [11, 43]$: entrywise `max_d_iso_err = 2.842e-14`; `max_Ab_std = 1.091e-16`; `max_res_LG = 2.897e-15` (`0` fails). |
| **P2a** | `[P][C]` | Exact closed-form 2D aligned bit-plane Dirichlet energy density $\mathbb{E}[\mathcal{E}(B)]/M^2 = 4 - \frac{2}{q}(1 - \frac{1}{M})$, spectral low-frequency DGFF variance & LQG chaos boost over `IID(1/2)` (and exact $I_{M^2}$ 2-point covariance of carry-free $\mathbb{F}_2[t]$), and $100\%$ bulk $d$-blindness across all odd $d$. | `2,000` planes/ens $\times$ `11` ens $\times$ $M \in \{16, 24\}$: DST-I inverse err `<= 2.931e-14`; exact energy match; `3x+d` $M=24$ `Var(Phi) +45.08%`, `Z(1.5) +33.45%`, `6`-map `dE = 0.00957` (`0` fails). |
| **P2b** | `[P][C]` | Exact 1D Brownian/Dirichlet Bridge-GFF covariance $2\min(s, t)$ and $2(\min(s,t) - st/T)$ for centered bulk valuation walks $W_t = \sum_{s<t}(2-v_s)$ across all odd $(q, d)$ and $\mathbb{F}_2[t]$, vs exact Markov diffusion inflation $D_T = \frac{8}{3} - \frac{8}{9T}(1 - 4^{-T})$ on `SyncVM3(0.25)` and drift separation $\log_2(q/4)$ across $q \in \{3, 5, 7\}$. | `2,000` length-`64` 512-bit orbits/ens $\times$ `11` ens: 1D Green err `0.000e+00`; `3x+d` `relFrob_W <= 0.074`, `SyncVM3` `D_hat = 2.790` vs `2.653` (`0` fails). |
| **P3** | `[P][C]` | Exact cyclic-rotation invariance, **Spatial-Markov Pythagorean Orthogonal Decomposition** $\mathcal{E}(f) = \mathcal{E}(h_{\mathrm{harm}}) + \mathcal{E}(f - h_{\mathrm{harm}})$ on $\mathrm{NVG}(\mathbf{v})$ pinned at canonical extrema $\partial D = \arg\min \widetilde{H} \cup \arg\max \widetilde{H}$, and arrangement sensitivity of all `8` DGFF/LQG observables. | All `413` cycles: `max_res_LG = 2.665e-15`, `max_res_Pyth = 1.569e-15`; `6,017` shifts: canonical `0.000e+00`, raw `4.619e-14`; `8/8` shift (`401–407/413`); `0/128` Bonferroni hits (`3x+d` Pooled B `max |Z_P| = 1.43`, `max |Z_G| = 1.53`). |

---

## 1. Exact Mathematical Conventions & Verified DGFF Benchmarks (`[P]`, `[C]`)

### 1.1 Zero-Mean DGFF, Effective Resistance & LQG Multiplicative Chaos

Let $\Gamma = (V, E)$ be a finite simple undirected graph with $|V| = N$, adjacency matrix $A$, degree matrix $D$, and combinatorial Laplacian $\mathcal{L} = D - A$.

1. **Exact Component-Wise Green Function $G = \mathcal{L}^+$ and Log-Determinant Free Energy:**
   On each connected component $C \subseteq V$ of size $m = |C| \ge 2$, the rank-$1$-shifted operator
   $$M_C := \mathcal{L}_C + \frac{1}{m}\mathbf{1}_C \mathbf{1}_C^T$$
   is strictly symmetric positive definite (eigenvalue $1$ on $\mathbf{1}_C$ and identical positive spectrum $0 < \lambda_2 \le \dots \le \lambda_m$ on $\mathbf{1}_C^\perp$). Computing its exact Cholesky factorization $M_C = L_C L_C^T$ yields simultaneously:
   - the Moore–Penrose pseudoinverse (zero-mean DGFF Green function) $G_C = \mathcal{L}_C^+ = M_C^{-1} - \frac{1}{m}\mathbf{1}_C \mathbf{1}_C^T$, satisfying $\mathcal{L}_C G_C = I_m - \frac{1}{m}\mathbf{1}_C \mathbf{1}_C^T$ and $G_C \mathbf{1}_C = 0$;
   - the exact DGFF log-determinant free energy $\ln\det'(\mathcal{L}_C) = \sum_{i=2}^m \ln \lambda_i = \ln\det(M_C) = 2\sum_{i=1}^m \ln (L_C)_{ii}$, linked to the spanning-tree count by Kirchhoff's Matrix-Tree Theorem $\tau(C) = \frac{1}{m}\det'(\mathcal{L}_C)$;
   - exact zero-mean DGFF sampling $h_C = P_C L_C^{-T} z_C \sim \mathcal{N}(0, G_C)$ from standard Gaussian $z_C \sim \mathcal{N}(0, I_m)$, where $P_C = I_m - \frac{1}{m}\mathbf{1}_C \mathbf{1}_C^T$.
   On isolated vertices ($m = 1$), $G_C = 0$. Globally, $\mathcal{L} G = I - P_{\ker \mathcal{L}}$ and $R_{\mathrm{eff}}(u, v) = G_{uu} + G_{vv} - 2 G_{uv} = \mathbb{E}[(h_u - h_v)^2]$ for any $u, v$ in the same component.

2. **LQG / Gaussian Multiplicative Chaos Partition Function:**
   For inverse temperature $\gamma > 0$ and zero-mean DGFF $h \sim \mathcal{N}(0, G)$, the Wick-normalized LQG partition function is
   $$Z(\gamma) := \sum_{x \in V} \exp\!\left(\gamma h_x - \frac{\gamma^2}{2} G_{xx}\right),$$
   which satisfies the exact annealed first- and second-moment identities
   $$\mathbb{E}[Z(\gamma)] \equiv N, \qquad \frac{1}{N^2}\mathbb{E}[Z(\gamma)^2] = \frac{1}{N^2}\sum_{x, y \in V} \exp\!\left(\gamma^2 G_{xy}\right),$$
   together with the quenched LQG free energy $F_{\mathrm{quench}}(\gamma) := \frac{1}{N}\mathbb{E}[\ln Z(\gamma)] \le \frac{\ln N}{N}$ (by Jensen's inequality).

### 1.2 Exact Benchmark Self-Test Verification (`[C]`, `inst1_dgff_graphs.c`, `0` Failures)

1. **2D Grid Dirichlet Green Function ($M \in \{8, 16, 32\}$):** Using orthonormal 2D DST-I eigenfunctions $\psi_{a,b}(x, y) = \frac{2}{M+1}\sin(\frac{\pi a x}{M+1})\sin(\frac{\pi b y}{M+1})$ with $\lambda_{a,b} = 4\sin^2(\frac{\pi a}{2(M+1)}) + 4\sin^2(\frac{\pi b}{2(M+1)})$, the center Green diagonal $G_M(0,0)$ matches the exact 5-point Dirichlet stencil $(-\Delta_D) g = e_{x_0, y_0}$ to `<= 1.811e-15` and direct $64 \times 64$ Cholesky inversion at $M = 8$ to `2.220e-16`, reproducing the exact logarithmic divergence $G_M(0,0) \sim \frac{1}{2\pi}\ln(M+1) + c_0$:
   - $M = 8$: $G_8(0,0) = 0.50454693$, $G_8 - \frac{1}{2\pi}\ln 9 = 0.15484778$ (`stencil_err = 4.441e-16`);
   - $M = 16$: $G_{16}(0,0) = 0.60882404$, $G_{16} - \frac{1}{2\pi}\ln 17 = 0.15790413$ (`stencil_err = 8.327e-16`);
   - $M = 32$: $G_{32}(0,0) = 0.71525744$, $G_{32} - \frac{1}{2\pi}\ln 33 = 0.15877098$ (`stencil_err = 1.811e-15`);
   - Empirical log-slope $(16 \to 32) = 0.160462$ vs exact continuum $\frac{1}{2\pi} = 0.159155$.
2. **Complete Graphs $K_n$ ($n \in \{4, 8, 16\}$) & Cycles $C_n$ ($n \in \{6, 12, 24\}$):** All pairwise effective resistances ($R_{\mathrm{eff}}(K_n) = 2/n$, $R_{\mathrm{eff}}(C_n; r) = r(n-r)/n$), $\ln\det'(\mathcal{L})$ ($(n-1)\ln n$ and $2\ln n$), and $\mathcal{L}G = I - \frac{1}{n}J$ match exact analytics to `<= 2.576e-14`, with `4,000`-draw Monte Carlo $\hat{\mathbb{E}}[Z(1)]/N \in [0.98232, 1.00367]$ (`0` failures).

---

## 2. Instrument 1 — $2$-Adic Syracuse Graphs & Prime-Affine Schreier DGFF / LQG (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact $2$-Adic Hub Effective-Resistance Law $R_{\mathrm{eff}}(u_0, u_1) = 2/N$ & Complete $5$-Map DGFF Conjugacy):**  
Let $U(H_k^{(q,d)})$ ($k \ge 3$, $N = 2^{k-1}$, odd $q, d$) be the simple undirected $1$-step Syracuse transition graph on $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$, and let $\widetilde{H}_k^{(q,d)} = U(H_k^{(q,d)}) \setminus \mathrm{Hub}(U(H_k^{(q,d)}))$ be its hub-punctured induced subgraph. Then:

1. **Exact Hub-Pair Effective-Resistance & Green-Row Symmetry Law:** For every $k \ge 3$ and every odd $(q, d)$, the two universal hubs $u_0 \equiv -d q^{-1} \pmod{2^k}$ (valuation $v \ge k$) and $u_1 \equiv -d q^{-1} + 2^{k-1} \pmod{2^k}$ (valuation $v = k - 1$) satisfy $\deg(u_0) = \deg(u_1) = N - 1$, so $U(H_k^{(q,d)}) = K_2 \vee H$ where $H = U(H_k^{(q,d)}) \setminus \{u_0, u_1\}$ has $N - 2$ vertices. Independently of the entire internal edge structure of $H$, the zero-mean DGFF $h \sim \mathcal{N}(0, \mathcal{L}^+)$ satisfies:
   $$\mathbb{E}\!\left[(h_{u_0} - h_{u_1})^2\right] = R_{\mathrm{eff}}(u_0, u_1) \equiv \frac{2}{N} = 2^{-(k-2)},$$
   $$G_{u_0, z} \equiv G_{u_1, z} \quad (\forall\, z \in V_k \setminus \{u_0, u_1\}), \qquad G_{u_0, u_0} = G_{u_1, u_1} = G_{u_0, u_1} + \frac{1}{N}.$$
2. **Complete $(q, d)$-Invariance of DGFF & LQG Measures:** The Lagarias–Bernstein $k$-bit parity-vector bijection $Q_{q,d}^{(k)} : V_k \xrightarrow{\sim} V_k$ induces exact graph isomorphisms $U(H_k^{(q,d)}) \cong U(H_k^{\mathrm{univ}})$ and $\widetilde{H}_k^{(q,d)} \cong \widetilde{H}_k^{\mathrm{univ}}$ for all odd $(q, d)$. Consequently, the full Green matrix spectrum, $\bar{G}_{\mathrm{diag}}$, $\max G_{xx}$, $\ln\det'(\mathcal{L})$, annealed LQG second moment $\frac{1}{N^2}\mathbb{E}[Z(\gamma)^2] = \frac{1}{N^2}\sum_{x,y} e^{\gamma^2 G_{xy}}$, and quenched LQG free energy $\frac{1}{N}\mathbb{E}[\ln Z(\gamma)]$ are **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` on both $U(H_k)$ and $\widetilde{H}_k$.

**Proof `[P1a]`:**
(1) Define the zero-mean potential $f : V_k \to \mathbb{R}$ by $f(u_0) = +1/N$, $f(u_1) = -1/N$, and $f(z) = 0$ for all $z \in V_k \setminus \{u_0, u_1\}$. Because every $z \notin \{u_0, u_1\}$ is adjacent to both $u_0$ and $u_1$, and $f \equiv 0$ on $V_k \setminus \{u_0, u_1\}$,
$$(\mathcal{L} f)(z) = (0 - f(u_0)) + (0 - f(u_1)) + \sum_{\substack{w \sim z \\ w \notin \{u_0, u_1\}}} (0 - 0) = -\frac{1}{N} + \frac{1}{N} = 0.$$
At $u_0$ (adjacent to $u_1$ and all $N - 2$ vertices of $H$),
$$(\mathcal{L} f)(u_0) = (f(u_0) - f(u_1)) + \sum_{z \in H} (f(u_0) - 0) = \frac{2}{N} + \frac{N - 2}{N} = +1,$$
and symmetrically $(\mathcal{L} f)(u_1) = -1$. Thus $\mathcal{L} f = e_{u_0} - e_{u_1}$ identically (equivalently, all $N - 2$ vertices of $H$ sit at zero symmetry potential, collapsing the circuit between $u_0$ and $u_1$ to one direct edge of conductance $1$ in parallel with $N - 2$ two-edge paths $u_0 - z - u_1$ of conductance $1/2$ each, giving $C_{\mathrm{eff}}(u_0, u_1) = 1 + (N - 2)/2 = N/2$). Since $\langle f, \mathbf{1} \rangle = 0$, $f = \mathcal{L}^+(e_{u_0} - e_{u_1}) = G(\cdot, u_0) - G(\cdot, u_1)$. Evaluating $f$ at $z \notin \{u_0, u_1\}$ gives $G_{u_0, z} = G_{u_1, z}$, and evaluating $f(u_0) - f(u_1)$ gives $R_{\mathrm{eff}}(u_0, u_1) = \frac{2}{N}$ and $G_{u_0, u_0} - G_{u_0, u_1} = \frac{1}{N}$.  
(2) Any graph isomorphism $\Phi : \Gamma_1 \xrightarrow{\sim} \Gamma_2$ satisfies $\mathcal{L}_2 = P_\Phi \mathcal{L}_1 P_\Phi^T$ for permutation matrix $P_\Phi$, hence $G_2 = P_\Phi G_1 P_\Phi^T$ and $\det'(\mathcal{L}_2) = \det'(\mathcal{L}_1)$. Therefore the law of $h \sim \mathcal{N}(0, G)$ pushes forward identically under $P_\Phi$, preserving every permutation-invariant DGFF and LQG functional. $\blacksquare$

**Theorem `[P1b]` (Exact Prime-Affine Schreier DGFF $d$-Isomorphism & Abelian Constant-Variance Homogeneous-Field Rigidity):**  
Let $p$ be an odd prime with $p \nmid q$, and let $\mathcal{S}_p^{(q,d)}(4)$ be the simple undirected Schreier graph on $\mathbb{F}_p$ with edges $\{x, (qx + d)2^{-v} \bmod p\}$ for $1 \le v \le 4$.

1. **Exact $d$-Isomorphism ($p \nmid d$):** The bijection $\psi_d(x) \equiv dx \pmod p$ satisfies $\psi_d((qx+1)2^{-v}) \equiv (q\psi_d(x)+d)2^{-v} \pmod p$, yielding $\mathcal{S}_p^{(q,1)}(4) \cong \mathcal{S}_p^{(q,d)}(4)$ and exact entrywise Green-function identity $G^{(q,d)}_{dx, dy} \equiv G^{(q,1)}_{x, y}$. Hence $\bar{G}_{\mathrm{diag}}$, $\max G_{xx}$, $\mathrm{std}(G_{xx})$, $\ln\det'(\mathcal{L})$, $\frac{1}{p^2}\mathbb{E}[Z(\gamma)^2]$, and quenched LQG free energy are **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`).
2. **Abelian Homogeneous-Field Rigidity ($\mathrm{Ab}_q^*(p)$, $d \equiv 0 \pmod p$):** When $p \mid d$, $\{0\}$ isolates and $\mathbb{F}_p^\times$ partitions into $(p-1)/|H|$ isomorphic vertex-transitive Cayley components $cH \cong \mathrm{Cay}(H, S \cup S^{-1})$ of $H = \langle 2, q \rangle \le \mathbb{F}_p^\times$ ($c_0 = 1 + (p-1)/|H|$; e.g. $c_0 = 3$ at $p = 23$ where $|H| = 11$). Because $H$ acts transitively by graph automorphisms on each component $cH$ and all cosets are isomorphic, the pointwise DGFF variance is **strictly spatially homogeneous** across all of $\mathbb{F}_p^\times$:
   $$G_{xx} \equiv \frac{1}{|H|}\mathrm{tr}\!\left(\mathcal{L}_H^+\right) = \frac{1}{p - 1}\mathrm{tr}(G) \quad (\forall\, x \in \mathbb{F}_p^\times), \qquad \mathrm{std}_{x \in \mathbb{F}_p^\times}(G_{xx}) \equiv 0.$$

**Proof `[P1b]`:**
(1) Immediate from $G^{(q,d)} = P_{\psi_d} G^{(q,1)} P_{\psi_d}^T$.  
(2) On any coset $cH$, left multiplication $L_h(x) = hx$ ($h \in H$) is a graph automorphism commuting with $\mathcal{L}_{cH}$ and hence with $G_{cH} = \mathcal{L}_{cH}^+$. Thus $G_{hx, hx} = G_{x, x}$ for all $h \in H$, forcing $G_{xx}$ to be constant on $cH$ and equal to its mean $\frac{1}{|H|}\mathrm{tr}(G_{cH})$. Because every coset $cH$ is isomorphic to $H$ via $x \mapsto c^{-1}x$, this constant is identical across all $(p-1)/|H|$ cosets of $\mathbb{F}_p^\times$, so $\mathrm{std}_{x \in \mathbb{F}_p^\times}(G_{xx}) = 0$. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst1_dgff_graphs.c`, `0.24 s`, `0` Failures)

**Table 1A-1 — Full $U(H_k^{(q,d)})$ ($k = 3..7$) & Hub-Punctured $\widetilde{H}_k^{(q,d)}$ ($k = 4..7$), All `5` Maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `4,000` MC Draws):**

| Graph | $k$ | $N$ | $\|E\|$ | Hubs / $c_0$ | $\bar{G}_{\mathrm{diag}}$ | $\max G_{xx}$ | $R_{\mathrm{eff}}(u_0, u_1)$ | Exact $2/N$ | $\ln\det'(\mathcal{L})$ | $\frac{1}{N^2}\mathbb{E}[Z(1)^2]$ | $\hat{\mathbb{E}}[Z(1)]/N$ | $F_{\mathrm{quench}}(1)$ | `hub_err` | `5-map diff` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $U(H_k)$ | 3 | 4 | 6 | 4 | `0.187500` | `0.187500` | `0.500000` | `0.500000` | `4.1589` | `1.006117` | `1.00095` | `0.346111` | `5.55e-17` | `0.00e+00` |
| $U(H_k)$ | 4 | 8 | 22 | 3 | `0.154618` | `0.206390` | `0.250000` | `0.250000` | `12.5225` | `1.002009` | `0.99962` | `0.259762` | `5.55e-17` | `1.78e-15` |
| $U(H_k)$ | 5 | 16 | 65 | 2 | `0.128557` | `0.189376` | `0.125000` | `0.125000` | `31.0656` | `1.000668` | `1.00050` | `0.173298` | `5.55e-17` | `3.55e-15` |
| $U(H_k)$ | 6 | 32 | 171 | 2 | `0.111106` | `0.167616` | `0.062500` | `0.062500` | `70.2947` | `1.000242` | `0.99987` | `0.108297` | `9.71e-17` | `5.68e-14` |
| $U(H_k)$ | 7 | 64 | 420 | 2 | `0.098013` | `0.147196` | `0.031250` | `0.031250` | `152.1313` | `1.000092` | `1.00002` | `0.064982` | `5.55e-17` | `5.68e-14` |
| $\widetilde{H}_k$ | 4 | 5 | 4 | $c=1$ | `0.720000` | `1.080000` | — | — | `1.6094` | `1.118710` | `1.00327` | `0.314742` | — | `4.44e-16` |
| $\widetilde{H}_k$ | 5 | 14 | 36 | $c=1$ | `0.211446` | `0.334266` | — | — | `20.7937` | `1.002311` | `1.00109` | `0.188504` | — | `3.55e-15` |
| $\widetilde{H}_k$ | 6 | 30 | 110 | $c=1$ | `0.162405` | `0.266912` | — | — | `55.1724` | `1.000597` | `1.00013` | `0.113368` | — | `7.11e-15` |
| $\widetilde{H}_k$ | 7 | 62 | 295 | $c=1$ | `0.132456` | `0.216666` | — | — | `129.5643` | `1.000184` | `1.00003` | `0.066566` | — | `2.84e-14` |

*(Part 1A summary: `max_res_LG = 3.997e-15`, `max_hub_err = 9.714e-17` including exact $G_{u_0, z} = G_{u_1, z}$, `max_5map_diff = 5.684e-14`, `0` failures. Note $\widetilde{H}_4$ is a $5$-vertex tree, so $\ln\det'(\mathcal{L}) = \ln 5 = 1.609438$ exact.)*

**Table 1B-1 — Prime-Affine Schreier Graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 43]$, `10` Odd Primes):**

| $p$ | $\|E\|_3$ | $\bar{G}(3)$ | $G_{\max}(3)$ | $\frac{1}{p}\ln\det'_3$ | $F_q(3)$ | `d-iso err` | $\bar{G}(5)$ | $\bar{G}(7)$ | $\mathrm{Ab}_3^*$: $\bar{G}_{\mathbb{F}_p^\times}$ / `std` / $c_0$ | `RandP` $\bar{G}$ | `RandP` $\frac{1}{p}\ln\det'$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 11 | 30 | `0.174222` | `0.232527` | `1.569968` | `0.217876` | `3.55e-15` | `0.156273` | `0.174222` | `0.174086` / `7.6e-17` / `c=2` | `0.180979` | `1.542017` |
| 13 | 40 | `0.154289` | `0.192351` | `1.704135` | `0.197257` | `3.55e-15` | `0.176398` | `0.161776` | `0.155619` / `4.8e-17` / `c=2` | `0.177129` | `1.608388` |
| 17 | 56 | `0.155702` | `0.255279` | `1.767840` | `0.166690` | `3.55e-15` | `0.155702` | `0.149955` | `0.158548` / `6.7e-17` / `c=2` | `0.170223` | `1.704722` |
| 19 | 57 | `0.181937` | `0.275775` | `1.668661` | `0.154914` | `7.11e-15` | `0.157492` | `0.157661` | `0.135714` / `5.3e-17` / `c=2` | `0.168919` | `1.719582` |
| 23 | 81 | `0.149735` | `0.209482` | `1.845910` | `0.136320` | `7.11e-15` | `0.155440` | `0.179896` | `0.233528` / `7.3e-17` / **`c=3`** | `0.160650` | `1.784000` |
| 29 | 103 | `0.152293` | `0.215283` | `1.860671` | `0.116080` | `2.13e-14` | `0.153706` | `0.153282` | `0.154615` / `9.6e-17` / `c=2` | `0.159424` | `1.819816` |
| 31 | 111 | `0.154145` | `0.225496` | `1.867357` | `0.110751` | `1.42e-14` | `0.153652` | `0.155000` | `0.127585` / `6.3e-17` / `c=2` | `0.157960` | `1.834448` |
| 37 | 135 | `0.153987` | `0.229322` | `1.887705` | `0.097582` | `2.84e-14` | `0.152233` | `0.152564` | `0.148256` / `1.1e-16` / `c=2` | `0.157769` | `1.851854` |
| 41 | 151 | `0.152129` | `0.224208` | `1.901793` | `0.090557` | `2.84e-14` | `0.152034` | `0.150282` | `0.140544` / `8.2e-17` / `c=2` | `0.153664` | `1.882974` |
| 43 | 159 | `0.151369` | `0.220036` | `1.907062` | `0.087471` | `1.42e-14` | `0.153483` | `0.151105` | `0.140436` / `8.2e-17` / `c=2` | `0.154943` | `1.880600` |

**Table 1B-2 — 10-Prime Aggregate Means ($p \in [11, 43]$, $V_{\max} = 4$, `RandP`: `16` Trials/Prime):**

| Family | $\bar{G}_{\mathrm{diag}}$ | $\max G_{xx}$ | $\frac{1}{N}\ln\det'(\mathcal{L})$ | $\frac{1}{N^2}\mathbb{E}[Z(1)^2]$ | $F_{\mathrm{quench}}(1)$ |
|---|---:|---:|---:|---:|---:|
| `3x+d` (`1, -1, +5`) | `0.157981` | `0.227976` | `1.798110` | `1.000807` | `0.137550` |
| `5x+1` | `0.156641` | `0.225506` | `1.804691` | `1.000785` | `0.137526` |
| `7x+1` | `0.158574` | `0.234552` | `1.794750` | `1.000813` | `0.137553` |
| `Ab_3*(p)` `[F_p*]` | `0.156893` | **`0.156893`** | `1.795765` | `1.000783` | `0.137557` |
| `RandP` (`16` tr) | `0.164166` | `0.252117` | `1.762840` | `1.000916` | `0.137546` |

*(Part 1B summary: `max_res_LG = 2.897e-15`, entrywise `max_d_iso_err = 2.842e-14`, `max_Ab_std = 1.091e-16`, `0` failures.)*

---

## 3. Instrument 2 — 2D Dirichlet DGFF & LQG of Bulk Space-Time Bit-Planes + 1D Valuation Bridge-GFF (`[P2a]`, `[P2b]`, `[C]`)

### 3.1 Proved Structural Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact Closed-Form 2D Bit-Plane Dirichlet Energy Law, LQG Thick-Point Boost & Bulk $d$-Blindness):**  
For an odd Syracuse orbit $x_{t+1} = (q x_t + d) / 2^{v_t}$ on a high-altitude $512$-bit register ($x_t \gg 2^{j_t} \gg |d|$), define the shift-aligned space-time bit-plane $B \in \{-1, +1\}^{M \times M}$ by $B(t, c) = 2\,\mathrm{bit}_{j_t + c}(x_t) - 1$ with $j_{t+1} = j_t - v_t$, so bit column $c$ at time $t+1$ equals bit $j_t + c$ of $q x_t + d$. Let $-\Delta_D$ be the $M \times M$ Dirichlet Laplacian with eigenvalues $\lambda_{a,b} = 4\sin^2(\frac{\pi a}{2(M+1)}) + 4\sin^2(\frac{\pi b}{2(M+1)})$, Green matrix $G_M = (-\Delta_D)^{-1}$, and DGFF projection $\Phi := (-\Delta_D)^{-1/2} B$. Then in the Haar bulk limit ($j_t \to \infty$):

1. **Exact Closed-Form 2D Dirichlet Energy Density:** Along every horizontal edge $(t, c)-(t, c+1)$, bits are independent ($p_h = 1/2$, $\mathbb{E}[(B(t,c+1) - B(t,c))^2] = 2$). Along every vertical edge $(t, c)-(t+1, c)$, carry $K_{j_t+c} = \lfloor(q x_{\mathrm{lo}} + d)/2^{j_t+c}\rfloor \xrightarrow{d} \mathrm{Unif}\{0, \dots, q-1\}$ flips the bit iff $K$ is odd, yielding exact temporal flip probability $p_v = (q - 1)/(2q)$ (`1/3` for `3x+d`, `2/5` for `5x+1`, `3/7` for `7x+1`, independent of $d$). Counting $M(M-1)$ vertical interior edges, $M(M-1)$ horizontal interior edges, and $4M$ boundary edges (each contributing $B^2 \equiv 1$) gives the exact closed-form Dirichlet energy density:
   $$\frac{\mathbb{E}[\mathcal{E}(B)]}{M^2} = \frac{\mathbb{E}[\langle B, (-\Delta_D) B \rangle]}{M^2} = 4 - \left(1 - \frac{1}{M}\right)(2 - 4 p_v) = 4 - \frac{2}{q}\left(1 - \frac{1}{M}\right),$$
   which equals $4$ identically for both `IID(1/2)` ($p_v = 1/2$) and carry-free $\mathbb{F}_2[t]$ ($B(t+1,c) = -B(t,c)B(t,c-1) \implies p_v = 1/2$), and drops to $4 - (1 - \frac{1}{M})$ for sticky `SyncVM3(0.25)` ($p_v = \frac{3}{4}\cdot\frac{1}{3} = \frac{1}{4}$).
2. **Low-Frequency DGFF Variance & LQG Thick-Point Boost vs Carry-Free $\mathbb{F}_2[t]$ and `IID(1/2)`:** For `IID(1/2)`, $\mathrm{Cov}(B) = I_{M^2}$ yields an exact unit-covariance 2D DGFF $\mathrm{Cov}(\Phi) = G_M$ with $\mathbb{E}[\frac{1}{M^2}\|\Phi\|_2^2] = \frac{1}{M^2}\mathrm{tr}(G_M)$. The same exact 2-point identity $\mathrm{Cov}(B) = I_{M^2}$, $\mathrm{Cov}(\Phi) = G_M$ holds for $\mathbb{F}_2[t]$ (since distinct space-time sites represent distinct non-zero $\mathbb{F}_2$-linear combinations of initial bits). By contrast, for $qx + d$ ($q \ge 3$), positive lag-1 temporal correlation $\mathbb{E}[B(t,c) B(t+1,c)] = 1 - 2 p_v = 1/q > 0$ strictly lowers $\sum \lambda_{a,b}\mathbb{E}[\widehat{B}_{a,b}^2] = \mathbb{E}[\mathcal{E}(B)] < 4 M^2$ at fixed total spectral mass $\sum \mathbb{E}[\widehat{B}_{a,b}^2] = M^2$, concentrating power on low-frequency modes (small $\lambda_{a,b}$) and strictly boosting both $\mathrm{Var}(\Phi)$ and the LQG multiplicative-chaos partition function $Z_\gamma(\Phi) = \frac{1}{M^2}\sum_{t,c} \exp(\gamma\Phi_{t,c} - \frac{\gamma^2}{2} G_M(t,c; t,c))$ ($\gamma = 1, 1.5$) above `IID(1/2)`.
3. **100% Bulk $d$-Blindness:** Because the additive offset $d$ enters bit $j_t$ solely through $d \cdot 2^{-j_t} = O(2^{-200})$, the entire joint distribution of $(B, \Phi, Z_\gamma(\Phi))$ is **100% blind to $d$** across all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`).

**Proof `[P2a]`:**
(1) Summing by parts on $\{0, \dots, M-1\}^2$ with zero exterior boundary gives $\mathcal{E}(B) = \sum_{t=0}^{M-2}\sum_{c=0}^{M-1}(B_{t+1,c} - B_{t,c})^2 + \sum_{t=0}^{M-1}\sum_{c=0}^{M-2}(B_{t,c+1} - B_{t,c})^2 + \sum_{e \in \partial} B_e^2$. Each flipped interior edge contributes $( \pm 2 )^2 = 4$, each unflipped edge contributes $0$, and each of the $4M$ boundary edges contributes $B^2 = 1$. Taking expectations gives $\mathbb{E}[\mathcal{E}(B)] = 4 M(M-1) p_v + 4 M(M-1)(1/2) + 4M = 4M^2 - M(M-1)(2 - 4p_v)$; substituting $p_v = (q-1)/(2q)$ gives $2 - 4p_v = 2/q$ and divides by $M^2$ to yield the closed form.  
(2)–(3) On $\mathbb{F}_2[t]$, $\mathrm{bit}_{j_t+c}(x_t) = \bigoplus_{r=0}^t \binom{t}{r} \mathrm{bit}_{j_0+c-r}(x_0)$ is a distinct non-zero linear functional of i.i.d. $\mathrm{Bern}(1/2)$ initial bits for each $(t, c)$, forcing $\mathbb{E}[B(t,c) B(t',c')] = \delta_{t,t'}\delta_{c,c'}$ and $\mathrm{Cov}(\Phi) = G_M$ (while 3-point negative skewness $B(t+1,c) = -B(t,c)B(t,c-1)$ separates its higher moments from `IID(1/2)`). For $qx + d$, shifting spectral weight from large $\lambda_{a,b}$ to small $\lambda_{a,b}$ increases $\sum \lambda_{a,b}^{-1}\mathbb{E}[\widehat{B}_{a,b}^2]$ strictly; since $d \cdot 2^{-j_t} \to 0$, all odd $d$ converge to the same $q$-dependent law. $\blacksquare$

**Theorem `[P2b]` (Exact 1D Brownian & Dirichlet Bridge-GFF Covariance of Bulk Valuation Walks):**  
On high-altitude odd orbits ($x_0 \in [2^{510}, 2^{511})$, $T = 64$), the odd valuations $v_s$ are exact i.i.d. $\mathrm{Geom}(1/2)$ ($\mathbb{E}[v_s] = 2$, $\mathrm{Var}(v_s) = 2$) for all odd $(q, d)$ and $\mathbb{F}_2[t]$. Therefore the centered walk $W_t = \sum_{s < t}(2 - v_s)$ and its pinned 1D Dirichlet Bridge-GFF $B_t = W_t - \frac{t}{T} W_T$ satisfy exact universal covariances
$$\mathrm{Cov}(W_s, W_t) = 2\min(s, t), \qquad \mathrm{Cov}(B_s, B_t) = 2\left(\min(s, t) - \frac{st}{T}\right) = 2\, G_{1\mathrm{D}}^{\mathrm{Dir}}(s, t)$$
identically across all six `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `IID(1/2)` (while log-altitude drift $\frac{1}{T}\mathbb{E}[\log_2(x_T/x_0)] = \log_2(q/4)$ cleanly separates $q = 3, 5, 7$ and $\mathbb{F}_2[t]$). By contrast, `SyncVM3(0.25)` imposes symmetric Markov persistence $\rho = 1/4$ on $b_t = \mathbf{1}[v_t = 1]$ ($p_{\mathrm{same}} = 5/8$), giving $\mathbb{E}[v_t - 2 \mid b_t] = 1 - 2b_t$, lag-$k$ covariance $\mathrm{Cov}(v_s, v_{s+k}) = \rho^k$ ($k \ge 1$), and exact finite-$T$ diffusion inflation
$$D_T^{\mathrm{SyncVM}} := \frac{\mathrm{Var}(W_T)}{T} = 2 + \frac{2\rho}{1 - \rho} - \frac{2\rho(1 - \rho^T)}{T(1 - \rho)^2} \;\xrightarrow{\rho=1/4,\, T=64}\; \frac{191}{72} \approx 2.652778 \quad \left(D_\infty = \frac{8}{3}\right). \quad \blacksquare$$

### 3.2 Computational Verification (`[C]` — `inst2_bulk_dgff_lqg.c`, `1.44 s`, `0` Failures)

- **Operator Self-Tests (`0` Failures):** Exact 2D DST-I Laplacian inverse $\|(-\Delta_D)(-\Delta_D)^{-1/2}(-\Delta_D)^{-1/2} u - u\|_\infty$: `2.709e-14` ($M=16$), `2.931e-14` ($M=24$); Parseval Dirichlet energy error: `0.000e+00` ($M=16$), `1.579e-15` ($M=24$); 1D Dirichlet Bridge Green matrix $\|(-\Delta_{1\mathrm{D}}) G_{1\mathrm{D}}^{\mathrm{Dir}} - I_{63}\|_\infty = \mathbf{0.000\times 10^0}$.

**Table 2A-1 — 2D Aligned Bit-Plane Dirichlet Energy, DGFF Projection $\Phi = (-\Delta_D)^{-1/2} B$ & LQG Chaos (`N = 2,000` Planes/Ensemble, $M = 16$ and $M = 24$):**

| Ensemble | $M=16$: $\hat{\mathcal{E}}/M^2$ (`Th`) | $\hat{p}_v$ | $\mathrm{Var}(\Phi)$ | $\mathbb{E}[Z(1.5)]$ / $\mathbb{E}[\ln Z(1.5)]$ | $M=24$: $\hat{\mathcal{E}}/M^2$ (`Th`) | $\hat{p}_v$ | $\mathrm{Var}(\Phi)$ | $\max|\Phi|$ | $\mathbb{E}[Z(1.0)]$ | $\mathbb{E}[Z(1.5)]$ / $\mathbb{E}[\ln Z(1.5)]$ |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| `3x+1` | `3.3785` (`3.3750`) | `0.3338` | `0.6821` | `1.1807` / `+0.0538` | `3.3639` (`3.3611`) | `0.3337` | `0.7831` | `2.1007` | `1.1163` | `1.2475` / `+0.1044` |
| `3x-1` | `3.3718` (`3.3750`) | `0.3332` | `0.6948` | `1.2026` / `+0.0712` | `3.3571` (`3.3611`) | `0.3328` | `0.8000` | `2.1172` | `1.1280` | `1.2841` / `+0.1145` |
| `3x+5` | `3.3756` (`3.3750`) | `0.3335` | `0.6839` | `1.1534` / `+0.0390` | `3.3636` (`3.3611`) | `0.3337` | `0.7837` | `2.0966` | `1.1301` | `1.2716` / `+0.1236` |
| `3x-5` | `3.3737` (`3.3750`) | `0.3332` | `0.6869` | `1.1889` / `+0.0607` | `3.3647` (`3.3611`) | `0.3336` | `0.7796` | `2.0978` | `1.1155` | `1.2429` / `+0.1054` |
| `3x+7` | `3.3689` (`3.3750`) | `0.3327` | `0.6923` | `1.1964` / `+0.0663` | `3.3605` (`3.3611`) | `0.3333` | `0.7903` | `2.1066` | `1.1170` | `1.2471` / `+0.1042` |
| `3x+11` | `3.3755` (`3.3750`) | `0.3333` | `0.6863` | `1.1727` / `+0.0566` | `3.3666` (`3.3611`) | `0.3340` | `0.7764` | `2.0888` | `1.1149` | `1.2391` / `+0.1055` |
| `5x+1` | **`3.6217`** (`3.6250`) | `0.3993` | `0.6027` | `1.0686` / `-0.0110` | **`3.6177`** (`3.6167`) | `0.4000` | `0.6672` | `1.9093` | `1.0544` | `1.0945` / `+0.0150` |
| `7x+1` | **`3.7328`** (`3.7321`) | `0.4286` | `0.5660` | `1.0204` / `-0.0497` | **`3.7296`** (`3.7262`) | `0.4293` | `0.6280` | `1.8324` | `1.0341` | `1.0483` / `-0.0202` |
| `F2[t]` | **`3.9992`** (`4.0000`) | `0.5001` | `0.4863` | `0.8882` / `-0.1426` | **`4.0039`** (`4.0000`) | `0.5004` | `0.5412` | `1.8233` | `0.9626` | `0.8766` / `-0.1566` |
| `SyncVM3(.25)` | **`3.0593`** (`3.0625`) | `0.2491` | **`0.8285`** | **`1.3711`** / `+0.1472` | **`3.0470`** (`3.0417`) | `0.2512` | **`0.9658`** | **`2.3197`** | `1.2164` | **`1.5198`** / `+0.2320` |
| `IID(1/2)` | **`4.0016`** (`4.0000`) | `0.4995` | `0.4890` | `0.9514` / `-0.0963` | **`4.0001`** (`4.0000`) | `0.4999` | `0.5398` | `1.6733` | `0.9775` | `0.9348` / `-0.1107` |

*(Exact `IID` $\frac{1}{M^2}\mathrm{tr}(G_M) = 0.489491$ at $M=16$, $0.540311$ at $M=24$; all horizontal flip rates $\hat{p}_h \in [0.4990, 0.5009]$. Note `IID(1/2)` Rademacher $\mathbb{E}[Z(1.5)] = 0.9348 < 1$ reflects exact sub-Gaussianity $\ln\cosh(a) < a^2/2$, whereas `3x+d` surges `+45.08%` in $\mathrm{Var}(\Phi)$ and `+33.45%` in $\mathbb{E}[Z(1.5)]$ at $M = 24$ while remaining `100%` $d$-blind with `6`-map spread `dE = 0.00957`, `dVar = 0.02362`.)*

**Table 2B-1 — 1D Brownian & Dirichlet Bridge-GFF Covariance of Bulk Valuation Orbits (`N = 2,000` Length-`64` 512-bit Orbits/Ensemble):**

| Ensemble | $\bar{v}$ | $\hat{D} = \widehat{\mathrm{Var}}(W_{64})/64$ | $\widehat{\mathrm{Var}}(B_{32})$ | `relFrob_W` | `relFrob_B` | $\overline{\Delta\log_2 x}/\text{step}$ |
|---|---:|---:|---:|---:|---:|---:|
| *Exact IID Theory* | `2.00000` | `2.00000` | `32.0000` | `0.00000` | `0.00000` | `-0.41504` (`q=3`) |
| `3x+1` | `1.99739` | `1.90605` | `30.0326` | `0.01958` | `0.03711` | `-0.41243` |
| `3x-1` | `2.00259` | `2.05649` | `31.8424` | `0.02496` | `0.03505` | `-0.41763` |
| `3x+5` | `1.99910` | `2.07742` | `32.5866` | `0.01736` | `0.04192` | `-0.41414` |
| `3x-5` | `2.00163` | `1.92196` | `33.4456` | `0.03143` | `0.05728` | `-0.41667` |
| `3x+7` | `2.00938` | `2.15100` | `32.2633` | `0.07374` | `0.03326` | `-0.42442` |
| `3x+11` | `2.00570` | `2.06128` | `32.2930` | `0.02625` | `0.03925` | `-0.42073` |
| `5x+1` | `2.00183` | `1.98122` | `30.3554` | `0.01900` | `0.05605` | **`+0.32010`** |
| `7x+1` | `2.00711` | `2.03214` | `33.0709` | `0.01372` | `0.04316` | **`+0.80025`** |
| `F2[t]` | `1.99746` | `1.96492` | `31.5005` | `0.01424` | `0.06566` | **`-0.99746`** |
| **`SyncVM3(0.25)`** | `1.99183` | **`2.78974`** *(Th `2.65278`)* | **`40.1779`** | **`0.37682`** | **`0.27405`** | `-0.40687` |
| `IID(1/2)` | `2.00702` | `2.03193` | `32.4639` | `0.02184` | `0.04063` | `-0.42206` |

---

## 4. Instrument 3 — Cyclic NVG DGFF, Spatial-Markov Harmonic Split & LQG Chaos Atlas on All `413` Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Cyclic-Rotation Invariance, Spatial-Markov Pythagorean Orthogonal Decomposition & Arrangement Sensitivity on $\mathrm{NVG}(\mathbf{v})$):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{r=0}^{L-1} v_r$) be a primitive (aperiodic) cyclic valuation word, with centered valuations $\tilde{v}_j = v_j - S/L$, exact integer centered Vervaat altitude $\widetilde{H}_j = L(j S - L\sum_{r=0}^{j-1} v_r) - \sum_{u=0}^{L-1}(u S - L\sum_{r=0}^{u-1} v_r) \in \mathbb{Z}$, cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v}) \supseteq C_L$, combinatorial Laplacian $\mathcal{L}_{\mathrm{NVG}}$, and exact DGFF Green matrix $G = \mathcal{L}_{\mathrm{NVG}}^+ = (\mathcal{L}_{\mathrm{NVG}} + \frac{1}{L}\mathbf{1}\mathbf{1}^T)^{-1} - \frac{1}{L}\mathbf{1}\mathbf{1}^T$.

1. **Spatial-Markov Pythagorean Orthogonal Decomposition:** Define the canonical boundary set $\partial D := \{j : \widetilde{H}_j = \min_k \widetilde{H}_k\} \cup \{j : \widetilde{H}_j = \max_k \widetilde{H}_k\}$ (reducing generically to $\partial D = \{j_{\min}, j_{\max}\}$ when the extrema are unique) and interior $I := V \setminus \partial D$. Because $\mathrm{NVG}(\mathbf{v})$ is connected and $\partial D \neq \emptyset$, the principal submatrix $\mathcal{L}_{II}$ is strictly SPD, so for every $f : V \to \mathbb{R}$ (in particular $f = \tilde{\mathbf{v}}$) there exists a unique discrete harmonic extension $h_{\mathrm{harm}}$ satisfying $h_{\mathrm{harm}}|_{\partial D} = f|_{\partial D}$ and $(\mathcal{L}_{\mathrm{NVG}} h_{\mathrm{harm}})|_I = 0$, and the Dirichlet energy splits **orthogonally**:
   $$\mathcal{E}(f) = \mathcal{E}(h_{\mathrm{harm}}) + \mathcal{E}(f - h_{\mathrm{harm}}), \qquad 0 \le \frac{\mathcal{E}(h_{\mathrm{harm}})}{\mathcal{E}(f)} \le 1.$$
2. **Exact Cyclic-Rotation Invariance & Arrangement Sensitivity:** Under any cyclic shift $j \mapsto (j+k) \bmod L$, $\widetilde{H}_j$ translates verbatim without rounding error, so $\mathrm{NVG}(\mathrm{rot}_k(\mathbf{v})) \cong \mathrm{NVG}(\mathbf{v})$ and $\partial D$ shifts equivariantly. With GFF-scaled Vervaat altitudes $\hat{h}_j := \widetilde{H}_j \sqrt{\bar{G}_{\mathrm{diag}} / (\frac{1}{L}\sum_k \widetilde{H}_k^2)}$ (so $\frac{1}{L}\sum_j \hat{h}_j^2 = \bar{G}_{\mathrm{diag}} = \frac{1}{L}\mathrm{tr}(G)$), all `8` DGFF / LQG observables:
   1. $\bar{G}_{\mathrm{diag}} = \frac{1}{L}\mathrm{tr}(G)$ (`G_bar`),
   2. $\max_j G_{jj} / \bar{G}_{\mathrm{diag}}$ (`G_conc`),
   3. $\frac{1}{L}\ln\det'(\mathcal{L}_{\mathrm{NVG}})$ (`logdetL`),
   4. $\mathcal{E}(\tilde{\mathbf{v}}) / (L\,\mathrm{Var}(v))$ (`dir_E_v`),
   5. $\langle \tilde{\mathbf{v}}, G \tilde{\mathbf{v}} \rangle / (L\,\mathrm{Var}(v)\,\bar{G}_{\mathrm{diag}})$ (`dual_G_v`),
   6. $\frac{1}{L}\ln(\frac{1}{L}\sum_{j=0}^{L-1} \exp(\hat{h}_j - \frac{1}{2} G_{jj}))$ (`lqg_logZ`),
   7. $\max_j \hat{h}_j / \sqrt{\max_k G_{kk}}$ (`lqg_peak`),
   8. $\mathcal{E}(h_{\mathrm{harm}}) / \mathcal{E}(\tilde{\mathbf{v}})$ (`harm_frc`),
   are invariant under all $L$ cyclic rotations (and **bit-exact `0.000e+00`** under canonical minimal-rotation reduction), while genuinely sensitive to the cyclic ordering across permutations of the same multiset $\mathbf{v}$.

**Proof `[P3]`:**
(1) If $u \in \mathbb{R}^I$ satisfies $u^T \mathcal{L}_{II} u = 0$, extending $u$ by $0$ on $\partial D$ gives $\tilde{u}^T \mathcal{L}_{\mathrm{NVG}} \tilde{u} = 0$, forcing $\tilde{u}$ constant on connected $\mathrm{NVG}(\mathbf{v})$ and hence $\tilde{u} \equiv 0$ since $\partial D \neq \emptyset$; thus $\mathcal{L}_{II} \succ 0$ and $h_{\mathrm{harm}, I} = -\mathcal{L}_{II}^{-1}\mathcal{L}_{I,\partial D} f_{\partial D}$ is unique. Setting $h_0 := f - h_{\mathrm{harm}}$, we have $h_0|_{\partial D} = 0$ and $(\mathcal{L}_{\mathrm{NVG}} h_{\mathrm{harm}})|_I = 0$, hence
$$\langle h_0, \mathcal{L}_{\mathrm{NVG}} h_{\mathrm{harm}} \rangle = \sum_{i \in I} h_0(i)\cdot 0 + \sum_{b \in \partial D} 0 \cdot (\mathcal{L}_{\mathrm{NVG}} h_{\mathrm{harm}})(b) = 0.$$
Expanding $\mathcal{E}(h_{\mathrm{harm}} + h_0) = \mathcal{E}(h_{\mathrm{harm}}) + 2\langle h_0, \mathcal{L}_{\mathrm{NVG}} h_{\mathrm{harm}} \rangle + \mathcal{E}(h_0)$ yields the exact Pythagorean identity; positivity of $\mathcal{E}(h_{\mathrm{harm}})$ and $\mathcal{E}(h_0)$ gives $0 \le \mathcal{E}(h_{\mathrm{harm}})/\mathcal{E}(f) \le 1$.  
(2) Under cyclic shift by $k$, prefix altitude satisfies $H'_j = H_{(j+k)\bmod L} - H_k$, so centering cancels $-H_k$ identically ($\widetilde{H}'_j = \widetilde{H}_{(j+k)\bmod L}$ in $\mathbb{Z}$). Thus the cyclic shift is a graph isomorphism preserving $\mathcal{L}_{\mathrm{NVG}}$, $G$, $\partial D$, $\tilde{\mathbf{v}}$, $\hat{h}$, and $h_{\mathrm{harm}}$ equivariantly, keeping all `8` scalar functionals invariant. $\blacksquare$

### 4.2 Computational Verification (`[C]` — `inst3_cycle_dgff.c`, `5.99 s`, `0` Failures)

- **Primitive Cycle Census ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` real primitive cycles** ($\max L = 167$, $\max x_{\min} = 16{,}099$) — `3x+d (d>0)`: `92` StratA, `41` StratB; `3x+d (d<0)`: **`0` StratA** (exact empty, since $x_{\min} < |d| \implies (3x_{\min}-|d|)/2^v < x_{\min}$), `79` StratB (`120` pooled `3x+d` StratB); `5x+d (d>0)`: `34` StratA, `74` StratB; `5x+d (d<0)`: `10` StratA, `21` StratB; `7x+d`: `14` StratA, `48` StratB (`62` all).
- **Self-Tests (`0` Failures):**
  - Exact $\mathcal{L}_{\mathrm{NVG}} G = I - \frac{1}{L}J$ across all `413` cycles: **`max_res_LG = 2.665e-15`** (`<= 1e-13`).
  - Exact Spatial-Markov Pythagorean split across all `413` cycles: **`max_res_Pyth = 1.569e-15`** (`<= 1e-13`).
  - Cyclic-rotation invariance across all **`6,017` non-trivial shifts**: canonical **`0.000e+00`** (bit-exact), raw uncanonicalized **`4.619e-14`**.
  - Arrangement sensitivity: **`8 / 8`** observables shift strictly (`> 1e-6`) on test pair `(1,1,1,2,2,3,4)` vs `(1,2,1,3,1,4,2)`; across all `413` real cycles (exact Welford variance, $\mathrm{sd} > 10^{-9}$), `407/413` cycles have $\mathrm{Var}_{\mathcal{P}} > 0$ on `G_bar, G_conc, logdetL, dual_G_v, lqg_logZ, lqg_peak`, `405/413` on `harm_frc`, and `401/413` on `dir_E_v` (the `6` invariant cycles are length-5/6 multisets with a unique dihedral orbit).

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($R = 100$ for $L \le 40$, $R = 40$ for $L > 40$):**

| Stratum | $N$ | `G_bar` | `G_conc` | `logdetL` | `dir_E_v` | `dual_G_v` | `lqg_logZ` | `lqg_peak` | `harm_frc` | `max\|Z\|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.83` | `+0.59` | `+0.85` | `+0.32` | `+1.83` | `-2.06` | `-1.80` | `-2.16` | `2.16` |
| `3x+d d>0 StratB` | 41 | `+0.61` | `-0.57` | `-0.64` | `-0.67` | `+0.48` | `+1.03` | `+0.60` | `+0.72` | `1.03` |
| `3x+d d<0 StratB` | 79 | `+0.71` | `-1.35` | `-0.97` | `-0.33` | `-1.57` | `-1.44` | `-0.76` | `+0.73` | `1.57` |
| **`3x+d Pooled B`** | **120** | **`+0.93`** | **`-1.43`** | **`-1.17`** | **`-0.66`** | **`-0.99`** | **`-0.57`** | **`-0.27`** | **`+1.01`** | **`1.43`** |
| `5x+d d>0 StratA` | 34 | `+1.10` | `-0.67` | `-1.29` | `-1.26` | `-0.24` | `-1.24` | `-1.19` | `+0.22` | `1.29` |
| `5x+d d>0 StratB` | 74 | `-0.99` | `+0.58` | `+0.98` | `+1.64` | `-1.41` | `-1.40` | `-0.55` | `-0.95` | `1.64` |
| `5x+d d<0 StratA` | 10 | `-0.17` | `-0.74` | `-0.14` | `-0.08` | `+0.74` | `+0.04` | `+0.59` | `+2.01` | `2.01` |
| `5x+d d<0 StratB` | 21 | `-3.43` | `+1.86` | `+3.16` | `+2.47` | `+2.90` | `-1.67` | `-1.93` | `+0.40` | `3.43` |
| `7x+d StratA` | 14 | `-0.60` | `+0.58` | `+0.58` | `+0.61` | `+0.57` | `+2.00` | `+1.99` | `+0.62` | `2.00` |
| `7x+d StratB` | 48 | `-0.50` | `+1.13` | `+0.60` | `+0.33` | `+0.26` | `-1.18` | `-1.23` | `-0.20` | `1.23` |
| `7x+d All` | 62 | `-0.73` | `+1.27` | `+0.81` | `+0.59` | `+0.50` | `-0.09` | `-0.14` | `+0.12` | `1.27` |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Exact Uniform Composition Null $\mathcal{G}(L, S)$:**

| Stratum | $N$ | `G_bar` | `G_conc` | `logdetL` | `dir_E_v` | `dual_G_v` | `lqg_logZ` | `lqg_peak` | `harm_frc` | `max\|Z\|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.94` | `+0.63` | `+0.92` | `+1.15` | `-0.15` | `-2.32` | `-2.21` | `-2.61` | `2.61` |
| `3x+d d>0 StratB` | 41 | `+0.78` | `-0.81` | `-0.94` | `+0.46` | `-1.02` | `+0.69` | `+0.47` | `+0.92` | `1.02` |
| `3x+d d<0 StratB` | 79 | `+0.81` | `-1.31` | `-1.07` | `-0.73` | `-0.09` | `-1.56` | `-0.91` | `+0.11` | `1.56` |
| **`3x+d Pooled B`** | **120** | **`+1.12`** | **`-1.53`** | **`-1.42`** | **`-0.32`** | **`-0.67`** | **`-0.86`** | **`-0.46`** | **`+0.63`** | **`1.53`** |
| `5x+d d>0 StratA` | 34 | `+0.96` | `-0.56` | `-1.12` | `+0.26` | `-1.22` | `-1.48` | `-1.37` | `+0.74` | `1.48` |
| `5x+d d>0 StratB` | 74 | `-0.80` | `+0.37` | `+0.81` | `-0.21` | `+0.92` | `-0.49` | `+0.03` | `-0.91` | `0.92` |
| `5x+d d<0 StratA` | 10 | `-0.03` | `-0.87` | `-0.33` | `+0.54` | `-0.36` | `+0.00` | `+0.52` | `+2.38` | `2.38` |
| `5x+d d<0 StratB` | 21 | `-3.41` | `+2.01` | `+3.19` | `+2.09` | `+1.50` | `-2.08` | `-1.96` | `+1.02` | `3.41` |
| `7x+d StratA` | 14 | `-0.57` | `+1.04` | `+0.55` | `-0.37` | `+0.63` | `+2.11` | `+1.88` | `-0.17` | `2.11` |
| `7x+d StratB` | 48 | `-1.25` | `+0.82` | `+1.39` | `+0.61` | `+0.61` | `-1.05` | `-0.70` | `-0.09` | `1.39` |
| `7x+d All` | 62 | `-1.37` | `+1.21` | `+1.48` | `+0.36` | `+0.84` | `+0.08` | `+0.28` | `-0.16` | `1.48` |

*(Global family audit across all `128` disjoint `(stratum x observable x null)` cells: `max |Z_P| = 3.43`, `max |Z_G| = 3.41`, **`0 / 128`** significant at $\alpha = 0.01$ Bonferroni threshold `3.57`.)*

---

## 5. Structural Autopsy & Kill-Switch Verdict (`[R]`)

1. **Why DGFF, Green-Function Logarithmic Correlations & LQG Chaos Fail as a Collatz Obstruction (`[R]`):**
   - **Exact $2$-Adic & Prime-Modular Isomorphism Lock (`[P1a]`, `[P1b]`):** Every graph-Laplacian DGFF and LQG functional on $U(H_k^{(q,d)})$, $\widetilde{H}_k^{(q,d)}$, and $\mathcal{S}_p^{(q,d)}(4)$ ($p \nmid d$) depends strictly on graph isomorphism class, locking `3x+1` bit-for-bit onto cycle-bearing `3x-1` and `3x+5` (and on $2$-adic quotients onto divergent `5x+1` and `7x+1`).
   - **Bulk Carry-Induced LQG Boost Is Purely $q$-Dependent and $100\%$ $d$-Blind (`[P2a]`, `[P2b]`):** While carry suppression $p_v = (q-1)/(2q) < 1/2$ produces a genuine `+45%` 2D DGFF variance boost and `+33%` LQG multiplicative-chaos surge over `IID(1/2)` white noise and carry-free $\mathbb{F}_2[t]$, the shift is governed solely by $q$ and cannot distinguish `3x+1` from `3x-1, 3x+5, 3x-5, 3x+7, 3x+11`. Likewise, 1D centered valuation walks converge universally to exact Brownian/Dirichlet Bridge-GFF covariance $2\min(s, t)$.
   - **Complete Null Collapse on Real Primitive Cycles (`[P3]`):** Even on the cycle-specific cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v})$ — where every DGFF variance, thick-point concentration, log-determinant free energy, Dirichlet/dual GFF action, LQG chaos partition function, and Spatial-Markov harmonic energy fraction is strictly arrangement-sensitive and bit-exact rotation-invariant — real primitive `3x+d` cycles sit squarely at null equilibrium against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (`3x+d` Pooled Stratum B `max |Z_P| = 1.43`, `max |Z_G| = 1.53`; `0 / 128` Bonferroni hits). Logarithmic Green-function correlations and LQG thick-point geometry are blind to the Diophantine divisibility constraint $(2^S - 3^L) \mid d \cdot C(\mathbf{v})$.

2. **Final Verdict (`[R]`):** **Elimination Filter Test `473` (`C446`) is closed as `KILLED` (`0` LOC Lean).** Five exact, independently replayed structural theorems (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`, `[P3]`) are harvested as permanent barrier evidence.
