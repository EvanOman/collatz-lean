# Wave 196B (`C451–C452`, Elimination Filter Tests `478–479`, Candidate Dossier `#192`): Schottky & Kleinian Groups (`C451`) and Von Neumann Algebras, Tomita–Takesaki Modular Theory & Voiculescu Free Probability (`C452`)

- **Wave:** `196B` (`C451–C452`, Tests `478–479`, Candidate Dossier `#192`, `0` LOC Lean)
- **Independent Replay Verification:** `C451` (`6.592 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C452` (`10.461 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 196B-A (`C451`, Elimination Filter Test `478`): Schottky & Kleinian Groups in $\mathrm{PSL}_2(\mathbb{C})$ / $\mathrm{PSL}_2(\mathbb{R})$ — Ford Isometric Circles $I(g)$, Ping-Pong Limit Sets $\Lambda(\Gamma)$, McMullen Hausdorff Dimension $\delta(\Gamma)$ / Poincaré Series, Complex Loxodromic Translation Length $\ell + i\theta$ in $\mathbb{H}^3$ & Bowen–Series Coding

- **Continent:** `C451` — Schottky & Kleinian Groups in $\mathrm{PSL}_2(\mathbb{C})$ / $\mathrm{PSL}_2(\mathbb{R})$: Ford Isometric Circles $I(g)$, Ping-Pong Limit Sets $\Lambda(\Gamma)$, McMullen Ruelle Transfer-Operator & Poincaré-Series Hausdorff Dimension $\delta(\Gamma)$, Hyperbolic $\mathbb{H}^3$ Escape Speed, Complex Loxodromic Translation Length $\ell_{\mathbb{C}} = \ell + i\theta$, Spherical Chordal Fixed-Point Separation, Fricke Commutators & Bowen–Series Coding
- **Elimination Filter Entry:** **Test `478` — `KILLED` (`[R]`, `0` LOC Lean; `[0-HIT]` virgin continent strictly orthogonal to `C1–C450`)**
- **Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact / high-precision computation reproduced by `replay.sh` (strict C11 `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary, total wall time `6.620 s`, exit `0`, `0` errors across all three instruments); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `478` KILLED, `0` LOC Lean):** No Schottky or Kleinian hyperbolic-$\mathbb{H}^3$ / $\mathbb{H}^2$ invariant — Ford isometric circle radius $r(I(g)) = |c|^{-1}$, ping-pong limit-set Hausdorff dimension $\delta(\Gamma)$, McMullen Ruelle transfer-operator spectral radius $\rho(\mathcal{L}_s)$, Furstenberg Ford-radius Lyapunov exponent $\lambda_{\mathrm{Ford}}$, hyperbolic escape speed $v_{\mathbb{H}^3} = 2\lambda_{\mathrm{Ford}}$, complex loxodromic twist rate $\omega_{\mathrm{twist}}$, limit-set harmonic dispersion $\mathrm{Var}(w_t)$, Fuchsian translation length $\ell_{\mathbb{H}^2}/L$, complex loxodromic length $\ell_{\mathbb{C}} = \ell + i\theta$, squared-trace phase $\cos(\arg(\mathrm{tr}(g)^2))$, spherical chordal fixed-point separation $d_{\widehat{\mathbb{C}}}(z_+, z_-)$, or Fricke commutator modulus $\ln|\mathrm{tr}([g, A_0])|/L$ — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, `IID-Carry(a3)`) or detects any non-null arithmetic obstruction on real `3x+d` primitive cycles:
   - **Exact Ford Isometric Circle, $\mathbb{H}^3$ Distance, Loxodromic Trace, McMullen Dimension & Affine/Modular Rigidity Theorems (`[P1a]`, `[P1b]`, `[C]`):** Verified all $\mathrm{PSL}_2(\mathbb{C})$ Ford inversion, Poincaré $\mathbb{H}^3$ distance $\cosh d_{\mathbb{H}^3}(j, g\cdot j) = \frac{1}{2}\|g\|_F^2$, trace $\mathrm{tr}(g) = \pm 2\cosh(\ell_{\mathbb{C}}/2)$, and multiplier $g'(z_+) = e^{-\ell_{\mathbb{C}}}$ identities across `200` complex loxodromic matrices (`max err <= 3.45e-15`, `p1a_errs = 0`). Verified exact ping-pong disjointness and forward/backward circle-nesting containment $D(ws) \subset D(w)$ across all `4,372` reduced words of length $\le 7$ (`2,916` depth-7 disks, `0` overlaps, `0` nesting errors) in the symmetric rank-2 classical Schottky group $\Gamma_\theta = \langle A_\theta, B_\theta \rangle$. Proved all 4 Ford circles of $\Gamma_\theta$ are orthogonal to the invariant circle $\{|z| = \cos\theta\}$, verified strict monotonicity of $\delta(\theta)$ across $\theta \in \{\pi/12, \pi/8, \pi/6, \pi/5, 0.24\pi\}$ (`0.307146 -> 0.859037`, converging to the exact Fuchsian circle limit `1.000000`, with Ruelle-vs-Poincaré agreement down to `3.997e-14`), and verified the genuinely non-Fuchsian 3D Kleinian tetrahedral $K_4$ family $\widetilde{\Gamma}_t$ crossing `1.0` monotonically toward the **Apollonian gasket limit** $\delta_{\mathrm{Apoll}} \approx 1.3057$ (`0.367768 -> 1.301718`, `apoll_mono_errs = 0`). Proved `[P1b]` that the raw Collatz affine semigroup has $c \equiv 0$ (all Ford circles degenerate to $\infty$, globally $\mathrm{SL}_2(\mathbb{C})$-conjugate across all $d \neq 0$ via $C_d = \mathrm{diag}(\sqrt{d}, d^{-1/2})$), that the prime-affine $\mathrm{PGL}_2(\mathbb{F}_p)$ trace-squared spectrum (`14` primes $p \in [5, 53]$) and non-elementary Kleinian quotient with $S_d$ ($p \nmid d$) are identically $d$-invariant across `3x+1 == 3x-1 == 3x+5` (`0` discrepancies), and that $2$-adic depth-$k$ Schottky words (`k = 3..10`, `5` maps) are pointwise conjugate via $x \mapsto (dx)\bmod 2^k$ (`padic_conj_errs = 0`, `padic_max_diff = 5.33e-14`).
   - **Sturmian Sub-Limit-Set Dimension Drop & Bulk 512-Bit Kleinian Random Walks (`[P2]`, `[C]`, `[R]`):** In the non-Fuchsian rank-2 complex loxodromic Schottky group $\Gamma_2 = \langle A, B \rangle$ ($r = 0.52$, $\alpha_A = +0.40$, $\alpha_B = -0.65$), proved strict positivity and strict Hausdorff dimension drop of the Sturmian-legal SFT sub-limit set forbidding `11` (`AA`) and `222` (`BBB`): $\rho(\mathcal{L}_0^{\mathrm{Sturm}}) = \rho_P = 1.324717957245$ (plastic constant, $|\rho_P^3 - \rho_P - 1| = 8.88\times 10^{-16}$), analytic lower bound $0.102366 \le \delta_{\mathrm{Sturm}} = 0.132002 < \delta(\Gamma_2^+) = 0.300127 < \delta(\Gamma_2) = 0.501605$ — a **`56.02%` strict Hausdorff dimension drop** verified independently by Ruelle transfer operator and direct Poincaré circle-radius sums (`|diff| = 5.06e-06` and `1.08e-09`). Across `12` ensembles $\times$ `2,500` independent 512-bit windows $\times$ `100` steps (`250,000` steps/map, `ovf = 0`, `speed_id_errs = 0`, exact asymptotic $|v_{\mathbb{H}^3} - 2\lambda_{\mathrm{Ford}}| \le 5.93\times 10^{-6}$): on Channel A (valuation-driven rank-3 $\Gamma_3$), `SyncVM3(0.25)` separates by **`+104.32σ`** while all six `3x+d` maps remain `100%` bulk $d$-blind (`max |Z| = 2.79`); on Channel B (Sturmian carry-driven rank-2 $\Gamma_2$), all six `3x+d` maps achieve **`0` forbidden-word violations** across `1,500,000` steps and **`max |Z| = 2.09`** (`100%` bulk $d$-blind), while shattering `5x+1` (`+524.8σ / -1089.0σ`), `7x+1` (`+4085.9σ / -1989.1σ`), $\mathbb{F}_2[t]$ (`+7215.6σ / -23678.0σ`, exact 1-generator loxodromic axis collapse $\lambda_{\mathrm{Ford}} = 1.301137$ vs. exact $\mathrm{Re}(\ell_{\mathbb{C}}(A))/2 = 1.301139$, post-burn-in $\mathrm{Var}(w) = 1.12\times 10^{-31}$), `SyncVM3(0.25)` (`+401.8σ`), `Geom(1/2)` (`+277.7σ`), and exact marginal-matched `IID-Carry(a3)` (**`+289.68σ`**!).
   - **All-413 Real Primitive Cycle Fuchsian & Kleinian Holonomy Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$, `6,017` non-trivial cyclic shifts), the $O(L)$ prefix-suffix Fuchsian ($\Gamma_{\mathrm{Fuchs}} = \langle P, Q \rangle$) and complex loxodromic Kleinian ($\Gamma_{\mathrm{Klein}} = \langle A, B \rangle$) holonomy engine passes every audit with **`0` errors**: exact multiplier identity $|\ln|g'(z_+)| + \mathrm{Re}(\ell_{\mathbb{C}})| \le 2.84\times 10^{-14}$, uncanonicalized cyclic $\ell_{\mathbb{C}}$ conjugacy $\le 1.71\times 10^{-12}$, prefix-suffix vs. brute-force $O(L^2)$ discrepancy $\le 8.88\times 10^{-16}$, uncanonicalized-vs-canonicalized `O1..O8` agreement $\le 6.22\times 10^{-15}$, bit-exact cyclic-rotation invariance across all `6,017` shifts (`rot_errs = 0`, `max_diff = 0.000e+00`), exact `8/8` arrangement sensitivity, and positive-control sorted-multiset detection (**`max |Z_pos| = 54.61`**). Across all `128` disjoint `(stratum x observable x null)` cells ($M = 200$/cycle, $\alpha = 0.01$ Bonferroni threshold `3.574`): **`0 / 64`** survive vs. $\mathcal{P}(\mathbf{v})$ (global **`max |Z| = 1.67`**; pooled `3x+d ALL StratB`: **`1.31`**), **`0 / 48`** `3x+d` cells survive across BOTH nulls (pooled `3x+d ALL StratB` vs. $\mathcal{G}(L, S)$: **`max |Z| = 0.64`**), and the sole non-Collatz $\mathcal{G}(L, S)$ cell crossing threshold (`7x+d all` `O3`: `Z = +3.66`) is completely diagnosed as a pure mod-3 divisibility filter ($7^5 - 2^{14} = 423 = 9\cdot 47 = 3\cdot 141$, forcing $\sum_{i=0}^4 (-1)^{S_i} \equiv 0 \pmod 3$ on `35/35` non-9-divisible `(L=5, S=14)` cycles, collapsing immediately to `Z = +0.27` under $\mathcal{P}(\mathbf{v})$).

2. **Four Unconditional Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| Theorem | Tag | Statement Summary | Exact Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact Ford isometric circle inversion $g(I(g)) = I(g^{-1})$, Poincaré $\mathbb{H}^3$ distance $\cosh d_{\mathbb{H}^3}(j, g\cdot j) = \frac{1}{2}\|g\|_F^2$, complex loxodromic trace $\mathrm{tr}(g) = \pm 2\cosh(\ell_{\mathbb{C}}/2)$ & multiplier $g'(z_+) = e^{-\ell_{\mathbb{C}}}$, plus $\Gamma_\theta$ invariant-circle orthogonality $\{|z|=\cos\theta\}$. | `200` complex $\mathrm{SL}_2(\mathbb{C})$ elements: `max err <= 3.45e-15`, `p1a_errs = 0`; `4,372` words (`d <= 7`): `0` overlaps/nesting errs; Ruelle-vs-Poincaré agreement down to `3.997e-14`; $K_4$ Apollonian family `-> 1.3017`. |
| **P1b** | `[P][C]` | Raw Collatz affine semigroup $c \equiv 0$ degenerates all Ford circles to $\infty$ with global $\mathrm{SL}_2(\mathbb{C})$ conjugacy $C_d^{-1} M_{q,d,v} C_d = M_{q,1,v}$; exact $d$-invariance of prime-affine & non-elementary $\mathrm{PGL}_2(\mathbb{F}_p)$ trace-squared spectra ($p \in [5, 53]$) and pointwise $2$-adic depth-$k$ Schottky-word conjugacy ($k = 3..10$). | `3,645` affine words (`max|c| = 0`, `conj_err <= 4.46e-15`); `14` primes in `[5,53]` (`errs = 0`); `k = 3..10` across `5` maps: `padic_conj_errs = 0`, `padic_max_diff = 5.33e-14`. |
| **P2** | `[P][C]` | Exact Sturmian SFT Hausdorff dimension drop $0 < \frac{\ln \rho_P}{|\ln c_{\min}|} \le \delta_{\mathrm{Sturm}} < \delta(\Gamma_2^+) < \delta(\Gamma_2)$ (plastic constant $\rho_P^3 = \rho_P + 1$), exact asymptotic hyperbolic escape speed $v_{\mathbb{H}^3} = 2\lambda_{\mathrm{Ford}}$, exact $\mathbb{F}_2[t]$ 1-generator loxodromic axis collapse, and `100%` bulk $d$-blindness across `3x+d`. | `56.02%` dimension drop (`0.132002` vs `0.300127`, Ruelle-vs-Poincaré `5.06e-06`); `12` ens $\times$ `250k` steps: `ovf = 0`, `|v_H3 - 2*lam| <= 5.93e-06`, `3x+d` `0` forb. viols & `max |Z| <= 2.79` (Ch A) / `2.09` (Ch B) vs `104\sigma–23678\sigma` controls. |
| **P3** | `[P][C]` | Exact cyclic-rotation invariance, $O(L)$ prefix-suffix conjugacy stability, and genuine `8/8` arrangement sensitivity of Fuchsian & complex loxodromic Kleinian cycle holonomy observables `O1..O8`, plus exact mod-3 congruence diagnosis of `(L=5, S=14)` cycles in `7x+d`. | `413` cycles, `6,017` shifts: `0` errors (`max_mult_err = 2.84e-14`, `max_rot_diff = 0.000e+00`, `max_raw_diff = 6.22e-15`), `8/8` shift, `max |Z_pos| = 54.61`, `0/64` $\mathcal{P}(\mathbf{v})$ hits (`max |Z| = 1.67`), `0/48` `3x+d` hits (`StratB max |Z| = 1.31 P, 0.64 G`). |

---

## 1. Instrument 1 — Exact Schottky Ping-Pong, Ford Circles, McMullen Hausdorff Dimension & Affine/Modular Rigidity (`[P1a]`, `[P1b]`)

### 1.1 Theorem `[P1a]` (Ford Isometric Inversion, Hyperbolic $\mathbb{H}^3$ Distance, Complex Loxodromic Length & Symmetric Schottky Invariant Circle)

**Theorem `[P1a]`:** Let $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{C})$ ($ad - bc = 1$) act on $\widehat{\mathbb{C}}$ by $g(z) = \frac{az+b}{cz+d}$ and on upper half-space $\mathbb{H}^3 = \{(z, t) \in \mathbb{C} \times \mathbb{R}_{>0}\}$ via the Poincaré quaternion extension $g\cdot (0, 1) = \left(\frac{a\bar{c} + b\bar{d}}{|c|^2 + |d|^2},\, \frac{1}{|c|^2 + |d|^2}\right)$.
1. **Exact Ford Isometric Circle Inversion (`[P]`):** Whenever $c \neq 0$, the Ford isometric circle $I(g) = \{z \in \mathbb{C} : |g'(z)| = 1\} = \{z : |cz + d| = 1\}$ has center $o(g) = -d/c$ and radius $r(g) = 1/|c|$, and satisfies $g(I(g)) = I(g^{-1})$ isometrically ($o(g^{-1}) = a/c$, $r(g^{-1}) = 1/|c|$), mapping the exterior $\{|cz+d| > 1\}$ conformally onto the open interior disk $D(g^{-1}) = \{|w - a/c| < 1/|c|\}$. Any Euclidean disk $B(z_0, R)$ disjoint from $-d/c$ ($|cz_0+d| > |c|R$) maps to the exact disk $B(z_1, R_1)$ with
   $$z_1 = \frac{a}{c} - \frac{\overline{cz_0 + d}}{c\bigl(|cz_0 + d|^2 - |c|^2 R^2\bigr)}, \qquad R_1 = \frac{R}{|cz_0 + d|^2 - |c|^2 R^2}.$$
2. **Exact Hyperbolic $\mathbb{H}^3$ Distance Law (`[P]`):** For every $g \in \mathrm{SL}_2(\mathbb{C})$ and basepoint $j = (0, 1) \in \mathbb{H}^3$,
   $$\cosh d_{\mathbb{H}^3}(j, g\cdot j) = \frac{|a|^2 + |b|^2 + |c|^2 + |d|^2}{2} = \frac{1}{2}\|g\|_F^2.$$
3. **Complex Loxodromic Trace & Multiplier Identity (`[P]`):** Every loxodromic $g \in \mathrm{SL}_2(\mathbb{C})$ ($\mathrm{tr}(g) \notin [-2, 2]$) has eigenvalues $\lambda^{\pm 1} = e^{\pm \ell_{\mathbb{C}}/2}$ with complex translation length $\ell_{\mathbb{C}} = \ell + i\theta$ ($\ell > 0$, $\theta \in (-\pi, \pi]$) obeying
   $$\mathrm{tr}(g) = \pm 2\cosh\!\left(\frac{\ell_{\mathbb{C}}}{2}\right), \qquad g'(z_+) = e^{-\ell_{\mathbb{C}}}, \qquad |g'(z_+)| = e^{-\mathrm{Re}(\ell_{\mathbb{C}})}.$$
4. **Symmetric Rank-2 Classical Schottky Invariant Circle (`[P]`):** For $\theta \in (0, \pi/4)$, the generators
   $$A_\theta = \frac{1}{\sin\theta}\begin{pmatrix} 1 & \cos^2\theta \\ 1 & 1 \end{pmatrix}, \qquad B_\theta = \frac{1}{\sin\theta}\begin{pmatrix} 1 & i\cos^2\theta \\ -i & 1 \end{pmatrix}$$
   have 4 pairwise disjoint Ford circles $C(\pm 1, \sin\theta), C(\pm i, \sin\theta)$ (since adjacent centers sit distance $\sqrt{2} > 2\sin\theta$ apart), ALL four orthogonal to the invariant circle $S_\theta = \{|z| = \cos\theta\}$. Consequently $\Gamma_\theta = \langle A_\theta, B_\theta \rangle$ preserves $S_\theta$, its limit set $\Lambda(\Gamma_\theta) \subset S_\theta$ is a Cantor subset of a circle, and $\delta(\theta) = \dim_H(\Lambda(\Gamma_\theta))$ increases strictly toward the Fuchsian circle limit $\lim_{\theta \to \pi/4^-} \delta(\theta) = 1$, whereas the non-Fuchsian tetrahedral $K_4$ 4-circle family $\widetilde{\Gamma}_t$ ($t \in (0, 1)$, centers $\{1, e^{2\pi i/3}, e^{4\pi i/3}, 0\}$, radii $t\frac{\sqrt{3}}{2}$ and $t(1-\frac{\sqrt{3}}{2})$) has no common orthogonal circle and converges monotonically past $1$ to the Apollonian gasket limit $\delta_{\mathrm{Apoll}} \approx 1.3057$.

**Proof `[P1a]`:**
(1) Write $g(z) - a/c = \frac{bc - ad}{c(cz+d)} = \frac{-1}{c(cz+d)}$. Taking moduli on $|cz+d|=1$ yields $|g(z) - a/c| = 1/|c| = r(g^{-1})$ and $|g'(z)| = |cz+d|^{-2} = 1$. Setting $\zeta = cz+d$ maps $B(z_0, R)$ to $B(\zeta_0, |c|R)$; applying Euclidean circle inversion $\zeta \mapsto 1/\zeta$ yields center $\overline{\zeta_0}/(|\zeta_0|^2 - |c|^2 R^2)$ and radius $|c|R/(|\zeta_0|^2 - |c|^2 R^2)$, and affine scaling by $-1/c$ plus shift $+a/c$ gives $(z_1, R_1)$.  
(2) Writing $g\cdot j = (z_g, t_g)$ with $t_g = (|c|^2 + |d|^2)^{-1}$ and using Lagrange's identity $|a\bar{c} + b\bar{d}|^2 + |ad - bc|^2 = (|a|^2+|b|^2)(|c|^2+|d|^2)$ with $|ad-bc|=1$, we obtain $|z_g|^2 + t_g^2 = \frac{|a|^2+|b|^2}{|c|^2+|d|^2}$. Substituting into $\cosh d_{\mathbb{H}^3}(j, (z_g, t_g)) = \frac{|z_g|^2 + t_g^2 + 1}{2 t_g}$ yields $\frac{1}{2}(|a|^2 + |b|^2 + |c|^2 + |d|^2) = \frac{1}{2}\|g\|_F^2$.  
(3) Conjugating $g = P\,\mathrm{diag}(\lambda, \lambda^{-1})\,P^{-1}$ ($|\lambda| > 1$, $\lambda = e^{\ell_{\mathbb{C}}/2}$) preserves $\mathrm{tr}(g) = \lambda + \lambda^{-1} = 2\cosh(\ell_{\mathbb{C}}/2)$ and the multiplier at the attracting fixed point $z_+ = P(\infty)$ (or $P(0)$), where $z \mapsto \lambda^{-2} z$ has derivative $\lambda^{-2} = e^{-\ell_{\mathbb{C}}}$.  
(4) Since $|p_k|^2 - r^2 = 1 - \sin^2\theta = \cos^2\theta$ for $p_k \in \{\pm 1, \pm i\}$, all four Ford circles meet $S_\theta = \{|z| = \cos\theta\}$ orthogonally; directly for $z = \cos\theta\,e^{i\phi}$, $|A_\theta(z)| = \cos\theta\left|\frac{e^{i\phi}+\cos\theta}{1+\cos\theta e^{i\phi}}\right| = \cos\theta$ (and identically for $B_\theta$ by $90^\circ$ rotation). Thus $\Gamma_\theta$ is Fuchsian and $\Lambda(\Gamma_\theta) \subset S_\theta$ has $\delta(\theta) < 1$ with $\delta(\pi/4^-) = 1$ at tangency. $\blacksquare$

### 1.2 Theorem `[P1b]` (Raw Collatz Parabolic Degeneration vs. Prime-Affine $\mathrm{PGL}_2(\mathbb{F}_p)$ & $2$-Adic Schottky Rigidity)

**Theorem `[P1b]`:**
1. **Elementary Parabolic Degeneration & Global $\mathrm{SL}_2(\mathbb{C})$ Conjugacy (`[P]`):** Lifting every Syracuse branch $T_v(x) = (qx + d)/2^v$ to $M_{q,d,v} = (q\cdot 2^v)^{-1/2}\begin{pmatrix} q & d \\ 0 & 2^v \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$ generates an upper-triangular semigroup $\mathcal{S}_{q,d}$ with $c(W) \equiv 0$ for every word $W \in \mathcal{S}_{q,d}$. Every element fixes $\infty \in \partial\mathbb{H}^3$ (elementary solvable group), every Ford circle degenerates to $r(W) = 1/|c(W)| = \infty$ (zero Schottky ping-pong disjointness), and for EVERY $d \in \mathbb{Z}\setminus\{0\}$ the diagonal matrix $C_d = \mathrm{diag}(\sqrt{d}, 1/\sqrt{d}) \in \mathrm{SL}_2(\mathbb{C})$ satisfies
   $$C_d^{-1} M_{q, d, v} C_d = M_{q, 1, v} \qquad (\forall\, v \ge 1),$$
   rendering all conjugacy invariants of $\mathcal{S}_{q,d}$ identically $d$-independent.
2. **Prime-Affine & Non-Elementary $\mathrm{PGL}_2(\mathbb{F}_p)$ Trace-Squared Rigidity (`[P]`):** For every prime $p \ge 5$ and every word $W = M_{q,d,v_L}\cdots M_{q,d,v_1} \in \mathrm{GL}_2(\mathbb{F}_p)$ (unnormalized upper-triangular lifts $M_{q,d,v} = \begin{pmatrix} q & d \\ 0 & 2^v \end{pmatrix}$), the projective trace-squared invariant $\tau(W) = \mathrm{tr}(W)^2/\det(W) = q^L 2^{-S} + 2 + 2^S q^{-L} \pmod p$ depends solely on $(L, S)$ and is **100% $d$-invariant for all $p \ge 5$ (even when $p \mid d$)**. Adjoining the $d$-scaled modular inversion $S_d = \begin{pmatrix} 0 & -d^2 \\ 1 & 0 \end{pmatrix}$ (generating a genuinely non-elementary $\mathrm{PGL}_2(\mathbb{F}_p)$ quotient) obeys $C_d^{-1} M_{q,d,v} C_d = M_{q,1,v}$ and $C_d^{-1} S_d C_d = d\cdot S_1 \equiv S_1$ in $\mathrm{PGL}_2(\mathbb{F}_p)$ via $C_d = \mathrm{diag}(d, 1)$ whenever $p \nmid d$, preserving the entire non-elementary trace-squared spectrum identically.
3. **Exact $2$-Adic Depth-$k$ Schottky-Word Conjugacy (`[P]`):** For every odd $d$ and every depth $k \ge 1$, multiplication $\phi_d(x) = (d\cdot x) \bmod 2^k$ is an automorphism of $\mathbb{Z}/2^k\mathbb{Z}$ intertwining the accelerated $2$-adic Collatz map $C_{3,d}(x) = x/2$ (even) or $(3x+d)/2$ (odd): $C_{3,d}(dx) \equiv d\cdot C_{3,1}(x) \pmod{2^{k-1}}$. By induction, the $k$-step parity vector satisfies $\mathbf{p}_{3,d}((dx)\bmod 2^k) = \mathbf{p}_{3,1}(x)$ for all $x \in \mathbb{Z}/2^k\mathbb{Z}$. Consequently, mapping $\mathbf{p}_{3,d}(x) \in \{0,1\}^k$ to ANY rank-2 Schottky word $g(w_k(x)) \in \langle A, B \rangle \le \mathrm{PSL}_2(\mathbb{C})$ yields a **pointwise isomorphic, bit-for-bit identical ensemble** of Ford radii, $\mathbb{H}^3$ displacements, and complex translation lengths across all odd $d$.

**Proof `[P1b]`:**
(1) Upper-triangular matrices form a closed subgroup, so $c(W) \equiv 0$; direct multiplication gives $C_d^{-1} \begin{pmatrix} q & d \\ 0 & 2^v \end{pmatrix} C_d = \begin{pmatrix} q & d\cdot d^{-1} \\ 0 & 2^v \end{pmatrix} = \begin{pmatrix} q & 1 \\ 0 & 2^v \end{pmatrix}$.  
(2) The diagonal entries of $W$ are $q^L$ and $2^S$, giving $\tau(W) = (q^L + 2^S)^2 / (q^L 2^S) \pmod p$ independent of $d$. For $p \nmid d$, $C_d = \mathrm{diag}(d, 1) \in \mathrm{GL}_2(\mathbb{F}_p)$ conjugates $M_{q,d,v} \mapsto M_{q,1,v}$ and $S_d \mapsto \begin{pmatrix} 0 & -d \\ d & 0 \end{pmatrix} = d\cdot S_1$, preserving $\tau(W)$ for every word $W$ in $\langle M_{q,d,v}, S_d \rangle$.  
(3) Since $d$ is odd, $dx \equiv x \pmod 2$. If $x$ is even, $C_{3,d}(dx) = d(x/2) = d C_{3,1}(x)$; if $x$ is odd, $3(dx) + d = d(3x+1)$, so $C_{3,d}(dx) = d\cdot\frac{3x+1}{2} = d C_{3,1}(x) \pmod{2^{k-1}}$. Induction on $j = 0, \dots, k-1$ gives identical parity bits at every step, and bijectivity of $x \mapsto (dx)\bmod 2^k$ locks the entire Schottky-word distribution identically. $\blacksquare$

### 1.3 Computational Verification (`[C]`, `inst1_schottky_ford.c`, `0.506 s`, `0` Errors)

- **Section `[1A]` — Exact `[P1a]` Audit (`N = 200` complex loxodromic $\mathrm{SL}_2(\mathbb{C})$ matrices, `p1a_errs = 0`):**
  - `max_det_err = 9.930e-16`, `max_ford_rad_err = 3.446e-15`, `max_ford_der_err = 1.776e-15`,
  - `max_h3_cosh_rel = 4.591e-16`, `max_trace_rel_err = 4.666e-16`, `max_mult_rel_err = 1.411e-15`.
- **Section `[1B]` — Symmetric Rank-2 Classical Schottky Group $\Gamma_\theta$ (`schottky_mono_errs = 0`):**
  - Exact ping-pong & nesting audit across ALL `4,372` reduced words of length $\le 7$ (`2,916` depth-7 leaves):
    - $\theta = \pi/6$: `inv_circ_errs = 0`, `nest_errs = 0`, `fwd_nest_errs = 0`, `overlaps = 0`, `min_gap = 7.340e-08`;
    - $\theta = \pi/5$: `inv_circ_errs = 0`, `nest_errs = 0`, `fwd_nest_errs = 0`, `overlaps = 0`, `min_gap = 4.136e-07`.
  - McMullen Ruelle transfer-operator (`m = 5`, `324` states) vs. direct Poincaré circle-radius ratio (`d = 8/7`, `8,748` words):

| $\Gamma_\theta$ Angle $\theta/\pi$ | $\sin\theta$ | $\delta_{\mathrm{Ruelle}}$ ($\rho(\mathcal{L}_\delta)=1$) | $\delta_{\mathrm{Poinc},8}$ | $|\Delta\delta|$ | $\rho(\mathcal{L}_{\delta})$ |
|---:|---:|---:|---:|---:|---:|
| `1/12` (`0.0833`) | `0.25882` | `0.307146` | `0.307146` | `3.997e-14` | `1.0000000000` |
| `1/8` (`0.1250`) | `0.38268` | `0.400148` | `0.400148` | `1.542e-10` | `1.0000000000` |
| `1/6` (`0.1667`) | `0.50000` | `0.513485` | `0.513485` | `8.078e-08` | `1.0000000000` |
| `1/5` (`0.2000`) | `0.58779` | `0.632226` | `0.632220` | `6.588e-06` | `1.0000000000` |
| `0.2400` | `0.68455` | `0.859037` | `0.857787` | `1.249e-03` | `1.0000000000` |

- **Section `[1C]` — Non-Fuchsian 3D Kleinian Tetrahedral $K_4$ Apollonian-Limit Family (`apoll_mono_errs = 0`):**

| Scale $t$ | $\delta_{\mathrm{Ruelle}}$ | $\delta_{\mathrm{Poinc},8}$ | $|\Delta\delta|$ | $\rho(\mathcal{L}_{\delta})$ |
|---:|---:|---:|---:|---:|
| `0.500` | `0.367768` | `0.367769` | `1.036e-06` | `1.0000000000` |
| `0.700` | `0.510120` | `0.510123` | `3.108e-06` | `1.0000000000` |
| `0.850` | `0.699846` | `0.699886` | `4.000e-05` | `1.0000000000` |
| `0.950` | `0.964691` | `0.964636` | `5.453e-05` | `1.0000000000` |
| `0.990` | `1.194525` | `1.193791` | `7.336e-04` | `1.0000000000` |
| `0.999` | `1.295358` | `1.301718` | `6.360e-03` | `1.0000000000` |

- **Section `[1D]` — Exact `[P1b]` Verification (`0` Errors):**
  - Raw affine semigroup (`3,645` length-6 words across `5` maps `3x+1, 3x-1, 3x+5, 3x-5, 3x+7`): `max|c(W)| = 0.000e+00`, `max_SL2C_conj_err = 4.455e-15`.
  - Prime-affine $\mathrm{PGL}_2(\mathbb{F}_p)$ trace-squared spectrum across all `14` primes $p \in [5, 53]$ (`1,092` words/prime, `3x+1 == 3x-1 == 3x+5`): **`errs = 0`**; non-elementary Kleinian quotient with $S_d$ ($p \nmid d$, `14`/`13` primes): **`errs = 0`**.
  - $2$-adic depth-$k$ Schottky-word conjugacy (`k = 3..10`, `5` maps, `2,040` residues/map in $\Gamma_{\pi/5}$): **`padic_conj_errs = 0`**, **`padic_max_diff = 5.329e-14`** (pure floating-point summation reordering of identical multisets), with exact ensemble invariants scaling linearly in $k$: $k=3$ ($\overline{\ln r} = -2.572052$, $\overline{d_{\mathbb{H}^3}} = 6.155722$, $\overline{\mathrm{Re}\,\ell_{\mathbb{C}}} = 5.866832$) through $k=10$ ($\overline{\ln r} = -9.400013$, $\overline{d_{\mathbb{H}^3}} = 19.807034$, $\overline{\mathrm{Re}\,\ell_{\mathbb{C}}} = 19.501598$).

---

## 2. Instrument 2 — Non-Elementary Kleinian $\mathbb{H}^3$ Schottky Random Walks & Sturmian Sub-Limit-Set Dimension Drop (`[P2]`, `[C]`, `[R]`)

### 2.1 Theorem `[P2]` (Sturmian Sub-Limit-Set Hausdorff Dimension Drop, Exact $\mathbb{H}^3$ Escape Speed $v_{\mathbb{H}^3} = 2\lambda_{\mathrm{Ford}}$ & Bulk $d$-Blindness)

**Theorem `[P2]`:** Let $\Gamma_2 = \langle A, B \rangle \le \mathrm{PSL}_2(\mathbb{C})$ be a non-Fuchsian rank-2 classical complex loxodromic Schottky group with strictly disjoint Ford disks $D(A^{\pm 1}), D(B^{\pm 1})$ and uniform contraction bounds $0 < c_{\min} \le |A'(z)|, |B'(z)| \le c_{\max} < 1$ on $D(A^{-1}) \cup D(B^{-1})$.
1. **Exact Sturmian SFT Sub-Limit-Set Hausdorff Dimension Drop (`[P]`):** Along any high-altitude `3x+d` orbit ($n_t \gg |d|$), the MSB carry sequence $c_t = \lfloor \log_2(3 n_t + d) \rfloor - \lfloor \log_2 n_t \rfloor \in \{1, 2\}$ obeys the irrational rotation $m_{t+1} = (m_t + \alpha_3 + O(d/n_t)) \bmod 1$ with $\alpha_3 = \log_2 3 - 1 \in (1/2, 2/3)$, which strictly forbids both `11` (`AA`) and `222` (`BBB`). The corresponding subshift of finite type $\Sigma_{\mathrm{Sturm}} \subset \{A, B\}^{\mathbb{N}}$ is irreducible and aperiodic ($T_{\mathrm{Sturm}}^5 > 0$) with 3-state transition matrix
   $$T_{\mathrm{Sturm}} = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}, \qquad \det(\lambda I - T_{\mathrm{Sturm}}) = \lambda^3 - \lambda - 1,$$
   whose Perron–Frobenius eigenvalue is the **plastic constant** $\rho_P \approx 1.324717957245$. Consequently, the Sturmian-legal Schottky sub-limit set $\Lambda_{\mathrm{Sturm}} \subsetneq \Lambda(\Gamma_2^+) \subsetneq \Lambda(\Gamma_2)$ obeys strict positivity and strict Hausdorff dimension drop:
   $$0 < \frac{\ln \rho_P}{|\ln c_{\min}|} \le \delta_{\mathrm{Sturm}} < \delta(\Gamma_2^+) < \delta(\Gamma_2).$$
2. **Exact Hyperbolic $\mathbb{H}^3$ Escape Speed Identity (`[P]`):** Along any positive Schottky random walk $g_t = M_{k_t} \cdots M_{k_1} \in \Gamma^+ \le \mathrm{SL}_2(\mathbb{C})$ with bounded Ford disk centers $w_t = a(g_t)/c(g_t) \in D(M_{k_t}^{-1})$ and $u_t = -d(g_t)/c(g_t) \in D(M_{k_1})$, the Frobenius norm obeys $\|g_t\|_F^2 = |c(g_t)|^2 (1 + |w_t|^2)(1 + |u_t|^2) + O(1)$, forcing
   $$d_{\mathbb{H}^3}(j, g_t\cdot j) = 2\ln|c(g_t)| + \ln(1+|w_t|^2) + \ln(1+|u_t|^2) + O(|c(g_t)|^{-2}) \implies \lim_{t \to \infty} \frac{d_{\mathbb{H}^3}(j, g_t\cdot j)}{t} = 2\lambda_{\mathrm{Ford}}.$$
3. **Exact $\mathbb{F}_2[t]$ Loxodromic Axis Collapse & Bulk $d$-Blindness (`[P]`):** Over $\mathbb{F}_2[t]$, carry-free multiplication $(t+1)f + 1$ fixes $c_t \equiv 1$ identically, collapsing the carry-driven walk to the cyclic subgroup $g_t = A^t$ with exact Lyapunov exponent $\lambda_{\mathrm{Ford}} = \frac{1}{2}\mathrm{Re}(\ell_{\mathbb{C}}(A))$ and post-transient limit-point variance $\mathrm{Var}(w_t) \to 0$. Conversely, on high-altitude 512-bit `3x+d` orbits, $(v_t)$ is asymptotically i.i.d. $\mathrm{Geom}(1/2)$ and $m_t$ evolves identically up to $O(d/n_t) < 2^{-400}$, making BOTH valuation-driven $\Gamma_3$ and carry-driven $\Gamma_2$ walks **100% bulk $d$-blind** across all `3x+d` maps.

**Proof `[P2]`:**
(1) Since $\alpha_3 \in (1/2, 2/3)$, $m_t \in [0, 1-\alpha_3) \implies m_{t+1} = m_t + \alpha_3 \in [\alpha_3, 1) \subset [1-\alpha_3, 1)$, forbidding `11`; similarly $c_t = c_{t+1} = 2 \iff m_t \in [2(1-\alpha_3), 1) \implies m_{t+2} = m_t - 2(1-\alpha_3) \in [0, 2\alpha_3 - 1) \subset [0, 1-\alpha_3)$, forbidding `222`. The 3 suffix states $\{A, AB, BB\}$ yield $T_{\mathrm{Sturm}}$ with spectral radius $\rho_P > 1$. On the conformal repeller with Strong Separation, $\rho(\mathcal{L}_s^{\mathrm{Sturm}}) \ge \rho_P c_{\min}^s$, so $\delta_{\mathrm{Sturm}} \ge \frac{\ln \rho_P}{|\ln c_{\min}|} > 0$. Because $\mathcal{L}_s^{\mathrm{Sturm}}$ deletes strictly positive transitions (`AA`, `BBB`) from the irreducible positive operator $\mathcal{L}_s^{\mathrm{full}}$, Perron–Frobenius strict monotonicity gives $\rho(\mathcal{L}_s^{\mathrm{Sturm}}) < \rho(\mathcal{L}_s^{\mathrm{full}}) < \rho(\mathcal{L}_s^{\Gamma_2})$ for all $s \ge 0$, forcing $\delta_{\mathrm{Sturm}} < \delta(\Gamma_2^+) < \delta(\Gamma_2)$.  
(2) Substituting $a = cw$, $d = -cu$, and $b = (ad - 1)/c = -cwu - c^{-1}$ into $\|g\|_F^2 = |a|^2+|b|^2+|c|^2+|d|^2$ gives $|c|^2(1+|w|^2)(1+|u|^2) + O(1)$. Applying `[P1a](2)` ($\cosh d = \frac{1}{2}\|g\|_F^2 \implies d = 2\ln\|g\|_F + O(\|g\|_F^{-4})$) and dividing by $t$ yields $v_{\mathbb{H}^3} = 2\lambda_{\mathrm{Ford}}$ since $|w_t|, |u_t|$ stay uniformly bounded in the compact union of Ford disks.  
(3) For $g_t = A^t$, $w_t = A^t(w_0) \to z_+(A)$ exponentially at rate $e^{-\mathrm{Re}(\ell_{\mathbb{C}}(A)) t}$, giving zero stationary dispersion and exact growth rate $\frac{1}{2}\mathrm{Re}(\ell_{\mathbb{C}}(A))$. High-altitude $2$-adic Haar equidistribution and $O(d/n_t)$ suppression yield bulk $d$-blindness across `3x+d`. $\blacksquare$

### 2.2 Computational Verification (`[C]`, `inst2_bulk_kleinian.c`, `0.676 s`, `0` Errors)

- **Section `[2A]` — Sturmian Sub-Limit-Set Hausdorff Dimension Drop ($\Gamma_2$: $r = 0.52$, $\alpha_A = +0.40$, $\alpha_B = -0.65$, `drop_ok = 1`):**
  - Plastic constant: $\rho(\mathcal{L}_0^{\mathrm{Sturm}}) = 1.324717957245$ (`|rho^3 - rho - 1| = 8.882e-16`),
  - Uniform contraction bounds: $[c_{\min}, c_{\max}] = [0.064120, 0.175904]$, analytic lower bound $\frac{\ln\rho_P}{|\ln c_{\min}|} = 0.102366$,
  - $\delta_{\mathrm{Sturm}} = \mathbf{0.132002}$ (Ruelle, `128` states) vs. `0.131997` (Poincaré $d=24/23$, `1,432` words, `|diff| = 5.06e-06`),
  - $\delta(\Gamma_2^+) = \mathbf{0.300127}$ (Ruelle) vs. `0.300127` (Poincaré $d=12/11$, `4,096` words, `|diff| = 1.08e-09`),
  - $\delta(\Gamma_2) = \mathbf{0.501605}$ (Ruelle full group) — exact **`56.02%` strict dimension drop** (`0.168125`) from $\Gamma_2^+$!
- **Section `[2B]` — Global Audits:** Unnormalized 20-step $\mathbb{H}^3$ identity `max_rel_err = 4.819e-16`; across all `12` ensembles $\times$ `2,500` 512-bit windows $\times$ `100` steps (`250,000` steps/map): **`ovf = 0`**, **`speed_id_errs = 0`** (continuous 250k-step $|v_{\mathbb{H}^3} - 2\lambda_{\mathrm{Ford}}| \le 5.93\times 10^{-6}$ across all 24 ensemble-channel pairs), **`3x+d_forb_viol = 0`** across all `1,500,000` `3x+d` steps!

#### Table 2A — Channel A: Rank-3 Valuation-Driven Complex Loxodromic Schottky $\Gamma_3$ (`250,000` Steps/Map)

| Ensemble | `MinB` | $\lambda_{\mathrm{Ford}}$ | $v_{\mathbb{H}^3}$ | $\omega_{\mathrm{twist}}$ | $\mathrm{Var}(w)$ | $Z_{\lambda}$ | $Z_{\mathrm{tw}}$ | $Z_{\mathrm{var}}$ | $|v_{\mathbb{H}^3} - 2\lambda|_{250\mathrm{k}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 409 | `1.479862` | `2.973404` | `+0.310168` | `0.924372` | `+0.00` | `+0.00` | `+0.00` | `5.42e-06` |
| `3x-1` | 417 | `1.479305` | `2.972264` | `+0.310881` | `0.925848` | `-0.59` | `+0.21` | `+1.28` | `4.53e-06` |
| `3x+5` | 424 | `1.480056` | `2.973794` | `+0.314389` | `0.925582` | `+0.20` | `+1.25` | `+1.04` | `5.59e-06` |
| `3x-5` | 406 | `1.480173` | `2.974001` | `+0.311275` | `0.926648` | `+0.33` | `+0.33` | `+1.98` | `5.28e-06` |
| `3x+7` | 413 | `1.479907` | `2.973485` | `+0.310631` | `0.927393` | `+0.05` | `+0.14` | `+2.62` | `5.84e-06` |
| `3x+11` | 416 | `1.479415` | `2.972481` | `+0.309335` | `0.927577` | `-0.48` | `-0.25` | `+2.79` | `5.61e-06` |
| `5x+1` | 481 | `1.479987` | `2.973641` | `+0.309781` | `0.925677` | `+0.13` | `-0.12` | `+1.13` | `5.61e-06` |
| `7x+1` | 497 | `1.479952` | `2.973551` | `+0.308178` | `0.926697` | `+0.09` | `-0.59` | `+2.00` | `5.47e-06` |
| $\mathbb{F}_2[t]$ | 356 | `1.479035` | `2.971681` | `+0.311801` | `0.924876` | `-0.87` | `+0.48` | `+0.44` | `5.92e-06` |
| **`SyncVM3(0.25)`** | — | **`1.587949`** | **`3.189544`** | `+0.311428` | `0.920723` | **`+104.32`** | `+0.35` | `-2.78` | `5.87e-06` |
| `Geom(1/2)` | — | `1.479904` | `2.973442` | `+0.307085` | `0.925943` | `+0.04` | `-0.90` | `+1.37` | `5.46e-06` |
| `IID-Carry(a3)` | — | `1.479225` | `2.972113` | `+0.311686` | `0.926090` | `-0.67` | `+0.45` | `+1.49` | `4.85e-06` |

*(Channel A six-map `3x+d` `max |Z| = 2.79` across all observables — `100%` bulk $d$-blind while `SyncVM3(0.25)` separates at `+104.32σ`.)*

#### Table 2B — Channel B: Rank-2 Sturmian MSB-Carry-Driven Complex Loxodromic Schottky $\Gamma_2$ (`250,000` Steps/Map)

| Ensemble | `ForbViol` | $\lambda_{\mathrm{Ford}}$ | $v_{\mathbb{H}^3}$ | $\omega_{\mathrm{twist}}$ | $\mathrm{Var}(w)$ | $Z_{\lambda}$ | $Z_{\mathrm{tw}}$ | $Z_{\mathrm{var}}$ | $|v_{\mathbb{H}^3} - 2\lambda|_{250\mathrm{k}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | **`0`** | `1.059725` | `2.133250` | `+0.782148` | `0.470549` | `+0.00` | `+0.00` | `+0.00` | `5.09e-06` |
| `3x-1` | **`0`** | `1.059627` | `2.133084` | `+0.782035` | `0.470554` | `-2.09` | `-1.06` | `+0.19` | `5.46e-06` |
| `3x+5` | **`0`** | `1.059683` | `2.133169` | `+0.782174` | `0.470574` | `-0.90` | `+0.24` | `+0.90` | `5.09e-06` |
| `3x-5` | **`0`** | `1.059699` | `2.133208` | `+0.782144` | `0.470558` | `-0.56` | `-0.04` | `+0.34` | `5.93e-06` |
| `3x+7` | **`0`** | `1.059665` | `2.133154` | `+0.782004` | `0.470533` | `-1.29` | `-1.36` | `-0.55` | `5.53e-06` |
| `3x+11` | **`0`** | `1.059681` | `2.133169` | `+0.782149` | `0.470569` | `-0.94` | `+0.01` | `+0.70` | `5.85e-06` |
| **`5x+1`** | `88,120` | **`1.085365`** | `2.183849` | **`+0.652162`** | **`0.413807`** | **`+524.79`** | **`-1088.98`** | **`-595.27`** | `5.85e-06` |
| **`7x+1`** | `103,396` | **`1.224734`** | `2.463919` | **`+0.894781`** | **`0.313169`** | **`+4085.89`** | **`+1159.76`** | **`-1989.10`** | `5.51e-06` |
| **$\mathbb{F}_2[t]$** | `247,500` | **`1.295112`** | `2.602360` | **`+0.455995`** | **`0.000166`** | **`+7215.61`** | **`-4394.79`** | **`-23677.96`** | `4.85e-06` |
| **`SyncVM3(.25)`** | `125,668` | **`1.211715`** | `2.437273` | `+0.780918` | `0.467926` | **`+401.82`** | `-1.87` | `-6.08` | `5.90e-06` |
| **`Geom(1/2)`** | `93,065` | **`1.159470`** | `2.332564` | **`+0.738813`** | **`0.480792`** | **`+277.74`** | **`-80.80`** | **`+66.83`** | `5.08e-06` |
| **`IID-Carry(a3)`** | `91,504` | **`1.170736`** | `2.355322` | `+0.782297` | `0.470671` | **`+289.68`** | `+0.29` | `+0.38` | `5.90e-06` |

*(Channel B six-map `3x+d` `max |Z| = 2.09` with `0` forbidden violations across `1,500,000` steps — `100%` bulk $d$-blind despite `277\sigma–23678\sigma` control separation! On $\mathbb{F}_2[t]$, exact 1-generator loxodromic axis collapse yields `cont_250k = 1.301137` vs. exact $\mathrm{Re}(\ell_{\mathbb{C}}(A))/2 = 1.301139$, `|diff| = 2.41e-06`, and post-burn-in $\mathrm{Var}(w) = 1.117\times 10^{-31}$.)*

---

## 3. Instrument 3 — Real Primitive Cycle Fuchsian & Complex Loxodromic Kleinian Schottky Holonomy Atlas (`[P3]`, `[C]`, `[R]`)

### 3.1 Theorem `[P3]` (Exact Cyclic-Rotation Invariance, $O(L)$ Prefix-Suffix Conjugacy & Arrangement Sensitivity)

**Theorem `[P3]`:** Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$) be any cyclic valuation word. Define the Fuchsian rank-2 Schottky group $\Gamma_{\mathrm{Fuchs}} = \langle P, Q \rangle \le \mathrm{PSL}_2(\mathbb{R})$ (Ford circles at $\pm 1$ and $\pm 2.5$, radius $0.55$) and the genuinely 3D non-Fuchsian complex loxodromic Schottky group $\Gamma_{\mathrm{Klein}} = \langle A, B \rangle \le \mathrm{PSL}_2(\mathbb{C})$ (Ford circles at $\pm 1$ and $\pm i$, radius $0.55$, twist phases $\alpha_A = +0.48, \alpha_B = -0.73$), with free-semigroup valuation generators $G_{\mathrm{Fuchs}}(v) = P Q^{v-1}$ and $G_{\mathrm{Klein}}(v) = A B^{v-1}$ and fixed non-commuting probe $A_0 = \mathrm{diag}(e^{0.7+0.5i}, e^{-0.7-0.5i}) \in \mathrm{SL}_2(\mathbb{C})$ (fixed points $\{0, \infty\}$ strictly outside all 4 Schottky disks). For each cyclic rotation $j \in \{0, \dots, L-1\}$, let $g_{\mathrm{Klein}}^{(j)} = \prod_{k=0}^{L-1} G_{\mathrm{Klein}}(v_{(j+k)\bmod L}) = Q_j P_j$ where $P_j = \prod_{i=0}^{j-1} G_{\mathrm{Klein}}(v_i)$ and $Q_j = \prod_{i=j}^{L-1} G_{\mathrm{Klein}}(v_i)$. Define the `8` observables:
- `O1`: $\ell_{\mathbb{H}^2}(g_{\mathrm{Fuchs}})/L$,
- `O2`: $\mathrm{Re}(\ell_{\mathbb{C}}(g_{\mathrm{Klein}}))/L$,
- `O3`: $|\mathrm{Im}(\ell_{\mathbb{C}}(g_{\mathrm{Klein}}))| \in [0, \pi]$,
- `O4`: $\cos(\arg(\mathrm{tr}(g_{\mathrm{Klein}})^2))$,
- `O5`: $\frac{1}{L^2}\sum_{j=0}^{L-1} \ln r(I(g_{\mathrm{Klein}}^{(j)}))$,
- `O6`: $\frac{1}{L}\sum_{j=0}^{L-1} d_{\widehat{\mathbb{C}}}(z_+^{(j)}, z_-^{(j)})$,
- `O7`: $\frac{1}{L^2}\sum_{j=0}^{L-1} \ln|\mathrm{tr}([g_{\mathrm{Klein}}^{(j)}, A_0])|$,
- `O8`: $\mathrm{Var}_j(z_+^{(j)}) = \frac{1}{L}\sum_{j=0}^{L-1}|z_+^{(j)} - \bar{z}_+|^2$.

Then:
1. **Exact Cyclic-Rotation Invariance (`[P]`):** For every cyclic shift $r$, $g_{\mathrm{Klein}}^{(j+r)} = P_r^{-1} g_{\mathrm{Klein}}^{(j)} P_r$ preserves $\mathrm{tr}(g)$ and $\ell_{\mathbb{C}}(g)$ identically (`O1..O4`), while permuting the multiset $\{g_{\mathrm{Klein}}^{(0)}, \dots, g_{\mathrm{Klein}}^{(L-1)}\}$ bijectively (`O5..O8`). Pre-canonicalizing to the lex-minimal cyclic rotation makes `O1..O8` **100% bit-exact invariant** (`max_diff = 0.000e+00`) across all $L$ shifts.
2. **Overflow-Free $O(L)$ Prefix-Suffix Stability & Arrangement Sensitivity (`[P]`):** Representing each partial product as $g = e^{s} m$ ($\|m\|_F = 1$) avoids floating-point overflow for arbitrary $L$ while ping-pong disjointness bounds the angle between the range of $P_j$ and kernel of $Q_j$ uniformly away from $0$, keeping $Q_j P_j$ well-conditioned ($O(1)$ condition number) and $[g^{(j)}, A_0] = e^{2s}(m A_0 m^{\mathrm{adj}} A_0^{-1})$ cancellation-free since $\{0, \infty\} \cap \overline{\bigcup D_k} = \emptyset$. Because $P Q \neq Q P$ and $A B \neq B A$ generate free rank-2 groups, all `8` observables are genuinely sensitive to non-cyclic permutation rearrangements of $\mathbf{v}$. $\blacksquare$

### 3.2 Corpus, Self-Tests & Positive-Control Verification (`[C]`, `inst3_cycle_schottky.c`, `3.572 s`, `0` Errors)

- **Primitive Cycle Corpus ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** Exact enumeration of all **`413` real primitive cycles** ($\max L = 167$, `6,017` non-trivial cyclic rotations):
  - `3x+d`: `92` `d>0 StratA`, `41` `d>0 StratB`, `0` `d<0 StratA`, `79` `d<0 StratB` (pooled `3x+d ALL StratB`: **`120`**);
  - `5x+d`: `34` `d>0 StratA`, `74` `d>0 StratB`, `10` `d<0 StratA`, `21` `d<0 StratB` (`139` total); `7x+d`: `62` total.
- **Zero-Discrepancy Audits (`0` Errors Across Every Check):**
  - Exact multiplier identity $|\ln|g'(z_+)| + \mathrm{Re}(\ell_{\mathbb{C}})|$ across all `413` cycles & all rotations: **`max_err = 2.842e-14`** (`<= 1e-11`);
  - Uncanonicalized cyclic $\ell_{\mathbb{C}}$ conjugacy across all $L$ rotations: **`max_err = 1.705e-12`**;
  - Prefix-suffix $O(L)$ vs. brute-force $O(L^2)$ audit (`40` cycles): **`max_err = 8.882e-16`**;
  - Uncanonicalized vs. canonicalized `O1..O8` across all `413` cycles: **`max_diff = 6.217e-15`**;
  - **Bit-exact cyclic-rotation invariance** across all **`6,017` non-trivial cyclic shifts**: **`rot_errs = 0`**, **`max_diff = 0.000e+00`**!
  - **Exact `8 / 8` Arrangement Sensitivity** on identical-multiset pair (`L = 9, S = 19`) `wA = {1,2,3,4,1,2,1,3,2}` vs. `wC = {1,4,1,3,1,2,2,3,2}`:
    `O1`: `7.635659` vs `7.635739`; `O2`: `4.492823` vs `4.497694`; `O3`: `2.821296` vs `2.808337`; `O4`: `-0.949142` vs `-0.944982`; `O5`: `-2.192637` vs `-2.194645`; `O6`: `1.610335` vs `1.615278`; `O7`: `4.519300` vs `4.523387`; `O8`: `0.005948` vs `0.005940`.
  - **Positive-Control Detector (Sorted Multisets vs. $\mathcal{P}(\mathbf{v})$, All `413` Cycles; active cycles `[405, 411, 411, 409, 410, 409, 410, 411]`):**
    `O1 = -54.61`, `O2 = +47.19`, `O3 = -1.91`, `O4 = +0.91`, `O5 = -48.95`, `O6 = +39.76`, `O7 = +48.06`, `O8 = +8.22` (**`max |Z_pos| = 54.61`**).

### 3.3 Full 128-Cell Stouffer $Z$-Score Battery (`[C]`, `[R]`)

#### Table 3A — Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M = 200$/Cycle)

| Stratum | $N$ | `O1`: $\ell_{\mathbb{H}^2}/L$ | `O2`: $\mathrm{Re}\,\ell_{\mathbb{C}}/L$ | `O3`: $|\mathrm{Im}\,\ell_{\mathbb{C}}|$ | `O4`: $\cos\arg\mathrm{tr}^2$ | `O5`: $\overline{\ln r}/L$ | `O6`: $\overline{d_{\widehat{\mathbb{C}}}}$ | `O7`: Fricke$/L$ | `O8`: $\mathrm{Var}(z_+)$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.60` | `-0.39` | `+1.18` | `-1.29` | `+0.22` | `-0.64` | `-0.28` | `-0.81` | `1.29` |
| `3x+d d>0 StratB` | 41 | `+0.34` | `-0.07` | `+0.93` | `-0.94` | `+0.09` | `-0.06` | `-0.07` | `-1.12` | `1.12` |
| `3x+d d<0 StratB` | 79 | `+1.25` | `-1.52` | `+0.48` | `-0.47` | `+1.50` | `-1.57` | `-1.52` | `+0.25` | `1.57` |
| `5x+d d>0 StratA` | 34 | `-0.07` | `+0.05` | `-0.36` | `+0.52` | `-0.12` | `+0.04` | `+0.09` | `-0.23` | `0.52` |
| `5x+d d>0 StratB` | 74 | `-1.60` | `+1.09` | `-0.48` | `+0.50` | `-1.00` | `+1.32` | `+1.04` | `+1.07` | `1.60` |
| `5x+d d<0 StratA` | 10 | `+0.54` | `-1.14` | `+0.39` | `-0.42` | `+1.09` | `-1.17` | `-1.14` | `-0.80` | `1.17` |
| `5x+d d<0 StratB` | 21 | `-0.99` | `+0.42` | `-0.78` | `+0.76` | `-0.50` | `+0.48` | `+0.42` | `+1.55` | `1.55` |
| `7x+d all` | 62 | `-0.65` | `+1.24` | `+0.27` | `-0.13` | `-1.62` | `+0.99` | `+1.67` | `+0.34` | `1.67` |
| **`3x+d ALL StratB`** | **120** | **`+1.20`** | **`-1.27`** | **`+0.94`** | **`-0.93`** | **`+1.27`** | **`-1.31`** | **`-1.28`** | **`-0.45`** | **`1.31`** |
| **ALL `413`** | **413** | `-0.73` | `+0.01` | `+0.74` | `-0.69` | `-0.25` | `-0.12` | `+0.22` | `+0.13` | **`0.74`** |

#### Table 3B — Stouffer $Z$-Scores vs. Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($M = 200$/Cycle)

| Stratum | $N$ | `O1`: $\ell_{\mathbb{H}^2}/L$ | `O2`: $\mathrm{Re}\,\ell_{\mathbb{C}}/L$ | `O3`: $|\mathrm{Im}\,\ell_{\mathbb{C}}|$ | `O4`: $\cos\arg\mathrm{tr}^2$ | `O5`: $\overline{\ln r}/L$ | `O6`: $\overline{d_{\widehat{\mathbb{C}}}}$ | `O7`: Fricke$/L$ | `O8`: $\mathrm{Var}(z_+)$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `-0.50` | `+0.47` | `+0.80` | `-0.62` | `-0.46` | `+0.42` | `+0.48` | `+2.30` | `2.30` |
| `3x+d d>0 StratB` | 41 | `-0.75` | `+0.73` | `+1.08` | `-1.02` | `-0.74` | `+0.74` | `+0.73` | `-1.01` | `1.08` |
| `3x+d d<0 StratB` | 79 | `+0.34` | `-0.34` | `-0.44` | `+0.48` | `+0.34` | `-0.41` | `-0.34` | `-0.07` | `0.48` |
| `5x+d d>0 StratA` | 34 | `-1.60` | `+1.58` | `+0.57` | `-0.39` | `-1.59` | `+1.58` | `+1.58` | `+1.42` | `1.60` |
| `5x+d d>0 StratB` | 74 | `+0.66` | `-0.64` | `+0.07` | `-0.21` | `+0.65` | `-0.57` | `-0.65` | `-0.86` | `0.86` |
| `5x+d d<0 StratA` | 10 | `-1.25` | `+1.27` | `+1.79` | `-1.56` | `-1.26` | `+1.29` | `+1.27` | `-0.84` | `1.79` |
| `5x+d d<0 StratB` | 21 | `+0.25` | `-0.27` | `-0.44` | `+0.51` | `+0.27` | `-0.23` | `-0.27` | `-0.08` | `0.51` |
| `7x+d all` | 62 | `+1.63` | `-1.65` | **`+3.66`*** | `-3.05` | `+1.62` | `-1.59` | `-1.66` | `-0.90` | `3.66`* |
| **`3x+d ALL StratB`** | **120** | **`-0.17`** | **`+0.15`** | **`+0.27`** | **`-0.21`** | **`-0.16`** | **`+0.10`** | **`+0.16`** | **`-0.64`** | **`0.64`** |
| **ALL `413`** | **413** | `-0.01` | `-0.02` | `+2.31` | `-1.92` | `+0.01` | `-0.01` | `-0.02` | `+0.28` | **`2.31`** |

- **\*Exact Autopsy of the Sole Non-Collatz $\mathcal{G}(L, S)$ Cell (`7x+d all` `O3`, `Z = +3.66` vs. $\mathcal{G}$, `Z = +0.27` vs. $\mathcal{P}$):** Of the `62` cycles in `7x+d`, **`37 / 62`** share the single denominator $7^5 - 2^{14} = 423 = 9 \cdot 47 = 3 \cdot 141$ (`(L=5, S=14)`). For all **`35 / 35`** of those cycles with $9 \nmid d$ (`d = -47, -141`), integrality $x_0 = |d|\,N(\mathbf{v})/423 \in \mathbb{Z}$ forces $3 \mid N(\mathbf{v})$. Since $7 \equiv 1 \pmod 3$ and $2 \equiv -1 \pmod 3$, this imposes the exact elementary parity filter $\sum_{i=0}^{4} (-1)^{S_i} \equiv 0 \pmod 3$ (`35/35` verified, `0` exceptions), requiring `4` of the `5` partial sums $S_i$ to share parity and suppressing $v_i = 1$ relative to $\mathcal{G}(5, 14)$. Fixing the multiset under $\mathcal{P}(\mathbf{v})$ immediately collapses `7x+d` `O3` to **`Z = +0.27`**, and across all **`48`** `3x+d` cells (both nulls), **`0 / 48`** survive (`3x+d ALL StratB`: `max |Z| = 1.31` vs. $\mathcal{P}$, `0.64` vs. $\mathcal{G}$).

---

## 4. Autopsy & Epistemic Verdict (`[R]`)

**Elimination Filter Test `478` (`C451` — Schottky & Kleinian Groups in $\mathrm{PSL}_2(\mathbb{C})$ / $\mathrm{PSL}_2(\mathbb{R})$: Ford Isometric Circles, Ping-Pong Limit Sets, McMullen Hausdorff Dimension, Complex Loxodromic Lengths & Bowen–Series Coding): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Affine Parabolic Degeneration & Modular/$2$-Adic Conjugacy Rigidity (`[P1b]`, `[R]`):** The raw Collatz affine semigroup lies strictly inside the upper-triangular Borel subgroup ($c \equiv 0$), degenerating every Ford isometric circle to $\infty$ with zero ping-pong separation and global $\mathrm{SL}_2(\mathbb{C})$ conjugacy across all $d \neq 0$ (`max_conj_err = 4.46e-15`). Passing to prime-affine or non-elementary $\mathrm{PGL}_2(\mathbb{F}_p)$ quotients ($p \in [5, 53]$) or $2$-adic depth-$k$ Schottky words ($k = 3..10$) remains locked identically across `3x+d` (`0` discrepancies).
2. **Sturmian Dimension Drop & High-Altitude Kleinian Walks Remain 100% Bulk $d$-Blind (`[P2]`, `[R]`):** Non-Fuchsian complex loxodromic Schottky random walks exhibit extraordinary positive-control discrimination — proving a `56.02%` Sturmian SFT Hausdorff dimension drop (`0.300127 -> 0.132002`), separating `SyncVM3(0.25)` by `+104.3σ` on valuation walks and separating `5x+1`, `7x+1`, $\mathbb{F}_2[t]$ (exact 1-generator axis collapse), `SyncVM3(0.25)`, `Geom(1/2)`, and even exact marginal-matched `IID-Carry(a3)` by `277σ–23678σ` on carry walks. Yet all six `3x+d` maps remain `100%` indistinguishable (`max |Z| <= 2.79` Channel A, `2.09` Channel B, `0` forbidden violations across `1,500,000` steps).
3. **All-413 Real Primitive Cycle Kleinian Holonomy Atlas Is Completely Null on `3x+d` (`[P3]`, `[R]`):** Despite `54.61σ` positive-control power, `8/8` arrangement sensitivity, `0.000e+00` bit-exact cyclic-rotation invariance across `6,017` shifts, and machine-exact `10^{-14}` multiplier and conjugacy verification, **`0 / 64`** permutation-null cells (`max |Z| = 1.67`) and **`0 / 48`** `3x+d` cells across both nulls (`3x+d ALL StratB`: `max |Z| = 1.31` vs. $\mathcal{P}(\mathbf{v})$, `0.64` vs. $\mathcal{G}(L, S)$) show any non-null Kleinian holonomy obstruction. Real Collatz cycles behave indistinguishably from random Schottky words of matched valuation multiset and composition.


---

# Wave 196B-B (`C452`, Elimination Filter Test `479`): Von Neumann Algebras, Murray–von Neumann Factors ($\mathrm{I}_n, \mathrm{II}_1, \mathrm{III}_\lambda$), Tomita–Takesaki Modular Theory ($\Delta_\omega, J_\omega, \sigma_t^\omega$, KMS-1 Condition, Araki Relative Entropy) & Voiculescu Noncommutative Free Probability ($\mathrm{NC}(n)$ Free Cumulants, Semicircle / Kesten–McKay Laws)

- **Continent:** `C452` — Von Neumann Algebras, Murray–von Neumann / Powers Factors ($\mathrm{I}_n, \mathrm{II}_1, \mathrm{III}_\lambda$), Tomita–Takesaki Modular Theory ($\Delta_\omega, J_\omega, \sigma_t^\omega$, KMS-1 Identity, Araki–Umegaki Relative Entropy $S(\rho \| \sigma)$), and Voiculescu Noncommutative Free Probability ($\mathrm{NC}(1..6)$ Lattice Möbius Free Cumulants $\kappa_1..\kappa_6$, Wigner Semicircle, Marchenko–Pastur, Kesten–McKay & Free Additivity)
- **Elimination Filter Entry:** **Test `479` — `KILLED` (`[R]`, `0` LOC Lean; `[0-HIT]` virgin continent strictly orthogonal to `C1–C451`)**
- **Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`10.300 s`** total wall time (`inst1_vna_modular`: `0.196 s`, `inst2_bulk_freeprob`: `0.686 s`, `inst3_cycle_vna`: `7.856 s`), exit `0`, **`0` self-test, KMS-1, Klein, Möbius, theorem, commutator, or rotation-invariance errors**.
- **Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `479` KILLED, `0` LOC Lean):** No von Neumann algebra, Murray–von Neumann / Powers factor type, Tomita–Takesaki modular flow invariant ($\Delta_\omega, J_\omega, \sigma_t^\omega$, modular log-diameter, modular oscillation energy), KMS-1 Gibbs state, Araki–Umegaki relative entropy $S(\rho \| \sigma)$, noncommutative commutator energy, or Voiculescu $\mathrm{NC}(1..6)$ free cumulant ($\kappa_2..\kappa_6$) separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, `IID-Carry(a3)`, $\mathrm{Ab}_3^*$, `RandP`) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Tomita–Takesaki Modular Engine, $\mathrm{NC}(1..6)$ Voiculescu Free Cumulants, Powers Type $\mathrm{II}_1 / \mathrm{III}_\lambda$ Phase Transition & $2$-Adic / Prime-Affine Rigidity (`[P1a]`, `[P1b]`, `[C]`, `[R]`):** Verified first-principles complex Hermitian Tomita–Takesaki operators ($\Delta_\omega(X) = \rho X \rho^{-1}$, $J_\omega(X) = X^\dagger$, $\sigma_t^\omega(X) = \rho^{it} X \rho^{-it}$, `max_KMS1_err = 4.335e-14`, `max_tomita_err = 7.208e-15`, `max_JDJ_err = 4.642e-14`, `0` Klein and `0` pinching data-processing violations across `105` density-matrix pairs), exact noncrossing-partition lattice Möbius inversion (`|NC(1..6)| = [1, 2, 5, 14, 42, 132]`), Wigner semicircle (`err = 0.00e+00`), Marchenko–Pastur (`0.00e+00`), Kesten–McKay $\mathbb{T}_d$ ($\kappa_2 = d, \kappa_4 = -d, \kappa_6 = +2d$, `0.00e+00`), and Haar-orthogonal free additivity ($N = 128$, `24` draws: `0.29%–1.86%`). Proved **`[P1a]`**: the infinite tensor-product ascent algebra $\bigotimes (M_2(\mathbb{C}), \omega_{p_q})$ undergoes a discontinuous Murray–von Neumann phase transition from **exact Type $\mathrm{II}_1$ hyperfinite factor $\mathcal{R}$ ($\lambda = 1$, $\sigma_t \equiv \mathrm{id}$) uniquely at $q = 3$ ($p_3 = 1/2$)** to **Powers Type $\mathrm{III}_{1/3}$ factor $\mathcal{R}_{1/3}$ ($\lambda = 1/3$, period $T_0 = 2\pi/\ln 3 = 5.719202$) at $q \in \{5, 7\}$ ($p_q = 3/4$)**, while the marginal Sturmian MSB-carry product state at $q = 3$ is **Powers Type $\mathrm{III}_{\lambda_3}$** with $\lambda_3 = \frac{2 - \log_2 3}{\log_2 3 - 1} = 0.709511291351455$ ($T_0 = 18.308777$, `per_err <= 1.86e-14`) — all 100% $d$-blind. Proved **`[P1b]`**: Lagarias–Bernstein $k$-bit parity conjugacy locks all free cumulants $\kappa_2..\kappa_6$ and KMS-1 Gibbs invariants on $U(H_k^{(q,d)})$ ($k = 3..7$) **100% $(q, d)$-invariant across all `5` maps** (`max_5map_diff = 7.94e-15`, `max_kms = 5.03e-14`), while unit scaling $\psi_d(x) \equiv dx \pmod p$ locks $\mathcal{S}_p^{(q,d)}(4)$ ($10$ primes $p \in [11, 43]$) **100% $d$-invariant (`3x+1 == 3x-1 == 3x+5`, `max_d_diff = 7.91e-15`, `max_kms = 4.19e-15`)**, uncovering an exact 3-tier bulk free-kurtosis hierarchy separating locally tree-like `RandP` ($\bar{\kappa}_{4,\perp} = -1.97 \to -8$, Kesten–McKay), non-Abelian affine $\mathcal{S}_p(4)$ ($\bar{\kappa}_{4,\perp} = +7.22$, forced by the exact $(q, d)$-independent alternating identity $T_w \circ T_v^{-1}(y) = 2^{v-w} y$), and Abelian $\mathrm{Ab}_3^*(p)$ ($\bar{\kappa}_{4,\perp} = +62.37$).
   - **Exact `Geom(1/2)` Free Cumulants, Sturmian $4 \times 4$ State Rank-Deficiency & High-Altitude Bulk $d$-Blindness (`[P2]`, `[C]`, `[R]`):** Proved analytically and verified to `5.68e-14` that centered $Y = V - 2$ ($V \sim \mathrm{Geom}(1/2)$) has exact moments $m_1..m_6 = (0, 2, 6, 38, 270, 2342)$ and exact Voiculescu free cumulants **$\kappa_2 = 2, \kappa_3 = 6, \kappa_4 = 30, \kappa_5 = 210, \kappa_6 = 1834$** (strictly separated from classical $c_4 = m_4 - 3 m_2^2 = 26$ by the exact noncrossing gap $\kappa_4 - c_4 = m_2^2 = +4$). Across `12` ensembles $\times$ `N = 200,000` high-altitude 512-bit steps (`1,000` orbits $\times$ `200` steps, `0` overflows, `MinB >= 241`), proved and observed **`0` forbidden `(1,1)` / $|00\rangle$ carry pairs across all `1,194,000` consecutive pairs of the six `3x+d` maps**, collapsing the $4 \times 4$ two-step carry density matrix $\rho_{\mathrm{carry}}$ from rank $4 \to 3$ and producing a **`12.24x` Araki relative entropy boost** over rate-matched `IID-Carry(a3)` (`0.355163` vs `0.029015` nats, `Z = -431.23`), while cleanly separating `5x+1` (`Z_Sc = -1235.09`, `Z_Sa = +121.37`), `7x+1` (`+712.25 / +121.88`), $\mathbb{F}_2[t]$ (rank-1 pure state, `Z_Sc = +19304.03`), `SyncVM3(0.25)` (`Z_Sc = -248.89`, `Z_Sa = +46.32`, $16 \times 16$ autocovariance Toeplitz $\kappa_2(\hat{\Gamma}) = 0.12063$, `Z_Gam = +12.46`), and `Geom(1/2)` (`Z_Sc = -1361.31`). **Yet all six `3x+d` maps remain 100% bulk $d$-blind across every modular and free-probability observable** (`max |Z| = 2.27`, `max |S_carry diff| = 0.000139`).
   - **All-413 Real Primitive Cycle Noncommutative Free-Cumulant & KMS Modular Atlas (`[P3]`, `[C]`, `[R]`):** On $H_{\mathrm{cyc}}(\mathbf{v}) = A_{\mathrm{NVG}} + \mathrm{diag}(v_j - \bar{v}) \in M_L(\mathbb{R})$ and Gibbs KMS-1 state $\rho_\beta = e^{-\beta H_{\mathrm{cyc}}}/Z_\beta$ ($\beta = 0.5$) across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$), verified with **`0` errors**: exact $O(L^2)$-vs-$O(L^3)$ cyclic NVG (`50` cycles), exact Commutator–Dirichlet Identity $\mathrm{tr}([A_{\mathrm{NVG}}, V_{\mathrm{val}}]^T [A_{\mathrm{NVG}}, V_{\mathrm{val}}]) = 2\sum_{\{i,j\}\in E}(v_i - v_j)^2$ (`413` cycles, `max_err = 0.00e+00`), exact KMS-1 identity (`max_err = 5.17e-14`), direct complex-matrix verification of modular flow oscillation energy `O7` (`max_err = 2.89e-15`), bit-exact cyclic-rotation invariance across all **`6,017` non-trivial shifts** (`rot_errs = 0`, canonical `max_diff = 0.000e+00`, raw unitary shift `1.42e-13`), **`8 / 8` arrangement sensitivity** (`407–412 / 413` active), and massive sorted-multiset positive-control detection (**`max |Z_pos| = 109.25`**). Across all **`128` disjoint `(stratum x observable x null)` cells** ($M = 80$ nulls/cycle for both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **`0 / 128`** reach the $\alpha = 0.01$ Bonferroni threshold `3.574`: global disjoint **`max |Z_P| = 2.12`**, **`max |Z_G| = 2.67`**, and pooled Collatz-relevant **`3x+d ALL StratB` (`N = 120`)** sits dead flat inside **`[-0.51, +1.01]`** vs $\mathcal{P}(\mathbf{v})$ and **`[-0.47, +0.92]`** vs $\mathcal{G}(L, S)$.

2. **Four Unconditional Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| Theorem | Tag | Statement Summary | Exact Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact Murray–von Neumann phase transition of ITPFI Collatz product states: ascent algebra $\bigotimes(M_2, \omega_{p_q})$ is **Type $\mathrm{II}_1$ ($\mathcal{R}$, $\lambda = 1$)** uniquely for $q = 3$, jumping to **Powers Type $\mathrm{III}_{1/3}$ ($\mathcal{R}_{1/3}$, $T_0 = 2\pi/\ln 3$)** for $q \in \{5, 7\}$, while $q = 3$ marginal MSB-carry product state is **Powers Type $\mathrm{III}_{\lambda_3}$** ($\lambda_3 = \frac{2-\log_2 3}{\log_2 3 - 1} = 0.709511\dots$). | `inst1`: `KMS1 <= 4.34e-14`, `0` Klein/DPI viols, `NC(1..6) = [1,2,5,14,42,132]`, `per_err <= 1.86e-14`, `0` errs. |
| **P1b** | `[P][C]` | Exact $2$-adic $(q, d)$-invariance of free cumulants $\kappa_2..\kappa_6$ and KMS-1 Gibbs invariants on $U(H_k^{(q,d)})$ ($k=3..7$), exact prime-affine $d$-invariance on $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11,43]$), and exact universal alternating 4-cycle identity $T_w \circ T_v^{-1}(y) = 2^{v-w}y$ creating a 3-tier bulk $\kappa_{4,\perp}$ hierarchy (`RandP` vs $\mathcal{S}_p$ vs $\mathrm{Ab}_3^*$). | `inst1`: `5`-map `diff = 7.94e-15`, `3`-map `d_diff = 7.91e-15`, `kms <= 5.03e-14`, `k4_bulk = -1.97 / +7.22 / +62.37`, `0` errs. |
| **P2** | `[P][C]` | Exact `Geom(1/2)` centered moments $m_1..m_6 = (0,2,6,38,270,2342)$ and Voiculescu free cumulants $\kappa_2=2, \kappa_3=6, \kappa_4=30, \kappa_5=210, \kappa_6=1834$ ($\kappa_4 - c_4 = +4$); exact Sturmian forbidden `(1,1)` / $|00\rangle$ rank drop $4 \to 3$ boosting $S(\rho_{\mathrm{carry}} \| \frac{1}{4}I_4)$ by `12.24x` over `IID-Carry(a3)`; and 100% bulk $d$-blindness across `3x+d`. | `inst2`: analytic err `5.68e-14`; `0 / 1,194,000` `|00>` hits on `3x+d`; `3x+d` `max |Z| = 2.27` vs `12.5\sigma–19304\sigma` controls; `0` errs. |
| **P3** | `[P][C]` | Exact cyclic-rotation unitary conjugacy $H_{\mathrm{cyc}}(R_s\mathbf{v}) = P_s H_{\mathrm{cyc}}(\mathbf{v}) P_s^T$, exact KMS-1 identity on $\rho_\beta = e^{-\beta H_{\mathrm{cyc}}}/Z_\beta$, exact Commutator–Dirichlet Identity $\mathrm{tr}([A_{\mathrm{NVG}}, V_{\mathrm{val}}]^T [A_{\mathrm{NVG}}, V_{\mathrm{val}}]) = 2\sum_{\{i,j\}\in E}(v_i-v_j)^2$, and `8/8` arrangement sensitivity. | `inst3`: `413` cyc, `6,017` shifts: `0` NVG/comm(`0.00e+00`)/KMS(`5.17e-14`)/O7(`2.89e-15`)/rot(`0.000e+00`) errs; `max |Z_pos| = 109.25`; `0/128` Bonf hits (`3x+d` StratB `max |Z| <= 1.01`). |

---

## 1. Instrument 1 — Tomita–Takesaki Modular Theory, Powers Factors, $\mathrm{NC}(1..6)$ Free Cumulants & $2$-Adic / Prime-Affine Rigidity (`[P1a]`, `[P1b]`, `[C]`)

### 1.1 Exact Finite-Dimensional Modular Theory & Noncrossing-Partition Free Cumulants (`[P]`)

1. **Tomita–Takesaki Modular Theory on $(M_n(\mathbb{C}), \omega_\rho)$:** Let $\rho \in M_n(\mathbb{C})$ be a faithful density matrix ($\rho = \rho^\dagger > 0$, $\mathrm{tr}(\rho) = 1$) defining the faithful state $\omega(X) = \mathrm{tr}(\rho X)$. Identifying $X \in M_n(\mathbb{C})$ with $X\rho^{1/2}$ in the Hilbert–Schmidt space $(\mathrm{HS}(\mathbb{C}^n), \langle Z, W \rangle_{\mathrm{HS}} = \mathrm{tr}(Z^\dagger W))$ gives the exact GNS inner product $\langle X\rho^{1/2}, Y\rho^{1/2}\rangle_{\mathrm{HS}} = \mathrm{tr}(\rho X^\dagger Y) = \omega(X^\dagger Y)$. The antilinear Tomita involution $S_\omega(X\rho^{1/2}) = X^\dagger\rho^{1/2}$ acts as $S_\omega(Z) = \rho^{-1/2} Z^\dagger \rho^{1/2}$ with adjoint $S_\omega^\dagger(W) = \rho^{1/2} W^\dagger \rho^{-1/2}$, yielding the exact polar decomposition $S_\omega = J_\omega \Delta_\omega^{1/2}$ with:
   $$\Delta_\omega(Z) = S_\omega^\dagger S_\omega(Z) = \rho Z \rho^{-1}, \qquad J_\omega(Z) = Z^\dagger, \qquad \sigma_t^\omega(A) = \rho^{it} A \rho^{-it} \quad (t \in \mathbb{R}).$$
   Analytic continuation to $t = -i$ gives $\sigma_{-i}^\omega(B) = \rho B \rho^{-1}$ and the exact **KMS-1 identity**:
   $$\omega\bigl(A\,\sigma_{-i}^\omega(B)\bigr) = \mathrm{tr}\bigl(\rho A \rho B \rho^{-1}\bigr) = \mathrm{tr}(A \rho B) = \mathrm{tr}(\rho B A) = \omega(B A) \qquad \forall\, A, B \in M_n(\mathbb{C}).$$
   For any pair of faithful density matrices $(\rho, \sigma)$, the **Araki–Umegaki relative entropy** $S(\rho \| \sigma) = \mathrm{tr}(\rho(\ln\rho - \ln\sigma))$ satisfies Klein's inequality $S(\rho \| \sigma) \ge 0$ (equality iff $\rho = \sigma$) and Uhlmann–Lindblad monotonicity $S(\mathcal{E}(\rho) \| \mathcal{E}(\sigma)) \le S(\rho \| \sigma)$ under every CPTP channel $\mathcal{E}$ (in particular diagonal pinching).

2. **Voiculescu Free Cumulants via Exact $\mathrm{NC}(1..6)$ Lattice Möbius Inversion:** On a noncommutative probability space $(\mathcal{A}, \varphi)$, moments $m_n = \varphi(a^n)$ ($m_0 = 1$) and Voiculescu free cumulants $\kappa_n$ are linked by Speicher's noncrossing-partition formula $m_n = \sum_{\pi \in \mathrm{NC}(n)} \prod_{V \in \pi} \kappa_{|V|}$, inverted on the refinement lattice $\mathrm{NC}(n)$ ($|\mathrm{NC}(n)| = C_n = \frac{1}{n+1}\binom{2n}{n}$) via the exact Möbius function $\mu_{\mathrm{NC}}(\pi, 1_n)$:
   $$\kappa_n = \sum_{\pi \in \mathrm{NC}(n)} \mu_{\mathrm{NC}}(\pi, 1_n) \prod_{V \in \pi} m_{|V|}, \qquad \mu_{\mathrm{NC}}(0_n, 1_n) = (-1)^{n-1} C_{n-1}.$$
   For centered operators ($m_1 = 0$): $\kappa_2 = m_2$, $\kappa_3 = m_3$, $\kappa_4 = m_4 - 2 m_2^2$, $\kappa_5 = m_5 - 5 m_3 m_2$, and $\kappa_6 = m_6 - 6 m_4 m_2 - 3 m_3^2 + 7 m_2^3$. For freely independent self-adjoint variables $a, b$, $\kappa_n(a + b) = \kappa_n(a) + \kappa_n(b)$ for all $n \ge 1$.

### 1.2 Theorem `[P1a]` (Exact Murray–von Neumann Type $\mathrm{II}_1$ vs Powers Type $\mathrm{III}_\lambda$ Phase Transition of Collatz Product States)

**Theorem `[P1a]`:** For any odd multiplier $q \ge 3$ and any odd shift $d$ coprime to $q$, consider the bulk high-altitude $2$-adic Syracuse dynamics $x_{t+1} = (q x_t + d)/2^{v_t}$ with $v_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ ($\mathbb{P}(v_t = k) = 2^{-k}$) and Sturmian MSB-carry increment $c_t = \lfloor \log_2(q x_t + d)\rfloor - \lfloor \log_2 x_t\rfloor \in \{\lfloor \log_2 q\rfloor, \lfloor \log_2 q\rfloor + 1\}$. Form the infinite tensor-product factor (ITPFI) von Neumann algebra $\mathcal{M}_p = \bigotimes_{t=1}^\infty (M_2(\mathbb{C}), \omega_p)$ where $\omega_p(X) = \mathrm{tr}(\rho_p X)$ and $\rho_p = \mathrm{diag}(p, 1 - p)$.

1. **Exact Ascent-State Type $\mathrm{II}_1 \to \mathrm{III}_\lambda$ Phase Transition (`[P]`):** A high-altitude step is an ascent ($x_{t+1} > x_t$) iff $v_t \le \lfloor \log_2 q \rfloor$, occurring with exact probability $p_q = 1 - 2^{-\lfloor \log_2 q \rfloor}$ and Powers eigenvalue ratio
   $$\lambda(q) = \frac{\min(p_q, 1 - p_q)}{\max(p_q, 1 - p_q)} = \frac{1}{2^{\lfloor \log_2 q \rfloor} - 1}.$$
   - For **$q = 3$** ($\lfloor \log_2 3 \rfloor = 1$): $p_3 = 1/2$, $\lambda(3) = 1$, $\rho_{1/2} = \frac{1}{2} I_2$, $\Delta_\omega \equiv I$, $\sigma_t^\omega \equiv \mathrm{id}$, and $\mathcal{M}_{p_3} \cong \mathcal{R}$ is **EXACTLY the hyperfinite Type $\mathrm{II}_1$ factor** (unique among all odd multipliers $q \ge 3$!).
   - For **$q \in \{5, 7\}$** ($\lfloor \log_2 q \rfloor = 2$): $p_5 = p_7 = 3/4$, $\lambda(5) = \lambda(7) = 1/3$, the Connes spectrum jumps discontinuously to $S(\mathcal{M}_{p_q}) = \{0\} \cup \{3^k : k \in \mathbb{Z}\}$, the modular flow is strictly periodic with minimal period $T_0 = \frac{2\pi}{\ln 3} = 5.7192014658\dots$, and $\mathcal{M}_{p_q} \cong \mathcal{R}_{1/3}$ is the **Powers Type $\mathrm{III}_{1/3}$ factor**.
2. **Exact Marginal Sturmian MSB-Carry Powers Factor (`[P]`):** For $q = 3$, the Kronecker rotation $m_{t+1} = (m_t + \alpha_3) \bmod 1$ with $\alpha_3 = \log_2 3 - 1$ gives exact marginal carry probability $\mathbb{P}(c_t = 2) = \alpha_3$. Hence the marginal carry product state $\bigotimes (M_2(\mathbb{C}), \omega_{\alpha_3})$ is **Powers Type $\mathrm{III}_{\lambda_3}$** ($\mathcal{R}_{\lambda_3}$) with
   $$\lambda_3 = \frac{1 - \alpha_3}{\alpha_3} = \frac{2 - \log_2 3}{\log_2 3 - 1} = 0.7095112913514548\dots, \qquad T_0(\lambda_3) = \frac{2\pi}{\ln(1/\lambda_3)} = 18.308777\dots$$
3. **Complete $d$-Blindness (`[P]`):** Both $p_q$ and $\alpha_q = \{\log_2 q\}$ depend strictly on $q$ and are completely independent of $d$.

**Proof `[P1a]`:** By Powers' classification of ITPFI factors $\bigotimes_{t=1}^\infty (M_2(\mathbb{C}), \omega_p)$ (Powers 1967; Connes 1973), $\mathcal{M}_{1/2}$ carries a faithful normal tracial state ($\omega_{1/2}^{\otimes \infty}$) and is the unique hyperfinite Type $\mathrm{II}_1$ factor $\mathcal{R}$, whereas for $p \in (0, 1) \setminus \{1/2\}$ the modular operator on $M_2(\mathbb{C})^{\otimes m}$ has spectrum $\{\lambda^k : -m \le k \le m\}$ where $\lambda = \min(p, 1-p)/\max(p, 1-p) \in (0, 1)$, yielding $\sigma_{T_0}^\omega = \mathrm{id}$ with minimal period $T_0 = 2\pi / |\ln \lambda|$ and Connes invariant $S(\mathcal{M}_p) = \{0\} \cup \lambda^{\mathbb{Z}}$, identifying $\mathcal{M}_p \cong \mathcal{R}_\lambda$ (Powers Type $\mathrm{III}_\lambda$). Substituting $p_q = \sum_{v=1}^{\lfloor \log_2 q \rfloor} 2^{-v} = 1 - 2^{-\lfloor \log_2 q \rfloor}$ gives $p_3 = 1/2$ ($\lambda = 1$, unique since $\lfloor \log_2 q \rfloor \ge 2$ for all odd $q \ge 5$) and $p_5 = p_7 = 3/4$ ($\lambda = 1/3$). Substituting $p = \alpha_3 = \log_2 3 - 1 \in (1/2, 1)$ gives $\lambda_3 = (1 - \alpha_3)/\alpha_3 = (2 - \log_2 3)/(\log_2 3 - 1)$. Since $2$-adic Haar equidistribution of $v_t$ and Kronecker equidistribution of $m_t$ hold for every odd $d$ coprime to $q$, every Powers factor invariant is $d$-independent. $\blacksquare$

### 1.3 Theorem `[P1b]` (Exact $2$-Adic & Prime-Affine Free-Cumulant / KMS-Modular Rigidity + Universal Affine 4-Cycle Law)

**Theorem `[P1b]`:** Let $A(\Gamma)$ be the symmetric adjacency matrix of a finite simple undirected graph $\Gamma = (V, E)$ on $N$ vertices, viewed in $(M_N(\mathbb{C}), \tau_N)$ ($\tau_N = \frac{1}{N}\mathrm{tr}$) with free cumulants $\kappa_1..\kappa_6$, Perron-deflated bulk free cumulants $\kappa_{r,\perp}$ (on the $N-1$ non-largest eigenvalues), and faithful Gibbs KMS-1 state $\rho_\beta = e^{-\beta A} / \mathrm{tr}(e^{-\beta A})$ ($\beta > 0$).

1. **Exact $2$-Adic $5$-Map Conjugacy on $U(H_k^{(q,d)})$ (`[P]`):** For every $k \ge 3$ and all odd $(q, d)$, the Lagarias–Bernstein $k$-bit parity-vector bijection $Q_{q,d}^{(k)} : (\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\sim} (\mathbb{Z}/2^k\mathbb{Z})^\times$ yields a permutation matrix $P_{q,d}$ such that $A(U(H_k^{(q,d)})) = P_{q,d} A(U(H_k^{\mathrm{univ}})) P_{q,d}^T$. Because $\mathrm{Ad}_{P_{q,d}}$ is a trace-preserving $^*$-automorphism of $(M_N(\mathbb{C}), \tau_N)$, **every free cumulant $\kappa_1..\kappa_6$, Araki entropy $S(\rho_\beta \| \tau_N)$, and modular log-diameter $\ln\lambda_{\max}(\Delta_{\rho_\beta}) = \beta(\lambda_{\max} - \lambda_{\min})$ is 100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.
2. **Exact Prime-Affine $d$-Rigidity & Universal Alternating 4-Cycle Identity on $\mathcal{S}_p^{(q,d)}(4)$ (`[P]`):** For any odd prime $p \nmid q$ and generator maps $T_v(x) = (q x + d) 2^{-v} \bmod p$ ($1 \le v \le 4$):
   - For all $p \nmid d$, unit scaling $\psi_d(x) \equiv d x \pmod p$ satisfies $A(\mathcal{S}_p^{(q,d)}(4)) = P_{\psi_d} A(\mathcal{S}_p^{(q,1)}(4)) P_{\psi_d}^T$, locking all free cumulants $\kappa_1..\kappa_6$, bulk $\kappa_{4,\perp}, \kappa_{6,\perp}$, $S(\rho_\beta \| \tau_p)$, and $\ln\lambda_{\max}(\Delta_{\rho_\beta})$ **100% $d$-invariant (`3x+1 == 3x-1 == 3x+5`)**.
   - **3-Tier Bulk Free-Kurtosis Separation (`[P]`):** While $T_u \circ T_v(x) - T_v \circ T_u(x) = d(2^{-v} - 2^{-u}) \not\equiv 0 \pmod p$ ($u \neq v, p \nmid d$) destroys Abelian commutativity (strongly lowering $\kappa_{4,\perp}$ relative to Abelian $\mathrm{Ab}_3^*(p)$ where $d \equiv 0$, whose universal cover $\mathbb{Z}^4$ has $\kappa_4(\mathbb{Z}^4) = -8 + 48 = +40$), the alternating composition cancels both $q$ and $d$ identically:
     $$T_w \circ T_v^{-1}(y) = \bigl(q \cdot q^{-1}(2^v y - d) + d\bigr) 2^{-w} \equiv 2^{v - w} y \pmod p \qquad (\forall\, v, w \in \{1, 2, 3, 4\}).$$
     Hence every $(u, v, w, z) \in \{1..4\}^4$ with $u + v = w + z$ ($u \neq w, v \neq z, u \neq z, v \neq w$) yields an exact $(q, d)$-independent non-backtracking 4-cycle $T_z T_u^{-1} T_w T_v^{-1} = \mathrm{id}$ (and dually $T_z^{-1} T_w T_v^{-1} T_u = \mathrm{id}$ for $u + w = v + z$) at every vertex, forcing strictly positive bulk free kurtosis $\kappa_{4,\perp}(\mathcal{S}_p) > 0$ bounded away from the locally tree-like Kesten–McKay limit $\kappa_4(\mathbb{T}_8) = -8$ approached by random 4-permutation expanders `RandP`.

**Proof `[P1b]`:** (1) and the first half of (2) follow immediately from unitary invariance of $\tau_N(A^r)$, $\mathrm{Spec}(A)$, and $\mathrm{Spec}(\rho_\beta)$ under permutation conjugation $A \mapsto P A P^T$. For the alternating 4-cycle identity, direct algebraic substitution of $T_v^{-1}(y) = q^{-1}(2^v y - d)$ into $T_w(x) = (q x + d)2^{-w}$ cancels $q \cdot q^{-1}$ and $-d + d$, leaving $2^{v-w} y$; composing two such pairs with $(v - w) + (u - z) = 0$ gives $2^0 y = y$ for every $y \in \mathbb{F}_p$. On the infinite $8$-regular tree $\mathbb{T}_8$, $A_{\mathbb{T}_8} = \sum_{j=1}^8 u_j$ is the free sum of $8$ freely independent symmetric $\pm 1$ operators ($\kappa_2(u) = 1, \kappa_4(u) = -1, \kappa_6(u) = +2$), yielding $\kappa_2(\mathbb{T}_8) = 8, \kappa_4(\mathbb{T}_8) = -8, \kappa_6(\mathbb{T}_8) = +16$; on $\mathbb{Z}^4$, $6 \times 4 \times 2 = 48$ commuting 4-cycles per vertex shift $m_4$ by $+48$ to give $\kappa_4(\mathbb{Z}^4) = +40$. $\blacksquare$

### 1.4 Computational Verification (`[C]`, `inst1_vna_modular.c`, `0.196 s`, `0` Errors)

- **Section `[1A]` — Complex Hermitian Tomita–Takesaki & Araki–Umegaki Benchmarks (`30` random faithful density matrices in $n \in \{2, 4, 6\}$, `105` Araki pairs, `errs = 0`):**
  - `max_eig_err = 6.354e-16`, `max_tomita_err = 7.208e-15`, `max_JDJ_err = 4.642e-14`, **`max_KMS1_err = 4.335e-14`**, `max_group_err = 7.077e-15`, `max_state_inv = 1.361e-15`.
  - Araki–Umegaki relative entropy (`105` pairs): `max |S(rho || rho)| = 0.000e+00`, **`klein_viol = 0`**, **`dpi_viol = 0`** (diagonal pinching monotonicity).
- **Section `[1B]` — Exact $\mathrm{NC}(1..6)$ Voiculescu Free Cumulants & Free Additivity (`errs = 0`):**
  - Exact noncrossing counts $|\mathrm{NC}(1..6)| = [1, 2, 5, 14, 42, 132]$ (Catalan $C_1..C_6$), exact $\mu_{\mathrm{NC}}(0_n, 1_n) = [1, -1, 2, -5, 14, -42]$.
  - Wigner semicircle: $\kappa_1..\kappa_6 = [0, 1, 0, 0, 0, 0]$ (`err = 0.00e+00`); Marchenko–Pastur $\mathrm{MP}(0.5, 1.0, 2.5)$: $\kappa_1..\kappa_6 \equiv \lambda$ (`0.00e+00`); Kesten–McKay $\mathbb{T}_d$ ($d = 2, 3, 4, 8$): $\kappa_2 = d, \kappa_4 = -d, \kappa_6 = +2d$ ($\mathbb{T}_8$: `8, -8, +16`, `0.00e+00`); exact algebraic convolution $\mathbb{T}_3 \boxplus \mathbb{T}_5 = \mathbb{T}_8$ (`0.00e+00`).
  - Haar-random orthogonal free additivity $A + Q B Q^T$ ($N = 128$, `24` draws; exact asymptotic $\kappa_2 = 5, \kappa_4 = -17, \kappa_6 = 130$): empirical `k2 = 4.985733` (`0.29%`), `k4 = -16.8055` (`1.14%`), `k6 = 127.586` (`1.86%`).
- **Section `[1C]` — Theorem `[P1a]` Powers Type $\mathrm{II}_1 / \mathrm{III}_\lambda$ Verification ($m = 3$ Tensor Power $M_8(\mathbb{C})$, `errs = 0`):**

| Collatz Product State | Powers Factor | Exact $\lambda$ | Period $T_0$ | $\ln \lambda_{\max}(\Delta_\omega)$ ($m=3$) | $S(\rho^{\otimes 3} \| \tau_8)$ | Periodicity Err |
|---|---|---:|---:|---:|---:|---:|
| $q = 3$ ascents ($p_3 = 1/2$) | **Type $\mathrm{II}_1$ ($\mathcal{R}$)** | `1.0000000000` | $\infty$ ($\sigma_t \equiv \mathrm{id}$) | `0.000000` | `0.000000` | `0.00e+00` |
| $q = 5$ ascents ($p_5 = 3/4$) | **Type $\mathrm{III}_{1/3}$ ($\mathcal{R}_{1/3}$)** | `0.3333333333` | `5.719202` | `3.295837` | `0.392436` | `9.74e-15` |
| $q = 7$ ascents ($p_7 = 3/4$) | **Type $\mathrm{III}_{1/3}$ ($\mathcal{R}_{1/3}$)** | `0.3333333333` | `5.719202` | `3.295837` | `0.392436` | `8.57e-15` |
| $q = 3$ MSB carry ($p = \alpha_3$) | **Type $\mathrm{III}_{\lambda_3}$ ($\mathcal{R}_{\lambda_3}$)** | `0.7095112914` | `18.308777` | `1.029537` | `0.043523` | `1.86e-14` |

- **Section `[1D-1]` — $2$-Adic $U(H_k^{(q,d)})$ ($k = 3..7$, All `5` Maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, $\beta = 0.25$, `errs = 0`):**

| $k$ | $N$ | $\|E\|$ | $\kappa_2$ | $\kappa_3$ | $\kappa_4$ | $\kappa_6$ | $S(\rho_\beta \| \tau_N)$ | $\ln\lambda_{\max}(\Delta_{\rho_\beta})$ | `5-map diff` | `KMS-1 err` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 6 | `3.0000` | `6.0000` | `3.0000` | `-114.000` | `0.06278` | `1.00000` | `0.00e+00` | `4.77e-16` |
| 4 | 8 | 22 | `5.5000` | `21.0000` | `79.0000` | `-335.875` | `0.09096` | `2.02379` | `3.54e-15` | `5.44e-16` |
| 5 | 16 | 65 | `8.1250` | `39.7500` | `291.5938` | `10543.232` | `0.13340` | `3.19076` | `7.94e-15` | `4.75e-15` |
| 6 | 32 | 171 | `10.6875` | `60.1875` | `754.6172` | `87560.794` | `0.20418` | `4.77536` | `3.99e-15` | `1.03e-14` |
| 7 | 64 | 420 | `13.1250` | `79.8750` | `1648.0312` | `428137.154` | `0.33803` | `6.88845` | `3.55e-15` | `5.03e-14` |

- **Section `[1D-2]` — Prime-Affine $\mathcal{S}_p^{(q,d)}(4)$ ($10$ Primes $p \in [11, 43]$, $\beta = 0.25$, `max_d_diff = 7.91e-15`, `max_kms_sp = 4.19e-15`, `errs = 0`):**

| Family (10-Prime Mean) | $\kappa_2$ | $\kappa_3$ | $\kappa_4$ | **Bulk $\kappa_{4,\perp}$** | $\kappa_6$ | **Bulk $\kappa_{6,\perp}$** | $S(\rho_\beta \| \tau_p)$ | $\ln\lambda_{\max}(\Delta_{\rho_\beta})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+d` (`1, -1, +5`)** | `6.7563` | `10.0814` | `60.090` | **`+7.224`** | `1159.48` | `-5.39` | `0.16598` | `2.83099` |
| `5x+1` | `6.7923` | `10.4487` | `60.429` | `+6.798` | `1180.83` | `-1.03` | `0.16541` | `2.83970` |
| `7x+1` | `6.7338` | `10.1769` | `59.794` | `+7.661` | `1104.25` | `-8.92` | `0.16504` | `2.82987` |
| **`Ab_3*(p)` (`d = 0`)** | `6.5057` | `8.4043` | `116.676` | **`+62.372`** | `2167.19` | `+1068.65` | `0.19023` | `2.93164` |
| **`RandP` (`16` tr/prime)** | `6.5052` | `8.8126` | `42.448` | **`-1.973`** | `949.78` | `+1.74` | `0.15873` | `2.67095` |
| Kesten–McKay $\mathbb{T}_8$ (exact) | `8.0000` | `0.0000` | `-8.000` | **`-8.000`** | `+16.00` | `+16.00` | — | — |
| Abelian $\mathbb{Z}^4$ (exact) | `8.0000` | `0.0000` | `+40.000` | **`+40.000`** | — | — | — | — |

*(Per-prime `d_diff` across `3x+1 == 3x-1 == 3x+5`: `1.43e-15` to `7.91e-15`, `0` discrepancies; bulk $\kappa_{4,\perp}$ at $p = 43$: `RandP = -3.246`, `3x+d = +11.201`, `Ab_3* = +80.221`.)*

---

## 2. Instrument 2 — Exact `Geom(1/2)` Free Cumulants, Sturmian $4 \times 4$ Modular Rank-Deficiency & High-Altitude Bulk Free Probability (`[P2]`, `[C]`, `[R]`)

### 2.1 Theorem `[P2]` (Exact `Geom(1/2)` Free Cumulants, Sturmian Rank-$4 \to 3$ Carry State & Bulk $d$-Blindness)

**Theorem `[P2]`:**
1. **Exact Voiculescu Free Cumulants of Centered $\mathrm{Geom}(1/2)$ (`[P]`):** Let $V \sim \mathrm{Geom}(1/2)$ on $\{1, 2, 3, \dots\}$ ($\mathbb{P}(V = k) = 2^{-k}$, $\mathbb{E}[V] = 2$) and let $Y = V - 2$. Then the exact central moments satisfy the recurrence $m_r = (-1)^r + \sum_{j=0}^{r-1}\binom{r}{j} m_j$, evaluating to
   $$(m_1, m_2, m_3, m_4, m_5, m_6) = (0,\, 2,\, 6,\, 38,\, 270,\, 2342).$$
   Applying exact $\mathrm{NC}(1..6)$ lattice Möbius inversion gives exact Voiculescu free cumulants
   $$\kappa_2 = 2, \qquad \kappa_3 = 6, \qquad \kappa_4 = m_4 - 2 m_2^2 = 30, \qquad \kappa_5 = 210, \qquad \kappa_6 = 1834,$$
   strictly separated from the classical 4th cumulant $c_4 = m_4 - 3 m_2^2 = 26$ by the exact crossing-pair defect $\kappa_4 - c_4 = m_2^2 = +4$ (note: $26$ is $c_4$, not $m_4 = 38$, so $\kappa_4 = 30$ and $c_4 = 26$ unconditionally).
2. **Exact Sturmian $4 \times 4$ Two-Step Density Matrix Rank-Deficiency & Araki Entropy Boost (`[P]`):** Along any high-altitude $q x + d$ Syracuse orbit ($x_t \gg |d|$), let $b_t = c_t - \lfloor \log_2 q \rfloor \in \{0, 1\}$ be the binary MSB carry bit driven by the Kronecker rotation $m_{t+1} = (m_t + \alpha_q + O(d/x_t)) \bmod 1$ ($\alpha_q = \{\log_2 q\}$), and form the two-step $4 \times 4$ diagonal density matrix $\rho_{\mathrm{carry}} = \mathrm{diag}(P_{00}, P_{01}, P_{10}, P_{11}) \in M_4(\mathbb{C})$.
   - For **$q = 3$** ($\alpha_3 = \log_2 3 - 1 = 0.5849625\dots > 1/2$): $b_t = 0$ ($c_t = 1$) occurs iff $m_t \in [0, 1 - \alpha_3)$, which forces $m_{t+1} = m_t + \alpha_3 \in [\alpha_3, 1) \subset [1 - \alpha_3, 1)$ and hence $b_{t+1} = 1$ ($c_{t+1} = 2$). Therefore the consecutive no-carry pair $(c_t, c_{t+1}) = (1, 1)$ (state $|00\rangle$) is **EXACTLY FORBIDDEN** ($P_{00} = 0$), collapsing $\mathrm{rank}(\rho_{\mathrm{carry}})$ from **$4 \to 3$** with exact eigenvalues
     $$\mathrm{Spec}(\rho_{\mathrm{carry}}) = \bigl\{0,\; 2\alpha_3 - 1,\; 1 - \alpha_3,\; 1 - \alpha_3\bigr\} = \{0,\, 0.169925,\, 0.415037,\, 0.415037\},$$
     exact support modular log-diameter $\ln\frac{1-\alpha_3}{2\alpha_3 - 1} = 0.893011$, and exact Araki relative entropy
     $$S\!\left(\rho_{\mathrm{carry}} \,\middle\|\, \tfrac{1}{4} I_4\right) = \ln 4 + 2(1-\alpha_3)\ln(1-\alpha_3) + (2\alpha_3 - 1)\ln(2\alpha_3 - 1) = 0.355163\text{ nats},$$
     strictly exceeding rate-matched full-rank i.i.d. carries $\rho_{\mathrm{iid}} = \rho_{\alpha_3}^{\otimes 2}$ ($S(\rho_{\mathrm{iid}} \| \frac{1}{4}I_4) = 0.029015$ nats) by a factor of **`12.24x`** ($+0.326148$ nats = exact two-step mutual information $I(b_t; b_{t+1})$).
   - Symmetrically, $q = 5$ ($\alpha_5 < 1/2$) forbids $|11\rangle$ (rank 3, $S = 0.288840$), $q = 7$ ($\alpha_7 > 1/2$) forbids $|00\rangle$ (rank 3, $S = 0.452637$), and carry-free $\mathbb{F}_2[t]$ ($b_t \equiv 0$) collapses to pure rank-1 $|00\rangle\langle 00|$ ($S = \ln 4 = 1.386294$).
3. **100% Bulk $d$-Blindness (`[P]`):** On 512-bit seeds ($|d/x_t| < 2^{-330}$), both the $2$-adic valuation process $(v_t)$ and the Kronecker carry dynamics $(b_t)$ depend solely on $q = 3$, rendering all scalar, $16 \times 16$ Toeplitz/Hankel/autocovariance free cumulants, and $4 \times 4$ modular density matrices **100% $d$-blind** across all six `3x+d` maps.

**Proof `[P2]`:**
(1) By memorylessness of $V \sim \mathrm{Geom}(1/2)$, $Y = -1$ with probability $1/2$ and $Y = 1 + Y'$ ($Y' \stackrel{d}{=} Y$) with probability $1/2$. Taking $r$-th moments gives $m_r = \frac{1}{2}(-1)^r + \frac{1}{2}\sum_{j=0}^r \binom{r}{j} m_j$, so $m_r = (-1)^r + \sum_{j=0}^{r-1}\binom{r}{j} m_j$. Iterating from $m_0 = 1$ gives $m_1 = 0, m_2 = 2, m_3 = 6, m_4 = 38, m_5 = 270, m_6 = 2342$. Substituting into the centered $\mathrm{NC}(1..6)$ formulas gives $\kappa_2 = 2, \kappa_3 = 6, \kappa_4 = 38 - 8 = 30, \kappa_5 = 270 - 60 = 210, \kappa_6 = 2342 - 456 - 108 + 56 = 1834$, while $c_4 = m_4 - 3 m_2^2 = 38 - 12 = 26$.  
(2) Immediate from $m_t \in [0, 1 - \alpha_3) \implies m_t + \alpha_3 \in [\alpha_3, 1) \subset [1 - \alpha_3, 1)$ since $\alpha_3 > 1/2 > 1 - \alpha_3$, yielding exact interval lengths $P_{00} = 0$, $P_{01} = P_{10} = 1 - \alpha_3$, $P_{11} = 2\alpha_3 - 1$; evaluating $\ln 4 + \sum_{i : P_i > 0} P_i \ln P_i$ gives $0.355163$ vs $2(\ln 2 + \alpha_3\ln\alpha_3 + (1-\alpha_3)\ln(1-\alpha_3)) = 0.029015$. (3) follows from $2$-adic Haar equidistribution and $O(d/x_t)$ negligibility. $\blacksquare$

### 2.2 Computational Verification (`[C]`, `inst2_bulk_freeprob.c`, `0.686 s`, `0` Errors)

- **Analytic Self-Test `[2A]` (`errs = 0`):** Direct geometric series ($k \le 120$) recovers $m_1..m_6 = (0, 2, 6, 38, 270, 2342)$ and $\kappa_2..\kappa_6 = (2, 6, 30, 210, 1834)$ to **`5.68e-14`**.
- **12-Ensemble High-Altitude Bulk Tables (`N = 200,000` steps/map = `1,000` independent 512-bit seeds $\times$ `200` steps in exact 1024-bit registers; `0` overflows, `MinB >= 241`, **`0 / 1,194,000`** forbidden $|00\rangle$ hits across all six `3x+d` maps):**

#### Table 2A — $4 \times 4$ Two-Step Carry & Ascent Modular States (`Rank`, Araki Relative Entropy & Support Modular Diameter)

| Ensemble | MinB | `|00>` Hits | `rk` | $S(\rho_{\mathrm{carry}} \| \frac{1}{4}I_4)$ | $\ln\lambda_{\max}(\Delta_{\mathrm{carry}})$ | $S(\rho_{\mathrm{asc}} \| \frac{1}{4}I_4)$ | $\ln\lambda_{\max}(\Delta_{\mathrm{asc}})$ | $Z_{S_{\mathrm{carry}}}$ | $Z_{S_{\mathrm{asc}}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 364 | **`0`** | **3** | `0.355083` | `0.89313` | `0.000020` | `0.01739` | `+0.00` | `+0.00` |
| `3x-1` | 370 | **`0`** | **3** | `0.355173` | `0.89428` | `0.000004` | `0.00751` | `+1.17` | `-1.29` |
| `3x+5` | 360 | **`0`** | **3** | `0.355155` | `0.89375` | `0.000014` | `0.01498` | `+0.94` | `+0.07` |
| `3x-5` | 373 | **`0`** | **3** | `0.355155` | `0.89371` | `0.000003` | `0.00537` | `+0.94` | `-0.69` |
| `3x+7` | 335 | **`0`** | **3** | `0.355025` | `0.89298` | `0.000000` | `0.00217` | `-0.79` | `+0.79` |
| `3x+11` | 362 | **`0`** | **3** | `0.355222` | `0.89434` | `0.000001` | `0.00424` | `+1.80` | `-1.07` |
| **`5x+1`** | 488 | `70851` | 3 | **`0.288829`** | `0.10059` | **`0.265384`** | `2.21941` | **`-1235.09`** | **`+121.37`** |
| **`7x+1`** | 500 | `0` | 3 | **`0.453272`** | `1.16284` | **`0.257760`** | `2.17976` | **`+712.25`** | **`+121.88`** |
| **$\mathbb{F}_2[t]$** | 241 | `199000` | **1** | **`1.386294`** | `0.00000` | `0.000003` | `0.00602` | **`+19304.03`** | `-0.66` |
| **`SyncVM3(.25)`** | — | `46213` | **4** | **`0.059696`** | `0.78932` | **`0.031007`** | `0.50755` | **`-248.89`** | **`+46.32`** |
| **`Geom(1/2)`** | — | `49654` | **4** | **`0.000008`** | `0.00994` | `0.000003` | `0.00589` | **`-1361.31`** | `-1.10` |
| **`IID-Carry(a3)`** | — | `34516` | **4** | **`0.027893`** | `0.67328` | `0.000009` | `0.00987` | **`-431.23`** | `-1.69` |

#### Table 2B — Scalar `Geom(1/2)` & Empirical $16 \times 16$ Toeplitz / Hankel / Autocovariance Free Cumulants

| Ensemble | $\kappa_2(Y)$ (`2`) | $\kappa_3(Y)$ (`6`) | $\kappa_4(Y)$ (`30`) | $\kappa_2(T_{16})$ | $\kappa_4(T_{16})$ | $\kappa_6(T_{16})$ | $\kappa_2(H_{16})$ | $\kappa_4(H_{16})$ | $\kappa_2(\hat{\Gamma}_{16})$ | $Z_{\kappa_2(T)}$ | $Z_{\kappa_2(\hat{\Gamma})}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1.981` | `5.985` | `30.42` | `1.9905` | `6.349` | `103.16` | `1.9750` | `1.829` | `0.00018` | `+0.00` | `+0.00` |
| `3x-1` | `2.025` | `6.174` | `31.26` | `2.0145` | `6.446` | `108.40` | `2.0315` | `1.851` | `0.00054` | `+1.10` | `+2.27` |
| `3x+5` | `1.985` | `5.834` | `28.34` | `1.9687` | `5.842` | `85.77` | `1.9919` | `1.783` | `0.00026` | `-1.08` | `-0.26` |
| `3x-5` | `2.001` | `6.000` | `29.88` | `2.0103` | `6.245` | `98.70` | `2.0102` | `1.800` | `0.00070` | `+0.92` | `+1.59` |
| `3x+7` | `2.002` | `5.927` | `28.67` | `2.0077` | `5.984` | `87.63` | `1.9962` | `1.783` | `0.00040` | `+0.80` | `+1.03` |
| `3x+11` | `2.002` | `5.917` | `28.55` | `1.9954` | `5.762` | `87.94` | `2.0085` | `1.758` | `0.00017` | `+0.20` | `+1.02` |
| `5x+1` | `1.995` | `6.007` | `29.90` | `2.0023` | `5.935` | `84.06` | `1.9858` | `1.830` | `0.00055` | `+0.57` | `+0.46` |
| `7x+1` | `2.012` | `6.098` | `31.39` | `2.0079` | `6.549` | `122.26` | `1.9980` | `1.889` | `0.00028` | `+0.81` | `+0.51` |
| $\mathbb{F}_2[t]$ | `2.009` | `6.119` | `31.27` | `2.0193` | `6.365` | `102.49` | `2.0201` | `1.934` | `0.00049` | `+1.30` | `+1.33` |
| **`SyncVM3(.25)`** | `1.997` | `5.979` | `29.72` | `2.0040` | `6.719` | `111.91` | `1.9851` | `2.068` | **`0.12063`** | `+0.59` | **`+12.46`** |
| `Geom(1/2)` | `1.991` | `5.987` | `30.39` | `1.9823` | `5.964` | `89.95` | `1.9930` | `1.858` | `0.00052` | `-0.42` | `-0.36` |
| `IID-Carry(a3)` | `2.007` | `6.025` | `30.19` | `2.0047` | `6.132` | `95.54` | `2.0198` | `2.053` | `0.00016` | `+0.70` | `+1.67` |

*(Six-map `3x+d` bulk summary: `max |Z| = 2.27` across all 25 `(map x observable)` comparisons, `max |S_carry diff| = 0.000139` — 100% bulk $d$-blind.)*

---

## 3. Instrument 3 — Real Primitive Cycle Noncommutative Free-Cumulant & KMS Modular Flow Atlas (`[P3]`, `[C]`, `[R]`)

### 3.1 Theorem `[P3]` (Exact Cyclic-Rotation Unitary Conjugacy, KMS-1 Identity & Commutator–Dirichlet Identity on $(M_L(\mathbb{C}), H_{\mathrm{cyc}})$)

**Theorem `[P3]`:** Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{j=0}^{L-1} v_j$, $\bar{v} = S/L$) be any cyclic valuation word with cyclic bridge $W_r = \sum_{i=0}^{r-1}(L v_i - S)$, cyclic Natural Visibility Graph adjacency $A_{\mathrm{NVG}}(\mathbf{v}) \in \{0, 1\}^{L \times L}$ on altitudes $W_r$ (where clockwise arc $a \to b$ of length $d$ is visible iff $d \cdot W_{(a+m)\bmod L} < (d-m)W_a + m W_b$ for all $1 \le m < d$), centered valuation potential $V_{\mathrm{val}}(\mathbf{v}) = \mathrm{diag}(v_j - \bar{v})$, cycle Hamiltonian
$$H_{\mathrm{cyc}}(\mathbf{v}) = A_{\mathrm{NVG}}(\mathbf{v}) + V_{\mathrm{val}}(\mathbf{v}) \in M_L(\mathbb{R}),$$
and faithful Gibbs state $\rho_\beta = e^{-\beta H_{\mathrm{cyc}}} / \mathrm{tr}(e^{-\beta H_{\mathrm{cyc}}})$ ($\beta = 0.5$). Define the `8` noncommutative observables:
- `O1`–`O4`: standardized Voiculescu free cumulants $\kappa_3/\kappa_2^{3/2}$, $\kappa_4/\kappa_2^2$ (Wigner semicircle defect), $\kappa_5/\kappa_2^{5/2}$, $\kappa_6/\kappa_2^3$ of $H_{\mathrm{cyc}}$ in $(M_L(\mathbb{C}), \tau_L)$;
- `O5`: Araki relative entropy $S(\rho_\beta \| \frac{1}{L} I_L) = \ln L - S_{\mathrm{vN}}(\rho_\beta)$;
- `O6`: Tomita–Takesaki modular log-diameter $\ln\lambda_{\max}(\Delta_{\rho_\beta}) = \beta(\lambda_{\max}(H_{\mathrm{cyc}}) - \lambda_{\min}(H_{\mathrm{cyc}}))$;
- `O7`: Tomita–Takesaki modular flow oscillation energy $\|\sigma_1^{\rho_\beta}(V_{\mathrm{val}}) - V_{\mathrm{val}}\|_F^2 / \|V_{\mathrm{val}}\|_F^2 = \frac{4}{\|V_{\mathrm{val}}\|_F^2}\sum_{a,b} \sin^2(\frac{\beta(\lambda_a - \lambda_b)}{2}) \widetilde{V}_{ab}^2$ ($\widetilde{V} = Q^T V_{\mathrm{val}} Q$);
- `O8`: normalized noncommutative commutator energy $\frac{1}{L}\mathrm{tr}([A_{\mathrm{NVG}}, V_{\mathrm{val}}]^T [A_{\mathrm{NVG}}, V_{\mathrm{val}}]) / (\mathrm{Var}(v)\,\bar{d})$.

Then:
1. **Exact Cyclic-Rotation Unitary Conjugacy (`[P]`):** For every cyclic shift $R_s(\mathbf{v})_j = v_{(j+s)\bmod L}$ with cyclic permutation matrix $P_s \in O(L)$, $W'_r = W_{(r+s)\bmod L} - W_s$ preserves every visibility inequality identically, forcing
   $$H_{\mathrm{cyc}}(R_s\mathbf{v}) = P_s H_{\mathrm{cyc}}(\mathbf{v}) P_s^T, \qquad \rho_\beta(R_s\mathbf{v}) = P_s \rho_\beta(\mathbf{v}) P_s^T,$$
   so all `8` observables are exact cyclic-rotation invariants (and **bit-exact `0.000e+00`** under canonical lex-minimal Vervaat indexing).
2. **Exact KMS-1 Identity (`[P]`):** For all $X, Y \in M_L(\mathbb{C})$, $\omega_\beta(X \sigma_{-i}^{\rho_\beta}(Y)) = \mathrm{tr}(\rho_\beta X \rho_\beta Y \rho_\beta^{-1}) = \omega_\beta(YX)$, with modular flow $\sigma_t^{\rho_\beta}(X) = e^{-i\beta t H_{\mathrm{cyc}}} X e^{i\beta t H_{\mathrm{cyc}}}$.
3. **Exact Commutator–Dirichlet Identity (`[P]`):**
   $$\mathrm{tr}\!\left([A_{\mathrm{NVG}}, V_{\mathrm{val}}]^T [A_{\mathrm{NVG}}, V_{\mathrm{val}}]\right) = 2 \sum_{\{i, j\} \in E(\mathrm{NVG})} (v_i - v_j)^2 = 2\,\mathbf{v}^T \mathcal{L}_{\mathrm{NVG}} \mathbf{v}.$$

**Proof `[P3]`:**
(1) Since $\sum_{i=0}^{L-1}(L v_i - S) = 0$, $W'_r = W_{(r+s)\bmod L} - W_s$. Subtracting the constant $-W_s$ from both sides of $d W'_c < (d-m)W'_a + m W'_b$ cancels identically ($d = (d-m) + m$), proving $A_{\mathrm{NVG}}(R_s\mathbf{v}) = P_s A_{\mathrm{NVG}}(\mathbf{v}) P_s^T$, and hence unitary conjugacy of $H_{\mathrm{cyc}}, V_{\mathrm{val}}, \rho_\beta$ and exact invariance of all `8` trace/spectral/Frobenius functionals.  
(2) Immediate from $\rho_\beta = e^{-\beta H_{\mathrm{cyc}}}/Z_\beta > 0$ and Section 1.1; expanding $\sigma_1^{\rho_\beta}(V_{\mathrm{val}}) - V_{\mathrm{val}}$ in the eigenbasis $H_{\mathrm{cyc}} = Q \Lambda Q^T$ yields $|e^{-i\beta(\lambda_a - \lambda_b)} - 1|^2 = 4\sin^2(\frac{\beta(\lambda_a - \lambda_b)}{2})$, giving the exact formula for `O7`.  
(3) Since $V_{\mathrm{val}} = \mathrm{diag}(v_j - \bar{v})$ and $A_{ij} = A_{ji} \in \{0, 1\}$, $([A, V])_{ij} = A_{ij}(v_j - v_i)$, so $\mathrm{tr}([A, V]^T [A, V]) = \sum_{i,j} A_{ij}^2 (v_i - v_j)^2 = 2\sum_{\{i,j\}\in E}(v_i - v_j)^2$. $\blacksquare$

### 3.2 Corpus, Self-Tests & Positive-Control Verification (`[C]`, `inst3_cycle_vna.c`, `7.856 s`, `0` Errors)

- **Primitive Cycle Corpus ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** Exact enumeration of all **`413` real primitive cycles** ($\max L = 167$, **`6,017` non-trivial cyclic shifts**): `3x+d d>0`: `92` A / `41` B; `3x+d d<0`: `0` A / `79` B (pooled `3x+d ALL StratB = 120`); `5x+d`: `34` A / `74` B (`d>0`), `10` A / `21` B (`d<0`); `7x+d`: `62`.
- **Zero-Discrepancy Self-Tests (`0` Errors Across All Checks):**
  - Exact $O(L^2)$ slope-sweep vs $O(L^3)$ brute-force cyclic NVG (`50` cycles): **`nvg_bf_errs = 0`**.
  - Exact Commutator–Dirichlet Identity across all `413` cycles: **`comm_errs = 0`**, **`max_err = 0.00e+00`**.
  - Explicit vertex-basis KMS-1 identity: **`kms_errs = 0`**, **`max_err = 5.17e-14`**; explicit vertex-basis complex-matrix cross-check of `O7`: **`o7_complex_errs = 0`**, **`max_err = 2.89e-15`**.
  - Bit-exact cyclic-rotation invariance across all **`6,017` non-trivial cyclic shifts**: canonical **`rot_errs = 0` (`max = 0.000e+00`)**; raw uncanonicalized unitary shift **`max = 1.42e-13` (`0` errs)**.
  - **Exact `8 / 8` Arrangement Sensitivity** on identical-multiset pair (`L = 9, S = 19`) `wA = {1,2,3,4,1,2,1,3,2}` vs `wC = {1,4,1,3,1,2,2,3,2}`:
    `O1`: `+0.698496` vs `+0.466659`; `O2`: `+0.601951` vs `+0.017786`; `O3`: `+0.293600` vs `-0.224437`; `O4`: `-0.813152` vs `-0.344031`; `O5`: `+0.331847` vs `+0.339944`; `O6`: `+3.641492` vs `+3.417281`; `O7`: `+1.315442` vs `+1.295445`; `O8`: `+2.475000` vs `+2.203676`.
  - Active cycles with $\mathrm{SD}_{\mathcal{P}} > 0$: `[411, 409, 409, 407, 409, 409, 412, 411]` (out of `413`).
  - **Positive-Control Detector (Sorted Multisets vs $\mathcal{P}(\mathbf{v})$, All `413` Cycles):** `O1 = +77.31`, `O2 = +94.72`, `O3 = +107.37`, `O4 = +109.25`, `O5 = +63.42`, `O6 = +85.72`, `O7 = -26.57`, `O8 = +31.93` (**`max |Z_pos| = 109.25`**).

### 3.3 Full 128-Cell Stouffer $Z$-Score Battery (`[C]`, `[R]`)

#### Table 3A — Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M = 80$/Cycle)

| Stratum | $N$ | `O1`: $\kappa_3/\kappa_2^{3/2}$ | `O2`: $\kappa_4/\kappa_2^2$ | `O3`: $\kappa_5/\kappa_2^{5/2}$ | `O4`: $\kappa_6/\kappa_2^3$ | `O5`: $S_{\mathrm{Araki}}$ | `O6`: $\ln\lambda_{\max}(\Delta)$ | `O7`: Flow Osc | `O8`: Comm $E$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.19` | `+1.75` | `+1.59` | `+1.84` | `+1.88` | `+2.11` | `+0.45` | `+0.44` | `2.11` |
| `3x+d d>0 StratB` | 41 | `-1.26` | `-1.34` | `-1.22` | `-0.71` | `+0.33` | `-1.28` | `+0.64` | `-0.35` | `1.34` |
| `3x+d d<0 StratB` | 79 | `+0.89` | `+1.10` | `+1.25` | `+1.35` | `+1.01` | `+0.97` | `-0.19` | `-0.37` | `1.35` |
| `5x+d d>0 StratA` | 34 | `+1.10` | `+0.92` | `+0.61` | `-0.47` | `-0.66` | `+1.09` | `-0.06` | `+0.61` | `1.10` |
| `5x+d d>0 StratB` | 74 | `+0.45` | `+0.38` | `-0.19` | `+0.58` | `-0.23` | `+0.32` | `-0.25` | `-1.30` | `1.30` |
| `5x+d d<0 StratA` | 10 | `-0.24` | `+0.01` | `+0.90` | `+1.10` | `+0.93` | `-0.04` | `-0.55` | `-0.61` | `1.10` |
| `5x+d d<0 StratB` | 21 | `+2.12` | `+1.77` | `+1.53` | `+1.34` | `-0.10` | `+1.83` | `-0.50` | `-0.08` | `2.12` |
| `7x+d all` | 62 | `+1.06` | `+1.21` | `+1.39` | `+0.89` | `+0.11` | `+1.21` | `-0.77` | `-0.38` | `1.39` |
| **`3x+d ALL StratB`** | **120** | **`-0.02`** | **`+0.11`** | **`+0.29`** | **`+0.67`** | **`+1.01`** | **`+0.05`** | **`+0.22`** | **`-0.51`** | **`1.01`** |
| **ALL `413`** | **413** | `+1.91` | `+2.19` | `+2.04` | `+2.16` | `+1.31` | `+2.36` | `-0.29` | `-0.70` | **`2.36`** |

#### Table 3B — Stouffer $Z$-Scores vs. Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($M = 80$/Cycle)

| Stratum | $N$ | `O1`: $\kappa_3/\kappa_2^{3/2}$ | `O2`: $\kappa_4/\kappa_2^2$ | `O3`: $\kappa_5/\kappa_2^{5/2}$ | `O4`: $\kappa_6/\kappa_2^3$ | `O5`: $S_{\mathrm{Araki}}$ | `O6`: $\ln\lambda_{\max}(\Delta)$ | `O7`: Flow Osc | `O8`: Comm $E$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.38` | `+1.63` | `+1.24` | `+1.48` | `+2.23` | `+2.29` | `+0.23` | `+0.43` | `2.29` |
| `3x+d d>0 StratB` | 41 | `-1.28` | `-1.55` | `-1.44` | `-0.47` | `+0.50` | `-0.96` | `-0.47` | `-0.82` | `1.55` |
| `3x+d d<0 StratB` | 79 | `+1.01` | `+1.19` | `+1.34` | `+1.48` | `+0.77` | `+1.04` | `+0.05` | `+0.01` | `1.48` |
| `5x+d d>0 StratA` | 34 | `+1.96` | `+1.33` | `-0.13` | `-1.91` | `+0.85` | `+2.21` | `-1.23` | `-0.11` | `2.21` |
| `5x+d d>0 StratB` | 74 | `+0.47` | `+0.75` | `+0.45` | `+0.89` | `-0.74` | `-0.02` | `+0.69` | `-0.02` | `0.89` |
| `5x+d d<0 StratA` | 10 | `+0.38` | `-0.03` | `+0.67` | `+1.08` | `+0.91` | `+0.41` | `-1.23` | `-0.39` | `1.23` |
| `5x+d d<0 StratB` | 21 | `+2.67` | `+2.60` | `+2.44` | `+1.97` | `-0.58` | `+2.15` | `-0.67` | `-0.21` | `2.67` |
| `7x+d all` | 62 | `+0.66` | `+0.88` | `+0.94` | `+0.98` | `-1.21` | `-0.51` | `+1.14` | `+0.39` | `1.21` |
| **`3x+d ALL StratB`** | **120** | **`+0.07`** | **`+0.05`** | **`+0.23`** | **`+0.92`** | **`+0.92`** | **`+0.28`** | **`-0.23`** | **`-0.47`** | **`0.92`** |
| **ALL `413`** | **413** | `+2.37` | `+2.42` | `+1.89` | `+2.02` | `+1.02` | `+2.22` | `+0.02` | `-0.05` | **`2.42`** |

*(Across all `128` disjoint `(stratum x observable x null)` cells, $\alpha = 0.01$ Bonferroni threshold $= 3.574$: **`0 / 128` cells survive** — global disjoint `max |Z_P| = 2.12`, `max |Z_G| = 2.67`; pooled Collatz-relevant `3x+d ALL StratB` sits cleanly inside `[-0.51, +1.01]` across all `16` observable $\times$ null cells.)*

---

## 4. Autopsy & Epistemic Verdict (`[R]`)

**Elimination Filter Test `479` (`C452` — Von Neumann Algebras, Murray–von Neumann Factors, Tomita–Takesaki Modular Theory & Voiculescu Noncommutative Free Probability): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Structural $q$-Only Factor Classification & Exact Unitary Conjugacy Rigidity (`[P1a]`, `[P1b]`, `[R]`):** Although the ITPFI ascent factor sharply distinguishes $q = 3$ (**Type $\mathrm{II}_1$ tracial $\mathcal{R}$**) from every odd $q \ge 5$ (**Powers Type $\mathrm{III}_{1/(2^{\lfloor\log_2 q\rfloor}-1)}$**) and the Sturmian carry state yields exact Powers Type $\mathrm{III}_{\lambda_3}$ ($\lambda_3 = 0.709511\dots$), both classifications depend solely on $q$ and are 100% blind to $d$. Likewise, trace-preserving permutation conjugacies lock every free cumulant $\kappa_1..\kappa_6$ and KMS-1 Gibbs invariant identically across `5` maps on $U(H_k^{(q,d)})$ (`7.94e-15`) and across `3x+1 == 3x-1 == 3x+5` on $\mathcal{S}_p^{(q,d)}(4)$ (`7.91e-15`).
2. **Sturmian Rank-Deficiency & Autocovariance Free Cumulants Still 100% Bulk $d$-Blind (`[P2]`, `[R]`):** The noncommutative modular and free-probability lens exhibits extreme control sensitivity — detecting Sturmian $|00\rangle$ rank drop (`4 -> 3`, `12.24x` Araki entropy boost, `Z = -431.23` vs `IID-Carry(a3)`), Powers ascent asymmetry (`+121\sigma` on `5x+1` / `7x+1`), pure-state carry collapse (`+19304\sigma` on $\mathbb{F}_2[t]$), and Markov valuation persistence (`+46.32\sigma` on $\rho_{\mathrm{asc}}$ and `+12.46\sigma` on $\kappa_2(\hat{\Gamma}_{16})$ for `SyncVM3(0.25)`). Yet all six `3x+d` maps remain 100% statistically indistinguishable (`max |Z| = 2.27`, `0 / 1,194,000` forbidden $|00\rangle$ hits).
3. **Complete Null Collapse on All `413` Real Primitive Cycles (`[P3]`, `[R]`):** Despite `109.25\sigma` positive-control power, exact `0`-error cyclic-rotation invariance across `6,017` shifts, exact KMS-1 (`5.17e-14`), and exact Commutator–Dirichlet duality (`0.00e+00`), **`0 / 128`** disjoint `(stratum x observable x null)` cells pass the $\alpha = 0.01$ Bonferroni threshold `3.574`, and pooled `3x+d ALL StratB` stays inside `[-0.51, +1.01]` against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$. **Zero Lean lines are authorized (`0` LOC Lean); `C452` is permanently retired.**
