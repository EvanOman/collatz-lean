# Wave 202B (`C475–C476`, Elimination Filter Tests `504–505`, Candidate Dossier `#205`): Seiberg–Witten & Donaldson 4-Manifold Gauge Theory + Hitchin Integrable Systems, Higgs Bundles & Geometric Langlands Opers

**Combined Wave Verdict: `[R]` — Both Continents (`C475` & `C476`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 176` and `0 / 176` Bonferroni Exceedances Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C475` (Test `504`):** Seiberg–Witten & Donaldson 4-manifold gauge theory, Witten's Conjecture on elliptic surfaces $E(n)$, Kronheimer–Mrowka adjunction & Thom conjecture, exact Göttsche–Zagier $b_2^+=1$ chamber wall-crossing & $\mathrm{SO}(3)$ $\mathbb{CP}^2$ Donaldson invariants, and Lorentzian $\mathrm{O}^+(1,4;\mathbb{Z})$ Cremona–blowup cycle atlas (`8.294 s` independent C11 replay, `0` errors).
- **Part II — Continent `C476` (Test `505`):** Hitchin integrable systems, $\mathrm{SL}_2$ Gaudin–Hitchin commuting Hamiltonians & spectral curves, Non-Abelian Hodge $P=W$ Fricke–Vogt / Markoff character varieties & Goldman symplectic form, and Fuchsian $\mathrm{SL}_2$ Geometric Langlands opers (`5.553 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C475` (Test `504`) — Seiberg–Witten & Donaldson 4-Manifold Gauge Theory

# Wave 202B-A — Continent `C475` (Elimination Filter Test `504`): Seiberg–Witten & Donaldson 4-Manifold Gauge Theory, Witten's Conjecture on Elliptic Surfaces $E(n)$, Göttsche–Zagier $b_2^+ = 1$ Modular Wall-Crossing & Lorentzian Cremona Cycle Atlas

**Test:** Elimination Filter Test `504` (`C475`)  
**Domain:** Seiberg–Witten & Donaldson 4-manifold gauge theory — Kronheimer–Mrowka simple-type correspondence and adjunction inequalities, Witten's conjecture on elliptic surfaces $E(n)$ ($E(2) = K3$), Fintushel–Stern blowup elliptic curves, exact Göttsche–Zagier / Kotschick–Morgan $b_2^+ = 1$ modular chamber wall-crossing on rational surfaces $X_k = \mathbb{CP}^2 \# k\overline{\mathbb{CP}}^2$, and Lorentzian Cremona–blowup hyperbolic period-point dynamics in $\mathrm{O}^+(1, 4; \mathbb{Z})$ applied to the generalized Collatz map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.  
**Verdict:** **`[R]` REFUTED as a Collatz cycle-elimination obstruction** — accompanied by **`[P]` four proved structural rigidity/invariance theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)** and **`[C]` zero-error exact C11 verification** across all three instruments (`total_wall_time = 8.403 s`, `0` errors, `0` overflows, peak RSS `3.12 MB`).

---

## 1. Executive Summary

Continent `C475` tests whether the smooth 4-manifold gauge-theoretic invariants of Seiberg–Witten and Donaldson theory — Witten's simple-type correspondence on $E(n)$, Fintushel–Stern blowup cascades, Kronheimer–Mrowka adjunction genus bounds, Göttsche–Zagier $b_2^+ = 1$ modular wall-crossing, and Lorentzian Cremona–blowup period-point dynamics on $\mathcal{K}_4^+ \subset H^2(\mathbb{CP}^2 \# 4\overline{\mathbb{CP}}^2; \mathbb{R})$ — detect any arithmetic obstruction separating `3x + 1` from cycle-bearing controls (`3x - 1`, `3x + 5`, `3x - 5`, `3x + 7`, `3x + 11`, `5x + 1`, `7x + 1`) or separating real primitive Collatz cycles from exact permutation and fixed-sum composition nulls.

Three standalone, strictly compiled C11 instruments (`inst1_sw_donaldson.c`, `inst2_bulk_sw.c`, `inst3_cycle_sw.c`, orchestrated by `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary) establish the complete result:

1. **Exact Seiberg–Witten / Donaldson 4-Manifold Engine & Algebraic Rigidity (`[P1a]`, `[P1b]`, `[C]` — `inst1_sw_donaldson`, `0.040 s`, `2.61 MB`, `0` errors):**
   - Verified the $E_8$ even unimodular intersection lattice ($\det(E_8) = 1$, all 8 Sylvester minors positive, Rohlin signature $\sigma(K3) = -16 \equiv 0 \pmod{16}$) and **Witten's Conjecture** on elliptic surfaces $E(n)$ ($n = 2, 3, 4$, with $E(2) = K3$): exact Seiberg–Witten Laurent polynomial $SW_{E(n)}(t) = (t - t^{-1})^{n-2}$, Witten prefactor $2^{2+(7\chi+11\sigma)/4} = 2^{2-n}$, and exact Witten–Donaldson series $D_{E(n)}(h) = e^{Q(h)/2} \sinh^{n-2}(F \cdot h)$ verified coefficient-by-coefficient in exact 128-bit rational arithmetic through degree $12$ (`0` errors), along with the blowup correspondence $E(n) \# \overline{\mathbb{CP}}^2$ (`SW * (e^E + e^{-E})`, Donaldson factor $e^{-y^2/2}\cosh(y)$ with exact Fintushel–Stern coefficients $B_0 = 1, B_2 = 0, B_4 = -2, B_6 = 16, B_8 = -132, B_{10} = 1216$ and odd blowup $S_1 = 1, S_3 = -2, S_5 = 6, S_7 = -20, S_9 = 28$).
   - Verified the **Kronheimer–Mrowka Adjunction Inequality** and **Thom Conjecture** (`12/12` degrees on $\mathbb{CP}^2$, `48/48` section-fiber classes on $E(2)..E(4)$, and `36/36` quadratic Cremona invariance checks on $X_3..X_8$, `0` errors).
   - Verified the **$\mathrm{Spin}^c$ characteristic lattice parity law** ($c^2 \equiv 1 - k \pmod 8 \implies d(c) \in 2\mathbb{Z}$) and explicit Lorentzian chamber wall separation across $X_k = \mathbb{CP}^2 \# k\overline{\mathbb{CP}}^2$ ($k = 1 \dots 8$, plus $k = 10$ unperturbed $d(c) = 0$ Seiberg–Witten wall $c = K_{10}$ with $c^2 = -1$).
   - Implemented the **exact Göttsche–Zagier modular wall-crossing engine** in exact 128-bit rational $q$-series (`Jacobi` $\theta_3^4 - \theta_4^4 = \theta_2^4$, $\theta_3 \theta_4 = \theta_4(2\tau)^2$, $\eta^3 = \frac{1}{2}\theta_2 \theta_3 \theta_4$, and Fintushel–Stern $B_2(u) = 0, B_4(u) = -2, B_6(u) = 8u$ verified to `0` errors), recovering all exact $\mathrm{SO}(3)$ ($w_2 = H$) Donaldson invariants of $\mathbb{CP}^2$ through $d = 8$ (`D(1)=1`; `3/16, 5/16, 19/16`; `29/32, 19/32, 17/32, 23/32, 85/32`) and all `20/20` blowup identities on $\mathbb{F}_1 = \mathbb{CP}^2 \# \overline{\mathbb{CP}}^2$ ($\sigma = 0$) plus `7/7` cross-checks on $X_2 = \mathbb{CP}^2 \# 2\overline{\mathbb{CP}}^2$ ($\sigma = -1$, $\mu_{-1} = \mu_0 / \theta_4(2\tau)$) with **`0` exact rational errors**.
   - **Proved `[P1b]` Universal $2$-Adic Ruler-Word Lorentzian Conjugacy & Prime-Affine Schreier Rigidity:** Constructed 4 strictly positive-cone-preserving Cremona–blowup generators $B_1, \dots, B_4 \in \mathrm{O}^+(1, 4; \mathbb{Z})$ ($B_a = s_{H + \sum_{i\neq 5-a} E_i} \circ \prod r_{E_i}$, $\det = 1$, $\lambda_1 = 2 + \sqrt{3}$). Verified exact 5-map conjugacy (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) across $k = 3 \dots 7$ (`992` exact integer $\mathrm{O}^+(1,4;\mathbb{Z})$ matrix matches, `max_disp_diff = 9.09e-13`, `0` errors), and verified exact 3-map $\mathbb{F}_p$ $d$-invariance (`3x+1 == 3x-1 == 3x+5`, `max_det_diff = 3.11e-15`, `0` exact trace/cycle errors) alongside **`10/10` prime separation** from `5x+1`, `7x+1`, and Abelian `3x+p` across all 10 primes $p \in [11, 43]$.

2. **512-Bit Bulk Seiberg–Witten $b_2^+ = 1$ Period-Point Dynamics & Four-Regime Cremona Backtracking Lock (`[P2]`, `[C]` — `inst2_bulk_sw`, `0.208 s`, `2.12 MB`, `0` overflows, `0` errors):**
   - Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, `0` overflows), **Channel A** (valuation positive-cone Cremona boost drift `A1`, pure $(-2)$-reflection drift `A2`, Weyl $(-2)$-wall crossing density `A3`, and Witten–Donaldson blowup free energy `A4`) exhibits **complete bulk $d$-blindness** across all six `3x + d` maps (`max |Z| = 1.224`), while sharply separating `SyncVM3(0.25)` with opposite signs on boosts vs involutions (`A1 = +71.03σ` via axis alignment, `A2 = -28.50σ` via $s_\gamma^2 = I$ reflection backtracking, `A3 = -69.46σ`, `A4 = -13.63σ`).
   - On **Channel B** (MSB carries $c_t \in \{1, 2\}$ driving $L_1 = s_{\alpha_0}$ with $L_1^2 = I$ vs hyperbolic boost $L_2 = B_2$), we prove **`[P2]`**:
     - **Carry-free $\mathbb{F}_2[t]$ (`2,000 / 2,000` windows):** Exact analytical collapse onto `B1` $= \frac{1}{W} d_{\mathbb{H}^4} = 0.00000$ (`-3455.11σ`), `B2` $= 1/10 = 0.10000$ (`-1838.48σ`), `B3` $= g_{\mathrm{KM}}(3H - \sum E_i) = 6.00000$ (`-694.50σ`), `B4` $= 1.00000$, and chamber graph $1 - z$.
     - **Collatz `3x + d` (`12,000 / 12,000` = `100.00%` of windows):** Zero $L_1^2$ reflection backtracks (`12,000 / 12,000`), `100.00%` plastic-constant chamber lock $\det(I - z A_{\mathrm{ch}}) = 1 - z^2 - z^3$, and **complete bulk $d$-blindness** across all six `3x + d` maps (`max |Z| = 1.663`).
     - **`5x + 1` and `7x + 1` (`4,000 / 4,000` = `100.00%`):** Exact supergolden chamber lock $1 - z - z^3$ with massive hyperbolic separation (`B1 = -943.90σ` for `5x+1` due to `35.6%` `11`-backtracks vs `+1129.44σ` for `7x+1`).
     - **Rate-matched `IID-Carry(a3)`:** Suffers `17.21%` random `11`-backtracks (`+128.9σ`), `0 / 2,000` plastic chamber locks, and massive separation across all four Channel B observables (`B1 = +18.92σ`, `B2 = -81.33σ`, `B3 = -46.24σ`, `B4 = +128.9σ`).

3. **Complete `413`-Cycle Primitive Seiberg–Witten / Donaldson / Lorentzian-Cremona Atlas (`[P3]`, `[C]`, `[R]` — `inst3_cycle_sw`, `6.186 s`, `3.12 MB`, `0` errors):**
   - Verified the exact canonical `413`-cycle primitive census (`max_L = 167`, `max_S = 393`, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` cycles in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - Verified all self-audits to **`0` errors**: periodic geodesic eigen-equation $M u_+ = \lambda_1 u_+$ and Lorentzian nullness $u_+^2 = 0$ (`max_res = 6.66e-16`), sparse Lanczos vs dense Householder+QL on $W_{\mathrm{DW}}$ (`max_err = 1.61e-15`), and exact cyclic-rotation invariance across all `6,017` non-trivial shifts $\times$ `8` observables (`48,136` checks, `max_err = 3.28e-15`, **`0 / 6,017` shift errors**).
   - Confirmed **`8/8` arrangement sensitivity** via the sorted-multiset positive control (`min |Z_pos| = 19.02σ`, `max |Z_pos| = 86.37σ`: `O1 = +78.12σ`, `O2 = +86.37σ`, `O3 = +19.64σ`, `O4 = -28.76σ`, `O5 = +29.92σ`, `O6 = +19.02σ`, `O7 = -66.16σ`, `O8 = -80.11σ`).
   - Across the complete **`176`-cell** Stouffer $Z$ matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` exact nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **`0 / 176` cells** exceed the `3.574` threshold (and `0 / 176` exceed the exact 176-test two-sided Bonferroni $\alpha = 0.01$ threshold `4.026`), with **`max |Z_176| = 3.143`** (`7x-d (d<0) StratB`, `O2`, $\mathcal{P}(\mathbf{v})$ — right at the expected Gaussian maximum $\sqrt{2\ln 176} \approx 3.22$). Across pooled `3x±d ALL StratB` (`120` cycles), **`0 / 16` cells** exceed threshold (**`max |Z| = 1.662`**).

**Obstruction Conclusion `[R]`:** Seiberg–Witten and Donaldson 4-manifold invariants — including Witten's $E(n)$ correspondence, Fintushel–Stern blowup cascades, Kronheimer–Mrowka adjunction genus bounds, Göttsche–Zagier $b_2^+ = 1$ modular wall-crossing, and Lorentzian $\mathrm{O}^+(1,4;\mathbb{Z})$ Cremona period-point geometry — deliver sharp algebraic separation of the multiplicative base $q$ and carry-versus-carry-free arithmetic, but are **provably $(q,d)$-blind on $\mathbb{Z}_2$, provably $d$-blind on $\mathbb{F}_p$ and in 512-bit bulk dynamics, and statistically indistinguishable from uniform permutation and fixed-sum composition nulls on all 413 real primitive cycles**. Continent `C475` is therefore **closed and refuted `[R]`** as a cycle-elimination filter for `3x + 1`.

---

## 2. Theoretical Foundations & Self-Contained Proofs

### Theorem `[P1a]`: Witten's Conjecture on Elliptic Surfaces $E(n)$, Fintushel–Stern Blowup Curve, Kronheimer–Mrowka Adjunction & Göttsche–Zagier $b_2^+ = 1$ Wall-Crossing

**Statement `[P]`:**
1. *(Witten's Conjecture on $E(n)$ and Blowup Correspondence)* Let $E(n)$ ($n \ge 2$) be the simply connected elliptic surface with $b_2^+ = 2n - 1$, $b_2^- = 10n - 1$, $\chi = 12n$, $\sigma = -8n$, and fiber class $F$ ($F^2 = 0$). Its Seiberg–Witten Laurent polynomial is $SW_{E(n)}(e^F) = (e^F - e^{-F})^{n-2}$, with $n - 1$ basic classes $K_j = (n - 2 - 2j) F$ ($0 \le j \le n-2$), all of expected moduli dimension $d(K_j) = \frac{1}{4}(K_j^2 - 2\chi - 3\sigma) = 0$ and obeying $SW(-K) = (-1)^n SW(K)$. Under Witten's simple-type formula, the prefactor $2^{2 + (7\chi + 11\sigma)/4} = 2^{2-n}$ combines identically with $SW_{E(n)}$ to give the exact Donaldson series
   $$D_{E(n)}(h) = e^{Q(h)/2} \cdot 2^{2-n} \sum_{j=0}^{n-2} (-1)^j \binom{n-2}{j} e^{(n-2-2j)(F \cdot h)} = e^{Q(h)/2} \sinh^{n-2}(F \cdot h).$$
   For the single blowup $X' = E(n) \# \overline{\mathbb{CP}}^2$ with exceptional class $E$ ($E^2 = -1$, $h = h_0 + y E$), $\chi' = \chi + 1$, $\sigma' = \sigma - 1$, $2 + (7\chi' + 11\sigma')/4 = 1 - n$, and $SW_{X'} = SW_{E(n)} (e^E + e^{-E})$, yielding the exact Fintushel–Stern simple-type blowup series
   $$D_{X'}(h_0 + y E) = D_{E(n)}(h_0) \cdot e^{-y^2/2} \cosh(y) = D_{E(n)}(h_0) \sum_{m=0}^{\infty} B_{2m}(2) \frac{y^{2m}}{(2m)!},$$
   with universal vanishing $B_2(2) = 0$ and $B_4(2) = -2$. More generally, for arbitrary point-class value $u$ (not necessarily simple type), the Fintushel–Stern elliptic curve $y^2 = 4z^3 - \frac{4}{3}(u^2 - 3)z - \frac{4}{27}(2u^3 - 9u)$ has discriminant $\Delta(u) = 16(u^2 - 4)$, degenerating precisely at the simple-type locus $u = \pm 2$.
2. *(Spin$^c$ Parity Law & $b_2^+ = 1$ Interior Walls on $X_k = \mathbb{CP}^2 \# k\overline{\mathbb{CP}}^2$)* Every characteristic class $c = c_0 H - \sum_{i=1}^k c_i E_i \equiv w_2(X_k) \pmod 2$ has all $c_j$ odd, forcing $c^2 \equiv 1 - k \pmod 8$ and hence $d(c) = \frac{c^2 - (9 - k)}{4} \in 2\mathbb{Z}$ identically. A wall $W_c = c^\perp \cap \mathcal{K}_k^+$ intersects the positive cone $\mathcal{K}_k^+ = \{\omega \in \mathbb{R}^{1,k} : \omega^2 > 0, \omega \cdot H > 0\}$ if and only if $c^2 < 0$, in which case $\omega_1 = (1, t \mathbf{c}/\|\mathbf{c}\|)$ (for $t \in (|c_0|/\|\mathbf{c}\|, 1)$) and $\omega_2 = (1, \mathbf{0})$ lie strictly in $\mathcal{K}_k^+$ on opposite sides of $W_c$. Consequently, unperturbed $d(c) \ge 0$ Seiberg–Witten walls inside $\mathcal{K}_k^+$ first appear at $k = 10$ ($9 - k = -1$, realized by $c = K_{10} = -3H + \sum_{i=1}^{10} E_i$ with $c^2 = -1, d(c) = 0$), whereas $\mathrm{SO}(3)$ Donaldson walls ($\xi \equiv w \pmod 2$, $\xi^2 < 0$) exist for every $k \ge 1$.
3. *(Göttsche–Zagier Modular Wall-Crossing)* Setting $q = e^{2\pi i \tau}$, $t = q^{1/8}$, and using the Jacobi theta constants $\theta_2, \theta_3, \theta_4$ and $\theta_4(2\tau) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2}$ satisfying $\theta_3^4 - \theta_4^4 = \theta_2^4$, $\theta_3 \theta_4 = \theta_4(2\tau)^2$, and $\eta(\tau)^3 = \frac{1}{2}\theta_2 \theta_3 \theta_4$, define
   $$u(\tau) = 2 \frac{\theta_3^4 + \theta_4^4}{\theta_2^4}, \qquad S(\tau) = \frac{2 i}{\theta_2^2}, \qquad T(\tau) = S(\tau)^2 \frac{\sum_{n\in\mathbb{Z}} (-1)^n (2n)^2 q^{n^2}}{\theta_4(2\tau)}, \qquad \mu_\sigma(\tau) = 64 \frac{\theta_4(2\tau)^{8 + \sigma}}{\theta_2^6}.$$
   Then the blowup sum $\sum_{n\in\mathbb{Z}} (-1)^n q^{n^2} e^{-2n y S(\tau)} e^{-y^2 T(\tau)/2} / \theta_4(2\tau)$ equals the exact Fintushel–Stern blowup function $B(u(\tau), y) = e^{-u(\tau) y^2/6}\sigma_3(y)$ identically as a $q$-series (giving $B_2(u) \equiv 0$, $B_4(u) \equiv -2$, $B_6(u) \equiv 8u$), and summing the wall-crossing residues $\mathrm{Res}_{q=0}\!\left(\frac{dq}{q} (-1)^{(\xi^2 + \xi\cdot K)/2} \mu_\sigma(\tau) q^{-\xi^2/4} \exp(\frac{h^2}{2} T + (\xi\cdot h) S + p u)\right)$ over all walls separating the vanishing fiber chamber $F = H - E_1$ from $H$ on $\mathbb{F}_1 = X_1$ ($\sigma = 0$) and $X_2$ ($\sigma = -1$) yields the exact $\mathrm{SO}(3)$ ($w_2 = H$) Donaldson invariants of $\mathbb{CP}^2$.

**Proof:**
1. For $E(n)$, $2\chi + 3\sigma = 24n - 24n = 0$ and $7\chi + 11\sigma = 84n - 88n = -4n$, so $2 + \frac{7\chi + 11\sigma}{4} = 2 - n$. By the binomial theorem,
   $$2^{2-n} \sum_{j=0}^{n-2} (-1)^j \binom{n-2}{j} e^{(n-2-2j)z} = \left(\frac{e^z - e^{-z}}{2}\right)^{n-2} = \sinh^{n-2}(z).$$
   Similarly, $SW(-K_j) = (-1)^{n-2-j}\binom{n-2}{n-2-j} = (-1)^{n-2}(-1)^j\binom{n-2}{j} = (-1)^n SW(K_j)$. Blowing up shifts $\chi \mapsto \chi + 1$, $\sigma \mapsto \sigma - 1$, $Q(h_0 + y E) = Q(h_0) - y^2$, and $2 + \frac{7\chi' + 11\sigma'}{4} = 1 - n$, so $2^{1-n}(e^F - e^{-F})^{n-2}(e^E + e^{-E}) e^{Q(h_0)/2 - y^2/2} = e^{Q(h_0)/2}\sinh^{n-2}(F\cdot h_0) e^{-y^2/2}\cosh(y)$. For the Fintushel–Stern cubic $4z^3 - g_2 z - g_3$ with $g_2 = \frac{4}{3}(u^2 - 3)$ and $g_3 = \frac{4}{27}(2u^3 - 9u)$, direct expansion yields $\Delta(u) = g_2^3 - 27 g_3^2 = \frac{16}{27}[4(u^2-3)^3 - u^2(2u^2-9)^2] = 16(u^2 - 4)$.
2. Every odd integer satisfies $c_j^2 \equiv 1 \pmod 8$, so $c^2 = c_0^2 - \sum_{i=1}^k c_i^2 \equiv 1 - k \pmod 8$, whence $c^2 - (9 - k) \equiv -8 \equiv 0 \pmod 8$ and $d(c) = (c^2 - (9 - k))/4$ is even. By the reverse Cauchy–Schwarz inequality in $\mathbb{R}^{1,k}$, if $c^2 \ge 0$ ($c \neq 0$) then $|c_0| \ge \|\mathbf{c}\|$ while $\omega_0 > \|\boldsymbol{\omega}\|$ for $\omega \in \mathcal{K}_k^+$, so $c \cdot \omega = c_0 \omega_0 - \mathbf{c} \cdot \boldsymbol{\omega}$ never vanishes on $\mathcal{K}_k^+$. Conversely, if $c^2 < 0$ then $\|\mathbf{c}\| > |c_0|$; assuming $c_0 > 0$ (otherwise negate $c$), choosing $t \in (c_0/\|\mathbf{c}\|, 1)$ gives $\omega_1^2 = 1 - t^2 > 0$, $\omega_1 \cdot c = c_0 - t\|\mathbf{c}\| < 0$, and $\omega_2 \cdot c = c_0 > 0$. Requiring both $c^2 < 0$ and $d(c) \ge 0$ ($c^2 \ge 9 - k$) forces $9 - k < 0 \iff k \ge 10$.
3. By Landen's transformation on the lattice $(1, 2\tau)$, $e_1(2\tau) - e_2(2\tau) = \pi^2 \theta_4(2\tau)^4 = \pi^2 \theta_3^2 \theta_4^2$ and $e_1(2\tau) + e_2(2\tau) - 2e_3(2\tau) = \frac{\pi^2}{2}(\theta_3^4 + \theta_4^4)$. Rescaling the period by $(2\omega_1)^{-2} = \frac{4}{\pi^2 \theta_2^4}$ maps $e_1 + e_2 - 2e_3 \mapsto u(\tau) = 2(\theta_3^4 + \theta_4^4)/\theta_2^4$ and $e_1 - e_2 \mapsto \sqrt{u^2 - 4} = 4\theta_3^2\theta_4^2/\theta_2^4$, identifying the rescaled elliptic curve with the Fintushel–Stern curve and matching the $\theta_4(2\tau, z)$ blowup sum to $e^{-u y^2/6}\sigma_3(y)$ with $S(\tau) = 2i/\theta_2^2$ and $T(\tau)$ fixed by $B_2(u) = 0$. Under blowup $\sigma \mapsto \sigma - 1$, summing over $\xi' = \xi + 2n E$ introduces $\theta_4(2\tau) B(u, y)$, which cancels the shift $\mu_{\sigma-1} = \mu_\sigma / \theta_4(2\tau)$. On $\mathbb{F}_1$ with $w_2 = H$, $w_2 \cdot (H - E) = 1$ is odd so the Donaldson invariant vanishes identically in the ruled fiber chamber $F = H - E$, making the $H$-chamber invariant equal to the exact wall-crossing sum over $0 < A < B$ ($A$ odd, $B$ even). $\square$

---

### Theorem `[P1b]`: Positive-Cone Cremona–Blowup Isometries, Universal $2$-Adic Ruler-Word Conjugacy & Prime-Affine Schreier Rigidity

**Statement `[P]`:** Let $H^2(X_4; \mathbb{Z}) \cong \mathbb{Z}^{1,4}$ have Lorentzian form $J = \mathrm{diag}(1, -1, -1, -1, -1)$ on basis $(H, E_1, E_2, E_3, E_4)$.
1. *(Positive-Cone Cremona–Blowup Generators)* For each $a \in \{1, 2, 3, 4\}$, let $\beta_a = H + \sum_{i \neq 5-a} E_i$ ($\beta_a^2 = -2$) and define $B_a = s_{\beta_a} \circ \prod_{i \neq 5-a} r_{E_i}$ (composition of a quadratic Cremona $(-2)$-reflection with three $(-1)$-exceptional blowup reflections). Then $B_a \in \mathrm{O}^+(1, 4; \mathbb{Z})$ has $\det(B_a) = 1$, all entries nonnegative integers, exact Perron eigenvalue $\lambda_1(B_a) = 2 + \sqrt{3}$, and exact hyperbolic translation length $\ell_{\mathbb{H}^4}(B_a) = \ln(2 + \sqrt{3}) = 1.316957897\dots$. Moreover, every nonempty word $M = B_{a_{L-1}} \cdots B_{a_0}$ preserves the positive spatial orthant cone $\mathcal{C}_+ = \{\omega \in \mathcal{K}_4^+ : \omega_1, \dots, \omega_4 \ge 0\}$ and its inverse $M^{-1} = J M^T J$ preserves $-\mathcal{C}_+$ ($\omega_1, \dots, \omega_4 \le 0$).
2. *(Universal $2$-Adic Ruler-Word Lorentzian Conjugacy)* Fix any $G_0, G_1 \in \mathrm{O}^+(1, 4; \mathbb{Z})$ (e.g. $G_0 = B_1$, $G_1 = B_2 B_3$). For any odd $q \ge 3$, odd $d \in \mathbb{Z}$, and $k \ge 1$, let $w_k^{(q,d)}(x) = (T_{q,d}^0(x) \bmod 2, \dots, T_{q,d}^{k-1}(x) \bmod 2) \in \{0, 1\}^k$ and $M_k^{(q,d)}(x) = \prod_{t=0}^{k-1} G_{w_k^{(q,d)}(x)_t}$. Then there exists an explicit bijection $\pi_k^{(q,d)} : \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ such that $M_k^{(q,d)}(x) = M_k^{(3,1)}(\pi_k^{(q,d)}(x))$ entry-by-entry for every $x \in \mathbb{Z}/2^k\mathbb{Z}$. Consequently, all trace sums, hyperbolic displacement distributions, and $b_2^+ = 1$ wall-crossing counts are **identically $(q, d)$-invariant**.
3. *(Prime-Affine Schreier Lorentzian-Chamber Rigidity)* For every prime $p \nmid 2 q d$, the twisted Lorentzian transfer operator $T_p^{(q,d)} = \frac{1}{2}(P_0 \otimes G_0 + P_1^{(q,d)} \otimes G_1)$ on $\mathbb{R}^{5p}$ (where $P_0: x \mapsto x/2$ and $P_1^{(q,d)}: x \mapsto (qx+d)/2$ on $\mathbb{F}_p$) satisfies $(P_{\psi_d} \otimes I_5)^{-1} T_p^{(q,d)} (P_{\psi_d} \otimes I_5) = T_p^{(q,1)}$ under the scaling bijection $\psi_d(x) = dx \bmod p$. Thus all trace moments $\mathrm{tr}((T_p^{(q,d)})^m)$ and twisted Fredholm determinants $\det(I_{5p} - z T_p^{(q,d)})$ are **identically $d$-invariant** for $p \nmid d$.

**Proof:**
1. On the 4-dimensional active subspace spanned by $H$ and the three active $E_i$, $s_{\beta_a} = I + \beta_a \beta_a^T J$ and $r = \prod r_{E_i} = \mathrm{diag}(1, -1, -1, -1)$, so $B_a = r + \beta_a (\beta_a^T J r) = \mathrm{diag}(1, -1, -1, -1) + \mathbf{1}\mathbf{1}^T = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 1 \\ 1 & 1 & 0 & 1 \\ 1 & 1 & 1 & 0 \end{pmatrix}$ (plus $1$ on the omitted $E_{5-a}$), whose entries are all nonnegative integers. Since $s_{\beta_a}, r_{E_i} \in \mathrm{O}^+(1, 4; \mathbb{Z})$ each have determinant $-1$ and $B_a$ is a product of four reflections, $B_a \in \mathrm{O}^+(1, 4; \mathbb{Z})$ with $\det(B_a) = (-1)^4 = +1$. On the invariant 2-plane $\mathrm{span}\{H, \sum_{i \neq 5-a} E_i\}$, $B_a$ acts as $\begin{pmatrix} 2 & 3 \\ 1 & 2 \end{pmatrix}$ with eigenvalues $2 \pm \sqrt{3}$; on the orthogonal complement within the active subspace it acts as $-I_2$, and on $E_{5-a}$ as $+1$, so $\lambda_1(B_a) = 2 + \sqrt{3}$. Conjugating by $R_{\mathrm{all}} = \mathrm{diag}(1, -1, -1, -1, -1)$ yields $R_{\mathrm{all}} B_a^{-1} R_{\mathrm{all}} = B_a$, proving that $M^{-1}$ preserves $-\mathcal{C}_+$.
2. By the Lagarias–Bernstein theorem, for every odd $q, d$ and every $k \ge 1$, the map $x \bmod 2^k \mapsto w_k^{(q,d)}(x) \in \{0, 1\}^k$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$ (proved by induction on $k$: the $k$-th bit of $x + 2^{k-1}$ flips the parity of $T_{q,d}^{k-1}(x)$ because $q$ is odd). Setting $\pi_k^{(q,d)} = (w_k^{(3,1)})^{-1} \circ w_k^{(q,d)}$ gives $w_k^{(q,d)}(x) = w_k^{(3,1)}(\pi_k^{(q,d)}(x))$ and hence $M_k^{(q,d)}(x) = M_k^{(3,1)}(\pi_k^{(q,d)}(x))$ identically.
3. For $p \nmid 2qd$, $\psi_d(x) = dx \bmod p$ is a bijection on $\mathbb{F}_p$ satisfying $\psi_d(x/2) = \psi_d(x)/2$ and $\psi_d((qx+1)/2) = (q\psi_d(x) + d)/2$ modulo $p$. Hence $P_{\psi_d}^{-1} P_0 P_{\psi_d} = P_0$ and $P_{\psi_d}^{-1} P_1^{(q,d)} P_{\psi_d} = P_1^{(q,1)}$, conjugating $T_p^{(q,d)}$ directly to $T_p^{(q,1)}$ by $P_{\psi_d} \otimes I_5$. $\square$

---

### Theorem `[P2]`: Exact Four-Regime Bulk MSB-Carry Lorentzian Cremona Backtracking & $b_2^+ = 1$ Chamber-Lock Theorem

**Statement `[P]`:** Consider an odd trajectory $x_{j+1} = (q x_j + d)/2^{v_j}$ in the high-altitude regime $x_j \ge 2^{400}$ with normalized MSB carries $c_j = 1 + (\lfloor \log_2(qx_j + d) \rfloor - \lfloor \log_2 x_j \rfloor - \lfloor \log_2 q \rfloor) \in \{1, 2\}$ over an even window $W = 64$. Drive the Lorentzian period point $\omega_0 = \frac{1}{\sqrt{70}}(10, 4, 3, 2, 1) \in \mathbb{H}^4 \subset \mathcal{K}_4^+$ by $L_1 = s_{\alpha_0}$ ($\alpha_0 = H - E_1 - E_2 - E_3$, involution $L_1^2 = I$) when $c_j = 1$ and $L_2 = B_2$ (hyperbolic boost) when $c_j = 2$. Up to a boundary phase set of measure $O(W \cdot 2^{-400})$:
1. **Carry-free $\mathbb{F}_2[t]$ ($c_j \equiv 1$):** Every window locks identically onto four exact closed-form constants:
   - Hyperbolic displacement `B1` $= \frac{1}{W} d_{\mathbb{H}^4}(\omega_0, L_1^W \omega_0) = 0$ (since $L_1^{64} = I$);
   - $(-2)$-wall crossing density `B2` $= \frac{1}{10}$ across the 10 canonical $(-2)$-walls of $X_4$;
   - Kronheimer–Mrowka adjunction genus `B3` $= g_{\mathrm{KM}}(3H - E_1 - E_2 - E_3 - E_4) = 6$;
   - $L_1^2$-backtracking rate `B4` $= 1$, with realized chamber graph $\det(I - z A_{\mathrm{ch}}) = 1 - z$.
2. **Collatz `3x + d` ($\alpha_3 = \log_2 3 - 1 \in (1/2, 2/3)$):** For **every** window of length $W \ge 14$ and **every** odd $d$, both `11` and `222` are forbidden. Hence **`0` $L_1^2$-reflection backtracks ever occur** (`B4` $= 0$ identically), the carry word decomposes into Sturmian hyperbolic blocks $\{L_2 L_1, L_2^2 L_1\}$, and the realized 3-word chamber graph locks deterministically onto the plastic-constant polynomial $\det(I - z A_{\mathrm{ch}}) = 1 - z^2 - z^3$, completely independent of $d$.
3. **Higher-base `5x + 1` ($\alpha_5 < 1/3$) and `7x + 1` ($\alpha_7 > 2/3$):** Every window of length $W = 64$ locks deterministically onto the supergolden chamber graph $\det(I - z A_{\mathrm{ch}}) = 1 - z - z^3$; `5x + 1` exhibits dense `11` reflection cancellations (`B4` $\approx 1 - 2\alpha_5 = 0.35614$) suppressing `B1`, whereas `7x + 1` has zero `11` cancellations (`B4` $= 0$) and dense `222` hyperbolic boosts elevating `B1`.
4. **Rate-matched `IID-Carry(a3)`:** Despite matching the exact carry mean $\alpha_3$, independent draws trigger $L_1^2$-reflection cancellations at rate $(1 - \alpha_3)^2 = 0.17226$ and realize the full 2-shift $1 - 2z$ in $> 95\%$ of windows, breaking the Sturmian chamber lock completely.

**Proof:** Writing $\theta_j = \{\log_2 x_j\}$, for $x_j \ge 2^{400}$ we have $\theta_{j+1} = (\theta_j + \alpha_q) \bmod 1 + O(2^{-400})$ with $c_j = 1 \iff \theta_j \in [0, 1 - \alpha_q)$ and $c_j = 2 \iff \theta_j \in [1 - \alpha_q, 1)$.
- For $\mathbb{F}_2[t]$, $\deg((t+1)f + 1) = \deg f + 1$ forces $c_j \equiv 1$, so $L_1^{64} = (s_{\alpha_0}^2)^{32} = I$ gives `B1` $= 0$ and `B4` $= 1$. Evaluating $\omega_0 = (10, 4, 3, 2, 1)/\sqrt{70}$ gives $\omega_0 \cdot \alpha_0 = 1/\sqrt{70} > 0$ and $s_{\alpha_0}(\omega_0) = (11, 5, 4, 3, 1)/\sqrt{70}$; directly checking all 10 canonical $(-2)$-walls shows that ONLY $\alpha_0^\perp$ changes sign between $\omega_0$ and $s_{\alpha_0}(\omega_0)$ (yielding `B2` $= 1/10$), while $\Sigma = 3H - \sum_{i=1}^4 E_i$ has $\Sigma^2 = 5$, $K_4 \cdot \Sigma = -5$, giving $g_{\mathrm{KM}} = 1 + (5 + 5)/2 = 6$.
- For `3x + d`, $\alpha_3 \in (1/2, 2/3)$ forces $1 - 2\alpha_3 < 0$ (forbidding `11`, hence `B4` $= 0$) and $3 - 3\alpha_3 > 1$ (forbidding `222`). The four legal 3-words `{121, 122, 212, 221}` have minimum interval width $2\alpha_3 - 1 = 0.169925$. By Steinhaus's Three-Distance Theorem at convergent $7/12$ of $\alpha_3$, the first 12 iterates leave maximum circle gap $|7\alpha_3 - 4| = 0.094738 < 0.169925$, hitting all 4 intervals for any $W \ge 14$ and locking $A_{\mathrm{ch}}$ onto $\det(I - z A_{\mathrm{ch}}) = 1 - z^2 - z^3$, independent of $d$ up to $O(W \cdot 2^{-400})$.
- For `5x + 1` ($\alpha_5 < 1/3$) and `7x + 1` ($\alpha_7 > 2/3$), forbidding `{22, 212}` (or `{11, 121}`) yields the 4-word Sturmian graph with $\det(I - z A_{\mathrm{ch}}) = 1 - z - z^3$; the frequency of `11` for `5x + 1` is the measure of $[0, 1 - 2\alpha_5) = 1 - 2\alpha_5 = 0.35614$.
- For `IID-Carry(a3)`, consecutive `11` pairs occur independently with probability $(1 - \alpha_3)^2 = 0.17226$, and all 8 length-3 words appear with probability $1 - O((1 - p_{\min})^{W-2}) > 0.95$. $\square$

---

### Theorem `[P3]`: Exact Cyclic-Shift Invariance of the 8 Seiberg–Witten / Donaldson / Lorentzian Observables & Emptiness of `3x - d StratA`

**Statement `[P]`:**
1. *(Emptiness of `3x - d StratA`)* For $q = 3$ and odd $d < 0$, no positive odd cycle satisfies $x_{\min} < |d|$.
2. *(Exact Cyclic-Rotation Invariance)* For any valuation cycle $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ and any cyclic shift $R_s \mathbf{v}$ ($s \in \mathbb{Z}/L\mathbb{Z}$), all eight observables `O1..O8` — Cremona hyperbolic translation length $\ell_{\mathbb{H}^4}$ (`O1`), periodic geodesic $\mathrm{SO}(3)$ wall-crossing squared-sine energy (`O2`), cyclic 4-window Kronheimer–Mrowka adjunction genus (`O3`), Donaldson–Witten blowup free energy (`O4`), Witten–Donaldson blowup-kernel NVG Perron energy (`O5`) and monopole spectral gap (`O6`), Lorentzian $\mathbb{H}^2$ valuation polygon perimeter (`O7`), and periodic geodesic Weyl $(-2)$-wall crossing rate (`O8`) — are **identically invariant** under $R_s$.
3. *(Exact Scale-Invariance & Positive-Cone Uniqueness of the Periodic Geodesic)* Because every generator $B_a \in \mathrm{O}^+(1,4;\mathbb{Z})$ ($a \in \{1..4\}$) is nonnegative with $\lambda_1(B_a) = 2 + \sqrt{3} > 1$, the cyclic product $M_{\mathrm{Crem}}(\mathbf{v}) = \prod_{j=0}^{L-1} B_{\min(v_j, 4)}$ admits a unique attracting null ray $[u_+^{(j)}] \in \partial \mathcal{K}_4^+ \cap \mathcal{C}_+$ and a unique repelling null ray $[u_-^{(j)}] \in \partial \mathcal{K}_4^+ \cap (-\mathcal{C}_+)$ at every cyclic index $j \in \mathbb{Z}/L\mathbb{Z}$, and the wall-crossing invariant $\kappa(\gamma_j, \xi) = \frac{2(u_+^{(j)} \cdot \xi)(u_-^{(j)} \cdot \xi)}{(u_+^{(j)} \cdot u_-^{(j)})(-\xi^2)}$ is identically invariant under independent positive rescalings $u_\pm^{(j)} \mapsto c_\pm u_\pm^{(j)}$ and equals $-\sin^2 \theta(\gamma_j, W_\xi)$ whenever the geodesic axis $\gamma_j$ intersects $W_\xi$.

**Proof:**
1. If $x_0 = x_{\min} < |d|$ for $q = 3, d < 0$, then either $3x_0 + d \le 0$ (exiting $\mathbb{Z}_{>0}$) or $0 < 3x_0 - |d| < 2x_0$; since $3x_0 - |d|$ is even, $T_{3,d}(x_0) \le (3x_0 - |d|)/2 < x_0$, contradicting minimality of $x_0$.
2. Under $\mathbf{v} \mapsto R_s \mathbf{v}$, the monodromy conjugates as $M_{\mathrm{Crem}}(R_s \mathbf{v}) = U_s M_{\mathrm{Crem}}(\mathbf{v}) U_s^{-1}$ with $U_s = \prod_{j=0}^{s-1} B_{\min(v_j, 4)}$, preserving $\lambda_1$ (`O1`) and cyclically permuting the $L$ pairs $([u_+^{(j)}], [u_-^{(j)}])$, which leaves the cyclic averages `O2` and `O8` unchanged. Sums over $j \in \mathbb{Z}/L\mathbb{Z}$ of local cyclic window functions (`O3`, `O4`, `O7`) are identically preserved by re-indexing $j \mapsto j + s \pmod L$. Finally, the cyclic NVG adjacency $A_0$ and blowup kernel $W_{\mathrm{DW}}(i, j) = A_0(i, j) e^{-(v_i - v_j)^2/8}\cosh((v_i - v_j)/2)$ conjugate by the cyclic permutation matrix $P_s$, preserving the entire spectrum (`O5`, `O6`).
3. Every $B_a$ has $B_a^2$ strictly positive on its active coordinates and maps $\mathcal{C}_+$ into itself while $B_a^{-1} = R_{\mathrm{all}} B_a R_{\mathrm{all}}$ maps $-\mathcal{C}_+$ into itself; by Lorentzian Perron–Frobenius theory, $M_{\mathrm{Crem}}(\mathbf{v})$ has a unique dominant eigenvalue $\lambda_1 > 1$ with null eigenvector $u_+^{(0)} \in \partial \mathcal{K}_4^+$ (since $(M u_+)^2 = \lambda_1^2 u_+^2 = u_+^2 \implies u_+^2 = 0$), and $M_{\mathrm{Crem}}^{-1}$ has unique dominant null eigenvector $u_-^{(0)} \in \partial \mathcal{K}_4^+$. Scaling $u_\pm \mapsto c_\pm u_\pm$ multiplies both numerator and denominator of $\kappa(\gamma_j, \xi)$ by $c_+ c_-$. When $\gamma_j$ crosses $W_\xi$ at $p \in \mathbb{H}^4$ ($p^2 = 1$, $p \cdot \xi = 0$), writing $u_\pm = p \pm \tau$ with unit tangent $\tau$ ($\tau^2 = -1, p \cdot \tau = 0$) gives $u_+ \cdot u_- = 2$, $(u_+ \cdot \xi)(u_- \cdot \xi) = -(\tau \cdot \xi)^2$, and $\kappa = -(\tau \cdot \xi)^2 / (-\xi^2) = -\sin^2 \theta(\gamma_j, W_\xi)$. $\square$

---

## 3. Exact Computational Evidence (`[C]`)

All results below are exact outputs of `replay.sh` compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` under `ulimit -v 240000` and `timeout 12s` per binary.

| Instrument | Wall Time | Peak RSS | Exit | Errors | Overflows |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `inst1_sw_donaldson` | `0.040 s` | `2.61 MB` | `0` | `0` | `0` |
| `inst2_bulk_sw` | `0.208 s` | `2.12 MB` | `0` | `0` | `0` |
| `inst3_cycle_sw` | `6.186 s` | `3.12 MB` | `0` | `0` | `0` |
| **Total `replay.sh` (incl. build)** | **`8.403 s`** | **`3.12 MB`** | **`0`** | **`0`** | **`0`** |

### 3.1 Instrument 1 (`inst1_sw_donaldson.c`): Exact SW/Donaldson Theorems, Göttsche–Zagier & Rigidity

#### Table 1A — Witten's Conjecture on Elliptic Surfaces $E(n)$ ($n = 1 \dots 4$) & Blowup Series (`0` errors)

| 4-Manifold | $b_2^+$ | $b_2^-$ | $\chi$ | $\sigma$ | $c_1^2$ | Basic Classes $SW(e^F)$ | Witten Prefactor $2^{2+(7\chi+11\sigma)/4}$ | Exact Donaldson Series $D_{E(n)}(h)$ | Deg $\le 12$ Check |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: | :--- | :---: |
| $E(1) = \mathbb{CP}^2 \# 9\overline{\mathbb{CP}}^2$ | `1` | `9` | `12` | `-8` | `0` | Chamber-dependent ($b_2^+ = 1$) | `2` | Wall-crossing chamber series | Exact topology |
| $E(2) = K3$ | `3` | `19` | `24` | `-16` | `0` | `1` class: $SW(0) = 1$ | $2^0 = 1$ | $e^{Q(h)/2}$ | `0` errs |
| $E(3)$ | `5` | `29` | `36` | `-24` | `0` | `2` classes: $t - t^{-1}$ | $2^{-1}$ | $e^{Q(h)/2}\sinh(F \cdot h)$ | `0` errs |
| $E(4)$ | `7` | `39` | `48` | `-32` | `0` | `3` classes: $t^2 - 2 + t^{-2}$ | $2^{-2}$ | $e^{Q(h)/2}\sinh^2(F \cdot h)$ | `0` errs |

- **$E_8$ Intersection Lattice:** $\det(E_8) = 1$, all `8/8` Sylvester leading principal minors positive (`2, 3, 4, 5, 6, 7, 8, 1`), Rohlin check $\sigma(K3) = -16 \equiv 0 \pmod{16}$ (`0` errors).
- **Exact Simple-Type Blowup Series ($E(n) \# \overline{\mathbb{CP}}^2$):** Even blowup $e^{-y^2/2}\cosh(y)$ gives `B_0 = 1, B_2 = 0, B_4 = -2, B_6 = 16, B_8 = -132, B_10 = 1216`; odd blowup $e^{-y^2/2}\sinh(y)$ gives `S_1 = 1, S_3 = -2, S_5 = 6, S_7 = -20, S_9 = 28` (`0` errors).
- **Kronheimer–Mrowka Adjunction & Thom Conjecture:** `12/12` exact on $\mathbb{CP}^2$ ($d = 1..12$), `48/48` exact section-fiber classes on $E(2..4)$, and `36/36` exact quadratic Cremona $s_{\alpha_0}$-invariance checks on $X_3..X_8$ (`0` errors).

#### Table 1B — Exact $b_2^+ = 1$ $\mathrm{Spin}^c$ Lattice & Göttsche–Zagier Modular Wall-Crossing (`0` errors)

- **$\mathrm{Spin}^c$ Characteristic Lattice ($X_k = \mathbb{CP}^2 \# k\overline{\mathbb{CP}}^2$, $k = 1..8$ plus $k = 10$):** Verified $c^2 \equiv 1 - k \pmod 8$ and $d(c) \in 2\mathbb{Z}$ with `0` errors across all enumerated characteristic vectors; verified explicit Lorentzian chamber separation ($c \cdot \omega_1 < 0 < c \cdot \omega_2$ with $\omega_i \in \mathcal{K}_k^+$) on every interior wall (`12, 40, 144, 512, 64, 128, 256` walls for $k = 2..8$), plus the unperturbed $d(c) = 0$ Seiberg–Witten wall $c = K_{10} = 3H - \sum_{i=1}^{10} E_i$ ($c^2 = -1$) on $X_{10}$.
- **Jacobi / Dedekind / Fintushel–Stern Modular $q$-Series:** Verified $\theta_3^4 - \theta_4^4 = \theta_2^4$, $\theta_3 \theta_4 = \theta_4(2\tau)^2$, $\eta^3 = \frac{1}{2}\theta_2 \theta_3 \theta_4$, and $B_2(u) = 0$, $B_4(u) = -2$, $B_6(u) = 8u$ identically as exact 128-bit rational $q$-series (`0` errors).
- **Exact $\mathrm{SO}(3)$ ($w_2 = H$) Donaldson Invariants of $\mathbb{CP}^2$ via Göttsche–Zagier Wall-Crossing on $\mathbb{F}_1$ ($\sigma = 0$) & $X_2$ ($\sigma = -1$):**

| Degree $d$ | Exact $\mathbb{CP}^2$ Invariants ($w_2 = H$) | Blowup Vanishing & Identities Verified (`0` errors) |
| :---: | :--- | :--- |
| `0` | $D(1) = 1$ | $X_2$: $D(1) = 1$ |
| `4` | $D(H^4) = 3/16$, $D(H^2 p) = 5/16$, $D(p^2) = 19/16$ | $\mathbb{F}_1$ & $X_2$: $D(E^2 H^2) = D(E^2 p) = 0$, $D(E^4) = -2$ |
| `8` | $D(H^8) = 29/32$, $D(H^6 p) = 19/32$, $D(H^4 p^2) = 17/32$, $D(H^2 p^3) = 23/32$, $D(p^4) = 85/32$ | $\mathbb{F}_1$: $D(E^2 H^6) = D(E^2 H^4 p) = D(E^2 p^3) = 0$; $D(E^4 H^4) = -3/8$, $D(E^4 H^2 p) = -5/8$, $D(E^4 p^2) = -19/8$; $D(E^6 H^2) = 5/2$, $D(E^6 p) = 19/2$ |

#### Table 1C — `[P1b]` $2$-Adic Ruler-Word Lorentzian Monodromy & Prime-Affine Schreier Rigidity (`0` errors)

- **$2$-Adic Ruler-Word Lorentzian Monodromy (`k = 3..7`, `5` maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):** Exact entry-by-entry conjugation across **`992` integer $\mathrm{O}^+(1,4;\mathbb{Z})$ matrices** (`0` errors, `max_disp_diff = 9.09e-13`), with identical $\sum_x \mathrm{tr}(M_k) = (2809,\, 39705,\, 559963,\, 7902989,\, 111536767)$, identical $\bar{d}_{\mathbb{H}^4} = (5.569425,\, 7.385598,\, 9.202001,\, 11.018419,\, 12.834843)$, and identical wall-crossing counts `(8, 16, 32, 64, 128)`.
- **Prime-Affine Schreier Lorentzian-Chamber Rigidity (`10` primes $p \in [11, 43]$, $z = 0.04$):** Exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`) with **`0` exact trace/cycle errors** and `max_det_diff = 3.11e-15`, alongside **`10/10` separation** from `5x+1`, `7x+1`, and Abelian `3x+p`.

---

### 3.2 Instrument 2 (`inst2_bulk_sw.c`): 512-Bit Bulk Lorentzian Period-Point Dynamics & Sturmian Lock

#### Table 2A — Channel A (Valuation Cremona–Blowup Dynamics, `N_win = 2,000`, `0` overflows)

| Ensemble | `A1` Cremona Boost $d_{\mathbb{H}^4}$ `[Z]` | `A2` $(-2)$-Refl $d_{\mathbb{H}^4}$ `[Z]` | `A3` Weyl Wall-Cross `[Z]` | `A4` DW Blowup $V$ `[Z]` |
| :--- | :---: | :---: | :---: | :---: |
| `3x+1` | `1.22826 [+0.00]` | `0.17126 [+0.00]` | `0.72796 [+0.00]` | `0.16874 [+0.00]` |
| `3x-1` | `1.22840 [+0.55]` | `0.16930 [-0.83]` | `0.72699 [-1.13]` | `0.16521 [-1.00]` |
| `3x+5` | `1.22846 [+0.80]` | `0.16927 [-0.85]` | `0.72697 [-1.14]` | `0.16444 [-1.21]` |
| `3x-5` | `1.22829 [+0.10]` | `0.17269 [+0.62]` | `0.72742 [-0.63]` | `0.16589 [-0.80]` |
| `3x+7` | `1.22797 [-1.20]` | `0.17230 [+0.44]` | `0.72881 [+0.98]` | `0.16638 [-0.66]` |
| `3x+11` | `1.22828 [+0.07]` | `0.17240 [+0.49]` | `0.72762 [-0.40]` | `0.16440 [-1.22]` |
| `5x+1` | `1.22807 [-0.80]` | `0.17087 [-0.17]` | `0.72854 [+0.66]` | `0.16711 [-0.45]` |
| `7x+1` | `1.22838 [+0.48]` | `0.17142 [+0.07]` | `0.72732 [-0.75]` | `0.16237 [-1.82]` |
| `F_2[t]` | `1.22849 [+0.95]` | `0.17021 [-0.44]` | `0.72658 [-1.60]` | `0.16738 [-0.37]` |
| `SyncVM3(0.25)` | `1.24655 [+71.03]` | `0.11144 [-28.50]` | `0.66861 [-69.46]` | `0.12327 [-13.63]` |
| `Geom(1/2)` | `1.22823 [-0.11]` | `0.16699 [-1.81]` | `0.72835 [+0.44]` | `0.16286 [-1.65]` |
| `IID-Carry(a3)` | `1.22820 [-0.24]` | `0.17231 [+0.46]` | `0.72808 [+0.13]` | `0.16440 [-1.22]` |

**Channel A Bulk $d$-Blindness:** `max |Z|` across all 5 non-`3x+1` `3x+d` maps $= \mathbf{1.224}$.

#### Table 2B — Channel B (MSB-Carry $b_2^+ = 1$ Wall-Crossing, Sturmian Lock & Adjunction Genus, `[P2]`)

| Ensemble | `B1` Carry $d_{\mathbb{H}^4}$ `[Z]` | `B2` $(-2)$ Wall-Cross `[Z]` | `B3` KM AdjGenus `[Z]` | `B4` $L_1^2$ Back `[Z]` | `1-z^2-z^3` | `1-z` | `1-z-z^3` | `1-2z` | `0`-Back |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.71149 [+0.00]` | `0.39323 [+0.00]` | `6.31989 [+0.00]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `3x-1` | `0.71101 [-1.66]` | `0.39327 [+0.18]` | `6.32034 [+0.71]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `3x+5` | `0.71136 [-0.47]` | `0.39317 [-0.29]` | `6.31992 [+0.05]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `3x-5` | `0.71113 [-1.25]` | `0.39322 [-0.06]` | `6.32011 [+0.35]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `3x+7` | `0.71113 [-1.25]` | `0.39299 [-1.06]` | `6.32028 [+0.60]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `3x+11` | `0.71125 [-0.85]` | `0.39329 [+0.25]` | `6.32013 [+0.38]` | `0.00000 [+0.0]` | **`2000`** | `0` | `0` | `0` | **`2000`** |
| `5x+1` | `0.42073 [-943.90]` | `0.31548 [-246.49]` | `4.86336 [-1960.51]` | `0.35600 [+2027.1]` | `0` | `0` | **`2000`** | `0` | `0` |
| `7x+1` | `1.03195 [+1129.44]` | `0.27437 [-578.52]` | `5.91725 [-403.77]` | `0.00000 [+0.0]` | `0` | `0` | **`2000`** | `0` | `2000` |
| `F_2[t]` | **`0.00000 [-3455.11]`** | **`0.10000 [-1838.48]`** | **`6.00000 [-694.50]`** | **`1.00000`** | `0` | **`2000`** | `0` | `0` | `0` |
| `SyncVM3(0.25)` | `0.75386 [+18.10]` | `0.31853 [-93.75]` | `6.20918 [-14.54]` | `0.23316 [+135.3]` | `0` | `0` | `0` | `1885` | `0` |
| `Geom(1/2)` | `0.63593 [-42.11]` | `0.34821 [-59.47]` | `5.82554 [-94.62]` | `0.24844 [+159.1]` | `0` | `0` | `0` | `1980` | `0` |
| `IID-Carry(a3)` | `0.74582 [+18.92]` | `0.33761 [-81.33]` | `6.04648 [-46.24]` | `0.17210 [+128.9]` | `0` | `0` | `0` | `1907` | `0` |

**Channel B Bulk $d$-Blindness:** `max |Z|` across all 5 non-`3x+1` `3x+d` maps $= \mathbf{1.663}$, while **`12,000 / 12,000` (`100.00%`)** of `3x+d` windows exhibit zero $L_1^2$ backtracks and lock onto $\det(I - z A_{\mathrm{ch}}) = 1 - z^2 - z^3$.

---

### 3.3 Instrument 3 (`inst3_cycle_sw.c`): Complete `413`-Cycle Primitive SW/Donaldson Atlas

#### Self-Audits & Sorted-Multiset Positive Control (`0` errors)
- **Canonical Primitive Census:** `413` cycles ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = \gcd(x_{\min}, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), `max_L = 167`, `max_S = 393`, `0` cycles in `3x-d StratA`, `11` non-empty disjoint strata, `120` cycles in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Periodic Geodesic Eigen-Equation & Nullness (`413` cycles):** `max_res = 6.66e-16`, `errs = 0`.
- **Sparse Lanczos vs Dense Householder+QL (`O5, O6`, `413` cycles):** `max_err = 1.61e-15`, `errs = 0`.
- **Exact Cyclic-Rotation Invariance (`6,017` shifts $\times$ `8` obs = `48,136` checks):** `max_err = 3.28e-15`, **`shift_errs = 0 / 6,017`**.
- **Arrangement Sensitivity & Sorted-Multiset Positive Control (vs $\mathcal{P}(\mathbf{v})$):** **`8/8` sensitive**, `O1 = +78.12σ`, `O2 = +86.37σ`, `O3 = +19.64σ`, `O4 = -28.76σ`, `O5 = +29.92σ`, `O6 = +19.02σ`, `O7 = -66.16σ`, `O8 = -80.11σ` (**`min |Z_pos| = 19.02σ`, `max |Z_pos| = 86.37σ`**). Note: `zero_sd_P = 56` reflects exactly the `7` primitive cycles whose valuation multiset has $L - 1$ identical entries and $1$ distinct entry (where every permutation is a cyclic shift, so all `8` cyclic-invariant observables have exact variance `0` by `[P3]`, $7 \times 8 = 56$); Stouffer denominators normalize strictly over non-degenerate cycles.

#### Table 3A — Null 1: Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (`11` Disjoint Strata $\times$ `8` Obs = `88` cells; Stouffer $Z$)

| Disjoint Stratum (`n`) | `O1(ellH4)` | `O2(SO3Sin)` | `O3(KMAdj)` | `O4(DWBlow)` | `O5(lnRhoW)` | `O6(WDGap)` | `O7(H2Perim)` | `O8(WeylCr)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+0.47` | `+0.02` | `+0.19` | `-0.07` | `+1.36` | `+1.69` | `-0.07` | `-0.34` |
| `3x+d (d>0) StratB` (`41`) | `+0.21` | `+0.27` | `+1.56` | `+0.90` | `-0.64` | `-1.19` | `+0.16` | `-0.26` |
| `3x-d (d<0) StratB` (`79`) | `-0.96` | `-0.83` | `-0.03` | `+0.08` | `-0.16` | `+1.16` | `+0.92` | `+0.97` |
| `5x+d (d>0) StratA` (`34`) | `-0.85` | `-0.93` | `+0.58` | `-0.15` | `+0.76` | `+0.62` | `-0.23` | `+0.98` |
| `5x+d (d>0) StratB` (`74`) | `+1.20` | `+2.07` | `+0.73` | `-0.06` | `+0.67` | `+1.11` | `-0.79` | `-1.42` |
| `5x-d (d<0) StratA` (`10`) | `-1.00` | `-1.17` | `+0.13` | `-0.03` | `-0.68` | `-0.07` | `+1.31` | `+1.04` |
| `5x-d (d<0) StratB` (`21`) | `+0.04` | `+0.73` | `-1.63` | `-1.64` | `+2.05` | `+1.46` | `-1.42` | `-0.16` |
| `7x+d (d>0) StratA` (`10`) | `-1.22` | `-1.25` | `+0.17` | `+0.58` | `-0.89` | `-1.68` | `+0.65` | `+1.30` |
| `7x+d (d>0) StratB` (`6`) | `+1.23` | `+1.58` | `-1.36` | `-1.85` | `+1.92` | `+1.06` | `-1.22` | `-1.42` |
| `7x-d (d<0) StratA` (`4`) | `+1.32` | `+0.95` | `-0.37` | `-1.63` | `+0.27` | `-0.02` | `-1.28` | `-1.32` |
| `7x-d (d<0) StratB` (`42`) | `+2.89` | `+3.14` | `-0.50` | `-0.77` | `+1.72` | `+1.66` | `-0.64` | `-2.96` |
| **Pooled `3x±d ALL StratB` (`120`)** | **`-0.66`** | **`-0.52`** | **`+0.89`** | **`+0.59`** | **`-0.51`** | **`+0.25`** | **`+0.83`** | **`+0.63`** |

#### Table 3B — Null 2: Exact Fixed-Sum Composition Null $\mathcal{G}(L, S)$ (`11` Disjoint Strata $\times$ `8` Obs = `88` cells; Stouffer $Z$)

| Disjoint Stratum (`n`) | `O1(ellH4)` | `O2(SO3Sin)` | `O3(KMAdj)` | `O4(DWBlow)` | `O5(lnRhoW)` | `O6(WDGap)` | `O7(H2Perim)` | `O8(WeylCr)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+0.05` | `-0.46` | `-0.14` | `+1.47` | `+0.43` | `+1.47` | `-0.25` | `+0.11` |
| `3x+d (d>0) StratB` (`41`) | `+0.55` | `+0.84` | `+2.19` | `+3.12` | `-1.04` | `-1.26` | `+0.25` | `-0.66` |
| `3x-d (d<0) StratB` (`79`) | `-0.80` | `-0.49` | `-0.08` | `-0.21` | `-0.72` | `+0.30` | `+0.58` | `+0.73` |
| `5x+d (d>0) StratA` (`34`) | `-0.96` | `-0.99` | `+0.29` | `+1.75` | `-0.23` | `-0.04` | `+0.64` | `+1.09` |
| `5x+d (d>0) StratB` (`74`) | `+0.72` | `+1.16` | `-0.28` | `-1.23` | `+1.01` | `+1.24` | `-0.88` | `-0.79` |
| `5x-d (d<0) StratA` (`10`) | `+0.04` | `+0.83` | `+2.45` | `+1.44` | `-1.34` | `+0.19` | `+1.11` | `-0.27` |
| `5x-d (d<0) StratB` (`21`) | `+0.06` | `+0.76` | `-1.43` | `-0.19` | `+1.37` | `+0.98` | `-1.55` | `-0.19` |
| `7x+d (d>0) StratA` (`10`) | `-1.13` | `-0.71` | `+0.03` | `-0.03` | `-0.69` | `-1.24` | `+0.96` | `+0.98` |
| `7x+d (d>0) StratB` (`6`) | `+0.33` | `+0.39` | `-1.33` | `-0.82` | `+1.31` | `+0.83` | `-1.05` | `-0.37` |
| `7x-d (d<0) StratA` (`4`) | `+0.86` | `+0.44` | `-0.24` | `-0.70` | `+0.03` | `-0.02` | `-0.78` | `-0.84` |
| `7x-d (d<0) StratB` (`42`) | `+1.81` | `+1.50` | `-0.50` | `-1.99` | `+2.49` | `+2.07` | `-1.61` | `-1.68` |
| **Pooled `3x±d ALL StratB` (`120`)** | **`-0.33`** | **`+0.09`** | **`+1.22`** | **`+1.66`** | **`-1.19`** | **`-0.49`** | **`+0.62`** | **`+0.21`** |

**176-Cell Matrix Diagnostics:** Across all `176` disjoint stratum–observable–null cells, **`0 / 176` exceed `3.574`** and **`0 / 176` exceed `4.026`** (two-sided Bonferroni $\alpha = 0.01$ for 176 tests), with **`max |Z_176| = 3.143`** (`7x-d (d<0) StratB`, `O2(SO3Sin)`, $\mathcal{P}(\mathbf{v})$) and second largest `3.12` (`3x+d (d>0) StratB`, `O4(DWBlow)`, $\mathcal{G}(L, S)$ — completely consistent with the expected maximum of 176 standard normal draws $\approx \sqrt{2 \ln 176} \approx 3.22$, and cancelling to `+1.66` upon pooling with `3x-d (d<0) StratB`). Across pooled `3x±d ALL StratB` (`120` cycles), **`0 / 16` exceed threshold** (**`max |Z| = 1.662`**).

---

## 4. Epistemic Audit & Structural Interpretation

1. **`[P]` Exact Algebraic Separation of Base $q$ and Carries vs Total $d$-Blindness:** Seiberg–Witten, Donaldson, and Lorentzian $\mathrm{O}^+(1,4;\mathbb{Z})$ Cremona–blowup invariants cleanly separate carry-bearing arithmetic from carry-free $\mathbb{F}_2[t]$ (where $L_1^{64} = I$ forces exact hyperbolic collapse `B1 = 0`, `B2 = 1/10`, `B3 = 6`), cleanly separate multiplicative base $q = 3$ from $q \in \{5, 7\}$ (zero $L_1^2$-backtracking plastic chamber lock $1 - z^2 - z^3$ vs supergolden $1 - z - z^3$), and cleanly separate deterministic Sturmian carry dynamics from rate-matched IID carries (`B4 = +128.9σ`, `B2 = -81.33σ`). Yet **every local and bulk 4-manifold gauge-theoretic observable is structurally blind to the additive parameter $d$**: identically on $\mathbb{Z}_2$ (`[P1b]`), identically on $\mathbb{F}_p$ for $p \nmid 2qd$ (`[P1b]`), and up to $O(W \cdot 2^{-400})$ in 512-bit bulk dynamics (`[P2]`).
2. **`[R]` Elimination Filter Test `504` Verdict:** On all `413` real primitive cycles across all `11` non-empty disjoint strata, none of the eight exact cyclic-rotation-invariant Seiberg–Witten, Donaldson, adjunction, or Lorentzian-Cremona observables detects any statistically significant departure from uniform permutation $\mathcal{P}(\mathbf{v})$ or fixed-sum composition $\mathcal{G}(L, S)$ nulls (`0 / 176` hits above `3.574`, `max |Z_176| = 3.143`, `0 / 16` pooled `3x±d StratB` hits, `max |Z| = 1.662`), despite overwhelming sorted-multiset positive-control power (`19.02σ` to `86.37σ`). Continent `C475` is therefore **closed and refuted `[R]`** as a Collatz cycle-elimination obstruction.
3. **`[H]` Open Structural Observation:** The four nonnegative Cremona–blowup generators $B_a = s_{\beta_a} \circ \prod_{i \neq 5-a} r_{E_i} \in \mathrm{O}^+(1, 4; \mathbb{Z})$ on $H^2(\mathbb{CP}^2 \# 4\overline{\mathbb{CP}}^2; \mathbb{Z})$ form a canonical positive-cone hyperbolic semigroup whose dual backtracking reflection $s_{\alpha_0}$ turns Sturmian `11`-avoidance directly into zero-backtracking hyperbolic geodesic expansion — a crisp geometric bridge between $b_2^+ = 1$ Cremona dynamics and Sturmian carry arithmetic, though strictly a base-$q$ phenomenon independent of $d$ and integer cycle existence.

---

## Part II: Continent `C476` (Test `505`) — Hitchin Integrable Systems, Higgs Bundles & Geometric Langlands Opers

# Wave 202B-B (`C476`, Elimination Filter Test `505`): Hitchin Integrable Systems, Higgs Bundles $(E,\Phi)$, Spectral Curves, Non-Abelian Hodge ($P=W$ / $\mathrm{SL}_2(\mathbb{C})$ Character Varieties) & Geometric Langlands Opers on Generalized Collatz Maps $T_{q,d}$

## Executive Summary & Verdict

- **Candidate:** `C476` (Elimination Filter Test `505`) — strictly virgin (`[0-HIT]` prior coverage) test of Hitchin integrable systems, Higgs bundles $(E,\Phi)$, Hitchin spectral curves, Non-Abelian Hodge theory ($P=W$ / $\mathrm{SL}_2(\mathbb{C})$ character varieties of $\Sigma_{0,4}$ and $\Sigma_{1,1}$), and Geometric Langlands $\mathrm{SL}_2$-opers applied to the accelerated generalized Collatz map
  $$T_{q,d}(x) = \frac{qx + d}{2^{v_2(qx+d)}} \qquad (q \in \{3, 5, 7\},\; d \text{ odd},\; \gcd(q,d)=1).$$
- **Final Verdict:** **`[R]` — REFUTED / ELIMINATED as a Collatz cycle-obstruction or $d$-distinguishing mechanism.**
  Every Hitchin, Higgs-bundle, spectral-curve, $\mathrm{SL}_2(\mathbb{C})$ character-variety, and $\mathrm{SL}_2$-oper observable built from the $2$-adic valuation dynamics, prime-affine Schreier quotients, high-altitude bulk trajectories, or primitive cycle valuation words either:
  1. collapses identically by **exact algebraic conjugacy** (`[P1a]`, `[P1b]`),
  2. separates $q$ and carry-free/stochastic controls at $> 100\sigma$ via the **Sturmian irrational rotation $\beta_q = \{\log_2 q\}$** while remaining **strictly $d$-blind** at $O(|d|/x)$ (`[P2]`), or
  3. exhibits **`0 / 176` Bonferroni-significant cells** across the complete canonical `413`-cycle primitive atlas (`max|Z| = 2.76` under $\mathcal{P}(\mathbf{v})$ and `max|Z| = 2.74` under $\mathcal{G}(L,S)$, well below both `3.574` and the exact two-sided $m=176$ $\alpha=0.01$ cutoff `4.026`), despite **`8/8` arrangement sensitivity** on the sorted-multiset positive control (`|Z| \in [7.8, 61.5]`) and **`0 / 6,017` cyclic-shift errors** (`[P3]`).
- **Replay Verification `[C]`:** All three standalone strict-C11 instruments (`inst1_hitchin_higgs.c`, `inst2_bulk_hitchin.c`, `inst3_cycle_hitchin.c`) compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, and complete end-to-end in **`5.599s`** total wall time with **`0` errors** across every mathematical identity, self-audit, invariance test, and theorem check.

---

## 1. Exact Integrable-System, Character-Variety & Oper Foundations (Instrument 1)

Before probing Collatz dynamics, Instrument 1 (`inst1_hitchin_higgs.c`) verifies the exact mathematical machinery of Hitchin systems, Non-Abelian Hodge character varieties, and $\mathrm{SL}_2$-opers to machine precision `[C]`.

### 1.1 Exact $\mathrm{SL}_2$ Gaudin–Hitchin Integrable System on $\mathbb{P}^1 \setminus \{z_1,\dots,z_N\}$ ($N = 4,5,6$)

For distinct punctures $z_1, \dots, z_N \in \mathbb{C}$ and traceless residues $A_1, \dots, A_N \in \mathfrak{sl}_2(\mathbb{C})$ satisfying the Fuchsian condition $\sum_{i=1}^N A_i = 0$, the meromorphic Higgs field (Lax matrix) is
$$\Phi(z) = \sum_{i=1}^N \frac{A_i}{z - z_i} \in \mathfrak{sl}_2(\mathbb{C}).$$
Its Hitchin spectral curve $\Sigma_\Phi \subset T^*(\mathbb{P}^1 \setminus \{z_1,\dots,z_N\})$ has the exact partial-fraction form `[P]`:
$$\det(\eta I - \Phi(z)) = \eta^2 - \frac{1}{2}\mathrm{tr}(\Phi(z)^2) = \eta^2 + \sum_{i=1}^N \frac{\det(A_i)}{(z - z_i)^2} + \sum_{i=1}^N \frac{H_i}{z - z_i} = 0,$$
where $C_i = \frac{1}{2}\mathrm{tr}(A_i^2) = -\det(A_i)$ are the local Casimirs and
$$H_i = \sum_{j \ne i} \frac{\mathrm{tr}(A_i A_j)}{z_j - z_i}$$
are the Gaudin–Hitchin Hamiltonians. Since $\sum_{i=1}^N A_i = 0$ implies $\Phi(z) = O(z^{-2})$ and $\frac{1}{2}\mathrm{tr}(\Phi(z)^2) = O(z^{-4})$ as $z \to \infty$, clearing denominators yields a hyperelliptic spectral curve of genus $g = N - 3$ with $2N - 4$ branch points (`4, 6, 8` branch points for $N = 4, 5, 6$) and three exact global Fuchsian sum rules `[P]`:
$$\sum_{i=1}^N H_i = 0, \qquad \sum_{i=1}^N z_i H_i = \frac{1}{2}\sum_{i=1}^N \mathrm{tr}(A_i^2), \qquad \sum_{i=1}^N z_i^2 H_i = \sum_{i=1}^N z_i \mathrm{tr}(A_i^2).$$
Under the Kirillov–Kostant–Souriau (KKS) Poisson bracket $\{F, G\}_{\mathrm{KKS}} = -\sum_{k=1}^N \mathrm{tr}\!\left(A_k [\nabla_{A_k} F, \nabla_{A_k} G]\right)$, the Hamiltonians Poisson-commute identically ($\{H_i, H_j\} = 0$), and each flow $\dot{A}_k = \{H_i, A_k\}$ obeys the isospectral Lax equation $\dot{\Phi}(z) = [M_i(z), \Phi(z)]$ with $M_i(z) = A_i / (z - z_i)$, preserving all Casimirs $C_k$, all Hamiltonians $H_j$, and all $2N - 4$ spectral-curve branch points.

**Computational verification `[C]` ($N = 4, 5, 6$; RK4 Lax flow to $T = 0.2$ with $\min_N \max_k \|A_k(T)-A_k(0)\|_F = 0.8332$):**

| Audit Quantity ($N = 4, 5, 6$) | Maximum Error | Status |
|---|---|---|
| Spectral curve identity $\|\det(\eta I - \Phi(z)) - (\eta^2 + \sum \frac{\det A_i}{(z-z_i)^2} + \sum \frac{H_i}{z-z_i})\|$ | `1.187e-15` | PASS |
| Global Fuchsian sum rules ($\sum H_i$, $\sum z_i H_i$, $\sum z_i^2 H_i$) | `2.220e-15` | PASS |
| Exact KKS Poisson commutativity $\max_{i<j}|\{H_i, H_j\}|$ | `9.155e-16` | PASS |
| Isospectral Lax-flow Hamiltonian drift $\max_j |H_j(T) - H_j(0)|$ | `1.286e-12` | PASS |
| Isospectral Lax-flow Casimir drift $\max_k |C_k(T) - C_k(0)|$ | `8.181e-13` | PASS |
| Spectral-curve branch-point preservation (Durand–Kerner matching) | `5.147e-13` | PASS |

### 1.2 $\mathrm{SL}_2(\mathbb{C})$ Character Varieties ($\Sigma_{0,4}$, $\Sigma_{1,1}$), Goldman $P=W$ Symplectic Invariance & Fuchsian $\mathrm{SL}_2$-Opers

1. **Four-Punctured Sphere $\Sigma_{0,4}$ (Fricke–Vogt Cubic) `[P]`:** For $M_1, M_2, M_3, M_4 \in \mathrm{SL}_2(\mathbb{C})$ with $M_1 M_2 M_3 M_4 = I$, $a_i = \mathrm{tr}(M_i)$, and $x = \mathrm{tr}(M_1 M_2)$, $y = \mathrm{tr}(M_2 M_3)$, $z = \mathrm{tr}(M_3 M_1)$, the affine Betti character variety $\mathcal{M}_B(\Sigma_{0,4}, \mathrm{SL}_2)$ is the cubic surface
   $$F_\theta(x,y,z) := x^2 + y^2 + z^2 + xyz - \theta_1 x - \theta_2 y - \theta_3 z + \theta_4 = 0,$$
   where $\theta_1 = a_1 a_2 + a_3 a_4$, $\theta_2 = a_2 a_3 + a_1 a_4$, $\theta_3 = a_1 a_3 + a_2 a_4$, and $\theta_4 = \sum_{i=1}^4 a_i^2 + a_1 a_2 a_3 a_4 - 4$. Under the sign-flipped coordinates $(X, Y, Z) = (-x, -y, -z)$ with $\tilde{\theta}_k = -\theta_k$, this takes the equivalent form $X^2 + Y^2 + Z^2 - XYZ - \tilde{\theta}_1 X - \tilde{\theta}_2 Y - \tilde{\theta}_3 Z + \theta_4 = 0$. The pure braid (double Vieta involution) $\sigma_y \circ \sigma_z$ preserves both $F_\theta = 0$ and the Goldman holomorphic symplectic $2$-form $\omega_G = \frac{dx \wedge dy}{\partial_z F_\theta}$.
2. **Once-Punctured Torus $\Sigma_{1,1}$ (Markoff Cubic & $P=W$ Goldman Form) `[P]`:** For any $A, B \in \mathrm{SL}_2(\mathbb{C})$ with $x = \mathrm{tr}(A)$, $y = \mathrm{tr}(B)$, $z = \mathrm{tr}(AB)$, the exact commutator trace satisfies
   $$x^2 + y^2 + z^2 - xyz = 2 + \mathrm{tr}([A, B]),$$
   (reducing to the classical Markoff cubic $x^2 + y^2 + z^2 - xyz = 0$ when $[A, B] = -I$). Note the sign $+ \mathrm{tr}[A,B]$ (verified directly at $A=B=I$: $4+4+4-8 = 4 = 2 + \mathrm{tr}(I)$). Under the $\mathrm{MCG}(\Sigma_{1,1}) \cong \mathrm{SL}_2(\mathbb{Z})$ Dehn twist $T_A: (A, B) \mapsto (A, AB)$, $(x, y, z) \mapsto (x, z, xz - y)$, both $\kappa(x,y,z) = x^2 + y^2 + z^2 - xyz - 2$ and the Goldman symplectic form $\omega_G = \frac{dx \wedge dy}{2z - xy}$ (matching the perverse $P=W$ weight-4 / Hitchin-base class under Non-Abelian Hodge $\mathcal{M}_{\mathrm{Dol}} \cong \mathcal{M}_B$) are strictly invariant.
3. **Fuchsian $\mathrm{SL}_2$-Oper Monodromy `[P]`:** Integrating the Beilinson–Drinfeld oper connection $\nabla = d - \begin{pmatrix} 0 & q(z) \\ 1 & 0 \end{pmatrix} dz$ (equivalently $\psi'' - q(z)\psi = 0$) with $q(z) = \sum_{k=1}^4 \left(\frac{\delta_k}{(z-z_k)^2} + \frac{c_k}{z-z_k}\right) = O(z^{-4})$ around four positively ordered loops $\gamma_0, \dots, \gamma_3$ yields monodromy matrices $M_0, \dots, M_3 \in \mathrm{SL}_2(\mathbb{C})$ with unit Wronskian $\det M_k = 1$, exact local Fuchsian traces $\mathrm{tr}(M_k) = -2\cos(\pi\sqrt{1+4\delta_k})$, global homotopy relation $M_3 M_2 M_1 M_0 = I$, and exact membership on the $\Sigma_{0,4}$ Fricke–Vogt cubic.

**Computational verification `[C]` (100 random $\mathrm{SL}_2(\mathbb{C})$ trials + 4-puncture complex RK4 oper integration):**

| Audit Quantity | Maximum Error | Status |
|---|---|---|
| $\Sigma_{0,4}$ Fricke–Vogt cubic (standard & negated form) | `1.489e-14` / `1.489e-14` | PASS |
| $\Sigma_{1,1}$ Markoff cubic & $\mathrm{MCG}$ Dehn-twist invariance | `4.190e-15` / `2.586e-14` | PASS |
| Goldman symplectic $2$-form $\omega_G$ invariance ($\Sigma_{1,1}$ / $\Sigma_{0,4}$) | `2.589e-16` / `9.985e-16` | PASS |
| Fuchsian $\mathrm{SL}_2$-Oper Wronskian $|\det M_k - 1|$ | `2.589e-14` | PASS |
| Fuchsian $\mathrm{SL}_2$-Oper local trace vs $-2\cos(\pi\sqrt{1+4\delta_k})$ | `1.599e-14` | PASS |
| Fuchsian $\mathrm{SL}_2$-Oper global homotopy $\|M_3 M_2 M_1 M_0 - I\|_F$ | `1.017e-13` | PASS |
| Fuchsian $\mathrm{SL}_2$-Oper Fricke–Vogt cubic residual | `8.582e-12` | PASS |

---

## 2. Exact Algebraic Rigidity Theorems (`[P1a]`, `[P1b]`)

### Theorem `[P1a]` (2-Adic Ruler-Word & Hitchin–Oper 5-Map Conjugacy)

**Statement `[P]`:** Let $q, d \in 2\mathbb{Z} + 1$ be any odd integers, and let $U_{q,d}: \mathbb{Z}_2 \to \mathbb{Z}_2$ be the $2$-adic Terras map $U_{q,d}(x) = (qx+d)/2$ for $x$ odd and $x/2$ for $x$ even. For every $k \ge 1$:
1. The $k$-bit parity map $\Pi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$, $x \mapsto (U_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$, is a bijection.
2. The induced $2$-to-$2$ lifted transition operator $W_{q,d}^{(k)}$ on $\mathbb{Z}/2^k\mathbb{Z}$, mapping $x \mapsto \{U_{q,d}(x) \bmod 2^k, U_{q,d}(x+2^k) \bmod 2^k\}$, is **exact-permutation conjugate** via $\Pi_{q,d}^{(k)}$ to the universal binary de Bruijn shift $D_k$ on $\{0,1\}^k$:
   $$P_{\Pi_{q,d}^{(k)}} W_{q,d}^{(k)} P_{\Pi_{q,d}^{(k)}}^T = D_k.$$
3. On odd residues modulo $2^k$, the affine bijection $\psi(x) \equiv q_2^{-1}(q_1 x + d_1 - d_2) \pmod{2^k}$ preserves the truncated $2$-adic ruler valuation identically: $v_2^{(k)}(q_2\psi(x)+d_2) = v_2^{(k)}(q_1 x + d_1)$.
4. Consequently, **every** $2$-adic discrete Higgs bundle, Hitchin spectral curve, Gaudin Hamiltonian spectrum, $\mathrm{SL}_2$-oper monodromy trace multiset, and $\mathrm{SL}_2(\mathbb{C})$ character-variety commutator invariant constructed from $k$-step parity words or $2$-adic ruler valuations is **strictly identical** across all odd pairs $(q, d)$ — blind to both $d$ (`3x+1 == 3x-1 == 3x+5`) and $q$ (`3x+1 == 5x+1 == 7x+1`).

**Proof `[P]`:**
1. Proceed by induction on $k$. For $k = 1$, $\Pi_{q,d}^{(1)}(x) = x \bmod 2$ is a bijection. Suppose $\Pi_{q,d}^{(k)}$ is bijective. For $x \in \mathbb{Z}/2^k\mathbb{Z}$, compare its two lifts $x$ and $x + 2^k \pmod{2^{k+1}}$. Since $U_{q,d}(x + 2^k) \equiv U_{q,d}(x) + q^{b_0} 2^{k-1} \pmod{2^k}$ and $q$ is odd, iterating $k$ times yields $U_{q,d}^k(x + 2^k) \equiv U_{q,d}^k(x) + 1 \pmod{2}$ while preserving the first $k$ parity bits. Thus the two lifts map to the two distinct extensions $(b_0,\dots,b_{k-1}, 0)$ and $(b_0,\dots,b_{k-1}, 1)$, proving bijectivity at level $k+1$.
2. Because the two lifts of $x \bmod 2^k$ have $(k+1)$-bit parity words $(b_0,\dots,b_{k-1}, 0)$ and $(b_0,\dots,b_{k-1}, 1)$, applying $U_{q,d}$ drops $b_0$, so their images mod $2^k$ have $k$-bit parity words $\{(b_1,\dots,b_{k-1}, 0), (b_1,\dots,b_{k-1}, 1)\}$. Hence $\Pi_{q,d}^{(k)}$ intertwines $W_{q,d}^{(k)}$ with $D_k$.
3. Since $q_1, q_2, d_1, d_2$ are odd, $q_2$ is invertible mod $2^k$, and for odd $x$, $q_1 x + d_1 - d_2$ is odd, so $\psi(x)$ is odd and $q_2\psi(x) + d_2 \equiv q_1 x + d_1 \pmod{2^k}$, giving identical $2$-adic valuation up to $k$.
4. Any gauge-invariant Hitchin/Higgs/Oper/character-variety functional of the conjugated operator or parity-word multiset is therefore independent of $(q, d)$. $\blacksquare$

**Verification `[C]` (Instrument 1, Section 1.3; $k = 3, 4, 5, 6, 7$, 5 maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**
- Bijection errors: `0` | de Bruijn conjugacy errors: `0` | Affine ruler conjugacy errors: `0`.
- 5-map maximum $\mathrm{SL}_2$-oper trace-energy difference: `1.421e-13`; maximum $\Sigma_{1,1}$ Fricke–Markoff commutator-sum difference: `9.095e-13`.

---

### Theorem `[P1b]` (Prime-Affine Schreier Higgs-Bundle Rigidity)

**Statement `[P]`:** Let $p$ be an odd prime with $p \nmid 2q$, and let $g_0(x) = 2^{-1}x \bmod p$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d) \bmod p$ be the two affine generators on $\mathbb{Z}/p\mathbb{Z}$ with permutation matrices $P_{g_0}, P_{g_1^{(q,d)}} \in \mathrm{GL}_p(\mathbb{C})$.
1. **Exact $d$-Invariance ($p \nmid d_1 d_2$):** The pure scaling permutation $S_\lambda(x) = \lambda x \bmod p$ with $\lambda \equiv d_2 d_1^{-1} \pmod p$ satisfies $S_\lambda g_0 S_\lambda^{-1} = g_0$ and $S_\lambda g_1^{(q,d_1)} S_\lambda^{-1} = g_1^{(q,d_2)}$. Consequently, every Fuchsian Schreier Higgs bundle $\Phi_{q,d}^{(p)}(z) = \sum_{r=0}^2 \frac{A_r}{z - z_r}$ (with $A_0 = P_{g_0} - P_{g_0}^{-1}$, $A_1 = P_{g_1} - P_{g_1}^{-1}$, $A_2 = -(A_0+A_1)$), its Hitchin spectral curve $\det(\eta I - \Phi_{q,d}^{(p)}(z)) = 0$, all Hitchin-base differentials $\mathrm{tr}(\Phi^m)$, and all Gaudin Hamiltonians $H_r$ are **strictly identical** for all $d \not\equiv 0 \pmod p$ (in particular, `3x+1 == 3x-1 == 3x+5` at every prime $p \ge 11$).
2. **Exact Non-Abelian vs Abelian Commutator Dichotomy:** The group commutator is the pure translation
   $$[g_0, g_1^{(q,d)}](y) = g_0 g_1 g_0^{-1} g_1^{-1}(y) \equiv y - 2^{-2} d \pmod p.$$
   Hence for every non-Abelian map ($p \nmid d$), $[g_0, g_1]$ is a single fixed-point-free $p$-cycle with $\mathrm{tr}(P_{[g_0,g_1]}) = 0$ and $\|[P_{g_0}, P_{g_1}]\|_F = \sqrt{2p}$; whereas for the Abelian degeneration $3x + p$ ($p \mid d$), $[g_0, g_1] = \mathrm{id}$, $\mathrm{tr}(P_{[g_0,g_1]}) = p$, and $\|[P_{g_0}, P_{g_1}]\|_F = 0$.
3. **Multiplicative $q$-Separation & Inverse-Slope Duality at $p = 17$:** Changing $q$ alters the multiplicative relation between $2^{-1}$ and $2^{-1}q$ in $\mathbb{F}_p^\times$, breaking conjugacy for generic primes. A notable exact arithmetic coincidence occurs at $p = 17$, where $3 \cdot 7 = 21 \equiv 4 = 2^2 \pmod{17}$, hence $2^{-1} \cdot 7 \equiv (2^{-1} \cdot 3)^{-1} \pmod{17}$: the odd-branch slope of `7x+1` is the exact multiplicative inverse of that of `3x+1`, causing skew-symmetric Higgs invariants built from $A_1 = P_{g_1} - P_{g_1}^{-1}$ to coincide at $p = 17$ while separating on the other `9/10` primes.

**Proof `[P]`:**
1. Direct evaluation: $S_\lambda(g_0(x)) = \lambda 2^{-1} x = 2^{-1}(\lambda x) = g_0(S_\lambda(x))$, and $S_\lambda(g_1^{(q,d_1)}(x)) = \lambda 2^{-1}(qx + d_1) = 2^{-1}(q(\lambda x) + \lambda d_1) \equiv 2^{-1}(q S_\lambda(x) + d_2) = g_1^{(q,d_2)}(S_\lambda(x)) \pmod p$. Thus $P_{S_\lambda}$ conjugates the entire matrix algebra generated by $(P_{g_0}, P_{g_1})$, preserving $\Phi_{q,d}^{(p)}(z)$ up to similarity and fixing all trace, determinant, and Gaudin invariants identically.
2. Let $y = g_1(u) = 2^{-1}(qu + d)$. Then $g_1^{-1}(y) = u$, $g_0^{-1}(u) = 2u$, $g_1(2u) = qu + 2^{-1}d$, and $g_0(g_1(2u)) = 2^{-1}qu + 2^{-2}d = y - 2^{-2}d \pmod p$. When $p \nmid d$, $2^{-2}d \not\equiv 0 \pmod p$, so $y - 2^{-2}d$ has $0$ fixed points (trace $0$) and $P_{g_0}P_{g_1} \ne P_{g_1}P_{g_0}$ on all $p$ columns, giving Frobenius norm squared $2p$. When $p \mid d$, $g_0$ and $g_1$ commute identically. $\blacksquare$

**Verification `[C]` (Instrument 1, Section 1.4; 10 primes $p \in \{11,13,17,19,23,29,31,37,41,43\}$):**
- Scaling conjugacy errors (`3x+1 == 3x-1 == 3x+5`): `0` | Maximum invariant difference across all 5 Schreier Higgs/Gaudin/spectral-curve metrics: `3.553e-14`.
- Separation vs `3x+1`: `5x+1` separated at `10/10` primes; `7x+1` separated at `9/10` primes (coinciding exclusively at $p = 17$ by $3\cdot 7 \equiv 2^2 \pmod{17}$); Abelian `3x+p` separated at `10/10` primes.

---

## 3. High-Altitude 512-Bit Bulk Hitchin, Oper & Character-Variety Dynamics (Instrument 2, `[P2]`)

### Theorem `[P2]` (Sturmian Bulk Law, $\mathbb{F}_2[t]$ Phase Lock & High-Altitude Bulk $d$-Blindness)

**Statement `[P]`:** Consider a Benford-stationary 512-bit odd integer $x_0 \in [2^{511}, 2^{512})$ with fractional log-mantissa $u_0 = \{\log_2 x_0\} \sim \mathrm{Unif}[0,1)$ and uniform lower bits, evolved for $W = 64$ steps under $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ with $q \in \{3,5,7\}$ and $|d| \le 11$. Let $c_n = \lfloor \log_2(qx_n+d) \rfloor - \lfloor \log_2 x_n \rfloor - \lfloor \log_2 q \rfloor \in \{0,1\}$ be the MSB carry bit and $\beta_q = \{\log_2 q\} = \log_2 q - \lfloor \log_2 q \rfloor$.
1. **Exact Sturmian MSB Carry Law:** Throughout the $W$-step window, $\log_2(qx_n + d) = \log_2(qx_n) + O(|d|/x_n)$ with $|d|/x_n \le 11 \cdot 2^{-400} < 10^{-119}$. Outside a set of initial phases of Lebesgue measure $O(W|d| 2^{-400})$, the log-mantissa evolves as the pure irrational circle rotation $u_{n+1} = \{u_n + \beta_q\}$, and the MSB carry sequence is the exact Sturmian word $c_n = \mathbf{1}_{u_n \ge 1 - \beta_q} = \lfloor (n+1)\beta_q + u_0 \rfloor - \lfloor n\beta_q + u_0 \rfloor$. Therefore the window carry sum $S_W = \sum_{n=0}^{W-1} c_n$ takes **at most two consecutive integer values** $\{\lfloor W\beta_q \rfloor, \lceil W\beta_q \rceil\}$ with exact variance
   $$\mathrm{Var}(S_W) = \{W\beta_q\}(1 - \{W\beta_q\}) \le \frac{1}{4},$$
   yielding a $\frac{W\beta_3(1-\beta_3)}{\{W\beta_3\}(1-\{W\beta_3\})} = \frac{15.538}{0.2461} = 63.14\times$ variance collapse at $W=64$ relative to rate-matched i.i.d. Bernoulli carry `IID-Carry(a3)`.
2. **Exact $\mathbb{F}_2[t]$ Phase Lock:** For carry-free polynomial multiplication $f_{n+1}(t) = ((t+1)f_n(t)+1)/t^{v_t(\cdot)}$ over $\mathbb{F}_2[t]$, $\deg((t+1)f_n + 1) = \deg(f_n) + 1$ identically, so $c_n \equiv 0$, $S_W \equiv 0$, $\mathrm{Var}(S_W) \equiv 0$, the discrete $\mathrm{SL}_2$-oper $M_B(\mathbf{0}) = T_B(0)^W$ remains inside the elliptic Bloch band ($|\mathrm{tr}\,T_B(0)| = 0.8 < 2$), the $\Sigma_{1,1}$ commutator vanishes ($[T_B(0)^{32}, T_B(0)^{32}] = I$), and the 4-puncture carry Hitchin discriminant vanishes identically ($E_{\mathrm{Hit}}^{(B)} \equiv 0$).
3. **Strict Bulk $d$-Blindness:** Channel A (valuation-driven) is asymptotically i.i.d. $\mathrm{Geom}(1/2)$ across all 12 ensembles by Theorem `[P1a]`. Channel B (MSB-carry driven) depends on $d$ only through the $O(|d|/x_n) < 10^{-119}$ perturbation to the rotation phase $u_n$. Consequently, **all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable on both Channel A and Channel B**, even while Channel B separates `3x+d` from every non-`3x+d` control (`5x+1`, `7x+1`, `F2[t]`, `SyncVM3(0.25)`, `Geom(1/2)`, `IID-Carry(a3)`) by $> 100\sigma$.

**Proof `[P]`:** Since $x_0 \ge 2^{511}$ and over $W = 64$ steps $\log_2 x_n$ drops by at most $O(W)$ bits with overwhelming probability (explicitly audited: $0$ underflows below 64 bits and $0$ overflows above 960 bits across all 24,000 windows), $\left|\log_2(qx_n+d) - \log_2(qx_n)\right| \le \frac{|d|}{qx_n \ln 2} < 2^{-100}$. Dividing by $2^{v_n}$ subtracts an integer from $\log_2$, leaving the fractional part $u_{n+1} = \{u_n + \log_2 q\} + O(2^{-100})$. The indicator $c_n = \mathbf{1}_{u_n + \beta_q \ge 1}$ telescopes to $\sum_{n=0}^{W-1} c_n = \lfloor u_0 + W\beta_q \rfloor - \lfloor u_0 \rfloor = \lfloor u_0 + W\beta_q \rfloor$, which for $u_0 \sim \mathrm{Unif}[0,1)$ is $\lfloor W\beta_q \rfloor + \mathrm{Bern}(\{W\beta_q\})$, proving $\mathrm{Var}(S_W) = \{W\beta_q\}(1-\{W\beta_q\})$. Over $\mathbb{F}_2[t]$, absence of bit carries implies $\deg((t+1)f + 1) = \deg(f) + 1$ for every $\deg(f) \ge 1$, locking $c_n \equiv 0$. $\blacksquare$

### Empirical Results `[C]` (Instrument 2: `12` ensembles $\times$ `2,000` independent 512-bit windows, `W = 64`)

Observables:
- **Channel A (valuation-driven):** `A1_OpLy` ($\mathrm{SL}_2$ Oper Lyapunov exponent, $T_A(v) = \begin{pmatrix} 1 - 0.25(v-2) & -1 \\ 1 & 0 \end{pmatrix}$), `A2_MkCm` ($\Sigma_{1,1}$ Markoff–Fricke commutator exponent), `A3_Gaud` (64-puncture Gaudin–Hitchin Hamiltonian norm).
- **Channel B (MSB-carry driven):** `B1_OpLy` (Sturmian $\mathrm{SL}_2$ Oper Lyapunov exponent, $T_B(c) = \begin{pmatrix} 0.8 - 1.6c & -1 \\ 1 & 0 \end{pmatrix}$), `B2_ChCm` ($\Sigma_{1,1}$ character-variety commutator exponent), `B3_HitD` (4-puncture carry Hitchin–Gaudin spectral discriminant).

| Ensemble | `A1_OpLy` | `A2_MkCm` | `A3_Gaud` | `B1_OpLy` | `B2_ChCm` | `B3_HitD` | `c_rate` | `Var(S_64)` | `SturmViol` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.0298` | `0.0223` | `78.006` | `0.2135` | `0.4151` | `5.297` | `0.5850` | `0.246` | `0` |
| `3x-1` | `0.0304` | `0.0228` | `79.202` | `0.2138` | `0.4161` | `5.195` | `0.5848` | `0.245` | `0` |
| `3x+5` | `0.0297` | `0.0218` | `79.511` | `0.2136` | `0.4153` | `5.234` | `0.5850` | `0.247` | `0` |
| `3x-5` | `0.0295` | `0.0227` | `78.514` | `0.2134` | `0.4142` | `5.119` | `0.5852` | `0.248` | `0` |
| `3x+7` | `0.0304` | `0.0227` | `80.122` | `0.2134` | `0.4150` | `5.193` | `0.5850` | `0.246` | `0` |
| `3x+11` | `0.0296` | `0.0225` | `78.693` | `0.2135` | `0.4150` | `5.207` | `0.5849` | `0.245` | `0` |
| `5x+1` | `0.0302` | `0.0229` | `78.529` | `0.0335` | `0.0594` | `1.244` | `0.3220` | `0.238` | `0` |
| `7x+1` | `0.0295` | `0.0218` | `78.705` | `0.0617` | `0.1386` | `1.162` | `0.8071` | `0.225` | `0` |
| `F2[t]` | `0.0301` | `0.0227` | `79.196` | `0.0077` | `0.0000` | `0.000` | `0.0000` | `0.000` | `0` |
| `SyncVM3(0.25)` | `0.0300` | `0.0225` | `77.976` | `0.1305` | `0.2381` | `8.652` | `0.5844` | `8.378` | `1492` |
| `Geom(1/2)` | `0.0302` | `0.0226` | `79.164` | `0.0925` | `0.1638` | `8.181` | `0.4990` | `16.370` | `1812` |
| `IID-Carry(a3)` | `0.0304` | `0.0229` | `78.987` | `0.0895` | `0.1564` | `8.150` | `0.5830` | `15.494` | `1593` |

**Channel B two-sample $Z$-scores (`3x+1` vs all 6 non-`3x+d` controls) `[C]`:**

| Comparison | `Z(B1_OpLy)` | `Z(B2_ChCm)` | `Z(B3_HitD)` | Physical Mechanism |
|---|---:|---:|---:|---|
| `3x+1` vs `5x+1` | `+724.08` | `+467.79` | `+65.82` | Sturmian slope $\beta_3 \approx 0.585$ vs $\beta_5 \approx 0.322$ |
| `3x+1` vs `7x+1` | `+684.13` | `+368.07` | `+66.89` | Sturmian slope $\beta_3 \approx 0.585$ vs $\beta_7 \approx 0.807$ |
| `3x+1` vs `F2[t]` | `+1505.27` | `+745.81` | `+87.63` | Exact $\mathbb{F}_2[t]$ phase lock ($c_n \equiv 0$, elliptic band) |
| `3x+1` vs `SyncVM3(0.25)` | `+97.13` | `+100.42` | `-23.81` | Valuation-phase decoherence breaks Oper band-gap resonance |
| `3x+1` vs `Geom(1/2)` | `+163.75` | `+163.08` | `-23.80` | Unbiased i.i.d. carry vs Sturmian quasicrystal |
| `3x+1` vs `IID-Carry(a3)` | `+171.49` | `+167.88` | `-23.81` | Rate-matched i.i.d. carry (`62.9x` larger `Var(S_64)`) |

**Key structural observation `[C]`:** Note why `B1_OpLy` is **larger** for Sturmian `3x+d` (`0.2135`) than for rate-matched `IID-Carry(a3)` (`0.0895`): at $\beta_3 = \log_2(3) - 1 \approx 0.585$, the Sturmian word maximizes `01` alternations, driving a parametric Bloch band-gap resonance in $T_B(0) T_B(1)$ ($\mathrm{tr}(T_B(0)T_B(1)) = -2.64$, hyperbolic), whereas random `00`/`11` runs in `IID-Carry(a3)` dilute the gap. Simultaneously:
- **Overflows / underflows / carry-range / Markoff-cubic errors:** `0 / 0 / 0 / 0`.
- **Sturmian violations across all 8 Collatz maps (`16,000` windows):** `0`.
- **Variance collapse:** `Var(S_64) = 0.2463` (theory `0.2461`) for `3x+1` vs `15.494` (theory `15.538`) for `IID-Carry(a3)` — a **`62.9x` collapse**.
- **Bulk $d$-blindness across all six `3x+d` maps:** `max|Z_A| = 2.28`, `max|Z_B| = 2.38` (all 12 ensembles on Channel A: `max|Z_A| = 2.28`).
- **Minimum Channel B separation vs all 6 non-`3x+d` controls:** **`100.42` sigma**.

---

## 4. Complete `413`-Cycle Primitive Atlas (Instrument 3, `[P3]`)

### 4.1 Canonical Census & Algebraic Absence of `3x-d StratA` (`[P]`, `[C]`)

Enumerating all primitive positive odd cycles of $T_{q,d}$ with $q \in \{3,5,7\}$, odd $|d| \le 199$, $\gcd(q,d)=1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, and $L \ge 5$, partitioned into **StratA** ($x_{\min} < |d|$) and **StratB** ($x_{\min} > |d|$), reproduces the exact canonical atlas `[C]`:
- **Total primitive cycles:** `413` (`max_L = 167`, `max_S = 393`, $\sum L_c = 6{,}430$, non-trivial cyclic shifts $\sum (L_c - 1) = 6{,}017$).
- **Disjoint strata:** `11` non-empty strata; pooled **`3x±d ALL StratB`** = `41 + 79 = 120` cycles.
- **Exact algebraic proof that `3x-d StratA` is empty (`0` cycles) `[P]`:** If $x_{\min}$ is the minimum element of a positive cycle of $T_{3,-|d|}(x) = (3x - |d|)/2^{v}$, then $v \ge 1$ forces $x_{\min} \le T_{3,-|d|}(x_{\min}) \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$. Primitivity $\gcd(x_{\min}, |d|) = 1$ with $L \ge 5$ excludes $x_{\min} = |d|$ (a 1-cycle), proving $x_{\min} > |d|$ for every primitive cycle of $3x - |d|$ (`0` StratA cycles). By contrast, for $q \in \{5, 7\}$, $(qx - |d|)/2 \ge x$ only requires $x \ge |d|/(q-2)$, permitting StratA cycles for `5x-d` (`10`) and `7x-d` (`4`). $\blacksquare$

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Hitchin / Oper / Character-Variety Observables

For each cycle valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with centered values $w_k = v_k - \bar{v}$ ($\bar{v} = S/L$) and local traceless residues $A_k = \begin{pmatrix} w_k & w_k + i(w_{k+1}-w_{k-1}) \\ w_k - i(w_{k+1}-w_{k-1}) & -w_k \end{pmatrix}$ ($\sum_{k=0}^{L-1} A_k = 0$):
1. **`O1_OpTr` (Periodic $\mathrm{SL}_2$-Oper Monodromy Discriminant):** $\frac{1}{L}\log\!\left(1 + \frac{1}{4}(\mathrm{tr}\prod_{k=0}^{L-1} T_1(v_k))^2\right)$, $T_1(v) = \begin{pmatrix} 1.4 - 0.12(v-2) & -1 \\ 1 & 0 \end{pmatrix}$.
2. **`O2_OpHl` (Band-Edge Periodic $\mathrm{SL}_2$-Oper Hill Determinant):** $\frac{1}{L}\log\!\left(1 + (\mathrm{tr}\prod_{k=0}^{L-1} T_2(v_k) - 2)^2\right)$, $T_2(v) = \begin{pmatrix} 1.95 - 0.25\log(1+v) & -1 \\ 1 & 0 \end{pmatrix}$.
3. **`O3_Gaud` (Cyclic $L$-Puncture Gaudin–Hitchin Hamiltonian Norm):** $\frac{1}{L}\sum_{k=0}^{L-1} |H_k|$ with $H_k = \sum_{j\ne k} \frac{\mathrm{tr}(A_k A_j)}{\zeta_L^j - \zeta_L^k}$ on $\mathbb{P}^1 \setminus \{\zeta_L^k\}$.
4. **`O4_Spec` (Hitchin Spectral-Curve Quadratic-Differential Energy):** $\frac{1}{L}\sum_{m=0}^{L-1} |\frac{1}{2}\mathrm{tr}(\Phi(r e^{2\pi i(m+1/2)/L})^2)|$ ($r = 1.5$).
5. **`O5_HigC` (Non-Abelian Hodge / Hitchin Self-Duality Curvature Norm):** $\sqrt{\frac{1}{L}\sum_{k=0}^{L-1} \frac{1}{2}\|[\Phi_k, \Phi_k^\dagger]\|_F^2}$ for $\Phi_k = \begin{pmatrix} w_k & w_{k+1} \\ -w_{k-1} & -w_k \end{pmatrix}$.
6. **`O6_MkCm` ($\Sigma_{1,1}$ Markoff–Fricke Commutator Energy):** $\frac{1}{L}\sum_{k=0}^{L-1} \log(1 + |\mathrm{tr}([A_k, B_k]) - 2|)$ with $A_k = T_{\mathrm{loc}}(k)T_{\mathrm{loc}}(k+1)$, $B_k = T_{\mathrm{loc}}(k+1)T_{\mathrm{loc}}(k+2)$, $T_{\mathrm{loc}}(k) = \begin{pmatrix} 1.5 - 0.3w_k & -1 \\ 1 & 0 \end{pmatrix}$.
7. **`O7_FvGd` ($\Sigma_{0,4}$ Fricke–Vogt Goldman Symplectic Density):** $\frac{1}{L}\sum_{k=0}^{L-1} \log(1 + |\partial_z F_\theta(x_k, y_k, z_k)|)$ on local 4-puncture tuples $(T_{\mathrm{loc}}(k), T_{\mathrm{loc}}(k+1), T_{\mathrm{loc}}(k+2), M_4)$.
8. **`O8_Toda` (Cyclic Toda–Hitchin Spectral-Curve Log-Determinant):** $\frac{1}{L}\log|\det(0.8i\,I - H_{\mathrm{Toda}}(0))|$ for $H_{\mathrm{Toda}}(0) = \mathrm{diag}(0.3w_k) + \frac{1}{2}(S + S^{-1})$.

### 4.3 Self-Audits & Positive Control `[C]`

- **Cyclic-Shift Invariance Audit:** **`0 / 6,017` shift errors** across all 413 cycles and all 8 observables; maximum relative shift discrepancies: `O1=8.9e-17`, `O2=2.6e-16`, `O3=1.0e-15`, `O4=1.3e-15`, `O5=7.8e-16`, `O6=5.5e-16`, `O7=1.8e-16`, `O8=3.1e-16`.
- **Sorted-Multiset Positive Control (`413` cycles sorted vs permutation null $\mathcal{P}(\mathbf{v})$, `M_MC = 300`):**
  `O1 = -7.9`, `O2 = +7.8`, `O3 = +40.5`, `O4 = +61.5`, `O5 = +26.0`, `O6 = -55.1`, `O7 = -46.9`, `O8 = -40.0` $\implies$ **`8 / 8` arrangement sensitivity confirmed** (`|Z| \ge 7.8` on every observable).

### 4.4 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls) `[C]`

Two exact cycle-level null ensembles are tested per cycle (`M_MC = 300` independent draws each):
- **$\mathcal{P}(\mathbf{v})$:** Uniform random permutation of the cycle's observed valuation multiset $\{v_0, \dots, v_{L-1}\}$ (pure cyclic-order test).
- **$\mathcal{G}(L, S)$:** Uniform random positive composition of $S$ into $L$ parts, which is the exact conditional distribution of i.i.d. $\mathrm{Geom}(1/2)^L$ given $\sum_{k=0}^{L-1} v_k = S$.

#### Table 4A — Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum | `n` | `O1_OpTr` | `O2_OpHl` | `O3_Gaud` | `O4_Spec` | `O5_HigC` | `O6_MkCm` | `O7_FvGd` | `O8_Toda` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` | 92 | `+0.91` | `-0.08` | `+1.27` | `+0.97` | `-0.20` | `-0.70` | `+0.14` | `-0.20` |
| `3x+d StratB` | 41 | `+0.09` | `+0.91` | `-1.45` | `-1.49` | `+0.02` | `+0.69` | `+0.21` | `+0.63` |
| `3x-d StratB` | 79 | `-0.66` | `-0.48` | `-1.38` | `-0.21` | `+1.33` | `+0.31` | `+1.06` | `+0.77` |
| `5x+d StratA` | 34 | `-1.56` | `+0.36` | `+0.11` | `-0.22` | `-0.46` | `-0.31` | `+0.65` | `-0.27` |
| `5x+d StratB` | 74 | `-0.51` | `+0.83` | `-1.07` | `+0.63` | `+0.30` | `-0.61` | `-0.34` | `-0.10` |
| `5x-d StratA` | 10 | `-1.74` | `+0.14` | `-0.11` | `-0.89` | `+0.17` | `+0.54` | `+0.44` | `+0.95` |
| `5x-d StratB` | 21 | `+1.01` | `-0.49` | `+2.57` | `+2.76` | `-0.64` | `-1.78` | `-0.43` | `-1.15` |
| `7x+d StratA` | 10 | `-0.78` | `-1.11` | `-0.14` | `-0.37` | `+0.43` | `+0.84` | `+1.56` | `+0.78` |
| `7x+d StratB` | 6 | `-1.71` | `-0.47` | `-0.37` | `+0.92` | `+0.24` | `-2.16` | `-1.26` | `-1.23` |
| `7x-d StratA` | 4 | `-1.39` | `+1.78` | `+0.88` | `-0.14` | `-1.16` | `-1.65` | `-1.96` | `-1.66` |
| `7x-d StratB` | 42 | `+0.48` | `+0.21` | `+1.17` | `+0.74` | `-0.41` | `-0.66` | `-1.17` | `-0.66` |
| **`3x±d ALL StratB`** *(pooled)* | **120** | `-0.48` | `+0.15` | `-1.97` | `-1.04` | `+1.08` | `+0.66` | `+0.98` | `+0.99` |

#### Table 4B — Conditional Geometric Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum | `n` | `O1_OpTr` | `O2_OpHl` | `O3_Gaud` | `O4_Spec` | `O5_HigC` | `O6_MkCm` | `O7_FvGd` | `O8_Toda` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` | 92 | `+0.61` | `+0.04` | `+1.41` | `+1.41` | `+1.22` | `-0.56` | `+0.51` | `+0.46` |
| `3x+d StratB` | 41 | `+0.45` | `+0.56` | `+1.66` | `+0.23` | `+2.74` | `+1.06` | `+0.85` | `+1.56` |
| `3x-d StratB` | 79 | `-0.50` | `-1.69` | `-0.49` | `+0.05` | `+0.02` | `-0.07` | `+0.13` | `-0.11` |
| `5x+d StratA` | 34 | `-0.48` | `+1.07` | `+1.86` | `+1.33` | `+2.01` | `+1.26` | `+1.86` | `+1.77` |
| `5x+d StratB` | 74 | `-0.35` | `-1.17` | `-1.43` | `-0.77` | `-1.11` | `-0.91` | `-0.75` | `-1.09` |
| `5x-d StratA` | 10 | `-1.46` | `+0.59` | `+1.39` | `+0.25` | `+1.79` | `+1.65` | `+1.56` | `+1.66` |
| `5x-d StratB` | 21 | `+0.63` | `-0.62` | `+0.73` | `+1.62` | `+0.23` | `-1.32` | `-0.33` | `-0.50` |
| `7x+d StratA` | 10 | `-0.43` | `-0.39` | `-0.26` | `-0.06` | `+0.01` | `+0.70` | `+1.05` | `+0.39` |
| `7x+d StratB` | 6 | `-1.32` | `+0.05` | `-0.39` | `-0.09` | `-0.12` | `-1.46` | `-0.97` | `-0.87` |
| `7x-d StratA` | 4 | `-1.63` | `+0.32` | `-0.04` | `-0.28` | `-0.60` | `-0.94` | `-1.31` | `-0.21` |
| `7x-d StratB` | 42 | `-0.26` | `-0.61` | `-1.38` | `-1.34` | `-1.54` | `-1.66` | `-1.83` | `-1.72` |
| **`3x±d ALL StratB`** *(pooled)* | **120** | `-0.15` | `-1.05` | `+0.57` | `+0.18` | `+1.62` | `+0.56` | `+0.61` | `+0.83` |

### Summary of Theorem Audit `[P3]`

- **Disjoint `176`-cell Bonferroni audit ($\alpha = 0.01$, pre-specified cutoff `3.574`; exact two-sided $m = 176$ cutoff `4.026`):**
  - Null $\mathcal{P}(\mathbf{v})$: `max|Z| = 2.76` (`5x-d StratB / O4_Spec`), **`0 / 88` hits $\ge 3.574$**, **`0 / 88` hits $\ge 4.026$**; pooled `3x±d ALL StratB` `max|Z| = 1.97`.
  - Null $\mathcal{G}(L, S)$: `max|Z| = 2.74` (`3x+d StratB / O5_HigC`), **`0 / 88` hits $\ge 3.574$**, **`0 / 88` hits $\ge 4.026$**; pooled `3x±d ALL StratB` `max|Z| = 1.62`.
  - **Combined:** **`0 / 176` hits $\ge 3.574$** and **`0 / 176` hits $\ge 4.026$**.

---

## 5. Epistemic Conclusion & Structural Synthesis

Wave 202B-B (`C476`, Elimination Filter Test `505`) closes Hitchin integrable systems, Higgs bundles $(E, \Phi)$, spectral curves, Non-Abelian Hodge ($P=W$ / $\mathrm{SL}_2(\mathbb{C})$ character varieties), and Geometric Langlands $\mathrm{SL}_2$-opers as a Collatz cycle-obstruction or $d$-separating mechanism **`[R]`**:

1. **Exact $2$-adic blindness `[P1a]`:** Every $2$-adic Hitchin/Higgs/Oper/character-variety functional is strictly conjugated to the universal de Bruijn shift $D_k$ across all odd $(q, d)$, blind to both $d$ and $q$.
2. **Exact prime-affine $d$-rigidity `[P1b]`:** Every odd-prime Schreier Higgs bundle at $p \nmid 2qd$ is strictly conjugated across all $d \not\equiv 0 \pmod p$ by pure scaling $S_{d_2 d_1^{-1}}$, separating $q$ and the Abelian $3x+p$ degeneration while remaining algebraically blind to `3x+1` vs `3x-1` vs `3x+5`.
3. **High-altitude bulk dichotomy `[P2]`:** At 512-bit altitude, MSB-carry $\mathrm{SL}_2$-oper and Hitchin-discriminant observables detect the exact Sturmian irrational rotation $\beta_q = \{\log_2 q\}$ and the exact $\mathbb{F}_2[t]$ carry-free phase lock at $> 100\sigma$ (up to `1505` sigma) with `62.9x` carry-sum variance collapse, yet remain strictly $d$-blind (`max|Z| = 2.38` across all six `3x+d` maps) because $d$ enters only at $O(|d|/x) < 10^{-119}$.
4. **Complete `413`-cycle primitive atlas null `[P3]`:** Across all `413` canonical primitive cycles (`0 / 6,017` shift errors, `8/8` positive-control arrangement sensitivity up to `61.5` sigma), **zero** of `176` disjoint stratum–observable–null cells pass the `3.574` threshold (`max|Z| = 2.76`), and pooled `3x±d ALL StratB` (`120` cycles) stays within `|Z| <= 1.97`. Primitive Collatz cycle valuation words carry no detectable Hitchin, Higgs-curvature, spectral-curve, Fricke–Markoff, or $\mathrm{SL}_2$-oper obstruction beyond their fixed $(L, S)$ composition and multiset statistics.
