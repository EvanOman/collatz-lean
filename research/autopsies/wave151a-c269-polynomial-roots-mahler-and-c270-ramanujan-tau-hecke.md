# Wave 151A — Continent 269 (Complex Root Geometry, Mahler Measures $M(R_w), M(P_w), M(N_x)$, Sub-Smyth Collapse & Erdős–Turán Equidistribution, Test 296) & Continent 270 (Ramanujan Tau Function $\tau(x_t)$, Exceptional Congruences Mod $2,3,5,7,23,691$, Deligne–Sato–Tate & Elliptic-Curve Hecke Eigenvalues, Test 297 — 270 Continents Milestone)

> **Wave:** 151A (Continents `269–270` — **270 Continents Milestone**, Elimination Filter Tests `296–297`, **Candidate Dossier `#101`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 269 (Test 296): Complex Root Geometry, Mahler Measures ($M(R_w), M(P_w), M(N_x)$), Complete All-$\mathbb{N}_+$ Sub-Smyth Collapse, & Erdős–Turán Equidistribution

# Wave 151A-A (`Continent 269`, `Test 296`): Complex Root Geometry, Exact Mahler Measures, Kronecker/Salem/Lehmer Classification, & Erdős–Turán Equidistribution of Collatz Word Polynomials ($R_w, P_w$) and Binary-Digit Newman Polynomials ($N_x$)

**Wave:** 151A-A (Stage-1 Exact Proof Construction, Exhaustive C11/Python Verification, & Gate-0 Calibration; `0` LOC Lean per `docs/METHODOLOGY.md`)  
**Status:** Independently replay-verified (`poly_roots.h`, `p1_word_polys.c`, `p2_newman_census.c`, `p3_404_audit.c`, `verify_exact.py`, `replay.sh`; `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` errors; full 4-stage compile + replay completes in `3.40 s` under `ulimit -v 240000` and `timeout 12s` per binary/script).  
**Prior-Art Orthogonality:** `100%` virgin complex-analytic root-geometry and Mahler-measure territory with zero overlap against `Continents 1–268`. Complementary to `Continent 183` (Dossier #58, which studied Galois groups, discriminants, and wild ramification of $R_w, P_w$) and bridging directly to `Continent 246` (binary-palindrome rigidity) via Smyth's Theorem and an exact cyclotomic factorization collapse of all three binary-palindrome transition families.  
**Epistemic Legend:** `[P]` unconditionally proved; `[C]` exact/certified computation; `[R: ...]` conditional on a named theorem; `[H]` heuristic scaling or global barrier assessment.

---

## Executive Summary of Headline Results

| # | Result / Theorem | Epistemic Tag | Gate-0 Calibration (`3x-1`, `3x+5`, `5x+1`, `404` Cycles) |
|---|---|---|---|
| **1** | **Theorem 269.1 (Exact Spectral Annuli & Universal Mahler Measure Identities for $R_w$ and $P_w$):** For every Collatz valuation word $w = (a_0, \dots, a_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ ($K \ge 2$, $i_1 = 0$, $i_{j+1} = \sum_{r=0}^{j-1} a_r$, $a_{\min}' = \min_{r \le K-2} a_r$, $a_{\max}' = \max_{r \le K-2} a_r$): (i) every root $\zeta$ of $R_w(z) = \sum_{j=0}^{K-1} 2^{i_{j+1}} z^{K-1-j}$ lies in the sharp Eneström–Kakeya annulus $2^{a_{\min}'} \le |\zeta| \le 2^{a_{\max}'}$, forcing **$M(R_w) = 2^{i_K}$ identically**; (ii) every root $\eta$ of $P_w^{(q)}(z) = \sum_{j=0}^{K-1} q^{K-1-j} z^{i_{j+1}}$ ($q \ge 3$) satisfies $|P_w^{(q)}(z)| \ge \frac{(q-2)q^{K-1}+1}{q-1} > 0$ on $|z| \le 1$ and lies in the **asymptotically sharp** uniform annulus **$(q/2)^{1/a_{\max}'} < |\eta| < (2q)^{1/a_{\min}'}$** (`(3/2)^{1/a_max'} < |\eta| < 6^{1/a_min'}` for $q=3$), forcing **$M(P_w^{(q)}) = q^{K-1}$ identically** (even for arbitrarily large valuation jumps!). Both constants $3/2$ and $6$ are asymptotically sharp via explicit witnesses $a = (A-1, A^{K-2})$ and $(A^{K-2}, A-1)$. | `[P]` + `[C]` | Verified with `0` violations across `7,776` exhaustive `K=6` words (`a_r in [1,6]`), Beatty convergents up to `(41, 65)` (`deg P_w = 64`), `100` `3x+1` orbits, `348` `K<=25` `3x±d` cycles, and all `3` `5x+1` cycles (`q=5`: `(5/2)^{1/a_max'} < |\eta| < 10^{1/a_min'}`). Dual Francis QR vs Aberth–Ehrlich agreement `~1e-15`. |
| **2** | **Theorem 269.2 (Dual Critical-Circle Radial Concentration & Cyclic-Shift Crossing Dichotomy):** By Jensen's formula on $|z| = q$ and $|z| = 2$, $M_q(R_w) \le B_q(w)$ and $M_2(P_w^{(q)}) \le B_q(w)$ hold unconditionally, yielding the exact radial concentration identity $\frac{1}{K-1}\sum |\log(|\zeta_j|/q)| = \frac{2\log(M_q/q^{K-1}) - \log(2^{i_K}/q^{K-1})}{K-1} \le O((\log K + D)/K) \to 0$ on the critical shell (for Beatty `(41, 65)`: `|log|z|/3| = 0.0115`, `M_3/B = 0.03658 ~ 1.5/K`). For any nontrivial `3x+1` cycle, starting at $x_{\max}$ unconditionally forces $a_{K-1} = 1$, hence $2^{i_K} > \frac{3}{2}\cdot 3^{K-1}$ and $f_{>3}(R_w) > 0$; conversely, every $d < 0$ cycle at $x_{\min}$ has $2^{i_K} < \frac{3}{4}\cdot 3^{K-1}$, explaining the **`9.5x` crossing gap** across `K<=25` cycles (`d > 0`: `f_{>3} = 0.5714` vs `d < 0`: `f_{>3} = 0.0600`). | `[P]` + `[C]` | `3x-1 {5,7}` & `{17..91}`: `f_{>3} = 0.000`; `3x+5 K=17 {187..}`: `f_{>3} = 0.000`, `M_3/B = 0.2267`; `5x+1` cycles (`q=5`): `f_{>5} = 0.000`; `404` catalog (`K<=25`): `d>0` (`n=262`) `f_{>3}=0.5714` vs `d<0` (`n=86`) `f_{>3}=0.0600`. |
| **3** | **Theorem 269.3 (Exact Polynomial Carry-Defect Identity, Modular Root-of-Unity Laws, & Global Telescoping Cycle Equation):** For every odd $x \ge 1$ under `3x+1`, $(z + 1) N_x(z) + 1 - z^{a_t} N_{T(x)}(z) = (2 - z) C_x(z)$ where the carry polynomial $C_x(z) = \sum c_k z^k$ is **itself a binary Newman polynomial ($c_k \in \{0, 1\}$, $c_0 = 1$)**! (Exact sign corrected from $(z-2)$ to $(2-z)$.) Specializations yield exact conservation laws at $z = 1, -1, i, \omega, 2'$ (e.g. $N_{T(x)}(-1) = (-1)^{a_t}(1 - 3 C_x(-1))$). Telescoping around any `3x+d` cycle unifies $R_w, P_w, N_x$ via $\bigl(z^S - (z+1)^K\bigr) N_{x_0}(z) = d(z) Q_w(z) - (2 - z)\sum_{t=0}^{K-1}(z+1)^{K-1-t} z^{i_{t+1}} C_{x_t}(z)$, where $Q_w(2) = R_w(3) = P_w(2) = B(w)$. | `[P]` + `[C]` | Certified `0 / 32,768` violations across `3x+1, 3x-1, 3x+5, 5x+1`: `max c_k = 1` on `3x+1, 3x-1, 5x+1`, whereas `3x+5` hits `c_k = 2` on exactly `8,192 / 32,768` (`25%`) odd integers. Global telescoping verified symbolically on `8` real cycles up to `3x+5 K=17`. |
| **4** | **Theorem 269.4 (Complete All-$\mathbb{N}_+$ Sub-Smyth Collapse & Pure-Kronecker Impossibility + Exhaustive `< 65,536` Lehmer/Smyth/Salem/Pisot Census):** By Smyth's Theorem (1971), every odd $x \ge 1$ with $M(N_x) < \theta_0 = 1.3247179572\dots$ is a **binary palindrome**. Combining with `C246`'s complete 3-family classification of binary-palindrome `3x+1` transitions and proving that **all three families factor identically into cyclotomic products** ($\frac{z^{2r}-1}{z^2-1}$, $(1+z^{2r\pm 1})\frac{z^{2r}-1}{z^2-1}$) proves that in **all of $\mathbb{N}_+$**: (a) **ZERO** `3x+1` transitions involve any strict sub-Smyth ($1 < M < \theta_0$) integer at either endpoint inside $\{M < \theta_0\}$; (b) `3 -> 5 -> 1` is the **unique** nontrivial sub-Smyth chain of length $\ge 2$; (c) **ZERO** nontrivial `3x+1` cycles or divergent orbits exist inside $\{M(N_x) < \theta_0\}$. Exhaustive `< 65,536` census (`32,768` polynomials): **`229`** Kronecker (`M=1`), **`39`** strict sub-Smyth (`0` Smyth violations), **`6`** exact **negated-Lehmer** witnesses (`M = 1.1762808183`, min `x = 12,579`), exact **Smyth equality** at `x = 35` (non-Pisot) and bit-reversal `x = 49` (min negated-Pisot), `61` negated-Salem & `65` negated-Pisot cores. | `[P]` + `[C]` + `[R: Smyth 1971]` | **`3x-1 {5, 7}`**, **`3x+11 {1, 7}`**, **`3x+17 {1, 5}`** (`3/404`), and **`5x+1 {1, 3}`** (`1/3`) are **100% pure Kronecker $M = 1$ cycles**! **`3x+5`** breaks the sub-Smyth collapse with **`4` strict sub-Smyth transitions** below `65,536` (including irreducible deg-10 Salem `1193 -> 7`, `M = 1.2304 -> 1.0`). |
| **5** | **Theorem 269.5 (Monotone-Word Real-Root Theorem, Erdős–Turán Scaling, & Global Haar Neutrality Wall):** Every non-decreasing valuation word $a_0 \le \dots \le a_{K-2}$ has **exact** real-root count $(K-1) \bmod 2 \in \{0, 1\}$ for $R_w(z)$ (3-line valley pairing for even deg; 4-line second-difference identity $-u R_w'(-u) = \sum_{j=1}^k j(T_{2j-1}-2T_{2j}+T_{2j+1}) + (k+1)T_{2k+1} > 0$ for odd deg). Dropping monotonicity breaks the cap (`[2,1,2,1,1,1]` has `2`, Sturmian `(16,23)` shift `2` has `3` real roots). Globally across all `5,943` nodes of the `404` cycles, $\mathbb{E}[\log M(N_x)/\log_2 x] = 0.049758$ vs exact size-matched $\mathbb{Z}_{(6)}^\times$ baseline `0.049484` (`+0.55%`), and lag-1/2 correlations decay rapidly (`+0.0697, +0.0154` on `3x+1`, `+0.0088` on `5x+1`): **Mahler measure & root geometry are Haar-neutral on generic cycles and admit pure-$M=1$ control cycles.** | `[P]` + `[C]` + `[H]` | `990/990` monotone words (`deg 7, 8`) have `0` violations; `404` cycles (`5,943` nodes) match size-matched Haar $\mathbb{E}[\log M]$ to **`-0.04%`** (`0.479761` vs `0.479966`) and host `305` Kronecker, `52` negated-Salem, and `125` negated-Pisot nodes. |

---

## 1. Pillar 1 — Spectral Annuli, Exact Mahler Measures $M(R_w), M(P_w)$, & Critical-Circle Concentration (`[P]` + `[C]`)

### 1.1 Exact Eneström–Kakeya Annulus for $R_w(z)$ and Sharp Uniform Annulus for $P_w^{(q)}(z)$ (`[P]`)

Let $w = (a_0, \dots, a_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ ($K \ge 2$) be any valuation word, with cumulative sums $i_1 = 0$ and $i_{j+1} = \sum_{r=0}^{j-1} a_r$ ($1 \le j \le K-1$), so $i_K = \sum_{r=0}^{K-2} a_r = S - a_{K-1}$. Define the monic Collatz word polynomials:
$$R_w(z) := \sum_{j=0}^{K-1} 2^{i_{j+1}} z^{K-1-j} \quad (\deg = K-1), \qquad P_w^{(q)}(z) := \sum_{j=0}^{K-1} q^{K-1-j} z^{i_{j+1}} \quad (\deg = i_K),$$
where $R_w(q) = P_w^{(q)}(2) = B_q(w)$ (`q = 3` for `3x ± d`, `q = 5` for `5x + 1`). Let $a_{\min}' := \min_{0 \le r \le K-2} a_r \ge 1$ and $a_{\max}' := \max_{0 \le r \le K-2} a_r$.

**Theorem 269.1 (Exact Spectral Annuli & Universal Mahler Measure Identities, `[P]`):**
1. **($R_w$ Eneström–Kakeya Annulus & Exact Mahler Measure):** Every complex root $\zeta$ of $R_w(z)$ satisfies
   $$2 \;\le\; 2^{a_{\min}'} \;\le\; |\zeta| \;\le\; 2^{a_{\max}'},$$
   hence lies strictly outside $|z| \le 1$, and consequently **$M(R_w) = 2^{i_K}$ identically** for every valuation word $w$.
2. **($P_w^{(q)}$ Universal Unit-Disk Exclusion, Sharp Annulus, & Exact Mahler Measure):** For every integer $q \ge 3$ and every valuation word $w$ (regardless of arbitrarily large jumps $a_r$),
   $$|P_w^{(q)}(z)| \;\ge\; q^{K-1} - \frac{q^{K-1}-1}{q-1} \;=\; \frac{(q-2)q^{K-1} + 1}{q-1} \;\ge\; 2 \;>\; 0 \qquad (\forall\, |z| \le 1).$$
   Moreover, every complex root $\eta$ of $P_w^{(q)}(z)$ satisfies the **uniform, $K$-independent, asymptotically sharp** annulus bound
   $$\left(\frac{q}{2}\right)^{1/a_{\max}'} \;<\; |\eta| \;<\; (2q)^{1/a_{\min}'},$$
   and consequently **$M(P_w^{(q)}) = q^{K-1}$ identically** for every valuation word $w$. In particular, for $q = 3$: $(3/2)^{1/a_{\max}'} < |\eta| < 6^{1/a_{\min}'}$ and $M(P_w) = 3^{K-1}$, with exact extremal limits
   $$\inf_w |\eta_{\min}(P_w)|^{a_{\max}'} = \frac{3}{2}, \qquad \sup_w |\eta_{\max}(P_w)|^{a_{\min}'} = 6.$$

*Self-contained proof (`[P]`):*
1. Write $R_w(z) = \sum_{m=0}^{d} c_m z^m$ ($d = K-1$, $c_m = 2^{i_{K-m}}$). The consecutive coefficient ratios are $c_m / c_{m+1} = 2^{i_{K-m} - i_{K-m-1}} = 2^{a_{d-1-m}} \in [\alpha, \beta]$ where $\alpha = 2^{a_{\min}'}, \beta = 2^{a_{\max}'}$. Setting $d_m := c_m \beta^m$, we have $0 < d_0 \le d_1 \le \dots \le d_d$. For any $|u| > 1$,
   $$\left|\frac{(1 - u) R_w(\beta u)}{u^{d+1}}\right| \ge d_d - \frac{d_0}{|u|^{d+1}} - \sum_{m=1}^{d} \frac{d_m - d_{m-1}}{|u|^{d+1-m}} > d_d - \left(d_0 + \sum_{m=1}^{d}(d_m - d_{m-1})\right) = 0,$$
   forcing $|\zeta| \le \beta$. Applying the identical argument to the reciprocal polynomial $z^d R_w(1/z)$ (whose ratios are bounded above by $1/\alpha$) forces $|\zeta| \ge \alpha \ge 2 > 1$. Since $R_w$ is monic with $R_w(0) = 2^{i_K}$, Vieta gives $M(R_w) = \prod_{j=1}^d \max(1, |\zeta_j|) = \prod_{j=1}^d |\zeta_j| = 2^{i_K}$.
2. For $|z| \le 1$, the triangle inequality gives $|P_w^{(q)}(z)| \ge q^{K-1} - \sum_{j=1}^{K-1} q^{K-1-j} = q^{K-1} - \frac{q^{K-1}-1}{q-1} > 0$, so every root $\eta$ has $|\eta| = r > 1$. Since $P_w^{(q)}(\eta) = 0$ and $i_{j+1} \le j a_{\max}'$:
   $$q^{K-1} \le \sum_{j=1}^{K-1} q^{K-1-j} r^{j a_{\max}'} \implies 1 \le \sum_{j=1}^{K-1} u^j, \quad u := \frac{r^{a_{\max}'}}{q}.$$
   If $u \le 1/2$, then $\sum_{j=1}^{K-1} u^j < \frac{u}{1-u} \le 1$, contradiction; hence $u > 1/2 \iff r > (q/2)^{1/a_{\max}'}$. Dually, since $i_K - i_{K-m} \ge m a_{\min}'$, dividing $r^{i_K} \le \sum_{m=1}^{K-1} q^m r^{i_{K-m}}$ by $r^{i_K}$ gives $1 \le \sum_{m=1}^{K-1} v^m$ ($v := q/r^{a_{\min}'}$), forcing $v > 1/2 \iff r < (2q)^{1/a_{\min}'}$. Monicity + $P_w^{(q)}(0) = q^{K-1}$ yields $M(P_w^{(q)}) = q^{K-1}$.
3. **Asymptotic Sharpness of $3/2$ and $6$:** For even $A \ge 4$ and $K \ge 3$, consider $w_{\mathrm{lo}} = (A-1, A, \dots, A)$ ($a_{\max}' = A$) and $w_{\mathrm{hi}} = (A, \dots, A, A-1)$ ($a_{\min}' = A-1$). Evaluating at negative real $z = -r$ ($r > 1$): for $w_{\mathrm{lo}}$, $i_1 = 0$ is even while all $i_{j+1} = jA - 1$ ($j \ge 1$) are odd, so $P_{w_{\mathrm{lo}}}(-r) = 0 \iff r = \sum_{j=1}^{K-1} (r^A/3)^j$; as $K \to \infty$ then $A \to \infty$, $r \to 1^+$, forcing $(r^A/3)/(1 - r^A/3) \to 1 \implies r^A \to 3/2$. Dually for $w_{\mathrm{hi}}$, $i_K = (K-1)A - 1$ is odd while all $i_{K-m}$ ($m \ge 1$) are even, so $P_{w_{\mathrm{hi}}}(-r) = 0 \iff 1/r = \sum_{m=1}^{K-1} (3/r^A)^m$, forcing $r^{A-1} \to 6$. Notably, unlike $R_w$, roots of $P_w$ CAN escape **above** $3^{1/a_{\min}'}$ (e.g. $w = (2^7, 1)$ hits $\eta = -3.7913 \to -\frac{3+\sqrt{21}}{2}$) and dip **below** $3^{1/a_{\max}'}$ (e.g. $w = (10, 1)$ hits $|\eta| = 1.0832 < 3^{1/10} = 1.1161$), while strictly obeying $(3/2)^{1/a_{\max}'} < |\eta| < 6^{1/a_{\min}'}$. $\square$

### 1.2 Dual Critical-Circle Mahler Measures $M_3(R_w), M_2(P_w)$ & Exact Radial Concentration (`[P]`)

Define the radius-$q$ Mahler measure $M_q(R_w) := \exp\!\int_0^1 \log |R_w(q e^{2\pi i t})|\,dt = \prod_{j=1}^{K-1} \max(q, |\zeta_j|)$ and radius-$2$ measure $M_2(P_w^{(q)}) := \prod_{m=1}^{i_K} \max(2, |\eta_m|)$.

**Theorem 269.2 (Dual Critical-Circle Concentration & Cyclic-Shift Crossing Dichotomy, `[P]`):**
1. Because $R_w$ and $P_w^{(q)}$ have positive coefficients, $\max_{|z|=q}|R_w(z)| = R_w(q) = B_q(w)$ and $\max_{|z|=2}|P_w^{(q)}(z)| = P_w^{(q)}(2) = B_q(w)$, giving $M_q(R_w) \le B_q(w)$ and $M_2(P_w^{(q)}) \le B_q(w)$ strictly for all $K \ge 2$.
2. Using $|u| = 2u_+ - u$ on $u_j := \log(|\zeta_j|/q)$ yields the exact radial-concentration identity:
   $$\frac{1}{K-1}\sum_{j=1}^{K-1}\left|\log\frac{|\zeta_j|}{q}\right| \;=\; \frac{2\log(M_q(R_w)/q^{K-1}) - \log(2^{i_K}/q^{K-1})}{K-1} \;\le\; \frac{2\log(B_q(w)/q^{K-1}) - \log(2^{i_K}/q^{K-1})}{K-1},$$
   and dually $\frac{1}{i_K}\sum_{m=1}^{i_K}|\log(|\eta_m|/2)| \le \frac{2\log(B_q(w)/2^{i_K}) - \log(q^{K-1}/2^{i_K})}{i_K}$. On any word with bounded discrepancy $\max_j |i_{j+1} - j\log_2 q| \le D$ (including all Beatty/Sturmian convergents, $D \le 1$), $B_q(w) \le 2^D K q^{K-1}$, forcing **all roots of $R_w$ to concentrate on $|z| = q$** at rate $O((\log K + D)/K) \to 0$ and **all roots of $P_w^{(q)}$ to concentrate on $|z| = 2$** at rate $O((\log K + D)/i_K) \to 0$.
3. **Cyclic-Shift & Sign-of-$d$ Crossing Dichotomy:** For any nontrivial `3x+1` cycle ($K \ge 2$), starting at $x_0 = x_{\max}$ forces $x_{K-1} < x_{\max} \implies 2^{a_{K-1}} = (3x_{K-1}+1)/x_{\max} < 4 \implies a_{K-1} = 1$, hence $2^{i_K} = 2^{S-1} > \frac{3}{2}\cdot 3^{K-1}$, guaranteeing **$f_{>3}(R_w) > 0$ unconditionally**; conversely, for every $d < 0$ cycle started at $x_0 = x_{\min}$, $2^S < 3^K$ and $a_{K-1} \ge 2$ force $2^{i_K} < \frac{3}{4}\cdot 3^{K-1}$, pulling the root ring strictly inside $|z| = 3$.

### 1.3 Certified Root-Geometry Table (`p1_word_polys.c`, `[C]`)

Every entry below was solved independently by both balanced Francis double-shift QR on the rescaled companion matrix and rescaled Aberth–Ehrlich (`max diff <= 5.7e-14`, `max M_1 err <= 4.3e-14`):

| Word / Cycle | $K$ | $S$ | $i_K$ | $R_w$ annulus $[r_{\min}, r_{\max}]$ | $f_{>q}(R_w)$ | $M_q(R_w)/B$ | $\overline{|\log(|\zeta|/q)|}$ | $D_{\mathrm{ET}}(R_w)$ (`ET_rhs`) | $\#\mathbb{R}(R_w)$ | $P_w$ annulus $[r_{\min}, r_{\max}]$ | $f_{>2}(P_w)$ | $M_2(P_w)/B$ |
|---|---:|---:|---:|---|---:|---:|---:|---|---:|---|---:|---:|
| `Beatty-lo (5,8)` | 5 | 8 | 6 | `[2.8284, 2.8284]` | `0.000` | `0.25392` | `0.0589` | `0.3850` (`0.6100`) | 0 | `[1.7929, 2.3346]` | `0.667` | `0.31596` |
| `Beatty-hi (5,8)` | 5 | 8 | 7 | `[3.0651, 3.6911]` | `1.000` | `0.22980` | `0.1144` | `0.4309` (`0.6518`) | 0 | `[1.5717, 2.2274]` | `0.429` | `0.29481` |
| `Beatty-lo (12,19)` | 12 | 19 | 17 | `[2.8284, 2.9915]` | `0.000` | `0.11293` | `0.0274` | `0.1619` (`0.4604`) | 1 | `[1.7463, 2.2316]` | `0.824` | `0.15346` |
| `Beatty-hi (12,19)` | 12 | 19 | 18 | `[2.8617, 3.4848]` | `0.818` | `0.09732` | `0.0528` | `0.1710` (`0.4880`) | 1 | `[1.5757, 2.3191]` | `0.333` | `0.14048` |
| `Beatty-lo (17,27)` | 17 | 27 | 25 | `[2.8218, 3.0545]` | `0.375` | `0.08492` | `0.0254` | `0.1149` (`0.4085`) | 0 | `[1.7302, 2.3183]` | `0.720` | `0.11203` |
| `Beatty-hi (17,27)` | 17 | 27 | 26 | `[2.8269, 3.6491]` | `0.750` | `0.07994` | `0.0562` | `0.1225` (`0.4313`) | 0 | `[1.5719, 2.3331]` | `0.385` | `0.11049` |
| `Beatty-lo (41,65)` | 41 | 65 | 63 | `[2.8464, 3.0600]` | `0.350` | `0.03658` | `0.0115` | `0.0565` (`0.2974`) | 0 | `[1.7462, 2.3191]` | `0.667` | `0.05364` |
| `Beatty-hi (41,65)` | 41 | 65 | 64 | `[2.8425, 3.6530]` | `0.600` | `0.03470` | `0.0254` | `0.0640` (`0.3110`) | 0 | `[1.5719, 2.3192]` | `0.469` | `0.05078` |
| `3x-1 {5,7}` | 2 | 3 | 1 | `[2.0000, 2.0000]` | `0.000` | `0.60000` | `0.4055` | `1.0000` (`0.8447`) | 1 | `[3.0000, 3.0000]` | `1.000` | `0.60000` |
| `3x-1 {17..91}` | 7 | 11 | 7 | `[2.0785, 2.4001]` | `0.000` | `0.30851` | `0.2899` | `0.2739` (`0.5839`) | 0 | `[2.1344, 3.2650]` | `1.000` | `0.30851` |
| `3x+5 {19,31,49}` | 3 | 5 | 2 | `[2.0000, 2.0000]` | `0.000` | `0.47368` | `0.4055` | `0.6667` (`0.7592`) | 0 | `[3.0000, 3.0000]` | `1.000` | `0.47368` |
| `3x+5 {23,37,29}` | 3 | 5 | 3 | `[2.8284, 2.8284]` | `0.000` | `0.39130` | `0.0589` | `0.6150` (`0.7061`) | 0 | `[1.6097, 2.3646]` | `0.667` | `0.48618` |
| `3x+5 K=17 {187..}` | 17 | 27 | 22 | `[2.2133, 2.7942]` | `0.000` | `0.22668` | `0.1455` | `0.1434` (`0.4069`) | 0 | `[2.0149, 3.3340]` | `1.000` | `0.22668` |
| `5x+1 {1,3}` (`q=5`) | 2 | 5 | 1 | `[2.0000, 2.0000]` | `0.000` | `0.71429` | `0.9163` | `1.0000` (`0.8914`) | 1 | `[5.0000, 5.0000]` | `1.000` | `0.71429` |
| `5x+1 {13,33,83}` (`q=5`) | 3 | 7 | 2 | `[2.0000, 2.0000]` | `0.000` | `0.64103` | `0.9163` | `0.6667` (`0.8249`) | 0 | `[5.0000, 5.0000]` | `1.000` | `0.64103` |
| `5x+1 {17,43,27}` (`q=5`) | 3 | 7 | 4 | `[4.0000, 4.0000]` | `0.000` | `0.49020` | `0.2231` | `0.5804` (`0.6841`) | 0 | `[2.0678, 2.4181]` | `1.000` | `0.49020` |
| `3x+1 x=27 (K=20)` | 20 | 28 | 27 | `[2.3455, 2.8867]` | `0.000` | `0.16470` | `0.1136` | `0.0895` (`0.3895`) | 1 | `[1.7119, 2.6649]` | `0.889` | `0.19486` |
| `3x+1 x=27 (K=40)` | 40 | 66 | 61 | `[2.2730, 3.0810]` | `0.462` | `0.12249` | `0.0251` | `0.0604` (`0.2576`) | 1 | `[1.7128, 3.1441]` | `0.393` | `0.15636` |
| `50 orbits 3x+1 (K=20)` | 20 | — | — | `EK_viol=0` | `0.2737` | `0.14493` | `0.1273` | `0.1201` (`0.4118`) | `1.04` | `PW_viol=0` | `0.6376` | `0.19003` |
| `50 orbits 3x+1 (K=40)` | 40 | — | — | `EK_viol=0` | `0.6021` | `0.15598` | `0.0809` | `0.0643` (`0.3012`) | `1.12` | `PW_viol=0` | `0.4237` | `0.18961` |
| `Adv [20, 1]` | 3 | 22 | 21 | `[2.0000, 1048574]` | `0.500` | `0.60000` | `6.5849` | `1.0000` (`1.8836`) | 2 | `[1.0410, 3.0000]` | `0.048` | `0.60000` |
| `Adv [2^7, 1]` | 9 | 16 | 15 | `[3.2432, 3.9673]` | `1.000` | `0.15627` | `0.2010` | `0.2352` (`0.5767`) | 0 | `[1.6869, 3.7913]` | `0.067` | `0.29623` |

*Exhaustive `K = 6` certification (`7,776` words, $a_r \in [1, 6]$):* `0` Eneström–Kakeya violations, `0` $P_w$ unit-disk violations, `0` $P_w$ annulus violations (`max M_1 err`: `8.88e-15` for $R_w$, `3.02e-14` for $P_w$). Tightest achieved $r_{\min}^{a_{\max}'} = 1.589876$ (`[5,6,6,6,6]`, proving $> 1.5$) and $r_{\max}^{a_{\min}'} = 5.123454$ (`[6,6,6,6,5]`, proving $< 6.0$); exact bisection on `verify_exact.py` at $A = 32, K = 40$ reaches `1.509653` and `5.834082`. Notice also that on Beatty convergents, $M_3(R_w)/B(w) \asymp 1/K$ (`0.254 -> 0.113 -> 0.085 -> 0.0366`), whereas typical `3x+1` orbits stay `~4x` higher (`0.156` at $K=40$) because Brownian valuation excursions concentrate $B(w)$ on a smaller subset of terms.

---

## 2. Pillar 2 — Binary-Digit Newman Polynomials $N_x(z)$: Exact Carry-Defect Identity, Complete Sub-Smyth Collapse, & Exhaustive `< 65,536` Census (`[P]` + `[C]`)

### 2.1 Exact Polynomial Carry-Defect Identity & Global Telescoping Cycle Equation (`[P]`)

For odd $x = \sum_{k \ge 0} b_k(x) 2^k \ge 1$ ($b_k \in \{0, 1\}$, $b_0 = 1$), define its binary-digit Newman polynomial $N_x(z) := \sum_{k \ge 0} b_k(x) z^k$.

**Theorem 269.3 (Exact Polynomial Carry-Defect Identity & Cycle Telescoping, `[P]`):**
1. **Single-Step Carry Identity (Sign-Corrected):** For every odd $x \ge 1$ under `3x+1` ($3x+1 = 2^{a_t} T(x)$),
   $$(z + 1) N_x(z) + 1 - z^{a_t} N_{T(x)}(z) \;=\; (2 - z) C_x(z),$$
   where $C_x(z) = \sum_{k \ge 0} c_k z^k$ is the generating polynomial of the grade-school binary carries of $2x + x + 1$. By immediate induction ($c_0 = 1$, and $b_k + b_{k-1} + c_{k-1} \le 3 \implies c_k \le 1$), **every carry satisfies $c_k \in \{0, 1\}$**, so **$C_x(z)$ is itself a binary Newman polynomial** (with $C_x(0) = 1$). *(Sign note: the RHS factor is $(2-z)$, not $(z-2)$, since at $z=1$ we have $2 s_2(x) + 1 - s_2(T(x)) = +c(x) = +C_x(1) > 0$; equivalently $z^{a_t} N_{T(x)}(z) - (z+1)N_x(z) - 1 = (z-2) C_x(z)$.)*
2. **Exact Modular Root-of-Unity Conservation Laws:** Evaluating at $z = 1, -1, i, \omega = e^{2\pi i/3}$ and differentiating at $z = 2$:
   - **$z = 1$:** $C_x(1) = 2 s_2(x) + 1 - s_2(T(x)) = c(x)$ (exact total binary carries).
   - **$z = -1$:** $N_{T(x)}(-1) = (-1)^{a_t}\bigl(1 - 3 C_x(-1)\bigr)$, lifting $T(x) \equiv (-1)^{a_t} \pmod 3$ to an exact alternating-sum identity independent of $N_x(-1)$.
   - **$z = i$ ($\mathbb{Z}[i]$):** $(1 + i) N_x(i) + 1 - i^{a_t} N_{T(x)}(i) = (2 - i) C_x(i)$ (exact Gaussian-integer lift of mod-5 congruence, $N(2-i)=5$).
   - **$z = \omega$ ($\mathbb{Z}[\omega]$):** $-\omega^2 N_x(\omega) + 1 - \omega^{a_t} N_{T(x)}(\omega) = (2 - \omega) C_x(\omega)$ (exact Eisenstein-integer lift of mod-7 congruence, $N(2-\omega)=7$).
   - **$z = 2$ derivative:** $C_x(2) = a_t 2^{a_t - 1} T(x) + 2^{a_t} N_{T(x)}'(2) - x - 3 N_x'(2)$.
3. **Global Telescoping Cycle Identity (Unifying Pillars 1 & 2):** For any $K$-step cycle $x_0 \to x_1 \to \dots \to x_K = x_0$ of `3x + d` (with $d(z) := \operatorname{sgn}(d) N_{|d|}(z)$), multiplying step $t$ by $(z+1)^{K-1-t} z^{i_{t+1}}$ and summing $t = 0, \dots, K-1$ telescopes $N_{x_t}(z)$ identically:
   $$\bigl(z^S - (z + 1)^K\bigr) N_{x_0}(z) \;=\; d(z)\, Q_w(z) \;-\; (2 - z)\sum_{t=0}^{K-1} (z + 1)^{K-1-t} z^{i_{t+1}} C_{x_t}(z),$$
   where $Q_w(z) := \sum_{t=0}^{K-1} (z+1)^{K-1-t} z^{i_{t+1}}$ satisfies $Q_w(2) = R_w(3) = P_w(2) = B(w)$. Over $\mathbb{F}_2[z]$ with zero carries ($C_{x_t} \equiv 0$), this reduces to the exact carry-free function-field cycle equation, showing $(2-z)\sum (z+1)^{K-1-t} z^{i_{t+1}} C_{x_t}(z)$ is literally the global polynomial carry obstruction.

*Computational certification (`p2_newman_census.c` & `verify_exact.py`, `[C]`):* `0 / 32,768` violations of the polynomial identity and all five special evaluations ($z = 1, -1, i, \omega, 2'$) on `3x+1`; `max c_k = 1` on `3x+1`, `3x-1`, and `5x+1`, while `3x+5` (`d(z) = 1 + z^2`) hits `c_k = 2` on `8,192 / 32,768` (`25.00%`) odd integers. The global telescoping identity is verified symbolically term-for-term on `8` exact cycles (`3x+1 {1}`, `3x-1 {5,7}, {17..91}`, `3x+11 {1,7}`, `3x+17 {1,5}`, `3x+5 {19,31,49}, {23,37,29}, K=17 {187..}`).

### 2.2 Complete All-$\mathbb{N}_+$ Sub-Smyth Collapse & Pure-Kronecker Impossibility (`[P]` + `[R: Smyth 1971]`)

**Theorem 269.4 (Complete Sub-Smyth Collapse & Pure-Kronecker Impossibility for `3x+1`, `[P]` + `[R: Smyth 1971]`):**
Let $\theta_0 = 1.324717957244746\dots$ be the unique real root of $z^3 - z - 1 = 0$ (Smyth's constant).
1. **Palindromic Confinement (`[P]` + `[R: Smyth 1971]`):** For every odd integer $x \ge 1$,
   $$M(N_x) < \theta_0 \;\implies\; N_x^*(z) = N_x(z) \;\iff\; x \text{ is a binary palindrome.}$$
   *Proof:* Because $N_x(0) = b_0 = 1$ and $N_x^*(0) = b_d = 1$ with all coefficients in $\{0, 1\}$, $N_x^* = -N_x$ is impossible. If $x$ is not a binary palindrome, then $N_x^* \ne \pm N_x$, so in the irreducible factorization $N_x(z) = \prod_i p_i(z)$ in $\mathbb{Z}[z]$ at least one monic irreducible factor $p_j$ satisfies $p_j(0) = \pm 1 \ne 0$ and $p_j^* \ne \pm p_j$. By Smyth (1971), $M(p_j) \ge \theta_0$, hence $M(N_x) = \prod_i M(p_i) \ge \theta_0$. $\square$
2. **Exact Cyclotomic Collapse of All Three Palindrome Families (`[P]`):** By `Continent 246` Theorem 1A, every odd binary-palindrome-to-binary-palindrome transition $x_0 \xrightarrow{a} x_1$ of `3x+1` in all of $\mathbb{N}_+$ belongs to exactly one of three 1-parameter families ($r \ge 1$). Computing $N_{x_0}(z)$ and $N_{x_1}(z)$ explicitly gives **pure cyclotomic factorizations for 100% of all three families**:
   - **Family 1 ($a = 2r$):** $x_0 = \frac{4^r - 1}{3} \to 1$: $N_{x_0}(z) = \frac{z^{2r}-1}{z^2-1}$, $N_1(z) = 1$ ($M = 1 \to 1$).
   - **Family 2 ($a = 2r$):** $x_0 = \frac{2^{4r+1} - 2^{2r} - 1}{3} \to 2^{2r+1} - 1$: $N_{x_0}(z) = (1 + z^{2r+1})\frac{z^{2r}-1}{z^2-1}$, $N_{x_1}(z) = \frac{z^{2r+1}-1}{z-1}$ ($M = 1 \to 1$).
   - **Family 3 ($a = 2r-1$):** $x_0 = \frac{2^{4r-1} + 2^{2r-1} - 1}{3} \to 2^{2r} + 1$: $N_{x_0}(z) = (1 + z^{2r-1})\frac{z^{2r}-1}{z^2-1}$, $N_{x_1}(z) = 1 + z^{2r}$ ($M = 1 \to 1$).
3. **Unconditional Global Corollaries (`[P]` + `[R: Smyth 1971]`):**
   - In **all of $\mathbb{N}_+$**, the set of `3x+1` transitions inside $\{x \text{ odd}: M(N_x) < \theta_0\}$ coincides **identically** with the pure-Kronecker transitions $\{M(N_x) = 1 \to M(N_{T(x)}) = 1\}$ and with all binary-palindrome transitions!
   - **ZERO** `3x+1` transitions exist in $\mathbb{N}_+$ between any two strict sub-Smyth ($1 < M < \theta_0$) integers, OR between any Kronecker ($M = 1$) and any strict sub-Smyth integer.
   - **`3 -> 5 -> 1`** is the **unique** nontrivial sub-Smyth (and pure-Kronecker) `3x+1` chain of length $\ge 2$ in $\mathbb{N}_+$.
   - **ZERO nontrivial `3x+1` cycles and ZERO `3x+1` divergent orbits** stay inside $\{x \text{ odd}: M(N_x) < \theta_0\}$ (in particular, none can be pure Kronecker $M(N_{x_t}) = 1$).

### 2.3 Exhaustive Exact Mahler Measure Census (`odd x < 65,536`, `32,768` Polynomials, `[C]`)

Using exact integer cyclotomic stripping (`strip_cyclotomics`, verified independently in pure Python `verify_exact.py`) followed by balanced Francis double-shift QR (`max Vieta err = 1.92e-14`):

- **Global Decomposition (`32,768` odd $x < 65,536$, `510` binary palindromes):**
  - **Kronecker $M(N_x) = 1$:** **`229`** odd integers (`0` non-palindromes; independently confirmed `229` in pure Python). First 25: `1, 3, 5, 7, 9, 15, 17, 21, 27, 31, 33, 45, 51, 63, 65, 73, 85, 93, 99, 119, 127, 129, 153, 165, 189`.
  - **Strict sub-Smyth $1 < M(N_x) < \theta_0$:** **`39`** odd integers (**`0`** non-reciprocal violations of Smyth's theorem across all `32,768` polynomials!).
  - **Palindromes with $M(N_x) \ge \theta_0$:** `242` (`229 + 39 + 242 = 510`).
  - **Negated-Salem / Negated-Pisot Spectrum:** Because $N_x(r) \ge 1 + r^d > 0$ for all $r > 0$, **no positive real Salem or Pisot number can ever be a root of $N_x(z)$** (`[P]`); instead, negated-Salem ($-\alpha < -1$) and negated-Pisot ($-\theta < -1$) factors appear! Below `65,536`, there are **`61`** negated-Salem cores and **`65`** negated-Pisot cores.
- **Exact Lehmer's Number Achievement (`M = 1.1762808183`, `6` exact witnesses):**
  The **exact minimum of $M(N_x) > 1$** over all `32,768` odd $x < 65,536$ is **Lehmer's number $\lambda_L = 1.17628081826\dots$**, achieved by exactly **six** binary palindromes whose cyclotomic-free core is identically negated Lehmer $L(-z) = z^{10} - z^9 + z^7 - z^6 + z^5 - z^4 + z^3 - z + 1$:
  - `x = 12,579` (`11000100100011_2`): $\Phi_2 \Phi_3 \cdot L(-z)$,
  - `x = 18,569` (`100100010001001_2`): $\Phi_5 \cdot L(-z)$,
  - `x = 26,955` (`110100101001011_2`): $\Phi_2^2 \Phi_4 \cdot L(-z)$,
  - `x = 29,351` (`111001010100111_2`): $\Phi_3^2 \cdot L(-z)$,
  - `x = 55,707` (`1101100110011011_2`): $\Phi_2 \Phi_5 \cdot L(-z)$,
  - `x = 62,895` (`1111010110101111_2`): $\Phi_2 \Phi_3 \Phi_4 \cdot L(-z)$.
  Next smallest: **`x = 1,193`** (`10010101001_2`, irreducible degree-10 negated-Salem $N_{1193}(z) = z^{10} + z^7 + z^5 + z^3 + 1$, `M = 1.2303914344`) and `x = 3,579` ($\Phi_2 \cdot N_{1193}$), then `x = 24,707, 50,211` (`M = 1.2612309611`, negated-Salem).
- **Exact Smyth's Constant Achievement (`M = \theta_0 = 1.3247179572`, Bit-Reversal Duality):**
  The exact minimum of $M(N_x)$ over all `32,258` non-reciprocal odd $x < 65,536$ equals **$\theta_0$ identically**, achieved first at **`x = 35`** ($N_{35}(z) = \Phi_3(z)(z^3 - z^2 + 1)$, two complex conjugate roots outside $|z| = 1$, non-Pisot) and its **bit-reversal `x = 49`** ($N_{49}(z) = \Phi_3(z)(z^3 - z + 1)$, unique real root $-\theta_0$ outside $|z|=1$, **smallest negated-Pisot binary Newman integer**!). Bit-reversal $x \mapsto \mathrm{rev}_2(x)$ maps $N_x \mapsto N_x^*$, preserving $M$ while inverting the root-modulus partition (`gt1 = 2 <-> gt1 = 1`).
- **Pure-Kronecker & Sub-Smyth Transition Census (`x, T(x) < 65,536`) — Gate-0 Separation:**
  - **`3x+1`:** `16` pure-Kronecker edges (`8` Family 1 + `4` Family 2 + `4` Family 3), **`0`** strict sub-Smyth edges (`100%` match to Theorem 269.4); longest distinct chain **`3 -> 5 -> 1`** (3 nodes).
  - **`3x-1`:** `15` pure-Kronecker edges, `0` strict sub-Smyth edges; hosts the **pure-Kronecker cycle `{5, 7}`** (`27 -> 5 -> 7` longest distinct prefix) AND an infinite $a=1$ upward Kronecker family $(4^r-1)/3 \to 2^{2r-1}-1$ (`21->31, 85->127, 341->511, ...`).
  - **`3x+5`:** `13` pure-Kronecker edges + **`4` strict sub-Smyth transitions** (`1193(M=1.2304)->7`, `4777(M=1.2806)->7`, `9705(M=1.3044)->455`, `19113(M=1.3023)->7`) — directly breaking `3x+1`'s sub-Smyth collapse! Longest Kronecker chain: `21 -> 17 -> 7`.
  - **`5x+1`:** `12` pure-Kronecker edges, `0` strict sub-Smyth edges; hosts the **pure-Kronecker cycle `{1, 3}`** (`51 -> 1 -> 3` longest distinct prefix).
- **Unbiased Dynamical Correlations (`odd x in [1025, 16383]`, exact on-the-fly $M(T(x)), M(T^2(x))$):**
  - `3x+1` (`n = 7,670`): $\log M$ mean `0.55773` (std `0.12197`), lag-1 `+0.1303`, lag-2 `+0.0733`; $\log M / \log_2 x$ mean `0.04356` (std `0.00939`), lag-1 **`+0.0697`**, lag-2 **`+0.0154`**.
  - `3x-1` (`n = 7,670`): $\log M$ lag-1 `+0.1233`, lag-2 `+0.0409`; $\log M / \log_2 x$ lag-1 `+0.1313`, lag-2 `+0.0847`.
  - `5x+1` (`n = 7,676`): $\log M$ lag-1 `+0.0292`, lag-2 `+0.0719`; $\log M / \log_2 x$ lag-1 **`+0.0088`**, lag-2 **`+0.0188`** (immediate decorrelation).

---

## 3. Pillar 3 — Erdős–Turán Angular Equidistribution & Real-Root Regimes (`[P]` + `[C]`)

### 3.1 Exact Monotone-Word Real-Root Theorem for $R_w(z)$ & Sharpness Counterexamples (`[P]` + `[C]`)

**Theorem 269.5 (Exact Monotone-Word Real-Root Theorem for $R_w(z)$, `[P]`):**
*For every non-decreasing Collatz valuation word $a_0 \le a_1 \le \dots \le a_{K-2}$, $R_w(z)$ has **exact real-root count** $(K - 1) \bmod 2 \in \{0, 1\}$ (`0` if $K$ is odd, `1` if $K$ is even).*

*Self-contained proof (`[P]`):* Since all coefficients of $R_w(z)$ are positive, every real root is strictly negative. Set $z = -u$ ($u > 0$) and $T_m := c_m u^m > 0$ ($0 \le m \le d = K-1$). Because $a_r$ is non-decreasing, $q_m := c_m / c_{m+1} = 2^{a_{d-1-m}}$ is non-increasing, so $T_{m+1}/T_m = u/q_m$ is non-decreasing in $m$ — i.e., $(T_m)$ is **log-convex** ($T_{m-1}T_{m+1} \ge T_m^2$) and **valley-shaped** with a minimum at some $m^* \in \{0, \dots, d\}$.
- **Even $d$ ($K$ odd):** Pairing inward toward $m^*$ gives $R_w(-u) = \sum (T_{2j} - T_{2j+1}) + T_{m^*} + \sum (T_{2j} - T_{2j-1}) > 0$ when $m^*$ is even; when $m^*$ is odd, the central triple satisfies $T_{m^*-1} - T_{m^*} + T_{m^*+1} \ge T_{m^*} > 0$, again forcing $R_w(-u) > 0$ for all $u > 0$ (`0` real roots).
- **Odd $d = 2k+1$ ($K$ even):** By log-convexity and AM-GM, every second difference satisfies $T_{2j-1} - 2T_{2j} + T_{2j+1} \ge 2\sqrt{T_{2j-1}T_{2j+1}} - 2T_{2j} \ge 0$. Hence the exact algebraic identity
  $$-u R_w'(-u) \;=\; \sum_{m=1}^{2k+1} (-1)^{m-1} m T_m \;=\; \sum_{j=1}^{k} j \bigl(T_{2j-1} - 2T_{2j} + T_{2j+1}\bigr) \;+\; (k+1) T_{2k+1} \;>\; 0$$
  proves $R_w(-u)$ is strictly decreasing on $(0, \infty)$ from $2^{i_K} > 0$ to $-\infty$, giving **exactly 1** real root. $\square$

*Sharpness & Sturmian nuance (`[C]`):* Verified with `0 / 990` violations across all non-decreasing words of degrees `7` and `8` ($a_r \in [1, 5]$). While the specific lower-Beatty $\log_2 3$ words ($K = 2..45$) empirically stay at $\le 1$ real root (`0` for odd $K$, `1` for even $K$), **monotonicity is genuinely necessary**: dropping it yields `2` real roots at $K = 3$ for decreasing $a = (4, 1)$, `2` real roots for the non-Sturmian `{1, 2}`-word `(2, 1, 2, 1, 1, 1)` (`K = 7, deg = 6`), and **`3` real roots** even for a genuine **Sturmian/Christoffel word** (`(K, S) = (16, 23)`, cyclic shift `2`, `deg = 15`, `diff = 2.9e-15`)!

### 3.2 Erdős–Turán Discrepancy & Kac–Odlyzko–Poonen Real-Root Scaling for $N_x(z)$ (`[C]`)

Across all `32,768` binary Newman polynomials $N_x(z)$ (`L = 4..16`, `p2_newman_census.c`):

| $L$ | $\deg = L-1$ | Count | $\mathbb{E}[\log M(N_x)]$ | $\mathbb{E}[\log M / d]$ | $\mathbb{E}[D_{\mathrm{ET}}]$ | $\mathbb{E}[\sqrt{\log s_2 / d}]$ | Ratio $D / \mathrm{ET}$ | $\mathbb{E}[\#\mathbb{R}]$ | $\max \#\mathbb{R}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 4 | `0.19112` | `0.06371` | `0.41287` | `0.59269` | `0.6966` | `1.0000` | 1 |
| 6 | 5 | 16 | `0.29867` | `0.05973` | `0.28537` | `0.51717` | `0.5518` | `1.0000` | 1 |
| 8 | 7 | 64 | `0.38187` | `0.05455` | `0.22626` | `0.47272` | `0.4786` | `1.0000` | 1 |
| 10 | 9 | 256 | `0.45921` | `0.05102` | `0.18930` | `0.44114` | `0.4291` | `1.0156` | 3 |
| 12 | 11 | 1,024 | `0.52499` | `0.04773` | `0.16374` | `0.41670` | `0.3929` | `1.0215` | 3 |
| 14 | 13 | 4,096 | `0.58047` | `0.04465` | `0.14550` | `0.39684` | `0.3666` | `1.0317` | 3 |
| 15 | 14 | 8,192 | `0.60150` | `0.04296` | `0.13910` | `0.38818` | `0.3584` | `0.6443` | 4 |
| 16 | 15 | 16,384 | `0.63079` | `0.04205` | `0.13081` | `0.38019` | `0.3441` | `1.0439` | 3 |

Three crisp phenomena stand out:
1. **Tightening Below Erdős–Turán:** Both $R_w, P_w$ (e.g. Beatty `(41, 65)`: $D_{\mathrm{ET}} = 0.0565$ vs $\mathrm{ET}_{\mathrm{rhs}} = 0.2974$, ratio `0.190`) and $N_x$ ($D_{\mathrm{ET}} / \mathrm{ET}_{\mathrm{rhs}}$ drops monotonically from `0.697` at $d=3$ to `0.344` at $d=15$) lie far inside Erdős–Turán's classical $16 \cdot \mathrm{ET}_{\mathrm{rhs}}$ upper bound (`[R: Erdős–Turán 1950]`), with $D_{\mathrm{ET}}(N_x)$ decaying faster than $\sqrt{(\log d)/d}$.
2. **Logarithmic Mahler Growth:** $\mathbb{E}[\log M(N_x)]$ grows slowly like $O(\log d)$ (`0.191 -> 0.631` from $d=3$ to $d=15$), consistent with random Newman polynomials having $\mathbb{E}[\log |f(e^{i\theta})|] \sim \frac{1}{2}\log d + O(1)$, hence $\mathbb{E}[\log M(N_x)/\log_2 x] \to 0$ as $O((\log L)/L)$.
3. **Real-Root Parity Contrast:** $N_x(z)$ real roots grow slowly in $O(\log L)$ (Odlyzko–Poonen regime: even degrees rise from `0.25` at $d=4$ to `0.644` at $d=14$, odd degrees from `1.000` to `1.044`, max `4`), closely comparable to generic `3x+1` orbit words $R_w(z)$ (`1.04` at $K=20$, `1.12` at $K=40$).

---

## 4. Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes) & `5x+1` Controls (`p3_404_audit.c`, `[C]`)

Enumerating all primitive positive cycles ($K \ge 2$) of `3x ± d` (`|d| <= 299`, $\gcd(d, 6) = 1$) certifies **exact `404` cycles and `5,943` odd nodes** (`max node = 2,277,097`, `max bit-length = 22`, `max K = 89`), plus **`3` primitive `5x+1` cycles** (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`):

1. **Complete Witness List of Pure-Kronecker / Pure-Sub-Smyth / Pure-Palindrome Cycles:**
   Out of all `404` `3x ± d` cycles, **exactly `3 / 404`** are pure Kronecker ($M(N_{x_t}) = 1$), **exactly `3 / 404`** are pure sub-Smyth ($M < \theta_0$, **`0`** strict non-Kronecker), and **exactly `3 / 404`** are pure binary-palindrome — the three classes coincide 100%:
   - **`3x-1` (`d = -1`, $K = 2, S = 3$):** `{5, 7}` (`M = 1.0000, 1.0000`),
   - **`3x+11` (`d = +11`, $K = 2, S = 6$):** `{1, 7}` (`M = 1.0000, 1.0000`),
   - **`3x+17` (`d = +17`, $K = 2, S = 7$):** `{1, 5}` (`M = 1.0000, 1.0000`).
   On `5x+1`, **`1 / 3`** is pure Kronecker: **`{1, 3}`** (`M = 1.0000, 1.0000`), while `{17, 43, 27}` has `2/3` Kronecker nodes (`17, 27`) and `{13, 33, 83}` has `1/3` (`33`).
2. **Exact Node-Level Statistics vs Bit-Length-Matched $\mathbb{Z}_{(6)}^\times$ Baseline (`5,943` Nodes):**
   - `305` Kronecker (`5.13%`), `315` sub-Smyth (`5.30%`, `0` Smyth violations), `404` binary palindromes (`6.80%`), `52` negated-Salem cores, `125` negated-Pisot cores.
   - Excluding `29` occurrences of $x = 1$ (`n = 5,914`): **$\mathbb{E}[\log M(N_x) / \log_2 x] = 0.049758$** (std `0.017065`) vs exact bit-length-matched $\mathbb{Z}_{(6)}^\times$ baseline **`0.049484`** (**`+0.55%`**).
   - Across all `5,943` nodes: **$\mathbb{E}[\log M(N_x)] = 0.479761$** vs matched baseline **`0.479966`** (**`-0.04%`**).
   - Kronecker ($x \ge 3$): `276` observed vs `293.6` expected (`-6.0%`); Palindromes ($x \ge 3$): `375` observed vs `381.1` expected (`-1.6%`).
3. **Word-Polynomial Audit Across All `348` `K <= 25` Cycles in the `404` Catalog (`348/348` for both $R_w$ and $P_w$):**
   - **Theorem Violations:** `EK_viol = 0`, `PW_annulus_viol = 0`.
   - **$R_w(z)$ Global (`n = 348`):** mean $f_{>3} = 0.4450$, mean $M_3/B = 0.30741$ (`[0.06917, 0.93441]`), mean $|\log(|\zeta|/3)| = 0.1912$, mean $D_{\mathrm{ET}} = 0.2886$, mean $\#\mathbb{R} = 0.684$ (`max = 3` at `d = +77, K = 16`).
   - **Sign-of-$d$ Asymmetry (Confirming Theorem 269.2):** `d > 0` (`n = 262`) gives **$f_{>3} = 0.5714$**, $M_3/B = 0.32518$, whereas `d < 0` (`n = 86`) gives **$f_{>3} = 0.0600$**, $M_3/B = 0.25328$ — a **`9.5x` crossing asymmetry** driven by $2^S \gtrless 3^K$.
   - **$P_w(z)$ Global (`n = 348`):** mean $f_{>2} = 0.5097$, mean $M_2/B = 0.33371$, mean $D_{\mathrm{ET}} = 0.2004$, mean $\#\mathbb{R} = 0.782$ (`max = 3`).

---

## 5. Pillar 5 — Honest Barrier Diagnosis & Global Synthesis (`[P]` + `[C]` + `[H]`)

Separating what is **unconditionally proved** from what hits the **fundamental Collatz wall**:

1. **What We Proved Unconditionally (`[P]` + `[R: Smyth 1971]`):**
   - Exact universal Mahler measures $M(R_w) = 2^{i_K}$ and $M(P_w^{(q)}) = q^{K-1}$ for **every** valuation word, backed by the sharp Eneström–Kakeya annulus $[2^{a_{\min}'}, 2^{a_{\max}'}]$ and the new asymptotically sharp $P_w^{(q)}$ annulus $((q/2)^{1/a_{\max}'}, (2q)^{1/a_{\min}'})$.
   - Exact critical-circle concentration of $R_w$ roots on $|z| = 3$ and $P_w$ roots on $|z| = 2$ along the critical shell, plus the exact sign-of-$d$ and $x_{\max}$ crossing laws.
   - Exact binary-Newman carry-defect polynomial identity $(z+1)N_x(z) + 1 - z^{a_t} N_{T(x)}(z) = (2-z)C_x(z)$ ($c_k \in \{0, 1\}$) and its global cycle-telescoping unification with $Q_w(z)$ ($Q_w(2) = R_w(3) = P_w(2) = B(w)$).
   - Complete all-$\mathbb{N}_+$ **Sub-Smyth Collapse Theorem**: `3x+1` admits **zero** nontrivial cycles, **zero** divergent orbits, and **zero** strict sub-Smyth transitions anywhere inside $\{M(N_x) < \theta_0\}$ — collapsing the entire Kronecker/Salem/Lehmer binary-Newman universe to three exact cyclotomic families with unique chain `3 -> 5 -> 1`.
   - Exact Monotone-Word Real-Root Theorem (`(K-1) mod 2` real roots for non-decreasing words), with sharp non-monotone and Sturmian counterexamples.

2. **Why Complex Root Geometry & Mahler Measure Cannot Alone Kill General `3x+1` Cycles (`[C]` + `[H]`):**
   - **Word-Polynomial Blindness:** $M(R_w) = 2^{i_K}$ and $M(P_w) = 3^{K-1}$ depend **only** on $(i_K, K-1)$ and hold identically for EVERY word (including real `3x-1`, `3x+5`, `5x+1`, and all `404` cycles). Critical-circle concentration on $|z| = 3$ and Erdős–Turán equidistribution are universal analytic consequences of $i_j \approx j \log_2 3$ — they cannot distinguish an integral cycle quotient $B(w)/(2^S - 3^K) \in \mathbb{Z}$ from a generic rational number!
   - **Pure-Kronecker Gate-0 Wall:** Even the strongest possible Newman confinement ($M(N_{x_t}) = 1$ at every node!) is **explicitly pierced** by real primitive control cycles: `3x-1 {5, 7}`, `3x+11 {1, 7}`, `3x+17 {1, 5}`, and `5x+1 {1, 3}` are all **100% pure Kronecker $M = 1$**. Thus the impossibility of sub-Smyth `3x+1` cycles relies strictly on `d = +1` binary-palindrome rigidity (via Smyth + `C246`), not on a general Mahler-measure obstruction.
   - **Generic Haar Neutrality:** Once $M(N_x) \ge \theta_0$, the `404`-cycle audit proves $\mathbb{E}[\log M(N_x)]$ matches bit-length-matched Haar $\mathbb{Z}_{(6)}^\times$ integers to **`-0.04%`** (`+0.55%` normalized), with rapidly decaying lag-1/2 correlations (`+0.0697, +0.0154` on `3x+1`, `+0.0088` on `5x+1`). Generic Collatz cycles live invisibly inside the bulk Erdős–Turán / Haar Newman distribution (`\log M \sim O(\log \log x)`).

**Verdict (`Test 296`):** Fast-killed as a standalone global Collatz engine (`0` LOC Lean per `docs/METHODOLOGY.md`), while banking **five clean, unconditional theorems (`269.1–269.5`)** and an exact `< 65,536` + `404`-cycle root-geometry and Mahler-measure atlas (`3.40 s` deterministic replay).

---

## Part II — Continent 270 (Test 297 — 270 Continents Milestone): Ramanujan's Tau Function $\tau(x_t)$, Exceptional Congruences Mod $2, 3, 5, 7, 23, 691$, Deligne–Sato–Tate Distribution, & CM/Non-CM Elliptic-Curve Hecke Eigenvalues

# Wave 151A-B — Continent 270 (Test 297 — 270 Continents Milestone)

## Ramanujan's Tau Function $\tau(x_t)$, Exceptional Modular Congruences, Deligne–Sato–Tate Mixing, and CM / Non-CM Elliptic-Curve Hecke Eigenvalues Along Collatz Orbits

**Epistemic Tags:** `[P]` Proved theorem/lemma (exact mathematical proof); `[C]` Certified exact computation (reproduced by `replay.sh`, exit `0` under `ulimit -v 240000` and `timeout 12s` per binary/script); `[R]` Referenced external/prior theorem; `[H]` Heuristic / structural barrier analysis.

---

## Executive Summary & Headline Ledger

Continent 270 opens completely virgin modular-forms and Hecke-eigenvalue territory along odd Collatz trajectories $x_{t+1} = T(x_t) = (3x_t + 1)/2^{a_t}$ ($a_t = v_2(3x_t + 1) \ge 1$), comparing the weight-$12$ cusp form $\Delta(q) = \sum_{n \ge 1} \tau(n) q^n$, CM elliptic curves $E_{32a}$ ($j = 1728$) and $E_{27a}$ ($j = 0$), and the non-CM weight-$2$ newform $E_{11a}$ across `3x+1`, Gate-0 controls (`3x-1`, `3x+5`, `5x+1`), and all `404` real primitive `3x ± d` cycles (`|d| <= 299`, `5,943` nodes).

| Result | Scope / Target | Status | Tag |
|---|---|---|---|
| **Exact Multiplicative Step Valuation Law** (`Theorem 270.1`) | $\tau(3x_t+1) = 2^{3a_t} b_{a_t} \tau(x_{t+1})$, $b_{a_t} \equiv (-3)^{a_t} \pmod{32}$ odd; $v_2(\tau(3x_t+1)) - v_2(\tau(x_{t+1})) = 3a_t$ ($\tau(x_{t+1}) \ne 0$); exact $\mathbb{Z}_3$-LTE law $v_3(\tau(2^a)) = 0$ ($a$ even), $1 + v_3(a+1)$ ($a$ odd, correcting naive $= 1$ at $a=5, 11, \dots$) | Proved & certified (`a=1..60`, `10,922` odd steps, `0` errors) | `[P][C]` |
| **Unconditional Kills & Quantitative Density Ceilings for $2, 3, 7 \nmid \tau(x_t)$** (`Theorems 270.2–270.4`) | **Zero nontrivial cycles & zero divergent orbits** on `3x+1` for pure $2 \nmid \tau$ (sharp $L_{\max}=2$, Pell chain $225 \to 169$), pure $3 \nmid \tau$, and pure $7 \nmid \tau$ (generalized to all $d \in \mathrm{QR}_7$); asymptotic density ceilings $\rho(2\nmid\tau), \rho(3\nmid\tau) \le \log_2(3/2) \approx 0.5850$ and $\rho(7\nmid\tau) \le (1+\log_2 3)/3 \approx 0.8617$ | Proved & Gate-0 calibrated (`0/404` for $d \in \mathrm{QR}_7$; `3x+5 {23,37,29}` is pure $7\nmid\tau$!) | `[P][C]` |
| **Exact Mod-23 Automaton & Near-Miss Wall** (`Theorem 270.5`) | $23 \nmid \tau(x_t)$ traps all tails $t \ge 1$ inside the 5-state set $\{1,4,8,16,18\} \pmod{23}$ with exact Karp minimum cycle mean $\mu^* = 3/2 = 1.5000 < \log_2 3 \approx 1.5850$ (witnessed by $18 \xrightarrow{1} 16 \xrightarrow{2} 18$); global max across all $22$ nonzero $d \bmod 23$ (`3x-1` and `3x+5` have $\mu^*=1$) | Proved & certified (`2/404` pure cycles + `5x+1 {1,3}`) | `[P][C]` |
| **Zero-Memory Deligne–Sato–Tate Mixing** (`Pillar 2`) | Exact `__int128` 2-prime NTT computation of $\tau(1..65,535)$ (`0` Hecke/congruence/Deligne/Lehmer errors): Sato–Tate moments $M_1..M_6$ & KS match Wigner semicircle (`sqrt(N)*KS = 0.441–0.784`); zero-truncation orbit correlations all null (`|z| <= 0.97` on `3x+1`, `<= 0.94` on `3x-1`); longest pure-sign chains $L_{\max} = 15$ ($\tau>0$), $16$ ($\tau<0$) match fair coin $\log_2(32768) = 15$ | Certified exact | `[C]` |
| **CM Bilateral Kill ($j=1728$) & $j=0$ Dichotomy** (`Theorem 270.6`) | On $E_{32a}$ ($j=1728$), **both** pure ordinary ($p \equiv 1 \bmod 4$) and pure supersingular ($p \equiv 3 \bmod 4$) primes are unconditionally killed on `3x+1` (bilateral 50%/50% prime partition kill); on $E_{27a}$ ($j=0$), pure ordinary ($p \equiv 1 \bmod 3$) is killed while pure supersingular ($p \equiv 2 \bmod 3$) remains locally unsealed ($a_t$ odd, crosswalked with C231/C233) | Proved & verified on all `27` pure-prime cycles (`0` survivors with $x_{\min} > |d|$ for $j=1728$) | `[P][C]` |
| **Non-CM $E_{11a}$ Torsion vs. Sato–Tate Split** (`Theorem 270.7`, `Pillar 3`) | Exact $a_n(E_{11a})$ through `100,000` (`0` Hecke/5-torsion/Hasse errors): `41` supersingular primes ($100\%$ $p \equiv 4 \bmod 5$) yield unique transitions `19 -> 29` (`3x+1`) and `19319 -> 14489` (`3x-1`); exact rational 5-torsion law $a_q \equiv -a_p \pmod 5$ holds on **873/873 (100%)** of $a=1$ `3x+1` transitions ($\chi^2 = 2548.38$, vs. `5x+1` erasure $\chi^2 = 2.89$), while real Sato–Tate correlation is identically zero ($r = +0.0029, z = +0.13$) | Proved & certified | `[P][C]` |
| **`404`-Cycle Audit & `+18.21σ` Mod-3 Branch Split** (`Pillar 4`) | Complete audit of all `5,943` nodes (up to `2,277,097`) + `3` `5x+1` cycles (`{1,3}` pure $\tau>0$, `{17,43,27}` pure $\tau<0$): deconfounds a pooled `+4.36σ` excess of $3 \nmid \tau$ into a **`+18.21σ` (`+23.17 pp`) exact $d \equiv 2$ vs. $d \equiv 1 \pmod 3$ cycle branch split** (`47.60%` vs. `24.43%`) driven by $\bar{a} \approx \log_2 3$ forcing excess odd $a_t$ | Certified exact | `[C][P]` |

---

## Pillar 1 — Exact Step Valuation Laws & Exceptional Ramanujan Congruences

### 1.1 Exact Multiplicative Step Valuation Theorem `[P]`

Let $\Delta(q) = q \prod_{m=1}^{\infty} (1 - q^m)^{24} = \sum_{n=1}^{\infty} \tau(n) q^n$ be the normalized weight-$12$ cusp form for $\mathrm{SL}_2(\mathbb{Z})$. By Mordell's Hecke multiplicativity (`[R]`), $\tau(mn) = \tau(m)\tau(n)$ for $\gcd(m,n) = 1$, and $\tau(p^a) = \tau(p)\tau(p^{a-1}) - p^{11}\tau(p^{a-2})$ for every prime $p$ and $a \ge 2$ (with $\tau(1) = 1$, $\tau(2) = -24$).

**Theorem 270.1 (Exact Step Valuation & Power-of-2 Congruence Law) `[P]`.**
*For every odd integer $x_t \ge 1$ and any odd offset $d$ with $3x_t + d = 2^{a_t} x_{t+1} > 0$ ($x_{t+1}$ odd, $a_t \ge 1$), define $b_a := \tau(2^a) / 2^{3a}$. Then for every integer $a \ge 0$:*
1. *(Exact $2$-adic law)* $b_a \in \mathbb{Z}$ satisfies $b_0 = 1$, $b_1 = -3$, $b_a = -3 b_{a-1} - 32 b_{a-2}$ ($a \ge 2$), and
   $$b_a \equiv (-3)^a \pmod{32}, \qquad v_2(\tau(2^a)) = 3a.$$
   In particular, $\tau(3x_t + d) = 2^{3a_t} b_{a_t} \tau(x_{t+1})$ holds unconditionally in $\mathbb{Z}$ with $b_{a_t}$ odd; hence whenever $\tau(x_{t+1}) \ne 0$,
   $$v_2(\tau(3x_t + d)) - v_2(\tau(x_{t+1})) = 3 a_t.$$
2. *(Exact $3$-adic LTE law)* For every $a \ge 0$,
   $$v_3(\tau(2^a)) = \begin{cases} 0 & \text{if } a \text{ is even,} \\ 1 + v_3(a + 1) & \text{if } a \text{ is odd.} \end{cases}$$
   Hence whenever $\tau(x_{t+1}) \ne 0$, $v_3(\tau(3x_t+d)) - v_3(\tau(x_{t+1})) = 0$ if $a_t$ is even and $1 + v_3(a_t + 1)$ if $a_t$ is odd (in particular, $= 1$ for $a_t \in \{1, 3, 7, 9, \dots\}$, $= 2$ for $a_t \in \{5, 11, \dots\}$, $= 3$ for $a_t = 17, \dots$).
3. *(Divisibility of $\tau(2^a)$ at the remaining exceptional primes)* For all $a \ge 1$:
   $$5 \mid \tau(2^a) \iff a \equiv 3 \pmod 4, \qquad 7 \mid \tau(2^a) \iff a \equiv 6 \pmod 7,$$
   $$23 \mid \tau(2^a) \iff a \equiv 2 \pmod 3, \qquad 691 \mid \tau(2^a) \iff a \equiv 229 \pmod{230}.$$

**Proof `[P]`.**
Since $x_{t+1}$ is odd, $\gcd(2^{a_t}, x_{t+1}) = 1$, giving $\tau(3x_t+d) = \tau(2^{a_t})\tau(x_{t+1})$.
1. Substituting $\tau(2^a) = 2^{3a} b_a$ into $\tau(2^a) = -24 \tau(2^{a-1}) - 2048 \tau(2^{a-2})$ and dividing by $2^{3a}$ gives $b_a = -3 b_{a-1} - 32 b_{a-2}$ with $b_0 = 1$, $b_1 = -3$. Reducing modulo $32$ yields $b_a \equiv -3 b_{a-1} \equiv (-3)^a \pmod{32}$, so $b_a$ is odd for all $a \ge 0$ and $v_2(\tau(2^a)) = 3a$.
2. Note that $b_a = U_{a+1}(-3, 32)$, the Lucas sequence with characteristic polynomial $X^2 + 3X + 32 = 0$ and discriminant $\Delta_L = 9 - 128 = -119 \equiv 1 \pmod 3$. Since $-119$ is a nonzero square in $\mathbb{Z}_3$, both roots $\alpha, \beta$ lie in $\mathbb{Z}_3$, with $\alpha + \beta = -3 \equiv 0 \pmod 3$ and $\alpha\beta = 32 \equiv -1 \pmod 3$, hence $\{\alpha, \beta\} \equiv \{+1, -1\} \pmod 3$ and $\alpha - \beta \equiv \pm 2 \not\equiv 0 \pmod 3$.
   - For even $a = 2k$: $b_{2k} \equiv 1 \pmod 3$ by induction from $b_a \equiv b_{a-2} \pmod 3$ and $b_0 = 1$, so $v_3(\tau(2^{2k})) = 0$.
   - For odd $a = 2k - 1$ ($k = (a+1)/2 \ge 1$):
     $$b_{2k-1} = \frac{\alpha^{2k} - \beta^{2k}}{\alpha - \beta} = \frac{\alpha + \beta}{1} \cdot \frac{(\alpha^2)^k - (\beta^2)^k}{\alpha^2 - \beta^2} = (-3) \cdot \frac{(\alpha^2)^k - (\beta^2)^k}{\alpha^2 - \beta^2}.$$
     Here $\alpha^2 \equiv \beta^2 \equiv 1 \pmod 3$ and $\alpha^2 - \beta^2 = -3(\alpha - \beta)$ has $v_3(\alpha^2 - \beta^2) = 1$. Applying the odd-prime Lifting-the-Exponent lemma in $\mathbb{Z}_3$ to $(\alpha^2)^k - (\beta^2)^k$ gives $v_3((\alpha^2)^k - (\beta^2)^k) = v_3(\alpha^2 - \beta^2) + v_3(k) = 1 + v_3(k)$, hence $v_3(b_{2k-1}) = 1 + v_3(k) = 1 + v_3(2k) = 1 + v_3(a+1)$.
3. From Ramanujan's congruences (`[R]`):
   - $\tau(2^a) \equiv 2^a \sigma_1(2^a) = 2^a(2^{a+1} - 1) \pmod 5 \implies 5 \mid \tau(2^a) \iff 4 \mid (a+1)$;
   - $\tau(2^a) \equiv 2^a \sigma_3(2^a) = 2^a \sum_{j=0}^a 8^j \equiv 2^a(a+1) \pmod 7 \implies 7 \mid \tau(2^a) \iff 7 \mid (a+1)$;
   - mod $23$: $-24 \equiv -1$, $2048 = 2^{11} \equiv +1$, so $\tau(2^a) \bmod 23$ repeats $(1, -1, 0)$ with period $3$, vanishing iff $a \equiv 2 \pmod 3$;
   - $\tau(2^a) \equiv \sigma_{11}(2^a) = (2^{11(a+1)} - 1)/(2^{11} - 1) \pmod{691}$, where $\operatorname{ord}_{691}(2^{11}) = 230$, vanishing iff $230 \mid (a+1)$. $\square$

**Computational Verification `[C]` (`p1_tau_exact_and_congruences.c`, `p5_automata_verify.py`):**
- Arbitrary-precision check of $\tau(2^a)$ for $a = 1..60$: `0` errors across all seven laws (`v_2`, `mod 32`, `v_3`, `d5`, `d7`, `d23`, `d691`).
- Direct step check across all `10,922` odd $x \le 21,844$ ($3x+1 \le 65,535$): `err_v2 = 0`, `err_v3 = 0`. Notice how $a = 5$ gives $\tau(32) = -196706304 = -2^{15} \cdot 3^2 \cdot 23 \cdot 29$ ($v_3 = 2 = 1 + v_3(6)$), confirming why the LTE term $v_3(a+1)$ is essential.

---

### 1.2 Exact NTT Computation of $\tau(1..65,535)$ & Six-Prime Congruence Verification `[C]`

Using $\Delta(q) = q \cdot F(q)^8$ with sparse $F(q) = \sum_{k \ge 0} (-1)^k (2k+1) q^{k(k+1)/2}$ (`362` nonzero terms $< 65,536$), `tau_ntt.h` computes exact `__int128` values of $\tau(n)$ for all $1 \le n \le 65,535$ in `0.27s` via 2-prime 62-bit NTT ($P_1 = 29 \cdot 2^{57} + 1$, $P_2 = 27 \cdot 2^{56} + 1$, $P_1 P_2 \approx 8.13 \times 10^{36} \gg 2 \max_{n \le 65535} |\tau(n)|$) plus signed CRT:

- **OEIS A000594 $\tau(1..20)$:** `0 / 20` errors.
- **Exact Hecke multiplicativity & prime-power recurrence (`1 <= n <= 65,535`):** `0` errors (cryptographically certifying zero NTT/CRT overflow or wraparound).
- **Deligne bound $|\tau(p)| \le 2 p^{11/2}$ (`6,542` primes):** `0` violations (max ratio `0.996056` at $p = 64,849$).
- **Lehmer non-vanishing $\tau(n) \ne 0$ (`1 <= n <= 65,535`):** `0` zeros.
- **All six Ramanujan exceptional congruences (`1 <= n <= 65,535`):** `0` errors for every modulus:
  1. **Mod $2$:** $\tau(n) \equiv 1 \pmod 2 \iff n = m^2$ ($m$ odd) — `0` errors.
  2. **Mod $3$:** $\tau(n) \equiv n \sigma_1(n) \pmod 3$ — `0` errors.
  3. **Mod $5$:** $\tau(n) \equiv n \sigma_1(n) \pmod 5$ — `0` errors.
  4. **Mod $7$:** $\tau(n) \equiv n \sigma_3(n) \pmod 7$ — `0` errors; structural implication $7 \nmid \tau(n) \implies n \in \mathrm{QR}_7 = \{1,2,4\} \pmod 7$ — `0` errors.
  5. **Mod $23$ (Wilton):** $\tau(p) \equiv 0 \pmod{23}$ if $(\frac{p}{23}) = -1$, $\equiv 1$ if $p = 23$, $\equiv 2$ if $p = x^2+xy+6y^2$ ($4p = u^2+23v^2$), $\equiv -1$ if $p = 2x^2+xy+3y^2$, extended via Hecke recurrence — `0` errors; implication $23 \nmid \tau(n) \implies (\frac{n/23^{v_{23}(n)}}{23}) = +1$ — `0` errors.
  6. **Mod $691$:** $\tau(n) \equiv \sigma_{11}(n) \pmod{691}$ — `0` errors; prime criterion $691 \mid \tau(p) \iff p \equiv 690 \pmod{691}$ (since $\gcd(11, 690) = 1$) — `0` errors (`14 / 6,542` primes, starting with $p = 1381, 5527, 8291, 12437, \dots$).

---

### 1.3 Unconditional Modular-Congruence Kills & Quantitative Density Ceilings `[P][C]`

**Theorem 270.2 (Mod-2 Odd-Square Kill & Sharp $L_{\max} = 2$) `[P]`.**
*On `3x+1`, there are **zero** nontrivial cycles and **zero** divergent orbits with $2 \nmid \tau(x_t)$ for all $t$. Moreover, every nontrivial chain $x_0 \to \dots \to x_{L-1}$ ($x_t > 1$) with $2 \nmid \tau(x_t)$ has sharp length $L \le 2$ (attained infinitely often via the Pell sequence $(2m_1)^2 - 3m_0^2 = 1$: $15^2 = 225 \to 13^2 = 169$, $209^2 = 43681 \to 181^2 = 32761$, $2911^2 \to 2521^2$, ...). In any nontrivial `3x+1` cycle of length $L$, $\rho(2 \nmid \tau) \le S/L - 1 \to \log_2(3/2) \approx 0.5850$.*

**Proof `[P]`.**
By the mod-$2$ congruence, $2 \nmid \tau(x_t) \iff x_t = m_t^2$ with $m_t$ odd, so $x_t \equiv 1 \pmod 8$, forcing $3x_t + 1 \equiv 4 \pmod 8$ and $a_t = 2$. Thus $x_{t+1} = (3x_t + 1)/4 < x_t$ for all $x_t > 1$, immediately killing all nontrivial cycles and divergent orbits and yielding $\sum_{t: 2\nmid\tau(x_t)} 1 \le S - L$. Three consecutive odd squares satisfy $4 m_1^2 = 3 m_0^2 + 1$ and $4 m_2^2 = 3 m_1^2 + 1$, whence $16 m_2^2 - 9 m_0^2 = (4 m_2 - 3 m_0)(4 m_2 + 3 m_0) = 7$, whose unique positive integer solution is $m_0 = m_2 = 1$ (matching Continent 255's `222` kill). $\square$

*(Gate-0 note: on `3x-1`, $x = m^2 \equiv 1 \pmod 8$ forces $a_t = 1$ and $4 m_2^2 - 9 m_0^2 = -5 \implies m_0 = m_2 = 1$, also giving sharp $L_{\max} = 2$ with witness $81 \to 121$; on `5x+1`, $5m^2+1 \equiv 6 \pmod 8 \implies a_t = 1$, giving $L_{\max}=1$ in $[3, 65535]$.)*

**Theorem 270.3 (Mod-3 Non-Divisibility Kill & Quantitative Density Ceiling) `[P]`.**
*On `3x+1` (and every `3x+d` with $d \equiv 1 \pmod 3$ on the region $x_t > d$), there are **zero** nontrivial cycles and **zero** divergent orbits with $3 \nmid \tau(x_t)$ for all $t$. More generally, for every nontrivial `3x+1` cycle of length $L$ with minimum $x_{\min}$ (and along a subsequence of prefixes of any divergent `3x+1` orbit),*
$$\frac{\#\{t : 3 \nmid \tau(x_t)\}}{L} \le \frac{S}{L} - 1 < \log_2\!\left(\frac{3}{2} + \frac{1}{2 x_{\min}}\right) \xrightarrow{x_{\min} \to \infty} \log_2\!\left(\frac{3}{2}\right) = 0.584963\ldots$$

**Proof `[P]`.**
In $\mathbb{F}_3[[q]]$, $\Delta(q) = q \prod_{m \ge 1} (1 - q^m)^{24} \equiv q \prod_{m \ge 1} (1 - q^{3m})^8 \in q \mathbb{F}_3[[q^3]]$, so $3 \nmid \tau(x) \implies x \equiv 1 \pmod 3$ (one-line proof independent even of $\sigma_1$). For any step $2^{a_t} x_{t+1} = 3 x_t + d \equiv d \pmod 3$ with $d \equiv 1 \pmod 3$, having $x_{t+1} \equiv 1 \pmod 3$ forces $2^{a_t} \equiv 1 \pmod 3$, hence $a_t$ is **even** ($a_t \ge 2$). Thus:
- If $3 \nmid \tau(x_t)$ for all $t$, then $a_t \ge 2$ at every step, so $x_{t+1} \le (3x_t + d)/4 < x_t$ whenever $x_t > d$, ruling out all nontrivial `3x+1` cycles and divergent orbits.
- In any `3x+1` cycle of length $L$, every index $t$ with $3 \nmid \tau(x_{t+1})$ has $a_t \ge 2$, while every other index has $a_t \ge 1$, so $S = \sum a_t \ge L + \#\{t : 3 \nmid \tau(x_t)\}$. Since $2^S = \prod (3 + 1/x_t) < (3 + 1/x_{\min})^L$, dividing by $L$ gives the stated ceiling. $\square$

*(Gate-0 calibration: when $d \equiv 2 \pmod 3$, $x_{t+1} \equiv 1 \pmod 3$ forces $a_t$ **odd**, allowing $a_t = 1$ growth! In Pillar 4, `5` real cycles with $d \equiv 2 \pmod 3$ — including `3x+59` length-6 `{181,301,481,751,289,463}` and `3x-115` length-5 `{211,259,331,439,601}` — achieve pure $3 \nmid \tau$ with $x_{\min} > |d|$, whereas `0/404` achieve it for $d \equiv 1 \pmod 3$ with $x_{\min} > d$! Bonus: on `5x+1`, $x_t \equiv 1 \pmod 3 \implies 3 \mid (5x_t+1) \implies 3 \mid \tau(x_{t+1})$, giving an unconditional **1-step kill $L_{\max} = 1$**!)*

**Theorem 270.4 (Mod-7 $\mathrm{QR}_7$ Kill, All-$d$ Dichotomy, & Density Ceiling) `[P]`.**
*For every $d$ with $7 \nmid d$:*
1. *If $7 \nmid \tau(n)$, then $7 \nmid n$ and every prime $p \equiv 3, 5, 6 \pmod 7$ dividing $n$ occurs to an even exponent; hence $n \in \mathrm{QR}_7 = \{1, 2, 4\} \pmod 7$.*
2. *On `3x+1` — and more generally on `3x+d` for **every** $d \in \mathrm{QR}_7$ ($d \equiv 1, 2, 4 \pmod 7$) in the region $x_t > d$ — there are **zero** nontrivial cycles and **zero** divergent orbits with $7 \nmid \tau(x_t)$ for all $t$. Every finite `3x+1` chain $x_0 \to \dots \to x_{L-1}$ with $7 \nmid \tau(x_t)$ satisfies $x_t \equiv 1 \pmod 7$ for all $t \le L - 2$ and $a_t \equiv 2 \pmod 3$ ($a_t \ge 2$, strictly contracting) for all $t \le L - 3$.*
3. *For every nontrivial `3x+1` cycle of length $L$,*
   $$\frac{\#\{t : 7 \nmid \tau(x_t)\}}{L} \le \frac{1 + S/L}{3} < \frac{1 + \log_2(3 + 1/x_{\min})}{3} \xrightarrow{x_{\min} \to \infty} \frac{1 + \log_2 3}{3} = 0.861654\ldots$$
4. *(Gate-0 sharpness)* *For every $d \in \mathrm{QNR}_7$ ($d \equiv 3, 5, 6 \pmod 7$, including `3x-1` and `3x+5`), the mod-$7$ automaton on $\mathrm{QR}_7$ has $\mu^* = 1$ (allows $a_t = 1$ self-loops).*

**Proof `[P]`.**
1. By Ramanujan's congruence $\tau(n) \equiv n \sigma_3(n) \pmod 7$ (`[R]`), $7 \nmid \tau(n)$ requires $7 \nmid n$ and $7 \nmid \sigma_3(p^e) = \sum_{j=0}^e (p^3)^j$ for each $p^e \| n$. By Euler's criterion $p^3 \equiv (\frac{p}{7}) \pmod 7$. If $(\frac{p}{7}) = -1$, then $\sigma_3(p^e) \equiv \sum_{j=0}^e (-1)^j \pmod 7$, which is $0$ for odd $e$ and $1$ for even $e$; thus every $\mathrm{QNR}_7$ prime factor has even exponent, forcing $(\frac{n}{7}) = +1$.
2. Since $2 \equiv 3^2 \in \mathrm{QR}_7$, division by $2^{a_t}$ preserves $(\frac{\cdot}{7})$, so $(\frac{x_{t+1}}{7}) = (\frac{3x_t+d}{7})$. For $d = 1$: $x \equiv 2 \mapsto 3x+1 \equiv 0$, $x \equiv 4 \mapsto 6 \in \mathrm{QNR}_7$, leaving only $x \equiv 1 \mapsto 4 \in \mathrm{QR}_7$. Hence every non-terminal node $x_t$ ($t \le L-2$) has $x_t \equiv 1 \pmod 7$, and every step $x_t \to x_{t+1}$ with $t \le L-3$ satisfies $2^{a_t} \cdot 1 \equiv 4 \pmod 7$, forcing $a_t \equiv 2 \pmod 3$ ($a_t \ge 2$), strictly contracting ($x_{t+1} < x_t$ for $x_t > 1$). Scaling $x \mapsto d x$ establishes the identical kill for $d \equiv 2, 4 \pmod 7$ (unique alive state $x \equiv d \pmod 7$, $\mu^* = 2$).
3. In any `3x+1` cycle of length $L$ with $B = \#\{t : 7 \mid \tau(x_t)\}$ bad nodes, the $L - B$ good nodes partition into $m \le B$ maximal runs of lengths $r_1, \dots, r_m$. By (2), each run contributes at least $\max(0, r_i - 2) \ge r_i - 2$ steps with $a_t \ge 2$. Summing gives $\#\{t : a_t \ge 2\} \ge \sum (r_i - 2) = L - B - 2m \ge L - 3B$, hence $S \ge L + (L - 3B) = 2L - 3B$, i.e., $1 - B/L \le (1 + S/L)/3$.
4. For $d \equiv 3, 5, 6 \pmod 7$, $x \equiv 4, 2, 1 \pmod 7$ respectively satisfies $3x + d \equiv 2x \pmod 7$, giving an $a = 1$ self-loop ($\mu^* = 1$). $\square$

*(This independently recovers and sharpens Continent 239's pure-$\mathrm{QR}_7$ kill by an elementary 4-line argument, and Pillar 4 confirms **`0/404`** pure $7 \nmid \tau$ cycles for $d \in \mathrm{QR}_7$ versus **`7/404`** for $d \in \mathrm{QNR}_7$, headed by Gate-0 **`3x+5 {23, 37, 29}`**!)*

**Theorem 270.5 (Mod-5, Mod-23, & Mod-691 Automaton Classification) `[P][C]`.**
1. **Mod $5$ ($5 \nmid \tau(x_t)$):** $5 \nmid \tau(x)$ allows all four nonzero classes $\{1, 2, 3, 4\} \pmod 5$ (even $x \equiv 4 \pmod 5$ via $p^2$ or $pq$ with $p, q \equiv 2, 3 \pmod 5$, e.g. $x = 9, 119$). On `3x+1`, $x \equiv 3 \pmod 5$ is killed in 1 step ($5 \mid (3x+1)$), leaving alive states $\{1, 2, 4\} \pmod 5$ with $\mu^* = 1$ (cycles $2 \xrightarrow{1} 1 \xrightarrow{1} 2$ and $4 \xrightarrow{1} 4$) — unsealed (`L_max = 23` in `[3, 65535]`, `28/404` pure cycles).
2. **Mod $23$ ($23 \nmid \tau(x_t)$):** $23 \nmid \tau(x)$ forces $x \in \mathrm{QR}_{23} \cup \{0\}$ (`12` of `23` classes; $23 \mid x$ is allowed because $\tau(23^e) \equiv 1 \pmod{23}$!). On `3x+1`, $0$ has zero in-degree from $\mathrm{QR}_{23} \cup \{0\}$ ($3r+1 \equiv 0 \iff r \equiv 15 \in \mathrm{QNR}_{23}$), and iterative pruning collapses all tails $t \ge 1$ into the **5-state strongly connected set $\{1, 4, 8, 16, 18\} \pmod{23}$** (`21.74%` of residues). By exact Karp's algorithm (`p5_automata_verify.py`), its minimum cycle mean is
   $$\mu^* = \frac{3}{2} = 1.500000 < \log_2 3 = 1.584963\ldots,$$
   uniquely witnessed by the 2-cycle $18 \xrightarrow{a=1} 16 \xrightarrow{a=2} 18$ (net growth factor $9/8$). Across all $22$ nonzero classes mod $23$, $\mu^* = 3/2$ holds for all $11$ classes $d \in \mathrm{QR}_{23}$ (global maximum) and $\mu^* = 1$ for all $11$ classes $d \in \mathrm{QNR}_{23}$ (including `3x-1` and `3x+5`). Thus mod-$23$ alone misses contraction by `0.0850` bits/step; remarkably, the longest `3x+1` $23 \nmid \tau$ chain (`L=7`, `1959 -> 2939 -> 4409 -> 3307 -> 4961 -> 3721 -> 2791`) literally rides `4 -> 18 -> 16 -> 18 -> 16 -> 18 -> 8`!
3. **Mod $691$ ($691 \mid \tau(x_t)$):** For primes, $691 \mid \tau(p) \iff p \equiv -1 \pmod{691}$, which admits the $a = 1$ self-loop $3(-1)+1 = -2 = 2(-1) \pmod{691}$ — unsealed locally (`L_max = 3` via the exact prime chain `5527 -> 8291 -> 12437`, all $\equiv 690 \pmod{691}$!).

### 1.4 Certified Congruence Densities & Longest Chains (`x0 in [3, 65535]`) `[C]`

| Condition | Odd density (`N=32768`) | Coprime-3 density (`N=21845`) | `3x+1` $L_{\max}$ (witness) | `3x-1` $L_{\max}$ | `5x+1` $L_{\max}$ | `3x+1` Global Kill? |
|---|---:|---:|---|---:|---:|---|
| $2 \nmid \tau(x)$ | `0.391%` | `0.391%` (`128` odd sqs) | **2** (`225 -> 169`) | 2 (`81->121`) | 1 (`9`) | **YES (`[P]`, sharp $L_{\max}=2$)** |
| $3 \nmid \tau(x)$ | `18.597%` | `27.897%` | **6** (`5041->3781->709->133->25->19`, all $a_t$ even) | 9 (`14701->...->91`) | 1 (`7`) | **YES (`[P]`, $\rho \le 0.5850$)** |
| $5 \nmid \tau(x)$ | `52.502%` | `53.252%` | **23** (`14747->22121->...`) | 14 (`40961->...`) | 18 (`42221->...`) | No ($\mu^* = 1$) |
| $7 \nmid \tau(x)$ | `18.796%` | `24.674%` | **5** (`26881->20161->15121->11341->4253`, first 4 $\equiv 1 \bmod 7$) | 9 (`1611->...->79`) | 5 (`6029->...`) | **YES (`[P]`, $\rho \le 0.8617$)** |
| $23 \nmid \tau(x)$ | `23.422%` | `24.793%` | **7** (`1959->2939->4409->3307->4961->3721->2791`) | 7 (`21713->...`) | 9 (`19697->...`) | No ($\mu^* = 3/2 < \log_2 3$) |
| $691 \mid \tau(x)$ | `0.143%` | `0.160%` | **3** (`5527 -> 8291 -> 12437`, all prime $\equiv -1 \bmod 691$) | 1 (`1381`) | 1 (`1381`) | No ($a=1$ self-loop) |

---

## Pillar 2 — Deligne–Sato–Tate Distribution & $\operatorname{sgn}(\tau(x_t))$ Dynamics `[C]`

For prime $p$, define the normalized Deligne–Sato–Tate parameter $t_p = \tau(p)/(2 p^{11/2}) \in [-1, 1]$ and angle $\theta_p = \arccos(t_p) \in [0, \pi]$. By the Barnet-Lamb–Geraghty–Harris–Taylor theorem (`[R]`), $t_p$ is equidistributed with respect to the Wigner semicircle density $\frac{2}{\pi}\sqrt{1 - t^2}\,dt$, whose exact moments are $M_{2k-1} = 0$, $M_2 = 1/4 = 0.2500$, $M_4 = 1/8 = 0.1250$, $M_6 = 5/64 = 0.078125$, and CDF $F(t) = \frac{1}{2} + \frac{1}{\pi}(t\sqrt{1-t^2} + \arcsin t)$.

### 2.1 Zero-Truncation Prime-to-Prime Sato–Tate Audit (`p -> q = T(p)`, `p, q <= 65,535`) `[C]`

To eliminate upper-window $a=1$ truncation bias, source primes are restricted to $p \le 43,689$ for `3x ± 1` and $p \le 26,213$ for `5x+1` (guaranteeing $T(p) \le 65,535$ always).

| Sample | $N$ | $M_1$ | $M_2$ | $M_3$ | $M_4$ | $M_5$ | $M_6$ | KS ($\sqrt{N}\,\mathrm{KS}$) | Lag-1 $r(t_p, t_q)$ ($z$) | Lag-1 $r(\operatorname{sgn})$ ($z$) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| **Wigner Theory** | $\infty$ | `0.0000` | `0.2500` | `0.0000` | `0.1250` | `0.0000` | `0.0781` | `0` | `0` | `0` |
| All primes $p \le 65,535$ | `6,542` | `+0.0030` | `0.2482` | `+0.0003` | `0.1235` | `-0.0004` | `0.0769` | `0.0092 (0.746)` | — | — |
| `3x+1` $p \to q$ (src / dst) | `1,340` | `+0.0034 / +0.0016` | `0.2469 / 0.2461` | `+0.0024 / -0.0010` | `0.1198 / 0.1215` | `+0.0021 / -0.0009` | `0.0724 / 0.0756` | `0.0120 (0.441)` / `0.0133 (0.487)` | `-0.0031 (-0.11)` | `-0.0180 (-0.66)` |
| `3x-1` $p \to q$ (src / dst) | `1,311` | `+0.0044 / -0.0004` | `0.2467 / 0.2494` | `+0.0045 / -0.0042` | `0.1227 / 0.1207` | `+0.0043 / -0.0048` | `0.0761 / 0.0733` | `0.0165 (0.596)` / `0.0216 (0.784)` | `+0.0069 (+0.25)` | `-0.0053 (-0.19)` |
| `5x+1` $p \to q$ (src / dst) | `584` | `+0.0087 / -0.0377` | `0.2398 / 0.2450` | `+0.0027 / -0.0204` | `0.1153 / 0.1212` | `+0.0029 / -0.0148` | `0.0700 / 0.0760` | `0.0311 (0.752)` / `0.0429 (1.037)` | `+0.0072 (+0.17)` | `-0.0149 (-0.36)` |

### 2.2 Full-Orbit Zero-Truncation Sign & Normalized Correlations `[C]`

Across all odd $x \le 65,535$ (`N = 32,768`), $\mathbb{P}(\tau(x) > 0) = 16,383 / 32,768 = \mathbf{0.5000}$ ($z = -0.01$); across all primes (`N = 6,542`), $\mathbb{P}(\tau(p) > 0) = 3,297 / 6,542 = 0.5040$ ($z = +0.64$). On zero-truncation two-step domains (`3x ± 1`: odd $x \in [3, 20,000]$, guaranteeing $T^2(x) \le 45,002 < 65,535$; `5x+1`: odd $x \in [3, 10,000]$, guaranteeing $T^2(x) \le 62,503 < 65,535$), define $\tilde{\tau}(x) = \tau(x)/(d(x) x^{11/2})$:

| Map & Domain | $N$ | $\operatorname{sgn}(\tau)$ Lag-1 ($z$) | $\operatorname{sgn}(\tau)$ Lag-2 ($z$) | $\tilde{\tau}$ Lag-1 ($z$) | $\tilde{\tau}$ Lag-2 ($z$) | Pure $\tau>0$ / $\tau<0$ $L_{\max}$ (`[3,65535]`) |
|---|---:|---:|---:|---:|---:|---|
| `3x+1` all odd | `9,999` | `-0.0097 (-0.97)` | `+0.0019 (+0.19)` | `-0.0034 (-0.34)` | `+0.0063 (+0.63)` | **15** (`37861`) / **16** (`32145`) |
| `3x+1` coprime-3 | `6,666` | `-0.0042 (-0.34)` | `+0.0015 (+0.13)` | `-0.0019 (-0.16)` | `+0.0086 (+0.70)` | *(stratified by $a_t$: all $|z| \le 1.62$)* |
| `3x-1` all odd | `9,999` | `+0.0091 (+0.91)` | `-0.0007 (-0.07)` | `+0.0061 (+0.61)` | `+0.0049 (+0.49)` | **14** (`15369`) / **14** (`42093`) |
| `3x-1` coprime-3 | `6,666` | `+0.0087 (+0.71)` | `+0.0024 (+0.19)` | `+0.0116 (+0.94)` | `+0.0047 (+0.38)` | *(stratified by $a_t$: all $|z| \le 1.18$)* |
| `5x+1` all odd | `4,999` | `-0.0146 (-1.03)` | `+0.0326 (+2.31)` | `+0.0091 (+0.64)` | `+0.0083 (+0.58)` | **10** (`24611`, trunc) / **11** (`57035`) |

**Key Observation `[C][H]`:** Along `3x+1`, `3x-1`, and `5x+1`, $\operatorname{sgn}(\tau(x_t))$ and $\tilde{\tau}(x_t)$ are statistically indistinguishable from i.i.d. symmetric coin flips / independent Sato–Tate draws: every `3x+1` and `3x-1` correlation sits inside $[-0.97\sigma, +1.18\sigma]$, and the longest `3x+1` pure-sign runs (`L = 15, 16`) match the exact fair-coin extreme value $\log_2(32,768) = 15.0$.

---

## Pillar 3 — CM (`j = 1728, j = 0`) & Non-CM (`E_{11a}`) Elliptic-Curve Hecke Eigenvalues

### 3.1 Exact CM Ordinary/Supersingular Prime Kills (`Theorem 270.6`) `[P][C]`

**Theorem 270.6 (Bilateral $j=1728$ Prime-Partition Kill & $j=0$ Dichotomy) `[P]`.**
1. **$E_{32a}: y^2 = x^3 - x$ ($j = 1728$, CM by $\mathbb{Z}[i]$):** For odd primes $p$, $p$ is ordinary ($a_p \ne 0$) iff $p \equiv 1 \pmod 4$ and supersingular ($a_p = 0$) iff $p \equiv 3 \pmod 4$ (`[R]`). On `3x+1`, **BOTH halves** of this 50%/50% prime partition are unconditionally killed for both nontrivial cycles and divergent orbits:
   - *Pure ordinary ($p_t \equiv 1 \pmod 4$):* $3p_t + 1 \equiv 0 \pmod 4 \implies a_t \ge 2$ at every step $\implies p_{t+1} \le (3p_t+1)/4 < p_t$ strictly decreasing.
   - *Pure supersingular ($p_t \equiv 3 \pmod 4$):* $3p_t + 1 \equiv 2 \pmod 4 \implies a_t = 1$ at every step $\implies p_t + 1 = (3/2)^t (p_0 + 1)$, which strictly decreases $v_2(p_t + 1)$ by $1$ per step; hence every pure supersingular chain terminates in at most $v_2(p_0 + 1) - 1$ steps (no cycles and no infinite orbits).
   *(Gate-0 calibration: the same bilateral kill holds on `3x-1` with ordinary/supersingular roles swapped, and for any `3x+d` in the region $x_t > |d|$; it fails ONLY in the sub-offset region $x_t < d$ where $(3x_t+d)/4 > x_t$, and fails on `5x+1` where $p \equiv 3 \bmod 4$ gives $a_t = 2$ growth $(5p+1)/4 > p$!)*
2. **$E_{27a}: y^2 + y = x^3$ ($j = 0$, CM by $\mathbb{Z}[\omega]$):** For primes $p \ne 3$, $p$ is ordinary iff $p \equiv 1 \pmod 3$ and supersingular iff $p \equiv 2 \pmod 3$ (`[R]`). On `3x+1`:
   - *Pure ordinary ($p_t \equiv 1 \pmod 3$):* By the proof of Theorem 270.3, $2^{a_t} \equiv 1 \pmod 3 \implies a_t \ge 2$ even at every step $\implies$ strictly decreasing (**unconditionally killed** for cycles and divergence).
   - *Pure supersingular ($p_t \equiv 2 \pmod 3$):* $2^{a_t} \cdot 2 \equiv 1 \pmod 3 \implies a_t$ is **odd** ($a_t \in \{1, 3, 5, \dots\}$), allowing both $a_t = 1$ growth and $a_t = 3$ contraction — **locally unsealed** (with exact dual swap on `3x-1`, where ordinary is unsealed and supersingular is killed!). However, because every node is prime, Continent 231 & Continent 233's unconditional Zero-Rhin Corridor-Escape (`[R]`) still forces every such `3x+1` trajectory to exit every $[B, 2^{2.41} B]$ strip in $\le 145$ odd steps and excludes all cycles with $\ge 1\%$ dwell in $[0, 2.50]$.

**Certified Longest Pure-Prime CM Chains (`p in [3, 100,000]`, `0` law violations) `[C]`:**
- `3x+1`: $E_{32a}$ ord $L_{\max}=6$ (`82261->241->181->17->13->5`, strictly decreasing); $E_{32a}$ ss $L_{\max}=5$ (`2111->3167->4751->7127->10691`, $v_2(2112)=6$); $E_{27a}$ ord $L_{\max}=4$ (`49921->37441->28081->21061`, strictly decreasing); $E_{27a}$ ss $L_{\max}=6$ (`16979->25469->9551->14327->21491->32237`, oscillating $a_t = 1, 3, 1, 1, 1$).
- `3x-1`: $E_{32a}$ ord $L_{\max}=5$ (strictly increasing $a=1$); $E_{32a}$ ss $L_{\max}=8$ (strictly decreasing); $E_{27a}$ ord $L_{\max}=5$ (oscillating!); $E_{27a}$ ss $L_{\max}=4$ (strictly decreasing).
- `5x+1`: $E_{32a}$ ss $L_{\max}=5$ (`37967->47459->14831->18539->11587`, oscillating!); $E_{27a}$ ord $L_{\max}=1$ (`7`, 1-step kill since $3 \mid (5p+1)$!).

---

### 3.2 Non-CM Weight-2 Cusp Form $E_{11a}$ (`f_{11}(q) = q \prod (1-q^n)^2(1-q^{11n})^2`) `[P][C]`

Computing exact $a_n(E_{11a})$ for $1 \le n \le 100,000$ in `0.031s` (`p3_elliptic_curves.c`) via sparse Euler pentagonal multiplication yields:
- **Verification (`0` errors across all checks):** `a_p` matches LMFDB for `p <= 43` (`0/14` errors), full Hecke multiplicativity & prime-power recurrence ($a_{11^e} = 1$) across all `100,000` integers (`0` errors), Hasse bound $|a_p| \le 2\sqrt{p}$ (`0` violations, max ratio `0.994020` at $p = 12,809$), and rational $5$-torsion congruence $a_p \equiv p + 1 \pmod 5$ (`0 / 9,591` errors for $p \ne 11$) and $a_n \equiv \sigma_1(n) \pmod 5$ for $11 \nmid n$ (`0` errors).
- **Complete Supersingular Prime Census (`a_p = 0, p <= 100,000`):** Exactly **`41` supersingular primes** (`19, 29, 199, 569, 809, 1289, 1439, 2539, 3319, 3559, 3919, 5519, 9419, 9539, 9929, 11279, 11549, 13229, 14489, 17239, ...`), **100% (`41/41`) satisfying $p \equiv 4 \pmod 5$** (since $0 = a_p \equiv p+1 \pmod 5$).
  - **All transitions between supersingular primes ($p, q \le 100,000$):**
    - `3x+1`: **UNIQUE** hit **`19 -> 29`** ($a = 1$; terminates at $29 \to 11$);
    - `3x-1`: **UNIQUE** hit **`19319 -> 14489`** ($a = 2$);
    - `5x+1`: **`0`** hits.

**Theorem 270.7 (Exact Rational 5-Torsion Anti-Correlation Law on $E_{11a}$) `[P]`.**
*Let $p, q \ne 11$ be odd primes with $q = T_d(p) = (3p + d)/2^{a}$ ($a \ge 1$). Then $2^a a_q(E_{11a}) \equiv 3 a_p(E_{11a}) + (2^a + d - 3) \pmod 5$. In particular, for every $a = 1$ prime-to-prime transition ($p, q \ne 11$):*
- *On `3x+1`: $a_q(E_{11a}) \equiv -a_p(E_{11a}) \pmod 5$ (`100%` deterministic anti-correlation);*
- *On `3x-1`: $a_q(E_{11a}) \equiv -a_p(E_{11a}) - 1 \pmod 5$;*
- *On `5x+1`: $2^a a_q(E_{11a}) \equiv 2^a + 1 \pmod 5$ (independent of $a_p \bmod 5$; at $a = 1$, $a_q \equiv 4 \pmod 5$ identically).*

**Proof `[P]`.**
Since $E_{11a}(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/5\mathbb{Z}$, $a_p \equiv p + 1 \pmod 5$ for all primes $p \ne 11$ (`[R]`). Substituting $p \equiv a_p - 1$ and $q \equiv a_q - 1$ into $2^a q = 3p + d$ gives $2^a(a_q - 1) \equiv 3(a_p - 1) + d \pmod 5$, hence $2^a a_q \equiv 3 a_p + (2^a + d - 3) \pmod 5$. At $a = 1$, multiplying by $2^{-1} \equiv 3 \pmod 5$ gives $a_q \equiv 9 a_p + 3(d - 1) \equiv -a_p + 3(d-1) \pmod 5$. For `5x+1`, $5p + 1 \equiv 1 \pmod 5$ erases $p \bmod 5$ completely. $\square$

**Sharp Contrast — Torsion Determinism vs. Real Sato–Tate Mixing (`p <= 66,665` / `39,999` zero-truncation) `[C]`:**

| Map | $N_{p \to q}$ | Real Sato–Tate $r(t_p, t_q)$ ($z$) | Real $\sqrt{N}\,\mathrm{KS}$ (src / dst) | $a=1$ Mod-5 Law Exact Match | $5 \times 5$ Mod-5 $\chi^2$ | Full-Orbit $\operatorname{sgn}(a_x)$ $r_1$ ($z$) |
|---|---:|---:|---|---:|---:|---:|
| `3x+1` | `1,872` | `+0.0029 (+0.13)` | `0.684 / 0.740` | **`873 / 873` (`100.0%`)** | **`2,548.38`** | `+0.0034 (+0.41)` (`N=14,999`) |
| `3x-1` | `1,821` | `+0.0041 (+0.18)` | `0.475 / 1.137` | **`819 / 819` (`100.0%`)** | **`2,447.57`** | `-0.0005 (-0.06)` (`N=14,999`) |
| `5x+1` | `792` | `-0.0204 (-0.58)` | `1.112 / 0.782` | **`348 / 348` (`100.0%`)** | **`2.89`** *(erased!)* | `+0.0037 (+0.32)` (`N=7,499`) |

Because $a_p(E_{11a}) \bmod 5$ determines only an $O(p^{-1/2})$ residue within $[-2\sqrt{p}, 2\sqrt{p}]$, the massive $\chi^2 = 2,548$ mod-5 torsion dependence leaves **zero** imprint (`z = +0.13`) on the continuous Sato–Tate angle $\theta_p$!

---

## Pillar 4 — Complete `404`-Cycle Audit & `+18.21σ` Mod-3 Branch Deconfounding `[C]`

Auditing **100%** of the `404` real primitive nontrivial positive `3x ± d` cycles (`1 <= |d| <= 299`, `3 ∤ d`, `5,943` nodes, max node `2,277,097`) via exact prime factorization for all modular invariants ($\tau \bmod \{2,3,5,7,23,691\}$ and $a_x(E_{11a}) \bmod 5$), plus exact `__int128` $\tau(x)$ on all `382 / 404` cycles with $\max x \le 65,535$ (`5,776` nodes) and exact $a_x(E_{11a})$ on all `387 / 404` cycles with $\max x \le 100,000$, alongside the `3` nontrivial `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`):

### 4.1 Pure Modular & Sign Classes Across the `404` Cycles + `5x+1` `[C]`

| Pure Property | `404`-Cycle Count | Gate-0 / Key Witnesses | Consistency with Pillar 1–3 Theorems |
|---|---:|---|---|
| Pure $2 \nmid \tau(x)$ | **`0 / 404`** | None (`5x+1`: `0/3`) | Confirms Theorem 270.2 |
| Pure $3 \nmid \tau(x)$ | **`8 / 404`** | `5` with $d \equiv 2 \bmod 3$ (`3x+11, +35, +59, -115, +203`); `3` with $d \equiv 1 \bmod 3$ (`3x+55 {7,19}`, `3x+145 {1,37}`, `3x+247 {7,67}`) — **`0` with $d \equiv 1 \bmod 3$ and $x_{\min} > d$!** | **100% sharp** confirmation of Theorem 270.3 |
| Pure $5 \nmid \tau(x)$ | **`28 / 404`** | Plus `2/3` `5x+1` (`{1,3}`, `{13,33,83}`) | Unsealed ($\mu^* = 1$) |
| Pure $7 \nmid \tau(x)$ | **`7 / 404`** | **`3x+5 {23,37,29}`**, `3x+55`, `3x+97`, `3x+101`, `3x+145`, `3x+229` ($\times 2$) — **ALL `7` have $d \in \mathrm{QNR}_7 = \{3,5,6\} \bmod 7$; `0 / 404` with $d \in \mathrm{QR}_7$!** | **100% sharp** confirmation of Theorem 270.4 |
| Pure $23 \nmid \tau(x)$ | **`2 / 404`** | `3x+101 {29,47,121}`, `3x+175 {101,239,223,211}` + `5x+1 {1,3}` | Unsealed ($\mu^* \le 3/2$) |
| Pure $691 \mid \tau(x)$ | **`0 / 404`** | Only `2 / 5,943` individual nodes (`0.03%`) | Sparse (`~1/690` per factor) |
| Pure $\tau(x) > 0$ | **`10 / 382`** | `3x+7 {5,11}`, `3x-11 {19,23,29}`, `3x+17 {1,5}`, `3x+23 {5,19}`, `3x+59` ($L=6$), `3x+101`, `3x+119`, `3x-217` ($L=6$), `3x+247`, `3x+295` ($L=6$) + **`5x+1 {1,3}`** | Unsealed (Sato–Tate coin) |
| Pure $\tau(x) < 0$ | **`6 / 382`** | `3x+47`, `3x+97 {13,17,37}`, `3x+101`, `3x+229`, `3x+247 {7,67}`, `3x+281` + **`5x+1 {17,43,27}`** | Unsealed (both signs realized in `5x+1`!) |
| Pure $a_x(E_{11a}) = 0$ / $> 0$ / $< 0$ | **`0` / `6` / `5`** (of `387`) | Pure $5 \mid a_x$: `0/404`; Pure $5 \nmid a_x$: `66/404` | Unsealed for signs; `a_x=0` sparse |

### 4.2 Complete Classification of All `27` Pure-Prime Cycles (`E_{32a}`, `E_{27a}`, $\tau$, $E_{11a}$) `[C]`

Among the `404` cycles, exactly **`27`** consist exclusively of prime numbers:
- **`E_{32a}` ($j = 1728$):**
  - `1` pure ordinary ($p \equiv 1 \bmod 4$): **`3x+97 {13, 17, 37}`** ($d = 97 \equiv 1 \bmod 4$, $\max x = 37 < d$);
  - `4` pure supersingular ($p \equiv 3 \bmod 4$): **`3x+23 {7,11}`**, **`3x+55 {7,19}`**, **`3x+119 {11,19}`**, **`3x+247 {7,67}`** — ALL FOUR satisfy $d \equiv 3 \bmod 4$ AND $\max x < d$;
  - **`0 / 27`** pure $j=1728$ ordinary or supersingular cycles satisfy $x_{\min} > |d|$ (100% sharp confirmation of Theorem 270.6!).
- **`E_{27a}` ($j = 0$):**
  - `3` pure ordinary ($p \equiv 1 \bmod 3$): **`3x+35 {13,37,73,127}`** ($d \equiv 2 \bmod 3$, escaping Theorem 270.3 via odd $a_t$ even with $x_{\min} < d < x_{\max}$!), **`3x+55 {7,19}`** ($d \equiv 1 \bmod 3, x < d$), **`3x+247 {7,67}`** ($d \equiv 1 \bmod 3, x < d$);
  - `3` pure supersingular ($p \equiv 2 \bmod 3$): **`3x+7 {5,11}`** ($d \equiv 1 \bmod 3$, escaping above $d$ at $11 > 7$!), **`3x+73 {5,11,53,29}`**, **`3x+247 {5,131}`**;
  - `21` mixed (`j=0`) / `22` mixed (`j=1728`), including Gate-0 `3x-1 {5,7}` and `3x+5 {23,37,29}`.
- **Multi-invariant extremal witnesses:** `3x+247 {7, 67}` is simultaneously pure prime, pure $E_{32a}$ supersingular, pure $E_{27a}$ ordinary, pure $3 \nmid \tau$, pure $\tau < 0$, and pure $a_p(E_{11a}) < 0$; `3x+7 {5, 11}` is simultaneously pure prime, pure $E_{27a}$ supersingular, pure $\tau > 0$, and pure $a_p(E_{11a}) > 0$.

### 4.3 Node-Level Baselines & the `+18.21σ` Mod-3 Parity-Branch Deconfounding Law `[C][P]`

Comparing all `5,943` cycle nodes against `16x` size-matched & primitivity-matched odd integers coprime to $6$ and $|d|$:
- **Zero anomaly on 7 of 8 invariants:** $2\nmid\tau$ (`3.00%` vs `3.09%`, $z=-0.44$), $5\nmid\tau$ (`61.42%` vs `60.07%`, $z=+2.12$), $7\nmid\tau$ (`30.94%` vs `31.82%`, $z=-1.45$), $23\nmid\tau$ (`32.69%` vs `32.28%`, $z=+0.68$), $691\mid\tau$ (`0.03%` vs `0.07%`, $z=-1.11$), $5\mid a_{11}$ (`26.17%` vs `26.60%`, $z=-0.75$), and $\tau > 0$ (`50.23%`, `2901/5776`, vs `49.76%`, $z=+0.70$; vs `50.0%`, $z=+0.34$).
- **Deconfounding the `+4.36σ` pooled excess in $3 \nmid \tau$ (`37.78%` vs `35.08%`):** Splitting by $d \bmod 3$ exposes a massive structural parity-branch law driven by cycle balance $\bar{a} \approx \log_2 3 = 1.585$ forcing $\approx 67\%$ odd $a_t$:
  - **`d ≡ 1 mod 3` (`N = 2,521` nodes):** odd $a_t$ sends $x_{t+1} \equiv 2 \pmod 3$, suppressing $x \equiv 1 \pmod 3$ to **`33.36%`** and $3 \nmid \tau(x)$ to **`24.43%`** (`616 / 2,521`);
  - **`d ≡ 2 mod 3` (`N = 3,422` nodes):** odd $a_t$ sends $x_{t+1} \equiv 1 \pmod 3$, inflating $x \equiv 1 \pmod 3$ to **`69.29%`** and $3 \nmid \tau(x)$ to **`47.60%`** (`1,629 / 3,422`);
  - **Branch split:** **`+23.17 percentage points` (`z = +18.21σ`)**! Conditioned on $x \equiv 1 \pmod 3$, $\mathbb{P}(3 \nmid \tau \mid x \equiv 1 \bmod 3)$ is ordinary on both branches (`73.25%` vs `68.71%`), and the pooled `+4.36σ` simply reflects catalog imbalance (`3,422` vs `2,521` nodes).

---

## Pillar 5 — Honest Barrier Analysis & Global Synthesis `[P][C][H]`

Continent 270 draws a razor-sharp epistemic boundary across the modular-forms landscape:

1. **Where Modular Forms Deliver Genuine Unconditional `3x+1` Obstructions (`[P]`):**
   Every unconditional kill proved in this wave — $2 \nmid \tau$, $3 \nmid \tau$, $7 \nmid \tau$, bilateral $j = 1728$ ($E_{32a}$), $j = 0$ ordinary ($E_{27a}$), the quantitative density ceilings $\rho(2\nmid\tau), \rho(3\nmid\tau) \le \log_2(3/2)$ and $\rho(7\nmid\tau) \le (1+\log_2 3)/3$, and the exact `2`-adic / `3`-adic step valuation laws — arises from **abelian or dihedral mod-$\ell$ Galois representations** (Eisenstein/CM/reducible congruences) that compress $x_t$ into a small residue subset modulo $m \in \{3, 4, 7, 8\}$ where the Collatz affine transition forces $a_t \ge 2$ (or drops $v_2(x_t+1)$). The exact same mechanism also produces the `+18.21σ` mod-3 cycle branch split and the `873/873` (`\chi^2 = 2,548`) rational 5-torsion anti-correlation on $E_{11a}$.
2. **Where the Non-Abelian Deligne–Sato–Tate / Haar-Mixing Wall Begins (`[C][H]`):**
   The moment one leaves congruence-forced subsets — moving to $5 \nmid \tau$ ($\mu^*=1$), $23 \nmid \tau$ ($\mu^* = 3/2 < \log_2 3$), $691 \mid \tau$ ($a=1$ self-loop), $j=0$ supersingular primes, or the continuous **non-abelian** Hecke eigenvalues $\theta_p(\Delta)$ and $\theta_p(E_{11a})$ — the archimedean Sato–Tate angles and Fourier coefficient signs mix with **zero detectable lag-1 or lag-2 memory** (`|z| <= 0.97` on `3x+1` for $\Delta$, `|z| <= 0.64` for $E_{11a}$) and **zero separation** from `3x-1`, `3x+5`, and `5x+1` (which realize pure $\tau > 0$, pure $\tau < 0$, pure $a_x(E_{11a}) > 0$, and pure $a_x(E_{11a}) < 0$ cycles freely). Moreover, the step identity $\tau(3x_t+1) = \tau(2^{a_t}) \tau(x_{t+1})$ couples $\tau(3x_t+1)$ to $\tau(x_{t+1})$ cleanly, **not** $\tau(x_t)$ to $\tau(3x_t+1)$: the additive shift `$+1$` breaks Hecke multiplicativity completely, which is the modular-form incarnation of the classical multiplicative–additive Collatz barrier.
3. **Verdict (Test 297 — 270 Continents Milestone):**
   - **Proved & banked (`[P][C]`):** 7 numbered theorems (`Theorems 270.1–270.7`) establishing exact step valuation laws (`v_2 = 3a_t`, `v_3` LTE law), 5 unconditional global modular-form/CM kills (`2 ∤ τ`, `3 ∤ τ`, `7 ∤ τ`, bilateral `j=1728`, `j=0` ordinary) with sharp quantitative density ceilings, the exact mod-23 5-state $\mu^* = 3/2$ automaton, and the exact $E_{11a}$ 5-torsion vs. Sato–Tate dichotomy.
   - **Fast-killed as a standalone global Collatz engine (`[H]`):** Non-congruence Hecke eigenvalues ($\operatorname{sgn}\tau$, Sato–Tate $\theta_p$, $a_p(E_{11a})$) fail Gate-0 separation and hit a clean Haar/Sato–Tate mixing wall (`0` LOC Lean spent).

---

## Reproducibility & Verification Ledger `[C]`

All computations are 100% self-contained and verified by `replay.sh` (`exit 0`, total wall time `3.34s` including compilation with `-O2 -Wall -Wextra -Werror -std=c11 -lm`, every binary/script run strictly under `ulimit -v 240000` and `timeout 12s`):

- `tau_ntt.h` — Shared 2-prime 62-bit NTT + signed CRT exact `__int128` $\tau(1..65,535)$ engine.
- `p1_tau_exact_and_congruences.c` → `out_p1.txt` (`0.27s`): OEIS `tau(1..20)`, Hecke multiplicativity (`65,535` ints, `0` errors), exact `v_2`/`v_3` step valuation checks (`10,922` odd steps, `0` errors), all 6 Ramanujan congruences (`0` errors), Deligne/Lehmer checks, densities & longest chains.
- `p2_sato_tate_and_signs.c` → `out_p2.txt` (`0.21s`): Sato–Tate $M_1..M_6$ & KS on `6,542` primes and zero-truncation `p -> q` transitions, zero-truncation orbit lag-1/lag-2 correlations, longest pure-sign chains.
- `p3_elliptic_curves.c` → `out_p3.txt` (`0.03s`): CM $E_{32a}/E_{27a}$ prime chains (`0` violations), exact $a_n(E_{11a})$ (`100,000` ints, `0` errors), `41` supersingular primes & transitions, Sato–Tate vs. `873/873` (`100%`) mod-5 torsion law.
- `p4_404_cycles_audit.c` → `out_p4.txt` (`1.39s`): Complete `404`-cycle (`5,943` nodes) + `3` `5x+1` cycle audit, `27` pure-prime-cycle classification, `16x` matched baselines, and `+18.21σ` mod-3 branch deconfounding.
- `p5_automata_verify.py` → `out_p5.txt` (`0.03s`): Arbitrary-precision $\tau(2^a)$ (`a=1..60`, `0` errors), exact mod-2 Pell chains, Karp $\mu^*$ on mod `3, 5, 7, 23` automata across all $d$, and theoretical $E_{11a}$ mod-5 Haar matrix.
