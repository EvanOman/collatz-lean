# Wave 152A — Continent 273 (Real-Quadratic Infinite-Unit Collatz Dynamics: Global $\mathbb{Z}[\sqrt 3]$ Uniqueness & Isotropy, 100% Norm-Divergent Saddles, Two-Ray $S/K>2$ Seesaw Cycles, & $\mathbb{Z}[\varphi]$ Zero-Measure Escape Chute, Test 300 — Tricentennial Test Milestone) & Continent 274 (Cubic & Quartic Higher Reciprocity: 211 Zero-Float Valuation-Coupled Kills, Exact Same-Sign Jacobi-Sum Eisenstein/Gaussian Prime-Phase Laws, & Kummer Trichotomy, Test 301)

> **Wave:** 152A (Continents `273–274`, Elimination Filter Tests `300–301` — **Tricentennial Elimination Filter Test Milestone**, **Candidate Dossier `#103`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 273 (Test 300 — Tricentennial Test Milestone): Real-Quadratic Infinite-Unit Collatz Dynamics & The Real-Quadratic Twin Barrier

# Wave 152A-A — Continent 273 (Elimination Filter Test 300 — Tricentennial Test Milestone)
## Real-Quadratic Infinite-Unit Collatz Dynamics in Euclidean Rings ($\mathbb{Z}[\sqrt 3], \mathbb{Z}[\sqrt 6], \mathbb{Z}[\sqrt 7], \mathbb{Z}[\sqrt 2], \mathbb{Z}[\varphi]$): Global Uniqueness of the Isotropic Twin, Reflecting-Barrier Norm Explosion, Two-Branch Diophantine Resonances, Supercritical 1D Escape Chutes, & The Real-Quadratic Infinite-Unit Twin Barrier

**Wave:** 152A-A (`Continent 273`, **Elimination Filter `Test 300` — Tricentennial Milestone**; Stage-1 exact proof construction + `__int128` C11 / arbitrary-precision Python verification; `0` LOC Lean per `docs/METHODOLOGY.md`)  
**Status:** Independently replay-verified (`p1_classification_and_conjugacy.py`, `p2_zsqrt3_atlas.c`, `p3_saddles_and_rings.c`, `p4_exact_verify_and_analysis.py`, `replay.sh`; `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` errors; full 4-stage replay over **`1,699,830`** exact `__int128` starting points completes in **`4.73 s`** under `ulimit -v 240000` and `timeout 12s` per binary/script, `EXIT 0`).  
**Epistemic Legend:** `[P]` unconditionally proved mathematically · `[C]` certified exact computation (zero overflows, zero algebraic errors) · `[R: ...]` refuted / eliminated or conditional on an external theorem · `[H]` heuristic scaling or global barrier assessment.

---

## Executive Summary of Headline Results

Directing $\pi$-Syracuse Collatz dynamics into **real quadratic rings of integers** $\mathcal{O}_K$ ($K = \mathbb{Q}(\sqrt D)$, $D > 1$ squarefree) opens the virgin **infinite-unit, split-Archimedean regime** ($\mathcal{O}_K^\times \cong \{\pm 1\} \times \mathbb{Z}$ by Dirichlet's Unit Theorem, two independent real embeddings $(\sigma_1, \sigma_2) \in \mathbb{R}^2$, indefinite norm $N(z) = \sigma_1(z)\sigma_2(z) \in \mathbb{Z}$), complementing `Continent 262`'s finite-unit imaginary-quadratic atlas ($\mathbb{Z}[\sqrt{-2}], \mathbb{Z}[i], \mathbb{Z}[\omega], \mathbb{Z}[\omega_7]$). Every structural expectation inherited from $\mathbb{Z}$ and $\mathbb{C}$ shatters under six clean unconditional theorems and certified computations:

| # | Headline Theorem / Discovery | Epistemic Tag | Key Certified Numbers & Gate-0 Contrast |
|---|---|---|---|
| **1** | **Theorem 273.1 (Global Uniqueness of Doubly-Contracting $\mathbb{F}_2$-Parity Norm-$(3/4)$ Real-Quadratic Maps):** Across **ALL infinitely many real quadratic number fields** $\mathbb{Q}(\sqrt D)$ ($D > 1$ squarefree, **all class numbers $h_K \ge 1$**), **$\mathbb{Z}[\sqrt 3]$ ($D = 3$) is the UNIQUE ring** admitting $\pi, \alpha \in \mathcal{O}_K$ with $|N(\pi)| = 2$, $|N(\alpha)| = 3$, and double contraction $\lambda_1 < 0, \lambda_2 < 0$. Moreover, its unique solution ($\alpha/\pi^2 = \pm\frac{\sqrt 3}{2}$, i.e., $\alpha_1 = \pm(3+2\sqrt 3)$ for $\pi = 1+\sqrt 3$) is **automatically exact isotropic** ($\lambda_1 = \lambda_2 = \frac{1}{2}\log(3/4) = -0.143841$). Every admissible prime pair in all 6 other norm-Euclidean rings ($D \in \{6, 7, 19, 33, 57, 73\}$) and every $k \ne 1$ unit twist in $\mathbb{Z}[\sqrt 3]$ is a **hyperbolic saddle** ($\lambda_1\lambda_2 < 0$). | `[P]` + `[C]` | Complete classification of all `16` norm-Euclidean fields (`7` admit $|N(\pi)|=2, |N(\alpha)|=3$; `6` have $\mathcal{W}(K) = \emptyset$, only $D=3$ has $|\mathcal{W}(K)| = 1$). Exact algebraic proof bounds $D < 64$ via $\beta = \alpha\bar\pi^2$ ($|N(\beta)|=12$, $|\sigma_i(\beta)| < 4$). |
| **2** | **Theorem 273.2 & 273.3 (Ramified Valuation-Norm Divisibility Law & Universal $\pi$-Adic Bernoulli Conjugacy):** Whenever $(2) = (\pi)^2$ ramifies, $(\pi^a)$ is Galois-invariant, forcing **$2^{\lceil a(z)/2 \rceil} \mid (N(\alpha)N(z) - N(\delta))$** identically (`0` violations across `7` maps), hence $2^{a(z)} \le (3|N(z)|+1)^2$ unconditionally for $|N(\alpha)| = 3, |N(\delta)| = 1$. Meanwhile, the parity-vector map $Q_{12}: \mathcal{O}_K/(\pi^{12}) \xrightarrow{\sim} \{0,1\}^{12}$ is an exact bijection (`4096/4096`, `0` collisions) across all `6` binary real-quadratic maps—including **split-2 $\mathcal{O}_{33}$**, where $\widehat{\mathcal{O}}_{(\pi)} \cong \mathbb{Z}_2$ as topological rings (64-bit Hensel root `0x26bb657c6d214c38`, `0/100` mod-$2^{50}$ errors). | `[P]` + `[C]` | Matches `C262` (`4096/4096`, $\widehat{\mathcal{O}}_{(\omega_7)} \cong \mathbb{Z}_2$) and real `3x+1`: **100% identical** local $\pi$-adic Haar valuation law $\mathbb{P}(a_t=k) = 2^{-k}$, $\mathbb{E}[a_t] = 2$, and algebraic norm drift $\log(3/4)$. |
| **3** | **Theorem 273.6 (Unconditional 100% Global Norm Divergence of Norm-$(3/4)$ Uniform Saddles & Reflecting-Barrier Norm Explosion):** Because $+1$ acts as an $O(1)$ reflecting barrier in the contracting embedding $\sigma_{\mathrm{con}}$, a hyperbolic saddle with $\lambda_1 < 0 < \lambda_2$ pins $\frac{1}{t}\log|\sigma_{\mathrm{con}}| \to 0$ while $\sigma_{\mathrm{exp}}$ grows at $+\lambda_{\max}^+ > 0$, forcing **$\frac{1}{t}\log|N(z_t)| \to +\lambda_{\max}^+ > 0 \gg \lambda_1+\lambda_2 = \log(3/4)$**. Combined with Theorem 273.2, we prove **UNCONDITIONALLY (`[P]`)** that $T_{-\sqrt 3, 1+\sqrt 3, +1}$ ($\mathbb{Z}[\sqrt 3]$), $T_{3-\sqrt 6, 2+\sqrt 6, +1}$ ($\mathbb{Z}[\sqrt 6]$), and $T_{-(2+\sqrt 7), 3+\sqrt 7, +1}$ ($\mathbb{Z}[\sqrt 7]$) have **ZERO cycles** and **100% exponential divergence** of both $|\sigma_2(z_t)|$ and $\max(|N(z_t)|, |N(z_{t+1})|) \ge c|\sigma_2(z_t)|^{1/3}$! Even **unit-multiplier $|N(\alpha)| = 1$** maps in $\mathbb{Z}[\sqrt 2]$ (naive norm drift $-\log 4 = -1.3863$) suffer `90.69%–99.86%` norm-divergent escape! | `[P]` + `[C]` | 150-digit multi-trajectory slopes match $\hat\lambda_{|N|} = \lambda_{\max}^+ > 0$ across all `7` saddles (`+1.188` vs `+1.173`, `+0.997` vs `+1.002`, `+0.203` vs `+0.188` for unit $1+\sqrt 2$). Fundamental-domain unit reduction $T_{\mathrm{red}}(z)$ kills the barrier and flips all `6` saddles from `91–100%` escape to **`0.00%` escape**! |
| **4** | **Isotropic $\mathbb{Z}[\sqrt 3]$ Cycle Explosion, 2D Orthogonal Seesaw, Two-Branch Resonance Law, & Sign-Parity Selection (`Theorems 273.4–273.5`):** Exhaustive `__int128` scans of `180,600` starts (`|a|,|b| \le 300`, `0` escapes, `0` overflows, peak coordinate $10^{24.47}$) certify **`21` cycles** for $T_{+(3+2\sqrt 3)}$ (`3` exact proved fixed points + `1` 2-cycle + `15` Ray-1 cycles + `2` Ray-2 cycles) and **`4` cycles** for $T_{-(3+2\sqrt 3)}$ (`1` fixed point + `1` unit 2-cycle + `1` Ray-1 42-cycle + `1` Ray-2 13-cycle). Every nontrivial high-period cycle locks onto one of **two orthogonal Diophantine rays**: **Ray 1** ($S/K \approx \rho_1 = \frac{\log(3+2\sqrt 3)}{\log(1+\sqrt 3)} = 1.856882$, monster convergent **`13/7`** with $|N(\pi^{13}-\alpha_1^7)| = \mathbf{11}$!) or **Ray 2** ($S/K \approx \rho_2 = \frac{\log(2\sqrt 3-3)}{\log(\sqrt 3-1)} = \mathbf{2.461169 > 2 = \mathbb{E}[a_t]}$!, hosting `K=14, S=34` with **`26.10%` basin**, `K=37, S=91`, and `K=13, S=32` — **strictly above the Haar mean valuation `2`**, impossible in $\mathbb{Z}$ or $\mathbb{C}$!). | `[P]` + `[C]` | All `155 / 155` cycles across all rings pass exact arbitrary-precision Böhm–Sontacchi $(\pi^S - \alpha^K)z_0 = B(w)$ with `0` errors. Sign-parity rules (`S == K mod 2` for $+\alpha_1$ Ray 2; $K$ even / $S$ even for $-\alpha_1$ Rays 1/2) explain `100%` of observed $(K, S)$ with `0` violations. |
| **5** | **Theorem 273.7 (Zero-Measure Supercritical 1D Escape Chute Inside Isotropic $\mathbb{Z}[\varphi]$):** In $\mathbb{Z}[\varphi]$ ($\pi = 2$ inert, $\mathbb{F}_4$ unit-offset, $\mathbb{E}[v_2] = 4/3$), the isotropic map $T_{+\sqrt 5, 2, +u}$ ($\lambda_1 = \lambda_2 = -0.11948 < 0$) has `0.00%` escapes (`92` cycles over `67,800` starts). Shockingly, its **sign-flipped isotropic twin $T_{-\sqrt 5, 2, +u}$** (identical $\lambda_1 = \lambda_2 = -0.11948 < 0$ and exact $\mathbb{F}_4$ Haar preservation!) contains an **exact 2-step-invariant 1D integer line** $\mathcal{L} = \{a + \varphi : a \in \mathbb{Z}\}$ (Haar measure `0`) on which $T^2|_{\mathcal{L}}$ reduces to a supercritical mod-8 Conway map $F(a) \in \{\frac{5a\pm 1}{4}, \frac{5a}{4}, \frac{5a\pm 2}{8}\}$ (drift $\approx +0.050$ per 2 steps), capturing **`3.50%` (`2,370 / 67,800`)** of the lattice and launching orbits to $|a| > 10^{198}$! | `[P]` + `[C]` | Exact identity $T^2(a+\varphi) = F(a)+\varphi$ verified on all `10,001` integers $a \in [-5000, 5000]$ (`0` violations); `100%` (`2,370/2,370`) of non-cycling orbits in `|a|,|b| <= 150` enter $\mathcal{L}$ (`MS = 0`). |
| **6** | **Test 300 Elimination Verdict (The Real-Quadratic Infinite-Unit Twin Barrier):** Moving from $\mathbb{Z}$ (rank-0 units, 1 real place) $\to$ imaginary quadratic `C262` (rank-0 units, 1 complex place) $\to$ real quadratic `C273` (rank-1 infinite units, 2 real places) eliminates any global Collatz argument resting on UFD/Euclidean arithmetic, $\mathbb{F}_2$ Bernoulli conjugacy, and negative algebraic-norm drift—now by **three independent, proved mechanisms**: (i) **reflecting-barrier norm explosion** (`100%` divergence despite $\log(3/4)$ drift), (ii) **two-branch orthogonal-seesaw cycle proliferation** (`21` cycles including $S/K > 2$ and $|N(D)|/3^K > 10^8$), and (iii) **zero-measure supercritical invariant sub-manifolds** draining positive-density lattice basins even under exact isotropic contraction. | `[P]` + `[C]` + `[R]` + `[H]` | Complete 3-regime comparison table against `3x+1`, `3x-1`, `5x+1`, `404` real cycles, and `C262`'s 4 imaginary quadratic rings. |

---

## Pillar 1 — Exact Algebraic Classification, Global Uniqueness of $D = 3$, Ramified Divisibility, & Universal $\pi$-Adic Conjugacy (`[P]` + `[C]`)

### 1.1 Exact Setup and the Unit-Twist Phase Transition (`[P]`)

Let $K = \mathbb{Q}(\sqrt D)$ ($D > 1$ squarefree) be a real quadratic number field with ring of integers $\mathcal{O}_K = \mathbb{Z}[\omega_D]$ ($\omega_D = \frac{1+\sqrt D}{2}$ if $D \equiv 1 \pmod 4$, else $\omega_D = \sqrt D$), two real embeddings $\sigma_1, \sigma_2: K \hookrightarrow \mathbb{R}$ ($\sigma_1(\sqrt D) = +\sqrt D$, $\sigma_2(\sqrt D) = -\sqrt D$), indefinite algebraic norm $N(z) = \sigma_1(z)\sigma_2(z) \in \mathbb{Z}$, and fundamental unit $\varepsilon > 1$ ($|N(\varepsilon)| = 1$, $\mathcal{O}_K^\times = \{\pm \varepsilon^k : k \in \mathbb{Z}\}$).

Whenever $\mathcal{O}_K$ contains prime elements $\pi$ with $|N(\pi)| = 2$ (forcing $\mathcal{O}_K/(\pi) \cong \mathbb{F}_2$) and $\alpha$ with $|N(\alpha)| = 3$, we define the exact $\pi$-Syracuse map on $\pi$-odd elements ($\pi \nmid z$) with unit offset $\delta \in \mathcal{O}_K^\times$ (default $\delta = +1$):
$$T_{\alpha, \pi, \delta}(z) \;:=\; \frac{\alpha z + \delta}{\pi^{a(z)}}, \qquad a(z) \;:=\; v_\pi(\alpha z + \delta) \;\ge\; 1.$$
Since $|N(\alpha)| = 3 \nmid |N(\delta)| = 1$, $\alpha z + \delta \ne 0$ for every $z \in \mathcal{O}_K$, so $T_{\alpha, \pi, \delta}$ is globally well-defined on $\pi$-odd elements with $\mathbb{P}_\nu(a_t = a) = 2^{-a}$, $\mathbb{E}_\nu[a_t] = 2$, and naive algebraic norm drift $\mathbb{E}_\nu[\log(|N(\alpha)|/|N(\pi)|^{a_t})] = \log(3/4) = -0.287682\dots$.

For any base pair $(\alpha_0, \pi)$ and the infinite unit-twisted family $\alpha_k := \pm \varepsilon^k \alpha_0$ ($k \in \mathbb{Z}$), the two real-embedding Lyapunov exponents under the $\pi$-adic Haar measure $\nu$ ($\mathbb{E}[a_t] = 2$) are:
$$\lambda_1(k) \;:=\; \log|\sigma_1(\alpha_0)| + k\log\varepsilon - 2\log|\sigma_1(\pi)|, \qquad \lambda_2(k) \;:=\; \log|\sigma_2(\alpha_0)| - k\log\varepsilon - 2\log|\sigma_2(\pi)|.$$
Because $|\sigma_1(\varepsilon)\sigma_2(\varepsilon)| = 1$ and $|N(\alpha_0)|/|N(\pi)|^2 = 3/4$, their sum is identically constant across all $k \in \mathbb{Z}$:
$$\lambda_1(k) + \lambda_2(k) \;\equiv\; \log\left(\frac{3}{4}\right) \;=\; -0.28768207\ldots \;<\; 0.$$
Define the **doubly-contracting window** $\mathcal{W}(\alpha_0, \pi) := \{k \in \mathbb{Z} : \lambda_1(k) < 0 \text{ and } \lambda_2(k) < 0\}$.

**Proposition 273.1A (At-Most-One Doubly-Contracting Twist Criterion `[P]`):**
1. $k \in \mathcal{W}(\alpha_0, \pi) \iff -\log(4/3) < \lambda_1(k) < 0 \iff 0 < 2\log|\sigma_1(\pi)| - \log|\sigma_1(\alpha_0)| - k\log\varepsilon < \log(4/3)$.
2. For every real quadratic field $K$, the fundamental unit satisfies $\varepsilon \ge \varphi = \frac{1+\sqrt 5}{2}$, hence $\log\varepsilon \ge \log\varphi = 0.481212 > 0.287682 = \log(4/3)$ (and for $D \not\equiv 5 \pmod 8$ where $2$ is not inert, $\varepsilon \ge 1+\sqrt 2$, $\log\varepsilon \ge 0.881374 > 3\log(4/3)$). Consequently, **at most ONE integer $k \in \mathbb{Z}$ can ever lie in $\mathcal{W}(\alpha_0, \pi)$**, and $|\mathcal{W}(\alpha_0, \pi)| = 1$ if and only if
   $$\big(2\log|\sigma_1(\pi)| - \log|\sigma_1(\alpha_0)|\big) \bmod \log\varepsilon \;\in\; \big(0,\, \log(4/3)\big).$$
3. Twisting $\pi \mapsto \pm \varepsilon^m \pi$ shifts $\lambda_1(k)$ by $-2m\log\varepsilon$, which merely translates $k \mapsto k + 2m$ and leaves $|\mathcal{W}|$ invariant. $\blacksquare$

### 1.2 Global Uniqueness Across ALL Real Quadratic Fields (`[P]` + `[C]`)

Remarkably, the condition $|\mathcal{W}| = 1$ is not merely rare—it selects a **unique field across all infinitely many real quadratic number fields**, regardless of class number:

**Theorem 273.1 (Global Uniqueness and Automatic Isotropy of $D = 3$ `[P]`):**
Across **all** real quadratic number fields $K = \mathbb{Q}(\sqrt D)$ ($D > 1$ squarefree, of any class number $h_K \ge 1$), **$\mathcal{O}_3 = \mathbb{Z}[\sqrt 3]$ is the unique ring of integers** admitting elements $\pi, \alpha \in \mathcal{O}_K$ with $|N(\pi)| = 2$, $|N(\alpha)| = 3$, and simultaneous contraction $\lambda_1 < 0, \lambda_2 < 0$. Moreover, every doubly-contracting pair in $\mathbb{Z}[\sqrt 3]$ satisfies $\alpha / \pi^2 = \pm\frac{\sqrt 3}{2}$ (uniquely $\alpha = \pm\varepsilon^{2m+1}\sqrt 3$ for $\pi = \pm\varepsilon^m(1+\sqrt 3)$) and is **automatically exact isotropic**:
$$\lambda_1 \;=\; \lambda_2 \;=\; \frac{1}{2}\log\left(\frac{3}{4}\right) \;=\; \log\left(\frac{\sqrt 3}{2}\right) \;\approx\; -0.14384104.$$

*Proof.* Set $\beta := \alpha \bar\pi^2 \in \mathcal{O}_K$. Since $\pi\bar\pi = N(\pi) = \pm 2$, we have $\alpha/\pi^2 = \pm \beta / 4$, so $|N(\beta)| = |N(\alpha)||N(\pi)|^2 = 12$, while $\lambda_1 < 0$ and $\lambda_2 < 0$ hold if and only if $|\sigma_1(\beta)| < 4$ and $|\sigma_2(\beta)| < 4$. Because $\pm 12$ is not a square in $\mathbb{Z}$, $\beta \notin \mathbb{Z}$. Write $\beta = \frac{u + v\sqrt D}{2}$ with $u, v \in \mathbb{Z}$, $u \equiv v \pmod 2$, $v \ne 0$ (and $2 \mid u, v$ whenever $D \not\equiv 1 \pmod 4$). Using $\max(|x+y|, |x-y|) = |x| + |y|$, double contraction is equivalent to the simultaneous conditions:
$$|u| + |v|\sqrt D \;<\; 8 \qquad \text{and} \qquad u^2 - D v^2 \;=\; \pm 48.$$
In addition, existence of $|N(\pi)| = 2$ rules out $2$ inert ($D \not\equiv 5 \pmod 8$), and existence of $|N(\alpha)| = 3$ rules out $3$ inert ($D \not\equiv 2 \pmod 3$).
- **Case 1 ($D \equiv 2, 3 \pmod 4$):** Here $u = 2a, v = 2b$ with $|b| \ge 1$, so $|a| + |b|\sqrt D < 4$ forces $D < 16$ and $a^2 - Db^2 = \pm 12$. The only squarefree $D < 16$ with $D \equiv 2, 3 \pmod 4$ and $D \not\equiv 2 \pmod 3$ are $D \in \{3, 6, 7, 10, 15\}$.
  - For $D \in \{6, 7, 10, 15\}$: $2\sqrt D > 4.89 > 4$ forces $|b| = 1$, and $|a| < 4 - \sqrt D < 1.56$ forces $|a| \in \{0, 1\}$; none of $-D, 1-D$ equals $\pm 12$.
  - For $D = 3$: $|a| + |b|\sqrt 3 < 4$ forces $|b| \in \{1, 2\}$. For $|b| = 1$, $a^2 - 3 = \pm 12$ has no integer solution. For $|b| = 2$, $2\sqrt 3 = 3.464 < 4$ forces $a = 0$, giving the unique solutions $\beta = \pm 2\sqrt 3$ ($N(\beta) = -12$, $|\sigma_1(\beta)| = |\sigma_2(\beta)| = 2\sqrt 3 < 4$).
- **Case 2 ($D \equiv 1 \pmod 8$):** Here $|v|\sqrt D < 8$ with $|v| \ge 1$ forces $D < 64$. The only squarefree $D < 64$ with $D \equiv 1 \pmod 8$ and $D \not\equiv 2 \pmod 3$ are $D \in \{33, 57\}$. For both, $2\sqrt D > 11.4 > 8$ forces $|v| = 1$:
  - $D = 33$: $u^2 - 33 = \pm 48 \implies u = \pm 9$, violating $|u| + \sqrt{33} = 14.74 < 8$.
  - $D = 57$: $u^2 - 57 = \pm 48 \implies u = \pm 3$, violating $|u| + \sqrt{57} = 10.55 < 8$.

Hence $D = 3$ with $\beta = \pm 2\sqrt 3$ (equivalently $\alpha/\pi^2 = \pm\frac{\sqrt 3}{2}$) is the unique solution across all real quadratic fields, and automatically satisfies $|\sigma_1(\alpha/\pi^2)| = |\sigma_2(\alpha/\pi^2)| = \frac{\sqrt 3}{2}$. $\blacksquare$

*(Remark on $\mathbb{Z}[\sqrt 6]$: An independent structural obstruction kills $\mathcal{W}(\mathbb{Z}[\sqrt 6])$ directly: both $2$ and $3$ ramify with $\pi^2 = (2+\sqrt 6)^2 = 2\varepsilon$ and $\alpha_0^2 = (3+\sqrt 6)^2 = 3\varepsilon$, so $\sigma_1(\alpha_k / \pi^2) = \varepsilon^{k-1/2}\frac{\sqrt 3}{2}$ has a half-integer exponent of $\varepsilon$, pinning $\lambda_1(k)$ at the exact midpoint $\frac{1}{2}\log\varepsilon \pmod{\log\varepsilon}$ and forcing $\max(\lambda_1, \lambda_2) \ge \frac{1}{2}\log\frac{3(5+2\sqrt 6)}{4} = +1.002375 > 0$.)*

**Complete Classification of All 16 Norm-Euclidean Real Quadratic Fields (`p1_classification_and_conjugacy.py`, `[C]`):**

| $D$ | $p = 2$ | $p = 3$ | Admissible ($|N|=2,3$) | Fundamental Unit $\varepsilon$ | $N(\varepsilon)$ | $\log\varepsilon$ | $|\mathcal{W}(K)|$ | $\min_k \max(\lambda_1, \lambda_2)$ | Regime |
|---:|---|---|---|---:|---:|---:|---:|---:|---|
| 2 | ramified | inert | No | $1 + \sqrt 2$ | $-1$ | 0.88137 | 0 | — | No $|N|=3$; unit maps studied in Pillar 3 |
| **3** | **ramified** | **ramified** | **Yes** | **$2 + \sqrt 3$** | **$+1$** | **1.31696** | **1** | **$-0.143841$** | **UNIQUE ISOTROPIC DOUBLY-CONTRACTING TWIN** |
| 5 | inert | inert | No | $\varphi = \frac{1+\sqrt 5}{2}$ | $-1$ | 0.48121 | 0 | — | $\mathbb{F}_4$ unit-offset studied in Pillar 3 |
| **6** | ramified | ramified | **Yes** | $5 + 2\sqrt 6$ | $+1$ | 2.29243 | **0** | $+1.002375$ | Pure hyperbolic saddle ($\varepsilon^{k-1/2}$ obstruction) |
| **7** | ramified | split | **Yes** | $8 + 3\sqrt 7$ | $+1$ | 2.76866 | **0** | $+0.842806$ | Pure hyperbolic saddle |
| 11 | ramified | inert | No | $10 + 3\sqrt{11}$ | $+1$ | 2.99322 | 0 | — | $3$ inert ($a^2 - 11b^2 \not\equiv \pm 3 \bmod 9$) |
| 13 | inert | split | No | $\frac{3+\sqrt{13}}{2}$ | $-1$ | 1.19476 | 0 | — | $2$ inert |
| 17 | split | inert | No | $4 + \sqrt{17}$ | $-1$ | 2.09471 | 0 | — | $3$ inert |
| **19** | ramified | split | **Yes** | $170 + 39\sqrt{19}$ | $+1$ | 5.82894 | **0** | $+1.430180$ | Pure hyperbolic saddle |
| 21 | inert | ramified | No | $\frac{5+\sqrt{21}}{2}$ | $+1$ | 1.56680 | 0 | — | $2$ inert |
| 29 | inert | inert | No | $\frac{5+\sqrt{29}}{2}$ | $-1$ | 1.64723 | 0 | — | $2, 3$ inert |
| **33** | **split** | ramified | **Yes** | $23 + 4\sqrt{33}$ | $+1$ | 3.82817 | **0** | $+0.611433$ | Pure saddle; $\widehat{\mathcal{O}}_{(\pi)} \cong \mathbb{Z}_2$ ring-isom! |
| 37 | inert | split | No | $6 + \sqrt{37}$ | $-1$ | 2.49178 | 0 | — | $2$ inert |
| 41 | split | inert | No | $32 + 5\sqrt{41}$ | $-1$ | 4.15913 | 0 | — | $3$ inert |
| **57** | **split** | ramified | **Yes** | $151 + 20\sqrt{57}$ | $+1$ | 5.71042 | **0** | $+0.276669$ | Closest miss ($\beta = \frac{3+\sqrt{57}}{2}, \sigma_1 = 5.275 > 4$) |
| **73** | **split** | split | **Yes** | $1068 + 125\sqrt{73}$ | $-1$ | 7.66669 | **0** | $+0.526502$ | Pure hyperbolic saddle |

*(Note: In basis $\{1, \omega_D\}$ for $D \equiv 1 \pmod 4$, $\varepsilon$ for $D = 33, 57, 73$ is $(19, 8), (131, 40), (943, 250)$, corresponding to $23+4\sqrt{33}$, $151+20\sqrt{57}$, and $1068+125\sqrt{73}$ respectively.)*

### 1.3 Ramified Valuation-Norm Divisibility Law & Universal $\pi$-Adic Bernoulli Conjugacy (`[P]` + `[C]`)

**Theorem 273.2 (Ramified Valuation-Norm Divisibility Law `[P]`):**
Let $\mathcal{O}_K$ be any quadratic ring of integers in which $(2) = (\pi)^2$ ramifies via a principal prime $\pi$ ($|N(\pi)| = 2$). Then $\bar\pi$ is an associate of $\pi$, so the ideal $(\pi^a)$ is Galois-invariant for every $a \ge 1$. Consequently, for every $\pi$-odd $z, \alpha, \delta \in \mathcal{O}_K$ with $a = v_\pi(\alpha z + \delta)$:
$$\alpha z \equiv -\delta \pmod{\pi^a} \;\implies\; \overline{\alpha z} \equiv -\bar\delta \pmod{\pi^a} \;\implies\; N(\alpha)N(z) \equiv N(\delta) \pmod{\pi^a}.$$
Since $N(\alpha)N(z) - N(\delta) \in \mathbb{Z}$ and $(\pi^a) \cap \mathbb{Z} = (2^{\lceil a/2 \rceil})\mathbb{Z}$, we obtain unconditionally:
$$2^{\lceil a(z)/2 \rceil} \;\Big|\; \big(N(\alpha) N(z) - N(\delta)\big).$$
In particular, whenever $|N(\alpha)| = 3$ and $|N(\delta)| = 1$, $N(\alpha)N(z) - N(\delta) \ne 0$ for every $z \in \mathcal{O}_K$ (since $\pm 1/3 \notin \mathbb{Z}$), yielding the universal deterministic valuation cap:
$$2^{a(z)} \;\le\; \big(3|N(z)| + 1\big)^2.$$
*Verification (`p1_classification_and_conjugacy.py`, `[C]`):* Checked across `12,899` $\pi$-odd elements spanning 7 ramified maps in $\mathbb{Z}[\sqrt 3], \mathbb{Z}[\sqrt 6], \mathbb{Z}[\sqrt 7], \mathbb{Z}[\sqrt 2]$ (reaching $a_{\max} = 13$): **`0` violations**.

**Theorem 273.3 (Universal Real-Quadratic $\pi$-Adic Parity Conjugacy & Split-2 Ring Isomorphism `[P]` + `[C]`):**
1. For any real quadratic ring $\mathcal{O}_K$, prime $\pi$ with $|N(\pi)| = 2$, and $\pi$-odd $\alpha$, the accelerated map $C(z) = z/\pi$ ($\pi \mid z$) and $(\alpha z + 1)/\pi$ ($\pi \nmid z$) induces a bijection $Q_n: \mathcal{O}_K/(\pi^n) \xrightarrow{\sim} \{0,1\}^n$ for every $n \ge 1$ (since $C^n(z_0 + \pi^n u) \equiv C^n(z_0) + u \pmod\pi$), conjugating $C$ on $\widehat{\mathcal{O}}_\pi$ homeomorphically and Haar-measure-preservingly to the one-sided Bernoulli shift $\sigma$ on $\{0,1\}^\mathbb{N}$ (matching `C262`'s Theorem 4.2 identically).
2. In **split-2 $\mathcal{O}_{33} = \mathbb{Z}[\omega_{33}]$** ($\omega_{33}^2 - \omega_{33} - 8 = 0$, $\pi = 2 + \omega_{33}$ of norm $-2$, $\alpha = 5 + 2\omega_{33}$ of norm $+3$), Hensel's lemma lifts $\omega_{33} \equiv 0 \pmod 2$ to a unique root $r_0 \in 8\mathbb{Z}_2$ with $v_2(2 + r_0) = 1$, establishing a **topological ring isomorphism $\widehat{\mathcal{O}}_{(\pi)} \cong \mathbb{Z}_2$** (exact real-quadratic analogue of `C262`'s $\mathbb{Z}[\omega_7]$).
3. *Certified Computation (`p1_classification_and_conjugacy.py`, `[C]`):*
   - Depth-12 bijection $Q_{12}$ verified with **`4096 / 4096` unique parity vectors (`0` collisions)** across all `6` binary real-quadratic systems: $\mathbb{Z}[\sqrt 3]$ ($k=1$ isotropic & $k=0$ saddle), $\mathbb{Z}[\sqrt 6]$, $\mathbb{Z}[\sqrt 7]$, $\mathbb{Z}[\sqrt 2]$ ($k=1$), and split-2 $\mathcal{O}_{33}$.
   - $\mathcal{O}_{33}$ 64-bit Hensel root: $r_0 \equiv \texttt{0x26bb657c6d214c38} \pmod{2^{64}}$ ($v_2(r_0)=3$, $v_2(2+r_0)=1$); commutativity with the ring Syracuse map verified modulo $2^{50}$ across `100` states with **`0 / 100` errors**.
   - Depth-6 $\mathbb{F}_4$-parity bijection $Q_6: \mathbb{Z}[\varphi]/(2^6) \xrightarrow{\sim} \mathbb{F}_4^6$ verified with **`4096 / 4096` unique vectors (`0` collisions)**.

---

## Pillar 2 — Isotropic $\mathbb{Z}[\sqrt 3]$ Cycle Atlas, Two-Branch Diophantine Resonances, & Unconditional Saddle Norm Divergence (`[P]` + `[C]`)

### 2.1 Exact Algebraic Structure of the Unique Isotropic Twins in $\mathbb{Z}[\sqrt 3]$ (`[P]`)

Set $\pi = 1 + \sqrt 3$ ($N = -2$), $\varepsilon = 2 + \sqrt 3 = \pi^2/2$ ($N = +1$), and $\alpha_1 = 3 + 2\sqrt 3 = \varepsilon\sqrt 3$ ($N = -3$).

**Theorem 273.4 (Exact Fixed-Point Classification & Mod-$\sqrt 3$ Lock `[P]`):**
1. **Mod-$\sqrt 3$ Image Lock:** Because $\sqrt 3 \mid \alpha_1$ and $\pi = 1 + \sqrt 3 \equiv 1 \pmod{\sqrt 3}$, every image satisfies $T_{\pm\alpha_1, \pi, \delta}(z) \equiv \delta \pmod{\sqrt 3}$. Hence every cycle element of $T_{\pm\alpha_1, \pi, +1}$ satisfies $a \equiv 1 \pmod 3$ (a density-$1/3$ absorbing residue class).
2. **Exact Fixed Points ($K = 1$):** A $\pi$-odd $z$ is fixed by $T_{\alpha, \pi, +1}$ iff $(\pi^a - \alpha)z = 1$, i.e., $\pi^a - \alpha \in \mathbb{Z}[\sqrt 3]^\times$.
   - For **$+\alpha_1 = 3 + 2\sqrt 3$**, three consecutive valuations produce units:
     $$\pi^1 - \alpha_1 = -\varepsilon \;(z = -2+\sqrt 3),\qquad \pi^2 - \alpha_1 = +1 \;(z = 1),\qquad \pi^3 - \alpha_1 = +\varepsilon^2 \;(z = 7 - 4\sqrt 3).$$
     For all $a \ge 4$, $|\sigma_1(\pi^a - \alpha_1)| \ge (1+\sqrt 3)^4 - (3+2\sqrt 3) > 49.2$ and $|\sigma_2(\pi^a - \alpha_1)| \ge (2\sqrt 3 - 3) - (\sqrt 3 - 1)^4 > 0.177$, forcing $|N(\pi^a - \alpha_1)| > 8.7 > 1$. Hence **$T_{+(3+2\sqrt 3), \pi, +1}$ has exactly 3 fixed points in $\mathbb{Z}[\sqrt 3]$**: $\{-\varepsilon^{-1}, 1, \varepsilon^{-2}\}$ (of which $1$ and $\varepsilon^{-2} = 7-4\sqrt 3$ are **totally positive**).
   - For **$-\alpha_1 = -(3+2\sqrt 3)$**, only $a = 2$ yields a unit ($\pi^2 + \alpha_1 = 7+4\sqrt 3 = \varepsilon^2$, giving $z = 7-4\sqrt 3$), while $a=1$ gives $N = -11$, $a=3$ gives $N = -23$, and $a \ge 4$ gives $|N| > 10.9$. Hence **$T_{-(3+2\sqrt 3), \pi, +1}$ has exactly 1 fixed point in $\mathbb{Z}[\sqrt 3]$**: $z = \varepsilon^{-2} = 7-4\sqrt 3$. $\blacksquare$

**The 2D Orthogonal Seesaw & Two-Branch Resonance Law (`[P]`):**
Inspecting the per-step scaling factors $|\sigma_i(\alpha_1 / \pi^a)|$ for $a \ge 1$ reveals a dramatic structural departure from $\mathbb{Z}$ and $\mathbb{C}$:
- **$a = 1$:** $|\sigma_1(\alpha_1/\pi)| = \frac{3+\sqrt 3}{2} = \mathbf{2.366 > 1}$ (expands $\sigma_1$), while $|\sigma_2(\alpha_1/\pi)| = \frac{3-\sqrt 3}{2} = \mathbf{0.634 < 1}$ (contracts $\sigma_2$).
- **$a = 2$:** $|\sigma_1(\alpha_1/\pi^2)| = |\sigma_2(\alpha_1/\pi^2)| = \frac{\sqrt 3}{2} = \mathbf{0.866 < 1}$ (both contract isotropically).
- **$a \ge 3$:** $|\sigma_1(\alpha_1/\pi^a)| \le 0.317 < 1$ (strongly contracts $\sigma_1$), while $|\sigma_2(\alpha_1/\pi^a)| = \frac{\sqrt 3}{2(\sqrt 3 - 1)^{a-2}} \ge \mathbf{1.183 > 1}$ (**expands $\sigma_2$ arbitrarily hard** as $a$ increases!).

Unlike real `3x+1` (where large $a$ always contracts) and `C262` (where a single modulus governs contraction), **both small $a = 1$ and large $a \ge 3$ are expansive along orthogonal real axes**. Consequently, the cycle denominator $N(\pi^S - \alpha^K) = (\sigma_1(\pi)^S - \sigma_1(\alpha)^K)(\sigma_2(\pi)^S - \sigma_2(\alpha)^K)$ cancels along **two distinct irrational Diophantine rays**:
1. **Ray 1 ($\sigma_1$-neutral, $\sigma_2$-pinned):** $S/K \approx \rho_1 := \frac{\log(3+2\sqrt 3)}{\log(1+\sqrt 3)} = \mathbf{1.85688207\ldots} < 2$, whose exact continued-fraction convergents are $1/1, 2/1, 11/6, \mathbf{13/7}, 1012/545, \dots$ (massive partial quotient $77$ after `13/7`!).
2. **Ray 2 ($\sigma_2$-neutral, $\sigma_1$-pinned):** $S/K \approx \rho_2 := \frac{\log(2\sqrt 3 - 3)}{\log(\sqrt 3 - 1)} = \mathbf{2.46116885\ldots} > 2 = \mathbb{E}[a_t]$, whose exact continued-fraction convergents are $2/1, 5/2, 27/11, \mathbf{32/13}, 507/206, \dots$ (large partial quotient $15$ after `32/13`!).

**Theorem 273.5 (Sign-Parity Selection Rule for Real-Quadratic Cycle Rays `[P]`):**
Since $\sigma_1(\pi) > 0$, $\sigma_2(\pi) < 0$, $\sigma_1(+\alpha_1) > 0$, and $\sigma_2(+\alpha_1) < 0$:
- For **$+\alpha_1 = 3+2\sqrt 3$**: $\sigma_1$-cancellation $\sigma_1(\pi)^S - \sigma_1(\alpha_1)^K \approx 0$ has **no parity restriction**, while $\sigma_2$-cancellation $(-1)^S|\sigma_2(\pi)|^S - (-1)^K|\sigma_2(\alpha_1)|^K \approx 0$ requires **$S \equiv K \pmod 2$** (blocking $(13, 32)$, permitting parity-compatible semiconvergents $(14, 34)$ and $(37, 91)$).
- For **$-\alpha_1 = -(3+2\sqrt 3)$**: $\sigma_1$-cancellation requires **$K$ even** (blocking $(7, 13)$, permitting multiples like $(42, 78)$), while $\sigma_2$-cancellation requires **$S$ even** (blocking $(37, 91)$, directly unlocking the exact convergent $(13, 32)$!). $\blacksquare$

### 2.2 Exhaustive Cycle Atlas of Isotropic $\mathbb{Z}[\sqrt 3]$ on $|a|, |b| \le 300$ (`p2_zsqrt3_atlas.c`, `[C]`)

All `562,000` $\pi$-odd starts across four exact `__int128` scans converged with **`0` overflows, `0` max-step hits, `0` zero-hits, and `0` mod-$\sqrt 3$ invariant violations** (empirical 1-step $\hat{\mathbb{E}}[v_\pi] = 1.999275$, empirical $\mathbb{P}(v_\pi = 1..8) = 0.50000, 0.25000, 0.12542, 0.06229, 0.03115, 0.01558, 0.00779, 0.00389$, peak transient coordinate $10^{24.47}$):

- **$T_{+(3+2\sqrt 3), 1+\sqrt 3, +1}$ (`180,600` starts, `|a|, |b| <= 300`):** **`21` cycles** (`100.000%` basin), cleanly partitioned into:
  - `4` small core cycles (`61.585%`): the `3` exact unit fixed points (`7-4\sqrt 3`, `-2+\sqrt 3`, `1`) plus `1` 2-cycle (`-8+5\sqrt 3`),
  - `2` Ray-2 cycles with **$S/K > 2$** (`31.889%` — nearly one third of the plane!),
  - `15` Ray-1 cycles **every single one having exact $S/K = 13/7$** (`6.527%`: `11` of `(7,13)`, `2` of `(14,26)`, `1` of `(28,52)`, `1` of `(35,65)`).
- **$T_{+(3+2\sqrt 3), 1+\sqrt 3, -1}$ (`180,600` starts):** Exact negated mirror of all `21` cycles with identical integer basin counts (`70815, 47134, 25929, ...`), certifying sign-involution conjugacy $z \mapsto -z$.
- **$T_{-(3+2\sqrt 3), 1+\sqrt 3, +1}$ (`180,600` starts, `|a|, |b| <= 300`):** **`4` cycles** (`100.000%` basin) — yet still spanning **both** orthogonal rays!
- **$T_{+(3+2\sqrt 3), 1+\sqrt 3, +\varepsilon}$ (`20,200` starts, `|a|, |b| <= 100`):** `18` cycles, every single one being **exact $\varepsilon \cdot z$** of a cycle of $\delta = +1$ (certifying $T_{\alpha,\pi,\varepsilon}(\varepsilon z) = \varepsilon T_{\alpha,\pi,1}(z)$).

**Complete Certified Cycle Table (All Distinct $(K, S)$ Families of $T_{\pm(3+2\sqrt 3), 1+\sqrt 3, +1}$, `p2` + `p4`, `[C]`):**

| Map | Branch | $(K, S)$ | $S/K$ | #Cyc | Representative $z_0$ | $N$ Range | $|\sigma_1|$ Range | $|\sigma_2|$ Range | Tot. Pos.? | Combined Basin | $|N(\pi^S - \alpha^K)|$ (Factorization) |
|---|---|---:|---:|---:|---|---|---|---|---|---:|---|
| $+\alpha_1$ | Core | $(1, 3)$ | 3.0000 | 1 | $7 - 4\sqrt 3$ | $[1, 1]$ | $[0.072, 0.072]$ | $[13.9, 13.9]$ | **Yes** | `39.211%` | `1` |
| $+\alpha_1$ | **Ray 2** | **$(14, 34)$** | **2.4286** | 1 | $97 - 56\sqrt 3$ | $[-179, 121]$ | $[0.0052, 6.32]$ | $[28.3, 232]$ | No | **`26.099%`** | $2{,}278{,}620{,}025 = 5^2\!\cdot\!11\!\cdot\!37\!\cdot\!239\!\cdot\!937$ |
| $+\alpha_1$ | Core | $(1, 1)$ | 1.0000 | 1 | $-2 + \sqrt 3$ | $[1, 1]$ | $[0.268, 0.268]$ | $[3.73, 3.73]$ | No | `14.357%` | `1` |
| $+\alpha_1$ | **Ray 2** | **$(37, 91)$** | **2.4595** | 1 | $1351 - 780\sqrt 3$ | $[-18899, 3901]$ | $[0.00037, 47.1]$ | $[63, 7050]$ | No | **`5.790%`** | $4.836 \times 10^{25}$ ($10^{+8.03}\!\cdot\!3^{37}$) |
| $+\alpha_1$ | **Ray 1** | **$(35, 65)$** | **1.8571** | 1 | $136 + 79\sqrt 3$ | $[-459503, 1527097]$ | $[42, 7.32\!\times\!10^5]$ | $[0.302, 9.98]$ | No | **`4.231%`** | $3.364 \times 10^{17} = 11\!\cdot\!131\!\cdot\!491\!\cdot\!77521\!\cdot\!6133921$ |
| $+\alpha_1$ | Core | $(1, 2)$ | 2.0000 | 1 | $1$ | $[1, 1]$ | $[1.00, 1.00]$ | $[1.00, 1.00]$ | **Yes** | `4.179%` | `1` |
| $+\alpha_1$ | Core | $(2, 4)$ | 2.0000 | 1 | $-8 + 5\sqrt 3$ | $[-23, -11]$ | $[0.66, 1.93]$ | $[11.9, 16.7]$ | No | `3.838%` | `1` |
| $+\alpha_1$ | **Ray 1** | **$(7, 13)$** | **1.8571** | **11** | $82 + 49\sqrt 3$ (top) | $[-56051, 28093]$ | $[153, 1.15\!\times\!10^4]$ | $[0.018, 17.8]$ | No | `1.535%` | **`11`** ($199\times$ below $3^7$!) |
| $+\alpha_1$ | **Ray 1** | **$(28, 52)$** | **1.8571** | 1 | $106 + 63\sqrt 3$ | $[-269747, 135973]$ | $[105, 2.11\!\times\!10^5]$ | $[0.142, 11.2]$ | No | `0.502%` | $3.276 \times 10^{13} = 11\!\cdot\!37\!\cdot\!73\!\cdot\!20747\!\cdot\!53149$ |
| $+\alpha_1$ | **Ray 1** | **$(14, 26)$** | **1.8571** | **2** | $1384 + 799\sqrt 3$ | $[-34019, 50557]$ | $[132, 3.18\!\times\!10^4]$ | $[0.091, 7.52]$ | No | `0.260%` | $228{,}217 = 11 \cdot 20747$ |
| $-\alpha_1$ | Core | $(2, 4)$ | 2.0000 | 1 | $1$ ($\leftrightarrow 2-\sqrt 3$) | $[1, 1]$ | $[0.268, 1.00]$ | $[1.00, 3.73]$ | No | `66.503%` | `1` |
| $-\alpha_1$ | Core | $(1, 2)$ | 2.0000 | 1 | $7 - 4\sqrt 3$ | $[1, 1]$ | $[0.072, 0.072]$ | $[13.9, 13.9]$ | **Yes** | `30.490%` | `1` |
| $-\alpha_1$ | **Ray 1** | **$(42, 78)$** | **1.8571** | 1 | $-116 - 67\sqrt 3$ | $[-204575, 491569]$ | $[4.66, 1.70\!\times\!10^5]$ | $[0.047, 24.7]$ | No | **`2.910%`** | $3.308 \times 10^{21} = 5^2\!\cdot\!11\!\cdot\!13\!\cdot\!20747\!\cdot\!C_{46\text{b}}$ |
| $-\alpha_1$ | **Ray 2** | **$(13, 32)$** | **2.4615** | 1 | $-3329 + 1922\sqrt 3$ | $[-743, 2677]$ | $[0.00165, 1.10]$ | $[2430, 10800]$ | No | **`0.097%`** | $6{,}443{,}987 = 11 \cdot 479 \cdot 1223$ |

Note two striking features: (i) **zero nontrivial cycles ($K \ge 2$) are totally positive**—every nontrivial cycle crosses mixed-sign indefinite-norm regions ($N(z) < 0$), and (ii) **every single Ray-1 denominator is divisible by `11`** because $\pi^{13} - \alpha_1^7$ (exact norm `11`, `199x` below $3^7$) divides $\pi^{13m} - \alpha_1^{7m}$!

### 2.3 Unconditional 100% Norm Divergence of Uniform Saddles & Reflecting-Barrier Norm Explosion (`[P]` + `[C]`)

Why does naive algebraic-norm drift $\log(3/4) < 0$ fail catastrophically on hyperbolic saddles ($\lambda_1 < 0 < \lambda_2$)? Because in $\mathbb{R} \times \mathbb{R}$, $|N(z)| \to \infty$ does **not** force both $|\sigma_1(z)|, |\sigma_2(z)| \to \infty$. When $\lambda_1 < 0 < \lambda_2$, the additive $+1$ acts as a **reflecting barrier at $O(1)$** in the contracting coordinate $\sigma_1$, pinning $\frac{1}{t}\log|\sigma_1(z_t)| \to 0$ instead of $\lambda_1 < 0$, while $\log|\sigma_2(z_t)|$ grows at $+\lambda_2 > 0$. Consequently, the product norm $|N(z_t)| = |\sigma_1(z_t)||\sigma_2(z_t)|$ **explodes exponentially** at rate $+\lambda_2 > 0$!

Whenever the saddle is **uniform** ($|\sigma_1(\pi)| > 1$, $|\sigma_1(\alpha)| < |\sigma_1(\pi)|$, $|\sigma_2(\pi)| < 1$, $|\sigma_2(\alpha)| > |\sigma_2(\pi)|$), we turn this mechanism into a **100% unconditional theorem**:

**Theorem 273.6 (Unconditional 100% Global Norm Divergence of Norm-$(3/4)$ Real-Quadratic Collatz Maps `[P]`):**
Each of the three $\mathbb{F}_2$-parity, Bernoulli-conjugate, $\log(3/4)$-norm-drift Euclidean Collatz maps
$$T_{-\sqrt 3,\, 1+\sqrt 3,\, +1} \text{ on } \mathbb{Z}[\sqrt 3], \qquad T_{3-\sqrt 6,\, 2+\sqrt 6,\, +1} \text{ on } \mathbb{Z}[\sqrt 6], \qquad T_{-(2+\sqrt 7),\, 3+\sqrt 7,\, +1} \text{ on } \mathbb{Z}[\sqrt 7]$$
has **ZERO cycles anywhere in $\mathcal{O}_K$**, and **EVERY $\pi$-odd orbit $(z_t)_{t \ge 0}$ diverges exponentially** in both $|\sigma_2(z_t)| \to +\infty$ and $\max(|N(z_t)|, |N(z_{t+1})|) \ge c\,|\sigma_2(z_t)|^{1/3} \to +\infty$.

*Proof.* Set $a_i := |\sigma_i(\alpha)|$, $p_i := |\sigma_i(\pi)|$. In all three rings, $p_1 > a_1$, $p_2 < 1 < a_2/p_2$, giving exact contraction radius $R_1 := (p_1 - a_1)^{-1}$ and escape threshold $R_2 := (a_2 - p_2)^{-1}$:
1. **Uniform $\sigma_1$-contraction:** For every $a_t \ge 1$, $|\sigma_1(T(z))| \le \frac{a_1|\sigma_1(z)| + 1}{p_1}$, so $|\sigma_1(z_t)| - R_1 \le (a_1/p_1)^t(|\sigma_1(z_0)| - R_1) \to 0$. Thus every orbit enters $|\sigma_1| \le R_1 + \frac{1}{2}$ in finite time and remains there forever.
2. **Uniform $\sigma_2$-escape:** Since $p_2 < 1$, dividing by $p_2^{a_t}$ ($a_t \ge 1$) amplifies by $\ge p_2^{-1}$, giving $|\sigma_2(T(z))| - R_2 \ge (a_2/p_2)(|\sigma_2(z)| - R_2)$. Hence any point with $|\sigma_2(z)| > R_2$ diverges strictly monotonically and exponentially at rate $\ge a_2/p_2$ (`2.3660` for $\mathbb{Z}[\sqrt 3]$, `12.1237` for $\mathbb{Z}[\sqrt 6]$, `1.8229` for $\mathbb{Z}[\sqrt 7]$).
3. **Exhaustive compact-core elimination (`p1_classification_and_conjugacy.py`, `[C]`):** Any orbit failing to escape must enter the finite compact box $\{|\sigma_1(z)| \le R_1 + \frac{1}{2},\; |\sigma_2(z)| \le R_2\}$.
   - In $\mathbb{Z}[\sqrt 6]$ ($R_1 = 0.2565, R_2 = 0.2000$): the box contains **`0` $\pi$-odd lattice points** (indeed $(R_1 + \frac{1}{2})R_2 = 0.151 < 1$, impossible since $|N(z)| \ge 1$!).
   - In $\mathbb{Z}[\sqrt 3]$ ($R_1 = 1, R_2 = 1$) and $\mathbb{Z}[\sqrt 7]$ ($R_1 = 1, R_2 = 3.4305$): the box contains **exactly `2` $\pi$-odd points** $\{-1, +1\}$, and both jump strictly past $R_2$ in $\le 2$ steps (for $-\sqrt 3$: $-1 \to 1 \to -2+\sqrt 3$ with $|\sigma_2| = 3.732 > 1$; for $-(2+\sqrt 7)$: both exit $|\sigma_2| > 3.4305$ in $\le 2$ steps). Thus **zero cycles exist** and $|\sigma_2(z_t)| \to +\infty$ exponentially for every $\pi$-odd $z_0$.
4. **Unconditional exponential norm divergence via Theorem 273.2:** Since $|N(\alpha)| = 3$, Theorem 273.2 bounds $2^{a_t} \le (3|N(z_t)|+1)^2$. Whenever $|N(z_t)| \le \frac{1}{2a_1}|\sigma_2(z_t)|$, we have $|\sigma_1(z_t)| = |N(z_t)|/|\sigma_2(z_t)| \le \frac{1}{2a_1}$, hence $|\sigma_1(\alpha z_t + 1)| \ge \frac{1}{2}$ and
   $$|N(z_{t+1})| \cdot (3|N(z_t)| + 1)^2 \;\ge\; |N(z_{t+1})| \cdot 2^{a_t} \;=\; |N(\alpha z_t + 1)| \;\ge\; \frac{1}{2}\big(a_2 |\sigma_2(z_t)| - 1\big).$$
   Thus at every sufficiently large step $t$, $\max(|N(z_t)|, |N(z_{t+1})|) \ge c\,|\sigma_2(z_t)|^{1/3} \to +\infty$ exponentially. $\blacksquare$

*(For the positive-sign cousins $T_{+\sqrt 3}$ and $T_{+(2+\sqrt 7)}$, the compact core traps only the single fixed point $z = +1$, whose thin zero-density preimage tree—e.g. $z_a = ((1+\sqrt 3)^a - 1)/\sqrt 3$—captures `10 / 45,300` (`0.02%`) and `5 / 45,300` (`0.01%`) in $|a|,|b| \le 150$, while every orbit outside that tree diverges unconditionally.)*

**High-Precision (150-Digit `Decimal`) Multi-Trajectory Reflecting-Barrier Verification (`p4_exact_verify_and_analysis.py`, `[C]`):**

| Saddle Map (Ring) | Naive Norm Drift $\lambda_1 + \lambda_2$ | Theory $(\lambda_1, \lambda_2)$ | Empirical $\hat\lambda_{\sigma_1}$ | Empirical $\hat\lambda_{\sigma_2}$ | Empirical **$\hat\lambda_{|N|}$** | Theory **$\lambda_{\max}^+$** | Pinned $\log|\sigma_{\mathrm{con}}|$ |
|---|---:|---|---:|---:|---:|---:|---:|
| $\mathbb{Z}[\sqrt 3]$ $k=0$ ($-\sqrt 3$) | **$-0.2877$** | $(-1.4608, +1.1731)$ | `+0.0062` | `+1.1816` | **`+1.1878`** | **`+1.1731`** | $-1.56$ |
| $\mathbb{Z}[\sqrt 3]$ $k=2$ ($12+7\sqrt 3$) | **$-0.2877$** | $(+1.1731, -1.4608)$ | `+1.1606` | `-0.0010` | **`+1.1596`** | **`+1.1731`** | $+0.62$ |
| $\mathbb{Z}[\sqrt 6]$ ($3+\sqrt 6$) | **$-0.2877$** | $(-1.2901, +1.0024)$ | `+0.0150` | `+0.9820` | **`+0.9969`** | **`+1.0024`** | $-1.88$ |
| $\mathbb{Z}[\sqrt 7]$ ($5+2\sqrt 7$) | **$-0.2877$** | $(-1.1305, +0.8428)$ | `+0.0037` | `+0.8909` | **`+0.8946`** | **`+0.8428`** | $-1.60$ |
| **$\mathbb{Z}[\sqrt 2]$ unit $k=1$ ($1+\sqrt 2$)** | **$-1.3863$** | $(+0.1882, -1.5745)$ | `+0.2046` | `-0.0015` | **`+0.2031`** | **`+0.1882`** | $-0.60$ |
| **$\mathbb{Z}[\sqrt 2]$ unit $k=2$ ($3+2\sqrt 2$)** | **$-1.3863$** | $(+1.0696, -2.4559)$ | `+1.0723` | `-0.0007` | **`+1.0716`** | **`+1.0696`** | $-0.70$ |
| $\mathbb{Z}[\varphi]$ $k=1$ ($\varphi\sqrt 5$) | **$-0.2390$** | $(+0.3617, -0.6007)$ | `+0.3628` | `-0.0038` | **`+0.3590`** | **`+0.3617`** | $-1.66$ |

Every single saddle pins the contracting embedding at zero slope ($\hat\lambda_{\mathrm{con}} = 0.000 \pm 0.015$) and drives algebraic norm explosion at the exact expanding rate $\hat\lambda_{|N|} = \lambda_{\max}^+ > 0$.

---

## Pillar 3 — Unit-Multiplier Divergence in $\mathbb{Z}[\sqrt 2]$ & the Supercritical 1D Escape Chute in Isotropic $\mathbb{Z}[\varphi]$ (`[P]` + `[C]`)

### 3.1 $\mathbb{Z}[\sqrt 2]$: Norm-Divergent Escape with Unit Multipliers $|N(\alpha)| = 1$ (`[P]` + `[C]`)

In $\mathbb{Z}[\sqrt 2]$ ($\pi = \sqrt 2, N(\pi) = -2$, $\varepsilon = 1+\sqrt 2$), $3$ is inert, so the smallest $\pi$-odd non-unit norm is $|N(3+\sqrt 2)| = 7$ (supercritical $+\log(7/4)$). Yet even **unit-multiplier** maps $\alpha_k = \pm(1+\sqrt 2)^k$ ($|N(\alpha_k)| = 1$, massive negative norm drift $-\log 4 = -1.3863$) exhibit the exact unit-twist saddle transition:
$$\lambda_1(k) = k\log(1+\sqrt 2) - \log 2 = 0.88137 k - 0.69315, \qquad \lambda_2(k) = -0.88137 k - 0.69315.$$
Since $\log(1+\sqrt 2) > \log 2$, **only $k = 0$ ($\alpha = \pm 1$) is doubly contracting** (`0.00%` escapes; collapses to fixed points and zero-hits). Immediately at **$k = 1$** ($\alpha = \pm(1+\sqrt 2)$), $\lambda_1 = +0.1882 > 0 > -1.5745 = \lambda_2$ triggers an exact invariant slab $|\sigma_2(z)| \le 1$ and reflecting-barrier norm explosion (`90.69%` escape for $+(1+\sqrt 2)$, `96.98%` for $-(1+\sqrt 2)$, `99.86%` at $k=2$ over `45,150` starts each)!

### 3.2 $\mathbb{Z}[\varphi]$: $\mathbb{F}_4$-Parity Unit-Offset Atlas & Theorem 273.7 (Zero-Measure Supercritical 1D Escape Chute Inside an Isotropic Contraction) (`[P]` + `[C]`)

In $\mathcal{O}_5 = \mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$, $\pi = 2$ inert, $\mathbb{Z}[\varphi]/(2) \cong \mathbb{F}_4$), the units $\{1, \varphi, \varphi^2\}$ surject onto $\mathbb{F}_4^\times$. Defining the canonical unit-offset map $T_{\alpha, \pm u}(z) = (\alpha z \pm u(z))/2^{v_2}$ (where $u(a+b\varphi) := (a \bmod 2) + (b \bmod 2)\varphi \in \{1, \varphi, 1+\varphi\}$) restores $a_t \ge 1$, exact $\mathbb{F}_4$ Haar preservation, $\mathbb{E}[a_t] = 4/3$, and norm threshold $4^{4/3} = 6.3496$. (As predicted by `C262`'s Theorem 2.2, the fixed-$+1$ control gives $\hat{\mathbb{E}}[a_t] = 0.4446 \approx 4/9$ and `99.98%` escapes!)

Taking $\alpha_k = \pm \varphi^k \sqrt 5$ ($|N(\alpha_k)| = 5 < 6.35$, norm drift $\log(5/4^{4/3}) = -0.23895 < 0$):
- **$k = 0$ ($\alpha = \pm\sqrt 5$):** Exact isotropic ($\lambda_1 = \lambda_2 = -0.11948 < 0$, since $|\sigma_1(\sqrt 5)| = |\sigma_2(\sqrt 5)| = \sqrt 5$ and $|\sigma_1(2)| = |\sigma_2(2)| = 2$).
- **$k \ge 1$ ($\varphi\sqrt 5, \varphi^2\sqrt 5$):** Hyperbolic saddles ($\log\varphi = 0.4812 > 0.2390$), escaping `98.94%` ($k=1$) and `100.00%` ($k=2$).

**THE SURPRISING REFUTATION AT $k = 0$:** While $T_{+\sqrt 5, +u}$ (and its $-z$ mirror $T_{+\sqrt 5, -u}$) converges `100.00%` (`0 / 67,800` escapes, `92` cycles), its **exact isotropic sign-flip twin $T_{-\sqrt 5, +u}$** ($\lambda_1 = \lambda_2 = -0.11948 < 0$) fails global convergence via a completely new mechanism:

**Theorem 273.7 (Supercritical 1D Invariant Line Inside an Isotropic Doubly-Contracting Map `[P]`):**
Under the isotropically doubly-contracting, $\mathbb{F}_4$-Haar-preserving map $T_{-\sqrt 5, 2, +u}$ on $\mathbb{Z}[\varphi]$ ($\alpha = -\sqrt 5 = 1 - 2\varphi$), the zero-Haar-measure 1D line $\mathcal{L} := \{a + \varphi : a \in \mathbb{Z}\}$ is **exactly 2-step forward-invariant**, and its 2-step return map $T^2(a + \varphi) = F(a) + \varphi$ is the exact 1D mod-8 Conway/Matthews integer map:
$$F(a) \;=\; \begin{cases} 5a/4 & a \equiv 0, 4 \pmod 8, \\ (5a-1)/4 & a \equiv 1, 5 \pmod 8, \\ (5a+1)/4 & a \equiv 3, 7 \pmod 8, \\ (5a-2)/8 & a \equiv 2 \pmod 8, \\ (5a+2)/8 & a \equiv 6 \pmod 8. \end{cases}$$
*Proof.* For $z = a + \varphi$: $(1-2\varphi)(a+\varphi) = (a-2) + (-2a-1)\varphi$. Since $-2a-1$ is odd, adding $u \in \{\varphi, 1+\varphi\}$ yields $(a - 2 + (a \bmod 2),\, -2a)$.
- If $a = 2m+1$ is odd: $(2m, -4m-2) = 2(m, -2m-1)$ ($v_2 = 1$ always), and the next step gives $(1-2\varphi)(m + (-2m-1)\varphi) = (5m+2) + 1\cdot\varphi \xrightarrow{+u} (5m+2+(m\bmod 2),\, 2)$, forcing $v_2 = 1$ and $T^2(a+\varphi) = (\lceil(5m+2)/2\rceil, 1)$, matching $(5a\pm 1)/4$.
- If $a = 4k$: $(4k-2, -8k) = 2(2k-1, -4k)$ ($v_2 = 1$), next step $(10k-1) + 2\varphi \xrightarrow{+1} (10k, 2) \implies v_2 = 1$, giving $(5k, 1) = (5a/4, 1)$.
- If $a = 4k+2$: $(4k, -8k-4) = 4(k, -2k-1)$ ($v_2 = 2$), next step $(5k+2) + 1\cdot\varphi \xrightarrow{+u} (5k+2+(k\bmod 2),\, 2) \implies v_2 = 1$, giving $((5a\pm 2)/8, 1)$. $\blacksquare$

The 1D return map $F$ has uniform 2-step drift $\frac{3}{4}\log(5/4) + \frac{1}{4}\log(5/8) = \log 5 - \frac{9}{4}\log 2 = \mathbf{+0.04986 > 0}$ (supercritical!). Verified across all `10,001` integers $a \in [-5000, 5000]$ (`0` violations), and tracing `(-60, 1)` for `10,000` 2-steps (`20,000` steps) stays `100%` on $b = 1$ while climbing to $|a| \approx 10^{198.4}$ (empirical 2-step slope `+0.04569`). In the exhaustive box $|a|, |b| \le 150$ (`67,800` starts), **exact `2,370` starts (`3.50%`!)** are captured by $\mathcal{L}$ (`0` unexplained `MS` hits), while the remaining `96.50%` converge to `95` cycles. By contrast, $T_{+\sqrt 5, +u}$ breaks the invariance of $\mathcal{L}$ ($b = 1 \mapsto 3 \mapsto 2$) and has `0.00%` escapes.

### 3.3 Complete Multi-Ring Exhaustive Census Table (`p3_saddles_and_rings.c`, `1,137,830` Starts, `[C]`)

| Map ID | Ring ($D$) | $B$ | Starts | $(\lambda_1, \lambda_2)$ | $\hat{\mathbb{E}}[v_\pi]$ | Escapes (`>10^{32}`) | Line $\mathcal{L}$ / Zero | Cycles | Top Cycle $(K, S)$ & Basin |
|---|---:|---:|---:|---|---:|---:|---:|---:|---|
| `Z3_SADDLE_k0_+sqrt3` | 3 | 150 | 45,300 | $(-1.461, +1.173)$ | 1.9988 | **99.98%** | 0 | 1 | $(1,1)$ `0.02%` ($z=1$) |
| `Z3_SADDLE_k0_-sqrt3` | 3 | 150 | 45,300 | $(-1.461, +1.173)$ | 1.9988 | **100.00%** | 0 | **0** | *(Proved 0 cycles `[P]`)* |
| `Z3_SADDLE_k2_12+7s3` | 3 | 150 | 45,300 | $(+1.173, -1.461)$ | 2.0000 | **98.45%** | 0 | 3 | $(3,10)$ `1.1%` |
| `Z6_SADDLE_3+s6` | 6 | 150 | 45,150 | $(-1.290, +1.002)$ | 1.9967 | **100.00%** | 0 | 1 | $(1,1)$ `0.004%` |
| `Z6_SADDLE_-(3+s6)` | 6 | 150 | 45,150 | $(-1.290, +1.002)$ | 1.9967 | **99.98%** | 0 | 1 | $(1,1)$ `0.02%` |
| `Z6_SADDLE_3-s6` | 6 | 150 | 45,150 | $(-3.582, +3.295)$ | 1.9967 | **100.00%** | 0 | **0** | *(Proved 0 cycles `[P]`)* |
| `Z7_SADDLE_2+s7` | 7 | 150 | 45,300 | $(-1.926, +1.638)$ | 2.0028 | **99.99%** | 0 | 1 | $(1,1)$ `0.01%` |
| `Z7_SADDLE_-(2+s7)` | 7 | 150 | 45,300 | $(-1.926, +1.638)$ | 2.0028 | **100.00%** | 0 | **0** | *(Proved 0 cycles `[P]`)* |
| `Z7_SADDLE_5+2s7` | 7 | 150 | 45,300 | $(-1.130, +0.843)$ | 2.0004 | **99.97%** | 0 | 1 | $(3,4)$ `0.03%` |
| `Z2_UNIT_k0_+1` | 2 | 150 | 45,150 | $(-0.693, -0.693)$ | 1.9998 | **0.00%** | `11,325` Z | 2 | $(1,2)$ `50.0%` |
| `Z2_UNIT_k0_-1` | 2 | 150 | 45,150 | $(-0.693, -0.693)$ | 1.9998 | **0.00%** | `39,525` Z | 1 | $(1,1)$ `12.5%` |
| `Z2_UNIT_k1_+(1+s2)` | 2 | 150 | 45,150 | $(+0.188, -1.575)$ | 1.9948 | **90.69%** | `58` Z | 7 | $(7,18)$ `3.5%` |
| `Z2_UNIT_k1_-(1+s2)` | 2 | 150 | 45,150 | $(+0.188, -1.575)$ | 1.9948 | **96.98%** | `65` Z | 2 | $(2,5)$ `1.5%` |
| `Z2_UNIT_k2_3+2s2` | 2 | 150 | 45,150 | $(+1.070, -2.456)$ | 2.0061 | **99.86%** | `7` Z | 1 | $(1,5)$ `0.1%` |
| `Z2_SUPER_N7_3+s2` | 2 | 150 | 45,150 | $(+0.792, -0.232)$ | 1.9965 | **99.93%** | 0 | 3 | $(1,4)$ `0.04%` |
| `ZPHI_ISO_k0_+s5_+u` | 5 | 150 | 67,800 | $(-0.119, -0.119)$ | 1.3352 | **0.00%** | 0 | **92** | $(2,3)$ `64.5%` |
| `ZPHI_ISO_k0_+s5_-u` | 5 | 150 | 67,800 | $(-0.119, -0.119)$ | 1.3352 | **0.00%** | 0 | **92** | $(2,3)$ `64.5%` (exact $-z$) |
| `ZPHI_ISO_k0_-s5_+u` | 5 | 150 | 67,800 | $(-0.119, -0.119)$ | 1.3352 | **0.00%** | **`2,370` $\mathcal{L}$ (`3.50%`)** | **95** | $(2,2)$ `26.4%` + **1D escape chute** |
| `ZPHI_ISO_k0_+s5_fix1` | 5 | 100 | 30,200 | $(+0.497, +0.497)$ | 0.4446 | **99.98%** | 0 | 1 | $(1,1)$ `0.02%` (fixed-$+1$ ctrl) |
| `ZPHI_SAD_k1_phi*s5` | 5 | 150 | 67,800 | $(+0.362, -0.601)$ | 1.3352 | **98.94%** | 0 | 6 | $(1,2)$ `0.4%` |
| `ZPHI_SAD_k2_phi2*s5` | 5 | 150 | 67,800 | $(+0.843, -1.082)$ | 1.3333 | **100.00%** | 0 | **0** | — |

---

## Pillar 4 — Unit-Quotienting Non-Commutation, Causal Unit-Reduction Reversal, Two-Ray Denominator Spectrum, & Test 300 Synthesis (`[P]` + `[C]` + `[R]` + `[H]`)

### 4.1 Universal Non-Commutation of Unit Quotienting & Fundamental-Domain Reduction Reversal (`[P]` + `[C]`)

**Theorem 273.8 (Universal Non-Commutation of Unit Quotienting `[P]`):**
For any $\pi$-odd $\alpha \in \mathcal{O}_K$, fixed offset $\delta = +1$, and any nontrivial unit $\varepsilon \in \mathcal{O}_K^\times \setminus \{1\}$, **$T_{\alpha, \pi, 1}(\varepsilon z) \ne \varepsilon T_{\alpha, \pi, 1}(z)$ for EVERY SINGLE $\pi$-odd $z \in \mathcal{O}_K$**.

*Proof.* Suppose $T(\varepsilon z) = \varepsilon T(z)$, i.e., $(\alpha\varepsilon z + 1)/\pi^{a'} = (\alpha\varepsilon z + \varepsilon)/\pi^a$. Because both $T(\varepsilon z)$ and $\varepsilon T(z)$ are $\pi$-odd, taking $v_\pi$ of $(\alpha\varepsilon z + 1)\pi^a = (\alpha\varepsilon z + \varepsilon)\pi^{a'}$ forces $a' = a$, whence $\alpha\varepsilon z + 1 = \alpha\varepsilon z + \varepsilon \implies \varepsilon = 1$, contradiction. (Instead, unit scaling conjugates the *offset*: $T_{\alpha, \pi, \varepsilon}(\varepsilon z) = \varepsilon T_{\alpha, \pi, 1}(z)$ identically.) $\blacksquare$

*Causal Isolation via Fundamental-Domain Unit Reduction (`p3_saddles_and_rings.c`, `B = 80`, `90,480` starts, `[C]`):*
Defining $T_{\mathrm{red}}(z) := \mathrm{red}(T(z))$—multiplying each iterate by the unique $\pm\varepsilon^m$ minimizing $|\sigma_1| + |\sigma_2|$ so that $|\sigma_1| \asymp |\sigma_2| \asymp |N|^{1/2}$—**eliminates the $+1$ reflecting barrier** and **reverses every single divergent saddle from `91–100%` escape to `0.00%` escape**:

| System | Unreduced Escapes (`B=150`) | Unit-Reduced $T_{\mathrm{red}}$ Escapes (`B=80`) | Reduced Cycles | Top Reduced Cycle |
|---|---:|---:|---:|---|
| $\mathbb{Z}[\sqrt 3]$ $k=0$ ($-\sqrt 3$) | **100.00%** (`0` cyc `[P]`) | **`0.00%`** (`0 / 12,960`) | 7 | $K=2$ (`65.1%`) |
| $\mathbb{Z}[\sqrt 3]$ $k=0$ ($+\sqrt 3$) | **99.98%** | **`0.00%`** (`0 / 12,960`) | 5 | $K=2$ (`46.3%`) |
| $\mathbb{Z}[\sqrt 6]$ ($3-\sqrt 6$) | **100.00%** (`0` cyc `[P]`) | **`0.00%`** (`0 / 12,880`) | 4 | $K=40$ (`44.0%`) |
| $\mathbb{Z}[\sqrt 6]$ ($3+\sqrt 6$) | **100.00%** | **`0.00%`** (`0 / 12,880`) | 7 | $K=2$ (`89.6%`) |
| $\mathbb{Z}[\sqrt 7]$ ($5+2\sqrt 7$) | **99.97%** | **`0.00%`** (`0 / 12,960`) | 5 | $K=1$ (`89.7%`) |
| $\mathbb{Z}[\sqrt 2]$ unit ($1+\sqrt 2$) | **90.69%** | **`0.00%`** (`0 / 12,880`) | **1** | $K=1$ (`100.0%`, $z=1$) |
| $\mathbb{Z}[\sqrt 3]$ isotropic ($+\alpha_1$) | `0.00%` (`21` cyc) | **`0.00%`** (`0 / 12,960`) | **3** | $K=1$ (`93.8%`, kills 2-ray seesaw!) |

### 4.2 Exact Böhm–Sontacchi Verification & Two-Ray Denominator Spectrum (`p4_exact_verify_and_analysis.py`, `[C]`)

- **100% Exact Cycle Equations:** Every single cycle discovered across all rings (`64` in `cycles_zsqrt3.tsv` + `91` in `cycles_other.tsv` = **`155 / 155` cycles**) satisfies the exact ring equation $(\pi^S - \alpha^K)z_0 = \sum_{j=0}^{K-1} \alpha^{K-1-j} \pi^{S_j} \delta_j$ in arbitrary-precision arithmetic with **`0` errors** and **`0` sign-parity violations**.
- **Two-Ray Denominator Spectrum ($1 \le K \le 500$ in isotropic $\mathbb{Z}[\sqrt 3]$):**
  - Along the **real critical corridor** $S = \lceil K\log_2 3 \rceil$: median $\log_{10}(|N(D)|/3^K) = \mathbf{+29.77}$ (max `+59.27` — exponential blowup because $S/K = 1.585$ misses both $\rho_1 = 1.857$ and $\rho_2 = 2.461$!).
  - Along **Ray 1** ($S = \operatorname{round}(K\rho_1)$): $(K, S) = (7, 13)$ achieves $|1 - \sigma_1(\pi^{13}/\alpha_1^7)| = 1.836 \times 10^{-3}$ and $|N(D)| = \mathbf{11}$ ($\log_{10}(|N(D)|/3^7) = \mathbf{-2.298}$), dominating all $K \le 500$ via the partial quotient `77` and generating the entire family $(7m, 13m)$ ($m = 1, 2, 4, 5, 6$).
  - Along **Ray 2** ($S = \operatorname{round}(K\rho_2)$): $\sigma_2$-cancellation reaches $4.89 \times 10^{-4}$ at $(412, 1014)$ and $2.99 \times 10^{-3}$ at $(26, 64)$, while $|N(D)|/3^K$ grows exponentially ($10^{+8.03}$ at observed cycle $(37, 91)$!) because $\sigma_1(\pi^S)$ co-scales both $D$ and $B(w)$ together.

### 4.3 Global Synthesis — Three-Regime Ledger & Test 300 Elimination Verdict (`[P]` + `[C]` + `[R]` + `[H]`)

| Property | Real `3x+1` ($\mathbb{Z}_{>0}$) | Real `3x ± d` (`404` cycles) / `5x+1` | Imaginary Quadratic `C262` ($\mathbb{Z}[\sqrt{-2}]$) | **Real Quadratic `C273` Isotropic ($\mathbb{Z}[\sqrt 3], \pm\alpha_1$)** | **Real Quadratic `C273` Saddles ($\mathbb{Z}[\sqrt 3, \sqrt 6, \sqrt 7]$)** | **Real Quadratic `C273` Isotropic ($\mathbb{Z}[\varphi], -\sqrt 5$)** |
|---|---|---|---|---|---|---|
| Ring & Unit Rank | Euclidean UFD, rank `0` ($\{\pm 1\}$) | Euclidean UFD, rank `0` | Euclidean UFD, rank `0` ($\{\pm 1\}$) | Euclidean UFD, **rank `1` ($\{\pm 1\}\times\mathbb{Z}$)** | Euclidean UFD, **rank `1`** | Euclidean UFD, **rank `1`** |
| Archimedean Places | 1 real ($\mathbb{R}$) | 1 real ($\mathbb{R}$) | 1 complex ($\mathbb{C}$) | **2 real ($\mathbb{R}\times\mathbb{R}$)** | **2 real ($\mathbb{R}\times\mathbb{R}$)** | **2 real ($\mathbb{R}\times\mathbb{R}$)** |
| Residue Field / $\pi$-adic Conjugacy | $\mathbb{F}_2$, exact Bernoulli $\sigma$ | $\mathbb{F}_2$, exact Bernoulli $\sigma$ | $\mathbb{F}_2$, exact Bernoulli $\sigma$ | $\mathbb{F}_2$, exact Bernoulli $\sigma$ | $\mathbb{F}_2$, exact Bernoulli $\sigma$ | $\mathbb{F}_4$, exact unit-offset shift |
| Naive Norm Drift $\mathbb{E}[\Delta\log|N|]$ | $\log(3/4)$ | $\log(3/4)$ / $+\log(5/4)$ | $\log(3/4)$ | **$\log(3/4)$** ($\lambda_1=\lambda_2=-0.144$) | **$\log(3/4)$** ($\lambda_1 < 0 < \lambda_2$) | **$-0.239$** ($\lambda_1=\lambda_2=-0.119$) |
| Actual Norm-Escape Rate | `0%` (conj.) | `0%` / `>99%` (`5x+1`) | `0.00%` | **`0.00%`** (`562k` starts) | **`98.5%–100.00%` (`[P]`!)** | **`3.50%` via 1D chute $\mathcal{L}$ (`[P]`!)** |
| Cycle Resonance Slopes $S/K$ | Single ($\log_2 3 = 1.585$) | Single (`1.585` / `2.322`) | Single (`1.585`) + 2D phase | **TWO orthogonal rays (`1.857` & `2.461 > 2`!)** | `0` cycles (`[P]` on uniform saddles) | `95` cycles + supercritical 1D line |
| Invariant Positive Cone? | **YES** ($\mathbb{Z}_{>0}$) | YES on $3x+d$ ($d>0$) | NO (full $\mathbb{C}$) | NO (mixed-sign indefinite norm) | NO (indefinite norm) | NO (indefinite norm) |
| Observed Cycles in Box | `1` on $\mathbb{Z}_{>0}$ (`5` on $\mathbb{Z}$) | `404` / `3` | `3` ($T_{1+\sqrt{-2}}$) / `1` ($T_{1-\sqrt{-2}}$) | **`21`** ($+\alpha_1$) / **`4`** ($-\alpha_1$) | **`0`** ($-\sqrt 3, 3-\sqrt 6, -(2+\sqrt 7)$) | **`95`** + `3.50%` divergent chute |

**Elimination Filter Verdict — `Test 300` (The Real-Quadratic Infinite-Unit Twin Barrier) `[R]`:**
Any global proof strategy for `Collatz.NoNontrivialCycles` or `Collatz.NoDivergentOrbits` that uses **only**:
1. Norm-Euclidean UFD arithmetic with binary residue field $\mathcal{O}/(\pi) \cong \mathbb{F}_2$ (or $\mathbb{F}_4$ unit-offset),
2. Fixed unit offset $\delta = +1$ and exact $\pi$-adic Haar preservation / Bernoulli shift conjugacy on $\widehat{\mathcal{O}}_\pi$ (including exact topological-ring isomorphism $\widehat{\mathcal{O}}_{(\pi)} \cong \mathbb{Z}_2$ as in split-2 $\mathcal{O}_{33}$),
3. Strictly negative algebraic-norm Lyapunov drift $\mathbb{E}[\Delta\log|N|] = \log(3/4) < 0$ (even with exact isotropic double contraction $\lambda_1 = \lambda_2 < 0$ across all Archimedean places!), and
4. Single-corridor Böhm–Sontacchi norm-denominator lower bounds $|N(\pi^S - \alpha^K)| \gg 3^K$,

is **rigorously eliminated on THREE independent fronts**:
- **Front A (Reflecting-Barrier Norm Explosion `[P]`):** $T_{-\sqrt 3}$ ($\mathbb{Z}[\sqrt 3]$), $T_{3-\sqrt 6}$ ($\mathbb{Z}[\sqrt 6]$), and $T_{-(2+\sqrt 7)}$ ($\mathbb{Z}[\sqrt 7]$) satisfy (1)–(3) identically yet prove **unconditional `100%` exponential norm divergence** (and `0` cycles), because the indefinite norm splits across two real places where $+1$ pins the contracting place at $O(1)$.
- **Front B (Two-Ray Orthogonal-Seesaw Cycle Proliferation `[P]`+`[C]`):** The globally unique isotropic twin $T_{\pm(3+2\sqrt 3)}$ in $\mathbb{Z}[\sqrt 3]$ satisfies (1)–(3) with exact isotropic contraction $\lambda_1 = \lambda_2 = -0.14384$ yet hosts **`21` cycles** (`4` for $-\alpha_1$), including high-period cycles with **$S/K = 2.4595 > 2 = \mathbb{E}[a_t]$** and **$|N(D)|/3^K > 10^8$**, destroying both single-corridor $S/K \approx \log_2 3$ obstructions and norm-only Baker bounds.
- **Front C (Zero-Measure Supercritical Escape Chute `[P]`+`[C]`):** Even when $|\sigma_1(\alpha/\pi^a)| \equiv |\sigma_2(\alpha/\pi^a)|$ step-by-step (eliminating the orthogonal seesaw completely!), isotropic $T_{-\sqrt 5, 2, +u}$ on $\mathbb{Z}[\varphi]$ hides an exact zero-Haar-measure 1D invariant line $\mathcal{L} = \{a + \varphi\}$ whose supercritical return map captures `3.50%` of the discrete lattice and launches orbits to infinity.

**What Truly Separates Real `3x + 1` on $\mathbb{Z}_{>0}$ (`[P]` + `[H]`):**
1. **Single Archimedean Place + Definite Height:** On $\mathbb{Z}$ (rank-0 units), $|N(x)| = |x| \to \infty$ leaves no hidden contracting coordinate to be pinned at $O(1)$, eliminating Front A and Front B completely.
2. **1D Monotone Order & Strict Positivity of $B(w)$:** On $\mathbb{Z}_{>0}$, every valuation $a \ge 2$ strictly contracts, forbidding the orthogonal seesaw and restricting cycles to the single corridor $S/K \approx \log_2 3$.
3. **Absence of Supercritical Low-Dimensional Invariant Lattices:** On 1D $\mathbb{Z}_{>0}$, no proper positive-codimension affine sub-lattice like $\mathcal{L} = \{a + \varphi\}$ exists—though Front C warns that any purely $\pi$-adic Haar argument cannot by itself rule out zero-Haar-measure exceptional divergent subsets (the precise barrier confronting `Collatz.NoDivergentOrbits` even in 1D!).

---

## Reproducibility & Verification Status

All C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` errors) and pure-stdlib Python scripts execute end-to-end via `replay.sh` in **`4.73 seconds`** total, with every binary and script passing `(ulimit -v 240000 && timeout 12s ...)` and exiting `0`:
- `p1_classification_and_conjugacy.py`: `0.37 s` (`16` norm-Euclidean fields classified, global $D < 64$ uniqueness certified, `0` divisibility violations across `12,899` points, `4096/4096` $Q_{12}$ across `6` binary maps + $Q_6$ in $\mathbb{Z}[\varphi]$, `0/100` $\mathcal{O}_{33}$ Hensel errors, `0/10,001` $\mathbb{Z}[\varphi]$ 1D invariant-line violations).
- `p2_zsqrt3_atlas`: `0.12 s` (`562,000` exact `__int128` starts, `0` overflows, `0` max-step hits, `0` mod-$\sqrt 3$ violations).
- `p3_saddles_and_rings`: `3.30 s` (`1,137,830` exact `__int128` starts across `28` unreduced & unit-reduced maps, `0` unexplained max-step hits).
- `p4_exact_verify_and_analysis.py`: `0.21 s` (`155 / 155` exact Böhm–Sontacchi cycle identities verified with `0` errors, `0` sign-parity violations, 150-digit multi-trajectory reflecting-barrier Lyapunov table, $1 \le K \le 500$ two-ray spectrum, `0/840` unit-quotienting commutation hits).

---

## Part II — Continent 274 (Test 301): Cubic & Quartic Higher Reciprocity, Valuation-Coupled Residue Automata, Same-Sign Jacobi-Sum Prime-Phase Laws, & Kummer Trichotomy

# Continent 274 (Elimination Filter Test 301): Cubic & Quartic Higher Reciprocity Laws, Valuation-Coupled Residue Automata ($2 \notin C_k$), Exact Jacobi-Sum Prime-Phase Extraction, and Kummer Cubic-Gauss-Sum Dynamics

> **Scope:** Eisenstein ($\mathbb{Z}[\omega]$, $k=3$) and Gaussian ($\mathbb{Z}[i]$, $k=4$) higher reciprocity observables along the accelerated odd Syracuse map $T_{q,d}(x) = (q x + d)/2^{a(x)}$ ($a(x) = v_2(q x + d) \ge 1$, unrestricted $\Delta = \infty$, primary target $3x+1$, with Gate-0 controls $3x-1$, $3x+5$, $5x+1$, and all $404$ primitive nontrivial positive $3x \pm d$ cycles for $|d| \le 299$): (i) exact valuation-coupled cubic ($k=3$) and quartic ($k=4$) residue automata and zero-float Karp minimum-cycle-mean certification across all primes $p \equiv 1 \pmod k$ up to $p \le 500$; (ii) exact closed-form Haar laws for conjugate ($C_k^{\mathrm{conj}}$), same-sign ($C_k^{\mathrm{same}}$), and mixed quartic-quadratic ($C_{4,2}, C_{2,4}$) lag-1 character correlations, sign-conjugacy duality, and direct extraction of primary Eisenstein/Gaussian prime phases $\arg(J(\chi_k, \chi_k))$ from real Collatz trajectories; (iii) Cornacchia decompositions ($4p = L^2 + 27M^2$, $p = a^2 + b^2$) up to $500{,}000$, Kummer cubic Gauss sums $g_3(p)$ through $30{,}000$, exact prime-to-prime reciprocity pinning laws ($q_0 p + d = 2^a q$), Euler $x^2+27y^2$ / Gauss $x^2+64y^2$ prime-orbit rigidity, and Kummer/Hecke phase independence tests; and (iv) complete $404$-cycle + $5x+1$ audit and honest global higher-reciprocity barrier.
>
> **Prior-Art Orthogonality:** Directly orthogonal to Continent 239 (which studied quadratic $\mathrm{QR}_p/\mathrm{QNR}_p$ and $a_t$-independent $2 \in H$ power-residue cosets) and Continent 264 (Kloosterman/Salié exponential sums). Here we unlock the **$2 \notin C_k$ valuation-coupled regime**, exact **complex Eisenstein/Gaussian Jacobi-sum prime-phase laws**, **Kummer's cubic-Gauss-sum trichotomy**, and **prime-to-prime cubic & quartic reciprocity**.
>
> **Epistemic Legend:** `[P]` proved mathematically; `[C]` exact/certified computation; `[R: ...]` external theorem; `[H]` heuristic or global barrier.

---

## Executive Summary

| # | Headline Finding | Tag | Verified Quantitative Summary |
|---|---|---|---|
| **1** | **211 Zero-Float Exact-Integer Cubic & Quartic Kills ($\Delta = \infty$, $p \le 500$)** | **`[P]`+`[C]`** | Independently certified in arbitrary-precision arithmetic across **`557,226` sound core edges** (`3` DAGs + `208` finite Bellman–Ford potentials $\Phi$ with exact big-integer $2^P > 3^Q$, max $\operatorname{span}(\Phi)=211$, tightest $\mu^* = 8/5$ at $p=41, 313$, max $X_{\mathrm{crit}} = 31$ directly closed): **`73/90` (`81.1%`)** single non-`(-1)` cubic cosets (`49/60` with $2 \notin C_3$), **`120/132` (`90.9%`)** single non-`(-1)` quartic cosets (**`23/24 = 95.8%`** pure quartic residues $C_4$ on $p \equiv 5 \pmod 8$, **`12/12 = 100%`** canonical $2C_4$ on $p \equiv 1 \pmod 8, \chi_4(2)=-1$), and **`18/132`** density-$1/2$ quartic sets — reproducing `4/4` of Continent 239's $\mathrm{QNR}_p$ kills (`5, 61, 337, 457`) plus **`14` brand-new non-$\mathrm{QNR}_p$ density-$1/2$ kills** (`5, 13, 17, 29, 41, 73, 109, 113, 149, 157, 257, 313`). |
| **2** | **Universal $\{-5,-7\}$ Chebotarev Obstruction & Three Structural Refutations** | **`[P]`+`[C]`** | **(a)** The **sole** $p \equiv 5 \pmod 8 \le 500$ pure-$C_4$ survivor is **$p = 421$** ($\mu^* = 3/2$), witnessed explicitly by the negated `3x-1` cycle $\{-5,-7\} \equiv \{416, 414\} \pmod{421}$ — proving pure $C_4(p)$ can **never** be killed on the density-$1/16$ Chebotarev family $\{\chi_4(5)=\chi_4(7)=-1\}$. **(b)** Density-$2/3$ cubic nonresidues (`0/45`, max $\mu^* = 3/2$ at $p=37$) and density-$3/4$ quartic complements (`0/44`, max $\mu^* = 13/9$ at $p=17$) are **refuted** as single-prime kills. **(c)** Dead-end core pruning refutes naive binary $\{1,\infty\}$ collapse for $2 \in C_k$, yielding **`47` finite-mean kills** with `core/|S| ~ 1/k`, contrasting sharply with $2 \notin C_k$ pure valuation-locking (`core/|S| ~ 99–100%`). |
| **3** | **Exact Conjugate, Same-Sign, & Mixed Jacobi-Sum Laws + Prime-Phase Extraction** | **`[P]`+`[C]`** | Exact Haar theorems proved and verified to `< 3.3e-16` across **`528` prime-map checks** ($p \le 500$, all 4 maps): $|C_k^{\mathrm{conj}}| = O(1/p)$ (independent of $d$), while $|C_k^{\mathrm{same}}| = \Theta(1/\sqrt{p})$ phase-locked to $J(\chi_k,\chi_k)$ — with exact primary norms $J(\chi_3,\chi_3) = \frac{L\pm 3M\sqrt{-3}}{2}$ (`45/45`) and **$J(\chi_4,\chi_4) = -\chi_4(-1)\,\pi_p$** (`44/44`, $\pi_p \equiv 1 \pmod{2+2i}$), exact `3x+1`/`3x-1` invariance for $C_3^{\mathrm{same}}, C_4^{\mathrm{same}}$, and **exact sign-flip anti-symmetry** for $C_{4,2}$ on $p \equiv 5 \pmod 8$. Across `500,000` non-coalescing `3x+1` trajectory transitions (`max |z| = 2.46` over 48 components), Collatz steps directly extract $\arg(J(\chi_k,\chi_k))$ to **`0.00094` rad (`0.054°`)**! |
| **4** | **Prime-to-Prime Reciprocity Pinning, Mod-3 Euler Rescue, & Kummer/Hecke Null** | **`[P]`+`[C]`+`[R]`** | Across all primes $\le 500{,}000$ (`0` Cornacchia/Euler/Jacobi/Gauss errors) and **`15,284`** prime-to-prime transitions (`0` pinning errors), $q_0 p + d = 2^a q$ algebraically pins **both** $\chi_k^{(p)}(q)$ and $\chi_k^{(q)}(p)$ exactly. **Refutes** naive "$p=x^2+27y^2 \Rightarrow p \equiv 1 \pmod 4$" (`3,474/6,898 = 50.36%` are $\equiv 3 \pmod 4$, smallest $p=31$) and **rescues** the unconditional pure-$x^2+27y^2$ kill on `3x+1` via a 2-line **Mod-3 Valuation-Parity Theorem** ($a_t$ even $\ge 2 \Rightarrow$ strict descent; `1,625/1,625` on `3x+1` vs `0/2,463` on `3x-1`, and `0` cubic/Gauss steps on `5x+1`). Kummer's cubic Gauss sum $g_3(p)$ (`1,610` primes $\le 30{,}000$, `0` cubic-equation errors, Class I/II/III = `44.22% / 32.80% / 22.98%`) and unit-invariant Hecke angles $6\theta_3, 4\theta_4$ exhibit **zero lag-1 memory** ($\chi^2 \le 3.68$, $|z| \le 1.41$). |
| **5** | **Complete `404`-Cycle + `5x+1` Audit & Global Higher-Reciprocity Barrier** | **`[C]`+`[P]`+`[H]`** | Gate-0 calibration passes overwhelmingly: **`103/404` (`25.5%`)** real primitive $3x \pm d$ cycles (`67` cubic, `76` quartic, `26` pure $C_4$, **`62` in our `14` brand-new density-$1/2$ quartic kills**) and **`3/3`** known `5x+1` cycles live inside our `211` `3x+1`-killed sets. Pooled de-shifted cycle transitions (`5,943` steps) reproduce $C_k^{\mathrm{same}}$ (`max |z| = 2.58`) and extract $\arg(\pi_{37})$ to `0.0034` rad. Pure $x^2+27y^2$ and $x^2+64y^2$ contain `0/404` real cycles. Honest Haar-Pinning Barrier explains why single-prime $k$-th power-residue filters cannot close generic cycles or orbits without $2$-adic coupling. |

---

## Pillar 1 — Valuation-Coupled Cubic ($k=3$) & Quartic ($k=4$) Residue Automata

### 1.1 Valuation-Locking Mechanism & Multiplicative Scaling Isomorphism `[P]`

Let $p$ be a prime with $p \equiv 1 \pmod k$ ($k \in \{3, 4\}$), $p \nmid 2 q_0 d$, and let $\chi_k : \mathbb{F}_p^\times \to \mu_k$ be a multiplicative character of exact order $k$. Let $C_k = \ker(\chi_k) = (\mathbb{F}_p^\times)^k$ be the subgroup of $k$-th power residues.

**Theorem 1.1 (Valuation-Locking & Canonical Coset Labeling) `[P]`:**
Along any accelerated step $2^{a_t} x_{t+1} = q_0 x_t + d$ with $p \nmid x_t x_{t+1}(q_0 x_t + d)$:
$$\chi_k(2)^{a_t} = \chi_k(q_0 x_t + d)\,\overline{\chi_k(x_{t+1})}.$$
Let $m = \operatorname{ord}(\chi_k(2)) \in \{1, 2, 3, 4\}$.
1. **Cubic ($k = 3$):** $-1 = (-1)^3 \in C_3$ always. When $2 \notin C_3$ (equivalently $p \ne x^2 + 27y^2$, asymptotic density $2/3$ of $p \equiv 1 \pmod 3$), $m = 3$, the cosets $\{C_3, 2C_3, 4C_3\}$ are **canonically labeled** independently of the primitive root $g$, and constraining $x_{t+1}$ to any single coset locks $a_t \bmod 3$ uniquely as a function of $x_t \bmod p$.
2. **Quartic ($k = 4$):** $\chi_4(-1) = (-1)^{(p-1)/4}$, splitting $p \equiv 1 \pmod 4$ into three regimes:
   - **$p \equiv 5 \pmod 8$:** $\chi_4(-1) = -1$ (so **$-1 \notin C_4$**, freeing pure quartic residues $C_4$ from the $a=1$ fixed point $x \equiv -1 \pmod p$!) and $(2/p) = -1$, so **$\chi_4(2) = \pm i$ ($m = 4$) ALWAYS**. The four cosets $\{C_4, 2C_4, 4C_4 = -C_4, 8C_4 = -2C_4\}$ are canonically labeled, and staying in any single coset locks $a_t \bmod 4$ uniquely.
   - **$p \equiv 1 \pmod 8$, $2 \notin C_4$ ($\chi_4(2) = -1$, $m = 2$):** $-1 \in C_4$ and $2 \in C_2 \setminus C_4 = 2C_4$. Staying in any single coset $\chi_4 = \zeta$ forbids the half of residues where $\chi_4(q_0 x_t + d) \notin \{\pm \zeta\}$ and locks $a_t \bmod 2$ on the remaining half.
   - **$p \equiv 1 \pmod 8$, $2 \in C_4$ ($p = x^2 + 64y^2$, $\chi_4(2) = +1$, $m = 1$):** $-1 \in C_4$ and $2 \in C_4$.

**Theorem 1.2 (Exact Weighted Residue Graph & Unconditional $\Delta = \infty$ Kill Criterion) `[P]`:**
For any subset $S \subseteq \mathbb{F}_p^\times$ and map $T_{3,d}(x) = (3x+d)/2^{a(x)}$ ($p \nmid 2d$), define the directed weighted graph $G_S^{(3x+d)}$ on vertex set $S$ with an edge $u \to v$ of weight $r_0 \in \{1, \dots, \operatorname{ord}_p(2)\}$ whenever $3u + d \not\equiv 0 \pmod p$ and $v \equiv 2^{-r_0}(3u + d) \pmod p$. Because $2^1, \dots, 2^{\operatorname{ord}_p(2)} \pmod p$ are pairwise distinct, every valid step $x_t \to x_{t+1}$ within $S \pmod p$ satisfies $a_t \equiv r_0 \pmod{\operatorname{ord}_p(2)}$ and hence $a_t \ge r_0 = w(u \to v)$. Let $S' \subseteq S$ be the maximal forward-infinite core (obtained by iteratively removing vertices of out-degree $0$).
1. If $S' = \emptyset$ ($G_S$ is a DAG, $\mu^* = +\infty$), every orbit remaining in $S \pmod p$ terminates in at most $|S|$ steps (zero cycles, zero divergent orbits).
2. If $S' \ne \emptyset$ and there exist integers $P, Q \ge 1$ with **$2^P > 3^Q$** and an integer potential $\Phi : S' \to \mathbb{Z}$ such that
   $$Q \cdot w(u \to v) + \Phi(u) - \Phi(v) \ge P \qquad \forall (u \to v) \in E(G_{S'}),$$
   then every infinite $3x+1$ orbit remaining in $S \pmod p$ satisfies $\sum_{t=0}^{N-1} a_t \ge \frac{P}{Q} N - \frac{\operatorname{span}(\Phi)}{Q}$, forcing $\liminf_{t \to \infty} x_t \le X_{\mathrm{crit}} := \lfloor (2^{P/Q} - 3)^{-1} \rfloor$ (equivalently the largest integer $X \ge 1$ with $(3X+1)^Q \ge X^Q 2^P$). Consequently:
   - **ZERO divergent $3x+1$ orbits** remain in $S \pmod p$ ($\Delta = \infty$, zero Baker/Rhin/Barina); and
   - If every odd $3 \le x \le X_{\mathrm{crit}}$ enters the trivial $\{1\}$ cycle under $3x+1$, then **ZERO nontrivial $3x+1$ cycles** remain in $S \pmod p$.

**Theorem 1.3 (Multiplicative $d$-Scaling Isomorphism) `[P]`:**
For any $p \nmid 2d$ and any union of $C_k$-cosets $S \subseteq \mathbb{F}_p^\times$, the bijection $u \mapsto d u \pmod p$ is an **exact weight-preserving graph isomorphism**
$$G_S^{(3x+1)} \xrightarrow{\;\sim\;} G_{d S}^{(3x+d)},$$
since $2^a v \equiv 3u + 1 \pmod p \iff 2^a (dv) \equiv 3(du) + d \pmod p$. Consequently, the multiset of Karp minimum cycle means across all $C_k$-coset subsets is **100% invariant** across all $d$ with $p \nmid d$, while the $a=1$ fixed point shifts from $-1 \in -C_k$ to $-d \in -d C_k$. (This immediately explains why real $3x+d$ cycles can live inside $3x+1$-killed sets $S$ whenever $-d \in S$ or $d > 1$ admits $x_{\min} \le \lfloor d / (2^{\mu^*} - 3) \rfloor$.)

### 1.2 Complete Exact-Integer Census Across All Primes $p \le 500$ `[C]`

All $45$ primes $p \equiv 1 \pmod 3 \le 500$ (`15` with $2 \in C_3$, `30` with $2 \notin C_3$) and all $44$ primes $p \equiv 1 \pmod 4 \le 500$ (`8` with $\chi_4(2)=+1$, `12` with $\chi_4(2)=-1$, `24` with $p \equiv 5 \pmod 8$, $\chi_4(2)=\pm i$) were exhaustively analyzed by exact Tarjan SCC + Karp DP (`p1_automata.c`) and independently re-certified in arbitrary-precision integer arithmetic (`p1_certify.py`, zero floats, exact `2**P > 3**Q` and per-edge Bellman–Ford potential verification).

| Degree & Regime ($p \le 500$) | Subset Size | `3x+1` Killed / No-FP | DAGs | Finite $\mu^* > \log_2 3$ | `5x+1` Killed / No-FP ($\mu^* > \log_2 5$) |
|---|---:|---:|---:|---:|---:|
| **$k=3$, $2 \in C_3$** (`15` primes) | `1/3` | `24 / 30` (`80.0%`) | `1` | `23` | `2 / 30` (`6.7%`) |
| **$k=3$, $2 \notin C_3$** (`30` primes) | `1/3` | **`49 / 60` (`81.7%`)** | `1` | **`48`** | `4 / 60` (`6.7%`) |
| **$k=3$, all** (`45` primes) | `2/3` ($\chi_3 \ne 1$) | **`0 / 45` (`0.0%`)** | `0` | `0` | `0 / 45` (`0.0%`) |
| **$k=4$, $\chi_4(2)=+1$** (`8` primes) | `1/4` | `20 / 24` (`83.3%`) | `0` | `20` | `15 / 24` (`62.5%`) |
| **$k=4$, $\chi_4(2)=-1$** (`12` primes, $1\bmod 8$) | `1/4` | **`32 / 36` (`88.9%`)** | `0` | **`32`** | `21 / 36` (`58.3%`) |
| **$k=4$, $\chi_4(2)=\pm i$** (`24` primes, $5\bmod 8$) | `1/4` | **`68 / 72` (`94.4%`)** | `1` | **`67`** | `31 / 69` (`44.9%`) |
| $\quad\hookrightarrow$ Pure $C_4$ ($\chi_4 = 1$, $p \equiv 5 \pmod 8$) | `1/4` | **`23 / 24` (`95.8%`)** | `0` | **`23`** | — |
| $\quad\hookrightarrow$ Canonical $2C_4$ ($\chi_4 = -1$, $1\bmod 8, \chi_4(2)=-1$) | `1/4` | **`12 / 12` (`100.0%`)** | `0` | **`12`** | — |
| **$k=4$, $\chi_4(2)=+1$** (`8` primes) | `2/4` | `4 / 24` (`16.7%`) | `0` | `4` | `0 / 24` (`0.0%`) |
| **$k=4$, $\chi_4(2)=-1$** (`12` primes) | `2/4` | `4 / 36` (`11.1%`) | `0` | `4` | `0 / 36` (`0.0%`) |
| **$k=4$, $\chi_4(2)=\pm i$** (`24` primes) | `2/4` | **`10 / 72` (`13.9%`)** | `0` | **`10`** | `1 / 69` (`1.4%`) |
| **$k=4$, all** (`44` primes) | `3/4` | **`0 / 44` (`0.0%`)** | `0` | `0` | `0 / 44` (`0.0%`) |
| **GRAND TOTAL (`3x+1` certified kills)** | — | **`211`** | **`3`** | **`208`** | **`74`** |

**Independent Exact-Integer Certification Ledger (`p1_certify.py`, `[C]`):**
- **`211 / 211`** kills certified (`3` DAGs: $p=7, k=3, 2C_3$; $p=31, k=3, g^2 C_3$; $p=5, k=4, 8C_4$; plus `208` finite Bellman–Ford potentials).
- **`557,226`** sound core edges individually verified for $Q \cdot w(u \to v) + \Phi(u) - \Phi(v) \ge P$; **`208 / 208`** exact big-integer $2^P > 3^Q$ checks passed (`0` floats); $\max \operatorname{span}(\Phi) = 211$.
- Tightest certified Karp mean: **$\mu^* = 8/5 = 1.600000$** (at $p = 41$ and $p = 313$, $k=4$, `mask=0x6`), giving exact maximum critical threshold **$X_{\mathrm{crit}} = 31$** ($\lfloor 1/(2^{8/5}-3)\rfloor = 31$). Direct check of all $15$ odd integers $3 \le x \le 31$ confirms $100\%$ convergence to $1$, closing every single one of the `211` kills unconditionally with $\Delta = \infty$.
- **Exact `3x-1` and `3x+5` isomorphism check:** `3x-1` matches `3x+1` identically (`73` cubic, `138` quartic); `3x+5` matches identically for every $p \ne 5$ (`73` cubic, `133` quartic, omitting the `5` kills at $p = 5$).

### 1.3 All 18 Density-$1/2$ Quartic Kills (4 C239 Cross-Checks + 14 Brand-New Kills) `[C]`

| Prime $p$ | Regime | Subset $S$ (Density $1/2$) | Exact $\mu^* = P/Q$ | Core $|S'|/|S|$ | Relation to Prior Art |
|---:|---|---|---:|---:|---|
| `5` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $\mathrm{QNR}_5 = 2C_4 \cup 8C_4$ (`0xa`) | `4/1 = 4.0000` | `1/2` | Matches C239 (`QNR_5`) |
| `61` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $\mathrm{QNR}_{61}$ (`0xa`) | `5/3 = 1.6667` | `30/30` | Matches C239 (`QNR_61`) |
| `337` | $1\bmod 8$ ($\chi_4(2)=+1$) | $\mathrm{QNR}_{337}$ (`0xa`) | `5/3 = 1.6667` | `84/168` | Matches C239 (`QNR_337`) |
| `457` | $1\bmod 8$ ($\chi_4(2)=-1$) | $\mathrm{QNR}_{457}$ (`0xa`) | `17/10 = 1.7000` | `114/228` | Matches C239 (`QNR_457`) |
| `5` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 8C_4$ (`0x9`) | `2/1 = 2.0000` | `1/2` | **NEW** (canonical mixed) |
| `13` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 2C_4$ (`0x3`) | `5/3 = 1.6667` | `6/6` | **NEW** (canonical mixed) |
| `13` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 8C_4$ (`0x9`) | `2/1 = 2.0000` | `6/6` | **NEW** (canonical mixed) |
| `29` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 2C_4$ (`0x3`) | `2/1 = 2.0000` | `13/14` | **NEW** (canonical mixed) |
| `29` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 8C_4$ (`0x9`) | `7/4 = 1.7500` | `14/14` | **NEW** (canonical mixed) |
| `109` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 2C_4$ (`0x3`) | `27/16 = 1.6875` | `54/54` | **NEW** (canonical mixed) |
| `149` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 8C_4$ (`0x9`) | `5/3 = 1.6667` | `73/74` | **NEW** (canonical mixed) |
| `157` | $5\bmod 8$ ($\chi_4(2)=\pm i$) | $C_4 \cup 2C_4$ (`0x3`) | `22/13 = 1.6923` | `77/78` | **NEW** (canonical mixed) |
| `17` | $1\bmod 8$ ($\chi_4(2)=-1$) | $2C_4 \cup g^3 C_4$ (`0xc`) | `5/2 = 2.5000` | `7/8` | **NEW** ($2 \notin C_4$ mixed) |
| `41` | $1\bmod 8$ ($\chi_4(2)=-1$) | $2C_4 \cup g C_4$ (`0x6`) | `8/5 = 1.6000` | `19/20` | **NEW** ($2 \notin C_4$ mixed) |
| `313` | $1\bmod 8$ ($\chi_4(2)=-1$) | $2C_4 \cup g C_4$ (`0x6`) | `8/5 = 1.6000` | `156/156` | **NEW** ($2 \notin C_4$ mixed) |
| `73` | $1\bmod 8$ ($\chi_4(2)=+1$) | $g^2 C_4 \cup g^3 C_4$ (`0xc`) | `2/1 = 2.0000` | `16/36` | **NEW** (core-pruned) |
| `113` | $1\bmod 8$ ($\chi_4(2)=+1$) | $g^2 C_4 \cup g^3 C_4$ (`0xc`) | `2/1 = 2.0000` | `26/56` | **NEW** (core-pruned) |
| `257` | $1\bmod 8$ ($\chi_4(2)=+1$) | $g^2 C_4 \cup g^3 C_4$ (`0xc`) | `5/3 = 1.6667` | `64/128` | **NEW** (core-pruned) |

### 1.4 Three Structural Refutations & The Universal $\{-5, -7\}$ Chebotarev Obstruction `[P]`+`[C]`

1. **Universal $\{-5,-7\}$ Obstruction on Pure $C_4$ ($p \equiv 5 \pmod 8$) `[P]`+`[C]`:**
   Exactly `23 / 24` primes $p \equiv 5 \pmod 8 \le 500$ unconditionally kill pure quartic residues $C_4(p)$. The **sole survivor** is **$p = 421$**, with $\mu^* = 3/2$. Exact witness search returns the 2-cycle **`414 -> 416 (a=2), 416 -> 414 (a=1)`** — which is literally the negated `3x-1` cycle **$\{-7, -5\} \pmod{421}$**! Since $3(-5)+1 = 2(-7)$ and $3(-7)+1 = 4(-5)$ hold identically in $\mathbb{Z}$, for **every** prime $p \equiv 5 \pmod 8$ satisfying $\chi_4(5) = \chi_4(7) = -1$ (asymptotic Chebotarev density **$1/16$** of $p \equiv 5 \pmod 8$), both $-5$ and $-7$ lie in $C_4(p)$, forcing $\mu^*(G_{C_4(p)}) \le 3/2 < \log_2 3$ unconditionally. Thus $p = 421$ is the exact smallest prime in a positive-density family of unkillable pure-$C_4$ moduli.
2. **Refutation of Density-$2/3$ Cubic Nonresidue & Density-$3/4$ Quartic Complement Kills `[C]`:**
   Across all $p \le 500$, **`0 / 45`** density-$2/3$ cubic nonresidue sets ($\chi_3 \ne 1$) and **`0 / 44`** density-$3/4$ quartic complements ($\chi_4 \ne \chi_4(-1)$) achieve $\mu^* > \log_2 3$. The highest Karp means attained are $\mu^* = 3/2$ (at $p = 37$, `mask=0x6`) and $\mu^* = 13/9 = 1.4444$ (at $p = 17$, `mask=0xe`). On subsets of density $\ge 2/3$, weight-$\{1, 2\}$ cycles survive in every modulus $\le 500$.
3. **Refutation of Naive Binary $\{1, \infty\}$ Collapse for $2 \in C_k$ & Mechanism Contrast `[P]`+`[C]`:**
   Across all `202` $(p, S)$ pairs with $2 \in C_k$ ($k \in \{3, 4\}, p \le 500$), the exact weighted-graph spectrum splits as: `1` DAG ($\mu^* = +\infty$), `101` exact $\mu^* = 1$, `53` intermediate $1 < \mu^* \le \log_2 3$, and **`47` finite-mean kills** ($\log_2 3 < \mu^* < \infty$). Why does $2 \in C_k$ allow finite $\mu^* > 1$? Because even though $3u+1 \in S$ implies $(3u+1)/2 \in S$, the weight-$1$ target $v_1 = (3u+1)/2$ can itself have $3v_1+1 \notin S$ and be **pruned** from the forward-infinite core $S'$, leaving only higher-weight edges $u \to (3u+1)/2^a$ ($a \ge 2$) inside $S'$! This reveals a sharp mechanistic contrast:
   - **$2 \in C_k$ kills** operate by **massive state pruning** (`core/|S| ~ 1/k`, e.g. `4/10` at $p=31$, `16/36` at $p=73$, `64/128` at $p=257$);
   - **$2 \notin C_k$ kills** operate by **pure valuation-locking** with almost **zero state pruning** (`core/|S| ~ 99%–100%`, e.g. `54/54` at $p=109$, `156/156` at $p=313$, `162/162` at $p=487$).

---

## Pillar 2 — Exact Conjugate, Same-Sign, & Mixed Jacobi-Sum Laws and Prime-Phase Extraction

### 2.1 Exact Closed-Form Haar Expectations & Primary Prime Norms `[P]`

Let $p \equiv 1 \pmod k$ ($k \in \{3, 4\}$), $p \nmid 2 q d$, and let $\chi_k : \mathbb{F}_p^\times \to \mu_k$ be a character of exact order $k$ with $\chi_k(0) = 0$. Write $\chi_2 = \chi_4^2$ for the Legendre symbol when $k = 4$. Under the exact asymptotic Haar distribution of odd integers ($x \sim \mathrm{Unif}(\mathbb{F}_p)$ independent of $a \sim \mathrm{Geom}(1/2)$, $P(a) = 2^{-a}$ for $a \ge 1$, $y \equiv 2^{-a}(qx+d) \pmod p$):

**Theorem 2.1 (Exact Collatz–Jacobi Correlation Laws) `[P]`:**
1. **Conjugate correlation ($O(1/p)$, $d$-independent):**
   $$C_k^{\mathrm{conj}}(p; q, d) := \mathbb{E}\!\left[\chi_k(x)\,\overline{\chi_k(y)}\right] = -\frac{\chi_k(2)\,\overline{\chi_k(q)}}{p\,\bigl(2 - \chi_k(2)\bigr)}.$$
   *Proof:* $\overline{\chi_k(y)} = \chi_k(2)^a\,\overline{\chi_k(qx+d)}$ gives $\sum_{a=1}^\infty 2^{-a}\chi_k(2)^a = \frac{\chi_k(2)}{2 - \chi_k(2)}$. Substituting $u = -qx/d$ gives $\sum_{x \in \mathbb{F}_p} \chi_k(x)\overline{\chi_k(qx+d)} = \chi_k(-1)\overline{\chi_k(q)}\,J(\chi_k, \bar{\chi}_k) = -\chi_k(-1)^2\overline{\chi_k(q)} = -\overline{\chi_k(q)}$. $\square$
2. **Same-sign correlation ($\Theta(1/\sqrt{p})$, phase-locked to $J(\chi_k, \chi_k)$):**
   $$C_k^{\mathrm{same}}(p; q, d) := \mathbb{E}\!\left[\chi_k(x)\,\chi_k(y)\right] = \frac{\chi_k(-1)\,\chi_k(d)^2\,\overline{\chi_k(q)}\,\overline{\chi_k(2)}}{p\,\bigl(2 - \overline{\chi_k(2)}\bigr)}\,J(\chi_k, \chi_k),$$
   with exact modulus $|C_k^{\mathrm{same}}(p; q, d)| = \frac{1}{\sqrt{p}\,|2 - \overline{\chi_k(2)}|}$ (since $|J(\chi_k,\chi_k)| = \sqrt{p}$).
   *Proof:* $\chi_k(y) = \overline{\chi_k(2)}^a\chi_k(qx+d)$ yields $\sum_{a=1}^\infty 2^{-a}\overline{\chi_k(2)}^a = \frac{\overline{\chi_k(2)}}{2 - \overline{\chi_k(2)}}$, and substituting $u = -qx/d$ transforms $\sum_x \chi_k(x)\chi_k(qx+d)$ into $\chi_k(-1)\chi_k(d)^2\overline{\chi_k(q)} \sum_u \chi_k(u)\chi_k(1-u) = \chi_k(-1)\chi_k(d)^2\overline{\chi_k(q)}\,J(\chi_k,\chi_k)$. $\square$
3. **Mixed quartic–quadratic correlations ($k = 4$, unattenuated $1/\sqrt{p}$ for $p \equiv 1 \pmod 8$):**
   Using the exact Gauss-sum ratio $J(\chi_4, \chi_2) = \frac{g(\chi_2)^2}{g(\chi_4)g(\bar{\chi}_4)}\,J(\chi_4, \chi_4) = \chi_4(-1)\,J(\chi_4, \chi_4)$:
   $$C_{4,2}(p; q, d) := \mathbb{E}\!\left[\chi_4(x)\,\chi_2(y)\right] = \frac{\chi_4(d)^3\,\overline{\chi_4(q)}\,(2/p)}{p\,\bigl(2 - (2/p)\bigr)}\,J(\chi_4, \chi_4),$$
   $$C_{2,4}(p; q, d) := \mathbb{E}\!\left[\chi_2(x)\,\chi_4(y)\right] = \frac{\chi_4(-1)\,\chi_4(d)^3\,\chi_2(q)\,\overline{\chi_4(2)}}{p\,\bigl(2 - \overline{\chi_4(2)}\bigr)}\,J(\chi_4, \chi_4).$$
   For $p \equiv 1 \pmod 8$, $(2/p) = +1$, so $\frac{(2/p)}{2-(2/p)} = 1$ and **$|C_{4,2}(p; q, d)| = 1/\sqrt{p}$** with zero geometric-series attenuation ($3\times$ stronger than $|C_4^{\mathrm{same}}|$ whenever $\chi_4(2) = -1$!).
4. **Exact Primary Eisenstein/Gaussian Prime Normalization `[P]`+`[C]`:**
   - **Cubic ($k=3$):** $J(\chi_3, \chi_3) = \frac{L \pm 3M\sqrt{-3}}{2} \equiv -1 \pmod 3$, where $4p = L^2 + 27M^2$ ($L \equiv 1 \pmod 3, M > 0$).
   - **Quartic ($k=4$):** $J(\chi_4, \chi_4) = -\chi_4(-1)\,\pi_p$, where $\pi_p = a + bi \in \mathbb{Z}[i]$ ($a$ odd, $b$ even, $a+b \equiv 1 \pmod 4$) is the primary Gaussian prime above $p$ ($\pi_p \equiv 1 \pmod{2+2i}$). Thus $J(\chi_4,\chi_4) = -\pi_p$ for $p \equiv 1 \pmod 8$ and $J(\chi_4,\chi_4) = +\pi_p$ for $p \equiv 5 \pmod 8$, and the $\chi_4(-1)$ factors cancel in $C_4^{\mathrm{same}}$:
     $$C_4^{\mathrm{same}}(p; q, d) = -\frac{\chi_4(d)^2\,\overline{\chi_4(q)}\,\overline{\chi_4(2)}}{p\,\bigl(2 - \overline{\chi_4(2)}\bigr)}\,\pi_p.$$
5. **Sign-Conjugacy Duality ($qx+d$ vs. $qx-d$) `[P]`:**
   Since $\chi_k(-1)^2 = +1$ always, $C_3^{\mathrm{same}}(p; q, -d) = +C_3^{\mathrm{same}}(p; q, d)$ and $C_4^{\mathrm{same}}(p; q, -d) = +C_4^{\mathrm{same}}(p; q, d)$ are **identically invariant** under $d \mapsto -d$. By contrast, $\chi_4(-1)^3 = \chi_4(-1)$ makes $C_{4,2}$ and $C_{2,4}$ **exact even** for $p \equiv 1 \pmod 8$ and **exact sign-flip anti-symmetric** ($C_{4,2}(p; q, -d) = -C_{4,2}(p; q, d)$) for $p \equiv 5 \pmod 8$!

### 2.2 Machine-Precision Audit & Empirical Prime-Phase Extraction (`500,000` Real Steps) `[C]`

- **Exact Algebraic Verification (`p2_jacobi.c`, all $p \le 500$, all 4 maps `3x+1, 3x-1, 3x+5, 5x+1`):**
  - Cubic (`180` prime-map checks): $\max|\text{err } C_3^{\mathrm{conj}}| = 2.327 \times 10^{-17}$, $\max|\text{err } C_3^{\mathrm{same}}| = 8.327 \times 10^{-17}$; primary norm `45/45` exact.
  - Quartic (`174` prime-map checks): $\max|\text{err } C_4^{\mathrm{conj}}| = 1.707 \times 10^{-16}$, $\max|\text{err } C_4^{\mathrm{same}}| = 3.249 \times 10^{-16}$, $\max|\text{err } C_{4,2}| = 3.103 \times 10^{-17}$, $\max|\text{err } C_{2,4}| = 3.249 \times 10^{-16}$; $J(\chi_4,\chi_2) = \chi_4(-1)J(\chi_4,\chi_4)$ `0` errors; primary Gaussian norm $J(\chi_4,\chi_4) = -\chi_4(-1)\pi_p$ `44/44` exact (`20/20` for $p \equiv 1 \pmod 8$, `24/24` for $p \equiv 5 \pmod 8$).
  - Sign-conjugacy duality (`3x+1` vs `3x-1`): `0.000e+00` across all 4 identities.

- **Methodological Coalescence Diagnostic:** Sampling consecutive odd seeds ($10^{14} + 2s + 1$) causes Collatz trajectories to coalesce into shared tails, producing spurious `35σ–54σ` deviations from Haar despite uniform $\mathbb{F}_p$ being the exact stationary distribution of the mod-$p$ Collatz Markov chain. Using either `500,000` independent random 60-bit 1-step starts (`max |z| = 2.83` across all `48` real/imag components) OR **`500,000` genuine consecutive `3x+1` trajectory transitions** across `6,115` independent 60-bit seeds (`250` steps/seed, zero coalescence) restores exact Gaussian agreement (`max |z| = 1.50` cubic, `2.46` quartic, `1.50` mixed $C_{4,2}$) and extracts $\arg(J(\chi_k,\chi_k))$ directly from Collatz orbits to **3–4 decimal places**:

| Prime $p$ | Observable | Exact $\operatorname{Re} C$ | Emp $\operatorname{Re} C$ | Exact $\operatorname{Im} C$ | Emp $\operatorname{Im} C$ | $(z_{\mathrm{Re}}, z_{\mathrm{Im}})$ | $\arg(J)_{\mathrm{exact}}$ | $\arg(\hat{J})_{\mathrm{Collatz}}$ | $|\Delta\arg|$ (rad) | $|C_{\mathrm{same}}|$ vs $|C_{\mathrm{conj}}|$ |
|---:|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| `7` | $C_3^{\mathrm{same}}$ | `+0.071429` | `+0.071162` | `-0.123718` | `-0.124084` | `(-0.30, -0.47)` | `-1.38067` | `-1.38356` | `0.00289` | `0.1429` vs `0.0540` |
| `13` | $C_3^{\mathrm{same}}$ | `+0.087912` | `+0.087962` | `-0.057101` | `-0.057435` | `(+0.05, -0.39)` | `-2.33696` | `-2.33937` | `0.00241` | `0.1048` vs `0.0291` |
| `19` | $C_3^{\mathrm{same}}$ | `+0.037594` | `+0.037202` | `+0.078138` | `+0.077520` | `(-0.41, -0.67)` | `-0.63856` | `-0.63757` | **`0.00099`** | `0.0867` vs `0.0199` |
| `43` | $C_3^{\mathrm{same}}$ | `+0.151163` | `+0.151589` | `+0.020140` | `+0.019643` | `(+0.41, -0.56)` | `+2.22685` | `+2.22326` | `0.00359` | `0.1525` vs `0.0233` |
| `67` | $C_3^{\mathrm{same}}$ | `+0.039446` | `+0.039790` | `-0.024005` | `-0.024391` | `(+0.34, -0.40)` | `+1.88118` | `+1.87795` | `0.00323` | `0.0462` vs `0.0056` |
| `5` | $C_4^{\mathrm{same}}$ | `+0.160000` | `+0.158996` | `+0.120000` | `+0.120440` | `(-1.45, +0.55)` | `-2.03444` | `-2.02966` | `0.00478` | `0.2000` vs `0.0894` |
| `73` | $C_4^{\mathrm{same}}$ | `-0.041096` | `-0.041398` | `-0.109589` | `-0.109028` | `(-0.31, +0.57)` | `+1.21203` | `+1.20791` | `0.00411` | `0.1170` vs `0.0137` |
| `13` | $C_{4,2}$ | `-0.076923` | `-0.077128` | `+0.051282` | `+0.051314` | `(-0.24, +0.03)` | `-0.58800` | `-0.58706` | **`0.00094`** | unattenuated $1/3\sqrt{13}$ |
| `17` | $C_{4,2}$ | `+0.235294` | `+0.234398` | `+0.058824` | `+0.059078` | `(-0.99, +0.28)` | `+1.81577` | `+1.81770` | `0.00192` | **`1/\sqrt{17}=0.2425`** |
| `41` | $C_{4,2}$ | `-0.097561` | `-0.097350` | `-0.121951` | `-0.121162` | `(+0.22, +0.83)` | `+2.46685` | `+2.46474` | `0.00211` | **`1/\sqrt{41}=0.1562`** ($3\times |C_4^{\mathrm{same}}|$) |

---

## Pillar 3 — Kummer Cubic Gauss Sums, Prime-to-Prime Reciprocity ($p \to q$), & Euler/Gauss Rigidity

### 3.1 Exact Cornacchia & Splitting Census ($p \le 500{,}000$) and Kummer Census ($p \le 30{,}000$) `[C]`+`[R]`

Running `p3_kummer_reciprocity.c` over all primes up to $500{,}000$:
- **Eisenstein Cornacchia ($p \equiv 1 \pmod 3$, `20,733` primes):** `0` errors in $4p = L_p^2 + 27 M_p^2$ ($L_p \equiv 1 \pmod 3, M_p > 0$). Exact splitting criteria verified with **`0` errors across all `20,733` primes**:
  - Euler cubic-$2$ criterion: $2 \in C_3(p) \iff 2 \mid M_p \iff p = x^2 + 27y^2$ (`6,898` primes).
  - Jacobi cubic-$3$ criterion: $3 \in C_3(p) \iff 3 \mid M_p$.
- **Gaussian Cornacchia ($p \equiv 1 \pmod 4$, `20,731` primes):** `0` errors in $p = a_p^2 + b_p^2$ ($a_p > 0$ odd, $b_p > 0$ even). Exact Gauss quartic-$2$ criterion $2 \in C_4(p) \iff 8 \mid b_p \iff p = x^2 + 64y^2$ verified with **`0` errors across all `20,731` primes** (`5,139` primes, `0` outside $p \equiv 1 \pmod 8$).
- **Kummer Cubic Gauss Sum Census ($p \equiv 1 \pmod 3, p \le 30{,}000$, `1,610` primes):**
  Using $g_3(p) = 1 + 6 \sum_{r \in C_3 \cap [1,(p-1)/2]} \cos(2\pi r / p)$, the exact cubic identity $g_3(p)^3 - 3p g_3(p) - p L_p = 0$ passes with **`0 / 1,610` errors** ($\max$ relative residual $1.179 \times 10^{-10}$). The three Kummer sectors yield **Class I ($g_3 > \sqrt{p}$): `712` (`44.22%`)**, **Class II ($|g_3| < \sqrt{p}$): `528` (`32.80%`)**, **Class III ($g_3 < -\sqrt{p}$): `370` (`22.98%`)**, displaying the classical finite-range Class-I excess converging slowly toward Heath-Brown–Patterson's asymptotic $(1/3, 1/3, 1/3)$ `[R: Heath-Brown & Patterson 1979]`.

### 3.2 Exact Prime-to-Prime Reciprocity Pinning & Euler/Gauss Rigidity `[P]`+`[C]`

**Theorem 3.1 (Exact Prime-to-Prime Higher-Reciprocity Pinning Law) `[P]`:**
For any distinct odd primes $p, q$ linked by $q_0 p + d = 2^a q$ ($p, q \nmid q_0 d$) and any $k \in \{3, 4\}$:
1. If $p \equiv 1 \pmod k$: $\chi_k^{(p)}(q) = \chi_k^{(p)}(d)\,\chi_k^{(p)}(2)^{-a}$. For `3x+1` ($d = 1$), $\chi_k^{(p)}(q) = \chi_k^{(p)}(2)^{-a}$, so:
   - $2 \in C_k(p) \implies q \in C_k(p)$ unconditionally (`100%`);
   - $2 \notin C_3(p) \implies [q \in C_3(p) \iff 3 \mid a]$;
   - $\chi_4^{(p)}(2) = -1 \implies [q \in C_4(p) \iff 2 \mid a]$;
   - $p \equiv 5 \pmod 8 \implies [q \in C_4(p) \iff 4 \mid a]$.
2. If $q \equiv 1 \pmod k$: $\chi_k^{(q)}(p) = \chi_k^{(q)}(-d)\,\overline{\chi_k^{(q)}(q_0)}$ (**100% independent of $a$ and $p$!**). In particular, for `3x+1` cubic pairs ($q \equiv 1 \pmod 3$), **$p \in C_3(q) \iff 3 \in C_3(q) \iff 3 \mid M_q$**.

*Empirical verification (`p3_kummer_reciprocity.c`, `[C]`):* **`0` errors** across all **`7,278`** cubic pairs and **`8,006`** quartic pairs (`15,284` total prime-to-prime transitions across `3x+1`, `3x-1`, `3x+5`, `5x+1` up to $500{,}000$).

**Refutation & Mod-3 Rescue — Euler $x^2 + 27y^2$ vs. Gauss $x^2 + 64y^2$ Prime Rigidity `[P]`+`[C]`:**
- **Refutation:** The naive claim "$p = x^2 + 27y^2 \implies p \equiv 1 \pmod 4$" is **FALSE**: when $2 \mid x$ and $2 \nmid y$, $x^2 + 27y^2 \equiv 3 \pmod 4$. Among all `6,898` Euler cubic-$2$ primes $\le 500{,}000$, **`3,424` (`49.64%`)** are $\equiv 1 \pmod 4$ and **`3,474` (`50.36%`)** are $\equiv 3 \pmod 4$ (smallest counterexample: **$p = 31 = 2^2 + 27\cdot 1^2 \equiv 3 \pmod 4$**).
- **Theorem 3.2 (Unconditional Kill of Pure $x^2+27y^2$ and Pure $x^2+64y^2$ Orbits on `3x+1`) `[P]`:**
  1. **Gauss $\{x^2 + 64y^2\}$:** Every odd $n = x^2 + 64y^2$ satisfies $n \equiv 1 \pmod 8$, so $3n+1 \equiv 4 \pmod 8 \implies a(n) \ge 2 \implies T_{3x+1}(n) \le (3n+1)/4 < n$ strictly at every step (zero nontrivial cycles, zero divergent orbits, prime or composite).
  2. **Euler $\{x^2 + 27y^2\}$ (2-line Mod-3 Valuation-Parity Rescue):** For any `3x+1` orbit $(x_t)_{t \ge 0}$, every iterate $x_t$ ($t \ge 1$) satisfies $3 \nmid x_t$. Any integer $n = x^2 + 27y^2$ with $3 \nmid n$ satisfies $n \equiv x^2 \equiv 1 \pmod 3$. Along $2^{a_t} x_{t+1} = 3x_t + 1 \equiv 1 \pmod 3$, maintaining $x_{t+1} \equiv 1 \pmod 3$ forces $2^{a_t} \equiv 1 \pmod 3$, hence **$a_t$ EVEN ($a_t \ge 2$)** and **$x_{t+1} \le (3x_t + 1)/4 < x_t$ STRICTLY DECREASING** for all $t \ge 1$! Hence **zero nontrivial cycles and zero divergent orbits** of `3x+1` exist inside $\{x^2 + 27y^2\}$ (indeed inside all $x \equiv 1 \pmod 3$)!
  3. **Exact `5x+1` 1-step obstruction `[P]`:** On `5x+1`, $p \equiv 1 \pmod 3 \implies 3 \mid (5p+1)$ (forcing **zero** $1\bmod 3 \to 1\bmod 3$ prime steps!), and $p \equiv 1 \pmod 8 \implies (5p+1)/2 \equiv 3 \pmod 4$ (forcing **zero** $x^2+64y^2 \to x^2+64y^2$ prime steps!).

### 3.3 Prime-to-Prime Summary, Kummer 3×3 Independence, & Hecke Phase Null `[C]`

| Map | Total $p \to q$ | Cubic $1\bmod 3$ | $a$ Even / Odd | $q < p$ (Cubic) | Euler $q<p$ | Gauss $q<p$ | Recip. Errors | Hecke $E[\cos(6\Delta\theta_3)]$ ($z$) | Hecke $E[\cos(4\Delta\theta_4)]$ ($z$) | Kummer $3\times 3$ $\chi^2$ ($\mathrm{df}=4$, $N_{\le 100\mathrm{k}}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `8,298` | `1,625` | **`1,625 / 0`** | **`1,625/1,625`** | **`174/174`** | **`138/138`** | **`0`** | `-0.0120` (`-0.68`) | `-0.0136` (`-0.96`) | `2.18` ($N=435$) |
| **`3x-1`** | `8,229` | `2,463` | **`0 / 2,463`** | `898/2,463` | `98/264` | **`0/201`** | **`0`** | `+0.0076` (`+0.53`) | `-0.0254` (`-1.41`) | `3.14` ($N=654$) |
| **`3x+5`** | `10,918` | `3,190` | **`0 / 3,190`** | `1,105/3,190` | `113/360` | **`211/211`** | **`0`** | `-0.0096` (`-0.76`) | `-0.0078` (`-0.64`) | `3.68` ($N=888$) |
| **`5x+1`** | `4,325` | **`0`** | `0 / 0` | `0/0` | **`0/0`** | **`0/0`** | **`0`** | — | `-0.0187` (`-0.68`) | — |

Deconfounding `3x+1` by $2 \in C_3$ vs $2 \notin C_3$ yields the same null (`-0.0232` on $n=537$ vs `-0.0065` on $n=1,088$). Note that raw uncentered $\mathbb{E}[\cos(\theta_3(p)-\theta_3(q))] \approx +0.41$ and $\mathbb{E}[\cos(\theta_4(p)-\theta_4(q))] \approx +0.81$ merely reflect the restricted domains $\theta_3 \in (0,\pi)$ (independent uniform expectation $4/\pi^2 = 0.4053$) and $\theta_4 \in (0,\pi/2)$ (independent uniform expectation $8/\pi^2 = 0.8106$); the true unit-invariant Hecke grossencharacter angles $6\theta_3 \bmod 2\pi$ and $4\theta_4 \bmod 2\pi$ and Kummer's 3 sectors are completely memoryless along prime-to-prime Collatz steps.

---

## Pillar 4 — Complete `404`-Cycle Audit & Honest Global Higher-Reciprocity Barrier

### 4.1 Complete `404`-Cycle + `5x+1` Higher-Reciprocity Audit `[C]`

Independently rediscovering all primitive nontrivial positive $3x \pm d$ cycles ($|d| \le 299$, $\gcd(|d|, 6) = 1$) reproduces the exact benchmark corpus of **`404` cycles, `5,943` nodes, $\max x = 2{,}277{,}097$** (plus the `3` known `5x+1` cycles $\{1,3\}$, $\{13,33,83\}$, $\{17,43,27\}$):

1. **Gate-0 Calibration Against All `211` `3x+1`-Killed Automata ($p \le 500$):**
   - **`67 / 404` (`16.6%`)** real `3x ± d` cycles live inside `3x+1`-killed cubic ($k=3$) automata (`48` in $2 \notin C_3$).
   - **`76 / 404` (`18.8%`)** live inside `3x+1`-killed quartic ($k=4$) automata (`64` in $2 \notin C_4$).
   - **`26 / 404` (`6.4%`)** live inside `3x+1`-killed pure quartic residues $C_4$ ($p \equiv 5 \pmod 8$), e.g. `3x+269` (`len=5, min=211`) in $C_4(5)$, `3x+11` (`len=2, min=1`) in $C_4(29)$ and $C_4(37)$, `3x+203` in $C_4(61)$.
   - **`62 / 404` (`15.3%`)** live inside our **`14` brand-new density-$1/2$ non-$\mathrm{QNR}_p$ quartic kills** (e.g. `3x-17` `{73,...}` in $p=5$ `0x9` and $p=41$ `0x6`; `3x+5` `{19,...}` in $p=29$ `0x3`; `3x-139` in $p=29$ `0x9` and $p=73$ `0xc`).
   - **Union:** **`103 / 404` (`25.5%`)** real `3x ± d` cycles and **`3 / 3` (`100%`)** known `5x+1` cycles (all `3/3` inside the `14` brand-new density-$1/2$ quartic kills!) live inside `3x+1`-killed sets, confirming sharp `3x+1`-specificity.
2. **Pure Euler, Gauss, & Mod-3 Cycle Audit:**
   - Pure $\{x^2 + 27y^2\}$: **`0 / 404`** cycles (`0` prime-only). Pure $\{x^2 + 64y^2\}$: **`0 / 404`** cycles (`0` prime-only). All-prime cycles: `27 / 404`.
   - Pure $x \equiv 1 \pmod 3$: **`21 / 404`** cycles — `17` with $d \equiv 2 \pmod 3$ ($a_t$ odd allowed), and **`4`** with $d \equiv 1 \pmod 3$: `3x+55` $\{7(a=2), 19(a=4)\}$, `3x+145` $\{1(a=2), 37(a=8)\}$, `3x+229` $\{37(a=2), 85(a=2), 121(a=4)\}$, `3x+247` $\{7(a=2), 67(a=6)\}$. Every single one has $d > 1$, $x_t < d$, and **$a_t$ strictly even ($\ge 2$)**, confirming `0` negative-$d$ violations of Theorem 3.2!
3. **Pooled De-Shifted Same-Sign Jacobi-Sum Prime-Phase Extraction from the `404` Real Cycles:**
   Using the $d$-invariant observable $Z_k(p) = \overline{\chi_k(d)}^2\,\chi_k(x_t)\,\chi_k(x_{t+1})$ (whose exact Haar mean is $C_k^{\mathrm{same}}(p; 3, 1)$ for all $p \nmid d$), all `12` tested primes (`6` cubic + `6` quartic, `24` real/imag components, `N = 4,911–5,904` transitions) match Haar theory (`max |z| = 2.58`), extracting Eisenstein/Gaussian prime angles directly from real cycles (`p=37` quartic: `+1.7359` vs `+1.7393`, error **`0.0034` rad**; `p=41` quartic: `+2.4669` vs `+2.4744`, error **`0.0076` rad**; `p=13` cubic: `-2.3370` vs `-2.3535`, error `0.0165` rad).

### 4.2 Honest Global Higher-Reciprocity Barrier `[P]`+`[H]`

While valuation-coupled $2 \notin C_k$ automata dramatically expand the power-residue kill frontier beyond Continent 239 (`211` exact single-prime kills for $p \le 500$, including `23/24` pure-$C_4$ moduli on $p \equiv 5 \pmod 8$ and `14` brand-new density-$1/2$ non-$\mathrm{QNR}_p$ kills), higher reciprocity modulo any fixed finite set of odd primes $P$ obeys the **Haar-Pinning Barrier** (`[P]`+`[H]`):
1. **Exact Stationary Uniformity `[P]`:** Because $\gcd(2, p) = \gcd(3, p) = 1$, uniform measure on $\mathbb{F}_p$ is the exact stationary distribution of the mod-$p$ Syracuse Markov chain, and $v_2(3x+1)$ is asymptotically independent of $x \bmod p$ by CRT.
2. **Universal Negative-Cycle Obstruction `[P]`:** Any coset subset $S \subset \mathbb{F}_p^\times$ containing $-1$ has $\mu^* = 1$; even when $-1 \notin S$, any $S$ containing $\{-5, -7\} \pmod p$ (such as $C_4(421)$) has $\mu^* \le 3/2 < \log_2 3$.
3. **Zero Long-Range Higher-Reciprocity Memory `[C]`+`[H]`:** Real Collatz trajectories (`500,000` transitions, `max |z| = 2.46`), real $3x \pm d$ cycles (`5,943` transitions, `max |z| = 2.58`), and prime-to-prime transitions (`15,284` pairs, Kummer $\chi^2 \le 3.68$, Hecke $|z| \le 1.41$) all obey exact finite-step Haar/Jacobi-sum statistics with zero anomalous drift beyond lag-1 algebraic identities. Ruling out **generic** unrestricted $3x+1$ cycles or divergent orbits therefore cannot succeed through odd-prime higher-reciprocity constraints alone; it requires genuine Archimedean/$2$-adic coupling.

---

## Reproducibility Ledger

All four C11 programs (`p1_automata.c`, `p2_jacobi.c`, `p3_kummer_reciprocity.c`, `p4_cycles_audit.c`) compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors), and every binary plus the pure-stdlib arbitrary-precision Python certifier (`p1_certify.py`) passes individually under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (`exit 0`, total wall time `~8.4s`).
