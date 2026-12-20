# Wave 221-Neon: Scouting Audit of OpenAI Math Dec 14–19, 2026 Releases (Family 385 Spectral Heights / Arithmetic Tensor Geometry, `Test 568`, & Family 386 BSD / $\Sha$ / RH / Strassen Tensor Geometry, `Test 569`) Against `3x + 1`

> **Candidate Dossier `#237`** · **Fast-Kill / Transfer Audit Markdown (`0` LOC Lean)** · Both parts independently replayed (`1.60 s` and `0.91 s`, `0` errors) and hygiene-verified. External December 2026 preprints are treated strictly as unrefereed black-box hypotheses (`[R-ext]`), not verified here.
>
> - **Part I (`Wave 221-Neon-A`, `Test 568` — Dec 14 Family 385: *Absolute Spectral Height Inequalities on $\mathbb{P}^1$, Simultaneous Adelic Comparison, Beal, & Erdős–Mollin–Walsh*):**
>   - **Hard kills on cycles & $|2^S - 3^K|$ (`[R]`):** Cover $D$ yields an effective radical bound $\log(P_1(|D|) P_2(|D|)^{1/2}) > 0.132018 H - 1.3078$ (and $|2^S - 3^K|$ is never $3$-full for $K,S \ge 3$), but on size it is **$10^{78,886}\times$ weaker than Baker/BLS** at $q_{13} = (190537, 301994)$ (`39,867` vs `301,922` bits), 100% sign-symmetric / offset-blind (passing all `3x-1` and `3x+5` control cycles by `+1.5` to `+20.6` bits), fails on 1-circuit $2^{S-K} x_0 + 1 = 3^K y_0$ (`0.166591 < 1/6`), and `emw` Thm 4.1 fails by $7.00\times$. Simple primes ($m = 1$) contribute $d_v = 0$ identically in $A_{\mathrm{inf}}$ first-order lifts $\partial t$, blocking generic Collatz orbits.
>   - **Genuine concrete transfer (`[P]` from `[R-ext]` + `[C]`):** Replaces the unusable $\operatorname{tow}_6(43\cdot 10^{15})$ `abc` constant in `Wave 216-Astra-B` §7 with explicit, directly searchable height bounds on perfect-power / $r$-full Collatz transitions `3x \pm 1 = 2^a y`: Cover $X$ gives $M < 2^{59.97}$ ($< 2^{35.16}$ if $3 \mid x$) for $4$-full $\to$ $4$-full with $a \ge 3$ ($< 2^{51.30}$ for $a \in \{1,2\}, 3 \mid x$), and an exact exhaustive scan of all `64,980` odd $4$-full integers `< 2^{60}` proves `(1, 2, 1)` is the **unique** $4$-full $\to$ $3$-full (or $4$-full) edge for `3x+1` (and `(1, 1, 1)` for `3x-1`); Cover $X$ also bounds mixed $(4\text{-full}, 3\text{-full})$ (`a \ge 3`) by $M < 2^{85.74}$ ($< 2^{50.27}$ if $3 \mid x$) and multi-step $4$-full orbit gaps by $\log(2^A y) \le 50.96 \log Q + O(1)$, while `emw` Thm 4.1 bounds powerful $\to$ square-of-powerful (`N < 2^{64.43}` for `y = t^6, k \ge 2`).
> - **Part II (`Wave 221-Neon-B`, `Test 569` — Dec 19 Family 386: *BSD Rank, $\Sha$ Finiteness, RH for $\operatorname{Sym}^m E$, char-$p$ Tate* & Nov 24–Dec 19 Tensor-Geometry Stack):**
>   - **Hard kill on Family 386 (`[R]`):** Zero direct leverage on `3x + 1`. BSD, $\Sha$, and RH are universal theorems valid for every $E/\mathbb{Q}$ and never forbid Collatz–Frey curves; primitive $E_{K,S}$ erases $d$ and the parity word (`3x+5` cycles `19, 23` share identical $E_{3,5}$, `187, 347` share identical $E_{17,27}$); `Tate`/`Sha` require an abelian group law generating $n$ forbidden multiples $\{0, \xi, \dots, (n-1)\xi\}$, which Collatz cycles lack; and the Mellin equation $(2^{z+1}-1)M(z) = \mathbb{E}[(3R+1)^z]$ has no Euler product or reflection symmetry.
>   - **Hard kill on Family 379 Strassen / Euclidean Tensor Geometry (`[P][C][R]`):** Exact 3-site Collatz parity-word/output tensor spectral price on a unit equilateral triangle equals $H(T_{q,d}^{(n)}) = \log_2|I_n| + \frac{1}{2} H_{2/3}(Y)$ (beating bipartite cut ranks by $+0.0259\,n$ bits at $n = 14$), but local-linear-map invariance forces $H(T_{3,+1}^{(n)}) = H(T_{3,-1}^{(n)})$ **identically** (`|diff| = 0.00e+00`) on symmetric boxes (`n = 6, 8, 10, 12`), failing the sign-symmetry control gauntlet immediately.

---

## Part I (`Wave 221-Neon-A`, `Test 568`): Dec 14 Family 385 — Absolute Spectral Height Inequalities & Simultaneous Adelic Comparison vs. `3x + 1`

# Transfer Audit: OpenAI Math Family 385 (December 14, 2026) and the Collatz Conjecture (`3x + 1`)

> **Epistemic Tagging:** `[R-ext]` denotes an unrefereed external preprint statement treated strictly as a candidate black-box theorem (no proof refereeing claimed); `[P]` denotes a mathematical derivation conditional on explicitly cited `[R-ext]` inputs (or classical theorems where stated); `[C]` denotes an exact finite computation reproduced with `0` errors under `240 MB` virtual-memory and `12 s` caps; `[R]` denotes a killed transfer hypothesis or structural obstruction; `[H]` denotes an open problem or proposed next step.

---

## Executive Summary

OpenAI Math's December 14, 2026 **Family 385** release consists of four interdependent preprints (`[R-ext]`):
1. *Simultaneous adelic comparison and arithmetic tensor geometry* (`adelic`),
2. *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (`emw`),
3. *Absolute spectral height inequalities on the projective line* (`spectral`),
4. *Beal's conjecture and primes of order three* (`beal`).

**Bottom-line verdict for `3x + 1`:**
- **Collatz Cycles (`Test 1`) — HARD KILL `[R]`:** Family 385 provides **zero** leverage on excluding nontrivial Collatz cycles (`3x + 1`). Applying `beal`'s degree-6 dihedral cover $D$ to $D_{\mathrm{cyc}} = |2^S - 3^K|$ yields a genuinely new effective lower bound on the simple-and-square prime part $P_1(|D_{\mathrm{cyc}}|) P_2(|D_{\mathrm{cyc}}|)^{1/2} \gg 2^{0.1320 S}$ (`[P]` from `[R-ext]`), and `beal` Corollary 7.3 implies $|2^S - 3^K|$ is never $3$-full for $K, S \ge 3$. However, this bound is **exponentially weaker** than Baker / Bondareva–Luchin–Salikhov ($\log_2 |D_{\mathrm{cyc}}| \ge S - 4.116201 \log_2 K - O(1)$): at the convergent $q_{13} = (190537, 301994)$, Cover $D$ loses by **`262,055` bits ($10^{78,886}\times$ weaker)**. On the single-circuit equation $2^{S-K} x_0 + 1 = 3^K y_0$, even ignoring all simple primes of $x_0, y_0$, Cover $D$'s asymptotic rate is $0.166591 < 1/6$ (fails outright). On general cycles $2^S x_0 = 3^K x_0 + Q(a)$, $x_0$ cancels to $2^S - 3^K = Q/x_0$, and every inequality in Family 385 is **100% sign-symmetric (`3x - 1`) and offset-blind (`3x + 5`)**, failing the control-cycle gauntlet on `-5`, `-17`, `19`, `23`, `187`, `347` by wide margins.
- **Collatz Orbit Perfect Powers & $r$-Full Transitions (`Test 2`) — GENUINE, CONCRETE BREAKTHROUGH TRANSFER `[P]` (from `[R-ext]`):** Family 385's Cover $X$, Cover $D$, and `emw` Theorem 4.1 **replace the unusable $\operatorname{tow}_6(43 \cdot 10^{15})$ `abc` constant** in prior perfect-power orbit studies with **explicit, tiny, directly searchable height bounds**:
  1. For single-step odd Collatz transitions $3x \pm 1 = 2^a y$ with $x, y$ odd $4$-full and $a \ge 3$, Cover $X$ gives $M = \max(2^a y, 3x) < 2^{35.16}$ (if $3 \mid x$, verbatim lemmas) and $M < 2^{59.97}$ (if $3 \nmid x$; $< 2^{58.85}$ for $M \ge 1000$). Combined with our **exact exhaustive scan of all `64,980` odd $4$-full integers $x < 2^{60}$** (`1.60 s`, `[C]`), **`1 -> 1` is the unique $4$-full $\to$ $4$-full step with $a \ge 3$** (for both $3x + 1$ and $3x - 1$) — and `a \in \{1, 2\}, 3 \mid x` is simultaneously closed ($M < 2^{51.30}$).
  2. For mixed-exponent transitions $3 u^p \pm 1 = 2^a v^q$ with $p, q \ge 3$, $(p, q) \ne (3, 3)$, Cover $X$ bounds **every** $(4\text{-full}, 3\text{-full})$ and $(3\text{-full}, 4\text{-full})$ edge with $a \ge 3$ to $M < 2^{85.74}$ ($3 \nmid x$) and $M < 2^{50.27}$ ($3 \mid x$), while Cover $D$ beats $1/6$ directly for all $(q\text{-full}, 3\text{-full})$ with $q \ge 5$ ($0.168961 > 1/6$). Combined with Bennett (2001) for $p = q = 3$, this puts a **complete classification of all single-step perfect-power edges $3 u^p + 1 = 2^a v^q$ ($p, q \ge 3$)** within reach of a small finite search (only the $a \in \{1, 2\}, 3 \nmid x$ local constant at $p = 3$ remains to pin down).
  3. For $3x + 1 = 2^a y$ with **$x$ merely powerful** (including any square $u^2$) and **$y = w^2$ a square of a powerful integer** (including all even powers $w^{2r}, r \ge 2$), $3x + 1 \equiv 1 \pmod 3$ forces $a = 2k$ even, so $N = 2^k w$ satisfies $N^2 - 1 = 3x$ with $P(N) \le 2$ and $P(N^2 - 1) \le 3$; **`emw` Theorem 4.1 immediately gives an explicit uniform bound** $N < 2^{142.63}$ ($k = 1$), $N < 2^{130.45}$ ($k \ge 2$), and $N < 2^{64.43}$ when $w = t^3, k \ge 2$ (`y = t^6`).
  4. For **multi-step** transitions $2^A y = 3^r x + Q$ between $4$-full odd integers along any Collatz orbit or cycle, Cover $X$ gives an explicit non-tower linear-in-$\log Q$ bound $\log(2^A y) \le 50.96 \log Q + O(1)$, replacing the $\operatorname{tow}_6$ constant for $P_{4\text{-full}}(n) \ll n / \log n$ and bounding all-$4$-full cycles explicitly.
- **Architectural / Technique Transfer (`Test 3`) — STRUCTURAL WALL `[R]`:** Neither *Simultaneous adelic comparison* (`adelic` Theorem 1.3) nor *Absolute spectral height inequalities* (`spectral` Theorems 1.1, 2.1, 3.3) transfers to the Collatz affine semigroup $\langle x/2, (3x+1)/2 \rangle$ or Bernstein's $2$-adic conjugacy $\Phi$. The entire new power of Family 385 lives in Fontaine's $A_{\mathrm{inf}}$ first-order lift $\partial t = \theta((\tilde t - \langle t \rangle)/\xi)$, which acts as a $p$-adic derivative: at unramified places $t_v = p^m u$, it detects excess multiplicity $d_v = (m - 1)\log p$ and is **identically zero on simple primes ($m = 1$)**. Generic Collatz orbits and carries $Q(a)$ are dominated by simple primes at $p \ge 5$, and $\Phi(x) \in \mathbb{Z}_2$ is transcendental for non-periodic orbits (breaking the algebraic product formula on which `adelic` Theorem 1.3 depends).

---

## 1. Exact Extraction of Family 385 Main Theorems (`[R-ext]`)

All results in this section are quoted from the December 14, 2026 LaTeX sources of Family 385 and tagged `[R-ext]` (unrefereed external preprints).

### 1.1 Simultaneous Adelic Comparison (`adelic`, Theorem 1.3)
Let $T; \mathbf{x}$ be a nonzero placed tensor with algebraic integer entries in a number field $K$ and legs placed in $\mathbb{R}^2$. Define the archimedean logarithmic Frobenius height
$$h_\infty(T) = \frac{1}{[K:\mathbb{Q}]} \sum_{\sigma: K \hookrightarrow \mathbb{C}} \log \|\sigma T\|_{\mathrm{F}}.$$
**Theorem 1.3 (`[R-ext]`):** There exists a single geometric tensor functional $H$ over $\overline{\mathbb{Q}}$ (trivial valuation, degree-1 homogeneous under positive dilation of placements, obeying product additivity, integral-map monotonicity, and $\operatorname{soft}_{W(S)}$ on direct sums) and, for each prime $p$, a Borel probability law on pairs $(v, P_1)$ consisting of a place $v \mid p$ of $\overline{\mathbb{Q}}$ (inducing weights $n_w = [K_w : \mathbb{Q}_p]/[K:\mathbb{Q}]$ on every $K$) and a local tensor functional $P_1$ at $v$ of scale $1$, such that with $P_\lambda(T; \mathbf{x}) := \lambda P_1(T; \mathbf{x}/\lambda)$, for **every** nonzero integral placed tensor $T$ and **every** $\lambda > 0$:
$$P_\lambda(T) \le H(T) \quad (\text{pointwise on support}), \qquad \sum_p \mathbb{E}_{\lambda,p}\!\left[H(T) - P_\lambda(T)\right] \le \lambda h_\infty(T).$$
Passing to limits of finite rings yields the **Product Formula for Windows** (`emw`, Theorem 6.6 `[R-ext]`): $\sum_{v \in \mathcal{V}} n_v (C(T) - \mathbb{E}_v W_v(T)) \le \sum_{v \mid \infty} n_v (C(T'_v) - C(T) + F_v)$.

### 1.2 Absolute Spectral Height Inequalities on $\mathbb{P}^1$ (`spectral`, Theorems 1.1, 2.1, 3.3)
For $E/\mathbb{Q}$ finite Galois, $v \mid p$, $\nu_v = -\log |\cdot|_v$ ($\nu_v(p) = \log p$), $n_v = [E_v : \mathbb{Q}_p]/[E:\mathbb{Q}]$, and integral $t \in E_v$, let $\langle t \rangle \in A_{\mathrm{inf}} = W(\mathcal{O}_{\mathbb{C}_p^\flat})$ be a Teichmüller lift, $\xi = p - \langle p \rangle$, $\theta: A_{\mathrm{inf}} \to \mathcal{O}_{\mathbb{C}_p}$, and $\tilde t \in A_{\mathrm{inf}}[1/p]/(\xi^2)$ the unique algebraic lift over $\mathbb{Q}_p$. Define the first-order lift coefficient
$$\partial t = \theta\!\left(\frac{\tilde t - \langle t \rangle}{\xi}\right), \qquad c_v = |\nu_v(x)|, \qquad d_v = \min\{c_v, \nu_v(\partial t_v)\}.$$
- **Theorem 1.1 (`[R-ext]`, Two layers at coordinate lines):** For $x \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$ and $b_T(c, d) = d - \frac{(\sqrt{T d_+} - \sqrt{2c - d})_+^2}{T - 1}$,
  $$\sum_v n_v b_2(c_v, d_v) < 2 h_2(x) - 0.8588, \qquad \sum_v n_v b_3(c_v, d_v) < 2 h_2(x) - 1.3753 \;\; (\text{totally real } x).$$
  At an unramified place $t_v = p^m u$ ($m > 0$), $d_v = (m-1)\log p$ if $p \nmid m$ and $m\log p$ if $p \mid m$; hence **$m = 1 \implies d_v = 0 \implies b_T(c_v, 0) = 0$ identically**. At a ramified place ($t_v^2 = p$), $d_v = -(\log p)/2 < 0$.
- **Theorem 2.1 & Theorem 3.3 (`[R-ext]`, General & unrestricted nonrational spectral inequality):** Let $L \in \mathrm{SL}_2(\mathbb{R})$, rational flag bases $(\alpha_v, \beta_v) \in \mathrm{GL}_2(\mathbb{Z})$ with finitely supported weights $w_v \ge 0$, compactly supported integer order profile $a(u)$ on $(0, \infty)$, and marks $P(u) \in \mathbb{P}^1(E)$ (all nonrational in Theorem 3.3). With $dR(u) = du/u^2$, $B(a) = \int a(u)\,du/u$, local pivot gains $G_v = D_v^0 - \frac{1}{2} C_p^0(a)$, and explicit quadratic archimedean forms $C_P(a), D_P(a)$,
  $$\sum_v n_v \Bigl(G_v - w_v \max\{h_L(\alpha_v), -B(a)/2\}\Bigr) \le \int a(u) h_L(P(u))\,dR(u) + \frac{C_P(a) + D_P(a)}{2}.$$
  Crucially, there is **no error term depending on $[E:\mathbb{Q}]$ or $\log|\operatorname{disc} E|$**: local differents cancel the global discriminant via negative ramified contributions to $\partial t_v$.

### 1.3 Powerful Progressions (`emw`, Theorems 1.1, 1.2, 4.1, Cor. 4.x)
Let $P(m) = \prod_{p \parallel m} p$ be the product of simple prime factors ($v_p(m) = 1$), and
$$W_*(j) = j \cdot \Bigl(\prod_{p^3 \mid j} p\Bigr)^{3.09} \cdot \Bigl(\prod_{p^m \parallel j,\, m \ge 4} p^{m-3}\Bigr)^{1.801}.$$
For $b \in \{\sqrt{3},\, b_* = 1 + \sqrt{5/8}\}$, set $Y = 2 - 2/b$, $R = 8b/3 - 1/b$, $A = Y - R/6$, $A_0 = A|_{b=\sqrt{3}}$ (`[C]`: $Y_{\sqrt{3}} = 0.845299, R_{\sqrt{3}} = 4.041452, A_0 = 0.171724$; $Y_* = 0.883037, R_* = 4.216370, A_* = 0.180309$).
- **Theorem 4.1 (`[R-ext]`, Progressions):** For all coprime integers $N > D > 0$,
  $$A \log N + A_0 \log \frac{W_*(N)}{N} < C_2(N, D) + Y \log P(N) + \frac{R}{2} \log P(N^2 - D^2) + \frac{5R}{6} \log D,$$
  with explicit constants $C_2(N, D) \in [12.823642, 16.35881]$.
- **Theorems 1.1 & 1.2 (`[R-ext]`):** No three consecutive positive integers are powerful ($d \ge 3$); any powerful 3-AP $n - d, n, n + d$ satisfies $d > n^\beta / 52$ with $\beta = 1 - 3/\sqrt{10} \approx 0.0513167$; for every $N \ge 2$, $P(N) P(N^2 - 1) > N^\chi / 2345$ with $\chi = 5/3 - \sqrt{5/2} \approx 0.0855278$.

### 1.4 Two Covers for Primitive Sums $A = B + C$ (`beal`, Theorems 1.1, 1.2, 8.1, 9.1 & Master Inequality)
For a primitive integer sum $A = B + C$, $M = \max(|A|,|B|,|C|)$, $H = \log M$, $(a, b, c) = (|A|, |B|, |C|)/M$, `beal` pulls back $-B/C$ along two covers of $\mathbb{P}^1$ with six rational flags at $U^6 = 1$:
- **Cover $D$** (degree $6$, $r^2 = -B/C$, $U^3 = (1+r)/(1-r)$, requiring $|A| \le \min(|B|, |C|)$): profile $a_D = 2\cdot \mathbf{1}_{[1,2)} + \mathbf{1}_{[2,5)}$, $R = 13/10$, $\Phi_D < f_D = -0.256040$, $R_D(a,b,c) = \frac{1}{2}\log Z_{2(b+c)}(a^{2/3}) < 0.313$ ($< 0.232$ for $a \le 2^{-13}$).
- **Cover $X$** (degree $12$, $t^4 = -B/C$, $U^3 = i(1+t)/(1-t)$, valid for any primitive sum): profile $a_X = 2\cdot \mathbf{1}_{[1,4)}$, $R = 3/2$, $\Phi_X < f_X = -0.31891$, $R_X^*(a,b,c) < 0.368$ (and $R_X^*(1, 1, 0) = \frac{1}{2}\log 2 = 0.346574$).

**Master inequality (`beal` eq. (4.10), `[R-ext]`):**
$$\sum_p \sum_{v \mid p} n_v \gamma_v \log p < \frac{H}{3m} + \mathcal{R}(a, b, c) + \frac{1}{4}\log 3 + f + \sum_p \sum_{v \mid p} n_v \lambda_v \log p,$$
with $(m, \mathcal{R}, f) = (2, R_D, f_D)$ on $D$ and $(4, R_X^*, f_X)$ on $X$. Verified rates at $p > 3$ (`[C]`):
- Cover $D$: $G_0(3) = 0.09989, G_0(4) = 0.12199, T_0/2 = 0.146745$; $G_1(3) = 0.04202, G_1(4) = 0.05112, T_1/2 = 0.0537725$. Note $G_0(4) + G_1(4) = 0.17311 > 1/6$ and $T_0/2 + T_1/2 = 0.2005175 > 1/6$.
- Cover $X$: $G(3) = 0.10009, G(4) = 0.10729, T_X = 0.1162675 > 1/12$; unmeasured term of order $m$ at $p > 3$ has loss $\le \max(0, 4-m)/8$.
- **Corollary 7.3 (`[R-ext]`):** In every primitive sum of $3$-full integers, at least two terms have a prime $p \ge 5$ of order exactly $3$; no primitive sum of three $4$-full integers exists.
- **Theorem 1.1 (Beal), Theorem 8.1 (Repunits $n \ge 12$), Theorem 9.1 (Signed Rational Catalan $\epsilon x^i + \delta y^j = 1 \implies 9 - 8 = 1$).**

---

## 2. Test 1 — Collatz Cycle Equations & Control-Cycle Gauntlet (`[R]`)

### 2.1 Denominator Equation $D_{\mathrm{cyc}} = 2^S - 3^K$ (Cover $D$)
Take $A = 2^S - 3^K$, $B = 2^S$, $C = -3^K$ with $K, S \ge 4$ and $|A| \le \min(2^S, 3^K)$. Neither $B$ nor $C$ has any prime divisor $p \ge 5$. Applying `beal` Lemma `Dtwo` ($-\lambda_2 \ge 0.3065$), Lemma `Dthree` ($\lambda_3 \le 7/78$), and Lemma `F4off` for $p \mid A$ of order $m \in \{1, 2\}$ (where $U$ or $1/U$ has valuation $m/3$, tame bound $v_p(\partial U) \ge m/3 - 1$, giving $\ell = 1 - m/3$ and loss $\le \frac{5}{13}(1 - m/3)\log p$, i.e. $\frac{10}{39}\log p$ at $m=1$ and $\frac{5}{39}\log p$ at $m=2$, and $0$ at $m \ge 3$) yields (`[P]` from `[R-ext]`):
$$\left(\frac{T_0 + T_1}{2} - \frac{1}{6}\right) H < \frac{10}{39}\log P_1(|D_{\mathrm{cyc}}|) + \frac{5}{39}\log P_2(|D_{\mathrm{cyc}}|) + 0.3353,$$
where $H = \max(S\log 2, K\log 3)$ and $\frac{T_0 + T_1}{2} - \frac{1}{6} = 0.03385083$. Dividing by $10/39$ gives
$$\log\!\Bigl(P_1(|2^S - 3^K|) \cdot P_2(|2^S - 3^K|)^{1/2}\Bigr) > 0.132018\, H - 1.3078.$$
Separately, `beal` Corollary 7.3 (`[R-ext]`) immediately implies that **$|2^S - 3^K|$ is never $3$-full for any $K, S \ge 3$** (since $2^S$ and $3^K$ have no primes $p \ge 5$, violating the requirement that at least two terms carry a prime $p \ge 5$ of order $3$). The identical conclusion holds for $3^K - 2^K$ ($K \ge 3$).

**Why this fails completely for Collatz cycles (`[R]`, `[C]`):**
1. **Exponentially weaker than Baker / Bondareva–Luchin–Salikhov ($\nu = 4.116201$):**

| Convergent | $K$ | $S$ | Baker/BLS LB on $\log_2|D|$ | Cover-$D$ LB (bits) | Deficit (bits) | Deficit factor |
|:---|---:|---:|---:|---:|---:|---:|
| $q_5$ | 12 | 19 | 4.24 | 0.62 | 3.62 | $10^{1.1}$ |
| $q_7$ | 41 | 65 | 42.95 | 6.69 | 36.25 | $10^{10.9}$ |
| $q_9$ | 306 | 485 | 451.01 | 62.14 | 388.87 | $10^{117.1}$ |
| $q_{11}$ | 79,335 | 125,743 | 125,676.01 | 16,598.48 | 109,077.52 | $10^{32,835.6}$ |
| $q_{13}$ | 190,537 | 301,994 | 301,921.80 | 39,866.83 | 262,054.97 | $10^{78,886.4}$ |

2. **Fails the `3x - 1` and `3x + 5` control-cycle gauntlet:** Because Cover $D$ depends only on $(2^S, -3^K, 2^S - 3^K)$, it is **100% blind to both sign (`3x - 1`) and offset (`3x + b`)**. Every real control cycle satisfies it with huge positive margin (`[C]`):

| Control Cycle | $(K, S)$ | $\log_2 |D|$ | $\log_2(P_1 P_2^{1/2})$ | Cover-$D$ LB (bits) | Margin (bits) |
|:---|---:|---:|---:|---:|---:|
| `3x - 1` (`-5`) | $(2, 3)$ | 0.000 | 0.000 | $-1.468$ | $+1.468$ |
| `3x - 1` (`-17`) | $(7, 11)$ | 7.119 | 7.119 | $-0.422$ | $+7.541$ |
| `3x + 5` (`19, 23`) | $(3, 5)$ | 2.322 | 2.322 | $-1.227$ | $+3.549$ |
| `3x + 5` (`187, 347`) | $(17, 27)$ | 22.276 | 22.276 | $+1.678$ | $+20.598$ |
| `3x + 11` (`13`) | $(8, 13)$ | 10.672 | 10.672 | $-0.170$ | $+10.842$ |
| `3x + 13` (`131`) | $(15, 24)$ | 21.212 | 21.212 | $+1.282$ | $+19.930$ |

3. **`emw` Theorem 4.1 on $N = 2^S, D = 3^K$ fails by $7.00\times$ (`[C]`):** The LHS coefficient on $H$ is $A_0(1 + 1.801) = 0.4810$, whereas the RHS $\frac{5R}{6}\log D$ term has coefficient $3.3679$.

### 2.2 Single-Circuit & General Cycle Equations (`[R]`)
- **Single-circuit equation** $(2^S - 3^K) x_0 = 3^K - 2^K \iff 2^{S-K} x_0 + 1 = 3^K y_0$ ($y_0 = (x_0 + 1)/2^K$): Even in the impossible best case where $x_0, y_0$ contribute zero simple-prime loss and $y_0 = 1$, we have $(S - K)\log 2 / (S \log 2) \approx (\log_2 3 - 1)/\log_2 3 \approx 0.36907$. Putting $3^K y_0$ in $B$ and $2^{S-K} x_0$ in $C$ yields asymptotic rate $0.146745 + 0.0537725 \times 0.36907 = \mathbf{0.166591 < 1/6 = 0.166667}$ (and the opposite assignment yields $0.107932 < 1/6$). For genuine $x_0 > 1$, uncontrolled simple prime factors of $x_0$ and $y_0$ add positive losses on top — reproducing the exact `rad(x_0 Q)` wall of naive `abc`.
- **General $m$-circuit / arbitrary cycle** $2^S x_0 = 3^K x_0 + Q(a)$: Since $x_0 \mid Q(a)$ identically, this 3-term sum is non-primitive unless $x_0 = 1$; removing $\gcd = x_0$ collapses it back to $2^S - 3^K = Q(a)/x_0$ (§2.1). Expanding $Q(a)$ into $m$ circuits gives a $(2m)$-term equation outside the $\mathbb{P}^1$ 3-point framework.

---

## 3. Test 2 — Collatz Orbit Perfect Powers & $r$-Full Transitions (`[P]` from `[R-ext]`, `[C]`)

Prior results on mixed-exponent perfect powers and powerful integers along Collatz orbits (`3 u^p + 1 = 2^a v^q`, $p \ne q$, and multi-step bounds on $P_{\ge k}$) relied on classical or number-field `abc` — whose explicit December 11, 2026 threshold is $\operatorname{tow}_6(43 \cdot 10^{15})$, completely unusable for finite classification. **Family 385 replaces this tower with explicit, small, directly searchable bounds.**

Note: `beal` Theorem 1.1 (`x^i + y^j = z^k`) and Theorem 9.1 (Signed Rational Catalan) do **not** apply directly to $3 u^p + 1 = 2^a v^q$ because the lone factor $3$ prevents $3 u^p$ from being a perfect power when $3 \nmid u$. However, the underlying **Cover $X$** and **Cover $D$** master inequalities (`beal` eq. (4.10)) absorb any single fixed prime of low order into an $O(1)$ constant!

### 3.1 Single-Step $4$-Full and $(4\text{-full}, 3\text{-full})$ Collatz Edges: $3x \pm 1 = 2^a y$
Apply Cover $X$ to the primitive sum $A = 2^a y$, $B = 3x$, $C = \mp 1$ ($M = \max(2^a y, 3x)$, $H = \log M$).
- At every prime $p \ge 5$: $C = \mp 1$ has no divisors; if $x$ is $4$-full then `lem:F4good` gives **zero loss** on $B$; if $y$ is $k$-full ($k \in \{3, 4\}$) then $A$ is measured at rate $G(k) > 1/12$ with **zero loss**.
- At $p = 2$ ($a \ge 3$): `lem:Xtwo` applies **verbatim**, giving $\lambda_2 \le 3 G(4) - 1/6$.
- At $p = 3$: if $3 \mid x$ (so $v_3(3x) \ge 5$), `lem:Xthree` applies **verbatim**, giving $\lambda_3 \le 5/36$. If $3 \nmid x$ ($v_3(B) = 1$), the proof of `lem:Xthree` with $T^4 = -B/C$ gives $v_3(T) = 1/4$, tame bound $v_3(\partial T) \ge -3/4$, division by $3 U^2$ gives $v_3(\partial U) \ge -7/4$, `eq:F4chart` recovers $1/2$ to $v_3(\partial s) \ge -5/4$ ($\ell = 5/4$), and `lem:F4off` gives $\lambda_3 \le -\mathcal{O}_{X,3}(5/4) = \frac{5(5/4)}{18} + \frac{2(5/4)-1}{9} = \frac{37}{72}$.
- For $a \in \{1, 2\}$ and $3 \mid x$, measuring $A = -3x$, $B = 2^a y$, $C = \pm 1$ on Cover $X$ uses `lem:Xthree` verbatim and the `lem:Xtwo` proof ($v_2(T) = a/4 \implies \ell = 2 - a/4 \implies \lambda_2 \le \frac{13}{24}$ at $a=1$, $\frac{5}{12}$ at $a=2$).

This produces the following **explicit finite upper bounds** (`[P]` from `[R-ext]`, verified `[C]`):

| Regime for $3x \pm 1 = 2^a y$ (odd $x, y$) | Cover & Local Lemmas | Upper Bound on $H$ | Upper Bound on $M = \max(2^a y, 3x)$ |
|:---|:---|---:|---:|
| $x, y$ both $4$-full, $a \ge 3$, $3 \mid x$ | Cover $X$ (verbatim `Xtwo`, `Xthree`) | $H < 24.37$ | **$M < 2^{35.16}$** |
| $x, y$ both $4$-full, $a \ge 3$, $3 \nmid x$ | Cover $X$ (global $R_X^* < 0.368$) | $H < 41.57$ | **$M < 2^{59.97}$** |
| $x, y$ both $4$-full, $a \ge 3$, $3 \nmid x$ | Cover $X$ ($M \ge 1000$, $R_X^* < 0.350$) | $H < 40.79$ | **$M < 2^{58.85}$** |
| $x$ $4$-full, $y$ $3$-full, $a \ge 3$, $3 \mid x$ | Cover $X$ (verbatim `Xtwo`, `Xthree`) | $H < 34.85$ | **$M < 2^{50.27}$** |
| $x$ $4$-full, $y$ $3$-full, $a \ge 3$, $3 \nmid x$ | Cover $X$ ($\lambda_3 \le 37/72$) | $H < 59.43$ | **$M < 2^{85.74}$** |
| $x, y$ both $4$-full, $a \ge 3$, any $x$ | Cover $D$ (100% verbatim `Dtwo`, `Dthree`) | $H < 70.20$ | **$M < 2^{101.27}$** |
| $x, y$ both $4$-full, $a \in \{1, 2\}$, $3 \mid x$ | Cover $X$ ($\lambda_2 \le 13/24$, verbatim `Xthree`) | $H < 35.56$ | **$M < 2^{51.30}$** |
| $x, y$ both $4$-full, $a \in \{1, 2\}$, $3 \mid x$ | Cover $D$ (100% verbatim `Dtwo`, `Dthree`) | $H < 55.57$ | **$M < 2^{80.18}$** |

In addition, on Cover $D$ for $(q\text{-full}, 3\text{-full})$ with $q \ge 5$, the incremental rate $r_0(q) + G_1(3)$ exceeds $1/6$ directly (`[C]`: $q=5 \implies 0.168961 > 1/6$; $q=6 \implies 0.172262$; $q=7 \implies 0.174619$).

**Exhaustive Exact Census Below $2^{60}$ (`[C]`):** Enumerating every odd $4$-full integer $x = b_4^4 b_5^5 b_6^6 b_7^7 < 2^{60}$ yields exactly **`64,980`** candidates. Testing both $(3x + 1)/2^{v_2(3x+1)}$ and $(3x - 1)/2^{v_2(3x-1)}$ for $4$-fullness and $3$-fullness (exact trial division by odd primes $\le 1600$ followed by exact integer $k$-th root tests for $k \in \{3, 4, 5\}$, exact since $1600^6 > 3 \cdot 2^{60}$) completes in **`1.60 s`** with **`0` errors**:
- `3x + 1 = 2^a y` ($x < 2^{60}$ odd $4$-full, $y$ odd $3$-full or $4$-full): **unique hit `(1, 2, 1)`** (`1 -> 1`).
- `3x - 1 = 2^a y` ($x < 2^{60}$ odd $4$-full, $y$ odd $3$-full or $4$-full): **unique hit `(1, 1, 1)`** (`1 -> 1`).

**Immediate Conditional Theorem (`[P]` from `[R-ext]` + `[C]`):** Assuming `spectral` Theorem 3.3, **`1 -> 1` is the unique odd $4$-full $\to$ $4$-full Collatz transition $3x \pm 1 = 2^a y$ with $a \ge 3$ (or with $a \in \{1, 2\}$ and $3 \mid x$)**. Only the single subcase $a \in \{1, 2\}, 3 \nmid x$ remains to be bounded via a short local calculation at $p = 3$ ($v_3(A) = 1$ on $X$, or $v_3(B) = 1$ on $D$) and a ~2-million-entry C scan of $F_4$.

### 3.2 Squares & Powerful Integers via `emw` Theorem 4.1 (`[P]` from `[R-ext]`, `[C]`)
Consider $3x + 1 = 2^a y$ where **$x$ is merely powerful** (e.g., any square $x = u^2$!) and **$y = w^2$ is the square of a powerful integer** (including all even-exponent powers $y = t^{2r}$ with $r \ge 2$, e.g. $4$th, $6$th, $8$th powers).
- Because $3 \nmid y = w^2$, we have $w^2 \equiv 1 \pmod 3$, hence $2^a \equiv 2^a w^2 = 3x + 1 \equiv 1 \pmod 3$, which **forces $a = 2k$ to be even**.
- Set $N = 2^k w$ and $D = 1$. Then $N^2 - 1 = 2^{2k} w^2 - 1 = 3x$.
- Since $x$ is powerful, $P(N^2 - 1) = P(3x) \le 3$; since $w$ is powerful, $P(N) \le 2$ (equal to $1$ if $k \ge 2$).
- Applying **`emw` Theorem 4.1 (`[R-ext]`)** directly gives an **explicit uniform bound over all powerful $x$ and all powerful $w$** (`[C]`):
  - $k = 1$ ($a = 2$, $P(N) \le 2$): **$N < 2^{142.63}$** ($b = b_*$).
  - $k \ge 2$ ($a \ge 4$, $P(N) = 1$): **$N < 2^{130.45}$** ($b = b_*$).
  - Special case $w = t^3$ ($y = t^6$), $k \ge 2$: the $W_*(N)$ boost ($W_*(N) \ge N^{2.03}$) drops the bound to **$N < 2^{64.43}$** ($b = \sqrt{3}$), i.e., $2^a t^6 < 2^{128.87}$.
- Note how this sharpens the Pell family $3 u^2 + 1 = 4 v^2$ (which has infinitely many square-to-square edges $(u, v) = (1, 1), (15, 13), (209, 181), \dots$): **`emw` Theorem 4.1 proves unconditionally (`[R-ext]`) that at most finitely many Pell outputs $v$ (all below $2^{142.63}$) can be powerful** (our census confirms $v$ is squarefree/non-powerful for all steps $1 \le j \le 7$).

### 3.3 Multi-Step $4$-Full Orbit Bounds Without `tow_6` (`[P]` from `[R-ext]`, `[C]`)
For any two consecutive $4$-full odd hits $x, y$ along a Collatz trajectory or cycle, $2^A y = 3^r x + Q$ with $g = \gcd(2^A y, 3^r x) \mid Q$. Applying Cover $X$ to the primitive triple $(2^A y/g, 3^r x/g, Q/g)$: any prime $p \ge 5$ dividing $Q$ can reduce the $p$-adic order of $2^A y/g$ or $3^r x/g$ below $4$, incurring a combined local loss at most $(3 G(4) + \frac{1}{2} + \frac{3}{8}) \log p = 1.19687 \log p \le 1.19687 v_p(Q) \log p$. Dividing by $\Delta = G(4) - 1/12 = 0.023957$ and restoring $\log g \le \log Q$ gives (`[C]`):
$$\log(2^A y) \le 50.96 \log Q + O(1) \le 50.96 \bigl(A \log 2 + r \log(3/2)\bigr) + O(1).$$
Summing over sliding pairs of $4$-full hits yields $\sum_{\text{4-full hits}} \log_2 x_i \le 50.96(S + (\log_2 3 - 1)n) + O(P_4)$ with **explicit polynomial-size constants** instead of $\operatorname{tow}_6(43 \cdot 10^{15})$, immediately giving an explicit non-tower $P_{4\text{-full}}(n) \ll n / \log n$ and an explicit finite bound on all-$4$-full Collatz cycles.

---

## 4. Test 3 — Architectural Transfer Audit: Simultaneous Adelic Comparison & Spectral Heights (`[R]`)

Can *Simultaneous adelic comparison* (`adelic` Theorem 1.3) or *Absolute spectral height inequalities* (`spectral` Theorems 2.1, 3.3) be adapted directly to the Collatz affine semigroup $\langle x/2, (3x+1)/2 \rangle$ or Bernstein's $2$-adic conjugacy $\Phi: \mathbb{Z}_2 \to \mathbb{Z}_2$? **No — three exact mathematical obstructions block direct transfer:**

1. **First-order $A_{\mathrm{inf}}$ differentiation kills simple primes (`[P]`, `[C]`):**
   In `spectral` Theorem 2.1, Layer 0 ($I_1(x) = \min(x/2, c - x/2)$) is just the classical Schmidt/Ridout twisted height (which gives only the trivial product formula on a rational point). All genuinely new Diophantine power comes from Layer $\ge 1$ ($I_2(x) = \min(x, d, 2c - x)$), which uses Fontaine's lift $\partial t = \theta((\tilde t - \langle t \rangle)/\xi)$. At any unramified place $t_v = p^m u$, $d_v = (m-1)\log p$ (for $p \nmid m$). Thus **simple prime factors ($m = 1$) give $d_v = 0 \implies b_2(c, 0) = b_3(c, 0) = 0$ identically** (verified `[C]`). In a Collatz orbit or cycle, the additive carry $Q(a) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{t_j}$ and the iterates $x_i$ are generic integers dominated by simple primes at $p \ge 5$, so the spectral height inequality extracts **zero** signal from them.
2. **Transcendence breaks the global product formula for Bernstein's $\Phi$ (`[R]`):**
   `adelic` Theorem 1.3 requires tensors with **algebraic integer** entries over a number field $K$ so that the product formula $\sum_v n_v \log |\cdot|_v = 0$ links $h_\infty(T)$ to the finite-place losses across **all** primes $p$. For any non-periodic orbit, $\Phi(x) = -\sum_{k=0}^\infty 2^{s_k}/3^{k+1} \in \mathbb{Z}_2$ is transcendental (no archimedean height $h_\infty$ and no $p$-adic valuations for $p \ge 5$). For a periodic orbit, $\Phi(x_0) = x_0 \in \mathbb{Q}$ is rational, collapsing back to Obstruction 1.
3. **Unimodularity / rank-1 collapse on Collatz linear relations (`[R]`):**
   Encoding $2^{a_i} x_{i+1} - 3 x_i = 1$ into an integral matrix or placed tensor produces unimodular $2 \times 2$ blocks ($\det = -1$, zero local rank drop mod every $p$), while a full-cycle determinant matrix has Smith factor $2^S - 3^K$ whose total local loss is identically $\lambda \log |2^S - 3^K|$ (reproducing the trivial bound $|2^S - 3^K| \le 2^S + 3^K$). Any passage to a ramified cover of $\mathbb{P}^1$ restores sign and offset symmetry (`3x - 1`, `3x + 5`).

---

## 5. Recommended Next Moves (`[H]`)

1. **DO NOT invest further effort trying to use Family 385 to rule out Collatz cycles or bound $|2^S - 3^K|$:** Killed decisively by the `262,055`-bit Baker deficit and the `3x - 1` / `3x + 5` control gauntlet.
2. **DO execute one clean, bounded, high-leverage spin-off (`Test 2` completion, 1–2 hours):**
   - Write down the 5-line $p = 3$ local loss bound for $v_3(A) = 1$ on Cover $X$ (and $v_3(B) = 1$ on Cover $D$) to close the remaining $a \in \{1, 2\}, 3 \nmid x$ subcase of **$3x \pm 1 = 2^a y$ ($x, y$ odd $4$-full, and $(4\text{-full}, 3\text{-full})$)**.
   - Combine with a fast C11 exhaustive scan of $F_4(M_{\max})$ (for $M_{\max} \lesssim 2^{80}$, $|F_4| \sim 2 \times 10^6$, taking `< 2 s`) and Bennett (2001) for $p = q = 3$ to obtain a **complete, explicit classification (conditional only on `[R-ext]` `spectral` Theorem 3.3) of ALL single-step Collatz edges $3 u^p + 1 = 2^a v^q$ ($p, q \ge 3$) and ALL $4$-full $\to$ $4$-full Collatz transitions $3x + 1 = 2^a y$** — upgrading the previously non-effective `tow_6` `abc`-conditional perfect-power theorem to a sharp, fully verified finite classification!


---

## Part II (`Wave 221-Neon-B`, `Test 569`): Dec 19 Family 386 (BSD / $\Sha$ / RH / Tate) & Nov 24–Dec 19 Tensor-Geometry Stack vs. `3x + 1`

# Evaluation of OpenAI Math's December 19, 2026 Family 386 (BSD, Tate–Shafarevich, RH for $\mathrm{Sym}^m E$, Tate) and the Nov 24–Dec 19 Tensor-Geometry Architecture for the Collatz Conjecture ($3x+1$)

**Epistemic Tagging:** All OpenAI Math preprints (November 24 – December 19, 2026) are treated strictly as unrefereed external candidate black-box theorems (`[R-ext]`). We do **not** referee their proofs; we evaluate only their **concrete mathematical transferability** to $3x+1$ under the elimination control gauntlet ($3x+1$ vs. $3x-1$, $3x+5$, $5x+1$). Local exact computations are tagged `[C]`, and elementary structural theorems proved here are tagged `[P]`.

---

## Executive Verdict

**Bottom Line:** Family 386 (December 19, 2026: Birch–Swinnerton-Dyer rank conjecture, finiteness of $\Sha$, Riemann Hypothesis for elliptic curves and their symmetric powers, and the positive-characteristic Tate conjecture for divisors) provides **ZERO direct mathematical leverage** on the Collatz conjecture ($3x+1$). Moreover, our explicit moonshot construction applying the underlying November 24–December 11 **Euclidean/Arithmetic Tensor-Geometry** meta-engine to Collatz parity-word and cycle tensors yields an exact closed-form spectral price theorem—which **immediately fails the $3x-1$ / $3x+5$ / $5x+1$ control gauntlet** due to local-linear-map invariance and the absence of an abelian group law on Collatz cycles.

| Target / Mechanism | Source Family (`[R-ext]`) | Direct Collatz Transfer? | Control Gauntlet (`3x-1`, `3x+5`, `5x+1`) | Root Structural Kill |
| :--- | :--- | :---: | :---: | :--- |
| **BSD Rank + $\Sha$ on perfect-power chains** ($3u^2+1=2^a v^2$, $E_{\mathrm{sq},2}$, $3u^3+1=2^a v^3$) | Family 386 (Dec 19) | **No** | Fails / irrelevant | Fixed curves have tiny conductors already solved classically; rank $\neq$ integral points when $r \ge 1$; perfect-power chains do not obstruct general cycles or divergence. |
| **BSD Rank / $\Sha$ / RH on Collatz–Frey curves** $E_{K,S}$ and $E_{\mathrm{Frey}}$ | Family 386 (Dec 19) | **No** | **Killed** (exact degeneracy on real cycles) | BSD, $\Sha$, and RH hold for **every** $E/\mathbb{Q}$ and never forbid a curve from existing; $E_{K,S}$ erases $d$ and the parity word; conductor $N_E \asymp \mathrm{rad}(6q|D|x_0)$ is unbounded. |
| **RH positivity / synthetic intersection mechanism** vs. Mellin $M(z)$ & Syracuse operator | Family 386 (Dec 19) | **No** | **Killed** (identical structure across all $(q,d)$) | Requires an algebraic curve over $\mathbb{Q}$ with $\mathbb{F}_p$-Frobenius correspondences across all primes $p$ and an automorphic functional equation; $M(z)$ has poles at $z=-1+2\pi ik/\log 2$, no Euler product, and no reflection symmetry. |
| **Euclidean asymptotic tensor price $H(T_{q,d}^{(n)})$** on 3-site parity-word/output tensor | Family 379 (Nov 24) | **No** | **Killed** (`0.00e+00` gap on symmetric box; `2.45e-4` at $n=14$) | Exact price collapses to $n + \frac{1}{2} H_{2/3}(Y)$ `[P][C]`; local-linear-map invariance forces exact $3x+1 \leftrightarrow 3x-1$ equality on symmetric domains. |
| **Two-error ($2$-adic + archimedean) rank stability** (Theorem 2.1) & **metric-packing / communication complexity** | Family 382 (Dec 11) & Family 386 (`Sha`, `Tate`) | **No** | **Killed** (real cycles reach `Thm2.1_factor` $= 0.9966$) | `Tate`/`Sha` require an **abelian group** of forbidden elements $\{0,\xi,\dots,(n-1)\xi\}$; `abc`/Beal require fixed-arity low-radical equations; Collatz cycles have no group law and involve $K$-term Horner sums $Q(w)$. |

---

## 1. Architecture Map: The Nov 24 $\to$ Dec 19, 2026 Tensor-Geometry Meta-Engine (`[R-ext]`)

Across four waves of preprints released between November 24 and December 19, 2026, OpenAI Math built a single progressive mathematical engine starting from Strassen's asymptotic spectrum of tensors and culminating in Family 386:

### Stage 1 — Euclidean Geometry in the Asymptotic Spectrum of Tensors (Nov 24, 2026; Family 379)
- **Core Object:** Place tensor indices at points $S$ of a real Hilbert space $K$. Assign logarithmic tensor prices $H(T; x) = W(S)\log_2 F_S(T)$ via compatible Strassen spectral points $F_S$ (monotone under local linear maps/restrictions, multiplicative under $\otimes$, additive under $\oplus$, with $F_S(0)=0, F_S(1)=1$).
- **Key Geometric Theorem (Theorem 1.1 & 1.2):** Over any field, spectral flats of every finite dimension exist, yielding an isometry-invariant price system where a binary wire between $u, v$ costs $\|u-v\|$ and a shared $q$-valued index $\Delta_S(q) = \sum_{j=1}^q \bigotimes_{s\in S} e_j$ costs $W(S)\log_2 q$, where $W(S) = \sqrt{2\pi}\,\mathbb{E}\max_{s\in S}\langle g, s\rangle$ is the normalized mean width of $\operatorname{conv}(S)$ (in $\mathbb{R}^2$, half the perimeter of $\operatorname{conv}(S)$, e.g. $\frac{3}{2}$ for a unit equilateral triangle vs. $1$ per wire).
- **Super-Cut Separation:** On a unit equilateral triangle, $\Delta_{\{x,w,y\}}(d)$ costs $\frac{3}{2}\log_2 d$, whereas the little Coppersmith–Winograd tensor $U$ (which has the **exact same bipartite cut rank $d$** across every cut) is a sum of three wires and costs $\le \log_2(d-1) + \frac{3}{2}\log_2 3$.
- **Proof Engine for Existence:** Part I derives Alexandrov nonpositive curvature ($\mathrm{CAT}(0)$) from shifted crossing identities; Parts II–III assume a maximal flat dimension $k$, use cube exclusion to compress exact tensor networks via tagged permutations + borrowed wires to amortized size $V/(\log V)^A$, and derive a self-referential diagonalization contradiction $H(Z - \hat{Z}) < H(I)$ when $Z - \hat{Z} = I$.

### Stage 2 — Arithmetic Tensor Geometry & Adelic Comparison (Dec 11, 2026; Families 382–384)
- **Core Upgrade (Two-Error Stability):** Extend planar spectral functionals $\mathcal{P}$ from exact tensors over a field to algebraic tensors over number fields admitting **simultaneous archimedean and $2$-adic errors**:
  $$Y = Z + G + L, \qquad Z \in 2^{-b}\mathbb{Z},\quad G \in 2^q \mathbb{Z},\quad \|L\|_F \le \epsilon \|Y\|_F.$$
  For a single flattening cut of rank $r$ (Theorem 2.1), multilinearity of a nonzero minor $D$ of $Z_0 + G_0 = I_r - E_0$ balances $2$-adic divisibility $|D| \ge 2^{q(s-R)-bR}$ against singular values $|D| \le (1 + \epsilon\sqrt{r/s})^s$ to force
  $$\operatorname{rank}(Z) \ge (1-\epsilon^2)\, r \, \frac{q - \log_2\!\bigl(1 + \epsilon/\sqrt{1-\epsilon^2}\bigr)}{q + b}.$$
  At the multi-site tensor level (Theorem 1.1 & Corollary 1.2), $(1-\alpha-\beta)\mathcal{P}(Y) - \mathcal{P}(Z) \le (\alpha+\beta)\operatorname{diam}(S)\log D_Y + \Delta(S)\log 3$ with $\alpha = \log(1+3\|L\|_F/\|Y\|_F)$ and $\beta = b/(b+q)$.
- **Adelic Product Formula for Tensors:** Combines local spectral measurements across all places of a number field $K$, bounding the weighted sum of expected local losses by $\lambda \cdot h(T)$ (logarithmic height). Taking field traces $\operatorname{Tr}_{K/\mathbb{Q}}(\xi T) = G \in 2^q\mathbb{Z}$ turns simultaneous low-spectral-price local approximations into global contradictions.
- **Payoffs:** Schanuel's conjecture ($\mathbb{C}$ and $p$-adic), Mumford–Tate, effective truncated Vojta and $abc$, and ERH for Dedekind zeta functions $\zeta_K(s)$.

### Stage 3 — Simultaneous Adelic Comparison & Frequency-Interval Measurements (Dec 14, 2026; Family 385)
- **Core Upgrade:** Universalizes adelic comparison (one geometric functional and one probability law per prime work simultaneously for all tensors at all scales) and introduces measurements on **frequency intervals** in limits of finite rings, yielding degree-free absolute spectral height inequalities on $\mathbb{P}^1$ (Beal's conjecture, Nagell–Ljunggren, signed rational Catalan, Erdős–Mollin–Walsh).

### Stage 4 — Family 386: Two Specialized Engines Over Arithmetic Tensor Geometry (Dec 19, 2026)
Family 386 deploys **two distinct high-level mechanisms** built on top of the arithmetic-lattice / filtration machinery of Stages 2–3:

1. **Mechanism 4A — Synthetic Arithmetic Intersection Theory on $\operatorname{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \operatorname{Spec}\mathbb{Z}$ (RH for $\mathrm{Sym}^m E$ and BSD Rank):**
   - Models restriction of sections to Frobenius graphs $\Gamma_j = \{(F^j y, y)\}$ on $E_{\mathbb{F}_p} \times E_{\mathbb{F}_p}$ over $\mathbb{Q}$ by building evaluation/restriction maps $T(w) \to S_{I,c}(w)$ in a coherent $\mathbb{Q}$-linear abelian category of arithmetic lattices (completed in rank distance), indexed by continuous **log-frequency $t \in \mathbb{R}$** and **quaternionic phase $\gamma \in G \subseteq \mathrm{SU}(2)$** (constructed via the auxiliary CM curve $y^2 = x^3 - x$).
   - At good primes $p$, frequency bands separated by $j\log p$ share a common quotient pairing $(t, \gamma)$ with $(t + j\log p, \gamma h_p^j)$ where $2\operatorname{Re}(h_p^j) = b(p^j) = p^{-j/2}a_{p,j}$.
   - **Global Lower Bound (Synthetic Hodge Index Inequality):** Factor-interchange symmetry $H(K_w(P), v) = H(K_v(\check{P}), w)$ forces nonnegativity of the energy $E(P, w-\mu) := -d(K_w(P)) - (w-\mu)\nu \ge 0$.
   - **Local Upper Bound (Prime-Power Coincidences):** Local cokernels save arithmetic degree $\ge R(P) = \sum_{p,j} (\log p) \int e^t P(t,\gamma)\,\mathbb{E}_p P(t+j\log p, \gamma h_p^j)\,d\kappa$, giving $R(P) - \mu\nu \le \sum_I \xi(P_I)$.
   - **RH Deduction:** Sign-flipping mean-zero angular perturbations $u(\gamma), \pm v(\gamma)$ on disjoint intervals $I=(0,h)$, $J=(d, d+h)$ isolates the weighted Frobenius trace sum $S_h(d) = \sum_{p,j}\frac{\log p}{p^j}a_{p,j}(h - |d-j\log p|)_+ = O_{E,h}(1)$ uniformly in $d \ge 0$ (using ERH for $\zeta(s)$ to bound the scalar term). Its Laplace transform $-\left(\frac{2\sinh(hz/2)}{z}\right)^2\frac{L'}{L}(E, 1+z)$ is therefore holomorphic on $\operatorname{Re}(z) > 0$, excluding off-line zeros via the functional equation. Replacing $\gamma$-coordinates by irreducible $G$-representation matrix entries proves RH for all $\mathrm{Sym}^m E$.
   - **BSD Rank Deduction ($r_{\mathrm{alg}} = r_{\mathrm{an}}$):** For $r_{\mathrm{alg}} \le r_{\mathrm{an}}$, translating flags by an orthonormal canonical-height basis $e_1,\dots,e_m \in E(\mathbb{Q})\otimes\mathbb{R}$ yields $2m \le m + Q$ with $\mathbb{E}Q \to T_L \to r_{\mathrm{an}}$. For $r_{\mathrm{an}} \le r_{\mathrm{alg}}$, wave profiles give $E(P, w-\mu) = r_{\mathrm{an}}|q|^2 + O(L^{-1})$; second-moment Gram matrices extract $r_{\mathrm{an}}$ orthogonal Frobenius-compatible translation directions, which are localized to independent rational points $P_i \in E(\mathbb{Q})$ via mod-$p$ packing and the diagonal Frobenius test $u(Z) = u(Z)^\ell$ at large primes $\ell$.

2. **Mechanism 4B — Metric Packing of Filtrations & Communication Complexity ($\Sha$ Finiteness and Tate Conjecture):**
   - **Tate Conjecture (char $p$):** A non-algebraic Tate class generates Brauer classes $\beta_t \in \operatorname{Br}(X)$ of unbounded order $\ell^t$. Non-existence of twisted line bundles drops the rank fraction of a cohomology differential matrix $T(x, j)$ from $\ge 1 - t^{-10}$ (when $j=x$) to $\le 1 - \delta$ (when $j\neq x$). The **tensor power trick** $P_j(x) = T_1 \otimes \dots \otimes T_r$ amplifies $1_{j=x}$ enough to implement label shifts $(a,y)\mapsto(y,a)$ exchanging long messages with too little communication, contradicting a complexity lower bound.
   - **Finiteness of $\Sha(A/k)$:** Assuming an element $\xi \in \Sha(A/k)$ of arbitrarily large order $M$, the $n = 2^{m_0}$ multiples $0, \xi, \dots, (n-1)\xi$ (all pairwise differences retaining order $\ge M/n$) are encoded as filtrations via torsion reduction labels at places above $p$. A metric packing theorem forces two multiples close in filtration space, whereas constructing small-height algebraic points on the difference torsor $T_e$ hitting two prescribed mod-$p$ reductions $s_e$ and $s_e + \tau$ forces those filtrations apart—contradiction.

---

## 2. Angle A: Direct Mathematical Utility of Family 386 for $3x + 1$

### A1. Perfect-Power Collatz Chains (Squares, 2-Step Square Curves, Cubes)
We tested whether BSD rank (`[R-ext]`) or $\Sha$ finiteness (`[R-ext]`) yields any nontrivial advance on Collatz perfect-power equations across all four control systems (`test_dec19_collatz.py`, Experiment 1 `[C]`):

1. **Single-step odd square chains $q u^2 + d = 2^a v^2$:**
   - For $3u^2 + 1$: odd $u$ forces $3u^2 + 1 \equiv 4 \pmod 8$, so $a = 2$ is forced unconditionally. The equation becomes the genus-0 Pell conic $(2v)^2 - 3u^2 = 1$, which has infinitely many odd solutions: $(u, v, a) = (1,1,2), (15,13,2), (209,181,2), (2911,2521,2), \dots$ `[C]`.
   - For $3u^2 - 1$: $3u^2 - 1 \equiv 2 \pmod 8$ forces $a = 1$ and the Pell conic $3u^2 - 2v^2 = 1$, again with infinitely many odd solutions: $(1,1,1), (9,11,1), (89,109,1), (881,1079,1), \dots$ `[C]`.
   - For $3u^2 + 5$: $3u^2 + 5 \equiv 0 \pmod 8$ allows arbitrary $a \ge 3$: $(1,1,3), (3,1,5), (13,1,9), (31,19,3), \dots$ `[C]`.
   - For $5u^2 + 1$: $5u^2 + 1 \equiv 6 \pmod 8$ forces $a = 1$, yielding $2v^2 \equiv 1 \pmod 5 \implies v^2 \equiv 3 \pmod 5$, which has **zero** solutions by elementary mod-5 quadratic reciprocity `[P][C]`.
2. **Two-step odd square chains (genus-1 curves):**
   - For $3x + 1$: $3u^2 + 1 = 4v^2$ and $3v^2 + 1 = 4w^2$ transform via $T = 36v^2, Z = 216uvw$ into the fixed elliptic curve
     $$E_{\mathrm{sq},2}^{(3,1)}:\quad Z^2 = T(T-9)(T+12) = T^3 + 3T^2 - 108T$$
     with bad primes $\subseteq \{2, 3, 7\}$, trivial point $(T, Z) = (36, 216)$, and Mestre–Bober weighted prime-power sum $T_L(\ln 1500) = +0.7533$ (`max |a_p|/(2\sqrt{p}) = 0.9582`) `[C]`.
   - For $3x - 1$: $3u^2 - 1 = 2v^2$ and $3v^2 - 1 = 2w^2$ transform via $U = 144v^2, Z = 1728uvw$ into
     $$E_{\mathrm{sq},2}^{(3,-1)}:\quad Z^2 = U(U+72)(U-48) = U^3 + 24U^2 - 3456U$$
     with bad primes $\subseteq \{2, 3, 5\}$, trivial point $(144, 1728)$, and $T_L(\ln 1500) = +0.5384$ `[C]`.
3. **Cube-to-cube steps $3u^3 + 1 = 2^a v^3$:** Writing $a = 3k + r$ ($r \in \{0,1,2\}$) reduces the equation to just three fixed, tiny-conductor cubic Thue curves $3X^3 - 2^r Y^3 = -1$, with unique odd solution $(1,1,2)$ for $u < 500$ `[C]`.

**Why Family 386 Adds Zero Leverage Here:**
- Every fixed low-step perfect-power curve has a tiny conductor where ranks and integral points are already completely solvable by classical 2-descent, Gross–Zagier–Kolyvagin, and Baker/Thue/elliptic-logarithm methods.
- BSD rank determines only $\operatorname{rank} E(\mathbb{Q})$, **not** the integral points $E(\mathbb{Z})$ when $r \ge 1$ (effective integral-point finiteness comes from Baker/Vojta, not BSD).
- Most fundamentally, general Collatz cycles and divergent trajectories are not constrained to lie on perfect-power chains.

### A2. Collatz–Frey Curves Under BSD, $\Sha$, and RH
For any $K$-step odd Syracuse cycle $(x_0, \dots, x_{K-1})$ of $qx + d$ with total 2-adic valuation $S = \sum_{j=0}^{K-1} a_j$ and $D = 2^S - q^K$, the cycle identity $q^K x_0 + d\,Q_1(w) = 2^S x_0$ produces both the **primitive Frey curve** $E_{K,S}: y^2 = x(x - q^K)(x - 2^S)$ and its **quadratic twist** $E_{\mathrm{Frey}}: y^2 = x(x - q^K x_0)(x - 2^S x_0)$.

We computed exact discriminants, radicals, Hasse ratios, and the `bsd_dec19`/`rh_ec_dec19` triangular weighted prime-power sum
$$T_L(E) = -\frac{2}{L^2}\sum_{p \nmid N,\, p^j < e^L} (L - j\log p)\frac{A(p^j)\log p}{p^j}$$
across all 12 real cycles of the four control systems (`test_dec19_collatz.py`, Experiment 2 `[C]`):

| System | $x_0$ | $(K, S)$ | $D = 2^S - q^K$ | $\mathrm{rad}(E_{K,S})$ | $\mathrm{rad}(\text{twist})$ | $T_L(E_{K,S})$ ($L=\ln 1500$) | $\max |a_p|/(2\sqrt{p})$ |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: | ---: |
| $3x+1$ | 1 | $(1, 2)$ | $+1$ | $6$ | $6$ | $+0.113$ | $0.9407$ |
| $3x-1$ | 5 | $(2, 3)$ | $-1$ | $6$ | $30$ | $+0.212$ | $0.9407$ |
| $3x-1$ | 17 | $(7, 11)$ | $-139$ | $834$ | $14{,}178$ | $-0.155$ | $0.9737$ |
| $3x+5$ | 19 | $(3, 5)$ | $+5$ | $30$ | $570$ | $+0.145$ | $0.9564$ |
| $3x+5$ | 23 | $(3, 5)$ | $+5$ | $30$ | $690$ | $+0.145$ | $0.9564$ |
| $3x+5$ | 187 | $(17, 27)$ | $+5{,}077{,}565$ | $30{,}465{,}390$ | $5.70 \times 10^9$ | $+0.514$ | $0.9724$ |
| $3x+5$ | 347 | $(17, 27)$ | $+5{,}077{,}565$ | $30{,}465{,}390$ | $1.06 \times 10^{10}$ | $+0.514$ | $0.9724$ |
| $5x+1$ | 13 | $(3, 7)$ | $+3$ | $30$ | $390$ | $-0.201$ | $0.9564$ |
| $5x+1$ | 17 | $(3, 7)$ | $+3$ | $30$ | $510$ | $-0.201$ | $0.9564$ |

**Three Independent Kills:**
1. **Universal-Theorem Non-Obstruction:** Unlike modularity + Ribet level-lowering in Fermat's Last Theorem (which forces a contradiction by lowering the conductor to a level with no weight-2 cusp forms), **BSD rank, $\Sha$ finiteness, and RH for $\mathrm{Sym}^m E$ are universal theorems true for every elliptic curve over $\mathbb{Q}$.** Every genuine integer identity $A + B = C$ produces a completely legitimate elliptic curve satisfying all three theorems. The only way RH + BSD can ever contradict a construction is by pairing the Mestre–Bober analytic rank upper bound $r_{\mathrm{an}}(E) \le (\frac{1}{2}+o(1))\frac{\log N_E}{\log\log N_E}$ against an *a priori* algebraic rank lower bound exceeding it—but a Collatz cycle encodes its identity in the curve's *coefficients*, contributing zero independent rational points to $E_{\mathrm{Frey}}(\mathbb{Q})$.
2. **Exact Erasure of $d$ and the Parity Word:** As verified in the table above, $(3x+5, x_0=19)$ and $(3x+5, x_0=23)$ yield the **exact same** primitive Frey curve $y^2 = x(x-27)(x-32)$, as do $(3x+5, x_0=187)$ and $(3x+5, x_0=347)$. Likewise, $E_{K,S}$ is blind to sign ($3x+1$ vs. $3x-1$).
3. **Unbounded Conductor Persists:** Family 386 does nothing to collapse the conductor $N(E_{\mathrm{Frey}}) \asymp \mathrm{rad}(6q|D|x_0)$, which already exceeds $10^{10}$ on the $x_0 = 347$ cycle of $3x+5$. (Note that Szpiro/radical bounds live in Family 383's $abc$ conjecture, not Family 386, and even $abc$ fails to obstruct $D \mid Q_1(w)$ because $Q_1(w)$ is a generic $K$-term Horner sum.)

### A3. Does the RH Proof Mechanism Transfer to Collatz Analytic Objects?
Could the synthetic intersection / energy positivity mechanism of *The Riemann hypothesis for elliptic curves over $\mathbb{Q}$ and their symmetric powers* (`[R-ext]`) be transplanted to:
- a Collatz dynamical zeta function,
- a Syracuse transfer operator, or
- the Syracuse i.i.d. Mellin transform $M(z) = \mathbb{E}[R^z]$ satisfying $(2^{z+1} - 1)M(z) = \mathbb{E}[(3R+1)^z]$?

**No—for four concrete structural reasons** (verified numerically in Experiment 3 `[C]`):
1. **No Euler Product Over Primes:** Mechanism 4A relies on prime-power shifts $t' - t = j\log p$ indexing local mod-$p$ coincidences across **all** rational primes $p$, weighted by Frobenius traces $a_{p,j}$ satisfying Hasse purity $|a_{p,j}| \le 2p^{j/2}$. The Mellin equation $(2^{z+1} - 1)M(z) = \mathbb{E}[(qR+d)^z]$ involves only the primes $2$ and $q$, with no Euler product over primes.
2. **No Functional Equation / Critical-Line Reflection Symmetry:** In `rh_ec_dec19`, the Laplace transform bound eliminates zeros in $\operatorname{Re}(s) > (m+1)/2$, and the automorphic functional equation $\Lambda_m(u) = \pm \Lambda_m(1-u)$ reflects this to eliminate $\operatorname{Re}(s) < (m+1)/2$. By contrast, $(2^{z+1}-1)M(z) = \mathbb{E}[(qR+d)^z]$ has a vertical picket fence of poles at $z = -1 + 2\pi i k / \log 2$ and no reflection symmetry.
3. **No Underlying Algebraic Variety with Frobenius Correspondences:** The synthetic Hodge index inequality $E(P, w-\mu) \ge 0$ and the local saving $R(P)$ require a smooth projective curve $E/\mathbb{Q}$ whose reductions $E_{\mathbb{F}_p}$ furnish 1-dimensional algebraic graphs $\Gamma_j$ on $E_{\mathbb{F}_p} \times E_{\mathbb{F}_p}$. No algebraic variety has $\mathbb{F}_p$-point counts encoding Syracuse transfer-operator eigenvalues or Mellin moments.
4. **Control-Gauntlet Blindness:** Experiment 3 verifies exact cycle stationarity $\mathbb{E}[2^{-z v_2(qR+d)}(qR+d)^z] - M(z) = 0$ to $< 4\times 10^{-16}$ across all four systems ($3x+1, 3x-1, 3x+5, 5x+1$), while the i.i.d. Mellin defect $|(2^{z+1}-1)M(z) - \mathbb{E}[(qR+d)^z]|$ behaves identically in structure across all four systems (e.g., at $z = -0.5$: $0.0858$ for $3x+1$ vs. $0.0745, 0.0269$ for $3x-1$ cycles $x_0=5, 17$ and $0.0268$ for $3x+5$ cycle $x_0=19$).

---

## 3. Angle B: Architectural Transfer & The Strassen Tensor-Geometry Moonshot

Setting aside Family 386's elliptic theorems, we asked the deeper methodological question: **can we construct a genuine Strassen / Euclidean asymptotic-spectrum tensor invariant or a two-error ($2$-adic + archimedean) arithmetic-tensor obstruction for Collatz parity-word/carry dynamics—and does it survive the control gauntlet?**

### B1. Exact Euclidean Spectral Price of the 3-Site Collatz Parity-Word Tensor `[P][C]`
Consider the $n$-step compressed Collatz map $T_{q,d}(x) = (qx+d)/2$ (for odd $x$) and $x/2$ (for even $x$). Because the $n$-bit parity-word map $\Phi_{q,d}^{(n)}: \mathbb{Z}/2^n\mathbb{Z} \to \{0,1\}^n$ is a bijection for every odd $(q, d)$, we encode $n$ steps on a domain $I_n$ of size $2^n$ (such as $[0, 2^n-1]$ or a symmetric interval) as a 3-party tensor placed at the vertices $(X, W, Y)$ of a unit equilateral triangle (side length $1$, half-perimeter $\Delta = 3/2$):
$$T_{q,d}^{(n)} := \sum_{x \in I_n} e_x \otimes e_{\Phi_{q,d}^{(n)}(x)} \otimes e_{T_{q,d}^n(x)}.$$

**Proposition B1 (Exact Euclidean Tensor Price = Rényi-$2/3$ Collision Entropy `[P]`):**
Let $c_y := |\{x \in I_n : T_{q,d}^n(x) = y\}|$ be the output fiber multiplicities ($\sum_y c_y = |I_n|$). Under any compatible Family 379 Euclidean spectral price system $H(T) = \frac{3}{2}\log_2 F_{\{X,W,Y\}}(T)$ (`[R-ext]`):
$$F_{\{X,W,Y\}}\!\bigl(T_{q,d}^{(n)}\bigr) = \sum_{y \in \operatorname{Im}(T_{q,d}^n)} c_y^{2/3}, \qquad H\!\bigl(T_{q,d}^{(n)}\bigr) = \frac{3}{2}\log_2\!\left(\sum_y c_y^{2/3}\right) = \log_2|I_n| + \frac{1}{2} H_{2/3}(Y),$$
where $H_{2/3}(Y) = 3\log_2\!\bigl(\sum_y (c_y/|I_n|)^{2/3}\bigr)$ is the Rényi entropy of order $2/3$ of the output distribution.

*Proof:* Because $\Phi_{q,d}^{(n)}$ is a bijection on $I_n$, a local permutation at site $W$ transforms $T_{q,d}^{(n)}$ into $\bigoplus_{y} \bigl(\Delta_{\{X,W\}}(c_y) \otimes e_y\bigr)$. By additivity of $F_S$ on direct sums and the wire-scaling law $F_{\{X,W,Y\}}(\Delta_{\{X,W\}}(c_y) \otimes e_y) = c_y^{W(\{X,W\})/W(\{X,W,Y\})} = c_y^{2/3}$, summing over $y$ gives the exact formula. $\square$

### B2. Exact Control-Gauntlet Evaluation (Theorem B2 & Experiment 4 `[P][C]`)

**Theorem B2 (Local-Linear-Map Sign Blindness `[P]`):**
Because $T_{3,-1}^n(x) = -T_{3,+1}^n(-x)$ for all $x \in \mathbb{Z}$, on any sign-symmetric domain $I_n = [-M, M]$ the tensor $T_{3,-1}^{(n)}$ is obtained from $T_{3,+1}^{(n)}$ by local permutation matrices ($e_x \mapsto e_{-x}$ at $X$ and $Y$, parity relabelling at $W$). Consequently, **every Strassen asymptotic spectral point $F_S$, every Family 379 Euclidean price $H$, and every local-isomorphism-invariant Family 382 functional satisfies**
$$H\!\bigl(T_{3,+1}^{(n)}\bigr) = H\!\bigl(T_{3,-1}^{(n)}\bigr) \qquad \text{identically.}$$

Experiment 4 (`test_dec19_collatz.py`) verifies both the exact sign-symmetry collapse and the positive-box behavior across all four systems `[C]`:

- **Symmetric domain $[-2^{n-1}+1, 2^{n-1}-1]$:** $H(T_{3,+1}^{(n)}) = H(T_{3,-1}^{(n)})$ to **exact machine precision (`|diff| = 0.00e+00`)** for $n = 6, 8, 10, 12$ (e.g., $16.69551947$ at $n=12$).
- **Positive domain $[0, 2^n-1]$** (normalized price $H(T_{q,d}^{(n)}) / n$):

| $n$ | $3x+1$ | $3x-1$ | $3x+5$ | $5x+1$ | $|H_{3x+1}-H_{3x-1}|/n$ | Super-Cut Gain vs. Bipartite Cut Bound |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | $1.377896$ | $1.358233$ | $1.392669$ | $1.463198$ | $1.97 \times 10^{-2}$ | $+0.022717$ |
| 8 | $1.379624$ | $1.373158$ | $1.384476$ | $1.466985$ | $6.47 \times 10^{-3}$ | $+0.024091$ |
| 10 | $1.385924$ | $1.383375$ | $1.387558$ | $1.469664$ | $2.55 \times 10^{-3}$ | $+0.024305$ |
| 12 | $1.391536$ | $1.390996$ | $1.392137$ | $1.472332$ | $5.40 \times 10^{-4}$ | $+0.025131$ |
| 14 | $1.396366$ | $1.396121$ | $1.396592$ | $1.474634$ | $2.45 \times 10^{-4}$ | $+0.025925$ |

Notice the crisp diagnostic:
- The Euclidean triangle price genuinely achieves a **super-cut gain** of $+0.0259\,n$ bits over the naive bipartite cut-rank average $\frac{1}{2}(n + n + \log_2 |\operatorname{Im}|)$.
- **Yet it completely fails the $3x-1$ / $3x+5$ control gauntlet:** on $[0, 2^n-1]$, all three $q=3$ systems ($3x+1, 3x-1, 3x+5$) converge rapidly to the **same asymptotic spectral rate** (gap dropping $80\times$ from $1.97\times 10^{-2}$ at $n=6$ to $2.45\times 10^{-4}$ at $n=14$). Only $5x+1$ separates ($1.474634$), purely because $5/2 > 3/2$ reduces output collisions.

### B3. Why the Arithmetic Tensor-Geometry & Packing Engines (Stages 2–4) Still Fail on Collatz Cycles
Even if one attempts to move beyond local-linear-map-invariant Euclidean prices to **Arithmetic Tensor Geometry** (Theorem 2.1's two-error $2$-adic + archimedean rank bound) or **Family 386's metric-packing / communication-complexity engine** (`Sha`, `Tate`), three deep structural mismatches block transfer:

1. **No Two-Error Obstruction on Real Cycles (`[C]`):** On a cycle $(2^S - q^K)x_0 = d\,Q_1(w)$, the relative archimedean defect $\epsilon = |2^S - q^K|/\max(2^S, q^K)$ and $2$-adic depth $S$ yield Theorem 2.1 rank-retention factors $(1-\epsilon^2)(S - \log_2(1 + \epsilon/\sqrt{1-\epsilon^2}))/S$ of **$0.9373$** ($3x-1, x_0=5$), **$0.9879$** ($3x-1, x_0=17$), **$0.9966$** ($3x+5, x_0=187, 347$), and **$0.9947$** ($5x+1, x_0=13, 17$), with $S$-unit $abc$ qualities $q_{\mathrm{abc}}(q^K, |D|, 2^S) \in [1.02, 1.43]$—completely compatible with existing nontrivial cycles.
2. **No Abelian Group Law on Cycles or Divergent Orbits (`[P]`):** Both `tate_dec19` and `sha_dec19` convert a single forbidden object $\xi$ of large order $M$ into an entire message alphabet $\{0, \xi, 2\xi, \dots, (n-1)\xi\}$ inside an abelian torsion group ($\operatorname{Br}(X)$ or $\Sha(A/k)$) whose **all pairwise differences** $(i-j)\xi$ remain non-trivial (order $\ge M/n$). Collatz cycles and divergent orbits carry **no additive group structure**: scaling $x \mapsto m x$ jumps from $3x+1$ to $3x+m$ (where nontrivial cycles exist immediately), and cycles with distinct parity words cannot be added.
3. **No Fixed-Arity Low-Radical Concentration:** Families 382, 383, and 385 prove $abc$, Schanuel, Beal, and Erdős–Mollin–Walsh by exploiting high-order $p$-adic contact on fixed low-dimensional varieties (e.g. $\mathbb{P}^1 \setminus \{0,1,\infty\}$). In a Collatz cycle, cancelling $x_0$ leaves $(2^S - 3^K) \mid Q_1(w)$, where $Q_1(w) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{s_j}$ is a $K$-term Horner sum whose arity grows linearly with $K$ and whose radical has no forced concentration.

---

## 4. Verification Summary & Concrete Recommendation

- **Reproducible Verification:** All computations in Sections 2 and 3 are verified in `test_dec19_collatz.py` via `replay.sh` (`ulimit -v 240000`, `timeout 12s`, actual wall time `0.91s`, `0` errors, `0` repository edits, `0` LOC Lean).
- **Recommended Next Move:** **Hard Stop / Do Not Invest** in Family 386 (BSD, $\Sha$, RH for $\mathrm{Sym}^m E$, Tate) or local-linear-map-invariant Strassen/Euclidean tensor functionals (Family 379) for $3x+1$. Neither the stated theorems nor their proof architectures survive the $3x-1$ / $3x+5$ / $5x+1$ control gauntlet. If any future external breakthrough from the arithmetic-tensor-geometry lineage is worth revisiting for Collatz, it must explicitly break **all three** barriers identified above: (i) break local-linear-map sign symmetry ($3x+1 \neq 3x-1$), (ii) operate on **growing-arity** $K$-term Horner divisibility $(2^S - 3^K) \mid Q_1(w)$ rather than fixed-arity $S$-unit equations, and (iii) not require an abelian group law on hypothetical counterexamples.
