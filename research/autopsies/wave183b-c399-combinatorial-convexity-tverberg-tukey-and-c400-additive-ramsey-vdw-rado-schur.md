# Wave 183B — Landmark 400 Continents Milestone: C399 (Combinatorial Convexity: Tverberg, Tukey Depth & Centerpoints) & C400 (Additive Ramsey Theory: Van der Waerden, Rado, Schur & Hindman) (Tests 426–427)

> **Milestone:** **400 Published Continents (`C1–C400`)** & **427 Elimination Filter Tests** (`Candidate Dossier #166`).
> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C399` in `14.51 s`, `C400` in `8.51 s`).

---

# Wave 183B-A — Continent C399 (Test 426): Combinatorial Convexity — Tverberg Partitions, Tukey Halfspace Depth, Centerpoints & Carathéodory / Helly Geometry on Collatz Dynamics

## Executive Summary

We evaluate whether **combinatorial convexity**—exact Tukey halfspace depth $D_T(p; S)$ and Rado–Neumann centerpoint polygons $R_k(S)$, Bárány simplicial depth $D_S(p; S)$, convex-hull onion peeling $L_{\mathrm{onion}}$, exact Radon `(2,2)` vs `(3,1)` 4-tuple decompositions (Sylvester's four-point crossing probability $p_{\mathrm{conv}}$), constructive Birch/Tverberg $r$-partitions $r_{\max}(p^*; S)$, Helly/Gallai/Hadwiger–Debrunner piercing-to-matching gaps $\tau/\nu$, and Bárány's Colorful Carathéodory rainbow witnesses—exposes any global obstruction to nontrivial `3x+1` cycles or divergent orbits across `3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`, and the exhaustive primitive positive cycle atlas of `3x+d` (odd $|d| \le 199$).

Every geometric predicate (`orient2d`, exact radial sorting without `atan2`, exact rational circular-deque halfplane intersection for $R_k(S)$, $O(n^2 \log n)$ exact multiset Radon decomposition, and constructive Tverberg partition verification) is executed in **exact `__int128` arithmetic** with `0` discrepancies against $O(n^3)$/$O(n^4)$ brute-force self-tests. Across four orthogonal pillars, we prove **six exact theorems (`[P]`)**, refute **four natural conjectures (`[R]`)**, and certify a **Combinatorial-Convexity Diophantine Blindness Barrier (`[P]`)**: **no** affine-invariant depth, centerpoint, Radon/Sylvester, Tverberg, onion-peeling, Helly-piercing, or Colorful Carathéodory invariant obstructs nontrivial `3x+1` cycles or divergent trajectories.

---

## 1. Proved Structural Theorems & Negative Barriers `[P]`

### Theorem 1 `[P]` — Exact $d \mapsto -d$ Affine Reflection, Corner-Defect Bound, & Diagonal Spine Surge
Let $Q_{q,d}^{(k)}(x) = \sum_{j=0}^{k-1} (C_{q,d}^j(x)\bmod 2)\,2^j$ be the $k$-bit parity-vector bijection of $C_{q,d}(x) = x/2$ ($x$ even), $(qx+d)/2$ ($x$ odd) on $\mathbb{Z}/2^k\mathbb{Z}$, with Euclidean cloud $P_{2^k}^{\mathrm{conj}}(q,d) = \{(x, Q_{q,d}^{(k)}(x))\}$, nonzero cloud $P_{2^k}^{\mathrm{conj},*}$ ($1 \le x < 2^k$), odd cloud $P_{2^k}^{\mathrm{conj,odd}}$ ($x$ odd), and $k$-bit Monna bit-reversed clouds $\Phi_{2^k}^{\mathrm{conj}}$ and $\Phi_{2^k}^{\mathrm{conj,odd}}$. For every odd $q \ge 3$, odd $d$, and $k \ge 1$:
1. **Exact Affine Reflection on Nonzero & Odd Clouds:** Since $C_{q,-d}(-x) = -C_{q,d}(x)$ in $\mathbb{Z}_2$, $Q_{q,-d}^{(k)}(2^k - x) = Q_{q,d}^{(k)}(x)$ for all $1 \le x < 2^k$. Thus $(x, y) \mapsto (2^k - x, y) \in \mathrm{Aff}(2,\mathbb{R})$ maps $P_{2^k}^{\mathrm{conj},*}(q,d)$ onto $P_{2^k}^{\mathrm{conj},*}(q,-d)$ and $P_{2^k}^{\mathrm{conj,odd}}(q,d)$ onto $P_{2^k}^{\mathrm{conj,odd}}(q,-d)$ bijectively, forcing **bit-exact equality** of all $\mathrm{Aff}(2,\mathbb{R})$ invariants ($D_T^{\max}$, $D_S^{\max}$, $L_{\mathrm{onion}}$, $|\mathrm{vert}|$, $N_{(2,2)}, N_{(3,1)}, N_{\mathrm{deg4}}$, and $r_{\max}$).
2. **Full-Cloud Corner-Defect Bound:** Adding the fixed origin $(0,0)$ breaks reflection at a single corner $(0,0) \leftrightarrow (2^k,0)$, bounding $|D_T^{\max}(P_{2^k}^{\mathrm{conj}}(q,d)) - D_T^{\max}(P_{2^k}^{\mathrm{conj}}(q,-d))| \le 1$, $|r_{\max}(q,d) - r_{\max}(q,-d)| \le 1$, and $|p_{\mathrm{conv}}(q,d) - p_{\mathrm{conv}}(q,-d)| \le 4\cdot 2^{-k}$.
3. **Monna Odd-Reflection vs Dyadic Shell-Shear:** For $x = 2^v(1+2u) \in \{1,\dots,2^k-1\}$ ($v = v_2(x)$), $\mathrm{rev}_k(2^k - x) = (3\cdot 2^{k-1-v} - 1) - \mathrm{rev}_k(x)$. Hence on $\Phi_{2^k}^{\mathrm{conj,odd}}$ ($v \equiv 0$), $(X,Y) \mapsto (3\cdot 2^{k-1}-1-X, Y)$ is an **exact global affine reflection** locking $(q,d)$ and $(q,-d)$ bit-for-bit; on full $\Phi_{2^k}^{\mathrm{conj}}$, the reflection axis shifts across dyadic shells $v = 0,\dots,k-1$, genuinely breaking global affine equivalence across $\pm d$.
4. **Diagonal Fixed-Point Spine Surge:** In $\mathbb{Z}_2$, $Q_{q,d}(dx) = Q_{q,1}(x)$, so the $F_k$ fixed points of $Q_{3,1}^{(k)}$ ($F_k = 10, 16, 22, 30, 44$ for $k=4..8$) sit on the single Euclidean diagonal $y = x$ for $d=+1$, reflect onto the single anti-diagonal $x+y=2^k$ for $d=-1$ (generating $P_{\mathrm{anti}} \ge \lfloor(F_k-1)/2\rfloor$ antipodal pairs and surging $r_{\max}$ well above $\lfloor n/3 \rfloor$), and wrap into $|d|$ parallel segments $x \equiv dy \pmod{2^k}$ for $|d| \ge 3$ (shattering the antipodal spine for `3x+5`). $\square$

### Theorem 2 `[P]` — Quadrant Self-Similarity & Universal Centerpoint Trapping of $\Phi_{2^k}^{\mathrm{conj}}(q,d)$
For every odd $q, d$ and $k \ge 2$, even inputs satisfy $Q_{q,d}^{(k)}(2x) = 2 Q_{q,d}^{(k-1)}(x)$ and $\mathrm{rev}_k(2x) = \mathrm{rev}_{k-1}(x)$, while odd inputs satisfy $\mathrm{rev}_k(x) \ge 2^{k-1}$ and $\mathrm{rev}_k(Q_{q,d}^{(k)}(x)) \ge 2^{k-1}$. Therefore:
$$\Phi_{2^k}^{\mathrm{conj}}(q,d) = \underbrace{\Phi_{2^{k-1}}^{\mathrm{conj}}(q,d)}_{\subset [0, 2^{k-1})^2} \;\sqcup\; \underbrace{\Phi_{2^k}^{\mathrm{conj,odd}}(q,d)}_{\subset [2^{k-1}, 2^k)^2}.$$
Iterating once places only $2^{k-2} < \lceil 2^k/3 \rceil$ points inside $[0, 2^{k-2})^2$; consequently, the entire lower-left quarter $[0, 2^{k-2})^2$ is **strictly excluded** from the Rado centerpoint region $R_{\lceil n/3 \rceil}(\Phi_{2^k}^{\mathrm{conj}}(q,d))$ uniformly across all odd $(q,d)$. $\square$

### Theorem 3 `[P]` — Exact Planar Tverberg–Tukey Depth Identity & Gap Formula
For **any** finite planar multiset $S \subset \mathbb{R}^2$ ($|S|=n$) and **any** target point $p^* \in \mathbb{R}^2$ with multiplicity $c_0(p^*) = |\{s\in S : s=p^*\}|$ and maximum disjoint antipodal-pair count $P_{\mathrm{anti}}(p^*) = \sum_{\{r,-r\}} \min(w_r, w_{-r})$ in $S \setminus \{p^*\}$, the exact maximum Tverberg partition depth around $p^*$ is:
$$r_{\max}(p^*; S) = \min\!\left(D_T(p^*; S),\;\; c_0(p^*) + \left\lfloor \frac{n - c_0(p^*) + P_{\mathrm{anti}}(p^*)}{3} \right\rfloor\right).$$
*Proof.* Every closed halfplane through $p^*$ hits every Tverberg part, giving $r_{\max} \le D_T(p^*; S)$; using $a \le P_{\mathrm{anti}}$ antipodal 2-sets and $t$ triangles requires $2a + 3t \le n - c_0$, giving $c_0 + a + t \le c_0 + \lfloor(n-c_0+P_{\mathrm{anti}})/3\rfloor$. Conversely, extract $c_0$ singletons and $P_{\mathrm{anti}}$ antipodal pairs (each generic halfplane contains exactly one point of an antipodal pair, so $D_T$ drops by exactly $1$ per pair). On the remaining $m'$ points (now $P'_{\mathrm{anti}} = 0$) with target $r' = \min(D'_T, \lfloor m'/3\rfloor)$, if $m' > 3r'$ and no point were deletable preserving $D'_T \ge r'$, every point would lie in a tight $r'$-point closed semicircle; picking $H_1$, then the tight semicircle $H_2$ covering the CW-most uncovered point $u$ furthest CCW, then $H_3$ covering the next uncovered point $w$ covers all remaining points (since the uncovered open semicircle has angular width $< \pi$), yielding $m' \le |H_1|+|H_2|+|H_3| = 3r'$, contradiction. Pruning to $m' = 3r'$ and forming stride-$r'$ triples $\{s_j, s_{j+r'}, s_{j+2r'}\}$ in cyclic order guarantees $p^* \in \mathrm{conv}(s_j, s_{j+r'}, s_{j+2r'})$ (otherwise an arc of $2r'+1$ points lies in an open semicircle, leaving $\le r'-1$ points in the complementary closed halfplane). $\square$

*Corollary (`[P]`, Exact Tverberg–Tukey Gap).* At any generic centerpoint ($c_0 = P_{\mathrm{anti}} = 0$), $r_{\max}(p^*) = \lfloor n/3 \rfloor$ identically and the Tverberg–Tukey gap is exactly $D_T(p^*) - \lfloor n/3 \rfloor$, whereas central symmetry ($P_{\mathrm{anti}} = n/2$) or dense collinear spines collapse the gap toward $0$.

### Theorem 4 `[P]` — Horizontal-Stripe Affine Collapse & Boundary-Line Tukey Phase Transition
For both forward lag-excursion clouds $S_{\mathrm{lag}} = \{(B_t, B_{t+1})\}$ ($B_{t+1}-B_t = v_t - \log_2 q$) and exact integer cyclic delay clouds $\mathcal{C}_{\mathrm{del}}(\mathbf{v}) = \{(\tilde{B}_t, \tilde{B}_{t+1})\}$ ($\tilde{B}_{t+1}-\tilde{B}_t = L^2 v_t - LS$), the unimodular shear $A(u,w) = (u, w - u + \text{const})$ establishes exact affine equivalence to the discrete horizontal-stripe cloud $\{(B_t, v_t)\}$ ($v_t \in \mathbb{Z}_{\ge 1}$). Consequently, for **every** orbit or cycle of length $L$ with $n_1 = |\{t : v_t = 1\}|$ and $V_{\max} = \max_t v_t$:
1. **Logarithmic Onion & Hull Collapse:** Each horizontal stripe $y = m$ contributes at most $2$ strict hull vertices and is completely peeled by layer $m$, forcing $|\mathrm{vert}(\mathrm{conv})| \le 2 V_{\max}$ and $L_{\mathrm{onion}} \le V_{\max} = O(\log_2 L)$ (collapsing generic $\Theta(L^{2/3})$ onion peeling!).
2. **Disjoint Color-Class Hulls:** Partitioning by $v_t \in \{1\}, \{2\}, \{3+\}$ places $C_1 \subset \{y=1\}$, $C_2 \subset \{y=2\}$, $C_3 \subset \{y \ge 3\}$, so $\mathrm{conv}(C_1), \mathrm{conv}(C_2), \mathrm{conv}(C_3)$ are **pairwise strictly disjoint** (Bárány's overlapping-hull hypothesis is identically false on $S_{\mathrm{lag}}$).
3. **Boundary-Line Tukey Phase Transition:** Since $n_1$ points lie on the supporting line $y = 1$ (with max point multiplicity $\mu_1$), any point with $y > 1$ has $D_T \le L - n_1$ and any point on $y = 1$ has $D_T \le \lfloor(n_1 + \mu_1)/2\rfloor$, while the 1D median on $y = 1$ achieves $D_T \ge \lceil n_1/2 \rceil$:
   $$D_T^{\max} \le \max\!\left(L - n_1,\; \left\lfloor \frac{n_1 + \mu_1}{2} \right\rfloor\right); \qquad \text{if } n_1 \ge \frac{2}{3}L \text{ and } \mu_1 = 1,\;\; D_T^{\max} = \left\lceil \frac{n_1}{2} \right\rceil \text{ exactly!}$$
   In particular, at $n_1 = \frac{2}{3} L$ ($3 \mid L$, $\mu_1 = 1$), $D_T^{\max} = L/3$ **exactly saturates Rado's lower bound**. $\square$

### Theorem 5 `[P]` — 1D Consecutive-Overlap Gallai Ceiling & 2D Box-Piercing Coloring Duality
1. For consecutive excursion intervals $\mathcal{I}(x) = \{[\min(B_t,B_{t+1}), \max(B_t,B_{t+1})]\}_{t=0}^{L-1}$, adjacent intervals share $B_{t+1}$, so by Gallai's theorem $\tau(\mathcal{I}) = \nu(\mathcal{I}) \le \lceil L/2 \rceil$ identically.
2. For 2D axis-aligned lag bounding boxes $\mathcal{B}(x) = \{I_t \times I_{t+1}\}_{t=0}^{L-2}$, coordinatewise 1D Helly implies every clique of the intersection graph $G_{\mathcal{B}}$ has a common piercing point, yielding exact duality $\tau(\mathcal{B}) = \chi(\overline{G_{\mathcal{B}}})$ and $\nu(\mathcal{B}) = \omega(\overline{G_{\mathcal{B}}})$. Thus a Hadwiger–Debrunner piercing gap $\tau(\mathcal{B}) > \nu(\mathcal{B})$ occurs **if and only if** $G_{\mathcal{B}}$ is imperfect. $\square$

### Theorem 6 `[P]` — Combinatorial-Convexity Diophantine Blindness Barrier
Every positive valuation word $\mathbf{v} = (v_0,\dots,v_{L-1})$ with $2^S > 3^L$ is realized as an exact positive primitive cycle of $3x+d$ for $d = (2^S - 3^L)/\gcd(2^S - 3^L, N(\mathbf{v}))$, where $N(\mathbf{v}) = \sum_{j=0}^{L-1} 3^{L-1-j} 2^{A_j}$. Because every combinatorial-convexity functional of $\mathcal{C}_{\mathrm{del}}(\mathbf{v})$ (and every modular/2-adic or orbit-drift convexity functional) depends purely on $\mathbf{v}$ or local residue statistics, it is **structurally blind** to the exact divisibility condition $(2^S - 3^L) \mid N(\mathbf{v})$ isolating $d = 1$. Hence combinatorial convexity cannot yield a global obstruction to nontrivial `3x+1` cycles or divergent trajectories without independent Diophantine input. $\square$

---

## 2. Pillars 1 & 2 — Modular Prime, 2-Adic Conjugation, & Monna Point Clouds `[C]`

### 2.1 Modular Prime Syracuse Clouds $P_p(q,d)$ ($p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$) `[C]`
Exact `__int128` self-tests pass with `0` discrepancies against brute-force Tukey, simplicial, and Radon checks. Across all 10 primes ($n = p$, Rado $\ge \lceil p/3 \rceil$, Bárány $\ge 2/9$, constructive Tverberg verified on 100% of clouds), compared against 30-seed uniform permutations (`RAND-PERM`) and 2D Poisson clouds (`POISSON`):

| Family (10-prime mean) | $D_T^{\max}/n$ | $D_T^{\mathrm{smp}}/n$ | $D_S^{\max}$ | $L_{\mathrm{onion}}$ | $|\mathrm{vert}|/n$ | $p_{\mathrm{conv}}$ | $p_{(3,1)}$ | $p_{\mathrm{deg4}}$ | $r_{\max}/\lceil n/3\rceil$ | Gap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 0.4229 | 0.3709 | 0.3832 | 4.30 | 0.3672 | 0.6748 | 0.2775 | 0.0478 | 1.0000 | 2.10 |
| `3x-1` | 0.4336 | 0.3770 | 0.3752 | 4.30 | 0.3316 | 0.6617 | 0.2945 | 0.0438 | 1.0148 | 2.10 |
| `3x+5` | 0.4288 | 0.3974 | 0.3921 | 4.40 | 0.3591 | 0.6645 | 0.2971 | 0.0384 | 1.0780 | 1.50 |
| `5x+1` | 0.4288 | 0.3440 | 0.3684 | 4.00 | 0.3746 | 0.7025 | 0.2679 | 0.0296 | 1.0000 | 2.10 |
| `7x+1` | 0.4229 | 0.3707 | 0.3803 | 4.30 | 0.3390 | 0.6681 | 0.2802 | 0.0517 | 1.0000 | 2.00 |
| `RAND-PERM` (30/p) | 0.4266 | 0.3692 | 0.3737 | 4.20 | 0.3581 | 0.6862 | 0.2846 | 0.0292 | 1.0065 | 2.03 |
| `POISSON` (30/p) | 0.4170 | 0.3598 | 0.3630 | 4.33 | 0.3567 | 0.6969 | 0.3031 | 0.0000 | 1.0000 | 1.86 |

* `POISSON` recovers Sylvester's exact square constant $25/36 = 0.6944$ (`0.6969`). Syracuse clouds have mildly elevated collinearity (`p_deg = 0.030–0.052` vs `0.029` for `RAND-PERM`) from the $v=1$ affine residue line $y \equiv (qx+d)/2 \pmod p$, but `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1` are completely indistinguishable `[R]`.

**Table 1B — Exact Single-Prime Breakdown at $p = 43$ (Rado $\ge 15$, Central-Symmetry Ceiling $\le 22$) `[C]`:**

| Family ($p=43$) | $D_T^{\max}$ | $D_T^{\mathrm{smp}}$ | $D_S^{\max}$ | $L_{\mathrm{onion}}$ | $|\mathrm{vert}|$ | $p_{\mathrm{conv}}$ | $p_{\mathrm{deg4}}$ | $r_{\max}$ | Gap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 19 | 15 | 0.3237 | 6 | 9 | 0.6620 | 0.0414 | 15 | 4 |
| `3x-1` | 20 | 18 | 0.3246 | 6 | 8 | 0.6707 | 0.0341 | 15 | 5 |
| `3x+5` | 19 | 19 | 0.3274 | 6 | 9 | 0.6738 | 0.0304 | 16 | 3 |
| `5x+1` | 19 | 16 | 0.3027 | 6 | 9 | 0.6997 | 0.0207 | 15 | 4 |
| `7x+1` | 19 | 17 | 0.3180 | 6 | 10 | 0.6892 | 0.0244 | 15 | 4 |

### 2.2 Theorem 1 & 2 Verification on 2-Adic Conjugation & Monna Clouds ($k = 4, 5, 6, 7$) `[C]`
Across all 16 `(k in {4,5,6,7}, 4 ±d pairs)` checks (`3x±1`, `3x±5`, `5x±1`, `7x±1`):
* **Exact `0`-diff matches (Theorem 1a, 1c):** `16/16` on $P_{2^k}^{\mathrm{conj},*}$, `16/16` on $P_{2^k}^{\mathrm{conj,odd}}$, and `16/16` on $\Phi_{2^k}^{\mathrm{conj,odd}}$ across every invariant!
* **Corner defect (Theorem 1b):** Full $P_{2^k}^{\mathrm{conj}}(q,\pm d)$ satisfies $\max |\Delta D_T^{\max}| = 1 \le 1$ across `16/16` pairs.
* **Dyadic shell-shear breaking (Theorem 1c):** Full $\Phi_{2^k}^{\mathrm{conj}}(q,\pm d)$ breaks exact affine equivalence (`N_22` differs) on `16/16` pairs; **centerpoint trapping (Theorem 2)** excludes $[0, 2^{k-2})^2$ on `100%` of clouds.

| Cloud | $k$ | $n$ | $D_T^{\max}$ | $D_T^{\max}/n$ | $D_S^{\max}$ | $L_{\mathrm{onion}}$ | $|\mathrm{vert}|$ | $p_{\mathrm{conv}}$ | $p_{\mathrm{deg4}}$ | $r_{\max}$ | Gap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Pconj:3x+1` | 4 | 16 | 8 | 0.5000 | 0.6375 | 2 | 6 | 0.3137 | 0.5753 | 8 | 0 |
| `PhiCnj:3x+1` | 4 | 16 | 7 | 0.4375 | 0.6286 | 2 | 6 | 0.3577 | 0.5396 | 7 | 0 |
| `Pconj:3x+1` | 5 | 32 | 15 | 0.4688 | 0.4855 | 4 | 5 | 0.4612 | 0.3487 | 14 | 1 |
| `Pconj:3x+1` | 6 | 64 | 30 | 0.4688 | 0.3808 | 6 | 8 | 0.6098 | 0.1470 | 28 | 2 |
| `Pconj:3x+1` | 7 | 128 | 58 | 0.4531 | 0.3105 | 12 | 8 | 0.6521 | 0.0601 | **51** | 7 |
| `Pconj:3x-1` | 7 | 128 | 58 | 0.4531 | 0.3076 | 12 | 10 | 0.6536 | 0.0569 | **50** | 8 |
| `Pconj:3x+5` | 7 | 128 | 59 | 0.4609 | 0.2809 | 12 | 9 | 0.6769 | 0.0198 | 44 | 15 |
| `Pconj:5x+1` / `7x+1` | 7 | 128 | 59 / 60 | 0.461 / 0.469 | 0.284 / 0.303 | 10 / 11 | 11 / 12 | 0.684 / 0.668 | 0.036 / 0.042 | 44 / 48 | 15 / 12 |
| `PhiCnj:3x+1` / `3x-1` | 7 | 128 | 56 / 52 | 0.4375 / 0.4062 | 0.307 / 0.255 | 11 / 13 | 6 / 5 | 0.635 / 0.667 | 0.049 / 0.008 | 48 / 43 | 8 / 9 |
| `PhiCnj:3x+5` / `5x+1` / `7x+1` | 7 | 128 | 52 / 48 / 51 | 0.406 / 0.375 / 0.398 | 0.263 / 0.251 / 0.286 | 14 / 12 / 12 | 5 / 9 / 7 | 0.635 / 0.708 / 0.632 | 0.013 / 0.011 / 0.034 | 43 / 43 / 43 | 9 / 5 / 8 |
| `PhiSyr:3x+1` / `3x-1` / `3x+5` | 7 | 64 | 26 / 27 / 26 | 0.406 / 0.422 / 0.406 | 0.283 / 0.277 / 0.282 | 6 / 7 / 8 | 6 / 5 / 6 | 0.662 / 0.666 / 0.656 | 0.024 / 0.039 / 0.022 | 22 / 21 / 22 | 4 / 6 / 4 |
| `RAND-PERM` (20 seeds) | — | 128 | 59.8 | 0.4668 | 0.2693 | 12.20 | 13.3 | 0.6960 | 0.0014 | 43.0 | 16.8 |

* **Key Findings `[C]` & Refutation `[R]`:** At $k=4$, $Q_{3,1}^{(4)}$ is an exact involution with 10 fixed points on $y=x$, driving $p_{\mathrm{deg4}}=0.5753$ and collapsing the Tverberg–Tukey gap to `0` (`r_max = D_T^max = 8`). At $k=7$, Theorem 1(4) explains why both `Pconj:3x+1` (`r_max = 51`) and its reflection `Pconj:3x-1` (`50`) surge above `RAND-PERM` (`43.0`) while `Pconj:3x+5` (`44`) shatters the diagonal spine. An apparent lock $D_T^{\max}(\Phi_{2^k}^{\mathrm{conj}}(3,1))/2^k = 7/16 = 0.4375$ across $k=4,5,6,7$ is **refuted** at $k=8$ ($114/256 = 0.4453$) `[R]`.

---

## 3. Pillar 3 — Orbit Helly Piercing, Convex Hulls & Colorful Carathéodory `[C]`

Using exact 512-bit Syracuse arithmetic across 40 high-altitude ($2^{60}$) orbits per family and matched i.i.d. $\mathrm{Geom}(1/2)$ drift walks:

### 3.1 Exact 1D Gallai ($\tau = \nu$) & 2D Box/Disk Helly Piercing Gaps (`L=100` 1D; `L=40` 2D) `[C]`

| Ensemble (40 orbits each) | 1D $\tau/L$ ($\tau \equiv \nu$) | 2D Box $\nu$ | 2D Box $\tau$ | Ratio $\tau/\nu$ | Imperfect ($\tau > \nu$) | 2D Disk Helly-2 Fails |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` ($2^{60}$) | 0.2823 | 15.32 | 15.62 | 1.0208 | 12/40 | 5.17 |
| `3x-1` ($2^{60}$) | 0.2778 | 15.35 | 15.45 | 1.0065 | 4/40 | 4.30 |
| `3x+5` ($2^{60}$) | 0.2720 | 14.95 | 15.22 | 1.0204 | 11/40 | 5.17 |
| `iid-Geom` ($q=3$) | 0.2760 | 15.18 | 15.45 | 1.0183 | 11/40 | 6.70 |
| `5x+1` / `iid-Geom` ($q=5$) | 0.2890 / 0.2835 | 15.78 / 14.53 | 15.90 / 14.65 | 1.0079 / 1.0091 | 5/40 / 5/40 | 6.80 / 9.80 |
| `7x+1` / `iid-Geom` ($q=7$) | 0.3663 / 0.3702 | 16.93 / 17.35 | 17.00 / 17.48 | 1.0048 / 1.0072 | 3/40 / 5/40 | 4.80 / 2.05 |

* **Certifications `[C]`:** 1D Gallai $\tau = \nu \le \lceil L/2\rceil$ holds on `320/320` orbits; 2D box Helly-2 holds on `320/320` orbits while 2D diametral disks produce `2.05–9.80` Helly-2 failures per orbit (confirming genuine Helly number 3 for planar disks); and `56/320` orbits exhibit exact imperfect 2D box piercing gaps $\tau(\mathcal{B}) > \nu(\mathcal{B})$. Every Syracuse family matches its pure i.i.d. $\mathrm{Geom}(1/2)$ control.

### 3.2 Lag-Excursion vs Time-Excursion Hulls & Bárány Colorful Carathéodory (`L=64`, $2 H_{63} = 9.457$) `[C]`

| Ensemble ($L=64$, 40 orbits) | Lag: $|\mathrm{vert}|$ | Lag: $L_{\mathrm{onion}}$ | Lag: $D_T/L$ | Lag: $p_{\mathrm{conv}}$ | Lag: $p_{\mathrm{deg4}}$ | Lag: Rb$(0)$ | Time: $|\mathrm{vert}|$ | Time: $L_{\mathrm{onion}}$ | Time: $p_{\mathrm{conv}}$ | CC Hyp% | Time Rb$(0)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` ($2^{60}$) | 6.47 | 2.98 | 0.4105 | 0.4754 | 0.3869 | 290.8 | 8.57 | 6.53 | 0.6364 | 100.0% | 1896.7 |
| `3x-1` ($2^{60}$) | 6.42 | 3.27 | 0.4082 | 0.4737 | 0.3811 | 349.6 | 8.50 | 6.97 | 0.6406 | 90.0% | 1922.3 |
| `3x+5` ($2^{60}$) | 6.67 | 3.20 | 0.4109 | 0.4910 | 0.3573 | 221.9 | 8.68 | 6.72 | 0.6416 | 97.5% | 2050.2 |
| `iid-Geom` ($q=3$) | 6.62 | 3.05 | 0.4109 | 0.4752 | 0.3877 | 393.3 | 8.50 | 6.53 | 0.6343 | 100.0% | 1916.8 |
| `5x+1` / `iid` ($q=5$) | 5.88 / 6.15 | 3.08 / 3.23 | 0.421 / 0.425 | 0.464 / 0.477 | 0.392 / 0.364 | 835 / 560 | 9.55 / 9.93 | 7.97 / 7.83 | 0.660 / 0.670 | 97.5 / 100% | 1871 / 1971 |
| `7x+1` / `iid` ($q=7$) | 6.22 / 6.15 | 3.20 / 3.08 | 0.424 / 0.428 | 0.476 / 0.482 | 0.373 / 0.365 | 48.8 / 66.7 | 8.55 / 9.28 | 8.32 / 8.12 | 0.661 / 0.667 | 95.0 / 100% | 1924 / 1991 |

* **Theorem 4 & Colorful Carathéodory Certifications `[C]`:** Theorem 4 passes on `320/320` lag clouds (`Lag:Onion = 2.98–3.27` vs `Time:Onion = 6.53–8.32`, `p_deg4 = 0.36–0.39`, `0/320` overlapping color hulls). On centered time-excursion clouds $(t-\bar{t}, B_t-\bar{B})$, $|\mathrm{vert}|$ tracks Sparre Andersen's $2 H_{63} = 9.457$ (`8.50–9.93`), and Bárány's Colorful Carathéodory Theorem passes on `312/312` qualifying orbits (`1871–2050` exact rainbow witnesses).

**Table 3C — Classic `3x+1` Stopping-Time Record Peaks (First $L = 64$ Odd Steps) `[C]`:**

| Peak $x_0$ | 1D $\tau/L$ | 2D Box $\nu / \tau$ ($L=40$) | Lag: $|\mathrm{vert}|$ | Lag: $L_{\mathrm{onion}}$ | Lag: $D_T/L$ | Lag: $p_{\mathrm{conv}}$ | Time: $|\mathrm{vert}|$ | Time: $L_{\mathrm{onion}}$ | Time: $D_T/L$ | Time Rb$(0)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `703` | 0.2188 | 14 / 14 | 7 | 3 | 0.391 | 0.4360 | 8 | 7 | 0.406 | 1591 |
| `26623` | 0.2812 | 17 / 17 | 5 | 3 | 0.375 | 0.3756 | 7 | 6 | 0.422 | 1102 |
| `77031` | 0.2031 | 10 / 10 | 7 | 3 | 0.375 | 0.3569 | 8 | 7 | 0.406 | 1320 |
| `837799` | 0.2344 | 15 / 15 | 4 | 3 | 0.344 | 0.2955 | 8 | 7 | 0.438 | 1006 |

* Stopping-time peaks exhibit depressed `Lag:p_conv` (`0.2955–0.4360`) and `Lag:DT/L` (`0.344–0.391`, saturating Rado's `22/64` on `837799`) purely from conditioned upward-drift excess of $v_t = 1$ steps via Theorem 4 `[R]`.

---

## 4. Pillar 4 — Full Real-Cycle Combinatorial-Convexity Atlas (`|d| <= 199`, `5x+1`, `7x+1`) `[C]`

Exhaustive scanning of odd $|d| \le 199$ ($x \le 10^5$) yields **261 primitive positive cycles** of `3x+d`, of which **195 have $L \ge 6$** (**86 Stratum A** [$x_{\min} < |d|$, `100%` with $d > 0$ and `0` with $d < 0$] and **109 Stratum B** [$x_{\min} \ge |d|$: `34` with $d > 0$, `75` with $d < 0$]), plus 3 primitive cycles of `5x+1` ($L \in \{2,3,3\}$) and 1 of `7x+1` ($L = 1$). Across all `195/195` cycles ($L \ge 6$):
* **Bit-exact `0`-integer-difference rotation invariance** holds across all $L$ cyclic shifts (`195/195`).
* **Exact Rado ($\ge \lceil L/3 \rceil$), Bárány ($\ge 2/9$), Theorem 4, and constructive Tverberg partition certification** pass on `195/195` cycles.
* **94/195 (48.2%)** real cycles **exactly saturate Rado's centerpoint bound** ($D_T^{\max} = \lceil L/3 \rceil$), and **34/195** sit in Theorem 4's exact Boundary-Line Phase-Transition regime ($n_1 \ge \frac{2}{3}L$, where $D_T^{\max} = \lceil n_1/2 \rceil$ identically).

### 4.1 Representative High-Altitude Stratum B, `5x+1`, & `7x+1` Cycles on $\mathcal{C}_{\mathrm{del}}(\mathbf{v})$ `[C]`

| Family | $x_{\min}$ | $L$ | $S$ | $n_1$ | $p_{\mathrm{conv}}$ | $h_{\mathrm{hull}}$ | $L_{\mathrm{onion}}$ | $D_T^{\max}$ ($D_T/L$) | $D_S^{\max}$ | $r_{\mathrm{Tve}}/\lceil L/3\rceil$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | 5 | 0.1714 | 0.4286 | 2 | **3** (0.4286) | 0.7714 | 3/3 (1.00) |
| `3x+5` | 187 | 17 | 27 | 11 | 0.3408 | 0.2353 | 2 | **6** (0.3529) | 0.5441 | 6/6 (1.00) |
| `3x+29` | 3811 | 41 | 65 | 28 | 0.2814 | 0.1463 | 2 | **14** (0.3415) | 0.5085 | 14/14 (1.00) |
| `3x+29` | 7055 | 41 | 65 | 25 | 0.3888 | 0.1463 | 2 | 16 (0.3902) | 0.4379 | 14/14 (1.00) |
| `3x-181` | 3605 | 43 | 68 | 24 | 0.4308 | 0.1395 | 2 | 18 (0.4186) | 0.3853 | 15/15 (1.00) |
| `3x-113` | 769 | 44 | 69 | 26 | 0.3903 | 0.1136 | 2 | 18 (0.4091) | 0.4157 | 14/15 (0.93) |
| `3x+125` | 899 | 74 | 118 | 49 | 0.3208 | 0.0811 | 3 | **25** (0.3378) | 0.4670 | 25/25 (1.00) |
| `5x+1` | 13 / 17 | 3 | 7 | 2 / 1 | 0.0000 | 1.0000 | 1 | 1 (0.3333) | 1.0000 | 1/1 (1.00) |
| `5x+1` / `7x+1` | 1 / 1 | 2 / 1 | 5 / 3 | 1 / 0 | 0.0000 | 1.0000 | 1 | 1 (0.50 / 1.00) | 1.0000 | 1/1 (1.00) |

### 4.2 Stratified Mean Z-Scores vs 48 Matched Multiset Permutations $\mathcal{P}(\mathbf{v})$ / Exact Uniform $\mathrm{Geom}(1/2)$ Bridges $\mathcal{G}(L,S)$ `[C]`

| Stratum ($L \ge 6$) | $N$ | $p_{\mathrm{conv}}$ ($\mathcal{P}/\mathcal{G}$) | $h_{\mathrm{hull}}$ ($\mathcal{P}/\mathcal{G}$) | $L_{\mathrm{onion}}$ ($\mathcal{P}/\mathcal{G}$) | $D_T^{\max}/L$ ($\mathcal{P}/\mathcal{G}$) | $D_S^{\max}$ ($\mathcal{P}/\mathcal{G}$) | $r_{\mathrm{Tve}}/\lceil L/3\rceil$ ($\mathcal{P}/\mathcal{G}$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| ALL `3x+d` ($L \ge 6$) | 195 | $+0.13 / +0.10$ | $-0.04 / -0.10$ | $+0.01 / -0.01$ | $+0.00 / +0.05$ | $-0.18 / -0.17$ | $-0.01 / -0.01$ |
| Stratum A ($d > 0$) | 86 | $+0.20 / +0.23$ | $+0.05 / -0.04$ | $+0.08 / +0.09$ | $+0.07 / +0.07$ | $-0.22 / -0.32$ | $+0.03 / +0.02$ |
| **Stratum B (all)** | 109 | $+0.08 / -0.01$ | $-0.10 / -0.14$ | $-0.04 / -0.09$ | $-0.05 / +0.03$ | $-0.14 / -0.06$ | $-0.04 / -0.03$ |
| **Stratum B & $d > 0$** | 34 | $+0.04 / -0.06$ | $-0.20 / -0.32$ | $-0.04 / -0.12$ | $-0.05 / +0.00$ | $-0.17 / -0.03$ | $-0.06 / -0.16$ |
| **Stratum B & $d < 0$** | 75 | $+0.09 / +0.02$ | $-0.06 / -0.06$ | $-0.04 / -0.07$ | $-0.04 / +0.05$ | $-0.13 / -0.08$ | $-0.02 / +0.03$ |

* **Complete Stratum B Null `[R]`:** Across all 109 Stratum B cycles (raw means: $p_{\mathrm{conv}}=0.3755$, $h_{\mathrm{hull}}=0.3860$, $L_{\mathrm{onion}}=1.72$, $D_T^{\max}/L=0.4032$, $D_S^{\max}=0.5904$, $r_{\mathrm{Tve}}/\lceil L/3\rceil=1.0381$), every mean $z$-score lies in $[-0.14, +0.08]$ against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$. On the `3x+1`-analogous Stratum B $d>0$ cell ($N=34$, SE $\approx 0.17$), all six invariants are null ($|z| \le 0.32$) with Gaussian tail counts (`0–1` vs $\mathcal{P}$, `0–3` vs $\mathcal{G}$ exceeding $|z|>2$, expected `1.55`). Higher raw $p_{\mathrm{conv}}$ (`0.4833`) and $L_{\mathrm{onion}}$ (`2.21`) in Stratum A reflect lower $n_1/L$ from small-$x$ $+d/x$ boosts and vanish completely after conditioning on $(L, S)$.

---

## Verdict

* **Elimination Filter Test 426 (Continent C399): FAST-KILLED / NEGATIVE BARRIER PROVED (`[P]`, `[R]`).**
* **Summary of Refuted Hypotheses (`[R]`):**
  1. Modular prime and $2$-adic conjugation/Monna Tukey, Rado, simplicial, Radon/Sylvester, onion, and Tverberg invariants do **not** separate `3x+1` from cycle-bearing `3x-1`/`3x+5` or divergent `5x+1`/`7x+1`; exact affine reflection (Theorem 1) and universal quadrant trapping (Theorem 2) lock $(q, \pm d)$ together, while the `3x±1` Tverberg surge is a purely local $y = \pm x$ fixed-point spine effect shared equally by `3x+1` and `3x-1`.
  2. The $k=4..7$ coincidence $D_T^{\max}(\Phi_{2^k}^{\mathrm{conj}}(3,1))/2^k = 7/16$ fails at $k=8$ ($114/256 = 0.4453$).
  3. Trajectory lag-excursion clouds do not exhibit $\Theta(n^{2/3})$ onion peeling, Sylvester's $25/36$ rate, or Bárány's overlapping-hull Colorful Carathéodory condition (collapsed identically by Theorem 4's horizontal-stripe shear), while 1D Gallai, 2D box piercing gaps ($\tau > \nu$ on `56/320` orbits), time-excursion Sparre Andersen hulls, and Colorful Carathéodory rainbow counts all match pure i.i.d. $\mathrm{Geom}(1/2)$ walks.
  4. Real Stratum B cycles are statistically indistinguishable from matched random cyclic bridges ($|z| \le 0.14$ across all 6 invariants), governed by the **Combinatorial-Convexity Diophantine Blindness Barrier** (Theorem 6).
* **0 LOC Lean** warranted; close Continent C399 and archive Theorems 1–6 as permanent negative-barrier results.

## Reproducibility

All computations are implemented in self-contained C11 (`conv2d.h`, `exp1_modular_monna.c`, `exp2_orbits_helly.c`, `exp3_cycle_atlas.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings) and orchestrated by `replay.sh` enforcing `ulimit -v 240000` and `timeout 12s` per binary. Exact `__int128` predicates certify `0`-discrepancy brute-force self-tests, exact $R_k(S)$ witness & $R_{k+1}(S) = \emptyset$ bounds, Rado $\ge \lceil n/3 \rceil$, Bárány $\ge 2/9$, constructive Tverberg partitions, Theorems 1–5, and `195/195` bit-exact `0`-diff cyclic rotation invariance. Complete build and replay completes deterministically with exit code `0` in **14.58 s**.

---

# Wave 183B-B — 400 Continents Milestone: Continent C400 (Test 427): Additive Ramsey Theory — Van der Waerden / Szemerédi APs, Rado Partition Regularity & Schur Triples

**Epistemic Tags:** `[P]` Proved Theorem · `[C]` Exact Computed Invariant · `[R]` Refuted Hypothesis · `[H]` Heuristic

## Executive Summary & Barrier Thesis

To mark the **400 Continents Milestone (`C400`, Elimination Filter Test `427`)**, we test the Collatz conjecture ($3x+1$, odd-accelerated Syracuse map $T(x) = (qx+d)/2^{v_2(qx+d)}$, and generalized $qx+d$ families across $q \in \{3,5,7\}$ and odd $|d| \le 199$) through **Additive Ramsey Theory** using four strictly orthogonal instruments—distinct from ordinary Gowers $U^k$ / Freiman–Ruzsa doubling (`C340`) and graph Ramsey $(\omega, \alpha)$ (`C373`):
1. **Van der Waerden / Szemerédi / Brauer AP Thresholds** on valuation, $h$-step descent, stopping-time parity, and multi-basin colorings;
2. **Schur Triples, Robertson–Zeilberger Density Floors & Rado Partition-Regularity Dichotomies** across Collatz-invariant vs. non-Rado linear equations;
3. **Hindman Finite-Sums Dimension $d_{\mathrm{FS}}$ & 3-AP Packing** inside stopping-time colorings, individual trajectories, and inverse preimage trees $T^{-D}(1)$;
4. **Rotation-Invariant Cyclic Additive-Ramsey Atlas** over all $212$ primitive real cycles of $3x+d$ ($|d| \le 199, L \ge 5$) and $42$ primitive cycles of $5x+d$ ($|d| \le 49, L \ge 5$).

**Headline Verdict:** We establish **five exact structural theorems (`[P1]`–`[P5]`)** and **four refutations (`[R1]`–`[R4]`)**. Additive Ramsey theory produces **zero global obstruction** to nontrivial $3x+1$ cycles or divergent trajectories:
- Finite-horizon colorings ($\chi_{\mathrm{val}}, \chi_{\mathrm{desc}}^{(h)}$) exhibit exponential $k$-AP supersaturation forced purely by $2$-adic cylinder periodicity (`[P1]`), identically across convergent ($3x+1$), multi-cycle ($3x-1, 3x+5$), and divergent ($5x+1, 7x+1$) dynamics (`[R1]`).
- Infinite-horizon colorings ($\sigma \bmod r$, prime-free basins) sit at the uniform/marginal random baseline ($\tilde{\rho} \approx 1.00$) on all homogeneous Rado equations—far above the Robertson–Zeilberger Schur floor $2/11$—while exact avoidance of $3x+1 = 2^v y$ by $\sigma \bmod 2$ is a universal functional-graph property ($\chi(G_T) \le 3$, `[P2]`).
- Every inverse tree $T^{-1}(y)$ is 100% 3-AP-free while $T^{-2}(d)$ universally contains an explicit infinite family of 3-APs for every odd non-Wieferich $q \ge 3$ (`[P3]`), whereas apparent 32,000$\times$ orbit 3-AP excess collapses to depletion once scale-matched to log-uniform sets (`[R2]`).
- On $\mathbb{Z}/L\mathbb{Z}$, binary cyclic Schur density (all $L$) and binary cyclic 3-AP density (all odd $L$) are algebraically locked to $(L, k_1)$ with zero permutation variance (`[P4]`, `[R3]`). All five genuinely arrangement-sensitive, rotation-invariant cyclic invariants sit squarely on top of random cyclic bridges $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ across all $212$ real $3x+d$ cycles (`[R4]`).

---

## 1. Exact Van der Waerden Thresholds & $2$-Adic AP Supersaturation

Index odd integers $x = 2n+1$ by $n \in \{0, \dots, N-1\}$ ($N = 2048$). For an $r$-coloring $\chi$, define the exact first-hit Van der Waerden length $w_\chi(k) = \min\{M : \chi|_{[0,M-1]} \text{ contains a monochromatic } k\text{-AP}\}$ (reference exact bounds: $W(2,3)=9, W(2,4)=35, W(2,5)=178, W(3,3)=27$), uniform supersaturation ratio $\rho_k = \frac{N_{\mathrm{mono}}(k\text{-AP})}{r^{1-k} N_{\mathrm{all}}(k\text{-AP})}$, marginal-adjusted ratio $\tilde{\rho}_k = \frac{N_{\mathrm{mono}}(k\text{-AP})}{(\sum_c p_c^k) N_{\mathrm{all}}(k\text{-AP})}$, and Brauer 3-AP ratio $\mathrm{Br}_3$ (requiring common difference $s$ to share the AP color).

**Theorem `[P1]` (Exact $2^{S^*-1}$-Periodicity & Exponential $k$-AP Supersaturation of $h$-Step Descent).**
Let $q \ge 3$ and $d$ be odd, $h \ge 1$, and $S^* = \lceil h \log_2 q \rceil$.
1. *Exact Periodicity:* The valuation-sum predicate $\mathcal{D}_h(2n+1) := \mathbf{1}_{S_h(2n+1) \ge S^*}$ is strictly periodic in $n$ with period $P_h = 2^{S^*-1}$: whenever $S_h(x) < S^*$, every prefix satisfies $S_{j+1}(x) + 1 \le S^*$, so $x \bmod 2^{S^*}$ determines $(v_0, \dots, v_{h-1})$ exactly; by symmetry, $S_h(x) \ge S^*$ depends solely on $x \bmod 2^{S^*}$.
2. *Uniform Threshold:* Since $v_j + \dots + v_{h-1} \ge h - j$, every valuation tuple with $S_h \ge S^*$ satisfies $\frac{|C_d(\mathbf{v})|}{2^{S_h} - q^h} \le X_0(q,d,h) := \frac{|d|((q/2)^h - 1)}{(q-2)(1 - q^h/2^{S^*})}$. Thus for all odd $x > X_0(q,d,h)$, $\chi_{\mathrm{desc}}^{(h)}(n) = \mathbf{1}_{T^h(2n+1) < 2n+1} \equiv \mathcal{D}_h(2n+1)$ is strictly $P_h$-periodic.
3. *Exponential Supersaturation:* For $h = 1$, $\chi_{\mathrm{val}}(n) = \mathbf{1}_{v_2(q(2n+1)+d) \ge 2}$ is strictly alternating of period $2$, giving exact $w_{\chi_{\mathrm{val}}}(k) = 2k - 1$ and $\rho_k = \tilde{\rho}_k \to 2^{k-2}$ ($\mathrm{Br}_3 \to 2$). For every fixed $h \ge 1$, every $k$-AP above $X_0$ with $P_h \mid s$ is monochromatic, forcing $\liminf_{N\to\infty} \rho_k(\chi_{\mathrm{desc}}^{(h)}) \ge 2^{k-1}/P_h \to \infty$ identically across all odd $(q, d)$.
4. *Prime-Divisor Basin Trap (`[P1b]`):* Whenever an odd prime $p \mid d$, $p \mid x \iff p \mid T_{qx+d}(x)$. For $3x+5$ ($p=5$), the arithmetic progression $n \equiv 2 \pmod 5$ (exact density $1/5$; $410/2048 = 0.2002$) maps identically to $5 \times (3x+1)$ and is trapped in basin $\{5\}$, forcing every $k$-AP with $a \equiv 2 \pmod 5, 5 \mid s$ to be monochromatic and driving $\tilde{\rho}_k \to \infty$ exponentially in $k$.

**Verification `[C]`:** Theorem `[P1]` verified with **0 mismatches** across all 14 tested $(q,d,h)$ triples ($3x+1, 3x-1, 3x+5$ at $h=2,4,6$; $5x+1$ at $h=2,4,6$; $7x+1$ at $h=2,4$; up to $16{,}384$ checks each).

| Coloring ($N = 2048$) | $r$ | Exact $w_\chi(3,4,5,6,7)$ | $\rho_3$ ($\tilde{\rho}_3$) | $\rho_4$ ($\tilde{\rho}_4$) | $\rho_5$ ($\tilde{\rho}_5$) | $\mathrm{Br}_3$ |
|---|---:|---|---:|---:|---:|---:|
| All 5 maps $\chi_{\mathrm{val}}$ ($v_2 \ge 2$) | 2 | `5, 7, 9, 11, 13` | `1.998` (`1.998`) | `3.994` (`3.994`) | `7.984` (`7.984`) | `1.998` |
| `3x+1` $\chi_{\mathrm{desc}}^{(2)}$ ($P_2=8$) | 2 | `6, 15, 19, 23, 27` | `1.246` (`1.246`) | `1.490` (`1.490`) | `2.973` (`2.973`) | `1.245` |
| `3x+1` $\chi_{\mathrm{desc}}^{(4)}$ ($P_4=64$) | 2 | `4, 8, 10, 11, 12` | `1.386` (`1.074`) | `1.789` (`1.124`) | `2.696` (`1.336`) | `1.747` |
| `3x+1` $\chi_{\mathrm{desc}}^{(16)}$ | 2 | `4, 5, 6, 7, 8` | `2.813` (`1.018`) | `5.050` (`1.037`) | `9.106` (`1.058`) | `4.729` |
| `3x-1` $\chi_{\mathrm{desc}}^{(2)}$ ($P_2=8$) | 2 | `5, 13, 17, 21, 25` | `1.247` (`1.247`) | `1.490` (`1.490`) | `2.975` (`2.975`) | `1.248` |
| `5x+1` $\chi_{\mathrm{desc}}^{(2)}$ ($P_2=16$) | 2 | `3, 4, 5, 11, 13` | `1.563` (`1.096`) | `2.121` (`1.132`) | `3.604` (`1.429`) | `1.944` |
| `7x+1` $\chi_{\mathrm{desc}}^{(16)}$ | 2 | `6, 8, 10, 11, 12` | `3.755` (`1.005`) | `7.367` (`1.009`) | `14.456` (`1.012`) | `7.281` |
| `3x+1` $\sigma \bmod 2$ | 2 | `7, 15, 22, 38, 44` | `0.999` (`0.998`) | `0.998` (`0.998`) | `1.001` (`1.000`) | `0.991` |
| `3x+1` $\sigma \bmod 3$ | 3 | `9, 20, 44, 80, 89` | `1.008` (`1.007`) | `1.035` (`1.031`) | `1.055` (`1.049`) | `1.012` |
| `3x-1` $\sigma \bmod 2$ | 2 | `7, 14, 18, 22, 40` | `0.999` (`0.999`) | `0.995` (`0.995`) | `1.008` (`1.007`) | `1.003` |
| `3x-1` basins (`{1},{5},{17}`) | 3 | `5, 21, 25, 36, 43` | `1.007` (`1.003`) | `1.029` (`1.020`) | `1.072` (`1.055`) | `1.038` |
| `3x+5` $\sigma \bmod 2$ | 2 | `3, 10, 16, 32, 33` | `0.998` (`0.998`) | `0.995` (`0.994`) | `0.994` (`0.993`) | `0.998` |
| `3x+5` basins (6 basins) | 6 | `6, 14, 23, 28, 33` | `5.227` (`1.194`) | `17.313` (`1.469`) | `66.719` (`2.021`) | `10.746` |
| Random uniform $r=2$ (40t) | 2 | `5.3, 9.8, 16.8, 26.7, 38.1` | `1.000` (`0.999`) | `1.001` (`0.997`) | `1.000` (`0.994`) | `1.003` |
| Random uniform $r=3$ (40t) | 3 | `7.7, 15.7, 32.1, 58.5, 103.4` | `0.999` (`0.997`) | `0.999` (`0.995`) | `0.998` (`0.991`) | `1.002` |

**Refutation `[R1]`:** Neither $w_\chi(k)$ nor $\rho_k$ distinguishes convergent from divergent maps. Raw supersaturation at $h = 8, 16$ collapses to $\tilde{\rho}_k \in [1.00, 1.06]$ after adjusting for color drift $p_h$, while $\sigma \bmod 2$ breaks $2$-adic periodicity completely ($\rho_k \approx 1.000$). The `3x+5 basins(6)` excess ($\tilde{\rho}_5 = 2.021$) is explained completely by the $5$-adic trap `[P1b]` on basin $\{5\}$ (absent in `3x-1 basins(3)`, where $\tilde{\rho}_3 = 1.003$).

---

## 2. Schur Triples, Robertson–Zeilberger Floor & Rado Dichotomy

Indexing odd integers $x = 2i + 1$ ($i \in [1, N]$, $N = 4096$), the shifted odd-Schur equation $x + y = z + 1$ is bijectively isomorphic to standard Schur $i + j = k$, and every affine-invariant homogeneous equation ($\sum c_m = 0$) commutes with $x = 2i + 1$.

**Theorem `[P2]` (Complete Rado Dichotomy for Syracuse Linear Equations).**
1. *Partition-Regular (`[P2a]`):* For every odd $q \ge 3$ and $2^v > q$, $qx + (2^v - q)y = 2^v z$ (e.g., $3x+y=4z$), $2x+y=3z$, $x+y+z=3w$, and shifted odd-Schur $x+y=z+1$ satisfy Rado's columns condition ($\sum c_m = 0$ or $1+(-1)=0$) and are partition regular on $\mathbb{Z}_{>0}$ and on odd integers. For any 2-coloring of $[1, N]$, the Robertson–Zeilberger / Schoen / Datskovsky minimum unordered Schur count is $(1/22 + o(1))N^2$ (monochromatic fraction $2/11 \approx 0.1818$ vs. random $1/4 = 0.2500$).
2. *Non-Rado Homogeneous (`[P2b]`):* Both $qx = 2^v y$ (odd $q \ge 3, v \ge 1$) and $3x + y = 2z$ fail Rado's columns condition. Explicitly, the 4-coloring $\chi_5(i) = (i / 5^{v_5(i)}) \bmod 5 \in \{1,2,3,4\}$ has **0** monochromatic solutions to $3x+y=2z$ because all nonempty subset sums of $\{3,1,-2\}$ are $\not\equiv 0 \pmod 5$.
3. *Non-Rado Inhomogeneous Transition (`[P2c]`):* The Syracuse transition equation $qx + d = 2^v y$ ($x \neq y$, taken simultaneously over **all** $v \ge 1$) is **never 3-partition-regular** for any odd $(q, d)$ because the Syracuse functional graph $G_T$ has out-degree $\le 1$ and hence chromatic number $\chi(G_T) \le 3$ unconditionally. On any convergent even/trivial-cycle basin, $\sigma \bmod 2$ achieves **0** monochromatic non-cycle transitions; on multi-basin colorings, **100%** of transitions are monochromatic.

**Exact Computation `[C]` ($N = 4096$; marginal-adjusted ratios $t = \text{frac} / \sum p_c^m$):**
- *Sanity Checks:* Robertson–Zeilberger extremal 2-coloring $A = [1, \lfloor 4N/11 \rfloor] \cup (\lfloor 10N/11 \rfloor, N]$ achieves exact $\text{Sch\_frac} = 0.1818$ ($\text{Sch}/N^2 = 0.0454$, $t = 0.710$). Rado witness $\chi_5$ gives **`0 / 4,193,621`** monochromatic solutions to $3x+y=2z$ vs. `695,100` to $3x+y=4z$.

| Coloring ($N = 4096$) | $r$ | Schur frac ($t$) | $2x+y=3z$ ($t$) | $3x+y=4z$ ($t$) | $3x+y=2z$ NR ($t$) | $x+y+z=3w$ ($t$) | Trans. $qx+d=2^v y$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| RZ extremal 2-col | 2 | `0.1818` (`0.710`) | `1.732` | `1.766` | `0.731` | `1.629` | — |
| `3x+1` $\sigma \bmod 2$ | 2 | `0.2500` (`0.999`) | `1.000` | `1.001` | `1.000` | `1.000` | `0 / 3407` (`0.0000`) |
| `3x+1` $\sigma \bmod 3$ | 3 | `0.1115` (`1.003`) | `1.000` | `0.985` | `0.981` | `0.999` | `0 / 3407` (`0.0000`) |
| `3x+1` peak $\lfloor \log_2 \rfloor \bmod 2$ | 2 | `0.2460` (`0.983`) | `1.071` | `1.070` | `0.982` | `1.076` | — |
| `3x-1` $\sigma \bmod 2$ | 2 | `0.2502` (`1.000`) | `1.000` | `1.001` | `1.003` | `1.000` | `9 / 3407` (`0.0026`)* |
| `3x-1` basins (3) | 3 | `0.1118` (`1.003`) | `0.999` | `0.998` | `1.000` | `1.000` | `3407 / 3407` (`1.0000`) |
| `3x+5` $\sigma \bmod 2$ | 2 | `0.2500` (`1.000`) | `1.000` | `1.001` | `1.001` | `1.000` | `40 / 3407` (`0.0117`)* |
| `3x+5` basins (6) | 6 | `0.1187` (`0.939`) | `1.193` | `1.190` | `0.940` | `1.128` | `3407 / 3407` (`1.0000`) |
| `5x+1` $\chi_{\mathrm{desc}}^{(4)}$ | 2 | `0.4333` (`1.003`) | `1.027` | `1.055` | `1.029` | `1.000` | — |
| `7x+1` 8-step peak bit | 2 | `0.2500` (`1.000`) | `0.998` | `0.999` | `1.000` | `1.000` | — |
| Random unif $r=2$ | 2 | `0.2499` (`1.000`) | `1.000` | `1.000` | `1.002` | `1.000` | — |

*For cycle-entry stopping time $\sigma$, cycle vertices have $\sigma = 0$, so monochromatic transitions equal exact total nontrivial cycle edges ($2+7=9$ for `3x-1`; $40$ for `3x+5`; $0$ for `3x+1`). On `3x+5 basins(6)`, basin $\{5\}$ ($i \equiv 2 \pmod 5$) is **sum-free** mod 5 ($2+2 \equiv 4 \not\equiv 2$, suppressing Schur and $3x+y=2z$ to $t \approx 0.94$) yet **closed** under translation-invariant $2x+y=3z$ and $3x+y=4z$ (boosting $t \approx 1.19$). Every parity and prime-free basin coloring sits dead-center on random $t = 1.000$.

---

## 3. Hindman Finite Sums ($FS(A)$) & 3-AP Packing in Orbits and $T^{-D}(1)$

### 3A. Exact Hindman Dimension $d_{\mathrm{FS}}$ on $[1, 2048]$ `[C]`
Using exact 2048-bit shifted-bitset branch-and-bound (`Cand_{r+1} = Cand_r & (Cand_r >> a)`), we compute the exact maximum Hindman dimension $d_{\mathrm{FS}}$ (largest $d$ with $FS(a_1, \dots, a_d) \subseteq C_c \subseteq [1, 2048]$):

| Coloring / Set on $[1, 2048]$ | Exact $d_{\mathrm{FS}}$ | Distinct / Total Sums | Verified Witness $A$ | Random Baseline (40t) |
|---|---:|---:|---|---|
| `3x+1` $\sigma \bmod 2$ | `= 6` | `57 / 63` | `{1, 4, 404, 407, 507, 514}` | `40/40` random $r=2$: `d=5` |
| `3x+1` $\sigma \bmod 3$ | `= 5` | `31 / 31` | `{8, 9, 349, 812, 814}` | `40/40` random $r=3$: `d=4` |
| `3x+1` modal $L_{t=12}$ ($|L|=72$) | `= 2` | `3 / 3` | `{52, 1634}` | sparse level set |
| `3x-1` $\sigma \bmod 2$ / `3x+5` $\sigma \bmod 2$ | `= 5` | `31 / 31` | `{2, 12, 40, 321, 1096}` | matches random $r=2$ |
| `3x-1` basins (3) / `3x+5` basins (6) | `= 5` | `19/31` · `31/31` | `{19, 29, 38, 48, 67}` | $+1$ over random $r=3$ |
| `5x+1` / `7x+1` $\chi_{\mathrm{desc}}^{(4)}$ | `>= 8` / `>= 9` | `175/255` · `235/511` | majority-color drift ($0.75, 0.89$) | unbalanced bias |

The $+1$ Hindman boost on `3x+1` $\sigma \bmod 2, 3$ and `3x-1` basins stems from short-range $2$-adic trajectory coalescence (nearby odd integers merging in $2$–$4$ steps and sharing color), not global convergence.

### 3B. Individual Orbits vs. Inverse Preimage Trees $T^{-D}(1)$

**Theorem `[P3]` (Depth-1 3-AP Freedom & Universal Depth-2 Infinite 3-AP Family in $T^{-D}(d)$).**
Let $q \ge 3$ and $d$ be odd with $\gcd(q, d) = 1$, and $r = \mathrm{ord}_q(2) \ge 2$.
1. *Depth-1 Freedom (`[P3a]`):* For every odd $y$ with $q \nmid y$, $T^{-1}(y) = \{(2^{v_0 + rk} y - d)/q\}$ is **100% 3-AP-free** across $\mathbb{Z}_{>0}$: $x_a + x_c = 2 x_b$ ($a<b<c$) reduces to $1 + 2^{r(c-a)} = 2^{r(b-a)+1}$, impossible since the LHS is odd $> 1$.
2. *Universal Depth-2 Explosion (`[P3b]`):* For every non-Wieferich odd $q \ge 3$ ($q^2 \nmid 2^r - 1$) and $d > 0$, set $x_1 = \frac{2^r - 1}{q}d \in T^{-1}(d)$ and $x_2 = \frac{2^{2r} - 1}{q}d = (2^r + 1)x_1 \in T^{-1}(d)$. Since $x_2 \equiv 2 x_1 \pmod q$, consecutive preimages $a_k = \frac{2^{v_1+rk}x_1 - d}{q}$ and $c_k = a_{k+1}$ in $T^{-1}(x_1) \subseteq T^{-2}(d)$ have exact odd midpoint $b_k = \frac{a_k + c_k}{2} = \frac{2^{v_1 + rk - 1}x_2 - d}{q} \in T^{-1}(x_2) \subseteq T^{-2}(d)$, yielding an infinite family of 3-APs in $T^{-2}(d)$ (verified explicitly: `3x+1`: `(1,3,5), (5,13,21), (21,53,85)`; `5x+1`: `(19,163,307), (307,2611,4915)`; `7x+1`: `(1,5,9), (9,41,73)`; similarly `3x-1`: $a_m = \frac{2^{2m+1}+1}{3}, b_m = \frac{11\cdot 2^{2m+2}+1}{3}, c_m = \frac{43\cdot 2^{2m+1}+1}{3}$ gives `(1,15,29), (3,59,115)`).
3. *Affine Lifting (`[P3c]`):* Any $k$-AP in $T^{-D}(y)$ with $q \nmid u_1$ and step divisible by $q$ lifts under every valid inverse branch $I_v(u) = (2^v u - d)/q$ to infinitely many $k$-APs in $T^{-(D+1)}(y)$.

| Orbit / Inverse Tree (`[C]`) | $|S|$ (full / odd) | Peak / Span | Exact 3-APs (odd $> 100$) | Uniform Null $E_{\mathrm{unif}}$ | Scale-Matched $E_{\mathrm{logU}}$ / Ratio |
|---|---:|---:|---:|---:|---:|
| `3x+1` orbit $x_0 = 27$ | `112 / 42` | `9,232` | `43` (`8` $>100$) | `4.0126` | `17.6` (`2.44x`) |
| `3x+1` orbit $x_0 = 6171$ | `262 / 97` | `975,400` | `41` (`10` $>100$) | `0.4678` | `46.0` (`0.89x`, depleted) |
| `3x+1` orbit $x_0 = 77031$ | `351 / 130` | `21,933,016` | `2` (`0` $>100$) | `0.0501` | `62.1` (`0.03x`, depleted) |
| `3x+1` orbit $x_0 = 837799$ | `525 / 196` | `2,974,984,576` | `42` (`11` $>100$) | `0.0013` | `82.4` (`0.51x`, depleted) |
| `5x+1` ($x_0=7, 100$st) / `7x+1` ($x_0=3, 60$st) | `100/36` · `60/23` | `3.98e7` · `1.29e9` | `0` · `0` | `0.0006` · `0.0000` | `3.4` · `0.8` |
| `3x+1` $T^{-1}(1)$ / $T^{-2}(1)$ / $T^{-4}(1)$ | `9` · `31` · `162` | `100,000` | `0` · `30` · `387` | `0.00` · `0.15` · `21.26` | `0.0x` · `201.4x` · `18.2x` |
| `3x-1` $T^{-1}(1)$ / $T^{-2}(1)$ / $T^{-4}(1)$ | `9` · `30` · `150` | `100,000` | `0` · `18` · `275` | `0.00` · `0.14` · `16.88` | `0.0x` · `133.3x` · `16.3x` |
| `5x+1` $T^{-1}(1)$ / $T^{-2}(1)$ / $T^{-4}(1)$ | `5` · `15` · `45` | `100,000` | `0` · `4` · `15` | `0.00` · `0.02` · `0.46` | `0.0x` · `237.0x` · `32.9x` |
| `7x+1` $T^{-1}(1)$ / $T^{-2}(1)$ / $T^{-4}(1)$ | `6` · `15` · `25` | `100,000` | `0` · `8` · `14` | `0.00` · `0.02` · `0.08` | `0.0x` · `474.1x` · `179.2x` |

**Refutation `[R2]`:** Apparent 32,000$\times$ 3-AP supersaturation in $x_0 = 837799$ is a pure scale-concentration artifact of comparing against uniform subsets of $[1, \text{peak}]$: once matched to log-uniform random sets, long orbits are **3-AP-depleted** ($42$ vs. $82.4$; $2$ vs. $62.1$ with `0` odd 3-APs above $100$ for $x_0 = 77031$), and inverse-tree $D=2$ 3-AP explosions (`101x`–`474x`) occur universally across both convergent and divergent maps (`[P3b]`).

---

## 4. Real-Cycle Cyclic Additive-Ramsey Atlas ($3x+d$, $|d| \le 199$)

Exhaustive search ($x \le 10^5$) yields all **$212$ primitive positive odd cycles** of $3x+d$ ($|d| \le 199, 3 \nmid d, L \ge 5$): **$92$ Stratum A** ($x_{\min} < |d|$, all $d > 0$—since for $d < 0$, $T(x_{\min}) \ge x_{\min} \implies 3x_{\min} - |d| \ge 2x_{\min} \implies x_{\min} \ge |d|$, making Stratum A with $d < 0$ provably empty) and **$120$ Stratum B** ($x_{\min} \ge |d|$; $41$ $d > 0$, $79$ $d < 0$). Up to $x \le 2 \times 10^5$, `5x+1` has 3 short cycles ($L=2,3,3$) and `7x+1` has only $\{1\}$; we include all **$42$ primitive cycles** of $5x+d$ ($|d| \le 49, L \ge 5$). For each cycle $\mathbf{v}$, set binary $b_t = \mathbf{1}_{v_t \ge 2}$ ($k_1 = \sum b_t, k_0 = L - k_1$) and ternary $c_t = \min(v_t, 3)$ on $\mathbb{Z}/L\mathbb{Z}$.

**Theorem `[P4]` (Exact Cancellation Rigidity of Binary Cyclic 3-APs & Cyclic Schur Triples).**
1. *Binary Cyclic Schur Rigidity (`[P4a]`, all $L$):* Because $x_0 x_1 x_2 + (1-x_0)(1-x_1)(1-x_2) = 1 - \sum x_i + \sum_{i<j} x_i x_j$ (equivalently $\hat{B}_0(r) = -\hat{B}_1(r)$ cancels the cubic Fourier sum $\sum |\hat{B}_j(r)|^2 \hat{B}_j(r)$ for all $r \neq 0$), every shift $\tau \in \mathbb{Z}/L\mathbb{Z}$ and every binary vector $\mathbf{b}$ has identical monochromatic cyclic Schur count $S_{\mathrm{bin}}(\tau) = L^2 - 3 k_0 k_1$ (**zero variance** across $\mathcal{P}(\mathbf{v})$).
2. *Binary Cyclic 3-AP Rigidity (`[P4b]`, all odd $L$):* For every odd $L$, $s \mapsto 2s$ is a bijection on $\mathbb{Z}/L\mathbb{Z}$, forcing the distinct monochromatic cyclic 3-AP count to equal $M_3(\mathbf{b}) = L(L-1) - 3 k_0 k_1$ identically ($\rho_3^{\mathrm{cyc}}(\mathbf{b}) = 1 - \frac{3 k_0 k_1}{L(L-1)}$, **zero variance** across $\mathcal{P}(\mathbf{v})$). For even $L$, $\rho_3^{\mathrm{cyc}}(\mathbf{b})$ depends solely on the Nyquist mode $|\hat{b}(L/2)|^2$ and antipodal agreement $D_{L/2}(\mathbf{b})$.
3. *Non-Degenerate Rotation-Invariant Observables (`[P4c]`):* Arrangement sensitivity survives in (i) ternary 3-AP density $\rho_3^{\mathrm{cyc}}(\mathbf{c})$, (ii) binary 4-AP density $\rho_4^{\mathrm{cyc}}(\mathbf{b})$, (iii) longest monochromatic cyclic AP $\ell_{\mathrm{AP}}^{\max}(\mathbf{b})$, (iv) cyclic additive-quartet Rado density $\rho_{\mathrm{Sid}}^{\mathrm{cyc}}(\mathbf{b}) = \frac{E(B_0)+E(B_1)}{L^3} = \frac{k_0^4 + k_1^4}{L^4} + \frac{2}{L^4}\sum_{r=1}^{L-1}|\hat{B}_1(r)|^4$, and (v) single-color cyclic Schur shift-RMS $\sigma_{\mathrm{Schur}}(B_1) = \mathrm{SD}_\tau(S_{B_1}(\tau))/L^2 = \frac{1}{L^3}(\sum_{r=1}^{L-1} |\hat{B}_1(r)|^6)^{1/2}$.

**Exact Verification `[C]`:** Across all $212$ cycles ($97$ odd $L$, $115$ even $L$): rotation invariance verified across all shifts on 40 cycles to `max_int_diff = 0`, `max_float_diff = 1.39e-17`; Theorem `[P4a]` verified to `max |err| = 0.00e+00` (all 212 cycles); Theorem `[P4b]` verified to `max |int err| = 0` (all 97 odd-$L$ cycles).

| Atlas Stratum ($MC = 200$ null draws/cycle) | $n$ | Null | $\bar{z}(\rho_3^{\mathrm{tern}})$ | $\bar{z}(\rho_4^{\mathrm{bin}})$ | $\bar{z}(\ell_{\mathrm{AP}}^{\max})$ | $\bar{z}(\rho_{\mathrm{Sid}}^{\mathrm{cyc}})$ | $\bar{z}(\sigma_{\mathrm{Schur}})$ | Even-$L$ $\bar{z}(\rho_3^{\mathrm{bin}})$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| **ALL `3x+d` ($L \ge 5$)** | 212 | $\mathcal{P}(\mathbf{v})$ | `+0.166` | `+0.042` | `-0.017` | `+0.018` | `+0.024` | `+0.21` ($n=115$) |
| **ALL `3x+d` ($L \ge 5$)** | 212 | $\mathcal{G}(L,S)$ | `+0.055` | `-0.052` | `-0.060` | `-0.076` | `+0.042` | — |
| Stratum A ($x_{\min} < |d|, d>0$) | 92 | $\mathcal{P}(\mathbf{v})$ | `+0.158` | `-0.013` | `-0.034` | `-0.067` | `-0.050` | `+0.10` ($n=67$) |
| Stratum A ($x_{\min} < |d|, d>0$) | 92 | $\mathcal{G}(L,S)$ | `+0.033` | `-0.200` | `-0.179` | `-0.216` | `+0.022` | — |
| **Stratum B ($x_{\min} \ge |d|$)** | 120 | $\mathcal{P}(\mathbf{v})$ | `+0.173` | `+0.085` | `-0.005` | `+0.083` | `+0.081` | `+0.38` ($n=48$) |
| **Stratum B ($x_{\min} \ge |d|$)** | 120 | $\mathcal{G}(L,S)$ | `+0.071` | `+0.061` | `+0.031` | `+0.032` | `+0.056` | — |
| Stratum B, $d > 0$ | 41 | $\mathcal{P}(\mathbf{v})$ | `+0.298` | `-0.044` | `-0.008` | `+0.071` | `+0.087` | `+0.62` ($n=17$) |
| Stratum B, $d < 0$ | 79 | $\mathcal{P}(\mathbf{v})$ | `+0.109` | `+0.151` | `-0.003` | `+0.089` | `+0.078` | `+0.25` ($n=31$) |
| Non-$3x+d$: `5x+d` ($|d|\le 49$) | 42 | $\mathcal{P}(\mathbf{v})$ | `+0.019` | `-0.224` | `-0.223` | `-0.105` | `-0.083` | — |
| Non-$3x+d$: `5x+d` ($|d|\le 49$) | 42 | $\mathcal{G}(L,S)$ | `+0.125` | `-0.082` | `-0.107` | `-0.013` | `-0.089` | — |

*Sample Canonical Cycles (`[C]`):* `3x-1` ($x_{\min}=17, L=7, S=11, k_1=2$: $\rho_4^{\mathrm{bin}}=0.143, z_{\mathcal{P}}=0.00$); `3x+5` ($x_{\min}=187, L=17, S=27$: $z_{\mathcal{P}}(\rho_4)=-1.86, z_{\mathcal{P}}(\rho_{\mathrm{Sid}})=-0.89$); `3x+29` ($x_{\min}=3811, L=41, S=65$: $\ell_{\mathrm{AP}}^{\max}=12, z_{\mathcal{P}}(\rho_4)=-0.69$); `3x+85` ($x_{\min}=7, L=56, S=100$: $z_{\mathcal{P}}(\rho_4)=+1.31, z_{\mathcal{P}}(\rho_{\mathrm{Sid}})=-0.13$).

**Refutations `[R3]`–`[R4]`:** Theorem `[P4]` algebraically eliminates binary cyclic Schur triples (all $L$) and binary cyclic 3-APs (odd $L$) as cycle filters (`[R3]`). Across all five non-degenerate rotation-invariant invariants, the $212$ real $3x+d$ cycles sit squarely inside the random bridge distributions $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ (`[R4]`): in the Collatz-relevant **Stratum B** ($n=120$), every mean $z$-score vs. $\mathcal{G}(L,S)$ lies in `[+0.031, +0.071]`, and vs. $\mathcal{P}(\mathbf{v})$ all four binary invariants lie in `[-0.005, +0.085]`.

---

## 5. Structural Barrier (`[P5]`) & Verdict

**Barrier Theorem `[P5]` (Why Additive Ramsey Theory Cannot Obstruct $3x+1$ Cycles or Divergence).**
Additive Ramsey invariants fail to isolate $3x+1$ at all three structural levels:
1. *Finite-Horizon Colorings:* Governed identically by $2$-adic cylinder periodicity (`[P1]`), rendering Van der Waerden lengths and $k$-AP supersaturation blind to global convergence vs. divergence.
2. *Global Colorings & Preimage Trees:* Stopping-time parity and prime-free basin colorings match random Rado densities ($\tilde{\rho} \approx 1.00$), non-Rado transition avoidance holds unconditionally for every functional graph ($\chi(G_T) \le 3$, `[P2c]`), and inverse trees exhibit the exact same $D=1 \to D=2$ 3-AP phase transition across all odd non-Wieferich $q \ge 3$ (`[P3]`).
3. *Real Cycle Parity Vectors:* Binary cyclic Schur counts and odd-$L$ binary 3-AP densities are algebraically locked to $(L, k_1)$ (`[P4]`), while higher-order cyclic AP, additive-quartet, and Fourier-cube Schur invariants show zero separation between real $3x+d$ cycles and random cyclic bridges $\mathcal{G}(L,S)$ (`[R4]`).

### Verdict

**Continent `C400` (Test `427`) — CLOSED AS NEGATIVE BARRIER (LANDMARK 400 CONTINENTS MILESTONE).**
Additive Ramsey theory (Van der Waerden / Szemerédi AP thresholds, Brauer APs, Robertson–Zeilberger Schur density, Rado partition regularity, Hindman finite sums, Behrend / 3-AP orbit packing, and cyclic additive-Ramsey cycle invariants) establishes **five proved structural theorems (`[P1]`–`[P5]`)** and **four refutations (`[R1]`–`[R4]`)**, demonstrating that partition-regularity and monochromatic AP invariants do not yield a global obstruction to nontrivial $3x+1$ cycles or divergent orbits. **0 LOC Lean** (fast-kill negative barrier; no formalization warranted).

### Reproducibility

All computations are implemented in four self-contained C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and orchestrated by `replay.sh` (`inst1_vdw.c`, `inst2_rado.c`, `inst3_hindman.c`, `inst4_atlas.c`). Every binary executes deterministically under `ulimit -v 240000` and `timeout 12s`; full build and verification replay completes with exit code `0` in **`8.51s`** wall-clock time.
