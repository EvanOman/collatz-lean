# Wave 184A — C401 (Information Geometry & Fisher–Rao Riemannian Statistical Manifolds) & C402 (Smith & Hermite Normal Forms, Lattice Determinants & Elementary Divisors) (Tests 428–429)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #167`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C401` in `1.23 s`, `C402` in `9.88 s`).

---

# Wave 184A-A — Continent C401 (Test 428): Information Geometry & Fisher–Rao Riemannian Statistical Manifolds

**Scope:** Attack the Collatz conjecture (`3x+1`, odd-accelerated Syracuse `T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}`, generalized `qx+d` families `3x-1`, `3x+5`, `5x+1`, `7x+1`, and the primitive real-cycle atlas across odd `|d| <= 199`, `L >= 5`, plus `5x+1` and `7x+1`) via four orthogonal Riemannian information-geometry instruments: (1) Fisher–Rao geodesics, tortuosity, and spherical turning angles on $2$-adic and finite-window simplexes; (2) Amari $(\pm 1)$-dual-flat projections, generalized Pythagorean decompositions, and Efron statistical curvature $\gamma_{\mathrm{Efron}}$; (3) Amari–Chentsov cubic skewness tensors $T_{ijk}$, Levi-Civita scalar curvature $R(\theta)$, Amari $\alpha$-divergences, and odd-prime quotient-kernel spherical embeddings; (4) a rotation-invariant real-cycle Fisher–Rao and Amari projection atlas tested against exact matched null ensembles.
**Epistemic Tags:** `[P]` proved theorem, `[C]` exact C11 computation, `[R]` refuted hypothesis, `[H]` heuristic. **Lean LOC:** 0 (fast-kill negative-barrier phase).

---

## Executive Summary & Structural Verdict

Information geometry produces **seven exact closed-form theorems `[P]`** on Collatz statistical manifolds—including exact right-to-obtuse spherical turning angles, a sharp carry-chain $e$-flatness dichotomy isolating $q=3$, exact constant spherical curvature $K \equiv +1/4$ on the 2D tilted-geometric valuation manifold, and a closed-form Bhattacharyya Gram spectrum for odd-prime quotient kernels—**yet yields ZERO global obstruction to nontrivial `3x+1` cycles or divergent orbits.** Four independent structural barriers explain why:

1. **Exact $2$-Adic Permutation-Isometry Barrier `[P]`:** For every precision $k \ge 2$ and all odd $(q, d)$, the $2$-adic Syracuse Markov kernels $P_k^{(q,d)}$ are permutation-conjugate on $\mathcal{O}_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$, forcing identical Fisher–Rao arc-length multisets, tortuosities, and turning angles across `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1`.
2. **Exact Odd-Prime Quotient Invariance Barrier `[P]`:** Whenever $p \nmid q$, the $p$ rows of $P_p^{(q,d)}$ form the exact same point configuration on $S^{p-1}(2)$ up to permutation, independent of $(q, d)$.
3. **Exact Involution Cancellation `[P]`:** Transposition $P \mapsto P^T$ is a measure-preserving coordinate involution, so $D^{(+\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) - D^{(-\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) \equiv 0$ identically for every cycle $\mathbf{v}$ and every $\alpha \in \mathbb{R}$.
4. **Empirical Real-Cycle Indistinguishability `[C][R]`:** Across all 212 primitive `3x+d` cycles ($|d| \le 199$, $L \ge 5$), every rotation-invariant Fisher–Rao, Amari Pythagorean, time-reversal, and $\alpha$-skewness statistic matches exact uniform $\mathrm{Geom}(1/2)$ cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$ in both Stratum A and Stratum B (all Stouffer $|Z| \le 1.28$).

---

## 1. Fisher–Rao Geodesics, Tortuosity & Finite-Window Scaling

### 1(a). Exact $2$-Adic Syracuse Fisher–Rao Trajectory Curves (`k = 4, 5, 6, 7`)

Embed the $t$-step distribution $\gamma_t = P_k^{(t)}(x_0, \cdot)$ on $\mathcal{O}_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$) into the positive orthant of the Fisher–Rao sphere $S^{N-1}(2)$ (constant sectional curvature $K = +1/4$) via $u_t = 2\sqrt{\gamma_t}$. The geodesic distance is $d_{\mathrm{FR}}(P, Q) = 2\arccos(\mathrm{BC}(P, Q))$ with $\mathrm{BC}(P, Q) = \sum \sqrt{p_i q_i}$, arc length $L_{\mathrm{FR}}(\gamma) = \sum_{t=0}^{\tau-1} d_{\mathrm{FR}}(\gamma_t, \gamma_{t+1})$, tortuosity $\mathcal{T} = L_{\mathrm{FR}}(\gamma)/d_{\mathrm{FR}}(\gamma_0, U_k)$, and interior turning angle at $u_t$ between incoming tangent $T_{\mathrm{in}} = (\cos\theta_{t-1} u_t - u_{t-1})/(2\sin\theta_{t-1})$ and outgoing tangent $T_{\mathrm{out}} = (u_{t+1} - \cos\theta_t u_t)/(2\sin\theta_t)$:
$$\cos\psi_t = \langle T_{\mathrm{in}}(u_t), T_{\mathrm{out}}(u_t) \rangle = \frac{\cos\theta_{t-1}\cos\theta_t - \mathrm{BC}(\gamma_{t-1}, \gamma_{t+1})}{\sin\theta_{t-1}\sin\theta_t}.$$

- **Theorem P1 (Cylinder Collapse & Non-Positive Turning Curvature) `[P]`:** For every odd $(q, d)$, $k \ge 2$, and $x_0 \in \mathcal{O}_k$:
  1. Pushforward of Haar measure on $x_0 + 2^k\mathbb{Z}_2$ under $T_{q,d}^t$ is uniform on a cylinder $x_t + 2^{r_t}\mathbb{Z}_2$ ($r_t = \max(1, k - \sum_{j<t} v_j)$), so $\gamma_t$ is strictly uniform on a coset $A_t \subset \mathcal{O}_k$ of size $2^{s_t}$ ($s_t = k - r_t$) and reaches exact equilibrium $U_k$ at $\tau(x_0) \sim 1 + \mathrm{Bin}(k-2, 1/2)$ ($\mathbb{E}[\tau] = k/2$).
  2. Since $r_{t+1} \le r_t$, either $A_t \subset A_{t+1}$ ($d_{\mathrm{FR}} = 2\arccos(2^{-\Delta s_t/2})$) or $A_t \cap A_{t+1} = \emptyset$ ($d_{\mathrm{FR}} = \pi$).
  3. Checking all four inclusion pairs for $(A_{t-1}, A_t, A_{t+1})$ gives **$\cos\psi_t \le 0$ ($\psi_t \ge \pi/2$)** at every interior vertex: nested chains yield $\mathrm{BC}_{t-1,t+1} = \cos\theta_{t-1}\cos\theta_t \implies \cos\psi_t = 0$ (exact $\pi/2$ turn), while disjoint transitions give $\cos\psi_t = -\mathrm{BC}_{t-1,t+1}/\sin\theta_t \le 0$. Along the unique $2$-adic fixed point $x_* \equiv -d(q-2)^{-1} \pmod{2^k}$, nested cosets yield $\cos\psi_t \equiv 0$ and $L_{\mathrm{FR}}(x_*) = (k-1)\pi/2$; its $2^{k-1}$-shift $x_* + 2^{k-1}$ attains $\max_{x_0} L_{\mathrm{FR}} = (2k-3)\pi/2$.
- **Theorem P2 (Complete $(q, d)$-Isomorphism & Universal Mean Arc-Length Barrier) `[P]`:** The $2$-adic valuation-encoding map $\Psi_{q,d}: \mathbb{Z}_2^\times \to \{0,1\}^{\mathbb{N}}$ is a $2$-adic isometry conjugating $T_{q,d}$ to the $(q,d)$-independent valuation-block shift. Thus $\Psi_{q_2,d_2}^{-1}\circ\Psi_{q_1,d_1} \bmod 2^k$ is an exact permutation conjugacy $P_k^{(q_1,d_1)} \cong P_k^{(q_2,d_2)}$—an isometry of $S^{N-1}(2)$. Every Fisher–Rao curve invariant has the **exact same multiset** across all odd $(q, d)$ (refuting `R1` `[R]`), with exact mean arc length
  $$\mathbb{E}_{x_0}[L_{\mathrm{FR}}(\gamma)] = \sum_{m=1}^{k-2} 2^{-m}\cdot 2\arccos(2^{-m/2}) + 2^{-(k-2)}\cdot 2\arccos(2^{-(k-1)/2}) + \pi\left(\frac{k}{2}-1\right) - \sum_{s=0}^{k-3} w_s 2^{-(k-1-s)} \sum_{m=1}^{k-2-s}\bigl(\pi - 2\arccos(2^{-m/2})\bigr),$$
  where $w_0 = 1$, $w_s = 1/2$ ($s \ge 1$), giving $\mathbb{E}[L_{\mathrm{FR}}] = \frac{\pi}{2}k + O(1)$ and mean tortuosity $\mathbb{E}[\mathcal{T}] \sim k/2$.

| $k$ | $N$ | $\mathbb{E}[L_{\mathrm{FR}}]$ `[C]` | Formula Err | $\min L_{\mathrm{FR}}$ | $\max L_{\mathrm{FR}}$ | $d_{\mathrm{FR}}(\delta_{x_0}, U_k)$ | Mean Tortuosity | $\max\cos\psi_t$ | $\min\cos\psi_t$ | All-5 Multiset Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 8 | 4.531705 | `8.88e-16` | 2.418858 | 7.853982 | 2.418858 | 1.873489 | `2.22e-16` | `-0.707107` | `0.00e+00` |
| 5 | 16 | 6.084503 | `8.88e-16` | 2.636232 | 10.995574 | 2.636232 | 2.308030 | `2.22e-16` | `-0.707107` | `0.00e+00` |
| 6 | 32 | 7.648878 | `8.88e-16` | 2.786171 | 14.137167 | 2.786171 | 2.745300 | `6.66e-16` | `-0.707107` | `0.00e+00` |
| 7 | 64 | 9.217394 | `3.55e-15` | 2.890937 | 17.278760 | 2.890937 | 3.188376 | `6.66e-16` | `-0.707107` | `0.00e+00` |

### 1(b). Exact Finite-Window Fisher–Rao Scaling on $[1, 2^k - 1]$

- **Theorem P3 (Exact Dyadic-Resonance Fisher–Rao Law) `[P]`:** For odd $q \ge 3$, odd $d$ with $\gcd(q, d) = 1$, and $2^k > |d|$, $Q_k(q, d)(v) = 2^{-v}$ identically for $1 \le v \le k-1$, while the unique $x_* \in [1, 2^k-1]$ with $qx_* + d = c_k 2^k$ ($c_k \in \{1, \dots, q-1\}$, $c_k \equiv d\cdot 2^{-k} \pmod q$) concentrates mass $2^{-(k-1)}$ on $v_* = k + \Delta_k$ where $\Delta_k = v_2(c_k)$. Therefore
  $$d_{\mathrm{FR}}\bigl(Q_k(q, d), \, \mathrm{Geom}(1/2)\bigr) = 2\arccos\Bigl(1 - \bigl(1 - 2^{-(\Delta_k+1)/2}\bigr) 2^{-(k-1)}\Bigr) = 4\sqrt{1 - 2^{-(\Delta_k+1)/2}}\cdot 2^{-k/2} + O(2^{-3k/2}),$$
  strictly periodic in $k$ with period $\mathrm{ord}_q(2)$ and amplitude $A(\Delta_k) \in [2.164784, 4)$.

| Family | $\mathrm{ord}_q(2)$ | Periodic $\Delta_k$ Pattern | $k=16$: $d_{\mathrm{FR}}$ `[C]` | $k=16$: $2^{k/2}d_{\mathrm{FR}}$ | $k=17$: $d_{\mathrm{FR}}$ `[C]` | $k=17$: $2^{k/2}d_{\mathrm{FR}}$ | $k=18$: $d_{\mathrm{FR}}$ `[C]` | $k=18$: $2^{k/2}d_{\mathrm{FR}}$ | Formula Err ($k=4..18$) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 2 | $(0, 1)$ | 0.008456195 | 2.164786 | 0.007812505 | 2.828429 | 0.004228095 | 2.164785 | `0.00e+00` |
| `3x-1` | 2 | $(1, 0)$ | 0.011048558 | 2.828431 | 0.005979431 | 2.164785 | 0.005524273 | 2.828428 | `0.00e+00` |
| `3x+5` | 2 | $(1, 0)$ | 0.011048558 | 2.828431 | 0.005979431 | 2.164785 | 0.005524273 | 2.828428 | `0.00e+00` |
| `5x+1` | 4 | $(0, 0, 2, 1)$ | 0.008456195 | 2.164786 | 0.005979431 | 2.164785 | 0.006281401 | 3.216077 | `0.00e+00` |
| `7x+1` | 3 | $(0, 2, 1)$ | 0.012562818 | 3.216081 | 0.007812505 | 2.828429 | 0.004228095 | 2.164785 | `0.00e+00` |

**Hypothesis R2 refuted `[R]`:** every $(q, d)$ converges at the universal Hellinger rate $\Theta(2^{-k/2})$ with purely arithmetic period-$\mathrm{ord}_q(2)$ modulation and zero dynamical discrimination.

---

## 2. Amari Dual-Flat Projections, Pythagorean Theorem & Efron Curvature

### 2(a). Exact Amari Generalized Pythagorean Theorem (`m`- and `e`-Projections)

- **`m`-Projection onto $e$-Flat Independence Manifolds `[C]`:** On empirical 2-step valuation bigrams $P(v_0, v_1)$ over $\{1,2,3,4,5,6+\}$ on $[1, 2^{16}-1]$, the 3-tier nested orthogonal chain $P \xrightarrow{m} p_1\otimes p_2 \xrightarrow{m} \bar\pi\otimes\bar\pi \xrightarrow{m} P_{\mathrm{Geom}}^{\otimes 2}$ ($\bar\pi = \frac{1}{2}(p_1+p_2)$),
  $$D_{\mathrm{KL}}(P \| P_{\mathrm{Geom}}^{\otimes 2}) = D_{\mathrm{KL}}(P \| p_1\otimes p_2) + D_{\mathrm{KL}}(p_1\otimes p_2 \| \bar\pi\otimes\bar\pi) + D_{\mathrm{KL}}(\bar\pi\otimes\bar\pi \| P_{\mathrm{Geom}}^{\otimes 2}),$$
  holds across all five families with max residual **`3.304e-18`** (`3x+1`: $1.635\times 10^{-6} = 1.583\times 10^{-6} + 2.6\times 10^{-8} + 2.6\times 10^{-8}$; `5x+1`: $5.91\times 10^{-7}$; `7x+1`: $1.399\times 10^{-6}$).
- **`e`-Projection onto $m$-Flat Fixed-Drift Hyperplanes `[P][C]`:** Projecting $Q_0 = \mathrm{Geom}(1/2)$ onto $\mathcal{M}_{\log_2 q} = \{R : \mathbb{E}_R[V] = \log_2 q\}$ gives the exact Esscher/Cramér tilt $Q^* = \mathrm{Geom}(p^*(q))$ with $p^*(q) = 1/\log_2 q$, $\theta^*(q) = \ln(2(1-p^*))$, and $D_{\mathrm{KL}}(Q^* \| Q_0) = \ln(2p^*) + \frac{1-p^*}{p^*}\ln(2(1-p^*))$ (`q=3`: $0.054979473$ nats; `q=5`: $0.022389219$ nats; `q=7`: $0.117747487$ nats). Tested against non-geometric $v=1$-biased laws $R \in \mathcal{M}_{\log_2 q}$, $D_{\mathrm{KL}}(R \| Q_0) = D_{\mathrm{KL}}(R \| Q^*) + D_{\mathrm{KL}}(Q^* \| Q_0)$ holds with max residual **`1.388e-16`**.

### 2(b). Exact Efron Statistical Curvature $\gamma_{\mathrm{Efron}}$ & Cramér–Rao Second-Order Loss $\frac{1}{2}\gamma_{\mathrm{Efron}}^2$

For a 1-parameter model $t \mapsto p(\cdot; t)$, Efron's curvature $\gamma_{\mathrm{Efron}}^2 = \| \nabla^{(e)}_{\dot\gamma}\dot\gamma \|_\perp^2 / \|\dot\gamma\|_g^4 = (I\,\mathrm{Var}(\ddot\ell) - \mathbb{E}[\dot\ell\,\ddot\ell]^2)/I^3$ vanishes iff the curve is an $e$-geodesic (1D exponential family). Exact analytical jet differentiation (zero finite-difference error) establishes:

- **Theorem P4 (Carry-Chain $e$-Flatness Dichotomy & Universal Bit-Biased Fisher Ceiling) `[P]`:**
  1. For the multiplication-by-$q$ carry Markov chain $c_{j+1} = \lfloor(c_j + q b_{j+1})/2\rfloor$ with $b_j \stackrel{\mathrm{iid}}{\sim} \mathrm{Bern}(p)$, the stationary law $\pi_{\mathrm{carry}}^{(3)}(p) = \frac{1}{1-p+p^2}((1-p)^2, p(1-p), p^2)$ satisfies $\ln\pi_c = c\ln\frac{p}{1-p} - \psi(p)$ and is **exact $e$-flat** ($\gamma_{\mathrm{Efron}} \equiv 0$), whereas for all odd $q \ge 5$, $\pi_{\mathrm{carry}}^{(q)}(p)$ is **strictly curved** ($\gamma_{\mathrm{Efron}} > 0$; at $p=1/2$, $\gamma_{\mathrm{Efron}}^{(5)} = 4/17$).
  2. For the bit-biased valuation-absorption law $P_{\mathrm{val}}^{(q,d)}(v; p) = p^{h(v)}(1-p)^{v-h(v)}$ ($h(v)$ = Hamming weight of the unique $v$-bit prefix giving $v_2(qx+d)=v$), $\ddot\ell(v; 1/2) = -4v$ is **independent of $(q, d)$**. Hence for **every** odd $(q, d)$:
     $$I_{q,d}(1/2) \equiv 8, \qquad \gamma_{\mathrm{Efron}}^{(q,d)}(1/2)^2 = \frac{1}{2} - \frac{\bigl(\mathbb{E}_{\mathrm{Geom}(1/2)}[V(2h_{q,d}(V)-V)]\bigr)^2}{8} \in \left[0, \, \frac{1}{2}\right].$$
     By exact bit-complement symmetry ($h_{3,-1}(v) = v - h_{3,1}(v)$), both `3x+1` and `3x-1` attain **$\gamma_{\mathrm{Efron}}(1/2) = 2/3$** (efficiency loss $2/9$).

| Curved Model Family | Parameter / Map | $I(\cdot)$ `[C]` | $\gamma_{\mathrm{Efron}}$ `[C]` | Loss $\frac{1}{2}\gamma_{\mathrm{Efron}}^2$ | Exact Structure |
|---|---|---:|---:|---:|---|
| Carry chain $\pi_{\mathrm{carry}}^{(q)}(p=1/2)$ | $q = 3$ | 10.666667 | **0.000000** | 0.000000 | Exact $e$-flat ($\gamma^2 < 10^{-16}$) `[P]` |
| Carry chain $\pi_{\mathrm{carry}}^{(q)}(p=1/2)$ | $q = 5$ | 12.088889 | **0.235294** | 0.027682 | Exact $4/17$ (`544/45` Fisher) `[C]` |
| Carry chain $\pi_{\mathrm{carry}}^{(q)}(p=1/2)$ | $q = 7$ | 12.874636 | **0.501206** | 0.125604 | Strictly curved `[C]` |
| Carry chain $\pi_{\mathrm{carry}}^{(q)}(p=1/2)$ | $q = 9$ | 13.496599 | **0.467464** | 0.109261 | Strictly curved `[C]` |
| Bit-biased $P_{\mathrm{val}}^{(q,d)}(p=1/2)$ | `3x+1`, `3x-1` | 8.000000 | **0.666667** | 0.222222 | Exact $2/3$ (err `1.11e-16`) `[P]` |
| Bit-biased $P_{\mathrm{val}}^{(q,d)}(p=1/2)$ | `3x+5` | 8.000000 | **0.527046** | 0.138889 | Exact $\sqrt{5/18}$ `[C]` |
| Bit-biased $P_{\mathrm{val}}^{(q,d)}(p=1/2)$ | `5x+1` | 8.000000 | **0.692820** | 0.240000 | Exact $2\sqrt{3}/5$ (near $1/\sqrt{2}$) `[C]` |
| Bit-biased $P_{\mathrm{val}}^{(q,d)}(p=1/2)$ | `7x+1` | 8.000000 | **0.494872** | 0.122449 | Exact $2\sqrt{3}/7$ `[C]` |
| Escape curve $P_{\mathrm{esc}}(q) \propto \frac{2^{-v}}{1+2^v/q}$ | $q = 3$ / $5$ / $7$ | `1.69e-3`/`7.09e-4`/`3.68e-4` | **1.1257 / 1.2731 / 1.3828** | 0.6336 / 0.8103 / 0.9561 | Smoothly monotone; no $q=3$ jump `[C]` |

Notice that while $q=3$ has $e$-flat carry equilibrium, `3x+1` and `3x-1` share the exact same carry chain and bit-biased curvature $\gamma_{\mathrm{Efron}}(1/2) = 2/3$—giving zero discrimination between cycle-free and cycle-bearing $q=3$ maps.

---

## 3. Amari $\alpha$-Divergences, Cubic Tensor $T_{ijk}$, Scalar Curvature & Odd-Prime Kernels

### 3(a). Exact Geometry of the 2D Tilted-Geometric Exponential Family

On $p(v; \theta_1, \theta_2) = \exp(\theta_1 v + \theta_2 \mathbf{1}_{v=1} - \psi(\theta_1, \theta_2))$ ($\theta_1 < 0, \theta_2 \in \mathbb{R}$), the Fisher metric is $g_{ij} = \partial_i\partial_j\psi$, the Amari–Chentsov tensor is $T_{ijk} = \partial_i\partial_j\partial_k\psi$, the Levi-Civita Christoffel symbols are $\Gamma_{ij,k}^{(0)} = \Gamma_{ij,k}^{(+1)} + \frac{1}{2}T_{ijk} = \frac{1}{2}T_{ijk}$ (Amari convention $\Gamma^{(\alpha)} = \Gamma^{(0)} - \frac{\alpha}{2}T$), and the exact Riemann curvature is $R_{1212} = \frac{1}{4}g^{ab}(T_{12a}T_{21b} - T_{11a}T_{22b})$.

- **Theorem P5 (Warped-Suspension Spherical Isometry & Cramér $\chi^2$-Pole) `[P]`:** In orthogonal parameters $(p_1, r) = (p(1), e^{\theta_1})$, the Fisher metric diagonalizes to $ds^2 = \frac{dp_1^2}{p_1(1-p_1)} + (1-p_1)\frac{dr^2}{r(1-r)^2}$. Substituting $p_1 = \cos^2(\phi/2)$ and $\rho = 2\,\mathrm{artanh}(\sqrt{r})$ yields the exact radius-2 spherical metric $ds^2 = d\phi^2 + \sin^2(\phi/2)\,d\rho^2$. Hence Gaussian and scalar curvatures are **identically constant everywhere**:
  $$K(\theta_1, \theta_2) \equiv +\frac{1}{4}, \qquad R(\theta_1, \theta_2) \equiv +\frac{1}{2} \qquad \forall (\theta_1, \theta_2) \in (-\infty, 0) \times \mathbb{R}.$$
  This **refutes `R3` `[R]`** (no hyperbolic or sign-changing curvature transition exists), even though the non-Riemannian skewness norm $\|T\|_g^2 = g^{ia}g^{jb}g^{kc}T_{ijk}T_{abc}$ varies sharply across landmarks. Moreover, the `3x+1` martingale Cramér instanton $\mathrm{Geom}(3/4)$ ($\mathbb{E}[3\cdot 2^{-V}]=1$) sits **precisely on the Pearson $\chi^2$-divergence pole** $D^{(+3)}(\mathrm{Geom}(3/4) \| \mathrm{Geom}(1/2)) = +\infty$ because $(1/2)^2/(1/4) = 1$.

| Landmark / Model $P$ | $\mathbb{E}[V]$ | $p(1)$ | $\|T\|_g^2$ `[C]` | $K(\theta)$ `[C]` | $D^{(-3)}$ | $D^{(-1)}=\mathrm{KL}$ | $D^{(0)}=4H^2$ | $D^{(+1)}$ | $D^{(+3)}$ | $D^{(+1)}-D^{(-1)}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathrm{Geom}(1/2)$ | 2.0000 | 0.5000 | 12.0000 | 0.250000 | 0 | 0 | 0 | 0 | 0 | 0 |
| $\mathrm{Geom}(1/\log_2 3)$ | 1.5850 | 0.6309 | 19.1835 | 0.250000 | 0.047123 | 0.054979 | 0.061441 | 0.071035 | 0.114094 | `+0.016055` |
| $\mathrm{Geom}(3/4)$ Cramér | 1.3333 | 0.7500 | 35.3333 | 0.250000 | 0.142857 | 0.174416 | 0.210840 | 0.287682 | $+\infty$ | `+0.113266` |
| $\mathrm{Geom}(1/\log_2 5)$ | 2.3219 | 0.4307 | 9.9459 | 0.250000 | 0.027325 | 0.022389 | 0.020730 | 0.019410 | 0.017472 | `-0.002979` |
| $\mathrm{Geom}(1/\log_2 7)$ | 2.8074 | 0.3562 | 8.5398 | 0.250000 | 0.241742 | 0.117747 | 0.098166 | 0.086327 | 0.073701 | `-0.031421` |
| `3x-1` $L=7$ Cycle MLE | 1.5714 | 0.7143 | 24.1500 | 0.250000 | — | — | — | — | — | — |

Max $|K(\theta) - 1/4|$ across all 8 evaluated landmarks: **`5.274e-16`**. The Amari $\alpha$-duality asymmetry $D^{(+\alpha)} - D^{(-\alpha)}$ flips sign across the drift threshold $q = 4$ (positive for contracting $q=3$, negative for escaping $q=5, 7$). On empirical trajectories ($x_0 \in [3, 10001]$, $M=8$ states), `5x+1` and `7x+1` escape rapidly to $2$-adic uniformity ($D^{(-1)} \approx 1.8\times 10^{-4}$, $|\mathrm{Asym}(1)| \approx 10^{-6}$), while `3x-1` and `3x+5` trap in small cycles ($D^{(-1)} = 0.0240, 0.0322$) and `3x+1` stops at $1$ ($D^{(-1)} = 0.0050$).

### 3(b). Exact Fisher–Rao Geometry of Odd-Prime Quotient Kernels $P_p^{(q, d)}$

- **Theorem P6 (Odd-Prime Quotient-Kernel Spherical Spectrum & $(q, d)$-Invariance Barrier) `[P]`:** For odd prime $p$ and any $(q, d)$ with $p \nmid q$, the bijection $x \mapsto qx+d \pmod p$ makes the row geometry of $P_p^{(q,d)}$ **100% invariant in $(q, d)$**: one isolated pole $\delta_0$ (at distance $\pi$ from all others) plus $c_p = (p-1)/r_p$ mutually orthogonal cyclic $r_p$-simplices ($r_p = \mathrm{ord}_p(2)$), with exact intra-coset Bhattacharyya overlap and Gram eigenvalues
  $$\mathrm{BC}_p(s) = \frac{2^{(r_p-s)/2} + 2^{s/2}}{2^{r_p/2} + 1}, \qquad \lambda_m(p) = \frac{2^{r_p/2} - 1}{(2^{r_p/2} + 1)\bigl(3 - 2\sqrt{2}\cos(2\pi m / r_p)\bigr)} \quad (0 \le m < r_p).$$

| Prime $p$ | $r_p$ | $c_p$ | Scope | $\mathrm{diam}_{\mathrm{FR}}$ `[C]` | Mean Pairwise $d_{\mathrm{FR}}$ | $\lambda_{\max}$ | $\lambda_2$ | $\lambda_{\min}$ | Formula Err | $(q, d)$-Inv Err |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 7 | 3 | 2 | `3x+1, 3x-1, 3x+5, 5x+1` | $\pi$ (3.141593) | 2.512266 | 2.783612 | 2.783612 | 0.108194 | `3.55e-15` | `0.00e+00` |
| 7 | 3 | 2 | `7x+1` (degenerate $p \mid q$) | 0.000000 | 0.000000 | 7.000000 | 0.000000 | 0.000000 | — | degenerate |
| 11 | 10 | 1 | All 5 families ($p \nmid q$) | $\pi$ (3.141593) | 2.274998 | 5.475189 | 1.319829 | 0.161175 | `5.33e-15` | `0.00e+00` |
| 13 | 12 | 1 | All 5 families ($p \nmid q$) | $\pi$ (3.141593) | 2.386199 | 5.649091 | 1.760604 | 0.166294 | `5.33e-15` | `0.00e+00` |
| 17 | 8 | 2 | All 5 families ($p \nmid q$) | $\pi$ (3.141593) | 2.613933 | 5.142730 | 5.142730 | 0.151388 | `5.33e-15` | `0.00e+00` |
| 19 | 18 | 1 | All 5 families ($p \nmid q$) | $\pi$ (3.141593) | 2.611308 | 5.805704 | 2.911318 | 0.170904 | `6.22e-15` | `8.88e-16` |

**Hypothesis R4 refuted `[R]`:** for every $p \nmid q$, quotient-kernel Fisher–Rao geometry is strictly blind to $(q, d)$.

---

## 4. Real-Cycle Fisher–Rao, Amari Pythagorean & $\alpha$-Asymmetry Atlas

Exhaustive scanning of odd $x \in [1, 10^5]$ across all odd $|d| \le 199$ ($\gcd(3, d)=1$) recovers **212 primitive `3x+d` cycles ($L \ge 5$, $\max L = 80$)**—92 in Stratum A ($x_{\min} < |d|$) and 120 in Stratum B ($x_{\min} \ge |d|$)—plus all 3 known primitive cycles of `5x+1` ($x_{\min} \in \{1, 13, 17\}$, $L \in \{2, 3, 3\}$, none with $L \ge 5$ up to $x \le 10^6$) and 0 non-fixed cycles of `7x+1` (only the fixed point $x=1$).

- **Theorem P7 (Time-Reversal $\alpha$-Cancellation & Negative-$d$ Stratum-A Emptiness) `[P]`:**
  1. Because transposition $P \mapsto P^T$ is a measure-preserving coordinate involution, $D^{(+\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) = D^{(-\alpha)}(P_{\mathbf{v}}^T \| P_{\mathbf{v}}) = D^{(-\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T)$, so **$D^{(+\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) - D^{(-\alpha)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) \equiv 0$ identically** for every cycle $\mathbf{v}$ and every $\alpha \in \mathbb{R}$ (even under symmetric smoothing). This **refutes `R5` `[R]`** identically. True time-reversal asymmetry is measured instead by $d_{\mathrm{FR}}(P_{\mathbf{v}}, P_{\mathbf{v}}^T)$, governed on $\{1,2,3+\}$ by the single net cyclic vorticity $J(\mathbf{v}) = n_{12}-n_{21} = n_{23}-n_{32} = n_{31}-n_{13}$ ($J \neq 0$ in 59.8% of Stratum A and 38.3% of Stratum B cycles); non-canceling cubic skewness is measured by $\Delta_{1/2}(P_{\mathbf{v}} \| P_{\mathrm{Geom}}^{\otimes 2}) = D^{(+1/2)} - D^{(-1/2)}$ (always finite without smoothing).
  2. For $d < 0$, any positive odd cycle satisfies $(3x_{\min} + d)/2 \ge x_{\min} \implies x_{\min} \ge |d|$, so Stratum A ($d < 0$) is identically empty ($n = 0$).

Across all 215 cycles, self-tests pass to machine precision: rotation invariance across all $L$ shifts (`max err = 0.000e+00`), Amari Pythagorean identity (`max err = 4.441e-16`), and involution cancellation (`max err = 1.187e-15` unsmoothed $\alpha=\pm 1/2$; `4.441e-16` smoothed $\alpha=\pm 1$). Testing against $M_{\mathrm{null}} = 500$ exact uniform $\mathrm{Geom}(1/2)$ cyclic bridges $\mathcal{G}(L, S)$ and $500$ multiset permutations $\mathcal{P}(\mathbf{v})$ per cycle yields **complete null agreement across every metric and every stratum (`[C][R]`, refuting `R6`)**:

| Information-Geometric Invariant | Stratum ($n$) | Mean Obs | $\Delta$ vs $\mathcal{G}(L,S)$ | $Z_{\mathrm{Stouf}}$ ($\mathcal{G}$) | $\Delta$ vs $\mathcal{P}(\mathbf{v})$ | $Z_{\mathrm{Stouf}}$ ($\mathcal{P}$) |
|---|---|---:|---:|---:|---:|---:|
| $d_{\mathrm{FR}}(P_{\mathbf{v}}, P_{\mathrm{Geom}}^{\otimes 2})$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.933 / 1.067 / 1.157 | `-0.021` / `+0.001` / `+0.012` | `-1.04` / `+0.01` / `+0.40` | `+0.006` / `-0.014` / `+0.005` | `+0.01` / `-0.59` / `+0.30` |
| $d_{\mathrm{FR}}(P_{\mathbf{v}}, \pi_{\mathbf{v}}\otimes\pi_{\mathbf{v}})$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.716 / 0.651 / 0.675 | `+0.009` / `-0.052` / `-0.006` | `-0.19` / `-1.26` / `+0.15` | `+0.001` / `-0.021` / `+0.009` | `-0.07` / `-0.61` / `+0.37` |
| $\rho_{\mathrm{Pyth}}(\mathbf{v})$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.635 / 0.480 / 0.462 | `+0.025` / `-0.049` / `-0.007` | `+0.88` / `-1.28` / `+0.04` | `-0.002` / `-0.011` / `+0.009` | `+0.01` / `-0.44` / `+0.31` |
| $d_{\mathrm{FR}}(P_{\mathbf{v}}, P_{\mathbf{v}}^T)$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.589 / 0.452 / 0.401 | `+0.008` / `-0.097` / `-0.085` | `-0.46` / `-0.47` / `-1.12` | `-0.007` / `-0.049` / `-0.065` | `-0.37` / `-0.07` / `-0.87` |
| $\Delta_{1/2}(P_{\mathbf{v}} \| P_{\mathrm{Geom}}^{\otimes 2})$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | +0.494 / +0.623 / +0.715 | `-0.011` / `+0.003` / `+0.007` | `-0.63` / `+0.06` / `+0.13` | `+0.016` / `-0.017` / `+0.000` | `-0.14` / `-0.41` / `+0.17` |

The raw difference in $\rho_{\mathrm{Pyth}}$ between Stratum A (`0.635`) and Stratum B (`0.468`) is completely accounted for by the bridge constraint $S/L$: in Stratum A ($x_{\min} < d$), $S/L$ lies closer to $2$, shrinking the marginal KL denominator $D_{\mathrm{KL}}(\pi_{\mathbf{v}}\otimes\pi_{\mathbf{v}} \| P_{\mathrm{Geom}}^{\otimes 2})$, and matched $\mathcal{G}(L, S)$ null bridges reproduce this shift exactly (combined ALL $n=212$: $Z = +0.04$). Individual Stratum B cycles span the entire random-bridge envelope, from exact marginal balance ($d=+11, x_{\min}=13, L=8, S=14$: $\rho_{\mathrm{Pyth}}=1.0000$) and tight i.i.d. mimicry ($d=+29, x_{\min}=7055, L=41, S=65$: $d_{\mathrm{FR}}^{\mathrm{Geom}}=0.4124, d_{\mathrm{FR}}^{\mathrm{iid}}=0.1342, \rho_{\mathrm{Pyth}}=0.1105, d_{\mathrm{FR}}^{\mathrm{rev}}=0$) to high vorticity ($d=-145, x_{\min}=241, L=32$: $d_{\mathrm{FR}}^{\mathrm{rev}}=1.0633$). The three `5x+1` cycles ($L \in \{2, 3, 3\}$) similarly match their null bridges ($d_{\mathrm{FR}}^{\mathrm{rev}} = 0$ identically by $L \le 3$).

---

## Refuted Hypotheses Ledger `[R]`

| ID | Refuted Hypothesis | Decisive Disproof / Evidence |
|---|---|---|
| `R1` | $2$-adic Syracuse Fisher–Rao arc length, tortuosity, or turning angles distinguish `3x+1` from cycle-bearing or escaping `qx+d` maps | **Theorem P2 `[P]`:** Exact permutation-isometry conjugacy $P_k^{(q_1,d_1)} \cong P_k^{(q_2,d_2)}$ forces `0.00e+00` multiset diff across all 5 families (`k=4..7`). |
| `R2` | Finite-window Fisher–Rao convergence on $[1, 2^k-1]$ exhibits a `3x+1`-specific anomaly | **Theorem P3 `[P]`:** Universal $4\sqrt{1-2^{-(\Delta_k+1)/2}}\cdot 2^{-k/2}$ scaling with pure $\mathrm{ord}_q(2)$ periodicity (`0.00e+00` error, `k=4..18`). |
| `R3` | The 2D tilted-geometric valuation manifold $p(v;\theta_1,\theta_2)$ exhibits hyperbolic or sign-changing curvature $K(\theta)$ | **Theorem P5 `[P]`:** Exact warped-suspension spherical isometry forces $K(\theta) \equiv +1/4$, $R(\theta) \equiv +1/2$ everywhere (max err `5.27e-16`). |
| `R4` | Odd-prime quotient-kernel Fisher–Rao embeddings $P_p^{(q,d)}$ separate `3x+1` from other `qx+d` families for $p \nmid q$ | **Theorem P6 `[P]`:** Exact bijection invariance gives identical distances and Gram eigenvalues for all $p \nmid q$ (max err `8.88e-16`). |
| `R5` | Time-reversal $\alpha$-asymmetry $D^{(+1)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T) - D^{(-1)}(P_{\mathbf{v}} \| P_{\mathbf{v}}^T)$ detects cycle non-reversibility | **Theorem P7 `[P]`:** Coordinate-involution symmetry forces exact cancellation $\equiv 0$ for every cycle and every $\alpha \in \mathbb{R}$ (`4.44e-16`). |
| `R6` | Real primitive `3x+d` cycles depart from matched random cyclic bridges $\mathcal{G}(L,S)$ or permutations $\mathcal{P}(\mathbf{v})$ on Fisher–Rao or Amari invariants | **Atlas `[C]`:** All 5 rotation-invariant metrics are statistically null across 212 primitive cycles in Strata A and B (all $|Z_{\mathrm{Stouffer}}| \le 1.28$). |

---

## Verdict

**ELIMINATION FILTER TEST 428 (`C401`): ELIMINATED (Clean Negative Barrier; 0 LOC Lean).**
Riemannian information geometry (Fisher–Rao geodesics, Amari dual-flat projections, Efron curvature, Amari–Chentsov skewness tensors, and $\alpha$-divergences) **cannot yield a global obstruction** to nontrivial `3x+1` cycles or divergent trajectories:
- Local $2$-adic and odd-prime Markov manifolds are **rigorously blind** to $(q, d)$ by exact permutation-isometry conjugacy (Theorems P2, P6), while finite-window valuation laws follow a universal periodic $\Theta(2^{-k/2})$ dyadic-resonance law (Theorem P3).
- Parametric valuation manifolds either collapse to constant spherical geometry ($K \equiv +1/4$, Theorem P5) or yield smooth, cycle-blind curvature profiles shared by `3x+1` and `3x-1` (Theorem P4), while time-reversal $\alpha$-asymmetry cancels identically by involution symmetry (Theorem P7).
- Globally, primitive real `3x+d` cycles sit squarely inside the Fisher–Rao and Amari Pythagorean envelope of random $\mathrm{Geom}(1/2)$ cyclic bridges and multiset permutations ($|Z_{\mathrm{Stouffer}}| \le 1.28$ across all 212 cycles and all strata). Any viable obstruction must couple exact integer divisibility ($2^S - 3^L \mid c(\mathbf{v})$) to global Archimedean height rigidity rather than statistical-manifold curvature or bigram divergences.

---

## Reproducibility

All computations are implemented in four standalone ISO C11 programs (`inst1_fisher_rao.c`, `inst2_amari_efron.c`, `inst3_alpha_curvature.c`, `inst4_cycle_atlas.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary. Deterministic SplitMix64 seed `0xC40120260428ULL` reproduces all 500-draw matched null tables bit-for-bit. Full build + verification run exits `0` in **1.230s**.

---

# Wave 184A-B — Continent C402 (Test 429): Smith & Hermite Normal Forms, Lattice Determinants & Elementary Divisors of Collatz Matrices

- **Scope:** Elimination Filter **Test 429** (Published Continent **C402**; fast-kill exact C11 verification, `0` LOC Lean).
- **Epistemic Tags:** `[P]` proved theorem, `[C]` exact/certified computation, `[R]` refuted hypothesis, `[H]` heuristic.
- **Target Systems:** Generalized odd-accelerated Syracuse maps $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ across `3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1` (plus $q \in \{9, \dots, 25\}$ for $2$-adic and Mealy carry operators), odd-modulus Collatz functional graphs on $\mathbb{Z}/M\mathbb{Z}$, and the exhaustive primitive positive odd cycle atlas of `3x+d` (odd $|d| \le 199$, $x_{\min} \le 5\times 10^5$, `261` cycles, `212` with $L \ge 5$) plus `5x+1` and `7x+1` (`4` cycles; `265` total).
- **Independent Replay Verification:** Four strict C11 binaries (`p1_cycle_matrix`, `p2_modular_graphs`, `p3_2adic_carry_snf`, `p4_cycle_atlas_snf`) sharing a self-contained exact arbitrary-precision `BigInt` (`snf_hnf.h`) + Bareiss determinant + Kannan–Bachem HNF + Iliopoulos modulo-$2|\det|$ SNF + exact $p$-adic local SNF engine, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and executed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0` in **`9.66 s`** total wall time, `0` discrepancies).
- **Gate-0 Verdict:** **NEGATIVE — COMPLETE INTEGRAL LINEAR-ALGEBRA STRUCTURAL BARRIER (`[P][C][R]`).** Across four orthogonal integral-matrix families, we prove `11` exact SNF/HNF theorems `[P]` and refute `4` candidate obstructions `[R]`. Every Collatz cycle matrix has universally cyclic SNF (`diag(1,...,1,|2^S-q^L|)`); its augmented SNF `[M(v) | -1]` is a pure Rosetta re-encoding of the classical Böhm–Sontag divisibility equation; every $2$-adic Syracuse transfer matrix $M_k(q,d)$, resolvent $2^{k-1}I - M_k(q,d)$, multi-step power $2^{k-1}P_k^t$, and Gram matrix $M_k^T M_k$ is permutation-conjugate across **all** odd $(q,d)$ (yielding exact universal palindromic $2$-primary SNF); odd-modulus functional-graph SNF is blind to modular wrap-around ghost cycles (`3x+1 mod 19`); and every rotation-invariant circulant SNF and Row-HNF geometric invariant collapses onto matched $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ nulls in the $3x+1$-like Stratum B (`max |Z| = 1.64` across all `120` Stratum B cycles).

---

## Pillar 1: Exact SNF, Row HNF, Unimodular Certificates & Augmented Torsion of $M_{\mathrm{cyc}}(\mathbf{v})$

For a parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 2$, $S = \sum_{t=0}^{L-1} v_t$, odd $q \ge 3$), the Syracuse cycle equations $2^{v_t} y_t - q y_{t-1} = d$ (where $y_t = x_{(t+1)\bmod L}$) form the linear system $M(\mathbf{v})\mathbf{y} = d\mathbf{1}$ with $(M(\mathbf{v}))_{t,t} = 2^{v_t}$, $(M(\mathbf{v}))_{t,(t-1)\bmod L} = -q$, and $0$ elsewhere. Let $D = 2^S - q^L$ and $C(\mathbf{v}) = \sum_{k=0}^{L-1} q^{L-1-k} 2^{\sum_{j=0}^{k-1} v_j}$.

### Exact Theorems `[P]`

1. **Theorem 1.1 (Universal Cyclic SNF of $M(\mathbf{v})$) `[P]`:** For every $L \ge 2$, every odd $q \ge 1$, and every $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$, $\det M(\mathbf{v}) = 2^S - q^L = D$ and the $(L-1)$-th determinantal divisor satisfies $\Delta_{L-1}(M(\mathbf{v})) = 1$. Consequently,
   $$\mathrm{SNF}(M(\mathbf{v})) = \mathrm{diag}\big(\underbrace{1, 1, \dots, 1}_{L-1},\; |2^S - q^L|\big), \qquad \mathbb{Z}^L / M(\mathbf{v})\mathbb{Z}^L \cong \mathbb{Z} / |2^S - q^L|\mathbb{Z}.$$
   *Proof:* Leibniz expansion has exactly two nonzero permutations: the identity (product $2^S$, sign $+1$) and the $L$-cycle $(0, 1, \dots, L-1)$ (product $(-q)^L$, sign $(-1)^{L-1}$), giving $\det M(\mathbf{v}) = 2^S - q^L$. Deleting row $0$ and column $0$ leaves a lower-triangular $(L-1)\times(L-1)$ minor with determinant $2^{S - v_0}$; deleting row $0$ and column $L-1$ leaves an upper-triangular minor with determinant $(-q)^{L-1}$. Since $q$ is odd, $\gcd(2^{S - v_0}, q^{L-1}) = 1$, forcing $\Delta_{L-1}(M(\mathbf{v})) = 1$. $\square$

2. **Theorem 1.2 (Exact Row HNF & Unimodular Cycle-Sum Multiplier) `[P]`:** The canonical upper-triangular Row Hermite Normal Form $H_{\mathrm{row}} = U_H M(\mathbf{v})$ ($U_H \in \mathrm{GL}_L(\mathbb{Z})$, $h_{ii} > 0$, $0 \le h_{ij} < h_{jj}$ for $i < j$) has the exact closed form
   $$H_{\mathrm{row}}(M(\mathbf{v})) = \begin{pmatrix} I_{L-1} & \mathbf{c}(\mathbf{v}) \\ \mathbf{0}^T & |D| \end{pmatrix}, \qquad c_i(\mathbf{v}) \equiv -q^{i+1} 2^{-\sum_{j=0}^i v_j} \pmod{|D|} \quad (0 \le i \le L-2),$$
   with exact row-HNF orthogonality defect $\delta_{\mathrm{HNF}}^{\mathrm{row}}(M(\mathbf{v})) = \sqrt{1 + \sum_{i=0}^{L-2}(c_i/|D|)^2} \in [1, \sqrt{L})$. Moreover, the last row of the unimodular multiplier $U_H$ is **identically** the signed Böhm–Sontag cycle-sum weight vector:
   $$(U_H)_{L-1, k} = \operatorname{sgn}(D)\, q^{L-1-k} 2^{\sum_{j=0}^{k-1} v_j} \qquad (0 \le k \le L-1).$$
   *Proof:* The first $L-1$ columns of $M(\mathbf{v})$ have $(L-1)\times(L-1)$ minors $2^{S - v_{L-1}}$ (deleting row $L-1$) and $(-q)^{L-1}$ (deleting row $0$), whose gcd is $1$. Thus $\prod_{i=0}^{L-2} h_{ii} = 1$, forcing $h_{ii} = 1$ ($i \le L-2$), $h_{ij} = 0$ ($0 \le i < j \le L-2$), and $h_{L-1, L-1} = |D|$. Any $\mathbf{z} \in \mathbb{Z}^L$ with $M(\mathbf{v})\mathbf{z} \equiv \mathbf{0} \pmod{|D|}$ satisfies $z_i \equiv q^{i+1} 2^{-\sum_{j \le i} v_j} z_{L-1} \pmod{|D|}$, and simultaneously $H_{\mathrm{row}}\mathbf{z} \equiv \mathbf{0} \pmod{|D|} \iff z_i \equiv -c_i z_{L-1} \pmod{|D|}$, uniquely fixing $c_i$. Finally, the last row $\mathbf{u}^T$ of $U_H$ satisfies $M(\mathbf{v})^T \mathbf{u} = |D|\mathbf{e}_{L-1}$, whose unique integer solution is $u_k = \operatorname{sgn}(D) q^{L-1-k} 2^{\sum_{j<k} v_j}$. $\square$

3. **Theorem 1.3 (Exact Augmented SNF & Cycle-Realizability Rosetta) `[P]`:** For $M_{\mathrm{aug}}(\mathbf{v}) = [M(\mathbf{v}) \mid -\mathbf{1}] \in \mathbb{Z}^{L \times (L+1)}$,
   $$\mathrm{SNF}(M_{\mathrm{aug}}(\mathbf{v})) = \begin{bmatrix} I_{L-1} & \mathbf{0} & \mathbf{0} \\ \mathbf{0}^T & g(\mathbf{v}) & 0 \end{bmatrix}, \qquad g(\mathbf{v}) := \gcd\big(|2^S - q^L|,\; C(\mathbf{v})\big).$$
   The minimal positive modulus $|d_{\min}(\mathbf{v})|$ for which $M(\mathbf{v})\mathbf{y} = d\mathbf{1}$ admits an integer solution is the exact cokernel torsion order of $\mathbf{1}$:
   $$|d_{\min}(\mathbf{v})| = \operatorname{ord}_{\mathbb{Z}^L/M(\mathbf{v})\mathbb{Z}^L}(\mathbf{1}) = \frac{|2^S - q^L|}{s_L(M_{\mathrm{aug}}(\mathbf{v}))}.$$
   In particular, $\mathbf{v}$ realizes a $3x+1$ integer cycle iff $s_L(M_{\mathrm{aug}}(\mathbf{v})) = |2^S - 3^L|$, and $\ker_{\mathbb{Z}}(M_{\mathrm{aug}}(\mathbf{v})) = \mathbb{Z} \cdot (\mathbf{y}^*, d^*)$ is a rank-$1$ integer lattice spanned by the primitive cycle vector $d^* = D/g(\mathbf{v})$, $y_t^* = C(\mathrm{rot}_{t+1}(\mathbf{v}))/g(\mathbf{v})$.
   *Proof:* Left-multiplying $M_{\mathrm{aug}}(\mathbf{v})$ by $U_H \in \mathrm{GL}_L(\mathbb{Z})$ gives $[I_{L-1} \mid \mathbf{c} \mid -\mathbf{b}]$ in the top $L-1$ rows and $[\mathbf{0}^T \mid |D| \mid -\operatorname{sgn}(D)\mathbf{u}^T\mathbf{1}] = [\mathbf{0}^T \mid |D| \mid -\operatorname{sgn}(D)C(\mathbf{v})]$ in row $L-1$. Column elimination against $I_{L-1}$ clears $\mathbf{c}$ and $-\mathbf{b}$, leaving Euclidean column reduction on $(|D|, -\operatorname{sgn}(D)C(\mathbf{v})) \to (\gcd(|D|, C(\mathbf{v})), 0)$. $\square$

4. **Corollary 1.4 (Multi-Step Condensation Rigidity vs Multi-Cycle Non-Cyclicity) `[P]`:** Grouping $m \mid L$ consecutive steps yields an $(L/m)\times(L/m)$ condensed cycle matrix $M^{(m)}(\mathbf{v})$ with diagonal $2^{V_k}$ and subdiagonal $-q^m$, which still has $\gcd(2, q^m) = 1 \implies \mathrm{SNF}(M^{(m)}(\mathbf{v})) = \mathrm{diag}(1, \dots, 1, |2^S - q^L|)$ (refuting non-cyclic SNF emergence under step-condensation `[R]`). Non-cyclic cokernels appear only in direct sums $M(\mathbf{v}_1) \oplus M(\mathbf{v}_2)$ when $\gcd(|D_1|, |D_2|) > 1$, where the last two invariant factors are $(\gcd(|D_1|, |D_2|), \mathrm{lcm}(|D_1|, |D_2|))$.

### Exact BigInt Unimodular Verification (`p1_cycle_matrix`, `0.009 s`) `[C]`

Every test case below verified exact matrix identities $U M V = S$, $|\det U| = |\det V| = 1$, $U_H M = H_{\mathrm{row}}$, $|\det U_H| = 1$, exact match of $(U_H)_{L-1,\cdot}$ to cycle-sum weights, exact match of $H_{\mathrm{row}}$ column $L-1$ to $c_i(\mathbf{v})$, and exact $\mathrm{SNF}([M(\mathbf{v}) \mid -\mathbf{1}]) = \mathrm{diag}(1^{L-1}, g(\mathbf{v}))$: **17/17** named cases + **50/50** random parity vectors ($L \in [2, 11]$, $q \in \{3, 5, 7\}$) with **`0` discrepancies**.

| Cycle / Vector | $q$ | $L$ | $S$ | $D = 2^S - q^L$ | $g = s_L(M_{\mathrm{aug}})$ | $|d_{\min}|$ | $\delta_{\mathrm{HNF}}^{\mathrm{row}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` ($x=5$) | 3 | 2 | 3 | $-1$ | $1$ | $1$ | $1.0000$ |
| `3x-1` ($x=17$) | 3 | 7 | 11 | $-139$ | $139$ | $1$ | $1.7180$ |
| `3x+5` ($x=19$) | 3 | 3 | 5 | $5$ | $1$ | $5$ | $1.2961$ |
| `3x+5` ($x=187$) | 3 | 17 | 27 | $5077565$ | $1015513$ | $5$ | $2.4393$ |
| `3x+11` ($x=13$) | 3 | 8 | 14 | $9823$ | $893$ | $11$ | $1.9332$ |
| `3x+23` ($x=11$) | 3 | 2 | 5 | $23$ | $1$ | $23$ | $1.1707$ |
| `5x+1` ($x=13$) | 5 | 3 | 7 | $3$ | $3$ | $1$ | $1.3744$ |
| `5x+1` ($x=17$) | 5 | 3 | 7 | $3$ | $3$ | $1$ | $1.3744$ |
| `rand_3` ($L=8$) | 3 | 8 | 13 | $1631$ | $1$ | $1631$ | $1.9830$ |
| `rand_3` ($L=10$) | 3 | 10 | 17 | $72023$ | $7$ | $10289$ | $2.1140$ |
| `rand_5` ($L=7$) | 5 | 7 | 16 | $-12589$ | $1$ | $12589$ | $1.6885$ |

- Multi-step check `[C]`: 2-step condensed $M^{(2)}$ ($L=6 \to 3, S=10, q=3$) gives $\mathrm{SNF} = \mathrm{diag}(1, 1, 295)$; disjoint 2-cycle $M(\mathbf{v}_1) \oplus M(\mathbf{v}_2)$ ($D_1 = 5, D_2 = -115$) gives last two invariant factors $(5, 115)$.

---

## Pillar 2: Odd-Modulus Collatz Functional Graphs & Exact Resolvent SNF

For an odd modulus $M$, the modular Collatz functional graph $f_{q,d,M}: \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/M\mathbb{Z}$ maps even $x \in [0, M-1]$ to $x/2$ and odd $x$ to $((qx+d)\cdot 2^{-1}) \bmod M$, with adjacency matrix $A_{ij} = \mathbf{1}_{f(i)=j}$. Any functional graph on $N$ vertices decomposes into $c = c_{\mathrm{odd}} + c_{\mathrm{even}}$ unicyclic components with cycle lengths $\ell_1, \dots, \ell_c$ and a directed forest $T$ of $|T| = N - \sum \ell_r$ non-cycle vertices.

### Exact Theorems `[P]`

5. **Theorem 2.1 (Universal Functional-Graph SNF of $I - A$, $I + A$, $A$, and $A^T A$) `[P]`:** For **every** functional graph $f: V \to V$ on $N$ vertices with $c = c_{\mathrm{odd}} + c_{\mathrm{even}}$ components, image size $m = |f(V)|$, and vertex in-degrees $d_v = |f^{-1}(v)|$:
   1. $\mathrm{SNF}(I - A) = \mathrm{diag}(1^{N-c},\; 0^c)$ — **zero finite torsion ever** (`[R]` refutes nontrivial torsion in $I - A$ for any Collatz modular functional graph).
   2. $\mathrm{SNF}(I + A) = \mathrm{diag}(1^{N-c},\; 2^{c_{\mathrm{odd}}},\; 0^{c_{\mathrm{even}}})$ — pure binary torsion counting odd cycles.
   3. $\mathrm{SNF}(A) = \mathrm{diag}(1^m,\; 0^{N-m})$ and $\mathrm{SNF}(A^T A) = \mathrm{SNF}(\mathrm{diag}(d_1, \dots, d_N))$. When $\gcd(q, M) = 1$, $f_{q,d,M}$ is at most $2$-to-$1$ ($d_v \in \{0, 1, 2\}$), so $A^T A$ has only $\{1, 2, 0\}$ invariant factors; odd prime torsion in $A^T A$ arises only when $\gcd(q, M) > 1$.
   *Proof:* Top-down unimodular elimination of forest leaves produces unit pivots $1$ for every tree vertex, reducing $I \pm A$ to $\bigoplus_{r=1}^c (I_{\ell_r} \pm C_{\ell_r})$, where $\Delta_{\ell_r - 1} = 1$, $\det(I_{\ell_r} - C_{\ell_r}) = 0$, and $\det(I_{\ell_r} + C_{\ell_r}) = 1 - (-1)^{\ell_r} \in \{0, 2\}$. $(A^T A)_{uv} = \sum_i A_{iu} A_{iw} = d_u \delta_{uw}$ is diagonal. $\square$

6. **Theorem 2.2 (Exact Functional-Graph Resolvent SNF = Cycle-CRT $\oplus$ Tree-Jordan Partition) `[P]`:** For **every** functional graph $f: V \to V$ and **every** integer $k \ge 2$, let $\lambda = (\lambda_1 \ge \dots \ge \lambda_m)$ be the conjugate partition of the tree-height profile $\lambda'_t = |\{u \in T : \mathrm{height}_T(u) = t - 1\}|$ ($t \ge 1$). Then the exact cokernel of the integer resolvent $k I - A$ decomposes canonically as
   $$\mathrm{coker}(k I - A) \;\cong\; \bigoplus_{r=1}^{c} \mathbb{Z}/(k^{\ell_r} - 1)\mathbb{Z} \;\oplus\; \bigoplus_{j=1}^{m} \mathbb{Z}/k^{\lambda_j}\mathbb{Z}.$$
   *Proof:* On each component $r$, $kI - A_r = \begin{pmatrix} kI_{T_r} - N_r & -B_r \\ 0 & kI_{\ell_r} - C_{\ell_r} \end{pmatrix}$ where $N_r$ is the nilpotent tree adjacency matrix. Since $\gcd(k, k^{\ell_r} - 1) = 1$, localization at $p \nmid k$ makes $kI_{T_r} - N_r \in \mathrm{GL}_{|T_r|}(\mathbb{Z}_p)$ (leaving cyclic $\mathbb{Z}_p / (k^{\ell_r} - 1)\mathbb{Z}_p$), while localization at $p \mid k$ makes $kI_{\ell_r} - C_{\ell_r} \in \mathrm{GL}_{\ell_r}(\mathbb{Z}_p)$ (leaving $kI_{T_r} - N_r$). A greedy heavy-path post-order change of basis over $\mathbb{Z}$ (unit-triangular in $\mathrm{GL}_{|T_r|}(\mathbb{Z})$) puts any directed forest matrix $N_r$ into exact integer Jordan Normal Form $\bigoplus_j J_{\lambda_j}(0)$ with $\mathrm{rank}(N_r^t) = |\{u \in T_r : \mathrm{height}(u) \ge t\}|$, giving $\lambda'_t = |\{u : \mathrm{height}(u) = t-1\}|$ and $\mathrm{SNF}(kI_{\lambda_j} - J_{\lambda_j}(0)) = \mathrm{diag}(1^{\lambda_j - 1}, k^{\lambda_j})$. $\square$

### Exact Verification (`p2_modular_graphs`, `0.046 s`) `[C]`

Verified with **`0` discrepancies** across **65/65** Collatz modular graphs (`9` primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$ + `4` composites $M \in \{15, 21, 25, 27\}$ across all `5` maps, for $k \in \{2, 3, 5\}$) plus **50/50** random functional graphs (`115/115` total):

| Map & Modulus | $c$ (odd, even) | Cycle lengths | $|T|$ | Tree-Jordan $\lambda$ | Exact nontriv $\mathrm{SNF}(2I - A)$ |
|---|---:|---|---:|---|---|
| `3x+1 mod 5` | 2 (1, 1) | `(1, 2)` | 2 | `(1, 1)` | `[2, 6]` |
| `3x-1 mod 5` | 2 (2, 0) | `(1, 1)` | 3 | `(3)` | `[8]` |
| `3x+5 mod 5` | 2 (2, 0) | `(1, 3)` | 1 | `(1)` | `[14]` |
| `3x+1 mod 11` | 2 (1, 1) | `(1, 2)` | 8 | `(5, 1, 1, 1)` | `[2, 2, 2, 96]` |
| `3x-1 mod 11` | 3 (3, 0) | `(1, 1, 3)` | 6 | `(4, 1, 1)` | `[2, 2, 112]` |
| `3x+5 mod 11` | 3 (2, 1) | `(1, 3, 2)` | 5 | `(3, 1, 1)` | `[2, 2, 168]` |
| `5x+1 mod 11` | 3 (3, 0) | `(1, 5, 1)` | 4 | `(2, 1, 1)` | `[2, 2, 124]` |
| `3x+1 mod 19` | **3 (2, 1)** | **`(1, 2, 3)`** | 13 | `(6, 3, 1, 1, 1, 1)` | **`[2, 2, 2, 2, 8, 1344]`** |
| `3x+1 mod 31` | 2 (1, 1) | `(1, 2)` | 28 | `(13, 4, 3, 2, 1^6)` | `[2^6, 4, 8, 16, 24576]` |
| `3x+5 mod 15` | 4 (2, 2) | `(1, 3, 2, 2)` | 7 | `(3, 1, 1, 1, 1)` | `[2, 2, 2, 6, 168]` |
| `5x+1 mod 25` | 2 (2, 0) | `(1, 5)` | 19 | `(5, 4, 3, 2, 1^5)` | `[2^5, 4, 8, 16, 992]` |
| `3x+1 mod 27` | 2 (1, 1) | `(1, 2)` | 24 | `(13, 4, 2, 1^5)` | `[2^5, 4, 16, 24576]` |

- **Modular Ghost-Cycle Barrier `[R]`:** At $p = 19$, `3x+1 mod 19` acquires a spurious modular wrap-around $3$-cycle (injecting $2^3 - 1 = 7 \mid 1344$ into $\mathrm{SNF}(2I - A)$), while across all $9$ primes $p \in [5, 31]$ the mean tree fraction of `3x+1` (`0.738`) tracks `3x-1` (`0.707`) and random functional graphs (`0.694`). Odd-modulus functional-graph SNF cannot distinguish global integer cycles from modular wrap-around ghosts.

---

## Pillar 3: Exact Universal SNF of $2$-Adic Syracuse Transfer Operators & Mealy Carry Laplacians

On $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$), the exact Haar-scaled integer Syracuse transfer matrix is $M_k(q, d) = 2^{k-1} P_k(q, d) \in \mathbb{Z}_{\ge 0}^{N \times N}$: for odd $r$, if $v = v_2(qr + d) < k$, row $r$ has $2^v$ entries equal to $2^{k-1-v}$ on the residue coset of $(qr+d)/2^v \bmod 2^{k-v}$; if $v \ge k$, row $r$ is $(1, \dots, 1)$. Every row and column sums to $N = 2^{k-1}$. Its integer resolvent is $R_k(q, d) = 2^{k-1} I_N - M_k(q, d)$. Separately, binary multiplication by odd $q \ge 3$ defines the $q \times q$ Mealy carry-transition matrix $K_q$ with $(K_q)_{c, c'} = |\{b \in \{0, 1\} : \lfloor (qb + c)/2 \rfloor = c'\}|$ and carry Laplacian $L_q = 2 I_q - K_q$.

### Exact Theorems `[P]`

7. **Theorem 3.1 (Lagarias–Bernstein Universal Permutation Conjugacy & Dyadic Haar-Tree SNF of $M_k$) `[P]`:** For **every** $k \ge 2$ and **every** odd $(q, d)$, the $(k-1)$-step parity-itinerary bijection $\Phi_{q,d}^{(k)}: (\mathbb{Z}/2^k\mathbb{Z})^\times \xrightarrow{\sim} \{0, 1\}^{k-1}$ yields a permutation matrix $P_{q,d} \in S_N \subset \mathrm{GL}_N(\mathbb{Z})$ such that
   $$P_{q,d}\, M_k(q, d)\, P_{q,d}^{-1} = M_k^{\mathrm{univ}},$$
   where $M_k^{\mathrm{univ}}$ is the universal binary Haar-tree averaging matrix (rows $0, 1$ are $\mathbf{1}^T$; for $1 \le m \le k-2$ and $0 \le u < 2^m$, row $2^m + u$ is $2^m \mathbf{1}_{[u \cdot 2^{k-1-m},\; (u+1)\cdot 2^{k-1-m})}^T$). Consequently, **every** integral linear-algebra invariant of $M_k(q,d)$, $R_k(q,d)$, $2^{k-1} P_k(q,d)^t$, and $M_k(q,d)^T M_k(q,d)$ is **strictly invariant across all odd $q$ and all odd $d$**, refuting any $(q, d)$-separation at finite $2$-adic depth `[R]`. Furthermore,
   $$\mathrm{SNF}\big(M_k(q, d)\big) = \mathrm{diag}\Big(1,\; 2,\; 4^2,\; 8^4,\; \dots,\; (2^{k-2})^{2^{k-3}},\; 0^{2^{k-2}}\Big),$$
   and for every step $t \in \{1, \dots, k-1\}$, $\mathrm{SNF}(N P_k^t) = \mathrm{SNF}(M_{k+1-t})$ padded with $N - 2^{k-1-t}$ zeros.

8. **Theorem 3.2 (Exact Universal Palindromic SNF of the $2$-Adic Resolvent $R_k = 2^{k-1}I - M_k$) `[P]`:** For **every** $k \ge 2$ and **every** odd $(q, d)$, $\mathrm{SNF}(R_k(q, d))$ is a pure $2$-group cokernel (plus one free $\mathbb{Z}$ factor) with **exact palindromic symmetry** around $2^{k-1}$ and an **empty middle exponent** $e = k-1$:
   $$\mathrm{SNF}\big(2^{k-1} I - M_k(q, d)\big) = \mathrm{diag}\Big(1,\; 2,\; 4^2,\; \dots,\; (2^{k-2})^{2^{k-3}},\; (2^k)^{2^{k-3}},\; (2^{k+1})^{2^{k-4}},\; \dots,\; 2^{2k-3},\; 0\Big),$$
   whose finite exponents pair as $m + (2k - 2 - m) = 2(k-1)$ with exact total valuation $(k-1)(2^{k-1} - 2)$.
   *Proof:* By Theorem 3.1 we work on $M_k^{\mathrm{univ}}$. Columns $2u$ and $2u+1$ of $M_k^{\mathrm{univ}}$ are identical, while $\mathrm{row}_{2i}(M_k^{\mathrm{univ}}) + \mathrm{row}_{2i+1}(M_k^{\mathrm{univ}}) = 2\,\mathrm{row}_i(M_{k-1}^{\mathrm{univ}})$. In the unimodular basis $\mathbf{a}_u = \mathbf{e}_{2u}$, $\mathbf{b}_u = \mathbf{e}_{2u+1} - \mathbf{e}_{2u}$ ($Q \in \mathrm{GL}_N(\mathbb{Z})$),
   $$Q^{-1} R_k^{\mathrm{univ}} Q = \begin{pmatrix} 2 R_{k-1}^{\mathrm{univ}} & 0 \\ -Z_k & N I_{N/2} \end{pmatrix},$$
   where $(Z_k)_{i,j} = (M_k^{\mathrm{univ}})_{2i+1, 2j}$ factors as $Z_k = D_k W_k$ with $D_k = \mathrm{diag}(1, 2, 4^2, \dots, (2^{k-2})^{2^{k-3}})$ and $W_k \in \mathrm{GL}_{N/2}(\mathbb{Z})$ (unit upper-triangular after bit-reversal column permutation). Direct evaluation on dyadic right-child intervals yields the exact integer Schur identity
   $$W_k R_{k-1}^{\mathrm{univ}} = X_k Z_k, \qquad (X_k)_{0,\cdot} = \mathbf{0}^T, \quad (X_k)_{2^{m-1}+u,\cdot} = 2^{k-2-m}(\mathbf{e}_{2^{m-1}+u}^T - \mathbf{e}_u^T) \quad (1 \le m \le k-2,\; 0 \le u < 2^{m-1}).$$
   Hence $2 R_{k-1}^{\mathrm{univ}} W_k^{-1} = 2 W_k^{-1} X_k D_k$ has every column $j$ divisible by $d_j$, so unimodular right-multiplication by $\mathrm{diag}(W_k^{-1}, I)$, clearing $N I_{N/2}$ by adding $(N/d_j)\times\mathrm{col}_j$, and clearing the top-left block against $-D_k$ reduces $Q^{-1} R_k^{\mathrm{univ}} Q$ directly to the block-diagonal direct sum
   $$R_k^{\mathrm{univ}} \;\sim_{\mathrm{SNF}}\; D_k \;\oplus\; \big(2^k W_k^{-1} X_k\big) \;\sim_{\mathrm{SNF}}\; D_k \;\oplus\; 2^k X_k.$$
   Finally, bottom-up column operations ($i = N/2 - 1$ down to $1$: add col $i$ to col $u$) diagonalize $X_k$ directly to $\mathrm{diag}(1^{2^{k-3}}, 2^{2^{k-4}}, \dots, 2^{k-3}, 0)$, so $2^k X_k \sim_{\mathrm{SNF}} \mathrm{diag}((2^k)^{2^{k-3}}, \dots, 2^{2k-3}, 0)$. $\square$

9. **Theorem 3.3 (Universal SNF of the Mealy Carry Matrix $K_q$) `[P]`:** For **every** odd $q \ge 3$, $|\det(K_q)| = 2$ and $\mathrm{SNF}(K_q) = \mathrm{diag}(1^{q-1},\; 2)$.
   *Proof:* Let $h = (q-1)/2$. Then $\mathrm{row}_{2m+1}(K_q) - \mathrm{row}_{2m}(K_q) = \mathbf{e}_{m+h+1} - \mathbf{e}_{m+h}$ and $\mathrm{row}_{2m+2}(K_q) - \mathrm{row}_{2m+1}(K_q) = \mathbf{e}_{m+1} - \mathbf{e}_m$ ($0 \le m \le h-1$) generate the entire zero-sum hyperplane $H_0 = \{\mathbf{z} \in \mathbb{Z}^q : \sum z_i = 0\}$ with unit pivots, while $\mathrm{row}_0(K_q) = \mathbf{e}_0 + \mathbf{e}_h$ has coordinate sum $2$. Thus $\mathrm{rowspan}_{\mathbb{Z}}(K_q) = \{\mathbf{z} \in \mathbb{Z}^q : \sum z_i \equiv 0 \pmod 2\}$, an index-$2$ sublattice of $\mathbb{Z}^q$. $\square$

10. **Theorem 3.4 (Artin-Order / Fermat-Quotient Torsion Theorem for the Carry Laplacian $2I_q - K_q$) `[P]`:** For **every** odd $q \ge 3$, let $\mathcal{O}_2(q)$ denote the orbits of multiplication by $2 \bmod q$ on $\{1, 2, \dots, q-1\}$, with representative $a_O \in O$. Then $\mathrm{coker}(2I_q - K_q) \cong \mathbb{Z} \oplus T(2I_q - K_q)$, where the finite torsion group sits in the exact sequence
    $$0 \longrightarrow T(2I_q - K_q) \longrightarrow \bigoplus_{O \in \mathcal{O}_2(q)} \mathbb{Z}/(2^{|O|} - 1)\mathbb{Z} \xrightarrow{\;\psi\;} \mathbb{Z}/q\mathbb{Z} \longrightarrow 0, \qquad \psi(\mathbf{y}) = \sum_{O} a_O y_O \bmod q.$$
    Consequently:
    - $|T(2I_q - K_q)| = \frac{1}{q} \prod_{O \in \mathcal{O}_2(q)} (2^{|O|} - 1)$.
    - Whenever $2$ is a primitive root mod $q$ ($q \in \{3, 5, 11, 13, 19, \dots\}$), $T(2I_q - K_q)$ is **cyclic** of order equal to the exact Fermat quotient $(2^{q-1} - 1)/q$.
    - **$q = 3$ is the UNIQUE odd integer $q \ge 3$ whose carry Laplacian is torsion-free** ($|T(2I_3 - K_3)| = (2^2 - 1)/3 = 1$).
    *Proof:* Under the surjective difference map $\Delta: \mathbb{Z}^q \to \mathbb{Z}^{q-1}$ ($(\Delta \mathbf{x})_a = x_a - x_{a-1}$, $1 \le a \le q-1$), direct check on even/odd $a$ proves the exact intertwining identity $\Delta(2I_q - K_q) = (2I_{q-1} - P_{\times 2^{-1} \bmod q})\Delta$. Since $\mathbf{1}^T(2I_q - K_q) = \mathbf{0}^T$, $\mathrm{im}(2I_q - K_q) \subseteq H_0 = \{\mathbf{v} : \sum v_i = 0\}$, and $\Delta|_{H_0}$ is injective with image $\Delta(H_0) = \{\mathbf{y} \in \mathbb{Z}^{q-1} : \sum_{a=1}^{q-1} a y_a \equiv 0 \pmod q\}$. Passing to the quotient by $(2I_{q-1} - P_{\times 2^{-1}})\mathbb{Z}^{q-1}$ yields the exact sequence above. $\square$

### Exact Verification (`p3_2adic_carry_snf`, `0.007 s`) `[C]`

- **54/54** exact conjugacy checks $P_{q,d} M_k(q,d) P_{q,d}^{-1} = M_k^{\mathrm{univ}}$ ($k = 2..7$, all $9$ maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1, 9x+1, 11x+1, 13x+1, 15x+1`), **5/5** Schur identities $W_k R_{k-1}^{\mathrm{univ}} = X_k Z_k$ ($k = 3..7$), and **9/9** full BigInt $U A V = S$ certificates ($|\det U| = |\det V| = 1$): **`0` mismatches**.
- **Bonus Discovery (`[C]`):** Although $M_k$ and $R_k$ are pure $2$-group cokernels, the Gram matrix $M_k^T M_k$ acquires universal **odd Mersenne torsion**: $\mathrm{SNF}(M_4^T M_4) = [2, 16, 16, 384, 0^4]$ ($3 \mid 384$) and $\mathrm{SNF}(M_5^T M_5) = [2, 16, 16, 64, 64, 128, 384, 21504, 0^8]$ ($21 = 3 \cdot 7 \mid 21504$) — yet remains strictly $(q,d)$-invariant by Theorem 3.1.

**Table 3A — Exact Universal $2$-Adic SNF Profiles ($k = 2..7$, identical across all $9$ maps):**

| $k$ | $N$ | $\mathrm{SNF}(M_k)$ | $\mathrm{SNF}(R_k = 2^{k-1}I - M_k)$ | $\mathrm{SNF}(N P_k^2)$ |
|---:|---:|---|---|---|
| 2 | 2 | $[1^1, 0^1]$ | $[1^1, 0^1]$ | $[1^1, 0^1]$ |
| 3 | 4 | $[1^1, 2^1, 0^2]$ | $[1^1, 2^1, 2^3, 0^1]$ | $[1^1, 0^3]$ |
| 4 | 8 | $[1^1, 2^1, 2^2(2), 0^4]$ | $[1^1, 2^1, 2^2(2), 2^4(2), 2^5, 0^1]$ | $[1^1, 2^1, 0^6]$ |
| 5 | 16 | $[1^1, 2^1, 2^2(2), 2^3(4), 0^8]$ | $[1^1, 2^1, 2^2(2), 2^3(4), 2^5(4), 2^6(2), 2^7, 0^1]$ | $[1^1, 2^1, 2^2(2), 0^{12}]$ |
| 6 | 32 | $[1^1, 2^1, 2^2(2), 2^3(4), 2^4(8), 0^{16}]$ | $[1^1, 2^1, \dots, 2^4(8), 2^6(8), \dots, 2^9, 0^1]$ | $[1^1, \dots, 2^3(4), 0^{24}]$ |
| 7 | 64 | $[1^1, 2^1, \dots, 2^5(16), 0^{32}]$ | $[1^1, 2^1, \dots, 2^5(16), 2^7(16), \dots, 2^{11}, 0^1]$ | $[1^1, \dots, 2^4(8), 0^{48}]$ |

**Table 3B — Exact Mealy Carry Laplacian Torsion $T(2I_q - K_q)$ (12/12 exact match to $\ker(\psi)$, `0` discrepancies):**

| $q$ | $\times 2 \bmod q$ Orbit Lengths | $|T(2I_q - K_q)|$ | Exact Nontrivial $\mathrm{SNF}(T)$ | Type |
|---:|---|---:|---|---|
| 3 | `(2)` | $1$ | `[trivial]` | Unique torsion-free |
| 5 | `(4)` | $3$ | `[3]` | Cyclic (Fermat quot.) |
| 7 | `(3, 3)` | $7$ | `[7]` | Cyclic |
| 9 | `(6, 2)` | $21$ | `[21]` | Cyclic |
| 11 | `(10)` | $93$ | `[93]` | Cyclic (Fermat quot.) |
| 13 | `(12)` | $315$ | `[315]` | Cyclic (Fermat quot.) |
| 15 | `(4, 4, 2, 4)` | $675$ | `[3, 15, 15]` | Non-cyclic (rank 3) |
| 17 | `(8, 8)` | $3825$ | `[15, 255]` | Non-cyclic (rank 2) |
| 19 | `(18)` | $13797$ | `[13797]` | Cyclic (Fermat quot.) |
| 21 | `(6, 3, 6, 2, 3)` | $27783$ | `[7, 63, 63]` | Non-cyclic (rank 3) |
| 23 | `(11, 11)` | $182183$ | `[89, 2047]` | Non-cyclic (rank 2) |
| 25 | `(20, 4)` | $629145$ | `[3, 209715]` | Non-cyclic (rank 2) |

---

## Pillar 4: Real-Cycle Atlas — Exact Rotation-Invariant Circulant SNF & Row-HNF Geometry

### Exact Cycle Theorems `[P]`

11. **Theorem 4.1 (Exact Bit-Level Rotation & Hankel-Circulant SNF Invariance) `[P]`:** For any cycle parity vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$, define the valuation circulant $C(\mathbf{v})_{ij} = v_{(j-i)\bmod L}$, the binary-indicator circulant $B(\mathbf{v})_{ij} = \mathbf{1}_{v_{(j-i)\bmod L} \ge 2}$, and the valuation Hankel matrix $H(\mathbf{v})_{ij} = v_{(i+j)\bmod L}$. Because cyclic shift and reversal are permutation matrices in $\mathrm{GL}_L(\mathbb{Z})$, $\mathrm{SNF}(C(\mathrm{rot}_r(\mathbf{v}))) = \mathrm{SNF}(C(\mathbf{v})) = \mathrm{SNF}(H(\mathbf{v}))$ and $\mathrm{SNF}(B(\mathrm{rot}_r(\mathbf{v}))) = \mathrm{SNF}(B(\mathbf{v}))$ hold **bit-for-bit identically** for every rotation $r$. Furthermore, for odd $d < 0$, any positive odd cycle of $3x+d$ satisfies $(3x_{\min} - |d|)/2 \ge x_{\min} \implies x_{\min} \ge |d|$, so **Stratum A ($x_{\min} < |d|$) is identically empty for all $d < 0$**.

### Exhaustive Atlas, Certifications & Matched-Null Collapse (`p4_cycle_atlas_snf`, `6.633 s`) `[C]`

- **Exhaustive Census (`|d| <= 199`, $x_{\min} \le 5\times 10^5$):** **261** primitive positive odd `3x+d` cycles (**212** with $L \ge 5$, $\max L = 80$: **92** Stratum A $d>0$, **0** Stratum A $d<0$, **41** Stratum B $d>0$, **79** Stratum B $d<0$) plus **4** primitive cycles in `5x+1` / `7x+1` (**265** total).
- **Exact Self-Tests:**
  - `0`-bit integer rotation invariance across all `265` cycles: **`0` mismatches**.
  - Exact Hankel = Circulant SNF across all `265` cycles: **`0` mismatches**.
  - Floating-point rotation drift: $\max|\Delta \ln|\det C|| = 8.527\times 10^{-14}$, $\max|\Delta \overline{\delta}_{\mathrm{HNF}}| = 6.661\times 10^{-16}$.
  - Exact `BigInt` Bareiss + Iliopoulos mod-$2|\det|$ SNF cross-checks vs $p$-adic SNF: **30/30 passed (`0` discrepancies)**.

**Table 4A — Representative Real-Cycle Exact Circulant SNF & Row-HNF Geometry:**

| Map ($x_{\min}$) | Str | $L$ | $S$ | $\mathrm{rk}(C)$ | $r_2(C)$ | $v_2(C)$ | $r_3(C)$ | $\ln|\det C|$ | $\widetilde{\delta}_{\mathrm{HNF}}$ | $\overline{\mu}_{\mathrm{HNF}}$ | Exact Nontriv $\mathrm{SNF}(C(\mathbf{v}))$ |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `3x-1` (17) | B | 7 | 11 | 7 | 0 | 0 | 0 | 8.70 | 0.9381 | 0.4536 | `[6017]` |
| `3x+11` (13) | B | 8 | 14 | 7 | 0 | 0 | 2 | 6.22 | 0.9696 | 0.4968 | `[3, 21, 0]` |
| `3x+5` (187) | B | 17 | 27 | 17 | 0 | 0 | 1 | 25.09 | 1.0068 | 0.5272 | `[79126761249]` |
| `3x+29` (3811) | B | 41 | 65 | 41 | 0 | 0 | 0 | 73.36 | 1.0679 | 0.5523 | *(exact $p$-adic)* |
| `3x-113` (769) | B | 44 | 69 | 44 | 0 | 0 | 1 | 67.00 | 0.9678 | 0.4773 | *(exact $p$-adic)* |
| `3x+125` (899) | B | 74 | 118 | 74 | 1 | 4 | 0 | 148.66 | 0.9840 | 0.4964 | *(exact $p$-adic)* |
| `3x+143` (7) | A | 80 | 140 | 80 | 2 | 11 | 2 | 175.58 | 1.0144 | 0.5108 | *(exact $p$-adic)* |
| `5x+1` (13) | B | 3 | 7 | 3 | 2 | 4 | 0 | 4.72 | 1.0646 | 0.6667 | `[4, 28]` |
| `5x+1` (17) | B | 3 | 7 | 3 | 2 | 2 | 0 | 3.33 | 1.0646 | 0.6667 | `[2, 14]` |

*(Notice that real primitive cycles realize the full gamut of SNF behaviors: cyclic `[6017]` and `[79126761249]`, rank-deficient non-cyclic `[3, 21, 0]` in `3x+11(13)`, and $2$-primary non-cyclic `[4, 28]` / `[2, 14]` in `5x+1`, refuting any universal cyclicity or full-rank obstruction `[R]`.)*

**Table 4B — Stratified Matched-Null Stouffer $Z$ ($M_{\mathrm{null}} = 200$ per cycle; `3x+d`, $L \ge 5$):**

| Stratum | $N$ | $Z_{\mathcal{P}}(r_2^C)$ | $Z_{\mathcal{P}}(v_2^C)$ | $Z_{\mathcal{P}}(\ln|\det C|)$ | $Z_{\mathcal{P}}(r_2^B)$ | $Z_{\mathcal{P}}(\widetilde{\delta}_{\mathrm{HNF}})$ | $Z_{\mathcal{P}}(\overline{\mu}_{\mathrm{HNF}})$ | $Z_{\mathcal{G}}(r_2^C)$ | $Z_{\mathcal{G}}(v_2^C)$ | $Z_{\mathcal{G}}(\ln|\det C|)$ | $Z_{\mathcal{G}}(r_2^B)$ | $Z_{\mathcal{G}}(\widetilde{\delta}_{\mathrm{HNF}})$ | $Z_{\mathcal{G}}(\overline{\mu}_{\mathrm{HNF}})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **All ($L \ge 5$)** | 212 | $-0.49$ | $+0.39$ | $+1.49$ | $+0.69$ | $+0.06$ | $-0.31$ | $-0.61$ | $-0.15$ | $+2.13$ | $-0.39$ | $-0.31$ | $-0.41$ |
| **Stratum A ($d>0$)** | 92 | $-0.26$ | $+0.17$ | $+0.38$ | $+0.11$ | $+1.28$ | $+1.04$ | $-0.43$ | $-0.18$ | $+1.73$ | $-0.85$ | $+1.14$ | $+1.06$ |
| **Stratum B (all)** | 120 | $-0.42$ | $+0.37$ | $+1.64$ | $+0.83$ | $-1.03$ | $-1.32$ | $-0.43$ | $-0.03$ | $+1.31$ | $+0.22$ | $-1.41$ | $-1.47$ |
| **Stratum B ($d>0$)** | 41 | $-0.05$ | $+0.98$ | $+0.92$ | $+0.72$ | $+0.81$ | $+0.45$ | $+0.30$ | $+1.23$ | $+1.88$ | $+0.07$ | $+0.42$ | $+0.30$ |
| **Stratum B ($d<0$)** | 79 | $-0.48$ | $-0.25$ | $+1.36$ | $+0.50$ | $-1.86$ | $-1.95$ | $-0.75$ | $-0.93$ | $+0.26$ | $+0.22$ | $-2.04$ | $-2.03$ |
| **Stratum B ($L \ge 10$)** | 66 | $-0.24$ | $+0.73$ | $+2.34$ | $+0.76$ | $-0.96$ | $-0.97$ | $-0.21$ | $+0.26$ | $+1.57$ | $-0.65$ | $-1.66$ | $-1.71$ |

- Auxiliary Stratum B (all, $N=120$) Stouffer $Z$ on $(r_3^C, v_2^B)$: $\mathcal{P} = (-0.21, +0.77)$, $\mathcal{G} = (+0.08, +0.22)$.
- Full-rank rate of $C(\mathbf{v})$: Real `193/212 (91.0%)` vs $\mathcal{P}(\mathbf{v})$ `93.0%` vs $\mathcal{G}(L, S)$ `92.7%`.
- **Null Collapse `[C][R]`:** Across all `8` rotation-invariant SNF/HNF observables and both matched nulls ($\mathcal{P}, \mathcal{G}$), Stratum B (`N = 120`) exhibits **`max |Z| = 1.64`** (and `max |Z| = 1.88` in $d > 0$ Stratum B, `2.04` in $d < 0$ Stratum B across $64$ hypothesis tests, dropping to $|Z| \le 1.71$ on $\widetilde{\delta}_{\mathrm{HNF}}, \overline{\mu}_{\mathrm{HNF}}$ at $L \ge 10$). Neither circulant elementary divisors nor Row-HNF orthogonality defects distinguish real Collatz cycles from random parity compositions.

---

## Gate-0 Structural Barrier & Verdict

**Continent C402 (Test 429) Verdict: CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE (0 LOC Lean).**

1. **Cycle-Matrix Cyclicity & Rosetta Equivalence `[P]`:** $\mathrm{SNF}(M(\mathbf{v})) = \mathrm{diag}(1^{L-1}, |2^S - q^L|)$ is blind to $\mathbf{v}$ (even after $m$-step condensation), while $\mathrm{SNF}([M(\mathbf{v}) \mid -\mathbf{1}]) = \mathrm{diag}(1^{L-1}, \gcd(|D|, C(\mathbf{v})))$ and the last row of $U_H$ merely restate the classical Böhm–Sontag divisibility condition with zero relaxation of Collatz rigidity.
2. **$2$-Adic Universal Conjugacy Blindness `[P]`:** By Theorem 3.1, every $2$-adic integer transfer operator $M_k(q, d)$, resolvent $2^{k-1}I - M_k(q, d)$, multi-step power $N P_k^t$, and Gram matrix $M_k^T M_k$ is $\mathrm{GL}_N(\mathbb{Z})$-conjugate across all odd $(q, d)$, producing bit-for-bit identical Smith Normal Forms (including the exact universal palindromic resolvent spectrum of Theorem 3.2) for `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1`.
3. **Odd-Modulus Ghost-Cycle Blindness `[P][R]`:** Theorem 2.1 proves $I - A$ is universally torsion-free and $I + A$ sees only cycle-length parity, while Theorem 2.2 proves $kI - A$ decomposes into Cycle-CRT $\oplus$ Tree-Jordan blocks that cannot separate genuine integer cycles from modular wrap-around ghosts (explicit witness: `3x+1 mod 19`).
4. **Mealy Carry Orthogonality vs Cycle Blindness `[P]`:** Although $q = 3$ is uniquely torsion-free in the Mealy carry Laplacian $2I_q - K_q$ (Theorem 3.4, $|T_3| = 1$), $K_q$ depends only on $q$ and is completely blind to $d$ (`3x+1`, `3x-1`, `3x+5` share the exact same carry matrix $K_3$).
5. **Stratum-B Atlas Null Collapse `[C]`:** Across all `120` primitive Stratum B cycles ($x_{\min} \ge |d|$, $L \ge 5$), exact $2$-adic/$3$-adic circulant SNF invariants (`r2C, v2C, r3C, ln|det C|, r2B, v2B`) and exact BigInt Row-HNF geometry (`delta_HNF, mu_HNF`) collapse completely onto matched $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ nulls (`max |Z| = 1.64`).
