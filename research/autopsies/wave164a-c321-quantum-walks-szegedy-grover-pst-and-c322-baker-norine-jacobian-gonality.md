# Wave 164A — Continent 321 (Discrete & Continuous-Time Quantum Walks: Szegedy Quantized Markov Walks, Grover Localization, 1D Collatz-Coin Floquet/Anderson Spreading & Godsil PST) & Continent 322 (Baker–Norine Discrete Riemann–Roch, Exact Sandpile/Jacobian Groups $\operatorname{Jac}(G)$, Dhar's Burning Algorithm & Divisorial Gonality $\operatorname{dgon}(G)$)

> **Continents `C321–C322`** · **Elimination Filter Tests `348–349`** · **Candidate Dossier `#127`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with exact homological Grover trapping, the three-way spatial quantum transport dichotomy (Period-8 cage vs ballistic delocalization vs $T_{\mathrm{stop}}$ Anderson localization), exact $k=\pi/2$ Floquet flat-band theorem, universal Eulerian even-2-rank halving of Schreier Jacobian cyclicity (`40.85%` vs Wood `79.35%`), $p\mid q$ star-wheel Fibonacci–Lucas formula, and refutation of unit-interval gonality collapse (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 321 (`Test 348` — Quantum Walks: Szegedy, Grover, 1D Collatz-Coin Floquet/Anderson & Godsil PST):**
  - Proves the **Homological Trapping Theorem** ($\dim\ker(U_G - I) = p+2c$, $\dim\ker(U_G + I) = p+2b$, `0/43` mismatches, $>50\%$ Hilbert space trapped), naive directed discriminant rank-4 collapse, cross-map $q_1 q_2 \equiv 4 \pmod p$ duality (`G_11(3,5), G_17(3,7), G_31(5,7)`), and discovers a **unique sporadic order-2 non-affine automorphism** of $\mathcal{G}_{23}(3,d)$ (`7` non-twin SC pairs).
  - Proves the **Three-Way Spatial Transport Dichotomy**: spatial $v_2(6n+4)$ does **not** Anderson-localize (`A1` forms an exact 5-site Period-8 revival cage $U^8 = -I$; `A2/B/C` delocalize ballistically `10x–26x` wider than spatial $\mathrm{Geom}(1/2)$), whereas spatial $T_{\mathrm{stop}}(2n+20001)$ destroys 2-adic periodicity and restores full Anderson localization ($\gamma = -0.043$).
  - Proves the **Exact $k=\pi/2$ Commutativity & Flat-Band Theorem** ($4\mid h$ on odd-$K$ flat bands, `0/8,190` violations; `51/407 = 12.53%` real cycles have exact `__int128` flat bands, incl. `6` Clifford-relation $h>K/2$ cycles); CTQW PST on `326` $K\le 20$ real cycles collapses `100%` to $|C|\le 3$ (`0/326` on $|C|\ge 4$). *(Convention note: `C321`'s non-cograph MSB check tests output-only $\operatorname{rev}_k \circ Q_k$, distinct from `C319`/`C322`'s bit-conjugated $\widetilde{Q}_k = \operatorname{rev}_k \circ Q_k \circ \operatorname{rev}_k$ binary cograph.)*
- **Continent 322 (`Test 349` — Baker–Norine Riemann–Roch, Sandpile/Jacobian Groups $\operatorname{Jac}(G)$ & Divisorial Gonality $\operatorname{dgon}(G)$):**
  - Proves the **Universal Eulerian Even-2-Rank Parity Law** ($r_2(\operatorname{Jac}(\mathcal{G}_p)) \equiv 0 \pmod 2$ identically across `71/71` non-degenerate Schreier graphs), **halving cyclicity from Wood's `79.35%` to `40.85%`** (matching alternating-$\mathbb{F}_2$ `39.68%`); proves exact $p\mid q$ star-wheel $\kappa(\mathcal{G}_p(p,1)) = F_{2L}(L_{2L}-2)^{m-1}$ (`9/9` primes, `0` errors) and verifies `45/45` Abelian sandpile identities $e_{\mathrm{id}}$.
  - Proves the **2-Adic Isometry Binary-Cotree Integral Spectrum Theorem** (`100%` integer Laplacian eigenvalues $\le 2^{k-1}$ and $2^{k-1}$-smooth Jacobian order across `48/48` bit-conjugated MSB Terras graphs $k=3..8$, `0` errors) and verifies Baker–Norine Riemann–Roch across `1,809` divisors (`0` violations).
  - **Double Refutation:** Corrects folklore $\operatorname{dgon}(KG(5,2)) = \operatorname{tw} = 4$ (not `6`, which is genus $g$) and **refutes unit-interval gonality collapse** ($\operatorname{dgon}(P_n^2) = \lfloor(n+1)/2\rfloor$ vs $\omega-1 = 2$, minimal witness $P_5^2$): **`65.71%` (`3,764/5,728`)** of connected 512-bit Collatz $G_{\mathrm{oct}}$ windows ($N=7..10$) and `35.11%` (`46/131`) of connected $K\le 10$ real-cycle $G_{\mathrm{oct}}$ graphs exhibit strict excess $\operatorname{dgon} > \omega - 1$ (up to `+4` on `3x+1`: $\omega=4, \operatorname{dgon}=7$).

---

# Wave 164A-A — Continent 321 (Elimination Filter Test 348): Discrete-Time & Continuous-Time Quantum Walks on Collatz Dynamics

> **Executive Verdict (`[P][C][R][H]`):** Continent 321 opens a 100% virgin quantum-walk domain (`0` prior entries across Continents 1–320 for Szegedy walks, Grover-coined walks, 1D Floquet/Anderson Collatz-coin walks, and Godsil Perfect State Transfer) across four exact C11 verification stages (`p1_szegedy_grover_schreier.c`, `p2_collatz_coin_1d_anderson.c`, `p3_ctqw_pst_godsil.c`, `p4_404_cycles_quantum_walks.c`), compiled under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and replayed end-to-end via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` (`EXIT 0`, `7.90 s` total build+run, `6.00 s` execution, `0` errors, `0 LOC` Lean).
>
> **Core Yield:** **`5` proved exact structural theorems (`[P]`)**, **`4` sharp refutations (`[R]`)**, a sporadic non-affine graph symmetry discovery on $\mathcal{G}_{23}(3, d)$, and a complete `404+3` real-cycle Floquet–Bloch & CTQW PST atlas (`[C]`). **Gate-0 Global Filter Verdict (`[H]`):** **`0` surviving global elimination filters** for nontrivial `3x+1` cycles or divergent orbits; Continent 321 is **CLOSED**.

---

## Summary of Principal Findings

| ID | Result | Tag | Exact Quantitative Evidence |
|---:|---|---|---|
| **321.1** | **Schreier Szegedy–Grover Exact Homological Trapping, Directed Rank-4 Collapse, Bipartite $\cos(\pi j/m)$ Periodicity, & $q_1 q_2 \equiv 4 \pmod p$ Duality** | `[P]` `[C]` | Across all `43` non-degenerate 4-regular $\mathcal{G}_p(q, d)$ ($p \in \{5..31\}$, `5` maps): $\|U^T U - I\|_F = 0.00$, $\|U_{\mathrm{Sz}} - U_G^2\|_F = 0.00$, Szegedy spectral error $\le 2.13 \times 10^{-13}$, Grover $\le 3.89 \times 10^{-15}$, exact zero-float mod-$p$ kernels $\dim\ker(U_G - I) = p + 2c$ and $\dim\ker(U_G + I) = p + 2b$ (`0/43` mismatches, $>50\%$ Hilbert space trapped!). Self-loop trapping pins $\overline{P}_{00}^{\mathrm{dart}} \ge 0.40$ up to $p = 31$ (`12.7x` above $1/p$), driving linear growth $\overline{R}_{\mathrm{dart}} = 2.05 \to 6.54$ vs $O(1)$ uniform-coin $\overline{R}_{\mathrm{unif}} \approx 1.37\text{–}2.31$. Naive directed discriminant collapses to **exact rank `4`** on $\{0, -d, d, 2d\}$ for all $q=3, p \ge 7$ (`0` exceptions), while bipartite double-cover singular values match $|\cos(\pi j / \operatorname{ord}_p(q))|$ to $9.99 \times 10^{-16}$. Proves exact cross-map duality $\mathcal{G}_p(q_1, d_1) \cong \mathcal{G}_p(q_2, d_2)$ whenever $q_1 q_2 \equiv 4 \pmod p$: `(3,5)` at `p=11`, `(3,7)` at `p=17`, `(5,7)` at `p=31` match to $< 6.7 \times 10^{-16}$. |
| **321.2** | **1D Collatz-Coin Spreading & Three-Way Spatial Transport Dichotomy (Refuting Spatial $v_2$ Anderson Localization)** | `[P]` `[C]` `[R]` | Across `5` maps $\times$ `100` unconditioned 1024-bit orbits (`2048`-bit exact arithmetic, `128,000` steps, `0` errors, Hadamard control `0.541203` vs `0.541196`, `0.0013%` err): ALL five temporal Syracuse streams match diffusive i.i.d. $\mathrm{Geom}(1/2)$ ($\gamma \approx 0.50\text{–}0.53$ on `A1, A2, C`; `0.55–0.57` on `B`). **Refutation `[R]`:** Spatial $v_2(6n+4)$ does **NOT** Anderson-localize! On `A1(H/X)`, it forms an **exact 5-site Period-8 revival cage** ($U^8 = -I$, $\max\sigma = 2.000$, $\|U^8|\psi_0\rangle + |\psi_0\rangle\|_2 = 3.14 \times 10^{-16}$); on `A2(H/Ry)`, `B(pi/2^a)`, and `C(PhH)`, 2-adic limit-periodicity drives ballistic/near-ballistic delocalization ($\gamma = 1.000, 0.971, 0.926$; $\sigma(512) = 234.3, 214.4, 93.0$ — `10x–26x` wider than Anderson-localized spatial $\mathrm{Geom}(1/2)$ $\sigma = 9.0, 21.2, 5.8$, and faster than Fibonacci $\gamma = 0.706$). In contrast, spatial $T_{\mathrm{stop}}(2n+20001)$ destroys 2-adic periodicity and **restores full Anderson localization** ($\sigma(512) = 6.70, \gamma = -0.043, \mathrm{PR} = 6.00$). |
| **321.3** | **Double Refutation of MSB-First Terras Cograph/PST, Godsil Twin-Size-$\ge 3$ Kill, & Sporadic $\mathcal{G}_{23}(3, d)$ Symmetry** | `[P]` `[C]` `[R]` | Calibrated on `6/6` PST benchmarks ($P_2, P_3, Q_3, C_4, C_5, P_4$, `0` errs, max Jacobi err $3.57 \times 10^{-14}$). **Refutation `[R]`:** MSB-first $G_{\mathrm{inv}}(\widetilde{Q}_k)$ is **NEVER a cograph** (`0/15`, $k=3..5$), has `0` twins for $k \ge 4$, `0` PST, and `0` FR! Conversely, **LSB-first $G_{\mathrm{inv}}(Q_k)$** is a cograph at $k=3$ (`4/5` maps, $K_2 \vee \overline{K_3}$ or complement), holds all twins at $k=4, 5$, and achieves **exact Fractional Revival** at $t = 2\pi/5$ on `3x+1, 3x+5, 7x+1` (`0/30` Terras graphs have exact PST due to 2-adic parity & twin-size-$\ge 3$ SC kill). Across `43` non-degenerate Schreier graphs: **`0/43` simple graphs** have PST (`F_max` decays `0.9982 -> 0.3775`); ONLY degenerate-break multigraph $\mathcal{G}_5(3, 5)$ (`d=0 mod 5`) has PST (`2` pairs at $\pi/2$). Discovers unique **sporadic order-2 non-affine automorphism** of $\mathcal{G}_{23}(3, d)$ (`7` transpositions, `7` non-twin SC pairs on simple $\mathcal{G}_{23}$, broken by multigraph degeneracy). |
| **321.4** | **Exact $k = \pi/2$ Commutativity & Flat-Band Selection Law + Complete `404+3` Real-Cycle Quantum Atlas** | `[P]` `[C]` `[R]` | Proves $\operatorname{tr} U_w(\pi/2) = 2 i^K \cos(\pi(2K-h)/4)$ for ALL $w \in \{H, X\}^K$, forcing **$4 \mid h$ on every odd-$K$ flat band** and **$\cos\omega_w \equiv \cos(\pi h/4)$ on every even-$K$ flat band** (`0` violations across `8,190` words $K=1..12$). **Refutation `[R]`:** Clifford identity $(XH)^3 = -HX$ generates genuine $h > K/2$ flat bands starting at $K = 7$ (`HHXHXHX`) and $K = 8$ (`HHHXHXHX`), realized by **`6` real Collatz cycles** (`3x-29`, three `3x-139` $K=7$, `3x+209`, `3x+233`)! Across `404+3` real cycles (`__int128` zero-float Laurent test): **`51/407` (`12.53%`)** have exact flat bands (`max K = 14`), while mean $v_{\mathrm{ball}}$ matches matched-multiset shuffles (`0.1433` vs `0.1402` H/X; `0.4277` vs `0.4293` Ry; real-space check $\le 0.344\%$). On $K \le 20$ (`326` cycles): CTQW PST occurs on `71/326` $G_{\mathrm{inv}}(\pi_C)$ and `50/326` $G_{\mathrm{oct}}(C)$, collapsing **100% to $|C| \le 3$** (`8` and `15` nontrivial $P_3$ components at $t_0 = \pi/\sqrt{2}$, **`0/326` on $|C| \ge 4$**). |

---

## Stage 1 — Szegedy Quantized Markov Walks & 4-Regular Grover Localization on $\mathcal{G}_p(q, d)$ (`p1_szegedy_grover_schreier.c`)

For prime $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$ and $p \nmid 2q$, the maps $f_0(x) = x/2 \bmod p$ and $f_1(x) = (qx + d)/2 \bmod p$ are bijections defining the 4-regular Schreier multigraph $\mathcal{G}_p(q, d)$ on $\mathbb{Z}/p\mathbb{Z}$ (faithfully retaining self-loops at $0$ and $-d/(q-2) \bmod p$ plus parallel edges via four labeled darts per vertex). The flip-flop shift $S_{\mathrm{ff}}$ (`|x,0> <-> |f0(x),2>`, `|x,1> <-> |f1(x),3>`) is an exact involution on $\mathbb{C}^{4p}$, defining the Grover walk $U_G = S_{\mathrm{ff}} R_A$ ($R_A = I_p \otimes (\frac{1}{2}J_4 - I_4)$) and exact Szegedy walk $U_{\mathrm{Sz}} = R_B R_A = (S_{\mathrm{ff}} R_A)^2 = U_G^2$ (`0.000e+00` Frobenius error on both unitarity and $U_{\mathrm{Sz}} = U_G^2$ across all `43` non-degenerate cases).

### 1.1 Exact Structural Theorems (`[P]`+`[C]`)

**Theorem 321.1 (Exact Homological Trapping & Linear Dart-Localization Law, `[P]`):**
Let $\mathcal{G}_p(q, d)$ ($p \nmid 2q$) have $c$ connected components and $b$ bipartite components. On the $4p$-dimensional dart space $\mathcal{H} = \mathbb{C}^p \otimes \mathbb{C}^4$:
1. The non-stationary spectrum of $U_G$ is $\{e^{\pm i\arccos\sigma_r}\}$ and of $U_{\mathrm{Sz}}$ is $\{e^{\pm 2i\arccos\sigma_r}\}$ over $\sigma_r \in \mathrm{spec}(P) \setminus \{\pm 1\}$ (verified across `43` cases: max error `3.89e-15` for $U_G$, `2.13e-13` for $U_{\mathrm{Sz}}$).
2. On $(\mathcal{A}+\mathcal{B})^\perp$, $U_G = -S_{\mathrm{ff}}$ splits into the antisymmetric 1st homology / cycle space $H_1(\mathcal{G}_p; \mathbb{C})$ ($\dim = \beta_1 = 2p - p + c = p + c$, eigenvalue $+1$) and the unoriented incidence kernel $\ker(B_{\mathrm{unor}})$ ($\dim = 2p - (p - b) = p + b$, eigenvalue $-1$). Adding the $c$ uniform $+1$ and $b$ alternating $-1$ modes yields exact integer kernel dimensions:
   $$\dim\ker(U_G - I) = p + 2c, \qquad \dim\ker(U_G + I) = p + 2b.$$
   Because $f_0(0) = 0$ creates a self-loop, every connected $\mathcal{G}_p$ has $c=1, b=0$, trapping **$(2p + 2)/(4p) = \frac{1}{2} + \frac{1}{2p} > 50\%$** of Hilbert space in stationary $\lambda = \pm 1$ cycle modes (`0/43` mismatches via exact zero-float Gaussian elimination mod $10^9+7$ and $10^9+9$).
3. **Uniform-Coin vs Single-Dart Dichotomy:** Uniform-coin starts $|x, \psi_u\rangle \in \mathcal{A}$ are orthogonal to $(\mathcal{A}+\mathcal{B})^\perp$, yielding $O(1)$ Cesàro return enhancement $\overline{R}_{\mathrm{unif}} = \sum_x \overline{P}_{xx}^{\mathrm{unif}} \approx 1.37\text{–}2.31$. In contrast, every self-loop vertex carries an exact $+1$-eigenstate $|\ell_0\rangle = \frac{1}{\sqrt{2}}(|0,0\rangle - |0,2\rangle)$ supported 100% on a single vertex, pinning $\overline{P}_{00}^{\mathrm{dart}} \ge 0.40$ as $p \to \infty$ ($\Omega(p)$ enhancement: `12.7x` above $1/31$ at $p=31$) and driving linear global enhancement $\overline{R}_{\mathrm{dart}} \sim 0.173\,p + 1.2$.

**Theorem 321.2 (Naive Directed Discriminant Collapse vs Bipartite Double-Cover Periodicity, `[P]`):**
For the directed Markov chain $P^{\mathrm{dir}} = \frac{1}{2}(M_{f_0} + M_{f_1})$ ($p \nmid 2qd$):
1. **Naive Collapse:** $D^{\mathrm{dir}}_{xy} = \sqrt{P^{\mathrm{dir}}_{xy} P^{\mathrm{dir}}_{yx}}$ vanishes outside 1-cycles ($0$ and $-d/(q-2)$ when $p \nmid q-2$) and directed 2-cycles ($f_0(f_1(x)) = x \iff (q-4)x \equiv -d$; $f_1^2(x)=x$ collapses to a full involution iff $p \mid q+2$). Hence for ALL $q = 3$ and ALL $p \ge 7$ ($p \nmid d$), $D^{\mathrm{dir}}$ collapses to **exact rank `4`** on $\{0, -d, d, 2d\}$ with nonzero eigenvalues $\{\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}\}$ (`0` exceptions); at $p = 5 \mid (3+2)$ and `5x+1` $p = 7 \mid (5+2)$, $f_1$ is an involution (`rank = p`); at `7x+1` $p = 5 \mid (7-2)$, $f_1$ has no fixed point (`rank = 3`).
2. **Bipartite Double-Cover Periodicity:** $(P^{\mathrm{dir}})^T P^{\mathrm{dir}} = \frac{1}{2}I + \frac{1}{4}(M_g + M_g^{-1})$ where $g(x) = f_0^{-1}(f_1(x)) = qx + d \bmod p$ has one fixed point $-d/(q-1)$ and $(p-1)/m$ disjoint cycles of length $m = \operatorname{ord}_p(q)$. Thus its exact singular values are $\sigma = 1$ (mult $1 + \frac{p-1}{m}$) and $|\cos(\pi j / m)|$ ($j = 1..m-1$, mult $\frac{p-1}{m}$ each; verified across all `43` cases to `9.99e-16`), making the bipartite directed Szegedy walk **strictly periodic** with rational eigenphases $e^{\pm 2\pi i j / m}$!

**Theorem 321.3 (Exact Scaling Invariance & $q_1 q_2 \equiv 4 \pmod p$ Cross-Map Duality, `[P]`):**
1. Scaling $x \mapsto d x \bmod p$ yields $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, 1)$ for all $p \nmid 2qd$ (`0` spectral discrepancies across `3x+1, 3x-1, 3x+5`, max diff `1.33e-15`), breaking sharply at `3x+5, p=5` ($c=2, \dim\ker(U_G-I)=9$ vs $7$, $\overline{P}_{00}^{\mathrm{dart}} = 1.000$).
2. Whenever $q_1 q_2 \equiv 4 \pmod p$, $(f_1^{(q_1, d_1)})^{-1}(x) = (q_2 x - 2d_1/q_1)/2 \pmod p$, so rescaling induces an **exact 4-regular multigraph isomorphism** $\mathcal{G}_p(q_1, d_1) \cong \mathcal{G}_p(q_2, d_2)$! Verified across ALL three pairs in our grid: $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$ (`6.66e-16`), $\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$ (`4.44e-16`), and $\mathcal{G}_{31}(5,1) \cong \mathcal{G}_{31}(7,1)$ (`6.66e-16`), while their directed bipartite orders $m = \operatorname{ord}_p(q)$ **separate** (`5x+1` at `p=31`: `m=3` vs `7x+1` at `p=31`: `m=15`)!

### 1.2 Complete `3x+1` ($p=5..31$) & Cross-Map Schreier Szegedy–Grover Table (`[C]`, Cesàro vs $T=4000$ error $\le 3.64 \times 10^{-5}$)

| Map | $p$ | $c, b$ | $\Delta_C$ | $\Delta_Q$ | $\Delta_Q / \Delta_C$ | $\ker(\pm 1)$ | $H_C(1)$ | $T_{\mathrm{pk}}^Q$ ($P_{\mathrm{pk}}$) | $\overline{R}_{\mathrm{unif}}$ | $\overline{R}_{\mathrm{dart}}$ | $\overline{P}_{00}^{\mathrm{dart}}$ | $\mathrm{rk}(D^{\mathrm{dir}})$ | $m=\operatorname{ord}_p(q)$ |
|---|---:|---|---:|---:|---:|---|---:|---|---:|---:|---:|---:|---:|
| `3x+1` | `5` | `1,0` | `0.1547` | `1.1272` | `7.29x` | `7, 5` | `5.44` | `8` (`0.493`) | `1.39` | `2.05` | `0.513` | `5` | `4` |
| `3x+1` | `7` | `1,0` | `0.2145` | `1.3346` | `6.22x` | `9, 7` | `6.85` | `1` (`0.357`) | `1.37` | `2.38` | `0.479` | `4` | `6` |
| `3x+1` | `11` | `1,0` | `0.2727` | `1.5129` | `5.55x` | `13, 11` | `14.98` | `3` (`0.416`) | `1.66` | `3.13` | `0.450` | `4` | `5` |
| `3x+1` | `13` | `1,0` | `0.2058` | `1.3062` | `6.35x` | `15, 13` | `17.38` | `3` (`0.290`) | `1.72` | `3.52` | `0.426` | `4` | `3` |
| `3x+1` | `17` | `1,0` | `0.1970` | `1.2769` | `6.48x` | `19, 17` | `22.68` | `3` (`0.416`) | `1.61` | `4.13` | `0.419` | `4` | `16` |
| `3x+1` | `19` | `1,0` | `0.1754` | `1.2025` | `6.86x` | `21, 19` | `30.49` | `3` (`0.354`) | `1.74` | `4.57` | `0.427` | `4` | `18` |
| `3x+1` | `23` | `1,0` | `0.1928` | `1.2629` | `6.55x` | `25, 23` | `34.63` | `3` (`0.336`) | **`2.11`** | `5.29` | `0.416` | `4` | `11` |
| `3x+1` | `29` | `1,0` | `0.1837` | `1.2317` | `6.70x` | `31, 29` | `43.25` | `3` (`0.364`) | `1.68` | `6.16` | `0.402` | `4` | `28` |
| `3x+1` | `31` | `1,0` | `0.1669` | `1.1721` | `7.02x` | `33, 31` | `47.15` | `4` (`0.361`) | `1.77` | `6.54` | `0.409` | `4` | `30` |
| `3x-1` | `31` | `1,0` | `0.1669` | `1.1721` | `7.02x` | `33, 31` | **`86.32`** | `5` (`0.399`) | `1.77` | `6.54` | `0.409` | `4` | `30` |
| `3x+5` | `5` | **`2,0`** | `0.5000` | `2.0944` | `4.19x` | **`9, 5`** | `—` | `—` | `2.17` | `2.38` | **`1.000`** | `5` | `4` |
| `5x+1` | `7` | `1,0` | `0.1217` | `0.9972` | `8.19x` | `9, 7` | `6.67` | `2` (`0.415`) | `1.57` | `2.63` | `0.499` | **`7`** | `6` |
| `5x+1` | `11` | `1,0` | `0.2727` | `1.5129` | `5.55x` | `13, 11` | `10.68` | `2` (`0.528`) | `1.66` | `3.13` | `0.450` | `4` | `5` |
| `5x+1` | `31` | `1,0` | `0.1961` | `1.2739` | `6.50x` | `33, 31` | `42.31` | `4` (`0.390`) | **`2.31`** | `6.73` | `0.410` | `4` | `3` |
| `7x+1` | `5` | `1,0` | `0.3022` | `1.5969` | `5.28x` | `7, 5` | `3.71` | `1` (`0.500`) | `1.28` | `1.81` | `0.526` | **`3`** | `4` |
| `7x+1` | `17` | `1,0` | `0.1970` | `1.2769` | `6.48x` | `19, 17` | `19.18` | `2` (`0.447`) | `1.61` | `4.13` | `0.419` | `4` | `16` |
| `7x+1` | `31` | `1,0` | `0.1961` | `1.2739` | `6.50x` | `33, 31` | `42.02` | `4` (`0.373`) | **`2.31`** | `6.73` | `0.410` | `4` | `15` |

*Note on $H_C(1)$ asymmetry:* Even though $\mathcal{G}_{31}(3, 1) \cong \mathcal{G}_{31}(3, -1)$, $x = 1$ is the self-loop fixed point $-d$ on `3x-1` (only `2` external incoming edges vs `4` on `3x+1`), nearly doubling classical hitting time (`86.32` vs `47.15`), whereas marked Szegedy search hits $P_{\mathrm{pk}} \approx 0.40$ in just $T_{\mathrm{pk}}^Q = 5$ steps (`17.3x` speedup).

---

## Stage 2 — 1D Collatz-Coin Quantum Walks: Ballistic vs Diffusive vs Anderson Localization (`p2_collatz_coin_1d_anderson.c`)

We evolve $|\psi(t)\rangle \in \ell^2(\mathbb{Z}) \otimes \mathbb{C}^2$ from $|\psi(0)\rangle = |0\rangle \otimes \frac{1}{\sqrt{2}}(|L\rangle + i|R\rangle)$ with norm error $\max |\|\psi(t)\|_2^2 - 1| = 1.13 \times 10^{-13}$ over $T \le 512$ (`< 1e-15/step`). Four coin encodings are tested: `A1(H/X)` ($a=1 \mapsto H, a \ge 2 \mapsto \sigma_x$), `A2(H/Ry)` ($a=1 \mapsto H, a \ge 2 \mapsto R_y(\pi/3)$), `B(pi/2^a)` ($R_y(\pi/2^a)$), and `C(PhH)` ($\mathrm{diag}(1, e^{i\phi a}) H$, $\phi = 2\pi/\varphi$). Periodic Hadamard calibrates to $\sigma(256)/256 = \mathbf{0.541203}$ vs $\sqrt{1 - 1/\sqrt{2}} = 0.541196$ (`0.0013%` error, $\gamma = 0.9997$).

### 2.1 Temporal Syracuse Coin Streams (`100` $\times$ 1024-bit Seeds, 2048-bit Exact, `128,000` Steps, `0` Errors, `[C]`)

| Ensemble ($T=256$, fit $t \in [32,256]$) | `A1(H/X)`: $\gamma$ / $\sigma(256)$ / IPR | `A2(H/Ry)`: $\gamma$ / $\sigma(256)$ / IPR | `B(pi/2^a)`: $\gamma$ / $\sigma(256)$ / IPR | `C(PhH)`: $\gamma$ / $\sigma(256)$ / IPR |
|---|---|---|---|---|
| **Periodic Hadamard** (Control 1) | `1.000` / `138.55` / `0.0133` | — | — | — |
| **Fibonacci Sturmian** (Control 2) | `0.671` / `14.89` / `0.0487` | `0.608` / `24.92` / `0.0731` | `0.847` / `84.01` / `0.0101` | `0.447` / `12.26` / `0.0966` |
| `3x+1` (`100` orbits) | `0.503` / `14.95` / `0.0572` | `0.514` / `21.60` / `0.0392` | `0.569` / `46.12` / `0.0184` | `0.502` / `18.19` / `0.0478` |
| `3x-1` (`100` orbits) | `0.529` / `15.32` / `0.0548` | `0.515` / `20.88` / `0.0406` | `0.551` / `45.07` / `0.0183` | `0.526` / `18.21` / `0.0468` |
| `3x+5` (`100` orbits) | `0.527` / `15.05` / `0.0599` | `0.498` / `20.81` / `0.0408` | `0.564` / `46.25` / `0.0184` | `0.522` / `18.03` / `0.0486` |
| `5x+1` (`100` orbits) | `0.510` / `15.43` / `0.0559` | `0.502` / `20.49` / `0.0409` | `0.572` / `45.62` / `0.0187` | `0.497` / `17.73` / `0.0489` |
| `7x+1` (`100` orbits) | `0.545` / `15.31` / `0.0550` | `0.483` / `20.49` / `0.0429` | `0.560` / `45.32` / `0.0185` | `0.513` / `17.98` / `0.0489` |
| **i.i.d. $\mathrm{Geom}(1/2)$** (Control 3) | `0.532` / `15.00` / `0.0576` | `0.518` / `21.31` / `0.0401` | `0.564` / `45.92` / `0.0181` | `0.516` / `17.79` / `0.0486` |

All five Collatz maps are statistically indistinguishable from temporal i.i.d. $\mathrm{Geom}(1/2)$ diffusive decoherence ($\gamma \approx 0.50\text{–}0.53$, pre-asymptotic `0.56` on `B(pi/2^a)` from ballistic runs at large $a_t$).

### 2.2 Sharp Spatial Refutation (`[P]`+`[C]`+`[R]`): Three-Way Transport Dichotomy at $T = 512$

Attaching Collatz coins **spatially** to lattice site $n \in \mathbb{Z}$ via $a_n = v_2(3(2n+1)+1) = 1 + v_2(|3n+2|)$ **REFUTES** the folklore expectation that spatial Collatz disorder induces Anderson localization:

| Spatial Coin Field ($T=512$, fit $t \in [64,512]$) | Encoding | $\sigma(128)$ | $\sigma(256)$ | $\sigma(512)$ | $\gamma$ | $\mathrm{IPR}(512)$ | $\mathrm{PR}(512)$ | Regime |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **Spatial $v_2(6n+4)$** | `A1(H/X)` | `0.000` | `0.000` | `0.000` | `0.000` | `1.00000` | `1.00` | **Exact Period-8 Cage** ($U^8 = -I$, $\max\sigma = 2$) |
| **Spatial $v_2(6n+4)$** | `A2(H/Ry)` | `58.58` | `117.16` | **`234.31`** | **`1.000`** | `0.00837` | `119.53` | **Exact Period-2 Ballistic Bloch** (`26.0x` rand) |
| **Spatial $v_2(6n+4)$** | `B(pi/2^a)` | `55.45` | `108.87` | **`214.40`** | **`0.971`** | `0.00536` | `186.54` | **2-Adic Near-Ballistic Delocalized** (`10.1x` rand) |
| **Spatial $v_2(6n+4)$** | `C(PhH)` | `25.48` | `48.35` | **`92.96`** | **`0.926`** | `0.02461` | `40.64` | **2-Adic Superdiffusive Delocalized** (`16.0x` rand) |
| **Spatial $T_{\mathrm{stop}}(2n+20001)$** | `C(PhH)` | `5.93` | `4.81` | **`6.70`** | **`-0.043`** | **`0.16669`** | **`6.00`** | **Full Anderson Localization** |
| **Spatial $T_{\mathrm{stop}}$ parity** | `A2(H/Ry)` | `5.64` | `6.95` | `13.71` | `0.461` | `0.12334` | `8.11` | Weakly localized / subdiffusive |
| **Spatial Fibonacci** | `A2(H/Ry)` | `25.01` | `42.13` | `69.68` | `0.758` | `0.01547` | `64.62` | Quasiperiodic superdiffusive |
| **Spatial Fibonacci** | `C(PhH)` | `14.78` | `25.11` | `40.39` | `0.706` | `0.02454` | `40.75` | Quasiperiodic superdiffusive |
| **Spatial i.i.d. $\mathrm{Geom}(1/2)$** (`40`x) | `A1(H/X)` | `1.04` | `0.97` | `1.00` | `0.008` | `0.72492` | `1.38` | Exponential Anderson localized |
| **Spatial i.i.d. $\mathrm{Geom}(1/2)$** (`40`x) | `A2(H/Ry)` | `8.21` | `8.96` | `9.02` | `0.084` | `0.18814` | `5.32` | Exponential Anderson localized |
| **Spatial i.i.d. $\mathrm{Geom}(1/2)$** (`40`x) | `B(pi/2^a)` | `17.43` | `19.38` | `21.22` | `0.158` | `0.07051` | `14.18` | Exponential Anderson localized |
| **Spatial i.i.d. $\mathrm{Geom}(1/2)$** (`40`x) | `C(PhH)` | `5.78` | `5.70` | **`5.82`** | **`0.004`** | **`0.22401`** | **`4.46`** | **Exponential Anderson localized** |

**Mechanism (`[P]`+`[R]`):** Because $a_n = 1 + v_2(|3n+2|)$ is a **2-adic limit-periodic ruler sequence** ($a_n = 1 \iff n$ odd, and $a_{n+2^m} = a_n$ on density $1 - 2^{-m}$ of $\mathbb{Z}$), `A1(H/X)` places perfect reflectors $\sigma_x$ at every even site, trapping $|\psi(t)\rangle$ in the 5-site cage $\{-2,-1,0,1,2\}$ with exact period-8 revival $U^8|\psi_0\rangle = -|\psi_0\rangle$ (`3.14e-16` error, so $\sigma(8m) \equiv 0$). On `A2(H/Ry)`, exact period-2 alternation yields pure ballistic Bloch waves ($\gamma = 1.000$); on `B` and `C`, 2-adic ruler coherence defeats exponential localization, spreading `10x–16x` wider than spatial $\mathrm{Geom}(1/2)$ and even faster than Fibonacci Sturmian (`92.96` vs `40.39`). Replacing $v_2$ with total stopping time $T_{\mathrm{stop}}(2n+20001)$ destroys 2-adic periodicity via deep orbit mixing and **restores full Anderson localization** (`6.70` vs `5.82`, $\mathrm{PR} = 6.00$ vs `4.46`).

---

## Stage 3 — Continuous-Time Quantum Walks $e^{-itA}$, Godsil PST, & Fractional Revival (`p3_ctqw_pst_godsil.c`)

Our exact Godsil PST + Strong Cospectrality (SC) + Fractional Revival (FR) detector (symmetric Jacobi $\max \|AV - V\Lambda\|_F = 3.57 \times 10^{-14}$; exact quadratic-integer squarefree decomposition $(\lambda_0 - \lambda_r)^2 = m_r^2 \Delta$; exact 2-adic parity check; direct unitary fidelity verification $\max |1 - F(t_0)| = 8.88 \times 10^{-16}$) passes all **`6/6` benchmarks** (`0` errors): $P_2$ (`1` PST at $\pi/2$), $P_3$ (`1` PST at $\pi/\sqrt{2}$), $Q_3$ (`4` PST at $\pi/2$), $C_4$ (`2` PST at $\pi/2$), $C_5$ (`0` PST, `0` SC), and $P_4$ (`0` PST, `2` SC).

### 3.1 Double Refutation of MSB-First Terras Cograph/PST Hypothesis (`[P]`+`[C]`+`[R]`)

**Proposition 321.4 (Godsil Twin-Size-$\ge 3$ Strong Cospectrality Kill & Terras Inversion Dichotomy, `[P]`+`[R]`):**
In any graph $G$, a twin class $C$ of size $c \ge 3$ has eigenprojector diagonal $E_{\lambda_-}[u,u] = 1 - 1/c > 1/c = |E_{\lambda_-}[u,v]|$, unconditionally forbidding strong cospectrality (and hence PST and FR) for every pair in $C$; **only twin classes of exact size $c = 2$** are strongly cospectral. Auditing all `30` Terras inversion graphs on $\{1,\dots,2^k-1\}$ ($k = 3, 4, 5$; LSB $Q_k$ vs MSB $\widetilde{Q}_k$; `5` maps) **REFUTES** the hypothesis that MSB-first $\widetilde{Q}_k$ is a twin-PST cograph:

| Terras Graph ($k$, Order) | Cograph? | True / False Twins | SC Pairs | Exact PST | Exact FR | $F_{\max}$ ($t \le 100$) | Structural Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `3x+1, 3x+5, 7x+1` ($k=3$, **LSB**) | **YES** | `1 / 3` | `1` | `0` | **`1`** | `0.9283` | $K_2 \vee \overline{K_3}$: $c=2$ true twins `(1,5)` have **exact FR at $t = 2\pi/5$** ($S^+=\{3,-2\}, S^-=\{-1\}$: $v_2(5)=0 < v_2(4)=2$ kills PST!); $c=3$ false twins killed by Prop 321.4 |
| `3x-1` ($k=3$, **LSB**) | **YES** | `4 / 1` | `2` | `0` | `0` | `0.9992` | Complement of $K_2 \vee \overline{K_3}$ (with isolated pair swapped); PGST-like $F_{\max} = 0.9992$ |
| `5x+1` ($k=3, 4$, **LSB**) | no | `0 / 0` | **`7 / 7`** | `0` | `0` | `0.9499 / 0.7097` | Reversal involution symmetry creates `7` non-twin SC pairs, `0` PST |
| `3x+1 / 3x-1` ($k=4, 5$, **LSB**) | no | `0/5` & `6/0` | `5, 4` (`k=4`); `0, 0` (`k=5`) | `0` | `0` | `0.9789 / 0.9675` | All twin classes at $k=5$ have size $\ge 3$ or broken parity (`0` PST) |
| **ALL `5` maps ($k=3,4,5$, MSB)** | **`0/15` (NO!)** | `0..1` (`k=3`), **`0/0` (`k=4,5`)** | `0..1` (`k=3`), **`0` (`k=4,5`)** | **`0`** | **`0`** | `0.5179–0.9341` | **MSB-first $\widetilde{Q}_k$ is NEVER a cograph (`0/15`) and destroys twins/SC/FR completely for $k \ge 4$!** |

### 3.2 Schreier CTQW Audit & Sporadic Non-Affine Symmetry of $\mathcal{G}_{23}(3, d)$ (`[C]`)

Across all `43` non-degenerate Schreier graphs ($p \in \{5..31\}$, `5` maps):
- **Simple Unweighted $\mathcal{G}_p(q, d)$:** **`0 / 43` graphs admit exact PST or FR**. Peak finite-time fidelity $F_{\max}(t \le 100)$ on `3x+1` decays monotonically with $p$: `0.9982` ($p=5$), `0.8011` ($7$), `0.6844` ($11$), `0.6189` ($13$), `0.5226` ($17$), `0.5199` ($19$), `0.5573` ($23$), `0.4395` ($29$), `0.3775` ($31$).
- **4-Regular Multigraph $\mathcal{G}_p(q, d)$:** **`1 / 43`** admits exact PST — uniquely the **degenerate-break multigraph $\mathcal{G}_5(3, 5)$** ($d \equiv 0 \pmod 5$, disconnected $\{0\} \sqcup \{1,2,3,4\}$ with weight-2 diagonals $(1,4), (2,3)$ and spectrum $\{4, 0, -2, -2\}$), giving **exact PST on both twin pairs `(1,4)` and `(2,3)` at $t_0 = \pi/2$** (`fid = 1.000000000000`).
- **Sporadic Non-Affine Symmetry Discovery (`[C]`):** While $\operatorname{Aut}_{\mathrm{aff}}(\mathcal{G}_p(3,d)) = \{\mathrm{id}\}$ for all $p \ge 7$, $\mathcal{G}_{23}(3, 1) \cong \mathcal{G}_{23}(3, -1) \cong \mathcal{G}_{23}(3, 5)$ possesses a **unique sporadic order-2 non-affine graph automorphism**:
  $$\sigma = (1\;2)(3\;20)(4\;8)(5\;10)(6\;19)(12\;15)(16\;18) \in \operatorname{Aut}(\mathcal{G}_{23}(3,1)) \cong \mathbb{Z}_2$$
  (`7` transpositions, `9` fixed points, preserving BOTH simple AND multigraph edge weights!). Because simple $A_{\mathrm{simp}}(\mathcal{G}_{23})$ has non-degenerate spectrum, $\sigma$ creates **`7` non-twin strongly cospectral pairs** (and drives the Stage 1 $\overline{R}_{\mathrm{unif}} = 2.11$ localization spike at $p=23$), whereas multigraph eigenvalue degeneracy destroys SC on `Multi` (`SC = 0`).

---

## Stage 4 — Complete `404+3` Real-Cycle Floquet–Bloch, Flat-Band, & CTQW PST Atlas (`p4_404_cycles_quantum_walks.c`)

Exact canonical benchmark recovery verified: **`404` primitive $3x \pm d$ cycles** ($K \ge 2$, $1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$; `5,943` odd nodes, $\max K = 89$) + **`3` primitive `5x+1` cycles** (`{1,3}, {13,33,83}, {17,43,27}`) = **`407` real cycles** (`326` with $K \le 20$).

### 4.1 Exact $k = \pi/2$ Commutativity & Binary Flat-Band Selection Theorem (`[P]`+`[C]`+`[R]`)

**Theorem 321.5 (Exact $k = \pi/2$ Commutativity & Flat-Band Selection Law, `[P]`):**
For any binary coin word $w \in \{H, X\}^K$ with $h = \#(a_t = 1)$ and $x = K - h$, let $U_w(k) = \prod_{t=K-1}^{0} S(k) C_t$ with $S(k) = \mathrm{diag}(e^{ik}, e^{-ik})$.
1. **Universal $k = \pi/2$ Commutativity:** At $k = \pi/2$, letting $J = \left(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\right)$ ($J^2 = -I$), we have $S(\pi/2) H = i e^{J\pi/4}$ and $S(\pi/2) X = i e^{J\pi/2}$, which **commute identically**! Hence regardless of letter ordering:
   $$\operatorname{tr} U_w\!\left(\frac{\pi}{2}\right) = 2\, i^K \cos\!\left(\frac{\pi(2K - h)}{4}\right).$$
2. **$Y$-Conjugation Symmetry:** Since $Y S(k) Y = S(-k)$, $Y H Y = -H$, and $Y X Y = -X$, we have $\operatorname{tr} U_w(-k) = (-1)^K \operatorname{tr} U_w(k)$: $\operatorname{tr} U_w(k)$ is purely real and even for even $K$, and purely imaginary with **identically zero $z^0$ term** for odd $K$.
3. **Exact Flat-Band Selection Law:** Every **odd-$K$ flat-band word** ($\operatorname{tr} U_w(k) \equiv \text{const}$) has $\operatorname{tr} U_w(k) \equiv 0$, which by (1) forces **$4 \mid h$** (hence $x = K - h$ is odd, $\omega_w(k) \equiv \pi/2$, exact period-$2K$ stroboscopic revival!). Every **even-$K$ flat-band word** has exact flat quasienergy **$\cos\omega_w(k) \equiv \cos(\pi h / 4)$** (exact revival period dividing $8K$!).
4. **Sharp Refutation `[R]`:** Because $(S(k) X)(S(k) H) = X H = R_y(\pi/2)$ is $k$-independent and $(X H)^3 = -H X$ satisfies $H(XH)^3 = -X$, flat-band trapping is **NOT restricted to $h \le K/2$**! Genuine $h > K/2$ flat-band words emerge at $K = 7$ (`HHXHXHX`, $h=4, x=3$) and $K = 8$ (`HHHXHXHX`, $h=5, x=3$).

**Exhaustive Certification (`[C]`):** Across all **`8,190`** binary words ($K = 1..12$), **`0`** violations occur for $\operatorname{tr} U_w(\pi/2)$, odd-$K$ ($4 \mid h$), or even-$K$ ($\cos(\pi h/4)$):

| $K$ | `1` | `2` | `3` | `4` | `5` | `6` | `7` | `8` | `9` | `10` | `11` | `12` | **Total** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exact Flat-Band Words (`/ 2^K`) | `1` | `3` | `1` | `7` | `1` | `15` | `8` | `39` | `37` | `123` | `111` | `391` | **`737`** |
| With $h > K/2$ (Clifford Refutation) | `0` | `0` | `0` | `0` | `0` | `0` | **`7`** | **`8`** | `0` | **`10`** | `0` | **`12`** | **`37`** |

### 4.2 Complete `404+3` Real-Cycle Floquet–Bloch & CTQW Atlas (`[C]`)

Using exact zero-float `__int128` Laurent polynomial matrices (up to $K = 89$) and analytical Floquet group-velocity integration cross-verified against direct real-space evolution ($T \ge 240$, max relative error **`0.344%`** across `9` representative cycles):
- **Exact Flat-Band Real Cycles (Binary `H/X`):** **`51 / 407` (`12.53%`)** real cycles have exact flat bands ($v_{\mathrm{ball}} \equiv 0$): `50 / 404` $3x \pm d$ (`45` with $d > 0$, `5` with $d < 0$) + `1 / 3` `5x+1` (`{1,3}`, word `HX`; plus trivial $K=1$ `3x+1 {1}`, word `X`; longest real flat band: `3x+289`, $x_{\min}=13, K=14, S=33, h=5$, `XXHHXXHXHXHXXX`).
- **All `6` Real Clifford $h > K/2$ Flat-Band Cycles (`[R]` realized in genuine Collatz cycles!):**

| Map | $x_{\min}$ | $K$ | $S$ | $h$ | $h/K$ | Exact Binary Word $w \in \{H, X\}^K$ | Exact Flat Quasienergy $\omega_w(k)$ |
|---|---:|---:|---:|---:|---:|---|---|
| `3x-29` | `109` | `8` | `12` | `5` | `0.625` | `HHHXHXHX` | $\cos\omega \equiv \cos(5\pi/4) = -1/\sqrt{2}$ |
| `3x-139` | `2899` | `7` | `11` | `4` | `0.571` | `HHXHXHX` | $\omega \equiv \pi/2$ ($4 \mid h$ verified!) |
| `3x-139` | `3223` | `7` | `11` | `4` | `0.571` | `HXHHXHX` | $\omega \equiv \pi/2$ ($4 \mid h$ verified!) |
| `3x-139` | `3511` | `7` | `11` | `4` | `0.571` | `HXHXHHX` | $\omega \equiv \pi/2$ ($4 \mid h$ verified!) |
| `3x+209` | `235` | `8` | `14` | `5` | `0.625` | `HXHXHHHX` | $\cos\omega \equiv \cos(5\pi/4) = -1/\sqrt{2}$ |
| `3x+233` | `1555` | `8` | `13` | `5` | `0.625` | `HXHHHXHX` | $\cos\omega \equiv \cos(5\pi/4) = -1/\sqrt{2}$ |
- **Matched-Multiset Null Comparison:** Mean $v_{\mathrm{ball}}$ across `407` real cycles matches random permutations of each cycle's $(K, S)$ valuation multiset: `Binary H/X` **`0.14332` vs `0.14017`** (`max = 0.40590` at `3x+209, K=8`, `min > 0 = 0.02840` at `3x+227, K=26`); `Val-Angle Ry` **`0.42773` vs `0.42929`** (`max = 0.89717` at `3x+119, K=2`, `min = 0.13926` at `3x+253, K=89`).
- **Exact CTQW PST / SC / FR Census (`326` Real Cycles with $2 \le K \le 20$):**

| Cycle Graph Family ($326$ cycles, $K \le 20$) | Strong Cospectrality (`SC > 0`) | Total Exact PST | Trivial $K_2$ PST ($t_0 = \pi/2$) | **Nontrivial $|C| \ge 3$ PST** | **$|C| \ge 4$ PST** | Exact Non-PST FR | Largest-Component Nontrivial PST Examples |
|---|---:|---:|---:|---:|---:|---:|---|
| **`G_inv(pi_C)`** (Rank-Inversion Graph) | `216 / 326` (`66.3%`) | `71 / 326` (`21.8%`) | `63` | **`8 / 326`** (`2.45%`, all $P_3$, $t_0 = \pi/\sqrt{2}$) | **`0 / 326`** | `18 / 326` | `3x+47 (K=4)`, `3x+95 (K=5)`, `3x-115 (K=5)`, `3x+175 (K=12)`, `3x+199 (K=6)` |
| **`G_oct(C)`** (Octave-Overlap Unit-Interval) | `240 / 326` (`73.6%`) | `50 / 326` (`15.3%`) | `35` | **`15 / 326`** (`4.60%`, all $P_3$, $t_0 = \pi/\sqrt{2}$) | **`0 / 326`** | `15 / 326` | `3x+5 (K=3)`, `3x+19 (K=5)`, `3x+143 (K=7, 2×P_3)`, `3x+239 (K=13)` |

Across all `652` cycle graphs ($2 \le K \le 20$), **100% of exact CTQW PST collapses to small components of size $|C| \le 3$** ($K_2$ at $\pi/2$ or $P_3$ at $\pi/\sqrt{2}$), with **`0` instances of $|C| \ge 4$ PST** on either $G_{\mathrm{inv}}(\pi_C)$ or $G_{\mathrm{oct}}(C)$.

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 321 (Test 348)

1. **Positive Structural Yield (`[P]`+`[C]`+`[R]`):** Continent 321 establishes five exact theorems (Homological Grover Trapping $\dim\ker(U_G \mp I) = p + 2c, p + 2b$; Naive Directed Rank-4 Collapse vs Bipartite $\cos(\pi j/m)$ Periodicity; $q_1 q_2 \equiv 4 \pmod p$ Cross-Map Schreier Duality; Spatial 2-Adic Period-8 Cage & Delocalization; and Exact $k = \pi/2$ Commutativity + Flat-Band Selection Law $4 \mid h$), four sharp refutations (spatial $v_2$ Anderson localization; MSB-first Terras cograph/PST; $h \le K/2$ flat-band ceiling; naive directed Szegedy transport), and the sporadic $\mathbb{Z}_2$ non-affine symmetry of $\mathcal{G}_{23}(3, d)$.
2. **Why Zero Gate-0 Global Elimination Filters Survive (`[H]`):**
   - **Affine & Cross-Map Spectral Blindness:** All Szegedy/Grover/CTQW invariants of $\mathcal{G}_p(q, d)$ are isomorphic across `3x+1, 3x-1, 3x+5` ($p \nmid 2d$) and even across distinct multipliers $q_1 q_2 \equiv 4 \pmod p$, so no modular quantum-walk spectral gap, kernel dimension, or PST condition can separate `3x+1` from `3x-1` or `5x+1`.
   - **Temporal Diffusive & Matched-Multiset Indistinguishability:** Unconditioned 1024-bit temporal Collatz-coin walks obey standard i.i.d. $\mathrm{Geom}(1/2)$ diffusive spreading ($\gamma \approx 0.50\text{–}0.53$) across all five maps, and real-cycle Floquet velocities (`0.1433` vs `0.1402`; `0.4277` vs `0.4293`) show zero selection beyond $(K, S)$.
   - **Clifford $h > K/2$ Flat-Band Survival:** Because $(XH)^3 = -HX$ generates flat-band cycles with $h/K > 0.585$ (realized by `6` real $3x \pm d$ cycles, including $K=8, h=5$), neither flat-band trapping nor ballistic delocalization obstructs `3x+1` cycle ratios $S/K > \log_2 3$.
   - **Verdict for Elimination Filter Test 348 (Continent 321):** **CLOSED** (`100%` mapped; `0` surviving Gate-0 global elimination filters; `5` `[P]` theorems + `4` `[R]` refutations + `404+3` real-cycle atlas certified with `0` errors in `7.90 s`).

---

## Replay Verification Manifest (`[C]`)

| Stage | Program | Build & Sandbox | Verified Invariants | Wall Time | Exit |
|---:|---|---|---|---:|---:|
| **1** | `p1_szegedy_grover_schreier.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` | `43` non-deg Schreier graphs: $\|U^TU-I\|_F=0$, $\|U_{\mathrm{Sz}}-U_G^2\|_F=0$, Szegedy err $\le 2.13\text{e-}13$, Grover $\le 3.89\text{e-}15$, Bipartite $\le 9.99\text{e-}16$, Cesàro $\le 3.64\text{e-}5$, `0` kernel/rank/scaling errs, `3` $q_1 q_2 \equiv 4$ isos $\le 6.66\text{e-}16$ | `1,304 ms` | **`0`** |
| **2** | `p2_collatz_coin_1d_anderson.c` | Same | `128,000` 2048-bit steps (`0` errs), Hadamard `0.0013%` err, norm err $\le 1.13\text{e-}13$, spatial `v_2(6n+4)` Period-8 cage `3.14e-16` & `10x–26x` delocalization vs spatial `T_stop` & `Geom(1/2)` Anderson localization | `1,401 ms` | **`0`** |
| **3** | `p3_ctqw_pst_godsil.c` | Same | `6/6` PST benchmarks (`0` errs), Jacobi err $\le 3.57\text{e-}14$, PST fid err $\le 8.88\text{e-}16$, `30` Terras LSB/MSB graphs (`0/15` MSB cographs; LSB $Q_3$ FR at $2\pi/5$), `43` Schreier graphs + sporadic $\mathcal{G}_{23}(3,d)$ symmetry | `1,975 ms` | **`0`** |
| **4** | `p4_404_cycles_quantum_walks.c` | Same | `8,190` binary words (`0` $\pi/2$, odd-$K$ $4\mid h$, even-$K$ $\cos$ viols), canonical `404+3` real cycles (`5,943` nodes, $\max K=89$), `51/407` exact `__int128` flat bands (`6` $h>K/2$), `0.344%` real-space err, `326` $K\le 20$ CTQW PST atlas (`0` $|C|\ge 4$) | `1,317 ms` | **`0`** |
| **All** | `replay.sh` | Full build + 4-stage run | End-to-end deterministic verification | **`7,902 ms`** | **`0`** |

---

# Wave 164A-B — Continent 322 (Elimination Filter Test 349): Baker–Norine Discrete Riemann–Roch Theory, Exact Sandpile / Jacobian Groups $\operatorname{Jac}(G) = \operatorname{coker}(L_G)$ (BigInt Smith Normal Form & Matrix-Tree Complexity $\kappa(G)$), Dhar's Burning Algorithm, & Divisorial Gonality $\operatorname{dgon}(G)$ on Collatz Graphs

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **6 exact proved algebraic/combinatorial theorems (`[P]`)**, **3 sharp refutations (`[R]`)**, exact zero-float BigInt Smith Normal Form / Dhar / Baker–Norine verifications across `1,385` exact Jacobians, `2,709` Baker–Norine Riemann–Roch divisor pairs, `17,367` exact divisorial gonality computations, `48` MSB Terras cographs, and `2,427` directed Eulerian rotor-router arborescence root-independence checks (`0` errors), plus the complete `404 + 3` real-cycle Jacobian, sandpile, gonality, and rotor-router atlas (`[C]`).  
> **Status:** **CLOSED (100% mapped — Continent 322).** First systematic investigation of Baker–Norine discrete Riemann–Roch theory, exact Abelian sandpile / Jacobian invariant-factor decompositions $\operatorname{Jac}(G) \cong \bigoplus \mathbb{Z}/d_i\mathbb{Z}$, exact sandpile identity elements $e_{\mathrm{id}}$, Dhar's burning algorithm, divisorial gonality $\operatorname{dgon}(G)$, treewidth excess $\operatorname{dgon}(G) - \operatorname{tw}(G)$, and directed Eulerian rotor-router sandpiles across Collatz Schreier multigraphs $\mathcal{G}_p(q,d)$, LSB/MSB Terras inversion graphs $G_{\mathrm{inv}}(Q_k^{(q,d)})$ and $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$, 512-bit Syracuse orbit windows ($G_{\mathrm{oct}}$ and $G_{\mathrm{inv}}$), and all `404` real primitive $3x \pm d$ + `3` `5x+1` cycles.  
> **Reproducibility:** Four zero-warning C11 programs (`p1_jacobian_snf_schreier.c`, `p2_terras_jacobian_riemann_roch.c`, `p3_divisorial_gonality_dhar.c`, `p4_404_cycles_jacobian_gonality.c`, sharing exact 768-bit Knuth-D / Hadamard-CRT / Iliopoulos-SNF header `bn_bigint.h` and exact Dhar header `bn_dhar.h`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `11.50 s` total (`0` errors, `0` overflows, `0 LOC` Lean).**

---

## Executive Headline Findings

| # | Tag | Finding | Exact Quantitative Evidence |
|---|:---:|---|---|
| **322.1** | `[P][R][C]` | **Universal Eulerian Even-2-Rank Law & Refutation of Wood `79.35%` Cyclicity on Collatz Schreier Graphs:** Every connected non-degenerate Collatz Schreier multigraph $\mathcal{G}_p(q,d)$ ($p$ odd prime, $p \nmid 2qd$) is Eulerian on an odd vertex set, so its $(p-1)\times(p-1)$ reduced Laplacian $\tilde{L} \bmod 2$ is **alternating over $\mathbb{F}_2$** of even dimension; hence $r_2(\operatorname{Jac}(\mathcal{G}_p)) \equiv 0 \pmod 2$ **identically**. This forbids $r_2 = 1$ (`0/71` hits!) and halves global cyclicity relative to Erdős–Rényi Wood–CLPW (`79.35%`) down to the alternating-$\mathbb{F}_2$ constant `39.68%` (`41.94%` at $q=2$) | Across `71` non-degenerate $\mathcal{G}_p(q,1)$ ($p=5..59$, $q\in\{3,5,7,11,13\}$): **`0/71` odd 2-ranks** (`2-rank hist = [30, 0, 36, 0, 4, 0, 1]`); Sylow 2-cyclic **`30/71 = 42.25%`** (Alt-$\mathbb{F}_2$: `41.94%` vs Wood ER `83.88%`); globally cyclic **`29/71 = 40.85%`** (Alt-$\mathbb{F}_2$: `39.68%` vs Wood ER `79.35%`). `3x+1` tree-entropy climbs monotonically to `1.12725` at $p=59$ (`92.67%` of McKay's $\ln(27/8) = 1.21640$). All `45/45` Abelian sandpile identities $e_{\mathrm{id}}$ verified (`0` errors) |
| **322.2** | `[P][C]` | **Exact $d$-Scaling, Inverse-Generator Duality ($q_1 q_2 \equiv 4 \pmod p$), & Degenerate $p \mid q$ Star-Wheel Fibonacci–Lucas Theorem:** (i) $\mathcal{G}_p(q,d) \cong \mathcal{G}_p(q,1)$ for all $p \nmid 2qd$; (ii) replacing $g_1$ by $g_1^{-1}$ proves $\mathcal{G}_p(q_1, 1) \cong \mathcal{G}_p(q_2, 1)$ whenever $q_1 q_2 \equiv 4 \pmod p$; (iii) at $p \mid q$, $g_1 \equiv (p+1)/2$ collapses $\mathcal{G}_p(p,1)$ to a hub-wheel bouquet with exact spanning-tree count $\kappa(\mathcal{G}_p(p,1)) = F_{2L}(L_{2L} - 2)^{m-1}$ ($L = \operatorname{ord}_p(2)$, $m=(p-1)/L$); (iv) at $p \mid d$, vertex `0` disconnects, leaving $\operatorname{Cay}((\mathbb{Z}/p\mathbb{Z})^\times, \{2^{-1}, q/2\})$ (splitting into 3 components and perfect-square $\kappa = 130{,}691^2$ at $p=23$ since $\langle 2, 3\rangle = (\mathbb{Z}/23\mathbb{Z})^{\times 2}$) | `0` errors across `17` $d$-scaling pairs, `8` inverse-generator dual pairs (e.g. `(3,5)` at $p=11$, `(3,7)` at $p=17$, `(5,7)` at $p=31$), and `9/9` primes ($p=5..31$) of the Fibonacci–Lucas Star-Wheel formula (reaching $\operatorname{Jac}(\mathcal{G}_{31}(31,1)) \cong (\mathbb{Z}/11)^{10} \oplus \mathbb{Z}/55$, rank `11`) |
| **322.3** | `[P][C]` | **2-Adic Isometry Binary-Cotree & Integral Laplacian Spectrum Theorem on MSB Terras $\widetilde{Q}_k^{(q,d)}$:** Because every $Q_k^{(q,d)}$ is a 2-adic isometry on $\mathbb{Z}/2^k\mathbb{Z}$, bit-reversal conjugation $\widetilde{Q}_k = \operatorname{rev}_k \circ Q_k \circ \operatorname{rev}_k$ is a complete binary separable permutation, making $G_{\mathrm{inv}}(\widetilde{Q}_k)$ a **cograph** with depth-$k$ binary cotree, **100% exact integer Laplacian eigenvalues**, exact closed-form spanning-tree product, and **$2^{k-1}$-smooth Jacobian order**. Moreover, $G_{\mathrm{inv}}(\widetilde{Q}_k|_{1..2^k-1}) = \bigsqcup_{j=1}^k H_j^{(q,d)}$ obeys **blockwise sign-flip complementation** $H_j^{(q,-d)} \cong \overline{H_j^{(q,+d)}}$ (so $H_k$ is connected iff $q+d \equiv 2 \pmod 4$) | **`0` edge mismatches** and **`0` trace mismatches** across all `48/48` MSB Terras graphs ($k=3..8$, up to $n=255$); **`0` spanning-tree product mismatches** across `32/32` ($k=3..6$); **`0` blockwise duality errors** across `24/24` pairs; `max_intErr <= 7.11e-15` on MSB vs `>= 0.414` (irrational algebraic spectra) on LSB for all $k \ge 4$. On LSB $G_{\mathrm{inv}}(Q_k^{(q,\pm d)})$, global Kelmans complementation $L_- = nI - J - PL_+P^T$ verified across `16/16` pairs ($k=3..6$, `max_spec_err = 9.24e-14`, `0` exact CRT determinant errors) |
| **322.4** | `[P][R][C]` | **Refutation of Unit-Interval Gonality Collapse ($\operatorname{dgon}(G_{\mathrm{oct}}) = \omega - 1$) & Unbounded Excess on $P_n^2$:** Although every Collatz octave-overlap graph $G_{\mathrm{oct}}(\mathbf{x})$ is unit-interval ($\operatorname{tw} = \omega - 1$), strict gonality excess $\operatorname{dgon}(G_{\mathrm{oct}}) > \omega - 1$ is the **typical** regime: path-squares $P_n^2$ ($\omega = 3, \operatorname{tw} = 2$) have unique minimal excess witness $P_5^2$ ($\operatorname{dgon} = 3$) and linear excess $\operatorname{dgon}(P_n^2) = \lfloor (n+1)/2 \rfloor$ (`+3` by $n=9$). Separately, **refutation of folklore $\operatorname{dgon}(KG(5,2)) = 6$**: Petersen has exact $\operatorname{dgon} = \operatorname{tw} = 4$ (winning witness `2(0)+2(5)`; `6` is its genus $g=6$) | Across `5,728` connected 512-bit Collatz $G_{\mathrm{oct}}$ windows ($N=7..10$): **`3,764/5,728 = 65.71%`** have strict excess $\operatorname{dgon} > \omega - 1$ (reaching **`85.4%–89.1%`** at $N=10$ on `3x+1, 3x-1, 3x+5`, max excess **`+4`** on `3x+1` $N=10$: $\omega=4, \operatorname{tw}=3, \operatorname{dgon}=7$) vs `24.95%` on `11,617` connected $G_{\mathrm{inv}}$. Zero Brill–Noether violations (`0/17,367`) and zero Riemann–Roch violations (`0/2,709` divisors across Stages 2 & 4) |
| **322.5** | `[C][H]` | **Complete `404 + 3` Real-Cycle Undirected & Directed Eulerian Rotor-Router Atlas (0 Gate-0 Filters):** Across all `404` real primitive $3x \pm d$ cycles (`5,943` elements, `max K = 89`) vs `2,020` matched $(K, S)$ rational cycle bridges, EVERY spanning-tree, genus, and directed rotor-router invariant is statistically null (`|z| <= 1.06`). Real cycles DO exhibit strict unit-interval gonality excess (`46/131 = 35.11%` of connected $K \le 10$ $G_{\mathrm{oct}}$, including the famous `K=7` `3x-1` cycle: $\operatorname{tw}=3, \operatorname{dgon}=4$). Adding the directed cycle $C_K$ to $G_{\mathrm{oct}}$ shatters chordal clique symmetries, raising Jacobian cyclicity from **`33.91%`** (`max rank = 25`) to **`78.71%`** (`mean rank = 1.20`) | Real vs `(K,S)`-bridge Welch $z$: `G_inv` $\frac{1}{K}\ln\kappa_g$: `0.7475` vs `0.7975` (`z=-1.06`); `G_oct`: `1.0303` vs `1.0637` (`z=-0.84`); directed Eulerian $\vec{G}_{\mathrm{cyc+oct}}$: `1.2558` vs `1.2888` (`z=-0.91`). Sign split ($d>0$ [`311`] vs $d<0$ [`93`]): `G_inv` $z=+2.97$ vs `G_oct` $z=-3.39$ vs `G_dir` $z=-3.56$. Eulerian root-independence: `0/2,427` errors; $x_{\min}$-isolation in $G_{\mathrm{inv}}$: `407/407`; sandpile $e_{\mathrm{id}}$: `0` errors |

---

## 1. Stage 1 — Exact Sandpile / Jacobian Groups $\operatorname{Jac}(\mathcal{G}_p(q,d))$, Matrix-Tree Complexity, & Degenerate Collapses (`p1_jacobian_snf_schreier.c`)

For prime $p \ge 5$, the undirected 4-regular Collatz Schreier multigraph $\mathcal{G}_p(q, d)$ on $\mathbb{Z}/p\mathbb{Z}$ adds one undirected edge $\{x, g_0(x)\}$ and $\{x, g_1(x)\}$ for each $x \in \mathbb{Z}/p\mathbb{Z}$, where $g_0(x) = 2^{-1} x \pmod p$ and $g_1(x) = 2^{-1}(qx + d) \pmod p$. Multi-edges are preserved with exact multiplicity; self-loops cancel identically in the graph Laplacian $L = D - A$. Every Jacobian $\operatorname{Jac}(\mathcal{G}_p) = \operatorname{coker}(\tilde{L})$ was computed via exact Markowitz $\pm 1$ elimination plus Iliopoulos Smith Normal Form modulo $D = \kappa(\mathcal{G}_p)$ (`bn_bigint.h`), independently cross-checked against (a) a 24-prime Hadamard-CRT determinant, (b) an independent 61-bit Mersenne prime ($2^{61}-1$) determinant, and (c) exact $\mathbb{F}_\ell$-corank for $\ell \in \{2, 3, 5, 7\}$ (`0` errors across all `134` graphs).

### 1.1 Exact Core Table ($p = 5..31$) & Exact Abelian Sandpile Identities $e_{\mathrm{id}}$

Every Abelian sandpile identity $e_{\mathrm{id}} = \mathrm{stab}(2 c_{\max} - \mathrm{stab}(2 c_{\max}))$ was verified for stability ($0 \le e_{\mathrm{id}}(v) < \deg'(v)$), Dhar recurrence, idempotency $\mathrm{stab}(e_{\mathrm{id}} + e_{\mathrm{id}}) = e_{\mathrm{id}}$, and identity action $\mathrm{stab}(e_{\mathrm{id}} + c_{\max}) = c_{\max}$ across all `45/45` core graphs (`0` errors). Below is the complete non-redundant atlas (`3x-1` and non-degenerate `3x+5` match `3x+1` identically across all `17/17` pairs, `0` errors):

| Map | $p$ | $c$ | rk | $\kappa(\mathcal{G}_p)$ | $\frac{1}{p}\ln\kappa$ | McKay% | $(r_2,r_3,r_p)$ | $|e_{\mathrm{id}}|/|E'|$ | Exact $\operatorname{Jac}(\mathcal{G}_p)$ |
|---|---:|---:|---:|---:|---:|---:|:---:|---:|---|
| `3x+1` | 5 | 1 | 2 | `20` | `0.59915` | `49.26%` | `(2,0,1)` | `8/8` | $\mathbb{Z}/2 \oplus \mathbb{Z}/10$ |
| `3x+5` ($p\mid d$) | 5 | 2 | 2 | `36` | `0.71670` | `58.92%` | `(1,2,0)` | `6/8` | $\mathbb{Z}/3 \oplus \mathbb{Z}/12$ |
| `5x+1` ($p\mid q$) | 5 | 1 | 1 | `21` | `0.60890` | `50.06%` | `(0,1,0)` | `10/8` | $\mathbb{Z}/21$ |
| `7x+1` | 5 | 1 | 1 | `57` | `0.80861` | `66.48%` | `(0,1,0)` | `12/9` | $\mathbb{Z}/57$ |
| `3x+1` | 7 | 1 | 1 | `191` | `0.75032` | `61.68%` | `(0,0,0)` | `11/12` | $\mathbb{Z}/191$ |
| `5x+1` | 7 | 1 | 2 | `84` | `0.63297` | `52.04%` | `(2,1,1)` | `14/12` | $\mathbb{Z}/2 \oplus \mathbb{Z}/42$ |
| `7x+1` ($p\mid q$) | 7 | 1 | 3 | `128` | `0.69315` | `56.98%` | `(3,0,0)` | `17/12` | $\mathbb{Z}/4 \oplus \mathbb{Z}/4 \oplus \mathbb{Z}/8$ |
| `3x+1`, `5x+1` | 11 | 1 | 2 | `18,828` | `0.89483` | `73.56%` | `(2,1,0)` | `20/20` | $\mathbb{Z}/2 \oplus \mathbb{Z}/9414$ |
| `7x+1` | 11 | 1 | 1 | `16,639` | `0.88359` | `72.64%` | `(0,0,0)` | `19/20` | $\mathbb{Z}/16639$ |
| `3x+1` | 13 | 1 | 1 | `166,625` | `0.92488` | `76.03%` | `(0,0,0)` | `25/24` | $\mathbb{Z}/166625$ |
| `5x+1` | 13 | 1 | 2 | `130,188` | `0.90590` | `74.47%` | `(2,1,0)` | `22/24` | $\mathbb{Z}/2 \oplus \mathbb{Z}/65094$ |
| `7x+1` | 13 | 1 | 1 | `187,601` | `0.93401` | `76.78%` | `(0,0,0)` | `24/24` | $\mathbb{Z}/187601$ |
| `3x+1`, `7x+1` | 17 | 1 | 1 | `17,164,021` | `0.97990` | `80.56%` | `(0,0,0)` | `34/32` | $\mathbb{Z}/17164021$ |
| `5x+1` | 17 | 1 | 1 | `18,817,533` | `0.98531` | `81.00%` | `(0,1,0)` | `36/32` | $\mathbb{Z}/18817533$ |
| `3x+1` | 19 | 1 | 1 | `113,974,951` | `0.97639` | `80.27%` | `(0,0,0)` | `44/36` | $\mathbb{Z}/113974951$ |
| `5x+1` | 19 | 1 | 2 | `179,035,440` | `1.00016` | `82.22%` | `(2,1,0)` | `39/36` | $\mathbb{Z}/4 \oplus \mathbb{Z}/44758860$ |
| `7x+1` | 19 | 1 | 2 | `171,908,284` | `0.99802` | `82.05%` | `(2,0,0)` | `37/36` | $\mathbb{Z}/2 \oplus \mathbb{Z}/85954142$ |
| `3x+1` | 23 | 1 | 4 | `19,045,338,048` | `1.02913` | `84.61%` | `(4,2,1)` | `48/44` | $\mathbb{Z}/2^2 \oplus \mathbb{Z}/14388 \oplus \mathbb{Z}/330924$ |
| `5x+1` | 23 | 1 | 4 | `20,569,179,728` | `1.03248` | `84.88%` | `(4,0,0)` | `52/44` | $\mathbb{Z}/2^3 \oplus \mathbb{Z}/2571147466$ |
| `7x+1` | 23 | 1 | 2 | `18,633,680,448` | `1.02818` | `84.53%` | `(2,1,0)` | `48/44` | $\mathbb{Z}/8 \oplus \mathbb{Z}/2329210056$ |
| `3x+1` | 29 | 1 | 2 | `22,273,611,652,348` | `1.05981` | `87.13%` | `(2,0,0)` | `58/56` | $\mathbb{Z}/2 \oplus \mathbb{Z}/11136805826174$ |
| `5x+1` | 29 | 1 | 2 | `18,713,297,843,780` | `1.05380` | `86.63%` | `(2,0,0)` | `59/56` | $\mathbb{Z}/2 \oplus \mathbb{Z}/9356648921890$ |
| `7x+1` | 29 | 1 | 2 | `22,203,662,900,900` | `1.05970` | `87.12%` | `(2,0,0)` | `58/56` | $\mathbb{Z}/2 \oplus \mathbb{Z}/11101831450450$ |
| `3x+1` | 31 | 1 | 1 | `224,523,156,080,967` | `1.06597` | `87.63%` | `(0,1,0)` | `63/60` | $\mathbb{Z}/224523156080967$ |
| `5x+1`, `7x+1` | 31 | 1 | 2 | `226,793,228,055,516` | `1.06629` | `87.66%` | `(2,2,1)` | `61/60` | $\mathbb{Z}/2704794 \oplus \mathbb{Z}/83848614$ |

Extended `3x+1` tree-entropy convergence toward McKay's 4-regular ceiling $\tau_4 = \ln(27/8) = 1.216395324$: $p=37 \to 1.08631$ (`89.31%`), $p=41 \to 1.09699$ (`90.18%`), $p=43 \to 1.10133$ (`90.54%`), $p=47 \to 1.10952$ (`91.21%`), $p=53 \to 1.11920$ (`92.01%`), $p=59 \to 1.12725$ (`92.67%`, $\kappa = 76{,}528{,}094{,}993{,}993{,}770{,}221{,}943{,}265{,}172$, $\operatorname{Jac} \cong \mathbb{Z}/2 \oplus \mathbb{Z}/38264047496996885110971632586$).

### 1.2 Three Proved Structural Theorems & Wood Cyclicity Refutation

**Theorem 322.1 (`[P]`+`[R]` — Universal Eulerian Even-2-Rank Parity Law):** *Let $G$ be any connected Eulerian multigraph (every non-loop degree $\deg'(v)$ even) on an odd number of vertices $n$—in particular every non-degenerate Collatz Schreier graph $\mathcal{G}_p(q, d)$ with $p \nmid 2qd$. Then the Sylow 2-rank of $\operatorname{Jac}(G)$ is identically even:*
$$r_2(\operatorname{Jac}(G)) \equiv 0 \pmod 2.$$
*Proof.* Every diagonal entry $L_{vv} = \deg'(v) \equiv 0 \pmod 2$ and $L_{uv} = L_{vu}$, so the $(n-1) \times (n-1)$ reduced Laplacian $\tilde{L} \bmod 2$ is an **alternating matrix over $\mathbb{F}_2$** of even dimension $n-1$. Every alternating matrix over any field has even rank, so $r_2(\operatorname{Jac}(G)) = (n-1) - \operatorname{rank}_{\mathbb{F}_2}(\tilde{L})$ is even. $\square$

**Consequence (`[R]`):** Because $r_2 = 1$ is algebraically impossible (`0/71` hits; exact 2-rank histogram `[30, 0, 36, 0, 4, 0, 1]`), Wood's Erdős–Rényi random-graph cyclicity constant $C_{\mathrm{CLPW}} = \prod_{j\ge 1}\zeta(2j+1)^{-1} = 79.35\%$ (`83.88%` at $q=2$) is **refuted by nearly a factor of 2** on Collatz Schreier graphs. Replacing the $q=2$ symmetric-matrix factor by the full-rank probability of a random alternating $\mathbb{F}_2$-matrix $P_{\mathrm{alt},2} = \prod_{j \ge 1}(1 - 2^{-(2j-1)}) = 41.94\%$ predicts global cyclicity $39.68\%$:

| Metric (`N = 71` non-degenerate $\mathcal{G}_p(q,1)$, $p \le 59$, $q \in \{3,5,7,11,13\}$) | Observed | Wood ER Prediction | Eulerian Alt-$\mathbb{F}_2$ Law (`[P]`) |
|---|---:|---:|---:|
| Globally cyclic ($\operatorname{rk}(\operatorname{Jac}) \le 1$) | **`40.85%`** (`29/71`) | `79.35%` (**refuted `[R]`**) | **`39.68%`** (`+1.17%`) |
| Sylow 2-part cyclic ($r_2 = 0$; $r_2=1$ forbidden!) | **`42.25%`** (`30/71`) | `83.88%` (**refuted `[R]`**) | **`41.94%`** (`+0.31%`) |
| Sylow 3-part cyclic ($r_3 \le 1$) | `84.51%` (`60/71`) | `95.85%` | `95.85%` |
| $p \mid \kappa(\mathcal{G}_p)$ divisibility rate | `16.90%` (`12/71`) | — | — |

**Theorem 322.2 (`[P]` — $d$-Scaling & Inverse-Generator Duality):** *For prime $p \nmid 2q$: (i) if $p \nmid d$, multiplication $x \mapsto dx \pmod p$ gives $\mathcal{G}_p(q,1) \cong \mathcal{G}_p(q,d)$ (`17/17` pairs, `0` errors); (ii) if $q_1 q_2 \equiv 4 \pmod p$, then $(g_1^{(q_1,1)})^{-1}(y) = 2^{-1}(q_2 y - q_2/2)$, which reverses edge orientation on $g_1$ without changing the undirected multigraph and rescales $d$ by $-q_2/2 \not\equiv 0$, proving $\mathcal{G}_p(q_1, 1) \cong \mathcal{G}_p(q_2, 1)$ (`8/8` pairs in grid, `0` errors).*

**Theorem 322.3 (`[P]` — Exact Degenerate $p \mid q$ Star-Wheel Fibonacci–Lucas Theorem & $p \mid d$ Collapse):**
- **Case $p \mid q$ ($\mathcal{G}_p(p, 1)$):** $g_1(x) \equiv c = (p+1)/2$ is constant, turning `0` into a leaf attached to hub $c$ and decomposing $(\mathbb{Z}/p\mathbb{Z})^\times$ under $g_0$ into $m = (p-1)/L$ cycles of length $L = \operatorname{ord}_p(2)$. The cycle containing $c$ contributes a path-fan with tridiagonal determinant $\det(\operatorname{trid}_{L-1}(3,-1)) = F_{2L}$, while the remaining $m-1$ cycles form wheels $W_L$ around hub $c$ each with $\kappa(W_L) = L_{2L} - 2$. Hence:
  $$\kappa(\mathcal{G}_p(p, 1)) = F_{2L} \cdot (L_{2L} - 2)^{m-1} \qquad (\text{verified } 9/9,\; p = 5..31,\; \mathbf{0\text{ errors}}).$$
  When 2 is a primitive root mod $p$ ($m=1$: $p \in \{5, 11, 13, 19, 29\}$), $\operatorname{Jac}(\mathcal{G}_p(p, 1)) \cong \mathbb{Z}/F_{2(p-1)}\mathbb{Z}$ is **purely cyclic**; when $m > 1$, the $m-1$ wheels force high rank (e.g. $p=31, L=5, m=6 \implies \operatorname{Jac} \cong (\mathbb{Z}/11)^{10} \oplus \mathbb{Z}/55$, rank `11`, $\kappa = 55 \cdot 121^5 = 1{,}426{,}558{,}353{,}055$).
- **Case $p \mid d$ ($\mathcal{G}_p(3, p)$):** Vertex `0` disconnects with two self-loops, leaving the loopless 4-regular Cayley multigraph $\operatorname{Cay}((\mathbb{Z}/p\mathbb{Z})^\times, \{2^{-1}, 3\cdot 2^{-1}\})$. Because removing self-loops raises mean non-loop degree from $4 - 4/p$ to $4$, $\kappa(\mathcal{G}_p(3,p))/\kappa(\mathcal{G}_p(3,1)) \in [1.80, 2.57]$ for $p \in \{5,7,11,13,17,19,29,31\}$; the sole exception is **$p = 23$** where $2 \equiv 5^2, 3 \equiv 7^2 \pmod{23}$ lie in the index-2 quadratic-residue subgroup, splitting $\mathcal{G}_{23}(3,23)$ into `3` components (`{0}` + two 11-vertex Cayley copies) with **perfect-square** $\kappa = 130{,}691^2 = 17{,}080{,}137{,}481$ (`ratio = 0.8968`, $\operatorname{Jac} \cong (\mathbb{Z}/109 \oplus \mathbb{Z}/1199)^2$).

---

## 2. Stage 2 — Baker–Norine Riemann–Roch, Terras Inversion Jacobians, & 2-Adic Cograph Spectrum Theorem (`p2_terras_jacobian_riemann_roch.c`)

### 2.1 Exact Baker–Norine Discrete Riemann–Roch & Clifford Certification (`1,809` Divisors, `0` Violations)

Using exact BFS-prefix borrowing plus Dhar's burning algorithm (`bn_dhar.h`), we verified $r(D) - r(K_G - D) = \deg(D) - g + 1$ ($K_G(v) = \deg(v) - 2$, $g = |E| - |V| + 1$), $r(K_G) = g - 1$, and Clifford's inequality $2r(D) \le \deg(D)$ for special divisors across `9` canonical and Collatz graphs (`201` divisors each = **`1,809` exact tests, `0` RR violations, `0` Clifford violations**):

| Graph $G$ | $(n, |E|, g)$ | $r(K_G)$ | Tested | Special Divisors | $\min\operatorname{Cliff}$ | RR / Cliff Viols |
|---|---:|---:|---:|---:|---:|---:|
| $K_4$ | `(4, 6, 3)` | `2` | `201` | `48` | `1` | `0 / 0` |
| $C_5$ | `(5, 5, 1)` | `0` | `201` | `21` | `—` | `0 / 0` |
| $K_{3,3}$ | `(6, 9, 4)` | `3` | `201` | `48` | `1` | `0 / 0` |
| Petersen $KG(5,2)$ | `(10, 15, 6)` | `5` | `201` | `42` | `3` | `0 / 0` |
| Schreier $\mathcal{G}_5(3,1)$ | `(5, 8, 4)` | `3` | `201` | `78` | `1` | `0 / 0` |
| Schreier $\mathcal{G}_7(3,1)$ | `(7, 12, 6)` | `5` | `201` | `62` | `2` | `0 / 0` |
| Terras LSB $Q_3(3x-1)$ | `(7, 14, 8)` | `7` | `201` | `66` | `1` | `0 / 0` |
| Terras LSB $Q_3(5x+1)$ | `(7, 9, 3)` | `2` | `201` | `31` | `1` | `0 / 0` |
| Terras LSB $Q_3(3x+1)^*$ (core) | `(5, 7, 3)` | `2` | `201` | `44` | `0` | `0 / 0` |

### 2.2 Exact Terras Inversion Graph Jacobians: LSB $Q_k$ vs MSB $\widetilde{Q}_k$ ($k = 3, 4, 5$)

| Mode | Map | $k=3$ ($n=7$): $(|E|, c, \operatorname{rk})$ / $\operatorname{Jac}$ | $k=4$ ($n=15$): $(|E|, c, \operatorname{rk})$ / $\operatorname{Jac}$ | $k=5$ ($n=31$): $(|E|, c, \operatorname{rk}, \frac{1}{n}\ln\kappa)$ | `max_intErr` ($k=5$) |
|---|---|---|---:|---:|---:|
| **LSB** | `3x+1` | `(7,3,2)` $\mathbb{Z}/2 \oplus \mathbb{Z}/10$ | `(25,3,6)` $(\mathbb{Z}/2)^5 \oplus \mathbb{Z}/3440$ | `(161, 3, 10, 1.9213)` (`86-bit`) | `4.89e-01` |
| **LSB** | `3x-1` | `(14,1,2)` $\mathbb{Z}/10 \oplus \mathbb{Z}/70$ | `(80,1,3)` $\mathbb{Z}/13 \oplus \mathbb{Z}/130 \oplus \mathbb{Z}/14798818320$ | `(304, 1, 4, 2.7449)` (`123-bit`) | `4.89e-01` |
| **LSB** | `3x+5` | `(7,3,2)` $\mathbb{Z}/2 \oplus \mathbb{Z}/10$ | `(45,1,6)` $\mathbb{Z}/2^2 \oplus \mathbb{Z}/4^2 \oplus \mathbb{Z}/72 \oplus \mathbb{Z}/337752$ | `(213, 1, 8, 2.3733)` (`107-bit`) | `4.99e-01` |
| **LSB** | `5x+1` | `(9,1,1)` $\mathbb{Z}/39$ (**cyclic**) | `(49,1,1)` $\mathbb{Z}/3622898687$ (**cyclic**) | `(185, 1, 1, 2.2093)` (`99-bit`, **cyclic!**) | `4.65e-01` |
| **LSB** | `7x+1` | `(7,3,2)` $\mathbb{Z}/2 \oplus \mathbb{Z}/10$ | `(45,1,6)` $\mathbb{Z}/2^2 \oplus \mathbb{Z}/4^2 \oplus \mathbb{Z}/72 \oplus \mathbb{Z}/337752$ | `(149, 1, 10, 1.9744)` (`89-bit`) | `4.78e-01` |
| **MSB** | `3x+1` | `(1,6,0)` $\{1\}$ | `(5,11,1)` $\mathbb{Z}/4$ | `(25, 19, 5, 0.3523)` $\mathbb{Z}/2^2\oplus\mathbb{Z}/12\oplus\mathbb{Z}/24\oplus\mathbb{Z}/48$ | **`8.88e-16`** |
| **MSB** | `3x-1` | `(6,3,1)` $\mathbb{Z}/8$ | `(30,4,5)` $\mathbb{Z}/4 \oplus \mathbb{Z}/8^2 \oplus \mathbb{Z}/24 \oplus \mathbb{Z}/96$ | `(130, 5, 15, 1.5808)` (`rk=15`, $7$-smooth!) | **`7.11e-15`** |
| **MSB** | `3x+5` | `(1,6,0)` $\{1\}$ | `(7,10,1)` $\mathbb{Z}/8$ | `(35, 14, 5, 0.4510)` $\mathbb{Z}/4\oplus\mathbb{Z}/8^2\oplus\mathbb{Z}/48\oplus\mathbb{Z}/96$ | **`1.78e-15`** |
| **MSB** | `5x+1` | `(5,3,1)` $\mathbb{Z}/4$ | `(23,4,4)` $\mathbb{Z}/4 \oplus \mathbb{Z}/8 \oplus \mathbb{Z}/24 \oplus \mathbb{Z}/48$ | `(97, 5, 11, 1.3476)` (`rk=11`, $5$-smooth!) | **`7.11e-15`** |
| **MSB** | `7x+1` | `(1,6,0)` $\{1\}$ | `(7,10,1)` $\mathbb{Z}/8$ | `(31, 16, 7, 0.4286)` $\mathbb{Z}/2^2\oplus\mathbb{Z}/4^3\oplus\mathbb{Z}/24\oplus\mathbb{Z}/96$ | **`2.66e-15`** |

*(Strikingly, LSB `5x+1` remains **purely cyclic** across $k = 3, 4, 5$ up to a 99-bit order, whereas MSB `3x-1` reaches invariant-factor rank `15` at $k = 5$ with purely $7$-smooth order.)*

### 2.3 Exact 2-Adic Isometry Cograph Theorem & Kelmans Sign-Flip Complementation Laws

**Theorem 322.4 (`[P]`+`[C]` — 2-Adic Isometry Cograph, Integral Spectrum, Smoothness, & Blockwise Duality Theorem):** *For any 2-adic isometry $\phi : \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ (in particular every $Q_k^{(q,d)}$), its bit-reversal conjugate $\widetilde{\phi} = \operatorname{rev}_k \circ \phi \circ \operatorname{rev}_k$ maps every dyadic interval of size $2^{k-j}$ bijectively onto a dyadic interval of size $2^{k-j}$. Consequently:*
1. *$G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ is a **complete binary cograph** ($P_4$-free) whose depth-$k$ cotree labels each dyadic split $\sqcup$ (order-preserving) or $\vee$ (order-reversing). By Merris–Kelmans induction ($\operatorname{spec}(L_{G_1 \vee G_2}) = \{0, n_1+n_2\} \cup (\operatorname{spec}^+(L_{G_1})+n_2) \cup (\operatorname{spec}^+(L_{G_2})+n_1)$), **every Laplacian eigenvalue is an exact integer** $\mu_i \in \{0, \dots, 2^{k-1}\}$, giving an exact closed-form integer product for $\kappa(C) = |C|^{-1}\prod_{\mu_i > 0} \mu_i$ and forcing every prime divisor of $|\operatorname{Jac}(G_{\mathrm{inv}}(\widetilde{Q}_k))|$ to satisfy $p \le 2^{k-1}$ (**$2^{k-1}$-smoothness**).*
2. *Because $Q_k(x) \equiv x \pmod 2$, $G_{\mathrm{inv}}(\widetilde{Q}_k|_{1..2^k-1}) = \bigsqcup_{j=1}^k H_j^{(q,d)}$ decomposes into dyadic blocks of size $2^{j-1}$. Since odd negation $2^k - (2u+1) = 2(2^{k-1}-1-u)+1$ bitwise-complements $u$, sign flip acts as **exact blockwise complementation** $H_j^{(q,-d)} \cong \overline{H_j^{(q,+d)}}$ for every $j \ge 1$. Hence for each $j \ge 2$, **exact connectivity dichotomy** holds: $H_j^{(q,d)}$ is connected iff $q + d \equiv 2 \pmod 4$.*

**Certification (`48/48` MSB Terras graphs, $k = 3..8$, `8` maps, $n$ up to `255`):** `0` cotree edge mismatches; `0` integer $\operatorname{tr}(L), \operatorname{tr}(L^2)$ mismatches; `0` spanning-tree product mismatches (`32/32`, $k = 3..6$); `0` blockwise sign-flip duality mismatches (`24/24` pairs); `0` $H_k$-connectivity law errors.

**Theorem 322.5 (`[P]`+`[C]` — LSB Global Kelmans Sign-Flip Matrix-Tree Law):** *Since $Q_k^{(q,-d)}(x) = Q_k^{(q,+d)}(2^k - x)$ on $\{1..2^k-1\}$, $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$, giving exact Laplacian coupling $L_- = nI_n - J_n - P L_+ P^T$, exact spectral pairing $\mu_i(L_-) + \mu_{n+2-i}(L_+) = n$, and $\kappa(G_-) = \frac{1}{n}\prod_{i=2}^n (n - \mu_i(L_+))$.* Verified across all `16/16` pairs ($k=3..6$, `3x±1, 3x±5, 5x±1, 7x±1`): `0` complement errors, `0` exact CRT Kelmans determinant errors, `max_spec_pair_err = 9.24e-14`. At $k = 6$ ($n=63$): `3x+1` (`c=3`, two fixed isolated vertices `{2^k-2, 2^k-1}`) has $\frac{1}{n}\ln\kappa = 2.7995$ vs `3x-1` (`c=1`, two universal vertices!) `3.5477`.

---

## 3. Stage 3 — Exact Divisorial Gonality $\operatorname{dgon}(G)$, Treewidth $\operatorname{tw}(G)$, & Collatz Orbit Phase Transition (`p3_divisorial_gonality_dhar.c`)

Using exact superstable-DFS with bitmask Dhar burning + exact subset-elimination treewidth DP (`exact_treewidth_dp`, $n \le 17$) + exact $\operatorname{tw}(G) \le \operatorname{dgon}(G) \le n - \alpha(G)$ sandwich, we executed **`17,367` exact divisorial gonality solves in `1.09 s` (`0` errors)**.

### 3.1 Benchmarks, Petersen Refutation, & Unit-Interval $P_n^2$ Excess Theorem

| Graph | $(n, |E|, g)$ | $\lfloor(g+3)/2\rfloor$ | Exact $\operatorname{tw}$ | Exact $\operatorname{dgon}$ | Excess | Verdict |
|---|---:|---:|---:|---:|---:|---|
| $P_5$ / $C_6$ / $K_5$ / $K_4-e$ / $K_{3,4}$ | — | `1/2/4/2/4` | `1/2/4/2/3` | `1/2/4/2/3` | `0` | All 5 exact (`0` errors) |
| 3-Cube $Q_3$ | `(8, 12, 5)` | `4` | `3` | `4` | **`+1`** | Exact strict excess |
| **Petersen $KG(5,2)$** | `(10, 15, 6)` | `4` | **`4`** | **`4`** | **`0`** | **`[R]` refutes folklore `dgon = 6` (`g = 6`; witness `2(0)+2(5)`)** |
| **Unit-Interval $P_4^2$** ($\omega=3$) | `(4, 5, 2)` | `2` | `2` | `2` | `0` | Collapse boundary |
| **Unit-Interval $P_5^2$** ($\omega=3$) | `(5, 7, 3)` | `3` | `2` | **`3`** | **`+1`** | **`[P][R]` Unique minimal unit-interval excess witness!** |
| **Unit-Interval $P_6^2 / P_7^2 / P_8^2 / P_9^2$** | `n=6..9` | `3/4/4/5` | `2/2/2/2` | **`3/4/4/5`** | **`+1/+2/+2/+3`** | **`[P]` Linear excess $\operatorname{dgon}(P_n^2) = \lfloor(n+1)/2\rfloor$ ($\operatorname{tw}=2$)** |

**Theorem 322.6 (`[P]`+`[R]` — Exact Petersen Gonality & Unit-Interval Gonality Excess):**
1. *On the Petersen graph $KG(5,2)$, for any spoke edge $\{u,v\}$, $D = 2(u) + 2(v)$ fires $\{u,v\}$ to $\mathbf{1}_{N(\{u,v\})}$, and firing the complements of the two disjoint antipodal edges hits all remaining four vertices; hence $r(D) \ge 1$ and $4 = \operatorname{tw}(KG(5,2)) \le \operatorname{dgon}(KG(5,2)) \le 4$, refuting $\operatorname{dgon}(KG(5,2)) = 6$.*
2. *On the unit-interval graph $P_5^2$ ($\omega = 3, \operatorname{tw} = 2$), every degree-2 effective divisor $D'$ with $D'(1) \ge 1$ reduces via Dhar to $0$ at $v_3, v_4,$ or $v_5$, proving $\operatorname{dgon}(P_5^2) = 3 > \omega - 1$. For $P_n^2$ ($n = 4..9$), exact $\operatorname{dgon}(P_n^2) = \lfloor(n+1)/2\rfloor$ achieves unbounded excess $\lfloor(n-3)/2\rfloor$ over constant $\operatorname{tw} = 2$.*

### 3.2 Collatz Schreier Graphs $\mathcal{G}_p(q, 1)$ ($p = 5..17$): Universal Multi-Edge Excess

Because multi-edges leave treewidth $\operatorname{tw}$ unchanged while doubling cut capacities in Dhar's burning test, **`9/9` (`100%`)** of exact Collatz Schreier graphs ($p \in \{5, 7, 11\}$) exhibit strict excess $\operatorname{dgon} > \operatorname{tw}$, with `5/9` saturating the curve Brill–Noether ceiling $\lfloor (g+3)/2 \rfloor$ (`0` violations):

| $p$ | $(|E|, g, \mathrm{BN})$ | `3x+1`: $(\operatorname{tw}, \operatorname{dgon}, \mathrm{exc})$ | `5x+1`: $(\operatorname{tw}, \operatorname{dgon}, \mathrm{exc})$ | `7x+1`: $(\operatorname{tw}, \operatorname{dgon}, \mathrm{exc})$ |
|---:|---:|---:|---:|---:|
| `5` | `(8,4,3)` (`7x+1`: `9,5,4`) | `(2, 3, +1)` **EXACT (=BN)** | `(2, 3, +1)` **EXACT (=BN)** | `(3, 4, +1)` **EXACT (=BN)** |
| `7` | `(12, 6, 4)` | `(2, 3, +1)` **EXACT** | `(2, 3, +1)` **EXACT** | `(3, 4, +1)` **EXACT (=BN)** |
| `11` | `(20, 10, 6)` | `(4, 6, +2)` **EXACT (=BN)** | `(4, 6, +2)` **EXACT (=BN)** | `(3, 5, +2)` **EXACT** |
| `13` | `(24, 12, 7)` | `tw=4`, `dgon in [4, 6]` | `tw=3`, `dgon in [3, 6]` | `tw=4`, `dgon in [4, 5]` |
| `17` | `(32, 16, 9)` | `tw=5`, `dgon in [5, 9]` (`<=8` via dual!) | `tw=5`, `dgon in [5, 8]` | `tw=5`, `dgon in [5, 8]` |

### 3.3 512-Bit Collatz Orbit-Window Gonality Phase Transition (`1,000` Windows/Map/$N$, `N = 7..10`)

Every connected $G_{\mathrm{oct}}$ verified $\operatorname{tw}(G_{\mathrm{oct}}) = \omega(G_{\mathrm{oct}}) - 1$ (`0/5,728` errors), every connected $G_{\mathrm{oct}}$ and $G_{\mathrm{inv}}$ satisfied $\operatorname{tw} \le \operatorname{dgon} \le n - \alpha$ (`0/17,345` errors) and $\operatorname{dgon} \le \lfloor(g+3)/2\rfloor$ (`0/17,345` violations):

| Map | $N$ | $G_{\mathrm{oct}}$ Conn | $\overline{\operatorname{tw}}_o$ | $\overline{\operatorname{dgon}}_o$ | **`oct exc>0`** | `maxE` | $G_{\mathrm{inv}}$ Conn | $\overline{\operatorname{tw}}_i$ | $\overline{\operatorname{dgon}}_i$ | `inv exc>0` | `maxE` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 7 | `438` | `3.30` | `3.82` | `49.32%` | `+2` | `804` | `3.84` | `3.99` | `14.05%` | `+2` |
| `3x+1` | 8 | `430` | `3.52` | `4.37` | `65.35%` | `+3` | `810` | `4.46` | `4.66` | `19.51%` | `+2` |
| `3x+1` | 9 | `417` | `4.04` | `5.26` | `77.94%` | `+3` | `820` | `5.14` | `5.42` | `26.10%` | `+2` |
| **`3x+1`** | **10** | `366` | `4.42` | `5.90` | **`85.52%`** | **`+4`** | `864` | `5.76` | `6.13` | `33.56%` | `+2` |
| **`3x-1`** | **10** | `386` | `4.39` | `5.99` | **`89.12%`** | **`+4`** | `853` | `5.78` | `6.15` | `32.24%` | `+3` |
| **`3x+5`** | **10** | `390` | `4.33` | `5.88` | **`85.38%`** | **`+4`** | `844` | `5.81` | `6.16` | `30.33%` | `+3` |
| `5x+1` | 10 | `110` | `3.52` | `4.49` | `61.82%` | `+3` | `315` | `4.74` | `5.22` | `40.00%` | `+3` |
| `7x+1` | 10 | `44` | `3.43` | `4.30` | `65.91%` | `+2` | `108` | `4.50` | `5.26` | `63.89%` | `+3` |
| **Total** | **7–10** | **`5,728`** | — | — | **`65.71%`** | **`+4`** | **`11,617`** | — | — | **`24.95%`** | **`+3`** |

**Sharp Refutation (`[R]`):** In the 512-bit scaling limit, `3x+1`, `3x-1`, and `3x+5` are statistically identical, and strict unit-interval gonality excess $\operatorname{dgon}(G_{\mathrm{oct}}) > \omega - 1$ climbs monotonically from `43%–50%` at $N=7$ to **`85.4%–89.1%`** at $N=10$ (peak witness: `3x+1`, $N=10$, $\omega=4, \operatorname{tw}=3, \operatorname{dgon}=7$, excess **`+4`**)—`2.6x` more prevalent than on $G_{\mathrm{inv}}$ (`24.95%`).

---

## 4. Stage 4 — Complete `404 + 3` Real-Cycle Jacobian, Sandpile, Gonality, & Directed Eulerian Rotor-Router Atlas (`p4_404_cycles_jacobian_gonality.c`)

Across the exact canonical census of `404` primitive $3x \pm d$ cycles ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $K \ge 2$, $x_{\min} < 200{,}000$; `5,943` odd elements, $\max K = 89$, $\max x = 2{,}277{,}097$) plus `3` canonical `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`), we computed **100% exact BigInt SNF Jacobians** on all `407` cycles for $G_{\mathrm{inv}}(\pi_C)$, $G_{\mathrm{oct}}(C)$, and the strongly connected Eulerian directed multigraph $\vec{G}_{\mathrm{cyc+oct}}(C)$ (directed cycle $t \to t+1 \bmod K$ plus bidirectional octave chords, $\deg^+(v) = \deg^-(v) = 1 + \deg_{\mathrm{oct}}(v)$), benchmarked against `2,020` matched $(K, S)$ rational cycle bridges (`5` per $3x \pm d$ cycle).

### 4.1 Real Cycles vs Matched $(K, S)$ Rational Cycle Bridges & Sign Split

| Graph / Invariant (`404` real $3x\pm d$ cycles vs `2,020` matched `(K,S)` bridges) | Real Mean / Rate | Matched `(K,S)` Bridge | Welch $z$ | $d>0$ (`311`) vs $d<0$ (`93`) |
|---|---:|---:|---:|---:|
| **$G_{\mathrm{inv}}(\pi_C)$** (`x_min` isolated `407/407`, `0` errs): core connected | `49.75%` (`201/404`) | `52.28%` (`1056/2020`) | — | — |
| $G_{\mathrm{inv}}(\pi_C)$: $\frac{1}{K}\ln\kappa_{\mathrm{giant}}$ / $g/K$ | `0.7475` / `1.722` | `0.7975` / `1.805` | `-1.06` / `-0.50` | `0.8063` vs `0.5508` (**`z=+2.97`**) |
| $G_{\mathrm{inv}}(\pi_C)$: $\operatorname{Jac}$ cyclic / mean rank / max rank | `56.19%` (`227/404`) | `rk=1.96`, `max=13` (`3x+245, K=66`) | — | — |
| **$G_{\mathrm{oct}}(C)$** (unit-interval): connected | `60.64%` (`245/404`) | `64.01%` (`1293/2020`) | — | — |
| $G_{\mathrm{oct}}(C)$: $\frac{1}{K}\ln\kappa_{\mathrm{giant}}$ / $g/K$ | `1.0303` / `1.890` | `1.0637` / `1.986` | `-0.84` / `-0.86` | `0.9737` vs `1.2195` (**`z=-3.39`**) |
| $G_{\mathrm{oct}}(C)$: $\operatorname{Jac}$ cyclic / mean rank / max rank | **`33.91%`** (`137/404`) | `rk=3.49`, **`max=25`** (`3x+139, K=74`) | — | `37.9%` vs `20.4%` |
| **Directed Eulerian $\vec{G}_{\mathrm{cyc+oct}}(C)$** (`404/404` strongly conn.): $\frac{1}{K}\ln\kappa_{\mathrm{dir}}$ | `1.2558` | `1.2888` | **`-0.91`** | `1.2036` vs `1.4303` (**`z=-3.56`**) |
| Directed Eulerian $\vec{G}_{\mathrm{cyc+oct}}(C)$: $\operatorname{Jac}_{\mathrm{dir}}$ cyclic / mean rank | **`78.71%`** (`318/404`) | `rk=1.20`, `max ent=3.0057` (`3x+139`) | — | — |

### 4.2 Featured Real Cycles & Exact $K \le 10$ Divisorial Gonality Atlas

| Cycle | $(K, S)$ | $G_{\mathrm{inv}}$: $(|E|, c, \operatorname{rk}, \frac{1}{K}\ln\kappa)$ | $G_{\mathrm{oct}}$: $(|E|, c, \operatorname{rk}, \frac{1}{K}\ln\kappa)$ | $\vec{G}_{\mathrm{cyc+oct}}$: $(\operatorname{rk}, \frac{1}{K}\ln\kappa_{\mathrm{dir}})$ | Exact $\operatorname{dgon}$ / Excess |
|---|---:|---:|---:|---:|---|
| `3x-1` (`{5,7}`) | `(2, 3)` | `(0, 2, 0, 0.0000)` | `(1, 1, 0, 0.0000)` | `(1, 0.3466)` | `oct: tw=1, dgon=1` (`+0`) |
| **`3x-1` (`17`-cycle)** | `(7, 11)` | `(1, 6, 0, 0.0000)` | `(11, 1, 2, 0.6579)` | `(1, 0.9848)` | **`oct: tw=3, dgon=4 (+1)`** |
| `3x+5` (`K=3` a/b) | `(3, 5)` | `(0..1, 2..3, 0, 0)` | `(2..3, 1, 0..1, 0..0.3662)` | `(1, 0.4621..0.6486)` | `oct: tw=dgon=1..2` (`+0`) |
| `3x+5` (`K=17` a/b) | `(17, 27)` | `(39..66, 2..4, 3, 1.078..1.683)` | `(62..65, 1, 2..3, 1.536..1.706)` | `(1, 1.729..1.837)` | high-genus cyclic rotor-router |
| `3x-29` | `(8, 12)` | `(10, 2, 2, 0.5199)` | `(21, 1, 3, 1.2525)` | `(1, 1.4221)` | **`oct: tw=5, dgon=6 (+1)`**, `inv*: 3 (+0)` |
| `3x+59` (a/b) | `(6, 10)` | `(5..8, 2, 1, 0.231..0.615)` | `(10..12, 1, 1..2, 0.768..0.970)` | `(1, 1.033..1.166)` | **`oct: tw=3, dgon=4 (+1)`**, `inv*: +0` |
| `5x+1` (`{1,3}`, `{13,33,83}`) | `(2,5)/(3,7)` | `(0, K, 0, 0.0000)` | `(0, K, 0, 0.0000)` | `(0, 0.0000)` ($\{1\}$) | empty $G_{\mathrm{oct}} \implies \vec{C}_K$ trivial |
| `5x+1` (`{17,43,27}`) | `(3, 7)` | `(1, 2, 0, 0.0000)` | `(2, 1, 0, 0.0000)` | `(1, 0.4621)` ($\mathbb{Z}/4$) | `oct: P_3`, `tw=dgon=1` (`+0`) |

- **Exact $K \le 10$ Real-Cycle Gonality & RR Census:** Across all `131` connected $K \le 10$ real-cycle $G_{\mathrm{oct}}(C)$ graphs, **`46 / 131 = 35.11%`** have strict excess $\operatorname{dgon}(G_{\mathrm{oct}}) > \omega - 1$ (max **`+3`**; `0` Brill–Noether violations; `0/900` Baker–Norine Riemann–Roch violations). Across all `77` connected $K \le 10$ $G_{\mathrm{inv}}^*(C)$ cores, `11 / 77 = 14.29%` have strict excess (max `+2`; `0` Brill–Noether violations).
- **Directed vs Undirected Symmetry Breaking (`[C]`):** Undirected $G_{\mathrm{oct}}(C)$ is chordal with large overlapping cliques ($K_m$ has $\operatorname{Jac}(K_m) \cong (\mathbb{Z}/m)^{m-2}$), driving cyclicity down to **`33.91%`** (`mean rank = 3.49`, `max rank = 25` on `3x+139, K=74`). Adding the single directed Eulerian transition cycle $C_K$ breaks clique symmetry completely and restores cyclicity to **`78.71%`** (`mean rank = 1.20`), matching random-matrix Cohen–Lenstra / Wood universality.
- **Eulerian Root-Independence (`[P]`+`[C]`):** $\det(\tilde{L}_{\mathrm{dir}}^{(0)}) = \det(\tilde{L}_{\mathrm{dir}}^{(1)})$ verified on all **`2,427 / 2,427`** directed Eulerian graphs (`407` real + `2,020` bridges) with **`0` errors**.

---

## 5. Honest Barrier & Gate-0 Elimination Verdict (`[H]`)

**Elimination Filter Test 349 Verdict: `0` Gate-0 filters survive (`[H]`).**
1. **Why no cycle filter survives:** Every sandpile, Jacobian, matrix-tree, Baker–Norine genus, divisorial gonality, and directed Eulerian rotor-router invariant depends exclusively on the **ordinal / octave-overlap combinatorial graph** of a trajectory (or on the local modular Schreier graph mod $p$). Because real primitive integer cycles have the same valuation-composition order/octave geometry as random $(K, S)$ rational cycle bridges, all three spanning-tree entropies ($z = -1.06, -0.84, -0.91$) and genera ($z = -0.50, -0.86$) are statistically indistinguishable from rational bridges, and all `3x+1`, `3x-1`, `3x+5` 512-bit windows share identical asymptotic gonality distributions (`85.4%–89.1%` excess at $N=10$).
2. **Why no Schreier modular filter survives:** By Theorem 322.2, $\operatorname{Jac}(\mathcal{G}_p(3, +1)) \cong \operatorname{Jac}(\mathcal{G}_p(3, -1)) \cong \operatorname{Jac}(\mathcal{G}_p(3, +5))$ identically for every prime $p \nmid 30$, so no modular sandpile or gonality invariant on $\mathcal{G}_p$ can distinguish `3x+1` (no nontrivial cycles known) from `3x-1` or `3x+5` (multiple nontrivial cycles).
3. **Permanent positive value of Continent 322:** Six exact algebraic/graph-theoretic theorems (`[P]`)—Eulerian Even-2-Rank Parity & Alt-$\mathbb{F}_2$ cyclicity halving, $d$-scaling + $q_1 q_2 \equiv 4 \pmod p$ duality, $p \mid q$ Star-Wheel Fibonacci–Lucas exact spanning-tree law, 2-adic isometry binary-cotree integral spectrum & $2^{k-1}$-smoothness & blockwise duality on MSB Terras graphs, LSB Kelmans complement coupling, and $P_n^2$ unbounded unit-interval gonality excess—plus sharp refutations of Wood ER cyclicity (`79.35% -> 40.85%`), unit-interval gonality collapse (`65.71%` excess), and folklore $\operatorname{dgon}(KG(5,2)) = 6$ (`true = 4`), all certified with `0` errors in `11.50 s` (`0 LOC` Lean).
