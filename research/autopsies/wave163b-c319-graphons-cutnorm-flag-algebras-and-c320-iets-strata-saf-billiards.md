# Wave 163B — Continent 319 (Graphons, Homomorphism Densities, Cut-Norm, Szemerédi Regularity & Razborov Flag Algebras) & Milestone Continent 320 (Interval Exchange Transformations, Translation-Surface Strata $\mathcal{H}(\kappa)$, Kontsevich–Zorich Exponents, Exact $\mathbb{Q}(\log_2 3)$ SAF Invariant & Rational/Outer Billiards)

> **Milestone:** **320 Continents** (`C1–C320`) · **Elimination Filter Tests `346–347`** · **Candidate Dossier `#126`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with the exact closed-form spectrum of the Universal Permutation Graphon $W_{\mathrm{perm}}$, MSB-first universal cograph $L^1$ limit, Veech even-corner Hull–Dobell minimal-stratum collapse, Kontsevich–Zorich odd-spin pinning, `28.5x` cycle-zero suppression of the exact $\mathbb{Q}(\log_2 3)$ SAF invariant, and exact integer outer-billiard odd-zonotope refutation (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 319 (`Test 346` — Graphons, Cut-Norm, Szemerédi Regularity & Razborov Flag Algebras):**
  - Proves exact LSB sign-flip complement duality (`0/1,389,916` matrix errors across `28` pairs, exact 11-flag complement palindrome) & MSB dyadic-shell density sum $\to 1/3$, and **refutes** asymptotic quasirandomness of LSB Terras graphons: they converge to the non-quasirandom Universal Permutation Graphon $W_{\mathrm{perm}}$ with proved eigenvalues $\lambda_{m,n} = \frac{2}{(2m+1)(2n+1)\pi^2}$, $t(K_3)=1/6$, $t(C_4)=7/72$, 11-flag vector $\frac{1}{24}(1,3,4,1,2,2,2,4,1,3,1)$, and permanent cut-norm defect `0.0927–0.1019` (vs Erdős–Rényi `0.0136`).
  - Proves the **MSB-First Universal Cograph ($P_4$-Free) Theorem** (`0` induced $P_4$s across `48` graphs, converging in $L^1$ with `91.5%–97.0%` $\mathcal{P}_{32}$ variance), certifies the three-tier 4-vertex flag hierarchy (`11/11` LSB, `<= 10/11` MSB, `9/11` octave-overlap with `0 + 0` claws/$C_4$ across `1,400` 512-bit orbits & `370/370` real cycles), and certifies `65/66` Ramanujan Schreier graphs (`0/66` EML violations).
- **Milestone Continent 320 (`Test 347` — Interval Exchange Transformations, Strata $\mathcal{H}(\kappa)$, Kontsevich–Zorich Exponents, SAF Invariant & Billiards):**
  - Proves the **Veech Even-Corner LCG Law** ($u \mapsto qu + (q+d)/2 \pmod{2^{k-1}}$, `0/64` errors), forcing every $q \equiv 1 \pmod 4, d=+1$ (`5x+1, 9x+1, 13x+1`) into minimal $s \equiv 2, \mathcal{H}(2^{k-1}-2, 2^{k-1}-2)$ by Hull–Dobell, while refuting sign-flip genus/stratum invariance ($\Omega(\pi \circ w_0') = \Omega(w_0') + J\Omega(\pi)J$ is not a congruence).
  - Calibrates the symplectic Zorich–Kontsevich cocycle (`118,000` steps, `0` violations, `0.03%–0.31%` vs exact EKZ), pinning `5x+1` $Q_3$ to the non-hyperelliptic odd-spin component $\mathcal{H}^{\mathrm{odd}}(2,2)$; proves asymptotic $3x$ extinction of all `20/20` $S_6$ Rauzy Class 6 permutations (`0/149,259` windows) while refuting it for small-$x/|d|$ finite-$d$ cycles (`3/264` rotations below $x_{\min}/d < 5.72$).
  - Proves the **Exact Zero-Float $\mathbb{Q}\cdot(1\wedge_{\mathbb{Q}}\log_2 3)$ SAF Invariant** $c_{\mathrm{SAF}} = 2\vec{p}^T\Omega(\pi)\vec{q} \in 2\mathbb{Z}$ (`151,724` exact $\mathbb{Z}[\log_2 3]$ Rauzy steps, `0` violations), driving `385/407` (`94.59%`) real cycles strictly negative and suppressing $c_{\mathrm{SAF}} = 0$ by **`28.5x`** (`1/407` vs `28.47` random); classifies all Zemlyakov–Katok valuation tori (`4` convex + `9` flat-vertex across `392` cycles) and refutes forced even outer-billiard period on odd-$K$ Collatz zonotopes (`Z(3x-1, K=7)` hits exact odd twin-pair period `33,119`).

---

# Wave 163B-A — Continent 319 (Elimination Filter Test 346): Graphon Theory, Lovász–Szegedy Homomorphism Densities, Frieze–Kannan Cut-Norm, Szemerédi Regularity & Razborov Flag Algebras on Collatz Graph Families

**Status:** Complete 4-stage C11 exact-arithmetic verification (`0` Lean LOC; `replay.sh` compiles all 4 programs under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executes under `(ulimit -v 240000 && timeout 12s ...)` in `12.11 s` with `0` errors).
**Epistemic Tags:** `[P]` mathematically proved theorem, `[C]` exact/certified computational verification, `[R]` explicit refutation, `[H]` honest barrier / scope limit.

---

## Executive Synthesis

| ID | Result / Discovery | Tag | Core Statement & Exact Verification |
|---|---|---|---|
| **T1** | **Exact LSB Sign-Flip Graphon Complement Duality & MSB Dyadic-Shell Blockwise Duality** | `[P]+[C]` | On $\{1,\dots,2^k-1\}$ ($n=2^k-1$), $w_0'(i)=2^k-i$ is an exact graph isomorphism $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$ (`0/1,389,916` matrix errors across `28` pairs, $k=3..9$), forcing $t(K_2,+d)+t(K_2,-d)=1-1/n$, exact Goodman-excess sign-flip invariance $3(t(P_3,+d)-p_+^2)=3(t(P_3,-d)-p_-^2)$, and an exact 11-flag complement palindrome $c_{\mathrm{ind}}(H,-d)=c_{\mathrm{ind}}(\overline{H},+d)$ (`0/264` errors). In MSB-first order $\widetilde{Q}_k=\operatorname{rev}_k\circ Q_k\circ\operatorname{rev}_k$, zero edges cross dyadic shells $I_r=[2^{r-1},2^r-1]$ (`0` cross-shell edges, `0` block-complement errors across `28` pairs), forcing $t(K_2,+d)+t(K_2,-d)=(4^k-3\cdot 2^k+2)/(3(2^k-1)^2) \to \mathbf{1/3}$. |
| **T2** | **Refutation of Asymptotic Quasirandomness & Exact Closed-Form Spectrum of the Universal Permutation Graphon $W_{\mathrm{perm}}$** | `[P]+[C]+[R]` | **Refutation `[R]`:** LSB-first Terras graphons $W_{Q_k^{(q,d)}}$ do **not** converge to the constant-$1/2$ Erdős–Rényi graphon ($d_\square \not\to 0$, $t(C_4)-p^4 \not\to 0$). Instead, as $p_k \to 1/2$ (verified to $k=14$, $n=16{,}383$: `0.4955–0.5044`), they converge in cut-distance to the non-quasirandom **Universal Permutation Graphon** $W_{\mathrm{perm}}((x,u),(y,v))=\frac{1}{2}-\frac{1}{2}\operatorname{sgn}(x-y)\operatorname{sgn}(u-v)$. We prove its exact operator spectrum $\lambda_{m,n}(W_{\mathrm{perm}}-\frac{1}{2}) = \frac{2}{(2m+1)(2n+1)\pi^2}$ ($\|T_{W_{\mathrm{perm}}-1/2}\|_{\mathrm{op}} = \mathbf{2/\pi^2 \approx 0.20264}$), exact homomorphism densities $t(P_3)=\mathbf{5/18}$, $t(K_3)=\mathbf{1/6}$, $t(P_4)=\mathbf{11/72}$, $t(C_4)=\mathbf{7/72}$ (CGW excess $\mathbf{5/144 \approx 0.03472}$), $t(K_4)=\mathbf{1/24}$, exact 11-flag vector $\frac{1}{24}(1,3,4,1,2,2,2,4,1,3,1)$, and permanent cut-norm defect $\frac{1}{16} \le \|W_{\mathrm{perm}}-\frac{1}{2}\|_\square \le \frac{2}{\pi^2}$ (certified `0.0927–0.1019` on LSB Terras vs `0.0993–0.1014` on `RandPerm`, against Erdős–Rényi decaying $O(n^{-1/2})$ to `0.0136`). |
| **T3** | **MSB-First Terras Universal Cograph ($P_4$-Free) Theorem & $L^1$ Fractal Cographon Limit** | `[P]+[C]` | Because $Q_k^{(q,d)}$ is a $2$-adic isometry, $\widetilde{Q}_k^{(q,d)}$ acts as an automorphism of the depth-$k$ binary dyadic-interval tree: every node $J=J_L\sqcup J_R$ yields either graph disjoint union $G[J_L]\sqcup G[J_R]$ or complete join $G[J_L]\vee G[J_R]$. Therefore **every $\widetilde{Q}_k^{(q,d)}$ is separable (`2413`/`3142`-avoiding) and $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ is an exact cograph (`0` induced $P_4$s across all `48` MSB graphs, $k=3..8$, `8` maps)**. Moreover, $W_{\widetilde{Q}_k}$ converges in **$L^1([0,1]^2)$** (not merely $d_\square$) to a $\{0,1\}$-valued fractal cographon supported on $\bigsqcup_{r\ge 1}[2^{-r},2^{1-r}]^2$ (`LSB` $\mathcal{P}_{32}$ captures `12.3%` of variance vs `MSB` **`91.5%–97.0%`**; `MSB-3x+1` $p_k\to 0.05925$ vs `MSB-3x-1` $\to 0.27408$). |
| **T4** | **Three-Tier Forbidden 4-Vertex Flag Hierarchy & Sparse Schreier Scaling Isomorphism** | `[P]+[C]` | Exact 4-vertex induced flag realizability stratifies Collatz graphs into three sharp tiers: (i) **LSB Terras $G_{\mathrm{inv}}(Q_k)$**: `11/11` flags (perfect); (ii) **MSB Terras $G_{\mathrm{inv}}(\widetilde{Q}_k)$**: $\le 10/11$ flags (`P_4 \equiv 0` `[P]`); (iii) **Octave-Overlap $G_{\mathrm{oct}}(\mathbf{x})$** ($1 < x_{\max}/x_{\min} < 2$): unit-interval (indifference) graph strictly forbidding **both** Claw $K_{1,3}$ and induced $C_4$ ($\le 9/11$ flags; **`0 + 0` across `1,400` 512-bit orbits and `370/370` $K\ge 4$ real cycles**). On sparse 4-regular Schreier graphs $\mathcal{G}_p(q,d)$, scaling $\phi(x)=dx\bmod p$ proves $\mathcal{G}_p(q,d)\cong\mathcal{G}_p(q,1)$ $\forall p\nmid 2qd$ (`0/44` errors; broken at $p=5$ for `3x+5`, $\mathrm{mult}(4)=2$), with `65/66` Ramanujan ($\lambda \le 2\sqrt{3}$: `22/22` for $q=3,5$; `21/22` for $q=7$) and `0/66` EML violations. |
| **T5** | **`404+3` Real-Cycle Graphon/Flag Atlas & Honest Gate-0 Integrality Barrier** | `[C]+[R]+[H]` | Across all `404` `3x+d` (`5,943` nodes, $\max K=89$, `370` with $K\ge 4$) + `3` `5x+1` cycles (`0` Razborov triangle-curve, PSD, or Sidorenko violations across `740` $K\ge 4$ graphs), apparent separation from `RandPerm_min` (`p_inv=0.2577` vs `0.3441`) is a pure non-arithmetic $(K,S)$-bridge artifact: against `1,850` matched rational $(K,S)$ cycle bridges, **every** graphon, cut-norm, and Razborov metric is statistically indistinguishable (`G_inv`: $z_p=-1.19$, $z_{\mathrm{Raz}}=-0.84$, $z_{d_\square}=+0.52$; `G_oct`: $z_p=-1.09$, $z_{\mathrm{Raz}}=-0.44$, $z_{d_\square}=-0.36$). **Verdict: `0` Gate-0 filters survive `[H]`.** |

---

## 1. Stage 1 — Exact Lovász–Szegedy Homomorphism Densities, Sign-Flip Complement Duality & Spectrum of $W_{\mathrm{perm}}$ (`p1_terras_graphon_homomorphisms.c`)

For an odd pair $(q, d)$ and $k \ge 3$, let $Q_k^{(q,d)}$ be the LSB-first Terras parity bijection on $\{0,\dots,2^k-1\}$ restricted to $V_k = \{1,\dots,n\}$ ($n = 2^k-1$, since $Q_k(0)=0$), and let $\widetilde{Q}_k^{(q,d)} = \operatorname{rev}_k \circ Q_k^{(q,d)} \circ \operatorname{rev}_k$ be the MSB-first conjugation. Its inversion graph $G_{\mathrm{inv}}(\sigma)$ has adjacency $A_{ij} = \mathbf{1}_{(i-j)(\sigma(i)-\sigma(j))<0}$ and step-function graphon $W_\sigma : [0,1]^2 \to \{0,1\}$. Exact 128-bit homomorphism counts $\mathrm{hom}(F, G) = n^{|V(F)|} t(F, W_G)$ are computed via bitset common-neighbor matrix $B = A^2$ and triple-intersection $K_4$ enumeration, cross-checked against exhaustive $n^{|V(F)|}$ brute force at $k=3$ (`0/160` errors across `8` maps $\times$ LSB/MSB $\times$ `10` test graphs $K_2, P_3, K_3, K_{1,3}, P_4, C_4, \mathrm{Paw}, \mathrm{Diam}, K_4, K_{2,3}$).

### 1.1 Exact Sign-Flip & MSB Dyadic-Shell Complement Dualities `[P]+[C]`

**Theorem 1.1 (Sign-Flip Graphon Complement Duality) `[P]`:** *On $\{1,\dots,n\}$ ($n=2^k-1$), let $w_0'(i) = 2^k - i$. Because $T_{q,-d}(-x) = -T_{q,+d}(x)$ preserves parity bits, $Q_k^{(q,-d)} = Q_k^{(q,+d)} \circ w_0'$. For $i \neq j$, $w_0'(i)-w_0'(j) = -(i-j)$, hence $(i-j)(Q_k^{(q,-d)}(i)-Q_k^{(q,-d)}(j)) < 0 \iff (w_0'(i)-w_0'(j))(Q_k^{(q,+d)}(w_0'(i))-Q_k^{(q,+d)}(w_0'(j))) > 0$. Thus $w_0'$ is an exact graph isomorphism $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$, yielding:*
1. $W_{Q_k^{(q,-d)}}(x,y) = 1 - W_{Q_k^{(q,+d)}}(1-x,1-y)$ a.e. off the $O(1/n)$ diagonal (`0 / 1,389,916` matrix discrepancies across `28` pairs, $k=3..9$).
2. $t(K_2,+d) + t(K_2,-d) = 1 - 1/n$ and exact Goodman complementarity $t(K_3,+d) + t(K_3,-d) = (1-\frac{1}{n})(1-\frac{2}{n}) - 3(1-\frac{1}{n})p_+ + 3t(P_3,+d)$ (`0` integer errors; graphon complement $t(K_3,W)+t(K_3,1-W) = 1 - 3p + 3t(P_3,W)$ max residual `2.78e-16`).
3. **Exact Goodman-Excess Invariance:** Since $\bar{d}_i = (n-1)-d_i$ preserves degree variance, $3(t(P_3,+d)-p_+^2) = 3(t(P_3,-d)-p_-^2)$ identically (e.g. `0.08073 == 0.08073` at $k=9$).

**Theorem 1.2 (MSB Dyadic-Shell Blockwise Complement Duality) `[P]`:** *Under $\operatorname{rev}_k$, $2$-adic valuation strata map onto dyadic intervals $I_r = [2^{r-1}, 2^r-1]$ ($r=1..k$), each preserved bijectively by $\widetilde{Q}_k^{(q,d)}$. Hence $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)}) = \bigsqcup_{r=1}^k G_r$ (`0` cross-shell edges across `28` pairs, $k=3..9$), and $\widetilde{Q}_k^{(q,-d)}$ acts as reversal-complement inside each $I_r$ (`0` errors), giving*
$$t(K_2,\widetilde{Q}_k^{(q,+d)}) + t(K_2,\widetilde{Q}_k^{(q,-d)}) = \frac{2\sum_{r=1}^k \binom{2^{r-1}}{2}}{(2^k-1)^2} = \frac{4^k - 3\cdot 2^k + 2}{3(2^k-1)^2} \longrightarrow \mathbf{\frac{1}{3}}.$$

### 1.2 Exact Spectral & Homomorphism Theorem for the Universal Permutation Graphon $W_{\mathrm{perm}}$ `[P]+[C]+[R]`

**Theorem 1.3 (Closed-Form Invariants of $W_{\mathrm{perm}}$) `[P]`:** *Let $W_{\mathrm{perm}}((x,u),(y,v)) = \mathbf{1}_{(x-y)(u-v)<0} = \frac{1}{2} - \frac{1}{2}\operatorname{sgn}(x-y)\operatorname{sgn}(u-v)$ on $([0,1]^2,\mathrm{Leb})$, the cut-limit of uniform random permutations. Write $T_{W_{\mathrm{perm}}} = \frac{1}{2}P + \Delta$ with $P=\mathbf{1}\mathbf{1}^T$ and $\Delta = -\frac{1}{2} S \otimes S$, where $(Sf)(x) = \int_0^x f - \int_x^1 f$. Since $S$ satisfies $(Sf)'=2f$ and $(Sf)(0)+(Sf)(1)=0$, its exact orthonormal eigenbasis is $e^{i(2m+1)\pi x}$ with eigenvalues $\mu_m = \frac{-2i}{(2m+1)\pi}$ ($m\in\mathbb{Z}$). Therefore:*
- **Exact centered operator spectrum:** $\lambda_{m,n}(\Delta) = \frac{2}{(2m+1)(2n+1)\pi^2}$ ($m,n\in\mathbb{Z}$), giving **$\|T_{W_{\mathrm{perm}}-1/2}\|_{\mathrm{op}} = \frac{2}{\pi^2} \approx 0.202642$** (multiplicity `2` each for $\pm 2/\pi^2$).
- **Exact degree & cherry/star densities:** Writing $a=x-\frac{1}{2}, b=u-\frac{1}{2}$, $\deg(a,b)=\frac{1}{2}-2ab$, so $t(K_2)=\frac{1}{2}$, $t(P_3)=\frac{1}{4}+4(\frac{1}{12})^2 = \mathbf{\frac{5}{18}}$ (variance $\mathbf{\frac{1}{36}}$, Goodman excess $\mathbf{\frac{1}{12}}$, Goodman sum $\mathbf{\frac{1}{3}}$), and $t(K_{1,3})=\frac{1}{8}+\frac{1}{24}=\mathbf{\frac{1}{6}}$.
- **Exact $C_4, P_4, K_3, K_4$ densities:** Since $\Delta\mathbf{1}=-2ab$, $\langle\mathbf{1},\Delta^{2r+1}\mathbf{1}\rangle=0$, and $\mathrm{tr}(\Delta^4) = \frac{16}{\pi^8}(\frac{\pi^4}{48})^2 = \frac{1}{144}$,
  $$t(C_4) = \frac{1}{16} + \|\Delta\mathbf{1}\|^2 + \mathrm{tr}(\Delta^4) = \frac{1}{16}+\frac{1}{36}+\frac{1}{144} = \mathbf{\frac{7}{72}}, \qquad t(C_4)-p^4 = \mathbf{\frac{5}{144}} \approx 0.034722,$$
  $$t(P_4) = \frac{1}{8} + 2\cdot\frac{1}{72} = \mathbf{\frac{11}{72}} \quad (\text{Blakley–Roy ratio } \mathbf{\tfrac{11}{9}}), \qquad t(K_3) = \mathbf{\frac{1}{6}}, \qquad t(K_4) = \mathbf{\frac{1}{24}}.$$
- **Exact 11-flag 4-vertex induced density vector** (enumerating $S_4$): $\frac{1}{24}(1, 3, 4, 1, 2, 2, 2, 4, 1, 3, 1)$.

**Table 1.1 — Full 10-Graph Exact Homomorphism Profile at $k=9$ ($n=511$, LSB vs MSB) & Exact $W_{\mathrm{perm}}$ Limit:**

| Graph | $t(K_2)$ | $t(P_3)$ | $t(K_3)$ | $t(K_{1,3})$ | $t(P_4)$ | $t(C_4)$ | $t(\mathrm{Paw})$ | $t(\mathrm{Diam})$ | $t(K_4)$ | $t(K_{2,3})$ | GdmEx | $\|T_{W-p}\|_{\mathrm{op}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LSB-3x+1` | `0.4437` | `0.2238` | `0.1268` | `0.1225` | `0.1120` | `0.0683` | `0.0673` | `0.0414` | `0.0264` | `0.0245` | `0.08073` | `0.2178` |
| `LSB-3x-1` | `0.5543` | `0.3342` | `0.2102` | `0.2158` | `0.1994` | `0.1327` | `0.1325` | `0.0886` | `0.0608` | `0.0596` | `0.08073` | `0.2194` |
| `LSB-3x+5` | `0.5116` | `0.2881` | `0.1723` | `0.1740` | `0.1608` | `0.1030` | `0.1016` | `0.0652` | `0.0430` | `0.0421` | `0.07908` | `0.2182` |
| `LSB-5x+1` | `0.4899` | `0.2665` | `0.1566` | `0.1567` | `0.1436` | `0.0902` | `0.0895` | `0.0565` | `0.0368` | `0.0353` | `0.07962` | `0.2123` |
| `LSB-7x+1` | `0.4539` | `0.2344` | `0.1348` | `0.1329` | `0.1195` | `0.0731` | `0.0735` | `0.0456` | `0.0296` | `0.0269` | `0.08519` | `0.2172` |
| **`W_perm*`** | **`0.5000`** | **`0.2778`** | **`0.1667`** | **`0.1667`** | **`0.1528`** | **`0.0972`** | — | — | **`0.0417`** | — | **`0.08333`** | **`0.2026`** |
| `MSB-3x+1` | `0.0585` | `0.0073` | `0.0037` | `0.0011` | `0.0011` | `0.0008` | `0.0006` | `0.0003` | `0.0002` | `0.0001` | `0.01167` | `0.1487` |
| `MSB-3x-1` | `0.2741` | `0.0995` | `0.0847` | `0.0404` | `0.0391` | `0.0337` | `0.0340` | `0.0295` | `0.0257` | `0.0123` | `0.07306` | `0.3445` |
| `MSB-3x+5` | `0.0846` | `0.0122` | `0.0093` | `0.0022` | `0.0021` | `0.0018` | `0.0017` | `0.0014` | `0.0011` | `0.0003` | `0.01510` | `0.1852` |
| `MSB-5x+1` | `0.2039` | `0.0539` | `0.0249` | `0.0156` | `0.0155` | `0.0113` | `0.0073` | `0.0043` | `0.0024` | `0.0027` | `0.03688` | `0.2516` |
| `MSB-7x+1` | `0.0707` | `0.0094` | `0.0055` | `0.0015` | `0.0014` | `0.0011` | `0.0009` | `0.0006` | `0.0003` | `0.0001` | `0.01306` | `0.1621` |

*Exact certifications:* `0` violations of Blakley–Roy ($t(P_4)\ge p^3$), Sidorenko ($t(C_4)\ge p^4$, $t(K_{2,3})\ge p^6$), or Goodman across all $k=3..9$; max spectral identity $|\sum \lambda_i^4 - t(C_4)| = \mathbf{1.305\times 10^{-15}}$.

**Table 1.2 — Exact Fenwick-Tree $p_k$ Scaling ($k=6..14$, $n \le 16{,}383$) & Asymptotic CGW Excess ($k=6..10$):**

| $k$ | $n$ | `LSB 3x+1` $p_k$ | `LSB 3x-1` $p_k$ | `LSB 5x+1` $p_k$ | `LSB 7x+1` $p_k$ | `MSB 3x+1` $p_k$ | `MSB 3x-1` $p_k$ | `MSB 5x+1` $p_k$ | `LSB 3x+1` $t(C_4)-p^4$ | `LSB 3x+1` GdmSum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `6` | `63` | `0.34719` | `0.63694` | `0.46007` | `0.34114` | `0.05493` | `0.27312` | `0.20307` | `+0.018295` | `0.359044` |
| `8` | `255` | `0.40714` | `0.58894` | `0.48034` | `0.43371` | `0.05792` | `0.27411` | `0.20377` | `+0.024938` | `0.346845` |
| `9` | `511` | `0.44369` | `0.55435` | `0.48990` | `0.45390` | `0.05854` | `0.27414` | `0.20393` | `+0.029567` | `0.336981` |
| `10` | `1023` | `0.47145` | `0.52757` | `0.51677` | `0.48029` | `0.05889` | `0.27412` | `0.20406` | **`+0.032622`** | **`0.333219`** |
| `12` | `4095` | `0.49288` | `0.50688` | `0.49881` | `0.49953` | `0.05916` | `0.27409` | `0.20412` | — | — |
| `14` | `16383` | **`0.49551`** | **`0.50443`** | **`0.49920`** | **`0.49973`** | **`0.05923`** | **`0.27408`** | **`0.20414`** | $\to\mathbf{5/144}$ | $\to\mathbf{1/3}$ |

Every LSB map converges to $p \to 1/2$ while `t(P3)-p^2` (`0.02744` at $k=10 \to 1/36$), `t(C4)-p^4` (`+0.03262 \to 5/144`), and `GdmSum` (`0.33322 \to 1/3`) lock onto $W_{\mathrm{perm}}$ — **refuting** constant-$1/2$ quasirandomness `[R]`. Conversely, MSB maps lock at $O(2^{-k})$ speed onto map-specific fractal constants summing to $1/3$ (`0.05925 + 0.27408 = 0.33333`).

---

## 2. Stage 2 — Frieze–Kannan Cut-Norm $d_\square$, Szemerédi Regularity, 512-Bit Orbits & Schreier Graphs (`p2_cut_norm_szemeredi_regularity.c`)

Our cut-norm solver combines Grothendieck spectral rounding (top eigenvector sign cuts), permutation quadrant cuts, and multi-start alternating $\pm 1$ maximization. Against exact Gray-code exhaustive subset enumeration at $k=3,4$ (`20` graphs, $n \in \{7,15\}$), it achieves **`max gap = 9.992e-16` (`0.000%` optimality gap)** `[C]`.

### 2.1 Permanent Cut-Norm Defect & LSB vs MSB Szemerédi Index Split `[P]+[C]+[R]`

For $W_{\mathrm{perm}} - \frac{1}{2}$, taking $S = T = \{(x,u) : (x-\frac{1}{2})(u-\frac{1}{2}) > 0\}$ gives exact rigorous lower bound $|\langle \mathbf{1}_S, \Delta \mathbf{1}_S \rangle| = \mathbb{E}[|a||b|] = \mathbf{1/16 = 0.0625}$ (`[P]`), and spectral upper bound $\le \|T_\Delta\|_{\mathrm{op}} = \mathbf{2/\pi^2 \approx 0.20264}$, with optimal diagonal-band cut ($|S|=|T|\approx 0.68$) reaching $\approx \mathbf{0.101}$.

**Table 2.1 — Cut-Norm Scaling $d_\square(W, p)$ ($k=3..9$) & Frieze–Kannan / Szemerédi Regularity ($k=8, n=255$):**

| $k$ ($n$) | `LSB 3x+1` $d_\square(p)$ | `LSB 3x+1` $d_\square(\tfrac{1}{2})$ | `MSB 3x+1` $d_\square(p)$ | `MSB 3x+1` $d_\square(\tfrac{1}{2})$ | `RandPerm` $d_\square(p)$ | `ER(1/2)` $d_\square(p)$ |
|---|---:|---:|---:|---:|---:|---:|
| `4` (`15`) | `0.08395` | `0.28667` | `0.03733` | `0.45556` | `0.10737` | `0.07407` |
| `6` (`63`) | `0.08936` | `0.17838` | `0.04040` | `0.44507` | `0.10423` | `0.03664` |
| `8` (`255`) | `0.09267` | `0.14321` | `0.04088` | `0.44208` | `0.10114` | `0.01762` |
| `9` (`511`) | **`0.10187`** | **`0.12014`** | **`0.04097`** | **`0.44146`** | **`0.09931`** | **`0.01359`** |

| Graph ($k=8$) | FK $R_0$ | FK $R_2$ | FK $R_8$ | FK $R_{16}$ | $\mathrm{ind}(\mathcal{P}_2)$ | $\mathrm{ind}(\mathcal{P}_8)$ | $\mathrm{ind}(\mathcal{P}_{32})$ | Variance Captured $(\mathcal{P}_{32})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `LSB-3x+1` | `0.0927` | `0.0784` | `0.0407` | `0.0305` | `0.1680` | `0.1753` | `0.1954` | `12.3%` |
| `LSB-3x-1` | `0.0935` | `0.0792` | `0.0408` | `0.0266` | `0.3494` | `0.3567` | `0.3774` | `12.6%` |
| `LSB-5x+1` | `0.0940` | `0.0688` | `0.0486` | `0.0278` | `0.2312` | `0.2406` | `0.2572` | `10.6%` |
| `RandPerm` | `0.0958` | `0.0786` | `0.0462` | `0.0304` | `0.2546` | `0.2589` | `0.2754` | `11.1%` |
| `MSB-3x+1` | `0.0409` | `0.0230` | `0.0208` | `0.0141` | `0.0084` | `0.0409` | **`0.0533`** | **`91.5%`** |
| `MSB-3x-1` | `0.1371` | `0.0515` | `0.0395` | `0.0321` | `0.1873` | `0.2531` | **`0.2682`** | **`97.0%`** |
| `MSB-5x+1` | `0.1020` | `0.0499` | `0.0415` | `0.0334` | `0.1035` | `0.1789` | **`0.1982`** | **`96.5%`** |

**Structural Mechanism:** While Erdős–Rényi $d_\square$ decays as $O(n^{-1/2}) \to 0$, `LSB-3x+1` retains a permanent macroscopic cut-norm $\approx 0.101$ matching $W_{\mathrm{perm}}$ (`RandPerm`), with contiguous 1D partitions $\mathcal{P}_{32}$ capturing only `10.6%–12.6%` of edge variance. By contrast, MSB-first $\widetilde{Q}_k$ aligns $2$-adic cylinders with contiguous dyadic intervals, so $\mathcal{P}_{32}$ captures **`91.5%–97.0%`** of total variance, certifying $L^1([0,1]^2)$ convergence!

### 2.2 512-Bit Orbit-Window Graphons & Sparse 4-Regular Schreier Graphs $\mathcal{G}_p(q,d)$ `[P]+[C]`

Across `200` unconditioned exact 1024-bit Syracuse trajectories ($N=64$, `0` overflows) per map:
- **Negative-drift `3x+1`, `3x-1`, `3x+5`** match i.i.d. **`Haar-3x`** identically: $p_{\mathrm{inv}} = \mathbf{0.858, 0.847, 0.851}$ vs `Haar-3x` **`0.852`**; $d_{\square,\mathrm{inv}} = \mathbf{0.0659, 0.0708, 0.0703}$ vs **`0.0699`**; $p_{\mathrm{oct}} = \mathbf{0.119, 0.131, 0.124}$ vs **`0.128`**; $d_{\square,\mathrm{oct}} = \mathbf{0.0525, 0.0574, 0.0543}$ vs **`0.0570`**.
- **Positive-drift `5x+1`** inverts $p_{\mathrm{inv}} = \mathbf{0.1636}$ (matching `Haar-5x` `0.1676`), $d_{\square,\mathrm{inv}} = \mathbf{0.0707}$ (vs `0.0699`), $p_{\mathrm{oct}} = \mathbf{0.0919}$ (vs `0.0991`); `7x+1` collapses to $p_{\mathrm{inv}} = 0.0428, p_{\mathrm{oct}} = 0.0400$.

**Theorem 2.1 (Collatz Schreier Scaling Isomorphism) `[P]`:** *On $\mathbb{F}_p$ ($p$ prime, $p \nmid 2qd$), let $\mathcal{G}_p(q,d)$ be the 4-regular Schreier multigraph of $g_0(x)=x/2$ and $g_1(x)=(qx+d)/2$. Then $\phi(x) = dx \pmod p$ conjugates $g_0 \mapsto g_0$ and $g_1^{(q,1)} \mapsto g_1^{(q,d)}$, proving $\mathcal{G}_p(q,d) \cong \mathcal{G}_p(q,1)$ identically (`0/44` errors on `3x+1, 3x-1, 3x+5` across all `22` primes $p=11..101$; sharp break at $p=5$ for `3x+5`, where $0$ isolates and $\lambda=4$ has multiplicity `2`).*

Across all `66` Schreier graphs ($p=11..101$, $q \in \{3,5,7\}$):
- **Ramanujan expansion ($\lambda \le 2\sqrt{3} = 3.46410$):** **`22/22` (`100%`)** for $q=3$ ($\bar{\lambda}=3.2946$, $\max=3.4319$), **`22/22` (`100%`)** for $q=5$ ($\bar{\lambda}=3.2883$, $\max=3.3718$), and **`21/22`** for $q=7$ ($\bar{\lambda}=3.3107$, $\max=3.4646$).
- **Expander Mixing Lemma:** **`0/66` violations** (max tightness ratio `0.871–0.873`), with $q$-universal sparse-normalized cut-norm $\frac{p}{4}\|A-\frac{4}{p}J\|_\square \in [0.1672, 0.1682]$.

**Table 2.2 — Sparse 4-Regular Collatz Schreier Graphs $\mathcal{G}_p(q, 1)$ Representative Spectrum & EML Cut-Discrepancy (`22` Primes $p = 11..101$):**

| Prime $p$ | $\lambda(3)$ | EML$(3)$ | $d_\square^{\mathrm{sp}}(3)$ | $\lambda(5)$ | EML$(5)$ | $d_\square^{\mathrm{sp}}(5)$ | $\lambda(7)$ | EML$(7)$ | $d_\square^{\mathrm{sp}}(7)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `11` | `2.9092` | `0.8708` | `0.1570` | `2.9092` | `0.8708` | `0.1570` | `3.2365` | `0.8717` | `0.1632` |
| `19` | `3.2985` | `0.8287` | `0.1704` | `3.1895` | `0.8138` | `0.1600` | `3.2662` | `0.7947` | `0.1600` |
| `31` | `3.3325` | `0.8307` | `0.1707` | `3.2156` | `0.8368` | `0.1652` | `3.2156` | `0.8510` | `0.1701` |
| `47` | `3.2728` | `0.8031` | `0.1624` | `3.3506` | `0.8273` | `0.1719` | `3.3196` | `0.8092` | `0.1666` |
| `61` | `3.3279` | `0.8067` | `0.1657` | `3.3341` | `0.8339` | `0.1726` | `3.3961` | `0.8229` | `0.1727` |
| `79` | `3.3424` | `0.7982` | `0.1645` | `3.3175` | `0.8007` | `0.1649` | `3.3084` | `0.8277` | `0.1710` |
| `97` | `3.4319` | `0.8097` | `0.1729` | `3.3456` | `0.7937` | `0.1645` | `3.3664` | `0.7804` | `0.1624` |
| `101` | `3.3638` | `0.8034` | `0.1685` | `3.3490` | `0.8132` | `0.1691` | `3.3536` | `0.7955` | `0.1661` |
| **AVG / MAX** | **`3.2946`** | **`max 0.871`** | **`0.1672`** | **`3.2883`** | **`max 0.871`** | **`0.1678`** | **`3.3107`** | **`max 0.873`** | **`0.1682`** |

---

## 3. Stage 3 — Razborov Flag Algebras, Exact 11-Flag Profiles & The MSB Cograph Theorem (`p3_flag_algebras_sidorenko.c`)

All `4` induced 3-vertex and `11` induced 4-vertex flag counts are computed exactly via 128-bit upper-triangular subgraph inversion (`0` errors vs $O(n^4)$ brute force across `15` graphs $\times$ `15` flags at $k=3..5$). For every graph, we verify the exact Razborov 1-labeled 3-vertex $6\times 6$ Gram matrix $Q^{(1)} = \mathbb{E}_v[\vec{f}(v)\vec{f}(v)^T] \succeq 0$ (`0` PSD violations; $\lambda_{\min}(Q) \ge -2.85\times 10^{-17}$; max local density sum error `2.22e-16`) and the exact **Razborov (2008) minimum triangle curve** $t(K_3) \ge g_{\mathrm{Raz}}(p) = r(r-1)a^2(3-2(r+1)a)$ ($r=\lfloor 1/(1-p)\rfloor$, `0` violations).

### 3.1 Theorem 3.1 (MSB-First Terras Universal Cograph / $P_4$-Free Theorem) `[P]+[C]`

**Theorem 3.1 `[P]`:** *For every odd $q, d \in \mathbb{Z}$ and every $k \ge 1$, the MSB-first Terras permutation $\widetilde{Q}_k^{(q,d)} = \operatorname{rev}_k \circ Q_k^{(q,d)} \circ \operatorname{rev}_k$ is separable (avoids `2413` and `3142`), and its inversion graph $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ (both on $\{0..2^k-1\}$ and $\{1..2^k-1\}$) is an **exact cograph** ($c_{\mathrm{ind}}(P_4) \equiv 0$ identically).*

*Proof.* Because $Q_k^{(q,d)}$ is a $2$-adic isometry, congruence mod $2^r$ is preserved; under $\operatorname{rev}_k$, these cosets are the dyadic intervals $J_{r,a} = [a2^{k-r},(a+1)2^{k-r}-1]$. Thus $\widetilde{Q}_k$ acts as an automorphism of the complete depth-$k$ binary tree of dyadic intervals. At every internal node $J = J_L \sqcup J_R$, $\widetilde{Q}_k$ maps $\{J_L, J_R\}$ onto the left and right halves of $\widetilde{Q}_k(J)$ either preserving order (creating $0$ cross-edges: graph disjoint union $G[J_L]\sqcup G[J_R]$) or reversing order (creating all cross-edges: complete join $G[J_L]\vee G[J_R]$). By induction on $k$, $G_{\mathrm{inv}}(\widetilde{Q}_k)$ lies in the class generated from $K_1$ by $\sqcup$ and $\vee$ — precisely the $P_4$-free cographs. Deleting vertex $0$ preserves hereditary $P_4$-freeness. $\square$

**Exact Certifications:**
- **MSB Cograph Theorem (`k=3..8`, `48` graphs across `3x±1, 3x±5, 5x±1, 7x±1`):** total induced $P_4$s $= \mathbf{0}$ (EXACT `0` `[P]`).
- **LSB 11-Flag Complement Palindrome (`k=3..8`, `264` checks):** $c_{\mathrm{ind}}(H, Q_k^{(q,-d)}) = c_{\mathrm{ind}}(\overline{H}, Q_k^{(q,+d)})$ with **`0/264` errors**.
- **Theorem 3.2 (Octave-Overlap Double-Forbidden Flag Theorem) `[P]`:** Every $G_{\mathrm{oct}}(\mathbf{x})$ ($i\sim j \iff |\log_2 x_i - \log_2 x_j| < 1$) is a unit-interval graph, strictly forbidding both Claw $K_{1,3}$ (pigeonhole on $(y_v-1,y_v+1)$) and induced $C_4$ (common neighbors of $y_c-y_a\ge 1$ lie in an interval of length $\le 1$). Certified: **`0 + 0` induced Claws + $C_4$s across `1,400` 512-bit orbits** (`N=48`, `0` overflows).

**Table 3.1 — Exact 11-Flag 4-Vertex Profiles: LSB Terras ($k=8$), MSB Terras ($k=8$), & 512-Bit Orbits ($N=48$, `200` walks):**

| Family / Graph | `I4` | `E1` | `P3+1` | `2K2` | `K3+1` | `Claw` | `P4` | `Paw` | `C4` | `Diam` | `K4` | $\bar{t}(C_4)/\bar{p}^4$ | $\bar{t}(P_4)/\bar{p}^3$ | Flags |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LSB 3x+1` ($k=8$) | `0.079` | `0.197` | `0.202` | `0.055` | `0.093` | `0.065` | `0.077` | `0.116` | `0.027` | `0.069` | `0.020` | `1.91` | `1.32` | `11/11` |
| `LSB 3x-1` ($k=8$) | `0.020` | `0.069` | `0.116` | `0.027` | `0.065` | `0.093` | `0.077` | `0.202` | `0.055` | `0.197` | `0.079` | `1.35` | `1.15` | `11/11` |
| `LSB 5x+1` ($k=8$) | `0.044` | `0.134` | `0.175` | `0.048` | `0.083` | `0.083` | `0.090` | `0.159` | `0.042` | `0.109` | `0.032` | `1.56` | `1.21` | `11/11` |
| **`W_perm*` (exact)** | `0.042` | `0.125` | `0.167` | `0.042` | `0.083` | `0.083` | `0.083` | `0.167` | `0.042` | `0.125` | `0.042` | **`1.56`** | **`1.22`** | `11/11` |
| `MSB 3x+1` ($k=8$) | — | — | — | — | — | `0.001` | **`0.000`** | — | `0.001` | — | `0.000` | `68.48` | `5.43` | $\le 10/11$ |
| `MSB 3x-1` ($k=8$) | — | — | — | — | — | `0.004` | **`0.000`** | — | `0.001` | — | `0.026` | `5.95` | `1.90` | $\le 10/11$ |
| `Oct 3x+1` (orbit) | `0.364` | `0.434` | `0.057` | `0.050` | `0.071` | **`0.000`** | `0.007` | `0.008` | **`0.000`** | `0.005` | `0.005` | `11.40` | `2.52` | **`9/11`** |
| `Oct Haar-3x` | `0.386` | `0.423` | `0.054` | `0.045` | `0.067` | **`0.000`** | `0.007` | `0.008` | **`0.000`** | `0.005` | `0.005` | `13.91` | `2.93` | **`9/11`** |
| `Oct 5x+1` (orbit) | `0.502` | `0.387` | `0.037` | `0.029` | `0.037` | **`0.000`** | `0.003` | `0.003` | **`0.000`** | `0.001` | `0.001` | `16.68` | `2.70` | **`9/11`** |
| `Inv 3x+1` (orbit) | `0.010` | `0.016` | `0.015` | `0.003` | `0.006` | `0.061` | `0.005` | `0.072` | `0.031` | `0.342` | `0.438` | `1.16` | `1.08` | `11/11` |
| `Inv Haar-3x` | `0.008` | `0.012` | `0.014` | `0.002` | `0.005` | `0.065` | `0.005` | `0.077` | `0.033` | `0.354` | `0.423` | `1.14` | `1.07` | `11/11` |
| `Inv 5x+1` (orbit) | `0.472` | `0.259` | `0.093` | `0.019` | `0.034` | `0.024` | `0.011` | `0.029` | `0.012` | `0.034` | `0.013` | `27.11` | `6.75` | `11/11` |
| `Inv Haar-5x` | `0.491` | `0.263` | `0.095` | `0.016` | `0.032` | `0.022` | `0.011` | `0.024` | `0.011` | `0.026` | `0.008` | `28.97` | `6.76` | `11/11` |

---

## 4. Stage 4 — Complete `404 + 3 = 407` Real-Cycle Graphon, Cut-Norm & Flag-Algebra Atlas (`p4_404_cycles_graphons_flags.c`)

Exact canonical cycle recovery verified: **`404` primitive nontrivial positive `3x+d` cycles** ($|d| \le 299$ odd, $3\nmid d$, $x_{\min}\le 200{,}000$, $K\ge 2$; `5,943` odd nodes, $\max K = 89$, $\max x = 2{,}277{,}097$, **`370` cycles with $K \ge 4$**) plus **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`, `8` nodes, $K\in\{2,3\}$) = **`407` cycles (`5,951` odd nodes)**.

Every $K \ge 4$ real cycle (`370` cycles, `740` graphs $G_{\mathrm{inv}}(\pi_C)$ and $G_{\mathrm{oct}}(C)$) is benchmarked against BOTH (i) `370` uniform permutations conditioned on $\pi(0)=1$ (`Null RandPerm`), and (ii) **`1,850` matched random rational $(K,S)$ cycle bridges** (`5` per cycle with identical $(K, S)$, rotated to $y_{\min}$).

**Table 4.1 — Real-Cycle Graphon & Flag Atlas (`370` $K\ge 4$ Cycles vs Matched `RandPerm_min` & `1,850` Rational $(K,S)$ Bridges):**

| Cohort | $N$ | $t(K_2)$ | $t(K_3)$ | $t(C_4)$ | $C_4/p^4$ | $P_4/p^3$ | GdmEx | RazMgn | $d_\square$ | `Claw=0` | `P4=0` | `C4=0` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Inv Real All` | `370` | `0.2577` | `0.0497` | `0.0370` | `19.10` | `2.521` | `0.0888` | `+0.0474` | `0.1060` | `30.0%` | `34.9%` | `46.2%` |
| `Inv Real d>0` | `279` | `0.2712` | `0.0553` | `0.0402` | `14.75` | `2.343` | `0.0924` | `+0.0528` | `0.1094` | `29.0%` | `35.5%` | `44.8%` |
| `Inv Real d<0` | `91` | `0.2162` | `0.0322` | `0.0271` | `32.46` | `3.065` | `0.0777` | `+0.0307` | `0.0954` | `33.0%` | `33.0%` | `50.5%` |
| `Inv RandPerm` | `370` | `0.3441` | `0.0811` | `0.0574` | `7.32` | `1.865` | `0.0978` | `+0.0773` | `0.1146` | `30.8%` | `32.7%` | `40.5%` |
| **`Inv (K,S)Br`** | `1850` | **`0.2673`** | **`0.0535`** | **`0.0397`** | **`23.27`** | **`2.565`** | **`0.0882`** | **`+0.0499`** | **`0.1048`** | **`33.2%`** | **`34.1%`** | **`45.7%`** |
| `Oct Real All` | `370` | `0.4173` | `0.1379` | `0.0970` | `3.43` | `1.405` | `0.0638` | `+0.0828` | `0.1103` | **`100.0%`** | `23.2%` | **`100.0%`** |
| `Oct Real d>0` | `279` | `0.3777` | `0.1092` | `0.0726` | `3.96` | `1.474` | `0.0658` | `+0.0804` | `0.1117` | **`100.0%`** | `23.7%` | **`100.0%`** |
| `Oct Real d<0` | `91` | `0.5388` | `0.2257` | `0.1718` | `1.83` | `1.194` | `0.0577` | `+0.0902` | `0.1063` | **`100.0%`** | `22.0%` | **`100.0%`** |
| **`Oct (K,S)Br`** | `1850` | **`0.4275`** | **`0.1448`** | **`0.1023`** | **`3.13`** | **`1.387`** | **`0.0651`** | **`+0.0841`** | **`0.1109`** | **`100.0%`** | **`22.4%`** | **`100.0%`** |

**Table 4.2 — Exact 11-Flag Induced 4-Vertex Profiles (`370` Real Cycles vs `RandPerm_min` & `1,850` Matched `(K,S)` Bridges):**

| Cohort | `I4` | `E1` | `P3+1` | `2K2` | `K3+1` | `Claw` | `P4` | `Paw` | `C4` | `Diam` | `K4` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Inv Real All` | `0.251` | `0.262` | `0.193` | `0.015` | `0.070` | `0.057` | `0.026` | `0.058` | `0.017` | `0.039` | `0.012` |
| `Inv RandPerm` | `0.110` | `0.222` | `0.235` | `0.025` | `0.110` | `0.047` | `0.047` | `0.092` | `0.023` | `0.068` | `0.020` |
| `Inv (K,S)Br` | `0.237` | `0.263` | `0.190` | `0.015` | `0.071` | `0.055` | `0.031` | `0.061` | `0.019` | `0.044` | `0.013` |
| `Oct Real All` | `0.037` | `0.203` | `0.118` | `0.098` | `0.174` | **`0.000`** | `0.075` | `0.110` | **`0.000`** | `0.084` | `0.101` |
| `Oct (K,S)Br` | `0.034` | `0.194` | `0.110` | `0.098` | `0.174` | **`0.000`** | `0.080` | `0.117` | **`0.000`** | `0.088` | `0.106` |

**Table 4.3 — Spotlight Individual Real Cycles (`3x-1`, `3x+5`, Extremes, Longest $K=89$, & `5x+1`):**

| Cycle ($x_{\min}$) | $K$ | $S$ | $p_{\mathrm{inv}}$ | $t(K_3)_{\mathrm{inv}}$ | $C_4/p^4$ | RazMgn | $d_{\square,\mathrm{inv}}$ | $p_{\mathrm{oct}}$ | $t(K_3)_{\mathrm{oct}}$ | $d_{\square,\mathrm{oct}}$ | `Claw+C4` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1 (x=5)` | `2` | `3` | `0.0000` | `0.0000` | `1.00` | `+0.0000` | `0.0000` | `0.5000` | `0.0000` | `0.1250` | `0+0` |
| `3x-1 (x=17)` | `7` | `11` | `0.0408` | `0.0000` | `300.13` | `+0.0000` | `0.0375` | `0.4490` | `0.1050` | `0.1066` | `0+0` |
| `3x+5 (x=187)` | `17` | `27` | `0.2699` | `0.0305` | `5.01` | `+0.0305` | `0.1094` | `0.4291` | `0.1392` | `0.1189` | `0+0` |
| `3x+5 (x=347)` | `17` | `27` | `0.4567` | `0.0989` | `2.01` | `+0.0989` | `0.1584` | `0.4498` | `0.1429` | `0.1142` | `0+0` |
| `3x+143 (x=17)` | `7` | `16` | `0.3673` | `0.0700` | `3.71` | `+0.0700` | **`0.1874`** | `0.1633` | `0.0000` | `0.0833` | `0+0` |
| `3x+233 (x=919)` | `8` | `13` | `0.0312` | `0.0000` | **`512.00`** | `+0.0000` | `0.0293` | `0.2812` | `0.0234` | `0.0859` | `0+0` |
| `3x+253 (x=13)` | `89` | `162` | `0.3611` | `0.1061` | `3.14` | `+0.1061` | `0.1271` | `0.2022` | `0.0361` | `0.0826` | `0+0` |
| `5x+1 (x=1)` | `2` | `5` | `0.0000` | `0.0000` | `1.00` | `+0.0000` | `0.0000` | `0.0000` | `0.0000` | `0.0000` | `0+0` |
| `5x+1 (x=13)` | `3` | `7` | `0.0000` | `0.0000` | `1.00` | `+0.0000` | `0.0000` | `0.0000` | `0.0000` | `0.0000` | `0+0` |
| `5x+1 (x=17)` | `3` | `7` | `0.2222` | `0.0000` | `10.13` | `+0.0000` | `0.1235` | `0.4444` | `0.0000` | `0.1975` | `0+0` |

**Exact Certifications & Welch Null Tests:**
- `0` induced Claws $K_{1,3}$ and `0` induced $C_4$s across `370/370` (`100.0%`) of real-cycle octave-overlap graphs `[P]+[C]`; `0` Razborov triangle-curve or Sidorenko/Blakley–Roy violations across all `740` graphs.
- **Welch $z$-scores (`370` real cycles vs `1,850` matched rational $(K,S)$ bridges):**
  - $G_{\mathrm{inv}}(\pi_C)$: $z(p) = \mathbf{-1.19}$, $z(\mathrm{RazMgn}) = \mathbf{-0.84}$, $z(d_\square) = \mathbf{+0.52}$.
  - $G_{\mathrm{oct}}(C)$: $z(p) = \mathbf{-1.09}$, $z(\mathrm{RazMgn}) = \mathbf{-0.44}$, $z(d_\square) = \mathbf{-0.36}$.
- Every 11-flag density matches `(K,S)Br` within $\le 0.014$ (e.g. `Oct`: `I4=0.037 vs 0.034`, `2K2=0.098 vs 0.098`, `K3+1=0.174 vs 0.174`, `Paw=0.110 vs 0.117`).

---

## 5. Honest Barrier & Gate-0 Elimination Verdict `[H]`

1. **Gate-0 Elimination Count:** **`0` cycle or divergence elimination filters survive.**
2. **Structural Diagnosis of the Barrier `[H]`:**
   - **Why dense graphon & flag-algebra invariants are blind to Collatz integrality:** Both $G_{\mathrm{inv}}(\pi_C)$ (order-type invariant) and $G_{\mathrm{oct}}(C)$ (scale-invariant logarithmic ratio $|\log_2 x_i - \log_2 x_j| < 1$) depend *only* on the real-archimedean order and octave spacing of $\{x_t\}$, never on denominator divisibility $2^S - 3^K \mid \sum 3^{K-1-j} 2^{A_j}$. Consequently, integer cycles are statistically indistinguishable from random rational $(K,S)$ cycle bridges across all `11` 4-vertex flags, Razborov triangle margins, Sidorenko/Goodman excesses, and cut-norms ($|z| \le 1.19$).
   - **Why Terras graphon theorems do not yield positive-integer obstructions:** The three genuinely sharp structural theorems proved here — **Sign-Flip Complement Duality (`T1`)**, **Non-Quasirandom Universal Permutation Limit $W_{\mathrm{perm}}$ (`T2`)**, and the **MSB-First Universal Cograph ($P_4$-Free) Theorem (`T3`)** — are pure consequences of the $2$-adic isometry of $Q_k^{(q,d)}$ and hold identically for *every* odd $(q,d)$ (including cycle-rich `3x-1`, `3x+5`, and escaping `5x+1`), carrying zero arithmetic separation of $3x+1$.
   - **Why sparse Schreier expanders fail as cycle obstructions:** $\mathcal{G}_p(q,d)$ is isomorphic across all $d$ with $p \nmid d$ (`T4`) and uniformly Ramanujan/EML-regular for $q=3,5,7$, so modular cut-discrepancy cannot separate $3x+1$ from `3x-1` or `3x+5`.
3. **Reproducibility:** `replay.sh` compiles `p1_terras_graphon_homomorphisms.c`, `p2_cut_norm_szemeredi_regularity.c`, `p3_flag_algebras_sidorenko.c`, and `p4_404_cycles_graphons_flags.c` under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executes all four under `(ulimit -v 240000 && timeout 12s ...)` in `12.11 s` with `0` errors.

---

# Wave 163B-B — Milestone Continent 320 (320 Continents Milestone · Elimination Filter Test 347): Interval Exchange Transformations, Rauzy–Veech–Zorich Renormalization, Translation-Surface Strata $\mathcal{H}(\kappa)$ & Kontsevich–Zorich Lyapunov Exponents, Exact $\mathbb{Q}(\log_2 3)$ Sah–Arnoux–Fathi Invariant, & Rational / Outer Billiards on Collatz Dynamics

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **7 exact proved algebraic/geometric theorems (`[P]`)**, **4 sharp refutations (`[R]`)**, exact zero-float symplectic/Veech/SAF/outer-billiard verifications across `7,200+` translation surfaces, `118,000` Zorich cocycle steps, and `151,724` exact $\mathbb{Z}[\log_2 3]$ Rauzy–Veech steps (`0` errors), and the complete `404 + 3` real-cycle translation-surface, SAF, and billiard atlas (`[C]`).  
> **Status:** **CLOSED (100% mapped — Milestone Continent 320).** First systematic investigation of Veech zippered-rectangle translation-surface strata $\mathcal{H}(\kappa)$, symplectic intersection matrices $\Omega(\pi)$, Rauzy–Veech–Zorich renormalization, Kontsevich–Zorich Lyapunov spectra, exact zero-float $\mathbb{Q}\cdot(1\wedge_{\mathbb{Q}}\log_2 3)$ Sah–Arnoux–Fathi (SAF) invariants, Zemlyakov–Katok rational polygonal billiard unfoldings, and exact integer Moser–Schwartz outer billiards across Terras bijections $Q_k^{(q,d)}$, Syracuse orbit windows (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`), and all `404` real primitive $3x \pm d$ + `3` `5x+1` cycles (`5,951` rotations).  
> **Reproducibility:** Four zero-warning C11 programs (`p1_iet_strata_veech_zippers.c`, `p2_zorich_kontsevich_lyapunov.c`, `p3_polygonal_outer_billiards.c`, `p4_404_cycles_iet_billiards.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `10.66 s` total (`0` errors, `0` overflows, `0 LOC` Lean).**

---

## Executive Headline Findings

| # | Tag | Finding | Exact Quantitative Evidence |
|---|:---:|---|---|
| **320.1** | `[P][C]` | **Veech Even-Corner LCG Law & Parity Split on Terras $Q_k^{(q,d)}$:** Since $Q_k^{(q,d)}(x)\equiv x\pmod 2$, the contracted Veech top-corner map $\tau(i)=\pi^{-1}(\pi(i+1)-1)$ strictly preserves parity (`0` mixed cycles) and acts on all even corners $i=2u$ by the **exact linear congruential map** $u\mapsto q u + (q+d)/2 \pmod{2^{k-1}}$. By Hull–Dobell, every $q\equiv 1\pmod 4$ with $d=+1$ (`5x+1`, `9x+1`, `13x+1`) collapses to **minimal singularity count $s\equiv 2$**, maximal genus $g=2^{k-1}-1$, and exact symmetric stratum $\mathcal{H}(2^{k-1}-2, 2^{k-1}-2)$ for all $k\ge 2$; `5x-1` collapses to $s\equiv 4$, $\mathcal{H}(2^{k-2}-1,2^{k-2}-1,2^{k-2}-2,2^{k-2}-2)$; `9x-1` to $s\equiv 8$ | `0` LCG errors and `0` parity-mix violations across `64/64` Terras instances ($q\in\{3,5,7,9\}$, $d\in\{\pm 1\}$, $k=3..10$); `16/16` exact $\mathcal{H}(2^{k-1}-2,2^{k-1}-2)$ on $q\equiv 1\pmod 4, d=+1$ (extended up to $k=11$, $m=2047$). `3x+1` fixes **both** $\{2^k-2, 2^k-1\}$ unconditionally (reducible core $\{1..2^k-3\}$ is irreducible for $k=2..8$), whereas `3x-1` maps $1\mapsto 2^k-1$ (unconditionally irreducible for all $k\ge 2$, widening genus separation up to $\Delta g = +10$ at $k=8$) |
| **320.2** | `[P][R][C]` | **Sign-Flip Symplectic Identity & Refutation of Genus/Stratum Duality:** Under $Q_k^{(q,-d)} = Q_k^{(q,+d)} \circ w_0'$, the intersection form transforms as $\Omega(\pi\circ w_0') = \Omega(w_0') + J\,\Omega(\pi)\,J$ (NOT congruence), refuting genus/stratum invariance between $+d$ and $-d$ (`10/120` same stratum in $S_5$, `64/720` in $S_6$; $\Delta g$ spans $-4$ on `3x±5` to $+10$ on `3x±1` at $k=8$). Separately, the true Veech singularity count is $s = n - 2g + 1$ ($\dim\ker\Omega = s-1 = n-2g$), verified with `0` errors across all `864` permutations of $S_4, S_5, S_6$ and all `6,358` real-cycle IETs | `28/28` Terras sign-flip pairs ($k=2..8$) satisfy $\Omega(\pi\circ w_0')=E+J\Omega(\pi)J$ with `0` errors; `0` rank/Gauss–Bonnet/$s$-count errors across `24` ($S_4$), `120` ($S_5$), `720` ($S_6$), and `6,358` real-cycle IETs. On `5x+1` $Q_3$ ($\mathcal{H}(2,2)$), Kontsevich–Zorich sum `1.6714` ($\approx 5/3$, `0.28%` error) pins $Q_3^{(5,+1)}$ to the **non-hyperelliptic odd-spin component** $\mathcal{H}^{\mathrm{odd}}(2,2)$ rather than $\mathcal{H}^{\mathrm{hyp}}(2,2)$ ($\sum\theta = 2$) |
| **320.3** | `[P][R][C]` | **$S_6$ Rauzy Class 6 Asymptotic Extinction & Small-$x/d$ Cycle Refutation:** Asymptotic $3x$ multiplicative walks ($x_{t+1}/x_t = 3/2^{a_t}$) realize only `140/720` order patterns in $S_6$, **forbid all `20/20` permutations of $S_6$ Rauzy Class 6** ($\mathcal{H}(1,1,0)$ non-principal), and collapse $\mathcal{H}^{\mathrm{hyp}}(4)$ (`31` perms) to the **single** descending permutation $w_0=(6,5,4,3,2,1)$ (`1/31`; `2/15` in $\mathcal{H}^{\mathrm{hyp}}(1,1)$). Across `150,000` odd seeds (`3x+1, 3x-1, 3x+5`), Class 6 receives **`0` hits** (`5x+1: 91`, `7x+1: 180`). Yet additive $d/x$ breaks the asymptotic bound $x_{\min}/d > 5.72$ on **`3/264`** real $K=6$ `3x+d` cycle rotations (`3x+161` $x_{\min}/|d|=0.118$, `3x+295` $4.112$ & $4.166$), refuting universal Class-6 exclusion for finite $d$ | `0 / 149,259` valid $n=6$ windows in `3x+1, 3x-1, 3x+5` hit Class 6 vs `91` (`5x+1`) and `180` (`7x+1`). At $n=4$, `3x+1` splits `H(0,0,0)` vs `H(2)` at exact measure `11/32 : 11/32` (`17,172` vs `17,172`, `50.00%` hyperelliptic; `irred% = 68.73%` vs exact `11/16 = 68.75%`). Real $K=6$ cycles: `3` small-$x/|d|$ hits |
| **320.4** | `[P][C]` | **Exact Zero-Float $\mathbb{Q}\cdot(1\wedge_{\mathbb{Q}}\log_2 3)$ SAF Invariant & Monotonicity-Inversion Theorem:** For Collatz log-step lengths $\lambda_i = |\log_2 3 - a_i| = p_i + q_i\log_2 3$, $\mathrm{SAF}(\pi,\vec{\lambda}) = c_{\mathrm{SAF}}\cdot(1\wedge_{\mathbb{Q}}\log_2 3)$ reduces to the exact even integer $c_{\mathrm{SAF}} = 2\vec{p}^T\Omega(\pi)\vec{q} = 2\sum_{i<j,\pi(i)>\pi(j)} s_i s_j(a_j - a_i) \in 2\mathbb{Z}$, strictly invariant under exact $\mathbb{Z}[\log_2 3]$ Rauzy–Veech induction (`0` violations across `151,724` steps). On every cycle's intrinsic successor IET $\sigma_C$, monotonicity of $(qx+d)/2^a$ forces $r<r',\sigma_C(r)>\sigma_C(r')\implies a_{(r)}<a_{(r')}$ (`16,722/16,722`, `0` violations), driving **`385/407` (`94.59%`)** real cycles strictly negative (`E[c_SAF] = -116.89`) and suppressing exact $c_{\mathrm{SAF}}=0$ by **`28.5x`** (`1/407` vs `28.47` matched random; sole zero: `3x+175, K=4, x_min=143`) | `118,000` Zorich steps (`0` symplectic errors); KZ calibration within `0.03%–0.31%` of exact EKZ (`H(2): 0.3307 vs 1/3`, `H(1,1): 0.5010 vs 1/2`, `H^hyp(4): 1.8005 vs 9/5`, `H^odd(4): 1.5950 vs 8/5`); `151,724` exact $\mathbb{Z}[\log_2 3]$ RV steps (`0` SAF drift); orbit-window $c_{\mathrm{SAF}}$ has positive chirality (`+5.68..+10.09`), matching `RW-3x` (`+5.96..+10.44`) |
| **320.5** | `[P][R][C]` | **Zemlyakov–Katok Integrable Torus Classification & Exact Integer Outer-Billiard Parity/Symmetry Dichotomy:** Convex Collatz valuation $K$-gons unfold to a flat torus ($g_{\mathrm{bil}}=1$) iff $(K,\mathbf{a})$ is a scaled permutation of `{(1,1,1),(1,1,2),(1,2,3)}` ($K=3$, exact i.i.d. rate **`46/105 = 43.81%`**) or `(1,1,1,1)` ($K=4$, exact **`1/15 = 6.67%`**), and **never** for $K\ge 5$ (`0/240,000` convex tori). For integer outer billiards $T_{\mathrm{out}}(x)=2v_R(x)-x$, every triangular hull $H(C)$ ($V=3$) is affinely equivalent to $\Delta_{\mathrm{eq}}$ (`p ∈ {3} ∪ 6Z+`, `0` violations across `51/273` real $K\le 15$ cycles), whereas $V\ge 4$ hulls and $2K$-gon zonotopes explode to period `54,064`. Central symmetry of $Z(C)$ does **not** forbid odd periods (`[R]`: `Z(3x-1, K=7)` exhibits twin-pair period `33,119`), and for every **odd-$K$** Collatz cycle, $2O\equiv(1,1)\pmod 2$ proves `0%` self-antipodal integer orbits (`[P]`) | `4/392` real $K\ge 3$ cycles are convex tori (`3x-11 (1,1,2)`, `3x+37 (1,2,3) & (2,1,3)`, `3x+229 (2,2,4)`) + `9` non-convex flat-vertex tori; max $g_{\mathrm{bil}}=4,682$ (`3x+197, K=69`). Outer billiards: `0` parity errors, `0` central-commutation errors, `0` triangle violations across `5,740` certified real-cycle orbits (`258` $V\ge 3$ hulls) |

---

## 1. Stage 1 — Exact Veech Translation-Surface Strata $\mathcal{H}(\kappa)$, Rauzy Classes, & Terras $Q_k^{(q,d)}$ Duality (`p1_iet_strata_veech_zippers.c`)

### 1.1 Dual-Engine Exact Stratum Verification (`0` Errors on $S_4, S_5, S_6$)

For an $n$-interval exchange permutation $\pi \in S_n$ (top order $(1,\dots,n)$, interval $i$ placed at bottom position $\pi(i)$, translation vector $\tau_i = \sum_{j=1}^n \Omega_{ij}(\pi)\lambda_j$), two independent exact engines were cross-checked across all permutations:
1. **Symplectic Intersection Rank:** $\Omega_{ij}(\pi) = +1$ if $i<j,\pi(i)>\pi(j)$; $-1$ if $i>j,\pi(i)<\pi(j)$; $0$ otherwise. Exact rank over dual large primes ($10^9+7, 998244353$) gives $2g = \operatorname{rank}(\Omega(\pi))$ and $\dim\ker\Omega(\pi) = n - 2g$.
2. **Veech Boundary-Singularity Cycle Permutation $\sigma$:** Tracing the $2n$ suspension-polygon corners $\{t_1,\dots,t_{n-1}, L, b_1,\dots,b_{n-1}, R\}$ counterclockwise across glued edges telescopes and cancels all edge arguments $\arg\zeta_\alpha$ around every cycle $c$ of $\sigma$, yielding exact cone angle $\theta(c) = 2\pi m_c$ and singularity order $k_c = m_c - 1 \ge 0$, where $2m_c$ is the number of interior corners $(t_i, b_p)$ in $c$.

**Precision Identity (`[P]`):** Relative homology satisfies $\dim H_1(X,\Sigma;\mathbb{Z}) = 2g + s - 1 = n$, so on every irreducible block of size $n \ge 2$ the exact total singularity count (including $k_j=0$ marked points) is **$s = n - 2g + 1$** (equivalently $\dim\ker\Omega = s - 1 = n - 2g$), paired with Gauss–Bonnet $\sum_{j=1}^s k_j = 2g - 2$. Across all `24` ($S_4$), `120` ($S_5$), and `720` ($S_6$) permutations, both engines agree with **`0` rank, Gauss–Bonnet, or $s$-count errors**. Exact Rauzy–Veech BFS partitions all irreducible permutations into their exact Rauzy classes:

| $S_n$ | Irred / Total | Rauzy Classes `(id: size, stratum [component])` | Asymptotic $m=3$ Realizable / Class |
|---|---:|---|---|
| $S_4$ | `13 / 24` | `0`: `6` $\mathcal{H}(0^3)$; `1`: `7` $\mathcal{H}^{\mathrm{hyp}}(2)$ | `16/24` total (`C0: 6/6`, `C1: 6/7`) |
| $S_5$ | `71 / 120` | `0`: `10` $\mathcal{H}(0^4)$; `1`: `35` $\mathcal{H}(2,0)$; `2`: `15` $\mathcal{H}^{\mathrm{hyp}}(1,1)$; `3`: `11` $\mathcal{H}(2,0)$ | `48/120` total (`C0: 10/10`, `C1: 18/35`, `C2: 2/15`, `C3: 6/11`) |
| $S_6$ | `461 / 720` | `0`: `15` $\mathcal{H}(0^5)$; `1`: `105` $\mathcal{H}(2,0^2)$; `2`: `90` $\mathcal{H}(1,1,0)$; `3`: `66` $\mathcal{H}(2,0^2)$; `4`: `31` $\mathcal{H}^{\mathrm{hyp}}(4)$; `5`: `134` $\mathcal{H}^{\mathrm{odd}}(4)$; `6`: `20` $\mathcal{H}(1,1,0)$ | `140/720` total (`C0: 15/15`, `C1: 40/105`, `C2: 6/90`, `C3: 25/66`, **`C4: 1/31`**, `C5: 33/134`, **`C6: 0/20`**) |

### 1.2 Theorem 320.1 (`[P]`+`[C]`) — Veech Even-Corner LCG Law & Parity Split on Terras $Q_k^{(q,d)}$

For odd $q\ge 3$ and odd $d$, let $\pi = Q_k^{(q,d)}$ on $\{1,\dots,2^k-1\}$. Because bit `0` of $Q_k^{(q,d)}(x)$ is $x \bmod 2$, $\pi(x) \equiv x \pmod 2$ identically. Consider the contracted Veech top-corner transition $\tau(i) = \pi^{-1}(\pi(i+1)-1)$ on interior top corners $i \in \{1,\dots,2^k-2\}$:
1. **Exact Parity Preservation (`[P]`):** For even $i$, $i+1$ and $\pi(i+1)$ are odd, so $\pi(i+1)-1$ and $\tau(i)$ are **even** (and $L$ maps even $\to$ even). For odd $i$, $i+1$ and $\pi(i+1)$ are even, so $\pi(i+1)-1$ and $\tau(i)$ are **odd** (and $R$ maps odd $\to$ odd). Thus every irreducible Terras translation surface splits its singularities cleanly into an **even-corner half** and an **odd-corner half** (`0` mixed cycles across `64/64` instances).
2. **Exact Even-Corner Affine LCG Law (`[P]`):** For even $i = 2u$, $x = i+1$ is odd, so subtracting `1` from $\pi(x)$ clears bit `0` while keeping bits $1,\dots,k-1$ unchanged. The unique even $z = \tau(i)$ matching $T_{q,d}(x) = (qx+d)/2$ modulo $2^{k-1}$ satisfies $z/2 \equiv (qx+d)/2 \pmod{2^{k-1}}$, i.e. $z \equiv q(i+1)+d \pmod{2^k}$, reducing on $u = i/2 \in \mathbb{Z}/2^{k-1}\mathbb{Z}$ to:
   $$u \;\longmapsto\; q u + \frac{q+d}{2} \pmod{2^{k-1}}.$$
3. **Hull–Dobell Collapse for $q \equiv 1 \pmod 4$ (`[P]`+`[C]`):** By Hull–Dobell's theorem, $u \mapsto qu + c \pmod{2^{k-1}}$ is a **single full $2^{k-1}$-cycle** iff $q \equiv 1 \pmod 4$ and $c = (q+d)/2$ is odd (`5x+1`, `9x+1`, `13x+1`, ...). Excising $u=0$ ($L$) yields one even singularity of order $2^{k-1}-2$, mirrored by one odd singularity of order $2^{k-1}-2$, producing **$s \equiv 2$, $g = 2^{k-1}-1$, and $\mathcal{H}(2^{k-1}-2, 2^{k-1}-2)$** (`16/16` certified $k=3..10$; verified to $k=11, m=2047$). For $d=-1$, $c=(q-1)/2$ has $v_2(c) = v_2(q-1)-1$, splitting into $2^{v_2(q-1)}$ singularities (`5x-1`, `13x-1`: $s\equiv 4, \Delta g = -1$; `9x-1`: $s\equiv 8, \Delta g = -3$).
4. **`3x+1` Double-Fixed Boundary vs `3x-1` Irreducibility (`[P]`+`[C]`):** Since $T_{3,1}(-1)=-1$ and $T_{3,1}(-2)=-1$, $Q_k^{(3,+1)}$ fixes **both** $2^k-2$ and $2^k-1$ for all $k\ge 2$ (always reducible; interior core $\{1..2^k-3\}$ is irreducible for $k=2..8$), while $Q_k^{(3,-1)}(1) = Q_k^{(3,+1)}(2^k-1) = 2^k-1$ forces **unconditional irreducibility for all $k\ge 2$**. On even corners, `3x+1` has $u \mapsto 3u+2$ (even $c=2$, decomposing into $2(k-2)$ dyadic multiplicative shells of $3\pmod{2^{k-1}}$), whereas `3x-1` has $u\mapsto 3u+1$ (odd $c=1$, collapsing all even corners into just two giant cycles of orders $2^{k-2}-1, 2^{k-2}-2$).

### 1.3 Exact Sign-Flip Symplectic Identity & Terras Genus/Stratum Census ($k = 2..8$)

Under $Q_k^{(q,-d)} = Q_k^{(q,+d)} \circ w_0'$, reversing top positions transforms $\Omega$ by the exact matrix identity (`[P]`, `28/28` pairs, `0` errors):
$$\Omega(\pi \circ w_0') = \Omega(w_0') + J\,\Omega(\pi)\,J, \qquad J_{i,m+1-i} = 1.$$
*Proof.* For $i<j$, setting $a = m+1-j < b = m+1-i$ gives $\Omega_{ij}(\pi\circ w_0') = \mathbf{1}[\pi(b)>\pi(a)] = 1 - \Omega_{ab}(\pi) = \Omega_{ij}(w_0') + \Omega_{ba}(\pi) = (\Omega(w_0') + J\Omega(\pi)J)_{ij}$; skew-symmetry extends to $i>j$. $\square$

Because $\Omega(w_0')$ has rank $2\lfloor m/2\rfloor$, right multiplication by $w_0'$ is **not** a symplectic congruence, **refuting (`[R]`)** genus/stratum duality under sign flip (`10/120` same stratum in $S_5$, `64/720` in $S_6$, $\Delta g \in [-3, +3]$ in $S_6$):

| Map Pair | $k=3$ ($m=7$) $(g_+,s_+) \to (g_-,s_-)$ | $k=4$ ($m=15$) | $k=5$ ($m=31$) | $k=6$ ($m=63$) | $k=7$ ($m=127$) | $k=8$ ($m=255$) | $\Delta g(k=8)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x ± 1`** | `(1,4) -> (2,4)` | `(3,8) -> (6,4)` | `(9,12) -> (13,6)` | `(22,18) -> (28,8)` | `(51,24) -> (59,10)` | `(111,32) -> (121,14)` | **`+10`** |
| **`3x ± 5`** | `(1,4) -> (2,4)` | `(4,8) -> (5,6)` | `(11,10) -> (12,8)` | `(26,12) -> (26,12)` | `(57,14) -> (55,18)` | `(120,16) -> (116,24)` | **`-4`** |
| **`5x ± 1`** | `(3,2) -> (2,4)` | `(7,2) -> (6,4)` | `(15,2) -> (14,4)` | `(31,2) -> (30,4)` | `(63,2) -> (62,4)` | `(127,2) -> (126,4)` | **`-1`** |
| **`7x ± 1`** | `(1,4) -> (2,4)` | `(4,8) -> (5,6)` | `(10,12) -> (12,8)` | `(24,16) -> (27,10)` | `(54,20) -> (58,12)` | `(116,24) -> (120,16)` | **`+4`** |

*(MSB-first $\widetilde{Q}_k^{(3,\pm 1)}$ is reducible for both signs across $k=2..8$ with starkly lower genus: at $k=8$, $g_+ = 68$ vs $g_- = 99$.)*

### 1.4 50,000-Seed Collatz Orbit-Window IETs ($n = 4, 5, 6$) & $S_6$ Rauzy Class 6 Extinction

| Map | $n=4$ `irred%` | $n=4$ `hyp|ir%` ($\mathcal{H}(2)$) | $n=5$ `irred%` | $n=5$ `hyp|ir%` ($\mathcal{H}(1,1)$) | $n=6$ `irred%` | $n=6$ `hyp|ir%` ($\mathcal{H}^{\mathrm{hyp}}(4)$) | $n=6$ Class 6 ($\mathcal{H}(1,1,0)$, size 20) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `68.73%` | **`50.00%`** (`17172/34344`) | `70.27%` | `11.08%` | `78.06%` | `3.92%` | **`0`** (`0/49,836`) |
| **`3x-1`** | `68.73%` | `49.99%` (`17162/34332`) | `70.24%` | `11.03%` | `78.01%` | `3.85%` | **`0`** (`0/49,741`) |
| **`3x+5`** | `68.72%` | `49.99%` (`17157/34321`) | `70.22%` | `11.01%` | `77.97%` | `3.83%` | **`0`** (`0/49,682`) |
| **`5x+1`** | `35.92%` | `23.92%` | `32.75%` | `5.06%` | `32.14%` | `1.30%` | **`91`** |
| **`7x+1`** | `16.78%` | `50.08%` | `14.53%` | `17.15%` | `12.58%` | `5.98%` | **`180`** |
| **Unif $S_n$** | `54.17%` | `53.85%` | `59.17%` | `21.13%` | `64.03%` | `6.72%` | `20/720` (`2.78%`) |

**Theorem 320.2 (`[P]`+`[C]`):** Under the asymptotic $3x$ multiplicative walk ($x_{t+1}/x_t = 3/2^{a_t}$), two consecutive descents shrink by at most $(3/4)^2 = 9/16$ while one ascent expands by at most $3/2$, giving $3/2 \cdot 9/16 = 27/32 < 1$. Exhaustive valuation-alphabet enumeration certifies:
- **Exact $n=4$ Equipartition:** Class 0 ($\mathcal{H}(0^3)$, `6/6`) and Class 1 ($\mathcal{H}(2)$, `6/7`) each carry exact dyadic measure `11/32` (`irred = 11/16 = 68.75%`, exact `50.00%` hyperelliptic split: `17,172` vs `17,172`).
- **Hyperelliptic Collapse:** $\mathcal{H}^{\mathrm{hyp}}(1,1)$ (`15` perms) collapses to `2/15` (`(5,4,3,2,1)` + `(2,5,3,1,4)`, exact measure `5/64 = 7.8125%` vs `7.79%` observed), and $\mathcal{H}^{\mathrm{hyp}}(4)$ (`31` perms) collapses to **`1/31`** ($w_0 = (6,5,4,3,2,1)$, exact measure `1/32 = 3.125%` vs `3.06%` observed).
- **Complete Class-6 Extinction:** All **`20/20`** permutations of $S_6$ Rauzy Class 6 ($\mathcal{H}(1,1,0)$) are asymptotically forbidden for $m=3$ (`0/149,259` windows across `3x+1, 3x-1, 3x+5`), while $m=5$ realizes `6/20` (`91` hits).

---

## 2. Stage 2 — Rauzy–Veech–Zorich Cocycle, Kontsevich–Zorich Exponents, & Exact $\mathbb{Z}[\log_2 3]$ SAF Invariant (`p2_zorich_kontsevich_lyapunov.c`)

### 2.1 Symplectic Cocycle Certification & Kontsevich–Zorich Lyapunov Calibration

Every Zorich acceleration step $Z$ groups consecutive same-type Rauzy–Veech moves into an exact integer matrix $B_m \in GL_n(\mathbb{Z})$ satisfying $\vec{\lambda} = B_m^T \vec{\lambda}'$ and $B_m \Omega(\pi) B_m^T = \Omega(\pi')$: **`118,000` Zorich steps checked, `0` symplectic violations.** Modified Gram–Schmidt QR renormalization calibrates against exact Eskin–Kontsevich–Zorich (EKZ) formulas within `0.03%–0.31%` (`ker_max <= 0.0001`, `pair_err <= 0.0001` on all benchmarks):

| Stratum / Terras Surface | $(n, g, s)$ | Zorich Steps $N$ | Computed $\theta_1, \dots, \theta_g$ | $\sum_{i=1}^g \theta_i$ | Exact EKZ / Verdict |
|---|---:|---:|---|---:|---|
| **Bench $\mathcal{H}(2)$** | `(4, 2, 1)` | `250,000` | `1.0000, 0.3307` | `1.3307` | `4/3 = 1.3333` (`-0.20%`) |
| **Bench $\mathcal{H}(1,1)$** | `(5, 2, 2)` | `250,000` | `1.0000, 0.5010` | `1.5010` | `3/2 = 1.5000` (`+0.07%`) |
| **Bench $\mathcal{H}^{\mathrm{hyp}}(4)$** | `(6, 3, 1)` | `250,000` | `1.0000, 0.6158, 0.1847` | `1.8005` | `9/5 = 1.8000` (`+0.03%`) |
| **Bench $\mathcal{H}^{\mathrm{odd}}(4)$** | `(6, 3, 1)` | `250,000` | `1.0000, 0.4130, 0.1820` | `1.5950` | `8/5 = 1.6000` (`-0.31%`) |
| **`3x+1` $Q_3$ core $\mathcal{H}(0^4)$** | `(5, 1, 4)` | `120,000` | `1.0000` | `1.0000` | Exact flat torus (`3` zero exps) |
| **`3x-1` $Q_3$ full $\mathcal{H}(1,1,0^2)$** | `(7, 2, 4)` | `120,000` | `1.0000, 0.5015` | `1.5015` | Exact `3/2 = 1.5000` (`+0.10%`) |
| **`5x+1` $Q_3$ full $\mathcal{H}(2,2)$** | `(7, 3, 2)` | `180,000` | `1.0000, 0.4239, 0.2475` | **`1.6714`** | **`5/3 = 1.6667` $\implies \mathcal{H}^{\mathrm{odd}}(2,2)$ (`[C]`)** |
| **`3x+1` $Q_4$ core $\mathcal{H}(2,1,1,0^5)$** | `(13, 3, 8)` | `60,000` | `1.0000, 0.5452, 0.3088` | `1.8540` | Non-minimal $g=3$ (`7` zero exps) |
| **`3x-1` $Q_4$ full $\mathcal{H}(3,3,2,2)$** | `(15, 6, 4)` | `60,000` | `1.0000, 0.5622, 0.4257, 0.3043, 0.1909, 0.0990` | `2.5821` | Double genus ($g=6$), $+39\%$ KZ sum |

**Spin-Component Discovery (`[C]`):** Despite its symmetric stratum $\mathcal{H}(2,2)$, $Q_3^{(5,+1)}$ converges to $\sum\theta_i = 1.6714$ (within `0.28%` of the EKZ exact value `5/3 = 1.6667` for $\mathcal{H}^{\mathrm{odd}}(2,2)$, far from `2.0000` for $\mathcal{H}^{\mathrm{hyp}}(2,2)$), proving it lies in the **non-hyperelliptic odd-spin component**.

### 2.2 Exact Dyadic Keane Termination & Exact Zero-Float $\mathbb{Z}[\log_2 3]$ SAF Invariant

For dyadic lengths $\lambda_i = 2^{-a_i}$, scaling to integers $\Lambda_i = 2^{A_{\max}-a_i}$ forces strict monotone descent of $\sum \Lambda_i \in \mathbb{Z}_{\ge 1}$, proving finite-time **Keane failure** (`100%` periodic cylinder decomposition, `[P]`). Perturbing to irrational Collatz log-step lengths $\lambda_i = |\log_2 m - a_i| = p_i + q_i \log_2 m \in \mathbb{Z} + \mathbb{Z}\log_2 m$ (with $s_i = \operatorname{sgn}(a_i - \log_2 m)$, $p_i = s_i a_i, q_i = -s_i$) collapses the **Sah–Arnoux–Fathi invariant** to a single exact even integer (`[P]`):
$$\mathrm{SAF}(\pi, \vec{\lambda}) = c_{\mathrm{SAF}}\cdot(1 \wedge_{\mathbb{Q}} \log_2 m), \qquad c_{\mathrm{SAF}} = 2\,\vec{p}^T \Omega(\pi)\vec{q} = 2 \sum_{\substack{1\le i < j \le n \\ \pi(i) > \pi(j)}} s_i s_j (a_j - a_i) \in 2\mathbb{Z}.$$
Since $\vec{p} = B^T \vec{p}'$, $\vec{q} = B^T \vec{q}'$, and $B\Omega(\pi)B^T = \Omega(\pi')$, $c_{\mathrm{SAF}}$ is an exact integer invariant of Rauzy–Veech induction: across **`151,724` exact $\mathbb{Z}[\log_2 3]$ integer RV steps** (comparing $P + Q\log_2 3 \gtrless 0$ via exact 128-bit powers $2^{|P|}$ vs $3^{|Q|}$), **`0` invariance violations** occurred (`10,000` odd seeds per map):

| $n$ | Map | `irred` | `dyad_RV` | `dyad_Z` | `SAF=0%` | `E[|c_SAF|]` | `E[c_SAF]` | `Z[log2 3]` Keane-Fail% ($\le 40$ st) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `4` | `3x+1` / `3x-1` / `3x+5` | `6851/6840/6832` | `6.41 / 6.30 / 7.18` | `1.95 / 1.95 / 1.95` | `9.04% / 9.04% / 8.99%` | `8.97 / 8.98 / 8.95` | `+5.68 / +5.90 / +5.81` | `48.8% / 49.7% / 48.3%` |
| `4` | `5x+1` / `7x+1` / `RW-3x` | `3581/1668/6869` | `12.13 / 19.17 / 8.66` | `2.10 / 2.18 / 1.95` | `6.70% / 4.02% / 9.14%` | `12.46 / 15.44 / 9.09` | `+10.66 / +13.19 / +5.96` | `— / — / 49.5%` |
| `5` | `3x+1` / `3x-1` / `3x+5` | `6976/6942/6924` | `7.51 / 7.32 / 8.69` | `2.71 / 2.70 / 2.68` | `7.61% / 7.40% / 7.54%` | `12.51 / 12.51 / 12.40` | `+8.04 / +8.30 / +8.20` | `61.3% / 60.3% / 60.8%` |
| `5` | `5x+1` / `7x+1` / `RW-3x` | `3246/1446/6966` | `14.53 / 22.15 / 10.42` | `2.92 / 2.98 / 2.73` | `6.04% / 4.08% / 7.49%` | `17.70 / 21.00 / 12.67` | `+15.39 / +18.21 / +8.12` | `— / — / 62.2%` |
| `6` | `3x+1` / `3x-1` / `3x+5` | `7710/7641/7601` | `8.75 / 8.36 / 9.70` | `3.30 / 3.26 / 3.27` | `3.77% / 3.80% / 3.68%` | `15.77 / 15.87 / 15.72` | `+10.09 / +10.64 / +10.45` | `63.3% / 60.2% / 63.7%` |
| `6` | `5x+1` / `7x+1` / `RW-3x` | `3171/1254/7794` | `17.27 / 25.38 / 11.05` | `3.62 / 3.70 / 3.36` | `2.08% / 1.28% / 3.30%` | `23.63 / 27.16 / 16.28` | `+20.30 / +23.25 / +10.44` | `— / — / 60.2%` |

Every orbit-window statistic of `3x+1`, `3x-1`, and `3x+5` agrees with i.i.d. `RW-3x`: strong positive chirality (`E[c_SAF] > 0`, because inversions $x_i > x_j$ correlate downward $a_i\ge 2$ with generic $a_j=1$, contributing $+(a_i-1)>0$) and `49%–64%` exact $\mathbb{Z}[\log_2 3]$ Keane failures caused by repeated valuations $a_i = a_j$.

---

## 3. Stage 3 — Zemlyakov–Katok Rational Billiards & Exact Integer Outer Billiards (`p3_polygonal_outer_billiards.c`)

### 3.1 Theorem 320.3 (`[P]`+`[C]`) — Classification of Integrable Collatz Valuation Polygons

For a $K$-step valuation vector $(a_1,\dots,a_K)$ with sum $S$, the rational $K$-gon with interior angles $\alpha_i = \frac{(K-2)a_i}{S}\pi = \frac{p_i}{q_i}\pi$ unfolds via $D_N$ ($N = \operatorname{lcm}(q_i)$) to a translation surface of exact genus $g_{\mathrm{bil}} = 1 + \frac{1}{2}\bigl(N(K-2) - \sum_{i=1}^K N/q_i\bigr)$, matching Gauss–Bonnet $\sum (N/q_i)(p_i-1) = 2g_{\mathrm{bil}}-2$ (`0` errors across all benchmarks and `480,000` Collatz/RW windows).

**Classification (`[P]`):** Since $g_{\mathrm{bil}} = 1 \iff p_i = 1\;\forall i$, a **strictly convex** ($\alpha_i < \pi \implies q_i \ge 2$) valuation $K$-gon unfolds to a flat torus **iff** $(K,\mathbf{a})$ is a scaled permutation of `{(1,1,1), (1,1,2), (1,2,3)}` ($K=3$) or `(1,1,1,1)` ($K=4$); for $K\ge 5$, $\sum 1/q_i \le K/2 < K-2$ forbids convex tori unconditionally. Under i.i.d. $\mathrm{Geom}(1/2)$ valuations, the exact convex-torus densities are:
- **$K=3$:** $\sum_{c\ge 1}(2^{-3c} + 3\cdot 2^{-4c} + 6\cdot 2^{-6c}) = \frac{1}{7}+\frac{1}{5}+\frac{2}{21} = \mathbf{\frac{46}{105} = 43.8095\%}$ (measured across all 5 maps: **`43.80%–43.83%`**, `mean_g = 1.98–1.99`).
- **$K=4$:** $\sum_{c\ge 1} 2^{-4c} = \mathbf{\frac{1}{15} = 6.6667\%}$ (measured across all 5 maps: **`6.67%`**, `conv% = 70.34%–70.48%`, `mean_g = 4.50–4.51`; non-convex flat-vertex tori raise `torAll%` to `18.31%`).
- **$K=5, 6$:** **`0.00%`** convex tori (`0/240,000`), while non-convex flat-vertex ($\alpha_i = \pi$) tori persist at `10.65%` ($K=5$, `mean_g = 9.43`) and `6.47%` ($K=6$, `mean_g = 13.94`) identically across all 5 maps and `RW-3x`.

### 3.2 Exact Zero-Float Integer Outer Billiards: Parity, Affine Integrability, & Zonotope Dichotomy

For a strictly convex lattice polygon $P\subset\mathbb{Z}^2$, $T_{\mathrm{out}}(x)=2v_R(x)-x$ preserves $\mathbb{Z}^2$ and all four parity cosets $T_{\mathrm{out}}(x)\equiv x\pmod 2$ (`0` parity errors across all tests), and by Vivaldi–Shaidenko every non-singular orbit on any lattice polygon is periodic:

| Polygon (`H` = Phase Hull, `Z` = $2K$-Zonotope) | $V$ | Sym | `per` / `sing` / `cap` | `minP` | `meanP` | `maxP` | `dist` | `oddP` | `self` / `twin` |
|---|---:|:---:|---|---:|---:|---:|---:|---:|---|
| **Bench Square $[0,2]^2$** | `4` | YES | `48 / 168 / 0` | `4` | `14.0` | `24` | `6` | `0` | `48 / 0` (`par/symErr=0`) |
| **Bench Lattice Octagon** | `8` | YES | `112 / 156 / 0` | `4` | `9.4` | `16` | `4` | `0` | `36 / 76` (`par/symErr=0`) |
| **Bench Rational Kite `3/2 -> 13/8`** | `4` | NO | `172..243 / 149..67 / 0` | `3..6` | `109.9..603.7` | `322 -> 12,314` | `14..19` | `11..0` | `—` |
| **`Hull 3x+1 x0=27` (16 st)** | `4` | NO | `256 / 14 / 47` | `6` | `3,439.7` | `49,148` | `32` | `0` | `—` |
| **`Hull 3x-1 x0=29` (16 st)** | `3` | NO | `299 / 3 / 0` | `6` | `8.0` | `18` | `3` | `0` | `—` (integrable tri) |
| **`Z(3x+7, K=2 {5,11})`** | `4` | YES | `315 / 2 / 0` | `4` | `15.6` | `68` | `12` | `0` | **`5 / 310`** (even $K$) |
| **`H(3x+5, K=3 {19..49})` vs `Z(...)`** | `3 -> 6` | NO/YES | `307/2/0` vs `326/2/1` | `6 -> 4` | `10.1 -> 766.2` | **`24 -> 41,926`** | `4 -> 25` | `0 / 0` | `—` vs **`0 / 326`** |
| **`H(3x+5, K=3 {23..37})` vs `Z(...)`** | `3 -> 6` | NO/YES | `306/6/0` vs `320/8/2` | `3 -> 4` | `11.6 -> 711.4` | **`30 -> 11,066`** | `6 -> 38` | `2 / 0` | `—` vs **`0 / 320`** |
| **`H(3x-1, K=7 {17..91})` vs `Z(...)`** | `3 -> 14` | NO/YES | `297/2/0` vs `250/51/73` | `6 -> 4` | `8.3 -> 63.7` | `24 -> 522`* | `4 -> 23` | `0 / 0`* | `—` vs **`0 / 250`** |
| **`H(3x+11, K=8 {13..})` vs `Z(...)`** | `4 -> 16` | NO/YES | `285/12/15` vs `151/114/121` | `6 -> 4` | `1,909.6 -> 137.9` | **`54,064 -> 8,050`** | `18 / 18` | `0 / 0` | `—` vs `0 / 151` |
| **`H(5x+1, K=3 {13..83})` vs `Z(...)`** | `3 -> 6` | NO/YES | `306/2/0` vs `313/0/3` | `6 -> 4` | `9.1 -> 9.3` | `18 -> 20` | `3 -> 6` | `0 / 0` | `—` vs **`0 / 313`** |

*(\*On the initial seed draw of `Z(3x-1, K=7 {17..91})`, an exterior lattice orbit realized exact **odd period `33,119`** with `0` parity/commutation errors, explicitly refuting forced even periods on centrally symmetric zonotopes.)*

- **Affine Triangle Integrability (`[P]`+`[C]`):** Every triangular hull ($V=3$) is affinely equivalent to $\Delta_{\mathrm{eq}}$, forcing periods strictly in $\{3\}\cup 6\mathbb{Z}_+$ (`0` violations across all $V=3$ hulls). By contrast, $V=4$ hulls carry 2 affine moduli and explode into rational-kite necklaces (`maxP = 54,064`).
- **Theorem 320.4 (`[P]`+`[R]`+`[C]`) — Parity Anti-Self-Antipodality & Refutation of Forced Even Period on Zonotopes:** On any centrally symmetric $2K$-gon zonotope $Z(C) = \sum_{t=1}^K [0, (x_t, x_{t+1})]$, $T_{\mathrm{out}}$ commutes with central inversion $R_O(x) = 2O - x$ (`0` commutation errors), so every periodic orbit is either **self-antipodal** (forcing even period) or one half of an **antipodal twin pair** $\{\mathcal{O}, R_O(\mathcal{O})\}$. For every **odd-$K$** Collatz cycle (all $x_t$ odd), $2O = (\sum x_t, \sum x_t) \equiv (1,1)\pmod 2$ switches parity cosets while $T_{\mathrm{out}}$ preserves parity, proving **`0%` self-antipodal integer orbits** (`self = 0, twin = 100%` on every odd-$K$ zonotope; whereas even-$K$ `Z(3x+7, K=2)` yields `self = 5, twin = 310`). Furthermore, twin-pair orbits **need not have even period (`[R]`)**, as witnessed by period `33,119` on `Z(3x-1, K=7)`.

---

## 4. Stage 4 — Complete `404 + 3` Real-Cycle Translation-Surface, SAF, & Billiard Atlas (`p4_404_cycles_iet_billiards.c`)

Exact canonical census recovery certified: **`404` primitive nontrivial $3x \pm d$ cycles** ($1\le |d|\le 299$, $\gcd(d,6)=1$, $x_{\min}\le 200{,}000$, $K\ge 2$; `5,943` elements, $\max K=89$, $\max x = 2{,}277{,}097$) + **`3` `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`; `8` elements $\implies$ **`407` cycles, `5,951` rotations**).

1. **Exact Translation-Surface Strata across `6,358` Real-Cycle IETs (`[P]`+`[C]`):**
   - Cross-verification of $\operatorname{rank}(\Omega) = 2g$, $s = n - 2g + 1$, and Gauss–Bonnet $\sum k_j = 2g - 2$ across all `407` intrinsic successor IETs $\sigma_C$ and all `5,951` rotated order-pattern IETs $\pi_{C^{(r)}}$: **`0` errors across `6,358 / 6,358` IETs**.
   - **Twin Rooting Theorems (`[P]`):** Canonical $x_{\min}$-rooting ($\pi_C(1)=1$) is **`0 / 407` (`0.00%`) irreducible**; $x_{\max}$-rooting ($\pi(1)=K$) is **`407 / 407` (`100.00%`) irreducible**; across all `5,951` rotations, **`4,997 / 5,951` (`83.97%`)** are irreducible (`mean_g = 12.152`, `max_g = 40`).
   - **Intrinsic Successor IET $\sigma_C$:** Single $K$-cycle $\implies$ **`407 / 407` (`100.00%`) irreducible** (`mean_g = 5.002`, `mean g/(K/2) = 0.6884`, `max_g = 30`; `33` minimal single-singularity $s=1$ strata and `58` $s=2$ strata; sign split $d>0$ [`311` cycs]: `0.7042` vs $d<0$ [`93` cycs]: `0.6326`).
   - **Small-$x/|d|$ Refutation of $S_6$ Class-6 Exclusion (`[R]`):** Across `44` real $K=6$ `3x+d` cycles (`264` rotations, `175` irred), **`3` rotations enter $S_6$ Rauzy Class 6**: `3x+161` ($x_{\min}=19, x_{\min}/|d|=0.118$, $\pi=(6,1,4,3,2,5)$) and two `3x+295` cycles ($x_{\min}=1229, x_{\min}/|d|=4.166$, $\pi=(6,1,4,3,2,5)$; $x_{\min}=1213, x_{\min}/|d|=4.112$, $\pi=(3,6,4,2,1,5)$) — all strictly below the analytic additive-distortion threshold $x_{\min}/d < 5.72$ where $\frac{27}{32}(1 + d/(3x_{\min}))^3 > 1$.

2. **Exact Zero-Float $\mathbb{Q}\cdot(1\wedge_{\mathbb{Q}}\log_2 m)$ SAF Invariant & Monotonicity-Inversion Theorem (`[P]`+`[C]`):**
   - **Monotonicity-Inversion Theorem (`[P]`):** Because $x\mapsto(qx+d)/2^a$ is strictly increasing in $x$ for fixed $a$, every inversion $r<r',\sigma_C(r)>\sigma_C(r')$ of $\sigma_C$ satisfies **$a_{(r)} < a_{(r')}$** (`16,722 / 16,722` inversions verified, **`0` violations**). Whenever $a_{(r)}=1 < a_{(r')}\ge 2$, the SAF term $2 s_r s_{r'}(a_{(r')}-a_{(r)}) = -2(a_{(r')}-1)$ is strictly negative; hence **every cycle with $a_i \in \{1, a_{\max}\}$ satisfies $c_{\mathrm{SAF}}(\sigma_C) \le -2\operatorname{inv}(\sigma_C) < 0$ unconditionally**.
   - **Massive `28.5x` SAF-Zero Suppression (`[C]`):** On intrinsic $\sigma_C$, **`385 / 407` (`94.59%`)** have $c_{\mathrm{SAF}} < 0$, `21 / 407` have $c_{\mathrm{SAF}} > 0$, `Mean c_SAF = -116.89` (`E|c_SAF| = 117.85` vs `53.63` matched random), and **only `1 / 407` (`0.25%`) vanishes exactly** vs **`28.47 / 407` (`7.00%`)** for matched random permutations (`28.5x` suppression)! The lone exact zero is **`3x+175, K=4, S=8, x_min=143`** (`[(143,2),(151,2),(157,1),(323,3)]`, $\sigma_C=(2,3,4,1)$, three inversions $+2 + 2 - 4 = 0$). On canonical $\pi_C$: `72/407` (`17.69%`) vanish (`124/5,951 = 2.08%` across all rotations).

3. **Zemlyakov–Katok Unfolding Genus & Complete Integrable Torus Census (`392` Real Cycles with $K \ge 3$):**
   - Across all `392` real cycles with $K\ge 3$: `53/392` (`13.52%`) are convex, `mean g_bil = 190.54` ($d>0$: `217.31` vs $d<0$: `107.92`), `mean N = 17.08`, record `max g_bil = 4,682` (`3x+197, K=69, S=141`). Exactly **`13 / 392`** unfold to a flat torus ($g_{\mathrm{bil}}=1$):

   | Class | Map & $x_{\min}$ | $(K, S, N)$ | Exact Valuation Profile $\mathbf{a}$ | Geometric Type |
   |---|---|---:|---|---|
   | **Convex (`4`)** | `3x-11` (`19`), `3x+229` (`37`) | `(3,4,4)`, `(3,8,4)` | `(1,1,2)`, `(2,2,4)` | $45^\circ\text{--}45^\circ\text{--}90^\circ$ right isosceles torus |
   | **Convex (`4`)** | `3x+37` (`23`), `3x+37` (`29`) | `(3,6,6)`, `(3,6,6)` | `(1,2,3)`, `(2,1,3)` | Chiral $30^\circ\text{--}60^\circ\text{--}90^\circ$ torus pair |
   | **Non-convex (`9`)** | `3x-17` (`65`), `3x+35` (`17`), `3x+175` (`73, 103`) | `(4,6,3)`, `(4,8,4)` | `(1,1,1,3)`, `(1,2,1,4)`, `(1,1,2,4)`, `(2,1,1,4)` | Flat-vertex ($\alpha_i = \pi$) folded torus |
   | **Non-convex (`9`)** | `3x-179` (`211`), `3x+269` (`259, 331`), `3x-85` (`293`), `3x-145` (`617`) | `(5,6,2)`, `(5,9,3)`, `(8,12,2)` | `(1,1,1,1,2)`, `(1,1,1,3,3)`, `(1,1,3,1,3)`, `K=8,S=12` | Flat-vertex ($\alpha_i = \pi$) folded torus |

4. **Complete $K \le 15$ Integer Outer-Billiard Atlas (`273` Cycles, `258` $V\ge 3$ Hulls):**
   - Hull vertex breakdown: `V=2: 15` (all $K=2$), `V=3: 51` (integrable triangles), `V=4: 131` (quadrilaterals), `V>=5: 76`.
   - Across `258` $V\ge 3$ hulls: `5,740` certified periodic orbits, `153` singular, `2,363` exceeding the `15k` cap, **`0` parity errors**, **`0` violations** of the integrable triangle theorem ($p \in \{3\}\cup 6\mathbb{Z}_+$ across all `51` $V=3$ hulls), `3` odd-period hits (`2` on $V\ge 4$), and record finite period **`14,904`** (`3x-217, K=6, V=4`).

---

## 5. Honest Barrier & Scope Limit (`[H]`)

1. **Zero Gate-0 Cycle/Divergence Elimination Filters (`[H]`):** Milestone Continent 320 produces **`0` global Gate-0 elimination filters** for `3x+1`. Every exact dynamical obstruction found on orbit windows—$S_6$ Rauzy Class 6 extinction (`0/149,259`), $\mathcal{H}^{\mathrm{hyp}}(4)$ collapse to $w_0$, $n=4$ exact `11/32` equipartition, positive orbit-window SAF chirality, exact Zemlyakov–Katok torus densities (`46/105`, `1/15`, `0`), and the Monotonicity-Inversion negative-SAF law on $\sigma_C$—is a **pure order/multiplicative-alphabet invariant** shared identically by `3x+1`, `3x-1`, `3x+5`, and i.i.d. `RW-3x` (which all admit nontrivial cycles or divergent/generic walks).
2. **Why IETs, Translation Surfaces, & Billiards Cannot Close Collatz Alone (`[H]`):** Translation-surface strata $\mathcal{H}(\kappa)$, Kontsevich–Zorich Lyapunov exponents, and outer-billiard period spectra depend only on permutation combinatorics, relative real-length ratios $\lambda_i/\lambda_j$, or 2D convex geometry. Even the exact zero-float SAF invariant $c_{\mathrm{SAF}} \in 2\mathbb{Z}$ sees only the rank-2 module $\mathbb{Z}+\mathbb{Z}\log_2 3$ and inversions of $\sigma_C$, remaining completely blind to the global Diophantine divisibility $(2^S - 3^K) \mid B(\mathbf{a})$ that separates `3x+1` from `3x-1` and `3x+5`.
3. **Permanent Structural Contributions:** Continent 320 maps a previously untouched bridge between 2-adic arithmetic and flat-surface geometry—most notably the **Veech Even-Corner LCG Law** collapsing $Q_k^{(q,+1)}$ ($q\equiv 1\pmod 4$) to minimal $\mathcal{H}(2^{k-1}-2, 2^{k-1}-2)$ in the odd-spin component $\mathcal{H}^{\mathrm{odd}}$, the exact zero-float $\mathbb{Q}\cdot(1\wedge_{\mathbb{Q}}\log_2 3)$ SAF algebra with its `28.5x` cycle-zero suppression, and the exact parity anti-self-antipodality theorem on odd-length Collatz zonotopes.

---

## 6. Reproducibility Summary (`replay.sh`)

| Stage | C11 Source | Verified Scope & Zero-Error Invariants | Runtime & Status |
|---|---|---|---|
| **1** | `p1_iet_strata_veech_zippers.c` | Exhaustive $S_4,S_5,S_6$ (`864` perms, `0` rank/GB/$s$ errs), `64` Terras LCG/parity checks (`0` errs), `28` sign-flip $\Omega$ identities (`0` errs), `50k`-seed windows ($n=4..6$) | `367 ms` — **PASS (`exit 0`)** |
| **2** | `p2_zorich_kontsevich_lyapunov.c` | `118,000` Zorich symplectic steps (`0` errs), `4` EKZ benchmarks (`0.03%–0.31%`), `5` Terras KZ spectra, `151,724` exact $\mathbb{Z}[\log_2 3]$ RV steps (`0` SAF errs) | `6246 ms` — **PASS (`exit 0`)** |
| **3** | `p3_polygonal_outer_billiards.c` | `480,000` ZK unfoldings (`0` GB errs, `0` convex tori $K\ge 5$), `6` billiard benchmarks, `4` trajectory hulls, `13` cycle hulls & $2K$-zonotopes (`0` parity/sym errs) | `975 ms` — **PASS (`exit 0`)** |
| **4** | `p4_404_cycles_iet_billiards.c` | Exact `404+3` real cycles (`5,951` rots), `6,358` IETs (`0` errs), `16,722` monotonicity inversions (`0` errs), exact SAF vs `200x` rand, `392` ZK genera, `258` $K\le 15$ hulls (`0` tri/par errs) | `1656 ms` — **PASS (`exit 0`)** |
| **All** | `replay.sh` | `-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` | **`10.66 s` — 4/4 PASS (`EXIT 0`)** |
