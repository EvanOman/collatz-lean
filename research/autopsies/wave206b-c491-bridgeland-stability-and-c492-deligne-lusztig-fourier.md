# Wave 206B — Continent 491 (Bridgeland Stability Conditions on Triangulated Categories, Harder–Narasimhan Filtrations, $\operatorname{Stab}(D^b(\mathrm{Coh}))$ & Tilt-Stability, Test 530) & Continent 492 (Deligne–Lusztig Theory, Finite Groups of Lie Type $G(\mathbb{F}_q)$, Unipotent Characters & Lusztig's Non-Abelian Fourier Transform, Test 531)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #218 — Two `[0-HIT]` Virgin Continents: C491 & C492, Elimination Filter Tests 530–531)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C491` (`4.48 s`, `0` errors, `0` overflows) + `C492` (`3.47 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 491 (`Test 530`): Bridgeland Stability Conditions on Triangulated Categories, Harder–Narasimhan Filtrations, Tilt-Stability & $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ Action

# Wave 206B-A (`C491`, Elimination Filter Test `530`): Bridgeland Stability Conditions on Triangulated Categories, Harder–Narasimhan Filtrations, Tilt-Stability & $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ Action Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and Cycle Regimes)**  
> **Domain:** Bridgeland Stability Conditions $\sigma = (Z, \mathcal{P}) \in \operatorname{Stab}(\mathcal{D})$ — Central Charges $Z: K_0(\mathcal{D}) \to \mathbb{C}$, Phases $\phi(E) = \frac{1}{\pi}\arg Z(E) \in (0,1]$, Harder–Narasimhan (HN) Filtration Convex-Hull Polygons & HN Mass Defects $m_\sigma(E) - |Z(E)| \ge 0$, Support Property, $\operatorname{Stab}(D^b(E)) \cong \widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ & $\mathrm{SL}_2(\mathbb{Z})$ Mukai Autoequivalences, $\operatorname{Stab}(D^b(\mathbb{P}^1)) \cong \mathbb{C}^2$ (Kronecker $K_2$ Heart & Geometric/Algebraic Chamber Wall-Crossing), $\operatorname{Stab}(D^b(\mathbb{P}^2))$ Tilt-Stability (Bertram Nested Wall Theorem, Bogomolov–Gieseker Discriminant $\Delta_{\mathrm{BG}} \ge 0$, Markov Exceptional Bundles & Drezet–Le Potier Boundary), and $\operatorname{Stab}(D^b(A_n))$ Seidel–Thomas Spherical Twist Braid Group $B_{n+1}$ Action.  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy).  
> **Replay Audit:** `4.43 s` end-to-end compile + run (`0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

We test whether Bridgeland stability theory — specifically exact central-charge phases, Harder–Narasimhan (HN) filtration polygons and mass defects $m_\sigma(E) - |Z(E)|$, $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ / $\mathrm{SL}_2(\mathbb{Z})$ Fourier–Mukai monodromy, $\mathbb{P}^1$ Kronecker $K_2$ chamber wall-crossing, $\mathbb{P}^2$ tilt-stability Bertram nested walls and Bogomolov–Gieseker discriminants, and $A_n$ Seidel–Thomas spherical-twist braid actions — produces any structural invariant separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_bridgeland_stab.c`, `inst2_bulk_bridgeland.c`, `inst3_cycle_bridgeland.c`) replayed via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`4.43 s`**, **`0` errors**, **`0` overflows**):

1. **Exact Classical Bridgeland Stability Engine & Local Rigidity (`inst1_bridgeland_stab.c`):**
   - `[C]` **$\operatorname{Stab}(D^b(E)) \cong \widetilde{\mathrm{GL}}^+_2(\mathbb{R})$:** Verified exact HN filtrations and upper convex-hull polygons on semistable ($r=6, d=12$: $1$ factor, defect `0.00e+00`, area `0.00e+00`) vs unstable ($r=7, d=9$: $4$ strictly decreasing phase factors, clockwise convexity in $\mathbb{H}$, $m_\sigma = 13.832142$, $|Z| = 11.302323$, defect $= 2.529819$, polygon area $= 16.0000$) objects; verified $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ preservation of HN ordering; verified exact $\mathrm{SL}_2(\mathbb{Z})$ Mukai Fourier–Mukai relations $S^2 = (ST)^3 = -I$ and equivariance (`max err = 2.81e-15`); verified the Support Property lower bound $\sigma_{\min}(J_Z) = 0.926146 \le \min_{(r,d)\in[-12,12]^2\setminus\{0\}} |Z(r,d)|/\|(r,d)\| = 0.926180$ attained at $(-4,-11)$.
   - `[C]` **$\operatorname{Stab}(D^b(\mathbb{P}^1)) \cong \mathbb{C}^2$:** Verified Beilinson exceptional basis $\langle \mathcal{O}, \mathcal{O}(1)\rangle$ and Kronecker $K_2$ heart $\mathcal{A}_{K_2} = \langle S_0 = \mathcal{O}[1], S_1 = \mathcal{O}(1)\rangle$ on $\mathcal{O}(2)\dots\mathcal{O}(6)$ and skyscraper $\mathcal{O}_x$: exact `6/6` stability in the geometric chamber ($\phi_1 < \phi_0$, defect `0`), exact `6/6` strict semistability on the wall $\mathcal{W}$ ($\phi_1 = \phi_0$, defect `0`), and exact `6/6` destabilization by $S_1^{\oplus d_1}$ in the algebraic chamber ($\phi_1 > \phi_0$, max HN mass defect `2.569388`).
   - `[C]` **$\operatorname{Stab}(D^b(\mathbb{P}^2))$ Tilt-Stability:** Verified Bogomolov–Gieseker discriminant $\Delta_{\mathrm{BG}}(E) = c_1^2 - 2 r \operatorname{ch}_2 = 2 r c_2 - (r-1)c_1^2 \ge 0$ and its exact $\beta$-invariance on five Markov exceptional bundles ($r \in \{1, 2, 5, 13, 29\}$: exact $\Delta_{\mathrm{BG}} = r^2 - 1$, strictly below the Drezet–Le Potier boundary $\delta < \frac{1}{2}$), Steiner bundle $S_3$ ($\Delta_{\mathrm{BG}} = 10, \delta = \frac{5}{9} \ge \frac{1}{2}$), and $I_{3\text{pts}}$ ($\Delta_{\mathrm{BG}} = 6$); verified the exact **Bertram Nested Wall Theorem** on $I_{4\text{pts}}$ ($\Delta_{\mathrm{BG}} = 8$) across nested semicircular walls $T(-2)$ ($s=-7.50, R=6.9462$) $\supset \mathcal{O}(-1)$ ($s=-4.50, R=3.5000$) $\supset \mathcal{O}(-2)$ ($s=-3.00, R=1.0000$) with max tilt-slope residual `1.95e-14` over $45$ test points and positive nesting clearances `(0.4462, 1.0000)`.
   - `[C]` **$\operatorname{Stab}(D^b(A_3 / A_4))$ Seidel–Thomas Spherical Twists:** Verified exact braid relations $T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}$ and far commutativity $T_i T_j = T_j T_i$ ($|i-j|\ge 2$) to `0.00e+00` on both $K_0$ ($q=1$, Weyl $S_{n+1}$, $T_i^2 = I$) and the $q$-graded Burau representation ($q = e^{0.73i}$, infinite order $\min\|T_i^2 - I\| = 1.3337$), plus exact $A_4$ Cartan/Euler pairing invariance $\langle T_{S_i} u, T_{S_i} v\rangle = \langle u, v\rangle = -29$.
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word Bridgeland/HN Conjugacy):** Proved and exhaustively verified **`992 / 992`** exact conjugacy and ruler-multiset checks (`0` errors) across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3\dots 7$.
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier Bridgeland-Phase / Tilt Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` (`iso_errs = 0`, `max err = 1.23e-14`), exact `10/10` directed separation from `5x+1` and `7x+1`, and exact `10/10` Abelian collapse (`||[A0, A1]||_F = 0`, gap `<= 8.0e-15`) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Bridgeland Stability Dynamics (`inst2_bulk_bridgeland.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` errors**):
     - All six `3x±d` ensembles satisfy exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `bal_viol = 0` across every subword length $1 \dots 64$).
     - Channel A (`A1_HN_Mass`, `A2_P1_Wall`, `A3_P2_Tilt`) matches exact closed-form `Geom(1/2)` theory on `3x+1` ($Z = +0.12, -0.15, +0.73$; exact closed-form $\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{11}{4} = 2.75$) while cleanly detecting the phase-modulated positive control `SyncVM3(0.25)` at **$t = +12.40, +18.03, -5.44$** (matching exact `SyncVM3` theory $\mathbb{E}_{\mathrm{Sync}}[A_3] = \frac{11}{4} + \frac{1}{16}\cos(2\pi\alpha_3) = 2.69620$ at $Z = +0.15, +1.36, -0.56$).
     - Channel B (`B1_HN_Carry`, `B2_P1_Chamb`, `B3_SphTwist`) verifies exact closed-form Sturmian laws ($\mathbb{E}_{3x+d}[B_1] = 0.23000$, $B_2 \equiv 0.00000$ exact geometric-chamber confinement, $\mathbb{E}_{3x+d}[B_3] = 8\log_2 3 - 12 = 0.67970$), exact $\mathbb{F}_2[t]$ phase lock ($B_1 \equiv 0$, $B_2 \equiv 0.25$, $B_3 \equiv 2.0$), and massive separation of `3x+1` from rate-matched `IID-Carry(alpha_3)` at **$t = -147.87$ (`B1`), $+239.00$ (`B2`), $+265.56$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`1.43`** (Channel A) and **`1.88`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_bridgeland.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across all `8` observables (`max |delta| = 8.53e-14`); **`8 / 8`** observables strongly sensitive on the sorted-multiset positive control (`|Z|` from **`11.51` to `92.55`** across the atlas, and **`12.53` to `43.29`** on pooled `3x±d ALL StratB`).
   - `[R]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - **Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - **Secondary threshold (`|Z| >= 3.574`):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.48}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.22}$ under $\mathcal{G}(L, S)$.
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.22}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{0.78}$ under $\mathcal{G}(L, S)$.

**Conclusion `[R]`:** Bridgeland stability conditions — whether applied via $2$-adic HN polygons, prime-affine Schreier tilt-stability operators, high-altitude 512-bit bulk HN/chamber/wall/spherical-twist dynamics, or cyclic $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$, HN, Bertram-wall, spherical-twist, and Support-Property invariants on primitive cycles — collapse completely into the algebraic–arithmetic–carry firewall and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Bridgeland / HN Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ defined by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n) \bmod 2, \dots, U_{q,d}^{k-1}(n) \bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical $2$-adic ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Consequently, for any two odd pairs $(q, d)$ and $(q', d')$, the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ is an exact isomorphism intertwining every $k$-step Bridgeland central-charge assignment, HN filtration polygon, phase spread, and HN mass defect across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** By induction on $k \ge 1$: for $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, consider $n$ and $n' = n + 2^{k-1} \pmod{2^k}$. By induction on $0 \le j \le k-1$, $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ counts odd steps prior to $j$. Hence $n$ and $n'$ share the first $k-1$ parity bits ($j \le k-2$) and have strictly opposite $(k-1)$-th parity bits because $q^{m_{k-1}} \equiv 1 \pmod 2$. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. Moreover, $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, fixing the truncated $2$-adic valuation multiset. Because $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, any Bridgeland stability functional $\mathcal{F}(Q_{q,d}^{(k)}(n))$ built from parity words pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier Bridgeland-Phase / Tilt-Stability Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^{\to}(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the Hermitian undirected operator $H_{\mathrm{und}} = A_0 + A_1 + A_0^T + A_1^T$, the directed Bridgeland-tilt Hermitian operator $H_{\mathrm{dir}} = H_{\mathrm{und}} + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ with eigenvalues $\lambda_1 \ge \dots \ge \lambda_p$, and the spectral Bridgeland HN mass defect $\mathcal{D}_{\mathrm{HN}, p}(q, d) = \frac{1}{p}\big(\sum_{j=1}^p |-\lambda_j + 2i| - |\sum_{j=1}^p (-\lambda_j + 2i)|\big)$.
1. **Exact $d$-Invariance ($p \nmid d$):** For all $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^{\to}(q, 1) \xrightarrow{\sim} \Gamma_p^{\to}(q, d)$, so $\mathrm{Spec}(H_{\mathrm{und}})$, $\mathrm{Spec}(H_{\mathrm{dir}})$, $\|[A_0, A_1]\|_F$, and $\mathcal{D}_{\mathrm{HN}, p}(q, d)$ coincide identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically whenever $p \nmid d$ and $p \nmid q$.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute on $\mathbb{F}_p$, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ splits off as an isolated fixed component, and both undirected and directed spectral gaps vanish identically ($\lambda_1 - \lambda_2 = 0$).

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d$ is a bijection with $\phi_d(\sigma_0(x)) = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx+1) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus the permutation matrix $P_{\phi_d}$ simultaneously conjugates $(A_0, A_1^{(q,1)})$ onto $(A_0, A_1^{(q,d)})$, preserving $H_{\mathrm{und}}$, $H_{\mathrm{dir}}$, their spectra, and $\mathcal{D}_{\mathrm{HN}, p}$.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$. Hence every column of $A_0 A_1 - A_1 A_0$ has one $+1$ and one $-1$ in disjoint rows, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. When $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q \cdot 2^{-1})x$ commute and fix $0$, so $[A_0, A_1] = 0$ and $e_0$ is a second eigenvector at maximal eigenvalue ($\lambda = 4$ for $H_{\mathrm{und}}$, $\lambda = 5$ for $H_{\mathrm{dir}}$) linearly independent of $\mathbf{1}$, forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Bridgeland Laws, Sturmian Rigidity & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^B$ ($B = 320$) with $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with $x_{\min} \ge 2^{B_{\min}}$, valuations $v_t = v_2(qx_t+d)$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor \log_2 q \rfloor$ and $\delta_1 = \frac{1}{32}\cos(2\pi \alpha_3)$.
1. **Channel A Valuation Law (Bertram Squared Wall Radius $A_3 = \frac{1}{W-1}\sum_{t=0}^{W-2}(b_t + b_{t+1} + \frac{1}{2})^2$, $b_t = \mathbf{1}[v_t=1]$):**
   $$\mathbb{E}_{\mathrm{Geom}(1/2)}[A_3] = \frac{11}{4} = 2.75, \qquad \mathbb{E}_{\mathrm{SyncVM3}(0.25)}[A_3] = \frac{11}{4} + \frac{1}{16}\cos(2\pi \alpha_3) \approx 2.69620.$$
   More generally, for every pair Bridgeland kernel $f(v_t, v_{t+1})$, $\mathbb{E}_{\mathrm{Sync}}[f] = \mathbb{E}_{\mathrm{Geom}}[f] + \delta_1\big(f(1,1) - 2\mathbb{E}[f(1,1+G)] + \mathbb{E}[f(1+G_1, 1+G_2)]\big)$ where $G, G_1, G_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$.
2. **Channel B Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_q$-Sturmian rotation word $c_t = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$. For `3x±d` ($\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$), both `00` and `111` are strictly forbidden and every subword satisfies Sturmian balance ($|\#_1(u) - \#_1(v)| \le 1$), yielding exact closed-form expectations (with $\Delta_1 = 2+\sqrt{2}-\sqrt{10}$, $\Delta_2 = 1+2\sqrt{2}-\sqrt{13}$):
   - **`B1_HN_Carry` ($D^b(E)$ 3-object HN mass defect):** $\mathbb{E}_{3x\pm d}[B_1] = (2-3\alpha_3)\Delta_1 + (3\alpha_3-1)\Delta_2 \approx 0.23000$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = 3\alpha_3(1-\alpha_3)^2\Delta_1 + 3\alpha_3^2(1-\alpha_3)\Delta_2 \approx 0.17111$; $\mathbb{E}_{\mathbb{F}_2[t]}[B_1] \equiv 0$.
   - **`B2_P1_Chamb` ($\mathbb{P}^1$ Kronecker algebraic-chamber excess):** $B_2 \equiv 0$ identically on all `3x±d` and `SyncVM3(0.25)` (exact geometric-chamber confinement); $\mathbb{E}_{5x+1}[B_2] = \frac{1}{4}(1-2\alpha_5) \approx 0.08904$; $\mathbb{E}_{7x+1}[B_2] = \frac{1}{4}(3\alpha_7-2) \approx 0.10552$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = \frac{1}{4}((1-\alpha_3)^2 + \alpha_3^3) \approx 0.09310$; $B_2 \equiv \frac{1}{4}$ identically on $\mathbb{F}_2[t]$.
   - **`B3_SphTwist` ($D^b(A_3)$ spherical-twist braid displacement $\|T_{c_t}T_{c_{t+1}}T_{c_{t+2}}(e_1+e_3)-(e_1+e_3)\|_2$):** Vanishes identically on the exact braid words `010` ($T_1 T_2 T_1$) and `101` ($T_2 T_1 T_2$) and equals $2$ otherwise, giving $\mathbb{E}_{3x\pm d}[B_3] = 2(4\alpha_3 - 2) = 8\log_2 3 - 12 \approx 0.67970$, $\mathbb{E}_{5x+1}[B_3] = 2(1-\alpha_5) \approx 1.35614$, $\mathbb{E}_{7x+1}[B_3] = 2\alpha_7 \approx 1.61471$, $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = 2(1-\alpha_3+\alpha_3^2) \approx 1.51444$, and $B_3 \equiv 2$ on $\mathbb{F}_2[t]$.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint window laws of $(v_0,\dots,v_{W-1}, c_0,\dots,c_{W-1})$ for any two odd offsets $d_1, d_2$ at fixed $q=3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \frac{1}{4}\cos(2\pi\theta_t)$, and conditioned on $b_t = 0$, $v_t = 1 + G_t$ with $G_t \sim \mathrm{Geom}(1/2)$ independent of $\theta_t$. Integrating $\theta_t \sim \mathrm{Unif}[0,1)$ gives $\mathbb{E}[b_t] = \frac{1}{2}$ and $\operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \frac{1}{32}\cos(2\pi\alpha_3) = \delta_1$. Expanding $(b_t + b_{t+1} + \frac{1}{2})^2 = \frac{1}{4} + 2(b_t + b_{t+1}) + 2 b_t b_{t+1}$ yields $\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{11}{4}$ and $\mathbb{E}_{\mathrm{Sync}}[A_3] = \frac{11}{4} + 2\delta_1 = \frac{11}{4} + \frac{1}{16}\cos(2\pi\alpha_3)$.
2. For $\theta_{t+1} \equiv \theta_t + \alpha_q + O(|d|2^{-B_{\min}}) \pmod 1$, the length-3 Sturmian partition of $[0,1)$ for $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$ gives exact factor probabilities $P(010) = 2-3\alpha_3$, $P(011) = P(110) = 2\alpha_3-1$, $P(101) = 1-\alpha_3$, with $P(00) = P(111) = 0$. Substituting into the exact kernel values of $B_1, B_2, B_3$ yields all closed forms. In $D^b(A_3)$ with $t_1(x,y,z) = (-x+y,y,z)$ and $t_2(x,y,z) = (x,x-y+z,z)$, direct evaluation gives $t_1 t_2 t_1(1,0,1) = t_2 t_1 t_2(1,0,1) = (1,0,1)$ (norm `0`) and displacement norm `2` on all remaining 6 triples. Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ locks $c_t \equiv 0$, forcing $B_1 \equiv 0, B_2 \equiv \frac{1}{4}, B_3 \equiv 2$.
3. By Theorem `[P1a]`, $(v_0,\dots,v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ while $S_W < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary strips of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3]` (Cycle Atlas Stratum Rigidity, Cyclic-Shift Invariance & Single-Necklace Null Degeneracy)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Degeneracy:** All `8` Bridgeland cycle observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. Any cyclic-invariant functional has zero variance under $\mathcal{P}(\mathbf{v})$ whenever $\mathbf{v}$ has mode multiplicity $\ge L-1$ (single necklace, `6 / 413` cycles), and zero variance under $\mathcal{G}(L, S)$ whenever $S \le L + 1$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ in a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing equality $x_1 = x_0$, $v_0 = 1$, $x_0 = |d|$, contradicting $L \ge 2$ (and primitivity for $|d| > 1$).
2. $O_2, \dots, O_7$ are uniform cyclic averages over $\mathbb{Z}/L\mathbb{Z}$ depending only on shift-equivariant local jets and the shift-invariant mean $\bar{v} = S/L$. $O_1 = \log(2 + (\operatorname{tr}\prod_{i=0}^{L-1} M_i)^2)$ is shift-invariant by cyclicity of the trace $\operatorname{tr}(AB) = \operatorname{tr}(BA)$. In $O_8$, shifting $\mathbf{v}$ conjugates the cyclic tridiagonal SPD Support-Property Laplacian $L_{\mathrm{Stab}}(\mathbf{v})$ by the cyclic shift permutation matrix $P^r$, leaving $\frac{1}{L}\log\det L_{\mathrm{Stab}}(\mathbf{v})$ invariant. Single-necklace multisets (all permutations are cyclic shifts) and $S = L+1$ compositions (all compositions are cyclic shifts of $(1,\dots,1,2)$) therefore have zero null variance. $\square$

---

## Section 2: Instrument 1 — Exact Bridgeland Stability Engine & Local Rigidity (`inst1_bridgeland_stab.c`)

### 2.1 Classical Bridgeland Stability Verification Table (`[C]`, `0` audit errors)

| Triangulated Category / Structure | Exact Invariants Verified | Residual / Error | Audit Verdict |
| :--- | :--- | :--- | :--- |
| **$\operatorname{Stab}(D^b(E)) \cong \widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ (Semistable)** | $r=6, d=12$ ($\mu=2$): $1$ HN factor | Defect `0.00e+00`, area `0.00e+00` | `[PASS]` |
| **$\operatorname{Stab}(D^b(E))$ (Unstable HN Polygon)** | $r=7, d=9$: $4$ factors, strict clockwise convexity, $m_\sigma=13.832142$, $|Z|=11.302323$ | Defect `2.529819`, area `16.0000` | `[PASS]` |
| **$\operatorname{Stab}(D^b(E))$ ($\mathrm{SL}_2(\mathbb{Z})$ FM & Support)** | $S^2 = (ST)^3 = -I$; $\sigma_{\min}(J_Z)=0.926146 \le \min_{\mathbb{Z}^2\setminus 0}=0.926180$ at $(-4,-11)$ | FM equiv err `2.81e-15` | `[PASS]` |
| **$\operatorname{Stab}(D^b(\mathbb{P}^1)) \cong \mathbb{C}^2$ ($K_2$ Heart)** | $\mathcal{O}(2..6), \mathcal{O}_x$: Geom (`6` stable, def `0`), Wall (`6` ss, def `0`), Alg (`6` destab, max def `2.569388`) | Exact chamber transition | `[PASS]` |
| **$\operatorname{Stab}(D^b(\mathbb{P}^2))$ BG & DLP Boundary** | 5 Markov exceptional ($r=1,2,5,13,29$: $\Delta_{\mathrm{BG}}=r^2-1$, $\delta < \frac{1}{2}$) + Steiner $S_3$ + $I_{3\text{pts}}$ | $\beta$-invariance `< 1e-11` | `[PASS]` |
| **$\operatorname{Stab}(D^b(\mathbb{P}^2))$ Bertram Nested Walls** | $I_{4\text{pts}}$ ($\Delta=8$): $T(-2)$ ($s=-7.50, R=6.9462$) $\supset \mathcal{O}(-1)$ ($-4.50, 3.5000$) $\supset \mathcal{O}(-2)$ ($-3.00, 1.0000$) | Slope err `1.95e-14`; clearances `(0.4462, 1.0000)` | `[PASS]` |
| **$\operatorname{Stab}(D^b(A_3 / A_4))$ Spherical Twists** | $K_0$ ($q=1$: $T_i^2=I$) & graded Burau ($q=e^{0.73i}$: $\min\|T_i^2-I\|=1.3337$); $A_4$ Cartan pairing $=-29$ | Braid & comm err `0.00e+00` | `[PASS]` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Bridgeland/HN Conjugacy (`[P1a]`):** Across $k \in \{3,4,5,6,7\}$ ($N \in \{8,16,32,64,128\}$) and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, exact bijectivity, identical truncated $2$-adic ruler multisets, and exact HN mass-defect conjugacy pass **`992 / 992`** checks (`0` errors).
- **Prime-Affine Schreier Bridgeland-Phase / Tilt-Stability Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Dir Gap (`3x+1`) | Dir Gap (`5x+1`) | Dir Gap (`7x+1`) | Tilt HN (`3x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Dir Gap) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `5.11e-15` | 4.690 | 1.6530 | 1.8520 | 1.5203 | 1.0782 | `0.0e+00`, `8.9e-16` |
| 13 | `2.22e-15` | 5.099 | 1.6295 | 1.0804 | 1.4412 | 0.9615 | `0.0e+00`, `0.0e+00` |
| 17 | `3.00e-15` | 5.831 | 1.4077 | 1.6619 | 1.3841 | 0.9577 | `0.0e+00`, `8.9e-16` |
| 19 | `1.33e-15` | 6.164 | 1.2613 | 1.3641 | 1.2685 | 0.9411 | `0.0e+00`, `2.7e-15` |
| 23 | `5.77e-15` | 6.782 | 1.5479 | 1.4124 | 1.2098 | 0.9292 | `0.0e+00`, `0.0e+00` |
| 29 | `9.88e-15` | 7.616 | 1.3621 | 1.1595 | 1.3298 | 0.9049 | `0.0e+00`, `1.8e-15` |
| 31 | `7.11e-15` | 7.874 | 1.1495 | 1.3158 | 1.2931 | 0.9003 | `0.0e+00`, `8.9e-16` |
| 37 | `8.77e-15` | 8.602 | 1.2660 | 1.2682 | 1.1986 | 0.8929 | `0.0e+00`, `0.0e+00` |
| 41 | `1.23e-14` | 9.055 | 1.1786 | 1.1511 | 1.3813 | 0.8829 | `0.0e+00`, `8.9e-16` |
| 43 | `4.88e-15` | 9.274 | 1.1636 | 1.0968 | 1.2833 | 0.8796 | `0.0e+00`, `8.0e-15` |

Summary: `iso_errs = 0` (`max = 1.23e-14`), `directed_q_sep = 10/10`, `abelian_collapse_errs = 0`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Bridgeland Stability Dynamics (`inst2_bulk_bridgeland.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `A1_HN_Mass` | `A2_P1_Wall` | `A3_P2_Tilt` | `B1_HN_Carry` | `B2_P1_Chamb` | `B3_SphTwist` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 1.9977 | 0.5849 | `0` | `0` | `0` | 0.40100 | 0.44407 | 2.75635 | 0.23000 | `0.00000` | 0.68010 |
| **`3x-1`** | 1.9938 | 0.5848 | `0` | `0` | `0` | 0.40066 | 0.44362 | 2.75954 | 0.23001 | `0.00000` | 0.67892 |
| **`3x+5`** | 2.0032 | 0.5849 | `0` | `0` | `0` | 0.40078 | 0.44310 | 2.73875 | 0.23000 | `0.00000` | 0.67958 |
| **`3x-5`** | 2.0064 | 0.5853 | `0` | `0` | `0` | 0.40415 | 0.44597 | 2.73987 | 0.23000 | `0.00000` | 0.67898 |
| **`3x+7`** | 1.9991 | 0.5848 | `0` | `0` | `0` | 0.40259 | 0.44641 | 2.74210 | 0.23001 | `0.00000` | 0.67855 |
| **`3x+11`** | 1.9983 | 0.5850 | `0` | `0` | `0` | 0.40057 | 0.44366 | 2.75190 | 0.22999 | `0.00000` | 0.68013 |
| **`5x+1`** | 2.0073 | 0.3220 | 44862 | `0` | `0` | 0.40228 | 0.44709 | 2.72967 | 0.24335 | 0.08899 | 1.35610 |
| **`7x+1`** | 2.0001 | 0.8073 | `0` | 52371 | `0` | 0.40088 | 0.44491 | 2.74617 | 0.12874 | 0.10559 | 1.61506 |
| **`F2[t]`** | 1.9976 | `0.0000` | 126000 | `0` | `0` | 0.39969 | 0.44421 | 2.74821 | `0.00000` | `0.25000` | `2.00000` |
| **`SyncVM3(0.25)`** | 2.0006 | 0.5851 | `0` | `0` | `0` | **0.43414** | **0.47403** | **2.69163** | 0.23000 | `0.00000` | 0.67934 |
| **`Geom(1/2)`** | 2.0041 | 0.4976 | 31756 | 15055 | 2000 | 0.39932 | 0.44375 | 2.74254 | 0.17866 | 0.09341 | 1.50039 |
| **`IID-Carry(a3)`** | 2.0064 | 0.5875 | 21488 | 25200 | 2000 | 0.40268 | 0.44577 | 2.73583 | 0.17059 | 0.09342 | 1.51752 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `A1_HN_Mass` | `A2_P1_Wall` | `A3_P2_Tilt` | `B1_HN_Carry` | `B2_P1_Chamb` | `B3_SphTwist` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | -0.13 | -0.27 | +0.26 | +1.18 | +0.00 | -1.42 |
| **`3x+5`** | -0.09 | -0.58 | -1.43 | +0.52 | +0.00 | -0.63 |
| **`3x-5`** | +1.22 | +1.15 | -1.35 | -0.13 | +0.00 | -1.36 |
| **`3x+7`** | +0.61 | +1.41 | -1.17 | +1.40 | +0.00 | -1.88 |
| **`3x+11`** | -0.17 | -0.25 | -0.36 | -0.61 | +0.00 | +0.04 |
| **`5x+1`** | +0.50 | +1.83 | -2.19 | +452.19 | +3867.39 | +1132.40 |
| **`7x+1`** | -0.05 | +0.51 | -0.84 | -3180.33 | +3011.96 | +1538.34 |
| **`F2[t]`** | -0.51 | +0.08 | -0.67 | -37855.57 | $+\infty$ (lock) | +2274.16 |
| **`SyncVM3(0.25)`** | **+12.40** | **+18.03** | **-5.44** | +0.14 | +0.00 | -0.93 |
| **`Geom(1/2)`** | -0.65 | -0.19 | -1.11 | -136.53 | +242.69 | +252.62 |
| **`IID-Carry(a3)`** | +0.65 | +1.03 | -1.67 | **-147.87** | **+239.00** | **+265.56** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement:**
  - `Geom(1/2)` theory vs `3x+1`: `A1` `0.40078` vs `0.40100` ($Z = +0.12$), `A2` `0.44424` vs `0.44407` ($Z = -0.15$), `A3` `2.75000` vs `2.75635` ($Z = +0.73$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `0.43385` vs `0.43414` ($Z = +0.15$), `A2` `0.47245` vs `0.47403` ($Z = +1.36$), `A3` `2.69620` vs `2.69163` ($Z = -0.56$).
  - Sturmian `3x+1` theory vs observed: `B1` `0.23000` vs `0.23000` ($Z = -0.04$), `B2` `0.00000` vs `0.00000` (exact lock), `B3` `0.67970` vs `0.68010` ($Z = +0.68$).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t| = \mathbf{1.43}$ (Channel A) and $\mathbf{1.88}$ (Channel B).
- **Positive Controls (`[C]`):** All 3 Channel A observables detect `SyncVM3(0.25)` (`t = +12.40, +18.03, -5.44`), and all 3 Channel B observables cleanly separate `3x+1` from rate-matched `IID-Carry(alpha_3)` (`t = -147.87, +239.00, +265.56`).

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_bridgeland.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (Theorem `[P3]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 8.53e-14`).
- **Self-Audit 2 (Arrangement Sensitivity & Sorted-Multiset Positive Control, `M = 1,000` null draws/cycle, exact Welford variance):** **`8 / 8`** observables pass with massive positive-control detections:

| Observable | Mathematical Definition | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_GL2_Hol` | $\mathrm{SL}_2(\mathbb{R})$ / $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ monodromy $\log(2+(\operatorname{tr} M)^2)$ | `388 / 413` | `+11.51` ($N=407$) | `+12.53` ($N=114$) |
| `O2_HN_Def` | Cyclic 3-step $D^b(E)$ HN mass defect $m_\sigma - |Z|$ | `368 / 413` | `-50.99` ($N=407$) | `-29.25` ($N=114$) |
| `O3_HN_Area` | Cyclic 4-step HN upper convex-hull polygon area | `326 / 413` | `-92.55` ($N=350$) | `-43.29` ($N=106$) |
| `O4_P1_Wall` | $\operatorname{Stab}(D^b(\mathbb{P}^1))$ Kronecker squared phase shear | `368 / 413` | `-68.71` ($N=405$) | `-32.04` ($N=114$) |
| `O5_P2_Bert` | $\operatorname{Stab}(D^b(\mathbb{P}^2))$ nested Bertram semicircle wall area | `362 / 413` | `+44.73` ($N=407$) | `+24.94` ($N=114$) |
| `O6_BG_Tilt` | $\operatorname{Stab}(D^b(\mathbb{P}^2))$ tilt-slope curvature $|\Delta\nu_{1,-1}|$ | `388 / 413` | `-61.40` ($N=407$) | `-29.82` ($N=114$) |
| `O7_Sph_A3` | $D^b(A_3)$ exact $K_0$ spherical-twist 4-word displacement | `323 / 413` | `-40.42` ($N=387$) | `-22.39` ($N=105$) |
| `O8_Stab_Det` | Cyclic Support-Property Laplacian $\frac{1}{L}\log\det L_{\mathrm{Stab}}(\mathbf{v})$ | `370 / 413` | `-72.33` ($N=407$) | `-33.38` ($N=114$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_GL2_Hol` | `O2_HN_Def` | `O3_HN_Area` | `O4_P1_Wall` | `O5_P2_Bert` | `O6_BG_Tilt` | `O7_Sph_A3` | `O8_Stab_Det` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.62 | -1.25 | -0.05 | -0.95 | +0.38 | -0.51 | -0.33 | -0.64 |
| `3x+d StratB` (41) | -0.45 | +0.96 | +1.48 | +0.33 | -0.79 | +0.27 | +0.48 | +0.26 |
| `3x-d StratB` (79) | -0.03 | +0.18 | +0.20 | +1.04 | -0.30 | +0.76 | +1.16 | +0.97 |
| `5x+d StratA` (34) | +0.81 | -0.03 | -0.30 | +1.12 | +0.27 | -0.30 | +0.42 | +1.05 |
| `5x+d StratB` (74) | +0.06 | -1.13 | -1.26 | -0.74 | +0.29 | -0.23 | -0.27 | -1.14 |
| `5x-d StratA` (10) | -0.42 | +0.21 | +1.28 | +1.47 | -0.26 | +1.10 | -0.49 | +1.57 |
| `5x-d StratB` (21) | +0.33 | -2.31 | -2.37 | -1.07 | +1.48 | -0.95 | -1.67 | -1.14 |
| `7x+d StratA` (10) | -1.89 | +0.36 | +0.71 | +0.38 | -0.71 | +0.88 | +0.62 | +0.76 |
| `7x+d StratB` (6) | +1.16 | -2.62 | -1.95 | -1.37 | +1.86 | -1.28 | -1.40 | -1.58 |
| `7x-d StratA` (4) | +2.99 | -1.27 | -0.65 | -1.31 | +1.69 | -1.34 | -0.70 | -1.44 |
| `7x-d StratB` (42) | +0.73 | -0.99 | -1.95 | -0.08 | +0.73 | -0.70 | -1.08 | -0.88 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.29** | **+0.70** | **+0.99** | **+1.03** | **-0.70** | **+0.77** | **+1.22** | **+0.94** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_GL2_Hol` | `O2_HN_Def` | `O3_HN_Area` | `O4_P1_Wall` | `O5_P2_Bert` | `O6_BG_Tilt` | `O7_Sph_A3` | `O8_Stab_Det` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +0.98 | -0.92 | +0.59 | -0.67 | +1.28 | -0.33 | -0.34 | -0.54 |
| `3x+d StratB` (41) | +0.89 | +0.85 | +1.22 | -0.25 | +1.22 | +0.65 | -0.19 | -0.25 |
| `3x-d StratB` (79) | -0.42 | +0.01 | -0.18 | +0.80 | -0.28 | +0.49 | +0.78 | +0.72 |
| `5x+d StratA` (34) | +1.32 | +1.27 | +1.86 | +0.31 | +1.59 | +1.00 | +0.67 | +0.60 |
| `5x+d StratB` (74) | -1.42 | -1.18 | -1.51 | -0.26 | -1.13 | -0.82 | +0.17 | -0.55 |
| `5x-d StratA` (10) | -1.74 | +1.19 | +1.27 | +0.54 | +0.90 | +1.66 | -0.80 | +0.63 |
| `5x-d StratB` (21) | -0.43 | -2.11 | -1.39 | -1.10 | +0.58 | -0.86 | -1.05 | -1.40 |
| `7x+d StratA` (10) | -0.11 | +0.26 | +0.13 | +0.43 | -0.62 | +1.02 | +0.48 | +0.85 |
| `7x+d StratB` (6) | +0.29 | -1.83 | -0.62 | -0.36 | +0.33 | -1.05 | -1.06 | -0.72 |
| `7x-d StratA` (4) | +0.94 | -0.38 | +0.08 | -1.24 | +0.55 | -0.95 | -0.93 | -1.20 |
| `7x-d StratB` (42) | -1.01 | -2.03 | -1.78 | +0.15 | -0.96 | -1.36 | -0.62 | -0.99 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.18** | **+0.50** | **+0.57** | **+0.50** | **+0.49** | **+0.78** | **+0.52** | **+0.44** |

### 4.3 Matrix Verdict (`[R]`)
- **Bonferroni $\alpha = 0.01$ (`176` tests, $|Z| \ge 4.026$):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
- **Secondary threshold ($|Z| \ge 3.574$):** **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
- **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.48}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.22}$ under $\mathcal{G}(L, S)$.
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.22}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{0.78}$ under $\mathcal{G}(L, S)$.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Bridgeland Stability Conditions Fail as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word Bridgeland/HN invariant is strictly conjugate across all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`), and every prime-affine Schreier Bridgeland-phase and tilt-stability operator at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$.
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven HN mass defects, $\mathbb{P}^1$ Kronecker shears, and $\mathbb{P}^2$ Bertram wall radii match i.i.d. $\mathrm{Geom}(1/2)$ identically across all `3x±d` maps (`max |t| = 1.43`), while carry-driven HN defects, $\mathbb{P}^1$ chamber indicators, and $A_3$ spherical-twist braid words lock onto the exact $d$-independent $\alpha_3$-Sturmian rotation law (`max |t| = 1.88`, TV distance $< 10^{-50}$).
   - **Primitive cycle valuation words (`[P3]`):** Across all `413` primitive cycles, cyclic $\mathrm{SL}_2(\mathbb{R})$ monodromy, HN mass defects, HN convex-hull areas, $\mathbb{P}^1$ Kronecker phase shears, $\mathbb{P}^2$ Bertram wall areas and tilt-slope jumps, $A_3$ spherical-twist words, and Support-Property log-determinants show **`0 / 176` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574` despite `0 / 6,017` shift errors and `8 / 8` massive sorted-multiset positive controls (`|Z| = 11.51..92.55`).

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_bridgeland_stab.c`, `inst2_bulk_bridgeland.c`, and `inst3_cycle_bridgeland.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`4.43 s`** (`< 15 s`) with **`0` errors** and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C491`, Elimination Filter Test `530`).**

---

## Part II — Continent 492 (`Test 531`): Deligne–Lusztig Theory, Finite Groups of Lie Type $G(\mathbb{F}_q)$, Unipotent Characters, Character Sheaves & Lusztig's Non-Abelian Fourier Transform

# Wave 206B-B (`C492`, Elimination Filter Test `531`): Deligne–Lusztig Theory, Finite Groups of Lie Type $G(\mathbb{F}_q)$, Virtual Characters $R_T^G(\theta)$, Green Functions, Unipotent Characters, Character Sheaves & Lusztig's Non-Abelian Fourier Transform Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t| = 2.28$ on Channel A and $\max |t| = 1.30$ on Channel B; exact $2$-adic 5-map Deligne–Lusztig conjugacy `[P1a]` across `992/992` states and exact prime-affine 3-map Schreier Deligne–Lusztig $d$-invariance `[P1b]` across `10/10` primes).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_deligne_lusztig.c`, `inst2_bulk_deligne_lusztig.c`, `inst3_cycle_deligne_lusztig.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` overflows**, **`3.479s`** total wall-clock time (`0` Lean LOC added).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 206B-B (`C492`, Elimination Filter Test `531`) evaluates the strictly virgin (`[0-HIT]`) representation-theoretic bridge connecting **Deligne–Lusztig theory and finite groups of Lie type $G(\mathbb{F}_q)$**—specifically **Deligne–Lusztig virtual characters $R_T^G(\theta)$**, **Green functions $Q_T^G(u)$**, **Deligne–Lusztig orthogonality $\langle R_{T_1}^G(\theta_1), R_{T_2}^G(\theta_2)\rangle$**, the **Steinberg character $\mathrm{St}_G$** ($\deg = |G|_p$), **unipotent character degree polynomials $d_\rho(q)$** (including **cuspidal unipotent characters** of $\mathrm{GU}_3(\mathbb{F}_q)$ [deg $q(q-1)$], $\mathrm{Sp}_4(\mathbb{F}_q)$ [Srinivasan's $\theta_{10}$, deg $\frac{1}{2}q(q-1)^2$], and $G_2(\mathbb{F}_q)$ [$G_2[1], G_2[-1], G_2[\theta], G_2[\theta^2]$]), **Lusztig's non-abelian Fourier transform matrices $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$** ($B_2/C_2$) and **$\mathcal{M}(S_3)$** ($G_2$), **Iwahori–Hecke endomorphism algebras $\mathcal{H}_q(W) \cong \mathrm{End}_G(R_T^G(1))$**, **Ennola duality ($q \mapsto -q$)**, and **Jordan decomposition of characters $\mathcal{E}(G, (s)) \leftrightarrow \mathcal{E}(C_{G^*}(s), 1)$**—to the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Deligne–Lusztig Foundations** | `[C]` | Exact character tables, Green functions, Deligne–Lusztig orthogonality, Ennola duality, Jordan decomposition, and Lusztig non-abelian Fourier transforms across $\mathrm{GL}_2(\mathbb{F}_q)$ ($q \in \{2,3,4,5,7\}$), $\mathrm{GL}_3(\mathbb{F}_q)$ & $\mathrm{GU}_3(\mathbb{F}_q)$ ($q \in \{2,3,4,5\}$), $\mathrm{Sp}_4(\mathbb{F}_q)$ with $4\times 4$ $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$, and $G_2(\mathbb{F}_q)$ with $8\times 8$ $\mathcal{M}(S_3)$ derived directly from $S_3$ pairing | `1,638` $\mathrm{GL}_2$ ortho pairs (`row_err <= 2.59e-16`), `4/4` $\mathrm{GL}_3$ Green + Jordan + $\mathrm{GU}_3$ Ennola checks, `4/4` $\mathrm{Sp}_4$ $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})^2 = I_4$ & DL checks, `4/4` $G_2$ $\mathcal{M}(S_3)^2 = I_8$ & `4` cuspidals (`0` errors, `inst1_deligne_lusztig.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Deligne–Lusztig Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking composite $\mathrm{GL}_2(\mathbb{F}_3)$ Deligne–Lusztig character multisets ($R_T^G(1)$, $R_{T'}^G(1)$, $\mathrm{St}_G$, elliptic counts) identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), **`992/992`** explicit state-level DL conjugacy checks; at $k = 7$: $\sum R_T(1) = 141$, $\sum R_{T'}(1) = 115$, $\sum \mathrm{St} = 13$, $\#\mathrm{ell} = 43$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Deligne–Lusztig Rigidity:** Multiplicative dilation $\tau_d(x) = dx \pmod p$ conjugates both the Green-weighted operator $\mathcal{H}_p^{\mathrm{DL}}(q, d) = (p+1)P_{g_0} + (1-p)P_{g_1^{(q,d)}}$ and Steinberg-weighted operator $\mathcal{S}_p(q, d) = P_{g_0} + p P_{g_1^{(q,d)}}$ identically across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact $\tau_d$ equivariance and `3x+1 == 3x-1 == 3x+5` on all `16` traces $\bmod p^3$ + SCC counts (`1` SCC); **`10/10`** clean separation vs `5x+1`, `7x+1`, and `3x+p` ($\ge 2$ SCCs) (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Deligne–Lusztig / Lusztig-Fourier Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_DL_St`, `A2_Sp4_MF`, `A3_G2_MF`) matches exact closed-form `Geom(1/2)` laws `(1/4, 5/16, -1/12)` across all `11` non-sticky ensembles and isolates `SyncVM3(0.25)` `(5/16, 11/32, -7/192)` at `8.06σ–34.31σ`. Channel B (`B1_DL_RT`, `B2_G2_MF`, `B3_DL_StV`) locks all six `3x±d` maps identically to `(0, -1/3, 0.244414)` (`0` `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, +1/3, 0)`, and crushes `IID-Carry(alpha_3)` at `78.69σ–162.41σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` steps, `0` 1024-bit overflows); `3x±d` vs `3x+1`: $\max |t_A| = 2.28$, $\max |t_B| = 1.30$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `IID-Carry(a3)` separated at `+129.87σ / +162.41σ / +78.69σ` (`inst2_bulk_deligne_lusztig.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-shift-invariant Deligne–Lusztig / Steinberg / Green-polynomial / Iwahori–Hecke / Ennola / Lusztig-Fourier ($\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$ & $\mathcal{M}(S_3)$) observables pass every shift-invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [42.3, 67.2]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 2.79$, $\max |Z|_{\mathcal{G}} = 2.13$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.36$, $\max |Z|_{\mathcal{G}} = 1.17$ (`inst3_cycle_deligne_lusztig.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_deligne_lusztig.c`): Exact Deligne–Lusztig & Lusztig-Fourier Verification + Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Deligne–Lusztig & Character-Sheaf Theorems Verified to `0` Errors (`[C]`)

Instrument 1 constructs and verifies four standalone exact-arithmetic classical suites (`0` errors across all checks):

1. **Suite 1A — Exact $\mathrm{GL}_2(\mathbb{F}_q)$ Character Tables, Green Functions & Deligne–Lusztig Orthogonality ($q \in \{2, 3, 4, 5, 7\}$ `[C]`):**
   For each prime power $q \in \{2, 3, 4, 5, 7\}$ ($|G| = q(q-1)^2(q+1)$), Instrument 1 explicitly constructs all $q^2 - 1$ conjugacy classes (scalar, regular unipotent, split regular semisimple, elliptic regular semisimple) and all $q^2 - 1$ irreducible characters ($q - 1$ linear $\chi_\alpha$, $q - 1$ twisted Steinberg $\mathrm{St}_\alpha$ of degree $q$, $\frac{(q-1)(q-2)}{2}$ principal series $R_T^G(\alpha, \beta)$ of degree $q + 1$, and $\frac{q(q-1)}{2}$ cuspidals $-R_{T'}^G(\theta)$ of degree $q - 1$):
   - Exact sum of class sizes $= |G|$ and exact sum of squared degrees $\sum_\chi \deg(\chi)^2 = |G|$ for all `5` values of $q$;
   - Full row and column orthogonality across all `1,638` character pairs (`max row_err = 2.59e-16`, `max col_err = 4.19e-13`);
   - Exact Deligne–Lusztig virtual characters $R_T^G(1) = 1 + \mathrm{St}$ and $R_{T'}^G(1) = 1 - \mathrm{St}$, verifying $\langle R_T^G(1), R_T^G(1) \rangle = \langle R_{T'}^G(1), R_{T'}^G(1) \rangle = 2 = |W(T)|$ and $\langle R_T^G(1), R_{T'}^G(1) \rangle = 0$;
   - Exact integer Green-function orthogonality on unipotent elements $\frac{1}{|G|} \sum_{u \in G_{\mathrm{uni}}} Q_{T_1}^G(u) Q_{T_2}^G(u) = \delta_{T_1, T_2} |W(T_1)| / |T_1|$ ($Q_T(1) = q+1, Q_{T'}(1) = 1-q, Q_T(u) = Q_{T'}(u) = 1$).

2. **Suite 1B — Exact $\mathrm{GL}_3(\mathbb{F}_q)$ Green Polynomials, $\mathrm{GU}_3(\mathbb{F}_q)$ Ennola Duality & Jordan Decomposition ($q \in \{2, 3, 4, 5\}$ `[C]`):**
   - **Steinberg unipotent count:** Verified $\sum_{\mu \in \{(1^3),(2,1),(3)\}} |u_\mu| = 1 + (q^3-1)(q+1) + q(q^3-1)(q^2-1) = q^6 = |U|^2$ identically.
   - **Exact Green polynomials $Q_{T_\lambda}^{\mathrm{GL}_3}(u_\mu)$:** Verified exact agreement with $R_{T_\lambda}^G(1)(u_\mu) = \sum_{\chi \in \mathrm{Irr}(S_3)} \chi(\lambda) \rho_\chi(u_\mu)$ from the `3` unipotent characters $(1, q(q+1), q^3)$ and verified exact integer Green orthogonality across all `9` pairs of maximal tori for $q \in \{2, 3, 4, 5\}$.
   - **$\mathrm{GU}_3(\mathbb{F}_q)$ Ennola duality ($q \mapsto -q$):** Verified exact unipotent degrees $(1, q(q-1), q^3)$ (`2, 6, 12, 20` for the cuspidal unipotent character $\rho_{\mathrm{cusp}}$ at $q = 2, 3, 4, 5$), exact Deligne–Lusztig decompositions $R_{T_1}^G(1) = 1 + \mathrm{St}$, $R_{T_2}^G(1) = 1 + 2\rho_{\mathrm{cusp}} - \mathrm{St}$, $R_{T_3}^G(1) = 1 - \rho_{\mathrm{cusp}} - \mathrm{St}$ (hence $\rho_{\mathrm{cusp}} = \frac{1}{3}(R_{T_2}^G(1) - R_{T_3}^G(1))$ and $\langle \rho_{\mathrm{cusp}}, R_{T_1}^G(1)\rangle = 0$), exact degree formula $\deg R_{T_i}^G(1) = \varepsilon_G \varepsilon_{T_i} |\mathrm{GU}_3|_{p'}/|T_i|$, and exact orthogonality $\langle R_{T_i}, R_{T_j} \rangle = \delta_{ij} |W(T_i)|$.
   - **Jordan Decomposition of Characters $\mathcal{E}(\mathrm{GL}_3(\mathbb{F}_q), (s)) \leftrightarrow \mathcal{E}(C_{G^*}(s), 1)$:** Summing $(|G^* : C_{G^*}(s)|_{p'} \deg \psi)^2$ over all `5` semisimple centralizer types recovers $|\mathrm{GL}_3(\mathbb{F}_q)|$ identically across $q \in \{2, 3, 4, 5\}$ (`6, 24, 60, 120` irreducible characters; $|G| = 168; 11{,}232; 181{,}440; 1{,}488{,}000$).

3. **Suite 1C — $\mathrm{Sp}_4(\mathbb{F}_q)$ Unipotent Characters & Exact $4 \times 4$ Lusztig Fourier Matrix $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$ ($q \in \{2, 3, 4, 5\}$ `[C]`):**
   - Verified exact symmetry and unitary involution $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})^2 = I_4$ (in exact scaled integers $2M$).
   - Verified $\mathcal{M}(\mathbb{Z}/2\mathbb{Z}) \cdot (q(q^2+1), q^2, q^2, 0)^T = (\frac{1}{2}q(q+1)^2, \frac{1}{2}q(q^2+1), \frac{1}{2}q(q^2+1), \frac{1}{2}q(q-1)^2)^T$, recovering all `4` unipotent degrees in the $B_2/C_2$ family including **Srinivasan's cuspidal unipotent character $\theta_{10}$** (degrees `1, 6, 18, 40` at $q = 2, 3, 4, 5$).
   - Verified all `5` torus Deligne–Lusztig characters $R_{T_w}^{\mathrm{Sp}_4}(1)$ ($w \in \mathrm{Conj}(W(B_2))$): exact integer unipotent multiplicities, exact degree formula $\varepsilon_G \varepsilon_{T_w} |\mathrm{Sp}_4|_{p'}/|T_w|$, exact Deligne–Lusztig orthogonality $\langle R_{T_w}, R_{T_{w'}} \rangle = \delta_{w,w'} |C_{W(B_2)}(w)|$, and cuspidality $\langle R_{T_1}, \theta_{10} \rangle = 0$.

4. **Suite 1D — $G_2(\mathbb{F}_q)$ `10` Unipotent Characters (`4` Cuspidals) & Exact $8 \times 8$ Lusztig Non-Abelian Fourier Matrix $\mathcal{M}(S_3)$ ($q \in \{2, 3, 4, 5\}$ `[C]`):**
   - Constructed $\mathcal{M}(S_3)$ **directly from Lusztig's group-theoretic non-abelian Fourier pairing** over $\Gamma = S_3$:
     $$\{(x, \sigma), (y, \tau)\} = \frac{1}{|C_{S_3}(x)| |C_{S_3}(y)|} \sum_{\substack{g \in S_3 \\ x \cdot g y g^{-1} = g y g^{-1} \cdot x}} \overline{\sigma(g y g^{-1})} \, \overline{\tau(g^{-1} x g)},$$
     confirming pure reality (`max_imag = 2.47e-17`), exact rationality with denominator `6` (`max_rat_err = 8.88e-16`), exact symmetry, and exact unitary involution $\mathcal{M}(S_3)^2 = I_8$ (exact integer check $(6M)^2 = 36 I_8$).
   - Verified $\mathcal{M}(S_3) \cdot (q+q^5, q^3, 0, q^2+q^4, 0, q^3, 0, 0)^T$ recovers all `8` unipotent degrees in the $S_3$-family identically—including all `4` cuspidals $G_2[1] = \frac{1}{6}q\Phi_1^2\Phi_6$, $G_2[-1] = \frac{1}{2}q\Phi_1^2\Phi_3$, $G_2[\theta] = G_2[\theta^2] = \frac{1}{3}q\Phi_1^2\Phi_2^2$ (e.g. `(1, 7, 6, 6)` at $q = 2$, `(280, 1240, 960, 960)` at $q = 5$)—plus exact Deligne–Lusztig orthogonality and degrees across all `6` conjugacy classes of $W(G_2) \cong D_{12}$ and cuspidality $\langle R_{T_1}^{G_2}(1), G_2[\zeta] \rangle = 0$ for all `4` cuspidals.

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Deligne–Lusztig Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for odd integers $(q, d)$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ record the $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any functor $\mathbf{b} \mapsto g(\mathbf{b}) \in G(\mathbb{F}_r)$ mapping $k$-step parity words into a finite group of Lie type $G(\mathbb{F}_r)$, the pushforward multiset of every Deligne–Lusztig virtual character $R_T^G(\theta)(g(\mathbf{b}))$, Steinberg character $\mathrm{St}_G(g(\mathbf{b}))$, and conjugacy-class decomposition over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. For the inductive step, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ share initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') \equiv C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ because $q$ is odd. Thus $C_{q,d}(x) \not\equiv C_{q,d}(x') \pmod{2^k}$, so by the induction hypothesis their remaining $k$-step parity vectors differ. Hence $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ and therefore bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ explicitly conjugates $k$-step parity words and hence every Deligne–Lusztig character multiset identically. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1E for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) with $\mathrm{GL}_2(\mathbb{F}_3)$ generators $G_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ (regular unipotent, $\det = 1$) and $G_1 = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ (elliptic order-8 generator, $\det = 2$, generating all of $\mathrm{GL}_2(\mathbb{F}_3)$): **`25/25` bijections** and **`992/992`** explicit state-level conjugacy checks (`248` states $\times$ `4` non-baseline maps, `0` errors):

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum R_T^G(1)$ | Exact $\sum R_{T'}^G(1)$ | Exact $\sum \mathrm{St}_G$ | Exact Elliptic Count |
|---:|---:|:---:|---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `13` | `3` | `+5` | `1` |
| `4` | `16` | **5/5 EXACT** | `17` | `15` | `+1` | `6` |
| `5` | `32` | **5/5 EXACT** | `21` | `43` | `-11` | `16` |
| `6` | `64` | **5/5 EXACT** | `73` | `55` | `+9` | `21` |
| `7` | `128` | **5/5 EXACT** | `141` | `115` | `+13` | `43` |

Note the exact Deligne–Lusztig consistency check across every row: $\sum R_T^G(1) + \sum R_{T'}^G(1) = 2 \cdot 2^k$ and $\sum R_T^G(1) - \sum R_{T'}^G(1) = 2 \sum \mathrm{St}_G$.

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Deligne–Lusztig Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$, and define the Deligne–Lusztig Green-weighted Schreier operator $\mathcal{H}_p^{\mathrm{DL}}(q, d) = Q_T^{\mathrm{GL}_2(\mathbb{F}_p)}(1)\, P_{g_0} + Q_{T'}^{\mathrm{GL}_2(\mathbb{F}_p)}(1)\, P_{g_1^{(q,d)}} = (p + 1) P_{g_0} + (1 - p) P_{g_1^{(q,d)}}$ and the Steinberg-weighted operator $\mathcal{S}_p(q, d) = P_{g_0} + p P_{g_1^{(q,d)}}$ over $\mathbb{Z}/p^3\mathbb{Z}$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the multiplicative dilation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{H}_p^{\mathrm{DL}}(q, 1) P_{\tau_d}^{-1} = \mathcal{H}_p^{\mathrm{DL}}(q, d)$ and $P_{\tau_d} \mathcal{S}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{S}_p(q, d)$. Consequently, all spectral invariants, power traces $\bmod p^3$, Lusztig-Fourier projections, and SCC counts are strictly identical for all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, splitting the Schreier graph into $\ge 2$ strongly connected components ($\{0\}$ and cosets of $\langle 2^{-1}, 2^{-1}q \rangle \le \mathbb{F}_p^\times$).*

*Proof.* For every $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Therefore $P_{\tau_d}$ simultaneously conjugates $P_{g_0} \mapsto P_{g_0}$ and $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$, preserving every linear combination of $P_{g_0}$ and $P_{g_1}$ up to exact similarity over $\mathbb{Z}/p^3\mathbb{Z}$. For $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ ($\ge 2$ SCCs), whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a non-zero translation generating a transitive action on $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entry-by-entry $\tau_d$-equivariance for `d = -1` and `d = +5` on `10 / 10` primes (`0` errors);
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `16` power traces $\mathrm{tr}((\mathcal{H}_p^{\mathrm{DL}})^k), \mathrm{tr}(\mathcal{S}_p^k) \bmod p^3$ ($k = 1 \dots 8$) and SCC count (`1` SCC);
- Clean **`10 / 10`** separation of `3x+1` from `5x+1`, **`10 / 10`** from `7x+1`, and **`10 / 10`** from Abelian `3x+p` (`2` SCCs for nine primes, `3` SCCs for $p = 23$ where $\langle 2^{-1}, 3 \cdot 2^{-1} \rangle$ is the index-2 quadratic-residue subgroup of $\mathbb{F}_{23}^\times$).

---

## 3. Instrument 2 (`inst2_bulk_deligne_lusztig.c`): Exact 512-Bit Bulk Deligne–Lusztig & Lusztig-Fourier Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps in exact 1024-bit unsigned arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record the $2$-adic valuation $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The synthetic sticky-memory control `SyncVM3(r)` ($r = 1/4$) repeats $v_{t+1} = v_t$ with probability $r$ and draws a fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three Deligne–Lusztig / Lusztig-Fourier observables:*
> 1. **`A1_DL_St` (2-Step $\mathrm{GL}_2(\mathbb{F}_2)$ Deligne–Lusztig Steinberg Character):** Attach the regular unipotent $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ ($v_t = 1$) and elliptic $s = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ ($v_t \ge 2$) in $\mathrm{GL}_2(\mathbb{F}_2)$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathrm{St}_{\mathrm{GL}_2(\mathbb{F}_2)}(g(v_{t+1}) g(v_t))$.
> 2. **`A2_Sp4_MF` (2-Step $\mathrm{Sp}_4$ Lusztig-Fourier $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$ Cuspidal $\theta_{10}$ Squared Weight):** Encode $\mathbf{a}_t = (\mathbf{1}[v_t = 1], \mathbf{1}[v_t = 2], \mathbf{1}[v_{t+1} = 2], \mathbf{1}[v_{t+1} \ge 3])^T$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} ((\mathcal{M}(\mathbb{Z}/2\mathbb{Z}) \mathbf{a}_t)_4)^2$.
> 3. **`A3_G2_MF` (3-Step $G_2$ Non-Abelian Lusztig-Fourier $\mathcal{M}(S_3)$ Pairing):** Attach $\gamma(0) = g_3 = (012)$ ($v_t \ge 2$) and $\gamma(1) = g_2 = (01)$ ($v_t = 1$) in $\Gamma = S_3$, form $\gamma_t = \gamma(b_{t+2})\gamma(b_{t+1})\gamma(b_t)$, and measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathcal{M}(S_3)[(x_{\gamma_t}, 1),\, (1, r)]$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_DL\_St}] = \frac{1 + r}{4}, \qquad \mathbb{E}[\mathrm{A2\_Sp4\_MF}] = \frac{5 + 2r}{16}, \qquad \mathbb{E}[\mathrm{A3\_G2\_MF}] = \frac{r^2 + 2r - 1}{12}.$$
> *At $r = 0$ (`Geom(1/2)`): $(1/4, 5/16, -1/12) = (0.250000, 0.312500, -0.083333)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(5/16, 11/32, -7/192) = (0.312500, 0.343750, -0.036458)$.*

*Proof.* Under `SyncVM3(r)`, any coarse partition $C_0, \dots, C_{m-1}$ of $\mathbb{Z}_{\ge 1}$ with $\mathrm{Geom}(1/2)$-masses $p_i$ yields a Markov chain with pair law $P(i, j) = r p_i \delta_{ij} + (1 - r) p_i p_j$.
1. Direct multiplication in $\mathrm{GL}_2(\mathbb{F}_2)$ gives $u^2 = I_2$ ($\mathrm{St} = 2$), $su$ and $us$ transvections ($\mathrm{St} = 0$), and $s^2$ elliptic ($\mathrm{St} = -1$). Since $P(v_t = v_{t+1} = 1) = P(v_t \ge 2, v_{t+1} \ge 2) = \frac{1+r}{4}$, $\mathbb{E}[\mathrm{A1\_DL\_St}] = (2 - 1)\frac{1+r}{4} = \frac{1+r}{4}$.
2. Let $x(v) = \mathbf{1}[v=1] - \mathbf{1}[v=2]$ and $y(v) = -\mathbf{1}[v=2] + \mathbf{1}[v\ge 3]$ on the $(1/2, 1/4, 1/4)$ partition. Then $((\mathcal{M}(\mathbb{Z}/2\mathbb{Z}) \mathbf{a}_t)_4)^2 = \frac{1}{4}(x(v_t) + y(v_{t+1}))^2$. Since $\mathbb{E}[x^2] = 3/4$, $\mathbb{E}[y^2] = 1/2$, $\mathbb{E}[y] = 0$, and $\mathbb{E}[x(v_t) y(v_{t+1})] = r \sum_i p_i x_i y_i = r/4$, we obtain $\mathbb{E}[\mathrm{A2\_Sp4\_MF}] = \frac{1}{4}(\frac{3}{4} + \frac{1}{2} + \frac{r}{2}) = \frac{5+2r}{16}$.
3. Evaluating $\gamma(b_2)\gamma(b_1)\gamma(b_0)$ in $S_3$ lands in class $\{1\}$ iff `000` (entry $+1/3$), class $C_{g_3}$ iff weight $2$ (`011, 101, 110`, entry $-1/3$), and class $C_{g_2}$ iff odd weight (entry $0$). Under the symmetric 2-state Markov chain with persistence $(1+r)/2$, $P(000) = \frac{(1+r)^2}{8}$ and $P(C_{g_3}) = \frac{2(1-r^2) + (1-r)^2}{8} = \frac{3 - 2r - r^2}{8}$, giving $\mathbb{E}[\mathrm{A3\_G2\_MF}] = \frac{1}{3}(P(000) - P(C_{g_3})) = \frac{r^2 + 2r - 1}{12}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three Deligne–Lusztig / Lusztig-Fourier observables:*
> 1. **`B1_DL_RT` (2-Step $\mathrm{GL}_2(\mathbb{F}_5)$ Deligne–Lusztig Split-Torus Character):** Attach $g_0 = \begin{pmatrix} 1 & 0 \\ 0 & 4 \end{pmatrix}$ ($c_t = 0$) and $g_1 = \begin{pmatrix} 1 & 1 \\ 3 & 1 \end{pmatrix}$ ($c_t = 1$) in $\mathrm{GL}_2(\mathbb{F}_5)$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} \frac{1}{6} R_T^{\mathrm{GL}_2(\mathbb{F}_5)}(1)(g(c_{t+1}) g(c_t))$.
> 2. **`B2_G2_MF` (3-Step $G_2$ Non-Abelian Lusztig-Fourier $\mathcal{M}(S_3)$ Cuspidal $G_2[\theta]$-Pairing):** Attach $\gamma_0 = (012)$ ($c_t = 0$) and $\gamma_1 = (021)$ ($c_t = 1$) in $S_3$; measure $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathcal{M}(S_3)[(x_{\gamma_t}, 1),\, G_2[\theta]]$.
> 3. **`B3_DL_StV` (8-Step $\mathrm{GL}_8(\mathbb{F}_2)$ Levi-Parabolic Steinberg Exponent Variance):** For each 8-bit block $b \in \{0,\dots,7\}$ with carry sum $k_b = \sum_{j=0}^{7} c_{8b+j}$, let $e_b = \log_2 \deg(\mathrm{St}_{\mathrm{GL}_{k_b}(\mathbb{F}_2)}) - \log_2 \deg(\mathrm{St}_{\mathrm{GL}_{8-k_b}(\mathbb{F}_2)}) = \binom{k_b}{2} - \binom{8-k_b}{2} = 7(k_b - 4)$; measure the unbiased block variance $\frac{1}{7}\sum_{b=0}^{7}((e_b - \bar{e})/7)^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{300}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-300})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_DL_RT` $\equiv 0$** and **`B2_G2_MF` $\equiv -1/3$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_DL\_StV}] = \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.244414$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = \frac{1}{3} - 2\alpha_5 \approx -0.310523$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{56} \approx 0.274939$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 2\alpha_7 - \frac{5}{3} \approx -0.051957$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{56} \approx 0.279834$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, +1/3, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1-\alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \frac{1}{3} - 2\alpha_3(1-\alpha_3) \approx -0.152229$, $\mathbb{E}[\mathrm{B3}] = 8\alpha_3(1-\alpha_3) \approx 1.942251$.

*Proof.* Direct multiplication in $\mathrm{GL}_2(\mathbb{F}_5)$ gives $g_0^2 = I_2$ (scalar, $R_T(1) = 6$), whereas $g_0 g_1, g_1 g_0$ ($\mathrm{tr} = 0, \det = 2, \Delta \equiv 2 \pmod 5$) and $g_1^2$ ($\mathrm{tr} \equiv 3, \det \equiv 4, \Delta \equiv 3 \pmod 5$) all have non-square discriminants mod $5$ and are hence elliptic ($R_T(1) = 0$); thus $\frac{1}{6} R_T(1)(g(c_{t+1})g(c_t)) = \mathbf{1}[c_t = c_{t+1} = 0]$. For `B2`, in $S_3$, $\gamma_0^3 = \gamma_1^3 = 1$ (giving $\mathcal{M}(S_3)[(1,1), G_2[\theta]] = +1/3$) while all `6` non-constant triples produce $3$-cycles (giving $\mathcal{M}(S_3)[(g_3, 1), G_2[\theta]] = -1/3$), so `B2` $= -\frac{1}{3} + \frac{2}{3}(\mathbf{1}_{000} + \mathbf{1}_{111})$. For `B3`, since $\binom{k}{2} - \binom{8-k}{2} = 7(k-4)$, the normalized variance equals the unbiased variance $V_8$ of $(k_0,\dots,k_7)$. Substituting Sturmian factor densities and Sturmian 8-block balance ($k_b \in \{\lfloor 8\alpha_q \rfloor, \lceil 8\alpha_q \rceil\}$), the $\mathbb{F}_2[t]$ identity $c_t \equiv 0$, and the $\mathrm{Binomial}(8, \alpha_3)$ variance yields all five closed-form laws; since $|\log_2(1 + d/(q x_t))| < 2^{-300}$, all six `3x±d` maps are asymptotically indistinguishable. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_DL_St` | `A2_Sp4_MF` | `A3_G2_MF` | `B1_DL_RT` | `B2_G2_MF` | `B3_DL_StV` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `0.25604` | `0.31213` | `-0.08367` | **`0.00000`** | **`-0.33333`** | `0.24380` | `0.58514` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `0.24839` | `0.31379` | `-0.08310` | **`0.00000`** | **`-0.33333`** | `0.24455` | `0.58492` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `0.24567` | `0.31199` | `-0.08229` | **`0.00000`** | **`-0.33333`** | `0.24271` | `0.58546` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `0.24202` | `0.31235` | `-0.08238` | **`0.00000`** | **`-0.33333`** | `0.24383` | `0.58513` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `0.25602` | `0.31290` | `-0.08411` | **`0.00000`** | **`-0.33333`** | `0.24466` | `0.58489` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `0.24876` | `0.31132` | `-0.08337` | **`0.00000`** | **`-0.33333`** | `0.24482` | `0.58484` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `0.24872` | `0.31196` | `-0.08303` | `0.35590` | `-0.31061` | `0.27467` | `0.32216` | `44,843` | `0` | `0` |
| `7x+1` | `0.25086` | `0.31165` | `-0.08375` | `0.00000` | `-0.05188` | `0.27968` | `0.80722` | `0` | `52,350` | `0` |
| `F2[t]` | `0.25173` | `0.31183` | `-0.08251` | **`1.00000`** | **`+0.33333`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `0.31355` | `0.34365` | `-0.03581` | `0.61196` | `+0.03059` | `2.29763` | `0.24780` | `77,107` | `5,850` | `2,000` |
| `Geom(1/2)` | `0.25653` | `0.31259` | `-0.08415` | `0.25013` | `-0.16678` | `2.01142` | `0.50002` | `31,517` | `15,561` | `2,000` |
| `IID-Carry(a3)` | `0.24708` | `0.31194` | `-0.08271` | `0.17120` | `-0.15187` | `1.93938` | `0.58618` | `21,571` | `24,996` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `-1.24` | `+1.41` | `+0.44` | `+0.00` | `+0.00` | `+0.89` | `1.41` |
| `3x+5` | `-1.70` | `-0.11` | `+1.06` | `+0.00` | `+0.00` | `-1.30` | `1.70` |
| `3x-5` | `-2.28` | `+0.19` | `+0.99` | `+0.00` | `+0.00` | `+0.03` | `2.28` |
| `3x+7` | `-0.00` | `+0.65` | `-0.33` | `+0.00` | `+0.00` | `+1.02` | `1.02` |
| `3x+11` | `-1.18` | `-0.67` | `+0.24` | `+0.00` | `+0.00` | `+1.21` | `1.21` |
| `5x+1` | `-1.17` | `-0.14` | `+0.49` | **`+2030.11`** | **`+297.90`** | **`+49.25`** | `2030.11` |
| `7x+1` | `-0.83` | `-0.40` | `-0.06` | `+0.00` | **`+3079.97`** | **`+57.38`** | `3079.97` |
| `F2[t]` | `-0.69` | `-0.25` | `+0.89` | **`+\infty`** | **`+\infty`** | **`-409.09`** | `> 409.09` |
| `SyncVM3(0.25)` | **`+8.06`** | **`+24.36`** | **`+34.31`** | **`+286.63`** | **`+243.66`** | **`+74.73`** | `286.63` |
| `Geom(1/2)` | `+0.08` | `+0.39` | `-0.37` | **`+155.78`** | **`+157.88`** | **`+78.40`** | `157.88` |
| `IID-Carry(a3)` | `-1.46` | `-0.16` | `+0.74` | **`+129.87`** | **`+162.41`** | **`+78.69`** | `162.41` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps (`max |t| = 2.28` on Channel A, `max |t| = 1.30` on Channel B; `0` overflows; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` windows), while Channel A isolates sticky valuation memory in `SyncVM3(0.25)` at `+8.06σ`, `+24.36σ`, and `+34.31σ`, and Channel B cleanly separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+129.87σ` (`B1`), `+162.41σ` (`B2`), and `+78.69σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_deligne_lusztig.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3, -|d|}$ satisfies $x_{\min} \le (3 x_{\min} - |d|)/2^{v_0} \le (3 x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-S}$ is uniform across all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so Robert Floyd's $O(L)$ uniform stars-and-bars sampler realizes the exact conditional null $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Deligne–Lusztig & Lusztig-Fourier Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$, and $b_i = \mathbf{1}[v_i \le \theta]$:

1. **`O1_GL2_St`**: Cyclic 2-step $\mathrm{GL}_2(\mathbb{F}_2)$ Deligne–Lusztig Steinberg character $\frac{1}{L}\sum_{i=0}^{L-1} \mathrm{St}_{\mathrm{GL}_2(\mathbb{F}_2)}(g(b_{i+1}) g(b_i))$.
2. **`O2_G2_MF3`**: Cyclic 3-step $G_2$ non-abelian Lusztig-Fourier $\mathcal{M}(S_3)$ cuspidal $G_2[\theta]$-pairing $\frac{1}{L}\sum_{i=0}^{L-1} \mathcal{M}(S_3)[(x_{\gamma_i}, 1),\, G_2[\theta]]$ with $\gamma(0) = (012), \gamma(1) = (021) \in S_3$.
3. **`O3_Sp4_MF`**: Cyclic 2-step $\mathrm{Sp}_4$ Lusztig-Fourier $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$ Srinivasan cuspidal $\theta_{10}$ squared projection $\frac{1}{L}\sum_{i=0}^{L-1} ((\mathcal{M}(\mathbb{Z}/2\mathbb{Z}) \mathbf{a}_i)_4)^2$ on symmetric pair encoding $\mathbf{a}_i = (\mathbf{1}[v_i \le \theta], \mathbf{1}[v_i = \theta+1], \mathbf{1}[v_{i+1} = \theta+1], \mathbf{1}[v_{i+1} \le \theta])^T$.
4. **`O4_GL3_Gr`**: Cyclic 2-step $\mathrm{GL}_3(\mathbb{F}_3)$ globally normalized Green polynomial coupling $\frac{1}{L}\sum_{i=0}^{L-1} Q_{T_{\lambda_i}}^{\mathrm{GL}_3(\mathbb{F}_3)}(u_{\mu_{i+1}}) / Q_{T_{(1^3)}}^{\mathrm{GL}_3(\mathbb{F}_3)}(I_3)$ on the 3-way partition $(v \le \theta, v = \theta+1, v \ge \theta+2)$.
5. **`O5_Hecke`**: Global full-cycle exact 512-bit integer Iwahori–Hecke $\mathcal{H}_2(S_3)$ Deligne–Lusztig endomorphism trace $\frac{1}{L}\log_2(1 + |\mathrm{tr}(H_{\mathrm{cyc}})|)$ for $H_{\mathrm{cyc}} = \prod_{i=0}^{L-1} T(b_i)$, where $T_1 = \begin{pmatrix} 2 & 0 \\ 2 & -1 \end{pmatrix}$ ($b_i = 1$) and $T_2 = \begin{pmatrix} -1 & 1 \\ 0 & 2 \end{pmatrix}$ ($b_i = 0$) satisfy exact verified Hecke relations $T_i^2 = T_i + 2I$ and $T_1 T_2 T_1 = T_2 T_1 T_2$ (`0` rounding drift across all `6,017` cyclic shifts via $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in exact 512-bit two's-complement arithmetic; $|H_{\mathrm{cyc}}| \le 3^{167} < 2^{265} \ll 2^{511}$).
6. **`O6_G2_Weyl`**: Cyclic 3-step $G_2$ non-abelian Lusztig-Fourier $\mathcal{M}(S_3)[(x_{\gamma_i}, 1),\, (1, r)]$ pairing with asymmetric generators $\gamma(0) = (012), \gamma(1) = (01) \in S_3$.
7. **`O7_GU3_Enn`**: Cyclic 2-step $\mathrm{GU}_3(\mathbb{F}_{v+1})$ Ennola cuspidal-to-Steinberg degree ratio coupling $\frac{1}{L}\sum_{i=0}^{L-1} \kappa(v_i)\kappa(v_{i+1})$, where $\kappa(v) = \frac{\deg(\rho_{\mathrm{cusp}}(\mathrm{GU}_3(\mathbb{F}_{v+1})))}{\deg(\mathrm{St}(\mathrm{GU}_3(\mathbb{F}_{v+1})))} = \frac{v}{(v+1)^2}$.
8. **`O8_DL_Exc`**: Global cyclic Deligne–Lusztig Levi-rank excursion diameter $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_diff = 5.329e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `N_MC = 500`):** **`8 / 8` PASS**, with every observable strongly arrangement-sensitive (`|Z_sorted| in [42.3, 67.2]`):
  `O1_GL2_St = +54.8`, `O2_G2_MF3 = +67.2`, `O3_Sp4_MF = +53.8`, `O4_GL3_Gr = +58.7`, `O5_Hecke = +42.3`, `O6_G2_Weyl = +57.8`, `O7_GU3_Enn = +47.1`, `O8_DL_Exc = +52.0`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `N_MC = 500` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_GL2_St` | `O2_G2_MF3` | `O3_Sp4_MF` | `O4_GL3_Gr` | `O5_Hecke` | `O6_G2_Weyl` | `O7_GU3_Enn` | `O8_DL_Exc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.58` | `+0.77` | `+0.78` | `+0.89` | `+1.53` | `+1.07` | `+0.40` | `+1.90` |
| `3x+d StratB` (`41`) | `-0.28` | `-0.37` | `+0.37` | `+0.33` | `-0.58` | `-0.43` | `-0.69` | `-1.11` |
| `3x-d StratB` (`79`) | `-1.20` | `-0.81` | `-1.33` | `-1.32` | `-1.26` | `-0.41` | `-0.24` | `-0.21` |
| `5x+d StratA` (`34`) | `-0.65` | `-0.59` | `-1.55` | `-1.01` | `+1.10` | `-1.01` | `+0.13` | `+0.30` |
| `5x+d StratB` (`74`) | `+0.33` | `+1.12` | `+0.80` | `+0.91` | `-0.76` | `+0.94` | `+0.32` | `+1.39` |
| `5x-d StratA` (`10`) | `-1.62` | `-1.23` | `-1.66` | `-1.66` | `-0.86` | `-1.33` | `-0.46` | `-0.76` |
| `5x-d StratB` (`21`) | `+1.37` | `+2.16` | `+0.92` | `+0.90` | `+1.88` | `+1.98` | `+1.61` | `+2.79` |
| `7x+d StratA` (`10`) | `-0.92` | `-0.35` | `-1.28` | `-1.26` | `-1.43` | `-0.53` | `-0.49` | `+0.49` |
| `7x+d StratB` (`6`) | `+1.79` | `+2.23` | `+1.19` | `+0.65` | `-0.26` | `+2.32` | `+1.88` | `+2.17` |
| `7x-d StratA` (`4`) | `+1.59` | `+1.20` | `+1.33` | `+1.01` | `+0.12` | `+1.15` | `+1.67` | `+0.97` |
| `7x-d StratB` (`42`) | `+0.22` | `+0.26` | `-0.03` | `-0.02` | `-0.05` | `+0.33` | `+0.67` | `+0.52` |
| **`3x±d ALL StratB` (`120`)** | **`-1.14`** | **`-0.87`** | **`-0.86`** | **`-0.88`** | **`-1.36`** | **`-0.59`** | **`-0.60`** | **`-0.82`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_GL2_St` | `O2_G2_MF3` | `O3_Sp4_MF` | `O4_GL3_Gr` | `O5_Hecke` | `O6_G2_Weyl` | `O7_GU3_Enn` | `O8_DL_Exc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `-0.14` | `+0.60` | `+0.16` | `+0.43` | `+1.47` | `+1.56` | `+1.27` | `+2.13` |
| `3x+d StratB` (`41`) | `+0.62` | `+0.12` | `+0.90` | `+0.62` | `-0.02` | `-0.40` | `+0.90` | `+0.38` |
| `3x-d StratB` (`79`) | `-0.59` | `-0.73` | `-1.17` | `-0.93` | `-1.43` | `-0.26` | `+0.02` | `-0.16` |
| `5x+d StratA` (`34`) | `+1.05` | `+0.05` | `-0.05` | `+0.50` | `+1.13` | `-1.36` | `+1.80` | `+1.84` |
| `5x+d StratB` (`74`) | `-1.55` | `-0.14` | `-0.65` | `-1.03` | `-0.86` | `+0.83` | `-1.29` | `-0.27` |
| `5x-d StratA` (`10`) | `+0.01` | `-0.22` | `-0.38` | `-0.28` | `-0.96` | `-0.89` | `+0.42` | `+0.68` |
| `5x-d StratB` (`21`) | `-0.03` | `+1.77` | `+0.52` | `+0.02` | `+1.53` | `+2.00` | `+0.74` | `+1.60` |
| `7x+d StratA` (`10`) | `-1.06` | `-0.94` | `-1.56` | `-1.55` | `-1.21` | `-0.65` | `-0.67` | `+0.06` |
| `7x+d StratB` (`6`) | `+0.01` | `+1.61` | `+0.60` | `-0.03` | `-0.85` | `+1.47` | `+0.24` | `+0.43` |
| `7x-d StratA` (`4`) | `+0.30` | `+1.17` | `+0.96` | `+0.65` | `+0.14` | `+0.89` | `+0.41` | `+0.51` |
| `7x-d StratB` (`42`) | `+0.88` | `+0.36` | `+0.48` | `+0.91` | `-0.07` | `-0.65` | `-0.34` | `-0.86` |
| **`3x±d ALL StratB` (`120`)** | **`-0.12`** | **`-0.52`** | **`-0.42`** | **`-0.39`** | **`-1.17`** | **`-0.44`** | **`+0.54`** | **`+0.09`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `2.79` (`5x-d StratB` / `O8_DL_Exc`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.13` (`3x+d StratA` / `O8_DL_Exc`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`2.79`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.36`** (`O5_Hecke`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`1.17`** (`O5_Hecke`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C492`, Elimination Filter Test `531`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Deligne–Lusztig theory and finite-Lie-type representation theory—virtual characters $R_T^G(\theta)$, Green polynomials $Q_T^G(u)$, Steinberg characters $\mathrm{St}_G$, unipotent character degrees (including cuspidals of $\mathrm{GU}_3$, $\mathrm{Sp}_4$, and $G_2$), Ennola duality, Jordan decomposition, Iwahori–Hecke endomorphism algebras $\mathcal{H}_q(W)$, and Lusztig's non-abelian Fourier transforms $\mathcal{M}(\mathbb{Z}/2\mathbb{Z})$ and $\mathcal{M}(S_3)$—collapse identically into the three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}$ makes every finite-precision Deligne–Lusztig monodromy multiset strictly identical across all odd $(q, d)$ (`992/992` exact state checks across $k = 3 \dots 7$).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of Green-weighted and Steinberg-weighted Schreier operators across all $d \not\equiv 0 \pmod p$ (`10/10` primes exact `3x+1 == 3x-1 == 3x+5`, cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to universal $\mathrm{Geom}(1/2)$ laws `(1/4, 5/16, -1/12)`, while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = -1/3`, `B3 = 0.244414`; $\max |t| = 2.28$ on Channel A, `1.30` on Channel B).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas, `8` strictly cyclic-shift-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `42.3σ–67.2σ`) Deligne–Lusztig / Steinberg / Green-polynomial / Iwahori–Hecke / Ennola / Lusztig-Fourier observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z| = 2.79$ under $\mathcal{P}(\mathbf{v})$, `2.13` under $\mathcal{G}(L, S)$), with pooled `3x±d ALL StratB` (`120` cycles) sitting well inside noise ($\max |Z|_{\mathcal{P}} = 1.36$, $\max |Z|_{\mathcal{G}} = 1.17$).
3. **Epistemic Boundary (`[H]`):** Deligne–Lusztig characters, Green functions, character sheaves, and Lusztig's non-abelian Fourier matrices govern finite reductive groups over a single finite field $\mathbb{F}_q$ (or finite Weyl / Hecke quotients acting on valuation/carry words); they cannot couple the global archimedean cycle denominator $2^S - 3^L$ to the specific unit numerator $d = 1$ in the integer cycle equation $x_{\min} = d \cdot C(\mathbf{v}) / (2^S - 3^L) \in \mathbb{Z}_{>0}$.

**Conclusion:** Continent **`C492` (Elimination Filter Test `531`) — `[R]` ELIMINATED** (`0` replay errors, `3.479s` full strict-C11 replay, `0` Lean LOC).
