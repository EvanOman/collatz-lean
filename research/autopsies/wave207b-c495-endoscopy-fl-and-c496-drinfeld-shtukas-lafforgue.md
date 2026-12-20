# Wave 207B — Continent 495 (Endoscopy, Orbital & $\kappa$-Orbital Integrals, Kottwitz–Shelstad Transfer Factors, Arthur Packets & the Fundamental Lemma, Test 538) & Continent 496 (Drinfeld Shtukas, Function-Field Global Langlands, Eichler–Shimura Congruence Relations & V. Lafforgue's Excursion Operators, Test 539)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #222 — Two `[0-HIT]` Virgin Continents: C495 & C496, Elimination Filter Tests 538–539)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C495` (`4.89 s`, `0` errors, `0` overflows) + `C496` (`3.83 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 495 (`Test 538`): Endoscopy, Orbital Integrals, $\kappa$-Orbital Integrals, Kottwitz–Shelstad Transfer Factors, Arthur Packets & the Fundamental Lemma

# Wave 207B-A (`C495`, Elimination Filter Test `538`): Endoscopy, Orbital Integrals, $\kappa$-Orbital Integrals, Kottwitz–Shelstad Transfer Factors, Arthur Packets, Labesse–Langlands $\mathrm{SL}_2$ $L$-Indistinguishability & the Fundamental Lemma Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and `3x±d` Cycle Regimes; Elementary Mod-3 Congruence Artifact on `7x-d StratB` Proved & Diagnosed)**  
> **Domain (`[0-HIT]` Virgin Continent):** Endoscopy, Orbital Integrals $O_\gamma(f)$, Stable Orbital Integrals $SO_\gamma(f)$, $\kappa$-Orbital Integrals $O_\gamma^\kappa(f)$, Galois Cohomology $\mathcal{D}(T, G; F) = \ker(H^1(F, T) \to H^1(F, G))$, Kottwitz–Shelstad Transfer Factors $\Delta(\gamma_H, \gamma_G)$ & Endoscopic Groups $(H, {}^L H, s, \xi)$, Labesse–Langlands $\mathrm{SL}_2$ $L$-Indistinguishability, the Fundamental Lemma for $\mathrm{SL}_2(\mathbb{Q}_p)$ and $\mathrm{U}(3) / (\mathrm{U}(2)\times\mathrm{U}(1))$ on Bruhat–Tits Buildings, and Arthur's Local–Global Multiplicity Formula $m(\pi) = \frac{1}{|\mathcal{S}_\psi|}\sum_{s \in \mathcal{S}_\psi}\langle s, \pi\rangle \epsilon_\psi(s)$ on $\mathrm{Sp}_4, \mathrm{SO}_5, \mathrm{Sp}_6$.  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy).  
> **Replay Audit:** `4.86 s` end-to-end compile + run (`0` errors, `0` compiler warnings, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation (not claimed as a Collatz obstruction).

---

## Executive Summary

We test whether the theory of **Endoscopy, Orbital Integrals, and the Fundamental Lemma** — specifically exact stable vs unstable conjugacy classes in $\mathrm{SL}_2(\mathbb{Q}_p)$ and $\mathrm{SL}_2(\mathbb{F}_q)$, exact Bruhat–Tits tree lattice-counting orbital integrals $O_\gamma(\mathbf{1}_K)$, stable and $\kappa$-orbital integrals $SO_\gamma(\mathbf{1}_K)$ and $O_\gamma^\kappa(\mathbf{1}_K)$, Kottwitz–Shelstad transfer factors $\Delta(\gamma_H, \gamma)$ and the Fundamental Lemma for $\mathrm{SL}_2$ and $\mathrm{U}(3)/(\mathrm{U}(2)\times\mathrm{U}(1))$, Labesse–Langlands $\mathrm{SL}_2$ $L$-packet splitting, and Arthur's local–global multiplicity formula $m(\pi) = \frac{1}{|\mathcal{S}_\psi|}\sum_{s \in \mathcal{S}_\psi}\langle s, \pi\rangle\epsilon_\psi(s)$ — produces any structural invariant separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_endoscopy_fl.c`, `inst2_bulk_endoscopy.c`, `inst3_cycle_endoscopy.c`) replayed via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`4.86 s`**, **`0` errors**, **`0` overflows**):

1. **Exact Classical Endoscopy / Fundamental Lemma Engine & Local Rigidity (`inst1_endoscopy_fl.c`):**
   - `[C]` **$\mathrm{SL}_2(\mathbb{Q}_p)$ Bruhat–Tits Orbital Integrals & Fundamental Lemma:** Across all $p \in \{3, 5, 7, 11\}$ and valuations $v_p(\mathrm{disc}) = 2m$ ($m = 0 \dots 6$, **`28 / 28`** exact identities), plus **`15`** direct lattice-by-lattice ball enumerations in $B(v_0, m+1)$ on the $(p+1)$-regular Bruhat–Tits tree $\mathcal{T}_p$ (verifying `0` fixed lattices at distance $m+1$ and exact parity counts inside $B(v_0, m)$): verified exact closed-form $O_{\gamma_+}(\mathbf{1}_K)$ and $O_{\gamma_-}(\mathbf{1}_K)$, exact stable orbital integral $SO_\gamma(\mathbf{1}_K) = \frac{p^{m+1}+p^m-2}{p-1}$, exact $\kappa$-orbital integral $O_\gamma^\kappa(\mathbf{1}_K) = O_{\gamma_+} - O_{\gamma_-} = (-1)^m p^m$, and exact Fundamental Lemma identity $O_\gamma^\kappa(\mathbf{1}_K) = \Delta_{\text{unnorm}}(\gamma_H, \gamma) SO_{\gamma_H}^H(\mathbf{1}_{T(\mathcal{O}_F)})$ (normalized $|D^G(\gamma)|_p^{1/2} O_\gamma^\kappa(\mathbf{1}_K) = (-1)^m$) with `0` errors.
   - `[C]` **Labesse–Langlands $\mathrm{SL}_2(\mathbb{F}_q)$ $L$-Packet Splitting:** Verified complete $(q+4)\times(q+4)$ character tables for $q \in \{3, 5, 7, 11\}$ (`476` Schur orthogonality pairs, `max err = 4.09e-16`), exact degree sum-of-squares $= q(q^2-1)$, exact semisimple indistinguishability inside both size-2 $L$-packets $\{R_+, R_-\}$ and $\{W_+, W_-\}$, exact stable character invariance on $\{u_+, u_-\}$ and $\{-u_+, -u_-\}$ (`err = 0.00e+00`), and exact quadratic Gauss-sum $\kappa$-splitting $(\Theta_+ - \Theta_-)(u_\pm) = \pm\sqrt{\eta q}$.
   - `[C]` **Kottwitz–Shelstad $\mathrm{U}(3) / (\mathrm{U}(2)\times\mathrm{U}(1))$ Fundamental Lemma:** Verified $|\mathcal{D}(T, \mathrm{U}(3); \mathbb{Q}_p)| = 4$, full character orthogonality of $\{1, \kappa_1, \kappa_2, \kappa_3\}$, and **`68 / 68`** exact $(\kappa_1, \kappa_2, \kappa_3)$ Fundamental Lemma identities across $p \in \{3, 5, 7, 11\}$ covering both $r = 0, m = 0\dots 6$ and the equidistant ramified-mod-$p$ building case $r = m = 1$ ($O_{\mathbf{e}_0} = 1 + p(p+1)^2$, $O_{\mathbf{e}_1} = O_{\mathbf{e}_2} = O_{\mathbf{e}_3} = p+1$, $O^{\kappa_i} = p^2(p+2) = \Delta \cdot SO^{\mathrm{U}(2)}(1)$).
   - `[C]` **Arthur Local–Global Multiplicity Formula:** Verified **`16 / 16`** classical symplectic/orthogonal Arthur packets ($\mathrm{Sp}_4, \mathrm{SO}_5, \mathrm{Sp}_6$, including Saito–Kurokawa $\varepsilon = \pm 1$, Yoshida, Howe–Piatetski-Shapiro, and CAP packets up to $|\mathcal{S}_\psi| = 8$) spanning `305` local–global tensor products (`73` automorphic), confirming exact integer $m(\pi) \in \{0, 1\}$, exact automorphic fraction $|\Pi_\psi|/|\mathcal{S}_\psi|$, and full Pontryagin orthogonality with `0` errors.
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word Endoscopic / $\kappa$-Orbital Conjugacy):** Proved and exhaustively verified **`25 / 25`** bijections and **`992 / 992`** exact state-level $\mathrm{SL}_2(\mathbb{Q}_3)$ $\kappa$-orbital & Arthur-parity conjugacy checks across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3\dots 7$ (`0` errors).
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier $\kappa$-Orbital / Endoscopic Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` (`iso_errs = 0`, `max err = 1.78e-14`, exact modular traces $\bmod p^3$), exact `10/10` separation from `5x+1` and `7x+1`, and exact `10/10` Abelian collapse (`||[A0, A1]||_F = 0`, spectral gap `<= 3.2e-14`, `>= 2` SCCs) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Endoscopic Dynamics (`inst2_bulk_endoscopy.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` errors**):
     - All six `3x±d` ensembles satisfy exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `BalV = 0`).
     - Channel A (`A1_Kappa_SL2`, `A2_KS_Delta`, `A3_Art_Mult`) matches exact closed-form `Geom(1/2)` laws (`0.19312`, `1/9 = 0.11111`, `1/2 = 0.50000`) on `3x+1` ($Z = +0.79, +1.25, -0.74$) while cleanly detecting the phase-modulated positive control `SyncVM3(0.25)` at **$t = -13.55, -10.77, -25.45$** (matching exact `SyncVM3` closed forms `0.14970`, $\frac{1}{9}+\frac{1}{18}\cos(2\pi\alpha_3) = 0.06329$, $\frac{1}{2}+\frac{1}{16}\cos(2\pi\alpha_3) = 0.44620$ at $Z = +1.25, +1.39, +1.00$).
     - Channel B (`B1_U3_Endo`, `B2_LL_Obstr`, `B3_Art_Sp4`) verifies exact closed-form Sturmian laws ($\mathbb{E}_{3x\pm d}[B_1] = \alpha_3 - 1 = -0.41504$, $B_2 \equiv 0.00000$ exact lock, $\mathbb{E}_{3x\pm d}[B_3] = 3 - 4\alpha_3 = 0.66015$; $Z = -0.84$, lock, $+0.72$), exact $\mathbb{F}_2[t]$ phase lock $(+1, +1, 0)$, and massive separation of `3x+1` from rate-matched `IID-Carry(alpha_3)` at **$t = +201.57$ (`B1`), $+231.32$ (`B2`), $-262.60$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`1.88`** (Channel A) and **`1.80`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_endoscopy.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across all `8` observables (`max |delta| = 2.98e-14`); **`8 / 8`** observables strongly sensitive on the sorted-multiset positive control (`|Z|` from **`+14.76` to `+74.71`** across the atlas, and **`+11.29` to `+35.97`** on pooled `3x±d ALL StratB`).
   - `[R][P]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - **Target `3x±d` and `5x±d` + `7x+d` + `7x-d StratA` (`10` strata = `160` cells):** **`0 / 160` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574`. Disjoint `3x±d StratB` has max $|Z| = \mathbf{1.27}$ ($\mathcal{P}$) and $\mathbf{1.35}$ ($\mathcal{G}$).
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{0.98}$ ($\mathcal{P}$) and $\mathbf{1.13}$ ($\mathcal{G}$).
     - **Raw `7x-d StratB` (`42` cycles) Exceedances (`3 / 176` at `|Z| >= 4.026`, `4 / 176` at `|Z| >= 3.574`):** `O2_SL2_Kappa` ($Z_{\mathcal{P}} = +5.05$), `O3_KS_Delta` ($Z_{\mathcal{P}} = -3.63$, $Z_{\mathcal{G}} = -4.21$), `O7_Art_SO5` ($Z_{\mathcal{G}} = +4.23$).
     - **Complete Proof & Resolution (`[P3b]`, Self-Audit 3):** We prove that `35 / 42` cycles in `7x-d StratB` have $L = 5, S = 14$ with $3 \mid (7^5 - 2^{14})/|d|$ ($7^5 - 2^{14} = 423 = 9\cdot 47$, $d \in \{-3, -47, -141\}$). Reducing the Böhm–Sontacchi cycle sum mod $3$ ($7 \equiv 1, 2 \equiv -1 \pmod 3$) forces $\sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$, which **arithmetically locks `35 / 35` (`100%`)** of those cycles to the unique parity pattern `OOEEE` (`ev1 = 3, ev2 = 1`), whereas `0 / 2` of the $d = -9$ cycles ($3 \nmid 423/9$) are `OOEEE`. Conditioning $\mathcal{P}(\mathbf{v})$ on this elementary mod-3 admissibility collapses all `8` observables on those `35` cycles to **`max |Z| = 0.08`** (`O2: +0.02`, `O3: -0.03`, `O7: -0.08`). Because $3 \nmid (3^L - 2^S)$ identically for all $L, S \ge 1$, no analogous mod-3 lock exists for `3x±d`.

**Conclusion `[R]`:** Endoscopy, orbital integrals, $\kappa$-orbital integrals, Kottwitz–Shelstad transfer factors, Labesse–Langlands $L$-indistinguishability, Arthur multiplicity pairings, and the Fundamental Lemma collapse completely into the algebraic–arithmetic–carry firewall and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive `3x±d` cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Endoscopic / $\kappa$-Orbital Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ given by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n)\bmod 2, \dots, U_{q,d}^{k-1}(n)\bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Hence for any odd pairs $(q, d)$ and $(q', d')$, the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ exactly intertwines every $k$-step $\mathrm{SL}_2(\mathbb{Q}_3)$ $\kappa$-orbital integral $O^\kappa(\mathbf{1}_K)$, stable orbital integral $SO(\mathbf{1}_K)$, and Arthur multiplicity parity $m(\pi)$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** Induct on $k \ge 1$. For $k=1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, take $n' = n + 2^{k-1} \pmod{2^k}$. Inducting on $0 \le j \le k-1$ yields $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ counts odd steps prior to $j$. Because $q$ is odd, $q^{m_{k-1}} \equiv 1 \pmod 2$, so $n$ and $n'$ agree on their first $k-1$ parity bits and differ on bit $k-1$. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. Moreover, $x \mapsto qx+d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, fixing the truncated $2$-adic ruler multiset. Since $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, any endoscopic functional $\mathcal{F}(Q_{q,d}^{(k)}(n))$ pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier $\kappa$-Orbital / Endoscopic Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^\to(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the $\mathrm{SL}_2(\mathbb{F}_p)$ torus-weighted operator $S_p(q, d) = (p+1)A_0 + (p-1)A_1$ and the Hermitian directed endoscopic operator $K_p(q, d) = A_0 + A_1 + A_0^T + A_1^T + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ with ordered eigenvalues $\lambda_1 \ge \dots \ge \lambda_p$ and spectral $\kappa$-alternating trace $\sum_{j=0}^{p-1}(-1)^j \lambda_{j+1}$.
1. **Exact $d$-Invariance ($p \nmid d$):** For all $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^\to(q, 1) \xrightarrow{\sim} \Gamma_p^\to(q, d)$, so $\mathrm{Spec}(K_p)$, all modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$, $\|[A_0, A_1]\|_F$, and the $\kappa$-alternating trace coincide identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d, p \nmid q$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute on $\mathbb{F}_p$, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ splits off as an isolated fixed SCC ($\ge 2$ SCCs), and the spectral gap $\lambda_1 - \lambda_2$ vanishes identically.

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d(\sigma_0(x)) = d(2^{-1}x) = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus the permutation matrix $P_{\phi_d}$ conjugates $(A_0, A_1^{(q,1)})$ onto $(A_0, A_1^{(q,d)})$, preserving $S_p$, $K_p$, their spectra, and all traces.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$, so each column of $A_0 A_1 - A_1 A_0$ contains one $+1$ and one $-1$ in disjoint rows, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. When $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q\cdot 2^{-1})x$ commute and fix $0$, yielding $[A_0, A_1] = 0$, at least $2$ SCCs ($\{0\}$ and $\mathbb{F}_p^\times$), and $e_0$ as a second eigenvector at maximal eigenvalue $\lambda = 5$ independent of $\mathbf{1}$, forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Endoscopic Laws, $\alpha_3$-Sturmian Rigidity & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^B$ ($B = 320$) with $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with $x_{\min} \ge 2^{B_{\min}}$, valuations $v_t = v_2(qx_t+d)$, $b_t = \mathbf{1}[v_t = 1]$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor \log_2 q\rfloor$, $\delta_1 = \frac{1}{32}\cos(2\pi\alpha_3) \approx -0.02689812$, and $\rho_3(m) = \frac{(-3)^m}{2\cdot 3^m - 1}$.
1. **Channel A Valuation Laws:** For any adjacent-pair kernel $f(v_t, v_{t+1})$, $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[f] = \mathbb{E}_{\mathrm{Geom}(1/2)}[f] + \delta_1\big(f(1,1) - \mathbb{E}[f(1,1+G)] - \mathbb{E}[f(1+G,1)] + \mathbb{E}[f(1+G_1, 1+G_2)]\big)$ with $G, G_1, G_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$. In particular:
   - **`A1_Kappa_SL2`** ($f = \rho_3(|v_t - v_{t+1}|)$): $\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{1}{3} + \frac{2}{3}\sum_{g=1}^\infty 2^{-g}\rho_3(g) \approx 0.19312$; $\mathbb{E}_{\mathrm{Sync}}[A_1] = \mathbb{E}_{\mathrm{Geom}}[A_1] + \delta_1(1 - 2\mathbb{E}[\rho_3(G)] + \mathbb{E}_{\mathrm{Geom}}[A_1]) \approx 0.14970$.
   - **`A2_KS_Delta`** ($f = (-1)^{v_t - v_{t+1}}$): $\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{1}{9} \approx 0.11111$; $\mathbb{E}_{\mathrm{Sync}}[A_2] = \frac{1}{9} + \frac{16}{9}\delta_1 = \frac{1}{9} + \frac{1}{18}\cos(2\pi\alpha_3) \approx 0.06329$.
   - **`A3_Art_Mult`** ($f = \frac{1+(1-2b_t)(1-2b_{t+1})}{2} = \mathbf{1}[b_t = b_{t+1}]$): $\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{1}{2} = 0.50000$; $\mathbb{E}_{\mathrm{Sync}}[A_3] = \frac{1}{2} + 2\delta_1 = \frac{1}{2} + \frac{1}{16}\cos(2\pi\alpha_3) \approx 0.44620$.
2. **Channel B Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_q$-Sturmian rotation word $c_t = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$. For `3x±d` ($\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$), `00` and `111` are strictly forbidden and every subword satisfies Sturmian balance, yielding exact closed forms:
   - **`B1_U3_Endo`** ($\mathbf{1}[c_t+c_{t+1}+c_{t+2} \text{ even}](-1)^{c_{t+2}}$): $\mathbb{E}_{3x\pm d}[B_1] = \alpha_3 - 1 = \log_2 3 - 2 \approx -0.41504$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = (1-\alpha_3)(1-2\alpha_3) \approx -0.07053$; $\mathbb{E}_{\mathbb{F}_2[t]}[B_1] \equiv +1$.
   - **`B2_LL_Obstr`** ($\mathbf{1}[c_t=c_{t+1}=0] + \mathbf{1}[c_t=c_{t+1}=c_{t+2}=1]$): $B_2 \equiv 0$ identically on all `3x±d` and `SyncVM3(0.25)`; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = (1-\alpha_3)^2 + \alpha_3^3 \approx 0.37242$; $B_2 \equiv +1$ on $\mathbb{F}_2[t]$.
   - **`B3_Art_Sp4`** ($\mathbf{1}[c_t \neq c_{t+1} \text{ and } c_{t+1} \neq c_{t+2}]$): $\mathbb{E}_{3x\pm d}[B_3] = 3 - 4\alpha_3 = 7 - 4\log_2 3 \approx 0.66015$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = \alpha_3(1-\alpha_3) \approx 0.24278$; $B_3 \equiv 0$ on $\mathbb{F}_2[t]$.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint laws of $(v_0,\dots,v_{W-1}, c_0,\dots,c_{W-1})$ for any two odd offsets $d_1, d_2$ at fixed $q=3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \frac{1}{4}\cos(2\pi\theta_t)$ and $v_t \mid (b_t = 0) = 1 + G_t$ independently of $\theta_t$. Integrating $\theta_t \sim \mathrm{Unif}[0,1)$ gives $\mathbb{E}[b_t] = \frac{1}{2}$ and $\operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \frac{1}{32}\cos(2\pi\alpha_3) = \delta_1$. Conditioning on $(b_t, b_{t+1}) \in \{0,1\}^2$ gives the general identity; noting $\mathbb{E}_{\mathrm{Geom}}[(-1)^V] = -\frac{1}{3}$ yields $1 - 2(-\frac{1}{3}) + \frac{1}{9} = \frac{16}{9}$ for $A_2$, and $\mathbf{1}[b_t=b_{t+1}] = 1 - b_t - b_{t+1} + 2b_t b_{t+1}$ gives $\frac{1}{2} + 2\delta_1$ for $A_3$. For $A_1$, $|(1+G_1)-(1+G_2)| = |G_1 - G_2|$ matches $|V_1 - V_2|$ in distribution, where $P(|V_1-V_2|=0) = \frac{1}{3}$ and $P(|V_1-V_2|=k) = \frac{2}{3}2^{-k}$ ($k \ge 1$).
2. For $\theta_{t+1} \equiv \theta_t + \alpha_3 + O(|d|2^{-B_{\min}}) \pmod 1$, the length-3 Sturmian partition for $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$ has $P(010) = 2-3\alpha_3$, $P(011) = P(110) = 2\alpha_3-1$, $P(101) = 1-\alpha_3$, and $P(00) = P(111) = 0$. Substituting gives $\mathbb{E}[B_1] = P(110) - P(011) - P(101) = \alpha_3 - 1$, $B_2 \equiv 0$, and $\mathbb{E}[B_3] = P(010) + P(101) = 3 - 4\alpha_3$. Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ forces $c_t \equiv 0$, locking $(B_1, B_2, B_3) \equiv (1, 1, 0)$.
3. By `[P1a]`, $(v_0,\dots,v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ while $S_W < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary strips of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3a]` (Cycle Atlas Stratum Rigidity, Cyclic-Shift Invariance & Single-Necklace Null Degeneracy)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Degeneracy:** All `8` endoscopic cycle observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. Any cyclic-invariant functional has zero variance under $\mathcal{P}(\mathbf{v})$ whenever $\mathbf{v}$ has mode multiplicity $\ge L-1$ (`6 / 413` cycles), and zero variance under $\mathcal{G}(L, S)$ whenever $S \le L + 1$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ in a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing $x_1 = x_0, v_0 = 1, x_0 = |d|$, contradicting $L \ge 2$.
2. $O_2, \dots, O_7$ are uniform cyclic averages over $\mathbb{Z}/L\mathbb{Z}$ depending only on shift-equivariant local jets and the shift-invariant mean $\bar{v} = S/L$. $O_1 = \log(2 + (\operatorname{tr}\prod_{i=0}^{L-1}\gamma_i)^2)$ is invariant by trace cyclicity $\operatorname{tr}(AB)=\operatorname{tr}(BA)$. For $O_8$, shifting $\mathbf{v}$ conjugates the cyclic tridiagonal SPD Bruhat–Tits Laplacian $L_{\mathrm{Endo}}(\mathbf{v})$ by the cyclic shift permutation matrix $P^r$, leaving $\frac{1}{L}\log\det L_{\mathrm{Endo}}(\mathbf{v})$ invariant. Single-necklace multisets and $S = L+1$ compositions yield only cyclic shifts, forcing zero null variance. $\square$

---

### Theorem `[P3b]` (Exact Elementary Mod-3 Böhm–Sontacchi Parity Lock on `7x-d StratB` and Non-Transferability to `3x±d`)
**Statement `[P]`:**
1. Let $\mathbf{v} = (v_0, v_1, v_2, v_3, v_4) \in \mathbb{Z}_{\ge 1}^5$ be the valuation word of any primitive positive integer cycle of $T_{7,-|d|}$ with $L = 5$, $S = 14$ ($7^5 - 2^{14} = 423 = 3^2 \cdot 47$), and $3 \mid (423 / |d|)$ (i.e., $d \in \{-3, -47, -141\}$). Then $\mathbf{v}$ MUST have parity pattern `OOEEE` up to cyclic shift (exactly `2` adjacent odd entries and `3` even entries), forcing **exactly `3` even lag-1 differences (`ev1 = 3`) and `1` even lag-2 difference (`ev2 = 1`)**.
2. No analogous mod-3 congruence lock can exist for any `3x±d` cycle of any length $L \ge 1$ and sum $S \ge 1$.

**Proof `[P]`:**
1. By the exact Böhm–Sontacchi cycle identity, $x_0 = \frac{|d|}{7^5 - 2^{14}} C(\mathbf{v}) = \frac{|d|}{423} \sum_{j=0}^4 7^{4-j} 2^{A_j}$, where $A_0 = 0$ and $A_j = \sum_{r=0}^{j-1} v_r$. Since $x_0 \in \mathbb{Z}$ and $3 \mid (423/|d|)$, we must have $C(\mathbf{v}) \equiv 0 \pmod 3$. Reducing mod $3$ via $7 \equiv 1 \pmod 3$ and $2 \equiv -1 \pmod 3$ yields:
   $$C(\mathbf{v}) \equiv \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3.$$
   The sum of five $\pm 1$ terms is divisible by $3$ if and only if it equals $\pm 3$, i.e., four terms share one sign and one term has the opposite sign. Since $A_5 = S = 14$ is even, $(-1)^{A_j}$ flips parity at $j \to j+1$ iff $v_j$ is odd; a 4-to-1 sign split on $\mathbb{Z}/5\mathbb{Z}$ occurs if and only if there are exactly **two adjacent** sign flips — i.e., `OOEEE` up to cyclic shift! Every `OOEEE` word has `ev1 = 3` and `ev2 = 1`, whereas the complementary `OEOEE` (`50%` of permutations) gives $\sum (-1)^{A_j} = \pm 1 \not\equiv 0 \pmod 3$ and is strictly forbidden.
2. For any `3x±d` cycle, $3^L - 2^S \equiv -2^S \equiv \pm 1 \not\equiv 0 \pmod 3$ for all $L, S \ge 1$, so $3 \nmid (3^L - 2^S)$ identically. $\square$

---

## Section 2: Instrument 1 — Exact Endoscopy, Fundamental Lemma & Local Rigidity (`inst1_endoscopy_fl.c`)

### 2.1 Classical Endoscopy, Fundamental Lemma & Arthur Multiplicity Verification Table (`[C]`, `0` audit errors)

| Endoscopic Structure / Identity | Exact Invariants Verified | Residual / Error | Audit Verdict |
| :--- | :--- | :--- | :--- |
| **$\mathrm{SL}_2(\mathbb{Q}_p)$ Bruhat–Tits Orbital Integrals & FL** | $p \in \{3,5,7,11\}$, $m = 0\dots 6$ (`28/28` exact $(p,m)$ identities) + `15` direct ball $B(v_0, m+1)$ lattice enumerations (`0` boundary false positives): $O_{\gamma_+}, O_{\gamma_-}, SO_\gamma = \frac{p^{m+1}+p^m-2}{p-1}$, $O_\gamma^\kappa = (-p)^m = \Delta_{\text{unnorm}} SO^H$ | Exact integer (`0` errs); norm FL `< 1e-14` | `[PASS]` |
| **Labesse–Langlands $\mathrm{SL}_2(\mathbb{F}_q)$ $L$-Packet Splitting** | $q \in \{3,5,7,11\}$: complete $(q+4)\times(q+4)$ tables, $\sum d_i^2 = q(q^2-1)$, `476` Schur orthogonality pairs; size-2 $L$-packets $\{R_+, R_-\}, \{W_+, W_-\}$ semisimple-indistinguishable, stable sums constant on $\{u_+, u_-\}$, $\Theta_+-\Theta_- = \pm\sqrt{\eta q}$ | Schur `max = 4.09e-16`; stability `0.00e+00` | `[PASS]` |
| **Kottwitz–Shelstad $\mathrm{U}(3)/(\mathrm{U}(2)\times\mathrm{U}(1))$ FL** | $|\mathcal{D}(T, \mathrm{U}(3); \mathbb{Q}_p)| = 4$, character orthogonality of $\{1, \kappa_1, \kappa_2, \kappa_3\}$, **`68/68`** exact $(\kappa_1,\kappa_2,\kappa_3)$ FL identities across $p \in \{3,5,7,11\}$ ($r=0, m=0..6$ and equidistant $r=m=1$ building counts $1+p(p+1)^2$ vs $p+1$) | Exact integer (`0` errs) | `[PASS]` |
| **Arthur Local–Global Multiplicity Formula** | **`16/16`** packets on $\mathrm{Sp}_4$ (`6`), $\mathrm{SO}_5$ (`5`: Saito–Kurokawa $\varepsilon=\pm 1$, Yoshida, HPS), $\mathrm{Sp}_6$ (`5`); `305` local–global reps (`73` automorphic), exact $m(\pi) \in \{0,1\}$, exact count $|\Pi_\psi|/|\mathcal{S}_\psi|$, full Pontryagin orthogonality | Exact integer (`0` errs) | `[PASS]` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Endoscopic Conjugacy (`[P1a]`):** Across $k \in \{3,4,5,6,7\}$ and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, **`25 / 25`** bijections, identical truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-level $\mathrm{SL}_2(\mathbb{Q}_3)$ $\kappa$-orbital & Arthur-parity conjugacy checks pass with `0` errors (at $k = 7$: $\sum O^\kappa = 128$, $\sum SO = 16256$, $\sum m_{\mathrm{Art}} = 64$ identically across all 5 maps).
- **Prime-Affine Schreier Endoscopic Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Dir Gap (`3x+1`) | Dir Gap (`5x+1`) | Dir Gap (`7x+1`) | $\kappa$-Spec (`3x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Gap, SCCs) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `9.77e-15` | 4.690 | 1.6530 | 1.8520 | 1.5203 | 2.5021 | `0.0e+00`, `1.8e-15`, `2` |
| 13 | `2.66e-15` | 5.099 | 1.6295 | 1.0804 | 1.4412 | 1.1905 | `0.0e+00`, `3.6e-15`, `2` |
| 17 | `1.42e-14` | 5.831 | 1.4077 | 1.6619 | 1.3841 | 0.8663 | `0.0e+00`, `8.0e-15`, `2` |
| 19 | `1.47e-14` | 6.164 | 1.2613 | 1.3641 | 1.2685 | 1.6456 | `0.0e+00`, `1.1e-14`, `2` |
| 23 | `1.29e-14` | 6.782 | 1.5479 | 1.4124 | 1.2098 | 5.0000 | `0.0e+00`, `0.0e+00`, `3` |
| 29 | `1.42e-14` | 7.616 | 1.3621 | 1.1595 | 1.3298 | 1.5603 | `0.0e+00`, `1.7e-14`, `2` |
| 31 | `1.42e-14` | 7.874 | 1.1495 | 1.3158 | 1.2931 | 1.4934 | `0.0e+00`, `9.8e-15`, `2` |
| 37 | `1.73e-14` | 8.602 | 1.2660 | 1.2682 | 1.1986 | 3.0200 | `0.0e+00`, `2.6e-14`, `2` |
| 41 | `1.24e-14` | 9.055 | 1.1786 | 1.1511 | 1.3813 | 0.9334 | `0.0e+00`, `2.3e-14`, `2` |
| 43 | `1.78e-14` | 9.274 | 1.1636 | 1.0968 | 1.2833 | 1.1236 | `0.0e+00`, `3.2e-14`, `2` |

Summary: `iso_errs = 0` (`max = 1.78e-14`, exact modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$ match for $k=1..8$), `q_sep = 10/10`, `abelian_collapse = 10/10`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Endoscopic Dynamics (`inst2_bulk_endoscopy.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `A1_Kappa_SL2` | `A2_KS_Delta` | `A3_Art_Mult` | `B1_U3_Endo` | `B2_LL_Obstr` | `B3_Art_Sp4` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 2.0047 | 0.5849 | `0` | `0` | `0` | +0.19483 | +0.11490 | +0.49897 | -0.41526 | `0.00000` | +0.66036 |
| **`3x-1`** | 2.0014 | 0.5848 | `0` | `0` | `0` | +0.19333 | +0.11173 | +0.49986 | -0.41490 | `0.00000` | +0.66020 |
| **`3x+5`** | 2.0038 | 0.5851 | `0` | `0` | `0` | +0.19586 | +0.11503 | +0.50272 | -0.41485 | `0.00000` | +0.65973 |
| **`3x-5`** | 2.0046 | 0.5848 | `0` | `0` | `0` | +0.19181 | +0.11046 | +0.49974 | -0.41480 | `0.00000` | +0.65961 |
| **`3x+7`** | 2.0029 | 0.5849 | `0` | `0` | `0` | +0.19336 | +0.11105 | +0.50037 | -0.41509 | `0.00000` | +0.66026 |
| **`3x+11`** | 2.0051 | 0.5851 | `0` | `0` | `0` | +0.19498 | +0.11303 | +0.50150 | -0.41505 | `0.00000` | +0.66029 |
| **`5x+1`** | 2.0006 | 0.3217 | 44914 | `0` | `0` | +0.18861 | +0.10541 | +0.49654 | +0.03423 | +0.35611 | +0.32188 |
| **`7x+1`** | 1.9971 | 0.8073 | `0` | 52349 | `0` | +0.19289 | +0.11210 | +0.49983 | -0.19256 | +0.42217 | +0.19252 |
| **`F2[t]`** | 2.0000 | `0.0000` | 126000 | `0` | `0` | +0.19803 | +0.11816 | +0.50222 | `+1.00000` | `+1.00000` | `0.00000` |
| **`SyncVM3(0.25)`** | 2.0052 | 0.5851 | `0` | `0` | `0` | **+0.15249** | **+0.06768** | **+0.44765** | -0.41490 | `0.00000` | +0.65985 |
| **`Geom(1/2)`** | 1.9980 | 0.4998 | 31509 | 15485 | 2000 | +0.19154 | +0.10851 | +0.50080 | -0.00027 | +0.37523 | +0.24983 |
| **`IID-Carry(a3)`** | 2.0019 | 0.5823 | 21929 | 24373 | 2000 | +0.19568 | +0.11443 | +0.50252 | -0.06988 | +0.37048 | +0.24315 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `A1_Kappa_SL2` | `A2_KS_Delta` | `A3_Art_Mult` | `B1_U3_Endo` | `B2_LL_Obstr` | `B3_Art_Sp4` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | -0.49 | -0.74 | +0.45 | +0.95 | +0.00 | -0.39 |
| **`3x+5`** | +0.33 | +0.03 | +1.88 | +1.10 | +0.00 | -1.53 |
| **`3x-5`** | -0.98 | -1.04 | +0.39 | +1.24 | +0.00 | -1.80 |
| **`3x+7`** | -0.47 | -0.89 | +0.71 | +0.45 | +0.00 | -0.25 |
| **`3x+11`** | +0.05 | -0.43 | +1.26 | +0.56 | +0.00 | -0.18 |
| **`5x+1`** | -2.04 | -2.22 | -1.23 | +1559.19 | +3659.67 | -1117.64 |
| **`7x+1`** | -0.63 | -0.65 | +0.44 | +736.70 | +3083.39 | -1525.55 |
| **`F2[t]`** | +1.04 | +0.76 | +1.65 | +5381.32 | $+\infty$ (lock) | -2247.81 |
| **`SyncVM3(0.25)`** | **-13.55** | **-10.77** | **-25.45** | +0.97 | +0.00 | -1.25 |
| **`Geom(1/2)`** | -1.08 | -1.50 | +0.94 | +205.56 | +247.04 | -257.54 |
| **`IID-Carry(a3)`** | +0.27 | -0.11 | +1.80 | **+201.57** | **+231.32** | **-262.60** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement:**
  - `Geom(1/2)` theory vs `3x+1`: `A1` `0.19312` vs `0.19483` ($Z = +0.79$), `A2` `0.11111` vs `0.11490` ($Z = +1.25$), `A3` `0.50000` vs `0.49897` ($Z = -0.74$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `0.14970` vs `0.15249` ($Z = +1.25$), `A2` `0.06329` vs `0.06768` ($Z = +1.39$), `A3` `0.44620` vs `0.44765` ($Z = +1.00$).
  - Sturmian `3x+1` theory vs observed: `B1` `-0.41504` vs `-0.41526` ($Z = -0.84$), `B2` `0.00000` vs `0.00000` (exact lock), `B3` `0.66015` vs `0.66036` ($Z = +0.72$).
  - `IID-Carry(a3)` theory vs observed: `B1` `-0.07053` vs `-0.06988` ($Z = +0.38$), `B2` `0.37242` vs `0.37048` ($Z = -1.21$), `B3` `0.24278` vs `0.24315` ($Z = +0.23$).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t| = \mathbf{1.88}$ (Channel A) and $\mathbf{1.80}$ (Channel B).
- **Positive Controls (`[C]`):** Channel A detects `SyncVM3(0.25)` at `t = -13.55, -10.77, -25.45`, and Channel B separates `3x+1` from rate-matched `IID-Carry(alpha_3)` at `t = +201.57, +231.32, -262.60`.

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_endoscopy.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (`[P3a]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** shift errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 2.98e-14`).
- **Self-Audit 2 (Sorted-Multiset Positive Control, `M = 1,000` null draws/cycle):** **`8 / 8`** observables pass with massive arrangement sensitivity:

| Observable | Endoscopic / Orbital-Integral Definition | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_SL2_Stab` | $\mathrm{SL}_2(\mathbb{R})$ stable conjugacy monodromy $\log(2+(\operatorname{tr}\prod\gamma_i)^2)$ | `386 / 413` | `+14.76` ($N=407$) | `+11.29` ($N=114$) |
| `O2_SL2_Kappa` | Lag-1 $\mathrm{SL}_2(\mathbb{Q}_3)$ Fundamental Lemma $\kappa$-orbital ratio $O^\kappa / SO$ | `370 / 413` | `+50.57` ($N=407$) | `+28.91` ($N=114$) |
| `O3_KS_Delta` | Lag-2 $\mathrm{SL}_2(\mathbb{Q}_5)$ Kottwitz–Shelstad transfer factor $(-5)^{-|v_{i+1}-v_{i-1}|}$ | `329 / 413` | `+29.14` ($N=407$) | `+14.72` ($N=114$) |
| `O4_U3_FL` | 3-step $\mathrm{U}(3)/(\mathrm{U}(2)\times\mathrm{U}(1))$ FL $\kappa_1/\kappa_3$ ratio | `382 / 413` | `+40.64` ($N=407$) | `+27.45` ($N=114$) |
| `O5_LL_LPack` | Labesse–Langlands $\mathrm{SL}_2(\mathbb{F}_5)$ $L$-packet character $\Theta_{R_+}$ | `360 / 413` | `+64.47` ($N=403$) | `+32.35` ($N=114$) |
| `O6_Art_Sp4` | 3-place $\mathrm{Sp}_4$ Arthur multiplicity on $\mathcal{S}_\psi = (\mathbb{Z}/2\mathbb{Z})^2$ | `332 / 413` | `+67.46` ($N=393$) | `+35.97` ($N=114$) |
| `O7_Art_SO5` | 4-place $\mathrm{SO}_5$ Saito–Kurokawa Arthur multiplicity $\times$ Weyl discriminant | `359 / 413` | `+58.75` ($N=396$) | `+26.88` ($N=110$) |
| `O8_Endo_Det` | Cyclic Bruhat–Tits endoscopic transfer Laplacian $\frac{1}{L}\log\det L_{\mathrm{Endo}}(\mathbf{v})$ | `370 / 413` | `+74.71` ($N=407$) | `+34.03` ($N=114$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_SL2_Stab` | `O2_SL2_Kappa` | `O3_KS_Delta` | `O4_U3_FL` | `O5_LL_LPack` | `O6_Art_Sp4` | `O7_Art_SO5` | `O8_Endo_Det` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +0.24 | -0.48 | -1.15 | +0.47 | +0.60 | +0.32 | -0.64 | +0.34 |
| `3x+d StratB` (41) | -0.96 | +0.95 | +0.46 | +1.21 | -0.04 | -0.43 | +1.27 | +0.04 |
| `3x-d StratB` (79) | -0.36 | -1.12 | +0.86 | -0.74 | -1.18 | -0.87 | +0.05 | -1.10 |
| `5x+d StratA` (34) | +0.03 | -0.06 | -0.76 | +1.72 | -1.67 | -1.23 | +0.38 | -0.93 |
| `5x+d StratB` (74) | -0.50 | +1.56 | +1.72 | +2.19 | +1.59 | +1.13 | +1.37 | +1.22 |
| `5x-d StratA` (10) | -0.68 | -0.81 | +0.97 | -0.93 | -0.77 | -0.87 | -0.20 | -1.40 |
| `5x-d StratB` (21) | +0.21 | -0.86 | +0.65 | -1.31 | +1.04 | +2.12 | -0.68 | +0.74 |
| `7x+d StratA` (10) | +0.55 | -1.48 | +1.63 | -1.08 | +0.35 | -0.70 | -0.65 | -1.42 |
| `7x+d StratB` (6) | -0.74 | +1.17 | +1.11 | -0.85 | +0.53 | +2.24 | +0.54 | +1.09 |
| `7x-d StratA` (4) | +1.66 | +0.72 | -1.38 | -0.27 | +0.51 | +1.32 | -0.79 | +1.46 |
| `7x-d StratB` (42)* | -0.38 | **+5.05*** | **-3.63*** | +0.41 | +0.90 | +0.27 | +1.44 | +2.10 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.86** | **-0.35** | **+0.97** | **+0.11** | **-0.98** | **-0.96** | **+0.76** | **-0.86** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_SL2_Stab` | `O2_SL2_Kappa` | `O3_KS_Delta` | `O4_U3_FL` | `O5_LL_LPack` | `O6_Art_Sp4` | `O7_Art_SO5` | `O8_Endo_Det` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +1.46 | -0.76 | -1.50 | +0.66 | +0.07 | -0.66 | -1.25 | +0.47 |
| `3x+d StratB` (41) | -1.35 | +1.01 | +0.65 | +0.93 | +0.70 | +0.05 | +1.26 | +1.01 |
| `3x-d StratB` (79) | +0.38 | -0.80 | +0.92 | -0.33 | -0.32 | -0.66 | +0.16 | -0.67 |
| `5x+d StratA` (34) | -1.85 | -0.12 | -0.72 | +2.23 | -1.11 | -0.62 | -0.38 | +1.08 |
| `5x+d StratB` (74) | -0.23 | +0.91 | +1.16 | +1.28 | +0.58 | -0.12 | +1.56 | -0.38 |
| `5x-d StratA` (10) | +0.77 | +1.50 | +1.58 | -0.14 | +0.22 | -0.03 | +0.65 | +0.71 |
| `5x-d StratB` (21) | -0.70 | -0.65 | +0.55 | -1.18 | +0.70 | +1.76 | -0.42 | +0.25 |
| `7x+d StratA` (10) | -0.92 | -1.06 | +1.83 | -1.43 | +0.10 | -1.20 | -1.49 | -0.21 |
| `7x+d StratB` (6) | -0.95 | +0.25 | -0.08 | -0.42 | -0.21 | +1.62 | +0.23 | -0.31 |
| `7x-d StratA` (4) | +0.77 | +0.39 | -1.50 | -0.16 | +0.10 | +1.13 | -1.12 | +0.64 |
| `7x-d StratB` (42)* | -1.21 | +2.52 | **-4.21*** | -3.12 | +0.51 | +0.28 | **+4.23*** | -0.66 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.48** | **-0.06** | **+1.13** | **+0.28** | **+0.15** | **-0.51** | **+0.87** | **+0.05** |

*\*Complete diagnosis in Section 4.3 (Theorem `[P3b]` & Self-Audit 3).*

### 4.3 Matrix Verdict & Self-Audit 3 (`[P][C][R]`)
- **All `10` non-`7x-d-StratB` strata (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`):** **`0 / 160` hits** at both Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`) and secondary threshold (`|Z| >= 3.574`).
- **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.27}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.35}$ under $\mathcal{G}(L, S)$.
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{0.98}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.13}$ under $\mathcal{G}(L, S)$.
- **Complete Diagnosis of the `3 / 176` (`|Z| >= 4.026`) / `4 / 176` (`|Z| >= 3.574`) Exceedances in `7x-d StratB` (Self-Audit 3, `[P3b]`):**
  - Of the `42` cycles in `7x-d StratB`, `35` have $L = 5, S = 14$ with $d \in \{-3, -47, -141\}$ ($3 \mid (423/|d|)$), and **`35 / 35` (`100%`)** are arithmetically locked to parity pattern `OOEEE` (`ev1 = 3, ev2 = 1`) by Theorem `[P3b]` ($7 \equiv 1, 2 \equiv -1 \pmod 3 \implies \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$).
  - By contrast, for $d = -9$ ($3 \nmid 423/9 = 47$), **`0 / 2`** cycles are `OOEEE`.
  - Conditioning $\mathcal{P}(\mathbf{v})$ on elementary mod-3 admissibility $\sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$ across those `35` locked cycles collapses all `8` endoscopic observables completely into white noise:
    `O1 = -0.03`, `O2 = +0.02`, `O3 = -0.03`, `O4 = +0.01`, `O5 = -0.02`, `O6 = -0.06`, `O7 = -0.08`, `O8 = -0.05` (**`max |Z| = 0.08`**).
  - Thus the `7x-d StratB` exceedances are `100%` explained by an elementary mod-3 Böhm–Sontacchi congruence of $7^5 - 2^{14} = 423 = 9\cdot 47$ (impossible for `3x±d` since $3 \nmid (3^L - 2^S)$) and reflect zero endoscopic or orbital-integral structure.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Endoscopy, Orbital Integrals & the Fundamental Lemma Fail as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word $\kappa$-orbital integral and Arthur parity invariant is strictly conjugate across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`), and every prime-affine Schreier endoscopic operator at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$ (`10/10` primes, `max err = 1.78e-14`).
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven $\mathrm{SL}_2(\mathbb{Q}_3)$ $\kappa$-orbital ratios, Kottwitz–Shelstad transfer signs, and Saito–Kurokawa Arthur multiplicities match i.i.d. $\mathrm{Geom}(1/2)$ identically across all `3x±d` maps (`max |t| = 1.88`) while detecting `SyncVM3(0.25)` at `10.77σ–25.45σ`; carry-driven $\mathrm{U}(3)$ Galois-cohomology characters, Labesse–Langlands obstructions, and $\mathrm{Sp}_4$ Arthur multiplicities lock onto the exact $d$-independent $\alpha_3$-Sturmian rotation law (`max |t| = 1.80`, TV distance $< 10^{-50}$) while crushing `IID-Carry(alpha_3)` at `201.57σ–262.60σ`.
   - **Primitive cycle valuation words (`[P3a]`, `[P3b]`):** Across all `10` strata outside `7x-d StratB` (`160` cells, including `100%` of `3x±d` and `5x±d`) and pooled `3x±d ALL StratB` (`120` cycles), all `8` shift-invariant endoscopic observables (`0/6,017` shift errors, `8/8` sorted-multiset positive controls at `+14.76σ..+74.71σ`) yield **`0` hits** at both `|Z| >= 3.574` and `|Z| >= 4.026` (`max |Z| = 0.98 / 1.13` pooled). The sole raw exceedances (`3 / 176` at `4.026`, `4 / 176` at `3.574`) reside exclusively in `7x-d StratB` and are completely accounted for (`max |Z|: 5.05 -> 0.08`) by an elementary mod-3 divisibility lock (`[P3b]`) of $7^5 - 2^{14} = 423 = 9 \cdot 47$ that cannot occur for `3x±d`.

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_endoscopy_fl.c`, `inst2_bulk_endoscopy.c`, and `inst3_cycle_endoscopy.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`4.86 s`** (`< 15 s`) with **`0` errors**, **`0` warnings**, and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C495`, Elimination Filter Test `538`).**

---

## Part II — Continent 496 (`Test 539`): Drinfeld Shtukas, Function-Field Global Langlands Correspondence, Eichler–Shimura Congruence Relations & V. Lafforgue's Excursion Operators

# Wave 207B-B (`C496`, Elimination Filter Test `539`): Drinfeld Shtukas, Function-Field Global Langlands Correspondence, Eichler–Shimura Congruence Relations, Partial Frobenii & V. Lafforgue's Excursion Operators Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (`0 / 176` Bonferroni exceedances at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t_A| = 2.07$ and $\max |t_B| = 1.43$; exact $2$-adic 5-map Drinfeld-shtuka / Lafforgue-excursion conjugacy `[P1a]` and exact prime-affine 3-map Schreier Eichler–Shimura / excursion $d$-invariance `[P1b]`).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_shtuka.c`, `inst2_bulk_shtuka.c`, `inst3_cycle_shtuka.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` 1024-bit overflows**, **`3.872s`** total wall-clock time (`0` Lean LOC added).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 207B-B (`C496`, Elimination Filter Test `539`) investigates the strictly virgin (`[0-HIT]`) arithmetic-geometric and Langlands-program continent spanning **Rank-$r$ Drinfeld Shtukas** $(\mathcal{E} \dashrightarrow \mathcal{E}' \xleftarrow{\tau} {}^\tau\mathcal{E})$ over $\mathbb{P}^1_{\mathbb{F}_q}$, **Birkhoff–Grothendieck leg modifications & Harder–Narasimhan truncations** $\mathrm{Sht}^{\le \mu}$, **Partial Frobenius commuting operators** $F_1 \circ F_2 = F_2 \circ F_1 = F_{\mathrm{tot}}$, **Eichler–Shimura congruence relations** $F^2 - a_p F + p = 0$ on $H^1_{\text{ét}}(X_0(N)_{\mathbb{F}_p})$, **Drinfeld's Function-Field Global Langlands Correspondence** matching Bruhat–Tits quotient graph harmonic cochain Hecke eigenvalues $T_P$ on $\Gamma_0(\mathfrak{n}) \backslash \mathcal{T}_\infty$ to Frobenius traces $a_P(E)$ over $\mathbb{F}_2(T)$, **V. Lafforgue's Excursion Operators** and **Chenevier–Taylor–Lafforgue $n$-point determinant / pseudo-character laws** on $\mathrm{GL}_2$ and $\mathrm{GL}_3$, and **Drinfeld–Stuhler / Langlands–Rapoport / Eichler–Deuring isogeny-class mass formulas**—testing whether any invariant from this continent separates `3x+1` from additive shifts, multiplier variants, or nulls on the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Drinfeld Shtuka & Langlands Foundations** | `[C]` | Exact Birkhoff–Grothendieck $\dim \mathrm{End}_{\mathbb{P}^1}(\bigoplus \mathcal{O}(a_i))$ & 2-leg degree balance (`39/39`) + exact Partial Frobenius commutativity $F_1 F_2 = F_2 F_1 = F_{\mathrm{tot}}$ & Lefschetz `#Fix` over $\mathbb{F}_{2^3}, \mathbb{F}_{2^4}, \mathbb{F}_{3^2}, \mathbb{F}_{3^3}$ (`6,780` states); exact Eichler–Shimura $F^2 - a_p F + p = 0$ across `7` modular curves $X_0(N)$ ($N \in \{11, 14, 15, 17, 19, 37a, 37b\}$) + $\eta(z)^2\eta(11z)^2$ (`97/97`); exact **Drinfeld $\mathrm{GL}_2(\mathbb{F}_2(T))$ Global Langlands** $T_P(v_2) = a_P(E) v_2$ on $\Gamma_0(T^3+1)\backslash\mathcal{T}_\infty$ vs $E: y^2+Txy+y=x^3$ across all `12/12` good irreducible primes $\deg P \le 5$; exact **V. Lafforgue Excursion / Determinant Laws** on $\mathrm{GL}_2$ (`50/50 × 3`), $\mathrm{GL}_3$ (`50/50 × 2`), $\mathrm{GL}_4$ positive control (`20/20` non-zero); exact **Langlands–Rapoport / Eichler–Deuring** full $\mathbb{F}_p$ (`8/8`, $\sum 1/|\mathrm{Aut}| = p$) & supersingular Hasse-invariant (`12/12`, $\sum 1/|\mathrm{Aut}| = (p-1)/24$) mass formulas | `39/39` Shtuka/PF (`6,780` states), `97/97` ES + `12/12` Drinfeld $\mathrm{GL}_2(\mathbb{F}_2(T))$, `50/50` $\mathrm{GL}_2$ + `50/50` $\mathrm{GL}_3$ + `20/20` $\mathrm{GL}_4$, `8/8` + `12/12` mass checks (`0` errors, `inst1_shtuka.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Drinfeld-Shtuka / Excursion Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, the $k$-step parity map $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking exact Weil-pure $q=2$ Frobenius excursion traces $\sum \mathrm{tr}(F(\mathbf{b})) = S_k$ ($S_k = 3 S_{k-1} - 8 S_{k-2}$), Weil-tempered word counts $\mathbf{1}[\mathrm{tr}^2 \le 4\cdot 2^k]$, and $|\mathrm{tr}|$-sums identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `992/992` explicit conjugacy checks, `5/5` bit-identical sums at every level $k$; at $k = 7$: $\sum \mathrm{tr} = 2019$, `Weil_tempered = 79`, $\sum |\mathrm{tr}| = 2129$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Eichler–Shimura / Excursion Rigidity:** Dilation $\tau_d(x) = dx \pmod p$ enforces exact entrywise similarity of the directed partial-Frobenius operator $\mathcal{F}_p(q, d)$, the self-adjoint Eichler–Shimura Hecke operator $\mathcal{T}_p^{\mathrm{ES}}(q, d)$, and the composite Lafforgue excursion operator $\mathcal{E}_p(q, d) = P_{g_0}P_{g_1} + 2 P_{g_1}P_{g_0}$ across all $d \not\equiv 0 \pmod p$ (`3x+1 == 3x-1 == 3x+5`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact entrywise $\tau_d$ conjugacy and `3x+1 == 3x-1 == 3x+5` across all `24` power traces $\bmod p^3$ & SCC count (`1`); `10/10` separation vs `5x+1`, `10/10` vs `7x+1`, `10/10` vs Abelian `3x+p` (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Shtuka / Excursion Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_EndDim`, `A2_ExcTr2`, `A3_LaffNC3`) matches exact closed-form `Geom(1/2)` laws `(14/3, 5/16, 3/16)` across all `11` non-sticky ensembles and isolates `SyncVM3(0.25)` `(9/2, -13/64, 27/256)` at `25.97σ–50.42σ`. Channel B (`B1_ES00`, `B2_ESWeil`, `B3_ShtDegV`) locks all six `3x±d` maps identically to exact $\alpha_3$-Sturmian laws `(0, 0, 0.244414)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 1, 0)`, and crushes rate-matched `IID-Carry(a3)` at `77.64σ–161.43σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` exact 1024-bit steps, `0` overflows); `3x±d` vs `3x+1`: $\max |t_A| = 2.07$, $\max |t_B| = 1.43$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 77.64σ`, `max sep = 161.43σ` vs `IID-Carry(a3)` (`inst2_bulk_shtuka.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant Drinfeld-Shtuka / Eichler–Shimura / Partial-Frobenius / Lafforgue-Excursion observables pass every invariance (`0 / 6,017`) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [19.12, 66.13]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`, `M = 1,000` null draws/cycle); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 2.73$, $\max |Z|_{\mathcal{G}} = 2.17$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.37$, $\max |Z|_{\mathcal{G}} = 1.10$ (`inst3_cycle_shtuka.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_shtuka.c`): Exact Drinfeld Shtuka, Function-Field Global Langlands, Eichler–Shimura & V. Lafforgue Excursion Engine + Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Drinfeld Shtuka, Eichler–Shimura & Function-Field Langlands Foundations Verified to `0` Errors (`[C]`)

To ensure every arithmetic-geometric and automorphic construction is verified from first principles rather than heuristically approximated, `inst1_shtuka.c` runs four standalone exact-arithmetic verification suites (`0` errors across all checks):

1. **Suite 1A — Exact Rank-$r$ Drinfeld Shtukas on $\mathbb{P}^1_{\mathbb{F}_q}$, Birkhoff–Grothendieck Leg-Modification Calculus & Partial Frobenius Commutativity (`39 / 39` Exact Checks, `6,780` 2-Leg Shtuka States `[C]`):**
   - **Birkhoff–Grothendieck endomorphism dimension & Harder–Narasimhan balance:** For rank-$r$ vector bundles $\mathcal{E} \cong \bigoplus_{i=1}^r \mathcal{O}(a_i)$ on $\mathbb{P}^1_{\mathbb{F}_q}$, verifies the exact formula $\dim_{\mathbb{F}_q} \mathrm{End}_{\mathbb{P}^1}(\mathcal{E}) = \sum_{i,j=1}^r \max(a_i - a_j + 1, 0)$ across rank-$2$ (`5` splittings) and rank-$3$ (`4` splittings) bundles, together with degree conservation $\deg(\mathcal{E}_0) = 0 \to \deg(\mathcal{E}_1) = +1 \to \deg(\mathcal{E}_2) = \deg({}^\tau\mathcal{E}_0) = 0$ and Harder–Narasimhan instability gap $2d$ for 2-leg Drinfeld shtukas with zero-leg $\mu_1 = (1, 0)$ and pole-leg $\mu_2 = (0, -1)$ across truncations $d \in \{0, 1, 2, 3, 4\}$.
   - **Exact Partial Frobenius Commutativity $F_1 \circ F_2 = F_2 \circ F_1 = F_{\mathrm{tot}}$:** Over explicit finite field extensions $\mathbb{F}_{2^3}, \mathbb{F}_{2^4}, \mathbb{F}_{3^2}, \mathbb{F}_{3^3}$ (exact irreducible polynomial arithmetic verifying $\tau^m = \mathrm{id}$ and $\#\mathrm{Fix}(\tau) = q$), models a 2-leg Drinfeld shtuka commuting square $(u_1, u_2, g) \in \mathbb{F}_{q^m} \times \mathbb{F}_{q^m} \times \mathrm{GL}_2(\mathbb{F}_2)$ where disjoint-place modifications act via $F_1(u_1, u_2, g) = (u_1^q, u_2, L(u_1)g)$ and $F_2(u_1, u_2, g) = (u_1, u_2^q, g R(u_2))$. Verifies exact statewise commutativity $F_1 \circ F_2 = F_2 \circ F_1 = F_{\mathrm{tot}}$ across all **`6,780`** shtuka states, exact partial-Frobenius Lefschetz fixed-point counts $\#\mathrm{Fix}(F_1) = \#\mathrm{Fix}(F_2) = 6 q^m$, and exact total-Frobenius Lefschetz counts $\#\mathrm{Fix}(F_{\mathrm{tot}}) = 8$ ($q = 2$) and `14` ($q = 3$).

2. **Suite 1B — Exact Eichler–Shimura Congruence Relation (`97 / 97` Checks) & Drinfeld's $\mathrm{GL}_2(\mathbb{F}_2(T))$ Global Langlands Correspondence (`12 / 12` Good Primes $\deg P \le 5$ `[C]`):**
   - **Part 1B(i) — Eichler–Shimura on $H^1_{\text{ét}}(X_0(N)_{\mathbb{F}_p})$:** Across `7` modular elliptic curves (`11a1`, `14a1`, `15a1`, `17a1`, `19a1`, `37a1`, `37b1`) and good primes $p \in \{2, 3, 5, 7, 11, 13, 17, 19\}$ ($p \nmid N$), directly enumerates $\#E(\mathbb{F}_p)$ to obtain $a_p = p + 1 - \#E(\mathbb{F}_p)$, verifies the Hasse–Weil bound $a_p^2 \le 4p$, directly enumerates $\#E(\mathbb{F}_{p^2})$ over $\mathbb{F}_{p^2}$ ($p \le 13$) to confirm the exact Eichler–Shimura congruence relation $\#E(\mathbb{F}_{p^2}) = p^2 + 1 - (a_p^2 - 2p)$, verifies the Frobenius power-trace recurrence $t_r = a_p t_{r-1} - p t_{r-2} = \alpha_p^r + \bar\alpha_p^r$ ($r = 1 \dots 5$) with Weil purity $|t_r| \le 2 p^{r/2}$, and independently expands $\eta(z)^2 \eta(11z)^2 = \sum c_n q^n$ in exact integer arithmetic confirming $c_p = a_p(X_0(11))$ for all `11` good primes $p \le 37$ (`97 / 97` exact).
   - **Part 1B(ii) — Exact Drinfeld Function-Field Global Langlands Correspondence on $\mathrm{GL}_2(\mathbb{F}_2(T))$:** For $A = \mathbb{F}_2[T]$ and level $\mathfrak{n} = (T^3 + 1) = (T + 1)(T^2 + T + 1)$, explicitly constructs the finite projective line $\mathbb{P}^1(A/\mathfrak{n})$ (`15` points), the `8`-edge quotient core $E_0(\Gamma_0(\mathfrak{n}) \backslash \mathcal{T}_\infty)$ of the Bruhat–Tits tree $\mathcal{T}_\infty$ of $\mathrm{PGL}_2(\mathbb{F}_2((T^{-1})))$, exact lifts of all `15` cosets into $\mathrm{SL}_2(\mathbb{F}_2[T])$, and verifies exact harmonicity at every $v_0$-vertex and cuspidality at all `4` cusps for the unique cuspidal newform harmonic cochain $v_2 = (0, 0, 1, 0, -1, -1, 1, 0) \in H_!(\Gamma_0(T^3+1) \backslash \mathcal{T}_\infty, \mathbb{Z})$. Applying the exact Hecke operators $T_P = \sum_{\deg r < \deg P} \begin{pmatrix} 1 & r \\ 0 & P \end{pmatrix} + \begin{pmatrix} P & 0 \\ 0 & 1 \end{pmatrix}$ via exact Iwahori Gauss reduction in $\mathrm{GL}_2(\mathbb{F}_2[T])$ to every good irreducible prime $P \in \mathbb{F}_2[T]$ of degree $\le 5$ (`T`, `2` degree-3, `3` degree-4, and `6` degree-5 primes — `12` primes total), Instrument 1 verifies **exact integer equality $T_P(v_2) = a_P(E)\, v_2$** against direct point counts $a_P(E) = 2^{\deg P} + 1 - \#E(\mathbb{F}_2[T]/(P))$ of the Drinfeld modular elliptic curve $E/\mathbb{F}_2(T): y^2 + Txy + y = x^3$ ($\Delta = T^3 + 1$, $j = T^{12}/(T^3+1)$), together with the Ramanujan–Petersson Weil bound $a_P^2 \le 4 \cdot 2^{\deg P}$ (`12 / 12` exact, `0` errors).

3. **Suite 1C — Exact V. Lafforgue Excursion Operators & Chenevier–Taylor–Lafforgue Determinant Laws (`120 / 120` Checks `[C]`):**
   Over $\mathbb{F}_p$ ($p = 10{,}007$):
   - **$\mathrm{GL}_2(\mathbb{F}_p)$ (`50 / 50` random tuples):** Verifies (i) the $2$-point Cayley–Hamilton excursion identity $t(gh) + \det(h)\,t(gh^{-1}) = t(g)t(h)$; (ii) the $3$-point Lafforgue–Fricke–Vogt identity $t(ghk) + t(gkh) = t(g)t(hk) + t(h)t(gk) + t(k)t(gh) - t(g)t(h)t(k)$; and (iii) exact vanishing of the $3$-point signed cycle-trace excursion antisymmetrizer $\mathcal{E}_3(g_1, g_2, g_3) = \sum_{\pi \in S_3} \mathrm{sgn}(\pi)\, t_\pi(g_1, g_2, g_3) = 0$.
   - **$\mathrm{GL}_3(\mathbb{F}_p)$ (`50 / 50` random tuples):** Verifies (i) exact vanishing of the $4$-point Chenevier–Taylor–Lafforgue signed $S_4$-excursion $\mathcal{E}_4(g_1, g_2, g_3, g_4) = \sum_{\pi \in S_4} \mathrm{sgn}(\pi)\, t_\pi(g_1, g_2, g_3, g_4) = 0$ (`24` permutations); and (ii) exact reconstruction of the $3$-variable determinant polynomial $\det(x_1 g_1 + x_2 g_2 + x_3 g_3) = \frac{1}{6}\bigl(t(A)^3 - 3t(A)t(A^2) + 2t(A^3)\bigr)$ purely from Lafforgue excursion traces.
   - **$\mathrm{GL}_4(\mathbb{F}_p)$ positive control (`20 / 20` non-zero):** Verifies $\mathcal{E}_4 \ne 0$ on all `20` random $\mathrm{GL}_4(\mathbb{F}_p)$ quadruples, confirming that $\mathcal{E}_4 \equiv 0$ is a genuine rank-3 Lafforgue determinant law.

4. **Suite 1D — Exact Drinfeld–Stuhler / Langlands–Rapoport & Eichler–Deuring Isogeny-Class Mass Formulas (`20 / 20` Primes `[C]`):**
   - **Full $\mathbb{F}_p$ isomorphism-class mass (`8 / 8` primes $p \in [5, 29]$):** Explicitly partitions all non-singular Weierstrass pairs $(a, b) \in \mathbb{F}_p^2$ ($4a^3 + 27b^2 \not\equiv 0 \pmod p$) into exact $(u^4 a, u^6 b)$ isomorphism orbits and verifies $\sum_{E/\mathbb{F}_p} \frac{12}{|\mathrm{Aut}_{\mathbb{F}_p}(E)|} = 12p$ identically.
   - **Supersingular Eichler–Deuring mass (`12 / 12` primes $p \in [5, 43]$):** Evaluates the exact Legendre Hasse-invariant polynomial $H_p(\lambda) = \sum_{k=0}^{(p-1)/2} \binom{(p-1)/2}{k}^2 \lambda^k$ over $\mathbb{F}_{p^2}$, extracts all distinct supersingular $j$-invariants $j(\lambda) = 256(\lambda^2 - \lambda + 1)^3 / (\lambda^2(\lambda - 1)^2)$, and verifies the exact mass identity $\sum_{E\text{ ss}/\overline{\mathbb{F}}_p} \frac{24}{|\mathrm{Aut}(E)|} = p - 1$ (`0` errors).

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Drinfeld-Shtuka / Lafforgue-Excursion Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ map $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any functor assigning a Weil-pure $q=2$ Eichler–Shimura / Drinfeld-shtuka Frobenius excursion matrix $F(\mathbf{b}) = \prod_{j=0}^{k-1} F_{b_j} \in \mathrm{GL}_2(\mathbb{Z})$, its trace $\mathrm{tr}(F(\mathbf{b}))$, or its Weil-tempered indicator $\mathbf{1}[(\mathrm{tr}\, F(\mathbf{b}))^2 \le 4\cdot 2^k]$ to $k$-step parity words $\mathbf{b} \in \{0,1\}^k$, the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. Inductively, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ share initial parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') = C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') = C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ because $q$ is odd. By the inductive hypothesis, their remaining $k$-step parity words differ, so $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ and hence bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, $\pi = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ conjugates $k$-step parity words identically, locking every Drinfeld-shtuka / Eichler–Shimura / Lafforgue-excursion pushforward multiset identically. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1E for $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) using exact $q=2$ Weil-pure Eichler–Shimura Frobenius leg matrices $F_0 = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ ($\mathrm{tr}=2, \det=2$) and $F_1 = \begin{pmatrix} 1 & 2 \\ -1 & 0 \end{pmatrix}$ ($\mathrm{tr}=1, \det=2$). Since $F_0 + F_1 = \begin{pmatrix} 2 & 3 \\ -2 & 1 \end{pmatrix}$ has $\mathrm{tr} = 3, \det = 8$, the exact trace sum satisfies the linear recurrence $S_k = \sum_{\mathbf{b} \in \{0,1\}^k} \mathrm{tr}(F(\mathbf{b})) = 3 S_{k-1} - 8 S_{k-2}$ ($S_0 = 2, S_1 = 3$). Audit result: `25/25` bijections, `992/992` explicit conjugacy checks, `5/5` bit-identical multisets at every level (`0` errors):

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum \mathrm{tr}(F(\mathbf{b})) = S_k$ | Exact Weil-Tempered Count | Exact $\sum |\mathrm{tr}(F(\mathbf{b}))|$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `-45` | `2` | `45` |
| `4` | `16` | **5/5 EXACT** | `-79` | `16` | `81` |
| `5` | `32` | **5/5 EXACT** | `+123` | `32` | `179` |
| `6` | `64` | **5/5 EXACT** | `+1001` | `40` | `1001` |
| `7` | `128` | **5/5 EXACT** | `+2019` | `79` | `2129` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Eichler–Shimura / Lafforgue-Excursion Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p$ with $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$. Define the directed partial-Frobenius operator $\mathcal{F}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$, the self-adjoint Eichler–Shimura Hecke operator $\mathcal{T}_p^{\mathrm{ES}}(q, d) = (P_{g_0} + P_{g_0}^T) + 2(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$, and the composite 2-leg Lafforgue excursion operator $\mathcal{E}_p(q, d) = P_{g_0} P_{g_1^{(q,d)}} + 2 P_{g_1^{(q,d)}} P_{g_0}$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the dilation permutation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{O}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{O}_p(q, d)$ simultaneously for $\mathcal{O}_p \in \{\mathcal{F}_p, \mathcal{T}_p^{\mathrm{ES}}, \mathcal{E}_p\}$. Hence all power traces $\mathrm{tr}(\mathcal{O}_p^k) \bmod p^3$, Frobenius/Hecke spectra, and SCC counts are strictly identical across all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, decomposing $\mathbb{F}_p$ into $\ge 2$ strongly connected components ($\{0\}$ and cosets of $\langle 2^{-1}, 2^{-1}q \rangle \le \mathbb{F}_p^\times$).*

*Proof.* For all $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$ and $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$. Thus the orthogonal permutation matrix $P_{\tau_d}$ conjugates $P_{g_0} \mapsto P_{g_0}$ and $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$ (and their transposes and products), preserving every similarity and trace invariant of $\mathcal{F}_p$, $\mathcal{T}_p^{\mathrm{ES}}$, and $\mathcal{E}_p$. When $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ into its own SCC ($\ge 2$ SCCs), whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a nonzero translation generating $\mathbb{F}_p$ (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entrywise $\tau_d$-conjugacy for $d = -1$ and $d = +5$ across $\mathcal{F}_p$, $\mathcal{T}_p^{\mathrm{ES}}$, and $\mathcal{E}_p$: **`10 / 10`** primes (`0` errors);
- Exact equality **`3x+1 == 3x-1 == 3x+5`** on **`10 / 10`** primes across all `24` power traces $\bmod p^3$ ($k = 1 \dots 8$ for each of the `3` operators) and SCC count (`1`);
- Clean separation of `3x+1` against **`5x+1` (`10 / 10`)**, **`7x+1` (`10 / 10`)**, and **Abelian `3x+p` (`10 / 10`**, $\ge 2$ SCCs).

---

## 3. Instrument 2 (`inst2_bulk_shtuka.c`): Exact 512-Bit Bulk Drinfeld Shtuka & V. Lafforgue Excursion Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, record $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The sticky-memory control `SyncVM3(r)` ($r = 1/4$) keeps $v_{t+1} = v_t$ with probability $r$ and draws a fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

Define the three exact $q = 2$ Weil-pure Eichler–Shimura Frobenius matrices ($\det F(i) = 2$, $|a_2| \le 2\sqrt{2}$):
$$F(1) = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}, \qquad F(2) = \begin{pmatrix} 1 & 2 \\ -1 & 0 \end{pmatrix}, \qquad F(3) = \begin{pmatrix} 0 & -2 \\ 1 & 0 \end{pmatrix}.$$

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$ with coarsened class $c(v) = \min(v, 3) \in \{1, 2, 3\}$, define three Drinfeld-shtuka / Lafforgue-excursion observables:*
> 1. **`A1_EndDim` (2-Step Rank-2 Birkhoff–Grothendieck Shtuka Endomorphism Dimension):** $\frac{1}{W-1}\sum_{t=0}^{W-2} \dim \mathrm{End}_{\mathbb{P}^1}\bigl(\mathcal{O}(v_t) \oplus \mathcal{O}(v_{t+1})\bigr) = \frac{1}{W-1}\sum_{t=0}^{W-2}\bigl(3 + |v_t - v_{t+1}| + \mathbf{1}[v_t = v_{t+1}]\bigr)$.
> 2. **`A2_ExcTr2` (2-Step V. Lafforgue Pair-Excursion Frobenius Trace):** $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathrm{tr}\bigl(F(c(v_t)) F(c(v_{t+1}))\bigr)$.
> 3. **`A3_LaffNC3` (3-Step V. Lafforgue Non-Abelian Excursion Commutator):** $\frac{1}{W-2}\sum_{t=0}^{W-3} \bigl|\mathrm{tr}(F(c(v_t)) F(c(v_{t+1})) F(c(v_{t+2}))) - \mathrm{tr}(F(c(v_t)) F(c(v_{t+2})) F(c(v_{t+1})))\bigr|$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing up to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_EndDim}] = \frac{14 - 2r}{3}, \qquad \mathbb{E}[\mathrm{A2\_ExcTr2}] = \frac{5 - 33r}{16}, \qquad \mathbb{E}[\mathrm{A3\_LaffNC3}] = \frac{3(1 - r)^2}{16}.$$
> *At $r = 0$ (`Geom(1/2)`): $(14/3, 5/16, 3/16) = (4.666667, +0.312500, 0.187500)$. At $r = 1/4$ (`SyncVM3(0.25)`): $(9/2, -13/64, 27/256) = (4.500000, -0.203125, 0.105469)$.*

*Proof.*
1. For i.i.d. $X, Y \sim \mathrm{Geom}(1/2)$, $\mathbb{P}(X = Y) = \sum_{k \ge 1} 2^{-2k} = 1/3$ and $\mathbb{E}[|X - Y|] = 2\sum_{k \ge 1} 2^{-2k}\sum_{m \ge 1} m 2^{-m} = 4/3$, giving $\mathbb{E}_{\text{iid}}[\dim \mathrm{End}] = 3 + 4/3 + 1/3 = 14/3$. Under `SyncVM3(r)`, $v_{t+1} = v_t$ (yielding `4`) with probability $r$, so $4r + \frac{14}{3}(1-r) = \frac{14 - 2r}{3}$.
2. Direct matrix multiplication yields the symmetric trace table $M_{ij} = \mathrm{tr}(F(i)F(j))$: $M_{11} = 0, M_{22} = -3, M_{33} = -4, M_{12} = -2, M_{13} = +3, M_{23} = +4$. With class probabilities $(p_1, p_2, p_3) = (1/2, 1/4, 1/4)$, $\mathbb{E}_{\text{iid}}[M] = \frac{1}{16}(4(0) + 1(-3) + 1(-4) + 4(-2) + 4(3) + 2(4)) = \frac{5}{16}$ and $\mathbb{E}_{\text{diag}}[M] = \frac{1}{2}(0) + \frac{1}{4}(-3) + \frac{1}{4}(-4) = -\frac{28}{16}$, yielding $(1 - r)\frac{5}{16} + r\bigl(-\frac{28}{16}\bigr) = \frac{5 - 33r}{16}$.
3. By trace cyclicity, $\mathrm{tr}(F_i F_j F_k) - \mathrm{tr}(F_i F_k F_j) = 0$ whenever any two indices coincide. Direct evaluation gives $\mathrm{tr}(F(1)F(2)F(3)) = 6$ and $\mathrm{tr}(F(1)F(3)F(2)) = 5$, so $|\mathrm{tr}(F_i F_j F_k) - \mathrm{tr}(F_i F_k F_j)| = \mathbf{1}[\{i, j, k\} = \{1, 2, 3\}]$. Under `SyncVM3(r)`, three consecutive classes are pairwise distinct iff neither transition sticks (probability $(1 - r)^2$) and the three independent draws form one of the `6` permutations of `(1, 2, 3)` (probability $6 \cdot \frac{1}{2} \cdot \frac{1}{4} \cdot \frac{1}{4} = \frac{3}{16}$), giving $\frac{3(1-r)^2}{16}$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Complete Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, attaching $F_0 = F(1)$ and $F_1 = F(2)$, define three Eichler–Shimura / Drinfeld-shtuka carry observables:*
> 1. **`B1_ES00` (2-Step Supersingular Trace-Zero Locus):** $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[\mathrm{tr}(F_{c_t} F_{c_{t+1}}) = 0]$.
> 2. **`B2_ESWeil` (3-Step Eichler–Shimura Weil-Tempered Locus):** $\frac{1}{W-2}\sum_{t=0}^{W-3} \mathbf{1}\bigl[(\mathrm{tr}(F_{c_t} F_{c_{t+1}} F_{c_{t+2}}))^2 \le 4\cdot 2^3\bigr]$.
> 3. **`B3_ShtDegV` (8-Step Drinfeld Shtuka Zero-Leg Degree Variance):** Let $d_b = \sum_{j=0}^{7} c_{8b+j}$ ($b = 0 \dots 7$); measure $V_8 = \frac{1}{7}\sum_{b=0}^{7}(d_b - \bar{d})^2$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{250}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-250})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_ES00` $\equiv 0$** and **`B2_ESWeil` $\equiv 0$** identically (zero variance), and $\mathbb{E}[\mathrm{B3\_ShtDegV}] = \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.244414$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = 1 - 3\alpha_5 \approx 0.034216$, $\mathbb{E}[\mathrm{B3}] = \frac{16 - \{64\alpha_5\}}{56} \approx 0.274939$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 3\alpha_7 - 2 \approx 0.422065$, $\mathbb{E}[\mathrm{B3}] = \frac{15 + \{64\alpha_7\}}{56} \approx 0.279834$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 1, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \alpha_3^3 + (1 - \alpha_3)^3 \approx 0.271656$, $\mathbb{E}[\mathrm{B3}] = 8\alpha_3(1 - \alpha_3) \approx 1.942251$.

*Proof.* Direct evaluation gives $\mathrm{tr}(F_0^2) = 0$, $\mathrm{tr}(F_0 F_1) = \mathrm{tr}(F_1 F_0) = -2$, and $\mathrm{tr}(F_1^2) = -3$, so $\mathbf{1}[\mathrm{tr}(F_a F_b) = 0] = \mathbf{1}[a = b = 0]$. For length-$3$ words ($\det = 8$, Weil bound $\mathrm{tr}^2 \le 32$), direct matrix products give $\mathrm{tr}(F_0^3) = -4$ ($\mathrm{tr}^2 = 16 \le 32$), $\mathrm{tr}(F_1^3) = -5$ ($\mathrm{tr}^2 = 25 \le 32$), while every mixed triple satisfies $\mathrm{tr}(F_0^2 F_1) = \mathrm{tr}(F_0 F_1^2) = -6$ ($\mathrm{tr}^2 = 36 > 32$, hyperbolic). Hence $\mathbf{1}[\mathrm{tr}(F_a F_b F_c)^2 \le 32] = \mathbf{1}[abc \in \{000, 111\}]$. On mechanical Sturmian words of slope $\alpha$: $\alpha \in (1/2, 2/3)$ forbids `00` and `111`, forcing `B1` $\equiv 0$ and `B2` $\equiv 0$; $\alpha < 1/3$ yields `00` density $1 - 2\alpha$ and `000` density $1 - 3\alpha$; $\alpha > 2/3$ forbids `00` and gives `111` density $3\alpha - 2$. By Sturmian balance, the eight length-$8$ block sums take values in $\{m, m+1\}$ with total excess $K \in \{K_0, K_0 + 1\}$, $P(K = K_0 + 1) = \{64\alpha\}$, and $V_8(K) = K(8-K)/56$, yielding the stated closed forms for `B3_ShtDegV`. For $\mathbb{F}_2[t]$, $\deg((t+1)P+1) = \deg P + 1 \implies c_t \equiv 0 \implies (1, 1, 0)$. Since $|\log_2(1 + d/(qx_t))| < 2^{-250}$, both channels are asymptotically independent of $d$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_EndDim` | `A2_ExcTr2` | `A3_LaffNC3` | `B1_ES00` | `B2_ESWeil` | `B3_ShtDegV` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `4.65938` | `0.30795` | `0.18927` | **`0.00000`** | **`0.00000`** | `0.24378` | `0.58515` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `4.66032` | `0.30229` | `0.18634` | **`0.00000`** | **`0.00000`** | `0.24498` | `0.58480` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `4.66360` | `0.30307` | `0.18605` | **`0.00000`** | **`0.00000`** | `0.24458` | `0.58491` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `4.67278` | `0.31928` | `0.18939` | **`0.00000`** | **`0.00000`** | `0.24402` | `0.58508` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `4.66682` | `0.32305` | `0.18835` | **`0.00000`** | **`0.00000`** | `0.24423` | `0.58502` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `4.66511` | `0.31981` | `0.18595` | **`0.00000`** | **`0.00000`** | `0.24474` | `0.58487` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `4.66663` | `0.32290` | `0.18802` | `0.35607` | `0.03424` | `0.27482` | `0.32203` | `44,865` | `0` | `0` |
| `7x+1` | `4.66691` | `0.32131` | `0.18920` | `0.00000` | `0.42205` | `0.28021` | `0.80768` | `0` | `52,334` | `0` |
| `F2[t]` | `4.66640` | `0.32137` | `0.18784` | **`1.00000`** | **`1.00000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `4.50130` | `-0.20992` | `0.10570` | `0.60729` | `0.54265` | `2.35053` | `0.25209` | `76,519` | `6,141` | `2,000` |
| `Geom(1/2)` | `4.66600` | `0.30374` | `0.18895` | `0.25126` | `0.24833` | `1.97332` | `0.49833` | `31,659` | `15,213` | `2,000` |
| `IID-Carry(a3)` | `4.66779` | `0.32413` | `0.18603` | `0.17168` | `0.27052` | `1.92237` | `0.58498` | `21,632` | `24,826` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `+0.15` | `-0.51` | `-1.59` | `+0.00` | `+0.00` | `+1.43` | `1.59` |
| `3x+5` | `+0.67` | `-0.44` | `-1.73` | `+0.00` | `+0.00` | `+0.96` | `1.73` |
| `3x-5` | `+2.07` | `+1.03` | `+0.06` | `+0.00` | `+0.00` | `+0.29` | `2.07` |
| `3x+7` | `+1.16` | `+1.36` | `-0.49` | `+0.00` | `+0.00` | `+0.54` | `1.36` |
| `3x+11` | `+0.89` | `+1.06` | `-1.79` | `+0.00` | `+0.00` | `+1.15` | `1.79` |
| `5x+1` | `+1.12` | `+1.34` | `-0.67` | **`+2024.45`** | **`+289.00`** | **`+49.51`** | `2024.45` |
| `7x+1` | `+1.18` | `+1.19` | `-0.04` | `+0.00` | **`+3136.75`** | **`+58.39`** | `3136.75` |
| `F2[t]` | `+1.09` | `+1.20` | `-0.77` | **`+\infty`** | **`+\infty`** | **`-409.00`** | `> 409` |
| `SyncVM3(0.25)` | **`-25.97`** | **`-46.52`** | **`-50.42`** | **`+284.58`** | **`+240.89`** | **`+71.16`** | `284.58` |
| `Geom(1/2)` | `+1.05` | `-0.38` | `-0.17` | **`+158.01`** | **`+154.85`** | **`+76.79`** | `158.01` |
| `IID-Carry(a3)` | `+1.31` | `+1.45` | `-1.75` | **`+129.95`** | **`+161.43`** | **`+77.64`** | `161.43` |

**Bulk Diagnosis (`[R]`, `[C]`):** Complete **bulk $d$-blindness** is certified across all six `3x±d` maps ($\max |t_A| = 2.07$, $\max |t_B| = 1.43$; `0` 1024-bit overflows across `1,536,000` steps; `0 / 756,000` `00`-factors, `0 / 744,000` `111`-factors, and `0 / 12,000` Sturmian balance violations across all `3x±d` windows), while Channel A cleanly isolates sticky valuation memory in `SyncVM3(0.25)` at **`25.97σ–50.42σ`** and Channel B separates `3x+1` from all six non-`3x±d` controls—including rate-matched `IID-Carry(a3)` at **`+129.95σ` (`B1`), `+161.43σ` (`B2`), and `+77.64σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_shtuka.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \le (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is uniform across all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so Robert Floyd's $O(L)$ stars-and-bars algorithm samples the exact conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Shtuka / Excursion Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\bar{v} = S/L$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant), $b_i = \mathbf{1}[v_i \le \theta] \in \{0, 1\}$, and 3-class coarsening $c_i = 1$ ($v_i \le \theta$), $2$ ($v_i = \theta + 1$), $3$ ($v_i \ge \theta + 2$):

1. **`O1_EndDim`**: Cyclic 2-step rank-2 Birkhoff–Grothendieck shtuka endomorphism dimension $\frac{1}{L}\sum_{i=0}^{L-1}\dim \mathrm{End}_{\mathbb{P}^1}(\mathcal{O}(v_i) \oplus \mathcal{O}(v_{i+1}))$.
2. **`O2_ExcTr2`**: Cyclic 2-step V. Lafforgue pair-excursion Frobenius trace $\frac{1}{L}\sum_{i=0}^{L-1}\mathrm{tr}(F(c_i) F(c_{i+1}))$.
3. **`O3_LaffNC3`**: Cyclic 3-step V. Lafforgue non-abelian excursion commutator $\frac{1}{L}\sum_{i=0}^{L-1}|\mathrm{tr}(F(c_i)F(c_{i+1})F(c_{i+2})) - \mathrm{tr}(F(c_i)F(c_{i+2})F(c_{i+1}))|$.
4. **`O4_ESWeil`**: Cyclic 3-step Eichler–Shimura Weil-tempered Frobenius locus $\frac{1}{L}\sum_{i=0}^{L-1}\mathbf{1}[(\mathrm{tr}(F_{b_i} F_{b_{i+1}} F_{b_{i+2}}))^2 \le 4\cdot 2^3]$.
5. **`O5_ShtMon`**: Global full-cycle 256-bit Drinfeld shtuka Frobenius monodromy $2$-adic Newton slope $\frac{\min(v_2(\mathrm{tr}\,M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1}\Phi(v_i) \bmod 2^{256}$ where $\Phi(v) = \begin{pmatrix} 1 & 2^v \\ -1 & 0 \end{pmatrix}$ ($v \le \theta$) and $\Phi(v) = \begin{pmatrix} 1 & 1 \\ 1 - 2^v & 1 \end{pmatrix}$ ($v > \theta$) (exact $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly cyclic-shift-invariant by exact trace cyclicity $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_PartFrob`**: Global cyclic Partial-Frobenius $F_1 / F_2$ alternating-leg coupling asymmetry $\frac{\Delta_2 - \Delta_1}{\bar{v}}$ where $\Delta_k = \frac{1}{L}\sum_{i=0}^{L-1}|v_i - v_{i+k}|$.
7. **`O7_Rk4End`**: Cyclic 4-step rank-4 Drinfeld shtuka Birkhoff–Grothendieck endomorphism dimension $\frac{1}{L}\sum_{i=0}^{L-1}\sum_{a=0}^3\sum_{b=0}^3 \max(v_{i+a} - v_{i+b} + 1, 0)$.
8. **`O8_HNPoly`**: Global cyclic Harder–Narasimhan degree-polygon excursion height $\frac{1}{\sqrt{L}}(\max_k D_k - \min_k D_k)$ for $D_k = \sum_{j=0}^{k-1}(v_j - \bar{v})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max_delta = 5.33e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8` PASS** with strong arrangement sensitivity across both All `413` cycles (`|Z_sorted| in [19.12, 66.13]`) and pooled `3x±d ALL StratB` (`|Z_sorted| in [6.14, 35.49]`):
  `O1_EndDim = -45.60`, `O2_ExcTr2 = -24.63`, `O3_LaffNC3 = -19.12`, `O4_ESWeil = +66.13`, `O5_ShtMon = -20.59`, `O6_PartFrob = +23.29`, `O7_Rk4End = -60.26`, `O8_HNPoly = +50.95`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `M = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_EndDim` | `O2_ExcTr2` | `O3_LaffNC3` | `O4_ESWeil` | `O5_ShtMon` | `O6_PartFrob` | `O7_Rk4End` | `O8_HNPoly` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `-0.58` | `-0.77` | `+0.06` | `+0.74` | `-0.04` | `+0.36` | `-0.37` | `+1.82` |
| `3x+d StratB` (`41`) | `+1.23` | `-0.45` | `-0.62` | `-0.42` | `-0.42` | `+0.17` | `+1.98` | `-1.17` |
| `3x-d StratB` (`79`) | `+0.02` | `-1.37` | `+0.31` | `-0.81` | `-0.53` | `-0.94` | `-0.01` | `-0.18` |
| `5x+d StratA` (`34`) | `-0.26` | `+0.65` | `-0.76` | `-0.58` | `+0.46` | `-0.44` | `-1.01` | `+0.37` |
| `5x+d StratB` (`74`) | `-0.46` | `+0.76` | `-0.69` | `+1.07` | `+0.34` | `-0.34` | `-0.80` | `+1.31` |
| `5x-d StratA` (`10`) | `+0.45` | `-0.97` | `-1.12` | `-1.20` | `+0.47` | `-0.97` | `+0.22` | `-0.66` |
| `5x-d StratB` (`21`) | `-1.79` | `+1.16` | `-0.64` | `+2.12` | `+0.81` | `+0.02` | `-2.70` | `+2.73` |
| `7x+d StratA` (`10`) | `+0.45` | `-0.84` | `-1.35` | `-0.41` | `+0.26` | `-1.35` | `+0.20` | `+0.40` |
| `7x+d StratB` (`6`) | `-1.76` | `-0.69` | `-1.43` | `+2.22` | `-1.59` | `+0.46` | `-1.90` | `+2.13` |
| `7x-d StratA` (`4`) | `-1.57` | `-1.41` | `-1.61` | `+1.21` | `-1.00` | `+2.07` | `-0.73` | `+0.98` |
| `7x-d StratB` (`42`) | `-0.07` | `-0.77` | `-1.22` | `+0.32` | `-0.28` | `+0.96` | `-1.07` | `+0.56` |
| **`3x±d ALL StratB` (`120`)** | **`+0.75`** | **`-1.37`** | **`-0.12`** | **`-0.90`** | **`-0.67`** | **`-0.66`** | **`+1.18`** | **`-0.83`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_EndDim` | `O2_ExcTr2` | `O3_LaffNC3` | `O4_ESWeil` | `O5_ShtMon` | `O6_PartFrob` | `O7_Rk4End` | `O8_HNPoly` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.05` | `+0.24` | `+0.78` | `+0.53` | `+0.11` | `+0.52` | `+0.35` | `+2.17` |
| `3x+d StratB` (`41`) | `+1.43` | `-0.54` | `-1.06` | `+0.09` | `-0.80` | `+0.09` | `+1.45` | `+0.30` |
| `3x-d StratB` (`79`) | `-0.19` | `-0.97` | `-0.06` | `-0.58` | `-0.15` | `-0.63` | `-0.13` | `-0.10` |
| `5x+d StratA` (`34`) | `+1.63` | `+0.50` | `-0.90` | `+0.04` | `-0.95` | `-0.13` | `+1.76` | `+1.82` |
| `5x+d StratB` (`74`) | `-1.05` | `-0.23` | `+0.28` | `-0.05` | `+1.55` | `-0.78` | `-1.28` | `-0.21` |
| `5x-d StratA` (`10`) | `+1.69` | `+0.06` | `+0.16` | `-0.34` | `-0.86` | `-1.35` | `+1.47` | `+0.49` |
| `5x-d StratB` (`21`) | `-0.93` | `-0.25` | `-0.22` | `+1.60` | `+0.66` | `-0.26` | `-1.07` | `+1.49` |
| `7x+d StratA` (`10`) | `+0.49` | `-0.99` | `-0.29` | `-0.97` | `+0.95` | `-1.25` | `+0.20` | `+0.07` |
| `7x+d StratB` (`6`) | `-1.07` | `-0.89` | `-0.28` | `+1.56` | `-0.49` | `+0.42` | `-0.75` | `+0.50` |
| `7x-d StratA` (`4`) | `-0.79` | `-0.69` | `-1.45` | `+1.09` | `-0.83` | `+2.16` | `+0.05` | `+0.49` |
| `7x-d StratB` (`42`) | `-1.75` | `-0.04` | `-1.24` | `+0.25` | `+0.27` | `+0.93` | `-1.97` | `-0.96` |
| **`3x±d ALL StratB` (`120`)** | **`+0.69`** | **`-1.10`** | **`-0.68`** | **`-0.42`** | **`-0.59`** | **`-0.46`** | **`+0.75`** | **`+0.10`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `2.73` (`5x-d StratB` / `O8_HNPoly`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.17` (`3x+d StratA` / `O8_HNPoly`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`2.73`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.37`** (`O2_ExcTr2`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`1.10`** (`O2_ExcTr2`) |

---

## 5. Structural Synthesis & Elimination Verdict (`C496`, Elimination Filter Test `539`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Drinfeld shtukas, function-field Global Langlands invariants, Eichler–Shimura congruence operators, partial Frobenii, V. Lafforgue excursion / pseudo-character identities, and Langlands–Rapoport isogeny-class mass formulas collapse completely into the three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ renders every finite-level Drinfeld-shtuka Frobenius excursion trace sum, Weil-tempered word count, and $|\mathrm{tr}|$-sum strictly identical across all odd $(q, d)$ (`25/25` bijections, `992/992` conjugacy checks).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact similarity of the directed partial-Frobenius operator $\mathcal{F}_p$, the self-adjoint Eichler–Shimura Hecke operator $\mathcal{T}_p^{\mathrm{ES}}$, and the composite 2-leg Lafforgue excursion operator $\mathcal{E}_p$ across all $d \not\equiv 0 \pmod p$ (`10/10` primes `3x+1 == 3x-1 == 3x+5`, cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses to universal $\mathrm{Geom}(1/2)$ laws `(14/3, 5/16, 3/16)` (separating `SyncVM3(0.25)` at `25.97σ–50.42σ`), while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 0`, `B3 = 0.244414`; $\max |t_A| = 2.07$, $\max |t_B| = 1.43$; crushing rate-matched `IID-Carry(a3)` at `77.64σ–161.43σ`).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas (`M = 1,000` null draws per cycle), `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `19.12σ–66.13σ`) Drinfeld-Shtuka / Eichler–Shimura / Partial-Frobenius / Lafforgue-Excursion observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z| = 2.73$ under $\mathcal{P}(\mathbf{v})$, `2.17` under $\mathcal{G}(L, S)$), with pooled `3x±d ALL StratB` (`120` cycles) strictly inside white noise ($\max |Z|_{\mathcal{P}} = 1.37$, $\max |Z|_{\mathcal{G}} = 1.10$).
3. **Epistemic Boundary (`[H]`):** Function-field Global Langlands (Drinfeld shtukas, Eichler–Shimura, partial Frobenii, and V. Lafforgue excursion operators) lives over curves $X/\mathbb{F}_q$ where an algebraic Frobenius endomorphism splits global automorphic cohomology cleanly across disjoint finite places, whereas the integer Collatz cycle obstruction lives in the archimedean–$2$-adic Diophantine coupling $2^S - 3^L \mid C(\mathbf{v})$ over $\mathrm{Spec}\,\mathbb{Z}$ with no characteristic-$p$ Frobenius leg structure. No structural signal escapes the algebraic–arithmetic–carry firewall, and `0` Lean LOC were spent.
