# Wave 208B — HISTORIC 500 CONTINENTS MILESTONE: Continent 499 (Harish-Chandra $(\mathfrak{g}, K)$-Modules, Real Reductive Representations, Knapp–Stein Intertwining Operators, Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ & Plancherel Formula, Test 544) & Continent 500 (Stark Conjectures, Brumer–Stark Units, Equivariant Tamagawa Number Conjecture [ETNC], Rubin–Stark Elements & Gross–Zagier Formula, Test 545)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #225 — HISTORIC 500 CONTINENTS MILESTONE: Two `[0-HIT]` Virgin Continents C499 & C500, Elimination Filter Tests 544–545)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C499` (`4.35 s`, `0` errors, `0` overflows) + `C500` (`3.83 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 499 (`Test 544`): Harish-Chandra $(\mathfrak{g}, K)$-Modules, Real Reductive Lie Group Representations, Knapp–Stein Intertwining Operators, Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ & Plancherel Formula

# Wave 208B-A (`C499`, Elimination Filter Test `544`): Harish-Chandra $(\mathfrak{g}, K)$-Modules, Real Reductive Lie Group Representations, Discrete Series, Knapp–Stein Intertwining Operators, Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ & Harish-Chandra Plancherel Formula Applied to the Collatz Map

> **Verdict:** **`[R]` Eliminated (Clean Structural & Empirical Null across Local, Bulk, and `3x±d` Cycle Regimes; Elementary Mod-3 Congruence Artifact on `7x-d StratB` Proved & Exactly Resolved to `max |Z| = 0.00`)**  
> **Domain (`[0-HIT]` Virgin Continent):** Harish-Chandra $(\mathfrak{g}, K)$-modules for $\mathrm{SL}_2(\mathbb{R})$, $\mathrm{SL}_2(\mathbb{C})$, $\mathrm{SU}(2, 1)$, and $\mathrm{Sp}_4(\mathbb{R})$; Casimir operator $\Omega = \frac{1}{4}(\lambda^2 - 1)$; discrete series $D_k^\pm$ ($k \ge 2$) $K$-type ladders and limits of discrete series $D_1^\pm$; Bargmann classification and complementary series $|\lambda| < 1$; Knapp–Stein intertwining operators $A(w, \lambda)$ and functional equation $A(w, -\lambda) A(w, \lambda) = \gamma(\lambda, \varepsilon) I$; Harish-Chandra $c$-function and Plancherel measure $\mu(\nu, \varepsilon) = \frac{\nu}{2}\tanh(\frac{\pi\nu}{2})$ vs $\frac{\nu}{2}\coth(\frac{\pi\nu}{2})$, spherical heat-kernel Plancherel inversion on $\mathbb{H}^2$, formal degrees $d(D_k^\pm) = \frac{k-1}{2}$, and Harish-Chandra character identities; Harish-Chandra Rank Criterion $\operatorname{rk}(G) = \operatorname{rk}(K)$ across `20` real reductive Lie groups; and Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ cohomological induction & Blattner $K$-type multiplicity formulas.  
> **Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy).  
> **Replay Audit:** `4.50 s` end-to-end compile + run (`0` errors, `0` compiler warnings, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.  
> **Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation (not claimed as a Collatz obstruction).

---

## Executive Summary

We test whether the harmonic analysis and representation theory of real reductive Lie groups — specifically **Harish-Chandra $(\mathfrak{g}, K)$-modules, discrete series $D_k^\pm$, Knapp–Stein intertwining operators $A(w, \lambda)$, the Harish-Chandra Plancherel formula and character theory, the Harish-Chandra rank criterion $\operatorname{rk}(G) = \operatorname{rk}(K)$, and Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ / Blattner multiplicity theory** — produces any structural invariant separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or distinguishing real primitive integer cycles (`413` cycles across `3x±d`, `5x±d`, `7x±d`) from both the permutation null $\mathcal{P}(\mathbf{v})$ and the geometric composition null $\mathcal{G}(L, S)$.

Across three standalone strict-C11 instruments (`inst1_harish_chandra.c`, `inst2_bulk_harish_chandra.c`, `inst3_cycle_harish_chandra.c`) replayed via `replay.sh` under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total compile + run time **`4.50 s`**, **`0` errors**, **`0` overflows**):

1. **Exact Harish-Chandra $(\mathfrak{g}, K)$-Module, Knapp–Stein, Plancherel & Vogan–Zuckerman Engine + Local Rigidity (`inst1_harish_chandra.c`):**
   - `[C]` **$\mathrm{SL}_2(\mathbb{R})$ $(\mathfrak{g}, K)$-Module Lie Action, Casimir & Reducibility:** Across `14` parameterizations (unitary principal series $\lambda = i\nu$, limit of discrete series $(\lambda=0, \varepsilon=1)$, complementary series $\lambda \in (0, 1)$, integral reducible $\lambda = k - 1$, and dual reducible $\lambda = -(k - 1)$), verified exact commutators $[H', E_\pm] = \pm 2 E_\pm$, $[E_+, E_-] = H'$ (`max err = 3.55e-15`), exact Casimir $\Omega = \frac{1}{4}(H')^2 + \frac{1}{2}(E_+ E_- + E_- E_+) = \frac{1}{4}(\lambda^2 - 1)I$ (`max err = 3.33e-15`), exact subquotient decompositions $\mathcal{P}(k-1, \varepsilon) \to F_{k-1} \oplus D_k^+ \oplus D_k^-$ (`7/7` for $k = 2\dots 8$), and limit-of-discrete-series splitting $\mathcal{P}(0, 1) = D_1^+ \oplus D_1^-$.
   - `[C]` **Knapp–Stein Intertwining Operator $A(w, \lambda)$ & Bargmann Classification:** Verified exact intertwining $A(\lambda) E_\pm(\lambda) = E_\pm(-\lambda) A(\lambda)$ (`max err = 2.70e-15`), exact functional equation $A_{\mathrm{KS}}(w, -\lambda) A_{\mathrm{KS}}(w, \lambda) = \gamma(\lambda, \varepsilon) I$ (`max err = 1.49e-15`), exact Harish-Chandra $c$-function Plancherel relation $\pi / |c_{\mathrm{HC}}(i\nu, \varepsilon)|^2 = \mu(\nu, \varepsilon)$ (`max rel err = 7.28e-15`), strict complementary-series positivity on $|\lambda| < 1$ ($\varepsilon = 0$, `6/6`), indefiniteness for $|\lambda| > 1$ (`4/4`), kernel $\ker A(w, 1) = D_2^+ \oplus D_2^-$, and non-existence of odd-parity ($\varepsilon = 1$) complementary series.
   - `[C]` **Harish-Chandra Plancherel Inversion, Formal Degrees & Characters:** Verified exact spherical heat-kernel Plancherel inversion on $\mathbb{H}^2 = \mathrm{SL}_2(\mathbb{R})/\mathrm{SO}(2)$ across `12` $(t, r)$ pairs (`max rel err = 4.04e-15`), exact discrete-series formal degrees $d(D_k^\pm) = \frac{k-1}{2}$ via direct $L^2(\mathrm{SL}_2(\mathbb{R}))$ Haar quadrature for $k = 2\dots 9$ (`8/8`, `max rel err = 3.84e-14`), and exact Harish-Chandra character identities $\Theta_{F_{k-1}} + \Theta_{D_k^+} + \Theta_{D_k^-} = \Theta_{\mathcal{P}(k-1)}$ on both elliptic $T = \mathrm{SO}(2)$ and split $A$ Cartan subgroups (`63` evaluations, `max err = 3.11e-15`).
   - `[C]` **Harish-Chandra Rank Criterion $\operatorname{rk}(G) = \operatorname{rk}(K)$:** Verified across `20/20` real reductive Lie groups (`13` discrete-series-admitting groups with exact chamber count $|W_{\mathbb{C}}|/|W_K|$, `7` discrete-series-free groups including $\mathrm{SL}_n(\mathbb{R})$ for $n \ge 3$, $\mathrm{SL}_2(\mathbb{C})$, $\mathrm{SL}_3(\mathbb{C})$, $\mathrm{SO}_0(3,1)$, $\mathrm{SO}_0(3,3)$) plus `6/6` low-rank Lie isogenies.
   - `[C]` **Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ & Blattner Multiplicity Formula:** Verified on $\mathrm{SU}(2, 1)$ (holomorphic discrete series vs exact Pieri rule across `1,185` $K$-types, generic discrete series across `1,872` $K$-types, and non-tempered cohomological module $A_{\mathfrak{q}}(0)$ across `143` $K$-types) and $\mathrm{Sp}_4(\mathbb{R})$ (holomorphic discrete series Blattner multiplicities vs independent direct $\mathrm{U}(2)$ Hua–Kostant–Schmid tensor decomposition across `785` $K$-types up to multiplicity `2`) with `0` errors.
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word Harish-Chandra Conjugacy):** Proved and exhaustively verified **`25 / 25`** bijections and **`992 / 992`** exact state-level Harish-Chandra discrete-series formal-degree, Casimir, and Knapp–Stein conjugacy checks across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3\dots 7$ (`0` errors).
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier $(\mathfrak{g}, K)$-Module Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact $d$-invariance `3x+1 == 3x-1 == 3x+5` (`iso_errs = 0`, `max err = 4.88e-15`, exact modular traces $\bmod p^3$), exact `10/10` separation from `5x+1` and `7x+1`, and exact `10/10` Abelian collapse (`||[A0, A1]||_F = 0`, spectral gap `<= 3.6e-15`, `>= 2` SCCs) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Harish-Chandra Dynamics (`inst2_bulk_harish_chandra.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**, **`0` errors**):
     - All six `3x±d` ensembles obey exact $\alpha_3$-Sturmian carry rigidity (`#(00) = 0`, `#(111) = 0`, `BalV = 0`).
     - Channel A (`A1_KS_Intertw`, `A2_Planch_Den`, `A3_DS_L2Pair`) matches exact closed-form `Geom(1/2)` laws (`0.51324`, `0.26051`, `0.25000`) on `3x+1` ($Z = +0.58, -1.65, -1.37$) while cleanly detecting the phase-modulated positive control `SyncVM3(0.25)` at **$t = -17.14, +12.30, -11.75$** (matching exact `SyncVM3` analytical laws `0.48705`, `0.26571`, `0.22310` at $Z = -0.78, +0.36, -0.49$).
     - Channel B (`B1_HC_Rank`, `B2_VZ_Cohom`, `B3_Casimir_Gap`) verifies exact closed-form Sturmian laws ($\mathbb{E}_{3x\pm d}[B_1] = 2 - 3\alpha_3 = 0.24511$, $B_2 \equiv 0.00000$ exact lock, $\mathbb{E}_{3x\pm d}[B_3] = 6 - 8\alpha_3 = 1.32030$; $Z = +0.15$, exact lock, $+1.07$), exact $\mathbb{F}_2[t]$ phase lock $(0, 1, 0)$, and decisive separation of `3x+1` from rate-matched `IID-Carry(alpha_3)` at **$t = +178.39$ (`B1`), $+233.14$ (`B2`), $-257.78$ (`B3`)**.
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t|$ is **`1.75`** (Channel A) and **`2.22`** (Channel B).

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_harish_chandra.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 5.33e-15`); **`8 / 8`** observables massively sensitive on the sorted-multiset positive control (`|Z|` from **`32.95` to `81.23`** across the atlas, and **`15.19` to `40.20`** on pooled `3x±d ALL StratB`).
   - `[R][P]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - **Target `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA` (`10` strata = `160` cells):** **`0 / 160` hits** at both `|Z| >= 4.026` and `|Z| >= 3.574`. Disjoint `3x±d StratB` has max $|Z| = \mathbf{1.48}$ ($\mathcal{P}$) and $\mathbf{1.14}$ ($\mathcal{G}$).
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.09}$ ($\mathcal{P}$) and $\mathbf{0.82}$ ($\mathcal{G}$).
     - **Raw `7x-d StratB` (`42` cycles) Exceedances (`2 / 176` at both `|Z| >= 4.026` and `|Z| >= 3.574`):** `O4_Planch_Den` ($Z_{\mathcal{P}} = -4.11$) and `O6_VZ_Blattner` ($Z_{\mathcal{G}} = -5.01$).
     - **Complete Proof & Exact Resolution (`[P3b]`, Self-Audit 3):** Exactly `35 / 42` cycles in `7x-d StratB` have $L = 5, S = 14$ with $3 \mid (7^5 - 2^{14})/|d|$ ($423 = 9 \cdot 47$, $d \in \{-3, -47, -141\}$). Reducing the Böhm–Sontacchi cycle sum mod $3$ forces `35 / 35` (`100%`) of these cycles into the unique parity pattern `OOEEE` (versus `0 / 2` for the $d = -9$ control). Moreover, across $d \in \{-3, -47, -141\}$, these `35` real primitive cycles form an **exact bijection** with all `35` mod-3 admissible necklaces of $(L=5, S=14)$ partitioned by $\gcd(423, C(\mathbf{v}))$. Consequently, conditioning $\mathcal{P}(\mathbf{v})$ on elementary mod-3 admissibility collapses **every** cyclic-invariant observable identically to **`max |Z| = 0.00`** (`O1..O8 = 0.00`). Because $3 \nmid (3^L - 2^S)$ for all $L, S \ge 1$, no analogous lock can exist for `3x±d`.

**Conclusion `[R]`:** Harish-Chandra $(\mathfrak{g}, K)$-modules, discrete series, Knapp–Stein intertwining operators, the Harish-Chandra Plancherel formula, the rank criterion $\operatorname{rk}(G) = \operatorname{rk}(K)$, and Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ / Blattner multiplicity theory collapse completely into the algebraic–arithmetic–carry firewall and yield zero obstruction separating `3x+1` from cycle-bearing siblings or primitive `3x±d` cycles from randomized nulls.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Harish-Chandra $(\mathfrak{g}, K)$-Module Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ given by $Q_{q,d}^{(k)}(n) = (U_{q,d}^0(n)\bmod 2, \dots, U_{q,d}^{k-1}(n)\bmod 2)$ is a bijection, and the truncated $2$-adic valuation multiset $\{\min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times\}$ equals the canonical ruler multiset $\{\min(k, v_2(2j)) : 1 \le j \le 2^k\}$. Hence for any odd pairs $(q, d)$ and $(q', d')$, the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ exactly intertwines every $k$-step Harish-Chandra discrete-series formal degree $d(D_m^+)$, Casimir eigenvalue $\Omega = \frac{1}{4}(m^2 - 1)$, and Knapp–Stein complementary-series scalar $c_{2m}(\frac{1}{2}, 0)$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`.

**Proof `[P]`:** Induct on $k \ge 1$. For $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$ is bijective. Assuming $Q_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, set $n' = n + 2^{k-1} \pmod{2^k}$. Inducting on $0 \le j \le k-1$ gives $U_{q,d}^j(n') - U_{q,d}^j(n) \equiv q^{m_j} 2^{k-1-j} \pmod{2^{k-j}}$, where $m_j$ counts odd steps prior to $j$. Because $q$ is odd, $q^{m_{k-1}} \equiv 1 \pmod 2$, so $n$ and $n'$ share their first $k-1$ parity bits and differ on bit $k-1$. Thus $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. Moreover, $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$, fixing the truncated $2$-adic ruler multiset. Because $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, any Harish-Chandra functional $\mathcal{F}(Q_{q,d}^{(k)}(n))$ pulls back identically along $\Psi$. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier $(\mathfrak{g}, K)$-Module / Knapp–Stein Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p \ge 11$ be prime, $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^\to(q, d)$ be the directed $2$-regular Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1}x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx+d)$ with permutation matrices $A_0, A_1 \in \mathrm{GL}_p(\mathbb{R})$. Define the weighted modular operator $S_p(q, d) = (p+1)A_0 + (p-1)A_1$, the Hermitian Casimir-Schreier operator $H_p(q, d) = A_0 + A_1 + A_0^T + A_1^T + \frac{1}{2}(A_0^2 A_1 + (A_0^2 A_1)^T)$ with ordered eigenvalues $\lambda_1 \ge \dots \ge \lambda_p$, and the Plancherel-weighted spectral trace $\operatorname{Tr}_{\mathrm{Planch}}(H_p) = \sum_{j=1}^p \frac{\lambda_j}{2}\tanh(\frac{\pi\lambda_j}{2})$.
1. **Exact $d$-Invariance ($p \nmid d$):** For every $d \in \mathbb{F}_p^\times$, $\phi_d(x) = dx \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^\to(q, 1) \xrightarrow{\sim} \Gamma_p^\to(q, d)$, so $\mathrm{Spec}(H_p)$, $\operatorname{Tr}_{\mathrm{Planch}}(H_p)$, $\|[A_0, A_1]\|_F$, and all modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$ coincide identically across `3x+1 == 3x-1 == 3x+5`.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d, p \nmid q$):** $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Abelian Collapse ($p \mid d$):** For `3x+p` ($d \equiv 0 \pmod p$), $\sigma_0$ and $\sigma_1^{(3,0)}$ commute on $\mathbb{F}_p$, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ decouples as an isolated fixed SCC ($\ge 2$ SCCs), and the spectral gap $\lambda_1 - \lambda_2$ vanishes identically.

**Proof `[P]`:**
1. For $d \in \mathbb{F}_p^\times$, $\phi_d(\sigma_0(x)) = d(2^{-1}x) = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = 2^{-1}(q(dx) + d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus the permutation matrix $P_{\phi_d}$ conjugates $(A_0, A_1^{(q,1)})$ onto $(A_0, A_1^{(q,d)})$, preserving $S_p$, $H_p$, their spectra, and all traces.
2. $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx+d) - 4^{-1}(qx+2d) = -4^{-1}d \not\equiv 0 \pmod p$, so each column of $A_0 A_1 - A_1 A_0$ contains one $+1$ and one $-1$ in disjoint rows, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. When $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1}x$ and $\sigma_1(x) = (q\cdot 2^{-1})x$ commute and fix $0$, yielding $[A_0, A_1] = 0$, at least $2$ SCCs ($\{0\}$ and $\mathbb{F}_p^\times$), and $e_0$ as a second eigenvector at maximal eigenvalue $\lambda = 5$ independent of $\mathbf{1}$, forcing $\lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` (High-Altitude 512-Bit Bulk Closed-Form Harish-Chandra Laws, $\alpha_3$-Sturmian Rigidity & $d$-Blindness)
**Statement `[P]`:** Let $x_0$ be a Benford-stationary odd integer at initial altitude $2^B$ ($B = 320$) with $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0,1)$ and Haar-uniform lower bits, evolving for $W = 64$ steps with $x_{\min} \ge 2^{B_{\min}}$, valuations $v_t = v_2(qx_t+d)$, $b_t = \mathbf{1}[v_t = 1]$, and MSB carries $c_t = \lfloor \log_2(qx_t+d)\rfloor - \lfloor\log_2 x_t\rfloor - \lfloor\log_2 q\rfloor \in \{0,1\}$. Let $\alpha_q = \log_2 q - \lfloor \log_2 q\rfloor$, $\delta_1 = \frac{1}{32}\cos(2\pi\alpha_3) \approx -0.02689812$, $c_{2m}(\frac{1}{2}, 0) = \prod_{j=0}^{m-1}\frac{4j+1}{4j+3}$, $\mu(\frac{1}{2}, 0) = \frac{1}{4}\tanh(\frac{\pi}{4})$, and $\mu(\frac{1}{2}, 1) = \frac{1}{4}\coth(\frac{\pi}{4})$.
1. **Channel A Valuation Laws:** For any adjacent-pair kernel $f(v_t, v_{t+1})$, $\mathbb{E}_{\mathrm{SyncVM3}(0.25)}[f] = \mathbb{E}_{\mathrm{Geom}(1/2)}[f] + \delta_1\big(f(1,1) - \mathbb{E}[f(1,1+G)] - \mathbb{E}[f(1+G,1)] + \mathbb{E}[f(1+G_1, 1+G_2)]\big)$ with $G, G_1, G_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$. Specifically:
   - **`A1_KS_Intertw`** ($f = c_{2|v_t - v_{t+1}|}(\frac{1}{2}, 0)$): $\mathbb{E}_{\mathrm{Geom}}[A_1] = \frac{1}{3} + \frac{2}{3}\sum_{k=1}^\infty 2^{-k} c_{2k}(\frac{1}{2}, 0) \approx 0.51324$; $\mathbb{E}_{\mathrm{Sync}}[A_1] = \mathbb{E}_{\mathrm{Geom}}[A_1] + 2\delta_1(1 - \mathbb{E}_{\mathrm{Geom}}[A_1]) \approx 0.48705$.
   - **`A2_Planch_Den`** ($f = \mu(\frac{1}{2}, (v_t + v_{t+1}) \bmod 2)$): $\mathbb{E}_{\mathrm{Geom}}[A_2] = \frac{5}{9}\mu(\frac{1}{2}, 0) + \frac{4}{9}\mu(\frac{1}{2}, 1) \approx 0.26051$; $\mathbb{E}_{\mathrm{Sync}}[A_2] = \mathbb{E}_{\mathrm{Geom}}[A_2] - \frac{8}{9}\delta_1\big(\mu(\frac{1}{2}, 1) - \mu(\frac{1}{2}, 0)\big) \approx 0.26571$.
   - **`A3_DS_L2Pair`** ($f = \mathbf{1}[d(D_{v_t}^+) > 0 \land d(D_{v_{t+1}}^+) > 0] = (1 - b_t)(1 - b_{t+1})$): $\mathbb{E}_{\mathrm{Geom}}[A_3] = \frac{1}{4} = 0.25000$; $\mathbb{E}_{\mathrm{Sync}}[A_3] = \frac{1}{4} + \delta_1 = \frac{1}{4} + \frac{1}{32}\cos(2\pi\alpha_3) \approx 0.22310$.
2. **Channel B Sturmian Carry Laws:** Outside an initial phase set of measure $O(W^2 |d| 2^{-B_{\min}}) \ll 10^{-50}$, $(c_0, \dots, c_{W-1})$ equals the exact $\alpha_q$-Sturmian rotation word $c_t = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$. For `3x±d` ($\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$), `00` and `111` are strictly forbidden and every subword satisfies Sturmian balance, yielding exact closed forms:
   - **`B1_HC_Rank`** ($\mathrm{HasDS}(\mathrm{SO}_0(1+s, 3-s)) = (c_t+c_{t+1}+c_{t+2})\bmod 2$): $\mathbb{E}_{3x\pm d}[B_1] = 2 - 3\alpha_3 = 5 - 3\log_2 3 \approx 0.24511$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_1] = 3\alpha_3(1-\alpha_3)^2 + \alpha_3^3 \approx 0.50245$; $B_1 \equiv 0$ on $\mathbb{F}_2[t]$.
   - **`B2_VZ_Cohom`** ($\mathbf{1}[c_t=c_{t+1}=0] + \mathbf{1}[c_t=c_{t+1}=c_{t+2}=1]$): $B_2 \equiv 0$ identically on all `3x±d` and `SyncVM3(0.25)`; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_2] = (1-\alpha_3)^2 + \alpha_3^3 \approx 0.37242$; $B_2 \equiv 1$ on $\mathbb{F}_2[t]$.
   - **`B3_Casimir_Gap`** ($\Omega(\lambda) = \frac{1}{4}(\lambda^2 - 1)$ at $\lambda = 2(c_t - c_{t+1} + c_{t+2}) - 1$): $\mathbb{E}_{3x\pm d}[B_3] = 6 - 8\alpha_3 = 14 - 8\log_2 3 \approx 1.32030$; $\mathbb{E}_{\mathrm{IID}(\alpha_3)}[B_3] = 2\alpha_3(1-\alpha_3) \approx 0.48556$; $B_3 \equiv 0$ on $\mathbb{F}_2[t]$.
3. **Exponentially Sharp Bulk $d$-Blindness:** The total-variation distance between the joint laws of $(v_0,\dots,v_{W-1}, c_0,\dots,c_{W-1})$ for any two odd offsets $d_1, d_2$ at fixed $q = 3$ is $O(W^2(|d_1|+|d_2|)2^{-B_{\min}}) \ll 10^{-50}$.

**Proof `[P]`:**
1. Under `SyncVM3(0.25)`, $P(b_t = 1 \mid \theta_t) = \frac{1}{2} + \frac{1}{4}\cos(2\pi\theta_t)$ and $v_t \mid (b_t = 0) = 1 + G_t$ independently of $\theta_t$. Integrating $\theta_t \sim \mathrm{Unif}[0,1)$ gives $\mathbb{E}[b_t] = \frac{1}{2}$ and $\operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{16}\int_0^1 \cos(2\pi\theta)\cos(2\pi(\theta+\alpha_3))\,d\theta = \frac{1}{32}\cos(2\pi\alpha_3) = \delta_1$. Conditioning on $(b_t, b_{t+1}) \in \{0,1\}^2$ gives the general identity. For $A_1$, $|(1+G_1)-(1+G_2)| = |G_1 - G_2| \stackrel{d}{=} |V_1 - V_2|$ ($P(0) = \frac{1}{3}$, $P(k) = \frac{2}{3}2^{-k}$ for $k \ge 1$), so $\mathbb{E}[c_{2G}(\frac{1}{2}, 0)] = \frac{3}{2}(\mathbb{E}_{\mathrm{Geom}}[A_1] - \frac{1}{3})$, and $1 - 2\cdot\frac{3}{2}(E - \frac{1}{3}) + E = 2(1 - E)$. For $A_2$, writing $\mu(\frac{1}{2}, (v_t+v_{t+1})\bmod 2) = \frac{\mu_0+\mu_1}{2} - \frac{\mu_1-\mu_0}{2}(-1)^{v_t+v_{t+1}}$ and noting $\mathbb{E}_{\mathrm{Geom}}[(-1)^{v_t+v_{t+1}}] = \frac{1}{9}$, $\mathbb{E}_{\mathrm{Sync}}[(-1)^{v_t+v_{t+1}}] = \frac{1}{9} + \frac{16}{9}\delta_1$ yields $\mathbb{E}_{\mathrm{Sync}}[A_2] = \mathbb{E}_{\mathrm{Geom}}[A_2] - \frac{8}{9}\delta_1(\mu_1 - \mu_0)$. For $A_3$, $\mathbb{E}[(1-b_t)(1-b_{t+1})] = \frac{1}{4} + \operatorname{Cov}(b_t, b_{t+1}) = \frac{1}{4} + \delta_1$.
2. For $\theta_{t+1} \equiv \theta_t + \alpha_3 + O(|d|2^{-B_{\min}}) \pmod 1$, the length-3 Sturmian partition for $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$ gives $P(010) = 2-3\alpha_3$, $P(011) = P(110) = 2\alpha_3-1$, $P(101) = 1-\alpha_3$, and $P(00) = P(111) = 0$. Substituting gives $\mathbb{E}[B_1] = P(010) = 2 - 3\alpha_3$, $B_2 \equiv 0$, and $\mathbb{E}[B_3] = 2(P(010) + P(101)) = 6 - 8\alpha_3$ (since $\Omega(\lambda) = 2$ on `010, 101` and $0$ on all other six triples). Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)+1) = \deg(P)+1$ forces $c_t \equiv 0$, locking $(B_1, B_2, B_3) \equiv (0, 1, 0)$.
3. By `[P1a]`, $(v_0,\dots,v_{W-1})$ is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ whenever $S_W < 268$, and coupling $\theta_0$ couples $(c_t)$ outside boundary strips of total measure $O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$. $\square$

---

### Theorem `[P3a]` (Cycle Atlas Stratum Rigidity, Cyclic-Shift Invariance & Single-Necklace Null Degeneracy)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` ($L \ge 2$):** No primitive odd cycle of $T_{3,-|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Degeneracy:** All `8` Harish-Chandra cycle observables $O_1, \dots, O_8$ are strictly invariant under $\mathbb{Z}/L\mathbb{Z}$. Any cyclic-invariant functional has zero variance under $\mathcal{P}(\mathbf{v})$ whenever $\mathbf{v}$ has mode multiplicity $\ge L-1$, and zero variance under $\mathcal{G}(L, S)$ whenever $S \le L + 1$.

**Proof `[P]`:**
1. If $x_0 = x_{\min} \le |d|$ in a positive odd cycle of $T_{3,-|d|}$, then $x_1 = (3x_0 - |d|)/2^{v_0} \le (3x_0 - x_0)/2 = x_0 = x_{\min}$, forcing $x_1 = x_0$, $v_0 = 1$, $x_0 = |d|$, contradicting $L \ge 2$.
2. $O_2, \dots, O_7$ are uniform cyclic averages over $\mathbb{Z}/L\mathbb{Z}$ of shift-equivariant local jets and the shift-invariant mean $\bar{v} = S/L$. $O_1 = \log(2 + (\operatorname{tr}\prod_{i=0}^{L-1}\gamma_i)^2)$ is invariant by trace cyclicity $\operatorname{tr}(AB) = \operatorname{tr}(BA)$. For $O_8$, cyclically shifting $\mathbf{v}$ conjugates the cyclic tridiagonal SPD Casimir-Knapp-Stein Laplacian $L_{\mathrm{HC}}(\mathbf{v})$ by the shift permutation matrix $P^r$, leaving $\frac{1}{L}\log\det L_{\mathrm{HC}}(\mathbf{v})$ strictly invariant. Single-necklace multisets and $S = L+1$ compositions yield only cyclic shifts, forcing zero null variance. $\square$

---

### Theorem `[P3b]` (Exact Elementary Mod-3 Böhm–Sontacchi Bijection on `7x-d StratB` and Non-Transferability to `3x±d`)
**Statement `[P]`:**
1. Let $\mathbf{v} = (v_0, v_1, v_2, v_3, v_4) \in \mathbb{Z}_{\ge 1}^5$ be the valuation word of any primitive positive integer cycle of $T_{7,-|d|}$ with $L = 5$, $S = 14$ ($7^5 - 2^{14} = 423 = 3^2 \cdot 47$), and $3 \mid (423 / |d|)$ (i.e., $d \in \{-3, -47, -141\}$). Then $\mathbf{v}$ MUST have parity pattern `OOEEE` up to cyclic shift (`35 / 35` cycles). Moreover, the union of these `35` real primitive cycles across $d \in \{-3, -47, -141\}$ is in **exact bijection** with all `35` mod-3 admissible cyclic necklaces of $(L=5, S=14)$ (partitioned by $|d| = 423 / \gcd(423, C(\mathbf{v}))$). Consequently, for **every** cyclic-shift-invariant observable $O$, the exact mod-3 conditioned Stouffer $Z$ over these `35` cycles vanishes identically ($Z \equiv 0$).
2. No analogous mod-3 congruence lock can exist for any `3x±d` cycle of any length $L \ge 1$ and sum $S \ge 1$.

**Proof `[P]`:**
1. By the exact Böhm–Sontacchi cycle identity, $x_0 = \frac{|d|}{423} C(\mathbf{v})$ where $C(\mathbf{v}) = \sum_{j=0}^4 7^{4-j} 2^{A_j}$ ($A_0 = 0, A_j = \sum_{r<j} v_r$). Since $x_0 \in \mathbb{Z}$ and $3 \mid (423/|d|)$, we must have $C(\mathbf{v}) \equiv 0 \pmod 3$. Reducing mod $3$ ($7 \equiv 1, 2 \equiv -1 \pmod 3$) gives $C(\mathbf{v}) \equiv \sum_{j=0}^4 (-1)^{A_j} \equiv 0 \pmod 3$, which holds iff four signs match and one opposes — uniquely forcing two adjacent odd entries (`OOEEE` up to cyclic shift). Conversely, every mod-3 admissible primitive necklace of $(5, 14)$ has $3 \mid C(\mathbf{v})$ and $423/\gcd(423, C(\mathbf{v})) \in \{3, 47, 141\}$, realizing a unique primitive cycle in `7x-d StratB` with $d \in \{-3, -47, -141\}$. Because each multiset's entire mod-3 admissible necklace orbit appears once with equal weight, $\sum_{\mathbf{v} \in \text{orbit}}(O(\mathbf{v}) - \mu_{\mathrm{mod}\,3})/\sigma_{\mathrm{mod}\,3} \equiv 0$ identically.
2. For any `3x±d` cycle, $3^L - 2^S \equiv -2^S \equiv \pm 1 \not\equiv 0 \pmod 3$ for all $L, S \ge 1$, so $3 \nmid (3^L - 2^S)$ identically. $\square$

---

## Section 2: Instrument 1 — Exact Harish-Chandra $(\mathfrak{g}, K)$-Module, Knapp–Stein, Plancherel & Vogan–Zuckerman Engine (`inst1_harish_chandra.c`)

### 2.1 Classical Real Reductive Representation Theory Verification Table (`[C]`, `0` audit errors)

| Structure / Theorem Verified | Exact Invariants Checked | Residual / Error | Audit Verdict |
| :--- | :--- | :--- | :--- |
| **$\mathrm{SL}_2(\mathbb{R})$ $(\mathfrak{g}, K)$-Module Lie Action & Casimir** | `14` parameterizations (unitary PS, LDS, complementary series, integral/dual reducible): $[H', E_\pm] = \pm 2 E_\pm$, $[E_+, E_-] = H'$, $\Omega = \frac{1}{4}(\lambda^2-1)I$; exact subquotients $\mathcal{P}(k-1) \to F_{k-1} \oplus D_k^+ \oplus D_k^-$ (`7/7`, $k=2..8$) & LDS $\mathcal{P}(0,1) = D_1^+ \oplus D_1^-$ | Comm `3.55e-15`; Casimir `3.33e-15` | `[PASS]` |
| **Knapp–Stein Intertwining Operator $A(w, \lambda)$ & Bargmann Classification** | `10` complex/real $\lambda \times \varepsilon \in \{0,1\}$: $A(\lambda)E_\pm(\lambda) = E_\pm(-\lambda)A(\lambda)$, $A_{\mathrm{KS}}(-\lambda)A_{\mathrm{KS}}(\lambda) = \gamma(\lambda, \varepsilon)I$, $\pi/|c_{\mathrm{HC}}(i\nu,\varepsilon)|^2 = \mu(\nu, \varepsilon)$; complementary series $|\lambda|<1$ positive (`6/6`), $|\lambda|>1$ indefinite (`4/4`), $\ker A(1)=D_2^+\oplus D_2^-$, odd no-CS | Intertw `2.70e-15`; FuncEq `1.49e-15`; Planch link `7.28e-15` | `[PASS]` |
| **Harish-Chandra Plancherel Inversion, Formal Degrees & Characters** | Spherical heat-kernel inversion on $\mathbb{H}^2$ (`12` $(t,r)$ pairs); $L^2(\mathrm{SL}_2(\mathbb{R}))$ formal degree quadrature $d(D_k^\pm) = \frac{k-1}{2}$ (`k=2..9`, `8/8`); exact character identity $\Theta_{F_{k-1}} + \Theta_{D_k^+} + \Theta_{D_k^-} = \Theta_{\mathcal{P}(k-1)}$ on $T = \mathrm{SO}(2)$ & split $A$ (`63` pts) | Planch `4.04e-15`; Formal deg `3.84e-14`; Char `3.11e-15` | `[PASS]` |
| **Harish-Chandra Rank Criterion $\operatorname{rk}(G) = \operatorname{rk}(K)$** | `20/20` real reductive groups (`13` DS-admitting with exact chamber counts $|W_{\mathbb{C}}|/|W_K|$, `7` DS-free: $\mathrm{SL}_{3,4,5}(\mathbb{R}), \mathrm{SL}_{2,3}(\mathbb{C}), \mathrm{SO}_0(3,1), \mathrm{SO}_0(3,3)$) + `6/6` low-rank isogenies | Exact integer (`0` errs) | `[PASS]` |
| **Vogan–Zuckerman $A_{\mathfrak{q}}(\lambda)$ & Blattner Multiplicity Formula** | $\mathrm{SU}(2,1)$ hol DS vs Pieri (`1,185` $K$-types), generic DS (`1,872` $K$-types), $A_{\mathfrak{q}}(0)$ (`143` $K$-types); $\mathrm{Sp}_4(\mathbb{R})$ hol DS Blattner vs direct $\mathrm{U}(2)$ Hua–Kostant–Schmid tensor (`785` $K$-types, `max_mult = 2`) | Exact integer (`0` errs) | `[PASS]` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word Harish-Chandra Conjugacy (`[P1a]`):** Across $k \in \{3,4,5,6,7\}$ and all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, **`25 / 25`** bijections, identical truncated $2$-adic ruler multisets, and **`992 / 992`** exact state-level discrete-series formal-degree, Casimir, and Knapp–Stein conjugacy checks pass with `0` errors (at $k = 7$: $\sum d_{\mathrm{DS}} = 224.0$, $\sum \Omega = 416.00$, $\sum c_{2m}(\frac{1}{2}, 0) = 25.32603$ identically across all 5 maps).
- **Prime-Affine Schreier $(\mathfrak{g}, K)$-Module Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Gap (`3x+1`) | Gap (`5x+1`) | Gap (`7x+1`) | $\operatorname{Tr}_{\mathrm{Planch}}$ (`3x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Gap, SCCs) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `4.44e-15` | 4.690 | 1.6530 | 1.8520 | 1.5203 | 11.9480 | `0.0e+00`, `8.9e-16`, `2` |
| 13 | `8.88e-16` | 5.099 | 1.6295 | 1.0804 | 1.4412 | 12.6664 | `0.0e+00`, `0.0e+00`, `2` |
| 17 | `2.22e-15` | 5.831 | 1.4077 | 1.6619 | 1.3841 | 16.6676 | `0.0e+00`, `0.0e+00`, `2` |
| 19 | `3.11e-15` | 6.164 | 1.2613 | 1.3641 | 1.2685 | 18.1383 | `0.0e+00`, `1.8e-15`, `2` |
| 23 | `2.66e-15` | 6.782 | 1.5479 | 1.4124 | 1.2098 | 22.2207 | `0.0e+00`, `0.0e+00`, `3` |
| 29 | `4.00e-15` | 7.616 | 1.3621 | 1.1595 | 1.3298 | 26.9869 | `0.0e+00`, `1.8e-15`, `2` |
| 31 | `3.11e-15` | 7.874 | 1.1495 | 1.3158 | 1.2931 | 28.7043 | `0.0e+00`, `1.8e-15`, `2` |
| 37 | `4.44e-15` | 8.602 | 1.2660 | 1.2682 | 1.1986 | 34.4266 | `0.0e+00`, `1.8e-15`, `2` |
| 41 | `4.44e-15` | 9.055 | 1.1786 | 1.1511 | 1.3813 | 37.4504 | `0.0e+00`, `8.9e-16`, `2` |
| 43 | `4.88e-15` | 9.274 | 1.1636 | 1.0968 | 1.2833 | 39.0514 | `0.0e+00`, `3.6e-15`, `2` |

Summary: `iso_errs = 0` (`max = 4.88e-15`, exact modular traces $\operatorname{Tr}(S_p^k) \bmod p^3$ match for $k = 1\dots 8$), `q_sep = 10/10`, `abelian_collapse = 10/10`.

---

## Section 3: Instrument 2 — 512-Bit Bulk Harish-Chandra Dynamics (`inst2_bulk_harish_chandra.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

### 3.1 Ensemble Means & Sturmian Carry Audits (`[C]`)

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | `#(00)` | `#(111)` | `BalV` | `A1_KS_Intertw` | `A2_Planch_Den` | `A3_DS_L2Pair` | `B1_HC_Rank` | `B2_VZ_Cohom` | `B3_Casimir_Gap` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 1.9974 | 0.5852 | `0` | `0` | `0` | +0.51391 | +0.25996 | +0.24783 | +0.24515 | `0.00000` | +1.32092 |
| **`3x-1`** | 1.9996 | 0.5852 | `0` | `0` | `0` | +0.51393 | +0.26064 | +0.25160 | +0.24466 | `0.00000` | +1.31910 |
| **`3x+5`** | 2.0009 | 0.5848 | `0` | `0` | `0` | +0.51393 | +0.26039 | +0.25175 | +0.24526 | `0.00000` | +1.32069 |
| **`3x-5`** | 1.9998 | 0.5854 | `0` | `0` | `0` | +0.51254 | +0.26079 | +0.24835 | +0.24513 | `0.00000` | +1.32105 |
| **`3x+7`** | 2.0009 | 0.5847 | `0` | `0` | `0` | +0.51383 | +0.26032 | +0.24868 | +0.24524 | `0.00000` | +1.32024 |
| **`3x+11`** | 2.0002 | 0.5852 | `0` | `0` | `0` | +0.51254 | +0.26062 | +0.25115 | +0.24499 | `0.00000` | +1.32042 |
| **`5x+1`** | 2.0000 | 0.3218 | 44878 | `0` | `0` | +0.51304 | +0.26027 | +0.24763 | +0.96583 | +0.35610 | +0.64397 |
| **`7x+1`** | 2.0030 | 0.8073 | `0` | 52324 | `0` | +0.51290 | +0.26038 | +0.25192 | +0.42197 | +0.42197 | +0.38524 |
| **`F2[t]`** | 2.0025 | `0.0000` | 126000 | `0` | `0` | +0.51456 | +0.26023 | +0.24772 | `0.00000` | `+1.00000` | `0.00000` |
| **`SyncVM3(0.25)`** | 1.9971 | 0.5850 | `0` | `0` | `0` | **+0.48617** | **+0.26583** | **+0.22237** | +0.24496 | `0.00000` | +1.32013 |
| **`Geom(1/2)`** | 1.9951 | 0.4999 | 31591 | 15569 | 2000 | +0.51349 | +0.26026 | +0.24931 | +0.50092 | +0.37633 | +0.49655 |
| **`IID-Carry(a3)`** | 1.9932 | 0.5855 | 21616 | 25002 | 2000 | +0.51532 | +0.26014 | +0.24837 | +0.50443 | +0.37331 | +0.48944 |

### 3.2 Welch $t$-Statistics vs `3x+1` (`[C]`)

| Ensemble | `A1_KS_Intertw` | `A2_Planch_Den` | `A3_DS_L2Pair` | `B1_HC_Rank` | `B2_VZ_Cohom` | `B3_Casimir_Gap` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x-1`** | +0.01 | +1.45 | +1.67 | -1.59 | +0.00 | -2.22 |
| **`3x+5`** | +0.01 | +0.92 | +1.75 | +0.37 | +0.00 | -0.27 |
| **`3x-5`** | -0.86 | +1.74 | +0.23 | -0.05 | +0.00 | +0.16 |
| **`3x+7`** | -0.05 | +0.76 | +0.38 | +0.32 | +0.00 | -0.82 |
| **`3x+11`** | -0.84 | +1.39 | +1.48 | -0.50 | +0.00 | -0.61 |
| **`5x+1`** | -0.53 | +0.65 | -0.09 | +2930.11 | +3680.89 | -1134.91 |
| **`7x+1`** | -0.62 | +0.89 | +1.84 | +695.87 | +3174.66 | -1547.79 |
| **`F2[t]`** | +0.40 | +0.56 | -0.05 | -1131.96 | $+\infty$ (lock) | -2274.62 |
| **`SyncVM3(0.25)`** | **-17.14** | **+12.30** | **-11.75** | -0.60 | +0.00 | -0.96 |
| **`Geom(1/2)`** | -0.26 | +0.63 | +0.66 | +177.83 | +243.89 | -260.25 |
| **`IID-Carry(a3)`** | +0.86 | +0.38 | +0.24 | **+178.39** | **+233.14** | **-257.78** |

### 3.3 Key Bulk Audit Metrics (`[C][R]`)
- **Closed-Form Analytical Agreement:**
  - `Geom(1/2)` theory vs `3x+1`: `A1` `0.51324` vs `0.51391` ($Z = +0.58$), `A2` `0.26051` vs `0.25996` ($Z = -1.65$), `A3` `0.25000` vs `0.24783` ($Z = -1.37$).
  - `SyncVM3(0.25)` theory vs observed: `A1` `0.48705` vs `0.48617` ($Z = -0.78$), `A2` `0.26571` vs `0.26583` ($Z = +0.36$), `A3` `0.22310` vs `0.22237` ($Z = -0.49$).
  - Sturmian `3x+1` theory vs observed: `B1` `0.24511` vs `0.24515` ($Z = +0.15$), `B2` `0.00000` vs `0.00000` (exact lock), `B3` `1.32030` vs `1.32092` ($Z = +1.07$).
  - `IID-Carry(a3)` theory vs observed: `B1` `0.50245` vs `0.50443` ($Z = +1.37$), `B2` `0.37242` vs `0.37331` ($Z = +0.56$), `B3` `0.48556` vs `0.48944` ($Z = +1.22$).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x±d` maps vs `3x+1`, max pairwise $|t| = \mathbf{1.75}$ (Channel A) and $\mathbf{2.22}$ (Channel B).
- **Positive Controls (`[C]`):** Channel A detects `SyncVM3(0.25)` at `t = -17.14, +12.30, -11.75`, and Channel B separates `3x+1` from rate-matched `IID-Carry(alpha_3)` at `t = +178.39, +233.14, -257.78`.

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_harish_chandra.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1}) = 1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (`[P3a]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** shift errors across all `8` observables (`48,136` shift evaluations, `max |delta| = 5.33e-15`).
- **Self-Audit 2 (Sorted-Multiset Positive Control, `M = 1,000` null draws/cycle):** **`8 / 8`** observables pass with massive arrangement sensitivity:

| Observable | Harish-Chandra $(\mathfrak{g}, K)$-Module / Plancherel Definition | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :--- | :-: | :-: | :-: |
| `O1_SL2_Casimir` | $\mathrm{SL}_2(\mathbb{R})$ Cartan-$K$ hyperbolic-boost monodromy $\log(2 + (\operatorname{tr}\prod k(\phi_i)a(\alpha_i)k(-\phi_i))^2)$ | `370 / 413` | `+81.23` ($N=410$) | `+40.20` ($N=117$) |
| `O2_KS_Comp` | Lag-1 Knapp–Stein complementary-series scalar $c_{2|v_i - v_{i+1}|}(\frac{1}{2}, 0)$ | `370 / 413` | `+74.72` ($N=411$) | `+34.05` ($N=118$) |
| `O3_KS_OddLag2` | Lag-2 odd-parity Knapp–Stein scalar $c_{2|v_{i+1}-v_{i-1}|+1}(\frac{1}{2}, 1)$ | `329 / 413` | `+32.95` ($N=412$) | `+15.19` ($N=119$) |
| `O4_Planch_Den` | Lag-1 $\mathrm{SL}_2(\mathbb{R})$ Plancherel measure ratio $\mu(\nu_i, \varepsilon_i)/(\nu_i/2)$ ($\tanh$ vs $\coth$) | `370 / 413` | `-66.30` ($N=409$) | `-32.72` ($N=116$) |
| `O5_HC_Char` | 3-step Harish-Chandra elliptic discrete-series character $-\cos((k_i-1)\theta_i)$ | `375 / 413` | `-34.53` ($N=410$) | `-20.24` ($N=117$) |
| `O6_VZ_Blattner` | 3-step $\mathrm{Sp}_4(\mathbb{R})$ holomorphic Blattner Kostant partition $\mathcal{Q}_{\mathrm{Sp}_4}(x_i,y_i)/(1+x_i+y_i)$ | `362 / 413` | `+70.71` ($N=410$) | `+35.27` ($N=117$) |
| `O7_SU21_Deg` | 4-step $\mathrm{SU}(2,1)$ discrete-series formal degree $\frac{1}{2}a_i b_i(a_i+b_i)$ | `322 / 413` | `+67.50` ($N=385$) | `+37.42` ($N=117$) |
| `O8_HC_CasDet` | Cyclic $(\mathfrak{g}, K)$-module Casimir-Knapp-Stein SPD Laplacian $\frac{1}{L}\log\det L_{\mathrm{HC}}(\mathbf{v})$ | `370 / 413` | `+72.64` ($N=409$) | `+33.43` ($N=116$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_SL2_Casimir` | `O2_KS_Comp` | `O3_KS_OddLag2` | `O4_Planch_Den` | `O5_HC_Char` | `O6_VZ_Blattner` | `O7_SU21_Deg` | `O8_HC_CasDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | +0.92 | +0.13 | -1.03 | +0.08 | +1.45 | -0.10 | -0.13 | +0.10 |
| `3x+d StratB` (41) | -1.48 | +0.21 | -0.12 | -0.53 | +0.10 | +0.81 | -0.70 | +0.15 |
| `3x-d StratB` (79) | -0.30 | -0.98 | +0.67 | +0.97 | +1.16 | -0.01 | -0.34 | -1.03 |
| `5x+d StratA` (34) | -0.25 | -0.84 | -0.11 | +0.62 | +0.72 | -0.20 | -0.06 | -0.81 |
| `5x+d StratB` (74) | +1.10 | +1.24 | +1.50 | -1.17 | -0.92 | +2.78 | +0.93 | +1.21 |
| `5x-d StratA` (10) | -0.46 | -1.34 | +0.77 | +1.10 | +0.20 | -1.34 | -0.59 | -1.34 |
| `5x-d StratB` (21) | +2.68 | +0.57 | +0.98 | -0.10 | -1.14 | +0.18 | +2.81 | +0.57 |
| `7x+d StratA` (10) | -0.18 | -1.55 | +1.73 | +1.56 | +0.76 | +0.68 | +1.17 | -1.59 |
| `7x+d StratB` (6) | +2.02 | +1.09 | +0.87 | -1.01 | -0.85 | +1.28 | +2.11 | +1.11 |
| `7x-d StratA` (4) | +1.15 | +1.27 | -1.81 | -1.20 | -1.77 | +0.17 | +0.67 | +1.31 |
| `7x-d StratB` (42)* | +1.06 | +2.89 | -1.86 | **-4.11*** | -1.74 | -3.39 | +0.60 | +2.76 |
| **Pooled `3x±d ALL StratB` (120)** | **-1.09** | **-0.67** | **+0.47** | **+0.49** | **+1.00** | **+0.47** | **-0.68** | **-0.75** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_SL2_Casimir` | `O2_KS_Comp` | `O3_KS_OddLag2` | `O4_Planch_Den` | `O5_HC_Char` | `O6_VZ_Blattner` | `O7_SU21_Deg` | `O8_HC_CasDet` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.50 | -0.25 | -1.32 | +0.65 | +0.70 | -0.56 | -0.04 | -0.22 |
| `3x+d StratB` (41) | -1.14 | +0.82 | +0.28 | -0.92 | -0.68 | +1.06 | -0.97 | +0.54 |
| `3x-d StratB` (79) | +0.15 | -0.64 | +0.72 | +0.67 | +0.42 | +0.25 | +0.23 | -0.66 |
| `5x+d StratA` (34) | -1.74 | -1.06 | -0.77 | +0.90 | -0.73 | -0.07 | -1.10 | -1.36 |
| `5x+d StratB` (74) | +1.10 | +1.02 | +1.72 | -0.80 | +1.32 | +1.48 | +1.73 | +1.53 |
| `5x-d StratA` (10) | -1.37 | +0.28 | +1.36 | -1.01 | +0.16 | +0.81 | +0.61 | +0.28 |
| `5x-d StratB` (21) | +0.75 | +0.85 | +1.33 | -0.14 | -0.06 | +0.31 | +1.41 | +1.06 |
| `7x+d StratA` (10) | -0.51 | -0.84 | +1.09 | +0.71 | +0.99 | +1.06 | +0.92 | -0.60 |
| `7x+d StratB` (6) | +0.75 | +0.24 | -0.01 | +0.07 | +0.26 | -0.00 | +0.49 | +0.41 |
| `7x-d StratA` (4) | -0.18 | +0.75 | -2.15 | -0.70 | -0.45 | -0.40 | +0.25 | +0.83 |
| `7x-d StratB` (42)* | +2.18 | +1.78 | -1.28 | -1.78 | -1.03 | **-5.01*** | -0.66 | +1.56 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.54** | **-0.04** | **+0.75** | **+0.01** | **-0.06** | **+0.82** | **-0.38** | **-0.22** |

*\*Complete diagnosis in Section 4.3 (Theorem `[P3b]` & Self-Audit 3).*

### 4.3 Matrix Verdict & Self-Audit 3 (`[P][C][R]`)
- **All `10` non-`7x-d-StratB` strata (`160` cells, covering `100%` of `3x±d`, `5x±d`, `7x+d`, and `7x-d StratA`):** **`0 / 160` hits** at both Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`) and secondary threshold (`|Z| >= 3.574`).
- **Disjoint `3x±d` StratB:** max $|Z| = \mathbf{1.48}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.14}$ under $\mathcal{G}(L, S)$.
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both thresholds; max $|Z| = \mathbf{1.09}$ under $\mathcal{P}(\mathbf{v})$ and $\mathbf{0.82}$ under $\mathcal{G}(L, S)$.
- **Complete Diagnosis of the `2 / 176` Exceedances in `7x-d StratB` (Self-Audit 3, `[P3b]`):**
  - Of the `42` cycles in `7x-d StratB`, `35` have $L = 5, S = 14$ with $d \in \{-3, -47, -141\}$ ($3 \mid 423/|d|$), and **`35 / 35` (`100%`)** are arithmetically locked to `OOEEE` by Theorem `[P3b]`, whereas **`0 / 2`** of the $d = -9$ control cycles ($3 \nmid 423/9 = 47$) are `OOEEE`.
  - Because `OOEEE` forces `3` even lag-1 differences (depressing `O4_Planch_Den`, since $\tanh < \coth$) and suppresses consecutive same-parity steps $(x_i \equiv y_i \pmod 2)$ relative to unrestricted compositions (depressing `O6_VZ_Blattner`), raw unconditioned nulls register $Z_{\mathcal{P}} = -4.11$ (`O4`) and $Z_{\mathcal{G}} = -5.01$ (`O6`).
  - Conditioning $\mathcal{P}(\mathbf{v})$ on exact mod-3 admissibility across all `5! = 120` permutations collapses all `8` observables across those `35` locked cycles identically to zero:
    `O1 = +0.00`, `O2 = +0.00`, `O3 = +0.00`, `O4 = +0.00`, `O5 = +0.00`, `O6 = +0.00`, `O7 = +0.00`, `O8 = -0.00` (**`max |Z| = 0.00`**), reflecting the exact bijection proved in `[P3b]`. Because $3 \nmid (3^L - 2^S)$ identically, no analogous lock can occur for `3x±d`.

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Harish-Chandra $(\mathfrak{g}, K)$-Modules, Discrete Series, Knapp–Stein Intertwining & Plancherel Theory Fail as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word discrete-series formal degree, Casimir eigenvalue, and Knapp–Stein complementary-series scalar is strictly conjugate across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`992/992`), and every prime-affine Schreier $(\mathfrak{g}, K)$-module Casimir / Plancherel operator at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$ (`10/10` primes, `max err = 4.88e-15`).
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven Knapp–Stein complementary-series scalars, Harish-Chandra Plancherel densities, and discrete-series $L^2$-pair indicators match i.i.d. $\mathrm{Geom}(1/2)$ across all `3x±d` maps (`max |t| = 1.75`) while detecting `SyncVM3(0.25)` at `11.75σ–17.14σ`; carry-driven Harish-Chandra rank-criterion indicators, Vogan–Zuckerman forbidden-chamber obstructions, and $\mathrm{SL}_2(\mathbb{R})$ Casimir gaps lock onto the exact $d$-independent $\alpha_3$-Sturmian rotation law (`max |t| = 2.22`, TV distance $< 10^{-50}$) while crushing `IID-Carry(alpha_3)` at `178.39σ–257.78σ`.
   - **Primitive cycle valuation words (`[P3a]`, `[P3b]`):** Across all `10` strata outside `7x-d StratB` (`160` cells, covering `100%` of `3x±d` and `5x±d`) and pooled `3x±d ALL StratB` (`120` cycles), all `8` shift-invariant Harish-Chandra observables (`0/6,017` shift errors, `max |delta| = 5.33e-15`, `8/8` sorted-multiset positive controls at `32.95σ–81.23σ`) yield **`0` hits** at both `|Z| >= 3.574` and `|Z| >= 4.026` (`max |Z| = 1.09 / 0.82` pooled). The sole `2 / 176` raw exceedances reside exclusively in `7x-d StratB` and collapse identically to **`max |Z| = 0.00`** under exact mod-3 conditioning (`[P3b]`), an elementary divisibility lock of $7^5 - 2^{14} = 423 = 9 \cdot 47$ that cannot occur for `3x±d`.

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_harish_chandra.c`, `inst2_bulk_harish_chandra.c`, and `inst3_cycle_harish_chandra.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`4.50 s`** (`< 15 s`) with **`0` errors**, **`0` warnings**, and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C499`, Elimination Filter Test `544`).**

---

## Part II — Continent 500 (`Test 545` — HISTORIC 500 CONTINENTS MILESTONE): Stark Conjectures, Brumer–Stark Units, Equivariant Tamagawa Number Conjecture (ETNC), Rubin–Stark Elements & Gross–Zagier Formula

# Wave 208B-B — Historic 500 Continents Milestone (`C500`, Elimination Filter Test `545`): Stark Conjectures, Brumer–Stark Units, Equivariant Tamagawa Number Conjecture (ETNC), Gross–Zagier Formula, Rubin–Stark Elements & Special $L$-Values at $s = 0, 1$ Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction or cycle-discriminating mechanism (**`0 / 176` Bonferroni exceedances** at BOTH `3.574` and `4.026` across the complete `413`-cycle primitive atlas; complete high-altitude 512-bit bulk $d$-blindness across all six `3x±d` maps with $\max |t| = 1.62$ on Channel A and $\max |t| = 1.79$ on Channel B; exact $2$-adic 5-map Stark / Stickelberger conjugacy `[P1a]` and exact prime-affine 3-map Schreier Brumer–Stark / Stickelberger $d$-invariance `[P1b]`).

**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_stark_etnc.c`, `inst2_bulk_stark.c`, `inst3_cycle_stark.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed end-to-end via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`0` compiler warnings**, **`0` 1024-bit overflows**, **`3.719 s`** total wall-clock time (`0` Lean LOC added).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/modular/rational or machine-precision verified computation from the three strict-C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles or additive shifts $d$.
- **`[H]`** Open structural observation (not claimed as a Collatz obstruction).

---

## 1. Executive Summary & Epistemic Ledger

Wave 208B-B marks the **Historic 500 Continents Milestone (`C500`, Elimination Filter Test `545`)**, evaluating the strictly virgin (`[0-HIT]`) arithmetic–analytic continent of **Stark Conjectures, Brumer–Stark Units, Equivariant Tamagawa Number Conjecture (ETNC), Gross–Zagier Formula, Rubin–Stark Elements & Special $L$-Values at $s = 0, 1$** against the accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ on odd integers (with compressed parity lift $C_{q,d}(n) = n/2$ for even $n$ and $(qn+d)/2$ for odd $n$).

Every classical theorem of the continent is verified from exact first principles before testing its induced local, bulk, and cycle-atlas invariants against the Collatz family:

| Claim ID | Tag | Statement | Quantitative Evidence (`replay.sh`, `0` errors) |
| :--- | :--- | :--- | :--- |
| **Classical Stark / Brumer–Stark / ETNC / Gross–Zagier / Rubin–Stark Foundations** | `[C]` | Exact **Rank-1 Stark Conjecture** on `12` real quadratic fields $\mathbb{Q}(\sqrt{D})$ ($D \in \{5,8,12,13,17,21,24,28,29,33,37,40\}$, incl. $h_{40} = 2$): direct trigonometric $L'(0, \chi_D) = -\frac{1}{2}\sum_{a=1}^{D-1}\chi_D(a)\log(2\sin\frac{\pi a}{D})$ and Lerch–Gamma $\sum \chi_D(a)\log\Gamma(a/D)$ recovering exact Pell fundamental units $\varepsilon_D = \exp(L'(0,\chi_D)/h_D)$ & ETNC $\zeta_K'(0) = -\frac{h_D R_D}{w_D}$, plus **Rank-3 Rubin–Stark / ETNC** on $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$ ($Q_K = 4$); exact **Brumer–Stark Stickelberger elements** $w_p \theta_p(0) \in \mathbb{Z}[G]$, Deligne–Ribet smoothing integrality $(1 - c\sigma_c^{-1})\theta_p(0) \in \mathbb{Z}[G]$ (`4,340 / 4,340` exact), cyclotomic relative class numbers $h_p^- = 2p\prod_{\chi\text{ odd}}(-\frac{1}{2}B_{1,\chi})$ for `10` primes $p \in [5, 37]$ (recovering irregular prime $p = 37$ with $37 \mid h_{37}^- = 37$ and unique Herbrand–Ribet Bernoulli index $37 \mid B_{32}$); exact **ETNC / Dirichlet Class Number Formula** on `12` imaginary quadratic fields ($-D \in [-43, -3]$) matching reduced-form $h_K$, rational $L(0, \chi_{-D}) = 2h_K/w_K$, and theta–Mellin $L(1, \chi_{-D}) = \frac{2\pi h_K}{w_K\sqrt{D}}$; exact **Gross–Zagier Formula** on $X_0(11) = 11a1$ over $\mathbb{Q}(\sqrt{-7})$ and $\mathbb{Q}(\sqrt{-8})$ plus first-principles **Rank-1 BSD** on `37a1`, `43a1`, `53a1` | `38/38` Stark & Rubin–Stark checks (`max |eps| err = 2.84e-14`, `max |ETNC| = 6.66e-16`), `203/203` Brumer–Stark & $h_p^-$ checks (`max err = 4.83e-13`), `36/36` imaginary-quadratic ETNC checks (`max err = 4.44e-16`), `6/6` Gross–Zagier & BSD checks (`max |diff| = 1.61e-15`; `283/283` classical checks, `0` errors, `inst1_stark_etnc.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Stark / Stickelberger Conjugacy:** For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ is a bijection, locking the real-quadratic Stark regulator pushforward sum $\sum \log\varepsilon_{D(w(\mathbf{b}))}$, the exact Stickelberger squared weight $\sum (k - 2w(\mathbf{b}))^2 = k \cdot 2^k$, and the non-commuting $2$-adic Stickelberger transfer trace $\sum \mathrm{tr}(S(\mathbf{b})) = 3^k + 5^k$ identically across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` | `25/25` exact bijections ($k = 3 \dots 7$, `5` maps), `992/992` explicit state-by-state conjugacy checks, `5/5` exact match at every level $k$; at $k = 7$: $\sum R = 201.1570595755$, $\sum (k-2w)^2 = 896$, $\sum \mathrm{tr}(S) = 80{,}312$ (`0` errors) |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Brumer–Stark / Stickelberger–ETNC Rigidity:** Dilation $\tau_d(x) = dx \pmod p$ enforces exact matrix similarity across all $d \not\equiv 0 \pmod p$ for the directed Schreier operator $\mathcal{S}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$, its self-adjoint symmetrization $\mathcal{H}_p(q, d)$, AND the $d$-covariant Brumer–Stark Stickelberger–Schreier operator $\Theta_p(q, d) = D_\theta^{(d)} P_{g_0} + P_{g_1^{(q,d)}} D_\theta^{(d)}$ (`3x+1 == 3x-1 == 3x+5`), while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p` | `10/10` primes $p \in [11, 43]$ exact entrywise $\tau_d$-conjugacy and `3x+1 == 3x-1 == 3x+5` on all `24` power traces $\bmod p^3$ ($k = 1 \dots 8$) & SCC count (`1`); `10/10` separation vs `5x+1`, `10/10` vs `7x+1`, `10/10` vs Abelian `3x+p` (`0` errors) |
| **Theorem 3 (`[P2a]`, `[P2b]`)** | `[P]` `[C]` `[R]` | **Exact 512-Bit Bulk Stark / Brumer–Stark / ETNC Analytical Laws & Complete Bulk $d$-Blindness:** Channel A (`A1_StkReg`, `A2_ETNCDf`, `A3_Stickl`) matches exact closed-form `Geom(1/2)` laws `(0.624398, 47/96, 3)` across all `11` non-sticky ensembles and isolates `SyncVM3(0.25)` `(0.654194, 47/128, 33/8)` at `12.77σ–58.21σ`. Channel B (`B1_Stk00`, `B2_BrSt3`, `B3_RubVar`) locks all six `3x±d` maps identically to exact $\alpha_3$-Sturmian laws `(0, 0, 0.056598)` (`0` forbidden `00`/`111`, `0` balance violations), locks $\mathbb{F}_2[t]$ to `(1, 1, 0)`, and crushes rate-matched `IID-Carry(a3)` at `76.40σ–162.93σ`, while remaining completely blind to $d$ across `3x±d` | `12 × 2,000 × 64` (`1,536,000` exact 1024-bit steps, `0` overflows); `3x±d` vs `3x+1`: $\max |t_A| = 1.62$, $\max |t_B| = 1.79$; `0 / 756,000` `00` and `0 / 744,000` `111` hits on `3x±d`; `min sep = 76.40σ`, `max sep = 162.93σ` vs `IID-Carry(a3)` (`inst2_bulk_stark.c`, `0` errors) |
| **Cycle Atlas (`[P3]`)** | `[P]` `[C]` `[R]` | **Complete `413`-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant Stark / Brumer–Stark / Stickelberger / ETNC / Gross–Zagier / Rubin–Stark observables pass every invariance (`0 / 6,017` shift errors, `48,136` checks) and sensitivity (`8 / 8`, $|Z_{\text{sorted}}| \in [20.30, 72.51]$) audit, yielding **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` | `413` cycles (`max_L = 167`, `max_S = 393`, `11` strata, `0` `3x-d StratA`, `M = 1,000` null draws/cycle); `0 / 176` hits ($\max |Z|_{\mathcal{P}} = 3.30$, $\max |Z|_{\mathcal{G}} = 2.64$); pooled `3x±d ALL StratB` (`120` cycles): $\max |Z|_{\mathcal{P}} = 1.16$, $\max |Z|_{\mathcal{G}} = 0.79$ (`inst3_cycle_stark.c`, `0` errors) |

---

## 2. Instrument 1 (`inst1_stark_etnc.c`): Exact Stark Conjectures, Brumer–Stark, ETNC, Gross–Zagier & Local Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Classical Stark, Brumer–Stark, ETNC, Rubin–Stark & Gross–Zagier Foundations (`283 / 283` Exact Checks, `0` Errors `[C]`)

1. **Suite 1A — Exact Rank-1 Stark Conjecture (`12` Real Quadratic Fields) & Rank-3 Rubin–Stark (`38 / 38` Exact Checks `[C]`):**
   For each of the `12` real quadratic fundamental discriminants $D \in \{5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 37, 40\}$, `inst1_stark_etnc.c` solves Pell's equation $t^2 - D u^2 = \pm 4$ in exact integer arithmetic for the fundamental unit $\varepsilon_D = \frac{t + u\sqrt{D}}{2} > 1$, computes the exact wide class number $h_D$ from first principles by partitioning reduced indefinite binary quadratic forms ($a > 0, c < 0$) under the signed Gauss reduction operator $\tilde{\rho}(a, b, c) = (-c, b', c')$ (recovering $h_D = 1$ for $D \le 37$ and $h_{40} = 2$ for $\mathbb{Q}(\sqrt{10})$), and evaluates $L'(0, \chi_D)$ via BOTH the trigonometric Stark formula and the Lerch–Gamma formula:
   $$L'(0, \chi_D) = -\frac{1}{2}\sum_{a=1}^{D-1} \chi_D(a)\log\!\left(2\sin\frac{\pi a}{D}\right) = \sum_{a=1}^{D-1}\chi_D(a)\log\Gamma\!\left(\frac{a}{D}\right) = h_D \log\varepsilon_D.$$
   All `12 / 12` fields match the exact Stark unit $\exp(L'(0, \chi_D)/h_D) = \varepsilon_D$ (`max |eps| err = 2.84e-14`), exact trig–Gamma agreement (`max err = 2.22e-15`), and exact ETNC leading term $\zeta_K'(0) = \zeta(0) L'(0, \chi_D) = -\frac{h_D R_D}{w_D}$ (`max err = 6.66e-16`):

   | $D$ | $h_D$ | Fundamental Unit $\varepsilon_D$ | $N(\varepsilon_D)$ | $L'(0, \chi_D)$ | $|\exp(L'/h_D) - \varepsilon_D|$ | $|\text{trig} - \Gamma|$ |
   |---:|---:|:---|---:|---:|---:|---:|
   | `5` | `1` | $(1 + \sqrt{5})/2 = 1.618034$ | `-1` | `0.481211825060` | `0.00e+00` | `1.67e-16` |
   | `8` | `1` | $1 + \sqrt{2} = 2.414214$ | `-1` | `0.881373587020` | `4.44e-16` | `2.22e-16` |
   | `12` | `1` | $2 + \sqrt{3} = 3.732051$ | `+1` | `1.316957896925` | `1.33e-15` | `2.22e-16` |
   | `13` | `1` | $(3 + \sqrt{13})/2 = 3.302776$ | `-1` | `1.194763217287` | `4.44e-16` | `6.66e-16` |
   | `17` | `1` | $4 + \sqrt{17} = 8.123106$ | `-1` | `2.094712547261` | `5.33e-15` | `0.00e+00` |
   | `21` | `1` | $(5 + \sqrt{21})/2 = 4.791288$ | `+1` | `1.566799236972` | `6.22e-15` | `2.22e-15` |
   | `24` | `1` | $5 + 2\sqrt{6} = 9.898979$ | `+1` | `2.292431669561` | `0.00e+00` | `4.44e-16` |
   | `28` | `1` | $8 + 3\sqrt{7} = 15.937254$ | `+1` | `2.768659383314` | `8.88e-15` | `0.00e+00` |
   | `29` | `1` | $(5 + \sqrt{29})/2 = 5.192582$ | `-1` | `1.647231146371` | `3.55e-15` | `4.44e-16` |
   | `33` | `1` | $23 + 4\sqrt{33} = 45.978251$ | `+1` | `3.828168471333` | `2.84e-14` | `2.22e-15` |
   | `37` | `1` | $6 + \sqrt{37} = 12.082763$ | `-1` | `2.491779852645` | `1.42e-14` | `1.78e-15` |
   | `40` | `2` | $3 + \sqrt{10} = 6.162278$ | `-1` | `3.636892918464` | `3.55e-15` | `8.88e-16` |

   - **Rank-3 Rubin–Stark / ETNC Verification on Real Biquadratic $K = \mathbb{Q}(\sqrt{2}, \sqrt{3})$:** Using the explicit fundamental unit basis $\eta_1 = 1 + \sqrt{2}$, $\eta_2 = \frac{\sqrt{2}+\sqrt{6}}{2} = \sqrt{\varepsilon_{12}}$, $\eta_3 = \sqrt{2} + \sqrt{3} = \sqrt{\varepsilon_{24}}$ (unit index $Q_K = 4$, $h_K = 1$, $w_K = 2$), direct evaluation of the $3 \times 3$ regulator determinant $R_K = |\det(\log|\sigma_i(\eta_j)|)|$ matches the rank-3 leading term $\lim_{s\to 0} s^{-3} \zeta_K(s) = -\frac{1}{2} L'(0, \chi_8) L'(0, \chi_{12}) L'(0, \chi_{24}) = -\frac{h_K R_K}{w_K} = -1.330449290095$ to **`1.33e-15`**.

2. **Suite 1B — Exact Brumer–Stark Stickelberger Elements, Deligne–Ribet Integrality & Relative Class Numbers $h_p^-$ (`203 / 203` Exact Checks `[C]`):**
   Across all `10` cyclotomic fields $\mathbb{Q}(\zeta_p)$ ($p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}$), verifies exact Brumer–Stark integrality $w_p \theta_p(0) = \sum_{a=1}^{p-1}(p - 2a)\sigma_a^{-1} \in \mathbb{Z}[G]$ ($w_p = 2p$), exact Deligne–Ribet smoothing integrality $(1 - c\sigma_c^{-1})\theta_p(0) \in \mathbb{Z}[G]$ for every odd $c \in (\mathbb{Z}/2p\mathbb{Z})^\times$ (**`4,340 / 4,340`** exact integer coefficients), exact relative class number formula $h_p^- = 2p \prod_{\chi\text{ odd}}(-\frac{1}{2} B_{1,\chi})$ (`max err = 4.83e-13`), and direct $\mathbb{F}_{37}$ Bernoulli recurrence verifying the unique Herbrand–Ribet irregular index $37 \mid B_{32}$:

   | $p$ | $w_p$ | Deligne–Ribet Smoothing Checks | Computed $h_p^-$ | Exact $h_p^-$ | Error | Status |
   |---:|---:|---:|---:|---:|---:|:---|
   | `5` | `10` | `16 / 16` | `1.00000000` | `1` | `2.22e-16` | regular |
   | `7` | `14` | `36 / 36` | `1.00000000` | `1` | `2.89e-15` | regular |
   | `11` | `22` | `100 / 100` | `1.00000000` | `1` | `2.66e-15` | regular |
   | `13` | `26` | `144 / 144` | `1.00000000` | `1` | `1.11e-15` | regular |
   | `17` | `34` | `256 / 256` | `1.00000000` | `1` | `1.33e-15` | regular |
   | `19` | `38` | `324 / 324` | `1.00000000` | `1` | `3.00e-15` | regular |
   | `23` | `46` | `484 / 484` | `3.00000000` | `3` | `3.11e-15` | regular |
   | `29` | `58` | `784 / 784` | `8.00000000` | `8` | `1.33e-13` | regular |
   | `31` | `62` | `900 / 900` | `9.00000000` | `9` | `5.86e-14` | regular |
   | `37` | `74` | `1,296 / 1,296` | `37.00000000` | `37` | `4.83e-13` | **IRREGULAR** ($37 \mid h_{37}^- = 37$, unique $37 \mid B_{32}$) |

3. **Suite 1C — Exact ETNC / Analytic Class Number Formula on `12` Imaginary Quadratic Fields (`36 / 36` Exact Checks `[C]`):**
   For $-D \in \{-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31, -43\}$, directly enumerates all reduced positive-definite binary quadratic forms to compute $h_K \in \{1, 1, 1, 1, 1, 2, 1, 2, 3, 2, 3, 1\}$, verifies exact rational equality $L(0, \chi_{-D}) = -B_{1,\chi_{-D}} = \frac{2 h_K}{w_K}$ ($\zeta_K(0) = -\frac{h_K}{w_K}$), AND independently evaluates $L(1, \chi_{-D})$ via the quadratically convergent theta–Mellin series
   $$L(1, \chi_{-D}) = \sum_{n=1}^\infty \frac{\chi_{-D}(n)}{n} e^{-\pi n^2/D} + \frac{\pi}{\sqrt{D}}\sum_{n=1}^\infty \chi_{-D}(n)\,\mathrm{erfc}\!\left(n\sqrt{\frac{\pi}{D}}\right),$$
   matching $\frac{2\pi h_K}{w_K \sqrt{D}}$ to **`max err = 4.44e-16`** across all `12 / 12` discriminants.

4. **Suite 1D — Exact Gross–Zagier Formula & Rank-1 BSD Verification (`6 / 6` Exact Checks `[C]`):**
   All Fourier coefficients $a_p(E) = p + 1 - |E(\mathbb{F}_p)|$ are computed directly by point counting over $\mathbb{F}_p$, real/imaginary periods $\Omega_E^+, \Omega_E^{\mathrm{im}}$ by exact AGM iteration, $L'(E, 1) = 2\sum_{n\ge 1} \frac{a_n(E)}{n} E_1\!\left(\frac{2\pi n}{\sqrt{N}}\right)$ by exact exponential-integral continued fraction, and Néron–Tate canonical heights $\hat{h}(P)$ by exact Tate–Silverman local-height telescoping on $E^0(\mathbb{Q})$ (using exact `__int128` rational group-law multiples $m P \in E^0(\mathbb{Q})$ where $m = \mathrm{lcm}_p(c_p)$):
   - **Rank-1 BSD ($c_N = |E_{\text{tors}}| = |\mathrm{Sha}| = 1$):**
     - `37a1` ($y^2+y=x^3-x$, $P=(0,0)$): $L'(E,1) = 0.305999773834$, $\Omega_E = 5.986917292464$, $\hat{h}(P) = 0.051111408240$, **`|diff| = 1.61e-15`**;
     - `43a1` ($y^2+y=x^3+x^2$, $P=(0,0)$): $L'(E,1) = 0.343523974618$, $\Omega_E = 5.468689529968$, $\hat{h}(P) = 0.062816507087$, **`|diff| = 2.78e-16`**;
     - `53a1` ($y^2+xy+y=x^3-x^2$, $P=(0,0)$): $L'(E,1) = 0.435863824178$, $\Omega_E = 4.687641048879$, $\hat{h}(P) = 0.092981484639$, **`|diff| = 2.22e-16`**.
   - **Exact Gross–Zagier Formula on $X_0(11) = 11a1$ ($y^2+y=x^3-x^2-10x-20$, $\deg\phi = 1$, $c = 1$):**
     - Rank-0 base check: $L(11a1, 1) = 0.253841860856 = \Omega_{11a1}^+/5$ (**`err = 0.00e+00`**), exact Petersson norm $(f, f)_{\Gamma_0(11)} = \frac{\Omega^+ \Omega^{\mathrm{im}}}{4\pi^2} = 0.046900147873$.
     - **Heegner twist $K = \mathbb{Q}(\sqrt{-7})$ ($11$ splits, $u_K = 1$, $E_{-7}: y^2+y=x^3+7x^2-490x+6774$, $P_{-7} = (42, 269)$, $10 P_{-7} \in E^0(\mathbb{Q})$):**
       $L'(E/K, 1) = L(E,1) L'(E_{-7}, 1) = 0.311100175917$, $\hat{h}_K(y_K) = 2\hat{h}_{\mathbb{Q}}(P_{-7}) = 0.222272294284$, $\frac{8\pi^2 (f, f)_{\Gamma_0(11)}}{u_K^2 \sqrt{7}} \hat{h}_K(y_K) = 0.311100175917$, **`|diff| = 5.55e-16`**!
     - **Heegner twist $K = \mathbb{Q}(\sqrt{-8})$ ($11$ splits, $u_K = 1$, $E_{-8}: y^2=x^3+2x^2-40x+158$, $P_{-8} = (1, 11)$, $5 P_{-8} \in E^0(\mathbb{Q})$):**
       $L'(E/K, 1) = L(E,1) L'(E_{-8}, 1) = 0.479231487957$, $\hat{h}_K(y_K) = 2\hat{h}_{\mathbb{Q}}(P_{-8}) = 0.366038186300$, $\frac{8\pi^2 (f, f)_{\Gamma_0(11)}}{u_K^2 \sqrt{8}} \hat{h}_K(y_K) = 0.479231487957$, **`|diff| = 1.67e-16`**!

---

### 2.2 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Stark / Stickelberger Conjugacy (`[P]`, `[C]`)

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$ for any odd integers $q, d$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \bmod 2^k$ to its $k$-step parity vector $(C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$.*
> 1. *For every $k \ge 1$ and every odd $(q, d)$, $\Psi_{q,d}^{(k)}$ is a bijection.*
> 2. *Consequently, for any assignment of Stark / Brumer–Stark / Stickelberger word invariants to $\mathbf{b} \in \{0,1\}^k$—in particular the real-quadratic Stark regulator $\log\varepsilon_{D(w(\mathbf{b}))}$, the exact Stickelberger squared weight $(k - 2w(\mathbf{b}))^2$ (summing to $k \cdot 2^k$), and the non-commuting $2$-adic Stickelberger transfer product $S(\mathbf{b}) = \prod_{j=0}^{k-1} S(b_j)$ with $S(0) = \begin{pmatrix} 1 & 1 \\ 0 & 3 \end{pmatrix}, S(1) = \begin{pmatrix} 2 & -1 \\ 1 & 2 \end{pmatrix}$ (summing to $\mathrm{tr}((S(0)+S(1))^k) = 3^k + 5^k$)—the pushforward multiset over $\mathbb{Z}/2^k\mathbb{Z}$ is **strictly identical** across all odd $(q, d)$.*

*Proof.* Base case $k = 1$: $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. Inductively, assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$ and compare $x$ and $x' = x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ have the same parity $b_0$. If $b_0 = 0$, $C_{q,d}(x') \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$; if $b_0 = 1$, $C_{q,d}(x') \equiv C_{q,d}(x) + q \cdot 2^{k-1} \equiv C_{q,d}(x) + 2^{k-1} \pmod{2^k}$ since $q$ is odd. By the induction hypothesis their remaining $k$-step parity vectors differ, so $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$, hence bijective. For any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, $\pi = (\Psi_{q_2, d_2}^{(k)})^{-1} \circ \Psi_{q_1, d_1}^{(k)}$ explicitly conjugates $k$-step parity words. Since $S(0) + S(1) = \begin{pmatrix} 3 & 0 \\ 1 & 5 \end{pmatrix}$ is lower triangular, $\sum_{\mathbf{b} \in \{0,1\}^k} \mathrm{tr}(S(\mathbf{b})) = \mathrm{tr}\!\left(\begin{pmatrix} 3 & 0 \\ 1 & 5 \end{pmatrix}^k\right) = 3^k + 5^k$, and $\sum_{\mathbf{b} \in \{0,1\}^k}(k - 2w(\mathbf{b}))^2 = 2^k \operatorname{Var}\!\left(\sum_{j=0}^{k-1} \epsilon_j\right) = k \cdot 2^k$. $\square$

**Computational Audit (`[C]`):** Verified in Suite 1E for $k = 3 \dots 7$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`): **`25 / 25` bijections**, **`992 / 992` explicit state-by-state conjugacy checks**, **`0` errors**:

| Level $k$ | $|\mathbb{Z}/2^k\mathbb{Z}|$ | 5-Map Match | Exact $\sum \log\varepsilon_{D(w(\mathbf{b}))}$ | Exact $\sum (k - 2w)^2 = k \cdot 2^k$ | Exact $\sum \mathrm{tr}(S(\mathbf{b})) = 3^k + 5^k$ |
|---:|---:|:---:|---:|---:|---:|
| `3` | `8` | **5/5 EXACT** | `8.2709694942` | `24` | `152` |
| `4` | `16` | **5/5 EXACT** | `18.7822189711` | `64` | `706` |
| `5` | `32` | **5/5 EXACT** | `42.0456528756` | `160` | `3,368` |
| `6` | `64` | **5/5 EXACT** | `92.5330014471` | `384` | `16,354` |
| `7` | `128` | **5/5 EXACT** | `201.1570595755` | `896` | `80,312` |

---

### 2.3 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Brumer–Stark / Stickelberger–ETNC Rigidity (`[P]`, `[C]`)

> **Theorem 2 (`[P1b]`, `[P]`).** *For any odd prime $p \nmid q$, let $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$. Define the directed Schreier operator $\mathcal{S}_p(q, d) = P_{g_0} + 2 P_{g_1^{(q,d)}}$, its self-adjoint symmetrization $\mathcal{H}_p(q, d) = (P_{g_0} + P_{g_0}^T) + 2(P_{g_1^{(q,d)}} + P_{g_1^{(q,d)}}^T)$, and the $d$-covariant Brumer–Stark Stickelberger–Schreier operator $\Theta_p(q, d) = D_\theta^{(d)} P_{g_0} + P_{g_1^{(q,d)}} D_\theta^{(d)}$, where $D_\theta^{(d)} = \mathrm{diag}\!\left((w_p \theta_p(0))_{d^{-1} x \bmod p}\right)$ carries the exact integer Stickelberger weights $p - 2(d^{-1} x \bmod p)$ on $\mathbb{F}_p^\times$ and $0$ at $x = 0$.*
> 1. *($d$-Invariance for $p \nmid d$): For every $d \in \mathbb{F}_p^\times$, the dilation permutation $\tau_d(x) = dx \pmod p$ satisfies $P_{\tau_d} \mathcal{S}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{S}_p(q, d)$, $P_{\tau_d} \mathcal{H}_p(q, 1) P_{\tau_d}^{-1} = \mathcal{H}_p(q, d)$, and $P_{\tau_d} \Theta_p(q, 1) P_{\tau_d}^{-1} = \Theta_p(q, d)$, making all power traces $\bmod p^3$ and SCC counts strictly identical across all $d \not\equiv 0 \pmod p$.*
> 2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, both $g_0$ and $g_1^{(q,0)}$ fix $0 \in \mathbb{F}_p$, fracturing the Schreier graph into $\ge 2$ strongly connected components.*

*Proof.* For all $x \in \mathbb{F}_p$, $\tau_d(g_0(x)) = d \cdot 2^{-1} x = g_0(\tau_d(x))$, $\tau_d(g_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\tau_d(x))$, and $(D_\theta^{(d)})_{dx, dx} = p - 2(d^{-1}(dx) \bmod p) = (D_\theta^{(1)})_{x, x}$ (and $0$ at $x = 0$). Hence the orthogonal permutation matrix $P_{\tau_d}$ simultaneously conjugates $P_{g_0} \mapsto P_{g_0}$, $P_{g_1^{(q,1)}} \mapsto P_{g_1^{(q,d)}}$, their transposes, and $D_\theta^{(1)} \mapsto D_\theta^{(d)}$, enforcing exact similarity of $\mathcal{S}_p$, $\mathcal{H}_p$, and $\Theta_p$. For $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ isolates $\{0\}$ ($\ge 2$ SCCs), whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the commutator $g_1 g_0^{-1} g_1^{-1} g_0$ is a non-zero translation generating a single transitive SCC (`1` SCC). $\square$

**Computational Audit (`[C]`):** Verified in Suite 1F across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (`0` errors):
- Explicit entrywise $\tau_d$-conjugacy ($d = -1, +5$) on all three operators $\mathcal{S}_p, \mathcal{H}_p, \Theta_p$: **`10 / 10`** primes;
- Exact equality **`3x+1 == 3x-1 == 3x+5`** across all `24` power traces $\bmod p^3$ ($k = 1 \dots 8$ on $\mathcal{S}_p, \mathcal{H}_p, \Theta_p$) and SCC count (`1`): **`10 / 10`** primes;
- Clean separation of `3x+1` against **`5x+1` (`10 / 10`)**, **`7x+1` (`10 / 10`)**, and **Abelian `3x+p` (`10 / 10`)**.

---

## 3. Instrument 2 (`inst2_bulk_stark.c`): Exact 512-Bit Bulk Stark, Brumer–Stark & ETNC Dynamics (`[P2a]`, `[P2b]`)

### 3.1 Exact Analytical Bulk Theorems (`[P2a]`, `[P2b]`)

We evolve `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit odd trajectories ($x_0 \in [2^{511}, 2^{512})$, $\log_2 x_0 \bmod 1 \sim \mathrm{Uniform}[0, 1)$) for $W = 64$ steps inside exact 1024-bit unsigned integer arithmetic (`1,536,000` steps total, **`0` overflows**). At each step $t$, we record $v_t = v_2(q x_t + d) \ge 1$ and the MSB carry bit $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. The sticky-memory control `SyncVM3(r)` ($r = 1/4$) keeps $v_{t+1} = v_t$ with probability $r$ and draws fresh $v_{t+1} \sim \mathrm{Geom}(1/2)$ with probability $1 - r$, with valuation-coupled carry $c_t = \mathbf{1}[v_t \ge 3]$.

> **Theorem 3A (`[P2a]`, `[P]` — Exact Channel A Closed-Form Expectations under `Geom(1/2)` and `SyncVM3(r)`).**
> *On the valuation sequence $(v_0, \dots, v_{W-1})$, define three Stark / ETNC / Brumer–Stark observables:*
> 1. **`A1_StkReg` (2-Step Real-Quadratic Stark Unit Regulator Coupling):** Map $v_t \mapsto D(v_t) \in \{5, 8, 12\}$ via $\min(v_t, 3)$ with exact Stark regulators $R_5 = \log\frac{1+\sqrt{5}}{2}$, $R_8 = \log(1+\sqrt{2})$, $R_{12} = \log(2+\sqrt{3})$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} L'(0, \chi_{D(v_t)}) L'(0, \chi_{D(v_{t+1})})$.
> 2. **`A2_ETNCDf` (2-Step Imaginary-Quadratic ETNC $L(0)$ Variation):** Map $\min(v_t, 4) \in \{1, 2, 3, 4\}$ to $K \in \{\mathbb{Q}(\sqrt{-3}), \mathbb{Q}(\sqrt{-4}), \mathbb{Q}(\sqrt{-7}), \mathbb{Q}(\sqrt{-15})\}$ with exact ETNC values $L(0, \chi_K) \in \{1/3, 1/2, 1, 2\}$; measure $\frac{1}{W-1}\sum_{t=0}^{W-2} |L(0, \chi_{K(v_t)}) - L(0, \chi_{K(v_{t+1})})|$.
> 3. **`A3_Stickl` (3-Step Brumer–Stark $\mathbb{Q}(\zeta_5)$ Stickelberger Squared Norm):** Set $\epsilon_t = 2\cdot\mathbf{1}[v_t = 1] - 1 \in \{-1, +1\}$ and $u_t = \epsilon_t + \epsilon_{t+1} + \epsilon_{t+2} \in \{\pm 3, \pm 1\}$ (the exact integer coefficients of $w_5 \theta_5(0) \in \mathbb{Z}[\mathrm{Gal}(\mathbb{Q}(\zeta_5)/\mathbb{Q})]$); measure $\frac{1}{W-2}\sum_{t=0}^{W-3} u_t^2$.
>
> *Under `SyncVM3(r)` (with `Geom(1/2)` at $r = 0$, and all high-altitude Collatz maps agreeing to $O(2^{-100})$ by `[P1a]`):*
> $$\mathbb{E}[\mathrm{A1\_StkReg}] = (1 - r)\mu_R^2 + r\,\mu_{R^2}, \qquad \mathbb{E}[\mathrm{A2\_ETNCDf}] = \frac{47(1 - r)}{96}, \qquad \mathbb{E}[\mathrm{A3\_Stickl}] = 3 + 4r + 2r^2,$$
> *where $\mu_R = \frac{1}{2}R_5 + \frac{1}{4}R_8 + \frac{1}{4}R_{12}$ and $\mu_{R^2} = \frac{1}{2}R_5^2 + \frac{1}{4}R_8^2 + \frac{1}{4}R_{12}^2$. Numerically: at $r = 0$ (`Geom(1/2)`), `(0.624398, 47/96 = 0.489583, 3.000000)`; at $r = 1/4$ (`SyncVM3(0.25)`), `(0.654194, 47/128 = 0.367188, 33/8 = 4.125000)`.*

*Proof.*
1. $\min(v_t, 3)$ takes $(1, 2, 3)$ with probabilities $(1/2, 1/4, 1/4)$. Conditioning on the sticky retention event (prob. $r$, where $v_{t+1} = v_t$) vs fresh independent draw (prob. $1 - r$) gives $\mathbb{E}[R_{v_t} R_{v_{t+1}}] = r\,\mu_{R^2} + (1 - r)\mu_R^2$.
2. $\min(v_t, 4)$ takes $(1, 2, 3, 4)$ with probabilities $p = (1/2, 1/4, 1/8, 1/8)$ and values $L = (1/3, 1/2, 1, 2)$. On a retention event $|L(v_t) - L(v_{t+1})| = 0$; on an independent draw,
   $$\sum_{i,j} p_i p_j |L_i - L_j| = 2\left(\frac{1}{8}\cdot\frac{1}{6} + \frac{1}{16}\cdot\frac{2}{3} + \frac{1}{16}\cdot\frac{5}{3} + \frac{1}{32}\cdot\frac{1}{2} + \frac{1}{32}\cdot\frac{3}{2} + \frac{1}{64}\cdot 1\right) = \frac{1}{3} + \frac{5}{32} = \frac{47}{96}.$$
   Multiplying by $1 - r$ gives $\frac{47(1-r)}{96}$.
3. Since $\epsilon_t = 2\mathbf{1}[v_t = 1] - 1$ is a symmetric 2-state Markov chain with $\mathbb{P}(\epsilon_{t+1} = \epsilon_t) = \frac{1+r}{2}$, we have $\mathbb{E}[\epsilon_t \epsilon_{t+1}] = r$ and $\mathbb{E}[\epsilon_t \epsilon_{t+2}] = r^2$, hence $\mathbb{E}[(\epsilon_t + \epsilon_{t+1} + \epsilon_{t+2})^2] = 3 + 4r + 2r^2$. $\square$

> **Theorem 3B (`[P2b]`, `[P]` — Exact Channel B Sturmian, $\mathbb{F}_2[t]$ Phase-Lock & `IID-Carry` Laws + Complete Bulk $d$-Blindness).**
> *On the MSB carry word $(c_0, \dots, c_{W-1}) \in \{0, 1\}^W$, define three Stark / Brumer–Stark / Rubin–Stark carry observables:*
> 1. **`B1_Stk00` (2-Step Stark Minimal-Regulator Pair Locus):** $\frac{1}{W-1}\sum_{t=0}^{W-2} \mathbf{1}[L'(0,\chi_{5+3c_t}) + L'(0,\chi_{5+3c_{t+1}}) = 2 R_5] = \frac{1}{W-1}\sum_{t=0}^{W-2}\mathbf{1}[c_t = c_{t+1} = 0]$.
> 2. **`B2_BrSt3` (3-Step Brumer–Stark Maximal Stickelberger Norm Locus):** $\frac{1}{W-2}\sum_{t=0}^{W-3}\mathbf{1}[|\sum_{j=0}^2 (2c_{t+j}-1)| = 3] = \frac{1}{W-2}\sum_{t=0}^{W-3}(\mathbf{1}_{000} + \mathbf{1}_{111})$.
> 3. **`B3_RubVar` (8-Step Rubin–Stark Higher-Rank Regulator Dispersion):** Partition $(c_t)$ into $8$ consecutive length-$8$ blocks with rank $r_b = \sum_{j=0}^7 c_{8b+j}$ and regulator $r_b R_5$; measure the unbiased sample variance $\frac{1}{7}\sum_{b=0}^7 (r_b R_5 - \overline{r R_5})^2 = R_5^2 V_8$.
>
> *Let $\alpha_q = \{\log_2 q\}$ ($\alpha_3 \approx 0.5849625$, $\alpha_5 \approx 0.3219281$, $\alpha_7 \approx 0.8073549$). Provided $x_t > 2^{250}$ across the window ($|d| \le 11$), $(c_t)$ is a mechanical Sturmian word of slope $\alpha_q$ up to $O(2^{-250})$ boundary measure, yielding:*
> - **All six `3x±d` maps ($\alpha_3 \in (1/2, 2/3)$):** Both `00` and `111` are strictly forbidden, locking **`B1_Stk00` $\equiv 0$** and **`B2_BrSt3` $\equiv 0$** identically, and $\mathbb{E}[\mathrm{B3\_RubVar}] = R_5^2 \cdot \frac{15 - 3\{64\alpha_3\}}{56} \approx 0.056598$, strictly independent of $d$ (**complete bulk $d$-blindness**).
> - **`5x+1` ($\alpha_5 < 1/3$):** $\mathbb{E}[\mathrm{B1}] = 1 - 2\alpha_5 \approx 0.356144$, $\mathbb{E}[\mathrm{B2}] = 1 - 3\alpha_5 \approx 0.034216$, $\mathbb{E}[\mathrm{B3}] = R_5^2\cdot\frac{16 - \{64\alpha_5\}}{56} \approx 0.063666$.
> - **`7x+1` ($\alpha_7 > 2/3$):** $\mathbb{E}[\mathrm{B1}] \equiv 0$, $\mathbb{E}[\mathrm{B2}] = 3\alpha_7 - 2 \approx 0.422065$, $\mathbb{E}[\mathrm{B3}] = R_5^2\cdot\frac{15 + \{64\alpha_7\}}{56} \approx 0.064800$.
> - **$\mathbb{F}_2[t]$ polynomial Syracuse phase lock ($c_t \equiv 0$):** **`(B1, B2, B3) = (1, 1, 0)`** identically with zero variance.
> - **`IID-Carry(alpha_3)`:** $\mathbb{E}[\mathrm{B1}] = (1 - \alpha_3)^2 \approx 0.172256$, $\mathbb{E}[\mathrm{B2}] = \alpha_3^3 + (1 - \alpha_3)^3 \approx 0.271656$, $\mathbb{E}[\mathrm{B3}] = R_5^2 \cdot 8\alpha_3(1 - \alpha_3) \approx 0.449757$.

*Proof.* Since $R_8 > R_5 > 0$, $L'(0,\chi_{5+3c_t}) + L'(0,\chi_{5+3c_{t+1}}) = 2 R_5 \iff c_t = c_{t+1} = 0$, and $|\sum_{j=0}^2 (2c_{t+j}-1)| = 3 \iff c_t = c_{t+1} = c_{t+2}$. For any mechanical Sturmian word of slope $\alpha$: $\alpha \in (1/2, 2/3)$ forbids `00` and `111`; $\alpha < 1/3$ yields density $1 - 2\alpha$ for `00` and $1 - 3\alpha$ for `000` (`111` forbidden); $\alpha > 2/3$ forbids `00` and yields $3\alpha - 2$ for `111`. Sturmian balance restricts the eight length-$8$ block sums $r_b$ to $\{m, m+1\}$ with total excess $K \in \{K_0, K_0+1\}$ and $\mathbb{P}(K = K_0+1) = \{64\alpha\}$, and averaging $V_8(K) = K(8-K)/56$ scaled by $R_5^2$ produces the three exact formulas above. For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg P + 1 \implies c_t \equiv 0 \implies (1, 1, 0)$. Since $|\log_2(1 + d/(qx_t))| < 2^{-250}$, both channels are asymptotically $d$-blind. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Welch $t$-Statistics (`[C]`, `[R]`)

| Ensemble (`N=2,000`) | `A1_StkRg` | `A2_ETNCD` | `A3_Stckl` | `B1_Stk00` | `B2_BrSt3` | `B3_RubVr` | `c_rate` | `#(00)` | `#(111)` | `balV` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** (baseline) | `0.62238` | `0.48716` | `2.99439` | **`0.00000`** | **`0.00000`** | `0.05685` | `0.58465` | **`0`** | **`0`** | **`0`** |
| `3x-1` | `0.62597` | `0.48974` | `3.01458` | **`0.00000`** | **`0.00000`** | `0.05657` | `0.58499` | **`0`** | **`0`** | **`0`** |
| `3x+5` | `0.62443` | `0.49075` | `3.00619` | **`0.00000`** | **`0.00000`** | `0.05679` | `0.58472` | **`0`** | **`0`** | **`0`** |
| `3x-5` | `0.62117` | `0.48937` | `2.99213` | **`0.00000`** | **`0.00000`** | `0.05650` | `0.58509` | **`0`** | **`0`** | **`0`** |
| `3x+7` | `0.62151` | `0.48800` | `2.99342` | **`0.00000`** | **`0.00000`** | `0.05652` | `0.58505` | **`0`** | **`0`** | **`0`** |
| `3x+11` | `0.62255` | `0.48722` | `3.00910` | **`0.00000`** | **`0.00000`** | `0.05670` | `0.58484` | **`0`** | **`0`** | **`0`** |
| `5x+1` | `0.62763` | `0.48881` | `2.99955` | `0.35610` | `0.03418` | `0.06364` | `0.32204` | `44,869` | `0` | `0` |
| `7x+1` | `0.62371` | `0.48982` | `2.99897` | `0.00000` | `0.42186` | `0.06481` | `0.80739` | `0` | `52,311` | `0` |
| `F2[t]` | `0.62435` | `0.49108` | `2.99194` | **`1.00000`** | **`1.00000`** | **`0.00000`** | `0.00000` | `126,000` | `0` | `0` |
| `SyncVM3(0.25)` | `0.65517` | `0.36754` | `4.11774` | `0.60812` | `0.54152` | `0.52697` | `0.25095` | `76,623` | `5,976` | `2,000` |
| `Geom(1/2)` | `0.62279` | `0.48732` | `2.99781` | `0.24959` | `0.25114` | `0.46528` | `0.50099` | `31,448` | `15,636` | `2,000` |
| `IID-Carry(a3)` | `0.62481` | `0.48856` | `2.99452` | `0.17324` | `0.27285` | `0.44153` | `0.58433` | `21,828` | `24,813` | `2,000` |

**Welch $t$-Statistics Relative to `3x+1` (`N = 2,000` Windows / Ensemble `[C]`):**

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | $\max |t|$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x-1` | `+1.62` | `+0.87` | `+1.12` | `+0.00` | `+0.00` | `-1.41` | `1.62` |
| `3x+5` | `+0.93` | `+1.22` | `+0.66` | `+0.00` | `+0.00` | `-0.29` | `1.22` |
| `3x-5` | `-0.56` | `+0.74` | `-0.13` | `+0.00` | `+0.00` | `-1.79` | `1.79` |
| `3x+7` | `-0.41` | `+0.29` | `-0.05` | `+0.00` | `+0.00` | `-1.66` | `1.66` |
| `3x+11` | `+0.08` | `+0.02` | `+0.81` | `+0.00` | `+0.00` | `-0.77` | `0.81` |
| `5x+1` | `+2.40` | `+0.57` | `+0.29` | **`+2023.54`** | **`+292.60`** | **`+47.13`** | `2023.54` |
| `7x+1` | `+0.61` | `+0.89` | `+0.25` | `+0.00` | **`+3227.04`** | **`+55.47`** | `3227.04` |
| `F2[t]` | `+0.90` | `+1.32` | `-0.14` | **`+\infty`** | **`+\infty`** | **`-415.46`** | `> 415.46` |
| `SyncVM3(0.25)` | **`+12.77`** | **`-42.85`** | **`+58.21`** | **`+297.28`** | **`+254.92`** | **`+74.40`** | `297.28` |
| `Geom(1/2)` | `+0.19` | `+0.06` | `+0.19` | **`+160.10`** | **`+162.53`** | **`+80.67`** | `162.53` |
| `IID-Carry(a3)` | `+1.11` | `+0.48` | `+0.01` | **`+132.13`** | **`+162.93`** | **`+76.40`** | `162.93` |

**Bulk Diagnosis (`[R]`, `[C]`):** Analytical $Z$-scores confirm exact theoretical agreement on both `3x+1` (`Z(A1) = -1.32`, `Z(A2) = -1.18`, `Z(A3) = -0.44`, `Z(B3) = +1.82`) and `SyncVM3(0.25)` (`Z(A1) = +0.47`, `Z(A2) = +0.19`, `Z(A3) = -0.50`). Complete **bulk $d$-blindness** holds across all six `3x±d` maps ($\max |t_A| = 1.62$, $\max |t_B| = 1.79$; `0` overflows across `1,536,000` steps; `0` `00`-factors, `0` `111`-factors, and `0` Sturmian balance violations across all `12,000` `3x±d` windows), while Channel A cleanly detects sticky valuation memory in `SyncVM3(0.25)` at **`12.77σ–58.21σ`** and Channel B crushes rate-matched `IID-Carry(a3)` at **`+132.13σ` (`B1`), `+162.93σ` (`B2`), and `+76.40σ` (`B3`)**.

---

## 4. Instrument 3 (`inst3_cycle_stark.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Canonical Census & Structural Lemma (`[P3]`)

> **Lemma `[P3]` (`[P]`).** *Enumerating all primitive positive odd cycles of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} \ge |d|$):*
> 1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{3,-|d|}$ satisfies $x_{\min} \le (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$, and primitivity with $L \ge 5$ excludes $x_{\min} = |d| = 1$; hence **`3x-d StratA` is strictly empty (`0` cycles)**.*
> 2. *(Exactness of $\mathcal{G}(L, S)$): Under $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is constant on all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, so uniform stars-and-bars sampling (Floyd's $O(L)$ algorithm) is the exact conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$. $\square$*

**Census Verification (`[C]`):** Exact **`413`** primitive cycles reproduced directly in C11 (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, `0` step-by-step closure errors, `11` non-empty disjoint strata, `0` `3x-d StratA`, `120` cycles in pooled `3x±d ALL StratB` = `41` in `3x+d StratB` + `79` in `3x-d StratB`).

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Stark / Brumer–Stark / ETNC / Gross–Zagier / Rubin–Stark Observables & Self-Audits (`[C]`)

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with $S = \sum v_i$, $\theta = \lfloor S/L \rfloor$ (an exact $(L, S)$-invariant), $b_i = \mathbf{1}[v_i \le \theta]$, real/imaginary quadratic index $k_i = \min(v_i, 12) \in \{1 \dots 12\}$ mapping to the `12` verified real discriminants $D_k \in \{5 \dots 40\}$ and `12` imaginary discriminants $-d_k \in \{-3 \dots -43\}$, and cyclotomic index $c_i = \min(v_i, 10) \in \{1 \dots 10\}$ mapping to $p_c \in \{5 \dots 37\}$ (all $L'(0, \chi_{D_k})$, $L(0, \chi_{-d_k})$, and $h_{p_c}^-$ computed from first principles at startup):

1. **`O1_StkReg`**: Cyclic 2-step **Real-Quadratic Stark Unit Regulator Coupling** $\frac{1}{L}\sum_{i=0}^{L-1} L'(0, \chi_{D_{k_i}}) L'(0, \chi_{D_{k_{i+1}}})$.
2. **`O2_ETNCEq`**: Cyclic 2-step **ETNC Equal-Field Lock** $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[v_i = v_{i+1}]$.
3. **`O3_BrSt3`**: Cyclic 3-step **Brumer–Stark $\mathbb{Q}(\zeta_5)$ Maximal Stickelberger Norm Fraction** $\frac{1}{L}\sum_{i=0}^{L-1} \mathbf{1}[b_i = b_{i+1} = b_{i+2}]$.
4. **`O4_L0Jump`**: Cyclic 2-step **Imaginary-Quadratic ETNC $L(0, \chi_{-d})$ Variation** $\frac{1}{L}\sum_{i=0}^{L-1} |L(0, \chi_{-d_{k_i}}) - L(0, \chi_{-d_{k_{i+1}}})|$.
5. **`O5_Stkl2M`**: Global full-cycle **256-bit $2$-Adic Stickelberger–ETNC Monodromy Trace Slope** $\frac{\min(v_2(\mathrm{tr}\,M_{\mathrm{cyc}}),\, S/2)}{S}$ for $M_{\mathrm{cyc}} = \prod_{i=0}^{L-1} S(v_i) \bmod 2^{256}$ ($S_0(v) = \begin{pmatrix} 0 & -2^v \\ 1 & 0 \end{pmatrix}$ for $v \le \theta$, $S_1(v) = \begin{pmatrix} 1 & 3 \\ 0 & 2^v \end{pmatrix}$ for $v > \theta$, exact $\det M_{\mathrm{cyc}} = 2^S$, $S/2 \le 196.5 < 256$, strictly shift-invariant by $\mathrm{tr}(AB) = \mathrm{tr}(BA)$ in $\mathbb{Z}/2^{256}\mathbb{Z}$).
6. **`O6_CycHm`**: Cyclic 2-step **Cyclotomic Relative Class Number Coupling** $\frac{1}{L}\sum_{i=0}^{L-1} \log(p_{c_i} h_{p_{c_i}}^-) \cdot \log(p_{c_{i+1}} h_{p_{c_{i+1}}}^-)$.
7. **`O7_GZCurv`**: Cyclic 3-step **Gross–Zagier / Stark Archimedean Factor Log-Curvature** $\frac{1}{L}\sum_{i=0}^{L-1} |\gamma(k_i) - 2\gamma(k_{i+1}) + \gamma(k_{i+2})|$ for $\gamma(k) = \log(\sqrt{D_k}\,L'(0, \chi_{D_k}))$.
8. **`O8_RubEx`**: Global cyclic **Rubin–Stark Regulator Excursion Diameter** $\frac{1}{\sqrt{L}}(\max_k R_k - \min_k R_k)$ for centered partial sums $R_k = \sum_{j=0}^{k-1} (L'(0, \chi_{D_{k_j}}) - \bar{r})$.

**Self-Audits (`0` Errors `[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, `max |delta| = 9.21e-15`).
- **Sorted-Multiset Positive Control (`413` Cycles vs $\mathcal{P}(\mathbf{v})$, `M = 1,000` null draws/cycle):** **`8 / 8` PASS** with strong arrangement sensitivity across BOTH All (`|Z_sorted| in [20.30, 72.51]`) and `3x±d StratB` (`|Z_sorted| in [15.99, 36.21]`):
  `O1_StkReg = +45.44`, `O2_ETNCEq = +72.51`, `O3_BrSt3 = +67.43`, `O4_L0Jump = -63.04`, `O5_Stkl2M = +20.30`, `O6_CycHm = +43.93`, `O7_GZCurv = -54.11`, `O8_RubEx = +53.09`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, `M = 1,000` `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_StkReg` | `O2_ETNCEq` | `O3_BrSt3` | `O4_L0Jump` | `O5_Stkl2M` | `O6_CycHm` | `O7_GZCurv` | `O8_RubEx` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.51` | `+0.12` | `+0.79` | `-0.53` | `+0.30` | `+0.59` | `-0.50` | `+1.03` |
| `3x+d StratB` (`41`) | `-1.05` | `+0.22` | `-0.50` | `+0.39` | `-0.57` | `-0.79` | `+0.47` | `-1.77` |
| `3x-d StratB` (`79`) | `-0.33` | `-1.02` | `-0.79` | `+0.34` | `-0.92` | `-0.28` | `+0.82` | `-0.15` |
| `5x+d StratA` (`34`) | `+0.29` | `-0.79` | `-0.59` | `+0.76` | `-0.20` | `+0.12` | `-0.39` | `+0.21` |
| `5x+d StratB` (`74`) | `+0.63` | `+1.21` | `+1.07` | `-0.89` | `-0.68` | `+0.41` | `-0.74` | `+2.12` |
| `5x-d StratA` (`10`) | `-0.57` | `-1.22` | `-1.25` | `+1.28` | `-1.68` | `-0.38` | `+1.10` | `-1.10` |
| `5x-d StratB` (`21`) | `+1.93` | `+0.41` | `+2.09` | `-1.48` | `+1.59` | `+1.55` | `-1.53` | `+2.71` |
| `7x+d StratA` (`10`) | `-0.43` | `-1.64` | `-0.36` | `+0.41` | `-1.10` | `-0.64` | `+0.52` | `-0.21` |
| `7x+d StratB` (`6`) | `+1.51` | `+0.95` | `+2.23` | `-1.62` | `+0.33` | `+1.75` | `-1.12` | `+1.48` |
| `7x-d StratA` (`4`) | `+1.99` | `+1.22` | `+1.24` | `-1.53` | `+1.76` | `+1.42` | `-1.40` | `+1.17` |
| `7x-d StratB` (`42`) | `+0.13` | `+3.30` | `+0.31` | `-0.85` | `+0.16` | `+0.59` | `-0.22` | `+0.76` |
| **`3x±d ALL StratB` (`120`)** | **`-0.88`** | **`-0.69`** | **`-0.94`** | **`+0.50`** | **`-1.08`** | **`-0.69`** | **`+0.94`** | **`-1.16`** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`N`) | `O1_StkReg` | `O2_ETNCEq` | `O3_BrSt3` | `O4_L0Jump` | `O5_Stkl2M` | `O6_CycHm` | `O7_GZCurv` | `O8_RubEx` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` (`92`) | `+0.08` | `-0.39` | `+0.50` | `-0.41` | `-0.75` | `+2.64` | `-0.36` | `+1.29` |
| `3x+d StratB` (`41`) | `-1.18` | `+0.93` | `+0.07` | `-0.00` | `+0.21` | `-0.49` | `+0.35` | `-0.57` |
| `3x-d StratB` (`79`) | `+0.03` | `-0.72` | `-0.62` | `-0.27` | `-0.70` | `-0.47` | `+0.71` | `-0.06` |
| `5x+d StratA` (`34`) | `-1.45` | `-0.91` | `+0.07` | `+1.51` | `+0.09` | `+1.85` | `+0.15` | `+0.11` |
| `5x+d StratB` (`74`) | `+0.47` | `+0.95` | `-0.00` | `-0.87` | `-1.50` | `-0.12` | `-0.76` | `+0.43` |
| `5x-d StratA` (`10`) | `-1.87` | `+0.59` | `-0.30` | `+1.56` | `-1.06` | `-0.40` | `+1.13` | `-0.68` |
| `5x-d StratB` (`21`) | `+1.13` | `+0.62` | `+1.75` | `-1.45` | `+0.59` | `+2.07` | `-1.77` | `+1.44` |
| `7x+d StratA` (`10`) | `-1.16` | `-0.70` | `-1.00` | `+1.37` | `-1.34` | `-0.41` | `+0.37` | `-0.55` |
| `7x+d StratB` (`6`) | `+1.84` | `-0.02` | `+1.59` | `-1.67` | `+0.01` | `+0.86` | `-0.79` | `+1.01` |
| `7x-d StratA` (`4`) | `+0.66` | `+0.66` | `+1.14` | `-0.80` | `+0.89` | `+0.20` | `-1.07` | `+0.72` |
| `7x-d StratB` (`42`) | `-0.99` | `+1.55` | `+0.27` | `+0.23` | `+1.30` | `-1.45` | `-2.37` | `-2.06` |
| **`3x±d ALL StratB` (`120`)** | **`-0.67`** | **`-0.04`** | **`-0.45`** | **`-0.22`** | **`-0.44`** | **`-0.67`** | **`+0.79`** | **`-0.38`** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum / Observable) |
| :--- | ---: | ---: | ---: | :--- |
| Disjoint $\mathcal{P}(\mathbf{v})$ | `88` | **`0`** | **`0`** | `3.30` (`7x-d StratB` / `O2_ETNCEq`) |
| Disjoint $\mathcal{G}(L, S)$ | `88` | **`0`** | **`0`** | `2.64` (`3x+d StratA` / `O6_CycHm`) |
| **Total Disjoint Matrix** | **`176`** | **`0`** | **`0`** | **`3.30`** |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{P}$) | `8` | **`0`** | **`0`** | **`1.16`** (`O8_RubEx`) |
| Pooled `3x±d ALL StratB` (`120` cycles, $\mathcal{G}$) | `8` | **`0`** | **`0`** | **`0.79`** (`O7_GZCurv`) |

---

## 5. Structural Synthesis & Historic `C500` Milestone Verdict (Elimination Filter Test `545`)

**Final Verdict: `[R]` ELIMINATED.**

1. **Collapse into the Exact Algebraic–Arithmetic–Carry Firewall (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`):** Every pillar of Stark Conjectures, Brumer–Stark Units, Equivariant Tamagawa Number Conjecture (ETNC), Gross–Zagier Heegner Heights, and Rubin–Stark Higher-Rank Elements—verified from exact first principles across `283 / 283` classical checks at `10^{-16}`–`10^{-13}` precision—collapses without remainder into the three-layer firewall:
   - **$2$-adic local layer (`[P1a]`):** Bijectivity of $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ locks every finite-level Stark regulator sum, Brumer–Stark Stickelberger weight ($k \cdot 2^k$), and non-commuting $2$-adic Stickelberger transfer trace ($3^k + 5^k$) identically across all odd $(q, d)$ (`25/25` bijections, `992/992` conjugacy checks).
   - **Prime-affine mod-$p$ layer (`[P1b]`):** Multiplicative dilation $\tau_d(x) = dx \pmod p$ enforces exact matrix similarity across all $d \not\equiv 0 \pmod p$ for directed, self-adjoint, AND $d$-covariant Brumer–Stark Stickelberger–Schreier operators (`10/10` primes `3x+1 == 3x-1 == 3x+5` on all `24` traces $\bmod p^3$ & SCC, while cleanly separating `5x+1`, `7x+1`, and Abelian `3x+p`).
   - **High-altitude bulk layer (`[P2a]`, `[P2b]`):** Channel A collapses onto exact $\mathrm{Geom}(1/2)$ Stark / ETNC / Stickelberger laws `(0.624398, 47/96, 3)` (isolating sticky `SyncVM3(0.25)` at `12.77σ–58.21σ`), while Channel B locks all six `3x±d` maps identically onto the $\alpha_3$-Sturmian manifold (`B1 = 0`, `B2 = 0`, `B3 = 0.056598`; $\max |t_A| = 1.62$, $\max |t_B| = 1.79$; crushing rate-matched `IID-Carry(a3)` at `76.40σ–162.93σ`).
2. **Global Primitive Cycle Null (`[P3]`, `[C]`, `[R]`):** Across the complete `413`-cycle primitive atlas (`M = 1,000` null draws/cycle), `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `20.30σ–72.51σ`) Stark / Brumer–Stark / Stickelberger / ETNC / Gross–Zagier / Rubin–Stark observables produce **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026` ($\max |Z|_{\mathcal{P}} = 3.30$, $\max |Z|_{\mathcal{G}} = 2.64$), with pooled `3x±d ALL StratB` (`120` cycles) strictly inside white noise ($\max |Z|_{\mathcal{P}} = 1.16$, $\max |Z|_{\mathcal{G}} = 0.79$).
3. **500-Continent Epistemic Boundary (`[H]`):** Special $L$-values at $s = 0, 1$, Stark/Brumer–Stark units, ETNC Tamagawa factors, and Gross–Zagier Heegner heights relate global arithmetic invariants (regulators, class groups, Néron–Tate heights) to multiplicative Euler products and Galois-equivariant Stickelberger elements, where each prime factor acts multiplicatively rather than through the inhomogeneous archimedean–$2$-adic cycle divisibility equation $(2^S - 3^L) \mid C(\mathbf{v}) \cdot d$. Across all `500` continents (`C1`–`C500`), every mechanism respecting the $2$-adic bijection `[P1a]`, prime-affine dilation `[P1b]`, and $\alpha_3$-Sturmian carry rigidity `[P2]` remains structurally blind to $d = +1$ versus $d \in \{-1, +5, \dots\}$ on both bulk trajectories and finite primitive cycles.
