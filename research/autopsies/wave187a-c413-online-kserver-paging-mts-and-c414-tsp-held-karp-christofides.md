# Wave 187A — C413 (Online $k$-Server, Paging/Caching & Metrical Task Systems) & C414 (Traveling Salesman Problem [TSP], Held–Karp Subtour LP, Christofides & Metric Tour Polytopes) (Tests 440–441)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #173`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C413` in `8.85 s`, `C414` in `15.42 s`).

---

# Wave 187A-A — Continent C413 (Test 440): Online $k$-Server, Paging / Caching (`LRU`, `FIFO`, `FWF`, Belady's `MIN`, `Marker`) & Metrical Task Systems (`WFA`, `DC`, `MTS`) on Collatz Request Streams & Metric Spaces

**Epistemic Tag Legend:** `[P]` = mathematically proved theorem; `[C]` = exact-arithmetic computational verification; `[R]` = refuted hypothesis / structural blindness barrier; `[H]` = heuristic observation.  
**Verdict:** **FAST-KILL BARRIER (`Test 440`, `0` LOC Lean)** — Eight exact structural theorems (`[P1a]`–`[P1c]`, `[P2a]`–`[P2c]`, `[P3a]`–`[P3b]`) completely characterize online/offline paging, Mattson LRU stack-distance spectra, metric $k$-server competitive ratios (`OPT`, `WFA`, `DC`, `Greedy`), and Metrical Task Systems (`MTS`) across Collatz modular cycles, $2$-adic valuation streams, high-altitude integer orbits, $2$-adic transition graphs $H_k^{(q,d)}$, Syracuse inverse trees $T_{q,d}^{\mathrm{comp}}(y_0)$, and a `350`-cycle stratified real-cycle atlas (`212` `3x+d` + `138` `5x+d`, $L \ge 5$). Every exact invariant either suffers complete $(q, d)$-rigidity / Kronecker blindness or collapses cleanly into the matched random-walk / combinatorial null (`max |Z_P(v)| = 1.111`, `max |Z_G(L,S)| = 1.649` in `3x+d` Stratum B, rotation invariance `1.998e-15` across `5,487` shifts).

---

## 1. Executive Summary

Continent **C413** probes Collatz dynamics through **Sleator–Tarjan competitive analysis**, **Belady's clairvoyant paging (`MIN/OPT`) vs deterministic (`LRU`, `FIFO`, `FWF`) and randomized (`Marker`) online caching**, **Mattson's LRU stack-distance distribution**, **Chrobak–Larmore Tree/Line Double Coverage (`DC`)**, **Koutsoupias–Papadimitriou Work-Function Algorithm (`WFA`)**, and **Borodin–Linial–Saks Metrical Task Systems (`MTS`)** across three orthogonal instruments:

1. **Instrument 1 — Paging / Caching Competitive Analysis & Mattson Stack-Distance Laws:**
   - **`[P1a]` Exact Periodic $D$-Cycle Belady-vs-Online & Randomized `Marker` Law:** On any simple periodic $D$-cycle ($D > k \ge 1$), including every periodic orbit of $f(x) = (3x+1)\cdot 2^{-1} \bmod p$, Belady's `MIN` executes exact alternating blocks of $(k-1)$ hits and $(D-k)$ faults per $(D-1)$ steps:
     $$\mathrm{OPT}_{\mathrm{per}}(T; D, k) = D + q(D-k) + \max(0, r - (k-1)) \quad (T - D = q(D-1) + r),$$
     yielding exact asymptotic competitive ratios $\rho_{\mathrm{LRU}} = \rho_{\mathrm{FIFO}} = \rho_{\mathrm{FWF}} = \frac{D-1}{D-k}$ (uniquely saturating Sleator–Tarjan's worst-case bound $k$ iff $D = k+1$) and exact Fiat–KLMSY randomized `Marker` ratio $\rho_{\mathrm{Marker}} = \frac{D-1}{k}(1 + H_k - H_{D-k})$ for $k < D < 2k$ (saturating $H_k$ at $D = k+1$) and $\frac{D-1}{D-k}$ for $D \ge 2k$. Verified with `0` discrepancies across `40` `(k, D)` pairs and `7` odd-prime modular Collatz cycles (`p = 7..29`) `[C]`.
   - **`[P1b]` Universal Four-Way Competitive-Ratio Separation on the $2$-Adic Collatz Valuation Stream $V_{q,d}(M)$:** For every odd $(q, d)$ and every $M > k \ge 2$, the capped valuation stream $V_{q,d}(M) = (\min(v_2(q(2n+1)+d), M))_{n \ge 0}$ is an exact cyclic shift of the universal $2$-adic ruler sequence $R_M(n) = \min(1 + v_2(n), M)$. Its exact Mattson stack-distance law ($P(1)=0$, $P(d)=2^{-(d-1)}$ for $2 \le d < M$, $P(M)=2^{-(M-2)}$) and exact $2^{k-1}$-length Fiat–KLMSY single-clean-page phase decomposition simultaneously realize **four distinct exact competitive ratios** independent of $M$ and $(q, d)$:
     $$\frac{\mathrm{LRU}}{\mathrm{OPT}} = 1 \;\;<\;\; \frac{\mathbb{E}[\mathrm{Marker}]}{\mathrm{OPT}} = H_k \;\;<\;\; \frac{\mathrm{FIFO}}{\mathrm{OPT}} = \frac{k+1}{2} \;\;<\;\; \frac{\mathrm{FWF}}{\mathrm{OPT}} = k \quad (\forall M > k \ge 2,\; \text{strict } \forall k \ge 4),$$
     where `LRU` achieves **exact clairvoyant optimality** ($\lambda_{\mathrm{OPT}} = \lambda_{\mathrm{LRU}} = 2^{-(k-1)}$), `Marker` saturates the exact harmonic bound $H_k$, `FIFO` enters an exact $2$-phase domino cascade ($1$ fault in odd phases, $k$ faults in even phases $\implies \lambda_{\mathrm{FIFO}} = (k+1)2^{-k}$), and `FWF` saturates Sleator–Tarjan's bound $k$. Verified with `0` discrepancies across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and `M = 4..8, k = 2..5` `[C]`, exposing a total $(q, d)$-rigidity barrier `[R]`.
   - **`[P1c]` / `[R]` High-Altitude Kronecker Top-Bit Lock vs Pseudorandom Lower-Bit/Mod-$p$/Orbit Mixing:** Along typical `1000`-bit trajectories ($T = 1000$ odd steps), top-$4$-bit paging streams of `3x+1`, `3x-1`, and `3x+5` collapse bit-for-bit onto `Kron(log2 3)` (`0/1000` diffs: `OPT = 399`, `LRU = FIFO = FWF = 1000`, ratio `2.506x`), and `5x+1` / `7x+1` collapse bit-for-bit onto `Kron(log2 5)` (`1.771x`) / `Kron(log2 7)` (`1.696x`), whereas bottom-$4$ odd residues (`mod 32`), `mod 17` reductions, and orbit valuations $\min(v_2, 6)$ match i.i.d. `Unif` and i.i.d. `Geom(1/2)` across all five maps (`LRU/OPT` on orbit valuations `1.39–1.56x` vs `1.52x` i.i.d., contrasting sharply with `1.000x` on the deterministic $2$-adic ruler) `[C][R]`.

2. **Instrument 2 — General-Metric $k$-Server (`OPT`, `WFA`, `DC`, `Greedy`) & `MTS` on Lines, $H_k^{(q,d)}$, and Inverse Trees:**
   - **`[P2a]` Exact Monotone-Drift $k$-Server Collapse & Absolute-Drift Ordering:** On any monotone real request sequence $r_0 \le r_1 \le \dots \le r_{T-1}$, all four algorithms satisfy $\mathrm{OPT}_k = \mathrm{WFA}_k = \mathrm{DC}_k = \mathrm{Greedy}_k = r_{T-1} - r_0$ (`0.00e+00` diff `[C]`). On noisy drifting log-altitude trajectories (`T = 300`, `1000`-bit seeds), `WFA/OPT` and `Greedy/OPT` collapse to `~1.005–1.075` while `DC/OPT` stays elevated (`1.20–1.33`) due to trailing-server drag on inward reversals; `2`-server compression $1 - \mathrm{OPT}_2/\mathrm{TV}$ is governed strictly by $|\log_2(q/4)|$ (`5x+1` `0.322` > `3x+1` `0.415` > `7x+1` `0.807`), and a `30`-seed `3x+1` ensemble (`OPT/TV = 0.9869`, `DC/OPT = 1.2786`, `WFA/OPT = 1.0085`, `Grd/OPT = 1.0074`) matches `50`-trial i.i.d. $\mathrm{Geom}(1/2)$ random walks (`0.9924`, `1.2701`, `1.0044`, `1.0041`) with zero `3x+1` anomaly `[C][R]`.
   - **`[P2b]` Universal $H_k^{(q,d)}$ Metric Isometry & Asymptotic $\{1, 2\}$-Uniform Collapse:** Lagarias–Bernstein conjugacy makes $(V_k, d_{H_k^{(q,d)}})$ isometric to $(V_k, d_{H_k^{\mathrm{univ}}})$ across all odd $(q, d)$ (`0` metric, `k`-server, and equivariant `MTS` discrepancies across all `5` maps at $k_{\mathrm{bit}} = 4, 5$ `[C]`). Universal dominating hubs $\{1, 1 + 2^{k-1}\}$ force $d_{H_k^{\mathrm{univ}}}(u, v) \in \{1, 2\}$ ($\mathrm{diam} = 2$), making even distance-blind `LRU` provably $2k$-competitive, while distance-$1$ pair fraction $\le \frac{2k}{2^{k-1}-1} \to 0$ (`0.7857` at $H_4 \to 0.5417$ at $H_5$) drives `WFA/OPT` down from `1.244x` ($H_4$) to `1.108x` ($H_5$) far below the $2k - 1 = 3$ bound `[P][C][R]`.
   - **`[P2c]` Exact Syracuse Inverse-Tree $k$-Server Rigidity:** The scaling map $\phi_d(x) = dx$ induces an exact tree-metric isometry $T_{q,1}^{\mathrm{comp}}(y_0) \cong T_{q,d}^{\mathrm{comp}}(dy_0)$, giving `0` discrepancies on `OPT`, `DC`, `WFA`, and `Greedy` across `3x+1(1)`, `3x-1(-1)`, and `3x+5(5)` for $k = 2, 3$ `[P][C][R]`.

3. **Instrument 3 — Stratified Real-Cycle Atlas (`212` `3x+d` + `138` `5x+d` Primitive Cycles, $|d| \le 199$, $L \ge 5$):**
   - **`[P3a]`–`[P3b]` Exact Rotation-Invariant Equivariant Encodings & Empty Negative Stratum A:** Every positive `3x+d` cycle with $d < 0$ satisfies $x_{\min} \ge |d|$ (`0/92` negative cycles in Stratum A vs `79/120` in Stratum B `[C]`). Across `5,487` non-trivial cyclic shifts of all `350` cycles, all `9` paging, $2$-server altitude-line, and $3$-state `MTS` observables achieve rotation error `1.998e-15` `[C]`.
   - **`[C]` / `[R]` Complete Stratified Null in `3x+d`:** In `3x+d` Stratum B ($N = 120$, where any hypothetical nontrivial `3x+1` cycle must reside), all `9` arrangement-sensitive observables sit squarely inside the null against both $\mathcal{P}(\mathbf{v})$ (`max |Z| = 1.111`) and $\mathcal{G}(L, S)$ (`max |Z| = 1.649`); `3x+d` Stratum A ($N = 92$) yields `max |Z_P| = 1.329`, `max |Z_G| = 1.037`; `5x+d` ($N = 138$) shows only weak sub-Bonferroni fluctuation (`max |Z_P| = 2.865 < 3.19` Bonferroni threshold across `36` family-stratum tests).

---

## 2. Proved Structural Theorems (`[P]`)

### Theorem Block `[P1]`: Periodic-Cycle, $2$-Adic Ruler, and High-Altitude Kronecker Paging Laws

- **`[P1a]` (Exact Periodic $D$-Cycle Belady-vs-Online & Randomized `Marker` Law):** Let $\sigma_D = (0, 1, \dots, D-1, 0, 1, \dots)$ be any simple periodic request sequence of period $D > k \ge 1$ (with infinite periodic lookahead).
  1. **Deterministic Online Collapse:** Every request after the $k$ cold-start misses is absent from the cache of `LRU`, `FIFO`, and `FWF`, so
     $$\mathrm{LRU}(\sigma_D, T, k) = \mathrm{FIFO}(\sigma_D, T, k) = \mathrm{FWF}(\sigma_D, T, k) = T.$$
  2. **Exact Belady `MIN` Fault Count:** For all $T \ge D$, writing $T - D = q(D-1) + r$ with $0 \le r < D - 1$,
     $$\mathrm{OPT}_{\mathrm{per}}(\sigma_D, T, k) = D + q(D - k) + \max(0, r - (k - 1)),$$
     yielding exact asymptotic fault rate $\frac{D - k}{D - 1}$ and deterministic competitive ratio
     $$\rho_{\mathrm{LRU}}(\sigma_D, k) = \rho_{\mathrm{FIFO}}(\sigma_D, k) = \rho_{\mathrm{FWF}}(\sigma_D, k) = \frac{D - 1}{D - k} = 1 + \frac{k - 1}{D - k},$$
     which attains Sleator–Tarjan's universal upper bound $k$ **if and only if** $D = k + 1$.
  3. **Exact Fiat–KLMSY `Marker` Competitive Ratio:** As $T \to \infty$,
     $$\rho_{\mathrm{Marker}}(\sigma_D, k) = \begin{cases} \dfrac{D - 1}{k}\left(1 + H_k - H_{D - k}\right) & \text{if } k < D < 2k, \\[6pt] \dfrac{D - 1}{D - k} & \text{if } D \ge 2k, \end{cases}$$
     which attains the randomized lower bound $H_k$ at $D = k + 1$ and matches $\rho_{\mathrm{LRU}}$ continuously at $D = 2k$.

  *Proof:*
  1. For `LRU`, the $k$ pages in cache are the $k < D$ immediately preceding residues, excluding $r_t = t \bmod D$; `FIFO` maintains the same sliding window of $k$ consecutive residues because every step faults; `FWF` starts each phase with $k < D$ consecutive distinct pages and flushes on the $(k+1)$-st distinct page.
  2. During $t \in [0, D-1]$, requests $0, \dots, k-1$ fill the cache, and for $t = k, \dots, D-1$ the cache holds $\{0, \dots, k-2, t-1\}$; page $t-1$ has next use $t-1+D > D+k-2$, so `MIN` evicts $t-1$ and loads $t$. Hence at $t = D$ (request $s = 0$), the cache has canonical form $C(s) = \{s, s+1, \dots, s+k-2, s-1\} \pmod D$ after $D$ faults. From $C(s)$ at request $s$: (i) the next $k-1$ requests $s, \dots, s+k-2$ are all hits; (ii) at request $s+k-1$, the distances to next use in $C(s)$ are $D-k$ (for $s-1$) through $D-1$ (for $s+k-2$), so `MIN` evicts $s+k-2$; (iii) for each subsequent $j = 1, \dots, D-k-1$, the page $s+k-2+j$ just loaded has next-use distance $D-1$, strictly exceeding all other cached pages ($\le D-1-j$), so `MIN` evicts it. After $k-1$ hits and $D-k$ faults (total $D-1$ steps), the cache is $\{s-1, s, \dots, s+k-3, s-2\} = C(s-1 \bmod D)$, closing the exact $(D-1)$-step induction.
  3. Each `Marker` phase consists of $k$ consecutive residues. When $D \ge 2k$, adjacent phases are disjoint, so every page is clean and `Marker` faults on $100\%$ of requests. When $k < D < 2k$, each phase begins with $c = D - k$ clean pages (not in the previous phase) followed by $s = k - c$ stale pages (from the previous phase). Just before the $j$-th stale page ($1 \le j \le k-c$) arrives, $k - j + 1$ previous-phase pages remain unmarked, of which exactly $c$ have been evicted uniformly at random (since each clean fault and each prior stale fault replaces an unmarked page, leaving $j-1$ marked stale pages and $c$ marked clean pages in cache). Thus the $j$-th stale page faults with exact probability $\frac{c}{k-j+1}$, giving expected faults per $k$-step phase $c + \sum_{j=1}^{k-c} \frac{c}{k-j+1} = c(1 + H_k - H_c)$. Dividing fault rate $\frac{c}{k}(1 + H_k - H_c)$ by $\frac{c}{D-1}$ yields the formula. $\square$

- **`[P1b]` (Universal Four-Way Competitive-Ratio Separation & Mattson Spectrum on $V_{q,d}(M)$):** For every odd $q, d \in \mathbb{Z}$ and integers $M > k \ge 2$, let $V_{q,d}(M) = (\min(v_2(q(2n+1)+d), M))_{n \ge 0}$.
  1. **Exact Cyclic-Shift Rigidity:** $V_{q,d}(M)$ is an exact cyclic shift of the $2^{M-1}$-periodic universal $2$-adic ruler sequence $R_M(n) = \min(1 + v_2(n), M)$. Hence every steady-state paging fault rate, competitive ratio, and Mattson stack-distance histogram is strictly invariant across all odd $(q, d)$.
  2. **Exact Mattson Stack-Distance Law:** In steady state,
     $$P(d_{\mathrm{stack}} = 1) = 0, \qquad P(d_{\mathrm{stack}} = d) = 2^{-(d-1)} \;\; (2 \le d \le M-1), \qquad P(d_{\mathrm{stack}} = M) = 2^{-(M-2)}.$$
  3. **Exact Four-Way Competitive-Ratio Separation:** In steady state (as $T \to \infty$), independently of $M > k$ and $(q, d)$:
     $$\lambda_{\mathrm{OPT}} = \lambda_{\mathrm{LRU}} = \frac{1}{2^{k-1}}, \quad \lambda_{\mathrm{Marker}} = \frac{H_k}{2^{k-1}}, \quad \lambda_{\mathrm{FIFO}} = \frac{k+1}{2^k}, \quad \lambda_{\mathrm{FWF}} = \frac{k}{2^{k-1}},$$
     yielding the exact simultaneous competitive-ratio ladder:
     $$\frac{\mathrm{LRU}}{\mathrm{OPT}} = 1 \;\;<\;\; \frac{\mathbb{E}[\mathrm{Marker}]}{\mathrm{OPT}} = H_k \;\;\le\;\; \frac{\mathrm{FIFO}}{\mathrm{OPT}} = \frac{k+1}{2} \;\;<\;\; \frac{\mathrm{FWF}}{\mathrm{OPT}} = k$$
     (with equality $H_k = \frac{k+1}{2}$ only at $k = 2$, and strict inequality for all $k \ge 3$).

  *Proof:*
  1. Because $q$ is odd, $v_2(q(2n+1)+d) = 1 + v_2(qn + \frac{q+d}{2}) = 1 + v_2(n + s_{q,d})$ where $s_{q,d} \equiv q^{-1}\frac{q+d}{2} \pmod{2^{M-1}}$, proving exact cyclic-shift equivalence to $R_M$.
  2. For $1 \le v \le M-2$, consecutive occurrences of $v$ in $R_M$ occur at $n \equiv 2^{v-1} \pmod{2^v}$; the open interval of length $2^v - 1$ between them contains every symbol in $\{1, \dots, v-1\}$ plus a single midpoint multiple of $2^v$ (value $\ge v+1$), giving exactly $v$ distinct intervening pages and $d_{\mathrm{stack}}(v) \equiv v + 1$ with density $2^{-v}$. Consecutive occurrences of $M-1$ (resp. $M$) have all $M-1$ other symbols intervening, giving $d_{\mathrm{stack}}(M-1) = d_{\mathrm{stack}}(M) = M$ with combined density $2^{-(M-1)} + 2^{-(M-1)} = 2^{-(M-2)}$. No adjacent indices share a value, so $P(1) = 0$.
  3. Partition $R_M$ into blocks $B_m = [m \cdot 2^{k-1}, (m+1) \cdot 2^{k-1})$. At $n = m \cdot 2^{k-1}$, $v_m := R_M(n) \ge k$; on the remaining $2^{k-1} - 1$ indices of $B_m$, the symbols cover **exactly** $\{1, \dots, k-1\}$ (with first arrival of $j \in \{1, \dots, k-1\}$ at offset $+2^{j-1}$). Moreover, $m$ and $m+1$ have opposite parities, so one of $v_m, v_{m+1}$ equals $k$ and the other is $\ge k+1$; hence $v_{m+1} \neq v_m$ always. Thus each $B_m$ is an **exact Fiat–KLMSY $k$-phase** whose unique clean page is $v_m$ (arriving first), followed by all $k-1$ stale pages $\{1, \dots, k-1\}$:
     - **OPT & LRU:** At every block start $n = m 2^{k-1}$, every $j \in \{1, \dots, k-1\}$ has next use $\le n + 2^{k-2}$, whereas any page $\ge k$ has next use $\ge n + 2^{k-1}$. Hence `MIN` keeps $\{1, \dots, k-1\}$ pinned forever and faults only on $v_m$ (rate $2^{-(k-1)}$). By (2), `LRU` hits iff $d_{\mathrm{stack}} \le k \iff R_M(n) \le k-1$, giving identical fault rate $\sum_{v \ge k} P(v) = 2^{-(k-1)}$.
     - **FWF:** Flushes at every block boundary $n = m 2^{k-1}$ and faults on all $k$ distinct pages $\{v_m, 1, \dots, k-1\}$ per block: rate $k \cdot 2^{-(k-1)}$, ratio $k$.
     - **Marker:** With $c = 1$ clean page arriving first and $k-1$ stale pages arriving in deterministic order (repeated visits to already-marked stale pages hit for free), the exact Fiat–KLMSY expectation is $1 + \sum_{j=1}^{k-1} \frac{1}{k-j+1} = H_k$ faults per $2^{k-1}$ steps: ratio $H_k$.
     - **FIFO:** Starting at $B_0$, the queue loads in first-arrival order $[v_0, 1, 2, \dots, k-1]$. In $B_1$, $v_1 \neq v_0$ faults and evicts head $v_0$, leaving $[1, 2, \dots, k-1, v_1]$, after which all $\{1, \dots, k-1\}$ hit (**`1` fault**). In $B_2$, $v_2 \neq v_1$ faults and evicts head `1`, giving $[2, \dots, k-1, v_1, v_2]$; then at offset $+1$, `1` faults and evicts `2`; inductively, at offset $+2^{j-1}$ ($1 \le j \le k-1$), `j` faults and evicts `j+1` (with `k-1` evicting `v_1`), and no loaded page reaches the head again during $B_2$ since only $k-1$ evictions follow `1`. Thus $B_2$ incurs **`k` faults** and restores the queue to $[v_2, 1, 2, \dots, k-1]$, closing an exact $2$-phase period of $1 + k$ faults per $2 \cdot 2^{k-1} = 2^k$ steps: $\lambda_{\mathrm{FIFO}} = (k+1)2^{-k}$, ratio $\frac{k+1}{2}$. $\square$

- **`[P1c]` (High-Altitude Kronecker Top-Bit Paging Rigidity):** Along any orbit with $x_t \gg |d|$ over $0 \le t < T$, the fractional log-altitude satisfies $u_{t+1} = \{\log_2 T_{q,d}(x_t)\} = \{u_t + \log_2 q\} + O(|d|/x_t)$. Hence every paging algorithm (`OPT`, `LRU`, `FIFO`, `FWF`, `Marker`) and Mattson stack-distance functional on top-$m$ bit-windows $\lfloor 2^m u_t \rfloor$ collapses onto the deterministic irrational Kronecker rotation $\{u_0 + t\log_2 q\}$ and is asymptotically independent of $d$. $\square$

---

### Theorem Block `[P2]`: General-Metric $k$-Server & Metrical Task System Rigidity

- **`[P2a]` (Exact Monotone-Drift $k$-Server Collapse):** On $(\mathbb{R}, |\cdot|)$ with all $k$ servers initially at $r_0$, if $r_0 \le r_1 \le \dots \le r_{T-1}$ (or symmetrically non-increasing), then
  $$\mathrm{OPT}_k = \mathrm{WFA}_k = \mathrm{DC}_k = \mathrm{Greedy}_k = r_{T-1} - r_0.$$
  *Proof:* Any valid schedule moves some server from $r_0$ to $r_{T-1}$, so $\mathrm{OPT}_k \ge r_{T-1} - r_0$, achieved by moving one server monotonically along $r_0 \to \dots \to r_{T-1}$. Both `Greedy` and `DC` see every $r_t \ge r_{t-1}$ weakly to the right of all servers and move only the rightmost server. For `WFA`, induction shows $w_{t-1}(C) = \sum_{x \in C} |x - r_0|$ for all $C$ with $\max(C) \ge r_{t-1}$, so from $C_{t-1} = \{r_0, \dots, r_0, r_{t-1}\}$, moving $r_{t-1} \to r_t$ scores $(r_t - r_0) + (r_t - r_{t-1})$, strictly beating moving $r_0 \to r_t$ which scores $(r_{t-1} - r_0) + 2(r_t - r_0)$ whenever $r_{t-1} > r_0$. $\square$

- **`[P2b]` ($2$-Adic Graph $H_k^{(q,d)}$ Metric Isometry, Diameter-$2$ Squeeze & Uniform-Metric Limit):** For every $k \ge 3$ and all odd $q, d$:
  1. **Exact $(q, d)$-Isometry:** The Lagarias–Bernstein $2$-adic parity bijection $Q_{q,d}: (\mathbb{Z}/2^k\mathbb{Z})^\times \to (\mathbb{Z}/2^k\mathbb{Z})^\times$ is an exact graph-metric isometry $(V_k, d_{H_k^{(q,d)}}) \cong (V_k, d_{H_k^{\mathrm{univ}}})$. Hence `OPT_k`, `WFA_k`, `Greedy_k`, `LRU_k`, and equivariant `MTS-OPT`/`MTS-WFA` are bit-for-bit identical across all odd $(q, d)$.
  2. **Diameter-$2$ $\{1, 2\}$-Metric Squeeze:** Because the universal hubs $\{1, 1 + 2^{k-1}\}$ are adjacent to every vertex of $H_k^{\mathrm{univ}}$, $d_{H_k^{\mathrm{univ}}}(u, v) \in \{1, 2\}$ for all $u \neq v$. Consequently $d_{\mathrm{unif}} \le d_{H_k^{\mathrm{univ}}} \le 2 d_{\mathrm{unif}}$, so even distance-blind paging `LRU` is unconditionally $2k$-competitive on $H_k^{\mathrm{univ}}$ (never unbounded).
  3. **Asymptotic Uniform-Metric Limit:** Since $|E_U(H_k^{\mathrm{univ}})| \le k \cdot 2^{k-1}$, the fraction of vertex pairs at distance $1$ is at most $\frac{2k}{2^{k-1}-1} \to 0$ exponentially in $k$; hence $(V_k, \frac{1}{2} d_{H_k^{\mathrm{univ}}})$ converges in pair-density to the uniform metric, compressing typical `WFA` ratios far below $2k - 1$. $\square$

- **`[P2c]` (Exact Syracuse Inverse-Tree $k$-Server Rigidity):** For every odd $q \ge 3$, odd $d \neq 0$, and root $y_0$, $\phi_d(x) = dx$ is a rooted graph-metric isometry $T_{q,1}^{\mathrm{comp}}(y_0) \xrightarrow{\sim} T_{q,d}^{\mathrm{comp}}(dy_0)$. Therefore `OPT_k`, Chrobak–Larmore tree `DC_k` ($\le k \cdot \mathrm{OPT}_k$), `WFA_k` ($\le (2k-1) \cdot \mathrm{OPT}_k$), and `Greedy_k` are bit-for-bit identical across `3x+1(1)`, `3x-1(-1)`, and `3x+5(5)`. $\square$

---

### Theorem Block `[P3]`: Real-Cycle Stratification & Equivariant Rotation Invariance

- **`[P3a]` (Empty Negative Stratum A for `3x+d`):** Every positive odd cycle of $T_{3,d}$ with $d < 0$ satisfies $x_{\min} \ge |d|$.
  *Proof:* At $x_{\min} > 0$, $x_{\min} \le T_{3,d}(x_{\min}) = (3x_{\min}+d)/2^{v_0} \le (3x_{\min}+d)/2 \implies x_{\min} \ge -d = |d|$. $\square$

- **`[P3b]` (Exact Equivariant Argmin-Altitude Averaging):** For any parity vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with $\sum v_t = S$, the periodic cumulative altitude $H_t = \sum_{j=0}^{t-1}(L v_j - S)$ transforms by a global vertical shift under cyclic rotation $\mathbf{v} \mapsto \mathrm{rot}_r(\mathbf{v})$. Therefore the argmin set $M(\mathbf{v}) = \arg\min_{0 \le t < L} H_t$ transforms equivariantly, and averaging any trajectory-based $k$-server functional over all starting rotations $r \in M(\mathbf{v})$ (and paging/`MTS` functionals over all $L$ shifts) guarantees exact cyclic rotation invariance. $\square$

---

## 3. Exact-Arithmetic Computational Results (`[C]`)

### 3.1 Mandatory Self-Test Verification (`0` Failures Across `1,500+` Randomized Instances)

| Suite | Self-Test | Cases | Discrepancies / Violations |
|---|---|---:|---:|
| `inst1_paging` | Belady `MIN` vs Brute-Force Offline Paging DP ($U \le 8, T \le 24$) | `200` | **`0`** |
| `inst1_paging` | Sleator–Tarjan `LRU`/`FIFO`/`FWF` $\le k \cdot \mathrm{OPT}$ | `200` | **`0` / `0` / `0`** |
| `inst1_paging` | Fiat–KLMSY $\mathbb{E}[\mathrm{Marker}] \le 2 H_k \cdot \mathrm{OPT}$ (`200` trials/case) | `200` | **`0`** |
| `inst1_paging` | Mattson Stack-Distance Identity ($\forall k \in \{1..U\}$) | `200` | **`0`** |
| `inst2_kserver` | Metric $k$-Server `OPT` DP vs Brute-Force $k^T$ Search ($k \in \{2,3\}$) | `100` | **`0`** |
| `inst2_kserver` | `WFA` $\le (2k-1)\cdot\mathrm{OPT}$ (general graphs, trees, continuous lines) | `600` | **`0`** |
| `inst2_kserver` | Chrobak–Larmore Tree `DC` $\le k \cdot \mathrm{OPT}$ (`0` additive const) | `200` | **`0`** |
| `inst2_kserver` | Continuous 1D Line `DC` $\le 2 \cdot \mathrm{OPT}$ | `200` | **`0`** |
| `inst2_kserver` | Exact $O(T^2)$ Line `2`-Server vs Full $\binom{N+1}{2}$ DP (`OPT` / `WFA`) | `100` | **`0` / `0`** |
| `inst2_kserver` | Borodin–Linial–Saks `MTS-WFA` $\le (2N-1)\cdot\mathrm{MTS-OPT}$ | `200` | **`0`** |

### 3.2 Instrument 1 — Paging & Caching Results (`[C]`, `[R]`)

#### (a) Periodic $D$-Cycle Law (`[P1a]`, `T = 12,000`, `burn = 2,000`, `300` Marker Trials)
- Exact periodic-lookahead Belady formula matched with **`0` discrepancies across all `40` pairs** $(k, D) \in \{2..6\} \times \{k+1..k+8\}$ and **`0` discrepancies across all `7` odd-prime modular Collatz cycles** $f(x) = (3x+1)\cdot 2^{-1} \bmod p$ ($p \in \{7, 11, 13, 17, 19, 23, 29\}$, cycle lengths $D \in \{6, 10, 4, 16, 3, 11, 7\}$).
- Max `Marker` Monte Carlo error across all `10` `(k, D)` regimes: **`0.0015`** (e.g., `(k=2, D=3)`: `OPT = 0.50000`, `LRU/OPT = 2.0000`, `Marker/OPT = 1.4993` vs $H_2 = 1.5000$; `(k=5, D=6)`: `OPT = 0.20000`, `LRU/OPT = 5.0000`, `Marker/OPT = 2.2818` vs $H_5 = 2.2833$; `(k=3, D=5)`: `Marker/OPT = 1.7777` vs $\frac{4}{3}(1 + H_3 - H_2) = \frac{16}{9} = 1.7778$).

#### (b) $2$-Adic Ruler Valuation Stream $V_{q,d}(M)$ vs i.i.d. $\mathrm{Geom}(1/2)$ (`[P1b]`, `M = 6`, `T = 16,384`, `burn = 2,048`)

| Cache $k$ | `OPT` ($2^{-(k-1)}$) | `LRU/OPT` (th `1`) | `Mk/OPT` (th $H_k$) | `FIFO/OPT` (th $\frac{k+1}{2}$) | `FWF/OPT` (th $k$) | i.i.d. `Geom` `OPT` | i.i.d. `LRU/OPT` | i.i.d. `FIFO/OPT` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `0.50000` | `1.0000` | `1.4998` (`1.5000`) | `1.5000` (`1.5000`) | `2.0000` (`2`) | `0.29632` | `1.3282` | `1.4115` |
| `3` | `0.25000` | `1.0000` | `1.8335` (`1.8333`) | `2.0000` (`2.0000`) | `3.0000` (`3`) | `0.14181` | `1.5081` | `1.7841` |
| `4` | `0.12500` | `1.0000` | `2.0854` (`2.0833`) | `2.5000` (`2.5000`) | `4.0000` (`4`) | `0.06383` | `1.5978` | `2.2033` |
| `5` | `0.06250` | `1.0000` | `2.2854` (`2.2833`) | `3.0000` (`3.0000`) | `5.0000` (`5`) | `0.02260` | `1.7130` | `2.7130` |

- **5-Map $(q, d)$-Invariance (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):** **`0`** steady-state discrepancies across `OPT`/`LRU`/`FIFO`/`FWF` and **`0`** bit-exact discrepancies on the Mattson stack-distance histogram (`d = 1..6`: `0.000000, 0.500000, 0.250000, 0.125000, 0.062500, 0.062500`, max error `0.00e+00`) `[C][R]`.
- Verified $M$-independence of `LRU/OPT = 1.0000`, `FIFO/OPT = (k+1)/2`, and `FWF/OPT = k` across all `M = 4, 5, 6, 7, 8` and `k = 2, 3, 4` (`0` discrepancies) `[C]`.

#### (c) Long `1000`-Bit Integer Collatz Trajectories (`T = 1000` Odd Steps, `[P1c]`)

| Stream Type (`U, k`) | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `7x+1` | Matched Null |
|---|---:|---:|---:|---:|---:|---:|
| Top-4 bits (`16, 8`) `OPT / LRU` | `399 / 1000` (`2.506x`) | `399 / 1000` (`2.506x`) | `399 / 1000` (`2.506x`) | `310 / 549` (`1.771x`) | `349 / 592` (`1.696x`) | `Kron(log2 3)`: `399 / 1000` (`0` diffs!) |
| Bottom-4 odd (`16, 8`) `LRU/OPT` | `2.030x` (`d̄=8.61`) | `1.918x` (`8.62`) | `1.969x` (`8.61`) | `1.925x` (`8.73`) | `2.026x` (`8.83`) | `iid Unif(16)`: `2.031x` (`8.49`) |
| `mod 17` orbit (`17, 8`) `LRU/OPT` | `1.905x` (`d̄=9.19`) | `1.897x` (`9.21`) | `1.854x` (`9.07`) | `1.899x` (`9.17`) | `1.911x` (`9.46`) | `iid Unif(17)`: `1.932x` (`9.26`) |
| Orbit $\min(v_2, 6)$ (`6, 3`) `LRU/OPT` | `1.393x` (`d̄=2.39`) | `1.456x` (`2.41`) | `1.556x` (`2.51`) | `1.451x` (`2.40`) | `1.497x` (`2.44`) | `iid Geom(1/2)`: `1.522x` (`2.51`) |

- **Bit-exact high-altitude Kronecker collapse:** `diffs(3x+1 vs 3x-1) = 0`, `diffs(3x+1 vs 3x+5) = 0`, `diffs(3x+1 vs Kron(log2 3)) = 0` over all `1,000` steps; similarly `5x+1` matches `Kron(log2 5)` (`310/549`) and `7x+1` matches `Kron(log2 7)` (`349/592`) bit-for-bit `[C][R]`.
- On classic low-seed orbits (`mod 17, k = 4`), `3x+1` (`x_0 = 63728127`, `357` odd steps) yields `LRU/OPT = 1.406x` (`d̄ = 8.96`), matching `3x+5` (`x_0 = 187`, `1.353x`, `d̄ = 10.46`), whereas `3x-1` (`x_0 = 27`) collapses into its small `17`-cycle (`3` distinct residues mod `17` $\le k = 4 \implies$ `OPT = LRU = 3`, `1.000x`, trivial cycle detection `[R]`).

---

### 3.3 Instrument 2 — Metric $k$-Server & `MTS` Results (`[C]`, `[R]`)

#### (a) 1D Log-Altitude Line `2`-Server (`T = 300`, `[P2a]`)
- Pure monotone drift (`T = 100`): `OPT = WFA = DC = Greedy = TV = 79.9281` (**max diff `0.00e+00`**) `[C]`.

| Trajectory / Ensemble | `TV` | `OPT_2` | `OPT/TV` | `DC/OPT` | `WFA/OPT` | `Greedy/OPT` |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` `30`-seed mean (`1000`-bit) | `295.56` | `291.96` | `0.9869` | `1.2786` | `1.0085` | `1.0074` |
| `RW Geom(1/2) q=3` (`50`-trial mean) | `299.79` | `297.59` | `0.9924` | `1.2701` | `1.0044` | `1.0041` |
| `5x+1` (`1000`-bit seed) / `RW q=5` (`50`-tr) | `344.69` / `342.85` | `322.22` / `317.57` | `0.9348` / `0.9276` | `1.3225` / `1.3297` | `1.0634` / `1.0753` | `1.0634` / `1.0700` |
| `7x+1` (`1000`-bit seed) / `RW q=7` (`50`-tr) | `448.53` / `415.70` | `448.10` / `412.74` | `0.9991` / `0.9930` | `1.2550` / `1.2014` | `1.0000` / `1.0051` | `1.0000` / `1.0045` |
| `3x+1` classic `x_0 = 63728127` (`358` steps) | `269.38` | `248.62` | `0.9229` | `1.2963` | `1.1225` | `1.0684` |
| `3x+1` classic `x_0 = 837799` (`197` steps) | `153.26` | `143.16` | `0.9342` | `1.2522` | `1.0631` | `1.0618` |

*(Remark: `5x+1` has the smallest absolute drift $|\log_2(5/4)| = 0.322 < |\log_2(3/4)| = 0.415 < |\log_2(7/4)| = 0.807$, explaining why `5x+1` shows the largest `2`-server compression `1 - OPT/TV ≈ 7%`, identically replicated by its `RW Geom(1/2)` null `[C][R]`.)*

#### (b) $2$-Adic Syracuse Graphs $H_k^{(q,d)}$ & Syracuse Inverse Trees $T_{q,d}^{\mathrm{comp}}(y_0)$ (`[P2b]`, `[P2c]`, `T = 200`)

| Metric Space | Parameters | `OPT` | `WFA` (ratio / bound) | `DC` (ratio / bound) | `Greedy` (ratio) | Invariance Diffs |
|---|---|---:|---:|---:|---:|---:|
| $H_4^{(q,d)}$ (`5` maps) | `N=8, |E_U|=22, d1=0.7857`, $k=2$ | `123` | `153` (`1.244x` / `3x`) | — | `156` (`1.268x`) | **`0` / 5 maps** |
| $H_4^{(q,d)}$ (`5` maps) | `N=8, diam=2`, $k=3$ | `86` | `121` (`1.407x` / `5x`) | — | `152` (`1.767x`) | **`0` / 5 maps** |
| $H_4^{(q,d)}$ `MTS` (`5` maps) | `N=8` states | `185` | `252` (`1.362x` / `15x`) | — | — | **`0` / 5 maps** |
| $H_5^{(q,d)}$ (`5` maps) | `N=16, |E_U|=65, d1=0.5417`, $k=2$ | `186` | `206` (`1.108x` / `3x`) | — | `214` (`1.151x`) | **`0` / 5 maps** |
| $H_5^{(q,d)}$ `MTS` (`5` maps) | `N=16` states | `204` | `287` (`1.407x` / `31x`) | — | — | **`0` / 5 maps** |
| $T_{3,d}^{\mathrm{comp}}(d)$ (`d=1,-1,5`) | `N=16, diam=8`, $k=2$ | `451` | `503` (`1.115x` / `3x`) | `644` (`1.428x` / `2x`) | `485` (`1.075x`) | **`0` / 3 maps** |
| $T_{3,d}^{\mathrm{comp}}(d)$ (`d=1,-1,5`) | `N=16, diam=8`, $k=3$ | `282` | `354` (`1.255x` / `5x`) | `522` (`1.851x` / `3x`) | `364` (`1.291x`) | **`0` / 3 maps** |
| $T_{5,1}^{\mathrm{comp}}(1)$ / $T_{7,1}^{\mathrm{comp}}(1)$ | `N=16`, $k=2$ | `468` / `457` | `1.188x` / `1.206x` | `1.361x` / `1.492x` | `1.094x` / `1.352x` | exact tree |

---

### 3.4 Instrument 3 — Stratified Real-Cycle Atlas (`[C]`, `[R]`)

Enumerating all primitive positive odd cycles with $|d| \le 199$, $q \nmid d$, $L \ge 5$, $x_{\min} \le 30{,}000$ yields **`350` primitive cycles**:
- **`3x+d`:** `N = 212` (**Stratum A** $x_{\min} < |d|$: `92` [`0` with $d < 0$, verifying `[P3a]`]; **Stratum B** $x_{\min} \ge |d|$: `120` [`79` with $d < 0$]).
- **`5x+d`:** `N = 138` (Stratum A: `43`; Stratum B: `95`).
- **Rotation-invariance audit:** Across all **`5,487` non-trivial cyclic shifts** of all `350` cycles, maximum discrepancy across all `9` observables is **`1.998e-15`** (`< 1e-13`).

#### `3x+d` Stratum B ($x_{\min} \ge |d|$, $N = 120$, `M_null = 100`) — Target Regime for Any Nontrivial `3x+1` Cycle

| Observable | Real Mean | $\mathcal{P}(\mathbf{v})$ Mean | $Z_{\mathrm{Stouffer}}(\mathcal{P})$ `[nd]` | $\mathcal{G}(L, S)$ Mean | $Z_{\mathrm{Stouffer}}(\mathcal{G})$ `[nd]` |
|---|---:|---:|---:|---:|---:|
| `lru_opt_v1` (capped val, $k=2$) | `1.2338` | `1.2554` | `-0.603` `[97]` | `1.2745` | `-1.174` `[116]` |
| `lru_opt_2g` ($2$-gram, $k=2$) | `1.4315` | `1.4253` | `+0.850` `[114]` | `1.4091` | `+1.649` `[119]` |
| `mattson_2g` (stack dist $\bar{d}$) | `3.8705` | `3.8856` | `-0.656` `[117]` | `3.9428` | `-1.067` `[120]` |
| `phase_rate_2g` (Fiat–KLMSY rate) | `0.3894` | `0.3889` | `+0.036` `[111]` | `0.3919` | `-0.298` `[119]` |
| `opt2_tv` ($\mathrm{OPT}_2/\mathrm{TV}$) | `0.7854` | `0.7861` | `-0.437` `[114]` | `0.7856` | `+0.017` `[119]` |
| `dc2_opt2` ($\mathrm{DC}_2/\mathrm{OPT}_2$) | `1.3524` | `1.3381` | `+0.947` `[114]` | `1.3355` | `+1.071` `[119]` |
| `wfa2_opt2` ($\mathrm{WFA}_2/\mathrm{OPT}_2$) | `1.0850` | `1.0934` | `-1.111` `[112]` | `1.0934` | `-0.925` `[116]` |
| `greedy2_opt2` ($\mathrm{Grd}_2/\mathrm{OPT}_2$) | `1.0598` | `1.0655` | `-0.282` `[108]` | `1.0646` | `-0.212` `[116]` |
| `mts_wfa_opt` ($3$-state `MTS`) | `1.3675` | `1.3613` | `+0.451` `[116]` | `1.3622` | `+0.203` `[119]` |

- **Cross-Stratum Summary (`9` Observables $\times$ `2` Nulls):**
  - `3x+d` Stratum A ($N = 92$): `max |Z_P(v)| = 1.329`, `max |Z_G(L,S)| = 1.037`.
  - `3x+d` Stratum B ($N = 120$): **`max |Z_P(v)| = 1.111`**, **`max |Z_G(L,S)| = 1.649`** (complete null `[R]`).
  - `3x+d` ALL ($N = 212$): `max |Z_P(v)| = 1.161`, `max |Z_G(L,S)| = 1.418`.
  - `5x+d` Stratum A ($N = 43$): `max |Z_P(v)| = 0.976`, `max |Z_G(L,S)| = 1.536`.
  - `5x+d` Stratum B ($N = 95$): `max |Z_P(v)| = 2.865` (`phase_rate_2g`), `max |Z_G(L,S)| = 2.599` (`lru_opt_2g`) — below the Bonferroni $\alpha = 0.05$ threshold (`3.19` across `36` stratum-observable tests) and absent in `3x+d` (`+0.036`, `+1.649`) `[C][R]`.

---

## 4. Refutations, Elimination Barrier (`Test 440`) & Why Online Competitive Analysis Cannot Separate `3x+1` (`[R]`)

1. **`[R1]` Total $(q, d)$-Invariance of $2$-Adic Streams, Graphs, and Inverse Trees:** Every paging, Mattson stack-distance, $k$-server, and `MTS` invariant on $V_{q,d}(M)$ (`[P1b]`), $H_k^{(q,d)}$ (`[P2b]`), and $T_{q,d}^{\mathrm{comp}}(y_0)$ (`[P2c]`) is **bit-for-bit identical** across `3x+1`, `3x-1` (cycles `5, 17`), and `3x+5` (cycle `187`) — and on $V_{q,d}(M)$ and $H_k^{(q,d)}$, identical even across divergent `5x+1` and `7x+1`.
2. **`[R2]` High-Altitude Kronecker & Random-Walk Blindness:** On long trajectories, top-bit paging collapses identically onto the $d$-blind irrational rotation `Kron(log2 q)` (`0/1000` diffs `[P1c]`), while bottom-bit, mod-$p$, orbit-valuation paging, and 1D log-altitude $k$-server metrics (`OPT/TV`, `DC/OPT`, `WFA/OPT`, `Greedy/OPT`) match i.i.d. `Unif` / `Geom(1/2)` random walks governed solely by $|\log_2(q/4)|$, carrying zero `3x+1`-specific obstruction (`30`-seed `3x+1` vs `50`-trial `RW q=3`).
3. **`[R3]` Complete Real-Cycle Stratified Null (`Test 440`):** Across `212` primitive `3x+d` cycles (`120` in Stratum B), neither steady-state paging competitive ratios, Mattson stack distance, Fiat–KLMSY phase rates, exact `2`-server altitude-line ratios (`OPT/TV`, `DC/OPT`, `WFA/OPT`, `Greedy/OPT`), nor `3`-state `MTS` work-function costs distinguish real integer cycles from random permutations $\mathcal{P}(\mathbf{v})$ or geometric compositions $\mathcal{G}(L, S)$ (`max |Z| = 1.649`).
4. **Conclusion (`0` LOC Lean):** Online $k$-server, paging/caching competitive analysis, Mattson stack-distance laws, and Metrical Task Systems yield sharp, clean exact theorems (`[P1a]`–`[P3b]`) — notably the simultaneous four-way competitive-ratio ladder `1 < H_k <= (k+1)/2 < k` on the $2$-adic Collatz valuation stream — but fail the 5-control kill switch completely and are logged as **Elimination Filter `Test 440`** with `0` lines of Lean formalization.

---

## 5. Reproducibility & Verification Summary

- **Suite:** Three standalone C11 modules (`inst1_paging.c`, `inst2_kserver.c`, `inst3_cycle_atlas.c`) orchestrated by `replay.sh`.
- **Compilation:** `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings, `0` errors).
- **Execution Limits:** Every binary executed inside `ulimit -v 240000` and `timeout 12s`.
- **Replay Result:** Full compile + `1,500+` deterministic self-tests + all three instruments completed with **`EXIT 0` in `8.87 s`**.

---

# Wave 187A-B — Continent C414 (Elimination Filter Test 441): Traveling Salesman Problem (TSP), Held–Karp Subtour-Elimination LP, 1-Tree Lagrangian Dual, Christofides–Serdyukov Algorithm & Metric Tour Polytopes on Collatz Graphs & Point Clouds

> **Epistemic Tags:** `[P]` Proved mathematical theorem; `[C]` Exact computational certification (deterministic C11 suite compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` self-test mismatches, exact primal-dual LP certificates); `[R]` Refuted hypothesis / negative barrier; `[H]` Open conjecture / unproved asymptotic pattern.
> **Verdict:** **FAST-KILLED / NEGATIVE BARRIER PROVED (`0` LOC Lean).** Across $2$-adic Syracuse graphs, $2$-adic ultrametric spaces, multi-valuation odd-prime Schreier graphs, Terras inverse trees, $2$-adic Euclidean parity clouds, and a stratified atlas of `290` real primitive cycles ($L \ge 5$), symmetric metric TSP, directed Asymmetric TSP (ATSP), Held–Karp Subtour-Elimination LP relaxations, $1$-tree Lagrangian duals, exact Edmonds-Blossom Christofides–Serdyukov tours, and Beardwood–Halton–Hammersley (BHH) tour constants either collapse identically across `3x+1`, `3x-1`, and `3x+5` by exact algebraic/isometric conjugacies, satisfy exact closed-form zero-integrality-gap laws ($\mathrm{IG}_{\mathrm{HK}} \equiv 1$) on trees and all finite ultrametrics, obey a $d$-independent Hall cycle-cover deficiency theorem on sparse directed prime Schreier graphs, exhibit strictly positive but non-separating Held–Karp integrality gaps on Schreier ATSP and Euclidean parity/phase-portrait clouds, or collapse to a complete Stratum B null (`max |t| = 1.13`) once the Stratum A ($x_{\min} < |d|$) confounder is separated.

---

## 1. Executive Summary

Continent `C414` (`Test 441`) probes Collatz dynamics through the exact polyhedral and combinatorial geometry of Hamiltonian tours and the Subtour Elimination Polytope (SEP):
- **Exact Metric TSP & Asymmetric TSP (ATSP):** $\mathrm{OPT}_{\mathrm{TSP}}(V, d)$ and $\mathrm{OPT}_{\mathrm{ATSP}}(V, d)$ via exact $O(n^2 2^n)$ Held–Karp dynamic programming ($n \le 18$), exact Path-TSP DP ($n \le 16$), certified Warnsdorff Hamiltonian cycle verification, and multi-start 2-opt / Or-opt-1 upper bounds for larger $n \le 256$.
- **Exact Held–Karp Subtour-Elimination LP Relaxation & $1$-Tree Lagrangian Dual:**
  $$\mathrm{HK}(V, d) = \min \Big\{ \sum_e d_e x_e \;\Big|\; x(\delta(v)) = 2,\; x(\delta(S)) \ge 2\;(\emptyset \subsetneq S \subsetneq V),\; 0 \le x_e \le 1 \Big\} = \max_{\pi \in \mathbb{R}^n} \Big( \mathrm{1Tree}(d^\pi) + 2\sum_v \pi_v \Big)$$
  and its directed ATSP counterpart $\mathrm{HK}_{\mathrm{ATSP}}(V, d)$ ($\sum_v x_{uv} = \sum_u x_{uv} = 1$, $x(\delta^+(S)) \ge 1$, $x \ge 0$), solved to machine precision via exact cutting-plane Dual Simplex with Stoer–Wagner undirected / Edmonds–Karp directed global min-cut separation, testing the $4/3$ Held–Karp integrality gap conjecture ($\mathrm{IG}_{\mathrm{HK}} = \mathrm{OPT} / \mathrm{HK}$) on Collatz metric spaces.
- **Exact Christofides–Serdyukov Algorithm & BHH Constant:** Prim MST + exact $O(V^3)$ Edmonds Weighted Blossom minimum-weight perfect matching (`MWPM`) on odd-degree MST vertices + Hierholzer Euler tour shortcutting, measuring $\mathrm{CHR} / \mathrm{OPT} \in [1, 3/2]$ and the 2D Euclidean BHH constant $\beta_N = L_{\mathrm{TSP}} / \sqrt{N}$ ($\beta_{\mathrm{BHH}} \approx 0.7124$ for uniform planar points).

Five exact structural theorems (`[P1]`–`[P5]`) and four certified C11 binaries (end-to-end replay `15.04 s`, `EXIT 0`, every binary inside `ulimit -v 240000` and `timeout 12s`, `0` verification errors) establish the **TSP & Tour-Polytope Barrier**:

| Block | Tag | Core Structural Result | Exact Computational Certification `[C]` |
|---|---|---|---|
| **P1a–d** | `[P][C]` | **Universal $2$-Adic Syracuse Conjugacy, Hub-Induced Christofides Degradation, & Exact Ultrametric TSP Law:** $H_k^{(q,d)} \cong H_k^{\mathrm{univ}}$ locks all symmetric TSP, ATSP, Held–Karp LP, and Christofides invariants bit-for-bit across all odd $(q,d)$. $U(H_k^{\mathrm{univ}})$ is Hamiltonian for $k = 3..8$ ($\mathrm{OPT} = \mathrm{HK} = 2^{k-1}$, $\mathrm{IG}_{\mathrm{HK}} = 1$), while its universal hub star MST pushes Christofides toward the $3/2$ worst case (`CHR/OPT = 1.4219` at $k = 8$). Hub-puncturing creates a $2$-vertex separator $\{7, 13\}$ splitting $\widetilde{H}_4^{\mathrm{univ}}$ into $3$ components ($\mathrm{OPT} = \mathrm{HK} = 7 > 6$) and forces out-degree $0$ at $z = 3$ in directed $\vec{\widetilde{H}}_k^{\mathrm{univ}}$ for all $k \ge 4$. On **every** finite ultrametric space $(X, d)$, exact layer-cake duality proves $\mathrm{OPT}_{\mathrm{TSP}} = \mathrm{HK} = \sum_\ell (r_\ell - r_{\ell-1}) c(\ell) = \mathrm{MST} + \mathrm{diam}$ and $\mathrm{IG}_{\mathrm{HK}} \equiv 1$; specifically on $(V_k, d_2)$, $\mathrm{OPT}_{\mathrm{TSP}} = \mathrm{HK} = k/2$, $\mathrm{MST} = \mathrm{PathTSP} = (k-1)/2$, invariant under every $2$-adic isometry $\Phi_{q,d}$. | `0/30` exact Lagarias–Bernstein bijection diffs ($k = 3..8$, `5` maps); `6/6` certified $U(H_k)$ Ham cycles; `4/4` directed $\vec{H}_k$ Ham cycles ($k = 3..6$); `0` errors on `[P1c]` across $V_k$ ($k = 3..8$), `50` random subsets, and `200` $\Phi_{q,d}$ isometries. |
| **P2a–c** | `[P][C][R]` | **Prime Schreier Scaling Isomorphism, Exact Hall Cycle-Cover Deficiency Law, & Positive ATSP Gaps:** For all primes $p \nmid d$, $\psi_d(x) = dx \bmod p$ locks all symmetric TSP and directed ATSP invariants bit-for-bit across `3x+1, 3x-1, 3x+5`. On sparse directed $\vec{\mathcal{S}}_p^{(q,d)}(2)$ ($p \nmid qd(q-2)(q-4)$), exact doubling-cycle surgery proves maximum cycle-cover size $\nu = p - 1 \iff (q-4)(q-2)^{-1} \in \langle 2 \rangle \subset \mathbb{F}_p^\times$ (for `3x+d`: iff $2 \mid \mathrm{ord}_p(2)$, density $17/24 = 70.83\%$ of primes!), forcing $\mathrm{OPT}_{\mathrm{ATSP}} \ge \mathrm{HK}_{\mathrm{ATSP}} \ge p + 1$ identically across all $d$. Directed ATSP exhibits certified $\mathrm{IG}_{\mathrm{ATSP}} > 1$ on both non-Abelian (`7x+1`, $p=11, V_{\max}=3$: $12/11 = 1.0909$) and Abelian (`3x+0`, $p=13, V_{\max}=2$: $13/12 = 1.0833$) Schreier graphs. | `0` scaling diffs (`23` primes $\times$ $V_{\max} \in \{2, 4\}$); **`0` Hall deficiency errors** across all valid $p \in [7, 101] \times \{3, 5, 7\}$ (`15/23` deficient for `3x+d`); `0` small-prime LP errors (`p = 7, 11, 13, 17`). |
| **P3a–c** | `[P][C][R]` | **Exact Tree TSP/HK/Christofides Collapse & Uniform-Depth Path-TSP Law:** $T_{q,1}^{-D}(y_0) \cong T_{q,d}^{-D}(dy_0)$ locks all tree tour invariants across `3x+1, 3x-1, 3x+5`. On **every** tree $T$ of order $n \ge 2$, every tree cut contains an odd number of odd-degree vertices, proving $\mathrm{MST}(T) = \mathrm{MWPM}(O(T)) = n - 1$, $\mathrm{OPT}_{\mathrm{TSP}}(T) = \mathrm{HK}(T) = \mathrm{CHR}(T) = 2(n - 1)$ ($\mathrm{IG}_{\mathrm{HK}} \equiv 1$, $\mathrm{CHR}/\mathrm{OPT} \equiv 1$), and $\mathrm{OPT}_{\mathrm{PathTSP}}(T) = 2(n - 1) - \mathrm{diam}(T)$. On positive Collatz inverse trees $T_{q,d,+}^{-D}(y_0)$, every branch reaches depth $D$, proving $\mathrm{diam} = \max(D, 2(D - t_{\mathrm{split}}))$. | `0/100` random-tree self-test errors; `0` scaling iso diffs ($D = 2..18$); `0/85` Collatz diameter-law errors; `0/22` exact DP+LP errors and `0/48` large Blossom checks. |
| **P4** | `[P][C][R]` | **Exact 2D Euclidean Reflection Isometry, Positive `3x±1` Parity-Cloud Gap, & BHH Spine Depression:** $(u, v) \mapsto (1-u, v)$ maps $P_{2^k}^{\mathrm{conj},*}(q, d) \xrightarrow{\sim} P_{2^k}^{\mathrm{conj},*}(q, -d)$ isometrically, forcing bit-exact identity of $\mathrm{OPT}_{\mathrm{TSP}}$, $\mathrm{HK}$, $\mathrm{MST}$, $\mathrm{IG}_{\mathrm{HK}}$, and BHH constant $\beta_N = L_{\mathrm{TSP}}/\sqrt{N}$ between `3x+1` and cycle-bearing `3x-1`. Both share a certified strictly positive Held–Karp gap $\mathrm{IG}_{\mathrm{HK}} = 1.002717$ on $P_{32}^{\mathrm{conj,odd}}$ ($N = 16$) and a sharp BHH depression below $\beta_{\mathrm{BHH}} \approx 0.7124$ (`UB/sqrt(N) = 0.7121`, `LB/sqrt(N) = 0.683` at $N = 255$ vs `0.7884` uniform IID) driven identically by their mirror-symmetric diagonal spines ($y = x$ vs $y = 1 - x$). | `0/30` reflection errors across $k = 4..8$, $P^*$ & $P^{\mathrm{odd}}$, `3x±1 / 3x±5 / 5x±1` (`max_dist_diff = 0.000e+00`); `0` exact small-cloud LP errors. |
| **P5** | `[P][C][R]` | **Unweighted NVG Hamiltonian Collapse, Empty Negative Stratum A, Bit-Exact Rotation Invariance, & Complete Stratum B Real-Cycle Null:** Every cyclic visibility graph $G_{\mathrm{NVG}}(\mathbf{v})$ contains $C_L$, forcing trivial $\mathrm{OPT}_{\mathrm{TSP}} = \mathrm{HK} = L$ (`[P5a]`). Across `290` primitive cycles ($L \ge 5$) and `10` rotation-invariant observables on weighted visibility $d_w$ ($w = 1 + |v_i - v_j|$) and 2D delay-embedding phase portraits $P(\mathbf{v})$, Stratum A ($x_{\min} < |d|$, empty for `3x+d` with $d < 0$) induces a mild spike-stretching bias on `L_TSP/L_orbit` (`t = +2.22`), while **Stratum B ($N = 120$) collapses completely to null (`max |t| = 1.13` across all `10` observables vs both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$)**. Exact `760`-LP audit ($5 \le L \le 16$) finds `6/190` strictly positive Euclidean `Delay2D` Held–Karp gaps across both strata and both `3x+d`/`5x+d` (max `1.007232` on `3x-23`, Stratum B). | `0/4,588` shift rotation errors (`max_float_diff = 0.000e+00`, `0` uncanonicalized exact DP/ATSP rot errors); `0/190` `[P5a]` errors; `0/760` LP violations (`max_dual_viol = 7.105e-15`). |

---

## 2. Exact Solvers & Deterministic Self-Test Certification (`[C]`)

All solvers are implemented in strict C11 (`-O2 -Wall -Wextra -Werror -std=c11`) and verified before every experiment against independent brute-force or canonical polyhedral witnesses (`TOTAL SELF-TEST ERRORS = 0`):

1. **Exact $O(V^3)$ Edmonds Weighted Blossom `MWPM`:** Implemented in exact even-scaled `int64_t` arithmetic (eliminating half-integer dual truncation drift) and certified against exact $O(n \cdot 2^n)$ bitmask DP on `100` random graphs ($n \in \{4, 6, 8, 10, 12, 14\}$, `50` Euclidean + `50` integer): **`err = 0`, `max_diff = 0.000e+00`**.
2. **Exact Cutting-Plane Dual Simplex for Symmetric & Asymmetric Held–Karp SEP LP:** Starts from degree equalities, separates lazy upper bounds $x_e \le 1$ and exact Stoer–Wagner undirected global min-cuts $x(\delta(S)) \ge 2$ (symmetric) or exact Edmonds–Karp directed global min-cuts $x(\delta^+(S)) \ge 1$ (ATSP), and independently certifies exact dual feasibility ($B^T y = c_B$, $A^T y \le c$, cut duals $\le 0$, zero duality gap).
3. **Canonical Polyhedral Integrality-Gap Witnesses (`[C]`):**
   - **Petersen Graph ($n = 10$, graphic TSP):** Exact $\mathrm{OPT}_{\mathrm{TSP}} = 11.0$, $\mathrm{HK}_{\mathrm{LP}} = 10.000000$, exact gap $\mathrm{IG}_{\mathrm{HK}} = 11/10 = 1.100000$, $1$-tree Lagrangian dual $= 10.000000$, $\mathrm{CHR} = 11.0$ (`1` subtour cut, `pviol = 0.00e+00`, `dviol = 0.00e+00`).
   - **Two-Triangles + $3$-Parallel-Path $4/3$-Gap Family ($n = 3m + 3$, $\mathrm{HK} = 3m + 3$, $\mathrm{OPT} = 4m + 2$, $\mathrm{IG} \to 4/3$):**
     - $m = 3$ ($n = 12$): $\mathrm{OPT} = 14.0$, $\mathrm{HK} = 12.000000$, $\mathrm{IG} = 7/6 = 1.166667$, `1Tree = 12.0000`, `dviol = 0.00e+00`.
     - $m = 4$ ($n = 15$): $\mathrm{OPT} = 18.0$, $\mathrm{HK} = 15.000000$, $\mathrm{IG} = 6/5 = 1.200000$, `1Tree = 15.0000`, `dviol = 0.00e+00`.
     - $m = 5$ ($n = 18$): $\mathrm{OPT} = 22.0$, $\mathrm{HK} = 18.000000$, $\mathrm{IG} = 11/9 = 1.222222$, `1Tree = 18.0000`, `dviol = 0.00e+00`.
   - **Random Metric Stress Suite:** `40` random symmetric Euclidean instances ($n = 6..12$, `err = 0`, `max_dual_viol = 1.776e-15`, verifying $\mathrm{1Tree} \le \mathrm{HK}_{\mathrm{LP}} \le \mathrm{OPT} \le \mathrm{CHR} \le \frac{3}{2}\mathrm{OPT}$) and `40` random asymmetric directed metric instances ($n = 6..12$, `err = 0`, `max_dual_viol = 0.000e+00`).

---

## 3. Instrument 1 — $2$-Adic Syracuse Graphs, $2$-Adic Ultrametrics & Prime Schreier Graphs

### 3.1 Theorem 1 (`[P1]`): Universal $2$-Adic Conjugacy, Punctured Obstructions, & Exact Ultrametric TSP Integrality

Let $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$), let $H_k^{(q,d)}$ be the $1$-step Syracuse transition digraph on $V_k$ with underlying undirected graph $U(H_k^{(q,d)})$, and let $d_2(x, y) = 2^{-v_2(x - y)}$ be the exact $2$-adic ultrametric on $\mathbb{Z}_2$.

**Theorem 1 (`[P1]`).**
1. **Universal Lagarias–Bernstein Tour Isomorphism (`[P1a]`):** For all odd $q, d$ and all $k \ge 3$, $\phi_{q,d} = (Q_{1,-1}^{(k)})^{-1} \circ Q_{q,d}^{(k)}$ is an exact digraph isomorphism $H_k^{(q,d)} \xrightarrow{\sim} H_k^{\mathrm{univ}} := H_k^{(1,-1)}$ (verified with `0/30` bijection/arc errors across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` $\times$ $k = 3..8$ `[C]`). Hence every symmetric graphic TSP, directed ATSP, information-metric TSP, Held–Karp LP, and Christofides invariant is bit-for-bit identical across all odd $(q, d)$.
2. **Hub-Punctured Obstructions & Star-MST Christofides Degradation (`[P1b]`):**
   - In the hub-punctured digraph $\vec{\widetilde{H}}_k^{\mathrm{univ}} := \vec{H}_k^{\mathrm{univ}} \setminus \{1, 1 + 2^{k-1}\}$ ($k \ge 4$), residue $z = 3$ has $v_2(3 - 1) = 1$ and $N^+(3) = \{1, 1 + 2^{k-1}\}$, so $\deg^+_{\vec{\widetilde{H}}_k}(3) = 0$ identically for all $k \ge 4$ (destroying strong connectivity and making directed ATSP infeasible).
   - At $k = 4$, undirected $\widetilde{H}_4^{\mathrm{univ}}$ ($N' = 6$) has $2$-vertex separator $\{7, 13\}$ partitioning the remaining vertices into $3$ components $\{3\}, \{15\}, \{5, 11\}$, proving toughness $\le 2/3 < 1$ (non-Hamiltonian) and exact $\mathrm{OPT}_{\mathrm{TSP}} = \mathrm{HK} = 7 > 6$.
   - Conversely, $U(H_k^{\mathrm{univ}})$ is certified Hamiltonian for all $k = 3..8$ (`OPT = HK = 2^{k-1}`), $\widetilde{H}_k^{\mathrm{univ}}$ is certified Hamiltonian for $k = 5..8$, and $\vec{H}_k^{\mathrm{univ}}$ is certified directed-Hamiltonian for $k = 3..6$ `[C]`. Because vertex $1$ is a universal hub in $U(H_k^{\mathrm{univ}})$, Prim's MST rooted at $1$ is the star $K_{1, N-1}$, forcing $O(\mathrm{MST})$ to contain nearly all vertices and pushing the exact Blossom Christofides ratio up to `CHR / OPT = 182 / 128 = 1.4219` at $k = 8$ (approaching the $3/2$ worst-case bound!).
3. **Exact Finite Ultrametric TSP & Zero Held–Karp Integrality Gap Theorem (`[P1c]`):** Let $(X, d)$ be **any** finite ultrametric space ($|X| \ge 2$) with distinct positive distances $0 = r_0 < r_1 < \dots < r_L = \mathrm{diam}(X)$, and let $c(\ell) \ge 2$ be the number of equivalence classes of the open-ball relation $d(x, y) < r_\ell$. Then:
   $$\mathrm{OPT}_{\mathrm{TSP}}(X, d) = \mathrm{HK}(X, d) = \sum_{\ell=1}^{L} (r_\ell - r_{\ell-1})\, c(\ell) = \mathrm{MST}(X, d) + \mathrm{diam}(X, d), \qquad \mathrm{IG}_{\mathrm{HK}}(X, d) \equiv 1.$$
   *Proof:* For each $\ell \in \{1, \dots, L\}$, let $C_1, \dots, C_{c(\ell)}$ be the clusters of $d < r_\ell$. Every inter-cluster edge has weight $\ge r_\ell$, and every fractional solution $x \in \mathrm{SEP}(X)$ satisfies $x(\delta(C_a)) \ge 2$ for each $a$. Summing over $a$ counts each inter-cluster edge twice, so $\sum_{d(e) \ge r_\ell} x_e = \frac{1}{2}\sum_{a=1}^{c(\ell)} x(\delta(C_a)) \ge c(\ell)$. By Abel summation $d(e) = \sum_{\ell=1}^L (r_\ell - r_{\ell-1}) \mathbf{1}[d(e) \ge r_\ell]$, we obtain $\mathrm{HK}(X, d) \ge \sum_{\ell=1}^L (r_\ell - r_{\ell-1}) c(\ell)$. Conversely, any depth-first (preorder) traversal of the ultrametric cluster tree visits each cluster $C_a$ as a contiguous cyclic block, crossing between level-$\ell$ clusters exactly $c(\ell)$ times and achieving exact tour length $\sum_{\ell=1}^L (r_\ell - r_{\ell-1}) c(\ell)$. Kruskal's MST uses exactly $c(\ell) - 1$ edges of weight $\ge r_\ell$, giving $\mathrm{MST}(X, d) = \mathrm{OPT}_{\mathrm{TSP}}(X, d) - r_L$. $\square$
4. **Closed Form on $(V_k, d_2)$ & $\Phi_{q,d}$ Invariance (`[P1d]`):** On $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($k \ge 2$), $r_j = 2^{-(k-j)}$ and $c(j) = 2^{k-j}$ ($j = 1, \dots, k - 1$), giving $r_1 c(1) = 1$ and $(r_j - r_{j-1}) c(j) = \frac{1}{2}$ for $j = 2..k-1$, hence
   $$\mathrm{OPT}_{\mathrm{TSP}}(V_k, d_2) = \mathrm{HK}(V_k, d_2) = \frac{k}{2}, \qquad \mathrm{MST}(V_k, d_2) = \mathrm{PathTSP}(V_k, d_2) = \frac{k - 1}{2}, \qquad \mathrm{IG}_{\mathrm{HK}}(V_k, d_2) \equiv 1.$$
   Because the Lagarias–Bernstein parity conjugacy $\Phi_{q,d} : \mathbb{Z}_2 \xrightarrow{\sim} \mathbb{Z}_2$ is an exact $2$-adic isometry, every finite subset $S \subset \mathbb{Z}_2$ and its image $\Phi_{q,d}(S)$ have identical ultrametric TSP and Held–Karp invariants across all odd $(q, d)$. $\square$

| $k$ | $N$ | $U(H_k^{\mathrm{univ}})$: $\mathrm{OPT} = \mathrm{HK}$ | $\mathrm{CHR}$ ($\mathrm{CHR}/\mathrm{OPT}$) | $\widetilde{H}_k^{\mathrm{univ}}$ ($N'$): $\mathrm{OPT} = \mathrm{HK}$ | Dir $\vec{H}_k^{\mathrm{univ}}$: $\mathrm{OPT}_{\mathrm{ATSP}} = \mathrm{HK}$ | Info-Metric $d_{\mathrm{info}}$: $\mathrm{OPT} = \mathrm{HK}$ | Ultrametric $(V_k, d_2)$: $\mathrm{OPT} = \mathrm{HK} = k/2$ | $\mathrm{MST} = \mathrm{Path}$ | Ultra $\mathrm{CHR}/\mathrm{OPT}$ |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `4.0` | `4.0` (`1.0000`) | — | `4.0` | `8.415` | `1.5000` | `1.0000` | `1.00000` |
| 4 | 8 | `8.0` | `9.0` (`1.1250`) | `(6) 7.0` *(non-Ham)* | `8.0` | `17.508` | `2.0000` | `1.5000` | `1.00000` |
| 5 | 16 | `16.0` | `22.0` (`1.3750`) | `(14) 14.0` | `16.0` | `37.524` | `2.5000` | `2.0000` | `1.02500` |
| 6 | 32 | `32.0` | `42.0` (`1.3125`) | `(30) 30.0` | `32.0` | — | `3.0000` | `2.5000` | `1.05208` |
| 7 | 64 | `64.0` | `90.0` (`1.4062`) | `(62) 62.0` | — | — | `3.5000` | `3.0000` | `1.07589` |
| 8 | 128 | `128.0` | `182.0` (`1.4219`) | `(126) 126.0` | — | — | `4.0000` | `3.5000` | `1.09570` |

**Certification (`[C]`):** `0` errors on all `[P1a]`–`[P1d]` checks, including `50` random subsets $S \subset \mathbb{Z}/2^8\mathbb{Z}$ and `200` $\Phi_{q,d}$ isometries. Even the non-trivial symmetrized $2$-adic information metric $w(i, j) = -\log_2 \frac{P_k(i,j)+P_k(j,i)}{2}$ achieves exact $\mathrm{IG}_{\mathrm{HK}} = 1.0000$ at $k = 3, 4, 5$ while remaining $100\%$ $(q, d)$-universal `[R]`.

---

### 3.2 Theorem 2 (`[P2]`): Prime Schreier Scaling, Exact Hall Cycle-Cover Deficiency Law, & Positive ATSP Gaps

Let $\vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ be the directed Schreier graph on $\mathbb{F}_p$ with non-self arcs $x \to (qx + d)2^{-v} \bmod p$ ($1 \le v \le V_{\max}$), and $\mathcal{S}_p^{(q,d)}(V_{\max})$ its underlying simple undirected graph.

**Theorem 2 (`[P2]`).**
1. **Simultaneous Digraph Scaling Isomorphism (`[P2a]`):** For every odd prime $p \nmid d$, $\psi_d(x) = dx \bmod p$ is an exact digraph isomorphism $\vec{\mathcal{S}}_p^{(q,1)}(V_{\max}) \xrightarrow{\sim} \vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$, locking all symmetric TSP, directed ATSP, Held–Karp LP, and Christofides invariants bit-for-bit across `3x+1`, `3x-1`, and `3x+5` (`0` errors across all `23` primes $p \in [7, 101]$ and $V_{\max} \in \{2, 4\}$ `[C]`).
2. **Exact Hall Cycle-Cover Deficiency Law on $\vec{\mathcal{S}}_p^{(q,d)}(2)$ (`[P2c]`):** Let $p$ be an odd prime with $p \nmid q d (q - 2)(q - 4)$, and let $B_p^{(q,d)}(2)$ be the bipartite adjacency graph of $\vec{\mathcal{S}}_p^{(q,d)}(2)$ (excluding self-loops). Then the maximum directed cycle-cover matching size $\nu(B_p^{(q,d)}(2))$ satisfies the exact criterion
   $$\nu\!\left(B_p^{(q,d)}(2)\right) = \begin{cases} p - 1 & \text{if } (q - 4)(q - 2)^{-1} \in \langle 2 \rangle \subset \mathbb{F}_p^\times, \\ p & \text{otherwise.} \end{cases}$$
   Whenever $(q - 4)(q - 2)^{-1} \in \langle 2 \rangle$, there exists a Hall-deficient subset $S_1 \subset \mathbb{F}_p$ with $|N^+(S_1)| = |S_1| - 1$, forcing every fractional ATSP tour $x \in \mathrm{SEP}_{\mathrm{ATSP}}$ to pay at least $1$ unit of distance-$\ge 2$ penalty and proving unconditionally:
   $$\mathrm{OPT}_{\mathrm{ATSP}}\!\left(\vec{\mathcal{S}}_p^{(q,d)}(2)\right) \ge \mathrm{HK}_{\mathrm{ATSP}}\!\left(\vec{\mathcal{S}}_p^{(q,d)}(2)\right) \ge p + 1 \qquad (\forall d \text{ with } p \nmid d).$$
   For $q = 3$, $(q - 4)(q - 2)^{-1} = -1 \in \langle 2 \rangle \iff 2 \mid \mathrm{ord}_p(2)$ (which holds for Hasse density $17/24 = 70.83\%$ of all primes, and `15/23` (`65.2%`) of primes in $[7, 101]$); for $q = 5$, iff $3 \in \langle 2 \rangle$; for $q = 7$, iff $3 \cdot 5^{-1} \in \langle 2 \rangle$.
   *Proof:* Vertex $x_0 = -dq^{-1}$ maps exclusively to $0$ (and is the unique preimage of $0$), decoupling $(x_0, 0)$ as a forced matched edge. Every remaining $x \in \mathbb{F}_p \setminus \{x_0\}$ maps to the adjacent pair $\{y/2, y\}$ ($y = (qx+d)/2 \in \mathbb{F}_p^\times$) on the decomposition of $\mathbb{F}_p^\times$ into disjoint doubling cycles $C_m$ ($m = \mathrm{ord}_p(2)$). Deleting the two self-loops removes the upper endpoint $x_1 = -d(q-2)^{-1}$ from its edge $(x_1/2, x_1)$ and the lower endpoint $x_2 = -d(q-4)^{-1}$ from its edge $(x_2, 2x_2)$. If $x_1$ and $x_2$ lie in distinct $\langle 2 \rangle$-cosets, each punctured cycle retains a perfect matching of size $m$ ($\nu = p$). If $x_1$ and $x_2$ lie in the same $\langle 2 \rangle$-coset — i.e., $x_1/x_2 = (q-4)/(q-2) \in \langle 2 \rangle$ — the two deletions partition that $m$-cycle into one open-ended path of $r$ edges touching only $r - 1$ right vertices (exact Hall deficiency $1$) and a complementary closed-ended path of $m - r$ edges touching $m - r + 1$ right vertices, forcing $\nu = p - 1$. $\square$

| $p$ | $V_{\max}$ | Map | Sym $\mathrm{OPT} / \mathrm{HK}_{\mathrm{LP}}$ | Sym $\mathrm{IG}_{\mathrm{HK}}$ | Sym $\mathrm{CHR}$ | Dir $\mathrm{OPT}_{\mathrm{ATSP}}$ | Dir $\mathrm{HK}_{\mathrm{ATSP}}$ | Dir $\mathrm{IG}_{\mathrm{ATSP}}$ | Hall $\nu$ (`V=2`) |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---|
| 7 | 2 | `3x+1*` (`= 3x-1 = 3x+5`) | `8.0 / 8.000` | `1.0000` | `8.0` | `8.0` | `8.000` | `1.0000` | `7/7` (subtour cut) |
| 11 | 2 | `3x+1*` / `5x+1` / `7x+1` | `11 / 11 / 12` | `1.0000` | `11 / 11 / 15` | `12 / 13 / 13` | `12 / 13 / 13` | `1.0000` | `10/11` (all 3) |
| **11** | **3** | **`7x+1`** | `11.0 / 11.000` | `1.0000` | `11.0` | **`12.0`** | **`11.000`** | **`1.0909`** ($12/11$) | — |
| 13 | 2 | `3x+1*` (`= 3x-1 = 3x+5`) | `13.0 / 13.000` | `1.0000` | `15.0` | `14.0` | `14.000` | `1.0000` | `12/13` (`2 | ord`) |
| **13** | **2** | **`3x+0` (Abelian $\mathbb{F}_{13}^\times$)** | `12.0 / 12.000` | `1.0000` | `12.0` | **`13.0`** | **`12.000`** | **`1.0833`** ($13/12$) | — |
| 17 | 2 | `3x+1*` / `5x+1` / `7x+1` | `17 / 17 / 17` | `1.0000` | `20 / 18 / 21` | `18 / 17 / 19` | `18 / 17 / 19` | `1.0000` | `16 / 17 / 16` |
| 17 | 3, 4 | `3x+1*` / `5x+1` / `7x+1` | `17 / 17 / 17` | `1.0000` | `18–19` | `17 / 17 / 17` | `17 / 17 / 17` | `1.0000` | — |

**Certification (`[C][R]`):** `0` errors on `[P2c]` across all valid $(p, q)$ pairs in $[7, 101] \times \{3, 5, 7\}$, and `0` small-prime LP errors. At larger primes ($p \in [19, 101]$), symmetric Christofides ratios on `3x+1` (`= 3x-1 = 3x+5`) track `1.06–1.28` ($V_{\max} = 2$) and `1.11–1.31` ($V_{\max} = 4$), indistinguishable from `5x+1` (`1.16–1.26`). Both the Hall deficiency law and the certified strictly positive ATSP integrality gaps (`1.0909`, `1.0833`) are completely insensitive to $d = +1$ vs cycle-bearing controls `[R]`.

---

## 4. Instrument 2 — Terras Inverse Trees & 2D Euclidean Parity Clouds

### 4.1 Theorem 3 (`[P3]`): Exact Tree TSP, Christofides, & Path-TSP Collapse

Let $T_{q,d}^{-D}(y_0)$ be the depth-$D$ Terras backward preimage tree rooted at $y_0$ (even child $2y$, odd child $(2y-d)/q$ when $q \mid (2y-d)$), and $T_{q,d,+}^{-D}(y_0)$ its positive restriction.

**Theorem 3 (`[P3]`).**
1. **Scaling Isomorphism (`[P3a]`):** Multiplication $y \mapsto dy$ yields an exact rooted-tree isomorphism $T_{q,1}^{-D}(y_0) \xrightarrow{\sim} T_{q,d}^{-D}(dy_0)$, locking all TSP, Path-TSP, Held–Karp LP, and Christofides invariants identically across `3x+1` ($y_0=16$), `3x-1` ($y_0=-16$), and `3x+5` ($y_0=80$) (`0` errors, $D = 2..18$ `[C]`).
2. **Exact Tree TSP, Zero Gap, & Exact Christofides Optimality (`[P3b]`):** For **every** tree $T = (V, E)$ of order $n \ge 2$ with shortest-path metric $d_T$:
   $$\mathrm{MST}(T) = \mathrm{MWPM}(O(T)) = n - 1, \qquad \mathrm{OPT}_{\mathrm{TSP}}(T) = \mathrm{HK}(T) = \mathrm{CHR}(T) = 2(n - 1), \qquad \mathrm{IG}_{\mathrm{HK}}(T) \equiv 1, \qquad \frac{\mathrm{CHR}(T)}{\mathrm{OPT}_{\mathrm{TSP}}(T)} \equiv 1.$$
   *Proof:* Each edge $e \in E(T)$ defines a cut $(S_e, \bar{S}_e)$ such that $d_T(u, v) = \sum_{e \in E(T)} \mathbf{1}[\{u,v\} \in \delta(S_e)]$. Hence every $x \in \mathrm{SEP}(T)$ satisfies $\sum d_T(u, v) x_{uv} = \sum_{e \in E(T)} x(\delta(S_e)) \ge 2(n - 1)$, matched by any doubled-tree Euler traversal. Moreover, for every edge $e \in E(T)$, $\sum_{v \in S_e} \deg_T(v) = 2|E(T[S_e])| + 1$ is odd, so $|O(T) \cap S_e|$ is **odd for every edge $e$**. Thus every perfect matching on $O(T)$ crosses every tree edge at least once, and bottom-up parity pairing crosses each edge exactly once, proving $\mathrm{MWPM}(O(T)) = n - 1$ and $\mathrm{CHR}(T) = \mathrm{MST}(T) + \mathrm{MWPM}(O(T)) = 2(n - 1)$. $\square$
3. **Exact Path-TSP & Uniform-Depth Collatz Diameter Law (`[P3c]`):** Any open Hamiltonian path crosses every tree edge twice except edges on the unique path between its endpoints, so $\mathrm{OPT}_{\mathrm{PathTSP}}(T) = 2(n - 1) - \mathrm{diam}(T)$. Because every node $y > 0$ in $T_{q,d,+}^{-D}(y_0)$ has an even child $2y$, every subtree extends to depth $D$, forcing exact diameter $\mathrm{diam}(T_{q,d,+}^{-D}(y_0)) = \max(D,\; 2(D - t_{\mathrm{split}}))$ where $t_{\mathrm{split}} = \min\{t : N_{q,d}(t+1; y_0) \ge 2\}$. $\square$

| Positive Tree $T_{q,d,+}^{-18}(16)$ | $n(18)$ | $t_{\mathrm{split}}$ | $\mathrm{diam}$ | $\mathrm{OPT}_{\mathrm{TSP}} = \mathrm{HK} = \mathrm{CHR}$ | $\mathrm{OPT}_{\mathrm{PathTSP}}$ | $\mathrm{PathTSP}/\mathrm{OPT}_{\mathrm{TSP}}$ | $\mathrm{diam} / (2(n-1))$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 622 | 1 | 34 | 1,242 | 1,208 | `0.97262` | `0.02738` |
| `3x-1` | 1,285 | 0 | 36 | 2,568 | 2,532 | `0.98598` | `0.01402` |
| `3x+5` | 770 | 0 | 36 | 1,538 | 1,502 | `0.97659` | `0.02341` |
| `5x+1` | 132 | 3 | 30 | 262 | 232 | `0.88550` | `0.11450` |
| `7x+1` | 148 | 1 | 34 | 294 | 260 | `0.88435` | `0.11565` |

**Certification (`[C][R]`):** `0/100` random-tree self-test errors, `0` scaling-isomorphism errors, `0/85` Collatz diameter-law errors, `0/22` exact DP+LP checks, and `0/48` large Blossom checks. Path-TSP savings $\mathrm{diam}/(2(n-1))$ decay exponentially as $D \lambda_q^{-D}$ identically across `3x+1, 3x-1, 3x+5` `[R]`.

---

### 4.2 Theorem 4 (`[P4]`): 2D Euclidean Reflection Isometry, Positive `3x±1` Held–Karp Gap, & BHH Spine Depression

Let $P_{2^k}^{\mathrm{conj},*}(q, d) = \{(x/2^k, Q_{q,d}^{(k)}(x)/2^k) : 1 \le x < 2^k\} \subset [0, 1]^2$ ($N = 2^k - 1$) and $P_{2^k}^{\mathrm{conj,odd}}(q, d)$ ($x$ odd, $N = 2^{k-1}$) with Euclidean distance $d_2$.

**Theorem 4 (`[P4]`).** Because $Q_{q,-d}^{(k)}(2^k - x) = Q_{q,d}^{(k)}(x)$ for all $1 \le x < 2^k$, the reflection $(u, v) \mapsto (1 - u, v) \in \mathrm{Isom}(\mathbb{R}^2)$ maps $P_{2^k}^{\mathrm{conj},*}(q, d)$ onto $P_{2^k}^{\mathrm{conj},*}(q, -d)$ (and $P_{2^k}^{\mathrm{conj,odd}}(q, d)$ onto $P_{2^k}^{\mathrm{conj,odd}}(q, -d)$) isometrically, forcing **bit-exact equality** of $\mathrm{OPT}_{\mathrm{TSP}}$, $\mathrm{HK}$, $\mathrm{IG}_{\mathrm{HK}}$, $\mathrm{MST}$, and the BHH constant $\beta_N = \mathrm{OPT}_{\mathrm{TSP}}/\sqrt{N}$ between `3x+1` and `3x-1` (verified across `30/30` pairs for $k = 4..8$, `err = 0`, `max_dist_diff = 0.000e+00` `[C]`). $\square$

**Exact Small Clouds (`k = 4` & `k = 5 P^odd` — Exact DP + Exact HK LP + Exact Blossom `[C]`):**

| Cloud | $N$ | Map | $\mathrm{OPT}_{\mathrm{TSP}}$ | $\mathrm{HK}_{\mathrm{LP}}$ | $\mathrm{IG}_{\mathrm{HK}}$ | $\mathrm{MST}$ | $\mathrm{CHR}/\mathrm{OPT}$ | $\beta_N = \mathrm{OPT}/\sqrt{N}$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| `k=4 P*` | 15 | `3x+1` = `3x-1` | `3.35080` | `3.35080` | `1.000000` | `2.40514` | `1.0528 / 1.0326` | `0.86517` |
| `k=4 P*` | 15 | `3x+5` / `5x+1` / `RandPerm` | `3.579 / 3.297 / 3.424` | `3.579 / 3.297 / 3.421` | `1.000 / 1.000 / 1.0010` | `2.80 / 2.84 / 2.68` | `1.022 / 1.000 / 1.059` | `0.924 / 0.851 / 0.884` |
| **`k=5 P^odd`** | **16** | **`3x+1` = `3x-1`** | **`3.98080`** | **`3.97001`** | **`1.002717`** | **`3.00028`** | `1.0899 / 1.0670` | `0.99520` |
| `k=5 P^odd` | 16 | `3x+5` / `5x+1` / `7x+1` | `3.615 / 3.543 / 3.061` | `3.615 / 3.543 / 3.061` | `1.000000` | `3.19 / 2.95 / 2.34` | `1.130 / 1.016 / 1.022` | `0.904 / 0.886 / 0.765` |

**Scaling Clouds $P_{2^k}^{\mathrm{conj},*}$ (`k = 5..8`, $N = 31..255$ — Certified 1-Tree Dual LB, Exact Blossom CHR, & 2-opt/Or-opt UB `[C]`):**

| $k$ ($N$) | Map | $\mathrm{UB}_{\mathrm{TSP}}$ | $\mathrm{HK}_{\mathrm{1T,LB}}$ | $\mathrm{UB}/\mathrm{LB}$ | $\mathrm{MST}$ | $\mathrm{CHR}/\mathrm{LB}$ | $\beta_{\mathrm{UB}} = \mathrm{UB}/\sqrt{N}$ | $\beta_{\mathrm{LB}} = \mathrm{LB}/\sqrt{N}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `6` (`63`) | **`3x+1` / `3x-1`** | `5.8996 / 5.8932` | `5.6792 / 5.6786` | `1.038` | `5.0127` | `1.143 / 1.113` | **`0.7433 / 0.7425`** | **`0.7155`** |
| `6` (`63`) | `3x+5` / `5x+1` / `7x+1` | `6.768 / 6.850 / 6.339` | `6.639 / 6.785 / 6.226` | `1.01–1.02` | `5.92 / 6.16 / 5.40` | `1.10–1.14` | `0.853 / 0.863 / 0.799` | `0.837 / 0.855 / 0.784` |
| `6` (`63`) | `RandPerm` / `UnifIID` | `6.526 / 6.403` | `6.440 / 6.325` | `1.013` | `5.54 / 5.42` | `1.106 / 1.109` | `0.822 / 0.807` | `0.811 / 0.797` |
| `7` (`127`) | **`3x+1` / `3x-1`** | `8.1854 / 8.1563` | `7.9837 / 7.9854` | `1.021` | `7.0069` | `1.128 / 1.118` | **`0.7263 / 0.7238`** | **`0.7085`** |
| `7` (`127`) | `3x+5` / `5x+1` / `UnifIID` | `9.191 / 9.788 / 8.730` | `8.966 / 9.516 / 8.456` | `1.025–1.032` | `7.96 / 8.68 / 7.47` | `1.11–1.14` | `0.816 / 0.869 / 0.775` | `0.796 / 0.844 / 0.750` |
| `8` (`255`) | **`3x+1` / `3x-1`** | **`11.3817 / 11.3706`** | **`10.9056 / 10.9098`** | `1.042` | `9.5858` | `1.129 / 1.149` | **`0.7128 / 0.7121`** | **`0.6832`** |
| `8` (`255`) | `3x+5` / `5x+1` / `7x+1` | `12.533 / 13.393 / 12.632` | `12.140 / 12.804 / 12.110` | `1.03–1.05` | `10.92 / 11.66 / 10.94` | `1.10–1.14` | `0.785 / 0.839 / 0.791` | `0.760 / 0.802 / 0.758` |
| `8` (`255`) | `RandPerm` / `UnifIID` | `12.625 / 12.590` | `12.218 / 12.152` | `1.033–1.036` | `10.90 / 10.86` | `1.129 / 1.114` | `0.791 / 0.788` | `0.765 / 0.761` |

**BHH Spine Depression — Genuine Geometry, Zero `3x+1`/`3x-1` Separation (`[C][R]`):** By $k = 8$ ($N = 255$), the $2$-adic parity cloud of `3x+1` depresses its normalized TSP tour length (`0.7121`, certified LB `0.683`) already **below** the asymptotic uniform planar BHH constant $\beta_{\mathrm{BHH}} \approx 0.7124$ and nearly `10%` below finite-$N$ `UnifIID` (`0.7884`) and `RandPerm` (`0.7906`), reflecting the Cauchy–Schwarz BHH inequality $\int \sqrt{f} < 1$ induced by the $y = x$ fixed-point diagonal spine. However, by Theorem `[P4]`, cycle-bearing `3x-1` exhibits the **exact same** BHH depression (via its mirror spine $y = 1 - x$) and the **exact same** `k=5 P^odd` Held–Karp integrality gap `1.002717` `[R]`.

---

## 5. Instrument 3 — Stratified Real-Cycle TSP, 2D Phase-Portrait & Directed ATSP Atlas (`290` Primitive Cycles, $L \ge 5$)

Exhaustive primitive positive odd-cycle scanning ($\gcd(x_{\min}, |d|) = 1$, $L \ge 5$) produces **`290` cycles**:
- **`3x+d` (odd $|d| \le 199$, $x \le 10^5$):** `212` cycles = **`92` Stratum A** ($x_{\min} < |d|$: `92` with $d > 0$, **`0` with $d < 0$**) + **`120` Stratum B** ($x_{\min} \ge |d|$: `41` with $d > 0$, `79` with $d < 0$).
- **`5x+d` (odd $|d| \le 99$, $x \le 5 \times 10^4$):** `78` cycles.

**Theorem 5 (`[P5a]` — Unweighted $G_{\mathrm{NVG}}$ Hamiltonian Collapse & Empty Negative Stratum A).**
1. Every cyclic Natural Visibility Graph $G_{\mathrm{NVG}}(\mathbf{v})$ ($L \ge 3$) contains the boundary cycle $C_L$ as a spanning subgraph, forcing trivial graphic TSP collapse $\mathrm{OPT}_{\mathrm{TSP}}(G_{\mathrm{NVG}}(\mathbf{v})) = \mathrm{HK}(G_{\mathrm{NVG}}(\mathbf{v})) = L$ and $\mathrm{IG}_{\mathrm{HK}} \equiv 1$ identically (verified with `0/190` errors across all $5 \le L \le 16$ real cycles `[C]`).
2. Every positive `3x+d` cycle with $d < 0$ satisfies $(3x_{\min} + d)/2^{v_0} \ge x_{\min} \implies x_{\min} \ge |d|$, so Stratum A is empty for $d < 0$ (verified `0/79` `[C]`). $\square$

To break unweighted Hamiltonian triviality while preserving strict rotation invariance and genuine arrangement sensitivity, we construct **three** non-trivial metric/asymmetric structures on every cycle $\mathbf{v} = (v_0, \dots, v_{L-1})$:
1. **Weighted Visibility-Jump Metric $d_w(\mathbf{v})$:** Shortest-path metric on $G_{\mathrm{NVG}}(\mathbf{v})$ with edge weights $w(i, j) = 1 + |v_i - v_j|$ (boundary cycle cost $L_{\mathrm{bnd}} = L + \sum |v_{t+1} - v_t|$, strictly beaten by chords between similar-valuation vertices on `14.2%` of $L \le 16$ cycles and up to `10%` savings on longer cycles). Observables: `w_tsp_bnd` ($L_{\mathrm{TSP}}/L_{\mathrm{bnd}}$), `w_tsp_L`, `w_hk_L`, `w_chr_hk`, `w_mst_hk`.
2. **2D Delay-Embedding Phase-Portrait Metric $P(\mathbf{v}) = \{(\tilde{H}_t, \tilde{H}_{t+1}) \in \mathbb{R}^2\}$:** Zero-mean unit-variance periodic altitude delay embedding (strictly rotation-invariant as an unordered point cloud). Observables: `e_bhh` ($L_{\mathrm{TSP}}/\sqrt{L}$), `e_hk_bhh` ($\mathrm{HK}/\sqrt{L}$), `e_tr_orb` (tour-to-orbit ratio $L_{\mathrm{TSP}}/L_{\mathrm{orbit}} \in (0, 1]$), `e_chr_hk`, `e_mst_hk`.
3. **Directed Downhill-Visibility Asymmetric Metric $\vec{G}_{\mathrm{NVG}}^{\downarrow}(\mathbf{v})$ (Exact ATSP Audit, $5 \le L \le 16$):** Forward boundary arcs $t \to t+1$ of weight $1 + |v_{t+1} - v_t|$ plus downhill visibility chords $i \to j$ ($H_i \ge H_j$) of weight $1$ — strongly connected, strictly rotation-invariant, non-reversible, strictly beating $L_{\mathrm{bnd}}$ on `29.5%` of $L \le 16$ cycles.

### 5.1 Bit-Exact Rotation Invariance & Representative High-Altitude Cycles (`[C]`)

Across **all `4,588` non-trivial cyclic shifts** of all `290` cycles: **`rot_err = 0`**, **`max_float_diff = 0.000e+00`**, and **`0` uncanonicalized exact DP/ATSP rotation errors** across all $L \le 12$ cycles.

| Family | $x_{\min}$ | $L$ | $S$ | `w_tsp/b` | `w_tsp/L` | `w_hk/L` | `w_CHR/H` | `w_MST/H` | `e_BHH` | `e_HK/sL` | `e_tr/orb` | `e_CHR/H` | `e_MST/H` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | `1.0000` | `2.1429` | `2.1429` | `1.0000` | `0.6667` | `3.8719` | `3.8719` | `0.8757` | `1.0000` | `0.6213` |
| `3x+5` | 187 | 17 | 27 | `1.0000` | `1.9412` | `1.9394` | `1.0919` | `0.7279` | `3.1409` | `3.1409` | `0.6941` | `1.0566` | `0.7082` |
| `3x+29` | 3,811 | 41 | 65 | `0.9740` | `1.8293` | `1.8189` | `1.1129` | `0.7777` | `2.0792` | `2.0566` | `0.6395` | `1.0892` | `0.8168` |
| `3x+29` | 7,055 | 41 | 65 | `0.9726` | `1.7317` | `1.7172` | `1.0653` | `0.7812` | `2.0739` | `2.0739` | `0.5706` | `1.0504` | `0.8283` |
| `3x-181` | 3,605 | 43 | 68 | `1.0000` | `1.6977` | `1.6875` | `1.0887` | `0.7856` | `1.9176` | `1.8773` | `0.5537` | `1.0689` | `0.8699` |
| `3x-113` | 769 | 44 | 69 | `1.0000` | `1.9091` | `1.9060` | `1.0612` | `0.7512` | `2.2228` | `2.1859` | `0.3836` | `1.1109` | `0.8178` |
| `3x+125` | 899 | 74 | 118 | `0.9779` | `1.7973` | `1.7582` | `1.1221` | `0.7840` | `1.9756` | `1.8640` | `0.3557` | `1.1047` | `0.9063` |
| `5x-41` | 39 | 21 | 47 | `0.9455` | `2.4762` | `2.4696` | `1.0605` | `0.6749` | `2.7635` | `2.7635` | `0.6103` | `1.0581` | `0.8325` |
| `5x-89` | 497 | 32 | 74 | `0.9024` | `2.3125` | `2.2351` | `1.0766` | `0.7130` | `2.2224` | `2.2224` | `0.6495` | `1.0899` | `0.8283` |
| `5x-81` | 1,079 | 47 | 109 | `0.9612` | `2.6383` | `2.5551` | `1.0575` | `0.6911` | `1.6992` | `1.6877` | `0.5603` | `1.0546` | `0.8248` |

### 5.2 Stratified Null Comparison vs `32` $\mathcal{P}(\mathbf{v})$ & `32` $\mathcal{G}(L, S)$ Bridges (`[C][R]`)

Paired-difference $t$-statistics $t_{\mathrm{paired}} = \overline{(X - \mu_{\mathrm{null}})} / \mathrm{SE}(X - \mu_{\mathrm{null}})$:

| Stratum ($L \ge 5$) | $N$ | `w_tsp_bnd` ($\mathcal{P}/\mathcal{G}$) | `w_tsp_L` ($\mathcal{P}/\mathcal{G}$) | `w_hk_L` ($\mathcal{P}/\mathcal{G}$) | `w_chr_hk` ($\mathcal{P}/\mathcal{G}$) | `w_mst_hk` ($\mathcal{P}/\mathcal{G}$) | `e_bhh` ($\mathcal{P}/\mathcal{G}$) | `e_hk_bhh` ($\mathcal{P}/\mathcal{G}$) | `e_tr_orb` ($\mathcal{P}/\mathcal{G}$) | `e_chr_hk` ($\mathcal{P}/\mathcal{G}$) | `e_mst_hk` ($\mathcal{P}/\mathcal{G}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ALL `3x+d` | 212 | `+0.33/+0.41` | `+0.33/+0.68` | `+0.36/+0.71` | `+0.50/-0.01` | `-0.24/-0.57` | `-0.89/-1.43` | `-0.86/-1.32` | `+0.71/+1.22` | `-1.30/-1.75` | `+1.50/+0.54` |
| Stratum A ($d > 0$) | 92 | `+0.06/+0.30` | `-0.14/+0.42` | `-0.10/+0.43` | `-0.69/-1.46` | `+0.22/-0.35` | `-1.28/-1.66` | `-1.15/-1.43` | `+1.77/+2.22` | `-1.59/-1.89` | `+1.54/+0.67` |
| **Stratum B (all)** | **120** | **`+0.82/+0.39`** | **`+0.76/+0.58`** | **`+0.78/+0.61`** | **`+1.13/+0.97`** | **`-0.55/-0.45`** | **`+0.01/-0.33`** | **`-0.08/-0.41`** | **`-0.51/-0.23`** | **`-0.29/-0.63`** | **`+0.61/+0.14`** |
| Stratum B ($d > 0$) | 41 | `+0.58/-0.02` | `+0.54/+0.66` | `+0.54/+0.68` | `+0.62/+0.11` | `-0.16/-0.46` | `+0.93/+0.91` | `+0.85/+0.81` | `-0.76/+0.45` | `+0.80/+0.31` | `+1.01/-0.47` |
| Stratum B ($d < 0$) | 79 | `+0.58/+0.53` | `+0.54/+0.22` | `+0.56/+0.24` | `+0.94/+1.15` | `-0.55/-0.23` | `-0.75/-1.03` | `-0.79/-1.06` | `-0.12/-0.59` | `-0.86/-0.93` | `+0.03/+0.53` |
| ALL `5x+d` | 78 | `-0.43/-0.47` | `+0.04/-0.13` | `+0.08/-0.12` | `-0.04/-0.04` | `+0.24/+0.33` | `+0.02/+0.22` | `+0.07/+0.24` | `+2.20/+2.55` | `-0.72/-0.81` | `+1.45/+0.95` |

**Complete Stratum B Null Refutation (`[R]`):** On Stratum B ($x_{\min} \ge |d|$, $N = 120$), **every single one of the `10` weighted-NVG and 2D delay-embedding TSP/HK/Christofides observables is statistically indistinguishable from both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (`max |t| = 1.13`)**, with both $d > 0$ (`max |t| = 1.01`) and $d < 0$ (`max |t| = 1.15`) individually null. The mild `+2.22 / +2.55` tour-to-orbit elevation on Stratum A and unstratified `5x+d` vanishes completely (`-0.51 / -0.23`) once outlier $x_{\min} < |d|$ spikes are separated.

### 5.3 Exact Held–Karp DP + Exact LP Integrality-Gap Audit ($5 \le L \le 16$, `190` Real Cycles, `760` Exact LPs) (`[C][R]`)

Across all `190` real cycles with $5 \le L \le 16$ (`760` exact LPs across unweighted NVG, weighted NVG, 2D delay embedding, and directed downhill-visibility ATSP; `lp_err = 0`, `max_dual_viol = 7.105e-15`):
- **Unweighted $G_{\mathrm{NVG}}$:** `190/190` have $\mathrm{OPT} = \mathrm{HK} = L$ (`[P5a]`, `0` errors).
- **Weighted $G_{\mathrm{NVG}}^w$:** `27/190` (`14.2%`) strictly beat the boundary cycle $C_L$; `190/190` have $\mathrm{IG}_{\mathrm{HK}} = 1.000000$.
- **Directed Downhill-Visibility ATSP $\vec{G}_{\mathrm{NVG}}^{\downarrow}$:** `56/190` (`29.5%`) strictly beat $C_L$ (mean $\mathrm{OPT}_{\mathrm{ATSP}} / \mathrm{OPT}_{\mathrm{sym}} = 0.9939$); `190/190` have $\mathrm{IG}_{\mathrm{ATSP}} = 1.000000$.
- **2D Phase-Portrait Delay Embedding $P(\mathbf{v})$:** Exactly **`6/190` (`3.2%`)** exhibit certified strictly positive Euclidean Held–Karp integrality gaps across both strata and both `3x+d` and `5x+d`:

| Witness Cycle | $x_{\min}$ | $L, S$ | Stratum | $\mathrm{OPT}_{\mathrm{TSP}}$ | $\mathrm{HK}_{\mathrm{LP}}$ | $\mathrm{IG}_{\mathrm{HK}}$ | Dual Violation |
|---|---:|---:|---|---:|---:|---:|---:|
| **`3x-23`** | `3,743` | `12, 19` | **B** | `12.8133` | `12.7213` | **`1.007232`** | `3.55e-15` |
| `3x+79` | `265` | `14, 23` | B | `11.9410` | `11.8704` | `1.005950` | `1.78e-15` |
| `5x+97` | `1` | `10, 37` | A | `11.9922` | `11.9541` | `1.003187` | `1.78e-15` |
| `5x+59` | `63` | `16, 38` | B | `12.5827` | `12.5512` | `1.002511` | `4.44e-16` |
| `5x+17` | `9` | `8, 20` | A | `10.8492` | `10.8377` | `1.001066` | `3.55e-15` |
| `5x+71` | `369` | `15, 35` | B | `11.7240` | `11.7191` | `1.000419` | `5.33e-15` |

---

## 6. Elimination Filter Verdict (`Test 441`) & Negative-Barrier Synthesis (`[R]`)

Continent `C414` (`Test 441`) closes cleanly as a **Negative Barrier (`0` LOC Lean)**:
1. **Universal Algebraic & Isometric Rigidity:** Exact Lagarias–Bernstein conjugacy (`[P1a]`), $2$-adic isometry (`[P1d]`), prime-Schreier scaling (`[P2a]`), inverse-tree scaling (`[P3a]`), and 2D Euclidean parity-cloud reflection (`[P4]`) force bit-exact identity between `3x+1` and cycle-bearing `3x-1` (and `3x+5` on $H_k, V_k, \mathcal{S}_p, T_{q,d}^{-D}$) across every symmetric TSP, directed ATSP, Held–Karp LP, Christofides, and BHH functional.
2. **Exact Zero-Gap Laws vs Non-Separating Positive Gaps:** All finite ultrametrics (`[P1c]`), all inverse trees (`[P3b]`), and all unweighted cyclic visibility graphs (`[P5a]`) have exact $\mathrm{IG}_{\mathrm{HK}} \equiv 1$. Where genuine non-Hamiltonicity or strictly positive Held–Karp gaps arise — sparse directed prime Schreier Hall deficiency (`[P2c]`, density $17/24$ for `3x+d`), Schreier ATSP gaps (`1.0909`, `1.0833`), Euclidean parity clouds (`1.002717` equally on `3x+1` and `3x-1`), and 2D phase-portrait delay embeddings (`6/190`, max `1.007232`) — none distinguish `3x+1` from cycle-bearing controls.
3. **Real-Cycle Bridge Indistinguishability:** On Stratum B ($x_{\min} \ge |d|$, $N = 120$), real primitive cycles are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and uniform compositions $\mathcal{G}(L, S)$ across all `10` TSP, Held–Karp, Christofides, and tour-to-orbit invariants (`max |t| = 1.13`).
4. **Replay Certification:** All four C11 binaries (`test_tsp_core`, `inst1_syracuse_schreier`, `inst2_trees_clouds`, `inst3_real_cycles`) compiled cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, passed every brute-force, Petersen, $3$-path $4/3$-witness, Blossom, and primal-dual LP self-test with `0` discrepancies, and completed end-to-end replay inside `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`, total wall time `15.04 s`).
