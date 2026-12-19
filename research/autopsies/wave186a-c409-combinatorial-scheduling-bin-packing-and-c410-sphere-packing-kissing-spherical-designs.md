# Wave 186A — 410 Continents Milestone: C409 (Combinatorial Scheduling & Bin Packing: Makespan, Graham LS/LPT, Hu Trees, FFD & Mertens Partitioning) & C410 (Sphere Packing, Kissing Numbers, Hermite Constant, Lattice Theta Series & Spherical $t$-Designs) (Tests 436–437)

> **Milestone:** **410 Published Continents (`C1–C410`)** & **437 Elimination Filter Tests** (`Candidate Dossier #171`).
> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C409` in `4.12 s`, `C410` in `10.96 s`).

---

# Wave 186A-A — Continent C409 (Test 436): Combinatorial Scheduling, Makespan Partitioning, Precedence Trees & 1D Bin Packing on Collatz Dynamics

**Epistemic Tag Legend:** `[P]` = mathematically proved theorem; `[C]` = exact-arithmetic computational verification; `[R]` = refuted hypothesis / structural blindness barrier; `[H]` = heuristic observation.  
**Verdict:** **FAST-KILL BARRIER (`Test 436`, 0 LOC Lean)** — Ten exact structural theorems (`[P1a]`–`[P1f]`, `[P2a]`–`[P2c]`, `[P3a]`–`[P3c]`, `[P4a]`–`[P4b]`) completely characterize Collatz makespan scheduling ($P_m \| C_{\max}$), Mertens number-partitioning phase transitions, Hu precedence scheduling ($P_m \mid \text{in-tree}, p_j=1 \mid C_{\max}$), and online/offline 1D bin packing (`NF/FF/BF/FFD/BFD/OPT`), while exposing exact $(q, d)$-invariance and Kronecker/ruler blindness barriers plus a complete stratified null across `276` primitive real cycles (`max |Z_P(v)| = 1.242` in `3x+d` Stratum B, `0.000e+00` rotation drift across `3,809` shifts).

---

## 1. Executive Summary

Continent **C409** investigates Collatz dynamics through classical combinatorial scheduling, number-partitioning statistical physics, and 1D bin packing across three orthogonal instruments:

1. **Instrument 1 — Makespan Scheduling & Mertens Number-Partitioning on Cycle Weights and Residues:**
   - **`[P1a]` Universal $2$-Adic & $q$-Adic Perfect-Partition Obstruction:** For every odd $q \ge 3$ and every parity vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$, the cycle numerator $C_q(\mathbf{v}) = \sum_{t=0}^{L-1} w_t$ (with $w_t = q^{L-1-t} 2^{S_t}$) satisfies $C_q(\mathbf{v}) \equiv 1 \pmod 2$ and $\gcd(C_q(\mathbf{v}), q) = 1$, making zero-discrepancy makespan partitions ($\Delta_{\mathrm{OPT}}^{(m)}(\mathbf{w}) = 0$) universally impossible for every machine count $m$ with $\gcd(m, 2q) > 1$ (in particular $m = 2, 3, 4, 6, \dots$ for $q = 3$).
   - **`[P1c]` Universal Mertens Hard-Phase Lock of Raw Weights:** $\kappa(\mathbf{w}) = \frac{1}{L}\log_2(\max_t w_t) \ge \frac{L-1}{L}\log_2 q > 1 > \kappa_c(L)$ for all $L \ge 3$, locking cycle weights permanently inside the Mertens **HARD** phase with exponential optimal discrepancy $\frac{1}{L}\log_2 \Delta_{\mathrm{OPT}}^{(2)}(\mathbf{w}) \approx \kappa(\mathbf{w}) - 1$ (`[C]`, verified via exact `__int128` Horowitz–Sahni Meet-in-the-Middle up to $L = 20$), while Karmarkar–Karp LDM suffers an exponential suboptimality gap (`+0.385 L` bits at $L = 20, q = 3$).
   - **`[P1f]` Baker–Mertens Easy-Phase Collapse of Actual Cycle Residues:** Dividing $d \cdot C_3(\mathrm{rot}_r(\mathbf{v}))$ by $2^S - 3^L$ via Baker–Rhin linear-forms bounds forces every sufficiently long positive `3x+d` cycle (including any hypothetical nontrivial `3x+1` cycle) into the **Mertens EASY phase** $\kappa(\mathbf{x}) \le \log_2(3/2) + O(\frac{\log L}{L}) \approx 0.58496 < 1$. Empirically (`[C]`), across `168` real `3x+d` cycles with $L \le 22$, `54/62` (`87.1%`) in the EASY phase ($\kappa(\mathbf{x}) < \kappa_c(L)$) collapse to the exact parity floor $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{x}) = L \bmod 2$, versus `90/106` (`84.9%`) having $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{x}) > 1$ in the HARD phase.
   - **`[P1e]` / `[R]` $d$-Blindness Barrier:** All raw-weight scheduling functionals depend strictly on $(q, \mathbf{v})$ (identically invariant across `3x+1`, `3x-1`, `3x+5`), and the Baker–Mertens EASY-phase collapse applies equally to every positive `3x+d` map (witnessed by `3x+5` at $L=17$, `3x+13` at $L=15$, and `3x-25` at $L=22$).

2. **Instrument 2 — Hu's Precedence Scheduling on Inverse Trees & Online/Offline Bin Packing:**
   - **`[P2a]` Exact Tree-Isomorphism Rigidity:** $\phi_d(x) = dx$ is an exact rooted tree isomorphism $T_{q,1}^{\mathrm{comp}, -D}(y_0) \cong T_{q,d}^{\mathrm{comp}, -D}(dy_0)$, yielding `0` discrepancies across `3x+1(1)`, `3x-1(-1)`, and `3x+5(5)` for all $m \in \{2, 3, 4, 8, 16\}$ (`[C]`).
   - **`[P2b]`–`[P2c]` Universal Prime Branching Eigenvalue & Hu Level-Cut Saturation:** For every odd prime $q$, regardless of $\operatorname{ord}_q(2)$, the compressed inverse tree has exact Galton–Watson branching rate $\lambda_q = (q+1)/q$ (`4/3`, `6/5`, `8/7`), while standard $C_{3,d}^{-D}$ satisfies $\lambda^3 = \frac{4}{3}\lambda + \frac{1}{3}$ ($\lambda \approx 1.26376$, empirical `1.26453`). Hu's exact makespan attains the level-cut lower bound $B_{\mathrm{cp}} = \max_k (k + \lceil N_{\ge k}/m \rceil)$ with **`0` gap on `35/35` compressed tree instances**, saturating to $\lceil n/m \rceil + O(\log m)$ with constant root-side idle slots (`16` for $m=4$, `48` for $m=8$ at $D \ge 24$, efficiency `99.81%`).
   - **`[P3a]`–`[P3b]` Exact Zero-Waste `FFD`/`BFD` Optimality & $2$-Adic Ruler Shift Isomorphism:** For every capacity $C \ge 2$, every odd $(q, d)$, and every $k \ge C - 1$, the capped valuation stream $I_{q,d}(k, C) = (\min(v_2(q(2i+1)+d), C))_{i=0}^{2^k-1}$ is an exact cyclic shift of the universal $2^{C-1}$-periodic $2$-adic ruler sequence, and satisfies $\mathrm{OPT} = \mathrm{FFD} = \mathrm{BFD} = \lceil (2^C - 1) 2^{k-C+1} / C \rceil$ with **zero waste** (`0` discrepancies across `C=2..12` and all `5` maps `[C]`). Strict odd/even alternation gives `NF` an exact rational anti-clustering bonus (`NF/OPT = 16/15 = 1.0667` at $C=4$ vs `1.1658` for i.i.d. $\mathrm{Geom}(1/2)$, `8/7` at $C=6$, `96/85` at $C=8$), identically across all odd $(q, d)$ (`[R]`).
   - **`[P3c]` High-Altitude Kronecker Bin-Packing Rigidity:** Along high-altitude orbits ($x_t \gg |d|$), $\{\log_2 T_{q,d}^t(x_0)\}$ collapses bit-for-bit onto the deterministic Kronecker rotation $\{u_0 + t\{\log_2 q\}\}$ (`0` bin difference across `3x+1`, `3x-1`, `3x+5`, and `Kron(log2 3)` on all six algorithms `L1/FFD/BFD/BF/FF/NF` at $N=4096$ `[C]`). Low discrepancy collapses offline `FFD` waste from `17` bins (`iid Unif[0,1)`) to `2` bins, while $\alpha_3 = \log_2 3 - 1 \approx 0.58496$ forces online `NF/FFD = 1.4131` strictly above the Coffman–So–Hofri–Yao i.i.d. uniform constant `4/3 = 1.3333` (`+6.0%`), yet remains 100% blind to $d$ (`[R]`).

3. **Instrument 3 — Stratified Real-Cycle Atlas (`206` `3x+d` + `70` `5x+d` Primitive Cycles, $L \ge 5$):**
   - **`[P4a]`–`[P4b]` Offline Multiset Rigidity & Empty Negative Stratum A:** Every offline scheduling/bin-packing functional on $\mathbf{v}$ is constant on $\mathcal{P}(\mathbf{v})$, and every positive cycle of $3x+d$ with $d < 0$ satisfies $x_{\min} \ge |d|$ (`0` negative Stratum A cycles `[C]`).
   - **`[C]` / `[R]` Complete Stratified Null Across 9 Arrangement-Sensitive, Bit-Exact Rotation-Invariant Observables:** Across all `3,809` cyclic shifts of `276` cycles, rotation error is `0.000e+00`. In `3x+d` Stratum B ($N = 114$), every observable sits squarely in the null against both $\mathcal{P}(\mathbf{v})$ (`max |Z| = 1.242`) and $\mathcal{G}(L, S)$ (`max |Z| = 1.925`); `5x+d` ($N = 70$) likewise yields `max |Z_P| = 1.503`, `max |Z_G| = 1.248`.

---

## 2. Proved Structural Theorems (`[P]`)

### Theorem Block `[P1]`: Number-Partitioning Obstructions & Mertens Phase Transitions

Let $q \ge 3$ be odd, $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, $S_0 = 0$, $S_t = \sum_{j=0}^{t-1} v_j$, $S = S_L$, $w_t = q^{L-1-t} 2^{S_t}$, and $C_q(\mathbf{v}) = \sum_{t=0}^{L-1} w_t$.

- **`[P1a]` (Universal $2$-Adic & $q$-Adic Perfect-Partition Obstruction):** For every odd $q \ge 3$, $L \ge 1$, and $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$,
  $$C_q(\mathbf{v}) \equiv 1 \pmod 2 \quad \text{and} \quad \gcd(C_q(\mathbf{v}), q) = 1.$$
  Hence no machine count $m$ with $\gcd(m, 2q) > 1$ admits a zero-discrepancy makespan partition of $\{w_0, \dots, w_{L-1}\}$; in particular $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{w}) \ge 1$ and $\Delta_{\mathrm{OPT}}^{(3)}(\mathbf{w}) \ge 1$ (for $q = 3$) universally.
  *Proof:* $w_0 = q^{L-1}$ is odd while $S_t \ge t \ge 1 \implies 2 \mid w_t$ for all $t \ge 1$, so $C_q(\mathbf{v}) \equiv 1 \pmod 2$. For any prime $p \mid q$, $p \mid q^{L-1-t} \mid w_t$ for all $0 \le t \le L-2$, whereas $w_{L-1} = 2^{S_{L-1}} \not\equiv 0 \pmod p$, so $p \nmid C_q(\mathbf{v})$. A perfect $m$-partition requires $m \mid C_q(\mathbf{v})$, which is impossible whenever $\gcd(m, 2q) > 1$. $\square$

- **`[P1b]` (Super-Increasing Dominant-Job Threshold):** Whenever $v_t \ge \lceil \log_2(2q) \rceil$ for all $t$ (e.g., $v_t \ge 3$ for $q = 3$), $w_{t+1} / w_t = 2^{v_t} / q \ge 2$, forcing $w_{L-1} > \sum_{t=0}^{L-2} w_t$ and $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{w}) = 2 w_{L-1} - C_q(\mathbf{v})$. Conversely, for $q \ge 5$ and $v_t = 1$, $w_{t+1}/w_t = 2/q \le 2/5 < 1/2$, forcing $w_0$ dominance on low-valuation prefixes. $\square$

- **`[P1c]` (Universal Mertens Hard-Phase Lock of Cycle Weights):** For every odd $q \ge 3$, $L \ge 2$, and $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$,
  $$\kappa(\mathbf{w}) := \frac{\log_2(\max_{0 \le t < L} w_t)}{L} \ge \frac{L - 1}{L} \log_2 q.$$
  In particular, $\kappa(\mathbf{w}) > 1 > \kappa_c(L) = 1 - \frac{\ln(\pi L / 6)}{2 L \ln 2}$ holds unconditionally for all $L \ge 3$ when $q = 3$ ($\ge \frac{2}{3}\log_2 3 \approx 1.057$) and all $L \ge 2$ when $q \ge 5$.
  *Proof:* Immediate from $\max_t w_t \ge w_0 = q^{L-1}$. $\square$

- **`[P1d]` (Parity Obstructions on Cycle Residues & Valuations):** For every odd Syracuse cycle $\{x_0, \dots, x_{L-1}\}$ with valuation vector $\mathbf{v}$ ($\sum v_t = S$), $\sum x_t \equiv L \pmod 2$ and $\sum v_t = S$, forcing $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{x}) \ge 1$ whenever $L$ is odd and $\Delta_{\mathrm{OPT}}^{(2)}(\mathbf{v}) \ge 1$ whenever $S$ is odd. $\square$

- **`[P1e]` ($d$-Invariance of Weight Scheduling):** Since $w_t(\mathbf{v}; q)$ is independent of $d$, every scheduling and partitioning invariant of $\mathbf{w}$ is identical across all `3x+d` maps (`3x+1`, `3x-1`, `3x+5`, etc.). $\square$

- **`[P1f]` (Baker–Mertens Easy-Phase Collapse for Positive `3x+d` Cycles):** For every positive cycle $\mathbf{x} = (x_0, \dots, x_{L-1})$ of $T_{3,d}$ ($d > 0$, $L \ge 2$, $2^S > 3^L$),
  $$\kappa(\mathbf{x}) := \frac{\log_2 x_{\max}}{L} \le \log_2\!\left(\frac{3}{2}\right) + \frac{\log_2(2d) + 14.3 \log_2 L}{L} \xrightarrow{L \to \infty} \log_2\!\left(\frac{3}{2}\right) \approx 0.58496 < 1.$$
  Thus, whereas raw cycle weights $\mathbf{w}$ are locked in the Mertens HARD phase ($\kappa(\mathbf{w}) \ge 1.585 - O(1/L)$), dividing by $2^S - 3^L$ unconditionally forces every sufficiently long positive `3x+d` cycle (and any hypothetical nontrivial `3x+1` cycle) deep into the Mertens EASY phase.
  *Proof:* For every $0 \le t \le L-1$, $S - S_t = \sum_{j=t}^{L-1} v_j \ge L - t$, so $S_t \le S - (L-t)$ and
  $$w_t = 3^{L-1-t} 2^{S_t} \le 3^{L-1-t} 2^{S-L+t} = \frac{2^S}{3}\left(\frac{3}{2}\right)^{L-t} < 2^S \left(\frac{3}{2}\right)^L.$$
  Summing over $t$ yields $C_3(\mathrm{rot}_r(\mathbf{v})) < L \cdot 2^S (3/2)^L$ for all $r$. If $2^S \ge 2 \cdot 3^L$, then $2^S / (2^S - 3^L) \le 2$; if $3^L < 2^S < 2 \cdot 3^L$, Rhin's effective Baker bound $|S \ln 2 - L \ln 3| > L^{-13.3}$ ($L \ge 2$) yields $2^S - 3^L > 3^L L^{-13.3} > \frac{1}{2} 2^S L^{-13.3}$, so $2^S / (2^S - 3^L) < 2 L^{13.3}$. Multiplying by $d$ gives $x_{\max} < 2 d L^{14.3} (3/2)^L$; taking $\frac{1}{L}\log_2(\cdot)$ completes the proof. (By contrast, for $q \ge 5$, the analogous upper bound is $\log_2(q/2) \ge \log_2(5/2) \approx 1.322 > 1$.) $\square$

---

### Theorem Block `[P2]`: Hu Precedence Scheduling & Inverse-Tree Eigenvalues

- **`[P2a]` (Exact Tree-Isomorphism Rigidity):** For every odd $q \ge 3$, odd $d \neq 0$, root $y_0$, depth $D \ge 0$, and machine count $m \ge 1$, $\phi_d(x) = dx$ is an exact rooted tree isomorphism $T_{q,1}^{\mathrm{comp}, -D}(y_0) \cong T_{q,d}^{\mathrm{comp}, -D}(dy_0)$ (and similarly for standard $C_{q,d}^{-D}$). Hence Hu's exact makespan $C_{\max}^*$, level-cut lower bound $B_{\mathrm{cp}}$, idle slots, and speedup are bit-for-bit identical across `3x+1(1)`, `3x-1(-1)`, and `3x+5(5)`. $\square$

- **`[P2b]` (Universal Odd-Prime Compressed Branching Eigenvalue):** For every odd prime $q$ with $r = \operatorname{ord}_q(2)$, the Galton–Watson branching characteristic polynomial of active states ($y \equiv 2^{-1} d \pmod q$) in $T_{q,d}^{\mathrm{comp}, -D}$ is $\lambda^r = 1 + \frac{1}{q}\sum_{j=0}^{r-1} \lambda^j$, whose unique positive root is identically
  $$\lambda_q = \frac{q + 1}{q}$$
  independent of $r = \operatorname{ord}_q(2)$ (giving $\lambda_3 = 4/3$, $\lambda_5 = 6/5$, $\lambda_7 = 8/7$). For standard $C_{3,d}^{-D}$, the analogous branching equation is $\lambda^3 = \frac{4}{3}\lambda + \frac{1}{3}$ ($\lambda \approx 1.26376$).
  *Proof:* Direct substitution: $\left(\frac{q+1}{q}\right)^r - 1 = \left(\frac{q+1}{q} - 1\right)\sum_{j=0}^{r-1} \left(\frac{q+1}{q}\right)^j = \frac{1}{q}\sum_{j=0}^{r-1} \lambda_q^j$ holds identically for every $r \ge 1$. $\square$

- **`[P2c]` (Hu Level-Cut Saturation Lower Bound):** For any in-tree $T$ of depth $D$ with level widths $w_0, \dots, w_D$ and $N_{\ge k} = \sum_{\ell=k}^D w_\ell$, every valid $m$-machine schedule satisfies
  $$C_{\max}^*(T, m) \ge B_{\mathrm{cp}}(T, m) := \max_{0 \le k \le D}\left(k + \left\lceil \frac{N_{\ge k}}{m} \right\rceil\right).$$
  When $w_\ell \sim c \lambda_q^\ell$ ($\lambda_q > 1$), the bottleneck level $k^*(m) = \min\{k : w_k \ge m\} = \Theta(\log m / \log \lambda_q)$ is independent of $D$ for large $D$, forcing $B_{\mathrm{cp}} = \lceil n/m \rceil + \Theta(\log m)$ and parallel efficiency $n / (m C_{\max}^*) \to 1$ exponentially fast. $\square$

---

### Theorem Block `[P3]`: Exact 1D Bin Packing on $2$-Adic & High-Altitude Streams

- **`[P3a]` (Exact Zero-Waste `FFD`/`BFD` Optimality on $2$-Adic Valuation Multisets):** For every integer capacity $C \ge 2$, every odd $(q, d)$, and every $k \ge C - 1$, let $I_{q,d}(k, C) = (\min(v_2(q(2i+1)+d), C))_{i=0}^{2^k - 1}$. Then:
  1. The multiset of $I_{q,d}(k, C)$ is strictly independent of $(q, d)$, containing $2^{k-v}$ copies of $v$ ($1 \le v \le C-1$) and $2^{k-C+1}$ copies of $C$, with total volume $V(k, C) = (2^C - 1) 2^{k-C+1}$.
  2. Both `FFD` and `BFD` achieve **exact zero-waste optimality**:
     $$\mathrm{OPT}(I_{q,d}(k, C)) = \mathrm{FFD}(I_{q,d}(k, C)) = \mathrm{BFD}(I_{q,d}(k, C)) = \left\lceil \frac{(2^C - 1) 2^{k-C+1}}{C} \right\rceil.$$
  *Proof:* As $i$ runs over $[0, 2^k-1]$, $u_i = (q(2i+1)+d)/2 = q i + (q+d)/2$ covers $\mathbb{Z}/2^k\mathbb{Z}$ bijectively since $q$ is odd; every nonzero residue contributes $1 + v_2(u_i) \in \{1,\dots,k\}$ with exact multiplicity $2^{k-v}$, and the unique $0 \bmod 2^k$ residue has $v_2 \ge k+1 \ge C$, proving (1). For (2), let $G_1$ be the total remaining gap across all $B_{\ge 2}$ open bins immediately before phase $v = 1$ (after placing sizes $C, \dots, 2$ by `FFD` or `BFD`). Since size-$1$ items fill every gap $\ge 1$ before opening new bins, it suffices to prove $G_1 \le 2^{k-1}$.
  - *Case A (a new bin is opened in phase $v=2$):* Every bin opened before $v=2$ has gap $\le 1$, and every bin opened in phase $v=2$ except possibly the last has gap $C \bmod 2 \le 1$. For $C = 2, 3, 4, 5$, direct inspection of multiples of $u = 2^{k-C+1}$ gives $G_1 = 0, 2^{k-2}, 2^{k-3}, 2^{k-3} \le 2^{k-1}$. For $C \ge 6$, letting $L_{\mathrm{last}} \ge 2$ be the last bin's load and $B' = B_{\ge 2} - 1 \le (V_{\ge 2} - L_{\mathrm{last}})/(C-1)$ with $V_{\ge 2} = \frac{3}{2} 2^k - 2^{k-C+1}$, we obtain $G_1 \le B' + C - L_{\mathrm{last}} \le \frac{V_{\ge 2} + C(C-3)}{C-1} \le 2^{k-1}$ since $C(C-3) < \frac{C-4}{2} 2^{C-1} \le \frac{C-4}{2} 2^k + 2^{k-C+1}$ for all $C \ge 6$ and $k \ge C - 1$.
  - *Case B (no new bin is opened in phase $v=2$):* Before phase $v=2$, at most one bin has load $\le C/2$ (and load $\ge 3$); every other bin has load $> C/2$ hence $\text{gap} \le \text{load} - 1$. Summing gives $G_{\text{before } 2} \le V_{\ge 3} + C - 5 - B_3$ where $V_{\ge 3} = 2^k - 2^{k-C+1}$. All $2^{k-2}$ size-$2$ items (volume $2^{k-1}$) enter these gaps, leaving $G_1 = G_{\text{before } 2} - 2^{k-1} \le 2^{k-1} - 2^{k-C+1} + C - 5 - B_3$. Since $B_3 \ge V_{\ge 3}/C \ge (2^{C-1}-1)/C > C - 5$ for all $C \ge 2$, we have $G_1 < 2^{k-1}$. $\square$

- **`[P3b]` ($2$-Adic Ruler Cyclic-Shift Isomorphism & Online Bin-Packing Rigidity):** Under the hypotheses of `[P3a]`, $I_{q,d}(k, C)$ is the exact cyclic shift by $\delta_{q,d} \equiv \frac{q+d}{2} q^{-1} \pmod{2^k}$ of the universal $2^{C-1}$-periodic capped $2$-adic ruler $R_{k,C}(j) = \min(1 + v_2(j), C)$ (with $v_2(0) := \infty$). Consequently, all asymptotic online bin-packing densities (`NF`, `FF`, `BF`) are strictly independent of $(q, d)$, and at finite $k$ differ by $O(1)$ boundary bins. For $C = 4$, one period $(4,1,2,1,3,1,2,1)$ packs via `NF` into exactly $4$ bins (`[4],[1,2,1],[3,1],[2,1]`), yielding exact asymptotic $\mathrm{NF}_4 / \mathrm{OPT}_4 = 16/15 = 1.066\overline{6}$ (and similarly $8/7$ at $C=6$, $96/85$ at $C=8$). $\square$

- **`[P3c]` (High-Altitude Kronecker Bin-Packing Rigidity):** Along any orbit with $x_t \gg |d|$, $u_{t+1} = \{\log_2 T_{q,d}(x_t)\} = \{u_t + \log_2 q\} + O(|d|/x_t)$ since dividing by $2^{v_t}$ preserves fractional parts of $\log_2$. Thus in the high-altitude limit all bin-packing counts (`NF/FF/BF/FFD/BFD/OPT`) coincide with the deterministic Kronecker rotation $\{u_0 + t\{\log_2 q\}\}$ and are blind to $d$. $\square$

---

### Theorem Block `[P4]`: Cycle-Atlas Multiset Rigidity & Empty Negative Stratum A

- **`[P4a]` (Offline Multiset Rigidity on $\mathcal{P}(\mathbf{v})$):** Every offline permutation-invariant scheduling or bin-packing functional on $\mathbf{v}$ ($\mathrm{OPT}_m$, $\mathrm{LPT}_m$, $\Delta_{\mathrm{OPT}}^{(2)}$, $\Delta_{\mathrm{KK}}$, $\mathrm{FFD}_C$, $\mathrm{BFD}_C$, $\mathrm{OPT}_C^{\mathrm{BP}}$) is constant across the permutation class $\mathcal{P}(\mathbf{v})$ and therefore detects zero cyclic-order structure. $\square$

- **`[P4b]` (Empty Negative Stratum A for `3x+d`):** Every positive cycle of $T_{3,d}$ with $d < 0$ satisfies $x_{\min} \ge |d|$.
  *Proof:* At the minimum element $x_{\min} > 0$, $x_{\min} \le T_{3,d}(x_{\min}) = (3x_{\min}+d)/2^{v_0} \le (3x_{\min}+d)/2 \implies x_{\min} \ge -d = |d|$. $\square$

---

## 3. Exact-Arithmetic Computational Results (`[C]`)

### 3.1 Deterministic Self-Test Suite (`0` Failures)

All four C11 programs compiled cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and completed within `4.028 s` wall time under `ulimit -v 240000` and `timeout 12s`:

| Self-Test Check | Coverage | Discrepancies |
|---|---|---:|
| Exact $P_2 \| C_{\max}$ (`DP` vs `__int128` MITM vs Brute Force & KK) | `500` random + `100` 100-bit MITM instances | `0` |
| Graham `LS` ($2 - 1/m$) & `LPT` ($4/3 - 1/(3m)$) tight worst-case witnesses | $m \in \{2, \dots, 8\}$ | `0` |
| Hu's Algorithm vs exact bitmask-BFS precedence scheduling | `200` random in-trees ($n \le 11, m \in \{2,3,4\}$) | `0` |
| 1D Bin Packing (`L1 <= L2 <= OPT <= FFD/BFD <= 11/9 OPT + 6/9`, `FF`, `NF`) | `200` exact B&B instances | `0` |
| `[P1a]` & `[P1c]` ($2$-adic/$q$-adic obstruction & Hard-Phase Lock) | `6,000` words ($q \in \{3,5,7\}$) | `0` |
| `[P2a]` Tree-Isomorphism Rigidity ($D=18, n=485$) | `3x+1(1)` vs `d in {-1,5,-7,11}` | `0` |
| `[P3a]` Zero-Waste `OPT=FFD=BFD=L1` & `[P3b]` Ruler Shift | $C \in [2,12]$, `5` maps | `0` |
| `[P4a]` Offline Multiset Rigidity on $\mathcal{P}(\mathbf{v})$ | `100` permutations, `5` functionals | `0` |

### 3.2 Instrument 1 — Mertens Hard-Phase Scaling & Real-Cycle Phase Collapse (`[C]`)

Representative exact `__int128` MITM results on cycle weights $w_t = q^{L-1-t} 2^{S_t}$ (`0` `[P1a]/[P1c]` errors across all ensembles):

| $q$ | Ensemble | $L$ | $\kappa_{\mathrm{lb}}$ | $\kappa_c(L)$ | $\bar{\kappa}(\mathbf{w})$ | $\overline{\log_2 \Delta_{\mathrm{OPT}}/L}$ | $\bar{\kappa}-1$ | $\overline{\log_2(\Delta_{\mathrm{KK}}/\Delta_{\mathrm{OPT}})/L}$ | `dom%` | `LS2/OPT` | `LPT2/OPT` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | crit | 10 | 1.426 | 0.881 | 1.554 | 0.7031 | 0.5539 | 0.1972 | 0.0% | 1.0580 | 1.0123 |
| 3 | crit | 16 | 1.486 | 0.904 | 1.631 | 0.7087 | 0.6315 | 0.3251 | 0.0% | 1.0389 | 1.0055 |
| 3 | crit | 20 | 1.506 | 0.915 | 1.636 | 0.6968 | 0.6364 | 0.3846 | 0.0% | 1.0263 | 1.0032 |
| 3 | geom | 20 | 1.506 | 0.915 | 1.978 | 1.2800 | 0.9777 | 0.2268 | 20.0% | 1.0929 | 1.0023 |
| 5 | crit | 20 | 2.206 | 0.915 | 2.427 | 1.5248 | 1.4268 | 0.2715 | 2.5% | 1.0370 | 1.0012 |
| 5 | geom | 20 | 2.206 | 0.915 | 2.269 | 1.4446 | 1.2692 | 0.2014 | 12.5% | 1.0096 | 1.0008 |
| 7 | crit | 18 | 2.651 | 0.910 | 2.907 | 2.1574 | 1.9072 | 0.1998 | 17.5% | 1.0650 | 1.0016 |
| 7 | geom | 18 | 2.651 | 0.910 | 2.695 | 2.2632 | 1.6946 | 0.0346 | 47.5% | 1.0125 | 1.0009 |

- **Deterministic All-1 Littlewood Resonance (`[C]`):** For $\mathbf{v} = (1^L)$ and $q = 3$, $w_t = 3^{L-1-t} 2^t$ ($C_3 = 3^L - 2^L$); signed sums equal $2^{L-1} P(3/2)$ for Littlewood polynomials $P \in \{\pm 1\}[x]$. Sharp Diophantine cancellations occur at $L = 4, 8, 14$ ($\Delta_{\mathrm{OPT}}^{(2)} = 5$ out of $C_3(1^{14}) = 4{,}766{,}585$), while $\Delta_{\mathrm{OPT}}^{(2)}$ reaches $2{,}677$ (vs $\Delta_{\mathrm{KK}} = 344{,}645$) at $L = 20$.
- **Exact HARD($\mathbf{w}$) $\to$ EASY($\mathbf{x}$) Phase Transition on Real Cycles (`[C]`):** Across representative long cycles ($L \in [14, 22]$):
  - `3x-25` ($x_{\min}=113, L=22$): $\kappa(\mathbf{w}) = 1.513$ ($\Delta_{\mathrm{OPT}}(\mathbf{w}) = 3{,}341$) $\to$ $\kappa(\mathbf{x}) = 0.499 < 0.920$, **$\Delta_{\mathrm{OPT}}(\mathbf{x}) = 0$** (exact perfect $2$-partition!).
  - `3x+5` ($x_{\min}=187, L=17$): $\kappa(\mathbf{w}) = 1.492$ ($\Delta_{\mathrm{OPT}}(\mathbf{w}) = 239$) $\to$ $\kappa(\mathbf{x}) = 0.673 < 0.907$, **$\Delta_{\mathrm{OPT}}(\mathbf{x}) = 1 = L \bmod 2$**.
  - `3x-139` ($x_{\min}=1367, L=21$): $\kappa(\mathbf{w}) = 1.509$ ($\Delta_{\mathrm{OPT}}(\mathbf{w}) = 12{,}500$) $\to$ $\kappa(\mathbf{x}) = 0.739 < 0.918$, **$\Delta_{\mathrm{OPT}}(\mathbf{x}) = 1 = L \bmod 2$**.
  - `3x-139` ($x_{\min}=1291, L=14$): $\kappa(\mathbf{x}) = 1.012 > 0.897$ (still HARD) $\implies \Delta_{\mathrm{OPT}}(\mathbf{x}) = 4 > 0$.
  - Across all `168` discovered `3x+d` cycles with $L \le 22$: EASY phase ($\kappa(\mathbf{x}) < \kappa_c(L)$) hits exact parity floor $\Delta_{\mathrm{OPT}}(\mathbf{x}) = L \bmod 2$ in **`54/62` (`87.1%`)** (`LS2_rot(x) = 1.0466`), while HARD phase ($\kappa(\mathbf{x}) \ge \kappa_c(L)$) has $\Delta_{\mathrm{OPT}}(\mathbf{x}) > 1$ in **`90/106` (`84.9%`)** (`LS2_rot(x) = 1.0931`).

### 3.3 Instrument 2 — Hu Precedence Trees & Online/Offline Bin Packing (`[C]`)

**Hu's Algorithm on Compressed Inverse Trees ($D = 20$):**
- `3x+1(1)`, `3x-1(-1)`, and `3x+5(5)` ($n = 855$, $\hat{\lambda} = 1.3250$) produce **bit-for-bit identical** optimal makespans (`430, 288, 218, 113, 62` for $m = 2, 3, 4, 8, 16$; `0` discrepancies).
- Across all `35/35` compressed tree-machine combinations (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1` $\times$ $m \in \{2,3,4,8,16\}$), **$C_{\max}^* - B_{\mathrm{cp}} = 0$ identically**.
- Depth scaling on $T_{3,1}^{\mathrm{comp}, -D}(1)$ ($D = 8 \to 28$, $n = 24 \to 8{,}472$): critical-path slack freezes at **`4`** ($m=4$, idle slots `16`, efficiency `0.9981` at $D=28$) and **`6`** ($m=8$, idle slots `48`, efficiency `0.9944` at $D=28$).
- Standard Collatz $C_{3,1}^{-28}(1)$ ($n = 2{,}208$): empirical branching rate `1.26453` matches the exact cubic root `1.26376` of $\lambda^3 = \frac{4}{3}\lambda + \frac{1}{3}$ to `0.06%`.

**Online vs Offline 1D Bin Packing ($N = 4096$):**

| Stream | `L1` | `FFD` | `BFD` | `BF` | `FF` | `NF` | `NF/FFD` | `FF/FFD` | `BF/FFD` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $I_{3,1}(12,4)$ (`3x+1,3x-1,3x+5,7x+1`) | 1920 | 1920 | 1920 | 1920 | 1920 | 2048 | **1.0667** (`16/15`) | 1.0000 | 1.0000 |
| $I_{5,1}(12,4)$ (`5x+1`, boundary shift) | 1920 | 1920 | 1920 | 1920 | 1921 | 2049 | 1.0672 | 1.0005 | 1.0000 |
| i.i.d. $\mathrm{Geom}(1/2)$, $C=4$ | 1925 | 1925 | 1925 | 1925 | 1925 | 2245 | 1.1658 | 1.0000 | 1.0000 |
| $I_{q,d}(12,6)$ (all 5 maps) | 1344 | 1344 | 1344 | 1344 | 1344 | 1536–7 | **1.1429** (`8/7`) | 1.0000 | 1.0000 |
| $I_{q,d}(12,8)$ (all 5 maps) | 1020 | 1020 | 1020 | 1020 | 1020 | 1152 | **1.1294** (`96/85`) | 1.0000 | 1.0000 |
| Drop $\sigma_{\mathrm{drop}}$ ($C=16$): `3x+1`/`3x-1`/`3x+5` | 809–812 | 809–812 | 809–812 | 809–812 | 809–812 | 971–975 | 1.196–1.205 | 1.0000 | 1.0000 |
| Drop $\sigma_{\mathrm{drop}}$ ($C=16$): `5x+1` / `7x+1` | 2105/2680 | 2105/2680 | 2105/2680 | 2105/2680 | 2105/2680 | 2851/3664 | 1.354 / 1.367 | 1.0000 | 1.0000 |
| Orbit $\{\log_2 T^t(x_0)\}$: **`3x+1, 3x-1, 3x+5` & `Kron(log2 3)`** | **2046** | **2048** | **2048** | **2071** | **2111** | **2894** | **1.4131** | 1.0308 | 1.0112 |
| Orbit $\{\log_2 T^t(x_0)\}$: **`5x+1` & `Kron(log2 5)`** | **2048** | **2049** | **2049** | **2071** | **2086** | **2706** | **1.3206** | 1.0181 | 1.0107 |
| Orbit $\{\log_2 T^t(x_0)\}$: **`7x+1` & `Kron(log2 7)`** | **2048** | **2049** | **2049** | **2069** | **2111** | **2729** | **1.3319** | 1.0303 | 1.0098 |
| `3x+1` Benford mantissa $2^{u_t} - 1$ | 1811 | 1812 | 1812 | 1847 | 1854 | 2401 | 1.3251 | 1.0232 | 1.0193 |
| i.i.d. $\mathrm{Unif}[0,1)$ (10-trial mean) | 2048 | 2065 | 2065 | 2101 | 2126 | 2726 | 1.3202 | 1.0293 | 1.0173 |

### 3.4 Instrument 3 — Stratified Real-Cycle Atlas (`[C]`, `[R]`)

Exhaustive search over $x \in [1, 200{,}000]$ (`3x+d`, odd $|d| \le 199$) and $x \in [1, 100{,}000]$ (`5x+d`, odd $|d| \le 99$) with $L \ge 5$, $\gcd(x_{\min}, d) = 1$, and primitive parity words discovered **`276` primitive cycles**:
- **`3x+d` (`206` cycles):** Stratum A ($d > 0$) = `92`, Stratum A ($d < 0$) = **`0`** (confirming `[P4b]`), Stratum B = **`114`** (`39` with $d > 0$, `75` with $d < 0$).
- **`5x+d` (`70` cycles).**
- **Bit-exact rotation invariance (`[C]`):** Across all **`3,809` cyclic shifts** of all `276` cycles and all `9` genuinely arrangement-sensitive observables (`LS2_rot`, `LS3_rot`, `NF4_rot`, `FF5_rot`, `Dopt_p`, `Dkk_p`, `LPT3_p`, `FFD6_p`, `Dkk_g2`), `max_abs_err = 0.000e+00`.

| Stratum | $N$ | $\max |Z_{\mathcal{P}(\mathbf{v})}|$ (arg) | $\max |t_{\mathcal{P}(\mathbf{v})}|$ | $\max |Z_{\mathcal{G}(L,S)}|$ (arg) | $\max |t_{\mathcal{G}(L,S)}|$ | Verdict |
|---|---:|---|---:|---|---:|---|
| `3x+d` All | 206 | `2.091` (`FF5_rot`) | 1.215 | `2.455` (`FFD6_p`) | 1.623 | Null |
| `3x+d` Stratum A ($d > 0$) | 92 | `1.914` (`FF5_rot`) | 2.230 | `1.555` (`Dopt_p`) | 1.515 | Null |
| `3x+d` Stratum B (All) | 114 | **`1.242`** (`FFD6_p`) | 2.056 | **`1.925`** (`FFD6_p`) | 2.135 | **Pure Null** |
| `3x+d` Stratum B ($d > 0$) | 39 | `1.061` (`Dkk_p`) | 0.943 | `2.520` (`Dkk_p`) | 1.703 | Null |
| `3x+d` Stratum B ($d < 0$) | 75 | `1.317` (`FFD6_p`) | 2.154 | `1.196` (`FFD6_p`) | 1.327 | Null |
| `5x+d` All | 70 | `1.503` (`Dkk_p`) | 1.783 | `1.248` (`LS2_rot`) | 2.303 | Null |

*(All `18` tests per stratum lie well below the Bonferroni $0.05$ threshold $|Z| \approx 3.00$; in `3x+d` Stratum B every pure-arrangement permutation score satisfies $|Z_{\mathcal{P}(\mathbf{v})}| \le 1.242$.)*

---

## 4. Refutations & Elimination Filter Entry (`Test 436`, `[R]`)

1. **`[R1]` Makespan / Number-Partitioning Blindness Barrier:** Raw cycle-weight makespan invariants (`OPT_m`, `LS_m`, `LPT_m`, `KK`, Mertens $\kappa(\mathbf{w})$) depend solely on $(q, \mathbf{v})$ and are strictly blind to $d$ (`[P1e]`). Meanwhile, the Baker–Mertens EASY-phase collapse $\kappa(\mathbf{x}) \le \log_2(3/2) + o(1) < 1$ (`[P1f]`) holds uniformly for all positive `3x+d` maps and is realized by existing `3x+5`, `3x+13`, and `3x-25` cycles.
2. **`[R2]` Inverse-Tree Precedence Scheduling Blindness Barrier:** Exact tree isomorphism (`[P2a]`) makes Hu's optimal makespan, critical-path slack, and parallel efficiency identically equal across `3x+1`, `3x-1`, and `3x+5`, while universal saturation $C_{\max}^* = B_{\mathrm{cp}} = \lceil n/m \rceil + O(\log m)$ holds for every odd prime $q$.
3. **`[R3]` Online & Offline 1D Bin-Packing Blindness Barrier:** Both $2$-adic valuation streams (`[P3a]`–`[P3b]`: zero-waste `OPT=FFD=BFD` and universal ruler cyclic shift across all odd $(q, d)$) and high-altitude log-orbit streams (`[P3c]`: bit-exact collapse to Kronecker rotation $\{t\{\log_2 q\}\}$ across `3x+1, 3x-1, 3x+5`) erase all dependence on the additive constant $d$.
4. **`[R4]` Real-Cycle Scheduling / Bin-Packing Null:** After eliminating offline multiset tautologies (`[P4a]`), all 9 rotation-invariant, arrangement-sensitive scheduling and bin-packing observables show zero statistically significant departure from $\mathcal{P}(\mathbf{v})$ or $\mathcal{G}(L, S)$ across all strata (`276` cycles).

**Elimination Filter Entry (`Test 436`):** Combinatorial scheduling ($P_m \| C_{\max}$, Graham LS/LPT, Karmarkar–Karp LDM, Mertens number-partitioning phase transitions, Hu precedence scheduling on inverse trees) and 1D online/offline bin packing (`NF/FF/BF/FFD/BFD/OPT`) are **CLOSED** as Collatz proof mechanisms (**0 LOC Lean**).

---

# Wave 186A-B — Continent 410 (`Test 437`): Sphere Packing, Kissing Numbers, Hermite Constant, Lattice Theta Series, Covering Radius & Spherical $t$-Designs on Collatz Lattices & Codes

> **Verdict (`[R]`, 0 LOC Lean):** **Fast-Kill Sealed (`Test 437`).** Euclidean sphere-packing geometry, lattice theta functions, Voronoi covering radii, and spherical harmonic $t$-designs on Collatz cycle lattices, $2$-adic/odd-prime congruence lattices, Construction-A codes, and Baker linear-form lattices yield **eight exact structural theorems (`[P]`)** and **exact Fincke–Pohst / Voronoi / Gegenbauer certification (`[C]`, `0` self-test discrepancies across $A_2, D_3, D_4, E_8$, Platonic solids, and the $E_8$ kissing $7$-design)**, yet suffer a **complete triple barrier (`[R]`)**:
> 1. **Central-Symmetry / Sign-Conjugacy Blindness (`[P][R]`):** Every Euclidean lattice invariant ($\lambda_1, \tau, \gamma, \Delta, \Theta_\Lambda, \mu, \lambda_1^*, \tau^*, \gamma^*, \mathrm{dist}(\mathbf{1}, \Lambda)$) and every $O(d)$-invariant spherical-code functional ($E_k, \theta_{\min}$, Welch coherence, Riesz $s$-energy) is **bit-for-bit blind to $d \mapsto -d$** (`3x+1` vs `3x-1`, which admits positive cycles `5` and `17`).
> 2. **Adelic & Local-Column Collapse (`[P][R]`):** Both $\Lambda_{\mathrm{cyc}}(\mathbf{v})$ and $\Lambda_{\mathrm{cyc}}^*(\mathbf{v})$ collapse to $O(1)$ Hermite ceilings ($\limsup \gamma(\Lambda_{\mathrm{cyc}}) \le 13/9$, $\limsup \gamma(\Lambda_{\mathrm{cyc}}^*) \le 9$, packing density $\Delta \sim L^{-L/2} \to 0$ super-exponentially), experiencing sharp Gaussian-heuristic phase transitions at $L_* = 26\pi e / 9 \approx 24.67$ (primal lock onto $\lambda_1^2 = 13$) and $L_*^* = 18\pi e \approx 153.72$ (dual lock onto $\lambda_1^* = 1$). Complete $2$-adic Syracuse spherical clouds lock bit-for-bit across all five maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), and Construction-A parity-graph packings lock universally to $d_H = 2, \Delta = \pi^k / (k! 2^{2k})$.
> 3. **Stratified Real-Cycle Atlas Null (`[C][R]`):** Across all `212` primitive positive cycles of `3x+d` ($|d| \le 199, L \ge 5$) and `78` of `5x+d` ($|d| \le 99, L \ge 5$), verified to `1.91e-14` (spherical/theta) and `0.00e+00` (exact Fincke–Pohst SVP) rotation invariance across `1,436` cyclic shifts, Stratum B ($x_{\min} \ge |d|$, `120` `3x+d` cycles) exhibits a **complete null across all 15 rotation-invariant lattice, theta, and spherical-design invariants** against both $\mathcal{P}(\mathbf{v})$ ($\max |Z| = 1.517$) and $\mathcal{G}(L, S)$ ($\max |Z| = 1.846$).

---

## 1. Self-Test Certification (`[C]`)

All computations use a standalone C11 engine (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `long double` 80-bit Gram–Schmidt with exact LLL $\delta = 0.99$, Schnorr–Euchner / Fincke–Pohst SVP/CVP/theta enumeration, exact $2^n - 1$ parity-coset Voronoi-relevant facet intersection for $n \in \{2,3,4\}$, and normalized Gegenbauer polynomials $\widetilde{C}_k^{((d-2)/2)}(t)$ for spherical $t$-designs).

| Benchmark Object | Exact Target | Computed Value | Discrepancy |
|---|---|---|---|
| $A_2$ root lattice | $\lambda_1^2=2, \tau=6, \gamma^2=4/3, \mu^2=2/3, |\mathcal{V}|=6$, $\Theta=[1,6,6,6,12]$ | $\lambda_1^2=2, \tau=6, \gamma^2=1.3333333333, \mu^2=0.6666666667, |\mathcal{V}|=6$, $\Theta=[1,6,6,6,12]$ | **`0`** |
| $A_3 = D_3$ (FCC) | $\lambda_1^2=2, \tau=12, \gamma^3=2, \mu^2=1, |\mathcal{V}|=12$, $\Theta=[1,12,6,24,12]$ | $\lambda_1^2=2, \tau=12, \gamma^3=2.0000000000, \mu^2=1.0000000000, |\mathcal{V}|=12$, $\Theta=[1,12,6,24,12]$ | **`0`** |
| $D_4$ root lattice | $\lambda_1^2=2, \tau=24, \gamma^4=4, \mu^2=1, |\mathcal{V}|=24$, $\Theta=[1,24,24,96,24]$ | $\lambda_1^2=2, \tau=24, \gamma^4=4.0000000000, \mu^2=1.0000000000, |\mathcal{V}|=24$, $\Theta=[1,24,24,96,24]$ | **`0`** |
| $E_8$ unimodular lattice | $\lambda_1^2=2, \det=1, \tau=240, \gamma^8=256$, $\Theta_{E_8}=1+240q^2+2160q^4+6720q^6+\dots$ | $\lambda_1^2=2, \det=1, \tau=240, \gamma^8=256.000000$, $\Theta=[1,240,2160,6720]$ | **`0`** |
| $E_8$ kissing shell on $S^7$ | Tight spherical $7$-design ($E_1=\dots=E_7=0, E_8=3/143$, $\theta_{\min}=\pi/3$) | $\max_{k\le 7}|E_k| = 2.13\times 10^{-15}$, $E_8=0.0209790210$, $\theta_{\min}=1.047198$ | **`0`** |
| Regular Tetrahedron ($S^2$) | Spherical $2$-design ($E_1=E_2=0$, $E_3=5/9$) | $|E_1|,|E_2| \le 9.71\times 10^{-17}$, $E_3=0.555555555556$ | **`0`** |
| Regular Octahedron ($S^2$) | Spherical $3$-design ($E_1=E_2=E_3=0$, $E_4=7/12$) | $E_1=E_2=E_3=0$, $E_4=0.583333333333$ | **`0`** |
| Regular Icosahedron ($S^2$) | Spherical $5$-design ($E_1=\dots=E_5=0$, $E_6=11/25=0.44$) | $\max_{k\le 5}|E_k| = 1.17\times 10^{-16}$, $E_6=0.440000000000$ | **`0`** |

---

## 2. Instrument 1 — Primal & Dual Collatz Cycle Lattices (`[P][C][R]`)

For odd $q \ge 3$ and parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($S = \sum v_t$, $D = 2^S - q^L \neq 0$), let $M_{\mathrm{cyc}}(\mathbf{v}) \in \mathbb{Z}^{L \times L}$ be the canonical Collatz cycle matrix $(M \mathbf{x})_t = 2^{v_t} x_{(t+1)\bmod L} - q x_t$, with $|\det M| = |D|$, primal lattice $\Lambda_{\mathrm{cyc}}(\mathbf{v}) = M_{\mathrm{cyc}}(\mathbf{v})\mathbb{Z}^L$, and dual lattice $\Lambda_{\mathrm{cyc}}^*(\mathbf{v}) = M_{\mathrm{cyc}}(\mathbf{v})^{-T}\mathbb{Z}^L$.

### Theorem 1 (`[P]` — Single-Congruence Primal & Korobov Dual Duality)
Let $w_s(\mathbf{v}) = q^{L-1-s} 2^{\sum_{u=0}^{s-1} v_u}$ ($0 \le s \le L-1$) be the Böhm–Sontacchi cycle weights (so $\sum_s w_s(\mathbf{v}) = C(\mathbf{v})$). Then:
$$\Lambda_{\mathrm{cyc}}(\mathbf{v}) = \left\{ \mathbf{y} \in \mathbb{Z}^L : \sum_{s=0}^{L-1} w_s(\mathbf{v})\, y_s \equiv 0 \pmod{|D|} \right\}, \qquad \Lambda_{\mathrm{cyc}}^*(\mathbf{v}) = \mathbb{Z}^L + \frac{1}{|D|}\mathbb{Z}\,\mathbf{w}(\mathbf{v}).$$
Moreover, a $(q x + d)$-cycle with parity vector $\mathbf{v}$ exists in $\mathbb{Z}^L$ if and only if $d \mathbf{1} \in \Lambda_{\mathrm{cyc}}(\mathbf{v})$; for $d = \pm 1$, this is equivalent to the exact CVP condition $\mathrm{dist}(\mathbf{1}, \Lambda_{\mathrm{cyc}}(\mathbf{v})) = 0$.

*Proof.* Row $k$ of $M^{-1}$ is explicitly $(M^{-1})_{(k+1+r)\bmod L, k} = q^r 2^{S - (v_k+\dots+v_{k+r})} / D$ ($0 \le r \le L-1$), so row $0$ of $D M^{-1}$ is precisely $\mathbf{w}(\mathbf{v})$. The homomorphism $\phi(\mathbf{y}) = \mathbf{w}(\mathbf{v})\cdot \mathbf{y} \bmod |D|$ is surjective because $\gcd(w_0, |D|) = \gcd(q^{L-1}, |2^S - q^L|) = 1$, and vanishes on every column of $M_{\mathrm{cyc}}(\mathbf{v})$ (giving $0$ for columns $j \ge 1$ and $2^S - q^L = D \equiv 0$ for $j = 0$). Since both $\ker(\phi)$ and $\Lambda_{\mathrm{cyc}}(\mathbf{v})$ have index $|D|$ in $\mathbb{Z}^L$, they coincide. Lattice duality immediately yields $\Lambda_{\mathrm{cyc}}^*(\mathbf{v}) = \mathbb{Z}^L + \frac{1}{|D|}\mathbb{Z}\mathbf{w}(\mathbf{v})$. $\square$

*Computational Check (`[C]`):* Direct $M^{-T}\mathbb{Z}^L$ vs single-generator Korobov basis $\mathbb{Z}^L + \frac{1}{|D|}\mathbb{Z}\mathbf{w}(\mathbf{v})$ tested across all `721` exhaustive necklaces ($q=3, L=2..6$; $q=5,7, L=2..5$): **`0` discrepancies** in $(\lambda_1^*, \tau^*)$. Benchmark CVP check (`dist(1, L)^2`): exact **`0.000000`** on `3x-1` cycles `5` and `17` and `5x+1` cycles `13` and `17`, vs **`1.000000`** on `3x+5` cycles `19` and `23` (`0` errors).

### Theorem 2 (`[P]` — Zero-Coordinate Barrier & Primal Shortest-Vector Dichotomy)
For every odd $q \ge 3$, $L \ge 2$, and $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with $v_{\min} = \min_j v_j$:
1. Every column $c_j$ of $M_{\mathrm{cyc}}(\mathbf{v})$ has $\|c_j\|_2^2 = 4^{v_{j-1}} + q^2$, whence $\lambda_1(\Lambda_{\mathrm{cyc}}(\mathbf{v}))^2 \le 4^{v_{\min}} + q^2$ ($= 13$ for $q = 3, v_{\min} = 1$).
2. **Zero-Coordinate Barrier:** Every $\mathbf{z} \in \mathbb{Z}^L \setminus \{\mathbf{0}\}$ with at least one zero coordinate satisfies $\|M_{\mathrm{cyc}}(\mathbf{v}) \mathbf{z}\|_2^2 \ge 4^{v_{\min}} + q^2$, with equality if and only if $\mathbf{z} = \pm \mathbf{e}_j$ with $v_{j-1} = v_{\min}$.
3. Consequently, every **shortcut vector** $\mathbf{y} = M_{\mathrm{cyc}}(\mathbf{v})\mathbf{z}$ with $\|\mathbf{y}\|_2^2 < 4^{v_{\min}} + q^2$ must be **globally supported** ($z_t \neq 0$ for all $0 \le t < L$).

*Proof.* Decompose $\mathrm{supp}(\mathbf{z}) \subsetneq \mathbb{Z}/L\mathbb{Z}$ into $m \ge 1$ maximal contiguous cyclic runs $[r_i, s_i]$ ($z_{r_i-1} = z_{s_i+1} = 0$). Because $L \ge 2$, the left boundary row $r_i - 1$ (contributing $4^{v_{r_i-1}} z_{r_i}^2 \ge 4^{v_{\min}}$) and right boundary row $s_i$ (contributing $q^2 z_{s_i}^2 \ge q^2$) are distinct. Thus $m \ge 2$ gives $\ge 2(4^{v_{\min}} + q^2)$. For $m = 1$ and run length $1$ ($r = s$), $\|M\mathbf{z}\|_2^2 = (4^{v_{r-1}} + q^2)z_r^2 \ge 4^{v_{\min}} + q^2$ with equality iff $|z_r|=1, v_{r-1}=v_{\min}$. For $m = 1$ and run length $\ge 2$ ($r \neq s$), either $|z_s| \ge 2$ (giving $\ge 4q^2 + 4^{v_{\min}}$) or $|z_s| = 1$, in which case row $s - 1$ has $2^{v_{s-1}} z_s - q z_{s-1} = \pm 2^{v_{s-1}} - q z_{s-1} \neq 0$ (since odd $q \ge 3$ cannot divide $2^{v_{s-1}}$), adding $\ge 1$ and yielding $\|M\mathbf{z}\|_2^2 \ge 4^{v_{\min}} + q^2 + 1$. $\square$

*Computational Check (`[C]`):* **`0` violations** across all `721` exhaustive necklaces ($537$ for $q=3, L=2..7$; $92$ each for $q=5,7, L=2..5$).

### Theorem 3 (`[P]` — Exact Local Primal Theta-Series $n$-Gram Formulas for $q = 3$)
For $q = 3$ and $v_{\min} = 1$, letting $N_k^{\mathrm{loc}}(\mathbf{v}) = |\{\mathbf{y} = M\mathbf{z} \in \Lambda_{\mathrm{cyc}}(\mathbf{v}) : \|\mathbf{y}\|_2^2 = k,\; \exists t\, z_t = 0\}|$, the first three local shells of $\Theta_{\Lambda_{\mathrm{cyc}}}(u)$ are **exact cyclic $n$-gram counters**:
- $N_{13}^{\mathrm{loc}}(\mathbf{v}) = 2\,\#\{j : v_j = 1\}$ (purely multiset-dependent),
- $N_{14}^{\mathrm{loc}}(\mathbf{v}) = 2\,\#\{j : v_j = 1,\; v_{j+1} \in \{1,2\}\}$ ($L \ge 3$, genuinely arrangement-sensitive),
- $N_{15}^{\mathrm{loc}}(\mathbf{v}) = 2\,\#\{j : v_j = 1,\; v_{j+1}, v_{j+2} \in \{1,2\}\}$ ($L \ge 4$) $+ \; 2\,\#\{j : (v_j, v_{j+1}, v_{j+2}, v_{j+3}) = (1,1,1,3)\}$ ($L \ge 5$).

*Proof.* For a single zero-bounded run $[r, s]$, $|z_r| = |z_s| = 1$ and $v_{r-1} = 1$ are forced for norm $\le 15$, leaving an intermediate sum $\Sigma = \sum_{t=r}^{s-1} (2^{v_t} z_{t+1} - 3 z_t)^2 \in \{0, 1, 2\}$. Both endpoints $t = r$ ($|z_r|=1$) and $t = s-1$ ($|z_s|=1$) are forced nonzero because $3 \nmid 2^{v_t}$ and $2^{v_t} \nmid 3$. Thus $\Sigma = 1$ forces $s - r = 1$ and $|2^{v_r} - 3| = 1 \iff v_r \in \{1,2\}$, giving $N_{14}^{\mathrm{loc}}$. For $\Sigma = 2$, either $s - r = 2$ with $|z_{r+1}| = 1$ and $v_r, v_{r+1} \in \{1,2\}$, or a chain of vanishing middle terms $2^{v_t} z_{t+1} = 3 z_t$ connects $|z_r|=1$ to $|z_s|=1$. If $k \ge 1$ middle terms vanish, $2^{\sum_{i=1}^k v_i} \mid z_{r+1}$ and $3^k \mid z_{s-1}$ with $|2^{v_r} z_{r+1} - 3| = 1 \implies 2^{v_r} z_{r+1} \in \{2,4\} \implies k=1, v_r = 1, z_{r+1} = 2, v_{r+1} = 1, z_{r+2} = 3$, and $|2^{v_{r+2}} \cdot 1 - 9| = 1 \implies v_{r+2} = 3$, producing uniquely the $4$-gram $(1,1,1,3)$ via $\mathbf{z} = \pm(1,2,3,1)$. $\square$

*Computational Check (`[C]`):* **`0` mismatches** across all `537` exhaustive $q=3$ necklaces ($L=2..7$) and all sampled critical-slope vectors ($L=8..14$).

### Theorem 4 (`[P][C]` — Primal & Dual Hermite Collapse, Packing Density Decay & $L \approx 25$ Phase Transition)
For every critical-slope parity sequence ($q = 3, v_{\min} = 1$, $|2^S - 3^L|^{2/L} \to 9$, which holds unconditionally by Baker's theorem $|2^S - 3^L| \ge 3^L L^{-C}$):
1. **Primal & Dual Hermite Collapse (`[P]`):**
   $$\limsup_{L \to \infty} \gamma(\Lambda_{\mathrm{cyc}}(\mathbf{v})) \le \frac{13}{9} \approx 1.4444, \qquad \limsup_{L \to \infty} \gamma(\Lambda_{\mathrm{cyc}}^*(\mathbf{v})) \le 9, \qquad \lambda_1(\Lambda_{\mathrm{cyc}})\,\lambda_1(\Lambda_{\mathrm{cyc}}^*) \le \sqrt{13},$$
   because $\lambda_1(\Lambda_{\mathrm{cyc}})^2 \le 13$ and $\mathbb{Z}^L \subset \Lambda_{\mathrm{cyc}}^* \implies \lambda_1(\Lambda_{\mathrm{cyc}}^*) \le 1$. Both packing densities vanish super-exponentially as $\Delta = \Theta(L^{-L/2})$ (exponentially below Minkowski–Hlawka optimal lattices $\gamma_L = \Theta(L), \Delta = 2^{-O(L)}$).
2. **Sharp Dimension Phase Transitions (`[C][H]`):** On critical-slope lattices ($\det \approx 3^L$), the Gaussian heuristic $\lambda_1^{\mathrm{GH}}(\Lambda_{\mathrm{cyc}})^2 = \frac{9}{2\pi e} L$ crosses the local column ceiling $13$ at **$L_* = \frac{26\pi e}{9} \approx 24.67$** (and $\mathrm{Vol}(B_2^L(\sqrt{13})) / 3^L$ drops from $1.020$ at $L=20$ to $0.0556$ at $L=26$), while the dual heuristic $\lambda_1^{\mathrm{GH}}(\Lambda_{\mathrm{cyc}}^*) = \frac{1}{3}\sqrt{\frac{L}{2\pi e}}$ crosses $1$ at **$L_*^* = 18\pi e \approx 153.72$**.

Exact Fincke–Pohst certification of the primal phase transition across critical-slope $q=3$ samples (`[C]`):

| $L$ | $S$ | Mean $\lambda_1^2$ | Global Shortcuts ($\lambda_1^2 < 13$) | Mean $\gamma(\Lambda_{\mathrm{cyc}})$ | Ceiling $13/|D|^{2/L}$ | Mean $\lambda_1(\Lambda^*)$ | Mean $\gamma(\Lambda^*)$ | Exact SVP |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 8 | 13 | 5.325 | `40/40` (100%) | 0.8379 | 2.0456 | 0.3912 | 0.9764 | `40/40` |
| 12 | 19 | 4.925 | `40/40` (100%) | 1.1220 | 2.9616 | 0.5141 | 1.1634 | `40/40` |
| 16 | 25 | 10.225 | `40/40` (100%) | 1.3724 | 1.7449 | 0.4090 | 1.2517 | `40/40` |
| 20 | 32 | 12.400 | `6/15` (40%) | 1.5947 | 1.6718 | — | — | `15/15` |
| 24 | 38 | 11.533 | `13/15` (87%, convergent dip) | 1.7329 | 1.9533 | — | — | `15/15` |
| 26 | 41 | **13.000** | **`0/8` (0%)** | **1.6851** | **1.6851** | — | — | `8/8` |
| 28 | 44 | **13.000** | **`0/8` (0%)** | **1.6038** | **1.6038** | — | — | `8/8` |

*Low-dimensional exact Voronoi covering radii (`L = 2, 3, 4`, `[C]`):* On the three cyclic arrangements of the identical multiset $\{1,1,2,3\}$ ($L=4, S=7, D=47$), every invariant is genuinely arrangement-sensitive while satisfying Banaszczyk's transference bound $1 \le 2\mu(\Lambda)\lambda_1(\Lambda^*) \le 4$:
- `(1,1,2,3)`: $\lambda_1^2=6, \mu^2=5.1539, \rho_{\mathrm{cov}}=1.8536, \lambda_1^{*2}=0.12721, 2\mu\lambda_1^*=1.6194, |\mathcal{V}|=28, \mathrm{dist}(\mathbf{1},\Lambda)^2=3$;
- `(1,2,1,3)`: $\lambda_1^2=6, \mu^2=5.1050, \rho_{\mathrm{cov}}=1.8448, \lambda_1^{*2}=0.10457, 2\mu\lambda_1^*=1.4613, |\mathcal{V}|=28, \mathrm{dist}(\mathbf{1},\Lambda)^2=2$;
- `(1,1,3,2)`: $\lambda_1^2=3, \mu^2=6.5962, \rho_{\mathrm{cov}}=2.9656, \lambda_1^{*2}=0.07153, 2\mu\lambda_1^*=1.3738, |\mathcal{V}|=24, \mathrm{dist}(\mathbf{1},\Lambda)^2=2$.

### Theorem 5 (`[P][R]` — Central-Symmetry Sign-Conjugacy Blindness)
Because $\Lambda_{\mathrm{cyc}}(\mathbf{v}) = -\Lambda_{\mathrm{cyc}}(\mathbf{v})$ depends only on $(q, \mathbf{v})$ and $M_{\mathrm{cyc}}(\mathbf{v})(-\mathbf{x}) = (-d)\mathbf{1} \iff M_{\mathrm{cyc}}(\mathbf{v})\mathbf{x} = d\mathbf{1}$, **every Euclidean lattice invariant** of $\Lambda_{\mathrm{cyc}}$ and $\Lambda_{\mathrm{cyc}}^*$ (including $\mathrm{dist}(\mathbf{1}, \Lambda_{\mathrm{cyc}})$) is identically blind to $d \mapsto -d$, failing the mandatory `3x-1` control (`5`, `17`).

---

## 3. Instrument 2 — Baker, $2$-Adic Congruence, Construction-A & Spherical $t$-Designs (`[P][C][R]`)

### 3.1 Baker Linear-Form & $2$-Adic Syracuse Congruence Lattices (`[P][C]`)
- **2D & 3D Baker Lattices (`[C]`):** Across $q \in \{3, 5, 7\}$ and $W \in \{10^1, \dots, 10^5\}$, 2D Baker lattices $\mathrm{span}_{\mathbb{Z}}\{(1, W\ln 2), (0, -W\ln q)\}$ produce exact continued-fraction convergents as shortest vectors (`q=3`: $(-3,-2), (8,5), (-19,-12), (84,53)$), with sharp Hermite dips ($\gamma = 0.4611$ vs $A_2$ optimal $1.1547$, $\rho_{\mathrm{cov}} = 2.290$) at large partial quotients, and 3D Baker lattices $(a\ln 2 - b\ln q + c\ln p)$ yield generic 14-facet Voronoi cells ($\gamma \in [0.307, 0.901]$ vs $D_3$ optimal $1.260$). All Baker lattices are **100% independent of $d$ (`[R]`)**.
- **$2$-Adic Syracuse Step Congruence Lattices (`[P][C]`):** For $r$-step Syracuse congruence lattices $\Lambda_{\mathrm{step}}(q, \mathbf{v}; M) = \{\mathbf{x} \in \mathbb{Z}^{r+1} : 2^{v_t} x_{t+1} - q x_t \equiv 0 \pmod{2^M}\}$, oddness of $q$ fixes $\det \Lambda_{\mathrm{step}} = 2^{rM}$ independently of $d$, and central symmetry forces $\mathrm{dist}(t_{+d}, \Lambda_{\mathrm{step}}) = \mathrm{dist}(t_{-d}, \Lambda_{\mathrm{step}})$ identically (`|CVP(d=+1) - CVP(d=-1)| = 0.00e+00` across 3D/4D $q=3,5,7$, $M=6$).

### Theorem 6 (`[P][C]` — Universal Construction-A Parity-Graph Packing Density)
For every $k \ge 2$ and every odd $(q, d)$, the $2$-adic parity-graph code $\mathcal{C}_{\mathrm{graph}}(k, q, d) = \{(\mathrm{bin}_k(x), \Phi_k^{(q,d)}(x)) : x \in \mathbb{Z}/2^k\mathbb{Z}\} \subset \mathbb{F}_2^{2k}$ has exact minimum Hamming distance **$d_H = 2$**, locking its Construction-A periodic packing $\mathcal{P}_A = \mathcal{C}_{\mathrm{graph}} + 2\mathbb{Z}^{2k}$ at $\lambda_1^2 = 2$ and universal map-independent sphere-packing density
$$\Delta(\mathcal{P}_A(\mathcal{C}_{\mathrm{graph}}(k, q, d))) = \frac{\pi^k}{k!\, 2^{2k}}.$$
*Proof.* Flipping the MSB $x \mapsto x \oplus 2^{k-1}$ leaves the first $k-1$ bits of $x$ and hence the first $k-1$ parity outputs unchanged, while flipping the $k$-th parity bit (because $\Phi_k^{(q,d)}$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$), giving $d_H \le 2$. Conversely, $d_H \ge 2$ since distinct inputs $x \neq y$ have distinct bijective images $\Phi_k(x) \neq \Phi_k(y)$, contributing $\ge 1$ bit difference in each half. Thus $\lambda_1^2 = \min(4, d_H) = 2$ and $\det_{\mathrm{eff}} = 2^{2k}/2^k = 2^k$. $\square$

*Computational Check (`[C]`):* Verified across all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) at $k=3$ ($\Delta = 0.080746$) and $k=4$ ($\Delta = 0.015854$). Notably, `3x-1` has strictly smaller $\mathbb{F}_2$-linear span dimension (`3/6` at $k=3$ — an exact $[6,3,2]$ linear code — and `5/8` at $k=4$, vs `4/6` and `6/8` for `3x+1, 3x+5, 5x+1, 7x+1`) due to carry suppression on $-1$.

### Theorem 7 (`[P][C]` — Exact Spherical $t$-Designs & $2$-Adic / $O(d)$ Universality)
1. **Hypercube $3$-Design (`[P]`):** For every $d \ge 3$ and odd $(q, d')$, the normalized $2$-adic parity cloud $\{(2\Phi_d^{(q,d')}(x) - \mathbf{1})/\sqrt{d}\}$ equals $\{\pm 1/\sqrt{d}\}^d \subset S^{d-1}$, an **exact spherical $3$-design** ($E_1 = E_2 = E_3 = 0, E_4 > 0$), verified across all 5 maps at $d = 3, 4, 6$ (`max diff = 5.55e-17`).
2. **$2$-Adic Cylinder Universality & $\mathbf{1}^\perp$ Spherical $2$-Design (`[P]`):** On any complete $2$-adic cylinder $(\mathbb{Z}/2^K\mathbb{Z})^\times$ restricted to exact valuation sums $\sum_{t=0}^{d-1} v_t(x) \le K-1$, the multiset of $d$-step Syracuse valuation tuples $\mathbf{v}^{(d)}(x)$ is **identical for ALL odd $(q, d')$** (each valid tuple occurs with exact multiplicity $2^{K-1-\sum v_t}$, independent of $q$ and $d'$, and for fixed $q$ via $2$-adic unit conjugacy $x \mapsto d_2 d_1^{-1} x$). Because this distribution is $S_d$-permutation symmetric, projecting $\mathbf{v}^{(d)}$ onto $\mathbf{1}^\perp \cong \mathbb{R}^{d-1}$ and normalizing to $S^{d-2}$ yields an **exact spherical $2$-design** ($E_1 = 0$ by centering, $E_2 = 0$ by Schur's Lemma on the irreducible standard representation of $S_d$, and $E_3 > 0$ from $\mathrm{Geom}(1/2)$ skewness).
   - *Verified (`[C]`, $K = 11$):*
     - $d = 4$ ($N = 780$ on $S^2$): $E_1 = 1.90\times 10^{-17}$, $E_2 = 6.89\times 10^{-16}$, $E_3 = 0.115497$, 5-map max diff $= 8.35\times 10^{-15}$.
     - $d = 5$ ($N = 605$ on $S^3$): $E_1 = 1.04\times 10^{-16}$, $E_2 = -6.86\times 10^{-16}$, $E_3 = 0.088627$, 5-map max diff $= 3.23\times 10^{-15}$.
3. **Odd-Prime $d' \mapsto -d'$ Isometry & Red-Team Ray-Bunching Refutation (`[P][R]`):** On centered odd-prime residue clouds $(x, T_p(x), \dots, T_p^{d-1}(x)) \in (-\frac{p}{2}, \frac{p}{2})^d$ normalized to $S^{d-1}$, the map $x \mapsto -x \bmod p$ conjugates $T_{q, d'}$ to $T_{q, -d'}$ via the orthogonal inversion $-I_d \in O(d)$, forcing **bit-exact equality (`0.00e+00` diff across $p \in \{17, 31, 61, 101, 127\}$)** between `3x+1` and `3x-1` for all $E_1..E_6, \theta_{\min}$, Welch ratio, and Riesz/Coulomb energy. Moreover, the apparent $5\times$ smaller packing angle of `3x+1` over `3x+5` at $p = 127$ ($\theta_{\min} = 0.00115$ vs $0.00603$, Coulomb $1.797$ vs $1.125$) is **refuted (`[R]`)** as trivial linear-ray bunching of unwrapped small odd residues $x_0 = 4k+3 \mapsto (4k+3, 6k+5, 9k+8)$ converging to $\frac{(4,6,9)}{\sqrt{133}}$ at spacing $\theta_{\min} = \Theta(|d|/p^2)$ (shared identically by `3x-1` on the antipodal ray).

---

## 4. Instrument 3 — Stratified Real-Cycle Atlas (`[P][C][R]`)

### Theorem 8 (`[P]` — Empty Negative Stratum A for `3x+d`)
For every $d < 0$, every positive cycle of $T_{3,d}$ satisfies $x_{\min} \ge |d|$ (strictly $> |d|$ for $L \ge 2$). *Proof:* $3 x_{\min} - |d| = 2^v x' \ge 2 x_{\min} \implies x_{\min} \ge |d|$. $\square$

### Atlas Summary & Bit-Exact Rotation Invariance (`[C]`)
- **Enumerated primitive positive cycles ($L \ge 5$, $\gcd(x_{\min}, |d|) = 1$):**
  - `3x+d` ($|d| \le 199$, odd, $3 \nmid d$): **`212`** cycles (`max L = 80`, `125` with $L \le 14$): $d > 0$ Stratum A (`92`), $d > 0$ Stratum B (`41`), $d < 0$ Stratum A (**`0`**, exact match to Theorem 8), $d < 0$ Stratum B (`79`), Combined Stratum B (**`120`**, `72` exact Fincke–Pohst SVP at $L \le 14$).
  - `5x+d` ($|d| \le 99$, odd, $5 \nmid d$): **`78`** cycles (Stratum A: `19`, Stratum B: `59`).
- **Bit-exact cyclic rotation invariance (`1,436` cyclic shifts checked):**
  - All 10 local theta-shell & spherical-code invariants ($N_{14}^{\mathrm{loc}}/(2L)$, $N_{15}^{\mathrm{loc}}/(2L)$, step-drift $X_3(\mathbf{v}) \subset S^2$ residuals $E_1..E_4$, centered-altitude $Y_3(\mathbf{v}) \subset S^2$ $E_2, \theta_{\min}$, Welch ratio, Coulomb $s=1$ energy): **`max_fast_diff = 1.91e-14`**.
  - All 5 exact Fincke–Pohst primal/dual lattice SVP invariants ($\lambda_1^*, \gamma^*, \tau^*, \lambda_1^2$, Banaszczyk $\lambda_1 \lambda_1^*$): **`max_lat_diff = 0.00e+00`**.

### Stratified Null Results (`3x+d` Stratum A vs Stratum B, `150` null draws/cycle for fast invariants, `20–40` for exact SVP)

| Invariant (all strictly rotation-invariant) | `3x+d` $d>0$ StrA (`92`) $Z(\mathcal{P}) / Z(\mathcal{G})$ | `3x+d` $d>0$ StrB (`41`) $Z(\mathcal{P}) / Z(\mathcal{G})$ | `3x+d` $d<0$ StrB (`79`) $Z(\mathcal{P}) / Z(\mathcal{G})$ | `3x+d` **Combined StrB (`120`)** $Z(\mathcal{P}) / Z(\mathcal{G})$ | `5x+d` StrB (`59`) $Z(\mathcal{P}) / Z(\mathcal{G})$ |
|---|---:|---:|---:|---:|---:|
| `Theta_N14/2L` | `+2.017 / +1.616` | `-0.443 / +0.771` | `-0.140 / -0.558` | **`-0.377 / +0.009`** | `-2.006 / -2.104` |
| `Theta_N15/2L` | `+2.033 / +1.864` | `-0.268 / +0.893` | `+0.314 / -0.057` | **`+0.092 / +0.485`** | `-0.263 / -0.226` |
| `X3_E1` | `-1.243 / -1.840` | `-0.932 / +1.352` | `-0.075 / -0.117` | **`-0.606 / +0.699`** | `+1.266 / -0.176` |
| `X3_E2` | `-0.891 / -0.731` | `-0.291 / +0.045` | `-0.962 / -0.950` | **`-0.951 / -0.743`** | `-1.454 / -1.975` |
| `X3_E3` | `+0.439 / -0.435` | `-0.587 / -0.134` | `+0.321 / -0.013` | **`-0.083 / -0.089`** | `-0.919 / -1.558` |
| `X3_E4` | `-0.589 / -0.824` | `-0.114 / -0.075` | `+0.179 / +0.459` | **`+0.078 / +0.328`** | `+2.332 / +2.227` |
| `Y3_E2` | `+1.522 / +2.139` | `-0.838 / -0.355` | `+0.615 / +0.412` | **`+0.009 / +0.126`** | `+1.706 / +1.181` |
| `Y3_theta_min` | `+0.965 / +0.898` | `-0.050 / -0.654` | `-0.019 / +0.162` | **`-0.045 / -0.253`** | `+0.247 / +0.471` |
| `Y3_WelchRat` | `+0.296 / +0.340` | `+0.589 / +0.406` | `-0.841 / -0.307` | **`-0.337 / -0.012`** | `+0.025 / +0.458` |
| `Y3_CoulombS1` | `+0.126 / +1.180` | `-0.709 / +0.654` | `+1.404 / +1.237` | **`+0.724 / +1.386`** | `+1.207 / +0.292` |
| `Dual_l1*` ($L\le 14$) | `-0.813 / -1.139` | `+0.562 / +0.998` | `+1.378 / +1.474` | **`+1.477 / +1.775`** (`n=72`) | `-0.084 / +0.672` |
| `Dual_gamma*` ($L\le 14$) | `-0.730 / -1.255` | `+0.541 / +1.021` | `+1.436 / +1.543` | **`+1.517 / +1.846`** (`n=72`) | `-0.059 / +0.591` |
| `Dual_tau*` ($L\le 14$) | — (`const 2`) | `-0.160 / +0.000` | `-0.275 / +0.000` | **`-0.317 / +0.000`** (`n=3`) | — (`const 2`) |
| `Primal_l1^2` ($L\le 14$) | `+0.564 / +0.052` | `+1.591 / +1.703` | `+0.549 / +0.413` | **`+1.179 / +1.189`** (`n=65`) | `+0.277 / +0.284` |
| `Banaszczyk` ($L\le 14$) | `-0.695 / -1.065` | `+0.983 / +1.526` | `+1.118 / +1.157` | **`+1.455 / +1.762`** (`n=72`) | `+0.092 / +0.488` |

*Key Atlas Observations (`[C][R]`):*
1. **Complete Stratum B Null:** On `3x+d` Combined Stratum B (`120` cycles), all `10` fast invariants satisfy $|\text{mean } z| \le 0.127$ and $|Z(\mathcal{P})| \le 0.951, |Z(\mathcal{G})| \le 1.386$; all `5` exact Fincke–Pohst SVP invariants ($L \le 14$, `72` cycles) satisfy $|Z(\mathcal{P})| \le 1.517, |Z(\mathcal{G})| \le 1.846$ (null after Bonferroni correction over 15 invariants).
2. **Stratum A Selection Confound Exposed:** Mild $+2.0\sigma$ excursions in `3x+d` ($d>0$) Stratum A (`Theta_N14/2L`, `Theta_N15/2L`, `Y3_E2`) vanish completely in Stratum B (`-0.377, +0.092, +0.009`), confirming small-cycle funnel selection bias when $x_{\min} < |d|$. Moreover, `44/47` Stratum A cycles at $L \le 14$ already sit in the super-critical local-column regime ($\lambda_1^2 = 13$ constantly) because $2^S \gg 3^L$.
3. **Dual Kissing Collapse:** On `69/72` Stratum B cycles ($L \le 14$) and `47/47` Stratum A cycles, $\tau(\Lambda_{\mathrm{cyc}}^*) = 2$ (unique $\pm u$ shortest Korobov vector) identically on real cycles and null draws.

---

## 5. Fast-Kill Verdict & Elimination Filter Summary (`[R]`)

Continent 410 (**Test 437**: Sphere Packing, Kissing Numbers, Hermite Constant, Lattice Theta Series, Covering Radius & Spherical $t$-Designs) is **decisively sealed with 0 LOC Lean**:
- **Exact Structural Theorems Established (`[P]`):** 8 proved theorems covering primal/dual single-congruence Korobov duality, zero-coordinate shortest-vector barrier, exact $n$-gram local theta shells $N_{13}^{\mathrm{loc}}, N_{14}^{\mathrm{loc}}, N_{15}^{\mathrm{loc}}$, primal/dual Hermite collapse ($\le 13/9$ and $\le 9$), universal Construction-A parity-graph packing density $\pi^k/(k! 2^{2k})$, exact $3$-design hypercube and $2$-design $\mathbf{1}^\perp$ Syracuse spherical clouds, $d \mapsto -d$ orthogonal-inversion isometry, and empty negative Stratum A.
- **Why No Positive Engine Survives (`[R]`):** All Euclidean lattice packing/covering/theta functionals are centrally symmetric and therefore identically blind to `3x+1` vs `3x-1`; $2$-adic Syracuse spherical designs and Construction-A packings are universal across all odd $(q, d)$; Baker lattices are $d$-blind; and real Stratum B cycles are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and compositions $\mathcal{G}(L, S)$ across all 15 rotation-invariant lattice, theta, and spherical-design probes.
- **Replay Certification (`[C]`):** Complete 4-binary C11 suite (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary) passes with exit code `0`, `0` discrepancies, in `11.02s` total wall time.
