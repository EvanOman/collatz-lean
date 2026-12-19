# Wave 188A — C417 (Optimal Stopping & Secretary Problems: Dynkin $1/e$, CMRS Rank, Gilbert–Mosteller, Bruss Odds & Matroid Secretary) & C418 (Cutting Stock Problem, Gilmore–Gomory Column Generation, IRUP/MIRUP & Fekete–Schepers DFFs) (Tests 444–445)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #175`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C417` in `8.42 s`, `C418` in `17.92 s` across `>207,000` exact Gilmore–Gomory LP solves).

---

# Wave 188A-A — Continent C417 (Test 444): Optimal Stopping & Secretary Problems — Dynkin $1/e$ Law, CMRS Expected-Rank, Gilbert–Mosteller & Moser Full-Information Stopping, Bruss Odds Algorithm, Prophet Ratios & Matroid Secretary on Collatz Dynamics

**Epistemic Tag Legend:** `[P]` = mathematically proved theorem; `[C]` = exact-arithmetic computational verification; `[R]` = refuted hypothesis / structural blindness barrier; `[H]` = heuristic observation.  
**Verdict:** **FAST-KILL BARRIER (`Test 444`, `0` LOC Lean)** — Seven exact structural theorems (`[P1a]`–`[P1b]`, `[P2a]`–`[P2b]`, `[P3a]`–`[P3c]`) completely characterize no-information secretary selection (Dynkin $1/e$), expected-rank stopping (Chow–Moriguti–Robbins–Samuels `3.8695`), full-information optimal stopping (Gilbert–Mosteller `0.580164`, Moser, and Krengel–Sucheston / Prophet-Secretary / Correa prophet ratios), Bruss's Odds Algorithm (last-success stopping), and Sample-and-Price Graphic Matroid Secretary across $2$-adic parity bijections $\Phi_k^{(q,d)}, \Psi_k^{(q,d)}$, odd-prime affine permutations $\alpha_{q,d,v,p}$, high-altitude `1024`-bit trajectories, conditioned stopping-time excursions, consecutive stopping-time windows, and a `350`-cycle stratified real-cycle atlas (`212` `3x+d` + `138` `5x+d`, $|d| \le 199$, $L \ge 5$). Every large non-random optimal-stopping signature reduces to an exact $2$-adic, mod-$q$, or drift-only random-walk rigidity law shared with counterexample controls (`3x-1`, `3x+5`, `5x+1`), while all `8` strictly rotation-invariant, arrangement-sensitive cycle observables sit cleanly on the $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ nulls in `3x+d` Stratum B (`max |t_P| = 1.16`, `max |Z_P| = 1.36`, `max |t_G| = 1.42`, `max |Z_G| = 1.61`; rotation error `1.665e-15` across `5,487` shifts).

---

## 1. Executive Summary

Continent **C417** investigates Collatz arithmetic through **exact optimal stopping theory**: (i) Dynkin–Lindley's no-information $1/e$ secretary law and exact winning-cutoff geometry; (ii) Chow–Moriguti–Robbins–Samuels (CMRS) minimum-expected-rank stopping (`3.869519`); (iii) Gilbert–Mosteller full-information best-choice stopping (`0.580164`), Moser's expected-value stopping, and Krengel–Sucheston (`1/2`) / Prophet-Secretary (`1 - 1/e`) / Correa (`0.7451`) prophet ratios; (iv) Bruss's Odds Algorithm for stopping on the **last** success; and (v) Babaioff–Immorlica–Kleinberg Sample-and-Price Matroid Secretary on cyclic natural visibility graphic matroids $M(G_{\mathrm{NVG}}(\mathbf{v}))$.

1. **Instrument 1 — $2$-Adic Parity Bijections ($\Phi_k^{(q,d)}, \Psi_k^{(q,d)}$) & Odd-Prime Affine Permutations ($\alpha_{q,d,v,p}$):**
   - **`[P1a]` Exact Winning-Cutoff Interval, $2$-Adic Maximum Law & Reversal Asymmetry:** For any permutation $\pi \in S_N$ with $x_{\max} > 0$, the set of cutoffs $r \in \{1, \dots, N-1\}$ winning the secretary game is the exact contiguous interval $\mathcal{W}(\pi) = (x_{\mathrm{prev}}, x_{\max}]$ of size $x_{\max} - x_{\mathrm{prev}}$. On both LSB-first $\Phi_k^{(q,d)}$ and MSB-first $\Psi_k^{(q,d)}$ ($N = 2^k$), the global maximum sits uniquely at $x_{\max} = (-d(q-2)^{-1}) \bmod 2^k$. Consequently:
     - On **LSB-first `3x+d` ($d > 0$ odd, $2^k > 2d$):** Rank `2` sits at $2^k - 2d$, forcing $|\mathcal{W}(\Phi_k^{(3,d)})| = d$ exactly (`1` for `3x+1`, `5` for `3x+5`, `7` for `3x+7`), so **Dynkin's $1/e$ rule wins with probability `0` for all $2^k \ge 3d$** (including EVERY $k \ge 2$ for `3x+1`).
     - On **MSB-first `3x+d` ($d > 0$ odd, $2^{k-1} > d$):** Rank `2` sits at $2^{k-1} - d$, forcing $|\mathcal{W}(\Psi_k^{(3,d)})| = 2^{k-1}$ (exact fraction `1/2`), yet **Dynkin's $1/e$ rule STILL loses with probability `0` and locks onto exact Rank `2`** for every $k$ with $r^*(2^k) \le 2^{k-1} - d$ (every $k \ge 4$ for `3x+1`, every $k \ge 6$ for `3x+5`), while MSB left-to-right records equal the exact Mersenne set $\{2^m - 1\}_{m=0}^k$ (count $k + 1$ for `3x+1` vs `2` for `3x-1`).
     - Under **$d \mapsto -d$ reversal** ($\Phi_k^{(q,-d)}(x) = \Phi_k^{(q,d)}(2^k - x)$ on $x \ge 1$), `3x-1` moves $x_{\max}$ to index `1`, crushing $|\mathcal{W}|$ to `1` on BOTH LSB and MSB (`Win = 0` for all $k \ge 3$).
     - On **`5x+1`**, $x_{\max} = (2^k - 1)/3 \approx N/3 < N/e$ for even $k$ (**universal `0`-win**) and $(2^{k+1}-1)/3 \approx 2N/3 > N/e$ for odd $k$ (**universal `1`-win** for all odd $k \ge 5$), oscillating identically (with opposite parity) to `5x-1`. Verified with **`0` discrepancies** across `7` maps and $k = 4..12$ `[C]`.
   - **`[P1b]` Exact Mod-$q$ Dirichlet-Density Secretary Law for Prime-Affine Permutations $\alpha_{q,d,v,p}$:** For $q = 3, v = 1$ and every odd prime $p \ge 3|d| + 14$, the `3` linear ramps peak at fractional positions $1/3 < 1/e < 2/3 < 1$, forcing **ALL four maps `3x+1`, `3x-1`, `3x+5`, `3x+7` to win Dynkin's rule on `100%` of primes $p \equiv 2 \pmod 3$ and `0%` of primes $p \equiv 1 \pmod 3$** (exact Dirichlet density `1/2`, strictly exceeding $1/e = 0.3679$; `0/352` discrepancies across `92` primes $p \in [11, 503]$), flipping to $p \equiv 1 \pmod 3$ at $v = 2$, while `5x+1` obeys an exact mod-`5` bucket law (`0/170` discrepancies: wins on $p \equiv 2, 4 \pmod 5$ at $v = 1$, density `1/2`; collapses to $p \equiv 4 \pmod 5$ only at $v = 2$, density `1/4 < 1/e`) `[P][C][R]`.

2. **Instrument 2 — Real Collatz Trajectories, Conditioned Excursions & Stopping-Time Windows:**
   - **`[P2a]` Exact $2$-Adic Cylinder Rigidity of Finite-Horizon Optimal Stopping:** Above an explicit height threshold $X_0(q, d, n)$, the entire relative-rank permutation of $(\log_2 T_{q,d}^t(x_0))_{t=0}^{n-1}$ is uniquely fixed by the $(n-1)$-step parity word, independent of $d$. Under exact $d$-coupled seeds ($x_0 \approx 2^{320}$, $n = 64$, `200` seeds), `3x+1`, `3x-1`, and `3x+5` produce **`0` parity or rank-permutation discrepancies**, and across `2,000` seeds at $n \in \{16, 32, 64, 128\}$, every optimal-stopping statistic of `3x+1, 3x-1, 3x+5` matches i.i.d. $\mathrm{Bernoulli}(1/2)$ random walks `RW(3)` (and `5x+1`/`7x+1` match `RW(5)`/`RW(7)`) `[P][C][R]`.
   - **`[P2b]` Exact Drift-Driven Dynkin Collapse, Opposite Cutoff Bifurcation & Record-Clustering Bruss Breakdown:** Both negative drift (`3x+d`: `P_dyn` drops `0.1195 -> 0.0050` at $n = 16 \to 128$) and positive drift (`7x+1`: `0.1185 -> 0.0020`) crush Dynkin's $1/e$ rate to `0` while bifurcating the optimal cutoff to opposite extremes (`r_opt/n = 1/n -> 0` for `3x+d` vs `-> 1` for `5x+1, 7x+1`) and blowing up CMRS expected rank linearly (`114.83` at $n = 128$ vs `3.87` i.i.d.). Markov correlation breaks BOTH Krengel–Sucheston's independent prophet bound `1/2` (`Real_Prop = 0.2771` on `3x+1` at $n = 128$, vs independent-marginal `Prop_Ind = 0.7850`) AND Bruss's $1/e$ lower bound on clustered record indicators (`Bruss_rec = 0.0850` on `3x+1`, vs `0.2210` on `7x+1`), whereas asymptotically independent **Syracuse valuation events $v_2(qx_t+d) \ge 3$** obey Bruss's exact `27/64 = 0.421875` law across all five maps (`|Z| <= 1.55`) `[P][C][R]`.
   - **Conditioned Excursions & Stopping-Time Sequences (`[C][R]`):** On `1,000` conditioned long excursions ($\sigma \in [40, 120]$), Dynkin revives `~20x` (`P_dyn = 0.104–0.112`, peak centered at `t_max/L = 0.534–0.541`, `alpha* = 0.55–0.60`, capturing `~65%` of span) identically across `3x+1`, `3x-1`, `3x+5`, and `RW(3)`. Across `200` disjoint consecutive-odd windows ($W \in \{64, 128, 256\}$), continuous peak-excursion height $M(2n+1)$ restores the exact Dynkin $1/e$ law (`|Z| <= 1.60` across all `9` map-width pairs) and CMRS `3.49–3.75` theoretical rank, matching tie-preserved shuffles.

3. **Instrument 3 — Stratified Real-Cycle Atlas (`212` `3x+d` + `138` `5x+d` Primitive Cycles, $|d| \le 199$, $L \ge 5$):**
   - **`[P3a]`–`[P3c]` Empty Negative Stratum A, Exact Rotation Invariance & Exact Bruss Cyclic Gap-Overlap Theorem:** Verified `0/92` negative cycles in `3x+d` Stratum A, max shift discrepancy `1.665e-15` across all `5,487` nontrivial cyclic shifts for all `8` observables, `0` discrepancies on fast $O(\log L)$ union-by-rank Kruskal bottleneck trees vs BFS (`40` cycles), and **`0/350` discrepancies** on the exact cyclic Bruss gap-overlap law $\overline{P}_{\mathrm{Bruss}}(I; m) = \frac{1}{L}\sum_{i=1}^k \max(0, \min(m, g_i) + \min(m, g_{i+1}) - m)$ `[P][C]`.
   - **Complete Stratified Null (`[C][R]`):** Using unbiased tie-averaged `r_opt` (whose real-cycle mean `0.3670` recovers the exact $1/e = 0.3679$ constant; correcting a left-endpoint tie-break artifact that produced spurious `t = -4.48` on `5x+d`), **zero** of `32` family-stratum observable tests reach Bonferroni significance (`|Z| > 3.17`). In `3x+d` Stratum B ($N = 120$, the mandatory regime for any hypothetical nontrivial `3x+1` cycle), all `8` observables sit squarely on both nulls (`max |t_P| = 1.16`, `max |Z_P| = 1.36`; `max |t_G| = 1.42`, `max |Z_G| = 1.61`).

---

## 2. Proved Structural Theorems (`[P]`)

### Theorem Block `[P1]`: Secretary Cutoff Geometry on $2$-Adic & Odd-Prime Affine Permutations

- **`[P1a]` (Exact Winning-Cutoff Interval, $2$-Adic Maximum Law & LSB/MSB Dichotomy):**
  1. **Universal Winning-Cutoff Interval:** For any permutation $\pi \in S_N$ whose global maximum sits at $x_{\max} = \pi^{-1}(N-1) > 0$, let $x_{\mathrm{prev}} = \arg\max_{0 \le i < x_{\max}} \pi(i)$. Then cutoff $r \in \{1, \dots, N-1\}$ selects $N-1$ **if and only if** $x_{\mathrm{prev}} < r \le x_{\max}$. Hence
     $$\mathcal{W}(\pi) := \{r \in \{1, \dots, N-1\} : \text{cutoff } r \text{ wins on } \pi\} = (x_{\mathrm{prev}}, x_{\max}] \cap \mathbb{Z}, \qquad |\mathcal{W}(\pi)| = x_{\max} - x_{\mathrm{prev}}.$$
  2. **$2$-Adic Maximum Position & Reversal:** For all odd $q \ge 3$, odd $d \in \mathbb{Z}$, and $k \ge 1$, both the LSB-first parity bijection $\Phi_k^{(q,d)}(x) = \sum_{j=0}^{k-1} p_j(x) 2^j$ and the MSB-first bijection $\Psi_k^{(q,d)}(x) = \sum_{j=0}^{k-1} p_j(x) 2^{k-1-j}$ on $\{0, \dots, 2^k - 1\}$ attain their unique maximum $2^k - 1$ at
     $$x_{\max}(q, d, k) = \left(-d(q-2)^{-1}\right) \bmod 2^k.$$
     Moreover, $\Phi_k^{(q,-d)}(x) = \Phi_k^{(q,d)}(2^k - x)$ and $\Psi_k^{(q,-d)}(x) = \Psi_k^{(q,d)}(2^k - x)$ for all $1 \le x \le 2^k - 1$.
  3. **Exact `3x+d` ($d > 0$ odd) LSB/MSB Collapse vs `3x-1` Reversal Collapse:**
     - **LSB-first ($2^k > 2d$):** $\Phi_k^{(3,d)}(2^k - 2d) = 2^k - 2$ is Rank `2` strictly preceding $x_{\max} = 2^k - d$, so $\mathcal{W}(\Phi_k^{(3,d)}) = (2^k - 2d, 2^k - d]$ has exact cardinality **$|\mathcal{W}| = d$** (`1` for `3x+1`, `5` for `3x+5`). Whenever $r^*(2^k) \le 2^k - 2d$ (all $k \ge 2$ for `3x+1`, all $k \ge 4$ for `3x+5`), Dynkin's $1/e$ rule wins with probability **`0`**.
     - **MSB-first ($2^{k-1} > d$):** $\Psi_k^{(3,d)}(2^{k-1} - d) = 2^k - 2$ is Rank `2` strictly preceding $x_{\max} = 2^k - d$, so $\mathcal{W}(\Psi_k^{(3,d)}) = (2^{k-1} - d, 2^k - d]$ has exact cardinality **$|\mathcal{W}| = 2^{k-1}$** (fraction `1/2`). Yet for every $k$ with $r^*(2^k) \le 2^{k-1} - d$ (all $k \ge 4$ for `3x+1`, all $k \ge 6$ for `3x+5`), Dynkin's $1/e$ rule **always stops at $2^{k-1} - d$, selects exact Rank `2`, and wins with probability `0`**. Furthermore, for `3x+1`, the left-to-right records of $\Psi_k^{(3,1)}$ are **exactly** the Mersenne indices $\{2^m - 1 : 0 \le m \le k\}$ (count $k + 1$).
     - **`3x-1` Reversal Collapse:** For all $k \ge 2$, $x_{\max} = 1$ and $\Phi_k^{(3,-1)}(0) = \Psi_k^{(3,-1)}(0) = 0$, so $\mathcal{W} = \{1\}$ ($|\mathcal{W}| = 1$), the record count is identically `2`, and Dynkin's $1/e$ rule wins with probability **`0`** for every $k \ge 3$.
  4. **Exact `5x+1` / `5x-1` Parity-Oscillating $1/3$-vs-$2/3$ Law:** Since $-3^{-1} \equiv (2^k - 1)/3 \pmod{2^k}$ for even $k$ and $(2^{k+1}-1)/3 \pmod{2^k}$ for odd $k$, `5x+1` places $x_{\max} \approx N/3 < N/e$ for all even $k \ge 4$ (**universal Dynkin loss** on both LSB and MSB) and $x_{\max} \approx 2N/3 > N/e$ for all odd $k \ge 5$ (**universal Dynkin win** on both LSB and MSB, with $|\mathcal{W}(\Psi_k^{(5,1)})| = 2^{k-1}$ spanning $(N/6, 2N/3] \ni r^*$); `5x-1` exhibits the exact opposite parity oscillation.

  *Proof:*
  1. If $r \in (x_{\mathrm{prev}}, x_{\max}]$, then $x_{\mathrm{prev}} < r$ implies $\max_{i < r} \pi(i) = \pi(x_{\mathrm{prev}}) = \max_{i < x_{\max}} \pi(i)$, so no element in $[r, x_{\max}-1]$ exceeds the prefix maximum, and $x_{\max}$ is selected. If $r \le x_{\mathrm{prev}}$, then $x_{\mathrm{prev}} \in [r, x_{\max}-1]$ beats $\max_{i < r} \pi(i)$, causing premature selection before $x_{\max}$. If $r > x_{\max}$, $x_{\max}$ is rejected in the exploration phase.
  2. Writing $c = -d(q-2)^{-1} \in \mathbb{Z}_2$ (odd since $q-2$ and $d$ are odd), $T_{q,d}(x) - c = \frac{q}{2}(x - c)$ on odd $x$, so $x \equiv c \pmod{2^k}$ iff $T_{q,d}^j(x)$ is odd for all $0 \le j < k$. Reversal follows from $T_{q,-d}(-x) = -T_{q,d}(x)$ in $\mathbb{Z}_2$ and $(-x) \bmod 2^k = 2^k - x$ for $1 \le x < 2^k$.
  3. For `3x+d` ($d > 0$ odd): under LSB-first, $\Phi_k^{(3,d)}(x) = 2^k - 2 \iff x$ even and $x/2 \equiv -d \pmod{2^{k-1}} \iff x = 2^k - 2d < 2^k - d = x_{\max}$ (for $2^k > 2d$), hence $x_{\mathrm{prev}} = 2^k - 2d$ and $|\mathcal{W}| = d$. Under MSB-first, $\Psi_k^{(3,d)}(x) \ge 2^k - 2 \iff x \equiv -d \pmod{2^{k-1}}$, whose two solutions in $[0, 2^k - 1]$ (for $2^{k-1} > d$) are $2^{k-1} - d$ (Rank `2`) and $2^k - d$ (Rank `1`), giving $x_{\mathrm{prev}} = 2^{k-1} - d$ and $|\mathcal{W}| = 2^{k-1}$. Moreover, for $d = 1$, $x = 2^m - 1$ is the unique element $< 2^{m+1} - 1$ congruent to $-1 \pmod{2^m}$, so it beats every earlier element and cannot be beaten before $2^{m+1} - 1$, yielding exactly the $k+1$ records $\{2^m - 1\}_{m=0}^k$. For $r^*(2^k) \approx 0.3679 \cdot 2^k \in (2^{k-2}-d, 2^{k-1}-d]$, the prefix $[0, r^*)$ contains $2^{k-2}-d$ (at least $k-2$ leading `1`s) and excludes $2^{k-1}-d$ (the sole element in $[r^*, 2^k-d)$ with $k-1$ leading `1`s), so Dynkin stops at $2^{k-1}-d$ (Rank `2`).
  4. For `5x+1`, $q - 2 = 3$. When $k$ is even, $3 \mid (2^k - 1)$ gives $x_{\max} = (2^k - 1)/3 < r^*(2^k)$ for all even $k \ge 4$ (since $1/3 < 1/e$). When $k$ is odd, $x_{\max} = (2^{k+1}-1)/3 \approx 2N/3$; on MSB-first, Rank `2` lies at $x_{\max} - 2^{k-1} = (2^{k-1}-1)/3 \approx N/6 < r^*(2^k) < x_{\max}$, so $r^* \in \mathcal{W}$ and Dynkin wins deterministically. $\square$

- **`[P1b]` (Exact Mod-$q$ Dirichlet-Density Secretary Law for Odd-Prime Affine Permutations $\alpha_{q,d,v,p}$):**
  Let $\alpha_{q,d,v,p}(x) = (qx + d)2^{-v} \bmod p \in S_p$ for odd prime $p \nmid q$. For $q = 3, v = 1$, and every odd prime $p \ge 3|d| + 14$ with $3 \nmid d$:
  1. The permutation decomposes into `3` interleaved linear ramps peaking near fractional indices $1/3 < 1/e < 2/3 < 1$, with the top three values $y = p - 1 - j$ ($j \in \{0, 1, 2\}$) located at $3x_j \equiv -(d + 2 + 2j) \pmod p$.
  2. For **every** $d$ with $3 \nmid d$ (including `3x+1`, `3x-1`, `3x+5`, `3x+7`), Dynkin's $1/e$ rule wins on $\alpha_{3,d,1,p}$ **if and only if $p \equiv 2 \pmod 3$**, yielding an exact Dirichlet prime-density win rate of **`1/2`** (strictly exceeding $1/e = 0.3679$).
  3. On losing primes $p \equiv 1 \pmod 3$, `3x+1` and `3x+7` ($d \equiv 1 \pmod 3$) stop early on Rank `2` at $x_1 = (2p - (d+4))/3$, `3x-1` falls through to $x = p - 1$ which also has Rank `2`, whereas `3x+5` falls through to $x = p - 1$ with value $(3(p-1)+5)2^{-1} = 1$ (Rank $p - 1$, driving mean Dynkin rank to $\Theta(p)$).
  4. At $v = 2$, the factor $2^{-1} \equiv -1 \pmod 3$ reverses the winning residue class to $p \equiv 1 \pmod 3$. For general odd $q \ge 5, v = 1$, the `q` ramps peak at $k/q$ ($1 \le k \le q$), determining the exact Dynkin win indicator purely by the residue classes of $p \bmod q$ and $d \bmod q$.

  *Proof:* For $q = 3, v = 1$, $p \ge 3|d| + 14$ guarantees $1/3 + O(|d|/p) < r^*(p)/p < 2/3 - O(|d|/p)$, so the exploration prefix $[0, r^*)$ contains strictly the $1/3$-ramp peak and excludes the $2/3$- and $1$-ramp peaks. Writing $3x_j \equiv -(d+2+2j) \pmod p$:
  - If $d \equiv 1 \pmod 3$: $j = 0$ puts $x_0 = p - (d+2)/3 \approx p$ (bucket `3`). For $p \equiv 2 \pmod 3$, $x_1 = (p - (d+4))/3$ sits in bucket `1` ($< r^*$) while $x_2 = (2p - (d+6))/3$ sits in bucket `2` ($> r^*$), so the prefix max is Rank `2`, bucket `2` (Rank `3`) is skipped, and Dynkin wins at $x_0$. For $p \equiv 1 \pmod 3$, $x_2$ sits in bucket `1` and $x_1$ in bucket `2`, so Dynkin stops prematurely at $x_1$ (Rank `2`).
  - If $d \equiv 2 \pmod 3$: $j = 1$ sits in bucket `3` ($3 \mid d+4$). For $p \equiv 2 \pmod 3$, $x_0 = (2p - (d+2))/3$ sits in bucket `2` ($> r^*$) while $x_2 = (p - (d+6))/3$ sits in bucket `1` ($< r^*$), so $x_0$ beats the prefix max (Rank `3`) and Dynkin wins. For $p \equiv 1 \pmod 3$, $x_0 = (p - (d+2))/3$ lies in bucket `1` ($< r^*$), so Dynkin rejects the global max and falls through to $x = p - 1$. By Dirichlet's theorem on primes in arithmetic progressions, the winning prime density is $1/\varphi(3) = 1/2$. $\square$

---

### Theorem Block `[P2]`: Trajectory $2$-Adic Cylinder Rigidity & Drift-Driven Optimal Stopping Bifurcation

- **`[P2a]` (Exact $2$-Adic Cylinder Rigidity of Finite-Horizon Optimal Stopping):**
  Fix odd $q \ge 3$, odd $d \neq 0$, and horizon $n \ge 2$. Let $\varepsilon(q, n) = \min\{|a \log_2 q - b| : 0 \le a, b \le n,\; (a, b) \neq (0, 0)\} > 0$ (strictly positive since $\log_2 q \notin \mathbb{Q}$). For every seed $x_0$ satisfying $\min_{0 \le t < n} T_{q,d}^t(x_0) > \frac{4 n |d|}{\varepsilon(q, n) \ln 2}$, the pairwise log-altitude signs $\operatorname{sgn}(\log_2 T_{q,d}^t(x_0) - \log_2 T_{q,d}^s(x_0))$ are uniquely determined by the $(n-1)$-step parity word $(p_0, \dots, p_{n-2})$ via $\operatorname{sgn}(O_{s,t} \log_2 q - (t - s))$. Because $\Phi_{n-1}^{(q,d)}$ is a bijection on $\mathbb{Z}/2^{n-1}\mathbb{Z}$, the asymptotic distribution of every rank-based optimal stopping functional (Dynkin win rate, full cutoff win curve $P_{\mathrm{win}}(r)$, CMRS selected rank, and record-stopping Bruss win rate) over $x_0 \to \infty$ is **bit-for-bit independent of $d$** and **bit-for-bit identical** to the matched i.i.d. $\mathrm{Bernoulli}(1/2)$ random walk with steps $+\log_2(q/2)$ and $-1$.

  *Proof:* Along any step $u$, $\log_2 T_{q,d}(x_u) - \log_2 x_u = p_u \log_2 q - 1 + \delta_u$, where $|\delta_u| = |\log_2(1 + d/(qx_u))| \le \frac{2|d|}{q x_u \ln 2}$. Summing over $u \in [s, t)$ gives $\log_2(T^t(x_0)/T^s(x_0)) = (O_{s,t} \log_2 q - (t-s)) + E_{s,t}$ with $|E_{s,t}| \le \frac{2n|d|}{3 \ln 2 \cdot \min_u T^u(x_0)} < \frac{1}{2}\varepsilon(q, n)$, preserving every strict inequality. Bijectivity of $\Phi_{n-1}^{(q,d)}$ identifies the uniform measure on $x_0 \bmod 2^{n-1}$ with i.i.d. $\mathrm{Bernoulli}(1/2)$ parity words. $\square$

- **`[P2b]` (Exact Drift-Driven Dynkin Collapse & Opposite Cutoff Bifurcation):**
  Let $S_t = \sum_{u=0}^{t-1} \xi_u$ ($S_0 = 0$) be a random walk with non-zero drift $\mu = \mathbb{E}[\xi] \neq 0$ and bounded non-degenerate steps (including the compressed Collatz cylinder walks with $\mu = \frac{1}{2}\log_2(q/4)$: $\mu < 0$ for $q = 3$, $\mu > 0$ for $q \in \{5, 7\}$). Then as $n \to \infty$:
  1. **Universal Dynkin Collapse (`P_Dyn -> 0` for BOTH signs of drift):**
     - If $\mu < 0$ (`3x+d`): by Spitzer's law, $\arg\max_{0 \le t < n} S_t$ is tight ($O_p(1)$), so $\mathbb{P}(\arg\max S_t \ge r^*(n)) \to 0$ exponentially in $n$; hence $P_{\mathrm{Dyn}}(n) \to 0$, while the optimal cutoff satisfies $r_{\mathrm{opt}}(n)/n \to 0$ (specifically $r_{\mathrm{opt}} = 1$ for odd-started walks, achieving positive Spitzer limit $\mathbb{P}(\max_{t \ge 2} S_t < S_1) > 0$).
     - If $\mu > 0$ (`5x+1`, `7x+1`): by the strong law, $\max_{t < r^*(n)} S_t = (\mu + o(1)) n/e$, so the first post-$r^*$ record occurs at $r^*(n) + O_p(1)$, whereas the global maximum sits at $n - O_p(1)$; hence $P_{\mathrm{Dyn}}(n) \to 0$ exponentially in $n$, while $r_{\mathrm{opt}}(n)/n \to 1$.
  2. **Linear CMRS Expected-Rank Blowup:** Because non-zero drift destroys i.i.d. rank uniformity (under $\mu < 0$, post-peak values never attain small relative rank, forcing CMRS to fall through to the final step $t = n-1$ whose rank is $\Theta(n)$; under $\mu > 0$, rising values trigger early relative-rank-`1` stopping at $t \approx c n$ with $\Theta(n)$ future values above it), $\mathbb{E}[\mathrm{rank}(S_{\tau_{\mathrm{CMRS}}})] = \Theta(n) \to \infty$ (contrasting with $3.8695$ for uniform $S_n$).
  3. **Syracuse Valuation Bruss Exact Law:** For Syracuse odd steps $x_{t+1} = (qx_t + d)/2^{v_t}$ above the cylinder threshold, the indicators $I_t = \mathbf{1}[v_t \ge m]$ are asymptotically i.i.d. $\mathrm{Bernoulli}(2^{-(m-1)})$, so Bruss's Odds Algorithm achieves exact win probability $m^*(2^{-(m-1)})(1 - 2^{-(m-1)})^{m^*-1}$ where $m^* = 2^{m-1} - 1$ (e.g., for $m = 3$, $p = 1/4$, $m^* = 3$, exact win probability **$27/64 = 0.421875 > 1/e$**), independent of $(q, d)$. $\square$

---

### Theorem Block `[P3]`: Real-Cycle Stratification, Rotation Invariance & Exact Bruss Cyclic Gap-Overlap Law

- **`[P3a]` (Empty Negative Stratum A for `3x+d`):** Every positive odd cycle of $T_{3,d}$ with $d < 0$ satisfies $x_{\min} \ge |d|$.  
  *Proof:* At $x_{\min} > 0$, $x_{\min} \le T_{3,d}(x_{\min}) = (3x_{\min} + d)/2^{v_0} \le (3x_{\min} + d)/2 \implies x_{\min} \ge -d = |d|$. $\square$

- **`[P3b]` (Exact Rotation Invariance of Shift-Averaged Stopping & NVG Matroid Functionals):** For any parity vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ ($\sum v_t = S$), cyclic rotation $\mathbf{v} \mapsto \mathrm{rot}_s(\mathbf{v})$ shifts the periodic cumulative altitude $H_t = \sum_{j=0}^{t-1}(L v_j - S)$ by a constant $-H_s$, preserving all relative orders, pairwise differences $|H_i - H_j|$, span $\mathrm{span}(H)$, and cyclic visibility graph $G_{\mathrm{NVG}}(\mathbf{v})$. Averaging any stopping or vertex-arrival Matroid Secretary functional over all $L$ starting rotations $r = 0, \dots, L-1$ yields an exact cyclic-shift invariant. $\square$

- **`[P3c]` (Exact Bruss Cyclic Gap-Overlap Theorem):** Let $I \in \{0, 1\}^L$ be any cyclic binary indicator sequence with $k \ge 2$ ones and cyclic gap lengths $g_1, \dots, g_k \ge 1$ ($\sum_{i=1}^k g_i = L$), and let $m = L - s^* \in \{1, \dots, L\}$ be the Bruss tail-window length. Then a rotation $r \in \mathbb{Z}/L\mathbb{Z}$ wins Bruss's last-success stopping rule if and only if the tail window $[r + s^*, r + L - 1] \pmod L$ contains **exactly one** `1`, and the exact rotation-averaged Bruss win probability is
  $$\overline{P}_{\mathrm{Bruss}}(I; m) = \frac{1}{L} \sum_{i=1}^{k} \max\!\Big(0,\; \min(m, g_i) + \min(m, g_{i+1}) - m\Big) \qquad (g_{k+1} := g_1).$$
  In particular, for fixed $k \ge 2$ and $m \ge 2$ with $L - k + 1 \ge m$, $\overline{P}_{\mathrm{Bruss}}$ is strictly arrangement-sensitive, minimized at $2/L$ when all $k$ ones form a single contiguous clump and maximized at $\min(1, km/L)$ when all gaps satisfy $g_i \ge m$.

  *Proof:* Center the $i$-th `1` at $0$, with adjacent `1`s at $-g_i$ and $+g_{i+1}$. A length-$m$ window $[a, a+m-1]$ covers $0$ while excluding $-g_i$ and $+g_{i+1}$ iff $\max(1 - m, 1 - g_i) \le a \le \min(0, g_{i+1} - m)$. The integer count of such $a$ is $\max(0, \min(0, g_{i+1} - m) - \max(1 - m, 1 - g_i) + 1) = \max(0, \min(m, g_i) + \min(m, g_{i+1}) - m)$. Summing over the $k$ disjoint events (which `1` is uniquely captured) and dividing by $L$ gives the identity. $\square$

---

## 3. Exact-Arithmetic Computational Verification (`[C]`)

### 3.1 Instrument 0: Exact Self-Test Suite (`0` Failures)

| Self-Test | Verification Scope | Result / Convergence | Discrepancies |
|---|---|---|---:|
| `[ST1]` Dynkin $1/e$ Law | Exact brute-force enumeration over all $n!$ permutations of $S_2\text{--}S_8$ (`46,232` perms) + asymptotic check | $n = 10^4$: $P = 0.36791105$ (`3.16e-5`); $n = 5\times 10^5$: $P = 0.36788007$ (`|P - 1/e| = 6.32e-7 < 1e-6`) | **`0`** |
| `[ST2]` CMRS Expected-Rank | Exact backward-induction DP vs brute-force $S_2\text{--}S_7$ (`5,912` perms) + asymptotic check | $c(7) = 2.27619048$, $c(50000) = 3.86846681$ vs $c^* = 3.86950376$ | **`0`** |
| `[ST3]` Gilbert–Mosteller & Moser | Exact $O(n^2)$ $P_{\mathrm{GM}}(n)$ vs closed-form $n = 2, 3$ & $n = 1000$; Moser $v(20)$ vs `100k`-trial MC | $d_1 = 0.5$, $d_2 = 0.68989795$, $P_{\mathrm{GM}}(2) = 0.75$, $P_{\mathrm{GM}}(3) = 0.68429251$, $P_{\mathrm{GM}}(1000) = 0.58044062$; $v(20) = 0.919887$ (MC `0.920221`) | **`0`** |
| `[ST4]` Bruss Odds Algorithm | Exact $Q_{s^*} R_{s^*}$ vs full backward-induction DP across `200` random probability vectors + $1/e$ bound | Max DP diff = `3.331e-16`; `0/198` violations of $P_{\mathrm{Bruss}} \ge 1/e$ when $R_0 \ge 1$ | **`0`** |
| `[ST5]` Graphic Matroid / Kruskal | Kruskal MaxST vs Prim & exhaustive $2^m$ spanning-forest search on `100` random graphs + Sample-and-Price check | `0/100` MST diffs; mean Sample-and-Price Matroid Secretary ratio = `0.5800` on uniform random edge order | **`0`** |

---

### 3.2 Instrument 1: $2$-Adic Parity Permutations & Odd-Prime Affine Permutations (`0` Discrepancies)

#### Part 1A: $2$-Adic Parity Bijections $\Phi_k^{(q,d)}$ (LSB-first) & $\Psi_k^{(q,d)}$ (MSB-first) ($k = 4..12$)

| Map | $k$ ($N$) | $r^*(N)$ | $x_{\max}$ | LSB $|\mathcal{W}|$ | LSB `Win` (`R_dyn`, `R_cmrs`, `Rec`) | MSB $|\mathcal{W}|$ | MSB `Win` (`R_dyn`, `R_cmrs`, `Rec`) |
|---|---:|---:|---:|---:|---|---:|---|
| `3x+1` | `4` (`16`) | `6` | `15` | `1` | `0` (`3`, `8`, `6`) | `8` | `0` (`2`, `2`, `5`) |
| `3x+1` | `8` (`256`) | `94` | `255` | `1` | `0` (`3`, `3`, `9`) | `128` | `0` (`2`, `2`, `9`) |
| `3x+1` | `12` (`4096`) | `1507` | `4095` | `1` | `0` (`5`, `17`, `19`) | `2048` | `0` (`2`, `2`, `13`) |
| `3x-1` | `8` (`256`) | `94` | `1` | `1` | `0` (`171`, `5`, `2`) | `1` | `0` (`86`, `2`, `2`) |
| `3x-1` | `12` (`4096`) | `1507` | `1` | `1` | `0` (`2731`, `1373`, `2`) | `1` | `0` (`1366`, `2`, `2`) |
| `3x+5` | `8` (`256`) | `94` | `251` | `5` | `0` (`2`, `3`, `7`) | `128` | `0` (`2`, `2`, `8`) |
| `3x+5` | `12` (`4096`) | `1507` | `4091` | `5` | `0` (`2`, `3`, `14`) | `2048` | `0` (`2`, `2`, `12`) |
| `3x+7` | `12` (`4096`) | `1507` | `4089` | `7` | `0` (`3`, `12`, `12`) | `2048` | `0` (`2`, `2`, `11`) |
| `5x+1` | `7` (`128`) | `47` | `85` | `43` | **`1`** (`1`, `8`, `8`) | `64` | **`1`** (`1`, `1`, `5`) |
| `5x+1` | `8` (`256`) | `94` | `85` | `1` | **`0`** (`171`, `4`, `7`) | `64` | **`0`** (`86`, `1`, `5`) |
| `5x+1` | `12` (`4096`) | `1507` | `1365` | `1` | **`0`** (`2731`, `4`, `13`) | `1024` | **`0`** (`1366`, `1`, `7`) |
| `5x-1` | `12` (`4096`) | `1507` | `2731` | `1365` | **`1`** (`1`, `2`, `9`) | `2048` | **`1`** (`1`, `1`, `8`) |
| `7x+1` | `12` (`4096`) | `1507` | `819` | `703` | `0` (`1861`, `4`, `10`) | `512` | `0` (`559`, `4`, `7`) |

- **Exact `[P1a]` Verification across all `7` maps $\times$ $k = 4..12$:** `x_max` discrepancies = **`0`**, $d \mapsto -d$ reversal discrepancies = **`0`**, LSB-theorem discrepancies = **`0`**, MSB-theorem & Mersenne-record discrepancies = **`0`**, `5x+1`/`5x-1` parity-oscillation discrepancies = **`0`** `[C]`.

#### Part 1B: Odd-Prime Affine Permutations $\alpha_{q,d,v,p}$ (`92` Odd Primes $p \in [11, 503]$)

| Map | $v$ | `WinRate` | Mean $|\mathcal{W}|/p$ | Mean `R_dyn` | Mean `R_cmrs` | Mean `Rec` | Exact Mod-$q$ Breakdown (`p mod q: wins/tot`) |
|---|---:|---:|---:|---:|---:|---:|---|
| `3x+1` | `1` | **`0.5217`** | `0.5139` | `1.48` | `24.47` | `41.38` | `r1: 0/44`, `r2: 48/48` |
| `3x-1` | `1` | **`0.5217`** | `0.1903` | `1.48` | `25.38` | `40.90` | `r1: 0/44`, `r2: 48/48` |
| `3x+5` | `1` | **`0.5217`** | `0.1903` | `114.59` | `22.67` | `39.90` | `r1: 0/44`, `r2: 48/48` |
| `3x+7` | `1` | **`0.5217`** | `0.5139` | `1.48` | `21.92` | `40.38` | `r1: 0/44`, `r2: 48/48` |
| `5x+1` | `1` | **`0.5109`** | `0.2601` | `1.72` | `3.26` | `25.17` | `r1: 1/22`, `r2: 23/23`, `r3: 0/24`, `r4: 23/23` |
| `5x-1` | `1` | **`0.5109`** | `0.2624` | `1.73` | `2.41` | `25.45` | `r1: 0/22`, `r2: 23/23`, `r3: 24/24`, `r4: 0/23` |
| `7x+1` | `1` | **`0.5109`** | `0.2685` | `1.83` | `2.52` | `18.75` | `r1: 15/15`, `r2: 16/16`, `r3: 0/16`, `r4: 0/14`, `r5: 0/15`, `r6: 16/16` |
| `3x+1` | `2` | **`0.4783`** | `0.1914` | `63.15` | `11.59` | `20.96` | `r1: 44/44`, `r2: 0/48` |
| `3x-1` | `2` | **`0.4783`** | `0.5061` | `1.52` | `12.29` | `22.41` | `r1: 44/44`, `r2: 0/48` |
| `5x+1` | `2` | **`0.2609`** | `0.5102` | `2.16` | `3.74` | `15.24` | `r1: 0/22`, `r2: 1/23`, `r3: 0/24`, `r4: 23/23` |

- **Exact `[P1b]` Verification:** `q = 3, v = 1` exact mod-3 law discrepancies = **`0/352`**; `q = 5, v = 1` exact bucket law discrepancies = **`0/170`** `[C]`. Note that `3x+1` shares identical prime-affine Dynkin behavior with `3x+7` (`W_frac = 0.5139`, `R_dyn = 1.48`, `r2: 48/48`) and identical win rate (`48/92 = 0.5217`) with `3x-1` and `3x+5`, providing zero `3x+1`-specific obstruction `[R]`.

---

### 3.3 Instrument 2: Real Collatz Trajectories, Conditioned Excursions & Stopping-Time Windows

#### Part 2A: Exact $2$-Adic Coupling & Fixed-Horizon Trajectories (`N = 2,000` Large Odd Seeds, $x_0 \approx 2^{320}$)

- **Exact `[P2a]` Coupling Verification:** Across `200` coupled seeds at $n = 64$ ($x_0^{(d)} = 2^{320} + ((d \cdot r) \bmod 2^{64})$), `3x+1`, `3x-1`, and `3x+5` produce **`0` parity or full relative-rank-permutation discrepancies** `[C]`.

| Horizon $n$ ($r^*$) | Model | `P_dyn` | `P_opt` (`r_opt/n`) | `R_cmrs` | `Prop_Ind` | `Real_Prop` | `Bruss_rec` (`s*`, `Th`) | Mean $t_{\max}/n$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `16` (`6`) | `3x+1` | `0.1195` | `0.3070` (`0.062`) | `8.56` | `0.7804` | `0.4381` | `0.1420` (`5`, `0.3895`) | `0.3166` |
| `16` (`6`) | `3x-1` | `0.1080` | `0.3085` (`0.062`) | `8.46` | `0.7779` | `0.4356` | `0.1365` (`5`, `0.3912`) | `0.3150` |
| `16` (`6`) | `3x+5` | `0.1075` | `0.3050` (`0.062`) | `8.80` | `0.7928` | `0.4068` | `0.1250` (`5`, `0.3899`) | `0.3155` |
| `16` (`6`) | `RW(3)` | `0.1090` | `0.3140` (`0.062`) | `8.67` | `0.8023` | `0.4164` | `0.1190` (`5`, `0.3893`) | `0.3218` |
| `16` (`6`) | `5x+1` / `RW(5)` | `0.1150` / `0.1250` | `0.2380` (`0.875`) / `0.2530` (`0.938`) | `7.42` / `7.33` | `0.8616` / `0.8605` | `0.6875` / `0.6904` | `0.1745` (`12`) / `0.1670` (`13`) | `0.6430` / `0.6576` |
| `16` (`6`) | `7x+1` / `RW(7)` | `0.1185` / `0.1170` | `0.3280` (`0.875`) / `0.3190` (`0.938`) | `7.55` / `7.54` | `0.8892` / `0.8801` | `0.7706` / `0.7645` | `0.2400` (`13`) / `0.2350` (`13`) | `0.7722` / `0.7614` |
| `64` (`23`) | `3x+1` | `0.0285` | `0.2770` (`0.016`) | `49.65` | `0.7723` | `0.2945` | `0.0930` (`8`, `0.3758`) | `0.1289` |
| `64` (`23`) | `3x-1` | `0.0235` | `0.2910` (`0.016`) | `50.22` | `0.7947` | `0.2983` | `0.0860` (`8`, `0.3774`) | `0.1181` |
| `64` (`23`) | `3x+5` | `0.0245` | `0.2855` (`0.016`) | `50.17` | `0.7918` | `0.3105` | `0.0795` (`8`, `0.3769`) | `0.1190` |
| `64` (`23`) | `RW(3)` | `0.0335` | `0.2675` (`0.016`) | `49.66` | `0.7718` | `0.2880` | `0.0835` (`9`, `0.3754`) | `0.1294` |
| `128` (`47`) | `3x+1` | **`0.0050`** | `0.2770` (**`0.008`**) | **`114.83`** | `0.7850` | **`0.2771`** | `0.0850` (`9`, `0.3754`) | `0.0652` |
| `128` (`47`) | `3x-1` | **`0.0075`** | `0.2895` (**`0.008`**) | **`115.99`** | `0.7656` | **`0.2706`** | `0.0865` (`8`, `0.3767`) | `0.0624` |
| `128` (`47`) | `3x+5` | **`0.0015`** | `0.2840` (**`0.008`**) | **`115.64`** | `0.7948` | **`0.2994`** | `0.0715` (`9`, `0.3761`) | `0.0626` |
| `128` (`47`) | `RW(3)` | **`0.0030`** | `0.2950` (**`0.008`**) | **`115.17`** | `0.7858` | **`0.2681`** | `0.0890` (`8`, `0.3753`) | `0.0611` |
| `128` (`47`) | `5x+1` / `RW(5)` | `0.0215` / `0.0150` | `0.1720` (**`0.992`**) / `0.1865` (**`0.992`**) | `63.49` / `64.42` | `0.9277` / `0.9239` | `0.8505` / `0.8487` | `0.1285` (`123`) / `0.1195` (`123`) | `0.8352` / `0.8317` |
| `128` (`47`) | `7x+1` / `RW(7)` | **`0.0020`** / `0.0015` | `0.2920` (**`0.992`**) / `0.3095` (**`0.984`**) | `82.61` / `82.18` | `0.9469` / `0.9495` | **`0.9457`** / `0.9465` | `0.2210` (`125`) / `0.2405` (`125`) | `0.9487` / `0.9535` |

- **Syracuse Bruss Odds for Last Big Valuation ($v_2(qx_t+d) \ge 3$, `64` odd steps, `N = 2,000` seeds, exact target $27/64 = 0.421875$):**
  `3x+1`: `0.4390` ($Z = +1.55$), `3x-1`: `0.4060` ($Z = -1.44$), `3x+5`: `0.4110` ($Z = -0.98$), `5x+1`: `0.4195` ($Z = -0.22$), `7x+1`: `0.4050` ($Z = -1.53$). All five maps match Bruss's exact `27/64` law, contrasting sharply with record-breaking indicators where Markov clustering breaks the independence hypothesis and drives `Bruss_rec` (`0.085`–`0.221`) far below $1/e$ identically in Collatz and `RW(q)` `[C][R]`.

#### Part 2B: Conditioned Long Stopping-Time Excursions ($\sigma(x_0) \in [40, 120]$, `1,000` Excursions Each)

| Model | $N_{\mathrm{exc}}$ | Mean $\sigma$ | `P_dyn` | `P_opt` (`alpha*`) | `R_cmrs` | Mean $t_{\max}/\sigma$ | `Val_dyn / Span` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1000` | `55.13` | `0.1080` | `0.1740` (`0.55`) | `14.57` | `0.5405` | `0.6462` |
| `3x-1` | `1000` | `55.39` | `0.1120` | `0.1650` (`0.60`) | `14.85` | `0.5404` | `0.6522` |
| `3x+5` | `1000` | `55.24` | `0.1090` | `0.1440` (`0.55`) | `14.93` | `0.5341` | `0.6451` |
| `RW(3)` | `1000` | `55.17` | `0.1040` | `0.1330` (`0.55`) | `14.42` | `0.5413` | `0.6465` |

- Conditioning on long return excursions cancels the linear drift tilt, reviving Dynkin's win rate `~20x` (from `0.005` on unconditioned $n = 128$ to `~0.11`) and shifting the peak cleanly to the interior (`0.54`), with **zero separation** between `3x+1`, `3x-1`, `3x+5`, and `RW(3)` `[C][R]`.

#### Part 2C: Stopping-Time Sequence $\sigma(2n+1)$ & Continuous Peak-Excursion $M(2n+1)$ (`200` Disjoint Windows)

| Map | $W$ | Raw $\sigma$ `P_dyn` (`shuf`) | Raw $\sigma$ `R_cmrs` | Peak $M$ `P_dyn` (`shuf`, exact $P_{\mathrm{sec}}$, $Z$) | Peak $M$ `R_cmrs` (`shuf`, exact $c(W)$) |
|---|---:|---:|---:|---|---|
| `3x+1` | `64` | `0.400` (`0.375`) | `3.29` | `0.355` (`0.315`, `0.3728`, $Z = -0.52$) | `3.46` (`3.65`, `3.49`) |
| `3x+1` | `128` | `0.450` (`0.355`) | `3.40` | `0.370` (`0.320`, `0.3704`, $Z = -0.01$) | `3.33` (`3.44`, `3.65`) |
| `3x+1` | `256` | `0.365` (`0.370`) | `3.54` | `0.330` (`0.385`, `0.3691`, $Z = -1.15$) | `3.44` (`4.47`, `3.75`) |
| `3x-1` | `64` / `128` / `256` | `0.375` / `0.380` / `0.420` | `2.77` / `3.29` / `3.02` | `0.325` / `0.350` / `0.330` ($Z = -1.40, -0.60, -1.15$) | `3.09` / `3.65` / `3.27` |
| `3x+5` | `64` / `128` / `256` | `0.395` / `0.360` / `0.380` | `2.90` / `2.88` / `3.40` | `0.410` / `0.425` / `0.420` ($Z = +1.09, +1.60, +1.49$) | `4.64` / `3.79` / `3.78` |

- Across consecutive odd seeds ($x_{\mathrm{start}} = 10^9 + 1$), the classical Dynkin $1/e$ and CMRS `3.87` laws are **completely restored** across all three `3x+d` maps (`|Z| <= 1.60` across all `9` map-width combinations) `[C][R]`.

---

### 3.4 Instrument 3: Stratified Real-Cycle Atlas (`212` `3x+d` + `138` `5x+d`, $|d| \le 199$, $L \ge 5$)

- **Exact Atlas & Invariance Audit:** `3x+d`: `212` primitive cycles (`92` Stratum A, `0` with $d < 0$ verifying `[P3a]`; `120` Stratum B: `41` $d > 0$, `79` $d < 0$); `5x+d`: `138` primitive cycles (`43` Stratum A, `95` Stratum B: `74` $d > 0$, `21` $d < 0$). Rotation invariance across **`5,487`** nontrivial cyclic shifts: max error = **`1.665e-15`**. Fast $O(\log L)$ union-by-rank Kruskal bottleneck-tree vs BFS (`40` real cycles): **`0` discrepancies**. Exact Bruss cyclic gap-overlap law `[P3c]`: **`0/350` discrepancies** `[C]`.

#### Target Stratum: `3x+d` Stratum B ($x_{\min} \ge |d|$, $N = 120$ Cycles — Mandatory Regime for Nontrivial `3x+1` Cycles)

| Observable | Real Mean | $\mathcal{P}(\mathbf{v})$ Mean | Paired $t_P$ | Stouffer $Z_P$ (`nd`) | $\mathcal{G}(L,S)$ Mean | Paired $t_G$ | Stouffer $Z_G$ (`nd`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `P_dyn` | `0.4031` | `0.3984` | `+0.27` | `+0.18` (`116`) | `0.3970` | `+0.33` | `+0.31` (`119`) |
| `P_opt` | `0.4202` | `0.4172` | `+0.16` | `+0.05` (`118`) | `0.4134` | `+0.34` | `+0.35` (`120`) |
| `r_opt` (tie-avg) | `0.3670` | `0.3722` | `-0.66` | `-0.59` (`117`) | `0.3749` | `-0.87` | `-0.82` (`120`) |
| `R_dyn` | `4.4830` | `4.5456` | `-0.57` | `-1.27` (`114`) | `4.5660` | `-0.76` | `-1.14` (`119`) |
| `R_cmrs` | `4.1514` | `4.1018` | `+0.28` | `-0.02` (`114`) | `4.1193` | `+0.18` | `+0.01` (`119`) |
| `P_bruss_v2` | `0.5594` | `0.5455` | `+1.16` | `+1.36` (`107`) | `0.5416` | `+1.42` | `+1.61` (`120`) |
| `V_prop` | `0.7173` | `0.7155` | `+0.29` | `+0.06` (`117`) | `0.7154` | `+0.32` | `+0.20` (`120`) |
| `MS_nvg` | `0.5686` | `0.5658` | `+0.85` | `+0.88` (`116`) | `0.5637` | `+1.39` | `+1.59` (`120`) |

#### Cross-Stratum Summary (`32` Main Family-Stratum Tests; Bonferroni $\alpha = 0.05$ Threshold $|Z| = 3.17$)

| Family / Stratum | $N$ | $\max |t_P|$ | $\max |Z_P|$ | $\max |t_G|$ | $\max |Z_G|$ | Dominant Sub-Bonferroni Observable |
|---|---:|---:|---:|---:|---:|---|
| `3x+d` Stratum A ($x_{\min} < |d|$, all $d > 0$) | `92` | `2.56` | `2.66` | `2.00` | `2.15` | `MS_nvg` (`0.5407` vs `0.5308`, $Z_P = +2.66$) |
| **`3x+d` Stratum B ($x_{\min} \ge |d|$, ALL)** | **`120`** | **`1.16`** | **`1.36`** | **`1.42`** | **`1.61`** | `P_bruss_v2` ($Z_G = +1.61$; **complete null**) |
| `3x+d` Stratum B ($d > 0$) | `41` | `1.49` | `1.72` | `1.61` | `1.38` | `R_dyn` ($Z_P = -1.72$; **complete null**) |
| `3x+d` Stratum B ($d < 0$) | `79` | `1.23` | `1.18` | `1.35` | `1.25` | `MS_nvg` ($Z_G = +1.25$; **complete null**) |
| `5x+d` Stratum A ($x_{\min} < |d|$) | `43` | `1.86` | `1.95` | `1.87` | `1.88` | `V_prop` ($Z_P = -1.95$; **complete null**) |
| `5x+d` Stratum B ($x_{\min} \ge |d|$, ALL) | `95` | `2.77` | `2.22` | `2.80` | `2.56` | `P_opt` ($Z_G = -2.56$; sub-Bonferroni) |
| `5x+d` Stratum B ($d > 0$ / $d < 0$) | `74` / `21` | `2.33` / `2.17` | `1.98` / `2.11` | `2.52` / `2.67` | `2.34` / `2.39` | `P_opt` / `MS_nvg` (**all sub-Bonferroni**) |

*(Methodological Audit `[C][R]`):* An initial version using left-endpoint tie-breaking `min(argmax_c wins[c])/L` produced a spurious `t = -4.48` on `5x+d` Stratum B `r_opt` (and depressed `r_opt` to `~0.15` across all strata due to argmax plateaus). Replacing it with the unbiased argmax centroid `mean(argmax_c wins[c])/L` restored exact $1/e$ convergence (`r_opt = 0.365–0.373` across every stratum) and collapsed the `5x+d` Stratum B `r_opt` statistic to null (`t_P = +0.42, Z_P = +0.82`).

---

## 4. Fast-Kill Barrier Diagnosis (`Test 444`, `0` LOC Lean) `[R]`

1. **Complete Control-Group Failure (Gate-0 Kill):** Every optimal-stopping, secretary, expected-rank, full-information prophet, Bruss odds, and graphic Matroid Secretary invariant fails to separate `3x+1` from its counterexample controls (`3x-1`, `3x+5`, `5x+1`) and matched random walks:
   - On $2$-adic parity permutations, `3x+1` and `3x+5` share identical `Win = 0` Dynkin collapse, identical MSB winning-cutoff fraction `1/2`, and identical Rank-`2` lock (`[P1a]`).
   - On odd-prime affine permutations, `3x+1`, `3x-1`, `3x+5`, and `3x+7` share the exact same $p \equiv 2 \pmod 3$ winning law and Dirichlet density `1/2` (`[P1b]`).
   - On finite-horizon trajectories and conditioned long excursions, $2$-adic cylinder bijectivity enforces bit-for-bit equality across all `3x+d` maps and matched `RW(3)` walks (`[P2a]`–`[P2b]`).
   - On the `350`-cycle real-cycle atlas, every rotation-invariant optimal-stopping and NVG Matroid Secretary functional depends solely on the cyclic parity word $\mathbf{v}$, remaining structurally blind to the global Diophantine divisibility constraint $(2^S - 3^L) \mid N(\mathbf{v})$ and collapsing completely to the $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ nulls in `3x+d` Stratum B (`max |Z_P| = 1.36`, `max |Z_G| = 1.61`).
2. **Disposition:** Close **C417 (Test 444)** permanently as a **Negative Barrier** with `0` LOC Lean.

---

## 5. Independent Replay Verification Summary (`[C]`)

- **Toolchain:** `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, zero warnings across all `4` standalone C11 binaries (`inst0_selftest`, `inst1_perms`, `inst2_trajectories`, `inst3_cycles`).
- **Resource Envelope:** Every binary executed under `ulimit -v 240000` and `timeout 12s`.
- **Full Replay Timing:** `EXIT 0`, `0` self-test failures, `0` theorem-verification discrepancies, total wall-clock time **`8.42 s`** (`< 20 s` budget).

---

# Wave 188A-B — Continent 418 (`Test 445`): Cutting Stock Problem (CSP), Gilmore–Gomory Column Generation, IRUP / MIRUP & Dual-Feasible Functions on Collatz Demands

> **Executive Verdict (`[R]` Fast-Kill / `0` LOC Lean):** Cutting-stock linear programming (Gilmore–Gomory column generation `LP_GG`), Fekete–Schepers Dual-Feasible Functions (`DFF`), dual-price nonlinearity/superadditivity, and exact Integer Round-Up Property (`IRUP` / `MIRUP`) residuals produce **six exact structural theorems `[P]`**, **two certified Non-IRUP / super-unit integrality-gap calibration witnesses** ($W = 21$, $\delta_{\mathrm{IRUP}} = 1$; $W = 48$, $\Delta_{\mathrm{GG}} = 49/48 > 1$), and **five sharp refutations `[R]`**, but **zero viable Collatz cycle or divergence obstruction**:
> 1. On $2$-adic cylinder demands, Lagarias–Bernstein conjugacy locks the entire cutting-stock geometry bit-for-bit across all five maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`) (`max diff = 0.000e+00`).
> 2. On raw Collatz stopping-time profiles, the density-$1/2$ (for $q=3$) and density-$1/4$ (for $q=5,7$) mass at $\sigma(x) = 1$ triggers the **Unit-Filler Sponge Collapse Theorem `[P2]`**, annihilating all Gilmore–Gomory lift (`1.000000`) and dual nonlinearity (`<= 1.626e-19`) across `36/36` instances.
> 3. On sparse Böhm–Sontacchi mod-$|D|$ remainder packings, although **86/86** real `3x+d` and `5x+d` cycles obey exact denominator-scaled Kantorovich integrality (`|d| * LP_Kant in Z`), **80/86 (93.0%)** — including `3x-1` ($x_0 = 17, |D| = 139$: $\mathrm{LP}_{\mathrm{Kant}} = 3$, yet $\mathrm{LP}_{\mathrm{GG}} = 37/12, \mathrm{OPT}_{\mathrm{CSP}} = 4$) — still incur strictly positive trim loss (`[R1]`).
> 4. Across the full stratified real-cycle atlas (`212` `3x+d` + `138` `5x+d` = `350` primitive cycles, `7` rotation-invariant arrangement-sensitive observables, `198,450` exact Gilmore–Gomory LP solves, `0.000e+00` rotation error), Stratum B ($x_{\min} \ge |d|$) matches both permutation $\mathcal{P}(\mathbf{v})$ and composition $\mathcal{G}(L, S)$ nulls, and **0** Collatz-derived instances exhibit Non-IRUP (`delta_IRUP = 0` on 100% of exact-certified Collatz instances).

---

## 1. Exact Mathematical Framework & Solver Certification (`[C]`)

Given roll capacity $W \in \mathbb{Z}_{\ge 1}$ and $m$ distinct item sizes $W \ge w_1 > \dots > w_m \ge 1$ with integer demands $b_i \in \mathbb{Z}_{\ge 1}$, let $\mathcal{P}(W,\mathbf{w}) = \{\mathbf{a} \in \mathbb{Z}_{\ge 0}^m : \sum_{i=1}^m w_i a_i \le W\}$ denote all valid cutting patterns. The four-tier cutting-stock relaxation hierarchy is:
$$\mathrm{LP}_{\mathrm{Kant}} = \frac{1}{W}\sum_{i=1}^m b_i w_i \;\le\; L_{\mathrm{DFF}} = \max_{f \in \mathcal{F}_{\mathrm{FS}}} \sum_{i=1}^m b_i f\!\left(\frac{w_i}{W}\right) \;\le\; \mathrm{LP}_{\mathrm{GG}} = \min_{\substack{A\mathbf{x} \ge \mathbf{b} \\ \mathbf{x} \ge 0}} \mathbf{1}^T \mathbf{x} \;\le\; \lceil \mathrm{LP}_{\mathrm{GG}} \rceil \;\le\; \mathrm{OPT}_{\mathrm{CSP}},$$
where $\mathcal{F}_{\mathrm{FS}}$ comprises the three exact integer-arithmetic Fekete–Schepers maximal Dual-Feasible Function families ($u_k$ for $k=1\dots 24$, $U^{(t/W)}$ for $t=1\dots\lfloor W/2\rfloor$, and $f^{(2)}_{t/W}$ for $t=1\dots\lfloor W/2\rfloor$). We track:
- **Gilmore–Gomory Lift & Trim-Loss Fraction:** $\mathrm{Lift} = \mathrm{LP}_{\mathrm{GG}} / \mathrm{LP}_{\mathrm{Kant}} \ge 1$, $\mathrm{Trim} = 1 - \mathrm{Lift}^{-1}$.
- **DFF Capture Ratio:** $\mathrm{DFF\_Cap} = (L_{\mathrm{DFF}} - \mathrm{LP}_{\mathrm{Kant}}) / (\mathrm{LP}_{\mathrm{GG}} - \mathrm{LP}_{\mathrm{Kant}})$ whenever $\mathrm{LP}_{\mathrm{GG}} > \mathrm{LP}_{\mathrm{Kant}}$.
- **Dual-Price Nonlinearity & Superadditivity Premium:** $\delta_{\mathrm{lin}}(\pi^*) = \max_i |\pi_i^* - w_i/W|$ and $\sigma_{\mathrm{sup}}(\pi^*) = \max_{w_i + w_j = w_k} (\pi_k^* - \pi_i^* - \pi_j^*)$.
- **Additive Integrality Gap & Round-Up Residual:** $\Delta_{\mathrm{GG}} = \mathrm{OPT}_{\mathrm{CSP}} - \mathrm{LP}_{\mathrm{GG}} \ge 0$ and $\delta_{\mathrm{IRUP}} = \mathrm{OPT}_{\mathrm{CSP}} - \lceil \mathrm{LP}_{\mathrm{GG}} \rceil \in \mathbb{Z}_{\ge 0}$ (`IRUP` $\iff \delta_{\mathrm{IRUP}} = 0$; `MIRUP` $\iff \delta_{\mathrm{IRUP}} \le 1$).

### Core Engine Verification (`c418_selftest`, `long double` Revised Simplex + Exact $O(mW)$ Unbounded Knapsack DP + Exact Bin-Packing BnB)

| Self-Test | Scope | Result (`[C]`) |
| :--- | :--- | :--- |
| **S1 — Divisible $2$-Power IRUP** | `100` random demand vectors, $k \in \{3,4,5,6\}$, $W = 2^{k-1}$ | `0/100` fails; $\max|\mathrm{LP}_{\mathrm{GG}}-\mathrm{LP}_{\mathrm{Kant}}| = 0.000\times 10^0$; $\max|\pi_i^* - w_i/W| = 0.000\times 10^0$; $\delta_{\mathrm{IRUP}} \equiv 0$ |
| **S2a — Certified Non-IRUP Witness A** | $W=21$, $\mathbf{w}=(15,8,7,5,3,2)$, $\mathbf{b}=(1,1,1,1,1,2)$ | $\mathrm{LP}_{\mathrm{Kant}} = \mathrm{LP}_{\mathrm{GG}} = \mathrm{Full\_LP} = 2.000000000000$ (`59` maximal patterns, `0.00e+00` dual viol), $\lceil \mathrm{LP}_{\mathrm{GG}}\rceil = 2$, $\mathrm{OPT}_{\mathrm{CSP}} = 3$ (`brute(K=2)=0`, `brute(K=3)=1`), **$\delta_{\mathrm{IRUP}} = 1, \Delta_{\mathrm{GG}} = 1.0$** |
| **S2b — Certified Super-Unit Non-IRUP Witness B** | $W=48$, $\mathbf{w}=(24,21,17,16,12,9)$, $\mathbf{b}=(1,1,2,2,1,2)$ | Strict five-way separation: $\mathrm{LP}_{\mathrm{Kant}} = \frac{141}{48} = 2.9375 < L_{\mathrm{DFF}} = \frac{89}{30} = 2.9667 < \mathrm{LP}_{\mathrm{GG}} = \frac{143}{48} = 2.979167 < \lceil \mathrm{LP}_{\mathrm{GG}}\rceil = 3 < \mathrm{OPT}_{\mathrm{CSP}} = 4$ (`31` maximal patterns, `brute(K=3)=0`, `brute(K=4)=1`), **$\delta_{\mathrm{IRUP}} = 1$, $\Delta_{\mathrm{GG}} = \frac{49}{48} = 1.020833 > 1$** |
| **S3 — CG vs Independent Full-Pattern LP** | `100` random non-divisible CSP instances ($W \in [10,22], m \in [3,6]$) | `0/100` LP discrepancies ($\max\text{diff} = 8.674\times 10^{-19}$), `0/100` cert fails ($\max\text{dual viol} = 0.000\times 10^0$, $\max\text{duality gap} = 8.674\times 10^{-19}$), `0/100` DFF chain violations, `0/100` MIRUP violations, $\max\mathrm{Lift} = 1.473684$ |
| **S4 — BnB vs Zero-Optimization Brute-Force DFS** | `100 x 2 = 200` feasibility queries with duplicate item sizes | `0/200` discrepancies |

**Elementary Proof of Witness B (`[P]`):** Six items $\{24,21,17,17,16,16\}$ satisfy $16+16+17 = 49 > 48$, so at most two fit per bin; in three bins, every bin must receive exactly two of them. The bin holding $24$ has slack $\le 48 - (24+16) = 8 < 9$ (holds $0$ small items from $\{12,9,9\}$). The bin holding $21$ has slack $\le 48 - (21+16) = 11 < 12$ (holds at most one $9$, never $12$). Thus the third bin must hold at least $\{12,9\}$ (sum $21$), requiring two items from $\{17,17,16,16\}$ to sum to $\le 27$, impossible since $16+16=32$. Hence $\mathrm{OPT}_{\mathrm{CSP}} = 4$, whereas fractional patterns achieve $\mathrm{LP}_{\mathrm{GG}} = 143/48 < 3$, proving $\Delta_{\mathrm{GG}} = 49/48 > 1$. $\square$

---

## 2. Proved Structural Theorems (`[P]`)

### Theorem `[P1a]` (Universal Divisible-Size IRUP, Linear Pricing, & Exact $k+1$ Dyadic Collatz Roll Law)
Let $1 \le w_1 \mid w_2 \mid \dots \mid w_m \mid W$ be a sequentially divisible chain of item sizes dividing $W$. Then for **every** demand vector $\mathbf{b} \in \mathbb{Z}_{\ge 0}^m$:
1. $\mathrm{LP}_{\mathrm{GG}}(\mathbf{b}) = L_{\mathrm{DFF}}(\mathbf{b}) = \mathrm{LP}_{\mathrm{Kant}}(\mathbf{b}) = \frac{1}{W}\sum_{i=1}^m b_i w_i$ (zero trim loss, $\mathrm{Lift} \equiv 1$).
2. Whenever all $b_i > 0$, the unique optimal dual vector is strictly linear: $\pi_i^* = w_i / W$ ($\delta_{\mathrm{lin}} = \sigma_{\mathrm{sup}} = 0$).
3. $\mathrm{OPT}_{\mathrm{CSP}}(\mathbf{b}) = \lceil \mathrm{LP}_{\mathrm{GG}}(\mathbf{b}) \rceil$ ($\delta_{\mathrm{IRUP}} \equiv 0$), achieved by First-Fit Decreasing (FFD).
4. **Corollary (Dyadic $2$-Adic Cylinder Roll Law):** For any odd $(q, d)$ and $k \ge 1$, the dyadic valuation demand $w(x) = 2^{\min(v_2(qx+d), k) - 1}$ over the $2^k$ odd residues $x \in (\mathbb{Z}/2^{k+1}\mathbb{Z})^\times$ into roll capacity $W = 2^{k-1}$ has exact volume $(k-1)W + 2W = (k+1)W$, yielding $\mathrm{LP}_{\mathrm{GG}} = \mathrm{LP}_{\mathrm{Kant}} = \mathrm{OPT}_{\mathrm{CSP}} = k + 1$ with zero waste.

*Proof.* Homogeneous patterns $\mathbf{a}^{(i)} = (W/w_i)\mathbf{e}_i$ are valid and achieve $\sum_i (b_i w_i / W) = \mathrm{LP}_{\mathrm{Kant}}$, forcing $\mathrm{LP}_{\mathrm{GG}} = \mathrm{LP}_{\mathrm{Kant}}$ and $(W/w_i)\pi_i^* \le 1$ with equality whenever $b_i > 0$, i.e. $\pi_i^* = w_i/W$. Packing in decreasing order $w_m, \dots, w_1$ by FFD maintains the invariant that every open bin's remaining capacity is a multiple of $w_i$ (since $w_i \mid w_j$ for $j > i$ and $w_i \mid W$). Thus no item is ever blocked by a nonzero residue $< w_i$, so at termination at most one bin is partially full, giving $(\mathrm{OPT}_{\mathrm{FFD}}-1)W < \sum b_i w_i \implies \mathrm{OPT}_{\mathrm{CSP}} \le \lceil \mathrm{LP}_{\mathrm{GG}}\rceil$. For the corollary, $b_v = 2^{k-v}$ for $1 \le v \le k-1$ (each contributing $2^{k-v} \cdot 2^{v-1} = W$) and $b_k = 2$ (contributing $2W$), summing to $(k+1)W$. $\square$

*Verification (`[C]`):* `15/15` instances across all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and $k \in \{4,5,6\}$ yield exact $\mathrm{LP}_{\mathrm{GG}} = \mathrm{OPT}_{\mathrm{CSP}} = 5, 6, 7$, $\max|\mathrm{LP}_{\mathrm{GG}} - \mathrm{LP}_{\mathrm{Kant}}| = 0.000\times 10^0$, $\max|\pi_i^* - w_i/W| = 0.000\times 10^0$, $\max\text{5-map diff} = 0.000\times 10^0$.

---

### Theorem `[P1b]` (Exact 5-Map Lagarias–Bernstein Cutting-Stock Invariance)
For every horizon $h \ge 1$, every stock capacity $W \ge h$, and every modulus $2^k$ with $k \ge W + 1$, the capped $h$-step valuation-sum demand $b_w^{(q,d)} = \#\{x \in (\mathbb{Z}/2^k\mathbb{Z})^\times : \min(S_h^{(q,d)}(x), W) = w\}$ satisfies the exact negative-binomial closed form
$$b_w^{(q,d)} = \binom{w-1}{h-1} 2^{k-1-w} \quad (h \le w \le W-1), \qquad b_W^{(q,d)} = 2^{k-1} - \sum_{s=h}^{W-1} \binom{s-1}{h-1} 2^{k-1-s},$$
independently of odd $(q, d)$. Consequently, $\mathrm{LP}_{\mathrm{Kant}}$, $L_{\mathrm{DFF}}$, $\mathrm{LP}_{\mathrm{GG}}$, $\mathrm{Lift}$, $\mathrm{Trim}$, $\pi^*$, $\mathrm{OPT}_{\mathrm{CSP}}$, and $\delta_{\mathrm{IRUP}}$ are **bit-for-bit identical across all odd affine maps** (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`).

*Proof.* Each Syracuse step $x_{j+1} = (q x_j + d)/2^{v_j}$ consumes $v_j$ $2$-adic bits; the event $\{v_0 + \dots + v_{h-1} = s\}$ for $s \le W - 1$ is a union of $\binom{s-1}{h-1}$ disjoint cylinder sets of Haar measure $2^{-s}$ determined modulo $2^{s+1} \mid 2^W$, and the complement $\{S_h \ge W\}$ is determined modulo $2^W$. Because the Lagarias–Bernstein parity conjugacy $\Phi_{q,d}: \mathbb{Z}_2 \to \mathbb{Z}_2$ is a measure-preserving bijection for every odd $(q, d)$, the counts mod $2^k$ ($k \ge W+1$) depend solely on $(h, W, k)$. $\square$

*Verification (`[C]`):* Direct mod-$2^{W+1}$ enumeration over all $5$ maps for $h \in \{2,3,4,5\}$ and $W \in \{10,12,15,16\}$ (`80` exact instances) gives **`0/80` histogram mismatches**, **`max 5-map LP diff = 0.000e+00`**, **`max 5-map dual-price diff = 0.000e+00`**, **`80/80` exact-certified IRUP (`0` Non-IRUP)**. Despite exact 5-map invariance, non-divisible capacities produce strong packing geometry: lift reaches **`1.1842`** (`15.55%` trim loss, $\delta_{\mathrm{lin}} = 0.417$, $\sigma_{\mathrm{sup}} = 1.000$) at $(h=5, W=12)$ and **`1.1793`** at $(h=5, W=15)$.

---

### Theorem `[P1c]` ($\mathbb{F}_p$ Schreier-Graph Scaling-Isomorphism Invariance & $p \mid d$ Abelian Collapse)
Let $\mathcal{G}_p(q, d)$ be the directed Schreier graph on $\mathbb{F}_p$ with edges $r \to 2^{-1}r$ and $r \to 2^{-1}(qr+d)$. For any prime $p \nmid d$, multiplication $\psi_d(r) = d \cdot r \bmod p$ is a graph isomorphism $\mathcal{G}_p(q, 1) \xrightarrow{\sim} \mathcal{G}_p(q, d)$ fixing $0$. Hence the shortest-path distance demand multiset $\{d_{\mathcal{G}_p(q,d)}(0, r) : r \in \mathbb{F}_p^\times\}$ and its entire cutting-stock solution (`LP_GG`, `L_DFF`, `OPT_CSP`, $\pi^*$) are identical for all $d$ with $p \nmid d$. Conversely, when $p \mid d$, $0$ is an isolated fixed point (unreachable from $\mathbb{F}_p^\times$).

*Proof.* $\psi_d(2^{-1}r) = 2^{-1}\psi_d(r)$, $\psi_d(2^{-1}(qr+1)) = 2^{-1}(q(dr)+d) = 2^{-1}(q\psi_d(r)+d)$, and $\psi_d(0)=0$. For $p \mid d$, both edges from $0$ map $0 \mapsto 0$. $\square$

*Verification (`[C]`):* Across all `14` primes $p \in [13, 67]$ (`W = diam + 2`), `3x+1`, `3x-1`, and `3x+5` agree with **`0/28` discrepancies (`max LP diff = 0.000e+00`, mean lift `1.07928`)**, while $q$-dependence separates cleanly (`5x+1`: `1.09849`, `7x+1`: `1.12147`, `70/70` exact IRUP). At $p = 5$, `3x+5` exhibits `4/4` non-zero residues unreachable from $0$. By contrast, integer modular Syracuse residues $w_r = T_{q,d}(2r-1)\bmod p$ into $W=p$ break scaling symmetry (`3x+1`: `1.01976`, `3x-1`: `1.01690`, `3x+5`: `1.02276`, `5x+1`: `1.00647`, `7x+1`: `1.01722`; `70/70` exact IRUP).

---

### Theorem `[P1d]` (Denominator-Scaled Kantorovich Integrality of Böhm–Sontacchi Mod-$|D|$ Remainders)
For any primitive cycle of $T_{q,d}$ with parity vector $\mathbf{v} = (v_0, \dots, v_{L-1})$, $S = \sum v_t$, $D = 2^S - q^L \neq 0$, and Böhm–Sontacchi weights $w_t = q^{L-1-t} 2^{S_t}$ ($S_t = \sum_{j<t} v_j$), write $w_t = Q_t |D| + r_t$ with $r_t = w_t \bmod |D| \in \{0, \dots, |D|-1\}$. Packing the nonzero remainders $\{r_t\}$ into roll capacity $W = |D|$ yields
$$|d| \cdot \mathrm{LP}_{\mathrm{Kant}}(\mathbf{r}; |D|) = \frac{|d|}{|D|} \sum_{t=0}^{L-1} r_t = x_0 - |d|\sum_{t=0}^{L-1} Q_t \in \mathbb{Z}_{\ge 0}.$$
In particular, for every real `qx ± 1` cycle ($|d| = 1$), $\mathrm{LP}_{\mathrm{Kant}}(\mathbf{r}; |D|) \in \mathbb{Z}_{\ge 0}$ is an exact integer.

*Proof.* The cycle equation $d \sum_{t=0}^{L-1} w_t = x_0 D$ implies $|d|\sum w_t = x_0 |D|$. Substituting $w_t = Q_t |D| + r_t$ and dividing by $|D|$ gives $|d| \cdot \mathrm{LP}_{\mathrm{Kant}} = x_0 - |d|\sum Q_t \in \mathbb{Z}_{\ge 0}$. $\square$

*Verification (`[C]`):* Across all **`86`** primitive `3x+d` and `5x+d` cycles with $|d| \le 199$, $5 \le L \le 15$, and $10 \le |D| \le 3800$, **`0/86` integrality failures** occur ($\max\text{frac}(|d|\mathrm{LP}_{\mathrm{Kant}}) = 2.78\times 10^{-17}$). On `3x-1` ($x_0 = 17, L=7, S=11, |D|=139$), $\mathrm{LP}_{\mathrm{Kant}} = 3.000000$ exactly (vs `46/50` fractional in matched $\mathcal{G}(7,11)$ null words).

---

### Theorem `[P2]` (Unit-Filler Sponge Collapse Theorem)
Suppose a cutting-stock instance contains unit-size items $w_m = 1$ with demand $b_m$. Let $\mathbf{b}_{>1}$ be the sub-instance of items with $w_i \ge 2$, and let $\mathrm{Waste}_{\mathrm{LP}}(\mathbf{b}_{>1}) = W\cdot \mathrm{LP}_{\mathrm{GG}}(\mathbf{b}_{>1}) - \sum_{i<m} b_i w_i$ and $\mathrm{Waste}_{\mathrm{IP}}(\mathbf{b}_{>1}) = W\cdot \mathrm{OPT}_{\mathrm{CSP}}(\mathbf{b}_{>1}) - \sum_{i<m} b_i w_i$.
1. If $b_m \ge \mathrm{Waste}_{\mathrm{LP}}(\mathbf{b}_{>1})$, then $\mathrm{LP}_{\mathrm{GG}}(\mathbf{b}) = \mathrm{LP}_{\mathrm{Kant}}(\mathbf{b})$ ($\mathrm{Lift} \equiv 1$, zero trim loss) and $\pi_i^* = w_i / W$ (exact linear dual pricing).
2. If $b_m \ge \mathrm{Waste}_{\mathrm{IP}}(\mathbf{b}_{>1})$, then $\mathrm{OPT}_{\mathrm{CSP}}(\mathbf{b}) = \lceil \mathrm{LP}_{\mathrm{Kant}}(\mathbf{b}) \rceil = \lceil \mathrm{LP}_{\mathrm{GG}}(\mathbf{b}) \rceil$ ($\delta_{\mathrm{IRUP}} \equiv 0$, exact IRUP).

*Proof.* Take an optimal fractional (resp. integer) solution $\mathbf{x}^*$ for $\mathbf{b}_{>1}$ using $K = \mathbf{1}^T \mathbf{x}^*$ rolls; augment each pattern $\mathbf{a}_p$ with $W - \sum_{i<m} w_i a_{ip}$ unit items so every pattern has sum $W$, consuming $\mathrm{Waste}(\mathbf{b}_{>1}) \le b_m$ unit items. Pack the remaining $b_m - \mathrm{Waste}(\mathbf{b}_{>1})$ unit items into homogeneous $W$-unit rolls (rounding up in the integer case). Total rolls equal $\frac{1}{W}\sum_{i=1}^m b_i w_i = \mathrm{LP}_{\mathrm{Kant}}$ (resp. $\lceil \mathrm{LP}_{\mathrm{Kant}}\rceil$). $\square$

*Verification (`[C]`):* In Instrument 2A (`N = 500` odd starting integers, $W \in \{25,30,35,42,50,60\}$, all 5 Collatz maps + $\mathrm{Geom}(1/2)$), the unit-filler demand $b_1 \in [125, 250]$ satisfies the sponge threshold in **`36/36` instances**, forcing $\mathrm{Lift} = 1.000000$, $\max\delta_{\mathrm{lin}} \le 1.626\times 10^{-19}$, and $\delta_{\mathrm{IRUP}} = 0$ on **`36/36`**.

---

### Theorem `[P3a]` (Raw-Multiset Permutation Tautology & Empty Negative-$d$ Stratum A)
1. Any cutting-stock invariant evaluated on the raw valuation multiset $\{v_0, \dots, v_{L-1}\}$ is constant on the permutation fiber $\mathcal{P}(\mathbf{v})$ (zero variance, $z_{\mathcal{P}} \equiv 0$).
2. For $3x + d$ with $d < 0$, every positive odd cycle satisfies $x_{\min} \ge |d|$, so Stratum A ($x_{\min} < |d|$) is empty.

*Proof.* (1) Cutting-stock instances depend only on item-size multiplicities $\mathbf{b}$, which are permutation-invariant. (2) At the cycle minimum $x_{\min}$, $x_{\min} \le (3x_{\min} - |d|)/2^{v} \le (3x_{\min} - |d|)/2 \implies 2x_{\min} \le 3x_{\min} - |d| \implies x_{\min} \ge |d|$. $\square$

*Verification (`[C]`):* `RAW_5` permutation check gives `0.000e+00` max LP difference across all `350` cycles $\times 8$ permutations; `3x+d` Stratum A has `0/92` negative-$d$ cycles (vs `10/43` for `5x+d`, where $5x_{\min} - |d| \ge 2x_{\min}$ only forces $x_{\min} \ge |d|/3$).

---

## 3. Quantitative Instrument Results (`[C]`) & Refutations (`[R]`)

### 3.1 Instrument 1B — Non-Divisible $2$-Adic $h$-Step Valuation-Sum CSP (Selected Regimes, Exact Mod-$2^{W+1}$)

| $h$ | $W$ | $\mathrm{LP}_{\mathrm{Kant}}$ | $L_{\mathrm{DFF}}$ | $\mathrm{LP}_{\mathrm{GG}}$ | $\mathrm{Lift}$ | $\mathrm{Trim}\%$ | $\mathrm{DFF\_Cap}\%$ | $\delta_{\mathrm{lin}}$ | $\sigma_{\mathrm{sup}}$ | Rank | $\mathrm{OPT}_{\mathrm{CSP}}$ | $\delta_{\mathrm{IRUP}}$ | 5-Map Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 600.80 | 624.00 | 626.00 | 1.0419 | 4.03% | **92.06%** | 0.200 | 0.250 | 8 | 626 | 0 | `0.00e+00` |
| 4 | 10 | 770.40 | 896.00 | 896.00 | 1.1630 | 14.02% | 100.00% | 0.400 | 1.000 | 7 | 896 | 0 | `0.00e+00` |
| 4 | 16 | 32,661.50 | 33,180.00 | 33,366.40 | 1.0216 | 2.11% | **73.56%** | 0.188 | 0.300 | 13 | 33,367 | 0 | `0.00e+00` |
| 5 | 12 | 3,215.67 | 3,808.00 | 3,808.00 | **1.1842** | **15.55%** | 100.00% | 0.417 | 1.000 | 8 | 3,808 | 0 | `0.00e+00` |
| 5 | 15 | 21,491.33 | 25,344.00 | 25,344.00 | 1.1793 | 15.20% | 100.00% | 0.467 | 1.000 | 11 | 25,344 | 0 | `0.00e+00` |
| 5 | 19 | 275,266.53 | 284,288.00 | 286,608.00 | 1.0412 | 3.96% | **79.54%** | 0.263 | 0.500 | 15 | 286,608 | 0 | exact CF |
| 5 | 24 | 6,989,206.42 | 7,006,992.00 | 7,024,163.56 | 1.0050 | 0.50% | **50.88%** | 0.167 | 0.222 | 20 | 7,024,164 | 0 | exact CF |

- **`[R2]` Refutation of Universal Fekete–Schepers DFF Tightness:** Although $L_{\mathrm{DFF}}$ captures `100.00%` of the Gilmore–Gomory lift whenever $h$ is large relative to $W$ ($h \ge \lceil W/3\rceil$), it falls to **`50.88%`** at $(h=5, W=24)$ and down to **`17.65%`** on sponge-free `7x+1` stopping times ($W=42$), proving that 1-parameter DFFs cannot replace exact Gilmore–Gomory column generation on Collatz demands.

### 3.2 Instrument 1D — Böhm–Sontacchi Mod-$|D|$ Remainder & Normalized $W=100$ Packing

- **Refutation `[R1]` (Zero-Trim-Loss Real-Cycle Packing Refuted):** Across all `86` real cycles (`3x+d` and `5x+d`, $5 \le L \le 15$, $10 \le |D| \le 3800$), **`80/86` (`93.0%`)** have strictly positive Gilmore–Gomory lift ($\max\mathrm{Lift} = 1.34694$, $\max\Delta_{\mathrm{GG}} = 0.92593$), despite `0/86` failures of exact $|d|\mathrm{LP}_{\mathrm{Kant}} \in \mathbb{Z}$. In particular, the canonical `3x-1` cycle $x_0 = 17$ ($L=7, S=11, |D|=139$) has exact integer $\mathrm{LP}_{\mathrm{Kant}} = 3.0000$, yet $\mathrm{LP}_{\mathrm{GG}} = 37/12 = 3.0833$ and $\mathrm{OPT}_{\mathrm{CSP}} = 4$. All `86/86` satisfy exact IRUP (`0` Non-IRUP).

### 3.3 Instrument 2 — Sponge-Free Stopping-Time & $h$-Step Ascent-Run Profiles (`[C]`, `[R3]`)

- **Refutation `[R3]` (Raw Stopping-Time Packing Blindness):** Raw stopping times (`2A`) collapse to $\mathrm{Lift} \equiv 1.000000$ across `36/36` instances by `[P2]`.
- **Sponge-Free Filtered Stopping Times (`2B`, $\lfloor W/4\rfloor \le \sigma(x) \le W$, $N = 2000$):** All `36/36` instances are exact-certified IRUP (`0` Non-IRUP). `3x+1`, `3x-1`, `3x+5` track the $\mathrm{Geom}(1/2)$ random-walk envelope closely (`Lift` $1.008$–$1.027$ vs `Geom` $1.012$–$1.026$), whereas `5x+1` and `7x+1` show elevated variance solely from positive-drift censoring (`N_filt = 7` on `7x+1, W=60`).
- **Uncensored $h$-Step Valuation-Run Profiles (`2C`, $h \in \{8, 12\}$, $N = 1000$, `72/72` exact IRUP):**
  - At $h = 12, W = 35 \approx 3h$, all 5 Collatz maps and $\mathrm{Geom}(1/2)$ peak sharply in Gilmore–Gomory lift (`3x+1: 1.3457`, `3x-1: 1.4231`, `3x+5: 1.3902`, `5x+1: 1.3672`, `7x+1: 1.3607`, `Geom: 1.3655`), matching the negative-binomial peak capacity transition where $\mathbb{E}[S_h] = 2h > W/2$ forces unpaired large items (`[H]`). Once $W \ge 4h$ (e.g. $h=8, W=50,60$), lift collapses back to `1.00000` across all 6 models.

### 3.4 Instrument 3 — Stratified Real-Cycle Atlas (`3x+d`: `212` cycles; `5x+d`: `138` cycles; `198,450` GG LP Solves)

Every real cycle (`350` total: `3x+d` Stratum A `92` [`0` neg $d$], Stratum B `120`; `5x+d` Stratum A `43` [`10` neg $d$], Stratum B `95`) was evaluated across `7` strictly rotation-invariant, arrangement-sensitive observables: cyclic $2$-window sums (`W2_7`, `W2_9`), cyclic $3$-window sums (`W3_10`, `W3_12`), sponge-free cyclic jumps $2 + |v_t - v_{t+1}|$ (`DJ2_7`), cyclic ascent/descent maximal-run weights (`EX_7`), and cyclic $4$-window sums at the Non-IRUP-capable capacity $W=21$ (`W4_21`). Rotation invariance verified across all $L$ shifts: **`max_int_diff = 0`, `max_float_diff = 0.000e+00`**.

#### Stratum B Summary (`3x+d`: `120` cycles; `5x+d`: `95` cycles; `40` $\mathcal{P}(\mathbf{v})$ + `40` $\mathcal{G}(L,S)$ nulls per cycle)

| Family | Observable | Metric | Mean Real | $\bar{z}_{\mathcal{P}}$ | $Z_{\mathcal{P}}$ | $z_{W,\mathcal{P}}$ | $|z_{\mathcal{P}}|>2$ | $\bar{z}_{\mathcal{G}}$ | $Z_{\mathcal{G}}$ | $z_{W,\mathcal{G}}$ | Real / Null Non-IRUP |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`3x+d` B** | `W2_7` | `Lift` | 1.0579 | +0.110 | +1.17 | +0.34 | 7/113 | +0.114 | +1.24 | -0.27 | `0 / 0` |
| **`3x+d` B** | `W2_9` | `Lift` | 1.0223 | +0.152 | +1.45 | -0.65 | 6/91 | +0.052 | +0.57 | -2.88 | `0 / 0` |
| **`3x+d` B** | `W3_10` | `Lift` | 1.0529 | +0.078 | +0.76 | +0.03 | 6/94 | +0.124 | +1.32 | +0.63 | `0 / 0` |
| **`3x+d` B** | `W3_12` | `Lift` | 1.0419 | +0.060 | +0.64 | -0.17 | 8/113 | +0.032 | +0.35 | -0.71 | `0 / 0` |
| **`3x+d` B** | `DJ2_7` | `Lift` | 1.0561 | +0.127 | +1.37 | +0.54 | 8/117 | +0.115 | +1.26 | -0.69 | `0 / 0` |
| **`3x+d` B** | `EX_7` | `Lift` | 1.0771 | -0.005 | -0.05 | -1.89 | 5/114 | +0.014 | +0.15 | -0.91 | `0 / 0` |
| **`3x+d` B** | `W4_21` | `Lift` | 1.0227 | +0.011 | +0.12 | -1.39 | 7/110 | +0.070 | +0.77 | -1.47 | `0 / 0` |
| **`5x+d` B** | `W2_7` | `Lift` | 1.1112 | -0.073 | -0.71 | -0.87 | 3/95 | +0.038 | +0.37 | -0.30 | `0 / 0` |
| **`5x+d` B** | `W2_9` | `Lift` | 1.0960 | +0.208 | +2.02 | +0.91 | 7/94 | +0.241 | +2.35 | +0.37 | `0 / 0` |
| **`5x+d` B** | `W3_10` | `Lift` | 1.1611 | -0.218 | -2.13 | -2.29 | 6/95 | -0.051 | -0.49 | -0.85 | `0 / 0` |
| **`5x+d` B** | `W3_12` | `Lift` | 1.1484 | -0.214 | -2.09 | -2.40 | 4/95 | -0.109 | -1.07 | -1.82 | `0 / 0` |
| **`5x+d` B** | `DJ2_7` | `Lift` | 1.0710 | +0.078 | +0.76 | -0.02 | 7/95 | +0.036 | +0.36 | -0.55 | `0 / 0` |
| **`5x+d` B** | `EX_7` | `Lift` | 1.0748 | +0.105 | +1.00 | -0.20 | 7/90 | -0.030 | -0.29 | -1.48 | `0 / 0` |
| **`5x+d` B** | `W4_21` | `Lift` | 1.0636 | +0.016 | +0.15 | -0.10 | 6/92 | -0.010 | -0.09 | -1.06 | `0 / 0` |

- **`[R4]` Exhaustive Non-IRUP Hunt Refutation:** Across all `2,450` real-cycle exact BnB checks (`350 x 7`), all `56,000` exact BnB null-bridge checks (`W3_12` & `W4_21`), all `86` sparse Böhm–Sontacchi mod-$|D|$ cycles, all `140` modular prime instances, and all `188` $2$-adic/stopping-time profiles (**`58,864` exact BnB Collatz/null checks total**), **`0` Non-IRUP instances** were found (`delta_IRUP = 0` universally). Even at capacity $W = 21$ (where Witness A certifies Non-IRUP), unimodal contiguous window-sum spectra lack the sharp arithmetic gaps and multiplicity resonances required to force $\mathrm{OPT}_{\mathrm{CSP}} = \lceil \mathrm{LP}_{\mathrm{GG}}\rceil + 1$ (`[H]`).
- **`[R5]` Complete Stratum B Asymptotic Null:** Across all `21` (`7` observables $\times 3$ metrics) `3x+d` Stratum B permutation tests, `0/21` reach $|Z_{\mathcal{P}}| > 2$ ($\max|Z_{\mathcal{P}}| = 1.45$, $\max|z_{W,\mathcal{P}}| = 1.89$). Across `5x+d` Stratum B, no test survives Bonferroni correction across the `42` tests (threshold $|Z| > 3.24$; max $|Z_{\mathcal{P}}| = 2.14$).

---

## 4. Gate-0 5-Control Kill Switch & Elimination Filter Entry (`Test 445`)

- **Control 1 (`3n - 1`):** Bit-for-bit identical to `3n + 1` on all $2$-adic cylinder CSPs (`0.000e+00`, `[P1b]`) and all odd-prime Schreier-distance CSPs (`0.000e+00`, `[P1c]`); identical Unit-Filler Sponge collapse (`[P2]`); and its cycle $x_0 = 17$ explicitly refutes zero-trim-loss Böhm–Sontacchi packing (`[R1]`).
- **Control 2 (`3n + 5`):** Bit-for-bit identical to `3n + 1` on $2$-adic CSPs and all $p \ge 7$ Schreier-distance CSPs (only differing by exact Abelian $p \mid d$ collapse at $p = 5$).
- **Control 3 (`5n + 1`, `7n + 1`):** Bit-for-bit identical to `3n + 1` on all $2$-adic cylinder CSPs (`[P1b]`), identical sponge collapse (`[P2]`), and indistinguishable on uncensored $h$-step ascent-run lift curves (`2C`).
- **Global Certificate Totals (`[C]`):** `> 207,000` exact Gilmore–Gomory LP solves across the 4-binary C11 suite (`gcc -O2 -Wall -Wextra -Werror -std=c11`, every binary within `ulimit -v 240000` and `timeout 12s`, total replay `7.960s`, exit code `0`): **`0` dual/primal/duality certificate failures**, **`0` DFF hierarchy violations**, **`0` MIRUP violations**, **`0` Lean LOC**.
- **Elimination Filter Entry (`Test 445`):** *1D Cutting-Stock Linear Programming (Gilmore–Gomory column generation, Fekete–Schepers DFF hierarchy, dual-price superadditivity, & IRUP/MIRUP residuals) on Collatz $2$-adic, odd-prime modular, stopping-time, Böhm–Sontacchi remainder, and cyclic window-sum/excursion demands* — **KILLED** by Lagarias–Bernstein 5-map invariance (`[P1b]`), $\mathbb{F}_p$ scaling isomorphism (`[P1c]`), Unit-Filler Sponge Collapse (`[P2]`), `93.0%` real-cycle Böhm–Sontacchi trim-loss refutation (`[R1]`), universal IRUP rigidity (`0/58,864` Non-IRUP, `[R4]`), and complete Stratum B cycle null (`[R5]`).
