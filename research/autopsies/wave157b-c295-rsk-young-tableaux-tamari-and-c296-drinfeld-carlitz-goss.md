# Wave 157B — Continent 295 (Test 322) & Continent 296 (Test 323): Robinson–Schensted (RSK) Young Tableaux / Tamari Associahedron Geometry & Drinfeld–Carlitz Module / Carlitz–Goss Bernoulli Dynamics

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#114` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 295 (`Elimination Filter Test 322`):** Robinson–Schensted (RSK) Young tableaux, Hook-Length dimensions $f^\lambda$, Terras $Q_k$ Plancherel vs. coalescence-driven super-Plancherel scaling (`LDS(Q_{19}^{3,+1}) = 3.8449\sqrt{n}`, `4.2606\sqrt{n}` at $k=21$), exact full-diagram sign-flip duality $\lambda(Q_k^{(q,-d)})-e_1=(\lambda(Q_k^{(q,+d)})-e_1)'$, complete 6-for-6 global $S_3$ pattern-avoidance classification on divergent `3x+1` orbits (`3/6` killed, `Av(231)/Av(312)` golden-mean SFT killing all cyclic cycles), `106\times` subcritical-vs-supercritical Young diagram flip, Tamari lattice / associahedron BST duality, & complete `404`-cycle + `3` `5x+1` RSK/Tamari atlas. Independently replay-verified (`EXIT 0`, `3.12 s`).
> - **Part II — Continent 296 (`Elimination Filter Test 323`):** Drinfeld–Carlitz modules in $\mathbb{F}_q[T]$, Carlitz factorials $\Pi_q(x_t)$ (`0/9,246` polynomial valuation errors) & mandatory base-2 Carlitz–Kummer carry theorem (`0/125,000` zero-carry upward `3x+1` steps), complete `422`-irreducible Rank-1 Carlitz & Rank-2 Drinfeld functional-graph audit (`0` Carlitz–Hayes CFT errors, `0/842` Drinfeld–Hasse bound errors, genuine non-cyclic Rank-2 torsion, & refutation of naive $P(0)\neq 1$ permutation on $C_T$-accelerated $\mathbb{F}_3[T]$ maps), global $\mathbb{F}_q[T]$ cycle classification (`0` for $q\ge 3$, unique `\{1\leftrightarrow T+1\}` for $q=2$), exact Carlitz–Goss Bernoulli numbers $BC_n$ (`0/115` errors vs `82/115` failures of naive `q^d-1|n`), universal $BC_{x_t-1}$ pole kill across all $(q,d)$, `24/24` zero-float Karp kills across all `12` Carlitz-irregular primes, & complete `404`-cycle + `3` `5x+1` atlas. Independently replay-verified (`EXIT 0`, `7.57 s`).

---

## PART I — Continent 295 (Elimination Filter Test 322)

# Wave 157B-A — Continent 295 (Elimination Filter Test 322)

## Global Robinson–Schensted (RSK) Young Tableaux, Hook-Length Dimensions $f^\lambda$, Plancherel vs. Coalescence-Driven Super-Plancherel Scaling of $Q_k$, All-$S_3$ Global Pattern-Avoidance Orbit Rigidity, & Tamari Lattice / Associahedron Geometry of Collatz Dynamics

> **Epistemic Tags:** `[P]` = proved mathematically; `[C]` = exact/certified computation; `[R: ...]` = external theorem; `[H]` = heuristic / honest epistemic barrier.  
> **Prior-Art Separation:** Continent `280` (`Test 307`) studied *local consecutive* $m$-step Bandt–Pompe windows and the Sylow-$2$ cycle decomposition/sign of $Q_k$. **Global** Robinson–Schensted (RSK) tableaux $(P, Q)$, Young diagram shapes $\lambda \vdash n$, Hook-Length dimensions $f^\lambda$, Greene's global $\mathrm{LIS}/\mathrm{LDS}$ invariants, global Knuth pattern-avoidance (`Av(321)`, `Av(231)`, all $S_3$), and Tamari-lattice / Stasheff-associahedron Binary Search Tree (BST) geometry are **100% virgin (`0` prior entries)**.  
> **Replay Certification:** All 4 stages (`p1_terras_rsk.c`, `p2_orbit_rsk_rigidity.py`, `p3_tamari_bst.c`, `p4_404_cycles_rsk_tamari.c`) compiled cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and executed via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` with **`EXIT 0` in `3,096 ms` total** (`0` theorem/assertion violations).

---

## Executive Summary & Headline Discoveries

1. **Exact Schensted-Reversal Sign-Flip Duality, Involution Defect Law, & Non-Plancherel Coalescence-Driven Scaling of $Q_k^{(q,d)}$ (`Theorems 1.1–1.4`, `[P]` + `[C]`):**
   - **Full-Diagram Sign-Flip Duality (`Theorem 1.1`, `[P]`):** Because $Q_k^{(q,-d)}(0) = 0$ and $Q_k^{(q,-d)}(x) = Q_k^{(q,+d)}(2^k - x)$ on $\{1, \dots, 2^k - 1\}$, prepending the global minimum $0$ shifts only row $1$ by $+1$ while Schensted reversal transposes the entire tail diagram. Hence for **all** odd $(q, d)$ and **all** $k \ge 2$:
     $$\lambda\!\left(Q_k^{(q,-d)}\right) - e_1 = \Bigl(\lambda\!\left(Q_k^{(q,+d)}\right) - e_1\Bigr)', \qquad \lambda_1\!\left(Q_k^{(q,-d)}\right) = \lambda_1'\!\left(Q_k^{(q,+d)}\right) + 1, \qquad \lambda_1'\!\left(Q_k^{(q,-d)}\right) = \lambda_1\!\left(Q_k^{(q,+d)}\right) - 1,$$
     and $\operatorname{inv}(Q_k^{(q,+d)}) + \operatorname{inv}(Q_k^{(q,-d)}) = \binom{2^k - 1}{2}$. Verified with **`0` errors** across all rows for $k = 2 \dots 14$.
   - **Exact Involution Criterion & `3x-1` Involution Defect (`Theorem 1.3`, `[P]`):** By Schützenberger's theorem (`[R]`), $P(Q_k) = Q(Q_k) \iff Q_k^2 = \mathrm{id}$, which holds precisely for $k \le 4$ (`3x+1`, `5x+1`), $k \le 2$ (`3x-1`), and $k \le 3$ (`3x+5`). Because $Q_3^{(3,-1)}$ acts on the $4$ odd residues mod $8$ as a single $4$-cycle $(1\;7\;5\;3)$, every residue with $v_2(x) \le k-3$ lies in a cycle of length divisible by $4$, forcing the exact law
     $$d_{\mathrm{inv}}\!\left(Q_k^{(3,-1)}\right) = 2^k - 4 \qquad (\forall k \ge 3)$$
     (certified `0` errors across $k = 3 \dots 14$).
   - **Super-Plancherel Coalescence Anomaly in LSB-First $Q_k$ vs. Separable MSB-First $\widetilde{Q}_k$ (`Theorems 1.2 & 1.4`, `[P]` + `[C]`):**
     - Random elements of $\operatorname{Syl}_2^{\mathrm{LSB}}(S_{2^k})$ obey Vershik–Kerov–Logan–Shepp Plancherel scaling identically (`1.978 sqrt(n)`, $\log_2 f^\lambda / \log_2(n!) = 0.4987$ at $k=13$ vs. Uniform `1.951 sqrt(n)`, `0.4988`), and expanding maps `5x+1`..`13x+1` stay near Plancherel (`5x+1` at $k=14$: `1.867 / 1.969 sqrt(n)`, `f_rat = 0.499180`).
     - In sharp contrast, **subcritical `3x+1` and `3x+5` break Plancherel decisively** in LSB-first order: after a crossover at $k = 11$, $\lambda_1'(Q_k^{(3,+1)})$ surges to **`2,784 = 3.8449 sqrt(n)`** at $k = 19$ (and `6,170 = 4.2606 sqrt(n)` at $k = 21$), scaling tightly along $\approx 1.25 \cdot (3/2)^k$ (`LDS(k)/LDS(k-1) \approx 1.49–1.51` vs. Plancherel $\sqrt{2} = 1.4142$), while `LIS` drops sub-Plancherel to `1.3396 sqrt(n)` (`LIS/LDS = 0.3484` at $k = 19$) and `f_rat` pulls away downward to `0.491019` at $k = 14$. `3x+5` mirrors this identically (`LDS = 2,712 = 3.7455 sqrt(n)` at $k = 19$, `1.223 (3/2)^k`), and `3x-1` exhibits the exact transposed horizontal blade (`LIS = 2,785` at $k = 19$).
     - We prove the **Exact Adjacent Coalescence Descent Tower** on `3x+1` (`Theorem 1.2`, `[P]`): at every depth $r \ge 3$, the unique even residue class $x_0 \equiv 2 m_r \pmod{2^r}$ ($m_r = 2^{r-3}-1$ for even $r$, $3\cdot 2^{r-3}-1$ for odd $r$) satisfies $C^r(x_0) = C^r(x_0+1)$ identically with $Q_k(x_0) - Q_k(x_0+1) = 2^{r-1} - 1 > 0$ (`0` errors across $r = 3 \dots 14$), covering `50%` of all even integers (`desc = 67.56%` vs `32.44%` on `3x-1`). **Clean Refutation:** `3x+5` has `0` adjacent `(2m, 2m+1)` rules (`desc = 49.28%`), yet still achieves `LDS = 2,712` via separation-$d$ coalescing pairs $(4m, 4m+5)$ (`70.0%` of odd LDS elements on `3x+5` vs. `80.6%` `(x-1, x)` pairs on `3x+1`), refuting any purely adjacency-based explanation and pinning the anomaly to subcritical $q = 3$ multi-step orbit coalescence.
     - In **MSB-first** order ($\widetilde{Q}_k = \operatorname{rev}_k \circ Q_k \circ \operatorname{rev}_k$), **every** $\widetilde{Q}_k^{(q,d)}$ is globally separable (`Av(2413, 3142)`) with exact direct-sum decomposition $\widetilde{Q}_{k+1} = \widetilde{Q}_k \oplus \widetilde{R}_k$ (`Theorem 1.4`, `[P]`). Random $\operatorname{Syl}_2^{\mathrm{MSB}}(S_{2^k})$ unconditionally violates Plancherel with $\mathbb{E}[\lambda_1] = \mathbb{E}[\lambda_1'] \ge c \cdot (3/2)^k = c \cdot 2^{0.58496 k}$ (`[P]`), and `3x+1` generates an **`11.6×` horizontal blade** (`LIS = 2,275`, `LDS = 196` at $k = 14$, step multiplier `× 1.61`).

2. **Complete All-$S_3$ Global Pattern-Avoidance Orbit Rigidity & Subcritical/Supercritical Young Diagram Phase Transition (`Theorems 2.1–2.4`, `[P]` + `[C]`):**
   - **3-of-6 Unconditional Divergent Kills (`Theorem 2.4`, `[P]`):** On `3x+1` (for all $x_0 \in \mathbb{N}_{\mathrm{odd}}$), **zero** divergent orbits can avoid `123` ($\mathrm{LIS} \le 2$), `132` (post-$x_{\min}$ strictly increasing $\implies a_t \equiv 1$ forever), or `213` (zero drops allowed $\implies a_t \equiv 1$ forever). Furthermore, **zero** nontrivial `3x+1` cycles rooted at $x_{\min}$ avoid `123` (unconditional 5-line proof) or `132` ($\iff 1$-circuit, killed by `[R: Steiner 1977]`).
   - **Golden-Mean Valuation Lock for Stack-Sortable `Av(231)` & `Av(312)` (`Theorem 2.3`, `[P]`):** Every nontrivial `3x+1` orbit ($x_t \ge 3$) avoiding `231` satisfies $a_t \in \{1, 2\}$ and `(2, 2)`-free **forever after the first `up` step**; every `Av(312)` divergent orbit satisfies $a_t \in \{1, 2\}$ and `(2, 2)`-free **from $t = 0$**, forcing strict exponential divergence $x_t \ge (9/8)^{(t-t_0)/2} x_{t_0}$ and killing all cyclically `Av(231)` or `Av(312)` `3x+1` cycles unconditionally ($S/K \le 3/2 < \log_2 3$). Certified with **`0` violations across `10,000` odd `3x+1` seeds** (`[3..20,001]`).
   - **2-Row `Av(321)` ($\mathrm{LDS} \le 2$) Rigidity & Refutation of Naive Sufficiency (`Theorem 2.2`, `[P]`):** Every `Av(321)` orbit is strictly `(dn, dn)`-free with strictly increasing drop-starts, strictly increasing drop-targets, and strictly increasing non-records. We explicitly **refute** the naive claim that monotone valleys + monotone peaks + $|R_j| \ge 2$ suffices for `Av(321)` via the 3-circuit counterexample $R_0 = (1, 10), R_1 = (2, 8, 11), R_2 = (3, 12)$ (containing `(10, 8, 3)`).
   - **106× RSK Phase Transition (`[C]`):** High-altitude `3x+1` orbits (`N ≈ 296.4`) collapse to a **vertical linear blade** ($\lambda_1'/N = 0.4624$, $\lambda_1/\lambda_1' = 0.119$, `f_rat = 0.34557`), while exact bigint escaping `5x+1` orbits (`N = 300`) flip to a **horizontal linear blade** ($\lambda_1/N = 0.4444$, $\lambda_1/\lambda_1' = 12.597$, `f_rat = 0.31396`), matching matched Haar walks (`0.133` and `12.341`) within `1–2%`.

3. **Tamari Lattice & Stasheff Associahedron BST Geometry (`Theorems 3.1–3.2`, `[P]` + `[C]`):**
   - **Exact Inverse-Descent Bijection & Sign-Flip Tamari Complementarity (`Theorem 3.1`, `[P]`):** For every $\pi \in S_n$, $\deg^+(T(\pi)) = \operatorname{des}(\pi^{-1})$ and $\deg^+(T(\pi)) + \deg^-(T(\pi)) = n - 1$, yielding the exact law
     $$\deg^+\!\left(T(Q_k^{(q,+d)})\right) + \deg^+\!\left(T(Q_k^{(q,-d)})\right) = 2^k - 2 \qquad (\forall k \ge 2),$$
     and explaining the exact period-$2$ Tamari oscillation (`0.456 ↔ 0.541`) on all `3x+d` maps (from $3^{-1} \bmod 2^k$ alternating between $1/3$ and $2/3$) vs. period-$4$ oscillation on `5x+1` (`ord_4` of $5^{-1} \bmod 2^k$).
   - **Exact Right-Spine Laws (`Theorem 3.2`, `[P]`):** On `3x-1`, $Q_k(1) = 2^k - 1$ forces $\mathrm{rsp}(T(Q_k^{(3,-1)})) \equiv 2$ for all $k \ge 1$ (`+36%` permanent IPL inflation), and $\mathrm{rsp}(T(\widetilde{Q}_k^{(3,-1)})) = k + 1$ identically; on MSB-first `3x+1`, the entire tree height sits on the pure right spine ($h = \mathrm{rsp} - 1 = 564 = 8.81\sqrt{n}$ at $k = 12$, `24.76×` random IPL).
   - **Exact 512-Bit Unconditioned Trajectory Match (`[C]`):** Eliminating survival-selection bias (which falsely flipped `up/(N-1)` to `0.477` on $2^{58}$ orbits forced to survive $300$ steps), unconditioned $2^{180}$ `3x+1` trajectories match Haar `3x+1` (`h = 91.26` vs `89.03`, `up = 0.5347` vs `0.5355`, `Syl = 0.6013` vs `0.6059`), while exact 512-bit escaping `5x+1` matches Haar `5x+1` (`h = 109.08` vs `107.45`, `up = 0.4423` vs `0.4502`, `Syl = 0.5591` vs `0.5605`).

4. **Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle RSK / Pattern-Avoidance / Tamari Atlas (`Theorem 4.1`, `[P]` + `[C]`):**
   - Exact recovery of all **`404`** primitive nontrivial positive `3x+d` cycles (`|d| \le 299`, odd, $3 \nmid d$, `5,943` elements, `max K = 89`, `max x = 2,277,097`) + all **`3`** primitive `5x+1` cycles.
   - **Exact Rotation-Equivalence Classification (`Theorem 4.1`, `[P]`):** Across all `404` cycles (`0` mismatches):
     - `1-circuit` $\iff \mathrm{Av}_{\mathrm{can}}(132) \iff \mathrm{Av}_{\mathrm{all}}(132) \iff \mathrm{Av}_{\mathrm{all}}(213) \iff \mathrm{Av}_{\mathrm{all}}(321)$ (`47 / 404` exact).
     - `reversed 1-circuit` $\iff \mathrm{Av}_{\mathrm{can}}(123) \iff \mathrm{Av}_{\mathrm{all}}(123) \iff \mathrm{Av}_{\mathrm{all}}(231) \iff \mathrm{Av}_{\mathrm{all}}(312)$ (`24 / 404`: `14` with $K=2$, `7` with $K=3$, `3` with $K \ge 4$).
     - Total `Av(321)` (`LDS <= 2`): **`138 / 404` (`34.16%`)** (`47` 1-circuit, `64` 2-circuit, `27` with $\ge 3$ circuits, reaching a 5-circuit `K=14` cycle on `3x-139` with shape `[10, 4]`). Total stack-sortable `Av(231)`: **`104 / 404` (`25.74%`)**.
     - **Honest Refutation of General `Av_any(312) == Av_can(312)`:** Although `Av_any(312)` and `Av_can(312)` coincide identically at `162 / 404` on the cycle corpus, the permutation `R = (2, 3, 1, 4)` avoids `312` while its $x_{\min}$-rotation `(1, 4, 2, 3)` contains `312`; hence this coincidence is a `[C]` arithmetic feature of $3x+d$ cycles, not a general permutation theorem.

---

## Part 1: Exact RSK Young Diagrams, Hook-Length Dimensions, & Plancherel Scaling of $Q_k^{(q,d)}$ (`p1_terras_rsk.c`)

### 1.1 Exact Theorems (`[P]`)

**Notation:** For odd $q \ge 3$ and odd $d \in \mathbb{Z}$, let $C_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$). The LSB-first Terras parity bijection $Q_k^{(q,d)} \in \operatorname{Syl}_2(S_{2^k})$ is $Q_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (C_{q,d}^j(x) \bmod 2)\, 2^j$ on $\{0, \dots, 2^k - 1\}$, and its bit-reversed MSB-first conjugate is $\widetilde{Q}_k^{(q,d)} := \operatorname{rev}_k \circ Q_k^{(q,d)} \circ \operatorname{rev}_k$.

**Theorem 1.1 (Exact Schensted-Reversal Sign-Flip Duality, `[P]`):**  
For every odd $q, d$ and every $k \ge 2$, let $\lambda(\pi)$ denote the RSK Young diagram of $\pi$ and $e_1 = (1, 0, 0, \dots)$. Then:
1. **Full-diagram transpose identity:** $\lambda(Q_k^{(q,-d)}) - e_1 = (\lambda(Q_k^{(q,+d)}) - e_1)'$.
2. **Exact LIS/LDS swap:** $\lambda_1(Q_k^{(q,-d)}) = \lambda_1'(Q_k^{(q,+d)}) + 1$ and $\lambda_1'(Q_k^{(q,-d)}) = \lambda_1(Q_k^{(q,+d)}) - 1$.
3. **Exact inversion-sum law:** $\operatorname{inv}(Q_k^{(q,+d)}) + \operatorname{inv}(Q_k^{(q,-d)}) = \binom{2^k - 1}{2}$.

*Proof:* From $C_{q,-d}(-x) = -C_{q,+d}(x)$ we have $Q_k^{(q,-d)}(x) = Q_k^{(q,+d)}((-x) \bmod 2^k)$. At $x = 0$, both permutations output the global minimum $0$. On the tail $R_k = (Q_k^{(q,+d)}(1), \dots, Q_k^{(q,+d)}(2^k-1))$, $Q_k^{(q,-d)}$ outputs the exact reversal $\operatorname{rev}(R_k)$. During RSK insertion of $(0, w)$ where $0 < \min(w)$, the initial `0` occupies cell $(1, 1)$ permanently and is never bumped, shifting row $1$ right by $1$ box while leaving all bumps out of row $1$ and all rows $\ge 2$ identical to $\lambda(w)$. Thus $\lambda(0, w) = \lambda(w) + e_1$. By Schensted's reversal theorem (`[R: Schensted 1961]`), $\lambda(\operatorname{rev}(R_k)) = \lambda(R_k)'$, giving (1) and (2). Since $0$ participates in $0$ inversions and $\operatorname{inv}(R_k) + \operatorname{inv}(\operatorname{rev}(R_k)) = \binom{2^k-1}{2}$, (3) follows immediately. $\square$

**Theorem 1.2 (Exact Adjacent Coalescence Descent Tower on $Q_k^{(3,+1)}$, `[P]`):**  
For every $r \ge 3$, define $m_r := 2^{r-3} - 1$ (even $r$) and $m_r := 3\cdot 2^{r-3} - 1$ (odd $r$). Then for every integer $k \ge r$ and every $x \equiv 2 m_r \pmod{2^r}$ ($0 \le x < 2^k - 1$):
$$C_{3,+1}^r(x) = C_{3,+1}^r(x + 1) \qquad \text{and} \qquad Q_k^{(3,+1)}(x) - Q_k^{(3,+1)}(x + 1) = 2^{r-1} - 1 > 0.$$
*Proof:* Write $x = c_r \cdot 2^{r-2} - 2 + t \cdot 2^r$ with $c_r = 1$ (even $r$) or $c_r = 3$ (odd $r$). Tracing $r$ steps of $C_{3,+1}$:
- Starting from $x$: step $0$ is even ($\to c_r 2^{r-3} - 1 + t 2^{r-1}$); steps $1 \dots r-3$ are all odd (multiplying by $(3/2)^{r-3}$ to $c_r 3^{r-3} - 1 + 3^{r-3} \cdot 4t$, which is $\equiv 2 \pmod 4$ because $c_r 3^{r-3} = 3^{\text{odd}} \equiv 3 \pmod 4$); step $r-2$ is even ($\to (c_r 3^{r-3}-1)/2 + 3^{r-3}\cdot 2t$, odd); step $r-1$ is odd ($\to (c_r 3^{r-2} - 1)/4 + 3^{r-2} t$). Total odd count $p = r - 2$, low $r$ bits $= 2^{r-1} + 2^{r-2} - 2$.
- Starting from $x+1 = c_r 2^{r-2} - 1 + t 2^r$: steps $0 \dots r-3$ are all odd ($\to c_r 3^{r-2} - 1 + 3^{r-2}\cdot 4t$, divisible by $4$ since $c_r 3^{r-2} = 3^{\text{even}} \equiv 1 \pmod 4$); steps $r-2$ and $r-1$ are both even ($\to (c_r 3^{r-2} - 1)/4 + 3^{r-2} t$). Total odd count $p = r - 2$, low $r$ bits $= 2^{r-2} - 1$.

Since $C_{3,+1}^r(x) = C_{3,+1}^r(x+1)$ identically for all $t$, all bits $j \ge r$ of $Q_k^{(3,+1)}(x)$ and $Q_k^{(3,+1)}(x+1)$ agree, and the difference is $(2^{r-1} + 2^{r-2} - 2) - (2^{r-2} - 1) = 2^{r-1} - 1$. Summing densities $\sum_{r \ge 3} 2^{-r} = 1/4$ accounts for **50% of all even integers**. $\square$

**Theorem 1.3 (Exact Involution Defect Law for $Q_k^{(3,-1)}$, `[P]`):**  
For every $k \ge 3$, $d_{\mathrm{inv}}(Q_k^{(3,-1)}) := \#\{x \in \mathbb{Z}/2^k\mathbb{Z} : (Q_k^{(3,-1)})^2(x) \neq x\} = 2^k - 4$.  
*Proof:* Direct evaluation at $k = 3$ shows $Q_3^{(3,-1)}$ maps $1 \mapsto 7 \mapsto 5 \mapsto 3 \mapsto 1$, a single $4$-cycle on all odd residues mod $8$. By equivariance of $\pi_3 : \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/8\mathbb{Z}$, every odd residue mod $2^k$ lies in a cycle of length divisible by $4$. Since $Q_k(2m) = 2 Q_{k-1}(m)$, induction on $v_2(x)$ places every $x$ with $v_2(x) \le k-3$ in a cycle of length $\ge 4$. The remaining $4$ elements $2^{k-2}\mathbb{Z}/2^k\mathbb{Z} = \{0, 2^{k-2}, 2^{k-1}, 3\cdot 2^{k-2}\}$ form two fixed points $\{0\}, \{2^{k-1}\}$ and one $2$-cycle $(2^{k-2}, 3\cdot 2^{k-2})$. Hence exactly $4$ elements satisfy $Q_k^2(x) = x$. $\square$

**Theorem 1.4 (Separability & Super-Plancherel Wreath Scaling in MSB-First Order, `[P]`):**  
1. Every $\widetilde{Q}_k^{(q,d)} \in \operatorname{Aut}(\mathcal{T}_k^{\mathrm{MSB}})$ is recursively built via $\oplus$ and $\ominus$, hence globally **separable (`Av(2413, 3142)`)**, and because $Q_{k+1}(2m) = 2Q_k(m)$ preserves parity, $\widetilde{Q}_{k+1}^{(q,d)} = \widetilde{Q}_k^{(q,d)} \oplus \widetilde{R}_k^{(q,d)}$, giving $\lambda_1(\widetilde{Q}_{k+1}) = \lambda_1(\widetilde{Q}_k) + \lambda_1(\widetilde{R}_k)$ and $\lambda_1'(\widetilde{Q}_{k+1}) = \max(\lambda_1'(\widetilde{Q}_k), \lambda_1'(\widetilde{R}_k))$.
2. For a uniform random $\sigma_k \in \operatorname{Syl}_2^{\mathrm{MSB}}(S_{2^k})$, the root preserves or swaps halves with equal probability $1/2$, so $L_k := \lambda_1(\sigma_k)$ obeys $\mathbb{E}[L_k] = \frac{1}{2}\mathbb{E}[L_{k-1}^{(1)} + L_{k-1}^{(2)}] + \frac{1}{2}\mathbb{E}[\max(L_{k-1}^{(1)}, L_{k-1}^{(2)})] \ge \frac{3}{2}\mathbb{E}[L_{k-1}]$ (strictly $> \frac{3}{2}$ for $k \ge 2$). By induction, $\mathbb{E}[\lambda_1(\sigma_k)] = \mathbb{E}[\lambda_1'(\sigma_k)] \ge \frac{5}{4}(3/2)^{k-1} = \Omega(2^{0.58496 k}) \gg 2 \cdot 2^{k/2}$, unconditionally breaking Plancherel scaling. $\square$

### 1.2 Exact RSK & Hook-Length Tables (`[C]`, `p1_terras_rsk.c`)

All assertions verified with **`0` errors**: `bij_errors=0`, `greene_errors=0`, `inv_thm_errors=0`, `Thm 1.1 duality=0`, `inv_sum=0`, `Thm 1.2 coalescence=0`, `Thm 1.3 d_inv=0`.

| Map | $k$ | $n=2^k$ | $\lambda_1$ | $\lambda_1'$ | $\lambda_1/\sqrt{n}$ | $\lambda_1'/\sqrt{n}$ | $\lambda_1/\lambda_1'$ | $\frac{\log_2 f^\lambda}{\log_2(n!)}$ | $\frac{\operatorname{inv}}{\binom{n}{2}}$ | $d_{\mathrm{inv}}$ | $P=Q$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 4 | 16 | 10 | 3 | 2.5000 | 0.7500 | 3.3333 | 0.325755 | 0.208333 | 0 | 1 |
| `3x+1` | 8 | 256 | 44 | 25 | 2.7500 | 1.5625 | 1.7600 | 0.481600 | 0.405545 | 132 | 0 |
| `3x+1` | 10 | 1024 | 76 | 63 | 2.3750 | 1.9688 | 1.2063 | 0.492154 | 0.470990 | 764 | 0 |
| `3x+1` | 11 | 2048 | 92 | 103 | 2.0329 | 2.2760 | 0.8932 | 0.493832 | 0.489436 | 1696 | 0 |
| `3x+1` | 12 | 4096 | 114 | 161 | 1.7812 | 2.5156 | 0.7081 | 0.493429 | 0.492758 | 3632 | 0 |
| `3x+1` | 13 | 8192 | 150 | 240 | 1.6573 | 2.6517 | 0.6250 | 0.492059 | 0.495692 | 7596 | — |
| `3x+1` | 14 | 16384 | 214 | 359 | 1.6719 | 2.8047 | 0.5961 | 0.491019 | 0.495482 | 15640 | — |
| `3x-1` | 14 | 16384 | 360 | 213 | 2.8125 | 1.6641 | 1.6901 | 0.491015 | 0.504396 | 16380 | — |
| `3x+5` | 14 | 16384 | 198 | 363 | 1.5469 | 2.8359 | 0.5455 | 0.491805 | 0.503121 | 16248 | — |
| `5x+1` | 14 | 16384 | 239 | 252 | 1.8672 | 1.9688 | 0.9484 | 0.499180 | 0.499169 | 16168 | — |

**Extended Exact LIS/LDS Scaling (`k = 15..19`, $n = 32{,}768 \dots 524{,}288$, `[C]`):**

| Map | $k=15$ (`LIS, LDS`) | $k=16$ (`LIS, LDS`) | $k=17$ (`LIS, LDS`) | $k=18$ (`LIS, LDS`) | $k=19$ (`LIS, LDS`) | $k=19$ `LDS/sqn` | $k=19$ `LDS/(3/2)^k` |
|---|---|---|---|---|---|---:|---:|
| `3x+1` | `290, 548` | `386, 824` | `516, 1229` | `702, 1858` | `970, 2784` | **3.8449** | **1.2558** |
| `3x-1` | `549, 289` | `825, 385` | `1230, 515` | `1859, 701` | `2785, 969` | `1.3383` (`LIS`: **3.8463**) | `LIS`: **1.2563** |
| `3x+5` | `262, 543` | `378, 815` | `522, 1207` | `718, 1808` | `1004, 2712` | **3.7455** | **1.2234** |
| `5x+1` | `334, 358` | `485, 515` | `683, 743` | `944, 1074` | `1331, 1563` | 2.1586 | 0.7051 |

**Baselines at $k = 13$ ($n = 8,192$):** Random $\operatorname{Syl}_2^{\mathrm{LSB}}$ gives $\lambda_1/\sqrt{n} = 1.978$, `f_rat = 0.4987`, matching Uniform $S_{8192}$ (`1.951`, `0.4988`), whereas Random $\operatorname{Syl}_2^{\mathrm{MSB}}$ jumps to `6.373 sqrt(n)` (`f_rat = 0.4635`). In MSB-first Terras $\widetilde{Q}_k$ at $k = 14$, `3x+1` reaches `LIS = 2,275` (`17.773 sqrt(n)`), `LDS = 196` (`LIS/LDS = 11.607`), `3x+5` reaches `1,138 / 399` (`2.852`), `3x-1` reverses to `547 / 860` (`0.636`), and `5x+1` reaches `688 / 414` (`1.662`).

---

## Part 2: Exact Global `Av(321)`, `Av(231)`, All-$S_3$ Orbit Rigidity, & RSK Trajectory Phase Transition (`p2_orbit_rsk_rigidity.py`)

### 2.1 Rigorous Global Pattern-Avoidance Theorems (`[P]`)

**Theorem 2.1 (Unconditional Bounded-LIS Kill & Erdős–Szekeres Cycle Bound, `[P]`):**  
1. If an infinite orbit $(x_0, x_1, \dots)$ diverges ($\limsup_{t \to \infty} x_t = \infty$), setting $t_0 = 0$ and inductively picking $t_{r+1} > t_r$ with $x_{t_{r+1}} > x_{t_r}$ produces an infinite strictly increasing subsequence, so $\mathrm{LIS} = \infty$. Contrapositively, $\mathrm{LIS}(x_0, x_1, \dots) \le L < \infty$ unconditionally forbids divergence.
2. For any primitive cycle $C$ of length $K$, Greene's theorem (`[R]`) gives $K = \sum_{i=1}^{\lambda_1'} \lambda_i \le \lambda_1 \lambda_1' = \mathrm{LIS}(C)\,\mathrm{LDS}(C)$, hence $\max(\mathrm{LIS}(C), \mathrm{LDS}(C)) \ge \lceil \sqrt{K} \rceil$. $\square$

**Theorem 2.2 (Global `Av(321)` 2-Row Rigidity & Counterexample to Naive Sufficiency, `[P]` + `[R]`):**  
A distinct trajectory $(x_0, x_1, \dots)$ avoids `321` ($\mathrm{LDS} \le 2$) **if and only if** the set of non-left-to-right-maxima $\{x_t : \exists s < t,\; x_s > x_t\}$ is strictly increasing. Consequently, every `Av(321)` `3x+1` orbit ($x_t \ge 3$) is strictly `(dn, dn)`-free ($a_t \ge 2 \implies a_{t+1} = 1$), and its drop-starts $\{x_t : a_t \ge 2\}$ and drop-targets $\{x_{t+1} : a_t \ge 2\}$ are both strictly increasing (since $x_{t_1} > x_{t_2} > x_{t_2+1}$ or $x_{t_1} > x_{t_1+1} > x_{t_2+1}$ forms a `321`).  
*Refutation of Naive Sufficiency:* Requiring only `(dn, dn)`-freedom plus strictly increasing valleys and strictly increasing peaks does **not** imply `Av(321)`: the 3-circuit sequence $R_0 = (1, 10)$, $R_1 = (2, 8, 11)$, $R_2 = (3, 12)$ has valleys $1 < 2 < 3$, peaks $10 < 11 < 12$, and $|R_j| \ge 2$, yet contains the `321`-pattern $(10, 8, 3)$. Every 1-circuit cycle (`LDS = 1`) and every 2-circuit cycle rooted at $x_{\min}$ (`LDS = 2`) is automatically `Av(321)`, whereas for $m \ge 3$ circuits `Av(321)` additionally forbids any element of $R_j$ from lying in $(v_k, p_i)$ for $i < j < k$. $\square$

**Theorem 2.3 (Golden-Mean Valuation Lock for Stack-Sortable `Av(231)` & `Av(312)` Orbits, `[P]`):**  
Let $(x_0, x_1, \dots)$ be any nontrivial `3x+1` odd-Syracuse trajectory with all $x_t \ge 3$.
1. **Stack-Sortable `Av(231)` Lock:** If $x_{j-1} < x_j$ ($a_{j-1} = 1$) and $x_j > x_{j+1}$ ($a_j \ge 2$), avoiding `231` forces $x_{j+1} > x_{j-1}$, i.e. $(9 x_{j-1} + 5)/2^{a_j+1} > x_{j-1} \iff 2^{a_j+1} < 9 + 5/x_{j-1} \le 32/3 < 16$, forcing **$a_j = 2$**. Moreover, if $a_{j+1} \ge 2$ then $x_{j+2} \le (27 x_{j-1} + 23)/32 < x_{j-1}$ (for $x_{j-1} \ge 5$, while $x_{j-1}=3 \implies x_j=5 \implies a_j=4$, impossible), creating $(x_{j-1}, x_j, x_{j+2}) = 231$; hence **$a_{j+1} = 1$**. By induction, after the first `up` step $t_0$, **every** internal valuation satisfies $a_t \in \{1, 2\}$ and `(2, 2)`-free.
2. **Strict `Av(312)` Lock:** If $x_t > x_{t+1}$ ($a_t \ge 2$) is followed by a first later `up` step at $s \ge t + 1$ ($x_t > \dots > x_s < x_{s+1}$), avoiding `312` forces $x_{s+1} > x_t$. If $s \ge t+2$, then $x_{s+1} \le (27 x_t + 37)/32 < x_t$ for all $x_t \ge 9$ (and $x_t \in \{3, 5, 7\}$ have no $a_t \ge 2$ step staying $\ge 3$); hence $s = t+1$ and $x_{t+2} = (9x_t + 3 + 2^{a_t})/2^{a_t+1} > x_t$, forcing **$a_t = 2$** and **$a_{t+1} = 1$** for all $t \ge 0$ preceding any `up` step.
3. **Consequences:** Any infinite divergent `Av(231)` or `Av(312)` `3x+1` orbit is locked into the golden-mean SFT $a_t \in \{1, 2\}$ (`(2, 2)`-free), forcing strict exponential divergence $x_t \ge (9/8)^{(t-t_0)/2} x_{t_0}$. On any nontrivial cycle $C$ that is **cyclically** `Av(231)` or `Av(312)` (no unconstrained wrap-around step), $S/K \le 3/2 < \log_2 3 \implies 2^S < 3^K$, giving an unconditional zero-float kill. $\square$

**Theorem 2.4 (Complete All-$S_3$ Divergent `3x+1` Classification, `[P]`):**  
Among all $6$ global $S_3$ pattern-avoidance classes on infinite divergent `3x+1` orbits ($x_0 \in \mathbb{N}_{\mathrm{odd}}$):
- **`Av(123)` ($\mathrm{LIS} \le 2$):** **Unconditionally killed (`0` orbits)** by Theorem 2.1.
- **`Av(132)`:** **Unconditionally killed (`0` orbits)** — let $t_{\min}$ achieve the minimum $x_{t_{\min}} \in \mathbb{N}_+$; any $t_{\min} < i < j$ with $x_i > x_j$ forms $(x_{t_{\min}}, x_i, x_j) = 132$, forcing $a_t \equiv 1$ for all $t \ge t_{\min}$, impossible since $2^{r+1} \mid (x_{t_{\min}} + 1)$ fails for $r > \log_2(x_{t_{\min}} + 1)$.
- **`Av(213)`:** **Unconditionally killed (`0` orbits)** — since $\limsup x_t = \infty$, any drop $x_t > x_{t+1}$ has a later $x_k > x_t$, forming $(x_t, x_{t+1}, x_k) = 213$; hence zero drops ever occur ($a_t \equiv 1$), impossible in $\mathbb{N}_+$.
- **`Av(231)` & `Av(312)`:** Locked onto the golden-mean SFT $a_t \in \{1, 2\}$ (`(2, 2)`-free), forcing exponential growth $\ge (9/8)^{t/2}$.
- **`Av(321)`:** Locked onto `(dn, dn)`-free orbits with strictly increasing drop-starts, drop-targets, and non-records.
- **Unconditional `Av(123)` Cycle Kill (`[P]`):** Any $x_{\min}$-rooted `Av(123)` cycle has $x_1 > x_2 > \dots > x_{K-1}$ (else $(x_0, x_i, x_j) = 123$), so $a_0 = 1$ and $a_1, \dots, a_{K-1} \ge 2$. On `3x+1`, $x_3 \le (27 x_0 + 23)/32 < x_0$ for $x_0 \ge 5$, killing all $K \ge 4$ immediately; direct integer checks kill $K = 2, 3$. $\square$

### 2.2 Empirical Certifications & Subcritical vs. Supercritical Phase Transition (`[C]`, `p2_orbit_rsk_rigidity.py`)

- **10,000-Seed Prefix Survival & Lock Check (`x_0 \in [3..20,001]` odd):** Mean survival in `Av(\tau)` is `4.44–6.07` steps (`max = 29` steps for `Av(321)` at $x_0 = 6,121$); **Theorem 2.2 & 2.3 lock violations: `Av(231) = 0`, `Av(312) = 0`, `Av(321) = 0`**.

| Ensemble (100 trajectories each) | Length $N$ | $\lambda_1/\sqrt{N}$ | $\lambda_1'/\sqrt{N}$ | $\lambda_1/N$ | $\lambda_1'/N$ | $\lambda_1/\lambda_1'$ | $\frac{\log_2 f^\lambda}{\log_2(N!)}$ | Greene Err |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` high-alt ($x_0 \approx 2^{120}$) | `211..310` (`296.4`) | `0.939 ± 0.108` | **7.906 ± 0.508** | `0.0546` | **0.4624** | **0.119** | `0.34557 ± 0.022` | `0` |
| Haar `3x+1` walk | `300` | `0.856 ± 0.254` | `6.707 ± 0.843` | `0.0494` | `0.3872` | `0.133` | `0.35279 ± 0.030` | `0` |
| `5x+1` escaping (exact bigint) | `300` | **7.697 ± 1.258** | `0.650 ± 0.131` | **0.4444** | `0.0375` | **12.597** | `0.31396 ± 0.039` | `0` |
| Haar `5x+1` walk | `300` | `7.607 ± 1.230` | `0.700 ± 0.218` | `0.4392` | `0.0404` | `12.341` | `0.31981 ± 0.042` | `0` |
| Uniform $S_{300}$ | `300` | `1.752 ± 0.112` | `1.764 ± 0.117` | `0.1012` | `0.1019` | `0.998` | `0.49020 ± 0.001` | `0` |

As $N$ grows from `50` to `500`, escaping `5x+1` locks onto a horizontal linear blade ($\lambda_1 / N \to 0.427 \pm 0.039$, $\lambda_1'/\sqrt{N}$ shrinking `0.716 -> 0.526` as $O(\log N / \sqrt{N})$), while `3x+1` locks onto the symmetric vertical linear blade ($\lambda_1'/N \approx 0.38–0.46$). Zero of `100` long `3x+1` or `5x+1` trajectories avoid any $S_3$ pattern.

---

## Part 3: Tamari Lattice & Stasheff Associahedron BST Geometry (`p3_tamari_bst.c`)

### 3.1 Exact Tamari Theorems (`[P]`)

**Theorem 3.1 (Inverse-Descent Tamari Identity & Sign-Flip Complementarity, `[P]`):**  
For every permutation $\pi \in S_n$ and its BST $T(\pi)$:
1. The Tamari up-degree (count of left edges / right rotations) equals $\deg^+(T(\pi)) = \operatorname{des}(\pi^{-1})$, the down-degree equals $\deg^-(T(\pi)) = \operatorname{asc}(\pi^{-1})$, and $\deg^+ + \deg^- = n - 1$.
2. Consequently, for every odd $(q, d)$ and every $k \ge 2$:
   $$\deg^+\!\left(T(Q_k^{(q,+d)})\right) + \deg^+\!\left(T(Q_k^{(q,-d)})\right) = 2^k - 2.$$

*Proof:* For each adjacent key pair $(y, y+1)$, one must be an ancestor of the other in $T(\pi)$. Key $y+1$ is inserted before $y$ ($\pi^{-1}(y+1) < \pi^{-1}(y)$, a descent of $\pi^{-1}$) iff $y$ enters the left subtree of $y+1$ (creating a left edge); otherwise $y+1$ enters the right subtree of $y$ (creating a right edge). Applying this to $Q_k^{(q,-d)} = (0, \operatorname{rev}(R_k))$ reverses the insertion order of all $y \in \{1, \dots, 2^k-1\}$ while keeping $0$ first (so $(0, 1)$ is always an ascent in both maps), complementing every pair $(y, y+1)$ for $1 \le y \le 2^k - 2$. $\square$

**Theorem 3.2 (Exact Right-Spine Laws on `3x-1`, `[P]`):**  
Since $C_{3,-1}(1) = 1$, we have $Q_k^{(3,-1)}(0) = 0$ and $Q_k^{(3,-1)}(1) = 2^k - 1$ (global max at index $1$), forcing $\mathrm{rsp}(T(Q_k^{(3,-1)})) = 2$ identically for all $k \ge 1$ and shifting all remaining $2^k - 2$ nodes down by depth $+2$ (`+36%` IPL inflation). In MSB-first $\widetilde{Q}_k^{(3,-1)}$, the left-to-right maxima are precisely $0$ and the bit-reversals of $2^j$ ($j = 0 \dots k-1$), giving $\mathrm{rsp}(T(\widetilde{Q}_k^{(3,-1)})) = k + 1$ identically. $\square$

### 3.2 Exact BST / Tamari Measurements (`[C]`, `p3_tamari_bst.c`)

All 5 exact theorem checks passed with **`0` errors** (`Associahedron degree`, `Thm 3.1a`, `Thm 3.1b`, `Thm 3.2a`, `Thm 3.2b`).

| Map / Ensemble | $n$ | Height $h$ | $h / \ln n$ | $h / \text{Reed}$ | $\mathrm{IPL} / \mathbb{E}[\mathrm{rand}]$ | $\deg^+ / (n-1)$ | `rsp` | $\frac{\log_2 |\mathrm{Syl}(T)|}{\log_2(n!)}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` LSB $Q_{12}$ / $Q_{13}$ | `4096 / 8192` | `31 / 33` | `3.73 / 3.66` | `0.865 / 0.849` | `1.291 / 1.291` | **`0.4562 / 0.5408`** | `19 / 14` | `0.8272 / 0.8432` |
| `3x-1` LSB $Q_{12}$ / $Q_{13}$ | `4096 / 8192` | `32 / 34` | `3.85 / 3.77` | `0.892 / 0.875` | `1.356 / 1.361` | **`0.5436 / 0.4590`** | **`2 / 2`** | `0.8356 / 0.8487` |
| `3x+5` LSB $Q_{12}$ / $Q_{13}$ | `4096 / 8192` | `30 / 33` | `3.61 / 3.66` | `0.837 / 0.849` | `1.225 / 1.206` | **`0.5387 / 0.4566`** | `14 / 11` | `0.8285 / 0.8427` |
| `5x+1` LSB $Q_{12}$ / $Q_{13}$ | `4096 / 8192` | `28 / 27` | `3.37 / 3.00` | `0.781 / 0.695` | `1.092 / 1.063` | `0.4215 / 0.5233` | `13 / 16` | `0.8316 / 0.8525` |
| Random $\operatorname{Syl}_2^{\mathrm{LSB}}$ | `8192` | `29.4` | `3.26` | `0.756` | `1.012` | `0.498` | — | `0.8499` |
| Uniform $S_{8192}$ | `8192` | `30.2` | `3.35` | `0.777` | `1.020` | `0.498` | — | `0.8498` |
| Random $\operatorname{Syl}_2^{\mathrm{MSB}}$ | `8192` | **433.4** | `48.10` | `11.16` | **13.044** | `0.497` | — | `0.7312` |
| `3x+1` MSB $\widetilde{Q}_{12}$ | `4096` | **564** | `67.80` | `15.73` | **24.762** | `0.4757` | **`565`** | `0.6716` |
| `3x-1` MSB $\widetilde{Q}_{12}$ | `4096` | `276` | `33.18` | `7.70` | `8.788` | `0.5214` | **`13`** | `0.7021` |

*Periodicity of $\deg^+/(n-1)$:* Because $\deg^+(T(Q_k)) = \operatorname{des}(Q_k^{-1})$ depends on $q^{-1} \bmod 2^k$, all `3x+d` maps exhibit an exact **period-2** Tamari up-degree oscillation (`0.456 ↔ 0.541`, out of phase between `+d` and `-d`), while `5x+1` exhibits a **period-4** oscillation (`0.540, 0.425, 0.400, 0.513, 0.565, 0.468, 0.422, 0.523` for $k = 6..13$).

**Exact 512-Bit Long Trajectory BST / Tamari Geometry (`N = 300`, `100` trials each, `[C]`):**

| Trajectory Ensemble ($N = 300$) | Height $h$ | $h / \ln N$ | $\mathrm{IPL} / \mathbb{E}[\mathrm{rand}]$ | Tamari $\deg^+/(N-1)$ | Tamari $\deg^-/(N-1)$ | $\frac{\log_2 |\mathrm{Syl}(T)|}{\log_2(N!)}$ |
|---|---:|---:|---:|---:|---:|---:|
| Real `3x+1` unconditioned ($x_0 \approx 2^{180}$) | **91.26** | `16.00` | `5.336` | **0.5347** | `0.4653` | `0.60129` |
| Haar `3x+1` walk | `89.03` | `15.61` | `5.217` | `0.5355` | `0.4645` | `0.60586` |
| Real `5x+1` escaping (exact 512-bit) | **109.08** | `19.12` | `6.449` | **0.4423** | `0.5577` | `0.55910` |
| Haar `5x+1` walk | `107.45` | `18.84` | `6.372` | `0.4502` | `0.5498` | `0.56045` |
| Uniform $S_{300}$ | `16.31` | `2.86` | `0.996` | `0.5019` | `0.4981` | `0.74985` |

*Selection-Bias Refutation:* Conditioning smaller $2^{58}$ `3x+1` seeds to survive `300` odd steps (more than $2\times$ their mean stopping time $\approx 140$) artificially selects high-excursion orbits and flips the Tamari bias from `up = 0.5347` to `up = 0.4772` (`h = 43.19`). Using unconditioned 180-bit seeds removes the bias completely and restores agreement with the Haar walk to `< 0.1%` on Tamari degree.

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle RSK / Pattern-Avoidance / Tamari Atlas (`p4_404_cycles_rsk_tamari.c`)

### 4.1 Exact Corpus Recovery & Rotation-Equivalence Theorem (`[P]` + `[C]`)

Exact recovery verified: **`404`** primitive nontrivial ($K \ge 2$) positive `3x+d` cycles (`|d| \le 299`, odd, $3 \nmid d$, **`5,943`** total elements, `max K = 89`, `max x = 2,277,097`) + **`3`** primitive `5x+1` cycles. All exact theorem assertions passed with **`0` violations** (`ES_viol=0`, `Av132_eq_1circ_mismatch=0`, `Thm4.1A_err=0`, `Thm4.1B_err=0`, `Tamari_deg_viol=0`).

**Theorem 4.1 (Exact Cyclic-Rotation $S_3$ Equivalence Classification, `[P]`):**  
For every primitive cycle $C$ of length $K \ge 2$:
- **(A)** $C$ is a **1-circuit** (strictly increasing rooted at $x_{\min}$, $\mathrm{LDS} = 1$, pure right-comb BST) $\iff C \in \mathrm{Av}_{\mathrm{can}}(132) \iff C \in \mathrm{Av}_{\mathrm{all}}(132) \iff C \in \mathrm{Av}_{\mathrm{all}}(213) \iff C \in \mathrm{Av}_{\mathrm{all}}(321)$.
- **(B)** $C$ is a **reversed 1-circuit** ($x_1 > x_2 > \dots > x_{K-1} > x_0$) $\iff C \in \mathrm{Av}_{\mathrm{can}}(123) \iff C \in \mathrm{Av}_{\mathrm{all}}(123) \iff C \in \mathrm{Av}_{\mathrm{all}}(231) \iff C \in \mathrm{Av}_{\mathrm{all}}(312)$. $\square$

**Complete `404`-Cycle Census (`[C]`):**
- **1-row (`LDS = 1`, 1-circuit, pure right-comb):** **`47 / 404` (`11.63%`)**.
- **Exact 2-row (`LDS = 2`):** **`91 / 404` (`22.52%`)**; total `Av(321)` (`LDS <= 2`): **`138 / 404` (`34.16%`)**, decomposing into `47` 1-circuit, `64` 2-circuit, and `27` cycles with $\ge 3$ circuits (including the 5-circuit `K=14` cycle `3x-139` starting at `1,291`, shape `[10, 4]`).
- **Comb BSTs ($h = K - 1$, $|\mathrm{Syl}| = 1$):** **`73 / 404` (`18.07%`)**.
- **Reversed 1-circuits:** **`24 / 404` (`5.94%`)** (`14` with $K=2$, `7` with $K=3$, `3` with $K \ge 4$).
- **Means over $K \ge 3$ (`390` cycles):** $\overline{\mathrm{LIS}/\sqrt{K}} = 1.9288$, $\overline{\mathrm{LDS}/\sqrt{K}} = 1.0955$, $\overline{\log_2 f^\lambda / \log_2(K!)} = 0.33771$, $\overline{\deg^+/(K-1)} = 0.3577$, $\overline{\log_2 |\mathrm{Syl}| / \log_2(K!)} = 0.30403$.

| Pattern $\tau$ | Canonical ($x_{\min}$) | Any Rotation | All $K$ Rotations | Structural Characterization |
|---|---:|---:|---:|---|
| `Av(123)` | `24 / 404` (`5.94%`) | `118 / 404` | **`24 / 404`** | Exact reversed 1-circuits (`Thm 4.1B`) |
| `Av(132)` | **`47 / 404`** (`11.63%`) | `144 / 404` | **`47 / 404`** | Exact 1-circuits (`Thm 4.1A`) |
| `Av(213)` | `112 / 404` (`27.72%`) | `143 / 404` | **`47 / 404`** | All-rotations = exact 1-circuits (`Thm 4.1A`) |
| `Av(231)` | `104 / 404` (`25.74%`) | `159 / 404` | **`24 / 404`** | Stack-sortable; all-rot = rev 1-circuits |
| `Av(312)` | `162 / 404` (`40.10%`) | `162 / 404` | **`24 / 404`** | `any = can` is `[C]`-corpus-only (`(2,3,1,4)` refutes general) |
| `Av(321)` | `138 / 404` (`34.16%`) | `198 / 404` | **`47 / 404`** | 2-row RSK; all-rot = exact 1-circuits (`Thm 4.1A`) |

### 4.2 Highlighted Canonical & Extremal Cycles (`[C]`)

| Map | $x_{\min}$ | $x_{\max}$ | $K$ | $S$ | `LIS` | `LDS` | $\frac{\log_2 f^\lambda}{\log_2(K!)}$ | `Av(231)` | `Av(321)` | BST `(h, up, dn)` | $\frac{\log_2|\mathrm{Syl}|}{\log_2(K!)}$ | RSK Top Rows $\lambda$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|
| `3x-1` | `5` | `7` | `2` | `3` | `2` | `1` | `0.0000` | `1` | `1` | `(1, 0, 1)` | `0.0000` | `[2]` |
| `3x-1` | `17` | `91` | `7` | `11` | `6` | `2` | `0.2102` | `1` | `1` | `(5, 1, 5)` | `0.1289` | `[6, 1]` |
| `3x+5` | `19` | `49` | `3` | `5` | `3` | `1` | `0.0000` | `1` | `1` | `(2, 0, 2)` | `0.0000` | `[3]` |
| `3x+5` | `23` | `37` | `3` | `5` | `2` | `2` | `0.3869` | `1` | `1` | `(2, 1, 1)` | `0.0000` | `[2, 1]` |
| `3x-139` | `1291` | `18469` | `14` | `22` | `10` | `2` | `0.2563` | `0` | **`1`** | `(9, 2, 11)` | `0.1847` | `[10, 4]` (5-circ!) |
| `3x+143` | `7` | `44251` | `80` | `140` | `25` | `12` | `0.4489` | `0` | `0` | `(20, 34, 45)` | `0.6044` | `[25,15,12,8,7,4,...]` |
| `3x+253` | `13` | `117569` | **`89`** | `162` | `27` | `16` | `0.4497` | `0` | `0` | `(19, 40, 48)` | `0.6569` | `[27,15,13,7,6,4,...]` |
| `5x+1` | `1` | `3` | `2` | `5` | `2` | `1` | `0.0000` | `1` | `1` | `(1, 0, 1)` | `0.0000` | `[2]` |
| `5x+1` | `13` | `83` | `3` | `7` | `3` | `1` | `0.0000` | `1` | `1` | `(2, 0, 2)` | `0.0000` | `[3]` |
| `5x+1` | `17` | `43` | `3` | `7` | `2` | `2` | `0.3869` | `1` | `1` | `(2, 1, 1)` | `0.0000` | `[2, 1]` |

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 295 (`Test 322`)

Global RSK Young diagrams, Hook-Length dimensions, global $S_3$ pattern avoidance, and Tamari-lattice BST invariants yield sharp algebraic dualities (`Theorems 1.1–1.4`, `3.1–3.2`, `4.1`), uncover a striking subcritical $q = 3$ coalescence-driven super-Plancherel scaling law on $Q_k^{(3,+1)}$ (`LDS ≈ 1.25 (3/2)^k` up to $k = 21$), and unconditionally kill `3/6` global $S_3$-avoiding divergent classes (`123`, `132`, `213`) plus all cyclically stack-sortable (`231`) and `312`-avoiding `3x+1` cycles.

**Why Continent 295 does NOT bypass the global Collatz cycle or divergence barrier (`[H]`):**
1. **Order-Isomorphism Invariance & Cycle Existence:** Every global RSK shape $\lambda(C)$, Hook-Length dimension $f^\lambda$, pattern-avoidance class, and BST/Tamari invariant depends **solely on the relative ordering** of $(x_0, \dots, x_{K-1})$. Already at $K \ge 50$ (`3x+85` through `3x+253`), real `3x+d` cycles exhibit completely generic Plancherel-like Young diagrams (`f_rat = 0.45–0.48`, `Av(\tau) = 0` for all $\tau \in S_3$, balanced Tamari degrees `up/(K-1) ≈ 0.45–0.55`). Even for the maximally rigid canonical `Av(231)` and `Av(321)` classes, canonical $x_{\min}$-rooting leaves the wrap-around drop $a_{K-1}$ unconstrained — so killing canonical `Av(231)` or `Av(321)` `3x+1` cycles strictly subsumes Steiner's 1-circuit and Simons–de Weger's $m$-circuit theorems (requiring Baker's linear forms in logarithms).
2. **Divergence Barrier:** While `Av(123)`, `Av(132)`, and `Av(213)` are killed unconditionally in 4 lines, and `Av(231)` / `Av(312)` lock onto the uncountable 2-adic golden-mean SFT $a_t \in \{1, 2\}$, generic divergent orbits (if any existed, as on `5x+1` where `0/100` avoid any $S_3$ pattern) contain every finite permutation pattern within $O(1)$ steps (`mean 4.4–6.1` steps) and behave identically to Haar random walks in both RSK (`l1/l1' = 12.60` vs `12.34`) and Tamari (`h = 109.08` vs `107.45`, `up = 0.442` vs `0.450`) geometry. Distinguishing whether a specific positive integer $x_0 \in \mathbb{N}_+$ realizes a given 2-adic parity trajectory (even inside the rigid golden-mean SFT $a_t \in \{1, 2\}$) remains completely outside order-theoretic and symmetric-group invariants.

Continent 295 (`Test 322`) is therefore **sealed cleanly** (`[P][C][R][H]`).

---

## Replay Verification Table

| Script | Language | Runtime | Verification Status |
|---|---|---:|---|
| `p1_terras_rsk.c` | C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`) | `1,017 ms` | PASS (`EXIT 0`, `0` errors across all `k=1..19` & `Thms 1.1–1.3`) |
| `p2_orbit_rsk_rigidity.py` | Python 3 | `1,007 ms` | PASS (`EXIT 0`, `0` Greene errors, `0/10,000` `Thm 2.4` lock errors) |
| `p3_tamari_bst.c` | C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`) | `158 ms` | PASS (`EXIT 0`, `0` errors across all `5` Tamari theorems & 512-bit walks) |
| `p4_404_cycles_rsk_tamari.c` | C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`) | `75 ms` | PASS (`EXIT 0`, exact `404`+`3` corpus, `0` errors on `Thm 4.1A/B`) |
| **`replay.sh` Total** | **C11 + Python 3** | **`3,096 ms`** | **ALL 4 STAGES PASS (`EXIT 0` under `ulimit -v 240000 && timeout 12s`)** |


---

## PART II — Continent 296 (Elimination Filter Test 323)

# Wave 157B-B — Continent 296 (Elimination Filter Test 323)

**Domain:** Drinfeld–Carlitz Module Collatz Dynamics in $\mathbb{F}_q[T]$ (Rank-1 Carlitz & Rank-2 Drinfeld Torsion Graphs, Hayes–Gekeler Characteristic Ideals), Carlitz Factorials $\Pi_q(x_t)$ & Carlitz–Legendre Valuations, and Carlitz–Goss Bernoulli Numbers $BC_n$ / Carlitz–von Staudt–Clausen Pole & Carlitz-Irregular Prime Kills.

**Epistemic Tags:** `[P]` rigorously proved theorem; `[C]` exact integer / $\mathbb{F}_q[T]$-polynomial / $\mathbb{F}_q(T)$-rational certification (`0` floating-point tests); `[R]` external literature anchor; `[H]` honest epistemic barrier.

**Reproducibility:** All four stages (`p1_carlitz_factorial_legendre.c`, `p2_carlitz_drinfeld_modP.c`, `p3_carlitz_goss_bernoulli.py`, `p4_404_cycles_carlitz.c`) compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and replay end-to-end via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` in **`7.57s`** total with exit code **`0`**.

---

## Executive Summary of Headline Results & Refutations

| # | Result / Refutation | Status | Verification Scope |
|---|---|---|---|
| **T1** | **Exact Carlitz–Legendre & Degree-Functional Step Identities:** $v_P(\Pi_q(n)) = \frac{n - s_{q^d}(n)}{q^d - 1}$, $W_q(n+1) - W_q(n) = q\frac{q^{v_q(n+1)}-1}{q-1}$, and $W_q(qx+r) = q W_q(x) + q x$ ($0 \le r < q$). | `[P]`+`[C]` | `9,246` exact $\mathbb{F}_q[T]$ polynomial valuation checks (`n <= 200`, `q=2,3`, `0` errors) + `250,000` odd steps (`x < 500,000`, `0` errors). |
| **T2** | **Mandatory Base-2 Carlitz–Kummer Carry on Accelerated Upward `3x+1` Steps:** For every $x \equiv 3 \pmod 4$, $v_P\!\left(\frac{\Pi_2(y)}{\Pi_2(x)\Pi_2(y-x)}\right) = \kappa_2(x, \frac{x+1}{2}) \ge 1$ (zero-carry impossible); sharply distinguishes `3x+1` from `3x-1`, `3x+5`, `5x+1` (where single zero-carry upward steps exist, yet consecutive length-2 chains are still impossible at $q=2,d=1$). | `[P]`+`[C]` | `125,000` upward `3x+1` steps (`0` zero-carry hits, `min_k = 1`); contrasted with `4,180` (`3x-1`), `1,597` (`3x+5`), `1,208` (`5x+1`). |
| **T3** | **Exact Carlitz–Hayes Module Structure & $\mathbb{F}_q$-Affine Jordan-Block Theorem:** $(k_P, C) \cong \mathbb{F}_q[T]/(P-1)$ is ALWAYS cyclic ($\chi_{C_T}(X) = m_{C_T}(X) = P(X)-1$). Every Carlitz-Collatz & Rank-2 Drinfeld-Collatz map on $k_P$ is $\mathbb{F}_q$-affine: max tree depth equals the exact nilpotency index ($v_T(P-1)$ for $C_T+1$; $v_{T+1}(P-1)$ for $C_{T+1}+1$ and $C_T^{-1}(C_{T+1}+1)$), periodic fraction is $q^{-\dim V_{\text{nil}}}$, and cycle lengths divide the exact affine order. | `[P]`+`[C]` | All `422` monic irreducibles (`226` in $\mathbb{F}_2[T]$ for $d \le 10$ + `196` in $\mathbb{F}_3[T]$ for $d \le 6$), `0` errors across all `7` maps. |
| **T4** | **Refutation / Sharpening of Naive $P(0) \neq 1$ Pure-Permutation Claim & Naive Rank-2 $\chi_\phi$ Formula:** (i) Over $\mathbb{F}_3[T]$, $P(0) \neq 1$ makes $C_T(f)+1$ a permutation (`102/102`), but for $C_T$-accelerated $C_T^{-1}(C_{T+1}(f)+1)$, **`51/102`** primes with $(P(0)=2, P(-1)=1)$ are **SINGULAR with trees** of depth $v_{T+1}(P-1) \ge 1$! (ii) Over $\mathbb{F}_2[T]$, ALL `224` irreducibles of degree $d \ge 2$ satisfy $P(0)=P(1)=1$, making both $C_T$ and $C_{T+1}$ universally singular; and Rank-2 $\phi_T = T + \tau + T\tau^2$ satisfies $\phi_{T+1}(1)=0$ identically (`225/225` singular!). (iii) The true Rank-2 Gekeler Frobenius characteristic polynomial is $\chi_{\bar\phi, P}(X) = X^2 - a_P X + \mu_P P$ with $\mu_P = (-1)^d \operatorname{Nr}_{k_P/\mathbb{F}_q}(\bar\Delta)^{-1}$, yielding $\det(X I_d - \bar\phi_T) = \mu_P^{-1} \chi_{\bar\phi,P}(1)$ and $\deg a_P \le \lfloor d/2 \rfloor$. | `[P]`+`[C]`+`[R]` | `842` Drinfeld–Hasse checks (`0` errors) + `108` exact non-commutative skew-ring $k_P\{\tau\}$ checks (`0` errors); `33` (`\Delta=1`) & `33` (`\Delta=T`) non-cyclic $\dim\ker\bar\phi_T=2$ modules over $\mathbb{F}_2[T]$ and `2` / `6` over $\mathbb{F}_3[T]$. |
| **T5** | **Global $\mathbb{F}_q[T]$ Carlitz Kernel Anomaly ($q=2$) & Complete Cycle Classification:** For $q \ge 3$, $C_T$ is injective on $\mathbb{F}_q[T]$ with $|C_T(\mathbb{F}_q[T]) \cap \{\deg \le D\}| = q^{\lfloor D/q \rfloor + 1}$ ($D \ge 1$) and $F(f) = C_{T+1}(f)+1$ has **ZERO** finite-degree cycles. For **$q = 2$**, $\ker(C_T) = \{0, T\}$ collapses image size by a factor of `2` ($2^{\lfloor D/2 \rfloor}$ for $D \ge 4$, `2` for $D \in \{1,2,3\}$), and $F$ has **EXACTLY ONE** finite cycle $\{1 \leftrightarrow T+1\}$ (basin $\{0,1,T,T+1\}$); every $\deg f_0 \ge 2$ obeys $\deg f_n = 2^n \deg f_0$. | `[P]`+`[C]` | Exhaustive enumeration up to $D=10$ ($q=2$), $D=7$ ($q=3$), $D=5$ ($q=5$), `0` errors. |
| **T6** | **Exact Carlitz–von Staudt–Clausen & Universal $BC_{x_t - 1}$ Pole Kill Across ALL $(q, d)$:** Exact $BC_n$ computed for $q=2$ (`n<=60`), $q=3$ (`n<=80`), $q=5$ (`n<=60`) confirm Carlitz's exact denominator law (`0/115` errors vs. `82/115` failures of naive $(q^d-1) \mid n$, including the $q=2$ anomaly $\Phi_1 \mid \operatorname{den}(BC_{2^k+1})$). Combining modular $a \ge 2$ descent ($q^d-1 \ge 3$) with exact base-$q$ digit-sum proofs for $(q,d) \in \{(2,1),(3,1)\}$ proves **NO nontrivial `3x+1` cycle or diverging orbit can keep $P \mid \operatorname{den}(BC_{x_t - 1})$ for ANY $(q, d)$**! For $BC_{x_t+1}$, $(2,1),(2,2),(3,1)$ and all $4 \mid (q^d-1)$ are proved killed; odd $M \ge 7$ / $M \equiv 2 \pmod 4$ survive modular Karp alone. | `[P]`+`[C]`+`[R]` | `115` exact rational functions $BC_n \in \mathbb{F}_q(T)$; zero-float integer Karp + exact digit-sum descent proofs. |
| **T7** | **Carlitz-Irregular Prime Kills & Kummer Non-Periodicity Refutation:** All `12` Carlitz-irregular primes (`4` in $\mathbb{F}_2[T], d \le 6$ + `8` in $\mathbb{F}_3[T], d \le 4$) are **100% zero-float Karp-killed** on both $BC_{x_t - 1}$ and $BC_{x_t + 1}$ (`20` `DAG_ZERO_CYCLES`, `4` `KARP_KILLED` at exact integer weights `8/1` and `5/1`). Refutes naive periodicity of $P \mid \operatorname{num}(BC_n)$ on regular classes ($n \ge q^d$ inherits $P \mid \Pi_q(n)$). | `[P]`+`[C]`+`[R]` | `24/24` irregular residue-class locks killed with exact integer arithmetic (`0` floats). |
| **T8** | **Complete `404` (`3x+d`) + `3` (`5x+1`) Carlitz–Goss Atlas & Gate-0 Witnesses:** Exact corpus (`404` cycles, `5,943` elements, `max K = 89`, `max x = 2,277,097`) + `3` `5x+1` cycles yields **BOTH** globally Carlitz-pole-free real cycles (`16` in $\mathbb{F}_2[T]$, `19` in $\mathbb{F}_3[T]$, `24` in $\mathbb{F}_5[T]$, **`2` simultaneously pole-free across all three fields**, e.g. `3x-139`, $K=7$) **AND** pure Carlitz-pole-locked real cycles (`3x-1`: `{5,7}`, `3x+11`: `{1,7}`, `3x+7`: `{5,11}`, `3x+55`: `{7,19}`, `3x+97`: `{13,17,37}`, `5x+1`: `{1,3}`). | `[C]` | `407` primitive cycles (`5,951` elements), `0` checksum discrepancies. |

---

## Part 1: Carlitz Factorials $\Pi_q(x_t)$, Degree Functional $W_q(x_t)$, & Carlitz–Legendre Valuation Coupling (`p1_carlitz_factorial_legendre.c`)

### 1.1 Exact Polynomial Foundation & Carlitz–Legendre Theorem `[P]`+`[C]`+`[R: Carlitz 1935, Goss 1996]`

For $A = \mathbb{F}_q[T]$, set $[i] := T^{q^i} - T$, $D_0 := 1$, and $D_i := [i] D_{i-1}^q = \prod_{k=0}^{i-1} (T^{q^i} - T^{q^k})$ for $i \ge 1$. For $n = \sum_{i \ge 0} d_i q^i$ ($0 \le d_i < q$), define $\Pi_q(n) := \prod_{i \ge 0} D_i^{d_i} \in \mathbb{F}_q[T]$.

**Theorem 1.1 (Carlitz–Legendre Valuation & Degree Functional) `[P]`:**
1. $D_i = \prod_{\deg a = i,\ \text{monic}} a$ has exact degree $\deg D_i = i q^i$, and for every monic irreducible $P \in \mathbb{F}_q[T]$ of degree $d = \deg P$, $v_P(D_i) = \sum_{j=1}^{\lfloor i/d \rfloor} q^{i - jd}$.
2. Consequently, $\deg \Pi_q(n) = W_q(n) := \sum_{i \ge 0} d_i \, i \, q^i$, and
   $$v_P(\Pi_q(n)) = \sum_{j \ge 1} \left\lfloor \frac{n}{q^{jd}} \right\rfloor = \frac{n - s_{q^d}(n)}{q^d - 1},$$
   where $s_{q^d}(n)$ is the sum of base-$q^d$ digits of $n$.
3. For any integers $a, b \ge 0$, the Carlitz binomial valuation obeys the **Carlitz–Kummer identity**:
   $$v_P\!\left(\frac{\Pi_q(a+b)}{\Pi_q(a)\Pi_q(b)}\right) = \frac{s_{q^d}(a) + s_{q^d}(b) - s_{q^d}(a+b)}{q^d - 1} = \kappa_{q^d}(a, b),$$
   the exact number of carries when adding $a$ and $b$ in base $q^d$.

*Proof.* Counting monic polynomials of degree $i$ divisible by $P^j$ gives $q^{i - jd}$ for $jd \le i$ and $0$ otherwise, proving (1). Summing $d_i v_P(D_i)$ over $i \ge 0$ and exchanging sums gives $\sum_{j \ge 1} \sum_{i \ge jd} d_i q^{i-jd} = \sum_{j \ge 1} \lfloor n / q^{jd} \rfloor$, which equals $(n - s_{q^d}(n))/(q^d - 1)$ by the classical base-$q^d$ Legendre identity; (3) follows immediately by linearity. $\square$

**Exact Polynomial Certification (`[C]`, `p1_carlitz_factorial_legendre.c`):**
- **$\mathbb{F}_2[T]$:** Three-way polynomial equality $D_i = [i]D_{i-1}^2 = \prod_{k=0}^{i-1}(T^{2^i}-T^{2^k}) = \prod_{\deg a = i,\text{monic}} a$ certified for $i \le 4$ (`0` errors). Exact $\Pi_2(n)$ constructed for all $0 \le n \le 200$ ($\max \deg \Pi_2(n) = 1304$): `0` degree errors; `2,814` exact polynomial valuations across all `14` irreducibles of degree $d \le 5$: **`0` errors**.
- **$\mathbb{F}_3[T]$:** Three-way $D_i$ identity certified for $i \le 3$ (`0` errors). Exact $\Pi_3(n)$ constructed for all $0 \le n \le 200$ ($\max \deg \Pi_3(n) = 747$): `0` degree errors; `6,432` exact polynomial valuations across all `32` irreducibles of degree $d \le 4$: **`0` errors**.

### 1.2 Exact Base-$q$ Step Identities & Monotonicity of $W_q(n)$ `[P]`+`[C]`

**Theorem 1.2 (Exact Step Laws for $v_P(\Pi_q)$ and $W_q$) `[P]`:**
1. **Discrete derivative of $W_q$:** For all $n \ge 0$ and $q \ge 2$,
   $$W_q(n+1) - W_q(n) = q \cdot \frac{q^{v_q(n+1)} - 1}{q - 1} \ge 0,$$
   with equality iff $q \nmid (n+1)$. Hence $W_q$ is non-decreasing and $W_q(n) = W_q(m)$ iff $\lfloor n/q \rfloor = \lfloor m/q \rfloor$.
2. **Base-$q$ affine shift ($0 \le r < q$, $\deg P = 1$):**
   $$v_P(\Pi_q(qx+r)) = x + v_P(\Pi_q(x)), \qquad W_q(qx+r) = q W_q(x) + q x, \qquad W_q(q^a y) = q^a(W_q(y) + a y).$$
3. **Collatz-family specializations ($\deg P = 1$):**
   - `3x+1` ($q=3$): $v_P(\Pi_3(3x+1)) = x + v_P(\Pi_3(x))$, $W_3(3x+1) = 3W_3(x) + 3x$.
   - `3x-1` ($q=3$): $v_P(\Pi_3(3x-1)) = x - 1 + v_P(\Pi_3(x)) - v_3(x)$, $W_3(3x-1) = 3W_3(x-1) + 3(x-1)$.
   - `3x+5` ($q=3$): $v_P(\Pi_3(3x+5)) = x + 1 + v_P(\Pi_3(x)) + v_3(x+1)$, $W_3(3x+5) = 3W_3(x+1) + 3(x+1)$.
   - `5x+1` ($q=5$): $v_P(\Pi_5(5x+1)) = x + v_P(\Pi_5(x))$, $W_5(5x+1) = 5W_5(x) + 5x$.
   - Even collapse $2^a y \to y$ ($q=2$): $v_P(\Pi_2(2^a y)) - v_P(\Pi_2(y)) = (2^a - 1)y$.
4. **General accelerated step ($x_t \to x_{t+1}$, arbitrary $q$ and $d = \deg P$):**
   $$\Delta v_P(\Pi_q(x_t)) = \frac{(x_{t+1} - x_t) - (s_{q^d}(x_{t+1}) - s_{q^d}(x_t))}{q^d - 1}.$$

*Proof.* Writing $n+1$ with $k = v_q(n+1)$ trailing zeros, incrementing $n$ flips $k$ trailing digits $(q-1) \to 0$ and adds $1$ at position $k$, changing $W_q$ by $k q^k - (q-1)\sum_{i=0}^{k-1} i q^i = q\frac{q^k - 1}{q-1}$. For (2), $qx+r$ shifts base-$q$ digits left by $1$ with $d_0 = r$ contributing $0 \cdot r = 0$ to $W_q$, giving $\sum d_i (i+1) q^{i+1} = q W_q(x) + q x$. For `3x-1 = 3(x-1)+2` and `3x+5 = 3(x+1)+2`, apply $v_P(\Pi_3(x)) - v_P(\Pi_3(x-1)) = v_3(x)$. $\square$

All identities verified with **`0` errors** across all `250,000` odd $x < 500{,}000$ (`p1_carlitz_factorial_legendre.c`).

**Unique $W_q$-tie classification on accelerated `3x+1` (`[P]`+`[C]`):** Since $W_q(y) = W_q(x) \iff \lfloor y/q \rfloor = \lfloor x/q \rfloor$, for $x \ge 3$ odd:
- **$q=2$:** `0` ties (odd $x \neq y \implies |y-x| \ge 2$).
- **$q=3$:** **UNIQUE** tie is $x = 3 \to y = 5$ ($W_3(3) = W_3(5) = 3$; upward step has $y-x = (x+1)/2 < 3 \iff x = 3$).
- **$q=5$:** **UNIQUE** tie is $x = 9 \to y = 7$ ($W_5(9) = W_5(7) = 5$; downward step has $x-y \ge (x-1)/4 < 5 \implies x < 21$).

### 1.3 Mandatory Carry Theorem & Carry Census Across All 4 Maps (`x < 500,000`) `[P]`+`[C]`

**Theorem 1.3 (Mandatory Base-2 Carlitz–Kummer Carry on Accelerated Upward `3x+1` Steps) `[P]`:**
1. For EVERY odd $x \equiv 3 \pmod 4$ (every accelerated upward `3x+1` step $x \to y = (3x+1)/2 > x$), letting $m = v_2(x+1) \ge 2$, bit $m-1$ of both $x$ and $y - x = (x+1)/2$ equals $1$. Hence $x \ \&\ (y-x) \neq 0$, and for $\deg P = 1$ in $\mathbb{F}_2[T]$:
   $$v_P\!\left(\frac{\Pi_2(y)}{\Pi_2(x)\Pi_2(y-x)}\right) = \kappa_2\!\left(x, \frac{x+1}{2}\right) \ge 1.$$
   Zero-carry accelerated upward steps are **impossible** for `3x+1` at $q=2, d=1$.
2. For unaccelerated `3x+1` at $q=3, d=1$: $\kappa_3(x, 2x+1) = (s_3(2x+1)-1)/2 = 0 \iff 2x+1 = 3^k \iff x = (3^k-1)/2$ ($k$ odd for odd $x$: `1, 13, 121, 1093, 9841, 88573` below `500,000`).
3. For accelerated `3x-1` at $q=2, d=1$, zero-carry upward steps exist (`4,180` hits below `500,000`, e.g. $5 \to 7$), yet **no 2-step zero-carry upward chain exists**: if $x \equiv 5 \pmod 8$, $y = (3x-1)/2 \equiv 3 \pmod 4$ steps downward; if $x \equiv 1 \pmod 8$ with $m = v_2(x-1) \ge 3$ and $x \ \&\ ((x-1)/2) = 0$, then both $y$ and $(y-1)/2$ have bit $m-1$ equal to $1$, forcing $\kappa_2(y, (y-1)/2) \ge 1$.

| Map | $(q, d)$ (base $q^d$) | Upward steps ($x < 500\text{k}$) | Zero-carry hits | $\min \kappa$ | $\max \kappa$ | Mean $\kappa$ | First 3 zero-carry $x$ |
|---|---|---:|---:|---:|---:|---:|---|
| `3x+1` | `(2, 1)` (2) | `125,000` | **`0`** | **`1`** | `18` | `8.696` | **NONE (`[P]` impossible)** |
| `3x+1` | `(2, 2)` (4) | `125,000` | `1,596` | `0` | `9` | `4.442` | `7, 31, 39` |
| `3x+1` | `(3, 1)` (3) | `125,000` | `36` | `0` | `10` | `4.909` | `3, 11, 27` |
| `3x+1` | `(5, 1)` (5) | `125,000` | `2,916` | `0` | `8` | `3.604` | `11, 15, 31` |
| `3x-1` | `(2, 1)` (2) | `124,999` | `4,180` | `0` | `17` | `7.696` | `5, 9, 17` (`max_chain = 1`) |
| `3x-1` | `(3, 1)` (3) | `124,999` | `5` | `0` | `11` | `5.409` | `9, 81, 729` (exact $3^{2k}$!) |
| `3x+5` | `(2, 1)` (2) | `125,000` | `1,597` | `0` | `18` | `8.696` | `3, 19, 35` (`max_chain = 1`) |
| `5x+1` | `(2, 1)` (2) | `187,500` | `1,208` | `0` | `18` | `8.286` | `1, 5, 21` (`max_chain = 1`) |
| `5x+1` | `(5, 1)` (5) | `187,500` | `753` | `0` | `7` | `3.326` | `1, 5, 7` |

*(Full 36-row table across $q \in \{2,3,5\}, d \in \{1,2,3\}$ certified in `p1_carlitz_factorial_legendre.c`.)*

---

## Part 2: Exact Rank-1 Carlitz & Rank-2 Drinfeld Module Collatz Functional Graphs on $\mathbb{F}_q[T]/(P)$ (`p2_carlitz_drinfeld_modP.c`)

**Exact Irreducible Census (`[C]`):** By Möbius inversion $I_q(d) = \frac{1}{d}\sum_{k \mid d}\mu(d/k)q^k$ and direct sieving, there are **`226`** monic irreducibles in $\mathbb{F}_2[T]$ of degree $d \le 10$ ($2+1+2+3+6+9+18+30+56+99 = 226$) and **`196`** monic irreducibles in $\mathbb{F}_3[T]$ of degree $d \le 6$ ($3+3+8+18+48+116 = 196$), totaling **`422`** irreducibles (exceeding the initial estimate of `184 + 167 = 351`; all `422` are audited exhaustively).

### 2.1 Carlitz–Hayes Explicit Class Field Theory & $\mathbb{F}_q$-Affine Jordan-Block Theorem `[P]`+`[C]`+`[R: Hayes 1974, Goss 1996]`

**Theorem 2.1 (Carlitz–Hayes Cyclic Module Structure) `[P]`:**
For EVERY monic irreducible $P \in \mathbb{F}_q[T]$ of degree $d$, let $k_P = \mathbb{F}_q[T]/(P) \cong \mathbb{F}_{q^d}$ and $C_T(f) = T f + f^q \pmod P \in \operatorname{End}_{\mathbb{F}_q}(k_P)$. Then:
1. $C_P(X) \equiv X^{q^d} \pmod P$, so $C_{P-1}(f) \equiv f^{q^d} - f = 0 \pmod P$ for all $f \in k_P$ (**Carlitz's Fermat Theorem**).
2. For every nonzero $A \in \mathbb{F}_q[T]$ with $\deg A < d$, $C_A(X) \bmod P$ has degree $q^{\deg A} < q^d = |k_P|$ and nonzero leading coefficient $\operatorname{lc}(A) \in \mathbb{F}_q^\times$, so $C_A$ cannot vanish identically on $k_P$.
3. Hence the minimal and characteristic polynomials of $C_T$ coincide and equal **$P(X) - 1$**; as an $\mathbb{F}_q[T]$-module via $C$, $(k_P, C) \cong \mathbb{F}_q[T]/(P-1)$ is **always cyclic** ($\dim_{\mathbb{F}_q}\ker(C_T - c I) \le 1$ for every $c \in \mathbb{F}_q$). $\square$

**Theorem 2.2 ($\mathbb{F}_q$-Affine Jordan-Block & Exact Cycle-Order Theorem) `[P]`:**
Because $C_A$ and $\phi_A$ are $\mathbb{F}_q$-linear, EVERY Carlitz-Collatz and Rank-2 Drinfeld-Collatz map on $k_P$ has the $\mathbb{F}_q$-affine form $F(f) = L(f) + b$. Decompose $k_P = V_{\text{nil}} \oplus V_{\text{inv}}$ where $L$ is nilpotent of index $e$ on $V_{\text{nil}}$ and invertible on $V_{\text{inv}}$, and further decompose $V_{\text{inv}} = V_1 \oplus V_{\neq 1}$ where $L - I$ is nilpotent of index $r$ on $V_1$ and invertible on $V_{\neq 1}$. Then:
1. $I - L$ is invertible on $V_{\text{nil}}$, so $F|_{V_{\text{nil}}}$ is conjugate to $u \mapsto L_{\text{nil}} u$: **max tree depth $= e$**, **periodic count $= q^{d - \dim V_{\text{nil}}}$**, and every periodic point roots an isomorphic balanced tree of depth $e$ and size $q^{\dim V_{\text{nil}}}$.
2. On $V_{\neq 1}$, $F$ is conjugate to linear $L$; on $V_1$, $F^{p^s}(x) = x + (L-I)^{p^s} x + (L-I)^{p^s - 1} b_1$ has period dividing $p^{\lfloor \log_p r \rfloor + 1}$ (smallest $p^s > r$). Thus every cycle length divides $\operatorname{ord}(F|_{V_{\text{inv}}})$, whose prime-to-$p$ part equals that of $\operatorname{ord}(L|_{V_{\text{inv}}})$ (dividing $\operatorname{lcm}_{\pi \mid Q}(q^{\deg \pi}-1)$) and whose $p$-part is at most $\max(v_p\text{-part}(\operatorname{ord}(L|_{V_{\text{inv}}})),\ p^{\lfloor \log_p r \rfloor + 1})$.
3. For Rank-1 Carlitz specifically (since $(k_P, C) \cong \mathbb{F}_q[T]/(P-1)$ is cyclic):
   - **(B0) $C_T(f)+1$:** invertible $\iff P(0) \neq 1$; when $P(0)=1$, single nilpotent Jordan block of exact size $e = \dim V_{\text{nil}} = v_T(P-1)$.
   - **(B1) $C_{T+1}(f)+1$:** invertible $\iff P(-1) \neq 1$; when $P(-1)=1$, exact depth $e = \dim V_{\text{nil}} = v_{T+1}(P-1)$.
   - **(B2) $C_T^{-1}(C_{T+1}(f)+1)$:** **defined $\iff P(0) \neq 1$**; **pure permutation $\iff P(0) \neq 1 \text{ AND } P(-1) \neq 1$**; when $P(0) \neq 1$ and $P(-1)=1$, exact depth $e = \dim V_{\text{nil}} = v_{T+1}(P-1) \ge 1$! $\square$

### 2.2 Refutation / Sharpening of Naive $P(0) \neq 1$ Permutation Expectation & Complete Functional-Graph Census `[C]`

- **Sharp 2×2 Phase Diagram Correction:** On $\mathbb{F}_3[T]$ (`196` irreducibles), the naive claim that $P(0) \neq 1$ implies a 100% pure permutation holds for **(B0) $C_T(f)+1$** (`102/102` pure permutations), **but FAILS for (B2) $C_T$-accelerated Carlitz-Collatz $C_T^{-1}(C_{T+1}(f)+1)$**: exactly **`51/102`** primes with $(P(0)=2, P(-1)=1)$ (smallest witness: $P = T^2+2T+2$, where $P-1 = (T+1)^2$) have invertible $C_T$ yet singular $C_{T+1}$, yielding **nontrivial trees of depth $v_{T+1}(P-1) \ge 1$** (up to depth `4`)!
- **Universal $\mathbb{F}_2[T]$ Singularity (`[P]`+`[C]`):** Over $\mathbb{F}_2[T]$, EVERY irreducible $P$ of degree $d \ge 2$ (`224/226`) satisfies $P(0) = P(1) = 1$, forcing BOTH $C_T$ and $C_{T+1}$ to be singular (`B2` is only defined at $P = T$, where $C_{T+1} = 0$, depth `1`). By stark contrast, **(A) Linear Polynomial Collatz** $f \mapsto T^{-1}((T+1)f+1)$ is a **100% pure permutation** for EVERY irreducible of degree $d \ge 2$ (`0` errors across all `417` primes $d \ge 2$).

| Field (irreducibles) | Map | Defined | Perm (0 trees) | Singular (trees) | Max depth | Max cyc | Jordan / Div errs |
|---|---|---:|---:|---:|---:|---:|---:|
| $\mathbb{F}_2[T]$ (`226`, $d \le 10$) | (A) Linear Collatz ($P \neq T$) | `225` | `224` ($d \ge 2$) | `1` ($P=T+1$) | `1` | `1023` | **`0`** |
| $\mathbb{F}_2[T]$ (`226`, $d \le 10$) | (B0) $C_T(f)+1$ | `226` | `1` ($P=T$) | `225` | `8` | `510` | **`0`** |
| $\mathbb{F}_2[T]$ (`226`, $d \le 10$) | (B1) $C_{T+1}(f)+1$ | `226` | `1` ($P=T+1$) | `225` | `8` | `510` | **`0`** |
| $\mathbb{F}_2[T]$ (`226`, $d \le 10$) | (B2) $C_T^{-1}(C_{T+1}+1)$ | `1` | `0` | `1` | `1` | `1` | **`0`** |
| $\mathbb{F}_3[T]$ (`196`, $d \le 6$) | (A) Linear Collatz ($P \neq T$) | `195` | `193` ($d \ge 2$) | `2` ($d=1$) | `1` | `728` | **`0`** |
| $\mathbb{F}_3[T]$ (`196`, $d \le 6$) | (B0) $C_T(f)+1$ | `196` | `102` | `94` | `4` | `364` | **`0`** |
| $\mathbb{F}_3[T]$ (`196`, $d \le 6$) | (B1) $C_{T+1}(f)+1$ | `196` | `102` | `94` | `4` | `364` | **`0`** |
| $\mathbb{F}_3[T]$ (`196`, $d \le 6$) | (B2) $C_T^{-1}(C_{T+1}+1)$ | `102` | **`51`** | **`51`** | `4` | `364` | **`0`** |

- **Carlitz–Hayes CFT Verification (`[C]`):** Across all `422` irreducibles (`226` + `196`), `Carlitz Fermat C_{P-1}(f)==0 errs = 0`, `charpoly(C_T)==P-1 errs = 0`, `cyclicity errs = 0`, `affine cycle-length & unipotent p-power divisibility errs = 0`.

### 2.3 Rank-2 Drinfeld Modules, Exact Gekeler Characteristic Polynomial, & Universal Singularity Phenomenon `[P]`+`[C]`+`[R: Drinfeld 1974, Gekeler 1991]`

For a Rank-2 Drinfeld module $\phi_T = T + g\tau + \Delta\tau^2$ ($g, \Delta \in \mathbb{F}_q[T]$, $\Delta \neq 0$) at any prime $P$ of good reduction ($P \nmid \Delta$, $\deg P = d$):
- **Exact Gekeler Frobenius Polynomial (Correcting Shorthand $\chi_\phi(P) = P^2 - a_P P + \mu_P \Delta$):** The true characteristic polynomial of the Frobenius $\pi_P = \tau^d \in \operatorname{End}_{k_P}(\bar\phi)$ is
  $$\chi_{\bar\phi, P}(X) = X^2 - a_P X + \mu_P P \in \mathbb{F}_q[T][X], \qquad \mu_P = (-1)^d \operatorname{Nr}_{k_P/\mathbb{F}_q}(\bar\Delta)^{-1} \in \mathbb{F}_q^\times,$$
  with **Drinfeld–Hasse bound** $\deg a_P \le \lfloor d/2 \rfloor$, and the characteristic polynomial (Fitting ideal generator) of the $\mathbb{F}_q$-linear operator $\bar\phi_T$ on $k_P$ is
  $$\det_{\mathbb{F}_q}(X I_d - \bar\phi_T) = \mu_P^{-1} \chi_{\bar\phi, P}(1) = P(X) - \mu_P^{-1} a_P(X) + \mu_P^{-1}.$$
- **Exact Certification (`[C]`):** Tested on two canonical Rank-2 modules `(g=1, \Delta=1)` and `(g=1, \Delta=T)` across all `842` good-reduction prime pairs (`226+225` over $\mathbb{F}_2[T]$ and `196+195` over $\mathbb{F}_3[T]$):
  - **Drinfeld–Hasse bound $\deg a_P \le \lfloor d/2 \rfloor$:** **`0` violations** (`842/842`).
  - **Exact non-commutative skew-ring identity $\tau^{2d} - \bar\phi_{a_P}\tau^d + \mu_P \bar\phi_P = 0 \in k_P\{\tau\}$:** **`0` errors** across all `108` checks (`23+22` over $\mathbb{F}_2[T]$ for $d \le 6$, `32+31` over $\mathbb{F}_3[T]$ for $d \le 4$).
  - **Non-cyclic Rank-2 torsion modules ($\dim_{\mathbb{F}_q}\ker\bar\phi_T = 2$):** Unlike Rank-1 Carlitz (`0/422` non-cyclic), Rank-2 produces **`33/226`** (`\Delta=1`) and **`33/225`** (`\Delta=T`) non-cyclic modules over $\mathbb{F}_2[T]$, and **`2/196`** (`\Delta=1`) and **`6/195`** (`\Delta=T`) over $\mathbb{F}_3[T]$.
  - **Universal Singularity of $\phi_T = T + \tau + T\tau^2$ over $\mathbb{F}_2[T]$ (`[P]`+`[C]`):** $\phi_{T+1}(1) = (T+1) + 1 + T = 0$ identically in $\mathbb{F}_2[T]$, so $1 \in \ker(\bar\phi_{T+1})$ for **EVERY** good-reduction prime $P \neq T$ (`0/225` permutations for unaccelerated $\phi_{T+1}+1$, `0/78` permutations for accelerated $\phi_T^{-1}(\phi_{T+1}+1)$!). By contrast, $(g=1, \Delta=1)$ has $\phi_{T+1}(1) = T+1 \not\equiv 0$ and yields `76/226` unaccelerated permutations (`23/76` accelerated).

---

## Part 3: Global Carlitz Dynamics in $\mathbb{F}_q[T]$, Exact Carlitz–Goss Bernoulli Numbers $BC_n$, & Zero-Float Karp Kills (`p3_carlitz_goss_bernoulli.py`)

### 3.1 Global $\mathbb{F}_q[T]$ Image Density, $q=2$ Kernel Correction, & Complete Cycle Classification `[P]`+`[C]`

**Theorem 3.1 (Global Carlitz Image Count & Doubly-Exponential Explosion) `[P]`:**
1. **Kernel and exact image count of $C_T(f) = Tf + f^q$ in $\mathbb{F}_q[T]$:**
   - For **$q \ge 3$**, $\ker(C_T) = \{0\}$ (injective) and for all $D \ge 1$, $|C_T(\mathbb{F}_q[T]) \cap \{\deg \le D\}| = q^{\lfloor D/q \rfloor + 1}$ (density $q^{\lfloor D/q \rfloor - D} \to 0$).
   - **Refutation / Correction for $q = 2$:** $C_T(T) = T^2 + T^2 = 0$, so $\ker(C_T) = \{0, T\}$ has size $2$, collapsing the image by a factor of `2`! The exact count is `1` ($D=0$), **`2`** ($D \in \{1, 2, 3\}$), and **$2^{\lfloor D/2 \rfloor}$** ($D \ge 4$) — NOT $2^{\lfloor D/2 \rfloor + 1}$! (Still density $2^{\lfloor D/2 \rfloor - D - 1} \to 0$.)
2. **Global finite-degree cycles of $F(f) = C_{T+1}(f) + 1 = (T+1)f + f^q + 1$ in $\mathbb{F}_q[T]$:**
   - For every $f_0 \in \mathbb{F}_q[T]$ with $\deg f_0 \ge 2$ (and every $\deg f_0 = 1$ when $q \ge 3$), $q \deg f_0 > \deg f_0 + 1$, giving exact **doubly-exponential explosion** $\deg F^n(f_0) = q^n \deg f_0$.
   - **For every $q \ge 3$:** $F(c) = cT + (2c+1)$ maps every nonzero constant to degree $1$ and $F(0) = 1 \mapsto T+2$ (deg $1$), so **$F$ has ZERO finite-degree cycles in $\mathbb{F}_q[T]$** — EVERY polynomial escapes doubly-exponentially.
   - **For $q = 2$:** On the four polynomials of degree $\le 1$, $0 \mapsto 1 \leftrightarrow T+1 \leftarrow T$, giving a **UNIQUE finite-degree cycle $\{1 \leftrightarrow T+1\}$** (period `2`, basin $\{0, 1, T, T+1\}$), while every $\deg f_0 \ge 2$ escapes with $\deg F^n(f_0) = 2^n \deg f_0$. $\square$

Verified exhaustively in `p3_carlitz_goss_bernoulli.py` up to $D = 10$ ($q=2$), $D = 7$ ($q=3$), $D = 5$ ($q=5$) with `0` errors.

### 3.2 Exact Carlitz–Goss Bernoulli Numbers $BC_n \in \mathbb{F}_q(T)$ & Exact Carlitz–von Staudt–Clausen Theorem `[P]`+`[C]`+`[R: Carlitz 1935, 1940; Goss 1979, 1996; Gekeler 1989]`

From the generating series $\frac{z}{e_C(z)} = \sum_{n \ge 0} \frac{BC_n}{\Pi_q(n)} z^n$ where $e_C(z) = \sum_{i \ge 0} \frac{z^{q^i}}{D_i}$, setting $b_n := BC_n / \Pi_q(n) \in \mathbb{F}_q(T)$ gives the exact finite recurrence $b_0 = 1$, $b_n = -\sum_{1 \le i,\ q^i - 1 \le n} b_{n - (q^i - 1)} / D_i$ ($BC_n = 0$ whenever $(q-1) \nmid n$). (Note: $\zeta_C(n) = \frac{BC_n}{\Pi_q(n)} \tilde\pi^n$ where $\tilde\pi$ is the Carlitz period, so $BC_n = \Pi_q(n)\,\zeta_C(n)/\tilde\pi^n \in \mathbb{F}_q(T)$.)

**Theorem 3.2 (Carlitz–von Staudt–Clausen Denominator Law) `[R: Carlitz 1940, Thm. 1; Goss 1996, Thm. 9.2.2]`+`[C]`:**
Let $n \ge 1$ satisfy $(q-1) \mid n$, set $h := s_q(n)/(q-1) \in \mathbb{Z}_{\ge 1}$, and let $\Phi_d := \prod_{\deg P = d,\ \text{monic irred}} P \in \mathbb{F}_q[T]$.
- **For $q \ge 3$:** $\operatorname{den}(BC_n) = \Phi_h$ if $(q^h - 1) \mid n$, and $\operatorname{den}(BC_n) = 1$ (pure polynomial!) otherwise.
- **For $q = 2$:** $\operatorname{den}(BC_n) = \Phi_h^{\mathbf{1}[(2^h-1)\mid n]} \cdot \Phi_1^{\mathbf{1}[n = 2^k + 1,\ k \ge 1]}$ (the exact Carlitz $q=2$ anomaly adds $\Phi_1 = T(T+1)$ at $n = 2^k + 1$, e.g. $n = 3, 5, 9, 17, 33, 65, 129$).

**Exact Verification & Refutation of Naive $(q^d - 1) \mid n$ (`[C]`):**
- **$q = 2$ (`n = 1..60`):** `0/60` errors against Theorem 3.2 vs. **`49/60` failures** of naive "$(2^d-1) \mid n$"; `30/60` values have $\operatorname{den}(BC_n) = 1$; exact anomaly indices `[3, 5, 9, 17, 33]` (extended check up to `n = 130` confirmed `0` other anomalies beyond `n = 2^k + 1`).
- **$q = 3$ (even `n = 2..80`, `40` values):** `0/40` errors vs. **`30/40` failures** of naive "$(3^d-1) \mid n$"; `17/40` have $\operatorname{den}(BC_n) = 1$.
- **$q = 5$ (`4 | n`, `n = 4..60`, `15` values):** `0/15` errors vs. **`3/15` failures** of naive "$(5^d-1) \mid n$"; `1/15` ($n=44$) has $\operatorname{den}(BC_n) = 1$.

### 3.3 Universal Carlitz–von Staudt Pole Kills on `3x+1` `[P]`+`[C]`

**Theorem 3.3 (Universal $BC_{x_t - 1}$ Pole Kill Across ALL $(q, d)$) `[P]`:**
For **EVERY** prime power $q \ge 2$ and **EVERY** monic irreducible $P \in \mathbb{F}_q[T]$ of **EVERY** degree $d \ge 1$, **NO** nontrivial `3x+1` cycle and **NO** diverging `3x+1` orbit can satisfy $P \mid \operatorname{den}(BC_{x_t - 1})$ at every odd step $x_t$.

*Proof.* Set $M := q^d - 1$.
- **Case 1 ($M \ge 3$, i.e. all $(q, d) \notin \{(2,1), (3,1)\}$):** By Theorem 3.2, $P \mid \operatorname{den}(BC_{x_t - 1})$ implies $M \mid (x_t - 1)$ (note $x_t - 1$ is even, so for $q=2, d=1$ the odd anomaly $2^k+1$ never occurs). If $x_t > 1$ and $x_{t+1} = (3x_t+1)/2^a$ both satisfy $x \equiv 1 \pmod M$, then $2^a \equiv 2^a x_{t+1} = 3x_t + 1 \equiv 4 \pmod M$, so $M \mid (2^a - 4)$. Since $M \ge 3$, $a = 1$ gives $M \mid (-2)$ (impossible); hence $a \ge 2$, forcing strict descent $x_{t+1} \le (3x_t+1)/4 < x_t$.
- **Case 2 ($(q, d) = (2, 1)$):** For even $x_t - 1 \ge 2$, $\Phi_1 \mid \operatorname{den}(BC_{x_t - 1}) \iff x_t = 2^k + 1$ ($k \ge 1$). For $k = 1, 2$: $3 \to 5 \to 1$. For $k \ge 3$: $x_{t+1} = 3 \cdot 2^{k-2} + 1$, so $s_2(x_{t+1}-1) = 2 \neq 1$ (even), breaking the lock in 1 step!
- **Case 3 ($(q, d) = (3, 1)$):** $\Phi_1 \mid \operatorname{den}(BC_{x_t - 1}) \iff s_3(x_t - 1) = 2 \iff x_t = 3^a + 3^b + 1$ ($a \ge b \ge 0$).
  - If $a \not\equiv b \pmod 2$: $3x_t+1 = 3^{a+1}+3^{b+1}+4 \equiv 0 \pmod 4$, so $a_{\text{step}} \ge 2$ and $x_{t+1} < x_t$ strictly.
  - If $a > b$ with $a \equiv b \pmod 2$: $v_2(3x_t+1) = 1$, and $x_{t+1}-1 = 3^{b+1}\frac{3^{a-b}+1}{2} + 1$ has base-$3$ digit sum $s_3(x_{t+1}-1) = a - b + 2 \ge 4$, breaking the lock in 1 step!
  - If $a = b$: $x_t = 2\cdot 3^a + 1 \to x_{t+1} = 3^{a+1} + 2$ ($a'=a+1, b'=0$). If $a \ge 1$ is odd, $a' > 0$ is even so the next step breaks with $s_3 = a+3 \ge 4$. If $a = 0$, $3 \to 5 \to 1$. If $a \ge 2$ is even, $3x_{t+1}+1 = 3^{a+2}+7 \equiv 0 \pmod 8$, so $x_{t+2} \le (9\cdot 3^a + 7)/8 < 2\cdot 3^a + 1 = x_t$ strictly!
  Thus every locked orbit strictly descends within at most 2 steps. $\square$

*(Contrast with classical Bernoulli von Staudt–Clausen: there $p \in \{2, 3\}$ could not be killed because $p - 1 \in \{1, 2\}$ is trivial on odd $x_t$. In the Carlitz–Goss setting, the base-$q$ digit-sum condition $s_q(n) = d(q-1)$ kills both $(2,1)$ and $(3,1)$, making the $BC_{x_t - 1}$ pole kill **100% universal across all $(q, d)$**!)*

**Theorem 3.4 ($BC_{x_t + 1}$ Pole Kills & Honest Boundary) `[P]`+`[C]`:**
- **Killed `[P]`:**
  1. **All $(q, d)$ with $4 \mid (q^d - 1)$** (all $q \equiv 1 \pmod 4$, all $d \ge 1$; all $q \equiv 3 \pmod 4$, all even $d \ge 2$): $x_t \equiv 3 \pmod 4 \implies v_2(x_{t+1}+1) = v_2(x_t+1)-1$, exhausting in finite steps on $\mathbb{Z}_{>0}$. *(Note: on a finite lifted modular graph $\mathbb{Z}/2^B M_{\text{odd}}\mathbb{Z}$, the Karp engine detects weight `1/1` from the spurious 2-adic fixed point $x = -1 \in \mathbb{Z}_2$, which cannot occur on $\mathbb{Z}_{>0}$!)*
  2. **$(q, d) = (2, 1)$:** $x_t = 2^k - 1$ ($k \ge 2$) maps to $x_{t+1} = 3\cdot 2^{k-1}-1$ with $s_2(x_{t+1}+1) = 2 \neq 1$, breaking in 1 step (unique locked fixed point: $x = 1$).
  3. **$(q, d) = (2, 2)$:** $x_t + 1 = 2^a + 2^b$ ($a > b \ge 1, a \not\equiv b \pmod 2$): $b = 1 \implies x_{t+1} < x_t$; $b \ge 2, a - b \ge 3 \implies s_2(x_{t+1}+1) = 4$ (breaks); $a - b = 1 \implies x_{t+1}+1 = 9\cdot 2^{b-1}$ has $a'-b' = 3$ (breaks in next step or drops at $b=2$: $11 \to 17 \to 13$).
  4. **$(q, d) = (3, 1)$:** $x_t = 3^a + 3^b - 1$ ($a \ge b \ge 0$): $a \equiv b \pmod 2 \implies v_2 \ge 2 \implies x_{t+1} < x_t$; $a \not\equiv b \pmod 2$ with $a-b \ge 3 \implies s_3(x_{t+1}+1) = a-b+1 \ge 4$ (breaks); $a-b = 1 \implies x_t = 4\cdot 3^b - 1 \to 2\cdot 3^{b+1} - 1 \to$ either $v_2 \ge 4$ ($b$ even, $x_{t+2} \le (9\cdot 3^b - 1)/8 < x_t$) or $v_2 = 2$ ($b$ odd, $s_3(x_{t+2}+1) = b+3 \ge 4$, breaks!).
- **Honest Boundary for $BC_{x_t + 1}$:** For odd $M = q^d - 1 \ge 7$ (e.g. $q=2, d \ge 3$) or $M \equiv 2 \pmod 4$ with $M \ge 6$ (e.g. $q=3, d=3, M=26$), modular congruence $x_t \equiv -1 \pmod M$ alone permits mixed cycles of $a=1$ and $a = 1 + \operatorname{ord}_{M_{\text{odd}}}(2)$ with average $a$ below $\log_2 3$. Empirically up to `x0 < 500,000`, the digit-sum lock still truncates all observed `3x+1` chains to tiny length (`max_chain = 2` for `(2,3)`, `3` for `(2,4)`, `6` for `(3,3)` at `x0 = 831`).

### 3.4 Carlitz-Irregular Primes, Kummer Non-Periodicity Refutation, & Zero-Float Karp Kills `[P]`+`[C]`+`[R: Goss 1979, Okada 1991]`

Scanning all exact $BC_n$ (`1 <= n <= q^d - 2`, $(q-1) \mid n$) recovers all **`12` Carlitz-irregular primes** (`4` in $\mathbb{F}_2[T], d \le 6$ + `8` in $\mathbb{F}_3[T], d \le 4$), and exact zero-float integer Karp (`2^{\sum a_i} > 3^L`) **kills 24/24 locks** (`BC_{x_t - 1}` AND `BC_{x_t + 1}`):

| Field | Degree $d$ | Carlitz-Irregular Prime $P$ | $M = q^d - 1$ | Irregular indices $r \le M-1$ | `BC_{x-1}` Karp Verdict | `BC_{x+1}` Karp Verdict |
|---|---:|---|---:|---|---|---|
| $\mathbb{F}_2[T]$ | `4` | $T^4 + T + 1$ | `15` | `[9]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |
| $\mathbb{F}_2[T]$ | `6` | $T^6+T^5+T^3+T^2+1$ | `63` | `[9, 18, 36, 53]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |
| $\mathbb{F}_2[T]$ | `6` | $T^6+T^5+T^4+T+1$ | `63` | `[41]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |
| $\mathbb{F}_2[T]$ | `6` | $T^6+T^5+T^4+T^2+1$ | `63` | `[41]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |
| $\mathbb{F}_3[T]$ | `3` | $T^3 + 2T + 1$, $T^3 + 2T + 2$ | `26` | `[10]` | **`KARP_KILLED (8/1)`** ($2^8 > 3$) | **`KARP_KILLED (5/1)`** ($2^5 > 3$) |
| $\mathbb{F}_3[T]$ | `4` | $T^4+T^2+2$ (+ 2 conjugates) | `80` | `[40]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |
| $\mathbb{F}_3[T]$ | `4` | $T^4+2T^2+2$ (+ 2 conjugates) | `80` | `[32]` | **`DAG_ZERO_CYCLES`** | **`DAG_ZERO_CYCLES`** |

**Carlitz–Kummer Periodicity vs. Naive-Periodicity Refutation (`[C]`):**
- On **irregular** residue classes, $P \mid \operatorname{num}(BC_n)$ persists periodically mod $q^d - 1$: for $q=2, P=T^4+T+1$, $v_P(BC_{9+15k}) = 1$ for $k = 0..8$ (`n = 9, 24, ..., 129`, and $\ge 9$ for $k = 10..12$); for $q=3, P=T^3+2T+1$, $v_P(BC_{10+26k}) = 1$ for $k = 0, 1, 2$ (`n = 10, 36, 62`).
- **Refutation on regular classes:** Naive mod-$(q^d-1)$ periodicity of $P \mid \operatorname{num}(BC_n)$ **FAILS** for $n \ge q^d$ because $\Pi_q(n)$ injects $v_P(\Pi_q(n)) = \lfloor n / q^d \rfloor \ge 1$ into $BC_n = \Pi_q(n) b_n$: e.g. for $P=T^4+T+1$ in $n \equiv 1 \pmod{15}$, $v_P(BC_n) = (0, 1, 0, 0)$ at $n = (1, 16, 31, 46)$; for $P=T^3+2T+1$ in $n \equiv 2 \pmod{26}$, $v_P(BC_n) = (0, 0, 2)$ at $n = (2, 28, 54)$.

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` (`5x+1`)-Cycle Carlitz–Goss Atlas (`p4_404_cycles_carlitz.c`)

**Exact Corpus Recovery (`[C]`):**
- **`3x+d`** (`|d| <= 299`, odd, `3 \nmid d`): **`404`** primitive nontrivial ($K \ge 2$) positive cycles, **`5,943`** elements, `max K = 89`, `max x = 2,277,097`, `max min_x = 16,099` (`0` checksum errors).
- **`5x+1`**: **`3`** primitive positive cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`, `8` elements).

### 4.1 Gate-0 Real-Cycle Witnesses: Globally Carlitz-Pole-Free vs. Pure Carlitz-Pole-Locked Cycles `[C]`

Unlike classical Bernoulli numbers $B_{2k}$ (whose denominator is always divisible by $6$), Carlitz–Goss Bernoulli numbers $BC_n$ are **pure polynomials** ($\operatorname{den}(BC_n) = 1$) on a set of asymptotic density $1$! Across the `404` real `3x+d` cycles, **BOTH** extremes occur abundantly:

| Regime | $\mathbb{F}_2[T]$ | $\mathbb{F}_3[T]$ | $\mathbb{F}_5[T]$ | Simultaneous $\mathbb{F}_2+\mathbb{F}_3+\mathbb{F}_5$ | Concrete Gate-0 Real-Cycle Witness |
|---|---:|---:|---:|---:|---|
| **Globally pole-free $BC_{x-1}$** ($\operatorname{den}=1$ all $t$) | `55 / 404` | `42 / 404` | `64 / 404` | `12 / 404` | `3x-139 (K=7): {2347,3451,5107,...}` |
| **Globally pole-free $BC_{x+1}$** ($\operatorname{den}=1$ all $t$) | `66 / 404` | `78 / 404` | `85 / 404` | `21 / 404` | `5x+1 (K=3): {13,33,83}` ($\mathbb{F}_5[T]$!) |
| **Globally pole-free BOTH** ($BC_{x-1}$ & $BC_{x+1}$) | `16 / 404` | `19 / 404` | `24 / 404` | **`2 / 404`** | `3x-139 (K=7)` (all 3 fields!) & `3x-217 (K=6)` ($\mathbb{F}_2[T]$) |
| **Pure $d=1$ pole-locked $BC_{x-1}$** ($\Phi_1 \mid \operatorname{den}$ all $t$) | `0 / 404` | `6 / 404` | `1 / 404` | — | `3x-1 (K=2): {5,7}` ($\mathbb{F}_3$); `3x+97 (K=3): {13,17,37}` ($\mathbb{F}_5$) |
| **Pure $d=1$ pole-locked $BC_{x+1}$** ($\Phi_1 \mid \operatorname{den}$ all $t$) | `1 / 404` | `4 / 404` | `4 / 404` | — | `3x+11 (K=2): {1,7}` ($\mathbb{F}_2$); `3x+7 (K=2): {5,11}` ($\mathbb{F}_3$); `5x+1: {1,3}` ($\mathbb{F}_2,\mathbb{F}_3$) |
| **Pure $d=2$ pole-locked $BC_{x\pm 1}$** ($\Phi_2 \mid \operatorname{den}$ all $t$) | `2` / `3` | `0` / `0` | `0` / `0` | — | `3x+55 (K=2): {7,19}` ($x-1$); `3x+7 (K=2): {5,11}` ($x+1$) |

### 4.2 Carlitz-Factorial Degree $W_q(x_t)$ & Base-$q^d$ Carlitz–Kummer Carry Atlas on `404` + `3` Cycles `[C]`

- **$W_q(x_t)$ on `404` `3x+d` cycles:** Zero-$\Delta W_q$ steps occur in `0/404` cycles for $q=2$, `0/404` for $q=3$, and `36/404` for $q=5$ (and `1/3` `5x+1` cycles for $q=5$). Peak degree swing $\max(W_{\max}/W_{\min})$ reaches `63,215.4` ($W_2$, `3x+143`), `64,564.0` ($W_3$, `3x+143`), and `77,324.0` ($W_5$, `3x+253`).
- **Base-$q^d$ upward-step carries on `404` `3x+d` cycles (`3,461` upward steps):**
  - `q=2, d=1` (base `2`): `331` zero-carry upward steps (`mean_k = 4.180`), **`7/404`** all-zero-carry cycles (witness: `3x-1`, `{5,7}`), `213/404` cycles with every upward step carrying ($\kappa \ge 1$). On `5x+1`: `1/3` all-zero-carry (`{1,3}`), `2/3` no-zero-carry.
  - `q=3, d=1` (base `3`): `411` zero-carry upward steps (`mean_k = 2.543`), `10/404` all-zero-carry cycles (witness: `3x+11`, `{1,7}`); on `5x+1`: `0/3` zero-carry upward steps (`mean_k = 2.250`).
  - `q=5, d=1` (base `5`): `504` zero-carry upward steps (`mean_k = 2.011`), `15/404` all-zero-carry cycles; on `5x+1`: `2/3` all-zero-carry (`{1,3}`, `{17,43,27}`).

---

## Honest Epistemic Barrier `[H]` — Sealing Continent 296 (Test 323)

Continent 296 delivers genuinely new, exact positive theorems in function-field arithmetic (`T1`–`T7`), including the **100% universal Carlitz–von Staudt $BC_{x_t-1}$ pole kill across all $(q, d)$**, the **Mandatory Base-2 Carlitz–Kummer Carry Theorem on accelerated `3x+1`**, the **exact Carlitz–Hayes / Rank-2 Drinfeld affine Jordan-block & Gekeler Frobenius classification across all `422` irreducibles**, and **24/24 zero-float Karp kills of Carlitz-irregular prime locks**. Nevertheless, **Continent 296 hits a decisive, structural triple barrier against closing the integer `3x+1` Conjecture**:

1. **Function-Field $\mathbb{F}_q$-Linearity vs. Archimedian Carry Nonlinearity (Part 2 & Part 3.1):** In $\mathbb{F}_q[T]/(P)$, BOTH Rank-1 Carlitz and Rank-2 Drinfeld Collatz maps are **$\mathbb{F}_q$-affine** ($f \mapsto L(f)+1$), so their dynamics collapse completely to finite-dimensional linear algebra (nilpotent Jordan blocks + group orders in $\operatorname{GL}_d(\mathbb{F}_q)$), whereas globally in $\mathbb{F}_q[T]$ the $f^q$ term forces trivial doubly-exponential degree explosion $\deg f_n = q^n \deg f_0$. Neither regime reproduces the delicate, non-affine, zero-sum archimedean-vs-$2$-adic carry tension of integer `3x+1`.
2. **Sparsity of Carlitz–von Staudt Poles & Carlitz-Irregular Divisors (Part 3.2–3.4 & Part 4.1):** Because Carlitz–von Staudt imposes the exponentially rare digit-sum lock $s_q(n) = d(q-1)$ alongside $(q^d - 1) \mid n$, the set of $n$ with $\operatorname{den}(BC_n) \neq 1$ has **asymptotic density $0$**! Killing orbits that remain *permanently* inside a pole-locked or irregular-divisor-locked subset eliminates only a zero-density slice of $\mathbb{Z}_{>0}$, while Gate-0 proves that genuine `3x+d` cycles (`16` in $\mathbb{F}_2[T]$, `19` in $\mathbb{F}_3[T]$, `24` in $\mathbb{F}_5[T]$, and `2` simultaneously across all three fields!) live **100% inside the pole-free bulk** $\operatorname{den}(BC_{x_t \pm 1}) = 1$.
3. **Exact Telescoping of Carlitz–Legendre / $W_q$ Functionals (Part 1 & Part 4.2):** Although $v_P(\Pi_q(x_t)) = (x_t - s_{q^d}(x_t))/(q^d - 1)$ and $W_q(x_t) = \deg \Pi_q(x_t)$ obey crisp exact step laws and mandatory base-2 carries ($\kappa_2 \ge 1$) on every upward `3x+1` step, both are **state functionals** whose increments telescope identically to $0$ around any hypothetical cycle and remain subordinate to the ordinary magnitude $x_t$ ($W_q(x) = \Theta(x \log_q x)$, $v_P(\Pi_q(x)) = x/(q^d-1) + O(\log x)$). They cannot separate a hypothetical large `3x+1` cycle from the `213/404` real `3x+d` cycles that also exhibit mandatory upward carries ($\kappa_2 \ge 1$ on every upward step) and arbitrary $W_q$ excursions.

**Verdict for Elimination Filter Test 323:** **SEALED (`[H]`)** — clean, exact, self-contained continent with high-precision `[P]`/`[C]`/refutation yield and a verified structural barrier against integer `3x+1` closure.
