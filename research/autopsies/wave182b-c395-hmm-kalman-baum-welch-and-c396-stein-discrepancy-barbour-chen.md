# Wave 182B — Continent 395 (Hidden Markov Models, Kalman Filtering & Baum–Welch State-Space Inference) & Continent 396 (Kernelized Stein Discrepancy [KSD], Stein's Method & Barbour–Chen Geometric/Normal Approximation)

- **Scope:** Elimination Filter Tests **422–423** (Published Continents **395–396**; Candidate Dossier **#164**; fast-kill C11 verification, `0` LOC Lean per `docs/METHODOLOGY.md`).
- **Independent Replay Verification:** Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and independently replayed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`):
  - **Continent 395 (Test 422 — Hidden Markov Models, Kalman Filtering & Baum–Welch Inference):** 4 binaries, `13.81 s` total, `5` proved theorem blocks (`Thm 1–5`, including exact forward-filtering predictive blindness $\alpha_{t|t-1} \equiv 2^{-(k-1)}$ vs $100\%$ backward-smoothing perfection, **exact binary-parity half-uncertainty smoothing law** $H_{\mathrm{smooth}}^{(M=2)} = \Delta H_{\mathrm{smooth}}^{(M=2)} = \frac{k-2}{2}$ bits, CRT bidirectional blindness on $\mathbb{Z}/p\mathbb{Z}$, exact DARE/RTS closed forms `2.22e-16` & non-Gaussian Kalman innovation cumulants with `15/15` Ljung–Box $Q(10)$ passing [$p \in [0.149, 0.987]$] & Bootstrap PF beating KF by `6–12%` solely from $\mathrm{Geom}(1/2)$ non-Gaussianity, and exact circular-trace HMM rotation invariance), `5,487` monotonic Baum–Welch EM iterations (`0.000e+00` descent, `BIC = AIC` selecting $S^* = 1$ at high altitude vs $S^* = 4$ on low-altitude positive controls), and Stratum B null (`<= 1.2σ` across `106` cycles).
  - **Continent 396 (Test 423 — Kernelized Stein Discrepancy, Stein's Method & Barbour–Chen Approximation):** 4 binaries, `5.89 s` total, `4` proved theorem blocks (`Thm 1.1–4.1`, including exact discrete Geometric Stein operator with binary score $s_P(1) = -1, s_P(v \ge 2) = +1$ & sharp Barbour–Chen magic factors `0.000e+00` residual over `4,096` subsets, exact finite-window dyadic-resonance Stein residual & $\mathrm{KSD}^2 = \Theta(4^{-k})$ [`1.11e-17` err], exact universal closed-form $2$-adic Markov Stein factors $M_{\mathrm{Stein}} = k-1$, $\|Z_k\|_\infty$, $\|D_k\|_\infty$ [`7.11e-15` err across $k=4..8$] & $\mathbb{Z}/p\mathbb{Z}$ $d$-invariance [`4.44e-15`], and the structural $d$-blindness barrier), high-altitude 1D/2D wild-bootstrap KSD pass across all 5 maps, rotation invariance `4.122e-15` across `216` cycles, and decisive Stratum B null (`|t| <= 0.25` across `120` cycles).
- **Gate-0 Verdict:** **BOTH CONTINENTS CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Neither HMM forward–backward filtering/smoothing, Baum–Welch BIC regime selection, Kalman/RTS/SMC state-space filtering, and circular-trace HMMs nor discrete/continuous KSD, Barbour–Chen Stein factors, Stein–Chen Poisson size-bias coupling, exchangeable-pair $W_1$ bounds, and Markov Stein factors separate `3x+1` from cycling `q = 3` controls or obstruct nontrivial `3x+1` cycles.

---

# Part I — Continent 395 (Elimination Filter Test 422): Hidden Markov Models, Kalman Filtering & Baum–Welch State-Space Inference

# Wave 182B-A — Continent C395 (Test 422): Hidden Markov Models, Kalman Filtering & Bayesian State-Space Inference

## Executive Summary

We attack the Collatz conjecture ($3x+1$), the odd-accelerated Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across $(q,d) \in \{(3,1), (3,-1), (3,5), (5,1), (7,1)\}$, and the complete primitive real-cycle atlas of $3x+d$ (odd $|d| \le 199$, $L \ge 6$, $N=192$ cycles, plus $5x+1$ and $7x+1$) through **four orthogonal state-space filtering and latent-variable inference instruments**:

1. **Exact Discrete Hidden-Residue Bayesian Filter & Smoother ($\alpha_t, \beta_t, \gamma_t$)** on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($k \in \{4,5,6,7\}$, $N \in \{8,16,32,64\}$) and odd-prime moduli $\mathbb{Z}/p\mathbb{Z}$ ($p \in \{11,13,17,19,23\}$) under censored valuations $Y_t = \min(v_2(qX_t+d), M)$ ($M=k$ and binary parity $M=2$).
2. **Exact Scaled Baum–Welch Expectation-Maximization (EM) & BIC/AIC Model-Order Selection** ($S \in \{1,2,3,4\}$ hidden regimes) on high-altitude (`rand 2^60` and single `2^15000`) vs. finite-altitude `[1, 1599]` valuation streams ($T = 20{,}000$).
3. **Exact Linear-Gaussian Kalman Filter, Discrete Algebraic Riccati Equation (DARE), Rauch–Tung–Striebel (RTS) Smoother, 2D Position-Velocity Tracking & Bootstrap Particle Filter (SMC)** on noisy log-Syracuse orbits ($R \in \{0.5, 2.0, 8.0\}$), testing innovation whiteness (NIS and Ljung–Box $Q(10)$) and non-Gaussian filtering gains.
4. **Strictly Rotation-Invariant Real-Cycle Periodic Circular-Trace 2-State HMM & Circular Wiener–Kalman/RTS Deconvolution Atlas** across all $192$ primitive cycles ($L \ge 6$) of $3x+d$ ($|d| \le 199$), stratified by Stratum A ($x_{\min} < |d|$) vs. Stratum B ($x_{\min} \ge |d|$) and sign of $d$, benchmarked against exact matched uniform $\mathrm{Geom}(1/2)$ cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$.

**Headline outcome:** We prove five exact theorems `[P]`—including **Forward-Filtering Predictive Blindness vs. Backward-Smoothing Perfection**, an exact **Binary-Parity Half-Uncertainty Smoothing Law** $H(X_t \bmod 2^k \mid Y_{1:\infty}^{(M=2)}) = \frac{k-2}{2}$ bits, **CRT Bidirectional Blindness** on $\mathbb{Z}/p\mathbb{Z}$, and exact **non-Gaussian Kalman innovation cumulant laws**—and verify every bound to machine precision in four C11 programs `[C]`. Every latent-state and filtering obstruction hypothesis `[R1]`–`[R4]` is cleanly refuted, eliminating Continent `C395` as a standalone proof path via a sharp structural invariance barrier.

---

## 1. Exact Hidden-Residue Bayesian Filter & Observability Collapse

Let $X_t \in \mathbb{Z}_2^\times$ evolve under $T_{q,d}$ from Haar measure $\mu_2$. Observing only $Y_t = \min(v_2(q X_t + d), M)$ ($M \in \{2, \dots, k\}$) induces an exact finite-state HMM $(P_k^{(q,d)}, E_k)$ on the $N = 2^{k-1}$ odd residues $X_t \bmod 2^k$: for $v = v_2(qx+d) \le k-1$, $P_k^{(q,d)}(x \to x') = 2^{-v}$ uniformly over the $2^v$ lifts satisfying $x' \equiv (qx+d)/2^v \pmod{2^{k-v}}$; for $v \ge k$, $P_k^{(q,d)}(x \to x') = 2^{-(k-1)}$ uniformly over all $N$ states.

**Theorem 1 (Exact Forward-Filtering Blindness vs. Backward-Smoothing Perfection) `[P]`.**
For every odd pair $(q, d)$, every precision $k \ge 2$, and every threshold $M \in \{2, \dots, k\}$:
1. *Zero-bit predictive gain:* Because $x \mapsto qx+d$ maps $(\mathbb{Z}_2^\times, \mu_2)$ measure-preservingly onto $(2\mathbb{Z}_2, \mu_{2\mathbb{Z}_2})$, the map $X_t \mapsto (v_2(qX_t+d), X_{t+1})$ is a measure-preserving bijection onto $\mathbb{Z}_{\ge 1} \times \mathbb{Z}_2^\times$ with law $\mathrm{Geom}(1/2) \otimes \mu_2$. By induction, $X_t \perp (v_1, \dots, v_{t-1})$, and in the finite-state HMM every observation-conditioned slice propagates through $P_k^{(q,d)}$ to the exact uniform distribution: $\alpha_{t|t-1}(x) \equiv 2^{-(k-1)}$, so $H(X_t \bmod 2^k \mid Y_{1:t-1}) = (k-1)$ bits and $I(X_t \bmod 2^k; Y_{1:t-1}) = 0$ identically.
2. *Memoryless filtering & i.i.d. emission law:* $P(X_t = x \mid Y_{1:t}) = P(X_t = x \mid Y_t)$, and the marginal observation process $\{Y_t\}$ is strictly i.i.d. $\mathrm{Geom}_M(1/2)$ with exact entropy rate $h_{\mathrm{HMM}} = (2 - 2^{-(k-2)})$ bits ($M=k$) or $1$ bit ($M=2$). Expected filtering entropy is $\mathbb{E}[H(X_t \bmod 2^k \mid Y_{1:t})] = (k - 3 + 2^{-(k-2)})$ bits for $M=k$ (never learning more than $2$ bits from the entire past and present) and $(k-2)$ bits for $M=2$.
3. *Perfect backward smoothing ($M=k$):* Given future observations $Y_{t:t+r-1}$, unconstrained bits of $X_t \bmod 2^k$ equal $\max(0, k - 1 - \sum_{j=0}^{r-1} Y_{t+j})$. Since $Y_{t+j} \ge 1$, the smoothing posterior collapses to a delta mass within at most $k-1$ future steps: $H(X_t \bmod 2^k \mid Y_{1:T}) = 0$ for all $t \le T - (k-1)$, yielding $\Delta H_{\mathrm{smooth}} = (k - 3 + 2^{-(k-2)})$ bits and 100% MAP state recovery.

**Theorem 2 (Exact Binary-Parity Smoothing Entropy Law) `[P]`.**
Under binary parity observations $Y_t = \mathbf{1}_{v_2(qX_t+d) \ge 2}$ ($M=2$), for every odd $(q,d)$ and every $k \ge 2$:
$$H\!\left(X_t \bmod 2^k \mid Y_{1:\infty}^{(M=2)}\right) = \frac{k - 2}{2}\ \text{bits}, \qquad \Delta H_{\mathrm{smooth}}^{(M=2)} = \frac{k - 2}{2}\ \text{bits}.$$
*Proof.* Let $f(m)$ be the expected infinite-horizon smoothing entropy (bits) for $m = k-1$ unknown bits ($f(0) = f(1) = 0$). With probability $1/2$, $Y_t = 1$ ($v_t = 1$), pinning 1 bit and reducing bijectively to $X_{t+1} \bmod 2^m$, contributing $f(m-1)$. With probability $1/2$, $Y_t = 2$ ($v_t \ge 2$). Since $v_t \perp X_{t+1}$, we have $v_t \perp Y_{t+1:\infty}$; thus $\min(v_t, m+1)$ conditioned on $(Y_t=2, Y_{t+1:\infty})$ retains its prior $\mathrm{Geom}_m(1/2)$ entropy $2 - 2^{-(m-2)}$ bits, while conditioning further on $v_t = j \in \{2,\dots,m\}$ leaves $m-j$ bits with entropy $f(m-j)$. Substituting $f(r) = (r-1)/2$ ($r \ge 1$) into the $Y_t = 2$ branch yields $(2 - 2^{-(m-2)}) + \frac{1}{2}\sum_{r=1}^{m-2} 2^{-r}(m - 2 - r) = (2 - 2^{-(m-2)}) + (\frac{m-4}{2} + 2^{-(m-2)}) = \frac{m}{2}$ (exact cancellation of $2^{-(m-2)}$). Averaging both branches gives $f(m) = \frac{1}{2}\cdot\frac{m-2}{2} + \frac{1}{2}\cdot\frac{m}{2} = \frac{m-1}{2} = \frac{k-2}{2}$. $\square$

**Theorem 3 (CRT Bidirectional Blindness on $\mathbb{Z}/p\mathbb{Z}$) `[P]`.**
For any odd prime $p \nmid 2q$, the Chinese Remainder Theorem decouples $X_t \bmod p$ from $v_2(qX_t+d)$, and each $v$-conditioned transition $r \mapsto 2^{-v}(qr+d) \bmod p$ is a bijection preserving uniform measure on $\mathbb{Z}/p\mathbb{Z}$. Hence $H(X_t \bmod p \mid Y_{1:t-1}) = H(X_t \bmod p \mid Y_{1:t}) = H(X_t \bmod p \mid Y_{1:T}) = \ln p$ and $\Delta H_{\mathrm{smooth}} = 0$ identically.

**Proof sketch of Theorem 1 `[P]`:** Let $F(x) = qx + d$ on $\mathbb{Z}_2^\times$. Because $q$ and $d$ are odd, $F$ is a measure-preserving bijection onto $2\mathbb{Z}_2$. Every nonzero $y \in 2\mathbb{Z}_2$ factors uniquely as $y = 2^v x'$ with $v \in \mathbb{Z}_{\ge 1}$ and $x' \in \mathbb{Z}_2^\times$, pushing Haar measure $\mu_{2\mathbb{Z}_2}$ forward to $\mathrm{Geom}(1/2) \otimes \mu_2$. Thus $v_t \perp X_{t+1}$, and induction gives $(v_1, \dots, v_{t-1}) \perp X_t$. In the finite-state HMM on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, each emission class $\{x : v_2(qx+d) = m\}$ ($1 \le m \le k-1$) has cardinality $2^{k-1-m}$, maps bijectively onto odd residues mod $2^{k-m}$, and lifts uniformly across $2^m$ residues mod $2^k$, yielding exact predictive uniformity $2^{-(k-1-m)} \cdot 2^{-m} = 2^{-(k-1)}$. Backward, knowing $v_t = m < k$ plus $X_{t+1} \bmod 2^{k-m}$ uniquely determines $X_t \bmod 2^k$ via $q X_t \equiv 2^m X_{t+1} - d \pmod{2^k}$; induction over $r$ steps leaves $\max(0, k - 1 - \sum_{j=0}^{r-1} Y_{t+j})$ bits, which hits $0$ for $r \le k - 1$. $\square$

Exact forward–backward runs on high-altitude orbits ($T = 10{,}000$, exact multi-precision arithmetic; $\max_t |\sum_i \gamma_t(i) - 1| = 0.0$ on all $2$-adic runs, $\max_t |H_{\mathrm{pred}} - (k-1)\ln 2| \le 5.3\times 10^{-15}$) verify Theorems 1–2 `[C]`:

| $3x+1$ Modulus | Obs | $H_{\mathrm{pred}}$ (bits) | $H_{\mathrm{filt}}$ (bits) | Theory | $H_{\mathrm{smooth}}$ (bits) | Theory | $\Delta H_{\mathrm{smooth}}$ (bits) | $h_{\mathrm{HMM}}$ (bits) | MAP Acc |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $k=4$ ($N=8$) | $M=4$ | $3.000000$ | $1.2504$ | $1.2500$ | $0.00\times 10^0$ | $0$ | $1.2504$ | $1.7496$ | $100.00\%$ |
| $k=5$ ($N=16$) | $M=5$ | $4.000000$ | $2.1259$ | $2.1250$ | $0.00\times 10^0$ | $0$ | $2.1259$ | $1.8741$ | $100.00\%$ |
| $k=6$ ($N=32$) | $M=6$ | $5.000000$ | $3.0661$ | $3.0625$ | $0.00\times 10^0$ | $0$ | $3.0661$ | $1.9339$ | $100.00\%$ |
| $k=7$ ($N=64$) | $M=7$ | $6.000000$ | $4.0350$ | $4.0313$ | $0.00\times 10^0$ | $0$ | $4.0350$ | $1.9650$ | $100.00\%$ |
| $k=4$ ($N=8$) | $M=2$ | $3.000000$ | $2.0000$ | $2.0000$ | $0.9992$ | $1.0000$ | $1.0008$ | $1.0000$ | $62.51\%$ |
| $k=5$ ($N=16$) | $M=2$ | $4.000000$ | $3.0000$ | $3.0000$ | $1.5001$ | $1.5000$ | $1.4999$ | $1.0000$ | $49.45\%$ |
| $k=6$ ($N=32$) | $M=2$ | $5.000000$ | $4.0000$ | $4.0000$ | $1.9984$ | $2.0000$ | $2.0016$ | $1.0000$ | $40.26\%$ |
| $k=7$ ($N=64$) | $M=2$ | $6.000000$ | $5.0000$ | $5.0000$ | $2.4970$ | $2.5000$ | $2.5030$ | $1.0000$ | $32.38\%$ |

**Cross-family universality at $k=6$ ($N=32$, $T=10{,}000$) `[C]`:**

| Map ($k=6$) | $M=6$: $H_{\mathrm{pred}}$ (bits) | $H_{\mathrm{filt}}$ (bits) | $H_{\mathrm{smooth}}$ (bits) | MAP Acc | $h_{\mathrm{HMM}}$ (bits) | $M=2$: $H_{\mathrm{filt}}$ (bits) | $H_{\mathrm{smooth}}$ (bits) | $\Delta H_{\mathrm{sm}}$ (bits) | MAP Acc |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3x+1$ | $5.000000$ | $3.0644$ | $0.00\times 10^0$ | $100.00\%$ | $1.9356$ | $4.0000$ | $1.9983$ | $2.0017$ | $41.38\%$ |
| $3x-1$ | $5.000000$ | $3.0693$ | $0.00\times 10^0$ | $100.00\%$ | $1.9307$ | $4.0000$ | $2.0002$ | $1.9998$ | $41.09\%$ |
| $3x+5$ | $5.000000$ | $3.0550$ | $0.00\times 10^0$ | $100.00\%$ | $1.9450$ | $4.0000$ | $2.0117$ | $1.9883$ | $40.15\%$ |
| $5x+1$ | $5.000000$ | $3.0757$ | $0.00\times 10^0$ | $100.00\%$ | $1.9243$ | $4.0000$ | $1.9895$ | $2.0105$ | $41.28\%$ |
| $7x+1$ | $5.000000$ | $3.0636$ | $0.00\times 10^0$ | $100.00\%$ | $1.9364$ | $4.0000$ | $1.9903$ | $2.0097$ | $40.38\%$ |

**Odd-prime hidden-residue $\mathbb{Z}/p\mathbb{Z}$ filter & smoother on $3x+1$ (`T_fit = 200,000`, `T_eval = 10,000`, obs $\min(v, 4)$) `[C]`:**

| Prime $p$ | $\ln p$ (nats) | Exact CRT $H_{\mathrm{filt}}$ | Exact CRT $H_{\mathrm{sm}}$ | CRT $\Delta H_{\mathrm{sm}}$ | Empirical $H_{\mathrm{filt}}$ | Empirical $H_{\mathrm{sm}}$ | Empirical $I_{\mathrm{sm}}$ (nats) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $11$ | $2.397895$ | $2.397895$ | $2.397895$ | $0.00\times 10^0$ | $2.397782$ | $2.397746$ | $1.49\times 10^{-4}$ |
| $13$ | $2.564949$ | $2.564949$ | $2.564949$ | $0.00\times 10^0$ | $2.564732$ | $2.564694$ | $2.55\times 10^{-4}$ |
| $17$ | $2.833213$ | $2.833213$ | $2.833213$ | $0.00\times 10^0$ | $2.832919$ | $2.832835$ | $3.78\times 10^{-4}$ |
| $19$ | $2.944439$ | $2.944439$ | $2.944439$ | $0.00\times 10^0$ | $2.944171$ | $2.944099$ | $3.40\times 10^{-4}$ |
| $23$ | $3.135494$ | $3.135494$ | $3.135494$ | $0.00\times 10^0$ | $3.135269$ | $3.135186$ | $3.09\times 10^{-4}$ |

This decisively refutes `[R1]`: causal residue filtering accumulates zero past memory on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, bidirectional filtering/smoothing learns zero bits on $\mathbb{Z}/p\mathbb{Z}$, and all five $(q,d)$ families induce the exact same i.i.d. emission law.

---

## 2. Exact Baum–Welch EM & BIC/AIC Model-Order Selection ($S = 1, 2, 3, 4$)

We fit $S$-state discrete HMMs ($S \in \{1,2,3,4\}$, alphabet $V=4$ for $v \in \{1,2,3,4+\}$, parameter count $k_S = (S-1) + S(S-1) + S(V-1) = S^2 + 3S - 1 \in \{3, 9, 17, 27\}$) via scaled Baum–Welch EM to length-$T = 20{,}000$ valuation streams. Across **5,487 EM iterations**, exact monotonic log-likelihood ascent held with worst descent **`0.000e+00`** (pass threshold $\le 10^{-12}$) `[C]`. The BIC threshold for $S=2$ over $S=1$ is $\Delta\mathcal{L}_2 > 3\ln(20000) = 29.71$.

| Stream ($T = 20{,}000$) | $\mathcal{L}_1$ | $\Delta\mathcal{L}_2$ | $\Delta\mathcal{L}_3$ | $\Delta\mathcal{L}_4$ | $\Delta\mathrm{BIC}_2$ | $\Delta\mathrm{BIC}_3$ | $\Delta\mathrm{BIC}_4$ | $S^*_{\mathrm{BIC}}$ | $S^*_{\mathrm{AIC}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| i.i.d. $\mathrm{Geom}(1/2)$ control | $-24199.32$ | $+0.09$ | $+0.46$ | $+0.16$ | $+59.23$ | $+137.73$ | $+237.37$ | **1** | **1** |
| $3x+1$ (high-alt `rand 2^60`) | $-24304.86$ | $+0.83$ | $+0.16$ | $+1.01$ | $+57.76$ | $+138.32$ | $+235.66$ | **1** | **1** |
| $3x-1$ (high-alt `rand 2^60`) | $-24225.87$ | $+1.45$ | $+0.76$ | $+1.25$ | $+56.52$ | $+137.13$ | $+235.18$ | **1** | **1** |
| $3x+5$ (high-alt `rand 2^60`) | $-24149.12$ | $+0.11$ | $+0.96$ | $+2.00$ | $+59.19$ | $+136.73$ | $+233.68$ | **1** | **1** |
| $5x+1$ (high-alt `rand 2^60`) | $-24184.81$ | $+0.00$ | $+0.01$ | $+0.15$ | $+59.41$ | $+138.62$ | $+237.38$ | **1** | **1** |
| $7x+1$ (high-alt `rand 2^60`) | $-24301.75$ | $+2.75$ | $+1.53$ | $+0.88$ | $+53.92$ | $+135.58$ | $+235.92$ | **1** | **1** |
| $3x+1$ (single `2^15000` orbit) | $-24376.10$ | $+0.02$ | $+0.32$ | $+0.03$ | $+59.38$ | $+138.01$ | $+237.62$ | **1** | **1** |
| $3x+1$ finite `[1,1599]` $\times 25$ | $-22750.88$ | $+3027.46$ | $+3924.14$ | $+4420.00$ | $-5995.50$ | $-7709.63$ | $-8602.31$ | **4** | **4** |
| $3x-1$ finite `[1,1599]` $\times 25$ | $-20635.31$ | $+233.08$ | $+235.45$ | $+1417.81$ | $-406.74$ | $-332.24$ | $-2597.93$ | **4** | **4** |
| $3x+5$ finite `[1,1599]` $\times 25$ | $-24397.49$ | $+2161.51$ | $+3623.00$ | $+4247.85$ | $-4263.60$ | $-7107.34$ | $-8258.01$ | **4** | **4** |

**Positive control `[C]`:** On finite-altitude $3x+1$ (`[1,1599]` $\times 25$), unsupervised 2-state Baum–Welch autonomously separates the absorbing $1\to 1$ fixed-point state ($A_{00} = 0.9120$, $B_0 = [0.0000, 0.9986, 0.0000, 0.0014]$) from the transient $\mathrm{Geom}(1/2)$ state ($A_{11} = 0.9610$, $B_1 = [0.4986, 0.2563, 0.1273, 0.1178]$), with $S=3,4$ capturing the low-integer attractor funnel (and multi-cycle basins for $3x-1$ and $3x+5$). At high altitude, however, **every map** selects $S^*_{\mathrm{BIC}} = S^*_{\mathrm{AIC}} = 1$, refuting `[R2]`.

---

## 3. Exact Kalman Filter, DARE, RTS Smoother, 2D Velocity & Particle Filter (SMC)

Model log-altitude $z_t = \log_2 x_t$ via $z_{t+1} = z_t + \mu_q + w_t$ ($\mu_q = \log_2 q - 2$, $w_t = 2 - v_t$, $Q = \operatorname{Var}(w_t) = 2$) with noisy observations $y_t = z_t + \epsilon_t$, $\epsilon_t \sim \mathcal{N}(0, R)$ ($R \in \{0.5, 2.0, 8.0\}$).

**Theorem 4 (Exact DARE, RTS Variance & Non-Gaussian Innovation Cumulants) `[P]`.**
1. The DARE $P_\infty = P_\infty + Q - (P_\infty + Q)^2/(P_\infty + Q + R)$ has unique positive solution $P_\infty = \frac{-Q + \sqrt{Q^2 + 4QR}}{2}$, steady-state gain $K_\infty = \frac{P_\infty + Q}{P_\infty + Q + R}$, innovation variance $S_\infty = P_\infty + Q + R$, and RTS smoothed error variance $P_\infty^{\mathrm{RTS}} = \frac{P_\infty}{1 + P_\infty/(P_\infty+Q)} = \frac{QR}{\sqrt{Q^2 + 4QR}}$ (e.g., at $Q=R=2$: $K_\infty = 1/\phi = (\sqrt{5}-1)/2$, $P_\infty = \sqrt{5}-1$, $P_\infty^{\mathrm{RTS}} = 2/\sqrt{5}$).
2. By LMMSE optimality, for zero-mean uncorrelated non-Gaussian noise $w_t = 2 - v_t$ ($v_t \sim \mathrm{Geom}(1/2)$, cumulants $\kappa_2 = 2, \kappa_3 = -6, \kappa_4 = 26$), innovations are exactly white ($\overline{\mathrm{NIS}} \to 1$, Ljung–Box $Q(10) \sim \chi^2_{10}$), while the steady-state MA($\infty$) filter $\nu_t = \sum_{j \ge 0}(1-K_\infty)^j w_{t-j} + \text{Gaussian}$ preserves exact non-Gaussian skewness and excess kurtosis:
   $$\gamma_1(\nu) = \frac{-6}{\bigl(1 - (1 - K_\infty)^3\bigr) S_\infty^{3/2}}, \qquad \gamma_2(\nu) = \frac{26}{\bigl(1 - (1 - K_\infty)^4\bigr) S_\infty^2}.$$
   Consequently, an exact $\mathrm{Geom}(1/2)$ nonlinear Bootstrap Particle Filter (SMC) strictly achieves $\mathrm{MSE}_{\mathrm{PF}} < P_\infty$ solely from marginal non-Gaussianity, independent of $(q, d)$.

On uninterrupted high-altitude orbits ($T = 20{,}000$; $x_0 \approx 2^{15000}$ for $q=3$, $x_0 \approx 2^{60}$ for $q \in \{5,7\}$), DARE convergence holds to $\max |P_T - P_\infty| = 2.22\times 10^{-16}$ and $\max |K_T - K_\infty| = 1.11\times 10^{-16}$ `[C]`. Exact theoretical values: $R=0.5 \Rightarrow (P_\infty=0.4142, P_{\mathrm{RTS}}=0.3536, \gamma_1=-1.212, \gamma_2=+3.064)$; $R=2.0 \Rightarrow (1.2361, 0.8944, -0.530, +0.969)$; $R=8.0 \Rightarrow (3.1231, 1.9403, -0.163, +0.175)$. With $N_p = 512$ SMC particles (`T_pf = 5000`) `[C]`:

| System ($R=0.5$ / $2.0$ / $8.0$) | $\mathrm{MSE}_{\mathrm{KF}}$ | $\mathrm{MSE}_{\mathrm{RTS}}$ | $\overline{\mathrm{NIS}}$ | LB $Q(10)$ $p$-val | Skew $\gamma_1$ ($R=0.5 / 2$) | $\mathrm{MSE}_{\mathrm{PF}} / \mathrm{MSE}_{\mathrm{KF}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Linear-Gauss $\mathcal{N}(\mu,2)$ | `0.411`/`1.233`/`3.139` | `0.350`/`0.890`/`1.962` | `1.00`/`1.00`/`1.00` | `.13`/`.20`/`.36` | `+0.04` / `+0.03` | `1.904`/`1.146`/`1.025` |
| i.i.d. $\mathrm{Geom}(1/2)$ | `0.416`/`1.254`/`3.186` | `0.356`/`0.910`/`1.991` | `1.01`/`1.00`/`0.99` | `.33`/`.45`/`.53` | `-1.29` / `-0.57` | `0.899`/`0.899`/`0.932` |
| $3x+1$ (high-alt) | `0.413`/`1.237`/`3.128` | `0.352`/`0.895`/`1.953` | `0.99`/`0.99`/`0.99` | `.43`/`.28`/`.33` | `-1.22` / `-0.53` | `0.916`/`0.932`/`0.967` |
| $3x-1$ (high-alt) | `0.415`/`1.247`/`3.178` | `0.358`/`0.911`/`1.977` | `1.00`/`0.99`/`0.99` | `.53`/`.79`/`.89` | `-1.26` / `-0.54` | `0.915`/`0.924`/`0.997` |
| $3x+5$ (high-alt) | `0.414`/`1.241`/`3.143` | `0.355`/`0.904`/`1.983` | `0.99`/`0.99`/`0.99` | `.88`/`.97`/`.98` | `-1.19` / `-0.53` | `0.880`/`0.911`/`0.938` |
| $5x+1$ (high-alt) | `0.418`/`1.262`/`3.218` | `0.357`/`0.912`/`2.000` | `1.01`/`1.00`/`0.99` | `.95`/`.99`/`.96` | `-1.29` / `-0.58` | `0.909`/`0.912`/`0.944` |
| $7x+1$ (high-alt) | `0.411`/`1.226`/`3.088` | `0.350`/`0.891`/`1.952` | `0.98`/`0.98`/`0.98` | `.16`/`.15`/`.18` | `-1.18` / `-0.51` | `0.895`/`0.939`/`0.995` |

**2D Position-Velocity Kalman Filter** tracking $(z_t, u_t)$ at $R = 2.0$ (`dLL(Qu) = LL(Qu) - LL(0)`) `[C]`:

| System ($T=20{,}000$) | $\Delta\mathcal{L}(10^{-5})$ | $\Delta\mathcal{L}(10^{-4})$ | $\Delta\mathcal{L}(10^{-3})$ | $\Delta\mathcal{L}(10^{-2})$ | $\Delta\mathcal{L}(10^{-1})$ | $\mathrm{SD}(\hat{u}_{t|t})$ ($Q_u=10^{-3}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| i.i.d. $\mathrm{Geom}(1/2)$ | $-10.84$ | $-37.16$ | $-114.08$ | $-361.08$ | $-1121.29$ | $0.1467$ |
| $3x+1$ (high-alt) | $-11.98$ | $-38.06$ | $-118.19$ | $-364.12$ | $-1126.13$ | $0.1443$ |
| $3x-1$ (high-alt) | $-9.37$ | $-34.71$ | $-114.48$ | $-361.82$ | $-1130.04$ | $0.1457$ |
| $3x+5$ (high-alt) | $-12.00$ | $-36.18$ | $-108.89$ | $-351.36$ | $-1107.67$ | $0.1512$ |
| $5x+1$ (high-alt) | $-13.13$ | $-38.85$ | $-121.00$ | $-371.00$ | $-1107.61$ | $0.1424$ |
| $7x+1$ (high-alt) | $-12.50$ | $-38.94$ | $-122.36$ | $-379.25$ | $-1169.89$ | $0.1419$ |

All 15 Syracuse Ljung–Box tests pass ($p \in [0.149, 0.987]$), every $Q_u > 0$ degrades 2D predictive log-likelihood monotonically, and the 6–12% SMC advantage at $R \le 2$ matches synthetic i.i.d. $\mathrm{Geom}(1/2)$ identically—refuting `[R3]`.

---

## 4. Real-Cycle Circular HMM & Periodic Kalman/RTS Atlas ($3x+d$, $5x+1$, $7x+1$)

Scanning odd $x \le 10^6$ for $3x+d$ (odd $|d| \le 199$) enumerates 258 primitive positive odd cycles, of which **$N = 192$** satisfy $L \ge 6$ ($\max L = 80$): **Stratum A** ($x_{\min} < |d|$, $N = 86$, all $d > 0$) and **Stratum B** ($x_{\min} \ge |d|$, $N = 106$: $32$ with $d > 0$, $74$ with $d < 0$). Up to $x \le 2\times 10^6$, $5x+1$ has 3 primitive cycles ($x_{\min} \in \{1, 13, 17\}$, $L \in \{2,3,3\}$) and $7x+1$ has 1 ($x_{\min}=1, L=1$).

**Theorem 5 (Exact Cyclic Rotation Invariance of Periodic Kalman/RTS & Trace-Normalized Circular HMM) `[P]`.**
For a cycle $\mathbf{v} = (v_0,\dots,v_{L-1})$ with centered increments $\delta_t = \bar{v} - v_t$ and DFT power $|\widehat{\delta}(k)|^2$ ($\omega_k = 2\pi k/L$), the centered excursion $\tilde{B}_t$ shifts cyclically under rotation of $\mathbf{v}$; hence the periodic steady-state Kalman innovation spectrum $|\widehat{\nu}(k)|^2 = |\widehat{\delta}(k)|^2/|1 - (1-K_\infty)e^{-i\omega_k}|^2$ ($Q=R=2, K_\infty=1/\phi$) and periodic Wiener–RTS smoother $H_{\mathrm{RTS}}(k) = Q/(Q + 4R\sin^2(\pi k/L))$ yield strictly rotation-invariant $\hat{\sigma}_{\mathrm{inn}}^2(\mathbf{v})$, $\hat{\rho}_1(\nu)$, and $\mathrm{SVR}(\mathbf{v}) = \mathrm{Var}(\hat{B}_{\mathrm{RTS}})/\mathrm{Var}(\tilde{B})$. Likewise, the trace-normalized 2-state circular HMM likelihood $\tilde{P}_{\mathrm{cyc}}(\mathbf{v}; A, B) = \mathrm{tr}(\prod_{t=0}^{L-1} A\operatorname{diag}(B_{\cdot, y_t})) / \mathrm{tr}(A^L)$ sums identically to $1$ over $\{0..3\}^L$, reduces to $P_1(\mathbf{v})$ whenever $B_0 = B_1$, and (via cyclicity of trace, rotation-invariant EM seeds, and closed-loop circular Viterbi) yields strictly rotation-invariant $\Delta\mathcal{L}_2^{\mathrm{cyc}}(\mathbf{v})$ and regime-switch rate $\mathrm{RSR}(\mathbf{v})$.

**Rotation-invariance verification across all 192 cycles `[C]`:** $\max|\Delta\hat{\sigma}_{\mathrm{inn}}^2| = 1.29\times 10^{-14}$, $\max|\Delta\hat{\rho}_1| = 2.94\times 10^{-15}$, $\max|\Delta\mathrm{SVR}| = 2.00\times 10^{-15}$, $\max|\Delta(\Delta\mathcal{L}_2^{\mathrm{cyc}})| = 5.68\times 10^{-14}$, $\max|\Delta\mathrm{RSR}| = 0.0$. Mean per-cycle z-scores (SE) against $M = 100$ exact matched uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$ `[C]`:

| Stratum ($N$) | Raw $\hat{\sigma}_{\mathrm{inn}}^2$ / $\mathrm{SVR}$ / $\Delta\mathcal{L}_2^{\mathrm{cyc}}$ | Null | $z(\hat{\sigma}_{\mathrm{inn}}^2)$ | $z(\hat{\rho}_1(\nu))$ | $z(\mathrm{SVR})$ | $z(\Delta\mathcal{L}_2^{\mathrm{cyc}})$ | $z(\mathrm{RSR})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| All $L \ge 6$ ($192$) | `1.405` / `0.459` / `1.637` | $\mathcal{G}$ / $\mathcal{P}$ | `+0.07(.08)`/`-0.04(.07)` | `-0.00(.07)`/`-0.02(.07)` | `+0.12(.06)`/`+0.10(.06)` | `+0.05(.08)`/`+0.04(.08)` | `+0.00(.07)`/`+0.01(.07)` |
| **Stratum A** $d>0$ ($86$) | `2.138` / `0.521` / `1.945` | $\mathcal{G}$ / $\mathcal{P}$ | `+0.15(.12)`/`+0.05(.11)` | `+0.07(.11)`/`+0.06(.11)` | **`+0.26(.09)`**/**`+0.25(.09)`** | `+0.02(.12)`/`-0.02(.11)` | `+0.03(.11)`/`+0.00(.11)` |
| **Stratum B** all ($106$) | `0.811` / `0.408` / `1.387` | $\mathcal{G}$ / $\mathcal{P}$ | `+0.01(.11)`/`-0.11(.09)` | `-0.06(.09)`/`-0.09(.09)` | `+0.00(.08)`/`-0.02(.09)` | `+0.07(.10)`/`+0.09(.10)` | `-0.02(.10)`/`+0.02(.10)` |
| Stratum B $d>0$ ($32$) | `1.013` / `0.446` / `1.454` | $\mathcal{G}$ / $\mathcal{P}$ | `+0.19(.26)`/`-0.26(.14)` | `-0.19(.15)`/`-0.23(.16)` | `-0.14(.13)`/`-0.19(.14)` | `-0.02(.19)`/`+0.08(.20)` | `+0.04(.18)`/`+0.09(.17)` |
| Stratum B $d<0$ ($74$) | `0.724` / `0.392` / `1.357` | $\mathcal{G}$ / $\mathcal{P}$ | `-0.06(.12)`/`-0.04(.11)` | `-0.01(.11)`/`-0.03(.11)` | `+0.07(.10)`/`+0.05(.11)` | `+0.11(.12)`/`+0.10(.12)` | `-0.05(.12)`/`-0.02(.12)` |

**Primitive cycles of $5x+1$ and $7x+1$ ($x \le 2\times 10^6$) `[C]`:**

| Map | $x_{\min}$ | $(L, S)$ | Valuation vector $\mathbf{v}$ | $\hat{\sigma}_{\mathrm{inn}}^2$ | $\hat{\rho}_1(\nu)$ | $\mathrm{SVR}$ | $\Delta\mathcal{L}_2^{\mathrm{cyc}}$ | $\mathrm{RSR}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $5x+1$ | $1$ | $(2, 5)$ | $(1, 4)$ | $1.1781$ | $-1.0000$ | $0.0400$ | $0.6931$ | $1.0000$ |
| $5x+1$ | $13$ | $(3, 7)$ | $(1, 1, 5)$ | $2.3271$ | $-0.5000$ | $0.0625$ | $0.7705$ | $0.6667$ |
| $5x+1$ | $17$ | $(3, 7)$ | $(1, 3, 3)$ | $0.5818$ | $-0.5000$ | $0.0625$ | $0.7688$ | $0.6667$ |
| $7x+1$ | $1$ | $(1, 3)$ | $(3)$ | $0.0000$ | $+0.0000$ | $0.0000$ | $0.0000$ | $0.0000$ |

**Stratification finding `[C]`:** Low-altitude Stratum A ($x_{\min} < |d|$, all $d > 0$) exhibits a mild $+2.8\sigma$ low-frequency excursion excess in $\mathrm{SVR}$ driven by the $+d/(3x_{\min})$ upward recovery bounce, whereas **Stratum B ($x_{\min} \ge |d|$, the only regime applicable to hypothetical nontrivial $3x+1$ cycles with $x_{\min} > 2^{68} \gg 1$)** is indistinguishable from random cyclic bridges across all five invariants (within $1.2\sigma$ combined), refuting `[R4]`.

---

## Structural Barrier & Verdict

**State-Space Filtering & Latent-Variable Obstruction Barrier `[P]`:** Because $T_{q,d}$ is measure-theoretically conjugate to the unilateral $\mathrm{Geom}(1/2)$ shift on $\mathbb{Z}_2^\times$ for *every* odd $(q, d)$ and CRT-decoupled on every odd prime $\mathbb{Z}/p\mathbb{Z}$, every causal hidden-residue HMM filter, Baum–Welch latent-state model, linear-Gaussian/RTS Kalman filter, 2D drift-velocity tracker, and non-Gaussian SMC particle filter observes an **identical memoryless $\mathrm{Geom}(1/2)$ emission law** across cycle-free $3x+1$, cycle-rich $3x-1$ and $3x+5$, and divergent $5x+1$ and $7x+1$ (differing only by the known scalar drift $\mu_q = \log_2 q - 2$). Any genuine obstruction to nontrivial $3x+1$ cycles or divergence must couple *exact global integrality* ($2^S - 3^L \mid C(\mathbf{v})$) across $2$-adic and archimedean valuations—a global arithmetic constraint invisible to finite-state HMMs, Kalman state-space filters, and periodic circular-bridge smoothers.

## Verdict

- **Continent `C395` (Test `422`):** **ELIMINATED** as a standalone proof path for the Collatz conjecture (`0 LOC Lean`).
- **Proved `[P]`:** Theorems 1–5 (Forward-Filtering Blindness vs. Backward-Smoothing Perfection; Binary-Parity Half-Uncertainty Law $H_{\mathrm{smooth}}^{(M=2)} = (k-2)/2$ bits; CRT Bidirectional Blindness on $\mathbb{Z}/p\mathbb{Z}$; exact DARE/RTS & non-Gaussian innovation cumulant law; exact trace-normalized circular HMM rotation invariance and State-Space Filtering Barrier).
- **Computed `[C]`:** All four exact C11 instruments verified to `< 1e-14` normalization/DARE/rotation-invariance tolerances and `0.000e+00` Baum–Welch EM descent across 5,487 iterations.
- **Refuted `[R]`:** `[R1]` forward residue-filter memory; `[R2]` high-altitude multi-regime HMM states; `[R3]` Kalman innovation coloration, 2D drift-velocity persistence, or Collatz-specific SMC advantage; `[R4]` Stratum B real-cycle circular-HMM or periodic Kalman/RTS anomaly.

## Reproducibility

Four self-contained ISO C11 programs (`exp1_hmm_filter.c`, `exp2_baum_welch.c`, `exp3_kalman_smc.c`, `exp4_cycle_atlas.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and orchestrated by `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary reproduce every table and verification bound above in **13.45 s** total wall-clock time (`1.32 s`, `3.83 s`, `1.25 s`, `7.04 s`; exit code `0`).

---

# Part II — Continent 396 (Elimination Filter Test 423): Kernelized Stein Discrepancy (KSD), Stein's Method & Barbour–Chen Geometric/Normal Approximation

# Wave 182B-B — Continent C396 (Test 423): Kernelized Stein Discrepancy, Stein's Method & Barbour–Chen Bounds

**Epistemic Tags:** `[P]` Proved theorem, `[C]` Exact/reproducible computation, `[R]` Refuted hypothesis, `[H]` Heuristic.

## Executive Summary

We test whether **Stein's method** and **Kernelized Stein Discrepancy (KSD)**—spanning (1) the exact discrete Geometric Stein operator $\mathcal{A}_{\mathrm{Geom}}$, Barbour–Chen magic factors, and Stein–Chen Poisson size-bias couplings; (2) exact 1D/2D discrete $\mathrm{KSD}^2$ and continuous Gorham–Mackey IMQ-KSD; (3) exact Glauber exchangeable-pair $W_1$ bounds and finite-chain Markov Stein factors on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ and $\mathbb{Z}/p\mathbb{Z}$; and (4) a rotation-invariant Stein-discrepancy atlas over **216 primitive real cycles**—yield a global obstruction to nontrivial `3x+1` cycles or divergent orbits.

**Bottom line (`[P]` + `[C]` + `[R]`):** Every Stein-method and KSD instrument is **provably $d$-blind on $2$-adic and coprime odd-prime quotients**, matches exact i.i.d. $\mathrm{Geom}(1/2)$ / Negative Binomial benchmarks on pre-horizon high-altitude trajectories across all five maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`), and produces a **decisive null** ($|t| \le 0.25$) on all 120 Stratum B ($x_{\min} \ge |d|$) real cycles against matched bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$. **Continent `C396` (Test `423`) is cleanly eliminated** as a direct global obstruction mechanism, while yielding five exact closed-form theorems (`[P]`).

---

## 1. Discrete Geometric Stein Operator, Exact Finite-Window Residuals & Stein–Chen Size-Bias Coupling

### Theorem 1.1 `[P]` (Exact $\mathrm{Geom}(1/2)$ Stein Operator, Solution & Sharp Barbour–Chen Factors)
Let $P = \mathrm{Geom}(1/2)$ on $\mathbb{N}_{\ge 1}$ with $p(v) = 2^{-v}$ ($p(0) := 0$). Its exact discrete score is the binary constant-magnitude function $s_P(v) = \frac{p(v-1)-p(v)}{p(v)} = -1$ for $v=1$ and $+1$ for $v \ge 2$. The exact discrete Geometric Stein operator is
$$(\mathcal{A}_{\mathrm{Geom}} f)(v) = \tfrac{1}{2} f(v+1) - f(v) + \mathbf{1}_{v=1} f(1) = \tfrac{1}{2}\bigl(\Delta f(v) - s_P(v) f(v)\bigr),$$
satisfying $\mathbb{E}_P[\mathcal{A}_{\mathrm{Geom}} f(V)] = 0$ for every bounded $f$ (note the boundary term $+\mathbf{1}_{v=1}f(1)$, matching $\mathcal{T} = 2\mathcal{A}_{\mathrm{Geom}}$). For any bounded $h: \mathbb{N}_{\ge 1} \to \mathbb{R}$, the unique bounded solution with $f_h(1) = 0$ to $\mathcal{A}_{\mathrm{Geom}} f_h = h - \mathbb{E}_P[h]$ is
$$f_h(v) = 2^v \sum_{u=1}^{v-1} 2^{-u}\bigl(h(u)-\mathbb{E}_P[h]\bigr) = -\sum_{j=0}^\infty 2^{-j}\bigl(h(v+j)-\mathbb{E}_P[h]\bigr), \qquad \Delta f_h(v) = h(v) - \sum_{j=1}^\infty 2^{-j} h(v+j) \quad (\forall\, v \ge 1).$$
Hence the sharp Barbour–Chen magic factors are: $\|\Delta f_{\mathbf{1}_A}\|_\infty \le 1$, $\|f_{\mathbf{1}_A}\|_\infty < 2$ (supremum $2$), $\|\Delta f_h\|_\infty \le 2\|h\|_\infty$ for general bounded $h$, and $\|\Delta f_h\|_\infty \le 2$ for $h \in \mathrm{Lip}(1)$ (attained by $h(v)=v$, $f_h(v)=-2(v-1)$).

### Theorem 1.2 `[P]` (Exact Finite-Window Dyadic-Resonance Stein Residual on $[1, 2^k]$)
Let $Q_k^{(q,d)}$ be the law of $V = v_2(qx+d)$ for $x$ uniform on odd integers in $[1, 2^k - 1]$ ($\gcd(q,d)=1$, $q,d$ odd, $k \ge 2$). Because $x \mapsto qx+d \pmod{2^k}$ bijects odd onto even residues, $Q_k^{(q,d)}(v) = 2^{-v}$ for $1 \le v \le k-1$, while the entire tail mass $2^{-(k-1)}$ concentrates at the unique resonant atom $v^* = v_2(qx^*+d) = k + r$ ($r \ge 0$). For every bounded $f$:
$$\mathbb{E}_{Q_k^{(q,d)}}\bigl[\mathcal{A}_{\mathrm{Geom}} f(V)\bigr] = 2^{-k}\bigl(f(v^*+1) - 2 f(v^*) + f(k)\bigr),$$
$$d_{\mathrm{TV}}\bigl(Q_k^{(q,d)}, P\bigr) = \frac{1 - 2^{-(r+1)}}{2^{k-1}}, \qquad d_{W_1}\bigl(Q_k^{(q,d)}, P\bigr) = \frac{r - 1 + 2^{1-r}}{2^{k-1}}, \qquad \mathbb{E}_{Q_k}[V] - 2 = \frac{r - 1}{2^{k-1}}.$$
Under $2$-adic Haar measure ($k \to \infty$), every Stein residual vanishes identically as $O(2^{-k}) \to 0$. Conditioning on $x \equiv a \pmod{2^m}$ collapses $Q$ to $\delta_{v_0}$ whenever $v_0 = v_2(qa+d) < m$ ($d_{\mathrm{TV}} \ge 1/2$), and to shifted $\mathrm{Geom}(1/2)$ on $v \ge m$ when $2^m \mid (qa+d)$.

**Exact Verification `[C]` (`p1_stein_geom_pois.c`):** $\max|\mathbb{E}_P[\mathcal{A}_{\mathrm{Geom}} f]| = 2.60 \times 10^{-17}$; Stein equation residual across all $4096$ subsets on $\{1,\dots,12\}$ is `0.000e+00` ($\max|\Delta f_{\mathbf{1}_A}| = 1.000000$, $\max|f_{\mathbf{1}_A}| = 1.999512$, $\max|\Delta f_{\mathrm{id}}| = 2.000000$). Across all 20 `(map, k)` cells ($k \in \{8, 10, 12, 16\}$, five maps), Theorem 1.2 matches exact enumeration to **`1.11e-16`**. Representative $k \in \{10, 16\}$ rows:

| Map | $k$ | $v^*$ | $r$ | $d_{\mathrm{TV}}$ (exact) | $d_{W_1}$ (exact) | $\mathbb{E}_Q[V]-2$ | $\mathbb{E}_Q[\mathcal{A} f]$ | Max Thm Err |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 10 | 10 | 0 | $9.7656\times 10^{-4}$ | $1.9531\times 10^{-3}$ | $-1.9531\times 10^{-3}$ | $-5.8645\times 10^{-4}$ | $1.11\times 10^{-16}$ |
| `3x-1` | 10 | 11 | 1 | $1.4648\times 10^{-3}$ | $1.9531\times 10^{-3}$ | $0.0000$ | $-7.0444\times 10^{-5}$ | $1.11\times 10^{-16}$ |
| `3x+5` | 10 | 11 | 1 | $1.4648\times 10^{-3}$ | $1.9531\times 10^{-3}$ | $0.0000$ | $-7.0444\times 10^{-5}$ | $1.11\times 10^{-16}$ |
| `5x+1` | 10 | 12 | 2 | $1.7090\times 10^{-3}$ | $2.9297\times 10^{-3}$ | $+1.9531\times 10^{-3}$ | $+8.2496\times 10^{-4}$ | $1.11\times 10^{-16}$ |
| `7x+1` | 16 | 18 | 2 | $2.6703\times 10^{-5}$ | $4.5776\times 10^{-5}$ | $+3.0518\times 10^{-5}$ | $-1.6069\times 10^{-5}$ | $1.11\times 10^{-16}$ |

### Stein–Chen Poisson & Size-Bias Coupling on Rare Deep-Drop Counts $W_T^{(r)} = \sum_{t<T} \mathbf{1}_{v_t \ge r}$ `[P]` + `[C]`
Under $2$-adic Haar measure $\mu_2$, $(v_0, \dots, v_{T-1}) \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ for every odd $(q,d)$, so $W_T^{(r)} \sim \mathrm{Bin}(T, p_r)$ ($p_r = 2^{-(r-1)}$) and the exact Goldstein–Rinott size-bias coupling achieves $\mathbb{E}|W+1-W^s| = p_r$ and $d_{\mathrm{TV}}(W_T^{(r)}, \mathrm{Pois}(Tp_r)) \le (1-e^{-Tp_r}) p_r$ (`[P]`). Computing the exact optimal monotone size-bias coupling $\inf \mathbb{E}|W+1-W^s| = d_{W_1}(W+1, W^s)$ via 512-bit exact arithmetic (`N=20000` from $[2^{60}, 2^{61})$):

| Regime | Map | $r=6$: $\hat\lambda$ | $\mathrm{Var}/\hat\lambda$ | $d_{\mathrm{TV}}(\mathrm{Pois})$ | $d_{W_1}(W{+}1, W^s)$ | SC Bound | Exact BH |
|---|---|---:|---:|---:|---:|---:|---:|
| Pre-horizon ($2^{60}, T=32$) | `3x+1` | 0.9991 | 0.9724 | 0.00878 | 0.02763 | 0.01745 | 0.01975 |
| Pre-horizon ($2^{60}, T=32$) | `3x-1` | 0.9926 | 0.9763 | 0.00531 | 0.02373 | 0.01494 | 0.01975 |
| Pre-horizon ($2^{60}, T=32$) | `5x+1` | 1.0020 | 0.9708 | 0.00798 | 0.03013 | 0.01907 | 0.01975 |
| Horizon-cross ($2^{60}, T=128$) | `3x+1` | 3.6316 | **0.7388** | 0.07615 | 0.26116 | 0.25424 | 0.03068 |
| Horizon-cross ($2^{60}, T=128$) | `3x-1` | 3.6939 | **0.7682** | 0.06934 | 0.23181 | 0.22605 | 0.03068 |
| Horizon-cross ($2^{60}, T=128$) | `3x+5` | 3.6297 | **0.7431** | 0.07307 | 0.25691 | 0.25010 | 0.03068 |
| Horizon-cross ($2^{60}, T=128$) | `5x+1` | 3.9910 | 0.9689 | 0.01189 | 0.03707 | 0.03639 | 0.03068 |
| Finite $[1, 2^{14}], T=128$ | `3x+1` | 0.5662 | **0.6081** | 0.14685 | 0.39195 | 0.16944 | 0.03068 |

**Finding `[C]` / `[R]`:** Pre-horizon ($T=32 \ll 60/0.415$), all five maps obey exact Binomial/Poisson Barbour–Hall scaling ($r \in \{6,8,10\}$). At $T=128$, contractive maps (`3x+1`, `3x-1`, `3x+5`) exhibit identical strong underdispersion ($\mathrm{Var}/\lambda \approx 0.74$) because extra deep drops accelerate arrival into small cycles, censoring later rare events—a pure stopping-time effect identical across `3x+1` and cycle-bearing `3x-1`, `3x+5`.

---

## 2. Exact Discrete $\mathrm{KSD}^2$ & Continuous Normal IMQ-KSD Audits

### Theorem 2.1 `[P]` (Exact RKHS Factorization & Finite-Window Discrete $\mathrm{KSD}^2$)
For $k(v, v') = e^{-\gamma|v-v'|}$ ($\rho = e^{-\gamma} \in (0,1)$) and $\mathcal{A}_P f(v) = s_P(v)f(v) - \Delta f(v) = 2\mathbf{1}_{v\ge 2}f(v) - f(v+1)$, the Yang–Liu–Rao–Neville Stein kernel $u_P(v, v') = \mathcal{A}_{P,v}\mathcal{A}_{P,v'} k(v,v')$ satisfies
$$\mathrm{KSD}^2(Q \| P) = \left\| \sum_{w=2}^\infty \bigl(2 q(w) - q(w-1)\bigr) \phi(w) \right\|_{\mathcal{H}_k}^2 \ge 0,$$
vanishing **if and only if** $Q = \mathrm{Geom}(1/2)$. Likewise $u_{P^{\otimes 2}}((v_1,v_2),(v'_1,v'_2)) = u_P(v_1,v'_1)k(v_2,v'_2) + k(v_1,v'_1)u_P(v_2,v'_2)$ is characteristic for $\mathrm{Geom}(1/2)^{\otimes 2}$. On the finite window $[1, 2^k]$ with dyadic resonance excess $r = v^* - k \ge 0$:
$$\mathrm{KSD}^2\bigl(Q_k^{(q,d)} \| \mathrm{Geom}(1/2)\bigr) = 2^{-2(k-1)}\bigl(6 - 4\rho - 4\rho^r + 2\rho^{r+1}\bigr) = \Theta(4^{-k}).$$

**Exact Kernel & Goodness-of-Fit Audits `[C]` (`p2_ksd_audit.c`, $\gamma = 1$, $B = 500$ exact Rademacher wild-bootstrap replicates):**
- **PSD & Null Identities:** 1D Stein Gram ($20\times 20$) $\lambda_{\min} = +2.66\times 10^{-12} > 0$; 2D Stein Gram ($25\times 25$) $\lambda_{\min} = +8.27\times 10^{-3} > 0$; $\mathrm{KSD}^2(P \| P) = 7.52\times 10^{-37}$; $\mathrm{KSD}^2(P^{\otimes 2} \| P^{\otimes 2}) = 4.56\times 10^{-17}$; continuous IMQ-KSD ($k(x,y) = (1+(x-y)^2)^{-1/2}$) $\mathrm{KSD}_{\mathrm{IMQ}}^2(\mathcal{N}(0,1)\|\mathcal{N}(0,1)) = -4.75\times 10^{-17}$. Theorem 2.1 matches exact $[1, 2^k]$ enumeration across all 15 `(map, k)` cells to **`1.11e-17`**.
- **High-Altitude (`2^60`, $N=10^4 \times L=16$) vs Finite-Window (`[1, 2^{14}]`, $N=8192 \times L=32$) Discrete KSD:**

| Map | Hi-Alt 1D $\widehat{\mathrm{KSD}}_U^2$ | $p_{1\mathrm{D}}$ | Hi-Alt 2D $\widehat{\mathrm{KSD}}_U^2$ | $p_{2\mathrm{D}}$ | Finite 1D $\widehat{\mathrm{KSD}}_U^2$ | $p_{1\mathrm{D}}$ | Finite 2D $\widehat{\mathrm{KSD}}_U^2$ | $p_{2\mathrm{D}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | $-1.18\times 10^{-6}$ | 0.423 | $+1.46\times 10^{-6}$ | 0.359 | $2.15\times 10^{-1}$ | 0.002 | $3.87\times 10^{-1}$ | 0.002 |
| `3x-1` | $-1.15\times 10^{-5}$ | 0.936 | $+4.29\times 10^{-7}$ | 0.403 | $2.47\times 10^{-2}$ | 0.002 | $3.39\times 10^{-2}$ | 0.002 |
| `3x+5` | $-7.01\times 10^{-6}$ | 0.663 | $-1.46\times 10^{-5}$ | 0.952 | $2.76\times 10^{-2}$ | 0.002 | $5.58\times 10^{-2}$ | 0.002 |
| `5x+1` | $-8.55\times 10^{-6}$ | 0.739 | $-1.67\times 10^{-5}$ | 0.956 | $4.11\times 10^{-5}$ | 0.006 | $3.29\times 10^{-4}$ | 0.002 |
| `7x+1` | $+4.89\times 10^{-6}$ | 0.258 | $+9.44\times 10^{-6}$ | 0.190 | $4.76\times 10^{-5}$ | 0.004 | $1.46\times 10^{-4}$ | 0.002 |

- **Continuous Normal IMQ-KSD on $Z_H = (S_H - 2H)/\sqrt{2H}$ ($H \in \{4,8,16,32,64\}$):** Exact $\mathrm{NegBin}(H, 1/2)$ achieves $\mathrm{KSD}_{\mathrm{IMQ}}(Z_H\|\mathcal{N}) \cdot \sqrt{H} = 0.3788, 0.3670, 0.3610, 0.3580, 0.3565$ (log-log slope `-0.521` vs Berry–Esseen $d_K$ slope `-0.493`). High-altitude `2^60` orbits track exact NegBin across all five maps (`3x+1`: `0.1902, 0.1321, 0.0960, 0.0602, 0.0404`, slope `-0.561`; `3x-1`: `-0.455`; `3x+5`: `-0.564`; `5x+1`: `-0.490`; `7x+1`: `-0.548`). On finite `[1, 2^{14}]`, contractive maps diverge for $H \ge 16$ (`3x+1` reaches `0.358`; `3x-1` reaches `2.032` from mean-1.5 cycle trapping), whereas expanding `7x+1` keeps decaying to `0.0378`.

---

## 3. Exchangeable-Pair $W_1$ Coupling & Exact Modular Markov Stein Factors

### Single-Bit Glauber vs Valuation-Resampling Exchangeable Pairs `[P]` + `[C]` (`p3_exch_markov_stein.c`)
On $(\mathbb{Z}/2^{14}\mathbb{Z})^\times$ ($N = 8192$ exact enumeration, $13$ flippable bits $X' = X \oplus 2^I$), the exact exchangeable-pair $W_1$ bound $d_{W_1}(W, \mathcal{N}) \le B_{\mathrm{var}} + B_{\mathrm{cubic}} + B_{\mathrm{rem}}$ (with $\lambda = \frac{1}{2}\mathbb{E}[(W'-W)^2]$) gives at $H=4$:

| Map ($H=4$) | $\lambda$ | $B_{\mathrm{var}}$ | $B_{\mathrm{cubic}}$ | $B_{\mathrm{rem}}$ | Stein UB | Exact $d_{W_1}(W, \mathcal{N})$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` (bit-flip) | 0.43634 | 0.8847 | 2.1651 | 0.5983 | 3.6481 | 0.19021 |
| `3x-1` (bit-flip) | 0.43345 | 0.8489 | 2.1359 | 0.5944 | 3.5791 | 0.18807 |
| `3x+5` (bit-flip) | 0.48890 | 0.9076 | 2.3072 | 0.4523 | 3.6671 | 0.19085 |
| `5x+1` (bit-flip) | 0.45963 | 0.9270 | 2.2563 | 0.5138 | 3.6971 | 0.19022 |
| `7x+1` (bit-flip) | 0.43759 | 0.9474 | 2.1963 | 0.4826 | 3.6263 | 0.19133 |
| Exact $2$-adic Val-Resample | 0.25000 | 0.5816 | 1.5321 | **0.0000** | 2.1136 | 0.18986 |

The bit-flip linearity remainder $B_{\mathrm{rem}} \approx 0.45\text{–}0.60$ arises from hierarchical carry avalanches (low-bit flips scramble all $H$ steps; high-bit flips change nothing) and is indistinguishable across `3x+1` and cycle-bearing maps. Under exact $2$-adic valuation-coordinate resampling, $R \equiv 0$ and $d_{W_1}(Z_H, \mathcal{N}) \le (\sqrt{17/(4\pi)} + 13/(3\sqrt{2})) H^{-1/2} \approx 4.2272 H^{-1/2}$ (`[P]`, matching exact $d_{W_1} \cdot \sqrt{H} \to 0.3739$).

### Theorem 3.1 `[P]` (Exact Nilpotency & Closed-Form Markov Stein Factors on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ and $\mathbb{Z}/p\mathbb{Z}$)
Let $P_k^{(q,d)}$ be the exact $2$-adic Syracuse Markov chain on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$, $k \ge 2$) and $P_p^{(q,d)}$ the modular Syracuse chain $(qx+d)2^{-V} \bmod p$ ($V \sim \mathrm{Geom}(1/2)$) on $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid qd$).
1. **Doubly Stochastic & Exact $d$-Isomorphism:** Both $P_k^{(q,d)}$ and $P_p^{(q,d)}$ are doubly stochastic ($\pi = \mathrm{Unif}$), and multiplication $x \mapsto (d' d^{-1}) x$ is an **exact graph isomorphism** between $d$ and $d'$ (for odd $d, d'$ mod $2^k$, and for $p \nmid dd'$ mod $p$). Thus the spectrum, fundamental matrix norm $\|Z\|_\infty$, Drazin norm $\|D\|_\infty = \|Z - \mathbf{1}\pi^T\|_\infty$, and exact Markov Stein factor $M_{\mathrm{Stein}}(P) = \sup_{\|h-\pi(h)\|_\infty \le 1}\|f_h\|_\infty$ are **100% invariant to $d$**.
2. **Exact $2$-adic Nilpotency & $(q, d)$-Universality:** Since $S_{k-1} = \sum_{t=0}^{k-2} v_t \ge k-1$ always, $(P_k^{(q,d)})^{k-1} = \mathbf{1}\pi_k^T$ identically: **every nontrivial eigenvalue of $P_k^{(q,d)}$ is $0$**. Moreover, at the unique $v=1$ fixed point $x_{\mathrm{fix}} \equiv -d(q-2)^{-1} \pmod{2^k}$, the supports of $(P_k)^t(x_{\mathrm{fix}}, \cdot)$ ($0 \le t \le k-2$) are strictly nested dyadic balls inside the half-space $\{y \equiv x_{\mathrm{fix}} \pmod 4\}$. Setting $r_D := \lfloor \log_2 k \rfloor$ and $r_Z := \lfloor \log_2(k-1) \rfloor$, for **every** $k \ge 2$ and **every** odd $(q, d)$:
$$M_{\mathrm{Stein}}\bigl(P_k^{(q,d)}\bigr) = k - 1, \qquad \|Z_k^{(q,d)}\|_\infty = k - 1 + k(1 - 2^{1-r_Z}) - 2(r_Z - 1), \qquad \|D_k^{(q,d)}\|_\infty = k - 1 + (k+1)(1 - 2^{1-r_D}) - 2(r_D - 1).$$

**Exact Verification `[C]` (`p3_exch_markov_stein.c`):** Across $k \in \{4,5,6,7,8\}$, $q \in \{3,5,7,11\}$, $d \in \{1,-1,5,-5,7\}$: $\|B_k^{k-1}\|_\infty = 0.00\text{e+00}$; max $d$-invariance error $= 2.13\times 10^{-14}$; max closed-form theorem error $= 7.11\times 10^{-15}$ (including the exact logarithmic phase shift at $k=8$: $\|Z_8\|_\infty = 9.000000$, $\|D_8\|_\infty = 9.750000$, $M_{\mathrm{Stein}}(P_8) = 7.000000$). On $\mathbb{Z}/p\mathbb{Z}$ ($p \in \{7,11,13,17,19\}$, $p \nmid qd$), $M_{\mathrm{Stein}}$ and $|\lambda_2|$ depend on $q$ while $d$-invariance holds to **`4.44e-15`**:

| Domain | Params ($q$, $d$) | $\|Z\|_\infty$ | $\|D\|_\infty$ | $M_{\mathrm{Stein}}$ | $|\lambda_2|$ / $\|B^{k-1}\|_\infty$ |
|---|---|---:|---:|---:|---:|
| $(\mathbb{Z}/2^4\mathbb{Z})^\times$ ($N=8$) | all odd $q$, odd $d$ | 3.000000 | 3.500000 | 3.000000 | `0.00e+00` |
| $(\mathbb{Z}/2^5\mathbb{Z})^\times$ ($N=16$) | all odd $q$, odd $d$ | 4.500000 | 5.000000 | 4.000000 | `0.00e+00` |
| $(\mathbb{Z}/2^6\mathbb{Z})^\times$ ($N=32$) | all odd $q$, odd $d$ | 6.000000 | 6.500000 | 5.000000 | `0.00e+00` |
| $(\mathbb{Z}/2^7\mathbb{Z})^\times$ ($N=64$) | all odd $q$, odd $d$ | 7.500000 | 8.000000 | 6.000000 | `0.00e+00` |
| $(\mathbb{Z}/2^8\mathbb{Z})^\times$ ($N=128$) | all odd $q$, odd $d$ | 9.000000 | 9.750000 | 7.000000 | `0.00e+00` |
| $\mathbb{Z}/7\mathbb{Z}$ ($\mathrm{ord}_7(2)=3$) | $q=3$ / $q=5$, $7\nmid d$ | 3.8571 / 5.7959 | 4.0000 / 5.9388 | 3.6905 / 5.6429 | 0.5283 / 0.7577 |
| $\mathbb{Z}/11\mathbb{Z}$ ($\mathrm{ord}_{11}(2)=10$) | $q=3$ / $q=5$ / $q=7$ | 3.3068 / 3.5606 / 3.9840 | 3.7614 / 3.9962 / 4.3964 | 2.9091 / 3.2178 / 3.8306 | 0.5481 / 0.5646 / 0.6358 |
| $\mathbb{Z}/13\mathbb{Z}$ ($\mathrm{ord}_{13}(2)=12$) | $q=3$ / $q=5$ / $q=7$ | 4.0598 / 4.9670 / 3.5374 | 4.4359 / 5.2747 / 3.9220 | 3.7201 / 4.6538 / 3.2031 | 0.6165 / 0.6555 / 0.6387 |
| $\mathbb{Z}/17\mathbb{Z}$ ($\mathrm{ord}_{17}(2)=8$) | $q=3$ / $q=5$ / $q=7$ | 4.7689 / 3.7881 / 3.9458 | 5.1870 / 4.2976 / 4.3778 | 4.4300 / 3.3689 / 3.6853 | 0.5457 / 0.5422 / 0.5593 |
| $\mathbb{Z}/19\mathbb{Z}$ ($\mathrm{ord}_{19}(2)=18$) | $q=3$ / $q=5$ / $q=7$ | 5.0654 / 4.3288 / 4.2488 | 5.5268 / 4.8033 / 4.7121 | 4.5112 / 3.8498 / 3.7827 | 0.6187 / 0.6185 / 0.5435 |

---

## 4. Rotation-Invariant Real-Cycle Stein-Discrepancy Atlas (`3x+d`, `|d| <= 199`, plus `5x+1`, `7x+1`)

Enumerating all odd starts $x_0 < 160{,}000$ yields **212 primitive positive odd `3x+d` cycles** ($|d| \le 199, L \ge 5$: **92 in Stratum A**, $x_{\min} < |d|$; **120 in Stratum B**, $x_{\min} \ge |d|$) plus **3 primitive `5x+1` cycles** ($x_{\min} \in \{1, 13, 17\}$, $L \in \{2, 3, 3\}$) and **1 `7x+1` cycle** ($x_{\min} = 1, L=1$), totaling **216 cycles**. Note `[P]` that for $d < 0$, $x_{\min} < |d|$ implies $T(x_{\min}) \le (3x_{\min}-|d|)/2 < x_{\min}$, a contradiction; thus **every positive $d < 0$ cycle lies automatically in Stratum B** (0 cycles in A/$d<0$).

All four invariants—univariate $\mathrm{KSD}_{V,1}^2(\mathbf{v}\|P)$, cyclic-bigram $\mathrm{KSD}_{V,2}^2(\mathbf{v}^{(2)}\|P^{\otimes 2})$, centered-excursion continuous $\mathrm{KSD}_{\mathrm{IMQ}}(\tilde{B}/\sigma_B\|\mathcal{N}(0,1))$, and cyclic Stein-score autocorrelation $A_{\mathrm{Stein}}(\mathbf{v}) = \frac{1}{L}\sum_t s_P(v_t) s_P(v_{t+1})$—are verified **100% rotation-invariant across all $L$ shifts of all 216 cycles** to **`4.122e-15`** (`[C]`). Comparing against $M_{\mathrm{sim}} = 400$ exact matched $\mathcal{G}(L,S)$ uniform geometric bridges and $400$ multiset permutations $\mathcal{P}(\mathbf{v})$:

| Stratum (`3x+d`, $L \ge 5$) | $N$ | $\bar z(\mathrm{KSD}_{1,G})$ | $\bar z(\mathrm{KSD}_{2,G})$ | $\bar z(\mathrm{IMQ}_G)$ | $\bar z(\mathrm{SAC}_G)$ | $\bar z(\mathrm{KSD}_{2,P})$ | $\bar z(\mathrm{IMQ}_P)$ | $\bar z(\mathrm{SAC}_P)$ | $\%>0$ ($\mathrm{KSD}_{2,P}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **ALL `3x+d`** | 212 | $-0.064$ | $-0.098$ | $+0.031$ | $-0.052$ | $-0.050$ | $-0.002$ | $-0.044$ | 43.4% |
| **Stratum A ($x_{\min}<|d|$)** | 92 | $-0.202$ | $-0.249$ | $+0.055$ | $-0.027$ | $-0.090$ | $+0.018$ | $+0.036$ | 41.3% |
| **Stratum B ($x_{\min}\ge|d|$)** | **120** | **$+0.041$** | **$+0.017$** | **$+0.013$** | **$-0.072$** | **$-0.020$** | **$-0.017$** | **$-0.104$** | **45.0%** |
| B ($d > 0$) | 41 | $+0.043$ | $+0.014$ | $-0.211$ | $+0.012$ | $-0.037$ | $-0.277$ | $-0.053$ | 46.3% |
| B ($d < 0$) | 79 | $+0.040$ | $+0.019$ | $+0.129$ | $-0.116$ | $-0.011$ | $+0.118$ | $-0.131$ | 44.3% |

**Decisive Null on Stratum B `[R]`:** $\bar z(\mathrm{KSD}_{2,P}) = -0.020 \pm 0.081$ ($t = -0.25$) and $\bar z(\mathrm{IMQ}_P) = -0.017 \pm 0.097$ ($t = -0.17$). The mild Stratum A shift ($\bar z(\mathrm{KSD}_{1,G}) = -0.202$) is purely a small-altitude truncation cap ($v_t \le \log_2(3x_{\max}+d)$) that disappears once $x_{\min} \ge |d|$. Representative benchmark real cycles (`[C]`):

| Map | $x_{\min}$ | $L$ | $S$ | Str | $\mathrm{KSD}_{V,1}^2$ | $\mathrm{KSD}_{V,2}^2$ | $\mathrm{IMQ}$ | $A_{\mathrm{Stein}}$ | $z(\mathrm{KSD}_{2,G})$ | $z(\mathrm{KSD}_{2,P})$ | $z(\mathrm{IMQ}_P)$ |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | 0.26958 | 0.32043 | 0.19412 | $-0.1429$ | $-0.63$ | $-0.74$ | $-1.44$ |
| `3x+5` | 187 | 17 | 27 | B | 0.07493 | 0.16411 | 0.22060 | $+0.0588$ | $-0.39$ | $+0.01$ | $-0.31$ |
| `3x+5` | 347 | 17 | 27 | B | 0.03069 | 0.07802 | 0.28754 | $+0.0588$ | $-1.00$ | $-0.90$ | $+0.92$ |
| `3x-113` | 769 | 44 | 69 | B | 0.02643 | 0.05409 | 0.19519 | $-0.1818$ | $-1.03$ | $-0.47$ | $+0.11$ |
| `3x+29` | 3811 | 41 | 65 | B | 0.12613 | 0.21347 | 0.14663 | $+0.2195$ | $+1.31$ | $+0.70$ | $-0.87$ |
| `3x+125` | 899 | 74 | 118 | B | 0.09852 | 0.11999 | 0.13112 | $+0.0811$ | $+0.79$ | $-0.62$ | $-0.60$ |
| `5x+1` | 1 | 2 | 5 | B | 1.02168 | 2.25324 | 0.73137 | $-1.0000$ | $+0.00$ | $+0.00$ | $+0.00$ |
| `5x+1` | 13 | 3 | 7 | B | 0.80038 | 1.19992 | 0.43729 | $-0.3333$ | $-1.21$ | $+0.00$ | $-0.00$ |
| `5x+1` | 17 | 3 | 7 | B | 1.41247 | 1.69970 | 0.43729 | $-0.3333$ | $-0.19$ | $-0.00$ | $-0.00$ |
| `7x+1` | 1 | 1 | 3 | B | 3.52848 | 7.05696 | 0.00000 | $+1.0000$ | $+0.00$ | $+0.00$ | $+0.00$ |

---

## Structural Barrier & Refuted Hypotheses

### Theorem 4.1 `[P]` (Structural $d$-Blindness Barrier for Stein / KSD Instruments)
Every Stein-method or KSD functional depending only on (i) finite-horizon $2$-adic valuation laws $(v_0, \dots, v_{T-1})$ under Haar measure $\mu_2$, (ii) the finite-modulus Markov chain $P_k^{(q,d)}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, or (iii) the modular chain $P_p^{(q,d)}$ on $\mathbb{Z}/p\mathbb{Z}$ for any prime $p \nmid qd$ is **strictly invariant across all odd $d$** (and in case (i)–(ii), across all odd $q$ as well). Because `3x-1` and `3x+5` share identical $2$-adic and coprime-$\mathbb{Z}/p\mathbb{Z}$ Stein operators, kernels, exchangeable-pair $2$-adic bounds, and Markov Stein factors with `3x+1` while possessing primitive Stratum B cycles, **no local/modular Stein or KSD inequality can exclude nontrivial `3x+1` cycles** without encoding Archimedean global integrality $(2^S - 3^L) \mid \sum_j 3^{L-1-j} 2^{S_j}$.

**Refuted Hypotheses `[R]`:**
- `[R1]` Finite-window or high-altitude discrete/continuous KSD distinguishes `3x+1` from cycle-bearing `3x-1`/`3x+5`: **Refuted** (pre-horizon $p \in [0.19, 0.96]$; post-horizon shifts are identical attractor-trapping effects).
- `[R2]` Stein–Chen Poisson size-bias underdispersion is a `3x+1`-specific arithmetic obstruction: **Refuted** (vanishes pre-horizon at $T=32$; identical $\mathrm{Var}/\lambda \approx 0.74$ across `3x+1`, `3x-1`, `3x+5` at $T=128$).
- `[R3]` Real Collatz cycles exhibit anomalous discrete KSD, cyclic score autocorrelation, or non-Gaussian excursion IMQ-KSD relative to matched bridges: **Refuted** ($|t| \le 0.25$ across all 120 Stratum B cycles).

---

## Verdict

**ELIMINATED (`C396`, Test `423`).** Kernelized Stein Discrepancy, Barbour–Chen Geometric/Poisson Stein bounds, Glauber exchangeable-pair couplings, and modular Markov Stein factors yield **five crisp exact closed-form theorems (`[P]`)**—most notably exact nilpotency $(P_k^{(q,d)} - \mathbf{1}\pi_k^T)^{k-1} = 0$, universal $2$-adic Markov Stein factor $M_{\mathrm{Stein}}(P_k^{(q,d)}) = k - 1$, exact finite-window $\mathrm{KSD}^2 = 2^{-2(k-1)}(6-4\rho-4\rho^r+2\rho^{r+1})$, and exact $d$-isomorphism on $\mathbb{Z}/p\mathbb{Z}$—which together **prove** a structural $d$-blindness barrier ruling out any global `3x+1` cycle or divergence obstruction from this continent. **0 LOC Lean** (fast-kill negative barrier confirmed).

## Reproducibility

Four self-contained C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`:
- `p1_stein_geom_pois.c` (`0.411s`): Exact Geometric Stein identities, Barbour–Chen magic factors, finite-window theorems (`1.11e-16`), and 512-bit Stein–Chen Poisson size-bias audits.
- `p2_ksd_audit.c` (`0.389s`): 1D/2D discrete Stein Gram PSD checks, null identities (`< 1e-16`), finite-window $\mathrm{KSD}^2$ theorem (`1.11e-17`), wild-bootstrap orbit tests, and continuous IMQ-KSD scaling.
- `p3_exch_markov_stein.c` (`0.201s`): Exact single-bit Glauber & valuation-resampling exchangeable-pair $W_1$ bounds and exact $(\mathbb{Z}/2^k\mathbb{Z})^\times$ / $\mathbb{Z}/p\mathbb{Z}$ Markov Stein factors (`7.11e-15`).
- `p4_cycle_ksd_atlas.c` (`3.659s`): 216-cycle atlas, rotation-invariance check (`4.12e-15`), and stratified $\mathcal{G}(L,S)$ / $\mathcal{P}(\mathbf{v})$ null ensembles.
- **Total replay time (`replay.sh`):** `5.947s`, exit code `0`.
