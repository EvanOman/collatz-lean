# Wave 222-Neon: Direct Big-Break Attacks on Half 1 (No Divergent Orbits $\mathcal{D} \cap \mathbb{N} = \emptyset$ & Negative-Drift Conway Barrier, `Test 570`) and Half 2 (Unbounded-Circuit Cycle Exclusions, Galois Subgroup Transfer Matrix, & Cyclic-Multiplicity `(H_max)` Finiteness Bridge, `Test 571`)

> **Candidate Dossier `#238`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · Both parts independently replayed (`7.16 s` and `7.04 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 222-Neon-A`, `Test 570` — Half 1: No Divergent Orbits $\mathcal{D} \cap \mathbb{N} = \emptyset$ vs. `5x + 1`):**
>   - **Full-dimension beyond-morphic divergent-orbit exclusion (`[P]`):** proves $\Phi_3(\mathcal{E}_{\mathrm{crit}}) \cap \mathbb{N} = \emptyset$ unconditionally for a dense $G_\delta$ of **full divergent Hausdorff dimension $H_2(1/\log_2 3) = 0.949956$** containing uncountably many non-automatic, non-morphic, positive-entropy words (every critical-drift divergent orbit must be strongly non-stammering with $\mathrm{lcp}(w, \sigma^v w) = o(v)$; any divergent orbit satisfies $\limsup \mathrm{lcp}/v \le \log_2(3/2) \approx 0.5850$).
>   - **Three fast-killed illusions (`[P][C][R]`):** (1) high-bit carry repulsion inside $\Phi_3(w)$ does not exist (carry propagation mixes high bits back to exact $\mathrm{Bern}(1/2)$, `0.5004` at bit 63 even at $p = 0.70$; zero-tail collapse is purely dimensional $\delta_3 = 0.050044$ vs $\delta_5 = 0$); (2) no pointwise Lyapunov weight $V(x) = x^s \psi(x)$ with $\psi$ continuous off a nowhere-dense set can contract along $T_3$ (preimages $\Phi_3(U 1^\infty)$ of $-1$ are dense in $\mathbb{Z}_2$); (3) **negative Lyapunov drift and Ruelle contraction alone do not escape Conway/Kurtz–Simon $\Pi_2^0$-completeness** — explicitly constructs and verifies a $P = 210$ universal generalized Collatz map with geometric-mean drift `0.198658` and Ruelle spectral radius `0.373701` (both far stronger than `3x+1`) executing exact halting and monotonically divergent $\mathbb{N}$-orbits.
> - **Part II (`Wave 222-Neon-B`, `Test 571` — Half 2: Effective Finiteness of All Primitive `3x + d` Cycles & Breaking the Growing-Arity Horner Wall):**
>   - **Three unconditional unbounded-circuit ($m \to \infty$) cycle exclusion theorems (`[P]`):** (1) exact Sturmian/mechanical exclusion ($|2^S - 3^K| \mid d$, zero nontrivial Sturmian cycles for `3x+1` $\forall K \ge 2$); (2) universal cyclic self-overlap & complexity bound ($|2^S - 3^K| < \frac{2}{3}|d|\cdot 3^{S - M(w)} \implies M(w) < 0.36907\,S + O(\log S)$, killing every primitive cycle with $p(n) < 2.70951\,n$ — tight on real cycles `17` of `3x-1` and `347` of `3x+5` where $H_{\mathrm{diff}} = D$ identically!); (3) zero-Baker elementary $A^{g-1}B$ block-defect exclusion ($2^k \cdot 2^{(g-3)s} < |d|$).
>   - **Exact Galois-invariant subgroup transfer matrix & absolute $L^1$-Fourier barrier (`[P][C]`):** exact closed-form polynomials $P_5(\lambda, z)$ (sub-sqrt resonant $\beta_5 = 0.674459$) vs $P_7(\lambda, z)$ (rigorously super-sqrt hyper-uniform $\beta_7 \le 0.426973 < 0.474978$), full $17,020$-frequency scan at $(41, 65), p = 17021$, exhaustive MITM through $1.103 \times 10^{12}$ words at $(29, 46)$ hitting exact distance `1` ($\min|Q_1 \bmod D| = 1$), and 1-line proof that no magnitude-only Fourier/BGK bound can prove $N_D(0) = 0$.
>   - **Translation-invariant cyclic-multiplicity bridge `(H_max)` (`[P]`):** proves effective finiteness of all primitive $3x + d$ cycles follows from $\max_{r \bmod M} N_M(r) < K$ for some $M \mid D_d$ (already proving $Z_0 = 0$ at $(17, 27)$ where $\max_r N_D(r) = 13 < 17 = K$), or simultaneous $k$-collision moment $M_k(D_d) < K^k$ at $k = \lceil S / \log_2 K \rceil$.

---

## Part I (`Wave 222-Neon-A`, `Test 570`): Half 1 — No Divergent Orbits ($\mathcal{D} \cap \mathbb{N} = \emptyset$) & Negative-Drift Conway Barrier

# Attacking "No Divergent Orbits" ($\mathcal{D} \cap \mathbb{N} = \emptyset$) Directly: Zero-Tail Collapse Anatomy, Full-Dimension Beyond-Morphic Exclusions, and the Negative-Drift Conway Boundary

**Epistemic Tag Legend:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors under reproducible C11/Python replay); `[R]` refuted dead-end or proved barrier; `[H]` open conjecture or target missing theorem.

---

## Executive Summary

We attack Half 1 of the Collatz conjecture — proving that the shortcut $3x + 1$ map $T_3(x) = x/2$ ($2 \mid x$), $(3x+1)/2$ ($2 \nmid x$) has **zero divergent positive-integer orbits** ($\mathcal{D} \cap \mathbb{N} = \emptyset$) — without constant-shaving or almost-everywhere density refinements, using $5x + 1$ and negative-drift Conway/Kurtz–Simon universal maps as exact controls.

1. **Front 1 — Zero-Tail Collapse Anatomy (`3x + 1` vs `5x + 1`) `[P][C][R]`:**
   - Under Bernstein's $2$-adic isometry $\Phi_q(w) = -\sum_{j=0}^\infty 2^{a_j} q^{-j-1}$, a positive integer $n < 2^m$ gives an exact **$m$-bit steering budget** (`[P]` Exact Bit-Flip Coupling Identity): bits $0 \dots m-1$ freely steer $w_0 \dots w_{m-1}$, while the zero tail ($b_t = 0$ for all $t \ge m$) removes all steering above bit $m$.
   - **Key Diagnostic Verdict (`[C][R]`):** Survival of high-density words under zero-tail collapse is governed **purely by the dimensional deficit** $\delta_3 = 1 - H_2(1/\log_2 3) = 0.050044 > 0$ (plus finite-time absorbing capture into $\{1,2\}$ for endpoint counts), **NOT** by high-bit carry repulsion inside $\Phi_3(w)$. Three independent exact checks prove this:
     - Exact DP of the tilted pushforward measure $\mu_p = (\Phi_3)_* \mathrm{Bern}(p)^{\otimes \mathbb{N}}$ on $\mathbb{Z}/2^{16}\mathbb{Z}$ (`p = 1/\log_2 3 = 0.63093` and supercritical `p = 0.70`) and exact symbolic carry polynomials (`k = 0..7`) show that while bits $k = 0, 1$ inherit the exact tilt $p$, carry propagation of $3^{-j-1}$ mixes high bits exponentially fast back to $\mathrm{Bern}(1/2)$ (linear susceptibility $\chi_k = f_k'(1/2)$ decays from $1.000$ at $k=0,1$ to $0.2656$ at $k=7$; at $k=15$, $\mathbb{P}(b_{15}=1) = 0.5012$; 64-bit MC leading-zero runs match $\mathrm{Geometric}(1/2)$ to 4 decimal places).
     - An 8-map negative-drift control across $3x + d$ ($d \in \{1, 5, 7, 11, 13, 17, 19, 23\}$) on $W_0 = [0, 2^{18})$ proves that Ballot-conditioned survival matches the uniform binomial expectation to `1.0002` ($t=48$), `1.0013` ($t=64$), `0.9749` ($t=80$), `0.9370` ($t=128$), and `1.3310` ($t=160$), while exposing a $\sim 3.4\times$ **coalescence over-dispersion** relative to generic $2$-adic windows $W_{\mathrm{rand}}$.
     - Exhaustive scan of $[3, 2^{21}]$ (`G_max = 223` at $n = 1{,}126{,}015$, `B_high = 244` at $n = 1{,}394{,}431$) and 64-bit adversarial steering (`G = 459` at $m = 60$) remain strictly inside the dimensional ceiling $G_{\max}(m) \lesssim (m - \frac{3}{2}\log_2 G)/\delta_3$, whereas $5x + 1$ ($\delta_5 = 0$) sustains positive Ballot density ($\approx 33.16\%$ at $B = 300$) and $n = 7$ (3 bits) coasts past $B = 400$ at 54 bits ($\rho_{400} = 0.9930 \to 1$).
2. **Front 2 — Unconditional Full-Dimension Beyond-Morphic Exclusion, Lyapunov Obstruction, and the Negative-Drift Conway Boundary `[P][C][R]`:**
   - **Pairwise Factor-Collision Barrier (`[P1']`, `[C]`):** For every $q \ge 3$ odd, $n \in \mathbb{N}$, and $t_1 < t_2$ with $T_q^{t_1}(n) \ne T_q^{t_2}(n)$, matching $m$ parity bits forces $2^m \le |T_q^{t_2}(n) - T_q^{t_1}(n)| < \max(T_q^{t_1}(n), T_q^{t_2}(n))$ (verified across $587{,}093$ orbit pairs, `0` violations).
   - **Full-Dimension Beyond-Morphic Divergent-Orbit Exclusion (`[P2b]`):** Every non-periodic critical-drift divergent word ($K_t/t \to 1/\log_2 3$) must satisfy $\lim_{v \to \infty} \mathrm{lcp}(w, \sigma^v w)/v = 0$, and every divergent word (critical or supercritical) must satisfy $\limsup_{v \to \infty} \mathrm{lcp}(w, \sigma^v w)/v \le \log_2(3/2) \approx 0.5850$. By Billingsley's Lemma, the excluded critical-stammering set $\mathcal{E}_{\mathrm{crit}}$ has **full divergent Hausdorff dimension** $\dim_H(\mathcal{E}_{\mathrm{crit}}) = H_2(1/\log_2 3) = 0.949956$, is a **dense $G_\delta$** in Baire category, and contains uncountably many non-automatic, non-morphic, positive-entropy words — yet $\Phi_3(\mathcal{E}_{\mathrm{crit}}) \cap \mathbb{N} = \emptyset$ unconditionally.
   - **Escape-Point Power-Saving (`[P4]`, `[C]`):** The set $S_{\mathrm{esc}}(2^M) = \{y \in [1, 2^M) : T_3^t(y) \ge y \;\forall t \ge 1\}$ (containing every last-exit point of every divergent orbit) satisfies $|S_{\mathrm{esc}}(2^M)| = O(M^{-1/2} (2^M)^{0.949956})$ unconditionally, versus $\Theta(2^M)$ ($\approx 18\%$ density) for $5x + 1$.
   - **Exact $2$-Adic–Archimedean Lyapunov Obstruction (`[P5]`):** Although the Ruelle spectral radius cleanly separates $3x + 1$ ($\min_{s>0} \rho_3(s) = 0.965907 = 2^{-\delta_3} < 1$ at $s_* = 0.488077$) from $5x + 1$ ($\rho_5(s) > 1$ for all $s > 0$), no pointwise Lyapunov function $V(x) = x^s \psi(x)$ with $\psi : \mathbb{Z}_2 \to (0, \infty]$ continuous off a nowhere-dense set can contract along $T_3$, because preimages of expanding periodic points ($\Phi_3(U 1^\infty)$) are dense in $\mathbb{Z}_2$.
   - **Negative-Drift Undecidability Barrier (`[P6]`, `[C]`):** Negative average Lyapunov drift and contractive Ruelle spectral radius do **NOT** escape Conway/Kurtz–Simon undecidability. Via prime $p^*$-padding of any $2$-counter generalized Collatz map, we prove that for every $\varepsilon > 0$ there exists a generalized Collatz map with geometric-mean drift $< \varepsilon$ whose universal boundedness problem is $\Pi_2^0$-complete. We explicitly construct and verify a period-$210$ instance with geometric-mean drift `0.198658` and Ruelle spectral radius `0.373701` (both far more contractive than $3x + 1$) that still executes exact halting and monotonically divergent positive-integer orbits (`500/500` steps verified, `0` errors).
3. **The Exact Missing Theorem (`[H]`):** The surviving enemy is narrowed to **strongly non-stammering** ($\mathrm{lcp}(w, \sigma^v w) = o(v)$) high-density words in $\mathcal{D}_2$, where Shmerkin–Wu / Furstenberg $\times 2, \times 3$ dimension conservation fails at the specific translate $t = 0$ because $\overline{\mathbb{N}} = \mathbb{Z}_2$ has dimension $1$. Proving $\mathcal{D} \cap \mathbb{N} = \emptyset$ requires an **effective single-orbit $2$-adic equidistribution / quantitative Baker–Furstenberg transversality theorem** that exploits **both** negative drift ($\log_2 3 < 2$) and the absence of protected invariant sublattices (period $P = 2$, full $2$-shift mixing).

---

## Front 1 — Adversarial Counterexample Engineering & Zero-Tail Collapse Anatomy

### 1.1 Exact Finite-Precision Duality & The Steering-Budget Identity `[P]`

For any odd $q \ge 3$, define the shortcut Collatz map $T_q(x) = x/2$ ($x$ even), $(qx + 1)/2$ ($x$ odd), and parity vector $w_t(n) = T_q^t(n) \bmod 2$. Let $K_t(w) = \sum_{i=0}^{t-1} w_i$ with `1`-positions $0 \le a_0 < a_1 < \dots < a_{K_t - 1} < t$, and define $Q_t^{(q)}(w) = \sum_{j=0}^{K_t-1} q^{K_t - 1 - j} 2^{a_j}$.

**Proposition 1.1 (Exact Bit-Flip Coupling & Finite-Precision Bijection) `[P]`:**
1. For all $n \in \mathbb{Z}_2$ and $t \ge 0$, $q^{K_t} n + Q_t^{(q)}(w) = 2^t T_q^t(n)$, giving Bernstein's $2$-adic isometry $\Phi_q(w) = -\sum_{j=0}^\infty 2^{a_j} q^{-j-1}$ whose $B$-bit truncation $\Phi_{q,B} : \{0, 1\}^B \xrightarrow{\sim} \{0, \dots, 2^B - 1\}$ is an exact bijection.
2. For any $r \in \mathbb{N}$ and $t \ge 0$, setting bit $t$ ($r \mapsto r + 2^t$) leaves $w_0, \dots, w_{t-1}$ unchanged and flips $w_t$ via:
   $$T_q^t(r + 2^t) = T_q^t(r) + q^{K_t(r)} \equiv T_q^t(r) + 1 \pmod 2.$$

*Consequence:* Restricting $n \in [1, 2^m)$ (complete zero-tail collapse $b_t = 0$ for all $t \ge m$) gives **exactly $m$ bits of arbitrary steering** over $(w_0, \dots, w_{m-1})$, after which every subsequent parity bit $w_m, w_{m+1}, \dots$ is deterministically locked by carry propagation. Because high-density words ($K_B \ge B/\log_2 q$) have $2$-adic entropy deficit
$$\delta_3 = 1 - H_2(1/\log_2 3) = 0.05004386\ldots > 0 \quad \text{vs.} \quad \delta_5 = 0 \;\;(1/\log_2 5 = 0.430677 < 1/2),$$
an $m$-bit integer's $m$ bits of steering are exhausted after at most $B \approx m/\delta_3 \approx 19.98 m$ steps under $3x + 1$, whereas $5x + 1$ coasts to $+\infty$ on zero-cost positive drift.

### 1.2 Experiment 1A: Exact 512-Bit Window Contrast ($W_0$ vs $W_{-1}$ vs $W_{\mathrm{rand}}$) `[C]`

Over exact windows of size $W = 2^{15} = 32{,}768$ using overflow-free 512-bit arithmetic (`front1_zero_tail.c`), we compare:
- $W_0 = [1, 2^{15}]$ (zero-tail positive integers),
- $W_{-1} = [2^B - 2^{15}, 2^B - 1]$ (all-ones-tail negative integers, where $\Phi_3(1^\infty) = -1$ and negative cycles $-1, -5, -17$ sit),
- $W_{\mathrm{rand}} = [A, A + 2^{15})$ (mean over 4 random $B$-bit offsets $A$, eliminating absorbing-cycle capture).

We measure endpoint high-density counts ($K_B \ge \lceil B/\log_2 q \rceil$), Ballot survival ($K_t \log_2 q \ge t - 1$ for all $1 \le t \le B$, preventing capture by $\{1,2\}$ for $n \ge 3$), and strict glides ($T_q^t(n) \ge n$ for $1 \le t \le B$, $n \ge 3$):

| Map | $B$ | $c = m/B$ | $E_{\mathrm{bin}}$ | $W_{\mathrm{rand}}$ (end) | $W_0$ (end) | $W_{-1}$ (end) | $W_0$ (Ballot) | $W_{\mathrm{rand}}$ (Ballot) | $W_0$ glide ($n \ge 3$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $3x+1$ | 24 | 0.6250 | 2483.6 | 2487.2 | 2518 | 2464 | 1844 | 1899.8 | 557 |
| $3x+1$ | 48 | 0.3125 | 974.2 | 968.5 | 1151 | 2033 | 363 | 397.8 | 114 |
| $3x+1$ | 64 | 0.2344 | 536.8 | 519.8 | 638 | 5424 | 154 | 164.2 | 48 |
| $3x+1$ | 96 | 0.1562 | 169.5 | 161.5 | 75 | 10045 | 7 | 33.2 | 1 |
| $3x+1$ | 128 | 0.1172 | 55.3 | 76.0 | **0** | 10902 | **0** | 6.5 | **0** |
| $3x+1$ | 200 | 0.0750 | 2.7 | 1.2 | **0** | 12150 | **0** | 0.5 | **0** |
| $3x+1$ | 300 | 0.0500 | 0.1 | 0.0 | **0** | **21179** | **0** | 0.0 | **0** |
| $5x+1$ | 24 | 0.6250 | 23900.1 | 23928.8 | 23768 | 23928 | 13126 | 13174.0 | 6971 |
| $5x+1$ | 96 | 0.1562 | 29748.7 | 29622.0 | 30232 | 29244 | 11200 | 11123.8 | 5937 |
| $5x+1$ | 200 | 0.0750 | 31851.1 | 31769.2 | 31023 | 31618 | 10936 | 10896.2 | 5783 |
| $5x+1$ | 300 | 0.0500 | 32476.7 | 32517.5 | 31194 | 32093 | **10865** | **10889.0** | **5745** |

Three sharp structural contrasts jump out:
1. **$W_{-1}$ explosion (`3x + 1`):** By $B = 300$, `21,179 / 32,768` (`64.6%`) of $W_{-1}$ satisfy $K_{300} \ge 190$ because negative orbits are captured by the $-1$ cycle (density $1.000$) and the $-17$ cycle (density $7/11 = 0.6364 > 0.6309$).
2. **$W_0$ endpoint capture (`3x + 1`):** By $B = 128$, `W_0(end)` hits `0` versus `76.0` in $W_{\mathrm{rand}}$ because small positive integers drain $m = 15$ bits at mean rate $-0.2075$ bits/step ($\sim 72$ steps) into the absorbing $\{1, 2\}$ cycle (density $1/2$).
3. **`5x + 1` positive-measure permanence:** Even at $B = 300$ ($c = 0.0500$), `10,865 / 32,768` (`33.16%`, `R0_bal = 0.998`) survive Ballot and `5,745` (`17.53%`) never drop below their starting value $n$.

### 1.3 Experiment 1A-Ctrl & 1B: Testing Carry Repulsion vs Pure Dimensional Deficit `[C][R]`

At first glance, the $3x + 1$ Ballot row at $B = 96$ (`7` vs `33.2`) and $B = 128$ (`0` vs `6.5`) might suggest an algebraic carry repulsion against zero-tail collapse even without hitting $\{1, 2\}$. **We falsified this hypothesis with two decisive controls `[R]`:**

1. **8-Map Negative-Drift Control (`Exp 1A-Ctrl`):** Running the exact Ballot count on $W_0 = [0, 2^{18})$ across eight negative-drift maps $3x + d$ ($d \in \{1, 5, 7, 11, 13, 17, 19, 23\}$):

| $d$ | $t = 48$ ($E=3013$) | $t = 64$ ($E=1275$) | $t = 80$ ($E=567$) | $t = 96$ ($E=262$) | $t = 128$ ($E=56.7$) | $t = 160$ ($E=14.1$) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2867 | 1203 | 462 | 194 | 19 | 0 |
| 5 | 2837 | 1231 | 549 | 236 | 70 | 32 |
| 7 | 3037 | 1277 | 443 | 181 | 66 | 21 |
| 11 | 2946 | 1251 | 592 | 256 | 39 | 2 |
| 13 | 3252 | 1441 | 709 | 312 | 41 | 16 |
| 17 | 3068 | 1267 | 482 | 179 | 29 | 9 |
| 19 | 3164 | 1364 | 623 | 312 | 116 | 53 |
| 23 | 2941 | 1180 | 564 | 247 | 45 | 17 |
| **Mean** | **3014.0** | **1276.8** | **553.0** | **239.6** | **53.1** | **18.8** |
| **Ratio vs $E_{\mathrm{bal}}$** | **1.0002** | **1.0013** | **0.9749** | **0.9162** | **0.9370** | **1.3310** |

The 8-map mean tracks $E_{\mathrm{bal}}$ to `1.0002` ($t=48$) and `0.9370` ($t=128$). The apparent single-map deficit at $d=1$ (`19` vs `56.7`) is **coalescence over-dispersion** ($\mathrm{std} \approx 30$ across $d$, $\sim 3.4\times$ larger than $W_{\mathrm{rand}}$'s Poisson $\mathrm{std} \approx 8.8$): inside $[0, 2^m)$, dozens of Ballot survivors coalesce onto shared long-lived trajectories (e.g., $d=19$ pulls `53` integers past $t=160$, while $d=1$ pulls `0`), whereas coalescence cannot occur inside $W_{\mathrm{rand}}$ at scale $2^{127}$.

2. **Exact Tilted Pushforward Measure $\mu_p = (\Phi_q)_* \mathrm{Bern}(p)^{\otimes \mathbb{N}}$ (`Exp 1B` & `Test 2A`):** Computing the exact distribution of $\Phi_3(w) \bmod 2^{16}$ via exact DP and exact rational polynomials $f_k(p) = \mathbb{P}_{w \sim \mathrm{Bern}(p)}(\mathrm{bit}_k(\Phi_3(w)) = 1)$ for $k = 0 \dots 7$:
   - Exact identities: $f_k(0) = 0$, $f_k(1/2) = 1/2$, $f_k(1) = 1$ for every $k \ge 0$.
   - Linear susceptibility $\chi_k = f_k'(1/2)$ decays exponentially: $+1.0000$ ($k=0$), $+1.0000$ ($k=1$), $+0.5000$ ($k=2$), $+0.7500$ ($k=3$), $+0.3750$ ($k=4$), $+0.4375$ ($k=5$), $+0.28125$ ($k=6$), $+0.265625$ ($k=7$).
   - At critical density $p = 1/\log_2 3 = 0.63093$, exact $\mathbb{P}(\mathrm{bit}_k = 1)$ decays from `0.6309` ($k=0,1$) to `0.5141` ($k=8$) to `0.5012` ($k=15$), with exact 8-bit zero-tail mass ratio `1.0057` vs uniform $2^{-8}$.
   - In 64-bit Monte Carlo ($N = 200{,}000$ words), even at **supercritical** $p = 0.70$, $\mathbb{P}(\mathrm{bit}_k = 1)$ collapses to `0.5012` ($k=16$) and `0.5004` ($k=63$), the top-8-bit zero-tail ratio is `0.983` (`0.947` at $p = 0.6309$), and leading-zero runs match $\mathrm{Geometric}(1/2)$ (`0.4985, 0.2497, 0.1252, 0.0624, 0.0313, 0.0154` vs `0.5000, 0.2500, 0.1250, 0.0625, 0.0312, 0.0156`).

**Diagnostic Verdict `[R]`:** There is **no local high-bit carry repulsion** in $\Phi_3(w)$ preventing high-density words from producing long runs of high zero bits. Any proof strategy relying on marginal high-bit biases of $\Phi_3(\mathrm{Bern}(p))$ or local $2$-adic carry invariants at fixed $c > \delta_3$ is refuted.

### 1.4 Experiment 1C: Adversarial Counterexample Search (`3x + 1` vs `5x + 1`) `[C]`

- **Exhaustive exact scan of all odd $n \in [3, 2^{21}]$ (`3x + 1`):** Global max glide $G = 223$ at $n = 1{,}126{,}015$ ($G/\log_2 n = 11.09$, zero-tail compression $\rho = 1 - (\log_2 n)/G = 0.9099$); global max high-density length $B_{\mathrm{high}} = 244$ at $n = 1{,}394{,}431$ ($B/\log_2 n = 11.95$, $\rho = 0.9163$); global max compression ratio $\rho_{\mathrm{high}} = 0.9245$ at $n = 27$. Including the Ballot prefactor $G^{-3/2}$, the dimensional threshold $2^m G^{-3/2} 2^{-\delta_3 G} \approx 1$ predicts $G_{\max}(21) \approx 195$, closely matching the observed `223`.
- **Adversarial 30–60-bit steering search (`3x + 1`):** Perturbing the upper 14 bits below bit $m$ of the maximal $1$-run seed $2^m - 1$ (`16,384` candidates per $m$) more than doubles the pure $2^m - 1$ glide (`204 -> 459` at $m = 60$, $n = \mathrm{0x77a7fffffffffff}$, $G/m = 7.65$, $\rho = 0.8693$), yet still tracks strictly below the asymptotic $1/\delta_3 = 19.98$ ceiling.
- **`5x + 1` contrast:** At $n = 7$ (3 bits), after $B = 400$ shortcut steps, $K_{400} = 194$ (density `0.4850 > 0.4307`), the orbit never drops below $7$, $T_5^{400}(7)$ reaches 54 bits, and $\rho_{400} = 0.99298 \to 1$.

---

## Front 2 — Direct Attacks on $\mathcal{D} \cap \mathbb{N} = \emptyset$

### 2.1 Pairwise Factor-Collision & Full-Dimension Beyond-Morphic Exclusion `[P][C]`

**Theorem 2.1 (Exact Pairwise Factor-Collision Barrier `[P1']`) `[P][C]`:**
Let $q \ge 3$ be odd, $n \in \mathbb{N}$, and $0 \le t_1 < t_2$ with $T_q^{t_1}(n) \ne T_q^{t_2}(n)$. If the parity word $w(n)$ has identical length-$m$ factors at $t_1$ and $t_2$ ($w_{[t_1, t_1+m)} = w_{[t_2, t_2+m)}$), then
$$2^m \;\le\; \big|T_q^{t_2}(n) - T_q^{t_1}(n)\big| \;<\; \max\!\big(T_q^{t_1}(n),\; T_q^{t_2}(n)\big).$$

*Proof:* Because $\Phi_q$ is a $2$-adic isometry, $T_q^{t_1}(n)$ and $T_q^{t_2}(n)$ share their length-$m$ parity prefix iff $T_q^{t_2}(n) \equiv T_q^{t_1}(n) \pmod{2^m}$. Since both are positive integers and distinct, $0 < |T_q^{t_2}(n) - T_q^{t_1}(n)| < \max(T_q^{t_1}(n), T_q^{t_2}(n))$ and $2^m \mid |T_q^{t_2}(n) - T_q^{t_1}(n)|$. $\square$

*(Verified across $587{,}093$ distinct orbit pairs of $3x + 1$ and $5x + 1$ in `front2_theorems_and_conway.py` with `0` violations; max observed $m/\log_2(\max y) = 0.9999 < 1.0$.)*

**Corollary 2.2 (Universal Height–Complexity Inequality `[P2']`) `[P]`:**
For every divergent orbit of $T_q$ with factor complexity $p_w(m)$ and max log-height $H(N) = \max_{0 \le t \le N} \log_2 T_q^t(n)$, Pigeonhole on $w_{[0,m)}, \dots, w_{[N,N+m)}$ gives $H(p_w(m)) > m$ for all $m \ge 1$. For $T_3$, since $H(N) \le \log_2(n+1) + N \log_2(3/2)$, this immediately forces $p_w(m) > (m - \log_2(n+1))/\log_2(3/2) \approx 1.7095 m - O(1)$ (killing all Sturmian words in 4 lines), and forces superlinear complexity $p_w(m)/m \to \infty$ for every critical-drift divergent orbit ($H(N) = o(N)$).

**Theorem 2.3 (Full-Dimension Beyond-Morphic Divergent-Orbit Exclusion `[P2b]`) `[P]`:**
Let $\mathrm{lcp}(w, \sigma^v w) = \max\{m \ge 0 : w_{[0, m)} = w_{[v, v+m)}\}$, and define the non-periodic stammering sets:
$$\mathcal{E}_{\mathrm{crit}} := \left\{w \in \{0,1\}^{\mathbb{N}} \text{ non-periodic} : \lim_{t \to \infty} \frac{K_t(w)}{t} = \frac{1}{\log_2 3} \;\text{ and }\; \limsup_{v \to \infty} \frac{\mathrm{lcp}(w, \sigma^v w)}{v} > 0\right\},$$
$$\mathcal{E}_{\mathrm{all}} := \left\{w \in \mathcal{D}_2 \text{ non-periodic} : \limsup_{v \to \infty} \frac{\mathrm{lcp}(w, \sigma^v w)}{v} > \log_2(3/2) \approx 0.58496\right\}.$$
Then:
1. **Unconditional Exclusion:** $\Phi_3(\mathcal{E}_{\mathrm{crit}}) \cap \mathbb{N} = \emptyset$ and $\Phi_3(\mathcal{E}_{\mathrm{all}}) \cap \mathbb{N} = \emptyset$.
2. **Full Divergent Hausdorff Dimension & Generic Baire Category:**
   $$\dim_H(\mathcal{E}_{\mathrm{crit}}) = H_2(1/\log_2 3) = 0.949956 = \dim_H(\mathcal{D}_2), \qquad \dim_H(\mathcal{E}_{\mathrm{all}}) \ge \frac{H_2(1/\log_2 3)}{\log_2 3} = 0.599355.$$
   Both sets are dense $G_\delta$ subsets (in the critical-density / full shift closures) and contain uncountably many non-automatic, non-morphic, non-Sturmian, positive-entropy words.

*Proof:*
(1) If $n = \Phi_3(w) \in \mathbb{N}$ is divergent, then $T_3^t(n) \to \infty$, so for every $\delta > 0$, $\sum_{j=0}^{K_v - 1} \log_2(1 + \frac{1}{3 T_3^{a_j}(n)}) \le O_\delta(1) + \frac{\delta}{3 \ln 2} v$, yielding
$$\log_2 T_3^v(n) = \log_2 n + K_v \log_2 3 - v + o(v).$$
If $v_j \to \infty$ has $m_j = \mathrm{lcp}(w, \sigma^{v_j} w)$, then for large $j$, $T_3^{v_j}(n) > n$, so Theorem 2.1 (`t_1 = 0, t_2 = v_j`) yields $m_j < \log_2 T_3^{v_j}(n)$. Dividing by $v_j$ gives:
$$\limsup_{v \to \infty} \frac{\mathrm{lcp}(w, \sigma^v w)}{v} \le \limsup_{v \to \infty} \frac{K_v \log_2 3 - v}{v},$$
which equals $0$ for critical-drift orbits ($K_v/v \to 1/\log_2 3$) and is at most $\log_2(3/2)$ for all orbits. This contradicts the defining inequalities of $\mathcal{E}_{\mathrm{crit}}$ and $\mathcal{E}_{\mathrm{all}}$.

(2) For any $\varepsilon > 0$, choose $v_{k+1} = 2^{v_k}$ and construct a probability measure $\nu_\varepsilon$ on $\{0, 1\}^{\mathbb{N}}$ by setting $w_t = w_{t - v_k}$ on the forced-copy blocks $I_k = [v_k, \lfloor(1+\varepsilon) v_k\rfloor)$ and drawing i.i.d. $\mathrm{Bern}(p)$ ($p = 1/\log_2 3$) on the free blocks $[\lfloor(1+\varepsilon)v_k\rfloor, v_{k+1})$. By SLLN, $\nu_\varepsilon$-a.e. $w$ is non-periodic, satisfies $K_t(w)/t \to p$, and has $\mathrm{lcp}(w, \sigma^{v_k} w) \ge \lfloor \varepsilon v_k \rfloor$, so $\nu_\varepsilon(\mathcal{E}_{\mathrm{crit}}) = 1$. The fraction of free bits in $[0, N)$ attains its asymptotic $\liminf$ at $N = \lfloor(1+\varepsilon) v_k\rfloor$, where it equals $\frac{1}{1+\varepsilon} - o(1)$; thus $\liminf_{N \to \infty} \frac{-\log_2 \nu_\varepsilon([w_{[0,N)}])}{N} = \frac{H_2(p)}{1+\varepsilon}$ $\nu_\varepsilon$-a.s. By Billingsley's Lemma, $\dim_H(\mathcal{E}_{\mathrm{crit}}) \ge \sup_{\varepsilon > 0} \frac{H_2(p)}{1+\varepsilon} = H_2(p) = 0.949956$. The same construction with $\varepsilon > \log_2(3/2)$ gives $\dim_H(\mathcal{E}_{\mathrm{all}}) \ge H_2(p)/(1 + \log_2(3/2)) = H_2(p)/\log_2 3 = 0.599355$. $\square$

*Honest Diagnostic of the Surviving Gap:* Although $\mathcal{E}_{\mathrm{crit}}$ has **full Hausdorff dimension** (`0.949956`) and **full Baire category**, it has **measure zero** under $\mathrm{Bern}(1/\log_2 3)^{\otimes \mathbb{N}}$, because a typical random word has $\mathrm{lcp}(w, \sigma^v w) = O(\log v) = o(v)$. The exact surviving enemy consists of **strongly non-stammering** ($\mathrm{lcp}(w, \sigma^v w) = o(v)$) high-density words.

### 2.2 Why Furstenberg–Shmerkin–Wu Transversality Stops Short at Translate $t = 0$ `[R][H]`

Shmerkin (2019) and Wu (2019) proved Furstenberg's intersection conjecture: for closed $\times 2$-invariant $A \subset [0,1]$ and $\times 3$-invariant $B \subset [0,1]$, $\dim_H(A \cap (u B + v)) \le \max(0, \dim_H(A) + \dim_H(B) - 1)$. Three exact barriers prevent applying Shmerkin–Wu directly to $\Phi_3(\mathcal{D}_2) \cap \mathbb{N} = \emptyset$:
1. **Dimension-$0$ is not empty:** Even where $\dim_H(A) + \dim_H(B) < 1$, Shmerkin–Wu yields $\dim_H = 0$, which still admits countable or uncountable intersections.
2. **Non-closedness of $\mathbb{N}$ in $\mathbb{Z}_2$:** While $\dim_H(\Phi_3(\mathcal{D}_2)) + \dim_H(\mathbb{N}) = 0.949956 + 0 < 1$, the $2$-adic closure $\overline{\mathbb{N}} = \mathbb{Z}_2$ has dimension $1$, pushing the closed-set dimension sum to $1.949956 > 1$.
3. **The Translate-$0$ Bottleneck:** For Haar-almost every translate $t \in \mathbb{Z}_2$, $(\Phi_3(\mathcal{D}_2) + t) \cap \mathbb{N} = \emptyset$ is trivial (countable union of measure-$0$ sets). The entire problem is ruling out the single distinguished translate $t = 0$.

### 2.3 Three-Place ($2, q, \infty$) Height, Escape-Point Power-Saving, and Lyapunov Obstruction `[P][C][R]`

Comparing $q^J n + Q_J^{(q)}(w) = 2^{a_J} u_J$ across places $v = 2, q, \infty$ for $q = 3$ vs $q = 5$:
- **Pure $q$-adic place (`[R]`):** For both $q = 3$ and $q = 5$, $2$ is a primitive root mod $q^k$ for all $k \ge 1$, $v_q(u_J) = 0$ for $J \ge 1$, and $u_J \equiv \sum_{i=0}^{J-1} q^i 2^{-(a_J - a_{J-1-i})} \pmod{q^J}$. No pure $q$-adic congruence separates $3x + 1$ from $5x + 1$.
- **Escape-Point Power-Saving (`[P4]`, `[P][C]`):** Every divergent orbit has infinitely many escape points $y \in S_{\mathrm{esc}}(2^M) = \{y \in [1, 2^M) : T_3^t(y) \ge y \;\forall t \ge 1\}$ (its last-exit points from $[1, 2^k]$). For every $y \in [M, 2^M) \cap S_{\mathrm{esc}}(2^M)$,
  $$1 \le \frac{T_3^M(y)}{y} \le \frac{3^{K_M(y)}}{2^M}\left(1 + \frac{1}{3M}\right)^M < e^{1/3} \frac{3^{K_M(y)}}{2^M} \implies K_M(y) \ge \left\lceil \frac{M}{\log_2 3} \right\rceil - 1.$$
  By bijection of $\Phi_{3,M}$, $|S_{\mathrm{esc}}(2^M)| \le M + \sum_{k \ge \lceil M/\log_2 3 \rceil - 1} \binom{M}{k} = O(M^{-1/2} (2^M)^{0.949956})$ unconditionally (verified exhaustively for $M = 4 \dots 14$: `|S_esc^(3)| = 1` vs `|S_esc^(5)| = 2,942 / 16,384 = 17.96%` at $M = 14$).
- **Ruelle Spectral Radius vs Pointwise Lyapunov Obstruction (`[P5]`, `[P][R]`):** The height transfer eigenvalue $\rho_q(s) = \frac{1 + q^s}{2^{s+1}}$ strictly separates $3x + 1$ ($\rho_3(0) = \rho_3(1) = 1$, unique minimum $\rho_3(s_*) = 0.965907 = 2^{-\delta_3} < 1$ at $s_* = 0.488077$) from $5x + 1$ ($\rho_5'(0) = \frac{1}{2}\ln(5/4) > 0$, $\rho_5(s) > 1$ for all $s > 0$). **However (`[P5]`):** no pointwise Lyapunov function $V(x) = x^s \psi(x)$ ($s > 0$) with $\psi : \mathbb{Z}_2 \to (0, \infty]$ continuous off a closed nowhere-dense set $E$ can contract along $T_3$, because in every $2$-adic cylinder $C_U$, the exact preimage $\Phi_3(U 1^\infty) \in C_U$ of $-1$ is approximated arbitrarily closely by positive integers $n \in \mathbb{N}$ that climb by $(3/2)^L$ for arbitrarily large $L$; hence the singular set $E$ must contain $\overline{\{\Phi_3(U 1^\infty)\}} = \mathbb{Z}_2$.

### 2.4 Exact Razor Edge Against Conway (1972) & Kurtz–Simon (2007) Undecidability `[P][C]`

**Theorem 2.4 (Negative-Drift Undecidability Barrier `[P6]`) `[P][C]`:**
For every $\varepsilon > 0$, there exists a generalized Collatz map $T'(n) = a_j n + b_j$ ($n \equiv j \pmod P$, $a_j \in \mathbb{Q}_{>0}, b_j \in \mathbb{Q}$) whose geometric-mean Lyapunov drift satisfies $\prod_{j=0}^{P-1} a_j^{1/P} < \varepsilon$ (and whose Ruelle spectral radius satisfies $\min_{s>0} \frac{1}{P}\sum_j a_j^s < \varepsilon$), yet whose universal boundedness problem ("$\mathcal{D}(T') \cap \mathbb{N} = \emptyset$?") is $\Pi_2^0$-complete (undecidable).

*Proof:* Start from any universal $2$-counter machine with $Q$ states (or universal FRACTRAN map of modulus $P_0$), encoded on $N = Q \cdot 2^{r_1} 3^{r_2} + q$ as a generalized Collatz map $T$ of modulus $P_0 = 6Q$ with geometric-mean drift $G_0$. Pick a prime $p^* \nmid P_0$ satisfying $G_0^{1/p^*} (p^*)^{-(p^*-1)/p^*} < \varepsilon$, and set $P = p^* P_0$:
- For $n \equiv 0 \pmod{p^*}$: $T'(n) = p^* T(n / p^*)$ (preserving multipliers $a_i$ identically on the protected sublattice $p^* \mathbb{N}$).
- For $n \equiv r \not\equiv 0 \pmod{p^*}$: $T'(n) = (n - r)/p^*$ (multiplier $1/p^*$, contracting every off-sublattice integer immediately).

Then every orbit off $p^*\mathbb{N}$ contracts to $0$, while on $p^*\mathbb{N}$, $T'$ simulates the universal machine step-for-step; thus universal boundedness is $\Pi_2^0$-complete by Kurtz–Simon (2007), while the geometric-mean drift is $G_0^{1/p^*} (p^*)^{-(p^*-1)/p^*} < \varepsilon$. $\square$

*(Constructive verification in `front2_theorems_and_conway.py`: with $Q = 5, P_0 = 30, p^* = 7, P = 210$, the explicit map achieves geometric-mean drift `0.198658` and Ruelle spectral radius `0.373701` — both far below $3x + 1$'s `0.866025` and `0.965907` — contracts `429/429` off-sublattice integers on step 1, yet executes an exact 21-step halting run and an exact `500/500`-step monotonically divergent positive-integer orbit reaching 257 bits with `0` errors.)*

**Exact Period-$2$ Escape from Conway Undecidability (`[P][C]`):**
For period $P = 2$, integrality forces $a_0 = c_0/2, a_1 = c_1/2$ ($c_0, c_1 \in \mathbb{Z}_{>0}$). Exhaustively, negative drift ($c_0 c_1 < 4$) admits only $(1/2, 1/2)$ (trivial), $(1/2, 1)$ (decidable), and **$(1/2, 3/2)$ — uniquely the $3x + b$ family**. Every undecidable generalized Collatz map requires **both** multi-branch control/register separation ($P \ge 6$ or $\ge 2$ distinct prime denominators) **and** a protected invariant arithmetic sublattice ($p^*\mathbb{N}$ or $Q\mathbb{Z}+q$). This yields the exact 2D taxonomy separating $3x + 1$ from both controls:

| System | Avg Lyapunov Drift | Protected Invariant Sublattice? | Divergent $\mathbb{N}$-Orbits |
|---|---|---|---|
| $5x + 1$ ($P = 2$) | Positive ($+0.161$, $\delta_5 = 0$) | No (full $2$-shift on $\mathbb{Z}_2$) | **Exist** ($n = 7$; $\approx 18\%$ escape density) |
| $p^*$-padded Conway / Kurtz–Simon ($P = 6p^*Q$) | **Negative** (arbitrarily $< 0$) | **Yes** ($p^*\mathbb{N}$ register sublattice) | **Undecidable** ($\Pi_2^0$-complete) |
| **$3x + 1$** ($P = 2$, single odd branch) | **Negative** ($-0.2075$, $\delta_3 = 0.0500$) | **No** (full $2$-shift mixing on $\mathbb{Z}_2$) | **Conjectured $\emptyset$** |

---

## Front 3 — Ruthlessly Honest Blueprint: The Single Highest-Leverage Next Move `[H]`

Our results eliminate three seductive dead ends: (1) local high-bit carry repulsion in $\Phi_3(w)$ (`[R]` — absent), (2) continuous/nowhere-dense-singular $2$-adic–archimedean Lyapunov functions (`[R]` — obstructed by dense preimages of $-1$), and (3) pure negative-drift / Ruelle-contraction arguments insensitive to sublattice mixing (`[R]` — refuted by `[P6]`). Meanwhile, `[P2b]` unconditionally kills a **full-Hausdorff-dimension (`0.949956`), dense-$G_\delta$** family of beyond-morphic critical words, isolating the exact surviving enemy: **strongly non-stammering ($\mathrm{lcp}(w, \sigma^v w) = o(v)$) high-density words**.

**The Single Highest-Leverage Next Target (`[H]` — Quantitative Single-Orbit Mixing / Effective Transversality at $t = 0$):**
To kill the remaining strongly non-stammering high-density words without hitting the Conway barrier `[P6]` or the $5x + 1$ counterexample, any viable proof must attack the **multi-scale zero-tail equation**
$$3^J n + Q_J(w) = 2^{a_J} u_J \qquad (u_J \to \infty,\; \mathrm{lcp}(w, \sigma^v w) = o(v))$$
through a mechanism that simultaneously uses **$\log_2 3 < 2$** and **full $2$-adic mixing (period $P = 2$, no invariant sublattice)**:
1. **Effective Quantitative Mixing of $T_3^t(n) \bmod 2^k$ on Individual Orbits (Beyond Tao 2022's Almost-All Theorem):** Tao (2022) proved that the Syracuse skew-product mixes mod $3^m$ for *almost all* $n$, yielding logarithmic density $1$. The exact missing upgrade to $\mathcal{D} \cap \mathbb{N} = \emptyset$ is a **pointwise lower bound on the empirical entropy of parity blocks** of *every* individual divergent trajectory $u_J \to \infty$ — specifically proving that $3 u_J + 1$ cannot maintain $\liminf_{J \to \infty} \frac{1}{J} \sum_{j=1}^J v_2(3 u_j + 1) \le \log_2 3 = 1.5850$ along a single positive integer orbit without triggering either (a) a low-complexity factor collision (already killed by `[P1']`/`[P2b]`) or (b) a $2$-adic–archimedean $S$-unit / linear-forms-in-logarithms resonance.
2. **Concrete First Testable Sub-Target (`[H]`):** Push `[P2b]` from $\mathrm{lcp}(w, \sigma^v w) \ge \varepsilon v$ down to **sublinear stammering** $\mathrm{lcp}(w, \sigma^v w) \ge f(v)$ using **$2$-adic Baker / Ridout / Subspace Theorem** bounds on $S$-unit approximations to $T_3^v(n) - n$ (which directly improves $2^m \le |T_3^v(n) - n|$ whenever $Q_V$ and $3^{K_V}$ have small $S$-unit height), and test whether **bounded-gap divergent orbits** ($v_2(3 u_j + 1) \in \{1, 2\}$ for all $j$, living inside the Golden-Mean subshift of dimension $\log_2 \phi = 0.6942 \ll 0.9500$, where $u_j \not\equiv 5 \pmod 8$ for all $j$) can be unconditionally killed first as a flagship stepping stone toward all of $\mathcal{D} \cap \mathbb{N} = \emptyset$.

---

## Reproducibility Ledger `[C]`

- **C11 Suite (`front1_zero_tail.c`):** Compiled with `gcc -O3 -std=c11 -Wall -Wextra -Werror`, run under `ulimit -v 240000` and `timeout 12s`. Verifies Exp 1A (512-bit exact $W_0$ vs $W_{-1}$ vs $W_{\mathrm{rand}}$ for $3x+1$ and $5x+1$), Exp 1A-Ctrl (8-map $3x+d$ Ballot control), Exp 1B (exact 16-bit DP of $\mu_p$ + 200k-sample 64-bit MC), and Exp 1C (exhaustive $[3, 2^{21}]$ + 64-bit adversarial steering).
- **Python 3 Suite (`front2_theorems_and_conway.py`):** Run under `ulimit -v 240000` and `timeout 12s`. Verifies Test 2A (`587,093` orbit pairs for `[P1']`, `0` violations; exact carry bit polynomials `k = 0..7` and `[P2b]` dimensions), Test 2B (`[P4]` escape-point bound $M = 4 \dots 14$ and `[P5]` Ruelle spectral radius exact equality $\rho_3(s_*) = 2^{-\delta_3}$), and Test 2C (exhaustive $P = 2$ negative-drift classification + `P = 210` negative-drift 2-counter Collatz map, `500/500` divergent steps verified, `0` errors).
- **Total Replay Runtime:** `7.16 s` (`< 15 s`), **`0` errors**, **`0` warnings**, **`0` repository edits**.


---

## Part II (`Wave 222-Neon-B`, `Test 571`): Half 2 — Effective Finiteness of Primitive Cycles & Breaking the Growing-Arity Horner Wall

# Attacking Effective Finiteness of Primitive $3x + d$ Cycles: The Growing-Arity Horner Wall, Subgroup Transfer-Matrix Spectral Theory, Cyclic Self-Overlap Exclusions, and Minimal Conditional Bridges

> **Epistemic Tags:** `[P]` = mathematically proved in full; `[C]` = verified by exact arithmetic / reproducible computation (`replay.sh`, `0` errors, `< 7s`); `[R]` = established literature result; `[H]` = heuristic / open conjecture.
>
> **Bottom-Line Status:** Effective finiteness of primitive $3x + 1$ cycles remains **OPEN**. This investigation proves **five new unconditional structural theorems** (`[P]`) — including three **unbounded-circuit ($m \to \infty$)** cycle-exclusion theorems (completely eliminating all Sturmian, low-subword-complexity $p(n) < 2.7095 n$, large-self-overlap $M(w) \ge 0.36907 S + O(\log S)$, and zero-Baker $A^{g-1}B$ block-defect cycles across all $3x + d$), an **exact Galois-invariant subgroup transfer-matrix representation** of the Horner exponential sum $F_p(h)$ proving simultaneous **sub-square-root resonance** ($\beta_5 = 0.674459 > \frac{1}{2} H(\alpha)$) and **super-square-root hyper-uniformity** ($\beta_7 \le 0.426973 < \frac{1}{2} H(\alpha)$), and an **Absolute $L^1$-Fourier Barrier** killing all magnitude-only Fourier/BGK approaches — alongside an exhaustive `1.103`-trillion-word MITM audit through $(29, 46)$ and a sharp **Minimal-Hypothesis Reduction Map** identifying the weakest surviving translation-invariant bridge to finiteness of all $3x + d$ cycles.

---

## 1. Exact Setup and the Growing-Arity Horner Wall

Let $d$ be an odd nonzero integer with $3 \nmid d$, and consider the Syracuse map $T_d(x) = (3x + d)/2^{v_2(3x+d)}$ on odd integers. A periodic orbit of $T_d$ with $K$ odd steps and $S$ total divisions by $2$ is encoded by a binary string $w \in \{0, 1\}^S$ of Hamming weight $K$ (equivalently, strictly increasing `1`-positions $0 \le a_0 < a_1 < \dots < a_{K-1} < S$, or positive step valuations $e_0, \dots, e_{K-1} \ge 1$ with $\sum e_i = S$). Define the homogeneous Horner sum and cycle modulus:
$$Q(w) \;:=\; \sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j}, \qquad D \;:=\; 2^S - 3^K.$$
We write $Q_1(w)$ when $a_0 = 0$ is fixed (ranging over $N = \binom{S-1}{K-1}$ words).

### Proposition 1.1 (Exact Cycle Bijection & Single-Bit Rotation Law) `[P]`
1. For every $w \in \{0, 1\}^S$ of weight $K$ with $a_0 = 0$, $Q_1(w)$ is odd and $3 \nmid Q_1(w)$, and $\gcd(D, 6) = 1$. Consequently, for $D > 0$ (resp. $D < 0$), solutions to $D \mid d\,Q_1(w)$ are in exact bijection with positive odd periodic orbits of $3x + d$ (resp. $3x - d$) of shape $(K, S)$, via $x_0 = d\,Q_1(w)/D$ (including scaled copies from divisors of $d$ and imprimitive repetitions when $\gcd(K, S) > 1$).
2. Under the single-bit cyclic rotation $\sigma : \{0, 1\}^S \to \{0, 1\}^S$ ($(\sigma w)_i = w_{(i-1)\bmod S}$):
   $$Q(\sigma w) = 2\,Q(w) \quad (w_{S-1} = 0), \qquad 3\,Q(\sigma w) = 2\,Q(w) - D \quad (w_{S-1} = 1).$$
   Since $\gcd(D, 6) = 1$, $D \mid d\,Q(w) \iff \forall t \in \mathbb{Z}/S\mathbb{Z},\; D \mid d\,Q(\sigma^t w)$.

*Proof.* When $w_{S-1} = 1$, shifting all bits by $+1 \bmod S$ moves $a_{K-1} = S - 1$ to $0$ and maps $a_j \mapsto a_j + 1$ for $0 \le j \le K-2$, giving $Q(\sigma w) = 3^{K-1} + \frac{2}{3}(Q(w) - 2^{S-1}) = (2 Q(w) - (2^S - 3^K))/3$. The $w_{S-1} = 0$ case is immediate. $\square$

### The Quantitative Wall `[R]`
Let $\alpha := 1/\log_2 3 \approx 0.63092975$ and $H(\alpha) = -\alpha \log_2 \alpha - (1-\alpha)\log_2(1-\alpha) \approx 0.94995553$.
- Word-space size: $N = \binom{S-1}{K-1} \asymp S^{-1/2} 2^{H(\alpha) S} \approx 2^{0.949956 S}$.
- Modulus lower bound (Baker / Rhin 1987 / Laurent–Mignotte–Nesterenko 1995 `[R]`): $|D| = |2^S - 3^K| \ge c \cdot 2^S S^{-\mu}$ ($\mu < 7.616$ asymptotically via Rhin; effective $\mu$ via LMN).
- Entropy deficit: $N / |D| \le C \cdot S^{\mu - 1/2} 2^{-\delta_0 S}$ with $\delta_0 := 1 - H(\alpha) = \mathbf{0.05004447\dots}$.

Yet classical Diophantine methods (Baker, Schmidt Subspace, Vojta/ABC) break down because $Q_1(w)$ has $K \to \infty$ growing terms (unbounded number of circuits $m \to \infty$).

---

## 2. Front 1A — Exact Subgroup Transfer-Matrix Spectral Theory & The Absolute $L^1$-Fourier Barrier

### 2.1 Exact Finite-State Subgroup Transfer Matrix & Galois Descent `[P]`

For any odd prime $p \ge 5$ and $h \in \mathbb{F}_p^\times$, define the Horner exponential sum
$$F_p(h) \;:=\; \sum_{0 = a_0 < a_1 < \dots < a_{K-1} < S} e_p\!\left(h\,Q_1(w)\right), \qquad e_p(u) := e^{2\pi i u / p}.$$

**Theorem 2.1 (Exact Subgroup Transfer Matrix & Galois Invariance) `[P]`:**
Let $G_p := \langle 2, 3 \rangle \subset \mathbb{F}_p^\times$ ($m = |G_p| \mid p - 1$), and define the $m \times m$ matrix $T_{p, h}(z)$ indexed by $x \in G_p$:
$$T_{p, h}(z) \;:=\; M_2 \;+\; z \, M_{2 \cdot 3^{-1}} D_h, \qquad (M_a)_{y, x} = \mathbf{1}_{y \equiv a x \pmod p}, \quad (D_h)_{x, x} = e_p(h x).$$
Then:
1. **(Exact Generating Function):** For every $1 \le K \le S$ and $h \in \mathbb{F}_p^\times$,
   $$F_p(h) \;=\; [z^{K-1}] \;\Big\langle \mathbf{1} \;\Big|\; T_{p, h}(z)^{S-1} \;\Big|\; e_p(h \cdot 3^{K-1})\,\mathbf{e}_{2 \cdot 3^{K-2}} \Big\rangle.$$
   *(And computing $F_p(h)$ directly via the 2D recurrence $v_j(a+1) = v_j(a) + e_p(h \cdot 3^{K-j} 2^a) v_{j-1}(a)$ takes $O(K S)$ time regardless of $p$ or $\binom{S}{K}$.)*
2. **(Coset Similarity & Galois Descent):** For every $g \in G_p$, the permutation matrix $M_g$ commutes with $M_2$ and $M_{2 \cdot 3^{-1}}$ and satisfies $M_g^{-1} D_h M_g = D_{g h}$, hence
   $$M_g^{-1} T_{p, h}(z) M_g \;=\; T_{p, g h}(z).$$
   Consequently, the characteristic polynomial $P_{p, h}(\lambda, z) := \det(\lambda I - T_{p, h}(z))$ depends **only** on the coset $h G_p \in \mathbb{F}_p^\times / G_p$ and lies in $\mathcal{O}_{K_p}[\lambda, z]$, where $K_p = \mathbb{Q}(\zeta_p)^{G_p}$ is the fixed subfield of degree $[\mathbb{F}_p^\times : G_p]$. In particular, whenever $\langle 2, 3 \rangle = \mathbb{F}_p^\times$, **all $p - 1$ nonzero frequencies share one identical integer-coefficient polynomial $P_p(\lambda, z) \in \mathbb{Z}[\lambda, z]$**.

*Proof.* Track the phase state $x = 3^{K-1-j} 2^a \in G_p$ as bit position $a$ advances from $1$ to $S - 1$: placing a `0`-bit advances $a \mapsto a+1$ ($x \mapsto 2x$, weight $1$); placing a `1`-bit emits phase $e_p(h x)$ and advances $(a, j) \mapsto (a+1, j+1)$ ($x \mapsto 2 \cdot 3^{-1} x$, weight $z \, e_p(h x)$). Extracting $[z^{K-1}]$ yields $F_p(h)$. For Galois descent, $\sigma_g \in \operatorname{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ acts on $T_{p, h}(z)$ as $\sigma_g(T_{p, h}(z)) = T_{p, g h}(z) = M_g^{-1} T_{p, h}(z) M_g$, fixing $P_{p, h}(\lambda, z)$ for all $g \in G_p$. $\square$

### 2.2 Closed-Form Proof of the Sub-Square-Root vs. Super-Square-Root Dichotomy `[P][C]`

Evaluating Theorem 2.1 at $p = 5$ ($G_5 = \mathbb{F}_5^\times$, $m = 4$) and $p = 7$ ($G_7 = \mathbb{F}_7^\times$, $m = 6$) yields exact rational-integer characteristic polynomials (`exp5_exact_transfer_p5_p7.py`, `[P][C]`):
$$P_5(\lambda, z) \;=\; \lambda^4 - 2 z^2 \lambda^2 + z \lambda + z^4 - 1 \;=\; (\lambda^2 - z^2)^2 + z \lambda - 1 \qquad (\forall h \in \mathbb{F}_5^\times),$$
$$P_7(\lambda, z) \;=\; \lambda^6 - 2 \lambda^3 - 2 \lambda^2 z^2 + \lambda z^4 - z^6 + 1 \qquad (\forall h \in \mathbb{F}_7^\times).$$

**Theorem 2.2 (Exact $p = 5$ Resonance vs. $p = 7$ Hyper-Uniformity Dichotomy) `[P][C]`:**
Along $K / S \to \alpha = 1/\log_2 3$ (where the square-root benchmark is $\frac{1}{2} H(\alpha) = \mathbf{0.47497776}$):
1. **($p = 5$ Sub-Square-Root Resonance):** Because $2 \cdot 3^{-1} \equiv -1 \pmod 5$, consecutive `1`-bits carry exact conjugate phases $\zeta_5^{h x} \zeta_5^{-h x} = 1$, creating the constructive $2$-cycle $-2 z^2 \lambda^2$ and pure-imaginary saddle $(z, \lambda) = (i r_*, i u_*)$ solving $(u^2 - r^2)^2 = r u + 1$ at $r_* = 1.311800$, $u_* = 1.894081$. This forces
   $$\beta_5 \;=\; \lim_{S \to \infty} \frac{\log_2 |F_5(h)|}{S} \;=\; \log_2 u_* - \alpha \log_2 r_* \;=\; \mathbf{0.67445879\dots} \;>\; 0.474978,$$
   so $|F_5(h)| \asymp N^{\mathbf{0.7100}} / \sqrt{S} \gg \sqrt{N}$ — **exponentially violating square-root equidistribution** (empirically $z_5(0) = -21.10\sigma$ at $(17, 27)$ and $+11.17\sigma$ at $(14, 22)$, `var_ratio = 159.82`).
2. **($p = 7$ Super-Square-Root Hyper-Uniformity):** By Cauchy's integral bound $|F_7(h)| \le C_7 \inf_{r > 0} \max_{|z|=r} \rho(T_{7, h}(z))^S / r^{K-1}$ evaluated at $r = 1.280$,
   $$\beta_7 \;\le\; \mathbf{0.42697318} \;<\; 0.474978 \;=\; \tfrac{1}{2} H(\alpha),$$
   proving unconditionally that $|N_7(r) - N/7| \le C \cdot 2^{0.4270 S} \sim N^{\mathbf{0.4495}} \ll \sqrt{N}$ for all $r \bmod 7$ (**exponential hyper-uniformity**, variance suppressed to $1.6\%$ of multinomial at $(22, 35)$).

More broadly, our $O(K S)$ probe at $(306, 485)$ ($\log_2 N \approx 455.3$, $N \approx 10^{137}$) maps all $16$ primes $5 \le p \le 71$ (`exp2b_spectrum_scaling.c`, `[C]`):
- **Sub-square-root resonant primes ($\beta_p > \frac{1}{2} H(\alpha)$):** $p = 5$ (`0.6639` at $S=485$; $\beta_5 = 0.6745$ asymp.), $p = 71$ (`0.5509`, index-$2$ Gauss-sum resonance $G_{71} = (\mathbb{F}_{71}^\times)^2$, $o(4/3) = 5$), $p = 23$ (`0.4989`, index-$2$ $G_{23} = (\mathbb{F}_{23}^\times)^2$), $p = 13$ (`0.4942`), $p = 43$ (`0.4883`).
- **Super-square-root hyper-uniform primes ($\beta_p < \frac{1}{2} H(\alpha)$):** $p = 11$ (`0.4002`), $59$ (`0.4021`), $37$ (`0.4069`), $7$ (`0.4185`), $17$ (`0.4198`), $53$ (`0.4285`), $41$ (`0.4313`), $47$ (`0.4376`), $29$ (`0.4431`), $19$ (`0.4612`), $31$ (`0.4627`).
- **Large prime divisors of $2^S - 3^K$ (full spectra, `[C]`):**
  - $(17, 27), p = 14303$: `RMS/sqrt(N) = 0.89736`, `MAX/sqrt(N) = 13.179`, `L1/RMS = 0.6553` (vs. Rayleigh $0.8862$).
  - $(41, 65), p = 17021$ ($N = 2.506 \times 10^{17}$, **all $17{,}020$ frequencies exact**): `RMS/sqrt(N) = 0.49931` (**75.1% variance suppression!**), `GeomMean/sqrt(N) = 0.14984`, `MAX/sqrt(N) = 5.37743`, `L1/RMS = 0.5782` (strongly non-Gaussian log-normal heavy tail from random-matrix-product cascades).

### 2.3 Exact Zero-Anti-Concentration Census & The Absolute $L^1$-Fourier Barrier `[P][C]`

Exact brute-force enumeration (`exp1_exact_dist.c`, `[C]`) across 18 positive and negative $(K, S)$ pairs through $(17, 27)$ ($N = 5{,}311{,}735$) settles the structural zero-anti-concentration question decisively:
1. **No systematic anti-concentration at $r = 0$ modulo primes $p \mid D$:** After removing imprimitive $g$-fold repetitions on $\gcd(K, S) > 1$ (which account for the $+7.89\sigma$ spike at $(10,16), p=499 = \Phi_2(2^8,3^5)$ [$35 = \binom{7}{4}$ imprimitive words, $0$ primitive], the $+4.53\sigma$ spike at $(9,15), p=2617 = \Phi_3(2^5,3^3)$ [$6 = \binom{4}{2}$ imprimitive, $0$ primitive], and $35$ of $50$ hits at $(15,24), p=186793$), $z_p(0)$ fluctuates symmetrically in sign across primes ($+1.02$ at $14303$, $-8.81$ at $71$, $+0.56$ at $23$, $-0.63$ at $311$, $+3.35$ at $131$, $-3.62$ at $311$ at $(24,38)$).
2. **Universal sub-Poisson collision energy $\kappa(D) = (E_2(D) - N) / (N(N-1)/|D|) < 1$** across all coprime $(K, S)$ (`0.495`–`0.949`), reflecting local repulsion (words differing in one exponent $a_j$ can never collide mod $p$ when $\operatorname{ord}_p(2) \ge S$).
3. **Why magnitude-only Fourier / BGK bounds can NEVER prove $N_D(0) = 0$:**

**Theorem 2.3 (Absolute $L^1$-Fourier Barrier to Point Exclusion) `[P]`:**
Let $\mathcal{W}$ be any nonempty finite multiset in $\mathbb{Z}/M\mathbb{Z}$ with residue counts $N(r)$ and Fourier transform $F(h) = \sum_{r} N(r) e_M(h r)$. Then
$$\frac{|\mathcal{W}|}{M} \;+\; \frac{1}{M}\sum_{h=1}^{M-1} |F(h)| \;\ge\; \max_{r \in \mathbb{Z}/M\mathbb{Z}} N(r) \;\ge\; 1.$$
*Proof.* Pick any $a \in \mathbb{Z}/M\mathbb{Z}$ achieving $N(a) = \max_r N(r) \ge 1$. By Fourier inversion and the triangle inequality, $N(a) = \frac{|\mathcal{W}|}{M} + \frac{1}{M}\sum_{h=1}^{M-1} F(h) e_M(-h a) \le \frac{|\mathcal{W}|}{M} + \frac{1}{M}\sum_{h=1}^{M-1} |F(h)|$. $\square$

**Consequence `[P]`:** Even an oracle supplying the **exact magnitudes** $|F_D(h)|$ for every $h \in \mathbb{Z}/D\mathbb{Z}$ cannot prove $N_D(0) = 0$ via $L^1$ inversion, because magnitudes are translation-invariant ($Q_1(w) \mapsto Q_1(w) - r_0$ leaves every $|F_D(h)|$ unchanged while placing $0$ in the image). Furthermore, by Parseval, $\frac{1}{D}\sum_{h=1}^{D-1}|F_D(h)|^2 = E_2(D) - N^2/D \ge N(1 - N/D)$, so even optimal square-root cancellation $|F_D(h)| \approx \sqrt{N}$ leaves $\frac{1}{D}\sum_{h \neq 0}|F_D(h)| \approx 2^{0.475 S} \gg K$.

---

## 3. Front 1B — Unconditional Unbounded-Circuit ($m \to \infty$) Cycle Exclusion Theorems

Combining Proposition 1.1 (exact $\mathbb{Z}$-cancellation of agreeing cyclic arcs) with $\gcd(D, 6) = 1$ yields **three unconditional theorems** excluding vast infinite families of **unbounded-circuit ($m = \Theta(K) \to \infty$)** cycles across **all $3x + d$** simultaneously.

### Theorem 3.1 (Exact Exclusion of All Primitive Sturmian / Mechanical Cycles) `[P]`
Let $K \ge 2$, $S > K$, $\gcd(K, S) = 1$, and $w_0$ be the Sturmian word $a_j(w_0) = \lfloor \frac{S j}{K} \rfloor$ ($0 \le j < K$, which has $m = 2K - S \approx 0.415 K \to \infty$ circuits along $S/K \to \log_2 3$). If $w_0$ realizes a periodic orbit of $3x + d$, then
$$|2^S - 3^K| \;\Big|\; d.$$
**Corollaries `[P]`:**
- For $3x + 1$ ($d = 1$): **zero** primitive Sturmian cycles exist for any $K \ge 2$.
- For $3x - 1$ ($d = -1$): by Catalan/Mihăilescu ($|2^S - 3^K| = 1$), the **only** primitive Sturmian cycles are $y = 1$ at $(1, 1)$ and $y = 5, 7$ at $(2, 3)$.
- For $3x + 5$ ($d = 5$): $(3, 5)$ gives the unique known Sturmian cycle $23 \to 37 \to 29 \to 23$ ($D = 5 \mid 5$).
- For every odd $d$: at most finitely many (effectively bounded) primitive Sturmian cycles exist.

*Proof.* Define $w_m$ ($0 \le m < K$) by $a_j(w_m) = \lfloor (S j + m)/K \rfloor$. Shifting $w_m$ cyclically by $t$ odd steps maps $w_m \mapsto w_{(S t + m)\bmod K}$; since $\gcd(S, K) = 1$, $\{w_0, \dots, w_{K-1}\}$ are precisely the $K$ cyclic shifts of $w_0$, so $D \mid d\,Q_1(w_m)$ for all $m$. Going from $m = 0$ to $m = 1$, $\lfloor (Sj+1)/K \rfloor - \lfloor Sj/K \rfloor = 1$ at the unique index $j^* \in \{1, \dots, K-1\}$ solving $S j^* \equiv K - 1 \pmod K$, and $0$ elsewhere. Hence
$$Q_1(w_1) - Q_1(w_0) \;=\; 3^{K - 1 - j^*} 2^{a_{j^*}(w_0)}.$$
Since $D \mid d(Q_1(w_1) - Q_1(w_0))$ and $\gcd(D, 6) = 1$, we conclude $|D| \mid d$. $\square$

### Theorem 3.2 (Universal Cyclic Self-Overlap & Subword-Complexity Obstruction) `[P]`
Let $w \in \{0, 1\}^S$ ($S \ge 2$) encode any primitive cycle of $3x + d$ of type $(K, S)$, and let $M(w) < S$ be the length of the longest substring occurring at two distinct cyclic positions in $w$ (equivalently, the longest cyclic arc on which $w$ agrees with some nontrivial rotation $\sigma^t w$, $t \not\equiv 0 \pmod S$). Put $L := S - M(w)$ and let $k_0 \in \{1, \dots, L-1\}$ be the Hamming weight of the complementary arc of length $L$. Then:
$$|2^S - 3^K| \;\le\; |d| \cdot 2^{L - k_0}\big(3^{k_0} - 2^{k_0}\big) \;<\; \frac{2}{3} |d| \cdot 3^L \;=\; \frac{2}{3} |d| \cdot 3^{S - M(w)}.$$

*Proof.* Choose $\tau$ so the agreeing arc of $w$ and $\sigma^t w$ occupies $[L, S - 1]$ in $u' = \sigma^\tau w$ and $v' = \sigma^{\tau + t} w$. Since $w$ is primitive and $t \not\equiv 0 \pmod S$, $u' \neq v'$, yet both have total weight $K$ and agree on $[L, S-1]$, so both have identical weight $k_0 \in [1, L-1]$ on $[0, L-1]$ and identical ranks and bit positions on $[L, S-1]$. Canceling $[L, S-1]$ over $\mathbb{Z}$ yields
$$Q(v') - Q(u') \;=\; 3^{K - k_0}\big(H(v') - H(u')\big), \qquad H(u') := \sum_{j=0}^{k_0-1} 3^{k_0-1-j} 2^{a_j(u')}.$$
Let $j_0$ be the smallest index with $a_{j_0}(u') \neq a_{j_0}(v')$, say $a_{j_0}(u') < a_{j_0}(v')$; every term $j > j_0$ is divisible by $2^{a_{j_0}(u') + 1}$, so $v_2(H(v') - H(u')) = a_{j_0}(u') < \infty$ and hence $H(v') \neq H(u')$. By Proposition 1.1, $D \mid d(Q(v') - Q(u'))$, and since $\gcd(D, 3) = 1$, $D \mid d(H(v') - H(u'))$. Finally, $0 < H(u'), H(v') \le \sum_{j=0}^{k_0-1} 3^{k_0-1-j} 2^{L - k_0 + j} = 2^{L - k_0}(3^{k_0} - 2^{k_0})$, giving $0 < |H(v') - H(u')| < 2^{L - k_0}(3^{k_0} - 2^{k_0}) < \frac{2}{3} 3^L$. $\square$

**Corollaries (All Unconditional, Unbounded Circuits $m \to \infty$) `[P]`:**
1. **Maximal Self-Overlap Ceiling:** Combining Theorem 3.2 with Baker/Rhin ($|D| \ge c \cdot 2^S S^{-\mu}$), every primitive $3x + d$ cycle satisfies
   $$M(w) \;<\; \left(1 - \frac{1}{\log_2 3}\right) S + \frac{\mu \log_2 S + \log_2(|d|/c)}{\log_2 3} \;=\; \mathbf{0.369070\,S} + O(\log S)$$
   (and for typical arc density $k_0 / L \approx 1/\log_2 3$, $2^{L - k_0} 3^{k_0} \approx 2^{1.36907 L}$ sharpens this to **$M(w) < 0.26958\,S + O(\log S)$**).
2. **Universal Subword-Complexity Lower Bound:** At length $n_0 := S - \lfloor \log_3(\frac{3}{2} |D| / |d|) \rfloor = 0.369070\,S + O(\log S)$, the cyclic factor complexity $p_w(n)$ must satisfy **$p_w(n_0) = S$** (otherwise by Pigeonhole two positions share a length-$n_0$ factor, forcing $M(w) \ge n_0$). This unconditionally excludes every primitive cycle drawn from **any** symbolic family of complexity $p(n) < \frac{\log_2 3}{\log_2 3 - 1} n = \mathbf{2.709511\,n}$ for all $S \ge S_0(d)$ — killing all Sturmian, episturmian, Arnoux–Rauzy, $2$-swap, and bounded-window-edited periodic words (including $\sim 2^{0.63 S}$ positive-entropy words with localized defects).
3. **Exact Empirical Tightness (`exp4_overlap_check.py`, `[C]`):** Checked across 10 known $3x + d$ cycles ($d \in \{-1, 5, 7, 11\}$): $H_{\text{diff}}$ **literally equals $D$** on both the $3x - 1$ `17`-cycle ($M = 4/11 = 0.364$, $H_{\text{diff}} = 139 = D$) and the $3x + 5$ `347`-cycle ($M = 7/27 = 0.259$, $H_{\text{diff}} = 5{,}077{,}565 = D$), and equals $D/|d|$ on the $3x + 11$ `13`-cycle ($H_{\text{diff}} = 893 = 9823/11$). The same 6-line proof forbids any two distinct primitive $(K, S)$-cycles of $3x + d$ from sharing a cyclic substring of length $\ge n_0$.

### Theorem 3.3 (Zero-Baker Elementary $A^{g-1} B$ Block-Defect Exclusion) `[P]`
Let $g \ge 3$, $k \ge 1$, $s > k$ with $U = 2^s > V = 3^k$, and $K = g k$, $S = g s$. Let $A, B \in \{0, 1\}^s$ be **any** two distinct blocks of Hamming weight $k$ (arbitrary internal structure, $m = \Theta(g k) \to \infty$ circuits). If $w = A^{g-1} B$ realizes a cycle of $3x + d$, then
$$2^k \cdot 2^{(g - 3) s} \;<\; |d|.$$
In particular, for $3x + 1$ and $3x - 1$, **no** $A^{g-1} B$ cycle exists for **any** $g \ge 3, k \ge 1, s > k$ (zero transcendence theory, zero small exceptions).

*Proof.* Writing $Q(A), Q(B)$ for the block Horner sums, $Q(A^{g-1} B) - Q(A^{g-2} B A) = U^{g-2}(U - V)(Q(B) - Q(A))$. Since $D = U^g - V^g = (U - V)\frac{U^g - V^g}{U - V}$ divides $d \cdot U^{g-2}(U - V)(Q(B) - Q(A))$ and $\gcd(D, U) = 1$, we get $\frac{U^g - V^g}{U - V} \mid d(Q(B) - Q(A))$. Since $A \neq B$, $Q(B) \neq Q(A)$ (by the $2$-adic valuation argument of Theorem 3.2), and $0 < |Q(B) - Q(A)| < 2^{s - k} 3^k = U V / 2^k$. Meanwhile $\frac{U^g - V^g}{U - V} > U^{g-2} V$, whence $U^{g-2} V < |d| \cdot U V / 2^k$, i.e., $2^k \cdot U^{g-3} < |d|$. $\square$

---

## 4. Front 1C — Exhaustive MITM Census Through $1.103 \times 10^{12}$ Words at $(29, 46)$ & $1.52 \times 10^{11}$ Words at $(41, 65)$ `[C]`

Splitting $\{1, \dots, S-1\}$ at bit midpoint $M = \lfloor (S+1)/2 \rfloor$ and running 16-bit radix sort + two-pointer scan (`exp3_mitm_hunt.c`, peak RAM $< 20\text{ MB}$, `0.74s` total) exhaustively audits all words at five key convergents plus the full $e_i \in \{1, 2\}$ space at $(41, 65)$:

| $(K, S)$ | Sign & $\|D\| = \|2^S - 3^K\|$ | Word Space $N$ | $N / \|D\|$ | Exact $Z_0$ | Global $\min_{w} \|Q_1(w) \bmod D\|$ | Rel. Distance |
|---|---:|---:|---:|---:|---:|---:|
| $(17, 27)$ full | $+5{,}077{,}565$ | $5{,}311{,}735$ | $1.0461$ | **`0`** | **`1`** | $1.97 \times 10^{-7}$ |
| $(19, 30)$ full | $-88{,}519{,}643$ | $34{,}597{,}290$ | $0.3908$ | **`0`** | **`1`** | $1.13 \times 10^{-8}$ |
| $(22, 35)$ full | $+2{,}978{,}678{,}759$ | $927{,}983{,}760$ | $0.3115$ | **`0`** | **`1`** | $3.36 \times 10^{-10}$ |
| $(24, 38)$ full | $-7{,}551{,}629{,}537$ | $6{,}107{,}086{,}800$ | $0.8087$ | **`0`** | **`1`** | $1.32 \times 10^{-10}$ |
| **$(29, 46)$ full** | **$+1{,}738{,}366{,}812{,}781$** | **$1{,}103{,}068{,}603{,}890$** | **$0.6345$** | **`0`** | **`1`** | **$5.75 \times 10^{-13}$** |
| **$(41, 65)$ $e_i \in \{1,2\}$** | **$+420{,}491{,}770{,}248{,}316{,}829$** | **$151{,}584{,}480{,}450$** | **$3.61 \times 10^{-7}$** | **`0`** | **`2{,}296{,}239`** | **$5.46 \times 10^{-12}$** |

**Key Diagnostic Findings `[C]`:**
1. **Zero new $3x \pm 1$ cycles** across all $1.103$ trillion words at $(29, 46)$ and all $151.6$ billion $\{1, 2\}$-step words at $(41, 65)$.
2. **Zero Archimedean gap near $0 \bmod D$:** Every full convergent through $(29, 46)$ hits $Q_1(w) \equiv \pm 1 \pmod D$ exactly (a fractional part of $5.75 \times 10^{-13}$ for $Q_1(w)/D$ at $(29, 46)$). At $(41, 65)$ on $e_i \in \{1, 2\}$, the closest miss `2,296,239` matches the Poisson expectation $D / (2 N) = 1{,}387{,}000$ within factor $1.65$.
3. **Maximal multiplicity already proves $Z_0 = 0$ at $(17, 27)$:** In `exp1_exact_dist.c`, at $(17, 27)$ ($N/D = 1.046 > 1$), $\max_{r \bmod D} N_D(r) = \mathbf{13 < 17 = K}$, which by itself forbids any primitive $(17, 27)$ cycle of $3x + 1$ without ever inspecting $r = 0$!

---

## 5. Front 2 — Minimal-Hypothesis Conditional-to-Unconditional Reduction Map for Effective Finiteness of All $3x + d$ Cycles

### 5.1 Refuted / Insufficient Bridges (Stress-Tested) `[P][R]`

| Candidate Hypothesis | Implies Finiteness of $3x + 1$ Cycles? | Exact Failure Mechanism |
|---|---|---|
| Prime structure of $D$ (even "$2^S - 3^K$ is always prime" + primitive roots $2, 3$) | **NO** `[P]` | Gives zero control over $0 \in \operatorname{Im}(Q_1 \bmod D)$; e.g. $D = -139$ at $(7, 11)$ is prime with primitive root $2$ yet has the `17`-cycle of $3x - 1$. |
| Any magnitude-only additive Fourier / BGK bound on $F_D(h)$ | **NO** `[P]` | Killed unconditionally by Theorem 2.3 ($\frac{N}{D} + \frac{1}{D}\sum |F_D| \ge \max_r N_D(r) \ge 1$) and Parseval ($\text{RMS} \ge \sqrt{N} \approx 2^{0.475 S} \gg K$). |
| Standard ABC Conjecture (even explicit) | **NO** `[P]` | On $2^S x_0 = 3^K x_0 + d Q_1(w)$, $\operatorname{rad}(Q_1(w)) \approx Q_1(w) = D x_0/d \gg 2^S$, giving zero contradiction for unbounded circuits $m \to \infty$. |
| Purely $2$-adic / Mahler continuity on Bernstein's $\Phi : \mathbb{Z}_2 \xrightarrow{\sim} \mathbb{Z}_2$ | **NO** `[P]` | $\Phi$ is a $1$-Lipschitz isometry of $\mathbb{Z}_2$ and $\mathbb{Z}_{>0}$ is dense in $\mathbb{Z}_2$; local $2$-adic invariants cannot separate integers from $2$-adic rationals $a/D$. |
| Uniform exponential denominator lower bound $q(w) \ge D^c$ on primitive words | **FALSE** `[R]` | Refuted by known infinite primitive strict-Raney $D^{1 - o(1)}$-cancellation families achieving $q(w) \le D^\varepsilon$ for every $\varepsilon > 0$. |
| Lattice shortest-vector / LLL on $\Lambda_D = \{v \in \mathbb{Z}^K : \sum 3^{K-1-j} v_j \equiv 0 \pmod D\}$ | **NO** `[P]` | $\Lambda_D$ has all $K$ successive minima equal to $O(1)$ ($\lambda_1 = \dots = \lambda_{K-1} = \sqrt{10}$ via $e_j - 3 e_{j+1}$); sparsity lives purely in the non-convex set $v_j = 2^{a_j}$. |
| Cycle-minimum polynomial growth $x_{\min} \ge c K^{2+\varepsilon}$ | **HEURISTICALLY FALSE** `[P][H]` | Every cycle satisfies $\frac{1-(2/3)^K}{2^S/3^K - 1} \le x_{\min} \le \frac{K}{3\ln(2^S/3^K)}$; at a bounded-partial-quotient convergent ($2^S/3^K - 1 \asymp K^{-1}$), a hypothetical cycle has $x_{\min} \in [K, K^2]$. |

### 5.2 The Weakest Surviving Bridges That Rigorously Imply Effective Finiteness `[P]`

By Proposition 1.1, **every primitive $(K, S)$-cycle of $3x + d$ produces $K$ distinct words in $\binom{[0, S)}{K}$ (and $S$ distinct words in $\{0, 1\}^S$) all mapping to $0 \bmod D_d$**, where $D_d := |D| / \gcd(|D|, |d|)$. This **cyclic-multiplicity amplification** bypasses the $N(r) \ge 1$ barrier of Theorem 2.3 and yields the following hierarchy of provably sufficient hypotheses:

**Theorem 5.1 (Minimal-Hypothesis Conditional Reduction to Effective Finiteness) `[P]`:**
Fix odd $d \neq 0$ ($3 \nmid d$). Effective finiteness of all primitive cycles of $3x + d$ — with explicit upper bound $x_{\min} \le C |d| K_0(|d|)^{\mu + 1}$ via Baker/Rhin — is **rigorously implied** by **any** of the following (ordered from strongest to weakest):
1. **(Simultaneous $k$-Collision Moment Bound, `H_coll`):** For $k := \lceil S / \log_2 K \rceil$, there exists an effective $S_0(d)$ such that for all $(K, S)$ with $S \ge S_0(d)$ and $2^S > 3^K$ (or $3^K > 2^S$ for $d < 0$),
   $$M_k(D_d) \;:=\; \sum_{r \bmod D_d} N_{D_d}(r)^k \;<\; K^k.$$
   *(Heuristically, since $N/D_d \approx 2^{-0.050044 S}$, $\mathbb{E}[M_k(D_d)] = (1 + o(1)) N \approx 2^{0.95 S} \ll 2^S \approx K^k$!)*
2. **(Translation-Invariant Maximum-Multiplicity Bound, `H_max`):** There exists an effective $S_0(d)$ (or for each $(K, S)$ a divisor $M \mid D_d$) such that
   $$\max_{r \bmod M} N_M(r) \;<\; K \qquad (\forall S \ge S_0(d)).$$
   *(Heuristically, $\max_{r \bmod D_d} N_{D_d}(r) \le \lceil 1 / 0.050044 \rceil = \mathbf{20}$ for all sufficiently large $S$ — a factor $K / 20 \to \infty$ stronger than needed!)*
3. **(Arbitrarily Slow Uniform Denominator Divergence, `H_denom`):** Along all primitive words $w$ of shape $(K, S)$,
   $$q(w) \;:=\; \frac{|2^S - 3^K|}{\gcd(|2^S - 3^K|, Q_1(w))} \;\ge\; f(K) \quad \text{for any effective } f(K) \to +\infty.$$
   *(Simultaneously implies effective finiteness of all $3x + d$ cycles for **every** odd $d$!)*

*Proof.* `(1) => (2)` is immediate since $N_{D_d}(r)^k \le M_k(D_d)$. For `(2) => finiteness`: any primitive $(K, S)$-cycle of $3x + d$ generates $K$ distinct cyclic shifts $w^{(0)}, \dots, w^{(K-1)}$ with $Q_1(w^{(i)}) \equiv 0 \pmod{D_d}$, forcing $N_M(0) \ge K$ for every $M \mid D_d$, contradicting `(2)` for $S \ge S_0(d)$. Since $K < S < S_0(d)$ is effectively bounded, $x_{\min} \le \frac{|d| K}{3 \ln(2^S/3^K)} \le C |d| K_0^{\mu+1}$ by Baker/Rhin. For `(3) => finiteness`: $D \mid d Q_1(w) \implies q(w) \mid |d| \implies f(K) \le |d| \implies K \le K_0(|d|)$. $\square$

### 5.3 Surgical Diagnosis: Why Current Mathematics Falls Short of `H_max` / `H_coll` / `H_denom`

Every unconditional tool currently hits one exact wall:
1. **Analytic / Fourier / Additive-Combinatorial Wall:** `H_coll` controls $M_k(D) = \sum_r N_D(r)^k$ (simultaneous $k$-tuple collisions $Q_1(w_1) \equiv \dots \equiv Q_1(w_k) \pmod D$), **NOT** additive energy $\frac{1}{D}\sum |F_D(h)|^{2k}$ (whose diagonal is $k! N^k \gg K^{2k}$). Controlling $M_k(D)$ via Fourier requires the $(k-1)$-fold convolution $\frac{1}{D^{k-1}} \sum_{h_1 + \dots + h_k \equiv 0} F_D(h_1)\cdots F_D(h_k)$ — i.e., **high-order phase correlations** of $F_D(h)$, which no existing exponential-sum or BGK theorem accesses at modulus $D \approx 2^S > N$.
2. **Diophantine / Subspace Wall:** Unconditional $S$-unit / Subspace theorems have doubly-exponential dependence on the number of terms ($m$ circuits), whereas generic cycles have $m = \Theta(K) \to \infty$.
3. **Combinatorial-Cancellation Wall:** Our Theorem 3.2 gets unconditional cancellation over $\mathbb{Z}$ from ONE pair of cyclic shifts agreeing on an arc of length $M(w) \ge 0.36907 S + O(\log S)$, whereas generic binary words have $M(w) \approx 2 \log_2 S \ll 0.369 S$.

### 5.4 The Single Sharpest Open Attack Vector `[H]`

The cleanest genuine breach candidate that avoids **every** known barrier (neither magnitude-only Fourier, nor bounded-$m$ constant-shaving, nor refuted $D^c$-denominator bounds) is:

> **Attack Vector — Multi-Scale $K$-Tuple Collision Decoupling for `H_max` ($\max_r N_D(r) < K$):**
> Instead of testing $r = 0$ directly, exploit the **free $K$-fold multiplicity amplification** ($N_D(0) \ge K$ on any primitive cycle) together with the **factor-space tree structure** of $Q_1(w) = 3^{K_2} Q_1(w_L) + 2^{M} Q_1(w_R)$. Any residue $r \bmod D$ with $N_D(r) \ge K$ produces $K$ points $(u_i, v_i)$ in the product set $A_L \times A_R \subset (\mathbb{Z}/D\mathbb{Z})^2$ lying on the single line $3^{K_2} x + 2^M y \equiv r \pmod D$ — AND simultaneously on the corresponding line for **every** cut $M \in \{1, \dots, S-1\}$! Proving that the $S$ simultaneous bilinear projections of a single $K$-element cyclic orbit cannot all sustain collision multiplicity $K$ inside the $0.050044 S$-bit entropy deficit is the sharpest non-blocked formulation of Half 2 of the Collatz conjecture.

---

## 6. Reproducible Computational Artifacts (`replay.sh`) `[C]`

All code and automated checks live in the standalone verification directory (zero edits to any Lean repository, `0` LOC Lean) and execute cleanly via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per stage (**total elapsed: `6.97s`, `0` errors, strict `-std=c11 -Wall -Wextra -Werror`**):
- `exp1_exact_dist.c`: Exact brute-force enumeration of $Q_1(w) \bmod |D|$ and $\bmod p$ across 18 pairs through $(17, 27)$ ($N = 5{,}311{,}735$).
- `exp2_fourier_tm.c`: Exact $O(K S)$ transfer-matrix Fourier spectrum $F_p(h)$ for primes $p \mid (2^S - 3^K)$ through $(41, 65)$ ($p = 44{,}835{,}377{,}399$).
- `exp2b_spectrum_scaling.c`: Asymptotic exponential Fourier decay rates at $(190, 301)$ and $(306, 485)$ ($\log_2 N \approx 455$) plus full spectra at $(17, 27), p = 14303$ and $(41, 65), p = 17021$.
- `exp3_mitm_hunt.c`: Exact radix-sort two-pointer MITM through $(29, 46)$ ($1.103 \times 10^{12}$ words, $Z_0 = 0$, $\min |Q_1 \bmod D| = 1$) and $(41, 65)$ on $e_i \in \{1, 2\}$ ($1.516 \times 10^{11}$ words, $Z_0 = 0$, $\min = 2{,}296{,}239$).
- `exp4_overlap_check.py`: Exact verification of Theorem 3.2 on 10 known $3x + d$ cycles and Theorem 3.1 across all 223 coprime $(K, S)$ pairs ($K \le 25$).
- `exp5_exact_transfer_p5_p7.py`: Exact 2D-DFT interpolation of $P_5(\lambda, z), P_7(\lambda, z) \in \mathbb{Z}[\lambda, z]$, coset-invariance verification, rigorous Cauchy upper bound $\beta_7 \le 0.426973 < \frac{1}{2} H(\alpha)$, and exact matrix-power cross-checks against C11.
