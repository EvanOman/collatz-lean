# Wave 159A — Continent 301 (Test 328) & Continent 302 (Test 329): Cobham–Allouche–Shallit $k$-Automatic / $k$-Regular Sequences & Visibility Graphs / Chromatic & Nowhere-Zero Flow Polynomials / Kasteleyn Pfaffian Dimers

> **Wave Status:** Opening the 301–400 Era — Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#117` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 301 (`Elimination Filter Test 328`):** Strengthened Master Subcritical Aperiodic Bitstream Kill ($\underline{d}(\mathbf{v}) < \log_3 2 \implies \Phi(\mathbf{v}) \in \mathbb{Z}_2 \setminus \mathbb{Q}$, killing all 6 classical sequences across all $3x\pm d$ maps, incl. self-contained Karp `5/9` bound on Kolakoski's 78-state factor graph), **Universal Zero-Float Baum–Sweet & Prefix-`101` Kill** ($X_0=27$, sharp max chain `4` at `x0=129`, Gate-0 `4/404` real cycles), **Exact Binary-Carry Gould AR(1) Law** (`E[\Delta s_2]\to -1/3`, `\operatorname{Corr}\to m^{-j}`), 1-line Cantor & 3-line Stanley `{0,1}` kills, exact Paperfolding identification, & two forensic unmaskings (Thue–Morse transfer radius $1/\sqrt{2}$ + exact Mod-6 Newman–Coquet Theorem; unmasking `+13.27\sigma` Kolakoski `404`-cycle anomaly as an $x\le 500$ quasi-period-3 phase lock while genuine Thue–Morse Odious excess persists at `+7.01\sigma`). Independently replay-verified (`EXIT 0`, `3.05 s`).
> - **Part II — Continent 302 (`Elimination Filter Test 329`):** Proves every distinct-value HVG is **outerplanar & chordal** (`0/46,224` errors across $S_4\text{--}S_8$), yielding exact closed-form $P_{\mathrm{HVG}}(k)=k(k-1)^{c_1}(k-2)^{c_2}$ & Stanley $a=2^{c_1}3^{c_2}$ (plus refutations: ties break chordality & $F_{\mathrm{HVG}}$ strictly refines $P_{\mathrm{HVG}}$ `5x`); Luque–Lacasa separation & `9x–11x` Raw-vs-$\log_2$ NVG blowup; exact $P_{\mathcal{G}_p}(k), F_{\mathcal{G}_p}(k)$ (`p=5..19`), unique cross-map isomorphism $\mathcal{G}_{11}(3,1)\cong\mathcal{G}_{11}(5,1)$, & sharp $\chi=3$ + 3-flow classification across all `24` odd primes `5\le p\le 101`; 3-way Kasteleyn Pfaffian = Hafnian = $O(N^2)$-DP (`0/1,000`), exact `Haf=1` chord-free IFF (`0/41,064`), & **shocking $p=13$ planarity anomaly** (explicit 10-face spherical embedding + Kasteleyn Pfaffian $|\operatorname{Pf}|=11$ for $\mathcal{G}_{13}(5,1)\setminus\{0\}$); & unique imperfect Raw-NVG real cycle `3x+263 (K=47, \chi=7>6=\omega)` across all `407` cycles. Independently replay-verified (`EXIT 0`, `15.72 s`).

---

## PART I — Continent 301 (Elimination Filter Test 328)

# Wave 159A-A — Continent 301 (Elimination Filter Test 328): Cobham–Allouche–Shallit $k$-Automatic & $k$-Regular Sequences Coupled with Collatz

> **Status:** Stage-1 Fast-Kill, Exact Proof Construction & Certified Computation (`0` LOC Lean; all `4` replay stages verified exit `0` in `3.05s` under `ulimit -v 240000` and `timeout 12s`, zero compiler warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`).  
> **Scope:** First systematic investigation of $k$-automatic, $k$-regular, morphic, and self-describing sequences coupled with the Terras accelerated map $T_{\mathrm{Ter}}$ and the compressed odd Syracuse family $T_{m,d}(x) = (mx+d)/2^{v_2(mx+d)}$ ($\Delta = \infty$, unrestricted $2$-adic valuations): (1) unconditional aperiodic-bitstream realization kills & $2$-adic irrationality of $\Phi(\mathbf{v}) \in \mathbb{Z}_2$, exact $128$-bit / $512$-bit $2$-adic seeds, and the supercritical-vs-subcritical $(1,2)$-Syracuse gap; (2) exact $2$-automatic & $2$-regular observables (Thue–Morse $t(x_t)$, Rudin–Shapiro $r(x_t)$, Baum–Sweet $b_S(x_t)$, Regular Paperfolding $p_f(x_t)$, Gould's sequence $g(x_t) = 2^{s_2(x_t)}$) across all odd $x < 10^6$ ($2 \times 10^6$ for Baum–Sweet) and `500,000` independent $60$-bit odd seeds on `3x+1`, `3x-1`, `3x+5`, `5x+1`; (3) $3$-automatic sequences (Cantor middle-third $\{0,2\}$, base-3 parity, ternary Thue–Morse $t_3$, zero-free $Z_3$, Stanley $\{0,1\}$ $D_2^{(3)}$, Cobham $2$-vs-$3$ orthogonality) and Kolakoski $K(x_t)$ coupling ($N = 2{,}000{,}000$); and (4) complete `404`-cycle ($3x \pm d$, `5,943` odd nodes, $\max K = 89$, $\max x = 2{,}277{,}097$) plus `3` primitive `5x+1`-cycle automatic/regular atlas and honest barrier synthesis.  
> **Epistemic Tags:** `[P]` = self-contained elementary proof (zero Baker/Rhin/Barina/conjectures), `[C]` = exact-integer or exhaustive finite certification, `[R]` = literature citation or forensic refutation/unmasking of an apparent statistical signal, `[H]` = heuristic / open epistemic barrier.

---

## Executive Summary & Headline Results

| # | Theorem / Discovery | Status | Key Quantitative Bound & Gate-0 Calibration |
|---|---|---|---|
| **301.1** | **Master Subcritical Aperiodic Bitstream Kill & $2$-Adic Irrationality** | **`[P]`+`[C]`** | For ANY aperiodic $\mathbf{v} \in \{0,1\}^\infty$ with **lower** odd-density $\underline{d}(\mathbf{v}) = \liminf_{N\to\infty} \frac{1}{N}\sum_{k<N} v_k < \log_3 2 \approx 0.63093$, its unique $2$-adic seed satisfies **$\Phi(\mathbf{v}) \in \mathbb{Z}_2 \setminus \mathbb{Q}$** — unconditionally ruling out ALL positive integers, ALL negative integers, and ALL odd-denominator rationals (all $3x \pm d$ maps simultaneously!). Immediately kills **6 classical aperiodic sequences**: Thue–Morse ($1/2$), Rudin–Shapiro ($1/2$), Baum–Sweet ($0$), Regular Paperfolding ($1/2$), Kolakoski (self-contained Karp bound $\le 5/9 = 0.5556$ on `78`-state $L=12$ factor graph; Chvátal 1993 `[R]` $< 0.50084$), and Golden-Sturmian ($1/\varphi = 0.61803$, razor-thin margin `0.01290`). Under compressed $(1,2)$-Syracuse, criticality drops to **$2 - \log_2 3 \approx 0.41504$**, flipping 5 of 6 to supercritical while Baum–Sweet ($0$) stays killed. Exact $128$-bit & $512$-bit seeds verified (`0` replay errors); periodic supercritical Sturmian $\alpha = 2/3, 3/4$ recover exact negative rationals **`-5`** (`3x-1` `{5,7}`) and **`-19/11`** (`3x-11` `{19,23,29}`), while aperiodic $\alpha = 1/\sqrt{2}, e-2$ show zero integer truncation. |
| **301.2** | **Universal Zero-Float Baum–Sweet & Prefix-`101` Kill ($X_0 = 27$, $\Delta = \infty$)** | **`[P]`+`[C]`** | Exact Fibonacci count $B_k = F_{k-1}$ ($\sum_{j\le k} B_j = F_{k+1}$, `0` errors $k=1..21$, exponent $\log_2 \varphi \approx 0.69424$). Six-case elementary rational proof (`6/5 = 162/135 > 160/135 = 32/27`, zero floats, $X_0 = 27$): among ANY **5 consecutive** $3x+1$ odd iterates with $x_t \ge 27$, at least one begins `101...` ($b_S = 0$), unconditionally killing ALL nontrivial $3x+1$ cycles & divergent orbits in $b_S = 1$ (and in the positive-density set avoiding prefix `101`). Exhaustive $x < 2\times 10^6$: max prefix-`101`-avoiding chain is **exact sharp `4`** (`x_0 = 129`, `0` violations), max $b_S=1$ chain is `3` (`33->25->19`). Gate-0: `4/404` real $3x \pm d$ cycles (`3x+11` `{1,7}`, `3x+55` `{7,19}`, `3x+203` `{1,103}`, `3x+247` `{7,67}`) ALL have $K=2$ and $x_{\min}/|d| \le 0.1273 \ll 27$; `5x+1` has `6.2×` higher $P(b_S'=1 \mid b_S=1) = 6.55\%$ (via Mersenne identity $T_{5,1}(2^k-1) = (1001^{k-2})_2 \in b_S^{-1}(1)$) and pure cycle `{1,3}`. |
| **301.3** | **Exact Binary-Carry Gould AR(1) Law, Strictly Monotone Gould Kill, & Exponential Thue–Morse Cancellation** | **`[P]`+`[C]`+`[R]`** | Doubly-stochastic $m$-state carry chain ($\pi \equiv 1/m$) proves for ALL odd $m \ge 1, d$: (i) $\mathbb{E}[\Delta \log_2 g(x)] \to \frac{1}{m}\sum_{c<m} s_2(m+c) - 2$ (`-1/3` for $m=3$, `0` for $m=5$; 60-bit obs `-0.3357`, `-0.0143`); (ii) $\operatorname{Corr}(\log_2 g(x_t), \log_2 g(x_{t+j})) \to m^{-j}$ (`1/3` for $m=3$, `1/5` for $m=5$; 60-bit obs `+0.3380`, `+0.1733`), $\operatorname{Var}(\Delta \log_2 g) \sim \frac{m-1}{2m}k$, $\operatorname{Corr}(\Delta \log_2 g_t, \Delta \log_2 g_{t+1}) \to -\frac{m-1}{2m}$ (`-1/3`, `-2/5`; 60-bit obs `-0.3412`, `-0.4160`); (iii) strictly monotone Gould $g(x_{t+1}) > g(x_t)$ terminates in $< \log_{4/3}(x_0+1)$ steps on `3x+1` (Gate-0: fails on `5x+1` since $5/2 > 2$); (iv) exact Thue–Morse transfer matrix $M_{\mathrm{TM}}^{(3)}$ has spectral radius **$1/\sqrt{2}$** ($\lambda_\pm = (1\pm i\sqrt{7})/4$), proving lag-1 correlation decays as $\Theta(N^{-1/2})$ (vanishing from `-4.66σ` at $N=10^6$ to `0.00σ` at $60$ bits; Rudin–Shapiro `-7.07σ` on $1 \bmod 4$ at $10^6$ likewise vanishes to `+1.08σ` at $60$ bits). Exact Newman–Coquet Mod-6 Theorem at $N=2^{20}$: 100% of odd $3\nmid x$ Odious excess (`+3^9 = +19,683`) lives on $x \equiv 1 \pmod 6$, with **exact `0`** on $x \equiv 5 \pmod 6$. |
| **301.4** | **Exact Paperfolding–Collatz Identification Theorem** | **`[P]`+`[C]`** | For ALL odd $x$, $p_f(x) = +1 \iff x \equiv 1 \pmod 4$ and $-1 \iff x \equiv 3 \pmod 4$ (`0 / 500,000` exceptions). On `3x+1`, $p_f(x)$ IS identically the step-direction sign (`+1` down, `-1` up), unconditionally killing BOTH pure $p_f = +1$ (strictly decreasing $>1$) and pure $p_f = -1$ ($v_2(x_t+1)$ decreases by $1$ each step). Gate-0: `13/404` real cycles (`8` pure `+1`, `5` pure `-1`) ALL obey $x_{\min} < d$ with $d \equiv x \pmod 4$; `0/404` exist with $x_{\min} > |d|$. |
| **301.5** | **1-Line Cantor Kill, 3-Line Stanley `{0,1}` Kill, & Base-3 / Cobham Orthogonality** | **`[P]`+`[C]`** | Cantor $\{0,2\}$ has `0` odd integers ($n \equiv s_3(n) \equiv 0 \pmod 2$); $s_3(x)$ is ALWAYS odd on odd $x$ (`0` exceptions). **3-line Stanley $\{0,1\}$ ($D_2^{(3)}$) Kill:** for ALL odd $x \in D_2^{(3)}$, $(3x+1)/2 \in ((3^{L+1}-1)/2, 3^{L+1}) \implies a_t = 1$ is **100% IMPOSSIBLE** (`0/6,143` upward stays on `3x+1` and `3x+5`), forcing every step inside $D_2^{(3)}\setminus\{1\}$ to be strictly decreasing ($a_t \ge 2, y < x$; max chain `3`: `774229->9073->6805`). Gate-0: `3x-1` hits the exact boundary $3^{2k} \mapsto (3^{2k+1}-1)/2$ (`6/6` even powers below $2\times 10^6$), `5x+1` has `59` upward stays & pure cycle `{1,3}`, and `2/404` `3x+d` cycles (`3x+145`, `3x+229`) survive only at $x_{\min} \ll d$. Ternary $t_3(x_t)$ and Cobham $2$-vs-$3$ cross-correlation mix to noise at $60$ bits (`|z| <= 1.66σ`). |
| **301.6** | **Kolakoski Parity Null & Forensic Unmasking of the `+13.27σ` `404`-Cycle Mirage** | **`[C]`+`[R]`** | Exact $K(1..2.6\times 10^6)$ (`0` prefix/RLE errors): `P(K=1) = 0.499976` overall, `0.499955` odd vs `0.499997` even (`z = -0.06σ`, zero parity bias); lag-1 Collatz mixing across all 4 maps (`|r_K| <= 0.0036`, `|z| <= 2.53σ`, max pure runs `15–19` matching i.i.d. $\log_2 500{,}000 \approx 18.9$). **Forensic Refutation `[R]`:** The dramatic `K=1` excess (`58.61%`, `+13.27σ`; `26` pure `K=1` vs `3` pure `K=2` cycles) across the `5,943` nodes of the `404` cycles is **100% unmasked** as Kolakoski's initial **quasi-period-3 phase lock** (mean pair length $1.5+1.5=3.0$: on $n \le 500$, $0\bmod 3$ is `82.5%` `K=2` while $1\bmod 3$ is `85.0%` `K=1`), amplified by $3\nmid x$ on small nodes (`x <= 500`: `70.53%`, `+20.03σ`); for $x > 1000$ (`2,786` nodes / `2,044` distinct), `K=1` collapses completely to **`51.15% (+1.21σ)`** (`51.37%` distinct, `+1.24σ`), whereas **Thue–Morse Odious excess persists genuinely at `56.64% (+7.01σ)`** (`56.75%` distinct, `+6.10σ`) via the Newman–Coquet Mod-6 Theorem! |

---

## Part 1 — Unconditional Aperiodic Automatic-Bitstream Realization Kills & Exact $2$-Adic Seeds (`p1_automatic_bitstreams.py`)

### 1.1 Theorem 301.1 (Master Subcritical Aperiodic Bitstream Kill & $2$-Adic Irrationality) `[P]`

Let $T_{\mathrm{Ter}} : \mathbb{Z}_2 \to \mathbb{Z}_2$ be the Terras map $T_{\mathrm{Ter}}(x) = (3x+1)/2$ for $x \equiv 1 \pmod 2$ ($v_k = 1$) and $T_{\mathrm{Ter}}(x) = x/2$ for $x \equiv 0 \pmod 2$ ($v_k = 0$), and let $\Phi : \{0, 1\}^\infty \xrightarrow{\sim} \mathbb{Z}_2$ be the inverse homeomorphism assigning to each parity vector $\mathbf{v} = (v_0, v_1, \dots)$ its unique $2$-adic seed $x_0 = \Phi(\mathbf{v}) \in \mathbb{Z}_2$ via $x_0 \equiv -C_N \cdot 3^{-S_N} \pmod{2^N}$ ($S_N = \sum_{k=0}^{N-1} v_k$).

**Theorem 301.1 (`[P]`):** Let $\mathbf{v} \in \{0, 1\}^\infty$ be any **aperiodic** (non-ultimately-periodic) sequence whose **lower** odd-density satisfies
$$\underline{d}(\mathbf{v}) := \liminf_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} v_k < \log_3 2 = \frac{1}{\log_2 3} = 0.630929753571\ldots$$
(in particular whenever $\overline{d}(\mathbf{v}) := \limsup_{N\to\infty} S_N/N < \log_3 2$). Then **$\Phi(\mathbf{v}) \in \mathbb{Z}_2 \setminus \mathbb{Q}$** — it is **unconditionally $2$-adically irrational**. In particular, NO positive integer $x_0 \in \mathbb{N}_+$, NO negative integer $x_0 \in \mathbb{Z}_{<0}$, and NO odd-denominator rational $p/q \in \mathbb{Z}_{(2)}$ (equivalently NO $3x \pm d$ integer orbit for any odd $d \in \mathbb{Z}$) can realize parity vector $\mathbf{v}$.

**Proof (`[P]`, self-contained):** Suppose for contradiction that $x_0 = p/q \in \mathbb{Z}_{(2)} = \mathbb{Q} \cap \mathbb{Z}_2$ with $q \in \mathbb{N}_+$ odd and $p \in \mathbb{Z}$. Set $y_k := q \cdot T_{\mathrm{Ter}}^k(x_0)$. By induction, $y_k \in \mathbb{Z}$ and $y_k \equiv v_k \pmod 2$ for all $k \ge 0$, evolving by $y_{k+1} = y_k/2$ ($v_k = 0$) and $y_{k+1} = (3y_k + q)/2$ ($v_k = 1$). Since $\mathbf{v}$ is not ultimately periodic, $(y_k)_{k \ge 0}$ cannot repeat any value (else $(y_k)$ and hence $\mathbf{v}$ would be eventually periodic) and can never hit $0$ (else $v_k = 0$ eventually). Therefore $(y_k)$ is an injective sequence of nonzero integers, which forces $\lim_{k \to \infty} |y_k| = +\infty$.

Choose $\varepsilon, \delta > 0$ such that $\gamma := (\underline{d}(\mathbf{v}) + \varepsilon) \log_2(3 + \delta) < 1$ (possible by continuity since $\underline{d}(\mathbf{v}) \log_2 3 < 1$), and set $\eta := 1 - \gamma > 0$. Because $|y_k| \to \infty$, fix $K_0 \ge 0$ such that $|y_k| \ge q/\delta$ for all $k \ge K_0$. Then for every $k \ge K_0$:
- if $v_k = 0$, $|y_{k+1}| = \frac{1}{2}|y_k|$;
- if $v_k = 1$, $|y_{k+1}| = \frac{|3y_k + q|}{2} \le \frac{3|y_k| + q}{2} \le \frac{3+\delta}{2}|y_k|$.

In both cases $|y_{k+1}|/|y_k| \le \frac{1}{2}(3+\delta)^{v_k}$. Telescoping from $K_0$ to any $N > K_0$ gives
$$|y_N| \le |y_{K_0}| \cdot 2^{-(N-K_0)} (3+\delta)^{S_N - S_{K_0}}.$$
By definition of $\liminf$, there exists an infinite increasing sequence $N_1 < N_2 < \dots$ ($N_1 > K_0$) with $S_{N_j} \le (\underline{d}(\mathbf{v}) + \varepsilon) N_j$. Taking $\log_2$ along $(N_j)$ yields
$$\log_2 |y_{N_j}| \le \underbrace{\big(\log_2 |y_{K_0}| + K_0 - S_{K_0}\log_2(3+\delta)\big)}_{C\text{ (constant)}} - \eta N_j \xrightarrow{j \to \infty} -\infty,$$
forcing $|y_{N_j}| < 1$ for sufficiently large $j$, contradicting $y_{N_j} \in \mathbb{Z} \setminus \{0\}$. $\blacksquare$

### 1.2 Six Unconditional Kills of Classical Aperiodic Automatic & Morphic Sequences (`[P]`+`[C]`)

Every sequence below is rigorously aperiodic with upper density strictly below $\log_3 2 = 0.63092975\ldots$, hence $\Phi(\mathbf{v}) \in \mathbb{Z}_2 \setminus \mathbb{Q}$:

1. **Thue–Morse** $t(n) = s_2(n) \bmod 2$: overlap-free (Thue 1912 `[R]`), hence aperiodic; exact density $d = 1/2$ since $t(2n) + t(2n+1) = 1$. Margin: `0.13093`.
2. **Rudin–Shapiro** $r_{\mathrm{bit}}(n) = s_{11}(n) \bmod 2$: 2-line aperiodicity proof — $r_{\mathrm{bit}}(4n) = r_{\mathrm{bit}}(4n+1) = r_{\mathrm{bit}}(n)$ whereas $r_{\mathrm{bit}}(4n+2) \ne r_{\mathrm{bit}}(4n+3)$, forbidding $P \equiv 2 \pmod 4$ and odd $P$ (since $2P$ would be a period $\equiv 2 \pmod 4$), so $4 \mid P$ and $P/4$ is a smaller period (infinite descent!); exact density $d = 1/2$ via Brillhart–Morton $O(\sqrt{N})$ discrepancy `[R]`. Margin: `0.13093`.
3. **Baum–Sweet** $b_S(n) \in \{0, 1\}$: exact density $d = 0$ (Fibonacci count $O(N^{\log_2 \varphi})$, $\log_2 \varphi \approx 0.69424 < 1$); aperiodic because $b_S(2^k - 1) = 1$ for all $k \ge 1$ rules out $0^\infty$. Margin: `0.63093`.
4. **Regular Paperfolding** $v_k = ((k+1)/2^{v_2(k+1)} - 1)/2 \bmod 2$: 2-line aperiodicity proof — $v_{4m} = 0, v_{4m+2} = 1$ forbids $P \equiv 2 \pmod 4$ and odd $P$, while $v_{2m-1} = v_{m-1}$ forces infinite descent $P \mapsto P/2$; exact density $d = 1/2$ ($O(\log N)$ discrepancy). Margin: `0.13093`.
5. **Kolakoski** ($1 \mapsto 0, 2 \mapsto 1$): 4-line aperiodicity proof — if $K$ had minimal eventual period $P$ starting at a run boundary, the period comprises an even number $r$ of runs with $r < P$ (since `2` occurs), making $r$ a strictly smaller eventual period of $K$ itself (self-RLE infinite descent!). Density: Chvátal (1993) `[R]` proves $\overline{d}(K) < 0.50084$; independently, `p1_automatic_bitstreams.py` certifies a **completely self-contained `[P]+[C]` Karp maximum-cycle-mean upper bound** $\overline{d}(K) \le \mathbf{5/9 = 0.555556} < \log_3 2$ (margin `0.07537`) on the `78`-state $L=12$, depth-$4$ RLE-legal factor graph (`78/78` empirical $L=12$ factors in the first `200,000` terms accepted, `0` rejected).
6. **Golden-Sturmian / Fibonacci Word** ($\alpha = 1/\varphi = (\sqrt{5}-1)/2 = 0.61803399\ldots$): irrational slope immediately implies aperiodicity and exact density $d = 1/\varphi < \log_3 2$ — **razor-thin unconditional kill margin `0.01289576`**.

### 1.3 Supercritical-vs-Subcritical Gap for Compressed `(1, 2)`-Syracuse Orbits (`[P]`+`[C]`)

When a bitstream $\mathbf{s} \in \{0, 1\}^\infty$ drives a compressed `(1, 2)`-Syracuse orbit ($s_t = 1 \Rightarrow a_t = 1$, $s_t = 0 \Rightarrow a_t = 2$), each $s_t = 1$ expands to Terras `(1)` and each $s_t = 0$ expands to Terras `(1, 0)`. A `(1, 2)`-Syracuse density $D = \lim \frac{1}{N}\sum_{t<N} s_t$ corresponds to Terras odd-density
$$d_{\mathrm{Ter}}(D) = \frac{1}{2 - D}, \qquad \text{criticality: } d_{\mathrm{Ter}}(D) = \log_3 2 \iff D_{\mathrm{crit}} = 2 - \log_2 3 = \mathbf{0.415037499279\ldots}$$
Accordingly:
- **Baum–Sweet** ($D = 0 \Rightarrow d_{\mathrm{Ter}} = 1/2$, drift $-0.41504$ bits/step) **remains subcritical and unconditionally killed**!
- **Thue–Morse, Rudin–Shapiro, Paperfolding, Kolakoski** ($D = 1/2 \Rightarrow d_{\mathrm{Ter}} = 2/3$, drift $+0.08496$ bits/step) and **Golden-Sturmian** ($D = 1/\varphi \Rightarrow d_{\mathrm{Ter}} = 0.72361$, drift $+0.20300$ bits/step) **all flip from subcritical Terras to supercritical `(1, 2)`-Syracuse**, where density alone cannot exclude divergent orbits. Exact 128-bit `(1, 2)`-Syracuse seeds verify with `0` replay errors: Thue–Morse `0x854c8eb4a862df18464d8b0dbab65f89`, Rudin–Shapiro `0x48e77a082edc6c04c567a0d7b0097781`, Paperfolding `0xc477133cfeb5ef4c0e7f1d63930201a1`, Golden-Sturmian `0xfe604938797f464d0192a323e9d4525b`.

### 1.4 Exact $128$-Bit & $512$-Bit $2$-Adic Seeds $\Phi(\mathbf{v}) \bmod 2^{128}$ (`[C]`)

Every sequence replays `128/128` and `512/512` Terras bits with **`0` errors**:

| Sequence | Regime | $d_{128}(\mathbf{v})$ | $d_{128}(x)$ | $H_2(x_{128})$ | $d_{512}(x)$ | Extra Match | Exact Rational / `Phi(v) mod 2^128` |
|---|---|---:|---:|---:|---:|---:|---|
| Thue–Morse | subcrit (aper.) | `0.5000` | `0.5938` | `0.9745` | `0.5137` | `5@19` | irrational (`0xdeb9afde8b6fa5afd3a7265e8f075516`) |
| Rudin–Shapiro | subcrit (aper.) | `0.4375` | `0.4297` | `0.9857` | `0.5156` | `5@49` | irrational (`0x24d39c3502431d86d7c1098e52579468`) |
| Baum–Sweet | subcrit (aper.) | `0.2656` | `0.5234` | `0.9984` | `0.5332` | `5@56` | irrational (`0xf908b038f1c354fe60e91f86969e3dbb`) |
| Regular Paperfolding | subcrit (aper.) | `0.4922` | `0.5078` | `0.9998` | `0.5137` | `4@58` | irrational (`0x39009d634493ff55c23ca9b995ee8d74`) |
| Kolakoski ($1\mapsto 0, 2\mapsto 1$) | subcrit (aper.) | `0.5000` | `0.5469` | `0.9937` | `0.5254` | `3@34` | irrational (`0x5b55a6fa750c2e03caba4fa2f3339fe6`) |
| Golden-Sturmian $1/\varphi$ | subcrit (aper.) | `0.6172` | `0.4688` | `0.9972` | `0.5176` | `4@41` | irrational (`0x0136c40ba1d8ab65f886a19768d93b39`) |
| **Sturmian $\alpha = 2/3$** | **supercrit (PERIODIC)** | `0.6719` | **`0.9922`** | **`0.0659`** | `0.9980` | `1@2` | **`-5`** (`3x-1` `{5,7}`: `0xfffffffffffffffffffffffffffffffb`) |
| **Sturmian $\alpha = 1/\sqrt{2}$** | supercrit (aper.) | `0.7109` | `0.5312` | `0.9972` | `0.4980` | `6@29` | none (`0x0dc50570a9ff2e84da57f68817e4bafb`) |
| **Sturmian $\alpha = 3/4$** | **supercrit (PERIODIC)** | `0.7500` | `0.5156` | `0.9993` | `0.5020` | `3@10` | **`-19/11`** (`3x-11` `{19,23,29}`: `0xe8ba2e8ba2...e8ba2e7`) |
| **Sturmian $\alpha = e-2$** | supercrit (aper.) | `0.7188` | `0.4531` | `0.9937` | `0.4648` | `5@36` | none (`0x297030ca0d288b999bafc20e30f9525b`) |

**Key Finding (`[C]`):** Rational supercritical Sturmian words $\alpha = 2/3, 3/4$ are purely periodic (`(1,1,0)^\infty`, `(1,1,1,0)^\infty`) and collapse onto **negative rationals** (`-5` and `-19/11`, zero positive-integer truncation!). Irrational supercritical Sturmian words ($\alpha = 1/\sqrt{2} = 0.70711$, $\alpha = e-2 = 0.71828$) behave identically to Haar-random $\mathbb{Z}_2$ ($H_2 > 0.993$, max extra integer-prefix match only `5–6` bits, zero truncation through 512 bits).

---

## Part 2 — Exact $2$-Automatic & $2$-Regular Observables Along Collatz Orbits (`p2_automatic_observables.c`)

### 2.1 Thue–Morse $t(x_t)$ & Rudin–Shapiro $r(x_t)$: Exact Newman–Coquet Mod-6 Theorem & Forensic Refutation of Small-$N$ Lag-1 Correlation (`[P]`+`[C]`+`[R]`)

**Theorem 301.2 (Exact Newman–Coquet Mod-6 Decomposition & Exponential Thue–Morse Cancellation `[P]`):**
1. **Mod-6 Localization (`[P]`):** For any $m \ge 1$, the bit-complement involution $n \mapsto 4^m - 1 - n$ preserves $t(n)$, swaps even and odd, fixes $0 \pmod 3$, and swaps $1 \pmod 3 \leftrightarrow 2 \pmod 3$. Meanwhile on $[0, 2^{2m-1})$, $n \mapsto 2^{2m-1}-1-n$ negates $(-1)^{t(n)}$ and fixes $2 \pmod 3$, forcing $S_{\mathrm{even}, 1\bmod 3}(4^m) = S_{\mathrm{all}, 2\bmod 3}(2^{2m-1}) = 0$. Therefore, on odd integers below $4^m$:
   $$S_{\mathrm{odd}, 3\bmod 6}(4^m) = +3^{m-1}\text{ (Evil)}, \qquad S_{\mathrm{odd}, 1\bmod 6}(4^m) = -3^{m-1}\text{ (Odious)}, \qquad S_{\mathrm{odd}, 5\bmod 6}(4^m) = \mathbf{0}!$$
   Verified exactly at $N = 2^{20} = 4^{10}$: `odd 3 mod 6 = +19,683 (+3^9)`, `odd 1 mod 6 = -19,683 (-3^9)`, `odd 5 mod 6 = 0` (`0` discrepancy!). Because `3x-1` and `3x+5` output $1 \pmod 6$ with probability $2/3$ (when $a_t$ is odd) versus $1/3$ for `3x+1`, `3x-1` and `3x+5` exhibit `P(O->O) = 0.5365` (`+7.3%` Odious marginal excess on $x < 10^6$) versus `0.5039` on `3x+1`.
2. **Exact Exponential Cancellation of Lag-1 Thue–Morse Correlation (`[P]`):** Multiplying a uniform random $k$-bit odd integer $x$ by odd $m$ runs the $m$-state binary carry chain $c \mapsto \lfloor (mb+c)/2 \rfloor$ with output bit $y_i = (mb_i + c_i) \bmod 2$. Since $m$ is odd, $b_i + y_i \equiv c_i \pmod 2$, so $(-1)^{t(x) + t(mx+d)}$ is governed by the weighted transfer matrix $(M_{\mathrm{TM}}^{(m)})_{c,c'} = \frac{1}{2}(-1)^c \cdot \#\{b \in \{0,1\} : \lfloor(mb+c)/2\rfloor = c'\}$. For $m = 3$:
   $$M_{\mathrm{TM}}^{(3)} = \begin{pmatrix} 1/2 & 1/2 & 0 \\ -1/2 & 0 & -1/2 \\ 0 & 1/2 & 1/2 \end{pmatrix}, \qquad \operatorname{spec}\!\big(M_{\mathrm{TM}}^{(3)}\big) = \left\{\frac{1}{2}, \; \frac{1 \pm i\sqrt{7}}{4}\right\}, \qquad \rho\!\big(M_{\mathrm{TM}}^{(3)}\big) = \mathbf{\frac{1}{\sqrt{2}}}.$$
   Consequently, $\mathbb{E}[(-1)^{t(x)+t(3x+1)}] = \Theta(2^{-k/2}) = \Theta(N^{-1/2})$ (exact rational values: `-271/131072 = -2.07×10^{-3}` at $k=20$, `+50690897 / 2^{57} = +3.52×10^{-10}` at $k=60$).

**Forensic Refutation (`[R]`):** On $x < 10^6$, apparent significant lag-1 correlations appear — Thue–Morse on $3 \nmid x$: `r = -0.00807 (-4.66σ)` on `3x+1`, `+0.00783 (+4.52σ)` on `3x+5`; Rudin–Shapiro on `3x+1`: `r = -0.00616 (-4.36σ)` overall and `-0.01415 (-7.07σ)` on $x \equiv 1 \pmod 4$ (vs `+0.00183 (+0.91σ)` on $x \equiv 3 \pmod 4$). **Every one of these signals vanishes identically on `500,000` independent 60-bit odd seeds**, proving they are finite-scale $O(N^{-\alpha})$ Newman–Coquet / Brillhart–Morton boundary transients, NOT asymptotic Collatz dynamical correlations:

| Map | Scale | Thue–Morse $r$ (`z`) | TM $3\nmid x$ $r$ (`z`) | Rudin–Shapiro $r$ (`z`) | RS $1\bmod 4$ / $3\bmod 4$ (`z`) | Paperfolding $r$ (`z`) |
|---|---|---:|---:|---:|---:|---:|
| `3x+1` | $x < 10^6$ | `-0.00109 (-0.77σ)` | `-0.00807 (-4.66σ)` | `-0.00616 (-4.36σ)` | `-7.07σ / +0.91σ` | `+0.00002 (+0.01σ)` |
| `3x+1` | 60-bit | `+0.00016 (+0.12σ)` | `-0.00000 (-0.00σ)` | `+0.00224 (+1.58σ)` | `+1.08σ / +1.17σ` | `+0.00136 (+0.96σ)` |
| `3x-1` | 60-bit | `-0.00092 (-0.65σ)` | `-0.00270 (-1.56σ)` | `-0.00046 (-0.32σ)` | `-0.16σ / -0.29σ` | `-0.00038 (-0.27σ)` |
| `3x+5` | 60-bit | `-0.00100 (-0.71σ)` | `-0.00057 (-0.33σ)` | `+0.00074 (+0.53σ)` | `-0.08σ / +0.82σ` | `+0.00034 (+0.24σ)` |
| `5x+1` | 60-bit | `+0.00056 (+0.40σ)` | `+0.00243 (+1.40σ)` | `-0.00109 (-0.77σ)` | `-0.92σ / -0.17σ` | `-0.00078 (-0.55σ)` |

Acyclic max constant chains (odd $3 \le x < 10^6$, excluding cycles): on `3x+1`, Thue–Morse `E=15@964983, O=18@487779`; Rudin–Shapiro `+1=17@191913, -1=17@215303`; Paperfolding `+1=14, -1=18` (all matching i.i.d. $\log_2(500{,}000) \approx 18.9$).

### 2.2 Baum–Sweet $b_S(x_t)$: Exact Fibonacci Recurrence & Universal Zero-Float Prefix-`101` Kill (`[P]`+`[C]`)

**Proposition 301.3 (Exact Fibonacci Sparse Growth `[P]`+`[C]`):** Let $B_k$ be the number of $k$-bit odd integers $x \in [2^{k-1}, 2^k)$ with $b_S(x) = 1$. Any $k$-bit odd Baum–Sweet `1` string ($k \ge 4$) starts either with `11...` (bijection with $(k-1)$-bit odd strings: $B_{k-1}$) or with `100...` (deleting `00` gives a bijection with $(k-2)$-bit odd strings: $B_{k-2}$). With $B_1 = B_2 = B_3 = 1$, **$B_k = F_{k-1}$ for all $k \ge 2$** and cumulative odd count $\sum_{j=1}^k B_j = F_{k+1} \asymp (2^k)^{\log_2 \varphi}$ ($\log_2 \varphi = 0.69424191\ldots$). Certified with `0` errors across all $k = 1..21$ (`17,711` odd Baum–Sweet `1`s below $2^{21}$).

**Theorem 301.4 (Universal Zero-Float Baum–Sweet & Prefix-`101` Kill, $X_0 = 27$, $\Delta = \infty$ `[P]`+`[C]`):**
Let $T(x) = (3x+1)/2^{a(x)}$ ($a(x) = v_2(3x+1) \ge 1$, unrestricted). For **every** odd trajectory $x_0, x_1, x_2, x_3, x_4$ with $\min_{0 \le j \le 4} x_j \ge 27$, **at least one** of the five iterates begins with binary prefix `101...` (hence fails $b_S(x_j) = 1$). Consequently, the **only** infinite $3x+1$ orbit (cyclic or divergent) inside $b_S(x) = 1$ — indeed inside the positive-density set $\{x \text{ odd} : (x)_2 \text{ avoids prefix } 101\}$ — is the trivial fixed point $\{1\}$, and every acyclic $3x+1$ chain of $b_S(x_t) = 1$ ($x_t > 1$) has length **at most $4$**.

**Proof (`[P]`, zero floats):** Write $2^L \le x_0 < 2^{L+1}$ and $m_0 = x_0 / 2^L \in [1, 2)$. Since $3x_t < 2^{a_t} x_{t+1} = 3x_t + 1 \le (3 + 1/27)x_t = \frac{82}{81} \cdot 3x_t$ for all $x_t \ge 27$, setting $E_j := (82/81)^j$ and $A_j := \sum_{t<j} a_t$ gives $3^j x_0 < 2^{A_j} x_j \le E_j 3^j x_0$. Check the exact integer inequalities $E_1 = 82/81 < 81/80$ ($6560 < 6561$) and $E_2 < E_3 < E_4 = (82/81)^4 < 16/15$ ($678{,}182{,}640 < 688{,}747{,}536 < 32/27$). An integer $x_j$ begins with binary `101...` iff $2^{A_j} x_j \in [\frac{5}{4} 2^M, \frac{3}{2} 2^M)$ for some $M \in \mathbb{Z}$. Partition $[1, 2)$ into 6 exact rational intervals:
1. $m_0 \in [5/4, 3/2)$: $j = 0$ already starts `101...`.
2. $m_0 \in [1, 10/9)$: $j = 4$ gives $81 \cdot 2^L < 2^{A_4} x_4 \le 90 E_4 \cdot 2^L < 96 \cdot 2^L$, inside $[\frac{5}{4} 2^{L+6}, \frac{3}{2} 2^{L+6})$.
3. $m_0 \in [10/9, 5/4)$: $j = 2$ gives $10 \cdot 2^L < 2^{A_2} x_2 \le \frac{45}{4} E_2 \cdot 2^L < 12 \cdot 2^L$, inside $[\frac{5}{4} 2^{L+3}, \frac{3}{2} 2^{L+3})$.
4. $m_0 \in [3/2, 5/3)$: $j = 3$ gives $\frac{81}{2} \cdot 2^L < 2^{A_3} x_3 \le 45 E_3 \cdot 2^L < 48 \cdot 2^L$, inside $[\frac{5}{4} 2^{L+5}, \frac{3}{2} 2^{L+5})$.
5. $m_0 \in [5/3, 160/81)$: $j = 1$ gives $5 \cdot 2^L < 2^{A_1} x_1 \le \frac{160}{27} E_1 \cdot 2^L < 6 \cdot 2^L$, inside $[\frac{5}{4} 2^{L+2}, \frac{3}{2} 2^{L+2})$.
6. $m_0 \in [160/81, 2)$: $j = 4$ gives $160 \cdot 2^L < 2^{A_4} x_4 \le 162 E_4 \cdot 2^L < 192 \cdot 2^L$, inside $[\frac{5}{4} 2^{L+7}, \frac{3}{2} 2^{L+7})$.

Finally, checking all 7 odd Baum–Sweet `1`s below $27$ (`1->1`, `3->5`, `7->11`, `9->7->11`, `15->23`, `19->29`, `25->19->29`) shows every $x \in (1, 27)$ exits $b_S = 1$ in $\le 2$ steps. $\blacksquare$

**Exhaustive Certification & Gate-0 Contrast ($3 \le x < 2{,}000{,}000$, `16,723` odd $b_S=1$ integers):**
- Prefix-`101`-avoiding `3x+1` chains ($x_t \ge 27$): **max length = `4`** (sharp witness `129 -> 97 -> 73 -> 55 -> 83=(1010011)_2`), **`0` violations**.
- `3x+1`: $P(b_S'=1 \mid b_S=1) = 0.010524$ (`176/16,723`), **max chain = `3`** (`33 -> 25 -> 19`).
- `3x-1`: $P(b_S'=1 \mid b_S=1) = 0.008551$ (`143/16,723`), **max chain = `3`** (`51 -> 19 -> 7`).
- `3x+5`: $P(b_S'=1 \mid b_S=1) = 0.027029$ (`452/16,723`), **max chain = `3`** (`51 -> 79 -> 121`).
- **`5x+1` (`6.2×` structural jump!)**: $P(b_S'=1 \mid b_S=1) = \mathbf{0.065538}$ (`1,096/16,723`), **max chain = `5`** (`97 -> 243 -> 19 -> 3 -> 1`). Mechanism (`[P]`): multiplying by $5 = (101)_2$ shifts by **2 bits**, preserving even `0`-block parity — e.g., every Mersenne number $2^k - 1$ ($k \ge 4$) satisfies $T_{5,1}(2^k-1) = (100\underbrace{1\cdots 1}_{k-2})_2 \in b_S^{-1}(1)$, whereas $T_{3,1}(2^k-1) = (10\underbrace{1\cdots 1}_{k-1})_2 \in b_S^{-1}(0)$ always!

### 2.3 Regular Paperfolding $p_f(x_t)$: Exact Identification Theorem (`[P]`+`[C]`)

**Theorem 301.5 (Exact Paperfolding–Collatz Identification `[P]`):** On ALL odd integers $x$, $v_2(x) = 0$, so $p_f(x) = (-1)^{(x-1)/2} = +1 \iff x \equiv 1 \pmod 4$ and $-1 \iff x \equiv 3 \pmod 4$ (`0 / 500,000` exceptions). On `3x+1`, $p_f(x_t)$ IS identically the compressed step-direction sign (`+1` = down $a_t \ge 2$, `-1` = up $a_t = 1$):
- **Pure $p_f = +1$** ($x_t \equiv 1 \pmod 4$): $x_{t+1} \le (3x_t+1)/4 < x_t$ for all $x_t > 1$, strictly decreasing $\implies$ terminates at $\{1\}$.
- **Pure $p_f = -1$** ($x_t \equiv 3 \pmod 4$): $x_{t+1} + 1 = \frac{3}{2}(x_t + 1) \implies v_2(x_{t+1}+1) = v_2(x_t+1) - 1$, terminating in $v_2(x_0+1)-1$ steps.
- **Gate-0 flip:** On `3x-1`, roles swap (`+1` = up, terminating in $v_2(x_0-1)-1$ steps; `-1` = down, strictly decreasing). On `5x+1`, pure $p_f = +1$ is killed via $3x_{t+1}+1 = \frac{5}{2}(3x_t+1)$ ($v_2(3x_t+1)$ drops by $1$), whereas pure $p_f = -1$ ($a_t \ge 2$) is NOT killed by monotonicity because $a_t = 2$ gives $(5x+1)/4 > x$.

### 2.4 Gould's $2$-Regular Sequence $g(x_t) = 2^{s_2(x_t)}$: Exact AR(1) Carry Law & Strictly Monotone Kill (`[P]`+`[C]`)

**Theorem 301.6 (Exact Binary-Carry Gould AR(1) Law & Strictly Monotone Kill `[P]`):**
1. **Exact Carry-Chain Law (`[P]`):** In the $m$-state carry chain ($c \in \{0, \dots, m-1\}$, odd $m \ge 1$), the transition matrix $P$ is doubly stochastic, so its unique stationary distribution is uniform $\pi(c) = 1/m$. Since $\mathbb{E}[y_i - \frac{1}{2} \mid c_i] = 0$ identically, all bulk cross-lag covariances vanish ($\mathbb{E}[(b_i-\frac{1}{2})(y_j-\frac{1}{2})] = 0$ for $j \ne i$), leaving only same-bit covariance $\frac{1}{4}(-1)^{c_i}$ and boundary MSB bits. Thus, for uniform $k$-bit odd $x$ as $k \to \infty$:
   $$\mathbb{E}[\Delta \log_2 g(x)] \to \frac{1}{m}\sum_{c=0}^{m-1} s_2(m+c) - 2, \qquad \operatorname{Corr}\big(\log_2 g(x_t), \log_2 g(x_{t+j})\big) \to \frac{1}{m^j},$$
   $$\operatorname{Var}(\Delta \log_2 g(x)) \sim \frac{m-1}{2m} k, \qquad \operatorname{Corr}\big(\Delta \log_2 g(x_t), \Delta \log_2 g(x_{t+1})\big) \to -\frac{m-1}{2m}.$$
   For $m=3$: exact limits $\mathbb{E}[\Delta s_2] = -1/3$, $\rho_1 = +1/3$, $\operatorname{Var} \sim k/3$, $\operatorname{Corr}(\Delta s_2) = -1/3$. For $m=5$: $\mathbb{E}[\Delta s_2] = 0$, $\rho_1 = +1/5$, $\operatorname{Var} \sim 2k/5$, $\operatorname{Corr}(\Delta s_2) = -2/5$.
2. **Strictly Monotone Gould Kill (`[P]`):** On `3x+1`, strictly decreasing $g(x_t)$ terminates in $\le s_2(x_0)-1$ steps. Strictly increasing $g(x_{t+1}) > g(x_t)$ forces $s_2(x_t) \ge s_2(x_0) + t$, hence $2^{s_2(x_0)+t-1} \le x_t < (x_0+1)(3/2)^t$, terminating in **$t < \frac{\log_2(x_0+1) - s_2(x_0) + 1}{\log_2(4/3)}$ steps** (and universally $\limsup_{t\to\infty} s_2(x_t)/t \le \log_2(3/2) \approx 0.58496$). Constant $s_2 = 2$ ($x = 2^k+1$) is also killed: for $k \ge 3$, $T(2^k+1) = 3\cdot 2^{k-2}+1$ has $s_2 = 3 \ne 2$ (max chain `3 -> 5`). Gate-0: on `5x+1`, $5/2 > 2$ breaks the strictly-increasing bound!

| Map (60-bit, `n=500,000`) | $\mathbb{E}[\Delta s_2]$ (th.) | $\operatorname{Var}[\Delta s_2]$ (th. $k_{\mathrm{free}}=58$) | $\operatorname{Corr}(s_2, s_2')$ (th.) | $\operatorname{Corr}(\Delta s_2, \Delta s_2')$ (th.) | Max Acyclic Chains ($<10^6$: inc / dec / eq) |
|---|---:|---:|---:|---:|---|
| `3x+1` | `-0.33565` (`-0.33333`) | `19.377` (`19.33`) | `+0.33804 (+239.0σ)` (`+0.33333`) | `-0.34119 (-241.3σ)` (`-0.33333`) | `6@8289` / `9@262111` / `8@793075` |
| `3x-1` | `-0.33885` (`-0.33333`) | `19.993` (`19.33`) | `+0.31562 (+223.2σ)` (`+0.33333`) | `-0.31859 (-225.3σ)` (`-0.33333`) | `7@65921` / `8@261887` / `11@102001` |
| `3x+5` | `-0.33439` (`-0.33333`) | `20.007` (`19.33`) | `+0.31459 (+222.5σ)` (`+0.33333`) | `-0.33478 (-236.7σ)` (`-0.33333`) | `7@264285` / `9@649855` / `9@401461` |
| `5x+1` | `-0.01432` (`+0.00000`) | `24.306` (`23.20`) | `+0.17333 (+122.6σ)` (`+0.20000`) | `-0.41599 (-294.2σ)` (`-0.40000`) | `8@264341` / `8@495615` / `8@978725` |

*(The small `~0.02` offset at $k=60$ between `3x+1` and `3x-1` is the exact bit-1 carry parity boundary term $c_1=2$ even vs $c_1=1$ odd; at $k=500$ all three $m=3$ maps converge to `+0.331–+0.338` and `5x+1` to `+0.194`.)*

---

## Part 3 — $3$-Automatic Sequences (Cantor, Stanley `{0,1}`, Ternary $t_3$) & Kolakoski Coupling (`p3_3automatic_and_kolakoski.c`)

### 3.1 Cantor Kill, Base-3 Parity Refutation, & 3-Line Stanley `{0, 1}` Kill (`[P]`+`[C]`)

1. **1-Line Cantor Middle-Third Kill & Base-3 Parity Theorem (`[P]`):** Because $3 \equiv 1 \pmod 2$, every integer satisfies $n = \sum d_i 3^i \equiv \sum d_i = s_3(n) \pmod 2$. Hence:
   - Every Cantor integer (digits $\subseteq \{0, 2\}$) is **even** (`0 / 500,000` odd integers $< 10^6$, `0` odd steps on all 4 maps).
   - Every odd $x_t$ has **$s_3(x_t)$ strictly odd** (`0 / 500,000` exceptions), refuting any nontrivial binary $s_3(x_t) \bmod 2$ observable.
   - Exact shift identity $s_3(3x+1) = s_3(x) + 1$ holds with `0` exceptions.
2. **Theorem 301.7 (3-Line Universal Stanley `{0, 1}` Kill, $\Delta = \infty$ `[P]`+`[C]`):** Let $D_2^{(3)}$ be the Stanley set of integers whose base-3 expansion uses only $\{0, 1\}$ ($\dim_H = \log_3 2 \approx 0.63093$; complement to C271's zero-free $Z_3 = \{1, 2\}$). For EVERY odd $x \in D_2^{(3)}$ with $L = \lfloor \log_3 x \rfloor \ge 0$, we have $3^L \le x \le (3^{L+1}-1)/2$. Applying an $a_t = 1$ step yields
   $$\frac{3^{L+1}-1}{2} < \frac{3^{L+1}+1}{2} \le \frac{3x+1}{2} \le \frac{3^{L+2}-1}{4} < 3^{L+1}.$$
   Every integer strictly between $(3^{L+1}-1)/2 = (11\cdots 1)_3$ and $3^{L+1}$ contains at least one base-3 digit `2`, so **$(3x+1)/2 \notin D_2^{(3)}$ for EVERY $x \in D_2^{(3)}$**! Therefore EVERY step $x \to T(x)$ inside $D_2^{(3)} \setminus \{1\}$ MUST have $a(x) \ge 2$ and hence **$T(x) \le (3x+1)/4 < x$ (strictly decreasing!)**, unconditionally killing all nontrivial `3x+1` cycles and all divergent orbits inside $D_2^{(3)}$ in 3 lines (zero floats, zero finite check!).
   - **Certification ($3 \le x < 2{,}000{,}000$, `6,143` odd Stanley integers vs `8,190` odd $Z_3$ integers):**
     - `3x+1`: `stay = 121`, **`a=1_stay = 0`**, **`y >= x_stay = 0`**, max chain `3` (`774229 -> 9073 -> 6805`, strictly decreasing!). (Compare $Z_3$: `stay = 79`, max chain `6@1933`.)
     - `3x+5`: `stay = 7`, **`a=1_stay = 0`**, **`y >= x_stay = 0`**, max chain `2@9`.
     - **`3x-1` (exact sharp boundary!)**: **`a=1_stay = 6`**, **`y >= x_stay = 6`** — consisting of **precisely** the 6 even powers of $3$ below $2\times 10^6$ (`9->13, 81->121, 729->1093, 6561->9841, 59049->88573, 531441->797161`), where $(3\cdot 3^{2k}-1)/2 = (3^{2k+1}-1)/2 \in D_2^{(3)}$ hits the exact lower boundary!
     - **`5x+1` (Gate-0 escape!)**: `a=1_stay = 59`, `y >= x_stay = 62`, plus real pure Stanley cycle `{1, 3}`!

### 3.2 Ternary Thue–Morse $t_3(x_t) = s_3(x_t) \bmod 3$ & Cobham $2$-vs-$3$ Orthogonality (`[C]`)

Although $s_3(3x+1) = s_3(x)+1$ is exact, dividing by $2^{a_t}$ in base 3 introduces base-3 doubling carries ($t_3((3x+1)/2) \equiv 2t_3(x) + 2 + c_3(y, y) \pmod 3$) that mix $t_3(x_t)$ completely on `500,000` independent 60-bit odd seeds across all 4 maps (and even when conditioned on $a_t = 1$ alone!):
- `3x+1`: $\operatorname{Re}\mathbb{E}[\omega^{t_3(x)-t_3(y)}] = +0.00063$ (`+0.63σ`), $r_{\cos} = +0.00001$ (`+0.01σ`), $\chi^2(4) = 3.01$ ($a=1$ only: $\chi^2(4) = 0.39$).
- `3x-1`: $+0.00074$ (`+0.74σ`), $\chi^2(4) = 0.74$; `3x+5`: $+0.00137$ (`+1.38σ`), $\chi^2(4) = 2.66$; `5x+1`: $+0.00097$ (`+0.97σ`), $\chi^2(4) = 7.03$.
- **Cobham $2$-vs-$3$ cross-correlation (60-bit odd seeds, `n=500,000`):** $\operatorname{Corr}((-1)^{t_2(x)}, \cos(2\pi t_3(x)/3)) = -0.00234$ (`-1.66σ`), $\sin$-component $+0.00078$ (`+0.55σ`), confirming multiplicative independence of bases $2$ and $3$ (Cobham / Bésineau `[R]`).

### 3.3 Kolakoski $K(x_t)$ Coupling & Quasi-Period-3 Phase-Locking (`[C]`+`[R]`)

Generating exact $K(1..2{,}600{,}000)$ (`0` errors on classic 20-term prefix `1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1` and `0` self-RLE errors across `1,000,000` runs):
- **Odd vs. Even Parity Test ($N = 2{,}000{,}000$):** `P(K=1) = 0.499976` overall (`999,952`), `0.499955` odd (`499,955`) vs. `0.499997` even (`499,997`); difference **`-0.000042` (`z = -0.06σ`)** — zero odd/even parity bias!
- **Quasi-Period-3 Phase-Locking & Decoherence (`[C]`+`[R]`):** Because every `(1-run, 2-run)` pair has mean length $1.5 + 1.5 = 3.0$, $K(n)$ locks strongly onto $n \bmod 3$ at small scales before phase-slipping around $n \approx 500$ and decohering completely:
  - $N = 60$: `0 mod 3: 0.1000`, `1 mod 3: 0.9500`, `2 mod 3: 0.4500`
  - $N = 200$: `0 mod 3: 0.0758`, `1 mod 3: 0.7910`, `2 mod 3: 0.6269`
  - $N = 500$: `0 mod 3: 0.1747`, `1 mod 3: 0.8503`, `2 mod 3: 0.4671`
  - $N = 1{,}000$: `0 mod 3: 0.3484`, `1 mod 3: 0.5180`, `2 mod 3: 0.6396`
  - $N = 50{,}000$: `0.5037`, `0.4811`, `0.5143`; $N = 2{,}000{,}000$: **`0.49784, 0.50275, 0.49934`**.
- **Lag-1 Collatz Transitions (`500,000` odd steps $x < 10^6$, `0` overflows across all 4 maps):**
  - `3x+1`: `P(1->1)=0.50032`, `P(2->2)=0.50197`, `r_K = +0.00229 (+1.62σ)`, max pure `K=1`: `18@361741`, `K=2`: `17@476407`.
  - `3x-1`: `r_K = +0.00104 (+0.73σ)`, max pure `16@119343` / `17@191157`.
  - `3x+5`: `r_K = +0.00124 (+0.87σ)`, max pure `19@545735` / `17@675239`.
  - `5x+1`: `r_K = +0.00358 (+2.53σ)`, max pure `15@476561` / `18@388001`.

---

## Part 4 — Complete `404`-Cycle (`3x ± d`) + `3` `5x+1`-Cycle Automatic/Regular Atlas (`p4_404_cycles_automatic.c`)

Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$) recovers the exact benchmark catalog of **`404` cycles (`5,943` odd nodes, `2,372` distinct odd nodes, $\max K = 89$, $\max x = 2{,}277{,}097$)** with **`0` Kolakoski table overflows** ($K_{\max} = 2{,}300{,}000$), plus all **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`).

### 4.1 Complete Cycle-Level & Node-Level Automatic/Regular Atlas (`[C]`)

| Observable / Property | `3x+1` Status | Pure Cycles in `404` (`3x ± d`) | Pure in `3` (`5x+1`) | Node Rate (`5,943` nodes) | Gate-0 / Structural Finding |
|---|---|---|---|---:|---|
| **Thue–Morse** (`E` / `O`) | Open | `2` Evil / `23` Odious | `1` Evil (`{17,43,27}`) / `0` O | `59.11%` O (`+14.05σ`) | **Genuine Newman–Coquet Mod-6**: `1 mod 6` is `71.61%` O (`+24.49σ`), `5 mod 6` is `44.42%` O (`-5.84σ`) |
| **Rudin–Shapiro** (`+1` / `-1`) | Open | `11` (`+1`) / `3` (`-1`) | `0` / `0` | `50.78%` `+1` (`+1.21σ`) | Neutral mixing (`3x-1` `{5,7}` & `3x+5` `{23,37,29}` are pure `+1`) |
| **Baum–Sweet** (`b_S=1` / `0`) | **KILLED `[P]`** | **`4` (`b_S=1`)** / `116` (`b_S=0`) | **`1` (`{1,3}`)** / `1` (`{17,43,27}`) | `12.00%` `b_S=1` | **ALL 4** (`3x+11, 55, 203, 247`) have $K=2$, $x_{\min}/|d| \le 0.1273 \ll 27$! |
| **Regular Paperfolding** (`±1`) | **KILLED `[P]`** | **`8` (`+1`) / `5` (`-1`)** | `0` / `0` | `49.44%` `+1` | **ALL 13** have $x_{\min} < d$ and $d \equiv x \pmod 4$; `0/404` with $x_{\min} > |d|$! |
| **Stanley `{0,1}`** ($D_2^{(3)}$) | **KILLED `[P]`** | **`2` (`3x+145, 3x+229`)** | **`1` (`{1,3}`)** | `6.81%` | Both have $x_{\min}/|d| \le 0.1616 \ll 1$ (`0` survive at $x_{\min} > |d|$) |
| **Zero-free $Z_3$** ($\{1,2\}$) | KILLED (`C271`) | `9` | `0` | `18.00%` | Exact agreement with `C271` (`9/404`) |
| **Ternary $t_3$** (`0 / 1 / 2`) | Open | `6` / `2` / `1` | `1` (`t3=0`: `{13,33,83}`), `1` (`t3=1`: `{1,3}`) | `30.05 / 35.37 / 34.58%` | Small-$x$ slight `t3=0` dip from $3\nmid x$ |
| **Kolakoski** (`K=1` / `K=2`) | Open | `26` (`K=1`) / `3` (`K=2`) | `0` / `0` | `58.61%` `K=1` (`+13.27σ`) | **UNMASKED `[R]`**: collapses to `51.15% (+1.21σ)` for $x > 1000$! |
| **Constant Gould** ($s_2$ eq) | Open ($s_2 \ge 3$) | `7` (`5` at $s_2=3$, `2` at $s_2=4$) | `0` | max $g = 2^{15} = 32{,}768$ | Max cycle Gould ratio **$2^{11} = 2048$** on `3x-131` ($K=24$, `7471..1793597`) |

**Complete Census of Pure Baum–Sweet (`b_S = 1`) Real Cycles (`4 / 404` + `1 / 3` `5x+1`):**
1. `3x+11` ($K=2$): `{1, 7}` (`1=(1)_2, 7=(111)_2`, $x_{\min}/|d| = 0.0909$)
2. `3x+55` ($K=2$): `{7, 19}` (`7=(111)_2, 19=(10011)_2`, $x_{\min}/|d| = 0.1273$)
3. `3x+203` ($K=2$): `{1, 103}` (`1=(1)_2, 103=(1100111)_2`, $x_{\min}/|d| = 0.0049$)
4. `3x+247` ($K=2$): `{7, 67}` (`7=(111)_2, 67=(1000011)_2`, $x_{\min}/|d| = 0.0283$)
5. `5x+1` ($K=2$): `{1, 3}` (`1=(1)_2, 3=(11)_2`)

### 4.2 Forensic Scale & Multiplicity Unmasking: Kolakoski Mirage vs. Genuine Newman–Coquet Excess (`[R]`+`[C]`)

| Scale Bin of `404`-Cycle Nodes | All Nodes (`n`) | Kolakoski `K=1` (All) | Thue–Morse Odious (All) | Distinct Nodes (`n`) | Kolakoski `K=1` (Distinct) | Thue–Morse Odious (Distinct) |
|---|---:|---:|---:|---:|---:|---:|
| **$x \le 500$** | `2,379` | **`70.53% (+20.03σ)`** | `60.66% (+10.39σ)` | `167` | `66.47% (+4.26σ)` | `58.08% (+2.09σ)` |
| **$500 < x \le 1000$** | `778` | **`48.84% (-0.65σ)`** | `63.24% (+7.39σ)` | `161` | `47.20% (-0.71σ)` | `65.22% (+3.86σ)` |
| **$x > 1000$** | `2,786` | **`51.15% (+1.21σ)`** | **`56.64% (+7.01σ)`** | `2,044` | **`51.37% (+1.24σ)`** | **`56.75% (+6.10σ)`** |
| **Total** | `5,943` | `58.61% (+13.27σ)` | `59.11% (+14.05σ)` | `2,372` | `52.15% (+2.09σ)` | `57.42% (+7.23σ)` |

This cleanly separates **two visually identical `+13σ/+14σ` cycle-atlas anomalies**: Kolakoski `K=1` is a 100% transient small-$x$ quasi-period-3 phase-locking artifact that dies instantly past $x = 500$, whereas Thue–Morse Odious excess is a genuine scale-persistent Newman–Coquet $N^{\log_4 3}$ number-theoretic law driven by $3 \nmid x$.

---

## 5. Replay Verification & Artifact Inventory

All four stages compile with zero warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute cleanly via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` in **`3.05s` total wall time**:

| Stage | Script | Purpose | Status |
|---|---|---|---|
| **1** | `p1_automatic_bitstreams.py` | Master kill constants, Karp `5/9` Kolakoski factor-graph bound (`78` states, `0` rejected), exact `128`-bit & `512`-bit $2$-adic seeds (`0` replay errors), `(1,2)`-Syracuse gap | **PASS (`EXIT 0`)** |
| **2** | `p2_automatic_observables.c` | Thue–Morse, Newman–Coquet Mod-6 exact check, Rudin–Shapiro, Paperfolding, Gould AR(1) carry-chain verification (`500k` small + `500k` 60-bit × 4 maps), Baum–Sweet Fibonacci & `101`-prefix kill (`x < 2M`) | **PASS (`EXIT 0`)** |
| **3** | `p3_3automatic_and_kolakoski.c` | Cantor kill, $s_3$ parity, Stanley `{0,1}` kill verification (`x < 2M`), ternary $t_3$ & Cobham $2$-vs-$3$ (`500k` 60-bit × 4 maps), Kolakoski $K(1..2.6\mathrm{M})$ parity, mod-3 phase-locking & Collatz transitions | **PASS (`EXIT 0`)** |
| **4** | `p4_404_cycles_automatic.c` | Exact recovery of `404` `3x ± d` cycles (`5,943` nodes, `max K=89`, `max x=2,277,097`) + `3` `5x+1` cycles, full automatic/regular/Kolakoski audit & forensic scale/multiplicity unmasking | **PASS (`EXIT 0`)** |
| **All** | `replay.sh` | Clean compile + bounded execution of all `4` stages | **PASS (`EXIT 0`, `3.05s`)** |

---

## 6. Honest Epistemic Barrier (`[H]`) — Sealing Continent 301 (Test 328)

1. **Where automatic/regular obstructions SUCCEED unconditionally (`[P]`):** Every kill proved in Continent 301 falls cleanly into one of three exact structural mechanisms:
   - *(a) Subcritical density kills on Terras bitstreams* (Theorem 301.1: $\underline{d}(\mathbf{v}) < \log_3 2 \Rightarrow \Phi(\mathbf{v}) \in \mathbb{Z}_2 \setminus \mathbb{Q}$),
   - *(b) Open-interval prefix / Benford exclusions* (Baum–Sweet `101...` rotation kill Theorem 301.4; Stanley `{0,1}` base-3 gap kill Theorem 301.7),
   - *(c) Exact local $2$-adic / digit-sum monotonicity* (Paperfolding $x \bmod 4$ Theorem 301.5; strictly monotone Gould Theorem 301.6; Cantor mod-2 parity).
2. **Where automatic/regular obstructions HIT AN IMPENETRABLE WALL (`[H]`):**
   - **Supercritical aperiodic bitstreams:** Once $d(\mathbf{v}) > \log_3 2$ (Terras) or $D(\mathbf{s}) > 2 - \log_2 3$ (`(1, 2)`-Syracuse — including Thue–Morse, Rudin–Shapiro, Paperfolding, Kolakoski, and Golden-Sturmian on `(1, 2)`-Syracuse, and $\alpha = 1/\sqrt{2}$ on Terras), density gives positive drift, and proving $\Phi(\mathbf{v}) \notin \mathbb{N}_+$ is **strictly as hard as excluding divergent Collatz orbits**!
   - **Equidistributed $k$-automatic parity observables on full orbits:** For balanced $k$-automatic sequences that place no forbidden open arc in $\mathbb{T}_2$ or $\mathbb{T}_3$ and no rigid $2$-adic step-sign constraint — specifically Thue–Morse $t(x_t)$, Rudin–Shapiro $r(x_t)$, ternary $t_3(x_t)$, and Kolakoski $K(x_t)$ — the carry-chain transfer operators have spectral radius strictly $< 1$ (proved explicitly as $1/\sqrt{2}$ for $M_{\mathrm{TM}}^{(3)}$), destroying all asymptotic lag-1 correlation (`|z| <= 1.66σ` at 60 bits) and permitting pure-value cycles across $3x \pm d$ (`23` pure Odious, `11` pure RS `+1`, `26` pure Kolakoski `K=1`, `7` pure constant-Gould cycles).
   - **Verdict for Elimination Filter Test 328:** **CLOSED (100% mapped).** The $k$-automatic/$k$-regular/Kolakoski lens delivers six sharp unconditional `[P]` theorems (including two zero-float $\Delta = \infty$ kills of Baum–Sweet and Stanley `{0,1}` and the exact binary-carry Gould AR(1) law $\rho_m = 1/m$) and two decisive forensic refutations (`[R]`), while confirming that global Collatz cycle/divergence elimination cannot be extracted from carry-mixing automatic parity observables or supercritical automatic bitstreams without resolving the core irrationality of $\Phi(\mathbf{v})$ in the supercritical regime.


---

## PART II — Continent 302 (Elimination Filter Test 329)

# Wave 159A-B — Continent 302 (Elimination Filter Test 329)

> **Domain:** Natural & Horizontal Visibility Graphs (NVG/HVG) of Collatz Trajectories, Exact Chromatic & Nowhere-Zero Flow Polynomials ($P_G(k), F_G(k)$) of HVGs & Modular Schreier Graphs $\mathcal{G}_p(q, d)$, & Kasteleyn Pfaffian / Hafnian Dimer Coverings.  
> **Milestone:** **Continent `302` (`100%` virgin domain — `0` prior entries across Continents `1–301` for `chromatic polynomial`, `flow polynomial`, `pfaffian`, `hafnian`, `visibility graph`, `kasteleyn`)**.  
> **Epistemic Tags:** `[P]` = self-contained rigorous proof; `[C]` = exact integer / zero-error computational certification; `[R]` = classical literature theorem; `[H]` = honest epistemic barrier.  
> **Lean Code:** `0` LOC modified (Stage-1 proof construction, fast-kill refutation, and exact C11/Python certification).  
> **Replay Verification:** Full self-contained suite (`p1_visibility_graphs.c`, `p2_chromatic_flow_polys.c`, `p2_chromatic_roots.py`, `p3_pfaffian_hafnian_dimers.c`, `p4_404_cycles_visibility_chromatic.c`, orchestrated by `replay.sh`) compiles cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and passes every stage under `(ulimit -v 240000 && timeout 12s ...)` with **exit code `0`** in **`15.72s`** total wall time and **`0` verification errors**.

---

## Executive Summary

| Part | Core Domain & Scripts | Headline Theorems, Certifications & Refutations | Tag |
|---|---|---|---|
| **Part 1** | **HVG & NVG Structural Theorems, Luque–Lacasa Phase Separation, & Raw vs $\log_2$ NVG Dichotomy** (`p1_visibility_graphs.c`) | **Thm 302.1 (Universal HVG Outerplanarity, Chordality, & Closed-Form Chromatic/Stanley Law):** Every HVG on $N$ distinct reals is outerplanar AND chordal (increasing-$y$ PEO), with exact $|E| = 2N - M_L - M_R$, exact triangle count $c_2 = N + 1 - M_L - M_R$, exact $P_{\mathrm{HVG}}(k) = k(k-1)^{c_1}(k-2)^{c_2}$, and exact Stanley acyclic orientation count $a(\mathrm{HVG}) = 2^{c_1} 3^{c_2}$ (`0` errors across all `46,224` permutations of $S_4\text{--}S_8$, exact brute-force $P(k)$ on $S_4\text{--}S_6$ & $a(G)$ on $S_4\text{--}S_5$). Min $|E| = N-1 \iff$ unimodal ($2^{N-1}$ perms); max $|E| = 2N-3 \iff \{y_0,y_{N-1}\}$ are the top two values ($2(N-2)!$ perms). Every circular HVG on $K \ge 3$ distinct values is maximal outerplanar ($|E|=2K-3$, `0` exceptions on $S_4\text{--}S_7$). **Refutation 1 (Ties Break Chordality):** `y = (3,1,1,3)` yields induced $C_4$ ($P(3)=18, a=14$). **Refutation 2 ($F_{\mathrm{HVG}}$ Not Determined by $P_{\mathrm{HVG}}$):** `fan=(5,4,3,2,1,6)` vs `star=(5,1,3,2,4,6)` share identical $P(k)=k(k-1)(k-2)^4$ yet $F_{\mathrm{fan}}(3)=2$ vs $F_{\mathrm{star}}(3)=10$ (`5x` jump via internal triangle `(0,2,4)`). **Thm 302.2 (Sign-of-$d$ Log-Convexity Law):** $x_1^2 - x_0 x_2 = d((q-2^a)x_0+d)/2^{2a}$ makes $a=1$ runs strictly log-concave for $d>0$ and log-convex for $d<0$. Across `200 x 300` orbits, `3x+1` ($\langle k\rangle=3.380, L_1=0.257, \chi^2=6886$) and `5x+1` ($\langle k\rangle=3.261, L_1=0.286, \chi^2=6684$) sharply reject Luque–Lacasa i.i.d. ($\langle k\rangle=3.916, L_1=0.017$) while matching their Haar random walks; Raw-$x_t$ NVG explodes `9x–11x` in degree ($\langle k\rangle = 88.7, 104.8$; $\bar\omega = 62.2, 68.8$) over $\log_2 x_t$ NVG ($\langle k\rangle \approx 9.6, \bar\omega \approx 9.5$). | `[P]` `[C]` `[R]` |
| **Part 2** | **Exact $P_{\mathcal{G}_p}(k)$, $F_{\mathcal{G}_p}(k)$, Complex Chromatic Roots, & All-Primes $5 \le p \le 101$ Census** (`p2_chromatic_flow_polys.c`, `p2_chromatic_roots.py`) | **Exact Pin-Vertex Subset-Convolution Engine** mod $2^{61}-1$ (with extra-point checksum + `0` deletion-contraction errors at $p=5,7$ + `0` isomorphism errors across `3x+1, 3x-1, 3x+5` for $p \neq 5$) computes exact $P(k)$, $F_s(k)$, $F_m(k)$, $a(G)$, and all complex chromatic roots for $p \in \{5,7,11,13,17,19\}$. **Thm 302.3 (Unique $p=11$ Cross-Map Isomorphism):** Because $3 \cdot 5 \equiv 4 \pmod{11}$, $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$ (`P, F_s, F_m` identical: $a=55,944$, $F_s(3)=8, F_m(3)=172$). **Thm 302.4 (Universal Triangle & All-Primes Classification):** $\{d/5, 2d/5, 4d/5\} \subset \mathcal{G}_p(3,d)$ ($p \ge 7$) and $\{d/3, 2d/3, 4d/3\} \subset \mathcal{G}_p(5,d)$ ($p \ge 5$) form universal $K_3$'s, proving $\chi \ge 3$ unconditionally for all $p \ge 7$ (`q=3`) and $p \ge 5$ (`q=5`). Across all `24` odd primes $5 \le p \le 101$: $\chi(\mathcal{G}_p)=3$ for `23/23` primes $p \ge 7$ (`q=3`) and `24/24` primes $p \ge 5$ (`q=5`), strictly sharpening Brooks' bound $\chi \le 4$; **sole bipartite prime** is $\mathcal{G}_5(3,1)$ ($\chi=2$, 1 bridge), **sole $\chi=4$ graph** is degenerate $\mathcal{G}_5(3,5) \cong K_4 \sqcup K_1$ ($F_s(3)=0, F_s(4)=6$), and **sole bridged non-degenerate primes** are $p=5$ (`q=3`, 1 bridge; `q=5`, 1 bridge) and $p=7$ (`q=5`, 2 bridges via involution $T_1(x)=4-x$). All `23/23` (`q=3`, $p \ge 7$) and `22/22` (`q=5`, $p \ge 11$) are bridgeless with verified nowhere-zero 3-flows; loopless multigraph $\mathcal{G}_p^{\mathrm{multi}}$ ($p \nmid q$) is always Eulerian ($F_m(2)=1$). Complex roots satisfy $\max|z| \le 2.7516$ and $\operatorname{Re}(z) \ge 0$. | `[P]` `[C]` `[R]` |
| **Part 3** | **Kasteleyn Pfaffians, HVG Dimer Entropy, & Punctured $\mathcal{G}_p \setminus \{0\}$ Hafnian / Permanent / Planarity** (`p3_pfaffian_hafnian_dimers.c`) | **Exact 3-Way Cross-Verification:** $|\operatorname{Pf}(K_{\mathrm{HVG}})| = \operatorname{Haf}_{\mathrm{bitmask}} = \operatorname{Haf}_{O(N^2)\text{-DP}}$ with **`0` errors** (`0` Kasteleyn face parity violations) across `1,000` even-length HVGs ($N=4..20$). **Thm 302.5 (Minimal-Dimer HVG Rigidity):** $\operatorname{Haf}(\mathrm{HVG}) \ge 1$ unconditionally for all even $N$, with **$\operatorname{Haf}(\mathrm{HVG})=1 \iff$ NO even-to-odd chord $(i,j)$ ($i$ even, $j$ odd, $j \ge i+3$)** (`0` errors across all `41,064` permutations of $S_4, S_6, S_8$!). At $N=100$, dimer entropy $h_{\mathrm{dimer}}$ separates i.i.d. (`0.1015`) from `3x+1` (`0.0831`, Haar `0.0833`) and `5x+1` (`0.0795`, Haar `0.0763`). **Thm 302.6 (Punctured Schreier Dimer & Planarity Census, $p=5..19$):** `0` dimer-free primes ($\operatorname{Haf} \ge 2^{(p-1)/\operatorname{ord}_p(2)}$ whenever $\operatorname{ord}_p(2)$ is even; $\operatorname{Haf}=1$ uniquely at $p=7, 5x+1$ where $\operatorname{ord}_7(2)=3$ is odd!). **Planarity Anomaly at $p=13$:** $\mathcal{G}_{11} \setminus \{0\}$ and $\mathcal{G}_{13}(3,1) \setminus \{0\}$ are **non-planar** (explicit $K_{3,3}$ subdivisions), YET **$\mathcal{G}_{13}(5,1) \setminus \{0\}$ is PLANAR** — certified by an explicit `10`-face spherical embedding ($V=12, E=20, F=10, V-E+F=2$, `0` errors) and exact Kasteleyn Pfaffian $\det(K)=121 \implies |\operatorname{Pf}(K)| = 11 = \operatorname{Haf}(\mathcal{G}_{13}(5,1)\setminus\{0\})$! | `[P]` `[C]` |
| **Part 4** | **`404` (`3x+d`) + `3` (`5x+1`) Real-Cycle Atlas & Honest Barrier** (`p4_404_cycles_visibility_chromatic.c`) | Exact recovery of all `404` `3x+d` cycles (`5,943` nodes, `max K = 89`, `max x = 2,277,097`) + `3` `5x+1` cycles (`8` nodes), `0` formula errors across all `407` cycles. **Thm 302.7 (Rooted Bridge & Circular Dimer Bounds):** Every $x_{\min}$-rooted linear HVG has $\deg(0)=1$ (`407/407`, universal bridge $\implies F_{\mathrm{lin}}(k) \equiv 0$), whereas `202/407` $x_{\max}$-rooted linear HVGs are bridgeless (`149/407` maximal outerplanar). Every circular HVG ($K \ge 3$) is maximal outerplanar (`0` exceptions), with `229` internal-triangle cycles peaking at **`3x+253 (K=89, x_min=13)`** ($F_{\mathrm{cyc}}(3) = 2,404,862,156,250$), and every even-$K \ge 4$ circular HVG has $\operatorname{Haf} \ge 2$ (`0` minimal-dimer circular cycles) vs **`146/256` (`57.0%`)** linear $\operatorname{Haf}=1$ cycles (up to $K=24$: `3x-131` and `3x+217`). **Unique Non-Perfect Raw-NVG Witness:** **`3x+263 (K=47, S=102, x_min=7)`** is the **sole** cycle in `407` with $\chi(\mathrm{NVG}_{\mathrm{raw}}) = 7 > 6 = \omega(\mathrm{NVG}_{\mathrm{raw}})$ (`0/407` in $\log_2$ NVG). Raw NVG reaches $\chi=16$ (`3x+281, K=64`) vs $\log_2$ NVG peaking at $\chi=14$ (`3x-131, K=24`, with **all top 6** $\log_2$ NVG records having $d<0$ by Thm 302.2). **Barrier `[H]`:** All HVG/NVG, Chromatic/Flow, and Pfaffian/Hafnian invariants are order- or residue-local and match Haar random-walk baselines (`Gate-0 = 0` global obstructions to $3x+1$ cycles). | `[P]` `[C]` `[H]` |

---

## Part 1: Horizontal & Natural Visibility Graphs (HVG & NVG) (`p1_visibility_graphs.c`)

### 1.1 Universal HVG Structural, Chromatic, and Extremal Theorems

**Theorem 302.1 (Universal HVG Outerplanarity, Chordality, Exact Edge/Triangle/Chromatic/Stanley Laws, `[P]`):**  
Let $y = (y_0, y_1, \dots, y_{N-1})$ be any sequence of $N \ge 1$ **distinct** real numbers, let $M_L(y)$ be the number of left-to-right running maxima (strict records), let $M_R(y)$ be the number of right-to-left running maxima, and define $c_1 = M_L(y) + M_R(y) - 2$ and $c_2 = N + 1 - M_L(y) - M_R(y)$. Then:
1. **Outerplanarity:** $\mathrm{HVG}(y)$ has no crossing edges when vertices $0, 1, \dots, N-1$ are ordered on a line/circle. *Proof:* If $(i_1, j_1), (i_2, j_2) \in E$ with $i_1 < i_2 < j_1 < j_2$, visibility of $(i_1, j_1)$ forces $y_{i_2} < y_{j_1}$ while visibility of $(i_2, j_2)$ forces $y_{j_1} < y_{i_2}$, a contradiction. $\square$
2. **Chordality & Increasing-$y$ Perfect Elimination Ordering (PEO):** Ordering vertices by strictly increasing $y_v$ gives a PEO of $\mathrm{HVG}(y)$ with clique number $\omega \le 3$ and chromatic number $\chi \le 3$. *Proof:* Let $v_{\min} = \arg\min_v y_v$. Since $y_{v_{\min}}$ is strictly smaller than every other element, $v_{\min}$ is visible only to its immediate sequence neighbor(s) $\{v_{\min}-1, v_{\min}+1\} \cap [0, N-1]$. If $0 < v_{\min} < N-1$, then $y_{v_{\min}} < \min(y_{v_{\min}-1}, y_{v_{\min}+1})$, so $(v_{\min}-1, v_{\min}+1) \in E$ — making $v_{\min}$ simplicial of degree $2$ (a triangle); if $v_{\min} \in \{0, N-1\}$, it is simplicial of degree $1$. Deleting $v_{\min}$ never alters visibility among the remaining vertices, so $\mathrm{HVG}(y) \setminus \{v_{\min}\} = \mathrm{HVG}(y \setminus \{v_{\min}\})$. By induction, every vertex is simplicial upon elimination, proving chordality (no induced $C_m$ for $m \ge 4$). $\square$
3. **Exact Edge, Triangle, Chromatic, and Stanley Acyclic Orientation Counts:** Every edge $(i, j)$ has a unique smaller endpoint $v$; an edge $(i, v)$ with $i < v, y_v < y_i$ exists iff $v$ has a nearest left-greater element $L(v)$ ($N - M_L$ edges), and $(v, j)$ with $v < j, y_v < y_j$ exists iff $R(v)$ exists ($N - M_R$ edges). Hence:
   $$|E(\mathrm{HVG}(y))| = 2N - M_L(y) - M_R(y) = (N - 1) + c_2, \qquad t(\mathrm{HVG}(y)) = c_2.$$
   At elimination in increasing-$y$ order, the unique global maximum $m^*$ (both a left- and right-record) has remaining degree $0$; the remaining $c_1 = M_L + M_R - 2$ left/right records have remaining degree $1$; and the remaining $c_2 = N + 1 - M_L - M_R$ interior non-records have remaining degree $2$ (simplicial triangle). Multiplying coloring choices along the PEO yields the exact closed-form Chromatic Polynomial and Stanley acyclic orientation count (Stanley 1973 `[R]`):
   $$P_{\mathrm{HVG}(y)}(k) = k (k-1)^{c_1} (k-2)^{c_2}, \qquad a(\mathrm{HVG}(y)) = (-1)^N P_{\mathrm{HVG}(y)}(-1) = 2^{c_1} 3^{c_2}.$$
4. **Extremal Rigidity:** Since left-records and right-records intersect only at $\{m^*\}$, $M_L + M_R \le N + 1$ with equality iff every $v < m^*$ is a left-record and every $v > m^*$ is a right-record — i.e., **$|E| = N - 1$ (tree) $\iff y$ is unimodal** (exactly $2^{N-1}$ permutations in $S_N$). Conversely, for $N \ge 2$, $M_L + M_R \ge 3$ with equality iff $\{M_L, M_R\} = \{1, 2\}$ — i.e., **$|E| = 2N - 3$ (maximal outerplanar) $\iff \{y_0, y_{N-1}\}$ are the two largest values** (exactly $2(N-2)!$ permutations in $S_N$).
5. **Circular HVG Rigidity:** On a cycle of $K \ge 3$ distinct values, every vertex $v \neq m^*$ sees its cyclic nearest-left and nearest-right greater elements, colliding in a simple edge only for the second-largest element (both point to $m^*$). Hence **every simple circular HVG on $K \ge 3$ distinct values is maximal outerplanar with exact $|E| = 2K - 3$, $P(k) = k(k-1)(k-2)^{K-2}$, and $a = 2 \cdot 3^{K-2}$**. $\square$

**Exhaustive Certification (`p1_visibility_graphs.c`, `[C]`):** Across all **`46,224` permutations** of $S_4, S_5, S_6, S_7, S_8$:
- `crossing_err = 0`, `chordal_err = 0`, `edge_err = 0`, `tri_err = 0`, `min_ext_err = 0`, `max_ext_err = 0`;
- Exact brute-force $P_{\mathrm{HVG}}(k)$ for $k = 1..5$ across all `864` permutations of $S_4\text{--}S_6$: `chrom_err = 0`;
- Exact brute-force $2^{|E|}$-orientation acyclic count across all `144` permutations of $S_4\text{--}S_5$: `acyc_err = 0`;
- Exact circular HVG maximal outerplanarity across all `5,904` permutations of $S_4\text{--}S_7$: `circ_err = 0`.

**Refutation 1 (Distinctness Is Sharp — Ties Break Chordality, `[C]`):** For $y = (3, 1, 1, 3)$, strict inequality blocks both diagonals $(0, 2)$ and $(1, 3)$ while admitting $(0, 3)$, leaving an **induced $4$-cycle $C_4$** (`|E| = 4`, `0` triangles, $P(3) = 18$, $a(G) = 14$, breaking $k(k-1)^{c_1}(k-2)^{c_2}$).

**Refutation 2 ($F_{\mathrm{HVG}}(k)$ Strictly Refines $P_{\mathrm{HVG}}(k)$ via Internal Triangles, `[P]`+`[C]`):** While $P_{\mathrm{HVG}}(k)$ depends solely on $(N, |E|)$, the nowhere-zero flow polynomial $F_{\mathrm{HVG}}(k) = \frac{1}{k} P_{\mathrm{HVG}^*}(k)$ resolves the weak-dual tree topology $T_B$ of each maximal-outerplanar block $B$. Any triangle with $\deg_{T_B}(u) = 3$ (an **internal triangle** with no outer-boundary edge) is non-adjacent to $f_\infty$ in $B^*$, strictly inflating $F_B(k)$ via the exact $O(N)$ weak-dual Tree DP ($S(u) = 0$ if $\deg_{T_B}(u) \le 2$, else $\prod_i (k-1) D(v_i)$; $D(u) = \prod_i (S(v_i) + (k-2) D(v_i))$; $F_B(k) = S(r) + (k-1) D(r)$). Witness at $N = 6$: `y_fan = (5, 4, 3, 2, 1, 6)` vs `y_star = (5, 1, 3, 2, 4, 6)` both have $|E| = 9$, $P(3) = 6$, $P(4) = 192$, yet brute-force $\mathbb{Z}_3$-flow counting certifies **$F_{\mathrm{fan}}(3) = 2$** vs **$F_{\mathrm{star}}(3) = 10$** (`5x` jump from internal triangle `(0, 2, 4)`!). Moreover, $D(u) \ge 1$ at $k = 3$ gives a direct 2-line proof that **every bridgeless HVG admits a nowhere-zero 3-flow** ($F_B(3) \ge 2$).

### 1.2 Sign-of-$d$ Log-Convexity Theorem & Luque–Lacasa Phase Separation

**Theorem 302.2 (Exact Stepwise Log-Concavity/Convexity Dichotomy of $T_{q,d,a}(x) = (qx+d)/2^a$, `[P]`):**  
Along two consecutive equal-valuation steps $x_0 \mapsto x_1 = (qx_0+d)/2^a \mapsto x_2 = (qx_1+d)/2^a$:
$$x_1^2 - x_0 x_2 = \frac{d\big((q - 2^a) x_0 + d\big)}{2^{2a}}, \qquad x_2 - 2 x_1 + x_0 = \frac{(q - 2^a)\big((q - 2^a) x_0 + d\big)}{2^{2a}}.$$
Hence along any $a = 1$ ascent ($q - 2 > 0$, $x_0 > |d|$):
1. Raw $x_t$ is **always strictly convex** ($x_2 - 2x_1 + x_0 > 0$), collapsing every $a = 1$ climb of length $L$ into a clique $K_{L+1}$ in Raw-$x_t$ NVG.
2. $\log_2 x_t$ is **strictly concave when $d > 0$** ($x_1^2 > x_0 x_2$, admitting **zero** NVG chords inside an $a = 1$ run!), **strictly convex when $d < 0$** ($x_1^2 < x_0 x_2$, creating a clique $K_{L+1}$ even in $\log_2 x_t$ NVG!), and **exact collinear** on pure multiplicative Haar walks ($d = 0$). (Notice this also exposes a subtle floating-point pitfall at $x \sim 2^{180}$, where $\log_2(1 + \frac{1}{3x}) \sim 10^{-54} \ll \epsilon_{\text{ld}} \approx 10^{-19}$ creates ULP-jitter phantom chords on collinear runs unless collinearity is regularized; our `p1_visibility_graphs.c` uses `eps = 1e-13L` for high-altitude $\log_2$ NVG and exact `512`-bit integer cross products for Raw-$x_t$ NVG.) $\square$

**Luque–Lacasa HVG Phase Separation & Raw vs $\log_2$ NVG Census (`200` trajectories $\times N = 300$, exact 512-bit Syracuse orbits, `[C]`):**  
(At $x_0 \in [2^{180}, 2^{181})$, `197/200` `3x+1` trajectories remain strictly distinct over `300` odd steps while `3/200` hit the `{1}` floor; `200/200` `5x+1` trajectories at $x_0 \sim 2^{60}$ are strictly distinct.)

| Ensemble (`200 x 300`) | HVG $\langle k \rangle$ | HVG $C$ | $c_2/(N-2)$ | $P(2), P(3), P(4)$ | $L_1$ vs i.i.d. | $\chi^2$ vs i.i.d. | $\log_2$ NVG $\langle k \rangle$ / $\bar{\omega}$ ($\max\omega$) | Raw-$x_t$ NVG $\langle k \rangle$ / $\bar{\omega}$ ($\max\omega$) |
|---|---:|---:|---:|---|---:|---:|---|---|
| **Luque–Lacasa `[R]`** | $4.000$ | — | $1.000$ | `.3333, .2222, .1481` | `0` | `0` | — | — |
| **i.i.d. Unif$(0,1)$** | `3.9159` | `0.6449` | `0.9678` | `.3345, .2238, .1470` | `0.0167` | `160.5` | `5.009` / `6.38` (`8`) | `5.330` / `6.70` (`9`) |
| **`3x+1` ($x_0 \sim 2^{180}$)** | `3.3804` | `0.5614` | `0.6982` | `.3303, .2921, .2031` | **`0.2570`** | **`6885.9`** | `9.882` / `9.62` (`14`) | **`88.703`** / **`62.22`** (**`86`**) |
| **`3x+1` Haar RW** | `3.3930` | `0.5652` | `0.7045` | `.3252, .2943, .2062` | `0.2676` | `7042.9` | `9.667` / `9.45` (`13`) | `85.109` / `60.23` (`84`) |
| **`5x+1` ($x_0 \sim 2^{60}$)** | `3.2608` | `0.4814` | `0.6380` | `.3895, .3045, .1349` | **`0.2858`** | **`6684.2`** | `9.570` / `9.45` (`15`) | **`104.805`** / **`68.84`** (**`103`**) |
| **`5x+1` Haar RW** | `3.2425` | `0.4776` | `0.6288` | `.3955, .3016, .1347` | `0.2913` | `6852.4` | `9.560` / `9.34` (`13`) | `106.904` / `70.48` (`110`) |

- **Key Finding 1 (Asymmetric Step-Sign Record Rate):** `5x+1` has *lower* HVG mean degree (`3.261`) and clustering (`0.481`) than `3x+1` (`3.380`, `0.561`) despite smaller $|\mu|$ ($+0.322$ vs $-0.415$) because **`75%` of `5x+1` steps move upward** ($a \in \{1, 2\}$) vs `50%` for `3x+1` ($a = 1$), generating far more left-to-right running maxima $M_L$ and pushing $P(2)$ to `0.390`. Both reject Luque–Lacasa i.i.d. universality at $\chi^2 > 6,600$ yet match their Haar random walks within sampling variance.
- **Key Finding 2 (Exponential Convexity Explosion):** `200/200` NVGs across all ensembles are non-planar ($\omega \ge 5$). Passing from $\log_2 x_t$ to raw $x_t$ inflates NVG mean degree **`9.0x`** (`9.88 -> 88.70`) on `3x+1` and **`11.0x`** (`9.57 -> 104.81`) on `5x+1`, creating giant cliques up to **$K_{86}$** (`3x+1`) and **$K_{103}$** (`5x+1`) ($\chi \ge \omega \ge 86$)!

---

## Part 2: Exact Chromatic & Flow Polynomials of Modular Collatz Schreier Graphs $\mathcal{G}_p(q, d)$ (`p2_chromatic_flow_polys.c`, `p2_chromatic_roots.py`)

### 2.1 Structural Theorems for $\mathcal{G}_p(q, d)$

**Theorem 302.3 (Affine Isomorphism Invariance & Unique $p=11$ Cross-Map Isomorphism, `[P]`):**  
1. For any odd prime $p \nmid d$, the bijection $x \mapsto d x \pmod p$ induces an isomorphism $\mathcal{G}_p(q, 1) \cong \mathcal{G}_p(q, d)$ (both simple and multigraph), so `3x+1`, `3x-1`, and `3x+5` ($p \neq 5$) have identical $P(k)$, $F_s(k)$, and $F_m(k)$.
2. **Unique $q=3 \leftrightarrow q=5$ Isomorphism at $p = 11$:** Since $3 \cdot 5 = 15 \equiv 4 = 2^2 \pmod{11}$, $(T_1^{(5,1)})^{-1}(y) = \frac{2}{5} y - \frac{1}{5} \equiv \frac{3}{2} y + 2 \pmod{11}$, which has the exact same slope $3/2$ as $T_1^{(3,1)}$. Reversing $T_1$ leaves the undirected Schreier graph invariant and affine rescaling conjugates the shift, proving **$\mathcal{G}_{11}(3, 1) \cong \mathcal{G}_{11}(5, 1)$** uniquely at the prime $p = 3 \cdot 5 - 4 = 11$. $\square$

**Theorem 302.4 (Universal Algebraic Triangles, Multigraph Eulerianity, & Exact Edge Counts, `[P]`):**  
1. **Universal $K_3$:** Solving $T_0^2(T_1(x)) = x \iff (q - 8)x \equiv -d \pmod p$ yields the explicit 3-cycle:
   - $\{d/5,\ 2d/5,\ 4d/5\} \subset \mathcal{G}_p(3, d)$ for **every prime $p \ge 7$** ($p \nmid d$), proving $\chi(\mathcal{G}_p(3, d)) \ge 3$ and non-bipartiteness for all $p \ge 7$;
   - $\{d/3,\ 2d/3,\ 4d/3\} \subset \mathcal{G}_p(5, d)$ for **every prime $p \ge 5$** ($p \nmid d$), proving $\chi(\mathcal{G}_p(5, d)) \ge 3$ for all $p \ge 5$.
2. **Multigraph Nowhere-Zero Flow Existence:** Whenever $p \nmid q$, both $T_0$ and $T_1$ are bijections on $\mathbb{Z}/p\mathbb{Z}$, so the loopless undirected Schreier multigraph $\mathcal{G}_p^{\mathrm{multi}}(q, d)$ has all vertex degrees even (in $\{0, 2, 4\}$) and the canonical directed Schreier orientation has $\deg^+(v) = \deg^-(v)$ at every vertex. Hence $\mathcal{G}_p^{\mathrm{multi}}(q, d)$ is **Eulerian** with $F_m(2) = 1$ and $F_m(k) \ge 1$ for all $k \ge 2$! (Only at $p = 5$ on `5x+1`, where $5 \mid q$ collapses $T_1(x) \equiv 3$ to a constant map, does Eulerianity fail, giving $F_m(k) \equiv 0$.)
3. **Exact Edge Counts & Involutory Bridges:** For $p \ge 7$ (`q=3`, $p \nmid d$) and $p \ge 11$ (`q=5`, $p \nmid d$), removing the 2 self-loops ($x=0$ and $x=-d/(q-2)$) leaves $|E_m| = 2p - 2$, and merging the 2 parallel pairs ($T_0 = T_1$ and $T_0 = T_1^{-1}$) leaves **$|E_s| = 2p - 4$**. At the unique involutory primes where $q \equiv -2 \pmod p$ ($p = 5$ for $q = 3$; $p = 7$ for $q = 5$), $T_1^2 = \mathrm{id}$ collapses every non-fixed $T_1$-edge into a double edge, forcing $\deg_{\mathrm{simple}}(0) = 1$ (a bridge!) and hence $F_s(k) \equiv 0$. $\square$

### 2.2 Exact Chromatic & Flow Polynomial Census ($p = 5, 7, 11, 13, 17, 19$) & Complex Roots

Verified via pinned-vertex $O(n^2 2^{n-1})$ subset convolution mod $2^{61}-1$ with extra-point algebraic checksum (`0` residuals), independent deletion-contraction verification at $p = 5, 7$ (`deletion_contraction_err = 0`), and explicit isomorphism verification (`iso_err = 0`):

| $p$ | Map | $|E_s|$ / $|E_m|$ | $\chi$ | Acyclic $a(G)$ | Simple $F_s(2,3,4,5)$ | Multi $F_m(2,3,4,5)$ | $\max |z|$ | Real Roots of $P_G(k)$ |
|---:|---|---:|---:|---:|---|---|---:|---|
| `5` | `3x+1` | `5` / `8` | **`2`** | `28` | `(0, 0, 0, 0)` | `(1, 12, 63, 208)` | `1.7321` | `0, 1, 1` |
| `5` | `3x+5` | `6` / `8` | **`4`** | `24` | `(0, 0, 6, 24)` | `(1, 16, 123, 568)` | `3.0000` | `0, 0, 1, 2, 3` ($K_4 \sqcup K_1$) |
| `5` | `5x+1` | `6` / `8` | `3` | `36` | `(0, 0, 0, 0)` | `(0, 0, 0, 0)` | `2.0000` | `0, 1, 1, 2, 2` |
| `7` | `3x+1` | `10` / `12` | `3` | `378` | `(0, 2, 24, 108)` | `(1, 30, 357, 2236)` | `2.0000` | `0, 1, 2, 2, 2` |
| `7` | `5x+1` | `8` / `12` | `3` | `144` | `(0, 0, 0, 0)` | `(1, 48, 567, 3328)` | `2.0000` | `0, 1, 1, 1, 1, 2, 2` |
| `11` | `3x+1` | `18` / `20` | `3` | **`55,944`** | `(0, 8, 540, 9528)` | `(1, 172, 9657, 217288)` | `2.6258` | `0, 1, 2, 2, 2.6258` |
| `11` | `5x+1` | `18` / `20` | `3` | **`55,944`** | `(0, 8, 540, 9528)` | `(1, 172, 9657, 217288)` | `2.6258` | `0, 1, 2, 2, 2.6258` (exact iso!) |
| `13` | `3x+1` | `22` / `24` | `3` | `633,462` | `(0, 22, 3120, 102468)` | `(1, 430, 54123, 2314660)` | `2.5343` | `0, 1, 2, 2.2010, 2.4843` |
| `13` | `5x+1` | `22` / `24` | `3` | `472,518` | `(0, 26, 3636, 111132)` | `(1, 486, 60543, 2474284)` | `2.5917` | `0, 1, 2, 2, 2.3111` |
| `17` | `3x+1` | `30` / `32` | `3` | `94,308,786` | `(0, 130, 91890, 11291388)` | `(1, 2482, 1593297, 255100540)` | `2.6699` | `0, 1, 2` (gap $(2,\infty)$!) |
| `17` | `5x+1` | `30` / `32` | `3` | `115,200,006` | `(0, 78, 82776, 10977180)` | `(1, 2478, 1573401, 253948828)` | `2.7386` | `0, 1, 2` (gap $(2,\infty)$!) |
| `19` | `3x+1` | `34` / `36` | `3` | `712,813,914` | `(0, 466, 591978, 126720036)` | `(1, 7138, 9752367, 2827913476)` | `2.7516` | `0, 1, 2, 2, 2.6574` |
| `19` | `5x+1` | `34` / `36` | `3` | `1,336,593,042` | `(0, 186, 458652, 116427396)` | `(1, 6022, 8664627, 2689256116)` | `2.6456` | `0, 1, 2` (gap $(2,\infty)$!) |

Selected exact polynomials:
- $\mathcal{G}_7(3,1)$: $P(k) = k^7 - 10k^6 + 42k^5 - 95k^4 + 122k^3 - 84k^2 + 24k$, $F_s(k) = k^4 - 7k^3 + 18k^2 - 20k + 8$.
- $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$: $P(k) = k^{11} - 18k^{10} + 150k^9 - 765k^8 + 2651k^7 - 6528k^6 + 11555k^5 - 14469k^4 + 12195k^3 - 6192k^2 + 1420k$, $F_s(k) = k^8 - 16k^7 + 116k^6 - 497k^5 + 1373k^4 - 2493k^3 + 2882k^2 - 1914k + 548$.

**All-Primes Classification ($5 \le p \le 101$, all `24` odd primes, `[C]`):**
- **`q = 3` (`3x+1`):** `chi = 2` at **`1/24`** (solely $p = 5$, bipartite $C_4$ + pendant edge, `1` bridge, no NZ 3-flow); **`chi = 3` at `23/23` primes $7 \le p \le 101$** (`0` bridges, **all `23/23` admit verified nowhere-zero 3-flows**, exact $|E| = 2p - 4$, universal $K_3$ present at `23/23`).
- **`q = 5` (`5x+1`):** `chi = 2` at **`0/24`**, **`chi = 3` at `24/24` primes $5 \le p \le 101$** (universal $K_3$ at `24/24`); bridges occur solely at $p = 5$ (`1` bridge, degenerate $5 \mid q$) and $p = 7$ (`2` bridges `{0-4, 1-3}` from involutory $T_1(x)=4-x$ bridging the two 3-cycles of $T_0$); **all `22/22` primes $11 \le p \le 101$ are bridgeless with verified nowhere-zero 3-flows** and exact $|E| = 2p - 4$.
- **Sharpening Brooks' Theorem:** Since $\Delta(\mathcal{G}_p) = 4$ for $p \ge 7$, Brooks' Theorem `[R]` guarantees only $\chi \le 4$; our exact census certifies $\chi = 3$ for `100%` of non-degenerate primes $p \ge 7$, with $\chi = 4$ occurring only at degenerate $p \mid d$ (`3x+5` at $p = 5$, $K_4 \sqcup K_1$, which is bridgeless yet has $F_s(3) = 0$!).

---

## Part 3: Kasteleyn Pfaffians, HVG Dimer Entropy, & Punctured Schreier Graph Hafnians (`p3_pfaffian_hafnian_dimers.c`)

### 3.1 Exact HVG Kasteleyn Pfaffian & Minimal-Dimer Theorem

**Theorem 302.5 (Unconditional HVG Dimer Existence & Exact `Haf = 1` Rigidity, `[P]`):**  
For every even $N \ge 2$ and every sequence $y = (y_0, \dots, y_{N-1})$ of distinct reals:
1. $\operatorname{Haf}(\mathrm{HVG}(y)) \ge 1$ unconditionally, because the Hamiltonian path $0-1-\cdots-(N-1) \subseteq \mathrm{HVG}(y)$ always supplies the canonical dimer covering $M_0 = \{(0,1), (2,3), \dots, (N-2, N-1)\}$.
2. **$\operatorname{Haf}(\mathrm{HVG}(y)) = 1$ if and only if $\mathrm{HVG}(y)$ contains NO even-to-odd chord $(i, j)$ ($i$ even, $j$ odd, $j \ge i + 3$).**  
   *Proof:* ($\Rightarrow$) Any chord $(i, j)$ with $i$ even, $j$ odd, $j \ge i+3$ forms an $M_0$-alternating cycle $i - (i+1) - \cdots - j - i$; flipping it produces a second perfect matching, so $\operatorname{Haf} \ge 2$. ($\Leftarrow$) Suppose $M \neq M_0$ is a perfect matching, and let $(i, j) \in M \setminus M_0$ ($i < j$, $j \ge i + 3$) be an **outermost** (maximal-span) chord in $M$. By outerplanarity (Theorem 302.1), no edge of $M$ crosses $(i, j)$, so the interior $(i, j)$ has even size ($j - i$ is odd); and by outermost maximality, no edge of $M$ arches over $(i, j)$, so $\{0, \dots, i-1\}$ must match purely among itself and hence has even size — forcing $i$ even and $j$ odd. $\square$
3. **Outerplanar Interval DP:** By non-crossing outerplanarity, matching $l$ to $j \in (l, r]$ ($j - l$ odd) splits $[l, r]$ into independent intervals $[l+1, j-1]$ and $[j+1, r]$, giving exact $\operatorname{Haf}(\mathrm{HVG})$ in $O(N^2)$ time. $\square$

**Three-Way Exact Verification (`p3_pfaffian_hafnian_dimers.c`, `[C]`):**
- Across **`1,000` even-length HVGs** ($N \in \{4, 6, \dots, 20\}$): orienting chords in increasing span to satisfy odd clockwise parity on every triangular face gives **`0` Kasteleyn face errors**, **`0` $\operatorname{Pf}^2 = \det$ errors** (exact Bareiss `__int128`), **`0` $|\operatorname{Pf}(K)| - \operatorname{Haf}_{\mathrm{bitmask}}$ errors**, and **`0` interval-DP errors**.
- Exhaustive certification of Theorem 302.5 across all **`41,064` permutations** of $S_4, S_6, S_8$: `Haf == 0` count $= 0$, `characterization_err = 0`; exact $\operatorname{Haf}=1$ counts are **`20/24`** ($S_4$, vs `8` unimodal), **`464/720`** ($S_6$, vs `32` unimodal), and **`19,280/40,320`** ($S_8$, vs `128` unimodal).

**HVG Dimer Entropy $h_{\mathrm{dimer}} = \frac{1}{N}\ln\operatorname{Haf}(\mathrm{HVG}_N)$ (`200` trajectories each, exact `u128` DP, `[C]`):**

| Ensemble | $N=20$ | $N=40$ | $N=60$ | $N=100$ | $\operatorname{Haf}=1$ ($N=20$) | $\max \operatorname{Haf}(N=100)$ |
|---|---:|---:|---:|---:|---:|---:|
| **i.i.d. Unif$(0,1)$** | `0.07729` | `0.09161` | `0.09763` | **`0.10149`** | `9/200` | `2,419,200` |
| **`3x+1` ($x_0 \sim 2^{180}$)** | `0.05912` | `0.08011` | `0.08314` | **`0.08314`** | `36/200` | `652,800` |
| **`3x+1` Haar RW** | `0.06665` | `0.07493` | `0.07892` | `0.08325` | `31/200` | `1,066,932` |
| **`5x+1` ($x_0 \sim 2^{60}$)** | `0.06249` | `0.07072` | `0.06832` | **`0.07949`** | `31/200` | `7,006,080` |
| **`5x+1` Haar RW** | `0.05436` | `0.06849` | `0.07733` | `0.07634` | `50/200` | `2,149,888` |

### 3.2 Punctured Schreier Graphs $\mathcal{G}_p \setminus \{0\}$: Hafnian, Permanent, & $p = 13$ Planarity Anomaly

**Theorem 302.6 (Multiplicative Order Dimer & Cycle-Cover Lower Bounds on $\mathcal{G}_p \setminus \{0\}$, `[P]`):**  
On $(\mathbb{Z}/p\mathbb{Z})^\times$, the halving bijection $T_0(x) = x/2$ partitions the $p-1$ vertices into $c = (p-1)/\operatorname{ord}_p(2)$ disjoint cycles of length $r = \operatorname{ord}_p(2) \ge 3$. Consequently:
1. Whenever $\operatorname{ord}_p(2)$ is **even** ($p \in \{5, 11, 13, 17, 19\}$), every $T_0$-cycle admits $2$ matchings, forcing **$\operatorname{Haf}(\mathcal{G}_p \setminus \{0\}) \ge 2^{(p-1)/\operatorname{ord}_p(2)} \ge 2$ unconditionally**.
2. Every $T_0$-cycle admits $2$ orientations, and every perfect matching contributes $+1$ to the permanent via disjoint $2$-cycles, yielding $\operatorname{Perm}(\mathcal{G}_p \setminus \{0\}) \ge 2^{(p-1)/\operatorname{ord}_p(2)} + \operatorname{Haf}(\mathcal{G}_p \setminus \{0\})$ (attained with equality at $p=5$ `3x+1`: $2 + 2 = 4$, and at $p=7$ `5x+1`: $4 + 1 = 5$). $\square$

**Exact Punctured Census (`p3_pfaffian_hafnian_dimers.c`, `ryser_vs_brute_err = 0`, `punctured_iso_err = 0`, `[C]`):**

| $p$ | Map | $|V|$ | $|E|$ | $\operatorname{ord}_p(2)$ | $\operatorname{Haf}(\mathcal{G}_p \setminus \{0\})$ | $\operatorname{Perm}(\mathcal{G}_p \setminus \{0\})$ | Planarity / Kuratowski Witness |
|---:|---|---:|---:|---:|---:|---:|---|
| `5` | `3x+1` | `4` | `4` | `4` | `2` | `4` | **PLANAR** ($C_4$) |
| `5` | `3x+5` | `4` | `6` | `4` | `3` | `9` | **PLANAR** ($K_4$) |
| `5` | `5x+1` | `4` | `5` | `4` | `2` | `4` | **PLANAR** ($K_4 - e$) |
| `7` | `3x+1` | `6` | `8` | `3` (odd) | `2` | `8` | **PLANAR** |
| `7` | `5x+1` | `6` | `7` | `3` (odd) | **`1`** | `5` | **PLANAR** (unique dimer via bridge `{1-3}`!) |
| `11` | `3x+1` | `10` | `16` | `10` | `9` | `85` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,5,7\}, B=\{3,8,9\}$) |
| `11` | `5x+1` | `10` | `16` | `10` | `9` | `85` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,3,10\}, B=\{2,6,9\}$) |
| `13` | `3x+1` | `12` | `20` | `12` | `14` | `244` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,3,10\}, B=\{2,5,7\}$) |
| **`13`** | **`5x+1`** | **`12`** | **`20`** | **`12`** | **`11`** | **`241`** | **PLANAR!** Certified `10`-face embedding + Kasteleyn $\|\operatorname{Pf}(K)\| = 11$! |
| `17` | `3x+1` | `16` | `28` | `8` | `39` | `2,689` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,3,4\}, B=\{2,5,6\}$) |
| `17` | `5x+1` | `16` | `28` | `8` | `32` | `1,732` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,3,4\}, B=\{2,8,9\}$) |
| `19` | `3x+1` | `18` | `32` | `18` | `59` | `7,097` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,3,5\}, B=\{7,8,10\}$) |
| `19` | `5x+1` | `18` | `32` | `18` | `62` | `6,724` | **NON-PLANAR** ($K_{3,3}$: $A=\{1,2,5\}, B=\{4,10,12\}$) |

- **Zero Dimer-Free Primes:** Every graph in $p \in \{5, 7, 11, 13, 17, 19\}$ has $\operatorname{Haf} \ge 1$, hitting the minimum $\operatorname{Haf} = 1$ uniquely at `p = 7, 5x+1` where odd $\operatorname{ord}_7(2) = 3$ kills all pure-$T_0$ matchings and leaves a unique $T_1$-bridge dimer covering $\{(1,3),(2,4),(5,6)\}$.
- **Certified $p = 13$ Planarity Anomaly (`[P]`+`[C]`):** Despite having the same $(|V|=12, |E|=20)$ as non-planar $\mathcal{G}_{13}(3,1) \setminus \{0\}$ and exceeding non-planar $\mathcal{G}_{11} \setminus \{0\}$ (`|V|=10, |E|=16`), **$\mathcal{G}_{13}(5,1) \setminus \{0\}$ is planar**! Its explicit `10`-face spherical embedding — `[8,1,2,4]`, `[8,3,1]`, `[1,3,6,10,7]`, `[10,6,9]`, `[2,11,12]`, `[5,9,11,2,1,7]`, `[12,11,9,6]`, `[6,3,8,4,2,12]`, `[10,9,5]`, `[7,10,5]` — satisfies $V - E + F = 12 - 20 + 10 = 2$ with every edge traversed once in each direction (`emb_err = 0`), admits a verified Kasteleyn orientation on all `9` bounded faces (`k_face_err = 0`), and yields exact Bareiss determinant **$\det(K) = 121 \implies |\operatorname{Pf}(K)| = 11 = \operatorname{Haf}(\mathcal{G}_{13}(5,1)\setminus\{0\})$**! (Indeed, since `5` and `7` — the two neighbors of `0` — share face `[7,10,5]`, even the full unpunctured $\mathcal{G}_{13}(5,1)$ is planar!)

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Atlas & Honest Barrier (`p4_404_cycles_visibility_chromatic.c`)

Exact recovery of all **`404` primitive positive `3x+d` cycles** ($1 \le |d| \le 299$ odd, $3 \nmid d$, $x_{\min} < 200,000$: `5,943` nodes, `max K = 89`, `max x = 2,277,097`) + all **`3` `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`, `8` nodes): `0` formula errors (`edge_err = 0`, `circ_mop_err = 0`, `Thm_302_5_err = 0`).

### 4.1 Rooted & Circular HVG Flow / Dimer Rigidity

**Theorem 302.7 (Universal $x_{\min}$-Rooted Bridge & Even-Circular Dimer Lower Bound, `[P]`):**  
1. When any cycle $C$ of length $K \ge 2$ is canonically rooted at $y_0 = x_{\min}$, $y_0 < y_1$ blocks every $j \ge 2$ from seeing $0$, forcing **$\deg_{\mathrm{HVG}}(0) = 1$** (bridge $(0, 1)$) and **$F_{\mathrm{HVG}_{\min}}(k) \equiv 0$ identically** (`407/407` cycles certified!).
2. For any even $K \ge 4$, the circular HVG contains the even Hamiltonian cycle $0-1-\cdots-(K-1)-0$, which already decomposes into two disjoint perfect matchings $M_{\mathrm{even}}, M_{\mathrm{odd}}$; hence **$\operatorname{Haf}(\mathrm{HVG}_{\mathrm{cyc}}(C)) \ge 2$ unconditionally** (`0` minimal-dimer circular cycles!). $\square$

**Complete `407`-Cycle HVG / Flow / Dimer Summary (`[C]`):**
- **Unimodal cycles ($|E| = K - 1, c_2 = 0$, pure trees):** **`114/407`** (`28.0%`).
- **$x_{\max}$-rooted linear HVGs:** **`202/407`** (`49.6%`) are bridgeless ($F(3) > 0$), of which **`149/407`** (`36.6%`) are maximal outerplanar ($|E| = 2K - 3$, i.e., $x_{\max}$ is immediately preceded by the cycle's second-largest element!).
- **Circular HVG Flows ($K \ge 3$):** `229` cycles contain internal triangles ($F_{\mathrm{cyc}}(3) > 2$), peaking at **`3x+253 (K=89, x_min=13)`** with exact **$F_{\mathrm{cyc}}(3) = 2,404,862,156,250$** and **$F_{\mathrm{cyc}}(4) = 311,576,793,360,048,307,236,921,019,465,728$**.
- **Even-$K$ Dimer Census (`256` even-$K$ cycles):**
  - Linear $x_{\min}$-rooted minimal-dimer ($\operatorname{Haf} = 1$) cycles: **`146/256` (`57.0%`)**, attaining max length **$K = 24$** at **`3x-131 (K=24, S=38, x_min=7471)`** and **`3x+217 (K=24, S=51, x_min=17)`** (and $K = 22$ at `3x-25, x_min=113`).
  - Maximum linear dimer entropy: **$h = 0.15694$ ($\operatorname{Haf} = 9$)** at **`3x+265 (K=14, x_min=47)`**.
  - Maximum circular dimer entropy: **$h = 0.21375$ ($\operatorname{Haf} = 13$)** at **`3x+193 (K=12, x_min=31)`**.

### 4.2 Exact Raw-$x_t$ vs $\log_2 x_t$ NVG Chromatic & Clique Atlas

Minimum $\log_2$-NVG slope margin across all `407` cycles is `7.190e-07` (zero borderline ties); Raw-$x_t$ NVG uses exact `__int128` cross products:
- **Raw-$x_t$ NVG $\chi$ distribution:** `chi=2:29, 3:61, 4:76, 5:71, 6:59, 7:31, 8:30, 9:26, 10:9, 11:8, 12:3, 13:1, 14:2, 16:1` $\implies$ **`317/407` (`77.9%`) have $\chi \ge 4$** and **`241/407` (`59.2%`) have $\chi \ge 5$** (certified non-planar!).
- **$\log_2 x_t$ NVG $\chi$ distribution:** `chi=2:64, 3:102, 4:84, 5:77, 6:47, 7:18, 8:8, 9:5, 11:1, 14:1` $\implies$ **`241/407` (`59.2%`) have $\chi \ge 4$** and **`157/407` (`38.6%`) have $\chi \ge 5$**.
- **Unique Imperfect ($\chi > \omega$) Real-Cycle NVG Witness (`[C]`):** Across all `407` cycles, **`3x+263 (K=47, S=102, x_min=7)`** is the **SOLE** cycle with $\chi > \omega$ in Raw-$x_t$ NVG (**$\omega = 6 < \chi = 7$**!), while `0/407` violate $\chi = \omega$ in $\log_2 x_t$ NVG.
- **Empirical Confirmation of Theorem 302.2 (Sign-of-$d$ Dichotomy):**
  - Peak Raw-$x_t$ NVG: **`3x+281 (K=64, x_min=287, x_max=175165)`** hits `Raw (|E|=408, w=16, chi=16)` vs `Log (|E|=205, w=6, chi=6)`; even more starkly, **`3x+137 (K=18, x_min=503, x_max=106621)`** jumps from `Log (|E|=25, w=3, chi=3)` to **`Raw (|E|=98, w=11, chi=11)`** (`+8` chromatic jump from a $d > 0$ log-concave $a=1$ ascent!).
  - Peak $\log_2 x_t$ NVG: **`3x-131 (K=24, x_min=7471, x_max=1793597)`** hits **`Log (|E|=109, w=14, chi=14)`** (`Raw: |E|=133, w=14, chi=14`), and **ALL TOP `6` $\log_2$-NVG records have $d < 0$** (`3x-131` $\chi=14$, `3x-121` $\chi=11$, `3x-217`, `3x-131`, `3x-145`, `3x-77` all $\chi=9$) — directly driven by $x_1^2 - x_0 x_2 < 0$ on $d < 0$ ascents!
  - Even at $K = 3$, the canonical `5x+1` cycle **`{13, 33, 83}`** cleanly witnesses Theorem 302.2: Raw NVG $= K_3$ ($\chi = 3$) vs $\log_2$ NVG $= P_3$ ($\chi = 2$), with exact concavity gap $33^2 - 13 \cdot 83 = +10 = (3 \cdot 13 + 1)/4 > 0$!

| Canonical Real Cycle | $K, S$ | HVG $|E|$ $(c_1, c_2)$ | $a(\mathrm{HVG})$ | $\operatorname{Haf}_{\mathrm{lin}}$ | Raw NVG $(\omega, \chi, |E|)$ | $\log_2$ NVG $(\omega, \chi, |E|)$ |
|---|---|---|---:|---:|---|---|
| `3x-1` `{5, 7}` | `2, 3` | `1` `(1, 0)` | `2` | `1` | `(2, 2, 1)` | `(2, 2, 1)` |
| `3x-1` `x_min=17` | `7, 11` | `7` `(5, 1)` | `96` | — | `(4, 4, 12)` | `(4, 4, 12)` |
| `5x+1` `{1, 3}` | `2, 5` | `1` `(1, 0)` | `2` | `1` | `(2, 2, 1)` | `(2, 2, 1)` |
| `5x+1` `{13, 33, 83}` | `3, 7` | `2` `(2, 0)` | `4` | — | **`(3, 3, 3)`** | **`(2, 2, 2)`** |
| `5x+1` `{17, 43, 27}` | `3, 7` | `2` `(2, 0)` | `4` | — | `(2, 2, 2)` | `(2, 2, 2)` |

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 302 (`Test 329`)

1. **Order-Invariance & Haar Indistinguishability (`HVG` / `NVG` / `Dimer Entropy`):** Although HVG degree distributions, HVG dimer entropy $h_{\mathrm{dimer}}$, and Raw-vs-$\log_2$ NVG clique explosions cleanly separate `3x+1`, `5x+1`, and i.i.d. white noise, every trajectory-level visibility statistic matches its corresponding memoryless Haar geometric random walk (`3x+1`: HVG $\langle k\rangle = 3.380$ vs $3.393$, $h_{\mathrm{dimer}} = 0.0831$ vs $0.0833$; `5x+1`: $\langle k\rangle = 3.261$ vs $3.243$, $h_{\mathrm{dimer}} = 0.0795$ vs $0.0763$). Theorem 302.1 shows HVG chromatic polynomials reduce completely to running-record counts $(M_L, M_R)$, and Theorem 302.2 shows the Raw-vs-$\log_2$ NVG gap at finite altitude is governed purely by the local sign of $d$ on $a=1$ runs — which vanishes as $O(1/x_0)$ on high-altitude orbits and cannot distinguish a hypothetical high-altitude `3x+1` cycle ($x_{\min} > 2^{71}$) from a Haar-typical closed excursion.
2. **Modular Uniformity Barrier (`Chromatic`, `Flow`, `Hafnian`, `Permanent` of $\mathcal{G}_p$):** Beyond the finite prime exceptions ($p=5$ bipartite/degenerate, $p=7$ involutory bridge for `5x+1`, $p=11$ cross-map isomorphism, $p=13$ planarity anomaly for `5x+1`), the undirected Schreier graphs $\mathcal{G}_p(q, d)$ settle into a completely uniform regime for all $p \ge 11$ (`q=3` for $p \ge 7$): $|E_s| = 2p - 4$, $\chi = 3$, `0` bridges, positive nowhere-zero 3-flows, non-planar ($p \ge 17$), and positive punctured Hafnians. Moreover, by Theorem 302.3, every graph invariant of $\mathcal{G}_p(3, d)$ ($p \nmid d$) is **strictly blind to $d$** — so no chromatic polynomial, flow polynomial, root bound, or dimer count on $\mathcal{G}_p(3, d)$ can separate `3x+1` (conjectured cycle-free above `1`) from `3x-1` or `3x+d` (`404` real cycles).
3. **Verdict (Elimination Filter Test 329 — SEALED):** **`Gate-0 = 0`** global obstructions to nontrivial `3x+1` cycles. Continent 302 delivers complete, self-contained `[P]`/`[C]` combinatorial graph-invariant foundations across visibility graphs, chromatic/flow polynomials, and Kasteleyn/Hafnian dimer theory, while cleanly proving why none of these graph invariants can breach the Collatz cycle barrier.
