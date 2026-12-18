# Wave 151B — Continent 271 (Base-$b$ Digit-Iteration & Benford Circle-Covering Dynamics: All-Base $D_1^{(b)}$ Kill, 24 Zero-Float Decimal/Base-$b$ Fractal Kills up to $\dim_H=0.9031$, Multiplicative Persistence, Harshad/Happy & Exact Mod-9 IFF Theorem, Test 298) & Continent 272 (Harmonic Numbers & Boyd $p$-Adic Trees $J_p$, 10/10 $A_p$ Benford Kills, Apéry/Delannoy/Motzkin/Schröder/Padovan/Perrin Rigidity & Greedy Egyptian-Fraction Collapse vs. Sylvester Cascade, Test 299)

> **Wave:** 151B (Continents `271–272`, Elimination Filter Tests `298–299`, **Candidate Dossier `#102`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 271 (Test 298): Base-$b$ Digit-Iteration & Benford Circle-Covering Dynamics

# Wave 151B-A — Continent 271 (Test 298): Base-`b` Digit-Iteration Dynamics, Benford Circle-Covering Kills, Harshad/Niven, Happy/Sad Basins, & Multiplicative Persistence

> **Status:** Stage-1 Fast-Kill, Exact Proof & Certified Computation (`0` LOC Lean; all `7` replay stages verified exit `0` under strict memory/time bounds).  
> **Scope:** Base-`b` digit-iteration observables along the accelerated odd Syracuse map $T(x) = (3x + 1)/2^{a(x)}$ ($a(x) = v_2(3x + 1) \ge 1$, unrestricted $\Delta = \infty$): (i) Benford circle-covering kills on $\mathbb{T}_b = \mathbb{R}/\mathbb{Z}$ for all-odd-digit integers $O_b$ ($2 \nmid M_b(x_t)$), zero-free integers $Z_b$ ($M_b(x_t) > 0$), all $10$ single-missing-digit decimal fractals $D_d$ ($\dim_H = \log_{10} 9 \approx 0.9542$) and all $45$ two-missing-digit decimal fractals $D_{d_1,d_2}$ ($\dim_H = \log_{10} 8 \approx 0.9031$), plus multiplicative persistence $\mathrm{MP}_{10}(x_t)$; (ii) base-$b$ Niven/Harshad numbers ($s_b(x_t) \mid x_t$); (iii) base-$b$ Happy/Sad basins ($S_2^{(b)}(x_t)$); (iv) the exact mod-$9$ digital-root subset automaton and complete audit of all **$404$** real primitive nontrivial positive $3x \pm d$ cycles ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, **$5{,}943$** nodes, $\max x = 2{,}277{,}097$) plus all $3$ known $5x + 1$ cycles; and (v) an honest barrier synthesis separating proved Benford/modular kills from non-periodic Haar-mixing walls.  
> **Epistemic Tags:** `[P]` = self-contained elementary proof (zero Baker/Rhin/Barina), `[C]` = exact-integer or exhaustive finite computation, `[R]` = exact forensic unmasking / refutation of an apparent statistical signal, `[H]` = heuristic / open barrier.

---

## Executive Summary & Headline Results

| # | Result | Epistemic Status | Key Quantitative Bound / Gate-0 Calibration |
|---|---|---|---|
| **1** | **Universal All-Base $D_1^{(b)}$ Divergence Kill & Cycle Rigidity** | **`[P]`** | 3-line proof: for **every base $b \ge 3$**, $T(x) < 2b^L$ forbids digit-length growth inside $1$-free integers $D_1^{(b)}$ ($\dim_H = \log_b(b-1) \to 1$; decimal $D_1$: $\dim_H = 0.95424$). **Zero divergent orbits** exist in $D_1^{(b)}$, and every decimal $D_1$ cycle has constant digit length $L$, $x_{\max}/x_{\min} < 5$, and $a_t \in \{1, 2, 3\}$ ($\Delta_{\max} = 3$). Gate-0: `3x-1` $\{5, 7\}$ ($L=1$) and `3x+5` $\{23, 37, 29\}$ ($L=2$) live inside $D_1$, while `5x+1` ($2.5 > 2$) escapes. |
| **2** | **24 Zero-Float Exact-Integer Benford Circle-Covering Kills ($\Delta = \infty$)** | **`[P]`+`[C]`** | **Unconditionally kills BOTH all nontrivial $3x+1$ cycles AND all divergent orbits** (zero Baker/Rhin/Barina; `179,322` sound edges verified in pure big-integer Python + direct check of all `24,999` odd $3 \le x < 50{,}000$):<br>• **All-odd-digit $O_b$ ($2 \nmid M_b$)** for **all 5 even bases** $b \in \{4, 6, 8, 10, 12\}$: decimal $O_{10}$ ($\dim_H = 0.6990$) killed from $X_0 = 50$ ($\mu^* \ge 1.7142$) and with a **6-valued potential** ($\operatorname{span}\Phi = 5$, $\mu^* \ge 2$) at $X_0 = 1000$. Gate-0: **`13 / 404`** real cycles (`3x-1` $\{5,7\}$, `3x+19` $\{5,17,35,31,7\}$, `3x+97` $\{13,17,37\}$, ...) plus `5x+1` $\{1,3\}$ live inside $O_{10}$.<br>• **Zero-free $Z_b$ ($M_b > 0$)** for $b \in \{2, 3, 4, 5\}$: newly killing **$Z_4$** ($\dim_H = 0.7925$, $\mu^* \ge 2.6666$) and **$Z_5$** ($\dim_H = 0.8614$, $\mu^* \ge 1.6538$). Gate-0: `9, 14, 19 / 404` cycles live in $Z_3, Z_4, Z_5$.<br>• **$15 / 45$ Two-Missing-Digit Decimal Fractals $D_{d_1,d_2}$** ($\dim_H = \log_{10} 8 = 0.90309$): **all $9$ pairs $D_{1,d}$** ($d \ne 1$) plus $D_{0,2}, D_{2,3}, D_{2,4}, D_{2,6}, D_{2,9}, D_{3,6}$ ($\mu^*$ up to $1.8846$ for $D_{1,5}$). Gate-0: **`53 / 404`** real cycles (`13.12%`) live inside these $15$ killed fractals! |
| **3** | **Exact $a_t = 1$ Rotation Bounds & Single-Digit Phase Transition ($D_0..D_9$)** | **`[P]`+`[C]`** | On $\mathbb{T}_{10}$, $a_t = 1$ is a pure irrational rotation by $\alpha_{10} = \log_{10}(3/2) \approx 0.176091$. Every $D_d$ ($d=0..9$) forbids an open arc, giving finite max consecutive $a_t = 1$ steps $L_1(D_d) \in \{3, 4, 9, 15, 15, 15, 21, 38, 55\}$ ($d=1..9$, $k=1$) and $L_1(D_0) = 51$ ($k=2$). Honest barrier: $D_1$ retains a `{1,2}`-core of `3,955 / 8,000` bins at $k=4$ (exact criticality $\mu^* = \log_2 3$), and $D_0, D_2..D_9$ allow wrapping `(1,2)` orbits ($\mu^* \le 1.485$). |
| **4** | **Multiplicative Persistence $\mathrm{MP}_{10}(x_t)$ & Local Zero-Carry Forensics** | **`[P]`+`[C]`+`[R]`** | Proves $\{x \ge 10 : \mathrm{MP}_{10}(x) \ge 3\} \subset O_{10} \cup D_{0,5}$ (`0 / 1,000,000` violations). Forensically explains the apparent `+67.72σ` (`3x+1`) / `+95.70σ` (`3x+5`) lag-1 $\mathrm{MP}_{10}$ correlation as **local base-10 zero-digit carry persistence** under $3/2$ and $3/4$: even on fixed 6-digit pairs with $5 \nmid xy$, `has-zero-digit` has `r = +0.1622 (+90.35σ)` on `3x+1` vs `2.74×` smaller `+0.0592 (+29.14σ)` on `5x+1`. Exactly **`1 / 404`** real cycle (`3x-217`, length 6) has pure $\mathrm{MP}_{10} \ge 3$. |
| **5** | **Base-$b$ Niven/Harshad Structural Laws & Coprimality Repulsion** | **`[P]`+`[C]`+`[R]`** | Proves odd binary Harshad $x > 1$ is pure Odious & strictly composite ($\min 21$); for $t \ge 1$ ($3 \nmid x_t$), $3 \nmid s_2(x_t)$ and $s_2(x_t) \ge 5$ ($\min 55$); for $b \in \{4, 7, 10\}$, $3 \nmid x_t \Rightarrow 3 \nmid s_b(x_t)$; odd $3$-Harshad $x_t > 1$ ($t \ge 1$) is composite (`0` violations `< 2,000,000`). Unmasks `-10.82σ` ($b=2$) and `-13.20σ` ($b=3$) lag-1 anticorrelation as $\gcd(x, T(x)) = 1$ small-prime repulsion, flipping to `+7.89σ` on `3x+5` ($b=10$) where $5 \mid x \iff 5 \mid T(x)$. Max acyclic `3x+1` chains ($x_t > 1, 3 \nmid x_t$): $L = 4$ ($b=2,3,4$), $L = 3$ ($b=6,8,10$). |
| **6** | **Base-$b$ Happy/Sad Basins, Gilmer Swings, & Base-3 Carry Anti-Phase** | **`[P]`+`[C]`+`[R]`** | Exhaustively classifies all $S_2^{(b)}$ attractors for $b \in \{2,3,4,5,6,10\}$ ($b=2,4$ are $100\%$ happy). On base 10, $H_{10}(x_t)$ mixes cleanly (`z = +1.77` overall, `z = +0.91` inside $[2^{19}, 2^{20})$). Forensically kills `5x+1` $b=5$ `+8.32σ / +20.72σ` as pure Gilmer dyadic drift (`53.8% -> 34.3%`; drops to `-1.22σ / -0.81σ` in $[2^{19}, 2^{20})$). Discovers genuine base-3 carry anti-phase on `3x+1`: exact identity $S_2^{(3)}(3x+1) = S_2^{(3)}(x) + 1$ yields `corr(S_2^(3)(x), S_2^(3)((3x+1)/2)) = +0.5517 (+112.94σ)` with shift `+6.04`, flipping $H_3$ into anti-phase `r = -0.1132 (-23.17σ)`. |
| **7** | **Complete IFF Mod-9 Digital-Root Theorem (`23 / 63` Subsets Killed)** | **`[P]`+`[C]`** | **6-line exact proof (`X_0 = 3`, zero finite check):** a nonempty digital-root subset $S \subseteq \{1,2,4,5,7,8\}$ is unconditionally killed for `3x+1` cycles & divergence **iff** $8 \notin S$ and $\{2,4\} \not\subseteq S$. Yields `5/6` singletons, `9/15` pairs, `7/20` triples, and `2/15` size-4 subsets (`{1,2,5,7}` and `{1,4,5,7}`, each `66.67%` of $3 \nmid x$ odd integers!). Gate-0: **`83 / 404`** (`20.54%`) real cycles live inside `3x+1`-killed mod-9 subsets. |

---

## 1. Pillar 1 — Benford Circle-Covering Kills & Multiplicative Persistence

### 1.1 Exact Benford Circle Dynamics on $\mathbb{T}_b = [0, 1)$

For base $b \ge 3$ and odd $x \ge 1$, define the logarithmic mantissa $\theta_b(x) := \{\log_b x\} \in \mathbb{T}_b = [0, 1)$. Under $x_{t+1} = T(x_t) = (3x_t + 1)/2^{a_t}$ with unrestricted $a_t = v_2(3x_t + 1) \ge 1$:
$$\theta_b(x_{t+1}) \equiv \theta_b(x_t) + \alpha_{b,a_t} + \varepsilon_b(x_t) \pmod 1,$$
where $\alpha_{b,a} := \{\log_b(3/2^a)\}$ and $0 < \varepsilon_b(x_t) = \log_b\!\left(1 + \frac{1}{3x_t}\right) \le \log_b\!\left(1 + \frac{1}{3X_0}\right)$ whenever $x_t \ge X_0$.

Crucially, unlike base-$2$ mantissas (where dividing by $2^{a_t}$ leaves $\theta_2$ invariant), dividing by $2^{a_t}$ on $\mathbb{T}_b$ ($b$ not a power of $2$) shifts $\theta_b$ by $-a_t \log_b 2 \pmod 1$, while every jump of size $a_t$ pays valuation weight $a_t$. Furthermore, for $a_t = 1$, the map $\theta_{10} \mapsto \theta_{10} + \log_{10}(3/2) \pmod 1$ is a **pure irrational rotation** by $\alpha_{10} = \log_{10}(3/2) = 0.176091259\ldots$ (not a doubling map).

### 1.2 Theorem 1.1 (Universal All-Base $D_1^{(b)}$ Divergence Kill & Cycle Rigidity) `[P]`

Let $b \ge 3$ be any integer base, and let $D_1^{(b)} \subset \mathbb{N}_+$ be the set of positive integers whose base-$b$ expansion contains no digit `1` (Hausdorff dimension $\dim_H(D_1^{(b)}) = \log_b(b - 1) \to 1$ as $b \to \infty$; for $b = 10$, $\dim_H(D_1) = \log_{10} 9 = 0.9542425\ldots$).

1. **Zero Divergent Orbits (`[P]`):** Let $x \in D_1^{(b)}$ have $L \ge 1$ base-$b$ digits, so $2b^{L-1} \le x \le b^L - 1$. Then
   $$T(x) = \frac{3x + 1}{2^{a(x)}} \le \frac{3(b^L - 1) + 1}{2} = \frac{3}{2}b^L - 1 < 2b^L.$$
   If $T(x) \ge b^L$, then $b^L \le T(x) < 2b^L$, forcing the leading base-$b$ digit of $T(x)$ to be `1`, contradicting $T(x) \in D_1^{(b)}$. Hence $T(x) \in D_1^{(b)} \implies T(x) < b^L$, so $L(T(x)) \le L(x)$. By induction, every orbit remaining in $D_1^{(b)}$ is strictly bounded above by $b^{L(x_0)}$; **no divergent orbit exists in $D_1^{(b)}$ for any base $b \ge 3$.**
2. **Decimal Cycle Rigidity (`[P]`):** On any cycle $(x_t) \subset D_1$ ($b = 10$), non-increasing $L(x_t)$ must be strictly constant: $L(x_t) \equiv L$, so $2 \cdot 10^{L-1} \le x_t < 10^L$ and $x_{\max}/x_{\min} < 5$. Moreover, for any $a \ge 4$,
   $$\frac{3x_t + 1}{2^a} \le \frac{3(10^L - 1) + 1}{16} < 1.875 \cdot 10^{L-1} < 2 \cdot 10^{L-1},$$
   which strictly decreases $L$. Therefore **every cycle in $D_1$ satisfies $a_t \in \{1, 2, 3\}$ everywhere** ($\Delta_{\max} = 3$; zero $a_t \ge 4$ steps).
3. **Gate-0 Calibration (`[P]`+`[C]`):** The exact same upper bound holds for `3x - 1` and `3x + d` ($b^L > d - 3$), explaining why `3x - 1` $\{5, 7\}$ ($L=1$, $a=(1,2)$) and `3x + 5` $\{23, 37, 29\}$ ($L=2$, $a=(1,2,2)$) exist inside $D_1$ with constant $L$ and $a_t \in \{1, 2\}$. In contrast, for **`5x + 1`**, $(5(b^L - 1) + 1)/2 = 2.5 b^L - 2 > 2b^L$ jumps straight over $[b^L, 2b^L)$ into $[2b^L, 2.5b^L)$ (so $D_1^{(b)}$ does not block `5x + 1` divergence; forbidding both `1` and `2` restores $2.5 < 3$).

### 1.3 Theorem 1.2 (Zero-Float Exact-Integer Benford Circle-Covering Kills, $\Delta = \infty$) `[P]`+`[C]`

**Method (100% Sound, Zero Floating-Point Trust):** Partition $\mathbb{T}_b = [0, 1)$ into $N$ half-open bins $I_j = [j/N, (j+1)/N)$. Fix prefix depth $k \ge 1$ and threshold $X_0 \ge b^{k-1}$ (ensuring every $x \ge X_0$ has at least $k$ base-$b$ digits).
1. **Exact Dead Bins:** Merge contiguous forbidden $k$-digit prefixes $[p_{\mathrm{start}}, p_{\mathrm{end}}) \subseteq [b^{k-1}, b^k)$. Bin $j$ is marked dead only when exact big-integer exponentiation certifies
   $$p_{\mathrm{start}}^N \le b^{(k-1)N + j} \quad\text{and}\quad b^{(k-1)N + j + 1} \le p_{\mathrm{end}}^N,$$
   guaranteeing $I_j \subseteq [\log_b(p_{\mathrm{start}}/b^{k-1}), \log_b(p_{\mathrm{end}}/b^{k-1}))$, so no $x \ge X_0$ in the target fractal can land in $I_j$.
2. **Exact Sound Transitions ($\Delta = \infty$):** For each $a \in \{1, \dots, A_{\max}\}$ ($A_{\max} = 10$), exact big-integer exponentiation finds $(q_a, s_{\min}[a], s_{\max}[a])$ certifying $s_{\min}[a]/N \le \alpha_{b,a}$ and $\alpha_{b,a} + \log_b(1 + 1/(3X_0)) \le s_{\max}[a]/N$. Since $\lfloor u + v \rfloor \in [\lfloor u \rfloor + \lfloor v \rfloor,\; \lfloor u \rfloor + \lceil v \rceil]$, every $x \ge X_0$ in bin $j$ with $a(x) = a$ transitions into $j' \in \{(j + s) \bmod N : s_{\min}[a] \le s \le s_{\max}[a]\}$. For $a(x) \ge A_{\max} + 1$, a universal catch-all edge of weight $A_{\max} + 1$ connects every surviving bin $u \in V$ to every surviving bin $v \in V$.
3. **Exact Potential Contraction:** An integer potential $\Phi : V \to \mathbb{Z}_{\ge 0}$ and coprime integers $(P, Q)$ satisfying
   $$Q \cdot w(u, v) + \Phi(u) - \Phi(v) \ge P \quad (\forall\text{ sound edges } (u \to v, w)), \qquad 2^P X_0^Q > (3X_0 + 1)^Q$$
   unconditionally force:
   - **No nontrivial cycles with $x_{\min} \ge X_0$:** telescoping $\Phi$ around any $m$-cycle gives $2^{\sum a_t} \ge 2^{Pm/Q} > (3 + 1/X_0)^m \ge \prod (3 + 1/x_t) = 2^{\sum a_t}$, contradiction.
   - **No divergent orbits:** choosing $t_0$ with $x_t \ge X_0$ for all $t \ge t_0$, telescoping gives $x_{t_0 + T} \le x_{t_0} \cdot 2^{\operatorname{span}(\Phi)/Q} \cdot \bigl((3 + 1/X_0)/2^{P/Q}\bigr)^T \to 0$, contradicting $x_t \ge 1$.
   - **Closure below $X_0$:** direct finite verification proves every odd $3 \le x < 50{,}000$ (`24,999` values) reaches $1$.

Running `p1_cert_gen.c` and independently auditing all `179,322` sound edges in zero-float `p1_cert_verify.py` yields **24/24 certified kills** across three families (plus the 1-line analytic kill of binary zero-free $Z_2 = \{2^k - 1\}$: $T(2^k - 1) = 3 \cdot 2^{k-1} - 1$ contains a `0` bit for every $k \ge 3$):

| Family / Fractal | Base $b$ | $\dim_H$ | $(k, N, X_0)$ | Alive $V/N$ | Certified $\mu^* \ge P/Q$ | $\operatorname{span}(\Phi)$ | Sound Edges | Gate-0 Real Cycles (`404` + `5x+1`) |
|---|---:|---:|---|---:|---:|---:|---:|---|
| **`O_4`** (all-odd base 4) | 4 | 0.5000 | `(3, 600, 100)` | `105/600` | `15/4 = 3.75000` | `29` | `745` | — |
| **`O_6`** (all-odd base 6) | 6 | 0.6131 | `(3, 600, 100)` | `120/600` | `30833/10000 = 3.08330` | `79,163` | `648` | — |
| **`O_8`** (all-odd base 8) | 8 | 0.6667 | `(2, 600, 100)` | `199/600` | `33333/10000 = 3.33330` | `76,665` | `1,907` | — |
| **`O_10` (sharp $X_0$)** | 10 | 0.6990 | `(2, 800, 50)` | `259/800` | `8571/5000 = 1.71420` | `27,846` | `3,555` | **`13/404`** (`3x-1` $\{5,7\}$, ...) + `5x+1` $\{1,3\}$ |
| **`O_10` (minimal $\Phi$)** | 10 | 0.6990 | `(2, 800, 1000)` | `259/800` | **`2/1 = 2.00000`** | **`5`** | `1,732` | *(6-valued potential $\Phi \in \{0..5\}$!)* |
| **`O_12`** (all-odd base 12) | 12 | 0.7211 | `(2, 800, 100)` | `271/800` | `10333/5000 = 2.06660` | `39,329` | `2,603` | — |
| **`Z_3`** (zero-free base 3) | 3 | 0.6309 | `(3, 600, 100)` | `236/600` | `3857/2000 = 1.92850` | `6,284` | `3,256` | `9/404` (`3x-1` $\{5,7\}$) |
| **`Z_4`** (zero-free base 4) | 4 | 0.7925 | `(3, 600, 100)` | `319/600` | `13333/5000 = 2.66660` | `41,665` | `4,780` | `14/404` |
| **`Z_5`** (zero-free base 5) | 5 | 0.8614 | `(5, 4000, 10000)` | `1785/4000` | `8269/5000 = 1.65380` | `46,725` | `16,249` | `19/404` |
| **`D_{0,1}`** (missing 0,1) | 10 | 0.9031 | `(3, 2000, 10000)` | `933/2000` | `17333/10000 = 1.73330` | `73,988` | `8,670` | `10/404` (`3x-1` $\{5,7\}$, `3x+5` $\{23,37,29\}$) |
| **`D_{0,2}`** (missing 0,2) | 10 | 0.9031 | `(3, 2000, 10000)` | `1141/2000` | `731/400 = 1.82750` | `3,668` | `13,012` | `32/404` (`3x+5` $\{19,31,49\}$) |
| **`D_{1,2}`** (missing 1,2) | 10 | 0.9031 | `(3, 2000, 10000)` | `726/2000` | `9/5 = 1.80000` | `46` | `5,118` | `5/404` |
| **`D_{1,3}`** (missing 1,3) | 10 | 0.9031 | `(3, 2000, 10000)` | `853/2000` | `4621/2500 = 1.84840` | `22,872` | `7,196` | `3/404` |
| **`D_{1,4}`** (missing 1,4) | 10 | 0.9031 | `(3, 2000, 50000)` | `892/2000` | `15853/10000 = 1.58530` | `23,149` | `7,939` | `9/404` |
| **`D_{1,5}`** (missing 1,5) | 10 | 0.9031 | `(3, 2000, 10000)` | `916/2000` | **`9423/5000 = 1.88460`** | `45,575` | `8,214` | `3/404` |
| **`D_{1,6}`** (missing 1,6) | 10 | 0.9031 | `(3, 2000, 10000)` | `931/2000` | `4189/2500 = 1.67560` | `13,371` | `8,628` | `5/404` |
| **`D_{1,7}`** (missing 1,7) | 10 | 0.9031 | `(3, 2000, 10000)` | `951/2000` | `1653/1000 = 1.65300` | `5,385` | `9,086` | `2/404` |
| **`D_{1,8}`** (missing 1,8) | 10 | 0.9031 | `(3, 2000, 50000)` | `958/2000` | `7931/5000 = 1.58620` | `11,551` | `9,193` | `8/404` |
| **`D_{1,9}`** (missing 1,9) | 10 | 0.9031 | `(3, 2000, 50000)` | `954/2000` | `15853/10000 = 1.58530` | `21,443` | `9,119` | `4/404` |
| **`D_{2,3}`** (missing 2,3) | 10 | 0.9031 | `(3, 2000, 10000)` | `941/2000` | `4189/2500 = 1.67560` | `13,371` | `8,837` | `14/404` |
| **`D_{2,4}`** (missing 2,4) | 10 | 0.9031 | `(3, 2000, 10000)` | `1049/2000` | `4573/2500 = 1.82920` | `22,617` | `10,888` | `25/404` |
| **`D_{2,6}`** (missing 2,6) | 10 | 0.9031 | `(3, 2000, 10000)` | `1099/2000` | `4189/2500 = 1.67560` | `19,725` | `11,966` | `29/404` |
| **`D_{2,9}`** (missing 2,9) | 10 | 0.9031 | `(3, 2000, 50000)` | `1120/2000` | `15853/10000 = 1.58530` | `25,590` | `12,608` | `17/404` |
| **`D_{3,6}`** (missing 3,6) | 10 | 0.9031 | `(3, 2000, 10000)` | `1165/2000` | `17567/10000 = 1.75670` | `92,412` | `13,373` | `17/404` |

**Why Gate-0 Control Cycles Survive These Kills (`[P]`):** `3x - 1` $\{5, 7\} \subset O_{10} \cap D_{0,1}$ has $x < 10$ (below the $k = 2, 3$ prefix threshold) and negative $\varepsilon(x) < 0$ allowing $S/m = 3/2 < \log_2 3$. Likewise `3x + 5` $\{23, 37, 29\} \subset D_{0,1}$ and $\{19, 31, 49\} \subset D_{0,2}$ have $x < 100$ and large $+5/(3x)$ allowing $S/m = 5/3 = 1.6667 > \log_2 3$. In total, **`53 / 404`** (`13.12%`) real primitive $3x \pm d$ cycles live inside the union of our $15$ killed $D_{d_1,d_2}$ fractals — confirming 100% non-vacuity.

### 1.4 Single-Missing-Digit $D_d$ ($d = 0..9$): Exact $a_t = 1$ Rotation Bounds & Honest Phase Transition `[P]`+`[C]`

Because $a_t = 1$ acts on $\mathbb{T}_{10}$ as the pure irrational rotation $+\alpha_{10} = +\log_{10}(3/2)$, the Three-Distance Theorem bounds consecutive $a_t = 1$ steps inside **every** $D_d$ ($d = 0..9$) by an exact finite constant $L_1(D_d)$ (in the zero-$\varepsilon$ limit; for $x \ge X_0$, small $\varepsilon > 0$ cannot create a periodic $a_t = 1$ orbit since $2^m < 3^m$). At the same time, **multi-step `{1, 2}` dynamics create a sharp phase transition** between single-digit $D_d$ ($\dim_H = 0.9542$) and two-digit $D_{d_1,d_2}$ ($\dim_H = 0.9031$):

| Decimal Fractal $D_d$ | Forbidden Arc(s) on $\mathbb{T}_{10}$ | Total Forbidden Measure | Exact Continuous Max $a=1$ Steps $L_1(D_d)$ | Unbounded-`a` Pure-Benford $\mu^*$ ($k \le 4$) | Longest `3x+1` Chain ($3 \le x < 2\text{M}$) | Gate-0 `3x-1` / `3x+5` / `5x+1` |
|---|---|---:|---:|---:|---:|---|
| **$D_0$** (zero-free) | $9$ $k=2$ arcs $[\log_{10} m, \log_{10}(m+0.1))$ | `11.968%` | `51` | `1.120` (survives) | `33` (`x0=1755167`) | `3x-1`, `3x+5`, `5x+1` all have cycles |
| **$D_1$** (no `1`) | $[0, \log_{10} 2)$ | `30.103%` | **`3`** | **`1.5847` (critical $\log_2 3$; divergence KILLED!)** | `13` (`x0=350073`) | `3x-1` $\{5,7\}$, `3x+5` $\{23,37,29\}$ |
| **$D_2$** (no `2`) | $[\log_{10} 2, \log_{10} 3)$ | `17.609%` | `4` | `1.484` (survives) | `28` (`x0=1948049`) | `3x-1`, `3x+5`, `5x+1` have cycles |
| **$D_3$** (no `3`) | $[\log_{10} 3, \log_{10} 4)$ | `12.494%` | `9` | `1.241` (survives) | `20` (`x0=19041`) | `3x-1` $\{5,7\}$ |
| **$D_4$** (no `4`) | $[\log_{10} 4, \log_{10} 5)$ | `9.691%` | `15` | `1.152` (survives) | `30` (`x0=886873`) | `3x-1`, `3x+5`, `5x+1` have cycles |
| **$D_5$** (no `5`) | $[\log_{10} 5, \log_{10} 6)$ | `7.918%` | `15` | `1.111` (survives) | `24` (`x0=70899`) | `3x+5`, `5x+1` have cycles |
| **$D_6$** (no `6`) | $[\log_{10} 6, \log_{10} 7)$ | `6.695%` | `15` | `1.120` (survives) | `30` (`x0=717513`) | `3x-1`, `3x+5`, `5x+1` have cycles |
| **$D_7$** (no `7`) | $[\log_{10} 7, \log_{10} 8)$ | `5.799%` | `21` | `1.115` (survives) | `19` (`x0=165201`) | `3x+5` $\{19,31,49\}$, `5x+1` $\{13,33,83\}$ |
| **$D_8$** (no `8`) | $[\log_{10} 8, \log_{10} 9)$ | `5.115%` | `38` | `1.057` (survives) | `49` (`x0=696207`) | `3x-1`, `3x+5`, `5x+1` have cycles |
| **$D_9$** (no `9`) | $[\log_{10} 9, 1)$ | `4.576%` | `55` | `1.152` (survives) | `32` (`x0=803601`) | `3x-1`, `5x+1` have cycles |

**Mechanism of the Phase Transition (`[P]`+`[C]`):** On an interval $J \subset \mathbb{T}_{10}$ of length $|J| \ge \log_{10}(3/2) + \log_{10}(4/3) = \log_{10} 2 = 0.30103$, bouncing back and forth using $a \in \{1, 2\}$ without wrapping has exact balance $n_2/n_1 = (\log_2 3 - 1)/(2 - \log_2 3)$ and exact mean $(n_1 + 2n_2)/(n_1 + n_2) = \log_2 3$. In $D_1$, $[\log_{10} 2, 1)$ has length $0.69897 > 0.30103$, and even after pruning all $k = 4$ forbidden `1`-arcs (`N = 8,000`), a `{1, 2}`-core of `3,955 / 8,000` bins survives (`\mu^* = \log_2 3` critical wall). Removing **any** second digit $d \in \{0, 2..9\}$ shatters the `{1, 2}`-core (`0 / 2,000` bins for $D_{0,1}, D_{1,2}, D_{1,4}, D_{0,2}, D_{3,6}$) or pushes every surviving cycle strictly above $\log_2 3$ ($D_{1,9}, D_{2,9}$), sealing all $15$ pairs unconditionally. Across zero-free bases $Z_b$ ($3 \le x < 500{,}000$), longest `3x+1` chains reflect the exact kill boundary: $Z_3: L=6$, $Z_4: L=4$, $Z_5: L=13$ (all three killed!) vs $Z_6: 22$, $Z_7: 20$, $Z_8: 26$, $Z_9: 36$, $Z_{10}: 31$, $Z_{11}: 30$, $Z_{12}: 61$.

### 1.5 Multiplicative Persistence $\mathrm{MP}_{10}(x_t)$ & Local Zero-Carry Forensics `[P]`+`[C]`+`[R]`

- **Theorem 1.3 (Exact $\mathrm{MP}_{10} \ge 3$ Decomposition `[P]`):** Every integer $x \ge 10$ with $\mathrm{MP}_{10}(x) \ge 3$ contains no `0` digit (else $M_{10}(x) = 0 \Rightarrow \mathrm{MP}_{10}(x) = 1$) and cannot contain both `5` and an even digit $\{2, 4, 6, 8\}$ (else $10 \mid M_{10}(x) \Rightarrow M_{10}(M_{10}(x)) = 0 \Rightarrow \mathrm{MP}_{10}(x) \le 2$). Hence
  $$\{x \ge 10 : \mathrm{MP}_{10}(x) \ge 3\} \;\subset\; O_{10} \;\cup\; D_{0,5}.$$
  Verified with **`0` violations** across all `1,000,000` odd $x < 2{,}000{,}000$ (`p1_mp_and_baseb.c`). Because $O_{10}$ is killed (Theorem 1.2), any nontrivial $3x + 1$ cycle or divergent orbit with $\mathrm{MP}_{10}(x_t) \ge 3$ must enter $D_{0,5}$ (in particular, cannot stay divisible by `5`, since `5 \mid x_t \Rightarrow x_t \in O_{10}`).
- **Exact Census (`odd x < 2,000,000`, `N = 1,000,000` `[C]`):**
  - Distribution: $\mathrm{MP}=0$: `5` (`0.001%`), $\mathrm{MP}=1$: `373,040` (`37.304%`), $\mathrm{MP}=2$: `409,825` (`40.983%`), $\mathrm{MP}=3$: `122,547` (`12.255%`), $\mathrm{MP}=4$: `64,842` (`6.484%`), $\mathrm{MP}=5$: `24,032` (`2.403%`), $\mathrm{MP}=6$: `3,685` (`0.368%`), $\mathrm{MP}=7$: `2,024` (`0.202%`). Cumulative: $\mathrm{MP} \ge 2$: `62.696%`; $\mathrm{MP} \ge 3$: `21.713%`; $\mathrm{MP} \ge 4$: `9.458%`.
  - Longest `3x+1` chains ($x \ge 3$): $\mathrm{MP} \ge 2$: $L = 33$ (`x0=1755167`); $\mathrm{MP} \ge 3$: $L = 10$ (`x0=444127`); $\mathrm{MP} \ge 4$: $L = 6$ (`x0=177321`). Controls reach $L = 37/12/7$ (`3x-1`), $37/12/6$ (`3x+5`), $27/12/7$ (`5x+1`).
- **Forensic Unmasking of `+67.72σ` Lag-1 Persistence (`[R]`):** Unstratified lag-1 Pearson correlation of $\mathrm{MP}_{10}(x_t)$ is $r = +0.06772$ ($+67.72\sigma$) on `3x+1`, $+0.08475$ ($+84.75\sigma$) on `3x-1`, $+0.09570$ ($+95.70\sigma$) on `3x+5`, and $+0.04186$ ($+41.86\sigma$) on `5x+1`. Stratifying strictly to **fixed 6-digit pairs** ($x, T(x) \in [10^5, 10^6)$) with $5 \nmid xy$ (`p5_forensics.c`) shows the signal does **not** vanish (`3x+1: r = +0.09621, +41.52σ`; `3x-1: +0.10450, +45.10σ`; `3x+5: +0.08073, +40.23σ`; `5x+1: +0.02852, +12.55σ`). Direct zero-digit tracking exposes the exact arithmetic cause: **local base-10 zero-carry persistence**. Under $x \mapsto (3x \pm d)/2$ or $(3x \pm d)/4$, multiplying small digit blocks (`00, 01, 02`) by `3` and dividing by `2` or `4` preserves internal zeros (`has-zero-digit` lag-1 `r = +0.16216, +90.35σ` on `3x+1`; `+0.17704, +98.64σ` on `3x-1`; `+0.15191, +84.64σ` on `3x+5`), whereas multiplying by `5` (a divisor of `10`) maps every odd digit to `5` and scrambles zero positions, cutting zero-persistence by `2.74×` (`r = +0.05924, +29.14σ` on `5x+1`)!

---

## 2. Pillar 2 — Base-$b$ Niven / Harshad Numbers ($s_b(x_t) \mid x_t$)

### 2.1 Theorem 2.1 (Exact Base-2 & Base-$b$ Harshad Structural Laws) `[P]`

Let $s_b(x)$ be the base-$b$ digit sum of $x$.
1. **Binary Harshad (`b = 2`):** Every odd $2$-Harshad integer $x > 1$ has $s_2(x) \mid x$ odd (hence **100% pure Odious**, $s_2(x) \equiv 1 \pmod 2$), and since $s_2(x) = 1 \iff x = 2^k$ (even for $k \ge 1$) while $s_2(x) \le \lfloor \log_2 x \rfloor + 1 < x$ for all $x \ge 3$, we have $1 < s_2(x) < x$ with $s_2(x) \mid x$ — hence **$x$ is strictly composite** (sharp minimum $x = 21 = 10101_2$, $s_2(21) = 3$).
2. **Post-Step Binary Harshad (`t \ge 1`):** For any $t \ge 1$ along $T(x) = (3x+1)/2^a$, $3 \nmid x_t$. Thus if $x_t > 1$ is binary Harshad, then $3 \nmid s_2(x_t)$, forcing $s_2(x_t) \equiv 1 \text{ or } 5 \pmod 6$ and **$s_2(x_t) \ge 5$** (sharp minimum $x = 55 = 110111_2$, $s_2(55) = 5$).
3. **Bases $b \equiv 1 \pmod 3$ ($b = 4, 7, 10$):** Since $b \equiv 1 \pmod 3$, $s_b(x) \equiv x \pmod 3$, so $3 \nmid x_t \implies 3 \nmid s_b(x_t)$ for all $t \ge 1$.
4. **Base $3$ (`b = 3`):** Since $3 \equiv 1 \pmod 2$, $s_3(x) \equiv x \pmod 2$ (odd $3$-Harshad $\implies s_3(x)$ odd). For $t \ge 1$ ($3 \nmid x_t$, $x_t > 1$), $x_t \ne 3^k$, so $s_3(x_t) \ge 3$ and $s_3(x_t) < x_t$ (checking $x = 5, 7$: $s_3(5) = s_3(7) = 3 \nmid x$), forcing **$x_t$ strictly composite**.

All four laws pass **`0 / 1,000,000` violations** across odd $x < 2{,}000{,}000$ (`p2_harshad_census.c`).

### 2.2 Exact Census (`odd x < 2,000,000`) & Coprimality Repulsion Forensics `[C]`+`[R]`

| Base $b$ | Odd Harshad Count (`< 2M`) | Density | `3x+1` $P(H(y)\mid H(x))$ vs $P(H(y))$ | `3x+1` Lag-1 $z$ | `3x-1` $z$ | `3x+5` $z$ | `5x+1` $z$ | Longest Acyclic `3x+1` Chain ($x_t > 1, 3 \nmid x_t$) |
|---:|---:|---:|---|---:|---:|---:|---:|---|
| **2** | `46,796` | `4.680%` | `2.436%` vs `3.310%` (`0.736×`) | `-10.82` | `-8.46` | `-7.25` | `-13.63` | $L=4$: `178915 -> 268373 -> 3145 -> 2359` |
| **3** | `89,758` | `8.976%` | `4.236%` vs `5.166%` (`0.820×`) | `-13.20` | `-17.15` | `-13.29` | `-27.48` | $L=4$: `60529 -> 45397 -> 133 -> 25` |
| **4** | `53,283` | `5.328%` | `2.956%` vs `3.371%` (`0.877×`) | `-5.46` | `+0.15` | `-5.82` | `-2.22` | $L=4$: `940519 -> 1410779 -> 2116169 -> 1587127` |
| **6** | `46,264` | `4.626%` | `2.503%` vs `2.653%` (`0.943×`) | `-2.06` | `-4.80` | `-8.03` | `-3.46` | $L=3$: `43021 -> 16133 -> 3025` |
| **8** | `40,281` | `4.028%` | `1.946%` vs `1.834%` (`1.061×`) | `+1.72` | `-0.33` | `-2.00` | `-14.25` | $L=3$: `297755 -> 446633 -> 334975` |
| **10** | `44,087` | `4.409%` | `1.939%` vs `1.982%` (`0.979×`) | `-0.65` | `-1.89` | **`+7.89`** | `-13.08` | $L=3$: `510425 -> 382819 -> 574229` |

- **Simultaneous $(b_1, b_2)$ Harshad (`odd x < 2M`, $x_0 \ge 3$):** `(2,10)`: `4,856` (`0.486%`, max `3x+1` chain $L=2$ at `21`); `(3,10)`: `10,826` (`1.083%`, $L=2$ at `21`); `(2,3)`: `13,571` (`1.357%`, $L=3$ at `691137`); `(4,10)`: `5,739` (`0.574%`, $L=2$ at `21`); `(2,8)`: `3,618` (`0.362%`, $L=2$ at `21`). Note that `3x-1` enters pure-Harshad `{5,7}` ($b=8,10$) and `5x+1` enters pure-Harshad `{1,3}` ($b=3,4,10$).
- **Forensic Unmasking (`[R]`):** Why is $H_b$ strongly anticorrelated on $b=2,3$ (`-10.82σ`, `-13.20σ`) yet strongly *positively* correlated on `3x+5`, $b=10$ (`+7.89σ`)? Two elementary mechanisms: (1) on `3x+1`, `3x-1`, and `5x+1`, $\gcd(x, T(x)) = 1$ **forbids every odd prime dividing $s_b(x)$ from dividing $T(x)$** (small-prime coprimality repulsion — removing $3, 5, 7, 11$ drops `3x+1` $b=2$ from `-11.79σ` to `-4.25σ`, with the residual driven by primes $13, 17, 19 \mid s_2(x)$); (2) on `3x+5`, $5 \mid x \iff 5 \mid T(x)$ **preserves** divisibility by `5` (boosting decimal Harshad multiples of `5` and `15`), and conditioning on $3 \nmid x$ collapses `3x+5` ($b=10$) from `+7.89σ` straight to **`-0.65σ`** (`p5_forensics.c`)!

---

## 3. Pillar 3 — Base-$b$ Happy vs Sad Numbers ($S_2^{(b)}(x_t)$)

### 3.1 Exhaustive Classification of $S_2^{(b)}$ Attractors (`b \in \{2, 3, 4, 5, 6, 10\}`) `[P]`+`[C]`

Since $S_2^{(b)}(x) < x$ for all $x > 3(b-1)^2$, exhaustive iteration over $1 \le x \le 1000$ (`p3_happy_census.c`) classifies every attractor cycle completely:
- **`b = 2`:** $\{1\}$ only (**100% happy**).
- **`b = 4`:** $\{1\}$ only (**100% happy**).
- **`b = 3`:** $\{1\}$ [happy]; $\{2 \leftrightarrow 4\}$, $\{5\}$, $\{8\}$ [3 sad attractors].
- **`b = 5`:** $\{1\}$ [happy]; $\{4 \to 16 \to 10 \to 4\}$, $\{13\}$, $\{18\}$ [3 sad attractors].
- **`b = 6`:** $\{1\}$ [happy]; $\{5 \to 25 \to 17 \to 29 \to 41 \to 26 \to 20 \to 13 \to 5\}$ [length-8 sad cycle].
- **`b = 10`:** $\{1\}$ [happy]; $\{4 \to 16 \to 37 \to 58 \to 89 \to 145 \to 42 \to 20 \to 4\}$ [length-8 sad cycle].

### 3.2 Exact Happy Rates, Gilmer Oscillation, & Longest Chains (`odd x < 2,000,000`) `[C]`

Overall odd happy rates (`N = 1,000,000`): **$b=3$: `55.231%`**, **$b=5$: `37.807%`**, **$b=6$: `4.954%`**, **$b=10$: `13.969%`**. Gilmer's non-existence of asymptotic density manifests sharply across dyadic bands $[2^k, 2^{k+1})$:
- **$b = 3$** swings from `35.74%` ($k=11$) up to `56.93%` ($k=20$, `+21.2` pp);
- **$b = 5$** swings from `53.81%` ($k=11$) down to `34.28%` ($k=20$, `-19.5` pp);
- **$b = 6$** drifts from `7.52%` ($k=12$) to `4.44%` ($k=20$);
- **$b = 10$** oscillates across decades: $10^1$: `17.78%`, $10^2$: `13.11%`, $10^3$: `15.07%`, $10^4$: `14.39%`, $10^5$: `14.28%`, $[10^6, 2\cdot 10^6)$: `13.64%`.

**Longest Acyclic Pure-Happy / Pure-Sad Chains ($3 \le x < 2{,}000{,}000$):**
- `3x+1`: $b=3$: Happy `23` (`x0=741103`) / Sad `19` (`747801`); $b=5$: `18` / `24`; $b=6$: `4` / `138`; **$b=10$: Happy `7` (`699395 -> 1049093 -> 196705 -> 147529 -> 110647 -> 165971 -> 248957`) / Sad `63` (`945435`)**.
- Controls match closely (`3x-1` $b=10$: Happy `6` / Sad `63`; `5x+1` $b=10$: Happy `6` / Sad `72`).

### 3.3 Lag-1/Lag-2 Correlations & Forensic Unmasking of Base-3 Anti-Phase vs Base-5 Gilmer Drift `[P]`+`[C]`+`[R]`

| Map | Base $b$ | Overall $H_b$ Lag-1 $r$ ($z$) | Overall $H_b$ Lag-2 $z$ | Overall $h_{\mathrm{happy}}$ $z$ | Stratified $[2^{19}, 2^{20})$ $H_b$ $z$ | Stratified $3,5 \nmid x$ $H_b$ $z$ | Diagnosis |
|---|---:|---:|---:|---:|---:|---:|---|
| `3x+1` | **3** | `-0.00775 (-7.75)` | `+2.34` | `-5.64` | **`-16.31`** | **`-12.75`** | **Real base-3 carry anti-phase** (see below!) |
| `3x+1` | **5** | `-0.00347 (-3.47)` | `+2.91` | `-3.24` | `-7.24` | `-5.23` | Gilmer wave phase shift across $[2^{19}, 2^{20})$ |
| `3x+1` | **6** | `+0.00061 (+0.61)` | `+2.45` | `+0.33` | `-0.08` | `+1.09` | Pure null mixing |
| `3x+1` | **10** | `+0.00177 (+1.77)` | `+0.18` | `+6.19` | `+0.91` | `+1.34` | **Pure null mixing** ($h_{\mathrm{happy}}$ is magnitude drift) |
| `3x-1` | **3** | `-0.00323 (-3.23)` | `+5.71` | `+10.72` | `-4.17` | `-4.61` | Weakened base-3 carry coupling |
| `3x-1` | **10** | `-0.00425 (-4.25)` | `+1.54` | `+5.71` | `-2.82` | `-2.32` | Near-null mixing |
| `5x+1` | **5** | `+0.00832 (+8.32)` | `+2.49` | **`+20.72`** | `-3.02` | **`-1.22`** | **100% unmasked as Gilmer dyadic drift** ($h$: `-0.81σ`) |
| `5x+1` | **10** | `-0.00191 (-1.91)` | `-0.67` | `+5.67` | `+1.18` | `+0.97` | Pure null mixing |

**Discovery — Exact Base-3 Carry Coupling & Anti-Phase (`[P]`+`[C]`):** Multiplying by $3$ shifts base-$3$ digits left by one place, giving the **exact identity** $S_2^{(3)}(3x + 1) = S_2^{(3)}(x) + 1$ (`0` violations across `50,000` odd checks; analogously $S_2^{(5)}(5x + 1) = S_2^{(5)}(x) + 1$). Restricting strictly to $x \in [3^{12}, 699{,}050)$ with fixed $a = 1$ ($y = (3x+1)/2 \in [797{,}162, 1{,}048{,}575)$), dividing $3x + 1$ by `2` in base 3 locally preserves zero-rich vs digit-heavy regions, driving a **massive positive correlation `corr(S_2^(3)(x), S_2^(3)((3x+1)/2)) = +0.55174 (+112.94σ)`** (`+0.21451, +31.05σ` for $a=2$) while shifting the mean upward by `+6.04` (`18.95 -> 24.99`). Because base-$3$ happiness oscillates between blocks of odd integers spaced by $\approx 6$ (`13,15,17` happy vs `19,21` sad vs `23,25,27` happy vs `29,31` sad), the `+6` shift places $H_3(x)$ and $H_3((3x+1)/2)$ in sharp **anti-phase: `r = -0.11317 (-23.17σ)`** (`p5_forensics.c`). In base `10` (coprime to `3`), this coupling vanishes completely (`z = +0.91`).

---

## 4. Pillar 4 — Mod-9 Digital-Root Automaton & Complete `404`-Cycle Audit

### 4.1 Theorem 4.1 (Complete IFF Characterization of Mod-9 Digital-Root Kills) `[P]`

For any $t \ge 1$ along $T(x) = (3x+1)/2^a$, $3 \nmid x_t$, so the base-$10$ digital root $\mathrm{dr}_{10}(x_t) \in (\mathbb{Z}/9\mathbb{Z})^\times = \{1, 2, 4, 5, 7, 8\}$. Since $3x_t + 1 \equiv 4 \pmod 9$ if $x_t \in \{1, 4, 7\} \pmod 9$ and $\equiv 7 \pmod 9$ if $x_t \in \{2, 5, 8\} \pmod 9$, the minimal $a \in \{1..6\}$ realizing $r \to r' \pmod 9$ is:

| $r \backslash r'$ | `1` | `2` | `4` | `5` | `7` | `8` |
|---:|---:|---:|---:|---:|---:|---:|
| **`1, 4, 7`** | `2` | **`1`** | `6` | `3` | `4` | `5` |
| **`2, 5, 8`** | `4` | `3` | `2` | `5` | `6` | **`1`** |

**Theorem (`[P]`, zero finite check, $X_0 = 3$):** A nonempty subset $S \subseteq \{1, 2, 4, 5, 7, 8\}$ has $\mu^*(S) > \log_2 3$ (unconditionally killing **all** nontrivial `3x+1` cycles and **all** divergent orbits remaining in $S$) **if and only if**
$$8 \notin S \quad\text{and}\quad \{2, 4\} \not\subseteq S.$$
*Proof:*
- **($\Leftarrow$) Case 1 ($8, 2 \notin S$):** Then $S \subseteq \{1, 4, 5, 7\}$, where every entry in the table has $a \ge 2$, so $\mu^*(S) \ge 2$ and $2^2 = 4 > 3 + 1/3$ holds for every odd $x \ge 3$.
- **($\Leftarrow$) Case 2 ($8, 4 \notin S$):** Then $S \subseteq \{1, 2, 5, 7\}$. Define the two-valued potential $\Phi(2) = -1$ and $\Phi(r) = 0$ for $r \in \{1, 5, 7\}$. Every edge entering `2` from $\{1, 5, 7\}$ has $a \ge 1$, giving $a + \Phi(u) - \Phi(2) \ge 1 + 0 - (-1) = 2$; every edge leaving `2` into $\{1, 5, 7\}$ has $a \ge 4$ (`2 -> 1: 4`, `2 -> 5: 5`, `2 -> 7: 6`), giving $a + \Phi(2) - \Phi(v) \ge 4 + (-1) - 0 = 3 \ge 2$; self-edge `2 -> 2` has $a = 3 \ge 2$; and every edge within $\{1, 5, 7\}$ has $a \ge 2$. Hence $a_t + \Phi(r_t) - \Phi(r_{t+1}) \ge 2$ on **every** transition ($\mu^* \ge 2$, $2^2 = 4 > 3 + 1/3$ for all odd $x \ge 3$).
- **($\Rightarrow$):** If $8 \in S$, self-loop $8 \xrightarrow{1} 8$ gives $\mu^* = 1$; if $\{2, 4\} \subseteq S$, 2-cycle $2 \xrightarrow{2} 4 \xrightarrow{1} 2$ gives $\mu^* = 3/2 < \log_2 3$. $\square$

**Exact Census of All $63$ Nonempty Subsets (`p4_mod9_and_404.c`):** Exactly **`23 / 63`** subsets are unconditionally killed (`5/6` singletons — all except `{8}`; `9/15` pairs — all except `{2,4}` and the `5` pairs containing `8`; `7/20` triples; and **`2/15` size-4 subsets `{1,2,5,7}` and `{1,4,5,7}`**, each covering **`66.67%` of all $3 \nmid x$ odd integers!**).

### 4.2 Complete Audit of All `404` Primitive $3x \pm d$ Cycles (`5,943` Nodes) + `5x+1` Controls `[C]`

Reproducing the exact canonical catalog (`p4_mod9_and_404.c`: `404` nontrivial primitive cycles for odd $1 \le |d| \le 299$, $3 \nmid d$, $x_{\min} \le 200{,}000$, totaling **`5,943` odd nodes**, $\max x = 2{,}277{,}097$):

| Observable / Property | Pure Cycles (`404`) | Gate-0 `3x-1`, `3x+5`, `5x+1` Examples | Node Rate (`5,943`) | Matched `(6)` Baseline | Matched `(6|d|)` Baseline |
|---|---:|---|---:|---:|---:|
| **$D_0$ (zero-free decimal)** | `131 / 404` (`32.43%`) | `3x-1` $\{5,7\}$, $\{17..\}$; `3x+5` both; `5x+1` all 3 | `84.05%` | `83.78%` | `83.80%` |
| **$D_1$ (missing `1`)** | `10 / 404` (`2.48%`) | `3x-1` $\{5,7\}$; `3x+5` $\{23,37,29\}$ | — | — | — |
| **$D_2 .. D_9$ (missing $d$)** | `46, 25, 66, 47, 90, 35, 107, 39` | Multiple controls in each | — | — | — |
| **$O_{10}$ (all-odd decimal, KILLED)** | **`13 / 404`** (`3.22%`) | `3x-1` $\{5,7\}$; `3x+19` $\{5,17,35,31,7\}$; `5x+1` $\{1,3\}$ | `24.84%` | `25.02%` | `25.07%` |
| **Any of 15 killed $D_{d_1,d_2}$** | **`53 / 404`** (`13.12%`) | Every single one of the 15 pairs has `2..32` real cycles | — | — | — |
| **$Z_3, Z_4, Z_5$ (KILLED)** | **`9, 14, 19 / 404`** | `3x-1` $\{5,7\} \subset Z_3, Z_4, Z_5$ | — | — | — |
| **$\mathrm{MP}_{10} \ge 2$** | `35 / 404` (`8.66%`) | `3x-217` and `34` others | `72.59%` | `72.24%` | `72.54%` |
| **$\mathrm{MP}_{10} \ge 3$** | **`1 / 404`** (`0.25%`) | `3x-217`: $\{697, 937, 1297, 1837, 2647, 1931\}$ | `38.53%` | `35.45%` | `37.27%` |
| **Harshad $b = 2, 3, 4, 6, 8, 10$** | `0, 0, 0, 1, 3, 3 / 404` | `3x-1` $\{5,7\}$ ($H_{10}$); `5x+1` $\{1,3\}$ ($H_3, H_{10}$) | `5.55 / 9.02 / 3.94%` | `5.72 / 10.95 / 3.47%` | `4.43 / 8.70 / 3.20%` |
| **Happy$_{10}$ / Sad$_{10}$** | **`6 / 65`** | `3x+5` $\{19,31,49\}$ (pure Happy$_{10}$!); `5x+1` $\{17,43,27\}$ (Sad) | `19.10%` | `18.54%` | `18.56%` |
| **Happy$_3$ / Sad$_3$** | **`6 / 18`** | `5x+1` $\{1,3\}$ (Happy$_3$); `3x-1` $\{5,7\}$ (Sad$_3$) | `42.94%` | `42.87%` | `43.24%` |
| **`3x+1`-killed mod-9 subset** | **`83 / 404`** (`20.54%`) | `3x-1` $\{5,7\}$ ($\{5,7\}$ killed at $\mu^*=4$ for `3x+1`!) | — | — | — |

**Node-Level Primitivity Deconfounding (`[R]`):** Across all `5,943` cycle nodes, every apparent deviation from the naive `(6)` baseline collapses under the primitivity-matched `(6|d|)` baseline: e.g., $H_3$ drops from `10.95%` to `8.70%` (vs `9.02%` actual) and $\mathrm{MP}_{10} \ge 3$ rises from `35.45%` to `37.27%` (vs `38.53%` actual, because $5 \mid d \implies 5 \nmid x$ forbids trailing digit `5`, avoiding the $10 \mid M_{10}(x)$ trap). Likewise the `19.10%` `Happy_10` node rate matches the size-matched `18.56%` baseline (reflecting the small median cycle node `835` rather than any dynamical preference).

---

## 5. Pillar 5 — Honest Barrier & Global Synthesis `[P]`+`[C]`+`[H]`

Our five-pillar investigation maps out a crisp structural divide between **Benford/modular digit obstructions** (which seal unconditionally via finite-state contraction) and **non-periodic global digit-iteration invariants** (which hit hard mixing walls):

1. **What Benford Circle-Covering & Modular Automata Seal Unconditionally (`[P]`+`[C]`):**
   - Whenever a digit restriction removes enough measure or cuts $\mathbb{T}_b$ finely enough to destroy the `{1, 2}`-bouncing core (or push its cycle mean strictly above $\log_2 3$), exact integer Bellman–Ford potentials seal **both** nontrivial cycles and divergent orbits globally ($\Delta = \infty$, zero transcendental input): all five even-base odd-digit fractals $O_4, O_6, O_8, O_{10}, O_{12}$, all four zero-free fractals $Z_2, Z_3, Z_4, Z_5$ (up to $\dim_H = 0.8614$), $15 / 45$ two-missing-digit decimal fractals $D_{d_1, d_2}$ ($\dim_H = 0.9031$), all $D_1^{(b)}$ ($b \ge 3$) divergent orbits ($\dim_H = \log_b(b-1) \to 1$), and $23 / 63$ mod-$9$ digital-root subsets (up to `66.67%` of $3 \nmid x$ odd integers).
2. **Hard Wall #1 — The Single-Missing-Digit `{1, 2}` Bouncing Core (`[P]`+`[H]`):**
   - For $D_1$ ($\dim_H = 0.9542$), pure Benford dynamics sit exactly on the critical line $\mu^* = \log_2 3$: an infinite non-wrapping `{1, 2}` bouncing core of `3,955 / 8,000` bins survives inside $[\log_{10} 2, 1)$ at $k = 4$. For $D_0$ and $D_2..D_9$, forbidden arcs are narrow enough ($\le \log_{10}(3/2)$) to permit wrapping `{1, 2}` orbits with $\mu^* \le 1.485 < \log_2 3$. Sealing single-digit $D_0$ or $D_1$ cycles therefore cannot come from Benford mantissas alone; it would require global carry-coupled $2$-adic/$10$-adic alignment equivalent to ruling out Sturmian-balanced Collatz cycles.
3. **Hard Wall #2 — Non-Periodic Haar Mixing for Happy/Sad & Harshad Sets (`[C]`+`[R]`+`[H]`):**
   - Base-$10$ Happy (`~14.3%`) and Sad (`~85.7%`) numbers depend on $\sum d_i^2$, which is invariant under digit permutation and equidistributed across both Benford arcs and small moduli. Consequently `H_10` exhibits pure null mixing (`z = +0.91` stratified) and supports real Gate-0 cycles (`6 / 404` pure Happy$_{10}$, including `3x+5` $\{19, 31, 49\}$, and `65 / 404` pure Sad$_{10}$).
   - Base-$b$ Harshad sets ($s_b(x) \mid x$, density $\sim c_b / \log x$) impose only soft divisibility constraints; every observed lag-1 departure (`-10.82σ` on $b=2$, `-13.20σ` on $b=3$, `+7.89σ` on `3x+5` $b=10$) reduces completely to elementary $\gcd(x, T(x))$ coprimality repulsion/preservation, with zero Benford or modular obstruction preventing arbitrarily long Harshad orbits in principle.
4. **Verdict for Global Collatz Proof (`[H]`):** Digit-iteration observables yield clean, high-dimensional unconditional partial exclusions (up to $\dim_H = 0.9031$ for cycles+divergence and $\dim_H \to 1$ for divergence), but **cannot close global `Collatz.Conjecture`** because global trajectories mix rapidly across non-periodic base-$b$ functionals ($H_{10}$, $s_b \mid x$, $D_0$). This continent is cleanly closed as a Stage-1 fast-kill and theorem catalog (`0` LOC Lean).

---

## 6. Reproducible Verification Suite Audit

All C11 binaries compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and every stage passes independently under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (**exit `0`**):

| Stage / Script | Function | Verification Status |
|---|---|---|
| `p1_cert_gen.c` | Generates all `24` exact integer Bellman–Ford potential certificates (`O_4..O_12`, `Z_3..Z_5`, `15` $D_{d_1,d_2}$) | **PASS** (`24/24` generated, exit `0`) |
| `p1_cert_verify.py` | Independent **zero-float** exact-integer verifier (`179,322` sound edges, $2^P X_0^Q > (3X_0+1)^Q$, direct check of all `24,999` odd $3 \le x < 50{,}000$, exact $L_1(D_d)$) | **PASS** (`24/24`, `0` float ops, exit `0`) |
| `p1_mp_and_baseb.c` | Exact `< 2,000,000` $\mathrm{MP}_{10}$ census, Theorem 1.3 check (`0` viols), longest `O_10`, `D_d`, and `Z_3..Z_12` chains | **PASS** (exit `0`) |
| `p2_harshad_census.c` | Exact `< 2,000,000` Harshad census ($b \in \{2,3,4,6,8,10\}$), Theorem 2.1 checks (`0` viols), simultaneous pairs & lag-1 $z$-scores | **PASS** (exit `0`) |
| `p3_happy_census.c` | Exhaustive $S_2^{(b)}$ attractors ($b \in \{2,3,4,5,6,10\}$), Gilmer oscillation, lag-1/lag-2 $H_b$ & $h_b$ correlations, longest chains | **PASS** (exit `0`) |
| `p4_mod9_and_404.c` | Exact mod-9 subset automaton (`23/63` killed) + complete `404`-cycle (`5,943`-node) & `5x+1` Gate-0 audit with `(6)`/`(6|d|)` baselines | **PASS** (exit `0`) |
| `p5_forensics.c` | Stratified fixed-band & coprimality forensics (zero-carry persistence, Harshad coprimality, base-3 $S_2^{(3)}$ `+112.94σ` carry anti-phase) | **PASS** (exit `0`) |
| `replay.sh` | Self-contained end-to-end build & memory/time-bounded replay | **PASS** (all 7 stages, exit `0`) |

---

## Part II — Continent 272 (Test 299): Harmonic Numbers ($p$-Adic Boyd Trees & $A_p$ Benford Kills), Combinatorial Sequence Rigidity, & Greedy Egyptian-Fraction Collapse

# Wave 151B-B — Continent 272 (`Test 299`): Harmonic Numbers $H_n = N_n/D_n$ ($p$-Adic Boyd Trees $J_p$ & Unconditional $A_p$ Benford Kills), Apéry / Delannoy / Motzkin / Schröder / Padovan / Perrin Combinatorial Rigidity, & Greedy Egyptian-Fraction Collapse of Collatz Step Ratios

> **Scope:** Stage-1 fast-kill, exact mathematical proof, and certified computation across three virgin arithmetic territories on the accelerated odd Collatz map $T(x) = (3x+1)/2^{a(x)}$ ($a(x) = v_2(3x+1)$): (1) $p$-adic harmonic numbers $H_n = \sum_{j=1}^n 1/j = N_n / D_n$, Boyd's (1994) exact $p$-adic branching trees $J_p = \{n \ge 1 : p \mid N_n\}$, and unbounded-$a_t$ ($\Delta = \infty$) Benford circle-bin Bellman–Ford kills of harmonic-anomalous sets $A_p := \{x : v_p(H_x) > -\lfloor \log_p x \rfloor\}$; (2) modular, monotonic-ratio, and Pisot inter-power gap rigidity for six classical combinatorial sequences (Apéry $A_n$, Central Delannoy $D_n$, Motzkin $M_n$, Little Schröder $s_n$, Padovan $P_n$, Perrin $R_n$); and (3) exact greedy Fibonacci–Sylvester Egyptian-fraction collapse vs. unbounded Sylvester-cascade blowup of Collatz step ratios. Calibrated against Gate-0 controls (`3x-1`, `3x+5`, `5x+1`, and the complete catalog of **404** real primitive nontrivial positive $3x \pm d$ cycles with odd $1 \le |d| \le 299$, $3 \nmid d$, totaling **5,943** nodes, plus the **3** known `5x+1` cycles).  
> **Epistemic Tags:** `[P]` = self-contained mathematical proof; `[C]` = exact reproducible computation (`0` floating-point shortcuts in arithmetic predicates, certified outward interval padding in Benford transitions); `[R]` = classical literature result; `[H]` = heuristic / barrier assessment.  
> **Lean Code:** `0` LOC (Stage-1 fast-kill & exact computation per `docs/METHODOLOGY.md`).  
> **Replay Verification:** Self-contained C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) + Python 3 suite (`p1_harmonic_boyd.py`, `p1_benford_automaton.c`, `p2_combinatorial_sequences.py`, `p3_egyptian_collapse.py`, `p4_404_cycles_audit.c`, `p4_404_egyptian_audit.py`, orchestrated by `replay.sh`) exits `0` in `2.07s` total wall time under strict `(ulimit -v 240000 && timeout 12s ...)` per binary/script.

---

## Executive Summary

1. **Pillar 1 — Exact $p$-Adic Harmonic Numbers, Boyd Trees $J_p$, & Unconditional $A_p$ Benford Kills (`[P][C]`):**
   - **Theorem 1 (Exact $2$-Adic Harmonic Valuation & Step Shift, `[P]`):** For every integer $n \ge 1$, $v_2(H_n) = -\lfloor \log_2 n \rfloor$ (so $N_n$ is always odd and $J_2 = \emptyset$). Consequently, every accelerated `3x+1` (and `3x-1`, and `3x+5` for $x \ge 3$) step satisfies $v_2(H_{T(x)}) - v_2(H_x) \in \{a(x) - 1,\, a(x) - 2\}$ (`0` errors across all odd $x < 50,000$; `5x+1` shifts to $\{a(x) - 2,\, a(x) - 3\}$; `3x+5` has the exact boundary exception $a - 3$ at $x = 1$).
   - **Exact Boyd (1994) $p$-Adic Branching Trees $J_p = \{n \ge 1 : p \mid N_n\}$ (`[P][C]`):** Using exact $O(K^2)$ Stirling/Faulhaber $p$-adic recursion verified against exact rational $H_n$ for all $n \le 2,000$ (`0` discrepancies), we compute the **complete finite sets $J_p$** for all 10 odd primes $p \le 31$: $|J_3| = 3$ (`{2, 7, 22}`), $|J_5| = 3$ (`{4, 20, 24}`), $|J_7| = 13$ ($\max = 102,728$), $|J_{11}| = 638$ (depth `29`, $\max = 1.012 \times 10^{30}$), $|J_{13}| = 3$ (`{12, 156, 168}`), $|J_{17}| = 3$ (`{16, 272, 288}`), $|J_{19}| = 25$, $|J_{23}| = 3$ (`{22, 506, 528}`), $|J_{29}| = 18$, $|J_{31}| = 26$. Minimal-tree primes ($p \in \{5, 13, 17, 23\}$) contain **zero odd integers** (`[P]`). Across all `365` odd elements of $\bigcup_{3 \le p \le 31} J_p$ (`732` total elements), **`3x+1` and `5x+1` have ZERO edges and ZERO cycles**; Gate-0 yields `1` edge on `3x-1` (`299 -> 7`) and `2` edges on `3x+5` (`3 -> 7 -> 13`).
   - **Theorem 2 & 3 (Exact Leading-Digit Characterization & Unconditional $\Delta = \infty$ Benford Kills of $A_p$, `[P][C]`):** For every prime $p \ge 3$ and every $x \ge 1$, $p^{\lfloor \log_p x \rfloor} H_x \equiv H_{\lfloor x/p^{\lfloor \log_p x \rfloor} \rfloor} \pmod p$, so $x \in A_p \iff \operatorname{lead}_p(x) \in R_p := \{r \in \{1,\dots,p-1\} : p \mid N_r\}$ (`0` errors for $n \le 2,000$ across all $p \le 31$), with palindrome symmetry $r \in R_p \setminus \{p-1\} \iff p - 1 - r \in R_p \setminus \{p-1\}$ (giving multi-arc sets $R_{11} = \{3, 7, 10\}$ and $R_{29} = \{13, 15, 28\}$). Whenever $R_p$ is $3/2$-isolated (all 9 primes $p \in \{3, 5, 7, 13, 17, 19, 23, 29, 31\}$, **including $p = 3$!**), a 3-line elementary proof forbids **every** $a = 1$ staying step ($T(x) < x$ unconditionally!). For **all 10/10 primes $p \le 31$** — including the nontrivial 3-arc prime **$p = 11$** which admits `122` real $a = 1$ upward staying steps (`7 -> 10`) below `50,000` — our 100% sound unbounded-$a_t$ ($\Delta = \infty$) Benford Bellman–Ford automaton (exact 64-bit integer potential $\Phi$, certified outward padding, zero Baker/Rhin/Barina) certifies **UNCONDITIONAL ZERO-CYCLE & ZERO-DIVERGENCE KILLS** (`-1.014` bits/step at $p=3$, `-2.164` bits/step at $p=11$, down to `-10.414` bits/step at $p \in \{17, 19, 23, 31\}$). **Gate-0 sharply separates `5x+1`:** on `5x+1`, $A_3$ **SURVIVES** (`2,164` $a=1$ staying steps `< 50k`, positive-weight automaton cycle!).

2. **Pillar 2 — Unconditional Effective Kills of All Six Classical Combinatorial Sequences (`[P][C][R]`):**
   - **Theorem 4 (Apéry Lucas Bitmask Kill, `[P]`):** Every Apéry number satisfies $A_n \equiv 1 \pmod 4$ for all $n \ge 0$ (4-line Lucas bitmask proof: $\binom{n}{k}\binom{n+k}{k}$ is odd iff $k = 0$), giving both a 2-line unconditional $a \ge 2$ descent kill on `3x+1` and an inductive ratio kill $A_{n+1}/A_n > 14$ ($n \ge 1$).
   - **Theorem 5 (Effective Ratio & Modular Kills for Delannoy, Motzkin, Little Schröder, `[P]`):** Proved elementary bounds $D_{n+1}/D_n > 4$ ($n \ge 1$; also $D_n \equiv 2n+1 \pmod 4$), $\frac{3n}{n+2} < \frac{M_n}{M_{n-1}} < 3$ ($n \ge 2$; $> 5/2$ for $n \ge 10$), and $s_{n+1}/s_n > 3.5$ ($n \ge 2$; also $s_n \equiv 1+n(n-1) \pmod 4$) unconditionally kill all upward steps above $N_0$, all divergent orbits, and all nontrivial cycles across `3x+1, 3x-1, 3x+5, 5x+1` — **except Gate-0 `5x+1 {1, 3}`**, which is simultaneously pure Delannoy (`{D_0, D_1}`) and pure Little Schröder (`{s_1, s_2}`)!
   - **Theorem 6 (Effective Pisot Inter-Power Gap Kill for Padovan $P_n$ & Perrin $R_n$, `[P][R]`):** Even though the plastic ratio $\rho \approx 1.324718 < 3/2$, none of $\{3/2, 5/4, 5/2\}$ is a power of $\rho$ ($\rho < 3/2 < \rho^2$, $1 < 5/4 < \rho$, $\rho^3 < 5/2 < \rho^4$). Exact Binet error bounds (`max rel err < 6e-15`) prove **effective $N_0 = 20$** ($P_{20}=200, R_{20}=277$) above which **ZERO upward transitions** exist in $P_n$ or $R_n$ for `3x+1, 3x-1, 3x+5, 5x+1` — unconditionally and effectively killing all nontrivial `3x+1` cycles and all divergent orbits across all $\infty$ Padovan and Perrin numbers! Gate-0 confirms **`3x-1 {5, 7}` is pure Perrin AND pure Padovan**, and **`5x+1 {1, 3}` is pure Padovan**. Arbitrary-$a_t$ downward transitions $q u_m + d = 2^a u_n$ are finite by `[R: Evertse 1984]` over $\mathbb{Q}(\rho)$ (exhaustively cataloged through $n \le 250$, $> 10^{30}$: highlights include Perrin `R_{24}=853 --a=9--> R_5=5` on `3x+1` and Padovan 4-node chain `65 -> 49 -> 37 -> 7`).

3. **Pillar 3 — Exact Greedy Egyptian-Fraction Collapse vs. Unbounded Sylvester-Cascade Blowup (`[P][C]`):**
   - **Theorem 7 (Exact Downward 3-Term Collapse & Sharp Cubic Threshold $X_{\mathrm{stab}}(a)$, `[P][C]`):** On `3x+1`, every downward step $a \ge 2$ satisfies the universal algebraic 3-term identity $\frac{3x+1}{2^a x} = \frac{1}{d_1} + \frac{1}{d_2} + \frac{1}{2^a x}$ ($d_1 = \frac{2^a+2}{3}, d_2 = 2^{a-1}d_1$ for even $a$; $d_1 = \frac{2^a+1}{3}, d_2 = 2^a d_1$ for odd $a$). This identity is the **exact greedy Fibonacci–Sylvester expansion (`L_Egy = 3`) iff $x > X_{\mathrm{stab}}(a)$** ($\sim \frac{1}{36} 2^{3a}$ even $a$, $\sim \frac{1}{9} 2^{3a}$ odd $a$; verified sharply at the exact boundary for all $a = 2 \dots 30$ up to $3.44 \times 10^{25}$!). For **`a = 2` and `a = 3`**, **$L_{\mathrm{Egy}} = 3$ identically for 100% of all odd $x > 1$** (`12,499/12,499` and `6,250/6,250` `< 100k`, `0` errors).
   - **Theorem 8 (Exact Unbounded Sylvester-Cascade Blowup on `3x+1` Upward `a = 1` Steps, `[P][C]`):** Contrary to any naive $O(1)$ conjecture, upward `a = 1` ratios $\frac{2x}{3x+1} = \frac{2}{3} - \frac{2}{3(3x+1)}$ approach $2/3$ from **below**, forcing the greedy algorithm to shadow Sylvester's sequence $[2, 7, 43, 1807, \dots, s_{k+1}]$ whenever $3(3x+1) > 2 t_{k+1}$ ($t_1 = 6, t_{k+1} = t_k(t_k+1)$). Thus **$L_{\mathrm{Egy}}(2x/(3x+1)) \ge k+2 \ge \log_2\log_2 x - O(1) \to \infty$ unconditionally** (`0` errors `< 50k`; mean `7.9625`, max `15`; complete all-$\mathbb{N}$ classification of $L \le 3$: only $x \in \{3, 7, 11, 23, 107\}$!).
   - **Theorem 9 (Exact Sign-Conjugacy Mirror on `3x-1`, `[P][C]`):** On `3x-1`, the two regimes **swap identically**: upward `a = 1` steps $\frac{2x}{3x-1} = \frac{1}{2} + \frac{1}{6} + \frac{1}{\frac{3}{2}(3x-1)}$ collapse **100.00% (`12,499/12,499`) to $L_{\mathrm{Egy}} = 3$** (with $x = 5 \to [2, 5, 70]$ as the unique pre-stabilization prefix), while downward `a >= 2` steps approach $3/2^a$ from below and trigger an **unbounded Sylvester cascade** (`a=2` mean `7.332`, max `13`)! On `3x+5` (`a=2`), residual numerator `5` splits $L_{\mathrm{Egy}} \in \{3, 4, 5\}$ sharply by $x \bmod 5$ (and $x \bmod 15$).

4. **Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes + `3` `5x+1` Cycles, `[C]`):**
   - **Pure $A_p$ cycles:** `3/404` pure $A_3$ (`d=+55{7,19}`, `d=+101{19,79,169}`, `d=+247{7,67}`, all exploiting $d \gg x$); `0/404` for all $5 \le p \le 31$; `0/3` on `5x+1`. Node-level $A_p$ hit rates across `5,943` nodes match theoretical Benford measures $|I_p|$ across all 10 primes (`p=3: 35.67% vs 36.91%`, `p=11: 20.97% vs 21.54%`).
   - **Boyd $J_p$ (`p <= 31`):** `97/404` cycles touch $\bigcup_{p \le 31} J_p$ (`135` node hits across $J_3, J_7, J_{11}, J_{29}$; `0` pure cycles).
   - **Combinatorial pure cycles:** `1` pure Apéry (`d=+17{1,5}`, confirming the $x < d$ sharpness of Theorem 4!), `4` pure Padovan (`d=-1{5,7}`, `d=+11{1,7}`, `d=+17{1,5}`, `d=+145{1,37}`), `1` pure Perrin (`d=-1{5,7}`), `0` pure Delannoy/Motzkin/Schröder in `404` (while `5x+1 {1,3}` is pure Delannoy, Schröder, and Padovan!).
   - **Egyptian lengths across `5,943` edges:** `mean = 5.1763`, `median = 5`, `min = 1`, `max = 12`; the sign-conjugacy directional flip survives globally (`d > 0`: up `5.180` > down `4.917`; `d < 0`: down `6.285` > up `5.585`); `20/404` cycles are pure $L_{\mathrm{Egy}} \le 3$, including **both** `3x-1` cycles `{5, 7}` (`L=[3,3]`) and `{17, 25, 37, 55, 41, 61, 91}` (`L=[3,3,3,3,3,3,3]`)!

5. **Pillar 5 — Honest Verdict (`[H]`):** Continent 272 delivers airtight unconditional kills on every harmonic-anomalous Benford set $A_p$ ($p \le 31$) and all six classical combinatorial sequences, plus an exact algebraic/Sylvester dichotomy for Egyptian step ratios. However, none of these mechanisms threatens bulk Collatz counterexamples: the Benford complement $\mathbb{T}_p \setminus I_p$ has full positive measure `> 63%` and freely supports generic cycles (confirmed by Benford compliance of the `404` cycles), the combinatorial sequences have density `0`, and Egyptian length is a pure local function of $(x_t, a_t)$ carrying no global cycle obstruction (`20` real cycles achieve pure $L \le 3$).

---

## Pillar 1 — Exact $p$-Adic Harmonic Numbers, Boyd Trees $J_p$, & Unconditional $A_p$ Benford Kills

### 1.1 Exact $2$-Adic Valuation Law & Collatz Step Shift (`[P][C]`)

Write $H_n = \sum_{j=1}^n \frac{1}{j} = \frac{N_n}{D_n}$ in lowest terms ($\gcd(N_n, D_n) = 1$, $D_n > 0$).

**Theorem 1 (Exact $2$-Adic Harmonic Valuation & Step Shift, `[P]`):**
1. *For every integer $n \ge 1$, $v_2(H_n) = -\lfloor \log_2 n \rfloor$. Equivalently, $v_2(D_n) = \lfloor \log_2 n \rfloor$ and $N_n$ is odd for all $n \ge 1$ ($J_2 = \emptyset$).*
2. *For every odd integer $x \ge 1$ and $T(x) = (3x + 1)/2^{a(x)}$ ($a(x) = v_2(3x + 1)$),*
   $$v_2(H_{T(x)}) - v_2(H_x) \in \{a(x) - 1,\; a(x) - 2\},$$
   *attaining $a(x) - 1$ iff $3x + 1 < 2^{\lfloor \log_2 x \rfloor + 2}$ (leading binary fraction $x / 2^{\lfloor \log_2 x \rfloor} < 4/3$) and $a(x) - 2$ otherwise.*
3. *The same $\{a-1, a-2\}$ law holds for all odd $x \ge 1$ on `3x-1` and all odd $x \ge 3$ on `3x+5` (with exact boundary exception $a - 3 = 0$ at $x = 1$ on `3x+5`), while `5x+1` shifts identically to $\{a(x) - 2,\; a(x) - 3\}$ for all odd $x \ge 1$.*

*Proof.* (1) Set $k = \lfloor \log_2 n \rfloor$, so $2^k \le n < 2^{k+1}$. Among $j \in \{1, \dots, n\}$, $j = 2^k$ is the **unique** integer with $v_2(j) = k$ (since $2 \cdot 2^k = 2^{k+1} > n$); every other $j$ has $v_2(1/j) \ge -(k - 1) > -k = v_2(1/2^k)$. By the strong ultrametric triangle inequality in $\mathbb{Q}_2$, $v_2(H_n) = -k$.
(2) Let $k = \lfloor \log_2 x \rfloor$. At $x = 1$ ($k = 0$), $3x+1 = 4 = 2^2$ gives $\lfloor \log_2(3x+1) \rfloor = 2 = k + 2$ and shift $0 = a - 2$. For odd $x \ge 3$ ($k \ge 1$), $2^k + 1 \le x \le 2^{k+1} - 1$, so $2^{k+1} < 3 \cdot 2^k + 4 \le 3x + 1 \le 3 \cdot 2^{k+1} - 2 < 2^{k+3}$, forcing $\lfloor \log_2(3x+1) \rfloor \in \{k+1, k+2\}$. Dividing by $2^a$ subtracts $a$ from $\lfloor \log_2 \cdot \rfloor$, giving $v_2(H_{T(x)}) - v_2(H_x) = a - (\lfloor \log_2(3x+1) \rfloor - k) \in \{a - 1, a - 2\}$.
(3) Identical bounds yield $2^{k+1} \le 3x - 1 < 2^{k+3}$ ($x \ge 1$), $2^{k+1} < 3x + 5 < 2^{k+3}$ ($x \ge 3$, while $3(1)+5 = 2^3$ gives $k+3$), and $2^{k+2} < 5x + 1 < 2^{k+4}$ ($x \ge 1$, since $5 \cdot 2^k > 4 \cdot 2^k$ and $5 \cdot 2^{k+1} < 16 \cdot 2^k$). $\square$

**Discrete Benford Telescoping Corollary (`[P]`):** Summing Theorem 1(2) around any `3x+1` cycle of odd length $K$ with exponent sum $S = \sum a_t$ forces $\#\{t : 3x_t + 1 \ge 2^{\lfloor \log_2 x_t \rfloor + 2}\} = S - K$, i.e., the exact fraction of cycle nodes with binary mantissa $\ge 4/3$ equals $\bar{a} - 1$.

**Exact Computation (`p1_harmonic_boyd.py`, `[C]`):**
- Exact rational $H_n$ verified for $1 \le n \le 2,000$: **`0` errors** on $v_2(H_n) = -\lfloor \log_2 n \rfloor$ and $N_n \equiv 1 \pmod 2$.
- Step-shift law verified across all odd $x < 50,000$ (`0` errors on all 4 maps): `3x+1` splits `43.660%` ($a-1$) / `56.340%` ($a-2$); `3x-1` splits `43.692%` / `56.308%`; `3x+5` ($x \ge 3$) splits `43.634%` / `56.366%`; `5x+1` splits `73.772%` ($a-2$) / `26.228%` ($a-3$). (Note: uniform sampling on $[1, 50000)$ differs slightly from Haar Benford $\log_2(4/3) = 41.504\%$ because $50,000$ is not a power of $2$.)

### 1.2 Exact Boyd (1994) $p$-Adic Branching Trees $J_p = \{n \ge 1 : p \mid N_n\}$ (`[P][C][R]`)

For any odd prime $p$ and $n = pq + r$ ($q \ge 0$, $0 \le r \le p - 1$), splitting multiples and non-multiples of $p$ gives Boyd's exact $p$-adic identity `[R: Boyd 1994]`:
$$H_{pq+r} = \frac{1}{p} H_q + \sum_{m=0}^{q-1} \sum_{s=1}^{p-1} \frac{1}{pm + s} + \sum_{s=1}^{r} \frac{1}{pq + s}.$$
Since the non-multiples sum lies in $\mathbb{Z}_p$, $v_p(H_{pq+r}) \ge 1$ forces $v_p(H_q) \ge 1$ (or $q = 0$), so $J_p \cup \{0\}$ forms a **rooted $p$-adic tree** under parent map $n \mapsto \lfloor n/p \rfloor$. Moreover, since $H_{p-1} \equiv 0 \pmod p$ for all odd $p \ge 3$, every full block $\sum_{s=1}^{p-1}(pm+s)^{-1} \equiv 0 \pmod p$, giving the exact branching criterion `[P]`:
$$pq + r \in J_p \iff q \in J_p \cup \{0\} \quad\text{and}\quad \frac{1}{p} H_q + H_r \equiv 0 \pmod p.$$
Expanding $(pm+s)^{-1} = \sum_{j=0}^{K-1} (-1)^j p^j m^j s^{-(j+1)} \pmod{p^K}$ and evaluating $\sum_{m=0}^{q-1} m^j = \sum_{i=1}^j S(j,i)\frac{q(q-1)\cdots(q-i)}{i+1}$ in exact integer arithmetic modulo $p^{K + v_p(i+1)}$ computes $H_{pq+r} \pmod{p^{K-1}}$ from $H_q \pmod{p^K}$ in $O(K^2)$ operations even for 31-digit $q$.

**Proposition 1 (Minimal-Tree Evenness Law, `[P]`):** *Whenever $J_p$ has minimal size $3$, namely $J_p = \{p - 1,\; p(p - 1),\; p^2 - 1\}$ (occurring for $p \in \{5, 13, 17, 23\}$ among $p \le 31$), **every element of $J_p$ is even**, so $J_p$ contains ZERO odd integers.*

*Proof.* For any odd prime $p$, $p - 1$ is even, $p(p - 1)$ is even, and $p^2 - 1 = (p - 1)(p + 1)$ is divisible by $8$. $\square$

**Complete Exact Finite Sets $J_p$ (`p1_harmonic_boyd.py`, `0` errors vs. exact rational $H_n$ for all $n \le 2,000$, `[C]`):**

| Prime $p$ | $|J_p|$ | Odd Elements | Max Depth | $\max(J_p)$ | Exact Elements (when $|J_p| \le 13$) / Notes |
|---:|---:|---:|---:|---:|---|
| `3` | `3` | `1` | `3` | `22` | `{2, 7, 22}` |
| `5` | `3` | `0` | `2` | `24` | `{4, 20, 24}` (all even) |
| `7` | `13` | `7` | `6` | `102,728` | `{6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728}` |
| `11` | `638` | `328` | `29` | `1,011,849,771,855,214,912,968,404,217,247` | Exact match to Boyd (1994) Table 1 (`21` hits $\le 2,000$, `0` errs) |
| `13` | `3` | `0` | `2` | `168` | `{12, 156, 168}` (all even) |
| `17` | `3` | `0` | `2` | `288` | `{16, 272, 288}` (all even) |
| `19` | `25` | `7` | `7` | `848,874,360` | `3` hits $\le 2,000$ (`0` errs) |
| `23` | `3` | `0` | `2` | `528` | `{22, 506, 528}` (all even) |
| `29` | `18` | `6` | `4` | `695,552` | `11` hits $\le 2,000$ (`0` errs; roots $R_{29} = \{13, 15, 28\}$) |
| `31` | `26` | `17` | `6` | `886,725,671` | `3` hits $\le 2,000$ (`0` errs) |

**Exact Transition & Cycle Exclusion Inside $\bigcup_{p \le 31} J_p$ (`[C]`):**
- **Without $J_{11}$ (`9` primes $\{3, 5, 7, 13, 17, 19, 23, 29, 31\}$: `96` total, `38` odd):**
  - `3x+1`: **`0` edges, `0` cycles** (certified zero nontrivial cycles in every $J_p$ and in their full union).
  - `5x+1`: **`0` edges, `0` cycles**.
  - `3x-1`: **`1` edge** (`299 [J_7] --a=7--> 7 [J_3]`), `0` cycles.
  - `3x+5`: **`1` edge** (`7 [J_3] --a=1--> 13 [J_{29}]`), `0` cycles.
- **Full union $\bigcup_{3 \le p \le 31} J_p$ (including all `638` elements of $J_{11}$: `732` total, `365` odd):**
  - `3x+1`: **`0` edges, `0` cycles**!
  - `5x+1`: **`0` edges, `0` cycles**!
  - `3x-1`: **`1` edge** (`299 [J_7] --a=7--> 7 [J_3 \cap J_{11}]`), `0` cycles.
  - `3x+5`: **`2` edges** (`3 [J_{11}] --a=1--> 7 [J_3 \cap J_{11}] --a=1--> 13 [J_{29}]`, including `1` intra-$J_{11}$ edge), `0` cycles.

### 1.3 Exact $A_p$ Characterization & Unconditional $\Delta = \infty$ Benford Kills (`[P][C]`)

Define the $p$-adic harmonic-anomaly set $A_p := \{x \ge 1 : v_p(H_x) > -\lfloor \log_p x \rfloor\}$.

**Theorem 2 (Exact Leading-Digit Characterization & Palindrome Symmetry of $A_p$, `[P]`):**
*For every odd prime $p \ge 3$ and every integer $x \ge 1$, let $k = \lfloor \log_p x \rfloor$ and $r = \lfloor x / p^k \rfloor \in \{1, \dots, p - 1\}$ be the leading base-$p$ digit of $x$. Then:*
1. $p^k H_x \equiv H_r \pmod p$ *(in particular $v_p(H_x) \ge -k$ always).*
2. *$x \in A_p \iff r \in R_p := \{r \in \{1, \dots, p - 1\} : H_r \equiv 0 \pmod p\} = J_p \cap \{1, \dots, p - 1\}$. Equivalently, in Benford circle coordinates $\theta_p(x) := \{\log_p x\} \in \mathbb{T}_p = \mathbb{R}/\mathbb{Z}$, $x \in A_p \iff \theta_p(x) \in I_p := \bigcup_{r \in R_p} [\log_p r,\; \log_p(r+1))$.*
3. *$p - 1 \in R_p$ always, $1 \notin R_p$ always, and $R_p \setminus \{p - 1\}$ is palindromically symmetric: $r \in R_p \setminus \{p - 1\} \iff p - 1 - r \in R_p \setminus \{p - 1\}$.*

*Proof.* (1)–(2) Among $1 \le j \le x$, the multiples of $p^k$ are precisely $j = m p^k$ for $1 \le m \le r$ (with $p \nmid m$ since $r < p$); every other $j$ has $v_p(j) \le k - 1$, so $p^k / j \in p \mathbb{Z}_p$. Hence $p^k H_x = \sum_{m=1}^r \frac{1}{m} + \sum_{p^k \nmid j} \frac{p^k}{j} \equiv H_r \pmod p$, and $v_p(H_x) > -k \iff p \mid (p^k H_x) \iff H_r \equiv 0 \pmod p$.
(3) Pairing $s$ with $p - s$ yields $H_{p-1} = \sum_{s=1}^{(p-1)/2} \frac{p}{s(p-s)} \equiv 0 \pmod p$; $H_1 = 1 \not\equiv 0 \pmod p$; and $H_{p-1-r} = H_{p-1} - \sum_{s=1}^r \frac{1}{p-s} \equiv 0 + \sum_{s=1}^r \frac{1}{s} = H_r \pmod p$. $\square$

Verified against exact rational $H_n$ for all $1 \le n \le 2,000$ across all 10 primes $p \le 31$ (`0` errors): $R_p = \{p - 1\}$ for $p \in \{3, 5, 7, 13, 17, 19, 23, 31\}$, while **$R_{11} = \{3, 7, 10\}$** (`|I_{11}| = 21.54%`) and **$R_{29} = \{13, 15, 28\}$** (`|I_{29}| = 5.16%`).

**Theorem 3A (3-Line Elementary Kill for All $3/2$-Isolated Primes, Including $p = 3$!, `[P]`):**
*Let $p \ge 3$ be any odd prime such that no $r \in R_p$ has $\lfloor \frac{3}{2} r \rfloor \in R_p$ or $\lfloor \frac{3}{2}(r+1) - \varepsilon \rfloor \in R_p$ (equivalently, $\bigl(\frac{3}{2}[r, r+1)\bigr) \cap [s, s+1) = \emptyset$ for all $r, s \in R_p$, which holds automatically whenever $R_p = \{p - 1\}$, as well as for $p = 29$ where $R_{29} = \{13, 15, 28\}$). Then NO `3x+1` $a = 1$ step can stay inside $A_p$; consequently every staying step $x \to T(x)$ inside $A_p$ has $a(x) \ge 2 \implies T(x) \le (3x+1)/4 < x$, **unconditionally killing ALL cycles and ALL divergent orbits in $A_p$ with $X_0 = 1$**!*

*Proof.* First check $r = p - 1$: if $(p - 1) p^k \le x \le p^{k+1} - 1$ ($x$ odd forces $k \ge 1$), then for $a = 1$:
$$p^{k+1} < \frac{3(p-1) p^k + 1}{2} \le \frac{3x + 1}{2} \le \frac{3}{2} p^{k+1} - 1 < 2 p^{k+1},$$
since $3(p-1) \ge 2p \iff p \ge 3$. Thus $\operatorname{lead}_p(T(x)) = 1 \notin R_p$, so $T(x) \notin A_p$! (At **$p = 3$**, even though $|I_3| = 1 - \log_3 2 = 36.91\% > 1/3$, the shift $\log_3(3/2) = 1 - \log_3 2$ equals $|I_3|$ *identically*, mapping $[\log_3 2, 1)$ completely disjointly onto $[0, 1 - \log_3 2)$!) For $p = 29$ ($R_{29} = \{13, 15, 28\}$), $r = 13 \mapsto [19.5, 21)$ and $r = 15 \mapsto [22.5, 24)$, both disjoint from $\{13, 15, 28\}$ (and $x \ge 13 \cdot 29$ ensures $+\frac{1}{2}$ cannot cross an integer boundary into $28$). Hence $a(x) = 1$ never stays in $A_p$; since $1 \notin A_p$, every staying step strictly decreases ($T(x) < x$), excluding all cycles and all divergent orbits. $\square$

**Theorem 3B (Unbounded-$a_t$ Benford Circle-Bin Bellman–Ford Certification for ALL 10 Primes $p \le 31$, Including $p = 11$, `[P][C]`):**
At $p = 11$ ($R_{11} = \{3, 7, 10\}$), $r = 7$ maps under $\times 3/2$ to $[10.5, 12)$, which **overlaps** $r' = 10$ (`122` real $a = 1$ upward staying steps below `50,000`!). To kill $A_{11}$ (and sharpen all 10 primes without Baker/Rhin/Barina), we construct an exact-integer Bellman–Ford circle-bin automaton (`p1_benford_automaton.c`, $M = 1,000$ bins on $\mathbb{T}_p$, $A_{\max} = 12$, $X_0 = 500$, outward interval padding $\pm 10^{-11}$, integer scale $S = 10^6$, upper-padded weights $W(a) = \lceil S(\log_2(q + \max(0, d)/X_0) - a) \rceil + 1$, and wildcard all-pairs tail edges for ALL $a \ge A_{\max}$). If an integer potential $\Phi : V_{\mathrm{active}} \to \mathbb{Z}$ satisfies $W(e) + \eta + \Phi(v') - \Phi(v) \le 0$ on every explicit and wildcard tail edge (independently verified in 64-bit integer arithmetic with `0` violations), then **every** trajectory $x_0, \dots, x_L \in A_p \cap [X_0, \infty)$ with completely arbitrary unbounded $a_t \ge 1$ obeys $\log_2(x_L / x_0) \le (\operatorname{span}(\Phi) - L \eta) / S \to -\infty$, forcing exit below $X_0$ in finite steps; exact forward verification of all odd $x \in A_p \cap [1, X_0)$ then certifies **ZERO cycles and ZERO divergent orbits** in $A_p$.

| Prime $p$ | $|V_{\mathrm{act}}|$ | `3x+1` Status | `3x+1` Cert. Drift (bits/step) | `3x+1` $\operatorname{span}(\Phi)/S$ | `3x+1` $<50\text{k}$ `(maxL, a1_stay)` | `3x-1` Cert. Drift | `3x+5` Cert. Drift | **`5x+1` Status & Drift** |
|---:|---:|:---:|---:|---:|---|---:|---:|---|
| **`3`** | `370` | **KILLED** | **`-1.014075`** | `2.8000` | `(5, 0)` | `-1.015036` | `-0.864780` | **`SURV` (`maxL=10`, `2,164` $a=1$!)** |
| `5` | `139` | **KILLED** | `-2.979292` | `2.0000` | `(3, 0)` | `-2.990575` | `-2.956997` | KILLED (`-4.527493`) |
| `7` | `80` | **KILLED** | `-7.914075` | `2.5000` | `(2, 0)` | `-7.915036` | `-7.910235` | KILLED (`-4.677493`) |
| **`11`** | `218` | **KILLED** | **`-2.164075`** | `5.2500` | `(4, 122)` | `-2.303924` | `-2.160235` | KILLED (`-1.677493`, `806` $a=1$) |
| `13` | `32` | **KILLED** | `-7.686802` | `2.7273` | `(2, 0)` | `-7.687763` | `-7.597735` | KILLED (`-4.677493`) |
| `17` | `22` | **KILLED** | `-10.414075` | `0.0000` | `(1, 0)` | `-10.415036` | `-10.410235` | KILLED (`-9.677493`) |
| `19` | `19` | **KILLED** | `-10.414075` | `0.0000` | `(1, 0)` | `-9.415036` | `-10.410235` | KILLED (`-9.677493`) |
| `23` | `15` | **KILLED** | `-10.414075` | `0.0000` | `(1, 0)` | `-10.415036` | `-10.410235` | KILLED (`-9.677493`) |
| `29` | `54` | **KILLED** | `-9.914075` | `0.5000` | `(1, 0)` | `-9.915036` | `-9.910235` | KILLED (`-7.177493`) |
| `31` | `10` | **KILLED** | `-10.414075` | `0.0000` | `(1, 0)` | `-10.415036` | `-10.410235` | KILLED (`-9.677493`) |

*Gate-0 Sharpness:* On `3x+1`, `0` cycles exist in $A_p \cap [1, 500)$ for all 10 primes; at $p = 3$, the automaton sharpens the naive $a \ge 2$ bound (`-0.415` bits/step) to **`-1.014075` bits/step** because two consecutive $a = 2$ steps shift by $2 \log_3(3/4) = -0.5237$ exceeding $|I_3| = 0.3691$. Conversely, on **`5x+1`**, $A_3$ **SURVIVES** with positive-weight cycles (both $5/2$ and $5/4$ overlap $[2, 3)$ on $\mathbb{T}_3$, producing `2,164` upward $a=1$ staying steps `< 50,000` and chains up to length `10`!).

---

## Pillar 2 — Combinatorial Lattice-Path & Apéry / Padovan / Perrin Sequence Rigidity

### 2.1 Apéry Numbers $A_n$: 4-Line Lucas Bitmask Kill & Growth Gap (`[P][C]`)

**Theorem 4 (Apéry Mod-4 Law & Unconditional Exclusion, `[P]`):**
1. *For every integer $n \ge 0$, $A_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2 \equiv 1 \pmod 4$.*
2. *Consequently, on `3x+1`, every Apéry number $A_n > 1$ satisfies $a(A_n) \ge 2 \implies T(A_n) \le (3A_n+1)/4 < A_n$, unconditionally killing ALL nontrivial `3x+1` cycles and ALL divergent `3x+1` orbits in $\{A_n\}$.*
3. *Furthermore, $A_{n+1}/A_n > 14$ for all $n \ge 1$ ($A_1/A_0 = 5$, $A_2/A_1 = 14.6$, limit $17 + 12\sqrt 2 \approx 33.9706$), unconditionally forbidding EVERY upward transition $A_m \to A_n$ ($n > m \ge 1$) across `3x+1`, `3x-1`, `3x+5`, and `5x+1`, and killing all nontrivial cycles and divergent orbits across all four maps.*

*Proof.* (1) By Lucas's theorem modulo $2$, $\binom{n}{k}$ is odd iff every $1$-bit of $k$ is a $1$-bit of $n$ ($k \mathbin{\&} n = k$), whereas $\binom{n+k}{k}$ is odd iff adding $n$ and $k$ produces no binary carry ($k \mathbin{\&} n = 0$). Both hold simultaneously iff $k = k \mathbin{\&} n = 0$. Hence for every $k \ge 1$, $\binom{n}{k}\binom{n+k}{k}$ is even, so its square is $\equiv 0 \pmod 4$, leaving $A_n \equiv \binom{n}{0}^2\binom{n}{0}^2 = 1 \pmod 4$.
(3) From $(n+1)^3 A_{n+1} = (2n+1)(17n^2+17n+5) A_n - n^3 A_{n-1}$, induction on $n \ge 1$ with base $A_2/A_1 = 73/5 = 14.6 > 14$ and $A_{n-1} \le A_n / 14$ gives $A_{n+1}/A_n \ge ((34 - \frac{1}{14})n^3 + 51n^2 + 27n + 5)/(n+1)^3 > 14$. Since $(q A_m + |d|)/2 < 3 A_m < 14 A_m < A_{m+1}$ for $q \in \{3, 5\}$, $|d| \le 5$, $m \ge 1$, no upward step exists above $m = 0$ (and $m = 0$: $A_0 = 1$ maps to $1$ on `3x+1, 3x-1, 3x+5` and $3 \notin \{A_n\}$ on `5x+1`). $\square$

*Gate-0 Sharpness:* On $3x + d$ ($d \equiv 1 \pmod 4$), Theorem 4(1) only kills cycles with $\max x_t > d$; Pillar 4 confirms **`d = +17 {1, 5} = {A_0, A_1}`** is the unique pure Apéry cycle among all `404` cycles!

### 2.2 Central Delannoy $D_n$, Motzkin $M_n$, & Little Schröder $s_n$ (`[P][C]`)

**Theorem 5 (Effective Ratio & Mod-4 Rigidity of Lattice-Path Sequences, `[P]`):**
1. **Central Delannoy $D_n = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} = \sum_{k=0}^n \binom{n}{k}^2 2^k$:** Every $D_n$ satisfies $D_n \equiv 1 + 2n \pmod 4$ (all $k \ge 2$ terms vanish mod $4$; $k=0,1$ give $1 + 2n^2 \equiv 1 + 2n \pmod 4$), so every $D_n$ is odd. From $(n+1)D_{n+1} = 3(2n+1)D_n - n D_{n-1}$, induction gives **$D_{n+1}/D_n > 4$ for all $n \ge 1$** ($D_2/D_1 = 13/3 > 4$, step $\ge (5.75n+3)/(n+1) > 4$, limit $3 + 2\sqrt 2 \approx 5.8284$). Thus **zero upward transitions** exist for $n \ge 1$ across `3x+1, 3x-1, 3x+5, 5x+1`, killing all divergent orbits and all nontrivial cycles **except Gate-0 `5x+1 {1, 3} = {D_0, D_1}`**!
2. **Motzkin $M_n$:** From $(n+3)M_{n+1} = (2n+3)M_n + 3n M_{n-1}$, setting $r_n := M_n/M_{n-1}$, two-sided induction proves
   $$\frac{3n}{n+2} \le \frac{M_n}{M_{n-1}} < 3 \qquad \forall n \ge 2 \quad (\text{strict for } n \ge 3).$$
   *Proof:* Base $r_2 = 2 \in [3/2, 3)$. If $r_n \in [\frac{3n}{n+2}, 3)$, then $r_{n+1} = \frac{2n+3}{n+3} + \frac{3n}{(n+3)r_n} \le \frac{2n+3 + n+2}{n+3} = \frac{3n+5}{n+3} < 3$, and $r_{n+1} > \frac{2n+3 + n}{n+3} = \frac{3(n+1)}{(n+1)+2}$. $\square$
   Hence $M_{n+1}/M_n > 9/5 > 3/2$ for all $n \ge 2$ (`q = 3`) and $> 5/2$ for all $n \ge 10$ (`q = 5`), unconditionally killing all upward steps above $N_0$, all divergent orbits, and all nontrivial cycles across all 4 maps!
3. **Little Schröder $s_n$:** Using the Narayana representation $s_n = \sum_{k=1}^n N(n,k) 2^{k-1}$ ($n \ge 1$), every $s_n$ satisfies $s_n \equiv 1 + n(n-1) \pmod 4$ (period `4`: `1, 1, 3, 3, ...`, always odd). From $(n+1)s_n = 3(2n-1)s_{n-1} - (n-2)s_{n-2}$ ($n \ge 3$), induction gives **$s_{n+1}/s_n > 7/2$ for all $n \ge 2$** ($s_3/s_2 = 11/3 > 3.5$, step $\ge (\frac{40}{7}n - \frac{17}{7})/(n+1) > 3.5$, limit $3 + 2\sqrt 2$). Thus **zero upward transitions** exist for $n \ge 2$ across all 4 maps, killing all divergent orbits and all nontrivial cycles **except Gate-0 `5x+1 {1, 3} = {s_1, s_2}`**!

### 2.3 Padovan $P_n$ & Perrin $R_n$: Effective Pisot Inter-Power Gap Kill + Evertse Finiteness (`[P][C][R]`)

Both $P_n$ ($P_0 = P_1 = P_2 = 1$, $P_n = P_{n-2} + P_{n-3}$) and $R_n$ ($R_0 = 3, R_1 = 0, R_2 = 2$, $R_n = R_{n-2} + R_{n-3}$) have characteristic polynomial $t^3 - t - 1 = 0$, with unique real **plastic ratio** $\rho \approx 1.324717957245$ and complex conjugate roots $\alpha, \bar{\alpha}$ of modulus $|\alpha| = \rho^{-1/2} \approx 0.868837 < 1$ (Pisot number!).

Because $\rho < 3/2$, a naive $u_{n+1}/u_n > 3/2$ ratio test fails — **however**, because $\rho$ is a degree-3 algebraic unit, **no upward Collatz multiplier lies in $\{\rho^k : k \ge 1\}$**:
$$\rho = 1.3247 < \frac{3}{2} = 1.5000 < \rho^2 = 1.7549, \qquad 1 < \frac{5}{4} = 1.2500 < \rho, \qquad \rho^3 = 2.3247 < \frac{5}{2} = 2.5000 < \rho^4 = 3.0796.$$

**Theorem 6 (Effective Inter-Power Gap Exclusion for Padovan & Perrin, `[P]` + `[R: Evertse 1984]`):**
1. *Exact Binet representations $R_n = \rho^n + 2 \operatorname{Re}(\alpha^n)$ and $P_n = c_0 \rho^n + 2 \operatorname{Re}(c_1 \alpha^n)$ ($c_0 = \frac{\rho^2(\rho+1)}{2\rho+3} \approx 0.722124$, $2|c_1| \approx 0.490750$; verified to $< 6 \times 10^{-15}$ relative error) yield $|u_n/(c_0 \rho^n) - 1| \le \varepsilon(n) := \frac{2|c_1|}{c_0} \rho^{-3n/2}$. For all $n \ge N_0 = 20$ ($P_{20} = 200, \varepsilon \le 0.000147$; $R_{20} = 277, \varepsilon \le 0.000434$), every consecutive-power band $[\rho^k \frac{1-\varepsilon}{1+\varepsilon},\; \rho^k \frac{1+\varepsilon}{1-\varepsilon}]$ is strictly disjoint from all upward step ratios $(3u_n \pm d)/(2u_n)$ ($|d| \le 5$), $(5u_n+1)/(4u_n)$, and $(5u_n+1)/(2u_n)$.*
2. *Therefore, **ZERO upward transitions** $u_n \to u_m$ ($m > n$) occur for $n \ge 20$ across `3x+1, 3x-1, 3x+5, 5x+1` in EITHER Padovan or Perrin! This **effectively and unconditionally kills ALL divergent orbits and ALL nontrivial `3x+1` cycles** across all $\infty$ Padovan and Perrin numbers, while exhaustive verification of $n < 20$ identifies **Gate-0 `3x-1 {5, 7}` (pure Perrin & pure Padovan)** and **`5x+1 {1, 3}` (pure Padovan)** as the ONLY nontrivial cycles across all four maps!*
3. *For arbitrary-$a_t$ downward transitions $q u_m + d = 2^a u_n$ ($m > n$), writing $u_m, u_n$ in Binet form yields a non-degenerate $S$-unit equation over $K = \mathbb{Q}(\rho, \alpha)$ with $S = \{\text{places above } 2, \infty\}$; by Evertse's Subspace Theorem `[R: Evertse 1984]`, only finitely many transitions exist in total.*

### 2.4 Exhaustive Transition & Cycle Catalog (`p2_combinatorial_sequences.py`, `[C]`)

| Sequence | Checked Range (Max Magnitude) | Effective Upward-Kill $N_0$ | `3x+1` Odd Edges (Nontriv. Cycles) | `3x-1` Odd Edges (Nontriv. Cycles) | `3x+5` Odd Edges (Nontriv. Cycles) | `5x+1` Odd Edges (Nontriv. Cycles) |
|---|---|---:|---|---|---|---|
| **Apéry $A_n$** | $n \le 120$ ($\sim 10^{179}$) | `1` (also $\equiv 1\bmod 4$) | `1->1, 5->1` (`0`) | `1->1` (`0`) | `1->1, 5->5` (`0`) | none (`0`) |
| **Delannoy $D_n$** | $n \le 200$ ($\sim 10^{151}$) | `1` | `1->1` (`0`) | `1->1, 3->1` (`0`) | `1->1` (`0`) | `1->3, 3->1` (**`{1, 3}`**) |
| **Motzkin $M_n$** | $n \le 250$ ($\sim 10^{115}$) | `1` (`q=3`), `9` (`q=5`) | `1->1, 21->1` (`0`) | `1->1` (`0`) | `1->1, 9->1` (`0`) | `51->1` (`0`) |
| **Little Schröder $s_n$** | $n \le 200$ ($\sim 10^{149}$) | `2` | `1->1` (`0`) | `1->1, 3->1, 11->1` (`0`) | `1->1` (`0`) | `1->3, 3->1` (**`{1, 3}`**) |
| **Padovan $P_n$** | $n \le 250$ ($\sim 10^{30}$) | `20` (Pisot gap) | `8` edges (`0`)* | `1->1, 3->1, 5<->7` (**`{5, 7}`**) | `1->1, 3->7, 5->5, 9->1` (`0`) | `1<->3, 7->9` (**`{1, 3}`**) |
| **Perrin $R_n$** | $n \le 250$ ($\sim 10^{30}$) | `20` (Pisot gap) | `3->5, 853->5` (`0`) | `5<->7, 39->29` (**`{5, 7}`**) | `3->7, 5->5, 17->7, 277->209` (`0`) | none (`0`) |

*\*Padovan `3x+1` odd edges ($n \le 250$): `1->1`, `3->5->1`, `9->7`, `21->1`, and the 4-node downward chain `65 (P_{16}) -> 49 (P_{15}) -> 37 (P_{14}) -> 7 (P_8)`. Notice also Perrin `R_{24} = 853 --a=9--> R_5 = 5` on `3x+1` and `R_{20} = 277 --a=2--> R_{19} = 209` on `3x+5`!*

---

## Pillar 3 — Greedy Fibonacci–Sylvester Egyptian-Fraction Collapse & Sylvester-Cascade Blowup

For any rational $r \in (0, 1)$, let $L_{\mathrm{Egy}}(r)$ be the length of its greedy Fibonacci–Sylvester Egyptian expansion (repeatedly subtracting $1/\lceil 1/r \rceil$). For a Collatz step $x \to y = T(x)$ ($y \neq x$), evaluate $L_{\mathrm{Egy}}(\min(x, y)/\max(x, y))$: downward steps ($a \ge 2$) evaluate $y/x = (3x+1)/(2^a x)$, and upward steps ($a = 1$) evaluate $x/y = 2x/(3x+1)$.

### 3.1 Exact Downward 3-Term Collapse & Sharp Cubic Threshold (`[P][C]`)

**Theorem 7 (Universal Downward 3-Term Collapse on `3x+1`, `[P]`):**
*Let $a \ge 2$ and let $x > 1$ be any odd integer with $a(x) = a$ and $T(x) = (3x+1)/2^a > 1$. Define*
$$(d_1, d_2, X_{\mathrm{stab}}(a)) := \begin{cases} \bigl(\frac{2^a+2}{3},\; 2^{a-1} d_1,\; 2^{a-2} d_1^2 - \frac{d_1}{2}\bigr) & \text{if } a \text{ is even}, \\[4pt] \bigl(\frac{2^a+1}{3},\; 2^a d_1,\; 2^a d_1^2 - d_1\bigr) & \text{if } a \text{ is odd}. \end{cases}$$
*Then:*
1. *(Algebraic Identity):* $\dfrac{3x+1}{2^a x} = \dfrac{1}{d_1} + \dfrac{1}{d_2} + \dfrac{1}{2^a x}$ *identically for all $x > 1$ (so the optimal non-greedy Egyptian length is $\le 3$ universally).*
2. *(Exact Greedy Collapse Criterion):* *The greedy Fibonacci–Sylvester expansion equals $[d_1, d_2, 2^a x]$ (hence $L_{\mathrm{Egy}} = 3$) **if and only if** $x > X_{\mathrm{stab}}(a)$!*
3. *(Unconditional `a = 2, 3` Collapse):* *For **$a = 2$** ($X_{\mathrm{stab}}(2) = 3$) and **$a = 3$** ($X_{\mathrm{stab}}(3) = 69$, plus the four pre-stabilization values $x \in \{13, 29, 45, 61\}$ which all reduce to $L_{\mathrm{Egy}} = 3$), **$L_{\mathrm{Egy}}(T(x)/x) = 3$ IDENTICALLY for 100% of all odd $x > 1$**!*

*Proof.* Since $T(x) > 1 \implies 3x + 1 > 2^a$, we have $2^a/3 - 1/3 < 2^a x/(3x+1) < 2^a/3$.
- *Even $a \ge 2$:* $2^a \equiv 1 \pmod 3$, so $q_a := (2^a-1)/3 < 2^a x/(3x+1) < q_a + 1/3 \implies d_1 = q_a + 1 = (2^a+2)/3$ (even). Putting $c_a := d_1/2 = (2^{a-1}+1)/3$, the remainder is $\frac{3x+1}{2^a x} - \frac{1}{d_1} = \frac{6x + 2^a + 2}{2^a(2^a+2)x} = \frac{x + c_a}{2^{a-1} d_1 x} = \frac{1}{d_2} + \frac{1}{2^a x}$. Its reciprocal is $d_2 - \frac{d_2 c_a}{x + c_a}$, whose ceiling equals $d_2$ **iff** $\frac{d_2 c_a}{x + c_a} < 1 \iff x > d_2 c_a - c_a = X_{\mathrm{stab}}(a)$, leaving the unit fraction $\frac{1}{2^a x}$.
- *Odd $a \ge 3$:* $2^a \equiv 2 \pmod 3$, so $q_a := (2^a-2)/3$ and $2^a x/(3x+1) > q_a$ (as $3x+1 > 2^a$); actually $q_a < 2^a x/(3x+1) < q_a + 2/3 \implies d_1 = q_a + 1 = (2^a+1)/3$ (odd). The remainder is $\frac{3x+1}{2^a x} - \frac{1}{d_1} = \frac{3x + 2^a + 1}{2^a(2^a+1)x} = \frac{x + d_1}{2^a d_1 x} = \frac{1}{d_2} + \frac{1}{2^a x}$, whose reciprocal is $d_2 - \frac{d_2 d_1}{x + d_1}$, giving greedy denominator $d_2$ **iff** $x > d_2 d_1 - d_1 = X_{\mathrm{stab}}(a)$.
- *Prefix check for $a = 3$ ($x \equiv 13 \pmod{16}$, $x \le 69$):* $x = 13 \to [3, 20, 780]$; $x = 29 \to [3, 22, 1914]$; $x = 45 \to [3, 23, 1035]$; $x = 61 \to [3, 23, 4209]$ — all `4/4` have $L_{\mathrm{Egy}} = 3$. $\square$

**Verification (`p3_egyptian_collapse.py`, `[C]`):** `0` errors across `12,499` `a=2` steps (`100%` `[2,4,4x]`), `6,250` `a=3` steps (`100%` $L=3$), and ALL `x < 100,000` with $x > X_{\mathrm{stab}}(a)$; **exact sharpness** verified at BOTH the smallest valid $x > X_{\mathrm{stab}}(a)$ (`L=3`, exact formula) AND the largest valid $x \le X_{\mathrm{stab}}(a)$ ($d_2$ drops by `-1`) across **all $a = 2, 3, \dots, 30$** (up to $X_{\mathrm{stab}}(30) = 3.4387 \times 10^{25}$!). Below $X_{\mathrm{stab}}(a)$ (the cubic pre-stabilization regime $x \lesssim 2^{3a}/9$), greedy lengths briefly bloom up to `maxL = 9` at $a = 7, 8$ (`< 100k`) before snapping permanently to `L = 3`.

### 3.2 Exact Unbounded Sylvester-Cascade Blowup on `3x+1` Upward `a = 1` Steps (`[P][C]`)

**Theorem 8 (Unbounded Sylvester-Cascade Growth for `3x+1` Upward Steps, `[P]`):**
*Define Sylvester's remainder sequence $t_1 = 6$, $t_{k+1} = t_k(t_k + 1)$ (`6, 42, 1806, 3263442, 10650056950806, ...`) and denominators $s_1 = 2$, $s_{k+1} = t_k + 1$ (`2, 7, 43, 1807, 3263443, ...`). For every odd $x \ge 3$ with $a(x) = 1$ ($x \equiv 3 \pmod 4$), $\frac{2x}{3x+1} = \frac{2}{3} - \varepsilon_x$ with $\varepsilon_x = \frac{2}{3(3x+1)} > 0$. Then:*
1. *For every $k \ge 0$, the greedy expansion of $\frac{2x}{3x+1}$ begins with the exact Sylvester prefix $[s_1, \dots, s_{k+1}]$ **if and only if** $3(3x + 1) > 2 t_{k+1}$, and in that case **$L_{\mathrm{Egy}}(2x/(3x+1)) \ge k + 2$**.*
2. *Consequently, **$L_{\mathrm{Egy}}(2x/(3x+1)) \ge \log_2 \log_2 x - O(1) \to \infty$ unconditionally** as $x \to \infty$!*
3. *(Complete All-$\mathbb{N}$ Classification of $L_{\mathrm{Egy}} \le 3$):* *Since $x \ge 402 \implies 3(3x+1) > 2 t_3 = 3612 \implies L_{\mathrm{Egy}} \ge 4$, there are **precisely FIVE** odd integers $x$ with $a(x) = 1$ and $L_{\mathrm{Egy}} \le 3$: $x = 3$ (`[2, 10]`, $L = 2$), and $x \in \{7, 11, 23, 107\}$ ($L = 3$).*

*Proof.* By induction on $k$, $\frac{2}{3} - \sum_{j=1}^k \frac{1}{s_j} = \frac{1}{t_k}$, so after subtracting the first $k$ Sylvester terms the remainder is $r_k = \frac{1}{t_k} - \varepsilon_x$. The next greedy denominator equals $s_{k+1} = t_k + 1$ iff $\frac{1}{t_k + 1} < \frac{1}{t_k} - \varepsilon_x < \frac{1}{t_k}$, i.e., $0 < \varepsilon_x < \frac{1}{t_k} - \frac{1}{t_k+1} = \frac{1}{t_{k+1}} \iff 3(3x+1) > 2 t_{k+1}$. Subtracting $\frac{1}{t_k+1}$ leaves $r_{k+1} = \frac{1}{t_{k+1}} - \varepsilon_x > 0$, forcing at least one more term ($L \ge k + 2$). Since $t_k \sim c_S^{2^k}$ ($c_S \approx 1.264085$), $k = \log_2 \log_2 x - O(1)$. $\square$

**Verification (`p3_egyptian_collapse.py`, `[C]`):** `0` Sylvester-prefix errors across all `12,500` `a=1` steps `< 50,000` (`mean = 7.9625`, `max = 15`); sharp $t_4 = 3,263,442$ threshold confirmed at $x = 725,207$ (`[2, 7, 43, 1808, ...]`, $L = 11$) vs. $x = 725,211$ (`[2, 7, 43, 1807, ...]`, $L = 5$).

### 3.3 Gate-0 Controls: Exact `3x-1` Sign-Conjugacy Mirror, `3x+5` Mod-5 Split, & `5x+1` (`[P][C]`)

**Theorem 9 (Exact `3x-1` Sign-Conjugacy Mirror Law, `[P]`):**
*On `3x-1`, the collapse and blowup regimes **invert completely**:*
1. *Every upward `a = 1` step ($x \equiv 1 \pmod 4$, $x \ge 5$) satisfies $\frac{2x}{3x-1} = \frac{1}{2} + \frac{1}{6} + \frac{1}{\frac{3}{2}(3x-1)}$ (greedy for all $x \ge 9$, plus $x = 5 \to [2, 5, 70]$), giving **$L_{\mathrm{Egy}} = 3$ identically for 100.00% of all `a = 1` steps** (`12,499/12,499` `< 50k`, `0` errors)!*
2. *Every downward `a >= 2` step $\frac{3x-1}{2^a x} = \frac{3}{2^a} - \frac{1}{2^a x}$ approaches $3/2^a$ from **below**, triggering an **unbounded Sylvester cascade** (`a = 2` shadows $\frac{1}{2} + \frac{1}{5} + \frac{1}{21} + \frac{1}{421} + \dots$: `mean = 7.3320`, `max = 13` `< 50k`)!*

*Additional Gate-0 Controls (`[C]`):*
- **`3x+5` (`a = 2`, $x \ge 17$):** $\frac{3x+5}{4x} = \frac{1}{2} + \frac{1}{4} + \frac{5}{4x}$ has residual numerator `5` (instead of `1`), splitting $L_{\mathrm{Egy}}$ sharply by $x \bmod 5$: $x \equiv 0 \pmod 5 \implies L = 3$ (`1,249/1,249`), $x \equiv 1, 2, 4 \pmod 5 \implies L = 4$ (`3,750/3,750`), and $x \equiv 3 \pmod 5 \implies L = 4$ iff $3 \mid x$ (`416`) and $L = 5$ iff $3 \nmid x$ (`833`, exact `1:2` ratio). Meanwhile `a = 1` triggers a Sylvester cascade (`mean = 7.759`, `max = 15`).
- **`5x+1`:** BOTH upward branches `a = 1` (`2/5 - eps`, `mean = 7.479`, `max = 13`) and `a = 2` (`4/5 - eps`, `mean = 7.490`, `max = 13`) trigger Sylvester cascades; downward `a = 3` (`3,125/3,125`) and `a = 4` (`1,562/1,562` for $x > 3$) collapse to $L = 3$ ($\frac{1}{2}+\frac{1}{8}+\frac{1}{8x}$ and $\frac{1}{4}+\frac{1}{16}+\frac{1}{16x}$), while `a = 5` (`5/32` has 3-term greedy expansion) blooms below stabilization (`mean = 5.344`, `max = 11`).

---

## Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes + `3` `5x+1` Cycles, `[C]`)

Generated from scratch (`p4_404_cycles_audit.c`) and verified against the exact catalog count: **404** primitive nontrivial positive $3x \pm d$ cycles (`1 <= |d| <= 299`, odd $d$, $3 \nmid d$, $K \ge 2$), totaling **5,943** nodes ($\max = 2,277,097$), plus the **3** known `5x+1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`, `8` edges).

### 4.1 $A_p$ & Boyd $J_p$ Audit (`p <= 31`, `[C]`)

| Prime $p$ | Pure $A_p$ in `404` | $A_p$ Node Rate (`5,943`) | Theoretical Benford $|I_p|$ | Boyd $J_p$ Cycles Hit / Node Hits | Distinct $J_p$ Nodes Hit |
|---:|---:|---:|---:|---|---|
| `3` | **`3`** (`d=+55{7,19}`, `+101{19,79,169}`, `+247{7,67}`) | `35.67%` (`2,120`) | `36.91%` | `21` / `21` | `{7}` |
| `5` | `0` | `13.73%` (`816`) | `13.86%` | `0` / `0` | *(all even)* |
| `7` | `0` | `7.45%` (`443`) | `7.92%` | `42` / `47` | `{295, 299, 337, 341}` |
| `11` | `0` | `20.97%` (`1,246`) | `21.54%` | `53` / `59` (+`1` in `5x+1`: `3`) | `{7, 77, 113, 1291}` |
| `13` | `0` | `2.73%` (`162`) | `3.12%` | `0` / `0` | *(all even)* |
| `17` | `0` | `2.17%` (`129`) | `2.14%` | `0` / `0` | *(all even)* |
| `19` | `0` | `1.90%` (`113`) | `1.84%` | `0` / `0` | *(none)* |
| `23` | `0` | `1.28%` (`76`) | `1.42%` | `0` / `0` | *(all even)* |
| `29` | `0` | `5.35%` (`318`) | `5.16%` | `29` / `29` (+`1` in `5x+1`: `13`) | `{13, 827}` |
| `31` | `0` | `0.62%` (`37`) | `0.95%` | `0` / `0` | *(none)* |

*Union $\bigcup_{p \le 31} J_p$:* `97/404` cycles touch at least one element (`135/5,943` node hits), `0/404` pure. *`5x+1` cycles:* `0/3` pure $A_p$ for all $p \le 31$. Note how all `3` pure $A_3$ cycles occur strictly at large positive $d$ (`+55, +101, +247`) where $x < d$ breaks the $a=1$ exit bound of Theorem 3A (e.g., on `d=+101`, $19 \xrightarrow{a=1} 79 = 2221_3$ jumps over a full power of $3$!).

### 4.2 Combinatorial Confinement Audit Across `404` Cycles & `5x+1` (`[C]`)

| Sequence | Pure Cycles in `404` | Touching `404` / Node Hits | Exact Pure `404` Witnesses | Pure `5x+1` Witnesses |
|---|---:|---:|---|---|
| **Apéry $A_n$** | **`1`** | `72` / `82` | `d = +17 {1, 5}` | none |
| **Central Delannoy $D_n$** | `0` | `49` / `53` | none | **`5x+1 {1, 3}`** |
| **Motzkin $M_n$** | `0` | `55` / `63` | none | none |
| **Little Schröder $s_n$** | `0` | `63` / `69` | none | **`5x+1 {1, 3}`** |
| **Padovan $P_n$** | **`4`** | `121` / `181` | `d=-1{5,7}`, `+11{1,7}`, `+17{1,5}`, `+145{1,37}` | **`5x+1 {1, 3}`** |
| **Perrin $R_n$** | **`1`** | `122` / `167` | **`d = -1 {5, 7}`** (`100%` pure Perrin!) | none |

### 4.3 Exact Greedy Egyptian Length $L_{\mathrm{Egy}}$ Distribution Across All `5,943` Cycle Edges (`[C]`)

Across all `5,943` edges of the `404` real primitive cycles: **`mean = 5.1763`**, **`median = 5`**, **`min = 1`**, **`max = 12`** (histogram: `L=1: 58, 2: 52, 3: 578, 4: 1060, 5: 1955, 6: 1279, 7: 640, 8: 222, 9: 76, 10: 16, 11: 6, 12: 1`).

| Stratum | Edges $N$ | Mean $L_{\mathrm{Egy}}$ | Median | Max | Share $L \le 4$ |
|---|---:|---:|---:|---:|---:|
| `d > 0`, upward (`a = 1`) | `2,482` | **`5.180`** | `5` | `12` | `33.0%` |
| `d > 0`, upward (`a >= 2`, $x < d$) | `276` | `4.264` | `4` | `8` | `53.6%` |
| `d > 0`, downward (`a >= 2`) | `2,044` | **`4.917`** | `5` | `11` | `33.1%` |
| `d < 0`, upward (`a = 1`) | `703` | **`5.585`** | `5` | `9` | `9.2%` |
| `d < 0`, downward (`a >= 2`) | `438` | **`6.285`** | `6` | `11` | `9.1%` |

*Key Findings:*
- The **Sign-Conjugacy Directional Flip** holds cleanly across the full `5,943`-edge ensemble: for $d > 0$, upward `a = 1` edges exceed downward `a >= 2` edges (`5.180` vs. `4.917`); for $d < 0$, downward `a >= 2` edges strongly exceed upward `a = 1` edges (`6.285` vs. `5.585`).
- Exactly **`20/404`** cycles are **pure $L_{\mathrm{Egy}} \le 3$** (`29/404` pure $L \le 4$), including **BOTH** nontrivial `3x-1` cycles: `{5, 7}` (`L = [3, 3]`) and **`{17, 25, 37, 55, 41, 61, 91}` (`L = [3, 3, 3, 3, 3, 3, 3]`)** (all five `a=1` edges locked to `L=3` by Theorem 9, and both small downward edges `41/55` and `17/91` collapsing to `L=3`)!
- On `5x+1`: `{1, 3}` has `L = [1, 1]`; `{13, 33, 83}` has `L = [3, 4, 4]`; `{17, 43, 27}` has `L = [5, 3, 3]` (its upward `a=1` edge hits `L=5`, while both downward `a=3` edges collapse to `L=3`).

---

## Pillar 5 — Honest Barrier & Global Synthesis (`[P][C][H]`)

| Territory / Mechanism | Status | Unconditional Scope & Honest Barrier |
|---|---|---|
| **Harmonic anomaly sets $A_p$ ($p \in \{3,5,7,11,13,17,19,23,29,31\}$)** | **UNCONDITIONALLY KILLED (`[P][C]`)** | Zero `3x+1` cycles & zero divergent orbits ($\Delta = \infty$, zero Baker/Rhin/Barina; 3-line elementary kill for 9/10 primes incl. $p=3$, certified Bellman–Ford automaton for $p=11$). **Barrier (`[H]`):** The complement $\mathbb{T}_p \setminus I_p$ has full Benford measure `63.09%–99.05%` and mixes freely under $\log_p 3 - a\log_p 2$; real `3x +- d` cycles obey Benford's law $|I_p|$ across all 10 primes. |
| **Boyd trees $J_p$ ($p \le 31$, incl. $|J_{11}| = 638$)** | **FINITE & ACYCLIC (`[P][C]`)** | Exact finite sets (`0` `3x+1` edges across `365` odd elements up to $10^{30}$). **Barrier (`[H]`):** $J_p$ is finite (conjecturally finite for all $p$ `[R: Boyd 1994]`) and only probes a sparse set of exceptional denominators; it imposes no constraint on bulk orbits. |
| **Apéry, Delannoy, Motzkin, Little Schröder, Padovan, Perrin** | **ALL 6 UNCONDITIONALLY KILLED (`[P][C]`)** | Zero nontrivial `3x+1` cycles & zero divergent orbits across all $\infty$ terms, **100% effectively** (Lucas mod-4, elementary ratio induction, and Pisot inter-power gap $N_0 = 20$ for Padovan/Perrin!). **Barrier (`[H]`):** All six sequences have exponential growth ($\lambda^n$, zero density); they cannot obstruct dense arithmetic subsets or general cycles. |
| **Greedy Egyptian step-ratio length $L_{\mathrm{Egy}}$** | **EXACT STRUCTURAL LAW, ZERO CYCLE OBSTRUCTION (`[P][C][H]`)** | Proves exact $O(1)$ 3-term downward collapse ($x > X_{\mathrm{stab}}(a)$, 100% for $a \in \{2,3\}$) vs. $\Omega(\log\log x)$ upward Sylvester blowup (and exact sign-conjugacy mirror on `3x-1`). **Barrier (`[H]`):** $L_{\mathrm{Egy}}(\min(x_t,x_{t+1})/\max(x_t,x_{t+1}))$ is a purely local function of $(x_t, a_t)$ with no global cycle conservation law (`20/404` real cycles achieve pure $L \le 3$, and large cycles simply pay the Sylvester cost on `a=1` edges). |

**Bottom Line (`[H]`):** Continent 272 (`Test 299`) cleanly seals harmonic-number $p$-adic valuations, Boyd trees, classical combinatorial lattice-path/Pisot sequences, and greedy Egyptian step-ratio expansions as **standalone global engines** for `Collatz.Conjecture`, while delivering **nine clean, self-contained unconditional theorems** (`Theorems 1–9`), a sharp Gate-0 separation (`5x+1` surviving $A_3$, pure Perrin/Padovan/Delannoy/Schröder/Apéry cycle witnesses, and the exact `3x-1` Egyptian mirror), and a `2.07s` memory-bounded reproducible verification suite.
