# Wave 160A — Continent 305 (Test 332) & Continent 306 (Test 333): Temperley–Lieb / Dyck / Non-Crossing Partitions / Speicher Free Cumulants & Combinatorial Game Theory / Conway's Nimber Field $(\mathbb{N}, \oplus, \otimes)$

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#119` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 305 (`Elimination Filter Test 332`):** Exact modular $TL_n(\delta)$ subalgebra collapse (`14 -> 5`, `429 -> 4`, `16,796 -> 125`, `134.37\times` collapse, proving exact `5/9` loop rate on collapsed $TL_4$ vs naive `1/2`); **Motzkin-Balanced Kill** ($u \le v \implies S \ge 2K$, unconditionally killing `100%` of $d<0$ & nontrivial `3x+1` cycles vs `35/404` real $d\ge 7$ cycles) + `(1,2)`-Dyck kill; exact `5x+1` Dyck-excursion phase transition (`2/3` escape across `800k` excursions); **Speicher free cumulants** of Haar `Geom(1/2)` (`2,2,6,30,210,1834`), refutation of unsigned Kesten–McKay (proving alternating $\kappa_{2r}=(-1)^{r-1}4C_{r-1}$), & girth-controlled departure at $g_\infty(3)=10$ (`+20`) vs $g_\infty(5)=12$ (`+48`); & refutation of $TL_n \triangleleft B_n$ ideal hypothesis (absorbing into $J_0$). Independently replay-verified (`EXIT 0`, `2.66 s`).
> - **Part II — Continent 306 (`Elimination Filter Test 333`):** Exact Conway Nimber field $(\mathbb{N}, \oplus, \otimes)$ verification (`16.78M` $\mathbb{F}_{256}$ triples + all `65,535` $\mathbb{F}_{65536}$ inverses, `0` errors); pure Nim-Collatz bijection criterion ($d\equiv 0,1\pmod 4$ for $q=3$) & exact cycle spectrum vs non-$\mathbb{F}_4$ `q=5,7` monodromy lift (`maxL=15`); **Hybrid Nim-Collatz unconditional boundedness** (`0` divergent orbits $\forall q,d$) + **refutation** of global convergence of $T_{\mathrm{hyb}}^{(3,1)}$ (`99.888%` enter `87,382` pure-odd 3-cycles + `256` exact closed-form mixed 2-cycles, whereas $T_{\mathrm{hyb}}^{(3,3)}$ converges `100%` to `0`); Game-C Mod-3 partition proving `0` nontrivial `P -> P` transitions on `3x+1` & `0` total on `5x+1`; exact Weyl–Fourier Wythoff correlation formula matching all 4 maps to `< 0.0001`; & complete `404+3` atlas (`0/404` Nim-sum P-positions vs `37/404` valuation-Nim P-positions, `2` triple-P `[ABC]` cycles). Independently replay-verified (`EXIT 0`, `2.06 s`).

---

## PART I — Continent 305 (Elimination Filter Test 332)

# Wave 160A-A — Continent 305 (Elimination Filter Test 332): Temperley–Lieb Algebras $TL_n(\delta)$, Dyck Paths, Non-Crossing Partitions $NC(m)$, Kreweras Complements $K(\pi)$, Brauer Diagrams $B_n(\delta)$, & Speicher Free Cumulants $\kappa_n$

**Epistemic Legend:** `[P]` Proved rigorously (exact algebra / combinatorics, verified in exact integer/rational arithmetic); `[C]` Certified computational audit (exact enumeration, exact Markov solve, or 256-/512-bit trajectory census); `[R]` Refutation of a natural hypothesis or ansatz; `[H]` Honest epistemic barrier.

**Reproducibility:** All four parts compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute end-to-end under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (`2.66s` total wall time, exit code `0`, `0` errors across all verification assertions). Scripts: `p1_dyck_temperley_lieb.c`, `p2_noncrossing_kreweras.c`, `p3_free_cumulants.py`, `p3_brauer_algebra.c`, `p4_404_cycles_dyck_tl.c`, `replay.sh`.

---

## Executive Summary & Headline Results

Continent 305 explores a completely virgin algebraic-combinatorial domain (`0` prior entries across Continents 1–304): planar and non-planar diagram algebras ($TL_n(\delta), B_n(\delta)$), Dyck/Motzkin lattice paths, the Kreweras-complemented non-crossing partition lattice $NC(m)$, and Speicher's non-crossing free-probability cumulants $\kappa_n$ driven by accelerated odd Collatz dynamics $T_{q, d}(x) = (qx + d)/2^{a(x)}$ ($a(x) = v_2(qx + d)$).

### Headline `[P]` Theorems & `[R]` Refutations

1. **Exact Modular Subalgebra Collapse of Residue-Driven $TL_n(\delta)$ Walks (`Theorem 1.1`, `[P]`+`[C]`):** Under $i_t = (x_t \bmod (n-1)) + 1$ ($t \ge 1$), every odd $3x \pm d$ ($3 \nmid d$) trajectory obeys $\gcd(x_t, 6) = 1$, deleting all generators $e_k$ with $\gcd(k - 1, \gcd(6, n - 1)) > 1$:
   - For $n = 3m + 1$ with $m$ odd ($n = 4, 10, 16, \dots$): deleting $e_1, e_4, \dots, e_{3m-2}$ splits the algebra into $m$ pairwise-commuting $TL_3(\delta)$ blocks plus frozen strand $1$, collapsing dimension from $C_{3m+1}$ to **$5^m$** (`14 -> 5` at $n=4$; `16,796 -> 125` at $n=10$, a `134.37x` collapse) and permanently locking through-strands at $p(D) \ge m + 1$ ($p = 0$ unreachable).
   - For $n = 6k + 1$ ($n = 7, 13, \dots$): only even generators with $k \equiv 2, 0 \pmod 6$ survive, collapsing $TL_n(\delta)$ to a **commutative Boolean algebra** of dimension **$2^{(n-1)/3}$** (`429 -> 4` at $n=7$), locking $p(D) \ge (n+2)/3$, and forcing deterministic loop count $\ell(W_L) = L - 2$ (`198/200 = 0.99000` at $n=7$).
   - **Refutation (`[R]`+`[P]`, `Corollary 1.1a`):** Naive iid modeling on the collapsed $TL_4$ subalgebra $\langle e_2, e_3 \rangle$ predicts loop rate `1/2 = 0.5000`, which is **refuted** by exact Collatz trajectories (`0.5544` on `3x+1`, `0.5521` on `3x-1`, `0.5492` on `3x+5`). Because $x_{t+1} \equiv (-1)^{a_t} d \pmod 3$, the parity of $a_t \sim \mathrm{Geom}(1/2)$ biases $\{e_2, e_3\}$ to exact iid weights `(2/3, 1/3)`, proving exact asymptotic loop rate $(2/3)^2 + (1/3)^2 = \mathbf{5/9 \approx 0.555556}$.
   - **Mod-5 Splitting on `3x+5` in $TL_6$ (`[P]`+`[C]`):** On `3x+5`, $5 \mid x_t$ is invariant, splitting orbits into `20%` trapped at $\{e_1\}$ ($p=4$) and `80%` trapped in $\langle e_2,e_3,e_4,e_5\rangle \cong TL_5$ ($p_{\min} = 2$), giving `0.00%` absorption into $p = 0$ and `final_p = 2.436` (exact $0.8 \cdot 2 + 0.2 \cdot 4 = 2.400$), while `5x+1` collapses by $5 \nmid x_t$ to $TL_5$ (`dim 42`, $p_{\min} = 2$).
2. **Exact Dyck-Balanced Excess-Drop Floor & Motzkin-Balanced Super-Contracting Rigidity (`Theorems 1.2 & 1.3`, `[P]`+`[C]`):**
   - Every balanced $(1, 2)$-Dyck cycle ($u = d = m$, $E(C) = \sum_{a_t \ge 2}(a_t - 2) = 0$) has $2^S/3^K = (8/9)^m < 1$: **unconditional kill on all $d > 0$** (including `3x+1`; `0/57` positive-$d$ Dyck cycles in the `404`-cycle catalog, while `7/9` negative-$d$ Dyck cycles realize $E = 0$, led by `3x-1` $\{5, 7\}$). Every positive-$d$ Dyck-balanced cycle of length $K = 2m$ must satisfy $E(C) \ge \lceil 2m(\log_2 3 - 3/2) \rceil$ (`>= 1` for $m=1..5$, `>= 2` for $m=6..11$, `>= 3` for $m=12..17$; `0` violations across `57` positive-$d$ Dyck cycles).
   - For the **Motzkin walk** $m_t \in \{+1, 0, -1\}$ ($a_t = 1$, $a_t = 2$, $a_t \ge 3$; Haar mean $+1/4$), every cycle obeys $S = 2K - (u - v) + \sum_{a_t \ge 3}(a_t - 3)$. Hence any Motzkin-balanced or Motzkin-negative cycle ($u \le v$) forces $S \ge 2K \implies 2^S \ge 4^K > 3^K$: **unconditional kill on `100%` of $d < 0$ cycles AND `100%` of nontrivial `3x+1` cycles** (since $x_t \ge 3 \implies \prod(3 + 1/x_t) \le (10/3)^K < 4^K$). Every nontrivial `3x+1` cycle satisfies the strict Motzkin drift floor $(u - v)/K > 2 - \log_2(10/3) = \mathbf{0.263034\dots} > 0.25$ (strictly above the Haar mean, rising to $2 - \log_2 3 = 0.415037\dots$ as $x_{\min} \to \infty$). Gate-0 non-vacuity is confirmed: **`35 / 404`** positive-$d$ cycles ($d \ge 7$) ARE Motzkin-balanced and **`68 / 404`** have $u \le v$ (`0` with $d < 0$, `0` violations of $S \ge 2K$).
3. **Exact `5x+1` Dyck-Excursion Phase Transition & Conditioned Narayana Invariance (`Theorem 2.1`, `[P]`+`[C]`):** Across `800,000` independent 512-bit upward excursions (`100,000` per map across `3x+1`, `3x-1`, `3x+5`, `5x+1` in compressed $s_t$ and true up/down $u_t$ modes), `5x+1` true up/down ($p = 3/4, q = 1/4$) exhibits an exact transient escape probability $P(\tau_0 = \infty \mid u_0 = +1) = 1 - q/p = \mathbf{2/3 = 66.6667\%}$ (empirical `66.4860%`) and exponentially damped return law $P(\tau_0 = 2m \mid u_0 = +1) = C_{m-1}(3/4)^{m-1}(1/4)^m$ (max error `0.001830` over $m = 1..12$), while conditioned on return $\tau_0 = 2m$, the interior Dyck path remains **exactly uniform** on $C_{m-1}$ and obeys the exact Narayana peak distribution $N(m-1, k)/C_{m-1}$ and Kreweras duality $\mathbb{E}[|\pi|] = \mathbb{E}[|K(\pi)|] = m/2$.
4. **Exact Speicher Free Cumulants, Refutation of Unsigned Kesten–McKay Law, & Girth-Controlled Free-Cumulant Departure (`Theorems 3.1 & 3.2`, `[P]`+`[R]`+`[C]`):**
   - For $a \sim \mathrm{Geom}(1/2)$ (raw moments $m_1..m_6 = 2, 6, 26, 150, 1082, 9366$), exact Speicher free cumulants via both $NC(1..6)$ Kreweras–Möbius inversion and $R$-transform series are $\kappa_1..\kappa_6 = \mathbf{2, 2, 6, 30, 210, 1834}$ (vs. classical $c_1..c_6 = 2, 2, 6, 26, 150, 1082$), with free excess kurtosis $\kappa_4/\kappa_2^2 = \mathbf{15/2}$ vs. classical $c_4/c_2^2 = \mathbf{13/2}$ (universal $+1$ shift).
   - **Refutation (`[R]`+`[P]`):** The unsigned Kesten–McKay ansatz $\kappa_{2r}(\mathbb{T}_4) = +4 C_{r-1}$ is **refuted** at $r = 2$ ($m_4(\mathbb{T}_4) = 28 \implies \kappa_4 = 28 - 2 \cdot 4^2 = \mathbf{-4}$). Via free additivity $M_{\mathbb{T}_4} = (a + a^{-1}) + (b + b^{-1})$, we prove the exact **alternating-sign law** $\kappa_{2r}(\mathbb{T}_4) = (-1)^{r-1} \cdot 4 C_{r-1}$ (`+4, -4, +8, -20, +56, -168`).
   - In the Benjamini–Schramm limit $\mathrm{Cay}(\Gamma_q, S)$, the free cumulants match $\mathbb{T}_4$ identically below the universal girth $g_\infty(q)$ and first depart **precisely at $n = g_\infty(q)$**: $\Delta\kappa_{10}(\Gamma_3) = \mathbf{+20}$ ($\kappa_{10} = +76$ vs. $+56$, $g_\infty(3) = 10$) and $\Delta\kappa_{12}(\Gamma_5) = \mathbf{+48}$ ($\kappa_{12} = -120$ vs. $-168$, $g_\infty(5) = 12$). On all `13` primes $p \in [11, 101]$, $\mathcal{G}_p(3, +1) \cong \mathcal{G}_p(3, -1) \cong \mathcal{G}_p(3, +5)$ gives `0` discrepancies across all free cumulants (Gate-0 sealed).
5. **Exact Brauer Algebra $B_n(\delta)$ Crossing Dynamics & Refutation of the Planar Ideal Hypothesis (`Theorem 3.3`, `[P]`+`[R]`+`[C]`):**
   - Verified exact defining relations (`0` errors) and BFS dimensions $\dim B_4 = 105 = 7!!$ and $\dim B_6 = 10{,}395 = 11!!$, with exact uniform mean crossing count $\mathbb{E}[\mathrm{cr}] = \frac{1}{3}\binom{n}{2}$ (`2.0000` for $B_4$, `5.0000` for $B_6$).
   - **Refutation (`[R]`+`[P]`):** $TL_n(\delta)$ is **NOT** a two-sided ideal of $B_n(\delta)$: $e_1 \in TL_n$ ($\mathrm{cr} = 0$) multiplied by $s_2 \in S_n$ yields $\mathrm{cr}(e_1 s_2) = \mathbf{1} > 0 \implies e_1 s_2 \notin TL_n$ for all $n \ge 4$. Hence Collatz-driven Brauer walks ($a_t = 1 \mapsto s_k$, $a_t \ge 2 \mapsto e_k$) never permanently collapse into $TL_n(\delta)$; instead, whenever all positions fire, they absorb into the **true bottom ideal $J_0 = \{p(D) = 0\}$** (size $((n-1)!!)^2$: `9` in $B_4$, `225` in $B_6$) and fluctuate ergodically with strictly positive crossing density.

---

## Part 1: Exact Temperley–Lieb Algebra $TL_n(\delta)$ Dynamics & Dyck/Motzkin Cycle Rigidity (`p1_dyck_temperley_lieb.c`)

### 1.1 Exact Planar Diagram Multiplication & Defining Axioms (`[C]`)

Implementing exact non-crossing chord-composition on $2n$ boundary vertices (tracking external pairings, internal closed-loop increments $\Delta\ell \ge 0$, and propagating through-strand counts $p(D)$), we verify all three Temperley–Lieb defining relation families ($e_i^2 = \delta e_i$, $e_i e_{i\pm 1} e_i = e_i$, and $e_i e_j = e_j e_i$ for $|i-j| \ge 2$) and full BFS closure dimensions:

| Algebra | Relation Errors | BFS Basis Dimension | Exact Catalan $C_n$ | Planar Errors | Minimum $p(D)$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $TL_4(\delta)$ | `0` | `14` | `14` | `0` | `0` |
| $TL_6(\delta)$ | `0` | `132` | `132` | `0` | `0` |
| $TL_8(\delta)$ | `0` | `1,430` | `1,430` | `0` | `0` |
| $TL_{10}(\delta)$ | `0` | `16,796` | `16,796` | `0` | `0` |
| $TL_{12}(\delta)$ | `0` | *(axioms verified)* | `208,012` | `0` | `0` |

### 1.2 Theorem 1.1: Modular Residue-Driven Subalgebra Collapse (`[P]`+`[C]`)

**Theorem 1.1 (`[P]`):** *Let $W_L = \prod_{t=1}^{L} e_{(x_t \bmod (n-1)) + 1}$ be the post-step-0 residue-driven word in $TL_n(\delta)$ for an odd accelerated map $T_{q, d}$ with $\gcd(d, 2q) = 1$. Since $x_t$ is odd and $q \nmid x_t$ for every $t \ge 1$, the active generator set is $G_{n, q} = \{e_{r+1} : 0 \le r < n-1,\; \gcd(r, \gcd(2q, n-1)) = 1\}$. In particular, for $q = 3$ ($3x \pm d$, $3 \nmid d$):*
1. *If $\gcd(6, n-1) = 1$ (e.g. $n = 6, 8, 12$): $G_{n, 3} = \{e_1, \dots, e_{n-1}\}$, generating full $TL_n(\delta)$ of dimension $C_n$ with $p_{\min} = 0$.*
2. *If $n - 1 = 3m$ with $m$ odd (e.g. $n = 4, 10, 16$): $e_1, e_4, \dots, e_{3m-2}$ are deleted, leaving $m$ pairwise-commuting $TL_3(\delta)$ blocks $\{e_{3j-1}, e_{3j}\}$ ($j = 1..m$) plus frozen strand $1$. The subalgebra dimension collapses from $C_{3m+1}$ to $5^m$, and $p(D) \ge m + 1$ permanently ($p = 0$ unreachable).*
3. *If $n - 1 = 2r$ with $3 \nmid r$ (e.g. $n = 5, 9$): only the $r$ even generators survive, all pairwise commuting, collapsing to a commutative Boolean algebra of dimension $2^r$ with $p_{\min} = 1$.*
4. *If $n - 1 = 6k$ (e.g. $n = 7, 13$): only the $2k$ generators $e_{6j+2}, e_{6j+6}$ survive, all pairwise commuting, collapsing to a commutative Boolean algebra of dimension $2^{2k}$ with $p_{\min} = 2k + 1 = (n+2)/3$, and after all $2k$ fire, $\ell(W_L) = L - 2k$ deterministically.*

*Proof:* For $t \ge 1$, $2^{a_{t-1}} x_t = q x_{t-1} + d$. Since $q \nmid d$, $q \nmid x_t$, and $x_t$ is odd by definition of $a_{t-1}$. Thus $r = x_t \bmod (n-1)$ cannot be divisible by any prime dividing $\gcd(2q, n-1)$. Deleting every third generator $e_{3j+1}$ disconnects the Coxeter–Temperley–Lieb chain $A_{n-1}$ into $m$ isolated edges $A_2$ (each generating $TL_3(\delta)$ of dimension $C_3 = 5$ on $3$ strands with minimum through-strand count $1$, plus strand $1$ untouched, giving $m + 1$ permanent through-strands). When $n - 1$ is even, all surviving indices $r + 1$ are even, so $|i - j| \ge 2$ for every surviving pair; they commute and satisfy $e_i^2 = \delta e_i$, forming a free commutative idempotent monoid of size $2^{|G|}$ where each distinct generator drops $p$ by $2$ on first firing and produces $\Delta\ell = 1$ on every subsequent firing. $\square$

Exact BFS verification across $n = 4..10$ (`0` discrepancies):

| $n$ | $n - 1$ | Full $C_n$ | $3x \pm d$ Subalgebra Dim ($p_{\min}$) | $5x + 1$ Subalgebra Dim ($p_{\min}$) | Structure on $3x \pm d$ |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `4` | `3` | `14` | **`5`** (`p_min = 2`) | `14` (`p_min = 0`) | $TL_3(\delta)$ on $\{e_2, e_3\}$ |
| `5` | `4` | `42` | `4` (`p_min = 1`) | `4` (`p_min = 1`) | Commutative Boolean $\langle e_2, e_4 \rangle$ |
| `6` | `5` | `132` | `132` (`p_min = 0`) | **`42`** (`p_min = 2`) | Full $TL_6$ (except `3x+5` mod-5 split); `5x+1` $\to TL_5$ |
| `7` | `6` | `429` | **`4`** (`p_min = 3`) | `8` (`p_min = 1`) | Commutative Boolean $\langle e_2, e_6 \rangle$ |
| `8` | `7` | `1,430` | `1,430` (`p_min = 0`) | `1,430` (`p_min = 0`) | Full $TL_8(\delta)$ |
| `9` | `8` | `4,862` | `16` (`p_min = 1`) | `16` (`p_min = 1`) | Commutative Boolean $2^4$ |
| `10` | `9` | `16,796` | **`125`** (`p_min = 4`) | `16,796` (`p_min = 0`) | $TL_3^{\otimes 3}$ (`134.37x` collapse) |

**Corollary 1.1a & Refutation `[R]` (`TL_4` Residue Loop-Rate Anomaly):** On `3x+1`, `3x-1`, and `3x+5`, $x_{t+1} \equiv (-1)^{a_t} d \pmod 3$. Under $a_t \sim \mathrm{Geom}(1/2)$, $P(a_t \text{ odd}) = \frac{1/2}{1 - 1/4} = 2/3$ and $P(a_t \text{ even}) = 1/3$, independent of $x_t \bmod 3$. Thus $\{e_2, e_3\}$ fire with biased iid weights $(2/3, 1/3)$ (refuting the naive uniform-on-$\{e_2, e_3\}$ prediction $1/2 = 0.5000$), yielding stationary bottom-cup probabilities $(2/3, 1/3)$ and exact loop rate $(2/3)^2 + (1/3)^2 = \mathbf{5/9 \approx 0.555556}$.

Empirical Mode (A) residue-driven walks (`500` un-reseeded 256-bit trajectories $\times L = 200$ steps, `0` overflows):

| $n$ | System | `loop/step` | `final_p` | `hit_p0%` | $\mathbb{E}[\tau_{p=0}]$ | Active Generators |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| `4` | `3x+1` / `3x-1` / `3x+5` | `0.5544` / `0.5521` / `0.5492` | `2.000` | `0.00%` | `INF` | `{2,3}` (`2/3`) |
| `4` | `5x+1` / `Haar` | `0.3252` / `0.5476` | `0.000` | `100.00%` | `4.398` / `6.150` | `{1,2,3}` (`3/3`) |
| `6` | `3x+1` / `3x-1` | `0.5301` / `0.5118` | `0.000` | `100.00%` | `17.222` / `20.072` | `{1..5}` (`5/5`) |
| `6` | **`3x+5`** (mod-5 split) | `0.5201` | **`2.436`** | **`0.00%`** | **`INF`** | `{1}` (`20%`) vs `{2..5}` (`80%`) |
| `6` | **`5x+1`** ($5 \nmid x_t$) | `0.4698` | **`2.000`** | **`0.00%`** | **`INF`** | `{2,3,4,5}` (`4/5`) |
| `7` | `3x+1` / `3x-1` / `3x+5` | **`0.99000`** (`198/200`) | `3.000` | `0.00%` | `INF` | `{2,6}` (`2/6`) |
| `7` | `5x+1` | **`0.98500`** (`197/200`) | `1.000` | `0.00%` | `INF` | `{2,4,6}` (`3/6`) |
| `10` | `3x+1` / `3x-1` / `3x+5` | `0.6558` / `0.6595` / `0.5086` | **`4.000`** | **`0.00%`** | **`INF`** | `{2,3,5,6,8,9}` (`6/9`) |
| `10` | `5x+1` / `Haar` | `0.3346` / `0.4134` | `0.008` / `0.012` | `99.60%` / `99.40%` | `42.934` / `43.028` | `{1..9}` (`9/9`) |

### 1.3 Mode (B) Valuation-Driven $TL_n(\delta)$ Walks: Exact Markov Loop Rates & Exponential Hitting-Time Law (`[P]`+`[C]`)

Under $i_t = \min(a_t, n-1)$ with geometric Haar weights $p_k = 2^{-k}$ ($1 \le k \le n-2$) and $p_{n-1} = 2^{-(n-2)}$, right-multiplication in the bottom cell $p(D) = 0$ induces an ergodic Markov chain on the $C_{n/2}$ bottom link states, while the full bottom-half-diagram hitting chain to $p = 0$ has exact state count $\binom{n}{n/2}$.

- **Exact closed form at $n = 4$ (`[P]`):** Link states $A = \{(0,1),(2,3)\}$, $B = \{(0,3),(1,2)\}$ have stationary weights $\pi(A) = 3/4, \pi(B) = 1/4$, yielding exact geometric loop rate $\gamma_{\mathrm{loop}}^{\mathrm{geom}}(4) = \frac{3}{4}\cdot\frac{3}{4} + \frac{1}{4}\cdot\frac{1}{4} = \mathbf{5/8 = 0.625}$ (vs. uniform $\mathbf{5/9}$). Solving the $3$-state $p = 2$ hitting system ($2h_1 - h_2 = 4$, $3h_3 - h_2 = 4$, $3h_2 = 4 + 2h_1 + h_3$) gives $h_1 = 24/5, h_2 = 28/5, h_3 = 16/5$, hence exact $\mathbb{E}[\tau_{p=0}^{\mathrm{geom}}(4)] = 1 + \frac{1}{2}h_1 + \frac{1}{4}h_2 + \frac{1}{4}h_3 = \mathbf{28/5 = 5.600}$ (vs. uniform $\mathbf{6.000}$).
- **Exponential Bottleneck (`[C]`):** Because killing the rightmost through-strand pair requires firing $e_{n-1}$ (probability $2^{-(n-2)}$), $\mathbb{E}[\tau_{p=0}^{\mathrm{geom}}(n)]$ grows **exponentially** by $\approx 4\times$ per $+2$ strands (`5.60 -> 24.13 -> 98.38 -> 395.46`), whereas uniform hitting time grows quadratically (`6.00 -> 14.96 -> 27.88 -> 44.74`).

| $n$ | $C_{n/2}$ / $\binom{n}{n/2}$ | Exact Geom $\gamma_{\mathrm{loop}}$ | Exact Unif $\gamma_{\mathrm{loop}}$ | Exact $\mathbb{E}[\tau_{p=0}]$ (Geom / Unif) | Empirical `3x+1` / `3x-1` / `5x+1` / `Haar` (`L=200` `loop/step`, $\mathbb{E}[\tau_{p=0}]$) |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `4` | `2` / `6` | **`0.625000`** (`5/8`) | `0.555556` (`5/9`) | **`5.6000`** (`28/5`) / `6.0000` | `0.6140, 0.6148, 0.6192, 0.6156` \| $\tau$: `5.48, 5.63, 5.87, 5.73` |
| `6` | `5` / `20` | **`0.551115`** | `0.476923` (`31/65`) | **`24.1350`** / `14.9640` | `0.5436, 0.5408, 0.5381, 0.5424` \| $\tau$: `25.09, 23.98, 24.34, 23.64` |
| `8` | `14` / `70` | **`0.533428`** | `0.445378` (`53/119`) | **`98.3794`** / `27.8778` | `0.5195, 0.5183, 0.5184, 0.5182` \| `hit_p0`: `87.2%..90.0%` |
| `10` | `42` / `252` | **`0.529053`** | `0.428571` (`3/7`) | **`395.4581`** / `44.7371` | `0.5185, 0.5187, 0.5190, 0.5156` \| `hit_p0`: `29.0%..35.6%` |
| `12` | `132` / `924` | **`0.527962`** | `0.418182` (`23/55`) | *(exponential)* | `0.5138, 0.5173, 0.5133, 0.5154` \| `hit_p0`: `2.0%..4.0%` |

**Gate-0 Verdict on Mode (B):** All five systems (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `Haar`) agree to within Monte Carlo noise (`<= 0.005`) at every $n \in \{4, 6, 8, 10, 12\}$ — valuation-driven $TL_n$ walks are 100% Gate-0 universal.

### 1.4 Exact Dyck-Balanced & Motzkin-Balanced Cycle Rigidity (`[P]`)

**Theorem 1.2 (Dyck-Balanced Excess-Drop Rigidity, `[P]`):** *Let $C = (x_0, \dots, x_{K-1})$ be a positive cycle of $T_{3, d}$ with $u = \#\{a_t = 1\} = \#\{a_t \ge 2\} = m$ ($K = 2m$) and excess $2$-adic drop $E(C) = \sum_{a_t \ge 2}(a_t - 2) \ge 0$. Then $S = 3m + E(C)$. Consequently:*
1. *Every balanced $(1, 2)$-Dyck cycle ($E(C) = 0$) satisfies $2^S / 3^K = (8/9)^m < 1$, which is **unconditionally impossible** for every $d > 0$ (including `3x+1`), and is realizable only for $d < 0$ (uniquely realized on `3x-1` by the $m = 1$ Dyck word `UD`, $\{5, 7\}$).*
2. *Every positive-$d$ Dyck-balanced cycle of length $K = 2m$ must satisfy $2^E \cdot 8^m > 9^m$, i.e.,*
$$E(C) \ge \left\lceil 2m\left(\log_2 3 - \frac{3}{2}\right) \right\rceil = \begin{cases} 1 & m \in \{1..5\}, \\ 2 & m \in \{6..11\}, \\ 3 & m \in \{12..17\}, \\ 4 & m \in \{18..23\}, \dots \end{cases}$$

*Proof:* From $\prod_{t=0}^{K-1}(3 + d/x_t) = 2^S$, $d > 0$ forces $2^S > 3^K$. Substituting $S = 3m + E(C)$ and $K = 2m$ yields $2^{E(C)} \cdot 8^m > 9^m$, verified in exact 128-bit integer arithmetic for all $m = 1..20$ (`0` errors). $\square$

**Theorem 1.3 (Motzkin-Balanced Super-Contracting Rigidity, `[P]`):** *Define the Motzkin step $m_t = +1$ ($a_t = 1$), $0$ ($a_t = 2$), $-1$ ($a_t \ge 3$), with Haar mean $\mathbb{E}[m_t] = 1/2 - 1/4 = +1/4$. Let $u = \#\{a_t = 1\}$, $z = \#\{a_t = 2\}$, $v = \#\{a_t \ge 3\}$, and $E_3(C) = \sum_{a_t \ge 3}(a_t - 3) \ge 0$. Then identically $S = 2K - (u - v) + E_3(C)$. Consequently:*
1. *Every Motzkin-balanced ($u = v$) or Motzkin-negative ($u \le v$) cycle has $S \ge 2K$, hence $2^S \ge 4^K > 3^K$, **unconditionally killing every $d < 0$ cycle**.*
2. *Every nontrivial `3x+1` cycle ($x_t \ge 3$ for all $t$) obeys $2^S = \prod(3 + 1/x_t) \le (10/3)^K < 4^K$, **unconditionally killing every Motzkin-balanced and Motzkin-negative nontrivial `3x+1` cycle** and forcing the strict Motzkin drift floor*
$$\frac{u - v}{K} > 2 - \log_2\left(\frac{10}{3}\right) + \frac{E_3(C)}{K} \ge 0.2630344\dots > \frac{1}{4} \quad (\text{and } \ge 2 - \log_2 3 = 0.4150375\dots \text{ as } x_{\min} \to \infty).$$

*Proof:* $u + z + v = K$ and $S = u + 2z + 3v + E_3(C) = 2(u + z + v) + (v - u) + E_3(C) = 2K - (u - v) + E_3(C)$. If $u \le v$, $S \ge 2K \implies 2^S \ge 4^K$, contradicting both $d < 0$ ($2^S < 3^K$) and nontrivial `3x+1` ($x_t \ge 3 \implies 2^S \le (10/3)^K < 4^K$). Rearranging $2K - (u - v) + E_3(C) < K\log_2(3 + 1/x_{\min})$ yields the drift floor. $\square$

---

## Part 2: Non-Crossing Partitions $NC(m)$, Kreweras Complements $K(\pi)$, & Dyck-Excursion Phase Transition (`p2_noncrossing_kreweras.c`)

### 2.1 Exact Bijection & Exhaustive Axiom Verification (`m = 1..7`, `[P]`+`[C]`)

Using the canonical down-run bijection $D \mapsto \pi(D) \in NC(m)$ (matching each contiguous run of `D`-steps to the labels of their paired `U`-steps, guaranteeing $|\pi(D)| = \#\text{peaks}(D)$) and Biane's permutation formula $P_{K(\pi)} = P_\pi^{-1} \circ \gamma$ ($\gamma = (1\;2\;\cdots\;m)$), we exhaustively certify all `625` Dyck paths across $m = 1..7$:

| $m$ | $C_m$ Found | Axiom Errors | Narayana Errors | Exact Narayana Row $N(m, 1..m) = \frac{1}{m}\binom{m}{k}\binom{m}{k-1}$ |
| :---: | :---: | :---: | :---: | :--- |
| `1` | `1` | `0` | `0` | `1` |
| `2` | `2` | `0` | `0` | `1, 1` |
| `3` | `5` | `0` | `0` | `1, 3, 1` |
| `4` | `14` | `0` | `0` | `1, 6, 6, 1` |
| `5` | `42` | `0` | `0` | `1, 10, 20, 10, 1` |
| `6` | `132` | `0` | `0` | `1, 15, 50, 50, 15, 1` |
| `7` | `429` | `0` | `0` | `1, 21, 105, 175, 105, 21, 1` |

Every single one of the `625` partitions satisfies: (i) bijection (0 collisions), (ii) $|\pi(D)| = \#\text{peaks}(D)$, (iii) $\pi, K(\pi),$ and interleaved $\pi \cup K(\pi)$ are non-crossing, (iv) $|\pi| + |K(\pi)| = m + 1$, and (v) $K^2(\pi) = \mathrm{rot}^{-1}(\pi)$ (clockwise shift by $1$).

### 2.2 Dyck-Excursion Phase Transition on `5x+1` (`800,000` Independent 512-bit Excursions, `[P]`+`[C]`)

**Theorem 2.1 (`[P]`):** *For an iid $\pm 1$ walk with $P(+1) = p, P(-1) = q = 1 - p$ conditioned on starting upward ($s_0 = +1$), the first return $\tau_0 = \inf\{t \ge 1 : h_t = 0\}$ satisfies $P(\tau_0 = 2m \mid s_0 = +1) = C_{m-1} p^{m-1} q^m$ ($m \ge 1$) and $P(\tau_0 = \infty \mid s_0 = +1) = \max(0, 1 - q/p)$. Moreover, conditioned on $\tau_0 = 2m$, every interior Dyck path of semilength $r = m - 1$ has equal weight $p^{m-1} q^m$, so $\pi(D_{\mathrm{int}}) \in NC(r)$ obeys the exact Narayana law $N(r, k)/C_r$ and Kreweras duality $\mathbb{E}[|\pi|] = \mathbb{E}[|K(\pi)|] = (r+1)/2$ regardless of $p$. For `5x+1` true up/down ($u_t = +1 \iff a_t \in \{1, 2\} \implies p = 3/4, q = 1/4$), $P(\tau_0 = \infty \mid u_0 = +1) = \mathbf{2/3}$ and $P(\tau_0 = 2m \mid u_0 = +1) = C_{m-1}(3/4)^{m-1}(1/4)^m$.*

Certified across `100,000` independent 256-bit-initialized (512-bit-exact, `0` overflow) upward excursions per map per mode (cutoff horizon $H = 240$ steps, where symmetric ballot non-return tail is $\binom{240}{120}2^{-240} = 5.1477\%$ and `5x+1` tail beyond $240$ steps is $< 10^{-14}$):

| Mode & Map | Returned ($\le 240$) | Non-Return (`>240`) | Theory Escape / Tail | Max $\|P_{\mathrm{emp}} - P_{\mathrm{th}}\|$ ($m=1..12$) | Interior $NC(3)$ $\mathbb{E}[\|\pi\|]$ / $\mathbb{E}[\|K(\pi)\|]$ (`th = 2.000`) | $NC(3)$ Narayana (`th: .20, .60, .20`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **(A) `3x+1`** | `94.961%` | `5.039%` | `0%` (`5.148%` tail) | `0.004120` | `2.0023` / `1.9977` | `0.2003, 0.5971, 0.2026` |
| **(A) `3x-1`** | `94.737%` | `5.263%` | `0%` (`5.148%` tail) | `0.003200` | `1.9955` / `2.0045` | `0.1950, 0.6146, 0.1905` |
| **(A) `3x+5`** | `94.875%` | `5.125%` | `0%` (`5.148%` tail) | `0.001450` | `2.0003` / `1.9997` | `0.1988, 0.6022, 0.1990` |
| **(A) `5x+1`** | `94.700%` | `5.300%` | `0%` (`5.148%` tail) | `0.000830` | `1.9977` / `2.0023` | `0.2020, 0.5983, 0.1997` |
| **(B) `3x+1`** | `94.855%` | `5.145%` | `0%` (`5.148%` tail) | `0.001410` | `2.0103` / `1.9897` | `0.1910, 0.6077, 0.2013` |
| **(B) `3x-1`** | `94.981%` | `5.019%` | `0%` (`5.148%` tail) | `0.000750` | `2.0081` / `1.9919` | `0.1931, 0.6057, 0.2012` |
| **(B) `3x+5`** | `94.834%` | `5.166%` | `0%` (`5.148%` tail) | `0.001370` | `2.0026` / `1.9974` | `0.1979, 0.6016, 0.2005` |
| **(B) `5x+1`** | **`33.514%`** | **`66.486%`** | **`66.667%` (`2/3`)** | **`0.001830`** | **`1.9793` / `2.0207`** | **`0.2098, 0.6012, 0.1890`** |

Selected `5x+1` Mode (B) exact return-time checkpoints: $m=1$: `0.25183` vs `0.25000`; $m=2$: `0.04682` vs `0.046875`; $m=3$: `0.01773` vs `0.017578`; $m=4$: `0.00820` vs `0.008240`; $m=5$: `0.00419` vs `0.004326`.

---

## Part 3: Speicher Non-Crossing Free Cumulants & Brauer Algebra $B_n(\delta)$ (`p3_free_cumulants.py`, `p3_brauer_algebra.c`)

### 3.1 Exact Classical vs. Speicher Free Cumulants of Haar $a \sim \mathrm{Geom}(1/2)$ (`[P]`+`[C]`)

Cross-verified in exact `Fraction` arithmetic by three independent engines — explicit Kreweras–Möbius inversion $\kappa_n = \sum_{\pi \in NC(n)} m_\pi \prod_{W \in K(\pi)} (-1)^{|W|-1} C_{|W|-1}$, recursive $NC(n)$ inversion, and formal power-series $R$-transform inversion $M(z) = K(z M(z))$ — with `0` discrepancies across $n = 1..6$:

| Order $n$ | Raw Moment $m_n$ ($2 \cdot \mathrm{Fubini}(n)$) | Classical Cumulant $c_n$ | Speicher Free Cumulant $\kappa_n$ | Difference $\kappa_n - c_n$ |
| :---: | :---: | :---: | :---: | :---: |
| `1` | `2` | `2` | **`2`** | `0` |
| `2` | `6` | `2` | **`2`** | `0` |
| `3` | `26` | `6` | **`6`** | `0` |
| `4` | `150` | `26` | **`30`** | `+4` |
| `5` | `1,082` | `150` | **`210`** | `+60` |
| `6` | `9,366` | `1,082` | **`1,834`** | `+752` |

- **Classical excess kurtosis:** $c_4 / c_2^2 = 26 / 4 = \mathbf{13/2 = 6.500000}$.
- **Speicher free excess kurtosis:** $\kappa_4 / \kappa_2^2 = 30 / 4 = \mathbf{15/2 = 7.500000}$ (exact universal identity $\kappa_4 = c_4 + c_2^2$, reflecting the single crossing pair partition $\{\{1,3\},\{2,4\}\} \in P(4) \setminus NC(4)$). Note also the classical shift identity $c_{n+1} = m_n$ for all $n \ge 1$ on $\mathrm{Geom}(1/2)$.

### 3.2 Exact Kesten–McKay Refutation & Girth-Controlled Schreier Free-Cumulant Departure (`[P]`+`[R]`+`[C]`)

**Theorem 3.1 & Refutation `[R]` (Alternating Kesten–McKay Free Cumulants, `[P]`):** *The unsigned ansatz $\kappa_{2r}(\mathbb{T}_4) = +4 C_{r-1}$ is **false** for all even $r$. The exact Speicher free cumulants of the $4$-regular tree adjacency operator $M_{\mathbb{T}_4}$ are:*
$$\kappa_{2r-1}(\mathbb{T}_4) = 0, \qquad \kappa_{2r}(\mathbb{T}_4) = (-1)^{r-1} \cdot 4 C_{r-1} \quad (r \ge 1).$$

*Proof:* On $\mathbb{F}_2 = \langle a, b \rangle$, $M_{\mathbb{T}_4} = U + V$ where $U = a + a^{-1}$ and $V = b + b^{-1}$ are freely independent arcsine variables on $[-2, 2]$. The Cauchy transform $G_U(z) = (z^2 - 4)^{-1/2}$ inverts to $G_U^{-1}(w) = \sqrt{4 + w^{-2}}$, giving $R_U(w) = (\sqrt{1 + 4w^2} - 1)/w = \sum_{r \ge 1} \binom{1/2}{r} 4^r w^{2r-1} = \sum_{r \ge 1} (-1)^{r-1} 2 C_{r-1} w^{2r-1}$. By free additivity, $R_{M}(w) = 2 R_U(w)$, yielding $\kappa_{2r}(\mathbb{T}_4) = (-1)^{r-1} 4 C_{r-1}$. $\square$

**Theorem 3.2 (Girth-Controlled Free-Cumulant Departure of $\mathrm{Cay}(\Gamma_q, S)$, `[P]`+`[C]`):** *Because $\mathrm{Cay}(\Gamma_q, S)$ is a $4$-regular bipartite graph of girth $g_\infty(3) = 10$ and $g_\infty(5) = 12$, its free cumulants agree identically with $\mathbb{T}_4$ for all $n < g_\infty(q)$ and first depart at $n = g_\infty(q)$ by the exact count of primitive girth-length cycles through the identity:*

| Order $n$ | $m_n(\mathbb{T}_4)$ | $\kappa_n(\mathbb{T}_4)$ | $\mathrm{Cay}(\Gamma_3)$ $\kappa_n$ ($\Delta\kappa_n$) | $\mathrm{Cay}(\Gamma_5)$ $\kappa_n$ ($\Delta\kappa_n$) |
| :---: | :---: | :---: | :---: | :---: |
| `2` | `4` | `+4` | `+4` (`+0`) | `+4` (`+0`) |
| `4` | `28` | **`-4`** | `-4` (`+0`) | `-4` (`+0`) |
| `6` | `232` | `+8` | `+8` (`+0`) | `+8` (`+0`) |
| `8` | `2,092` | **`-20`** | `-20` (`+0`) | `-20` (`+0`) |
| `10` | `19,864` | `+56` | **`+76` (`+20`, girth `10`!)** | `+56` (`+0`) |
| `12` | `195,352` | **`-168`** | `-288` (`-120`) | **`-120` (`+48`, girth `12`!)** |

**Finite-Prime Schreier Graphs $\mathcal{G}_p(q, d)$ (`13` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 61, 101\}$, `[C]`):**
- **Gate-0 Exact Isomorphism:** $\mathcal{G}_p(3, +1) \cong \mathcal{G}_p(3, -1) \cong \mathcal{G}_p(3, +5)$ has `0` moment/cumulant discrepancies across all `13/13` primes.
- **Exact $p = 101$ checkpoints:** Both $q = 3$ and $q = 5$ satisfy exact rational $\kappa_1 = 4/101$, $\kappa_2 = 42000/10201 = 4 + \frac{12}{101} - \frac{16}{101^2}$ (`4.117243`), $\kappa_4 = -3.786797$, $\kappa_6 = 11.407431$, first splitting at $\kappa_8$ (`-9.583448` vs `-9.803034`), $\kappa_{10}$ (`160.1833` vs `139.3248`), $\kappa_{12}$ (`-120.0553` vs `+153.4213`).
- **Arithmetic Accident at $p = 11$:** $\mathcal{G}_{11}(3, 1)$ and $\mathcal{G}_{11}(5, 1)$ have **100% identical** free cumulants to all orders (`k_2 = 4.9587, k_4 = -7.1077, ..., k_12 = -5465.3566`) because $(3/2)(5/2) = 15/4 \equiv 1 \pmod{11}$, making $B_5$ conjugate to $B_3^{-1}$ on $\mathbb{F}_{11}$.

### 3.3 Exact Brauer Algebra $B_n(\delta)$ Non-Planar Crossing Dynamics & Refutation (`[P]`+`[R]`+`[C]`)

Verified all Brauer defining relations (`0` errors for $n = 4, 6$) and full BFS closure:
- **$B_4(\delta)$:** `dim = 105 = 7!!`, planar $TL_4 = 14$, bottom ideal $J_0(p=0) = 9$ (`4` planar, `5` non-planar), exact uniform $\mathbb{E}[\mathrm{cr}] = \frac{1}{3}\binom{4}{2} = \mathbf{2.0000}$.
- **$B_6(\delta)$:** `dim = 10,395 = 11!!`, planar $TL_6 = 132$, bottom ideal $J_0(p=0) = 225$ (`25` planar, `200` non-planar), exact uniform $\mathbb{E}[\mathrm{cr}] = \frac{1}{3}\binom{6}{2} = \mathbf{5.0000}$.

**Refutation `[R]` (`Theorem 3.3`, `[P]`):** *$TL_n(\delta)$ is a subalgebra, **NOT** a two-sided ideal, of $B_n(\delta)$ for every $n \ge 4$: explicitly, $e_1 \in TL_n$ has $\mathrm{cr}(e_1) = 0$ while $e_1 s_2 \in B_n$ has bottom cup $(0, 2)$ crossing through-strand $(2, 1)$ in cyclic order, giving $\mathrm{cr}(e_1 s_2) = 1 > 0$. Consequently, walks mixing crossings $s_k$ and contractions $e_k$ NEVER permanently collapse into $TL_n(\delta)$; instead, they absorb into the true bottom ideal $J_0 = \{p(D) = 0\} \triangleleft B_n(\delta)$ and equilibrate across planar and non-planar diagrams.*

Exact Haar $J_0$ bottom-pairing Markov solution vs. empirical Collatz crossing/contraction walks ($a_t = 1 \mapsto s_k$, $a_t \ge 2 \mapsto e_k$, $k = (x_t \bmod (n-1)) + 1$, `500` $\times L = 200$, stationary window $t \ge 100$):

| Algebra | System | `loop/step` | `hit_J0%` | $\mathbb{E}[\tau_{J_0}]$ | Stationary `avg_cr` | Stationary `planar%` | `final_p` |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $B_4$ | `3x+1` / `3x-1` / `3x+5` | `0.1645` / `0.1656` / `0.1649` | **`0.00%`** | `INF` | `0.380` / `0.406` / `0.396` | `65.5%` / `63.5%` / `64.3%` | **`2.000`** ($B_3$ collapse) |
| $B_4$ | `5x+1` | `0.1125` | `100.00%` | `20.994` | `0.5380` | `53.41%` | `0.000` |
| $B_4$ | `Haar` (exact $J_0$ bot: `loop=5/22=.2273`, `bot_pl=9/11=81.8%`) | `0.2209` | `100.00%` | `13.668` | `0.3488` | `68.11%` | `0.000` |
| $B_6$ | `3x+1` / `3x-1` | `0.2116` / `0.1960` | `100.00%` | `21.220` / `29.480` | `0.5716` / `0.5083` | `53.59%` / `56.95%` | `0.000` |
| $B_6$ | `3x+5` (mod-5 split) | `0.2298` | **`0.00%`** | `INF` | `0.6652` | `53.46%` | **`2.440`** |
| $B_6$ | `5x+1` ($5 \nmid x_t$) | `0.1115` | **`0.00%`** | `INF` | `0.8189` | `40.32%` | **`2.000`** ($B_5$ collapse) |
| $B_6$ | `Haar` (exact $J_0$ bot: `loop=.1814`, `bot_pl=64.1%`) | `0.1717` | `99.80%` | `36.265` | `0.8431` | `41.47%` | `0.004` |

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3`-Cycle (`5x+1`) Dyck / NC / Kreweras / Temperley–Lieb Atlas (`p4_404_cycles_dyck_tl.c`)

Exact discovery recovers **`404` primitive nontrivial `3x+d` cycles** ($|d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$; **`5,943` elements**, $\max K = 89$, $\max x = 2{,}277{,}097$) plus **`3` primitive nontrivial `5x+1` cycles** (`8` elements, $\max K = 3$, $\max x = 83$).

### 4.1 Complete Dyck-Balanced & Motzkin-Balanced Cycle Census (`[C]`)

| Metric | `3x+d` (`404` cycles, `5,943` nodes) | `5x+1` (`3` cycles, `8` nodes) | Theoretical Verification |
| :--- | :---: | :---: | :--- |
| **Dyck-balanced ($u = d = m$)** | **`66 / 404`** (`57` $d>0$, `9` $d<0$) | `1 / 3` (`{1, 3}`, $K=2, S=5$) | All `66+1` have $\mu_{\mathrm{Dyck}} \ge 1$ |
| **Balanced $(1,2)$-Dyck ($E = 0$)** | **`7 / 66`** (`0` $d>0$, `7` $d<0$) | `0 / 1` | **Theorem 1.2 (`d > 0` kill): `0` violations** |
| **Dyck $E \ge \lceil 2m(\log_2 3 - 3/2)\rceil$ ($d>0$)** | **`57 / 57` pass (`0` violations)** | `1 / 1` pass | Tight $E=1$ hit on `3x+7, +47, +59, +233, +295` |
| **Self-Kreweras count-dual ($\|\pi\| = \|K(\pi)\|$)** | **`19 / 66`** (`18` iso-self-dual, `1` count-only) | `1 / 1` (`{{1}}`) | Unique count-only non-iso: `3x+17` ($x_{\min}=23, m=9$) |
| **Motzkin-balanced ($u = v$)** | **`35 / 404`** (`35` $d\ge 7$, **`0` $d<0$**) | `1 / 3` (`{1, 3}`) | **Theorem 1.3 (`d<0` & `3x+1` kill): `0` violations** |
| **Motzkin-nonpositive ($u \le v$)** | **`68 / 404`** (`68` $d>0$, **`0` $d<0$**) | `2 / 3` | **`0` violations of $S \ge 2K$** |
| **$TL_4$ residue-word (`e_1` hits / `p=0`)** | **`0 / 404`** / **`0 / 404`** (`avg p = 2.000`) | `3 / 3` / `1 / 3` (`avg p = 1.333`) | **100% $3 \nmid x_t$ collapse on `404/404` `3x+d`** |
| **$TL_6$ residue-word (`e_1` hits / `p=0`)** | `266 / 404` / `136 / 404` (`avg p = 1.470`) | **`0 / 3`** / **`0 / 3`** (`avg p = 3.333`) | **100% $5 \nmid x_t$ collapse on `3/3` `5x+1`** |
| **$TL_4$ valuation-word (`p=0` / avg loops)** | `317 / 404` (`78.5%`) / `7.550` | `3 / 3` (`100%`) / `0.667` | High bottom-cell absorption |
| **$TL_6$ valuation-word (`p=0` / avg loops)** | `100 / 404` (`24.8%`) / `6.738` | `0 / 3` / `0.667` | Exponential hitting-time bottleneck |

**Notable Extremal & Structural Cycles in the `66`-Cycle Dyck Atlas:**
- **All `7` $(1, 2)$-Dyck cycles ($E = 0$, exclusively $d < 0$):** `3x-1` ($x_{\min}=5, m=1, \pi=\{\{1\}\}$), `3x-17` ($x_{\min}=73, m=2, \pi=\{\{1,2\}\}$), three on `3x-217` ($x_{\min}=809, 881, 977$, $m=3$, realizing $\{\{1,2,3\}\}$, $\{\{1,3\},\{2\}\}$, $\{\{1,2\},\{3\}\}$ — the latter two strictly Kreweras iso-self-dual!), `3x-85` ($x_{\min}=293, m=4$), and `3x-145` ($x_{\min}=617, m=4$).
- **Largest Dyck-balanced cycle:** `3x+211` ($x_{\min}=37, K=46, m=23, S=88, E=19, \mu_{\mathrm{Dyck}}=2, |\pi|=14, |K(\pi)|=10, h_{\max}=7, \mathcal{A}=147$).
- **Tallest & highest-area Dyck cycle:** `3x+163` ($x_{\min}=17, K=36, m=18, S=72, E=18, \mu_{\mathrm{Dyck}}=1, h_{\max}=10, \mathcal{A}=176$).
- **Highest Raney rotation multiplicity:** `3x+265` ($x_{\min}=47, K=14, m=7, \mu_{\mathrm{Dyck}}=4$).
- **Deepest Kreweras iso-self-dual cycle:** `3x+289` ($x_{\min}=1, K=14, m=7, S=33, |\pi|=|K(\pi)|=4, K(\pi) \sim \pi$); **unique count-self-dual non-isomorphic cycle:** `3x+17` ($x_{\min}=23, K=18, m=9, |\pi|=|K(\pi)|=5$, $K(\pi) \not\sim \pi$).

---

## Honest Epistemic Barrier (`[H]`, Elimination Filter Test 332)

**Test 332 Verdict (The Planar-Algebraic, Free-Cumulant, & Balance-Slice Barrier, `[P]`+`[C]`+`[H]`):**

Continent 305 yields crisp unconditional algebraic theorems (`Theorems 1.1–1.3, 2.1, 3.1–3.3`) and three exact refutations (`[R]`), yet **none** of the diagram-algebraic, non-crossing, or free-probability invariants can prove `3x+1` global cycle absence or convergence:

1. **Mod-$p$ & Diagram-Algebra Gate-0 Sealing:** Every valuation-driven $TL_n(\delta)$ walk invariant (loop rate, hitting time $\mathbb{E}[\tau_{p=0}]$), every compressed Dyck/Narayana/Kreweras excursion statistic, and every finite-$p$ Schreier free cumulant $\kappa_n(\mathcal{G}_p(3, d))$ ($p \ge 7$) is **identically shared** across `3x+1`, `3x-1` (which has cycles $\{5, 7\}, \{17, \dots\}$), and `3x+5` (which has cycles $\{19, 31, 49\}, \dots$). Even the striking modular subalgebra collapses in $TL_4, TL_7, TL_{10}$ and $B_4$ depend solely on $\gcd(2q, n-1)$ and are shared 100% identically by `3x+1` and `3x-1`.
2. **Zero-Density Balance-Slice Obstruction:** While Theorem 1.2 unconditionally kills $(1, 2)$-Dyck cycles on `3x+1` and Theorem 1.3 unconditionally kills all Motzkin-balanced / Motzkin-negative nontrivial `3x+1` cycles (enforcing $(u - v)/K > 0.263034 > 0.25$), these inequalities depend **only** on the global log-product relation $2^S = \prod(3 + 1/x_t) \le (10/3)^K$ — they are blind to the vast positive-Motzkin-drift bulk where $(u - v)/K \in (0.4150, 1]$, which contains all hypothetical high-$x_{\min}$ cycles of `3x+1` (where $S/K \approx \log_2 3 \approx 1.5850$ naturally satisfies $u/K \approx 0.585$, $z/K \approx 0.25$, $v/K \approx 0.165 \implies (u-v)/K \approx 0.42 > 0.4150$!).
3. **Asymptotic Tree/Haar Blindness:** Both the Speicher free cumulants of $\mathrm{Cay}(\Gamma_3, S)$ (which detect only local group relations starting at girth $10$, identically for all $d$ with $3 \nmid d$) and Brauer $J_0$ crossing equilibration see only local Haar valuation statistics and finite-modulus congruences, remaining strictly blind to the global Archimedean–$2$-adic Diophantine coupling $2^S - 3^K = \sum_{j} 3^{K-1-j} 2^{S_j} / x_0$ that separates `3x+1` from `3x-1` and `3x+5`.

**Continent 305 (`Test 332`) is cleanly sealed.**


---

## PART II — Continent 306 (Elimination Filter Test 333)

# Wave 160A-B — Continent 306 (Elimination Filter Test 333)
## Combinatorial Game Theory & Conway's Characteristic-2 Nimber Field $\mathbb{N}_{\mathrm{nim}} = (\mathbb{N}, \oplus, \otimes)$: Nim-Field & Hybrid Nim-Collatz Dynamics, Impartial Collatz-Descent Sprague–Grundy Nimbers $\mathcal{G}(n)$, Wythoff Beatty Partition Coupling, & Cycle Nim-Sum P-Positions

> **Domain Status:** 100% Virgin Domain (`0` prior entries for `nimber`, `sprague-grundy`, or `conway nim` across Continents 1–305).  
> **Epistemic Tagging:** `[P]` rigorously proved theorem; `[C]` exact zero-error computational certification; `[R]` explicit refutation / counterexample; `[H]` honest epistemic barrier.  
> **Reproducibility:** Four standalone C11 programs (`p1_nimber_field_collatz.c`, `p2_sprague_grundy_games.c`, `p3_nim_invariants_collatz.c`, `p4_404_cycles_nimbers.c`) orchestrated by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, each run under `ulimit -v 240000` and `timeout 12s`). Total replay wall-clock runtime: **`2.06 s`** (`exit 0`, `0` warnings).

---

## Executive Summary & Headline Theorems

1. **Theorem 1.1 (`[P]`+`[C]`, Pure Nim-Field Collatz Factorization, Bijection Criterion, & Isospectrality):** Under Conway's characteristic-2 Nimber field $(\mathbb{N}, \oplus, \otimes)$, multiplication by $c \in \mathbb{F}_4$ acts independently on base-$4$ digits: $c \otimes \sum_j x_j 4^j = \sum_j (c \otimes x_j) 4^j$. Consequently, the Pure Nim-Field Collatz map $T_{\mathrm{nim}}^{(3, d)}(x) = (3 \otimes x) \oplus d$ ($x$ odd), $2^{-1} \otimes x = 3 \otimes x$ ($x$ even) is a **bijection** on $\mathbb{F}_{2^{2^k}}$ ($2^{2^k} > d$) **if and only if $d \equiv 0 \text{ or } 1 \pmod 4$**. For every $d \equiv 1 \pmod 4$ (including both $(3, 1)$ and $(3, 5)$), $T_{\mathrm{nim}}^{(3, d)}$ is **isomorphic** on $\mathbb{F}_{2^{2^k}}$ ($m = 2^{k-1}$) to a direct product of $y \mapsto 3 \otimes y$ on upper base-$4$ digits and the bijection $\phi = (0)(3)(1\,2)$ on $\mathbb{F}_4$, yielding the exact cycle spectrum: `2` fixed points, `1` 2-cycle, $2(4^{m-1}-1)/3$ 3-cycles, and $(4^{m-1}-1)/3$ 6-cycles (`maxL = 6`, `maxTail = 0`). By contrast, non-$\mathbb{F}_4$ slopes $q \in \{5, 7\} \subset \mathbb{F}_{16} \setminus \mathbb{F}_4$ break bijectivity into **skew-products over $\mathbb{F}_{16}$** with `25%` leaves, constant periodic fractions (`50.00%` for $q=5$, `31.25%` for $q=7$), constant max tails (`4` and `8`), and exact monodromy-lifted cycle spectrum up to `maxL = 15`.
2. **Theorem 1.2 (`[P]`+`[C]`+`[R]`, Unconditional Global Boundedness & Complete Classification of Hybrid Nim-Collatz):** Define $T_{\mathrm{hyb}}^{(q, d)}(x) = (q \otimes x) \oplus d$ ($x$ odd), $x / 2$ ($x$ even). For **every** $(q, d) \in \mathbb{N}^2$, if $q < F_k = 2^{2^k}$ and $d < F_k^M$, then $[0, F_k^M - 1]$ is **strictly forward-invariant**, proving **unconditional global boundedness and eventual periodicity (`0` divergent orbits)** for ALL $(q, d)$ (including $q = 5, 7$, contrasting starkly with classical $5x+1$). **Refutation `[R]`:** $T_{\mathrm{hyb}}^{(3, 1)}$ does **not** converge globally to `{1, 2}`: only `20` numbers (`0.002%`, powers of `2`) in `[1..1,000,000]` reach `{1, 2}`, while `99.888%` fall into infinitely many pure-odd 3-cycles $\{4u+3, 4(3\otimes u)+3, 4(2\otimes u)+3\}$ and `0.102%` enter infinitely many mixed 2-cycles $\{x, 2x\}$ — completely classified in closed form (`256` mixed 2-cycles $< 4^{10}$, `0` errors) via the exact even-bit invariant right-shift $l_j' = l_j$, $h_j' = h_{j+1} \oplus l_{j+1}$. Conversely, **$T_{\mathrm{hyb}}^{(3, 3)}$ converges unconditionally to `0` for ALL $x \in \mathbb{N}$** (`100.000%` of `[1..1,000,000]`), proved in 4 lines by strict contraction in $\le 4$ steps!
3. **Theorem 2.1 (`[P]`+`[C]`, Game C Mod-3 Partition & Zero `P -> P` Obstruction):** Adding the single Syracuse drop move $T(n)$ (for $n \equiv 1 \pmod 4$) to classical 2-power subtraction ($\Gamma_{\mathrm{Pow2}}$, classically periodic `(n-1) mod 3`) destroys periodicity at `n = 25` (`GC(25) = 3`) and perturbs `6.546%` of states (`n <= 200,000`), lifting the nimber range to `{0..4}` with exact fixed-point densities `7/24, 13/42, 1/3, 1/24, 1/42`. Yet the mod-3 partition remains **unconditionally rigid (`0` errors on `[1..600,000]`)**: $n \equiv 0 \pmod 3 \Rightarrow \mathcal{G}_C(n) = 2$; $n \equiv 1 \pmod 3 \Rightarrow \mathcal{G}_C(n) \notin \{1, 2\}$ (and $= 0$ if $n \not\equiv 1 \pmod{12}$); $n \equiv 2 \pmod 3 \Rightarrow \mathcal{G}_C(n) \notin \{0, 2\}$ (and $= 1$ if $n \not\equiv 5 \pmod{12}$). **Corollary `[P]`:** **ZERO** odd $x > 1$ have $\mathcal{G}_C(x) = \mathcal{G}_C(T_{3x+1}(x)) = 0$ (`1 / 25,006` observed, solely fixed point `1 -> 1`), and **ZERO** odd $x \ge 1$ have $\mathcal{G}_C(x) = \mathcal{G}_C(T_{5x+1}(x)) = 0$ (`0 / 25,006`).
4. **Theorem 2.2 (`[P]`+`[C]`, Exact Weyl–Fourier Wythoff Correlation Formula):** Along $x_{t+1} = (mx_t + d)/2^{a_t}$, the residue $r$ cancels identically ($mr - 2^a s = -d$), yielding a closed-form Weyl–Fourier correlation series matching all four maps to `< 0.0001` (`3x+1`: obs `+0.00510` vs th `+0.00502`; `3x-1`: `+0.01800` vs `+0.01792`; `3x+5`: `+0.01822` vs `+0.01825`; `5x+1`: `-0.00186` vs `-0.00186`), 100% unmasking the `+12.89σ` Wythoff lag-1 signal on `3x-1` and `3x+5`.
5. **Theorem 3.1 (`[P]`+`[C]`+`[R]`, Exact 2-Adic Nim-Sum Haar Independence, Mod-4 Automaton Dichotomy, & Carry-Free Nim-Ratio Cubes):** For every odd $m, d$ and every fixed $a_t = a \ge 1$, $v_2(x_t \oplus x_{t+1}) = v_2(x_{t+1} - x_t) = v_2((m - 2^a)x_t + d) - a$ follows the **exact conditional Haar law** $P(v_2 = k \mid a_t = a) = 2^{-k}$ (`0` errors on `2,000,000` steps; $\chi^2_8 \le 0.0049$). Pure constant mod-4 ($v_2 \ge 2$, $K \ge 2$) is unconditionally killed on `3x+1, 3x-1, 3x+5` (and bounded by $x_{\max} < d$ for all $3x+d$, $d > 0$), **refuted `[R]`** as a universal $mx+1$ kill because it **survives on `5x+1`** at $3 \bmod 4$ ($a_t \in [2, \infty)$ straddles $\log_2 5 = 2.3219$). Pure alternating mod-4 ($v_2 = 1$) survives on all four maps ($\mu_{\min}^* = 1.500$). In $\mathbb{F}_{65536}^\times$, Nim-ratios $x_{t+1} \otimes x_t^{-1}$ are globally Poisson-uniform ($|z| \le 1.82$) **except** for carry-free Boolean-cube spikes (`12`-fold at $r=12$ on `3x-1`, `9`-fold at $r=7$ on `5x+1`) where ordinary $(mx+d)/2^a$ equals Conway Nim-multiplication nibble-by-nibble!
6. **Atlas 4 (`[P]`+`[C]`, Complete `404 + 3` Cycle Census):** Exact catalog recovered (`404` `3x+d` cycles, `5,943` nodes, `max K = 89`, `max x = 2,277,097`, plus `3` `5x+1` cycles). Nim-Sum P-positions ($\bigoplus x_t = 0$) are **unconditionally impossible for all odd $K$ and $K = 2$** (`[P]`, `0` errors), and occur **`0 / 404`** on `3x+d` (`0 / 241` even-$K \ge 4$, consistent with Haar expectation `0.5476`) and `0 / 3` on `5x+1`, while Valuation-Nim P-positions ($\bigoplus a_t = 0$) occur **`37 / 404`** (`29` even-$K$, `8` odd-$K$). All `13` pure constant-$v_2 \ge 2$ real cycles satisfy $x_{\max} < d$; `11 + 1` cycles are pure alternating ($v_2 = 1$); `5, 6, 11` `3x+d` cycles are pure Game-A/B/C P-position cycles (with `2` triple-P `[ABC]` cycles: `3x+11 {1,7}` and `3x+55 {7,19}`); and `12 + 2` cycles are pure Lower-Wythoff ($A$) vs `2 + 0` pure Upper-Wythoff ($B$).

---

## Part 1: Conway's Characteristic-2 Nimber Field & Nim-Collatz Dynamics (`p1_nimber_field_collatz.c`)

### 1.1 Exact Fast Nim-Multiplication Engine & Field Axioms (`[C]`)

Using Conway's ONAG Fermat-2 splitting $F_k = 2^{2^k}$ ($F_k \otimes a = F_k \cdot a$ for $a < F_k$, $F_k \otimes F_k = F_k \oplus F_k/2$) with Karatsuba-3 reduction on $\mathbb{F}_{256} \to \mathbb{F}_{65536} \to \mathbb{F}_{2^{32}}$:
- **Direct ONAG `mex` cross-certification on $\mathbb{F}_{16}$ (`256` pairs):** **`0` errors**.
- **Fermat-power squares verified:** $2 \otimes 2 = 3$, $2 \otimes 3 = 1$, $4 \otimes 4 = 6$, $16 \otimes 16 = 24$, $256 \otimes 256 = 384$.

| Field | Scope | Closure / Commutativity Errors | Associativity Errors | Distributivity Errors | Unique Inverse Errors |
|---|---|---:|---:|---:|---:|
| $\mathbb{F}_4$ | Exhaustive (`64` triples) | `0` | `0` | `0` | `0` |
| $\mathbb{F}_{16}$ | Exhaustive (`4,096` triples) | `0` | `0` | `0` | `0` |
| $\mathbb{F}_{256}$ | Exhaustive (`16,777,216` triples) | `0` | `0` | `0` | `0` |
| $\mathbb{F}_{65536}$ | `100,000` random triples + all `65,535` inverses | `0` | `0` | `0` | `0` |
| $\mathbb{F}_{2^{32}}$ | `100,000` random triples | `0` | `0` | `0` | — |

### 1.2 Pure Nim-Field Collatz $T_{\mathrm{nim}}^{(q, d)}$: Exact Decomposition Theorem (`[P]`+`[C]`)

Define on $\mathbb{F}_{2^{2^k}}$ ($q, d < 2^{2^k}$):
$$T_{\mathrm{nim}}^{(q, d)}(x) := \begin{cases} (q \otimes x) \oplus d & \text{if } x \text{ odd}, \\ 2^{-1} \otimes x = 3 \otimes x & \text{if } x \text{ even}. \end{cases}$$

**Lemma 1.1 (Block-Locality of Subfield Multiplication `[P]`):** For any $k \ge 0$, any $c \in \mathbb{F}_{F_k}$ ($F_k = 2^{2^k}$), and any $x = \sum_{j \ge 0} x_j F_k^j$ ($0 \le x_j < F_k$),
$$c \otimes x = \sum_{j \ge 0} (c \otimes x_j) F_k^j.$$
*Proof.* By induction on the Fermat tower $r \ge 1$ for $x < F_{k+r} = F_k^{2^r}$. Split $x = x_{\mathrm{hi}} F_{k+r-1} \oplus x_{\mathrm{lo}}$ with $c_{\mathrm{hi}} = 0, c_{\mathrm{lo}} = c$. Conway's splitting gives $p_{11} = 0$, $p_{\mathrm{sum}} \oplus p_{00} = c \otimes x_{\mathrm{hi}}$, and $p_{00} \oplus (H \otimes 0) = c \otimes x_{\mathrm{lo}}$, so $c \otimes x = (c \otimes x_{\mathrm{hi}}) F_{k+r-1} \oplus (c \otimes x_{\mathrm{lo}})$. Repeating down to base $F_k$ yields digit-wise independence. $\square$

**Theorem 1.1 (Pure Nim-Collatz Factorization, Bijection Criterion, & Isospectrality `[P]`):**
1. **Bijection Criterion ($q = 3$):** For any $k \ge 1$ and $d < 2^{2^k}$, $T_{\mathrm{nim}}^{(3, d)}$ is a bijection on $\mathbb{F}_{2^{2^k}}$ **if and only if** $d \equiv 0 \text{ or } 1 \pmod 4$.
   *Proof.* By Lemma 1.1 with $F_1 = 4$, $(3 \otimes x) \bmod 4 = 3 \otimes (x \bmod 4)$. For even $x$ ($x \bmod 4 \in \{0, 2\}$), $3 \otimes x \bmod 4 \in \{0, 1\}$. For odd $x$ ($x \bmod 4 \in \{1, 3\}$), $3 \otimes x \bmod 4 \in \{3, 2\}$, so $((3 \otimes x) \oplus d) \bmod 4 \in \{2 \oplus (d \bmod 4), 3 \oplus (d \bmod 4)\}$. Since $3 \otimes$ is bijective on $\mathbb{F}_{2^{2^k}}$, the images of even and odd inputs are disjoint iff $\{2 \oplus (d \bmod 4), 3 \oplus (d \bmod 4)\} = \{2, 3\}$, i.e., bit `1` of $d$ is `0`, i.e., $d \equiv 0, 1 \pmod 4$. (Verified on `d = 0..15` in $\mathbb{F}_{256}$: `16/16` exact matches.) $\square$
2. **Exact Cycle Spectrum & Isospectrality ($q = 3, d \equiv 1 \pmod 4$):** Write $x = 4y + r$ ($r \in \{0, 1, 2, 3\}$) and $d = 4u + 1$. Then:
   $$T_{\mathrm{nim}}^{(3, d)}(4y + r) = 4 \cdot \big((3 \otimes y) \oplus (r \bmod 2) u\big) + \phi(r),$$
   where $\phi(0) = 0$, $\phi(3) = 3$, $\phi(1) = 2$, $\phi(2) = 1$ (two fixed points and one 2-cycle).
   - On $r = 0$: $y \mapsto 3 \otimes y$ (`1` fixed point + $(4^{m-1}-1)/3$ 3-cycles, where $m = 2^{k-1}$).
   - On $r = 3$: $y \mapsto (3 \otimes y) \oplus u$, conjugate to $y \mapsto 3 \otimes y$ via $y \mapsto y \oplus (3 \otimes u)$ since $(3 \oplus 1) \otimes (3 \otimes u) = 2 \otimes 3 \otimes u = u$.
   - On the 2-cycle $r = 1 \leftrightarrow 2$: the 2-step fiber map on $r = 1$ is $y \mapsto 3 \otimes ((3 \otimes y) \oplus u) = (2 \otimes y) \oplus (3 \otimes u)$, conjugate to $y \mapsto 2 \otimes y$ (order `3`) via $y \mapsto y \oplus u$ since $(2 \oplus 1) \otimes u = 3 \otimes u$.
   Hence **every $T_{\mathrm{nim}}^{(3, d)}$ with $d \equiv 1 \pmod 4$ is graph-isomorphic to $T_{\mathrm{nim}}^{(3, 1)}$ on $\mathbb{F}_{2^{2^k}}$**, with cycle counts: `1:2`, `2:1`, `3: 2(4^{m-1}-1)/3`, `6: (4^{m-1}-1)/3`. $\square$
3. **Non-$\mathbb{F}_4$ Slopes ($q \in \{5, 7\} \subset \mathbb{F}_{16} \setminus \mathbb{F}_4$):** By Lemma 1.1 with $F_2 = 16$, $T_{\mathrm{nim}}^{(q, 1)}$ acts as a **skew-product** over its 16-element base map on nibble $0$ ($x \bmod 16$), multiplying every higher nibble $y_j \in \mathbb{F}_{16}$ by $3$ (when nibble $0$ is even) or $q$ (when nibble $0$ is odd). Because both $3, q \in \mathbb{F}_{16}^\times$ are invertible, tail length and periodicity depend **exclusively on $x \bmod 16$**, and each base cycle of length $L_0$ lifts by its monodromy order $\operatorname{ord}(\prod m_t) \mid 15$!

| Field | $(q, d)$ | Bijective? | Cycles | Periodic Nodes (%) | `maxL` | `maxTail` | Leaves | Exact Cycle-Length Spectrum (`L:count`) |
|---|---|---|---:|---:|---:|---:|---:|---|
| $\mathbb{F}_4$ | `(3, 1)` | **YES** | `3` | `4` (`100.00%`) | `2` | `0` | `0` | `1:2 2:1` |
| $\mathbb{F}_{16}$ | `(3, 1)` | **YES** | `6` | `16` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:2 6:1` |
| $\mathbb{F}_{256}$ | `(3, 1)` | **YES** | `66` | `256` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:42 6:21` |
| $\mathbb{F}_{65536}$ | `(3, 1)` | **YES** | `16,386` | `65,536` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:10922 6:5461` |
| $\mathbb{F}_{16}$ | `(3, 5)` | **YES** | `6` | `16` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:2 6:1` *(isospectral)* |
| $\mathbb{F}_{256}$ | `(3, 5)` | **YES** | `66` | `256` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:42 6:21` *(isospectral)* |
| $\mathbb{F}_{65536}$ | `(3, 5)` | **YES** | `16,386` | `65,536` (`100.00%`) | `6` | `0` | `0` | `1:2 2:1 3:10922 6:5461` *(isospectral)* |
| $\mathbb{F}_{16}$ | `(5, 1)` | NO (`maxIn=2`) | `4` | `8` (`50.00%`) | `3` | `4` | `4` | `1:2 3:2` |
| $\mathbb{F}_{256}$ | `(5, 1)` | NO (`maxIn=2`) | `28` | `128` (`50.00%`) | `15` | `4` | `64` | `1:2 3:22 15:4` |
| $\mathbb{F}_{65536}$ | `(5, 1)` | NO (`maxIn=2`) | `6,556` | `32,768` (`50.00%`) | `15` | `4` | `16,384` | `1:2 3:5462 15:1092` |
| $\mathbb{F}_{16}$ | `(7, 1)` | NO (`maxIn=2`) | `3` | `5` (`31.25%`) | `3` | `8` | `4` | `1:2 3:1` |
| $\mathbb{F}_{256}$ | `(7, 1)` | NO (`maxIn=2`) | `24` | `80` (`31.25%`) | `15` | `8` | `64` | `1:2 3:21 15:1` |
| $\mathbb{F}_{65536}$ | `(7, 1)` | NO (`maxIn=2`) | `5,736` | `20,480` (`31.25%`) | `15` | `8` | `16,384` | `1:2 3:5461 15:273` |

*Exact Monodromy Verification (`[C]`):* On $\mathbb{F}_{16}$, `(q=5, d=1)` has base cycles `[0 | mono=3, ord=3]`, `[4->12->8 | mono=1, ord=1]`, `[5->6->13 | mono=14, ord=5]`, `[15 | mono=5, ord=15]`. On $\mathbb{F}_{65536}$ ($16^3 = 4096$ upper states), these lift to `1: 1+1=2`, `3: 4095/3 + 4096 + 1 = 5462`, `15: 4095/5 + 4095/15 = 1092` — exact to the last integer! Similarly `(q=7, d=1)` has base cycles `[0 | mono=3, ord=3]`, `[12->8->4 | mono=1, ord=1]`, `[9 | mono=7, ord=15]`, lifting to `1:2`, `3: 1365+4096=5461`, `15: 4095/15=273`!

### 1.3 Hybrid Nim-Multiply / Ordinary-Halve Collatz $T_{\mathrm{hyb}}^{(q, d)}$ (`[P]`+`[C]`+`[R]`)

Define $T_{\mathrm{hyb}}^{(q, d)}(x) = (q \otimes x) \oplus d$ ($x$ odd), $x / 2$ ($x$ even).

**Theorem 1.2 (Unconditional Global Boundedness for ALL $(q, d) \in \mathbb{N}^2$ `[P]`):** Let $F_k = 2^{2^k} > q$ and pick $M \ge 1$ with $d, x_0 < F_k^M$. Then $[0, F_k^M - 1]$ is **forward-invariant** under $T_{\mathrm{hyb}}^{(q, d)}$, so **every orbit is bounded and eventually periodic (`0` divergent orbits exist for ANY $q, d \in \mathbb{N}$)**.
*Proof (5 lines).* For any $x < F_k^M$: (1) if $x$ is even, $x / 2 < x < F_k^M$; (2) if $x$ is odd, Lemma 1.1 shows $q \otimes x$ acts independently on each of the $M$ base-$F_k$ digits of $x$, so $q \otimes x < F_k^M$; (3) bitwise XOR with $d < F_k^M$ cannot set any bit above $F_k^M - 1$, so $(q \otimes x) \oplus d < F_k^M$. Since $[0, F_k^M - 1]$ is finite, every orbit enters a cycle. $\square$

**Theorem 1.3 (Complete Exact Classification of $T_{\mathrm{hyb}}^{(3, 1)}$ & Refutation of Global Convergence to `{1, 2}` `[P]`+`[R]`):**
Write $x = \sum_{j \ge 0} (2 h_j + l_j) 4^j$ ($h_j, l_j \in \{0, 1\}$). On each 2-bit pair, $3 \otimes (h_j, l_j) = (l_j, h_j \oplus l_j)$.
1. **Pure-Odd Fixed Point & 3-Cycles:** If $x = 4u + 3$ ($h_0 = l_0 = 1$), then $(3 \otimes x) \oplus 1 = 4(3 \otimes u) + 3 \equiv 3 \pmod 4$ stays **odd forever**. Thus `3` is a fixed point, and every $4u+3$ ($u \ge 1$) lies on the pure-odd 3-cycle $\{4u+3, 4(3\otimes u)+3, 4(2\otimes u)+3\}$.
2. **Exact Bit-Shift Classification of Mixed Cycles:** If $x \equiv 1 \pmod 4$ ($h_0 = 0, l_0 = 1$), then $T_{\mathrm{hyb}}^{(3,1)}(x) \equiv 2 \pmod 4$, so $S(x) := T_{\mathrm{hyb}}^{(3,1)}(x) / 2$ is always odd with exact bit action:
   $$l_j' = l_j \quad (\text{every even-index bit is invariant}), \qquad h_j' = h_{j+1} \oplus l_{j+1}.$$
   Because $h$ undergoes a strict right-shift on finite-support vectors, $S$ has **zero cycles of length $\ge 2$**; its only periodic orbits are fixed points $S(x) = x$ (i.e., mixed 2-cycles $\{x, 2x\}$ of $T_{\mathrm{hyb}}^{(3, 1)}$), given **exclusively** by $l_0 = 1$, $h_0 = 0$, $h_j = l_j \oplus h_{j-1}$ ($j \ge 1$), and even Hamming weight $\bigoplus_{j \ge 1} l_j = 0$. Below $4^{10} = 1{,}048{,}576$, this predicts **exactly $2^8 = 256$ mixed 2-cycles** (`1->2`, `29->58`, `109->218`, `113->226`, ...), **`0` mixed cycles of length $\ge 3$**, and **`1 + (4^9 - 1)/3 = 87,382` pure-odd cycles** — certified with **`0` errors**! $\square$

**Theorem 1.4 (Unconditional Global Convergence of $T_{\mathrm{hyb}}^{(3, 3)}$ to `0` `[P]`):** Every $x \in \mathbb{N}$ reaches `0` under $T_{\mathrm{hyb}}^{(3, 3)}$.
*Proof (4 lines).* For $x = 2v > 0$, $T(2v) = v < 2v$. For $x = 4u + 1$, $T(4u+1) = 4(3\otimes u) \to 2(3\otimes u) \to 3 \otimes u < 4u+1$ (since $3 \otimes u < 4^{\lfloor \log_4 u \rfloor + 1} \le 4u$ for $u \ge 1$, and $0 < 1$ for $u = 0$). For $x = 4u + 3$, $T(4u+3) = 4(3\otimes u) + 1 \to 4(2\otimes u) \to 2(2\otimes u) \to 2\otimes u < 4u+3$. By well-ordering, every orbit reaches `0`. $\square$

| Hybrid Map ($x \in [1..10^6]$) | Escapes | `max_val` | `max_tail` | Pure-Odd Cycles | Mixed Cycles | `maxL` | Reach `{1}` / `{0}` | Pure-Odd $L \ge 2$ Basin | Mixed Basin | Notable Mixed Cycles |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| $T_{\mathrm{hyb}}^{(3, 1)}$ | `0` | `1,048,575` | `20` (`699053`) | `87,382` | `256` | `3` | `20` (`0.002%`) reach `1` | `99.888%` | `0.102%` | All `256` are 2-cycles `{x, 2x}` (`1->2`, `29->58`, `109->218`, ...) |
| $T_{\mathrm{hyb}}^{(5, 1)}$ | `0` | `1,048,575` | `100` (`971449`) | `4,370` | `138` | `15` | `20` (`0.002%`) reach `1` | `99.355%` | `0.598%` | `1->4->2` (`L=3`), `3->14->7->12->6` (`L=5`), `45` (`L=4`), `891` (`L=14`) |
| $T_{\mathrm{hyb}}^{(7, 1)}$ | `0` | `1,048,575` | `289` (`629762`) | `4,370` | `8` | `37` | `0` (`0.000%`) reach `1`; `26.515%` reach `0` | `30.532%` | `42.953%` | `3` (`L=6`), `397` (`L=17`), `4451` (`L=37`), `4623` (`L=14`) |
| $T_{\mathrm{hyb}}^{(3, 2)}$ | `0` | `1,048,573` | `34` (`513687`) | `87,382` | `1` (`{0}`) | `3` | `2.458%` reach `0` | `97.543%` | `0.000%` | Only `{0}` (`L=1`); `x=1` is a pure-odd fixed point (`1->1`) |
| $T_{\mathrm{hyb}}^{(3, 3)}$ | `0` | `1,048,573` | `44` (`714998`) | `0` | `1` (`{0}`) | `1` | **`100.000%` reach `0`** | `0.000%` | `0.000%` | **Global collapse to `{0}`** (`[P]` Theorem 1.4) |

*Note on $q = 5, 7$:* Exactly `4,370 = 1 + (16^4 - 1)/15` pure-odd cycles appear in $[1, 16^5 - 1]$ for both $q = 5$ (locked at $x \equiv 15 \pmod{16}$) and $q = 7$ (locked at $x \equiv 9 \pmod{16}$). Under $T_{\mathrm{hyb}}^{(7, 1)}$, `13` is odd and $7 \otimes 13 = 1$, so `13 -> 0` drains `26.515%` of `[1..1,000,000]` into `0` (whereas $5^{-1} = 10$ is even), and `1 -> 6 -> 3 -> 15 -> 10 -> 5 -> 12 -> 6` never returns to `1`!

---

## Part 2: Impartial Collatz-Descent Games, Sprague–Grundy Nimbers, & Wythoff Beatty Coupling (`p2_sprague_grundy_games.c`)

### 2.1 Three Impartial Collatz-Descent Games (`n <= 200,000` census; computed to `600,000` for `0`-skip transitions)

All three games are strictly decreasing finite DAGs with terminal state `1` ($\mathcal{G}(1) = 0$):
- **Game A ($\Gamma_{\mathrm{Syr}}$):** Moves $\{\lfloor n/2 \rfloor\} \cup \{T(n) \text{ if } n \equiv 1 \pmod 4\} \cup \{(n-1)/3 \text{ if } n \equiv 4 \pmod 6\}$.
- **Game B ($\Gamma_{\mathrm{Sub}}$):** Moves $\{n-1\} \cup \{n/2 \text{ if } 2 \mid n\} \cup \{T(n) \text{ if } n \equiv 1 \pmod 4\}$ (compared with control **Game B-base** without $T(n)$).
- **Game C ($\Gamma_{\mathrm{Pow2}}$):** Moves $\{n - 2^k : 2^k < n\} \cup \{T(n) \text{ if } n \equiv 1 \pmod 4\}$ (compared with classical 2-power subtraction $\mathcal{G}^{\mathrm{base}}(n) = (n-1) \bmod 3$).

| Game (`n <= 200,000`) | Value Range | P-Density (All) | P-Density (Odd) | P-Density (Even) | Periodic ($p \le 60$)? | `3x+1` $\rho_1$ ($z$) | `3x-1` $\rho_1$ ($z$) | `3x+5` $\rho_1$ ($z$) | `5x+1` $\rho_1$ ($z$) |
|---|---|---:|---:|---:|---|---:|---:|---:|---:|
| **Game A** ($\Gamma_{\mathrm{Syr}}$) | `{0, 1, 2}` | `0.474690` | `0.453050` | `0.496330` | Aperiodic | `-0.20553` (`-64.99`) | `+0.19025` (`+60.16`) | `+0.22930` (`+72.51`) | `+0.03268` (`+10.33`) |
| **Game B** ($\Gamma_{\mathrm{Sub}}$) | `{0, 1, 2}` | `0.407650` | `0.550000` | `0.265300` | Aperiodic | `-0.68329` (`-216.07`) | `-0.56484` (`-178.62`) | `-0.50261` (`-158.94`) | `-0.15354` (`-48.55`) |
| **Game B-base** (no $T$) | `{0, 1, 2}` | `0.500000` | `1.000000` | `0.000000` | Aperiodic | `0.00000` *(all odd P)* | `0.00000` | `0.00000` | `0.00000` |
| **Game C** ($\Gamma_{\mathrm{Pow2}}$) | `{0..4}` | `0.291695` | `0.250060` | `0.333330` | Aperiodic | `-0.33332` (`-105.41`) | `-0.06427` (`-20.32`) | `+0.06414` (`+20.28`) | `-0.33368` (`-105.52`) |

*Exact Lag-1 P/N Transition Matrices (100,000 odd steps, `0` skips):*
- **Game A:** `3x+1`: $P(P|P)=0.31076$, $P(P|N)=0.51469$; `3x-1`: $0.52753$ vs $0.33864$; `3x+5`: $0.54873$ vs $0.32107$; `5x+1`: $0.46375$ vs $0.43112$.
- **Game B:** Adding $T(n)$ shatters Game B-base's `100%` odd P-wall (`44.224%` of states change!), driving `3x+1` to $P(P|P)=0.17187$ vs $P(P|N)=0.85809$ (`z = -216.07`) because any $x \equiv 1 \pmod 4$ P-position has $T(x)$ as a legal move and therefore cannot reach another P-position.
- **Game C:** Adding $T(n)$ breaks classical `(n-1) mod 3` periodicity at **`n = 25`** (`GC(25) = 3`, since $T(25) = 19$ has `GC(19) = 0`), mutating **`13,092 / 200,000` (`6.5460%`)** of states and creating `G = 3` (`4.164%`, exact fixed-point $1/24 = 4.167\%$) and `G = 4` (`2.382%`, exact fixed-point $1/42 = 2.381\%$, first at `n = 29` since $T(29) = 11$ has `GC(11) = 1` and $29 - 4 = 25$ has `GC(25) = 3`), with `G = 0: 29.170%` ($7/24$), `G = 1: 30.952%` ($13/42$), `G = 2: 33.333%` ($1/3$).

**Theorem 2.1 (Unconditional Mod-3 Partition & Zero `P -> P` Theorem for Game C `[P]`):**
For every integer $n \ge 1$:
1. $n \equiv 0 \pmod 3 \implies \mathcal{G}_C(n) = 2$;
2. $n \equiv 1 \pmod 3 \implies \mathcal{G}_C(n) \notin \{1, 2\}$, and if $n \not\equiv 1 \pmod{12}$ then $\mathcal{G}_C(n) = 0$;
3. $n \equiv 2 \pmod 3 \implies \mathcal{G}_C(n) \notin \{0, 2\}$, and if $n \not\equiv 5 \pmod{12}$ then $\mathcal{G}_C(n) = 1$.

*Proof.* Base cases $n \le 8$: `GC[1..8] = 0,1,2,0,1,2,0,1`. Induct on $n \ge 9$:
- **$n \equiv 0 \pmod 3$:** No $n - 2^k$ is $\equiv 0 \pmod 3$, and if $n \equiv 1 \pmod 4$, $3n+1 \equiv 1 \pmod 3 \Rightarrow T(n) \not\equiv 0 \pmod 3$; thus `2` is absent by IH. Value `0` is hit by $n - 2$ (if $n$ even or $n \equiv 1 \pmod 4$) or $n - 8 \ge 7$ (if $n \equiv 3 \pmod 4$, since $n \ge 15$), each $\equiv 1 \pmod 3$ and $\not\equiv 1 \pmod{12}$. Value `1` is hit by $n - 4$ (even $n$) or $n - 1$ (odd $n$), each $\equiv 2 \pmod 3$ and $\not\equiv 5 \pmod{12}$. Hence $\mathcal{G}_C(n) = 2$.
- **$n \equiv 1 \pmod 3$:** Every $n - 2^k$ hits $\{0, 2\} \pmod 3$, never `0` by IH. If $n \not\equiv 1 \pmod 4$, there is no $T(n)$ move, so $\mathcal{G}_C(n) = 0$. If $n \equiv 1 \pmod{12}$, $n - 1 \equiv 0 \pmod 3$ gives `2` and $n - 2 \equiv 3 \pmod 4, \equiv 2 \pmod 3$ gives `1`, so $\mathcal{G}_C(n) \notin \{1, 2\}$.
- **$n \equiv 2 \pmod 3$:** Either $n - 1$ (odd $n$) or $n - 4$ (even $n$) is even and $\equiv 1 \pmod 3$, giving `0`. If $n \not\equiv 5 \pmod{12}$, no move hits $\equiv 2 \pmod 3$, so `1` is absent and $\mathcal{G}_C(n) = 1$. If $n \equiv 5 \pmod{12}$, $n - 2 \equiv 0 \pmod 3$ gives `2`, so $\mathcal{G}_C(n) \notin \{0, 2\}$. $\square$

*(Verified on `[1..600,000]`: **`0` errors**, and `0` instances of $\mathcal{G}_C(n) = 3$ on $n \equiv 2 \pmod 3$.)*

**Corollary 2.1 (Zero `P -> P` Transitions on `3x+1` and `5x+1` `[P]`):**
- **On `3x+1`:** Every odd $x > 1$ with $\mathcal{G}_C(x) = 0$ satisfies $x \equiv 1 \pmod 3$. If $x \equiv 1 \pmod 4$, $T(x)$ is a legal move of $\Gamma_{\mathrm{Pow2}}$, forcing $\mathcal{G}_C(T(x)) \neq 0$. If $x \equiv 3 \pmod 4$, $v_2(3x+1) = 1 \Rightarrow T(x) = (3x+1)/2 \equiv 2 \pmod 3 \Rightarrow \mathcal{G}_C(T(x)) \neq 0$ by Theorem 2.1(3). Hence **ZERO** nontrivial `P -> P` transitions exist in $\mathbb{N}$ (observed: `1 / 25,006 = 0.00004`, solely `1 -> 1`).
- **On `5x+1`:** If $\mathcal{G}_C(x) = 0$, then $x \equiv 1 \pmod 3 \Rightarrow 5x + 1 \equiv 0 \pmod 3 \Rightarrow T_{5x+1}(x) \equiv 0 \pmod 3 \Rightarrow \mathcal{G}_C(T_{5x+1}(x)) = 2 \neq 0$ for **ALL** odd $x \ge 1$ (observed: `0 / 25,006 = 0.00000`). $\square$

### 2.2 Wythoff Cold-Position / Beatty Partition Coupling (`[P]`+`[C]`)

Using exact `__int128` quadratic certification $(2m - k)^2 < 5k^2 < (2m - k + 2)^2$ for $A_k = \lfloor k\varphi \rfloor$ and $B_k = A_k + k = \lfloor k\varphi^2 \rfloor$, the complementary partition $A \sqcup B = \{1, \dots, 2{,}600{,}000\}$ is verified with **`0` overlaps, `0` gaps, and `0` direct-membership errors**. On `[1..1,000,000]`, exact odd density is $A = 0.618034$ (`309,017 / 500,000` vs $1/\varphi = 0.618034$) and $B = 0.381966$ (`190,983 / 500,000` vs $1/\varphi^2 = 0.381966$).

**Theorem 2.2 (Exact Weyl–Fourier Wythoff Correlation Formula `[P]`):** Let $\alpha = 1/\varphi$. Writing $x = 2^{a+1} q + r$ on each valuation fiber $v_2(mx+d) = a$ gives $y = 2mq + s$ with $s = (mr+d)/2^a$. By Weyl equidistribution of $\{q\alpha\} \in [0, 1)$, the residue cancels identically ($m r - 2^a s = -d$) in the resonant Fourier pairs $(k_1, k_2) = (m t, -2^a t)$, yielding the exact asymptotic covariance and correlation:
$$\rho_{m, d}^{\mathrm{Weyl}} = \frac{1}{\alpha(1 - \alpha)} \sum_{a = 1}^{\infty} 2^{-a} \sum_{t = 1}^{\infty} \frac{2 \sin(\pi m t \alpha)\,\sin(\pi 2^a t \alpha)}{\pi^2 m\, 2^a\, t^2}\,\cos\!\Big(\pi t \alpha (m - 2^a - 2d)\Big).$$

| Map (`500,000` odd steps) | $P(A \mid A)$ | $P(B \mid A)$ | $P(A \mid B)$ | $P(B \mid B)$ | Observed $\rho_1$ ($z$) | **Exact Weyl Theory $\rho_{m,d}^{\mathrm{Weyl}}$** | Longest Pure-$A$ Chain ($x_0$) | Longest Pure-$B$ Chain ($x_0$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.61996` | `0.38004` | `0.61486` | `0.38514` | `+0.00510` (`+3.61`) | **`+0.00502`** | `26` (`33,727`) | `13` (`204,489`) |
| `3x-1` | `0.62490` | `0.37510` | `0.60690` | `0.39310` | `+0.01800` (`+12.72`) | **`+0.01792`** | `27` (`841,311`) | `15` (`103,985`) |
| `3x+5` | `0.62499` | `0.37501` | `0.60676` | `0.39324` | `+0.01822` (`+12.89`) | **`+0.01825`** | `21` (`508,515`) | `14` (`83,803`) |
| `5x+1` | `0.61734` | `0.38266` | `0.61920` | `0.38080` | `-0.00186` (`-1.32`) | **`-0.00186`** | `25` (`939,865`) | `14` (`641,839`) |

Every map matches Theorem 2.2 to `< 0.0001` (`< 0.1σ`), completely unmasking the `+12.89σ` Wythoff coupling on `3x-1` and `3x+5` as a pure 1-step torus Fourier overlap.

---

## Part 3: Nim-Sum $x_t \oplus x_{t+1}$ & Nim-Product $x_t \otimes x_{t+1}$ Step Laws (`p3_nim_invariants_collatz.c`)

### 3.1 Exact 2-Adic Nim-Sum Valuation Law & Mod-4 Automata (`[P]`+`[C]`+`[R]`)

**Theorem 3.1 (Exact Conditional Haar Independence of $v_2(x_t \oplus x_{t+1})$ `[P]`):**
For every odd $m, d$ and every odd $x_t$ with $x_{t+1} = (mx_t + d)/2^{a_t}$ ($a_t = v_2(mx_t+d) \ge 1$):
1. $v_2(x_t \oplus x_{t+1}) = v_2(x_{t+1} - x_t) = v_2\big((m - 2^{a_t}) x_t + d\big) - a_t$. (On `3x+1` with $a_t = 1$: $v_2(x_t \oplus x_{t+1}) = v_2(x_t + 1) - 1$, so $v_2 = 1 \iff x_t \equiv 3 \pmod 8$ and $v_2 \ge 2 \iff x_t \equiv 7 \pmod 8$.)
2. Conditional on **every** fixed $a_t = a \ge 1$, writing $x_t = r_a + 2^{a+1} q$ gives $x_{t+1} - x_t = c_a + 2(m - 2^a) q$ with $c_a$ even and $m - 2^a$ **odd** (a $2$-adic unit!). Thus $q \mapsto c_a/2 + (m - 2^a) q$ is bijective mod $2^L$ for all $L \ge 1$, proving exact Haar independence:
   $$P\big(v_2(x_t \oplus x_{t+1}) = k \mid a_t = a\big) = 2^{-k} \qquad (\forall k \ge 1, \forall a \ge 1).$$
*(Certified with `0` identity errors across `2,000,000` odd steps, `0` errors on the `3x+1` $a_t=1$ law, $\chi^2_8 \in [0.0018, 0.0049]$ across all 4 maps, and exact `0.50000, 0.25000, 0.12500` on both $a = 1$ and $a = 2$ fibers.)*

**Theorem 3.2 (Mod-4 Automaton Dichotomy & `5x+1` Refutation `[P]`+`[R]`):**
- **Pure Constant Mod-4 ($v_2(x_t \oplus x_{t+1}) \ge 2$, i.e. $x_{t+1} \equiv x_t \pmod 4$):**
  - On **`3x+1`, `3x-1`, `3x+5`**: **UNCONDITIONALLY KILLED for all $K \ge 2$**. One parity class locks $a_t \equiv 1 < \log_2 3$ (whose only periodic solution is the 1-cycle $x = -d$), while the other locks $a_t \ge 2 > \log_2 3$. In general, any $K \ge 2$ positive cycle of $3x+d$ ($d > 0$) with $a_t \ge 2$ everywhere satisfies $x_{\max} \le (3 x_{\mathrm{prev}} + d)/4 < (3 x_{\max} + d)/4 \implies \mathbf{x_{\max} < d}$, which kills $d = 1$ and $d = 5$ immediately while permitting small cycles for $d \ge 17$ (e.g. `3x+17 {1, 5}`).
  - **Refutation `[R]` on `5x+1`:** Pure $v_2(x_t \oplus x_{t+1}) \ge 2$ **SURVIVES on `5x+1`**! While $1 \bmod 4$ locks at $a_t = 1$, the $3 \bmod 4$ self-loop attains $a_t \in [2, \infty)$ ($5 \cdot 15 + 1 = 4 \cdot 19$ gives $a = 2 < \log_2 5 = 2.3219$; $5 \cdot 11 + 1 = 8 \cdot 7$ gives $a = 3 > \log_2 5$), straddling $\log_2 5$.
- **Pure Strictly Alternating Mod-4 ($v_2(x_t \oplus x_{t+1}) = 1$):** **SURVIVES on ALL 4 maps** with exact Karp cycle-mean range $\mu_{\min}^* = (1 + 2)/2 = \mathbf{1.500} < \log_2 3 < \log_2 5 < \infty = \mu_{\max}^*$, witnessed by Gate-0 cycles `3x-1 {5, 7}` and `5x+1 {1, 3}`.

### 3.2 Nim-Product Bit-Length Defect, Fermat-Shell Preservation, & Carry-Free Nim-Ratio Cubes (`[C]`+`[P]`)

Over all `32,768` odd $x_t \in \mathbb{F}_{65536}$ (with random odd baseline in $\mathbb{F}_{65536} \setminus \mathbb{F}_{256}$ having mean bit-length defect $\Delta_b = \lfloor \log_2(x \otimes y) \rfloor - (\lfloor \log_2 x \rfloor + \lfloor \log_2 y \rfloor) = -14.0369$):

| Map | $\mathbb{F}_{65536}\setminus\mathbb{F}_{256}$ Shell Pres. (`down` / `up`) | Mean $\Delta_b$ (Range) | $\mathbb{F}_{65536}^\times$ Nim-Ratio $n$ | Distinct (Poisson th) | $\chi^2$ ($z$) | `max_mult` (at $r$) | `cnt(1, 2, 3)` |
|---|---:|---:|---:|---:|---:|---:|---|
| `3x+1` | `82.224%` (`1.042%` / `16.734%`) | `-10.8640` (`-28..0`) | `27,306` | `22,399` (`22,331.5`) | `65,243.6` (`-0.80`) | `6` (`r=13`) | `(1, 0, 1)` |
| `3x-1` | `82.227%` (`1.042%` / `16.731%`) | `-10.8769` (`-29..0`) | `27,307` | `22,273` (`22,332.2`) | `66,192.0` (`+1.82`) | **`12` (`r=12`)** | `(1, 1, 0)` |
| `3x+5` | `82.224%` (`1.042%` / `16.734%`) | `-10.8578` (`-29..0`) | `27,306` | `22,361` (`22,331.5`) | `65,402.0` (`-0.36`) | `5` (`r=4`) | `(2, 0, 1)` |
| `5x+1` | `64.237%` (`0.625%` / `35.138%`) | `-8.6248` (`-29..0`) | `21,299` | `18,163` (`18,184.3`) | `66,038.9` (`+1.39`) | **`9` (`r=7`)** | `(0, 2, 1)` |

**Discovery & Forensic Unmasking (`[P]`+`[C]`, Carry-Free Nibble Coincidence Cubes):** Globally, the $\mathbb{F}_{65536}^\times$ Nim-ratio $r_t = x_{t+1} \otimes x_t^{-1}$ is indistinguishable from a uniform Poisson hash ($|z| \le 1.82$). However, the two extreme bin spikes (`12`-fold at $r=12$ on `3x-1`, and `9`-fold at $r=7$ on `5x+1`, each with naive Poisson $p < 10^{-11}$) are **100% deterministic algebraic coincidences** arising from Lemma 1.1:
- **On `3x-1` ($r = 12 \in \mathbb{F}_{16}$):** Since $12 \otimes 7 = 5 = (3 \cdot 7 - 1)/4$ and $12 \otimes 8 = 6 = (3 \cdot 8)/4$, every element of the 3D Boolean cube $x = 7 + \sum_{j \in S} 8 \cdot 16^j$ ($S \subseteq \{1, 2, 3\}$: `7, 135, 2055, 2183, 32775, 32903, 34823, 34951`, plus the 4 shifts with nibble `0x7` carrying cleanly: `1903, 2031, 34671, 34799`) undergoes **carry-free** multiplication by `3/4`, making ordinary $(3x-1)/4$ **identically equal** to Nim-product $12 \otimes x$ (`12` exact hits!).
- **On `5x+1` ($r = 7 \in \mathbb{F}_{16}$):** Since $7 \otimes 5 = 13 = (5 \cdot 5 + 1)/2$ and $7 \otimes 4 = 10 = (5 \cdot 4)/2$, all $2^3 = 8$ elements of $x = 5 + \sum_{j \in S} 4 \cdot 16^j$ (`5, 69, 1029, 1093, 16389, 16453, 17413, 17477`) satisfy $(5x+1)/2 \equiv 7 \otimes x$ carry-free (`8` exact hits + `1` collision `1819 -> 1137` = `9`!).

---

## Part 4: Complete `404 + 3` Cycle Nimber / Sprague–Grundy / Wythoff Atlas (`p4_404_cycles_nimbers.c`)

### 4.1 Exact Catalog Recovery (`[C]`)
Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x+d$ ($|d| \le 299$ odd, $3 \nmid d$, $x_{\min} < 200{,}000$) reproduces the exact catalog: **`404` cycles** (`255` even-$K$, `149` odd-$K$), **`5,943` total odd nodes**, **`max K = 89`**, **`max x = 2,277,097`** (`397 / 404 = 98.27%` have $\max x \le 200{,}000$; our exact DP up to `2,277,097` achieves **100% coverage** of all `404 + 3` cycles), plus all **`3` primitive `5x+1` cycles** (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`).

### 4.2 Cycle Nim-Sum P-Positions ($\bigoplus_{t \in C} x_t = 0$) & Valuation-Nim P-Positions ($\bigoplus_{t \in C} a_t = 0$)

**Proposition 4.1 (Odd-$K$ and $K = 2$ Nim-Sum Impossibility `[P]`):** No odd-length cycle (every $x_t$ is odd, so bit `0` of $\bigoplus x_t$ is $K \bmod 2 = 1 \neq 0$) and no $K = 2$ cycle ($x_0 \oplus x_1 = 0 \iff x_0 = x_1$, degenerate) of any $mx+d$ map can be a Nim-Sum P-position. $\square$

- **Node Nim-Sum P-positions ($\bigoplus x_t = 0$):** **`0 / 404`** `3x+d` cycles (`0 / 149` odd-$K$, `0 / 14` $K=2$, `0 / 241` even-$K \ge 4$) and **`0 / 3`** `5x+1` cycles. The exact Haar Poisson expectation over the `241` even-$K \ge 4$ cycles is $\sum 2^{-(B_i - 1)} = \mathbf{0.5476}$ ($P(\text{zero}) = 57.8\%$), and an extended scan over $|d| \le 1501$ (`x_min < 5000`) also yields `0` witnesses — while $v_2(\bigoplus x_t)$ on $K=4$ valuation tuples follows an unobstructed $2^{-v}$ decay (reaching $v_2 = 10$), confirming that `0 / 404` reflects bit-length sparsity rather than a $2$-adic obstruction.
- **Valuation Nim-Sum P-positions ($\bigoplus a_t = 0$):** **`37 / 404`** (`9.16%`: `29` even-$K$, `8` odd-$K$) on `3x+d`, and **`0 / 3`** on `5x+1`.

### 4.3 Complete Cycle-Level Audit Summary (`404` `3x+d` + `3` `5x+1`)

| Property / Filter | `3x+d` (`max x <= 200k`, `n=397`) | `3x+d` (ALL `404`) | `5x+1` (`n=3`) | Notable Real Witnesses & Gate-0 Hits |
|---|---:|---:|---:|---|
| Node Nim-Sum P ($\bigoplus x_t = 0$) | `0 / 397` | `0 / 404` | `0 / 3` | Odd-$K$ & $K=2$ killed (`[P]`); Haar exp `0.5476` on `241` even-$K \ge 4$ |
| Valuation Nim-Sum P ($\bigoplus a_t = 0$) | — | `37 / 404` | `0 / 3` | `29` even-$K$, `8` odd-$K$ |
| Pure Alternating Mod-4 ($v_2(x_t \oplus x_{t+1}) = 1$) | `11 / 397` | `11 / 404` | `1 / 3` | Gate-0 **`3x-1 {5,7}`**, **`5x+1 {1,3}`**; max $K=6$: `3x+59`, `3x+101` |
| Pure Constant Mod-4 ($v_2(x_t \oplus x_{t+1}) \ge 2$) | `13 / 397` | `13 / 404` | `0 / 3` | `0` for $d \in \{-1, 1, 5\}$; all `13` have $d \ge 17$ & $x_{\max} < d$ (`[P]`): `3x+17 {1,5}` .. `3x+281` ($K=4$) |
| Pure Game-A P-Cycle ($\mathcal{G}_A(x_t) = 0$) | `5 / 397` | `5 / 404` | `0 / 3` | `3x+11 {1,7}`, `3x+23 {7,11}`, `3x+55 {7,19}`, `3x+119 {11,19}`, `3x+247 {11,35}` |
| Pure Game-B P-Cycle ($\mathcal{G}_B(x_t) = 0$) | `6 / 397` | `6 / 404` | `1 / 3` | Gate-0 **`5x+1 {1,3}`**; max $K=6$: `3x-217 {809..2215}` |
| Pure Game-C P-Cycle ($\mathcal{G}_C(x_t) = 0$) | `11 / 397` | `11 / 404` | `0 / 3` | Gate-0 **`3x+5 {19,31,49}`**; three $K=7$ cycles at `3x-139`; **`0`** on `3x+1, 5x+1` (`[P]`) |
| Triple-P Cycle (`GA = GB = GC = 0`) | `2 / 397` | `2 / 404` | `0 / 3` | `3x+11 {1, 7}` and `3x+55 {7, 19}` |
| Pure Lower-Wythoff Cycle ($x_t \in A$) | `12 / 397` | `12 / 404` | `2 / 3` | Gate-0 **`5x+1 {1,3}`** & **`{17,43,27}`**; max $K=7$: `3x-139 {2579..13801}` |
| Pure Upper-Wythoff Cycle ($x_t \in B$) | `2 / 397` | `2 / 404` | `0 / 3` | Gate-0 **`3x-1 {5,7}`** and `3x+229 {47,185,49}` (max $K=3$) |

*Node-Level Forensic Unmasking across all `5,943` `3x+d` nodes:*
- Wythoff $A$ node density: **`0.62224`** (`3,698 / 5,943`) vs $1/\varphi = 0.61803$ (`z = +0.67` — pure Weyl null).
- Game-C P-position node density: **`0.4116`** (`2,446 / 5,943`) vs `0.2501` on generic odd integers — **forensically unmasked** as a `3/2` coprimality artifact (`3 \nmid x` for all primitive `3x+d` cycle nodes, lifting $x \equiv 1 \pmod 3$ share from `1/3` to `1/2`, i.e., $0.2501 \times 1.5 = 0.3751$, plus $d \equiv 2 \pmod 3$ residue clustering).

### 4.4 Gate-0 Reference Cycles (`3x-1`, `3x+5`, `5x+1`) Profile

| Cycle | $K$ | $\bigoplus x_t$ | $\bigoplus a_t$ | $v_2(x_t \oplus x_{t+1}) = 1$ | $\mathcal{G}_A = 0$ | $\mathcal{G}_B = 0$ | $\mathcal{G}_C = 0$ | Wythoff $A$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1 {5, 7}` | `2` | `2` | `3` | **`2/2`** *(Pure Alt)* | `1/2` | `1/2` | `1/2` | **`0/2`** *(Pure $B$)* |
| `3x-1 {17..91}` | `7` | `85` | `7` | `4/7` | `0/7` | `3/7` | `3/7` | `5/7` |
| `3x+5 {19, 31, 49}` | `3` | `61` | `3` | `2/3` | `2/3` | `2/3` | **`3/3`** *(Pure Game-C P)* | `1/3` |
| `3x+5 {23, 37, 29}` | `3` | `47` | `1` | `2/3` | `0/3` | `0/3` | `0/3` | `2/3` |
| `3x+5 {187..2773}` | `17` | `2635` | `7` | `8/17` | `7/17` | `8/17` | `12/17` | `13/17` |
| `3x+5 {347..3397}` | `17` | `3301` | `5` | `8/17` | `6/17` | `9/17` | `8/17` | `9/17` |
| `5x+1 {1, 3}` | `2` | `2` | `5` | **`2/2`** *(Pure Alt)* | `1/2` | **`2/2`** *(Pure Game-B P)* | `1/2` | **`2/2`** *(Pure $A$)* |
| `5x+1 {13, 33, 83}` | `3` | `127` | `5` | `2/3` | `2/3` | `1/3` | `1/3` | `1/3` |
| `5x+1 {17, 43, 27}` | `3` | `33` | `1` | `2/3` | `2/3` | `1/3` | `1/3` | **`3/3`** *(Pure $A$)* |

---

## Replay Verification Table (`replay.sh`)

| Stage Binary | Source | Flags & Sandbox | Exit Code | Wall Time |
|---|---|---|---:|---:|
| `p1_nimber_field_collatz` | `p1_nimber_field_collatz.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` | `0` | `137 ms` |
| `p2_sprague_grundy_games` | `p2_sprague_grundy_games.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` | `0` | `115 ms` |
| `p3_nim_invariants_collatz` | `p3_nim_invariants_collatz.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` | `0` | `28 ms` |
| `p4_404_cycles_nimbers` | `p4_404_cycles_nimbers.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` | `0` | `1,778 ms` |
| **Total (`replay.sh`)** | **4 C11 programs** | **0 warnings, 0 errors, 0 skips** | **`0`** | **`2,058 ms`** |

---

## Honest Epistemic Barrier (`[H]`, Continent 306 — Test 333 Sealed)

Continent 306 delivers genuine algebraic structure inside Conway's Nimber field, impartial Collatz-descent games, and Wythoff–Beatty coupling — yet **none of these combinatorial-game structures yields a global cycle or divergence obstruction for classical `3x+1`**:

1. **Carry-Free Characteristic-2 vs. Carry-Coupled Classical Arithmetic:** In Conway's Nimber field $(\mathbb{N}, \oplus, \otimes)$, every Fermat shell $\mathbb{F}_{2^{2^k}}$ is closed and multiplication by $q < F_k$ is block-local on base-$F_k$ digits (Lemma 1.1). That exact carry-free locality is what makes Pure Nim-Collatz completely solvable (Theorem 1.1) and Hybrid Nim-Collatz unconditionally bounded for **all** $(q, d)$ (Theorem 1.2) — and is simultaneously why Nim-arithmetic decouples from classical `3x+1`, whose difficulty lives entirely in the non-local binary carries of $3x + 1$ (explaining why $\mathbb{F}_{65536}^\times$ Nim-ratios are Poisson-random up to isolated carry-free Boolean cubes).
2. **Game-Theoretic P-Position Exclusion Is Local, Not Global:** While Theorem 2.1 proves unconditionally that classical `3x+1` admits **zero** nontrivial `P -> P` transitions in Game C ($\Gamma_{\mathrm{Pow2}}$), this only forbids *pure* Game-C P-position cycles; it imposes zero obstruction on mixed P/N cycles (just as `3x-1` and `3x+5` exhibit mixed P/N cycles of lengths `2, 3, 7, 17` and even a pure Game-C P-cycle `3x+5 {19, 31, 49}`).
3. **2-Adic Nim-Sum and Wythoff Coupling Respect Gate-0:** The Nim-sum valuation $v_2(x_t \oplus x_{t+1})$ is unconditionally Haar-independent of $a_t$ (Theorem 3.1); pure alternating $v_2 = 1$ survives on all four maps ($\mu_{\min}^* = 1.500$, realized by `3x-1 {5, 7}` and `5x+1 {1, 3}`); Wythoff lag-1 correlation is 100% explained by 1-step Weyl–Fourier overlap (Theorem 2.2) with zero cycle-level selection (`z = +0.67` on `5,943` nodes); and the `0 / 404` count of even-$K \ge 4$ node Nim-Sum P-positions matches the Haar sparsity expectation (`0.5476`).

**Verdict for Elimination Filter Test 333 (Continent 306):** **SEALED (`[H]`).** Combinatorial game theory (Conway Nim-fields, impartial Collatz-descent Sprague–Grundy nimbers, Wythoff Beatty partitions, and cycle Nim-sums) yields sharp local invariants, exact carry-free theorems, and clean `P -> P` exclusions, but does not cross the classical `3x+1` carry-propagation / global-cycle barrier.
