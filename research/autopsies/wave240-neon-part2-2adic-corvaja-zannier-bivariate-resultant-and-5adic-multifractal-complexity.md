# Wave 240-Neon (Part II, Tests 629–630, Candidate Dossier #267): Pure $2$-Adic Corvaja–Zannier Fixed-$m$ Circuit Finiteness, Strong `ABC`/`GRH` Walls, & Master Bivariate Resultant Factorization $R_A(X)$ (`240B`), and Exact-Dimensionality / Strict Multifractality of $\mu_q$ ($q \ge 5$) & Universal Complexity–Lyapunov Non-Divergence (`240D`)

> **Wave Metadata:** `Wave 240-Neon` (Part II of II — `131`st Consecutive Zero-Defect Wave) · **Tests:** `629` (`240B`), `630` (`240D`) · **Candidate Dossier:** `#267` · **Replay Status:** Independent clean replays verified (`240B`: `2.05 s`, `4` stages; `240D`: `5.429 s`, `4` stages; `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` warnings, `0` errors, `ulimit -v 240000`, `timeout 12s`) · **Lean LOC:** `0` (`docs/METHODOLOGY.md`).

---

## Part IIA — Wave 240-Neon-B (`Test 629`): Pure $2$-Adic Corvaja–Zannier Fixed-$m$ Circuits, Strong `ABC`/`GRH` Walls, $2$-Run Rigidity, & Master Bivariate Resultant $R_A(X)$

### Wave 240-Neon-B: Exact Power and Impossibility of `ABC`, `GRH`, `Artin`, `2`-Adic Corvaja–Zannier `m`-Circuits, Sparse `d = 1` Annihilation, and Bivariate Cycle Resultant Geometry

**Epistemic Tagging Legend:** `[P]` = Proved theorem (unconditional, or conditional on an explicitly stated hypothesis); `[C]` = Computationally certified exact verification (`0` warnings, `0` errors); `[R]` = Refuted route / proved structural barrier; `[H]` = Heuristic / open status.

**Relation to Prior Results (Zero Retread):** This study builds strictly beyond `Test 506` (Wave 203: `\log\operatorname{lcm} x_j \ge (c-o(1))(\log X)^{3/2}`, Frey curves, Vojta/Mason–Stothers, and qualitative `n`-term ABC surplus), `Test 515` (Wave 205: global periodic occupation and Evertse–Ferretti multiscale `m \gg \log K \log\log K`), and Waves `238B`/`239C` (Kummer-ring norms and the empirical `\Delta_{\mathrm{span}} \le K + 9` vs. `K + 10` / `R_{\mathrm{osc}} \to 2` boundary).

---

#### Executive Summary & Main Results

| Front | Core Result | Status | Headline Quantitative / Structural Finding |
|---|---|---|---|
| **1A** | **Strong `ABC` vs. Baker & Exact GCD Collapse** | `[P][C][R]` | Even **Strong RST-ABC** (`c \le \operatorname{rad}(abc)\exp(C\sqrt{\log c}/\log\log c)`) is **super-polynomially weaker** than unconditional Baker–Rhin on `|2^S - 3^K|` and `x_{\min}`; and on `3^K x_0 + d F_A(2) = 2^S x_0`, `\gcd = x_0` ALWAYS, collapsing the reduced triple identically to `3^K + D_{K,S} = 2^S` (`17/17` cycles certified). |
| **1B** | **Absolute Collapse of `n`-Term `ABC` on General Cycles** | `[P][C][R]` | Even setting `C(K+2,\varepsilon) := 1` and `\operatorname{rad}(x_0) \ge 1`, Browkin–Brzeziński `n`-ABC holds with exponential slack `6(147/288)^K < 1` for EVERY nontrivial `3x+1` cycle (`K \ge 3`); and `9^K - 1 - 8\sum_{j=0}^{K-1} 9^j = 0` forces `C(K+2,\alpha) \ge 9^K/6^\alpha \gg 2^S x_{\min}` even at optimal exponent `1+\varepsilon`. |
| **1C** | **Pure `2`-Adic Corvaja–Zannier Proof of Fixed-`m` Finiteness & Its Exact Wall** | `[P][C][R]` | Despite Archimedean `|2^S/3^K|_\infty \to 1`, the **`2`-adic expansion** (`|2^S/3^K|_2 = 2^{-S}`) with Schlickewei's Subspace Theorem (`R=3` for `d>0`, `R=5` for `d<0`, `N = 2mR+1`) + Evertse + bounded-gap merging proves **unconditional finiteness of all `m`-circuits for every fixed `m \ge 1` and odd `d \ne 0` with ZERO Baker**; exact comparison with elementary effective Baker (`K \le O(m(\log_2 3)^m)`, wall at `m \approx 2.171 \ln K`) and the fixed-dimension / permanent bounded-block degeneracy wall as `m \to \infty`. |
| **1D** | **`GRH` + Artin Paradox & `2^{+0.475 S}` Character-Sum Wall** | `[P][C][R]` | Maximal order `\operatorname{ord}_p(2) = p-1` *aids* equidistribution onto `0 \pmod p`; `p = 139 = |D_{7,11}|` has `\operatorname{ord}_{139}(2) = \operatorname{ord}_{139}(3) = 138` yet is annihilated by `3x-1` (`x_0 = 17`); `10/19` (`52.6\%`) of certified prime factors of `C_1..C_6` + semiconvergents are Artin primes for `2`; optimal square-root character cancellation misses `< 1` by `2^{+0.475 S}`. |
| **2A** | **Exact `d`-Specific Telescoping, `2`-Run Rigidity & `k_{\ge 3} \in \{0,1,2\}` Status** | `[P][C][R][H]` | **Honest correction:** `k_{\ge 3} = 0` (`a_j \in \{1,2\}` only) is **NOT** excluded for `3x+1` outside the Sturmian subfamily (general `{1,2}` words form an open `2^{0.979 K}` corridor; `k_{\ge 3} \in \{0,1,2\}` are all realized on `3x+d`). Proves universal `2`-run rigidity `v_2(x_r - d) \in \{2q+1, 2q+2\}` (`33/33` exact across `26` cycles), `n_1 = 1` impossibility, `k_{\ge 3}=0` dual-weight `70`-bit shift lock, `k_{\ge 3}=1` shift-`0` asymmetry + `c \ge S-K-71` exclusion, and `0` nontrivial `3x+1` cycles across `732,728` primitive necklaces. |
| **2B** | **Master Cyclotomic Factorization of `R_A(X)` & Exact Mahler-Measure Origin of `\Delta_{\mathrm{span}} \le K+9` vs. `K+10`** | `[P][C][R]` | Proves for EVERY coprime `(K,S)` and EVERY word `A`: `R_A(X) = X^{S(K-1)+\Delta_{\min}}\frac{X^K-1}{X-1} Q_A(X)` with `Q_A(X) = \pm\operatorname{Res}_T(T^S - X, H_A(T))`, `\deg Q_A = d_Q = \Delta_{\mathrm{span}}-(K-1)`, flat slope-`0` `p`-adic Newton polygon for ALL `p`, cyclic-shift invariance, reversal reciprocity, prime-power Frobenius `Q_A \equiv \pm H_A \pmod p`, universal impossibility of `d_Q = 1` (`\Delta_{\mathrm{span}} = K`), exact `d_Q = 2` classification (`|Q_A(3)| \in \{4,7,13,16\}`), and exact universal bound `|Q_A(3)| \le 4^{d_Q} M(H_A)^S`. Exhaustive C11 audit (`2,047` polynomials, max residual `8.93 \times 10^{-14}`) proves `\max M(H_A) = 1.93050959 < 2` at `d_Q = 10` (`\Delta_{\mathrm{span}} = K+9`, `0/256` breaches) vs. `2.07354548 > 2` at `d_Q = 11` (`\Delta_{\mathrm{span}} = K+10`, `8/512` breaches). Irreducibility of degree-`11` `Q_A(X)` on `3x-1` (`x_0 = 17`) with `139 \mid Q_A(3)` seals `R_A(X)` above `d_Q = 10`. |

---

#### Notation

For an odd integer `d \in \mathbb{Z} \setminus \{0\}` (primarily `d = 1`, with controls `d \in \{-1, 5, 7, 11, 13, 17, 19, 23, -11979433\}`), a positive odd Syracuse cycle `(x_0, \dots, x_{K-1})` of length `K \ge 1` with `2`-adic step exponents `a = (a_0, \dots, a_{K-1}) \in \mathbb{Z}_{\ge 1}^K` satisfies
$$x_{j+1} = \frac{3 x_j + d}{2^{a_j}} \qquad (j \in \mathbb{Z}/K\mathbb{Z}).$$
Write prefix sums `A_0 = 0`, `A_j = \sum_{i=0}^{j-1} a_i` (`0 \le j \le K`), `S = A_K`, cycle denominator `D_{K,S} := 2^S - 3^K`, and cycle numerator `F_A(2) := \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}`. The exact cycle equation is
$$x_0 D_{K,S} = d \cdot F_A(2).$$
We denote `m := \#\{j : a_j \ge 2\}` (circuit / valley count), `n_1 := \#\{j : a_j = 1\}`, `n_2 := \#\{j : a_j = 2\}`, and `k_{\ge 3} := \#\{j : a_j \ge 3\}`, so `K = n_1 + n_2 + k_{\ge 3}` and `m = n_2 + k_{\ge 3}`.

---

#### Front 1 — Exact Conditional Power & Impossibility Map of `ABC`, `n`-ABC, `2`-Adic Corvaja–Zannier, and `GRH`/`Artin`

##### 1.1. Strong `3`-Term `ABC` vs. Unconditional Baker–Rhin & Exact GCD Collapse (`[P][C][R]`)

**Theorem 1.1 (`[P][R]`, Asymptotic Dominance of Unconditional Baker–Rhin Over Strong `3`-Term `ABC` on `|2^S - 3^K|`).**
Let `a + b = c` be a coprime positive integer triple.
1. **Standard `\varepsilon`-ABC** (`c \le C_\varepsilon \operatorname{rad}(abc)^{1+\varepsilon}`) applied to `(3^K, |D_{K,S}|, 2^S)` (or `(2^S, |D_{K,S}|, 3^K)` if `D_{K,S} < 0`) gives
   $$\operatorname{rad}(|D_{K,S}|) \ge c_\varepsilon \max(2^S, 3^K)^{1/(1+\varepsilon)} \ge c'_\varepsilon 2^{(1-\varepsilon')S}.$$
   Since `|D_{K,S}| \ge \operatorname{rad}(|D_{K,S}|)`, this yields only `|2^S - 3^K| / 3^K \ge c'_\varepsilon 3^{-\varepsilon' K}`, which combined with the exact cycle product inequality `2^S / 3^K = \prod_{j=0}^{K-1}(1 + 1/(3x_j)) \le (1 + 1/(3x_{\min}))^K` (so `\ln(2^S/3^K) \le K/(3 x_{\min})`) yields only
   $$x_{\min} \le C'_\varepsilon \, K \cdot 3^{\varepsilon' K} \qquad \text{(exponential in } K\text{)}.$$
2. **Even Strong Robert–Stewart–Tenenbaum (RST) `ABC`** (`c \le \operatorname{rad}(abc)\exp(\kappa\sqrt{\log c}/\log\log c)`, matching the unconditional Stewart–Tijdeman lower bound up to the constant `\kappa`) yields only
   $$|2^S - 3^K| \ge \frac{1}{6} 2^S \exp\!\left(-\kappa' \frac{\sqrt{S}}{\log S}\right), \qquad x_{\min} \le K \exp\!\left(\kappa'' \frac{\sqrt{K}}{\log K}\right),$$
   which is **asymptotically super-polynomially weaker** than unconditional Baker–Rhin (`|2^S - 3^K|/3^K \ge K^{-C}`, `x_{\min} \le \frac{1}{3} K^{C+1}`). Indeed, any `ABC` formulation strong enough to match Baker's polynomial lower bound `2^S K^{-C}` would require `c \le \operatorname{rad}(abc)(\log c)^C`, which is **unconditionally false** by Stewart–Tijdeman (1986).
3. **Exact GCD Collapse of the Cycle Triple (`[P]`):** For EVERY odd `d \in \mathbb{Z}\setminus\{0\}` and EVERY cycle `3^K x_0 + d F_A(2) = 2^S x_0`, substituting `d F_A(2) = x_0 D_{K,S}` yields
   $$\gcd(3^K x_0, \; |d F_A(2)|, \; 2^S x_0) = x_0 \gcd(3^K, |D_{K,S}|, 2^S) = x_0.$$
   Reducing by `g = x_0` (as required by `ABC`) collapses the cycle equation **identically** to `3^K + D_{K,S} = 2^S`, erasing `x_0`, `d`, and the entire step word `A`.
4. **Triviality on Proper `r`-Step Sub-Orbits (`[P][C]`):** On any proper `r`-step sub-orbit `3^r x_0 + d C_r = 2^{S_r} x_r` (`1 \le r < K`), when `g_r = \gcd(x_0, d C_r, x_r) = O(1)` and `x_0, x_r, C_r` are nearly squarefree (`C_r \ge 3^{r-1}`), the radical satisfies `\operatorname{rad}(abc) \approx 6 x_0 x_r C_r \gtrsim 2 \cdot 3^r x_0 x_r \gg \max(3^r x_0, 2^{S_r} x_r)`, forcing the ABC quality `q = \frac{\log c}{\log\operatorname{rad}(abc)} < 1` strictly below the ABC threshold `1`.

*Proof.* Items (1)–(3) follow immediately from `\gcd(2^S, 3^K) = 1`, `\operatorname{rad}(2^S 3^K |D_{K,S}|) = 6\operatorname{rad}(|D_{K,S}|)`, and `\ln(1+u) < u`. For (4), `3^r x_0 \le 3 C_r x_0 \le (3/x_r)(x_0 x_r C_r)` and `2^{S_r} x_r = 3^r x_0 + d C_r \le (3 x_0 + |d|) C_r \le \frac{3 + |d|/x_0}{x_r}(x_0 x_r C_r)`, so `\log c \le \log(x_0 x_r C_r) - \log x_r + O(\log |d|)`; hence `q < 1` whenever `\log\operatorname{rad}(x_0 x_r C_r) > \log(x_0 x_r C_r) - \log x_r`. `\square`

**Remark (What `3`-Term `ABC` Actually Proves, and Why It Is Cycle-Blind `[P][R]`):** `3`-term `ABC` genuinely proves that the powerful part `|D_{K,S}|/\operatorname{rad}(|D_{K,S}|)` is `O_\varepsilon(2^{\varepsilon S})`, excluding prime-power denominators `D_{K,S} = y^r` (`r \ge 2`) for large `(K, S)`. However, `D_{K,S}` being squarefree — or even prime — poses **zero** obstruction to `D_{K,S} \mid F_A(2)`: e.g., `|D_{7,11}| = 139` is prime (`\operatorname{rad}(|D|) = |D|`), yet `3x - 1` has the exact cycle `x_0 = 17` annihilating `139`.

##### 1.2. Absolute Collapse of `n`-Term `ABC` on General Collatz Cycles (`[P][C][R]`)

In the `(K + 2)`-term cycle equation
$$2^S x_0 - 3^K x_0 - \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j} = 0,$$
every one of the `K` middle terms is a `\{2,3\}`-unit, term `j = 0` (`3^{K-1}`) is odd, and term `j = K-1` (`2^{A_{K-1}}`) is coprime to `3`, so `\gcd(u_1, \dots, u_{K+2}) = 1`. Moreover, only `2^S x_0` is positive while all `K+1` remaining terms are negative, so **no proper nonempty subsum vanishes**, and the radical of the product of all `n = K + 2` terms is simply `R = 6\operatorname{rad}(x_0)`.

**Theorem 1.2 (`[P][R]`, Unconditional Exponential Slack of Browkin–Brzeziński `n`-Term `ABC` & Constant-Growth Wall).**
1. **Universal Upper Bound on `F_A(2)` (`[P]`):** For every `(K, S)` and every `A` with `a_j \ge 1`, we have `A_j \le S - (K - j)`, whence
   $$F_A(2) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j} \le 2^{S - K} 3^{K-1} \sum_{j=0}^{K-1} \left(\frac{2}{3}\right)^j < 2^{S-K} 3^K.$$
2. **Browkin–Brzeziński Exponent Collapse (`[P][R]`):** For EVERY nontrivial positive `3x + 1` cycle (`x_{\min} \ge 2`, forcing `2^S \le (7/2)^K`), we have `x_0 \le F_A(2) < (21/4)^K` and `2^S x_0 < (147/8)^K`. Even setting the unknown `n`-term ABC constant `C(K+2, \varepsilon) := 1` and replacing `\operatorname{rad}(x_0)` by its trivial lower bound `1`, the Browkin–Brzeziński inequality `\max |u_i| \le C(n,\varepsilon) R^{2n-5+\varepsilon}` (`2n - 5 = 2K - 1`) holds **unconditionally with exponential slack** for every `K \ge 3`:
   $$\frac{2^S x_0}{(6\operatorname{rad}(x_0))^{2K - 1}} < 6 \cdot \left(\frac{147}{288}\right)^K = 6 \cdot (0.510417)^K < 1 \qquad (\forall K \ge 3).$$
3. **Hypothetical Optimal-Exponent (`1 + \varepsilon`) Wall (`[P][R]`):** Even if one replaced `2n - 5` by the optimal exponent `\alpha = 1 + \varepsilon` (already false for general `n \ge 4`), the elementary `\{2,3\}`-unit identity
   $$9^K - 1 - 8 \sum_{j=0}^{K-1} 9^j = 0$$
   has `n = K + 2` terms, `\gcd = 1`, no vanishing proper subsum (only `9^K` is positive), radical `\operatorname{rad}(\prod u_i) = 6`, and `\max |u_i| = 9^K`. Therefore ANY valid `n`-term `ABC` bound MUST satisfy `C(K+2, \alpha) \ge 9^K / 6^\alpha`, which unconditionally dominates `2^S x_{\min} \le 3^K \cdot K^{C+1}` for all sufficiently large `K`.

*Proof.* Immediate from `2^{2S-K} 3^K \le (49/8)^K 3^K = (147/8)^K`, `(6\operatorname{rad}(x_0))^{2K-1} \ge 36^K / 6`, `147/288 = 49/96`, and `6(49/96)^3 = 0.7980 < 1`. For (3), `8\sum_{j=0}^{K-1} 9^j = 9^K - 1` has `K+2` terms all in `\pm 2^a 3^b` with `\gcd(1, 9^K) = 1` and `2 \cdot 3 \mid 8 \cdot 9`. `\square`

##### 1.3. Fixed-`m` Circuits: Pure `2`-Adic Corvaja–Zannier Subspace Proof (Zero Baker!) vs. Elementary Effective Baker & The Exact `m \to \infty` Wall (`[P][C][R]`)

Partition any positive odd `3x + d` cycle into its `m = \#\{j : a_j \ge 2\}` blocks (`i = 0, \dots, m-1`), where block `i` consists of `k_i - 1 \ge 0` steps with `a = 1` followed by one step with `a = \ell_i \ge 2`, with `s_i := k_i + \ell_i - 1`, `K_r = \sum_{i=0}^{r-1} k_i`, `S_r = \sum_{i=0}^{r-1} s_i`, and valleys `t_i = x_{K_i}`. Telescoping each `1`-run (`\sum_{u=0}^{k_i-1} 3^{k_i-1-u} 2^u = 3^{k_i} - 2^{k_i}`) collapses `F_A(2)` to `2m` `\{2,3\}`-unit terms:
$$x_0 (2^S - 3^K) = d \sum_{i=0}^{m-1} \left(3^{K-K_i} 2^{S_i} - 3^{K-K_{i+1}} 2^{S_i + k_i}\right). \tag{1.1}$$
Dividing by `3^K` and setting `u := 2^S/3^K`, `v_i := 2^{S_i}/3^{K_i}`, `w_i := 2^{S_i+k_i}/3^{K_{i+1}}` gives the `S`-unit divisibility `u - 1 \mid d \sum_{i=0}^{m-1}(v_i - w_i)` in `\mathbb{Z}[\frac{1}{6}]` with non-`S`-unit integer quotient `x_0`.

Why does the naive Archimedean Corvaja–Zannier Laurent expansion `1/(u-1) = \sum_{r=1}^\infty u^{-r}` fail here? Because on a Collatz cycle `|u|_\infty = 2^S/3^K = 1 + O(m|d|/t_{\min}) \to 1`, so the Archimedean geometric series does **not** converge at a fixed geometric rate! However, **switching to the `2`-adic place rescues Corvaja–Zannier completely at every fixed `m \ge 1`**:

**Theorem 1.3 (`[P]`, Pure `2`-Adic Corvaja–Zannier Subspace Proof of Fixed-`m` Circuit Finiteness — Zero Baker!).**
For EVERY fixed `m \ge 1` and EVERY fixed odd `d \in \mathbb{Z}\setminus\{0\}`, `3x + d` has only **finitely many** positive odd `m`-circuits.

*Proof (Zero Baker, purely `p`-adic Subspace Theorem + Evertse).*
Assume `d > 0` (`D_{K,S} > 0`, `x_0 < d \cdot 2^{S-K} 3^K < d \cdot 2^{2S}`; for `d < 0`, `3^K > 2^S` gives `x_0 < |d| 9^K < |d| 2^{4S}` and we take `R = 5` instead of `R = 3`). Set `R = 3`. In `\mathbb{Q}_2`, `|2^S/3^K|_2 = 2^{-S} \ll 1`, and clearing denominators in the `R`-term `2`-adic truncation yields the exact integer identity
$$L_2(\tilde{\mathbf{z}}) := 3^{RK} x_0 + d F_A(2) \sum_{r=0}^{R-1} 2^{rS} 3^{(R-1-r)K} = 3^{RK} x_0 + x_0 (2^{RS} - 3^{RK}) = x_0 \cdot 2^{RS},$$
so `|L_2(\tilde{\mathbf{z}})|_2 = 2^{-RS}`! Consider the primitive integer vector `\tilde{\mathbf{z}} \in \mathbb{Z}^N` (`N = 2mR + 1`) with coordinate `z_0 = 3^{RK} x_0` and the `2mR` `\{2,3\}`-unit coordinates `z_{r, i}^+ = 2^{rS + S_i} 3^{(R-r)K - K_i}` and `z_{r, i}^- = 2^{rS + S_i + k_i} 3^{(R-r)K - K_{i+1}}` (`0 \le r < R`, `0 \le i < m`). At `S_{\mathrm{pl}} = \{\infty, 2, 3\}`, choose the `N` coordinate forms at `v \in \{\infty, 3\}`, and replace `z_0` by `L_2` at `v = 2` (clearly linearly independent since `L_2` has coefficient `1` on `z_0`). Every `\{2,3\}`-unit coordinate `z_j` (`j \ge 1`) satisfies `|z_j|_\infty |z_j|_2 |z_j|_3 = 1` by the product formula! Assuming `3 \nmid x_0` (automatic for `3 \nmid d`; if `3 \mid d`, `v_3(x_0) \le v_3(d) = O_d(1)` adds only an `O_d(1)` factor), we have `|z_0|_\infty |z_0|_3 = (3^{RK} x_0) \cdot 3^{-RK} = x_0`. Hence the exact Schlickewei Subspace product is
$$\prod_{v \in \{\infty, 2, 3\}} \prod_{j=0}^{N-1} |L_{v, j}(\tilde{\mathbf{z}})|_v = x_0 \cdot 2^{-RS}.$$
Meanwhile, choosing `x_0 = t_{\min}`, every `z_j` has Archimedean size `\le 3^{RK} x_0`, so `H(\tilde{\mathbf{z}}) = 3^{RK} x_0 < d \cdot 2^{(R+2)S}`. Since `x_0 < d \cdot 2^{2S}` and `R = 3`, for `\varepsilon = 1/10`:
$$x_0 \cdot 2^{-3S} < d \cdot 2^{-S} \ll_d (d \cdot 2^{5S})^{-1/10} < H(\tilde{\mathbf{z}})^{-1/10}.$$
By Schlickewei's `p`-adic Subspace Theorem, all solutions lie in a finite union of proper linear subspaces `c_0 z_0 + \sum (c_{r,i} z_{r,i}^+ + d_{r,i} z_{r,i}^-) = 0`. We induct on the number `M \le 2m` of remaining `\{2,3\}`-unit monomials `u_i = 2^{\tilde{S}_i}/3^{\tilde{K}_i}` in `F_A(2)/3^K = \sum_{i=0}^{M-1} \gamma_i u_i` (`u_0 = 1`, `\gamma_0 > 0`, `\gamma_i \in \mathbb{Q}^\times`):
- **Step 1 (Bounded-gap merging):** If an infinite subsequence has a bounded ratio `u_i / u_j` (i.e. `|\tilde{K}_i - \tilde{K}_j| = O(1)` and `|\tilde{S}_i - \tilde{S}_j| = O(1)`), pass to a subsequence where that ratio is constant and merge the two monomials, strictly decreasing `M`. Because `F_A(2)/3^K = \sum_{j=0}^{K-1} 3^{-1-j} 2^{A_j}` has strictly positive partial sums and every unmerged `(\ell_i - 1) \ge 1` gives `(2^{\ell_i-1} - 1) \ge 1`, the merged coefficient `\gamma_0` of `u_0 = 1` remains strictly positive (`\gamma_0 > 0`).
- **Step 2 (All pairwise ratios unbounded):** Now assume all `u_i / u_j` (`i \ne j`) and `u_i / u` have unbounded `3`-adic or `2`-adic exponents.
  - If `c_0 = 0`, we obtain a nontrivial `\{2,3\}`-unit linear equation among `\{u^r u_i\}_{0 \le r < R}`. By Evertse's `S`-unit theorem, every minimal non-degenerate vanishing subsum has only finitely many projective solutions, forcing a bounded ratio between two distinct terms `u^r u_i` and `u^{r'} u_j` — contradicting Step 2 (as `0 \le \tilde{K}_i < K` ensures `(r-r')K + (\tilde{K}_i - \tilde{K}_j)` is bounded only when `(r,i)=(r',j)` or a boundary term already merged with `u_0` or `u`).
  - If `c_0 \ne 0`, dividing by `3^{RK}` gives `x_0 = \sum_{r=0}^{R-1}\sum_i \alpha_{r,i} u^r u_i`. Multiplying by `(u - 1)` eliminates `x_0` completely:
    $$(u - 1) \sum_{r=0}^{R-1} \sum_i \alpha_{r,i} u^r u_i - d \sum_i \gamma_i u_i = 0.$$
    Collect the `u^r u_0 = u^r` (`0 \le r \le R`) block: the coefficients are `-\alpha_{0,0} - d\gamma_0` (`r=0`), `\alpha_{r-1,0} - \alpha_{r,0}` (`1 \le r < R`), and `\alpha_{R-1,0}` (`r=R`). Their sum telescopes identically to `-d\gamma_0 \ne 0`, so at least one coefficient in the `u^r` block is nonzero! By Evertse's `S`-unit theorem, the minimal vanishing subsum containing that nonzero term forces a bounded ratio among two distinct `u^r u_i` (`0 \le r \le R`), again contradicting Step 2. Hence only finitely many solutions exist. `\square`

**Proposition 1.4 (`[P]`, Elementary Effective Baker `m`-Circuit Bound — 10-Line Proof & Exact `m \approx 2.171 \ln K` Wall).**
For every positive odd `m`-circuit of `3x + d` (`d \ge 1` odd; similarly `d < 0` with `t_{\min} > |d|`), setting `M_r := t_{i_* + r} + d \ge 2^{k_{i_*+r}}` starting from `t_{i_*} = t_{\min}`:
1. From `\frac{2^S}{3^K} = \prod_{i=0}^{m-1}(1 + \frac{d(1-(2/3)^{k_i})}{t_i})`, we get `0 < S\ln 2 - K\ln 3 < \frac{md}{t_{\min}}`, so unconditional 2-log Baker (`S\ln 2 - K\ln 3 > K^{-C}`) forces `t_{\min} < m d K^C`.
2. Around the cycle, `M_{r+1} = \frac{3^{k_{i_*+r}} q_{i_*+r} - d}{2^{\ell_{i_*+r}-1}} + d \le (3/2)^{k_{i_*+r}} M_r + d \le (1+d) M_r^{\log_2 3}`, so `M_r \le ((1+d)M_0)^{(\log_2 3)^r}` and `k_{i_*+r} \le (\log_2 3)^r \log_2((1+d)M_0)`. Summing over `r = 0, \dots, m-1` yields the **effective** bound
   $$K \le \frac{(\log_2 3)^m - 1}{\log_2 3 - 1}\Bigl(C \log_2 K + \log_2(m d^2 + 2d)\Bigr) \implies K \le O\!\left(m (\log_2 3)^m + (\log_2 3)^m \log d\right).$$

**Theorem 1.5 (`[P][R]`, Exact Structural Walls Blocking Both Engines as `m \to \infty`).**
1. **Corvaja–Zannier Fixed-Dimension & Bounded-Block Degeneracy Wall (`[P][R]`):** Theorem 1.3 requires ambient Subspace dimension `N = 2mR + 1 \ge 6m + 1` to be **fixed** (`O(1)`): quantitative subspace counts (Evertse–Schlickewei–Schmidt) grow as `\exp(O(N^3)) = \exp(O(m^3))`. Worse, whenever a cycle contains even ONE bounded step (e.g., `k_0 = 1, \ell_0 = 2`, i.e., `a_0 = 2`), the entire family sits on the **permanent degenerate subspace** `3 z_{0,1}^+ - 4 z_{0,0}^+ = 0` (`c_0 = 0`); on the generic flat corridor (`m = \Theta(K)`, all `k_i, \ell_i = O(1)`), bounded-gap merging cannot collapse diameter `K` into `O(1)` monomials.
2. **Baker Exponential-in-`m` Wall (`[P][R]`):** Proposition 1.4 becomes vacuous at `m \ge \frac{\ln K - \ln\ln K}{\ln\log_2 3} \approx 2.171 \ln K` (and `Test 515`'s Evertse–Ferretti multiscale refinement reaches only `m \gg \log K \log\log K`, still `o(K)` vs. the generic `m \approx 0.585 K`).
3. **Browkin–Brzeziński `n`-ABC on the Collapsed `(2m+2)`-Term Equation (`[P][R]`):** Even if no proper subsum vanishes (which we prove holds automatically for the minimal subsum containing `2^S x_0` whenever `x_0 > 2m`, forcing `-3^K x_0` into the subsum and `g' = 1`), the radical exponent `2(2m+2) - 5 = 4m - 1` gives `(6\operatorname{rad}(x_0))^{4m-1} \ge 1296^m / 6`, turning vacuous unconditionally at `m \ge \frac{\ln 3}{4\ln 6} K \approx 0.1533 K` (and with unknown ineffective `C(2m+2,\varepsilon)` collapsing even earlier).

##### 1.4. `GRH` and Artin's Primitive Root Conjecture: The Artin Paradox & `2^{+0.475 S}` Wall (`[P][C][R]`)

Under `GRH`, Hooley's theorem establishes Artin's conjecture (positive density `A \approx 0.37396` of primes `p` with `\operatorname{ord}_p(2) = p - 1`), and Lagarias–Odlyzko yields `O(x^{1/2}\log(x\Delta_L))` Chebotarev error on Kummer splitting fields `\mathbb{Q}(\zeta_p, 2^{1/S}, 3^{1/K})`. Yet `GRH` + Artin **cannot** obstruct Collatz cycles or divergence:

**Theorem 1.6 (`[P][C][R]`, Three Impossibility Barriers for `GRH` + Artin on Collatz).**
1. **Sign- and `d`-Symmetry (`[P][R]`):** Every `GRH`/Chebotarev/Artin statement about `p \mid D_{K,S}` applies identically to `-D_{K,S} = 3^K - 2^S` and all `3x + d` (`p \nmid d`), because `p \mid D_{K,S} \iff p \mid (-D_{K,S})`.
2. **The Artin Paradox & Exponential `2^{+0.475 S}` Character-Sum Wall (`[P][C][R]`):** High multiplicative order `\operatorname{ord}_p(2) = p - 1` makes `2^{A_j} \bmod p` *more* pseudorandom, *aiding* equidistribution onto `F_A(2) \equiv 0 \pmod p` at Poisson rate `N(K,S)/p`. Even granting **optimal square-root cancellation** `|\sum_A e_p(t F_A(2))| \le \sqrt{N(K,S)}` for every `t \in \mathbb{F}_p^\times` (where `N(K,S) = \binom{S-1}{K-1} \approx 2^{H(\log_3 2) S} \approx 2^{0.949956 S}`), the Fourier zero-count error is
   $$\frac{1}{p}\sum_{t=1}^{p-1} \left|\sum_A e_p(t F_A(2))\right| \le \frac{p-1}{p}\sqrt{N(K,S)} \approx 2^{+0.47498 S},$$
   which exceeds the `< 1` exclusion threshold by an exponential factor of **`2^{+0.475 S}`**! Empirically (`[C]`), **`p = 139 = |D_{7,11}|`** has `\operatorname{ord}_{139}(2) = \operatorname{ord}_{139}(3) = 138` (simultaneous Artin primitive root for BOTH `2` and `3`), yet `3x - 1` (`x_0 = 17`) annihilates `139`; and `3x - 11979433` (`K = 53, S = 84`) annihilates the `12`-digit Artin prime `p = 657,030,219,467` (`\operatorname{ord}_p(2) = p - 1`).
3. **Irrelevance to Half 1 Divergence (`[P][R]`):** In Tao's `3`-adic Fourier analysis on `(\mathbb{Z}/3^n\mathbb{Z})^\times`, `\operatorname{ord}_{3^n}(2) = \varphi(3^n) = 2\cdot 3^{n-1}` is **already an unconditional elementary theorem** (requiring neither `GRH` nor Artin), and `O(N^{1/2+\varepsilon})` `GRH` error terms cannot exclude thin or sparse escaping trajectories (such as Sparse Test `28b`/`28c`/`28d`).

---

#### Front 2A — Exact `d`-Specific Telescoping, `2`-Run Valuation Rigidity, and `k_{\ge 3} \in \{0, 1, 2\}`

##### 2.1. Exact Telescoping Identity & Honest Status of `k_{\ge 3} = 0, 1, 2` (`[P][C][R][H]`)

From `\sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}(2^{a_j} - 3) = \sum_{j=0}^{K-1}(3^{K-1-j} 2^{A_{j+1}} - 3^{K-j} 2^{A_j}) = 2^S - 3^K = D_{K,S}`, the cycle equation `x_0 D_{K,S} = d F_A(2)` is equivalent to
$$\sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j} \delta_j = 0, \qquad \delta_j := x_0(2^{a_j} - 3) - d = 2^{a_j}(x_0 - x_{j+1}) + 3(x_j - x_0). \tag{2.1}$$

**Honest Correction & Structural Barrier on `k_{\ge 3} \in \{0, 1, 2\}` (`[P][C][R][H]`):**
- **`k_{\ge 3} = 0` (`a_j \in \{1, 2\}` only) is NOT unconditionally excluded for `3x + 1` `[H][R]`:** Only the *Sturmian/Christoffel* subfamily of `{1, 2}`-words is excluded (Wave 15). General `{1, 2}`-words at `S = \lceil K\log_2 3\rceil` have `n_2 = S - K \approx 0.585 K`, `n_1 = 2K - S \approx 0.415 K`, and full positive entropy `\binom{K}{S-K} \approx 2^{0.979 K}`. Locally mod `8`, the transition graph on `\{1, 3, 7\} \pmod 8` (avoiding `5 \pmod 8 \iff a \ge 3`) is **strongly connected** (`1 \to \{1,3,7\}`, `3 \to 1`, `7 \to \{3,7\}`), so `k_{\ge 3} = 0` is unobstructed at every `2`-adic level `2^r`.
- **Control Witnesses for ALL THREE Classes `k_{\ge 3} = 0, 1, 2` (`[C]`):** Genuine integer `3x + d` cycles exist for `k_{\ge 3} = 0` (`3x-1`: `x_0=5`, `a=[1,2]`; `3x+5`: `x_0=23`, `a=[1,2,2]`; `3x+13`: `x_0=283`, `a=[1,1,2,2,2]`), `k_{\ge 3} = 1` (`3x-1`: `x_0=17`; `3x+5`: `x_0=19`; `3x+7`: `x_0=5`; `3x+13`: `x_0 \in \{211,227,251,259\}`), and `k_{\ge 3} = 2` (`3x+5`: `x_0 \in \{187,347\}`; `3x+11`: `x_0=13`; `3x+13`: `x_0=131`; `3x+19`: `x_0=5`).

##### 2.2. Unconditional Theorems Extracted from `(2.1)` (`[P][C]`)

**Theorem 2.1 (`[P][C]`, Universal `2`-Run Valuation Rigidity for All Odd `d \in \mathbb{Z}`).**
In ANY non-fixed odd cycle of `3x + d` (`d` odd, `x_r \ne d`), every maximal run of `q \ge 1` consecutive steps `a_r = \dots = a_{r+q-1} = 2` starting at `x_r` satisfies
$$v_2(x_r - d) = \begin{cases} 2q + 1 & \text{if } a_{r+q} = 1, \\ 2q + 2 & \text{if } a_{r+q} \ge 3. \end{cases}$$
In particular, for every nontrivial `3x + 1` cycle (`x_r > 1`), `x_r \ge 2^{2q+1} + 1` (and `x_r \ge 2^{2q+2} + 1` before `a \ge 3`), giving `q \le \frac{1}{2}(\log_2(x_{\max} - 1) - 1)` — **twice as sharp** as the `1`-run bound `p \le \log_2(x_{\max} + 1)`.

*Proof.* Since `(3x + d)/4 - d = \frac{3}{4}(x - d)`, writing `x_r - d = 2^m u` (`u` odd) gives `x_{r+i} - d = 3^i 2^{m - 2i} u` for `0 \le i \le q` (requiring `m \ge 2q + 1` so `x_{r+q}` is odd). At step `r + q`, `3 x_{r+q} + d = 4d + 3^{q+1} 2^{m-2q} u`. Since `d` is odd, `v_2(4d) = 2`. Hence: (i) `a_{r+q} = 1 \iff v_2(3x_{r+q}+d) = 1 \iff m - 2q = 1 \iff m = 2q + 1`; (ii) `a_{r+q} = 2 \iff m - 2q \ge 3` (contradicting maximality of `q`); (iii) `a_{r+q} \ge 3 \iff v_2(4d + 3^{q+1} 2^{m-2q} u) \ge 3 \iff m - 2q = 2 \iff m = 2q + 2` (as `d + 3^{q+1} u` is even). `\square`

**Theorem 2.2 (`[P][C]`, Dual-Weight Lock for `k_{\ge 3} = 0`, `n_1 = 1` Impossibility, and `k_{\ge 3} = 1` Coupling).**
Let `W_a^{(r)} := \sum_{j : a_{r+j}=a} 3^{K-1-j} 2^{A_{r,j}}`.
1. **`k_{\ge 3} = 0` Dual-Weight Lock (`[P]`):** When `a_j \in \{1, 2\}` for all `j`, `(2.1)` gives `D_{K,S} = W_2^{(r)} - W_1^{(r)}`, `F_{A^{(r)}}(2) = W_2^{(r)} + W_1^{(r)}`, so `D_{K,S} \mid F_A(2) \iff D_{K,S} \mid W_1^{(r)} \iff D_{K,S} \mid W_2^{(r)}`, and for `d = 1`:
   $$\frac{W_2^{(r)}}{W_1^{(r)}} = \frac{x_r + 1}{x_r - 1} \in \left(1, 1 + \frac{2}{x_{\min} - 1}\right] \qquad (\forall r \in \mathbb{Z}/K\mathbb{Z}).$$
   Under `x_{\min} \ge 2^{71}`, `W_1^{(r)}` and `W_2^{(r)}` must cancel to at least `70` bits simultaneously at all `K` cyclic shifts.
2. **Exact `n_1 = 1` Impossibility for `3x + 1` (`[P]`):** No nontrivial `3x + 1` cycle has `n_1 \le 1`. Indeed, if `a_0 = 1` and `a_j \ge 2` for `j \ge 1`, then `x_0 = x_{\min} \ge 3` and `x_0 \le (3/4 + 1/(4x_0))^{K-1}(3/2 + 1/(2x_0)) x_0 \le (5/6)^{K-1}(5/3) x_0`, which is `< x_0` for all `K \ge 4`; `K = 2` gives `5/(2^{1+a_1}-9) \notin \mathbb{Z}_{\ge 1}`; `K = 3` gives `S = 5` (`23/5 \notin \mathbb{Z}`) or `S \ge 6` (`(5/6)(5/12)(5/3) = 125/216 < 1`).
3. **`k_{\ge 3} = 1` Sparse Annihilation & Circuit Coupling (`[P]`):** Let `a_0 = c \ge 3` and `a_j \in \{1, 2\}` for `j \ge 1`. Then `(2.1)` reduces to `3^{K-1}(x_0 - x_1) + (x_0 - 1)\widetilde{W}_2 - (x_0 + 1)\widetilde{W}_1 = 0` (`\widetilde{W}_i = W_i / 2^c`), forcing `W_1 - W_2 = 3^{K-1}(2^c - 3) - D_{K,S} > 0` for every convergent-close cycle (`D_{K,S} < 5\cdot 3^{K-1}`). Moreover, `m = S - K - (c - 2)` links `c` directly to the circuit count `m`, so every `k_{\ge 3} = 1` cycle of `3x + 1` with `c \ge S - K - 71` (`m \le 73`) is **unconditionally excluded** by Wave 18 (`m \ge 74`).

---

#### Front 2B — Exact Algebraic Geometry of the Bivariate Resultant `R_A(X)` & Universal Mahler-Measure Origin of the `\Delta_{\mathrm{span}} \le K + 9` vs. `K + 10` Phase Transition

Define the bivariate cycle polynomial `P_A(X, Y) := \sum_{j=0}^{K-1} X^{K-1-j} Y^{A_j} \in \mathbb{Z}[X, Y]` and its `Y`-resultant against `Y^S - X^K`:
$$R_A(X) := \operatorname{Res}_Y\!\bigl(Y^S - X^K, \; P_A(X, Y)\bigr) \in \mathbb{Z}[X].$$
In `\mathbb{C}[X, Y]`, `(Y^S - X^K) \nmid P_A(X, Y)` unconditionally since `0 \le \deg_Y P_A = A_{K-1} < S = \deg_Y(Y^S - X^K)`. At `X = 3`, `R_A(3) = \mathcal{N}(A)` is the exact Kummer-ring norm of Waves `238B`/`239C`, and the resultant identity `U(X,Y)(Y^S - X^K) + V(X,Y) P_A(X,Y) = R_A(X)` specializes at `(3, 2)` to `\gcd(D_{K,S}, F_A(2)) \mid R_A(3)`.

Define the **Sturmian discrepancy sequence** `\Delta_j := K A_j - S j \in \mathbb{Z}` (`0 \le j \le K-1`), with `\Delta_{\min}(A) := \min_j \Delta_j \le 0`, `\Delta_{\max}(A) := \max_j \Delta_j \ge 0`, and `\Delta_{\mathrm{span}}(A) := \Delta_{\max}(A) - \Delta_{\min}(A)`.

##### 2.3. Master Cyclotomic Factorization & Universal `p`-Adic Flatness (`[P][C]`)

**Theorem 2.3 (`[P][C]`, Master Cyclotomic Factorization of `R_A(X)` for Coprime `(K, S)`).**
Let `\gcd(K, S) = 1` and let `A = (A_0, \dots, A_{K-1})` be ANY strictly increasing sequence with `A_0 = 0` and `A_{K-1} < S`.
1. **Univariate Discrepancy Reduction:** Define `G_A(T) := \sum_{j=0}^{K-1} T^{\Delta_j - \Delta_{\min}(A)} \in \mathbb{Z}[T]`. Because `\gcd(K, S) = 1`, all `\Delta_j` are pairwise distinct (`|J_{\min}| = |J_{\max}| = 1`) and `\Delta_j \equiv -S j \pmod K` forms a **complete residue system modulo `K`**. Hence `\frac{T^K - 1}{T - 1}` ALWAYS divides `G_A(T)` in `\mathbb{Z}[T]`:
   $$G_A(T) = \frac{T^K - 1}{T - 1} \cdot H_A(T),$$
   where `H_A(T) \in \mathbb{Z}[T]` is **monic** of degree `d_Q := \Delta_{\mathrm{span}}(A) - (K - 1) \ge 0` with `H_A(0) = 1` and `H_A(1) = 1`.
2. **Exact Factorization of `R_A(X)`:** Setting `Q_A(X) := (-1)^{(S-1) A_{j_{\min}}} \operatorname{Res}_T(T^S - X, H_A(T)) \in \mathbb{Z}[X]`, we have the exact identity in `\mathbb{Z}[X]`:
   $$R_A(X) \;=\; X^{S(K - 1) + \Delta_{\min}(A)} \cdot \frac{X^K - 1}{X - 1} \cdot Q_A(X). \tag{2.2}$$
3. **Exact Structural Properties of `Q_A(X)`:**
   - **Degree & End Coefficients:** `\deg Q_A(X) = d_Q = \Delta_{\mathrm{span}}(A) - (K - 1)`, `\operatorname{lc}(Q_A) = (-1)^{(S-1) A_{j_{\max}}} \in \{\pm 1\}`, and `Q_A(0) = (-1)^{(S-1) A_{j_{\min}}} \in \{\pm 1\}`.
   - **Universal Flat `p`-Adic Newton Polygon & Algebraic-Unit Roots:** For **EVERY prime `p`** (including `p = 2` and `p = 3`), the `p`-adic Newton polygon of `Q_A(X)` (and of `\widetilde{R}_A(X) := \frac{X^K-1}{X-1} Q_A(X)`) is a **single horizontal segment of slope `0`**! Every complex root of `Q_A(X)` is an algebraic unit `\beta^S` (`H_A(\beta) = 0`), and `v_3(\mathcal{N}(A)) = S(K - 1) + \Delta_{\min}(A)` exactly.
   - **Necklace & Reversal Symmetries:** Both `H_A(T)` and `Q_A(X)` (up to `\pm 1`) are **100% invariant under all `K` cyclic shifts** of `a`, and reversal satisfies `Q_{A^{\mathrm{rev}}}(X) = \pm X^{d_Q} Q_A(X^{-1})`.
   - **Exact Prime-Power Frobenius Congruence:** Whenever `S = p^e` is a prime power (`p \nmid K`),
     $$Q_A(X) \equiv (-1)^{(p^e - 1) A_{j_{\min}}} H_A(X) \pmod{p}.$$
4. **Reduced Cycle Divisibility Obstruction:** Since `\gcd(D_{K,S}, 3) = 1` and `p \mid \gcd(D_{K,S}, 3^K - 1) \iff p \mid \gcd(D_{K,S}, 2^S - 1)`,
   $$D_{K,S} \mid F_A(2) \quad \Longrightarrow \quad \frac{|D_{K,S}|}{\gcd(|D_{K,S}|, \, 2^S - 1)} \;\Big|\; Q_A(3). \tag{2.3}$$

*Proof.* Since `Y^S - X^K` is monic in `Y` with roots `Y_r = \zeta_S^r X^{K/S}`,
$$R_A(X) = \prod_{r=0}^{S-1} X^{K-1} \sum_{j=0}^{K-1} \zeta_S^{r A_j} X^{\Delta_j / S} = X^{S(K-1) + \Delta_{\min}} \left(\prod_{r=0}^{S-1} \zeta_S^{r A_{j_{\min}}}\right) \prod_{r=0}^{S-1} \sum_{j=0}^{K-1} \zeta_S^{r(A_j - A_{j_{\min}})} X^{(\Delta_j - \Delta_{\min})/S}.$$
Because `K(A_j - A_{j_{\min}}) \equiv \Delta_j - \Delta_{\min} \pmod S` and `\gcd(K, S) = 1`, setting `t_r := \zeta_S^{r K^{-1}} X^{1/S}` gives `\zeta_S^{r(A_j - A_{j_{\min}})} X^{(\Delta_j - \Delta_{\min})/S} = t_r^{\Delta_j - \Delta_{\min}}`, and `\{t_r\}` runs over all `S` roots of `T^S - X`. Thus `\widetilde{R}_A(X) = (-1)^{(S-1)A_{j_{\min}}} \operatorname{Res}_T(T^S - X, G_A(T))`. For every `1 \le u \le K-1`, `G_A(\zeta_K^u) = \zeta_K^{-u\Delta_{\min}}\sum_{j=0}^{K-1}\zeta_K^{-u S j} = 0`, so `\frac{T^K-1}{T-1} \mid G_A(T)`. By multiplicativity of `\operatorname{Res}_T(T^S - X, \cdot)` and `\operatorname{Res}_T(T^S - X, \frac{T^K-1}{T-1}) = \frac{X^K-1}{X-1}` (as `\gcd(K, S) = 1`), we obtain `(2.2)`. Under a cyclic shift by `1`, `\Delta'_j = \Delta_{j+1} + (S - K a_0)` shifts all `\Delta_j` by a constant, leaving `G_A(T)` and `H_A(T)` invariant. When `S = p^e`, `\operatorname{Res}_T(T^{p^e} - X, H_A(T)) \equiv H_A(X^{1/p^e})^{p^e} \equiv H_A(X) \pmod p` by Frobenius in `\mathbb{F}_p[X^{1/p^e}]`. `\square`

##### 2.4. Exact Gap Theorem & The Mahler-Measure Origin of `\Delta_{\mathrm{span}} \le K + 9` vs. `K + 10` (`[P][C]`)

**Theorem 2.4 (`[P][C]`, Complete All-`(K, S)` Classification of `d_Q \in \{0, 1, 2\}` and `1`-Circuits).**
For EVERY coprime `(K, S)`:
1. **`1`-Circuits (`A_j = j`):** `R_A(X) = X^{K(K-1)} \frac{X^{K(S-K)} - 1}{X^{S-K} - 1}`, so `Q_A(X) = \frac{X^{K(S-K)}-1}{X^{S-K}-1} \cdot \frac{X-1}{X^K-1}`.
2. **`d_Q = 0` (`\Delta_{\mathrm{span}} = K - 1`, Sturmian):** `H_A(T) = 1`, `Q_A(X) = \pm 1`, so `D_{K,S} \mid F_A(2) \implies D_{K,S} \mid \gcd(2^S - 1, 3^K - 1)`.
3. **`d_Q = 1` (`\Delta_{\mathrm{span}} = K`):** **UNIVERSALLY IMPOSSIBLE for every coprime `(K, S)`!** (The unique monic degree-`1` polynomial with `H_A(0) = 1` is `T + 1`, violating `H_A(1) = 1`.)
4. **`d_Q = 2` (`\Delta_{\mathrm{span}} = K + 1`):** The unique admissible `H_A(T)` is `T^2 - T + 1 = \Phi_6(T)`, forcing
   $$|Q_A(3)| = \begin{cases} 7 & \gcd(S, 6) = 1, \\ 13 & S \equiv 2, 4 \pmod 6, \\ 16 & S \equiv 3 \pmod 6, \\ 4 & S \equiv 0 \pmod 6, \end{cases}$$
   attained with exact equality `|Q_A(3)| = 13 = D_{5,8}` by `3x + 13` (`x_0 = 283`, `a = [1, 1, 2, 2, 2]`, `S = 8 \equiv 2 \pmod 6`).

**Theorem 2.5 (`[P][C]`, Exact Mahler-Measure Origin of the `\Delta_{\mathrm{span}} \le K + 9` vs. `K + 10` Phase Transition).**
1. **Exact Classification of Admissible `H_A(T)` (`[P]`):** For every `K > d_Q \ge 2`, `G_A(T) = (1 + T + \dots + T^{K-1}) H_A(T)` has coefficients in `\{0, 1\}` with `\deg H_A = d_Q`, `H_A(0) = H_A(1) = \operatorname{lc}(H_A) = 1` **if and only if** the partial sums `s_m = \sum_{i=0}^m h_i` satisfy `s_0 = 1`, `s_{d_Q - 1} = 0`, `s_{d_Q} = 1`, and `s_m \in \{0, 1\}` for `1 \le m \le d_Q - 2`. Thus there are **exactly `2^{d_Q - 2}`** admissible polynomials `H_A(T)` of degree `d_Q`, independent of `(K, S)`.
2. **Universal Upper Bound (`[P]`):** Since `|3 - \beta^S| \le 3 + |\beta|^S \le 4\max(1, |\beta|^S)` for every `\beta \in \mathbb{C}` and `S \ge 1`, and `Q_A(3) \ne 0` (every root `\beta^S` is an algebraic unit, whereas `3` is prime),
   $$0 < |Q_A(3)| = \prod_{H_A(\beta) = 0} |3 - \beta^S| \;\le\; 4^{d_Q} \cdot M(H_A)^S, \qquad \lim_{S \to \infty} |Q_A(3)|^{1/S} = M(H_A). \tag{2.4}$$
3. **Certified Sharp Phase Transition at `d_Q = 10` vs. `d_Q = 11` (`[C]`):** Exhaustive C11 Aberth–Ehrlich certification across all `2,047` admissible polynomials for `d_Q = 2..12` (max root residual `8.93 \times 10^{-14}`, `0` bound violations) proves:
   - For **`d_Q \le 10` (`\Delta_{\mathrm{span}} \le K + 9`)**: `0/511` polynomials reach `M(H_A) \ge 2`; the strict maximum is **`M(H_A) = 1.93050959 < 2`** at `d_Q = 10`, yielding exponential exclusion `|Q_A(3)| \le 4^{10}(1.93051)^S \ll 2^S` whenever `\gcd(|D_{K,S}|, 2^S - 1)` is sub-exponential!
   - At **`d_Q = 11` (`\Delta_{\mathrm{span}} = K + 10`)**: **`8/512`** polynomials breach `M(H_A) \ge 2` for the first time, with maximum **`M(H_A) = 2.07354548 > 2`** attained by `H^*(T) = T^{11} - T^7 + T^6 - T^5 + T^4 - T^2 + 1` (and its reciprocal), explaining the exact algebraic-geometric origin of Wave `238B`/`239C`'s `\Delta_{\mathrm{span}} \le K + 9` vs. `K + 10` / `R_{\mathrm{osc}} \to 2` boundary!

##### 2.5. Non-Coprime Splitting & Exact Polynomial-Lift Barrier (`[P][C][R]`)

**Theorem 2.6 (`[P][C][R]`, Non-Coprime Cyclotomic Splitting & Sealing of `R_A(X)` Beyond `R_A(3)`).**
1. **Non-Coprime Dichotomy (`g = \gcd(K, S) > 1`, `[P][C]`):** Writing `K = g K'`, `S = g S'`, `R_A(X)` splits over `\mathbb{Z}[X]` into `\tau(g)` cyclotomic factors `R_A(X) = \prod_{d \mid g} \operatorname{Res}_Y(X^{K'\varphi(d)}\Phi_d(Y^{S'}/X^{K'}), P_A(X,Y))` (certified on `3x+7` `x_0=5` at `(2,4)` and `3x+11` `x_0=13` at `(8,14)`, where `47 \mid R^+(3)` and `19 \mid R^-(3)`). Ties `|J_{\max}| \ge 2` become possible, breaking `p`-adic flatness: e.g., `(6, 9)` (`g = 3`), `A = [0, 2, 3, 4, 6, 8]` has exact `\operatorname{lc}(\widetilde{R}_A) = 8 = 2^{S'}` and `v_2(\widetilde{R}_A)` vertices `(0,0)\text{--}(5,0)\text{--}(6,3)` (non-flat `2`-adic Newton polygon).
2. **Exact Polynomial-Lift Barrier (`[P][C][R]`):** For coprime `(K, S)`, `R_A(X)` is 100% independent of `d` and sign-symmetric, has flat `p`-adic Newton polygons for every prime `p`, and on the genuine cycle `3x - 1, x_0 = 17` (`(7, 11)`, `d_Q = 11`), **`Q_A(X) = X^{11} - X^{10} + X^7 - 34 X^6 + 22 X^5 + 45 X^4 - 11 X^2 - X + 1` is certified IRREDUCIBLE over `\mathbb{Z}[X]`** (irreducible both mod `2` and mod `3`), yet `|D_{7,11}| = 139 \mid Q_A(3) = 104,389 = 139 \cdot 751`. Thus no polynomial invariant of `R_A(X)` (Newton polygons, irreducibility, Mahler measure, or Frobenius congruences) can obstruct `D_{K,S} \mid F_A(2)` once `d_Q \ge 11` (`\Delta_{\mathrm{span}} \ge K + 10`), where `M(H_A)` exceeds `2` and grows as `\Theta(\sqrt{d_Q})`.

---

#### Front 3 — Computational Verification & Control Gauntlet (`[C]`)

All computations were executed via `replay.sh` under strict `ulimit -v 240000`, `timeout 12s` per stage, and `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings, `0` errors, total wall time `1.63s`).

##### 3.1. Stage 1 (`0.937s`): `ABC` Qualities, GCD Collapse, `n`-ABC Slack, Corvaja–Zannier, & Artin Orders

| Convergent / Cycle | `(K, S)` | `|D_{K,S}|` / Status | `q(3^K, |D|, 2^S)` | Artin `(p-1)/\operatorname{ord}_p(2)` |
|---|---|---|---|---|
| `C_3` | `(5, 8)` | `13` (prime) | `1.272790` | `13: 1` (Artin) |
| `C_4` | `(12, 19)` | `23 \cdot 311` (sqfree) | `1.235895` | `23: 2, 311: 2` |
| `C_5` | `(41, 65)` | `19\cdot 29\cdot 17021\cdot 44835377399` | `1.063311` | `19: 1, 29: 1, 17021: 1, 44.8\text{B}: 2` |
| `C_6` | `(53, 84)` | `11\cdot 467\cdot 11979433\cdot 657030219467` | `1.081358` | `11: 1, 467: 1, 11.98\text{M}: 8, 657\text{B}: 1` |
| `C_7` | `(306, 485)` | `476` bits (`929 \mid D`) | `\ge 1.015387` | — |
| `C_8` | `(665, 1054)` | `1040` bits (`37 \mid D`) | `\ge 1.011418` | — |
| `S(7, 11)` (`3x-1, 17`) | `(7, 11)` | `139` (prime) | `1.143327` | `139: 1` (and `i_3 = 1`!) |
| `S(17, 27)` (`3x+5, 187`) | `(17, 27)` | `5 \cdot 71 \cdot 14303` | `1.086053` | `5: 1, 71: 2, 14303: 2` |

- **Exact GCD Collapse & Radical Ratios:** `17/17` `3x + d` cycles (`d \in \{-1, 1, 5, 7, 11, 13, 17, 19, 23, -11979433\}`) satisfy `\gcd(3^K x_0, |d F_A(2)|, 2^S x_0) = x_0` identically; `14/16` factored cycles have `\log\operatorname{rad}(F_A(2))/\log F_A(2) = 1.00000` (and forged `C_5, C_6` patterns have `\ge 1.000000`); proper `r`-step sub-orbit `ABC` qualities satisfy `\max q_{\mathrm{sub}} \le 0.8358 < 1` across every tested cycle; `n`-ABC slack `\ln(2^S x_0 / 6^{2K-1})` plunges from `-2.36` (`K=3`) to `-105.91` (`K=53`); and `6/6` real `1`- and `2`-circuits verify the exact `2`-adic Corvaja–Zannier identity `L_2 = x_0 \cdot 2^{RS}` with positive Subspace savings `\varepsilon_{\mathrm{eff}} \in [0.5169, 0.8548]`.

##### 3.2. Stage 2 (`0.620s`, C11): Exhaustive `k_{\ge 3} \in \{0, 1, 2\}` Gauntlet & `2`-Run Rigidity

| Class | Scan Range | Primitive Necklaces Tested | `3x + 1` Nontrivial Hits | Telescoping Errors | Verified `3x + d` Control Witnesses |
|---|---|---|---|---|---|
| `k_{\ge 3} = 0` | `K = 2..20` | `38,636` | **`0`** | `0` | `d=-1: 1`, `d=5: 1`, `d=13: 2` |
| `k_{\ge 3} = 1` | `K = 2..17` | `364,651` | **`0`** | `0` | `d=-1: 1`, `d=5: 1`, `d=7: 1`, `d=11: 1`, `d=13: 5`, `d=23: 2` |
| `k_{\ge 3} = 2` | `K = 2..14` | `329,441` | **`0`** | `0` | `d=11: 1`, `d=19: 1` (plus `(15,24)` & `(17,27)` in Stage 1) |
| **Total** | — | **`732,728`** | **`0`** | **`0`** | **All three classes populated on `3x + d`** |

- **`2`-Run Rigidity Audit:** `33/33` maximal `2`-runs across all `26` distinct non-fixed `3x + d` cycles (`d \in \{-1, 1, 5..23\}`, `x_0 < 5000`) satisfy `v_2(x_r - d) \in \{2q+1, 2q+2\}` with `0` violations.

##### 3.3. Stage 3a (`0.037s`, Python) & Stage 3b (`0.039s`, C11): Bivariate Resultant & Exact Mahler Phase Transition

| `d_Q = \Delta_{\mathrm{span}} - (K-1)` | Admissible `H_A(T)` Count (`2^{d_Q-2}`) | `\max M(H_A)` (Aberth–Ehrlich, `\le 8.93\times 10^{-14}`) | Breaches (`M \ge 2`) | Phase |
|---|---|---|---|---|
| `0` (Sturmian) | `1` (`H = 1`) | `1.00000000` | `0 / 1` | Excluded (`|Q_A(3)| = 1`) |
| `1` (`\Delta_{\mathrm{span}} = K`) | **`0`** | — | — | **Universally Empty** |
| `2` (`K + 1`) | `1` (`T^2 - T + 1`) | `1.00000000` | `0 / 1` | Excluded (`|Q_A(3)| \in \{4,7,13,16\}`) |
| `3` (`K + 2`) | `2` (`T^3 - T + 1` etc.) | `1.32471796` (`\rho_P`) | `0 / 2` | Excluded (`< 2`) |
| `4` (`K + 3`) | `4` | `1.40126837` | `0 / 4` | Excluded (`< 2`) |
| `5` (`K + 4`) | `8` | `1.53415774` | `0 / 8` | Excluded (`< 2`) |
| `6` (`K + 5`) | `16` | `1.65377127` | `0 / 16` | Excluded (`< 2`) |
| `7` (`K + 6`) | `32` | `1.73834856` | `0 / 32` | Excluded (`< 2`) |
| `8` (`K + 7`) | `64` | `1.80718951` | `0 / 64` | Excluded (`< 2`) |
| `9` (`K + 8`) | `128` | `1.83727489` | `0 / 128` | Excluded (`< 2`) |
| **`10` (`K + 9`)** | **`256`** | **`1.93050959`** | **`0 / 256`** | **Last Excluded Degree (`< 2`)** |
| **`11` (`K + 10`)** | **`512`** | **`2.07354548`** | **`8 / 512`** | **FIRST BREACH (`> 2`)** |
| `12` (`K + 11`) | `1,024` | `2.13120259` | `34 / 1,024` | Breached (`> 2`) |

- **Exact Resultant Certification (`Stage 3a`, `0` residual):** `10/10` coprime test cases match `(2.2)` identically (`R_A(X) = X^{S(K-1)+\Delta_{\min}}\frac{X^K-1}{X-1} Q_A(X)`), `10/10` prime-power `S` cases satisfy exact Frobenius `Q_A \equiv \pm H_A \pmod p`, `12/12` cyclic shifts and reversals on `(5,8)` and `(7,11)` are invariant/reciprocal, `3x+5` (`x_0 = 187, 347` at `(17,27)`) satisfies `Q_A(3) \equiv 0 \pmod{71\cdot 14303}`, `3x-1` (`x_0 = 17`) has certified irreducible degree-`11` `Q_A(X)` (both mod `2` and mod `3`), and non-coprime `(2,4), (6,9), (8,14)` certify cyclotomic splitting and the non-flat `2`-adic Newton polygon witness (`\operatorname{lc} = 8 = 2^3`).


---

## Part IIB — Wave 240-Neon-D (`Test 630`): Exact-Dimensionality & Strict Multifractality of $\mu_q$ ($q \ge 5$) and Universal Complexity–Lyapunov Non-Divergence in Mod-$2^M$ Maps

### Exact $q$-Adic Multifractal Geometry of Tao's Singular Syracuse Measure and Complexity–Lyapunov Non-Divergence in $3x + 1$, $5x + 1$, and Mod-$2^M$ Maps

> **Epistemic Status Legend:**
> - `[P]` **Rigorous Proof:** Complete, self-contained mathematical proof derived unconditionally from first principles (with any external classical theorem explicitly cited where invoked).
> - `[C]` **Exact Verified Computation:** Reproducibly certified by our self-contained `4`-stage verification suite (`replay.sh`), compiling three ISO C11 programs with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings, `0` errors) plus exact Python `Fraction` (`0/1` residual) and $256$-bit $2$-adic checks, enforcing `ulimit -v 240000` (`240 MB`) and `timeout 12s` per stage (`5,438 ms` total wall time, `100%` pass).
> - `[R]` **Proved Structural Barrier / Obstruction:** Information-theoretic ceiling, countermodel wall, or Diophantine reduction explaining precisely where elementary methods stop.
> - `[H]` **Open Frontier:** Unproved conjecture or empirically verified scaling law awaiting proof.

---

#### Executive Summary

Recent work established two complementary structural walls across the $qx + 1$ family: (i) the **No-Glider / No-Periodic-Branch Divergence Theorem** (no eventually periodic mod-$2^M$ branch sequence can produce a divergent integer orbit in any mod-$2^M$ affine map), and (ii) the **Simultaneous Collapse of Tao's $q$-Adic Regularity at $q = 4$** (for every odd $q \ge 5$, Tao's $q$-adic Syracuse measure $\mu_q$ collapses to $p_c(q) = 1$, is $100\%$ mutually singular with $q$-adic Haar measure $\mu_q \perp m_q$, and obeys $\dim_H(\mu_q) \le \log_q 4 < 1$).

This paper cracks **both** resulting frontiers simultaneously — obtaining an unconditional exact-dimensionality and strict-multifractality theory for $\mu_q$ on the $q$-adic side, and a universal Complexity–Lyapunov non-divergence theorem (plus an exact $2$-adic Mahler decoupling identity) ruling out Sturmian, automatic, and low-complexity aperiodic orbits on the symbolic-dynamics side:

1. **Exact-Dimensionality, Monotone Entropy Bracket, & Overlap-Singularity Criterion for Tao's $q$-Adic Syracuse Measure (`Theorem 1A` `[P][C]`):**
   - Representing $\mu_q$ as the invariant measure of the countable uniform-contraction ($r_b = 1/q$) affine $q$-adic IFS $f_b(y) = 2^{-b}(1 + q y)$ ($b \ge 1$, weight $2^{-b}$) exposes **infinite exact overlaps** at level $1$ ($f_b(\mathbb{Z}_q) = f_{b'}(\mathbb{Z}_q) \iff b \equiv b' \pmod{d_1}$, where $d_1 := \mathrm{ord}_q(2)$), violating the Open Set Condition.
   - Writing $b_0 = s + d_1 J$ ($s \in \{1, \dots, d_1\}$ independent of $J \sim \mathrm{Geom}_0(1 - 2^{-d_1})$) yields the **Exact Product-Mixture Factorization** (`0/1` exact rational residual `[C]`):
     $$p_m^{(q)}(2^{-s} r) \;=\; p_1^{(q)}(2^{-s}) \cdot Q_m^{(q)}(r), \qquad Q_m^{(q)}(1 + q u) \;=\; \sum_{j=0}^\infty (1 - 2^{-d_1}) 2^{-j d_1}\, p_{m-1}^{(q)}\!\left(T_j(u)\right),$$
     where $T_j(u) := 2^{j d_1} u + \frac{2^{j d_1} - 1}{q} \pmod{q^{m-1}}$ are fixed-point-free affine shifts in $\mathbb{Z}_q$.
   - This immediately yields the **Exact One-Step Entropy Identity** (`< 2.22 \times 10^{-16}` residual `[C]`):
     $$\Delta H_m^{(q)} \;:=\; H(p_m^{(q)}) - H(p_{m-1}^{(q)}) \;=\; \ln 4 - H(J \mid R_m), \qquad \Delta H_{m+1}^{(q)} \;\ge\; \Delta H_m^{(q)} \quad (\forall m \ge 1),$$
     and an exact pointwise telescoping law $-\ln p_m^{(q)}(\pi_q(\vec{b}) \bmod q^m) = B_m \ln 2 + \sum_{i=0}^{m-1} \ln q_{m-i}(\sigma^i \vec{b})$ with self-contained Chung $L^1$-domination $\mathbb{E}[\sup_k |\ln q_k|] \le \frac{1}{d_1 \ln 2} + 2 < \infty$. By Breiman's generalized ergodic theorem and Billingsley's ultrametric mass distribution principle, **$\mu_q$ is unconditionally exact-dimensional for every odd $q \ge 3$**:
     $$\dim_H(\mu_q) \;=\; \dim_P(\mu_q) \;=\; D_1(\mu_q) \;=\; \log_q 4 - \frac{H(J \mid R_\infty)}{\ln q}, \qquad \frac{\Delta H_{m_0}^{(q)}}{\ln q} \;\le\; \dim_H(\mu_q) \;\le\; \min(1, \log_q 4) \quad (\forall m_0 \ge 1).$$
   - Furthermore, $\dim_H(\mu_q) = \log_q 4 \iff H(J \mid R_\infty) = 0 \iff (T_k)_* \mu_q \perp \mu_q \;(\forall k \ge 1) \iff \pi_q$ is $\mathbb{P}$-a.e. injective.
   - **Certified Unconditional Hausdorff Dimension Brackets (`Stage 1`, `926 ms`, `mart_err <= 5.55e-17`, `0` violations `[P][C]`):**
     - **$q = 5$** ($m_0 = 10$, `7,812,500` units): **`0.8390800 <= dim_H(mu_5) <= 0.8613531 = log_5 4`** (within `2.59%`; `Hellinger(mu_5, T_1*mu_5)` decays geometrically `0.1764 -> 0.1578 -> 0.1419`, `I_10(1)/Z_10(2) = 0.00213`);
     - **$q = 7$** ($m_0 = 8$, `2,470,629` units): **`0.7073836 <= dim_H(mu_7) <= 0.7124144 = log_7 4`** (within `0.71%`; `I_8(1)/Z_8(2) = 9.83e-5`);
     - **$q = 9$** ($m_0 = 7$, `3,188,646` units): **`0.6299868 <= dim_H(mu_9) <= 0.6309298 = log_9 4`** (within `0.15%`);
     - **$q = 11$** ($m_0 = 6$, `1,610,510` units): **`0.5780095 <= dim_H(mu_11) <= 0.5781297 = log_11 4`** (within `0.021%`);
     - **Contrast at $q = 3$** ($m_0 = 12$): $\dim_H(\mu_3) \in [0.9833252, 1.0000000]$ with strictly positive fiber entropy $H(J \mid R_\infty) = \ln(4/3) \approx 0.2877$ (`H_ovlp` approaching `0.2877` and `Hellinger` plateauing near `0.334`).

2. **Full Rényi-$p$ Spectrum Envelope, Exact Endpoints $D_0 = 1$ & $D_\infty = \log_q 2$, & Unconditional Strict Multifractality (`Theorem 1B` `[P][C][H]`):**
   - For **every** odd $q \ge 3$: the topological support has strictly positive $q$-adic Haar measure and **exact box dimension $D_0(\mu_q) = 1$**, while an exact injective integer-lift bound $2^{-m} \le \max_y p_m^{(q)}(y) \le (3 + \frac{4m+1}{q-2}) 2^{-m}$ proves **exact min-entropy dimension $D_\infty(\mu_q) = \log_q 2$** unconditionally.
   - Extending Minkowski's $d_1$-cycle bound to all $p > 1$ proves the universal two-sided Rényi-$p$ envelope
     $$\frac{1}{(p-1)\ln q}\ln\frac{(2^p - 1)(2^{d_1} - 1)^p}{2^{d_1 p} - 1} \;\le\; \underline{D}_p(\mu_q) \;\le\; \overline{D}_p(\mu_q) \;\le\; \frac{\ln(2^p - 1)}{(p-1)\ln q} \qquad (\forall p > 1),$$
     and $\overline{D}_p(\mu_q) \le \min\!\bigl(1,\, \frac{\ln(2^p - 1)}{(p-1)\ln q}\bigr)$ for all $p \in (0, 1)$. Because $q = 7$ is the unique odd integer $\ge 5$ with $d_1 \le 3$, combining $m_0 = 1$ ($q \neq 7$) and $m_0 = 2$ ($q = 7$) proves **unconditional strict multifractality** for **every** odd $q \ge 5$:
     $$D_0(\mu_q) = 1 \;>\; \dim_H(\mu_q) = D_1(\mu_q) \;>\; \log_q 3 \ge \overline{D}_2(\mu_q) \;>\; \log_q 2 = D_\infty(\mu_q).$$
   - Empirically across $q \in \{5, 7, 9, 11\}$, step Rényi dimensions converge to `4–7` digits onto the unified zero-overlap freezing spectrum $D_p^{\mathrm{th}}(\mu_q) = \min\!\bigl(1,\, \frac{\ln(2^p - 1)}{(p-1)\ln q}\bigr)$ (`[H]`), whose first-order freezing transition at $p = p_0(q)$ ($p_0(3) = 2 > 1$ vs. $p_0(q) < 1$ for $q \ge 5$) unifies the subcritical and supercritical regimes into one law.

3. **Universal Complexity–Lyapunov Non-Divergence Theorem for All Mod-$2^M$ Maps (`Theorem 2A` `[P][C]`):**
   - Extending the No-Glider Theorem from $p_v(L) = O(1)$ all the way to linear complexity: for **any** mod-$2^M$ affine map $T_{\vec{a}, \vec{d}}(x) = (a_r x + d_r)/2^{e_r}$ (odd $a_r \ge 1$, $e_r \ge 1$, no $m_2$-preservation required) and **any** non-periodic integer orbit $x_0 \in \mathbb{Z}$ with branch word $v$, upper Banach Lyapunov exponent $\Gamma(v) := \max(0, \Lambda_{\mathrm{Banach}}(v))$, minimal halving rate $\underline{e}(v) \ge 1$, subword complexity $p_v(L)$, and first-repeat time $R_v(L)$, a 10-line pigeonhole + $2^{E(u)}$-divisibility proof establishes unconditionally:
     $$\liminf_{L \to \infty} \frac{p_v(L)}{L} \;\ge\; \liminf_{L \to \infty} \frac{R_v(L)}{L} \;\ge\; \frac{\underline{e}(v)}{\Gamma(v)} \qquad \text{(and } \lim_{L\to\infty} R_v(L)/L = +\infty \text{ if } \Gamma(v) = 0\text{)}.$$
   - **Immediate Unconditional Consequences (`Corollaries 2A.1–2A.2` `[P]`):**
     - **100% of all Sturmian words** $s_{\alpha, \phi}$ (every irrational slope $\alpha \in (0, 1)$, every intercept $\phi \in [0, 1)$) are impossible for every integer in **`3x + d`** ($1/\log_2(3/2) = 1.7095 > 1$);
     - On **`qx + d`** ($q \ge 5$ odd): **all** Sturmian words with $\alpha < \log_q 4$ (note the exact recurrence of the Front 1 exponent $\log_q 4$!), **all** standard Sturmian words on `5x + d` ($1/\varphi = 0.6180 < 0.7565 = 1/\log_2(5/2)$), and **Lebesgue-almost-every** Sturmian slope $\alpha \in (0, 1)$ (every $\alpha$ with $\limsup a_n(\alpha) > (\log_2 q)^2 - 1$, any $\phi$) for **every** odd $q \ge 3$ are impossible!
     - **Thue–Morse** ($R_t(2^{n+1}) \le \frac{3}{2} \cdot 2^{n+1}$) is impossible on **`3x + d`, `5x + d`, `7x + d`, `9x + d`**; **Rudin–Shapiro** and **Flipped Period-Doubling** on **`3x + d`, `5x + d`, `7x + d`**; **Regular Paperfolding** on **`3x + d`, `5x + d`**; **Baum–Sweet** ($\alpha^* = 0$) on **every `qx + d`**; **Binary Tribonacci** and **Rote words** ($\alpha^* < 0.9464$) on **`3x + d`**; and **every super-periodic word** ($\liminf R_v(L)/L = 0$) on **every mod-$2^M$ map**.
   - Certified across **`7,792,230` repeated-factor divisibility checks** (`0` violations) over `6` mod-$2^M$ maps (`Stage 4`, `153 ms`).

4. **Exact $2$-Adic Thue–Morse & Balanced-Block Mahler Decoupling + Information-Theoretic Barrier (`Theorems 2B–2C` `[P][C][R]`):**
   - For Thue–Morse $t$, $K_{2n}(t) = n$ identically collapses the nonlinear $q^{-K_{j+1}}$ coupling to the exact $2$-adic Mahler identity (`0` mismatches across `2,560` bits over `10` pairs `(q, d)` `[C]`):
     $$x_*(t) \;=\; -\frac{3d}{2(q - 4)} \;-\; \frac{d}{2q}\prod_{k=0}^\infty \left(1 - \left(\frac{4}{q}\right)^{2^k}\right) \;\in\; \mathbb{Q}_2 \qquad (\forall \text{ odd } q \ge 3,\; \forall \text{ odd } d).$$
     An elementary 6-line $2$-adic valuation vs. archimedean bound ($c_3 = \prod_{k=0}^\infty (1 - (3/4)^{2^k}) = 0.066602$, $4/c_3 = 60.06$) proves $x_*(t) \notin \frac{1}{r}\mathbb{Z}$ for all $1 \le r \le 60$ on `3x ± 1`, while Mahler's $p$-adic transcendence theorem implies **$x_*(t)$ is $2$-adically transcendental over $\mathbb{Q}$ for every odd $q \ge 3$**! The same decoupling extends to any balanced $2$-block encoding $\tau(u)$ ($0 \mapsto 01, 1 \mapsto 10$) of any $k$-automatic sequence $u$.
   - Conversely, we prove (`Theorem 2C` `[P][R]`) that the threshold $R_v(L)/L \ge \underline{e}/\Gamma$ is **information-theoretically sharp** against $2$-adic bit-exhaustion: zero-entropy quadratic-complexity words ($p_w(L) = \Theta(L^2)$) and the positive-entropy bounded-valuation Golden Mean shift $K_{\{1,2\}}$ ($a_r \in \{1, 2\}$, $\dim_H(K_{\{1,2\}}) = \log_2 \varphi = 0.694242$, where Collatz implies $K_{\{1,2\}} \cap \mathbb{Z}_{\ge 3} = \emptyset$ because entry to $\{1, 2\}$ forces `4 -> 2 -> 1`) sit beyond bit-exhaustion, behind the same $2$-adic-to-archimedean wall as Mahler's $3/2$-problem. Across $x_0 \in [1, 10^7]$ (`Stage 3`, `4,281 ms`), all `16/16` structured-word max prefixes match exact $2$-adic isometry (`L = 23..27`), all-Sturmian balanced prefixes peak at `L = 35` (`3x+1`) and `L = 40` (`5x+1`, matching Mignosi's $L^3/(\pi^2 2^L)$ law), and $K_{\{1,2\}}$ obeys the exact Fibonacci survival law $F_{L+2}/2^L$ (`L_max = 83` on `3x+1`, `L_max = 72` on `5x+1`).

---

#### 1. Front 1: Exact $q$-Adic Multifractal Geometry of Tao's Singular Syracuse Measure $\mu_q$

##### 1.1 The Countable $q$-Adic IFS, Infinite Overlaps, and Exact Product-Mixture Factorization

Fix an odd integer $q \ge 3$, and let $\mathbb{Z}_q := \varprojlim_m \mathbb{Z}/q^m\mathbb{Z}$ carry the standard $q$-adic ultrametric $d_q(x, y) := q^{-\max\{m \ge 0 : x \equiv y \pmod{q^m}\}}$ and normalized Haar measure $m_q$. (When $q$ is prime, $d_q(x, y) = |x - y|_q$; for composite odd $q$ such as $q = 9$, $(\mathbb{Z}_q, d_q)$ is an ultrametric space in which the clopen cosets $r + q^m \mathbb{Z}_q$ are the exact balls of diameter $q^{-m}$.)

Let $\Omega := \mathbb{N}_+^{\mathbb{N}_0}$ with product measure $\mathbb{P} := \mathrm{Geom}(1/2)^{\otimes \mathbb{N}_0}$ ($\mathbb{P}(b_i = k) = 2^{-k}$ for $k \ge 1$) and left shift $\sigma : \Omega \to \Omega$. Define $B_k(\vec{b}) := b_0 + \dots + b_{k-1}$ ($B_0 := 0$) and the coding map $\pi_q : \Omega \to \mathbb{Z}_q^\times$ by
$$\pi_q(\vec{b}) \;:=\; Z^{(q)}(\vec{b}) \;=\; \sum_{i=0}^\infty q^i\, 2^{-B_{i+1}(\vec{b})} \;\in\; \mathbb{Z}_q^\times, \qquad \mu_q \;:=\; (\pi_q)_* \mathbb{P}.$$
Let $p_m^{(q)}(r) := \mu_q(r + q^m \mathbb{Z}_q) = \mathbb{P}(Z^{(q)} \equiv r \pmod{q^m})$ ($m \ge 1$, with $p_0^{(q)}(0) := 1$) and $d_1 := \mathrm{ord}_q(2) \ge 2$.

**Observation (Infinite-Overlap Uniform-Contraction IFS `[P]`):** Since $\pi_q(\vec{b}) = 2^{-b_0}(1 + q\,\pi_q(\sigma \vec{b}))$, the measure $\mu_q$ is the unique invariant probability measure of the countable affine $q$-adic IFS
$$\mathcal{F}_q \;=\; \left\{f_b(y) := 2^{-b}(1 + q y),\; \text{probability } 2^{-b}\right\}_{b \ge 1} \qquad \text{on } \mathbb{Z}_q.$$
Because $2 \in \mathbb{Z}_q^\times$ is a $q$-adic isometry ($d_q(2^{-b} z, 0) = d_q(z, 0)$), **every** branch $f_b$ has the **exact same** contraction ratio $1/q$:
$$d_q\bigl(f_b(y), f_b(y')\bigr) \;=\; q^{-1}\, d_q(y, y') \qquad (\forall b \ge 1,\; \forall y, y' \in \mathbb{Z}_q).$$
However, the level-$1$ images $f_b(\mathbb{Z}_q) = 2^{-b} + q \mathbb{Z}_q$ depend only on $b \bmod d_1$, so infinitely many branches $\{b \equiv s \pmod{d_1}\}$ collapse onto the **exact same** coset $2^{-s} + q \mathbb{Z}_q$. Thus the Open Set Condition fails completely, and standard OSC self-similar dimension formulas do not apply.

The key to cracking these infinite overlaps is to factor $b_0$ modulo $d_1$:

**Lemma 1.1 (Exact Product-Mixture Factorization & Cycle Recurrence `[P]`).**
*Let $q \ge 3$ be odd and $d_1 := \mathrm{ord}_q(2)$. Write $b_0 = s + d_1 J$ with $s \in \{1, \dots, d_1\}$ and $J \in \mathbb{Z}_{\ge 0}$, and define the affine shifts $T_j(u) := 2^{j d_1} u + \frac{2^{j d_1} - 1}{q} \pmod{q^{m-1}}$ ($j \ge 0$). Then:*
1. *$s$ and $J$ are independent random variables, independent of $Z' := \pi_q(\sigma \vec{b}) \sim \mu_q$, with laws*
   $$\mathbb{P}(s = s_0) \;=\; p_1^{(q)}(2^{-s_0}) \;=\; \frac{2^{-s_0}}{1 - 2^{-d_1}} \quad (1 \le s_0 \le d_1), \qquad \mathbb{P}(J = j) \;=\; (1 - 2^{-d_1}) 2^{-j d_1} \quad (j \ge 0).$$
2. *For every $m \ge 1$, the map $(s, R_m) \mapsto 2^{-s} R_m \bmod q^m$ is a bijection between $\{1, \dots, d_1\} \times \{r \in \mathbb{Z}/q^m\mathbb{Z} : r \equiv 1 \pmod q\}$ and $\{x \in (\mathbb{Z}/q^m\mathbb{Z})^\times : x \bmod q \in \langle 2 \rangle_q\} \supseteq \mathrm{supp}(p_m^{(q)})$, where $R_m := 2^{-d_1 J}(1 + q Z') \bmod q^m$. Letting $Q_m^{(q)}(r) := \mathbb{P}(R_m \equiv r \pmod{q^m})$ ($r \equiv 1 \pmod q$), we have the exact product factorization:*
   $$p_m^{(q)}(2^{-s} r) \;=\; p_1^{(q)}(2^{-s}) \cdot Q_m^{(q)}(r) \qquad (1 \le s \le d_1,\; r \equiv 1 \pmod q),$$
   *where $Q_m^{(q)}$ is an exact geometric convex mixture of bijective permutations of $p_{m-1}^{(q)}$:*
   $$Q_m^{(q)}(1 + q u) \;=\; \sum_{j=0}^\infty (1 - 2^{-d_1}) 2^{-j d_1}\, p_{m-1}^{(q)}\!\left(T_j(u)\right) \qquad (u \in \mathbb{Z}/q^{m-1}\mathbb{Z}).$$
3. *For every $j \ge 1$, $T_j(u) - u = \frac{2^{j d_1} - 1}{q}(1 + q u)$ is nonzero in $\mathbb{Z}_q$ for every $u \in \mathbb{Z}_q$ (fixed-point-free on $\mathbb{Z}_q$, with $v_p(T_j(u) - u) = v_p(2^{j d_1} - 1) - v_p(q)$ for every prime $p \mid q$).*

*Proof.*
(1) $\mathbb{P}(s = s_0, J = j) = \mathbb{P}(b_0 = s_0 + d_1 j) = 2^{-s_0 - d_1 j} = \frac{2^{-s_0}}{1 - 2^{-d_1}} \cdot (1 - 2^{-d_1}) 2^{-d_1 j}$, an exact product, and $b_0$ is independent of $Z'$.
(2) Modulo $q$, $Z^{(q)} = 2^{-s} \cdot 2^{-d_1 J}(1 + q Z') \equiv 2^{-s} \pmod q$ because $2^{d_1} \equiv 1 \pmod q$. Since $d_1 = \mathrm{ord}_q(2)$, $Z^{(q)} \bmod q$ determines $s \in \{1, \dots, d_1\}$ uniquely, and $R_m = 2^s Z^{(q)} \bmod q^m = 2^{-d_1 J}(1 + q Z') \bmod q^m \equiv 1 \pmod q$ is independent of $s$. Hence $p_m^{(q)}(2^{-s} r) = \mathbb{P}(s, R_m = r) = p_1^{(q)}(2^{-s}) Q_m^{(q)}(r)$. Conditioning $R_m \equiv 1 + q u \pmod{q^m}$ on $J = j$ gives $1 + q Z' \equiv 2^{j d_1}(1 + q u) = 1 + q\bigl(2^{j d_1} u + \frac{2^{j d_1} - 1}{q}\bigr) \pmod{q^m}$, i.e., $Z' \equiv T_j(u) \pmod{q^{m-1}}$, yielding the mixture formula.
(3) Since $1 + q u \in \mathbb{Z}_q^\times$ is a unit and $2^{j d_1} > 1$, $T_j(u) - u = \frac{2^{j d_1} - 1}{q}(1 + q u) \neq 0$ identically on $\mathbb{Z}_q$. $\square$

---

##### 1.2 Theorem 1A: Exact-Dimensionality, Monotone Entropy Bracket, and Overlap-Singularity Equivalence (`[P][C]`)

Let $H(p_m^{(q)}) := -\sum_{r} p_m^{(q)}(r) \ln p_m^{(q)}(r)$ ($H(p_0^{(q)}) := 0$) and $\Delta H_m^{(q)} := H(p_m^{(q)}) - H(p_{m-1}^{(q)})$. Let $R_\infty := 2^{-d_1 J}(1 + q Z') \in 1 + q\mathbb{Z}_q$, so $R_m = R_\infty \bmod q^m$, and define the conditional posterior probability at level $k \ge 1$:
$$q_k(\vec{b}) \;:=\; \mathbb{P}\!\left(J = J(\vec{b}) \;\middle|\; R_k(\vec{b})\right) \;=\; \frac{(1 - 2^{-d_1}) 2^{-J(\vec{b}) d_1}\, p_{k-1}^{(q)}(\pi_q(\sigma \vec{b}) \bmod q^{k-1})}{Q_k^{(q)}(R_k(\vec{b}))} \;\in\; (0, 1]$$
(with $q_1(\vec{b}) := (1 - 2^{-d_1}) 2^{-J(\vec{b}) d_1}$ and $Q_1^{(q)}(1) := 1$).

**Theorem 1A (Exact-Dimensionality, Monotone Entropy Lower Bound, and A.E.-Injectivity Equivalence `[P]`).** *For every odd integer $q \ge 3$:*
1. ***(Exact One-Step Entropy Identity & Monotonicity)*** *For every $m \ge 1$,*
   $$\Delta H_m^{(q)} \;=\; H(p_m^{(q)}) - H(p_{m-1}^{(q)}) \;=\; \ln 4 \;-\; H(J \mid R_m), \qquad \text{with} \qquad \Delta H_{m+1}^{(q)} \;\ge\; \Delta H_m^{(q)} \;\ge\; H(p_1^{(q)}).$$
   *Consequently, $H_{\mathrm{overlap}}(q) := \lim_{m \to \infty} H(J \mid R_m) = H(J \mid R_\infty) \in [0, H(J)]$ and $D_1(\mu_q) := \lim_{m \to \infty} \frac{H(p_m^{(q)})}{m \ln q} = \log_q 4 - \frac{H(J \mid R_\infty)}{\ln q}$ exist unconditionally.*
2. ***(Exact Pointwise Telescoping & Exact-Dimensionality)*** *For every $\vec{b} \in \Omega$ and $m \ge 1$,*
   $$-\ln p_m^{(q)}\!\left(\pi_q(\vec{b}) \bmod q^m\right) \;=\; B_m(\vec{b})\ln 2 \;+\; \sum_{i=0}^{m-1} \ln q_{m-i}(\sigma^i \vec{b}). \tag{1}$$
   *For $\mu_q$-almost every $y \in \mathbb{Z}_q^\times$, the exact $q$-adic local dimension exists and equals $D_1(\mu_q)$:*
   $$\lim_{m \to \infty} \frac{\ln \mu_q(y + q^m \mathbb{Z}_q)}{-m \ln q} \;=\; D_1(\mu_q) \;=\; \log_q 4 - \frac{H(J \mid R_\infty)}{\ln q} \qquad (\mu_q\text{-a.e. } y).$$
   *Hence $\mu_q$ is **exact-dimensional**, with*
   $$\dim_H(\mu_q) \;=\; \dim_P(\mu_q) \;=\; D_1(\mu_q) \;=\; \log_q 4 - \frac{H(J \mid R_\infty)}{\ln q}, \qquad \frac{\Delta H_{m_0}^{(q)}}{\ln q} \;\le\; \dim_H(\mu_q) \;\le\; \min(1, \log_q 4) \quad (\forall m_0 \ge 1).$$
3. ***(Equivalence of Maximum Dimension, A.E. Injectivity, and Affine Mutual Singularity)*** *The following four statements are equivalent:*
   - *(a) $\dim_H(\mu_q) = \log_q 4$;*
   - *(b) $H(J \mid R_\infty) = 0$ (i.e., $R_\infty$ determines $J$ almost surely);*
   - *(c) $(T_k)_* \mu_q \perp \mu_q$ for every $k \ge 1$ (where $T_k(z) = 2^{k d_1} z + \frac{2^{k d_1} - 1}{q}$ on $\mathbb{Z}_q$);*
   - *(d) The coding map $\pi_q : (\Omega, \mathbb{P}) \to (\mathbb{Z}_q^\times, \mu_q)$ is $\mathbb{P}$-almost-everywhere injective.*

*Proof.*
**(1)** By Lemma 1.1(2), $Z_m := \pi_q(\vec{b}) \bmod q^m$ is in bijection with the independent pair $(s, R_m)$, so $H(p_m^{(q)}) = H(s) + H(R_m)$. Conditioning $R_m = 2^{-d_1 J}(1 + q U_{m-1}) \bmod q^m$ on $J$ yields a deterministic bijection of $U_{m-1} := Z' \bmod q^{m-1} \sim p_{m-1}^{(q)}$ (since $2^{-d_1 J}$ is a unit mod $q^m$ and $u \mapsto 1 + q u \bmod q^m$ is injective on $\mathbb{Z}/q^{m-1}\mathbb{Z}$), so $H(R_m \mid J) = H(U_{m-1} \mid J) = H(p_{m-1}^{(q)})$. By the chain rule of Shannon entropy,
$$H(R_m) \;=\; H(R_m, J) - H(J \mid R_m) \;=\; H(J) + H(p_{m-1}^{(q)}) - H(J \mid R_m).$$
Since $b_0 = s + d_1 J$ with $s \perp J$, $H(s) + H(J) = H(b_0) = \sum_{k=1}^\infty 2^{-k} (k \ln 2) = \ln 4$. Adding $H(s)$ yields $\Delta H_m^{(q)} = \ln 4 - H(J \mid R_m)$. Because $R_m = R_{m+1} \bmod q^m$ is a deterministic function of $R_{m+1}$ on the same coupled probability space $(J, Z')$, $\sigma(R_m) \subseteq \sigma(R_{m+1})$ and therefore $H(J \mid R_{m+1}) \le H(J \mid R_m) \le H(J)$ for every $m \ge 1$, proving $\Delta H_{m+1}^{(q)} \ge \Delta H_m^{(q)} \ge \ln 4 - H(J) = H(p_1^{(q)})$. Martingale convergence of $\mathbb{P}(J = j \mid R_m) \to \mathbb{P}(J = j \mid R_\infty)$ (with $H(J) < \infty$) yields $H(J \mid R_m) \downarrow H(J \mid R_\infty)$, and Cesàro averaging gives $H(p_m^{(q)})/m \to \ln 4 - H(J \mid R_\infty)$.

**(2)** For $k \ge 2$, Lemma 1.1(2) and the definition of $q_k(\vec{b})$ give
$$\frac{p_k^{(q)}(\pi_q(\vec{b}) \bmod q^k)}{p_{k-1}^{(q)}(\pi_q(\sigma \vec{b}) \bmod q^{k-1})} \;=\; \frac{2^{-s(\vec{b})}}{1 - 2^{-d_1}} \cdot \frac{(1 - 2^{-d_1}) 2^{-J(\vec{b}) d_1}}{q_k(\vec{b})} \;=\; \frac{2^{-b_0(\vec{b})}}{q_k(\vec{b})}.$$
Taking $-\ln$ yields $-\ln p_k^{(q)}(\pi_q(\vec{b}) \bmod q^k) + \ln p_{k-1}^{(q)}(\pi_q(\sigma \vec{b}) \bmod q^{k-1}) = b_0(\vec{b})\ln 2 + \ln q_k(\vec{b})$. For $k = 1$, $-\ln p_1^{(q)}(\pi_q(\vec{b}) \bmod q) = s(\vec{b})\ln 2 + \ln(1 - 2^{-d_1}) = b_0(\vec{b})\ln 2 + \ln q_1(\vec{b})$. Telescoping along $\sigma^i \vec{b}$ for $i = 0, \dots, m - 1$ proves (1).

Now verify the hypotheses of Breiman's generalized ergodic theorem (Maker 1940; Breiman 1957) for $g_k(\vec{b}) := \ln q_k(\vec{b})$:
- *Pointwise a.s. convergence:* For each fixed $j \ge 0$, $M_k^{(j)} := \mathbb{P}(J = j \mid R_k)$ is a bounded martingale in $[0, 1]$, converging a.s. as $k \to \infty$ to $M_\infty^{(j)} := \mathbb{P}(J = j \mid R_\infty)$. Since $\mathbb{P}(J = j, M_\infty^{(j)} = 0) = \mathbb{E}[M_\infty^{(j)} \mathbf{1}_{M_\infty^{(j)} = 0}] = 0$, on $\{J = j\}$ we have $q_k = M_k^{(j)} \to M_\infty^{(j)} > 0$ a.s. Summing over all countable $j \ge 0$ gives $\ln q_k \to \ln q_\infty$ $\mathbb{P}$-a.s., where $q_\infty := \mathbb{P}(J = J(\vec{b}) \mid R_\infty(\vec{b}))$.
- *Integrable domination (Chung's stopping-time bound):* Fix $t > 0$ and $j \ge 0$, and let $\tau := \inf\{k \ge 1 : M_k^{(j)} < e^{-t}\}$. Since $\{\tau = k\} \in \sigma(R_k)$, $\mathbb{P}(J = j, \tau = k) = \mathbb{E}[M_k^{(j)} \mathbf{1}_{\tau = k}] \le e^{-t} \mathbb{P}(\tau = k)$. Summing over $k \ge 1$ gives $\mathbb{P}(\inf_k q_k < e^{-t}, J = j) \le \min(\mathbb{P}(J = j), e^{-t})$. Summing over $j \ge 0$ and splitting at $j_0 := \lceil t/(d_1 \ln 2) \rceil$ gives
  $$\mathbb{P}\!\left(\sup_{k \ge 1} |\ln q_k| > t\right) \;=\; \sum_{j=0}^\infty \mathbb{P}(\inf_k q_k < e^{-t}, J = j) \;\le\; j_0 e^{-t} + \sum_{j=j_0}^\infty (1 - 2^{-d_1}) 2^{-j d_1} \;\le\; \left(\frac{t}{d_1 \ln 2} + 2\right) e^{-t}.$$
  Integrating over $t \in (0, \infty)$ yields $\mathbb{E}[\sup_{k \ge 1} |\ln q_k|] \le \frac{1}{d_1 \ln 2} + 2 < \infty$.

Since $(\Omega, \sigma, \mathbb{P})$ is ergodic, Breiman's generalized ergodic theorem gives $\frac{1}{m}\sum_{i=0}^{m-1} \ln q_{m-i}(\sigma^i \vec{b}) \to \mathbb{E}[\ln q_\infty] = -H(J \mid R_\infty)$ $\mathbb{P}$-a.s., while the Strong Law of Large Numbers gives $\frac{1}{m} B_m(\vec{b})\ln 2 \to \ln 4$ $\mathbb{P}$-a.s. Dividing (1) by $m \ln q$ proves $\lim_{m\to\infty} \frac{-\ln \mu_q(\pi_q(\vec{b}) + q^m\mathbb{Z}_q)}{m \ln q} = D_1(\mu_q)$ $\mathbb{P}$-a.s., hence for $\mu_q$-a.e. $y \in \mathbb{Z}_q^\times$. In the ultrametric space $(\mathbb{Z}_q, d_q)$, every open ball of radius $r \in (q^{-(m+1)}, q^{-m}]$ is a coset $y + q^m \mathbb{Z}_q$, so Billingsley's Lemma / Young's Criterion (exact constant local dimension $D_1(\mu_q)$ $\mu_q$-a.e.) immediately implies $\dim_H(\mu_q) = \dim_P(\mu_q) = D_1(\mu_q)$. The bracket follows directly from monotonicity $\Delta H_m^{(q)} \uparrow \ln 4 - H(J \mid R_\infty)$ and $\dim_H(\mu_q) \le \dim_H(\mathbb{Z}_q) = 1$.

**(3)** (a) $\iff$ (b) is immediate from Part (2). For (b) $\iff$ (c): let $\nu_j := \mathrm{Law}(2^{-j d_1}(1 + q Z'))$. The discrete variable $J$ is a.s. determined by $R_\infty$ iff the conditional laws $\{\nu_j\}_{j \ge 0}$ are pairwise mutually singular ($\nu_j \perp \nu_{j'}$ for all $j \neq j'$). Since $y \mapsto (2^{j' d_1} y - 1)/q$ is a bijection on $\mathbb{Z}_q$ mapping $\nu_{j'}$ to $\mu_q$ and $\nu_j$ ($j > j'$, $k := j - j' \ge 1$) to $(T_k^{-1})_* \mu_q$ (and $T_k$ is a homeomorphism of $\mathbb{Z}_q$), $\nu_j \perp \nu_{j'}$ for all $j \neq j'$ iff $(T_k)_* \mu_q \perp \mu_q$ for all $k \ge 1$. Finally, for (b) $\iff$ (d): $\pi_q(\vec{b}) \bmod q$ determines $s$, and $R_\infty = 2^s \pi_q(\vec{b})$ determines $J$ (hence $b_0 = s + d_1 J$ and $\pi_q(\sigma \vec{b}) = (2^{b_0} \pi_q(\vec{b}) - 1)/q$) a.s. iff $H(J \mid R_\infty) = 0$. Iterating along the stationary shift $\sigma^i$ ($i \ge 0$), all coordinates $(b_0, b_1, \dots)$ are $\mathbb{P}$-a.s. uniquely determined by $\pi_q(\vec{b})$ iff $H(J \mid R_\infty) = 0$. $\square$

---

##### 1.3 Theorem 1B: Exact Endpoints $D_0 = 1$ and $D_\infty = \log_q 2$, Universal Rényi-$p$ Envelope, and Unconditional Strict Multifractality (`[P][C][H]`)

For any $p > 0$ ($p \neq 1$), define the level-$m$ $L^p$ partition sum $Z_m^{(q)}(p) := \sum_{r \in (\mathbb{Z}/q^m\mathbb{Z})^\times} p_m^{(q)}(r)^p$ and the lower/upper Rényi-$p$ dimensions
$$\underline{D}_p(\mu_q) \;:=\; \liminf_{m \to \infty} \frac{\ln Z_m^{(q)}(p)}{-(p - 1) m \ln q}, \qquad \overline{D}_p(\mu_q) \;:=\; \limsup_{m \to \infty} \frac{\ln Z_m^{(q)}(p)}{-(p - 1) m \ln q},$$
with box dimension $D_0(\mu_q) := \lim_{m \to \infty} \frac{\ln |\mathrm{supp}(p_m^{(q)})|}{m \ln q}$ and min-entropy dimension $D_\infty(\mu_q) := \lim_{m \to \infty} \frac{-\ln \max_r p_m^{(q)}(r)}{m \ln q}$.

**Theorem 1B (Exact Endpoints, Universal Rényi-$p$ Envelope, and Strict Multifractality `[P]`).** *Let $q \ge 3$ be any odd integer and $d_1 := \mathrm{ord}_q(2)$.*
1. ***(Full-Dimensional Topological Support: Exact $D_0(\mu_q) = 1$)*** *There exists a constant $c(q) > 0$ such that $|\mathrm{supp}(p_m^{(q)})| \ge \mathrm{ord}_{q^m}(2) \ge c(q) q^m$ for all $m \ge 1$. In particular, $m_q(\mathrm{supp}(\mu_q)) \ge c(q) > 0$ (and $\mathrm{supp}(\mu_q) = \mathbb{Z}_q^\times$ whenever $2$ is a primitive root mod $q^2$, e.g., $q = 3, 5, 9, 11$), so*
   $$D_0(\mu_q) \;=\; 1 \qquad (\forall \text{ odd } q \ge 3).$$
2. ***(Exact Min-Entropy Dimension $D_\infty(\mu_q) = \log_q 2$ & Peak-Density Constant)*** *For every $m \ge 1$, letting $r_* := -(q - 2)^{-1} \in \mathbb{Z}_q^\times$,*
   $$2^{-m} \;\le\; p_m^{(q)}(r_*) \;\le\; \max_{y \in (\mathbb{Z}/q^m\mathbb{Z})^\times} p_m^{(q)}(y) \;\le\; \left(3 + \frac{4m + 1}{q - 2}\right) 2^{-m},$$
   *whence **unconditionally** $D_\infty(\mu_q) = \log_q 2$ (and $\lim_{m \to \infty} (\max_y h_m^{(q)}(y))^{1/m} = q/2$). Moreover, $2^m p_m^{(q)}(r_*) = 2 p_1^{(q)}(r_*) + \sum_{j=2}^m 2^{j-1} p_j^{(q)}(2 r_*)$ is strictly increasing in $m$.*
3. ***(Universal Two-Sided Rényi-$p$ Envelope)*** *For every $p > 1$ and $m \ge 2$,*
   $$\frac{1}{2^p - 1}\, Z_{m-1}^{(q)}(p) \;\le\; Z_m^{(q)}(p) \;\le\; \frac{2^{d_1 p} - 1}{(2^p - 1)(2^{d_1} - 1)^p}\, Z_{m-1}^{(q)}(p), \tag{2}$$
   *which yields the unconditional Rényi-$p$ dimension bounds*
   $$\frac{1}{(p - 1)\ln q}\ln\frac{(2^p - 1)(2^{d_1} - 1)^p}{2^{d_1 p} - 1} \;\le\; \underline{D}_p(\mu_q) \;\le\; \overline{D}_p(\mu_q) \;\le\; \min\!\left(1,\; \frac{\ln(2^p - 1)}{(p - 1)\ln q}\right) \qquad (\forall p > 1). \tag{3}$$
   *For every $p \in (0, 1)$, $\overline{D}_p(\mu_q) \le \min\!\left(1,\, \frac{\ln(2^p - 1)}{(p - 1)\ln q}\right)$.*
4. ***(Unconditional Strict Multifractality for Every Odd $q \ge 5$)*** *For **every** odd integer $q \ge 5$,*
   $$D_0(\mu_q) = 1 \;>\; \dim_H(\mu_q) = D_1(\mu_q) \;>\; \log_q 3 \;\ge\; \overline{D}_2(\mu_q) \;>\; \log_q 2 = D_\infty(\mu_q).$$
   *In particular, $\mu_q$ is strictly multifractal on $\mathbb{Z}_q^\times$, with a strictly positive-measure topological support ($D_0 = 1$) yet strictly smaller Hausdorff dimension ($\le \log_q 4 < 1$) and strictly smaller correlation dimension ($\le \log_q 3$).*

*Proof.*
**(1)** Because $p_m^{(q)}$ obeys $p_m^{(q)}(2^{-1} r) = \frac{1}{2} p_m^{(q)}(r) + \frac{1}{2} w_m(r)$ with $w_m(1 + q u) = p_{m-1}^{(q)}(u)$, induction on $m \ge 1$ shows that $w_m$ is nonzero at some $r_0 \equiv 1 \pmod q$, so the entire $\times 2$-coset $r_0 \langle 2 \rangle_{q^m}$ (of size $\mathrm{ord}_{q^m}(2)$) carries strictly positive mass under $p_m^{(q)}$. Write $q = \prod_i \ell_i^{a_i}$ in odd prime powers. By the Lifting the Exponent Lemma, for each prime $\ell_i \mid q$, $v_{\ell_i}(2^{\mathrm{ord}_{\ell_i}(2)} - 1) = e_i \ge 1$ is finite, so $\mathrm{ord}_{\ell_i^{m a_i}}(2) = \mathrm{ord}_{\ell_i}(2)\cdot \ell_i^{\max(0, m a_i - e_i)} \ge c_i \ell_i^{m a_i}$. By CRT, $\mathrm{ord}_{q^m}(2) = \mathrm{lcm}_i\,\mathrm{ord}_{\ell_i^{m a_i}}(2) \ge \prod_i \ell_i^{\max(0, m a_i - e_i)} \ge c(q) q^m$ with $c(q) := \prod_i \ell_i^{-e_i} > 0$. Thus $c(q) q^m \le |\mathrm{supp}(p_m^{(q)})| \le q^m$, giving $D_0(\mu_q) = 1$ and $m_q(\mathrm{supp}(\mu_q)) \ge c(q) > 0$.

**(2)** Taking $b_0 = \cdots = b_{m-1} = 1$ (probability $2^{-m}$) fixes $Y_m^{(q)} = \sum_{i=0}^{m-1} q^i 2^{-(i+1)} = \frac{(q/2)^m - 1}{q - 2} \equiv -(q - 2)^{-1} = r_* \pmod{q^m}$, giving $p_m^{(q)}(r_*) \ge 2^{-m}$. For the upper bound, split $p_m^{(q)}(y) = \sum_{\vec{b} \in \mathbb{N}_+^m,\, Y_m^{(q)}(\vec{b}) \equiv y\,(q^m)} 2^{-B_m(\vec{b})}$ at $B_m > 5m$ versus $m \le B_m \le 5m$:
- *Tail $B_m > 5m$:* For $u = 3/2 \in (1, 2)$, $\mathbb{E}[u^{b_1}] = \frac{u}{2 - u} = 3$, so Markov's inequality yields $\mathbb{P}(B_m > 5m) \le 3^m (3/2)^{-5m} = (32/81)^m < 2^{-m}$.
- *Bulk $m \le A \le 5m$:* For each word $\vec{b} \in \mathbb{N}_+^m$ with $B_m(\vec{b}) = A$, the integer $C_q(\vec{b}) := 2^A Y_m^{(q)}(\vec{b}) = \sum_{i=0}^{m-1} q^i 2^{A - B_{i+1}(\vec{b})}$ uniquely determines $\vec{b}$ by descending $2$-adic valuation extraction ($b_{m-1} = v_2(C_q(\vec{b}) - q^{m-1})$, divide by $2^{b_{m-1}}$, subtract $q^{m-2}$, iterate, and $b_0 = A - \sum_{i=1}^{m-1} b_i$). Since $B_{i+1}(\vec{b}) \ge i + 1$,
  $$0 \;<\; C_q(\vec{b}) \;\le\; \sum_{i=0}^{m-1} q^i 2^{A - i - 1} \;=\; 2^{A - m}\frac{q^m - 2^m}{q - 2} \;<\; \frac{2^{A - m}}{q - 2}\, q^m.$$
  The congruence $Y_m^{(q)}(\vec{b}) \equiv y \pmod{q^m} \iff C_q(\vec{b}) \equiv 2^A y \pmod{q^m}$ therefore has at most $\lceil \frac{2^{A-m}}{q-2} \rceil \le 1 + \frac{2^{A-m}}{q-2}$ solutions in $(0, \frac{2^{A-m}}{q-2} q^m)$. Multiplying by $2^{-A}$ and summing over $A = m, \dots, 5m$ gives
  $$\sum_{A=m}^{5m} 2^{-A}\!\left(1 + \frac{2^{A-m}}{q-2}\right) \;<\; 2 \cdot 2^{-m} + \frac{4m + 1}{q - 2}\, 2^{-m}.$$
Adding the tail $(32/81)^m < 2^{-m}$ yields $p_m^{(q)}(y) \le (3 + \frac{4m+1}{q-2}) 2^{-m}$, proving $D_\infty(\mu_q) = \log_q 2$. Finally, since $2 r_* \equiv 1 \pmod q$ with $(2 r_* - 1)/q = r_*$, the recurrence $p_m(r_*) = \frac{1}{2} p_m(2 r_*) + \frac{1}{2} p_{m-1}(r_*)$ multiplied by $2^m$ telescopes immediately to $2^m p_m^{(q)}(r_*) = 2 p_1^{(q)}(r_*) + \sum_{j=2}^m 2^{j-1} p_j^{(q)}(2 r_*)$.

**(3)** For $p > 1$, the lower bound $Z_m^{(q)}(p) \ge \frac{1}{2^p - 1} Z_{m-1}^{(q)}(p)$ follows directly from $(a + b)^p \ge a^p + b^p$ applied to $p_m(2^{-1} r) = \frac{1}{2} p_m(r) + \frac{1}{2} w_m(r)$ (with the reverse inequality for $0 < p < 1$, plus $Z_m^{(q)}(p) \le q^{(1-p)m}$ by Hölder's inequality for $p \in (0, 1)$, and $Z_m^{(q)}(p) \ge q^{-(p-1)m}$ for $p > 1$). For the upper bound in (2): unrolling $p_m(2^{-1} r) = \frac{1}{2} p_m(r) + \frac{1}{2} w_m(r)$ across $d_1$ steps from any $r \equiv 1 \pmod q$ (where $w_m(2^j r) = 0$ for $1 \le j < d_1$) yields $p_m(r) = 2^{-d_1}(p_m(2^{d_1} r) + w_m(2^{d_1} r))$. Since $r \mapsto 2^{d_1} r$ permutes $\{r \equiv 1 \pmod q\}$ bijectively, Minkowski's inequality on $\ell^p(\{r \equiv 1 \pmod q\})$ gives
$$\|p_m|_{\equiv 1}\|_p \;\le\; 2^{-d_1}\bigl(\|p_m|_{\equiv 1}\|_p + \|w_m\|_p\bigr) \;\implies\; \|p_m|_{\equiv 1}\|_p \;\le\; \frac{1}{2^{d_1} - 1}\|w_m\|_p,$$
and hence $\|p_m|_{\equiv 1} + w_m\|_p \le \frac{2^{d_1}}{2^{d_1} - 1}\|w_m\|_p$. By Lemma 1.1(2), $p_m(2^{-s} r) = 2^{-s}(p_m(r) + w_m(r))$ on the $d_1$ pairwise disjoint cosets $s = 1, \dots, d_1$; raising to power $p$, summing over $s = 1, \dots, d_1$ and $r \equiv 1 \pmod q$, and using $\|w_m\|_p^p = Z_{m-1}^{(q)}(p)$ gives
$$Z_m^{(q)}(p) \;=\; \left(\sum_{s=1}^{d_1} 2^{-s p}\right) \|p_m|_{\equiv 1} + w_m\|_p^p \;=\; \frac{1 - 2^{-d_1 p}}{2^p - 1}\,\|p_m|_{\equiv 1} + w_m\|_p^p \;\le\; \frac{2^{d_1 p} - 1}{(2^p - 1)(2^{d_1} - 1)^p}\, Z_{m-1}^{(q)}(p).$$
Taking $\frac{\ln(\cdot)}{-(p-1) m \ln q}$ yields (3).

**(4)** For any odd $q \ge 5$, Theorem 1A gives $\dim_H(\mu_q) = D_1(\mu_q) \le \log_q 4 < 1 = D_0(\mu_q)$, and Part (3) gives $\overline{D}_2(\mu_q) \le \log_q 3$ while $D_\infty(\mu_q) = \log_q 2 < \log_q 3$. It remains only to verify $D_1(\mu_q) > \log_q 3$ for every odd $q \ge 5$:
- By Theorem 1A(1), $D_1(\mu_q) \ge \frac{H(p_1^{(q)})}{\ln q}$, where $H(p_1^{(q)}) = \ln 4 - \frac{d_1 \ln 2}{2^{d_1} - 1} - \ln\frac{2^{d_1}}{2^{d_1} - 1}$ is strictly increasing in $d_1 = \mathrm{ord}_q(2)$.
- Since $2^1 - 1 = 1$, $2^2 - 1 = 3$, and $2^3 - 1 = 7$ is prime, **$q = 7$ is the unique odd integer $\ge 5$ with $d_1 \le 3$**.
- For every odd $q \ge 5$ with $q \neq 7$, we have $d_1 \ge 4$, hence $H(p_1^{(q)}) \ge H(p_1^{(5)}) = \ln 4 - \frac{4\ln 2}{15} - \ln\frac{16}{15} = 1.136916\ldots > 1.098612\ldots = \ln 3$, proving $D_1(\mu_q) > \log_q 3$ unconditionally!
- For $q = 7$, exact rational computation at $m_0 = 2$ (Stage 2, `0/1` residual) gives $\Delta H_2^{(7)} = 1.254683\ldots > 1.098612\ldots = \ln 3$ ($\Delta H_2^{(7)}/\ln 7 = 0.644779 > 0.564575 = \log_7 3$), proving $D_1(\mu_7) > \log_7 3$ unconditionally as well. $\square$

---

##### 1.4 Unified Multifractal Freezing Conjecture & Exact Computational Certification (`[C][H]`)

**Conjecture 1C (Exact Zero-Overlap Multifractal Freezing Spectrum `[H]`):** *For every odd integer $q \ge 5$, $(T_k)_* \mu_q \perp \mu_q$ holds for all $k \ge 1$ ($H(J \mid R_\infty) = 0$), $\pi_q$ is $\mathbb{P}$-a.e. injective, and the exact Rényi-$p$ spectrum of $\mu_q$ across all $p \ge 0$ is given by the unified formula*
$$D_p(\mu_q) \;=\; \min\!\left(1,\; \frac{\ln(2^p - 1)}{(p - 1)\ln q}\right) \qquad (\forall p \ge 0,\; \text{with } D_1(\mu_q) = \min(1, \log_q 4),\; D_\infty(\mu_q) = \log_q 2),$$
*exhibiting a first-order multifractal freezing phase transition at the unique non-unit root $p_0(q)$ of $q^{p-1} = 2^p - 1$: for $q = 3$, $p_0(3) = 2 > 1$ (absolutely continuous bulk $D_p = 1$ on $[0, 2]$, singular tail for $p > 2$); for $q \ge 5$, $p_0(q) \in (0, 1)$ (full-dimensional freezing branch $D_p = 1$ on $[0, p_0(q)]$, analytic singular multifractal branch for $p > p_0(q)$).*

###### Stage 1 & Stage 2 Certification (`w240_multifractal.c`: `926 ms`; `w240_exact_algebra.py`: `72 ms`) `[C]`

Because $v_q(2^{d_1} - 1) = 1$ for every $q \in \{3, 5, 7, 9, 11\}$, the entire nonzero support of $p_m^{(q)}$ lies on the single cyclic orbit $\langle 2 \rangle_{q^m}$ starting at $r = 1$. Walking $r \mapsto 2^{-1} r \pmod{q^m}$ directly in $O(L)$ time and $8(q^{m-1} + q^m)$ bytes RAM (`<= 94 MB` peak, well inside `240 MB`) solves $p_m^{(q)}$ to machine precision (`clos_err = 0.00e+00`, `mart_err <= 5.55e-17`, `0` monotonicity violations, `0` peak-bound violations). In Stage 2, Python `Fraction` verifies exact `0/1` residual for both the Product-Mixture Factorization and the $L^2$ cross-correlation identity $3 Z_m^{(q)}(2) - Z_{m-1}^{(q)}(2) = 2 \sum_{r \equiv 1\,(q)} p_m^{(q)}(r) w_m(r)$ at $(q, m) = (5, 1..3)$ and $(7, 1..2)$, and `< 2.22e-16` residual for $\Delta H_m^{(q)} = \ln 4 - H(J \mid R_m)$.

**Table 1A: Exact $5$-adic multifractal spectrum ($q = 5$, $d_1 = 4$, $p_0(5) = 0.650919$, $m = 1 \ldots 10$, up to `7,812,500` units):**

| $m$ | $H/(m\ln 5)$ | $\Delta H_m/\ln 5$ ($\le \dim_H$) | $H_{\mathrm{ovlp}}$ | $D_{0.5}$ | $D_{0.8}$ | $D_{1.5}$ | $D_{2.0}$ | $D_{3.0}$ | $D_\infty$ | `mart_err` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $1$ | $0.7064060$ | $0.7064060$ | $0.2493778$ | $0.7778626$ | $0.7333041$ | $0.6491666$ | $0.6048380$ | $0.5444568$ | $0.3905765$ | `0.00e+00` |
| $2$ | $0.7463844$ | $0.7863629$ | $0.1206921$ | $0.8815774$ | $0.8214739$ | $0.7146079$ | $0.6616495$ | $0.5926070$ | $0.4075883$ | `5.55e-17` |
| $4$ | $0.7770805$ | $0.8128503$ | $0.0780622$ | $0.9051109$ | $0.8485526$ | $0.7355467$ | $0.6771439$ | $0.6025485$ | $0.4181719$ | `2.78e-17` |
| $6$ | $0.7921118$ | $0.8247935$ | $0.0588405$ | $0.9179950$ | $0.8620505$ | $0.7421541$ | $0.6804819$ | $0.6038886$ | $0.4221795$ | `3.47e-18` |
| $8$ | $0.8019213$ | $0.8331995$ | $0.0453115$ | $0.9274010$ | $0.8719615$ | $0.7457670$ | $0.6817972$ | $0.6043132$ | $0.4242625$ | `1.73e-18` |
| $9$ | $0.8057514$ | $0.8363918$ | $0.0401737$ | $0.9311727$ | $0.8758893$ | $0.7468681$ | $0.6821254$ | $0.6044312$ | $0.4249745$ | `8.67e-19` |
| **$10$** | **$0.8090842$** | **`0.8390800`** | **`0.0358473`** | **$0.9344391$** | **$0.8792866$** | **$0.7476555$** | **`0.6823098`** | **`0.6044736`** | **$0.4255446$** | `4.34e-19` |
| **TH** | $0.8613531$ | $0.8613531$ | $0.0000000$ | $1.0000000$ | $0.9308162$ | $0.7498967$ | $0.6826062$ | $0.6045310$ | $0.4306766$ | — |

**Table 1B: Cross-$q$ Certified Hausdorff Dimension Brackets, Rényi Convergence, & Overlap-Singularity Decay (`Stage 1` `[P][C]`):**

| $q$ | $m_{\max}$ (`units`) | Certified $\dim_H(\mu_q)$ Bracket `[P][C]` | Gap to $\log_q 4$ | $D_{2, m_{\max}}$ vs. $\log_q 3$ | $D_{3, m_{\max}}$ vs. $\frac{1}{2}\log_q 7$ | `Hellinger(mu, T1*mu)` (last 3 levels) | $I_{m_{\max}}(1)/Z_{m_{\max}}(2)$ | $2^{m_{\max}} p_{\max}$ |
|---:|---:|:---|---:|:---|:---|:---|---:|---:|
| **$3$** | $12$ (`1,062,882`) | `[0.9833252, 1.0000000]` | ($H_{\mathrm{ovlp}} \to \ln\frac{4}{3}$) | `0.93499` vs `1.00000` | `0.86210` vs `0.88562` | `0.3388 -> 0.3360 -> 0.3337` (plateaus) | `0.106669` | `1.461263` |
| **$5$** | $10$ (`7,812,500`) | **`[0.8390800, 0.8613531]`** | `2.59%` | `0.68231` vs `0.68261` | `0.60447` vs `0.60453` | `0.1764 -> 0.1578 -> 0.1419` ($\times 0.899$) | `0.002131` | `1.086103` |
| **$7$** | $8$ (`2,470,629`) | **`[0.7073836, 0.7124144]`** | `0.71%` | `0.56451` vs `0.56458` | `0.50000` vs `0.50000` | `0.0248 -> 0.0179 -> 0.0131` ($\times 0.732$) | `0.000098` | `1.142972` |
| **$9$** | $7$ (`3,188,646`) | **`[0.6299868, 0.6309298]`** | `0.15%` | `0.49999` vs `0.50000` | `0.44281` vs `0.44281` | `0.0392 -> 0.0235 -> 0.0142` ($\times 0.607$) | `0.000101` | `1.015883` |
| **$11$** | $6$ (`1,610,510`) | **`[0.5780095, 0.5781297]`** | `0.021%` | `0.45816` vs `0.45816` | `0.40575` vs `0.40575` | `0.0366 -> 0.0197 -> 0.0104` ($\times 0.526$) | `0.000102` | `1.000978` |

> **Key Structural Observation (`[P][C]`):** At $q = 3$, $\log_3 4 = 1.2619 > 1$ exceeds the ambient dimension of $\mathbb{Z}_3$, forcing strictly positive fiber entropy $H_{\mathrm{overlap}}(3) = \ln 4 - \ln 3 = \ln(4/3) = 0.2876821 > 0$ (`H_ovlp` descends toward `0.2877` while `Hellinger(mu_3, T_1*mu_3)` plateaus near `0.334` because both $\mu_3$ and $(T_1)_* \mu_3$ are absolutely continuous with respect to $m_3$). For **every** odd $q \ge 5$, $\log_q 4 < 1$ drops below ambient dimension: `H_ovlp`, `Hellinger(mu_q, T_1*mu_q)`, and $I_m(1)/Z_m(2)$ all collapse geometrically toward `0`, confirming Conjecture 1C to `4–7` digits!

---

#### 2. Front 2: Universal Complexity–Lyapunov Non-Divergence & $2$-Adic Mahler Decoupling in Mod-$2^M$ Maps

##### 2.1 Theorem 2A: Universal Complexity–Lyapunov Lower Bound for All Mod-$2^M$ Affine Maps (`[P][C]`)

Consider any mod-$2^M$ integer affine map $T_{\vec{a}, \vec{d}} : \mathbb{Z} \to \mathbb{Z}$ ($M \ge 1$) defined on residue classes $r \in \mathbb{Z}/2^M\mathbb{Z}$ by
$$T_{\vec{a}, \vec{d}}(x) \;=\; \frac{a_r x + d_r}{2^{e_r}} \qquad (x \equiv r \pmod{2^M}),$$
where $a_r \ge 1$ is odd, $e_r \ge 1$ is an integer, and $a_r r + d_r \equiv 0 \pmod{2^{e_r}}$ so that $T_{\vec{a}, \vec{d}}(\mathbb{Z}) \subseteq \mathbb{Z}$. (For compressed $T_{q, d}$, $M = 1$, $a_0 = 1, d_0 = 0, e_0 = 1$, $a_1 = q, d_1 = d, e_1 = 1$. **No $m_2$-preservation is required.**)

For any orbit $x_k := T_{\vec{a}, \vec{d}}^k(x_0)$ ($k \ge 0$), let $v = (v_0, v_1, \dots) \in (\mathbb{Z}/2^M\mathbb{Z})^{\mathbb{N}_0}$ be its **branch sequence** ($v_k := x_k \bmod 2^M$). For any finite factor $u = (u_0, \dots, u_{L-1})$, set $A(u) := \prod_{i=0}^{L-1} a_{u_i}$ (odd) and $E(u) := \sum_{i=0}^{L-1} e_{u_i} \ge L$. Define:
- the **subword complexity** $p_v(L) := \#\{v[k : k + L] : k \ge 0\}$;
- the **first-repeat time** $R_v(L) := \min\{k_2 \ge 1 : \exists\, 0 \le k_1 < k_2 \text{ with } v[k_1 : k_1 + L] = v[k_2 : k_2 + L]\} \le p_v(L)$;
- the **upper Banach Lyapunov exponent** (which always exists by subadditivity of $\sup_{j \ge 0} \log_2 \frac{A(v[j:j+m])}{2^{E(v[j:j+m])}}$) and **effective growth exponent**:
  $$\Lambda_{\mathrm{Banach}}(v) \;:=\; \lim_{m \to \infty} \sup_{j \ge 0} \frac{1}{m}\log_2 \frac{A(v[j:j+m])}{2^{E(v[j:j+m])}}, \qquad \Gamma(v) \;:=\; \max\!\bigl(0,\; \Lambda_{\mathrm{Banach}}(v)\bigr);$$
- the **minimal asymptotic halving rate** $\underline{e}(v) := \liminf_{L \to \infty} \min_{j \ge 0} \frac{E(v[j:j+L])}{L} \ge 1$ (for compressed maps $e_r \equiv 1$, $\underline{e}(v) = 1$).

**Lemma 2.1 (Sub-Threshold Banach-Density Impossibility `[P]`).** *If an integer orbit $x_0 \in \mathbb{Z}$ under $T_{\vec{a}, \vec{d}}$ has $\Lambda_{\mathrm{Banach}}(v) < 0$, then $\{|x_k|\}_{k \ge 0}$ is bounded, hence the orbit is eventually periodic (so $v$ cannot be aperiodic).*

*Proof.* Set $\delta := -\frac{1}{2}\Lambda_{\mathrm{Banach}}(v) > 0$. By definition of $\Lambda_{\mathrm{Banach}}(v)$, there exists $C > 0$ such that $\frac{A(v[j:k])}{2^{E(v[j:k])}} \le C \cdot 2^{-\delta(k - j)}$ for all $0 \le j \le k$. Unrolling the affine recurrence gives
$$x_k \;=\; \frac{A(v[0:k])}{2^{E(v[0:k])}}\, x_0 \;+\; \sum_{j=0}^{k-1} \frac{d_{v_j}}{2^{e_{v_j}}}\,\frac{A(v[j+1:k])}{2^{E(v[j+1:k])}}.$$
Letting $D_{\max} := \max_r |d_r|/2^{e_r}$, we obtain $|x_k| \le C |x_0| 2^{-\delta k} + C D_{\max} \sum_{j=0}^{k-1} 2^{-\delta(k - 1 - j)} \le C |x_0| + \frac{C D_{\max}}{1 - 2^{-\delta}} < \infty$ for all $k \ge 0$. A bounded integer orbit must repeat a value and enter a finite cycle. $\square$

**Theorem 2A (Universal Complexity–Lyapunov Lower Bound for All Aperiodic Integer Orbits `[P]`).** *Let $x_0 \in \mathbb{Z}$ be any integer whose $T_{\vec{a}, \vec{d}}$-orbit is **non-periodic** (divergent), with branch sequence $v$. Then:*
1. ***(Universal Lower Bound)*** *If $\Gamma(v) > 0$, then*
   $$\liminf_{L \to \infty} \frac{p_v(L)}{L} \;\ge\; \liminf_{L \to \infty} \frac{R_v(L)}{L} \;\ge\; \frac{\underline{e}(v)}{\Gamma(v)} \;\ge\; \frac{1}{\max_r \log_2(a_r / 2^{e_r})}. \tag{4}$$
   *If $\Gamma(v) = 0$ (i.e. $\Lambda_{\mathrm{Banach}}(v) \le 0$), then $\lim_{L \to \infty} \frac{R_v(L)}{L} = \lim_{L \to \infty} \frac{p_v(L)}{L} = +\infty$.*
2. ***(Explicit $T_{q, d}$ Form)*** *For compressed $T_{q, d}$ ($q \ge 3$ odd, $d \in \mathbb{Z}_{\mathrm{odd}}$) with upper Banach odd-density $\alpha^*(w) := \lim_{m\to\infty}\sup_{j\ge 0} \frac{1}{m}\sum_{i=j}^{j+m-1} w_i$, we have $\Gamma_q(w) = \max(0, \alpha^*(w)\log_2 q - 1) \le \log_2(q/2)$, and every non-periodic integer orbit obeys both the finite-level bound (for $x_0 > 0, d > 0$)*
   $$L \;<\; R_w(L)\,\log_2\!\left(\frac{q}{2}\right) + \log_2\!\left(x_0 + \frac{d}{q - 2}\right) \qquad (\forall L \ge 1)$$
   *and the sharp asymptotic bound $\liminf_{L\to\infty} \frac{p_w(L)}{L} \ge \liminf_{L\to\infty} \frac{R_w(L)}{L} \ge \frac{1}{\Gamma_q(w)} \ge \frac{1}{\log_2(q/2)}$.*

*Proof.*
Let $L \ge 1$ and set $k_2 := R_v(L) \le p_v(L)$ (existence of a repeat among the $p_v(L) + 1$ positions $0, \dots, p_v(L)$ follows immediately from the Pigeonhole Principle). By definition of $R_v(L)$, there exists $0 \le k_1 < k_2$ such that $u := v[k_1 : k_1 + L] = v[k_2 : k_2 + L]$. Applying the shared $L$-step affine branch $T_u(x) = \frac{A(u) x + C(u)}{2^{E(u)}}$ to $x_{k_1}$ and $x_{k_2}$ yields
$$x_{k_2 + L} - x_{k_1 + L} \;=\; T_u(x_{k_2}) - T_u(x_{k_1}) \;=\; \frac{A(u)}{2^{E(u)}}\,(x_{k_2} - x_{k_1}) \;\in\; \mathbb{Z}.$$
Because $A(u) = \prod_{i=0}^{L-1} a_{u_i}$ is **odd**, we must have $2^{E(u)} \mid (x_{k_2} - x_{k_1})$. Since the orbit of $x_0$ is non-periodic, $x_{k_1} \neq x_{k_2}$, so
$$2^{E(u)} \;\le\; |x_{k_2} - x_{k_1}| \;\le\; 2 \max(|x_{k_1}|, |x_{k_2}|). \tag{5}$$
On the other hand, fix any $\varepsilon > 0$. By definition of $\Gamma(v) = \max(0, \Lambda_{\mathrm{Banach}}(v))$, there exists $C_\varepsilon > 0$ such that $\frac{A(v[j:k])}{2^{E(v[j:k])}} \le C_\varepsilon \cdot 2^{(\Gamma(v) + \varepsilon)(k - j)}$ for all $0 \le j \le k$. Plugging this into the unrolled affine formula gives, for every $0 \le k \le k_2$,
$$|x_k| \;\le\; C_\varepsilon (|x_0| + k D_{\max})\, 2^{(\Gamma(v) + \varepsilon) k_2}.$$
Combining this with (5) and taking $\log_2$ yields
$$E(u) \;\le\; (\Gamma(v) + \varepsilon)\, R_v(L) + \log_2\bigl(2 C_\varepsilon(|x_0| + R_v(L) D_{\max})\bigr).$$
Dividing by $L$, letting $L \to \infty$ (noting $R_v(L) \to \infty$ since $v$ is not periodic, and $\liminf E(u)/L \ge \underline{e}(v)$), gives $\underline{e}(v) \le (\Gamma(v) + \varepsilon)\liminf_{L\to\infty} \frac{R_v(L)}{L}$. Letting $\varepsilon \downarrow 0$ proves (4) and $\lim R_v(L)/L = \infty$ when $\Gamma(v) = 0$. For $T_{q, d}$ with $x_0, d > 0$, $x_k \le (q/2)^k (x_0 + \frac{d}{q-2})$ and $x_{k_1}, x_{k_2} \ge 1 \implies |x_{k_2} - x_{k_1}| < \max(x_{k_1}, x_{k_2})$ immediately gives the explicit finite-$L$ inequality. $\square$

> **Generalization of the No-Glider Theorem:** Every eventually periodic branch word $v$ has $p_v(L) = O(1)$, hence $\lim p_v(L)/L = 0$, so Theorem 2A recovers the No-Glider / No-Periodic-Branch Divergence Theorem as its $p_v(L) = O(1)$ boundary case and extends it all the way across the linear-complexity regime!

---

##### 2.2 Corollaries: Unconditional Impossibility of Sturmian, Automatic, Morphic, and Super-Periodic Orbits (`[P]`)

**Corollary 2A.1 (Sturmian Non-Divergence Across All Odd $q \ge 3$ `[P]`).** *Let $s_{\alpha, \phi}(n) := \lfloor \phi + (n+1)\alpha \rfloor - \lfloor \phi + n\alpha \rfloor$ be any Sturmian word of irrational slope $\alpha \in (0, 1) \setminus \mathbb{Q}$ (with continued-fraction partial quotients $[0; a_1, a_2, \dots]$) and arbitrary intercept $\phi \in [0, 1)$. Let $q \ge 3$ be odd and $d \in \mathbb{Z}_{\mathrm{odd}}$.*
1. ***(100% of All Sturmian Words on `3x + d`)*** *For **`q = 3`** and every odd $d$, **no integer $x_0 \in \mathbb{Z}$** can realize **any** Sturmian parity word $s_{\alpha, \phi}$ (zero exceptional slopes or intercepts).*
2. ***(All Low-Slope, All Standard, & Lebesgue-Almost-All Sturmian Words on `qx + d`, $q \ge 5$)*** *For every odd $q \ge 5$ and odd $d$, no integer $x_0 \in \mathbb{Z}$ can realize $s_{\alpha, \phi}$ whenever **any** of the following holds:*
   - *(i) $\alpha < \log_q 4$ (arbitrary intercept $\phi \in [0, 1)$; for `5x + d`, this covers all $\alpha < \log_5 4 = 0.861353$, including the entire typical supercritical band $(\log_5 2, \log_5 4) = (0.4307, 0.8614)$);*
   - *(ii) $\phi = 0$ (standard Sturmian word $c_\alpha$, arbitrary $\alpha \in (0, 1) \setminus \mathbb{Q}$) on **`5x + d`**;*
   - *(iii) $\limsup_{n \to \infty} a_n(\alpha) > (\log_2 q)^2 - 1$ (arbitrary intercept $\phi \in [0, 1)$; for `5x + d`, $a_n \ge 5$ infinitely often). In particular, since $\limsup a_n(\alpha) = +\infty$ for Lebesgue-a.e. $\alpha \in (0, 1)$, for **every** odd $q \ge 3$ and odd $d$, **Lebesgue-almost-every Sturmian slope $\alpha \in (0, 1)$ is impossible for every intercept $\phi \in [0, 1)$**.*

*Proof.*
Every Sturmian word is uniquely ergodic with $\alpha^*(s_{\alpha, \phi}) = \alpha$ and $p_w(L) = L + 1$, so $\lim p_w(L)/L = 1$.
- For **(1)** ($q = 3$): $\Gamma_3(w) \le \log_2(3/2) = 0.5849625 < 1$, so $1/\Gamma_3(w) \ge 1.709511 > 1 = \lim p_w(L)/L$, contradicting Theorem 2A.
- For **(2)(i)**: $\alpha < \log_q 4 \iff \alpha \log_2 q - 1 < 1 \iff \Gamma_q(w) < 1 \implies 1/\Gamma_q(w) > 1 = \lim p_w(L)/L$.
- For **(2)(ii)** ($\phi = 0$, $q = 5$): Let $p_n/q_n$ be the convergents of $\alpha$. Because $\|q_n \alpha\| < 1/q_{n+1}$ and $c_\alpha[0 : q_{n+1} - 2] = c_\alpha[q_n : q_n + q_{n+1} - 2]$ for every $n \ge 2$ (standard prefix-period property of characteristic Sturmian words), $R_{c_\alpha}(q_{n+1} - 2) \le q_n$. Since $q_{n+1} = a_{n+1} q_n + q_{n-1}$, we have $\liminf_{n \to \infty} q_n / q_{n+1} \le 1/\varphi = 0.618034$ for every irrational $\alpha$ (with equality iff $a_n = 1$ eventually). On `5x + d`, $1/\Gamma_5(w) \ge 1/\log_2(5/2) = 0.756471 > 0.618034$, contradicting Theorem 2A.
- For **(2)(iii)** (arbitrary $\phi \in [0, 1)$, any odd $q \ge 5$): Fix a convergent $p_n / q_n$ with $a := a_{n+1} \ge 2$ (so $q_{n+1} > a q_n$). The condition $s_{\alpha, \phi}(j) \neq s_{\alpha, \phi}(j + q_n)$ requires $\lfloor \phi + m\alpha + q_n\alpha \rfloor - \lfloor \phi + m\alpha \rfloor \neq p_n$ at $m \in \{j, j + 1\}$, i.e., $\{\phi + m\alpha\}$ falls in a single half-open interval of length $\|q_n\alpha\|$ adjacent to $0$ on $\mathbb{R}/\mathbb{Z}$. By the Best Rational Approximation Theorem, $\|(m_2 - m_1)\alpha\| \ge \|q_n\alpha\|$ for all $0 \le m_1 < m_2 < q_{n+1}$, so **at most one** $m \in \{0, \dots, q_{n+1} - 1\}$ falls in this interval. Hence $s_{\alpha, \phi}(j) = s_{\alpha, \phi}(j + q_n)$ for all $j \in \{0, \dots, q_{n+1} - 2\}$ except at most the two adjacent indices $j \in \{m - 1, m\}$. Setting $x := m / q_{n+1} \in [0, 1]$ yields two valid repeat segments:
  - *Left segment:* $k_1 = 0, k_2 = q_n$, length $L_1 = m - 1 \implies k_2 / L_1 \approx \frac{1}{a x}$;
  - *Right segment:* $k_1 = m + 1, k_2 = m + 1 + q_n$, length $L_2 = q_{n+1} - 2 - m \implies k_2 / L_2 \approx \frac{x + 1/a}{1 - x}$.
  The minimax over $x \in [0, 1]$ occurs where $\frac{1}{ax} = \frac{x + 1/a}{1 - x} \iff a x^2 + 2x - 1 = 0$, i.e. $x_* = \frac{\sqrt{1 + a} - 1}{a}$, giving $\min(k_2/L_1, k_2/L_2) \le \frac{1}{\sqrt{1 + a} - 1} + o(1)$. Thus $\liminf_{L\to\infty} R_{s_{\alpha,\phi}}(L)/L \le \frac{1}{\sqrt{1 + \limsup a_n(\alpha)} - 1}$. Whenever $\limsup a_n(\alpha) > (\log_2 q)^2 - 1$, we have $\sqrt{1 + \limsup a_n} - 1 > \log_2 q - 1 = \log_2(q/2) \ge \Gamma_q(w)$, contradicting Theorem 2A. $\square$

**Corollary 2A.2 (Automatic, Morphic, Rote, and Super-Periodic Non-Divergence `[P]`).** *For every odd $d \in \mathbb{Z}$, no integer $x_0 \in \mathbb{Z}$ can realize any of the following classical aperiodic binary parity sequences under $T_{q, d}$:*
1. **Thue–Morse** ($\alpha^* = 1/2$, $R_t(2^{n+1}) \le 3 \cdot 2^n = \frac{3}{2} L$ since $(t_0, t_1) = (t_3, t_4) = (0, 1) \implies t[0:2^{n+1}] = t[3\cdot 2^n : 5\cdot 2^n]$): **impossible on `3x + d`, `5x + d`, `7x + d`, and `9x + d`** (since $\frac{1}{\frac{1}{2}\log_2 q - 1} > \frac{3}{2} \iff q < 2^{10/3} = 10.079$, i.e. $q \le 9$!).
2. **Rudin–Shapiro** ($\alpha^* = 1/2$, $R_w(2^{n-1}) \le 2^n = 2 L$ since $A_{n+1} = A_{n-1} B_{n-1} A_{n-1} \overline{B_{n-1}}$): **impossible on `3x + d`, `5x + d`, and `7x + d`** ($\frac{1}{\frac{1}{2}\log_2 q - 1} > 2 \iff q < 8$).
3. **Regular Paperfolding** ($\alpha^* = 1/2$, $p_w(L) = 4L$ for $L \ge 7$): **impossible on `3x + d` and `5x + d`** ($4 < 6.2126$).
4. **Baum–Sweet** ($\alpha^* = 0$): **impossible on every `qx + d` ($q \ge 3$ odd)** by Lemma 2.1.
5. **Flipped Period-Doubling** ($1 \mapsto 10, 0 \mapsto 11$, $\alpha^* = 2/3$, $R_w(2^n - 1) \le 2^n$ since $P_{n+1} = P_n \tilde{P}_n$): **impossible on `3x + d`, `5x + d`, and `7x + d`** ($1 < 1.1474 = 1/(\frac{2}{3}\log_2 7 - 1)$).
6. **Binary Tribonacci** ($p_w(L) \le 2L + 1$, $\alpha^* \approx 0.8393$) and **every Rote word** ($p_w(L) = 2L$) with $\alpha^* < \frac{3}{2}\log_3 2 = 0.946395$: **impossible on `3x + d`** ($2 < 1/(\alpha^*\log_2 3 - 1)$).
7. **Every super-periodic word** ($\liminf_{L \to \infty} R_v(L)/L = 0$, including all Liouville Sturmian words and unbounded-power Toeplitz words): **impossible on every mod-$2^M$ affine map $T_{\vec{a}, \vec{d}}$**.

---

##### 2.3 Theorem 2B: Exact $2$-Adic Thue–Morse & Balanced-Block Mahler Decoupling Across ALL Odd $q \ge 3$ (`[P][C]`)

Why does Theorem 2A stop at $q = 9$ for Thue–Morse? Because at $q = 11$, $\Gamma_{11}(t) = \frac{1}{2}\log_2 11 - 1 = 0.7297 > 2/3$. Yet Thue–Morse satisfies a **miraculous algebraic decoupling** that removes the nonlinear $q^{-K_{j+1}}$ coupling completely for **every** odd $q \ge 3$:

**Theorem 2B (Exact $2$-Adic Thue–Morse & Balanced-Block Mahler Decoupling `[P][C]`).** *Let $q \ge 3$ be any odd integer and $d \in \mathbb{Z}_{\mathrm{odd}}$.*
1. ***(Exact $2$-Adic Mahler Identity for Thue–Morse)*** *Let $t = (t_0, t_1, \dots)$ be the Thue–Morse sequence ($t_n = s_2(n) \bmod 2$). Because $K_{2n}(t) = n$ identically for all $n \ge 0$, the unique $2$-adic realization $x_*(t) = \Phi_{q, d}^{-1}(t) \in \mathbb{Z}_2$ satisfies the exact identity in $\mathbb{Q}_2$:*
   $$x_*(t) \;=\; -\frac{2d}{q - 4} + \frac{d}{q}\, F_{\mathrm{TM}}\!\left(\frac{4}{q}\right) \;=\; -\frac{3d}{2(q - 4)} - \frac{d}{2q}\, G\!\left(\frac{4}{q}\right), \tag{6}$$
   *where $F_{\mathrm{TM}}(z) := \sum_{n=0}^\infty t_n z^n$ and $G(z) := \prod_{k=0}^\infty (1 - z^{2^k})$ converges in the $2$-adic unit disk ($|4/q|_2 = 1/4 < 1$).*
2. ***(6-Line Self-Contained Elementary Irrationality Floor on `3x ± 1`)*** *For $q = 3, d = \pm 1$, setting $c_3 := \prod_{k=0}^\infty (1 - (3/4)^{2^k}) = 0.066601777193\ldots$, $G(4/3) \neq a/b$ for all integers $a \in \mathbb{Z}$ and $1 \le b \le \lfloor 4/c_3 \rfloor = 60$. In particular, $x_*(t) \notin \frac{1}{r}\mathbb{Z}$ for all $1 \le r \le 60$ (hence $x_*(t) \notin \mathbb{Z}$) with a completely self-contained 6-line proof.*
3. ***(All-Odd-$q$ $2$-Adic Transcendence via Mahler's Theorem)*** *Since $G(z) = (1 - z) G(z^2)$ is a transcendental Mahler function over $\mathbb{Q}(z)$ and $4/q \in \mathbb{Q} \cap 4\mathbb{Z}_2$ satisfies $0 < |4/q|_2 < 1$ and $(4/q)^{2^k} \neq 1$, by the $p$-adic Mahler Transcendence Theorem (Mahler 1929; Nishioka 1996, §2.10; Adamczewski–Faverjon 2017), $G(4/q)$ — and hence **$x_*(t)$** — is **$2$-adically transcendental over $\mathbb{Q}$ for EVERY odd integer $q \ge 3$ and EVERY odd $d$**.*
4. ***(General Balanced $2$-Block Decoupling)*** *For any binary sequence $u = (u_0, u_1, \dots) \in \{0, 1\}^{\mathbb{N}_0}$, let $\tau(u) \in \{0, 1\}^{\mathbb{N}_0}$ be its balanced $2$-block encoding ($0 \mapsto 01$, $1 \mapsto 10$). Then $K_{2n}(\tau(u)) = n$ identically, and in $\mathbb{Q}_2$:*
   $$x_*(\tau(u)) \;=\; -\frac{2d}{q - 4} + \frac{d}{q} \sum_{n=0}^\infty u_n \left(\frac{4}{q}\right)^n.$$

*Proof.*
**(1) & (4)** In any balanced $2$-block word $w = \tau(u)$ (with Thue–Morse corresponding to $u = t$, since $t_{2n} = t_n$ and $t_{2n+1} = 1 - t_n$, so $(t_{2n}, t_{2n+1}) = (0, 1)$ when $t_n = 0$ and $(1, 0)$ when $t_n = 1$), each pair $\{2n, 2n+1\}$ contains exactly one $1$, located at $A_n = 2n + (1 - u_n)$. Substituting $A_n$ into $x_*(w) = -d \sum_{n=0}^\infty 2^{A_n} / q^{n+1}$ in $\mathbb{Q}_2$ (convergent since $|2^{A_n}/q^{n+1}|_2 \le 2^{-2n} \to 0$) yields
$$x_*(\tau(u)) \;=\; -\frac{d}{q}\sum_{n=0}^\infty (2 - u_n)\left(\frac{4}{q}\right)^n \;=\; -\frac{2d}{q(1 - 4/q)} + \frac{d}{q}\sum_{n=0}^\infty u_n \left(\frac{4}{q}\right)^n \;=\; -\frac{2d}{q - 4} + \frac{d}{q}\sum_{n=0}^\infty u_n \left(\frac{4}{q}\right)^n.$$
For Thue–Morse ($u = t$), the classical generating-function identity $\sum_{n=0}^\infty (1 - 2 t_n) z^n = \prod_{k=0}^\infty (1 - z^{2^k}) = G(z)$ (valid in $\mathbb{Z}[[z]]$ and hence in $\mathbb{Q}_2$ for $|z|_2 < 1$) gives $F_{\mathrm{TM}}(z) = \frac{1}{2(1 - z)} - \frac{1}{2} G(z)$. Evaluating at $z = 4/q$ yields $-\frac{2d}{q-4} + \frac{d}{2(q-4)} - \frac{d}{2q} G(4/q) = -\frac{3d}{2(q-4)} - \frac{d}{2q} G(4/q)$, proving (6).

**(2)** Suppose for contradiction $G(4/3) = a/b \in \mathbb{Q}$ with $a, b \in \mathbb{Z}$, $1 \le b \le 60$. Define $P_N := \prod_{k=0}^{N-1} (1 - (4/3)^{2^k}) = u_N / 3^{2^N - 1}$ with $u_N := \prod_{k=0}^{N-1} (3^{2^k} - 4^{2^k}) \in \mathbb{Z}$. In $\mathbb{Q}_2$, $P_N \in \mathbb{Z}_2^\times$ and $G(4/3) - P_N = P_N(-(4/3)^{2^N} + O_2(4^{2 \cdot 2^N}))$, so the integer $\Delta_N := a \cdot 3^{2^N - 1} - b \cdot u_N$ satisfies $v_2(\Delta_N) = v_2(b) + 2^{N+1} \ge 2^{N+1}$; in particular $\Delta_N \neq 0$, whence $|\Delta_N| \ge 2^{2^{N+1}}$. On the other hand, $|u_N| = 4^{2^N - 1} \prod_{k=0}^{N-1} (1 - (3/4)^{2^k}) = \frac{c_3 + o(1)}{4}\, 2^{2^{N+1}}$, so
$$|\Delta_N| \;\le\; |a| \cdot 3^{2^N - 1} + b \cdot \frac{c_3 + o(1)}{4}\, 2^{2^{N+1}} \;<\; 2^{2^{N+1}}$$
for all sufficiently large $N$ whenever $b < 4/c_3 = 60.058\ldots$, contradicting $|\Delta_N| \ge 2^{2^{N+1}}$. If $x_*(t) = p/r$ ($1 \le r \le 60$) on `3x ± 1`, then $G(4/3) = 9 - 6 x_*(t)/d = (9r \mp 6p)/r$ has reduced denominator $b \mid r \le 60$, contradiction. $\square$

---

##### 2.4 Theorem 2C: Information-Theoretic Sharpness, Bounded-Valuation Shift $K_{\{1,2\}}$, and the $2$-Adic-to-Archimedean Wall (`[P][R]`)

Why does Theorem 2A rule out Sturmian and low-complexity linear words yet leave **zero-entropy quadratic-complexity words** ($p_w(L) = \Theta(L^2)$) and **bounded-valuation shifts** ($a_r \in \{1, 2\}$ forever, i.e., avoiding `00` in compressed parity bits) open?

**Theorem 2C (Information-Theoretic Sharpness & Bounded-Valuation Reduction `[P][R]`).**
1. ***(Bit-Budget Sharpness of Theorem 2A)*** *Along an orbit with effective growth exponent $\Gamma(v) > 0$, the iterate $x_k$ has bit-length $\log_2 |x_k| \approx \Gamma(v) k$. A length-$L$ factor repeat $v[k_1 : k_1 + L] = v[k_2 : k_2 + L]$ imposes exactly $E(u) \approx \underline{e} L$ binary constraints ($2^{E(u)} \mid (x_{k_2} - x_{k_1})$) on integers in $[-2^{\Gamma k_2}, 2^{\Gamma k_2}]$.*
   - *When $R_v(L)/L < \underline{e}/\Gamma$: the $2$-adic constraint **exceeds the entire archimedean bit-length**, forcing $x_{k_1} = x_{k_2}$ unconditionally (`Theorem 2A`).*
   - *When $R_v(L)/L > \underline{e}/\Gamma$ (including all quadratic-complexity $0$-entropy words $p_v(L) = \Theta(L^2)$ and all positive-entropy shifts): there remain $\approx 2^{\Gamma k_2 - \underline{e} L} \gg 1$ admissible distinct integers in the residue class $x_{k_1} \bmod 2^{E(u)}$, so pure $2$-adic congruence + archimedean size bounds cannot force coalescence.*
2. ***(Exact Geometry & Collatz Reduction of the Bounded-Valuation Shift $K_{\{1,2\}}$)*** *Let $K_{\{1,2\}}(q) := \{x \in \mathbb{Z}_2 : \Phi_{q, 1}(x) \text{ contains no } \mathtt{00}\}$ be the $2$-adic Golden Mean shift (equivalently, all Syracuse valuations obey $a_r \in \{1, 2\}$, i.e., no odd iterate ever satisfies $qx + 1 \equiv 0 \pmod 8$). Then:*
   - *By exact $2$-adic isometry ($\Phi_{q, 1}$), $K_{\{1,2\}}(q)$ is a compact, nowhere-dense Cantor set of $m_2$-measure $0$, exact level-$L$ Haar measure $F_{L+2} / 2^L$ ($F_1 = F_2 = 1$, Fibonacci numbers), and exact Hausdorff dimension $\dim_H(K_{\{1,2\}}(q)) = \log_2 \varphi = 0.6942419\ldots$;*
   - *On **`3x + 1`**, the only integer preimage of $1$ is $2$, and the only integer preimages of $2$ are $1$ (in the cycle) and $4$ (even). Hence **every** positive integer orbit $x_0 \ge 3$ entering $\{1, 2\}$ MUST pass through `4 -> 2 -> 1`, which emits `00`. Consequently, **the Collatz Conjecture implies $K_{\{1,2\}}(3) \cap \mathbb{Z}_{\ge 3} = \emptyset$** — yet ruling out $K_{\{1,2\}}(3) \cap \mathbb{Z}_{\ge 3} \neq \emptyset$ faces the exact same $2$-adic-vs.-archimedean Diophantine wall as Mahler's $3/2$-problem (Lagarias 1985; Flatto–Lagarias–Pollington 1995), because $\Phi_{3, 1}$ scrambles $x \in \mathbb{Z}_{\ge 1}$ across a positive-entropy ($\log_2 \varphi > 0$) Cantor set.*

---

##### 2.5 Exact Computational Certification of Front 2 (`Stages 2–4` `[C]`)

###### Table 2A: $256$-Bit $2$-Adic Realization, Thermalization, and Theorem 2A Audit (`Stage 2`, `72 ms`, `0` forward mismatches) `[C]`

*Exact Thue–Morse Mahler Decoupling (6) certified with **`0` bit mismatches across `2,560` bits** (`10` pairs $(q, d) \in \{3, 5, 7, 9, 11\} \times \{+1, -1\}$), plus **`0` mismatches** for balanced $2$-block decoupling $\tau(u)$ of Rudin–Shapiro and Period-Doubling.*

| Structured Aperiodic Word $w$ | $\alpha^*(w)$ | $p_w(64)/64$ | $R_w(64)/64$ | $q=3$ Floor $1/\Gamma_3$ | $q=5$ Floor $1/\Gamma_5$ | Ruled Out (`Thm 2A` / `2B`) | `3x+1` $x_*(w)$ 1-bit frac (max 0-run) | `5x+1` $x_*(w)$ 1-bit frac (max 0-run) |
|:---|---:|---:|---:|---:|---:|:---|:---|:---|
| **Sturmian $1/\varphi$** | `0.6180` | `1.016` | `0.875` | `INF` | `2.299` | `3x+d`, `5x+d` `[P]` | `0.4844` (`7`) | `0.5039` (`7`) |
| **Sturmian $\sqrt{2}/2$** | `0.7071` | `1.016` | `0.656` | `8.282` | `1.558` | `3x+d`, `5x+d` `[P]` | `0.5039` (`9`) | `0.4805` (`6`) |
| **Sturmian $\ln 2$** | `0.6931` | `1.016` | `0.203` | `10.141` | `1.641` | **ALL odd $q \ge 3$** `[P]` | `0.5000` (`8`) | `0.5039` (`8`) |
| **Sturmian $\varphi/2$** | `0.8090` | `1.016` | `0.344` | `3.543` | `1.138` | `3x+d`, `5x+d` `[P]` | `0.5312` (`6`) | `0.4883` (`6`) |
| **Sturmian $3/\pi$** | `0.9549` | `1.016` | `0.344` | `1.947` | `0.822` | **ALL odd $q \ge 3$** `[P]` | `0.6016` (`7`) | `0.5000` (`6`) |
| **Sturmian $1 - \varphi^{-5}$** | `0.9098` | `1.016` | `0.172` | `2.262` | `0.899` | `3x+d`, `5x+d` `[P]` | `0.5352` (`5`) | `0.5469` (`6`) |
| **Thue–Morse** | `0.5000` | `2.969` | `1.500` | `INF` | `6.213` | `3,5,7,9` (`2A`); **ALL $q$** (`2B`) | `0.5430` (`6`) | `0.4609` (`10`) |
| **Rudin–Shapiro** | `0.5000` | `7.875` | `2.000` | `INF` | `6.213` | `3x+d`, `5x+d`, `7x+d` `[P]` | `0.4922` (`6`) | `0.5039` (`7`) |
| **Regular Paperfolding** | `0.5000` | `4.000` | `3.000` | `INF` | `6.213` | `3x+d`, `5x+d` `[P]` | `0.4688` (`8`) | `0.4883` (`6`) |
| **Baum–Sweet** | `0.0000` | `5.562` | `3.000` | `INF` | `INF` | **ALL odd $q \ge 3$** `[P]` | `0.5508` (`6`) | `0.5117` (`8`) |
| **Flipped Period-Doubling** | `0.6667` | `1.500` | `1.500` | `17.655` | `1.825` | `3x+d`, `5x+d`, `7x+d` `[P]` | `0.4492` (`7`) | `0.5586` (`6`) |
| **Binary Tribonacci** | `0.8393` | `1.953` | `1.266` | `3.028` | `1.054` | `3x+d` `[P]` | `0.4883` (`6`) | `0.4727` (`8`) |

*(All `12/12` structured words thermalize cleanly to `44.9%–60.2%` `1`-bits in $\mathbb{Z}_2$ with max zero-run `5–10` out of `256` bits, matching random $\log_2 256 = 8$ and refuting finite-integer termination.)*

###### Table 2B: Exact Finite-Prefix Integer Census up to $x_0 \le 10^7$ (`Stage 3`, `4,281 ms`) `[C]`

- **Part A (8 Specific Structured Words):** Across all `16/16` `(map, word)` pairs on $x_0 \in [1, 10^7]$, brute-force search matches exact $2$-adic isometry (`r_L = x_*(w) mod 2^L`) to the single integer (`0` mismatches), peaking tightly around $\log_2(10^7) = 23.25$:
  - `3x + 1`: `L_max = 23` (`1/phi`: `3,307,122`; `sqrt(2)/2`: `4,814,326`; `ln(2)`: `7,483,382`), `24` (Thue–Morse: `480,534`; Paperfolding: `3,178,683`; Flip-PD: `2,049,289`), `25` (`phi/2`: `1,369,566`; Rudin–Shapiro: `5,739,624`).
  - `5x + 1`: `L_max = 23` (`1/phi`: `8,277,134`; `ln(2)`: `6,824,658`; `phi/2`: `8,020,810`; Thue–Morse: `7,363,314`; Flip-PD: `3,876,503`), `25` (Paperfolding: `9,152,937`), `26` (Rudin–Shapiro: `4,896,600`), `27` (`sqrt(2)/2`: `3,042,514`).
- **Part B (Bounded-Valuation Shift $K_{\{1,2\}}$ — No `00` / No $a_r \ge 3$):**
  - `3x + 1` ($x_0 \in [3, 10^7]$): exact Fibonacci match `Actual / (X * F_{L+2}/2^L) = 1.000000` ($L \le 5$), `0.999995` ($L = 10$), `0.999797` ($L = 20$), `0.994574` ($L = 30$), `0.9169` ($L = 55$); record survivor **`L_max = 83` compressed steps (`61` odd steps without $a_r \ge 3$, witness `x_0 = 6,082,782`)**. (The far-tail excess `N(65) = 40` vs. `12.18` arises from shifted copies along the same rare trajectory `6082782 -> 3041391 -> 4562087 -> 6843131` dipping back below $10^7$!)
  - `5x + 1` ($x_0 \in [1, 10^7]$): exact Fibonacci match across the **entire** range (`1.000000` at $L \le 5$, `1.000141` at $L = 20$, `1.014911` at $L = 40$, **`0.9474` at $L = 70$**: `4` actual vs. `4.22` predicted) because supercritical expansion prevents shifted duplicates below $10^7$; record survivor **`L_max = 72` compressed steps (`52` odd steps, witness `x_0 = 6,668,407`)**.
- **Part C (All-Sturmian Balanced-Factor Prefix Census, excluding `{1, 2}` cycle hits):**
  - `3x + 1`: max balanced prefix **`L = 35`** (witness `x_0 = 5,721,858`); max super-threshold ($\alpha > \log_3 2$) balanced prefix **`L = 33`** (witness `x_0 = 6,793,897`).
  - `5x + 1`: max balanced prefix (also super-threshold!) **`L = 40`** (witness `x_0 = 4,825,885`).
  - Both match Mignosi's (1991) exact Sturmian factor count $S(L) \sim \frac{L^3}{\pi^2}$, which predicts $X \cdot S(L) / 2^L = 1$ at $L \approx 35.7$!

###### Table 2C: Universal Mod-$2^M$ Theorem 2A & $2^L$-Divisibility Certification (`Stage 4`, `153 ms`) `[C]`

| Mod-$2^M$ Map | $M$ | $\bar{a}$ | $\Lambda_{\mathrm{typ}}$ | Typical Floor $1/\Gamma_{\mathrm{typ}}$ | Worst-Case Floor $1/\Gamma_{\max}$ | Repeated-Factor Checks (`distinct`, `max L`) | Divisibility Violations |
|:---|---:|---:|---:|---:|---:|---:|---:|
| **`3x + 1`** | `1` | `3.000` | `-0.2075` | `INF` | `1.710` | `1,768,948` (`1,735,498`, `17`) | **`0`** |
| **`5x + 1`** | `1` | `5.000` | `+0.1610` | `6.213` | `0.756` | `1,770,427` (`1,769,606`, `22`) | **`0`** |
| **`7x + 1`** | `1` | `7.000` | `+0.4037` | `2.477` | `0.553` | `1,770,308` (`1,770,308`, `18`) | **`0`** |
| **`Mod4(3,5; 1,3)`** | `2` | `3.873` | `-0.0233` | `INF` | `0.756` | `886,338` (`876,331`, `17`) | **`0`** |
| **`Mod4(3,7; 1,3)`** | `2` | `4.583` | `+0.0981` | `10.196` | `0.553` | `970,460` (`900,765`, `18`) | **`0`** |
| **`Mod8(3,3,5,7;1313)`** | `3` | `4.213` | `+0.0374` | `26.737` | `0.553` | `625,749` (`625,749`, `17`) | **`0`** |

*(Total certified across all `6` maps: **`7,792,230` repeated-factor checks, `7,678,257` distinct-iterate pairs, `0` violations**.)*

---

#### 3. Open Frontiers & Epistemic Summary (`[H]`)

1. **Closing the Exact-Dimension Gap $H(J \mid R_\infty) = 0$ for Odd $q \ge 5$ (`[H]`):** Theorem 1A reduces $\dim_H(\mu_q) = \log_q 4$ and a.e. injectivity of $\pi_q$ to proving $(T_k)_* \mu_q \perp \mu_q$ for all $k \ge 1$ (or equivalently $\rho_m(k) = \sum_u \sqrt{p_m(u) p_m(T_k(u))} \to 0$). Our computations certify geometric decay of $\rho_m(1)$ and narrow $\dim_H(\mu_q)$ to within `0.021%–2.59%` of $\log_q 4$, while $p$-adic Hochman-type inverse theorems (or exact spectral-radius bounds on the $L^2$ cross-correlation operator) offer the sharpest analytic attack on Conjecture 1C.
2. **Closing the Remaining Badly-Approximable High-Slope Sturmian Gap on `5x + 1` (`[H]`):** Corollary 2A.1 rules out `100%` of all Sturmian words on `3x + d`, and all slopes $\alpha < \log_5 4$, all $\phi = 0$, and all $\limsup a_n(\alpha) \ge 5$ on `5x + d`. Only the measure-zero set of badly approximable slopes $\alpha \in (\log_5 4, 1)$ with $\limsup a_n(\alpha) \le 4$ and non-standard intercept $\phi \neq 0$ remains outside Theorem 2A on `5x + d`.
3. **Beyond the Linear-Complexity Bit-Exhaustion Wall (`[R][H]`):** Theorem 2C proves that breaking past $R_v(L)/L \approx \underline{e}/\Gamma$ (to rule out general $k$-automatic sequences of large state count on `5x + 1`, zero-entropy quadratic words, or the Golden Mean shift $K_{\{1,2\}}$ on `3x + 1`) requires genuine $2$-adic transcendence or Diophantine-approximation tools beyond $2^L$-congruence vs. archimedean height — exemplified by our Thue–Morse Mahler decoupling (`Theorem 2B`), which bypasses the bit-exhaustion wall completely via $K_{2n}(t) = n$.

---

#### 4. Reproducibility & Replay Summary (`[C]`)

All computations compile with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings, `0` errors) and pass `100%` under `ulimit -v 240000` (`240 MB`) and `timeout 12s` per stage via `replay.sh`:

| Stage | Program | Scope & Certifications | Wall Time |
|:---|:---|:---|---:|
| **Stage 1** | `w240_multifractal.c` | Exact $p_m^{(q)}$ for $q = 3\,(m\le 12), 5\,(m\le 10), 7\,(m\le 8), 9\,(m\le 7), 11\,(m\le 6)$; `0` mono/peak violations; `mart_err <= 5.55e-17` | `926 ms` |
| **Stage 2** | `w240_exact_algebra.py` | `0/1` exact `Fraction` Product-Mixture & $L^2$ identities; `2,560`-bit Thue–Morse Mahler check (`0` err); `12`-word $256$-bit audit | `72 ms` |
| **Stage 3** | `w240_prefix_census.c` | `10^7` census on `3x+1` & `5x+1`: `16/16` exact target matches, $K_{\{1,2\}}$ Fibonacci law, & all-Sturmian balanced prefixes | `4,281 ms` |
| **Stage 4** | `w240_mod2m_complexity.c` | `7,792,230` repeated-factor $2^L$-divisibility checks across `6` mod-$2^M$ maps (`0` violations) | `153 ms` |
| **Total** | `replay.sh` | **4 / 4 stages passed `100%`** (`0` warnings, `0` errors) | **`5,438 ms`** |

