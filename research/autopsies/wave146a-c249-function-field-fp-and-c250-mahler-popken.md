# Wave 146A: Odd-Characteristic Function-Field Collatz Dynamics Over $\mathbb{F}_p[t]$ (`Continent 249`) & Mahler–Popken Integer Complexity and Altman–Zelinsky Defect Spectrum (`Continent 250`)

**Wave:** 146A (Stage-1 Exploration Reports — Candidate Dossier `#91`, Elimination Filter Tests `276–277`, 0 LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md))
**Status:** Independently replay-verified (all C11 `-O2 -Wall -Wextra -Werror -std=c11` binaries and exact Python verifiers passed with `0` warnings, `0` errors, under `ulimit -v 240000`).

---

## Part I — Continent 249 (`Test 276`): Odd-Characteristic Function-Field Collatz Dynamics Over $\mathbb{F}_p[t]$ ($p = 2, 3, 5, 7, 11$)

# Odd-Characteristic Polynomial Function-Field Collatz Dynamics Over $\mathbb{F}_p[t]$

**Scope:** Exact algebraic classification of linear polynomial Syracuse maps $S_{p, a t + b}$ over $\mathbb{F}_p[t]$ ($p = 2, 3, 5, 7, 11$), exhaustive rise-and-fall censuses of critical, positive-drift, and strictly negative-drift polynomial Collatz maps ($> 2.5 \times 10^7$ polynomials), certified characteristic-$p$ Mason–Stothers radical analysis across 900 cycles, exact $t$-adic itinerary isometries $\Phi_{p, g}$, and the integer-transfer barrier.

**Epistemic Legend:** `[P]` Proved mathematically; `[C]` Exhaustively computed and independently cross-verified; `[R: ...]` External literature result; `[H]` Heuristic / structural interpretation.

---

## Executive Summary & Headline Results

1. **Exact Classification & Period Rigidity of Linear $S_{p, a t + b}$ (`[P]` + `[C]`):** Every orbit has non-increasing degree (zero divergence). Every cycle of exact degree $D \ge 0$ has $v_t = 1$ at every step, evolves by the Jordan block $M_D(a, b) = a I_{D+1} + b J_{D+1}$, and has **exact minimal period** (not merely a divisor)
   $$L(D; p, a) \;=\; \operatorname{ord}_p(a) \cdot p^{\lceil \log_p(D + 1) \rceil}.$$
   Via the invertible lower-triangular Pascal transform $T_{m, a, b}$, the exact count of periodic polynomials with $\deg f < p^m$ is **$(p - 1)^{p^m}$** for every prime $p$ and every $a, b \in \mathbb{F}_p^\times$:
   - For $p = 2$, $(2 - 1)^{2^m} = 1$ yields a 4-line linear-algebra proof that $S_{2, t + 1}$ has zero nontrivial cycles and every $f \in \mathcal{O}_2$ terminates at $1$.
   - For every odd prime $p \ge 3$, periodic polynomials proliferate exponentially as $(p - 1)^{p^m}$ via **Frobenius denominator collapse** $a t^{p^m} - (a t + b)^{p^m} = -b \in \mathbb{F}_p^\times$, with exact closed-form inversion $f_0(t) = \sum_{j=0}^{p^m - 1} c_0^{(j)} t^j (a t + b)^{p^m - 1 - j}$.
2. **Lucas Periodic-Degree Gap Theorem (`[P]` + `[C]`):** For every prime $p$, every $a, b \in \mathbb{F}_p^\times$, and every $m \ge 0$, there are **zero** periodic polynomials of exact degree $D$ in the entire band $p^m \le D \le 2 p^m - 1$ (which tiles $\mathbb{Z}_{\ge 1}$ for $p = 2$, and creates empty bands $[3, 5], [9, 17]$ in $\mathbb{F}_3[t]$ and $[5, 9]$ in $\mathbb{F}_5[t]$), followed immediately by $N_p^{\mathrm{exact}}(2 p^m) = (p - 1)\bigl(\frac{p(p - 1)}{2}\bigr)^{p^m} > 0$. For $D < p$, $N_p^{\mathrm{exact}}(D) = (p - 1)[u^D]\frac{(1 - u)^p}{1 - p u}$. Verified with zero mismatches across $> 8.0 \times 10^6$ polynomials for $p \in \{2, 3, 5, 7, 11\}$.
3. **Rise-and-Fall Dynamics & Soliton Escape Inside Strictly Negative Drift (`[P]` + `[C]`):** Exact Haar-preserving branchwise affine maps $T(f) = (g_r(t) f - g_r(0) r)/t$ ($r = f(0)$) have exact Haar degree drift $\mathbb{E}_\mu[\Delta \deg] = \frac{1}{p}\sum_r \deg(g_r) - 1$. Exhaustive censuses across $> 1.7 \times 10^7$ polynomials over $\mathbb{F}_2[t], \mathbb{F}_3[t], \mathbb{F}_5[t], \mathbb{F}_7[t]$ reveal:
   - A sharp **soliton escape channel** inside the strictly negative-drift ($\mathbb{E}_\mu[\Delta \deg] = -1/3$) maps `T3_negA` and `T3_negB` ($g_1 = t^2 + 1$): $f_0(t) = 1 + t + 2 t^3 + 2 t^4 + t^6$ (truncation of the $t$-adic upward fixed point $1/(1 + t)^2 \in \mathbb{F}_3[[t]]$) doubles its soliton period at step 12 and climbs linearly to $\deg = 732$ at step $2{,}000$ ($\deg = 1{,}830$ at step $5{,}000$) with $r = 1$ firing $68.15\%$ of the time!
   - By contrast, the strictly negative-drift maps `T3_negC` ($g_1 = t^2 + t + 2$), `T3_negD` ($g_1 = (t+1)^2$), `T5_neg_1_5`, `T5_neg_2_5`, `T7_neg_2_7`, and `T7_neg_1_7` have **zero escaped orbits**, yet still contain $6$ to $574$ nontrivial rise-and-fall cycles and glide amplifications up to $+43$ degrees.
4. **Characteristic-$p$ Mason–Stothers Surprise (`[P]` + `[C]`):** For **any** polynomial Collatz cycle with $\gcd(t, g_r) = 1$, dividing out $\gcd(A_0, B_0, C_0) = f_0(t)$ reduces the cycle equation to $(A, B, C) = (t^S, -\prod g_r^{m_r}, \prod g_r^{m_r} - t^S)$. Certified Yun squarefree radical audits across **900 cycles** from all 28 maps show **846/900 (94.0%) are purely inseparable ($A' = B' = C' = 0$)** with $q_{\mathrm{poly}}$ up to **$128.00$** — killing the naive expectation that nonlinear rise-and-fall cycles mainly escape via separable $q_{\mathrm{poly}} < 1$! Only **2/900** cycles have $q_{\mathrm{poly}} < 1$ (`0.833`), **52/900** saturate $q_{\mathrm{poly}} = 1.000$, and **0/900** violate characteristic-$p$ Mason–Stothers.
5. **Exact Möbius Order of $\Phi_{p, g}$ & Zero-Carry Maximal Nonlinearity (`[P]` + `[C]`):** For linear $U_{p, a t + b}$, the $t$-adic itinerary isometry is the explicit Möbius/Euler transform $\Phi_{p, a t + b}(f)(t) = \frac{1}{1 - a t} f\!\left(\frac{b t}{1 - a t}\right)$, which has **constant universal finite order** $p$ (when $b = 1$) or $\operatorname{ord}_p(b)$ (when $b \neq 1$) on all of $\mathbb{F}_p[[t]]$ — independent of truncation $n$ and $a$ (killing the conflation with $\operatorname{ord}(U_{p, a t + b}\vert_{\deg < n}) = \operatorname{ord}_p(a) \cdot p^{\lceil \log_p(n) \rceil}$). Moreover, multi-branch zero-carry maps like `T3_negC` already attain the **maximal possible Reed–Muller polynomial degree $2 k + 1$** for $y_k(c_0, \dots, c_k)$ at every $k = 0, \dots, 6$, proving that **Frobenius inseparability** — not merely carry-driven nonlinearity — is the fundamental barrier separating $\mathbb{F}_p[t]$ from $\mathbb{Z}$.

---

## Pillar 1: Exact Classification of Linear Polynomial Syracuse Maps $S_{p, a t + b}$

Let $p$ be a prime, $g(t) = a t + b \in \mathbb{F}_p[t]$ with $a, b \in \mathbb{F}_p^\times$, and $\mathcal{O}_p := \{f \in \mathbb{F}_p[t] : f(0) \neq 0\}$. Define
$$S_{p, g}(f) \;:=\; \frac{g(t) f(t) - b f(0)}{t^{v_t(g(t) f(t) - b f(0))}} \;\in\; \mathcal{O}_p.$$

### Theorem 1A (Degree Monotonicity, Jordan-Block Rigidity & Exact Minimal Period) `[P]`

Let $f(t) = \sum_{j=0}^{D} c_j t^j \in \mathcal{O}_p$ have exact degree $D \ge 0$ ($c_0, c_D \in \mathbb{F}_p^\times$). Then:
1. **Non-increasing degree & zero divergence:** $F(t) := g(t) f(t) - b c_0$ has leading term $a c_D t^{D+1} \neq 0$ and constant term $0$, so $1 \le v_t(F) \le D + 1$ and $\deg S_{p, g}(f) = D + 1 - v_t(F) \le D$, with equality iff $v_t(F) = 1$. Every orbit stays inside the finite set $\{h \in \mathcal{O}_p : \deg h \le D\}$ and is therefore preperiodic.
2. **Jordan-block characterization of cycles:** Along any cycle $(f_0, \dots, f_{L-1})$, degree monotonicity forces $\deg f_k = D$ and $v_t(F_k) = 1$ for every $k$. Thus $\mathbf{c}^{(k+1)} = M_D(a, b) \mathbf{c}^{(k)}$ where $M_D(a, b) := a I_{D+1} + b J_{D+1} \in \mathrm{GL}_{D+1}(\mathbb{F}_p)$ ($J_{D+1}$ the superdiagonal nilpotent shift). Conversely, since $M_D(a, b)$ is invertible on the finite space $\mathbb{F}_p^{D+1}$, $f_0$ lies on a cycle of $S_{p, g}$ iff $c_0^{(k)} \neq 0$ for all $k \ge 0$, where
   $$c_0^{(k)} \;=\; \bigl(M_D(a, b)^k \mathbf{c}^{(0)}\bigr)_0 \;=\; a^k \sum_{j=0}^{D} \binom{k}{j} (a^{-1} b)^j c_j \;\pmod p.$$
3. **Exact minimal period (sharp!):** Every cycle of $S_{p, g}$ of exact degree $D \ge 0$ has **exact minimal period**
   $$L(D; p, a) \;=\; \operatorname{ord}_p(a) \cdot p^{\lceil \log_p(D + 1) \rceil}.$$

**Proof of (3):** Let $r := \operatorname{ord}_p(a)$ and $m := \lceil \log_p(D + 1) \rceil$ (so $p^m \ge D + 1 > p^{m-1}$ for $D \ge 1$, and $m = 0$ for $D = 0$). In characteristic $p$, $M_D(a, b)^{p^m} = a^{p^m} I + b^{p^m} J^{p^m} = a I$ (since $a^{p^m} = a$ by Fermat's Little Theorem and $J^{p^m} = 0$), hence $M_D(a, b)^{r p^m} = a^r I = I$. Conversely, suppose $M_D(a, b)^N \mathbf{c}^{(0)} = \mathbf{c}^{(0)}$ with $c_D \neq 0$. Reading coordinate $D$ gives $a^N c_D = c_D \implies r \mid N$. Writing $N = p^e w$ with $p \nmid w$, since $a^N = 1$ we have $M_D(a, b)^N = (I + (a^{-1} b)^{p^e} J^{p^e})^w = I + w (a^{-1} b)^{p^e} J^{p^e} + \sum_{s \ge 2} \binom{w}{s} (a^{-1} b)^{s p^e} J^{s p^e}$. If $p^e \le D$, reading coordinate $D - p^e$ yields $c_{D - p^e} + w (a^{-1} b)^{p^e} c_D \neq c_{D - p^e}$ (since $p \nmid w$, $a^{-1} b \neq 0$, $c_D \neq 0$, and $J^{s p^e}$ shifts beyond degree $D$ for $s \ge 2$). Thus $p^e \ge D + 1$, so $e \ge m$; since $\gcd(r, p) = 1$, $r p^m \mid N$. $\square$

### Theorem 1B (Sharp $p = 2$ vs. Odd-$p$ Cycle Dichotomy & Exact Cycle Counts) `[P]`

Fix $m \ge 0$ and consider the subspace $V_m := \{f \in \mathbb{F}_p[t] : \deg f < p^m\} \cong \mathbb{F}_p^{p^m}$. By Lucas's Theorem (`[R: Lucas 1878]`), for $0 \le j < p^m$, $\binom{k}{j} \bmod p$ depends only on $k \bmod p^m$. Hence the linear map $T_{m, a, b} : \mathbb{F}_p^{p^m} \to \mathbb{F}_p^{p^m}$ given by
$$\bigl(T_{m, a, b}(\mathbf{c})\bigr)_k \;:=\; a^{-k} c_0^{(k)} \;=\; \sum_{j=0}^{p^m - 1} \binom{k}{j} (a^{-1} b)^j c_j \;\pmod p \qquad (0 \le k < p^m)$$
factors as $P_{p^m} \cdot \operatorname{diag}(1, a^{-1} b, \dots, (a^{-1} b)^{p^m - 1})$, where $P_{p^m}$ is the lower-triangular unit-diagonal Pascal matrix ($\det P_{p^m} = 1$). Thus $T_{m, a, b}$ is an **exact $\mathbb{F}_p$-linear isomorphism**, and $f \in V_m$ is periodic under $S_{p, a t + b}$ **if and only if** $T_{m, a, b}(\mathbf{c}) \in (\mathbb{F}_p^\times)^{p^m}$. Consequently:

1. **Exact cumulative count:** For every prime $p$, every $a, b \in \mathbb{F}_p^\times$, and every $m \ge 0$,
   $$\#\bigl\{f \in \mathbb{F}_p[t] : \deg f < p^m,\; f \text{ periodic under } S_{p, a t + b}\bigr\} \;=\; (p - 1)^{p^m}.$$
   - **4-Line Proof of the $\mathbb{F}_2[t]$ Collatz Conjecture (`[P]`):** At $p = 2$, $(2 - 1)^{2^m} = 1$ for every $m \ge 0$, accounted for solely by $f(t) = 1$. Since every orbit has non-increasing degree, $S_{2, t + 1}$ has **zero nontrivial cycles** and every $f \in \mathcal{O}_2$ terminates at $1$.
2. **Projective $(a, b)$-invariance:** Setting $\psi_c(f)(t) := f(c t)$ with $c = a^{-1} b$ gives $S_{p, a t + b}(\psi_c(f)) = a^{v_t} b^{1 - v_t} \psi_c(S_{p, t + 1}(f))$. Since $S_{p, g}$ is $1$-homogeneous, exact-degree periodic counts $N_p^{\mathrm{exact}}(D)$ and constant-vs-nontrivial basin fractions are **strictly invariant** across all $(a, b) \in (\mathbb{F}_p^\times)^2$; only cycle periods scale by $\operatorname{ord}_p(a)$ (dividing cycle counts by $\operatorname{ord}_p(a)$).
3. **Exact generating function for $0 \le D < p$:** For $m = 1$ and $D < p$, $\binom{k}{j}$ spans degree-$\le D$ polynomials on $\mathbb{F}_p$, so periodic polynomials of exact degree $D$ biject with degree-$D$ polynomials in $\mathbb{F}_p[x]$ having no roots in $\mathbb{F}_p$:
   $$N_p^{\mathrm{exact}}(D) \;=\; (p - 1) [u^D] \frac{(1 - u)^p}{1 - p u} \;=\; (p - 1) \sum_{j=0}^{D} (-1)^j \binom{p}{j} p^{D - j} \qquad (0 \le D < p).$$
   In particular, $N_p^{\mathrm{exact}}(0) = p - 1$, $N_p^{\mathrm{exact}}(1) = 0$, $N_p^{\mathrm{exact}}(2) = \frac{p(p-1)^2}{2}$, and $N_p^{\mathrm{exact}}(3) = \frac{p(p-1)^2(p+1)}{3}$ ($p \ge 5$).

### Theorem 1C (Lucas Periodic-Degree Gap Theorem & Degree-$2 p^m$ Formula) `[P]`

For every prime $p$, every $a, b \in \mathbb{F}_p^\times$, and every $m \ge 0$:
1. **Empty degree bands:** $N_p^{\mathrm{exact}}(D) = 0$ for **all** $D$ satisfying
   $$p^m \;\le\; D \;\le\; 2 p^m - 1.$$
   *(Proof: Write $k = k_0 + k_1 p^m$ with $0 \le k_0 < p^m$, $0 \le k_1 < p$. By Lucas's Theorem, for $0 \le j \le D < 2 p^m$, $\binom{k}{j} \equiv \binom{k_0}{j}$ if $j < p^m$ and $\binom{k}{p^m + r} \equiv k_1 \binom{k_0}{r}$ if $0 \le r \le D - p^m$. Thus $a^{-k} c_0^{(k)} \equiv A(k_0) + k_1 B(k_0) \pmod p$ where $B(k_0) = \sum_{r=0}^{D-p^m} \binom{k_0}{r} (a^{-1} b)^{p^m + r} c_{p^m + r}$. Since $c_D \neq 0$ and $T_{m, a, b}$ is invertible on $\mathbb{F}_p^{p^m}$, there exists $k_0$ with $B(k_0) \neq 0$; varying $k_1 \in \mathbb{F}_p$ then forces $A(k_0) + k_1 B(k_0) \equiv 0 \pmod p$. Note that for $p = 2$, the gaps $[2^m, 2^{m+1}-1]$ tile all of $\mathbb{Z}_{\ge 1}$, giving a second proof of the $\mathbb{F}_2[t]$ conjecture!)*
2. **Exact rebound at $D = 2 p^m$:** For odd $p$ and any $m \ge 0$, at $D = 2 p^m$ we have $a^{-k} c_0^{(k)} = A(k_0) + k_1 B(k_0) + \binom{k_1}{2} (a^{-1} b)^{2 p^m} c_{2 p^m}$, a family of $p^m$ independent quadratics in $k_1 \in \mathbb{F}_p$ sharing a nonzero leading coefficient. Each quadratic has $\frac{p(p-1)}{2}$ root-free choices of $(A(k_0), B(k_0))$, yielding
   $$N_p^{\mathrm{exact}}(2 p^m) \;=\; (p - 1)\left(\frac{p(p - 1)}{2}\right)^{p^m}.$$
   For $p = 3, m = 1$, classifying $C(k_0)$ by its root count in $\mathbb{F}_3$ gives exact counts $N_3^{\mathrm{exact}}(6) = 2 \cdot 3^3 = 54$, $N_3^{\mathrm{exact}}(7) = 6 \cdot 2 \cdot 3^2 = 108$, and $N_3^{\mathrm{exact}}(8) = 6 \cdot 3^3 + 6 \cdot 2 \cdot 3^2 + 6 \cdot 2^2 \cdot 3 = 342$ ($2 + 0 + 6 + 0 + 54 + 108 + 342 = 512 = 2^9$).

### Theorem 1D (Frobenius Denominator Collapse & Explicit Inversion) `[P]`

On any cycle of $S_{p, a t + b}$ with $\deg f_0 < p^m$, iterating $t f_{k+1} = (a t + b) f_k - b c_0^{(k)}$ for $p^m$ steps gives $f_{p^m} = M_{p^m - 1}(a, b)^{p^m} f_0 = a f_0$, hence
$$\bigl(a t^{p^m} - (a t + b)^{p^m}\bigr) f_0(t) \;=\; -b \sum_{j=0}^{p^m - 1} c_0^{(j)} t^j (a t + b)^{p^m - 1 - j}.$$
In characteristic $p$, $(a t + b)^{p^m} = a t^{p^m} + b$, so the denominator collapses identically to the unit $-b \in \mathbb{F}_p^\times$:
$$a t^{p^m} - (a t + b)^{p^m} \;=\; -b, \qquad f_0(t) \;=\; \sum_{j=0}^{p^m - 1} c_0^{(j)} t^j (a t + b)^{p^m - 1 - j}.$$

### Exhaustive Verification Table for Pillar 1 `[C]`

All 12 exhaustive C11 censuses (zero degree violations, zero period mismatches across $8{,}070{,}360$ polynomials) and independent Python verification of Frobenius inversion on all 105 exported sample cycles plus the degree-18 rebound $f_0 = 1 + t^{18}$ in $\mathbb{F}_3[t]$ ($L = 27$ for $a = 1$, $L = 54$ for $a = 2$):

| Map $S_{p, a t + b}$ | $\max D$ | $|\mathcal{O}_p|$ | Const Basin (%) | Nontrivial Basin (%) | Exact Periodic Counts $N_p^{\mathrm{exact}}(D)$ ($D = 0, 1, \dots, \max D$) | Exact Periods $L$ |
|---|---:|---:|---:|---:|---|---|
| $S_{2, t+1}$ | 20 | $1{,}048{,}576$ | $100.0000\%$ | $0.0000\%$ | `1, 0, 0, ..., 0` (all $D \ge 1$ zero) | $1$ |
| $S_{3, t+1}$ | 12 | $1{,}062{,}882$ | $61.5912\%$ | $38.4088\%$ | `2, 0, 6, 0, 0, 0, 54, 108, 342, 0, 0, 0, 0` (sum $= 512 = 2^9$) | $1, 3, 9$ |
| $S_{3, 2t+1}$ | 12 | $1{,}062{,}882$ | $61.5912\%$ | $38.4088\%$ | Identical (`512 = 2^9`; half as many cycles) | $2, 6, 18$ |
| $S_{3, t+2}$ | 9 | $39{,}366$ | $61.5912\%$ | $38.4088\%$ | Identical through $D=9$ (`512 = 2^9`) | $1, 3, 9$ |
| $S_{5, t+1}$ | 8 | $1{,}562{,}500$ | $23.2000\%$ | $76.8000\%$ | `4, 0, 40, 160, 820, 0, 0, 0, 0` (sum $= 1024 = 4^5$) | $1, 5$ |
| $S_{5, 2t+1}$ | 8 | $1{,}562{,}500$ | $23.2000\%$ | $76.8000\%$ | Identical (`1024 = 4^5`; $1/4$ as many cycles) | $4, 20$ |
| $S_{5, 4t+1}$ | 8 | $1{,}562{,}500$ | $23.2000\%$ | $76.8000\%$ | Identical (`1024 = 4^5`; $1/2$ as many cycles) | $2, 10$ |
| $S_{7, t+1}$ | 6 | $705{,}894$ | $8.4191\%$ | $91.5809\%$ | `6, 0, 126, 672, 4914, 34272, 239946` (sum $= 279936 = 6^7$) | $1, 7$ |
| $S_{7, 2t+1}$ | 6 | $705{,}894$ | $8.4191\%$ | $91.5809\%$ | Identical (`279936 = 6^7`) | $3, 21$ |
| $S_{7, 3t+1}$ | 6 | $705{,}894$ | $8.4191\%$ | $91.5809\%$ | Identical (`279936 = 6^7`) | $6, 42$ |
| $S_{11, t+1}$ | 4 | $146{,}410$ | $22.0887\%$ | $77.9113\%$ | `10, 0, 550, 4400, 51700` (exact match to GF!) | $1, 11$ |
| $S_{11, 2t+1}$ | 4 | $146{,}410$ | $22.0887\%$ | $77.9113\%$ | Identical | $10, 110$ |

*(Note on basin collapse: as $p$ increases, the fraction of polynomials collapsing to constant cycles drops sharply—$100\% \to 61.59\% \to 23.20\% \to 8.42\%$ for $p = 2, 3, 5, 7$ at full $p^m$ cutoff—because nontrivial periodic traps consume an exponentially growing share of the state space.)*

---

## Pillar 2: Genuine Rise-and-Fall Polynomial Collatz Maps Over $\mathbb{F}_p[t]$

### Exact Haar-Preservation & Drift Lemma `[P]`

1. **Quadratic Syracuse Maps (Model 2A):** For $g(t) = t^2 + a t + b$ ($b \in \mathbb{F}_p^\times$) on $\mathcal{O}_p$, for Haar-random $f \in \mathbb{F}_p[[t]]^\times$, $v_t(g f - b f(0)) \sim \operatorname{Geom}(1 - 1/p)$ has exact mean $\frac{p}{p - 1}$, yielding exact Syracuse degree drift
   $$\mathbb{E}[\Delta \deg] \;=\; 2 - \frac{p}{p - 1} \;=\; \frac{p - 2}{p - 1} \qquad (\text{$0$ at $p=2$; $+1/2$ at $p=3$}).$$
   Moreover, any residue-split Syracuse map on $\mathcal{O}_p$ assigning $k_{\mathrm{up}}$ residues of $\mathbb{F}_p^\times$ to degree-2 multipliers and $p - 1 - k_{\mathrm{up}}$ residues to degree-1 multipliers has exact drift $\frac{k_{\mathrm{up}} - 1}{p - 1} \ge 0$ whenever $k_{\mathrm{up}} \ge 1$ — so **purely degree-$\{1, 2\}$ Syracuse-compressed maps on $\mathcal{O}_p$ cannot achieve strictly negative drift!**
2. **Branchwise Affine Maps on $\mathbb{F}_p[t]$ (Model 2B):** Define $T : \mathbb{F}_p[[t]] \to \mathbb{F}_p[[t]]$ by
   $$T(f) \;:=\; \frac{g_r(t) f(t) - g_r(0) r}{t} \qquad (r = f(0) \in \mathbb{F}_p),$$
   with $g_r(0) \in \mathbb{F}_p^\times$ and $d_r := \deg(g_r) \ge 0$. Each cylinder $U_r = \{f : f(0) = r\}$ maps **bijectively** onto $\mathbb{F}_p[[t]]$ with $v_t(T(f_1) - T(f_2)) = v_t(f_1 - f_2) - 1$. Therefore $T$ is **exact $p$-to-$1$, Haar-measure-preserving**, and has exact Haar-averaged degree drift
   $$\mathbb{E}_\mu[\Delta \deg] \;=\; \frac{1}{p} \sum_{r=0}^{p-1} d_r - 1.$$
   *(Correction caught during analysis: the $\mathbb{F}_3[t]$ map with $(d_0, d_1, d_2) = (0, 2, 1)$—i.e., $g_0 = 1$, $g_1 = t^2 + 1$, $g_2 = t + 1$—has exact Haar drift $\frac{0+2+1}{3} - 1 = \mathbf{0}$ (critical!), not $-1/3$. Obtaining genuine strictly negative drift $-1/3$ with $+1$ climbs requires $(d_0, d_1, d_2) = (0, 2, 0)$.)*

### Model 2A Census: Critical $\mathbb{F}_2[t]$ & Positive-Drift $\mathbb{F}_3[t]$ Quadratic Syracuse `[C]`

Tracked with exact Brent cycle detection up to `DEG_CAP = 140`, `STEP_CAP = 2000` (zero hash-table overflows across all 8 maps):

| Map | $p$ | Drift | $\max D$ | $|\mathcal{O}_p|$ | Cycles | Escaped (%) | Mean Glide | Max Glide | Max Amp | Largest Cycle $(L, \text{deg}, \text{basin\%})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `S2_t2+t+1` (sep.) | 2 | $0.00$ | 16 | $65{,}536$ | $3{,}671$ | $5.07\%$ | $5.398$ | $125$ | $+61$ | $L=2$, $[0,1]$, $4.87\%$ (`1`) |
| `S2_t2+1_insep` | 2 | $0.00$ | 16 | $65{,}536$ | $3{,}664$ | $25.37\%$ | $3.788$ | $31$ | $+76$ | $L=2$, $[2,3]$, $1.54\%$ (`1+t+t^2`) |
| `S3_t2+1_irred` | 3 | $+0.50$ | 10 | $118{,}098$ | $6{,}020$ | $80.30\%$ | $2.531$ | $8$ | $+69$ | $L=1$, $[0,0]$, $0.14\%$ (`1`) |
| `S3_t2+2_split` | 3 | $+0.50$ | 10 | $118{,}098$ | $6{,}020$ | $80.30\%$ | $2.531$ | $8$ | $+69$ | $L=1$, $[0,0]$, $0.14\%$ (`1`) |
| `S3_t2+t+1_sq` | 3 | $+0.50$ | 10 | $118{,}098$ | $362$ | $96.99\%$ | $3.433$ | $25$ | $+41$ | $L=9$, $[7,15]$, $0.06\%$ |
| `S3_t2+2t+1_sq` | 3 | $+0.50$ | 10 | $118{,}098$ | $362$ | $96.99\%$ | $3.433$ | $25$ | $+41$ | $L=9$, $[7,15]$, $0.06\%$ |
| `S3_t2+t+2_irred` | 3 | $+0.50$ | 10 | $118{,}098$ | $462$ | $97.83\%$ | $3.996$ | $25$ | $+28$ | $L=27$, $[17,24]$, $0.06\%$ |
| `S3_t2+2t+2_irred` | 3 | $+0.50$ | 10 | $118{,}098$ | $462$ | $97.83\%$ | $3.996$ | $25$ | $+28$ | $L=27$, $[17,24]$, $0.06\%$ |

**Two Structural Discoveries in Model 2A:**
- **Separable vs. Inseparable Critical Dichotomy in $\mathbb{F}_2[t]$ (`[C]`):** Despite identical zero drift, inseparable $g = t^2 + 1 = (t + 1)^2$ has **$5.0\times$ higher escape rate** ($25.37\%$ vs. $5.07\%$) than separable $g = t^2 + t + 1$, and produces a dominant monster cycle of length $L = 64$, $\deg \in [33, 65]$ capturing $617$ orbits! Both maps exhibit non-power-of-2 periods (`53` in `S2_t2+t+1`, `23` in `S2_t2+1_insep`).
- **Exact Three-Pair Conjugacy Classification of Monic Quadratics in $\mathbb{F}_3[t]$ (`[P]` + `[C]`):** The 6 monic quadratics collapse into exactly 3 dynamically conjugate pairs: $(t^2+t+1, t^2+2t+1)$ and $(t^2+t+2, t^2+2t+2)$ via $t \mapsto -t$, plus the non-obvious conjugacy between **irreducible** $t^2 + 1$ and **split** $t^2 + 2$ via the coefficient involution $c_j \mapsto (-1)^{\lfloor j/2 \rfloor} c_j$ (up to global sign $\pm 1$, which commutes with $S_{3, g}$). Moreover, $t^2 + b$ preserves the subring $\mathbb{F}_3[t^2]$, embedding all $(3 - 1)^{3^m}$ linear cycles of $S_{3, t + 1}$ at double degree (`6,020` cycles, $19.7\%$ trapped vs. $\le 3.0\%$ for $g_1 \neq 0$).

### Model 2B Census: Critical & Strictly Negative-Drift Maps Over $\mathbb{F}_3[t], \mathbb{F}_5[t], \mathbb{F}_7[t]$ `[C]`

| Map | $p$ | Exact Drift | $\max D$ | $|\mathrm{Dom}|$ | Cycles | Escaped (%) | Mean Glide | Max Glide | Max Amp | Top Non-Zero / Nontrivial Cycle |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `T3_crit_t2+1_t+1` | 3 | $0.000$ | 12 | $1{,}594{,}323$ | $10{,}128$ | $11.767\%$ | $18.791$ | $1000$ | $+74$ | $L=39, [3,8], 3.81\%$ |
| `T3_crit_t2+t+2_t+1` | 3 | $0.000$ | 12 | $1{,}594{,}323$ | $12{,}174$ | $6.200\%$ | $16.498$ | $1000$ | $+74$ | $L=15, [4,7], 9.55\%$ |
| `T3_negA_t2+1_1` | 3 | $-0.333$ | 12 | $1{,}594{,}323$ | $12{,}762$ | **$0.143\%$** | $2.530$ | $89$ | $+25$ | $L=6, [1,4], 11.97\%$ |
| `T3_negB_t2+1_2` | 3 | $-0.333$ | 12 | $1{,}594{,}323$ | $5{,}935$ | **$0.295\%$** | $2.746$ | $135$ | $+42$ | $L=8, [1,4], 20.50\%$ |
| `T3_negC_t2+t+2_2` | 3 | $-0.333$ | 12 | $1{,}594{,}323$ | $200$ | **$0.000\%$** | $2.983$ | $137$ | $+29$ | $L=18, [3,6], 11.20\%$ |
| `T3_negD_sq_2` | 3 | $-0.333$ | 12 | $1{,}594{,}323$ | $153$ | **$0.000\%$** | $2.980$ | $289$ | $+43$ | $L=6, [1,4], 17.74\%$ |
| `T5_neg_1_5` | 5 | $-0.200$ | 8 | $1{,}953{,}125$ | $148$ | **$0.000\%$** | $4.962$ | $244$ | $+19$ | $L=6, [2,3], 3.42\%$ |
| `T5_neg_2_5` | 5 | $-0.400$ | 8 | $1{,}953{,}125$ | $574$ | **$0.000\%$** | $2.488$ | $92$ | $+12$ | $L=15, [3,7], 0.29\%$ |
| `T5_crit` | 5 | $0.000$ | 8 | $1{,}953{,}125$ | $9{,}154$ | $8.858\%$ | $27.836$ | $1000$ | $+60$ | $L=5, [1,2], 12.40\%$ |
| `T7_neg_2_7` | 7 | $-0.286$ | 6 | $823{,}543$ | $6$ | **$0.000\%$** | $3.495$ | $115$ | $+19$ | $L=35, [5,9], 0.01\%$ |
| `T7_neg_1_7` | 7 | $-0.143$ | 6 | $823{,}543$ | $12$ | **$0.000\%$** | $7.036$ | $247$ | $+20$ | $L=3, [1,1], 4.94\%$ |

**Major Unexpected Discovery — The Soliton Escape Channel Inside Strictly Negative Drift (`[P]` + `[C]`):**
Why do `T3_negA` ($2{,}278$ escaped) and `T3_negB` ($4{,}706$ escaped) harbor thousands of escaping orbits despite exact Haar drift $-1/3$, whereas `T3_negC` and `T3_negD` have **zero** escaped orbits across all $1{,}594{,}323$ polynomials of $\deg \le 12$?
- The upward branch $U_1(f) = ((t^2 + 1) f - 1)/t$ has a $t$-adic fixed point in $\mathbb{F}_3[[t]]$:
  $$f_*(t) \;=\; \frac{1}{t^2 - t + 1} \;=\; \frac{1}{(1 + t)^2} \;=\; 1 + t + 0 t^2 + 2 t^3 + 2 t^4 + 0 t^5 + t^6 + t^7 + \cdots \pmod 3,$$
  which is strictly periodic of period $6$ and satisfies the linear additive cellular-automaton eigenstate equation $c_{j+1} + c_{j-1} \equiv c_j \pmod 3$.
- The unique minimal escaped polynomial in $\deg \le 6$ is its degree-6 truncation $f_0(t) = 1 + t + 2 t^3 + 2 t^4 + t^6$ (satisfying $(1 + t)^2 f_0(t) = 1 + t^7(t - 1)$). After 12 steps of `T3_negA`, the boundary defect heals and **doubles the soliton verbatim**:
  $$T^{12}(f_0) \;=\; (1 + t + 2 t^3 + 2 t^4) (1 + t^6) + t^{12}.$$
- Tracking `f_0` to $2{,}000$ steps (`[C]`, replayed in Python) reaches **$\deg(T^{2000}(f_0)) = 732$** with residue counts $(r=0: 425,\; r=1: 1{,}363,\; r=2: 212)$ — $r = 1$ fires **$68.15\%$** of the time (more than double the Haar rate $33.33\%$!), sustaining an empirical positive growth rate $\approx +0.366$ deg/step (verified to $\deg = 1{,}830$ at $5{,}000$ steps) inside an ergodic Haar-preserving map of drift $-1/3$! (Whether `f_0` diverges to $\infty$ forever remains `[H]`, as finite-horizon computation cannot prove non-closure at arbitrary step count, though the self-regenerating $1/(1+t)^2$ soliton wave strongly supports divergence.)

---

## Pillar 3: Characteristic-$p$ Mason–Stothers Theorem vs. Function-Field Cycles

### Theorem 3A (Primitive Cycle Reduction & Exact Inseparability Criterion) `[P]`

For any cycle $(f_0, \dots, f_{L-1})$ ($f_0 \neq 0$) of either a Syracuse map $S_{p, g}$ (with valuation sum $S = \sum v_k$) or a branchwise affine map $T$ (with $S = L$ and multipliers $g_{r_k}$, $\gcd(t, g_{r_k}) = 1$), iterating $L$ steps produces the exact identity $A_0 + B_0 + C_0 = 0$ where
$$A_0(t) = t^S f_0(t), \qquad B_0(t) = -\left(\prod_{k=0}^{L-1} g_{r_k}(t)\right) f_0(t), \qquad C_0(t) = \sum_{k=0}^{L-1} g_{r_k}(0) r_k \, t^{S_k} \prod_{j=k+1}^{L-1} g_{r_j}(t).$$
Because $A_0 + B_0 + C_0 = 0$ and $\gcd(t^S, \prod g_{r_k}) = 1$, we have $\gcd(A_0, B_0, C_0) = \gcd(A_0, B_0) = f_0(t)$ identically! Dividing out $f_0(t)$ yields the **primitive coprime triple** ($\gcd(A, B, C) = 1$):
$$A = t^S, \qquad B = -\prod_{r} g_r(t)^{m_r}, \qquad C = \prod_{r} g_r(t)^{m_r} - t^S.$$
By the characteristic-$p$ Mason–Stothers Theorem (`[R: Stothers 1981; Mason 1984; Snyder 2000]`), if $(A, B, C)$ is **separable** (not all three derivatives $A', B', C'$ vanish), then
$$q_{\mathrm{poly}}(A, B, C) \;:=\; \frac{\max(\deg A, \deg B, \deg C)}{\deg \operatorname{rad}(A B C) - 1} \;\le\; 1.$$
Conversely, $(A, B, C)$ is **inseparable** ($A' = B' = C' = 0 \iff A, B, C \in \mathbb{F}_p[t^p]$) **if and only if** $p \mid S$ and $\frac{d}{dt}\bigl(\prod_r g_r^{m_r}\bigr) \equiv 0 \pmod p$ (in particular, whenever $p \mid S$ and $p \mid m_r$ for every non-constant $g_r$).

### Certified Yun Squarefree Radical Audit Across 900 Cycles `[C]`

In characteristic $p$, $\operatorname{rad}(P) \neq P / \gcd(P, P')$ whenever $P$ has $p$-th-power factors. Every radical below was computed via characteristic-$p$ Yun/Musser $p$-th-root recursion and certified by the 3-condition algebraic proof (`rad | P`, `gcd(rad, rad') == 1`, and `P | rad^{deg P}`):

| Map Family | Maps Audited | Cycles Checked | Inseparable ($A'=B'=C'=0$) | Max Insep $q_{\mathrm{poly}}$ | Separable Cycles | Sep $q_{\mathrm{poly}} = 1$ | Sep $q_{\mathrm{poly}} < 1$ | Violations ($q > 1$ sep) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Pillar 1 Linear** ($p=2..11$) | 9 | 105 | **88** (83.8%) | $11.00$ | 17 (all $D=0$) | 17 | 0 | **0** |
| **Pillar 2A Quad** ($\mathbb{F}_2, \mathbb{F}_3$) | 8 | 428 | **424** (99.1%) | **$128.00$** | 4 (all $D=0$) | 4 | 0 | **0** |
| **Pillar 2B $\mathbb{F}_3$ Critical** | 2 | 78 | **74** (94.9%) | $69.43$ | 4 | 3 | 1 (`0.833`) | **0** |
| **Pillar 2B $\mathbb{F}_3$ Negative** | 4 | 156 | **152** (97.4%) | $27.00$ | 4 | 4 | 0 | **0** |
| **Pillar 2C $\mathbb{F}_5, \mathbb{F}_7$** | 5 | 133 | **108** (81.2%) | $17.86$ | 25 | 24 | 1 (`0.833`) | **0** |
| **TOTAL** | **28** | **900** | **846 (94.0%)** | **$128.00$** | **54 (6.0%)** | **52** | **2** | **0** |

**The Crucial Pillar 3 Revelation (`[P]` + `[C]`):**
Contrary to the naive expectation that only linear $S_{p, t+1}$ cycles use Frobenius inseparability while nonlinear rise-and-fall cycles escape via separable $q_{\mathrm{poly}} < 1$, **94.0% of all audited cycles—and 97.4% to 100% of nontrivial cycles in nonlinear negative-drift and quadratic maps—escape Mason–Stothers via Frobenius Inseparability!**
- Example 1 (`S2_t2+t+1`, separable multiplier $t^2+t+1$): **60/60** audited cycles are inseparable! At $L = 384 = 3 \cdot 2^7$, $t^{768} - (t^2+t+1)^{384} = (t^6 - (t^2+t+1)^3)^{128}$ collapses $\deg \operatorname{rad}(ABC)$ from $768$ to $8$, giving **$q_{\mathrm{poly}} = 768/7 = 109.71$**.
- Example 2 (`S2_t2+1_insep`): at $L = 64$, $A = t^{128}, B = (t+1)^{128}, C = 1$ gives $\deg \operatorname{rad}(ABC) = 2$ and **$q_{\mathrm{poly}} = 128.00$**.
- Example 3 (`T3_negD_sq_2`, strictly negative drift $-1/3$): **39/39** nontrivial cycles are inseparable, reaching **$q_{\mathrm{poly}} = 27.00$** at $L = 54$ ($\max \deg = 54, \deg \operatorname{rad} = 3$).
- Example 4 (`T7_neg_2_7`, strictly negative drift $-2/7$): the sole nontrivial cycle ($L = 35 = 5 \cdot 7$, $\deg \in [5, 9]$) is inseparable with **$q_{\mathrm{poly}} = 35/9 = 3.89$**.
- Only **2 cycles out of 900** exhibit strict sub-unity quality $q_{\mathrm{poly}} < 1$: `T3_crit_t2+t+2_t+1` ($L = 5, \deg \in [0, 2], \max d = 5, \deg \operatorname{rad} = 7, q = 5/6 = 0.833$) and `T5_crit` ($L = 5, \deg \in [1, 2], \max d = 5, \deg \operatorname{rad} = 7, q = 5/6 = 0.833$). The remaining 52 separable cycles are tiny low-degree cycles ($L \le 8, \deg \le 4$) saturating $q_{\mathrm{poly}} = 1.000$.

---

## Pillar 4: Exact $t$-Adic Itinerary Isometry $\Phi_{p, g}$ & The Integer-Transfer Barrier

### Theorem 4A (Möbius/Euler Formula & Universal Constant Order of $\Phi_{p, a t + b}$) `[P]` + `[C]`

For the uncompressed linear operator $U_{p, g}(f) := \frac{(a t + b) f(t) - b f(0)}{t} = (a I + b \sigma)(f)$ on $\mathbb{F}_p[[t]]$, define the $t$-adic itinerary map $\Phi_{p, g}(f) := \sum_{k \ge 0} (U_{p, g}^k(f)(0))\, t^k$. Then:
1. **Exact $\mathbb{F}_p$-linear Möbius isometry:** $\Phi_{p, g}$ conjugates $U_{p, g}$ to the pure left shift ($\Phi_{p, g} \circ U_{p, g} = \sigma \circ \Phi_{p, g}$), preserves $t$-adic valuation identically ($v_t(\Phi_{p, g}(f_1) - \Phi_{p, g}(f_2)) = v_t(f_1 - f_2)$), and has the explicit generating-function formula
   $$\Phi_{p, a t + b}(f)(t) \;=\; \frac{1}{1 - a t} \, f\!\left(\frac{b t}{1 - a t}\right).$$
2. **Exact universal finite order (Correction / Kill!):** Composition corresponds to powers of the $2 \times 2$ matrix $M = \begin{pmatrix} b & 0 \\ -a & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_p)$. Therefore, on **all of $\mathbb{F}_p[[t]]$** (and on $\mathbb{F}_p[t]/(t^n)$ for every $n \ge 2$), $\Phi_{p, a t + b}$ has **constant order independent of $n$ and $a$**:
   $$\operatorname{ord}(\Phi_{p, a t + b}) \;=\; \begin{cases} p & \text{if } b = 1, \\ \operatorname{ord}_p(b) & \text{if } b \neq 1. \end{cases}$$
   In particular, $\Phi_{2, t+1}$ is an involution ($\Phi^2 = \mathrm{id}$). By contrast, it is the **dynamical operator** $U_{p, a t + b}$ restricted to $\mathbb{F}_p[t]_{< n}$ that has growing order $\operatorname{ord}_p(a) \cdot p^{\lceil \log_p(n) \rceil}$. Verified exhaustively for all $p \in \{2, 3, 5, 7, 11\}$ and all $(a, b) \in (\mathbb{F}_p^\times)^2$ (`[C]`).

### Multi-Branch Zero-Carry Nonlinearity Audit (Mod-3 Reed–Muller Degree) `[C]`

For any branchwise affine map $T$ from Pillar 2, $\Phi_T(f) = \sum_{k \ge 0} (T^k(f)(0))\, t^k$ remains an **exact $t$-adic isometry** conjugating $T$ to $\sigma$ (`[P]`, verified bijectively on $\mathbb{F}_3[t]/(t^{k+1})$ for $k = 0..6$). Computing the exact multivariate polynomial degree over $\mathbb{F}_3$ of the $k$-th itinerary digit $y_k(c_0, \dots, c_k)$ reveals:

| Map (all zero-carry in $\mathbb{F}_3[[t]]$) | $k=0$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ | Scaling |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `U3_linear_t+1` (single linear $g$) | 1 | 1 | 1 | 1 | 1 | 1 | 1 | Constant $1$ ($\mathbb{F}_3$-linear) |
| `T3_negA_t2+1_1` (multi-branch) | 1 | 1 | 2 | 3 | 4 | 5 | 6 | Linear $\sim k$ |
| `T3_crit_t2+1_t+1` (multi-branch) | 1 | 2 | 3 | 4 | 5 | 7 | 8 | Super-linear |
| `T3_negC_t2+t+2_2` (multi-branch) | **1** | **3** | **5** | **7** | **9** | **11** | **13** | **Exact maximal $2 k + 1$!** |

*(Why $2 k + 1$ is maximal: over $\mathbb{F}_3$, any coordinate variable has degree $\le 2$, and $y_k$ is affine in $c_k$, capping degree at $2 k + 1$. Thus **branch switching alone—with zero carries!—already saturates the maximal algebraic degree of $\Phi_T$**.)*

### Honest Global Integer-Transfer Barrier `[P]` + `[H]`

Why does none of the exact solvability or cycle proliferation in $\mathbb{F}_p[t]$ transfer to integer $3x + 1$?
1. **Characteristic-$p$ Frobenius Inseparability has no $\mathbb{Z}$-analog (`[P]`):** Over $\mathbb{F}_p[t]$, $(a t + b)^{p^m} = a t^{p^m} + b$ collapses denominators to units and lets **94.0%** of cycles (even in negative-drift, maximal-ANF-degree multi-branch maps!) bypass Mason–Stothers with $q_{\mathrm{poly}}$ up to $128$. Over $\mathbb{Z}$ ($\mathrm{char} = 0$), Baker's theorem / linear forms in logarithms (`[R: Baker 1966]`) and the conjectural integer $abc$ bound forbid $2^S - 3^K$ from collapsing to a unit or $p^m$-th power for large $(S, K)$.
2. **Carry-Free Soliton Regeneration (`[H]`):** Even with strictly negative Haar drift $-1/3$, the carry-free additive recurrence $c_{j+1} + c_{j-1} \equiv c_j \pmod 3$ supports a localized period-6 soliton wave ($1/(1+t)^2$) that escapes negative drift in `T3_negA`/`T3_negB`. In $\mathbb{Z}$, binary carries couple all bit scales nonlinearly and destroy exact linear cellular-automaton eigenstates.
3. **Positive Takeaway for Integer Research (`[H]`):** Our `T3_negC` result refines the diagnosis of why $\mathbb{Z}_2$ Collatz is hard: maximal ANF degree of the parity conjugacy $\Phi$ is **not** exclusive to carries—it occurs instantaneously in carry-free multi-branch maps over $\mathbb{F}_3[t]$ that still teem with cycles. What makes integer $3x+1$ uniquely rigid is the **simultaneous absence of Frobenius inseparability AND presence of carry-mediated mixing**.

---

## Brutally Honest Verdict: What Survived vs. What Was Killed

| Claim / Hypothesis | Status | Exact Evidence |
|---|---|---|
| Linear $S_{p, a t + b}$ degree monotonicity, Jordan-block rigidity, and $(p - 1)^{p^m}$ periodic count | **SURVIVED & SHARPENED (`[P]` + `[C]`)** | Period proved **exact** $= \operatorname{ord}_p(a) p^{\lceil \log_p(D+1)\rceil}$; Lucas Gap Theorem proved ($N_p^{\mathrm{exact}}(D) = 0$ on $[p^m, 2 p^m - 1]$); exact GF & $2 p^m$ rebound proved and verified across $> 8 \times 10^6$ polynomials. |
| "Uncompressed/Syracuse $\mathbb{F}_3[t]$ map with $g_1 = t^2+1, g_2 = t+1$ has negative drift $-1/3$" | **KILLED & CORRECTED (`[P]`)** | Exact Haar drift is **$0$ (critical)**; true negative drift $-1/3$ requires $(d_0, d_1, d_2) = (0, 2, 0)$. Also proved no purely degree-$\{1, 2\}$ Syracuse-compressed map on $\mathcal{O}_p$ can have negative drift. |
| "Strictly negative Haar drift prevents escaping orbits in Haar-preserving $\mathbb{F}_p[t]$ maps" | **KILLED (`[P]` + `[C]`)** | `T3_negA` ($2{,}278$ escaped) and `T3_negB` ($4{,}706$ escaped) have exact Haar drift $-1/3$, yet harbor a self-doubling soliton escape channel anchored at $f_0 = 1+t+2t^3+2t^4+t^6 \approx 1/(1+t)^2$ ($\deg = 732$ at step $2{,}000$, $r = 1$ at $68.15\%$). |
| "Nonlinear rise-and-fall cycles in $\mathbb{F}_2[t], \mathbb{F}_3[t]$ primarily escape Mason–Stothers via separable $q_{\mathrm{poly}} < 1$" | **KILLED & REPLACED (`[P]` + `[C]`)** | Certified Yun radical audit of **900 cycles** shows **846/900 (94.0%)**—including 100% of `S2_t2+t+1`, `T3_negC`, `T3_negD` nontrivial cycles—are **purely inseparable** ($q_{\mathrm{poly}}$ up to $128.00$). Only **2/900** have $q_{\mathrm{poly}} < 1$ (`0.833`). |
| "Itinerary isometry $\Phi_{p, a t + b}$ has order $\operatorname{ord}_p(a) \cdot p^{\lceil \log_p(n) \rceil}$ on $\mathbb{F}_p[t]/(t^n)$" | **KILLED & CORRECTED (`[P]` + `[C]`)** | $\Phi_{p, a t + b}$ is a Möbius/Euler transform of **constant order** $p$ ($b = 1$) or $\operatorname{ord}_p(b)$ ($b \neq 1$) independent of $n$ and $a$; $\operatorname{ord}_p(a) p^{\lceil \log_p(n) \rceil}$ is the order of the dynamical operator $U_{p, a t + b}$ on $\mathbb{F}_p[t]_{< n}$. |
| "Binary carries are required for maximal polynomial/ANF degree of the itinerary map $\Phi$" | **KILLED (`[C]`)** | Zero-carry multi-branch `T3_negC` already saturates the exact maximal Reed–Muller degree $2 k + 1$ for $k = 0..6$. |
| Characteristic-$p$ Mason–Stothers bound ($q_{\mathrm{poly}} \le 1$ for every separable triple) | **SURVIVED (`[P]` + `[C]`)** | Zero violations across all 900 certified cycles ($54$ separable, $846$ inseparable). |

---

## Reproducibility & Verification Status

All C11 census binaries (`pillar1_linear_syracuse`, `pillar2a_quadratic`, `pillar2b_f3_crit`, `pillar2b_f3_neg`, `pillar2c_f5_f7`) compiled cleanly under `-O2 -Wall -Wextra -Werror -std=c11` with zero warnings, and the entire 7-stage verification pipeline (`replay.sh`, including `pillar3_4_verify.py`) executed cleanly with exit code `0` under strict per-stage limits (`ulimit -v 240000`, `timeout 12s`).


---

## Part II — Continent 250 (`Test 277`, Quarter-Millennium Milestone): Mahler–Popken Integer Complexity $\|n\|$ & Altman–Zelinsky Defect Spectrum $\delta(n) = \|n\| - 3\log_3 n$

# Wave 146A-B · Continent 250 (Test 277): Mahler–Popken Integer Complexity $\|n\|$ & Altman–Zelinsky Defect Spectrum $\delta(n) := \|n\| - 3 \log_3 n$ Along Collatz Cycles and Orbits

**Milestone Continent:** Quarter-millennium orthogonal additive–multiplicative complexity continent (`C250` / `T277`).  
**Epistemic Tags:** `[P]` = self-contained mathematical proof (verified step-by-step); `[C]` = exact certified computation (100% exact DP up to $30{,}000{,}004$, cross-verified against brute-force $O(N^2)$ DP on $[1, 20{,}000]$ with `0` mismatches); `[R: ...]` = literature reference; `[H]` = heuristic / asymptotic model.  
**Reproducibility:** `replay.sh` compiles and executes `p1_exact_dp_and_spectrum.c`, `p2_jumps_and_scaling.c`, and `p3_proof_verify.py` under `gcc -O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` (exit code `0`, zero warnings, total wall time `~4.0s`).

---

## Executive Summary & Headline Results

For every positive integer $n \ge 1$, the **Mahler–Popken integer complexity** $\|n\|$ (OEIS A005245 `[R: Mahler–Popken 1953]`) is the minimum number of `1`s needed to represent $n$ using addition, multiplication, and parentheses:
$$\|1\| = 1, \qquad \|n\| = \min\!\left(\min_{\substack{a+b=n \\ 1 \le a \le b}} (\|a\| + \|b\|),\;\; \min_{\substack{a \cdot b = n \\ 2 \le a \le b}} (\|a\| + \|b\|)\right).$$
Its **Selfridge / Altman–Zelinsky complexity defect** (`[R: Selfridge 1953; Altman–Zelinsky 2012; Altman 2014]`) is
$$\delta(n) \;:=\; \|n\| - 3 \log_3 n \;\ge\; 0 \qquad (\text{equality iff } n = 3^k,\; k \ge 1).$$
Unlike base-$2$, base-$3$, or Stern-diatomic observables, $\|n\|$ simultaneously optimizes over **both** addition and arbitrary multiplicative factorizations, creating a direct algebraic bridge to the Syracuse map $T(x) = (3x + 1)/2^{v_2(3x+1)}$:
$$\|3x + 1\| \le \|x\| + 4 \quad \text{and} \quad \|T(x)\| \ge \|3x + 1\| - 2 v_2(3x + 1) \qquad (\forall x \ge 1,\; \text{[P]}).$$

Our four research pillars establish five sharp results and one decisive global barrier:

1. **100% Proved-Exact Fast Complexity Engine (`[P]` + `[C]`):**  
   We prove the **Strictly Multiplicative Summand Reduction Lemma (`[P]`):** any optimal additive representation $n = a + b$ minimizing $a$ with $\|a\| \le \|b\|$ has either $a = 1$ or $a$ strictly multiplicative ($a \in M_i$, $i = \|a\| \ge 5$) satisfying $E(i) + E(U - 1 - i) \ge n$ where $E(k)$ is Selfridge's exact maximum. This computes **100% proved-exact** $\|n\|$ for all $1 \le n \le 30{,}000{,}004$ in **`1.93s`** (`30 MB` RAM, `max_i = 9`), with `0` mismatches against brute-force $O(N^2)$ DP on $[1, 20{,}000]$ and zero integers $\le 30{,}000{,}004$ requiring $a \ge 6$ (matching the known smallest exception $353{,}942{,}783$ `[R: Iraids et al. 2012]`).

2. **Complete Self-Contained Mod-12 Defect Phase Transition (`[P]` + `[C]`):**  
   By purely elementary strong induction (zero external black boxes), we classify **every** odd coprime-to-6 integer below the exact first accumulation point $\delta_r^*$ in **all four** residue classes $r \in \{7, 1, 11, 5\} \pmod{12}$, revealing an exact $2 \times 2$ Cartesian defect ladder:
   $$\delta_{r \bmod 12}^* \;=\; 1 \;+\; \mathbf{1}_{r \equiv 2 \pmod 3}\,\delta(5) \;+\; \begin{cases} \delta(2) & r \equiv 3 \pmod 4, \\ 2\delta(2) & r \equiv 1 \pmod 4, \end{cases}$$
   with $\delta(2) = 2 - 3\log_3 2 = 0.107210739\dots$ and $\delta(5) = 5 - 3\log_3 5 = 0.605079438\dots$. Crucially, the first accumulation point jumps by an exact mod-3 gap of **$+\delta(5) = +0.6050794\dots$** between $x \equiv 1 \pmod 3$ ($\delta_{1 \bmod 3}^* = 3 - 3\log_3 2 = 1.107210739\dots$, attained by $2\cdot 3^k + 1$) and $x \equiv 2 \pmod 3$ ($\delta_{2 \bmod 3}^* = 8 - 3\log_3 10 = 1.712290177\dots$, attained by $5(2\cdot 3^k + 1)$). Exhaustively cross-checked across all $x \le 30{,}000{,}004$: **`0` unexpected integers** across all four classes.

3. **Unconditional Collatz Cycle & Divergence Defect Floor with Sharp Gate-0 Separation (`[P]` + `[C]`):**  
   Combining the mod-3 defect gap with `3x + 1` mod-3 inevitability (no nontrivial cycle or divergent orbit can stay in $x \equiv 1 \pmod 3$) and the exact 1-step ray escape $T(5(2\cdot 3^k + 1)) = 5\cdot 3^{k+1} + 8 \equiv 2 \pmod 3$ ($5 \nmid T$, $\ge 53$), we prove **unconditionally** (`[P]`):
   - Every nontrivial positive `3x + 1` cycle $C$ satisfies $\min_{x \in C} \delta(x) > 1.000000$ **and** $\max_{x \in C} \delta(x) \ge 8 - 3\log_3 10 = \mathbf{1.712290177\dots}$.
   - Every divergent `3x + 1` orbit $\{x_t\}$ satisfies $\liminf_{t \to \infty} \delta(x_t) \ge 1$ **and** $\limsup_{t \to \infty} \delta(x_t) \ge \mathbf{1.712290177\dots}$.
   - **Non-Vacuous Gate-0 Separation (`[C]`):** Across all **`404` real primitive nontrivial cycles** of $3x \pm d$ ($|d| \le 299$, $\gcd(d, 6) = 1$, `5,943` elements, $\max x = 2{,}277{,}097$, 100% exact), **`3 / 404`** lie strictly below $\delta < 1.000$ (`3x - 1` $\{5, 7\}$ at `0.686269`, `3x + 23` $\{5, 19\}$ at `0.959568`, `3x + 55` $\{7, 19\}$ at `0.959568`), **`5 / 404`** lie in $\delta \le 1.000$ (plus `5x + 1` $\{1, 3\}$ at `1.000000`), and **`14 / 404`** lie strictly below our proved `3x + 1` floor `1.712290` (including `3x + 5` $\{19, 31, 49\}$ at `1.622750`).

4. **Exact Complexity Jumps, Halving-Increase Anomaly & Syracuse Mod-3 Bulk Bias (`[P]` + `[C]`):**  
   - Across all `4,999,999` odd $x \in [3, 10^7]$: the universal ceiling $\|3x+1\| - \|x\| \le +4$ is tight on **`36.412%`** of all odd inputs (`27.679%` for $\gcd(x, 6) = 1$; `53.878%` for $3 \mid x$), while `3x + 1` **strictly decreases** complexity ($\|3x+1\| < \|x\|$) `111` times (`0.0022%`, smallest at $x = 152{,}917$: $\|x\| = 39 \to \|7 \cdot 2^{16}\| = 38$).
   - **Halving-Increase Anomaly ($\|T(x)\| > \|3x + 1\|$):** Dividing $3x + 1$ by $2^a$ strictly **increases** integer complexity `5,657` times (`0.11314%` of odd $x \le 10^7$): `4,596` times when $3 \mid x$ (peaking at **`+3`** at $x = 1{,}778{,}031 = 3^8 \cdot 271$: `41 -> 45 -> 48`, so $\|T(x)\| - \|x\| = \mathbf{+7}$!) and `1,061` times inside the Syracuse invariant domain $\gcd(x, 6) = 1$ (`0.03183%`, peaking at **`+2`** at $x = 552{,}827$: `40 -> 42 -> 44`, and `||T(x)|| - ||x|| = +6` at $x = 1{,}360{,}799$). Remarkably, the **very smallest** coprime-to-6 halving-increase integer in $\mathbb{Z}_{\ge 1}$, **$x = 33{,}215 = 5\cdot 7\cdot 13\cdot 73$** (`31 -> 35 -> 36`, $T = 49{,}823$ prime), occurs at **step 313 of the canonical glide `63,728,127`**!
   - **Mod-12 Bulk Hierarchy & Zero-Residual Per-$a$ Bijection (`[P]` + `[C]`):** The mod-12 defect hierarchy persists at full **`+0.622`** amplitude in the bulk $[10^7, 3\times 10^7]$ (`mod 1`: `5.812`, `mod 7`: `6.027`, `mod 5`: `6.176`, `mod 11`: `6.434`), where $\mathbb{E}[\|x\|/\log_3 x] = 3.4005$ on $\gcd(x, 6) = 1$ (vs. `3.3752` on all integers). Because $x \mapsto (3x+1)/2^a$ is an **exact bijection** from $\{v_2(3x+1) = a\}$ onto $\{y \text{ odd} : y \equiv 2^a \pmod 3\}$, matched-scale per-$a$ outputs on $[1\text{M}, 2\text{M}]$ have **exact residual `+0.000000`**; the only bulk Syracuse complexity bias comes from the stationary $2/3 : 1/3$ mod-3 weighting toward the harder $2 \pmod 3$ class (`+0.069` defect shift) plus a minor (`< 0.015`) mod-9 exclusion when inputs are restricted to $\gcd(x, 6) = 1$.

5. **Honest Global Barrier (`[P]` + `[C]` + `[H]`):**  
   Any fixed defect cutoff $\delta(x) \le D$ captures only a **zero-density** polylogarithmic slice ($O((\log X)^{c(D)})$: e.g., at $X = 3\times 10^7$, only `110` coprime-to-6 integers satisfy $\delta < 1.71229$ and only `1.301%` satisfy $\delta \le 4.0$, falling from `77.2%` at $10^4$), whereas typical Collatz orbits live in the linear-growth bulk $\delta(x) \approx 0.40 \log_3 x$ (all 6 canonical glides track $\|x\|/\log_3 x \in [3.455, 3.530]$). Worse, because halving only obeys the **reverse** inequality $\|T(x)\| \ge \|3x+1\| - 2a$ and can actually increase complexity by up to $+3$ (giving $\|T(x)\| - \|x\| = +7$), neither $\|x\|$ nor $\delta(x)$ can act as a pointwise Lyapunov descent function.

---

## 1. Exact Complexity Theory & Proved-Exact Fast DP (`[P]` + `[C]`)

### 1.1 Selfridge Exact Maximum $E(k)$ & Zero-Defect Rigidity (`[P]`)

**Proposition 1 (Selfridge 1953 `[P]`):** Define $E(1) = 1$ and for $k \ge 2$,
$$E(3m) = 3^m \;\;(m \ge 1), \qquad E(3m + 1) = 4 \cdot 3^{m-1} \;\;(m \ge 1), \qquad E(3m + 2) = 2 \cdot 3^m \;\;(m \ge 0).$$
Then every $n \ge 1$ satisfies $n \le E(\|n\|)$, and consequently $\delta(n) := \|n\| - 3 \log_3 n \ge 0$, with $\delta(n) = 0$ if and only if $n = 3^k$ ($k \ge 1$).

*Proof.* By induction on $k = \|n\|$. Base cases $k \le 5$: $E(1)=1, E(2)=2, E(3)=3, E(4)=4, E(5)=6$, verified directly. For $k \ge 6$:
- *Multiplication:* For $i, j \ge 2$ with $i + j = k$, checking all six unordered pairs of residues mod 3 gives $E(i) E(j) \le E(i + j)$ (the two tight non-power-of-3 checks are $8 \cdot 3^{r+s-1} < 9 \cdot 3^{r+s-1} = E(3(r+s+1))$ and $16 \cdot 3^{r+s-2} < 18 \cdot 3^{r+s-2} = E(3(r+s)+2)$).
- *Addition:* If $a, b \ge 2$, then $a + b \le a \cdot b \le E(k)$. If $a = 1$, then $1 + E(k - 1) \le E(k)$ since $1 + 3^m \le 4\cdot 3^{m-1}$, $1 + 4\cdot 3^{m-1} \le 2\cdot 3^m$, and $1 + 2\cdot 3^m \le 3^{m+1}$ for all $m \ge 1$.

For $\delta(n) = \|n\| - 3\log_3 n$: if $\|n\| = 3m$, then $n \le 3^m$ with equality iff $n = 3^m$ ($\delta = 0$); if $\|n\| = 3m + 1$ ($m \ge 1$), then $\delta(n) \ge 4 - 3\log_3 4 = 2\delta(2) > 0$ (and $\delta(1) = 1 > 0$); if $\|n\| = 3m + 2$, then $\delta(n) \ge 2 - 3\log_3 2 = \delta(2) > 0$. $\square$

### 1.2 Proved-Exact Fast DP via Strictly Multiplicative Summands (`[P]` + `[C]`)

To avoid any unproved additive cutoff heuristic when computing $\|n\|$ up to $N = 30{,}000{,}004$, we prove an exact reduction:

**Lemma 1 (Strictly Multiplicative Summand Reduction `[P]`):** Let $n \ge 2$ have an optimal additive representation, and among all ordered pairs $(a, b) \in \mathbb{Z}_{\ge 1}^2$ with $a + b = n$, $\|a\| + \|b\| = \|n\|$, and $\|a\| \le \|b\|$, choose one minimizing $a$. Then:
1. Either $a = 1$, or $a$ is **strictly multiplicative**, i.e., $\|a\| < \|a_1\| + \|a_2\|$ for all $a_1, a_2 \ge 1$ with $a_1 + a_2 = a$. (In particular, $a \notin \{2, 3, 4, 5\}$, so $\|a\| \ge 5$ and $a \ge 6$.)
2. Setting $i = \|a\| \le \lfloor \|n\| / 2 \rfloor$, we have $n = a + b \le E(i) + E(\|n\| - i)$.

*Proof.* (1) Suppose $a > 1$ and $a = a_1 + a_2$ ($a_1, a_2 \ge 1$) with $\|a_1\| + \|a_2\| = \|a\|$. Then $\|a_1\| \le \|a\| - 1 < \|n\| / 2$, and by subadditivity $\|a_1\| + \|a_2 + b\| \le \|a_1\| + \|a_2\| + \|b\| = \|n\|$, forcing equality $\|a_1\| + \|a_2 + b\| = \|n\|$. Hence $\|a_2 + b\| = \|n\| - \|a_1\| > \|n\| / 2 > \|a_1\|$, while $1 \le a_1 < a$, contradicting minimality of $a$. Checking $2=1+1, 3=1+2, 4=1+3, 5=1+4$ gives $M_2 = M_3 = M_4 = \emptyset$ and $M_5 = \{6\}$. (2) Immediate from Proposition 1; moreover, because $\Delta E(m) = E(m+1) - E(m)$ is non-decreasing for $m \ge 1$, $i \mapsto E(i) + E(K - i)$ is non-increasing on $1 \le i \le \lfloor K/2 \rfloor$, so the search terminates soundly at the first $i$ with $E(i) + E(U - 1 - i) < n$. $\square$

**Computational Verification (`p1_exact_dp_and_spectrum.c`, `[C]`):**
- Cross-verified against brute-force $O(N^2)$ DP on all $n \in [1, 20{,}000]$: **`0` mismatches**.
- Exact $\|n\|$ computed on all $n \in [1, 30{,}000{,}004]$ in **`1.929s`** (`30 MB` RAM), with maximum required additive class `max_i = 9` (only `12` strictly multiplicative summands $\le 27$ ever tested: $\{6, 8, 9, 12, 14, 15, 16, 18, 20, 21, 24, 27\}$).
- Zero integers $n \le 30{,}000{,}004$ strictly needed $a \ge 6$ (consistent with the known smallest exception $353{,}942{,}783$ `[R: Iraids et al. 2012]`), **proved** over $[1, 30{,}000{,}004]$ rather than assumed.

---

## 2. Pillar 1: Exact Mod-12 Defect Spectrum & Unconditional Collatz Defect Floor (`[P]` + `[C]`)

### 2.1 Three Elementary Gap Lemmas (`[P]`)

For any sum $n = a + b$ ($1 \le a \le b$) achieving $\|n\| = \|a\| + \|b\|$, the defect obeys the exact identity
$$\delta(a + b) \;=\; \delta(b) + \|a\| - 3 \log_3\!\left(1 + \frac{a}{b}\right), \tag{1}$$
while for any optimal product $n = u \cdot v$ ($u, v \ge 2$, $\|n\| = \|u\| + \|v\|$), defect is strictly additive:
$$\delta(u \cdot v) \;=\; \delta(u) + \delta(v). \tag{2}$$

Let $\delta(2) := 2 - 3\log_3 2 = 0.107210739285628\dots$ and $\delta(5) := 5 - 3\log_3 5 = 0.605079437846218\dots$ (verified to 50 decimal digits in `p3_proof_verify.py`).

**Lemma 2 (First Three Universal Defect Gaps `[P]`):**
1. *(Gap 1)* Every $n \notin \{3^k : k \ge 1\}$ satisfies $\delta(n) \ge \delta(2)$.
2. *(Gap 2)* Every $n \notin \{3^k : k \ge 1\} \cup \{2 \cdot 3^k : k \ge 0\}$ satisfies $\delta(n) \ge 2\delta(2) = 0.214421479\dots$.
3. *(Gap 3)* Every $n \notin \{3^k : k \ge 1\} \cup \{2 \cdot 3^k : k \ge 0\} \cup \{4 \cdot 3^k : k \ge 0\}$ satisfies $\delta(n) \ge 3\delta(2) = 0.321632218\dots$.

*Proof.* All three follow by strong induction on $n$ (base cases $n \le 30$ verified exactly in `p3_proof_verify.py`). For the inductive step ($n > 9, 18, 24$ respectively):
- *Product $n = u \cdot v$:* By (2), if a factor exits the forbidden set, its defect already meets the lower bound; otherwise both factors lie in the forbidden set with total power of $2$ exceeding the forbidden threshold, so their defects add to at least $\delta(2)$, $2\delta(2)$, or $3\delta(2)$ respectively.
- *Sum $n = a + b$ ($1 \le a \le b$):* By (1) and $\delta(b) \ge 0$:
  - $a \ge 3 \implies \delta(n) \ge 3 - 3\log_3 2 = 1.10721 > 3\delta(2)$.
  - $a = 2 \implies \delta(n) \ge 2 - 3\log_3 2 = \delta(2)$ universally; for $n > 18$, $b \ge 17 \implies \delta(n) \ge 2 - 3\log_3(19/17) = 1.696 > 3\delta(2)$.
  - $a = 1$: for $n > 9$, $b \ge 9 \implies \delta(n) \ge 1 - 3\log_3(10/9) = 0.71229 > 3\delta(2) = 0.32163$. $\square$

### 2.2 Complete Classification of $\delta(n) < 1$ (`[P]`)

**Proposition 2 (Exact $\delta < 1$ Classification `[P]`, `[R: Altman–Zelinsky 2012]`):**
1. Every $n \ge 1$ with $\delta(n) < 1$ is a product of powers of $3$, elements of $\{2, 5, 7, 13, 19\}$, and at most one factor $3^k + 1$ ($k \ge 4$), with total defect $< 1$. Moreover, $\|3^k + 1\| = 3k + 1$ for all $k \ge 1$.
2. Among odd integers: $\{n \text{ odd} : \delta(n) < 1\} = \{3^k \cdot m : m \in \{3, 5, 7, 13, 19\},\; k \ge 0\}$. In particular, every odd $m \notin \{3^k : k \ge 1\}$ satisfies $\delta(m) \ge \delta(5) = 0.605079438\dots$, and
   $$\{x : \gcd(x, 6) = 1,\; \delta(x) < 1\} = \{5,\; 7,\; 13,\; 19\}, \qquad \{x : \gcd(x, 6) = 1,\; \delta(x) \le 1\} = \{1,\; 5,\; 7,\; 13,\; 19\}.$$

*Proof.* First, $\|3^k + 1\| \le 3k + 1$, and $E(3k) = 3^k < 3^k + 1$ forces $\|3^k + 1\| \ge 3k + 1$ for all $k \ge 1$. For (1), induct on $n$. Base check $n \le 25$: every $n \le 25$ with $\delta(n) < 1$ is a product from $\{3, 2, 5, 7, 13, 19\}$ (note $3^1+1=4=2^2, 3^2+1=10=2\cdot 5, 3^3+1=28=4\cdot 7$). For $n > 25$: if $n = u \cdot v$ is an optimal product, then $\delta(u), \delta(v) < 1$ and the induction hypothesis applies (at most one $3^k+1$ with $k \ge 4$, since $\delta(3^k+1) \ge 1 - 3\log_3(82/81) = 0.96643 > 1/2$). If $n = a + b$ ($1 \le a \le b$) is an optimal sum: $\|a\| < 1 + 3\log_3 2 = 2.8928 \implies a \in \{1, 2\}$. If $a = 2$, $3\log_3(1+2/b) > 1 \implies b < 2/(3^{1/3}-1) = 4.522 \implies n \le 6$. If $a = 1$, $3\log_3(1+1/b) > \delta(b)$: either $b = 3^k$ (giving $n = 3^k + 1$, always even!), or by Gap 1 $\delta(b) \ge \delta(2)$, forcing $1 + 1/b > 3^{2/3}/2 \implies b < 24.974 \implies n \le 25$. Part (2) follows immediately: all $3^k + 1$ and $2$ are even, and $2\delta(5) = 1.21016 > 1$ forbids products of two odd elements from $\{5, 7, 13, 19\}$. $\square$

### 2.3 Exact $2 \times 2$ Mod-12 Defect Phase Transition Theorem (`[P]` + `[C]`)

**Theorem 1 (Complete Pre-Accumulation Classification on All Four Coprime-to-6 Mod-12 Classes `[P]`):**
The exact first accumulation point $\delta_r^*$ of $\delta(x)$ on $\{x \ge 1 : x \equiv r \pmod{12}\}$, the exact infinite ray approaching $\delta_r^*$ from below, and the exact finite sporadic pre-limit exceptions are:

| Class $r \pmod{12}$ | Exact First Limit Point $\delta_r^*$ | Numerical Value | Exact Infinite Ray ($k \ge 1$) | Exact Complexity $\|x_k\|$ | Sporadic $x$ with $\delta(x) < \delta_r^*$ |
|---:|---|---:|---|---|---|
| $7 \pmod{12}$ | $1 + \delta(2) = 3 - 3\log_3 2$ | `1.107210739...` | $2 \cdot 3^k + 1$ | $3k + 3$ | $\emptyset$ |
| $1 \pmod{12}$ | $1 + 2\delta(2) = 5 - 6\log_3 2$ | `1.214421479...` | $4 \cdot 3^k + 1$ | $3k + 5$ | $\{1,\; 25\}$ |
| $11 \pmod{12}$ | $1 + \delta(5) + \delta(2) = 8 - 3\log_3 10$ | `1.712290177...` | $5(2 \cdot 3^k + 1)$ | $3k + 8$ | $\{11\}$ |
| $5 \pmod{12}$ | $1 + \delta(5) + 2\delta(2) = 10 - 3\log_3 20$ | `1.819500916...` | $5(4 \cdot 3^k + 1)$ | $3k + 10$ | $\{5,\; 17,\; 29,\; 125\}$ |

*(Note: $k = 1$ gives the leading ray members $7, 13, 35, 65$ respectively. Across $r \equiv 1 \pmod 3$ vs. $r \equiv 2 \pmod 3$, the first accumulation point jumps by exactly $\delta(5) = 0.605079438\dots$, and every odd integer $x \equiv 2 \pmod 3$ with $\delta(x) < 8 - 3\log_3 10$ belongs to $\{5, 11, 17, 65\} \cup \{5(2 \cdot 3^k + 1) : k \ge 1\}$.)*

*Proof (Four-Stage Exact Ladder).*
- **Exact Ray Complexities:** Since $E(3k+2) = 2\cdot 3^k < 2\cdot 3^k+1$ and $E(3k+4) = 4\cdot 3^k < 4\cdot 3^k+1$, we get $\|2\cdot 3^k+1\| = 3k+3$ and $\|4\cdot 3^k+1\| = 3k+5$ for all $k \ge 1$. For $5(2\cdot 3^k+1) \ge 35$ and $5(4\cdot 3^k+1) \ge 65$, reducing the upper bounds $3k+8$ or $3k+10$ by $1$ would yield defect $< 0.82 < 1$, impossible by Proposition 2(2).
- **Stage A ($\delta(x) < \delta_7^* = 1 + \delta(2)$ on all odd $\gcd(x, 6) = 1$):**
  - *Product $x = u \cdot v$ ($u, v \ge 5$ odd):* By Proposition 2(2), $\delta(x) \ge 2\delta(5) = 1.21016 > \delta_7^*$, impossible.
  - *Sum $x = a + b$ ($1 \le a \le b$):* $\|a\| < \delta_7^* + 3\log_3 2 = 3 \implies a \in \{1, 2\}$. For $a = 2$, $3\log_3(1+2/b) > 3\log_3 2 - 1 \implies b \le 5$ ($x \le 7$). For $a = 1$, $b$ is even and $\delta(b) - \delta(2) < 3\log_3(1+1/b)$: either $b = 2\cdot 3^k$ (giving the ray $x = 2\cdot 3^k + 1 \equiv 7 \pmod{12}$), or by Gap 2 $\delta(b) \ge 2\delta(2) \implies 3\log_3(1+1/b) > \delta(2) \implies b \le 24$ ($x \le 25$, giving $\{1, 5, 13\}$ plus $7, 19$).
  - Thus $\{x : \gcd(x, 6)=1,\; \delta(x) < \delta_7^*\} = \{1, 5, 13\} \cup \{2\cdot 3^k + 1 : k \ge 1\}$. In particular, $x = 5$ is the **unique** odd $x \equiv 2 \pmod 3$ below $\delta_7^*$, and Stage A proves the $7 \pmod{12}$ row!
- **Stage B ($\delta(x) < \delta_1^* = 1 + 2\delta(2)$ on $x \equiv 1 \pmod{12}$):**
  - *Product $x = u \cdot v$ ($u, v \ge 5$ odd):* Since $\delta(5) + \delta(7) = 1.29135 > \delta_1^*$, the unique product below $\delta_1^*$ is $5 \cdot 5 = 25$ ($\delta(25) = 1.21016$).
  - *Sum $x = a + b$ ($1 \le a \le b$):* $\|a\| < \delta_1^* + 3\log_3 2 = 3.1072 \implies a \in \{1, 2, 3\}$. For $a = 3$, $b \le 3$; for $a = 2$, $2 - \delta_1^* = 3\log_3(4/3)$ (exact rational!) gives $1 + 2/b > 4/3 \implies b \le 5$. For $a = 1$, $b = x - 1 \equiv 0 \pmod{12}$ (so $4 \mid b$ and $3 \mid b$) and $\delta(b) - 2\delta(2) < 3\log_3(1+1/b)$: either $b = 4\cdot 3^k$ (giving the ray $4\cdot 3^k + 1$), or by Gap 3 $\delta(b) \ge 3\delta(2) \implies 3\log_3(1+1/b) > \delta(2) \implies b \le 24$ ($b \in \{12, 24\} \implies x \in \{13, 25\}$). This proves the $1 \pmod{12}$ row!
- **Stage C ($\delta(x) < \delta_{11}^* = 8 - 3\log_3 10$ on all odd $x \equiv 2 \pmod 3$):**
  - *Sum $x = a + b$ ($1 \le a \le b$):* $\|a\| < \delta_{11}^* + 3\log_3 2 = 3.6051 \implies a \in \{1, 2, 3\}$. For $a = 3$, $b \le 4$ ($x \le 7$); for $a = 2$, $2 - \delta_{11}^* = 3\log_3(10/9)$ (exact rational!) forces $1 + 2/b > 10/9 \implies b \le 17$ ($x \le 19$). For $a = 1$, $b = x - 1 \equiv 4 \pmod 6$ (even and $3 \nmid b$) satisfies $\delta(b) - 3\log_3(1+1/b) < \delta_{11}^* - 1 = 0.712290$. For $b \ge 10$, $3\log_3(1+1/b) \le 3\log_3(11/10) = 0.26036$, forcing $\delta(b) < 0.97265 < 1$. By Proposition 2(1) with $3 \nmid b$, either $b = 3^k + 1$ ($k \ge 4$, where $\delta(b) - 3\log_3(1+1/b) = 1 - 3\log_3(1+2/3^k) \ge 1 - 3\log_3(83/81) = 0.93339 > 0.71229$, excluded!) or $b$ lies in the finite list $\{2^r (r \le 9),\; 5\cdot 2^r (r \le 3),\; 7\cdot 2^r (r \le 2)\}$ with $b \equiv 4 \pmod 6$. Checking every element (`p3_proof_verify.py`) yields exactly $b \in \{4, 10, 16, 64\} \implies x \in \{5, 11, 17, 65\}$.
  - *Product $x = p \cdot q$ ($p \equiv 2 \pmod 3$, $q \equiv 1 \pmod 3$, both odd coprime to 6):*
    - If $p = 5$, then $\delta(q) < \delta_{11}^* - \delta(5) = \delta_7^*$. By Stage A, $q \in \{13\} \cup \{2\cdot 3^k + 1 : k \ge 1\}$, yielding $x = 65$ and the ray $5(2\cdot 3^k + 1)$!
    - If $p \neq 5$, then by Proposition 2(2) $\delta(p) \ge 1$, so $\delta(q) < 0.712290 < 1$, forcing $q = 7$ ($\delta(7) = 0.686269$). Then $\delta(p) < \delta_{11}^* - \delta(7) = 1.026021 < \delta_7^*$, forcing $p = 5$ by Stage A — contradiction!
  - This proves Stage C (all odd $x \equiv 2 \pmod 3$ below $8 - 3\log_3 10$, and the $11 \pmod{12}$ row)!
- **Stage D ($\delta(x) < \delta_5^* = 10 - 3\log_3 20$ on $x \equiv 5 \pmod{12}$):**
  - *Sum $x = a + b$:* $\|a\| < 3.7123 \implies a \in \{1, 2, 3\}$. Direct bounds give $b \le 5$ ($a=3$) and $b \le 29$ ($a=2$, giving $\{5, 17, 29\}$). For $a = 1$, $b \equiv 4 \pmod{12}$ satisfies $\delta(b) - 3\log_3(1+1/b) < 0.819501$; for $b \ge 16$, $3\log_3(1+1/b) \le 0.16563 \implies \delta(b) < 0.98513 < 1$, and checking the exact finite list from Proposition 2(1) (`p3_proof_verify.py`) yields $b \in \{4, 16, 28, 64\} \implies x \in \{5, 17, 29, 65\}$.
  - *Product $x = p \cdot q$ ($p \equiv 2 \pmod 3$, $q \equiv 1 \pmod 3$):* If $p = 5$, then $q \equiv 1 \pmod{12}$ and $\delta(q) < \delta_5^* - \delta(5) = \delta_1^*$; by Stage B, $q \in \{1, 25\} \cup \{4\cdot 3^k + 1\}$, giving $\{5, 125\} \cup \{5(4\cdot 3^k + 1)\}$. If $p \neq 5$, Stage C implies $\delta(p) \ge \delta(17) = 1.263294$ (smallest defect among odd $p \equiv 2 \pmod 3$, $p > 5$), so $\delta(q) < \delta_5^* - \delta(17) = 0.556207 < \delta(7) = 0.686269$, impossible by Proposition 2(2)! $\square$

**Exhaustive Computational Confirmation (`p1_exact_dp_and_spectrum.c`, `[C]`):** Scanning all $30{,}000{,}004$ integers:
- $x \equiv 7 \pmod{12}$, $\delta < \delta_7^*$: `15` total (`15` ray, `0` sporadic, **`0` unexpected**).
- $x \equiv 1 \pmod{12}$, $\delta < \delta_1^*$: `16` total (`14` ray, `2` sporadic, **`0` unexpected**).
- $x \equiv 11 \pmod{12}$, $\delta < \delta_{11}^*$: `14` total (`13` ray, `1` sporadic, **`0` unexpected**).
- $x \equiv 5 \pmod{12}$, $\delta < \delta_5^*$: `16` total (`12` ray, `4` sporadic, **`0` unexpected**).

### 2.4 Exact Ray Escapes & Unconditional `3x + 1` Cycle / Divergence Defect Floor (`[P]`)

**Proposition 3 (Exact One-Step Ray Escapes `[P]`):**
1. For every $k \ge 1$, $x_k = 2 \cdot 3^k + 1 \equiv 7 \pmod{12}$ has $T(x_k) = 3^{k+1} + 2 \equiv 2 \pmod 3$ with **exact** complexity $\|T(x_k)\| = 3k + 5 = \|x_k\| + 2$ and $\delta(T(x_k)) = 2 - 3\log_3(1 + 2 \cdot 3^{-k-1}) \nearrow 2$. *(Proof: $3(2\cdot 3^k+1)+1 = 2(3^{k+1}+2)$ with $3^{k+1}+2$ odd; upper bound $\|3^{k+1}+2\| \le 3k+5$, while $\le 3k+4$ would imply $\delta(3^{k+1}+2) < 1$, impossible for $k \ge 1$ by Proposition 2(2) and $\|11\| = 8$.)*
2. For every $k \ge 1$, $x_k = 5(2\cdot 3^k + 1) = 10 \cdot 3^k + 5 \equiv 11 \pmod{12}$ has
   $$T(x_k) = \frac{30 \cdot 3^k + 16}{2} = 5 \cdot 3^{k+1} + 8 \equiv 2 \pmod 3,$$
   which is odd, $\ge 53$, and satisfies $T(x_k) \equiv 3 \pmod 5$ (so $5 \nmid T(x_k)$). Hence $T(x_k) \notin \{5, 11, 17, 65\} \cup \{5(2\cdot 3^m+1) : m \ge 1\}$, forcing $\delta(T(x_k)) \ge 8 - 3\log_3 10$! Moreover, writing $5 \cdot 3^{k+1} + 8 = 3(5 \cdot 3^k + 2) + 2$ yields $\|T(x_k)\| \le 3k + 12$ (asymptotic defect $4 + \delta(5) = 4.605079$, attained identically for all $6 \le k \le 13$, with an accidental factorization drop $3653 = 13 \cdot 281$ at $k = 5$).

**Theorem 2 (Unconditional Collatz Cycle & Divergence Defect Floor `[P]`):**
1. Every nontrivial positive `3x + 1` cycle $C$ satisfies
   $$\min_{x \in C} \delta(x) > 1.000000 \qquad \text{and} \qquad \max_{x \in C} \delta(x) \;\ge\; 8 - 3\log_3 10 \;=\; \mathbf{1.712290177\dots}$$
2. Every divergent positive `3x + 1` orbit $\{x_t\}_{t \ge 0}$ satisfies
   $$\liminf_{t \to \infty} \delta(x_t) \;\ge\; 1.000000 \qquad \text{and} \qquad \limsup_{t \to \infty} \delta(x_t) \;\ge\; 8 - 3\log_3 10 \;=\; \mathbf{1.712290177\dots}$$

*Proof.* (a) Every element of a nontrivial cycle or the tail of a divergent orbit has $\gcd(x, 6) = 1$ and avoids the finite trivial attractor $\{1, 5, 7, 13, 19\}$ (verified in `p3_proof_verify.py`: all converge to `1` in $\le 6$ steps); by Proposition 2(2), every other coprime-to-6 integer has $\delta(x) > 1$.  
(b) No nontrivial cycle and no divergent tail can lie entirely inside $x_t \equiv 1 \pmod 3$: since $3x + 1 \equiv 1 \pmod 3$, odd $a_t = v_2(3x_t + 1)$ sends $x_t \mapsto (3x_t + 1)/2^{a_t} \equiv 2 \pmod 3$, so staying in $1 \pmod 3$ forces even $a_t \ge 2$ at every step, hence $x_{t+1} \le (3x_t + 1)/4 < x_t$ strictly down to $1$.  
(c) Thus any nontrivial cycle contains at least one $x \equiv 2 \pmod 3$, and any divergent orbit visits $x \equiv 2 \pmod 3$ infinitely often. If such an $x$ had $\delta(x) < 8 - 3\log_3 10$, then by Theorem 1 (Stage C) either $x \in \{5, 11, 17, 65\}$ (all converge to `1` in $\le 7$ steps: $65 \to 49 \to 37 \to 7 \to 11 \to 17 \to 13 \to 5 \to 1$, impossible!) or $x = 5(2\cdot 3^k + 1)$ for some $k \ge 1$, in which case Proposition 3(2) guarantees $\delta(T(x)) \ge 8 - 3\log_3 10$. $\square$

### 2.5 Gate-0 Non-Vacuity & Complete `404`-Cycle Census (`[C]`)

Why does Theorem 2 NOT vacuously eliminate all Collatz-type dynamics? Scanning **all `404` real primitive nontrivial cycles** of $3x \pm d$ ($|d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$; `5,943` elements, $\max x = 2{,}277{,}097$, 100% exact $\|x\|$) plus `5x + 1` controls (`p1_exact_dp_and_spectrum.c`):

- **Exact Distribution of $\max_{x \in C} \delta(x)$ across all `404` real primitive cycles:**  
  Range `[0.686269, 7.244137]`, element-weighted mean $\delta = 2.935153$, mean $\|x\|/\log_3 x = 3.457882$.  
  Counts: **`< 1.000`: `3`** | **`<= 1.000`: `5`** | **`< 1.71229`: `14`** | `< 2.0`: `21` | `< 3.0`: `88` | `< 4.0`: `217` | `>= 4.0`: `187`.
- **Key Separated Gate-0 Cycles Below Our Proved `3x + 1` Floor (`1.712290`):**

| Map | Cycle $C$ | Length $K$ | $\min_{x \in C} \delta(x)$ | $\max_{x \in C} \delta(x)$ | Relation to `3x + 1` Floor |
|---|---|---:|---:|---:|---|
| `3x - 1` | $\{5,\; 7\}$ | `2` | `0.605079` | **`0.686269`** | Strictly below $\delta < 1$ (unique $< 0.95$) |
| `3x + 23` | $\{5,\; 19\}$ | `2` | `0.605079` | `0.959568` | Strictly below $\delta < 1$ |
| `3x + 55` | $\{7,\; 19\}$ | `2` | `0.686269` | `0.959568` | Strictly below $\delta < 1$ |
| `5x + 1` | $\{1,\; 3\}$ | `2` | `0.000000` | `1.000000` | At $\delta \le 1$ (also `3x+11` $\{1,7\}$, `3x+17` $\{1,5\}$) |
| `3x + 5` | $\{19,\; 31,\; 49\}$ | `3` | `0.959568` | **`1.622750`** | Strictly below `1.712290` (`14/404` total) |
| `3x - 1` | $\{17, 25, 37, 55, 41, 61, 91\}$ | `7` | `1.057104` | `1.859283` | Just above `1.712290` (peaks at `41`) |
| `5x + 1` | $\{17,\; 43,\; 27\}$ | `3` | `0.000000` | `1.729224` | Just above `1.712290` (peaks at `43`) |

---

## 3. Pillar 2: Exact One-Step Complexity Jumps & The Halving-Increase Anomaly (`[P]` + `[C]`)

### 3.1 Exact Distribution of $\|3x + 1\| - \|x\|$ Over $x \in [3, 10^7]$ (`[P]` + `[C]`)

By $\|3x + 1\| \le \|3\| + \|x\| + \|1\| = \|x\| + 4$, every odd $x \ge 1$ obeys $\Delta_3(x) := \|3x + 1\| - \|x\| \le +4$ (`[P]`). Evaluating $\Delta_3(x)$ exactly across all `4,999,999` odd integers $x \in [3, 10^7]$ (`p2_jumps_and_scaling.c`):

| $\Delta_3 = \|3x+1\| - \|x\|$ | All Odd (`N = 4,999,999`) | $\gcd(x, 6) = 1$ (`N = 3,333,332`) | $3 \mid x$ (`N = 1,666,667`) |
|---:|---:|---:|---:|
| **`-1`** | `111` (`0.002%`) | `100` (`0.003%`) | `11` (`0.001%`) |
| `0` | `7,697` (`0.154%`) | `7,086` (`0.213%`) | `611` (`0.037%`) |
| `+1` | `135,796` (`2.716%`) | `118,799` (`3.564%`) | `16,997` (`1.020%`) |
| `+2` | `882,921` (`17.658%`) | `716,773` (`21.503%`) | `166,148` (`9.969%`) |
| `+3` | `2,152,889` (`43.058%`) | `1,567,948` (`47.038%`) | `584,941` (`35.096%`) |
| **`+4`** *(ceiling tight)* | **`1,820,585` (`36.412%`)** | **`922,626` (`27.679%`)** | **`897,959` (`53.878%`)** |
| **Mean $\Delta_3$** | **`3.128507`** | **`2.983979`** | **`3.417564`** |
| **Mean $\|T(x)\| - \|x\|$** | **`-0.618783`** | **`-0.817771`** | **`-0.220807`** |
| **Mean $\delta(T(x)) - \delta(x)$** | **`+0.166796`** | **`-0.032192`** | **`+0.564770`** |

**Key Structural Findings:**
1. **Why naive all-odd defect drift looks positive (`+0.1668`) while $\gcd(x, 6) = 1$ drift is slightly negative (`-0.0322`):** One-third of all odd integers satisfy $3 \mid x$, which enjoy a massive complexity discount ($\|3m\| \le \|m\| + 3$), whereas $T(x)$ always lands in $\gcd(T(x), 6) = 1$ (losing the $3 \mid x$ discount by `+0.5648` in one step!). Inside the true Syracuse invariant domain $\gcd(x, 6) = 1$, mean $\delta(T) - \delta(x) = -0.0322$ simply tracks the average scale contraction $\mathbb{E}[\log_3(T(x)/x)] = \log_3(3/4) = -0.2619$ times the defect slope $\approx 0.40$ (partially offset by the $+0.069$ mod-3 shift into $2 \pmod 3$).
2. **Complexity-Decreasing `3x + 1` Steps ($\|3x + 1\| < \|x\|$):** Occurs **`111`** times for odd $x \le 10^7$ (`100` with $\gcd(x, 6) = 1$, smallest at **$x = 152{,}917 = 29 \cdot 5273$**, $\|152{,}917\| = 39$, $3x + 1 = 458{,}752 = 7 \cdot 2^{16}$ with $\|458{,}752\| = \|7\| + 32 = 38 < 39$, dropping defect by `-4.000` in `3x + 1` alone!).

### 3.2 The Halving-Increase Anomaly ($\|T(x)\| > \|3x + 1\|$) (`[C]`)

Although $\|2m\| \le \|m\| + 2$ universally, halving an even integer can **strictly increase** Mahler–Popken complexity ($\|2m\| < \|m\|$, occurring for `5,818 / 10,000,000` integers `m <= 10^7`, `0.05818%`, smallest $m = 1{,}499$: $\|2998\| = 24 < 25 = \|1499\|$). Along Syracuse steps $x \mapsto 3x + 1 \mapsto T(x)$ for odd $x \le 10^7$:

- **Total Syracuse halving-increase events ($\|T(x)\| > \|3x + 1\|$):** **`5,657`** (`0.11314%` of all odd $x \le 10^7$), splitting sharply into:
  - **$3 \mid x$ (`4,596` events, `0.27576%`):** `+1`: `4,330`, `+2`: `256`, **`+3`: `10`**.  
    - *Smallest overall witness:* **$x = 999 = 3^3 \cdot 37$** ($\|999\| = 20 \to \|2998\| = 24 \to \|1499\| = 25$; $1499$ is prime!).
    - *Record `+3` halving-increase & `+7` single-step Syracuse jump:* **$x = 1{,}778{,}031 = 3^8 \cdot 271$** ($\|x\| = 41 \to \|3x+1\| = \|1 + 3^9 \cdot 271\| = 45 \to \|T(x)\| = \|2{,}667{,}047\| = \mathbf{48}$, with $2{,}667{,}047$ prime!). Dividing by `2` destroys the `1 + 3^9 * 271` tree, spiking complexity by **`+3`** and defect from `2.702` to `7.595` (`+4.893`) in one halving!
  - **$\gcd(x, 6) = 1$ (`1,061` events, `0.03183%`):** `+1`: `1,045`, **`+2`: `16`**, `+3`: `0`.  
    - *Smallest coprime-to-6 witness (and real glide occurrence!):* **$x = 33{,}215 = 5 \cdot 7 \cdot 13 \cdot 73$** ($\|33{,}215\| = 31 \to \|99{,}646\| = 35 \to \|49{,}823\| = \mathbf{36}$, $49{,}823$ prime). Remarkably, this exact integer appears at **step 313 of the canonical glide `63,728,127`**!
    - *Record coprime-to-6 `+2` halving-increase:* **$x = 552{,}827 = 11 \cdot 29 \cdot 1733$** ($\|x\| = 40 \to \|3x+1\| = 42 \to \|829{,}241\| = \mathbf{44}$).
    - *Record coprime-to-6 `+6` Syracuse jump:* **$x = 1{,}360{,}799 = 11 \cdot 17 \cdot 19 \cdot 383$** ($\|x\| = 43 \to \|3x+1\| = 47 \to \|2{,}041{,}199\| = \mathbf{49}$, $2{,}041{,}199$ prime).

---

## 4. Pillar 3: Complexity-Defect Scaling Along Orbits vs. Random Coprime-to-6 Integers (`[P]` + `[C]`)

### 4.1 Decade Scaling & Persistence of the Mod-12 Bulk Hierarchy (`[C]`)

Evaluating exact $\mathbb{E}[\|x\|/\log_3 x]$ and $\mathbb{E}[\delta(x)]$ on odd $\gcd(x, 6) = 1$ integers across six scale windows up to $3 \times 10^7$ (`p2_jumps_and_scaling.c`):

| Scale Window | $N_{\mathrm{cop6}}$ | $\mathbb{E}[\delta(x)]$ | $\mathbb{E}[\|x\|/\log_3 x]$ | $\mathbb{E}[\delta(x)/\log_3 x]$ | `1 mod 12` | `7 mod 12` | `5 mod 12` | `11 mod 12` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `[10^3, 10^4]` | `3,000` | `3.5139` | `3.45644` | `0.45644` | `3.1458` | `3.4247` | `3.5874` | `3.8979` |
| `[10^4, 10^5]` | `30,000` | `4.2769` | `3.43661` | `0.43661` | `3.9399` | `4.1864` | `4.3459` | `4.6356` |
| `[10^5, 10^6]` | `300,000` | `5.0035` | `3.42071` | `0.42071` | `4.6843` | `4.9153` | `5.0688` | `5.3456` |
| `[10^6, 10^7]` | `3,000,000` | `5.7015` | `3.40754` | `0.40754` | `5.3959` | `5.6153` | `5.7662` | `6.0285` |
| `[5e6, 10^7]` | `1,666,666` | `5.8316` | `3.40521` | `0.40521` | `5.5281` | `5.7454` | `5.8958` | `6.1570` |
| `[10^7, 3e7]` | `6,666,667` | `6.1120` | **`3.40052`** | **`0.40052`** | **`5.8117`** | **`6.0270`** | **`6.1756`** | **`6.4336`** |

*(Baseline comparison on `[10^7, 3e7]`: across **all** `20,000,000` integers $n$ including multiples of $2$ and $3$, $\mathbb{E}[\delta(n)] = 5.7253$ and $\mathbb{E}[\|n\|/\log_3 n] = 3.37517$; restricting to $\gcd(x, 6) = 1$ adds `+0.3866` defect because the cheapest prime factors `2` and `3` are absent.)*

Remarkably, the mod-12 hierarchy persists into the $3 \times 10^7$ bulk at a nearly scale-invariant spread of **`+0.6218`** from `1 (mod 12)` (where $12 \mid (x - 1)$ enables cheap `1 + 12m` trees) up to `11 (mod 12)` (where neither $3$ nor $4$ divides $x - 1$).

### 4.2 Exact Zero-Residual Per-$a$ Bijection & Stationary Mod-3 Enrichment (`[P]` + `[C]`)

Does the `+1` and `3x` algebraic structure of $T(x) = (3x + 1)/2^a$ imprint a hidden complexity bias on Syracuse outputs?
- **Exact Per-$a$ Bijection (`[P]` + `[C]`):** For each fixed $a \ge 1$, $x \mapsto (3x+1)/2^a$ is an **exact bijection** from $\{x \text{ odd} : v_2(3x+1) = a\}$ onto $\{y \text{ odd} : y \equiv 2^a \pmod 3\}$ (i.e., $\{5, 11\} \pmod{12}$ for odd $a$, $\{1, 7\} \pmod{12}$ for even $a$). Verified untruncated on $W_2 = [10^6, 2\times 10^6]$ (`166,667` outputs per $a$ for $a = 1, 2, 3$): **`residual = +0.000000`** identically!
- **Stationary Mod-3 Enrichment (`[P]` + `[C]`):** Under Haar valuation weights $\mathbb{P}(a = k) = 2^{-k}$, odd $a$ carries probability $\sum_{j \ge 0} 2^{-(2j+1)} = 2/3$ and even $a$ carries $1/3$, inducing the exact Syracuse stationary mod-12 measure $\pi_{\mathrm{Syr}} = (\frac{1}{6}, \frac{1}{6}, \frac{1}{3}, \frac{1}{3})$ on $(1, 7, 5, 11) \pmod{12}$. On `[100k, 200k]`, this shifts $\mathbb{E}[\delta]$ upward by **`+0.0695`** (`4.6388 -> 4.7083`) relative to uniform coprime-to-6; restricting inputs to $\gcd(x, 6) = 1$ introduces only a tiny mod-9 exclusion (`|residual| < 0.015` within each mod-12 class, because $3 \mid x \iff 2^a y \equiv 1 \pmod 9$).

### 4.3 Telemetry on All Six Canonical `3x + 1` Glides (`[C]`)

| Canonical Glide $x_0$ | Odd Steps $K$ | Exact Coverage ($\le 30\text{M}$) | $\max x_t$ | Mean $\delta(x_t)$ | $\max \delta(x_t)$ | Mean $\frac{\|x_t\|}{\log_3 x_t}$ | Mean $\Delta \delta$ | Halving Increases |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `27` | `41` | `41 / 41` | `3,077` | `2.6084` | `5.0377` | `3.52970` | `+0.0244` | `0` |
| `703` | `62` | `62 / 62` | `83,501` | `3.5575` | `5.1611` | `3.48063` | `-0.0177` | `0` |
| `9663` | `66` | `66 / 66` | `9,038,141` | `4.2875` | `6.9406` | `3.47348` | `-0.0446` | `0` |
| `77031` | `129` | `129 / 129` | `7,311,005` | `4.4446` | `7.0187` | `3.46601` | `-0.0176` | `0` |
| `837799` | `195` | `147 / 195` | `991,661,525` | `4.6765` | `7.6830` | `3.45462` | `-0.0139` | `0` |
| `63728127` | `357` | `98 / 357` | `322,205,345,153` | `4.3282` | `6.8631` | `3.45760` | `-0.0350` | **`1`** *(step 313: `33215`)* |

All six glides sit squarely in the linear-growth bulk ($\|x_t\|/\log_3 x_t \in [3.455, 3.530]$, matching finite-size coprime-to-6 integers plus the $2/3 : 1/3$ mod-3 enrichment), far above our `1.712290` defect floor.

---

## 5. Pillar 4: Honest Global Barrier (`[P]` + `[C]` + `[H]`)

Why can Mahler–Popken integer complexity NOT resolve the global Collatz conjecture? Two structural walls block promotion to general cycles or divergent orbits:

1. **Zero-Density Polylogarithmic Sparsity of Bounded-Defect Slices (`[P]` + `[C]` + `[R: Altman 2014]`):**  
   By Altman's well-ordering theorem, for every fixed defect cutoff $D < \infty$, the set $\{x \le X : \gcd(x, 6) = 1,\; \delta(x) \le D\}$ is generated by finitely many algebraic leader templates of bounded tree depth, hence has cardinality at most polylogarithmic $O((\log X)^{c(D)})$ — **asymptotic density zero** inside $\mathbb{Z}_{\ge 1}$. Our exact count across scales (`p1_exact_dp_and_spectrum.c`, `[C]`) displays the collapse directly:

   | Upper Bound $X$ | Coprime-to-6 $\le X$ | $\delta \le 1.0$ | $\delta < 1.71229$ | $\delta \le 2.0$ | $\delta \le 3.0$ | $\delta \le 4.0$ (Share) |
   |---:|---:|---:|---:|---:|---:|---:|
   | `10,000` | `3,333` | `5` | `52` | `118` | `959` | `2,573` (`77.198%`) |
   | `100,000` | `33,333` | `5` | `68` | `172` | `2,304` | `13,417` (`40.251%`) |
   | `1,000,000` | `333,333` | `5` | `85` | `228` | `4,122` | `41,944` (`12.583%`) |
   | `10,000,000` | `3,333,333` | `5` | `102` | `288` | `6,387` | `94,225` (`2.827%`) |
   | `30,000,000` | `10,000,000` | `5` | `110` | `319` | `7,670` | `130,067` (`1.301%`) |

   Meanwhile, generic odd coprime-to-6 integers (and all six canonical glides, plus the `404` real primitive cycles) live in the **linear-defect bulk** $\delta(x) \sim (c_{\mathrm{MP}} - 3) \log_3 x \approx 0.40 \log_3 x \to \infty$ (`[C]` + `[H]`). Even pushing Theorem 2's defect floor to any fixed constant $D = 2, 3, 10$ would still exclude only a zero-density slice and leave the bulk untouched.

2. **Wrong-Way Halving Inequality & Failure of Pointwise Lyapunov Descent (`[P]` + `[C]`):**  
   While multiplication-and-addition obeys the clean upper bound $\|3x + 1\| \le \|x\| + 4$, dividing by $2^a$ yields only the **lower** bound $\|T(x)\| \ge \|3x + 1\| - 2a$ — pointing in the **wrong direction** to bound $\|T(x)\|$ from above! As Section 3.2 proves empirically, halving genuinely **increases** complexity (`+3` on odd $x \le 10^7$, `+2` on $\gcd(x, 6) = 1$, giving $\|T(x)\| - \|x\| = +7$ and $+6$ respectively, and occurring live on `63,728,127` at step 313). Thus neither $\|x\|$ nor $\delta(x)$ admits a pointwise Syracuse upper-bound Lyapunov inequality.

---

## 6. Brutally Honest Verdict: What Survived vs. What Was Killed

### What Survived (`[P]` + `[C]`)
- **Complete Self-Contained Mod-12 Defect Ladder (`Theorem 1`, `[P]`):** Exact first accumulation points $\delta_r^*$ and complete pre-limit classifications across **all four** coprime-to-6 classes mod 12 (`7`: `1.107211`, `1`: `1.214421`, `11`: `1.712290`, `5`: `1.819501`), proved from scratch with zero external dependencies and exhaustively verified up to $30{,}000{,}004$ (`0` unexpected integers).
- **Unconditional Collatz Cycle & Divergence Defect Floor (`Theorem 2`, `[P]`):** Every nontrivial `3x + 1` cycle has $\min \delta > 1$ and $\max \delta \ge 8 - 3\log_3 10 = 1.712290177\dots$ (and every divergent orbit has $\liminf \delta \ge 1$, $\limsup \delta \ge 1.712290177\dots$), cleanly separating `3x + 1` from `14 / 404` real primitive `3x ± d` cycles (including `3x - 1` $\{5, 7\}$ at `0.6863` and `3x + 5` $\{19, 31, 49\}$ at `1.6228`) plus `5x + 1` $\{1, 3\}$ (`1.0000`).
- **Proved-Exact Fast Complexity Algorithm (`Lemma 1`, `[P]` + `[C]`):** $30{,}000{,}004$ exact complexities in `1.93s` (`30 MB` RAM) with zero heuristic assumptions.
- **Exact One-Step & Anomaly Anatomy (`[C]`):** Exact distribution of $\|3x+1\| - \|x\| \in [-1, +4]$ across $5\times 10^6$ odd inputs, `111` complexity-decreasing `3x+1` steps (smallest $x = 152{,}917$), `5,657` Syracuse halving-increase anomalies (up to `+3` at $1{,}778{,}031$, and `+1` live on canonical glide `63,728,127` at $x = 33{,}215$), exact persistence of the `+0.62` mod-12 bulk hierarchy, and exact `+0.000000` per-$a$ Syracuse bijection residual.

### What Was Killed (`[P]` + `[C]`)
- **Mahler–Popken Complexity as a Pointwise Lyapunov Function — KILLED (`[P]` + `[C]`):** Halving obeys only the reverse bound $\|T(x)\| \ge \|3x+1\| - 2a$ and strictly increases complexity on `0.0318%` of $\gcd(x, 6) = 1$ steps (up to $\|T(x)\| - \|x\| = +6$ on $\gcd(x, 6) = 1$ and $+7$ on $3 \mid x$).
- **Hidden Non-Residue Syracuse Complexity Bias — KILLED (`[P]` + `[C]`):** Conditioned on valuation $a$, $x \mapsto (3x+1)/2^a$ is an exact bijection onto $\{y \equiv 2^a \pmod 3\}$, yielding `0.000000` residual; the observed `+0.069` bulk shift is purely the Haar $2/3 : 1/3$ mod-3 stationary measure favoring $2 \pmod 3$.
- **Bounded-Defect Cycle Exclusion as a Global Attack — KILLED (`[P]` + `[C]` + `[H]`):** Fixed-$\delta$ regions have density $O((\log X)^{c(D)} / X) \to 0$ (`1.30%` for $\delta \le 4$ at $3\times 10^7$), whereas real orbits and cycles grow linearly in defect ($\delta(x) \approx 0.40 \log_3 x$).

---

## 7. Artifact & Verification Summary

- `p1_exact_dp_and_spectrum.c`: Cross-verifies exact DP vs. brute-force $O(N^2)$ DP on $[1, 20{,}000]$ (`0` mismatches), computes exact $\|n\|$ up to $30{,}000{,}004$ (`1.929s`), verifies all four mod-12 pre-accumulation theorems (`0` unexpected), traces ray escapes, runs the complete `404`-cycle census, and tabulates bounded-defect sparsity.
- `p2_jumps_and_scaling.c`: Computes exact $\|3x+1\| - \|x\|$ and halving-increase distributions on $[3, 10^7]$, decade scaling up to $3\times 10^7$, untruncated matched-scale & per-$a$ Syracuse bias tests, and telemetry on all six canonical glides.
- `p3_proof_verify.py`: 50-digit arbitrary-precision verification of all Gap Lemma base cases ($n \le 30$), exact rational proof cutoffs, finite additive enumerations, sporadic orbit convergence, and 1-step ray escapes.
- `replay.sh`: Compiles with `-O2 -Wall -Wextra -Werror -std=c11` and executes all three programs under `ulimit -v 240000` and `timeout 12s` (exit `0`).
