# Stage-2 Certified Permanent-Theory Proof — `CSR` (Critical-Slope Renewal + Ridout: Equidistribution of Deterministic Continuation Bits Past `p = 1`)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (`Theorems 1–7, 9`, Waves 54–66)** (Waves 54, 58, 60, 63, and 66 hostile adversarial referee passes passed with zero fatal flaws; all Stage-1 leaks `R1–R6`, Wave 59 errata `E1–E6`, Wave 63 errata `E7-1/2/3`, and Wave 66 errata `E9-1/2/3/4` repaired, reaching unconditional `j(L) = ⌊0.47617 log₂ log₂ L⌋` off `O(√k)` scales, conditional all-scale **`Master Theorem 7`** `j(L) = c_* √L` under `RST` `ABC`, and Stage-2 certified conditional reduction **`Theorem 9`** [`CSR ⟸ Deep-Chain Budget W`]).
> **Q2 correction:** Theorem 5 below retains its binomial conditioning factor outside the central range. The [all-slice estimate](../contrib/evanoman/wave1/csr-metric.md) is a separate paper argument, not part of the earlier certification.
> **Executable Gate-0 Verification:** [`scripts/gauntlet_wave53_csr.py`](../../scripts/gauntlet_wave53_csr.py) (`5/5` pass, `7.82s`, `0 / 1,660,215` white-wall violations) & [`scripts/gauntlet_wave54_a1_asymmetry_and_csr.py`](../../scripts/gauntlet_wave54_a1_asymmetry_and_csr.py) (`6.69s`, `0 / 14,491` `D1` violations, `0 / 16,651` `y_0 ≥ 3^K`).
> **Scope Boundary:** Unconditional modulo the classical 2-variable `{∞, 2, 3}` Schlickewei/Ridout Subspace Theorem (`RidoutTwoThreeHyp` below). Ineffective (no rate), sign-blind (`S_{3n-1}(L) = -S_{3n+1}(L)`), and **not** a global Collatz closure engine (`fails A1, A3, A7, A8`; clears `A4` [`T_g`] and `A5` [Rényi-2] simultaneously).

---

## 1. Theorem Statements

Let $T(n) = (3n + 1)/2$ for odd $n$ and $n/2$ for even $n$ be the Terras map. For $L \ge 1$, let $E_1(L) := \{x \in [0, 2^L) : \sigma_{\mathrm{coeff}}(x) > L\}$ be the set of coefficient-admissible $L$-bit starts (words $w \in \{0, 1\}^L$ with $3^{k_s} > 2^s$ for all $1 \le s \le L$, uniquely indexing $x_0(w) \in [0, 2^L)$), and let $y_0(w) := T^L(x_0(w))$ and $b_{L+r}(x) := T^{L+r}(x) \bmod 2$ be the deterministic continuation bits past Terras's $p = 1$ horizon.

- **Theorem 1 (First Continuation-Bit Equidistribution Past `p = 1`):**
  Assuming `RidoutTwoThreeHyp` (a proved theorem of Schlickewei/Ridout),
  $$S(L) \;:=\; \sum_{x \in E_1(L)} (-1)^{T^L(x)} \;=\; o\!\left(|E_1(L)|\right) \qquad (L \to \infty).$$
- **Theorem 2 (Fixed-`j` Continuation-Block Equidistribution Past `p = 1`):**
  Assuming `RidoutTwoThreeHyp`, for every fixed $j \ge 1$ and every $r \in \{0, 1\}^j$,
  $$\#\!\left\{x \in E_1(L) : \big(b_L(x), \dots, b_{L+j-1}(x)\big) = r\right\} \;=\; \big(2^{-j} + o_j(1)\big)\,|E_1(L)| \qquad (L \to \infty).$$

---

## 2. External Classical Input (`RidoutTwoThreeHyp`)

**Proposition `S'` (`RidoutTwoThreeHyp`, proved from Schlickewei's `n = 2`, `S = {∞, 2, 3}` Subspace Theorem):**
For every $c \in \mathbb{Z} \setminus \{0\}$ and $\delta > 0$, there exists $N_0(\delta, c) \in \mathbb{N}$ such that whenever $r \cdot 2^n - q \cdot 3^J = c$ with $r, q \in \mathbb{Z} \setminus \{0\}$ and $n + J \ge N_0$,
$$3^J \;\le\; |r| \cdot \left(2^n 3^J\right)^\delta.$$

*Derivation from Schlickewei (`n = 2, S = {∞, 2, 3}`):* Assume $\delta \le 1$ and suppose $|r| < 3^J (2^n 3^J)^{-\delta}$. Put $(X, Y) = (r 2^n, q 3^J) \in \mathbb{Z}^2 \setminus \{0\}$. Taking independent rational forms $(X - Y, Y)$ at $\infty$ and $(X, Y)$ at $2$ and $3$ gives
$$\prod_{v \in \{\infty, 2, 3\}} |L_{v,1}(X,Y)|_v |L_{v,2}(X,Y)|_v \;\le\; |c| \cdot |q| \cdot 2^{-n} \;<\; 2 c^2 (2^n 3^J)^{-\delta} \;<\; \|(X,Y)\|^{-\delta/2}$$
for all sufficiently large $n + J$ (since $|q| 3^J \le |r| 2^n + |c|$ and $\|(X,Y)\| \le 2 \cdot 2^n 3^J$). By Schlickewei's integer Subspace Theorem, the remaining points $(X, Y)$ lie on finitely many lines $a X + b Y = 0$. Each line intersects $X - Y = c$ in at most one point ($X = b c / (a + b)$ if $a + b \neq 0$; empty if $a + b = 0$), yielding finitely many $(X, Y)$, and since $X, Y \neq 0$, $n \le v_2(X)$ and $J \le v_3(Y)$ leave finitely many $(n, J)$. $\square$

---

## 3. Complete Repaired Proof Chain (`L0 → Theorems 1 & 2`)

Set $\lambda = \log_2 3$, $\alpha = 1/\lambda$, $q = 1 - \alpha$, $B(j) = \lfloor j \lambda \rfloor$, $h_s = k_s - \alpha s$, $K^*(L) = \lceil \alpha L \rceil$, and $E_K(L) := \{w \in E_1(L) : |w| = K\}$. For fixed $M_0 \ge 8$, set $\varepsilon := 2^{-M_0 - 3}$ and $\gamma := 2(1 - \cos \pi\varepsilon)/(M_0 - 1) > 0$.

### Step 1 — Combinatorial & Phase Identities (`L0`, `L1`, `L2`, `y_0 < 3^K`)
1. **`L0` (Per-position admissibility):** $w \in E_K(L) \iff i_0 = 0$, $i_j \le B(j)$ for $1 \le j \le K - 1$, and $3^K > 2^L$.
2. **`L1` (Exact odd-free product windows):** Fix odd-indexed positions $(i_1, i_3, \dots)$ as free and even-indexed positions $(i_0, i_2, \dots)$ as the skeleton (when $K$ is even, set $i_K=L$ for the final free window). Conditioned on the skeleton, each free $i_{2m+1}$ is independent and uniform on
   $$W_m \;=\; \big[i_{2m} + 1,\; \min(i_{2m+2} - 1,\, B(2m + 1))\big].$$
   Truncation removes at most one element; hence **$G_m := i_{2m+2} - i_{2m} \ge 4 \implies |W_m| \ge 2$ automatically** (eliminating any need for a bulk boundary-touch bound).
3. **Exact Phase Identity:** For every integer $\xi$ and $w \in E_K(L)$,
   $$\frac{\xi y_0(w)}{3^K} \;\equiv\; \sum_{j=0}^{K-1} \frac{\xi \cdot 2^{-(L - i_j)}}{3^{j+1}} \pmod 1.$$
   Setting $A_m := (n_m, J_m) = (L - (i_{2m} + 1) + \text{shift},\; 2m + 2)$ with $\theta(n, J) := c \cdot 2^{-n}/3^J \bmod 1$ ($c = 2t + 1$, shift `1` for $\xi = \xi_0 + t$; $c = t$, shift `0` for $\xi = t$; $c = a + 2^j t$, shift $j$ for Theorem 2), we get $|\Phi_K(\xi)| \le |E_K| \cdot U_K(\xi)$ where $U_K(\xi) := \mathbb{E}_{\mathrm{unif}}[\prod_m |G_m|/|W_m|]$.
4. **`L2` (Uniform cancellation gain):** Along $W_m$ the phases double ($x, 2x, \dots$). If $A_m$ is white ($\|\theta(A_m)\| \ge \varepsilon$) and $4 \le G_m \le M_0$, then $|W_m| \in [2, M_0 - 1]$ and $|G_m|/|W_m| \le 1 - \gamma$.
5. **Exact `1 ≤ y_0(w) ≤ 3^K - 1` Identity (Wave 54 Upgrade):** For every $x_0 \in [1, 2^L - 1]$, $y_0^+(x_0) + y_0^-(2^L - x_0) = 3^K$ and $T_-^L(\mathbb{Z}_{\ge 1}) \subseteq \mathbb{Z}_{\ge 1}$ force $1 \le y_0^+(x_0) \le 3^K - 1$ unconditionally (zero $y_0 \ge 3^K$ exceptions!).

### Step 2 — Black Triangles, Two-Row Transition (`D1`), & Filtration Domination (`D2`, `F`)
6. **Stay Bound (from `S'`):** Let $(n, J)$ be black with signed residue $r$ ($|r| < \varepsilon 3^J$) and $n > v_2(c)$, $J > v_3(c)$. The maximal row $D$ with $c \cdot 2^{-n} \equiv r \pmod{3^D}$ is finite (since $2^n \nmid c$), and `S'` at $(n, D)$ gives $\varepsilon 3^{-(D - J)} > 3^{-\delta(n + D)}$, hence $D - J < 2\delta L$ for $\delta \le 0.1$ and large $L$.
7. **Lemma `D1` (Two-Row Transition & Triangle Invariance):** Writing $c \cdot 2^{-n_m} \equiv r + \kappa 3^J \pmod{3^{J+2}}$ ($\kappa \in \mathbb{Z}/9\mathbb{Z}$) and $n_{m+1} = n_m - G_m$, multiplying by $2^{G_m}$ gives $\theta(A_{m+1}) = 2^{G_m}(\rho + \kappa)/9 \bmod 1$ exactly:
   - If $\kappa = 0$ and $A_{m+1}$ stays black with residue $2^{G_m} r$, the wall row $D$ is unchanged (since $2^{G_m}$ is a unit mod `3`), so a stay in one triangle lasts at most $\ell := \delta L + 1$ skeleton steps.
   - Define an *exit* at $m$ as ($A_m$ black and $A_{m+1}$ not black in the same triangle), and an *unclean exit* as an exit with $A_{m+1}$ black.
   - If $\kappa \neq 0$, the step always exits, and $G_m \le M_0 \implies \|\theta(A_{m+1})\| \ge 1/9 - 2^{M_0}\varepsilon/9 \ge \varepsilon$ (clean!), so unclean $\implies G_m \ge M_0 + 1$.
   - If $\kappa = 0$, putting $a := \max(2, \lceil \log_2(9\varepsilon/|\rho|) \rceil)$, exit $\iff G_m \ge a$, and for $a \le G_m \le a + M_0 + 1$ we have $2^{G_m}|\rho|/9 \in [\varepsilon, 1 - \varepsilon]$ (clean!), so unclean $\implies G_m \ge a + M_0 + 2$.
8. **Lemma `D2` (Exact Tail Ratio & Stopping-Time Domination):** Under i.i.d. critical gaps $P(G = g) = (g - 1)\alpha^2 q^{g-2}$, $P(G \ge a) = q^{a-2}((a-1)\alpha + q)$ gives $P(G \ge a + b)/P(G \ge a) \le (1 + b\alpha) q^b$ for all $a \ge 2, b \ge 1$. Setting $\varepsilon_J := (1 + M_0\alpha) q^{M_0 - 1}$ (`< 1/4` for $M_0 \ge 8$), both cases give $P(\text{unclean at } m \mid \mathcal{F}_m) \le \varepsilon_J P(\text{exit at } m \mid \mathcal{F}_m)$ on $\{A_m \text{ black}\}$. Summing over $m$ for exit stopping times $\tau_1 < \tau_2 < \dots$ and $I_r = \mathbf{1}\{\text{unclean at } \tau_r\}$ gives $P(I_r = 1 \text{ for all } r \in \mathcal{R}) \le \varepsilon_J^{|\mathcal{R}|}$ by direct induction (no coupling needed).
9. **Lemma `F` (Free-Walk Good Count):** Intersecting with $i_{2m} \le B(2m)$ (so $n_m > v_2(c)$ in the bulk window $2m \in [K/4, K/2]$ of length $N = K/8$), partitioning the $N$ steps into white steps and black stays of length $\le \ell$ forces $N_{\mathrm{white}} + N_{\mathrm{unclean}} \ge R := (N + 1)/(\ell + 1) - 1 \approx 0.08/\delta$ deterministically. On $\{N_{\mathrm{white}} < R/2\}$, domination gives probability $\le (2\sqrt{\varepsilon_J})^{R/2}/(1 - 2\sqrt{\varepsilon_J})$. On $\{N_{\mathrm{white}} \ge R/2\}$, $\mathbf{1}\{4 \le G_m \le M_0\}$ at white stopping times are i.i.d. with $p_0' \ge 1/4$ ($M_0 \ge 8$), so Chebyshev gives $P(\#\text{good} < R/16, N_{\mathrm{white}} \ge R/2) \le 24/R$.

### Step 3 — Elementary Walk Bounds (`W1`, `W2`, `W3`, Cycle Lemma, Lemma `C`, `K`-Tail)
10. **`W1` & `W3` (Zero-Stirling Local Binomial Bounds):** Comparing consecutive ratios $p_{k+1}/p_k$ around the mode $m$ yields $\max_k P(\mathrm{Bin}(n, \alpha) = k) \le C_1/\sqrt{n}$ and $P(\mathrm{Bin}(L, \alpha) = K) \ge c_3(C_0)/\sqrt{L}$ for $0 < K - \alpha L \le C_0 + 1$.
11. **`W2` (4-Line Inductive Positivity Bound):** For $a \ge 0$ and the mean-zero walk $h_r$ (or its reversal), optional stopping at $\tau = \inf\{r : a + S_r \le 0\}$ gives $P(\tau > n, a + S_n \ge h) \le (a + 1)/h$; splitting at $\lfloor n/2 \rfloor$ with `W1` gives $p_n(a) \le (a + 1)/h + p_{\lfloor n/2 \rfloor}(a)(h + 1) C_1\sqrt{2}/\sqrt{n}$. Choosing $h + 1 = \sqrt{n}/(4\sqrt{2} C_1)$ yields $p_n(a) \le D(a + 1)/\sqrt{n}$ by induction ($D \ge 20 C_1$).
12. **Real-Valued Cycle Lemma & Lemma `C`:** Rotating any weight-$K$ word ($K - \alpha L > 0$) to the last minimizer of $h_s$ on $[0, L-1]$ yields an admissible word, so $L |E_K| \ge \binom{L}{K}$ and $P_\alpha(E_K) \ge c_3 L^{-3/2}$. Prefix positivity (`W2`, $a = 0$) gives $\sum_x f(x) \le C/\sqrt{K}$; suffix half-split at $s_2 = \lfloor 3L/4 \rfloor$ (`W1` + reversed `W2`) gives $g(y) \le C/L$. Hence for any bulk event $A$, $P_{\mathrm{unif}}(A) \le C_C(C_0) \sup_x Q_x(A)$, proving **$U_K(\xi) \to 0$** uniformly in $K \in [K^*, K^* + C_0]$.
13. **Geometric `K`-Tail:** Splitting $[0, L]$ into thirds (`W2` + `W1` + reversed `W2` from height $d + 1$, $d = K - K^*$) gives $P_\alpha(E_K) \le C(d + 1)/L^{3/2}$, hence $N_K / N_{K^*} \le C'(d + 1)(q/\alpha)^d$ ($q/\alpha \approx 0.585$).

### Step 4 — Smoothing & Completion of Theorems 1 & 2
14. **Theorem 1:** Since $1 \le y_0(w) \le 3^K - 1$, $u = y_0/3^K \in (0, 1)$ and $(-1)^{y_0} = e(\xi_0 y_0 / M) e(-u/2)$ (`R1`, $M = 3^K, \xi_0 = (M-1)/2$). Approximating $e(-u/2)$ on $[\eta, 1 - \eta]$ by a trigonometric polynomial $P$ ($\|P - \tilde{h}\|_\infty \le \eta$) and majorizing the edges $[0, \eta) \cup (1 - \eta, 1)$ by a tent polynomial yields
    $$\left|\sum_{E_K} (-1)^{y_0}\right| \;\le\; |E_K|\left(8\eta + \sum_{|t| \le T} |a_t|\,U_K(\xi_0 + t) + \sum_{0 < |t| \le T'} |b_t|\,U_K(t)\right).$$
    Each finitely many $c = 2t + 1$ (`R2`) and $c = t \neq 0$ has $U_K \to 0$; summing over $K \in [K^*, K^* + C_0(\eta)]$ with the geometric $K$-tail yields $S(L) = o(|E_1(L)|)$.
15. **Theorem 2:** $(b_L, \dots, b_{L+j-1})$ bijects with $y_0 \bmod 2^j$. Letting $\xi_j = 2^{-j} \bmod M$ ($2^j \xi_j = 1 + s M$, $s$ odd), $e(a s y_0 / 2^j) = e(a \xi_j y_0 / M) e(-a u / 2^j)$ reduces every nonzero residue $a \bmod 2^j$ to finitely many nonzero $c = a + 2^j t$ with shift $j > v_2(c)$, proving $(2^{-j} + o_j(1))|E_1(L)|$. $\square$

---

## 4. Stage-3 Lean 4 Blueprint (Preserved for Future Selective Formalization)

Zero custom axioms (`RidoutTwoThreeHyp` passed as an explicit `Prop` hypothesis), zero measure theory (finite weighted sums over bit strings), estimated `3,000–4,500` lines across 4 clean modules:
- `CSR/Core.lean` (`L0`, `y_0`, phase identity, `R1`, `1 ≤ y_0 ≤ 3^K - 1`, `L1`/`L2` with `R5` gain),
- `CSR/Triangles.lean` (`D1`, triangle invariance, clean-exit lemma, stay bound from `RidoutTwoThreeHyp`, deterministic count — **highest-risk core, `~500–700` lines**),
- `CSR/Walk.lean` (`W1, W2, W3`, real-valued cycle lemma, Lemma `C`, geometric `K`-tail, tail ratio & domination),
- `CSR/Main.lean` (smoothing, `csr_first_continuation_bit_equidist`, `csr_fixed_j_block_equidist`).

---

## 5. Free Stage-2 Corollaries (`Theorem 3`, `Joint Theorem 3'`, `Theorem A`, & `S″` — Wave 55)

1. **Theorem 3 (Archimedean Weyl Equidistribution of `E_1(L)` in `[0, 1]`, `[P]` modulo `RidoutTwoThreeHyp`):**
   From $2^L y_0 = 3^K x_0 + Q$, we have the exact real identity $x_0/2^L = y_0/3^K - Q/(2^L 3^K)$ with $0 < Q/(2^L 3^K) < K/(3 \cdot 2^L)$ (`0 / 37,897` violations across `L = 12..20`), hence for every fixed $t \neq 0$,
   $$\sum_{E_K} e\!\left(\frac{t x_0}{2^L}\right) \;=\; \Phi_K(t) + O\!\left(|t| L 2^{-L} |E_K|\right),$$
   which uses the exact `c = +t`, `shift = 0` case already established in Step 14 (`U_K(t) → 0`). Summing over $K$ with the geometric $K$-tail and applying Weyl's criterion gives, for every fixed $[a, b] \subset [0, 1]$,
   $$\#\!\left\{x \in E_1(L) : \frac{x}{2^L} \in [a, b]\right\} \;=\; \big((b - a) + o(1)\big)\,|E_1(L)| \qquad (L \to \infty).$$
   *(Verified in [`scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py`](../../scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py): $D^*(E_1(L))$ drops `0.01751 → 0.00222` over `L = 12..20`, and $\Phi_L(\eta) = 0$ identically for odd $\eta$ whenever $\lceil L \alpha \rceil = \lceil (L - 1)\alpha \rceil$.)*
2. **Joint Theorem `3'` (`[P]` modulo `RidoutTwoThreeHyp`):**
   $(x_0 / 2^L,\; b_L, \dots, b_{L+j-1})$ is jointly equidistributed on $[0, 1] \times \{0, 1\}^j$ (whereas $(x_0 / 2^L, y_0 / 3^K)$ is locked to the diagonal within $K/(3 \cdot 2^L)$).
3. **Exact `η`-Averaged Markov Law (`Theorem A`, elementary, Ridout-free `[P][C]`):**
   For any fixed skeleton, $\eta$ uniform on $\mathbb{Z}/3^{J^*}\mathbb{Z}$, and $\varepsilon < 1/18$, the `D1` digit $\kappa_m \in \mathbb{Z}/9\mathbb{Z}$ is uniform and independent of $\eta \bmod 3^{J_m}$ and all gaps whenever $J_m + 2 \le J^*$, forcing $P(A_{m+1}\text{ black} \mid \text{past}) \le 1/9$ in every state (`0 / 1,328,580` violations).
4. **Uniform Ridout `S″` (`[P]` sketch from Schlickewei, pending Stage-2 referee):**
   Keeping $|c|$ inside the six-form product yields an $N_0(\delta)$ independent of $c$: for $r \cdot 2^n - q \cdot 3^D = c$ ($c, r, q \neq 0$, $n + D \ge N_0(\delta)$), $|c|\cdot|r| \ge \frac{1}{4} 3^D (2^n 3^D)^{-\delta}$. Still ineffective.

---

## 6. Stage-2 Refereed Quantitative & Metric Upgrades (`Theorems 4, 5, 5'` — Wave 58)

1. **Theorem 4 (`Q1`, Effective Rate Off a Sparse Set of Dyadic Scales, `[P]` modulo Evertse–Ferretti 2013):**
   Rounding the varying exponents of $x = (X, X - c)$ to a $\delta/8$-grid (at most $16/\delta$ systems) turns Evertse–Ferretti (2013, any $A > 4$) into **Proposition `S‴`**: for every $c \neq 0$ and $0 < \delta \le 1$, the number of $\delta$-exceptional triangles $X = r \cdot 2^n$ with $\max(n, D \log_2 3) \ge (8/\delta)(4 + \log_2 |c|)$ is at most $C_A \delta^{-A}$ (independent of $c$), and each exceptional $X$ affects at most `3` dyadic scales ($L \in [0.745, 2]\log_2 |X|$). Using a shared smooth cutoff $\chi$ ($T(\eta) = \eta^{-1 - \varepsilon}$) with block-frozen parameters and the Chernoff upgrade below yields a set $\mathcal{B} \subset \mathbb{N}$ of logarithmic density zero with $|\mathcal{B} \cap [1, k]| \le C k^\theta$ such that for every $L \in [2^{k-1}, 2^k)$ with $k \notin \mathcal{B}$,
   $$\frac{|S(L)|}{|E_1(L)|} \;\le\; C\,(\log L)^{-\beta} \qquad \text{for every fixed } \beta < \theta \;\;(\beta < 1/2 \text{ at } \theta = 1/2;\; \beta < 1 \text{ at density-zero } \theta = 1)$$
   (and identically for Theorems 2, `2'`, 3, and `3'`; independent of the Subspace exponent $A$). Both $C$ and $|\mathcal{B} \cap [1, k]|$ are effective; the location of $\mathcal{B}$ is ineffective.
2. **Theorem 5 (`Q2`, Ridout-Free Metric Exponential Rate, `[P][C]`):**
   For $3^K > 2^L$, $J^* \ge 2$, and $N := \min(\lfloor (K-1)/2 \rfloor, \lfloor J^*/2 \rfloor)$, averaging $g_m(\xi) \le 1 - 2(1 - |\cos \pi\theta_m|)/|W_m|$ on complete windows with $G_m\ge4$ over the nine equispaced lifts $\kappa' \in \mathbb{Z}/9\mathbb{Z}$ ($\kappa_9=1/(9\sin(\pi/18))\approx0.63986$) and applying the cycle lemma yields (with zero `D1`, `M_0`, or `ε` machinery):
   $$3^{-J^*} \sum_{0\le\eta<3^{J^*}} U_K(\eta) \;\le\; \frac{L}{P(\mathrm{Bin}(L, \alpha) = K)}\,(1 - c_0)^N, \qquad c_0 = 2(1 - \kappa_9)\alpha q^2 \approx 0.0619.$$
   Markov bounds the **fraction** with $U_K(\eta)>e^{-0.03N}$ by
   $$\min\!\left(1,\frac{L[e^{0.03}(1-c_0)]^N}{P(\mathrm{Bin}(L,\alpha)=K)}\right).$$
   Since $c_0>0.06$, this is $O_A(L^{3/2}e^{-0.03N})$ for $0<K-\alpha L\le A\sqrt L$ by the local binomial bound. The qualification is essential: $K=L$ has $U_K\equiv1$. The [all-slice correction](../contrib/evanoman/wave1/csr-metric.md) gives matching exponential order in $L-K$ for $J^*\ge K/2+2$, without a central-slice restriction. The [Wave 58 experiment](../../scripts/gauntlet_wave58_coprime_lll_q2.py) sampled $K=K^*$, not all $K$.
3. **Theorem `5'` (3-Line Parseval Dominance for Generic `ξ`, `[P][C]`):**
   Because $1 \le y_0(w) \le 3^K - 1$ and $y_0(w) = y_0(w') \implies 3^K |x_0 - x_0'| = |Q - Q'| < K \cdot 3^{K-1}$, each fiber has at most $K/3 + 1$ words, giving
   $$3^{-K} \sum_{\xi \bmod 3^K} |\Phi_K(\xi)|^2 \;\le\; \left(\frac{K}{3} + 1\right)|E_K| \quad\implies\quad \mathbb{E}_\xi\!\left[\frac{|\Phi_K(\xi)|}{|E_K|}\right] \;\le\; \sqrt{\frac{K/3 + 1}{|E_K|}} \;\approx\; 2^{-0.47 L}.$$
   *(Both Theorems 5 and `5'` are metric only and silent on the maximally structured target frequencies $\xi_0 + t$.)*

---

## 7. Stage-2 Certified Post-Horizon Terras Stopping-Time Law (`Theorems 2', 6a, 6b, 6c` — Waves 59–60)

1. **Per-Slice Theorem `2'` & `Q1` Bookkeeping Closure (`[P][C]`):**
   - For fixed $j \ge 1$ and $C_0$, Step 15 holds uniformly across every slice $K \in [K^*, K^* + C_0]$: $\#\{x \in E_K(L) : (b_L, \dots, b_{L+j-1}) = r\} = (2^{-j} + o_{j, C_0}(1)) |E_K(L)|$.
   - In Lemma `C`, $C_0$ enters solely through reversed `W2` from end height $h_L \le C_0 + 1$, giving $C_C(C_0) \le C(C_0 + 2)$ for $L \ge 5(C_0 + 2)^2$ (verified exact $\min P(K)/P(K^*) = 0.666$, exact $C_C \le 1.8154$ in the Gaussian bulk). Replacing Chebyshev $24/R$ in Lemma `F` by binomial Chernoff $\exp(-R/64)$ yields $U_K \le 3 C(C_0 + 2) e^{-c/\delta}$, closing Theorem 4 at $\beta < 1/2$ ($\theta = 1/2$) and $\beta < 1$ (density-zero $\theta = 1$).
2. **Theorem 6a (Fixed-`j` Post-Horizon Terras Law, `[P]` modulo `RidoutTwoThreeHyp`):**
   Because $\sigma_{\mathrm{coeff}}(x) > L + j$ depends solely on $(K, r)$ where $r = (b_L, \dots, b_{L+j-1})$ and $N_{\mathrm{adm}}(L + j) = \sum_K |E_K(L)| A_j(K, L) \ge N_{\mathrm{adm}}(L)$, summing Theorem `2'` with the geometric $K$-tail yields, for every fixed $j \ge 1$,
   $$\#\!\left\{x < 2^L : \sigma_{\mathrm{coeff}}(x) > L + j\right\} \;=\; \big(1 + o_j(1)\big)\,2^L \frac{N_{\mathrm{adm}}(L + j)}{2^{L + j}} \qquad (L \to \infty).$$
3. **Theorem 6b (True Stopping Time `σ(x)` & Frozen `Collatz.iter` Sandwich, `[P]` modulo `RidoutTwoThreeHyp` + Rhin):**
   Always $\sigma(x) \ge \sigma_{\mathrm{coeff}}(x)$. If $\sigma_{\mathrm{coeff}}(x) = s \le L + j$ yet $\sigma(x) > s$, admissibility through $s - 1$ gives $Q_s \le k_s \cdot 3^{k_s - 1}$ while Rhin's effective two-log bound ($2^s - 3^{k_s} \ge c_R 3^{k_s} s^{-13.3}$) forces $x \le C_R (L + j)^{14.3}$ ($= o(|E_1(L)|)$). Hence Theorem 6a holds verbatim for the true Terras stopping time $\sigma(x) = \inf\{s \ge 1 : T^s(x) < x\}$ (verified with `0` exceptions on all $4{,}194{,}302$ integers $2 \le x < 2^{22}$ up to $j = 12$). On frozen `Collatz.iter` (`σ_raw(x) = σ(x) + k_σ(x)`), the unconditional sandwich $\{ \sigma_{T,\mathrm{coeff}} > S_{\mathrm{raw}}(M) \} \subseteq \{ \sigma_{\mathrm{raw}} > M \} \subseteq \{ \sigma_T > S_{\mathrm{raw}}(M) \}$ (`S_raw(M) = max{s : s + K*(s) - 1 ≤ M}`, verified with `0` discrepancies on all $2 \le x < 2^{20}$) transfers Theorem 6b verbatim to raw `Collatz.iter` stopping times!
4. **Theorem 6c (Effective Diverging Post-Horizon Law, `[P]` modulo `S‴` [Evertse–Ferretti] + Rhin):**
   Let $\kappa := 1 - H_2(\alpha) = 0.0500445$. Two-sidedly, $N_{\mathrm{adm}}(L + j)/(2^j N_{\mathrm{adm}}(L)) \asymp 2^{-\kappa j}(L/(L+j))^{3/2}$ (verified across `14,336` DP pairs up to `L = 2048`: bounds `[0.9247, 1.0547]`). Using one shared smooth cutoff $\chi(u)$ with Parseval $\sum_{a \neq 0} |\widehat{\mathbf{1}_R}(a)| \le 2^{j/2}$ under `S‴`:
   - For any $c_0 < \frac{1}{2(1 + \kappa)} = 0.4761703\dots$ (strict safe cap `0.47617`, at $|\mathcal{B} \cap [1, k]| \le C\sqrt{k}$) or $c_0 < \frac{1}{1 + \kappa} = 0.9523406\dots$ (at density-zero $\mathcal{B}$), setting $j(L) := \lfloor c_0 \log_2 \log_2 L \rfloor$ yields the **true effective asymptotic** off $\mathcal{B}$:
     $$\#\{1 \le x < 2^L : \sigma(x) > L + j(L)\} \;=\; (1 + o(1))\,2^{-j(L)} N_{\mathrm{adm}}(L + j(L)) \;=\; O\!\left(|E_1(L)| (\log L)^{-\kappa c_0}\right)$$
     ($\kappa c_0 < 0.02383$ at $\theta = 1/2$; $\kappa c_0 < 0.04766$ at $\theta = 1$). Under plain `RidoutTwoThreeHyp` alone, diagonalization yields an ineffective $j(L) \to \infty$ with $\#\{\sigma > L + j(L)\} = o(|E_1(L)|)$. *(Wave 63 `[P]` upgrade: the two-sided asymptotic $N_{\mathrm{adm}}(L + j)/(2^j N_{\mathrm{adm}}(L)) \asymp 2^{-\kappa j}(L/(L+j))^{3/2}$ is now proved unconditionally for all $j \ge 1$ via the cycle-lemma lower bound, the all-$d$ $K$-tail upper bound, and $N_K = P_\alpha(E_K) 2^{H(\alpha)L}(q/\alpha)^{K - \alpha L}$.)*

---

## 8. Stage-2 Certified Conditional All-Scale Upgrade (`Master Theorem 7`, `Lemma C′`, `Lemma T`, & `Repulsion` — Waves 62–63)

1. **Lemma `T` (Triangle = Wedge, `[P]`):** Set meander height $f_m := n_m + \lambda J_m - L \ge 0$. A skeleton walk is black in triangle $X = r_0 2^{n_0} \equiv c \pmod{3^{D_X}}$ iff $b_X < f_m \le n_0 + \lambda J - L$ and $J \le D_X$, where $b_X := \log_2 |X| + M_0 + 3 - L$. Total black-in-$X$ steps (even with walk re-entry) are $\le d(X)/2 + 1$.
2. **Repulsion Lemma (`[P]`):** Distinct triangles $X \neq X'$ with $|X|, |X'| < \varepsilon 2^L$ satisfy $\min(n_0, n_0') + \lambda \min(D, D') < L - M_0 - 2$, separating their all-walk-dead row intervals by $\ge \alpha(M_0 + 2) \approx 6.31$ rows.
3. **Lemma `C′` (Moderate-Deviation Walk Domination, `[P]`):** For $C_0 \le L/10$, consecutive binomial ratios give $P(\mathrm{Bin}(L, \alpha) = K^* + d) \ge (c_3/\sqrt{L}) \exp(-d^2(1 + O(d/L))/(2\alpha q L))$, hence $C_C(C_0) \le C\sqrt{L} \exp(C_0^2(1 + o(1))/(2\alpha q L))$.
4. **Master Theorem 7 (Stage-2 Certified, `[P]` modulo `H(ψ)` + Rhin):**
   Fix $M_0 = 8$, $\varepsilon' = 1/20$, $\omega = \lceil \log_2 L \rceil$, $\eta = 2^{-2j - \omega}$, and $C_0 = \lceil 0.07 j \rceil + 4\omega$. Assume **Hypothesis `H(ψ)`**: every solution $r \cdot 2^n - q \cdot 3^D = c$ with $r, q, c \neq 0$, $n \le 2L$, $D \le 2\alpha L$, and $|c| \le 2^{3.1 j + 1.05\omega + 1}$ satisfies $3^D \le |r| \cdot |c| \cdot 3^{\psi(L)}$ (equivalently, partial quotients of $2^n/3^D$ are $\le 3^{\psi + O(1)}$; note $\psi(L) \ge \log_3 L - O(1)$ is forced by convergents of $\log_2 3$). Then for all $L \ge L_1$ (effective in `H`'s constants, with **$\mathcal{B} = \emptyset$**) and every $j \ge 1$ satisfying
   $$j\big(1.956 j + \psi(L) + 8\omega\big) \;\le\; 4.5 \times 10^{-9}\,L,$$
   we have
   $$\#\!\left\{1 \le x < 2^L : \sigma(x) > L + j\right\} \;=\; \big(1 + O(2^{-0.9 j - \omega} + L^{-1})\big)\,2^{-j} N_{\mathrm{adm}}(L + j).$$
   - **Corollary `7-ABC` (`[P]` mod standard `ABC`):** Standard `ABC` gives $\psi(L) = \varepsilon L + O_\varepsilon(1)$ (`δ ≍ ε`), recovering all-scale $j(L) \to \infty$ (`𝓑 = ∅`); Baker's explicit `abc` gives $j(L) \asymp \log\log L / \log\log\log L$ with `𝓑 = ∅`.
   - **Corollary `7-RST` (`[P]` mod Robert–Stewart–Tenenbaum `ABC` `[R-conj]`):** $\psi(L) = C\sqrt{L/\log L}$ yields **$j(L) = c_* \sqrt{L}$ on ALL scales `𝓑 = ∅`** (with stretched-exponential survival $\le C|E_1(L)| 2^{-\kappa c_* \sqrt{L}}$) and first-bit rate **$|S(L)|/|E_1(L)| \le e^{-c\sqrt{L}}$** (at $C_0 = \lfloor 0.4\sqrt{L} \rfloor$).
5. **Accounting Barrier `B1`–`B2′` & Stage-1 `Theorem 8` (`H_sum` Bridge):**
   - By Minkowski/van der Corput (`B1`), $|c| \le X$ forces depth $d \approx \log_3(\varepsilon X)$ at any prescribed cell, capping *sup-over-walks single-triangle accounting* at $j = \Theta(\sqrt{L})$ (`B2/B2′`). Fixed-$k$ simultaneous bounds `H^{(k)}` buy only a $\sqrt{k}$ constant factor (`j ≍ √(k L)`).
   - Under `H_sum` ($\sum d(X_i) \le C\log_3 |c| + m\psi$), **Theorem 8 (Stage-1)** gives $j(L) = \varepsilon_0 L / (\psi/2 + 2)$ (reaching $j \asymp L/\log L$ for $\psi \approx 2\log_3 L$). Wave 64 (`Test 57`, `Erratum E7-4`) proved that **occupation-measure `CSR` from pairwise/`c`-free inputs alone is capped at `O(√(L log L))`** via an explicit real-arithmetic stacked-column barrier and exact 2D DP (`9/9` Gate-0 failures).
6. **Theorem 9 (`CSR ⟸ Deep-Chain Budget W`, Stage-2 Certified — Wave 66, `[P]` modulo `W` + Rhin):**
   Fix $M_0 = 8$, $\omega = \lceil \log_2 L \rceil$, $C_0 = \lceil 0.07 j \rceil + 4\omega$, and $F := j + 3 + \lceil 0.75\sqrt{(j + 8\omega) L}\rceil$. Define a *chain* as the set of triangles black along one bulk skeleton segment $2m \in [K/4, K/2]$ with $i_{2m} \le B(2m)$ and $j + 2\lambda - 1 \le f_m \le F$. Assume **`W(c, L; t_0)`**: every chain satisfies $\sum_{d(X) \ge t_0} (d(X)/2 + 1) \le N/2$, for all $0 < |c| \le 2^{3.1 j + 1.05\omega + 1}$ and all $K \in [K^*, K^* + C_0]$. If $j(2 t_0 + 8\omega + 4) \le 4.5 \times 10^{-9} L$, then the Theorem 7 asymptotic holds with $\mathcal{B} = \emptyset$.
   *Proof highlights:* $N_w + N_u \ge N/(t_0 + 4) - 1$ by Lemma `T` + exit count; upward strip exit uses the exact sub-Gaussian MGF $\mathbb{E}[e^{t(2\lambda - G)}] \le e^{\sigma^2 t^2/2}$ ($\sigma^2 = 2q/\alpha^2 = 1.85429$, all $t \ge 0$), giving $P_{\mathrm{unif}}(\max_{\mathrm{bulk}} f_m > F) \le (L^{3/2}/c_3)\exp(C_0^2(1+o(1))/(2\alpha q L) - \alpha(F - j - 2\lambda)^2/(q L))$ (`1.387` bits/$j$ vs `1.062` bits/$j$ needed); certified range reaches $j \le 5.6 \times 10^{-10} L/(\omega + 3/4)$ (`t_0 = 2 \times 10^{-9} L/j` admissible for $j \le 6.25 \times 10^{-11} L/(\omega + 1/2)$, i.e. $j \asymp L/\log L$, while linear $j = \varepsilon_0 L$ is not certified). Global Vandermonde, Siegel/Roth–Dyson, and fixed-rank Subspace attacks on `W` all fail (`Test 60`), confirming `W` is strictly unbounded-rank (`F5b`).
