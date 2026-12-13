# Permanent-Theory Benchmark Spec — `CSR` (Critical-Slope Renewal + Ridout: `S(L) = o(|E_1|)` & Fixed-`j` Continuation Equidistribution Past `p = 1`)

> **Stage:** **`STAGE-2 CERTIFIED` (Wave 54 Adversarial Referee Pass Complete — see complete repaired proof in [`research/theorems/csr-continuation-equidistribution.md`](../theorems/csr-continuation-equidistribution.md)).** All 6 Stage-1 leaks (`R1–R6`) repaired, elementary zero-Stirling walk proofs verified, `1 ≤ y_0^+(x_0) ≤ 3^K - 1` proved identically, and 4-file zero-custom-axiom Lean blueprint preserved (`0` lines of Lean written yet to protect weekly formalization budgets for global `Collatz.Conjecture` engines).
> **Executable Gate-0 Gauntlet:** [`scripts/gauntlet_wave53_csr.py`](../../scripts/gauntlet_wave53_csr.py) & [`research/experiments/wave53-csr-gauntlet.md`](../experiments/wave53-csr-gauntlet.md) (`7.82s`, pure stdlib Python, `5/5` criteria pass, `0 / 1,660,215` white-wall violations).
> **Scope & Epistemic Honesty:** `CSR` is a **Permanent-Theory wall-crossing theorem** (the first construction in 53 waves clearing both Test 38's `T_g` depth wall [`A4`] and Rényi-2 criticality [`A5`] simultaneously). It is **NOT** a global Collatz closure engine: it is sign-blind (`S_{3n-1}(L) = -S_{3n+1}(L)`), ineffective via Ridout, and fails axioms `A1, A3, A7, A8`.

---

## 1. Main Theorems Targeted (Unconditional Modulo Classical Ridout)

Let $T$ be the Terras map on $\mathbb{N}$, $E_1(L) := \{x \in [0, 2^L) : \sigma_{\mathrm{coeff}}(x) > L\}$ the set of coefficient-admissible $L$-bit starts ($|E_1(L)| = N_{\mathrm{adm}}(L) = 2^{(1 - \delta_0) L + o(L)}$), and $(b_L(x), b_{L+1}(x), \dots)$ the deterministic continuation parity bits past Terras's $p = 1$ horizon.

- **Theorem 1 (First Continuation-Bit Equidistribution Past `p = 1`):**
  $$S(L) \;:=\; \sum_{x \in E_1(L)} (-1)^{T^L(x)} \;=\; o\!\left(|E_1(L)|\right) \qquad (L \to \infty).$$
- **Theorem 2 (Fixed-`j` Continuation-Block Equidistribution Past `p = 1`):**
  For every fixed $j \ge 1$ and every $r \in \{0, 1\}^j$,
  $$\#\!\left\{x \in E_1(L) : \big(b_L(x), \dots, b_{L+j-1}(x)\big) = r\right\} \;=\; \big(2^{-j} + o_j(1)\big)\,|E_1(L)| \qquad (L \to \infty).$$

---

## 2. Stage-1 Proof Architecture (`L0 → Theorems 1 & 2`)

Notation: $\lambda = \log_2 3$, $\alpha = 1/\lambda$, $q = 1 - \alpha$, $B(j) = \lfloor j \lambda \rfloor$, height $d_j = j\lambda - i_j$. For frequency $\xi$, site $(n, J) = (L - i + \text{shift}, j + 1)$ carries phase $\theta(n, J) = c \cdot 2^{-n} / 3^J \bmod 1$ ($c = 2t - 1$, shift `1` for $\xi = \xi_0 + t$; $c = t$, shift `0` for $\xi = t$), independent of $K$ and $L$. A site is black iff $\|\theta\| < \varepsilon$.

1. **`L0` (Exact Per-Position Admissibility Bound `[P][C]`):** $w \in E_K$ iff $i_0 = 0$, $i_j \le B(j)$ for $1 \le j \le K - 1$, and $3^K > 2^L$ (`0` mismatches at `L = 10, 14, 18`).
2. **`L1` (Exact Product Conditioning `[P][C]`):** Conditioned on the even-indexed positions $(i_0, i_2, \dots)$, the odd-indexed positions are independent and uniform on exact intervals
   $$W_m \;=\; \big[i_{2m} + 1,\; \min(i_{2m+2} - 1,\, B(2m + 1))\big].$$
   Truncation removes at most one element and collapses $|W_m|$ to `1` only at a boundary touch $i_{2m} = B(2m)$.
3. **Exact Phase Factorization (`[P][C]`):** $\xi y_0(w)/3^K \equiv \sum_{j=0}^{K-1} \xi \cdot 2^{-(L - i_j)} / 3^{j+1} \pmod 1$ (`0/2,652` failures at `L = 18`, DP `Φ_K` error `1.92e-16`), factoring $\Phi_K(\xi) = \sum_{\text{even}} \prod_m G_m$ with majorant $U_K(\xi) = \mathbb{E}_{\mathrm{unif}}[\prod_m |G_m|/|W_m|]$.
4. **`L2` (Skeleton Cancellation Criterion `[P]`):** Along $W_m$ phases double ($x, 2x, 4x, \dots$); if $|W_m| \ge 2$ and $A_m := (i_{2m}+1, \text{row } 2m+2)$ is white, then $|G_m| \le |W_m| - 2(1 - \cos \pi\varepsilon)$.
5. **Lemma `S` (Ridout / 2D `p`-Adic Subspace `[R]`):** For fixed $c \neq 0$ and $\delta > 0$, there exists an ineffective $J_0(\delta, c)$ such that for $n + J \ge J_0$, $n > v_2(c)$, $J > v_3(c)$, $\|c \cdot 2^{-n}/3^J\| \ge 3^{-\delta(n+J)}$. Hence any bulk black stay has vertical length $D - J \le 4\delta L$.
6. **Lemma `D1` (Two-Row Transition Along the Path `[P][C]`):** For $\varepsilon \le 2^{-M_0 - 3}$ and $G_m = i_{2m+2} - i_{2m} \le M_0$, writing $c \cdot 2^{-n} \equiv r + \kappa \cdot 3^J \pmod{3^{J+2}}$, we have $\theta(A_{m+1}) = 2^{G_m}(\rho + \kappa)/9 \bmod 1$:
   - $\kappa \in (\mathbb{Z}/9\mathbb{Z})^\times \implies \|\theta(A_{m+1})\| \ge 1/9 - 2^{G_m}\varepsilon/9$;
   - $\kappa \in \{3, 6\} \implies \|\theta(A_{m+1})\| \ge 1/3 - 2^{G_m}\varepsilon/9$;
   - $\kappa = 0 \implies$ stays in the same triangle or enters the white gray zone $[\varepsilon, 1/2]$.
   This resolves the free-index parity trap (`0 / 1,106,804` shifted-step white-wall violations in Gate-0).
7. **Lemma `D2` (Rare Unclean Exits `[P][C]`):** Under i.i.d. critical gaps $P(G = g) = (g - 1)\alpha^2 q^{g - 2}$, $P(\text{unclean exit} \mid \text{past}) \le \epsilon_J P(\text{exit} \mid \text{past})$ with $\epsilon_J = (M_\varepsilon + 2) q^{M_\varepsilon}$ (`3 / 4,300` at $\varepsilon = 2^{-6}$).
8. **Lemma `F` (Free-Walk Good Count `[P]` modulo `S`):** Over $N = K/8$ bulk skeleton steps, $N_{\mathrm{white}} + N_{\mathrm{unclean}} \ge N/(2\delta L + 2) - 1 \approx 0.04/\delta$, unclean exits are dominated by $\mathrm{Bin}(n, \epsilon_J)$, and `#good` dominates $\mathrm{Bin}(N_1/2, p_0)$ ($p_0 \approx 0.6$).
9. **Lemma `C` (Bulk Comparison With Free Walk + Touch Bound `[P]` modulo classical walk bounds):** For $K \in [K^*, K^* + C_0]$ and $2m \in [K/4, K/2]$, $P_{\mathrm{unif}}(A) \le C(C_0) \sup_x Q_x(A)$ via $P_\alpha(E_K) \ge c L^{-3/2}$ (cycle lemma + Stirling), $\sum_x f(x) \le C/\sqrt{K}$, $g(y) \le C/L$, and bulk touch probability $O(L^{-1/2})$.
10. **Theorem `G1` & Gap `G2` Closure (`[P]` modulo `S` and walk bounds):** $U_K(\xi) \to 0$ uniformly in $K \in [K^*, K^* + C_0]$; non-primitive $3^v \mid c$ affects only $J \le v$ outside the bulk; $K - K^*$ has geometric tail $N_K / N_{K^*} \le C(K - K^* + 1)\cdot 0.585^{K - K^*}$ (`E[h_L|E_1] = 2.59` in Gate-0); smooth edge cutoff on $u = \{y_0 / 3^K\}$ (noting $y_0 \ge 3^K$ holds on at most $Q/3^K \le K/3$ values of $x_0$) yields **Theorems 1 & 2**.

---

## 3. Gap `G3` Verdict (Effectivity & `p = 1 + η` Ceiling)

- **Negative for `p = 1 + η`:** Baker/Matveev gives only depth $\le J(1 - c/\log J)$ (useless vs. $\delta J$). Quantitative Evertse–Schlickewei bounds the *count* of giant triangles by $N(\delta)$, excluding only $N(\delta)$ multiplicative scale blocks $[L_i, C L_i]$ of unknown location (at best iterated-logarithmic $j(L)$ off those blocks). Reaching $j = \eta L$ requires $O(1)$ average ternary zero-run length in $c \cdot 2^{-n}$ at critical scale (Erdős-ternary-digits strength, open).

---

## 4. Mandatory Stage-2 Adversarial Referee Checklist (Wave 54)

Before opening Lean for a selective conditional bridge (`RidoutTwoThreeHyp → S(L) = o(|E_1(L)|)`), Wave 54's hostile referee must verify or break:
1. Exact Schlickewei/Ridout normalization in Lemma `S` (ensuring $D - J \ge \delta L$ implies $H^{-\delta''}$ uniformly over bulk $n \in [0, L]$ and non-primitive $(r, q)$).
2. Exact filtration bookkeeping in Lemma `D2` / Lemma `F` step 2 (including unclean exits jumping into new triangles).
3. Self-contained elementary proofs of the classical walk bounds in Lemma `C` ($\sum f(x) \le C/\sqrt{K}$, $g(y) \le C/L$, and the geometric $K$-tail upper bound).
4. Exact proof of $Q(w)/3^K \le K/3$ closing the $y_0 \ge 3^K$ excised edge.
5. Exact reconciliation of even-free vs. odd-free $U_K(\xi_0)$ conventions across Wave 52, Wave 53 Track 1, and Wave 53 Track 2.
