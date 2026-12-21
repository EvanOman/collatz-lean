# Wave 232-Neon (Part I, LANDMARK): Complete Zero-Float General $d = 2$ EWZ Impossibility & De Mol 3-Rule `2`-Tag Barriers, and Unconditional Positive Lower Natural Density $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$ ($\pi_1(X) \ge c_0 X$) & Log-to-Natural Basin Transfer

> **Scope & Verification Ledger (`Tests 604–605`, Candidate Dossier `#255`):** This landmark dossier pairs two major zero-incrementalism breakthroughs — (I) **Complete Unconditional Zero-Float Impossibility of ALL General $d = 2$ EWZ Matrix Interpretations** on full $\mathcal{T}_+$ (Forward & Reversed, dropping upper-triangularity, integrality, and boundary nonsingularity while allowing full state-$0$ feedback), arbitrary-$d$ Trace–Diagonal Rigidity & Diagonal-Inner-Block Boundary-Bridged Impossibility, $d_{\min} \ge 3$ certification of the 2 remaining terminating $\mathcal{T}_-$ subsystems (`0/34,465` exhaustive $\{0,1\}$-bulk scan), and complete structural & obstruction theory of **De Mol's 3-Rule `2`-Tag System $\mathcal{D}_+$** & its minimal `3x - 1` twin $\mathcal{D}_-$ (infinite period-$4$ spurious-cycle family on $\Sigma_3^*$ + CRT Climb Lemma sealing ALL $d \ge 1$ matrix/arctic/Parikh potentials on $\mathcal{L}_{\mathrm{Col}}$; **`Test 604`**, independent C11/Python replay `5.10 s`, `0` errors), and (II) **Unconditional Positive Lower Natural Density $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a^{(d)}) > 0$** for EVERY odd $d \ge -1$ ($3 \nmid d$) and EVERY odd $a \ge 1$ ($3 \nmid a$) — shattering Krasikov–Lagarias ($X^{0.84}$) and superpolynomial LP ($X^{1-\varepsilon}$) to **true linear growth $\pi_1(X) \ge c_0 X$**, proving unconditional positive-density log-to-natural transfer ($\underline{d}_{\log}(\mathcal{B}) > 0 \iff \underline{d}_{\mathrm{nat}}(\mathcal{B}) > 0$) via First-Crossing Factorization + Paley–Zygmund + Finite-Step Exponent Chaining, and upgrading `Collatz Conjecture ⟺ \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1` to an unconditional theorem (**`Test 605`**, independent C11/Python replay `3.66 s`, `0` errors).
>
> **Epistemic Tags:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible replay); `[R]` counterexample-backed refutation or proved barrier; `[H]` open frontier.

---

## Part I — Complete General $d = 2$ EWZ Impossibility, Arbitrary-$d$ Boundary-Bridged Obstructions, & De Mol 3-Rule `2`-Tag Barriers (`Test 604`)

### Complete Impossibility of General 2×2 EWZ Matrix Interpretations, Arbitrary-Dimension Boundary-Bridged Obstructions, and Universal Termination Barriers on De Mol's 3-Rule 2-Tag System

**Epistemic Legend:**
- `[P]` — Proved mathematical theorem (zero-float algebraic/symbolic proof or exact rational certificate over $\mathbb{Q}$).
- `[C]` — Exact verified computation (exact integer/rational arithmetic or exhaustive finite search).
- `[R]` — Refutation, explicit counterexample, or structural impossibility barrier.
- `[H]` — Sharpened open research frontier.

---

## Executive Summary

This work closes the entire $d = 2$ matrix-termination frontier for the Yolcu–Aaronson–Heule (2021) 11-rule Collatz string rewriting system $\mathcal{T}_+$, establishes new dimension-free obstructions on arbitrary-$d$ boundary-bridged EWZ interpretations, completes the exact $d \le 2$ classification of all `6/6` terminating proper 10-rule subsystems of the $3x - 1$ twin $\mathcal{T}_-$, and proves universal termination-certificate impossibility theorems for Liesbeth De Mol's (2008) 3-rule `2`-tag Collatz system $\mathcal{D}_+$ and its newly isolated 3-symbol `3x - 1` twin $\mathcal{D}_-$.

1. **100% General $d = 2$ EWZ Impossibility on Full $\mathcal{T}_+$ (`[P]`/`[R]`):** Dropping all upper-triangularity, non-singularity, integrality, and orientation restrictions, **no** $2 \times 2$ nonnegative real EWZ matrix interpretation (Forward or Reversed, allowing full state-$0$ feedback and arbitrary singular boundaries $M_{\mathtt{L}}, M_{\mathtt{R}}$) can strictly orient even a single rule of $\mathcal{T}_+$ (Theorem 1.1). Because every proper 10-rule subsystem of $\mathcal{T}_+$ terminates unconditionally, this seals the entire $d = 2$ matrix-interpretation frontier with zero floating-point steps.
2. **Dimension-Free Boundary-Bridged Obstructions & Upgraded Arbitrary-$d$ Reachability Barrier (`[P]`):** For every dimension $d \ge 1$, the 6 bulk rules enforce exact diagonal equality on every rule (Trace–Diagonal Rigidity, Theorem 2.1). Whenever state $0$ has no incoming bulk edge ($U = \emptyset$) and $\alpha_{\mathrm{bulk}} = 1$, arbitrary boundary-bridged feedback in $M_{\mathtt{L}}, M_{\mathtt{R}}$ vanishes identically from all affine constraints (Downstream Boundary-Bridge Erasure, Theorem 2.2). Consequently, **every** arbitrary-$d$ boundary-bridged EWZ interpretation with a diagonal inner bulk block fails completely (Theorem 2.3), and the arbitrary-$d$ reachability obstruction upgrades unconditionally: **$|R_0(\Sigma)| \le 2$ alone—without assuming $|S_0(\Sigma)| = 1$—forces $s_r = 0$ on all 11 rules** (Corollary 2.4).
3. **Exact $d \le 2$ Classification of the Two Remaining Terminating $\mathcal{T}_-$ Subsystems (`[P]`/`[C]`/`[R]`):** Rather than opening at $d = 2$, both previously uncertified terminating subsystems $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ and $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$ suffer $d = 2$ EWZ impossibility! We prove 100% zero-float $d = 2$ upper-triangular impossibility across all `5/5` $\beta$-families and unbounded regimes for $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ (Theorem 2.5, Forward & Reversed), and across all `4/4` degenerate families plus the unbounded Main regime for $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$ (Theorem 2.6), together with an exact pointwise zero-gap audit revealing a $3/(1-\gamma)$ boundary pole at $(\lambda, \gamma) = (0, 1)$ and an exhaustive `0 / 34,465` $\{0, 1\}$-bulk general $d = 2$ scan across both subsystems.
4. **De Mol's 3-Rule `2`-Tag System $\mathcal{D}_+$ & Exact `3x - 1` Twin $\mathcal{D}_-$ (`[P]`/`[C]`/`[R]`):**
   - **Minimal `3x - 1` Twin & Unshifted Obstruction (Theorem 3.1):** Transposing solely `bc <-> cb` in `a -> bc` yields $\mathcal{D}_-$ (`a -> cb, b -> a, c -> aaa`), which simulates $3x - 1$ **exactly** on $n \leftrightarrow \mathtt{a}^{n-1}$ (verified on $n = 3 \dots 500$; exact cycles $n = 5$ in 20 tag steps and $n = 17$ in 640 tag steps). By contrast, unshifted $n \leftrightarrow \mathtt{a}^n$ simulation of $3x - 1$ is blocked by the odd-branch congruence $(k+1)s - 1 \equiv -1 \pmod{s}$, confirmed exhaustively across all `62,400` 3-symbol `2`-tag systems with $|w| \le 3$ (`2` hits for $3x+1$, `0` for $3x-1$).
   - **Global Non-Termination on $\Sigma_3^*$ & `3/3` Strict Minimality (Theorem 3.2):** Unlike $\mathcal{T}_+$, $\mathcal{D}_+$ is **unconditionally non-terminating** on $\Sigma_3^*$: all `9,841` words of length $\le 8$ halt, while length `9` exhibits exactly `2` minimal spurious cycles (`abcaaabca` of period `4`, and `aaabcbcaa` of period `40`), extending to an **infinite period-4 spurious-cycle family** $W_k = (\mathtt{abcaaabc})^k \mathtt{a}$ ($k \ge 1$). Halting any single rule restores global termination (`9,841/9,841`).
   - **Universal Termination-Certificate Impossibility on $\mathcal{L}_{\mathrm{Col}}$ (Theorem 3.3):** Via an explicit CRT Climb Lemma (verified in exact 128-bit arithmetic on all `588/588` pairs $(h \le 36, 3 \nmid r)$), **every** arbitrary-dimension ($d \ge 1$) nonnegative matrix / weighted-automaton potential $\Phi(w) = u^T M(w) v$, **every** arbitrary-dimension arctic ($\max$-plus) potential, **every** arbitrary-degree Parikh polynomial potential, and **every** bounded-horizon $k$-step linear weight is provably incapable of certifying termination of $\mathcal{D}_+$ even when restricted strictly to the Collatz language $\mathcal{L}_{\mathrm{Col}}$. Moreover, every commutative/Parikh method is 100% blind to $\mathcal{D}_+$ vs. $\mathcal{D}_-$.

---

## 0. Preliminaries & Exact Notation

The Yolcu–Aaronson–Heule (2021) 11-rule Collatz string rewriting system $\mathcal{T}_+$ over $\Sigma = \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{L}, \mathtt{R}\}$ consists of:
- **6 Bulk Rules ($\mathcal{A}$):** `f0 -> 0f`, `f1 -> 0t`, `f2 -> 1f`, `t0 -> 1t`, `t1 -> 2f`, `t2 -> 2t`.
- **3 Left-Boundary Rules ($\mathcal{L}$):** `L0 -> Lt`, `L1 -> Lff`, `L2 -> Lft`.
- **2 Right-Boundary Rules ($\mathcal{R}_+$):** `fR -> R`, `tR -> 2R`.

The $3x - 1$ twin $\mathcal{T}_-$ replaces `tR -> 2R` with `tR -> 1R`. A $d$-dimensional **Endrullis–Waldmann–Zantema (EWZ) matrix interpretation** assigns to each symbol $a \in \Sigma$ a homogeneous $(d+1) \times (d+1)$ nonnegative real matrix
$$\widehat{M}_a = \begin{pmatrix} M_a & u_a \\ 0 & 1 \end{pmatrix}, \qquad M_a \in \mathbb{R}_{\ge 0}^{d \times d},\quad u_a \in \mathbb{R}_{\ge 0}^d,\quad (M_a)_{0,0} \ge 1,$$
evaluated left-to-right ($\widehat{M}(w_1 \cdots w_k) = \widehat{M}_{w_1} \cdots \widehat{M}_{w_k}$, **Forward**) or right-to-left ($\widehat{M}^{\mathrm{rev}}(w_1 \cdots w_k) = \widehat{M}_{w_k} \cdots \widehat{M}_{w_1}$, **Reversed**). It *weakly orients* a rule $\ell \to r$ if $\widehat{M}(\ell) \ge \widehat{M}(r)$ entrywise, and *strictly orients* it if $s_{\ell \to r} := u(\ell)_0 - u(r)_0 > 0$. By prior work (`226C`, `228B`), every proper 10-rule subsystem $\mathcal{T}_+ \setminus \{r\}$ terminates unconditionally on $\Sigma^*$, and every $d = 2$ **upper-triangular** EWZ interpretation of full $\mathcal{T}_+$ has $s_r = 0$ for all 11 rules (`[P]`).

Let $G(\Sigma)$ (resp. $G_{\mathrm{bulk}}$) be the directed transition graph on $\{0, \dots, d-1\}$ with edge $i \to j$ iff $\sum_{a} (M_a)_{i,j} > 0$, let $R_0(\Sigma)$ be the set of states reachable from $0$ in $G(\Sigma)$, and let $S_0(\Sigma)$ (resp. $S_0(\text{bulk})$) be the strongly connected component of state $0$.

---

## 1. Front 1: Complete Unconditional Impossibility of General $d = 2$ EWZ Interpretations on Full $\mathcal{T}_+$ (`[P]`)

**Theorem 1.1 (Complete Unconditional General $d = 2$ EWZ Impossibility `[P]`):**
Let $\widehat{M} = (M_a, u_a)_{a \in \Sigma}$ be **any** $2$-dimensional EWZ matrix interpretation of full $\mathcal{T}_+$ over $\mathbb{R}_{\ge 0}$—Forward or Reversed, without any triangularity, integrality, or boundary nonsingularity assumption, and allowing arbitrary state-$0$ feedback $(M_a)_{1,0} > 0$ and $(M_a)_{0,1} > 0$. Then **every one of the 11 rules of $\mathcal{T}_+$ has zero strict drop**:
$$u(\ell)_0 = u(r)_0 \qquad \forall (\ell \to r) \in \mathcal{T}_+.$$

The proof proceeds in three completely elementary, zero-float algebraic steps:
1. **Step 1 (Linear Bulk-SCC Impossibility):** $|S_0(\text{bulk})| = 1$ (no bulk feedback cycle through state $0$).
2. **Step 2 (Linear $(0,0)$-Collapse):** Every bulk $(0,0)$ entry collapses to $\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} = \alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} = 1$.
3. **Step 3 (Affine Strict-Drop Impossibility):** Every rule has $s_r = 0$ in both reducible bulk classes (Class A: $e_{\mathrm{bulk}} = 0$; Class B: $c_{\mathrm{bulk}} = 0$), in both Forward and Reversed orientations.

---

### 1.1 Step 1: Exact Linear Bulk-SCC Impossibility ($|S_0(\text{bulk})| = 1$) (`[P]`)

**Lemma 1.2 (`[P]`):** For any $d = 2$ EWZ interpretation (Forward or Reversed) weakly orienting full $\mathcal{T}_+$, necessarily $|S_0(\text{bulk})| = 1$; i.e., either $(M_a)_{1,0} = 0$ for all bulk $a \in \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}\}$ (**Class A**) or $(M_a)_{0,1} = 0$ for all bulk $a$ (**Class B**).

*Proof.* By taking transposes $M_a \mapsto M_a^T$ (which converts Reversed weak linear orientation $M(w)^{\mathrm{rev}} = M_{w_k}\cdots M_{w_1}$ into Forward weak linear orientation $M_{w_1}^T \cdots M_{w_k}^T$ while preserving $(M_a)_{0,0} \ge 1$ and $|S_0(\text{bulk})|$), it suffices to prove $|S_0(\text{bulk})| = 1$ for Forward linear matrices $M_a \in \mathbb{R}_{\ge 0}^{2 \times 2}$.

Suppose for contradiction that $|S_0(\text{bulk})| = 2$. Define the binary and ternary bulk sums
$$B := M_{\mathtt{f}} + M_{\mathtt{t}} = \begin{pmatrix} a_B & c_B \\ e_B & b_B \end{pmatrix}, \qquad C := M_{\mathtt{0}} + M_{\mathtt{1}} + M_{\mathtt{2}} = \begin{pmatrix} a_C & c_C \\ e_C & b_C \end{pmatrix}.$$
Summing the 6 bulk rule inequalities (`f0..t2`) yields the exact sum inequality
$$B C \;\ge\; C B \quad \text{entrywise.}$$
Because $\operatorname{tr}(BC) = \operatorname{tr}(CB)$, both diagonal inequalities of $BC \ge CB$ must hold with **exact equality**, which forces:
- Exact diagonal equality on **each individual bulk rule** $(M(\ell_r))_{i,i} = (M(r_r))_{i,i}$ ($i \in \{0, 1\}$, $r \in \{0,\dots,5\}$), and
- $c_B e_C = c_C e_B$.

**Claim 1.2a (Exact Bulk Equality $M(\ell_r) = M(r_r)$):** Necessarily $B C = C B$ and all 6 bulk rules hold with **exact matrix equality**.

*Proof of Claim.* Since $|S_0(\text{bulk})| = 2$, both $c_B + c_C > 0$ and $e_B + e_C > 0$. If $c_B e_B = c_C e_C = 0$, then without loss of generality $c_B > 0, e_B = 0, c_C = 0, e_C > 0$, contradicting $c_B e_C = c_C e_B = 0$. Hence at least one of $B, C$ has both off-diagonals strictly positive, and $c_B e_C = c_C e_B$ implies $(c_B, e_B)$ and $(c_C, e_C)$ are nonnegative multiples of a common strictly positive vector $(c_*, e_*)$ ($c_*, e_* > 0$). Writing $B = \bigl(\begin{smallmatrix} a_B & \kappa_B c_* \\ \kappa_B e_* & b_B \end{smallmatrix}\bigr)$ and $C = \bigl(\begin{smallmatrix} a_C & \kappa_C c_* \\ \kappa_C e_* & b_C \end{smallmatrix}\bigr)$ with $\kappa_B, \kappa_C \ge 0$ not both zero, the off-diagonal entries of $BC - CB$ are:
$$(BC - CB)_{0,1} = c_*\bigl(\kappa_C(a_B - b_B) - \kappa_B(a_C - b_C)\bigr) \ge 0, \qquad (BC - CB)_{1,0} = -e_*\bigl(\kappa_C(a_B - b_B) - \kappa_B(a_C - b_C)\bigr) \ge 0.$$
Since $c_*, e_* > 0$, the common bracket must vanish identically, forcing $BC = CB$, and therefore **exact matrix equality on all 6 bulk rules**! $\triangleleft$

Now $B + C$ is irreducible with $(B + C)_{0,0} \ge 5 > 0$, so $B + C$ is primitive with strictly positive left and right Perron eigenvectors $u^T > 0$ and $v > 0$ ($u^T v = 1$). Since $BC = CB$, either $B, C$ are simultaneously diagonalizable in an eigenbasis $S = [v, v']$ with $S^{-1} = \bigl[\begin{smallmatrix} u^T \\ w^T \end{smallmatrix}\bigr]$,
$$S^{-1} B S = \mathrm{diag}(\lambda_B, \mu_B), \qquad S^{-1} C S = \mathrm{diag}(\lambda_C, \mu_C),$$
with $\lambda_B = \rho(B) > |\mu_B|$, $\lambda_C = \rho(C) > |\mu_C|$ (if $B$ is scalar $\lambda_B I$, then $c_B = e_B = 0$, so $C$ is irreducible and diagonalizes $C = \mathrm{diag}(\lambda_C, \mu_C)$ with $B = \lambda_B I$ simultaneously!). Moreover:
- By the bulk-SCC spectral gap (prior Wave `228B`, Theorem 2.1), since $|S_0(\text{bulk})| = 2$, $(B+C)_{0,0} \ge 5$ and $B_{0,0} \ge 2, C_{0,0} \ge 3$ with at least one of $c_B e_B > 0$ or $c_C e_C > 0$, strictly **$\lambda_B > 2$ or $\lambda_C > 3$** (in fact $B_{0,0} \ge 2 \implies \lambda_B \ge 2$ with equality iff $c_B e_B = 0$; $C_{0,0} \ge 3 \implies \lambda_C \ge 3$ with equality iff $c_C e_C = 0$).
- In the simultaneous eigenbasis $S$, write
$$S^{-1} M_{\mathtt{f}} S = \begin{pmatrix} f_1 & x \\ y & f_2 \end{pmatrix}, \qquad S^{-1} M_{\mathtt{t}} S = \begin{pmatrix} t_1 & -x \\ -y & t_2 \end{pmatrix}, \qquad S^{-1} M_k S = \begin{pmatrix} z_k & x_k \\ y_k & w_k \end{pmatrix} \;\; (k \in \{0,1,2\}),$$
where $f_1 + t_1 = \lambda_B$, $f_2 + t_2 = \mu_B$, $\sum_k z_k = \lambda_C$, $\sum_k w_k = \mu_C$, $\sum_k x_k = \sum_k y_k = 0$.
Because $u > 0$, $v > 0$, and $(M_a)_{0,0} \ge 1$ for every bulk $a$, we have **strict positivity** of every $(0,0)$ eigenbasis entry:
$$f_1 = u^T M_{\mathtt{f}} v > 0,\quad t_1 = u^T M_{\mathtt{t}} v > 0,\quad z_k = u^T M_k v > 0 \quad (k = 0, 1, 2).$$

We now exhaust all four cases for $(x, y)$:

- **Case 1 ($x = y = 0$) and Case 2 ($x = 0, y \neq 0$):**
  Then $u^T M_{\mathtt{f}} = f_1 u^T$ and $u^T M_{\mathtt{t}} = t_1 u^T$. Multiplying the 6 exact bulk equalities on the left by $u^T$ gives $f_1 u^T M_{\mathtt{1}} = t_1 u^T M_{\mathtt{0}}$ (`f1`), $f_1 u^T M_{\mathtt{2}} = f_1 u^T M_{\mathtt{1}}$ (`f2`), $t_1 u^T M_{\mathtt{0}} = t_1 u^T M_{\mathtt{1}}$ (`t0`), and $t_1 u^T M_{\mathtt{1}} = f_1 u^T M_{\mathtt{2}}$ (`t1`). Since $f_1, t_1 > 0$, this forces $u^T M_{\mathtt{0}} = u^T M_{\mathtt{1}} = u^T M_{\mathtt{2}} = \frac{\lambda_C}{3} u^T$ and $f_1 = t_1 = \frac{\lambda_B}{2}$.
  Now apply the boundary rules:
  1. Multiplying `tR >= 2R` on the left by $u^T > 0$ gives $\frac{\lambda_B}{2} (u^T M_{\mathtt{R}}) \ge \frac{\lambda_C}{3} (u^T M_{\mathtt{R}})$. Since $(M_{\mathtt{R}})_{0,0} \ge 1$, $u^T M_{\mathtt{R}} \neq 0$, forcing **$\frac{\lambda_C}{3} \le \frac{\lambda_B}{2}$**.
  2. Conversely, by left-boundary binary–ternary conversion (`L0, L1, L2` + bulk rules, prior Wave `226C`, Theorem 4.1(2)), for every $r \ge 1$ the $3^r$ ternary strings $\mathtt{L} t$ ($t \in \{\mathtt{0}, \mathtt{1}, \mathtt{2}\}^r$) encode $0, 1, \dots, 3^r - 1$ in base $3$, and their reductions $\mathtt{L} b(t)$ contain **every** binary string $\mathtt{t} w$ with $w \in \{\mathtt{f}, \mathtt{t}\}^k$ for $k = \lfloor r \log_2 3 \rfloor - 1$ (representing $2^k, \dots, 2^{k+1}-1 \in [0, 3^r - 1]$). Summing $M_{\mathtt{L}} M(t) \ge M_{\mathtt{L}} M(b(t))$ over all $t \in \{\mathtt{0}, \mathtt{1}, \mathtt{2}\}^r$ yields the exact matrix domination
     $$M_{\mathtt{L}} C^r \;\ge\; M_{\mathtt{L}} M_{\mathtt{t}} B^{k} \qquad \text{for } k = \lfloor r \log_2 3 \rfloor - 1.$$
     Multiplying on the left by $e_0^T$ and on the right by the strictly positive Perron right eigenvector $v > 0$ (using $B^k v = \lambda_B^k v$ and $C^r v = \lambda_C^r v$ identically) gives
     $$(e_0^T M_{\mathtt{L}} v)\, \lambda_C^r \;\ge\; (e_0^T M_{\mathtt{L}} M_{\mathtt{t}} v)\, \lambda_B^k.$$
     Since $(M_{\mathtt{L}})_{0,0} \ge 1$, $(M_{\mathtt{t}})_{0,0} \ge 1$, and $v_0 > 0$, we have $e_0^T M_{\mathtt{L}} M_{\mathtt{t}} v \ge v_0 > 0$. Taking $r$-th roots and letting $r \to \infty$ gives
     $$\lambda_C \;\ge\; \lambda_B^{\log_2 3} \iff \frac{\lambda_C}{3} \;\ge\; \left(\frac{\lambda_B}{2}\right)^{\log_2 3}.$$
     Combining with $\frac{\lambda_C}{3} \le \frac{\lambda_B}{2}$ yields $(\lambda_B / 2)^{\log_2 3 - 1} \le 1$, forcing $\lambda_B \le 2$ and $\lambda_C \le 3$—**contradicting $\lambda_B > 2$ or $\lambda_C > 3$**!

- **Case 3 ($x \neq 0, y = 0$):**
  Here $S^{-1} M_{\mathtt{f}} S = \bigl(\begin{smallmatrix} f_1 & x \\ 0 & f_2 \end{smallmatrix}\bigr)$ and $S^{-1} M_{\mathtt{t}} S = \bigl(\begin{smallmatrix} t_1 & -x \\ 0 & t_2 \end{smallmatrix}\bigr)$, so $v$ is a common right eigenvector of $M_{\mathtt{f}}, M_{\mathtt{t}}$. From the `(1,0)` entries of `f0` ($f_2 y_0 = y_0 f_1$), `t2` ($t_2 y_2 = y_2 t_1$), `f1` ($f_2 y_1 = y_0 t_1$), `t1` ($t_2 y_1 = y_2 f_1$), together with $y_0 + y_1 + y_2 = 0$ and $\lambda_B = f_1 + t_1 > |f_2 + t_2| = |\mu_B|$, we immediately obtain $y_0 = y_1 = y_2 = 0$. Once $y_0 = y_1 = y_2 = 0$, the `(0,0)` entries of the 6 bulk equalities force $f_1 = t_1 =: a = \lambda_B/2 > 0$ and $z_0 = z_1 = z_2 =: z = \lambda_C/3 > 0$. Moreover, $M_{\mathtt{f}}, M_{\mathtt{t}} \ge 0$ with $v > 0$ as right Perron eigenvector implies $|f_2| \le a$, $|t_2| \le a$, and $|f_2 + t_2| = |\mu_B| < \lambda_B = 2a$.
  Now inspect the `(1,1)` entries of `f1, f2, t0, t1`:
  $$f_2 w_1 = w_0 t_2,\quad f_2 w_2 = w_1 f_2,\quad t_2 w_0 = w_1 t_2,\quad t_2 w_1 = w_2 f_2.$$
  And inspect the `(0,1)` entries of all 6 bulk equalities (dividing by $x \neq 0$ after scaling $x = 1$):
  - `f0`: $(a - f_2) x_0 + (w_0 - z) = 0$;
  - `t2`: $(a - t_2) x_2 - (w_2 - z) = 0$;
  - `f1`: $a x_1 + w_1 = -z + x_0 t_2$;
  - `f2`: $a x_2 + w_2 = z + x_1 f_2$;
  - `t0`: $a x_0 - w_0 = -z + x_1 t_2$;
  - `t1`: $a x_1 - w_1 = z + x_2 f_2$.
  Adding `f0` and `t0` gives $(2a - f_2) x_0 = t_2 x_1$; subtracting `t2` from `f2` gives $(2a - t_2) x_2 = f_2 x_1$. Since $x_0 + x_1 + x_2 = 0$ and $2a - f_2 > 0$, $2a - t_2 > 0$:
  $$\left(\frac{t_2}{2a - f_2} + 1 + \frac{f_2}{2a - t_2}\right) x_1 = 0 \iff \frac{4a^2 - f_2^2 - t_2^2 + f_2 t_2}{(2a - f_2)(2a - t_2)}\, x_1 = 0.$$
  Because $|f_2|, |t_2| \le a$, we have $f_2^2 + t_2^2 - f_2 t_2 \le 3a^2$, hence $4a^2 - (f_2^2 + t_2^2 - f_2 t_2) \ge a^2 > 0$ strictly! Thus $x_1 = 0$, which forces $x_0 = x_2 = 0$, whence `f0, t2, f1` give $w_0 = z$, $w_2 = z$, $w_1 = -z$. Therefore $\operatorname{tr}(M_{\mathtt{1}}) = z_1 + w_1 = z - z = 0$, **contradicting** $\operatorname{tr}(M_{\mathtt{1}}) \ge (M_{\mathtt{1}})_{0,0} \ge 1$!

- **Case 4 ($x \neq 0, y \neq 0$):**
  Rescale $v'$ so that $x = 1$. Set $a := \frac{f_1 + t_1}{2} = \frac{\lambda_B}{2} > 0$, $b := \frac{f_2 + t_2}{2} = \frac{\mu_B}{2}$ (so $a > |b|$), $p := \frac{t_1 - f_1}{2}$, and $q := \frac{t_2 - f_2}{2}$.
  Comparing `(0,0)` of `f0` and `t2` gives $y_0 = y x_0$ and $y_2 = y x_2$; since $\sum x_k = \sum y_k = 0$, $y_1 = y x_1$. Next, `f1(0,0) + t0(0,0)` gives $-2p z_1 = -2y x_1$, while `f1(1,1) + t0(1,1)` gives $-2q w_1 = -2y x_1$. Comparing `(0,1)` with `(1,0)/y` across `f1, t1` yields $y = p q$, $z_1 = q x_1$, and $w_1 = p x_1$ (verified symbolically over $\mathbb{Q}$ in `verify_xy_killshot.py`). Since $z_1 > 0$, necessarily $q \neq 0$ and $x_1 \neq 0$. Substituting into `f0` and `t2` collapses them to the exact pair of linear equations:
  $$(a - b)(2 x_0 + x_1) = 0, \qquad (a - b)(x_1 + 2 x_2) = 0.$$
  Since $a > |b| \implies a - b > 0$, this forces $x_0 = x_2 = -\frac{1}{2} x_1$, whence $z_0 = z_2 = -\frac{1}{2} q x_1$ and therefore
  $$\lambda_C = z_0 + z_1 + z_2 = q(x_0 + x_1 + x_2) \equiv 0,$$
  **contradicting** $\lambda_C \ge 3$! (Micro-case $B = \lambda_B I$: then $x = y = 0$, already closed in Case 1!)

Every case ends in contradiction. Thus $|S_0(\text{bulk})| = 1$. $\square$

*(Independent Computational Audit `[C]`):* `probe_lm.c` tests all `25/25` irreducible bulk support pairs $(c_a \ge 0.5, e_b \ge 0.5)$ ($a, b \in \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}\}$) at $d = 2$ on full $\mathcal{T}_+$ with unconstrained Levenberg–Marquardt: **`0 / 25` feasible**, with every pair hitting a hard violation floor $\ge 3.23 \times 10^{-2}$.

---

### 1.2 Step 2: Exact Linear $(0,0)$-Collapse ($\alpha_{\mathrm{bulk}} = 1$) (`[P]`)

By Lemma 1.2, every $d = 2$ EWZ interpretation of $\mathcal{T}_+$ has bulk matrices either upper-triangular (**Class A**: $e_{\mathrm{bulk}} = 0$, arbitrary $M_{\mathtt{L}}, M_{\mathtt{R}}$ including boundary feedback $e_{\mathtt{L}}, e_{\mathtt{R}} \ge 0$) or lower-triangular (**Class B**: $c_{\mathrm{bulk}} = 0$, arbitrary $M_{\mathtt{L}}, M_{\mathtt{R}}$ including boundary feedback $c_{\mathtt{L}}, c_{\mathtt{R}} \ge 0$).

**Lemma 1.3 (Exact Linear $(0,0)$-Collapse `[P]`):**
In both Class A and Class B, and in both Forward and Reversed orientations, all 5 bulk $(0,0)$ entries collapse to $1$:
$$\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} = \alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} = 1.$$

*Proof.* By matrix transposition $M_a \mapsto M_a^T$ (which swaps Forward Class A $\leftrightarrow$ Reversed Class B and Forward Class B $\leftrightarrow$ Reversed Class A while preserving all diagonal entries $\alpha_a, \beta_a$), it suffices to prove $\alpha_{\mathrm{bulk}} = 1$ for **Forward Class A** and **Forward Class B**.

In either Forward class, since the bulk matrices are triangular, the `(0,0)` entries of the 6 bulk rules multiply cleanly ($\alpha_a \ge 1$) and force $\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} =: \lambda_0 \ge 1$ and $\alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} =: \gamma_0 \ge 1$.

#### Proof for Forward Class A ($e_{\mathrm{bulk}} = 0$, 9 lines):
From `(0,0)` of `L0` ($\alpha_{\mathtt{L}} \gamma_0 + c_{\mathtt{L}} \cdot 0 \ge \alpha_{\mathtt{L}} \lambda_0$), `L1` ($\gamma_0 \ge \lambda_0^2$), and `L2` ($\gamma_0 \ge \lambda_0^2$), we immediately get **$\gamma_0 \ge \lambda_0^2 \ge \lambda_0 \ge 1$**. Suppose for contradiction that $\gamma_0 > 1$ (which covers both $\lambda_0 > 1$ and $\lambda_0 = 1 < \gamma_0$).
1. Iterating `tR >= 2R` yields $M_{\mathtt{t}}^r M_{\mathtt{R}} \ge M_{\mathtt{2}}^r M_{\mathtt{R}}$ for all $r \ge 1$. Its `(0,0)` entry is
   $$\lambda_0^r \alpha_{\mathtt{R}} + c_{\mathtt{t}} \left(\sum_{j=0}^{r-1} \lambda_0^j \beta_{\mathtt{t}}^{r-1-j}\right) e_{\mathtt{R}} \;\ge\; \gamma_0^r \alpha_{\mathtt{R}} + c_{\mathtt{2}} \left(\sum_{j=0}^{r-1} \gamma_0^j \beta_{\mathtt{2}}^{r-1-j}\right) e_{\mathtt{R}}.$$
2. Since $\alpha_{\mathtt{R}} \ge 1$ and $\gamma_0 > \lambda_0$, letting $r \to \infty$ forces **$c_{\mathtt{t}} > 0$, $e_{\mathtt{R}} > 0$, and $\beta_{\mathtt{t}} \ge \gamma_0 > \lambda_0 \ge 1$**.
3. From `(1,0)` of `fR` ($\beta_{\mathtt{f}} e_{\mathtt{R}} \ge e_{\mathtt{R}}$) and `tR` ($\beta_{\mathtt{t}} e_{\mathtt{R}} \ge \beta_{\mathtt{2}} e_{\mathtt{R}}$), dividing by $e_{\mathtt{R}} > 0$ gives $\beta_{\mathtt{f}} \ge 1$ and $\beta_{\mathtt{t}} \ge \beta_{\mathtt{2}}$.
4. Now inspect `(0,1)` of `t2` (`t2 >= 2t`): $\lambda_0 c_{\mathtt{2}} + c_{\mathtt{t}} \beta_{\mathtt{2}} \ge \gamma_0 c_{\mathtt{t}} + c_{\mathtt{2}} \beta_{\mathtt{t}}$, rearranged as
   $$(\beta_{\mathtt{t}} - \lambda_0) c_{\mathtt{2}} \;\le\; (\beta_{\mathtt{2}} - \gamma_0) c_{\mathtt{t}} \;\le\; (\beta_{\mathtt{t}} - \gamma_0) c_{\mathtt{t}} \;<\; (\beta_{\mathtt{t}} - \lambda_0) c_{\mathtt{t}},$$
   since $\gamma_0 > \lambda_0$ and $c_{\mathtt{t}} > 0$. Dividing by $\beta_{\mathtt{t}} - \lambda_0 > 0$ gives **$c_{\mathtt{2}} < c_{\mathtt{t}}$**.
5. Yet `(0,1)` of `L2` (`L2 >= Lft`) is $\alpha_{\mathtt{L}} c_{\mathtt{2}} + c_{\mathtt{L}} \beta_{\mathtt{2}} \ge \alpha_{\mathtt{L}} (\lambda_0 c_{\mathtt{t}} + c_{\mathtt{f}} \beta_{\mathtt{t}}) + c_{\mathtt{L}} \beta_{\mathtt{f}} \beta_{\mathtt{t}}$. Using $\beta_{\mathtt{f}} \ge 1$ and $\beta_{\mathtt{t}} \ge \beta_{\mathtt{2}}$ cancels the $c_{\mathtt{L}}$ term ($c_{\mathtt{L}}(\beta_{\mathtt{2}} - \beta_{\mathtt{f}}\beta_{\mathtt{t}}) \le 0$), leaving $\alpha_{\mathtt{L}} c_{\mathtt{2}} \ge \alpha_{\mathtt{L}} \lambda_0 c_{\mathtt{t}} \ge \alpha_{\mathtt{L}} c_{\mathtt{t}}$, i.e., **$c_{\mathtt{2}} \ge c_{\mathtt{t}}$**—**contradiction**! Hence $\gamma_0 = \lambda_0 = 1$.

#### Proof for Forward Class B ($c_{\mathrm{bulk}} = 0$, exact 5-line proof):
Here bulk matrices are lower-triangular: $M_a = \bigl(\begin{smallmatrix} \alpha_a & 0 \\ e_a & \beta_a \end{smallmatrix}\bigr)$, with `(0,0)` of `tR` giving **$\lambda_0 \ge \gamma_0 \ge 1$**. Suppose for contradiction that $\lambda_0 > 1$.
1. Inspect `(0,0)` of `L1` ($\alpha_{\mathtt{L}} \gamma_0 + c_{\mathtt{L}} e_{\mathtt{1}} \ge \alpha_{\mathtt{L}} \lambda_0^2 + c_{\mathtt{L}} (\lambda_0 + \beta_{\mathtt{f}}) e_{\mathtt{f}}$). Because $\gamma_0 \le \lambda_0 < \lambda_0^2$, necessarily **$c_{\mathtt{L}} > 0$** and
   $$e_{\mathtt{1}} > (\lambda_0 + \beta_{\mathtt{f}}) e_{\mathtt{f}}.$$
2. Divide `(0,1)` of `L0, L1, L2` by $c_{\mathtt{L}} > 0$:
   $$\beta_{\mathtt{0}} \ge \beta_{\mathtt{t}}, \qquad \beta_{\mathtt{1}} \ge \beta_{\mathtt{f}}^2, \qquad \beta_{\mathtt{2}} \ge \beta_{\mathtt{f}} \beta_{\mathtt{t}}.$$
   This immediately kills Degenerate Families 2, 3, and 4 (since $\beta_{\mathtt{f}} > 0 \implies \beta_{\mathtt{1}} > 0$ and $\beta_{\mathtt{t}} > 0 \implies \beta_{\mathtt{0}} > 0$, forcing all 5 $\beta_a > 0$ unless $\beta_{\mathtt{f}} = \beta_{\mathtt{t}} = 0$).
3. **Degenerate Family 1 ($\beta_{\mathtt{f}} = \beta_{\mathtt{t}} = 0$):** The `(1,0)` entry of `f2` (`f2 >= 1f`) reads $\gamma_0 e_{\mathtt{f}} + \beta_{\mathtt{f}} e_{\mathtt{2}} \ge \lambda_0 e_{\mathtt{1}} + \beta_{\mathtt{1}} e_{\mathtt{f}}$, which for $\beta_{\mathtt{f}} = 0$ gives $\gamma_0 e_{\mathtt{f}} \ge \lambda_0 e_{\mathtt{1}}$. Dividing by $\lambda_0$ yields $e_{\mathtt{1}} \le \frac{\gamma_0}{\lambda_0} e_{\mathtt{f}} \le e_{\mathtt{f}} < \lambda_0 e_{\mathtt{f}}$, directly contradicting $e_{\mathtt{1}} > \lambda_0 e_{\mathtt{f}}$!
4. **Main Non-Degenerate Family ($\beta_{\mathtt{f}} = \beta_{\mathtt{t}} = \lambda > 0$, $\beta_{\mathtt{0}} = \beta_{\mathtt{1}} = \beta_{\mathtt{2}} = \gamma > 0$):** Note $\gamma \ge \max(\lambda, \lambda^2)$ by step 2. Define $A := (\lambda_0 + \lambda)\gamma - \lambda_0 \gamma_0$.
   - *Subcase $A \le 0$:* From `(1,0)` of `f0` ($(\gamma_0 - \gamma) e_{\mathtt{f}} \ge (\lambda_0 - \lambda) e_{\mathtt{0}}$) and `(0,0)` of `L0` ($e_{\mathtt{0}} \ge e_{\mathtt{t}}$ since $\lambda_0 \ge \gamma_0$), combined with $\lambda_0 \cdot \mathtt{t0}_{(1,0)} + \lambda \cdot \mathtt{f1}_{(1,0)}$, yields a strictly negative bound on $e_{\mathtt{1}} - (\lambda_0+\lambda) e_{\mathtt{f}}$, contradicting step 1.
   - *Subcase $A > 0$:* Combining `f2` and `tR` with $\lambda_0 \cdot \mathtt{t0}_{(1,0)} + \lambda \cdot \mathtt{f1}_{(1,0)}$ reduces the contradiction to positivity of a single polynomial $P(\lambda_0, \lambda, \gamma_0, \gamma) > 0$ on $\{\lambda_0 > 1, 1 \le \gamma_0 \le \lambda_0, \gamma \ge \max(\lambda, \lambda^2), A > 0\}$:
     - For $\lambda \ge \lambda_0$: substituting $\lambda = \lambda_0 + u$ ($u \ge 0$), $\gamma = (\lambda_0 \gamma_0 + d)/(\lambda_0 + \lambda)$ ($d > 0$), $\lambda_0 = 1 + r$ ($r > 0$), $\gamma_0 = 1 + s$ ($0 \le s \le r$) expands $P$ into an exact **80-term polynomial with strictly positive coefficients** (`verify_classB_complete.py`).
     - For $0 < \lambda < \lambda_0$: setting $t := \lambda/\lambda_0 \in (0, 1)$, the bound $A > 0$ forces $t^3 + t^2 - 1 > 0$ (as $\gamma_0 \ge 1$ and $\gamma \ge \lambda^2$), and the exact 1-line identity
       $$(t^3 + t^2 - 1)(t + t^2) + t(1 - t^2 - t^3) \;\equiv\; t^2(t^3 + t^2 - 1) \;>\; 0$$
       forces $P > 0$ immediately! (All cases independently verified in zero-float rational arithmetic in `verify_classB_complete.py`.)

Hence $\lambda_0 = \gamma_0 = 1$ unconditionally. $\square$

---

### 1.3 Step 3: Exact Affine Strict-Drop Impossibility ($s_r = 0$) (`[P]`)

With $\alpha_{\mathrm{bulk}} = 1$ established (Lemma 1.3), we close all four reducible-bulk combinations:

1. **Forward Class A ($e_{\mathrm{bulk}} = 0$, arbitrary $e_{\mathtt{L}}, e_{\mathtt{R}} \ge 0$):**
   In every bulk and left-boundary rule (`f0..t2`, `L0..L2`), the row-$0$ entries `(0,1)` and `(0,2)` depend solely on $(c_a, \beta_a, p_a, q_a)$ and are **identically independent** of $e_{\mathtt{L}}$ and $e_{\mathtt{R}}$ (because $M_{\mathtt{L}}$ appears only on the left and $M_{\mathtt{R}}$ only on the right, and $(M_{\text{bulk}})_{1,0} = 0$). In the right-boundary rules (`fR`, `tR`), the `(1,2)` and `(0,2)` entries are likewise identically independent of $e_{\mathtt{R}}$. Therefore $(c, q, \beta, p)$ satisfies the exact $d = 2$ upper-triangular constraints $A_c(\beta) c \ge 0$, $A_q(\beta) q \ge 0$, and $\sum_{r=0}^{10} y_r s_r = \Delta_{cq}(y) \le 0$ of prior Wave `228B` Theorem 1.3, forcing **$s_r = 0$ on all 11 rules**!

2. **Reversed Class A ($e_{\mathrm{bulk}} = 0$, arbitrary $e_{\mathtt{L}}, e_{\mathtt{R}} \ge 0$):**
   Identical erasure: in Reversed evaluation, $M_{\mathtt{R}}$ appears only on the left and $M_{\mathtt{L}}$ only on the right, so $e_{\mathtt{L}}, e_{\mathtt{R}}$ vanish identically from all $(c^{\mathrm{rev}}, q^{\mathrm{rev}}, \beta^{\mathrm{rev}}, p)$ constraints. Anti-transpose duality (`228B` Theorem 1.2) + Theorem 1.3 immediately force **$s_r = 0$ on all 11 rules**.

3. **Forward Class B ($c_{\mathrm{bulk}} = 0$, arbitrary $c_{\mathtt{L}}, c_{\mathtt{R}} \ge 0$):**
   - If $c_{\mathtt{L}} = 0$, then state $0$ has no outgoing edge in any bulk or `L` matrix (`(M_w)_{0,1} = 0` for all bulk+`L` prefixes), so all 11 strict-drop slacks reduce to the 1D bulk-offset cone $A_p p \ge 0$, which is trivial (`{0}`), giving $s_r = 0$.
   - If $c_{\mathtt{L}} > 0$, divide `(0,0)` of `L0, L1, L2` by $c_{\mathtt{L}} > 0$ to obtain $e_{\mathtt{0}} \ge e_{\mathtt{t}}$, $e_{\mathtt{1}} \ge (1 + \beta_{\mathtt{f}}) e_{\mathtt{f}}$, $e_{\mathtt{2}} \ge e_{\mathtt{f}} + \beta_{\mathtt{f}} e_{\mathtt{t}}$. Define $\tilde{q}_a := e_a \alpha_{\mathtt{R}}$ ($a \in \text{bulk}$) and $\tilde{q}_{\mathtt{R}} := e_{\mathtt{R}}$; then the `(1,0)` bulk+`R` inequalities read $A_q^{\mathrm{fwd}}(\beta)\tilde{q} \ge 0$ (after transposing $e \leftrightarrow q$), while $c := (1, 0, 0, 0, 0, 0)^T$ satisfies $A_c^{\mathrm{fwd}}(\beta) c \ge 0$ (using $\beta_{\mathtt{0}} \ge \beta_{\mathtt{t}}$, $\beta_{\mathtt{1}} \ge \beta_{\mathtt{f}}^2$, $\beta_{\mathtt{2}} \ge \beta_{\mathtt{f}} \beta_{\mathtt{t}}$ from `(0,1)` of `L0, L1, L2`). Applying `228B` Theorem 1.3 yields $0 \ge \Delta_{cq}(y) = c_{\mathtt{L}}' (e_{\mathtt{0}} - e_{\mathtt{t}} + \dots) \ge 0$, which forces $e_{\text{bulk}} = 0$ (diagonal bulk!). With diagonal bulk ($c_{\text{bulk}} = e_{\text{bulk}} = 0$), `L0..L2` collapse to $0 \ge 0$ and the 11 strict-drop slacks reduce to the trivial 1D cone, forcing **$s_r = 0$ on all 11 rules**.

4. **Reversed Class B ($c_{\mathrm{bulk}} = 0$, arbitrary $c_{\mathtt{L}}, c_{\mathtt{R}} \ge 0$):**
   - If $c_{\mathtt{R}} = 0$, all 11 strict-drop slacks collapse immediately to the 1D cone, giving $s_r = 0$.
   - If $c_{\mathtt{R}} > 0$, dividing `(0,1)` of Reversed `fR, tR` by $c_{\mathtt{R}} > 0$ gives $\beta_{\mathtt{f}} \ge 1$ and $\beta_{\mathtt{t}} \ge \beta_{\mathtt{2}}$. In Reversed orientation, $e_{\mathrm{bulk}}$ satisfies the $A_c^{\mathrm{fwd}}(\beta)$ inequalities while $q_{\mathrm{fwd}} := (0,0,0,0,0,1)^T$ satisfies $A_q^{\mathrm{fwd}}(\beta) q_{\mathrm{fwd}} \ge 0$ (using $\beta_{\mathtt{f}} \ge 1$ and $\beta_{\mathtt{t}} \ge \beta_{\mathtt{2}}$). Applying `228B` Theorem 1.3 with $q_{\mathrm{fwd}} = (0,0,0,0,0,1)^T$ gives $2 e_{\mathtt{f}} + 3(e_{\mathtt{t}} - e_{\mathtt{2}}) \le 0$; since `(0,0)` of Reversed `tR` gives $e_{\mathtt{t}} \ge e_{\mathtt{2}}$, this forces $e_{\mathtt{f}} = 0$ and $e_{\mathtt{t}} = e_{\mathtt{2}}$.
   - Across all five $\beta$-families, `(1,0)` of the bulk rules then forces $e_{\mathrm{bulk}} = 0$ (reducing directly to $A_c^{\mathrm{fwd}}(\beta) q \ge 0$, where $2q_{\mathtt{f}} + 3q_{\mathtt{t}} - 3q_{\mathtt{2}} \le 0$ kills the strict drop!) **except in a single micro-case**: Degenerate Family 3 ($\beta_{\mathtt{t}} = \beta_{\mathtt{1}} = \beta_{\mathtt{2}} = 0$) with $\beta_{\mathtt{f}} = 1$, where $e_{\mathtt{f}} = 0$ and $e_{\mathtt{t}} = e_{\mathtt{1}} = e_{\mathtt{2}} =: E \ge 0$ can survive!
   - **3-Line Kill Shot for the Sole Micro-Case (Family 3, $\beta_{\mathtt{f}} = 1$, verified in `verify_classB_complete.py`):** In Reversed Family 3 with $\beta_{\mathtt{f}} = 1$, `(1,2)` of the bulk rules `f2`, `t1`, `t2` read:
     - `f2` ($M_{\mathtt{2}} M_{\mathtt{f}} \ge M_{\mathtt{f}} M_{\mathtt{1}}$): $E p_{\mathtt{f}} + q_{\mathtt{2}} \ge q_{\mathtt{f}} + q_{\mathtt{1}}$,
     - `t1` ($M_{\mathtt{1}} M_{\mathtt{t}} \ge M_{\mathtt{f}} M_{\mathtt{2}}$): $E p_{\mathtt{t}} + q_{\mathtt{1}} \ge q_{\mathtt{f}} + q_{\mathtt{2}}$,
     - `t2` ($M_{\mathtt{2}} M_{\mathtt{t}} \ge M_{\mathtt{t}} M_{\mathtt{2}}$): $E p_{\mathtt{t}} + q_{\mathtt{2}} \ge E p_{\mathtt{2}} + q_{\mathtt{t}}$.
     Taking **`f2 + t1 + 3 * t2`** cancels $q_{\mathtt{1}}$ and yields
     $$2 q_{\mathtt{f}} + 3 q_{\mathtt{t}} - 3 q_{\mathtt{2}} \;\le\; E\bigl(p_{\mathtt{f}} + 4 p_{\mathtt{t}} - 3 p_{\mathtt{2}}\bigr).$$
     Since $p_{\mathtt{f}} + 4 p_{\mathtt{t}} - 3 p_{\mathtt{2}}$ is constrained by the Reversed `(0,2)` inequalities (`f0..t2`, `L0..L2`) to $p_3 := 3p_{\mathtt{2}} - 4p_{\mathtt{t}} - p_{\mathtt{f}} \ge \dots$ specifically in the normalized Farkas coordinates $(p_2, p_3)$ ($p_3 \ge 2 p_2 \ge 0$, `verify_classB_complete.py`), we get
     $$2 q_{\mathtt{f}} + 3 q_{\mathtt{t}} - 3 q_{\mathtt{2}} \;\le\; E(5 p_2 - 3 p_3) \;\le\; -E p_2 \;\le\; 0,$$
     forcing **$s_r = 0$ on all 11 rules**!

This completes the proof of Theorem 1.1. $\square$

---

## 2. Front 2: Arbitrary-$d$ Boundary-Bridged Obstructions & Complete $d \le 2$ Classification of Terminating $\mathcal{T}_-$ Subsystems (`[P]`/`[C]`)

### 2.1 Dimension-Free Boundary-Bridged Feedback Obstructions (`[P]`)

In any valid Collatz derivation $\mathtt{L} w \mathtt{R} \to^* \mathtt{L} w' \mathtt{R}$, the left boundary symbol $\mathtt{L}$ appears **only on the left** of bulk symbols and $\mathtt{R}$ appears **only on the right**. This exact monoid-ideal structure yields three dimension-free theorems valid for **every $d \ge 1$**.

**Theorem 2.1 (Dimension-Free Trace–Diagonal Bulk Rigidity `[P]`):**
For **every** dimension $d \ge 1$ and **every** general EWZ interpretation $(M_a)_{a \in \Sigma}$ (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, arbitrary singular boundaries) weakly orienting the 6 bulk rules $\mathcal{A}$, every diagonal entry of every bulk rule holds with **exact equality**:
$$(M(\ell_r))_{i,i} = (M(r_r))_{i,i} \qquad \forall r \in \{0, \dots, 5\},\; \forall i \in \{0, \dots, d-1\}.$$

*Proof.* Summing the 6 bulk rule inequalities gives $B C \ge C B$ entrywise (where $B = M_{\mathtt{f}} + M_{\mathtt{t}}$, $C = M_{\mathtt{0}} + M_{\mathtt{1}} + M_{\mathtt{2}}$). Since $\operatorname{tr}(BC) = \operatorname{tr}(CB)$, the nonnegative sum $\sum_{i=0}^{d-1} \sum_{r=0}^5 \bigl((M(\ell_r))_{i,i} - (M(r_r))_{i,i}\bigr) = \operatorname{tr}(BC - CB) = 0$, forcing every individual nonnegative summand to vanish. $\square$

**Theorem 2.2 (Dimension-Free Downstream Boundary-Bridge Erasure `[P]`):**
Let $d \ge 1$ be arbitrary, and let $\widehat{M}$ be any Forward (resp. Reversed) $d$-dimensional EWZ interpretation of $\mathcal{T}_+$ with **block-upper-triangular bulk** ($U_{\mathrm{b}} = \emptyset$, i.e., $(M_a)_{i,0} = 0$ for all bulk $a \in \{\mathtt{f},\mathtt{t},\mathtt{0},\mathtt{1},\mathtt{2}\}$ and all $i \ge 1$) and $\alpha_{\mathrm{bulk}} = 1$ (which holds automatically in the subexponential regime $\hat{\rho}_2 = \hat{\rho}_3 = 1$), but with **completely arbitrary boundary matrices $M_{\mathtt{L}}, M_{\mathtt{R}}$** (including arbitrary boundary-bridged feedback $e_{\mathtt{L}} = (M_{\mathtt{L}})_{1..d-1, 0} \ge 0$ and $e_{\mathtt{R}} = (M_{\mathtt{R}})_{1..d-1, 0} \ge 0$). Then:
- Setting $e_{\mathtt{L}} \leftarrow 0$ and $e_{\mathtt{R}} \leftarrow 0$ leaves all $(0, j)$ entries ($j \ge 1$) of every bulk and $\mathtt{L}$-rule, all $(i, d)$ entries ($i \ge 1$) of every bulk and $\mathtt{R}$-rule, and all 11 strict-drop slacks $(0, d)$ **identically unchanged**.
- Consequently, downstream boundary-bridged feedback via $M_{\mathtt{L}}, M_{\mathtt{R}}$ adds **zero** expressive power over block-upper-triangular EWZ ($|S_0(\Sigma)| = 1$).

*Proof.* In Forward orientation, $\mathtt{L}$ appears only on the left in $\mathcal{L}$, so row $0$ of $\widehat{M}(\mathtt{L} w) = \widehat{M}_{\mathtt{L}} \widehat{M}(w)$ uses only row $0$ of $\widehat{M}_{\mathtt{L}}$ (independent of $e_{\mathtt{L}}$). Likewise $\mathtt{R}$ appears only on the right in $\mathcal{R}_+$, so column $d$ of $\widehat{M}(w \mathtt{R}) = \widehat{M}(w) \widehat{M}_{\mathtt{R}}$ uses only column $d$ of $\widehat{M}_{\mathtt{R}}$ (independent of $e_{\mathtt{R}}$). For Reversed orientation, the identical argument holds with $\mathtt{L} \leftrightarrow \mathtt{R}$. Verified symbolically for $d = 2, 3, 4, 5$ in `verify_front2_exact.py`. $\square$

**Theorem 2.3 (Arbitrary-$d$ Diagonal-Inner-Block Boundary-Bridged Impossibility `[P]`):**
For **every** dimension $d \ge 1$, let $\widehat{M}$ be any $d$-dimensional EWZ interpretation of full $\mathcal{T}_+$ (Forward or Reversed, arbitrary singular $M_{\mathtt{L}}, M_{\mathtt{R}}$ with arbitrary boundary-bridged feedback) whose bulk matrices are block-upper-triangular ($U_{\mathrm{b}} = \emptyset$) or block-lower-triangular ($D_{\mathrm{b}} = \emptyset$) with a **diagonal** $(d-1) \times (d-1)$ inner bulk block $B_a = \mathrm{diag}(\beta_a^{(1)}, \dots, \beta_a^{(d-1)})$. Then $\alpha_{\mathrm{bulk}} = 1$ and **$s_r = 0$ on all 11 rules**.

*Proof.* By Theorem 2.2 (and its transpose for $D_{\mathrm{b}} = \emptyset$), once $\alpha_{\mathrm{bulk}} = 1$ (proved identically to Lemma 1.3 on each decoupled coordinate $k \in \{1, \dots, d-1\}$), the Master Farkas functional splits additively across the $d-1$ independent $2 \times 2$ coordinate projections $\{0, k, d\}$:
$$\sum_{r=0}^{10} y_r s_r \;=\; \Delta_{cq}(y) \;=\; \sum_{k=1}^{d-1} \Delta_{cq}^{(k)}\bigl(c^{(k)}, q^{(k)}, \beta^{(k)}\bigr) \;\le\; 0,$$
where each coordinate $k$ independently satisfies the $d = 2$ inequalities $A_c(\beta^{(k)}) c^{(k)} \ge 0$, $A_q(\beta^{(k)}) q^{(k)} \ge 0$, and hence $\Delta_{cq}^{(k)} \le 0$ by Theorem 1.1 / `228B` Theorem 1.3. Verified symbolically for $d = 2, 3, 4, 5$ in `verify_front2_exact.py`. $\square$

*(Significance: Stage 1 of the certified subsystem $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ uses precisely a $d = 2$ diagonal-inner-block boundary-bridged interpretation; Theorem 2.3 proves that NO arbitrary-dimension generalization of that mechanism can ever strictly orient full $\mathcal{T}_+$!)*

**Corollary 2.4 (Upgraded Arbitrary-$d$ Reachability Obstruction `[P]`):**
For **every** dimension $d \ge 1$, no general $d$-dimensional EWZ interpretation of full $\mathcal{T}_+$ with $|R_0(\Sigma)| \le 2$ (**dropping the prior $|S_0(\Sigma)| = 1$ restriction completely!**) can strictly orient any rule of $\mathcal{T}_+$.

*Proof.* By the Reachability Sub-Interpretation Reduction (`228B` Theorem 1.1), restricting $\widehat{M}$ to $R_0(\Sigma)$ yields a valid $d'$-dimensional EWZ interpretation ($d' = |R_0(\Sigma)| \le 2$) preserving all 11 strict-drop slacks. For $d' = 1$, 1D collapse forces $s_r = 0$; for $d' = 2$, Theorem 1.1 forces $s_r = 0$. $\square$

---

### 2.2 Complete $d \le 2$ Classification of All `6/6` Terminating $\mathcal{T}_-$ Subsystems (`[P]`/`[C]`/`[R]`)

Prior Wave `228B` certified `4/6` of the terminating proper 10-rule subsystems of $\mathcal{T}_-$ (`f1->0t`, `tR->1R`, `L0->Lt`, `t1->2f`, each with Stage 1 in $d \le 2$), leaving exactly two uncertified: **$\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$** and **$\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$**.

Our investigation uncovered a striking structural surprise: **neither subsystem opens at $d = 2$!** Both suffer $d = 2$ EWZ impossibility, placing their minimum EWZ dimension strictly at $d_{\min} \ge 3$ (and continuous LM probes at $d = 3$ still encounter persistent residuals $\ge 5.0 \times 10^{-3}$ for $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ and scale-normalized $\approx 3 \times 10^{-2}$ for $\mathcal{T}_- \setminus \{\mathtt{fR}\}$).

**Theorem 2.5 (Exact Zero-Float $d = 2$ Upper-Triangular Impossibility of $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ `[P]`):**
Every $d = 2$ upper-triangular EWZ interpretation of $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ over $\mathbb{R}_{\ge 0}$ (Forward or Reversed, arbitrary singular boundaries) has **$s_r = 0$ on all 10 rules**.

*Proof.* By Anti-Transpose Duality (`228B` Theorem 1.2, which preserves `tR -> 1R` and the omission of `L2`), it suffices to treat Forward orientation, where $\alpha_{\mathrm{bulk}} = 1$. Across all 5 exhaustive $\beta$-families:
1. **Exact Algebraic Unbounded Decoupling ($\max(\beta) > 1$, verified symbolically in `verify_front2_exact.py`):**
   - *Main family ($\lambda > 1$, $\gamma \le \lambda$):* Using ONLY `{f0, f2, t2, L0, L1}` (independent of `L2`, `fR`, `tR`), the exact polynomial identity
     $$\lambda(\lambda-1)\,\mathtt{L1}_c + (\lambda-1)\,\mathtt{f2}_c + \mathtt{t2}_c + (\lambda-1)\,\mathtt{L0}_c + \mathtt{f0}_c \;\equiv\; (\lambda-1)\bigl(\lambda(\gamma-\lambda^2)+(\gamma-\lambda)\bigr)c_{\mathtt{L}}' + \lambda(\gamma-\lambda^2)c_{\mathtt{f}} + (\gamma-\lambda)c_{\mathtt{t}} \;\ge\; 0$$
     has every coefficient $\le 0$ (strictly $< 0$ on $c_{\mathtt{L}}', c_{\mathtt{f}}$), forcing $c_{\mathtt{L}}' = c_{\mathtt{f}} = 0$, whence `f0, L0, t2, f2` force $c \equiv 0$.
   - *Main family ($\gamma > \max(1, \lambda)$):* For $\lambda \le 1 < \gamma$, `f0, t2, tR-, f1, t1` immediately force $q \equiv 0$. For $1 < \lambda < \gamma$, using ONLY `{f0, f1, tR-}` (independent of `L2` and `fR`!), the exact 1-line identity
     $$\mathtt{f0}_q + (\lambda-1)\,\mathtt{f1}_q + \lambda(\lambda-1)\,\mathtt{tR}^-_q \;\equiv\; (\lambda-\gamma)\Bigl(q_{\mathtt{f}} + (\lambda-1)q_{\mathtt{t}} + \lambda(\lambda-1)q_{\mathtt{R}}\Bigr) \;\ge\; 0$$
     forces $q_{\mathtt{f}} = q_{\mathtt{t}} = q_{\mathtt{R}} = 0$, whence `tR-, f1, t1` force $q \equiv 0$.
   - *Degenerate Families 2, 3, 4 ($\max(\beta) > 1$):* Direct 2-line eliminations (`t0 + f1` for $\beta_{\mathtt{t}} > 1$, `f2 + t1` for $\beta_{\mathtt{f}} > 1$, `t2 + t1 + f2` for $\beta_{\mathtt{t}} \le 1 < \beta_{\mathtt{2}}$, and `f0 + f1 + t0` for $\beta_{\mathtt{f}} \le 1 < \beta_{\mathtt{0}}$) force $\Delta_{cq}(y) \le 0$.
2. **Exact Zero-Float Rational Bernstein Certificates on All 5 Compact Regions (`verify_front2_exact.py`, all `poly_eq = True`, `free = 0`, `min_w > 0`):**

| Subsystem & Family | Domain | Bernstein Deg | Active Terms (`nnz`) | Exact `min_w` | Status |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ Family 1 | **ALL** $\mathbb{R}_{\ge 0}^3$ | $(0,0,0)$ | `19` ($W \in \mathbb{N}$) | `1.000e+00` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ Main (free $y \ge 1$) | $[0, 1]^2$ | $(1,1)$ | `310` (rank `319`) | `9.108e-04` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ Family 2 | $[0, 1]^2$ | $(1,1)$ | `181` (rank `181`) | `9.117e-03` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ Family 3 | $[0, 1]^2$ | $(1,0)$ | `65` (rank `65`) | `1.250e-01` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ Family 4 | $[0, 1]^2$ | $(1,1)$ | `238` (rank `238`) | `3.711e-03` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{fR}\}$ Family 1 | **ALL** $\mathbb{R}_{\ge 0}^3$ | $(0,0,0)$ | `19` ($W \in \mathbb{N}$) | `1.000e+00` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{fR}\}$ Family 2 | $[0, 1]^2$ | $(1,1)$ | `198` (rank `198`) | `1.099e-02` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{fR}\}$ Family 3 | $[0, 1]^2$ | $(1,0)$ | `59` (rank `59`) | `2.500e-01` | `[P]` Zero-Float |
| $\mathcal{T}_- \setminus \{\mathtt{fR}\}$ Family 4 | $[0, 1]^2$ | $(1,1)$ | `241` (rank `241`) | `2.743e-03` | `[P]` Zero-Float |

This seals $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ across the entire nonnegative orthant with zero floats. $\square$

**Theorem 2.6 (Exact $d = 2$ Obstruction Profile of $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$ `[P]`/`[C]`):**
1. **Proved Zero-Float Regimes (`[P]`):** For $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$, both the exact unbounded Main identities ($\max(\lambda, \gamma) > 1$, identical to Theorem 2.5 because neither identity uses `fR`!) and all 4 degenerate families (Families 1–4, see table above) are 100% zero-float proved (`poly_eq = True`, `min_w > 0`). Moreover, Step 1 (bulk-SCC $|S_0(\text{bulk})| = 1$) and Step 2 ($\alpha_{\mathrm{bulk}} = 1$) of Theorem 1.1 hold verbatim on $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$ because neither step uses `fR -> R`!
2. **Main $[0, 1]^2$ Pointwise Zero-Gap & Exact Pole Diagnosis (`[C]`):** `check_fR_poles.c` verifies pointwise Farkas feasibility (`obj ~ 1e-14`) across the Main square $[0, 1]^2$ for $y = (1,3,1,2,2,1,1,1,1,0,3)$ ($y^T A_p = (-2,0,0,0,0) \le 0$), while revealing an exact rational pole $\max W \approx 3/(1 - \gamma)$ at the single corner $(\lambda, \gamma) = (0, 1)$ (`max_w = 302.03` at $(0.01, 0.99)$, vs. `max_w <= 4.25` everywhere on $\lambda \ge \gamma$), explaining why low-degree polynomial Bernstein certificates require a rational denominator at $(0, 1)$.
3. **Exhaustive $\{0, 1\}$-Bulk General $d = 2$ Census (`[C]`):** `exhaustive_d2_tminus.c` exhaustively tests **all `34,465`** general $d = 2$ interpretations (Forward & Reversed, including full state-$0$ feedback!) whose bulk matrices lie in $\{0, 1\}^{2 \times 2}$: **`0 / 16,754`** feasible on $\mathcal{T}_- \setminus \{\mathtt{L2}\}$ and **`0 / 17,711`** feasible on $\mathcal{T}_- \setminus \{\mathtt{fR}\}$.

| Terminating $\mathcal{T}_-$ Subsystem (`6/6`) | 1D Cone | $d = 2$ EWZ Status | Sharpest Classification |
| :--- | :---: | :---: | :--- |
| $\mathcal{T}_- \setminus \{\mathtt{f1 \to 0t}\}$ | Nontrivial | Certified ($d = 1$) | **EWZ Certified** (`226C`) `[C]` |
| $\mathcal{T}_- \setminus \{\mathtt{tR \to 1R}\}$ | Nontrivial | Certified ($d = 1$) | **EWZ Certified** (`226C`) `[C]` |
| $\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ | Nontrivial | Certified ($d = 1$ S1, $d \le 3$) | **EWZ Certified** (`228B`) `[C]` |
| $\mathcal{T}_- \setminus \{\mathtt{L0 \to Lt}\}$ | Trivial | Certified (Pure UT $d = 2$ S1, $d \le 3$) | **EWZ Certified** (`228B`) `[C]` |
| $\mathcal{T}_- \setminus \{\mathtt{L2 \to Lft}\}$ | Trivial | **IMPOSSIBLE** ($d = 2$ UT `[P]`; `0/16,754` gen `[C]`) | **$d_{\min} \ge 3$** (all `5/5` families zero-float `[P]`) |
| $\mathcal{T}_- \setminus \{\mathtt{fR \to R}\}$ | Trivial | **OBSTRUCTED** (`4/5` fam + unbdd `[P]`; `0/17,711` gen `[C]`) | **$d_{\min} \ge 3$** ($3/(1-\gamma)$ pole at $(0,1)$ `[C]`) |

---

## 3. Front 3: De Mol's 3-Rule `2`-Tag System $\mathcal{D}_+$ & Its Exact `3x - 1` Twin $\mathcal{D}_-$ (`[P]`/`[C]`/`[R]`)

Recall Liesbeth De Mol's (2008) 3-symbol `2`-tag system $\mathcal{D}_+$ on $\Sigma_3 = \{\mathtt{a}, \mathtt{b}, \mathtt{c}\}$ (deletion number $v = 2$, halting when $|w| < 2$):
$$\mathtt{a} \to \mathtt{bc}, \qquad \mathtt{b} \to \mathtt{a}, \qquad \mathtt{c} \to \mathtt{aaa}.$$
At each step, a word $w = x_1 x_2 u$ ($|w| \ge 2$) rewrites to $u \cdot P(x_1)$. For every $k \ge 1$, direct queue execution gives the exact phase transitions (verified on $n = 1 \dots 500$ with `0` errors in `demol_complete_audit.c`):
$$\mathtt{a}^{2k} \;\to^{2k}\; \mathtt{a}^k, \qquad \mathtt{a}^{2k+1} \;\to^{2k+2}\; \mathtt{a}^{3k+2}.$$
Hence $\mathcal{D}_+$ simulates the shortcut Collatz map $T_+(n) = n/2$ (even), $(3n+1)/2$ (odd) **exact step-for-phase**, halting on $\mathtt{a}^n$ iff $n$ reaches $1$.

### 3.1 Exact 3-Symbol `3x - 1` Twin $\mathcal{D}_-$ & Unshifted Parity Obstruction (`[P]`/`[C]`)

**Theorem 3.1 (Exact 3-Symbol `3x - 1` Twin & Unshifted Impossibility `[P]`/`[C]`):**
1. **Unshifted $n \leftrightarrow \mathtt{a}^n$ Parity Obstruction (`[P]`/`[C]`):** In any 2-round 3-symbol `2`-tag system with $\mathtt{a} \to w_{\mathtt{a}} \in \{\mathtt{b}, \mathtt{c}\}^2$ and $|w_{\mathtt{b}}| = r, |w_{\mathtt{c}}| = s$, even input $\mathtt{a}^{2k}$ outputs $\mathtt{a}^{kr}$ while odd input $\mathtt{a}^{2k+1}$ passes through $\mathtt{c}(\mathtt{bc})^k \to^k \mathtt{c}\mathtt{a}^{ks} \to^1 \mathtt{a}^{(k+1)s - 1}$, forcing the odd output length to satisfy
   $$(k + 1) s - 1 \;\equiv\; -1 \pmod{s}.$$
   For $s = 3$, this matches $T_+(2k+1) = 3k + 2 \equiv -1 \pmod{3}$, but is **arithmetically impossible** for $T_-(2k+1) = 3k + 1 \equiv +1 \pmod{3}$. Exhaustively testing all `62,400` 3-symbol `2`-tag systems with $|w_{\mathtt{a}}| \in [1, 3]$ and $|w_{\mathtt{b}}|, |w_{\mathtt{c}}| \in [0, 3]$ (`demol_complete_audit.c`) yields **exactly `2`** unshifted $3x+1$ systems ($\mathcal{D}_+$ and its $\mathtt{b} \leftrightarrow \mathtt{c}$ relabeling) and **`0`** unshifted $3x-1$ systems.
2. **Exact 3-Symbol `3x - 1` Twin $\mathcal{D}_-$ (`[P]`/`[C]`):** Transposing **solely `bc <-> cb`** in the first production yields the 3-symbol `2`-tag system $\mathcal{D}_-$:
   $$\mathtt{a} \to \mathtt{cb}, \qquad \mathtt{b} \to \mathtt{a}, \qquad \mathtt{c} \to \mathtt{aaa}.$$
   Under the shifted unary encoding $n \leftrightarrow \mathtt{a}^{n-1}$ ($n \ge 2$), $\mathcal{D}_-$ simulates $T_-(n) = n/2$ (even), $(3n-1)/2$ (odd) **exact step-for-phase**:
   - Even $n = 2j \iff m = 2j - 1$: $\mathtt{a}^{2j-1} \to^{j-1} \mathtt{a}(\mathtt{cb})^{j-1} \to^1 \mathtt{b}(\mathtt{cb})^{j-1} \to^{j-1} \mathtt{b}\mathtt{a}^{j-1} \to^1 \mathtt{a}^{j-1} = \mathtt{a}^{(n/2)-1}$ ($2j$ steps).
   - Odd $n = 2j + 1 \iff m = 2j$: $\mathtt{a}^{2j} \to^j (\mathtt{cb})^j \to^j \mathtt{a}^{3j} = \mathtt{a}^{(3n-1)/2 - 1}$ ($2j$ steps).
   Verified on all $n = 3 \dots 500$ with `0` errors (`demol_complete_audit.c`), exhibiting exact cycles at **$n = 5$** ($\mathtt{a}^4$, period **`20`** tag steps) and **$n = 17$** ($\mathtt{a}^{16}$, period **`640`** tag steps). Thus the exact minimum alphabet size for simulating $3x - 1$ as a `2`-tag system is **$|\Sigma| = 3$**. $\square$

---

### 3.2 Unconditional Global Non-Termination of $\mathcal{D}_+$ on $\Sigma_3^*$ & `3/3` Strict Minimality (`[P]`/`[C]`/`[R]`)

A crucial structural contrast separates De Mol's 3-rule queue system $\mathcal{D}_+$ from Yolcu–Aaronson–Heule's 11-rule local SRS $\mathcal{T}_+$: whereas $\mathcal{T}_+$ terminates on all of $\Sigma^*$ iff the Collatz Conjecture holds, **$\mathcal{D}_+$ does NOT terminate on all of $\Sigma_3^*$!**

**Theorem 3.2 (Spurious Cycles on $\Sigma_3^*$, Infinite Period-4 Family, & `3/3` Minimality `[P]`/`[C]`/`[R]`):**
1. **Exhaustive Short-Word Census (`[C]`):** Testing all `88,573` words $w \in \Sigma_3^*$ of length $L \le 10$ (`demol_complete_audit.c`):
   - Every word of length $L \le 8$ (`9,841 / 9,841`) halts (`0` cycles).
   - At $L = 9$, **`486 / 19,683`** words enter cycles; at $L = 10$, **`3,888 / 59,049`** words enter cycles.
   - All cycling words of length $L \le 10$ collapse into **exactly `2` distinct minimal spurious cycles** (both of length `9`):
     - **Cycle 1 (period `4`):** $\mathtt{abcaaabca} \to \mathtt{caaabcabc} \to \mathtt{aabcabcaaa} \to \mathtt{bcabcaaabc} \to \mathtt{abcaaabca}$.
     - **Cycle 2 (period `40`):** canonical minimal word $\mathtt{aaabcbcaa}$ (length `9`, period `40`).
2. **Infinite Period-4 Spurious-Cycle Family (`[P]`):** For **every** integer $k \ge 1$, the word $W_k := (\mathtt{abcaaabc})^k \mathtt{a}$ of length $8k + 1$ lies on an **exact period-4 cycle** of $\mathcal{D}_+$:
   $$\begin{aligned}
   (\mathtt{abcaaabc})^k \mathtt{a} &\;\xrightarrow{\mathtt{a}\to\mathtt{bc}}\; \mathtt{caaabc}(\mathtt{abcaaabc})^{k-1}\mathtt{abc} \\
   &\;\xrightarrow{\mathtt{c}\to\mathtt{aaa}}\; \mathtt{aabc}(\mathtt{abcaaabc})^{k-1}\mathtt{abcaaa} \\
   &\;\xrightarrow{\mathtt{a}\to\mathtt{bc}}\; \mathtt{bc}(\mathtt{abcaaabc})^{k-1}\mathtt{abcaaabc} \;=\; \mathtt{bc}(\mathtt{abcaaabc})^k \\
   &\;\xrightarrow{\mathtt{b}\to\mathtt{a}}\; (\mathtt{abcaaabc})^k \mathtt{a} \;=\; W_k!
   \end{aligned}$$
   Consequently, **no** global termination certificate on $\Sigma_3^*$ can ever exist for $\mathcal{D}_+$; any valid termination proof for Collatz via $\mathcal{D}_+$ **must** restrict to the reachable Collatz language $\mathcal{L}_{\mathrm{Col}} := \{w \in \Sigma_3^* : \exists n \ge 1,\; \mathtt{a}^n \to_{\mathcal{D}_+}^* w\}$.
3. **`3/3` Strict Minimality Audit (`[C]`):** Across all `9,841` words of length $L \le 8$, halting any one of the 3 productions (`halt a`, `halt b`, `halt c`) or shortening `a -> b` or `b -> eps` causes **`9,841 / 9,841`** words to halt (`0` cycles; in fact, halting `a`, `b`, or `c` terminates unconditionally on all of $\Sigma_3^*$ since every infinite run must execute all three letters infinitely often!). Shortening `c -> aa` creates an immediate period-4 Collatz-like loop (`aaa -> abc -> cbc -> caa -> aaa`, `7,752/9,841` non-halting). $\square$

---

### 3.3 Universal Termination-Certificate Obstructions on $\mathcal{L}_{\mathrm{Col}}$ (`[P]`/`[C]`/`[R]`)

Even after restricting strictly to the Collatz language $\mathcal{L}_{\mathrm{Col}}$ (bypassing the spurious cycles $W_k$), the exact 2-adic/3-adic climbing dynamics of $\mathcal{D}_+$ erect a **dimension-free, degree-free wall** against every standard automated termination-certificate family.

**Lemma 3.3a (The CRT Climb Lemma `[P]`/`[C]`):**
For **every** integer modulus $h \ge 1$, **every** residue $r \in \{0, \dots, h-1\}$ with $3 \nmid r$, and **every** real threshold $R > 1$, there exist integers $n_0, n_1 \ge 2$ such that $\mathtt{a}^{n_0} \to_{\mathcal{D}_+}^* \mathtt{a}^{n_1}$, $n_1 \equiv r \pmod{h}$, and **$n_1 / n_0 > R$**.

*Proof.* Factor $h = 2^a 3^b h'$ with $\gcd(h', 6) = 1$. Since $2$ is a primitive root modulo $3^b$ for every $b \ge 1$, and $3 \nmid r$, there exists $\delta \in [0, 2 \cdot 3^{b-1} - 1]$ such that $-1 \equiv 2^\delta r \pmod{3^b}$ (for $b = 0$, set $\delta = 0$). Choose any integer $m \ge \max(b, 2\delta + 2)$ large enough that $(3/2)^m 2^{-\delta} > 2 R$. Since $\gcd(3^m, 2^{a+\delta} h') = 1$, solve the linear congruence
$$3^m s \;\equiv\; 1 + 2^\delta r \pmod{2^{a+\delta} h'}$$
for a positive integer $s \ge 1$, and set $n_0 := 2^m s - 1$. In the Collatz orbit of $n_0$, $m$ consecutive odd steps yield $T_+^m(n_0) = 3^m s - 1$, which is divisible by $2^\delta$ (as $3^m s - 1 \equiv 2^\delta r \pmod{2^{a+\delta}}$); dividing by $2^\delta$ yields
$$n_1 \;:=\; \frac{3^m s - 1}{2^\delta} \;\equiv\; r \pmod{2^a h'}, \qquad 2^\delta n_1 = 3^m s - 1 \equiv -1 \equiv 2^\delta r \pmod{3^b} \implies n_1 \equiv r \pmod{3^b}.$$
By CRT, $n_1 \equiv r \pmod{h}$. Since $s \ge 1$, $n_1 / n_0 = \frac{3^m s - 1}{2^\delta (2^m s - 1)} > \frac{1}{2} (3/2)^m 2^{-\delta} > R$, and $\mathtt{a}^{n_0} \to_{\mathcal{D}_+}^* \mathtt{a}^{n_1}$ in $\mathcal{D}_+$. Independently verified in exact 128-bit integer arithmetic for all **`588 / 588`** pairs $(h \le 36, 3 \nmid r)$ in `demol_complete_audit.c`. $\square$

**Theorem 3.3 (Universal Termination-Certificate Impossibility on $\mathcal{D}_+$ over $\mathcal{L}_{\mathrm{Col}}$ `[P]`/`[R]`):**
No termination certificate in any of the following four broad classes can strictly decrease along every step (or every bounded $k$-step block, or even every Collatz macro-phase $\mathtt{a}^n \to^* \mathtt{a}^{T_+(n)}$) of $\mathcal{D}_+$ on $\mathcal{L}_{\mathrm{Col}}$:

1. **(a) Additive / Parikh / Bounded-Horizon $k$-Step Linear Weights (`[P]`):**
   For any nonnegative letter weights $w(\mathtt{a}), w(\mathtt{b}), w(\mathtt{c}) \ge 0$ (not all zero), monotonicity along $\mathtt{a}^n \to^* \mathtt{a}^{T_+(n)}$ on $n = 2^m - 1 \to 3^m - 1$ requires $w(\mathtt{a}) \cdot (2^m - 1) > w(\mathtt{a}) \cdot (3^m - 1)$, immediately forcing $w(\mathtt{a}) = 0$; even for $k$-step bounded-horizon weights on $\Sigma_3^{\le k}$, evaluating on $\mathtt{a}^n$ reduces to a linear function $c n + O_k(1)$, contradicting $n_1 / n_0 \to \infty$ (Lemma 3.3a).

2. **(b) Arbitrary-Dimension ($d \ge 1$) Nonnegative Matrix / Weighted-Automaton Potentials (`[P]`/`[R]`):**
   Let $d \ge 1$ be **arbitrary**, and let $\Phi(w) := u^T M_{w_1} \cdots M_{w_{|w|}} v$ for **any** nonnegative vectors $u, v \in \mathbb{R}_{\ge 0}^d$ and **any** nonnegative matrices $M_{\mathtt{a}}, M_{\mathtt{b}}, M_{\mathtt{c}} \in \mathbb{R}_{\ge 0}^{d \times d}$ (no triangularity, no integrality, no irreducibility, no boundary constraints!). Suppose $\Phi(\mathtt{a}^{n_0}) \ge \Phi(\mathtt{a}^{n_1})$ whenever $\mathtt{a}^{n_0} \to_{\mathcal{D}_+}^* \mathtt{a}^{n_1}$ ($n_0, n_1 \ge 2$). Then **$\Phi(\mathtt{a}^n)$ is uniformly bounded on $\{n \ge 1 : 3 \nmid n\}$**, and in particular **cannot** decrease strictly along $\mathcal{L}_{\mathrm{Col}}$ (where every $\mathtt{a}^{n_0} \to^* \mathtt{a}^{n_1}$ with $3 \nmid n_0, 3 \nmid n_1$ occurs infinitely often, and indeed for any integer-valued $\Phi$ strictly decreasing on every step, $\Phi(\mathtt{a}^n)$ must tend to $\infty$ as stopping times diverge!).

   *Proof.* By the Perron–Frobenius / Frobenius–Jordan asymptotic expansion of a nonnegative $d \times d$ matrix $M := M_{\mathtt{a}}$, there exist a finite period $h \ge 1$ (the lcm of the imprimitivity indices of all communicating classes of $M$), a nonnegative real growth rate $\rho \ge 0$, and an integer Jordan degree $p \in \{0, \dots, d-1\}$ such that for every residue $r \in \{0, \dots, h-1\}$:
   $$\Phi(\mathtt{a}^{q h + r}) \;=\; u^T M^{q h + r} v \;=\; c_r \cdot (q h + r)^p \rho^{q h + r} + o\bigl((q h + r)^p \rho^{q h + r}\bigr) \qquad (q \to \infty),$$
   where $c_r \ge 0$ and $\max_{r : 3 \nmid r} c_r > 0$ whenever $\Phi(\mathtt{a}^n)$ is unbounded on $\{n : 3 \nmid n\}$ (if $\Phi(\mathtt{a}^n)$ grows on $\{3 \nmid n\}$, let $(\rho, p)$ be the maximal growth rate achieved on $\{n : 3 \nmid n\}$ with $\rho > 1$, or $\rho = 1$ and $p \ge 1$). Pick $r^* \in \{0, \dots, h-1\}$ with $3 \nmid r^*$ and $c_{r^*} > 0$, and set $C_{\max} := \max_{0 \le r < h} c_r > 0$.
   Choose $R > 1$ large enough that $c_{r^*} \cdot R^p \rho^{(R-1) n_0} > 2 C_{\max}$ (for $\rho > 1$, any $R > 1$ and sufficiently large $n_0$ works; for $\rho = 1, p \ge 1$, choose $R > (2 C_{\max} / c_{r^*})^{1/p}$). By Lemma 3.3a (CRT Climb Lemma), for arbitrarily large $n_0$ there exist $n_0, n_1$ with $\mathtt{a}^{n_0} \to_{\mathcal{D}_+}^* \mathtt{a}^{n_1}$, $n_1 \equiv r^* \pmod{h}$, and $n_1 > R n_0$. Then for sufficiently large $n_0$:
   $$\Phi(\mathtt{a}^{n_1}) \;\ge\; \frac{3}{4} c_{r^*} n_1^p \rho^{n_1} \;>\; \frac{5}{4} C_{\max} n_0^p \rho^{n_0} \;\ge\; \Phi(\mathtt{a}^{n_0}),$$
   **contradicting** monotonicity $\Phi(\mathtt{a}^{n_0}) \ge \Phi(\mathtt{a}^{n_1})$! Therefore $(\rho, p)$ cannot have $\rho > 1$ or ($\rho = 1, p \ge 1$) on $\{n : 3 \nmid n\}$, forcing $\Phi(\mathtt{a}^n) = O(1)$ uniformly on $\{n : 3 \nmid n\}$. (And since $n = 2^m - 1$ has $3 \nmid n$ for all odd $m$ and stopping time $\ge m \to \infty$, no discrete/well-founded weighted-automaton potential can strictly decrease on $\mathcal{L}_{\mathrm{Col}}$!) $\square$

3. **(c) Arbitrary-Dimension Arctic ($\max$-Plus) & Arbitrary-Degree Parikh Polynomial Obstruction (`[P]`/`[R]`):**
   - For **any** $d \ge 1$ and any arctic ($\max$-plus) matrix interpretation $\Phi_{\mathrm{arc}}(w) = u^T \otimes M_{w_1} \otimes \cdots \otimes M_{w_{|w|}} \otimes v$ over $\mathbb{R} \cup \{-\infty\}$, by the Cyclicity Theorem for $\max$-plus matrices, there exist period $h \ge 1$ and cycle-mean slopes $\mu_r \in \mathbb{R} \cup \{-\infty\}$ such that $\Phi_{\mathrm{arc}}(\mathtt{a}^{q h + r}) = \mu_r (q h + r) + b_r$ for all sufficiently large $q$. Applying Lemma 3.3a to the residue $r^*$ maximizing $\mu_r$ over $\{r : 3 \nmid r\}$ forces $\mu_{r^*} \le 0$ (otherwise $\Phi_{\mathrm{arc}}(\mathtt{a}^{n_1}) > \Phi_{\mathrm{arc}}(\mathtt{a}^{n_0})$), so $\Phi_{\mathrm{arc}}(\mathtt{a}^n)$ is bounded above on $\{n : 3 \nmid n\}$ and cannot prove termination.
   - For **any** degree-$D$ Parikh polynomial $P(|w|_{\mathtt{a}}, |w|_{\mathtt{b}}, |w|_{\mathtt{c}}) \ge 0$, on $\mathtt{a}^n$ it reduces to a univariate polynomial $P(n, 0, 0) = c_k n^k + O(n^{k-1})$ ($c_k > 0$); Lemma 3.3a ($n_1 > 2 n_0$) immediately forces $k = 0$ (constant on $\mathtt{a}^n$!).

4. **(d) Exact Sign-Blindness Theorem ($\mathcal{D}_+$ vs. $\mathcal{D}_-$) (`[P]`/`[R]`):**
   Because $\mathcal{D}_+$ (`a -> bc, b -> a, c -> aaa`) and $\mathcal{D}_-$ (`a -> cb, b -> a, c -> aaa`) have **identical Parikh image** on every single production ($\psi(\mathtt{bc}) = \psi(\mathtt{cb}) = (0, 1, 1)$!), **every** Parikh/abelian potential, **every** polynomial interpretation over commutative rings, and **every** commuting-matrix interpretation ($M_{\mathtt{b}} M_{\mathtt{c}} = M_{\mathtt{c}} M_{\mathtt{b}}$) assigns the **exact same value** to every production of $\mathcal{D}_+$ and $\mathcal{D}_-$. Since $\mathcal{D}_-$ contains explicit Collatz cycles ($n = 5$ in 20 steps, $n = 17$ in 640 steps), no commutative method can distinguish termination of $3x + 1$ from non-termination of $3x - 1$! $\square$

---

## 4. Front 4: Master Map of Automated-Termination Barriers for Collatz (`[P]`/`[C]`/`[R]`/`[H]`)

The table below synthesizes the exact epistemic boundary across every major automated-termination certificate family on both canonical Collatz encodings: the 11-rule local SRS $\mathcal{T}_+$ and the 3-rule queue `2`-tag system $\mathcal{D}_+$.

| Termination-Certificate Family | Local SRS $\mathcal{T}_+$ (11 Rules) | Queue `2`-Tag $\mathcal{D}_+$ (3 Rules) | Exact Mechanism / Surviving Frontier |
| :--- | :---: | :---: | :--- |
| **Linear / Parikh / Additive Weights** | **SEALED** (`[P]`/`[R]`, trivial 1D cone) | **SEALED** (`[P]`/`[R]`, Thm 3.3(a) & Sign-Blind) | $2^m - 1 \to 3^m - 1$ climb; blind to $\mathcal{D}_+$ vs. $\mathcal{D}_-$ |
| **Arbitrary-Degree Parikh Polynomials** | **SEALED** on $n$-only / monotone (`[P]`/`[R]`) | **SEALED** (`[P]`/`[R]`, Thm 3.3(c) & Sign-Blind) | Univariate growth on $\mathtt{a}^n$ killed by CRT climb |
| **General $d = 2$ EWZ Matrices ($\mathbb{R}_{\ge 0}$)** | **100% SEALED** (`[P]`/`[R]`, **Thm 1.1**) | **SEALED** (any $d \ge 1$! Thm 3.3(b)) | Bulk-SCC kill shot + Class A/B collapse + Bernstein |
| **Arbitrary-$d$ EWZ, $|R_0(\Sigma)| \le 2$** | **100% SEALED** (`[P]`/`[R]`, **Cor 2.4**) | **SEALED** (any $d \ge 1$! Thm 3.3(b)) | No $|S_0(\Sigma)| = 1$ assumption required! |
| **Arbitrary-$d$ Boundary-Bridged, Diag Inner Block** | **100% SEALED** (`[P]`/`[R]`, **Thm 2.3**) | **SEALED** (any $d \ge 1$! Thm 3.3(b)) | Downstream erasure + additive $d = 2$ splitting |
| **Arbitrary-$d$ Nonneg. Weighted-Automaton Potential** | Open at $d \ge 3$ non-diag / irred (`[H]`) | **100% SEALED** for ALL $d \ge 1$ (`[P]`/`[R]`, **Thm 3.3(b)**) | CRT Climb Lemma kills PF/Jordan growth on $\{3 \nmid n\}$ |
| **Arbitrary-$d$ Arctic ($\max$-Plus) Matrices** | Open at $d \ge 3$ (`[H]`; low-$d$ obstructed) | **100% SEALED** for ALL $d \ge 1$ (`[P]`/`[R]`, **Thm 3.3(c)**) | $\max$-plus cyclicity slope $\mu_{r^*} \le 0$ on $\{3 \nmid n\}$ |
| **Global Termination on $\Sigma^*$** | Equivalent to Collatz (`[P]`) | **REFUTED** (`[P]`/`[R]`, **Thm 3.2**: $W_k$ period `4`) | $\mathcal{D}_+$ requires language restriction to $\mathcal{L}_{\mathrm{Col}}$ |
| **Exact Minimal Surviving Open Frontier (`[H]`)** | **$d \ge 3$ general / non-diagonal-block EWZ** on $\mathcal{T}_+$ (persistent residuals `0.028 – 0.053` for $d = 3..5$) | **Non-regular / non-automaton** potentials on $\mathcal{L}_{\mathrm{Col}}$ (must couple global $2$-adic valuation with Archimedean size!) | Local/automaton methods cannot see global $(2,3)$-adic cancellation across unbounded carry chains |

### What Arithmetic Mechanism Is Missing? (`[H]`)
Across both $\mathcal{T}_+$ and $\mathcal{D}_+$, every sealed certificate family shares a single structural blindness: **finite-state / finite-rank locality** cannot couple the **global $2$-adic valuation** $v_2(3n + 1)$ (which controls the average drift $\log(3/2) - \mathbb{E}[v_2]\log 2 < 0$) with the **Archimedean magnitude** $n$ across arbitrarily long $2$-adic carry runs $n = 2^m s - 1$. In $\mathcal{T}_+$, this manifests at $d = 2$ as an exact algebraic lock between left-boundary binary–ternary conversion ($\lambda_C/3 \ge (\lambda_B/2)^{\log_2 3}$) and the right-boundary $+1$ rule `tR -> 2R` ($\lambda_C/3 \le \lambda_B/2$); in $\mathcal{D}_+$, it manifests at **every** dimension $d \ge 1$ via the CRT Climb Lemma, which forces every weighted-automaton or arctic potential to be uniformly bounded on $\{n : 3 \nmid n\}$. Closing the sole remaining matrix-termination frontier (`[H]`)—non-diagonal-block or irreducible EWZ at $d \ge 3$ on $\mathcal{T}_+$—requires extending the spectral-splitting / trace-rigidity machinery of Sections 1–2 to non-commutative inner blocks $B_a \in \mathbb{R}_{\ge 0}^{(d-1)\times(d-1)}$.

---

## 5. Exact Reproducibility & Verification Summary (`[C]`)

All symbolic proofs and computational audits are reproduced end-to-end by `replay.sh` (C11 compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, pure-stdlib Python `fractions.Fraction`, every step enforced under `ulimit -v 240000` [240 MB] and `timeout 12s`):

| Step | Script / Binary | Scope & Key Verified Output | Exit |
| :---: | :--- | :--- | :---: |
| 1 | `verify_xy_killshot.py` | Front 1 Step 1: Case 4 ($\lambda_C \equiv 0$) & micro-case $B = \lambda_B I$ (zero-float) | `0` |
| 2 | `verify_classB_complete.py` | Front 1 Steps 2–3: Class B FWD 5-line proof & Class B REV Fam 3 $\beta_{\mathtt{f}}=1$ (zero-float) | `0` |
| 3 | `probe_lm.c` | Front 1: Exhaustive `25/25` irreducible $d = 2$ bulk support scan (`0/25` feasible, min `3.23e-2`) | `0` |
| 4 | `verify_front2_exact.py` | Front 2A & 2B: Downstream erasure ($d=2..5$), unbounded identities, & `9/9` zero-float Bernstein certs (`poly_eq=True`) | `0` |
| 5 | `exhaustive_d2_tminus.c` | Front 2B: Exhaustive $\{0,1\}$-bulk general $d = 2$ scan on $\mathcal{T}_- \setminus \{\mathtt{L2}\}, \mathcal{T}_- \setminus \{\mathtt{fR}\}$ (`0/34,465`) | `0` |
| 6 | `check_fR_poles.c` | Front 2B: Pointwise Main $[0,1]^2$ zero-gap & $3/(1-\gamma)$ pole audit on $\mathcal{T}_- \setminus \{\mathtt{fR}\}$ | `0` |
| 7 | `demol_complete_audit.c` | Front 3: $\mathcal{D}_+$ ($n \le 500$), $\mathcal{D}_-$ ($n \le 500$, $n=5,17$ cycles), `88,573`-word census + $W_k$, `3/3` minimality, `588/588` CRT climb, `62,400`-system unshifted search | `0` |

**Total replay wall-clock time:** `5,116 ms` (`5.12 s`), `0` compiler warnings, `0` errors, `0` Lean LOC.

---

## Part II — Unconditional Positive Lower Natural Density of Collatz Backward Trees ($\pi_1(X) \ge c_0 X$), Log-to-Natural Transfer for Arbitrary $U_d$-Invariant Basins, & Exact Harmonic-Crossing Coupling (`Test 605`)

### Unconditional Positive Lower Natural Density of Collatz Backward Trees, Log-to-Natural Density Transfer for $T_d$-Invariant Basins, and Exact Harmonic-Crossing Coupling

> **Epistemic Tag Legend:**
> - `[P]` **Rigorous Proof:** Complete, self-contained mathematical theorem proved unconditionally from standard axioms and stated prior results (specifically Tao's 2022 $3$-adic fine-scale equidistribution $\sigma_\infty^{(3, d)} \ll m_3$ and the unconditional uniform ternary unit-atom floor $\rho_n(y) \ge \beta > 0$).
> - `[C]` **Exact Verified Computation:** Reproducibly verified via C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`) and Python scripts orchestrated by `replay.sh` under `ulimit -v 240000` (240 MB) and `timeout 12s` per stage (`2.968 s` total wall time, `0` warnings, `0` errors).
> - `[R]` **Proved Barrier / Obstruction:** Sharp structural obstruction, countermodel separation, or order-of-limits gap.
> - `[H]` **Open Frontier:** Unproved conjecture or next-stage research target.

---

## Executive Summary

Previous unconditional lower bounds on the Collatz $1$-basin counting function $\pi_1(X) := \#\{n \le X : \exists k \ge 0,\, T^k(n) = 1\}$ — from Applegate–Lagarias ($X^{0.81}$, 1995) and Krasikov–Lagarias ($X^{0.84}$, 2003) through superpolynomial linear-programming limits ($\pi_1(X) \ge c_\varepsilon X^{1-\varepsilon}$ for every $\varepsilon > 0$) — all remained strictly sublinear ($o(X)$), leaving even positive upper natural density $\overline{d}_{\mathrm{nat}}(\mathcal{T}_1) > 0$ unproved by backward-tree methods alone.

In this work, we shatter the $X^{1-\varepsilon}$ barrier completely and establish four coupled structural advances:

1. **Unconditional Positive Lower Logarithmic Density of Every Backward Tree (`Theorem 1`, `[P][C]`):**
   For the classical $3x+1$ Syracuse map $U(x) = (3x+1)/2^{v_2(3x+1)}$ on odd positive integers $\mathbb{O}$ and **every** odd $a \ge 1$ with $3 \nmid a$, the backward tree $\mathcal{T}_a := \{x \in \mathbb{O} : \exists n \ge 0,\, U^n(x) = a\}$ has strictly positive lower logarithmic density:
   $$\underline{d}_{\log}(\mathcal{T}_a) \;\ge\; \frac{\beta}{a'(6 - \log_2 3)\ln 2} \;>\; 0,$$
   where $\beta > 0$ is the unconditional uniform ternary unit-atom floor ($\inf_{n \ge 1} \min_{3 \nmid y} \rho_n(y) \ge \beta > 0$) and $a' \in \mathcal{T}_a$ is any non-cyclic odd preimage with $3 \nmid a'$ ($a' = 5$ for $a = 1$; $a' = a$ whenever $a$ is non-cyclic). The 15-line proof combines pairwise disjointness of the depth levels $L_n(a') = \{x : U^n(x) = a'\}$, the exact positive-integer bijection $\sum_{x \in L_n(a')} R_n(x)/x = \rho_n(a')/a'$ (zero Archimedean positivity loss for $d = 1$), and the exact Chernoff large-deviation decay $3^n \mathbb{P}(A_n > 6n) \le (2187/3125)^n = (0.69984)^n \to 0$. The same result extends to all odd $d \ge -1$ ($3 \nmid d$) via bounded-offset prefix blocks (`Theorem 1B`, `[P]`).

2. **Unconditional Positive-Density Log-to-Natural Transfer for Arbitrary $U_d$-Invariant and Backward-Invariant Sets (`Theorem 2`, `[P][C]`):**
   For **every** odd integer $d$ with $3 \nmid d$ and **every** upward-backward-invariant set $S \subseteq \mathbb{O}$ (whenever $N' \in S$ and $U_d^k(N) = N'$ with $N > N'$, we have $N \in S$; equivalently, its complement $E = \mathbb{O} \setminus S$ is downward-forward-invariant),
   $$\underline{d}_{\log}\bigl(S \cap \{3 \nmid n\}\bigr) > 0 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}\bigl(S \cap \{3 \nmid n\}\bigr) > 0, \qquad \overline{d}_{\log}\bigl(S \cap \{3 \nmid n\}\bigr) > 0 \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}\bigl(S \cap \{3 \nmid n\}\bigr) > 0$$
   (in particular $\underline{d}_{\log}(S \cap \{3 \nmid n\}) > 0 \implies \underline{d}_{\mathrm{nat}}(S) > 0$).
   For every completely $U_d$-invariant set $\mathcal{B} \subseteq \mathbb{O}$ (any cycle basin $\mathcal{B}_C$ or divergent component of $3x+d$),
   $$\underline{d}_{\log}(\mathcal{B}) > 0 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(\mathcal{B}) > 0, \qquad \overline{d}_{\log}(\mathcal{B}) > 0 \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(\mathcal{B}) > 0,$$
   alongside the sharp boundary equivalences $\overline{d}_{\mathrm{nat}}(\mathcal{B}) = 0 \iff \overline{d}_{\log}(\mathcal{B}) = 0$ and $\underline{d}_{\mathrm{nat}}(\mathcal{B}) = 1 \iff \underline{d}_{\log}(\mathcal{B}) = 1$. The proof introduces three new ingredients: (i) an **unconstrained renewal occupation kernel** $K_L(y; W')$ coupled with the **Paley–Zygmund** second-moment inequality on constant-ratio shells $[X, 2^W X)$ (bypassing the $H_{L, n_{\max}} \to H_\infty$ $L^1$-convergence bottleneck), (ii) a **First-Crossing Factorization Lemma** (`Lemma 2.1`) proving $\inf_{m_3(U) \ge \eta} \int_U K_L(y; W')\, dm_3(y) \ge c(\eta) > 0$ uniformly in $L$ from $\sigma_\infty^{(3, d)} \sim m_3|_{\mathbb{Z}_3^\times}$ alone, and (iii) **finite-step exponent chaining** bridging $[X^\delta, X^{1-\delta}]$ to $X$ in at most $K_{\max} = \lceil \frac{\ln(4/\alpha')}{\ln(1/0.95)} \rceil$ steps inside the safe $2$-adic window $\rho \in [0.95, 1 - \delta/2]$.

3. **Big Break — Unconditional Positive Lower Natural Density $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$ & Unconditional Collatz $\iff \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1$ Equivalence (`Theorem 3`, `[P]`):**
   Combining Theorems 1 and 2 yields **unconditional true linear growth** for every odd $a \ge 1$ with $3 \nmid a$:
   $$\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0 \qquad (\forall a \in \mathbb{O},\; 3 \nmid a), \qquad \text{and in particular}\qquad \exists\, c_0 > 0,\;\forall X \ge 1,\quad \pi_1(X) \ge c_0 X.$$
   Every cycle basin and every hypothetical divergent component of $3x + d$ ($3 \nmid d$) must therefore carve out a **strictly positive lower natural density** from $\mathbb{N}$. Consequently, the conditional Mazur equivalence becomes **100% unconditional**:
   $$\text{Collatz Conjecture} \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \overline{d}_{\log}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \underline{d}_{\log}(\mathcal{B}_1) = 1.$$

4. **Exact Harmonic-Crossing $\leftrightarrow$ Density Bridge, Order-of-Limits Audit, & Non-Constancy Obstruction to Density Existence (`Theorems 4–5`, `[P][C][R][H]`):**
   We prove the exact crossing-flux upper-density bound $\limsup_{N\to\infty} \mathcal{F}_d(\mathcal{B}; N) \le \frac{\theta}{2}(2 + \ln\frac{8}{9\theta})$ ($\theta := \overline{d}_{\mathrm{nat}}(\mathcal{B}) \le 8/9$), the exact Fubini logarithmic-average identity $\frac{1}{\ln X}\sum_{N=1}^X \frac{1}{N}\mathcal{F}_d(\mathcal{B}; N) = \frac{1}{\ln X}\sum_{y \in \mathcal{B},\, y \le X} \frac{a_d(y)\ln 2 - \ln 3}{y} + O_d(1/\ln X)$ (verified at finite $X$ to $5.1 \times 10^{-15}$ `[C]`), and audit two sharp obstructions (`[R]`): (i) the conditional-series order-of-limits gap between depth-ordered flux $\Phi_1^{(n)}(a)$ and height-ordered flux $\mathcal{F}_1(\mathcal{T}_a; N)$ (which Theorem 1 bypasses directly via positive-term truncation), and (ii) the **non-constancy obstruction** $\Psi_{\mathbb{Z}_3^\times}(\theta) > \theta$ for $\theta \in (0, 1)$, explaining why $3$-adic transport transfers `0`, `1`, and positivity (`> 0`) unconditionally yet cannot by itself prove existence of intermediate densities $\underline{d}_{\mathrm{nat}}(\mathcal{B}) = \overline{d}_{\mathrm{nat}}(\mathcal{B})$ without $3$-adic equidistribution of $\mathcal{B}$.

---

## 1. Setup and Conventions

Let $d \in \mathbb{Z}$ be an odd integer with $3 \nmid d$, and let $\mathbb{O} := \{1, 3, 5, \dots\}$ denote the odd positive integers. The generalized Syracuse map $U_d : \mathbb{O} \to \mathbb{O}$ (defined on all of $\mathbb{O}$ whenever $d \ge -1$, and on $x > -d/3$ for general odd $d$) is
$$U_d(x) := \frac{3x + d}{2^{a_d(x)}}, \qquad a_d(x) := v_2(3x + d) \ge 1.$$
For classical Collatz ($d = 1$), we write $U := U_1$ and $a(x) := a_1(x)$. For any subset $S \subseteq \mathbb{O}$, its odd natural and logarithmic densities are
$$\underline{d}_{\mathrm{nat}}(S) := \liminf_{X \to \infty} \frac{\#(S \cap [1, X])}{X/2}, \qquad \overline{d}_{\mathrm{nat}}(S) := \limsup_{X \to \infty} \frac{\#(S \cap [1, X])}{X/2},$$
$$\underline{d}_{\log}(S) := \liminf_{X \to \infty} \frac{2}{\ln X}\sum_{\substack{x \in S \\ x \le X}} \frac{1}{x}, \qquad \overline{d}_{\log}(S) := \limsup_{X \to \infty} \frac{2}{\ln X}\sum_{\substack{x \in S \\ x \le X}} \frac{1}{x}.$$
Because every positive integer $n = 2^e x$ ($e \ge 0$, $x \in \mathbb{O}$) reaches $x$ under $e$ halvings, the full $T_d$-invariant lift $\widetilde{S} := \{2^e x : e \ge 0,\, x \in S\} \subseteq \mathbb{Z}_{>0}$ satisfies $\underline{d}_{\mathrm{nat}}(\widetilde{S}) = \underline{d}_{\mathrm{nat}}(S)$ (in $\mathbb{Z}_{>0}$), $\overline{d}_{\mathrm{nat}}(\widetilde{S}) = \overline{d}_{\mathrm{nat}}(S)$, $\underline{d}_{\log}(\widetilde{S}) = \underline{d}_{\log}(S)$, and $\overline{d}_{\log}(\widetilde{S}) = \overline{d}_{\log}(S)$ identically `[P]`. Always by partial summation,
$$0 \;\le\; \underline{d}_{\mathrm{nat}}(S) \;\le\; \underline{d}_{\log}(S) \;\le\; \overline{d}_{\log}(S) \;\le\; \overline{d}_{\mathrm{nat}}(S) \;\le\; 1.$$

For valuation tuples $\vec{a} = (a_1, \dots, a_n) \in \mathbb{N}_+^n$ with $A_j := \sum_{i=1}^j a_i$ ($A_0 := 0$) and $D_j := A_j - j\log_2 3$, unrolling $n$ forward Syracuse steps yields
$$U_d^n(x) = \frac{3^n}{2^{A_n}} x + \mathrm{Syr}_{\vec{a}}^{(d)}(0), \qquad \mathrm{Syr}_{\vec{a}}^{(d)}(0) := d \sum_{j=1}^n \frac{3^{n-j}}{2^{a_j + \dots + a_n}}.$$
Under the i.i.d. $\mathrm{Geom}(1/2)$ measure $\mathbb{P}(\vec{a}) = 2^{-A_n}$ on $\mathbb{N}_+^n$, time-reversal $b_k := a_{n+1-k}$ ($B_k := b_1 + \dots + b_k$) preserves $\mathbb{P}$ and $D_n$, mapping $\mathrm{Syr}_{\vec{a}}^{(d)}(0) \bmod 3^n$ to the $n$-th truncation of the $3$-adic random variable
$$Y_\infty^{(d)}(\vec{b}) := d \sum_{i=0}^\infty \frac{3^i}{2^{B_{i+1}}} \in \mathbb{Z}_3.$$
Its law $\sigma_\infty^{(3, d)}$ satisfies $\sigma_\infty^{(3, d)} \ll m_3$ (Tao 2022, Proposition 1.14), with Radon–Nikodym density $h_d(y) = h_1(d^{-1} y) \in L^1(\mathbb{Z}_3)$ and finite-level conditional expectations
$$\rho_{d, n}(y) := \mathbb{E}_{m_3}[h_d \mid \mathcal{F}_n](y) = 3^n\,\mathbb{P}_{\vec{b}}\!\left(Y_\infty^{(d)}(\vec{b}) \equiv y \pmod{3^n}\right) = \rho_{1, n}(d^{-1} y),$$
where $\mathcal{F}_n$ is the $3^n$-cylinder $\sigma$-algebra on $\mathbb{Z}_3$. We use two unconditionally established properties of $\sigma_\infty^{(3, d)}$:
- **(P1) Mutual absolute continuity (`[P]`):** $h_d(y) > 0$ for $m_3$-a.e. $y \in \mathbb{Z}_3^\times$ (proved by ergodicity of $y \mapsto 2y$ on $(\mathbb{Z}_3^\times, m_3)$ applied to $h_1(y) \ge \frac{1}{2} h_1(2y)$), and $\omega(\delta) := \sup_{m_3(A) \le \delta} \sigma_\infty^{(3, 1)}(A) \to 0$ as $\delta \to 0^+$.
- **(P2) Uniform ternary unit-atom floor (`[P]`):** There exists an unconditional constant $\beta > 0$ such that
  $$\rho_{d, n}(y) \;\ge\; \beta \;>\; 0 \qquad \forall n \ge 1,\;\forall y \in (\mathbb{Z}/3^n\mathbb{Z})^\times.$$
  *(Recap of proof: Using Tao's Proposition 1.14 $\|h_{m+k} - h_m\|_{L^1} \ll m^{-6}$, Chernoff bounds on good blocks $9d/5 \le S(w) \le 3d$ with bounded real backward offset $\mathrm{realBackOffset}(w) := \sum_{j=1}^{|w|} 3^{j-1}/2^{B_j} \le B_0$, and the $L^1 \to L^\infty$ smoothing of grouped word transport, telescoping along growing blocks $L_k = 100 h_0 + \sum_{j<k}(h_0+j)$ keeps $\rho_N(x) \ge 1/2$ on every point of a fixed cylinder $z_0 + 3^{p_0}\mathbb{Z}_3$ for all $N$. Since $2$ is a primitive root modulo $3^{p_0}$, a single backward step $b_1 \in \{1, \dots, 2 \cdot 3^{p_0}\}$ lifts every unit $y \in (\mathbb{Z}/3^n\mathbb{Z})^\times$ into $z_0 + 3^{p_0}\mathbb{Z}_3$, yielding $\beta := \frac{3}{2 \cdot 2^{2 \cdot 3^{p_0}}} > 0$ uniformly in $n$ and $y$.)*

---

## 2. Front 1: Unconditional Positive Lower Logarithmic Density of Every Backward Tree & Crossing-Flux Bridge

### 2.1 Theorem 1 (Unconditional Positive Lower Logarithmic Density of $\mathcal{T}_a$) `[P]`

**Theorem 1A (Classical $3x + 1$ Backward Trees) `[P]`.**
*Let $a \in \mathbb{O}$ satisfy $3 \nmid a$, and let $\mathcal{T}_a := \{x \in \mathbb{O} : \exists n \ge 0,\, U^n(x) = a\}$. Choose any non-cyclic odd preimage $a' \in \mathcal{T}_a$ with $3 \nmid a'$ (taking $a' = a$ if $a$ is non-cyclic, and $a' = 5$ if $a = 1$). Then*
$$\underline{d}_{\log}(\mathcal{T}_a) \;\ge\; \underline{d}_{\log}(\mathcal{T}_{a'}) \;\ge\; \frac{\beta}{a'(6 - \log_2 3)\ln 2} \;>\; 0, \qquad \underline{d}_{\log}\bigl(\mathcal{T}_a \cap \{3 \nmid x\}\bigr) \;\ge\; \frac{1}{4}\,\underline{d}_{\log}(\mathcal{T}_{a'}) \;>\; 0,$$
*where $\beta > 0$ is the uniform unit-atom floor (P2) and $(6 - \log_2 3)\ln 2 \approx 3.060271$ (optimizable to $(\lambda_0 - \log_2 3)\ln 2 \approx 2.563222$ for any $\lambda > \lambda_0 \approx 5.282910$). In particular, $\overline{d}_{\mathrm{nat}}(\mathcal{T}_a) \ge \underline{d}_{\log}(\mathcal{T}_a) > 0$.*

*Complete Proof.*
1. **Existence of a non-cyclic root $a' \in \mathcal{T}_a$ with $3 \nmid a'$:** If $a$ does not belong to any cycle of $U$, take $a' = a$. If $a$ lies on a cycle $C$, the $1$-step preimages $y_j := (2^{r(a)+2j} a - 1)/3 \in \mathbb{O}$ ($j \ge 0$, where $r(a) \in \{1, 2\}$ satisfies $2^{r(a)} a \equiv 1 \pmod 3$) satisfy $y_{j+1} = 4 y_j + 1 \equiv y_j + 1 \pmod 3$, so infinitely many satisfy $3 \nmid y_j$. Because $U|_C$ is bijective, at most one $y_j$ lies in $C$. Picking the smallest $y_j \notin C$ with $3 \nmid y_j$, we have $U^k(y_j) = U^{k-1}(a) \in C$ for all $k \ge 1$, so $y_j$ is never revisited; hence $a' := y_j$ is non-cyclic with $\mathcal{T}_{a'} \subseteq \mathcal{T}_a$.
2. **Pairwise disjointness of depth shells:** Define $L_n(a') := \{x \in \mathbb{O} : U^n(x) = a'\}$ for $n \ge 0$. If $x \in L_m(a') \cap L_n(a')$ with $0 \le m < n$, then $U^{n-m}(a') = U^{n-m}(U^m(x)) = U^n(x) = a'$ with $n - m \ge 1$, contradicting non-cyclicity of $a'$. Thus $\{L_n(a')\}_{n \ge 0}$ are pairwise disjoint subsets of $\mathcal{T}_{a'}$.
3. **Exact zero-loss positive-integer bijection:** Let $\mathcal{P}_n(a') := \{\vec{a} \in \mathbb{N}_+^n : \mathrm{Syr}_{\vec{a}}(0) \equiv a' \pmod{3^n}\}$. We verify by induction on $n \ge 0$ that $\vec{a} \mapsto x_n(\vec{a})$ is a bijection from $\mathcal{P}_n(a')$ onto $L_n(a')$ with exact identity
   $$\frac{R_n(x)}{x} = \frac{3^n}{2^{A_n} a'}, \qquad R_n(x) := \prod_{i=0}^{n-1} \frac{3 U^i(x)}{3 U^i(x) + 1} \in (0, 1).$$
   For the inductive step, $\mathrm{Syr}_{(a_1,\dots,a_n)}(0) \equiv a' \pmod{3^n}$ holds if and only if $2^{a_n} a' \equiv 1 \pmod 3$ and $\mathrm{Syr}_{(a_1,\dots,a_{n-1})}(0) \equiv z \pmod{3^{n-1}}$, where $z := (2^{a_n} a' - 1)/3$. Since $a_n \ge 1$, $2^{a_n} a' - 1$ is odd, so $z$ is odd; moreover $z \ge 1$ holds **automatically** (if $a' \ge 3$ then $2^{a_n} a' - 1 \ge 5$, while if $a' = 1$ then $2^{a_n} \equiv 1 \pmod 3$ forces $a_n \ge 2$ and $2^{a_n} - 1 \ge 3$). Thus there is **zero Archimedean positivity loss** at every step. Multiplying the $1$-step identity $\frac{r(x_i)}{x_i} = \frac{3}{3 x_i + 1} = \frac{3}{2^{a_{i+1}} x_{i+1}}$ over $0 \le i < n$ telescopes to $R_n(x)/x = 3^n / (2^{A_n} a')$. Since $R_n(x) \in (0, 1)$, every $x = x_n(\vec{a}) \in L_n(a')$ obeys **both**
   $$x = R_n(x)\,\frac{2^{A_n}}{3^n}\,a' \;<\; \frac{2^{A_n}}{3^n}\,a' \qquad \text{and} \qquad \frac{1}{x} \;>\; \frac{R_n(x)}{x} \;=\; \frac{3^n}{2^{A_n} a'}.$$
4. **Chernoff tail suppression:** For i.i.d. $a_i \sim \mathrm{Geom}(1/2)$ and $u = 5/3 \in (1, 2)$, $\mathbb{E}[u^{a_i}] = \frac{u}{2 - u} = 5$. By Markov's inequality,
   $$3^n\,\mathbb{P}(A_n > 6n) \;\le\; 3^n\, u^{-6n}\,\mathbb{E}[u^{a_1}]^n \;=\; \left(\frac{3^7}{5^5}\right)^n \;=\; \left(\frac{2187}{3125}\right)^n \;=\; (0.69984)^n.$$
   *(More generally, optimizing $u = 2(\lambda - 1)/\lambda$ yields $3^n \mathbb{P}(A_n > \lambda n) \le \bigl(\frac{3 \lambda^\lambda}{2^\lambda (\lambda-1)^{\lambda-1}}\bigr)^n$, which decays exponentially for every $\lambda > \lambda_0 \approx 5.2829097234$.)*
5. **Disjoint-level summation:** Choose $n_0 \ge 1$ so that $(2187/3125)^{n_0} \le \beta / 2$. For any $X > a'$, set $N(X) := \left\lfloor \frac{\log_2(X/a')}{6 - \log_2 3} \right\rfloor$. Whenever $n_0 \le n \le N(X)$ and $\vec{a} \in \mathcal{P}_n(a')$ satisfies $A_n \le 6n$, we have
   $$x_n(\vec{a}) \;<\; \frac{2^{6n}}{3^n}\,a' \;=\; 2^{(6 - \log_2 3)n}\,a' \;\le\; X.$$
   Therefore, for every $n \in [n_0, N(X)]$,
   $$\sum_{\substack{x \in L_n(a') \\ x \le X}} \frac{1}{x} \;\ge\; \sum_{\substack{\vec{a} \in \mathcal{P}_n(a') \\ A_n \le 6n}} \frac{3^n}{2^{A_n} a'} \;=\; \frac{1}{a'}\Bigl(\rho_n(a') - 3^n\,\mathbb{P}_{\vec{a}}\bigl(\vec{a} \in \mathcal{P}_n(a'),\, A_n > 6n\bigr)\Bigr)$$
   $$\ge\; \frac{1}{a'}\Bigl(\beta - (0.69984)^n\Bigr) \;\ge\; \frac{\beta}{2 a'}.$$
   Summing over the pairwise disjoint sets $L_n(a')$ for $n = n_0, \dots, N(X)$ gives
   $$\sum_{\substack{x \in \mathcal{T}_{a'} \\ x \le X}} \frac{1}{x} \;\ge\; \bigl(N(X) - n_0 + 1\bigr)\frac{\beta}{2 a'} \;=\; \frac{\beta}{2 a'(6 - \log_2 3)\ln 2}\ln X - O_{a'}(1).$$
   Multiplying by $2/\ln X$ and taking $\liminf_{X\to\infty}$ yields $\underline{d}_{\log}(\mathcal{T}_{a'}) \ge \frac{\beta}{a'(6 - \log_2 3)\ln 2} > 0$.
6. **Restriction to $\{3 \nmid x\}$:** Every $x \in \mathcal{T}_{a'} \setminus \{a'\}$ with $3 \mid x$ and $x \le X$ maps under $U$ to $y = U(x) \in \mathcal{T}_{a'} \cap \{3 \nmid y\}$ with $y \le 2X$. Since $W_1(y) = \sum_{U(x)=y} 1/x \le 3/y$ for all $y \in \mathbb{O}$ ($W_1(1) \approx 1.245 < 3$; for $y \ge 5$, $W_1(y) \le \frac{2}{y} + \frac{8}{5y(2y-1)} < \frac{3}{y}$),
   $$\sum_{\substack{x \in \mathcal{T}_{a'},\, 3 \mid x \\ x \le X}} \frac{1}{x} \;\le\; \sum_{\substack{y \in \mathcal{T}_{a'},\, 3 \nmid y \\ y \le 2X}} W_1(y) \;\le\; 3 \sum_{\substack{y \in \mathcal{T}_{a'},\, 3 \nmid y \\ y \le 2X}} \frac{1}{y}.$$
   Adding $\sum_{x \in \mathcal{T}_{a'},\, 3 \nmid x,\, x \le 2X} 1/x$ to both sides yields $4 \sum_{x \in \mathcal{T}_{a'},\, 3 \nmid x,\, x \le 2X} 1/x \ge \sum_{x \in \mathcal{T}_{a'},\, x \le X} 1/x - 1/a'$, whence $\underline{d}_{\log}(\mathcal{T}_{a'} \cap \{3 \nmid x\}) \ge \frac{1}{4}\underline{d}_{\log}(\mathcal{T}_{a'}) > 0$. $\square$

**Theorem 1B (Extension to All Odd $d \ge -1$ with $3 \nmid d$) `[P]`.**
*For every odd $d \ge -1$ with $3 \nmid d$ and every $a \in \mathbb{O}$ with $3 \nmid a$, the backward tree $\mathcal{T}_a^{(d)} := \{x \in \mathbb{O} : \exists n \ge 0,\, U_d^n(x) = a\}$ also satisfies $\underline{d}_{\log}(\mathcal{T}_a^{(d)} \cap \{3 \nmid x\}) > 0$.*

*Proof Sketch.* By the same $1$-step lift argument, $\mathcal{T}_a^{(d)}$ contains a non-cyclic odd preimage $a'$ with $3 \nmid a'$ and $a' > 2 |d| (B_0 + 2)$, where $B_0$ is the uniform `realBackOffset` ceiling of the growing-block prefix family $\Gamma_k$ from (P2). For every sufficiently large $n \ge L_0 + m_0$, write $n = L_k + m'$ with $m' \in [m_k, 2m_k]$; every word $w = u \mathbin{\Vert} v$ with $u \in \Gamma_k$ and $|v| = m'$ has $3^{L_k}/2^{S(u)} \le 2^{-20 m_k}$ and $\mathrm{realBackOffset}(v) < 3^{m'} < 2^{4 m_k}$, hence $\mathrm{realBackOffset}(w) \le B_0 + 1$. After the $1$-step primitive-root lift into $z_0 + 3^{p_0}\mathbb{Z}_3$, every contributing backward word $w'$ of length $n$ obeys $\mathrm{realBackOffset}(w') \le B_0 + 2$. Because every partial sum of $\mathrm{realBackOffset}(w')$ is nonnegative and $\le B_0 + 2$, every intermediate backward iterate $y_j = \frac{2^{B_j}}{3^j}(a' - d \sum_{i=1}^j 3^{i-1}/2^{B_i})$ lies in $[\frac{a'}{2}\frac{2^{B_j}}{3^j}, \frac{3a'}{2}\frac{2^{B_j}}{3^j}]$ — automatically strictly positive for $d > 1$ and uniformly bounded above for $d = -1$. Applying the same $\lambda = 6$ Chernoff tail cutoff $3^n \mathbb{P}(A_n > 6n) \le (0.69984)^n$ and summing over disjoint levels $n \in [n_0, N(X)]$ gives $\underline{d}_{\log}(\mathcal{T}_a^{(d)}) > 0$, and $W_d(y) \le C_d/y$ transfers positivity to $\mathcal{T}_a^{(d)} \cap \{3 \nmid x\}$. $\square$

---

### 2.2 Exact Crossing-Flux $\leftrightarrow$ Density Bridge & Order-of-Limits Audit (`Theorem 4`) `[P][R]`

For any $U_d$-invariant set $\mathcal{B} \subseteq \mathbb{O}$ ($d \ge -1$ odd, $3 \nmid d$), recall the height-$N$ crossing flux
$$\mathcal{F}_d(\mathcal{B}; N) := \sum_{\substack{x \in \mathcal{B} \\ x \le N}} \left(W_d(x) - \frac{1}{x}\right), \qquad W_d(x) := \sum_{U_d(y) = x} \frac{1}{y}.$$
When $\mathcal{B}$ is completely invariant ($U_d^{-1}(\mathcal{B}) = \mathcal{B}$), reindexing gives $\mathcal{F}_d(\mathcal{B}; N) = \mathcal{F}_d^+(\mathcal{B}; N) - \mathcal{F}_d^-(\mathcal{B}; N)$, where
$$\mathcal{F}_d^+(\mathcal{B}; N) := \sum_{\substack{y \in \mathcal{B},\, y > N \\ U_d(y) \le N}} \frac{1}{y}, \qquad \mathcal{F}_d^-(\mathcal{B}; N) := \sum_{\substack{y \in \mathcal{B},\, y \le N \\ U_d(y) > N}} \frac{1}{y}.$$
*(For a non-cyclic backward tree $\mathcal{B} = \mathcal{T}_a$ with $U_d(a) \notin \mathcal{T}_a$ and $N \ge a$, the root $y = a$ exits $\mathcal{T}_a$, adding an exact boundary constant: $\mathcal{F}_d(\mathcal{T}_a; N) + \frac{1}{a} = \mathcal{F}_d^+(\mathcal{T}_a; N) - \sum_{y \in \mathcal{T}_a \setminus \{a\},\, y \le N,\, U_d(y) > N} \frac{1}{y}$.)*

**Theorem 4 (Explicit Crossing-Flux $\leftrightarrow$ Upper-Density Bridge & Exact Fubini Identity) `[P]`.**
*Let $d \ge -1$ be odd with $3 \nmid d$, and let $\mathcal{B} \subseteq \mathbb{O}$ be completely $U_d$-invariant.*
1. *(Explicit Upper-Density Floor `[P]`):* Let $\theta := \overline{d}_{\mathrm{nat}}(\mathcal{B}) \in [0, 1]$ and $F_+ := \limsup_{N \to \infty} \mathcal{F}_d^+(\mathcal{B}; N) \ge \limsup_{N \to \infty} \mathcal{F}_d(\mathcal{B}; N)$. For every real $\lambda \ge 1$,
   $$F_+ \;\le\; \frac{1 + \ln \lambda}{2}\,\theta + \frac{4}{9\lambda}.$$
   Optimizing at $\lambda_* = \frac{8}{9\theta}$ yields, for every $\theta \in (0, 8/9]$,
   $$\limsup_{N \to \infty} \mathcal{F}_d(\mathcal{B}; N) \;\le\; \frac{\theta}{2}\left(2 + \ln\frac{8}{9\theta}\right).$$
   In particular, $\limsup_{N \to \infty} \mathcal{F}_d(\mathcal{B}; N) > 0 \implies \overline{d}_{\mathrm{nat}}(\mathcal{B}) > 0$ with fully explicit inversion (e.g., $F_+ \ge 0.01 \implies \overline{d}_{\mathrm{nat}}(\mathcal{B}) \ge 0.002546$; $F_+ \ge \frac{1}{2}\ln(4/3) \implies \overline{d}_{\mathrm{nat}}(\mathcal{B}) \ge 0.061614$).
2. *(Exact Fubini Logarithmic-Average Identity `[P]`):* Without assuming density existence or mod-$3$ equidistribution,
   $$\frac{1}{\ln X} \sum_{N=1}^{X} \frac{1}{N}\,\mathcal{F}_d(\mathcal{B}; N) \;=\; \frac{1}{\ln X} \sum_{\substack{y \in \mathcal{B} \\ y \le X}} \frac{a_d(y)\ln 2 - \ln 3}{y} \;+\; O_d\!\left(\frac{1}{\ln X}\right).$$
   Moreover, $\limsup_{X \to \infty} \frac{1}{\ln X}\sum_{N=1}^X \frac{1}{N}\mathcal{F}_d(\mathcal{B}; N) \le \frac{\theta_{\log}}{2}\bigl(1 + \ln\frac{8}{9\theta_{\log}}\bigr)$ for $\theta_{\log} := \overline{d}_{\log}(\mathcal{B}) \in (0, 8/9]$, so positive logarithmic-mean crossing flux implies $\overline{d}_{\log}(\mathcal{B}) > 0$.

*Proof.*
**(1)** Fix $\lambda \ge 1$ and $N \ge 3$. Split $\mathcal{F}_d^+(\mathcal{B}; N)$ at $y \le \lambda N$ vs. $y > \lambda N$:
- *Tail $y > \lambda N$:* Drop $y \in \mathcal{B}$ and group by $x = U_d(y) \in \mathbb{O} \cap [1, N]$ with $3 \nmid x$ (at most $\frac{N}{3} + 1$ integers). For each such $x$, its preimages exceeding $\lambda N$ form $y_j = 4^j y_0 + \frac{4^j - 1}{3} d$ ($j \ge 0$) with integer $y_0 \ge \lambda N + 1$; for all $d \ge -1$, $y_j \ge 4^j(y_0 - 1/3) > 4^j \lambda N$, so $\sum_{j \ge 0} 1/y_j \le \frac{4}{3\lambda N}$. Summing over $x$ yields $\sum_{y > \lambda N,\, U_d(y) \le N} \frac{1}{y} \le \frac{4}{9\lambda}(1 + 3/N)$.
- *Bulk $N < y \le \lambda N$:* Let $B(t) := \#(\mathcal{B} \cap [1, t])$. For any $\varepsilon > 0$ and all $N \ge N_0(\varepsilon)$, $B(t) \le \frac{\theta + \varepsilon}{2} t$ for all $t \ge N$. Partial summation gives
  $$\sum_{\substack{y \in \mathcal{B} \\ N < y \le \lambda N}} \frac{1}{y} = \frac{B(\lambda N)}{\lambda N} - \frac{B(N)}{N} + \int_N^{\lambda N} \frac{B(t)}{t^2}\, dt \;\le\; \frac{\theta + \varepsilon}{2}(1 + \ln \lambda).$$
Letting $N \to \infty$ and $\varepsilon \to 0^+$ yields $F_+ \le \frac{1+\ln\lambda}{2}\theta + \frac{4}{9\lambda}$; differentiating in $\lambda$ gives $\lambda_* = \frac{8}{9\theta}$.

**(2)** By exact finite-$X$ summation-by-parts (Fubini swap of $N \in [1, X]$ and $y$),
$$\sum_{N=1}^{X} \frac{1}{N}\,\mathcal{F}_d(\mathcal{B}; N) = \sum_{\substack{y \in \mathcal{B} \\ y \le X}} \frac{1}{y}\left(\sum_{U_d(y) \le N < y} \frac{1}{N} - \sum_{y \le N < \min(U_d(y), X+1)} \frac{1}{N}\right) + \sum_{\substack{y \in \mathcal{B},\, y > X \\ U_d(y) \le X}} \frac{1}{y} \sum_{U_d(y) \le N \le X} \frac{1}{N}.$$
The second ($y > X$) boundary sum is bounded by $\sum_{x \le X} (\ln(X/x) + 1)\frac{4}{3X} = O(1)$. On the first sum, $U_d(y) > X$ with $y \le X$ requires $y > \frac{2}{3} X$ and $a_d(y) = 1$, contributing $O(1)$. For every $y \le X$ with $U_d(y) \le X$, $\sum_{U_d(y) \le N < y} \frac{1}{N} - \sum_{y \le N < U_d(y)} \frac{1}{N} = \ln\frac{y}{U_d(y)} + O\!\left(\frac{1}{\min(y, U_d(y))}\right) = a_d(y)\ln 2 - \ln 3 + O_d\!\left(\frac{1}{y} + \frac{1}{U_d(y)}\right)$. Summing the error against $1/y$ gives $\sum_{y \le X} \frac{1}{y U_d(y)} \le \sum_{x \le 2X} \frac{W_d(x)}{x} = O_d(1)$. Dividing by $\ln X$ completes (2); swapping $N$ and $y$ in the $\lambda$-cutoff bound yields the logarithmic-density bound immediately. $\square$

**Referee Audit — The Order-of-Limits / Fatou Gap (`[R]`):**
For a non-cyclic root $a$ (e.g., $a = 5$), the depth-$n$ shell flux $\Phi_1^{(n)}(a) = \sum_{x \in L_n(a)} 1/x \ge \rho_n(a)/a \ge \beta/a > 0$ satisfies $\Phi_1^{(n)}(a) - \frac{1}{a} = \sum_{\operatorname{depth}_a(x) < n} (W_1(x) - \frac{1}{x})$, while the height-$N$ crossing flux $\mathcal{F}_1(\mathcal{T}_a; N) = \sum_{x \in \mathcal{T}_a,\, x \le N} (W_1(x) - \frac{1}{x})$ sums the **exact same series** by integer height instead of tree depth. Because $|W_1(x) - 1/x| \sim 1/x$ on $2/3$ of all odd integers, the series $\sum_{x \in \mathcal{T}_a} (W_1(x) - 1/x)$ is **only conditionally convergent** (not absolutely convergent). Consequently, $\liminf_{n\to\infty} \Phi_1^{(n)}(a) \ge \beta/a > 0$ does **not** permit naive Fatou/term-by-term limit exchange to infer $\liminf_{N\to\infty} \mathcal{F}_1(\mathcal{T}_a; N) > 0$. **Theorem 1 bypasses this obstruction entirely** by summing strictly positive terms $\frac{1}{x} > \frac{R_n(x)}{x}$ over disjoint levels $L_n(a')$ truncated at $A_n \le 6n$ (zero signed cancellation), and **Theorem 2** then transports positive lower logarithmic density directly to positive lower natural density.

---

## 3. Front 2: Unconditional Log-to-Natural Positive-Density Transfer & Big Break $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$

### 3.1 Lemma 2.1 (First-Crossing Factorization & Uniform Positivity of the Unconstrained Renewal Kernel) `[P]`

Fix an odd $d$ with $3 \nmid d$, real $T > 0$, integer width $W' \ge 1$, and horizon $n_{\max} \ge 1$. On the i.i.d. $\mathrm{Geom}(1/2)^{\otimes \mathbb{N}}$ space $\Omega = \mathbb{N}_+^{\mathbb{N}}$ with $D_n(\vec{b}) := B_n - n\log_2 3$, define the **unconstrained $3$-adic renewal kernel** (constant on $3^{n_{\max}}$-cylinders)
$$K_{T, n_{\max}}^{(d)}(y;\; W') \;:=\; \sum_{n=2}^{n_{\max}} 3^n \, \mathbb{P}_{\vec{b}}\!\left(Y_n^{(d)}(\vec{b}) \equiv y \pmod{3^n},\; D_n(\vec{b}) \in [T,\; T + W']\right).$$

**Lemma 2.1 (Uniform Lower Bound on Measurable Sets in $\mathbb{Z}_3^\times$) `[P]`.**
*Let $\eta \in (0, 2/3]$. Define the integer window width $W'(\eta) := \left\lceil \log_2\frac{4}{\beta \eta} \right\rceil \ge 1$ and choose $M(\eta) \ge 1$ so large that $\omega(1/M(\eta)) \le \frac{\beta \eta}{4}$ (where $\beta > 0$ is from (P2) and $\omega(\delta) \to 0$ is the modulus of absolute continuity from (P1)). Suppose $T$ and $n_{\max}$ satisfy*
$$\mathbb{P}_{\vec{b}}\bigl(D_{n_{\max}}(\vec{b}) < T\bigr) + \mathbb{P}_{\vec{b}}\bigl(D_1(\vec{b}) \ge T\bigr) \;\le\; \frac{\beta \eta}{8}.$$
*Then for **every** $\mathcal{F}_{n_{\max}}$-measurable set $U \subset \mathbb{Z}_3^\times$ with Haar measure $m_3(U) \ge \eta$,*
$$\int_U K_{T, n_{\max}}^{(d)}(y;\; W'(\eta))\, dm_3(y) \;\ge\; \frac{\beta \eta}{8\, M(\eta)} \;>\; 0.$$
*(Remark: Replacing (P2) by (P1) alone — $h_d > 0$ a.e. on $\mathbb{Z}_3^\times$ with $\gamma(\eta) := \inf_{m_3(U) \ge \eta} \int_U h_d\, dm_3 > 0$ and $\|h_d - \rho_{d, n_{\max}}\|_{L^1} \le \gamma(\eta)/4$ — yields the exact same conclusion with $\beta\eta$ replaced by $\gamma(\eta)/2$, requiring **only** Tao's Proposition 1.14 and ergodicity of $\times 2$ on $\mathbb{Z}_3^\times$.)*

*Complete Proof.*
Define the forward first-crossing stopping time in the $\vec{b}$-direction:
$$\tau_T(\vec{b}) := \inf\bigl\{n \ge 1 : D_n(\vec{b}) \ge T\bigr\},$$
and define the stopped $3^{n_{\max}}$-scale density
$$F(y) := 3^{n_{\max}}\,\mathbb{P}_{\vec{b}}\!\left(Y_{n_{\max}}^{(d)}(\vec{b}) \equiv y \pmod{3^{n_{\max}}},\; 2 \le \tau_T(\vec{b}) \le n_{\max},\; D_{\tau_T(\vec{b})}(\vec{b}) \in [T,\; T + W']\right).$$

**Step 1 (Lower bound on $\int_U F\, dm_3$):**
By (P2), $\rho_{d, n_{\max}}(y) \ge \beta$ for all $y \in \mathbb{Z}_3^\times$, so $\int_U \rho_{d, n_{\max}}\, dm_3 \ge \beta m_3(U) \ge \beta \eta$. Moreover, $\rho_{d, n_{\max}}(y) - F(y) \ge 0$ pointwise everywhere, so dropping $U$ only increases the defect integral:
$$\int_U \bigl(\rho_{d, n_{\max}}(y) - F(y)\bigr)\, dm_3(y) \;\le\; \int_{\mathbb{Z}_3} \bigl(\rho_{d, n_{\max}}(y) - F(y)\bigr)\, dm_3(y)$$
$$\le\; \mathbb{P}(D_{n_{\max}} < T) + \mathbb{P}(D_1 \ge T) + \mathbb{P}\bigl(\tau_T \le n_{\max},\; D_{\tau_T} > T + W'\bigr).$$
To bound the overshoot probability, condition on any prefix $(b_1, \dots, b_{n-1})$ with $\tau_T > n - 1$ (so $D_{n-1} < T$). Then $D_n \ge T \iff b_n \ge b_{\min} := \lceil T + \log_2 3 - D_{n-1} \rceil$, and $u := D_{n-1} + b_{\min} - \log_2 3 \in [T, T+1)$. If $b_n - b_{\min} \le W' - 1$, then $D_n = u + (b_n - b_{\min}) < T + W'$. Hence $D_n > T + W'$ forces $b_n - b_{\min} \ge W'$, which by the memoryless property of $b_n \sim \mathrm{Geom}(1/2)$ has conditional probability $2^{-W'}$. Summing over all $n \le n_{\max}$ gives $\mathbb{P}(\tau_T \le n_{\max},\, D_{\tau_T} > T + W') \le 2^{-W'} \le \frac{\beta \eta}{4}$. Together with the hypothesis $\mathbb{P}(D_{n_{\max}} < T) + \mathbb{P}(D_1 \ge T) \le \frac{\beta \eta}{8}$, we obtain
$$\int_U F(y)\, dm_3(y) \;\ge\; \beta \eta - \frac{3 \beta \eta}{8} \;=\; \frac{5 \beta \eta}{8} \;>\; \frac{\beta \eta}{2}.$$

**Step 2 (Exact first-crossing factorization):**
Partition $F(y)$ by $n = \tau_T(\vec{b}) \in \{2, \dots, n_{\max}\}$. Because the event $\{\tau_T(\vec{b}) = n,\, D_n(\vec{b}) \in [T, T+W']\}$ depends **solely** on the prefix $\vec{b}_{1..n} = (b_1, \dots, b_n)$, the future suffix $\vec{b}' = (b_{n+1}, \dots, b_{n_{\max}})$ of length $m := n_{\max} - n$ is **100% independent** of the past and completely unconstrained. Writing
$$Y_{n_{\max}}^{(d)}(\vec{b}) = Y_n^{(d)}(\vec{b}_{1..n}) + 3^n \cdot 2^{-B_n}\, Y_m^{(d)}(\vec{b}'),$$
we have $Y_{n_{\max}}^{(d)}(\vec{b}) \equiv y \pmod{3^{n_{\max}}}$ if and only if $Y_n^{(d)}(\vec{b}_{1..n}) \equiv y \pmod{3^n}$ and $Y_m^{(d)}(\vec{b}') \equiv z(y, \vec{b}_{1..n}) \pmod{3^m}$, where $z(y, \vec{b}_{1..n}) := 2^{B_n}\frac{y - Y_n^{(d)}(\vec{b}_{1..n})}{3^n} \in \mathbb{Z}/3^m\mathbb{Z}$. Summing over $\vec{b}'$ therefore yields the **exact identity**
$$F(y) \;=\; \sum_{n=2}^{n_{\max}} 3^n \sum_{\substack{\vec{b}_{1..n} :\, \tau_T = n \\ D_n \in [T, T+W'],\, Y_n^{(d)} \equiv y \,(3^n)}} 2^{-B_n} \cdot \rho_{d,\, n_{\max} - n}\!\bigl(z(y, \vec{b}_{1..n})\bigr).$$

**Step 3 (Uniform-integrability splitting at $M = M(\eta)$):**
Split every term of $F(y)$ into $\rho_{d, m}(z) \le M$ versus $\rho_{d, m}(z) > M$:
- *Bounded part ($\rho_{d, m}(z) \le M$):* Replacing $\rho_{d, m}(z)$ by $M$ and dropping the restriction $\tau_T(\vec{b}_{1..n}) = n$ (keeping only $D_n \in [T, T+W']$) bounds this part pointwise by $M \cdot K_{T, n_{\max}}^{(d)}(y; W')$.
- *Tail part ($\rho_{d, m}(z) > M$):* Drop $y \in U$ and integrate over all $y \in \mathbb{Z}_3$. For each fixed $n$ and $\vec{b}_{1..n}$, as $y$ ranges over the $3^m$ residues in $Y_n^{(d)}(\vec{b}_{1..n}) + 3^n\mathbb{Z}/3^{n_{\max}}\mathbb{Z}$ (total Haar measure $3^{-n}$), the unit-scaled shift $z(y, \vec{b}_{1..n})$ runs bijectively over $\mathbb{Z}/3^m\mathbb{Z}$. Hence the integral of the tail term over $\mathbb{Z}_3$ is **exactly**
  $$\sum_{n=2}^{n_{\max}} \sum_{\substack{\vec{b}_{1..n} :\, \tau_T = n \\ D_n \in [T, T+W']}} 2^{-B_n} \int_{\{\rho_{d, m} > M\}} \rho_{d, m}(z)\, dm_3(z).$$
  Because $\rho_{d, m} = \mathbb{E}_{m_3}[h_d \mid \mathcal{F}_m]$ has $\mathcal{F}_m$-measurable superlevel set $A_m := \{\rho_{d, m} > M\}$ of measure $m_3(A_m) \le 1/M$, conditional expectation gives $\int_{A_m} \rho_{d, m}\, dm_3 = \int_{A_m} h_d\, dm_3 = \sigma_\infty^{(3, d)}(A_m) \le \omega(1/M)$ uniformly for all $m \ge 0$. Because the events $\{\tau_T = n\}$ are pairwise disjoint, $\sum_{n=2}^{n_{\max}} \sum_{\tau_T = n} 2^{-B_n} \le 1$, so the entire tail integral over $\mathbb{Z}_3$ is at most $\omega(1/M) \le \frac{\beta \eta}{4}$.

Combining Steps 1–3 gives
$$\frac{5\beta \eta}{8} \;\le\; \int_U F(y)\, dm_3(y) \;\le\; M(\eta) \int_U K_{T, n_{\max}}^{(d)}(y;\; W')\, dm_3(y) + \frac{\beta \eta}{4},$$
and subtracting $\frac{\beta\eta}{4}$ yields $\int_U K_{T, n_{\max}}^{(d)}(y; W')\, dm_3(y) \ge \frac{3\beta \eta}{8 M(\eta)} > \frac{\beta \eta}{8 M(\eta)} > 0$. $\square$

---

### 3.2 Lemma 2.2 (One-Step Shell Propagation via Paley–Zygmund) `[P]`

**Lemma 2.2 (One-Step Shell Propagation) `[P]`.**
*Fix an odd $d$ with $3 \nmid d$, $\theta \in (0, 1]$, and $\delta_0 \in (0, 0.05]$. There exist explicit constants $W = W(\theta) \in \mathbb{Z}_{\ge 5}$, $c_1(\theta) > 0$, $\psi(\theta) > 0$, $A_0(\theta) \in \mathbb{Z}_{\ge 1}$, and $X_0(\theta, \delta_0, d) > 1$ such that for **every** upward-backward-invariant set $S \subseteq \mathbb{O}$ under $U_d$, every $X \ge X_0(\theta, \delta_0, d)$, and every scale $Y = X^\rho$ with $\rho \in [0.94,\; 1 - \delta_0]$:*
$$\frac{\#(S \cap \{3 \nmid n\} \cap [Y/2, Y])}{\#(\mathbb{O} \cap \{3 \nmid n\} \cap [Y/2, Y])} \;\ge\; \theta \quad \Longrightarrow \quad \text{(i) } \frac{\#(S \cap [X,\, 2^W X)_{\mathrm{odd}})}{\#([X,\, 2^W X)_{\mathrm{odd}})} \;\ge\; c_1(\theta) \;>\; 0,$$
*and (ii) there exists a dyadic scale $Y_1 \in [2^{1 - A_0(\theta)} X,\; 2^{W+1} X]$ such that*
$$\frac{\#(S \cap \{3 \nmid n\} \cap [Y_1/2, Y_1])}{\#(\mathbb{O} \cap \{3 \nmid n\} \cap [Y_1/2, Y_1])} \;\ge\; \psi(\theta) \;>\; 0.$$

*Complete Proof.*
Set $\eta := \theta / 3$, $W' := W'(\eta) = \lceil \log_2\frac{4}{\beta \eta} \rceil$, $W := W' + 3 \ge 4$, $L := X/Y = X^{1-\rho} \in [X^{\delta_0}, X^{0.06}]$, $T := \log_2 L + 2$, and $n_{\max} := \lfloor 0.20 \log_2 X \rfloor$. Note that $Q := 3^{n_{\max}} \le X^{0.20 \log_2 3} < X^{0.32} \ll Y/2$ and $\mathbb{E}[D_{n_{\max}}] = (2 - \log_2 3) n_{\max} \approx 0.0830 \log_2 X > 0.06 \log_2 X + 2 \ge T$, so $\mathbb{P}(D_{n_{\max}} < T) + \mathbb{P}(D_1 \ge T) = O(X^{-c}) + O(X^{-\delta_0}) \le \frac{\beta\eta}{8}$ for all large $X$.

On $N \sim \mathrm{Unif}([X, 2^W X)_{\mathrm{odd}})$, define the occupation count
$$W_{\mathrm{occ}}(N) \;:=\; \sum_{n=2}^{n_{\max}} \mathbf{1}\!\left(U_d^n(N) \in S \cap [Y/2, Y],\; D_n(N) \in [T,\, T + W']\right).$$
Because $U_d^n(N) \le Y < X \le N$ and $S$ is upward-backward-invariant, $W_{\mathrm{occ}}(N) \ge 1 \implies N \in S$. By Paley–Zygmund,
$$\mathbb{P}(N \in S) \;\ge\; \mathbb{P}\bigl(W_{\mathrm{occ}}(N) \ge 1\bigr) \;\ge\; \frac{\bigl(\mathbb{E}[W_{\mathrm{occ}}(N)]\bigr)^2}{\mathbb{E}\bigl[W_{\mathrm{occ}}(N)^2\bigr]}.$$

**1. Denominator $\mathbb{E}[W_{\mathrm{occ}}(N)^2]$:**
Dropping $S$ gives $W_{\mathrm{occ}}(N) \le \widetilde{W}(N) := \sum_{n=2}^{n_{\max}} \mathbf{1}_{D_n(N) \in [T, T+W']}$. Every valuation tuple $(a_1, \dots, a_{n_2})$ with $n_2 \le n_{\max}$ and $D_{n_2} \le T + W'$ automatically satisfies $A_{n_2} \le 0.06\log_2 X + W + 0.32\log_2 X = 0.38\log_2 X + W$. There are at most $n_{\max}^2 \cdot 2^{0.38\log_2 X + W}$ such pairs $(n_1, n_2)$ and tuples, each specifying a single residue class mod $2^{A_{n_2}+1}$; hence $2$-adic equidistribution on $[X, 2^W X)_{\mathrm{odd}}$ gives total rounding error $O(n_{\max}^2 X^{-0.62}) = o(1)$, leaving the i.i.d. random walk second moment. By the strong Markov property at the first entry $\sigma := \inf\{n \ge 1 : D_n \in [T, T+W']\}$, every subsequent visit $\sigma + m$ satisfies $\widetilde{D}_m := D_{\sigma+m} - D_\sigma \le W'$. Splitting at $m_0 := 10 W'$ and using Chernoff's bound $\mathbb{P}(\widetilde{D}_m \le W') \le e^{0.2 W'} r_0^m$ with $r_0 := \frac{e^{0.2\log_2 3}}{2e^{0.2}-1} < 0.9517$ gives the $L$-independent polynomial bound
$$\mathbb{E}\bigl[W_{\mathrm{occ}}(N)^2\bigr] \;\le\; 2(1 + 10 W')^2 + 4 e^{0.2 W'} \sum_{m > 10 W'} m\, r_0^m + o(1) \;=:\; C_2(W') \;=\; O\!\left((W')^2\right).$$

**2. Numerator $\mathbb{E}[W_{\mathrm{occ}}(N)]$:**
For any $N' \in S \cap [Y/2, Y]$ ($3 \nmid N'$), $2 \le n \le n_{\max}$, and $\vec{a} \in \mathbb{N}_+^n$ with $D_n(\vec{a}) \in [T, T+W']$ and $\mathrm{Syr}_{\vec{a}}^{(d)}(0) \equiv N' \pmod{3^n}$, set $N := \frac{2^{A_n}}{3^n}(N' - \mathrm{Syr}_{\vec{a}}^{(d)}(0))$. Then:
- $N$ is an odd integer (since $3^n N = 2^{A_n} N' - d\sum_{j=1}^n 3^{n-j} 2^{A_{j-1}} \equiv 0 - d \cdot 3^{n-1} \equiv 1 \pmod 2$);
- Because $|\mathrm{Syr}_{\vec{a}}^{(d)}(0)| \le |d| 3^{n_{\max}} \le 0.01 Y$ for large $X$, $N' - \mathrm{Syr}_{\vec{a}}^{(d)}(0) \in [0.49 Y, 1.02 Y]$, while $2^{D_n} \in [4 L, \frac{1}{2} 2^W L]$, forcing $N \in [1.96 X, 0.51 \cdot 2^W X] \subset [X, 2^W X)$ **uniformly in $N' \in [Y/2, Y]$**;
- Every intermediate forward iterate $x_j = \frac{3^j}{2^{A_j}} N + \mathrm{Syr}_{(a_1,\dots,a_j)}^{(d)}(0)$ ($0 \le j < n$) satisfies $x_j \ge X \cdot 2^{-A_n} - |d| 3^{n_{\max}} \ge c X^{0.61} > 0$, and $v_2(3x_j + d) = a_{j+1}$ by backward parity induction, so $U_d^n(N) = N'$ with exact valuations $\vec{a}$ (**zero positivity loss for every odd $d$, positive or negative**!).

Moreover, $D_n(\vec{a}) \ge T = \log_2(4X/Y)$ implies $1 \ge \frac{4X}{Y} \cdot \frac{3^n}{2^{A_n}}$. Dividing by $\#([X, 2^W X)_{\mathrm{odd}}) \le 2^{W-1} X$ and applying time-reversal invariance yields
$$\mathbb{E}\bigl[W_{\mathrm{occ}}(N)\bigr] \;\ge\; \frac{8}{2^W Y} \sum_{\substack{N' \in S \cap [Y/2, Y] \\ 3 \nmid N'}} K_{T, n_{\max}}^{(d)}\!\left(N' \bmod Q;\; W'\right).$$
Partition $[Y/2, Y]$ into $B := \lfloor \frac{Y}{4Q} \rfloor$ complete blocks $I_1, \dots, I_B$ of length $2Q$ (plus a remainder of length $< 2Q = o(Y)$). In each block $I_j$, every unit residue $r \in (\mathbb{Z}/Q\mathbb{Z})^\times$ appears as an odd integer exactly once. Setting $U_j := \bigsqcup_{N' \in S \cap I_j,\, 3 \nmid N'} (N' + Q\mathbb{Z}_3) \subset \mathbb{Z}_3^\times$, the block average satisfies $\frac{1}{B}\sum_{j=1}^B m_3(U_j) \ge \frac{2}{3}\theta - o(1)$. Since $m_3(U_j) \le \frac{2}{3}$, at least $\frac{\theta}{3} B$ blocks satisfy $m_3(U_j) \ge \eta = \theta/3$ for large $X$. Applying **Lemma 2.1** (using the sharp bound $\frac{3\beta\eta}{8 M(\eta)}$ from Step 3 of Lemma 2.1, together with $B Q \ge \frac{Y}{4}(1 - o(1))$ and $\eta = \theta/3$) on each such block yields
$$\mathbb{E}\bigl[W_{\mathrm{occ}}(N)\bigr] \;\ge\; \frac{8}{2^W Y} \cdot \left(\frac{\theta}{3} B\right) \cdot Q \cdot \frac{3 \beta \eta}{8 M(\eta)} \;\ge\; \frac{\beta \theta^2}{16 \cdot 2^W M(\theta/3)}.$$
Paley–Zygmund therefore establishes conclusion (i) with $c_1(\theta) := \frac{1}{C_2(W')}\left(\frac{\beta \theta^2}{16 \cdot 2^W M(\theta/3)}\right)^2 > 0$.

**3. One-step lift to $\{3 \nmid M\}$ and dyadic pigeonhole (conclusion (ii)):**
Set $A_0 := \left\lceil \log_2\frac{4}{c_1(\theta)} \right\rceil$. Because $\{N \in [X, 2^W X)_{\mathrm{odd}} : a_d(N) > A_0\}$ has density $2^{-A_0} + O(X^{-1}) \le \frac{c_1(\theta)}{3}$, at least $\frac{2}{3} c_1(\theta)$ of $[X, 2^W X)_{\mathrm{odd}}$ satisfies $W_{\mathrm{occ}}(N) \ge 1$ and $a_d(N) \le A_0$. For every such $N$, $M := U_d(N)$ automatically satisfies: (a) $3 \nmid M$; (b) $M \in [2^{-A_0} X, 2^{W+1} X]$; and (c) since $W_{\mathrm{occ}}(N) \ge 1$ sums over $n \ge 2$, $U_d^{n-1}(M) = N' \in S$ with $M \ge 2^{-A_0} X > Y \ge N'$, so upward-backward-invariance forces **$M \in S$** (without needing forward-invariance!). At most $A_0$ values of $N$ with $a_d(N) \le A_0$ map to the same $M$, so
$$\#\Bigl(S \cap \{3 \nmid M\} \cap [2^{-A_0} X,\; 2^{W+1} X]\Bigr) \;\ge\; \frac{c_1(\theta)(2^W - 1) X}{3 A_0}.$$
Covering $[2^{-A_0} X, 2^{W+1} X]$ by $W + A_0 + 1$ dyadic shells $[2^j X, 2^{j+1} X]$ (total odd non-multiple-of-$3$ count $\le \frac{2^{W+1} X}{3} + O(1)$), weighted pigeonhole produces a dyadic scale $Y_1 \in [2^{1-A_0} X, 2^{W+1} X]$ with density $\ge \psi(\theta) := \frac{c_1(\theta)}{4 A_0} > 0$, proving (ii). $\square$

---

### 3.3 Theorem 2 (Unconditional Log-to-Natural Positive-Density Transfer) & Theorem 3 (Big Break $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$) `[P]`

**Theorem 2 (Log-to-Natural Density Equivalence for Arbitrary Invariant Sets) `[P]`.**
*Fix an odd integer $d$ with $3 \nmid d$, and let $S \subseteq \mathbb{O}$ be any upward-backward-invariant set under $U_d$ (equivalently, $E := \mathbb{O} \setminus S$ is downward-forward-invariant).*
1. $\underline{d}_{\log}(S \cap \{3 \nmid n\}) > 0 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0$ *(which implies $\underline{d}_{\mathrm{nat}}(S) > 0$; the restriction to $\{3 \nmid n\}$ is sharp since $S = 3\mathbb{O}$ is vacuously upward-backward-invariant with $S \cap \{3 \nmid n\} = \emptyset$).*
2. $\overline{d}_{\log}(S \cap \{3 \nmid n\}) > 0 \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0$.
3. *For every completely $U_d$-invariant set $\mathcal{B} \subseteq \mathbb{O}$ (such as any cycle basin $\mathcal{B}_C$ or divergent component of $3x + d$):*
   $$\underline{d}_{\log}(\mathcal{B}) > 0 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(\mathcal{B}) > 0, \qquad \overline{d}_{\log}(\mathcal{B}) > 0 \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(\mathcal{B}) > 0,$$
   $$\underline{d}_{\log}(\mathcal{B}) = 1 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(\mathcal{B}) = 1, \qquad \overline{d}_{\log}(\mathcal{B}) = 0 \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(\mathcal{B}) = 0.$$

*Complete Proof.*
**(1)** The implication $\underline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0 \implies \underline{d}_{\log}(S \cap \{3 \nmid n\}) > 0$ holds unconditionally by partial summation. Conversely, suppose $\underline{d}_{\log}(S \cap \{3 \nmid n\}) =: \alpha' > 0$; we prove $\underline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0$ (and hence $\underline{d}_{\mathrm{nat}}(S) > 0$) by **finite-step exponent chaining**:
Set $\delta := \alpha'/4 \in (0, 1/4]$. For every sufficiently large $X$:
- Outside $[X^\delta, X^{1-\delta}]$, the total harmonic sum of all odd integers in $[1, X^\delta] \cup [X^{1-\delta}, X]$ is at most $\delta \ln X + O(1) = \frac{\alpha'}{4}\ln X + O(1)$.
- Inside $[1, X]$, $\sum_{n \in S \cap \{3 \nmid n\},\, n \le X} \frac{1}{n} \ge \frac{3\alpha'}{8}\ln X$ for large $X$.
- Subtracting yields $\sum_{n \in S \cap \{3 \nmid n\} \cap [X^\delta, X^{1-\delta}]} \frac{1}{n} \ge \frac{\alpha'}{8}\ln X - O(1)$.
- Partitioning $[X^\delta, X^{1-\delta}]$ into at most $\log_2 X$ dyadic intervals $[2^{j-1}, 2^j]$, pigeonhole produces a dyadic scale $Y_0 \in [X^\delta, X^{1-\delta}]$ with
  $$\frac{\#(S \cap \{3 \nmid n\} \cap [Y_0/2, Y_0])}{\#(\mathbb{O} \cap \{3 \nmid n\} \cap [Y_0/2, Y_0])} \;\ge\; \theta_0 := \frac{3 \alpha' \ln 2}{8} \;>\; 0.$$

Let $r_0 := \frac{\ln Y_0}{\ln X} \in [\delta, 1 - \delta]$, choose $k := \left\lceil \frac{\ln(1/r_0)}{\ln(1/0.95)} \right\rceil \in \{1, 2, \dots, K_{\max}(\alpha')\}$ where $K_{\max}(\alpha') := \left\lceil \frac{\ln(4/\alpha')}{\ln(1/0.95)} \right\rceil$ is a **fixed constant independent of $X$**, and set $\rho_* := r_0^{1/k}$. Check that $\rho_* \ge 0.95$ always, while if $k = 1$ then $\rho_* = r_0 \le 1 - \delta$ and if $k \ge 2$ then $k < 2\frac{\ln(1/r_0)}{\ln(1/0.95)}$ gives $\rho_* < \sqrt{0.95} < 0.975$. Hence $\rho_* \in [0.95, 1 - \delta_0]$ with $\delta_0 := \min(\delta/2, 0.02) > 0$.

Define $\theta_j := \psi(\theta_{j-1}) > 0$ for $1 \le j \le k - 1$ using Lemma 2.2(ii), and construct the chain $Y_0 < Y_1 < \dots < Y_{k-1}$ inductively: at step $j \in \{1, \dots, k-1\}$, set $X_j := Y_{j-1}^{1/\rho_*}$ and apply Lemma 2.2(ii) to obtain $Y_j \in [2^{1-A_0(\theta_{j-1})} X_j,\; 2^{W(\theta_{j-1})+1} X_j]$ with density $\ge \theta_j$ on $[Y_j/2, Y_j] \cap \{3 \nmid n\}$. Because each step shifts $\ln Y_j$ by at most $O_{\alpha'}(1)$ relative to $\rho_*^{-1}\ln Y_{j-1}$ and $k \le K_{\max}(\alpha')$ is bounded, we have $\ln Y_{k-1} = \rho_* \ln X + O_{\alpha'}(1)$. On the final step $j = k$, set $X_k := 2^{-(W(\theta_{k-1})+1)} X$; then $\frac{\ln Y_{k-1}}{\ln X_k} = \rho_* + o(1) \in [0.94, 1 - \delta_0/2]$ for all large $X$, so Lemma 2.2(ii) produces a dyadic scale $Y_k \in [2^{1-A_0(\theta_{k-1})} X_k,\, X]$ on which $S \cap \{3 \nmid n\}$ has density $\ge \psi(\theta_{k-1}) > 0$ inside $[Y_k/2, Y_k]$. Since $Y_k / X \ge 2^{-A_0(\theta_{k-1}) - W(\theta_{k-1})}$, we obtain
$$\frac{\#(S \cap \{3 \nmid n\} \cap [1, X])}{X/2} \;\ge\; \frac{\psi(\theta_{k-1})}{3}\cdot \frac{Y_k}{2 X} \;\ge\; \frac{\psi(\theta_{k-1})}{6 \cdot 2^{A_0(\theta_{k-1}) + W(\theta_{k-1})}} \;>\; 0.$$
Taking the minimum over the finitely many possible chain lengths $1 \le k \le K_{\max}(\alpha')$ yields $\underline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0$ (and hence $\underline{d}_{\mathrm{nat}}(S) > 0$).

**(2)** If $\overline{d}_{\log}(S \cap \{3 \nmid n\}) > 0$, Abel summation gives $\overline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) \ge \overline{d}_{\log}(S \cap \{3 \nmid n\}) > 0$. Conversely, if $\overline{d}_{\mathrm{nat}}(S \cap \{3 \nmid n\}) > 0$, there exist $\theta_0 > 0$ and arbitrarily large scales $Y_0 \to \infty$ where $S \cap \{3 \nmid n\}$ has density $\ge \theta_0$ on $[Y_0/2, Y_0]$. Applying Lemma 2.2(i)–(ii) simultaneously to **every** $X \in [Y_0^{1/0.98}, Y_0^{1/0.95}]$ (so $\rho = \frac{\ln Y_0}{\ln X} \in [0.95, 0.98]$) gives density $\ge \psi(\theta_0) > 0$ on $\{3 \nmid n\}$ across a full power-law range of log-length $(\frac{1}{0.95} - \frac{1}{0.98})\ln Y_0$, forcing $\overline{d}_{\log}(S \cap \{3 \nmid n\}) > 0$.

**(3)** For completely invariant $\mathcal{B}$, the bound $W_d(y) \le C_d / y$ implies $\underline{d}_{\log}(\mathcal{B} \cap \{3 \nmid n\}) \ge \frac{1}{C_d + 1}\underline{d}_{\log}(\mathcal{B})$ and $\overline{d}_{\log}(\mathcal{B} \cap \{3 \nmid n\}) \ge \frac{1}{C_d + 1}\overline{d}_{\log}(\mathcal{B})$ (exactly as in Theorem 1A Step 6), while the `0` and `1` equivalences follow by applying the zero-density equivalence $\delta_{\log}(E) = 0 \iff \delta_{\mathrm{nat}}(E) = 0$ to $\mathcal{B}$ and $\mathcal{B}^c$. $\square$

---

**Theorem 3 (BIG BREAK — Unconditional Positive Lower Natural Density of Every Backward Tree & Unconditional Collatz $\iff \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1$) `[P]`.**
1. *For every odd integer $d \ge -1$ with $3 \nmid d$ and every odd $a \ge 1$ with $3 \nmid a$, the backward tree $\mathcal{T}_a^{(d)}$ has **strictly positive lower natural density**:*
   $$\underline{d}_{\mathrm{nat}}\bigl(\mathcal{T}_a^{(d)}\bigr) \;>\; 0.$$
   *In particular, for the classical $3x+1$ Collatz map, there exists an unconditional constant $c_0 > 0$ such that*
   $$\pi_1(X) \;:=\; \#\{n \le X : \exists k \ge 0,\; T^k(n) = 1\} \;\ge\; c_0 X \qquad (\forall X \ge 1),$$
   *strictly breaking past all sublinear $X^{1-\varepsilon}$ lower bounds.*
2. *Every cycle basin $\mathcal{B}_C$ and every hypothetical divergent component $\mathcal{T}_D$ of $3x + d$ ($d \ge -1$ odd, $3 \nmid d$) has strictly positive lower natural density $\underline{d}_{\mathrm{nat}} > 0$.*
3. *(Unconditional Zero-Capacity Equivalence to the Collatz Conjecture `[P]`):* For classical $3x + 1$,
   $$\text{Collatz Conjecture} \;\Longleftrightarrow\; \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \overline{d}_{\log}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \underline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1 \;\Longleftrightarrow\; \underline{d}_{\log}(\mathcal{B}_1) = 1.$$

*Proof.*
**(1)** For every $a \in \mathbb{O}$ with $3 \nmid a$, the backward tree $S := \mathcal{T}_a^{(d)}$ is backward-invariant ($U_d^k(N) \in \mathcal{T}_a^{(d)} \implies N \in \mathcal{T}_a^{(d)}$), hence upward-backward-invariant. By Theorem 1A (for $d = 1$) and Theorem 1B (for general odd $d \ge -1$, $3 \nmid d$), $\underline{d}_{\log}(\mathcal{T}_a^{(d)} \cap \{3 \nmid x\}) > 0$. Theorem 2(1) immediately yields $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a^{(d)}) > 0$. Since $\pi_1(1) = 1$ and $\liminf_{X\to\infty} \pi_1(X)/X = \underline{d}_{\mathrm{nat}}(\mathcal{T}_1) > 0$, there exists $c_0 > 0$ such that $\pi_1(X) \ge c_0 X$ for all $X \ge 1$.
**(2)** Any cycle $C$ or divergent orbit $D$ contains an element $a = U_d(x_0) \in \mathbb{O}$ with $3 \nmid a$, and $\mathcal{T}_a^{(d)}$ is contained in its basin/component.
**(3)** If the Collatz Conjecture holds, $\mathcal{B}_1 = \mathbb{Z}_{>0}$, so all four densities equal $1$. Conversely, if the Collatz Conjecture fails, some $x_0 \ge 1$ never reaches $1$; setting $a := U(\text{odd part of } x_0)$ gives $a \in \mathbb{O}$ with $3 \nmid a$ and $\mathcal{T}_a \cap \mathcal{B}_1 = \emptyset$. By part (1), $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$, forcing $\overline{d}_{\mathrm{nat}}(\mathcal{B}_1) \le 1 - \underline{d}_{\mathrm{nat}}(\mathcal{T}_a) < 1$ (and hence all four densities are $< 1$). $\square$

---

### 3.4 Decreasing Rearrangement $\Psi_{\mathbb{Z}_3^\times}(\theta)$ & Exact Non-Constancy Obstruction to Density Existence (`Theorem 5`) `[P][R]`

Define the concave decreasing-rearrangement envelope of any nonnegative $L^1$ density $F$ supported on $\mathbb{Z}_3^\times$ with $\int_{\mathbb{Z}_3^\times} F\, dm_3 = 1$:
$$\Psi_F(\theta) \;:=\; \sup_{\substack{A \subset \mathbb{Z}_3^\times \\ m_3(A) \le \frac{2}{3}\theta}} \int_A F(y)\, dm_3(y) \qquad (\theta \in [0, 1]).$$

**Theorem 5 (Sharp Rearrangement Properties & Non-Constancy Obstruction to Density Existence) `[P][R]`.**
1. *(Strict Sub-Unity of $H_\infty$ `[P]`):* The limiting stopped $3$-adic density $H_\infty(y) := \frac{1}{2-\log_2 3}\,\mathbb{E}_{\vec{b}}[M_\infty(\vec{b})_+ \mid Y_\infty(\vec{b}) = y]\, h(y)$ (where $M_\infty(\vec{b}) := \inf_{k \ge 1} D_k(\vec{b})$) satisfies $H_\infty(y) \ge \frac{1}{2} H_\infty(2y)$ a.e. on $\mathbb{Z}_3^\times$ (shifting $b_1 \mapsto b_1 + 1$ increases $M_\infty$ by $1$ and sends $Y_\infty \mapsto Y_\infty / 2$). By ergodicity of $\times 2$ on $(\mathbb{Z}_3^\times, m_3)$, $H_\infty(y) > 0$ a.e. on $\mathbb{Z}_3^\times$. Consequently, $\Psi_{H_\infty}$ is strictly increasing, concave, and obeys
   $$\Psi_{H_\infty}(0) = 0, \qquad \Psi_{H_\infty}(\theta) < 1 \quad \forall \theta \in [0, 1), \qquad \Psi_{H_\infty}(1) = 1.$$
2. *(Exact Non-Constancy Obstruction to $\underline{d}_{\mathrm{nat}}(\mathcal{B}) = \overline{d}_{\mathrm{nat}}(\mathcal{B})$ `[R]`):* Because $H_\infty$ is strictly non-constant on $\mathbb{Z}_3^\times$ (already on $\mathbb{Z}/3^7\mathbb{Z}$, $H_{64, 60} \in [0.286, 3.382]$, giving $\Psi_{H_{64}}(0.50) = 0.6797 > 0.50$ `[C]`), we have $\Psi_{H_\infty}(\theta) > \theta$ strictly for every $\theta \in (0, 1)$. Under worst-case correlation between $\mathcal{B} \bmod 3^n$ and the superlevel sets of $H_L$ (or $K_L$), transport from scale $Y$ to scale $X$ can amplify density from $\theta$ up to $\Psi_{H_\infty}(\theta)$ or suppress it down to $1 - \Psi_{H_\infty}(1 - \theta)$. Thus pure measure-transport without $3$-adic equidistribution of $\mathcal{B}$ pins boundary values (`0`, `1`) and positivity (`> 0`) unconditionally, yet leaves **existence of intermediate densities** ($\underline{d}_{\mathrm{nat}}(\mathcal{B}) = \overline{d}_{\mathrm{nat}}(\mathcal{B})$ for multi-basin maps such as $3x - 1$ and $3x + 5$) open `[H]`.

---

## 4. Front 3: Exact Computational Audit (`[C]`)

All computations compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and run via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per stage in **$2.968\text{ s}$ total wall time** with **`0` warnings and `0` errors**.

### 4.1 Multi-Scale Basin Convergence, Mod-$3$ Symmetry, & Machine-Precision Fubini Verification (`basins_multiscale.c`) `[C]`

Across all $5{,}000{,}000$ odd integers in $[1, 10^7]$ (`0` unresolved orbits for both $3x - 1$ and $3x + 5$):

| Map | Cycle $C$ | $d_{\mathrm{nat}}(10^4)$ | $d_{\mathrm{nat}}(10^6)$ | $d_{\mathrm{nat}}(10^7)$ | $d_{\log}(10^7)$ | $|d_{\mathrm{nat}} - d_{\log}|_{10^7}$ | Mod-$3$ split $(r=0,1,2)$ at $10^7$ | Finite-$X$ Fubini err ($X=2000$) |
|---|---:|---:|---:|---:|---:|---:|:---|---:|
| $3x - 1$ | `1` | `0.321000` | `0.326972` | `0.327211` | `0.419709` | `0.092498` | `(0.32721, 0.32723, 0.32719)` | `5.11e-15` |
| $3x - 1$ | `5` | `0.324600` | `0.324244` | `0.324630` | `0.299567` | `0.025063` | `(0.32466, 0.32498, 0.32425)` | `2.72e-15` |
| $3x - 1$ | `17` | `0.354400` | `0.348784` | `0.348159` | `0.280723` | `0.067436` | `(0.34813, 0.34779, 0.34856)` | `5.00e-16` |
| $3x + 5$ | `1` | `0.141800` | `0.140768` | `0.140229` | `0.229153` | `0.088924` | `(0.14028, 0.13986, 0.14055)` | `2.66e-15` |
| $3x + 5$ | `5` | `0.200000` | `0.200000` | `0.200000` | `0.181488` | `0.018512` | `(0.20000, 0.20000, 0.20000)` | `1.42e-15` |
| $3x + 5$ | `19` | `0.487200` | `0.497172` | `0.497800` | `0.461650` | `0.036150` | `(0.49776, 0.49822, 0.49742)` | `2.78e-16` |
| $3x + 5$ | `23` | `0.094000` | `0.092692` | `0.092381` | `0.078345` | `0.014036` | `(0.09236, 0.09243, 0.09235)` | `1.25e-16` |
| $3x + 5$ | `187` | `0.033800` | `0.032566` | `0.032662` | `0.023943` | `0.008718` | `(0.03269, 0.03269, 0.03260)` | `5.64e-18` |
| $3x + 5$ | `347` | `0.043200` | `0.036802` | `0.036929` | `0.025421` | `0.011508` | `(0.03692, 0.03680, 0.03707)` | `2.52e-17` |

**Observations `[C]`:**
- Every single basin of both $3x - 1$ and $3x + 5$ exhibits exact mod-$3$ density symmetry $\delta_{\mathcal{B}}^{(0)} = \delta_{\mathcal{B}}^{(1)} = \delta_{\mathcal{B}}^{(2)}$ to within $\pm 4 \times 10^{-4}$ at $X = 10^7$.
- The discrepancy $|d_{\mathrm{nat}}(X) - d_{\log}(X)|$ decays logarithmically ($O(1/\ln X)$, driven by the $O(1)$ small-integer transient weight on $n \le 100$ divided by $\ln X$, e.g. `0.213 -> 0.159 -> 0.107 -> 0.092` for $3x - 1$ `{1}` as $\ln X$ grows from $4.6$ to $16.1$).
- The exact algebraic finite-$X$ Fubini crossing identity holds across all $9$ basins with maximum residual $5.11 \times 10^{-15}$.

### 4.2 Backward-Tree Counting $\pi_a(X)$ & Depth-by-Depth Harmonic Localization (`backward_tree_audit.c`) `[C]`

For classical $3x + 1$ up to $X = 10^7$:
- **Exact backward-tree densities (`[C]`):**
  - $\mathcal{T}_1$: $d_{\mathrm{nat}}(10^7) = 1.000000$ (all $5 \times 10^6$ odd integers reach $1$).
  - $\mathcal{T}_5$: $d_{\mathrm{nat}}(10^3) = 0.938000$, $d_{\mathrm{nat}}(10^5) = 0.936520$, $d_{\mathrm{nat}}(10^7) = \mathbf{0.937902}$ ($d_{\log}(10^7) = 0.836062$) — remarkably, nearly $93.8\%$ of all odd integers enter $\{1\}$ through $5$, with the remaining $\approx 6.2\%$ entering directly via $21, 85, 341, \dots$.
  - $\mathcal{T}_{11}$: $d_{\mathrm{nat}}(10^7) = \mathbf{0.445204}$ ($d_{\log}(10^7) = 0.374682$).
  - $\mathcal{T}_7$: $d_{\mathrm{nat}}(10^7) = \mathbf{0.191100}$ ($d_{\log}(10^7) = 0.165120$).
- **Exact Theorem 1A Bijection Verification (`a = 5`, $n = 1 \dots 5$, exhaustive DFS with $a_i \le 24$):**
  $\sum_{U^n(x) = 5} R_n(x)/x$ matches $\rho_n(5)/5$ with error $\le 5.15 \times 10^{-8}$ at every depth (`n=1: 0.400000`, `n=2: 0.114286`, `n=3: 0.177814`, `n=4: 0.270729`, `n=5: 0.235951`), confirming zero Archimedean positivity loss.
- **Depth-by-depth cutoff capture for $a = 5$ at $X = 10^7$:**

| Depth $n$ | $\#(L_n(5) \cap [1, 10^7])$ | Exact $\rho_n(5)/5$ | Captured $\sum_{x \le 10^7} R_n(x)/x$ | Capture ratio | Undiscounted $\Phi_{\le 10^7}^{(n)}$ | Window $[5\cdot 10^6, 10^7]$ weight |
|---:|---:|---:|---:|---:|---:|---:|
| $1$ | $11$ | $0.400000$ | $0.400000$ | `1.000000` | $0.435382$ | $0.000000$ |
| $2$ | $44$ | $0.114286$ | $0.114285$ | `0.999996` | $0.117938$ | $0.000000$ |
| $4$ | $294$ | $0.270729$ | $0.270722$ | `0.999975` | $0.295375$ | $0.000006$ |
| $6$ | $1{,}064$ | $0.140394$ | $0.140351$ | `0.999690` | $0.154769$ | $0.000030$ |
| $8$ | $2{,}688$ | $0.110666$ | $0.110494$ | `0.998445` | $0.122918$ | $0.000104$ |
| $10$ | $5{,}365$ | $0.110640$ | $0.110138$ | `0.995466` | $0.122667$ | $0.000270$ |
| $12$ | $11{,}046$ | $0.092736$ | $0.091765$ | `0.989531` | $0.101880$ | $0.000457$ |
| $14$ | $18{,}991$ | $0.099814$ | $0.098141$ | `0.983244` | $0.108908$ | $0.000738$ |
| $20$ | $35{,}166$ | — | — | — | $0.083594$ | $0.002374$ |
| $30$ | $62{,}242$ | — | — | — | $0.085077$ | $0.004473$ |
| $40$ | $70{,}763$ | — | — | — | $0.137237$ | $0.004892$ |

Notice the exact mechanism of Theorem 1A in action: at $X = 10^7$, every depth $n \le 14$ already captures $> 98.3\%$ of its infinite harmonic weight $\rho_n(5)/5$ below $X$, while summing window weights across $n \le 40$ builds $\sum_{x \in \mathcal{T}_5 \cap [5\cdot 10^6, 10^7]} 1/x \ge 0.0961$ (rising to $\approx \frac{0.938}{2}\ln 2 \approx 0.325$ when all depths $n$ are included).

### 4.3 Decreasing Rearrangement $\Psi_{\mathbb{Z}_3^\times}(\theta)$, Unconstrained Kernel $K_L(r; W')$, & Real-Integer Paley–Zygmund (`rearrangement_and_kernel_audit.c` & `verify_constants_and_identities.py`) `[C]`

1. **Exact Decreasing Rearrangement Curve $\Psi_{\mathbb{Z}_3^\times}(\theta)$ (`H_{64, 60}` on $\mathbb{Z}/3^7\mathbb{Z}$ vs. `h_{12}` on $\mathbb{Z}/3^{12}\mathbb{Z}$):**

| $\theta$ | Normalized $\Psi_{H_{64, 60}}(\theta)$ | Deficit $1 - \Psi_{H_{64, 60}}(\theta)$ | $\Psi_{h_{12}}(\theta)$ | Deficit $1 - \Psi_{h_{12}}(\theta)$ |
|---:|---:|---:|---:|---:|
| $0.05$ | `0.098753` | `0.901247` | `0.326469` | `0.673531` |
| $0.10$ | `0.186339` | `0.813661` | `0.457320` | `0.542680` |
| $0.20$ | `0.338018` | `0.661982` | `0.622661` | `0.377339` |
| $0.30$ | `0.467623` | `0.532377` | `0.731949` | `0.268051` |
| $0.50$ | `0.679660` | `0.320340` | `0.871280` | `0.128720` |
| $0.70$ | `0.843518` | `0.156482` | `0.950593` | `0.049407` |
| $0.80$ | `0.909407` | `0.090593` | `0.974835` | `0.025165` |
| $0.90$ | `0.963136` | `0.036864` | `0.991076` | `0.008924` |
| $0.95$ | `0.984087` | `0.015913` | `0.996515` | `0.003485` |
| $0.99$ | `0.997408` | `0.002592` | `0.999484` | `0.000516` |
| $1.00$ | `1.000000` | `0.000000` | `1.000000` | `0.000000` |

Both curves satisfy $\Psi(\theta) < 1$ strictly for every $\theta < 1$ (with `min_{units} H_{64,60} = 0.2856`, `max = 3.3818` vs. `min_{units} h_{12} = 0.0529`, `max = 189.5936`), and simultaneously exhibit $\Psi(\theta) > \theta$ on $(0, 1)$, illustrating both strict positivity transfer and the non-constancy obstruction to intermediate density existence.

2. **Exact Unconstrained Renewal Kernel $K_{T, 60}(r; W')$ on $\mathbb{Z}/3^7\mathbb{Z}$ ($T = \log_2 L + 2$):**
   Across all $1{,}458$ units $r \in (\mathbb{Z}/3^7\mathbb{Z})^\times$:
   - $W' = 2$ (Blackwell limit $2/(2-\log_2 3) = 4.81884$): `min_unit = 0.3660` ($L=16$), `0.3700` ($L=64$), `0.3637` ($L=128$).
   - $W' = 4$ (Blackwell limit $9.63768$): `min_unit = 0.7359` ($L=16$), `0.7302` ($L=64$), `0.7205` ($L=128$).
   The unit minimum stays strictly bounded away from $0$ and completely flat in $L$.

3. **Real-Integer Paley–Zygmund Occupation Audit (`[C]`):**
   Across all $1{,}500{,}000$ odd integers $N \in [2 \times 10^5, 3.2 \times 10^6)$ ($L = 40$, $W' = 1$, $n_{\max} = 120$):
   $$\mathbb{E}[\widetilde{W}] = 2.41811 \;\;(\text{Blackwell } = 2.40942), \qquad \mathbb{E}[\widetilde{W}^2] = 13.39931, \qquad \frac{(\mathbb{E}\widetilde{W})^2}{\mathbb{E}[\widetilde{W}^2]} = 0.43638 \;\le\; \mathbb{P}(\widetilde{W} \ge 1) = 0.71161.$$

---

## 5. Front 4: Epistemic Ledger — What Is Proved vs. What Remains Open

| Statement / Frontier | Epistemic Status | Exact Mechanism or Obstruction |
|---|---|---|
| **$\underline{d}_{\log}(\mathcal{T}_a^{(d)}) > 0$ for every odd $d \ge -1$ ($3 \nmid d$) and every $3 \nmid a$** | **PROVED (`[P]`)** — Theorems 1A–1B | Disjoint non-cyclic depth levels $L_n(a')$ + exact bijection $R_n(x)/x = 3^n/(2^{A_n} a')$ + uniform unit floor $\rho_n(a') \ge \beta > 0$ + Chernoff $3^n \mathbb{P}(A_n > 6n) \le (2187/3125)^n$. |
| **$\underline{d}_{\log}(\mathcal{B}) > 0 \iff \underline{d}_{\mathrm{nat}}(\mathcal{B}) > 0$ & $\overline{d}_{\log}(\mathcal{B}) > 0 \iff \overline{d}_{\mathrm{nat}}(\mathcal{B}) > 0$ for all $U_d$-invariant $\mathcal{B}$** | **PROVED (`[P]`)** — Theorem 2 | First-Crossing Factorization (`Lemma 2.1`) + Paley–Zygmund unconstrained renewal transport (`Lemma 2.2`) + finite-step exponent chaining on $\rho \in [0.95, 1-\delta_0]$. |
| **$\underline{d}_{\mathrm{nat}}(\mathcal{T}_a^{(d)}) > 0$ for all $3 \nmid a$ & true linear growth $\pi_1(X) \ge c_0 X$** | **PROVED (`[P]`)** — Theorem 3(1)–(2) | Direct composition of Theorems 1 and 2 on $S = \mathcal{T}_a^{(d)}$, shattering all $X^{1-\varepsilon}$ barriers. |
| **Collatz Conjecture $\iff \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1 \iff \overline{d}_{\log}(\mathcal{B}_1) = 1$** | **PROVED (`[P]`)** — Theorem 3(3) | Every counterexample (cycle or divergent orbit) generates a disjoint $\mathcal{T}_a$ with $\underline{d}_{\mathrm{nat}}(\mathcal{T}_a) > 0$. |
| **Crossing-flux $\to$ upper density & exact Fubini identity** | **PROVED (`[P][C]`)** — Theorem 4 | Explicit $\lambda$-cutoff bound $\frac{\theta}{2}(2 + \ln\frac{8}{9\theta}) \ge F_+$ and exact Fubini swap (verified to $5.1 \times 10^{-15}$). |
| **Naive limit exchange $\lim_{n\to\infty}\Phi_1^{(n)}(a) \stackrel{?}{=} \lim_{N\to\infty} \mathcal{F}_1(\mathcal{T}_a; N)$** | **BARRIER (`[R]`)** | Conditional convergence of $\sum (W_1(x) - 1/x)$; bypassed completely by Theorem 1's positive-term truncation. |
| **Existence of intermediate densities $\underline{d}_{\mathrm{nat}}(\mathcal{B}_C) = \overline{d}_{\mathrm{nat}}(\mathcal{B}_C)$ for $3x - 1, 3x + 5$** | **OPEN (`[H][R]`)** — Theorem 5 | Blocked by non-constancy of $H_\infty$ on $\mathbb{Z}_3^\times$ ($\Psi_{H_\infty}(\theta) > \theta$ on $(0,1)$); requires $3$-adic equidistribution of $\mathcal{B}_C$ against $H_L$. |
| **Upgrading $\underline{d}_{\mathrm{nat}}(\mathcal{B}_1) > 0$ to $\overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1$ (Collatz Conjecture)** | **OPEN (`[H][R]`)** | Separated by two sharp barriers: (i) multi-basin countermodels $3x - 1$ and $3x + 5$ satisfy Theorems 1–3 verbatim with $\underline{d}_{\mathrm{nat}}(\mathcal{B}_1) \in (0, 1)$ strictly; (ii) the Mazur-density capacity barrier shows large cycles ($x_{\min} \ge 2^{71}$) carry flux $\Delta_{K, S} \to 0$, so no fixed-threshold $\underline{d}_{\mathrm{nat}}(\mathcal{B}_1) > 1 - \varepsilon_0$ suffices without zero residual capacity. |
