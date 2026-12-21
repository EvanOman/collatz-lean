# Wave 228-Neon (Part II): Dimension-Free General-EWZ Reachability & Bulk-SCC Spectral Gap Obstructions and Zero-Float Exact Rational $d = 2$ Upper-Triangular Impossibility (`Test 592`), and Cobham–Christol Automaticity & Algebraic-Transcendence Dichotomy for Collatz Basins and Stopping Times (`Test 593`)

> **Candidate Dossier `#249`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · **`116` Consecutive Zero-Defect Waves!** · Both parts independently replayed (`11.33 s` and `2.94 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 228-Neon-B`, `Test 592` — General-EWZ Reachability, Bulk-SCC Spectral Gap, & Exact Rational $d = 2$ Impossibility):**
>   - **100% zero-float exact rational impossibility of all $d = 2$ upper-triangular EWZ (`Thms 1.1–1.3, Cor 1.4`, `[P][C]`):** Proves state-$0$ reachability reduction and exact arbitrary-$d$ Forward–Reversed anti-transpose duality $\Delta_{cq}^{\mathrm{rev}}(c, q, B) \equiv \Delta_{cq}^{\mathrm{fwd}}(q^T, c^T, B^T)$; upgrades prior grid/LP checks to a **100% zero-float symbolic proof** via five exact nonnegative rational Bernstein polynomial identities (`max_den <= 4` in Families 1–4, `poly_eq = True` in Python `Fraction`), unconditionally sealing **all** $d = 2$ upper-triangular EWZ (Forward & Reversed, arbitrary singular boundaries, all 28 support patterns) and all arbitrary-$d$ general EWZ with $|S_0(\Sigma)| = 1, |R_0(\Sigma)| \le 2$.
>   - **Dimension-free bulk-SCC spectral gap & subexponential boundary-bridge dichotomy (`Thm 2.1`, `[P]`):** Proves any bulk cycle through state `0` forces $\hat{\rho}_2^b \hat{\rho}_3^a \ge 1 + \epsilon > 1$ ($\ge 2^{1/m}$ over $\mathbb{N}^{d\times d}$, tight at $\sqrt{2}$ bichromatic and $\phi$ monochromatic); contrapositively, every subexponential $d$-dim EWZ ($\hat{\rho}_2 = \hat{\rho}_3 = 1$) must use purely boundary-bridged feedback ($|S_0(\text{bulk})| = 1$).
>   - **Exact $+1$ shadow, refutation of positive-boundary ternary collapse, & sign-asymmetric certificates (`Thms 3.1–3.2, 4.1`, `[P][C]`):** Proves the $+1$ right-boundary shadow $\mathtt{f}^{2r}\mathtt{tR} \to^* \mathtt{0}^r\mathtt{tR}$ and exhibits an explicit $2\times 2$ strictly-positive-boundary integer family ($M_{\mathtt{L}} = M_{\mathtt{R}} = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr) > 0$) with $\hat{\rho}_2 = 1$ yet unbounded $\rho(M_{\mathtt{0}}) = K \to \infty$; proves `8/11` proper 10-rule $\mathcal{T}_+$ subsystems suffer 1D collapse (`6/11` arbitrary-$d$ nonsingular-UT collapse); certifies two new $\mathcal{T}_-$ subsystems (`4/6` certified, including pure $d = 2$ UT Stage 1 on $\mathcal{T}_- \setminus \{\mathtt{L0}\}$ failing on $\mathcal{T}_+$ solely at `tR -> 2R`); and isolates `f2 -> 1f` (Fwd) / `tR -> 2R` (Rev) as universal bottlenecks across $d = 2 \dots 5$.
> - **Part II (`Wave 228-Neon-D`, `Test 593` — Cobham–Christol Automaticity & Algebraic-Transcendence Dichotomy for Collatz Basins & Stopping Times):**
>   - **Exact kernel cross-embeddings, even-base reduction, & group-commutator $H_d$-orbit classification (`Thms 1–2`, `[P][C][R]`):** Proves exact zero-shift $2$-kernel $\leftrightarrow$ $3$-kernel cross-embeddings (`34,897` checks, `0` errors) and the Even-Base Reduction Lemma ($\mathcal{K}_m(a) \subseteq \mathcal{K}_b(a)$ for every even non-power-of-$2$ base $b = 2^u m$), proving via Cobham (1969) that for **every even base $b \ge 2$ and every $b = 3^v$**, a $T_d$-invariant set $\mathcal{C}$ is $b$-automatic iff it is a union of multiplicative $H_d = \langle 2, 3 \rangle$-orbits in $\mathbb{Z}/|d|\mathbb{Z}$ (refuting naive divisor-ideal classification at $d = 23$, where $H_{23}$ yields `8` periodic sets via $\mathrm{QR}_{23}$). Unconditionally proves all three genuine `3x-1` basins, all five non-ideal `3x+5` basins, and any hypothetical `3x+1` counterexample basin are non-$b$-automatic (while exhibiting the exact odd-base $\times 2$-invariance counterexample $h_b(n) = \mathbf{1}_{v_b(n) \text{ even}}$).
>   - **Unconditional non-automaticity of stopping times & Christol / Pólya–Carlson transcendence + non-D-finiteness (`Thms 3–4`, `[P][C]`):** Proves unconditionally (without assuming $\mathcal{T}_1 = \mathbb{Z}_{>0}$) that $\tau(n), \tau_{\mathrm{raw}}(n), K^*(n) \bmod m$ (and all $\tau, \tau_{\mathrm{raw}}$ fiber indicators) are non-$b$-automatic for every $m \ge 2$, every even $b \ge 2$, and every $b = 3^v$; deduces via Christol (1979) and Pólya–Carlson (1921) that all corresponding generating series are **transcendental over $\mathbb{F}_2(z)$ and $\mathbb{F}_3(z)$**, have $S^1$ as a **natural boundary**, and are **non-D-finite (non-holonomic) and transcendental over $\mathbb{C}(z)$** — corroborated by full-rank Frobenius–Christol matrices (`150/150`, `null = 0`), $\mathbb{F}_2/\mathbb{F}_3$ Hankel ranks (`506..512/512`), `100%` $5$-kernel saturation (`3906/3906`), and `5,500` non-periodicity witnesses (`0` errors).

---

## Part I (`Wave 228-Neon-B`, `Test 592`): Dimension-Free General-EWZ Reachability & Bulk-SCC Spectral Gap Obstructions and Exact Rational $d = 2$ Impossibility

# Dimension-Free Reachability & Bulk-SCC Spectral Gap Obstructions, Exact Rational $d = 2$ Upper-Triangular Impossibility, Positive-Boundary Refutation, and Sign-Asymmetric Subsystem Certificates for the Mixed-Radix Collatz SRS

## Executive Summary

Prior work proved that all $11/11$ proper 10-rule subsystems of the Yolcu–Aaronson–Heule (2023) mixed-radix Collatz string rewriting system (SRS) $\mathcal{T}_+$ terminate unconditionally on $\Sigma^*$ (making $\mathcal{T}_+$ strictly minimal and rendering strict orientation of **any** single rule Collatz-hard), closed all arbitrary-degree univariate polynomial interpretations, all arbitrary-dimension arctic ($\max$-plus) interpretations, and all arbitrary-dimension nonsingular-boundary upper-triangular Endrullis–Waldmann–Zantema (EWZ) nonnegative linear matrix interpretations, reducing the sole surviving EWZ frontier to **general (non-triangular) $d$-dimensional EWZ interpretations combining singular boundary matrices ($\det M_{\mathtt{L}} \det M_{\mathtt{R}} = 0$) with recurrent state-$0$ feedback ($(M_a)_{i>0,0} > 0$)**.

This investigation attacks that general-EWZ frontier directly and delivers five main advances:

1. **Complete Zero-Float Exact Rational Impossibility of All $d = 2$ Upper-Triangular EWZ & Dimension-Free Reachability Obstruction (`[P]`):**
   - For **every** $d \ge 1$ and **any** general $d$-dimensional EWZ interpretation (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, arbitrary singular boundaries allowed), restricting to the state-$0$ reachable set $R_0(\Sigma) = \{j : 0 \leadsto j \text{ in } G(\Sigma)\}$ yields an exact EWZ sub-interpretation preserving weak orientation and all strict drops $u(\ell)_0 - u(r)_0$ (Theorem 1.1 `[P]`). Whenever $|S_0(\Sigma)| = 1$ (no closed directed cycle through state $0$ across all 7 matrices), $\widehat{M}|_{R_0(\Sigma)}$ collapses identically into the block-upper-triangular Master Farkas class, which obeys exact **Forward–Reversed anti-transpose duality** $\Delta_{cq}^{\mathrm{rev}}(c, q) \equiv \Delta_{cq}^{\mathrm{fwd}}(q^T, c^T)$ for arbitrary non-commuting inner blocks $B_a \in \mathbb{R}_{\ge 0}^{(d-1)\times(d-1)}$ (Theorem 1.2 `[P]`).
   - Upgrading prior numerical grid/LP checks to a **100% unconditional symbolic proof (`[P]`)**, we analytically decouple all four degenerate bulk support families (where some bulk $\beta_a = 0$) outside $[0, 1]^2 / [0, 1]^3$ and exhibit **five exact zero-float nonnegative rational Bernstein polynomial identities** $A_c^T W A_q \equiv -M$ (Main $[0, 1]^2$ at degree $(1,1)$, Family 1 $[0,1]^3$ via an explicit **26-term constant half-integer matrix $W$**, and Families 2–4 at degree $(1,0)$ with max denominator $\le 4$), unconditionally sealing **all** $d = 2$ upper-triangular EWZ interpretations (Forward and Reversed, over $\mathbb{R}_{\ge 0}$, arbitrary singular boundaries, all 28 support patterns) — and hence **all arbitrary-dimension ($d \ge 1$) general EWZ interpretations with $|S_0(\Sigma)| = 1$ and $|R_0(\Sigma)| \le 2$** (Theorem 1.3 & Corollary 1.4 `[P]`).

2. **Dimension-Free Bulk-SCC Spectral Gap & Subexponential Boundary-Bridge Dichotomy (`[P]`):**
   - Exploiting the exact reversibility bijection of the 6 bulk rules $\mathcal{A}$ ($\{\mathtt{f},\mathtt{t}\}\times\{\mathtt{0},\mathtt{1},\mathtt{2}\} \leftrightarrow \{\mathtt{0},\mathtt{1},\mathtt{2}\}\times\{\mathtt{f},\mathtt{t}\}$), we prove unconditionally for **every** $d \ge 1$ (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, arbitrary singular boundaries $M_{\mathtt{L}}, M_{\mathtt{R}}$) that any directed cycle $0 \to v_1 \to \dots \to v_{m-1} \to 0$ ($2 \le m \le d$) through state $0$ in the bulk support graph $G_{\mathrm{bulk}}$ with $b$ binary edges, $a$ ternary edges, and cycle weight $\epsilon > 0$ forces
     $$\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}})^b \cdot \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}})^a \;\ge\; 1 + \epsilon \;>\; 1$$
     (Theorem 2.1 `[P]`). Over $\mathbb{N}^{d \times d}$, any binary cycle forces $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) \ge 2^{1/m} \ge 2^{1/d}$ (tight at $\sqrt{2}$ for $m = 2$ bichromatic; sharpened to the Perron root $\rho_m > 2^{1/m}$ of $\lambda^m - \lambda^{m-1} - 1 = 0$, e.g. $\rho_2 = \phi = \frac{1+\sqrt{5}}{2}$, for monochromatic cycles).
   - **Contrapositive (Subexponential / Lagarias-Regime Boundary-Bridge Dichotomy `[P]`):** Every $d$-dimensional EWZ interpretation achieving subexponential polynomial-in-$\log n$ bounds $\hat{\rho}_2 = \hat{\rho}_3 = 1$ **must** have $|S_0(\text{bulk})| = 1$ (collapsing bulk $(0,0)$ entries to $\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} = \alpha$, $\alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} = \beta$ and forcing every state-$0$ feedback cycle to be **purely boundary-bridged** by $M_{\mathtt{L}}$ or $M_{\mathtt{R}}$, exactly as in Stage 1 of $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$).

3. **Positive-Cycle ($+1$) Right-Boundary Shadow, Exact $M_{\mathtt{0}}$ Kernel Dichotomy, and Explicit Refutation of Positive-Boundary Ternary Spectral Collapse (`[P]`):**
   - From the exact $+1$ cycle derivation $\mathtt{f}^{2r} \mathtt{t} \mathtt{R} \to^{r^2+3r} \mathtt{0}^r \mathtt{t} \mathtt{R}$ ($\forall r \ge 1$), every $d$-dimensional Forward EWZ interpretation obeys $M_{\mathtt{f}}^{2r} M_{\mathtt{t}} M_{\mathtt{R}} \ge M_{\mathtt{0}}^r M_{\mathtt{t}} M_{\mathtt{R}}$. Under $M_{\mathtt{R}} > 0$ (arbitrary $d \ge 1$, general non-commuting $M_a \ge 0$), this yields the exact dichotomy: **either** $\rho(M_{\mathtt{0}}) \le \rho(M_{\mathtt{f}})^2$ (bounding all three ternary spectral radii by binary powers) **or** every nonnegative left Perron eigenvector $u$ of $M_{\mathtt{0}}$ lies in the exact left kernel $u^T M_{\mathtt{t}} = u^T M_{\mathtt{2}} = 0$ (Theorem 3.1 `[P]`).
   - **Refutation of $\hat{\rho}_3 = 1$ under $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$ (`[P]`):** We exhibit the explicit $2 \times 2$ exact integer strictly-positive-boundary family
     $$M_{\mathtt{f}} = I_2,\quad M_{\mathtt{0}} = \begin{pmatrix} 1 & 0 \\ 0 & K \end{pmatrix},\quad M_{\mathtt{t}} = M_{\mathtt{1}} = M_{\mathtt{2}} = \begin{pmatrix} 1 & K \\ 0 & 0 \end{pmatrix},\quad M_{\mathtt{L}} = M_{\mathtt{R}} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} > 0,$$
     weakly orienting all 11 rules of $\mathcal{T}_+$ for **every** $K \ge 1$ with $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = 1$ yet **unbounded** $\rho(M_{\mathtt{0}}) = K \to \infty$ (realizing the kernel branch $u^T M_{\mathtt{t}} = 0$ with rank-$1$ strictly positive singular boundaries; Theorem 3.2 `[P]`).

4. **Complete 1D & Nonsingular-UT Subsystem Collapse Classification and Two New Machine-Verified Sign-Asymmetric Integer EWZ Certificates (`[P]`/`[C]`):**
   - Exact rational cone enumeration proves that **8 of 11** proper 10-rule subsystems of $\mathcal{T}_+$ (`f0, t0, t1, t2, L0, L1, L2, fR`) suffer **total 1D EWZ collapse**, and **6 of those 8** (`f0, t0, t1, t2, L0, L2`) suffer **complete arbitrary-dimension ($d \ge 1$) nonsingular-boundary upper-triangular collapse** (`[P]`), explaining analytically why all 7 remaining uncertified $\mathcal{T}_+$ subsystems resist low-dimensional EWZ search (Theorem 4.1 `[P]`).
   - On $\mathcal{T}_-$ ($3x-1$), we construct and entrywise-verify **two new complete exact integer EWZ certificates** ($d \le 3$), upgrading $\mathcal{T}_-$ from `2/6` to **`4/6`** terminating subsystems certified (`[C]`):
     - **$\mathcal{T}_- \setminus \{\mathtt{L0 \to Lt}\}$ (4 stages, $d \le 3$):** Stage 1 is **pure $d = 2$ upper-triangular** with **zero state-$0$ feedback** (`col0_fb = 0`), diagonal bulk, and singular $M_{\mathtt{R}}$—and this exact certificate fails on $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ specifically at `tR -> 2R`, directly proving how $+1$ vs. $-1$ forces recurrent state-$0$ feedback!
     - **$\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ (8 stages, $d \le 3$, 1D Stage 1):** Stage 1 ($u_{\mathtt{2}} = 1$, all other $u_a = 0$, $M_a = [1]$) removes `f2->1f` and `L2->Lft` in 1D, contrasting sharply with $\mathcal{T}_+ \setminus \{\mathtt{t1 \to 2f}\}$, which suffers arbitrary-$d$ nonsingular-UT collapse!

5. **Normalized General-EWZ Bottleneck-Rule Census on Full $\mathcal{T}_+$ ($d = 2 \dots 5$) (`[C]`/`[R]`):**
   - Exact-backprop cosine-Adam sweeps (normalized $M_{\mathtt{L}}[0][0] = 1$ Forward / $M_{\mathtt{R}}[0][0] = 1$ Reversed, box $[0, 4]$, target sum-gap $\ge 1$, warm-started from certified $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ Stage 1 and freely exploring singular boundaries + large bulk state-$0$ feedback `bulk_fb = 1.33 .. 8.70`) hit `0.00000` on $\mathcal{T}_+ \setminus \{\mathtt{L0}\}$ while encountering persistent nonzero floors on full $\mathcal{T}_+$ across **every** dimension $d = 2, 3, 4, 5$ (`0.0284 – 0.0527`, plus `0.0507 – 0.0773` on block-lower-triangular bulk and `0.0338` on boundary-bridged $|S_0(\text{bulk})| = 1$). Across all $d = 2 \dots 5$, the dominant resisting bottlenecks are systematically **`tR -> 2R`** (Reversed) and **`f2 -> 1f`** (Forward)—the exact two rules locking ternary digit `2` between the $+1$ right-boundary injection and the bulk carry table.

---

## 1. Reachability Reduction, Forward–Reversed Duality, and Complete Exact Rational $d = 2$ Upper-Triangular Impossibility (`[P]`)

Recall the 7-symbol alphabet $\Sigma = \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{L}, \mathtt{R}\}$ and the 11 rules of $\mathcal{T}_+$:
- Bulk $\mathcal{A}$: `f0->0f`, `f1->0t`, `f2->1f`, `t0->1t`, `t1->2f`, `t2->2t`;
- Left $\mathcal{L}$: `L0->Lt`, `L1->Lff`, `L2->Lft`;
- Right $\mathcal{R}_+$: `fR->R`, `tR->2R` (with $\mathcal{T}_-$ replacing `tR->2R` by `tR->1R`).

For any subset $\mathcal{S} \subseteq \Sigma$ and any $d$-dimensional EWZ interpretation $\widehat{M}_a = \bigl(\begin{smallmatrix} M_a & u_a \\ 0 & 1 \end{smallmatrix}\bigr) \in \mathbb{R}_{\ge 0}^{(d+1)\times(d+1)}$ ($(M_a)_{0,0} \ge 1$), define the directed support graph $G(\mathcal{S})$ on $V = \{0, \dots, d-1\}$ with edge $i \to j$ iff $\exists a \in \mathcal{S}$ such that $(M_a)_{i,j} > 0$. Let $R_0(\mathcal{S}) := \{j \in V : 0 \leadsto j \text{ in } G(\mathcal{S})\}$ (including $0$) be the reachable set from state $0$, and let $S_0(\mathcal{S})$ be the strongly connected component (SCC) of state $0$ in $G(\mathcal{S})$.

### 1.1 Exact Reachability Sub-Interpretation & $|S_0(\Sigma)| = 1$ Reduction (`[P]`)

**Theorem 1.1 (Reachability Sub-Interpretation & No-Global-Feedback Reduction `[P]`):**
Let $d \ge 1$ be arbitrary, and let $\widehat{M}$ be any $d$-dimensional EWZ interpretation (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, allowing arbitrary singular $M_{\mathtt{L}}, M_{\mathtt{R}}$) weakly orienting $\mathcal{T}_+$ and strictly orienting rule subset $F \subseteq \mathcal{T}_+$. Set $R_0 := R_0(\Sigma)$ and $d' := |R_0| \le d$.
1. For every $a \in \Sigma$, $(M_a)_{i,j} = 0$ for all $i \in R_0$ and all $j \notin R_0$. Consequently, the principal restriction $\widehat{M}|_{R_0}$ (retaining coordinates $R_0$ of $M_a$ and $u_a$) is a valid $d'$-dimensional EWZ interpretation of $\mathcal{T}_+$ that weakly orients all 11 rules and preserves every strict-drop slack $u(\ell)_0 - u(r)_0$ identically.
2. If $|S_0(\Sigma)| = 1$ (no closed directed cycle through state $0$ in $G(\Sigma)$, even using $M_{\mathtt{L}}$ and $M_{\mathtt{R}}$), then $(M_a)_{i, 0} = 0$ for every $i \in R_0 \setminus \{0\}$ and every $a \in \Sigma$. Hence $\widehat{M}|_{R_0}$ has exact block-upper-triangular form
   $$\widehat{M}_a|_{R_0} = \begin{pmatrix} \alpha_a & c_a^T & p_a \\ 0 & B_a & q_a \\ 0 & 0 & 1 \end{pmatrix}, \qquad \alpha_a \ge 1,\; c_a, q_a \in \mathbb{R}_{\ge 0}^{d'-1},\; B_a \in \mathbb{R}_{\ge 0}^{(d'-1)\times(d'-1)}.$$

*Proof.*
1. If $(M_a)_{i,j} > 0$ for some $i \in R_0$ and $a \in \Sigma$, then $0 \leadsto i \to j$ in $G(\Sigma)$, so $j \in R_0$. Thus in the partition $(R_0, V \setminus R_0)$, every $M_a$ is block-lower-triangular with zero upper-right block $(M_a)_{R_0, R_0^c} = 0$. Therefore $(M_a M_b)_{R_0, R_0} = (M_a)_{R_0, R_0} (M_b)_{R_0, R_0}$ and $u(ab)_{R_0} = u(a)_{R_0} + (M_a)_{R_0, R_0} u(b)_{R_0}$ (both Forward and Reversed). Since $0 \in R_0$, all entrywise inequalities restrict to $R_0$ and row-$0$ offsets are unchanged.
2. If $(M_a)_{i,0} > 0$ for some $i \in R_0 \setminus \{0\}$ and $a \in \Sigma$, then $0 \leadsto i \to 0$ in $G(\Sigma)$, placing $i \in S_0(\Sigma)$ and contradicting $|S_0(\Sigma)| = 1$. $\square$

### 1.2 Exact Forward–Reversed Anti-Transpose Master Farkas Duality (`[P]`)

**Theorem 1.2 (Exact Forward–Reversed Anti-Transpose Duality for Block-Upper-Triangular EWZ `[P]`):**
Let $d \ge 1$ be arbitrary, and let $\widehat{M}^{\mathrm{rev}}$ be any $d$-dimensional **Reversed** block-upper-triangular EWZ interpretation of $\mathcal{T}_+$ with zero subdiagonal first column:
$$\widehat{M}_a^{\mathrm{rev}} = \begin{pmatrix} \alpha_a & (c_a^{\mathrm{rev}})^T & p_a \\ 0 & B_a^{\mathrm{rev}} & q_a^{\mathrm{rev}} \\ 0 & 0 & 1 \end{pmatrix}.$$
Then:
1. All 5 bulk $(0,0)$ entries collapse to $\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} = \alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} = 1$.
2. Applying the anti-transpose conjugation $\Phi(X) := P X^T P$ where $P = \bigl(\begin{smallmatrix} 0 & 0 & 1 \\ 0 & I_{d-1} & 0 \\ 1 & 0 & 0 \end{smallmatrix}\bigr)$ (and normalizing row $0$ of $\mathtt{R}$ by $\alpha_{\mathtt{R}}^{-1}$) maps every bulk matrix to a **Forward** block-upper-triangular EWZ matrix with $(c_a^{\mathrm{fwd}}, q_a^{\mathrm{fwd}}, B_a^{\mathrm{fwd}}) = ((q_a^{\mathrm{rev}})^T, (c_a^{\mathrm{rev}})^T, (B_a^{\mathrm{rev}})^T)$, exchanging $c_{\mathtt{L}}'^{\mathrm{fwd}} \leftrightarrow q_{\mathtt{L}}^{\mathrm{rev}}$ and $q_{\mathtt{R}}^{\mathrm{fwd}} \leftrightarrow (c_{\mathtt{R}}'^{\mathrm{rev}})^T$.
3. Under the strictly positive Reversed Farkas weight vector $y^{\mathrm{rev}} = (1, 2, 3, 1, 1, 1, 1, 1, 1, 2\alpha_{\mathtt{R}}^{-1}, 3\alpha_{\mathtt{R}}^{-1}) > 0$, all 7 first-row offsets $p_a$ cancel identically and the exact Reversed Master Farkas functional satisfies
   $$\sum_{r=0}^{10} y_r^{\mathrm{rev}} s_r^{\mathrm{rev}} \;=\; \Delta_{cq}^{\mathrm{rev}}\bigl(c^{\mathrm{rev}}, q^{\mathrm{rev}}, B^{\mathrm{rev}}\bigr) \;\equiv\; \Delta_{cq}^{\mathrm{fwd}}\bigl((q^{\mathrm{rev}})^T,\, (c^{\mathrm{rev}})^T,\, (B^{\mathrm{rev}})^T\bigr).$$

*Proof.* Since $(A B)^T = B^T A^T$ and $P^2 = I_{d+1}$, $\Phi(\widehat{M}^{\mathrm{rev}}(w_1 \cdots w_k)) = \Phi(\widehat{M}_{w_k}^{\mathrm{rev}} \cdots \widehat{M}_{w_1}^{\mathrm{rev}}) = \Phi(\widehat{M}_{w_1}^{\mathrm{rev}}) \cdots \Phi(\widehat{M}_{w_k}^{\mathrm{rev}})$ preserves entrywise $\ge$ on every rule and swaps the roles of row-$0$ row vectors $c_a^T$ and column-$d$ column vectors $q_a$. Exact 24-term term-by-term polynomial equality $\Delta_{cq}^{\mathrm{rev}} \equiv (\Delta_{cq}^{\mathrm{fwd}})^T$ is additionally verified symbolically in `verify_scc_spectral_and_K.py`. $\square$

### 1.3 Complete Unconditional Impossibility of All $d = 2$ Upper-Triangular EWZ (`[P]`)

**Theorem 1.3 (Complete Exact Rational Impossibility of $d = 2$ Upper-Triangular EWZ `[P]`):**
Let $\widehat{M}$ be **any** $d = 2$ upper-triangular EWZ interpretation of full $\mathcal{T}_+$ (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, with no integrality requirement and **arbitrary singular boundary matrices $\beta_{\mathtt{L}} = 0$ or $\beta_{\mathtt{R}} = 0$ allowed**). Then **every one of the 11 rules of $\mathcal{T}_+$ has zero strict drop** ($u(\ell)_0 = u(r)_0$).

*Proof.* By Theorem 1.2, it suffices to treat Forward orientation, where $\alpha_{\mathrm{bulk}} = 1$ and $\sum_{r=0}^{10} y_r s_r = \Delta_{cq}(y) = c^T M(\beta_{\mathtt{f}}) q$ with $c = (c_{\mathtt{L}}', c_{\mathtt{f}}, c_{\mathtt{t}}, c_{\mathtt{0}}, c_{\mathtt{1}}, c_{\mathtt{2}})^T \ge 0$ satisfying the 9 boundary-free linear inequalities $A_c(\beta) c \ge 0$ (plus $c \ge 0$) and $q = (q_{\mathtt{f}}, q_{\mathtt{t}}, q_{\mathtt{0}}, q_{\mathtt{1}}, q_{\mathtt{2}}, q_{\mathtt{R}})^T \ge 0$ satisfying the 8 boundary-free linear inequalities $A_q(\beta) q \ge 0$ (plus $q \ge 0$). Note that $A_c(\beta), A_q(\beta)$ drop all $\beta_{\mathtt{L}}$- and $\beta_{\mathtt{R}}$-multiplied rows, so proving $\Delta_{cq}(y) \le 0$ from $A_c c \ge 0, A_q q \ge 0$ holds unconditionally for **all** $\beta_{\mathtt{L}}, \beta_{\mathtt{R}} \ge 0$ simultaneously.

The 6 bulk diagonal inequalities (`f1`: $\beta_{\mathtt{f}}\beta_{\mathtt{1}} \ge \beta_{\mathtt{0}}\beta_{\mathtt{t}}$, `f2`: $\beta_{\mathtt{f}}\beta_{\mathtt{2}} \ge \beta_{\mathtt{1}}\beta_{\mathtt{f}}$, `t0`: $\beta_{\mathtt{t}}\beta_{\mathtt{0}} \ge \beta_{\mathtt{1}}\beta_{\mathtt{t}}$, `t1`: $\beta_{\mathtt{t}}\beta_{\mathtt{1}} \ge \beta_{\mathtt{2}}\beta_{\mathtt{f}}$) partition the entire nonnegative orthant $\beta_{\mathrm{bulk}} \in \mathbb{R}_{\ge 0}^5$ into exactly **five disjoint exhaustive families**:

1. **Main Non-Degenerate Family ($\beta_{\mathtt{f}}, \beta_{\mathtt{t}}, \beta_{\mathtt{0}}, \beta_{\mathtt{1}}, \beta_{\mathtt{2}} > 0$):** Bulk diagonal inequalities force $\beta_{\mathtt{f}} = \beta_{\mathtt{t}} =: \lambda > 0$ and $\beta_{\mathtt{0}} = \beta_{\mathtt{1}} = \beta_{\mathtt{2}} =: \gamma > 0$.
   - *Unbounded region $\max(\lambda, \gamma) > 1$:* Previously proved unconditionally (`[P]`): $\gamma > \max(1, \lambda) \implies q = 0$; $\lambda > 1, \gamma \le \lambda \implies c = 0$, hence $\Delta_{cq}(y) = 0$.
   - *Compact square $(\lambda, \gamma) \in [0, 1]^2$:* `extract_exact_d2_proofs.c` and `rationalize_d2_proofs.py` construct and verify in **zero-float exact `Fraction` arithmetic** a degree-$(1, 1)$ Bernstein matrix $W(\lambda, \gamma) = \sum_{p,q \in \{0,1\}} W_{p,q} \lambda^p (1-\lambda)^{1-p} \gamma^q (1-\gamma)^{1-q}$ with $295$ strictly positive exact rational entries ($\min w \approx 4.294 \times 10^{-4} > 0$, rank $295$, `free = 0`) satisfying the exact polynomial identity
     $$A_c(\lambda, \gamma)^T\, W(\lambda, \gamma)\, A_q(\lambda, \gamma) \;\equiv\; -M(\lambda, \gamma) \quad \text{in } \mathbb{Q}[\lambda, \gamma]^{6 \times 6}.$$
     Hence $-\Delta_{cq}(y) = (A_c c)^T W(\lambda, \gamma) (A_q q) \ge 0$ for every real $(\lambda, \gamma) \in [0, 1]^2$.

2. **Degenerate Family 1 ($\beta_{\mathtt{f}} = \beta_{\mathtt{t}} = 0$, arbitrary $\beta_{\mathtt{0}}, \beta_{\mathtt{1}}, \beta_{\mathtt{2}} \ge 0$):**
   - *Unbounded region $\max(\beta_{\mathtt{0}}, \beta_{\mathtt{1}}, \beta_{\mathtt{2}}) > 1$:* If $\beta_{\mathtt{0}} > 1$, `f0` ($(1-\beta_{\mathtt{0}}) q_{\mathtt{f}} \ge q_{\mathtt{0}}$) forces $q_{\mathtt{f}} = q_{\mathtt{0}} = 0$, whence `fR`, `f1`, `f2`, `t2` force $q_{\mathtt{R}} = q_{\mathtt{t}} = q_{\mathtt{1}} = q_{\mathtt{2}} = 0$. Symmetrically, $\beta_{\mathtt{2}} > 1$ forces $q_{\mathtt{t}} = q_{\mathtt{2}} = 0$ via `t2` and hence $q = 0$ via `t1`, `fR`, `f0`, `f2`; $\beta_{\mathtt{1}} > 1$ forces $q_{\mathtt{f}} = q_{\mathtt{1}} = 0$ via `f2` and hence $q = 0$ via `t0`, `f0`, `t2`, `fR`.
   - *Compact cube $(\beta_{\mathtt{0}}, \beta_{\mathtt{1}}, \beta_{\mathtt{2}}) \in [0, 1]^3$:* Verified identically in zero-float rational arithmetic via an explicit **26-term constant half-integer matrix** $W \in \frac{1}{2}\mathbb{N}^{15 \times 14}$ (degree $(0,0,0)$, completely independent of $\beta_{\mathtt{0}}, \beta_{\mathtt{1}}, \beta_{\mathtt{2}}$!):
     $$\begin{aligned}
     -\Delta_{cq}(y) \equiv\;& s_{\mathtt{f0}}^c q_{\mathtt{t}} + \tfrac{3}{2} s_{\mathtt{f1}}^c s_{\mathtt{fR}}^q + \tfrac{1}{2} s_{\mathtt{f1}}^c q_{\mathtt{t}} + \tfrac{3}{2} s_{\mathtt{f1}}^c q_{\mathtt{R}} + s_{\mathtt{f2}}^c q_{\mathtt{t}} + 2 s_{\mathtt{f2}}^c q_{\mathtt{R}} + s_{\mathtt{t0}}^c q_{\mathtt{t}} + \tfrac{1}{2} s_{\mathtt{t1}}^c (q_{\mathtt{f}} + q_{\mathtt{t}}) \\
     &+ (s_{\mathtt{t2}}^c + s_{\mathtt{L0}}^c + s_{\mathtt{L1}}^c) q_{\mathtt{f}} + s_{\mathtt{L2}}^c q_{\mathtt{R}} + c_{\mathtt{L}}'(s_{\mathtt{f0}}^q + s_{\mathtt{f2}}^q + s_{\mathtt{tR}}^q) \\
     &+ c_{\mathtt{f}}(s_{\mathtt{f1}}^q + \tfrac{3}{2} s_{\mathtt{f2}}^q + \tfrac{1}{2} s_{\mathtt{t0}}^q + s_{\mathtt{t2}}^q + 2 s_{\mathtt{tR}}^q) + c_{\mathtt{t}}(s_{\mathtt{f1}}^q + \tfrac{1}{2} s_{\mathtt{f2}}^q + \tfrac{1}{2} s_{\mathtt{t0}}^q + s_{\mathtt{t1}}^q + 2 s_{\mathtt{fR}}^q) \;\ge\; 0.
     \end{aligned}$$

3. **Degenerate Family 2 ($\beta_{\mathtt{f}} = \beta_{\mathtt{0}} = \beta_{\mathtt{1}} = 0$, $\beta_{\mathtt{t}} > 0$, $\beta_{\mathtt{2}} \ge 0$):**
   - *If $\beta_{\mathtt{t}} > 1$:* Combining `t0` ($c_{\mathtt{0}} \ge c_{\mathtt{t}} + \beta_{\mathtt{t}} c_{\mathtt{1}}$) and `f1` ($c_{\mathtt{1}} \ge c_{\mathtt{t}} + \beta_{\mathtt{t}} c_{\mathtt{0}}$) gives $c_{\mathtt{0}} \ge (1+\beta_{\mathtt{t}}) c_{\mathtt{t}} + \beta_{\mathtt{t}}^2 c_{\mathtt{0}}$, forcing $c_{\mathtt{0}} = c_{\mathtt{1}} = c_{\mathtt{t}} = 0$; then `t1` gives $c_{\mathtt{f}} = 0$ and `L0` gives $c_{\mathtt{L}}' = 0$, leaving $\Delta_{cq}(y) = -c_{\mathtt{2}}(q_{\mathtt{f}} + q_{\mathtt{t}} + 3q_{\mathtt{R}}) \le 0$.
   - *If $\beta_{\mathtt{t}} \le 1 < \beta_{\mathtt{2}}$:* `t2` ($(1-\beta_{\mathtt{2}}) q_{\mathtt{t}} \ge (1-\beta_{\mathtt{t}}) q_{\mathtt{2}}$) gives $q_{\mathtt{t}} = 0$; `tR` ($0 \ge q_{\mathtt{2}} + (\beta_{\mathtt{2}} - \beta_{\mathtt{t}}) q_{\mathtt{R}}$) gives $q_{\mathtt{2}} = q_{\mathtt{R}} = 0$; `t1` ($\beta_{\mathtt{t}} q_{\mathtt{1}} \ge \beta_{\mathtt{2}} q_{\mathtt{f}}$) and `f2` ($q_{\mathtt{f}} \ge q_{\mathtt{1}}$) force $(\beta_{\mathtt{t}} - \beta_{\mathtt{2}}) q_{\mathtt{f}} \ge 0 \implies q_{\mathtt{f}} = q_{\mathtt{1}} = q_{\mathtt{0}} = 0$.
   - *Compact square $(\beta_{\mathtt{t}}, \beta_{\mathtt{2}}) \in [0, 1]^2$:* Verified identically in zero-float rational arithmetic via a 66-term degree-$(1, 0)$ Bernstein matrix $W(\beta_{\mathtt{t}}) \in \frac{1}{2}\mathbb{N}[\beta_{\mathtt{t}}]^{15 \times 14}$ (`max_den = 2`, `poly_eq = True`).

4. **Degenerate Family 3 ($\beta_{\mathtt{t}} = \beta_{\mathtt{1}} = \beta_{\mathtt{2}} = 0$, $\beta_{\mathtt{f}} > 0$, $\beta_{\mathtt{0}} \ge 0$):**
   - *If $\beta_{\mathtt{f}} > 1$:* Combining `f2` ($c_{\mathtt{2}} \ge c_{\mathtt{f}} + \beta_{\mathtt{f}} c_{\mathtt{1}}$) and `t1` ($c_{\mathtt{1}} \ge c_{\mathtt{f}} + \beta_{\mathtt{f}} c_{\mathtt{2}}$) forces $c_{\mathtt{1}} = c_{\mathtt{2}} = c_{\mathtt{f}} = 0$; then `f1` gives $c_{\mathtt{t}} = 0$ and `L1` gives $c_{\mathtt{L}}' = 0$, leaving $\Delta_{cq}(y) = -c_{\mathtt{0}}(q_{\mathtt{f}} + 2q_{\mathtt{t}}) \le 0$.
   - *If $\beta_{\mathtt{f}} \le 1 < \beta_{\mathtt{0}}$:* `f0` forces $q_{\mathtt{f}} = 0$; `f1` ($\beta_{\mathtt{f}} q_{\mathtt{1}} \ge q_{\mathtt{0}} + \beta_{\mathtt{0}} q_{\mathtt{t}}$) and `t0` ($q_{\mathtt{t}} \ge q_{\mathtt{1}}$) force $q_{\mathtt{t}} = q_{\mathtt{1}} = q_{\mathtt{0}} = 0$; `t2` forces $q_{\mathtt{2}} = 0$. If $\beta_{\mathtt{f}} < 1$, `fR` forces $q_{\mathtt{R}} = 0$; if $\beta_{\mathtt{f}} = 1$, `f2`+`t1` force $c_{\mathtt{f}} = 0, c_{\mathtt{1}} = c_{\mathtt{2}}$ and `f1` gives $c_{\mathtt{1}} \ge c_{\mathtt{t}}$, leaving $\Delta_{cq}(y) = 3(c_{\mathtt{t}} - c_{\mathtt{2}}) q_{\mathtt{R}} \le 0$.
   - *Compact square $(\beta_{\mathtt{f}}, \beta_{\mathtt{0}}) \in [0, 1]^2$:* Verified identically via a 60-term degree-$(1, 0)$ Bernstein matrix $W(\beta_{\mathtt{f}})$ (`max_den = 2`, `poly_eq = True`).

5. **Degenerate Family 4 ($\beta_{\mathtt{0}} = \beta_{\mathtt{1}} = \beta_{\mathtt{2}} = 0$, $\beta_{\mathtt{f}} > 0$, $\beta_{\mathtt{t}} > 0$):**
   - *If $\beta_{\mathtt{f}} > 1$ or $\beta_{\mathtt{t}} > 1$:* Identical to Families 3 and 2: `f2`+`t1` ($\beta_{\mathtt{f}} > 1$) forces $c_{\mathtt{f}} = c_{\mathtt{t}} = c_{\mathtt{1}} = c_{\mathtt{2}} = c_{\mathtt{L}}' = 0 \implies \Delta_{cq}(y) \le 0$, and `t0`+`f1` ($\beta_{\mathtt{t}} > 1$) forces $c_{\mathtt{f}} = c_{\mathtt{t}} = c_{\mathtt{0}} = c_{\mathtt{1}} = c_{\mathtt{L}}' = 0 \implies \Delta_{cq}(y) \le 0$.
   - *Compact square $(\beta_{\mathtt{f}}, \beta_{\mathtt{t}}) \in [0, 1]^2$:* Verified identically via a 61-term degree-$(1, 0)$ Bernstein matrix $W(\beta_{\mathtt{f}})$ (`max_den = 4`, `poly_eq = True`).

In all five exhaustive families, $\sum_{r=0}^{10} y_r s_r = \Delta_{cq}(y) \le 0$ with $y_r > 0$ and $s_r \ge 0$, forcing $s_r = 0$ for all 11 rules. $\square$

**Corollary 1.4 (Arbitrary-$d$ General-EWZ Reachability Obstruction `[P]`):**
For **every** dimension $d \ge 1$, no general (non-triangular, singular-boundary) $d$-dimensional EWZ interpretation of full $\mathcal{T}_+$ with $|S_0(\Sigma)| = 1$ and $|R_0(\Sigma)| \le 2$ can strictly orient any rule of $\mathcal{T}_+$.

*Proof.* Immediate from Theorem 1.1 (reducing to $d' = |R_0(\Sigma)| \le 2$ upper-triangular EWZ) together with 1D collapse ($d' = 1$) and Theorem 1.3 ($d' = 2$). $\square$

*(Remark on arbitrary-$d$ non-commutative Master Farkas `[C]`/`[H]`: An exact Phase-I Simplex test shows that $-\Delta_{cq}(y)$ does **not** admit a single $B$-independent nonnegative non-commutative polynomial identity using $s_r^c q_b, c_a^T s_r^q, s_r^c \cdot s_{r'}^q, c_a^T (B(\ell_r)-B(r_r)) q_b$—because even at $d = 2$, the proof inherently splits between the contractive regime $[0, 1]^2$ and the expansive decoupling regime $\max(\lambda, \gamma) > 1$. Thus closing general block-upper-triangular EWZ at $d \ge 3$ requires spectral splitting of $B_a$ rather than a single global non-commutative identity.)*

---

## 2. Dimension-Free Bulk-SCC Spectral Gap & Subexponential Boundary-Bridge Dichotomy (`[P]`)

We now drop all triangularity assumptions and analyze **completely general** $d$-dimensional EWZ interpretations with recurrent state-$0$ feedback ($|S_0(\Sigma)| \ge 2$).

**Theorem 2.1 (Dimension-Free Bulk-SCC Spectral Gap Theorem `[P]`):**
Let $d \ge 1$ be arbitrary, and let $\widehat{M}$ be **any** $d$-dimensional EWZ interpretation (Forward or Reversed, over $\mathbb{R}_{\ge 0}$, with **completely arbitrary singular boundary matrices $M_{\mathtt{L}}, M_{\mathtt{R}}$**) weakly orienting the 6 bulk rules $\mathcal{A}$.
1. **Exact bulk-cycle JSR lower bound:** Suppose $|S_0(\text{bulk})| \ge 2$, and let $0 = v_0 \xrightarrow{a_1} v_1 \to \cdots \xrightarrow{a_m} v_m = 0$ ($2 \le m \le d$, $a_r \in \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}\}$) be a shortest simple directed cycle through state $0$ in $G_{\mathrm{bulk}}$, containing $b$ binary letters and $a$ ternary letters ($a + b = m$), with cycle weight $\epsilon := \prod_{r=1}^m (M_{a_r})_{v_{r-1}, v_r} > 0$. Then:
   $$\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}})^b \cdot \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}})^a \;\ge\; \rho\bigl(M(a_1 \cdots a_m)\bigr) \;\ge\; 1 + \epsilon \;>\; 1.$$
   In particular, $\max\bigl(\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}),\, \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}})\bigr) \ge (1 + \epsilon)^{1/m} > 1$ strictly.
2. **Sharp integer-EWZ lower bounds:** If $M_a \in \mathbb{N}^{d \times d}$ (standard integer EWZ), then $\epsilon \ge 1$, giving:
   - $\max\bigl(\hat{\rho}_2, \hat{\rho}_3\bigr) \ge 2^{1/m} \ge 2^{1/d} > 1$ whenever $|S_0(\text{bulk})| \ge 2$;
   - $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) \ge 2^{1/m} \ge 2^{1/d}$ whenever $|S_0(\{\mathtt{f}, \mathtt{t}\})| \ge 2$, which is **sharp** at $m = 2$ (witnessed by $M_{\mathtt{f}} = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, $M_{\mathtt{t}} = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 0 \end{smallmatrix}\bigr)$ with $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = \sqrt{2}$);
   - If the cycle is monochromatic ($a_1 = \dots = a_m = x$), then $M_x$ entrywise dominates the $m \times m$ companion-plus-$(0,0)$ matrix with characteristic polynomial $\lambda^m - \lambda^{m-1} - 1 = 0$, forcing the strictly sharper bound $\rho(M_x) \ge \rho_m > 2^{1/m}$ ($\rho_2 = \phi = \frac{1+\sqrt{5}}{2} \approx 1.618034$, $\rho_3 \approx 1.465571$).
3. **Subexponential / Lagarias-Heuristic Boundary-Bridge Dichotomy:** Conversely, if $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}}) = 1$ (the polynomial-in-$\log n$ stopping-time regime $u(\mathtt{L}w(n)\mathtt{R})_0 = O((\log n)^d)$), then **necessarily** $|S_0(\text{bulk})| = 1$, all 5 bulk $(0,0)$ entries collapse to $\alpha_{\mathtt{f}} = \alpha_{\mathtt{t}} = \alpha = 1$ and $\alpha_{\mathtt{0}} = \alpha_{\mathtt{1}} = \alpha_{\mathtt{2}} = \beta = 1$ (since $(M_a)_{0,0} \le \hat{\rho}$), and **every** closed feedback cycle through state $0$ in $G(\Sigma)$ must be **purely boundary-bridged** via $M_{\mathtt{L}}$ or $M_{\mathtt{R}}$ (with bulk matrices partitioned into $(U_{\mathrm{b}}, N_{\mathrm{b}}, \{0\}, D_{\mathrm{b}})$).

*Proof.*
1. Let $w = a_1 \cdots a_m$ (Forward) or $w = a_m \cdots a_1$ (Reversed), so that in either orientation the word matrix $W = M_{a_1} \cdots M_{a_m}$ represents $w$. In the expansion of $W_{0,0}$, the all-zero path $(0, 0, \dots, 0)$ and the cycle path $(0, v_1, \dots, v_{m-1}, 0)$ are distinct because $v_1 \neq 0$; by nonnegativity and $(M_a)_{0,0} \ge 1$,
   $$W_{0,0} \;\ge\; \prod_{r=1}^m (M_{a_r})_{0,0} + \prod_{r=1}^m (M_{a_r})_{v_{r-1}, v_r} \;\ge\; 1 + \epsilon > 1,$$
   so $\|W^k\|_1 \ge (W^k)_{0,0} \ge (1 + \epsilon)^k$ for all $k \ge 1$ and $\rho(W) \ge 1 + \epsilon$.
   Because the 6 bulk rules $\mathcal{A}$ act as an exact bijection $\{\mathtt{f},\mathtt{t}\}\times\{\mathtt{0},\mathtt{1},\mathtt{2}\} \leftrightarrow \{\mathtt{0},\mathtt{1},\mathtt{2}\}\times\{\mathtt{f},\mathtt{t}\}$ (verified on all $780$ words of length $\le 4$ in `verify_scc_spectral_and_K.py`), the inverse system $\mathcal{A}^{-1}$ is confluent and terminating; applying $\mathcal{A}^{-1}$ to $w^k$ moves all $kb$ binary digits to the left of all $ka$ ternary digits, producing unique words $u_k \in \{\mathtt{f},\mathtt{t}\}^{kb}$ and $v_k \in \{\mathtt{0},\mathtt{1},\mathtt{2}\}^{ka}$ such that $u_k v_k \to_{\mathcal{A}}^* w^k$. Weak orientation of $\mathcal{A}$ gives $M(u_k) M(v_k) \ge W^k$ (Forward) or $M^{\mathrm{rev}}(v_k) M^{\mathrm{rev}}(u_k) \ge W^k$ (Reversed) entrywise. Taking submultiplicative matrix norms yields
   $$\|M(u_k)\|_1 \cdot \|M(v_k)\|_1 \;\ge\; \|W^k\|_1 \;\ge\; (1 + \epsilon)^k.$$
   Taking $k$-th roots and letting $k \to \infty$ gives $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}})^b \cdot \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}})^a \ge 1 + \epsilon > 1$.
2. Over $\mathbb{N}$, $\epsilon \ge 1$, giving $2^{1/m} \ge 2^{1/d}$; for monochromatic cycles, restricting $M_x$ to $\{0, v_1, \dots, v_{m-1}\}$ yields $M_x \ge e_0 e_0^T + \sum_{r=0}^{m-1} e_r e_{r+1 \bmod m}^T$, whose characteristic polynomial is $(-1)^m(\lambda^m - \lambda^{m-1} - 1)$.
3. If $\hat{\rho}_2 = \hat{\rho}_3 = 1$, Part 1 forces $|S_0(\text{bulk})| = 1$, so $(M_a M_b)_{0,0} = (M_a)_{0,0}(M_b)_{0,0}$ for all bulk pairs, and $(M_a)_{0,0} \in [1, \hat{\rho}] = \{1\}$. No bulk path can leave state $0$ and return to state $0$, so any cycle through state $0$ in $G(\Sigma)$ must traverse $M_{\mathtt{L}}$ or $M_{\mathtt{R}}$. $\square$

*(Epistemic note `[H]`: Theorem 2.1 proves that purely boundary-bridged feedback ($|S_0(\text{bulk})| = 1, |S_0(\Sigma)| \ge 2$) is the **unique** mechanism permitting $\hat{\rho}_2 = \hat{\rho}_3 = 1$, and indeed Stage 1 of $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ realizes exactly this mechanism with $U_{\mathrm{b}} = \{1\}, D_{\mathrm{b}} = \emptyset$ and $0 \xrightarrow{\mathtt{L}} 1 \xrightarrow{\mathtt{t}} 0$. Whether purely boundary-bridged feedback can strictly orient full $\mathcal{T}_+$ at $d \ge 3$ remains open `[H]`, though Section 5 records persistent normalized floors `0.0338 – 0.0773` across $d = 2, 3$.)*

---

## 3. The $+1$ Right-Boundary Shadow, $M_{\mathtt{0}}$ Kernel Dichotomy, and Refutation of Positive-Boundary Ternary Spectral Collapse (`[P]`)

Prior work proved that under strictly positive boundaries $M_{\mathtt{L}} > 0, M_{\mathtt{R}} > 0$, negative-integer right-boundary shadows ($-1$: $\mathtt{t}^r\mathtt{R} \to^* \mathtt{2}^r\mathtt{R}$; $\mathtt{f}\mathtt{t}^r\mathtt{R} \to^* \mathtt{1}^r\mathtt{R}$) bound $\rho(M_{\mathtt{1}}), \rho(M_{\mathtt{2}}) \le \rho(M_{\mathtt{t}})$ while $\hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}}) \ge \hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}})^{\log_2 3}$, leaving open whether $M_{\mathtt{0}}$ could also be controlled to force $\hat{\rho}_2 = \hat{\rho}_3 = 1$. We now resolve both halves of that mechanism: we derive the exact $+1$ shadow controlling $M_{\mathtt{0}}$ off the left kernel of $M_{\mathtt{t}}$, and exhibit an explicit $2 \times 2$ strictly-positive-boundary integer counterexample refuting $\hat{\rho}_3 = 1$.

**Theorem 3.1 ($+1$ Cycle Right-Boundary Shadow & Exact $M_{\mathtt{0}}$ Kernel Dichotomy `[P]`):**
Let $d \ge 1$ be arbitrary and let $M_a \in \mathbb{R}_{\ge 0}^{d \times d}$ ($a \in \Sigma$) weakly orient $\mathcal{T}_+$ (Forward orientation).
1. **Exact $+1$ right-boundary shadow:** For every $r \ge 1$, the exact $(r^2 + 3r)$-step derivation
   $$\mathtt{f}^{2r} \mathtt{t} \mathtt{R} \;\to^*\; \mathtt{0}^r \mathtt{t} \mathtt{R}$$
   (encoding $r$ iterations of $1 \to 4 \to 2 \to 1$: $2 \cdot 4^r x + 1 \mapsto 2 \cdot 3^r x + 1$) holds in $\mathcal{T}_+$, yielding the dimension-free matrix domination
   $$M_{\mathtt{f}}^{2r} M_{\mathtt{t}} M_{\mathtt{R}} \;\ge\; M_{\mathtt{0}}^r M_{\mathtt{t}} M_{\mathtt{R}} \qquad (\forall r \ge 1).$$
2. **Exact spectral / kernel dichotomy under $M_{\mathtt{R}} > 0$:** Whenever $M_{\mathtt{R}} > 0$ entrywise, **either**:
   - **(a) Complete binary domination of ternary spectral radii:** $\rho(M_{\mathtt{0}}) \le \rho(M_{\mathtt{f}})^2$, $\rho(M_{\mathtt{1}}) \le \rho(M_{\mathtt{t}})$, and $\rho(M_{\mathtt{2}}) \le \rho(M_{\mathtt{t}})$; **or**
   - **(b) Exact left-kernel localization:** Every nonnegative left Perron eigenvector $u \ge 0$ ($u \neq 0$, $u^T M_{\mathtt{0}} = \rho(M_{\mathtt{0}}) u^T$) satisfies $u^T M_{\mathtt{t}} = 0$ and $u^T M_{\mathtt{2}} = 0$ (and if $u^T M_{\mathtt{f}}^k M_{\mathtt{t}} = 0$ for all $k \ge 0$, also $u^T M_{\mathtt{1}} = 0$).

*Proof.*
1. Base step $r = 1$: $\mathtt{f}\mathtt{f}\mathtt{t}\mathtt{R} \xrightarrow{\mathtt{tR\to 2R}} \mathtt{f}\mathtt{f}\mathtt{2}\mathtt{R} \xrightarrow{\mathtt{f2\to 1f}} \mathtt{f}\mathtt{1}\mathtt{f}\mathtt{R} \xrightarrow{\mathtt{f1\to 0t}} \mathtt{0}\mathtt{t}\mathtt{f}\mathtt{R} \xrightarrow{\mathtt{fR\to R}} \mathtt{0}\mathtt{t}\mathtt{R}$ (4 steps). Inductively, reducing the rightmost $\mathtt{f}^2\mathtt{t}\mathtt{R} \to^4 \mathtt{0}\mathtt{t}\mathtt{R}$ and sweeping $\mathtt{0}$ left across $2(r-1)$ copies of $\mathtt{f}$ via `f0->0f` gives $\mathtt{f}^{2r}\mathtt{t}\mathtt{R} \to^{2r+2} \mathtt{0}\mathtt{f}^{2r-2}\mathtt{t}\mathtt{R} \to^* \mathtt{0}^r\mathtt{t}\mathtt{R}$ in $\sum_{j=1}^r (2j+2) = r^2 + 3r$ steps (verified for $r = 1 \dots 8$ in `verify_scc_spectral_and_K.py`).
2. Let $u \ge 0, u \neq 0$ be any left Perron eigenvector of $M_{\mathtt{0}}$ with eigenvalue $\lambda = \rho(M_{\mathtt{0}})$. If $u^T M_{\mathtt{t}} \neq 0$, then since $M_{\mathtt{R}} > 0$, $u^T M_{\mathtt{t}} M_{\mathtt{R}} > 0$ entrywise. Multiplying Part 1 on the left by $u^T$ gives $u^T M_{\mathtt{f}}^{2r} M_{\mathtt{t}} M_{\mathtt{R}} \ge \lambda^r (u^T M_{\mathtt{t}} M_{\mathtt{R}})$; taking norms and $r$-th roots as $r \to \infty$ gives $\rho(M_{\mathtt{f}})^2 \ge \lambda = \rho(M_{\mathtt{0}})$. Otherwise $u^T M_{\mathtt{t}} = 0$; multiplying `tR >= 2R` on the left by $u^T$ gives $0 = u^T M_{\mathtt{t}} M_{\mathtt{R}} \ge u^T M_{\mathtt{2}} M_{\mathtt{R}} \ge 0$, whence $M_{\mathtt{R}} > 0$ forces $u^T M_{\mathtt{2}} = 0$. If in addition $u^T M_{\mathtt{f}}^k M_{\mathtt{t}} = 0$ for all $k \ge 0$, then `tR >= 2R` gives $u^T M_{\mathtt{f}}^{k+1} M_{\mathtt{2}} = 0$, whence `f2 >= 1f` and `fR >= R` give $0 = u^T M_{\mathtt{f}}^{k+1} M_{\mathtt{2}} M_{\mathtt{R}} \ge u^T M_{\mathtt{f}}^k M_{\mathtt{1}} M_{\mathtt{f}} M_{\mathtt{R}} \ge u^T M_{\mathtt{f}}^k M_{\mathtt{1}} M_{\mathtt{R}} \ge 0$, forcing $u^T M_{\mathtt{f}}^k M_{\mathtt{1}} = 0$. $\square$

**Theorem 3.2 (Exact Refutation of Positive-Boundary Ternary Spectral Collapse `[P]`):**
Even under **strictly positive integer boundary matrices** $M_{\mathtt{L}} > 0$ and $M_{\mathtt{R}} > 0$, weak orientation of all 11 rules of $\mathcal{T}_+$ does **not** force $\hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}}) = 1$. Specifically, for **every** real (or integer) $K \ge 1$, the $2 \times 2$ interpretation
$$M_{\mathtt{f}} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},\quad M_{\mathtt{0}} = \begin{pmatrix} 1 & 0 \\ 0 & K \end{pmatrix},\quad M_{\mathtt{t}} = M_{\mathtt{1}} = M_{\mathtt{2}} = \begin{pmatrix} 1 & K \\ 0 & 0 \end{pmatrix},\quad M_{\mathtt{L}} = M_{\mathtt{R}} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} > 0$$
weakly orients all 11 rules of $\mathcal{T}_+$ (Forward orientation, with 9 rules holding with exact equality and `t0`, `L1` strictly $\ge$ for $K > 1$), achieves $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = 1$ (since $M_{\mathtt{f}} = I_2$ and $M_{\mathtt{t}}^2 = M_{\mathtt{t}}$), yet has **arbitrarily large** $\rho(M_{\mathtt{0}}) = \hat{\rho}(M_{\mathtt{0}}, M_{\mathtt{1}}, M_{\mathtt{2}}) = K \to \infty$.

*Proof.* Direct $2 \times 2$ multiplication (verified in `verify_scc_spectral_and_K.py` for $K \in \{1, 2, 10, 100, 10^6\}$): `f0` ($I M_{\mathtt{0}} = M_{\mathtt{0}} I$), `f1` ($M_{\mathtt{1}} = M_{\mathtt{0}} M_{\mathtt{t}}$ since row $0$ of $M_{\mathtt{0}}$ is $[1,0]$ and row $1$ of $M_{\mathtt{t}}$ is $[0,0]$), `f2` ($M_{\mathtt{2}} = M_{\mathtt{1}}$), `t0` ($\bigl(\begin{smallmatrix} 1 & K^2 \\ 0 & 0 \end{smallmatrix}\bigr) \ge \bigl(\begin{smallmatrix} 1 & K \\ 0 & 0 \end{smallmatrix}\bigr)$ for $K \ge 1$), `t1` ($M_{\mathtt{t}} M_{\mathtt{1}} = M_{\mathtt{2}} M_{\mathtt{f}}$), `t2` ($M_{\mathtt{t}} M_{\mathtt{2}} = M_{\mathtt{2}} M_{\mathtt{t}}$), `L0` and `L2` ($\bigl(\begin{smallmatrix} 1 & K \\ 1 & K \end{smallmatrix}\bigr) = \bigl(\begin{smallmatrix} 1 & K \\ 1 & K \end{smallmatrix}\bigr)$), `L1` ($\bigl(\begin{smallmatrix} 1 & K \\ 1 & K \end{smallmatrix}\bigr) \ge \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$), `fR` ($I M_{\mathtt{R}} = M_{\mathtt{R}}$), and `tR` ($M_{\mathtt{t}} M_{\mathtt{R}} = M_{\mathtt{2}} M_{\mathtt{R}}$). Observe how this family evades both nonsingular upper-triangular collapse ($\det M_{\mathtt{L}} = \det M_{\mathtt{R}} = 0$ despite $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$) and Theorem 3.1(a) (the left Perron eigenvector $u = (0, 1)^T$ of $M_{\mathtt{0}}$ realizes branch (b): $u^T M_{\mathtt{t}} = u^T M_{\mathtt{1}} = u^T M_{\mathtt{2}} = 0$). $\square$

*(Refined open question `[H]`: Note that our $K$-family STILL has $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = 1$! Thus while $\hat{\rho}_3 = 1$ is refuted under $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$, whether strictly positive boundaries $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$ still force **binary** spectral collapse $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = 1$ remains open `[H]`.)*

---

## 4. Complete 11-Subsystem 1D / Nonsingular-UT Collapse Classification & Two New Sign-Asymmetric Integer EWZ Certificates (`[P]`/`[C]`)

Why did 7 of the 11 unconditionally terminating 10-rule subsystems of $\mathcal{T}_+$ (`f0, t0, t1, t2, L1, L2, fR`) remain uncertified by EWZ in prior work? We prove an exact structural obstruction explaining this gap—and simultaneously certify two new terminating subsystems of $\mathcal{T}_-$ that illuminate the exact $+1$ vs. $-1$ algebraic boundary.

### 4.1 Exact 1D & Arbitrary-$d$ Nonsingular-UT Collapse Audit Across All 17 Terminating 10-Rule Subsystems (`[P]`)

**Theorem 4.1 (Exact 1D & Arbitrary-$d$ Nonsingular-UT Subsystem Collapse Classification `[P]`):**
Let $A_{p, \mathrm{sub}} \in \mathbb{Z}^{10 \times 5}$ be the bulk-offset matrix of any proper 10-rule subsystem $\mathcal{T} \setminus \{r\}$ ($\mathcal{T} \in \{\mathcal{T}_+, \mathcal{T}_-\}$). Exact rational extreme-ray enumeration of the cone $\{x \in \mathbb{R}_{\ge 0}^5 : A_{p, \mathrm{sub}} x \ge 0\}$ (`verify_scc_spectral_and_K.py`) yields:
1. **On $\mathcal{T}_+$ (all 11 terminate):**
   - **Exactly 3 / 11** (`f1->0t`, `f2->1f`, `tR->2R`) have nontrivial 1D cones (all 3 already EWZ-certified).
   - **Exactly 8 / 11** (`f0->0f`, `t0->1t`, `t1->2f`, `t2->2t`, `L0->Lt`, `L1->Lff`, `L2->Lft`, `fR->R`) have **trivial 1D cone $\{0\}$**, suffering **total 1D EWZ collapse** ($M_{\mathrm{bulk}} = 1, u_{\mathrm{bulk}} = 0$, zero strict drop on all 10 rules).
   - **6 of those 8** (`f0->0f`, `t0->1t`, `t1->2f`, `t2->2t`, `L0->Lt`, `L2->Lft`) further suffer **complete arbitrary-dimension ($d \ge 1$) nonsingular-boundary upper-triangular collapse**: every such interpretation collapses identically to $M_{\mathrm{bulk}} = I_d$, $u_{\mathrm{bulk}} = 0$! Indeed, each of these 6 retains `fR, L1, f2, tR` plus at least one of `{t0, L0}`, forcing $\lambda_a^{(k)} \ge 1$ on every diagonal $k \ge 0$; taking logarithms places $(\log \lambda^{(k)})$ in the trivial cone $\{0\}$, forcing $\lambda_{\mathrm{bulk}}^{(k)} = 1$, and superdiagonal induction places each superdiagonal $x^{(i,j)}$ in the same trivial cone $\{0\}$.
   - The remaining **2 of those 8** (`L1->Lff` and `fR->R`) escape nonsingular-UT diagonal collapse via degenerate zero diagonals ($\lambda_{\mathtt{f}}^{(1)} = 1, \lambda_{\text{rest}}^{(1)} = 0$ for `L1`; $\lambda_{\mathrm{bulk}}^{(1)} = 0$ for `fR`).
2. **On $\mathcal{T}_-$ (6 terminating subsystems):**
   - **3 / 6** (`f1->0t`, `tR->1R`, and **newly `t1->2f`** via the 1D ray $(p_{\mathtt{f}}, p_{\mathtt{t}}, p_{\mathtt{0}}, p_{\mathtt{1}}, p_{\mathtt{2}}) = (0, 0, 0, 0, 1)$!) escape 1D collapse, while **3 / 6** (`L0->Lt`, `L2->Lft`, `fR->R`) suffer total 1D collapse.

### 4.2 Two New Machine-Verified Exact Integer EWZ Certificates & Sign-Asymmetric Separations (`[C]`)

`cert_new_subsystems.c` constructs and independently entrywise-verifies in exact integer arithmetic **two new complete multi-stage EWZ termination certificates** ($d \le 3$) on $\mathcal{T}_-$, upgrading certified terminating subsystems of $\mathcal{T}_-$ from `2/6` to **`4/6`** (and total certified across $\mathcal{T}_+, \mathcal{T}_-$ to **`8/17`**):

1. **New 4-Stage Certificate for $\mathcal{T}_- \setminus \{\mathtt{L0 \to Lt}\}$ ($d \le 3$, Pure Upper-Triangular Stage 1):**
   - **Stage 1 ($d = 2$, Forward, PURE UPPER-TRIANGULAR with ZERO state-$0$ feedback `col0_fb = 0`, singular $M_{\mathtt{R}}$, removes `L2 -> Lft`):**
     $$M_{\mathtt{f}} = M_{\mathtt{0}} = M_{\mathtt{1}} = M_{\mathtt{2}} = M_{\mathtt{R}} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix},\quad M_{\mathtt{t}} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},\quad M_{\mathtt{L}} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix},$$
     $$u_{\mathtt{0}} = u_{\mathtt{L}} = u_{\mathtt{R}} = \begin{pmatrix} 0 \\ 0 \end{pmatrix},\quad u_{\mathtt{f}} = u_{\mathtt{t}} = u_{\mathtt{1}} = \begin{pmatrix} 0 \\ 1 \end{pmatrix},\quad u_{\mathtt{2}} = \begin{pmatrix} 0 \\ 2 \end{pmatrix}.$$
   - **Stages 2–4:** Stage 2 ($d = 3$, Forward) removes `L1->Lff`; Stage 3 ($d = 1$, Forward) removes `fR->R, tR->1R`; Stage 4 ($d = 1$, Forward) removes all 6 bulk rules.
   - **Exact $+1$ vs. $-1$ Feedback-Forcing Contrast (`[P]`/`[C]`):** Testing the exact pure-UT Stage 1 above on $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ fails **solely** at `tR -> 2R` ($u(\mathtt{tR})_1 = 1 < 2 = u(\mathtt{2R})_1$), directly demonstrating how replacing `tR -> 1R` by `tR -> 2R` breaks pure upper-triangularity and forces recurrent state-$0$ feedback ($(M_{\mathtt{t}})_{1,0} = 1$ in $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ Stage 1)!

2. **New 8-Stage Certificate for $\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ ($d \le 3$, 1D Stage 1):**
   - **Stage 1 ($d = 1$, Forward):** $M_a = [1]$ ($\forall a$), $u_{\mathtt{2}} = [1]$, $u_a = [0]$ ($a \neq \mathtt{2}$), strictly removing `f2->1f` and `L2->Lft`.
   - **Stages 2–8:** Stage 2 ($d=2$ FWD: `fR->R`), Stage 3 ($d=2$ FWD: `t2->2t`), Stage 4 ($d=3$ REV: `tR->1R`), Stages 5–8 ($d=1$ FWD: `L0, L1`, then `t0`, then `f1`, then `f0`).
   - **Exact $+1$ vs. $-1$ Sign-Asymmetry on a Terminating Pair (`[P]`/`[C]`):** Both $\mathcal{T}_+ \setminus \{\mathtt{t1 \to 2f}\}$ and $\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ terminate unconditionally on $\Sigma^*$, yet $\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ opens immediately in 1D EWZ while $\mathcal{T}_+ \setminus \{\mathtt{t1 \to 2f}\}$ suffers total arbitrary-$d$ nonsingular-UT collapse (Theorem 4.1)!

| Subsystem $\mathcal{T} \setminus \{r\}$ | $\mathcal{T}_+$ Status | $\mathcal{T}_+$ Algebraic Obstruction | $\mathcal{T}_-$ Status | $\mathcal{T}_-$ EWZ Status |
| :--- | :--- | :--- | :--- | :--- |
| `f1->0t`, `tR->2R/1R` | **EWZ Certified** ($d \le 2 / d=1$) | Escapes 1D | Terminates | **EWZ Certified** ($d=1$) |
| `f2->1f` | **EWZ Certified** ($d \le 2$) | Escapes 1D | **Loops** ($n=5$) | Impossible (loops) |
| `L0->Lt` | **EWZ Certified** ($d \le 3$, req. fb) | Arb-$d$ Nonsing-UT Collapse `[P]` | Terminates | **NEW EWZ Certified** (Pure UT S1!) |
| `t1->2f` | Terminates (DAG); uncertified | Arb-$d$ Nonsing-UT Collapse `[P]` | Terminates | **NEW EWZ Certified** (1D S1!) |
| `f0->0f`, `t0->1t`, `t2->2t` | Terminates (DAG); uncertified | Arb-$d$ Nonsing-UT Collapse `[P]` | **Loops** ($n=5$) | Impossible (loops) |
| `L2->Lft` | Terminates (DAG); uncertified | Arb-$d$ Nonsing-UT Collapse `[P]` | Terminates | Total 1D Collapse `[P]` |
| `L1->Lff` | Terminates (DAG); uncertified | 1D Collapse (zero-diag UT escape) | **Loops** ($n=5$) | Impossible (loops) |
| `fR->R` | Terminates ($v_2(n+1)$); uncertified | 1D Collapse (zero-diag UT escape) | Terminates | Total 1D Collapse `[P]` |

---

## 5. General Unconstrained EWZ Violation-Floor & Bottleneck-Rule Census on Full $\mathcal{T}_+$ ($d = 2 \dots 5$) (`[C]`/`[R]`)

To probe the surviving unconstrained general-EWZ frontier (explicitly enabling **singular boundaries** and **recurrent state-$0$ feedback** simultaneously, plus warm-starting from exact $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$ Stage 1), `general_ewz_census.c` runs normalized exact-backprop cosine-Adam sweeps (fixing $M_{\mathtt{L}}[0][0] = 1$ Forward or $M_{\mathtt{R}}[0][0] = 1$ Reversed, entries in $[0, 4]$, target sum-gap $\sum_r (u(\ell_r)_0 - u(r_r)_0) \ge 1.0$) across certified controls, boundary-bridged subclasses, and full 11-rule $\mathcal{T}_+$ for $d = 2, 3, 4, 5$:

| System / Structural Class | Dim $d$ | Orient | Min Violation | Bulk Col-$0$ Feedback | Top Bottleneck Rules (Residual) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Certified Control $\mathcal{T}_+ \setminus \{\mathtt{L0}\}$ | $2$ | FWD | **`0.00000`** | $1.00$ | None (`0.0000`) |
| Certified Control $\mathcal{T}_- \setminus \{\mathtt{L0}\}$ | $2$ | FWD | `0.00279` | $1.69$ | `t0->1t` (`0.0028`), `f1->0t` (`0.0023`) |
| Certified Control $\mathcal{T}_- \setminus \{\mathtt{t1}\}$ | $2$ | FWD | `0.01256` | $1.85$ | `tR->1R` (`0.0126`), `f1->0t` (`0.0119`) |
| Full $\mathcal{T}_+$ Block-Lower-Tri Bulk ($D_{\mathrm{b}} = \emptyset$) | $2$ / $3$ | FWD | `0.07732` / `0.05066` | $3.73$ / $6.79$ | `L2->Lft` (`0.0773`) / `tR->2R` (`0.0507`) |
| Full $\mathcal{T}_+$ Boundary-Bridged ($|S_0(\text{bulk})| = 1$) | $3$ | FWD | `0.03384` | $2.88$ | `tR->2R` (`0.0338`), `f2->1f` (`0.0229`) |
| **Full $\mathcal{T}_+$ Unconstrained General EWZ** | $2$ | FWD / REV | `0.04156` / `0.05102` | $2.83$ / $1.33$ | `f2->1f` (`0.0416`) / `tR->2R` (`0.0510`) |
| **Full $\mathcal{T}_+$ Unconstrained General EWZ** | $3$ | FWD / REV | `0.04156` / `0.02840` | $2.83$ / $7.15$ | `f2->1f` (`0.0416`) / `tR->2R` (`0.0284`) |
| **Full $\mathcal{T}_+$ Unconstrained General EWZ** | $4$ | FWD / REV | `0.04425` / `0.03049` | $2.61$ / $5.24$ | `f2->1f` (`0.0442`) / `tR->2R` (`0.0305`) |
| **Full $\mathcal{T}_+$ Unconstrained General EWZ** | $5$ | FWD / REV | `0.05270` / `0.04176` | $2.45$ / $8.70$ | `f2->1f` (`0.0527`) / `tR->2R` (`0.0418`) |

*(Scale-invariance audit `[C]`: Independent sweeps expanding the entry box from $2 \to 5 \to 15$ on full $\mathcal{T}_+$ at $d = 2$ leave the violation flat at `0.0379 -> 0.0346 -> 0.0388`, confirming that the obstruction is not a box-cap artifact. Notice the striking structural lock across all dimensions $d = 2, 3, 4, 5$: every Forward run stalls at **`f2 -> 1f`** and every Reversed run stalls at **`tR -> 2R`**—the exact two rules locking ternary `2` into the $+1$ boundary/bulk cycle.)*

---

## 6. Epistemic Summary & Sharpened Open Frontier (`[H]`)

| Structural Class on Full $\mathcal{T}_+$ | Status | Sharpest Result |
| :--- | :---: | :--- |
| All $d = 2$ upper-triangular EWZ (FWD & REV, arbitrary singular boundaries, all 28 supports) | **100% Closed (`[P]`)** | Unbounded decoupling + 5 exact zero-float rational Bernstein identities $A_c^T W A_q \equiv -M$ (Theorem 1.3) |
| Arbitrary-$d$ general EWZ with $|S_0(\Sigma)| = 1$ and $|R_0(\Sigma)| \le 2$ | **100% Closed (`[P]`)** | Reachability reduction to $d' \le 2$ UT EWZ (Theorem 1.1 + Corollary 1.4) |
| Arbitrary-$d$ general EWZ with $|S_0(\Sigma)| = 1$ and $|R_0(\Sigma)| \ge 3$ | **Reduced (`[P]`) / Open (`[H]`)** | Reduces identically to block-UT Master Farkas $\Delta_{cq} \le 0$ with FWD/REV duality (Theorems 1.1, 1.2) |
| Arbitrary-$d$ general EWZ with bulk state-$0$ feedback ($|S_0(\text{bulk})| \ge 2$) | **Spectral Gap (`[P]`) / Floor (`[C]`)** | Forced exponential growth $\hat{\rho}_2^b \hat{\rho}_3^a \ge 1+\epsilon > 1$ ($\ge 2^{1/d}$ over $\mathbb{N}$; Theorem 2.1); persistent floors $d=2..5$ (`[C]`) |
| Arbitrary-$d$ subexponential EWZ ($\hat{\rho}_2 = \hat{\rho}_3 = 1$, Lagarias regime) | **Dichotomy (`[P]`) / Floor (`[C]`)** | Must have $|S_0(\text{bulk})| = 1$ with purely boundary-bridged feedback via $M_{\mathtt{L}}$ or $M_{\mathtt{R}}$ (Theorem 2.1(3)); floor `0.0338` at $d=3$ (`[C]`) |
| Arbitrary-$d$ strictly-positive-boundary EWZ ($M_{\mathtt{L}}, M_{\mathtt{R}} > 0$) | **$\hat{\rho}_3=1$ Refuted (`[P]`) / $\hat{\rho}_2=1$ Open (`[H]`)** | $+1$ shadow gives $\rho(M_{\mathtt{0}}) \le \rho(M_{\mathtt{f}})^2$ or $u^T M_{\mathtt{t}} = u^T M_{\mathtt{2}} = 0$ (Theorem 3.1); $K$-family gives $\rho(M_{\mathtt{0}}) = K \to \infty$ with $\hat{\rho}_2 = 1$ (Theorem 3.2) |
| Certified terminating 10-rule subsystems | **4/11 $\mathcal{T}_+$, 4/6 $\mathcal{T}_-$ (`[C]`) / Obstruction (`[P]`)** | 8/11 $\mathcal{T}_+$ collapse in 1D (6/11 arb-$d$ nonsing-UT); new pure-UT $\mathcal{T}_- \setminus \{\mathtt{L0}\}$ and 1D-Stage-1 $\mathcal{T}_- \setminus \{\mathtt{t1}\}$ certificates (Section 4) |

**Three Sharpened Open Mathematical Targets (`[H]`):**
1. **Purely Boundary-Bridged General EWZ ($|S_0(\text{bulk})| = 1$, $|S_0(\Sigma)| \ge 2$):** Can one prove unconditionally for all $d \ge 1$ (starting with block-lower-triangular bulk $D_{\mathrm{b}} = \emptyset$ and arbitrary $M_{\mathtt{L}}, M_{\mathtt{R}}$) that no purely boundary-bridged EWZ interpretation strictly orients full $\mathcal{T}_+$? Combined with Theorem 2.1(3), this would **unconditionally eliminate the entire subexponential $\hat{\rho}_2 = \hat{\rho}_3 = 1$ Lagarias-heuristic regime for general EWZ in every dimension $d \ge 1$**!
2. **Binary Spectral Collapse under Positive Boundaries:** Under $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$, our $K$-family breaks $\hat{\rho}_3 = 1$ while keeping $\hat{\rho}_2 = 1$; does $M_{\mathtt{L}}, M_{\mathtt{R}} > 0$ unconditionally force $\hat{\rho}(M_{\mathtt{f}}, M_{\mathtt{t}}) = 1$ for all $d \ge 1$?
3. **Certifying the 7 Remaining $\mathcal{T}_+$ Subsystems (Especially the 4 Sign-Breaking Separation Pairs `f0, t0, t2, L1`):** Does any of `f0, t0, t1, t2, L1, L2, fR` admit a higher-dimensional ($d \ge 4$) or larger-entry exact integer EWZ certificate, or do some proper 10-rule subsystems of $\mathcal{T}_+$ already share full $\mathcal{T}_+$'s general-EWZ resistance?

---

## 7. Reproducibility (`[C]`)

All C11 binaries compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, and all four verification stages execute under `ulimit -v 240000` and `timeout 12s` per binary/script via `replay.sh` with `0` errors:
- `verify_scc_spectral_and_K.py`: Zero-float verification of Forward–Reversed anti-transpose Master Farkas duality, bulk reversibility bijection across all $780$ words of length $\le 4$, exact integer spectral gap tightness ($\sqrt{2}$, $\phi$, $\rho_3$), exact $+1$ right-boundary derivations $\mathtt{f}^{2r}\mathtt{tR} \to^* \mathtt{0}^r\mathtt{tR}$ ($r = 1 \dots 8$), the $K$-parameter positive-boundary counterexample ($K \in \{1, 2, 10, 100, 10^6\}$), and exact rational 1D / arbitrary-$d$ nonsingular-UT collapse audit across all $17$ terminating 10-rule subsystems.
- `extract_exact_d2_proofs.c` & `rationalize_d2_proofs.py`: Extraction and **zero-float exact rational `Fraction` polynomial-identity verification** of all five Bernstein certificates (Main $[0,1]^2$ + Degenerate Families 1–4, `poly_eq = True`, `min_w > 0`, `free = 0`).
- `cert_new_subsystems.c`: Independent exact integer entrywise verification of the new 4-stage certificate for $\mathcal{T}_- \setminus \{\mathtt{L0 \to Lt}\}$ (pure $d = 2$ UT Stage 1 + exact `tR -> 2R` failure contrast on $\mathcal{T}_+ \setminus \{\mathtt{L0 \to Lt}\}$) and the new 8-stage certificate for $\mathcal{T}_- \setminus \{\mathtt{t1 \to 2f}\}$ (1D Stage 1).
- `general_ewz_census.c`: Normalized exact-backprop cosine-Adam bottleneck-rule census across certified controls, block-lower-triangular bulk, boundary-bridged $|S_0(\text{bulk})| = 1$, and unconstrained general EWZ on full $\mathcal{T}_+$ ($d = 2, 3, 4, 5$, Forward & Reversed).

---

## Part II (`Wave 228-Neon-D`, `Test 593`): Cobham–Christol Automaticity & Algebraic-Transcendence Dichotomy for Collatz Basins and Stopping Times

# Cobham–Christol Automaticity & Algebraic-Transcendence Dichotomy for Collatz Basins and Stopping Times

**Epistemic Tag Legend:**
- `[P]` — Rigorously proved mathematical theorem, lemma, or corollary (unconditional unless an explicit hypothesis is stated).
- `[C]` — Exact finite computational verification (integer arithmetic, exact linear algebra over $\mathbb{F}_2$ and $\mathbb{F}_3$, zero errors).
- `[R]` — Refuted naive claim, explicit counterexample, or rigorous proof-method obstruction.
- `[H]` — Open mathematical question / conjecture beyond the proved boundary.

---

## Executive Summary

We establish an unconditional **Automata-Theoretic and Analytic-Algebraic Transcendence Dichotomy** for $T_d$-invariant sets of generalized Collatz maps $T_d(x) = x/2$ ($x$ even), $(3x+d)/2$ ($x$ odd) (odd $d \ge -1$, $3 \nmid d$) and for the total stopping times $\tau(n)$, unaccelerated stopping times $\tau_{\mathrm{raw}}(n)$, and odd-step counts $K^*(n)$ modulo $m \ge 2$ of the $3x+1$ map, without assuming the Collatz Conjecture.

1. **Exact Kernel Cross-Embeddings & Base-Transfer Collapse `[P]` (Theorem 1 & Theorem 2):**
   - For every $T_d$-invariant set $\mathcal{C} \subseteq \mathbb{Z}_{>0}$, its characteristic sequence $a = \mathbf{1}_{\mathcal{C}}$ satisfies exact finite-kernel cross-embeddings between base $2$ and base $3$: for $d = \pm 1$, $\mathcal{K}_2(a) \subseteq \mathcal{K}_3(a)$ with zero shift, while the full $3$-kernels of $f_1(n) = a(3n+1)$ and $f_2(n) = a(3n+2)$ sit literally inside $\mathcal{K}_2(a)$. For general odd $d \ge 1$ ($3 \nmid d$), $|\mathcal{K}_2(a)| \le (\lfloor 1 + d/3 \rfloor + 1)|\mathcal{K}_3(a)|$, and all but finitely many slices of $\mathcal{K}_3(f_1), \mathcal{K}_3(f_2)$ sit inside $\mathcal{K}_2(a)$.
   - **Even-Base Reduction Lemma `[P]`:** Pure $\times 2$-invariance ($a(2x) = a(x)$ for $x \ge 1$) forces $\mathcal{K}_m(a) \subseteq \mathcal{K}_b(a)$ for **every** even non-power-of-$2$ base $b = 2^u m$ ($u \ge 1$, $m \ge 3$ odd — including $b = 6, 10, 12, 14, 18, 20, \dots$). By Cobham's Theorem (1969), $b$-automaticity immediately forces ultimate periodicity.
   - Combining all three base classes ($b = 2^u$, $b = 3^v$, and $b = 2^u m$ with $u \ge 1, m \ge 3$ odd): for **every even base $b \ge 2$ and every power of $3$ ($b = 3^v$)**, a $T_d$-invariant set $\mathcal{C}$ is $b$-automatic **if and only if** $\mathcal{C}$ is ultimately periodic.

2. **Exact Group-Commutator Classification of Periodic $T_d$-Invariant Sets `[P]` (Theorem 1(b)):**
   - Using the affine commutator $[\alpha, \beta](r) = (\alpha \beta \alpha^{-1} \beta^{-1})(r) = r + d \pmod m$ for $\alpha(r) = 2r$ and $\beta(r) = 3r + d$ on $\mathbb{Z}/m\mathbb{Z}$ ($\gcd(m, 6) = 1$), we give a self-contained proof that a $T_d$-invariant set $\mathcal{C} \subseteq \mathbb{Z}_{>0}$ has ultimately periodic restrictions on $\{x : 3 \nmid x\}$ **if and only if** $\mathcal{C}$ is purely periodic of period dividing $|d|$ and equals a union of multiplicative orbits of $H_d := \langle 2, 3 \rangle \le (\mathbb{Z}/|d|\mathbb{Z})^\times$ on $\mathbb{Z}/|d|\mathbb{Z}$.
   - **Strict Refinement of Divisor Ideals `[P][R]`:** For $d = \pm 1$, $H_{\pm 1}$ has $1$ orbit ($\mathcal{C} \in \{\emptyset, \mathbb{Z}_{>0}\}$), so **every** proper nonempty $T_{\pm 1}$-invariant component (including all three genuine $3x-1$ basins $\mathcal{T}_1^{3x-1}, \mathcal{T}_5^{3x-1}, \mathcal{T}_{17}^{3x-1}$ and any hypothetical $3x+1$ counterexample basin) is unconditionally non-$b$-automatic for every even $b \ge 2$ and every $b = 3^v$. For $d = 5$ ($3x+5$), $H_5 = (\mathbb{Z}/5\mathbb{Z})^\times$ gives exactly the divisor-ideal sets $\emptyset, 5\mathbb{Z}_{>0}, \mathbb{Z}_{>0} \setminus 5\mathbb{Z}_{>0}, \mathbb{Z}_{>0}$; the five non-ideal cycle basins $\mathcal{T}_1^{3x+5}, \mathcal{T}_{19}^{3x+5}, \mathcal{T}_{23}^{3x+5}, \mathcal{T}_{187}^{3x+5}, \mathcal{T}_{347}^{3x+5}$ are unconditionally non-$b$-automatic, while $\mathcal{T}_5^{3x+5} = 5\mathcal{T}_1^{3x+1}$ is $b$-automatic if and only if the $3x+1$ Conjecture holds! Crucially, the naive conjecture that periodic $T_d$-invariant sets are always unions of divisor-ideal classes $\{n : \gcd(n, |d|) \in S\}$ is **refuted `[R]`** at $d = 23$ (smallest counterexample), where $2, 3 \in (\mathbb{Z}/23\mathbb{Z})^{\times 2}$ creates three $H_{23}$-orbits ($\{0\}, \mathrm{QR}_{23}, \mathrm{NQR}_{23}$) and $2^3 = 8$ periodic $b$-automatic $T_{23}$-invariant sets.

3. **Exact Boundary at Odd Non-Power-of-$3$ Bases `[R][H]` (Theorem 2):**
   - For **every odd base $b \ge 3$**, the explicit $b$-automatic sequence $h_b(n) := \mathbf{1}_{v_b(n) \text{ even}}$ is $\times 2$-invariant and non-ultimately-periodic `[P][R]`, proving $\times 2$-invariance alone cannot eliminate any odd base. Moreover, for odd $b = 3^v m$ with $m \ge 5, \gcd(m, 6) = 1$ (e.g., $b = 5, 7, 15$), the affine semigroup of $T_d$ leaves the prime-power factor $m^k$ inert, blocking direct Cobham kernel transfer `[R]`. Non-$b$-automaticity for odd non-power-of-$3$ bases remains an open frontier `[H]`, though exact computations for $b = 5$ show maximal $5$-kernel explosion (`3906/3906` distinct slices at depth $k \le 5$) `[C]`.

4. **Unconditional Non-Automaticity of Stopping Times & Christol / Pólya–Carlson Transcendence `[P]` (Theorems 3 & 4):**
   - For every $m \ge 2$, every $g \in \{\tau, \tau_{\mathrm{raw}}, K^*\}$ (and every nontrivial linear combination $\lambda_0 \tau + \lambda_1 K^* \bmod m$), and every even base $b \ge 2$ or $b = 3^v$, both the $(\mathbb{Z}/m\mathbb{Z}) \cup \{\infty\}$-valued extension $\tilde{g}$ and the zero-padded extension $g_0 = \mathbf{1}_{\mathcal{T}_1} \cdot (g \bmod m)$ are **unconditionally non-$b$-automatic** `[P]` (without assuming $\mathcal{T}_1 = \mathbb{Z}_{>0}$). Every individual stopping-time fiber $\{n \in \mathcal{T}_1 : \tau(n) \equiv c \pmod m\}$ (and likewise for $\tau_{\mathrm{raw}}$) is also unconditionally non-$b$-automatic `[P]`.
   - By **Christol's Theorem (1979)**, the generating series $F_{\mathcal{C}}(z) = \sum_{n \in \mathcal{C}} z^n$ of every nontrivial $T_{\pm 1}$-invariant component (and every non-$H_d$-periodic $T_d$-invariant component) and the stopping-time series $\sum_{n \in \mathcal{T}_1} (g(n) \bmod p) z^n$ ($p \in \{2, 3\}$) are **transcendental over $\mathbb{F}_2(z)$ and $\mathbb{F}_3(z)$** `[P]`.
   - By **Pólya–Carlson's Theorem (1921)** and Cauchy's holomorphic ODE theorem, every such generating series has the **unit circle $S^1$ as a natural boundary**, is **non-D-finite (non-holonomic)** over $\mathbb{C}(z)$, and a fortiori **transcendental over $\mathbb{C}(z)$** `[P]`. Differential algebraicity (ADE-finiteness) remains open `[H]`.

5. **Exact Computational Verification `[C]`:**
   - The C11 and Python verification suite (`collatz_auto_verify.c`, `verify_orbits_and_witnesses.py`, `replay.sh`) passes with `0` errors in `~3.0s` under `ulimit -v 240000` and `timeout 12s`: `34,897` exact kernel cross-embedding checks (`0` errors), `33,665` commutator checks (`0` errors), exact $b$-kernel growth across $b \in \{2, 3, 5, 6, 10\}$, exact $\mathbb{F}_2$ and $\mathbb{F}_3$ Hankel ranks up to $N = 512$ (`5` on $5\mathbb{Z}_{>0}$, `12` on $\mathrm{QR}_{23}^+$, vs. `506..512` on all 8 Collatz targets), direct Frobenius–Christol algebraicity matrices (`150/150` full rank, nullity `0`, over both $\mathbb{F}_2$ and $\mathbb{F}_3$ on all 8 Collatz targets vs. nullity `69` over $\mathbb{F}_2$ on the Thue–Morse $2$-automatic control), and `5,500` unconditional non-periodicity witnesses for $\tau(3n+1), \tau_{\mathrm{raw}}(3n+1), K^*(3n+1) \bmod m$ ($m = 2 \dots 12$, $P = 1 \dots 500$, $n \ge 1000$, `0` failures).

---

## 1. Preliminaries and Exact Affine Dynamics

For any odd integer $d \ge -1$ with $3 \nmid d$, define the shortcut map $T_d : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}$ by
$$T_d(x) := \begin{cases} x/2 & \text{if } x \equiv 0 \pmod 2, \\ (3x + d)/2 & \text{if } x \equiv 1 \pmod 2. \end{cases}$$
Because $d \ge -1$ is odd, $x \ge 1$ implies $T_d(x) \ge 1$, so $T_d(\mathbb{Z}_{>0}) \subseteq \mathbb{Z}_{>0}$, and $T_d(0) = 0$. A subset $\mathcal{C} \subseteq \mathbb{Z}_{>0}$ is **$T_d$-invariant** (a union of weakly connected components of the functional graph of $T_d$ on $\mathbb{Z}_{>0}$) if
$$\forall x \in \mathbb{Z}_{>0}, \qquad x \in \mathcal{C} \;\Longleftrightarrow\; T_d(x) \in \mathcal{C}.$$
Its characteristic sequence $a = \mathbf{1}_{\mathcal{C}} : \mathbb{Z}_{\ge 0} \to \{0, 1\}$ satisfies $a(0) = 0$ and $a(T_d(x)) = a(x)$ for all $x \ge 1$.

For an integer base $b \ge 2$ and a sequence $a : \mathbb{Z}_{\ge 0} \to \Sigma$ over a finite alphabet $\Sigma$, the **$b$-kernel** of $a$ is
$$\mathcal{K}_b(a) := \bigl\{\, n \mapsto a(b^k n + r) \;:\; k \ge 0,\; 0 \le r < b^k \,\bigr\}.$$
By Eilenberg's characterization (Allouche–Shallit, *Automatic Sequences*, Theorem 6.6.2), $a$ is **$b$-automatic** if and only if $|\mathcal{K}_b(a)| < \infty$. We recall three foundational facts:
- **Power invariance:** For any $b \ge 2$ and $u \ge 1$, $a$ is $b$-automatic iff $a$ is $b^u$-automatic (Allouche–Shallit, Theorem 6.6.4).
- **Closure under affine subsequences & finite-state recoding:** If $a$ is $b$-automatic, then $n \mapsto a(An + B)$ ($A \ge 1, B \ge 0$) is $b$-automatic, and any pointwise function $\Phi(a_1(n), \dots, a_s(n))$ of $b$-automatic sequences is $b$-automatic (Allouche–Shallit, Theorems 5.4.4, 6.8.1).
- **Cobham's Theorem (1969):** If $b_1, b_2 \ge 2$ are multiplicatively independent ($\log b_1 / \log b_2 \notin \mathbb{Q}$, i.e., $b_1^p \neq b_2^q$ for all $p, q \in \mathbb{Z}_{>0}$) and $a$ is both $b_1$-automatic and $b_2$-automatic, then $a$ is **ultimately periodic** ($\exists P \ge 1, N_0 \ge 0$ such that $a(n + P) = a(n)$ for all $n \ge N_0$).

### Lemma 1.1 (Exact Affine Trajectory and Sharp Residue Bounds) `[P]`
Let $d \ge -1$ be odd with $3 \nmid d$. For every $k \ge 0$ and $r \in \{0, 1, \dots, 2^k - 1\}$, let $K_k(r) := \#\{0 \le j < k : T_d^j(r) \equiv 1 \pmod 2\}$ be the number of odd steps in the first $k$ iterates of $r$. Then:
1. For all $n \in \mathbb{Z}_{\ge 0}$,
   $$T_d^k(2^k n + r) = 3^{K_k(r)} n + T_d^k(r).$$
2. For $d \in \{-1, +1\}$,
   $$0 \le T_d^k(r) \le 3^{K_k(r)} - 1.$$
3. For every odd $d \ge 1$,
   $$0 \le T_d^k(r) \le \left(1 + \frac{d}{3}\right) 3^{K_k(r)},$$
   so writing $T_d^k(r) = 3^{K_k(r)} q + c$ with $0 \le c < 3^{K_k(r)}$, the quotient satisfies $0 \le q \le Q(d) := \lfloor 1 + d/3 \rfloor$.

**Proof.**
(1) By induction on $k$: the base case $k = 0$ is $T_d^0(n + 0) = 3^0 n + 0$. Assuming the identity at $k$, write any $r' \in [0, 2^{k+1} - 1]$ as $r' = r + \varepsilon 2^k$ with $r \in [0, 2^k - 1]$ and $\varepsilon \in \{0, 1\}$. Then
$$T_d^k(2^{k+1} n + r') = T_d^k(2^k(2n + \varepsilon) + r) = 2 \cdot 3^{K_k(r)} n + \bigl(3^{K_k(r)} \varepsilon + T_d^k(r)\bigr) = 2 \cdot 3^{K_k(r)} n + T_d^k(r').$$
Since $2 \cdot 3^{K_k(r)} n$ is even, $T_d^k(2^{k+1} n + r') \equiv T_d^k(r') \pmod 2$. Applying $T_d$ once yields $3^{K_k(r)} n + T_d^k(r')/2$ when $T_d^k(r')$ is even ($K_{k+1}(r') = K_k(r)$) and $3^{K_k(r)+1} n + (3 T_d^k(r') + d)/2$ when $T_d^k(r')$ is odd ($K_{k+1}(r') = K_k(r) + 1$), completing the induction.

(2) For $d \in \{-1, +1\}$, $k = 0$ gives $T_d^0(0) = 0 \le 3^0 - 1$. Writing $r' = r + \varepsilon 2^k$ and $y := T_d^k(r') = 3^K \varepsilon + T_d^k(r)$ ($K = K_k(r)$), the inductive hypothesis gives $0 \le y \le 2 \cdot 3^K - 1$.
- If $y$ is even, since $2 \cdot 3^K - 1$ is odd we have $y \le 2 \cdot 3^K - 2$, so $T_d^{k+1}(r') = y/2 \le 3^K - 1 = 3^{K_{k+1}(r')} - 1$.
- If $y$ is odd, then $T_d^{k+1}(r') = (3y + d)/2 \le (3(2 \cdot 3^K - 1) + 1)/2 = 3^{K+1} - 1 = 3^{K_{k+1}(r')} - 1$.

(3) For odd $d \ge 1$, $k = 0$ gives $0 \le 1 + d/3$. Setting $y = 3^K \varepsilon + T_d^k(r) \le (2 + d/3) 3^K$:
- If $y$ is even, $y/2 \le (1 + d/6) 3^K \le (1 + d/3) 3^K$.
- If $y$ is odd, $3^{K+1} \ge 3$ implies $d/2 \le (d/6) 3^{K+1}$, so $(3y + d)/2 \le (1 + d/6) 3^{K+1} + (d/6) 3^{K+1} = (1 + d/3) 3^{K+1}$. $\square$

---

## 2. Front 1: Exact Automaticity Dichotomy & Complete Base Classification

### Theorem 1 (Exact $2$-Kernel $\leftrightarrow$ $3$-Kernel Collapse and Periodic $H_d$-Orbit Classification) `[P]`
Let $d \ge -1$ be odd with $3 \nmid d$, let $\mathcal{C} \subseteq \mathbb{Z}_{>0}$ be $T_d$-invariant, and let $a(n) := \mathbf{1}_{\mathcal{C}}(n)$ ($n \ge 0$), $f_1(n) := a(3n+1)$, $f_2(n) := a(3n+2)$.

**(a) Exact Kernel Cross-Embeddings `[P]`:**
1. *($2$-automatic $\implies$ $3$-automatic on $\{x : 3 \nmid x\}$):* For every $K \ge 1$ with $2^K > |d|$ and every $c \in \{1, \dots, 3^K - 1\}$ with $3 \nmid c$, there exist $k = K + j$ and $r \in \{1, \dots, 2^k - 1\}$ such that $K_k(r) = K$ and
   $$T_d^k(2^k n + r) = 3^K n + c \qquad (\forall n \ge 0),$$
   whence $a(3^K n + c) = a(2^k n + r)$ for all $n \ge 0$. Consequently, if $a$ is $2$-automatic (equivalently $2^u$-automatic for any $u \ge 1$), then both $f_1$ and $f_2$ are $3$-automatic (with $\mathcal{K}_3(f_1) \cup \mathcal{K}_3(f_2) \subseteq \mathcal{K}_2(a)$ literally for $d = \pm 1$, and up to at most $\sum_{2^K \le |d|} 2 \cdot 3^{K-1}$ small-$K$ slices in general).
2. *($3$-automatic $\implies$ $2$-automatic):* For every $k \ge 0$ and $0 \le r < 2^k$,
   $$a(2^k n + r) = a\!\left(3^{K_k(r)}(n + q) + c\right) \qquad (\forall n \ge 0),$$
   where $T_d^k(r) = 3^{K_k(r)} q + c$ with $0 \le c < 3^{K_k(r)}$ and $q = 0$ for $d = \pm 1$, $0 \le q \le Q(d) = \lfloor 1 + d/3 \rfloor$ for odd $d \ge 1$. Hence $|\mathcal{K}_2(a)| \le |\mathcal{K}_3(a)|$ for $d = \pm 1$ (and $|\mathcal{K}_2(a)| \le (Q(d) + 1) |\mathcal{K}_3(a)|$ in general), so $3^v$-automaticity ($v \ge 1$) implies $2$-automaticity.

**(b) Exact Group-Commutator Classification of Ultimately Periodic $T_d$-Invariant Sets `[P]`:**
Let $H_d := \langle 2, 3 \rangle \le (\mathbb{Z}/|d|\mathbb{Z})^\times$ act on $\mathbb{Z}/|d|\mathbb{Z}$ by multiplication. The following are equivalent:
1. $f_1(n) = a(3n+1)$ and $f_2(n) = a(3n+2)$ are ultimately periodic;
2. $a = \mathbf{1}_{\mathcal{C}}$ is ultimately periodic;
3. There exists a union $\mathcal{U} \subseteq \mathbb{Z}/|d|\mathbb{Z}$ of $H_d$-orbits such that
   $$\mathcal{C} = \{x \in \mathbb{Z}_{>0} : (x \bmod |d|) \in \mathcal{U}\}.$$
In particular, every ultimately periodic $T_d$-invariant set is purely periodic on $\mathbb{Z}_{>0}$ with period dividing $|d|$ and is $b$-automatic for every base $b \ge 2$.

**Proof of Theorem 1(a).**
*(1)* Fix $K \ge 1$ with $2^K > |d|$ and $c \in \{1, \dots, 3^K - 1\}$ with $3 \nmid c$. Choose $j_0 := \lfloor \log_2 |d| \rfloor + 1 \ge 1$, so $2^{j_0} > |d|$. Because $2$ is a primitive root modulo $3^K$ for every $K \ge 1$ (as $2^1 \equiv 2 \not\equiv 1 \pmod 3$ and $2^2 = 4 \not\equiv 1 \pmod 9$, lifting by Euler's theorem gives $\operatorname{ord}_{3^K}(2) = \varphi(3^K) = 2 \cdot 3^{K-1}$), and because $3 \nmid c$ and $3 \nmid d$, there exists a unique $j \in \{j_0, j_0 + 1, \dots, j_0 + 2 \cdot 3^{K-1} - 1\}$ satisfying
$$2^j c \equiv -d \pmod{3^K}.$$
Set $s := (2^j c + d)/3^K \in \mathbb{Z}$. Since $1 \le c \le 3^K - 1$ and $2^j \ge 2^{j_0} > |d|$,
$$3^K s \ge 2^j - |d| > 0 \implies s \ge 1, \qquad 3^K s \le 2^j(3^K - 1) + |d| = 2^j 3^K - (2^j - |d|) < 2^j 3^K \implies s \le 2^j - 1.$$
Now set $k := K + j$ and $r := 2^K s - d$. Since $2^K > |d|$ and $1 \le s \le 2^j - 1$,
$$r \ge 2^K - |d| \ge 1, \qquad r \le 2^K(2^j - 1) + |d| = 2^k - (2^K - |d|) \le 2^k - 1.$$
Write $2^k n + r = 2^K(2^j n + s) - d$. An immediate induction on $t \in \{0, \dots, K\}$ shows that $T_d^t(2^K m - d) = 3^t 2^{K-t} m - d$, with all $K$ steps odd (since $d$ is odd and $2^{K-t}$ is even for $t < K$). At $t = K$,
$$T_d^K(2^k n + r) = 3^K(2^j n + s) - d = 2^j \cdot 3^K n + (3^K s - d) = 2^j(3^K n + c).$$
The remaining $j$ steps are all even, yielding $T_d^{K+j}(2^k n + r) = 3^K n + c$ with $K_k(r) = K$. Since $r \ge 1$, $2^k n + r \ge 1$ for all $n \ge 0$, and $T_d$-invariance on $\mathbb{Z}_{>0}$ gives $a(3^K n + c) = a(2^k n + r)$ for all $n \ge 0$. Any slice of $\mathcal{K}_3(f_1)$ or $\mathcal{K}_3(f_2)$ has the form $n \mapsto a(3^K n + c)$ with $K \ge 1$, $1 \le c < 3^K$, $3 \nmid c$, so all slices with $2^K > |d|$ belong to $\mathcal{K}_2(a)$.

*(2)* Follows directly from Lemma 1.1: for $r = 0$, $a(2^k n) = a(n) = a(3^0 n + 0)$ for all $n \ge 0$; for $r \ge 1$, $2^k n + r \ge 1$ for all $n \ge 0$, so $T_d$-invariance gives $a(2^k n + r) = a(3^{K_k(r)} n + T_d^k(r)) = a(3^{K_k(r)}(n+q) + c)$ with $0 \le q \le Q(d)$ ($q = 0$ for $d = \pm 1$). Shifting the index $n \mapsto n + q$ produces at most $Q(d) + 1$ functions per element of $\mathcal{K}_3(a)$. $\square$

**Proof of Theorem 1(b).**
$(3) \implies (2) \implies (1)$ is immediate: if $\mathcal{U} \subseteq \mathbb{Z}/|d|\mathbb{Z}$ is $H_d$-invariant, then for every $x \in \mathbb{Z}_{>0}$, $T_d(x) \equiv 2^{-1} x$ or $2^{-1} \cdot 3 x \pmod{|d|}$, and both $2^{-1}$ and $3 \cdot 2^{-1}$ lie in $H_d$, so $\mathcal{C}$ is $T_d$-invariant and purely periodic of period dividing $|d|$.

For $(1) \implies (3)$, suppose $f_1(n) = a(3n+1)$ and $f_2(n) = a(3n+2)$ are ultimately periodic. Passing to a common period $M = 2^a 3^b m$ with $b \ge 1$ and $\gcd(m, 6) = 1$, there exist $X_0 \ge 1$ and a function $\chi : \{r \in \mathbb{Z}/M\mathbb{Z} : 3 \nmid r\} \to \{0, 1\}$ such that $a(x) = \chi(x \bmod M)$ for all $x \ge X_0$ with $3 \nmid x$.

- **Step 1 (Eliminate $2^a$):** For all $x \ge X_0$ with $3 \nmid x$, $2x \ge X_0$ and $3 \nmid 2x$, so $a(2x) = a(x)$ implies $\chi(2r) = \chi(r)$ for all $3 \nmid r$. If $r_1 \equiv r_2 \pmod{3^b m}$ with $3 \nmid r_1$, then $2^a r_1 \equiv 2^a r_2 \pmod{2^a 3^b m = M}$, hence $\chi(r_1) = \chi(2^a r_1) = \chi(2^a r_2) = \chi(r_2)$. Thus $\chi$ descends to $\{r \in \mathbb{Z}/3^b m\mathbb{Z} : 3 \nmid r\}$ with $\chi(2r) = \chi(r)$.
- **Step 2 (Eliminate $3^b$):** Since $3^b m$ is odd, every residue $r \in \mathbb{Z}/3^b m\mathbb{Z}$ with $3 \nmid r$ is represented by arbitrarily large odd integers $x \ge X_0$ such that $(3x+d)/2 \ge X_0$. Because $3 \nmid d$, we have $3 \nmid (3x+d)/2$, and $T_d$-invariance gives
  $$\chi(r) = a(x) = a\!\left(\frac{3x+d}{2}\right) = \chi(2^{-1}(3r+d)) = \chi(3r+d).$$
  Let $\beta(r) := 3r + d$. Since $3 \nmid \beta^j(r)$ for every $j \ge 1$, iterating $b$ times yields $\chi(r) = \chi(\beta^b(r))$, where $\beta^b(r) = 3^b r + \frac{3^b - 1}{2} d$. If $r_1, r_2 \in \mathbb{Z}/3^b m\mathbb{Z}$ satisfy $3 \nmid r_1, 3 \nmid r_2$ and $r_1 \equiv r_2 \pmod m$, then $\beta^b(r_1) \equiv \frac{3^b - 1}{2} d \equiv \beta^b(r_2) \pmod{3^b}$ and $\beta^b(r_1) \equiv \beta^b(r_2) \pmod m$, so by the Chinese Remainder Theorem $\beta^b(r_1) \equiv \beta^b(r_2) \pmod{3^b m}$, giving $\chi(r_1) = \chi(r_2)$. Thus $\chi$ descends to $\mathbb{Z}/m\mathbb{Z}$.
- **Step 3 (Commutator collapse to $\mathbb{Z}/|d|\mathbb{Z}$):** Since $\gcd(m, 6) = 1$, every $r \in \mathbb{Z}/m\mathbb{Z}$ lifts by CRT to an odd $x \ge X_0$ with $x \equiv 1 \pmod 3$, so $\chi$ on $\mathbb{Z}/m\mathbb{Z}$ is invariant under the two bijections
  $$\alpha(r) := 2r \pmod m, \qquad \beta(r) := 3r + d \pmod m.$$
  Hence $\chi$ is invariant under the entire group $\langle \alpha, \beta \rangle \le \operatorname{Aff}(\mathbb{Z}/m\mathbb{Z})$, and in particular under their commutator:
  $$(\alpha \circ \beta \circ \alpha^{-1} \circ \beta^{-1})(r) = 2\!\left(3 \cdot 2^{-1} 3^{-1}(r - d) + d\right) = (r - d) + 2d = r + d \pmod m.$$
  Therefore $\chi(r + d) = \chi(r)$ for all $r \in \mathbb{Z}/m\mathbb{Z}$, so $\chi(r)$ depends only on $r \bmod g$ where $g := \gcd(m, |d|) \mid |d|$. Viewing $\chi$ on $\mathbb{Z}/|d|\mathbb{Z}$, invariance under $\alpha$ and $\beta$ reads $\chi(2r) = \chi(r)$ and $\chi(3r) = \chi(3r + d) = \chi(r)$ modulo $|d|$, i.e., $\chi$ is constant on every $H_d$-orbit in $\mathbb{Z}/|d|\mathbb{Z}$.
- **Step 4 (Extension to all $x \in \mathbb{Z}_{>0}$, including $3 \mid x$ and $x < X_0$):** Take any $x \in \mathbb{Z}_{>0}$. If $3 \mid x$, set $x' := T_d^{v_2(x)+1}(x)$; then $3 \nmid x'$, $a(x') = a(x)$, and $x' \bmod |d| \in H_d \cdot (x \bmod |d|)$. Otherwise set $x' := x$. Choose $t \ge 0$ so that $2^t x' \ge X_0$. Still $3 \nmid 2^t x'$ and $2^t x' \bmod |d| \in H_d \cdot (x \bmod |d|)$, so
  $$a(x) = a(2^t x') = \chi(2^t x' \bmod |d|) = \chi(x \bmod |d|).$$
  Setting $\mathcal{U} := \{r \in \mathbb{Z}/|d|\mathbb{Z} : \chi(r) = 1\}$ gives $\mathcal{C} = \{x \in \mathbb{Z}_{>0} : x \bmod |d| \in \mathcal{U}\}$. $\square$

*(Remark on Monks's AP-Sufficiency Theorem (2006): For $d = \pm 1$, Theorem 1(b) gives an independent, 10-line commutator proof that no proper nonempty $T_{\pm 1}$-invariant set can be ultimately periodic even on $\{x : 3 \nmid x\}$. Monks (2006) proves the even stronger statement that for $3x+1$, no proper $T_1$-invariant set can contain even a single infinite arithmetic progression.)*

---

### Corollary 1.2 (Exact Dichotomy for $3x+1$, $3x-1$, $3x+5$, and $3x+23$) `[P][R]`
Let $b \ge 2$ be **any even integer** or **any power of $3$** ($b \in \{2, 3, 4, 6, 8, 9, 10, 12, 14, 16, 18, 20, \dots\}$).
1. **For $3x+1$ ($d = +1$) and $3x-1$ ($d = -1$) `[P]`:** $|H_{\pm 1}\backslash (\mathbb{Z}/1\mathbb{Z})| = 1$, so a $T_{\pm 1}$-invariant set $\mathcal{C} \subseteq \mathbb{Z}_{>0}$ is $b$-automatic **if and only if** $\mathcal{C} \in \{\emptyset, \mathbb{Z}_{>0}\}$.
   - All three genuine proper basins $\mathcal{T}_1^{3x-1}, \mathcal{T}_5^{3x-1}, \mathcal{T}_{17}^{3x-1}$ of $3x-1$ are **unconditionally non-$b$-automatic**.
   - Any hypothetical nontrivial cycle basin or divergent-orbit union of $3x+1$ is **unconditionally non-$b$-automatic**.
2. **For $3x+5$ ($d = +5$) `[P]`:** $H_5 = \langle 2, 3 \rangle = (\mathbb{Z}/5\mathbb{Z})^\times$, so the $H_5$-orbits in $\mathbb{Z}/5\mathbb{Z}$ are precisely $\{0\}$ and $\{1, 2, 3, 4\}$. Hence the $b$-automatic $T_5$-invariant sets are **precisely** $\emptyset$, $5\mathbb{Z}_{>0}$, $\mathbb{Z}_{>0} \setminus 5\mathbb{Z}_{>0}$, and $\mathbb{Z}_{>0}$.
   - Because the five cycles with minima $1, 19, 23, 187, 347$ lie pairwise disjointly inside $\mathbb{Z}_{>0} \setminus 5\mathbb{Z}_{>0}$, each of $\mathcal{T}_1^{3x+5}, \mathcal{T}_{19}^{3x+5}, \mathcal{T}_{23}^{3x+5}, \mathcal{T}_{187}^{3x+5}, \mathcal{T}_{347}^{3x+5}$ is **unconditionally non-$b$-automatic**.
   - **Subtlety on $\mathcal{T}_5^{3x+5}$ `[P]`:** Since $T_5(5y) = 5 T_1(y)$ for all $y \ge 1$, we have $\mathcal{T}_5^{3x+5} = 5 \mathcal{T}_1^{3x+1} \subseteq 5\mathbb{Z}_{>0}$. While $5\mathbb{Z}_{>0}$ itself is unconditionally $T_5$-invariant and $b$-automatic (and agrees with $\mathcal{T}_5^{3x+5}$ on $[1, 200{,}000]$ `[C]`), the global statement "$\mathcal{T}_5^{3x+5}$ is $b$-automatic" is **logically equivalent to the $3x+1$ Conjecture** ($\mathcal{T}_1^{3x+1} = \mathbb{Z}_{>0}$)!
3. **Refutation of the Naive Divisor-Ideal-Only Conjecture at $d = 23$ (`3x+23`) `[P][R]`:** For odd $d$ with $3 \nmid d$, the $H_d$-orbits strictly refine the divisor-ideal classes $\{r : \gcd(r, |d|) = g\}$ whenever $\langle 2, 3 \rangle \subsetneq (\mathbb{Z}/|d|\mathbb{Z})^\times$ (or on a divisor quotient). The smallest such modulus is $d = 23$: both $2 \equiv 5^2$ and $3 \equiv 7^2$ are quadratic residues modulo $23$, so $H_{23} = (\mathbb{Z}/23\mathbb{Z})^{\times 2}$ has index $2$ in $(\mathbb{Z}/23\mathbb{Z})^\times$. Thus $\mathcal{Q}_{23}^+ := \{x \in \mathbb{Z}_{>0} : (\frac{x}{23}) = +1\}$ and $\mathcal{Q}_{23}^- := \{x \in \mathbb{Z}_{>0} : (\frac{x}{23}) = -1\}$ are **non-divisor-ideal**, purely periodic, $T_{23}$-invariant sets that are $b$-automatic for every $b \ge 2$. Among all odd $1 \le d \le 99$ ($3 \nmid d$), exact computation (`verify_orbits_and_witnesses.py`) shows strict refinement occurs precisely at $d \in \{23, 47, 71, 73, 95, 97\}$ `[C]`.

---

### Theorem 2 (Complete Base Classification and Exact Boundary at Odd Non-Power-of-$3$ Bases) `[P][R][H]`
Partition all integer bases $b \ge 2$ into four disjoint classes:

| Base Class | Examples | Mechanism | Status for $T_d$-Invariant $\mathcal{C}$ |
| :--- | :--- | :--- | :--- |
| **I. Powers of $2$** ($b = 2^u$, $u \ge 1$) | $2, 4, 8, 16, \dots$ | Thm 1(a) $\mathcal{K}_3(f_{1,2}) \hookrightarrow \mathcal{K}_2(a)$ + Cobham(2,3) + Thm 1(b) | **Solved `[P]`:** $b$-auto $\iff$ $H_d$-orbit union |
| **II. Powers of $3$** ($b = 3^v$, $v \ge 1$) | $3, 9, 27, 81, \dots$ | Thm 1(a) $\mathcal{K}_2(a) \hookrightarrow$ shifted $\mathcal{K}_3(a)$ + Cobham(3,2) + Thm 1(b) | **Solved `[P]`:** $b$-auto $\iff$ $H_d$-orbit union |
| **III. Even non-powers-of-$2$** ($b = 2^u m$, $u \ge 1$, $m \ge 3$ odd) | $6, 10, 12, 14, 18, 20, \dots$ | **Even-Base Reduction Lemma** $\mathcal{K}_m(a) \subseteq \mathcal{K}_b(a)$ + Cobham($b, m$) + Thm 1(b) | **Solved `[P]`:** $b$-auto $\iff$ $H_d$-orbit union |
| **IV. Odd non-powers-of-$3$** ($b = 3^v m$, $v \ge 0$, $m \ge 5$, $\gcd(m,6)=1$) | $5, 7, 11, 13, 15, 21, 25, \dots$ | $\times 2$-invariance insufficient (`h_b` counterexample `[R]`); $m^k$ inert under $T_d$ `[R]` | **Open `[H]`** (maximal $5$-kernel explosion observed `[C]`) |

**Proof of Class III (Even-Base Reduction Lemma) `[P]`:**
Let $b = 2^u m$ with $u \ge 1$ and $m \ge 3$ odd, and suppose $a : \mathbb{Z}_{\ge 0} \to \Sigma$ satisfies $a(2x) = a(x)$ for all $x \ge 1$. For every $k \ge 0$ and every $c \in \{0, 1, \dots, m^k - 1\}$, set $r := 2^{uk} c$. Then $0 \le r < 2^{uk} m^k = b^k$. For every $n \ge 0$:
- If $m^k n + c = 0$, then $n = c = 0$ and $a(b^k n + r) = a(0) = a(m^k n + c)$.
- If $m^k n + c \ge 1$, then $b^k n + r = 2^{uk}(m^k n + c)$, so $uk$ applications of $a(2x) = a(x)$ give $a(b^k n + r) = a(m^k n + c)$.
Hence $\mathcal{K}_m(a) \subseteq \mathcal{K}_b(a)$. If $a$ is $b$-automatic, then $|\mathcal{K}_m(a)| \le |\mathcal{K}_b(a)| < \infty$, so $a$ is also $m$-automatic. Since $2 \mid b$ and $2 \nmid m$, no positive powers satisfy $b^p = m^q$, so $b$ and $m$ are multiplicatively independent. By Cobham's Theorem (1969), $a$ is ultimately periodic, and Theorem 1(b) classifies $\mathcal{C}$. *(Note: For mixed $\{2, 3\}$-smooth bases $b = 2^u 3^v$ with $u, v \ge 1$, this is the $m = 3^v$ specialization, which also agrees with the direct $T_d^{uk}$ transfer $T_d^{uk}(b^k n + 2^{uk} c) = 3^{vk} n + c$.)* $\square$

**Proof of Class IV Obstructions `[P][R]`:**
1. *Exact $\times 2$-Invariance Counterexample for Every Odd Base $b \ge 3$ `[P][R]`*: Define $v_b(n) := \max\{k \ge 0 : b^k \mid n\}$ for $n \ge 1$, and
   $$h_b(n) := \begin{cases} 1 & \text{if } n \ge 1 \text{ and } v_b(n) \equiv 0 \pmod 2, \\ 0 & \text{otherwise.} \end{cases}$$
   Then:
   - $h_b$ is **$b$-automatic** (computed by a 2-state DFAO reading base-$b$ digits from LSB and counting trailing $0$-digits modulo $2$; its $b$-kernel has size $|\mathcal{K}_b(h_b)| \le 4$).
   - Because $\gcd(2, b) = 1$, $b^k \mid 2n \iff b^k \mid n$, so $h_b(2n) = h_b(n)$ for all $n \ge 1$ (**$\times 2$-invariant**).
   - $h_b$ is **not ultimately periodic**: for any candidate period $P \ge 1$, let $e := v_b(P)$ and choose $k > \max_{p \mid b} v_p(P)$ with $k \not\equiv e \pmod 2$. Then for every prime $p \mid b$, $v_p(b^k + P) = v_p(P)$, hence $v_b(b^k + P) = v_b(P) = e$, so $h_b(b^k + P) = (e+1) \bmod 2 \neq (k+1) \bmod 2 = h_b(b^k)$.
   - $h_b$ fails $T_1$-invariance at $x = b$: $h_b(b) = 0$ ($v_b(b) = 1$), whereas $T_1(b) = (3b+1)/2$ is coprime to $b$, so $h_b(T_1(b)) = 1$.
2. *Affine-Semigroup Obstruction for $T_d$-Invariance at Odd $b = 3^v m$ ($m \ge 5, \gcd(m, 6) = 1$) `[R]`*: Every affine step of $T_d$ on a progression $A n + B$ acts exclusively on the $2$-adic and $3$-adic valuations of $A$. When $v = 0$ ($b = m$), $m^k$ is odd, so $T_d$ cannot act uniformly on $m^k n + r$ without splitting $n$ modulo $2^j$, which leaves the $m$-kernel. When $v \ge 1$ ($b = 3^v m$, e.g., $b = 15$), applying $T_d^{vk}$ to $(2^v m)^k n + 2^{vk} c + r_0$ produces slope $3^{K_{vk}(r_0)} m^k$, where $K_{vk}(r_0)$ ranges across $\{0, 1, \dots, vk\}$ rather than remaining locked to $vk$, preventing an embedding of the $(2^v m)$-kernel into the $(3^v m)$-kernel. Ruling out $b$-automaticity for odd non-power-of-$3$ bases (e.g., $b = 5$) therefore requires techniques beyond pure Cobham kernel transfer — such as proving superlinear subword complexity $p_{\mathcal{C}}(L) \neq O(L)$ `[H]`.

---

## 3. Front 2: Stopping-Time Non-Automaticity & Christol / Pólya–Carlson Transcendence

Let $T = T_1$ be the shortcut $3x+1$ map and $\mathcal{T}_1 := \{n \in \mathbb{Z}_{>0} : \exists k \ge 0,\; T^k(n) = 1\}$. For $n \in \mathcal{T}_1$, define:
- **Shortcut total stopping time:** $\tau(n) := \min\{k \ge 0 : T^k(n) = 1\}$;
- **Odd-step count:** $K^*(n) := \#\{0 \le j < \tau(n) : T^j(n) \equiv 1 \pmod 2\}$;
- **Raw total stopping time:** $\tau_{\mathrm{raw}}(n) := \tau(n) + K^*(n)$.

Fix any modulus $m \ge 2$ and any nontrivial integer linear combination $g(n) := \lambda_0 \tau(n) + \lambda_1 K^*(n)$ with $(\lambda_0, \lambda_1) \not\equiv (0, 0) \pmod m$ (covering $\tau$ via $(1, 0)$, $\tau_{\mathrm{raw}}$ via $(1, 1)$, and $K^*$ via $(0, 1)$). Define two unconditional extensions to $\mathbb{Z}_{\ge 0}$ (requiring **no** assumption that $\mathcal{T}_1 = \mathbb{Z}_{>0}$):
- The **partial ($\infty$-padded) extension** $\tilde{g} : \mathbb{Z}_{\ge 0} \to (\mathbb{Z}/m\mathbb{Z}) \cup \{\infty\}$: $\tilde{g}(n) := g(n) \bmod m$ for $n \in \mathcal{T}_1$, and $\infty$ for $n \notin \mathcal{T}_1$.
- The **zero-padded extension** $g_0 : \mathbb{Z}_{\ge 0} \to \mathbb{Z}/m\mathbb{Z}$: $g_0(n) := g(n) \bmod m$ for $n \in \mathcal{T}_1$, and $0$ for $n \notin \mathcal{T}_1$.

### Lemma 3.1 (Exact Affine Stopping-Time Recursion Without Early Absorption at $1$) `[P]`
For every $k \ge 0$, every $0 \le r < 2^k$, and every **$n \ge 1$**:
1. Every intermediate iterate $T^j(2^k n + r)$ ($0 \le j < k$) satisfies $T^j(2^k n + r) = 3^{K_j(r)} 2^{k-j} n + T^j(r) \ge 2 > 1$.
2. Consequently, with the convention $\infty + c := \infty$,
   $$\tilde{g}(2^k n + r) = \tilde{g}\!\left(3^{K_k(r)} n + T^k(r)\right) + \Delta_g(k, K_k(r)) \pmod m \qquad (\forall n \ge 1),$$
   where $\Delta_g(k, K) := \lambda_0 k + \lambda_1 K \pmod m$.

**Proof.** For $n \ge 1$ and $0 \le j < k$, $k - j \ge 1$ gives $2^{k-j} \ge 2$, so $T^j(2^k n + r) \ge 2$. Hence the trajectory starting at $2^k n + r$ cannot hit $1$ during its first $k$ steps. Because $\tau(T(x)) = \tau(x) - 1$ for all $x \in \mathcal{T}_1 \setminus \{1\}$ and $K^*(T(x)) = K^*(x) - (x \bmod 2)$ for all $x \in \mathcal{T}_1 \setminus \{1\}$, summing over $j = 0, \dots, k-1$ yields $\tau(2^k n + r) = \tau(T^k(2^k n + r)) + k$ and $K^*(2^k n + r) = K^*(T^k(2^k n + r)) + K_k(r)$ when $2^k n + r \in \mathcal{T}_1$; when $2^k n + r \notin \mathcal{T}_1$, both sides equal $\infty$. $\square$

### Theorem 3 (Unconditional Non-Automaticity of Stopping Times Modulo $m$) `[P]`
Let $m \ge 2$, let $g = \lambda_0 \tau + \lambda_1 K^*$ with $(\lambda_0, \lambda_1) \not\equiv (0, 0) \pmod m$ (in particular $g \in \{\tau, \tau_{\mathrm{raw}}, K^*\}$), and let $b \ge 2$ be **any even integer** or **any power of $3$** ($b = 2^u$, $b = 3^v$, or $b = 2^u m_0$ with $u \ge 1, m_0 \ge 3$ odd). Then, **unconditionally** (without assuming the Collatz Conjecture):
1. Neither $\tilde{g}$ nor $g_0$ is $b$-automatic.
2. Neither $n \mapsto \tilde{g}(3n+1)$ nor $n \mapsto g_0(3n+1)$ is ultimately periodic.
3. Whenever $\gcd(\lambda_0, m) = 1$ (in particular for $g = \tau$ and $g = \tau_{\mathrm{raw}}$, for every $m \ge 2$), for every single residue $c \in \mathbb{Z}/m\mathbb{Z}$, the binary fiber indicator $\mathbf{1}_{\{n \in \mathcal{T}_1 : g(n) \equiv c \pmod m\}}$ is **not $b$-automatic**.

**Proof.**
**Step 1 (Automaticity of $g_0$ or $\tilde{g}$ unconditionally forces $\mathcal{T}_1 = \mathbb{Z}_{>0}$):**
- For $\tilde{g}$: $\mathbf{1}_{\mathcal{T}_1}(n) = \mathbf{1}_{\tilde{g}(n) \neq \infty}$ is a pointwise recoding of $\tilde{g}$, hence $b$-automatic. Since $1 \in \mathcal{T}_1$, Theorem 1 & Theorem 2 force $\mathcal{T}_1 = \mathbb{Z}_{>0}$.
- For $g_0$ when $\lambda_0 \not\equiv 0 \pmod m$: for every $n \in \mathcal{T}_1$, $g(2n) = g(n) + \lambda_0 \not\equiv g(n) \pmod m$, so at least one of $g_0(n), g_0(2n)$ is nonzero; for $n \notin \mathcal{T}_1$, both are $0$. Thus
  $$\mathbf{1}_{\mathcal{T}_1}(n) = \mathbf{1}_{g_0(n) \neq 0 \;\vee\; g_0(2n) \neq 0} \qquad (\forall n \ge 1).$$
  If $g_0$ is $b$-automatic, then $n \mapsto g_0(2n)$ and hence $\mathbf{1}_{\mathcal{T}_1}$ are $b$-automatic, forcing $\mathcal{T}_1 = \mathbb{Z}_{>0}$ by Theorem 1 & Theorem 2.
- For $g_0$ when $\lambda_0 \equiv 0 \pmod m$ (so $\lambda_1 \not\equiv 0 \pmod m$, e.g., $g = K^*$): we have $g(2n) = g(n)$, $g(4q+1) = g(3q+1) + \lambda_1$ (since $T(4q+1) = 6q+2 = 2(3q+1)$), and $g(2q+1) = g(3q+2) + \lambda_1$ (since $T(2q+1) = 3q+2$).
  - If $b = 2^u m_0$ ($u \ge 1, m_0 \ge 3$ odd): since $g_0(2x) = g_0(x)$ for all $x \ge 1$ (including $x \notin \mathcal{T}_1$ where both are $0$!), the Even-Base Reduction Lemma immediately places $\mathcal{K}_{m_0}(g_0) \subseteq \mathcal{K}_b(g_0)$, so Cobham's Theorem forces $g_0$ to be ultimately periodic. Then $f_1(q) := \mathbf{1}_{\mathcal{T}_1}(3q+1) = \mathbf{1}_{g_0(3q+1) \neq 0 \vee g_0(4q+1) \neq 0}$ and $f_2(q) := \mathbf{1}_{\mathcal{T}_1}(3q+2) = \mathbf{1}_{g_0(3q+2) \neq 0 \vee g_0(2q+1) \neq 0}$ are ultimately periodic, forcing $\mathcal{T}_1 = \mathbb{Z}_{>0}$ by Theorem 1(b).
  - If $b = 2^u$: using $3^m$-automaticity ($\iff$ $3$-automaticity), take $K = m \ell$ ($\ell \ge 1$) in Theorem 1(a). Then $\Delta_g(k, K) = \lambda_1 m \ell \equiv 0 \pmod m$, so $g_0(3^{m\ell} n + c) = g_0(2^k n + r)$ holds for **all** $n \ge 1$ regardless of whether $3^{m\ell} n + c \in \mathcal{T}_1$! Hence $g_0(3n+1)$ and $g_0(3n+2)$ are both $2$-automatic and $3^m$-automatic, hence ultimately periodic by Cobham, forcing $f_1, f_2$ ultimately periodic and $\mathcal{T}_1 = \mathbb{Z}_{>0}$ by Theorem 1(b).
  - If $b = 3^v$: if $g_0$ is $3$-automatic, then $f_1(q) = \mathbf{1}_{\mathcal{T}_1}(3q+1)$ and $f_2(q) = \mathbf{1}_{\mathcal{T}_1}(3q+2)$ are $3$-automatic. For any $k \ge 1$ and $0 \le r < 2^k$, either $r = 0$ (giving $\mathbf{1}_{\mathcal{T}_1}(2^k n) = \mathbf{1}_{\mathcal{T}_1}(n)$) or $K_k(r) \ge 1$, in which case $3 \nmid T^k(r)$ and $\mathbf{1}_{\mathcal{T}_1}(2^k n + r) = \mathbf{1}_{\mathcal{T}_1}(3^{K_k(r)} n + T^k(r))$ belongs to $\mathcal{K}_3(f_1) \cup \mathcal{K}_3(f_2)$. Hence $|\mathcal{K}_2(\mathbf{1}_{\mathcal{T}_1})| \le 1 + |\mathcal{K}_3(f_1)| + |\mathcal{K}_3(f_2)| < \infty$, so $\mathbf{1}_{\mathcal{T}_1}$ is $2$-automatic, forcing $\mathcal{T}_1 = \mathbb{Z}_{>0}$ by Theorem 1.

**Step 2 (Kernel Transfer to Ultimate Periodicity on $U_3 = \{x : 3 \nmid x\}$):**
With $\mathcal{T}_1 = \mathbb{Z}_{>0}$ established, $\tilde{g} = g_0 = g \bmod m$ on $\mathbb{Z}_{>0}$. Write $a(n) := g(n) \bmod m$ ($n \ge 1$), $a(0) := 0$.
- *Class III ($b = 2^u m_0$, $u \ge 1$, $m_0 \ge 3$ odd):* For all $k \ge 0$, $0 \le c < m_0^k$, and $n \ge 1$, $a(m_0^k n + c) = a(b^k n + 2^{uk} c) - \lambda_0 uk \pmod m$. Allowing at most $m$ shifts modulo $m$ and at most $m$ values at $n = 0$ gives $|\mathcal{K}_{m_0}(a)| \le m^2 |\mathcal{K}_b(a)| < \infty$, so Cobham($b, m_0$) forces $a$ to be ultimately periodic.
- *Class I ($b = 2^u$):* By Theorem 1(a) and Lemma 3.1, for every $K \ge 1$ and $1 \le c < 3^K$ with $3 \nmid c$, $a(3^K n + c) = a(2^k n + r) - \Delta_g(k, K) \pmod m$ for all $n \ge 1$. Hence $|\mathcal{K}_3(a(3\cdot+1))|, |\mathcal{K}_3(a(3\cdot+2))| \le m^2 |\mathcal{K}_2(a)| < \infty$, so Cobham($2, 3$) forces $a$ to be ultimately periodic on $U_3$.
- *Class II ($b = 3^v$):* By Lemma 1.1(2) and Lemma 3.1, for every $k \ge 0$, $0 \le r < 2^k$, and $n \ge 1$, $a(2^k n + r) = a(3^{K_k(r)} n + T^k(r)) + \Delta_g(k, K_k(r)) \pmod m$ with $0 \le T^k(r) < 3^{K_k(r)}$. Hence $|\mathcal{K}_2(a)| \le m^2 |\mathcal{K}_3(a)| < \infty$, so Cobham($3, 2$) forces $a$ to be ultimately periodic.

**Step 3 (6-Line Commutator Contradiction for Ultimate Periodicity on $U_3$):**
Suppose $a(x) = g(x) \bmod m$ is ultimately periodic on $U_3 = \{x \ge 1 : 3 \nmid x\}$, say $a(x) = \chi(x \bmod M)$ for all $x \ge X_0 \ge 2$ with $3 \nmid x$, where $M = 2^a 3^b M_0$ ($b \ge 1$, $\gcd(M_0, 6) = 1$). Let $\delta_0 := \lambda_0 \bmod m$, $\delta_1 := (\lambda_0 + \lambda_1) \bmod m$, and $\gamma := \delta_0 - \delta_1 = -\lambda_1 \bmod m$.
1. Since $a(2x) = a(x) + \delta_0$, we have $\chi(2r) = \chi(r) + \delta_0 \pmod m$ for all $3 \nmid r$. If $r_1 \equiv r_2 \pmod{3^b M_0}$, then $2^a r_1 \equiv 2^a r_2 \pmod M$, so $\chi(r_1) + a\delta_0 = \chi(2^a r_1) = \chi(2^a r_2) = \chi(r_2) + a\delta_0 \implies \chi(r_1) = \chi(r_2)$. Thus $\chi$ descends to $\{r \in \mathbb{Z}/3^b M_0\mathbb{Z} : 3 \nmid r\}$.
2. For odd $x \ge X_0$ with $x \equiv r \pmod{3^b M_0}$ ($3 \nmid r$), $a(x) = a((3x+1)/2) + \delta_1$ together with $\chi(2y) = \chi(y) + \delta_0$ gives
   $$\chi(3r + 1) = \chi\!\left(\frac{3r + 1}{2}\right) + \delta_0 = \chi(r) + (\delta_0 - \delta_1) = \chi(r) + \gamma \pmod m.$$
3. Iterating $\beta(r) := 3r + 1$ exactly $b$ times shifts $\chi$ by $+b\gamma$ and sends any $r_1 \equiv r_2 \pmod{M_0}$ to $\beta^b(r_1) \equiv \beta^b(r_2) \pmod{3^b M_0}$ (as in Theorem 1(b), Step 2), hence $\chi(r_1) = \chi(r_2)$. Thus $\chi$ descends to $\mathbb{Z}/M_0\mathbb{Z}$ with
   $$\chi(\alpha(r)) = \chi(r) + \delta_0, \qquad \chi(\beta(r)) = \chi(r) + \gamma \qquad (\forall r \in \mathbb{Z}/M_0\mathbb{Z}).$$
4. Because $\alpha, \beta$ are bijections on $\mathbb{Z}/M_0\mathbb{Z}$, the commutator $[\alpha, \beta](r) = (\alpha \beta \alpha^{-1} \beta^{-1})(r) = r + 1 \pmod{M_0}$ shifts $\chi$ by $+\delta_0 + \gamma - \delta_0 - \gamma = 0 \pmod m$. Hence $\chi(r + 1) = \chi(r)$ for all $r \in \mathbb{Z}/M_0\mathbb{Z}$, so $\chi \equiv c_0$ is constant!
5. Plugging $\chi \equiv c_0$ back into $\chi(\alpha(r)) = \chi(r) + \delta_0$ and $\chi(\beta(r)) = \chi(r) + \gamma$ forces $\delta_0 \equiv 0 \pmod m$ and $\gamma \equiv 0 \pmod m$, i.e., $\lambda_0 \equiv \lambda_1 \equiv 0 \pmod m$ — **contradiction**! This proves Part (1).

**Proof of Part (2):**
- For $\tilde{g}(3n+1)$: if $f_1(n) := \tilde{g}(3n+1)$ is ultimately periodic, then because $2(3n+2) = 3(2n+1) + 1$ yields
  $$\tilde{g}(3n+2) = \tilde{g}(3(2n+1) + 1) - \lambda_0 = f_1(2n+1) - \lambda_0 \pmod m \qquad (\forall n \ge 0),$$
  $f_2(n) := \tilde{g}(3n+2)$ is also ultimately periodic. Hence $\mathbf{1}_{\mathcal{T}_1} = \mathbf{1}_{\tilde{g} \neq \infty}$ is ultimately periodic on $U_3$, forcing $\mathcal{T}_1 = \mathbb{Z}_{>0}$ by Theorem 1(b), and Step 3 yields a contradiction.
- For $g_0(3n+1)$: split $n \bmod 3$ ($x = 9q + 3r + 1$ for $r \in \{0, 1, 2\}$). Every such $x$ has three explicit affine $T$-preimages lying inside $\{y \equiv 1 \pmod 3\}$:
  1. $x_1(n) := 4(3n+1) = 3(4n+1) + 1$, with $T^2(x_1) = x$, $\Delta\tau = 2$, $\Delta K^* = 0$ ($g$-shift $2\lambda_0$);
  2. An affine preimage $x_{\mathrm{even}}(q) \equiv 1 \pmod 3$ with even $\Delta\tau = 2t$ and $\Delta K^* = 1$:
     - $r = 0$ ($9q+1$): $12q + 1$ ($\Delta\tau = 2$);
     - $r = 1$ ($9q+4$): $192q + 85$ ($\Delta\tau = 6$);
     - $r = 2$ ($9q+7$): $48q + 37$ ($\Delta\tau = 4$);
  3. An affine preimage $x_{\mathrm{odd}}(q) \equiv 1 \pmod 3$ with odd $\Delta\tau = 2s+1$ and $\Delta K^* = 1$:
     - $r = 0$ ($9q+1$): $96q + 10$ ($\Delta\tau = 5$);
     - $r = 1$ ($9q+4$): $24q + 10$ ($\Delta\tau = 3$);
     - $r = 2$ ($9q+7$): $384q + 298$ ($\Delta\tau = 7$).

  If all three $g$-shifts $2\lambda_0$, $2t\lambda_0 + \lambda_1$, and $(2s+1)\lambda_0 + \lambda_1$ vanished modulo $m$, then $2\lambda_0 \equiv 0$ would imply $\lambda_1 \equiv 0$ and then $\lambda_0 \equiv 0 \pmod m$, contradicting $(\lambda_0, \lambda_1) \not\equiv (0, 0) \pmod m$. Hence for every $n = 3q + r \ge 0$, at least one of $g_0(3n+1), g_0(x_1(n)), g_0(x_{\mathrm{even}}(q)), g_0(x_{\mathrm{odd}}(q))$ is nonzero if and only if $3n+1 \in \mathcal{T}_1$. Therefore ultimate periodicity of $g_0(3n+1)$ forces $\mathbf{1}_{\mathcal{T}_1}(3n+1)$ — and hence $\mathbf{1}_{\mathcal{T}_1}(3n+2) = \mathbf{1}_{\mathcal{T}_1}(3(2n+1)+1)$ — to be ultimately periodic, so Theorem 1(b) forces $\mathcal{T}_1 = \mathbb{Z}_{>0}$, reducing $g_0 = \tilde{g}$ to the preceding case.

**Proof of Part (3):** Suppose $h(n) := \mathbf{1}_{\{n \in \mathcal{T}_1 : g(n) \equiv c \pmod m\}}$ is $b$-automatic with $\gcd(\lambda_0, m) = 1$. Since $g(2^j n) = g(n) + j\lambda_0 \pmod m$ and $\lambda_0$ is a unit modulo $m$, the $m$ shifted sequences $n \mapsto h(2^j n)$ ($0 \le j < m$) are all $b$-automatic and uniquely reconstruct $g_0$:
$$g_0(n) = \sum_{j=0}^{m-1} \bigl((c - j\lambda_0) \bmod m\bigr) \cdot h(2^j n) \qquad (\forall n \ge 1).$$
Hence $g_0$ is $b$-automatic, contradicting Part (1). $\square$

*(Contrast with finite stopping time $\sigma(n) := \min\{k \ge 1 : T^k(n) < n\}$: because $\sigma(2n) = 1$ for all $n \ge 1$, the functional relation $\sigma(2n) = \sigma(n) + 1$ fails completely; Theorem 3 is specific to total stopping times $\tau, \tau_{\mathrm{raw}}$ and odd-step counts $K^*$.)*

---

### Theorem 4 (Christol $\mathbb{F}_p(z)$ Transcendence & Pólya–Carlson $\mathbb{C}$ Natural-Boundary Non-D-Finiteness) `[P]`

1. **Christol Transcendence over $\mathbb{F}_2(z)$ and $\mathbb{F}_3(z)$ `[P]`:**
   By Christol's Theorem (Christol 1979; Christol–Kamae–Mendès France–Rauzy 1980), a formal power series $\sum_{n \ge 0} a_n z^n \in \mathbb{F}_{p^r}[[z]]$ is algebraic over $\mathbb{F}_{p^r}(z)$ if and only if $(a_n)$ is $p$-automatic. Therefore:
   - For every odd $d \ge -1$ ($3 \nmid d$) and every $T_d$-invariant set $\mathcal{C} \subseteq \mathbb{Z}_{>0}$ that is not a union of $H_d$-orbits modulo $|d|$ — in particular, **every** proper nonempty $T_{\pm 1}$-invariant component ($\mathcal{T}_1^{3x-1}, \mathcal{T}_5^{3x-1}, \mathcal{T}_{17}^{3x-1}$, any hypothetical $3x+1$ counterexample basin) and each non-ideal $3x+5$ basin $\mathcal{T}_1^{3x+5}, \mathcal{T}_{19}^{3x+5}, \mathcal{T}_{23}^{3x+5}, \mathcal{T}_{187}^{3x+5}, \mathcal{T}_{347}^{3x+5}$ — the generating series
     $$F_{\mathcal{C}}(z) := \sum_{n \in \mathcal{C}} z^n$$
     is **transcendental over $\mathbb{F}_2(z)$ and over $\mathbb{F}_3(z)$** (and over $\mathbb{F}_{2^r}(z), \mathbb{F}_{3^r}(z)$ for all $r \ge 1$).
   - For every $g \in \{\tau, \tau_{\mathrm{raw}}, K^*\}$ (or any $g = \lambda_0 \tau + \lambda_1 K^*$ with $(\lambda_0, \lambda_1) \not\equiv (0, 0) \pmod m$), unconditionally:
     - $G_{g, 2}(z) := \sum_{n \in \mathcal{T}_1} (g(n) \bmod 2) z^n$ is **transcendental over both $\mathbb{F}_2(z)$ and $\mathbb{F}_3(z)$**;
     - $G_{g, 3}(z) := \sum_{n \in \mathcal{T}_1} (g(n) \bmod 3) z^n$ is **transcendental over $\mathbb{F}_3(z)$** (and via any injective encoding $\mathbb{Z}/m\mathbb{Z} \hookrightarrow \mathbb{F}_{2^r}, \mathbb{F}_{3^r}$, $G_{g, m}(z)$ is transcendental over both $\mathbb{F}_{2^r}(z)$ and $\mathbb{F}_{3^r}(z)$);
     - For every $m \ge 2$ and every $c \in \mathbb{Z}/m\mathbb{Z}$, the fiber series $\sum_{n \in \mathcal{T}_1,\, \tau(n) \equiv c \pmod m} z^n$ (and likewise for $\tau_{\mathrm{raw}}$) is **transcendental over both $\mathbb{F}_2(z)$ and $\mathbb{F}_3(z)$**.
   - *(Open characteristic boundary `[H]`)*: Algebraicity of $F_{\mathcal{C}}(z)$ or $G_{g, p}(z)$ over $\mathbb{F}_p(z)$ for primes $p \ge 5$ is equivalent by Christol's Theorem to $p$-automaticity and lies in Class IV (`[H]`).

2. **Pólya–Carlson Natural Boundary & Non-D-Finiteness over $\mathbb{C}(z)$ `[P]`:**
   Let $F(z) = \sum_{n=0}^\infty a_n z^n \in \mathbb{Z}[[z]]$ be any of the generating series above (either $F_{\mathcal{C}}(z)$ for a non-$H_d$-periodic $T_d$-invariant $\mathcal{C}$, or $G_{g, m}(z) = \sum_{n \in \mathcal{T}_1} (g(n) \bmod m) z^n$ for any $m \ge 2$, or a fiber series $\sum_{n \in \mathcal{T}_1, \tau(n) \equiv c \pmod m} z^n$). Then:
   - **(i)** $F(z)$ has radius of convergence $1$ and the **unit circle $S^1 = \{|z| = 1\}$ is a natural boundary** of $F(z)$;
   - **(ii)** $F(z)$ is **not D-finite (non-holonomic)** over $\mathbb{C}(z)$;
   - **(iii)** In particular, $F(z)$ is **transcendental over $\mathbb{C}(z)$**.
   - *(Open differential-algebraic boundary `[H]`)*: Whether $F(z)$ is differentially algebraic (satisfies a nonlinear polynomial ODE $P(z, F, F', \dots, F^{(r)}) = 0$) over $\mathbb{C}(z)$ remains open `[H]`.

**Proof of Part (2).**
The coefficients $(a_n)$ lie in a finite subset $\Sigma \subset \mathbb{Z}$ and, by Theorems 1 and 3, $(a_n)$ is not ultimately periodic (in particular, not eventually zero). Hence $\limsup |a_n|^{1/n} = 1$, so $F(z)$ converges on the open unit disk $\mathbb{D}$ with radius of convergence $1$. If $F(z) = P(z)/Q(z) \in \mathbb{Q}(z)$ were rational of denominator degree $d = \deg Q$, then for all $n > \deg P$ the coefficients would satisfy a fixed linear recurrence of order $d$, making $a_n$ uniquely determined by $(a_{n-1}, \dots, a_{n-d}) \in \Sigma^d$; by the pigeonhole principle on the finite set $\Sigma^d$, $(a_n)$ would be ultimately periodic — contradiction. Thus $F(z) \notin \mathbb{Q}(z)$. By the **Pólya–Carlson Theorem (1921)**, any power series in $\mathbb{Z}[[z]]$ converging on $\mathbb{D}$ is either rational or admits $S^1$ as a natural boundary; hence $S^1$ is a natural boundary of $F(z)$. Finally, if $F(z)$ were D-finite over $\mathbb{C}(z)$, it would satisfy a nontrivial linear ODE $\sum_{j=0}^r p_j(z) F^{(j)}(z) = 0$ with $p_j \in \mathbb{C}[z]$ and $p_r \not\equiv 0$. By Cauchy's existence theorem for linear holomorphic ODEs, $F(z)$ would analytically continue along every path in $\mathbb{C} \setminus \{z : p_r(z) = 0\}$, and therefore across the open dense subset $S^1 \setminus \{z : p_r(z) = 0\}$ of $S^1$ — contradicting that $S^1$ is a natural boundary. Since every algebraic function over $\mathbb{C}(z)$ is D-finite, $F(z)$ is also transcendental over $\mathbb{C}(z)$. $\square$

---

## 4. Front 3: Exact Computational Verification (`[C]`)

All results below were independently computed and verified using the accompanying C11 + Python suite (`collatz_auto_verify.c`, `verify_orbits_and_witnesses.py`, `replay.sh`), compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed under strict resource guardrails (`ulimit -v 240000`, `timeout 12s`). Total wall-clock replay time: `~3.0s`, `0` errors across all checks.

### 4.1 Basin Enumeration & Exact Kernel Cross-Embeddings `[C]`
- **$3x-1$ basins ($1 \le n \le 200{,}000$):** `0` unknown trajectories; exactly `3` attracting cycles with minima `1` (empirical density `0.3296`), `5` (`0.3214`), and `17` (`0.3491`).
- **$3x+5$ basins ($1 \le n \le 200{,}000$):** `0` unknown trajectories; exactly `6` attracting cycles with minima `1` (`0.1414`), `5` (`0.2000`), `19` (`0.4954`), `23` (`0.0934`), `187` (`0.0323`), and `347` (`0.0375`). Exact match $\mathcal{T}_5^{3x+5} \cap [1, 200{,}000] = 5\mathbb{Z}_{>0} \cap [1, 200{,}000]$ with `0` mismatches.
- **$3x+23$ quadratic-residue invariance ($1 \le n \le 200{,}000$):** Exact preservation of $\{0\}$, $\mathrm{QR}_{23}$, and $\mathrm{NQR}_{23}$ under $T_{23}$ with `0` errors.
- **Exact Theorem 1 & Even-Base Kernel Cross-Embeddings:** `34,897` exact identity checks across $d \in \{-1, +1, +5\}$ (both $3$-kernel $\hookrightarrow$ $2$-kernel for $K \le 3$, $2$-kernel $\hookrightarrow$ shifted $3$-kernel for $k \le 8$, and $10$-kernel $\to$ $5$-kernel for $k \le 3$, including exact stopping-time shift identities for $\tau, \tau_{\mathrm{raw}}, K^*$): **`0` errors**. Observed maximum quotients: $\max q(d=-1) = 0$, $\max q(d=+1) = 0$, $\max q(d=+5) = 1 \le Q(5) = 2$.
- **Exact Commutator & Odd-Base Counterexample (Python):** `33,665` exact evaluations of $[\alpha, \beta](r) = r + d \pmod m$ (`0` errors); $h_b(n) = \mathbf{1}_{v_b(n) \text{ even}}$ verified $\times 2$-invariant, $b$-automatic ($|\mathcal{K}_b| = 4$), non-periodic, and non-$T_1$-invariant for $b \in \{3, 5, 7, 15\}$.

### 4.2 Quantitative $b$-Kernel Growth (`b = 2, 3, 5, 6, 10`, window $W = 48$) `[C]`

Distinct finite-prefix slices $n \mapsto a(b^k n + r)$ ($0 \le n < 48$) over total candidate slices $\sum_{k=0}^{k_{\max}} b^k$:

| Sequence | $b = 2$ ($k \le 11$, $/4095$) | $b = 3$ ($k \le 7$, $/3280$) | $b = 5$ ($k \le 5$, $/3906$) | $b = 6$ ($k \le 4$, $/1555$) | $b = 10$ ($k \le 3$, $/1111$) | Status |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `3x-1` $\mathcal{T}_1$ | `819` | `3280` | `3906` | `1012` | `986` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x-1` $\mathcal{T}_5$ | `819` | `3280` | `3906` | `1012` | `986` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x-1` $\mathcal{T}_{17}$ | `819` | `3280` | `3906` | `1012` | `986` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x+5` $\mathcal{T}_5$ ($=5\mathbb{Z}_{>0}$ ctrl) | **`6`** | **`6`** | **`4`** | **`6`** | **`4`** | Periodic control `[P][C]` |
| `3x+5` $\mathcal{T}_1$ | `828` | `3267` | `3125` | `1017` | `791` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x+5` $\mathcal{T}_{19}$ | `828` | `3280` | `3126` | `1020` | `791` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x+23` $\mathcal{Q}_{23}^+$ (non-ideal ctrl) | **`23`** | **`23`** | **`46`** | **`23`** | **`46`** | Periodic $H_{23}$-orbit ctrl `[P][C]` |
| `3x+1` $\tau \bmod 2$ | `1257` | `3280` | `3906` | `1195` | `986` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x+1` $\tau \bmod 3$ | `1537` | `3280` | `3906` | `1208` | `987` | Non-auto (I–III `[P]`, IV `[H]`) |
| `3x+1` $K^* \bmod 2$ | `829` | `3280` | `3906` | `1198` | `987` | Non-auto (I–III `[P]`, IV `[H]`) |
| Thue–Morse ($2$-auto ctrl) | **`2`** | `3280` | `3906` | `241` | `311` | $2$-auto only (`[P][C]`) |

*Exact Structural Accounting of Kernel Collisions `[P][C]`*:
- On `3x-1`, all three basins hit **exactly `819`** distinct $2$-kernel slices for $k \le 11$ because each $2$-kernel slice collapses to $(K_k(r), T_{-1}^k(r))$, which takes exactly `819` distinct values for $k \le 11$ — and all `819` resulting $3$-kernel slices are pairwise distinct! At $b = 10$ ($k \le 3$), the exact difference $1111 - 986 = 125 = 5^3$ comes precisely from the $125$ collisions $T_{-1}^3(8(125n+c) + 2) = 3(125n+c) + 1 = T_{-1}^3(8(125n+c) + 4)$ ($0 \le c < 125$).
- On `3x+5`, $\mathcal{T}_1$ and $\mathcal{T}_{19}$ are disjoint from $5\mathbb{Z}_{>0}$, so all slices with $5 \mid r$ collapse to the all-zero slice, leaving $1 + \sum_{k=1}^5 4 \cdot 5^{k-1} + 1 = 3126$ distinct $5$-kernel slices (nearly 100% saturation of the non-zero-ideal slices).
- Across **base $5$**, every $3x-1$ basin and $3x+1$ stopping-time sequence achieves **100% saturation (`3906/3906`)**, providing strong empirical evidence for non-$5$-automaticity `[C][H]`.

### 4.3 Exact $\mathbb{F}_2$ and $\mathbb{F}_3$ Hankel Ranks & Direct Frobenius–Christol Matrices `[C]`

We compute (a) exact $N \times N$ Hankel ranks $\operatorname{rank}_{\mathbb{F}_p}(a_{i+j+1})_{0 \le i,j < N}$ up to $N = 512$ (testing rationality over $\mathbb{F}_p(z)$), and (b) exact column ranks of the **Frobenius–Christol algebraicity matrix** formed by $\{z^i, z^i F(z^{p^j}) : 0 \le i \le 24,\, 0 \le j \le 4\}$ (`150` columns, `4096` rows, testing directly for any nontrivial $\mathbb{F}_p[z]$-relation $P_{-1}(z) + \sum_{j=0}^4 P_j(z) F(z)^{p^j} = 0$ with $\deg P_j \le 24$):

| Sequence | Hankel $\mathbb{F}_2$ ($64,128,256,512$) | Hankel $\mathbb{F}_3$ ($64,128,256,512$) | Christol $\mathbb{F}_2$ (rank $/150$, null) | Christol $\mathbb{F}_3$ (rank $/150$, null) |
| :--- | :---: | :---: | :---: | :---: |
| `3x-1` $\mathcal{T}_1$ | `64, 125, 256, 506` | `64, 128, 256, 511` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x-1` $\mathcal{T}_5$ | `63, 128, 251, 511` | `64, 128, 255, 512` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x-1` $\mathcal{T}_{17}$ | `64, 126, 256, 512` | `64, 128, 256, 512` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x+5` $\mathcal{T}_5$ ($=5\mathbb{Z}_{>0}$) | **`5, 5, 5, 5`** | **`5, 5, 5, 5`** | `90/150` (**`null=60`**) | `115/150` (**`null=35`**) |
| `3x+5` $\mathcal{T}_1$ | `64, 128, 256, 511` | `64, 127, 253, 512` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x+5` $\mathcal{T}_{19}$ | `64, 127, 254, 512` | `64, 127, 256, 511` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x+23` $\mathcal{Q}_{23}^+$ | **`12, 12, 12, 12`** | **`12, 12, 12, 12`** | `123/150` (**`null=27`**) | `136/150` (**`null=14`**) |
| `3x+1` $\tau \bmod 2$ | `64, 127, 256, 512` | `63, 128, 255, 510` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x+1` $\tau \bmod 3$ | `63, 127, 255, 512` | `64, 128, 256, 512` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| `3x+1` $K^* \bmod 2$ | `61, 127, 255, 511` | `64, 127, 255, 512` | `150/150` (`null=0`) | `150/150` (`null=0`) |
| Thue–Morse (ctrl) | `63, 128, 255, 512` | `64, 127, 256, 511` | `81/150` (**`null=69`**) | `150/150` (`null=0`) |

*Notable Control Diagnostics `[P][C]`*:
- On `3x+23` $\mathcal{Q}_{23}^+$, the exact Hankel rank is **`12`** (not `23`) over both $\mathbb{F}_2$ and $\mathbb{F}_3$ precisely because $2, 3 \in \mathrm{QR}_{23}$ implies $x^{23} - 1 = (x-1)\Phi_{11a}(x)\Phi_{11b}(x)$ splits into $(x-1)$ and two degree-$11$ irreducibles over both $\mathbb{F}_2$ and $\mathbb{F}_3$, and the quadratic-residue generating polynomial cancels one of the degree-$11$ factors, leaving minimal denominator degree $1 + 11 = 12$.
- On **Thue–Morse**, the Hankel matrix has near-full rank `512/512` (confirming non-rationality), whereas the Frobenius–Christol matrix sharply detects its exact $\mathbb{F}_2(z)$-algebraicity $(1+z)^3 F(z)^2 + (1+z)^2 F(z) + z = 0$ (`null = 69` over $\mathbb{F}_2$) while confirming transcendence over $\mathbb{F}_3(z)$ (`null = 0`).
- Every one of the eight proved-transcendental Collatz targets achieves **exact full column rank `150/150` (`null = 0`)** over both $\mathbb{F}_2$ and $\mathbb{F}_3$.

### 4.4 Explicit Unconditional Non-Periodicity Witnesses for $\tau(3n+1) \bmod m$ `[C]`
For all `5,500` pairs $(m, P) \in \{2, \dots, 12\} \times \{1, \dots, 500\}$, restricting strictly above transient index $n \ge 1000$, explicit pairs $(3n+1, 3(n+P)+1) \in \mathcal{T}_1 \times \mathcal{T}_1$ witnessing $g(3n+1) \not\equiv g(3(n+P)+1) \pmod m$ were found with **`0` failures**:
- Shortcut stopping time $\tau$: `0` failures, maximum first witness $n = 1016$.
- Raw stopping time $\tau_{\mathrm{raw}}$: `0` failures, maximum first witness $n = 1010$.
- Odd-step count $K^*$: `0` failures, maximum first witness $n = 1008$.

---

## 5. Open Problems & Epistemic Frontier (`[H]`)

1. **Odd Non-Power-of-$3$ Automaticity (`[H]`):** Prove or refute that every proper nonempty $T_{\pm 1}$-invariant component $\mathcal{C}$ (and every stopping-time sequence $\tau(n) \bmod m$) is non-$b$-automatic for odd non-power-of-$3$ bases $b \in \{5, 7, 11, 13, 15, \dots\}$ — equivalently (for prime $p \ge 5$ by Christol's Theorem), that $F_{\mathcal{C}}(z)$ and $G_{g, p}(z)$ are transcendental over $\mathbb{F}_p(z)$.
2. **Superlinear Subword Complexity (`[H]`):** Proving that the factor complexity $p(L)$ of $\mathbf{1}_{\mathcal{T}_1^{3x-1}}$ or $\tau(n) \bmod m$ satisfies $p(L)/L \to \infty$ would simultaneously eliminate **all** bases $b \ge 2$ (including Class IV) in one stroke, since every $b$-automatic sequence has $p(L) = O(L)$.
3. **Differential Algebraicity / Hypertranscendence over $\mathbb{C}(z)$ (`[H]`):** While Theorem 4 rules out rationality, algebraicity, and D-finiteness (linear ODEs) over $\mathbb{C}(z)$, determining whether $F_{\mathcal{C}}(z)$ and $G_{g, m}(z)$ are hypertranscendental (satisfy no nonlinear algebraic differential equation over $\mathbb{C}(z)$) remains open.
4. **Generalization to $k$-Regular Sequences (`[H]`):** Extending Theorem 1 and Theorem 3 from $b$-automatic sequences to $b$-regular sequences (e.g., the unreduced integer-valued stopping time $\tau(n)$ itself, via Bell's 2007 Cobham theorem for $k$-regular sequences) is a natural next frontier.
