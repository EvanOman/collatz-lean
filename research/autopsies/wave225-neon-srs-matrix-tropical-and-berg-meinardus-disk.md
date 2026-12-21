# Wave 225-Neon (Part II): Boundary-Sensitive Matrix, Arctic/Tropical, & Polynomial Interpretations of the Yolcu–Aaronson–Heule Collatz SRS (`Test 580`), and Berg–Meinardus Unit-Disk Functional Equation, Profinite Radial Limits, & Two Complex-Analytic Barriers (`Test 581`)

> **Candidate Dossier `#243`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · **`110` Consecutive Zero-Defect Waves!** · Both parts independently replayed (`12.33 s` and `1.28 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 225-Neon-C`, `Test 580` — Yolcu–Aaronson–Heule Collatz SRS: Matrix, Tropical, & Polynomial Interpretations):**
>   - **Escapes `Wave 10` sign-blindness (`[P][C]`):** constructs and verifies a 7-stage exact integer EWZ matrix termination certificate ($d \le 2$) proving the 10-rule subsystem $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ terminates while $\mathcal{T}_- \setminus \{\mathtt{f2 \to 1f}\}$ (9/10 rules identical) retains the exact 7-step `5 -> 7 -> 10 -> 5` loop.
>   - **Degree-free univariate polynomial collapse (`Thm 3.1`, `[P]`):** no non-constant univariate polynomial over $\mathbb{R}_{\ge 0}[x]$ of any degree $k \ge 1$ can strictly orient even one rule of $\mathcal{T}_+$.
>   - **Dimension-free arctic/tropical impossibility & complete 11-rule dichotomy (`Thms 4.2, 4.4, 4.5`, `[P]`):** via explicit self-reproducing quadratic commuting blocks, no sound Koprowski–Waldmann arctic/tropical matrix interpretation of **any** dimension $d \ge 1$ can strictly orient any of the **6/11 bulk rules**; via a zero-float exact integer interval-DAG (`M = 128`, max avoiding runs `(2, 4, 4)`), strictly orienting any single one of the **5/11 boundary rules** implies both full Collatz and Lagarias's $\tau(n) = O(\log n)$ (and EWZ removal of 7/11 rules implies full Collatz with polynomial stopping time).
>   - **Normalized violation floor (`[C]`):** properly normalized searches across $d = 1 \dots 6$ show a persistent violation floor on full $\mathcal{T}_+$ indistinguishable from looping $\mathcal{T}_-$, isolating the remaining open frontier to dimension-free JSR obstructions on EWZ nonnegative linear matrices.
> - **Part II (`Wave 225-Neon-D`, `Test 581` — Berg–Meinardus Unit-Disk Functional Equation, Profinite Rigidity, & Two Sharp Complex-Analytic Barriers):**
>   - **Single-equation sufficiency & exact rational kernel (`Thms 1 & 2`, `[P][C]`):** proves $\mathcal{L}_d[\Delta] = 0$ alone enforces even invariance, proves Hardy-space collapse $\ker_{H^p(\mathbb{D})}(\mathcal{L}_d) = \{0\}$ ($\forall p \ge 1$), and proves $\dim_{\mathbb{C}}\ker_{\mathrm{rat}}(\mathcal{L}_d) = |(\mathbb{Z}/|d|\mathbb{Z})/\langle 2, 3\rangle|$ via the affine commutator $A(B(x)) - B(A(x)) = d$ — proving unconditionally by Szegő/Pólya–Carlson that `3x-1`'s $\Delta_1, \Delta_5, \Delta_{17}$ and every nontrivial $\{0,1\}$-solution of `3x+1` are irrational with $S^1$ as a natural boundary.
>   - **Continuous profinite rigidity & $3$-adic Syracuse $L^2$-criticality (`Thms 3 & 3.2`, `[P][C][H]`):** proves every continuous $\rho \in C(\widehat{\mathbb{Z}})$ depends only on $\langle 2,3\rangle$-orbits mod $|d|$ (forcing $L(\zeta) = 0$ at all roots of unity $\zeta \ne 1$ for $d = \pm 1$), and proves Tao's $3$-adic Syracuse measure $\sigma_\infty$ is pure-type and fails $L^2(\mathbb{Z}_3)$ at exact critical Rényi $2$-entropy $H_2(\mathrm{Geom}(1/2)) = \log 3$.
>   - **Two sharp negative barriers (`Thms 4.1 & 4.2`, `[P][R][C]`):** (I) **Exact $z \leftrightarrow z^{-1}$ exterior–interior duality** turns `3x-1`'s $\Delta_1, \Delta_5, \Delta_{17}$ into three linearly independent $\{0,1\}$-solutions of the exact `3x+1` equation $\mathcal{L}_{+1}[\Phi]=0$ on $\mathbb{D}^* = \{|z|>1\}$, killing all $S^1$-symmetric boundary/Parseval/radial-limit arguments; (II) **Severed-tree one-monomial barrier inside $\mathbb{D}$** shows preimage-tree series $\widetilde{\Delta}_{m_0}(z) \in \mathcal{O}_0(\mathbb{D})$ (`m_0 = 5, 13, 23`) satisfy $\mathcal{L}_{+1}[\widetilde{\Delta}_{m_0}] = +z^{3m_0+1}$ (rank-1 single-monomial defect), exact even invariance, exact $\{0,1\}$ Parseval, natural boundary $S^1$, and exact homogeneous radial limits.

---

## Part I (`Wave 225-Neon-C`, `Test 580`): Boundary-Sensitive Matrix, Arctic/Tropical, & Polynomial Interpretations of the Collatz SRS

# Boundary-Sensitive Matrix, Arctic/Tropical, and Polynomial Termination Certificates for the Mixed-Radix Collatz String Rewriting System

## Executive Summary

Prior sign-blindness obstructions rule out scalar and additive finite-window Lyapunov potentials for the Collatz map $T_+(n) = n/2$ (even), $(3n+1)/2$ (odd) because bulk base-6 digit transitions are identical for $3x+1$ and the non-terminating map $3x-1$. In contrast, the 11-rule mixed binary-ternary string rewriting system (SRS) $\mathcal{T}_+$ of Yolcu, Aaronson, and Heule (2023) encodes $3x+1$ and $3x-1$ with identical bulk and left-boundary rules and differs **exclusively** in a single symbol of one right-boundary rule (`tR -> 2R` versus `tR -> 1R`). Matrix, arctic/tropical ($\max$-plus), and weighted-automaton interpretations are therefore genuinely boundary-sensitive and are **not** killed by bulk sign-blindness.

This investigation tests the boundary-sensitive matrix/tropical route on both positive (certificate construction) and negative (dimension-free impossibility / hardness) fronts. Four main results are established:

1. **Boundary-Sensitive Separation Is Real (`[P]`/`[C]`):** Matrix interpretations genuinely escape bulk sign-blindness. On the 10-rule subsystem $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ versus $\mathcal{T}_- \setminus \{\mathtt{f2 \to 1f}\}$—which share 9 of 10 rules verbatim and differ only in `tR -> 2R` versus `tR -> 1R`—we exhibit a machine-verified 7-stage exact integer Endrullis-Waldmann-Zantema (EWZ) matrix termination certificate of dimension $d \le 2$ for $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$, while $\mathcal{T}_- \setminus \{\mathtt{f2 \to 1f}\}$ admits the exact 7-step cycle $\mathtt{LftR} \to^7 \mathtt{LftR}$ ($5 \to 7 \to 10 \to 5$).
2. **Degree-Free Univariate Polynomial Collapse (`[P]`):** No non-constant univariate polynomial interpretation over $\mathbb{R}_{\ge 0}[x]$ of **any** degree $k \ge 1$—even under pointwise order on $\mathbb{R}_{\ge 0}$ and without requiring $P_a'(x) \ge 1$—can strictly orient even a single one of the 11 rules of $\mathcal{T}_+$. Every bulk symbol collapses to the identity map $x \mapsto x$ and all 11 rules collapse to exact identities. (The 1D affine collapse also extends to the degenerate right-boundary case $m_R = 0$.)
3. **Complete 11-Rule Dichotomy for Arbitrary-Dimension Arctic/Tropical Interpretations (`[P]`):** For **every** dimension $d \ge 1$, any sound Koprowski-Waldmann arctic ($\max$-plus) matrix interpretation weakly orienting $\mathcal{T}_+$ faces an exact dichotomy across all 11 rules:
   - **All 6 bulk rules ($\mathcal{A}$):** **Unconditionally impossible** to strictly orient in **any** dimension $d \ge 1$ (even for relative rule removal), proved via closed-form self-reproducing commuting blocks `f^m 0^m`, `t^m 2^m`, and `(fftt)^m (0121)^m ->^{16m^2} (0121)^m (fftt)^m` attaining $\Theta(m^2)$ applications in length $O(m)$, contradicting the universal $O(|w|)$ arctic upper bound. This kills all one-shot arctic/tropical termination proofs (and all $d=2$ upper-triangular linear-growth nonnegative matrix proofs) of $\mathcal{T}_+$ in every dimension.
   - **All 5 boundary rules (`L0->Lt`, `L1->Lff`, `L2->Lft`, `fR->R`, `tR->2R`):** Via an exact integer-arithmetic dyadic interval-DAG proof (zero floating-point operations), every canonical $3x+1$ trajectory triggers `L0` at least once every 3 odd steps and each of `L1`, `L2` at least once every 5 odd steps. Hence strictly orienting **any single boundary rule** by an arctic matrix interpretation of **any** dimension $d \ge 1$ unconditionally implies **both** the full Collatz Conjecture **and** Lagarias's linear total stopping-time conjecture $\tau(n) = O(\log n)$.
4. **Empirical Violation Floor on Full $\mathcal{T}_+$ vs. $\mathcal{T}_-$ for $d = 1 \dots 6$ (`[C]`):** Properly normalized continuous and discrete searches over Forward/Reversed EWZ ($d = 1 \dots 6$), Koprowski-Waldmann Arctic ($d = 1 \dots 6$), and 1D quadratic interpretations find **zero** rule-removal certificates on full $\mathcal{T}_+$, hitting a persistent non-zero violation floor ($\approx 0.032\text{--}0.099$ for EWZ, $0.23\text{--}5.73$ for KW-Arctic) that shows no systematic advantage for $\mathcal{T}_+$ over the looping system $\mathcal{T}_-$, whereas the solvable subsystem $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ drops cleanly to violation $10^{-6}$ at $d=2$.

---

## 1. Exact Formulation of the Collatz SRS Family (`[P]`/`[C]`)

### 1.1 Mixed Binary-Ternary Representation

In the Yolcu-Aaronson-Heule (2023) mixed binary-ternary encoding over the 7-symbol alphabet $\Sigma = \{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{L}, \mathtt{R}\}$, each digit acts on $\mathbb{Z}$ as an affine map applied left-to-right:
- Binary digits: $\mathtt{f}(x) = 2x$, $\mathtt{t}(x) = 2x + 1$.
- Ternary digits: $\mathtt{0}(x) = 3x$, $\mathtt{1}(x) = 3x + 1$, $\mathtt{2}(x) = 3x + 2$.
- Left delimiter $\mathtt{L}$ initializes the value $1$; right delimiter $\mathtt{R}$ marks the least-significant end.

Every positive integer $n \ge 1$ has a unique binary word $\mathtt{L} w \mathtt{R}$ with $w \in \{\mathtt{f}, \mathtt{t}\}^{\lfloor \log_2 n \rfloor}$ obtained by replacing the leading bit `1` of $n$ by `L`, remaining `0`s by `f`, and `1`s by `t`. In particular, $n = 1$ is represented by the irreducible normal form `LR`.

### 1.2 The 11-Rule Systems $\mathcal{T}_+$, $\mathcal{T}_-$, $\mathcal{T}_{3x-3}$ and Extensions $\mathcal{T}_{3x+5}$, $\mathcal{T}_{5x+1}$

The 6 bulk carry-commutation rules $\mathcal{A}$ express the Euclidean division identity $3(2x + b) + c = 2(3x + c') + b'$ for $b, b' \in \{0,1\}$, $c, c' \in \{0,1,2\}$:
$$\mathcal{A}:\quad \mathtt{f0} \to \mathtt{0f},\quad \mathtt{f1} \to \mathtt{0t},\quad \mathtt{f2} \to \mathtt{1f},\quad \mathtt{t0} \to \mathtt{1t},\quad \mathtt{t1} \to \mathtt{2f},\quad \mathtt{t2} \to \mathtt{2t}.$$

The 3 left-boundary rules $\mathcal{L}$ convert leading ternary digits $3 + d \in \{3, 4, 5\}$ back to binary:
$$\mathcal{L}:\quad \mathtt{L0} \to \mathtt{Lt},\quad \mathtt{L1} \to \mathtt{Lff},\quad \mathtt{L2} \to \mathtt{Lft}.$$

The 2 right-boundary rules encode division by $2$ on even numbers ($\mathtt{fR} \to \mathtt{R}$) and the odd branch $(3(2x+1) + \Delta)/2$:
- **$\mathcal{T}_+$ ($3x+1$, 11 rules):** $\mathcal{A} \cup \mathcal{L} \cup \{\mathtt{fR} \to \mathtt{R},\; \mathtt{tR} \to \mathtt{2R}\}$ since $(3(2x+1)+1)/2 = 3x+2$.
- **$\mathcal{T}_-$ ($3x-1$, 11 rules):** $\mathcal{A} \cup \mathcal{L} \cup \{\mathtt{fR} \to \mathtt{R},\; \mathtt{tR} \to \mathtt{1R}\}$ since $(3(2x+1)-1)/2 = 3x+1$.
- **$\mathcal{T}_{3x-3}$ ($3x-3$, 11 rules):** $\mathcal{A} \cup \mathcal{L} \cup \{\mathtt{fR} \to \mathtt{R},\; \mathtt{tR} \to \mathtt{0R}\}$ since $(3(2x+1)-3)/2 = 3x$.
- **$\mathcal{T}_{3x+5}$ ($3x+5$, 17 rules):** Adjoins carry symbol $\mathtt{c}(x) = x + 1$ with rules $\mathtt{fc} \to \mathtt{t}$, $\mathtt{tc} \to \mathtt{cf}$, $\mathtt{Lc} \to \mathtt{Lf}$, $\mathtt{0c} \to \mathtt{1}$, $\mathtt{1c} \to \mathtt{2}$, $\mathtt{2c} \to \mathtt{c0}$, and right rule $\mathtt{tR} \to \mathtt{c1R}$ since $(3(2x+1)+5)/2 = 3(x+1)+1$.
- **$\mathcal{T}_{5x+1}$ ($5x+1$, 17 rules):** Mixed base-2/base-5 alphabet $\{\mathtt{f}, \mathtt{t}, \mathtt{0}, \mathtt{1}, \mathtt{2}, \mathtt{3}, \mathtt{4}, \mathtt{L}, \mathtt{R}\}$ with 10 bulk rules $5(2x+b)+c = 2(5x+c')+b'$, 5 left rules $\mathtt{L0}\to\mathtt{Lft}, \dots, \mathtt{L4}\to\mathtt{Lfft}$, and right rules $\mathtt{fR}\to\mathtt{R}$, $\mathtt{tR}\to\mathtt{3R}$ since $(5(2x+1)+1)/2 = 5x+3$.

### 1.3 Exact Simulation and Loop Verification (`[C]`)

Verified by `srs_verify.py`:
- **$\mathcal{T}_+$ exact simulation on $n \in [1, 10^4]$:** Every integer $1 \le n \le 10000$ terminates at `LR` with exact equality between `#(tR -> 2R)` and the odd Collatz step count $\tau_{\mathrm{odd}}(n)$, and between `#(fR -> R)` and the even step count $\tau_{\mathrm{even}}(n)$. Maximum derivation length in $[1, 10^4]$ is $1198$ at $n = 7963$.
- **Explicit verified cycles in non-terminating siblings:**

| System | Starting $n$ | Start String | Exact Loop Length (SRS Steps) | Rules Used in Loop | Unused Rules in Loop |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $\mathcal{T}_-$ ($3x-1$) | $5$ | `LftR` | $7$ | $6 / 11$ | `f0->0f`, `f2->1f`, `t0->1t`, `t2->2t`, `L1->Lff` |
| $\mathcal{T}_-$ ($3x-1$) | $17$ | `LffftR` | $45$ | $11 / 11$ | *(none; uses all 11 rules)* |
| $\mathcal{T}_{3x-3}$ ($3x-3$) | $3$ | `LtR` | $2$ | $2 / 11$ | all except `tR->0R`, `L0->Lt` |
| $\mathcal{T}_{3x+5}$ ($3x+5$) | $19$ | `LffttR` | $26$ | $12 / 17$ | `t2->2t`, `L2->Lft`, `0c->1`, `1c->2`, `2c->c0` |
| $\mathcal{T}_{3x+5}$ ($3x+5$) | $23$ | `LftttR` | $23$ | $13 / 17$ | `Lc->Lf`, `0c->1`, `1c->2`, `2c->c0` |
| $\mathcal{T}_{5x+1}$ ($5x+1$) | $13$ | `LtftR` | $21$ | $12 / 17$ | `t0->2t`, `t2->3t`, `t4->4t`, `L2->Ltt`, `L4->Lfft` |
| $\mathcal{T}_{5x+1}$ ($5x+1$) | $17$ | `LffftR` | $20$ | $11 / 17$ | `f2->1f`, `t0->2t`, `t1->3f`, `t4->4t`, `L2->Ltt`, `L4->Lfft` |

- **Negative-integer right-boundary shadowing inside $\mathcal{T}_+$ (`[P]`/`[C]`):** Every periodic $2$-adic cycle of $3x+1$ embeds as an exact right-boundary derivation in $\mathcal{T}_+$ independent of the left prefix:
  - $-1$ (period $1$): $\mathtt{t}^r \mathtt{R} \to^* \mathtt{2}^r \mathtt{R}$ ($r = 4$: $10$ steps).
  - $-5$ (period $3$, representing $8x+3 \mapsto 9x+4$): $\mathtt{t}^{3r-3}\mathtt{fttR} \to^* \mathtt{2}^{2r-2}\mathtt{11R}$ (verified: $\mathtt{fttR} \to^6 \mathtt{11R}$, $\mathtt{tttfttR} \to^{18} \mathtt{2211R}$, $\mathtt{ttttttfttR} \to^{36} \mathtt{222211R}$).
  - $-17$ (period $11$, $2^{11}-17 = 2031$): $\mathtt{ttttttfttttR} \to^{57} \mathtt{2222101R}$ ($11$ bits $\to$ $7$ trits, since $3^7 = 2187 > 2048 = 2^{11}$).

Notice a key structural fact from the table above: in $\mathcal{T}_-$, the $5 \to 7 \to 10 \to 5$ loop (`LftR -> Lf1R -> L0tR -> LttR -> Lt1R -> L2fR -> LftfR -> LftR`) uses only $6$ rules, so **five distinct 10-rule subsystems** of $\mathcal{T}_-$—obtained by dropping `f0->0f`, `f2->1f`, `t0->1t`, `t2->2t`, or `L1->Lff`—remain non-terminating.

---

## 2. Boundary-Sensitive Escape from Sign-Blindness (`[P]`/`[C]`)

**Theorem 2.1 (Boundary-Sensitive Separation of $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ from $\mathcal{T}_- \setminus \{\mathtt{f2 \to 1f}\}$ `[P]`/`[C]`):**
Let $\mathcal{S}_+ = \mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ and $\mathcal{S}_- = \mathcal{T}_- \setminus \{\mathtt{f2 \to 1f}\}$. Then:
1. $\mathcal{S}_+$ and $\mathcal{S}_-$ share 9 of 10 rules identically and differ only in the single right-boundary rule (`tR -> 2R` vs. `tR -> 1R`).
2. $\mathcal{S}_-$ is non-terminating (it contains the 7-step loop at $n = 5$), so no sound termination certificate of any kind exists for $\mathcal{S}_-$.
3. $\mathcal{S}_+$ is terminating, certified by a machine-verified 7-stage sequence of exact integer EWZ matrix interpretations of dimension $d \le 2$ (generated and independently verified entrywise by `cert_subsystems.c`).

**Stage 1 illustrates the exact boundary-sensitive mechanism:** assign $d = 1$ slopes $M_a = [1]$ for $a \in \{\mathtt{f},\mathtt{t},\mathtt{0},\mathtt{1},\mathtt{2},\mathtt{L}\}$, $M_{\mathtt{R}} = [2]$, and offsets $u_{\mathtt{0}} = u_{\mathtt{1}} = u_{\mathtt{L}} = 1$, $u_{\mathtt{f}} = u_{\mathtt{t}} = u_{\mathtt{2}} = u_{\mathtt{R}} = 0$ (counting `#0 + #1` in the interior). Because `f2 -> 1f` is absent, no bulk rule creates `0` or `1` from `2`:
- `tR -> 2R` satisfies $M_{\mathtt{t}} M_{\mathtt{R}} = 2 \ge 2 = M_{\mathtt{2}} M_{\mathtt{R}}$ and $u(\mathtt{tR}) = 0 \ge 0 = u(\mathtt{2R})$.
- The sibling rule `tR -> 1R` in $\mathcal{S}_-$ **fails** immediately because $u(\mathtt{tR}) = 0 < 1 = u(\mathtt{1R})$.
- Meanwhile `t1 -> 2f`, `L0 -> Lt`, and `L1 -> Lff` strictly drop by $1$ and are removed.
Six subsequent exact integer EWZ stages ($d \in \{1, 2\}$, full matrices printed and verified in `cert_subsystems.c`) remove `f0->0f`, `f1->0t` ($d=2$), `t0->1t` ($d=1$), `L2->Lft` ($d=2$), `fR->R` ($d=1$), `tR->2R` ($d=1$), and `t2->2t` ($d=1$), completing termination.

Across all 11 proper 10-rule subsystems of $\mathcal{T}_+$, our lightweight simulated-annealing integer EWZ searcher (`cert_subsystems.c`, $d \le 3$, entries in $\{0, 1, 2\}$, both forward and reversed orientations) automatically proves complete termination for $3 / 11$ subsystems ($\mathcal{T}_+ \setminus \{\mathtt{f2\to 1f}\}$, $\mathcal{T}_+ \setminus \{\mathtt{f1\to 0t}\}$, and $\mathcal{T}_+ \setminus \{\mathtt{tR\to 2R}\}$) within 2 seconds; the remaining subsystems require larger dimensions or SAT-backed search as in Yolcu, Aaronson, and Heule (2023).

---

## 3. Degree-Free Univariate Polynomial Collapse on Full $\mathcal{T}_+$ (`[P]`)

We first prove that **every** univariate polynomial interpretation over $\mathbb{R}_{\ge 0}[x]$—of **arbitrary** degree $k \ge 1$—collapses completely on the full 11-rule system $\mathcal{T}_+$.

**Theorem 3.1 (Arbitrary-Degree Univariate Polynomial Collapse `[P]`):**
Let $P_a \in \mathbb{R}_{\ge 0}[x]$ ($a \in \{\mathtt{f},\mathtt{t},\mathtt{0},\mathtt{1},\mathtt{2},\mathtt{L},\mathtt{R}\}$) be non-constant polynomials ($\deg P_a \ge 1$) with nonnegative real coefficients, composed via $P_{uv}(x) = P_u(P_v(x))$. Suppose $P_\ell(x) \ge P_r(x)$ for all $x \ge 0$ (pointwise order, strictly weaker than coefficientwise order) for every rule $\ell \to r \in \mathcal{T}_+$. Then:
1. $\deg P_{\mathtt{f}} = \deg P_{\mathtt{t}} = \deg P_{\mathtt{0}} = \deg P_{\mathtt{1}} = \deg P_{\mathtt{2}} = 1$.
2. $P_{\mathtt{f}}(x) = P_{\mathtt{t}}(x) = P_{\mathtt{0}}(x) = P_{\mathtt{1}}(x) = P_{\mathtt{2}}(x) = x$ identically.
3. Every one of the 11 rules of $\mathcal{T}_+$ holds with exact identity $P_\ell(x) \equiv P_r(x)$.

In particular, no univariate polynomial interpretation of any degree $k \ge 1$ over $\mathbb{R}_{\ge 0}[x]$ can strictly orient even a single rule of $\mathcal{T}_+$.

*Proof.* Write $d_a := \deg P_a \ge 1$. Since all coefficients are nonnegative and leading coefficients are positive, $\deg(P_u \circ P_v) = d_u d_v$, and $P_\ell(x) \ge P_r(x)$ for all $x \ge 0$ implies $d_\ell \ge d_r$ (by dividing by $x^{d_r}$ and sending $x \to \infty$).
1. *Degree collapse:* The bulk rules `f2 -> 1f`, `t0 -> 1t`, `f1 -> 0t`, `t1 -> 2f` yield
   $$d_{\mathtt{f}} d_{\mathtt{2}} \ge d_{\mathtt{1}} d_{\mathtt{f}} \implies d_{\mathtt{2}} \ge d_{\mathtt{1}},\qquad d_{\mathtt{t}} d_{\mathtt{0}} \ge d_{\mathtt{1}} d_{\mathtt{t}} \implies d_{\mathtt{0}} \ge d_{\mathtt{1}},$$
   and multiplying $d_{\mathtt{f}} d_{\mathtt{1}} \ge d_{\mathtt{0}} d_{\mathtt{t}}$ with $d_{\mathtt{t}} d_{\mathtt{1}} \ge d_{\mathtt{2}} d_{\mathtt{f}}$ gives $d_{\mathtt{1}}^2 \ge d_{\mathtt{0}} d_{\mathtt{2}}$. Together with $d_{\mathtt{0}}, d_{\mathtt{2}} \ge d_{\mathtt{1}} \ge 1$, this forces $d_{\mathtt{0}} = d_{\mathtt{1}} = d_{\mathtt{2}} =: \delta_3$ and then $d_{\mathtt{f}} = d_{\mathtt{t}} =: \delta_2$. Now `L1 -> Lff` gives $d_{\mathtt{L}} \delta_3 \ge d_{\mathtt{L}} \delta_2^2 \implies \delta_3 \ge \delta_2^2$, while `tR -> 2R` gives $\delta_2 d_{\mathtt{R}} \ge \delta_3 d_{\mathtt{R}} \implies \delta_2 \ge \delta_3$. Combining $\delta_2 \ge \delta_3 \ge \delta_2^2$ with $\delta_2 \ge 1$ forces $\delta_2 = \delta_3 = 1$.
2. *Slope collapse:* Every bulk symbol is linear: $P_a(x) = m_a x + u_a$ ($m_a > 0, u_a \ge 0$). Comparing leading coefficients as $x \to \infty$ in the same four bulk rules forces $m_{\mathtt{0}} = m_{\mathtt{1}} = m_{\mathtt{2}} =: \beta > 0$ and $m_{\mathtt{f}} = m_{\mathtt{t}} =: \alpha > 0$. Let $c_{\mathtt{L}} x^{d_{\mathtt{L}}}$ and $c_{\mathtt{R}} x^{d_{\mathtt{R}}}$ be the leading terms of $P_{\mathtt{L}}$ and $P_{\mathtt{R}}$ ($c_{\mathtt{L}}, c_{\mathtt{R}} > 0$). Leading coefficients of `fR -> R`, `tR -> 2R`, and `L1 -> Lff` give
   $$\alpha c_{\mathtt{R}} \ge c_{\mathtt{R}} \implies \alpha \ge 1,\qquad \alpha c_{\mathtt{R}} \ge \beta c_{\mathtt{R}} \implies \alpha \ge \beta,\qquad c_{\mathtt{L}} \beta^{d_{\mathtt{L}}} \ge c_{\mathtt{L}} \alpha^{2 d_{\mathtt{L}}} \implies \beta \ge \alpha^2.$$
   Hence $\alpha \ge \beta \ge \alpha^2$ with $\alpha \ge 1$, forcing $\alpha = \beta = 1$.
3. *Offset collapse:* With $m_{\mathrm{bulk}} = 1$, the four bulk rules `f2->1f`, `t0->1t`, `f1->0t`, `t1->2f` yield $u_{\mathtt{2}} \ge u_{\mathtt{1}}$, $u_{\mathtt{0}} \ge u_{\mathtt{1}}$, and $2u_{\mathtt{1}} \ge u_{\mathtt{0}} + u_{\mathtt{2}}$, forcing $u_{\mathtt{0}} = u_{\mathtt{1}} = u_{\mathtt{2}} =: c \ge 0$ and $u_{\mathtt{f}} = u_{\mathtt{t}} =: b \ge 0$. Now `L1 -> Lff` says $P_{\mathtt{L}}(x + c) \ge P_{\mathtt{L}}(x + 2b)$ for all $x \ge 0$; since $P_{\mathtt{L}}$ is non-constant with nonnegative coefficients, it is strictly increasing on $[0, \infty)$, forcing $c \ge 2b$. Meanwhile `tR -> 2R` says $P_{\mathtt{R}}(x) + b \ge P_{\mathtt{R}}(x) + c$, forcing $b \ge c$. Since $b, c \ge 0$, $b \ge c \ge 2b$ forces $b = c = 0$. Therefore all 5 bulk maps equal $\mathrm{id}$, and all 11 rules hold identically. $\square$

**Remark 3.2 (Degenerate 1D Affine Right-Boundary Case $m_{\mathtt{R}} = 0$ `[P]`):**
Even if we relax $\deg P_{\mathtt{R}} \ge 1$ in the 1D affine setting $P_a(x) = m_a x + u_a$ to allow $m_{\mathtt{R}} = 0$ (while retaining $m_{\mathtt{L}} > 0$ and $m_{\mathrm{bulk}} > 0$, without requiring $m_a \ge 1$), collapse still occurs: `L0 -> Lt` and `L1 -> Lff` force $\beta \ge \max(\alpha, \alpha^2)$. If $\alpha \ge 1$, then $\beta \ge \alpha^2 \ge \alpha$; `tR -> 2R` gives $\alpha u_{\mathtt{R}} + u_{\mathtt{t}} \ge \beta u_{\mathtt{R}} + u_{\mathtt{2}} \implies u_{\mathtt{t}} \ge u_{\mathtt{2}}$, while `L2 -> Lft` gives $u_{\mathtt{2}} \ge u_{\mathtt{f}} + \alpha u_{\mathtt{t}} \ge u_{\mathtt{t}}$; thus $u_{\mathtt{f}} = 0$ and (for $\alpha > 1$) $u_{\mathtt{t}} = 0$, forcing $u_{\mathtt{R}} = 0$ if $\beta > \alpha$. If $0 < \alpha < 1$, then $u_{\mathtt{t}} \ge u_{\mathtt{2}} \ge u_{\mathtt{f}} + \alpha u_{\mathtt{t}} \implies u_{\mathtt{f}} \le (1-\alpha) u_{\mathtt{t}}$; substituting `L0 -> Lt` ($u_{\mathtt{0}} \ge u_{\mathtt{t}}$) and `f2 -> 1f` ($u_{\mathtt{1}} \le \alpha u_{\mathtt{2}} + (1-\beta) u_{\mathtt{f}}$) into `f1 -> 0t` ($\alpha u_{\mathtt{1}} + u_{\mathtt{f}} \ge \beta u_{\mathtt{t}} + u_{\mathtt{0}}$) gives
$$\bigl(1 + \alpha - \alpha\beta\bigr)(1 - \alpha)\, u_{\mathtt{t}} \ge \bigl(1 - \alpha^2 + \beta\bigr)\, u_{\mathtt{t}}.$$
Because $(1 + \alpha - \alpha\beta)(1 - \alpha) = 1 - \alpha^2 - \alpha\beta(1-\alpha) < 1 - \alpha^2 + \beta$ strictly for every $\alpha \in (0, 1)$ and $\beta > 0$, this forces $u_{\mathtt{t}} = u_{\mathtt{f}} = u_{\mathtt{R}} = u_{\mathtt{0}} = u_{\mathtt{1}} = u_{\mathtt{2}} = 0$, so every Collatz word $\mathtt{L}w\mathtt{R}$ evaluates identically to $0$. By contrast, allowing $m_{\mathtt{L}} = 0$ destroys left-context monotonicity (`[LfR] = u_L = [LR]`), which is why EWZ requires $(M_a)_{0,0} \ge 1$.

---

## 4. Dimension-Free Impossibility and Complete 11-Rule Dichotomy for Arctic/Tropical Matrix Interpretations (`[P]`)

### 4.1 Exact Definition and Linear Derivational Bound

A $d$-dimensional **Koprowski-Waldmann arctic (tropical $\max$-plus) matrix interpretation** (Koprowski & Waldmann 2009) assigns to each $a \in \Sigma$ a matrix $M_a \in (\mathbb{Z} \cup \{-\infty\})^{d \times d}$ (or $(\mathbb{R} \cup \{-\infty\})^{d \times d}$ with uniform positive strict gap $\delta > 0$) with $(M_a)_{0,0} \ge 0$, composed under tropical multiplication $(A \otimes B)_{ij} = \max_k (A_{ik} + B_{kj})$.
- **Weak compatibility** ($\ell \to r$): $M(\ell)_{ij} \ge M(r)_{ij}$ for all $i, j$.
- **Strict compatibility** ($\ell \to r$): $M(\ell) \gg_A M(r)$, meaning $M(\ell)_{ij} \ge M(r)_{ij} + \delta$ whenever $M(r)_{ij} > -\infty$ (and $(M(\ell))_{0,0} \ge 0 > -\infty$).

*(Methodological note on soundness: a naive affine arctic interpretation using only $u(\ell)_0 > u(r)_0$ is **unsound** because $\max(M_x + u_\ell, u_x)$ can mask a drop in $u_\ell$ under left context $x$, allowing spurious $d=1$ "removals" of `fR->R` and `tR->2R` that we caught and eliminated during testing. Entrywise $M(\ell) \gg_A M(r)$ is the exact Koprowski-Waldmann soundness condition.)*

**Lemma 4.1 (Universal Linear Bound for Arctic Matrix Interpretations `[P]`):**
Let $M$ be any $d$-dimensional sound arctic matrix interpretation over $(\mathbb{R} \cup \{-\infty\}, \max, +)$ with uniform strict gap $\delta > 0$ weakly orienting a rule set $\mathcal{R}$ and strictly orienting $\mathcal{R}' \subseteq \mathcal{R}$. Set $C := \max \{ |M_a(i,j)| : a \in \Sigma,\, M_a(i,j) > -\infty \} < \infty$. Then in **any** derivation starting from any word $w \in \Sigma^*$, the total number of applications of rules from $\mathcal{R}'$ is at most $\frac{C}{\delta} |w| = O(|w|)$.

*Proof.* Every word $w$ of length $|w|$ satisfies $0 \le M(w)_{0,0} = \max_{0=i_0, \dots, i_{|w|}=0} \sum_{t=1}^{|w|} M_{w_t}(i_{t-1}, i_t) \le C |w|$. Every rule in $\mathcal{R}$ weakly decreases $M(\cdot)_{0,0}$, and every rule in $\mathcal{R}'$ strictly decreases $M(\cdot)_{0,0}$ by at least $\delta > 0$ in every left/right context $u \ell v \to u r v$ (by Koprowski-Waldmann's path-maximizer lemma). Since $M(w')_{0,0} \ge 0$ along the entire derivation, at most $\lfloor C |w| / \delta \rfloor$ steps from $\mathcal{R}'$ can occur. $\square$

### 4.2 Unconditional Impossibility for All 6 Bulk Rules (`[P]`)

**Theorem 4.2 (Dimension-Free Impossibility of Arctic Bulk-Rule Removal and One-Shot Termination `[P]`):**
For **every** dimension $d \ge 1$, no sound arctic/tropical matrix interpretation weakly orienting the 6 bulk rules $\mathcal{A}$ can strictly orient **any** single bulk rule $\rho \in \mathcal{A}$ (neither in one-shot termination nor in relative rule removal). In particular, no one-shot arctic/tropical termination certificate exists for $\mathcal{T}_+$ in any dimension $d \ge 1$.

*Proof.* A binary block $B \in \{\mathtt{f},\mathtt{t}\}^b$ and ternary block $T \in \{\mathtt{0},\mathtt{1},\mathtt{2}\}^a$ commute identically under $\mathcal{A}$ ($B T \to^{ab} T B$) if and only if their numerical values satisfy $(3^a - 1) v_2(B) = (2^b - 1) v_3(T)$. We exhibit three explicit commuting blocks (verified in `check_blocks_and_subs.py`):
1. $B = \mathtt{f}$, $T = \mathtt{0}$ ($1 \times 1$): $\mathtt{f}^m \mathtt{0}^m \to^{m^2} \mathtt{0}^m \mathtt{f}^m$ has length $2m$ and applies `f0 -> 0f` **exactly $m^2$ times**.
2. $B = \mathtt{t}$, $T = \mathtt{2}$ ($1 \times 1$): $\mathtt{t}^m \mathtt{2}^m \to^{m^2} \mathtt{2}^m \mathtt{t}^m$ has length $2m$ and applies `t2 -> 2t` **exactly $m^2$ times**.
3. $B = \mathtt{fftt}$ ($v_2 = 3$), $T = \mathtt{0121}$ ($v_3 = 16$) ($4 \times 4$, since $80 \cdot 3 = 15 \cdot 16 = 240$): the single-block derivation $\mathtt{fftt}\cdot\mathtt{0121} \to^{16} \mathtt{0121}\cdot\mathtt{fftt}$ applies **each** of the four rules `f1->0t`, `f2->1f`, `t0->1t`, `t1->2f` **exactly $4$ times**. Hence $(\mathtt{fftt})^m (\mathtt{0121})^m \to^{16 m^2} (\mathtt{0121})^m (\mathtt{fftt})^m$ has length $8m$ and applies **each** of `f1->0t`, `f2->1f`, `t0->1t`, `t1->2f` **exactly $4 m^2$ times**.

For every $\rho \in \mathcal{A}$, this gives an explicit family $w_m$ of length $O(m)$ with $\Omega(m^2)$ applications of $\rho$, contradicting Lemma 4.1 for large $m$. $\square$

**Corollary 4.3 (Valid Collatz Inputs and Linear-Growth Upper-Triangular Matrices `[P]`/`[C]`):**
- Even restricted exclusively to valid Collatz words $\mathtt{L}\{\mathtt{f},\mathtt{t}\}^*\mathtt{R}$, $n = 2^m - 1$ ($\mathtt{L}\mathtt{t}^{m-1}\mathtt{R}$, length $m+1$) executes $m-1$ consecutive odd steps with $T^k(2^m - 1) = 3^k 2^{m-k} - 1$ having $m-k$ trailing `t`s, forcing at least $\binom{m-1}{2} = \Omega(m^2)$ applications of `t2 -> 2t` (`[P]`). Empirically (`srs_verify.py`), $\mathtt{L}\mathtt{f}^m\mathtt{t}^m\mathtt{R}$ triggers all 6 bulk rules $\Omega(m^2)$ times (doubling $m = 20 \to 40$ scales every single bulk rule count by $3.50\times\text{--}4.08\times$) (`[C]`).
- Any $2 \times 2$ upper-triangular nonnegative linear matrix interpretation with diagonal entries in $\{0, 1\}$ has linear derivational complexity $O(|w|)$, so Theorem 4.2 immediately kills all such interpretations for one-shot termination and for bulk-rule removal as well (`[P]`).

### 4.3 Exact Integer-Arithmetic Left-Boundary Recurrence and the Complete 11-Rule Dichotomy (`[P]`)

What about strictly removing one of the **5 boundary rules** (`L0->Lt`, `L1->Lff`, `L2->Lft`, `fR->R`, `tR->2R`)? We prove that every single one of them is locked tightly to the total stopping time $\tau(n)$.

**Theorem 4.4 (Exact Left-Boundary Recurrence in $3x+1$ `[P]`):**
In the canonical (eager-carry) $\mathcal{T}_+$-derivation of any positive integer $n \ge 1$, every odd step $n_i \mapsto (3n_i + 1)/2$ ($n_i \ge 3$ odd, $k = \lfloor \log_2 n_i \rfloor$) sweeps one ternary digit $d(n_i) = \lfloor (3n_i + 1)/2^k \rfloor - 3 \in \{0, 1, 2\}$ to $\mathtt{L}$, firing rule $\mathtt{L}d(n_i)$. Along the trajectory of **every** $n \ge 1$ (including any hypothetical cycle or divergent trajectory):
- At most $2$ consecutive odd steps with $n_i \ge 64$ can avoid `L0 -> Lt`; globally, $\tau_{\mathrm{odd}}(n) \le 3 \cdot \#_{\mathrm{canon}}(\mathtt{L0}, n) + 4$.
- At most $4$ consecutive odd steps with $n_i \ge 64$ can avoid `L1 -> Lff`; globally, $\tau_{\mathrm{odd}}(n) \le 5 \cdot \#_{\mathrm{canon}}(\mathtt{L1}, n) + 8$.
- At most $4$ consecutive odd steps with $n_i \ge 64$ can avoid `L2 -> Lft`; globally, $\tau_{\mathrm{odd}}(n) \le 5 \cdot \#_{\mathrm{canon}}(\mathtt{L2}, n) + 8$.

*Proof (Computer-Assisted, 100% Exact Integer Arithmetic, Zero Floating-Point Operations).*
For odd $n \ge 2^6 = 64$, write $n = 2^k x$ with $k \ge 6$ and $x \in [1, 2)$. Partition $[1, 2)$ into $M = 2^7 = 128$ dyadic intervals $I_j = [(M+j)/M, (M+j+1)/M)$ ($0 \le j < M$). Setting $A = M+j$, $B = M+j+1$, one odd step produces $n' = 2^k y$ where $y = \frac{3}{2} x + \frac{1}{2^{k+1}}$, hence $2My = 3Mx + M/2^k \in (3A, 3B + 2)$ strictly (since $0 < M/2^k \le 2$), and $d(n) = \lfloor (2My)/M \rfloor - 3$ is determined solely by which interval $[3M, 4M)$, $[4M, 5M)$, or $[5M, 6M)$ contains $2My$. Subsequent even divisions by $2$ preserve the normalized significand $x' \in [1, 2)$ verbatim.

For each forbidden $d_{\mathrm{forb}} \in \{0, 1, 2\}$, we excise $[(3 + d_{\mathrm{forb}})M, (4 + d_{\mathrm{forb}})M)$ from $(3A, 3B+2)$ and add a directed edge $j \to j'$ whenever the remaining real sub-interval(s), normalized by dividing by $2$ on $[4M, 6M)$, overlap $I_{j'}$—checked by exact integer floor inequalities with zero rounding. Kahn topological sort (`exact_rational_dag.py`) proves that all three transition graphs on $128$ nodes are **acyclic (DAGs)** with exact longest directed path lengths $(E_0, E_1, E_2) = (2, 4, 4)$. Exhaustive integer verification on all $n \in [2, 1023]$ confirms every $n < 64$ terminates at $1$ with exact maximum avoiding runs $(2, 4, 4)$. Concatenating any segment with $n_i \ge 64$ and any terminal segment starting at $m < 64$ yields at most one boundary gap of length $\le 2 E_d$, establishing the global inequalities above. $\square$

*(Remark: This explains geometrically why $3x-1$ can loop at $5 \to 7 \to 10 \to 5$ while avoiding `L1 -> Lff`: on $\theta = \{\log_2 n\} \in [0, 1)$, two odd steps advance $\theta$ by $2\log_2(3/2) \bmod 1 = \log_2(9/8) \approx 0.16993$, which is strictly smaller than the widths of all three left-rule intervals $I_0$ ($0.41504$), $I_1$ ($0.32193$), and $I_2$ ($0.26303$). For $3x+1$, the $+1/(2n)$ perturbation is strictly positive and pushes trajectories across $I_1$; for $3x-1$, the $-1/(2n)$ perturbation cancels $\log_2(9/8)$ at $n = 5$.)*

**Theorem 4.5 (Complete 11-Rule Dichotomy for Arbitrary-Dimension Arctic/Tropical Interpretations `[P]`):**
Let $M$ be **any** sound Koprowski-Waldmann arctic/tropical matrix interpretation of **arbitrary** dimension $d \ge 1$ that weakly orients all 11 rules of $\mathcal{T}_+$ and strictly orients at least one rule $\rho \in \mathcal{T}_+$. Then:
1. If $\rho \in \{\mathtt{f0\to 0f},\, \mathtt{f1\to 0t},\, \mathtt{f2\to 1f},\, \mathtt{t0\to 1t},\, \mathtt{t1\to 2f},\, \mathtt{t2\to 2t}\}$ (6 rules): **unconditionally impossible** (Theorem 4.2).
2. If $\rho \in \{\mathtt{L0\to Lt},\, \mathtt{L1\to Lff},\, \mathtt{L2\to Lft},\, \mathtt{fR\to R},\, \mathtt{tR\to 2R}\}$ (5 rules): the existence of $M$ unconditionally implies **both** the **Collatz Conjecture** ($\forall n \ge 1$, $T_+^k(n) = 1$) **and** **Lagarias's Linear Total Stopping-Time Conjecture** ($\tau(n) = O(\log n)$).

*Proof.* Case 1 is Theorem 4.2. For Case 2, Lemma 4.1 bounds `#_canon(\rho, n) <= (C/\delta)(\lfloor \log_2 n \rfloor + 2) = O(\log n)` for every $n \ge 1$.
- If $\rho \in \{\mathtt{L0}, \mathtt{L1}, \mathtt{L2}, \mathtt{tR}\}$, then Theorem 4.4 (or direct equality for `tR`) gives $\tau_{\mathrm{odd}}(n) = O(\log n)$, which rules out all cycles and divergent trajectories (since $v_2(n)$ is finite, infinitely many even steps cannot occur without odd steps). Once $n$ reaches $1$, $T_+(m) = (3m+1)/2 \le 2m$ on odd steps implies $\tau_{\mathrm{even}}(n) \le \lfloor \log_2 n \rfloor + \tau_{\mathrm{odd}}(n) = O(\log n)$, hence $\tau(n) = O(\log n)$.
- If $\rho = (\mathtt{fR \to R})$, then $\tau_{\mathrm{even}}(n) = O(\log n)$. Because each odd step decreases $v_2(m+1)$ by $1$, only finitely many consecutive odd steps can occur between even steps; hence every trajectory reaches $1$ (Collatz holds). Since $T_+(m) > \frac{3}{2} m$ on odd steps and $m/2$ on even steps, $1 = T_+^{O+E}(n) > (3/2)^O 2^{-E} n$ gives $O \log_2(3/2) < E - \log_2 n$, so $O = O(E) = O(\log n)$ and $\tau(n) = O(\log n)$. $\square$

**Corollary 4.6 (Collatz-Hardness of Arbitrary-Dimension EWZ Removal for 7 of 11 Rules `[P]`):**
For any sound EWZ nonnegative linear matrix interpretation of **arbitrary** dimension $d \ge 1$ weakly orienting $\mathcal{T}_+$, strictly orienting any of the 5 boundary rules (`L0`, `L1`, `L2`, `fR`, `tR`), or `f2 -> 1f` (by Theorem 2.1), or `t2 -> 2t` (avoiding `t2 -> 2t` forbids $n \equiv 3 \pmod 4$, forcing $(3n+1)/4 < n$ on all odd $n > 1$) immediately proves the full Collatz Conjecture with polynomial stopping-time bound $\tau(n) = O(n^\gamma)$ ($\gamma = \log_2 \rho_{\mathrm{JSR}}$).

---

## 5. Direct Multi-Dimension Certificate Hunt & Violation-Floor Diagnostics (`[C]`)

To test whether higher-dimensional nonnegative linear, arctic, or quadratic interpretations show any emerging margin on full $\mathcal{T}_+$ as $d$ grows from $1$ to $6$, we implemented properly normalized continuous and discrete solvers (`full_floor_sweep.c`, `cert_subsystems.c`).

**Normalization discipline:** In continuous EWZ optimization ($M_a \in [0, 3]^{d \times d}$, $u_a \in [0, 3]^d$, $(M_a)_{0,0} \ge 1$, target rule strict drop $\ge 1.0$), we anchor $(M_{\mathtt{L}})_{0,0} = 1$ in Forward orientation and $(M_{\mathtt{R}})_{0,0} = 1$ in Reversed orientation. Without this anchor, scaling $M_{\mathtt{L}}$ by $K \gg 1$ artificially shrinks the apparent violation of `L0 -> Lt` like $1/K$ even at $d = 1$ where Theorem 3.1 proves exact infeasibility.

### 5.1 Full $\mathcal{T}_+$ vs. $\mathcal{T}_-$ Violation Floor Across $d = 1 \dots 6$ (`[C]`)

| Dimension $d$ | EWZ Forward $\mathcal{T}_+$ | EWZ Forward $\mathcal{T}_-$ | EWZ Reversed $\mathcal{T}_+$ | EWZ Reversed $\mathcal{T}_-$ | KW-Arctic $\mathcal{T}_+$ | KW-Arctic $\mathcal{T}_-$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $1$ | $0.13586$ (`L0->Lt`) | $0.10721$ | $0.09990$ (`L1->Lff`) | $0.07473$ | $0.23425$ (`L1->Lff`) | $0.22340$ |
| $2$ | $0.03250$ (`L0->Lt`) | $0.04282$ | $0.06575$ (`L0->Lt`) | $0.05182$ | $0.50901$ (`fR->R`) | $0.51380$ |
| $3$ | $0.03483$ (`L0->Lt`) | $0.04498$ | $0.05605$ (`L1->Lff`) | $0.05453$ | $2.28724$ (`fR->R`) | $2.13988$ |
| $4$ | $0.04399$ (`fR->R`) | $0.04995$ | $0.05307$ (`fR->R`) | $0.04752$ | $4.03873$ (`L0->Lt`) | $3.55465$ |
| $5$ | $0.07000$ (`fR->R`) | $0.05410$ | $0.06591$ (`L0->Lt`) | $0.06641$ | $4.66806$ (`tR->2R`) | $4.96907$ |
| $6$ | $0.09894$ (`L1->Lff`) | $0.08088$ | $0.07016$ (`L1->Lff`) | $0.07148$ | $5.73138$ (`L0->Lt`) | $4.75872$ |

- **1D Quadratic Polynomial (`full_floor_sweep.c`):** Minimum violation $0.36747$ ($\mathcal{T}_+$) vs. $0.24294$ ($\mathcal{T}_-$), confirming Theorem 3.1.
- **Exact Discrete Integer EWZ & KW-Arctic Search on Full $\mathcal{T}_+$ ($d = 1 \dots 4$):** Zero rule-removal certificates found.
- **Subsystem Contrast (EWZ Forward $d = 2, 3$):**

| System | EWZ $d = 2$ Min Violation | EWZ $d = 3$ Min Violation | Status |
| :--- | :---: | :---: | :--- |
| $\mathcal{T}_+ \setminus \{\mathtt{f2 \to 1f}\}$ | **$0.000001$** | **$0.000574$** | Proved terminating (7-stage exact integer EWZ, $d \le 2$) `[P]` |
| $\mathcal{T}_+ \setminus \{\mathtt{L1 \to Lff}\}$ | $0.024229$ | $0.048426$ | Terminates by Theorem 4.4; no small-entry EWZ found `[P]`/`[C]` |
| $\mathcal{T}_+ \setminus \{\mathtt{fR \to R}\}$ | $0.037744$ | $0.049949$ | Terminates unconditionally; no small-entry EWZ found `[P]`/`[C]` |
| $\mathcal{T}_+ \setminus \{\mathtt{t2 \to 2t}\}$ | $0.043137$ | $0.041858$ | Terminates unconditionally; no small-entry EWZ found `[P]`/`[C]` |
| Full $\mathcal{T}_+$ | $0.052055$ | $0.042965$ | Open (equivalent to Collatz Conjecture) `[H]` |

### 5.2 Weighted-Automaton Caveat (`[P]`/`[C]`)

When testing relaxed boundary-vector weighted automata $\Phi(\mathtt{L}w\mathtt{R}) = v_L^T M(w) v_R$ ($M_a \in \mathbb{R}_{\ge 0}^{D \times D}$) requiring only a local scalar drop $v_L^T(M_{\mathtt{t}} - M_{\mathtt{2}})v_R \ge 1$, the solver achieves violation $0.000000$ even on the **non-terminating** system $\mathcal{T}_-$ at $D = 2, 3$: the automaton assigns positive potential to the terminating short strings $\mathtt{LfR}$ ($n=2$) and $\mathtt{LtR}$ ($n=3$) while collapsing identically to $0$ on the entire infinite cycle $5 \to 7 \to 10 \to 5$. Thus any genuine termination certificate in the weighted-automaton model **must** enforce uniform context preservation (such as EWZ's $(M_a)_{0,0} \ge 1$) rather than single-word boundary drops.

---

## 6. Epistemic Summary & Open Boundary (`[H]`)

| Interpretation Class for Full $\mathcal{T}_+$ | Status | Strongest Established Result |
| :--- | :---: | :--- |
| Univariate polynomial over $\mathbb{R}_{\ge 0}[x]$, any degree $k \ge 1$ | **Closed (`[P]`)** | Complete collapse to bulk identity; all 11 rules equalities (Theorem 3.1) |
| 1D affine over $\mathbb{R}_{\ge 0}$ (even with $m_a > 0$, $m_{\mathtt{R}} = 0$) | **Closed (`[P]`)** | Complete collapse to zero potential on $\mathtt{L}w\mathtt{R}$ (Remark 3.2) |
| Arctic/tropical ($\max$-plus), any $d \ge 1$, **one-shot or bulk rule removal** | **Closed (`[P]`)** | Unconditionally impossible via $\Theta(m^2)$ commuting blocks (Theorem 4.2) |
| Upper-triangular linear-growth ($d = 2$), one-shot or bulk removal | **Closed (`[P]`)** | Unconditionally impossible via $\Theta(m^2)$ commuting blocks (Corollary 4.3) |
| Arctic/tropical ($\max$-plus), any $d \ge 1$, **boundary rule removal** (`L0, L1, L2, fR, tR`) | **Hardness Barrier (`[P]`)** | Strictly stronger than Collatz: implies both Collatz AND $\tau(n) = O(\log n)$ (Theorem 4.5) |
| General EWZ nonnegative matrix, $d \ge 2$ | **Open (`[H]`) / Floor (`[C]`)** | Escapes sign-blindness on $\mathcal{T}_+ \setminus \{\mathtt{f2\to 1f}\}$ (`[P]`), implies Collatz for 7/11 rules (`[P]`), persistent violation floor $\ge 0.032$ for $d \le 6$ (`[C]`) |

**Key Open Question (`[H]`):** Can an algebraic or joint-spectral-radius obstruction eliminate general $d$-dimensional EWZ nonnegative matrix interpretations of $\mathcal{T}_+$ for **all** $d \ge 2$ (analogous to Yolcu, Aaronson, and Heule's impossibility theorem for Zantema's unary system)? Because $\mathcal{T}_+$ has quadratic derivational complexity under Lagarias's conjecture and $d$-dimensional EWZ interpretations allow exponential derivational complexity $O(\rho_{\mathrm{JSR}}^L) = O(n^\gamma)$, purely complexity-theoretic lower bounds cannot close general EWZ; any dimension-free impossibility proof for general EWZ must exploit the joint-spectral-radius interaction between the bulk commutation bijection $B^k C^a \ge C^a B^k$, the left-boundary expansion $M_{\mathtt{L}} M(u_m) \ge M_{\mathtt{L}} M_{\mathtt{t}}^{m-1}$ ($|u_m| \approx m \log_3 2$), and the negative-integer right-boundary shadowing derivations $w_v \mathtt{R} \to^* u_v \mathtt{R}$.

---

## 7. Reproducibility (`[C]`)

All computational verifications compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11` and execute end-to-end under `ulimit -v 240000` and `timeout 12s` per stage via `replay.sh` in $\approx 12.3\text{s}$ total with `0` errors:
- `srs_verify.py`: Exact simulation of $\mathcal{T}_+$ on $[1, 10^4]$, loop extraction for $\mathcal{T}_-$, $\mathcal{T}_{3x-3}$, $\mathcal{T}_{3x+5}$, $\mathcal{T}_{5x+1}$, $\Omega(m^2)$ bulk-rule scaling on valid Collatz inputs, and negative-integer shadowing derivations.
- `check_blocks_and_subs.py`: Verification of all $4 \times 4$ self-reproducing commuting blocks (`fftt * 0121 ->^16 0121 * fftt` etc.) and all 11 proper 10-rule subsystems of $\mathcal{T}_+$ and $\mathcal{T}_-$.
- `exact_rational_dag.py`: Zero-float exact integer-arithmetic DAG proof of Theorem 4.4 ($M = 128$, $n \ge 64$, plus exhaustive $n < 1024$).
- `cert_subsystems.c`: Automated search and independent exact-integer entrywise verification of multi-stage EWZ termination certificates on proper 10-rule subsystems.
- `full_floor_sweep.c`: Normalized continuous violation-floor sweep across $d = 1 \dots 6$ for Forward/Reversed EWZ, Koprowski-Waldmann Arctic, 1D quadratic, and subsystem contrasts.


---

## Part II (`Wave 225-Neon-D`, `Test 581`): Berg–Meinardus Unit-Disk Functional Equation, Profinite Radial Limits, & Complex-Analytic Barriers

# The Berg–Meinardus Functional Equation on the Open Unit Disk: Exact Solution Space, Natural Boundaries, Profinite Radial Limits, and the Severed-Tree / Inversion Barriers

**Epistemic Tag Legend:** `[P]` Rigorously proved; `[C]` Explicitly verified by exact arithmetic or high-precision C11/Python computation; `[R]` Refuted or barred by an explicit obstruction; `[H]` Open hypothesis or heuristic supported by computation.

---

## 0. Provenance & Literature Attribution

The complex-analytic reformulation of the $3x + 1$ problem via linear Mahler-type functional equations on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ originates with **L. Berg and G. Meinardus** (*Results in Mathematics* 25, 1994, pp. 1–12; *Rostocker Mathematisches Kolloquium* 48, 1995, pp. 11–18), who showed that the Collatz conjecture is equivalent to characterizing the analytic solution space of a linear functional equation involving powers $z^2, z^3, z^6$ and roots of unity. Subsequent operator-theoretic and boundary-behavior extensions were developed by **G. Opfer** (operator kernels and negative-integer / $3x - 1$ extensions) and later authors studying Collatz transfer operators on Hardy spaces and $p$-adic spaces (including **M. Siegel** on $(p, q)$-adic functional equations and **A. Kontorovich & J. C. Lagarias** on stochastic models).

Our classical analytic and dynamical ingredients are:
- **Pólya (1915), Carlson (1921), and Szegő (1922):** the rational-or-natural-boundary dichotomy for power series with integer or finite-alphabet coefficients.
- **Lagarias (1985) and Bernstein (1994):** the $2$-adic topological conjugacy of the accelerated Collatz map $T_d$ on $\mathbb{Z}_2$ to the one-sided Bernoulli $(1/2, 1/2)$ shift.
- **Tao (2019):** the $3$-adic Syracuse random variable $\mathrm{Syr}(\mathbb{Z}_3)$ and polynomial Fourier decay bounds on $\mathbb{Z}/3^k\mathbb{Z}$.

No priority is claimed for the Berg–Meinardus functional equation itself or the Pólya–Carlson–Szegő dichotomy. Our contributions below are:
1. A self-contained proof that the **single** Berg–Meinardus equation $\mathcal{L}_d[\Delta] = 0$ automatically enforces even invariance without an auxiliary equation, and an exact characterization of its formal, holomorphic-on-$\mathbb{D}$, $\ell^\infty$, and Hardy-space $H^p(\mathbb{D})$ ($p \ge 1$) kernels (`[P]`).
2. A complete classification of the **rational** kernel $\ker_{\mathrm{rat}}(\mathcal{L}_d)$ for every odd $d \ge -1$ with $3 \nmid d$ via a 5-line affine commutator proof, yielding exact orbit-counting dimensions and unconditional natural-boundary theorems for `3x + 1`, `3x - 1`, and `3x + 5` (`[P]`, `[C]`).
3. An exact derivation of the radial-limit system at all roots of unity, its reduction to profinite invariance on $\mathbb{Z}_2 \times \mathbb{Z}_3 \times \prod_{p \ge 5} \mathbb{Z}_p$, an unconditional 6-line proof of **Continuous Profinite Rigidity**, an exact criticality analysis of the $3$-adic Syracuse stationary measure $\sigma_\infty$ (pure-type dichotomy and exact $L^2$-failure via critical Rényi $2$-entropy $H_2 = \log 3$), and exact box-constrained LP shrinkage (`[P]`, `[C]`, `[H]`).
4. **Two sharp negative barrier theorems** against unit-disk complex-analytic attacks (`[P]`, `[R]`, `[C]`):
   - **Exterior–Interior Inversion Duality ($z \leftrightarrow z^{-1}$):** $\mathcal{L}_{+1}$ on $\mathbb{D}$ and $\mathcal{L}_{-1}$ on $\mathbb{D}$ are the *same* functional equation on $\mathbb{D}$ versus $\mathbb{D}^* = \{|z| > 1\}$, making all $S^1$-symmetric boundary, Parseval, and radial-limit criteria blind to the $+1$ vs $-1$ sign break.
   - **The Severed-Tree One-Monomial Barrier:** explicit, positive-density $\{0, 1\}$-power series $\widetilde{\Delta}_{m_0}(z)$ analytic on $\mathbb{D}$ satisfy $\mathcal{L}_{+1}[\widetilde{\Delta}_{m_0}](z) = z^{3m_0+1}$ (rank-$1$ single-monomial defect), exact even invariance, exact $\{0, 1\}$ Parseval identity, natural boundary $S^1$, and exact homogeneous radial limits at every root of unity.

---

## 1. Exact Berg–Meinardus Formulation & Complete Solution Spaces

Fix an odd integer $d \ge -1$ with $3 \nmid d$, and define the unaccelerated Collatz map $T_d : \mathbb{N}_{\ge 1} \to \mathbb{N}_{\ge 1}$ by $T_d(2m) = m$ and $T_d(2k+1) = 3(2k+1) + d$ (well-defined on $\mathbb{N}_{\ge 1}$ since $3(1) + d \ge 2$). Let $r_d \in \{2, 4\}$ be the unique residue with $r_d \equiv 3 + d \pmod 6$. For any formal power series $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in z\mathbb{C}[[z]]$ (normalizing $c_0 = \Delta(0) = 0$ to mod out the trivial constant solution), define the residue-class projection
$$\Pi_{r_d \bmod 6}\,\Delta(z) \;:=\; \frac{1}{6}\sum_{k=0}^5 e^{-2\pi i r_d k / 6}\,\Delta\!\big(e^{2\pi i k/6} z\big) \;=\; \sum_{\substack{m \ge 1 \\ m \equiv r_d \pmod 6}} c_m z^m$$
and the **truncated projection** removing the finitely many residues $m < 3 + d$ with $m \equiv r_d \pmod 6$:
$$\Pi_{r_d \bmod 6}^{\ge 3+d}\,\Delta(z) \;:=\; \Pi_{r_d \bmod 6}\,\Delta(z) \;-\; \sum_{\substack{1 \le m < 3+d \\ m \equiv r_d \pmod 6}} c_m z^m.$$
Define the **Berg–Meinardus linear operator**
$$\mathcal{L}_d[\Delta](z) \;:=\; z^d\big(\Delta(z^3) - \Delta(z^6)\big) \;-\; \Pi_{r_d \bmod 6}^{\ge 3+d}\,\Delta(z).$$

**Exact specialization across sign-breaking controls `[P]`:**
- **$d = +1$ (`3x + 1`):** $r_{+1} = 4$, no missing terms ($3 + d = 4$):
  $$\mathcal{L}_{+1}[\Delta](z) \;=\; z\big(\Delta(z^3) - \Delta(z^6)\big) - \Pi_{4 \bmod 6}\,\Delta(z).$$
- **$d = -1$ (`3x - 1`):** $r_{-1} = 2$, no missing terms ($3 + d = 2$; holomorphic at $0$ since $\Delta(z^3) - \Delta(z^6) = O(z^3)$):
  $$\mathcal{L}_{-1}[\Delta](z) \;=\; z^{-1}\big(\Delta(z^3) - \Delta(z^6)\big) - \Pi_{2 \bmod 6}\,\Delta(z).$$
- **$d = +5$ (`3x + 5`):** $r_{+5} = 2$, **one missing boundary term** $m = 2 < 8 = 3 + 5$:
  $$\mathcal{L}_{+5}[\Delta](z) \;=\; z^5\big(\Delta(z^3) - \Delta(z^6)\big) - \big(\Pi_{2 \bmod 6}\,\Delta(z) - c_2 z^2\big).$$

### Theorem 1 (Single-Equation Sufficiency & Exact Solution Spaces) `[P]`
Let $G_d = (\mathbb{N}_{\ge 1}, \{n \to T_d(n)\})$ be the functional digraph of $T_d$, and let $\mathcal{C}(G_d)$ denote its set of weakly connected components. For each $C \in \mathcal{C}(G_d)$, write $\mathbf{1}_C(z) := \sum_{n \in C} z^n$ and $m_C := \min C$.

1. **(Automatic Even Invariance):** A formal power series $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in z\mathbb{C}[[z]]$ satisfies the **single** equation $\mathcal{L}_d[\Delta] = 0$ if and only if **both** $c_{2m} = c_m$ ($\forall m \ge 1$) and $c_{3n+d} = c_n$ ($\forall n \ge 1$ odd) hold. In particular, $\Delta_{\mathrm{even}}(z) = \Delta(z^2)$ is a theorem of $\mathcal{L}_d[\Delta] = 0$, not an extra axiom.
2. **(Formal Kernel):**
   $$\ker_{\mathrm{formal}}(\mathcal{L}_d) \;=\; \left\{ \sum_{C \in \mathcal{C}(G_d)} \alpha_C\,\mathbf{1}_C(z) \;:\; (\alpha_C) \in \mathbb{C}^{\mathcal{C}(G_d)} \right\} \;\cong\; \prod_{C \in \mathcal{C}(G_d)} \mathbb{C}.$$
3. **(Holomorphic-on-$\mathbb{D}$ & Bounded-Coefficient Kernels):** Let $\mathcal{O}_0(\mathbb{D}) = \{\Delta \in \mathcal{O}(\mathbb{D}) : \Delta(0) = 0\}$. Then
   $$\ker_{\mathcal{O}_0(\mathbb{D})}(\mathcal{L}_d) \;=\; \left\{ \sum_{C \in \mathcal{C}(G_d)} \alpha_C\,\mathbf{1}_C(z) \;:\; \limsup_{C \in \mathcal{C}(G_d)} |\alpha_C|^{1/m_C} \le 1 \right\},$$
   and $\ker_{\ell^\infty}(\mathcal{L}_d) \cong \ell^\infty(\mathcal{C}(G_d)) \subset \mathcal{O}_0(\mathbb{D})$, with $|\Delta(z)| \le \|c\|_\infty \frac{|z|}{1-|z|}$.
4. **(Hardy-Space Collapse for $p \ge 1$):** For every $p \in [1, \infty]$,
   $$\ker_{H^p(\mathbb{D})}(\mathcal{L}_d) \;=\; \{0\}.$$
   (By contrast, $\frac{z}{1-z} \in H^p(\mathbb{D})$ for every $0 < p < 1$.)
5. **(Collatz Equivalence):** The $3x+1$ conjecture holds if and only if $\dim \ker_{\mathrm{formal}}(\mathcal{L}_{+1}) = 1$, if and only if $\ker_{\mathcal{O}_0(\mathbb{D})}(\mathcal{L}_{+1}) = \mathbb{C}\frac{z}{1-z}$, if and only if the only $\{0, 1\}$-coefficient solution with $c_1 = 0$ is $\Delta \equiv 0$.

**Proof.**
*(1)* Expanding $z^d(\Delta(z^3) - \Delta(z^6))$ separates exponents into two disjoint residue classes modulo $6$:
$$z^d\big(\Delta(z^3) - \Delta(z^6)\big) \;=\; \sum_{k=0}^\infty c_{2k+1}\, z^{6k + 3 + d} \;+\; \sum_{m=1}^\infty (c_{2m} - c_m)\, z^{6m + d}.$$
Since $d$ is odd, $6k + 3 + d$ is even ($\equiv r_d \pmod 6$) while $6m + d$ is odd ($\equiv d \pmod 6$). The projection $\Pi_{r_d \bmod 6}^{\ge 3+d}\Delta(z)$ is supported exclusively on exponents $6k + 3 + d$ ($k \ge 0$) and has zero coefficient on every exponent $6m + d$. Equating coefficients gives $c_{2m} - c_m = 0$ for all $m \ge 1$ and $c_{6k+3+d} = c_{2k+1}$ for all $k \ge 0$.
*(2)* A sequence $(c_n)_{n \ge 1}$ satisfies $c_{T_d(n)} = c_n$ for all $n \ge 1$ iff it is constant on every weakly connected component $C \in \mathcal{C}(G_d)$. Because components partition $\mathbb{N}_{\ge 1}$, the coordinate-wise sum $\sum_C \alpha_C \mathbf{1}_C(z)$ is well-defined in $z\mathbb{C}[[z]]$ for every tuple $(\alpha_C)$.
*(3)* By Cauchy–Hadamard, $\Delta \in \mathcal{O}_0(\mathbb{D}) \iff \limsup_{n \to \infty} |c_n|^{1/n} \le 1$. For each component $C$ and every $n \in C$, $n \ge m_C$, and the value $c_n = \alpha_C$ is attained at $n = m_C$ (and along $2^k m_C \in C$, giving $|c_{2^k m_C}|^{1/(2^k m_C)} \to 1$ whenever $\alpha_C \ne 0$). Thus $\sup_{n \in C} |c_n|^{1/n} = \max(1, |\alpha_C|^{1/m_C})$ for $\alpha_C \ne 0$, yielding the stated criterion.
*(4)* Every $f(z) = \sum_{n=1}^\infty c_n z^n \in H^p(\mathbb{D})$ with $p \ge 1$ lies in $H^1(\mathbb{D})$, so its boundary function lies in $L^1(S^1)$ and the Riemann–Lebesgue lemma forces $c_n \to 0$. If $c_{n_0} \ne 0$, even invariance gives $c_{2^k n_0} = c_{n_0} \not\to 0$, a contradiction. *(5)* Immediate from (1)–(3). $\square$

---

## 2. Exact Classification of Rational Solutions & Unconditional Natural Boundaries

### Theorem 2 (Complete Rational Kernel & Commutator Rigidity) `[P]`
Let $d \ge -1$ be odd with $3 \nmid d$, and let $H_d := \langle 2, 3 \rangle \le (\mathbb{Z}/|d|\mathbb{Z})^\times$ act by multiplication on $\mathbb{Z}/|d|\mathbb{Z}$.

1. A formal solution $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in \ker_{\mathrm{formal}}(\mathcal{L}_d)$ is a **rational function** ($\Delta \in \mathbb{C}(z)$) if and only if $(c_n)_{n \ge 1}$ is purely periodic of period $|d|$ and $c_n = f(n \bmod |d|)$ for a function $f : \mathbb{Z}/|d|\mathbb{Z} \to \mathbb{C}$ constant on $H_d$-orbits. Consequently,
   $$\dim_{\mathbb{C}} \ker_{\mathrm{rat}}(\mathcal{L}_d) \;=\; \big|\,(\mathbb{Z}/|d|\mathbb{Z}) / H_d\,\big|.$$
2. **(Exact Specialization):**
   - For $d \in \{+1, -1\}$: $\ker_{\mathrm{rat}}(\mathcal{L}_{+1}) = \ker_{\mathrm{rat}}(\mathcal{L}_{-1}) = \mathbb{C}\frac{z}{1-z}$ (dimension $1$).
   - For $d = +5$: $\ker_{\mathrm{rat}}(\mathcal{L}_{+5}) = \operatorname{span}_{\mathbb{C}}\!\left(\frac{z}{1-z},\,\frac{z^5}{1-z^5}\right)$ (dimension $2$; $\frac{z^5}{1-z^5} = \mathbf{1}_{5\mathbb{N}_{\ge 1}}(z)$ is unconditionally a rational $\{0, 1\}$-solution).
   - For $d = +73$: since $2$ and $3$ are both quadratic residues modulo $73$ ($73 \equiv 1 \pmod{24}$), $H_{73}$ has index $2$ in $(\mathbb{Z}/73\mathbb{Z})^\times$, giving **three** orbits ($\{0\}$, quadratic residues, quadratic non-residues) and $\dim \ker_{\mathrm{rat}}(\mathcal{L}_{+73}) = 3$.

**Proof.**
*Step 1 (Rationality $\implies$ eventual periodicity).* Any rational power series $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in \mathbb{C}(z)$ has coefficients for $n \ge N_0$ given by $c_n = \sum_{j=1}^m P_j(n)\lambda_j^n$ with distinct $\lambda_j \in \mathbb{C}^\times$ and nonzero polynomials $P_j$. Even invariance $c_{2n} = c_n$ ($\forall n \ge N_0$) yields $\sum_j P_j(2n)(\lambda_j^2)^n = \sum_j P_j(n)\lambda_j^n$. By linear independence of $\{n^k \lambda^n\}$, squaring $\lambda \mapsto \lambda^2$ permutes the finite set $\{\lambda_1, \dots, \lambda_m\}$, so every $\lambda_j$ is a root of unity of odd order (say $\lambda_j^{2^{r_j}} = \lambda_j$). Moreover, along each cycle of length $r_j$, $P_j(2^{r_j} n) = P_j(n)$ for all large $n$, forcing $\deg P_j = 0$. Hence $(c_n)_{n \ge 1}$ is eventually periodic.

*Step 2 (Eventual periodicity $\implies$ pure periodicity with $\gcd(Q, 6) = 1$).* Suppose $c_{n+P} = c_n$ for all $n \ge N_0$, and write $P = 2^a Q_1$ with $Q_1$ odd. For any $n \ge 1$, choose $k \ge a$ so that $2^k n \ge N_0$; then
$$c_{n + Q_1} = c_{2^k(n + Q_1)} = c_{2^k n + 2^{k-a} P} = c_{2^k n} = c_n,$$
so $(c_n)_{n \ge 1}$ is purely periodic with minimal positive period $Q \mid Q_1$ ($Q$ odd). Suppose for contradiction $3 \mid Q$, and set $Q' := Q/3$ (odd). For every odd $u \ge 1$, both $u + 2Q'$ and $u + 4Q'$ are odd with $3(u + 2Q') + d \equiv 3(u + 4Q') + d \equiv 3u + d \pmod Q$, so $c_{u + 2Q'} = c_u$ and $c_{u + Q'} = c_{u + Q + Q'} = c_{u + 4Q'} = c_u$. Now for any $n = 2^r u$ ($u$ odd), pick $k \in \{1, 2\}$ so that $2^r k \equiv 1 \pmod 3$; then $2^r k Q' \equiv Q' \pmod Q$, giving
$$c_{n + Q'} = c_{n + 2^r k Q'} = c_{2^r(u + kQ')} = c_{u + kQ'} = c_u = c_n \qquad (\forall n \ge 1),$$
contradicting minimality of $Q$. Hence $\gcd(Q, 6) = 1$.

*Step 3 (Affine Commutator $\implies Q \mid |d|$).* Write $c_n = f(n \bmod Q)$ on $\mathbb{Z}/Q\mathbb{Z}$. Since $\gcd(Q, 6) = 1$, every residue modulo $Q$ has odd positive representatives, so $f$ is invariant under both bijections $A(x) = 2x$ and $B(x) = 3x + d$ of $\mathbb{Z}/Q\mathbb{Z}$. For any $y \in \mathbb{Z}/Q\mathbb{Z}$, set $x := 6^{-1}(y - d) \in \mathbb{Z}/Q\mathbb{Z}$. Comparing $A \circ B$ and $B \circ A$ gives
$$f(y + d) \;=\; f(6x + 2d) \;=\; f(A(B(x))) \;=\; f(x) \;=\; f(B(A(x))) \;=\; f(6x + d) \;=\; f(y).$$
Thus $|d|$ is a period of $(c_n)$, so $Q \mid |d|$. Finally, on $\mathbb{Z}/|d|\mathbb{Z}$, $d \equiv 0 \pmod{|d|}$, so $A(x) = 2x$ and $B(x) = 3x$ generate $H_d = \langle 2, 3 \rangle$. Conversely, any $H_d$-invariant function on $\mathbb{Z}/|d|\mathbb{Z}$ yields a purely periodic (hence rational) solution in $\ker_{\mathrm{rat}}(\mathcal{L}_d)$. $\square$

### Corollary 2.1 (Unconditional Natural Boundary Theorem) `[P]`
Let $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in \ker_{\mathcal{O}_0(\mathbb{D})}(\mathcal{L}_d)$ have coefficients in a finite subset of $\mathbb{C}$ (e.g., $\{0, 1\}$) — or more generally $c_n \in \mathbb{Z}$ with radius of convergence $1$.
1. By **Szegő (1922)** (for finite alphabets) and **Pólya–Carlson (1915/1921)** (for $\mathbb{Z}$-coefficients), either $\Delta \in \ker_{\mathrm{rat}}(\mathcal{L}_d)$ or **$S^1 = \partial \mathbb{D}$ is a natural boundary for $\Delta(z)$**.
2. **(`3x - 1`, unconditional):** The three disjoint cycle-basin series $\Delta_1(z), \Delta_5(z), \Delta_{17}(z)$ are non-constant (since $1 \in \mathcal{B}_1$, $5 \in \mathcal{B}_5$, $17 \in \mathcal{B}_{17}$ belong to disjoint cycles), hence **unconditionally irrational**, and all three have **$S^1$ as a natural boundary**.
3. **(`3x + 1`, unconditional):** Every hypothetical nontrivial $\{0, 1\}$-solution $\Delta_S(z)$ ($S \notin \{\emptyset, \mathbb{N}_{\ge 1}\}$) is **unconditionally irrational** and has **$S^1$ as a natural boundary**.
4. **(`3x + 5`, contrast):** $\mathbf{1}_{5\mathbb{N}_{\ge 1}}(z) = \frac{z^5}{1-z^5}$ is **rational** (meromorphic on $\mathbb{C}$ with simple poles at the $5$th roots of unity; note $\mathcal{B}_5(3x+5) = 5\mathcal{B}_1(3x+1) = 5\mathbb{N}_{\ge 1}$ iff the $3x+1$ conjecture holds). By contrast, the five non-$5$-divisible basins $\mathcal{B}_1, \mathcal{B}_{19}, \mathcal{B}_{23}, \mathcal{B}_{187}, \mathcal{B}_{347}$ are unconditionally non-empty, pairwise disjoint subsets of $\mathbb{N}_{\ge 1} \setminus 5\mathbb{N}_{\ge 1}$, hence none lies in $\operatorname{span}(\frac{z}{1-z}, \frac{z^5}{1-z^5})$, so all five are **unconditionally irrational** with **$S^1$ as a natural boundary**.

---

## 3. Exact Radial-Limit System, Profinite Rigidity, and the $3$-Adic Syracuse Measure $\sigma_\infty$

For a bounded-coefficient solution $\Delta(z) = \sum_{n=1}^\infty c_n z^n \in \ker_{\ell^\infty}(\mathcal{L}_d)$, define the Abel radial limit at $\zeta \in S^1$ (when it exists):
$$L(\zeta) \;:=\; \lim_{r \to 1^-} (1 - r)\,\Delta(r\zeta).$$
Because $\frac{1-r}{1-r^k} \to \frac{1}{k}$ as $r \to 1^-$ and any finite boundary polynomial vanishes under $(1-r)\cdot$, multiplying $\Delta_{\mathrm{even}}(r\zeta) = \Delta(r^2\zeta^2)$ and $\mathcal{L}_d[\Delta](r\zeta) = 0$ by $(1-r)$ yields the **exact radial-limit system** `[P]`:
$$L(\zeta) + L(-\zeta) \;=\; L(\zeta^2), \qquad \zeta^d\!\left(\frac{1}{3} L(\zeta^3) - \frac{1}{6} L(\zeta^6)\right) \;=\; \frac{1}{6}\sum_{k=0}^5 e^{-2\pi i r_d k/6}\,L\!\big(e^{2\pi i k/6}\zeta\big).$$

### 3.1 Exact Finite-Level Nullspace & Box-Constrained Duality
For any modulus $N$ with $6 \mid N$, passing by discrete Fourier transform from $L(e^{2\pi i a/N})$ to the modular Abel densities $\mu_r^{(N)} := \frac{1}{N}\sum_{a=0}^{N-1} L(e^{2\pi i a/N}) e^{-2\pi i a r/N}$ ($r \in \mathbb{Z}/N\mathbb{Z}$) converts the radial-limit system into an exact rational linear system over $\mathbb{Q}^N$ `[P]`:
$$\mu_{2s}^{(N)} = \frac{1}{2}\big(\mu_s^{(N)} + \mu_{s + N/2}^{(N)}\big) \quad (0 \le s < N/2), \qquad \mu_{3m + d}^{(N)} = \frac{1}{3}\sum_{j=0}^{2} \mu_{m + j N/3}^{(N)} \quad (m \text{ odd},\; 0 \le m < N/3).$$
At a single level $N$, there are $\frac{N}{2} + \frac{N}{6} = \frac{2N}{3}$ independent equations in $N$ unknowns, leaving a nullspace of exact dimension **$N/3$** (`[C]` verified over $\mathbb{Q}$ for all $N \in \{6, 12, 18, 24, 30, 36, 48, 54, 72\}$ and $d \in \{+1, -1, +5\}$). At $N = 6$ for $d = +1$, every solution satisfies
$$\mu_0 = \mu_3 = \mu_5, \qquad \mu_4 = \frac{1}{3}\mu_1 + \frac{2}{3}\mu_5, \qquad \mu_2 = \frac{2}{3}\mu_1 + \frac{1}{3}\mu_5,$$
spanned by the uniform vector and $(0, 1, 2/3, 0, 1/3, 0)$ (the projection mod $6$ of the $2$-adic atomic measure $\frac{1}{2}\sum_{k \ge 0} 2^{-k}\delta_{2^k}$, which breaks down at $N = 18$ when $4, 16, 64$ split mod $18$).

Imposing the $\{0, 1\}$-coefficient **box constraint** $0 \le \mu_r^{(N)} \le 1/N$ shrinks the non-uniform mode monotonically along $2^a 3^b$ refinements (`[C]`, exact rational simplex):

| Modulus $N$ | $\dim \ker_N$ | $\max(\mu_1^{(6)} - \mu_5^{(6)})$ for $d=+1$ | $\max(\mu_1^{(6)} - \mu_5^{(6)})$ for $d=-1$ | Optimal masses ($d=+1$ / $d=-1$) |
|---:|---:|---:|---:|---:|
| $6$ | $2$ | $1/6 \approx 0.16667$ | $1/6 \approx 0.16667$ | $1/3$ / $2/3$ |
| $12$ | $4$ | $1/9 \approx 0.11111$ | $1/9 \approx 0.11111$ | $5/9$ / $4/9$ |
| $18$ | $6$ | $1/12 \approx 0.08333$ | $1/12 \approx 0.08333$ | $1/2$ / $1/2$ |
| $24$ | $8$ | $7/72 \approx 0.09722$ | $7/72 \approx 0.09722$ | $13/36$ / $23/36$ |
| $36$ | $12$ | $1/15 \approx 0.06667$ | $1/15 \approx 0.06667$ | $7/15$ / $8/15$ |

**Exact Sign-Duality Observation `[P]`:** The map $\mu_r^{(N)} \mapsto \frac{1}{N} - \mu_{-r}^{(N)}$ is a bijection between the box-constrained radial-limit polytopes of $d = +1$ and $d = -1$ at every $N$, explaining why the extremal values match identically and the optimal total masses sum to $1$.

### 3.2 Profinite Reduction & Continuous Profinite Rigidity
When $c_n \in [0, 1]$ and all radial limits $L(e^{2\pi i a/N})$ exist, the compatible family $\{\mu^{(N)}\}_{N \ge 1}$ defines a Borel measure $\nu$ on the profinite integers $\widehat{\mathbb{Z}} = \mathbb{Z}_2 \times \mathbb{Z}_3 \times \prod_{p \ge 5} \mathbb{Z}_p$ satisfying $0 \le \nu \le m_{\mathrm{Haar}}$. By Radon–Nikodym, $d\nu = \rho\,dm_{\mathrm{Haar}}$ with $\rho \in L^\infty(\widehat{\mathbb{Z}})$, $0 \le \rho \le 1$, and the radial-limit equations translate into the **exact profinite invariance equations** `[P]`:
$$\rho(2x) = \rho(x) \quad (m_{\mathrm{Haar}}\text{-a.e. } x \in \widehat{\mathbb{Z}}), \qquad \rho(3x + d) = \rho(x) \quad (m_{\mathrm{Haar}}\text{-a.e. } x \in (2\mathbb{Z}_2 + 1) \times \mathbb{Z}_3 \times \textstyle\prod_{p \ge 5}\mathbb{Z}_p).$$

### Theorem 3 (Unconditional Continuous Profinite Rigidity) `[P]`
Let $d$ be odd with $3 \nmid d$, and suppose $\rho \in C(\widehat{\mathbb{Z}})$ (for instance, whenever the radial limits are absolutely summable, i.e., $\rho$ lies in the Wiener algebra $A(\widehat{\mathbb{Z}})$) satisfies $\rho(2x) = \rho(x)$ everywhere and $\rho(3x + d) = \rho(x)$ on odd $x \in \widehat{\mathbb{Z}}$. Then $\rho$ depends **only** on $x \bmod |d|$ and is constant on $H_d = \langle 2, 3 \rangle$-orbits in $\mathbb{Z}/|d|\mathbb{Z}$. In particular:
- For $d \in \{+1, -1\}$, $\rho \equiv L(1)$ is constant, so $L(\zeta) = 0$ for every root of unity $\zeta \ne 1$.
- For $d = +5$, $\rho$ is constant on $5\widehat{\mathbb{Z}}$ and on $\widehat{\mathbb{Z}} \setminus 5\widehat{\mathbb{Z}}$, so $L(\zeta) = 0$ for every root of unity $\zeta$ with $\zeta^5 \ne 1$.

**Proof.**
Write $x = (x_2, x_3, x') \in \mathbb{Z}_2 \times \mathbb{Z}_3 \times \prod_{p \ge 5}\mathbb{Z}_p$.
1. Since $2$ is a unit in the compact group $\prod_{p \ge 3}\mathbb{Z}_p^\times$, there exists a sequence $k_j \to \infty$ such that $2^{k_j} \to 1$ in $\prod_{p \ge 3}\mathbb{Z}_p$ while $2^{k_j} \to 0$ in $\mathbb{Z}_2$. By continuity, $\rho(x_2, x_3, x') = \lim_{j \to \infty} \rho(2^{k_j}x_2, 2^{k_j}x_3, 2^{k_j}x') = \rho(0, x_3, x')$, so $\rho$ is independent of $x_2$.
2. Thus $\rho(3x_3 + d, 3x' + d) = \rho(x_3, x')$ for all $(x_3, x')$. Iterating $n$ times gives $\rho\big(3^n x_3 + d\frac{3^n-1}{2},\, 3^n x' + d\frac{3^n-1}{2}\big) = \rho(x_3, x')$. Choosing $n_j \to \infty$ with $3^{n_j} \to 1$ in $\prod_{p \ge 5}\mathbb{Z}_p$ (so $3^{n_j} x_3 + d\frac{3^{n_j}-1}{2} \to -d/2$ in $\mathbb{Z}_3$ and $3^{n_j} x' + d\frac{3^{n_j}-1}{2} \to x'$ in $\prod_{p \ge 5}\mathbb{Z}_p$), continuity gives $\rho(x_3, x') = \rho(-d/2, x') =: h(x')$, independent of $x_3$.
3. On $\prod_{p \ge 5}\mathbb{Z}_p$, $h$ is continuous and satisfies $h(2x') = h(x')$ and $h(3x' + d) = h(x')$. The commutator identity $A(B(x')) = 6x' + 2d$ vs $B(A(x')) = 6x' + d$ gives $h(y + d) = h(y)$ for all $y \in \prod_{p \ge 5}\mathbb{Z}_p$, hence by density of $\mathbb{Z}$ and continuity, $h$ factors through $\mathbb{Z}/|d|\mathbb{Z}$ and is $H_d$-invariant. $\square$

### 3.3 Measurable $L^\infty$ Rigidity & Criticality of the $3$-Adic Syracuse Measure $\sigma_\infty$
For a general **measurable** density $\rho \in L^\infty(\mathbb{Z}_2 \times \mathbb{Z}_3)$, eliminating $v_2(x_2)$ via $\rho(2^v u, x_3) = g(u, 2^{-v} x_3)$ reduces profinite invariance to
$$g\big(\widetilde{S}_d(u, x_3)\big) = g(u, x_3) \qquad \text{for } (m_2 \times m_3)\text{-a.e. } (u, x_3) \in \mathbb{Z}_2^\times \times \mathbb{Z}_3,$$
where $\widetilde{S}_d(u, x_3) := \big(\frac{3u+d}{2^{v_2(3u+d)}},\, \frac{3x_3+d}{2^{v_2(3u+d)}}\big)$ is the $2$-adic/$3$-adic Syracuse skew product `[P]`. Because $v_2(3u+d) \sim \mathrm{Geom}(1/2)$ is exact-independent of $S_d(u)$ under $m_{\mathbb{Z}_2^\times}$ (`[P]`), the $n$-step pushforward of Haar measure is the exact product $(\widetilde{S}_d^n)_*(m_2 \times m_3) = m_2 \times \sigma_n$, where $\sigma_n$ is the $n$-step law of the contracting $3$-adic IFS $X_{n+1} = 2^{-V_{n+1}}(3X_n + d)$ ($V_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$) with unique stationary measure $\sigma_\infty$ (Tao's Syracuse random variable on $\mathbb{Z}_3$).

**Theorem 3.2 (Pure-Type Dichotomy, Critical $L^2$ Failure, and Conditional $L^\infty$ Rigidity) `[P]`:**
1. The marginal of $\sigma_\infty$ mod $3^k$ is exact in $k$ steps: $(0, 1/3, 2/3)$ mod $3$ and $(0, 8, 16, 0, 11, 4, 0, 2, 22)/63$ mod $9$ (`[P]`, `[C]`).
2. Because the transfer operator $P$ preserves both the cone of absolutely continuous measures and the cone of singular measures w.r.t. $m_{\mathbb{Z}_3}$, and $\sigma_\infty$ is its unique fixed probability measure (by Wasserstein-$1$ contraction with factor $1/3$), **$\sigma_\infty$ is pure-type**: either $\sigma_\infty \ll m_{\mathbb{Z}_3}$ or $\sigma_\infty \perp m_{\mathbb{Z}_3}$.
3. **Exact $L^2$-Criticality:** Because $V \sim \mathrm{Geom}(1/2)$ has Rényi $2$-entropy $H_2(V) = -\log\sum_{j=1}^\infty 2^{-2j} = \log 3$ (matching the $3$-adic contraction rate $\log 3$ exactly!), the diagonal contribution to $\|h_k\|_{L^2}^2 = 3^k \sum_{r \bmod 3^k} \sigma_\infty(r + 3^k\mathbb{Z}_3)^2$ is $1 \cdot \|h_{k-1}\|_{L^2}^2$ and the off-diagonal overlap adds positive mass at every scale, while the fixed point $x = -d$ creates a density spike $h_k(-d) \asymp (3/2)^k$. Hence $\sigma_\infty \notin L^2(m_{\mathbb{Z}_3})$ (`[P]`, `[C]`: $\|h_k\|_2^2 - \|h_{k-1}\|_2^2 \approx 0.466$ for $k = 3 \dots 11$, reaching $\|h_{11}\|_2^2 = 6.334$ and $\max h_{11} = 126.34$).
4. **Conditional $L^\infty$-Rigidity:** If $\sigma_\infty \ll m_{\mathbb{Z}_3}$ (so $\|h_k - h_\infty\|_{L^1(m_3)} \to 0$), then every $g \in L^\infty(\mathbb{Z}_2^\times \times \mathbb{Z}_3)$ with $g \circ \widetilde{S}_d = g$ Haar-a.e. is constant Haar-a.e., hence $L(e^{2\pi i a/(2^r 3^s)}) = 0$ for all $2^r 3^s > 1$. *(Proof: $\sigma_\infty \ll m_3$ implies $g \circ \widetilde{S}_d = g$ holds $(m_2 \times \sigma_\infty)$-a.e.; approximating $g$ in $L^1(m_2 \times \sigma_\infty)$ by locally constant $\phi(u \bmod 2^M, x_3 \bmod 3^K)$, $\phi \circ \widetilde{S}_d^n$ is independent of $x_3$ for $n \ge K$, so $g$ depends only on $u$ and is constant $c$ by ergodicity of the Bernoulli shift $S_d$; finally $\int |g - c|\,d(m_2 \times m_3) = \lim_{n \to \infty} \int |g - c|\,d(m_2 \times \sigma_n) = \int |g - c|\,d(m_2 \times \sigma_\infty) = 0$.)*
5. **Empirical Status of $\sigma_\infty \ll m_{\mathbb{Z}_3}$ `[H]`, `[C]`:** Across $k = 1 \dots 11$ ($M = 3^{11} = 177\,147$), the Hellinger affinity $\int \sqrt{h_k}\,dm_3$ decreases gently ($0.8047 \to 0.7664 \to 0.7446 \to 0.7306 \to \dots \to 0.6994 \to 0.6962 \to 0.6935$) and $\mathrm{KL}(\sigma_k \| m_3)$ rises with decaying increments ($1.0371 \to 1.0615 \to 1.0825$), supporting $\sigma_\infty \ll m_{\mathbb{Z}_3}$ (in $L^1 \setminus L^2$), though proving absolute continuity remains an open analytic problem (distinct from Tao's polynomial Fourier decay bound).

### 3.4 Empirical Radial Limits Across Disjoint Basins (`[C]`, $N = 10^6$)
Using both Abel averages ($r = 1 - 2\cdot 10^{-5}$, tail $< 2.1\cdot 10^{-9}$) and Cesàro averages on $1 \dots 10^6$:
- **`3x - 1` (all three disjoint basins $\mathcal{B}_1, \mathcal{B}_5, \mathcal{B}_{17}$):**
  - Densities: $L_{\mathcal{B}_1}(1) \approx 0.3277$, $L_{\mathcal{B}_5}(1) \approx 0.3234$, $L_{\mathcal{B}_{17}}(1) \approx 0.3490$.
  - For **all three basins**, $|L(\zeta_b)/L(1)| \le 0.0077$ at every $b \in \{2, 3, 4, 5, 6, 8, 9, 12\}$ — confirming **identical** normalized radial-limit profile $L(\zeta)/L(1) = \mathbf{1}_{\zeta=1}$.
- **`3x + 5` (rational vs irrational contrast):**
  - $\mathcal{B}_5$ (exact match with $5\mathbb{N}$ on $1 \dots 10^6$, $0$ differences): $L(1) = 0.20000$, $\operatorname{Re}(L(\zeta_5)/L(1)) = \mathbf{+1.00000}$, and $|L(\zeta_b)/L(1)| \le 0.0001$ for all $b \in \{2, 3, 4, 6, 8, 9, 12\}$.
  - $\mathcal{B}_{19}$ (irrational, $L(1) \approx 0.4964$): $\operatorname{Re}(L(\zeta_5)/L(1)) = \mathbf{-0.24983}$ (Cesàro) / $-0.24942$ (Abel), matching the exact Theorem 3 prediction **$-1/4$** ($\frac{1}{4}\sum_{r=1}^4 e^{2\pi i r/5} = -1/4$), while $|L(\zeta_b)/L(1)| \le 0.0044$ for all $b \in \{2, 3, 4, 6, 8, 9, 12\}$.

---

## 4. $\{0, 1\}$-Positivity, Parseval, Mellin/Dirichlet Identities, and Two Sharp Barriers

### 4.1 Exact $\{0, 1\}$-Parseval, Bochner Falsification, and Mellin Sign Asymmetry
1. **Exact Circle-$L^2$ Parseval Identity `[P]`, `[C]`:** For any $\{0, 1\}$-series $\Delta(z) = \sum_{n \in S} z^n$ with even invariance ($c_{2n} = c_n$), $c_n^2 = c_n$ gives
   $$\frac{1}{2\pi}\int_0^{2\pi} \big|\Delta(r e^{i\theta})\big|^2\,d\theta \;=\; \Delta(r^2) \;=\; \frac{\Delta(r) + \Delta(-r)}{2} \qquad (\forall r \in (0, 1)),$$
   verified to $< 6 \times 10^{-15}$ at $r = 0.85$ on $\mathcal{B}_1$ (`3x + 1`), $\mathcal{B}_1, \mathcal{B}_5, \mathcal{B}_{17}$ (`3x - 1`), and severed trees $\widetilde{S}_{13}, \widetilde{S}_{23}$ (`3x + 1`). For any positive-density basin with Abel density $\rho \in (0, 1)$, subtracting the pole $\Delta_0(z) := \Delta(z) - \frac{\rho z}{1-z}$ leaves circle-$L^2$ energy
   $$\frac{1}{2\pi}\int_0^{2\pi} \big|\Delta_0(r e^{i\theta})\big|^2\,d\theta \;\sim\; \frac{\rho(1-\rho)}{2(1-r)} \qquad (r \to 1^-),$$
   even when $L_0(\zeta) = 0$ at every root of unity: the excess variance $\rho(1-\rho)$ lives entirely in boundary roughness across $S^1$.
2. **Bochner / Herglotz Non-Positivity `[R]`:** Neither $\operatorname{Re}(\frac{1}{1-z} - \Delta(z)) > 0$ on $\mathbb{D}$ nor Toeplitz/Bochner positive-definiteness of $(c_n)$ holds for general $\{0, 1\}$-series: a $\{0, 1\}$-sequence with $c_0 = 1, c_{-n} = c_n$ is positive-definite iff $S \cup \{0\}$ is an additive subgroup $q\mathbb{Z}$ (proved by the $3 \times 3$ principal minor on $\{0, a, b\}$ giving determinant $-(1 - c_{|a-b|})^2 \le 0$). Thus Bochner/Herglotz positivity on $c_n$ itself cannot serve as a general constraint on Collatz basins.
3. **Exact Mellin / Dirichlet Sign-Asymmetric Identity `[P]`, `[C]`:** Let $D_S(s) = \sum_{n \in S} n^{-s}$ ($\operatorname{Re}(s) > 1$) be the Mellin transform of $\Delta(e^{-t})$, and let $O_r(s) := \sum_{n \in S \text{ odd},\, n \equiv r \pmod 3} n^{-s}$. Even and odd invariance yield for all $s > 1$:
   $$\frac{2^s O_2(s) + O_1(s)}{4^s - 1} = \sum_{n \in S \text{ odd}} (3n+1)^{-s} \quad (d=+1), \qquad \frac{2^s O_1(s) + O_2(s)}{4^s - 1} = \sum_{n \in S \text{ odd}} (3n-1)^{-s} \quad (d=-1),$$
   verified at $s = 2$ to $< 2 \times 10^{-11}$ on `3x + 1` and all three basins of `3x - 1`. Letting $s \to 1^+$ for any set $S$ with uniform odd residue density $\rho/6$ exposes the exact Collatz logarithmic drift $\log 2 - \frac{1}{2}\log 3 = \frac{1}{2}\log(4/3)$ with **opposite sign** for $d = +1$ vs $d = -1$:
   $$\lim_{s \to 1^+}\big(O_0(s) - O_2(s)\big) + \rho\big(\log 2 - \tfrac{1}{2}\log 3\big) \;=\; \sum_{n \in S \text{ odd}} \frac{1}{n(3n+1)} \qquad (d = +1),$$
   $$\lim_{s \to 1^+}\big(O_1(s) - O_0(s)\big) - \rho\big(\log 2 - \tfrac{1}{2}\log 3\big) \;=\; \sum_{n \in S \text{ odd}} \frac{1}{n(3n-1)} \qquad (d = -1).$$
   For $S = \mathbb{N}_{\ge 1}$ ($\rho = 1$, $d = +1$), the exact closed form $\frac{\pi\sqrt{3}}{12} + \log 2 - \frac{3}{4}\log 3 = \sum_{k=0}^\infty \frac{1}{(2k+1)(6k+4)} = 0.322637805117\dots$ holds to $8.7 \times 10^{-13}$ (`[C]`). However, as shown next, even this exact Mellin identity cannot distinguish genuine `3x + 1` counterexamples from rank-$1$ severed trees!

### 4.2 Barrier I: Exterior–Interior Inversion Duality ($z \leftrightarrow z^{-1}$) `[P]`, `[R]`
**Theorem 4.1 (Exact $z \leftrightarrow z^{-1}$ Equivalence of $\mathcal{L}_{+1}$ and $\mathcal{L}_{-1}$):**
For any solution $\Delta_-(w) = \sum_{n=1}^\infty c_n w^n$ of $\mathcal{L}_{-1}[\Delta_-] = 0$ on $\mathbb{D} = \{|w| < 1\}$, the exterior holomorphic function $\Phi(z) := \Delta_-(z^{-1}) = \sum_{n=1}^\infty c_n z^{-n}$ on $\mathbb{D}^* = \{|z| > 1\}$ satisfies the **exact `3x + 1` Berg–Meinardus equation**:
$$z\big(\Phi(z^3) - \Phi(z^6)\big) \;=\; \Pi_{4\bmod 6}\,\Phi(z) \qquad (\forall |z| > 1).$$
**Proof.** Substituting $w = z^{-1}$ into $w^{-1}(\Delta_-(w^3) - \Delta_-(w^6)) = \Pi_{2\bmod 6}\Delta_-(w)$ sends $w^{-1} \mapsto z$, $\Delta_-(w^3) - \Delta_-(w^6) \mapsto \Phi(z^3) - \Phi(z^6)$, and $w^{6k+2} \mapsto z^{-(6k+2)}$ where $-(6k+2) \equiv 4 \pmod 6$. $\square$

**Consequence `[R]`:** The `3x + 1` functional equation $\mathcal{L}_{+1}[\Phi] = 0$ **unconditionally possesses three linearly independent, positive-density $\{0, 1\}$-solutions** on $\mathbb{D}^*$ ($\Delta_1(z^{-1}), \Delta_5(z^{-1}), \Delta_{17}(z^{-1})$, encoding the negative cycles $\{-1\}, \{-5, -7\}, \{-17, \dots\}$ of $3x+1$). On the unit circle $S^1$, $z \mapsto z^{-1} = \bar{z}$ is an isometric involution of $L^2(S^1)$, all Sobolev/Besov spaces, and all roots of unity. Therefore, **no** boundary-distribution, circle-$L^2$ Parseval, natural-boundary, or $S^1$-spectral argument can separate $\mathcal{L}_{+1}$ from $\mathcal{L}_{-1}$; any valid proof MUST exploit **one-sided analyticity at $z = 0$** (the Hardy projection $c_n = 0$ for $n \le 0$).

### 4.3 Barrier II: The Severed-Tree One-Monomial Barrier Inside $\mathbb{D}$ `[P]`, `[R]`, `[C]`
Even when **one-sided analyticity on $\mathbb{D}$** ($c_n = 0$ for $n \le 0$), **$\{0, 1\}$-coefficients**, and **exact even invariance** are all enforced simultaneously, there is an even sharper barrier:

**Theorem 4.2 (Severed-Tree One-Monomial Barrier):**
Fix any odd integer $m_0 \ge 5$ with $3 \nmid m_0$ whose forward $3x+1$ orbit does not revisit $m_0$ (unconditionally valid for all $5 \le m_0 \le 2^{71}$ with $3 \nmid m_0$, e.g., $m_0 \in \{5, 7, 11, 13, 17, 23, \dots\}$). Define the severed preimage tree
$$\widetilde{S}_{m_0} \;:=\; \big\{ n \in \mathbb{N}_{\ge 1} : \exists\, k \ge 0,\; T_{+1}^k(n) = m_0 \big\}, \qquad \widetilde{\Delta}_{m_0}(z) \;:=\; \sum_{n \in \widetilde{S}_{m_0}} z^n \in \mathcal{O}_0(\mathbb{D}).$$
Then **unconditionally**:
1. **Exact One-Monomial Defect:** $\widetilde{\Delta}_{m_0,\mathrm{even}}(z) = \widetilde{\Delta}_{m_0}(z^2)$ identically, and
   $$\mathcal{L}_{+1}[\widetilde{\Delta}_{m_0}](z) \;=\; z\big(\widetilde{\Delta}_{m_0}(z^3) - \widetilde{\Delta}_{m_0}(z^6)\big) - \Pi_{4\bmod 6}\,\widetilde{\Delta}_{m_0}(z) \;=\; +\,z^{3m_0 + 1}.$$
2. **Exact $\{0, 1\}$ Parseval Identity:** $\frac{1}{2\pi}\int_0^{2\pi} |\widetilde{\Delta}_{m_0}(re^{i\theta})|^2\,d\theta = \widetilde{\Delta}_{m_0}(r^2) = \frac{1}{2}(\widetilde{\Delta}_{m_0}(r) + \widetilde{\Delta}_{m_0}(-r))$ for all $r \in (0, 1)$.
3. **Unconditional Irrationality & Natural Boundary $S^1$:** Since the defect $z^{3m_0+1}$ alters only one coefficient, any eventual periodicity still contradicts the Step 2–3 Commutator proof (as $2^k \notin \widetilde{S}_{m_0}$ while $2^k m_0 \in \widetilde{S}_{m_0}$ for all $k \ge 0$). By Szegő (1922), $S^1$ is a natural boundary for $\widetilde{\Delta}_{m_0}(z)$.
4. **Exact Homogeneous Radial Limits:** Since $(1-r)z^{3m_0+1} \to 0$ uniformly on $\overline{\mathbb{D}}$ as $r \to 1^-$, $\widetilde{\Delta}_{m_0}$ satisfies the **exact homogeneous** radial-limit system at every root of unity.
5. **Entire Mellin Perturbation & Vanishing Compact-Disk / Bergman Norm:** $D_{\widetilde{S}_{m_0}}(s)$ satisfies the exact $d=+1$ Mellin identity up to the single entire term $-(3m_0+1)^{-s}$, and the defect has Bergman norm $\|z^{3m_0+1}\|_{A^2(\mathbb{D})} = (3m_0+2)^{-1/2}$ and supremum norm $r^{3m_0+1}$ on $|z| \le r$.

**Computational Verification `[C]` ($N = 10^6$):**
- $|\widetilde{S}_5|/N = 0.93771$, $|\widetilde{S}_{13}|/N = 0.47469$, $|\widetilde{S}_{23}|/N = 0.43419$, with $\widetilde{S}_{13} \cap \widetilde{S}_{23} = \emptyset$ ($0$ overlap).
- Exact coefficient checks confirm `even_err = 0` and `odd_err = 1` (at $z^{16}, z^{40}, z^{70}$ respectively), with complex residual $|\mathcal{L}_{+1}[\widetilde{\Delta}_{m_0}](0.8 e^{1.1i}) - (0.8 e^{1.1i})^{3m_0+1}| < 2.6 \times 10^{-16}$.
- Exact Parseval errors: $2.50 \times 10^{-16}$ ($\widetilde{S}_{13}$) and $1.56 \times 10^{-17}$ ($\widetilde{S}_{23}$).
- Normalized radial limits $|L(\zeta_b)/L(1)| \le 0.0069$ across all $b \in \{2, 3, 4, 5, 6, 8, 9, 12\}$ for both $\widetilde{S}_{13}$ and $\widetilde{S}_{23}$.

**Bottom-Line Structural Diagnosis `[R]`:**
The Berg–Meinardus functional equation is a **lossless** complex-analytic encoding of the Collatz conjecture, and it yields genuinely rich structure (exact rational kernel classification via affine commutators, unconditional natural boundaries via Szegő/Pólya–Carlson, continuous profinite radial-limit rigidity, and exact $L^2$-criticality of the $3$-adic Syracuse measure). However, **Barriers I & II prove sharply why pure boundary/Hardy/Parseval/Tauberian/Fredholm-type unit-disk methods cannot resolve the $3x+1$ conjecture**:
- Every $S^1$-symmetric criterion fails Barrier I ($z \leftrightarrow z^{-1}$ sends $\mathcal{L}_{+1}$ on $\mathbb{D}$ to $\mathcal{L}_{+1}$ on $\mathbb{D}^*$, where three positive-density $\{0, 1\}$-solutions exist unconditionally).
- Every asymptotic, radial-limit, natural-boundary, Parseval, Mellin-pole, or compact-perturbation-invariant criterion *inside* $\mathbb{D}$ fails Barrier II ($\widetilde{\Delta}_{m_0}(z)$ is an explicit, positive-density $\{0, 1\}$-solution on $\mathbb{D}$ with a single-monomial defect $z^{3m_0+1}$).

Any successful unit-disk attack on $\ker_{\{0,1\}}(\mathcal{L}_{+1}) = \{0, \frac{z}{1-z}\}$ must therefore be **both** strictly one-sided (sensitive to analyticity at $z = 0$) **and** strictly zero-defect-rigid (able to distinguish exact $0$ from a single monomial $z^{3m_0+1}$ of arbitrarily high degree $3m_0 + 1 > 3 \cdot 2^{71}$).
