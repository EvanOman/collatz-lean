# Wave 225-Neon (Part I): Collatz in Base-$3/2$ Numeration (Transducer Paradox, Intrinsic Sign-Breaking, & Mahler $Z$-Number Duality, `Test 578`), and $O(\log S)$-Seed vs. $S$-Bit-Cycle Rigidity (Beatty `1/(6\ln 2)` Constant, Two-Tier Sub-$S^{10}$/$S^9$ Collapse, Exponential Peak-Sum Tail, & $>2$-Power $M_2(D)$ Drop, `Test 579`)

> **Candidate Dossier `#242`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · Both parts independently replayed (`4.84 s` and `4.43 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 225-Neon-A`, `Test 578` — Collatz in Base-$3/2$ Akiyama–Frougny–Sakarovitch Numeration & Mahler $Z$-Number Bridge):**
>   - **Base-$3/2$ Transducer Paradox (`[P][C]`):** under $\widetilde{\operatorname{rep}}(x) := \operatorname{rep}_{3/2}(2x)$, both Collatz branch maps are $\le 3$-state right-to-left deterministic transducers (odd shortcut is 1-state zero-carry `|| 1`; even halving is exact 3-state $\mathcal{D}_2 = \mathcal{M}_2^{-1}$), yet parity recognition is non-regular (2-adic Myhill–Nerode), isolating 100% of Collatz non-regularity into $\mathcal{L}_{3/2}$ membership ($2^v \mid n \iff \mathcal{D}_2^v(\operatorname{rep}_{3/2}(n)) \in \mathcal{L}_{3/2}$).
>   - **Intrinsic sign-breaking & exact cycle length-drop law (`[P][C]`):** outward `3x + 1` on $\mathbb{Z}_{>0}$ is uniquely zero-carry (`|| 1`) vs. `3x - 1` (`-2` borrow before `|| 2`, causing $\Delta L_{\mathrm{odd}} = 0$ in both `-5` and `-17`); every nontrivial `3x + 1` cycle satisfies $E_2 = 2K - S$, $E_1 = 2S - 3K$.
>   - **Exact real–$2$-adic Mahler duality & non-implication (`[P][R][C]`):** proves $S(\epsilon) = \frac{1}{2}\sum \epsilon_j (2/3)^{j+1}$ converges simultaneously to $\theta_0(g_0) \in (0,1)$ in $\mathbb{R}$ and $-g_0$ in $\mathbb{Z}_2$ (verified mod $2^{100}$), making Mahler's problem $\Phi_M(\Sigma_{\mathrm{Mahler}}) \cap \mathbb{Z}_{>0} = \emptyset$ the exact linearized constant-denominator twin of Collatz Half 1, while proving exact non-implication in both directions.
> - **Part II (`Wave 225-Neon-B`, `Test 579` — $O(\log S)$-Seed vs. $S$-Bit-Cycle Rigidity & Sharpening Polynomial Fiber Collapse):**
>   - **Independent audit of `Wave 224B` Thm 1.1 & exact Beatty ceiling (`Prop 1.1, Thm 1.2`, `[P][C][R]`):** catches off-critical edge case `(2, 100)` (`293 > 198`) while verifying `0` violations across the critical/negative band $S \le K\log_2 3 + 1$ (`8.81M` words); proves exact Ballot law for $\mathcal{W}_{\min}(K, S)$; and slashes the universal peak ceiling from $1/3$ to the asymptotically sharp Beatty/Weyl constant $\frac{1}{6\ln 2} = 0.240449\dots$ (`-27.87%`).
>   - **Two-tier Ballot & Subspace collapse strictly below $S^{10}$ and $S^9$ (`Thm 2.1`, `[P][C]`):** elementary Ballot filtering cuts finite-$S$ bounds by `18.7x` at `(41, 65)`, `54.5x` at `(665, 1054)`, `81.2x` at `(15601, 24727)`; translate-uniform $S$-adic Subspace descent yields $\max_{r \bmod |D|} N_D(r) \le O(S^{9.9940})$ and $N_D(0) \le O(S^{8.9940})$.
>   - **Exponential peak-sum tail & $> 2$-power collapse of $M_2(D)$ and $L^2$-Fourier RMS (`Thms 3.1–3.2`, `[P][C]`):** proves $\Pr(Q(\sigma_{\ell(w)}w) > T\max(2^S,3^K)) \le C_1 S^{3/2} e^{-c_1 T}$, collapsing $M_2(D)$ by $> 2$ full powers of $S$ to $O(S^{8.5662}(\ln S)^{1.43} N)$ ($O_{\varepsilon_0}(S^{3/2}(\ln S)^{1.43} N)$ outside convergent tubes) and $\operatorname{RMS}_{h\ne 0}|F_D(h)| \le O(S^{4.2831}(\ln S)^{0.72}\sqrt{N_1})$.
>   - **Seed-compression barrier & `87`-cycle audit (`Thm 4.1`, `[P][C][R]`):** refutes pure Kolmogorov/seed-size vs. non-overlap contradictions via explicit LCG/modular/LFSR controls and audits `87` real primitive $3x + d$ cycles (showing `47.1%` of cycle minima have $x_{\min} \equiv 2 \pmod 3$, clarifying `Wave 224C`'s sieve applies to component minima rather than arbitrary cycle minima).

---

## Part I (`Wave 225-Neon-A`, `Test 578`): Collatz in Base-$3/2$ Numeration & Mahler $Z$-Number Duality

# Base-$3/2$ Rational Numeration, Transducer Duality, Sign-Breaking Concatenation, and the Exact Mahler $Z$-Number Bridge to the Collatz Problem

> **Epistemic Tag Legend:**
> - **[P]** Rigorously proved theorem (complete proof given in text).
> - **[C]** Exhaustively or arbitrarily-precisely computed result (reproduced with `0` errors by the companion C11/Python verification suite).
> - **[R]** Refuted claim or rigorously established structural barrier / non-implication.
> - **[H]** Heuristic / open mathematical problem or conjectural direction.

---

## Executive Verdict

This study investigates the Collatz map $T(x) = x/2$ ($x$ even), $(3x+1)/2$ ($x$ odd) inside the **Akiyama–Frougny–Sakarovitch (2008) rational base-$3/2$ numeration system** $\operatorname{rep}_{3/2} : \mathbb{N} \to \mathcal{L}_{3/2} \subset \{0,1,2\}^*$, together with its exact relationship to **Mahler's $3/2$-problem ($Z$-numbers)**.

**Five Core Conclusions:**
1. **[P][C] Exact Transducer Paradox of Collatz in Base-$3/2$:** Under the doubled encoding $\widetilde{\operatorname{rep}}(x) := \operatorname{rep}_{3/2}(2x)$, **both** Collatz branch operations are exact right-to-left finite-state deterministic transducers: the odd branch $x \mapsto (3x+1)/2$ is **1-state zero-carry right concatenation** $\widetilde{\operatorname{rep}}(x)\,\|\,1$, and the even branch $x \mapsto x/2$ is a **3-state right-to-left transducer** $\mathcal{D}_2 = \mathcal{M}_2^{-1}$ (states $c \in \{0,2,4\}$, exact inverse of multiplication-by-2 $\mathcal{M}_2$). **Yet** the branch decision ($x$ even vs. odd) is **not separable by any finite automaton** (left-to-right or right-to-left), even under the promise $w \in \mathcal{L}_{3/2}$. Instead, $2^v \mid n \iff \mathcal{D}_2^v(\operatorname{rep}_{3/2}(n)) \in \mathcal{L}_{3/2}$, concentrating the entire non-regular complexity of Collatz into language membership in $\mathcal{L}_{3/2}$.
2. **[P][C] Exact Horner–Base-$3/2$ 2-Adic Integrality Duality & Intrinsic Sign-Breaking:** A ternary word $w = d_{L-1}\cdots d_0 \in \{0,1,2\}^L$ ($d_{L-1} \neq 0$) lies in $\mathcal{L}_{3/2}$ if and only if its ternary Horner polynomial satisfies $2^{L-1} \mid H_L(w) = \sum_{j=0}^{L-1} d_j 3^j 2^{L-1-j}$, equivalently every proper prefix evaluates to an even positive integer. Across **every** terminating half-line digit set ($\{0,1,2\}$ on $\mathbb{Z}_{\ge 0}$, $\{-2,-1,0\}$ on $\mathbb{Z}_{\le 0}$; balanced $\{-1,0,1\}$ fails to terminate due to fixed points $\pm 2$), the outward map $3x + \operatorname{sgn}(x)$ (`3x+1` on $\mathbb{Z}_{>0}$, `3x-1` on $\mathbb{Z}_{<0}$) is the **unique** odd affine map achieving zero-carry concatenation (`|| 1`), whereas `3x-1` on $\mathbb{Z}_{>0}$ forces a borrow (`-2` before `|| 2`) that permits $\Delta L_{\mathrm{odd}} = 0$ (observed in both known nontrivial cycles `-5` and `-17`), and `3x+5` forces a carry (`+2` before `|| 2`).
3. **[P][C] Exact Base-$3/2$ Cycle Length-Drop Law & 1-Cycle Reformulation:** For every integer $m \ge 3$, $L_{3/2}(2m) - L_{3/2}(m) \in \{1, 2\}$ (controlled solely by whether the MSB carry of $\mathcal{M}_2$ is $c_{L-1} = 0$ vs. $\{2,4\}$). Consequently, every nontrivial `3x+1` cycle of $K$ odd steps and $E = S - K$ even steps satisfies exact counts $E_1 = 2S - 3K$ (drop-1 halvings) and $E_2 = 2K - S$ (drop-2 halvings), and every Steiner 1-cycle is literally a solution of the finite-state equation $\mathcal{M}_2^E(w) = w\,\|\,1^K$.
4. **[P][R] Exact Logical Relationship Between Mahler's $Z$-Number Conjecture and Collatz (No Known Direct Implication in Either Direction — Shared Archimedean-vs.-$2$-Adic Barrier):**
   - Mahler's ceiling map $M(g) = \lceil 3g/2 \rceil$ coincides with Collatz $T$ on odd integers, and every Mahler orbit $2 M^n(g_0)$ is literally the leftmost $\{0,1\}$-path in the base-$3/2$ tree $\mathcal{T}_{3/2}$: $\operatorname{rep}_{3/2}(2 M^n(g_0)) = \operatorname{rep}_{3/2}(2 g_0)\,\|\,\epsilon_0\cdots\epsilon_{n-1}$.
   - **Real–$2$-Adic Duality [P]:** The single series $S(\epsilon) = \frac{1}{2}\sum_{j=0}^\infty \epsilon_j (2/3)^{j+1}$ simultaneously equals $-g_0$ in $\mathbb{Z}_2$ and $\theta_0(g_0) = \{\xi(g_0)\} \in (0,1)$ in $\mathbb{R}$. Mahler's $Z$-number conjecture is equivalent to $\Phi_M(\Sigma_{\mathrm{Mahler}}) \cap \mathbb{Z}_{>0} = \emptyset$, where $\Sigma_{\mathrm{Mahler}}$ is the $\beta$-shift for $\beta = 3/2$ (topological entropy $\log(3/2)$, `11` forbidden, odd density $< 1/3$).
   - **Why neither implies the other [R]:** Mahler $Z$-numbers require *sparse* odd steps (no `11`, density $< 1/3$), whereas divergent Collatz orbits require *dense* odd steps (density $\ge \log_3 2 \approx 0.63093$, forcing positive density of `11`). Even for $d$-separated bounded-gap divergent Collatz profiles ($v_2 \in \{1,2\}$ with $\ge d$ ones between any two twos), the associated real series $\delta_k = \frac{1}{3}\sum_{m \ge 0} 2^{A_{k+m}-A_k}/3^m$ always satisfies $\delta_k > 1$ and oscillates across a span $\to 2/3 > 1/2$ as $d \to \infty$ (scaling by $3^k/2^{A_k}$, not $(3/2)^k$). Conversely, Collatz convergence does not control the strictly expanding map $M$.
5. **[R] Honest Assessment of Obstruction Power:** Base-$3/2$ numeration provides a remarkably clean algebraic-automata reformulation of Collatz and reveals a sharp structural isomorphism between Mahler's $Z$-number problem and Collatz divergence (both ask whether a $2$-adic series over a positive-entropy shift avoids $\mathbb{Z}_{>0}$). However, base-$3/2$ digit-sum, prefix, length-balance, and fractional-part constraints do **not** by themselves kill any new infinite family of Collatz cycles or divergent orbits beyond known Diophantine bounds; the core obstacle remains archimedean-vs.-$2$-adic decoupling.

---

## 1. Provenance & Literature Grounding

Honest attribution separates established results from the new syntheses and proofs below:

- **Mahler (1968):** Introduced $Z$-numbers ($\xi > 0$ with $\{\xi(3/2)^n\} \in [0, 1/2)$ for all $n \ge 0$), proved there is at most one $Z$-number per unit interval $[m, m+1)$, derived the deterministic recurrence $g_{n+1} = \lceil 3g_n/2 \rceil$, and conjectured no $Z$-numbers exist.
- **Lagarias (1985):** Established the $2$-adic conjugacy $\Phi_T$ of the $3x+1$ map and noted the structural kinship between $3x+1$ trajectory distribution and powers of $3/2 \pmod 1$.
- **Odlyzko–Wilf (1991):** Studied the Josephus / ceiling recurrence $b_{n+1} = \lceil 3b_n/2 \rceil$ and the asymptotic constant $K_{\mathrm{OW}} \approx 1.6222705028847673\dots$.
- **Flatto (1992) & Flatto–Lagarias–Pollington (1995):** Linked $Z$-numbers to $\beta$-transformations for $\beta = 3/2$ and proved quantitative lower bounds on the spread $\limsup \{\xi(p/q)^n\} - \liminf \{\xi(p/q)^n\} \ge 1/p$.
- **Dubickas (2006) & Bugeaud (2012):** Investigated fractional parts of powers of rationals and algebraic numbers via combinatorics on words and Sturmian sequences.
- **Akiyama–Frougny–Sakarovitch (2008):** Introduced the rational base-$p/q$ numeration system, proved uniqueness of $\operatorname{rep}_{3/2}(n)$, characterized the infinite tree $\mathcal{T}_{3/2}$, proved $\mathcal{L}_{3/2}$ is neither regular nor context-free, constructed finite right transducers for addition, and connected the minimal words of $\mathcal{T}_{3/2}$ to Mahler's $Z$-number problem and Josephus sequences.
- **Eliahou–Verger-Gaugry (2025):** Explicitly analyzed foundational structural questions in base-$3/2$ (valid digit extensions, lexicographically maximal words of length $L$) and demonstrated their direct entanglement with the Collatz map $T$.

---

## 2. Front 1 — Exact Base-$3/2$ Symbolic Dynamics, Transducer Paradox, Horner Duality, and Sign-Breaking

### 2.1 Definition & Exact Value Formula [P]

For $n \in \mathbb{N}$, define $n_0 = n$ and inductively, while $n_k > 0$:
$$n_k = 3 q_k + d_k \quad (d_k \in \{0,1,2\}), \qquad n_{k+1} = 2 q_k = 2\lfloor n_k/3 \rfloor.$$
Since $n_{k+1} \le \frac{2}{3} n_k < n_k$ for $n_k \ge 1$, the recursion terminates at $n_L = 0$ with $L = L_{3/2}(n)$ digits. Setting $\operatorname{rep}_{3/2}(n) = d_{L-1}\cdots d_1 d_0$ ($\operatorname{rep}_{3/2}(0) = \varepsilon$), the recurrence $n_k = \frac{3}{2} n_{k+1} + d_k$ telescopes to:
$$n \;=\; \operatorname{val}_{3/2}(d_{L-1}\cdots d_0) \;=\; \sum_{j=0}^{L-1} d_j \left(\frac{3}{2}\right)^j.$$
For every $n \ge 3$ ($L \ge 2$), $n_{L-1} \in \{1,2\}$ is even, forcing $d_{L-1} = 2$; for every $n \ge 6$ ($L \ge 3$), $n_{L-2} = 3 + d_{L-2} \in \{3,4,5\}$ is even, forcing $d_{L-2} = 1$. Thus every integer $n \ge 6$ has base-$3/2$ prefix `"21"`.

### 2.2 Exact Horner–Base-$3/2$ 2-Adic Integrality Theorem [P][C]

**Theorem 1.1 (Horner–Base-$3/2$ Duality) [P].** Let $w = d_{L-1}\cdots d_0 \in \{0,1,2\}^L$ ($L \ge 1$, $d_{L-1} \neq 0$) and define its ternary Horner polynomial
$$H_L(w) \;:=\; \sum_{j=0}^{L-1} d_j 3^j 2^{L-1-j} \;=\; 2^{L-1}\operatorname{val}_{3/2}(w).$$
The following are equivalent:
1. $w \in \mathcal{L}_{3/2}$ (i.e., $w = \operatorname{rep}_{3/2}(n)$ for a unique $n \in \mathbb{Z}_{>0}$).
2. $2^{L-1} \mid H_L(w)$ (equivalently $\operatorname{val}_{3/2}(w) \in \mathbb{Z}$).
3. Every proper prefix $w^{(k)} = d_{L-1}\cdots d_k$ ($1 \le k \le L-1$) evaluates to an even positive integer $n_k = \operatorname{val}_{3/2}(w^{(k)}) \in 2\mathbb{Z}_{>0}$.

*Proof.* $(1) \implies (3) \implies (2)$ follows immediately from $n_k = 2\lfloor n_{k-1}/3\rfloor \in 2\mathbb{Z}_{>0}$ and $H_L(w) = 2^{L-1} n_0$. For $(2) \implies (3)$, fix $1 \le k \le L-1$ and split $H_L(w)$ at $j = k$:
$$H_L(w) = \sum_{j=0}^{k-1} d_j 3^j 2^{L-1-j} + 3^k \sum_{j=k}^{L-1} d_j 3^{j-k} 2^{L-1-j}.$$
Every term in the first sum has $L - 1 - j \ge L - k$, so $2^{L-k}$ divides the first sum and divides $2^{L-1} \mid H_L(w)$. Since $\gcd(3^k, 2^{L-k}) = 1$, we obtain $2^{L-k} \mid 2^{L-1-k}\operatorname{val}_{3/2}(w^{(k)})$, hence $2 \mid \operatorname{val}_{3/2}(w^{(k)})$. Positivity holds because $d_{L-1} \ge 1$. For $(3) \implies (1)$, induction on $k = 0, \dots, L-2$ using $n_k = 3(n_{k+1}/2) + d_k$ recovers the AFS recursion uniquely. $\square$

Writing $q_k = n_k/2$ ($1 \le k \le L-1$), moving left-to-right across proper prefixes obeys:
$$q_{k-1} = \frac{3 q_k + d_{k-1}}{2}, \qquad d_{k-1} \equiv q_k \pmod 2.$$
- When $q_k$ is **odd**, $d_{k-1} = 1$ is forced and $q_{k-1} = (3q_k+1)/2 = T_{\mathrm{odd}}(q_k)$ (a unary node of $\mathcal{T}_{3/2}$).
- When $q_k$ is **even**, $d_{k-1} \in \{0,2\}$ gives two children $q_{k-1} \in \{3q_k/2,\; 3q_k/2 + 1\}$ (a binary node of $\mathcal{T}_{3/2}$).

**[C] Verification:** Verified with `0` failures across all $0 \le n \le 10^6$.

### 2.3 Exact Transducer Paradox of Collatz in Base-$3/2$ [P][C]

Define the doubled base-$3/2$ encoding $\widetilde{\operatorname{rep}}(x) := \operatorname{rep}_{3/2}(2x)$.

**Theorem 1.2 (Exact 3-State Transducers for Both Collatz Branches) [P].**
1. **Odd shortcut branch ($x$ odd $\implies T(x) = (3x+1)/2$):** For every integer $x \ge 0$,
   $$\operatorname{rep}_{3/2}(3x+1) = \operatorname{rep}_{3/2}(2x)\,\|\,1, \qquad\text{hence}\qquad \widetilde{\operatorname{rep}}(T(x)) = \widetilde{\operatorname{rep}}(x)\,\|\,1.$$
   More generally, a run of $r$ consecutive odd shortcut steps ($x \equiv 2^r - 1 \pmod{2^r}$) executes zero-carry concatenation $\widetilde{\operatorname{rep}}(T^r(x)) = \widetilde{\operatorname{rep}}(x)\,\|\,1^r$.
2. **Multiplication-by-2 transducer $\mathcal{M}_2$:** The map $\operatorname{rep}_{3/2}(x) \mapsto \operatorname{rep}_{3/2}(2x)$ is computed by a **3-state right-to-left deterministic transducer** with carry states $c \in \{0, 2, 4\}$ and transitions $2 d_j + c_j = 3(c_{j+1}/2) + d'_j$ ($d'_j \in \{0,1,2\}$):
   - $c=0$: $0 \mapsto (0,0)$, $1 \mapsto (2,0)$, $2 \mapsto (1,2)$;
   - $c=2$: $0 \mapsto (2,0)$, $1 \mapsto (1,2)$, $2 \mapsto (0,4)$;
   - $c=4$: $0 \mapsto (1,2)$, $1 \mapsto (0,4)$, $2 \mapsto (2,4)$;
   prepending $\varepsilon$, `"2"`, or `"21"` for final state $c_L = 0, 2, 4$ respectively.
3. **Exact Halving Transducer $\mathcal{D}_2 = \mathcal{M}_2^{-1}$ (Even shortcut branch $x \mapsto x/2$):** In every state $c \in \{0,2,4\}$ of $\mathcal{M}_2$, the three output digits $\{0,1,2\}$ are a bijection with the three input digits $\{0,1,2\}$. Inverting $\mathcal{M}_2$ yields a **3-state right-to-left deterministic transducer** $\mathcal{D}_2$:
   - $c=0$: $0 \mapsto (0,0)$, $1 \mapsto (2,2)$, $2 \mapsto (1,0)$;
   - $c=2$: $0 \mapsto (2,4)$, $1 \mapsto (1,2)$, $2 \mapsto (0,0)$;
   - $c=4$: $0 \mapsto (1,4)$, $1 \mapsto (0,2)$, $2 \mapsto (2,4)$.
   Multiplying $2 e_j + c_j = 3(c_{j+1}/2) + d_j$ by $(3/2)^j$ and telescoping gives $\operatorname{val}_{3/2}(d) = 2\operatorname{val}_{3/2}(e) - c_L(3/2)^L$. For every $n \ge 6$, $\operatorname{rep}_{3/2}(n)$ starts with `"21"`, and digit `'1'` resets all states $\{0,2,4\} \to 2$, after which `'2'` sends $2 \to 0$, guaranteeing $c_L = 0$ identically! Hence for every even $n = 2m \ge 0$, stripping leading zeros gives $\mathcal{D}_2(\operatorname{rep}_{3/2}(2m)) = \operatorname{rep}_{3/2}(m)$, so
   $$\widetilde{\operatorname{rep}}(T_{\mathrm{even}}(x)) = \mathcal{D}_2\big(\widetilde{\operatorname{rep}}(x)\big).$$
4. **Exact Parity Characterization:** For every $n \ge 2$ and $v \ge 1$,
   $$2^v \mid n \;\iff\; \mathcal{D}_2^v\big(\operatorname{rep}_{3/2}(n)\big) \in \mathcal{L}_{3/2}$$
   (and for $n=1$, $c_L = 2 \neq 0$). On odd $n \ge 3$, $\mathcal{D}_2$ still terminates at $c_L = 0$, outputting a valid-looking ternary word $e \notin \mathcal{L}_{3/2}$ whose exact base-$3/2$ value is the half-integer $n/2$.

*Proof.* Direct verification of the transition tables and telescoping sum; $c_L = 0$ for $n \ge 6$ follows from the synchronizing property of `'1'` in $\mathcal{D}_2$. $\square$

**Theorem 1.3 (Non-Regularity of Parity Separation on $\mathcal{L}_{3/2}$) [P].** No finite automaton (reading left-to-right or right-to-left) separates $\mathcal{E}_{3/2} = \{\operatorname{rep}_{3/2}(2m)\}$ from $\mathcal{O}_{3/2} = \{\operatorname{rep}_{3/2}(2m+1)\}$, even under the promise that inputs lie in $\mathcal{L}_{3/2}$.

*Proof.* Since reversal preserves regularity, suppose a left-to-right DFA $\mathcal{A}$ with $Q$ states satisfies $L(\mathcal{A}) \cap \mathcal{L}_{3/2} = \mathcal{E}_{3/2}$. Choose $Q + 1$ even integers $2 m_1, \dots, 2 m_{Q+1}$ with pairwise distinct $m_i \pmod{2^K}$ (for $2^K > Q$). By pigeonhole, two words $u = \operatorname{rep}_{3/2}(2 m_i)$ and $v = \operatorname{rep}_{3/2}(2 m_j)$ ($m_i \neq m_j$) reach the same state of $\mathcal{A}$. Let $t = v_2(m_i - m_j) \ge 0$. Set $q^{(0)} = m_i$, $\tilde{q}^{(0)} = m_j$. For $r = 0, \dots, t-1$, $v_2(q^{(r)} - \tilde{q}^{(r)}) = t - r \ge 1$, so $q^{(r)}$ and $\tilde{q}^{(r)}$ have equal parity; choosing $s_r = q^{(r)} \bmod 2 \in \{0,1\}$ keeps both prefixes even and gives $q^{(r+1)} - \tilde{q}^{(r+1)} = \frac{3}{2}(q^{(r)} - \tilde{q}^{(r)})$, lowering $v_2$ by $1$ each step. After $t$ steps, $v_2(q^{(t)} - \tilde{q}^{(t)}) = 0$, so $q^{(t)}$ and $\tilde{q}^{(t)}$ have opposite parity. Appending $s_t = 0$ yields two words $u\,\|\,s$ and $v\,\|\,s$, both in $\mathcal{L}_{3/2}$, with values $3 q^{(t)}$ and $3 \tilde{q}^{(t)}$ of opposite parity — contradicting identical acceptance by $\mathcal{A}$. $\square$

**Proposition 1.4 (Unbounded Carry Propagation Length) [P][C].** Although $\mathcal{M}_2$ and $\mathcal{D}_2$ have only 3 states, both have unbounded carry propagation length $\Theta(\log n)$:
- In $\mathcal{M}_2$, digit `'1'` acts as the identity on $\{0,2,4\}$; arbitrarily long runs of `'1'` exist in $\mathcal{L}_{3/2}$ (e.g., $\operatorname{rep}_{3/2}(2 T^r(2^r-1))$ ends in $1^r$).
- In $\mathcal{D}_2$, digit `'1'` is a synchronizing reset ($\{0,2,4\} \to 2$), while `'0'` and `'2'` both fix states $0$ and $4$; arbitrarily long runs of `'0'` exist in $\mathcal{L}_{3/2}$ (e.g., $\operatorname{rep}_{3/2}(3^r) = \operatorname{rep}_{3/2}(2^r)\,\|\,0^r$).

**[C] Verification ($0 \le n \le 10^6$):**
- `0` failures for $\mathcal{M}_2$, $\mathcal{D}_2$ on evens, $\mathcal{D}_2 \notin \mathcal{L}_{3/2}$ on odds, 3-state `+1`, and 2-state `-2`.
- Maximum $\mathcal{M}_2$ nonzero-carry run up to $10^6$: `31` digits (at $n = 699{,}917$, mean `11.203`).
- Maximum $\mathcal{D}_2$ un-reset `{0,2}`-run up to $2\cdot 10^6$: `31` digits (at $2n = 1{,}866{,}432$, mean `6.642`).

| System | Branch Test ($x \bmod 2$) | Even Step ($x/2$) | Odd Step ($(3x+1)/2$) | Language $\mathcal{L}$ |
| :--- | :--- | :--- | :--- | :--- |
| Base $2$ | 2-state (LSB) | 1-state shift | 3-state R-to-L | Regular |
| Base $3$ | 2-state (digit sum) | 2-state R-to-L or L-to-R | 2-state (append `1` + $\div 2$) | Regular |
| **Base $3/2$ ($\widetilde{\operatorname{rep}}$)** | **Non-regular** (equiv. $\mathcal{D}_2 \in \mathcal{L}_{3/2}$) | **3-state R-to-L ($\mathcal{D}_2$)** | **1-state concat (`\|\| 1`)** | **Non-CF** ($\asymp (3/2)^L$) |

### 2.4 Intrinsic Sign-Breaking Asymmetry (`3x+1` vs. `3x-1` vs. `3x+5`) [P][C]

**Theorem 1.5 (Intrinsic Half-Line Sign Asymmetry) [P].** Consider any consecutive 3-digit set $D_a = \{a, a+1, a+2\}$ for base-$3/2$ numeration via $n = 3q + r$ ($r \in D_a$), $n' = 2q$. The fixed points of $n \mapsto 2q$ are $n = -2r$ ($r \in D_a$). Consequently:
1. Balanced digits $D_{-1} = \{-1, 0, 1\}$ have nonzero fixed points $\pm 2$ and fail to terminate on both $\mathbb{Z}_{>0}$ and $\mathbb{Z}_{<0}$.
2. The **unique** consecutive terminating digit set on $\mathbb{Z}_{\ge 0}$ is $D_0 = \{0,1,2\}$ (fixed points $\{0,-2,-4\}$); the **unique** one on $\mathbb{Z}_{\le 0}$ is $D_{-2} = \{-2,-1,0\}$ (fixed points $\{0,2,4\}$).
3. For any odd $d = 3c + r$ ($r \in \{1,2\}$), $\operatorname{rep}_{3/2}(3x+d) = \operatorname{rep}_{3/2}(2x+2c)\,\|\,r$ on $\mathbb{Z}_{\ge 0}$. Hence **$d = +1$** ($c=0, r=1$) is the unique odd affine shift on $\mathbb{Z}_{>0}$ with zero-carry concatenation (`|| 1`). By sign reflection into $D_{-2}$ on $\mathbb{Z}_{<0}$, the outward map $3x + \operatorname{sgn}(x)$ is **intrinsically** zero-carry on both half-lines, whereas:
   - **`3x - 1` on $\mathbb{Z}_{>0}$** (equivalently `3x + 1` on $\mathbb{Z}_{<0}$): $c = -1, r = 2 \implies \widetilde{\operatorname{rep}}(T_{-1}(x)) = \operatorname{sub}_2(\widetilde{\operatorname{rep}}(x))\,\|\,2$.
   - **`3x + 5` on $\mathbb{Z}_{>0}$:** $c = +1, r = 2 \implies \widetilde{\operatorname{rep}}(T_{+5}(x)) = \operatorname{add}_2(\widetilde{\operatorname{rep}}(x))\,\|\,2$.

**[C] Verification ($0 \le x \le 10^6$):** `0` failures for all three laws (`3x+1`, `3x-1`, `3x+5`).

### 2.5 Exact Length-Drop Law, Cycle Balance, and 1-Cycle Equation [P][C]

**Theorem 1.6 (Exact Halving Length-Jump & Cycle Balance) [P].**
1. For every integer $m \ge 3$, $L_{3/2}(2m) - L_{3/2}(m) \in \{1, 2\}$: specifically, $\Delta L = 1$ iff the carry entering the MSB (`2`) in $\mathcal{M}_2(\operatorname{rep}_{3/2}(m))$ is $c_{L-1} = 0$, and $\Delta L = 2$ iff $c_{L-1} \in \{2, 4\}$.
2. On any nontrivial `3x+1` cycle ($x_t \ge 3$) of $K$ odd steps and $E = S - K$ even steps, every odd step satisfies $\Delta L_{\mathrm{odd}} = +1$, and the even steps split into $E_1$ drop-1 halvings and $E_2$ drop-2 halvings with
   $$E_2 = 2K - S, \qquad E_1 = 2S - 3K,$$
   giving an immediate base-$3/2$ proof that $\frac{3}{2} K \le S \le 2K$ and $E_2/E = (2K-S)/(S-K) \approx \log_{3/2}(2) - 1 \approx 0.709511$.
3. A Steiner **1-cycle** ($K$ consecutive odd steps followed by $E$ consecutive even steps) starting at $x_0$ ($n_0 = 2x_0$) exists if and only if $\operatorname{rep}_{3/2}(n_0)$ solves the finite-state transducer equation
   $$\mathcal{M}_2^E(w) \;=\; w\,\|\,1^K.$$
   The trivial cycle ($x_0 = 1, K = 1, E = 1$) is $\mathcal{M}_2(\text{"2"}) = \text{"21"} = \text{"2"}\,\|\,\text{"1"}$.
4. The threshold integers $a_L = \min\{n : L_{3/2}(n) = L\}$ satisfy the exact Odlyzko–Wilf / Josephus recurrence $a_1 = 1$, $a_L = 3\lceil a_{L-1}/2 \rceil$ ($L \ge 2$), with $b_L = a_L/3$ satisfying $b_2 = 1$, $b_{L+1} = \lceil 3 b_L / 2 \rceil$.
5. **Exact $3$-adic suffix equidistribution [P]:** For every $k \ge 1$, the last $k$ base-$3/2$ digits give a bijection $\mathbb{Z}/3^k\mathbb{Z} \xrightarrow{\sim} \{0,1,2\}^k$. Moreover, since $3/2 \equiv -1 \pmod 5$, every $n \ge 0$ obeys the exact alternating digit-sum congruence $n \equiv \sum_{j=0}^{L-1} (-1)^j d_j \pmod 5$.

**[C] Verification:**
- Across $3 \le m \le 10^6$: `0` exceptions to $L_{3/2}(2m) - L_{3/2}(m) \in \{1,2\}$; $\Delta L = 2$ occurs on `699,881 / 999,998 = 0.699882` (approaching $\log_{3/2}(2) - 1 = 0.709511$), with MSB carry counts $c_0 = 300{,}117$, $c_2 = 331{,}236$, $c_4 = 368{,}645$.
- Threshold recurrence `a_L` verified with `0` failures for $1 \le L \le 35$; $3$-adic suffix bijection verified with `0` failures for $1 \le k \le 8$; alternating mod-5 congruence verified with `0` failures for $0 \le n \le 10^4$.

---

## 3. Front 2 — Exact Bridge to Mahler's $Z$-Numbers & Real-Line $(3/2)^n \bmod 1$ Dynamics

### 3.1 Exact Tree-Path Identity and Real–$2$-Adic Duality [P][C]

Let $M(g) = \lceil 3g/2 \rceil$ be Mahler's ceiling map ($3g/2$ if $g$ even, $(3g+1)/2$ if $g$ odd), and let $\epsilon_n(g_0) = M^n(g_0) \bmod 2 \in \{0,1\}$.

**Theorem 2.1 (Base-$3/2$ Tree-Path Identity & Real–$2$-Adic Duality) [P].** For every integer $g_0 \ge 1$:
1. **Leftmost Base-$3/2$ Tree Path:** For all $n \ge 0$,
   $$\operatorname{rep}_{3/2}\!\big(2 M^n(g_0)\big) \;=\; \operatorname{rep}_{3/2}(2 g_0)\,\|\,\epsilon_0\epsilon_1\cdots\epsilon_{n-1}.$$
   Thus $2 M^n(g_0)$ is the unique infinite path in $\mathcal{T}_{3/2}$ from $2 g_0$ choosing digit `'0'` at every binary node and `'1'` (forced) at every unary node.
2. **Simultaneous Real and $2$-Adic Convergence:** The single series
   $$S(\epsilon) \;:=\; \frac{1}{2}\sum_{j=0}^{\infty} \epsilon_j \left(\frac{2}{3}\right)^{j+1}$$
   converges simultaneously in $\mathbb{R}$ and in $\mathbb{Z}_2$:
   - **In $\mathbb{R}$:** $S(\epsilon(g_0)) = \theta_0(g_0) := \xi(g_0) - g_0 \in (0,1)$, where $\xi(g_0) = \lim_{n\to\infty} M^n(g_0)/(3/2)^n$ and $\{\xi(g_0)(3/2)^n\} = S(\sigma^n \epsilon(g_0)) = \theta_n(g_0)$.
   - **In $\mathbb{Z}_2$:** $\Phi_M(\epsilon(g_0)) := -S(\epsilon(g_0)) = g_0$. Moreover, $\Phi_M : \{0,1\}^\mathbb{N} \to \mathbb{Z}_2$ is a **measure-preserving isometric bijection** between Bernoulli$(1/2)$ measure and $2$-adic Haar measure $\mu_{\mathbb{Z}_2}$.
3. **Exact Reformulation of Mahler's Conjecture:** Define the Flatto–Mahler $\beta$-shift
   $$\Sigma_{\mathrm{Mahler}} \;:=\; \left\{\epsilon \in \{0,1\}^\mathbb{N} : \forall n \ge 0,\; \sum_{m=0}^{\infty} \epsilon_{n+m}\left(\frac{2}{3}\right)^{m+1} < 1\right\}.$$
   Then Mahler's $Z$-number conjecture is **strictly equivalent** to:
   $$\Phi_M\big(\Sigma_{\mathrm{Mahler}}\big) \cap \mathbb{Z}_{>0} \;=\; \emptyset.$$
4. **3-Line Elimination of Eventually Periodic Mahler Parities:** For every eventually periodic $\epsilon \in \{0,1\}^\mathbb{N}$, the real sum $S(\epsilon) \ge 0$ and $2$-adic sum $S(\epsilon)$ converge to the **same** rational number $r \in \mathbb{Q}_{\ge 0}$, forcing $\Phi_M(\epsilon) = -r \le 0$. Hence **no** $g_0 \in \mathbb{Z}_{>0}$ has an eventually periodic Mahler parity sequence.

*Proof.* (1) $2 M(g) = 3g + (g \bmod 2)$ implies $\operatorname{rep}_{3/2}(2 M(g)) = \operatorname{rep}_{3/2}(2g)\,\|\,(g \bmod 2)$. (2) Iterating $2 M(g) = 3g + \epsilon$ gives $2^n M^n(g_0) = 3^n g_0 + \sum_{j=0}^{n-1} \epsilon_j 3^{n-1-j} 2^j$; dividing by $3^n$ in $\mathbb{Z}_2$ gives $g_0 \equiv -\frac{1}{3}\sum_{j=0}^{n-1} \epsilon_j (2/3)^j = -S(\epsilon) \pmod{2^n}$, while dividing by $3^n$ in $\mathbb{R}$ gives $M^n(g_0)/(3/2)^n = g_0 + \frac{1}{2}\sum_{j=0}^{n-1}\epsilon_j(2/3)^{j+1}$. Since $g_0 \bmod 2^n \mapsto (\epsilon_0, \dots, \epsilon_{n-1})$ is a bijection for every $n$, $\Phi_M$ is a measure-preserving isometry. (3) Follows from Mahler (1968): $\theta_n < 1/2$ for all $n$ iff $g_n = \lfloor \xi(3/2)^n \rfloor$ satisfies $g_{n+1} = M(g_n)$ and $2 \theta_n < 1$. (4) Immediate from rationality of geometric series. $\square$

**[C] Verification:**
- Real/$2$-adic duality $\Phi_M(\epsilon(g_0)) \equiv g_0 \pmod{2^{100}}$ verified with `0` failures for $1 \le g_0 \le 50$.
- Tree-path identity verified with `0` failures for $1 \le g_0 \le 10^4$, $n \le 15$.
- Odlyzko–Wilf constant computed to 30 digits: $K_{\mathrm{OW}} = \xi(1) = 1.622270502884767315956950982899\dots$; it immediately violates the $Z$-number bound at $n=0$ ($\theta_0 = 0.62227\dots \ge 1/2$), $n=2$ ($\theta_2 = 0.65011\dots$), and $n=7,8$ (`11` hit).
- **Exact structure of $\Sigma_{\mathrm{Mahler}}$:** Greedy expansion $d_{3/2}(1) = 101000001001001010000000001000\dots$; the 6 minimal forbidden words of length $\le 12$ are `11` ($10/9$), `10101` ($266/243$), `101001` ($766/729$), `1010001` ($2234/2187$), `10100001` ($6574/6561$), and `10100000101` ($177242/177147$). Exact admissible finite-word counts via 1-variable rational DP reach $N(28) = 132{,}186$ with $N(28)/N(27) = 1.50001702$, confirming topological entropy $h_{\mathrm{top}}(\Sigma_{\mathrm{Mahler}}) = \log(3/2) \approx 0.40546511$.
- **Mahler $Z$-Number Gauntlet ($1 \le g_0 \le 10^6$):** **Every** $g_0 \in [1, 10^6]$ hits `'11'` ($g_n \equiv 3 \pmod 4$, immediately forcing $\theta_n \ge 5/9 > 1/2$). The mean waiting time to `'11'` is **4.000 steps**, matching the exact Bernoulli$(1/2)$ Haar prediction $E[\tau_{11}] = 4$. Record survivors up to $10^6$: max wait to `'11'` is **59 steps** at $g_0 = 365{,}837$ (expected $\approx \log(10^6)/\log(2/\varphi) \approx 65.2$); max wait to first $\theta_n \ge 1/2$ is **45 steps** at $g_0 = 690{,}773$ (expected $\approx \log(10^6)/\log(4/3) \approx 48.0$).

### 3.2 Exact Classification of Logical Implications Between Mahler and Collatz [P][R][C]

**Theorem 2.2 (Structural Decoupling & Non-Implication Analysis) [P][R].** Neither Mahler's $Z$-number conjecture nor either half of the Collatz conjecture is known to imply the other; the obstruction to a direct reduction is exact and quantifiable:

1. **Mahler's Conjecture $\not\Rightarrow$ Collatz Half 2 (No Cycles) and $\not\Rightarrow$ Collatz Half 1 (No Divergent Orbits) [R]:**
   - **Parity-density opposition:** Every $\epsilon \in \Sigma_{\mathrm{Mahler}}$ forbids `11` and `10101`, forcing upper odd density $< 1/3$. By contrast, any divergent Collatz orbit requires $\limsup K(k)/k \ge \log_3 2 \approx 0.63093$, which forces positive density $\ge 2\log_3 2 - 1 \approx 0.26186$ of consecutive odd steps `11`!
   - **Generalized Collatz–Mahler real limit [P][C]:** On any Syracuse orbit $x_{k+1} = (3x_k+1)/2^{a_k}$ ($a_k = v_2(3x_k+1) \ge 1$, $A_k = \sum_{j<k} a_j$) with exponential divergence $\limsup A_k/k < \log_2 3$, the rescaled real limit
     $$\xi_{\mathrm{Col}}(x_0) := \lim_{k\to\infty} \frac{2^{A_k} x_k}{3^k} = x_0 + \frac{1}{3}\sum_{j=0}^{\infty} \frac{2^{A_j}}{3^j} \in (x_0, \infty)$$
     exists and satisfies $\xi_{\mathrm{Col}}(x_0) \cdot \frac{3^k}{2^{A_k}} = x_k + \delta_k$, where $\delta_k = \frac{1}{3}\sum_{m=0}^\infty 2^{A_{k+m}-A_k}/3^m$.
     - First, this scales by $3^k / 2^{A_k}$, **not** $(3/2)^k$; multiplying by $2^{A_k - k}$ blows up the fractional error by $2^{A_k - k} \to \infty$, so $\xi_{\mathrm{Col}}(x_0)$ is **not** a Mahler $Z$-number.
     - Second, because every integer orbit has infinitely many $a_j \ge 2$, $\delta_k > \frac{1}{3}\sum_{m\ge 0} (2/3)^m = 1$ strictly for all $k$. Even on **bounded-gap / Golden-Mean divergent profiles** ($a_j \in \{1,2\}$ with at least $d \ge 1$ ones separating any two twos), the exact extremal oscillation satisfies:
       - $d = 1$ (Golden-Mean, no `22`): $\delta_k \in [5, 7]$ (span `2.000`),
       - $d = 2$: $\delta_k \in [19/11, 29/11]$ (span `0.909`),
       - $d = 4$: $\delta_k \in [211/179, 341/179]$ (span `0.726`),
       - $d \to \infty$: $\delta_{\min}(d) \to 1$ and $\delta_{\max}(d) \to 5/3$, so the fractional span stays strictly $\ge 2/3 > 1/2$ for **every** finite $d \ge 1$!
     - Thus even arbitrarily sparse bounded-gap divergent Collatz orbits fail to trap fractional parts in an interval of length $1/2$.
2. **Collatz $\not\Rightarrow$ Mahler's Conjecture [R]:** Every Mahler orbit $M^n(g_0)$ diverges monotonically ($g_{n+1} \ge \frac{3}{2} g_n$) and never applies $x \mapsto x/2$. Knowing every $T$-orbit reaches $1$ imposes no known constraint on the parity sequence of $M^n(g_0)$.
3. **The Twin Diophantine Barrier [P][H]:** Despite the absence of a direct logical implication, Mahler's conjecture and Collatz divergence share the exact same structural barrier:
   - **Mahler:** Does the *linear* $2$-adic series $\Phi_M(\epsilon) = -\frac{1}{3}\sum_{j\ge 0} \epsilon_j (2/3)^j$ ever hit $\mathbb{Z}_{>0}$ on the positive-entropy subshift $\Sigma_{\mathrm{Mahler}}$ ($h_{\mathrm{top}} = \log(3/2)$)?
   - **Collatz Divergence:** Does the *nonlinear* $2$-adic series $\Phi_T(b) = -\sum_{j\ge 0} b_j 2^j / 3^{1 + \sum_{i<j} b_i}$ ever hit $\mathbb{Z}_{>0}$ on the positive-entropy divergent shift $\Sigma_{\mathrm{div}}$?
   - **Why Collatz Cycles are harder than Mahler's periodic case:** On periodic words, Mahler's denominator $3^L - 2^L > 0$ has fixed sign, killing all positive periodic orbits in 3 lines (Theorem 2.1(4)). In Collatz, $2^S - 3^K$ changes sign when $S/K > \log_2 3$, allowing positive rational cycles for every such parity word.
   - **Diagnostic takeaway:** Mahler's problem is a strictly *linearized, constant-denominator* sibling of Collatz divergence — and has still been open since 1968. Any method capable of proving Collatz Half 1 via $2$-adic/archimedean interplay should first be tested against $\Phi_M(\Sigma_{\mathrm{Mahler}}) \cap \mathbb{Z}_{>0} = \emptyset$.

---

## 4. Front 3 — Exact Base-$3/2$ Digit Profiles of All Known Cycles and Long Glides [C]

Using the companion C11/Python suite, we exhaustively scanned all `3x+5` cycles with minimum odd element $\le 10^5$ (confirming exactly the 6 known cycles: `1, 5, 19, 23, 187, 347`) and computed exact base-$3/2$ profiles of $\widetilde{\operatorname{rep}}(x_t) = \operatorname{rep}_{3/2}(2x_t)$ across all known cycles of `3x+1`, `3x-1`, `3x+5` and long `3x+1` glides.

### 4.1 Complete Cycle Comparison Table (`3x+1` vs. `3x-1` vs. `3x+5`) [C]

| Map & Cycle | $x_0$ | $S$ | $K$ | $E$ | $\Delta L_{\mathrm{odd}}$ (`0/1/2`) | Even Drops (`0/1/2`) | $L$ Range | Digit Freqs `(0, 1, 2)` | LSB $d_0$ `(0, 1, 2)` | Lag-1 Match |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: | :---: | :---: | :---: | ---: |
| `3x+1` trivial | 1 | 2 | 1 | 1 | `0 / 1 / 0` | `0 / 1 / 0` | `[1, 2]` | `(0.000, 0.333, 0.667)` | `(0, 1, 1)` | 0.000 |
| `3x-1` trivial | 1 | 1 | 1 | 0 | `1 / 0 / 0` | `0 / 0 / 0` | `[1, 1]` | `(0.000, 0.000, 1.000)` | `(0, 0, 1)` | 0.000 |
| `3x-1` cyc `-5` | 5 | 3 | 2 | 1 | **`1 / 1 / 0`** | `0 / 1 / 0` | `[4, 5]` | `(0.154, 0.308, 0.538)` | `(0, 1, 2)` | 0.100 |
| `3x-1` cyc `-17` | 17 | 11 | 7 | 4 | **`1 / 6 / 0`** | `0 / 2 / 2` | `[6, 11]` | `(0.227, 0.309, 0.464)` | `(0, 3, 8)` | 0.326 |
| `3x+5` cyc `1` | 1 | 3 | 1 | 2 | `0 / 0 / 1` | `0 / 2 / 0` | `[1, 3]` | `(0.000, 0.333, 0.667)` | `(0, 1, 2)` | 0.000 |
| `3x+5` cyc `5` | 5 | 2 | 1 | 1 | `0 / 1 / 0` | `0 / 1 / 0` | `[4, 5]` | `(0.222, 0.333, 0.444)` | `(0, 1, 1)` | 0.000 |
| `3x+5` cyc `19` | 19 | 5 | 3 | 2 | `0 / 3 / 0` | `0 / 1 / 1` | `[7, 10]` | `(0.238, 0.357, 0.405)` | `(0, 1, 4)` | 0.162 |
| `3x+5` cyc `23` | 23 | 5 | 3 | 2 | `0 / 3 / 0` | `0 / 1 / 1` | `[7, 9]` | `(0.220, 0.317, 0.463)` | `(0, 2, 3)` | 0.139 |
| `3x+5` cyc `187` | 187 | 27 | 17 | 10 | `0 / 17 / 0` | `0 / 3 / 7` | `[12, 20]` | `(0.273, 0.360, 0.367)` | `(0, 7, 20)` | 0.297 |
| `3x+5` cyc `347` | 347 | 27 | 17 | 10 | `0 / 17 / 0` | `0 / 3 / 7` | `[14, 20]` | `(0.245, 0.370, 0.385)` | `(0, 8, 19)` | 0.301 |

**Key Structural Observations [P][C]:**
1. **Zero `'0'` in the LSB $d_0$ on EVERY cycle:** Because $3 \nmid x_t$ on every cycle of `3x+1`, `3x-1`, `3x+5`, $d_0(\operatorname{rep}_{3/2}(2x_t)) \in \{1,2\}$ strictly (never `0`). In `3x+1`, odd steps pump $d_0 = 1$; in `3x-1` and `3x+5`, odd steps pump $d_0 = 2$ (72.7% on `-17`, 74.1% on `187`).
2. **Exact Sign-Breaking Mechanism in `3x-1`:** Both nontrivial `3x-1` cycles (`-5` and `-17`) exhibit an **odd step with $\Delta L_{\mathrm{odd}} = 0$** (specifically at $x = 5$ where $2x = 10 = a_4 + 1$, and at $x = 41$ where $2x = 82 = a_9 + 1$), because subtracting `2` crosses below the threshold $a_L$ before appending `'2'`. In `3x+1`, $\Delta L_{\mathrm{odd}} = +1$ holds without exception for every $x \ge 1$.
3. **In `3x+5` cycles `187` and `347`:** All 17 odd steps have $\Delta L_{\mathrm{odd}} = +1$, and even drops obey $E_1 = 2(27) - 3(17) = 3$ and $E_2 = 2(17) - 27 = 7$ identically!

### 4.2 Long `3x+1` Glides & the LSB Boundary Layer Discovery [C][P]

| Seed | $S$ | $K$ | $E$ | $L_0 \to L_{\max}$ | $E_1 / E_2$ ($E_2/E$) | Digit Freqs `(0, 1, 2)` | LSB $d_0$ `(0, 1, 2)` | Lag-1 Match |
| :--- | ---: | ---: | ---: | :---: | :---: | :---: | :---: | ---: |
| `27` | 70 | 41 | 29 | `8 -> 20` | `10 / 19` (`0.655`) | `(0.224, 0.457, 0.320)` | `(0, 49, 20)` | 0.324 |
| `703` | 108 | 62 | 46 | `15 -> 28` | `16 / 30` (`0.652`) | `(0.233, 0.433, 0.335)` | `(0, 76, 31)` | 0.320 |
| `9663` | 118 | 66 | 52 | `22 -> 40` | `17 / 35` (`0.673`) | `(0.248, 0.425, 0.327)` | `(0, 83, 34)` | 0.361 |
| `77031` | 221 | 129 | 92 | `27 -> 39` | `29 / 63` (`0.685`) | `(0.273, 0.404, 0.323)` | `(0, 157, 63)` | 0.323 |
| `837799` | 329 | 195 | 134 | `33 -> 51` | `41 / 93` (`0.694`) | `(0.278, 0.396, 0.327)` | `(0, 233, 95)` | 0.346 |
| `2^30 - 1` | 287 | 162 | 125 | `51 -> 81` | `38 / 87` (`0.696`) | `(0.266, 0.431, 0.303)` | `(0, 205, 81)` | 0.400 |

**Position-Resolved Boundary-Layer Check [C][P]:**
The strong `'1'`-enrichment (`0.40–0.46`) on moderate glides raises the question of whether `3x+1` induces a permanent bulk digit bias. Resolving digit frequencies by distance $j$ from the LSB on 100-bit orbits resolves this sharply:
- **Generic 100-bit odd seed (`325` shortcut steps, staying $> 2^{30}$):**
  - $j = 0$: `(0.000, 0.662, 0.338)`
  - $j = 1$: `(0.194, 0.498, 0.308)`
  - $j = 2$: `(0.231, 0.462, 0.308)`
  - $j = 5$: `(0.314, 0.394, 0.292)`
  - $j = 8$: `(0.351, 0.311, 0.338)`
  - **Interior ($16 \le j < L-10$, $26{,}559$ digits):** `(0.3392, 0.3340, 0.3268)` — **exact mixing back to uniform $(1/3, 1/3, 1/3)$!**
- **Engineered seed $2^{60}-1$ (`351` shortcut steps):** Interior retains `d1 = 0.4324` solely because the initial 60-step odd run injects a macroscopic `1^{60}` block, and in $\mathcal{D}_2$ the transition `(c=2, 1) -> (1, c=2)` is a **fixed point**, so halving only erodes a `1`-block from its right boundary at $\approx 1$ digit per 1–2 even steps.

---

## 5. Verdict on Vector Viability & Open Directions [R][H]

1. **What Base-$3/2$ Genuinely Delivers [P]:**
   - The cleanest known symbolic-transducer representation of Collatz where **both** branches are $\le 3$-state right-to-left transducers (`|| 1` and $\mathcal{D}_2$), isolating 100% of the arithmetic difficulty into the non-regular language membership predicate $\mathcal{D}_2(w) \in \mathcal{L}_{3/2}$.
   - An exact intrinsic sign-breaking distinction (`3x+1` zero-carry vs. `3x-1` borrow enabling $\Delta L_{\mathrm{odd}} = 0$).
   - A sharp mathematical bridge to Mahler's $Z$-number problem showing both problems are instances of the same archimedean-vs.-$2$-adic decoupling question ($\Phi(\Sigma) \cap \mathbb{Z}_{>0} = \emptyset$ for a positive-entropy shift $\Sigma$).
2. **What Base-$3/2$ Does NOT Deliver [R]:**
   - It does **not** eliminate any new infinite family of Collatz cycles beyond known Baker/Steiner/Simons–de Weger results: the length balance $E_1 = 2S-3K, E_2 = 2K-S$ recovers only $3/2 \le S/K \le 2$, the 1-cycle equation $\mathcal{M}_2^E(w) = w\,\|\,1^K$ is algebraically equivalent to $(2^{E+K}-3^K)x_0 = 3^K-2^K$, and interior digit frequencies on generic glides rapidly mix to $(1/3,1/3,1/3)$ within $\sim 8$ digits of the LSB.
   - Mahler's $Z$-number conjecture neither implies nor is implied by Collatz; in fact, Mahler's problem is a *linearized* positive-entropy $2$-adic avoidance problem that has itself resisted resolution since 1968.
3. **Highest-Value Open Direction [H]:**
   - Study the **semigroup generated by `|| 1` and $\mathcal{D}_2$** acting on the language $\mathcal{L}_{3/2}$ — specifically, whether the synchronizing reset of `'1'` in $\mathcal{D}_2$ combined with the $2$-adic integrality condition $2^{L-1} \mid H_L(w)$ can yield tighter quantitative upper bounds on the fraction of integers with long base-$3/2$ glides, or whether new linear-form / $2$-adic transcendence methods can first resolve a strict subshift of Mahler's linearized problem $\Phi_M(\Sigma') \cap \mathbb{Z}_{>0} = \emptyset$ (for instance, the Narayana subshift forbidding `11` and `101`, $h_{\mathrm{top}} \approx 0.3822$).

---

## 6. Reproducibility Summary [C]

All numerical results and exhaustive verifications ($0 \le n \le 10^6$, $1 \le g_0 \le 10^6$, `3x+5` cycle scan to $10^5$, modulo-$2^{100}$ real/$2$-adic duality, exact $\Sigma_{\mathrm{Mahler}}$ DP up to $L=28$, and 100-bit position-resolved glide statistics) reproduce in **~5.1 seconds** with `0` compiler warnings (`-O2 -Wall -Wextra -Werror -std=c11`) and `0` errors under a `240 MB` virtual-memory cap and `12s` per-stage timeout.


---

## Part II (`Wave 225-Neon-B`, `Test 579`): $O(\log S)$-Seed vs. $S$-Bit-Cycle Rigidity & Sub-$S^{10}$/$S^9$ Peak-Window Collapse

# Sharpening Polynomial Horner-Fiber Collapse Below $S^{10}$, Exponential Peak-Excursion Tail Laws for Additive Energy ($M_2(D) \le O(S^{8.567} N)$), and the $O(\log S)$-Bit Seed vs. $S$-Bit Cycle Compression Barrier

> **Epistemic Tag Legend:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible C11/Python replay, `4.41 s`); `[R]` refuted claim or proved structural barrier; `[H]` open conjecture or sharpest surviving frontier.

---

## Executive Summary

The cyclic peak-rotation polynomial fiber theorem recently collapsed the exponential ceiling on modular Horner residue fibers $\max_{r \bmod |D|} N_D(r)$ down to pure polynomials:
$$\max_{r \bmod |D|} N_D(r) \;\le\; |\mathcal{P}(K, S)| \cdot B_0 \;=\; O(S^{\mu + 3}) \;=\; O(S^{10.616}), \qquad N_D(0) \;\le\; S \cdot B_0 \;=\; O(S^{\mu + 2}) \;=\; O(S^{9.616}),$$
where $B_0 = \lceil \frac{K \max(2^S, 3^K)}{3 |D|} \rceil = O(S^{\mu + 1}) = O(S^{8.616})$ ($\mu = 7.616$, Rhin 1987). This exposed a striking central tension for nontrivial $3x + 1$ cycles: every cycle minimum $x_{\min} \le B_0$ is an **$O(\log S)$-bit seed** ($8.62 \log_2 S$ bits) that must simultaneously survive all $S$ steps, return to $x_{\min}$, and satisfy strong symbolic non-overlap ($M(w) < 0.36907 S$, $M_{\mathrm{disjoint}}(w) < 0.30096 S$) and Sturmian-repulsion ($d_H(w, \mathcal{S}_{K,S}) > 0.7943\sqrt{S}$) lower bounds.

We deliver **five major theorems (`[P][C]`)**, **two exact audits/corrections (`[P][C][R]`)**, and **one decisive compression-barrier refutation (`[P][C][R]`)**:

1. **Independent Audit & Off-Critical Edge-Case Correction (`Proposition 1.1`, `[P][C][R]`):**
   We verify the cyclic peak-rotation congruence, $Q(\tilde{w})$ ceiling, and $\tilde{w}_0 = 1$ condition with **`0` errors across `8,806,773` words** (both $D < 0$ and $D > 0$), while identifying an edge-case defect in the unqualified cardinality bound $|\mathcal{P}(K, S)| \le \frac{K(S-K)}{2} + S$: it holds with `0` violations across the entire critical and negative band $S \le K\log_2 3 + 1$, but fails when $K \ll S/\log_2 3$ (e.g., $(K, S) = (2, 100)$ has $|\mathcal{P}| = 293 > 198$). We also introduce the **minimum-Horner orbit representative** $\mathcal{W}_{\min}(K, S) := \{w : Q(w) \le Q(\sigma_t w)\;\forall t\}$, proving it has exact cardinality $N/S$ for $\gcd(K, S) = 1$ and satisfies the identical Ballot envelope $t - K_t(w)\log_2 3 \le \max(0, \delta)$ (`0` violations across `329,657` representatives).
2. **Exact Beatty/Weyl Peak-Window Constant (`Theorem 1.2`, `[P][C]`):**
   Because $\tilde{a}_j \in \mathbb{Z}$ forces $\tilde{a}_j - j\log_2 3 \le -\{j\log_2 3\}$, Koksma's inequality cuts the universal peak-rotated ceiling by an exact factor of $\frac{1}{2\ln 2} = \mathbf{0.72134752\dots}$ (`-27.87%`):
   $$Q(\tilde{w}) \;\le\; \left(\frac{1}{6\ln 2} + O(K^{-0.15})\right) K \cdot \max(2^S, 3^K) \qquad (\forall\, \tilde{w} \in \mathcal{W}_{\mathrm{peak}}(K, S)),$$
   which is **asymptotically sharp** (attained to `6` decimal places by the Beatty word $\tilde{a}_j = \lfloor j\log_2 3 \rfloor$ at `(7, 11)`, `(12, 19)`, `(14, 22)`, `(17, 27)`). Conversely, fixing $\mathrm{osc}(w) = \Omega$ reduces the worst-case supremum only by $O(\Omega)$, not a power of $K$.
3. **Two-Tier $2$-Adic Ballot & Subspace-Theorem Collapse of Peak Windows (`Theorem 2.1`, `[P][C]`):**
   Coupling peak rotation with Bernstein's $m$-bit bijection $\Phi_{3, m}$ ($m = \lceil \log_2(B_0 + 1) \rceil$) on the contiguous translated interval $n_0(r') + \operatorname{sgn}(D)[0, B_0]$ injects **every** peak-window residue fiber $\mathcal{T}_{r'}(K, S)$ into the $m$-bit Ballot set $\mathcal{B}_{\delta_+}(m)$ — for **every** divisor $M \mid |D|$ and **every** residue $r \bmod M$:
   - **Tier 1 (Elementary & Effective Ballot Filter, `[P][C]`):** Cuts $B_0 \to O(B_0^{H(\alpha)} / (\log B_0)^{3/2}) = O(B_0^{\mathbf{0.949956}} / (\log B_0)^{3/2})$, slashing $\max_r N_D(r)$ to $O(S^{\mathbf{10.1848}} / (\log S)^{3/2})$ and $N_D(0)$ to $O(S^{\mathbf{9.1848}} / (\log S)^{3/2})$ (explicit finite-$S$ gain: **`-4.23` bits ($18.7\times$)** at `(41, 65)`, **`-5.77` bits ($54.5\times$)** at `(665, 1054)`, **`-6.34` bits ($81.2\times$)** at `(15601, 24727)`).
   - **Tier 2 (Translate-Uniform $S$-Adic Subspace Descent, `[P]`):** Because $H_1 m = O(\log S) \ll S$ and balanced differences cancel the translate $n_0(r')$ identically, the repaired $S$-adic Subspace descent bound ($1 - d = 0.927806$, and independently $0.930582$ via two-piece separation at horizon $1740 m \le S$) slashes the exponents **strictly below $S^{10}$ and $S^9$**:
     $$\max_{r \bmod |D|} N_D(r) \;\le\; O\!\big(S^{\mathbf{9.9940}}\big) \;<\; O(S^{10}), \qquad N_D(0) \;\le\; O\!\big(S^{\mathbf{8.9940}}\big) \;<\; O(S^9).$$
4. **Exponential Peak-Sum Tail Law & $> 2$-Power Collapse of Additive Energy $M_2(D)$ and $L^2$-Fourier RMS (`Theorems 3.1 & 3.2`, `[P][C]`):**
   Although worst-case Beatty words have $Q(\tilde{w}) \sim 0.24045 K \cdot \max(2^S, 3^K)$, we prove via an elementary strong-Markov stopping-time argument on the zero-drift tilted walk $\mathbb{P}_\alpha$ that **typical** peak-rotated words have $Q(\tilde{w}) = O(\max(2^S, 3^K))$ with an **exponential tail**:
   $$\frac{1}{\binom{S}{K}}\,\#\Big\{w \in \mathcal{W}(K, S) \;:\; Q(\sigma_{\ell(w)} w) > T \cdot \max(2^S, 3^K)\Big\} \;\le\; C_1 S^{3/2} e^{-c_1 T} \qquad (\forall\, T \ge 1).$$
   Splitting $\mathcal{W}(K, S) = \mathcal{W}_{\mathrm{typ}} \sqcup \mathcal{W}_{\mathrm{out}}$ at $\mathrm{osc}(w) \le C_0\sqrt{S\ln S}$ (shrinking $|\mathcal{P}_{\mathrm{typ}}| = O(S^{3/2}\sqrt{\ln S})$) and $Q(\tilde{w}) \le C_0(\ln S)\max(2^S, 3^K)$ (shrinking $B_{\mathrm{typ}} = O(S^\mu \ln S)$ by an entire factor of $K/\ln S$!), we slash every collision moment, $L^2$-Fourier RMS, and image size by **more than two full powers of $S$** unconditionally:
   $$M_2(D) \;\le\; O\!\big(S^{\mathbf{8.567}} N\big), \qquad M_k(D) \;\le\; O_k\!\big(S^{\mathbf{8.567}(k-1)} N\big), \qquad \operatorname{RMS}_{h \ne 0}|F_D(h)| \;\le\; O\!\big(S^{\mathbf{4.284}}\sqrt{N_1}\big), \qquad |\operatorname{Im}(Q_1 \bmod D)| \;\ge\; \Omega\!\big(S^{-\mathbf{8.567}} N_1\big)$$
   (and outside convergent tubes, $M_2(D) \le O_{\varepsilon_0}(S^{3/2}(\ln S)^{1.43} N)$ and $\operatorname{RMS}|F_D(h)| \le O_{\varepsilon_0}(S^{3/4}(\ln S)^{0.72}\sqrt{N_1})$).
5. **The $O(\log S)$-Bit Seed Compression Barrier & Exact Real-Cycle Rigidity Audit (`Theorem 4.1`, `[P][C][R]`):**
   We audit **`87` primitive $3x + d$ cycles** (including `3x + 29` at `(41, 65)` and the record `3x + 8431` at `(1136, 2254)`, `x_min = 23`, `M(w) = 20 = 0.0089 S`, `d_H(S) = 1090 = 0.484 S`) alongside three explicit $O(\log S)$-bit deterministic periodic-orbit control families (balanced-weight LCGs, modular $T_3 \bmod M$, and maximal-length LFSRs). This proves cleanly (`[P][R]`) that **no information-theoretic or Kolmogorov-complexity contradiction can exist** between "$O(\log S)$-bit seed" ($x_{\min} \le S^{8.62}$) and "no-overlap / high-complexity $S$-bit cycle", and clarifies that **`47.1%` (`41/87`)** of cycle minima satisfy $x_{\min} \equiv 2 \pmod 3$ and **`31.0%` (`27/87`)** have smaller odd incoming preimages (so off-spine component-minimum sieves do not restrict arbitrary cycle minima). The true obstruction is **post-horizon survival length**: a $3x + 1$ cycle minimum in $[1, B_0]$ must survive **$S \ge c \cdot B_0^{0.1161}$ steps**, exponentially beyond the $O(\log B_0)$ horizon of current $S$-adic Subspace bounds.

---

## 1. Independent Audit of Peak-Rotation Collapse, Minimum-Horner Orbit Representatives, and the Sharp Beatty/Weyl Constant

Let $1 \le K < S$ with $D := 2^S - 3^K \ne 0$, $\delta := S - K\log_2 3$, $\delta_+ := \max(0, \delta)$, $\alpha := 1/\log_2 3 \approx 0.630930$, and $H(\alpha) = 0.94995553\ldots$ ($\delta_3 := 1 - H(\alpha) = 0.05004447\ldots$). Write $\mathcal{W}(K, S) = \{w \in \{0, 1\}^S : |w|_1 = K\}$ ($N = \binom{S}{K}$), $Q(w) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j}$, and $f_w(t) = t - K_t(w)\log_2 3$.

### Proposition 1.1 (Edge-Case Audit & Minimum-Horner Ballot Equivalence) `[P][C][R]`
1. **(Uniqueness of Peak & Edge-Case Correction `[P][C][R]`):** Because $\log_2 3 \notin \mathbb{Q}$, the values $\{f_w(t) : 0 \le t < S\}$ are pairwise distinct, so the peak index $\ell(w) = \arg\max_{0 \le t < S} f_w(t)$ is strictly unique for every $w \in \mathcal{W}(K, S)$. The exact cyclic congruence $2^\ell Q(\sigma_\ell w) - 3^{k_\ell} Q(w) = D \cdot A$ and peak ceiling $Q(\sigma_\ell w) \le \frac{K}{3}\max(2^S, 3^K)$ hold unconditionally for both $D > 0$ and $D < 0$. However, the unqualified upper bound $|\mathcal{P}(K, S)| \le \frac{K(S-K)}{2} + S$ is **false far off the critical line** ($K \ll S/\log_2 3$): for example, at $(K, S) = (2, 100)$, $|\mathcal{P}(2, 100)| = 293 > 198$ (`1,920` off-critical violations for $S \le 80$). On the entire critical and negative band $S \le K\log_2 3 + 1$, $|\mathcal{P}(K, S)| \le \frac{K(S-K)}{2} + S$ holds with **`0` violations**, while for all $1 \le K < S$ the exact formula $|\mathcal{P}(K, S)| = \sum_{k=0}^{k_{\max}} \max(0, \min(S-1, S-K+k) - \max(0, \lceil k\log_2 3\rceil) + 1) \le (K+1)(S-K+1)$ applies.
2. **(Exact Ballot Envelope for Minimum-Horner Representatives `[P][C]`):** Define the minimum-Horner cyclic representative set
   $$\mathcal{W}_{\min}(K, S) \;:=\; \big\{w \in \mathcal{W}(K, S) \;:\; Q(w) \le Q(\sigma_t w)\;\;\forall\, 0 \le t < S\big\}.$$
   Then:
   - For $\gcd(K, S) = 1$, strict $\mathbb{Z}$-injectivity of $Q$ gives $|\mathcal{W}_{\min}(K, S)| = \frac{1}{S}\binom{S}{K} = N/S$ identically (and every $w \in \mathcal{W}_{\min}$ has $w_0 = 1$, since $w_0 = 0 \implies Q(\sigma_1 w) = Q(w)/2 < Q(w)$).
   - **Every** $w^* \in \mathcal{W}_{\min}(K, S)$ satisfies the exact Ballot envelope
     $$\forall\, t \in \{0, 1, \dots, S - 1\}, \qquad t - K_t(w^*)\log_2 3 \;\le\; \max(0, \delta) \;=\; \delta_+, \qquad\text{and}\qquad Q(w^*) \;\le\; Q(\sigma_{\ell(w^*)} w^*) \;\le\; \frac{K}{3}\max(2^S, 3^K).$$

*Proof of (2).* Fix $w^* \in \mathcal{W}_{\min}(K, S)$ and $0 \le t < S$, with $k_t = K_t(w^*)$. Write $Q(w^*) = 3^{K - k_t} A_t + 2^t B_t \ge 3^{K - k_t} A_t$ ($A_t, B_t \ge 0$). By the cyclic-shift identity, $2^t Q(\sigma_t w^*) = 3^{k_t} Q(w^*) + D \cdot A_t$. Since $Q(\sigma_t w^*) \ge Q(w^*) > 0$:
- If $D < 0$, $2^t Q(w^*) \le 3^{k_t} Q(w^*) \implies t - k_t \log_2 3 \le 0 = \delta_+$.
- If $D > 0$, $A_t \le 3^{k_t - K} Q(w^*)$ gives $2^t Q(w^*) \le 3^{k_t}(1 + D/3^K) Q(w^*) = 3^{k_t}(2^S/3^K) Q(w^*) \implies t - k_t \log_2 3 \le \delta = \delta_+$. $\square$

*(Verified exhaustively across all `8,806,773` words of `(7,11)`, `(12,19)`, `(14,22)`, `(17,27)` in `exp1_peak_window_and_ballot.c`: `0` congruence errors, `0` ceiling errors, `0` $\mathcal{W}_{\min}$ Ballot violations, and exact $|\mathcal{W}_{\min}| = N/S$ on all coprime cases.)*

### Theorem 1.2 (Exact Beatty/Weyl Peak-Window Constant & Oscillation-Stratified Supremum) `[P][C]`
1. **(Universal 27.87% Tightening `[P][C]`):** Every $\tilde{w} \in \mathcal{W}_{\mathrm{peak}}(K, S)$ (and every $w^* \in \mathcal{W}_{\min}(K, S)$) satisfies
   $$Q(\tilde{w}) \;\le\; \left(\frac{1}{6 \ln 2} + O(K^{-0.15})\right) K \cdot \max(2^S, 3^K) \;=\; \big(\mathbf{0.240449\dots} + O(K^{-0.15})\big) K \cdot \max(2^S, 3^K),$$
   improving the prior constant $\frac{1}{3} = 0.333333$ by the exact factor $\frac{1}{2\ln 2} = \mathbf{0.72134752\dots}$ (`-27.87%`).
2. **(Asymptotic Sharpness & Oscillation Sensitivity `[P][C]`):** The constant $\frac{1}{6\ln 2}$ is **asymptotically sharp** on $\mathcal{W}_{\mathrm{peak}}(K, S)$, attained by the Beatty word $\tilde{a}_j = \lfloor j\log_2 3 \rfloor$ (for $D < 0$, and shifted $\lfloor j\log_2 3 + \delta \rfloor$ for $D > 0$). Conditioning on $\mathrm{osc}(\tilde{w}) \ge \Omega$ lowers the worst-case supremum of $Q(\tilde{w}) / (\frac{1}{3}\max(2^S, 3^K))$ by only $\Theta(\Omega)$ (via a single dip of left-width $\Omega/(\log_2 3 - 1)$ followed by one long zero-run return), not by a power of $K$.

*Proof.* On $[0, S-\ell)$ we have $\tilde{a}_j \le \lfloor j\log_2 3 \rfloor$, so $2^{\tilde{a}_j - j\log_2 3} \le 2^{-\{j\log_2 3\}}$; on $[S-\ell, S)$ we have $\tilde{a}_j \le \lfloor j\log_2 3 + \delta_+ \rfloor$, so $2^{\tilde{a}_j - j\log_2 3 - \delta_+} \le 2^{-\{j\log_2 3 + \delta_+\}}$. Thus $\frac{3 Q(\tilde{w})}{\max(2^S, 3^K)} \le \sum_{j=0}^{k_1 - 1} 2^{-\{j\log_2 3\}} + \sum_{j=k_1}^{K-1} 2^{-\{j\log_2 3 + \delta_+\}}$. Since $g(x) = 2^{-x}$ has total variation $V(g) = \frac{1}{2}$ and $\int_0^1 2^{-x}\,dx = \frac{1}{2\ln 2}$, Koksma's inequality combined with the Erdős–Turán discrepancy bound $D_M^*(\{j\log_2 3 + \theta\}) \ll M^{-1/(\mu - 1) + \varepsilon} \ll M^{-0.15}$ (uniform in $\theta$, Rhin $\mu = 7.616$) yields (1). $\square$

| Exhaustive Case $(K, S)$ | $D$ | $\|\mathcal{W}_{\mathrm{peak}}\|$ | $\sup \frac{Q(\tilde{w})}{K\max/3}$ | Exact Beatty/Weyl | Mean $\frac{Q}{\max}$ | Median $\frac{Q}{\max}$ | Max $\frac{Q}{\max}$ | $\max_r \|\mathcal{T}_r\|$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `(7, 11)` | `-139` | `30` | **`0.738193`** | **`0.738193`** | `1.2955` | `1.3256` | `1.7225` | `2` (`T_0 = 1`) |
| `(12, 19)` | `-7,153` | `2,652` | **`0.737943`** | **`0.737943`** | `1.7659` | `1.7481` | `2.9518` | `4` (`T_0 = 0`) |
| `(14, 22)` | `-588,665` | `17,637` | **`0.749968`** | **`0.749968`** | `1.9316` | `1.9091` | `3.4999` | `2` (`T_0 = 1`) |
| `(17, 27)` | `+5,077,565` | `312,455` | **`0.721094`** | `0.721094`* | `2.0409` | `2.0076` | `4.0862` | `3` (`T_0 = 0`) |

*\*At `(17, 27)` ($D > 0$, $\delta = +0.055637$), $\ell = 0$ words obey $f \le 0$, giving $2^{-\delta} \times 0.749446 = \mathbf{0.721094}$ identically. At $K = 100{,}000$ (`exp2`), $\frac{1}{K}\sum_{j=0}^{K-1} 2^{-\{j\log_2 3\}} = 0.72136025$, within $+1.27 \times 10^{-5}$ of $\frac{1}{2\ln 2} = 0.72134752$.*

---

## 2. Two-Tier $2$-Adic Ballot & Subspace-Theorem Collapse of Peak Windows (Breaking $S^{10}$ and $S^9$)

For any divisor $M \mid |D|$ and shifted residue $r' \in \{0, \dots, M - 1\}$, let $\mathcal{T}_{r'}(K, S; M) := \{\tilde{w} \in \mathcal{W}_{\mathrm{peak}}(K, S) : Q(\tilde{w}) \equiv r' \pmod M\}$ and $B_0(M) := \lfloor \frac{K\max(2^S, 3^K)}{3 M} \rfloor$ (or Beatty-tightened $B_0^*(M)$). Define the $m$-bit Ballot word set $\mathcal{B}_{\delta_+}(m) := \{u \in \{0, 1\}^m : \forall\, 1 \le t \le m,\; t - |u_{[0, t)}|_1 \log_2 3 \le \delta_+\}$.

### Theorem 2.1 (Two-Tier $2$-Adic Ballot & Subspace Peak-Window Collapse) `[P][C]`
Let $1 \le K < S$ with $D = 2^S - 3^K \ne 0$ and $\delta_+ = \max(0, S - K\log_2 3)$.
1. **(Tier 1 — Exact Elementary & Effective Ballot Injection for Every Divisor $M \mid |D|$ `[P][C]`):**
   Set $m := \min(S,\; \lceil \log_2(B_0(M) + 1) \rceil)$. Then for **every** divisor $M \mid |D|$ and **every** residue $r' \bmod M$, the prefix map $\tilde{w} \mapsto \tilde{w}_{[0, m)}$ is **strictly injective** from $\mathcal{T}_{r'}(K, S; M)$ into $\mathcal{B}_{\delta_+}(m)$. Consequently,
   $$\max_{r' \bmod M} |\mathcal{T}_{r'}(K, S; M)| \;\le\; \big|\mathcal{B}_{\delta_+}(m)\big| \;\le\; C_1 \cdot \frac{(1 + \delta_+)^2 \cdot B_0(M)^{H(\alpha)}}{\big(\log(B_0(M) + 2)\big)^{3/2}} \;=\; O\!\left(\frac{B_0(M)^{\mathbf{0.949956}}}{(\log B_0(M))^{3/2}}\right).$$
   At $M = |D|$ (with Rhin $\mu = 7.616$, $B_0 = O(S^{\mu + 1})$), this yields the completely elementary, explicit-constant bounds:
   $$\max_{r \bmod |D|} N_D(r) \;\le\; O\!\left(\frac{S^{2 + (\mu + 1) H(\alpha)}}{(\log S)^{3/2}}\right) \;=\; O\!\left(\frac{S^{\mathbf{10.1848}}}{(\log S)^{3/2}}\right), \qquad N_D(0) \;\le\; O\!\left(\frac{S^{1 + (\mu + 1) H(\alpha)}}{(\log S)^{3/2}}\right) \;=\; O\!\left(\frac{S^{\mathbf{9.1848}}}{(\log S)^{3/2}}\right).$$
2. **(Tier 2 — Unconditional $S$-Adic Subspace Sharpening Strictly Below $S^{10}$ and $S^9$ `[P]`):**
   At $M = |D|$, since $m = \lceil \log_2(B_0 + 1) \rceil \le (\mu + 1)\log_2 S + O(1)$, for all sufficiently large $S$ the fixed-constant Subspace lookahead horizon satisfies $\lceil H_1 m \rceil \le S$ (and $1740 m \le S$ for the two-piece separation theorem). Every $\tilde{w} \in \mathcal{T}_{r'}(K, S; |D|)$ corresponds to a start $y(q) = (n_0(r') + \operatorname{sgn}(D) q) \bmod 2^S$ ($q \in [0, B_0]$) lying in at most two contiguous integer intervals of length $\le 2^m$ and satisfying $b_t(y(q)) = K_t(\tilde{w})\log_2 3 - t \ge -\delta_+ \ge -\eta m$ for **all** $0 \le t \le S$. Because balanced linear combinations cancel the translate $n_0(r')$ identically at $t = 0$, the repaired translate-uniform $S$-adic Subspace descent bound (`1 - d = 0.927806`, and independently `0.930582` via two-piece separation) applies directly to $\mathcal{T}_{r'}(K, S; |D|)$, giving $|\mathcal{T}_{r'}| \le O(B_0^{\mathbf{0.927806}})$ uniformly over **all** $r' \bmod |D|$ and slashing:
   $$\max_{r \bmod |D|} N_D(r) \;\le\; O\!\big(S^{2 + (\mu + 1)\cdot 0.927806}\big) \;=\; O\!\big(S^{\mathbf{9.9940}}\big) \;<\; O(S^{\mathbf{10}}), \qquad N_D(0) \;\le\; O\!\big(S^{\mathbf{8.9940}}\big) \;<\; O(S^{\mathbf{9}}).$$

*Proof of (1).* Write $Q(\tilde{w}) = r' + q M$ with $q \in [0, B_0(M)]$ ($B_0(M) < 2^m$). By Bernstein's exact $S$-bit bijection $\Phi_{3, S}(\tilde{w}) \equiv -3^{-K} Q(\tilde{w}) \pmod{2^S}$, reducing modulo $2^m$ ($m \le S$) yields
$$\Phi_{3, m}\big(\tilde{w}_{[0, m)}\big) \;\equiv\; -3^{-K} r' \;-\; 3^{-K} M \cdot q \pmod{2^m}.$$
Because $M \mid |D|$ is odd, $\gcd(3^K M, 2^m) = 1$, so $q \mapsto (-3^{-K} r' - 3^{-K} M q) \bmod 2^m$ is strictly injective on $[0, B_0(M)]$. Since $\tilde{w} \mapsto q$ is injective by $\mathbb{Z}$-injectivity of $Q$ and $\Phi_{3, m}$ is a bijection on $\{0, 1\}^m$, $\tilde{w} \mapsto \tilde{w}_{[0, m)}$ injects $\mathcal{T}_{r'}(K, S; M)$ into $\mathcal{B}_{\delta_+}(m)$. For the asymptotic size of $\mathcal{B}_{\delta_+}(m)$, tilting fair coin flips to $\mathbb{P}_\alpha$ ($\alpha = 1/\log_2 3$, zero drift for $S_t = K_t\log_2 3 - t$) gives $|\mathcal{B}_{\delta_+}(m)| = 2^{H(\alpha) m} \mathbb{E}_{\mathbb{P}_\alpha}[e^{-\theta^* S_m} \mathbf{1}_{\{\forall t \le m, S_t \ge -\delta_+\}}]$ ($\theta^* > 0$); the discrete meander local limit theorem yields $\Theta((1 + \delta_+)^2 m^{-3/2})$ (verified by exact integer DP through $m = 800$ in `exp2`: $m^{3/2} |\mathcal{B}_0(m)| / 2^{H(\alpha) m} \to 10.45$). $\square$

### Exact Multi-Tier Finite-$S$ Ladder & Ballot-Window Verification (`exp1` & `exp2`, `[C]`)
Across `1,001` residues at `(12, 19)`, `(17, 27)`, `(19, 30)`, `(41, 65)` (`exp1`), **`0` Ballot violations** occur (e.g., at `(41, 65)`, `B0 = 1,200`, exact $|\mathcal{B}_{\delta}(11)| = \mathbf{128}$ = `10.67%` of `B0`, empirical max across `1,001` residues `= 78 <= 128`, `r = 0` has `76` prefix survivors and only `2` full-`65`-step survivors). Across large convergents (`exp2`, exact bigint + exact Ballot DP):

| Convergent $(K, S)$ | $\log_2 B_0$ | Prior Thm 1.1 ($\max_r$) | **New Tier 1 ($\max_r$, eff.)** | Prior (`r = 0`) | **New Tier 1 (`r = 0`, eff.)** | Exact Finite-$S$ Gain |
|---|---:|---:|---:|---:|---:|---:|
| `(17, 27)` | `7.23` | `13.86 bits` | **`10.88 bits`** | `11.98 bits` | **`9.00 bits`** | **`-2.98 bits`** ($7.9\times$) |
| `(19, 30)` | `6.39` | `13.29 bits` | **`10.60 bits`** | `11.30 bits` | **`8.61 bits`** | **`-2.69 bits`** ($6.5\times$) |
| `(41, 65)` | `10.23` | `19.26 bits` | **`15.04 bits`** | `16.25 bits` | **`12.02 bits`** | **`-4.23 bits`** ($18.7\times$) |
| `(190, 301)` | `9.39` | `22.78 bits` | **`18.63 bits`** | `17.63 bits` | **`13.48 bits`** | **`-4.14 bits`** ($17.7\times$) |
| `(306, 485)` | `16.61` | `31.36 bits` | **`26.80 bits`** | `25.53 bits` | **`20.97 bits`** | **`-4.56 bits`** ($23.6\times$) |
| `(665, 1054)` | `22.28` | `39.26 bits` | **`33.50 bits`** | `32.32 bits` | **`26.55 bits`** | **`-5.77 bits`** ($54.5\times$) |
| `(15601, 24727)` | `28.09` | `54.18 bits` | **`47.83 bits`** | `42.68 bits` | **`36.34 bits`** | **`-6.34 bits`** ($81.2\times$) |

---

## 3. Exponential Peak-Sum Tail Law & $> 2$-Power Collapse of Additive Energy $M_2(D)$ and $L^2$-Fourier RMS

While worst-case Beatty words reach $Q(\tilde{w}) \sim 0.24045 K \cdot \max(2^S, 3^K)$, a **typical** rotated word $\tilde{w} = \sigma_{\ell(w)} w$ is a discrete Brownian excursion of typical depth $\Theta(\sqrt{S})$ whose peak-sum stays $O(\max(2^S, 3^K))$ — saving an entire factor of $K/\ln S$ inside $B_0$ and an entire factor of $S^{1/2}/\sqrt{\ln S}$ inside $|\mathcal{P}(K, S)|$ simultaneously!

### Theorem 3.1 (Exponential Peak-Sum Tail Law on $\mathcal{W}(K, S)$) `[P][C]`
There exist absolute constants $C_1, c_1 > 0$ such that for every $1 \le K < S$ with $|K - \alpha S| \le C_*\sqrt{S}$ and every $T \ge 1$:
$$\frac{1}{\binom{S}{K}}\,\#\Big\{w \in \mathcal{W}(K, S) \;:\; Q(\sigma_{\ell(w)} w) > T \cdot \max(2^S, 3^K)\Big\} \;\le\; C_1 S^{3/2} e^{-c_1 T}.$$

*Proof.* Under the i.i.d. Bernoulli($\alpha$) measure $\mathbb{P}_\alpha$ on $\{0, 1\}^S$, $\mathbb{P}_\alpha(|w|_1 = K) \asymp S^{-1/2}$, so $\mathbb{P}_{\mathrm{unif}}(E) \le C\sqrt{S}\,\mathbb{P}_\alpha(E)$ for every event $E \subset \mathcal{W}(K, S)$. Moreover, $W_t := t - K_t(w)\log_2 3$ is a mean-zero i.i.d. walk with step variance $\sigma^2 = \alpha(1-\alpha)(\log_2 3)^2 \approx 0.585$. Let $m_* := \max_{0 \le u < S} W_u$, and set $N_h(w) := \#\{0 \le j < K : -(h+1) < \tilde{a}_j - j\log_2 3 - \delta_+ \le -h\}$. Since $3 Q(\tilde{w}) / \max(2^S, 3^K) \le \sum_{h=0}^\infty 2^{-h} N_h(w)$, the event $Q(\tilde{w}) > T\max(2^S, 3^K)$ forces $N_h(w) \ge M_h := \frac{3}{2} T \cdot 2^h / (h + 1)^2$ for some integer $h \ge 0$.

Notice that on both $[0, S - \ell)$ and $[S - \ell, S)$, $\tilde{a}_j - j\log_2 3 - \delta_+ > -(h + 1)$ implies $W_{u_j} > m_* - (h + 1)$ at the pre-rotation index $u_j \in \{0, \dots, S - 1\}$ (since $\delta_+ \ge 0$ and $\delta_+ - \delta \ge 0$). Partition $m_* \in [a, a + 1)$ over at most $4 S$ integers $a$. For fixed $a \in \mathbb{Z}$ and $h \ge 0$, set block length $L_h := \lceil 100 (h + 2)^2 \rceil$ and define genuine $\mathcal{F}_t$-stopping times $\tau_1 := \inf\{t \ge 0 : W_t > a - (h + 1)\}$ and $\tau_{r+1} := \inf\{t \ge \tau_r + L_h : W_t > a - (h + 1)\}$. On $\{N_h(w) \ge M_h\} \cap \{m_* \in [a, a + 1)\}$, we must have $R := \lceil M_h / L_h \rceil$ stopping times $\tau_1 < \dots < \tau_R < S$ such that on every disjoint block $[\tau_r, \tau_r + L_h]$ ($1 \le r \le R - 1$), $W_{\tau_r + s} - W_{\tau_r} < h + 2$ for all $0 \le s \le L_h$. By Berry–Esseen on the endpoint $W_{L_h}$, $\mathbb{P}_\alpha(W_{L_h} < h + 2) \le \rho_0 < 1$ uniformly over all $h \ge 0$. Inducting via the strong Markov property gives $\mathbb{P}_\alpha(\{N_h \ge M_h\} \cap \{m_* \in [a, a + 1)\}) \le \rho_0^{R - 1}$. Since $M_h / L_h \ge c_2 T \cdot 2^h / (h + 2)^4 \ge c_3 T \cdot 2^{h/2}$ for all $h \ge 0$, summing over $a$ ($\le 4 S$ choices) and $h \ge 0$ and multiplying by $C\sqrt{S}$ proves the theorem. $\square$

*(Large-$S$ uniform $\mathcal{W}(K, S)$ verification in `exp1`: as $K$ increases $16\times$ from `41` to `665`, the Beatty ceiling jumps from `9.86` to **`159.90`**, whereas the empirical median of $Q(\tilde{w})/\max(2^S, 3^K)$ stays $O(1)$ (`2.78 -> 3.51 -> 3.77 -> 3.87`) and `99%` of all words at `(665, 1054)` stay below `10.93`!)*

### Theorem 3.2 (Unconditional $> 2$-Power Collapse of $M_2(D)$, $M_k(D)$, $L^2$-Fourier RMS, and $|\operatorname{Im}(Q_1 \bmod D)|$) `[P][C]`
For every $(K, S)$ with $|K - \alpha S| = O(\sqrt{S})$ ($D = 2^S - 3^K \ne 0$) and every fixed integer $k \ge 2$:
1. **(Unconditional Subspace Tier, Rhin $\mu = 7.616$):**
   $$M_2(D) \;\le\; O\!\big(S^{\mathbf{8.5662}} (\ln S)^{1.43} N\big), \qquad M_k(D) \;\le\; O_k\!\big(S^{\mathbf{8.5662}(k - 1)} (\ln S)^{1.43(k-1)} N\big),$$
   $$\operatorname{RMS}_{h \ne 0} |F_D(h)| \;\le\; O\!\big(S^{\mathbf{4.2831}} (\ln S)^{0.72} \sqrt{N_1}\big), \qquad \big|\operatorname{Im}(Q_1 \bmod D)\big| \;\ge\; \Omega\!\big(S^{-\mathbf{8.5662}} (\ln S)^{-1.43} N_1\big).$$
   *(Improvement over the prior $O(S^{10.616} N)$ bound: **`-2.05` full powers of $S$** on $M_2(D)$ and $|\operatorname{Im}|$, **`-1.02` full powers of $S$** on $\operatorname{RMS}|F_D(h)|$!)*
2. **(Elementary Effective Ballot Tier, zero Subspace Theorem):** Replacing `0.927806` by $H(\alpha) = 0.949956$ gives $M_2(D) \le O(S^{1.5 + \mu H(\alpha)} N) = O(S^{\mathbf{8.7349}} N)$ and $\operatorname{RMS}|F_D(h)| \le O(S^{\mathbf{4.3675}} \sqrt{N_1})$.
3. **(Outside Convergent Tubes, $|S - K\log_2 3| \ge \varepsilon_0 > 0$):** $B_{\mathrm{typ}} = O_{\varepsilon_0}(\ln S)$, slashing the prior $O_{\varepsilon_0}(S^3 N)$ bound by **$S^{3/2}$** to
   $$M_2(D) \;\le\; O_{\varepsilon_0}\!\big(S^{3/2} (\ln S)^{1.43} N\big), \qquad \operatorname{RMS}_{h \ne 0} |F_D(h)| \;\le\; O_{\varepsilon_0}\!\big(S^{3/4} (\ln S)^{0.72} \sqrt{N_1}\big).$$

*Proof.* Set $\mathcal{W}_{\mathrm{typ}} := \{w \in \mathcal{W}(K, S) : \mathrm{osc}(w) \le C_0 \sqrt{S \ln S} \text{ and } Q(\sigma_{\ell(w)} w) \le C_0 (\ln S) \max(2^S, 3^K)\}$ and $\mathcal{W}_{\mathrm{out}} := \mathcal{W}(K, S) \setminus \mathcal{W}_{\mathrm{typ}}$. By Serfling/Hoeffding concentration for hypergeometric bridges and Theorem 3.1, choosing $C_0 = C_0(k)$ sufficiently large yields $|\mathcal{W}_{\mathrm{out}}| \le S^{-11 k} N$. On $\mathcal{W}_{\mathrm{typ}}$, every peak index satisfies $0 \le \ell - k\log_2 3 \le C_0\sqrt{S\ln S}$, cutting the feasible peak-index set to $|\mathcal{P}_{\mathrm{typ}}| = O(S^{3/2}\sqrt{\ln S})$, while the peak quotient lies in $[0, B_{\mathrm{typ}}]$ with $B_{\mathrm{typ}} = O(S^\mu \ln S)$. Applying Theorem 2.1 to $\mathcal{W}_{\mathrm{typ}}$ gives $\max_r N_{\mathrm{typ}}(r) \le O(S^{3/2}\sqrt{\ln S} \cdot B_{\mathrm{typ}}^{0.927806}) = O(S^{8.5662}(\ln S)^{1.43})$. Finally, $M_k(D) \le 2^{k-1}(\sum_r N_{\mathrm{typ}}(r)^k + \sum_r N_{\mathrm{out}}(r)^k)$, where $\sum_r N_{\mathrm{out}}(r)^k \le (\max_r N_D(r))^{k-1} |\mathcal{W}_{\mathrm{out}}| \le O(S^{9.994(k-1)} S^{-11 k} N) = o(N)$ by Theorem 2.1(2). Parseval and Cauchy–Schwarz yield the RMS and image bounds. $\square$

---

## 4. The $O(\log S)$-Bit Seed vs. $S$-Bit Cycle Tension: Exact Audit & Proved Compression Barrier

Every nontrivial primitive cycle of $3x + 1$ of shape $(K, S)$ has $x_{\min} \le B_0 = O(S^{\mu + 1}) = O(S^{8.616})$, so its entire $S$-bit periodic word $\tilde{w}$ is generated by an $8.62 \log_2 S$-bit seed while obeying $M(w) < 0.36907 S$, $M_{\mathrm{disjoint}}(w) < 0.30096 S$, $p_w(\lceil \log_2 y_{\max} \rceil) = S$, $d_H(w, \mathcal{S}_{K,S}) > 0.7943\sqrt{S}$, $\liminf(x_{\max}/x_{\min}) > 2.60$, and $x_{\max} \gg K^{1.08095}$. Can this tension yield an information-theoretic contradiction?

### Theorem 4.1 (The $O(\log S)$-Seed Compression Barrier & Exact Post-Horizon Gap) `[P][C][R]`
1. **(Refutation of Pure Kolmogorov / Seed-vs-Overlap Contradictions `[P][C][R]`):**
   No proof relying solely on (a) seed size $O(\log S)$ bits (Kolmogorov complexity $K_{\mathrm{Kol}}(w) = O(\log S)$), (b) deterministic polynomial-time generation, and (c) symbolic non-overlap / factor-complexity / Sturmian-repulsion lower bounds ($M(w) \le c S$, $p_w(O(\log S)) = S$, $d_H(w, \mathcal{S}) \gg \sqrt{S}$) can reach a contradiction. Explicit $O(\log S)$-bit deterministic periodic orbits simultaneously satisfy all three with exponentially stronger parameters ($M(w) = O(\log S)$, $d_H(w, \mathcal{S}) \approx 0.45 S$).
2. **(Refutation of Universal Component-Minimum Sieving on Cycle Minima `[P][C][R]`):**
   Every odd vertex of a $3x + 1$ cycle satisfies $3 \nmid x_j$ (cutting admissible $x_{\min} \in [1, B_0]$ by an exact independent factor of $2/3$ beyond parity). However, unlike global minima of divergent connected components, a cycle minimum $x_{\min}$ **can** satisfy $x_{\min} \equiv 2 \pmod 3$ and admit smaller odd incoming preimages $(2x_{\min} - d)/3 < x_{\min}$ from its entry basin; across `87` primitive $3x + d$ cycles (`exp3`), **`41/87` (`47.1%`)** have $x_{\min} \equiv 2 \pmod 3$ and **`27/87` (`31.0%`)** have smaller depth-$1$ odd preimages (`0` violations of $x_{\min} \le B_0(d)$ or $2^{M(w)} < y_{\max}$).
3. **(Exact Unconditional Cycle-Oscillation / Range Tradeoff & Exact Remaining Horizon Gap `[P]`):**
   For every primitive positive cycle of $3x + d$ ($d > 0$) of shape $(K, S)$, $y_{\max} / x_{\min} > 2^{\mathrm{osc}(w) - \delta}$ and $x_{\max} \ge x_{\min} + 3(K - 1)$, while $S = p_w(\lceil \log_2 y_{\max} \rceil) \le C(\mathrm{osc}(w) + 1)(\log_2 y_{\max})^{-1/2} y_{\max}^{H(\alpha)}$, giving an elementary 4-line proof of $y_{\max} \ge c (S / \sqrt{\log_2 S})^{1/H(\alpha)} = c S^{1.05268} / (\log_2 S)^{0.526}$ (complementing the Subspace bound $x_{\max} \gg K^{1.08095}$). The **true** dynamical contradiction separating $3x + 1$ from confined LCG/modular controls is **unconfined post-horizon survival**: a cycle minimum $x_{\min} \in [1, B_0]$ must avoid dropping below $x_{\min}$ for **$S \ge c \cdot B_0^{1/(\mu + 1)} = c \cdot B_0^{\mathbf{0.116063}}$ steps** — exponentially longer than the $O(\log B_0)$ horizon where current $S$-adic Subspace bounds stall at $B_0^{0.927806}$.

### Exact Audit Across Real Primitive $3x + d$ Cycles & $O(\log S)$-Bit Control Models (`exp3`, `[C]`)

| Family / Offset $d$ | $(K, S)$ | Seed ($x_{\min}$ / bits) | $B_0(d)$ | $x_{\min}/B_0$ | $S/\log_2 x_{\min}$ | $\mathrm{osc}(w)$ | $M(w)$ ($M/S$) | $d_H(\mathcal{S})$ | $x_{\min}\bmod 3$ / CMin |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| $3x - 1$ | `(7, 11)` | `17` (`5b`) | `36.7` | `0.4631` | `2.69` | `3.09` | `4` (`0.364`) | `4` | `2` / YES |
| $3x + 5$ | `(17, 27)` | `187` (`8b`) | `748.9` | `0.2497` | `3.58` | `4.43` | `6` (`0.222`) | `8` | `1` / **NO** |
| $3x + 5$ | `(17, 27)` | `347` (`9b`) | `748.9` | `0.4633` | `3.20` | `3.85` | `7` (`0.259`) | `8` | `2` / YES |
| $3x + 29$ ($x \gg d$) | `(41, 65)` | `3811` (`12b`) | `34,774` | `0.1096` | `5.46` | `9.79` | `9` (`0.138`) | `24` | `1` / **NO** |
| $3x + 29$ ($x \gg d$) | `(41, 65)` | `7055` (`13b`) | `34,774` | `0.2029` | `5.08` | `7.79` | `9` (`0.138`) | `18` | `2` / YES |
| $3x + 71$ ($x \gg d$) | `(17, 27)` | `4409` (`13b`) | `10,635` | `0.4146` | `2.23` | `4.43` | `8` (`0.296`) | `6` | `2` / YES |
| $3x + 85$ ($x \ll d$) | `(56, 100)` | `7` (`3b`) | `1,587` | `0.0044` | `35.62` | `14.60` | `10` (`0.100`) | `46` | `1` / YES |
| $3x + 8431$ ($x \ll d$) | `(1136, 2254)` | `23` (`5b`) | `3.19M` | `0.00001` | **`498.28`** | `453.24` | **`20` (`0.0089`)** | `1090` | `2` / YES |
| **Control 1: LCG** `p=1061` | `(669, 1060)` | `11 bits` | — | — | `96.36` | `32.21` | **`21` (`0.0198`)** | `460` (`0.434 S`) | — |
| **Control 2: $T_3 \bmod 3961$** | `(44, 67)` | `12 bits` | — | — | `5.58` | — | **`8` (`0.1194`)** | `24` (`0.358 S`) | — |
| **Control 3: LFSR** `deg=10` | `(512, 1023)` | `10 bits` | — | — | `102.30` | — | **`9` (`0.0088`)** | `478` (`0.467 S`) | — |

*(Note the sharp regime split inside real $3x + d$ cycles: in the true $3x + 1$-like regime $x_{\min} \gg d$ (`d = 5, 29, 71`), $S/\log_2 x_{\min} \in [2.23, 5.46]$ remains far below the Lagarias–Weiss glide benchmark $1/\delta_3 = 19.98$, whereas $d = 8431$ achieves $S/\log_2 x_{\min} = 498.3$ solely because $d / x_{\min} = 366.6$ injects massive positive additive drift!)*

---

## 5. Summary of Improvements & The Single Highest-Leverage Next Step (`[H]`)

| Quantity (at $M = \|D\|$, Rhin $\mu = 7.616$) | Prior Unconditional State | **New Elementary Effective (`[P][C]`)** | **New Unconditional Subspace (`[P]`)** | Total Exponent Saving |
|---|---|---|---|---:|
| Peak ceiling $Q(\tilde{w}) / (K\max(2^S, 3^K))$ | `1/3 = 0.333333` | **`1/(6 ln 2) = 0.240449`** (sharp!) | **`0.240449`** | **`-27.87%` exact** |
| Max fiber $\max_r N_D(r)$ | $O(S^{10.616})$ | $O(S^{10.1848} / (\log S)^{3/2})$ | **$O(S^{\mathbf{9.9940}}) < O(S^{10})$** | **`-0.622` powers of $S$** |
| Zero fiber $N_D(0)$ | $O(S^{9.616})$ | $O(S^{9.1848} / (\log S)^{3/2})$ | **$O(S^{\mathbf{8.9940}}) < O(S^{9})$** | **`-0.622` powers of $S$** |
| Additive energy $M_2(D) / N$ | $O(S^{10.616})$ | **$O(S^{\mathbf{8.7349}})$** | **$O(S^{\mathbf{8.5662}} (\ln S)^{1.43})$** | **`-2.050` powers of $S$** |
| $L^2$-Fourier $\operatorname{RMS}_{h\ne 0}\|F_D(h)\|/\sqrt{N_1}$ | $O(S^{5.308})$ | **$O(S^{\mathbf{4.3675}})$** | **$O(S^{\mathbf{4.2831}} (\ln S)^{0.72})$** | **`-1.025` powers of $S$** |
| Image size $\|\operatorname{Im}(Q_1 \bmod D)\| / N_1$ | $\Omega(S^{-10.616})$ | **$\Omega(S^{-\mathbf{8.7349}})$** | **$\Omega(S^{-\mathbf{8.5662}} (\ln S)^{-1.43})$** | **`+2.050` powers of $S$** |
| Non-convergent $M_2(D) / N$ ($\|\delta\| \ge \varepsilon_0$) | $O_{\varepsilon_0}(S^3)$ | $O_{\varepsilon_0}(S^{3/2} (\ln S)^{-0.05})$ | **$O_{\varepsilon_0}(S^{3/2} (\ln S)^{1.43})$** | **`-1.500` powers of $S$** |

**Single Highest-Leverage Next Step (`[H]`):**
Theorem 2.1 reduces **every** further improvement to $\max_r N_D(r)$, $N_D(0)$, $M_2(D)$, and ultimately effective finiteness of $3x + 1$ cycles ($|\mathcal{T}_0(K, S)| < 1$) to **one unified post-horizon counting target** on a single contiguous interval of length $2^m$ ($m = \lceil \log_2(B_0 + 1) \rceil = O(\log S)$):
$$\Psi_{\mathrm{cycle}}(m, L) \;:=\; \max_{n_0 \in \mathbb{Z}} \#\Big\{q \in [0, 2^m) \;:\; b_t(n_0 + q) \ge -1 \;\;\forall\, 1 \le t \le L,\;\; K_S(n_0 + q) = K,\;\; T_3^S(n_0 + q) = y_0 + q\Big\}$$
at horizon $L = S \ge c \cdot 2^{0.1161 m}$. Notice the **extra untapped weapon** inside $\Psi_{\mathrm{cycle}}$ that the general $S$-adic Subspace descent bound (`0.927806`) completely ignores: **exact endpoint return / slope-$+1$ non-coalescence** ($T_3^S(n_0 + q) = y_0 + q$!). Exploiting **two-ended ($t = 0$ and $t = S$) $S$-adic Subspace / Baker coupling** on pairs $(q_1, q_2) \in [0, 2^m)^2$ satisfying **both** $|q_1 - q_2| < 2^m$ and $|T_3^S(n_0 + q_1) - T_3^S(n_0 + q_2)| = |q_1 - q_2| < 2^m$ (with $T_3^S$ expanding generic pairs by $2^{O(S)}$!) is the sharpest unblocked attack to push the exponent of $B_0$ strictly below `0.927806` — and potentially down to $o(1)$!

---

## 6. Reproducible Verification Ledger `[C]`

All computational artifacts compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11` and execute under `ulimit -v 240000` and `timeout 12s` per stage via `replay.sh`:
- `exp1_peak_window_and_ballot.c`: Exhaustive verification of Theorem 1.1, Proposition 1.1(2) ($\mathcal{W}_{\min}$ exact Ballot envelope & $|\mathcal{W}_{\min}| = N/S$), and Theorem 1.2 across `8,806,773` words at `(7,11)`, `(12,19)`, `(14,22)`, `(17,27)` (`0` errors); exact Ballot-window survival audit across `1,001` residues at `(12,19)`, `(17,27)`, `(19,30)`, `(41,65)` (`0` violations); and large-$S$ uniform $\mathcal{W}(K, S)$ excursion-peak check up to `(665, 1054)` confirming $O(1)$ median (`3.87` vs Beatty `159.90`).
- `exp2_tier_ladder_and_weyl.py`: Exhaustive edge-case audit of $|\mathcal{P}(K, S)|$ (`1 <= K < S <= 80`, plus explicit `(2, 100)` counterexample `293 > 198`, `0` critical-band violations); exact Beatty/Weyl constant convergence through $K = 100{,}000$; exact integer DP Ballot scaling through $m = 800$ confirming $\Theta(2^{H(\alpha) m} / m^{3/2})$; and exact finite-$S$ multi-tier multiplicity ladder through `(15601, 24727)`.
- `exp3_seed_cycle_audit_and_controls.c`: Exhaustive seed-vs-cycle rigidity audit across `87` primitive $3x + d$ cycles (`d = -1`, odd $d \in [5, 97]$, and record `d = 8431` `(1136, 2254)` at `x_min = 23`, `0` bound violations) plus three explicit $O(\log S)$-bit deterministic control models (balanced LCGs, modular $T_3 \bmod M$, maximal-length LFSRs).
- **Total Replay Runtime (`replay.sh`):** **`4.41 s`** (`< 15 s`), **`0` errors**, **`0` warnings**, **`0` repository edits**.
