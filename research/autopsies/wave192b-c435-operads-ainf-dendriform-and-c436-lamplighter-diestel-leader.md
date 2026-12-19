# Wave 192B Autopsy & Candidate Dossier #184 — Continents C435 & C436 (Elimination Filter Tests 462 & 463)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C435`: `10.69 s`, `0` discrepancies; `C436`: `5.98 s`, `0` discrepancies).
- **Part I — Continent C435 (Test 462):** Algebraic Operads, Koszul Duality, Kadeishvili–Merkulov $A_\infty$ Homotopy Transfer (Stasheff Associahedra), Loday Dendriform / Tridendriform / Zinbiel Algebras & Planar Binary Tree Operad ($\mathrm{PBT}$).
- **Part II — Continent C436 (Test 463):** Lamplighter Groups ($\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$), Diestel–Leader Graphs $\mathrm{DL}(2,2)$, Grigorchuk–Żuk Pure-Point Spectrum & Switch-Walk-Switch Carry-Tape Dynamics.

---

## Part I — Continent C435 (Test 462)

# Wave 192B-A (`C435`, Test `462`): Algebraic Operads, Koszul Duality, Kadeishvili–Merkulov $A_\infty$ Homotopy Transfer & Loday Dendriform / Tridendriform / Zinbiel / Planar Binary Tree Operad ($\mathrm{PBT}$)

**Continent:** `C435` — Algebraic Operads, Koszul Duality ($\mathrm{Ass}^!=\mathrm{Ass}, \mathrm{Com}^!=\mathrm{Lie}, \mathrm{Dend}^!=\mathrm{Dias}, \mathrm{Zinb}^!=\mathrm{Leib}, \mathrm{PreLie}^!=\mathrm{Perm}, \mathrm{TriDend}^!=\mathrm{Trias}$), Kadeishvili–Merkulov $A_\infty$ Homotopy Transfer (Stasheff Associahedra), Loday Dendriform / Tridendriform / Zinbiel Algebras & Planar Binary Tree Operad ($\mathrm{PBT}$)  
**Elimination Filter Entry:** **Test `462` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof; `[C]` Exact / high-precision computation reproduced by `replay.sh` (`0` discrepancies across all three C11 instruments under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`, total wall time `10.370 s`, exit `0`); `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `462` KILLED, `0` LOC Lean):** No algebraic operad invariant — neither Koszul-dual generating series, Rota–Baxter tridendriform/dendriform/Zinbiel/Pre-Lie algebra splittings, Kadeishvili–Merkulov $A_\infty$ transferred Massey products ($m_3, m_4$), bulk $\mathrm{PBT}_n$ planar binary tree laws, dendriform Lévy areas, nor cyclic $\mathrm{PBT}_n$ chirality and cyclic $A_\infty$ Massey norms — can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3`, `Geom(1/2)` RW) and exact cyclic null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **$2$-Adic & Prime-Affine $A_\infty$ Homotopy-Transfer Rigidity (`[P1a]`, `[P1b]`, `[C]`):** On the canonical non-formal Graph-Laplacian Massey DGA $\mathcal{M}(G)$ (with contracting homotopy $h_0 = L^+$ and genuinely nonzero $m_2, m_3, m_4$), Lagarias–Bernstein parity conjugacy locks $\|m_3^{\mathrm{HTT}}\|_F$ and $\|m_4^{\mathrm{HTT}}\|_F$ identically across all `5` maps (`3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`) on $U(H_k^{(q,d)})$ ($k = 3..6$, `0` discrepancies, `max_m3_diff = 3.11e-15`, `max_m4_diff = 3.94e-13`). On prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$, multiplicative scaling $x \mapsto d x \pmod p$ locks `3x+1 == 3x-1 == 3x+5` across all `10` primes $p \in [11, 43]$ (`0` discrepancies, `max_diff = 5.61e-13`), with exact Abelian degeneration at $p \mid d$ (`3x+5 == 3x+0` at $p = 5$, $\dim\ker L = 2$) and exact 3-component quadratic-residue splitting at $d = 0$ (`dim ker L = 3` at `(q=3, p=23)`, `(q=5, p=31, 41)`, `(q=7, p=31)`).
   - **High-Altitude Bulk $\mathrm{PBT}_n$ Support & Non-Reversible Dendriform Lévy Area (`[P2]`, `[C]`):** Under the Loday–Ronco Cartesian max-tree surjection $\Psi: S_n \to Y_n$, high-altitude `3x+d` trajectories obey exact dyadic rational $\mathrm{PBT}_4$ and $\mathrm{PBT}_5$ laws with **exactly `2/14` forbidden trees in $Y_4$** (`(()(()))` and `(()()())`, singleton fibers `{3124}` and `{3214}`), **exactly `11/42` forbidden trees in $Y_5$**, exact mirror-tree chiralities $\chi_{\mathrm{PBT}_4} = 1/8$ and $\chi_{\mathrm{PBT}_5} = 17/64$, exact valuation-delay dendriform Lévy area rate $-1$, exact piecewise-linear Sturmian MSB-carry dendriform Lévy area rate $\frac{3}{2} - \log_2 3 = -0.084963$ ($q = 3$), exact bit-length increment area rate $\frac{1}{2} - \log_2 3 = -1.084963$, and exact zero cross-channel `(v_t, c_t)` area rate (`0`) by asymptotic LSB/MSB decoupling. Across `1,440,000+` high-altitude windows (`6` `3x+d` maps, `0` forbidden hits), every single invariant is **100% bulk $d$-blind** and indistinguishable from `GeomRW(3)` (`TV4 <= 0.0029`, `TV5 <= 0.0047`), while positive control `SyncVM3(p=0.25)` is cleanly separated (`TV4 = 0.141`, `A(v,v') = -0.939` vs exact `-15/16 = -0.9375`).
   - **Real Primitive Cycles ($L \ge 5, |d| \le 199$, `413` Cycles) (`[P3]`, `[C]`, `[R]`):** Across all `413` primitive cycles (`212` `3x+d`, `139` `5x+d`, `62` `7x+d`) and `8` bit-exact rotation-invariant, arrangement-sensitive operadic/dendriform/$A_\infty$ observables (`6,017` nontrivial cyclic shifts audited, `0` discrepancies), genuine Collatz-relevant **Stratum B** cycles ($x_{\min} \ge |d|$) are statistically dead-flat inside both exact null ensembles $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$: **pooled `3x+d` Stratum B ($N = 120$) yields `max |Stouffer Z_P| = 0.91` and `max |Stouffer Z_G| = 0.76`** (`0/112` Bonferroni-significant cells in any Stratum B).
2. **Four Unconditional Structural Theorems Proved & Independently Verified (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**
   - Exact Koszul duality across 6 classical operadic pairs (`144` exact `__int128` rational coefficients, `0` errors) and exact Rota–Baxter induction of Tridendriform, Dendriform, Zinbiel, and Right Pre-Lie algebras on Collatz cocycle/observable algebras (`[P1a]`).
   - Exact Kadeishvili–Merkulov $A_\infty$ homotopy transfer on the canonical non-formal Graph-Laplacian Massey DGA $\mathcal{M}(G)$, closed-form Frobenius norm $\|m_3^{\mathrm{HTT}}(G)\|_F^2 = 2\sum_k (\Pi_0)_{kk}((h_0^2)_{kk} + (h_0)_{kk}^2)$, exact $(q,d)$-invariance on $U(H_k^{(q,d)})$, and exact $d$-invariance / Abelian / QR-prime degeneration on $\mathcal{S}_p^{(q,d)}(4)$ (`[P1b]`).
   - Exact bulk $\mathrm{PBT}_4$ / $\mathrm{PBT}_5$ forbidden-tree & dyadic weight theorem (`2/14` forbidden in $Y_4$, `11/42` in $Y_5$, $\chi_{\mathrm{PBT}_4} = 1/8$, $\chi_{\mathrm{PBT}_5} = 17/64$), exact universal Sturmian MSB-carry dendriform Lévy area law for all odd $q \ge 3$, and 100% bulk $d$-blindness (`[P2]`).
   - Exact cyclic-rotation invariance, arrangement sensitivity, exact Vervaat dendriform Lévy area identity $A_{\mathrm{dend}}(\tilde{W}, \tilde{v}) = \frac{1}{L^2}\sum \tilde{W}_k^2 - \frac{1}{4L^2}\sum \tilde{v}_k^2$, and SPD Cholesky reduction of cyclic NVG $\|m_3^{\mathrm{HTT}}(G_{\mathrm{NVG}})\|_F$ (`[P3]`).

---

## 1. Koszul Duality, Rota–Baxter Operadic Algebras & $A_\infty$ Homotopy Transfer (`Instrument 1`)

### 1.1 Theorem `[P1a]` — Exact Koszul-Dual Series & Rota–Baxter Tridendriform / Zinbiel / Pre-Lie Induction

**Theorem `[P1a]` (Koszul Functional Equations & Rota–Baxter Splitting):**
1. **Ginzburg–Kapranov Koszul Functional Equations:** For every classical binary quadratic Koszul dual pair $(\mathcal{P}, \mathcal{P}^!)$ in $\{\mathrm{Ass}/\mathrm{Ass},\, \mathrm{Com}/\mathrm{Lie},\, \mathrm{Dend}/\mathrm{Dias},\, \mathrm{Zinb}/\mathrm{Leib},\, \mathrm{PreLie}/\mathrm{Perm},\, \mathrm{TriDend}/\mathrm{Trias}\}$, the operadic generating series $f_{\mathcal{P}}(t)$ (EGF $\sum_{n\ge 1} \frac{\dim \mathcal{P}(n)}{n!} t^n$ for symmetric operads; OGF $\sum_{n\ge 1} \dim \mathcal{P}^{\mathrm{ns}}(n)\,t^n$ for nonsymmetric operads) satisfies
   $$f_{\mathcal{P}}\bigl(-f_{\mathcal{P}^!}(-t)\bigr) = t \qquad \text{and} \qquad f_{\mathcal{P}^!}\bigl(-f_{\mathcal{P}}(-t)\bigr) = t.$$
   Explicitly: $f_{\mathrm{Ass}}(t) = f_{\mathrm{Zinb}}(t) = f_{\mathrm{Leib}}(t) = \frac{t}{1-t}$; $f_{\mathrm{Com}}(t) = e^t - 1$ and $f_{\mathrm{Lie}}(t) = -\ln(1-t)$; $f_{\mathrm{Dend}}(t) = \sum_{n\ge 1} C_n t^n = \frac{1-2t-\sqrt{1-4t}}{2t}$ and $f_{\mathrm{Dias}}(t) = \frac{t}{(1-t)^2}$; $f_{\mathrm{PreLie}}(t) = \sum_{n\ge 1} \frac{n^{n-1}}{n!} t^n = -W(-t)$ and $f_{\mathrm{Perm}}(t) = t e^t$; $f_{\mathrm{TriDend}}(t) = \sum_{n\ge 1} s_n t^n = \frac{1-3t-\sqrt{1-6t+t^2}}{4t}$ (small Schröder numbers $s_n$) and $f_{\mathrm{Trias}}(t) = \sum_{n\ge 1} (2^n - 1) t^n = \frac{t}{(1-t)(1-2t)}$.
2. **Discrete Causal Rota–Baxter Weight-$1$ Tridendriform / Dendriform / Pre-Lie Induction:** Let $\mathcal{A}_T = \mathrm{Mat}_m(\mathbb{R})^T$ be the associative pointwise matrix algebra of length-$T$ trajectories (noncommutative for $m \ge 2$, e.g. $2\times 2$ Collatz affine cocycles) equipped with the strictly causal summation operator $(Rf)(t) = \sum_{s=0}^{t-1} f(s)$ ($(Rf)(0) = 0$). Then:
   - $R$ is an exact **weight-$\lambda=1$ Rota–Baxter operator**: $R(x)R(y) = R\bigl(R(x)y + xR(y) + xy\bigr)$.
   - Defining $x \prec y := x R(y)$, $x \succ y := R(x) y$, and $x \bullet y := x y$ equips $\mathcal{A}_T$ with an exact **Loday–Ronco tridendriform algebra** satisfying all 7 axioms (with associative total product $x * y = x \prec y + x \succ y + x \bullet y$).
   - Collapsing $x \prec' y := x \prec y + x \bullet y = x(R(y)+y)$ and $x \succ' y := x \succ y$ induces an exact **dendriform algebra** satisfying all 3 axioms, which in turn induces an exact **right Pre-Lie algebra** via $x \triangleleft y := x \prec' y - y \succ' x$, whose commutator $[x, y]_{\mathrm{PL}} = x \triangleleft y - y \triangleleft x$ equals the associative Lie bracket $[x, y]_*$ identically (while remaining genuinely non-associative for $m \ge 2$).
   - On any commutative polynomial observable algebra with weight-$0$ Volterra operator $(Ip)(t) = \int_0^t p(s)\,ds$, $x \prec y = x I(y)$ and $x \succ y = I(x) y = y \prec x$ satisfy all 3 dendriform axioms and collapse to the single **Zinbiel axiom** $(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$.

*Proof.* (1) Direct formal composition verifies each functional inverse: $\frac{t/(1+t)}{1 - t/(1+t)} = t$; $e^{\ln(1+t)} - 1 = t$; substituting $u = \frac{t}{(1+t)^2}$ solves $u t^2 + (2u-1)t + u = 0$ uniquely with $t(0)=0$ by $t = \frac{1-2u-\sqrt{1-4u}}{2u} = f_{\mathrm{Dend}}(u)$; substituting $u = -f_{\mathrm{Perm}}(-t) = t e^{-t}$ into $y = f_{\mathrm{PreLie}}(u)$ (which satisfies $y e^{-y} = u$ by Lagrange inversion of Cayley's $n^{n-1}$) gives $y = t$; substituting $u = \frac{t}{(1+t)(1+2t)}$ solves $2u t^2 + (3u-1)t + u = 0$ by $t = f_{\mathrm{TriDend}}(u)$.
(2) Partitioning the index square $\{0,\dots,t-1\}^2 = \{s < r\} \sqcup \{r < s\} \sqcup \{s = r\}$ immediately gives $(Rf)(t)(Rg)(t) = R((Rf)g + f(Rg) + fg)(t)$, so $R(x*y) = R(x)R(y)$. All 7 tridendriform axioms follow in one line from associativity of $\mathcal{A}_T$ and $R(x*y)=R(x)R(y)$: e.g., $(x\prec y)\prec z = (x R(y))R(z) = x R(y*z) = x\prec(y*z)$, $(x\prec y)\bullet z = (x R(y))z = x(R(y)z) = x\bullet(y\succ z)$, and the remaining five analogously. Summing axioms (1)+(5)+(6)+(7) and (2)+(4) yields the 3 dendriform axioms for $(\prec', \succ')$. For $x \triangleleft y = x \prec' y - y \succ' x$, expanding $(x \triangleleft y)\triangleleft z - x \triangleleft (y \triangleleft z)$ and substituting $(z \succ' y)\succ' x = z \succ'(y \succ' x) - (z \prec' y)\succ' x$ (dendriform axiom 3) yields
$$(x \triangleleft y)\triangleleft z - x \triangleleft (y \triangleleft z) = x \prec'(y \succ' z + z \succ' y) - y \succ'(x \prec' z) - z \succ'(x \prec' y) + (y \prec' z + z \prec' y)\succ' x,$$
which is manifestly symmetric in $(y, z)$, proving the exact right Pre-Lie identity; antisymmetrizing gives $x \triangleleft y - y \triangleleft x = (x\prec' y + x\succ' y) - (y\prec' x + y\succ' x) = [x, y]_*$. Integration by parts proves $I(p)I(q) = I(I(p)q + p I(q))$ (weight $0$), collapsing dendriform axiom (1) to Zinbiel when commutative. $\square$

**Table 1A — Exact Koszul Series & Rota–Baxter Operadic Verification (`[C]`, `inst1_operad_ainf.c`, `0` Errors):**

| Verification Suite | Scope / Specification | Max Error / Count | Witness / Details |
|---|---|---:|---|
| Koszul Dual Series (`6` pairs $\times$ `2` dirs) | Exact `__int128` rational composition to degree `12` (`144` coeffs) | **`0` exact errors** | `Ass/Ass`, `Com/Lie`, `Dend/Dias`, `Zinb/Leib`, `PreLie/Perm`, `TriDend/Trias` |
| Weight-$1$ Rota–Baxter (`2x2` Collatz cocycle) | $T = 24$ steps (`3x+1`, `3x-1`, `3x+5`) | `1.668e-14` | Exact strictly causal matrix sum $(Rf)(t)$ |
| Tridendriform `7` Axioms | All 7 Loday–Ronco identities on `2x2` cocycles | `8.329e-15` | Range `2.17e-17` to `8.33e-15` |
| Induced Dendriform `3` Axioms | $\prec' = \prec + \bullet,\; \succ' = \succ$ | `7.474e-15` | Range `4.22e-15` to `7.47e-15` |
| Induced Right Pre-Lie & Lie Bracket | $x \triangleleft y = x\prec' y - y\succ' x$ | `3.456e-15` | Non-assoc $\|\mathrm{ass}\| = 4.3588$, $\|[X,Y]_{\mathrm{PL}}\| = 2.7593$, Lie err `1.327e-15` |
| Weight-$0$ Volterra RB / Dendriform / Zinbiel | Exact commutative polynomial integral $I(p)$ | `1.390e-17` | `rb0=3.47e-18`, `zinb=1.04e-17` |

### 1.2 Theorem `[P1b]` — Kadeishvili–Merkulov $A_\infty$ Homotopy Transfer & Graph Rigidity

**Definition (Canonical Non-Formal Graph-Laplacian Massey DGA $\mathcal{M}(G)$):**
Let $G = (V, E)$ be a finite simple undirected graph on $N$ vertices with symmetric normalized Laplacian $L = I - D^{-1/2} A D^{-1/2}$ (with $L_{ii} = 0$ on isolated vertices), harmonic projection $\Pi_0$ onto $\ker(L)$, and Moore–Penrose pseudoinverse $h_0 = L^+$ satisfying $L h_0 = h_0 L = I - \Pi_0$, $h_0 \Pi_0 = \Pi_0 h_0 = 0$. Let $W = \mathbb{R}^V$ with pointwise Hadamard multiplication $\odot$. Define the graded vector space $\mathcal{M}(G) = \bigoplus_{1 \le r < s \le 5} E_{rs}$ indexed by strictly upper-triangular matrix slots:
- $1$-step slots ($E_{12}, E_{23}, E_{34}, E_{45}$): $W$ in degree $1$, $d = 0$;
- $2$-step and $3$-step slots ($E_{13}, E_{24}, E_{35}, E_{14}, E_{25}$): $2$-term complex $W \xrightarrow{L} W$ in degrees $1 \to 2$;
- $4$-step slot ($E_{15}$): $W$ in degree $2$, $d = 0$.

Equip $\mathcal{M}(G)$ with the associative upper-triangular Hadamard product $(u E_{rs}) \cdot (v E_{st}) = (u \odot v) E_{rt}$ whenever $|u| = |v| = 1$ (and $0$ whenever $|u| + |v| \ge 3$).

**Theorem `[P1b]` (Exact $A_\infty$ Transfer on $\mathcal{M}(G)$ & Complete $2$-Adic / Prime-Affine Rigidity):**
1. **Strict Non-Formal DGA & Exact $A_\infty$ Transfer:** $(\mathcal{M}(G), d, \cdot)$ is a strictly associative differential graded algebra ($d^2 = 0$, graded Leibniz rule $d(ab) = (da)b + (-1)^{|a|}a(db)$) admitting an exact strong deformation retract $(p, i, h)$ onto $H^\bullet(\mathcal{M}(G))$ with contracting homotopy $h = h_0 = L^+: E_{rs}^2 \to E_{rs}^1$ on all $2$-step and $3$-step slots. Its Kadeishvili–Merkulov transferred $A_\infty$ structure $\{m_n\}$ (satisfying all Stasheff associahedron identities) is genuinely non-formal, with exact triple Massey Frobenius norm
   $$\|m_3^{\mathrm{HTT}}(G)\|_F^2 = 2 \sum_{k=1}^N (\Pi_0)_{kk}\Bigl((h_0^2)_{kk} + (h_0)_{kk}^2\Bigr)$$
   and nonzero quadruple Massey norm $\|m_4^{\mathrm{HTT}}(G)\|_F > 0$ summed over all $C_3 = 5$ planar binary trees. Both are **exact graph-isomorphism invariants**.
2. **$2$-Adic $5$-Map $(q, d)$-Invariance on $U(H_k^{(q,d)})$:** For every $k \ge 3$ and every odd $(q, d)$, the Lagarias–Bernstein parity bijection $\Phi_k^{(q,d)}$ conjugates $U(H_k^{(q,d)}) \cong U(H_k^{\mathrm{univ}})$, locking $\dim\ker L = 1$, $\lambda_2$, $\|m_3^{\mathrm{HTT}}\|_F$, and $\|m_4^{\mathrm{HTT}}\|_F$ identically across `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1`.
3. **Prime-Affine $d$-Invariance & Abelian / QR-Prime Degeneration on $\mathcal{S}_p^{(q,d)}(4)$:** Let $\mathcal{S}_p^{(q,d)}(4)$ be the undirected simple Schreier graph on $\mathbb{F}_p$ generated by $x \mapsto (qx + d)2^{-v} \bmod p$ ($v \in \{1, 2, 3, 4\}$).
   - For every prime $p \nmid q d$, multiplication $x \mapsto d x \pmod p$ is an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(4) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(4)$, locking $\|m_3^{\mathrm{HTT}}\|_F$ and $\|m_4^{\mathrm{HTT}}\|_F$ identically across `3x+1 == 3x-1 == 3x+5` for all $p \ge 11$.
   - Whenever $p \mid d$ (e.g. `3x+5` at $p = 5$), $\mathcal{S}_p^{(q,d)}(4) = \mathcal{S}_p^{(q,0)}(4)$ isolates $0$ into a separate component ($\dim\ker L \ge 2$) and degenerates to an Abelian multiplicative Cayley graph on $\mathbb{F}_p^\times$.
   - Whenever $p \mid d$ **and** both $2$ and $q$ lie in a proper index-$r$ subgroup of $\mathbb{F}_p^\times$ (in particular, quadratic-residue primes where $\left(\frac{2}{p}\right) = \left(\frac{q}{p}\right) = +1$, such as $p = 23$ for $q = 3$, $p \in \{31, 41\}$ for $q = 5$, and $p = 31$ for $q = 7$), $\mathcal{S}_p^{(q,0)}(4)$ splits into at least $1 + r \ge 3$ disconnected components ($\dim\ker L \ge 3$), whereas any $p \nmid d$ couples all cosets via additive translation $+d$ ($\dim\ker L = 1$).

*Proof.* (1) Every slot has differential concentrated in degrees $1 \to 2$, so $d^2 = 0$. Every nonzero product pairs two degree-$1$ elements into degree $2$, where $d \equiv 0$, while multiplying a degree-$2$ image of $d$ by any element vanishes by degree cutoff ($\ge 3$); hence both $d(ab) = (da)b - a(db) = 0$ and $(ab)c = a(bc) = 0$ hold identically. In bar-shifted form ($|x|_s = |x| - 1$, $b_2(x, y) = (-1)^{|x|} xy$, $H = h$), $|H\Lambda_k|_s = 0$, so the Kadeishvili–Merkulov recursion $\Lambda_n = \sum_{r+t=n} b_2((H'\Lambda_r)\otimes(H'\Lambda_t))$ satisfies the Stasheff coderivation equation $B \circ B = 0$. On orthonormal vertex basis $\{e_i\}_{i=1}^N$ of $E_{12}, E_{23}, E_{34}$, $m_3(e_i, e_j, e_k) = \Pi_0(\delta_{ij}(h_0)_{k,i} e_k + \delta_{jk}(h_0)_{i,j} e_i)$; since $\|\Pi_0 e_k\|_2^2 = (\Pi_0)_{kk}$, summing squared norms over $i=j=k$ ($4(h_0)_{ii}^2(\Pi_0)_{ii}$), $i=j\neq k$ ($(h_0)_{ki}^2(\Pi_0)_{kk}$), and $j=k\neq i$ ($(h_0)_{ij}^2(\Pi_0)_{ii}$) gives $\|m_3^{\mathrm{HTT}}\|_F^2 = 2\sum_k (\Pi_0)_{kk}((h_0^2)_{kk} + (h_0)_{kk}^2)$. Any permutation matrix $Q$ with $Q A Q^T = A'$ conjugates $L, \Pi_0, h_0$ by $Q$ and preserves Hadamard products $(Qu)\odot(Qv) = Q(u\odot v)$, giving an exact DGA isomorphism. (2) $\Phi_k^{(q,d)}$ conjugates the $2$-adic Syracuse edges onto the $(q,d)$-independent universal Syracuse shift. (3) Scaling $x \mapsto dx$ satisfies $(q(dx)+d)2^{-v} = d((qx+1)2^{-v}) \pmod p$; at $d \equiv 0 \pmod p$, $0$ is fixed and the edges act multiplicatively by $\langle 2, q \rangle \le \mathbb{F}_p^\times$, decomposing $\mathbb{F}_p$ into $\{0\}$ plus $[\mathbb{F}_p^\times : \langle 2, q \rangle]$ cosets. $\square$

**Computational Verification (`[C]`, `inst1_operad_ainf.c`, `0` Discrepancies):**
- **Non-Formal 34-Dim DGA Stasheff Pentagon Self-Test ($\mathbb{R}[\tau]/(\tau^2) \otimes M$):** `d^2 = 0.00e+00`, `leib = 0.00e+00`, `assoc = 0.00e+00`, `sdr = 0.00e+00`; genuinely non-formal products $\max\|m_2\| = 1.0000$, $\max\|m_3\| = 1.0000$, $\max\|m_4\| = 30.0000$; Stasheff $A_\infty$ identity errors **`0.00e+00`** at $n = 3$, **`0.00e+00`** at $n = 4$ (`10` genuinely nonzero cancelling tuples), and **`0.00e+00`** at $n = 5$ (`2` genuinely nonzero cancelling tuples).
- **Direct Element-by-Element vs Closed-Form $\|m_3^{\mathrm{HTT}}\|_F$ Cross-Check:** Verified on $U(H_3), U(H_4), \mathcal{S}_{5}, \mathcal{S}_{11}, \mathcal{S}_{13}$ with `0` discrepancies (`< 1e-11`).

**Table 1B — $2$-Adic $U(H_k^{(q,d)})$ Exact 5-Map $A_\infty$ Invariance (`[C]`, `0` Discrepancies):**

| $k$ | $N = 2^{k-1}$ | $\dim\ker L$ | $\lambda_2$ | $\|m_3^{\mathrm{HTT}}\|_F$ | $\|m_4^{\mathrm{HTT}}\|_F$ | 5-Map Diff $(\|m_3\|, \|m_4\|)$ | Max SDR Err |
|---:|---:|---:|---:|---:|---:|:---:|---:|
| 3 | 4 | 1 | `1.333333` | `1.215139` | `3.592136` | `(0.00e+00, 0.00e+00)` | `9.30e-16` |
| 4 | 8 | 1 | `0.824023` | `1.619031` | `9.604601` | `(1.78e-15, 3.73e-14)` | `2.44e-15` |
| 5 | 16 | 1 | `0.620201` | `1.876129` | `18.309787` | `(3.11e-15, 9.24e-14)` | `5.01e-15` |
| 6 | 32 | 1 | `0.520205` | `2.001201` | `29.495821` | `(1.33e-15, 3.94e-13)` | `1.01e-14` |

**Table 1C — Prime-Affine $\mathcal{S}_p^{(q,d)}(4)$ $A_\infty$ Rigidity & Degeneration (`[C]`, `0` Discrepancies):**

| $p$ | `3x+1`: $(\|m_3\|, \|m_4\|)$ | `3x-1` vs `3x+1` | `3x+5` vs `3x+1` | `5x+1`: $(\|m_3\|, \|m_4\|)$ | `7x+1`: $\|m_3\|$ | Abelian `3x+0`: $(\ker, \|m_3\|)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | `(1.3576, 5.043)` | `0.00e+00` | `1.45e+00` ($5\mid 5$: $\equiv$ `3x+0`) | `(1.3576, 5.043)` | `1.3576` | `(2, 1.2151)` |
| 11 | `(1.8797, 14.888)` | `5.15e-14` | `2.13e-14` | `(1.8638, 14.353)` | `1.8797` | `(2, 1.8186)` |
| 13 | `(1.9288, 16.713)` | `7.11e-15` | `2.13e-14` | `(2.0233, 18.620)` | `1.9366` | `(2, 1.9835)` |
| 17 | `(2.0282, 21.321)` | `7.11e-15` | `4.97e-14` | `(2.0282, 21.321)` | `2.0482` | `(2, 1.9688)` |
| 19 | `(2.2502, 27.275)` | `2.31e-13` | `1.28e-13` | `(2.1131, 24.402)` | `2.0802` | `(2, 1.9530)` |
| **23** | `(2.1064, 26.505)` | `1.42e-13` | `2.13e-14` | `(2.1609, 27.983)` | `2.2989` | **`(3, 2.7822)` [QR split]** |
| 29 | `(2.2068, 32.456)` | `2.84e-13` | `5.68e-14` | `(2.2178, 32.844)` | `2.2169` | `(2, 3.0246)` |
| 31 | `(2.2870, 35.971)` | `1.28e-13` | `3.20e-13` | `(2.2681, 35.403)` | `2.3012` | `(2, 2.1108)` |
| 37 | `(2.3112, 40.409)` | `4.55e-13` | `5.61e-13` | `(2.2909, 39.400)` | `2.2865` | `(2, 2.7725)` |
| 41 | `(2.3289, 42.776)` | `1.28e-13` | `8.53e-14` | `(2.3204, 42.386)` | `2.3007` | `(2, 2.5016)` |
| 43 | `(2.3146, 43.321)` | `4.26e-14` | `2.06e-13` | `(2.3501, 44.958)` | `2.3161` | `(2, 2.4749)` |

- **Additional QR-Prime $d=0$ Splitting Witness (`[C]`):** `(q=5, p=31)` splits from `ker=1` (`m3=2.2681`) to `ker=3` (`m3=2.6516`); `(q=5, p=41)` from `ker=1` (`2.3204`) to `ker=3` (`2.7666`); `(q=7, p=31)` from `ker=1` (`2.3012`) to `ker=3` (`2.6707`).

---

## 2. Planar Binary Tree Operad ($\mathrm{PBT}_n$), Zinbiel Signatures & Non-Reversible Dendriform Lévy Area (`Instrument 2`)

### 2.1 Theorem `[P2]` — Exact Bulk $\mathrm{PBT}_n$ Support, Dyadic Weights, Sturmian Dendriform Lévy Area & Bulk $d$-Blindness

Let $\Psi: S_n \to Y_n$ be the Loday–Ronco Cartesian max-tree surjection onto planar binary trees with $n$ internal nodes ($|Y_n| = C_n$), with mirror involution $T \mapsto T^{\mathrm{op}}$ satisfying $\Psi(\pi^{\mathrm{rev}}) = \Psi(\pi)^{\mathrm{op}}$ and fiber hook formula $|\Psi^{-1}(T)| = n! / \prod_{v \in T} \mathrm{size}(v)$. For a stationary bivariate stream $(X_t, Y_t)$, define the dendriform Lévy area $A_{\mathrm{dend}}(\Delta X, \Delta Y; M) = \frac{1}{2}\sum_{0 \le s < t < M-1} (\Delta X_s \Delta Y_t - \Delta Y_s \Delta X_t)$ (which is identical for weight-$0$ continuous Chen–Zinbiel signatures $S^{(2)}$ and weight-$1$ discrete tridendriform signatures $Z^{(2)}$ because the diagonal covariation cancels identically).

**Theorem `[P2]` (Exact Bulk $\mathrm{PBT}_n$ Support Law, Universal Sturmian Carry Lévy Area & Complete Bulk $d$-Blindness):**
For high-altitude odd Syracuse trajectories $X_{t+1} = (q X_t + d)/2^{v_t}$ ($X_t \gg |d|$), bit length $B_t = \lfloor \log_2 X_t \rfloor$, increment $\Delta B_t = B_{t+1} - B_t$, and MSB carry $c_t = \Delta B_t + v_t = \lfloor \{\log_2 X_t\} + \log_2 q \rfloor$:
1. **Exact Bulk $\mathrm{PBT}_4$ and $\mathrm{PBT}_5$ Support & Dyadic Rational Weights ($q = 3$):** Under the $2$-adic Haar valuation law $v_t \stackrel{\mathrm{iid}}{\sim} \mathrm{Geom}(1/2)$, all pairwise comparisons on length-$4$ and length-$5$ log-orbit windows depend strictly on $\min(v_t, 4)$ (since $4\log_2 3 < 7$). Consequently:
   - In $Y_4$ ($14$ trees), **exactly `2/14` trees are forbidden**: `T07 = (()(()))` (singleton fiber `{3124}`) and `T08 = (()()())` (singleton fiber `{3214}`), while all `12/14` remaining trees are supported with exact dyadic weights equal strictly to $1/8$ (`4` trees: `T00, T01, T04, T13`) or $1/16$ (`8` trees: `T02, T03, T05, T06, T09, T10, T11, T12`). Notice that `2314` (forbidden in $S_4$) shares fiber `T02 = ((())())` with supported `1324`, so only `2` trees vanish in $Y_4$.
   - The exact uniform total-variation distance is $\mathrm{TV}(p_{\mathrm{RW}_3}^{(4)}, p_{\mathrm{Unif}}^{(4)}) = \frac{1}{4}$, and the exact mirror-tree chirality is $\chi_{\mathrm{PBT}_4}^{\mathrm{RW}_3} = \frac{1}{2}\sum_{T\in Y_4} |p(T) - p(T^{\mathrm{op}})| = \frac{1}{8}$ (concentrated 100% on the two forbidden/mirror pairs $\{T_{07}, T_{11}\}$ and $\{T_{08}, T_{09}\}$).
   - In $Y_5$ ($42$ trees), **exactly `11/42` trees are forbidden** and `31/42` are supported, with exact dyadic $\mathrm{TV}(p_{\mathrm{RW}_3}^{(5)}, p_{\mathrm{Unif}}^{(5)}) = \frac{17}{48} \approx 0.354167$ and exact mirror-tree chirality $\chi_{\mathrm{PBT}_5}^{\mathrm{RW}_3} = \frac{17}{64} = 0.265625$.
2. **Exact Closed-Form Bulk Dendriform Lévy Area Rates:** For any stationary bivariate sequence $(X_t, Y_t)$ with vanishing long-lag covariance, telescoping summation gives $\lim_{M\to\infty}\frac{1}{M} A_{\mathrm{dend}}(\Delta X, \Delta Y; M) = \frac{1}{2}\bigl(\mathrm{Cov}(X_t, Y_{t+1}) - \mathrm{Cov}(Y_t, X_{t+1})\bigr)$. Applying this to the high-altitude Collatz streams yields exact closed-form limits:
   - **Valuation-delay stream $(v_t, v_{t+1})$:** $\lim \frac{1}{M} A_{\mathrm{dend}}(\Delta v, \Delta v') = -\frac{1}{2}\mathrm{Var}(v) = \mathbf{-1}$ (vs $-(1-p^2) = -\frac{15}{16} = -0.9375$ on Markov-correlated `SyncVM3(p=0.25)`).
   - **Sturmian MSB-carry delay stream $(c_t, c_{t+1})$:** With $\alpha = \{\log_2 q\} \in (0, 1)$, irrational rotation $m_{t+1} = (m_t + \alpha) \bmod 1$ yields the exact piecewise-linear triangle law:
     $$\lim_{M\to\infty}\frac{1}{M} A_{\mathrm{dend}}(\Delta c, \Delta c') = \begin{cases} -\frac{\alpha}{2} & 0 < \alpha \le \frac{1}{3} \quad (q=5: -0.160964), \\ \alpha - \frac{1}{2} & \frac{1}{3} \le \alpha \le \frac{1}{2}, \\ \frac{1}{2} - \alpha & \frac{1}{2} \le \alpha \le \frac{2}{3} \quad (q=3: \frac{3}{2}-\log_2 3 = -0.084963), \\ -\frac{1-\alpha}{2} & \frac{2}{3} \le \alpha < 1 \quad (q=7: \frac{\log_2 7 - 3}{2} = -0.096323), \end{cases}$$
     strictly distinct from i.i.d. Bernoulli($\alpha$) carries ($-\frac{1}{2}\alpha(1-\alpha) = -0.121391$ for $q=3$) and carry-free $\mathbb{F}_2[t]$ ($0$).
   - **Bit-length increment delay stream $(\Delta B_t, \Delta B_{t+1})$:** By asymptotic LSB/MSB independence of $(v_t)$ and $(c_t)$, $\lim \frac{1}{M} A_{\mathrm{dend}}(\Delta(\Delta B), \Delta(\Delta B')) = -1 + \bigl(\frac{3}{2}-\log_2 3\bigr) = \mathbf{\frac{1}{2} - \log_2 3 = -1.084963}$ ($q=3$).
   - **Cross-channel $(v_t, c_t)$ stream:** By asymptotic LSB/MSB decoupling ($\mathrm{Cov}(v_t, c_{t\pm 1}) \to 0$), $\lim \frac{1}{M} A_{\mathrm{dend}}(\Delta v, \Delta c) = \mathbf{0}$.
3. **Complete Bulk $d$-Blindness:** Because $\log_2 X_{t+1} - \log_2 X_t = \log_2 q - v_t + O(|d|/X_t)$ and irrationality of $\log_2 q$ bounds all finite window gaps away from $0$, every bulk $\mathrm{PBT}_n$ weight, forbidden set, mirror chirality, and dendriform Lévy area rate is **100% independent of $d$** across all odd $d$.

*Proof.* (1) Both `T07` (`{3124}`) and `T08` (`{3214}`) require $S_0 > S_1$, $S_0 > S_2$, and $S_3 > S_0$. Since $S_2 - S_0 = 2\log_2 3 - (v_1 + v_2) < 0$ forces $v_1 + v_2 \ge 4$, $S_3 - S_0 \le 3\log_2 3 - 5 = -0.245112 < 0$, contradicting $S_3 > S_0$. Exact enumeration of the $4^3 = 64$ and $4^4 = 256$ states (cross-checked identically against cap-$5$ states $5^3, 5^4$) fixes all remaining dyadic weights, $\mathrm{TV}$, and chiralities.
(2) By telescoping $\sum_{s=0}^{t-1} \Delta X_s = X_t - X_0$, $A_{\mathrm{dend}}(\Delta X, \Delta Y; M) = \frac{1}{2}\sum_{t=1}^{M-2}(X_t Y_{t+1} - Y_t X_{t+1}) + \frac{1}{2}(-X_0(Y_{M-1}-Y_1) + Y_0(X_{M-1}-X_1))$, whose expectation per increment is $\frac{1}{2}(\mathrm{Cov}(X_0, Y_1) - \mathrm{Cov}(Y_0, X_1)) + O(1/M)$. For $(v_t, v_{t+1})$, $\mathrm{Cov}(v_t, v_{t+2}) - \mathrm{Var}(v_t) = 0 - 2 = -2$ (and $2p^2 - 2$ for `SyncVM3(p)`). For $(c_t, c_{t+1})$ with $\tilde{c}_t = \mathbf{1}[m_t \in [1-\alpha, 1)]$, $\mathrm{Var}(c_t) = \alpha - \alpha^2$ while $\mathbb{P}(\tilde{c}_t = 1, \tilde{c}_{t+2} = 1) = \mathrm{Leb}([1-\alpha, 1) \cap ([1-\alpha, 1) - 2\alpha \bmod 1))$ equals $0$ ($\alpha \le 1/3$), $3\alpha - 1$ ($\alpha \in [1/3, 1/2]$), $1 - \alpha$ ($\alpha \in [1/2, 2/3]$), and $2\alpha - 1$ ($\alpha \ge 2/3$); subtracting $\alpha^2 + (\alpha - \alpha^2) = \alpha$ cancels $\alpha^2$ identically and divides by $2$ to give the claimed triangle law. Since $v_t$ depends on low bits and $c_t$ on high bits, $\mathrm{Cov}(v_t, c_{t+k}) \to 0$ gives $A_{\mathrm{dend}}(\Delta v, \Delta c) \to 0$ and additivity for $\Delta B_t = c_t - v_t$. (3) Follows immediately from $|d|/X_t \to 0$. $\square$

### 2.2 Exact Self-Tests & High-Altitude Bulk Verification (`[C]`)

- **$\mathrm{PBT}_n$ Self-Test ($n = 1..5$):** Exact Catalan counts `1, 2, 5, 14, 42`, exact fiber hook-product formula, and exact mirror equivariance $\Psi(\pi^{\mathrm{rev}}) = \Psi(\pi)^{\mathrm{op}}$ across all $n!$ permutations: **`0` errors**.
- **Zinbiel (Weight-$0$) & Tridendriform (Weight-$1$) Signature Self-Test (`2`-channel & `3`-channel):** Degree-2/3 Chen–Zinbiel shuffle err $\le 1.95 \times 10^{-14}$, discrete quasi-shuffle err $\le 2.13 \times 10^{-14}$, exact weight-0 vs weight-1 Lévy area identity err `4.44e-16`.
- **Exact Cap-$4$ vs Cap-$5$ Dyadic Analytic Cross-Check:** **`0` errors** (`den4 = 512`, `den5 = 4096`).

**Table 2 — High-Altitude Bulk $\mathrm{PBT}_n$ & Dendriform Lévy Area Rates (`[C]`, Exact 192-Bit Unconditioned Trajectories, $\ge 240,000$ Steps/Map):**

| Ensemble | $\mathrm{TV}_4(\mathrm{RW}_3)$ | $\chi_{\mathrm{PBT}_4}$ | `Forb4` | $\mathrm{TV}_5(\mathrm{RW}_3)$ | $\chi_{\mathrm{PBT}_5}$ | `Forb5` | $A(v,v')$ | $A(c,c')$ | $A(\Delta B,\Delta B')$ | $A(v,c)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Exact `RW(q=3)`** | **`0.00000`** | **`0.12500`** | **`0`** | **`0.00000`** | **`0.26563`** | **`0`** | **`-1.00000`** | **`-0.08496`** | **`-1.08496`** | **`0.00000`** |
| `3x+1` | `0.00231` | `0.12804` | **0** | `0.00354` | `0.26904` | **0** | `-1.00454` | `-0.08500` | `-1.09101` | `+0.00095` |
| `3x-1` | `0.00290` | `0.13012` | **0** | `0.00391` | `0.27157` | **0** | `-0.99606` | `-0.08500` | `-1.08160` | `-0.00118` |
| `3x+5` | `0.00281` | `0.12607` | **0** | `0.00467` | `0.26689` | **0** | `-0.99081` | `-0.08500` | `-1.07614` | `-0.00007` |
| `3x-5` | `0.00201` | `0.12862` | **0** | `0.00471` | `0.27053` | **0** | `-0.99749` | `-0.08500` | `-1.08139` | `+0.00026` |
| `3x+7` | `0.00089` | `0.12638` | **0** | `0.00334` | `0.26920` | **0** | `-1.00380` | `-0.08500` | `-1.08969` | `+0.00007` |
| `3x+13` | `0.00240` | `0.12943` | **0** | `0.00369` | `0.27103` | **0** | `-0.99997` | `-0.08500` | `-1.08423` | `-0.00006` |
| `GeomRW(3)` | `0.00260` | `0.12697` | **0** | `0.00492` | `0.26949` | **0** | `-1.00658` | `-0.08500` | `-1.09069` | `+0.00057` |
| `SyncVM3(0.25)` | **`0.14117`** | `0.11879` | 0 | **`0.18802`** | `0.24470` | 0 | **`-0.93947`** | `-0.08500` | **`-1.02437`** | `+0.00147` |
| `5x+1` | `0.37421` | `0.68829` | 7,209 | `0.44510` | `0.76185` | 15,112 | `-0.99844` | **`-0.16026`** | `-1.15985` | `-0.00136` |
| `7x+1` | `0.42425` | `0.69265` | 11,999 | `0.52276` | `0.74806` | 24,649 | `-1.00141` | **`-0.09483`** | `-1.09698` | `+0.00091` |
| `F2[t]` | `0.21303` | `0.37206` | 9,491 | `0.28058` | `0.42722` | 20,470 | `-1.00345` | **`0.00000`** | `-1.00345` | `0.00000` |
| `IID(S_n)` | `0.24976` | `0.00487` | 20,124 | `0.35420` | `0.00693` | 43,781 | `-0.99753` | **`-0.12144`** | `-1.11934` | `-0.00001` |

---

## 3. Cyclic $\mathrm{PBT}_n$ Tree-Operad Chirality, Dendriform Lévy Area & Cyclic $A_\infty$ Massey Norm on Real Primitive Cycles (`Instrument 3`)

### 3.1 Theorem `[P3]` — Exact Cyclic-Rotation Invariance, Vervaat Dendriform Area Identity & SPD Cholesky Reduction

For any primitive parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum v_j$), let $\ell_j = \ln C_j(\mathbf{v})$ be the exact zero-subtraction log-space cyclic orbit, let $W_k = \sum_{i=0}^{k-1} (S - L v_i) \in \mathbb{Z}$ be the exact integer bridge, and let $j^* = \arg\min_{0 \le j < L} (W_j, \mathrm{lex}(\sigma^j \mathbf{v}))$ be the unique canonical Vervaat root, with rooted coordinates $\widehat{v}_k = v_{(j^*+k)\bmod L}$, $\tilde{v}_k = \widehat{v}_k - S/L$, and $\tilde{W}_k = (W_{(j^*+k)\bmod L} - W_{j^*})/L \ge 0$.

**Theorem `[P3]` (Exact Cyclic-Rotation Invariance, Vervaat Dendriform Area Identity & Cholesky $A_\infty$ Massey Formula):**
1. **Bit-Exact Cyclic-Rotation Invariance & Arrangement Sensitivity:** Because $\mathbf{v}$ is primitive, all $L$ cyclic shifts $\sigma^j \mathbf{v}$ are pairwise distinct, making $j^*$ strictly equivariant under cyclic shifts. Consequently, all `8` operadic/dendriform/$A_\infty$ observables — `pbt4_tv`, `pbt5_tv`, `pbt5_chiral`, `pbt5_ent`, `dend_levy_area`, `zinb_3norm`, `prelie_ratio` (on the noncommutative $2\times 2$ Collatz-cocycle Rota–Baxter algebra), and `ainf_m3_norm` ($\|m_3^{\mathrm{HTT}}(G_{\mathrm{NVG}})\|_F$) — are **exact cyclic-rotation invariants** while remaining **genuinely arrangement-sensitive** across non-cyclic permutations of $\mathbf{v}$.
2. **Exact Vervaat Dendriform Lévy Area Identity:** Since $\sum_{t=0}^{L-1} \tilde{v}_t = 0$ and $\tilde{W}_{k+1} - \tilde{W}_k = -\tilde{v}_k$ ($\tilde{W}_0 = \tilde{W}_L = 0$), the cyclic Vervaat dendriform Lévy area satisfies the exact closed-form identity
   $$A_{\mathrm{dend}}(\tilde{W}, \tilde{v}) := \frac{1}{2 L^2} \sum_{0 \le s < t < L} \bigl(\tilde{W}_s \tilde{v}_t - \tilde{v}_s \tilde{W}_t\bigr) = \frac{1}{L^2} \sum_{k=0}^{L-1} \tilde{W}_k^2 - \frac{1}{4 L^2} \sum_{k=0}^{L-1} \tilde{v}_k^2.$$
3. **Exact SPD Cholesky Representation of $\|m_3^{\mathrm{HTT}}(G_{\mathrm{NVG}})\|_F$:** Because the cyclic natural visibility graph $G_{\mathrm{NVG}}(\mathbf{v})$ contains the $L$-cycle, it is always connected with unique harmonic unit vector $\phi_{0,k} = \sqrt{d_k / \sum_j d_j}$. Hence $M := \mathcal{L}_{\mathrm{NVG}} + \phi_0 \phi_0^T$ is strictly symmetric positive definite with $M^{-1} = h_0 + \phi_0 \phi_0^T$ and $M^{-2} = h_0^2 + \phi_0 \phi_0^T$, yielding the exact eigensolver-free formula
   $$\|m_3^{\mathrm{HTT}}(G_{\mathrm{NVG}})\|_F^2 = 2 \sum_{k=0}^{L-1} \phi_{0,k}^2 \Bigl(\|M^{-1} e_k\|_2^2 - \phi_{0,k}^2 + \bigl((M^{-1})_{kk} - \phi_{0,k}^2\bigr)^2\Bigr).$$

*Proof.* (1) Cyclic shifts permute the $L$ cyclic windows identically (invariance of `pbt4_tv, pbt5_tv, pbt5_chiral, pbt5_ent`), preserve the canonical rooted sequence $(\widehat{v}, \tilde{W}, \widehat{\ell})$ verbatim (invariance of `dend_levy_area, zinb_3norm, prelie_ratio`), and induce a graph isomorphism of $G_{\mathrm{NVG}}$ (invariance of `ainf_m3_norm` by `[P1b]`). (2) Using $\sum_{t=s+1}^{L-1} \tilde{v}_t = -\sum_{t=0}^s \tilde{v}_t = \tilde{W}_{s+1}$ and $\sum_{s=0}^{t-1} \tilde{v}_s = -\tilde{W}_t$, $\sum_{s<t}(\tilde{W}_s \tilde{v}_t - \tilde{v}_s \tilde{W}_t) = \sum_{k=0}^{L-1}(\tilde{W}_k \tilde{W}_{k+1} + \tilde{W}_k^2) = 2\sum_k \tilde{W}_k^2 - \frac{1}{2}\sum_k (\tilde{W}_{k+1} - \tilde{W}_k)^2 = 2\sum_k \tilde{W}_k^2 - \frac{1}{2}\sum_k \tilde{v}_k^2$; dividing by $2 L^2$ proves (2). (3) Follows immediately from orthogonality $\phi_0 \perp \mathrm{im}(\mathcal{L}_{\mathrm{NVG}})$ and `[P1b](1)`. $\square$

### 3.2 Complete Real-Cycle Atlas & Stouffer $Z$-Score Battery (`[C]`, `[R]`)

Enumerating all primitive positive odd cycles ($L \ge 5$, $|d| \le 199$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$) yields **`413` primitive cycles**: `3x+d (d>0)` (`92` Str.A, `41` Str.B), `3x+d (d<0)` (`0` Str.A [proved empty], `79` Str.B; pooled `3x+d` Str.B $N = 120$), `5x+d` (`44` Str.A, `95` Str.B), and `7x+d` (`14` Str.A, `48` Str.B).

**Self-Test Verification (`[C]`, `inst3_cycle_operad.c`, `0` Discrepancies):**
- Exact $O(L)$ zero-subtraction log-space solver vs integer cycle values across all `413` cycles: **`0` order mismatches**, `max_closure_err = 1.901e-13`.
- Exact Vervaat dendriform Lévy area identity (`[P3](2)`): **`max_err = 1.110e-15`**.
- Exact SPD Cholesky vs Householder `tred2+tql2` cross-check of $\|m_3^{\mathrm{HTT}}\|_F$ (`50` cycles): **`max_err = 1.110e-14`**.
- Cyclic-rotation invariance across all **`6,017` nontrivial cyclic shifts** on all `413` cycles: **`0` failures** (`0.000e+00` bit-exact on `pbt4_tv, pbt5_tv, pbt5_chiral, pbt5_ent, dend_levy_area, zinb_3norm`; `7.772e-16` on `prelie_ratio`; `2.398e-14` on `ainf_m3_norm`).
- Arrangement-sensitivity witness (`3x+5`, $x_{\min}=187, L=17, S=27$ vs sorted multiset $\mathbf{v}$): **`8/8` observables sensitive** (`pbt4_tv`: `0.2721 -> 0.5147`, `pbt5_chiral`: `0.7647 -> 0.4706`, `pbt5_ent`: `3.7345 -> 2.3960`, `dend_levy_area`: `0.3941 -> 1.0432`, `zinb_3norm`: `0.1607 -> 0.2082`, `prelie_ratio`: `0.9290 -> 0.9685`, `ainf_m3_norm`: `2.5146 -> 1.9493`).

**Table 3A — Stouffer $Z$-Scores (`Mean` / $Z_{\mathcal{P}(\mathbf{v})}$ / $Z_{\mathcal{G}(L,S)}$, `MC = 120` Null Draws Each) Across All Strata (`[C]`, `[R]`):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$) | `3x+d` ($d>0$) Str B ($N=41$) | `3x+d` ($d<0$) Str B ($N=79$) | **`3x+d` Pooled Str B ($N=120$)** | `5x+d` Str A ($N=44$) | `5x+d` Str B ($N=95$) | `7x+d` Str A ($N=14$) | `7x+d` Str B ($N=48$) |
|---|---|---|---|---|---|---|---|---|
| `pbt4_tv` | `0.349` / `-3.66` / `-4.10` | `0.408` / `+0.03` / `+0.61` | `0.419` / `+0.64` / `+0.33` | **`0.415` / `+0.53` / `+0.62`** | `0.420` / `+0.59` / `-0.55` | `0.393` / `-1.92` / `-0.29` | `0.520` / `-1.52` / `-0.23` | `0.599` / `-1.16` / `-1.35` |
| `pbt5_tv` | `0.594` / `-2.75` / `-2.79` | `0.634` / `+0.52` / `+0.68` | `0.658` / `+0.75` / `+0.44` | **`0.650` / `+0.91` / `+0.76`** | `0.605` / `+0.52` / `-0.41` | `0.584` / `-1.53` / `+0.15` | `0.722` / `-1.12` / `-0.02` | `0.807` / `-1.44` / `-1.44` |
| `pbt5_chiral` | `0.659` / `-1.41` / `-1.72` | `0.747` / `-0.63` / `-0.20` | `0.810` / `+0.48` / `+0.57` | **`0.789` / `+0.02` / `+0.35`** | `0.777` / `-0.07` / `+0.25` | `0.801` / `+0.38` / `-0.79` | `0.800` / `+1.25` / `+0.41` | `0.820` / `-0.47` / `-1.13` |
| `pbt5_ent` | `3.470` / `+1.08` / `+1.69` | `3.212` / `-0.12` / `-0.57` | `3.096` / `+0.15` / `-0.19` | **`3.135` / `+0.07` / `-0.48`** | `3.153` / `+1.30` / `+0.60` | `3.083` / `-0.43` / `+1.03` | `2.894` / `-0.69` / `-0.24` | `2.490` / `+1.02` / `+1.52` |
| `dend_levy_area` | `0.717` / `+2.25` / `+2.58` | `0.281` / `-1.25` / `+0.26` | `0.235` / `+0.71` / `+0.31` | **`0.251` / `-0.16` / `+0.40`** | `1.181` / `+0.75` / `+2.12` | `0.856` / `+1.80` / `+0.70` | `1.125` / `-0.33` / `-0.52` | `0.865` / `+0.98` / `-0.83` |
| `zinb_3norm` | `0.150` / `+2.14` / `+2.20` | `0.147` / `-0.91` / `-0.96` | `0.155` / `+0.67` / `+0.81` | **`0.152` / `+0.01` / `+0.09`** | `0.153` / `+1.48` / `+1.35` | `0.154` / `+0.80` / `+1.03` | `0.146` / `-0.38` / `+0.03` | `0.166` / `+0.55` / `+0.88` |
| `prelie_ratio` | `0.886` / `+1.78` / `+1.89` | `0.903` / `-1.49` / `-1.07` | `0.916` / `+0.47` / `+0.57` | **`0.911` / `-0.49` / `-0.16`** | `0.856` / `+0.62` / `+0.18` | `0.870` / `+0.46` / `+0.88` | `0.835` / `+1.32` / `+0.93` | `0.800` / `-0.13` / `+0.91` |
| `ainf_m3_norm` | `2.233` / `-2.32` / `-2.08` | `2.085` / `+0.21` / `+0.11` | `1.939` / `+0.35` / `+0.19` | **`1.989` / `+0.41` / `+0.21`** | `2.040` / `+0.27` / `+0.41` | `1.988` / `-2.54` / `-2.51` | `1.816` / `-0.39` / `-0.50` | `1.467` / `-2.26` / `-1.75` |
| **`max \|Z\|`** | `3.66` / `4.10` | **`1.49` / `1.07`** | **`0.75` / `0.81`** | **`0.91` / `0.76`** | `1.48` / `2.12` | `2.54` / `2.51` | `1.52` / `0.93` | `2.26` / `1.75` |

**Table 3B — Benchmark Landmark Primitive Cycle Operadic Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Stratum | `pbt4_tv` | `pbt5_tv` | `pbt5_chiral` | `pbt5_ent` | `dend_levy_area` | `zinb_3norm` | `prelie_ratio` | `ainf_m3_norm` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | `0.5000` | `0.7656` | `1.0000` | `2.8074` | `0.2784` | `0.1603` | `0.8882` | `1.6699` |
| `3x+5` | 187 | 17 | 27 | B | `0.2721` | `0.5037` | `0.7647` | `3.7345` | `0.3941` | `0.1607` | `0.9290` | `2.5146` |
| `3x-113` | 769 | 44 | 69 | B | `0.2159` | `0.3821` | `0.7273` | `4.2716` | `0.1830` | `0.1381` | `0.9452` | `3.6325` |
| `3x+125` | 899 | 74 | 118 | B | `0.2703` | `0.3442` | `0.7838` | `4.1850` | `0.2581` | `0.1306` | `0.9338` | `3.8273` |
| `3x+143` | 7 | 80 | 140 | A | `0.2125` | `0.3469` | `0.4625` | `4.5426` | `0.6230` | `0.1132` | `0.9332` | `3.6746` |
| `5x+67` | 17 | 167 | 393 | A | `0.1740` | `0.2633` | `0.7066` | `4.3177` | `1.7393` | `0.1321` | `0.9164` | `2.9746` |
| `5x+141` | 3197 | 124 | 288 | B | `0.1215` | `0.1735` | `0.6774` | `4.0381` | `1.3644` | `0.1168` | `0.9112` | `3.2637` |
| `7x-47` | 247 | 15 | 42 | B | `0.5185` | `0.6987` | `0.4000` | `3.9069` | `1.4876` | `0.1655` | `0.8737` | `2.0654` |

- **Key Refutation (`[R]`):** The solitary moderate shift in `3x+d (d>0) Stratum A` (`pbt4_tv`: `Z_P = -3.66, Z_G = -4.10`) is an elementary small-altitude ($x_{\min} < d$) additive $+d$ boost artifact — structurally impossible for any nontrivial `3x+1` cycle (where $x_{\min} \ge 3 > 1$). The moment $x_{\min} \ge |d|$ (Stratum B), every single operadic, planar binary tree, chirality, Vervaat dendriform Lévy area, Zinbiel 3-tensor, Pre-Lie commutator, and cyclic $A_\infty$ transferred Massey norm collapses completely into both exact null ensembles (**pooled `3x+d` Stratum B: `max |Z_P| = 0.91`, `max |Z_G| = 0.76`**; **`0/112`** Stratum B cells survive Bonferroni correction across all `q in {3, 5, 7}`).

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 462`)

- **Kill-Switch Verdict (`[R]`):** Algebraic operads, Koszul duality, Rota–Baxter tridendriform / dendriform / Zinbiel / Pre-Lie splittings, Kadeishvili–Merkulov $A_\infty$ homotopy transfer, and the planar binary tree operad ($\mathrm{PBT}_n$) yield four crisp, exact unconditional structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) — including exact `2/14` ($Y_4$) and `11/42` ($Y_5$) bulk forbidden-tree laws, exact dyadic mirror chiralities $1/8$ and $17/64$, and the exact piecewise-linear Sturmian MSB-carry dendriform Lévy area law $\frac{3}{2} - \log_2 3$ — yet every single invariant is **100% $(q,d)$-locked on $2$-adic graphs**, **100% $d$-locked on prime-affine graphs ($p \nmid d$)**, **100% $d$-blind in high-altitude bulk trajectories**, and **null-indistinguishable on all Stratum B real primitive cycles (`max |Z_P| = 0.91`, `max |Z_G| = 0.76`)**. **Elimination Filter Test `462` (`C435`) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone C11 verification suite (`inst1_operad_ainf.c`, `inst2_pbt_dendriform.c`, `inst3_cycle_operad.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) exits `0` in **`10.370 s`** with **`0` discrepancies** across all self-tests and empirical tables.

---

## Part II — Continent C436 (Test 463)

# Wave 192B-B (`C436`, Test `463`): Lamplighter Groups ($\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$ and $\mathbb{Z}_2 \wr \mathbb{Z}_k$), Diestel–Leader Graphs $\mathrm{DL}(2,2)$, Grigorchuk–Żuk Pure-Point Spectrum & Switch-Walk-Switch Carry-Tape Dynamics

**Continent:** `C436` — Lamplighter Groups ($\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$, Finite Wreath Products $\mathbb{Z}_2 \wr \mathbb{Z}_L$ and $\mathbb{Z}_2 \wr D_6$), Diestel–Leader Graphs $\mathrm{DL}(2,2)$, Grigorchuk–Żuk Pure-Point Spectral Measure & Switch-Walk-Switch (SWS) Binary Carry-Tape Dynamics  
**Elimination Filter Entry:** **Test `463` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact / reproducible computation (`0` discrepancies across all three strict-C11 instruments compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, total replay `5.958 s`, exit `0`); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `463` KILLED, `0` LOC Lean):** No lamplighter-group, finite wreath-product, Diestel–Leader $\mathrm{DL}(2,2)$, Grigorchuk–Żuk spectral, or binary carry-tape invariant — including exact SWS and $\mathrm{DL}(2,2)$ pure-point spectra on $\mathbb{Z}_2 \wr \mathbb{Z}_L$, exact $2$-adic carry-tape wreath-product kernels $\mathcal{K}_k^{(q,d)}$ on $\mathbb{Z}_2 \wr \mathbb{Z}_k$, critical zero-drift $\Theta(\sqrt{t})$ lamplighter walks ($Y_t = 2 - v_t$) in $\mathcal{L}_2$, native binary-register lamp-tape carry-toggle dynamics and $\mathrm{DL}(2,2)$ horocyclic height drift, or bit-exact cyclic-rotation-invariant conjugacy-class invariants in $\mathbb{Z}_2 \wr \mathbb{Z}$ and $\mathbb{Z}_2 \wr D_6$ — can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM(0.25)`, `Geom(1/2)` RW) and exact cycle nulls ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Exact Grigorchuk–Żuk Pure-Point Spectrum & Word-Metric Rigidity (`[P1a]`, `[C]`):** The unified Parry / Cleary–Taback word-metric formula on $\mathrm{Cay}(\mathcal{L}_2, \{a, t, t^{-1}\})$ matches exact BFS across the entire radius-`10` ball (`|B_10| = 1,457`, **`0` discrepancies**). Full dense diagonalization of $M_{\mathrm{SWS}} = SWS$ and $M_{\mathrm{DL}} = \frac{1}{4}(t + at + t^{-1} + t^{-1}a)$ on $\mathbb{Z}_2 \wr \mathbb{Z}_L$ ($L = 2..7$, $|G_L| \le 896$) matches the exact analytical pure-point spectrum $\{\cos(m\pi/k)\}$ to `6.106e-15`, and exact infinite-$\mathcal{L}_2$ Kesten–von Neumann return moments $\tau(M_{\mathrm{SWS}}^{2r}) = \frac{1}{2}\tau(M_{\mathrm{DL}}^{2r})$ ($2r = 2..12$) match the Grigorchuk–Żuk pure-point measure $\mu_{\mathrm{SWS}} = \frac{1}{2}\delta_0 + \frac{1}{2}\mu_{\mathrm{DL}}$ to **`7.772e-16`**.
   - **Exact $2$-Adic Carry-Tape Wreath-Product Conjugacy (`[P1b]`, `[C]`):** Via the Lagarias–Bernstein parity bijection $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}_2^k$, the entire $k$-bit carry-tape wreath-product Markov kernel $\mathcal{K}_k^{(q,d)}$ on $(\mathbb{Z}/2^k\mathbb{Z})^{\mathrm{odd}} \times \mathbb{Z}_k$ is **permutation-conjugate** to one universal $(q, d)$-independent shift kernel $\mathcal{K}_k^{\mathrm{univ}}$ (`max entry diff = 0.000e+00` across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1, F2[t]` for $k = 4..7$, and `0.000e+00` head-step/lamp-weight discrepancies for $k = 4..12$).
   - **Critical Zero-Drift $\Theta(\sqrt{t})$ Collapse & Exact $(q-1)/(2q)$ Carry-Toggle Law (`[P2a]`, `[P2b]`, `[C]`):** Over `3,000` independent orbits $\times$ `256` steps (`768,000` steps/ensemble, `384`-bit odd starts inside an exact `1024`-bit register) across `11` ensembles, all `6` `3x+d` maps, `5x+1`, `7x+1`, and $\mathbb{F}_2[t]$ collapse identically onto the exact critical `Geom(1/2)` zero-drift $\Theta(\sqrt{t})$ lamplighter law ($\mathbb{E}[R_t]/\sqrt{t} \to \sqrt{16/\pi} = 2.256758$, $\mathbb{E}[\|g_t\|_{\mathrm{std}}]/\sqrt{t} \to 8/\sqrt{\pi} = 4.513517$, zero linear speed $\ell = 0$), cleanly separated from biased positive control `SyncVM(0.25)` ($\ell \approx 0.3445 > 0$, `E[||g||]/sqT = 6.251` vs `3.907`). Meanwhile, the native binary-register pre-shift lamp-toggle rate equals the exact uniform-carry theorem $(q-1)/(2q)$ (`0.33333` for all `6` `3x+d` maps with `max|dPreTog| = 0.00011`, `0.40000` for `5x+1`, `0.42858` for `7x+1`, vs `0.49999` for carry-free $\mathbb{F}_2[t]$), and the $\mathrm{DL}(2,2)$ horocyclic height drift $(L_t - L_0)/t = (h_+(t) - S_t)/t \to \log_2(q/4)$ is **100% bulk $d$-blind** (`max|dDL| = 0.00410`).
   - **Real Primitive Cycle Atlas Indistinguishability (`[P3]`, `[C]`, `[R]`):** Across all **`413`** primitive cycles ($L \ge 5$, $|d| \le 199$, `6,430` rotations tested with `0` ULP discrepancies and `max raw rotation err = 7.772e-16`), genuine Collatz-relevant **Stratum B** cycles ($x_{\min} \ge |d|$) are statistically indistinguishable from both exact permutation null $\mathcal{P}(\mathbf{v})$ and exact uniform primitive composition null $\mathcal{G}(L, S)$ across all `8` bit-exact rotation-invariant lamplighter / wreath / Diestel–Leader / lamp-tape observables (**pooled `3x+d` Stratum B, $N = 120$: `max |Stouffer Z_P| = 1.34`, `max |Stouffer Z_G| = 1.33`**).

2. **Five Unconditional Proved Structural Theorems (`[P1a]`–`[P3]`):**
   - **`[P1a]` Exact $\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$ Word-Metric Formula & Grigorchuk–Żuk Pure-Point Spectral Decomposition ($\mu_{\mathrm{SWS}} = \frac{1}{2}\delta_0 + \frac{1}{2}\mu_{\mathrm{DL}}$).**
   - **`[P1b]` Exact $2$-Adic Carry-Tape Wreath-Product Conjugacy on $\mathbb{Z}_2 \wr \mathbb{Z}_k$.**
   - **`[P2a]` Exact Zero-Drift Criticality of $q = 3$ in $\mathbb{Z}_2 \wr \mathbb{Z}$ & $\Theta(\sqrt{t})$ Sublinear Word-Length Law ($\sqrt{16/\pi}$ and $8/\sqrt{\pi}$).**
   - **`[P2b]` Native Binary-Register Carry-Chain Uniformity, Exact $(q-1)/(2q)$ Lamp-Toggle Law & $\mathrm{DL}(2,2)$ Horocyclic Height Drift.**
   - **`[P3]` Characteristic-2 Conjugacy Cancellation $(a, k)(f, 0)(a, k)^{-1} = (T_k f, 0)$, Exact Minimal Conjugacy Word Length $|f|_1 + 2\,\mathrm{span}(f)$ & Finite Wreath Element-Order Formula.**

---

## 1. Exact Grigorchuk–Żuk Pure-Point Spectrum on $\mathbb{Z}_2 \wr \mathbb{Z}_L$ / $\mathrm{DL}(2,2)$, Word-Metric Formula & $2$-Adic Wreath Conjugacy (`Instrument 1`)

### 1.1 Proved Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact $\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$ Word-Metric Formula & Grigorchuk–Żuk Pure-Point Spectral Decomposition):**
Let $\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z} = (\bigoplus_{i \in \mathbb{Z}} \mathbb{Z}_2) \rtimes \mathbb{Z}$ with group law $(f, m)\cdot(g, n) = (f \oplus T_m g,\; m + n)$, where $(T_m g)(j) = g(j - m)$, identity $(0, 0)$, and inverse $(f, m)^{-1} = (T_{-m} f, -m)$. Let $a = (\delta_0, 0)$ (switch lamp at $0$) and $t^{\pm 1} = (0, \pm 1)$ (walk $\pm 1$).
1. **Unified Exact Word Metric (Parry / Cleary–Taback):** For every $(f, m) \in \mathcal{L}_2$, let $a_{\min} := \min(\{0, m\} \cup \mathrm{supp}(f))$ and $b_{\max} := \max(\{0, m\} \cup \mathrm{supp}(f))$. Any word in $S_{\mathrm{std}} = \{a, t, t^{-1}\}$ representing $(f, m)$ must apply $a$ at least once at each site in $\mathrm{supp}(f)$ ($\ge |f|_1$ switches) and trace a lattice walk from $0$ to $m$ visiting both $a_{\min}$ and $b_{\max}$. The two shortest endpoint-visiting walks ($0 \to a_{\min} \to b_{\max} \to m$ of length $-a_{\min} + (b_{\max} - a_{\min}) + (b_{\max} - m) = 2(b_{\max} - a_{\min}) - m$, and $0 \to b_{\max} \to a_{\min} \to m$ of length $2(b_{\max} - a_{\min}) + m$) achieve minimum walk length $2(b_{\max} - a_{\min}) - |m|$ (which also reduces to $|m|$ when $\mathrm{supp}(f) = \emptyset$). Performing one switch on the first visit to each site of $\mathrm{supp}(f)$ attains this bound, yielding the unified identity
   $$\|(f, m)\|_{\mathrm{std}} = |f|_1 + 2\bigl(b_{\max} - a_{\min}\bigr) - |m|.$$
2. **Exact Fourier-Fiber Diagonalization on $\mathbb{Z}_2 \wr \mathbb{Z}_L$ ($L \ge 2$, $|G_L| = L \cdot 2^L$):** Consider the right-regular Markov operators
   $$M_{\mathrm{SWS}} := S W S = \frac{1}{8}(I + R_a)(R_t + R_{t^{-1}})(I + R_a), \qquad M_{\mathrm{DL}} := \frac{1}{4}(R_t + R_{at} + R_{t^{-1}} + R_{t^{-1}a}) = \frac{1}{2}(R_S R_t + R_{t^{-1}} R_S),$$
   where $R_S = \frac{1}{2}(I + R_a)$ is an orthogonal projection. Decomposing $\ell^2(\mathbb{Z}_2 \wr \mathbb{Z}_L) = \bigoplus_{\omega \in \{0,1\}^L} V_\omega$ into lamp-group Fourier fibers $\psi_{\omega,\phi}(f, m) = (-1)^{\langle \omega, f \rangle} \phi(m)$ ($V_\omega \cong \mathbb{C}^L$), we have $R_a \psi_{\omega,\phi}(f,m) = (-1)^{\omega_m}\psi_{\omega,\phi}(f,m)$ and $R_t \psi_{\omega,\phi}(f,m) = \psi_{\omega,\phi}(f, m+1)$. Thus every fiber $V_\omega$ is invariant under both $M_{\mathrm{SWS}}$ and $M_{\mathrm{DL}}$, with $R_S|_{V_\omega} = \mathrm{diag}(1 - \omega_0, \dots, 1 - \omega_{L-1})$:
   - For $\omega = 0^L$, $R_S = I_L$, so $M_{\mathrm{SWS}}|_{V_{0^L}} = M_{\mathrm{DL}}|_{V_{0^L}} = \frac{1}{2}A_{C_L}$ has eigenvalues $\{\cos(2\pi j/L) : 0 \le j < L\}$.
   - For $\omega \neq 0^L$ with $c \ge 1$ ones partitioning the cycle $C_L$ into $c$ maximal contiguous zero-runs of lengths $r_1, \dots, r_c \ge 0$ ($\sum_{i=1}^c (r_i + 1) = L$):
     - $M_{\mathrm{SWS}}|_{V_\omega}$ vanishes on the $c$ one-sites ($c$ eigenvalues $0$) and acts as $\frac{1}{2}A_{P_{r_i}}$ on each zero-run $r_i \ge 1$, giving eigenvalues $\{\cos(j\pi/(r_i + 1)) : 1 \le j \le r_i\}$.
     - $M_{\mathrm{DL}}|_{V_\omega}$ cuts the edge $(m, m+1)$ precisely at each $\omega_m = 1$, decomposing $C_L$ into $c$ disjoint paths $P_{r_i + 1}$ with eigenvalues $\{\cos(j\pi/(r_i + 2)) : 1 \le j \le r_i + 1\}$.
   Hence **every eigenvalue of both $M_{\mathrm{SWS}}$ and $M_{\mathrm{DL}}$ on $\mathbb{Z}_2 \wr \mathbb{Z}_L$ lies in $\{\cos(m\pi/k)\}$**.
3. **Exact Infinite-$\mathcal{L}_2$ Kesten–von Neumann Pure-Point Spectral Measure & Odd-$L$ Moment Rigidity:** As $L \to \infty$, $\omega$ becomes i.i.d. $\mathrm{Bern}(1/2)$ on $\mathbb{Z}$, where each maximal block `1 0^r 1` ($r \ge 0$) occurs with density $2^{-(r+2)}$. For any reduced fraction $m/k$ ($k \ge 2$, $1 \le m < k$, $\gcd(m, k) = 1$), $\cos(m\pi/k)$ appears in $P_{r+1}$ ($M_{\mathrm{DL}}$) iff $k \mid (r+2)$ ($r+2 = nk$, $n \ge 1$), yielding exact Grigorchuk–Żuk point masses
   $$\mu_{\mathrm{DL}}\!\left(\left\{\cos\frac{m\pi}{k}\right\}\right) = \sum_{n=1}^\infty 2^{-nk} = \frac{1}{2^k - 1}, \qquad \mu_{\mathrm{SWS}} = \frac{1}{2}\delta_0 + \frac{1}{2}\mu_{\mathrm{DL}},$$
   with total mass $\sum_{k=2}^\infty \frac{\varphi(k)}{2^k - 1} = \left(\sum_{k=1}^\infty \frac{\varphi(k) x^k}{1-x^k}\right)_{x=1/2} - 1 = \frac{1/2}{(1/2)^2} - 1 = 1$ (Lambert totient identity) and exact return-moment halving $\tau(M_{\mathrm{SWS}}^{2r}) = \frac{1}{2}\tau(M_{\mathrm{DL}}^{2r})$ for all $r \ge 1$. Moreover, on finite $\mathbb{Z}_2 \wr \mathbb{Z}_L$, no even closed walk of length $2r$ can wrap around $C_L$ if $2r < L$ (for even $L$) or $2r < 2L$ (for odd $L$, since winding once around an odd cycle requires odd step count), so $\frac{1}{|G_L|}\mathrm{Tr}(M_{\mathrm{SWS},L}^{2r}) = \tau(M_{\mathrm{SWS}}^{2r})$ identically for all $2r < 2L$ when $L$ is odd (in particular all $2r \le 12$ at $L = 7$). $\square$

**Theorem `[P1b]` (Exact $2$-Adic Carry-Tape Wreath-Product Conjugacy on $\mathbb{Z}_2 \wr \mathbb{Z}_k$):**
For any odd $(q, d)$ (and for carry-free $\mathbb{F}_2[t]$ via $U_{\mathbb{F}_2[t]}(P) = P/t$ if $t \mid P$ else $((t+1)P + 1)/t$), let $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ act on odd $2$-adic integers $2\mathbb{Z}_2 + 1$ with normalized Haar measure $\mu_{\mathrm{odd}}$, and let $\mathcal{W}_k^{(q,d)}: (f_x, p) \mapsto (f_{T_{q,d}(x) \bmod 2^k},\, (p + v_2(qx+d)) \bmod k)$ be the induced $k$-bit carry-tape wreath-product Markov chain on $(\mathbb{Z}/2^k\mathbb{Z})^{\mathrm{odd}} \times \mathbb{Z}_k$ (state space size $N_k = k \cdot 2^{k-1}$).
1. **Exact Haar Stationarity & Joint Independence:** For every odd $y \bmod 2^k$ and every $v \ge 1$, the event $\{T_{q,d}(x) \equiv y \pmod{2^k},\; v_2(qx+d) = v\}$ is the unique odd cylinder $x \equiv q^{-1}(2^v y - d) \pmod{2^{k+v}}$ of exact Haar measure $2^{-(k+v-1)} = 2^{-(k-1)} \cdot 2^{-v}$. Hence $T_{q,d}(x) \bmod 2^k$ is exact uniform on odd $k$-bit residues (lamp weight $|f|_1 \sim 1 + \mathrm{Bin}(k-1, 1/2)$, mean $\frac{k+1}{2}$, variance $\frac{k-1}{4}$), strictly independent of $v_2(qx+d) \sim \mathrm{Geom}(1/2)$.
2. **Universal Wreath-Kernel Conjugacy:** The $k$-bit Terras parity map $\Phi_k^{(q,d)}(x) = (U_{q,d}^0(x) \bmod 2, \dots, U_{q,d}^{k-1}(x) \bmod 2)$ is a bijection $\mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}_2^k$ preserving oddness ($b_0 = 1$) and translating $T_{q,d}$ into a left bit-shift by $v_0 = \min\{j \ge 1 : b_j = 1\}$ with $v_0$ fresh i.i.d. $\mathrm{Bern}(1/2)$ top bits (and uniform reset when $b_1 = \dots = b_{k-1} = 0$). Therefore the permutation matrix $\Pi_k^{(q,d)}$ induced by $(x, p) \mapsto (\Phi_k^{(q,d)}(x), p)$ conjugates the **entire** wreath-product Markov kernel $\mathcal{K}_k^{(q,d)}$ to one universal $(q, d)$-independent shift kernel $\mathcal{K}_k^{\mathrm{univ}} = \Pi_k^{(q,d)} \mathcal{K}_k^{(q,d)} (\Pi_k^{(q,d)})^T$ across all odd $(q, d)$ and $\mathbb{F}_2[t]$.
3. **Carry-Free $\mathbb{F}_2[t]$ Contrast:** Whereas the wreath-product transition kernel $\mathcal{K}_k^{(q,d)}$ is 100% $(q, d)$- and $\mathbb{F}_2[t]$-invariant, the raw pre-shift register update $x \mapsto qx + d \bmod 2^k$ separates integer arithmetic (nonlinear binary carry propagation with asymptotic odd-carry density $(q-1)/(2q)$, proved in `[P2b]`) from carry-free $\mathbb{F}_2[t]$ ($((t+1)x + 1) \oplus x = (tx) \oplus 1$, zero carries identically, exact odd-residue toggle rate $\frac{1}{k}(1 + 1 + \frac{k-2}{2}) = \frac{k+2}{2k} \to \frac{1}{2}$). $\square$

### 1.2 Computational Verification (`[C]`, `0` Discrepancies)

- **Section 1A (`inst1_lamplighter_gz.c`):** `10,000` random group-axiom + inverse word-length symmetry trials on $\mathcal{L}_2 = \mathbb{Z}_2 \wr \mathbb{Z}$: **`err = 0`**. Exact BFS on $\mathrm{Cay}(\mathcal{L}_2, \{a, t, t^{-1}\})$ through radius `10` (`|B_10| = 1,457`, sphere sizes $|S_0..S_{10}| = 1, 3, 6, 12, 22, 40, 71, 123, 212, 360, 607$): **`0` word-metric discrepancies**.

**Table 1B-1 — Full Dense Diagonalization of $M_{\mathrm{SWS}}$ and $M_{\mathrm{DL}}$ on $\mathbb{Z}_2 \wr \mathbb{Z}_L$ vs Analytical Grigorchuk–Żuk Spectrum (`0` errors):**

| $L$ | $|G_L|$ | `SWS_eig_err` | `DL_eig_err` | $\frac{1}{|G_L|}\mathrm{Tr}(M_{\mathrm{SWS}}^2)$ | $\frac{1}{|G_L|}\mathrm{Tr}(M_{\mathrm{SWS}}^4)$ | $\frac{1}{|G_L|}\mathrm{Tr}(M_{\mathrm{DL}}^2)$ | $\frac{1}{|G_L|}\mathrm{Tr}(M_{\mathrm{DL}}^4)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `8` | `3.331e-16` | `2.776e-16` | `0.25000000` | `0.25000000` | `0.37500000` | `0.28125000` |
| `3` | `24` | `2.220e-16` | `4.441e-16` | `0.12500000` | `0.06250000` | `0.25000000` | `0.12500000` |
| `4` | `64` | `5.551e-16` | `1.776e-15` | `0.12500000` | `0.07031250` | `0.25000000` | `0.13281250` |
| `5` | `160` | `1.332e-15` | `2.442e-15` | `0.12500000` | `0.06250000` | `0.25000000` | `0.12500000` |
| `6` | `384` | `1.776e-15` | `4.219e-15` | `0.12500000` | `0.06250000` | `0.25000000` | `0.12500000` |
| `7` | `896` | `4.663e-15` | `6.106e-15` | `0.12500000` | `0.06250000` | `0.25000000` | `0.12500000` |

**Table 1B-2 — Infinite-$\mathcal{L}_2$ Kesten–von Neumann Pure-Point Return Moments (`2r = 2..12`, total mass `1.000000000000000`, max err `7.772e-16`):**

| $2r$ | $\tau(M_{\mathrm{SWS}}^{2r})$ Exact | Grigorchuk–Żuk Sum | `err_SWS` | $\tau(M_{\mathrm{DL}}^{2r})$ Exact | `err_DL` | $|\tau_{\mathrm{SWS}}/\tau_{\mathrm{DL}} - \frac{1}{2}|$ | $|\tau_{L=7} - \tau_\infty|_{\mathrm{SWS}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `0.125000000000` ($1/8$) | `0.125000000000` | `3.89e-16` | `0.250000000000` ($1/4$) | `7.77e-16` | `0.00e+00` | `1.39e-16` |
| `4` | `0.062500000000` ($1/16$) | `0.062500000000` | `3.19e-16` | `0.125000000000` ($1/8$) | `6.38e-16` | `0.00e+00` | `4.86e-17` |
| `6` | `0.037109375000` ($19/512$) | `0.037109375000` | `2.98e-16` | `0.074218750000` ($19/256$) | `5.97e-16` | `0.00e+00` | `2.08e-17` |
| `8` | `0.024414062500` ($25/1024$) | `0.024414062500` | `2.29e-16` | `0.048828125000` ($25/512$) | `4.58e-16` | `0.00e+00` | `6.94e-18` |
| `10` | `0.017120361328` | `0.017120361328` | `2.81e-16` | `0.034240722656` | `5.62e-16` | `0.00e+00` | `3.82e-17` |
| `12` | `0.012535095215` | `0.012535095215` | `2.36e-16` | `0.025070190430` | `4.72e-16` | `0.00e+00` | `0.00e+00` |

**Table 1C — Exact $2$-Adic Carry-Tape Wreath Conjugacy (`k = 4..12`, all `6` maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1, F2[t]`, `0` discrepancies):**

| $k$ | $N_k = k 2^{k-1}$ | `bij_err` | $\max\|\Pi \mathcal{K}_k \Pi^T - \mathcal{K}_k^{\mathrm{univ}}\|$ | `v_dist_diff` | `tog(3x+1)` | `tog(3x-1)` | `tog(3x+5)` | `tog(5x+1)` | `tog(7x+1)` | `tog(F2[t])` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `32` | `0` | **`0.000e+00`** | `0.000e+00` | `0.437500` | `0.625000` | `0.562500` | `0.687500` | `0.437500` | `0.750000` |
| `5` | `80` | `0` | **`0.000e+00`** | `0.000e+00` | `0.425000` | `0.550000` | `0.525000` | `0.625000` | `0.425000` | `0.700000` |
| `6` | `192` | `0` | **`0.000e+00`** | `0.000e+00` | `0.406250` | `0.520833` | `0.510417` | `0.593750` | `0.427083` | `0.666667` |
| `7` | `448` | `0` | **`0.000e+00`** | `0.000e+00` | `0.397321` | `0.491071` | `0.486607` | `0.566964` | `0.424107` | `0.642857` |
| `8` | `1024` | `0` | — | `0.000e+00` | `0.388672` | `0.472656` | `0.470703` | `0.544922` | `0.423828` | `0.625000` |
| `10` | `5120` | `0` | — | `0.000e+00` | `0.377734` | `0.444531` | `0.444141` | `0.516016` | `0.424609` | `0.600000` |
| `12` | `24576` | `0` | — | `0.000e+00` | `0.370361` | `0.425944` | `0.425863` | `0.496663` | `0.425212` | `0.583333` |
| **$\infty$** | — | `0` | **`0`** | `0` | **`0.333333`** | **`0.333333`** | **`0.333333`** | **`0.400000`** | **`0.428571`** | **`0.500000`** |

*(Exact stationary lamp-weight moments match $\frac{k+1}{2}$ and $\frac{k-1}{4}$ with `0.000e+00` error for all $k$. Finite-$k$ pre-shift toggle differences among `3x+1`, `3x-1`, and `3x+5` are purely the $O(1/k)$ LSB carry-initialization transient from $C_0 = d$ and vanish identically in the bulk limit as proved in `[P2b]`.)*

---

## 2. Critical Zero-Drift $\mathbb{Z}_2 \wr \mathbb{Z}$ Lamplighter Walk, $\Theta(\sqrt{t})$ Sublinear Scaling & Binary Lamp-Tape Laws (`Instrument 2`)

### 2.1 Proved Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact Zero-Drift Criticality in $\mathbb{Z}_2 \wr \mathbb{Z}$ & $\Theta(\sqrt{t})$ Sublinear Word-Length Law):**
Drive the canonical lamplighter walk $g_0 = (0, 0)$, $g_t = g_{t-1} \cdot (\delta_0^{s_t},\, Y_t) = (f_t, p_t) \in \mathcal{L}_2$ with head step $Y_t = 2 - v_t$ and lamp toggle $s_t = \mathbf{1}_{v_t \ge 2}$.
1. **Exact Zero-Drift Recurrence & Feller Brownian Range Law:** Under $v_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ ($\mathbb{P}(v_t = k) = 2^{-k}$, $k \ge 1$), $\mathbb{E}[v_t] = 2$ and $\mathrm{Var}(v_t) = 2$, so $\mathbb{E}[Y_t] = 0$ and $\sigma^2 := \mathrm{Var}(Y_t) = 2$. By Donsker's invariance principle, $p_{\lfloor ut \rfloor}/\sqrt{2t} \Rightarrow B_u$ (standard Brownian motion on $[0, 1]$). By Feller's exact Brownian range formula $\mathbb{E}[\sup_{u \le 1} B_u - \inf_{u \le 1} B_u] = \sqrt{8/\pi}$ and $\mathbb{E}[|B_1|] = \sqrt{2/\pi}$, the visited range $R_t := \max_{s \le t} p_s - \min_{s \le t} p_s + 1$ and endpoint displacement $|p_t|$ obey
   $$\lim_{t \to \infty} \frac{\mathbb{E}[R_t]}{\sqrt{t}} = \sigma\sqrt{\frac{8}{\pi}} = \sqrt{\frac{16}{\pi}} = \frac{4}{\sqrt{\pi}} \approx 2.256758, \qquad \lim_{t \to \infty} \frac{\mathbb{E}[|p_t|]}{\sqrt{t}} = \sigma\sqrt{\frac{2}{\pi}} = \frac{2}{\sqrt{\pi}} \approx 1.128379.$$
2. **Interior Lamp Equilibration & Exact $\Theta(\sqrt{t})$ Word-Length Constant:** Because $p_t$ is $1$-dimensional recurrent with $\Theta(\sqrt{t})$ local time at every interior visited site (and probability $1/4$ of self-loop lamp toggling $v_t = 2 \iff Y_t = 0, s_t = 1$ per visit), the parity of toggles at interior sites equilibrates to $\mathrm{Bern}(1/2)$, giving $\mathbb{E}[|f_t|_1 / R_t] \to \frac{1}{2}$ and $\mathbb{E}[b_t - a_t]/\sqrt{t} \to 4/\sqrt{\pi}$. Substituting into `[P1a]` ($\|g_t\|_{\mathrm{std}} = |f_t|_1 + 2(b_t - a_t) - |p_t|$), the $\frac{1}{2}R_t$ and $-|p_t|$ terms **cancel exactly in expectation** ($\frac{2}{\sqrt{\pi}} - \frac{2}{\sqrt{\pi}} = 0$), yielding
   $$\lim_{t \to \infty} \frac{\mathbb{E}[\|g_t\|_{\mathrm{std}}]}{\sqrt{t}} = \frac{2}{\sqrt{\pi}} + \frac{8}{\sqrt{\pi}} - \frac{2}{\sqrt{\pi}} = \frac{8}{\sqrt{\pi}} = \sqrt{\frac{64}{\pi}} \approx 4.513517.$$
   Hence the Kaimanovich–Vershik linear speed $\ell := \lim_{t\to\infty}\frac{\mathbb{E}[\|g_t\|_{\mathrm{std}}]}{t} = 0$ and Avez asymptotic entropy $h := \lim_{t\to\infty} H(g_t)/t = 0$.
3. **Biased Positive Control Separation vs Universal Bulk Collapse:** For the biased synchronous-valuation mixture `SyncVM(p)` ($v_t = 1$ with probability $p = 0.25$, else $\mathrm{Geom}(1/2)$), $\mathbb{E}[Y_t] = +p = +0.25 > 0$, forcing transient linear drift $R_t/t \to p = 0.25$ and strictly positive Kaimanovich–Vershik speed $\ell > p > 0$ ($\Theta(t)$ word-length growth). Conversely, because high-altitude trajectories of every odd $(q, d)$ and $\mathbb{F}_2[t]$ have i.i.d. $\mathrm{Geom}(1/2)$ valuations (`[P1b]`), all six `3x+d` maps, `5x+1`, `7x+1`, and $\mathbb{F}_2[t]$ collapse identically onto the exact `Geom(1/2)` $\Theta(\sqrt{t})$ law. $\square$

**Theorem `[P2b]` (Native Binary-Register Lamp-Tape Carry-Chain Uniformity, Exact $(q-1)/(2q)$ Toggle Law & $\mathrm{DL}(2,2)$ Horocyclic Height Drift):**
View the binary expansion of a high-altitude odd iterate $x_t$ as a finite lamp configuration $f_t \in \bigoplus_{j \ge 0}\mathbb{Z}_2$ of bit-length $L_t + 1$ ($L_t = \lfloor \log_2 x_t \rfloor$), paired with $\mathrm{DL}(2,2)$ binary-tree heights $h_+(t) := (L_t - L_0) + S_t$ (cumulative MSB growth from multiplication by $q$) and $h_-(t) := S_t = \sum_{s < t} v_s$ (cumulative LSB shift).
1. **Exact $\mathrm{DL}(2,2)$ Horocyclic Height Drift:** Because $x_{t+1} = (qx_t + d)/2^{v_t} = q 2^{-v_t} x_t(1 + O(|d|/x_t))$, telescoping $\log_2 x_t$ yields exact horocyclic height difference $H_{\mathrm{DL}}(t) := h_+(t) - h_-(t) = L_t - L_0 = t\log_2 q - S_t + O(1)$, hence
   $$\frac{H_{\mathrm{DL}}(t)}{t} = \frac{L_t - L_0}{t} \longrightarrow \log_2\!\left(\frac{q}{4}\right) = \begin{cases} -0.415037 & (q = 3), \\ +0.321928 & (q = 5), \\ +0.807355 & (q = 7), \end{cases}$$
   and $-1.000000$ for $\mathbb{F}_2[t]$ (where multiplication by $t+1$ adds exact degree $+1$).
2. **Exact Uniform Carry Chain & $(q-1)/(2q)$ Pre-Shift Lamp-Toggle Law:** Writing $x = \sum_{j \ge 0} x_j 2^j$ with bulk i.i.d. $\mathrm{Bern}(1/2)$ bits, the exact carry $C_j \in \{0, 1, \dots, q-1\}$ into bit $j$ of $qx + d$ satisfies the Markov recurrence
   $$C_{j+1} = \left\lfloor \frac{q x_j + C_j}{2} \right\rfloor, \qquad \mathrm{bit}_j(qx + d) = (q x_j + C_j) \bmod 2 = x_j \oplus (C_j \bmod 2)$$
   (since $q$ is odd). As $(c, x_j)$ ranges over $\{0, \dots, q-1\} \times \{0, 1\}$, $q x_j + c$ covers $\{0, 1, \dots, 2q-1\}$ bijectively, so every target state $k \in \{0, \dots, q-1\}$ has exact in-degree `2` ($\{2k, 2k+1\}$), making the **uniform distribution $\pi(c) = 1/q$** the unique stationary measure (exponentially mixed past the $O(\log|d|)$ LSB boundary where $C_0 = d$). Because odd $q$ has exactly $(q-1)/2$ odd elements in $\{0, \dots, q-1\}$, the interior bulk pre-shift binary lamp-toggle rate equals
   $$\rho_{\mathrm{tog}}^{\mathrm{pre}}(q) := \mathbb{P}\bigl(\mathrm{bit}_j(qx + d) \neq x_j\bigr) = \mathbb{P}(C_j \text{ odd}) = \frac{q - 1}{2q} = \begin{cases} 1/3 & (q = 3), \\ 2/5 & (q = 5), \\ 3/7 & (q = 7), \end{cases}$$
   contrasting sharply with carry-free $\mathbb{F}_2[t]$ ($\mathrm{bit}_j((t+1)x+1) \oplus x_j = x_{j-1}$, exact rate $\frac{1}{2}$). By contrast, after right-shifting by $v_t \ge 1$, $\mathrm{bit}_j(x_{t+1}) = x_{j+v_t} \oplus F_{j+v_t}(x_0, \dots, x_{j+v_t-1})$ depends linearly on the independent higher bit $x_{j+v_t}$ ($j+v_t > j, v_t$), locking the bulk lamp density $|f_t|_1/L_t \to \frac{1}{2}$ and post-shift toggle rate $\rho_{\mathrm{tog}}^{\mathrm{post}} \to \frac{1}{2}$ identically across all maps. Every bulk quantity is **100% $d$-blind**. $\square$

### 2.2 Computational Verification (`[C]`, `0` Discrepancies)

- **Section 2A Self-Tests (`inst2_lamplighter_walks.c`):** Exact `1024`-bit (`uint64_t[16]`) Syracuse engine vs `unsigned __int128` across `10,000` random `100`-bit odd inputs $\times$ `8` integer maps: **`err = 0`**. Scaling test across $T \in \{256, 1024, 4096, 16384\}$ confirms monotonic $O(1/\sqrt{T})$ convergence of `Geom(1/2)` to exact Feller/Brownian laws (`T = 16384`, `N = 1,000`: `E[R]/sqrt(T) = 2.2707` vs `2.2568`, `rel_err = 0.0062`; `E[||g||]/sqrt(T) = 4.4722` vs `4.5135`, `rel_err = 0.0092`; `E[|f|]/R = 0.4933` vs `0.5000`; linear speed `E[||g||]/T` decays `0.2444 -> 0.1308 -> 0.0669 -> 0.0349 -> 0`), whereas `SyncVM(0.25)` locks onto strictly positive linear speed `E[||g||]/T = 0.3445` (`E[||g||]/sqrt(T) = 44.1006` at $T = 16384$, a `10x` separation).

**Table 2B — Full 11-Ensemble Bulk $\mathbb{Z}_2 \wr \mathbb{Z}$ Lamplighter Walk & Native Binary Lamp-Tape Laws (`N = 3,000` orbits $\times$ `T = 256` steps = `768,000` steps/ensemble, `384`-bit odd starts, interior bulk bits `[8, b-2]`):**

| Map | $\hat{\mathbb{E}}[Y_t]$ | $\mathbb{E}[R_T]/\sqrt{T}$ | $\mathbb{E}[|f_T|_1/R_T]$ | $\mathbb{E}[\|g_T\|]/\sqrt{T}$ | $\mathbb{E}[\|g_T\|]/T$ | $\mathrm{DL}$ Drift | Lamp Dens | Pre-Toggle | Post-Toggle |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `+0.00164` | `2.20933` | `0.46502` | `3.91448` | `0.24465` | `-0.41316` | `0.49952` | **`0.33331`** | `0.50024` |
| `3x-1` | `+0.00130` | `2.20108` | `0.46754` | `3.90917` | `0.24432` | `-0.41348` | `0.49947` | **`0.33333`** | `0.50026` |
| `3x+5` | `-0.00244` | `2.20987` | `0.46744` | `3.93102` | `0.24569` | `-0.41726` | `0.49943` | **`0.33335`** | `0.50025` |
| `3x-5` | `+0.00014` | `2.19900` | `0.46741` | `3.91300` | `0.24456` | `-0.41467` | `0.49939` | **`0.33333`** | `0.50013` |
| `3x+7` | `+0.00054` | `2.17963` | `0.46670` | `3.85756` | `0.24110` | `-0.41427` | `0.49948` | **`0.33336`** | `0.50026` |
| `3x+13` | `-0.00055` | `2.17988` | `0.46581` | `3.86425` | `0.24152` | `-0.41533` | `0.49946` | **`0.33343`** | `0.50024` |
| `5x+1` | `-0.00277` | `2.19692` | `0.46524` | `3.90490` | `0.24406` | **`+0.31953`** | `0.49958` | **`0.40000`** | `0.50020` |
| `7x+1` | `-0.00254` | `2.20452` | `0.46617` | `3.93063` | `0.24566` | **`+0.80505`** | `0.49959` | **`0.42858`** | `0.50008` |
| `F2[t]` | `+0.00163` | `2.18312` | `0.46862` | `3.87227` | `0.24202` | **`-0.99837`** | `0.49999` | **`0.49999`** | `0.50114` |
| `Geom(1/2)` | `-0.00047` | `2.19042` | `0.46591` | `3.90663` | `0.24416` | — | — | — | — |
| `SyncVM(.25)` | **`+0.24998`** | **`4.44163`** | **`0.38078`** | **`6.25100`** | **`0.39069`** | — | — | — | — |

*(Across all `6` `3x+d` maps vs `3x+1`: `max|dR/sqT| = 0.02971`, `max|dW/sqT| = 0.05692`, `max|dDL| = 0.00410`, `max|dPreTog| = 0.00011` — every bulk lamplighter and carry-tape observable is 100% $d$-blind.)*

---

## 3. Cyclic $\mathbb{Z}_2 \wr \mathbb{Z}$ Conjugacy-Class Invariants, Finite Wreath Order & Diestel–Leader Bridge Atlas on Real Primitive Cycles (`Instrument 3`)

### 3.1 Proved Theorem (`[P3]`)

**Theorem `[P3]` (Characteristic-2 Conjugacy Cancellation in $\mathbb{Z}_2 \wr \mathbb{Z}$, Exact Minimal Conjugacy Length & Finite Wreath Element Order):**
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{j=0}^{L-1} v_j$) be a primitive valuation cycle, with cumulative zero-mean horocyclic bridge heights $H_0 = 0$, $H_j = \sum_{r=0}^{j-1}(S - L v_r)$ ($H_L = 0$).
1. **Characteristic-2 Conjugacy Cancellation (`[P3a]`):** Define the strictly zero-displacement cyclic lamplighter word
   $$g_{\mathrm{cyc}}(\mathbf{v}) := \prod_{j=0}^{L-1} \bigl(\delta_0^{\mathbf{1}_{v_j \ge 2}},\; S - L v_j\bigr) = \Bigl(\bigoplus_{\substack{0 \le j < L \\ v_j \ge 2}} \delta_{H_j},\; 0\Bigr) =: \bigl(f_{\mathrm{cyc}}(\mathbf{v}),\; 0\bigr) \in \mathbb{Z}_2 \wr \mathbb{Z}.$$
   For **any** zero-displacement element $g = (f, 0) \in \mathcal{L}_2$ and **any** conjugator $u = (a, k) \in \mathcal{L}_2$, the lamp configuration $a$ cancels identically in characteristic $2$:
   $$u g u^{-1} = (a, k)(f, 0)(T_{-k} a, -k) = (a \oplus T_k f,\; k)(T_{-k} a, -k) = (a \oplus T_k f \oplus T_k T_{-k} a,\; 0) = (T_k f,\; 0).$$
   Under any cyclic rotation $\mathrm{rot}_r(\mathbf{v})$, $g_{\mathrm{cyc}}(\mathrm{rot}_r(\mathbf{v})) = u_r^{-1} g_{\mathrm{cyc}}(\mathbf{v}) u_r = (T_{-H_r} f_{\mathrm{cyc}}(\mathbf{v}),\; 0)$ where $u_r = \prod_{j=0}^{r-1}(\delta_0^{\mathbf{1}_{v_j \ge 2}}, S - L v_j)$. Therefore every translation-invariant functional of $f_{\mathrm{cyc}}(\mathbf{v})$ — including lit-lamp weight `ll_wt_norm` $= |f_{\mathrm{cyc}}|_1 / L$, normalized span `ll_span_norm` $= \mathrm{span}(f_{\mathrm{cyc}})/(LS)$, and support-gap Shannon entropy `ll_gap_ent` — is **exact cyclic-rotation invariant** and genuinely arrangement-sensitive via mod-$2$ altitude interference ($\delta_H \oplus \delta_H = 0$).
2. **Exact Minimal Conjugacy-Class Word Length (`[P3b]`):** Minimizing `|(T_k f, 0)|_std` from `[P1a]` over $k \in \mathbb{Z}$ places the origin inside $[\min\mathrm{supp}(T_k f), \max\mathrm{supp}(T_k f)]$, giving exact conjugacy length
   $$\min_{u \in \mathcal{L}_2} \|u g_{\mathrm{cyc}}(\mathbf{v}) u^{-1}\|_{\mathrm{std}} = |f_{\mathrm{cyc}}|_1 + 2\,\mathrm{span}(f_{\mathrm{cyc}}) \qquad (f_{\mathrm{cyc}} \neq 0),$$
   normalized as `ll_conj_len` $= (|f_{\mathrm{cyc}}|_1 + 2\,\mathrm{span}(f_{\mathrm{cyc}}))/(LS)$.
3. **Finite Wreath-Product Element Orders (`[P3c]`):**
   - In $\mathbb{Z}_2 \wr \mathbb{Z}_L$, the compressed-step element $h_L(\mathbf{v}) = \prod_{j=0}^{L-1}(\delta_0^{\mathbf{1}_{v_j \ge 2}}, (2-v_j) \bmod L) = (f_h, d_h)$ has $d_h \equiv -S \pmod L$, base order $r = L/\gcd(L, S)$, and $h_L(\mathbf{v})^r = (F, 0)$ where $F = \bigoplus_{m=0}^{r-1} T_{m d_h} f_h$. Hence $\mathrm{ord}_{\mathbb{Z}_2 \wr \mathbb{Z}_L}(h_L(\mathbf{v})) = r$ if every $\langle d_h \rangle$-coset in $\mathbb{Z}_L$ has even lamp weight in $f_h$, and $2r$ otherwise.
   - To retain arrangement sensitivity even when $\gcd(L, S) = 1$, we evaluate the conjugacy-invariant element order `wreath_ord_log` $= \ln \mathrm{ord}_{\mathbb{Z}_2 \wr D_6}(h_{D_6}(\mathbf{v}))$ in the non-abelian finite wreath product $\mathbb{Z}_2 \wr D_6$ ($|G| = 2^6 \cdot 12 = 768$) generated by $\gamma(1) = (\delta_0, s)$, $\gamma(2) = (\delta_1, rs)$, $\gamma(\ge 3) = (\delta_2, r^2)$, alongside the dimensionless Diestel–Leader horocyclic bridge area `dl_horo_area` $= \frac{1}{L\cdot\mathrm{range}(H)}\sum_{j=0}^{L-1}(H_j - \min H)$ and the exact binary-register lamp-tape cycle averages `tape_wt_mean` and `tape_toggle_rate` (evaluated on exact odd integer reconstructions $y_j = \max(1, \operatorname{round}(x_j')) \mid 1$ of $x_j' = d\,C_q(\mathrm{rot}_j(\mathbf{v}))/(2^S - q^L)$, agreeing identically with exact integers $x_j$ on every real cycle). $\square$

### 3.2 Self-Tests, Atlas Enumeration & Stratified Stouffer $Z$-Score Battery (`[C]`, `[R]`)

- **Section 3A Self-Tests (`inst3_cycle_lamplighter.c`, `0` errors):**
  - `[P3a]` conjugacy cancellation $(a, k)(f, 0)(a, k)^{-1} = (T_k f, 0)$ (`10,000` trials): **`err = 0`**.
  - $\mathbb{Z}_2 \wr D_6$ group axioms + conjugacy order invariance (`10,000` trials): **`err = 0`**.
  - Arrangement sensitivity on identical-multiset primitive pair `vA = (1,1,1,3,1,2,3,2,4)` vs `vB = (1,1,1,1,2,2,3,3,4)` ($L = 9, S = 18$): **`8/8` observables strictly shift** (`ll_wt_norm`: `0.1111` vs `0.3333`; `ll_conj_len`: `0.0062` vs `0.2407`; `ll_gap_ent`: `0.0000` vs `0.6931`; `wreath_ord_log`: `1.7918` vs `0.6931`; `dl_horo_area`: `0.6667` vs `0.6389`; `tape_toggle_rate`: `0.5074` vs `0.5500`).
- **Section 3B Cycle Atlas (`|d| <= 199`, $L \ge 5$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` primitive cycles** — `3x+d (d>0)`: `92` Stratum A, `41` Stratum B; `3x+d (d<0)`: **`0` Stratum A** (proved empty), `79` Stratum B; `5x+d`: `44` Stratum A, `95` Stratum B; `7x+d`: `14` Stratum A, `48` Stratum B.
  - Exact rational-to-integer cycle reconstruction across all `413` cycles (`6,430` states): **`0` errors**.
  - Theorem `[P3c]` $\mathbb{Z}_2 \wr \mathbb{Z}_L$ element-order closed formula vs direct power across all `413` cycles: **`0` errors**.
  - Bit-exact canonical cyclic-rotation invariance across **`6,430` rotations $\times$ `8` observables**: **`0` ULP discrepancies**; un-canonicalized raw rotation invariance `max_raw_rot_err = 7.772e-16`.

**Table 3C — Stratified Stouffer $Z$-Scores (`M_null = 200` each for exact permutation null $\mathcal{P}(\mathbf{v})$ and exact uniform primitive composition null $\mathcal{G}(L, S)$):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d>0$) Str B ($N=41$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d<0$) Str B ($N=79$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | **Pooled `3x+d` Str B ($N=120$)**<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `5x+d` Str B ($N=95$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `7x+d` Str B ($N=48$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ |
|---|---|---|---|---|---|---|
| `ll_wt_norm` | `0.4326` / `+1.80` / `+2.40` | `0.3889` / `-0.57` / `-0.46` | `0.3575` / `-1.06` / `+0.01` | `0.3683` / **`-1.18`** / **`-0.27`** | `0.5330` / `+0.29` / `+1.02` | `0.7466` / `+0.66` / `+2.96` |
| `ll_span_norm` | `0.1303` / `+1.36` / `+1.98` | `0.0900` / `-1.18` / `-0.76` | `0.0840` / `-0.80` / `-0.80` | `0.0860` / **`-1.34`** / **`-1.09`** | `0.1525` / `+2.86` / `+1.49` | `0.1847` / `+1.00` / `+1.00` |
| `ll_conj_len` | `0.2784` / `+1.39` / `+1.99` | `0.2041` / `-1.17` / `-0.80` | `0.1919` / `-0.79` / `-0.80` | `0.1961` / **`-1.33`** / **`-1.12`** | `0.3291` / `+2.81` / `+1.56` | `0.4184` / `+1.01` / `+1.19` |
| `ll_gap_ent` | `1.2872` / `-0.19` / `+0.61` | `1.0917` / `+1.23` / `+0.07` | `0.8483` / `-1.01` / `-0.26` | `0.9315` / **`-0.15`** / **`-0.16`** | `1.3411` / `-0.40` / `+0.63` | `0.9934` / `+0.49` / `+3.29` |
| `wreath_ord_log` | `1.2774` / `-1.28` / `-1.29` | `1.2992` / `-0.89` / `-1.68` | `1.3684` / `-0.53` / `-0.42` | `1.3448` / **`-0.93`** / **`-1.33`** | `1.3435` / `-1.06` / `-0.65` | `1.4732` / `+1.37` / `+0.85` |
| `dl_horo_area` | `0.5128` / `+1.77` / `+1.87` | `0.4980` / `-0.36` / `-0.19` | `0.5097` / `+0.98` / `+1.44` | `0.5057` / **`+0.59`** / **`+1.05`** | `0.5007` / `+0.44` / `+0.18` | `0.5004` / `+0.02` / `+0.02` |
| `tape_wt_mean` | `0.6232` / `+0.51` / `+0.66` | `0.5926` / `+1.16` / `+0.48` | `0.5718` / `-1.71` / `-1.56` | `0.5789` / **`-0.71`** / **`-0.98`** | `0.5739` / `-0.70` / `-0.29` | `0.5941` / `+1.57` / `+2.53` |
| `tape_toggle_rate` | `0.5724` / `+0.35` / `+0.16` | `0.5216` / `+1.11` / `+1.37` | `0.4933` / `-1.84` / `-1.84` | `0.5029` / **`-0.83`** / **`-0.69`** | `0.5399` / `-1.12` / `-1.03` | `0.5190` / `-0.56` / `-0.79` |
| **max `\|Z\|`** | `1.80` / `2.40` | **`1.23`** / **`1.68`** | **`1.84`** / **`1.84`** | **`1.34`** / **`1.33`** | `2.86` / **`1.56`** | **`1.57`** / `3.29` |

*(Remaining small-altitude Stratum A controls: `5x+d Str A (N=44)` has `max |Z_P| = 1.86`, `max |Z_G| = 1.93`; `7x+d Str A (N=14)` has `max |Z_P| = 2.10`, `max |Z_G| = 1.61`. The lone `Z_G = +3.29` on supercritical `7x+d Str B` `ll_gap_ent` vanishes completely under fixed-multiset $\mathcal{P}(\mathbf{v})$ (`Z_P = +0.49`), reflecting marginal high-$q$ valuation-count compression rather than cyclic arrangement; across all `120` Collatz-relevant `3x+d` Stratum B cycles, all `8` observables lie strictly inside `[-1.34, +1.05]`.)*

**Table 3D — Benchmark Primitive Cycle Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Str | `ll_wt_n` | `ll_span_n` | `ll_conj_l` | `ll_gap_e` | `wr_ord` | `dl_area` | `tape_wt` | `tape_tog` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | `17` | `7` | `11` | B | `0.2857` | `0.0649` | `0.1558` | `0.0000` | `2.4849` | `0.5294` | `0.6259` | `0.5102` |
| `3x+5` | `187` | `17` | `27` | B | `0.3529` | `0.0675` | `0.1481` | `1.3018` | `0.6931` | `0.6212` | `0.5780` | `0.4476` |
| `3x-113` | `769` | `44` | `69` | B | `0.4091` | `0.0451` | `0.0962` | `2.5078` | `1.3863` | `0.5634` | `0.5643` | `0.4886` |
| `3x+125` | `899` | `74` | `118` | B | `0.3108` | `0.0616` | `0.1259` | `2.7958` | `1.7918` | `0.5211` | `0.5500` | `0.4049` |
| `3x+143` | `7` | `80` | `140` | A | `0.2250` | `0.0893` | `0.1802` | `2.7041` | `1.0986` | `0.4585` | `0.5669` | `0.5411` |
| `5x+67` | `17` | `167` | `393` | A | `0.6347` | `0.0694` | `0.1403` | `4.2161` | `1.3863` | `0.5705` | `0.5352` | `0.4344` |
| `5x+141` | `3197` | `124` | `288` | B | `0.5484` | `0.0752` | `0.1522` | `3.7634` | `1.3863` | `0.5101` | `0.5614` | `0.4774` |
| `7x-47` | `247` | `15` | `42` | B | `0.6000` | `0.1714` | `0.3571` | `1.9580` | `1.3863` | `0.5385` | `0.5783` | `0.4766` |

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 463`)

- **Kill-Switch Verdict (`[R]`):** Despite establishing five exact, machine-verified lamplighter and carry-tape theorems — exact Parry / Cleary–Taback word metric and Grigorchuk–Żuk pure-point spectral decomposition $\mu_{\mathrm{SWS}} = \frac{1}{2}\delta_0 + \frac{1}{2}\mu_{\mathrm{DL}}$ (`[P1a]`), exact permutation conjugacy of $2$-adic carry-tape wreath-product kernels $\mathcal{K}_k^{(q,d)}$ (`[P1b]`), exact critical zero-drift $\Theta(\sqrt{t})$ lamplighter scaling constants $\sqrt{16/\pi}$ and $8/\sqrt{\pi}$ (`[P2a]`), exact uniform-carry $(q-1)/(2q)$ pre-shift lamp-toggle law and $\mathrm{DL}(2,2)$ horocyclic height drift (`[P2b]`), and exact characteristic-$2$ conjugacy cancellation $(a,k)(f,0)(a,k)^{-1} = (T_k f, 0)$ (`[P3]`) — **every** local, bulk, and cyclic lamplighter / wreath-product / Diestel–Leader / carry-tape observable is algebraically locked ($2$-adic parity conjugacy or bulk $d$-blindness) or completely indistinguishable from random nulls on genuine Stratum B cycles (`max |Z_P| = 1.34`, `max |Z_G| = 1.33` across `N = 120` `3x+d` Stratum B cycles). **Elimination Filter Test `463` (`C436`) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone strict-C11 suite (`inst1_lamplighter_gz.c`, `inst2_lamplighter_walks.c`, `inst3_cycle_lamplighter.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) passes end-to-end in **`5.958 s`** (`exit 0`, **`0` discrepancies** across all self-tests and verifications).
