# Wave 205A (`C485–C486`, Elimination Filter Tests `522–523`, Candidate Dossier `#214`): Perverse Sheaves, Intersection Cohomology $IH^\bullet$ & BBDG + Algebraic $\mathcal{D}$-Modules, Bernstein–Sato Polynomials & Saito Mixed Hodge Modules

**Combined Wave Verdict: `[R]` — Both Continents (`C485` & `C486`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 176` and `0 / 176` Bonferroni Exceedances at BOTH `3.574` & `4.026` Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C485` (Test `522`):** Perverse sheaves, Goresky–MacPherson intersection cohomology $IH^\bullet$, Stanley toric $g$-polynomials, $S_4$ Kazhdan–Lusztig $IH^\bullet$, BBDG decomposition on conifold & Springer resolution $\widetilde{\mathcal{N}} \to \mathcal{N}$, ADE Picard–Lefschetz / Beilinson quivers, and Kashiwara–Dubson microlocal index (`3.585 s` independent C11 replay, `0` errors).
- **Part II — Continent `C486` (Test `523`):** Algebraic $\mathcal{D}$-modules, Weyl algebra $A_3$, exact symbolic Bernstein–Sato functional equations $P(s) f^{s+1} = b_f(s) f^s$ on `7` classical singularities (smooth, $A_1..A_4$, Cayley cone, $D_4$), Kashiwara rationality, Malgrange–Komatsu irregularity, GKZ holonomic rank, and Deligne–Schmid–Saito monodromy weight filtrations (`3.706 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C485` (Test `522`) — Perverse Sheaves, Intersection Cohomology $IH^\bullet$, BBDG & Microlocal Characteristic Cycles

# Wave 205A-A (`C485`, Elimination Filter Test `522`): Perverse Sheaves, Intersection Cohomology $IH^\bullet$, BBDG Decomposition, Nearby/Vanishing Cycles & Microlocal Characteristic Cycles on the Collatz Map

**Verdict:** **`[R]` ELIMINATED (Comprehensive Null on Arithmetic Obstruction to Collatz Cycles).**  
Across all three standalone strict-C11 instruments (`inst1_perverse_ih.c`, `inst2_bulk_perverse.c`, `inst3_cycle_perverse.c`; full replay via `replay.sh` in **`3.486s`** wall time under `ulimit -v 240000` and `timeout 12s`, **`0` errors** across every identity, theorem audit, and control), every classical perverse-sheaf, $IH^\bullet$, BBDG, Picard–Lefschetz, and Kashiwara–Dubson microlocal theorem verifies to exactness (`0` errors), yet the resulting algebraic and microlocal invariants are **provably blind to $d$** in the $2$-adic cylinder filtration (`[P1a]`), in the prime-affine Schreier stratification for $p \nmid d$ (`[P1b]`), and in 512-bit bulk dynamics (`[P2]`), and produce **`0 / 176` Bonferroni hits** (both at $|Z| \ge 3.574$ and $|Z| \ge 4.026$) across the complete `413`-cycle primitive atlas (`max |Z| = 1.22` under $\mathcal{P}(\mathbf{v})$ and `0.99` under $\mathcal{G}(L,S)$ in pooled `3x±d ALL StratB`, `120` cycles).

---

## Epistemic Tagging Legend
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer/rational or machine-precision verified computation from the C11 instruments.
- **`[R]`** Refuted / eliminated mechanism as a discriminator of $3x+1$ non-trivial cycles.
- **`[H]`** Open structural observation (not claimed as a theorem or Collatz obstruction).

---

## 1. Instrument 1 (`inst1_perverse_ih.c`): Classical Perverse-Sheaf, $IH^\bullet$, BBDG, Vanishing-Cycle & Microlocal Verification + Algebraic Rigidity (`[P1a]`, `[P1b]`)

### 1.1 Classical Theorems Verified to `0` Errors `[C]`
To guarantee that the perverse-sheaf and microlocal machinery is implemented faithfully rather than heuristically, `inst1_perverse_ih.c` executes six exact algebraic/combinatorial verification suites (`0` errors in `0.008s`):

1. **Singular Quadric Cones $Q_3 \subset \mathbb{P}^4$ (Projective Conifold) & $Q_2 \subset \mathbb{P}^3$ ($A_1$ Cone), $IH^\bullet$ Poincaré Duality & BBDG Decomposition `[C]`:**
   - On the 3-fold projective conifold $Q_3 = \{x_0 x_1 - x_2 x_3 = 0\} \subset \mathbb{P}^4$ (cone over $Y = \mathbb{P}^1 \times \mathbb{P}^1$ with isolated ordinary double point $p$), ordinary cohomology gives Betti numbers $b(Q_3) = (1, 0, 1, 0, 2, 0, 1)$, **violating Poincaré duality** ($b_2 = 1 \neq 2 = b_4$).
   - Middle-perversity Goresky–MacPherson intersection cohomology via Deligne truncation $\tau_{\le 2} Rj_* \mathbb{Q}_{Q_3 \setminus \{p\}}$ yields $ib(Q_3) = (1, 0, 2, 0, 2, 0, 1)$, **restoring exact Poincaré duality** $IH^k(Q_3) \cong IH^{6-k}(Q_3)$.
   - **BBDG small resolution** $\pi: \widetilde{Q}_3 \to Q_3$ ($\mathbb{P}^1$-fiber, $2\cdot 1 < 3$): $P(\widetilde{Q}_3; t) = (1+t^2+t^4)(1+t^2) = 1+2t^2+2t^4+t^6 = P_{IH}(Q_3; t)$ (`0` extra perverse summands).
   - **BBDG blowup at $p$** $\beta: \widehat{Q}_3 \to Q_3$ (exceptional divisor $\mathbb{P}^1 \times \mathbb{P}^1$): $P(\widehat{Q}_3; t) = (1+t^2)^3 = P_{IH}(Q_3; t) + t^2 + t^4$, matching $R\beta_* \mathbb{Q}_{\widehat{Q}_3}[3] \cong IC_{Q_3} \oplus \mathbb{Q}_p[1] \oplus \mathbb{Q}_p[-1]$ symmetrically around degree $d=3$ by Relative Hard Lefschetz.
   - **BBDG semi-small resolution** $\pi: \mathbb{F}_2 \to Q_2$ of the $A_1$ surface cone $Q_2 = \{xy = z^2\} \subset \mathbb{P}^3$ ($2 \cdot 1 = 2$): $P(\mathbb{F}_2; t) = 1 + 2t^2 + t^4 = P_{IH}(Q_2; t) + t^2$, matching $R\pi_* \mathbb{Q}_{\mathbb{F}_2}[2] \cong IC_{Q_2} \oplus \mathbb{Q}_p[0]$.

2. **Exact Stanley Toric $g$-Polynomial Face-Lattice Recursion `[C]`:**
   - Implemented exact mutually recursive $h(F, q) = \sum_{G < F} g(G, q)(q-1)^{\dim F - \dim G - 1}$ and $g(F, q) = \tau_{\le \lfloor \dim F / 2 \rfloor}((1-q)h(F, q))$ on the intersection-closed face lattice of four polytopes:
     - **Square pyramid** (self-dual, toric conifold $Q_3$): $h(q) = 1 + 2q + 2q^2 + q^3$, reproducing $P_{IH}(Q_3; t)$ identically.
     - **Octahedron** (smooth $\mathbb{P}^1 \times \mathbb{P}^1 \times \mathbb{P}^1$): $h(q) = 1 + 3q + 3q^2 + q^3$.
     - **3-Cube** (polar of octahedron, 8 rays, 6 conifold nodes): $h(q) = 1 + 5q + 5q^2 + q^3$ ($h_1 = 8 - 3 = 5$).
     - **4D Cube-Pyramid** (non-simplicial 4-polytope, `56` faces): $h(q) = 1 + 5q + 5q^2 + 5q^3 + q^4$, verifying exact palindromicity $h_k = h_{d-k}$ and $g_i \ge 0$ across all four lattices.

3. **Exact Kazhdan–Lusztig Polynomials $P_{y,w}(q)$ on $S_4$ ($\mathrm{Fl}_4$, All `24` Schubert Varieties $X_w$) `[C]`:**
   - Exact Bruhat order and Hecke/Kazhdan–Lusztig recursion computed for all $24 \times 24$ pairs $(y, w) \in S_4 \times S_4$.
   - Ordinary cohomology $P_H(X_w; q) = \sum_{y \le w} q^{\ell(y)}$ **fails Poincaré duality** on exactly the `2` singular Schubert varieties $X_{3412}$ and $X_{4231}$ (matching Lakshmibai–Sandhya pattern avoidance), with $P_{e, 3412}(q) = 1 + q$ and $P_{e, 4231}(q) = 1 + q$.
   - Intersection cohomology $P_{IH}(X_w; q) = \sum_{y \le w} q^{\ell(y)} P_{y,w}(q)$ **restores exact Poincaré duality** $q^{\ell(w)} P_{IH}(X_w; q^{-1}) = P_{IH}(X_w; q)$ on all **`24 / 24`** Schubert varieties (`0` errors).

4. **Exact BBDG Decomposition on the Springer Resolution $\widetilde{\mathcal{N}} \to \mathcal{N}$ of $\mathfrak{gl}_n$ ($n = 2, 3, 4$) `[C]`:**
   - Enumerated all partitions $\lambda, \mu \vdash n$ (`10` nilpotent orbits total), computed exact hook-length multiplicities $f^\lambda$ and exact Kostka–Foulkes polynomials $K_{\lambda, \mu}(q)$ via full SSYT enumeration and Lascoux–Schützenberger charge.
   - Verified exact **semi-smallness** $\mathrm{codim}_{\mathcal{N}}(\mathcal{O}_\mu) = 2 n(\mu)$ and exact **BBDG Springer fiber identity** $\sum_{\lambda \unrhd \mu} f^\lambda \widetilde{K}_{\lambda, \mu}(q) = P(\mathcal{B}_\mu; q)$ (with $\chi(\mathcal{B}_\mu) = n! / \prod \mu_i!$) across all `10 / 10` orbits of $\mathfrak{gl}_2, \mathfrak{gl}_3, \mathfrak{gl}_4$ (`0` errors).

5. **Exact Nearby/Vanishing Cycles ($\psi_f, \phi_f$), Sebastiani–Thom Monodromy, ADE Picard–Lefschetz Coxeter Monodromy & Non-Semisimple Beilinson Quivers `[C]`:**
   - **Sebastiani–Thom** $T_\phi(x^a + y^b) = T_{x^a} \otimes T_{y^b}$ across `8` Brieskorn–Pham singularities ($(2,2)$ through $(4,4)$): verified $\mu = (a-1)(b-1)$, exact quasi-unipotence $T_\phi^{\mathrm{lcm}(a,b)} = I$, and exact trace $\mathrm{tr}(T_\phi^k) = \mathrm{tr}(T_{x^a}^k)\mathrm{tr}(T_{y^b}^k)$ for all $1 \le k \le \mathrm{lcm}(a,b)$.
   - **ADE Picard–Lefschetz Coxeter monodromy** $M = s_1 \cdots s_n$ built explicitly from exact Cartan matrices across all `16` Dynkin types ($A_1\dots A_8, D_4\dots D_8, E_6, E_7, E_8$): verified minimal Coxeter order $M^h = I$ ($h = n+1, 2n-2, 12, 18, 30$) AND exact Seifert variation identity $V M = -V^T$ (`0` errors).
   - **Kodaira $I_m$ Beilinson quivers** ($m = 1 \dots 6$): verified $T_\psi = I + \mathrm{var}\circ\mathrm{can} = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ satisfies $(T_\psi - I)^2 = 0$, $T_\psi \neq I$, and $T_\phi = 1 + \mathrm{can}\circ\mathrm{var} = 1$.

6. **Exact Kashiwara–Dubson Microlocal Index Formula $\chi(X, \mathcal{F}) = \langle CC(\mathcal{F}), [T^*_X X] \rangle$ `[C]`:**
   - Verified across `30` stratified 1D smooth projective curves $\Sigma_g$ ($g = 0 \dots 5$, varying singular sets, local-system ranks, monodromy invariants, and skyscraper multiplicities) and `8` 2D normal-crossing line arrangements in $\mathbb{P}^2$ ($k = 1 \dots 8$ lines, $\binom{k}{2}$ nodes: $\chi(\mathbb{P}^2, j_! \mathbb{Q}_U[2]) = 3 - 2k + \binom{k}{2} = \langle CC, [T^*_{\mathbb{P}^2}\mathbb{P}^2] \rangle$) (`0` errors).

---

### 1.2 Theorem `[P1a]`: Exact $2$-Adic Ruler-Word Perverse/Monodromy Rigidity `[P][C]`

**Theorem `[P1a]`:** *For any odd integers $q \ge 3$ and $d \in \mathbb{Z}$, let $T^{\mathrm{comp}}_{q,d}(x) = x/2$ (even $x$) and $(qx+d)/2$ (odd $x$) be the compressed Collatz map on $\mathbb{Z}_2$, and let $\Psi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \bmod 2^k$ to its $k$-step parity vector $(x_0 \bmod 2, \dots, x_{k-1} \bmod 2)$. Then:*
1. *$\Psi_{q,d}^{(k)}$ is a bijection for every $k \ge 1$ and every odd $(q, d)$.*
2. *Consequently, for any two odd pairs $(q_1, d_1)$ and $(q_2, d_2)$, the map $\Phi_{12}^{(k)} = (\Psi_{q_2,d_2}^{(k)})^{-1} \circ \Psi_{q_1,d_1}^{(k)}$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$ conjugating the $k$-step cylinder/ruler-word filtration of $T_{q_1,d_1}^{\mathrm{comp}}$ identically onto $T_{q_2,d_2}^{\mathrm{comp}}$.*
3. *Every perverse-sheaf quiver, Picard–Lefschetz monodromy trace, vanishing-cycle rank, or characteristic-cycle functional constructed purely from the $k$-step $2$-adic parity/valuation word distribution is **strictly identical** across all odd $(q, d)$.*

**Proof `[P]`:** We prove (1) by induction on $k \ge 1$. For $k = 1$, $\Psi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity on $\mathbb{Z}/2\mathbb{Z}$. Assume $\Psi_{q,d}^{(k)}$ is bijective on $\mathbb{Z}/2^k\mathbb{Z}$. Take $x, x' \in \mathbb{Z}/2^{k+1}\mathbb{Z}$ with $x' \equiv x + 2^k \pmod{2^{k+1}}$. Since $k \ge 1$, $x$ and $x'$ have the same parity $b_0 = x \bmod 2$.
- If $b_0 = 0$: $T^{\mathrm{comp}}_{q,d}(x') = (x + 2^k)/2 = T^{\mathrm{comp}}_{q,d}(x) + 2^{k-1} \pmod{2^k}$.
- If $b_0 = 1$: $T^{\mathrm{comp}}_{q,d}(x') = (q(x + 2^k) + d)/2 = T^{\mathrm{comp}}_{q,d}(x) + q \cdot 2^{k-1} \equiv T^{\mathrm{comp}}_{q,d}(x) + 2^{k-1} \pmod{2^k}$ because $q$ is odd!
In both cases, $T^{\mathrm{comp}}_{q,d}(x)$ and $T^{\mathrm{comp}}_{q,d}(x')$ are distinct modulo $2^k$ (differing by $2^{k-1}$). By the induction hypothesis on $k$, their remaining $k$-step parity vectors $(b_1, \dots, b_k)$ are distinct. Hence $\Psi_{q,d}^{(k+1)}$ is injective on the finite set $\mathbb{Z}/2^{k+1}\mathbb{Z}$ of cardinality $2^{k+1}$, and therefore bijective. Claims (2) and (3) follow immediately because any multiset or pushforward invariant over $\mathbb{Z}/2^k\mathbb{Z}$ factored through $\Psi_{q,d}^{(k)}$ pushes forward to the uniform measure on $\{0,1\}^k$, independent of $(q, d)$. $\blacksquare$

**Computational Audit `[C]`:** Verified in `inst1_perverse_ih.c` for all $k \in \{3, 4, 5, 6, 7\}$ across all `5` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`): `2^k` distinct parity images (`0` collisions) and **bit-identical** vanishing-cycle rank, characteristic-cycle transition multiplicity, and Picard–Lefschetz monodromy trace sum across all `5` maps (`0` errors).

---

### 1.3 Theorem `[P1b]`: Prime-Affine Schreier Perverse/Characteristic-Cycle Rigidity `[P][C]`

**Theorem `[P1b]`:** *For any odd prime $p$ and integers $q, d$, let $G_p(q, d)$ be the $2$-out-regular directed Schreier graph on $\mathbb{F}_p$ with edges $x \to f_0(x) = 2^{-1} x \pmod p$ and $x \to f_1^{(q,d)}(x) = 2^{-1}(qx + d) \pmod p$.*
1. *($d$-Invariance for $p \nmid d$): Whenever $p \nmid d$, the multiplication map $\tau_d: \mathbb{F}_p \to \mathbb{F}_p$, $\tau_d(x) = dx \pmod p$, is an exact labeled digraph isomorphism $G_p(q, 1) \xrightarrow{\sim} G_p(q, d)$. Therefore every isomorphism-invariant perverse-sheaf, Beilinson-quiver Laplacian, monodromy trace, or characteristic-cycle invariant satisfies $\mathcal{I}(G_p(q, d)) = \mathcal{I}(G_p(q, 1))$ identically.*
2. *(Abelian collapse for $p \mid d$): When $d \equiv 0 \pmod p$, the generators $f_0(x) = 2^{-1} x$ and $f_1^{(q,0)}(x) = 2^{-1} q x$ commute ($f_0 f_1 = f_1 f_0$) and fix $0 \in \mathbb{F}_p$, decomposing $\mathbb{F}_p$ into at least $2$ strongly connected components ($\{0\}$ and the cosets of $\langle 2^{-1}, 2^{-1} q \rangle \le \mathbb{F}_p^\times$), strictly breaking transitivity.*

**Proof `[P]`:** For (1), since $p \nmid d$, $\tau_d$ is a bijection on $\mathbb{F}_p$, and for every $x \in \mathbb{F}_p$:
$$\tau_d(f_0(x)) = d \cdot 2^{-1} x = 2^{-1}(dx) = f_0(\tau_d(x)), \qquad \tau_d(f_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = f_1^{(q,d)}(\tau_d(x)).$$
For (2), when $p \mid d$, both $f_0$ and $f_1^{(q,0)}$ are scalar multiplications on $\mathbb{F}_p$, hence commute and preserve $\{0\}$ and $\mathbb{F}_p^\times$ separately, yielding $\ge 2$ strongly connected components (whereas for $p \nmid d$ and $q \not\equiv 1 \pmod p$, the affine subgroup contains non-trivial translations $f_1 f_0^{-1} f_1^{-1} f_0 \neq \mathrm{id}$ and acts transitively on $\mathbb{F}_p$, yielding `1` strongly connected component). $\blacksquare$

**Computational Audit `[C]`:** Verified across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$:
- Explicit $\tau_d$ equivariance verified at every vertex for `d = -1` and `d = +5` (`0` errors).
- Exact equality `3x+1 == 3x-1 == 3x+5` on all `10 / 10` primes across all Schreier monodromy traces $\mathrm{tr}(A^2)\dots \mathrm{tr}(A^8)$, Beilinson quiver traces $\mathrm{tr}(K^2), \mathrm{tr}(K^3)$ ($K = (A-2I)^T(A-2I)$), fixed-point counts, and SCC counts (`1` SCC).
- Abelian `3x+p` strictly separated on **`10 / 10`** primes ($\ge 2$ SCCs).
- `7x+1` strictly separated from `3x+1` on **`10 / 10`** primes; `5x+1` separated on **`9 / 10`** primes, with an exact algebraic cospectrality at $p = 11$ where $3 \cdot 5 = 15 \equiv 4 \pmod{11}$ gives $(f_1^{(3,1)})^{-1} = \tau_4^{-1} \circ f_1^{(5,1)} \circ \tau_4$ (`[H]` exact cospectral pair for both $A$ and $K$).

---

## 2. Instrument 2 (`inst2_bulk_perverse.c`): 512-Bit Bulk Perverse-Sheaf Quiver $(\psi, \phi)$, BBDG Defect & Characteristic-Cycle Dynamics (`[P2]`)

### 2.1 Theorem `[P2]`: 512-Bit Bulk $d$-Blindness, Sturmian BBDG Balance Law & $\mathbb{F}_2[t]$ Phase Lock `[P][C]`

**Theorem `[P2]`:** *Consider an odd trajectory $x_0, \dots, x_W$ of $T_{q,d}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 11$, window length $W = 64$) initialized from the Benford-stationary 512-bit distribution ($x_0 \in [2^{511}, 2^{512})$, $u_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Uniform}[0, 1)$, lower $459$ bits uniform odd).*
1. *(Channel A valuation law & $d$-blindness): Provided $x_t \ge 2^{300}$ along the window, the $2$-adic valuation sequence $(v_0, \dots, v_{W-1})$ is $\mathrm{Geom}(1/2)^{\otimes W}$ up to total variation error $O(2^{-100})$, independently of $(q, d)$, by `[P1a]`.*
2. *(Channel B Sturmian MSB-carry BBDG law): Let $c_t = \mathrm{bitlen}(q x_t + d) - \mathrm{bitlen}(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$ and $\alpha_q = \log_2 q - \lfloor \log_2 q \rfloor \in (0, 1)$. Because $\log_2(T_{q,d}(x_t)) = \log_2(x_t) + \log_2 q - v_t + \varepsilon_t$ with $|\varepsilon_t| \le \frac{|d|}{q x_t \ln 2} < 2^{-390}$, the fractional phase $u_t = \log_2(x_t) \bmod 1$ evolves by rigid irrational rotation $u_{t+1} = (u_t + \alpha_q) \bmod 1 + O(2^{-390})$ independently of both $v_t$ and $d$. Hence $c_t = \mathbf{1}[u_t + \alpha_q \ge 1]$ is a **Sturmian word of slope $\alpha_q$** (except on a phase-boundary set of measure $\le W \cdot 2^{-388}$). For all six `3x+d` maps ($\alpha_3 = \log_2 3 - 1 \approx 0.5849625 > 1/2$):*
   - *the factor `00` is **strictly forbidden** ($c_t = 0 \implies u_t < 1 - \alpha_3 < \alpha_3 \implies u_{t+1} = u_t + \alpha_3 \ge 1 - \alpha_3 \implies c_{t+1} = 1$),*
   - *the cumulative BBDG discrepancy obeys the exact Sturmian balance bound $D_{\mathrm{BBDG}} = \max_{0 \le t \le W} \left|\sum_{j=0}^{t-1}(c_j - \bar{c})\right| \le 1$, and*
   - *all six `3x+d` maps share the exact same $SL(2, \mathbb{Z})$ characteristic-cycle Lyapunov exponent $\lambda(\alpha_3)$, completely blind to $d$.*
3. *(Exact $\mathbb{F}_2[t]$ carry-free phase lock): For the polynomial Syracuse map $y = (t+1)x \oplus 1 \in \mathbb{F}_2[t]$ with $\deg(x) \ge 1$ and $x(0) = 1$, we have $\deg(y) = \deg(x) + 1$ identically, locking $c_t \equiv 0$, $D_{\mathrm{BBDG}} \equiv 0$, and collapsing the characteristic-cycle cocycle $B_0^W = \begin{pmatrix} 1 & W \\ 0 & 1 \end{pmatrix}$ to exact unipotent/parabolic growth $\frac{1}{W}\log\sqrt{W^2 + 2}$, while $v_t = \min\{j \ge 1 : a_j \oplus a_{j-1} = 1\} \sim \mathrm{Geom}(1/2)$ identically.*

**Proof `[P]`:** Direct consequence of the logarithmic identity $\lfloor \log_2(qx_t + d) \rfloor - \lfloor \log_2 x_t \rfloor = \lfloor \log_2 q \rfloor + \lfloor u_t + \alpha_q + \varepsilon_t \rfloor$. For $\alpha_3 > 1/2$, $1 - \alpha_3 < 1/2 < \alpha_3$, so $u_t \in [0, 1 - \alpha_3)$ forces $u_{t+1} = u_t + \alpha_q \in [\alpha_3, 1) \subset [1 - \alpha_3, 1)$, proving $c_{t+1} = 1$ whenever $c_t = 0$. By Sturmian balance, for any $0 \le t \le W$, $\sum_{j=0}^{t-1} c_j = \lfloor u_0 + t\alpha_q \rfloor$ differs from $t\bar{c} = \frac{t}{W} \lfloor u_0 + W\alpha_q \rfloor$ by strictly less than $1$. In $\mathbb{F}_2[t]$, adding $x$ to $tx$ cannot cancel or propagate above the leading term $t^{\deg x + 1}$, giving $c_t \equiv 0$, while $a_j \oplus a_{j-1}$ for i.i.d. $\mathrm{Bern}(1/2)$ coefficients $a_j$ ($j \ge 1$, $a_0 = 1$) are i.i.d. $\mathrm{Bern}(1/2)$, giving $v_t \sim \mathrm{Geom}(1/2)$. $\blacksquare$

### 2.2 512-Bit Bulk Experimental Results (`12` Ensembles $\times$ `2,000` Windows, `0` Overflows) `[C]`

Each window ($W = 64$, `1024`-bit exact unsigned arithmetic, **`0` overflows** across `1,536,000` steps) is encoded as exact Beilinson quiver data $(V_\psi \rightleftarrows V_\phi)$ with verified $\det(T_\psi) = 1$, $T_\phi = 1$ (`0` audit errors):
- **Channel A (valuation-driven):** `A1_PL` (Picard–Lefschetz $SL(2,\mathbb{R})$ monodromy Lyapunov exponent), `A2_Van` (mean Milnor vanishing rank $\frac{1}{W}\sum(v_t-1)$), `A3_Kash` (Kashiwara smooth/singular stratum-switch density).
- **Channel B (MSB-carry-driven):** `B1_BBDG` (semi-small BBDG defect density $\bar{c}$), `B2_IHEx` (Sturmian $IH^\bullet$ balance discrepancy $D_{\mathrm{BBDG}}$), `B3_CC` ($SL(2,\mathbb{Z})$ characteristic-cycle Christoffel cocycle Lyapunov exponent).
- Control `SyncVM3(0.25)` uses sticky valuation Markov memory ($p_{\text{repeat}} = 0.25$, exact stationary $\mathrm{Geom}(1/2)$ marginal) with valuation-synchronized carry $c_t = \mathbf{1}[v_t \ge 3]$ (exact rate $0.25$).

| Ensemble | `A1_PL` | `A2_Van` | `A3_Kash` | `B1_BBDG` | `B2_IHEx` | `B3_CC` | `00` pairs | `maxDisc` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.45658` | `0.99578` | `0.49844` | `0.58499` | `0.78720` | `0.46249` | **`0`** | `0.8906` |
| `3x-1` | `0.45785` | `1.00198` | `0.50133` | `0.58488` | `0.78395` | `0.46246` | **`0`** | `0.8906` |
| `3x+5` | `0.45673` | `0.99299` | `0.50068` | `0.58507` | `0.78265` | `0.46246` | **`0`** | `0.8906` |
| `3x-5` | `0.45800` | `0.99934` | `0.50342` | `0.58483` | `0.78398` | `0.46248` | **`0`** | `0.8906` |
| `3x+7` | `0.45745` | `0.99668` | `0.50268` | `0.58499` | `0.78601` | `0.46246` | **`0`** | `0.8906` |
| `3x+11` | `0.45814` | `0.99955` | `0.50306` | `0.58502` | `0.78270` | `0.46244` | **`0`** | `0.8906` |
| `5x+1` | `0.45738` | `0.99580` | `0.50242` | `0.32204` | `0.75639` | `0.43406` | `44,861` | `0.9375` |
| `7x+1` | `0.45740` | `1.00050` | `0.50022` | `0.80732` | `0.77020` | `0.35047` | `0` | `0.9375` |
| `F2[t]` | `0.45712` | `1.00416` | `0.50017` | `0.00000` | `0.00000` | `0.06499` | `126,000` | `0.0000` |
| `SyncVM3(0.25)` | `0.40932` | `0.99557` | `0.37426` | `0.24895` | `3.40644` | `0.30387` | `76,897` | `8.9688` |
| `Geom(1/2)` | `0.45709` | `0.99876` | `0.50045` | `0.00000` | `0.00000` | `0.06499` | `126,000` | `0.0000` |
| `IID-Carry(a3)` | `0.45638` | `1.00030` | `0.50023` | `0.58649` | `3.19922` | `0.39142` | `21,597` | `9.0000` |

**Welch $Z$-Scores Relative to `3x+1` (`N = 2,000` windows/ensemble) `[C]`:**

| Ensemble | `Z(A1)` | `Z(A2)` | `Z(A3)` | `Z(B1)` | `Z(B2)` | `Z(B3)` |
|---|---:|---:|---:|---:|---:|---:|
| `3x-1` | `+1.56` | `+1.08` | `+1.46` | `-0.48` | `-1.30` | `-1.09` |
| `3x+5` | `+0.18` | `-0.50` | `+1.13` | `+0.32` | `-1.80` | `-1.26` |
| `3x-5` | `+1.74` | `+0.63` | `+2.47` | `-0.67` | `-1.27` | `-0.44` |
| `3x+7` | `+1.07` | `+0.16` | `+2.12` | `+0.00` | `-0.47` | `-1.11` |
| `3x+11` | `+1.92` | `+0.66` | `+2.34` | `+0.13` | `-1.76` | `-2.16` |
| `5x+1` | `+0.97` | `+0.00` | `+1.97` | `-1081.66` | `-12.55` | `-1024.09` |
| `7x+1` | `+1.01` | `+0.83` | `+0.90` | `+930.23` | `-6.33` | `-3037.68` |
| `F2[t]` | `+0.67` | `+1.48` | `+0.88` | `-3373.48` | `-440.04` | `-23823.59` |
| `SyncVM3(0.25)` | **`-51.41`** | `-0.03` | **`-63.12`** | `-203.99` | `+98.51` | `-178.91` |
| `Geom(1/2)` | `+0.63` | `+0.53` | `+1.02` | `-3373.48` | `-440.04` | `-23823.59` |
| `IID-Carry(a3)` | `-0.25` | `+0.80` | `+0.90` | `+1.08` | **`+104.07`** | **`-158.56`** |

**Bulk Diagnosis `[R][C]`:** Complete **bulk $d$-blindness** is certified across all six `3x+d` maps (`max |Z| = 2.47` across all `30` comparisons; `0 / 756,000` `00`-collisions; `maxDisc = 0.8906 <= 1.0`), while Channel B cleanly separates `3x+d` from all six non-`3x+d` controls—including rate-matched `IID-Carry(a3)` at **`+104.07σ`** (`B2`) and **`-158.56σ`** (`B3`)—and Channel A cleanly detects synthetic memory in `SyncVM3(0.25)` at **`-63.12σ`** while remaining completely flat across `3x+d`, `5x+1`, `7x+1`, `F2[t]`, and `Geom(1/2)`.

---

## 3. Instrument 3 (`inst3_cycle_perverse.c`): Complete `413`-Cycle Primitive Atlas (`[P3]`)

### 3.1 Canonical Census & Structural Lemmas `[P][C]`

**Lemma `[P3]`:** *On the canonical primitive cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} > |d|$):*
1. *(`3x-d StratA` emptiness): Every positive cycle of $T_{q, -|d|}$ satisfies $x_{\min} \ge |d|/(q-2)$. For $q = 3$, this forces $x_{\min} \ge |d|$ (and $x_{\min} > |d|$ for primitive $L \ge 5$), so **`3x-d StratA` is strictly empty (`0` cycles)**.*
2. *(Exactness of $\mathcal{G}(L, S)$): Under i.i.d. $\mathrm{Geom}(1/2)^{\otimes L}$, $\mathbb{P}(w_0, \dots, w_{L-1}) = 2^{-\sum w_i} = 2^{-S}$ is constant on all compositions of $S$ into $L$ positive integers, so uniform stars-and-bars sampling is the **exact** conditional distribution $\mathrm{Geom}(1/2)^{\otimes L} \mid (\sum w_i = S)$.*

**Proof `[P]`:** Since $x_{\min}$ is minimal in the cycle and $v_0 \ge 1$, $x_{\min} \le T_{q,-|d|}(x_{\min}) = (q x_{\min} - |d|)/2^{v_0} \le (q x_{\min} - |d|)/2$, giving $(q - 2)x_{\min} \ge |d|$. When $q = 3$, $x_{\min} \ge |d|$; equality $x_{\min} = |d|$ gives $\gcd(x_{\min}, |d|) = |d|$, violating primitivity for $|d| > 1$ and giving $L = 1$ for $|d| = 1$. Claim (2) is immediate since $\prod_{i=0}^{L-1} 2^{-w_i} = 2^{-S}$ depends only on $S$. $\blacksquare$

**Census Verification `[C]`:** Exact `413` primitive cycles, `max_L = 167`, `max_S = 393`, `11` non-empty disjoint strata (`3x-d StratA = 0`), `120` cycles in pooled `3x±d ALL StratB` (`41` from `3x+d StratB` + `79` from `3x-d StratB`), `6,017` non-trivial cyclic shifts ($\sum(L_c - 1)$), `0` step-by-step closure errors.

### 3.2 Eight Strictly Cyclic-Rotation-Invariant Perverse / $IH^\bullet$ / BBDG / Microlocal Observables & Self-Audits `[C]`

For each cycle word $\mathbf{v} = (v_0, \dots, v_{L-1})$ with mean $\bar{v} = S/L$ and BBDG support indicator $s_i = \mathbf{1}[v_i > \bar{v}]$:
1. **`O1_PLTr`**: Cyclic Picard–Lefschetz $SL(2,\mathbb{R})$ monodromy trace $\frac{1}{L}\log\mathrm{tr}(\prod_{i=0}^{L-1} M(v_i))$, with upper/lower shears $M(v_i)$ split at $\bar{v}$ weighted by $\log_2(1+v_i)$.
2. **`O2_Beil`**: Exact cyclic Beilinson $(\psi, \phi)$ quiver monodromy log-determinant $\frac{1}{L}\log\det(I_L + \mathrm{can}^T\mathrm{can})$ (where $K_{ii} = 2/v_i$, $K_{i,i+1} = -1/\sqrt{v_i v_{i+1}}$), computed in exact $O(L)$ via Matrix Determinant Lemma + tridiagonal $LDL^T$.
3. **`O3_IHJm`**: Local $IH^\bullet$ stalk-codimension jump density $\frac{1}{L}\sum_{i=0}^{L-1} |v_{i+1} - v_i|$.
4. **`O4_CCMn`**: Characteristic-cycle nearest-neighbor Milnor coupling $\frac{1}{L}\sum_{i=0}^{L-1}(v_i - 1)(v_{i+1} - 1)$.
5. **`O5_BBDG`**: BBDG singular-support connected-component density $b_0(\mathrm{supp}\,\phi_f)/L = \frac{1}{2L}\sum_{i=0}^{L-1}|s_{i+1} - s_i|$.
6. **`O6_Lag2`**: Microlocal characteristic-cycle lag-2 curvature autocorrelation $\sum (v_i - \bar{v})(v_{i+2} - \bar{v}) / \sum (v_i - \bar{v})^2$.
7. **`O7_DelR`**: Deligne middle-perversity cyclic arc discrepancy $\frac{1}{\sqrt{L}}(\max_k S_k - \min_k S_k)$ where $S_k = \sum_{j<k}(v_j - \bar{v})$.
8. **`O8_FSat`**: Brylinski–Kashiwara Fourier–Sato fundamental spectral power $\left|\sum (v_j - \bar{v}) e^{2\pi i j/L}\right|^2 / \sum (v_j - \bar{v})^2$.

**Self-Audits (`0` errors) `[C]`:**
- **Cyclic-shift invariance:** **`0 / 6,017`** errors across all `413` cycles and all `8` observables (`max abs diff = 7.105e-15`).
- **Arrangement-sensitivity positive control (sorted multiset $\mathbf{v}^\uparrow$ vs $\mathcal{P}(\mathbf{v})$, `413` cycles, `N_MC = 500`):** **`8 / 8` PASS**:
  `O1_PLTr = -75.4`, `O2_Beil = -52.5`, `O3_IHJm = -68.0`, `O4_CCMn = +44.8`, `O5_BBDG = -54.0`, `O6_Lag2 = +19.2`, `O7_DelR = +51.2`, `O8_FSat = +66.5` (with at most `19` single-peak multisets having constant cyclic order under $\mathcal{P}(\mathbf{v})$ and `1` under $\mathcal{G}(L,S)$, cleanly excluded from the Stouffer denominator).

### 3.3 Full `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls) + Pooled `3x±d ALL StratB` `[C]`

Bonferroni $\alpha = 0.01$ thresholds: `4.026` (full `176`-cell family: $\Phi^{-1}(1 - 0.01/352) = 4.0256$) and `3.574` (benchmark $\alpha = 0.01$ sub-family threshold).

#### Table 3A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`n`) | `O1_PLTr` | `O2_Beil` | `O3_IHJm` | `O4_CCMn` | `O5_BBDG` | `O6_Lag2` | `O7_DelR` | `O8_FSat` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` (`92`) | `-1.18` | `-0.73` | `-0.45` | `+0.41` | `-0.65` | `+1.41` | `+1.94` | `+2.22` |
| `3x+d StratB` (`41`) | `+0.85` | `+0.68` | `+0.21` | `-0.66` | `+0.24` | `-0.24` | `-1.21` | `-1.18` |
| `3x-d StratB` (`79`) | `+0.89` | `+0.72` | `+0.82` | `-0.40` | `+1.28` | `+0.45` | `-0.30` | `+0.09` |
| `5x+d StratA` (`34`) | `+0.59` | `+0.05` | `+0.50` | `+0.16` | `+0.66` | `-0.55` | `+0.37` | `+0.34` |
| `5x+d StratB` (`74`) | `-0.32` | `-0.86` | `-0.85` | `+0.30` | `-0.34` | `+1.09` | `+1.32` | `+1.37` |
| `5x-d StratA` (`10`) | `+1.41` | `+0.57` | `+0.94` | `-0.30` | `+1.43` | `+0.61` | `-0.68` | `-0.08` |
| `5x-d StratB` (`21`) | `-1.89` | `-1.70` | `-1.20` | `+1.48` | `-1.35` | `+1.63` | `+2.77` | `+3.45` |
| `7x+d StratA` (`10`) | `+0.79` | `+0.22` | `+1.04` | `-0.70` | `+0.90` | `+1.04` | `+0.46` | `-0.42` |
| `7x+d StratB` (`6`) | `-2.05` | `-1.70` | `-1.72` | `+1.86` | `-1.73` | `+1.25` | `+2.09` | `+2.16` |
| `7x-d StratA` (`4`) | `-1.46` | `-1.52` | `-1.67` | `+1.74` | `-1.74` | `-1.27` | `+1.03` | `+0.39` |
| `7x-d StratB` (`42`) | `-0.31` | `-0.88` | `-1.26` | `+0.76` | `-0.17` | `+0.17` | `+0.50` | `+1.13` |
| **`3x±d ALL StratB` (`120`)** | **`+1.22`** | **`+0.98`** | **`+0.78`** | **`-0.71`** | **`+1.18`** | **`+0.22`** | **`-0.95`** | **`-0.61`** |

#### Table 3B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`n`) | `O1_PLTr` | `O2_Beil` | `O3_IHJm` | `O4_CCMn` | `O5_BBDG` | `O6_Lag2` | `O7_DelR` | `O8_FSat` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` (`92`) | `-1.11` | `+0.62` | `+0.22` | `+0.38` | `-0.70` | `+1.08` | `+2.06` | `+2.15` |
| `3x+d StratB` (`41`) | `+0.46` | `+1.09` | `+0.72` | `-1.08` | `+0.08` | `-0.34` | `+0.29` | `-1.04` |
| `3x-d StratB` (`79`) | `+0.68` | `-0.25` | `+0.18` | `-0.05` | `+1.17` | `+0.31` | `-0.19` | `+0.23` |
| `5x+d StratA` (`34`) | `-0.01` | `+1.81` | `+1.75` | `-0.57` | `+0.09` | `-0.31` | `+1.80` | `+0.50` |
| `5x+d StratB` (`74`) | `+0.49` | `-1.02` | `-1.21` | `+0.18` | `+0.37` | `+1.20` | `-0.16` | `+1.67` |
| `5x-d StratA` (`10`) | `+0.24` | `+1.37` | `+1.55` | `-1.16` | `+1.00` | `+0.85` | `+0.46` | `-0.28` |
| `5x-d StratB` (`21`) | `-1.88` | `-0.45` | `-1.07` | `+1.13` | `-1.27` | `+1.61` | `+1.63` | `+3.09` |
| `7x+d StratA` (`10`) | `+1.29` | `+0.42` | `+0.61` | `-0.83` | `+1.49` | `+0.84` | `+0.12` | `-0.51` |
| `7x+d StratB` (`6`) | `-1.26` | `-0.58` | `-0.99` | `+1.35` | `-1.37` | `+0.79` | `+0.54` | `+2.01` |
| `7x-d StratA` (`4`) | `-1.13` | `+0.16` | `-0.86` | `+1.48` | `-1.55` | `-1.29` | `+0.59` | `+0.26` |
| `7x-d StratB` (`42`) | `+0.99` | `-2.08` | `-2.09` | `+1.64` | `-0.14` | `+0.11` | `-0.99` | `+1.08` |
| **`3x±d ALL StratB` (`120`)** | **`+0.82`** | **`+0.44`** | **`+0.57`** | **`-0.68`** | **`+0.99`** | **`+0.05`** | **`+0.01`** | **`-0.43`** |

**Atlas Summary `[R][C]`:**
- **`0 / 176` cells** reach $|Z| \ge 3.574$ and **`0 / 176` cells** reach $|Z| \ge 4.026$ (`max |Z| = 3.45` under $\mathcal{P}(\mathbf{v})$ and `3.09` under $\mathcal{G}(L, S)$, both in the small `n = 21` `5x-d StratB` stratum on `O8_FSat`—consistent with expected extreme-value noise across `176` tests).
- In the target pooled `3x±d ALL StratB` regime (`120` cycles), every single observable sits comfortably inside `[-1.0, +1.22]` (`max |Z| = 1.22` under $\mathcal{P}(\mathbf{v})$, `0.99` under $\mathcal{G}(L, S)$).

---

## 4. Conclusion & Elimination Verdict (`C485`, Filter Test `522`)

**Final Verdict: `[R]` ELIMINATED.**
1. **Exact algebraic obstructions to discrimination (`[P1a]`, `[P1b]`, `[P2]`):** Perverse-sheaf, $IH^\bullet$, BBDG, Picard–Lefschetz monodromy, and Kashiwara–Dubson microlocal invariants built from $2$-adic parity words (`[P1a]`), prime-affine Schreier graphs for $p \nmid d$ (`[P1b]`), or high-altitude 512-bit trajectory windows (`[P2]`) are **provably invariant under $d$** across the `3x+d` family. Any genuine $3x+1$ cycle obstruction cannot arise purely from local $2$-adic, mod-$p$ ($p \nmid d$), or high-altitude Sturmian carry-cocycle perverse-sheaf invariants.
2. **Exact cycle-atlas null (`[C]`, `[R]`):** Across `413` primitive cycles, `8` strictly cyclic-invariant (`0 / 6,017` shift errors), strongly arrangement-sensitive (`8 / 8` positive controls at `19σ–75σ`) perverse-sheaf / $IH^\bullet$ / BBDG / microlocal observables yield **`0 / 176` Bonferroni hits** and **`max |Z| <= 1.22`** in pooled `3x±d ALL StratB` (`120` cycles).
3. **Replay reproducibility:** Running `replay.sh` compiles and executes all three standalone strict-C11 instruments (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`) in **`3.486s`** with **`0` errors**.

---

## Part II: Continent `C486` (Test `523`) — Algebraic $\mathcal{D}$-Modules, Weyl Algebras, Bernstein–Sato Polynomials & Saito Mixed Hodge Modules

# Wave 205A-B (`C486`, Elimination Filter Test `523`): Algebraic $\mathcal{D}$-Modules, Weyl Algebras $A_n$, Bernstein–Sato Polynomials ($b$-Functions), Holonomic Rank, Kashiwara–Malgrange $V$-Filtration, Riemann–Hilbert Regularity & Saito Mixed Hodge Modules Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction mechanism (`0 / 176` Bonferroni exceedances across the complete `413`-cycle primitive atlas; complete high-altitude bulk $d$-blindness across all six $3x+d$ maps with $\max |t| = 2.25$; exact $2$-adic 5-map conjugacy and prime-affine 3-map $d$-invariance).

**Epistemic Tag Legend:**
- **`[P]`** Proved theorem with complete, self-contained proof in this report.
- **`[C]`** Exact or machine-precision verified computation from the three standalone strict-C11 instruments (`inst1_dmodules_bs.c`, `inst2_bulk_dmodules.c`, `inst3_cycle_dmodules.c`), replayed end-to-end via `replay.sh` (`3.787s` total wall time, `0` compilation warnings/errors under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, `timeout 12s` per binary, `0` audit errors, `0` overflows).
- **`[R]`** Refuted/eliminated candidate mechanism for separating $3x+1$ from $3x+d$ ($d \neq 1$) or constraining primitive Collatz cycles beyond $(L, S)$.
- **`[H]`** Open structural observation.

---

## 1. Executive Summary & Architectural Verdict

Wave 205A-B (`C486`, Test `523`) evaluates whether the central algebraic-analytic invariants of **algebraic $\mathcal{D}$-modules** — **Weyl algebras** $A_n = \mathbb{Q}\langle x_1, \dots, x_n, \partial_1, \dots, \partial_n \rangle / ([\partial_i, x_j] = \delta_{ij})$, **Bernstein–Sato polynomials** $b_f(s)$ and **log-canonical thresholds** $\alpha_f$, **Kashiwara's Rationality** and **Malgrange's Eigenvalue** theorems, **Kashiwara–Malgrange $V$-filtration** jumps, **Malgrange–Komatsu Newton-polygon irregularity**, **GKZ hypergeometric holonomic rank**, **Riemann–Hilbert monodromy**, and **Saito Mixed Hodge Module weight-filtration Hard Lefschetz isomorphisms** — detect any $d$-specific or $3x+1$-specific obstruction in the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

Across all three orthogonal scales, the evidence is decisive:

1. **Exact Weyl Algebra, Bernstein–Sato, GKZ, Irregularity & Saito MHM Engine + Algebraic Rigidity (`inst1_dmodules_bs.c` — `[P1a]`, `[P1b]`, `[C]`):**
   - Verified exact non-commutative Weyl algebra $A_3$ arithmetic (`27` canonical commutation relations $[\partial_i, x_j] = \delta_{ij}$, `36` Euler-operator grading identities $[E, x^\alpha\partial^\beta] = (|\alpha|-|\beta|)x^\alpha\partial^\beta$, associativity $(AB)C = A(BC)$, and $[\partial_x^3, x^3] = 9x^2\partial_x^2 + 18x\partial_x + 6$, `0` errors).
   - Constructed explicit exact differential operators $P(s) \in A_n[s]$ and verified the symbolic Bernstein–Sato identity $P(s) f^{s+1} - b_f(s) f^s \equiv 0$ with **literally zero polynomial residual in $\mathbb{Q}[s, x_1, \dots, x_n]$** across all `7` classical singularities: smooth $f = x$, node $A_1$ ($x^2 + y^2$), quadratic cone ($x^2 + y^2 + z^2$, Cayley identity), cusp $A_2$ ($x^2 + y^3$, Yano/Malgrange), tacnode $A_3$ ($x^2 + y^4$), ramphoid cusp $A_4$ ($x^2 + y^5$), and triple point $D_4$ ($x^2 y + y^3$), alongside Kashiwara's strict negative-rationality check, Saito Hodge-spectrum duality $\alpha \leftrightarrow n - \alpha$, and Malgrange's exact integer Milnor-monodromy characteristic polynomial check (`0` errors).
   - Verified exact **Malgrange–Komatsu Newton polygon irregularity** and global de Rham Euler characteristics on Gauss $_2F_1$ ($\mathrm{irr} = 0$, slope $0$, $\chi = -2$), confluent $_1F_1$ ($\mathrm{irr}_\infty = 1$, Katz slope $1$, $\chi = -1$), Bessel ($\mathrm{irr}_\infty = 2$, Katz slope $1$ mult $2$, $\chi = -2$), and Airy (ramified Katz slope $3/2$ mult $2$, Malgrange–Komatsu irregularity $\mathrm{irr}_\infty = 2 \cdot \frac{3}{2} = 3$, $\chi = -1$). Directly computed the Gauss $_2F_1$ **GKZ holonomic rank** via exact 2-jet prolongation over $\mathbb{F}_{998244353}$ ($15 - 13 = 2 = \mathrm{Vol}_{\mathbb{Z}}(\square)$) and verified the Matusevich–Miller–Walther $(0,1,3,4)$ unique degree-$1$ semigroup hole $(1,2)$ responsible for the exceptional rank jump $4 \to 5$ (`0` errors).
   - Verified the **Deligne–Schmid–Saito Mixed Hodge Module monodromy weight filtration** $W_\bullet$ and Hard Lefschetz isomorphisms $N^k : \mathrm{Gr}^W_{w+k} \xrightarrow{\sim} \mathrm{Gr}^W_{w-k}$ (plus primitive Lefschetz decompositions) on `5` basis-conjugated nilpotent degenerations up to $\dim H = 12$ (`0` errors).
   - **`[P1a]` Exact 5-Map $2$-Adic Conjugacy:** Exact Weyl $A_1$ contraction sums, Milnor numbers, exact rational Bernstein–Sato LCT sums, and ODE Newton irregularities evaluated on $k$-step $2$-adic parity words are **100% identical** across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` for all $k \in \{3, 4, 5, 6, 7\}$ (`0` errors).
   - **`[P1b]` Prime-Affine Schreier $\mathcal{D}$-Module & Weyl-Commutator Rigidity:** Across all `10` primes $p \in [11, 43]$, multiplicative scaling enforces **exact 3-map $d$-invariance** `3x+1 == 3x-1 == 3x+5` (`10/10` exact similarity, two-prime Berkowitz characteristic polynomials of $A_p$, $H_p(1, 2)$, and discrete Weyl commutator $C_p = [P_{g_0}, P_{g_1}]$, and exact non-Abelian holonomic commutator rank $\mathrm{rank}(C_p) = p - 1$ collapsing to $0$ on Abelian `3x+p`), while $H_p(1, 2)$ separates `5x+1`, `7x+1`, and `3x+p` on `10/10` primes (`0` errors).
2. **High-Altitude 512-Bit Bulk Dynamics (`inst2_bulk_dmodules.c` — `[P2]`, `[C]`):**
   - Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows (`24,000` windows, `0` overflows, `0` audit errors):
   - **Complete Bulk $d$-Blindness Certified:** All five $3x+d$ siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable from `3x+1` across all `40` Welch $t$-tests on Channels A and B, with **`max |t| = 2.25`**.
   - **Exact Analytical Laws & Positive Controls Confirmed:** Channel A matches exact i.i.d. $\mathrm{Geom}(1/2)$ laws ($\mathbb{E}[\mathrm{A1\_BS\_LCT}] = 49/60$, $\mathbb{E}[\mathrm{A2\_WeylC}] = 27/16$, $\mathbb{E}[\mathrm{A3\_IrrM}] = 4/7$) while separating correlated `SyncVM3(0.25)` at $t = -62.41, -45.85, +42.46$. Channel B confirms the exact $\mathbb{F}_2[t]$ phase lock (`0 / 128,000` nonzero carries), exact Sturmian forbidden factors and balance (`0` occurrences of `00`, `0` of `111`, `0` balance violations across `768,000` steps of all `6` $3x+d$ maps), exact Sturmian laws ($\mathbb{E}[\mathrm{B1\_BS\_LCT}] = \frac{5}{3} - \frac{4}{3}a_3$, $\mathbb{E}[\mathrm{B2\_HodgeV}] = \frac{2a_3-1}{9}$, $\mathbb{E}[\mathrm{B3\_VJump}] = 8 - 8a_3$), and separates rate-matched `IID-Carry(a3)` ($t(\text{rate}) = +1.93$) at $t = -231.83, +268.11, -230.50, +55.36$.
3. **Complete 413-Cycle Primitive Atlas (`inst3_cycle_dmodules.c` — `[P3]`, `[C]`, `[R]`):**
   - Exact canonical census reproduced (`413` primitive cycles, $\max L = 167$, $\max S = 393$, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` cycles in pooled `3x±d ALL StratB`).
   - All self-audits passed with `0` errors: **`0 / 6,017`** cyclic-shift invariance errors (`48,136` invariance checks, max discrepancy $2.665 \times 10^{-15}$), and **`8 / 8`** arrangement sensitivity on the sorted-multiset positive control (`|Z_sorted| in [31.6, 78.5]`).
   - **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v}), \mathcal{G}(L, S)$):** **`0 / 176`** exceedances at threshold `3.574` and **`0 / 176`** exceedances at Bonferroni $\alpha = 0.01$ threshold `4.026` ($\max |Z| = 2.42$ under $\mathcal{P}(\mathbf{v})$, $\max |Z| = 1.88$ under $\mathcal{G}(L, S)$). Pooled `3x±d ALL StratB` (`120` cycles): $\max |Z| = 1.33$ under $\mathcal{P}(\mathbf{v})$, $\max |Z| = 0.96$ under $\mathcal{G}(L, S)$.
   - **Final Verdict (`[R]`):** Mechanism **`C486` is eliminated `[R]`**.

---

## 2. Instrument 1: Exact Weyl Algebra $A_n$, Bernstein–Sato, Irregularity, GKZ & Saito MHM Engine (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Exact Weyl Algebra $A_3$ & Symbolic Bernstein–Sato Functional Equations in $\mathbb{Q}[s, x, y, z]$ (`[C]`)

Using exact `__int128` GCD-reduced rational arithmetic over $\mathbb{Q}$, Instrument 1 implements canonical normal-form multiplication in the Weyl algebra $A_3 = \mathbb{Q}\langle x, y, z, \partial_x, \partial_y, \partial_z \rangle / ([\partial_i, x_j] = \delta_{ij})$ via the exact Leibniz rule
$$(x^\alpha \partial^\beta)(x^\gamma \partial^\delta) = \sum_{\mu \le \min(\beta, \gamma)} \binom{\beta}{\mu} \frac{\gamma!}{(\gamma - \mu)!} x^{\alpha + \gamma - \mu} \partial^{\beta + \delta - \mu},$$
passing `27` canonical commutation relation checks, `36` Euler grading checks $[E, x^\alpha \partial^\beta] = (|\alpha| - |\beta|)x^\alpha \partial^\beta$ ($E = \sum x_i \partial_i$), non-trivial associativity $(AB)C = A(BC)$, and $[\partial_x^3, x^3] = 9x^2 \partial_x^2 + 18 x \partial_x + 6$ (`0` errors).

For each classical hypersurface singularity $f \in \mathbb{Q}[x, y, z]$, Instrument 1 evaluates the action of an explicit differential operator $P(s) \in A_n[s]$ on $f^{s+1}$ via the formal chain rule $\partial_i(g f^{s+r}) = ((\partial_i g) f + (s+r) g \partial_i f) f^{s+r-1}$, reduces both sides to common denominator $f^{s+1-J}$, and verifies **exact symbolic equality** $P(s) f^{s+1} - b_f(s) f^s \equiv 0$ in $\mathbb{Q}[s, x, y, z]$ (`0` residual terms), together with Kashiwara's Rationality Theorem ($\rho \in \mathbb{Q}_{<0}$), Saito Hodge-spectrum duality ($\alpha \in \mathrm{Sp}(f) \iff n - \alpha \in \mathrm{Sp}(f)$, mean $= n/2$), and Malgrange's Eigenvalue Theorem ($\prod_{\alpha \in \mathrm{Sp}(f)} (t - e^{-2\pi i \alpha}) \in \mathbb{Z}[t]$ matching the exact cyclotomic Milnor monodromy characteristic polynomial):

| Singularity $f$ | Exact Bernstein–Sato Polynomial $b_f(s)$ | LCT $\alpha_f$ | Milnor $\mu$ | Saito Hodge Spectrum $\mathrm{Sp}(f)$ | Milnor Monodromy $\Delta_f(t)$ | Residual in $\mathbb{Q}[s,x,y,z]$ |
|---|---|---:|---:|---|---|---:|
| Smooth $x$ | $s + 1$ | $1$ | $0$ | $\varnothing$ | $1$ | **0 (EXACT)** |
| Node $A_1$: $x^2 + y^2$ | $(s + 1)^2$ | $1$ | $1$ | $\{1\}$ | $t - 1$ | **0 (EXACT)** |
| Cone: $x^2 + y^2 + z^2$ | $(s + 1)(s + \tfrac{3}{2})$ | $1$ | $1$ | $\{\tfrac{3}{2}\}$ | $t + 1$ | **0 (EXACT)** |
| Cusp $A_2$: $x^2 + y^3$ | $(s + 1)(s + \tfrac{5}{6})(s + \tfrac{7}{6})$ | $\tfrac{5}{6}$ | $2$ | $\{\tfrac{5}{6}, \tfrac{7}{6}\}$ | $t^2 - t + 1$ | **0 (EXACT)** |
| Tacnode $A_3$: $x^2 + y^4$ | $(s + 1)^2(s + \tfrac{3}{4})(s + \tfrac{5}{4})$ | $\tfrac{3}{4}$ | $3$ | $\{\tfrac{3}{4}, 1, \tfrac{5}{4}\}$ | $t^3 - t^2 + t - 1$ | **0 (EXACT)** |
| Cusp $A_4$: $x^2 + y^5$ | $(s + 1)(s + \tfrac{7}{10})(s + \tfrac{9}{10})(s + \tfrac{11}{10})(s + \tfrac{13}{10})$ | $\tfrac{7}{10}$ | $4$ | $\{\tfrac{7}{10}, \tfrac{9}{10}, \tfrac{11}{10}, \tfrac{13}{10}\}$ | $t^4 - t^3 + t^2 - t + 1$ | **0 (EXACT)** |
| Triple $D_4$: $x^2 y + y^3$ | $(s + 1)^2(s + \tfrac{2}{3})(s + \tfrac{4}{3})$ | $\tfrac{2}{3}$ | $4$ | $\{\tfrac{2}{3}, 1, 1, \tfrac{4}{3}\}$ | $t^4 - t^3 - t + 1$ | **0 (EXACT)** |

Explicit verified operators include the Cayley Laplacian $P_{\text{cone}} = \frac{1}{4}(\partial_x^2 + \partial_y^2 + \partial_z^2)$, the Yano cusp operator $P_{A_2}(s) = \frac{1}{27}\partial_y^3 + \frac{1}{12} y\partial_y \partial_x^2 + (\frac{3}{8} + \frac{1}{4}s)\partial_x^2$, and the degree-$-3$ $D_4$ operator $P_{D_4}(s) = \frac{s+2}{6}\partial_x^2\partial_y + \frac{s+1}{27}\partial_y^3 + \frac{1}{27}x\partial_x^3\partial_y - \frac{1}{54}x\partial_x\partial_y^3 - \frac{1}{18}y\partial_x^4$.

### 2.2 Malgrange–Komatsu ODE Irregularity, GKZ Holonomic Rank & Saito MHM Weight Filtration (`[C]`)

1. **Malgrange–Komatsu Newton Polygon & Irregularity:** For $L = \sum_{j=0}^m a_j(u)\partial_u^j$, the lower convex hull of $\bigcup_j ((j, \mathrm{ord}_0(a_j) - j) + \mathbb{R}_{\le 0} \times \mathbb{R}_{\ge 0})$ extracts the exact Katz slopes and integer irregularity $\mathrm{irr}_0(L) = \sum_r \mathrm{mult}_r \cdot \mathrm{slope}_r \in \mathbb{Z}_{\ge 0}$, matching the global de Rham Euler characteristic $\chi(\mathbb{P}^1, \mathrm{DR}(\mathcal{M})) = r(2 - |S|) - \sum_{x \in S} \mathrm{irr}_x(\mathcal{M})$ (`0` errors):
   - **Gauss $_2F_1$:** Regular Fuchsian at $0, 1, \infty$; Katz slope $0$, $\mathrm{irr}_0 = \mathrm{irr}_\infty = 0$, $\chi = -2$.
   - **Confluent $_1F_1$ (Kummer):** Regular at $0$ ($\mathrm{irr}_0 = 0$); irregular at $\infty$ with Katz slope $1$ (multiplicity $1$), $\mathrm{irr}_\infty = 1$, $\chi = -1$.
   - **Bessel:** Regular at $0$ ($\mathrm{irr}_0 = 0$); irregular at $\infty$ with Katz slope $1$ (multiplicity $2$), $\mathrm{irr}_\infty = 2$, $\chi = -2$.
   - **Airy ($y'' - xy = 0$):** Ordinary at $0$ ($\mathrm{irr}_0 = 0$); irregular at $\infty$ ($u^5 \partial_u^2 + 2u^4 \partial_u - 1$) with single **ramified Katz slope $3/2$** (multiplicity $2$), giving integer **Malgrange–Komatsu irregularity** $\mathrm{irr}_\infty = 2 \times \frac{3}{2} = 3$ and $\chi = 2(2 - 1) - 3 = -1$.
2. **GKZ Hypergeometric Holonomic Rank:** Direct 2-jet prolongation of the Gauss $_2F_1$ GKZ ideal $H_A(\beta) = \langle E_1, E_2, E_3, \partial_1\partial_4 - \partial_2\partial_3 \rangle$ at generic $z = (2, 3, 5, 7)$ and $\beta = (11, 13, 17)$ produces a $16 \times 15$ linear system over $\mathbb{F}_{998244353}$ of exact rank $13$, hence exact holonomic rank $15 - 13 = 2 = \mathrm{Vol}_{\mathbb{Z}}(\square)$ (`0` errors). Normalized lattice volumes $\mathrm{Vol}_{\mathbb{Z}}(\square) = 2$, $\mathrm{Vol}_{\mathbb{Z}}(2\Delta_2) = 4$, and the Matusevich–Miller–Walther non-Cohen–Macaulay curve $A = (0, 1, 3, 4)$ (unique degree-$1$ semigroup hole $(1, 2) \in \mathbb{Z}A \setminus \mathbb{N}A$, saturated for $d \ge 2$, driving the exceptional holonomic rank jump $4 \to 5$) are verified directly (`0` errors).
3. **Saito Mixed Hodge Module Monodromy Weight Filtration:** Conjugating five Jordan nilpotent operators $N$ by a non-trivial upper-unitriangular change of basis $P$ over $\mathbb{F}_{998244353}$ and constructing $W_{w+k} = \sum_{j \ge \max(0, -k)} \ker(N^{k+j+1}) \cap \mathrm{im}(N^j)$ directly via modular subspace intersections verifies $W_{k-1} \subseteq W_k$, $N(W_k) \subseteq W_{k-2}$, the exact Hard Lefschetz isomorphism $N^k : \mathrm{Gr}^W_{w+k} \xrightarrow{\sim} \mathrm{Gr}^W_{w-k}$, and the primitive decomposition $\sum_{m \ge 0} (m+1)\dim P_{w+m} = \dim H$ on all five degenerations (`0` errors):
   - Elliptic node ($J_2$, $\dim 2, w=1$): $\dim \mathrm{Gr}^W = [1, 0, 1]$;
   - $K3$ MUM ($J_3 \oplus J_1^2$, $\dim 5, w=2$): $\dim \mathrm{Gr}^W = [1, 0, 3, 0, 1]$;
   - CY3 MUM ($J_4 \oplus J_2^2 \oplus J_1$, $\dim 9, w=3$): $\dim \mathrm{Gr}^W = [1, 0, 3, 1, 3, 0, 1]$;
   - Mixed ($J_4 \oplus J_3 \oplus J_2$, $\dim 9, w=3$): $\dim \mathrm{Gr}^W = [1, 1, 2, 1, 2, 1, 1]$;
   - CY4 MUM ($J_5 \oplus J_3 \oplus J_2^2$, $\dim 12, w=4$): $\dim \mathrm{Gr}^W = [1, 0, 2, 2, 2, 2, 2, 0, 1]$.

### 2.3 Theorem `[P1a]`: Exact 5-Map $2$-Adic Ruler-Word $\mathcal{D}$-Module / Weyl-Monodromy Conjugacy

**Theorem `[P1a]`:** *For every odd $q, d \in \mathbb{Z}_2^\times$ and every precision $k \ge 1$, the $k$-step parity-word map $\Phi_{q,d}^{(k)} : \mathbb{Z}/2^k\mathbb{Z} \to \{0, 1\}^k$ induced by $C_{q,d}(x) = x/2$ ($x$ even), $(qx+d)/2$ ($x$ odd) maps odd residues $(\mathbb{Z}/2^k\mathbb{Z})^\times$ bijectively onto $\{1\} \times \{0, 1\}^{k-1}$. Consequently, for ANY Weyl-algebra operator functor $w \mapsto D_w \in A_1$, singularity functor $w \mapsto f_w$, or ODE irregularity functor $w \mapsto \mathrm{irr}_0(L_w)$ on $k$-step parity words, the complete multiset of invariants over $(\mathbb{Z}/2^k\mathbb{Z})^\times$ is identically equal across all odd $(q, d)$.*

*Proof:* By induction on $k$: $\Phi_{q,d}^{(1)}(x) = x \bmod 2$ is a bijection on $\mathbb{Z}/2\mathbb{Z}$. Assuming $\Phi_{q,d}^{(k-1)}$ is bijective on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, $C_{q,d}(2m) = m$ covers $\mathbb{Z}/2^{k-1}\mathbb{Z}$ bijectively with leading bit $0$, while since $q$ is odd and $q+d$ is even, $C_{q,d}(2m+1) \equiv qm + (q+d)/2 \pmod{2^{k-1}}$ is an invertible affine bijection of $\mathbb{Z}/2^{k-1}\mathbb{Z}$ with leading bit $1$. Hence $\Phi_{q,d}^{(k)}$ is bijective, yielding explicit conjugacy $\pi_{q,d}^{(k)} = (\Phi_{3,1}^{(k)})^{-1} \circ \Phi_{q,d}^{(k)}$ and identical pushforward multisets for every word-based $\mathcal{D}$-module invariant. $\square$

**Computational Audit (`[C]`):** Verified exhaustively across $k \in \{3, 4, 5, 6, 7\}$ and all `5` maps `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` using exact Weyl $A_1$ normal-form contraction counts $\mathcal{W}(D_w)$, Milnor numbers $\mu(A_{r_{\max}})$, exact rational Bernstein–Sato LCT sums $\sum (\frac{1}{2} + \frac{1}{r_{\max}+1})$, and ODE Newton-polygon irregularities (`0` errors):

| Level $k$ | Odd Residues | 5-Map Match | $\sum \mathcal{W}(D_w)$ | $\sum \mu(A_{r_{\max}})$ | Exact $\sum \alpha_{f_w}$ | $\sum \mathrm{irr}_0(L_w)$ |
|---:|---:|:---:|---:|---:|---:|---:|
| 3 | 4 | **5/5 EXACT** | 5 | 8 | $41/12$ | 4 |
| 4 | 8 | **5/5 EXACT** | 21 | 19 | $98/15$ | 11 |
| 5 | 16 | **5/5 EXACT** | 83 | 43 | $253/20$ | 27 |
| 6 | 32 | **5/5 EXACT** | 325 | 94 | $2077/84$ | 62 |
| 7 | 64 | **5/5 EXACT** | 1287 | 202 | $13597/280$ | 138 |

### 2.4 Theorem `[P1b]`: Prime-Affine Schreier $\mathcal{D}$-Module & Weyl-Commutator Holonomic-Rank Rigidity

**Theorem `[P1b]`:** *Let $p$ be an odd prime with $p \nmid q$, and let $g_0(x) = 2^{-1} x$, $g_1^{(q,d)}(x) = 2^{-1}(qx + d)$ act on $\mathbb{F}_p$ with permutation matrices $P_{g_0}, P_{g_1^{(q,d)}}$. Define the unweighted transfer $A_p = P_{g_0} + P_{g_1}$, weighted $\mathcal{D}$-transfer $H_p(1, 2) = P_{g_0} + 2 P_{g_1}$, and discrete Weyl commutator $C_p = [P_{g_0}, P_{g_1}] = P_{g_0} P_{g_1} - P_{g_1} P_{g_0}$. Then:*
1. *For all $d_1, d_2 \in \mathbb{F}_p^\times$, scaling $\sigma(x) = (d_2 d_1^{-1}) x \pmod p$ satisfies $P_\sigma M^{(q,d_1)} P_\sigma^{-1} = M^{(q,d_2)}$ for $M \in \{A_p, H_p(1, 2), C_p\}$, enforcing exact characteristic-polynomial and rank invariance across all $d \not\equiv 0 \pmod p$.*
2. *Writing $C_p = (P_{[g_0, g_1]} - I) P_{g_1 g_0}$ where $[g_0, g_1](x) = x - d/4 \pmod p$, the discrete Weyl-commutator holonomic rank is $\mathrm{rank}(C_p) = p - 1$ for every $d \not\equiv 0 \pmod p$ (single $p$-cycle commutator, $\ker C_p = \mathrm{span}\{\mathbf{1}\}$), collapsing to $\mathrm{rank}(C_p) = 0$ precisely on the Abelian degeneration $d \equiv 0 \pmod p$ (`3x+p`).*

*Proof:* Direct substitution yields $\sigma(g_0(x)) = g_0(\sigma(x))$ and $\sigma(g_1^{(q,d_1)}(x)) = 2^{-1}(q \sigma(x) + d_2) = g_1^{(q,d_2)}(\sigma(x))$, establishing (1). For (2), $g_0 g_1 g_0^{-1} g_1^{-1}(x) = x - d/4 \pmod p$; since $P_{g_1 g_0}$ is invertible, $\mathrm{rank}(C_p) = \mathrm{rank}(P_{\tau_{-d/4}} - I)$, which equals $p - 1$ when $d \not\equiv 0 \pmod p$ (the cyclic shift matrix has $1$-dimensional fixed space $\mathrm{span}\{\mathbf{1}\}$) and $0$ when $d \equiv 0 \pmod p$ ($\tau_0 = \mathrm{id}$). $\square$

**Computational Audit (`[C]`):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ via division-free Berkowitz characteristic polynomials verified modulo two large primes ($998244353$ and $1004535809$, with exact trace audit) plus entry-by-entry scaling similarity and exact modular rank (`0` errors):
- **Exact 3-Map $d$-Invariance (`3x+1 == 3x-1 == 3x+5`):** **`10/10` primes EXACT** for similarity, $A_p$, $H_p(1, 2)$, $C_p$, and $\mathrm{rank}(C_p) = p - 1$.
- **Separation vs `(5x+1, 7x+1, 3x+p)`:** $H_p(1, 2)$ separates **`10/10, 10/10, 10/10`**; $A_p$ separates `9/10, 10/10, 10/10` (recovering the exact $p=11$ unweighted coincidence $3 \cdot 5 \equiv 2^2 \pmod{11}$); $C_p$ separates `7/10, 7/10, 10/10`, with exact rank collapse $p - 1 \to 0$ on `3x+p` for `10/10` primes.

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk $\mathcal{D}$-Module, Bernstein–Sato & Saito Dynamics (`[P2]`, `[C]`)

### 3.1 Exact Analytical Bulk Laws (`[P2]`)

Initialize $x_0$ as a Benford-stationary, $2$-adic Haar-uniform 320-bit odd integer, apply a 16-step burn-in, and record a 64-step window in exact 512-bit arithmetic (`2,000` windows $\times$ `12` ensembles = `24,000` windows, `0` overflows). At step $t$, record $v_t = v_2(q x_t + d) \ge 1$ and MSB carry $c_t = (\lfloor \log_2(q x_t + d) \rfloor - \lfloor \log_2 x_t \rfloor) - \lfloor \log_2 q \rfloor \in \{0, 1\}$.

**Theorem `[P2a]` (Channel A Exact i.i.d. $\mathrm{Geom}(1/2)$ Bernstein–Sato, Weyl & Irregularity Laws):**
*Let $b_t = \mathbf{1}_{v_t = 1} \in \{0, 1\}$ and $w_t = (b_t, b_{t+1}, b_{t+2}, b_{t+3}) \in \{0, 1\}^4$. Under $2$-adic Haar stationarity ($v_t \stackrel{\text{iid}}{\sim} \mathrm{Geom}(1/2)$):*
1. *Bernstein–Sato LCT (`A1_BS_LCT`):* Mapping $w_t$ to $A_{r_{\max}(w_t)}$ ($f = x^2 + y^{r_{\max}+1}$) gives $\alpha_f = \frac{1}{2} + \frac{1}{r_{\max}+1} \in \{1, \frac{5}{6}, \frac{3}{4}, \frac{7}{10}\}$ with multiplicities $(2, 8, 4, 2)$ over $\{0, 1\}^4$, yielding
   $$\mathbb{E}_{\mathrm{Geom}(1/2)}[\mathrm{A1\_BS\_LCT}] = \frac{2\cdot 1 + 8\cdot \tfrac{5}{6} + 4\cdot \tfrac{3}{4} + 2\cdot \tfrac{7}{10}}{16} = \frac{49}{60} \approx 0.81667$$
   (dropping to $\frac{201}{256} \approx 0.78516$ on `SyncVM3(0.25)`).
2. *Weyl Algebra $A_1$ Contraction Complexity (`A2_WeylC`):* Reducing $D(w_t) = \prod_{j=0}^3 (b_{t+j} \partial_x + (1 - b_{t+j}) x) \in A_1$ to normal form $\sum c_{\alpha,\beta} x^\alpha \partial_x^\beta$, the contraction count $\mathcal{W}(w_t) = \sum c_{\alpha,\beta} - 1$ sums to $27$ over $\{0, 1\}^4$, giving
   $$\mathbb{E}_{\mathrm{Geom}(1/2)}[\mathrm{A2\_WeylC}] = \frac{27}{16} = 1.68750$$
   (dropping to $\frac{1485}{1024} \approx 1.45020$ on `SyncVM3(0.25)`).
3. *Malgrange–Komatsu ODE Irregularity (`A3_IrrM`):* For $L_{v_t, v_{t+1}} = u^{\min(v_t, v_{t+1})+2} \partial_u^2 + u^{\max(v_t, v_{t+1})+1} \partial_u + u^{|v_t - v_{t+1}|}$, the Newton-polygon irregularity is $\mathrm{irr}_0(L_{v_t, v_{t+1}}) = \max(0, m - \delta)$ with $m = \min(v_t, v_{t+1})$ and $\delta = |v_t - v_{t+1}|$. Summing over $\delta = 0$ ($\sum_{k \ge 1} k \cdot 4^{-k} = 4/9$) and $\delta = d \ge 1$ ($\sum_{d \ge 1} 2^{-3d+1} \sum_{j \ge 1} j \cdot 4^{-j} = \frac{8}{9} \cdot \frac{1}{7} = \frac{8}{63}$) gives
   $$\mathbb{E}_{\mathrm{Geom}(1/2)}[\mathrm{A3\_IrrM}] = \frac{4}{9} + \frac{8}{63} = \frac{4}{7} \approx 0.57143$$
   (rising to $\frac{3}{4}\cdot\frac{4}{7} + \frac{1}{4}\cdot\frac{8}{7} = \frac{5}{7} \approx 0.71429$ on `SyncVM3(0.25)`). $\square$

**Theorem `[P2b]` (Exact $\mathbb{F}_2[t]$ Phase Lock & High-Altitude Sturmian $\mathcal{D}$-Module Bulk Law):**
*On 5-step carry blocks $w_t = (c_t, \dots, c_{t+4}) \in \{0, 1\}^5$ with run lengths $(r_1, \dots, r_\ell)$ and max run $r_{\max}$, define `B1_BS_LCT` $= \frac{1}{2} + \frac{1}{r_{\max}+1}$, `B2_HodgeV` $= \sum_{j=1}^\ell \mathrm{Var}_{\mathrm{Sp}}(A_{r_j}) = \sum_{j=1}^\ell \frac{r_j - 1}{12(r_j + 1)}$, `B3_VJump` $= \ell - 1$, and `B4_GKZ_Rk` as the sample variance of $\log \mathrm{Vol}_{\mathbb{Z}}(\Delta_2 \times \Delta_{k_b}) = \log\binom{k_b + 2}{2}$ across 8 disjoint 8-step blocks.*
1. *Carry-free $\mathbb{F}_2[t]$ Phase Lock:* Since $\deg((t+1)f(t)+1) = \deg f + 1$, $c_t \equiv 0$, forcing $w_t \equiv 00000$ ($r_1 = r_{\max} = 5$, $\ell = 1$, $k_b \equiv 0$): `B1_BS_LCT` $= 2/3$, `B2_HodgeV` $= 1/18$, `B3_VJump` $= 0$, `B4_GKZ_Rk` $= 0$.
2. *Sturmian $3x+d$ Bulk Law:* For $x_t > 2^{240}$ and $|d| \le 11$, $\theta_t = \{\log_2 x_t\}$ rotates by $a_3 = \log_2(3/2) \approx 0.58496250$ up to $O(2^{-240})$, confining $w_t$ to the `6` Sturmian factors: `01010` ($3 - 5a_3$) and `10101` ($2 - 3a_3$) with $(r_{\max}, \mathrm{HodgeV}, \mathrm{VJump}) = (1, 0, 4)$, and the four words `01011, 01101, 10110, 11010` (total measure $8a_3 - 4$) with $(r_{\max}, \mathrm{HodgeV}, \mathrm{VJump}) = (2, \frac{1}{36}, 3)$. Weighting by exact interval lengths yields the closed-form laws across **all six $3x+d$ maps**:
   $$\mathbb{E}_{3x+d}[\mathrm{B1\_BS\_LCT}] = \frac{5}{3} - \frac{4}{3}a_3 \approx 0.88672, \quad \mathbb{E}_{3x+d}[\mathrm{B2\_HodgeV}] = \frac{2a_3 - 1}{9} \approx 0.01888, \quad \mathbb{E}_{3x+d}[\mathrm{B3\_VJump}] = 8 - 8a_3 \approx 3.32030.$$
   Since the $d$-perturbation is $O(|d|/x_t) < 2^{-240}$ on $\theta_t$ and zero on $2$-adic Haar measure for $v_t$, **complete bulk $d$-blindness holds across all six $3x+d$ maps**. $\square$

### 3.2 Complete 12-Ensemble High-Altitude Bulk Results (`[C]`)

| Ensemble (`N=2,000`) | `A1_LCT` | `A2_Weyl` | `A3_Irr` | `B1_LCT` | `B2_HdgV` | `B3_VJmp` | `B4_GKZv` | `B_rate` | $\max |t|$ vs `3x+1` (A / B) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** (baseline) | 0.8172 | 1.6953 | 0.5717 | 0.8867 | 0.01889 | 3.3201 | 0.02768 | 0.5849 | — / — |
| `3x-1` | 0.8169 | 1.6892 | 0.5690 | 0.8867 | 0.01888 | 3.3203 | 0.02766 | 0.5850 | 1.26 / 0.58 |
| `3x+5` | 0.8167 | 1.6859 | 0.5731 | 0.8868 | 0.01887 | 3.3207 | 0.02766 | 0.5850 | 1.97 / 1.35 |
| `3x-5` | 0.8173 | 1.6903 | 0.5678 | 0.8868 | 0.01887 | 3.3207 | 0.02771 | 0.5849 | 1.19 / 1.31 |
| `3x+7` | 0.8170 | 1.6874 | 0.5710 | 0.8866 | 0.01889 | 3.3198 | 0.02763 | 0.5851 | 1.65 / 0.62 |
| `3x+11` | 0.8168 | 1.6845 | 0.5716 | 0.8867 | 0.01888 | 3.3204 | 0.02768 | 0.5849 | 2.25 / 0.69 |
| `5x+1` | 0.8166 | 1.6884 | 0.5710 | 0.8248 | 0.03814 | 2.5757 | 0.07168 | 0.3221 | 1.44 / **1912.98** |
| `7x+1` | 0.8173 | 1.6901 | 0.5650 | 0.7438 | 0.04807 | 1.5413 | 0.01768 | 0.8074 | 2.07 / **3435.65** |
| `F2[t]` | 0.8164 | 1.6887 | 0.5730 | 0.6667 | 0.05556 | 0.0000 | 0.00000 | 0.0000 | 1.48 / **10234.02** |
| `SyncVM3(0.25)` | 0.7851 | 1.4506 | 0.7115 | 0.7772 | 0.04486 | 1.8155 | 0.19044 | 0.6516 | **62.41** / **294.04** |
| `Geom(1/2)` | 0.8168 | 1.6857 | 0.5712 | 0.7911 | 0.04347 | 2.0050 | 0.33614 | 0.4988 | 1.99 / **253.47** |
| `IID-Carry(a3)` | 0.8165 | 1.6889 | 0.5744 | 0.7866 | 0.04396 | 1.9430 | 0.24352 | 0.5875 | 1.35 / **268.11** |

**Bulk Audit Summary (`[C]`):** `0` 512-bit overflows; `0 / 128,000` nonzero carries in `F2[t]`; `0` occurrences of `00`, `0` of `111`, and `0` Sturmian balance violations across `768,000` steps of all `6` $3x+d$ maps; $\max |t| = 2.25$ across all `40` sibling tests against `3x+1` (**bulk $d$-blindness certified**); `SyncVM3(0.25)` separated on all 3 Channel A metrics ($t = -62.41, -45.85, +42.46$); rate-matched `IID-Carry(a3)` ($t(\text{rate}) = +1.93$) separated on all 4 Channel B metrics ($t = -231.83, +268.11, -230.50, +55.36$).

---

## 4. Instrument 3: Complete 413-Cycle Primitive Atlas (`[P3]`, `[C]`, `[R]`)

### 4.1 Canonical Census & Structural Theorems (`[P3]`)

Enumerating all primitive positive odd cycles ($\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$) of $T_{q,d}$ across $q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$ yields the exact canonical census:
- **`413` primitive cycles**, $\max L = 167$, $\max S = 393$, $\sum_{c=1}^{413} (L_c - 1) = 6{,}017$ non-trivial cyclic shifts;
- **`11` non-empty disjoint strata** (`StratA`: $x_{\min} < |d|$; `StratB`: $x_{\min} \ge |d|$), **`0` `3x-d StratA` cycles**, and **`120` cycles** in pooled `3x±d ALL StratB` (`41` in `3x+d_B` + `79` in `3x-d_B`).

**Proposition `[P3a]` (Emptiness of `3x-d StratA`):** *No primitive cycle of $T_{3,-|d|}$ with $L \ge 5$ satisfies $x_{\min} < |d|$.*
*Proof:* Minimality of $x_{\min}$ and evenness of $3x_{\min} - |d| > 0$ imply $x_{\min} \le (3x_{\min} - |d|)/2^{v_2} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$. Primitivity and $L \ge 5$ rule out $x_{\min} = |d| = 1$, forcing $x_{\min} > |d|$. $\square$

**Proposition `[P3b]` (Exact Cyclic-Rotation Invariance of All 8 $\mathcal{D}$-Module Observables):**
Let $\theta = \lfloor S / L \rfloor$ and $b_i = \mathbf{1}_{v_i > \theta} \in \{0, 1\}$ (indices modulo $L$). The `8` observables on $\mathbf{v} = (v_0, \dots, v_{L-1})$ are:
1. **`O1_BSLCT`**: Cyclic average of 4-step $A_{r_{\max}}$ Bernstein–Sato log-canonical threshold $\frac{1}{2} + \frac{1}{r_{\max}(b^{(i)}_4) + 1}$.
2. **`O2_BSRSm`**: Cyclic average of 5-step reduced Bernstein–Sato root-square-sum $E_{\mathrm{BS}}(A_{r_{\max}}) = \sum_{\alpha \in \mathrm{Sp}(A_k)} \alpha^2 = k + \frac{k(k-1)}{12(k+1)}$ ($k = r_{\max}(b^{(i)}_5)$).
3. **`O3_WeylC`**: Cyclic average of 5-step exact Weyl algebra $A_1$ normal-form contraction complexity $\mathcal{W}(D(b^{(i)}_5)) = \sum c_{\alpha,\beta} - 1$.
4. **`O4_VJump`**: Cyclic average of 5-step Kashiwara–Malgrange $V$-filtration jump count $\ell(b^{(i)}_5) - 1$.
5. **`O5_SaitV`**: Cyclic average of 5-step Saito Mixed Hodge spectrum variance $\sum_{r \in \mathrm{runs}(b^{(i)}_5)} \frac{r - 1}{12(r + 1)}$.
6. **`O6_MalIr`**: Cyclic adjacent-step Malgrange–Komatsu ODE irregularity $\frac{1}{L}\sum_{i=0}^{L-1} \max(0, \min(v_i, v_{i+1}) - |v_i - v_{i+1}|)$.
7. **`O7_GKZRk`**: Cyclic average of 4-step GKZ hypergeometric holonomic rank $\mathrm{Vol}_{\mathbb{Z}}(\mathrm{Conv}\{(0, v_i), (1, v_{i+1}), (2, v_{i+2}), (3, v_{i+3})\}) = 2 \cdot \mathrm{Area}$.
8. **`O8_DModT`**: Global cyclic Riemann–Hilbert $\mathrm{SL}_2(\mathbb{R})$ unipotent-shear monodromy log-trace $\frac{1}{L} \log \mathrm{tr}\!\left(\prod_{j=0}^{L-1} U_{b_j}(v_j)\right)$, where $U_0(v) = \bigl(\begin{smallmatrix} 1 & 1+1/v \\ 0 & 1 \end{smallmatrix}\bigr)$ and $U_1(v) = \bigl(\begin{smallmatrix} 1 & 0 \\ 1+1/v & 1 \end{smallmatrix}\bigr)$.

*Proof:* Observables `O1`–`O7` are uniform averages over all $L$ cyclic shifts $i \in \mathbb{Z}/L\mathbb{Z}$, hence strictly cyclic-rotation invariant. Observable `O8` is strictly cyclic-rotation invariant by cyclicity of the matrix trace $\mathrm{tr}(AB) = \mathrm{tr}(BA)$, with $\mathrm{tr}(\prod U_{b_j}(v_j)) \ge 2$ since every $U_{b_j}(v_j) \in \mathrm{SL}_2(\mathbb{R})$ has non-negative entries and diagonal $\ge 1$. Under $\mathcal{G}(L, S)$, $P_{\mathrm{Geom}(1/2)}(\mathbf{w}) = 2^{-S}$ is uniform across all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, sampled exactly via Robert Floyd's $O(L)$ algorithm. $\square$

### 4.2 Self-Audits & Positive Controls (`[C]`)

- **Cyclic-Shift Invariance Audit:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, max discrepancy $2.665 \times 10^{-15}$).
- **Arrangement Sensitivity (`8 / 8` Sorted-Multiset Positive Control vs $\mathcal{P}(\mathbf{v})$, `413` cycles):**
  `O1_BSLCT = -47.7`, `O2_BSRSm = +61.8`, `O3_WeylC = -43.5`, `O4_VJump = -53.8`, `O5_SaitV = +31.6`, `O6_MalIr = +78.5`, `O7_GKZRk = -65.2`, `O8_DModT = -74.6` — **all `8 / 8` observables exceed $|Z| \ge 31.6$**, certifying high arrangement-detection power.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`N_MC = 500` per cycle per null, `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`11` disjoint strata $\times$ `8` observables = `88` cells + pooled `3x±d_B*`)

| Stratum ($n$) | `O1_BSLCT` | `O2_BSRSm` | `O3_WeylC` | `O4_VJump` | `O5_SaitV` | `O6_MalIr` | `O7_GKZRk` | `O8_DModT` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d_A` (92) | -0.39 | +0.82 | -0.25 | -0.65 | +0.28 | +0.13 | -0.85 | -1.00 |
| `3x+d_B` (41) | +0.48 | -0.59 | +1.12 | +0.41 | -0.08 | +0.12 | +0.57 | +0.78 |
| `3x-d_B` (79) | +1.24 | -0.92 | +0.66 | +1.27 | -1.34 | -0.93 | +0.61 | +1.07 |
| `5x+d_A` (34) | +0.54 | -0.53 | +1.05 | +0.64 | -0.64 | -0.93 | +0.29 | +0.35 |
| `5x+d_B` (74) | -0.18 | +0.87 | +0.58 | -0.37 | -0.09 | +1.49 | -0.93 | -0.87 |
| `5x-d_A` (10) | +1.44 | -1.19 | -0.85 | +1.39 | -1.29 | -1.47 | +0.25 | +1.47 |
| `5x-d_B` (21) | -0.68 | +1.81 | -2.28 | -1.26 | +0.32 | +0.52 | -1.61 | -1.99 |
| `7x+d_A` (10) | +1.16 | -0.53 | -0.68 | +0.91 | -1.19 | -1.32 | +0.81 | +0.58 |
| `7x+d_B` (6) | -1.56 | +2.08 | -0.40 | -1.74 | +1.27 | +1.24 | -2.42 | -1.99 |
| `7x-d_A` (4) | -1.61 | +1.35 | -0.13 | -1.80 | +1.90 | +1.26 | -1.41 | -1.51 |
| `7x-d_B` (42) | -0.25 | +0.30 | -0.86 | -0.22 | +0.11 | +1.63 | -0.81 | -0.28 |
| **`3x±d_B*` (120)** | **+1.29** | **-1.09** | **+1.19** | **+1.26** | **-1.14** | **-0.68** | **+0.83** | **+1.33** |

#### Table 4B: Geometric-Conditioned Null $\mathcal{G}(L, S)$ (`11` disjoint strata $\times$ `8` observables = `88` cells + pooled `3x±d_B*`)

| Stratum ($n$) | `O1_BSLCT` | `O2_BSRSm` | `O3_WeylC` | `O4_VJump` | `O5_SaitV` | `O6_MalIr` | `O7_GKZRk` | `O8_DModT` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d_A` (92) | -0.56 | +0.68 | -0.56 | -0.76 | +0.43 | -0.20 | -0.06 | -0.66 |
| `3x+d_B` (41) | -0.05 | +0.01 | +0.13 | -0.07 | +0.20 | +0.46 | +1.05 | +0.01 |
| `3x-d_B` (79) | +1.06 | -0.72 | +0.35 | +1.14 | -1.34 | -0.44 | +0.16 | +0.84 |
| `5x+d_A` (34) | -0.14 | +0.08 | -0.31 | +0.13 | -0.26 | -1.88 | +1.76 | -0.14 |
| `5x+d_B` (74) | +0.55 | -0.25 | +1.68 | +0.40 | -0.39 | +1.63 | -1.45 | +0.58 |
| `5x-d_A` (10) | +0.87 | -0.54 | -0.60 | +1.05 | -1.42 | -0.80 | +1.31 | +0.77 |
| `5x-d_B` (21) | -1.04 | +1.70 | -1.71 | -1.34 | +0.58 | +1.15 | -1.26 | -1.53 |
| `7x+d_A` (10) | +1.57 | -1.09 | +0.61 | +1.45 | -1.65 | -0.33 | +0.35 | +1.12 |
| `7x+d_B` (6) | -1.37 | +1.55 | +0.42 | -1.42 | +1.22 | +0.52 | -1.44 | -1.13 |
| `7x-d_A` (4) | -1.34 | +1.12 | +0.11 | -1.49 | +1.64 | +0.58 | -0.66 | -1.02 |
| `7x-d_B` (42) | -0.24 | +0.31 | -0.40 | -0.15 | +0.06 | +1.28 | -1.82 | -1.01 |
| **`3x±d_B*` (120)** | **+0.83** | **-0.58** | **+0.36** | **+0.88** | **-0.96** | **-0.09** | **+0.75** | **+0.69** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum, Observable) |
|---|---:|---:|---:|---|
| Disjoint $\mathcal{P}(\mathbf{v})$ | 88 | **0** | **0** | `2.42` (`7x+d_B`, `O7_GKZRk`) |
| Disjoint $\mathcal{G}(L, S)$ | 88 | **0** | **0** | `1.88` (`5x+d_A`, `O6_MalIr`) |
| **Total Disjoint Matrix** | **176** | **0** | **0** | **`2.42`** |
| Pooled `3x±d_B*` (`120` cycles, $\mathcal{P}$) | 8 | **0** | **0** | `1.33` (`O8_DModT`) |
| Pooled `3x±d_B*` (`120` cycles, $\mathcal{G}$) | 8 | **0** | **0** | `0.96` (`O5_SaitV`) |

---

## 5. Structural Synthesis & Final Verdict (`[R]`)

Wave 205A-B (`C486`, Test `523`) establishes a **complete three-scale elimination** of algebraic $\mathcal{D}$-modules, Weyl algebras $A_n$, Bernstein–Sato polynomials ($b$-functions), GKZ holonomic rank, Kashiwara–Malgrange $V$-filtrations, Malgrange–Komatsu irregularity, Riemann–Hilbert monodromy, and Saito Mixed Hodge Modules as $3x+1$-specific Collatz obstructions:

1. **Exact Local $2$-Adic & Prime-Affine Rigidity (`[P1a]`, `[P1b]`):** Every Weyl-algebra, Bernstein–Sato, or irregularity functor on $k$-step $2$-adic parity words is conjugate-identical across all odd $(q, d)$, while prime-affine Schreier $\mathcal{D}$-transfer operators and discrete Weyl commutators $C_p = [P_{g_0}, P_{g_1}]$ on $\mathbb{F}_p$ ($p \nmid 2q$) are strictly invariant across all $d \not\equiv 0 \pmod p$ via multiplicative scaling (holding constant non-Abelian commutator rank $p - 1$, collapsing to $0$ only at $d \equiv 0 \pmod p$).
2. **High-Altitude Bulk Dynamics (`[P2]`):** The $\mathcal{D}$-module observables sharply recover every exact analytical law on both channels (Channel A: $49/60$, $27/16$, $4/7$; Channel B: exact $\mathbb{F}_2[t]$ phase lock and exact Sturmian laws $\frac{5}{3} - \frac{4}{3}a_3$, $\frac{2a_3-1}{9}$, $8 - 8a_3$) and cleanly detect `SyncVM3(0.25)` ($|t| \le 62.41$) and rate-matched `IID-Carry(a3)` ($|t| \le 268.11$) — yet exhibit complete $d$-blindness across all six $3x+d$ maps ($\max |t| = 2.25$).
3. **Complete 413-Cycle Primitive Atlas (`[P3]`):** All `8` strictly cyclic-rotation-invariant, strongly arrangement-sensitive observables (`0 / 6,017` shift errors, max diff $2.665 \times 10^{-15}$; `8/8` positive controls with $|Z_{\text{sorted}}| \in [31.6, 78.5]$) produce **`0 / 176`** Bonferroni exceedances under both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ ($\max |Z| = 2.42$), and $\max |Z| \le 1.33$ in pooled `3x±d ALL StratB`.

**Open Structural Note (`[H]`):** Algebraic $\mathcal{D}$-module invariants — whether local (Weyl normal ordering, Bernstein–Sato $b$-functions, Kashiwara–Malgrange $V$-filtration jumps, GKZ polytope volumes, ODE irregularity) or global monodromic ($\mathrm{SL}_2(\mathbb{R})$ Riemann–Hilbert shear traces, Saito weight filtrations) — act solely on the symbolic valuation/carry sequence or single-prime affine permutations and remain algebraically decoupled from the global cyclotomic Diophantine divisibility condition $2^S - q^L \mid d \cdot C(\mathbf{v})$ that distinguishes the unit $d = 1$ from general odd $d$.

**Conclusion:** **`C486` (Test `523`) — `[R]` ELIMINATED.**
