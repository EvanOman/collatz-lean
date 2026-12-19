# Wave 169A: Continents 341–342 (Tests 368–369, Candidate Dossier #137)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & residual-certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 341 (`Test 368`):** *Askey-Scheme Discrete Orthogonal Polynomials (Meixner, Charlier, Krawtchouk, Hahn), Exact Favard–Lanczos Tridiagonal Jacobi Matrices & Stieltjes Continued Fractions, and Discrete Toda (`dqds`) / Christoffel–Darboux Flows* (`2.79 s` replay, `0` assertion failures).
- **Continent 342 (`Test 369`):** *Partition Algebra `P_k(n)`, Diagram Algebras (Rook Monoid `R_n`, Brauer `B_k(\delta)`, Temperley–Lieb `TL_k(\delta)`), Exact Rational & Quadratic-Field Jones–Wenzl Projectors `p_k`, and Classical Schur–Weyl Duality (`GL_4 \leftrightarrow S_k`)* (`2.58 s` replay, `0` assertion failures).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C341** (Askey Polynomials / Jacobi / Toda) | `368` | **Exact Finite-`2^k` Meixner Laws & `2`-Adic Rank-1 Collapse** (`interior_err=0`, `C^\infty=E_{00}`, capped `M_1..M_3` `100%` `(q,d)`-invariant to `<10^{-15}`); **Half-Dimension Krylov Collapse Theorem** (`-1 \notin H=\langle 2,q\rangle \implies m_{\mathrm{Krylov}}\le (p+1)/2` at `p\equiv 23\pmod{24}` for `q=3`); Exact Krawtchouk & LSB power-of-`2` Krylov laws; `35/35` strictly isospectral Toda (`dqds`) flows (`\max|\Delta\lambda|\le 1.67\times 10^{-16}`); **Exact Cycle Meixner-1/2 Identities** across `412` cycles (`1.08\times 10^{-19}`, `4.34\times 10^{-19}`; `100%` Stieltjes S-fraction positive) | Clinically refutes apparent aggregate Hahn `E_{\le 3}` (`Paired z=+3.35`) & Christoffel `CS_2` (`z=-2.81`) signal as an `x_{\min}<|d|` additive-kick artifact (collapsing to `z=+1.00` / `-0.99` on `x_{\min}\ge |d|` and `+0.72` / `-1.50` on `d<0`); Charlier stopping-time moments bracket `3x+1` strictly between cycling controls | **NO (`0`)** — all `7` spectral/moment/Toda invariants null (`|\text{Welch } z|\le 0.90` on `|d|\le 255`, `\le 1.41` on `|d|\le 295`); asymptotic Hahn/Christoffel null |
| **C342** (Partition / Diagram / Schur–Weyl) | `369` | Certified `P_2(n)` Wedderburn homomorphism (`225` products, err `7.11\times 10^{-16}`) & exact `d`-invariance of `A_p(q,d)` / `P_k^{(q,d)}` twirls; **Exact Munn–Solomon Rook Trace Generating Function** `\sum_r \mathrm{tr}(\Phi_{(r)}(T_{\le N}))t^r = \prod (1+t^{\ell_j})` & **Universal Schreier Rook Polynomial** `r_{A_p(q,d)}(t)=(1+t)(r_{C_{2L}}(t))^{(p-1)/L}` (`0` `__int128` errs for ALL odd `d`, even `p\mid d`); Exact rational (`\delta=2,3`) & quadratic-field (`\delta=\sqrt{2},\phi`) Jones–Wenzl projectors `p_k` (`0` errs) & Monomial JW Survival Theorem (`2,560/2,560`); Exact `\mathbb{Q}[S_3..S_5]` Frobenius idempotents & Weyl height cutoff `E_{(1^5)}\equiv 0` (`1.48\times 10^{-17}`) | Explicit Gate-0 counterexamples (`3x+17, 3x+65, 3x+257` cycling maps matching `3x+1` identically on `Q_4, Q_6, Q_8`, `max_d2=max_d3=0`); Sturm-certified Heilmann–Lieb rook roots bracket `3x+1` (`5.4256`) strictly between controls; small-seed JW/Brauer contrasts vanish completely on `4,096` 56-bit Haar seeds | **NO (`0`)** — `max |\text{Welch } z| = 1.399` (`|d|\le 255`, `N=294`) and `0.734` (`570`-cycle extended atlas, `N=523`) across all `9/9` diagram & Schur–Weyl invariants |

---

# Discrete Orthogonal Polynomials of the Askey Scheme, Exact Favard–Lanczos Jacobi Matrices, and Discrete Toda Isospectral Flows on Affine Syracuse Measures

**Abstract.** We construct an exact discrete orthogonal-polynomial, Stieltjes continued-fraction, and integrable-systems framework for the affine Syracuse maps $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across five contracting and expanding control maps ($3x+1, 3x-1, 3x+5, 5x+1, 3x-5$, plus $7x+1$) and across the complete primitive positive cycle atlases for $|d| \le 255$ ($336$ primitive $3x+d$ cycles + $3$ cycles of $5x+1$, $331$ nontrivial) and $|d| \le 295$ ($409 + 3$ cycles, $404$ nontrivial) compared against $5\times$ matched $(K,S)$ primitive rational bridges. We prove five exact algebraic and spectral laws governing Meixner, Krawtchouk, Schreier–Jacobi, and cycle-moment collapse, and establish a decisive **Gate-0 structural null verdict**: no Askey-scheme expansion, Favard–Lanczos Jacobi invariant, Stieltjes S-fraction, discrete Toda sorting flow, Christoffel–Darboux kernel, or Hahn spectral projection separates $3x+1$ from cycling affine controls or separates asymptotic integer cycles ($x_{\min} \ge |d|$) from matched rational bridges.

**Epistemic Tags:** `[P]` Proved mathematically and certified numerically; `[C]` Certified deterministic computation (zero-warning C11, `long double` residuals $\le 10^{-12}$, exact integer/Hankel verification); `[R]` Refuted hypothesis or artifact eliminated by control; `[H]` Heuristic / structural remark.

---

## 1. Pillar 1 — Exact Meixner & Charlier Expansions of Syracuse Valuations

### 1.1 Exact Askey-Scheme Bases for Valuation Excess & Multi-Step Sums

On the 2-adic valuation excess $X = v_2(qx+d) - 1 \in \mathbb{Z}_{\ge 0}$, the baseline $\mathrm{Geom}(1/2)$ distribution $w(x) = 2^{-x-1}$ has the exact discrete orthogonal basis of **Meixner polynomials** at $(\beta, c) = (1, 1/2)$:
$$M_n(x; 1, 1/2) = {}_2F_1\!\left(\begin{matrix}-n, -x \\ 1\end{matrix}; -1\right) = \sum_{j=0}^{n} (-1)^j \binom{n}{j}\binom{x}{j}, \qquad \mathbb{E}_{\mathrm{Geom}(1/2)}\big[M_m(X) M_n(X)\big] = 2^n \delta_{m,n}.$$
The monic polynomials $p_n(x) = (-1)^n n!\, M_n(x; 1, 1/2)$ obey $x p_n = p_{n+1} + (3n+1)p_n + 2n^2 p_{n-1}$ with $\|p_n\|^2 = 2^n (n!)^2$, and the orthonormal basis is $\hat{M}_n(x) = 2^{-n/2} M_n(x; 1, 1/2)$ (`[P]`, orthogonality certified to $1.08\times 10^{-19}$ `[C]`). More generally, for any horizon $T \ge 1$, the $T$-step valuation excess $Y_T(x) = \sum_{t=0}^{T-1}(v_t(x)-1) = S_T(x) - T$ follows $\mathrm{NegBin}(T, 1/2)$ under the i.i.d. baseline, whose exact orthogonal basis is **Meixner** $M_n(y; \beta=T, c=1/2)$ with monic recurrence $y p_n = p_{n+1} + (3n+T)p_n + 2n(n+T-1)p_{n-1}$ and $\|p_n\|^2 = 2^n n!(T)_n$ (`[P]`, $\beta=4$ orthogonality certified to $1.08\times 10^{-19}$ `[C]`).

### 1.2 Exact Finite-$2^k$ Boundary Laws & 2-Adic Rank-1 Collapse

**Theorem 1.1 (Meixner Boundary Laws & 2-Step Interior Independence `[P]`).** *Let $q, d \in \mathbb{Z}$ be odd and $k \ge 4$. Over the $N = 2^{k-1}$ odd integers $x \in [1, 2^k - 1]_{\mathrm{odd}}$:*
1. *(Capped $(q,d)$-invariance)* For $v_0^{\mathrm{cap}} = \min(v_2(qx+d), k)$, the Meixner moments are strictly independent of $(q,d)$:
   $$\mathbb{E}_k[M_1] = 2^{-(k-1)}, \qquad \mathbb{E}_k[M_2] = -(k-2)2^{-(k-1)}, \qquad \mathbb{E}_k[M_3] = \tfrac{1}{2}(k^2-7k+8)2^{-(k-1)}.$$
2. *(Exact integer-lift formula)* Let $x_k^* \in [1, 2^k-1]_{\mathrm{odd}}$ be the unique odd lift with $2^k \mid (qx_k^*+d)$, and define $\Delta_k(q,d) = v_2(qx_k^*+d) - k \in \{0, \dots, \lfloor \log_2 q \rfloor\}$. Then $\mathbb{E}_{\mathrm{lift},k}[M_1(v_0-1)] = (1 - \Delta_k(q,d))2^{-(k-1)}$.
3. *(2-step interior independence)* For every pair $(v_0, v_1) \in \mathbb{Z}_{\ge 1}^2$ satisfying $v_0 + v_1 \le k - 1$, the joint count is **identically independent of $(q,d)$**:
   $$\#\big\{x \in [1, 2^k-1]_{\mathrm{odd}} : v_2(qx+d)=v_0,\; v_2(q x_1 + d)=v_1\big\} = 2^{k-1-v_0-v_1}.$$
   Consequently, in the exact 2-adic Haar limit $k \to \infty$, the Meixner–Fourier transition matrix $C_{m,n}^\infty = \mathbb{E}[\hat{M}_m(v_0-1)\hat{M}_n(v_1-1)] = \delta_{m,0}\delta_{n,0}$ is **exact rank-1**: all nontrivial diagonal and off-diagonal Meixner couplings vanish identically for every odd $(q,d)$.

*Proof.* Since $q$ is odd, $x \mapsto qx+d \pmod{2^k}$ bijects odd residues onto even residues, giving exact weights $2^{-x-1}$ on $0 \le x \le k-2$ and $2^{-(k-1)}$ at $x = k-1$. Using $\mathbb{E}_{\mathrm{Geom}(1/2)}[\binom{X}{j}] = \sum_{x \ge 0} 2^{-x-1}\binom{x}{j} = 1$ for all $j \ge 0$ and the memoryless tail shift $\sum_{x \ge k-1} 2^{-x-1}\big(\binom{x}{j}-\binom{k-1}{j}\big) = 2^{-(k-1)}\sum_{r=1}^j \binom{k-1}{j-r}$, substituting into $M_n(x) = \sum_{j=0}^n (-1)^j\binom{n}{j}\binom{x}{j}$ yields (1) identically; replacing $k-1$ by $k-1+\Delta_k$ on the single residue $x_k^*$ subtracts $\Delta_k 2^{-(k-1)}$ from $\mathbb{E}_k[M_1]$, giving (2). For (3), the joint event $(v_0, v_1)$ requires $q^2 x + qd + 2^{v_0}d = 2^{v_0+v_1} u$ ($u$ odd), i.e. $q(qx+d) = 2^{v_0}(2^{v_1}u - d)$. Because $v_1 \ge 1$ and $d$ is odd, $2^{v_1}u - d$ is automatically odd, so $v_2(qx+d)=v_0$ holds automatically whenever $q^2 x \equiv 2^{v_0+v_1} - qd - 2^{v_0}d \pmod{2^{v_0+v_1+1}}$. Invertibility of $q^2$ mod $2^{v_0+v_1+1}$ forces a unique odd residue class, containing exactly $2^{k-1-v_0-v_1}$ lifts in $[1, 2^k-1]_{\mathrm{odd}}$ whenever $v_0 + v_1 \le k - 1$. $\square$

All three statements certify numerically across all 6 maps and $k \in \{8,10,12,14,16\}$ with max formula error $< 10^{-15}$ and exact `interior_err = 0` (`[C]`).

| Map | $\langle M_1 \rangle_{\mathrm{lift}}$ ($k{=}16$) | $\langle M_2 \rangle_{\mathrm{lift}}$ ($k{=}16$) | $\|C - E_{00}\|_F$ ($k{=}12 \to 16$) | $C_{1,1}$ ($k{=}16$) | $\langle \hat{M}_1 \rangle_{T=4/8}$ | Terras $\bar{\sigma}$ | Charlier $\langle \hat{C}_2 \rangle$ | Charlier $\langle \hat{C}_3 \rangle$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $3x+1$ | $+3.052{\times}10^{-5}$ | $-4.272{\times}10^{-4}$ | $2.963{\times}10^{-2} \to 5.841{\times}10^{-3}$ | $+1.221{\times}10^{-4}$ | $-1.5{\times}10^{-4} / -4.6{\times}10^{-3}$ | $5.952$ | $+7.239$ | $+64.77$ |
| $3x-1$ | $0.000{\times}10^{0}$ | $-3.052{\times}10^{-5}$ | $2.985{\times}10^{-2} \to 6.902{\times}10^{-3}$ | $-1.984{\times}10^{-4}$ | $+1.1{\times}10^{-3} / +2.0{\times}10^{-2}$ | $5.985$ | $+7.782$ | $+81.64$ |
| $3x+5$ | $0.000{\times}10^{0}$ | $-3.052{\times}10^{-5}$ | $3.686{\times}10^{-2} \to 7.741{\times}10^{-3}$ | $+2.899{\times}10^{-4}$ | $-3.9{\times}10^{-4} / +2.3{\times}10^{-3}$ | $5.984$ | $+7.754$ | $+79.37$ |
| $5x+1$ | $+3.052{\times}10^{-5}$ | $-4.272{\times}10^{-4}$ | $2.305{\times}10^{-2} \to 5.156{\times}10^{-3}$ | $+3.052{\times}10^{-4}$ | $-1.5{\times}10^{-4} / -1.3{\times}10^{-3}$ | $12.952$ | $+32.999$ | $+783.49$ |
| $3x-5$ | $+3.052{\times}10^{-5}$ | $-4.272{\times}10^{-4}$ | $3.244{\times}10^{-2} \to 7.659{\times}10^{-3}$ | $-1.678{\times}10^{-4}$ | $+5.8{\times}10^{-4} / -6.7{\times}10^{-3}$ | $5.919$ | $+6.862$ | $+56.07$ |
| $7x+1$ | $-3.052{\times}10^{-5}$ | $+3.967{\times}10^{-4}$ | $4.988{\times}10^{-2} \to 1.090{\times}10^{-2}$ | $+7.019{\times}10^{-4}$ | $-7.1{\times}10^{-4} / -2.8{\times}10^{-3}$ | — | — | — |

Notice the exact lift-excess cancellation predicted by Theorem 1.1(2): at $k=16$, $\Delta_{16}(3,1) = \Delta_{16}(5,1) = \Delta_{16}(3,-5) = 0$ yields $\langle M_1 \rangle_{\mathrm{lift}} = +2^{-15} = +3.0518\times 10^{-5}$; $\Delta_{16}(3,-1) = \Delta_{16}(3,5) = 1$ cancels the truncation bias identically to $0$; and $\Delta_{16}(7,1) = 2$ reverses the sign to $-2^{-15}$ (`[P]`, `[C]`). Similarly, for $T=4$ and $T=8$, the NegBin Meixner($\beta=T, 1/2$) projection yields empirical means $\bar{Y}_4 \in [3.9970, 4.0020]$ and $\bar{Y}_8 \in [7.9197, 8.0268]$ around the exact Haar expectations $4$ and $8$.

**Pillar 1 Gate-0 Refutation `[R]`:** Finite-window off-diagonal Meixner coupling $\|C - E_{00}\|_F = O(k^4 2^{-k})$ originates exclusively in the boundary simplex $v_0 + v_1 \ge k$ (dropping $5\times$ from $2.96\times 10^{-2}$ at $k=12$ to $5.84\times 10^{-3}$ at $k=16$ for $3x+1$). On Terras stopping times $\sigma(x)$ ($x \in [3, 2^{16}-1]_{\mathrm{odd}}$), orthonormal Charlier projection at $\hat{\lambda} = \bar{\sigma}$ satisfies $\langle \hat{C}_1 \rangle = 0$ identically and Fano overdispersion $\langle \hat{C}_2 \rangle = (\mathrm{Var}(\sigma)-\bar{\sigma})/(\sqrt{2}\bar{\sigma})$, where $3x+1$ ($+7.239$, $\langle \hat{C}_3 \rangle = +64.77$) is **strictly bracketed** between cycling controls $3x-5$ ($+6.862$, $+56.07$) and $3x+5 / 3x-1$ ($+7.754 / +7.782$, $+79.37 / +81.64$). Only expanding $5x+1$ ($\bar{\sigma}=12.952$, $65.00\%$ finite) separates. The elevated $T=8$ Meixner-$1$ value of $3x-1$ ($+2.01\times 10^{-2}$) is simply capture of small integers into short cycles $\{1\}, \{5,7\}, \{17,\dots\}$ whose positive $\langle M_1 \rangle$ is dictated by Theorem 4.1.

---

## 2. Pillar 2 — Exact Favard–Lanczos Jacobi Matrices, Stieltjes S-Fractions & Hahn Projections

By Favard's theorem, every finite-support probability measure $\mu$ on $(0, \infty)$ uniquely determines a symmetric tridiagonal Jacobi matrix $J(\mu)$ with entries $(a_n, b_n)$ terminating at exact **Krylov grade** $m_{\mathrm{Krylov}} = |\mathrm{supp}(\mu)|$ ($b_m = 0$), and exact Stieltjes–Rogers S-fraction coefficients $\alpha_1 = a_0$, $\alpha_{2k} = b_k^2/\alpha_{2k-1}$, $\alpha_{2k+1} = a_k - \alpha_{2k} > 0$. All Lanczos runs use double-Gram–Schmidt full reorthogonalization in 80-bit `long double` with certified Frobenius residual $\|A V_m - V_m J_m - b_m v_m e_m^T\|_F \le 10^{-17}$ and exact `__int128` Hankel determinant verification ($a_0 = m_1/m_0$, $b_1^2 = H_2/H_1^2$, $b_2^2 = H_3 H_1/H_2^2$) (`[C]`).

### 2.1 Affine Schreier Graphs $\mathcal{G}_p(q, d)$: $d$-Isomorphism & Half-Dimension Krylov Collapse

Let $\mathcal{G}_p(q, d)$ be the 4-regular undirected Schreier multigraph on $\mathbb{F}_p$ ($p \nmid 2q$) generated by $g_0(x)=2^{-1}x$ and $g_1(x)=2^{-1}(qx+d)$, with strictly positive shifted Laplacian $L_{\mathrm{sh}} = 5I - A \in [1, 9]$ and spectral gap $\gamma = \lambda_2(L_{\mathrm{sh}}) - 1$.

**Theorem 2.1 (Schreier $d$-Isomorphism & Half-Dimension Krylov Collapse `[P]`).** *For odd primes $p \nmid 2q$, let $H = \langle 2, q \rangle \le \mathbb{F}_p^\times$:*
1. *(Exact $d$-isomorphism)* For all $d_1, d_2 \not\equiv 0 \pmod p$, scaling $\phi(x) = (d_2 d_1^{-1} \bmod p)x$ is an isomorphism $\mathcal{G}_p(q, d_1) \xrightarrow{\sim} \mathcal{G}_p(q, d_2)$. Hence $J(\mu_{x_0})$ and all S-fraction coefficients $\alpha_k$ are $d$-invariant up to vertex relabeling $x_0 \mapsto d x_0$.
2. *(Half-dimension non-Abelian Krylov collapse)* Whenever $-1 \notin H$, every nontrivial eigenvalue of $A$ on $\ell_0^2(\mathbb{F}_p)$ has multiplicity $\ge 2$, forcing exact early Lanczos termination $m_{\mathrm{Krylov}}(\mathcal{G}_p(q,d), x_0) \le (p+1)/2$ for **every** $x_0 \in \mathbb{F}_p$. By quadratic reciprocity, for $q=3$ this holds for every prime $p \equiv 23 \pmod{24}$ ($p = 23, 47, 71, \dots$), and for $q=5$ for every $p \equiv 31, 39 \pmod{40}$ ($p = 31, 71, \dots$).
3. *(Abelian collapse for $p \mid d$)* When $p \mid d$, $\{0\}$ decouples ($m_{\mathrm{Krylov}}(0)=1, a_0=1$) and $\mathbb{F}_p^\times$ splits into cyclic Cayley components with inversion symmetry $k \leftrightarrow -k$, forcing $m_{\mathrm{Krylov}}(x_0) \le \lfloor |H|/2 \rfloor + 1 \le (p+1)/2$.

*Proof.* (1) Immediate from $\phi(g_i^{(d_1)}(x)) = g_i^{(d_2)}(\phi(x))$. (2) Under the discrete Fourier transform on $\mathbb{F}_p$, $\ell_0^2(\mathbb{F}_p)$ decomposes as a direct sum of $A$-invariant subspaces indexed by the $H$-orbits on $\widehat{\mathbb{F}_p}\setminus\{0\}$. Because $A$ is real symmetric, complex conjugation maps any $H$-orbit subspace $\mathcal{V}_{H\psi}$ unitarily onto $\mathcal{V}_{-H\psi}$ while preserving every eigenvalue. When $-1 \notin H$, $H\psi$ and $-H\psi$ are disjoint for every $\psi \neq 0$, pairing all $p-1$ nontrivial eigenvalues into $\le (p-1)/2$ degenerate pairs, so $|\mathrm{spec}(A)| \le 1 + (p-1)/2 = (p+1)/2$. (3) Follows from $\lambda_k = 2\cos(2\pi k\,\mathrm{ind}(2^{-1})/|H|) + 2\cos(2\pi k\,\mathrm{ind}(2^{-1}q)/|H|) = \lambda_{|H|-k}$. $\square$

Verified across 17 primes $p \in [5, 71]$: max $d$-isomorphism Jacobi discrepancy across $3x+1, 3x-1, 3x+5, 3x-5$ is $1.025 \times 10^{-14}$ (`[C]`). At $p=31$ rooted at $x_0=1$, the apparent difference between $3x+1$ ($a_0=5, b_1^2=6, (\alpha_1,\alpha_2,\alpha_3)=(5, 1.2, 3.8)$) and $3x-1$ ($a_0=3, b_1^2=2, (3, 0.667, 4.333)$) is identically the self-loop relabeling $\mu_1(\mathcal{G}_{31}(3,-1)) \equiv \mu_{-1}(\mathcal{G}_{31}(3,+1))$ (`[P]`, `[C]`).

| Prime $p$ | $m_K(3x{+}1)$ | $m_K(5x{+}1)$ | $m_K(7x{+}1)$ | $m_K(\mathrm{Abel}_3)$ | $\gamma(3x{+}1)$ | $\gamma(5x{+}1)$ | $\gamma(\mathrm{Abel}_3)$ | $-1 \notin \langle 2,q \rangle$ / spectral note |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| $5$ | $5$ | — | $5$ | $3$ ($\le 3$) | $1.1466$ | — | $4.0000$ | $p \mid 5$ Abelian for $5x+1$ |
| $7$ | $7$ | $6$ | — | $3$ ($\le 4$) | $0.8580$ | $0.4870$ | $4.0000$ | nodal zero at $x_0{=}1$ ($q{=}5$) |
| $11$ | $11$ | $11$ | $11$ | $4$ ($\le 6$) | $1.0908$ | $1.0908$ | $3.0000$ | full non-Abelian Krylov |
| $13$ | $13$ | $13$ | $13$ | $7$ ($\le 7$) | $0.8232$ | $0.6904$ | $2.2679$ | full non-Abelian Krylov |
| $17$ | $17$ | $17$ | $17$ | $9$ ($\le 9$) | $0.7879$ | $0.9671$ | $1.8204$ | full non-Abelian Krylov |
| $23$ | **$12$** | $23$ | $23$ | $6$ ($\le 12$) | $0.8576$ | $0.9095$ | $2.6021$ | **$q=3$ ($p \equiv 23 \bmod 24$)** |
| $31$ | $31$ | **$16$** | **$16$** | $15$ ($\le 16$) | $0.6675$ | $0.7844$ | $1.0000$ | **$q=5, 7$ half-dim collapse** |
| $43$ | $43$ | $43$ | $43$ | $22$ ($\le 22$) | $0.6731$ | $0.6630$ | $0.8419$ | full non-Abelian Krylov |
| $47$ | **$24$** | $47$ | **$24$** | $12$ ($\le 24$) | $0.7445$ | $0.6494$ | $1.6673$ | **$q=3, 7$ half-dim collapse** |
| $59$ | $59$ | $59$ | $59$ | $30$ ($\le 30$) | $0.6716$ | $0.6874$ | $0.5927$ | full non-Abelian Krylov |
| $61$ | $61$ | $61$ | $61$ | $29$ ($\le 31$) | $0.6721$ | $0.6659$ | $0.2789$ | Abelian gap decays; expander holds |
| $71$ | **$36$** | **$36$** | $71$ | $18$ ($\le 36$) | $0.6940$ | $0.7447$ | $0.8806$ | **$q=3, 5$ half-dim collapse** |

### 2.2 Parity Bijection $Q_k^{(q,d)}$: Krawtchouk Collapse, Power-of-2 LSB Krylov Grades & Hahn Projections

**Theorem 2.2 (Exact Krawtchouk & LSB Power-of-2 Krylov Laws `[P]`).** *For every odd $(q,d)$ and $k \ge 1$:*
1. By Terras's bijection, the $k$-step odd-count $N_k(x) \sim \mathrm{Bin}(k, 1/2)$ has exact **Krawtchouk** Jacobi coefficients $a_n = k/2$, $b_n^2 = n(k-n+1)/4$, $m_{\mathrm{Krylov}} = k+1$ identically across all odd $(q,d)$ (verified at $k=10$ to $<10^{-12}$ `[C]`).
2. In LSB integer encoding, $Q_k^{(q,d)}$ is a 2-adic isometry satisfying $Q_k(x) \bmod 2^j = Q_j(x \bmod 2^j)$ for all $j \le k$. Since $Q_1 = \mathrm{id}$ has cycle length $L_1=1$ and lifting mod $2^j \to 2^{j+1}$ preserves or doubles every cycle length ($L_{j+1} \in \{L_j, 2L_j\}$), every cycle length $L$ of $Q_k^{(q,d)}$ is a **pure power of 2** ($L \mid 2^{k-1}$). Hence every rooted Krylov grade of $\frac{1}{2}(P_k + P_k^T)$ obeys $m_{\mathrm{Krylov}}(x_0) = \lfloor L(x_0)/2 \rfloor + 1 \in \{1\} \cup \{2^{r-1}+1\}$. Bit-reversal (MSB) breaks 2-adic compatibility, producing random-permutation cycle statistics ($O(\ln 2^k)$ cycles, $\max L \in [453, 809]$ at $k=10$).

| Map | $k{=}10$ LSB ($\#\text{cyc}/\max L/m_{K,1}$) | $k{=}10$ MSB ($\#\text{cyc}/\max L/m_{K,1}$) | Stop-time Jacobi $(a_0, b_1, a_1)$ | S-frac $(\alpha_1, \alpha_2, \alpha_3)$ | Hahn $E_{\le 3}$ (LSB / MSB / Carry) |
|---|---|---|---|---|---|
| $3x+1$ | $253 / 64 / 2$ | $17 / 691 / 4$ | $(5.946, 8.055, 39.523)$ | $(5.946, 10.913, 28.610)$ | $0.0298 / 0.00016 / 0.1473$ |
| $3x-1$ | $136 / 32 / 3$ | $8 / 488 / 245$ | $(5.929, 8.079, 43.975)$ | $(5.929, 11.009, 32.966)$ | $0.0262 / 0.00000 / 0.1732$ |
| $3x+5$ | $149 / 32 / 3$ | $7 / 453 / 227$ | $(5.977, 8.439, 47.811)$ | $(5.977, 11.917, 35.895)$ | $0.0019 / 0.00005 / 0.1465$ |
| $5x+1$ | $95 / 128 / 65$ | $5 / 793 / 397$ | $(13.012, 25.015, 152.270)$ | $(13.012, 48.093, 104.178)$ | $0.0033 / 0.00004 / 0.1684$ |
| $3x-5$ | $76 / 128 / 9$ | $8 / 809 / 405$ | $(5.923, 7.988, 39.946)$ | $(5.923, 10.773, 29.173)$ | $0.0026 / 0.00001 / 0.1784$ |

**Pillar 2 Gate-0 Refutation `[R]`:** Discrete Hahn $Q_n(x;0,0,2^k-1)$ projections (discrete Legendre/Gram basis) yield pure white noise for MSB parity bijections ($E_{\le 3} \le 1.6\times 10^{-4}$), a weak sign-flipping 2-adic low-bit slope for LSB ($r_1 = +0.086$ for $3x+1$ vs $-0.080$ for $3x-1$), and generic binary-addition linear slope for carry counts ($r_1 \in [0.350, 0.389]$, $E_{\le 3} \in [0.146, 0.178]$). Terras stopping-time Jacobi and Stieltjes S-fraction parameters of $3x+1$ remain strictly bracketed between $3x-5$ and $3x-1 / 3x+5$.

---

## 3. Pillar 3 — Discrete Toda Lattice (`dqds`/Cholesky) & Christoffel–Darboux Kernels

**Theorem 3.1 (Exact `dqds` Toda Sorting & Point-Mass Christoffel Recovery `[P]`).** *Let $J_0$ be a strictly positive definite $m \times m$ Jacobi matrix with distinct eigenvalues $\lambda_1 > \dots > \lambda_m > 0$ associated to a discrete measure $\mu = \sum_{i=1}^m w_i \delta_{y_i}$.*
1. *(Isospectral sorting)* Under Rutishauser's squared-variable Cholesky / `dqds` map $q_0 = a_0$, $e_i = b_i^2/q_{i-1}$, $q_i = a_i - e_i$, $a_i^{(t+1)} = q_i + e_{i+1}$, $(b_i^{(t+1)})^2 = q_i e_i$, we have $J_{t+1} = L_t^{-1} J_t L_t$ (preserving $\mathrm{tr}(J_t)$, $\mathrm{tr}(J_t^2)$, $\det(J_t)$, and all $\lambda_j$ identically), and $J_t \to \mathrm{diag}(\lambda_1, \dots, \lambda_m)$ with $b_i^{(t)} = O((\lambda_{i+1}/\lambda_i)^{t/2})$.
2. *(Christoffel–Darboux recovery)* For all $n \le m$, $K_n(x,x) = \sum_{j=0}^{n-1}\hat{p}_j(x)^2 = b_n(\hat{p}_n'(x)\hat{p}_{n-1}(x)-\hat{p}_{n-1}'(x)\hat{p}_n(x))$, and at full degree $n=m$ the Christoffel function recovers every discrete mass exactly: $\lambda_m(y_i) = K_m(y_i,y_i)^{-1} = w_i$.

Across all 35 Schreier and stopping-time Toda runs (`[C]`), isospectrality holds to $\max |\Delta \lambda_j| \le 1.67\times 10^{-16}$, trace invariance to $\le 10^{-13}$, Frobenius invariance to $\le 6.72\times 10^{-19}$, confluent Christoffel–Darboux identity to $\le 1.74\times 10^{-19}$, and exact full-degree point-mass recovery $\lambda_K(y_i) = 1/K$ to $4.47\times 10^{-19}$ ($3x+1$ orbit of $7$, $K=6$) and $1.31\times 10^{-18}$ ($3x-1$ cycle of $17$, $K=7$).

| Measure / Domain | Map | $m_K$ | $\tau_{\mathrm{Toda}}$ ($b < 10^{-8}$) | $\lambda_1/\lambda_2$ | $\rho_{\max} = \max \lambda_{i+1}/\lambda_i$ | Christoffel / Error Cert |
|---|---|---:|---:|---:|---:|---|
| Schreier $\mathcal{G}_{11}(q,d)$, $x_0{=}1$ | $3x{+}1$ / $3x{-}1$ / $5x{+}1$ | $11$ / $11$ / $11$ | $874$ / $774$ / $691$ | $1.045$ / $1.045$ / $1.045$ | $0.9572$ / $0.9572$ / $0.9572$ | eig $\le 9.1{\times}10^{-18}$ |
| Schreier $\mathcal{G}_{23}(q,d)$, $x_0{=}1$ | $3x{+}1$ / $3x{-}1$ / $5x{+}1$ / $\mathrm{Abel}_3$ | $12$ / $11$ / $23$ / $6$ | $1778$ / $984$ / $4128$ / $882$ | $1.152$ / $1.152$ / $1.007$ / $1.352$ | $0.9801$ / $0.9625$ / $0.9931$ / $0.9625$ | CD err $\le 6.6{\times}10^{-20}$ |
| Schreier $\mathcal{G}_{31}(q,d)$, $x_0{=}1$ | $3x{+}1$ / $3x{-}1$ / $5x{+}1$ / $\mathrm{Abel}_3$ | $31$ / $31$ / $16$ / $15$ | $9247$ / $7948$ / $900$ / $2124$ | $1.026$ / $1.026$ / $1.063$ / $1.078$ | $0.9969$ / $0.9969$ / $0.9618$ / $0.9848$ | CD err $\le 5.2{\times}10^{-20}$ |
| Terras stop-time ($m{=}8$) | $3x+1$ | $8$ | $244$ | $1.3296$ | $0.8353$ | $\lambda_4(\bar{x},30)=(0.667, 0.066)$ |
| Terras stop-time ($m{=}8$) | $3x{-}5$ / $3x{-}1$ / $3x{+}5$ | $8$ | $339$ / $345$ / $568$ | $1.136$ / $1.134$ / $1.075$ | $0.881$ / $0.882$ / $0.930$ | $\lambda_4(\bar{x}) \in [0.675, 0.803]$ |
| Terras stop-time ($m{=}8$) | $5x+1$ | $8$ | $206$ | $1.3553$ | $0.7913$ | $\lambda_4(\bar{x},30)=(0.788, 0.229)$ |

On empirical Syracuse orbit log-height measures ($y_i = \log x_i + 1$, starting from $x_0 = 27$ for up to $40$ distinct odd states, `CD_err <= 1.74e-19` `[C]`):

| Orbit Start $x_0=27$ | $K$ | $y_{\min}$ | $\bar{y}$ | $y_{\max}$ | $\lambda_3(y_{\min})$ | $\lambda_3(\bar{y})$ | $\lambda_3(y_{\max})$ | Regime |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $3x+1$ | $40$ | $4.1355$ | $6.4625$ | $9.0317$ | $0.1112$ | $0.5552$ | $0.0843$ | high-excursion transient |
| $3x-1$ | $3$ | $2.6094$ | $3.2837$ | $4.2958$ | $0.3333$ | $0.1267$ | $0.3333$ | enters $\{5,7\}$ ($1/K$ exact) |
| $3x+5$ | $13$ | $3.3979$ | $4.9295$ | $6.1985$ | $0.1474$ | $0.4059$ | $0.2026$ | intermediate excursion |
| $5x+1$ | $3$ | $3.8332$ | $4.2968$ | $4.7612$ | $0.3333$ | $0.3333$ | $0.3333$ | lies on $\{17,43,27\}$ ($1/K$ exact) |
| $3x-5$ | $6$ | $1.0000$ | $3.4623$ | $4.2958$ | $0.1667$ | $0.2088$ | $0.2702$ | short transient to $1$ |

**Pillar 3 Gate-0 Refutation `[R]`:** On Schreier Laplacians, $\tau_{\mathrm{Toda}}$ tracks $\rho_{\max}$ alone (invariant under $d$-isomorphism up to nodal zeros of $x_0$, and dropping $10\times$ whenever $-1 \notin \langle 2,q\rangle$, e.g. $5x+1$ at $p=31$ with $\tau_{\mathrm{Toda}}=900$ vs $3x+1$'s $9247$, reversing at $p=23$). On Terras stopping-time measures, $3x+1$ ($\tau_{\mathrm{Toda}}=244$, $\lambda_4(\bar{x})=0.667$, $\lambda_4(30)=0.0665$) is bracketed between $5x+1$ ($206$) and $3x-5$ ($339$, $\lambda_4(\bar{x})=0.675$, $\lambda_4(30)=0.0687$). On $x_0=27$ orbits, $\lambda_3$ reflects finite sample length $K$ and endpoint leverage (recovering exact $1/3$ when $3x-1$ and $5x+1$ hit 3-state cycles).

---

## 4. Pillar 4 — Complete Real-Cycle Orthogonal-Polynomial & Stieltjes/Toda Atlas

Exhaustive deterministic enumeration up to $x_{\min} \le 2\times 10^6$ (verified independently via visited-DFS and memoryless Floyd cycle detection; max observed $x_{\min}=16{,}099$, max $K=89$) yields **exactly 336** primitive positive $3x+d$ cycles for $|d| \le 255$ odd with $\gcd(\text{cycle}, 6|d|)=1$ ($242$ with $d>0$, $94$ with $d<0$; $328$ nontrivial $K \ge 2$ plus $8$ fixed points $d=2^v-3$) plus the $3$ cycles of $5x+1$ ($339$ total, $331$ nontrivial) `[C]`. Extending to $|d| \le 295$ odd yields **409** primitive $3x+d$ cycles + $3$ cycles of $5x+1$ ($412$ total, **$404$ nontrivial**). Both atlases are benchmarked against $5\times$ matched $(K, S)$ primitive rational bridges ($1{,}655$ and $2{,}020$ bridges, exact cycle closure certified to $<10^{-12}$, canonical minimum-aligned) `[C]`.

### 4.1 Exact Cycle Meixner Identities

**Theorem 4.1 (Exact Cycle Meixner-1 and Meixner-2 Identities `[P]`).** *For any positive cycle $C = (x_0, \dots, x_{K-1})$ of $T_{q,d}$ with valuation sum $S = \sum_{i=0}^{K-1} v_i$ and mean $\bar{v} = S/K$:*
$$\langle M_1(\cdot; 1, 1/2) \rangle_C = 2 - \frac{S}{K} = (2 - \log_2 q) - \frac{1}{K}\sum_{i=0}^{K-1}\log_2\!\left(1 + \frac{d}{q x_i}\right), \qquad \langle M_2(\cdot; 1, 1/2) \rangle_C = \frac{1}{2}\mathrm{Var}_C(v) + M_2(\bar{v}-1; 1, 1/2).$$
*Proof.* Direct substitution of $M_1(v-1) = 2-v$ and $M_2(v-1) = \frac{1}{2}(v-1)^2 - \frac{5}{2}(v-1) + 1$ together with the exact cycle product $\prod_{i=0}^{K-1}(q + d/x_i) = 2^S$. $\square$

*Immediate Corollaries `[P]`*: (i) Any nontrivial positive cycle of $3x+1$ with floor $F$ is pinned to $\langle M_1 \rangle_C \in (2-\log_2 3 - (3F\ln 2)^{-1},\, 2-\log_2 3) \approx 0.4150375$, strictly bounded away from the $\mathrm{Geom}(1/2)$ equilibrium $0$; (ii) every positive $3x+d$ cycle lies below $2-\log_2 3$ for $d>0$ and above $2-\log_2 3$ for $d<0$, while every $5x+1$ cycle obeys $\langle M_1 \rangle_C < 2-\log_2 5 \approx -0.3219$; (iii) at fixed $(K,S)$, $\langle M_1 \rangle$ is identical between real cycles and bridges, and $\langle M_2 \rangle$ reduces to valuation variance. Certified across all $412$ cycles with max error $1.08\times 10^{-19}$ ($M_1$) and $4.34\times 10^{-19}$ ($M_2$) `[C]`.

| Canonical Cycle | $(K, S)$ | $S/K$ | $\langle M_1 \rangle_C$ | $\langle M_2 \rangle_C$ | $\langle M_3 \rangle_C$ | $\langle M_1 \rangle_C - (2-\log_2 q)$ |
|---|---:|---:|---:|---:|---:|---:|
| $3x+1$ ($\min 1$) | $(1, 2)$ | $2.000$ | $0.00000$ | $-1.00000$ | $-2.00000$ | $-0.41504$ ($d>0$) |
| $3x-1$ ($\min 1 / 5 / 17$) | $(1,1)/(2,3)/(7,11)$ | $1.00 / 1.50 / 1.57$ | $+1.00 / +0.50 / +0.429$ | $+1.00 / 0.00 / +0.286$ | $+1.00 / -0.50 / +0.429$ | $+0.585 / +0.085 / +0.014$ ($d<0$) |
| $3x+5$ ($\min 19 / 23 / 187$) | $(3,5)/(3,5)/(17,27)$ | $1.67 / 1.67 / 1.59$ | $+0.333 / +0.333 / +0.412$ | $0.00 / -0.333 / +0.235$ | $0.00 / -1.00 / +0.235$ | $-0.082 / -0.082 / -0.003$ ($d>0$) |
| $5x+1$ ($\min 1 / 13 / 17$) | $(2,5)/(3,7)/(3,7)$ | $2.50 / 2.33 / 2.33$ | $-0.500 / -0.333 / -0.333$ | $-0.50 / +0.333 / -1.00$ | $+0.50 / +1.667 / -1.00$ | $-0.178 / -0.011 / -0.011$ ($d>0$) |

### 4.2 Real Cycles vs $5\times$ Matched $(K,S)$ Rational Bridges & Anti-Artifact Stratification

Every nontrivial cycle ($331/331$ for $|d|\le 255$; $404/404$ for $|d|\le 295$) exhibits $100\%$ Stieltjes S-fraction positivity ($\alpha_k > 0$) on both normalized log-height $y_i = \log(x_i/x_{\min})+1$ and valuation measures, and $100\%$ full Krylov grade ($\min(K,10)$) on $y_i$ `[C]`.

| Observable (Real vs $5\times$ Matched $(K,S)$ Bridges) | $|d|{\le}255$ Real / Bridge ($N_c$) | Welch $z$ / Paired $z$ ($|d|{\le}255$) | $|d|{\le}295$ Welch $z$ / Paired $z$ ($N_c$) | Verdict |
|---|---:|---:|---:|---|
| $\langle M_2 \rangle$ Meixner-2 | $+0.0160$ / $-0.0120$ ($331$) | $+0.69$ / $+0.86$ | $+1.41$ / $+1.93$ ($404$) | Null `[R]` |
| $\langle M_3 \rangle$ Meixner-3 | $+0.0147$ / $+0.0064$ ($331$) | $+0.19$ / $+0.21$ | $+0.68$ / $+0.75$ ($404$) | Null `[R]` |
| $\langle M_4 \rangle$ Meixner-4 | $-0.0529$ / $+0.0054$ ($331$) | $-0.90$ / $-1.02$ | $-0.54$ / $-0.60$ ($404$) | Null `[R]` |
| $r_v / K$ (valuation Krylov grade) | $+0.3972$ / $+0.3956$ ($331$) | $+0.11$ / $+0.42$ | $+0.18$ / $+0.64$ ($404$) | Null `[R]` |
| $\alpha_2$ (log-$x$ S-fraction) | $+0.2732$ / $+0.2650$ ($331$) | $+0.71$ / $+1.10$ | $+1.08$ / $+1.70$ ($404$) | Null `[R]` |
| $\tau_{\mathrm{Toda}}$ (log-$x$, $m{\le}10$) | $837.8$ / $894.5$ ($331$) | $-0.80$ / $-0.92$ | $-0.86$ / $-0.99$ ($404$) | Null `[R]` |
| $\lambda_1/\lambda_2$ (log-$x$ Toda ratio) | $1.1982$ / $1.1886$ ($331$) | $+0.36$ / $+0.80$ | $-0.003$ / $-0.007$ ($404$) | Null `[R]` |
| $\mathrm{CS}_2$ (Christoffel $n{=}2$ skew) | $-0.1168$ / $-0.0926$ ($331$) | $-1.72$ / $-2.03$ | $-2.27$ / $-2.81$ ($404$) | Kick artifact `[R]` |
| Hahn $E_{\le 3}$ (log-$x$ cyclic order) | $0.7591$ / $0.7283$ ($294$) | $+2.48$ / $+3.13$ | $+2.59$ / $+3.35$ ($367$) | Kick artifact `[R]` |
| Hahn $E_{\le 3}$ (rank permutation $\pi_C$) | $0.7237$ / $0.7004$ ($294$) | $+1.77$ / $+2.23$ | $+2.04$ / $+2.63$ ($367$) | Kick artifact `[R]` |

**Anti-Artifact Falsification `[R]`:** The aggregate $+3.13\sigma$ ($+3.35\sigma$) excess in Hahn $E_{\le 3}$ and $-2.03\sigma$ ($-2.81\sigma$) shift in $\mathrm{CS}_2$ are **completely refuted as a small-$x_{\min} < |d|$ additive-kick selection artifact**. Long integer cycles ($K \ge 13$) of $3x+d$ ($d>0$) with $x_{\min} < |d|$ concentrate $\delta_C = S/K - \log_2 3$ into the single minimum jump $x_0 \mapsto (3x_0+d)/2^{v_0}$, depressing $\log x_{\min}$ relative to matched bridges ($2.534$ vs $2.832$) and inducing a quadratic arch ($Q_2$) and negative $\mathrm{CS}_2$. In the **asymptotic multiplicative regime** $x_{\min} \ge |d|$ (the only regime applicable to nontrivial $3x+1$ cycles, where $x_{\min} \ge 2^{71} \gg 1$) and across all $d < 0$ cycles, both signals collapse to pure null (`[C]`):

| Stratum ($|d| \le 255$, $K \ge 4$) | $N_c$ | $\Delta(\text{Hahn } E_{\le 3})$ | Paired $z$ | $\Delta(\mathrm{CS}_2)$ | Paired $z$ | $\overline{\log x_{\min}}$ (Real vs Bridge) |
|---|---:|---:|---:|---:|---:|---:|
| $K \in [4, 6]$ | $61$ | $+0.0037$ | $+0.21$ | $-0.0157$ | $-0.62$ | $4.241$ vs $4.302$ |
| $K \in [7, 12]$ | $100$ | $-0.0066$ | $-0.37$ | $-0.0145$ | $-0.71$ | $5.725$ vs $5.763$ |
| $K \ge 13$, $x_{\min} < |d|$ (additive-kick regime) | $74$ | **$+0.0945$** | **$+4.70$** | $-0.0464$ | $-1.46$ | **$2.534$ vs $2.832$** |
| $K \ge 13$, $x_{\min} \ge |d|$ (asymptotic regime) | $59$ | $+0.0239$ | **$+1.00$** | $-0.0246$ | **$-0.99$** | **$7.071$ vs $7.071$** |
| $d < 0$ (all $K \ge 4$) | $91$ | $+0.0128$ | **$+0.72$** | $-0.0275$ | **$-1.50$** | $7.263$ vs $7.275$ |

---

## 5. Gate-0 Synthesis & Structural Obstruction Verdict

| Pillar | Exact Algebraic / Spectral Law Proved `[P]` | Gate-0 Separation ($3x+1$ vs Controls / Bridges) |
|---|---|---|
| 1. Meixner & Charlier | Capped $(q,d)$-invariance; lift law $(1-\Delta_k)2^{-(k-1)}$; 2-adic rank-1 collapse $C^\infty = E_{00}$ | **FAIL (`[R]`):** $3x+1$ bracketed by $3x-5$ and $3x-1/3x+5$ |
| 2. Favard–Lanczos & Hahn | Schreier $d$-isomorphism; $-1 \notin \langle 2,q\rangle \Rightarrow m_K \le (p+1)/2$; Krawtchouk & $2^r$ LSB laws | **FAIL (`[R]`):** $d$ invisible mod $p$; $Q_k$ MSB Hahn $E_{\le 3} \le 1.6{\times}10^{-4}$ |
| 3. Toda & Christoffel | Exact `dqds` isospectrality ($\le 1.7{\times}10^{-16}$); confluent CD ($\le 1.7{\times}10^{-19}$); $\lambda_K(y_i)=1/K$ | **FAIL (`[R]`):** $\tau_{\mathrm{Toda}}$ tracks $\rho_{\max}$ only; $3x+1$ matches $3x-5$ |
| 4. Real-Cycle Atlas | Exact Cycle Meixner-1 & Meixner-2 identities ($\le 4.3{\times}10^{-19}$); $100\%$ Stieltjes positivity | **FAIL (`[R]`):** All 12 metrics null in asymptotic $x_{\min} \ge |d|$ ($|z| \le 1.00$) |

**Methodological Certification (`[C]`):** Four modular C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` executed deterministically under `240 MB` virtual memory and `12 s` per-binary timeout in `2.75 s` total with `0` warnings and `0` assertion failures. Every Lanczos decomposition satisfies residual $\le 10^{-17}$ and exact `__int128` Hankel consistency; every Toda evolution preserves eigenvalues to $\le 1.67\times 10^{-16}$; every matched rational bridge satisfies exact affine cycle closure to $< 10^{-12}$.

**Structural Equivalence & Obstruction Diagnosis (`[P]`/`[R]`/`[H]`):** Discrete orthogonal polynomials of the Askey scheme (Meixner, Charlier, Krawtchouk, Hahn), Favard–Lanczos Jacobi matrices, Stieltjes S-fractions, Christoffel–Darboux kernels, and discrete Toda isospectral flows are **purely measure-theoretic and local (2-adic or mod-$p$) functionals**. Three exact collapse theorems explain their universal Gate-0 blindness:
1. *(2-adic local universality `[P]`)* On $\mathbb{Z}_2^\times$, every odd affine map $(q,d)$ pushes Haar measure onto the same i.i.d. $\mathrm{Geom}(1/2)$ valuation process and the same $\mathrm{Bin}(k,1/2)$ parity-count measure, collapsing Meixner and Krawtchouk expansions identically and relegating all $(q,d)$-dependence to $O(k^n 2^{-k})$ lift-boundary terms.
2. *(Mod-$p$ $d$-invariance `[P]`)* For every odd prime $p \nmid 2qd$, the scaling isomorphism $\mathcal{G}_p(q,d) \cong \mathcal{G}_p(q,1)$ erases $d$ from every Schreier Jacobi matrix, S-fraction, and Toda spectrum, while $-1 \notin \langle 2, q \rangle$ controls half-dimension Krylov collapse purely by quadratic reciprocity.
3. *(Asymptotic cycle neutrality `[R]`)* Once integer cycles enter the multiplicative regime $x_{\min} \ge |d|$, neither higher Meixner cumulants, valuation Krylov grades, log-height S-fractions, Toda sorting times, Christoffel skewness, nor Hahn cyclic-order spectra distinguish integer cycles from matched $(K,S)$ rational bridges ($|z| \le 1.00$).

Any framework capable of separating $3x+1$ from cycling affine maps must therefore couple **global Archimedean integrality** ($x_i \in \mathbb{Z}_{>0}$, divisibility $(2^S - 3^K) \mid N(v)$) with **simultaneous 2-adic/3-adic Diophantine approximation** (`[H]`), rather than extracting orthogonal-polynomial moments, continued fractions, or isospectral flows from local orbit measures.

---

# Continent 342 — Partition Algebra $P_k(n)$, Diagram Algebras ($R_n, B_k, TL_k$), Exact Jones–Wenzl Idempotents, and Schur–Weyl Duality on Collatz Operators

**Status:** Wave 169A-B (Elimination Filter Test 369; Candidate Dossier `#137`)  
**Gate-0 Verdict:** **NEGATIVE — COMPLETE STRUCTURAL COLLAPSE & NULL SEPARATION** `[P]` `[C]` `[R]`  
**Verification:** 4 self-checking C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`), executed under `ulimit -v 240000` (240 MB) and `timeout 12s`, `0` warnings, `0` failed assertions, `EXIT 0` in `2.490s` total (`0 LOC` Lean).

---

## 1. Executive Synthesis & Gate-0 Verdict

We test whether representation-theoretic diagram algebras—the Jones–Martin Partition Algebra $P_k(n) \cong \mathrm{End}_{S_n}(V^{\otimes k})$, the Rook Monoid $R_n$ (symmetric inverse semigroup) with Heilmann–Lieb rook polynomials, Temperley–Lieb $TL_k(\delta)$ and Brauer $B_k(\delta)$ algebras with exact Jones–Wenzl idempotents $p_k$, and classical Schur–Weyl duality $GL_d \leftrightarrow S_k$—separate `3x+1` from cycling affine Syracuse maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`) or distinguish genuine positive integer cycles from matched $(K,S)$ rational bridges.

Every candidate invariant across all four pillars fails Gate-0 by either an **exact algebraic collapse theorem** or an **explicit arithmetic counterexample / null statistical test** `[P]` `[C]` `[R]`:

1. **Partition Algebra $P_2(n)$ ($B_4=15$) & $P_3(n)$ ($B_6=203$):**
   - Schreier adjacency matrices $A_p(q,d)$ ($p \nmid 2d$) and $2$-adic Syracuse Markov kernels $P_k^{(q,d)}$ are conjugate across $d$ inside $S_n$ (Theorem 1A), forcing all $P_m(n)$ twirls ($m \ge 1$) to be identically $d$-independent (`max_diff = 0.00e+00` for $p \in \{7,11,13,17,23,29,31\}$) `[P]` `[C]`.
   - Parity-vector permutations $Q_k^{(q,d)} = Q_k^{(q,1)} M_{d^{-1}}$ break conjugacy via a right-coset shift (Theorem 1B), giving `3x+1` fixed points ($c_1(Q_8)=14, c_2(Q_8)=17$) versus $c_1=0$ on the four controls; **Gate-0 Refutation:** the explicit cycling maps `3x+17` ($K=2$), `3x+65` ($K=12$), and `3x+257` ($3$ primitive cycles, including $K=16, x_{\min}=1$) match `3x+1` identically on $Q_4, Q_6, Q_8$ (`max_d2 = max_d3 = 0.0e+00`) `[P]` `[R]`.
2. **Rook Monoid $R_n$, Munn–Solomon Traces, & Exact Rook Polynomials:**
   - Each valuation stratum $R_m^{(q,d)}$ on $[1,N]_{\text{odd}}$ is an exact partial bijection in $R_n$, giving $T_{\le N} = \sum_{m \ge 1} R_m \in \mathbb{Z}[R_n]$ `[P]` `[C]`.
   - **Theorem 2B:** For all primes $p \nmid 2q(q-1)$ and **all** odd $d$ (even $p \mid d$), $r_{A_p(q,d)}(t) = (1+t)\bigl(r_{C_{2L}}(t)\bigr)^{(p-1)/L}$ ($L = \mathrm{ord}_p(q)$), verified with `0` integer error against exact bitmask DP `[P]` `[C]`.
   - **Theorem 2A:** Munn–Solomon symmetric-subset and exterior traces of $T_{\le N}$ satisfy $\sum_r \mathrm{tr}(\Phi_{(r)}(T_{\le N})) t^r = \prod_j (1 + t^{\ell_j})$ and $\det(I - t T_{\le N}) = \prod_j (1 - t^{\ell_j})$, encoding solely cycles already contained in $[1,N]$ `[P]` `[C]`.
   - Sturm-certified Heilmann–Lieb rook-root spread of $T_{\le 31} \vee T_{\le 31}^2$ brackets `3x+1` (`5.4256`) strictly between `3x+5` (`3.3104`) and `3x-1`/`5x+1`/`3x-5` (`8.1074–9.2001`) `[R]`.
3. **Temperley–Lieb $TL_k(\delta)$, Brauer $B_k(\delta)$, & Exact Jones–Wenzl Projectors $p_k$:**
   - Exact rational ($\delta=2,3$, $k \le 6$, $\dim=132$) and exact quadratic-field ($\delta=\sqrt{2} \in \mathbb{Q}(\sqrt{2})$, $\delta=\phi \in \mathbb{Q}(\sqrt{5})$) Jones–Wenzl idempotents $p_k$ are certified with `0` exact algebraic error ($p_k^2=p_k$, $e_i p_k=p_k e_i=0$, $\mathrm{tr}_q(p_k)=\Delta_k(\delta)$), including exact negligible root-of-unity degeneracies $\mathrm{tr}_q(p_3)=0$ at $\delta=\sqrt{2}$ and $\mathrm{tr}_q(p_4)=0$ at $\delta=\phi$ `[P]` `[C]`.
   - Apparent small-seed separation ($x \le 1023$: `B4_ts = 0.027` for `3x+1` vs `0.609–1.712`) is an attractor-trapping artifact (`1 -> 1` has $v_2=2$ vs $v_2=1$) that vanishes completely on $4096$ Haar-random 56-bit odd seeds (Theorem 3B) `[P]` `[R]`.
4. **Classical Schur–Weyl Duality ($GL_4 \leftrightarrow S_4, S_5$) & Real-Cycle Atlas (`339` canonical / `570` extended):**
   - Exact Frobenius central idempotents $e_\lambda \in \mathbb{Q}[S_k]$ ($k=3,4,5$) and the Weyl height cutoff $E_{(1^5)} \equiv 0$ on $(\mathbb{R}^4)^{\otimes 5}$ (`max|E(1^5)| = 1.48e-17`) are certified `[P]` `[C]`.
   - Across `294` canonical ($|d|\le 255$, $K\ge 4$) and `523` extended ($|d|\le 319$, $K\ge 4$) primitive positive real cycles versus `5x` matched $(K,S)$ uniform rational bridges (`1,470` / `2,615` bridges), **all 9 diagram-algebra and Schur–Weyl invariants are statistically null** (`max |Welch z| = 1.399` canonical, `0.734` extended) `[C]` `[R]`.

---

## 2. Pillar 1 — Partition Algebra $P_2(n)$ & $P_3(n)$ Centralizer Decomposition

By Jones–Martin Partition-Algebra Schur–Weyl duality, $\mathrm{End}_{S_n}((\mathbb{C}^n)^{\otimes k}) \cong P_k(n)$ has dimension $B_{2k}$ ($B_4=15, B_6=203$) and Frobenius-orthogonal orbit basis $\{L_\pi : \pi \in \Pi_{2k}\}$ with $\langle L_\pi, L_\tau \rangle = \delta_{\pi\tau} (n)_{b(\pi)}$. For any operator $M$ on $\mathbb{C}^n$, its exact $S_n$-twirl $\mathcal{R}_{S_n}(M^{\otimes k}) = \sum_{\pi \in \Pi_{2k}} c_\pi L_\pi$ is computed by partition-lattice Möbius inversion over diagram contractions $\langle M^{\otimes k}, D_\tau \rangle$:
$$c_\pi(M^{\otimes k}) = \frac{1}{(n)_{b(\pi)}} \sum_{\tau \ge \pi} \mu(\pi,\tau)\,\langle M^{\otimes k}, D_\tau \rangle, \qquad \|\mathcal{R}_{S_n}(M^{\otimes k})\|_F^2 = \sum_{\pi \in \Pi_{2k}} c_\pi^2 (n)_{b(\pi)}.$$
For $k=2$ ($n \ge 4$), $V^{\otimes 2} \cong 2 S^{(n)} \oplus 3 S^{(n-1,1)} \oplus S^{(n-2,2)} \oplus S^{(n-2,1,1)}$, giving the exact Wedderburn decomposition $P_2(n) \cong M_2(\mathbb{C}) \oplus M_3(\mathbb{C}) \oplus M_1(\mathbb{C}) \oplus M_1(\mathbb{C})$ ($2^2+3^2+1^2+1^2 = 15$). Explicit orthonormal intertwiners $u_1,u_2$ (for $(n)$), $J_1,J_2,J_3$ (for $(n-1,1)$), $v_{\mathrm{sym}}$ (for $(n-2,2)$), and $v_{\mathrm{alt}}$ (for $(n-2,1,1)$) certify all $15 \times 15 = 225$ diagram products and exact Parseval identities at $n \in \{5,8,16,32\}$ (`max_rel_err <= 3.24e-16`, Parseval `<= 7.11e-16`) `[C]`.

**Theorem 1A (Exact $d$-Invariance of Schreier & $2$-Adic Markov $P_m(n)$ Twirls) `[P]`.**  
*For any prime $p \nmid 2d$, let $S_d \in S_p$ be the scaling permutation $x \mapsto dx \bmod p$. Then $S_d(x/2) = (S_d x)/2$ and $S_d((qx+1)/2) = (q S_d x + d)/2$, so $A_p(q,d) = S_d A_p(q,1) S_d^{-1}$. Likewise, multiplication $M_d$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ conjugates the $2$-adic Syracuse Markov operator $P_k^{(q,1)}$ to $P_k^{(q,d)}$. Because $\mathcal{R}_{S_n}$ is $S_n$-conjugation invariant, all $P_m(n)$ coordinates and Wedderburn block norms of $A_p(q,d)$ ($p \nmid 2d$) and $P_k^{(q,d)}$ are strictly independent of $d$ for every $m \ge 1$.*

*Proof sketch:* For any $M \in \mathrm{End}(V)$ and $\sigma \in S_n$, $\mathcal{R}_{S_n}((\sigma M \sigma^{-1})^{\otimes m}) = \frac{1}{n!}\sum_{\tau \in S_n} (\tau\sigma)^{\otimes m} M^{\otimes m} ((\tau\sigma)^{-1})^{\otimes m} = \mathcal{R}_{S_n}(M^{\otimes m})$ by right-invariance of the Haar sum on $S_n$. For $p \mid d$, $A_p(q,d)$ degenerates to the homogeneous map $x \mapsto qx/2$ with fixed point $0$ (verified at $p=5$: `3x+5` and `3x-5` shift `||R(A^2)||_F` from `4.568005` to `4.885352`), whereas for every prime $p \in \{7,11,13,17,23,29,31\}$ all four $q=3$ maps match to `0.00e+00` across all $15$ $P_2(p)$ and $203$ $P_3(p)$ orbit coefficients `[P]` `[C]`.

**Theorem 1B (Coset Breaking, Short-Cycle Sufficiency, & Mod-$2^k$ Collapse of $Q_k^{(q,d)}$) `[P]`.**  
*Let $Q_k^{(q,d)}$ be the Lagarias–Bernstein parity-vector bijection on $n=2^{k-1}$ odd residues mod $2^k$. Because $d$ is odd, $dx \equiv x \pmod 2$ preserves all parity bits, so $Q_k^{(q,d)} = Q_k^{(q,1)} \circ M_{d^{-1}}$ is a right-coset shift rather than a conjugation. Moreover:*
1. *For any permutation $\sigma \in S_n$, each connected component of a $k$-edge diagram $D_\pi$ constrains a cycle-length gcd $g \le k$, so $\mathcal{R}_{S_n}(M_\sigma^{\otimes m}) \in P_m(n)$ is uniquely determined by $(n, c_1(\sigma), \dots, c_m(\sigma))$.*
2. *For $q=3$ and $d \equiv 3 \pmod 4$ (`3x-1`, `3x-5`), $Q_3^{(3,d)}$ is the single $4$-cycle $(1 \to 7 \to 5 \to 3 \to 1)$ mod $8$, forcing $4 \mid \ell$ for every cycle of $Q_k^{(3,d)}$ ($k \ge 3$) and hence $c_1 = c_2 = c_3 = 0$ identically.*
3. *For $q=5, d=1$ (`5x+1`), fixed points mod $4$ require $(5-1)x \equiv -(1+1) \pmod 4$, which has no solution, forcing $c_1(Q_k^{(5,1)}) = 0$ for all $k \ge 2$.*
4. *Since $Q_k^{(q,d)}$ depends only on $d \bmod 2^k$, every $d \equiv 1 \pmod{2^k}$ has identically equal $P_m(2^{k-1})$ twirls to `3x+1` for all $m \ge 1$.*

*Proof sketch (1):* In $\langle M_\sigma^{\otimes m}, D_\pi \rangle = \sum_{x \in [n]^{b(\pi)}} \prod_{r=1}^m \mathbf{1}[x_{\mathrm{blk}(r')} = \sigma(x_{\mathrm{blk}(r)})]$, fixing the root value $x_0$ of any connected component $C$ of the $m$-edge multigraph forces $\sigma^w(x_0) = x_0$ for every fundamental cycle of net algebraic winding $w$ in $C$. Since $|w| \le m$, the valid root count is $n$ if all $w=0$ and $\mathrm{fix}(\sigma^g) = \sum_{\ell \mid g} \ell c_\ell(\sigma)$ where $g = \gcd_C |w| \le m$. Taking the product over components depends solely on $(n, c_1(\sigma), \dots, c_m(\sigma))$ `[P]`.

| Operator / Scale | Map | $c_1,c_2,c_3$ (or $\mathrm{tr}_1,\mathrm{tr}_2$) | $\|(n)\|$ | $\|(n-1,1)\|$ | $\|(n-2,2)\|$ | $\|(n-2,1,1)\|$ | $\|\mathcal{R}(M^{\otimes 2})\|_F$ | $\|\mathcal{R}(M^{\otimes 3})\|_F$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $Q_6$ ($n=32$) | `3x+1` | `6, 7, 0` | `1.41421` | `1.55543` | `0.74278` | `0.13912` | `2.233928` | `4.128632` |
| $Q_6$ ($n=32$) | `3x-1`, `3x-5` | `0, 0, 0` | `1.41421` | `0.31109` | `0.00000` | `0.04637` | `1.448767` | `2.309915` |
| $Q_6$ ($n=32$) | `3x+5`, `5x+1` | `0, 4, 0` | `1.41421` | `0.31109` | `0.18570` | `0.13912` | `1.466496` | `2.377224` |
| $Q_8$ ($n=128$) | `3x+1` | `14, 17, 0` | `1.41421` | `1.99803` | `1.05095` | `0.68196` | `2.749853` | `5.423128` |
| $Q_8$ ($n=128$) | `3x+257` | `14, 17, 0` | `1.41421` | `1.99803` | `1.05095` | `0.68196` | `2.749853` | `5.423128` |
| $Q_8$ ($n=128$) | `3x-1`, `3x-5` | `0, 0, 0` | `1.41421` | `0.15369` | `0.00000` | `0.01118` | `1.422585` | `2.253773` |
| $Q_8$ ($n=128$) | `3x+5` | `0, 6, 0` | `1.41421` | `0.15369` | `0.06708` | `0.05590` | `1.425218` | `2.263774` |
| $Q_8$ ($n=128$) | `5x+1` | `0, 8, 0` | `1.41421` | `0.15369` | `0.08944` | `0.07826` | `1.427497` | `2.272405` |
| $A_{13}$ ($p=13$) | `3x+1,-1,+5,-5` | `d2=0, d3=0` | `4.47214` | `0.05249` | `0.22552` | `0.00000` | `4.478126` | `10.807973` |
| $A_{13}$ ($p=13$) | `5x+1` | `d2=0, d3=7.0e-3` | `4.47214` | `0.05249` | `0.22552` | `0.00000` | `4.478126` | `10.815971` |
| $A_{31}$ ($p=31$) | all 5 maps | `d2=0, d3=0` | `4.47214` | `0.01259` | `0.09269` | `0.00000` | `4.473114` | `10.776429` |
| $T_{\le 255}$ ($n=128$) | `3x+1` | `1, 1` | `1.07280` | `0.03474` | `0.00959` | `0.00079` | `1.073409` | `1.548667` |
| $T_{\le 255}$ ($n=128$) | `3x-1` | `1, 3` | `1.08710` | `0.04262` | `0.00174` | `0.01197` | `1.088006` | `1.576974` |
| $T_{\le 255}$ ($n=128$) | `3x+5` | `2, 2` | `1.07282` | `0.16431` | `0.00727` | `0.00114` | `1.085354` | `1.571858` |
| $T_{\le 255}$ ($n=128$) | `5x+1` | `0, 2` | `0.77140` | `0.07826` | `0.01042` | `0.00576` | `0.775453` | `1.014875` |
| $T_{\le 255}$ ($n=128$) | `3x-5` | `1, 3` | `1.07280` | `0.03428` | `0.00186` | `0.01223` | `1.073422` | `1.548708` |

**Refutation 1 (`Q_k` & $T_{\le N}$ Gate-0 Collapse) `[R]`.** Explicit cycling maps `3x+17` ($2$ primitive cycles, $K=2, x_{\min}=1$), `3x+65` ($K=12, x_{\min}=19$), and `3x+257` ($3$ primitive cycles, $K=16, x_{\min}=1$) match `3x+1` identically on $Q_4, Q_6, Q_8$ (`max_d2 = max_d3 = 0.0e+00` at $k=8$). On $T_{\le N}$, $P_k(n)$ only detects cycles of length $\le k$ already inside $[1,N]$; any longer cycle is invisible at fixed $k$.

---

## 3. Pillar 2 — Rook Monoid $R_n$, Munn–Solomon Traces, & Exact Rook Polynomials

On $[1,N]_{\text{odd}}$ ($n=(N+1)/2$), each fixed-valuation stratum $R_m^{(q,d)}(x) = (qx+d)/2^m$ (restricted to $v_2(qx+d)=m$ and $1 \le y \le N$) is strictly increasing in $x$, hence injective: $R_m^{(q,d)} \in R_n = \mathcal{I}_n$ (at most one `1` per row and per column). Although $T_{\le N}^{(q,d)} \in \mathcal{PT}_n$ is not injective across strata, it is an exact disjoint-domain sum of rook matrices $T_{\le N}^{(q,d)} = \sum_{m \ge 1} R_m^{(q,d)} \in \mathbb{Z}[R_n]$ (verified exhaustively for $n \le 128$) `[P]` `[C]`.

**Theorem 2A (Drazin Core & Munn–Solomon Trace Generating Functions) `[P]`.**  
*Let $T_{\le N}$ have periodic orbits of lengths $\ell_1,\dots,\ell_c$ inside $[1,N]$. Its Drazin index $d_D(T_{\le N}) = \min\{t : \mathrm{rank}(T_{\le N}^{t+1})=\mathrm{rank}(T_{\le N}^t)\}$ equals the longest transient inside $[1,N]$; its limiting core restriction $T_{\le N}|_{\mathrm{core}} \in R_n$ generates the cyclic Green's $\mathcal{H}$-class maximal subgroup of order $|\mathcal{H}| = \mathrm{lcm}(\ell_1,\dots,\ell_c)$. Since an $r$-subset $S \subseteq [n]$ satisfies $T_{\le N}(S)=S$ bijectively iff $S$ is a union of complete cycles, the Munn–Solomon $\mathbb{C}[R_n]$ traces for $\lambda=(r)$ and $\lambda=(1^r)$ satisfy:*
$$\sum_{r=0}^n \mathrm{tr}\bigl(\Phi_{(r)}(T_{\le N})\bigr)\,t^r = \prod_{j=1}^c (1 + t^{\ell_j}), \qquad \sum_{r=0}^n (-1)^r \mathrm{tr}\bigl(\Lambda^r T_{\le N}\bigr)\,t^r = \det(I - t\,T_{\le N}) = \prod_{j=1}^c (1 - t^{\ell_j}).$$
*Certified by brute-force subset enumeration for $r \le 3$ at $N=63$ (`0` discrepancies across all 5 maps) `[C]`.*

**Theorem 2B (Exact Lucas Factorization & Universal $d$-Independence of Schreier Rook Polynomials) `[P]`.**  
*For every prime $p \nmid 2q(q-1)$ and every odd integer $d$ (including $p \mid d$), the bipartite edge matrix of $A_p(q,d)$ on $\mathbb{F}_p \times \mathbb{F}_p$ has a unique double edge at row $x_* = -d(q-1)^{-1} \bmod p$ and column $x_*/2$ (forming an isolated $1 \times 1$ block), while the remaining $p-1$ rows and $p-1$ columns form a $2$-regular bipartite graph whose alternating $2$-step walk is $x \mapsto qx+d$ on $\mathbb{F}_p \setminus \{x_*\}$ (every orbit has length $L = \mathrm{ord}_p(q)$). Therefore:*
$$r_{A_p(q,d)}(t) = (1+t)\,\bigl(r_{C_{2L}}(t)\bigr)^{(p-1)/L}, \qquad \text{roots} = \{-1\} \cup \Bigl\{-\tfrac{1}{4\cos^2\bigl(\frac{(2m-1)\pi}{4L}\bigr)} : 1 \le m \le L\Bigr\}.$$
*Certified with `0` integer discrepancy against exact `__int128` bitmask DP across all 5 maps and $p \in \{5,7,11,13,17\}$ `[C]`.*

| Prime $p$ | Map(s) | Order $L = \mathrm{ord}_p(q)$ | Top Rook Count $r_p(A_p)$ | Exact $t_{\min}$ | Exact $t_{\max}$ | Bitmask DP vs Theorem 2B |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| `5` | `3x+1, 3x-1, 3x+5, 3x-5` | `4` | `2` | `-6.56854` | `-0.25989` | `0` diff (even for $5 \mid d$!) `[C]` |
| `5` | `5x+1` | degenerate ($5 \mid q$) | `1` | `-1.00000` | `-1.00000` | $p \mid q(q-1)$ rank-1 collapse `[P]` |
| `7` | all 5 maps | `6` | `2` | `-14.67387` | `-0.25433` | `0` diff across all 5 maps `[C]` |
| `13` | `3x+1, 3x-1, 3x+5, 3x-5` | `3` | `16` | `-3.73205` | `-0.26795` | `0` diff across all $d$ `[C]` |
| `13` | `5x+1` | `4` | `8` | `-6.56854` | `-0.25989` | `0` diff ($q$-split only) `[C]` |
| `17` | all 5 maps | `16` | `2` | `-103.83627` | `-0.25060` | `0` diff across all 5 maps `[C]` |

*Note on $p \mid d$ contrast between Pillars 1 and 2:* At $p=5$, `3x+5` and `3x-5` differ from `3x+1` in the $P_2(5)$ twirl (Pillar 1) because the double edge moves onto the diagonal $(0,0)$ (increasing $\mathrm{tr}(A_5)$), yet their bipartite rook polynomial $r_{A_5}(t)$ remains **strictly identical** to `3x+1` because row/column permutations preserve bipartite matchings `[P]`.

### Multi-Scale Truncated Rook / Drazin Scaling ($N \in \{63, 255, 1023, 4095\}$) & $T_{\le 31} \vee T_{\le 31}^2$ Roots

| Map | $N=63$: $d_D$, core, $\|\mathcal{H}\|$ | $N=255$: $d_D$, core, $\|\mathcal{H}\|$ | $N=1023$: $d_D$, core, $\|\mathcal{H}\|$ | $N=4095$: $r(R_1), c_{R_1}, c_{R_2}, d_D$, core, $\|\mathcal{H}\|$ | Core cycles in $[1,4095]$ | $T_{\le 31}\vee T_{\le 31}^2$ deg, $t_{\min}$, $t_{\max}$, spread (`max\|Im\|=0`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `8, 1, 1` | `17, 1, 1` | `33, 1, 1` | `682, 0, 1, 61, 1, 1` | `[1]` | `9, -5.5978, -0.17220, 5.4256` |
| `3x-1` | `9, 3, 2` | `13, 10, 14` | `20, 10, 14` | `683, 1, 0, 34, 10, 14` | `[1,2,7]` | `10, -8.2909, -0.14922, 8.1416` |
| `3x+5` | `5, 8, 3` | `12, 8, 3` | `28, 8, 3` | `682, 0, 1, 36, 42, 51` | `[1,1,3,3,17,17]` | `10, -3.5203, -0.20997, 3.3104` |
| `5x+1` | `6, 5, 6` | `11, 8, 6` | `16, 8, 6` | `410, 0, 0, 24, 8, 6` | `[2,3,3]` | `9, -8.2909, -0.18350, 8.1074` |
| `3x-5` | `9, 3, 2` | `16, 3, 2` | `25, 10, 14` | `682, 1, 0, 32, 10, 14` | `[1,2,7]` | `9, -9.3742, -0.17414, 9.2001` |

**Refutation 2 (Rook-Root Spread & Stratum Nilpotency) `[R]`.** On $Q_k$, $r_{Q_k}(t)=(1+t)^n$ trivially; on $Q_4 \vee Q_4^2$, `3x+1` and `5x+1` share identical roots `[-1.7071, -0.29289]`; on $A_p(q,d)$, $r_{A_p}(t)$ is universally $d$-independent (Theorem 2B); and on $T_{\le 31} \vee T_{\le 31}^2$, exact Sturm sequences certify 100% real negative roots (`max|Im| = 0`), with `3x+1` spread (`5.4256`) strictly bracketed by `3x+5` (`3.3104`) and `3x-1`/`5x+1`/`3x-5` (`8.1074–9.2001`).

---

## 4. Pillar 3 — $TL_k(\delta)$, Brauer $B_k(\delta)$, & Exact Jones–Wenzl Idempotents $p_k$

We generate complete planar ($TL_k(\delta)$, $k=1\dots 6$, Catalan dimensions $1,2,5,14,42,132$) and non-planar ($B_3(\delta), B_4(\delta)$, dimensions $15,105$) diagram algebras, certify all Temperley–Lieb relations, and compute exact Jones–Wenzl idempotents via Wenzl's recursion $p_{m+1} = (p_m \otimes 1) - \frac{\Delta_{m-1}(\delta)}{\Delta_m(\delta)}(p_m \otimes 1)e_m(p_m \otimes 1)$ in exact `__int128` $\mathbb{Q}$ and quadratic-field $\mathbb{Q}(\sqrt{D})$ arithmetic (`0` floating-point error):

| Loop Parameter $\delta$ | Exact Field | Certified $p_k$ | Exact Quantum Traces $\mathrm{tr}_q(p_k) = \Delta_k(\delta)$ | Root-of-Unity Degeneracy / Pole |
| :--- | :---: | :---: | :---: | :--- |
| $\delta = 2$ ($SU(2)$ limit) | $\mathbb{Q}$ | $p_2 \dots p_6$ (`dim 2..132`) | `3, 4, 5, 6, 7` ($\Delta_k = k+1$) | None ($\Delta_k > 0$ for all $k$) `[P]` `[C]` |
| $\delta = 3$ (hyperbolic) | $\mathbb{Q}$ | $p_2 \dots p_6$ (`dim 2..132`) | `8, 21, 55, 144, 377` ($\Delta_k = F_{2k+2}$) | None ($\Delta_k > 0$ for all $k$) `[P]` `[C]` |
| $\delta = \sqrt{2} = 2\cos(\pi/4)$ | $\mathbb{Q}(\sqrt{2})$ | $p_2, p_3$ (`dim 2, 5`) | `1, 0` | Exact negligible $p_3$ ($\mathrm{tr}_q = 0$); pole at $p_4$ `[P]` `[C]` |
| $\delta = \phi = 2\cos(\pi/5)$ | $\mathbb{Q}(\sqrt{5})$ | $p_2, p_3, p_4$ (`dim 2, 5, 14`) | $\phi, 1, 0$ | Exact negligible $p_4$ ($\mathrm{tr}_q = 0$); pole at $p_5$ `[P]` `[C]` |

**Theorem 3A (Jones–Wenzl Annihilation Dichotomy) `[P]`.**  
*Because $e_i p_k = p_k e_i = 0$ for all $1 \le i \le k-1$, every monomial TL word $W = \prod_{t=0}^{L-1} g_t$ with $g_t = e_{(t\bmod(k-1))+1}$ ($v_t=1$) and $g_t = 1$ ($v_t \ge 2$) satisfies $p_k W p_k = p_k$ iff $v_t \ge 2$ for all $t$, and $p_k W p_k = 0$ otherwise (certified across all $2,560$ trajectories).*

**Theorem 3B ($2$-Adic Haar Universality & Trapping-Artifact Refutation) `[P]` `[R]`.**  
*For every odd $(q,d)$, the $2$-adic parity homeomorphism $\Phi_\infty^{(q,d)}:\mathbb{Z}_2 \to \mathbb{Z}_2$ preserves Haar measure, making $(v_0,\dots,v_{L-1})$ i.i.d. $\mathrm{Geom}(1/2)$ on $\mathbb{Z}_2^\times$. Consequently, every finite-horizon $TL_k(\delta)$, Baxterized $H = \prod (1 - \delta^{-1} e_i)$, and Brauer $B_k(\delta)$ ($v_t=1 \mapsto s_i, v_t=2 \mapsto e_i, v_t \ge 3 \mapsto 1$) word functional has the exact same distribution across all odd $(q,d)$ on Haar-random pre-cycle orbits.*

| Map | Small Seeds ($x \le 1023, L=32$): `TL4_ts`, `TL6_ts`, `B4_ts`, `B4_S4%` | Haar Control ($4096$ 56-bit seeds, $L=24$): `TL4_ts`, `TL4_tr2`, `TL6_ts`, `Bax_comp`, `B4_ts`, `B4_tr2` |
| :--- | :---: | :---: |
| `3x+1` | `0.691, 1.723, 0.027, 0.00%` | `0.097, 0.2023, 0.733, 0.4526, 0.740, 0.1826` |
| `3x-1` | `0.000, 0.020, 1.648, 7.81%` | `0.104, 0.2038, 0.783, 0.4491, 0.771, 0.1833` |
| `3x+5` | `0.750, 0.945, 1.070, 5.66%` | `0.097, 0.2033, 0.773, 0.4578, 0.760, 0.1824` |
| `5x+1` | `0.090, 0.453, 0.609, 6.05%` | `0.088, 0.2018, 0.767, 0.4520, 0.752, 0.1818` |
| `3x-5` | `0.000, 0.058, 1.712, 10.79%` | `0.095, 0.2021, 0.761, 0.4620, 0.729, 0.1820` |

The large small-seed contrast (`B4_ts = 0.027` vs `0.609–1.712`) is purely fixed-point trapping (`1 -> 1` applies $e_i$ in `3x+1` vs $s_i$ in `3x-1`) and collapses completely under the Haar-random control `[R]`.

---

## 5. Pillar 4 — Classical Schur–Weyl Duality ($GL_4 \leftrightarrow S_k$) & Real-Cycle Atlas

Under classical Schur–Weyl duality $(\mathbb{C}^d)^{\otimes k} \cong \bigoplus_{\lambda \vdash k, \ell(\lambda) \le d} V_\lambda^{GL_d} \otimes S^\lambda$, we construct exact Frobenius central orthogonal idempotents $e_\lambda = \frac{f^\lambda}{k!}\sum_{\sigma \in S_k} \chi^\lambda(\sigma)\,\sigma \in \mathbb{Q}[S_k]$ for $k=3,4,5$ (`3, 5, 7` irreps; certified in exact integer arithmetic: $e_\lambda e_\mu = \delta_{\lambda\mu} e_\lambda$, $\sum_\lambda e_\lambda = 1$) `[P]` `[C]`. For unit-normalized $4$-step valuation-profile tensors $u_t \otimes \dots \otimes u_{t+k-1} \in (\mathbb{R}^4)^{\otimes k}$, exact isotypic energy fractions $E_\lambda = \frac{f^\lambda}{k!}\sum_{\sigma \in S_k} \chi^\lambda(\sigma)\prod_{i=1}^k \langle u_{t+i-1}, u_{t+\sigma(i)-1}\rangle$ certify:
- **Exact Weyl Height Cutoff:** $\ell((1^5)) = 5 > d = 4 \implies E_{(1^5)} \equiv 0$, verified across all $20,480$ Haar windows (`max |E(1^5)| = 1.48e-17`) `[P]` `[C]`.
- **5-Map Haar Collapse ($4096$ 56-bit odd seeds per map):** Every Schur–Weyl isotypic energy fraction collapses to the universal $\mathrm{Geom}(1/2)$ distribution across all five maps `[R]`:

| Map | $E_{(4)}$ | $E_{(3,1)}$ | $E_{(2,2)}$ | $E_{(2,1,1)}$ | $E_{(1^4)}$ | $E_{(5)}$ | $E_{(4,1)}$ | $E_{(3,2)}$ | $\max |E_{(1^5)}|$ (Weyl cutoff) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.5120` | `0.3882` | `0.0466` | `0.0522` | `0.0011` | `0.4157` | `0.3986` | `0.0948` | `1.30e-17` |
| `3x-1` | `0.5087` | `0.3883` | `0.0475` | `0.0542` | `0.0013` | `0.4134` | `0.3977` | `0.0957` | `1.06e-17` |
| `3x+5` | `0.5112` | `0.3891` | `0.0466` | `0.0521` | `0.0011` | `0.4143` | `0.4001` | `0.0949` | `1.48e-17` |
| `5x+1` | `0.5171` | `0.3852` | `0.0457` | `0.0509` | `0.0011` | `0.4213` | `0.3964` | `0.0929` | `1.11e-17` |
| `3x-5` | `0.5086` | `0.3898` | `0.0474` | `0.0530` | `0.0012` | `0.4119` | `0.4002` | `0.0959` | `1.25e-17` |

We enumerate the **canonical primitive positive real-cycle atlas** of `3x+d` ($|d| \le 255$ odd, $\gcd(C, 6|d|)=1$: `336` cycles) plus the `3` canonical `5x+1` cycles (`339` total; `294` with $K \ge 4$; max $K=89$), and the **extended atlas** ($|d| \le 319$ odd + `5x+1`: `570` total; `523` with $K \ge 4$). Every cycle $C$ is matched against `5` exact uniform stars-and-bars $(K,S)$ rational bridges (`1,470` canonical / `2,615` extended bridges) across 9 cyclically averaged diagram-algebra and Schur–Weyl invariants:

| Invariant (Cyclically Averaged) | Canonical (`294` vs `1,470`): Real / Bridge / Welch $z$ | Extended (`523` vs `2,615`): Real / Bridge / Welch $z$ | Extended $z(d>0)$ (`298`) | Extended $z(d<0)$ (`225`) |
| :--- | :---: | :---: | :---: | :---: |
| `TL4_MarkovTr(d=2)` | `0.23113 / 0.23828 / -1.399` | `0.22895 / 0.23150 / -0.619` | `-0.574` | `-0.282` |
| `TL4_ThroughRank` | `0.52744 / 0.57406 / -1.211` | `0.50224 / 0.51733 / -0.517` | `-0.771` | `+0.361` |
| `Brauer_B4_Rank` | `1.41722 / 1.40061 / +0.269` | `1.37019 / 1.38467 / -0.337` | `+0.094` | `-0.715` |
| `Rook_R_K_Drazin` ($\max v{=}1\text{ run}/K$) | `0.30911 / 0.30042 / +0.756` | `0.30736 / 0.30157 / +0.734` | `+0.959` | `+0.009` |
| `SW_S4_Sym(4)` | `0.52251 / 0.52495 / -0.318` | `0.53330 / 0.53362 / -0.057` | `-0.458` | `+0.560` |
| `SW_S4_Hook(3,1)` | `0.38189 / 0.38067 / +0.278` | `0.37601 / 0.37590 / +0.035` | `+0.592` | `-0.673` |
| `SW_S4_Box(2,2)` | `0.04381 / 0.04357 / +0.162` | `0.04166 / 0.04182 / -0.154` | `-0.115` | `-0.136` |
| `SW_S5_Sym(5)` | `0.42862 / 0.43134 / -0.341` | `0.43934 / 0.44015 / -0.138` | `-0.570` | `+0.542` |
| `SW_S5_Hook(4,1)` | `0.39637 / 0.39571 / +0.218` | `0.39307 / 0.39307 / -0.000` | `+0.717` | `-0.762` |

---

## 6. Epistemic Ledger & Closure Verdict (Continent 342)

| Claim / Result | Tag | Basis |
| :--- | :---: | :--- |
| Schreier $A_p(q,d)$ ($p \nmid 2d$) & $P_k^{(q,d)}$ $P_m(n)$ twirls are strictly $d$-independent | `[P]` `[C]` | Exact $S_n$-conjugation $S_d$ + `0.00e+00` verified ($p \le 31$) |
| $Q_k^{(q,d)}$ $P_m(n)$ twirls depend only on $(c_1,\dots,c_m)$ and $d \bmod 2^k$; `3x+257` refutes Gate-0 | `[P]` `[R]` | Exact cycle-gcd proof + `0.0e+00` match at $k=8$ ($K=16$ cycle) |
| Schreier rook polynomial $r_{A_p(q,d)}(t) = (1+t) r_{C_{2L}}(t)^{(p-1)/L}$ for all odd $d$ (even $p \mid d$) | `[P]` `[C]` | Exact bipartite orbit decomposition + `0` DP mismatch ($p \le 17$) |
| Munn–Solomon traces of $T_{\le N}$ have exact cycle GFs $\prod(1\pm t^{\ell_j})$; rook spread fails Gate-0 | `[P]` `[R]` | Cycle-union bijection + Sturm-certified real roots (`max\|Im\|=0`) |
| Exact Jones–Wenzl $p_k$ ($\delta \in \{2,3,\sqrt{2},\phi\}$); $TL_k/B_k$ small-seed gap is trapping artifact | `[P]` `[R]` | Exact $\mathbb{Q}/\mathbb{Q}(\sqrt{D})$ check + 4096-seed Haar collapse |
| Real integer cycles (`523`, $K\ge 4$) vs `2,615` matched $(K,S)$ rational bridges are diagram-null | `[C]` `[R]` | Exact Welch tests across 9 invariants (`max \|z\| = 0.734`) |

**Final Closure Verdict:** Continent 342 (`Elimination Filter Test 369`) is **closed negative** `[P]` `[R]`. Partition algebras $P_k(n)$, rook monoids $R_n$, Temperley–Lieb/Brauer algebras with exact Jones–Wenzl idempotents, and classical $GL_d \leftrightarrow S_k$ Schur–Weyl duality respect $S_n$-conjugation, mod-$2^k$ congruences, and $2$-adic Haar invariance—and therefore cannot isolate the Archimedean integer-cycle obstruction separating `3x+1` from cycling `3x+d` maps or rational bridges.

---

## 7. Deterministic C11 Verification Harness Specification

All computations execute deterministically from four standalone C11 modules compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` under strict memory (`ulimit -v 240000`, 240 MB) and wall-clock (`timeout 12s`) limits (`0` warnings, `0` failed assertions, `EXIT 0`, total wall time `2.490s`, `0 LOC` Lean) `[C]`:

1. **`p1_partition_algebra.c`:** Enumerates $\Pi_4$ ($B_4=15$) and $\Pi_6$ ($B_6=203$); certifies all $225$ $P_2(n)$ diagram products and Parseval norms at $n \in \{5,8,16,32\}$ (`rel_err <= 7.11e-16`); computes exact $P_2(n)/P_3(n)$ twirls for $Q_k^{(q,d)}$ ($k \le 8$), `3x+257`, $A_p(q,d)$ ($p \le 31$), and $T_{\le N}$ ($N \le 255$).
2. **`p2_rook_monoid.c`:** Certifies disjoint-domain rook decomposition $T_{\le N} = \sum_m R_m \in \mathbb{Z}[R_n]$, exact Munn–Solomon trace generating functions at $N=63$, Theorem 2B Schreier rook polynomials against exact `__int128` bitmask DP ($p \le 17$), and Sturm-certified Heilmann–Lieb real roots on $T_{\le 31} \vee T_{\le 31}^2$ (`max|Im| = 0`).
3. **`p3_tl_brauer_jw.c`:** Builds exact $TL_1 \dots TL_6$ ($\dim = 1 \dots 132$) and $B_3, B_4$ ($\dim = 15, 105$); certifies exact rational and quadratic-field ($\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})$) Jones–Wenzl projectors $p_k$ and negligible poles; runs both the small-seed trapping regime ($x \le 1023$) and the $4096$-seed 56-bit Haar control (`i128` arithmetic).
4. **`p4_schur_weyl_atlas.c`:** Certifies exact rational Frobenius idempotents $e_\lambda \in \mathbb{Q}[S_k]$ ($k=3,4,5$) and Weyl cutoff $E_{(1^5)} \equiv 0$; discovers the canonical (`339` cycles, $|d| \le 255$) and extended (`570` cycles, $|d| \le 319$) primitive positive real-cycle atlases; runs exact Welch $z$-tests against `5x` uniform stars-and-bars matched $(K,S)$ rational bridges (`1,470` / `2,615` bridges) and certifies Gate-0 counterexamples `3x+17, 3x+65, 3x+257`.
