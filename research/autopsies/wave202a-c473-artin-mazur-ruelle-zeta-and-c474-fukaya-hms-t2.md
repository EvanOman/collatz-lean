# Wave 202A — 500 ELIMINATION FILTER TESTS MILESTONE (`C473–C474`, Elimination Filter Tests `500–501`, Candidate Dossier `#203`): Artin–Mazur & Ruelle Dynamical Zeta Functions + Fukaya Categories & Homological Mirror Symmetry on $T^2$

**Combined Wave Verdict: `[R]` — Both Continents (`C473` & `C474`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 128` and `0 / 176` Bonferroni Exceedances Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C473` (Test `500` Milestone):** Artin–Mazur & Ruelle dynamical zeta functions, Bowen–Lanford SFT / sofic rationality, Manning toral rationality (Arnold's Cat Lucas–Fibonacci square law), Milnor–Thurston kneading determinants (exact period-14 critical orbit of $T_{\rho_P}$), and Bass–Ihara prime-orbit zeta atlas (`10.692 s` independent C11 replay, `0` errors).
- **Part II — Continent `C474` (Test `501`):** Fukaya categories, Polishchuk–Zaslow $T^2$ Homological Mirror Symmetry ($D^b\mathcal{F}(T^2) \simeq D^b\mathrm{Coh}(E_\tau)$), exact complex-$B$-field $\mu^2$ associativity, non-formal Polishchuk $\mu^3$ Massey products, Seidel spherical twists, and DHKK categorical entropy (`4.992 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C473` (Test `500` Milestone) — Artin–Mazur & Ruelle Dynamical Zeta Functions

# Wave 202A-A — Continent `C473` (Elimination Filter Test `500` Milestone): Artin–Mazur Dynamical Zeta Functions, Weighted Ruelle–Fredholm Determinants, Milnor–Thurston Kneading Determinants & Bass–Ihara Non-Backtracking Cycle Zeta Atlas

**Milestone:** 500th Independent Elimination Filter Test (`C473`, Test `500`)  
**Domain:** Artin–Mazur dynamical zeta functions $\zeta_f(z)$, Bowen–Lanford SFT & Bowen sofic rationality, Manning hyperbolic toral automorphism rationality, Milnor–Thurston kneading determinants $D(t)$, weighted Ruelle–Fredholm dynamical determinants $d_\phi(z)$, Pollicott–Ruelle resonance gaps, and Bass–Ihara non-backtracking prime-orbit zeta functions.  
**Verdict:** **`[R]` REFUTED as a Collatz cycle-elimination obstruction** — accompanied by **`[P]` four proved structural rigidity/invariance theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)** and **`[C]` zero-error exact C11 verification** across all three instruments (`total_wall_time = 10.533 s`, `0` errors, `0` overflows, peak RSS `< 4.0 MB`).

---

## 1. Executive Summary

Continent `C473` tests whether the global periodic-orbit generating machinery of dynamical zeta theory — Artin–Mazur rationality, Ruelle–Fredholm transfer determinants, Milnor–Thurston kneading invariants, Pollicott–Ruelle spectral gaps, and Bass–Ihara non-backtracking prime-orbit entropy — detects any arithmetic obstruction separating `3x + 1` from cycle-bearing controls (`3x - 1`, `3x + 5`, `3x - 5`, `3x + 7`, `3x + 11`, `5x + 1`, `7x + 1`) or separating real primitive Collatz cycles from exact permutation and fixed-sum composition nulls.

Three independent, strictly compiled C11 instruments (`inst1_artin_mazur.c`, `inst2_bulk_zeta.c`, `inst3_cycle_zeta.c`, orchestrated by `replay.sh` under `ulimit -v 240000` and `timeout 12s`) establish the complete picture:

1. **Exact Dynamical Zeta Engine & Algebraic Rigidity (`[P1a]`, `[P1b]`, `[C]` — `inst1_artin_mazur`, `0.014 s`, `0` errors):**
   - Verified Bowen–Lanford SFT rationality and Bowen signed-cover sofic rationality to **`0` exact `__int128` errors** through period $n = 16$ across 5 benchmarks (full 2-shift, Golden-Mean shift, Collatz Sturmian-Carry plastic-constant shift $1 - z^2 - z^3$, sofic Even shift $\frac{1+z}{1-z-z^2}$, and 3-symbol Markov shift).
   - Verified Manning's exact homological rationality $\zeta_{T_M}(z) = \frac{(1-z)^2}{1 - (\mathrm{tr}\,M)z + z^2}$ for 3 hyperbolic $\mathrm{SL}_2(\mathbb{Z})$ toral automorphisms through $n = 12$, proved and verified the **Exact Lucas–Fibonacci Square Law** for Arnold's Cat Map ($|\mathrm{Fix}(M_1^n)| = L_{2n} - 2 = L_n^2$ for odd $n$ and $5 F_n^2$ for even $n$), and cross-checked direct $\mathbb{T}^2$ rational lattice enumeration through $n = 8$ (`0` errors).
   - Verified Milnor–Thurston kneading determinants $D(t)$ to `< 1.11e-16` for tent slopes $s \in \{2, \varphi, \sqrt{2}, \rho_P\}$, discovering and proving in exact $\frac{1}{2}\mathbb{Z}[\rho_P]$ arithmetic that the plastic-constant tent map $T_{\rho_P}$ has an **exact period-14 critical orbit** with exact polynomial factorization $(1 - t^{14}) D_{T_{\rho_P}}(t) = (1 - t^2 - t^3)(1 - t + t^3 - 2t^4 + 2t^5 - 2t^6 + t^7 + t^8 - 2t^9 + t^{10})$.
   - **Proved `[P1b]` Universal $2$-Adic Artin–Mazur Zeta Rigidity:** $\zeta_{T_{q,d}|_{\mathbb{Z}_2}}(z) = (1 - 2z)^{-1}$ **identically** for every odd $q \ge 3$ and odd $d \in \mathbb{Z}$; verified all $\sum_{n=1}^{12} 2^n = 8{,}190$ distinct exact $2$-adic periodic points across all 5 maps (`0` errors) and exact $(q, d)$-invariance of the mod-$2^k$ weighted Ruelle determinant ($k = 3..7$, `max_diff = 1.67e-15`).
   - **Proved Prime-Affine $\mathbb{F}_p$ $d$-Invariance:** Across all 10 primes $p \in [11, 43]$, `3x + 1`, `3x - 1`, and `3x + 5` share identical deterministic affine Artin–Mazur polynomials, identical integer Schreier trace moments (`0` errors), and identical weighted Ruelle determinants (`max_det_diff = 3.33e-16`), while separating `10/10` from `5x + 1`, `7x + 1`, and Abelian `3x + p`.

2. **512-Bit Bulk Ruelle–Fredholm Zeta & Exact Four-Regime Sturmian Carry Theorem (`[P2]`, `[C]` — `inst2_bulk_zeta`, `0.176 s`, `0` overflows, `0` errors):**
   - Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$), **Channel A** (valuation Manning toral pole, 4-state SFT entropy, 4-state Pollicott–Ruelle spectral gap, and Ruelle–Fredholm log-determinant) exhibits **complete bulk $d$-blindness** across all six `3x + d` maps (`max |Z| = 1.958`), while cleanly separating the Markov control `SyncVM3(0.25)` (`-54.01σ` gap, `-86.56σ` log-determinant).
   - On **Channel B** (MSB carries), we prove **`[P2]`** via Steinhaus's Three-Distance Theorem on $\alpha_3 = \log_2 3 - 1$: every Sturmian window of length $W \ge 14$ deterministically realizes all 4 legal 3-words and zero forbidden words. Computationally:
     - **`12,000 / 12,000` (`100.00%`)** of all `3x + d` windows lock identically onto $\zeta_{\mathrm{Sturm}}(z) = (1 - z^2 - z^3)^{-1}$ (**plastic constant** $\rho_P = 1.324717957\dots$, $h_{\mathrm{top}} = \ln \rho_P = 0.28120$, `SD = 0.00000`).
     - **`4,000 / 4,000` (`100.00%`)** of `5x + 1` and `7x + 1` windows lock identically onto $(1 - z - z^3)^{-1}$ (**supergolden ratio** $\psi_S = 1.465571232\dots$, $h_{\mathrm{top}} = \ln \psi_S = 0.38225$, `SD = 0.00000`).
     - **`2,000 / 2,000` (`100.00%`)** of $\mathbb{F}_2[t]$ carry-free windows collapse onto $(1 - z)^{-1}$ ($h_{\mathrm{top}} = 0.00000$, Manning CF pole $= \ln\varphi = 0.48121$).
     - Rate-matched `IID-Carry(a3)` realizes the full 2-shift $(1 - 2z)^{-1}$ in `1,915 / 2,000` windows ($h_{\mathrm{top}} = 0.68947$, `2.452x` higher than `3x + 1`, Ruelle pressure $P(0.5)$ `Z = +735.45σ`).
     - Yet across all six `3x + d` maps, Channel B is **100% $d$-blind** (`max |Z| = 0.851`).

3. **All-413 Real Primitive Cycle Dynamical Zeta & Bass–Ihara Atlas (`[P3]`, `[C]`, `[R]` — `inst3_cycle_zeta`, `8.797 s`, `0` errors):**
   - Discovered the exact canonical `413`-cycle primitive census across $q \in \{3, 5, 7\}$, odd $|d| \le 199$ ($\gcd(q, d) = \gcd(x_{\min}, d) = 1$), $x_{\min} \le 200{,}000$, $L \ge 5$, confirming `0` cycles in `3x + d (d < 0) StratA` (proved impossible in one line) and `120` cycles in pooled `3x + d ALL StratB`.
   - Verified all four exact mathematical self-audits to **`0` errors**: Bass–Ihara determinant root vs $2m \times 2m$ Hashimoto spectral radius (`max_res = 8.58e-15`), Lanczos+Cholesky vs Householder+QL (`max_err = 2.00e-15`), Feynman–Hellmann pressure-derivative identity $-P'(0.5)$ (`max_err = 8.45e-10`), and exact cyclic-rotation invariance across all `6,017` non-trivial cyclic shifts $\times$ `8` observables (`48,136` checks, `max_err = 2.27e-11`).
   - All `8/8` observables are strictly arrangement-sensitive with massive sorted-multiset positive-control signal (`min |Z_pos| = 3.58σ`, `max |Z_pos| = 50.88σ`, including `O7 = +50.88σ`, `O1 = +39.31σ`, `O6 = +36.69σ`, `O8 = -33.05σ`, `O2 = +26.94σ`).
   - Across all **`128` cells** (`8` disjoint strata $\times$ `8` observables $\times$ `2` exact nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **`0 / 128` cells** exceed the Bonferroni $\alpha = 0.01$ threshold `3.574` (**`max |Z_128| = 2.176`**). Across pooled `3x + d ALL StratB`, **`0 / 16` cells** exceed threshold (**`max |Z| = 1.128`**).

**Obstruction Conclusion `[R]`:** Artin–Mazur, Bowen–Lanford, Manning, Milnor–Thurston, Ruelle–Fredholm, and Bass–Ihara dynamical zeta invariants reveal sharp, exact algebraic signatures of the multiplicative base $q$ and the carry-versus-carry-free dichotomy, but they are **provably $(q, d)$-blind on $\mathbb{Z}_2$, provably $d$-blind on $\mathbb{F}_p$ and in 512-bit bulk dynamics, and statistically indistinguishable from uniform permutation/composition nulls on all 413 real primitive cycles**. They therefore provide **no cycle-elimination obstruction** for `3x + 1`.

---

## 2. Theoretical Foundations & Self-Contained Proofs

### Theorem `[P1a]`: Bowen–Lanford Rationality, Manning Toral Rationality, Lucas–Fibonacci Square Law & Plastic-Constant Kneading Periodicity

**Statement `[P]`:**
1. *(Bowen–Lanford 1970)* For any nonnegative integer matrix $A \in M_m(\mathbb{Z}_{\ge 0})$, the subshift of finite type $\Sigma_A$ has fixed-point counts $N_n = \mathrm{tr}(A^n)$ and Artin–Mazur zeta function
   $$\zeta_{\Sigma_A}(z) = \exp\!\left(\sum_{n=1}^{\infty} \frac{\mathrm{tr}(A^n)}{n} z^n\right) = \frac{1}{\det(I - z A)}$$
   as formal power series in $\mathbb{Z}[[z]]$ and meromorphically on $|z| < \rho(A)^{-1}$. For the strictly sofic **Even shift** (runs of `1`s between `0`s have even length), its right-resolving Fischer cover $A_0 = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ overcounts the fixed point $1^\infty$ by $1$ at even periods and undercounts it by $1$ at odd periods, giving $N_n = \mathrm{tr}(A_0^n) - (-1)^n = L_n - (-1)^n$ and exact rational zeta function $\zeta_{\mathrm{Even}}(z) = \frac{1 + z}{1 - z - z^2}$.
2. *(Manning 1971 & Exact Lucas–Fibonacci Square Law)* For any hyperbolic $M \in \mathrm{SL}_2(\mathbb{Z})$ with $T = \mathrm{tr}(M) > 2$ and Perron eigenvalue $\lambda = \frac{T + \sqrt{T^2 - 4}}{2} > 1$, the toral automorphism $T_M : \mathbb{T}^2 \to \mathbb{T}^2$ has
   $$\#\mathrm{Fix}(T_M^n) = |\det(M^n - I)| = \lambda^n + \lambda^{-n} - 2, \qquad \zeta_{T_M}(z) = \frac{(1 - z)^2}{(1 - \lambda z)(1 - \lambda^{-1} z)} = \frac{(1 - z)^2}{1 - T z + z^2}.$$
   For Arnold's Cat Map $M_1 = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ ($T = 3, \lambda = \varphi^2$),
   $$\#\mathrm{Fix}(M_1^n) = L_{2n} - 2 = \begin{cases} L_n^2 & n \text{ odd}, \\ 5 F_n^2 & n \text{ even}, \end{cases}$$
   where $F_n, L_n$ are the Fibonacci and Lucas numbers ($F_0=0, F_1=1$; $L_0=2, L_1=1$).
3. *(Milnor–Thurston 1988 & Plastic-Constant Tent Orbit)* For the symmetric tent map $T_s(x) = s \min(x, 1-x)$ ($s \in (1, 2]$) with kneading cumulative signs $\tau_k = \prod_{j=1}^k \epsilon(T_s^j(1/2^+))$ and kneading determinant $D_s(t) = 1 + \sum_{k \ge 1} \tau_k t^k$, the smallest positive zero of $D_s(t)$ is $t_0 = 1/s = e^{-h_{\mathrm{top}}(T_s)}$. In particular, at the plastic constant $s = \rho_P$ ($\rho_P^3 = \rho_P + 1$), the critical point $c = 1/2$ is **exactly periodic of period 14** in $\frac{1}{2}\mathbb{Z}[\rho_P]$, giving
   $$D_{\rho_P}(t) = \frac{P_{14}(t)}{1 - t^{14}}, \qquad P_{14}(t) = (1 - t^2 - t^3)(1 - t + t^3 - 2t^4 + 2t^5 - 2t^6 + t^7 + t^8 - 2t^9 + t^{10}).$$

**Proof:**
1. Over $\mathbb{C}$, triangularize $A$ with eigenvalues $\mu_1, \dots, \mu_m$. Then $\mathrm{tr}(A^n) = \sum_{i=1}^m \mu_i^n$, so for $|z| < \rho(A)^{-1}$,
   $$\sum_{n=1}^{\infty} \frac{\mathrm{tr}(A^n)}{n} z^n = \sum_{i=1}^m \sum_{n=1}^{\infty} \frac{(\mu_i z)^n}{n} = -\sum_{i=1}^m \ln(1 - \mu_i z) = -\ln \prod_{i=1}^m (1 - \mu_i z) = -\ln\det(I - z A).$$
   Exponentiating yields $\zeta_{\Sigma_A}(z) = \det(I - z A)^{-1}$. By Möbius inversion, $P_n = \frac{1}{n}\sum_{d \mid n} \mu(n/d) N_d \in \mathbb{Z}_{\ge 0}$ counts primitive cycles of length $n$, giving $\zeta_{\Sigma_A}(z) = \prod_{n \ge 1} (1 - z^n)^{-P_n} \in \mathbb{Z}[[z]]$. For the Even shift, every periodic word containing at least one `0` lifts uniquely to a closed walk of the same period on the 2-state Fischer cover $A_0$ (state $a$ = even parity of trailing `1`s, state $b$ = odd parity of trailing `1`s), while the all-`1` fixed point $1^\infty$ has period 1 in the shift but lifts to the 2-cycle $a \leftrightarrow b$ in $A_0$ (contributing $2$ to $\mathrm{tr}(A_0^n)$ for even $n$ and $0$ for odd $n$). Correcting by $1 - (1 + (-1)^n) = -(-1)^n$ gives $N_n = \mathrm{tr}(A_0^n) - (-1)^n$, hence $\sum \frac{N_n}{n} z^n = -\ln(1 - z - z^2) + \ln(1 + z)$ and $\zeta_{\mathrm{Even}}(z) = \frac{1 + z}{1 - z - z^2}$.
2. On $\mathbb{T}^2 = \mathbb{R}^2/\mathbb{Z}^2$, $T_M^n(x) = x \iff (M^n - I)x \in \mathbb{Z}^2$. Because $M^n - I \in M_2(\mathbb{Z})$ is nonsingular, its kernel in $\mathbb{R}^2/\mathbb{Z}^2$ is the finite abelian group $(M^n - I)^{-1}\mathbb{Z}^2 / \mathbb{Z}^2 \cong \mathbb{Z}^2 / (M^n - I)\mathbb{Z}^2$, whose order is $|\det(M^n - I)|$. Since $\det(M^n) = 1$ and $\lambda^n + \lambda^{-n} > 2$,
   $$\det(M^n - I) = 1 - (\lambda^n + \lambda^{-n}) + 1 = 2 - (\lambda^n + \lambda^{-n}) < 0 \implies |\det(M^n - I)| = \lambda^n + \lambda^{-n} - 2.$$
   Therefore $\sum_{n \ge 1} \frac{\lambda^n + \lambda^{-n} - 2}{n} z^n = -\ln(1 - \lambda z) - \ln(1 - \lambda^{-1}z) + 2\ln(1 - z) = \ln\frac{(1 - z)^2}{1 - T z + z^2}$. For $M_1$, $\lambda = \varphi^2$ and $\lambda^{-1} = \bar{\varphi}^2$, so $\lambda^n + \lambda^{-n} = \varphi^{2n} + \bar{\varphi}^{2n} = L_{2n}$. Using the standard identities $L_{2n} = L_n^2 - 2(-1)^n$ and $L_n^2 - 5 F_n^2 = 4(-1)^n$, we obtain $L_{2n} - 2 = L_n^2 - 2(1 + (-1)^n) = L_n^2$ when $n$ is odd and $L_{2n} - 2 = 5 F_n^2 + 2(-1)^n - 2 = 5 F_n^2$ when $n$ is even.
3. For the plastic-constant tent map $T_{\rho_P}$, write $x_k = \frac{a_k + b_k \rho_P + c_k \rho_P^2}{2}$ in $\frac{1}{2}\mathbb{Z}[\rho_P]$ using $\rho_P^3 = \rho_P + 1$. Iterating from $(a_0, b_0, c_0) = (1, 0, 0)$ yields exact integer triples: $(0,1,0) \to (0,2,-1) \to (-1,-1,2) \to (-2,1,1) \to (-1,3,-1) \to (1,4,-3) \to (3,4,-4) \to (4,3,-4) \to (-4,0,3) \to (-3,3,0) \to (0,-3,3) \to (-3,-1,3) \to (3,0,-1) \to (1,0,0) = x_0$. Along steps $1 \dots 13$, exactly 9 iterates exceed $1/2$ ($\epsilon_k = -1$ at $k \in \{1,3,4,5,6,7,9,11,13\}$ and $+1$ at $k \in \{2,8,10,12\}$). Because $x_1 = (\rho_P/2)^-$ and 9 orientation reversals flip $-$ to $+$, we have $x_{14} = (1/2)^+$ ($\epsilon_{14} = -1$), giving cumulative signs $\tau_0 \dots \tau_{13} = (1,-1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1)$ and $\tau_{14} = (-1)^{10} = +1$, periodic of period 14. Direct polynomial division in $\mathbb{Z}[t]$ verifies $P_{14}(t) = \sum_{k=0}^{13} \tau_k t^k = (1 - t^2 - t^3)(1 - t + t^3 - 2t^4 + 2t^5 - 2t^6 + t^7 + t^8 - 2t^9 + t^{10})$ with remainder zero, proving $D_{\rho_P}(1/\rho_P) = 0$. $\square$

---

### Theorem `[P1b]`: Exact Universal $2$-Adic Artin–Mazur Zeta Rigidity & Prime-Affine $d$-Invariance

**Statement `[P]`:** Let $q \ge 3$ be odd and $d \in \mathbb{Z}$ be odd, and consider the unaccelerated Syracuse map $T_{q,d}(x) = x/2$ ($x$ even) and $(qx + d)/2$ ($x$ odd) on $\mathbb{Z}_2$.
1. *(Universal $2$-Adic Zeta Collapse)* The $2$-adic Artin–Mazur zeta function is identically
   $$\zeta_{T_{q,d}|_{\mathbb{Z}_2}}(z) = \frac{1}{1 - 2z}, \qquad \#\mathrm{Fix}(T_{q,d}^n|_{\mathbb{Z}_2}) = 2^n \quad (\forall n \ge 1)$$
   independent of $(q, d)$.
2. *(Mod-$2^k$ Weighted Ruelle Invariance)* For every $k \ge 2$, the 2-out-regular parity quotient graph $H_k^{(q,d)}$ on $\mathbb{Z}/2^k\mathbb{Z}$ with transitions $x \mapsto T_{q,d}(x + b \cdot 2^k) \bmod 2^k$ ($b \in \{0, 1\}$) and any edge weight $w(x \bmod 2, x' \bmod 2)$ has weighted transfer matrix $A_w(H_k^{(q,d)})$ permutation-similar to the weighted de Bruijn matrix $A_w(B(2, k))$, hence
   $$\det\!\left(I - z A_w(H_k^{(q,d)})\right) = \det(I - z M_2), \qquad M_2 = \begin{pmatrix} w_{00} & w_{01} \\ w_{10} & w_{11} \end{pmatrix}$$
   identically for all $k \ge 2$ and all odd $(q, d)$.
3. *(Prime-Affine $\mathbb{F}_p$ $d$-Invariance)* For every prime $p \nmid 2 q d$, the scaling bijection $\psi_d(x) = d x \bmod p$ conjugates both the deterministic affine map $f_{q,1}(x) = (qx + 1)/2 \bmod p$ and the 2-branch Schreier graph $\mathcal{S}_p^{(q,1)}(2)$ to $f_{q,d}$ and $\mathcal{S}_p^{(q,d)}(2)$. Consequently, the deterministic Artin–Mazur zeta polynomial $\zeta_{f_{q,d}}(z)^{-1}$ and the weighted Ruelle–Fredholm determinant $\det(I - z A_\beta(\mathcal{S}_p^{(q,d)}))$ are **100% $d$-invariant** across all $d \not\equiv 0 \pmod p$.

**Proof:**
1. For any binary parity word $w = (w_0, \dots, w_{n-1}) \in \{0, 1\}^n$ with Hamming weight $k = \sum_{j=0}^{n-1} w_j$, induction on $n$ shows that an orbit with parities $w_j = T_{q,d}^j(x_0) \bmod 2$ satisfies $2^n T_{q,d}^n(x_0) = q^k x_0 + C_{q,d}(w)$ where $C_{q,d}(w) = d \sum_{j=0}^{n-1} w_j q^{\sum_{i=j+1}^{n-1} w_i} 2^j \in \mathbb{Z}$. Thus $T_{q,d}^n(x_0) = x_0 \iff (2^n - q^k) x_0 = C_{q,d}(w)$. Because $q$ is odd and $n \ge 1$, $2^n$ is even and $q^k$ is odd, so $2^n - q^k$ is always odd, hence invertible in $\mathbb{Z}_2^\times$. Thus each $w \in \{0, 1\}^n$ yields a unique $x_0(w) = C_{q,d}(w)/(2^n - q^k) \in \mathbb{Z}_{(2)} \subset \mathbb{Z}_2$, and distinct words $w \neq w'$ yield distinct $x_0(w) \neq x_0(w')$ because iterating $T_{q,d}$ deterministically recovers $w$ from $x_0$. Hence $\#\mathrm{Fix}(T_{q,d}^n|_{\mathbb{Z}_2}) = 2^n$ and $\zeta_{T_{q,d}|_{\mathbb{Z}_2}}(z) = \exp(\sum_{n \ge 1} \frac{2^n}{n} z^n) = (1 - 2z)^{-1}$.
2. The Lagarias–Bernstein parity-vector map $\Phi_{q,d}(x) = \sum_{n=0}^\infty (T_{q,d}^n(x) \bmod 2) 2^n$ is a measure-preserving isometry of $\mathbb{Z}_2$ satisfying $\Phi_{q,d}(x) \equiv \Phi_{q,d}(x') \pmod{2^m} \iff x \equiv x' \pmod{2^m}$ for all $m \ge 1$, and $\Phi_{q,d} \circ T_{q,d} = \sigma \circ \Phi_{q,d}$. Thus $\Phi_{q,d} \bmod 2^k$ induces a bijection $\pi_k : \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ mapping the two lifts $\{x + b \cdot 2^k : b \in \{0, 1\}\}$ bijectively onto $\{\pi_k(x) + b' \cdot 2^k : b' \in \{0, 1\}\}$, intertwining $H_k^{(q,d)}$ with $B(2, k)$ while preserving both $x \bmod 2 = \pi_k(x) \bmod 2$ and $x' \bmod 2 = \pi_k(x') \bmod 2$. Hence $A_w(H_k^{(q,d)}) = P_{\pi_k}^{-1} A_w(B(2, k)) P_{\pi_k}$. In $B(2, k)$ ($k \ge 2$), rows depend only on the two least significant bits $(y_0, y_1)$ and columns $r, r + 2^{k-1}$ are equal, so the nonzero spectrum of $A_w(B(2, k))$ coincides with that of $M_2$, giving $\det(I - z A_w(H_k^{(q,d)})) = \det(I - z M_2)$.
3. For $p \nmid 2qd$, $\psi_d(x) = dx \bmod p$ is a bijection on $\mathbb{F}_p$ satisfying $\psi_d(x/2) = (dx)/2$ and $\psi_d((qx+1)/2) = (q(dx)+d)/2$ modulo $p$. Thus $P_{\psi_d}^{-1} A_\beta(\mathcal{S}_p^{(q,d)}) P_{\psi_d} = A_\beta(\mathcal{S}_p^{(q,1)})$ identically, preserving all cycle lengths, trace moments, and Fredholm determinants. $\square$

---

### Theorem `[P2]`: Exact Four-Regime Bulk MSB-Carry Artin–Mazur Zeta Theorem & Sturmian Plastic-Constant Lock

**Statement `[P]`:** Consider an odd trajectory $x_{j+1} = (q x_j + d)/2^{v_j}$ in the high-altitude regime $x_j \ge 2^{400}$, with normalized MSB-carry sequence $c_j = 1 + (\lfloor \log_2(q x_j + d) \rfloor - \lfloor \log_2 x_j \rfloor - \lfloor \log_2 q \rfloor) \in \{1, 2\}$ over a window of length $W = 64$, and let $A_{\mathrm{SFT}}(\mathbf{c}) \in \{0, 1\}^{4 \times 4}$ be the adjacency matrix of the realized length-3 carry SFT on vertices $\{11, 12, 21, 22\}$. Up to an initial phase set of measure $O(W \cdot 2^{-400})$:
1. **Carry-free $\mathbb{F}_2[t]$:** $c_j \equiv 1$, realizing only `111` $\implies \det(I - z A_{\mathrm{SFT}}) = 1 - z$, $h_{\mathrm{top}} = 0$, and Manning continued-fraction toral rate $\frac{1}{W}\ln\lambda(M_{\mathrm{CF}}(\mathbf{c})) = \ln\varphi = 0.481211825\dots$ identically.
2. **Collatz `3x + d` ($\alpha_3 = \log_2 3 - 1 \approx 0.5849625 \in (1/2, 2/3)$):** For **every** Sturmian window of length $W \ge 14$ and every initial phase $\theta_0 \in [0, 1)$, the realized 3-word set is **deterministically and identically** $\{121, 122, 212, 221\}$ (complexity $p(3) = 4$), giving the **exact plastic-constant Artin–Mazur zeta function**
   $$\det(I - z A_{\mathrm{SFT}}) = 1 - z^2 - z^3, \qquad \zeta_{\mathrm{Sturm}}(z) = \frac{1}{1 - z^2 - z^3}, \qquad h_{\mathrm{top}} = \ln \rho_P = 0.281199574\dots$$
   with zero variance and complete $d$-invariance across all odd $d$.
3. **Higher-base `5x + 1` ($\alpha_5 = \log_2 5 - 2 \approx 0.3219281 \in (0, 1/3)$) and `7x + 1` ($\alpha_7 = \log_2 7 - 2 \approx 0.8073549 \in (2/3, 1)$):** Both satisfy $\min(\alpha_q, 1-\alpha_q) < 1/3$, forbidding `22, 212` (for $q = 5$) or `11, 121` (for $q = 7$). The realized 4-word Sturmian SFT is isomorphic to $\{111, 112, 121, 211\}$, yielding the **exact supergolden-ratio Artin–Mazur zeta function**
   $$\det(I - z A_{\mathrm{SFT}}) = 1 - z - z^3, \qquad \zeta(z) = \frac{1}{1 - z - z^3}, \qquad h_{\mathrm{top}} = \ln \psi_S = 0.382245086\dots$$
   where $\psi_S = 1.465571232\dots$ is the unique real root of $x^3 - x^2 - 1 = 0$.
4. **Rate-matched `IID-Carry(a3)`:** Realizes all 8 length-3 words with probability $\approx 1 - O((1 - p_{\min})^{W-2}) > 0.95$ at $W = 64$, yielding the full 2-shift $\det(I - z A_{\mathrm{SFT}}) = 1 - 2z$, $h_{\mathrm{top}} = \ln 2 = 0.693147181\dots$ (`2.465x` higher than `3x + d`).

**Proof:** Let $\theta_j = \{\log_2 x_j\} \in [0, 1)$. For $x_j \ge 2^{400}$, $\log_2(q x_j + d) = \log_2 x_j + \log_2 q + O(2^{-400})$, so $\theta_{j+1} = (\theta_j + \alpha_q) \bmod 1 + O(2^{-400})$ where $\alpha_q = \{\log_2 q\}$, and $c_j = 1$ iff $\theta_j \in [0, 1 - \alpha_q)$ and $c_j = 2$ iff $\theta_j \in [1 - \alpha_q, 1)$.
- For $q = 3$, $\alpha_3 \in (1/2, 2/3)$ gives $1 - 2\alpha_3 < 0$ (so `11` is impossible) and $3 - 3\alpha_3 > 1$ (so `222` is impossible). The four legal 3-words partition $[0, 1)$ into half-open intervals:
  `121`: $[0, 2 - 3\alpha_3)$ (width $0.2451125$), `122`: $[2 - 3\alpha_3, 1 - \alpha_3)$ (width $2\alpha_3 - 1 = 0.1699250$), `212`: $[1 - \alpha_3, 2 - 2\alpha_3)$ (width $1 - \alpha_3 = 0.4150375$), and `221`: $[2 - 2\alpha_3, 1)$ (width $2\alpha_3 - 1 = 0.1699250$). Thus minimum interval width is $w_{\min} = 2\alpha_3 - 1 = 0.1699250$.
  By Steinhaus's Three-Distance Theorem applied to the continued-fraction convergent $p_4/q_4 = 7/12$ of $\alpha_3 = [0; 1, 1, 2, 2, 3, \dots]$, the 12 orbit points $\{\theta_0 + j\alpha_3 \bmod 1 : 0 \le j \le 11\}$ partition the unit circle into gaps of exactly two lengths: $|5\alpha_3 - 3| = 0.0751875$ and $|7\alpha_3 - 4| = 0.0947375$. Since the maximum gap $0.0947375 < 0.1699250 = w_{\min}$, **every** legal 3-word interval is hit at least once among the first 12 starting positions $j \in \{0, \dots, 11\}$, which requires window length $W \ge 12 + 2 = 14$. For the realized adjacency matrix on $\{11, 12, 21, 22\}$ (`12 -> 21, 22`, `21 -> 12`, `22 -> 21`, `11` isolated), direct cofactor expansion gives $\det(I - z A_{\mathrm{SFT}}) = 1 - z^2 - z^3$.
- For $q = 5$, $\alpha_5 < 1/3$ implies that after $c_j = 2$ ($\theta_j \ge 1 - \alpha_5$), $\theta_{j+1} \in [0, \alpha_5)$ and $\theta_{j+2} \in [\alpha_5, 2\alpha_5) \subset [0, 1 - \alpha_5)$, forcing $c_{j+1} = c_{j+2} = 1$ and forbidding `22` and `212`. By Sturmian complexity $p(3) = 4$, the exact 4 legal 3-words are $\{111, 112, 121, 211\}$ with adjacency matrix on $\{11, 12, 21\}$ giving $\det(I - z A_5) = (1 - z) - z^3 = 1 - z - z^3$. The case $q = 7$ ($\alpha_7 > 2/3$) is identical under symbol swap $1 \leftrightarrow 2$. At $W = 64$, the bounded return gap for both $\alpha_5$ and $\alpha_7$ is well below $62$, locking $100\%$ of windows onto $1 - z - z^3$.
- For $\mathbb{F}_2[t]$, $\deg((t+1)f + 1) = \deg f + 1$ identically, so $c_j \equiv 1$, $A_{\mathrm{SFT}}$ has a single self-loop at `11` ($\det = 1 - z$), and $M_{\mathrm{CF}}(\mathbf{c}) = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}^{W}$ has leading eigenvalue $\varphi^W$. $\square$

---

### Theorem `[P3]`: Exact Cyclic-Shift Dynamical Zeta Invariance, Emptiness of `3x + d (d < 0) StratA`, Bass–Ihara & Feynman–Hellmann Identities

**Statement `[P]`:**
1. *(Exact Emptiness of Negative-$d$ `3x + d` StratA)* For $q = 3$ and $d < 0$, no positive odd cycle has $x_{\min} < |d|$.
2. *(Exact Cyclic-Shift Dynamical Zeta Invariance)* Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ and let $R_s \mathbf{v}$ denote any cyclic shift by $s \in \mathbb{Z}/L\mathbb{Z}$. Then all eight dynamical zeta observables `O1..O8` — Bowen–Lanford NVG entropy $h_0 = \ln\rho(A_0)$, Ruelle pressure $P(0.5) = \ln\rho(A_{0.5})$, Ruelle equilibrium jump cost $-P'(0.5)$, Pollicott–Ruelle resonance gap $\ln(\rho_1 / |\lambda_{(2)}|)$, Ruelle–Fredholm log-determinant $\frac{1}{L}\ln|\det(I - z_* A_{0.5})|$ at $z_* = 0.5/\rho_1$, Bass–Ihara non-backtracking entropy $h_{\mathrm{NB}} = \ln\rho(B_{\mathrm{Hash}})$, Manning coupled toral rate $\frac{1}{L}\ln\lambda(M_2(\mathbf{v}))$, and 3-state cyclic empirical Ruelle gap $1 - |\lambda_2(\hat{P}_3(\mathbf{v}))|$ — are **identically invariant** under $R_s$.
3. *(Bass–Ihara & Feynman–Hellmann Identities)* For any connected cyclic NVG $G = (V, E)$ with $|V| = L$, $|E| = m > L$, degree matrix $D$, and $2m \times 2m$ Hashimoto matrix $B_{\mathrm{Hash}}$, the leading non-backtracking pole $z_1^{\mathrm{NB}} = \rho(B_{\mathrm{Hash}})^{-1} \in (0, 1)$ is the unique smallest positive root of Bass's determinant $\det(I_L - z A_0 + z^2 (D - I_L)) = 0$, and $I_L - z A_0 + z^2(D - I_L) \succ 0$ on $[0, z_1^{\mathrm{NB}})$. Furthermore, for $A_\beta = A_0 \circ e^{-\beta|\Delta v|}$ with simple Perron eigenpair $(\rho(\beta), \mathbf{u}_1(\beta))$,
   $$-\frac{d}{d\beta} \ln\rho(\beta) = \frac{\mathbf{u}_1^T (A_\beta \circ |\Delta v|) \mathbf{u}_1}{\rho(\beta)\,\|\mathbf{u}_1\|_2^2}.$$

**Proof:**
1. Suppose $x_0 = x_{\min} < |d|$ for $q = 3, d < 0$. If $3 x_0 + d \le 0$, the orbit leaves $\mathbb{Z}_{>0}$. Otherwise $0 < 3 x_0 - |d| < 2 x_0$ (since $x_0 < |d|$). Because $3 x_0 - |d|$ is even, $v_2(3 x_0 - |d|) \ge 1$, so $T_{3,d}(x_0) \le (3 x_0 - |d|)/2 < x_0$, contradicting minimality of $x_0$.
2. Cyclic visibility along arcs $(i, i+1, \dots, j) \pmod L$ depends only on relative cyclic indices, so shifting $\mathbf{v} \mapsto R_s \mathbf{v}$ conjugates $A_0$, $A_\beta$, $A_\beta \circ |\Delta v|$, and $D$ by the cyclic permutation matrix $P_s$, and conjugates $B_{\mathrm{Hash}}$ by the induced directed-edge permutation matrix; hence all spectra, determinants, and quadratic Rayleigh quotients (`O1..O6`) are unchanged. For `O7`, $M_2(R_s \mathbf{v}) = U_s^{-1} M_2(\mathbf{v}) U_s$ with $U_s = \prod_{j=0}^{s-1} L^{v_j} R^{v_{j+1}} \in \mathrm{SL}_2(\mathbb{Z})$, preserving $\mathrm{tr}(M_2)$ and $\lambda(M_2)$. For `O8`, the 3-state transition counts $\#\{j : (s_j, s_{j+1}) = (a, b)\}$ are summed over $\mathbb{Z}/L\mathbb{Z}$, leaving $\hat{P}_3(\mathbf{v})$ entrywise identical.
3. Bass's theorem gives $\det(I_{2m} - z B_{\mathrm{Hash}}) = (1 - z^2)^{m-L} \det(I_L - z A_0 + z^2(D - I_L))$. Since $B_{\mathrm{Hash}}$ is irreducible nonnegative with Perron root $\rho > 1$, $z_1^{\mathrm{NB}} = 1/\rho \in (0, 1)$ is the smallest positive root of $\det(I_L - z A_0 + z^2(D - I_L)) = 0$; at $z = 0$ the matrix is $I_L \succ 0$, so by continuity of eigenvalues it remains strictly positive definite for all $z \in [0, z_1^{\mathrm{NB}})$. Finally, differentiating $A_\beta \mathbf{u}_1 = \rho \mathbf{u}_1$ (with symmetric $A_\beta$ and normalized $\|\mathbf{u}_1\|_2 = 1$) gives $\rho'(\beta) = \mathbf{u}_1^T A_\beta' \mathbf{u}_1 = -\mathbf{u}_1^T (A_\beta \circ |\Delta v|) \mathbf{u}_1$, so $-P'(\beta) = -\rho'(\beta)/\rho(\beta)$ equals the stated quotient. $\square$

---

## 3. Exact Computational Evidence (`[C]`)

All results below are exact outputs of `replay.sh` compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` under `ulimit -v 240000` and `timeout 12s` per binary.

| Instrument | Wall Time | Peak RSS | Exit | Errors | Overflows |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `inst1_artin_mazur` | `0.014 s` | `2.4 MB` | `0` | `0` | `0` |
| `inst2_bulk_zeta` | `0.176 s` | `2.2 MB` | `0` | `0` | `0` |
| `inst3_cycle_zeta` | `8.797 s` | `4.0 MB` | `0` | `0` | `0` |
| **Total `replay.sh` (incl. build)** | **`10.533 s`** | **`4.0 MB`** | **`0`** | **`0`** | **`0`** |

### 3.1 Instrument 1 (`inst1_artin_mazur.c`): Exact Dynamical Zeta Rationality & Invariance

#### Table 1A — Bowen–Lanford SFT & Bowen Sofic Rationality (`n = 1..16`, exact `__int128`, `0` errors)

| System | Exact $\zeta(z)$ | $\rho$ | Leading Pole $z_1$ | $h_{\mathrm{top}}$ | $N_{16}$ | $P_{16}$ | $16 P_{16}/\rho^{16}$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Full 2-shift | $(1 - 2z)^{-1}$ | `2.000000000` | `0.500000000` | `0.693147181` | `65536` | `4080` | `0.996094` |
| Golden-Mean (forbid `11`) | $(1 - z - z^2)^{-1}$ | `1.618033989` | `0.618033989` | `0.481211825` | `2207` | `135` | `0.978704` |
| Collatz Sturmian-Carry (forbid `11,222`) | $(1 - z^2 - z^3)^{-1}$ | `1.324717957` | `0.754877666` | `0.281199574` | `90` | `5` | `0.889437` |
| Even shift (sofic Bowen cover) | $(1+z)/(1-z-z^2)$ | `1.618033989` | `0.618033989` | `0.481211825` | `2206` | `135` | `0.978704` |
| 3-symbol Markov (forbid `02,20`) | $(1-3z+z^2+z^3)^{-1}$ | `2.414213562` | `0.414213562` | `0.881373587` | `1331715` | `83160` | `0.999133` |

#### Table 1B — Manning Rationality for Hyperbolic $\mathrm{SL}_2(\mathbb{Z})$ Toral Maps (`n = 1..12`, `0` errors)

| Toral Automorphism | $\mathrm{tr}\,M$ | $\lambda$ | $h_{\mathrm{top}}$ | $|\mathrm{Fix}(T_M^n)|$ ($n = 1..6$) | $P_{12}$ | Direct $\mathbb{T}^2$ Enum ($n=1..8$) |
| :--- | :---: | :---: | :---: | :--- | :---: | :---: |
| Arnold Cat $M_1 = \begin{pmatrix}2&1\\1&1\end{pmatrix}$ | `3` | `2.618033989` | `0.962423650` | `1, 5, 16, 45, 121, 320` | `8610` | `0` errs (up to `2205` pts, `270` prim) |
| Toral Map $M_2 = \begin{pmatrix}3&2\\1&1\end{pmatrix}$ | `4` | `3.732050808` | `1.316957897` | `2, 12, 50, 192, 722, 2700` | `608160` | — |
| Toral Map $M_3 = \begin{pmatrix}5&2\\2&1\end{pmatrix}$ | `6` | `5.828427125` | `1.762747174` | `4, 32, 196, 1152, 6724, 39200` | `128063040` | — |

#### Table 1C — Milnor–Thurston Kneading Determinants $D(t)$ (`0` errors)

| Tent Map $T_s$ | Exact $D(t)$ | Root $t_0$ | Exact $1/s$ | $|t_0 - 1/s|$ | Direct Fix-Count Check ($n=1..6$) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| $s = 2$ (full binary) | $(1 - 2t)/(1 - t)$ | `0.500000000000000` | `0.500000000000000` | `0.00e+00` | `2, 4, 8, 16, 32, 64` (`0` errs) |
| $s = \varphi$ (period-3 crit) | $(1 - t - t^2)/(1 - t^3)$ | `0.618033988749895` | `0.618033988749895` | `1.11e-16` | `2, 4, 5, 8, 12, 19` (`0` errs) |
| $s = \sqrt{2}$ (preperiodic crit) | $(1 - 2t^2)/(1 + t)$ | `0.707106781186547` | `0.707106781186547` | `0.00e+00` | `2, 4, 2, 8, 2, 16` (`0` errs) |
| $s = \rho_P$ (period-14 crit) | $P_{14}(t)/(1 - t^{14})$ | `0.754877666246693` | `0.754877666246693` | `0.00e+00` | Exact $\frac{1}{2}\mathbb{Z}[\rho_P]$ + $(1-t^2-t^3)\mid P_{14}$ (`0` errs) |

#### Table 1D — `[P1b]` $2$-Adic Periodic Points, Mod-$2^k$ Ruelle Determinants & Prime-Affine $\mathbb{F}_p$ Invariance

- **$2$-Adic $\mathbb{Z}_2$ Periodic Points (`n = 1..12`):** Across all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), verified all $\sum_{n=1}^{12} 2^n = 8{,}190$ distinct exact $2$-adic solutions per map (`40,950` total solutions, **`0` errors**).
- **Mod-$2^k$ Weighted Ruelle Determinants ($k = 3..7$, $z = 0.6$):** Across all 5 maps and $N \in \{8, 16, 32, 64, 128\}$, $\det(I - 0.6 A_\beta(H_k^{(q,d)})) = 0.565201310764833$ matches the exact $2 \times 2$ de Bruijn determinant with `max_diff_all = 1.67e-15` (**`0` errors**).
- **Prime-Affine Schreier Graphs $\mathcal{S}_p^{(q,d)}(2)$ (`10` primes $p \in [11, 43]$, $z = 0.8$):** Exact `3`-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`) with **`0` exact polynomial/trace errors** and `max_det_diff = 3.33e-16`, alongside **`10/10` separation** from `5x+1`, `7x+1`, and Abelian `3x+p`.

---

### 3.2 Instrument 2 (`inst2_bulk_zeta.c`): 512-Bit Bulk Ruelle–Fredholm & Sturmian Carry Atlas

#### Table 2A — Channel A (Valuation Dynamical Zeta Observables, `N_win = 2,000`, `0` overflows)

| Ensemble | `A1` Manning Toral `[Z]` | `A2` 4-State SFT $h_{\mathrm{top}}$ `[Z]` | `A3` Pollicott–Ruelle Gap `[Z]` | `A4` $\ln|\det(I - \frac{1}{2}\hat{P})|$ `[Z]` |
| :--- | :---: | :---: | :---: | :---: |
| `3x+1` | `1.2528 [+0.00]` | `1.2587 [+0.00]` | `0.7852 [+0.00]` | `-0.6753 [+0.00]` |
| `3x-1` | `1.2520 [-0.29]` | `1.2584 [-0.10]` | `0.7813 [-1.73]` | `-0.6722 [+0.90]` |
| `3x+5` | `1.2543 [+0.55]` | `1.2557 [-1.18]` | `0.7808 [-1.96]` | `-0.6722 [+0.91]` |
| `3x-5` | `1.2510 [-0.66]` | `1.2595 [+0.33]` | `0.7821 [-1.38]` | `-0.6740 [+0.37]` |
| `3x+7` | `1.2538 [+0.38]` | `1.2553 [-1.34]` | `0.7841 [-0.51]` | `-0.6765 [-0.35]` |
| `3x+11` | `1.2535 [+0.27]` | `1.2578 [-0.34]` | `0.7842 [-0.47]` | `-0.6762 [-0.29]` |
| `5x+1` | `1.2563 [+1.29]` | `1.2575 [-0.46]` | `0.7841 [-0.51]` | `-0.6721 [+0.94]` |
| `7x+1` | `1.2521 [-0.25]` | `1.2566 [-0.83]` | `0.7813 [-1.71]` | `-0.6739 [+0.40]` |
| `F_2[t]` | `1.2514 [-0.52]` | `1.2571 [-0.61]` | `0.7846 [-0.28]` | `-0.6726 [+0.77]` |
| `SyncVM3(0.25)` | `1.2526 [-0.06]` | `1.2445 [-5.27]` | `0.6221 [-54.01]` | `-1.0488 [-86.56]` |
| `Geom(1/2)` | `1.2545 [+0.64]` | `1.2581 [-0.24]` | `0.7821 [-1.35]` | `-0.6775 [-0.63]` |
| `IID-Carry(a3)` | `1.2523 [-0.17]` | `1.2569 [-0.73]` | `0.7839 [-0.58]` | `-0.6744 [+0.26]` |

**Channel A Bulk $d$-Blindness:** `max |Z|` across all 5 non-`3x+1` `3x+d` maps $= 1.958 < 3.0$.

#### Table 2B — Channel B (MSB-Carry SFT Rationality, Ruelle Pressure & Manning CF Rate, `[P2]`)

| Ensemble | `B1` $h_{\mathrm{SFT}}$ (`SD`) | `B2` $P(0.5)$ `[Z]` | `B3` Manning CF `[Z]` | `1-z^2-z^3` | `1-z` | `1-z-z^3` | `1-2z` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.28120 (0.00000)` | `0.1404 [+0.00]` | `0.69862 [+0.00]` | **`2000/2000`** | `0` | `0` | `0` |
| `3x-1` | `0.28120 (0.00000)` | `0.1404 [+0.84]` | `0.69867 [+0.42]` | **`2000/2000`** | `0` | `0` | `0` |
| `3x+5` | `0.28120 (0.00000)` | `0.1404 [+0.85]` | `0.69865 [+0.29]` | **`2000/2000`** | `0` | `0` | `0` |
| `3x-5` | `0.28120 (0.00000)` | `0.1404 [-0.25]` | `0.69864 [+0.19]` | **`2000/2000`** | `0` | `0` | `0` |
| `3x+7` | `0.28120 (0.00000)` | `0.1404 [+0.43]` | `0.69864 [+0.20]` | **`2000/2000`** | `0` | `0` | `0` |
| `3x+11` | `0.28120 (0.00000)` | `0.1404 [+0.36]` | `0.69862 [+0.03]` | **`2000/2000`** | `0` | `0` | `0` |
| `5x+1` | `0.38225 (0.00000)` | `0.0934 [-390.83]` | `0.60155 [-1006.48]` | `0/2000` | `0` | **`2000`** | `0` |
| `7x+1` | `0.38225 (0.00000)` | `0.1911 [+11294.36]` | `0.79729 [+956.48]` | `0/2000` | `0` | **`2000`** | `0` |
| `F_2[t]` | `0.00000 (0.00000)` | `0.0000 [-33323.77]` | `0.48121 [-2939.43]` | `0/2000` | **`2000`** | `0` | `0` |
| `SyncVM3(0.25)` | `0.68743 (0.02668)` | `0.3246 [+496.32]` | `0.70912 [+14.60]` | `0/2000` | `0` | `0` | `1909` |
| `Geom(1/2)` | `0.69235 (0.00852)` | `0.3376 [+1191.45]` | `0.67191 [-47.79]` | `0/2000` | `0` | `0` | `1982` |
| `IID-Carry(a3)` | `0.68947 (0.01761)` | `0.3327 [+735.45]` | `0.70700 [+14.52]` | `0/2000` | `0` | `0` | `1915` |

**Channel B Bulk $d$-Blindness:** `max |Z|` across all 5 non-`3x+1` `3x+d` maps $= 0.851$, while **`12,000 / 12,000` (`100.00%`)** of `3x+d` windows lock identically onto $\zeta_{\mathrm{Sturm}}(z) = (1 - z^2 - z^3)^{-1}$!

---

### 3.3 Instrument 3 (`inst3_cycle_zeta.c`): All-413 Real Primitive Cycle Atlas

#### Self-Audits & Positive Control (`0` errors)
- **Exact Canonical Census:** `413` primitive cycles ($L \ge 5$, $x_{\min} \le 200{,}000$, $\gcd(q, d) = \gcd(x_{\min}, d) = 1$), `0` cycles in `3x+d (d<0) StratA`, `120` cycles in pooled `3x+d ALL StratB`.
- **Bass–Ihara Determinant Audit (`413` cycles + `222` dense $2m \times 2m$ $L \le 10$ checks):** `max_res = 8.58e-15`, `errs = 0`.
- **Lanczos + Cholesky vs Dense Householder + QL (`413` cycles):** `max_err = 2.00e-15`, `errs = 0`.
- **Feynman–Hellmann $-P'(0.5)$ Identity (`413` cycles):** `max_err = 8.45e-10`, `errs = 0`.
- **Exact Cyclic-Rotation Invariance (`6,017` non-trivial shifts $\times$ `8` obs = `48,136` checks):** `max_err = 2.27e-11`, `errs = 0`.
- **Arrangement Sensitivity & Sorted-Multiset Positive Control (vs $\mathcal{P}(\mathbf{v})$):** **`8/8` sensitive**, `O1 = +39.31σ`, `O2 = +26.94σ`, `O3 = +3.58σ`, `O4 = +9.14σ`, `O5 = +4.20σ`, `O6 = +36.69σ`, `O7 = +50.88σ`, `O8 = -33.05σ` (`min |Z_pos| = 3.58σ`, `max |Z_pos| = 50.88σ`).

#### Table 3A — Null 1: Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (Stouffer $Z$, Bonferroni $\alpha = 0.01$ threshold `3.574`)

| Disjoint Stratum (`n`) | `O1(h_NVG)` | `O2(P_0.5)` | `O3(-P'05)` | `O4(PRGap)` | `O5(lnDet)` | `O6(h_NB)` | `O7(ManM2)` | `O8(P3Gap)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+1.35` | `+1.44` | `-0.82` | `+0.52` | `+2.18` | `+1.31` | `+0.74` | `-0.57` |
| `3x+d (d>0) StratB` (`41`) | `-0.55` | `-0.29` | `+0.58` | `-0.82` | `+0.16` | `-0.56` | `-0.71` | `+0.56` |
| `3x+d (d<0) StratB` (`79`) | `-0.21` | `+0.20` | `-0.79` | `+1.16` | `+0.81` | `-0.28` | `-0.52` | `-1.51` |
| `5x+d (d>0) StratA` (`34`) | `+0.41` | `+0.66` | `-0.11` | `+1.47` | `+1.00` | `+0.41` | `-0.06` | `-1.73` |
| `5x+d (d>0) StratB` (`74`) | `-0.10` | `+0.25` | `+0.64` | `-0.83` | `-0.64` | `-0.21` | `+0.69` | `-0.04` |
| `5x+d (d<0) ALL` (`31`) | `+0.66` | `+1.00` | `+0.90` | `+0.48` | `+1.20` | `+0.62` | `+1.06` | `-0.19` |
| `7x+d (d>0) ALL` (`16`) | `+0.50` | `+0.61` | `+0.71` | `+0.74` | `+0.83` | `+0.48` | `+0.97` | `-1.21` |
| `7x+d (d<0) ALL` (`46`) | `+1.40` | `+1.88` | `-0.88` | `-0.10` | `+0.06` | `+1.39` | `+1.14` | `+1.99` |
| **Pooled `3x+d ALL StratB` (`120`)** | **`-0.49`** | **`-0.01`** | **`-0.30`** | **`+0.46`** | **`+0.75`** | **`-0.56`** | **`-0.83`** | **`-0.91`** |

#### Table 3B — Null 2: Exact Fixed-Sum Composition Null $\mathcal{G}(L, S)$ (Stouffer $Z$, threshold `3.574`)

| Disjoint Stratum (`n`) | `O1(h_NVG)` | `O2(P_0.5)` | `O3(-P'05)` | `O4(PRGap)` | `O5(lnDet)` | `O6(h_NB)` | `O7(ManM2)` | `O8(P3Gap)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `+1.57` | `+1.19` | `-1.41` | `+1.03` | `+2.16` | `+1.46` | `-0.81` | `-0.71` |
| `3x+d (d>0) StratB` (`41`) | `-0.28` | `-1.21` | `-0.41` | `-1.46` | `-0.72` | `-0.27` | `-1.65` | `+0.73` |
| `3x+d (d<0) StratB` (`79`) | `-1.18` | `-0.10` | `-1.04` | `+0.56` | `+0.27` | `-1.20` | `+0.24` | `-1.02` |
| `5x+d (d>0) StratA` (`34`) | `+1.69` | `+0.13` | `-0.01` | `+1.24` | `+0.87` | `+1.71` | `-1.78` | `-1.96` |
| `5x+d (d>0) StratB` (`74`) | `-1.35` | `+0.72` | `+0.57` | `+0.25` | `+0.32` | `-1.37` | `+1.35` | `+0.03` |
| `5x+d (d<0) ALL` (`31`) | `+0.70` | `+1.00` | `-1.52` | `-0.06` | `+1.03` | `+0.59` | `-0.36` | `+0.05` |
| `7x+d (d>0) ALL` (`16`) | `+0.31` | `-0.02` | `+0.13` | `+0.51` | `+1.16` | `+0.31` | `+0.15` | `-0.67` |
| `7x+d (d<0) ALL` (`46`) | `+1.51` | `+2.06` | `-0.27` | `+1.61` | `+1.49` | `+1.50` | `+1.69` | `+0.65` |
| **Pooled `3x+d ALL StratB` (`120`)** | **`-1.12`** | **`-0.79`** | **`-1.08`** | **`-0.41`** | **`-0.20`** | **`-1.13`** | **`-0.77`** | **`-0.40`** |

**Outlier Diagnostics:** Across all `128` stratum-observable-null cells, **`0 / 128` exceed `3.574`** (`max |Z_128| = 2.176`, occurring at `3x+d (d>0) StratA`, `O5(lnDet)` under $\mathcal{P}(\mathbf{v})$ — completely consistent with the expected maximum of 128 standard normal draws $\approx \sqrt{2 \ln 128} \approx 3.11$). Across pooled `3x+d ALL StratB`, **`0 / 16` exceed threshold** (`max |Z| = 1.128`). Individual single-cycle extremes (e.g., `O7 = -4.90` on `q=3, d=+137, xmin=503, L=18, S=29` under $\mathcal{G}(L, S)$) reflect ordinary finite-sample variance across $413 \times 8 \times 2 = 6{,}608$ single-cycle tests and cancel completely upon Stouffer aggregation.

---

## 4. Epistemic Audit & Structural Interpretation

1. **`[P]` Exact Algebraic Separation of Base $q$ and Carries vs Total $d$-Blindness:** Dynamical zeta functions cleanly separate carry-bearing arithmetic from carry-free $\mathbb{F}_2[t]$ ($1 - z$ vs $1 - z^2 - z^3$), cleanly separate base $q = 3$ from $q \in \{5, 7\}$ (plastic constant $\rho_P$ vs supergolden ratio $\psi_S$), and cleanly separate deterministic Sturmian carry rotations from rate-matched IID carries (`2.452x` entropy gap). However, **every single local and bulk dynamical zeta invariant is structurally blind to the additive parameter $d$**: identically on $\mathbb{Z}_2$ (`[P1b]`), identically on $\mathbb{F}_p$ for $p \nmid 2qd$ (`[P1b]`), and up to $O(2^{-400})$ in high-altitude bulk trajectories (`[P2]`).
2. **`[R]` Elimination Filter Test `500` Verdict:** On real primitive cycles, none of the eight exact cyclic-invariant Artin–Mazur, Ruelle–Fredholm, Pollicott–Ruelle, Bass–Ihara, or Manning dynamical zeta invariants detects any non-random arrangement structure beyond the fixed multiset $\mathcal{P}(\mathbf{v})$ or fixed sum $\mathcal{G}(L, S)$ (`0 / 128` hits, `max |Z_128| = 2.176`, `0 / 16` pooled `3x+d StratB` hits, `max |Z| = 1.128`), despite massive positive-control power (`+50.88σ`). Continent `C473` is therefore **closed and refuted `[R]`** as a cycle-elimination filter for `3x + 1`.
3. **`[H]` Open Structural Note:** The exact divisibility $(1 - t^2 - t^3) \mid P_{14}(t)$ for the plastic-constant tent map $T_{\rho_P}$ links the Collatz MSB-carry SFT denominator $1 - z^2 - z^3$ directly to a periodic critical orbit in $\frac{1}{2}\mathbb{Z}[\rho_P]$, illustrating how Sturmian carry dynamics live naturally inside algebraic Pisot/plastic dynamical zeta families — a purely multiplicative-base ($q = 3$) phenomenon independent of $d$ and of integer cycle existence.

---

## Part II: Continent `C474` (Test `501`) — Fukaya Categories & Homological Mirror Symmetry on $T^2$

# Wave 202A-B (`C474`, Elimination Filter Test `501`): Fukaya Categories, Homological Mirror Symmetry on $T^2$, Exact Lagrangian Floer $A_\infty$-Products ($\mu^2, \mu^3$), Seidel Spherical Twists & Symplectic Action Spectra Applied to $T_{q,d}$

**Verdict: `[R]` (Refuted / Eliminated as a Collatz Cycle-Obstruction or `3x+1`-vs-`3x+d` Discriminator)**  
**Epistemic Legend:** `[P]` Proved (complete self-contained proof below) | `[C]` Exact or machine-precision verified computation | `[R]` Refuted/eliminated mechanism | `[H]` Open structural observation.

---

## Executive Summary

We construct and audit a strictly orthogonal symplectic-categorical framework for the accelerated Collatz map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ built on **Polishchuk–Zaslow Homological Mirror Symmetry (HMS)** $D^b\mathcal{F}(T^2, \omega) \simeq D^b\mathrm{Coh}(E_\tau)$, **exact holomorphic-triangle ($\mu^2$) and indefinite-theta quadrilateral ($\mu^3$) $A_\infty$-products**, **Seidel spherical twists** $T_L \in \mathrm{Aut}(D^b\mathcal{F}(T^2)) \twoheadrightarrow \mathrm{SL}(2, \mathbb{Z})$, and **Dimitrov–Haiden–Katzarkov–Kontsevich (DHKK) categorical entropy** $h_{\mathrm{cat}}(\Phi) = \lim_{n\to\infty}\frac{1}{n}\ln \mathrm{rk}\,HF^*(G, \Phi^n(G))$.

All three standalone strict-C11 instruments (`inst1_fukaya_hms.c`, `inst2_bulk_fukaya.c`, `inst3_cycle_fukaya.c`) compile cleanly under `-O2 -Wall -Wextra -Werror -std=c11` and pass every mathematical identity, self-audit, invariance check, and positive control with **`0` errors** in **`4.97 s`** total wall time (`ulimit -v 240000`, `timeout 12s` per binary).

| Pillar | Core Result | Epistemic Tag | Quantitative Audit |
| :--- | :--- | :---: | :--- |
| **HMS $T^2$ Foundation** | Exact Floer $\chi$, $\mu^2$ associativity (Riemann quartic theta), non-formal $\mu^3$ indefinite signature-$(1,1)$ theta series, $k=4$ $A_\infty$-relation, strict Massey witness, Seidel braid & $\mu^2$-covariance | `[P]`, `[C]` | $\mu^2$ assoc err $1.84\times 10^{-15}$; $k=4$ $A_\infty$ err $4.71\times 10^{-16}$; Massey norm $0.3311 > 0$; $\mu^2$ twist covariance err $0.00\times 10^0$ |
| **2-Adic Ruler Monodromy (`[P1a]`)** | Exact cyclic-shift conjugacy of Seidel-twist monodromy $\Phi_k(q, d)$ across all odd $(q,d)$ for $k=3\dots 7$ | `[P]`, `[C]`, `[R]` | `5/5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) exact 256-bit integer `tr`, `conj`, `det=1` equality; blind to both $q$ and $d$ |
| **Prime-Affine Schreier (`[P1b]`)** | Exact $\mathbb{F}_p^\times$-scaling similarity on $2p\times 2p$ Schreier–Fukaya transfer operators across $10$ primes $p\in[11,43]$ | `[P]`, `[C]`, `[R]` | `10/10` exact `3x+1 == 3x-1 == 3x+5`; `10/10` separation vs `5x+1`, `7x+1`, and Abelian `3x+p`; $d$-blind for $p\nmid d$ |
| **512-Bit Bulk Dynamics (`[P2]`)** | Exact $\mathbb{F}_2[t]$ parabolic lock ($h_{\mathrm{cat}}\equiv 0$), Sturmian Channel-B plateau ($\alpha_q = \{\log_2 q\}$), and bulk $d$-blindness across `12` ensembles $\times$ `2,000` windows ($W=64$) | `[P]`, `[C]`, `[R]` | `0` overflows, `0` step errors; `0/160,000` coupled `3x+d` mismatches; max sibling $|t|=2.53$; `3x+1` vs `IID-Carry(a3)` $t=+150.76$; vs `F2[t]` $t=+9752.84$; Ch-A vs `SyncVM3(0.25)` $t=+43.28$ |
| **413-Cycle Primitive Atlas (`[P3]`)** | `8` cyclic-invariant Fukaya/HMS/$\mu^2$/$\mu^3$/DHKK observables across all `11` non-empty disjoint strata $\times$ `2` nulls (`176` cells) + pooled `3x±d ALL StratB` (`120` cycles) | `[P]`, `[C]`, `[R]` | `0/6,017` shift errors ($\max\Delta = 2.22\times 10^{-15}$); `8/8` sorted positive control ($14.5\sigma$–$54.9\sigma$); **`0/176` Bonferroni hits** ($\max|Z|_{\mathcal{P}}=2.78$, $\max|Z|_{\mathcal{G}}=2.39$; pooled `3x±d StratB` $\max|Z|=1.22$) |

**Bottom Line (`[R]`):** Every algebraic, bulk, and periodic-orbit signature produced by $T^2$ Fukaya $A_\infty$-products, Seidel spherical twists, and DHKK categorical entropy reduces completely to known mechanisms: 2-adic ruler-word cyclic shifts (`[P1a]`), $\mathbb{F}_p^\times$-scaling conjugacy (`[P1b]`), Archimedean Sturmian MSB carries of slope $\{\log_2 q\}$ (`[P2]`), and multiset/composition statistics on primitive cycles (`[P3]`). No `3x+1`-specific or cycle-obstructing symplectic-categorical invariant survives control testing.

---

## 1. Exact Polishchuk–Zaslow $T^2$ Fukaya $A_\infty$-Category & Seidel Twists (`[P0]`, `[C]`)

### 1.1 Affine Lagrangians, Floer Euler Characteristic, and Holomorphic-Triangle $\mu^2$ (`[P0a]`)

Consider the flat symplectic 2-torus $(T^2 = \mathbb{R}^2/\mathbb{Z}^2, \omega = A\,dx\wedge dy)$ with complexified Kähler parameter $\tau = B + i A \in \mathbb{H}$ ($A > 0$). A special (affine) Lagrangian object $L = L(p, q; c, \beta)$ with primitive homology class $v = (p, q) \in \mathbb{Z}^2$ ($\gcd(p, q) = 1$), affine shift $c \in \mathbb{R}$, and flat $U(1)$ holonomy $e^{2\pi i \beta}$ has universal-cover lifts
$$L + \mathbb{Z}^2 = \{ (x, y) \in \mathbb{R}^2 : q x - p y = c + m,\ m \in \mathbb{Z} \}.$$
Under Polishchuk–Zaslow HMS $D^b\mathcal{F}(T^2, \omega) \simeq D^b\mathrm{Coh}(E_\tau)$, $L(p, q; c, \beta)$ corresponds to a semistable bundle/sheaf of rank $p$, degree $q$, and slope $\lambda = q/p$.

**Theorem `[P0a]` (Exact $\mu^2$ Holomorphic-Triangle Area & Theta Sum).**  
*Let $L_1, L_2, L_3$ be three transverse affine Lagrangians with pairwise symplectic intersection numbers $\Delta_{ij} := p_i q_j - q_i p_j > 0$ (strictly increasing slopes $\lambda_1 < \lambda_2 < \lambda_3$). Choose Bézout integers $(u_i, v_i)$ with $q_i u_i - p_i v_i = 1$, indexing $HF^0(L_i, L_j)$ canonically by $k_{ij} \in \{0, \dots, \Delta_{ij}-1\}$ corresponding to the coset $(m_i, m_j) = (0, k_{ij}) \in \mathbb{Z}^2 / M_{ij}\mathbb{Z}^2$. Then every embedded holomorphic triangle with boundary $(L_1, L_3, L_2)$ in counterclockwise order and vertices $(k_{12}, k_{23}, k_{13})$ corresponds to an integer $m_3 \in \mathbb{Z}$ satisfying the CRT system*
$$m_3 \equiv k_{13} \pmod{\Delta_{13}}, \qquad m_3 \equiv k_{23} + k_{12}(q_3 u_2 - p_3 v_2) \pmod{\Delta_{23}},$$
*has exact Euclidean area and $U(1)$ boundary holonomy*
$$\mathrm{Area}(\triangle) = \frac{D^2}{2\,\Delta_{12}\Delta_{23}\Delta_{13}}, \qquad \mathrm{Hol}(\partial\triangle) = \exp\!\left(2\pi i D\,\frac{\Delta_{23}\beta_1 - \Delta_{13}\beta_2 + \Delta_{12}\beta_3}{\Delta_{12}\Delta_{23}\Delta_{13}}\right),$$
*where $D = \Delta_{23} c_1 - \Delta_{13}(c_2 + k_{12}) + \Delta_{12}(c_3 + m_3)$. Consequently $\langle \mu^2(e_{k_{23}}, e_{k_{12}}), e_{k_{13}}\rangle = \sum_{m_3} \exp(2\pi i \tau\,\mathrm{Area}(\triangle))\,\mathrm{Hol}(\partial\triangle)$ is an exact Jacobi theta constant.*

*Proof.* Fix the universal-cover lift $(m_1, m_2) = (0, k_{12})$ of $P_{12} = \ell_1 \cap \ell_2$ (which exhausts $\mathbb{Z}^2$-translation equivalence). The line $\ell_3: q_3 x - p_3 y = c_3 + m_3$ hits $P_{13} \in [k_{13}]$ iff $(0, m_3) - (0, k_{13}) \in M_{13}\mathbb{Z}^2 \iff \Delta_{13} \mid (m_3 - k_{13})$, since $M_{13}(p_1, q_1)^T = (0, \Delta_{13})^T$. Similarly, subtracting $k_{12} M_{23}(u_2, v_2)^T = (k_{12}, k_{12}(q_3 u_2 - p_3 v_2))^T$ reduces $(k_{12}, m_3)$ to $(0, m_3 - k_{12}(q_3 u_2 - p_3 v_2))$, giving the second congruence mod $\Delta_{23}$. Writing $P_{13} - P_{12} = t_1 (p_1, q_1)$ and $P_{23} - P_{12} = t_2 (p_2, q_2)$ and evaluating $q_2 x - p_2 y$ at $P_{13}$ and $q_3 x - p_3 y$ at $P_{12}$ yields
$$t_1 = \frac{D}{\Delta_{12}\Delta_{13}}, \qquad t_2 = \frac{D}{\Delta_{12}\Delta_{23}}, \qquad t_3 = \frac{D}{\Delta_{13}\Delta_{23}}$$
via the Plücker identity $\Delta_{23}(p_1,q_1) - \Delta_{13}(p_2,q_2) + \Delta_{12}(p_3,q_3) = 0$. Therefore $\mathrm{Area}(\triangle) = \frac{1}{2}(P_{13}-P_{12}) \times (P_{23}-P_{12}) = \frac{1}{2} t_1 t_2 \Delta_{12} = D^2 / (2\Delta_{12}\Delta_{23}\Delta_{13}) \ge 0$, which is strictly positively oriented for both $D > 0$ and $D < 0$, and the boundary holonomy phase along $P_{12} \xrightarrow{L_1} P_{13} \xrightarrow{L_3} P_{23} \xrightarrow{L_2} P_{12}$ is $\beta_1 t_1 - \beta_2 t_2 + \beta_3 t_3$. $\blacksquare$

### 1.2 Non-Formal Higher Product $\mu^3$ & Indefinite Signature-$(1,1)$ Theta Series (`[P0b]`)

For four affine Lagrangians $(L_0, L_1, L_2, L_3)$ with slopes ordered $\lambda_0 < \lambda_2 < \lambda_3 < \lambda_1$, the Maslov degrees of morphisms are $|x_{01}| = 0$, $|x_{12}| = 1$, $|x_{23}| = 0$, and output $|x_{03}| = 0$ (matching $\deg(\mu^3) = 2 - 3 = -1$).

**Theorem `[P0b]` (Polishchuk Quadrilateral Cone Sum & Non-Formality).**  
*For $\lambda_0 < \lambda_2 < \lambda_3 < \lambda_1$, the interior angles of a counterclockwise convex quadrilateral $P_{01} \xrightarrow{L_0} P_{03} \xrightarrow{L_3} P_{23} \xrightarrow{L_2} P_{12} \xrightarrow{L_1} P_{01}$ sum identically to $2\pi$. Parameterizing the four edges by $P_{03}-P_{01} = s_0 v_0$, $P_{23}-P_{03} = s_3 v_3$, $P_{23}-P_{12} = s_2 v_2$, and $P_{12}-P_{01} = s_1 v_1$, the quadrilateral area is an indefinite quadratic form of signature $(1, 1)$ that is strictly positive definite on the open cones $C_+ = \{s_0, s_1, s_2, s_3 > 0\}$ and $C_- = \{s_0, s_1, s_2, s_3 < 0\}$. The signed cone sum*
$$\langle \mu^3(e_{k_{23}}, e^*_{k_{21}}, e_{k_{01}}), e_{k_{03}}\rangle = \sum_{(m_2, m_3) \in C_+ \cup C_-} \mathrm{sgn}(s_0)\, \exp\!\Big(2\pi i \tau\,\mathrm{Area}(Q) + 2\pi i (\beta_0 s_0 + \beta_3 s_3 - \beta_2 s_2 - \beta_1 s_1)\Big)$$
*converges exponentially and satisfies the $k=4$ $A_\infty$-relation on any five Lagrangians $\lambda_0 < \lambda_2 < \lambda_3 < \lambda_4 < \lambda_1$:*
$$\mu^2\big(x_{34}, \mu^3(x_{23}, x_{12}, x_{01})\big) - \mu^3\big(\mu^2(x_{34}, x_{23}), x_{12}, x_{01}\big) + \mu^3\big(x_{34}, \mu^2(x_{23}, x_{12}), x_{01}\big) = 0.$$

*Proof.* Under $\lambda_0 < \lambda_2 < \lambda_3 < \lambda_4 < \lambda_1$, the remaining two terms of the $k=4$ $A_\infty$-equation vanish identically by Maslov degree obstruction: $HF^1(L_0, L_2) = 0 \implies \mu^2(x_{12}, x_{01}) = 0$, and $HF^0(L_1, L_4) = 0 \implies \mu^3(x_{34}, x_{23}, x_{12}) = 0$. The remaining three terms correspond to the three codimension-1 boundary degenerations of the 1-dimensional moduli space of holomorphic 5-gons bounded by $(L_0, L_4, L_3, L_2, L_1)$, with Seidel Koszul signs $(+1, -1, +1)$. $\blacksquare$

### 1.3 Seidel Spherical Twists & Symplectic-Action Covariance (`[P0c]`)

For any primitive $L = L(p, q)$, its Seidel spherical twist acts on $K_0(D^b\mathcal{F}(T^2)) \cong H_1(T^2, \mathbb{Z})$ by the Picard–Lefschetz matrix
$$T_L(w) = w + \langle w, v \rangle v = \begin{pmatrix} 1 + pq & -p^2 \\ q^2 & 1 - pq \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z}).$$
For any pair with $|\langle v_a, v_b \rangle| = 1$, $T_{L_a} T_{L_b} T_{L_a} = T_{L_b} T_{L_a} T_{L_b}$. Moreover, since any $g \in \mathrm{SL}(2, \mathbb{Z})$ preserves $\det[\vec{x}, \vec{v}_j] = q_j x - p_j y$ and $\Delta_{ij} = \det[\vec{v}_i, \vec{v}_j]$, the affine shifts $c_j$, integer indices $m_j$, determinant $D$, and triangle area $\mathrm{Area}(\triangle)$ are **identically invariant** under $g$, guaranteeing exact $\mu^2$-covariance. By Dimitrov–Haiden–Katzarkov–Kontsevich (DHKK), the categorical entropy of $\Phi \in \mathrm{Aut}(D^b\mathcal{F}(T^2))$ with split generator $G = L_0 \oplus L_1$ equals $h_{\mathrm{cat}}(\Phi) = \lim_{n\to\infty}\frac{1}{n}\ln \mathrm{rk}\,HF^*(G, \Phi^n(G)) = \ln\rho(M_\Phi)$.

### 1.4 Machine-Precision Verification (`[C]`, Instrument 1 Section 1)

- **Floer $\chi$ vs. Brute-Force Torus Intersections:** `6/6` pairs exact (`0` errors), including non-unit ranks $(2,1),(3,1),(2,3),(3,4),(5,7)$.
- **Polishchuk–Zaslow $\mu^2$ Associativity:** `151` complex tensor equations across `3` slope quadruples and `3` complex moduli $\tau \in \{i,\ 0.17+0.85i,\ -0.31+1.23i\}$ with non-zero shifts $c_j$ and flat holonomies $\beta_j$: **`max_err = 1.839e-15`**.
- **Polishchuk $\mu^3$ & $k=4$ $A_\infty$-Relation:** `60` complex tensor equations on $L_0=(1,0) < L_2=(1,1) < L_3=(1,2) < L_4=(1,3) < L_1=(1,5)$ at $\tau = 0.17 + 0.85i$: **`max|mu^3| = 0.846707`**, **`k=4 A_inf max_err = 4.710e-16`**.
- **Strict Non-Zero Massey Product Witness:** Choosing $v \in \ker(\mu^2(e_0^{(23)}, \cdot): HF^1(L_1, L_2) \to HF^1(L_1, L_3))$ (dimension $4 - 3 = 1$), both binary compositions vanish ($\mu^2(x_{12}, x_{01}) \equiv 0$, $\|\mu^2(e_0^{(23)}, v)\| = 1.309 \times 10^{-16}$), while the Massey product is strictly non-zero: **`||<e_0, v, e_0>|| = 0.331075 > 0`**.
- **Seidel Twists & DHKK Entropy:** `5/5` braid relations exact; $\mu^2$ covariance under $T_{L_1} T_{L_0}^{-1}$ **`max_err = 0.000e+00`**; elliptic `rk(30)=2` ($h_{\mathrm{cat}}=0$), parabolic `rk(30)=62` ($h_{\mathrm{cat}}=0$), pseudo-Anosov $W(1)$ `h(400) = 0.964021` vs. exact $\ln\frac{3+\sqrt{5}}{2} = 0.962424$.

---

## 2. Algebraic Rigidity Theorems (`[P1a]`, `[P1b]`, `[C]`, `[R]`)

### 2.1 2-Adic Ruler-Word Fukaya Twist Monodromy Rigidity (`[P1a]`)

For any odd $q, d$ and level $k \ge 2$, order the odd residues $(\mathbb{Z}/2^k\mathbb{Z})^\times$ by $x_j = 2j + 1$ ($j = 0, \dots, 2^{k-1}-1$) and define the truncated 2-adic valuation ruler word $v_j^{(k)}(q, d) = \min(k, v_2(q(2j+1) + d))$. Assign each valuation $v \ge 1$ the pseudo-Anosov Seidel-twist generator
$$W(v) := T_{L_1}^v T_{L_0}^{-1} = \begin{pmatrix} 1 & 0 \\ v & 1 \end{pmatrix}\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ v & v+1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z}_{\ge 0}),$$
and form the ruler-word monodromy $\Phi_k(q, d) := \prod_{j=0}^{2^{k-1}-1} W(v_j^{(k)}(q, d))$.

**Theorem `[P1a]` (Universal 2-Adic Ruler-Word Conjugacy).**  
*For every odd $q, d$ and every integer $k \ge 2$, the ruler word $(v_j^{(k)}(q, d))_{j=0}^{2^{k-1}-1}$ is an exact cyclic shift of the canonical ruler word $R_k(j) = \min(k, 1 + v_2(j))$ (with $R_k(0) = k$) by $j_0 \equiv -\frac{q+d}{2} q^{-1} \pmod{2^{k-1}}$. Consequently, $\Phi_k(q, d)$ is conjugate in $\mathrm{Aut}(D^b\mathcal{F}(T^2)) \twoheadrightarrow \mathrm{SL}(2, \mathbb{Z})$ to $\Phi_k^{\mathrm{can}} = \prod_{j=0}^{2^{k-1}-1} W(R_k(j))$ via the explicit prefix twist $U = \prod_{j=0}^{j_0-1} W(v_j^{(k)}(q, d))$:*
$$U\,\Phi_k^{\mathrm{can}} = \Phi_k(q, d)\,U.$$
*In particular, $\mathrm{tr}\,\Phi_k(q, d)$, $h_{\mathrm{cat}}(\Phi_k(q, d))$, and $\mathrm{rk}\,HF^*(\mathrm{id}, \Phi_k(q, d)) = |\mathrm{tr}\,\Phi_k - 2|$ are strictly identical across all odd $(q, d)$.*

*Proof.* Since $q$ and $d$ are odd, $c := (q + d)/2 \in \mathbb{Z}$, and $q(2j + 1) + d = 2(q j + c)$. Because $q$ is odd, $q$ is invertible mod $2^{k-1}$, so $j_0 \equiv -c q^{-1} \pmod{2^{k-1}}$ is unique and $q j + c \equiv q(j - j_0) \pmod{2^{k-1}}$. Multiplication by the 2-adic unit $q$ preserves $v_2$, giving $v_2(q(2j+1)+d) = 1 + v_2(j - j_0)$ whenever $j \not\equiv j_0 \pmod{2^{k-1}}$, and $\ge k$ at $j = j_0$. Truncating at $k$ yields $v_j^{(k)}(q, d) = R_k((j - j_0) \bmod 2^{k-1})$. Splitting $\Phi_k(q, d) = U V$ with $V = \prod_{j=j_0}^{2^{k-1}-1} W(v_j^{(k)})$ gives $\Phi_k^{\mathrm{can}} = V U$, hence $U \Phi_k^{\mathrm{can}} = U V U = \Phi_k(q, d) U$. $\blacksquare$

**Exact 256-Bit Verification (`[C]`, Instrument 1 Section 2):** Tested across all `5` maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` for $k = 3, 4, 5, 6, 7$ (`u256` exact arithmetic, `0` overflows):

| Level $k$ | Word Length $2^{k-1}$ | DHKK $h_{\mathrm{cat}}(\Phi_k)$ | 5-Map Exact `u256` Trace | 5-Map Exact Conjugacy $U\Phi_k^{\mathrm{can}} = \Phi_k U$ | Exact $\det = 1$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $3$ | $4$ | $4.851969$ | `EXACT (5/5)` | `EXACT (5/5)` | `EXACT (5/5)` |
| $4$ | $8$ | $9.914526$ | `EXACT (5/5)` | `EXACT (5/5)` | `EXACT (5/5)` |
| $5$ | $16$ | $20.002916$ | `EXACT (5/5)` | `EXACT (5/5)` | `EXACT (5/5)` |
| $6$ | $32$ | $40.153896$ | `EXACT (5/5)` | `EXACT (5/5)` | `EXACT (5/5)` |
| $7$ | $64$ | $80.436733$ | `EXACT (5/5)` | `EXACT (5/5)` | `EXACT (5/5)` |

### 2.2 Prime-Affine Schreier Lagrangian-Twist Rigidity (`[P1b]`)

For an odd prime $p \nmid 2q$, define the prime-affine Schreier generators $A_1^{(q, d)}(x) = 2^{-1}(qx + d) \bmod p$ and $b(x) = 2^{-1} x \bmod p$ on $\mathbb{F}_p$, and lift them to the $2p \times 2p$ integer Schreier–Fukaya transfer operator on $\mathbb{C}[\mathbb{F}_p] \otimes K_0(D^b\mathcal{F}(T^2))$:
$$\mathcal{T}_p(q, d) := P\big(A_1^{(q, d)}\big) \otimes T_{L_1} + P(b) \otimes T_{L_0}^{-1} \in M_{2p}(\mathbb{Z}_{\ge 0}).$$

**Theorem `[P1b]` (Prime-Affine $d$-Invariance & Abelian/Multiplier Separation).**  
*For every prime $p \nmid 2q$ and every unit $d \in \mathbb{F}_p^\times$, let $\sigma_d \in \mathrm{GL}(\mathbb{C}[\mathbb{F}_p])$ be the permutation matrix of $x \mapsto d x \bmod p$. Then*
$$(\sigma_d \otimes I_2)\,\mathcal{T}_p(q, 1)\,(\sigma_d^{-1} \otimes I_2) = \mathcal{T}_p(q, d).$$
*Hence all trace moments $\mathrm{tr}(\mathcal{T}_p(q, d)^m)$ ($m \ge 1$) and the full spectrum of $\mathcal{T}_p(q, d)$ are strictly independent of $d \in \mathbb{F}_p^\times$. When $p \mid d$ (e.g., `3x+p`), $A_1^{(q, 0)}$ and $b$ commute (Abelian degeneration), breaking conjugacy.*

*Proof.* For every $x \in \mathbb{F}_p$, $\sigma_d(A_1^{(q, 1)}(\sigma_d^{-1}(x))) = d \cdot 2^{-1}(q d^{-1} x + 1) = 2^{-1}(q x + d) = A_1^{(q, d)}(x)$, while $\sigma_d(b(\sigma_d^{-1}(x))) = d \cdot 2^{-1} d^{-1} x = 2^{-1} x = b(x)$. Thus $\sigma_d P(A_1^{(q, 1)}) \sigma_d^{-1} = P(A_1^{(q, d)})$ and $\sigma_d P(b) \sigma_d^{-1} = P(b)$, yielding exact matrix similarity on the tensor product. $\blacksquare$

**Exact Verification (`[C]`, Instrument 1 Section 3):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (none dividing $1, -1, 5$), exact matrix similarity $(\sigma_d \otimes I_2)\mathcal{T}_p(3, 1) = \mathcal{T}_p(3, d)(\sigma_d \otimes I_2)$ holds with `0` entry discrepancies, and the 10-moment trace vector $(\mathrm{tr}\,\mathcal{T}_p^m)_{m=1}^{10}$ satisfies:
- **`3x+1 == 3x-1 == 3x+5`:** `10/10` primes exact across all 10 moments.
- **Separation from `5x+1`, `7x+1`, and Abelian `3x+p`:** **`10/10`**, **`10/10`**, and **`10/10`** primes strictly separated (e.g., at $p=11$: $\mathrm{tr}_{10}(3x+1) = 56{,}870$, $\mathrm{tr}_{10}(5x+1) = 58{,}520$, $\mathrm{tr}_{10}(7x+1) = 59{,}090$, $\mathrm{tr}_{10}(3x+11) = 238{,}150$; at $p=23$: $45{,}520$ vs. $59{,}050$ vs. $57{,}820$ vs. $356{,}710$).

---

## 3. High-Altitude 512-Bit Bulk Fukaya Dynamics (`[P2]`, `[C]`, `[R]`)

### 3.1 Channel A (2-Adic Valuation) and Channel B (MSB-Carry) Fukaya Construction

On `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows of length $W = 64$ (computed in exact 1024-bit integer arithmetic with `0` overflows and `0` step-verification errors):
- **Channel A** maps valuations $v_j$ to $W(v_j) = T_{L_1}^{v_j} T_{L_0}^{-1}$, measuring:
  - `h_cat_A`: DHKK categorical entropy $\frac{1}{W}\ln\rho(\prod_{j=0}^{W-1} W(v_j))$,
  - `hf_dif_A`: Mean consecutive Floer-cohomology intersection rank $\frac{1}{W-1}\sum_{j=0}^{W-2}\mathrm{rk}\,HF^*(T_{L_1}^{v_j} L_0, T_{L_1}^{v_{j+1}} L_0) = \frac{1}{W-1}\sum |v_{j+1} - v_j|$ (exact i.i.d. $\mathrm{Geom}(1/2)$ expectation $4/3 = 1.33333$, dropping to $1.00000$ under `SyncVM3(0.25)` persistence),
  - `mu2_A`: Mean stepwise Polishchuk–Zaslow $\mu^2$ log-action $-\ln|\mu^2(L_0, W(v_j)L_0, W(v_j)W(v_{j+1})L_0)|$.
- **Channel B** extracts the exact MSB carry bit $c_n = B(q x_n + d) - B(x_n) - \lfloor\log_2 q\rfloor \in \{0, 1\}$ (where $B(x) = \lfloor\log_2 x\rfloor$) and maps $c_n = 0 \mapsto G_0 = T_{L_0}^{-1} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $c_n = 1 \mapsto G_1 = T_{L_1} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, measuring:
  - `h_cat_B`: DHKK categorical entropy $\frac{1}{W}\ln\rho(\Phi_W^{(\mathrm{B})})$,
  - `rk_B`: Normalized split-generator Floer rank $\frac{1}{W}\ln\mathrm{rk}\,HF^*(G, \Phi_W^{(\mathrm{B})}(G))$,
  - `mu2_B`: Mean 2-step Polishchuk–Zaslow $\mu^2$ log-action $-\ln|\mu^2((1,0), G_{c_j}G_{c_{j+1}}(1,2), (1,5))|$ at $c=(0,0.25,0), \tau=i$.

### 3.2 Closed-Form $\mathbb{F}_2[t]$ Parabolic Lock & Sturmian Bulk $d$-Blindness (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact $\mathbb{F}_2[t]$ Parabolic Lock).**  
*Under the carry-free polynomial Collatz map $P_{n+1}(t) = ((t+1)P_n(t) + 1)/t^{v_t((t+1)P_n+1)}$ over $\mathbb{F}_2[t]$, every non-constant $P_n$ satisfies $\deg((t+1)P_n + 1) = \deg(P_n) + 1$, so $c_n \equiv 0$ identically. Hence the Channel-B monodromy locks to the pure parabolic Dehn-twist power $\Phi_W^{(\mathrm{B})} = T_{L_0}^{-W} = \begin{pmatrix} 1 & W \\ 0 & 1 \end{pmatrix}$, forcing with zero variance:*
$$h_{\mathrm{cat}}\big(\Phi_W^{(\mathrm{B})}\big) \equiv 0, \qquad \frac{1}{W}\ln\mathrm{rk}\,HF^*\big(G, \Phi_W^{(\mathrm{B})}(G)\big) \equiv \frac{\ln(W + 2)}{W}, \qquad \mu^2_{\mathrm{act}, B} \equiv -\ln\big|\mu^2((1,0), (5,2), (1,5))\big|.$$

*Proof.* In $\mathbb{F}_2[t]$, adding $1$ cannot affect the leading term of $(t+1)P_n(t)$ when $\deg(P_n) \ge 1$, so $c_n = \deg((t+1)P_n+1) - \deg(P_n) - 1 = 0$ for all $n$. Thus $\Phi_W^{(\mathrm{B})} = G_0^W = \begin{pmatrix} 1 & W \\ 0 & 1 \end{pmatrix}$ has $\mathrm{tr} = 2 \implies \rho = 1 \implies h_{\mathrm{cat}} = 0$, $L^1$ entry sum $\mathrm{rk}\,HF^*(G, G_0^W(G)) = 1 + W + 0 + 1 = W + 2$, and every carry pair is $(0, 0)$. $\blacksquare$

**Theorem `[P2b]` (High-Altitude Sturmian Equivalence & Bulk $d$-Blindness).**  
*Let $x_0$ be a $B$-bit odd integer with mantissa $m_0 = 2^{u_0} \in [1, 2)$, and let $\alpha_q := \{\log_2 q\} = \log_2 q - \lfloor\log_2 q\rfloor$. Along any $W$-step trajectory of $T_{q, d}$ staying above $B_{\min}$ bits, $u_{n+1} = (u_n + \alpha_q + \epsilon_n) \bmod 1$ with $|\epsilon_n| \le \frac{|d|}{q \ln 2}\, 2^{-B_{\min}}$. Outside an exceptional initial-mantissa measure $\le O(W^2 |d| 2^{-B_{\min}})$, the MSB carry word $(c_0, \dots, c_{W-1})$ coincides bit-for-bit with the exact Sturmian sequence $c_n = \lfloor u_0 + (n+1)\alpha_q\rfloor - \lfloor u_0 + n\alpha_q\rfloor$, strictly independent of $d$. For $q=3$ ($\alpha_3 = \log_2(3/2) \approx 0.58496$), consecutive zeros `00` are forbidden and runs of `1` have length $1$ or $2$, strictly maximizing the alternating product $G_0 G_1$ and DHKK entropy $h_{\mathrm{cat}}(\alpha_3) > h_{\mathrm{cat}}(\mathrm{IID}(\alpha_3))$.*

*Proof.* Taking $\log_2$ of $x_{n+1} = (q x_n + d)/2^{v_n}$ gives $\log_2 x_{n+1} = \log_2 x_n + \log_2 q - v_n + \log_2(1 + d/(q x_n))$. Because $v_n \in \mathbb{Z}$, reducing modulo $1$ annihilates $v_n$ and accumulates error at most $n \cdot \frac{|d|}{q\ln 2} 2^{-B_{\min}}$ after $n$ steps. For $B_{\min} > 350$, $W = 64$, $|d| \le 11$, the total drift is $< 10^{-100}$, so $(c_n)$ is identical to the $d$-independent Sturmian word for all $u_0$ outside a set of measure $< 10^{-98}$. Because $\alpha_3 \in (1/2, 2/3)$, the mechanical word of slope $\alpha_3$ forbids `00` and `111`, concentrating transitions on hyperbolic $G_0 G_1$ steps relative to rate-matched i.i.d. $\mathrm{Bern}(\alpha_3)$ words which suffer long parabolic runs $0^k, 1^k$. $\blacksquare$

### 3.3 Quantitative Bulk Results (`[C]`, Instrument 2)

- **Integrity & Coupled-Seed Audit:** `0` overflows, `0` step errors across all `1,536,000` simulated steps. On `500` coupled 512-bit seeds across all six `3x+d` maps (`d in {1, -1, 5, -5, 7, 11}`): **`0 / 160,000` carry mismatches** between `3x+1` and its five siblings, and **`0 / 32,000` mismatches** against the exact Sturmian formula of slope $\alpha_3$.
- **Exact $\mathbb{F}_2[t]$ Parabolic Lock Verified:** `h_cat_B = 0.000000000000 (sd = 0.00e+00)`, `rk_B = 0.06546336` (exact $\frac{\ln 66}{64} = 0.06546336$, `sd = 0.00e+00`), `mu2_B = 0.02134234` (exact `0.02134234`, `sd = 0.00e+00`).

| Ensemble | `mean_v` | `c_rate` | `h_cat_A` | `hf_dif_A` | `mu2_A` | `h_cat_B` | `rk_B` | `mu2_B` | $t(\text{hf\_dif\_A})$ | $t(\text{h\_cat\_B})$ | $t(\text{rk\_B})$ | $t(\text{mu2\_B})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1`** | 1.9960 | 0.58461 | 1.25147 | 1.32986 | 0.46677 | **0.46076** | **0.47219** | **0.05781** | — | — | — | — |
| `3x-1` | 2.0013 | 0.58518 | 1.25307 | 1.33617 | 0.46621 | 0.46060 | 0.47211 | 0.05791 | $-0.81$ | $+2.39$ | $+2.39$ | $-2.02$ |
| `3x+5` | 1.9977 | 0.58472 | 1.25234 | 1.33029 | 0.46638 | 0.46075 | 0.47219 | 0.05780 | $-0.06$ | $+0.07$ | $+0.05$ | $+0.10$ |
| `3x-5` | 1.9999 | 0.58505 | 1.25237 | 1.34088 | 0.46657 | 0.46068 | 0.47215 | 0.05784 | $-1.42$ | $+1.19$ | $+1.15$ | $-0.59$ |
| `3x+7` | 2.0079 | 0.58492 | 1.25473 | 1.33820 | 0.46555 | 0.46070 | 0.47216 | 0.05783 | $-1.08$ | $+0.92$ | $+0.87$ | $-0.34$ |
| `3x+11` | 1.9987 | 0.58505 | 1.25215 | 1.33047 | 0.46657 | 0.46063 | 0.47213 | 0.05789 | $-0.08$ | $+1.99$ | $+1.98$ | $-1.60$ |
| `5x+1` | 2.0064 | 0.32175 | 1.25431 | 1.33383 | 0.46578 | 0.43127 | 0.44321 | 0.02012 | $-0.52$ | **$+294.53$** | **$+587.55$** | **$+1020.78$** |
| `7x+1` | 2.0067 | 0.80728 | 1.25459 | 1.33448 | 0.46554 | 0.34377 | 0.35823 | 0.15835 | $-0.60$ | **$+978.52$** | **$+2002.85$** | **$-1951.69$** |
| `F2[t]` | 1.9979 | 0.00000 | 1.25210 | 1.33056 | 0.46663 | **0.00000** | **0.06546** | **0.02134** | $-0.09$ | **$+9752.84$** | **$+17652.28$** | **$+987.70$** |
| `SyncVM3(0.25)` | 2.0079 | 0.58709 | 1.25233 | **1.01156** | 0.46535 | 0.35174 | 0.36320 | 0.11145 | **$+43.28$** | **$+180.60$** | **$+186.16$** | **$-113.55$** |
| `Geom(1/2)` | 2.0024 | 0.50050 | 1.25299 | 1.33729 | 0.46645 | 0.39602 | 0.40706 | 0.07666 | $-0.95$ | **$+156.00$** | **$+159.50$** | **$-52.50$** |
| `IID-Carry(a3)` | 1.9976 | 0.58301 | 1.25230 | 1.33290 | 0.46631 | 0.38968 | 0.40101 | 0.09641 | $-0.40$ | **$+150.76$** | **$+154.52$** | **$-98.98$** |

**Bulk Conclusion (`[R]`):** Across all `30` Welch $t$-cells comparing `3x+1` to its five `3x+d` siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`), $\max|t| = 2.526$ (consistent with null noise, certified bit-for-bit $d$-blind on coupled seeds), whereas Channel A separates the correlated positive control `SyncVM3(0.25)` at $+43.28\sigma$ and Channel B separates every non-`3x+d` ensemble—including rate-matched `IID-Carry(a3)` at $+150.76\sigma$—purely via the Sturmian carry geometry of slope $\alpha_3$.

---

## 4. Complete `413`-Cycle Primitive Fukaya Atlas (`[P3]`, `[C]`, `[R]`)

### 4.1 Canonical Census & Emptiness of `3x-d StratA` (`[P3a]`)

Enumerating all positive odd primitive cycles ($\gcd(x_{\min}, |d|) = 1$) of $T_{q, d}$ for $q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$, yields **exactly `413` primitive cycles** with $\max L = 167$, $\max S = 393$, and $\sum_{i=1}^{413}(L_i - 1) = 6{,}017$ non-trivial cyclic shifts. Stratifying by `StratA` ($x_{\min} < |d|$) vs. `StratB` ($x_{\min} > |d|$) yields **`11` non-empty disjoint strata** and **`120` cycles** in pooled `3x±d ALL StratB` (`41` in `3x+d StratB` + `79` in `3x-d StratB`).

**Proposition `[P3a]` (`3x-d StratA` is Empty).**  
*For $q = 3$ and any $d = -|d| < 0$, no positive odd cycle can satisfy $x_{\min} < |d|$.*

*Proof.* At the cycle minimum $x_{\min}$, the successor $x_1 = (3 x_{\min} - |d|)/2^{v_0}$ satisfies $x_1 \ge x_{\min}$ with $v_0 \ge 1$. Hence $3 x_{\min} - |d| \ge 2^{v_0} x_{\min} \ge 2 x_{\min} \implies x_{\min} \ge |d|$. (By contrast, for $q \in \{5, 7\}$ the bound is $x_{\min} \ge |d|/(q-2) < |d|$, allowing non-empty `StratA`.) $\blacksquare$

### 4.2 Eight Strictly Cyclic-Rotation-Invariant Fukaya Observables & Self-Audits (`[C]`)

On each cycle's valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ (indices mod $L$), we evaluate `8` observables:
1. `h_cat_std`: DHKK categorical entropy $\frac{1}{L}\ln\rho(\prod T_{L_1}^{v_j} T_{L_0}^{-1})$.
2. `h_cat_br`: Exact 512-bit signed-integer (`i512`) braided elliptic–parabolic–hyperbolic Seidel-twist trace density $\frac{1}{L}\ln(1 + |\mathrm{tr}\prod T_{L_1}^{v_j} T_{L_0}|)$ (where $v=1,2,3$ are elliptic of orders $6,4,3$; $v=4$ is parabolic; $v \ge 5$ is hyperbolic).
3. `h_cat_sq`: Quadratic-power Seidel-twist DHKK entropy $\frac{1}{L}\ln\rho(\prod T_{L_1}^{v_j^2} T_{L_0}^{-1})$.
4. `mu2_act`: Cyclic mean Polishchuk–Zaslow $\mu^2$ holomorphic-triangle log-action $-\ln|\mu^2(L_0, W(v_j)L_0, W(v_j)W(v_{j+1})L_0)|$.
5. `mu2_avar`: Cyclic variance of the minimal holomorphic-triangle Euclidean area $a(v_j, v_{j+1})$.
6. `mu3_amp`: Cyclic mean Polishchuk $\mu^3$ quadrilateral amplitude $|\mu^3(L_0, L_1, L_2, L_3)|$ for slopes $(0, \tilde{v}_j, \tilde{v}_j+\tilde{v}_{j+1}, \tilde{v}_j+\tilde{v}_{j+1}+\tilde{v}_{j+2})$ ($\tilde{v}=\min(v, 8)$).
7. `mu3_chir`: Cyclic 3-step chiral Polishchuk $\mu^3$ time-reversal asymmetry $\frac{1}{L}\sum(|\mu^3(\tilde{v}_j,\tilde{v}_{j+1},\tilde{v}_{j+2})| - |\mu^3(\tilde{v}_{j+2},\tilde{v}_{j+1},\tilde{v}_j)|)$.
8. `h_cat_2st`: Pairwise-coupled Seidel-twist DHKK entropy $\frac{1}{L}\ln\rho(\prod T_{L_1}^{v_j} T_{L_0}^{-v_{j+1}})$.

**Self-Audits (`[C]`):**
- **Cyclic-Shift Invariance:** **`0 / 6,017` errors** across all `413` cycles and all `8` observables (**`max_diff = 2.220e-15`**).
- **Arrangement-Sensitivity Positive Control (sorted multiset $\mathbf{v}_{\mathrm{sort}}$ vs. exact $\mathcal{P}(\mathbf{v})$, `413` cycles):** **`8 / 8` observables fire strongly**: `h_cat_std = -52.39`, `h_cat_br = -14.49`, `h_cat_sq = -54.00`, `mu2_act = -54.87`, `mu2_avar = +50.87`, `mu3_amp = +49.71`, `mu3_chir = -27.16`, `h_cat_2st = +45.84`.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`M = 400` Draws/Cycle per Null) (`[C]`, `[R]`)

#### Null 1: Exact Multiset Permutations $\mathcal{P}(\mathbf{v})$ (`88` Cells)

| Stratum | $N$ | `h_cat_std` | `h_cat_br` | `h_cat_sq` | `mu2_act` | `mu2_avar` | `mu3_amp` | `mu3_chir` | `h_cat_2st` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d StratA` | 92 | $-0.70$ | $-0.43$ | $-0.70$ | $+0.04$ | $+0.53$ | $+0.47$ | $-1.58$ | $+0.05$ |
| `3x+d StratB` | 41 | $+0.79$ | $-0.08$ | $+0.70$ | $+0.35$ | $-0.61$ | $-0.60$ | $-0.51$ | $-0.63$ |
| `3x-d StratB` | 79 | $+0.62$ | $+0.44$ | $+0.79$ | $+1.25$ | $-0.95$ | $-0.92$ | $+0.19$ | $+0.25$ |
| `5x+d StratA` | 34 | $-0.05$ | $-1.57$ | $-0.06$ | $+0.24$ | $+0.07$ | $+0.07$ | $-0.66$ | $-0.95$ |
| `5x+d StratB` | 74 | $-0.77$ | $+0.18$ | $-0.99$ | $-1.15$ | $+0.98$ | $+0.79$ | $-0.01$ | $+1.59$ |
| `5x-d StratA` | 10 | $+0.48$ | $+0.55$ | $+0.57$ | $+1.23$ | $-0.65$ | $-0.67$ | $+0.72$ | $+1.29$ |
| `5x-d StratB` | 21 | $-1.80$ | $+0.15$ | $-1.69$ | $-1.01$ | $+1.55$ | $+1.56$ | $+0.99$ | $+1.56$ |
| `7x+d StratA` | 10 | $+0.35$ | $-1.16$ | $+0.12$ | $+0.82$ | $-0.19$ | $-0.34$ | $+1.18$ | $+0.60$ |
| `7x+d StratB` | 6 | $-1.73$ | $-0.62$ | $-1.41$ | $-0.33$ | $+1.19$ | $+1.26$ | $-1.13$ | $+2.73$ |
| `7x-d StratA` | 4 | $-1.60$ | $-0.38$ | $-1.38$ | $-0.78$ | $+1.34$ | $+1.51$ | $-0.10$ | $+0.03$ |
| `7x-d StratB` | 42 | $-0.84$ | $-0.88$ | $-0.83$ | $-2.78$ | $+0.88$ | $+0.80$ | $-0.01$ | $+0.25$ |
| **`3x±d ALL StratB`** | **120** | $+0.97$ | $+0.31$ | $+1.05$ | $+1.22$ | $-1.13$ | $-1.10$ | $-0.16$ | $-0.17$ |

#### Null 2: Exact Uniform Positive Compositions $\mathcal{G}(L, S)$ (`88` Cells)

| Stratum | $N$ | `h_cat_std` | `h_cat_br` | `h_cat_sq` | `mu2_act` | `mu2_avar` | `mu3_amp` | `mu3_chir` | `h_cat_2st` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d StratA` | 92 | $-0.84$ | $-0.35$ | $-0.91$ | $+0.55$ | $+0.79$ | $-0.37$ | $-1.50$ | $-0.79$ |
| `3x+d StratB` | 41 | $-1.34$ | $+0.40$ | $-1.50$ | $+1.05$ | $-0.70$ | $-1.03$ | $-0.61$ | $-1.46$ |
| `3x-d StratB` | 79 | $+0.35$ | $+0.04$ | $+0.36$ | $-0.27$ | $-0.88$ | $+0.12$ | $+0.10$ | $+0.30$ |
| `5x+d StratA` | 34 | $-1.79$ | $-0.59$ | $-1.85$ | $+1.59$ | $+0.63$ | $-1.48$ | $-0.64$ | $-1.90$ |
| `5x+d StratB` | 74 | $+1.08$ | $-0.09$ | $+1.11$ | $-0.99$ | $+0.53$ | $+1.04$ | $-0.29$ | $+1.31$ |
| `5x-d StratA` | 10 | $-1.35$ | $+0.63$ | $-1.33$ | $+1.37$ | $-0.73$ | $-1.54$ | $+0.89$ | $-1.29$ |
| `5x-d StratB` | 21 | $+0.08$ | $-0.38$ | $+0.03$ | $-0.41$ | $+1.03$ | $+0.73$ | $+1.13$ | $+0.45$ |
| `7x+d StratA` | 10 | $-0.15$ | $-0.73$ | $-0.07$ | $+0.51$ | $-0.04$ | $-0.65$ | $+0.97$ | $-0.17$ |
| `7x+d StratB` | 6 | $+0.33$ | $-1.08$ | $+0.34$ | $-0.53$ | $+0.52$ | $+0.72$ | $-1.15$ | $+0.64$ |
| `7x-d StratA` | 4 | $-0.07$ | $+0.03$ | $+0.00$ | $+0.13$ | $+1.26$ | $+0.14$ | $-0.33$ | $-0.05$ |
| `7x-d StratB` | 42 | $+1.69$ | $-1.76$ | $+1.53$ | $-2.13$ | $+0.15$ | $+2.39$ | $+0.04$ | $+1.90$ |
| **`3x±d ALL StratB`** | **120** | $-0.51$ | $+0.26$ | $-0.59$ | $+0.39$ | $-1.12$ | $-0.51$ | $-0.28$ | $-0.62$ |

**Bonferroni Audit (`[C]`, `[R]`):**
- **Null 1 $\mathcal{P}(\mathbf{v})$:** **`0 / 88` hits** at $|Z| \ge 3.574$ (and `0 / 88` at exact 176-cell two-sided $\alpha=0.01$ threshold $|Z| \ge 4.025$); $\max|Z| = 2.78$ (`7x-d StratB / mu2_act`).
- **Null 2 $\mathcal{G}(L, S)$:** **`0 / 88` hits** at $|Z| \ge 3.574$ (`0 / 88` at $|Z| \ge 4.025$); $\max|Z| = 2.39$ (`7x-d StratB / mu3_amp`).
- **Pooled `3x±d ALL StratB` (`120` cycles):** $\max|Z|_{\mathcal{P}(\mathbf{v})} = 1.22$, $\max|Z|_{\mathcal{G}(L, S)} = 1.12$.

---

## 5. Final Verdict & Epistemic Accounting (`[R]`)

1. **Exact Symplectic-Categorical Theory Verified (`[P0]`, `[C]`):** The Polishchuk–Zaslow $T^2$ Fukaya $A_\infty$-category—including complex-$B$-field $\mu^2$ associativity, non-formal indefinite-theta $\mu^3$ Massey products satisfying the $k=4$ $A_\infty$-equation to $4.71\times 10^{-16}$, Seidel spherical-twist braiding and bit-exact $\mu^2$-covariance, and DHKK categorical entropy—is completely rigorous and verified to machine precision.
2. **Complete Elimination of the Collatz-Fukaya Mechanism (`[R]`):** Across all four independent probes—2-adic ruler monodromy (`[P1a]`), prime-affine Schreier bundles (`[P1b]`), 512-bit bulk dynamics (`[P2]`), and the complete 413-cycle primitive atlas (`[P3]`)—no Fukaya, HMS, Floer-rank, $\mu^2$/$\mu^3$ symplectic-action, or DHKK categorical-entropy observable breaks $d$-blindness or uncovers any cyclic-arrangement obstruction (`0 / 176` Bonferroni hits despite `8 / 8` positive-control power at $14.5\sigma$–$54.9\sigma$).
3. **Why This Negative Result Is Structurally Informative (`[H]`):** The exact conjugacy obstructions `[P1a]` (2-adic shift), `[P1b]` ($\mathbb{F}_p^\times$ scaling), and `[P2b]` (Archimedean Sturmian drift $O(W|d|2^{-B})$) show that any functor factoring through $\mathrm{Aut}(D^b\mathcal{F}(T^2)) \twoheadrightarrow \mathrm{SL}(2, \mathbb{Z})$ or local valuation/carry cocycles is algebraically forced to be $d$-blind away from low-altitude Diophantine resonance ($x \sim |d|$), and even inside the complete low-altitude `413`-cycle census (`[P3]`), primitive cycle valuation words are statistically indistinguishable from uniform multiset permutations and uniform compositions under all eight symplectic-categorical probes.

---

## 6. Reproducibility Summary

- **Instruments:** Three standalone strict-C11 source files (`inst1_fukaya_hms.c`, `inst2_bulk_fukaya.c`, `inst3_cycle_fukaya.c`) built via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`.
- **Resource Envelope:** Executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary.
- **Total Wall Time:** `4.97 s` (compilation + all 3 runs), **`0` audit errors**, `0` Lean lines touched.
