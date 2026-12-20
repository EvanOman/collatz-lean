# Wave 205B — Continent 487 (Deformation Theory, Kodaira–Spencer, Kuranishi Obstructions, DGLA Maurer–Cartan & Schlessinger $T^1/T^2$, Test 524) & Continent 488 (Modular Curves $X_0(N)/X_1(N)$, Mazur's Eisenstein Ideal, Atkin–Lehner Involutions & Ribet Level-Lowering, Test 525)

> **Wave Status:** **`[R]` Eliminated (Candidate Dossier #215 — Two `[0-HIT]` Virgin Continents: C487 & C488, Elimination Filter Tests 524–525)**
> **Lean LOC Added:** `0` (fast-kill exact-arithmetic C11 & markdown autopsy per `docs/METHODOLOGY.md`)
> **Independent Replay Audit:** `C487` (`5.53 s`, `0` errors, `0` overflows) + `C488` (`5.65 s`, `0` errors, `0` overflows) under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`.

---

## Part I — Continent 487 (`Test 524`): Algebraic & Complex Deformation Theory, Kodaira–Spencer, Kuranishi Obstructions, DGLA Maurer–Cartan & Schlessinger $T^1/T^2$

# Wave 205B-A (`C487`, Elimination Filter Test `524`): Algebraic & Complex Deformation Theory Applied to the Collatz Map

**Verdict:** `[R]` **Eliminated (Clean Structural & Empirical Null across Local, Bulk, and Cycle Regimes)**  
**Domain:** Algebraic & Complex Deformation Theory — Differential Graded Lie Algebras (DGLAs), Maurer–Cartan Equations ($d\alpha + \frac{1}{2}[\alpha,\alpha] = 0$), Kuranishi Primary/Secondary Obstruction Maps ($H^1 \to H^2$), Bogomolov–Tian–Todorov Calabi–Yau Unobstructedness, Hochschild–Gerstenhaber Complexes & Moyal Star Products, and Schlessinger–Artin Pro-Representability ($T^1 / T^2$ Cotangent Complex).  
**Target Map:** Accelerated Syracuse / Collatz family $T_{q,d}(x) = (qx + d) / 2^{v_2(qx+d)}$ on odd integers, with parity-step lift $U_{q,d}(n) = (qn+d)/2$ ($n$ odd), $n/2$ ($n$ even).  
**Epistemic Legend:** `[P]` Proved (complete self-contained proof below); `[C]` Verified by standalone strict-C11 computation (`0` audit errors); `[R]` Refuted / eliminated Collatz obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

We test whether algebraic and complex deformation theory — specifically Maurer–Cartan flatness defects, Kuranishi primary ($\mathrm{ob}_2$) and secondary Massey ($\mathrm{ob}_3$) obstructions, Tian–Todorov Calabi–Yau BV-brackets, Hochschild–Gerstenhaber associators, and Schlessinger–Artin $T^1/T^2$ obstruction ideals — detects any Collatz-specific (`3x+1`) rigidity, obstruction, or arrangement bias separating `3x+1` from its $d$-siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) or from randomized valuation/composition nulls on primitive cycles.

Across three standalone strict-C11 instruments (`inst1_deformation_mc.c`, `inst2_bulk_deformation.c`, `inst3_cycle_deformation.c`) replayed under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, and `timeout 12s` per binary (total end-to-end compile + run time **`5.37 s`**, **`0` errors**, **`0` overflows**):

1. **Exact Classical Deformation-Theory Engine & Local Collatz Rigidity (`inst1_deformation_mc.c`):**
   - `[C]` Verified exact DGLA axioms ($d^2 = 0$, graded skew-symmetry, graded Leibniz, graded Jacobi to `0.0e+00`) across three canonical models:
     - **Tian–Todorov Calabi–Yau Kodaira–Spencer BV-DGLA** ($\dim 32$, exact torus Hodge cohomology $H^0=2, H^1=4, H^2=2$): non-zero bracket $\|\,[\alpha_1, \alpha_1]\,\| = 0.7343$ yet $\mathrm{ob}_2 = \mathrm{ob}_3 = \mathrm{ob}_4 = 0$ identically, solving Maurer–Cartan through order $\epsilon^4$ with residual $7.36 \times 10^{-12} = O(\epsilon^5)$ at $\epsilon = 10^{-2}$.
     - **Obstructed Heisenberg $\mathfrak{h}_3$ Chevalley–Eilenberg DGLA** ($\dim 21$, $H^0 = 6, H^1 = 5, H^2 = 2$): unobstructed $\mathfrak{h}_3 \to \mathfrak{sl}_2(\mathbb{R})$ ray on the Kuranishi cone ($\mathrm{ob}_2 = 0$) contrasted with an obstructed cocycle ray ($\|\mathrm{ob}_2\| = 1.0000 \notin \mathrm{im}\, d^1$).
     - **Non-Formal 4D Massey DGLA** ($H^1 = 1, H^2 = 1$): exact vanishing primary obstruction ($\mathrm{ob}_2 = 0$ with $\alpha_2 = -b$) and non-vanishing secondary Massey–Kuranishi obstruction ($\|\mathrm{ob}_3\| = 1.0000 \notin \mathrm{im}\, d^1$).
   - `[C]` Verified exact Hochschild–Gerstenhaber complexes $C^\bullet(A, A)$ ($d^2 = 0.0\text{e+00}$): unobstructed hypersurfaces $\mathbb{Q}[x]/(x^2)$ ($HH^{0..3} = 2,1,1,1$, $\mathrm{ob}_2 = 0$) and $\mathbb{Q}[x]/(x^3)$ ($HH^{0..3} = 3,2,2,2$, $\mathrm{ob}_2 = 0$) versus obstructed $\mathbb{Q}[x,y]/(x,y)^2$ ($HH^{0..3} = 3,4,6,12$, $\|\mathrm{ob}_2\| = 2.000 \neq 0$); plus exact Moyal star product $f \star_\hbar g$ through $\hbar^4$ on `40` degree-$\le 4$ polynomial triples (CCR error `0.0e+00`, associativity error `2.8e-14`).
   - `[C]` Verified exact Schlessinger–Artin $T^1/T^2$ on ADE hypersurface singularities ($A_1\dots A_6$, $D_4\dots D_6$, $E_6, E_7, E_8$: exact Tjurina numbers $\tau = \mu = k$, $T^2 = 0$) versus the **obstructed Pinkham cone $C(C_4) \subset \mathbb{A}^5$** over the rational normal quartic: all $8$ linear syzygies verified (`0.0e+00`), $\dim T^1(-1) = 4$, $\dim T^2(-2) = 3$, and exact second-order syzygy-lift obstruction locus $V(s t_1, s t_2, s t_3) = \mathbb{A}^3 \cup_{\{0\}} \mathbb{A}^1$ separating the 3D determinantal Artin smoothing and 1D $\mathbb{Q}$-Gorenstein smoothing (`LIFTED`) from all mixed rays (`OBS`).
   - `[P][C]` **Theorem `[P1a]` (2-Adic Ruler-Word MC Conjugacy):** Proved and exhaustively verified (`0` errors for $k = 3\dots 7$) that all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` have strictly gauge-equivalent $2$-adic parity-word Maurer–Cartan connections.
   - `[P][C]` **Theorem `[P1b]` (Prime-Affine Schreier DGLA / Kuranishi Rigidity):** Proved and verified across all `10` primes $p \in [11, 43]$ exact `3`-map $d$-invariance `3x+1 == 3x-1 == 3x+5` (`max err = 8.9e-15`), `10/10` directed separation from `5x+1` and `7x+1` (identifying the exact undirected involution symmetry $q_1 q_2 \equiv 4 \pmod p$ at $p \in \{11, 17, 31\}$), and exact `10/10` Abelian unobstructed collapse (`||[A0, A1]|| = 0`, spectral gap `= 0`) for `3x+p`.

2. **High-Altitude 512-Bit Bulk Deformation Dynamics (`inst2_bulk_deformation.c`):**
   - `[P][C]` **Theorem `[P2]`:** Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 64$, **`0` overflows**), Channel B verifies the exact Sturmian carry law (`P(00) = 0.00000` on all six `3x+d` maps and `7x+1`), the exact closed-form Schlessinger–Pinkham obstruction values $\mathbb{E}_{3x+d}[\mathcal{R}_{T^1/T^2}] = 5 - 3\log_2 3 = 0.24511$ (observed `0.24478`, $Z = -1.59$), $\mathbb{E}_{7x+1} = 0$, and exact $\mathbb{F}_2[t]$ phase lock ($\mathcal{M}_B = 0$, $\mathcal{R}_{T^1/T^2} = \sqrt{2}$ to `5.2e-14`), separating `3x+1` from rate-matched `IID-Carry(a3)` at $Z = -231.65$ (`B1_MC`), $+27.77$ (`B2_T1T2`), $+55.38$ (`B3_Grst`).
   - `[C][R]` **Bulk $d$-Blindness Certified:** Across all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`), max $|Z|$ vs `3x+1` is `2.54` (Channel A) and `1.48` (Channel B). Channel A matches `Geom(1/2)` (`Z = +0.77`) while cleanly catching the phase-synchronized positive control `SyncVM3(0.25)` at `Z = +13.31`.

3. **Complete `413`-Cycle Primitive Atlas (`inst3_cycle_deformation.c`):**
   - `[C]` Exact canonical census reproduced (`413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA`, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts).
   - `[C]` Self-audits: **`0 / 6,017`** cyclic-shift invariance errors (`max |delta| = 3.11e-15`); **`8 / 8`** observables strictly arrangement-sensitive with massive sorted-multiset positive-control detections (`|Z|` from `16.10` to `71.58` across the atlas, and `5.50` to `34.88` on pooled `3x±d StratB`).
   - `[R]` **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$):**
     - Bonferroni $\alpha = 0.01$ (`|Z| >= 4.026`): **`0 / 176` hits** (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
     - Secondary threshold (`|Z| >= 3.574`): **`1 / 176` marginal cell** (`5x-d StratB, O1_MC_Hol`: $Z = +3.76$ under $\mathcal{P}(\mathbf{v})$, collapsing to $+0.96$ under $\mathcal{G}(L, S)$, failing both Bonferroni `4.026` and null replication).
     - **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16` hits** at both `3.574` and `4.026`; max $|Z| = 0.94$ under $\mathcal{P}(\mathbf{v})$ and $1.15$ under $\mathcal{G}(L, S)$.
     - **Disjoint `3x±d` StratB:** max $|Z| = 1.07$ ($\mathcal{P}$) and $1.66$ ($\mathcal{G}$).

**Conclusion `[R]`:** Algebraic and complex deformation theory — whether applied $2$-adically, prime-affinely, in the high-altitude 512-bit bulk, or via cyclic gauge/Kuranishi/Kodaira–Spencer/Gerstenhaber/Pinkham/BV invariants on primitive cycles — is completely blind to the arithmetic distinction between `3x+1` and its $d$-siblings and detects zero Bonferroni-significant non-randomness in primitive cycle valuation words.

---

## Section 1: Proved Theorems & Self-Contained Proofs

### Theorem `[P1a]` (Exact $2$-Adic Ruler-Word Maurer–Cartan Conjugacy)
**Statement `[P]`:** For every integer $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step parity-vector map $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ defined by $Q_{q,d}^{(k)}(n) = \big(U_{q,d}^0(n) \bmod 2,\; \dots,\; U_{q,d}^{k-1}(n) \bmod 2\big)$ is a bijection, and the single-step truncated $2$-adic valuation multiset $\{ \min(k, v_2(qx+d)) : x \in (\mathbb{Z}/2^k\mathbb{Z})^\times \}$ equals the canonical $2$-adic ruler multiset $\{ \min(k, v_2(2j)) : 1 \le j \le 2^{k-1} \}$. Consequently, for any two odd pairs $(q, d)$ and $(q', d')$, the permutation $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)}$ is an exact gauge isomorphism intertwining the discrete $2$-adic ruler-word Maurer–Cartan connections $\mathcal{A}_{q,d}^{(k)}$ and $\mathcal{A}_{q',d'}^{(k)}$ on $\mathbb{Z}/2^k\mathbb{Z}$.

**Proof `[P]`:** We prove bijectivity of $Q_{q,d}^{(k)}$ by induction on $k \ge 1$. For $k = 1$, $Q_{q,d}^{(1)}(n) = n \bmod 2$, which is the identity bijection on $\mathbb{Z}/2\mathbb{Z}$. Assume $Q_{q,d}^{(k-1)}$ is a bijection on $\mathbb{Z}/2^{k-1}\mathbb{Z}$. For any $n \in \mathbb{Z}/2^k\mathbb{Z}$, compare $n$ and $n' = n + 2^{k-1} \pmod{2^k}$:
- For $0 \le j \le k-2$, $U_{q,d}^j(n') \equiv U_{q,d}^j(n) \pmod{2^{k-1-j}}$, so their first $k-1$ parity bits coincide.
- More precisely, by induction on $j \le k-1$, $U_{q,d}^j(n + 2^{k-1}) = U_{q,d}^j(n) + q^{m_j} 2^{k-1-j}$, where $m_j$ is the number of odd iterates among $U_{q,d}^0(n), \dots, U_{q,d}^{j-1}(n)$.
- At $j = k - 1$, $U_{q,d}^{k-1}(n') - U_{q,d}^{k-1}(n) = q^{m_{k-1}} \cdot 2^0 \equiv 1 \pmod 2$ because $q$ is odd!
Thus $n$ and $n + 2^{k-1}$ have identical first $k-1$ parity bits and strictly opposite $(k-1)$-th parity bits. Combined with the inductive hypothesis on $\mathbb{Z}/2^{k-1}\mathbb{Z}$, $Q_{q,d}^{(k)}$ is injective on a finite set of size $2^k$, hence bijective. For the ruler multiset, $x \mapsto qx + d$ is an affine bijection from odd residues mod $2^{k+1}$ to even residues mod $2^{k+1}$ (since $\gcd(q, 2) = 1$ and $d$ is odd), so the $2$-adic valuations $\min(k, v_2(qx+d))$ permute $\{ \min(k, v_2(2j)) \}_{j=1}^{2^{k-1}}$. Finally, $\Psi = (Q_{q',d'}^{(k)})^{-1} \circ Q_{q,d}^{(k)} \in S_{2^k}$ satisfies $Q_{q',d'}^{(k)} \circ \Psi = Q_{q,d}^{(k)}$, so the pullback of any parity-word DGLA connection along $\Psi$ is exact gauge equivalence across all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`. $\square$

---

### Theorem `[P1b]` (Prime-Affine Schreier DGLA / Kuranishi Rigidity & Abelian Collapse)
**Statement `[P]`:** Let $p$ be an odd prime, let $2^{-1} \in \mathbb{F}_p^\times$, and let $\Gamma_p^{\to}(q, d)$ be the $2$-regular directed Schreier graph on $\mathbb{F}_p$ generated by $\sigma_0(x) = 2^{-1} x$ and $\sigma_1^{(q,d)}(x) = 2^{-1}(qx + d)$, with permutation matrices $A_0, A_1 \in GL_p(\mathbb{R})$.
1. **Exact $d$-Invariance ($p \nmid d$):** For every $d \in \mathbb{F}_p^\times$, the linear scaling $\phi_d(x) = d x \pmod p$ is an exact directed Schreier graph isomorphism $\Gamma_p^{\to}(q, 1) \xrightarrow{\sim} \Gamma_p^{\to}(q, d)$. Thus all spectral, cohomological, DGLA commutator, and Kuranishi invariants coincide identically across `3x+1`, `3x-1`, and `3x+5` for every prime $p \ge 11$.
2. **Exact Non-Abelian Commutator Norm ($p \nmid d$):** For $p \nmid d$ and $p \nmid q$, $\|[A_0, A_1]\|_F = \sqrt{2p}$ identically.
3. **Undirected Involution Symmetry ($q_1 q_2 \equiv 4 \pmod p$):** Whenever $p \mid (q_1 q_2 - 4)$ (for $q_1, q_2 \in \{3, 5, 7\}$, precisely $(3,5)$ at $p=11$, $(3,7)$ at $p=17$, and $(5,7)$ at $p=31$), the undirected Schreier graphs $\Gamma_p(q_1, 1)$ and $\Gamma_p(q_2, 1)$ are isomorphic, whereas the directed Schreier graphs $\Gamma_p^{\to}(q_1, 1)$ and $\Gamma_p^{\to}(q_2, 1)$ remain distinct.
4. **Abelian Unobstructed Collapse ($p \mid d$):** When $d \equiv 0 \pmod p$ (i.e. `3x+p`), $\sigma_0$ and $\sigma_1^{(q,0)}$ commute, $[A_0, A_1] = 0$, $0 \in \mathbb{F}_p$ splits off as an isolated fixed component, and the Schreier Hodge spectral gap vanishes identically ($\gamma_p = 0$).

**Proof `[P]`:**
1. For $d \not\equiv 0 \pmod p$, $\phi_d: x \mapsto dx$ is a bijection on $\mathbb{F}_p$ satisfying $\phi_d(\sigma_0(x)) = d \cdot 2^{-1} x = \sigma_0(\phi_d(x))$ and $\phi_d(\sigma_1^{(q,1)}(x)) = d \cdot 2^{-1}(qx+1) = 2^{-1}(q(dx)+d) = \sigma_1^{(q,d)}(\phi_d(x))$. Thus $P_{\phi_d} A_0 P_{\phi_d}^{-1} = A_0$ and $P_{\phi_d} A_1^{(q,1)} P_{\phi_d}^{-1} = A_1^{(q,d)}$, preserving every conjugation-invariant DGLA and spectral quantity.
2. Compute $(\sigma_0 \circ \sigma_1)(x) - (\sigma_1 \circ \sigma_0)(x) = 4^{-1}(qx + d) - 4^{-1}(qx + 2d) = -4^{-1} d \not\equiv 0 \pmod p$. Hence the two permutation matrices $A_0 A_1$ and $A_1 A_0$ have disjoint supports in every column $x \in \mathbb{F}_p$, so each of the $p$ columns of $A_0 A_1 - A_1 A_0$ contains one $+1$ and one $-1$, giving $\|[A_0, A_1]\|_F = \sqrt{2p}$.
3. If $q_1 q_2 \equiv 4 \pmod p$, then $(q_2 \cdot 2^{-1}) \equiv (q_1 \cdot 2^{-1})^{-1} \pmod p$. Thus $(\sigma_1^{(q_1, 1)})^{-1}(x) = (2/q_1) x - 1/q_1 = (q_2/2) x - q_2/4$ has the exact same linear multiplier $q_2/2$ as $\sigma_1^{(q_2, 1)}$ and non-zero translation $-q_2/4 \not\equiv 0 \pmod p$. By Part 1, scaling by $d' = -q_2/2 \in \mathbb{F}_p^\times$ conjugates $(\sigma_0, (\sigma_1^{(q_1,1)})^{-1})$ onto $(\sigma_0, \sigma_1^{(q_2,1)})$, making the symmetric undirected operators $H = A_0 + A_1 + A_0^T + A_1^T$ strictly orthogonally similar. In contrast, the directed word $\sigma_0^2 \sigma_1^{(q,1)}$ has multiplier $q/8 \bmod p$, which is not invariant under replacing $\sigma_1$ by $\sigma_1^{-1}$ unless $q_1 \equiv q_2 \pmod p$.
4. When $d \equiv 0 \pmod p$, $\sigma_0(x) = 2^{-1} x$ and $\sigma_1^{(q,0)}(x) = (q \cdot 2^{-1}) x$ both act by multiplication in the Abelian group $\mathbb{F}_p^\times$ while fixing $0$. Hence $A_0 A_1 = A_1 A_0$, $[A_0, A_1] = 0$, and $e_0$ is an isolated eigenvector of $H$ with eigenvalue $4$ (and of $H_{\text{dir}}$ with eigenvalue $5$), orthogonal to the constant vector $\mathbf{1}$, forcing $\lambda_2 = \lambda_1$ and spectral gap $0$. $\square$

---

### Theorem `[P2]` (High-Altitude Sturmian Carry Law, $\mathbb{F}_2[t]$ Phase Lock & Bulk $d$-Blindness)
**Statement `[P]`:** Consider a $W$-step trajectory of $T_{q,d}$ starting from an odd integer $x_0$ with Benford-stationary mantissa $\theta_0 = \log_2(x_0) \bmod 1 \sim \mathrm{Unif}[0, 1)$ and Haar-uniform lower bits at initial altitude $x_0 \in [2^B, 2^{B+1})$, such that $x_{\min} = \min_{0 \le t < W} x_t \ge 2^{B_{\min}}$. Let $\alpha_q = \log_2 q - \lfloor \log_2 q \rfloor \in (0, 1)$, and define the MSB carry bit $c_t = \lfloor \log_2(q x_t + d) \rfloor - \lfloor \log_2 x_t \rfloor - \lfloor \log_2 q \rfloor \in \{0, 1\}$.
1. **Sturmian Carry Law:** Outside an initial phase set of Lebesgue measure at most $\frac{W |d|}{\ln 2 \cdot q \, 2^{B_{\min}}}$, $(c_0, \dots, c_{W-1})$ equals the exact irrational-rotation Sturmian sequence $c_t = \lfloor \theta_0 + (t+1)\alpha_q \rfloor - \lfloor \theta_0 + t\alpha_q \rfloor = \mathbf{1}[\theta_t \ge 1 - \alpha_q]$.
2. **Closed-Form Schlessinger–Pinkham $T^1/T^2$ Obstruction Law:** For $\mathcal{R}_{T^1/T^2} = \frac{1}{W-2}\sum_{t=0}^{W-3}\sqrt{(s_t t_{1,t})^2 + (s_t t_{2,t})^2 + (s_t t_{3,t})^2}$ with $s_t = 1 - c_t$, $t_{1,t} = 1 - c_{t+1}$, $t_{2,t} = 1 - c_{t+2}$, $t_{3,t} = c_t c_{t+1} c_{t+2}$:
   - On `3x+d` ($\alpha_3 = \log_2 3 - 1 \in (\frac{1}{2}, \frac{2}{3})$): `00` is forbidden, so $\mathbb{E}[\mathcal{R}_{T^1/T^2}] = P_{\text{Sturm}}(010) = 2 - 3\alpha_3 = 5 - 3\log_2 3 \approx 0.2451125$.
   - On `5x+1` ($\alpha_5 = \log_2 5 - 2 < \frac{1}{3}$): $\mathbb{E}[\mathcal{R}_{T^1/T^2}] = (1 - 3\alpha_5)\sqrt{2} + 2\alpha_5 \approx 0.692241$.
   - On `7x+1` ($\alpha_7 = \log_2 7 - 2 > \frac{2}{3}$): both `00` and `010` are forbidden, so $\mathcal{R}_{T^1/T^2} \equiv 0$.
   - On carry-free $\mathbb{F}_2[t]$ ($(t+1)P(t)+1$): $\deg((t+1)P(t)+1) = \deg(P) + 1$ unconditionally for $\deg(P) \ge 1$, locking $c_t \equiv 0$, $\mathcal{M}_B \equiv 0$, and $\mathcal{R}_{T^1/T^2} \equiv \sqrt{2}$ identically.
3. **Exponentially Sharp Bulk $d$-Blindness:** For any two odd offsets $d_1, d_2$, the total-variation distance between the joint window laws of $(v_0, \dots, v_{W-1}, c_0, \dots, c_{W-1})$ under `3x+d1` and `3x+d2` is bounded by $O\!\big(W (|d_1| + |d_2|) 2^{-B_{\min}}\big)$ (for $B = 320, W = 64$: $< 10^{-50}$).

**Proof `[P]`:**
1. Write $\log_2(q x_t + d) = \log_2 x_t + \log_2 q + \log_2(1 + d/(q x_t))$. Since division by $2^{v_t}$ preserves fractional parts $\bmod 1$, $\theta_{t+1} \equiv \theta_t + \alpha_q + \delta_t \pmod 1$ with $|\delta_t| \le \frac{|d|}{\ln 2 \cdot q x_t} \le \frac{|d|}{\ln 2 \cdot q 2^{B_{\min}}}$. Thus $|\theta_t - (\theta_0 + t\alpha_q) \bmod 1| \le t \epsilon$ where $\epsilon = \frac{|d|}{\ln 2 \cdot q 2^{B_{\min}}}$. A carry discrepancy at step $t$ can occur only if $(\theta_0 + t\alpha_q) \bmod 1$ lies within distance $(t+1)\epsilon$ of the cut point $1 - \alpha_q$; taking a union bound over $t = 0, \dots, W-1$ yields Lebesgue measure $O(W^2 \epsilon) \ll 10^{-50}$ (and $O(W \epsilon)$ per step).
2. For an irrational rotation by $\alpha \in (0, 1)$, the three-step partition of $[0, 1)$ by $\{0, 1-\alpha, (1-2\alpha)\bmod 1\}$ yields the exact 4 length-3 Sturmian factor frequencies:
   - For $\alpha_3 \in (\frac{1}{2}, \frac{2}{3})$: $c_t = 0 \iff \theta_t \in [0, 1-\alpha_3)$; then $\theta_{t+1} \in [\alpha_3, 1)$, forcing $c_{t+1} = 1$ (so `00` has measure $0$, hence $s_t t_{1,t} \equiv 0$, $s_t t_{3,t} \equiv 0$). And $c_{t+2} = 0 \iff \theta_t + 2\alpha_3 - 1 < 1 - \alpha_3 \iff \theta_t \in [0, 2 - 3\alpha_3)$, so $P(010) = 2 - 3\alpha_3 = 5 - 3\log_2 3$.
   - For $\alpha_5 < \frac{1}{3}$: `000` has measure $1 - 3\alpha_5$ (contributing $\sqrt{2}$), `001` and `010` each have measure $\alpha_5$ (each contributing $1$), giving $(1-3\alpha_5)\sqrt{2} + 2\alpha_5$.
   - For $\alpha_7 > \frac{2}{3}$: $2 - 3\alpha_7 < 0$, so both `00` and `010` are forbidden and $\mathcal{R}_{T^1/T^2} \equiv 0$.
   - Over $\mathbb{F}_2[t]$, $\deg((t+1)P(t)) = \deg(P) + 1 > 0$, so XORing with $1$ cannot alter the leading monomial; hence $c_t \equiv 0$ identically, locking $\mathcal{M}_B = 0$ and $\mathcal{R}_{T^1/T^2} = \sqrt{1^2 + 1^2 + 0^2} = \sqrt{2}$.
3. By Theorem `[P1a]`, the $2$-adic valuation law $(v_0, \dots, v_{W-1})$ on Haar-uniform low bits is exact i.i.d. $\mathrm{Geom}(1/2)$ independent of odd $d$ (as long as the total valuation sum $S_W$ stays below the Haar bit budget $268$, which holds with failure probability $< 2^{-100}$ for $W = 64$). Coupling the initial mantissa $\theta_0$ identically across `3x+d1` and `3x+d2` couples $(c_0, \dots, c_{W-1})$ identically outside the measure-$O(W^2(|d_1|+|d_2|)2^{-B_{\min}})$ boundary strips. $\square$

---

### Theorem `[P3]` (Cycle Atlas Stratum Rigidity, Cyclic Invariance & Single-Necklace Characterization)
**Statement `[P]`:**
1. **Strict Emptiness of `3x-d StratA` for $L \ge 2$:** No primitive odd cycle of $T_{3, -|d|}$ ($|d| \ge 1$ odd, $3 \nmid d$) of length $L \ge 2$ satisfies $x_{\min} \le |d|$.
2. **Exact Cyclic-Rotation Invariance & Single-Necklace Null Degeneracy:** Each of the `8` deformation observables $O_1, \dots, O_8$ is strictly invariant under the cyclic shift group $\mathbb{Z}/L\mathbb{Z}$. Moreover, for any cyclic-rotation-invariant functional $O$, $\mathrm{Var}_{\mathcal{P}(\mathbf{v})}(O) = 0$ identically whenever the valuation multiset of $\mathbf{v}$ has mode multiplicity $\ge L - 1$ (single cyclic necklace), and $\mathrm{Var}_{\mathcal{G}(L, S)}(O) = 0$ identically whenever $S \le L + 1$.

**Proof `[P]`:**
1. Suppose $(x_0, \dots, x_{L-1})$ is a positive odd cycle of $T_{3, -|d|}$ with $x_0 = x_{\min} \le |d|$. Since $x_1 = (3 x_0 - |d|)/2^{v_0} > 0$ is a positive odd integer and $v_0 \ge 1$, we have
   $$x_1 = \frac{3 x_0 - |d|}{2^{v_0}} \le \frac{3 x_0 - x_0}{2} = x_0 = x_{\min}.$$
   By minimality of $x_0$, equality must hold throughout: $x_1 = x_0$, $v_0 = 1$, and $x_0 = |d|$. Thus $L = 1$ (and $\gcd(x_0, |d|) = |d|$), contradicting $L \ge 2$.
2. Observables $O_2, O_4, O_5, O_6, O_7$ are uniform cyclic averages $\frac{1}{L}\sum_{i \in \mathbb{Z}/L\mathbb{Z}} \Phi(v_{i-1}, v_i, v_{i+1}, v_{i+2}, v_{i+3})$ (or norms of cyclic averages) depending only on shift-equivariant local jets and the shift-invariant mean $\bar{v} = S/L$. Observable $O_1 = 3 - \mathrm{tr}(\prod_{i=0}^{L-1} R_i)$ is shift-invariant by $\mathrm{tr}(AB) = \mathrm{tr}(BA)$. In $O_3$, the zero-mean solution $\alpha^{(2)}$ to $\alpha^{(2)}_{i+1} - \alpha^{(2)}_i = f_i - \bar{f}$ on $\mathbb{Z}/L\mathbb{Z}$ is unique (the kernel of the discrete circle derivative consists of constants), hence strictly shift-equivariant, making $\frac{1}{L}\sum_i \|[\alpha_i, \alpha^{(2)}_i]\|^2$ shift-invariant. In $O_8$, shifting $\mathbf{v}$ conjugates the cyclic SPD Hodge Laplacian $L_{\mathrm{KS}}(\mathbf{v})$ by the cyclic permutation matrix $P^r$, leaving $\det L_{\mathrm{KS}}(\mathbf{v})$ invariant. Finally, if a multiset of size $L$ has $L-1$ identical entries $a$ and one entry $b$, every permutation is a cyclic shift of $(a, \dots, a, b)$, so all $O_m$ are constant on $\mathcal{P}(\mathbf{v})$; similarly, if $S = L + 1$, every positive composition is a cyclic shift of $(1, \dots, 1, 2)$, so all $O_m$ are constant on $\mathcal{G}(L, S)$. $\square$

---

## Section 2: Instrument 1 — Classical Deformation Theory & Local Rigidity (`inst1_deformation_mc.c`)

### 2.1 Classical Deformation-Theory Verification Table (`[C]`, `0` audit errors)

| Benchmark Structure | Dim / Cohomology | Axiom Errors | Obstruction / Moduli Result |
| :--- | :--- | :--- | :--- |
| **Tian–Todorov CY $T^2$ KS-DGLA** | $\dim 32$; $H^{0,1,2} = (2, 4, 2)$ | $d^2=\text{skew}=\text{leib}=\text{jac}=0.0$ | Non-zero cochain $\|[\alpha_1,\alpha_1]\|=0.7343$; $\mathrm{ob}_2=\mathrm{ob}_3=\mathrm{ob}_4=0$; $\|\mathrm{MC}(10^{-2})\|=7.36\times 10^{-12}$ ($O(\epsilon^5)$) |
| **Heisenberg $\mathfrak{h}_3$ CE-DGLA** | $\dim 21$; $H^{0,1,2} = (6, 5, 2)$ | $d^2=\text{skew}=\text{leib}=\text{jac}=0.0$ | $\mathfrak{h}_3\to\mathfrak{sl}_2$ ray $\mathrm{ob}_2=0$; off-cone cocycle $\|\mathrm{ob}_2\|=1.0000 \notin \mathrm{im}\,d^1$ (**obstructed**) |
| **Massey Non-Formal 4D DGLA** | $\dim 4$; $H^1=1, H^2=1$ | $d^2=\text{skew}=\text{leib}=\text{jac}=0.0$ | $\mathrm{ob}_2 = 0$ ($\alpha_2 = -b$), $\|\mathrm{ob}_3\| = 1.0000 \notin \mathrm{im}\,d^1$ (**secondary obstruction**) |
| **Hochschild $\mathbb{Q}[x]/(x^2)$** | $\dim 2$; $HH^{0..3} = (2,1,1,1)$ | $d^2 = 0.0$ | Unobstructed hypersurface ($\mathrm{ob}_2 = 0$) |
| **Hochschild $\mathbb{Q}[x]/(x^3)$** | $\dim 3$; $HH^{0..3} = (3,2,2,2)$ | $d^2 = 0.0$ | Unobstructed hypersurface ($\mathrm{ob}_2 = 0$) |
| **Hochschild $\mathbb{Q}[x,y]/(x,y)^2$** | $\dim 3$; $HH^{0..3} = (3,4,6,12)$ | $d^2 = 0.0$ | **Obstructed** associative deformations ($\|\mathrm{ob}_2\| = 2.000 \neq 0$) |
| **Moyal Star Product $f \star_\hbar g$** | $\deg \le 4$, $\hbar = 0.37$, `40` triples | CCR err $= 0.0$ | Exact associativity through $\hbar^4$ (max coeff error $2.8 \times 10^{-14}$) |
| **ADE Hypersurfaces** | $A_{1..6}, D_{4..6}, E_{6,7,8}$ | Exact RREF | Exact $\dim T^1 = \tau = \mu = k$, $T^2 = 0$ (all 12 singularities exact) |
| **Pinkham Cone $C(C_4) \subset \mathbb{A}^5$** | $6$ quadrics, $8$ linear syzygies | Syzygy err $= 0.0$ | $\dim T^1(-1)=4$, $\dim T^2(-2)=3$; $V(st_1,st_2,st_3)$: Artin(3D) & $\mathbb{Q}$-Gor(1D) `LIFTED`, all 3 mixed rays `OBS` |

### 2.2 Local Collatz Rigidity Audits (`[C]`, `0` errors)
- **$2$-Adic Ruler-Word MC Conjugacy (`[P1a]`):** For $k \in \{3, 4, 5, 6, 7\}$ ($N \in \{8, 16, 32, 64, 128\}$), all five maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` are bijective parity-word maps with `0` conjugacy errors and identical truncated valuation multisets.
- **Prime-Affine Schreier DGLA / Kuranishi Rigidity (`[P1b]`, `10` primes $p \in [11, 43]$):**

| $p$ | `3x+1==3x-1==3x+5` Max Err | $\|[A_0,A_1]\|_F = \sqrt{2p}$ | Undir Gap $\gamma$ (`3x+1`) | Dir Gap (`3x+1`) | Dir Gap (`5x+1`) | Dir Gap (`7x+1`) | Abelian `3x+p` ($\|[A_0,A_1]\|_F$, Gap) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 11 | `1.3e-15` | 4.690 | 1.0908 | 1.6530 | 1.8520 | 1.5203 | `0.0e+00`, `0.0e+00` |
| 13 | `8.9e-15` | 5.099 | 0.8232 | 1.6295 | 1.0804 | 1.4412 | `0.0e+00`, `0.0e+00` |
| 17 | `7.1e-15` | 5.831 | 0.7879 | 1.4077 | 1.6619 | 1.3841 | `0.0e+00`, `0.0e+00` |
| 19 | `6.2e-15` | 6.164 | 0.7015 | 1.2613 | 1.3641 | 1.2685 | `0.0e+00`, `0.0e+00` |
| 23 | `4.9e-15` | 6.782 | 0.8576 | 1.5479 | 1.4124 | 1.2098 | `0.0e+00`, `0.0e+00` |
| 29 | `6.7e-15` | 7.616 | 0.8225 | 1.3621 | 1.1595 | 1.3298 | `0.0e+00`, `0.0e+00` |
| 31 | `8.0e-15` | 7.874 | 0.6675 | 1.1495 | 1.3158 | 1.2931 | `0.0e+00`, `1.8e-15` |
| 37 | `3.1e-15` | 8.602 | 0.7072 | 1.2660 | 1.2682 | 1.1986 | `0.0e+00`, `0.0e+00` |
| 41 | `4.0e-15` | 9.055 | 0.7343 | 1.1786 | 1.1511 | 1.3813 | `0.0e+00`, `2.7e-15` |
| 43 | `8.9e-15` | 9.274 | 0.6731 | 1.1636 | 1.0968 | 1.2833 | `0.0e+00`, `2.7e-15` |

Summary: `iso_errs = 0`, `abelian_collapse_errs = 0`, `directed q-separated = 10/10`. (Note: undirected gaps collide precisely at the three primes satisfying $q_1 q_2 \equiv 4 \pmod p$, namely $3\cdot 5 \equiv 4 \pmod{11}$, $3\cdot 7 \equiv 4 \pmod{17}$, and $5\cdot 7 \equiv 4 \pmod{31}$, confirming Theorem `[P1b]` Part 3.)

---

## Section 3: Instrument 2 — 512-Bit Bulk Deformation Dynamics (`inst2_bulk_deformation.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, initial altitude $2^{320}$, **`0` overflows**, **`0` audit errors**):

| Ensemble | $\mathbb{E}[v]$ | $\mathbb{E}[c]$ | $P(00)$ | `A1_Gge` | `A2_Kur` | `A3_KSC` | `B1_MC` | `B2_T1T2` | `B3_Grst` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| **`3x+1`** | 1.9977 | 0.5852 | `0.00000` | 0.22413 | 0.41108 | 0.89528 | 2.27822 | 0.24478 | 1.34019 |
| **`3x-1`** | 2.0048 | 0.5850 | `0.00000` | 0.22520 | 0.41461 | 0.90386 | 2.27879 | 0.24508 | 1.33998 |
| **`3x+5`** | 1.9991 | 0.5850 | `0.00000` | 0.22274 | 0.41257 | 0.89920 | 2.27872 | 0.24514 | 1.33990 |
| **`3x-5`** | 2.0059 | 0.5849 | `0.00000` | 0.22482 | 0.41259 | 0.90082 | 2.27844 | 0.24512 | 1.33980 |
| **`3x+7`** | 1.9948 | 0.5852 | `0.00000` | 0.22678 | 0.40938 | 0.89717 | 2.27876 | 0.24503 | 1.33998 |
| **`3x+11`** | 2.0001 | 0.5850 | `0.00000` | 0.22559 | 0.41113 | 0.89792 | 2.27866 | 0.24502 | 1.34010 |
| **`5x+1`** | 2.0044 | 0.3218 | 0.35635 | 0.22172 | 0.41273 | 0.89799 | 1.74690 | 0.69225 | 1.01291 |
| **`7x+1`** | 1.9965 | 0.8074 | `0.00000` | 0.22458 | 0.40962 | 0.89552 | 1.13962 | `0.00000` | 1.99708 |
| **`F2[t]`** | 2.0033 | `0.0000` | `1.00000` | 0.22369 | 0.41286 | 0.89996 | `0.00000` | `1.41421` | `0.00000` |
| **`SyncVM3(0.25)`** | 2.0008 | 0.5849 | `0.00000` | 0.22241 | 0.40677 | **0.94076** | 2.27854 | 0.24501 | 1.33996 |
| **`Geom(1/2)`** | 1.9944 | 0.4994 | 0.25102 | 0.22546 | 0.41245 | 0.89786 | 1.41588 | 0.42826 | 1.32310 |
| **`IID-Carry(a3)`** | 1.9986 | 0.5860 | 0.17113 | 0.22345 | 0.41104 | 0.89897 | 1.38668 | 0.30068 | 1.52033 |

### Key Bulk Audit Metrics (`[C]`)
- **Theoretical Law Agreement (`B2_T1T2`):** `3x+1`: `0.24478` vs $5 - 3\log_2 3 = 0.24511$ ($Z = -1.59$); `5x+1`: `0.69225` vs `0.69224` ($Z = +0.09$); `7x+1`: `0.00000` vs `0.00000` (err `0.0`); `F2[t]`: `1.41421` vs $\sqrt{2}$ (err `5.2e-14`); `Geom(1/2)`: `0.42826` vs `0.42678` ($Z = +0.63$); `IID-Carry(a3)`: `0.30068` vs `0.30263` ($Z = -0.98$).
- **Bulk $d$-Blindness (`[R]`):** Across all six `3x+d` maps vs `3x+1`, max pairwise $|Z| = 2.54$ in Channel A and $1.48$ in Channel B; `3x+1` vs `Geom(1/2)` on `A3_KSC` yields $Z = +0.77$.
- **Positive Controls & Non-`3x+d` Separation (`[C]`):** `SyncVM3(0.25)` vs `3x+1` on Channel A `A3_KSC` gives **$Z = +13.31$**; `IID-Carry(a3)` vs `3x+1` on Channel B gives **$Z = -231.65$** (`B1_MC`), **$+27.77$** (`B2_T1T2`), and **$+55.38$** (`B3_Grst`).

---

## Section 4: Instrument 3 — Complete `413`-Cycle Primitive Atlas (`inst3_cycle_deformation.c`)

### 4.1 Census & Self-Audits (`[C]`, `0` errors)
- **Canonical Primitive Census (`q in {3,5,7}`, odd `|d| <= 199`, `gcd(q,d)=1`, `xmin <= 200000`, `L >= 5`, `gcd(|d|, x_0..x_{L-1})=1`):** `413` primitive cycles, `max_L = 167`, `max_S = 393`, `0` in `3x-d StratA` (proved in `[P3]`), `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts.
- **Self-Audit 1 (Cyclic-Shift Invariance):** **`0 / 6,017`** errors across all `8` observables (`48,136` shift evaluations, max $|\Delta| = 3.11 \times 10^{-15}$).
- **Self-Audit 2 (Arrangement Sensitivity & Sorted-Multiset Positive Control, `M = 1,000` null draws per cycle):** Excluding the `6/413` mathematically single-necklace cycles under $\mathcal{P}(\mathbf{v})$ (and `1/413` under $\mathcal{G}(L, S)$ with $S = L + 1$), **`8 / 8`** observables pass strongly:

| Observable | Changed Under Sort | Sorted-Multiset Stouffer $Z$ (All $N_{\text{eff}}$) | Sorted-Multiset Stouffer $Z$ (Pooled `3x±d StratB`) |
| :--- | :-: | :-: | :-: |
| `O1_MC_Hol` | `388 / 413` | `+21.41` ($N_{\text{eff}} = 407$) | `+12.40` ($N_{\text{eff}} = 114$) |
| `O2_Kur_Ob2` | `388 / 413` | `-26.84` ($N_{\text{eff}} = 407$) | `-14.19` ($N_{\text{eff}} = 114$) |
| `O3_Mas_Ob3` | `387 / 413` | `+16.10` ($N_{\text{eff}} = 407$) | `+5.50` ($N_{\text{eff}} = 114$) |
| `O4_KS_Curv` | `388 / 413` | `-71.58` ($N_{\text{eff}} = 407$) | `-34.88` ($N_{\text{eff}} = 114$) |
| `O5_Gerst` | `388 / 413` | `+53.59` ($N_{\text{eff}} = 407$) | `+27.82` ($N_{\text{eff}} = 114$) |
| `O6_Pink_T2` | `351 / 413` | `+49.87` ($N_{\text{eff}} = 401$) | `+24.09` ($N_{\text{eff}} = 108$) |
| `O7_TT_BV` | `387 / 413` | `-31.52` ($N_{\text{eff}} = 407$) | `-15.78` ($N_{\text{eff}} = 114$) |
| `O8_KS_Tor` | `370 / 413` | `+70.64` ($N_{\text{eff}} = 407$) | `+33.22` ($N_{\text{eff}} = 114$) |

### 4.2 Full `176`-Cell Stouffer $Z$ Matrix (`[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_MC_Hol` | `O2_Kur_Ob2` | `O3_Mas_Ob3` | `O4_KS_Curv` | `O5_Gerst` | `O6_Pink_T2` | `O7_TT_BV` | `O8_KS_Tor` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.35 | -0.18 | -0.46 | -0.76 | +0.77 | +0.37 | -0.55 | +0.44 |
| `3x+d StratB` (41) | -1.07 | -0.14 | +0.34 | +0.68 | -0.49 | -0.68 | +0.25 | -0.14 |
| `3x-d StratB` (79) | +0.34 | +0.47 | +0.33 | +0.65 | -0.80 | -0.56 | -0.97 | -0.87 |
| `5x+d StratA` (34) | +0.78 | -0.06 | +0.13 | -0.02 | +0.20 | -0.58 | -0.33 | -0.73 |
| `5x+d StratB` (74) | -0.11 | -0.34 | +0.66 | -0.78 | +0.81 | -2.29 | -0.44 | +1.27 |
| `5x-d StratA` (10) | -0.94 | +0.92 | -0.34 | +1.03 | -0.80 | -1.07 | -0.47 | -1.24 |
| `5x-d StratB` (21) | +3.76 | -0.93 | -0.36 | -1.79 | +1.43 | -0.96 | -0.98 | +1.06 |
| `7x+d StratA` (10) | +0.79 | +0.73 | +1.42 | +0.60 | -0.63 | -1.29 | -1.58 | -1.22 |
| `7x+d StratB` (6) | +0.81 | -0.82 | -0.62 | -2.12 | +1.69 | +0.90 | -1.34 | +1.47 |
| `7x-d StratA` (4) | +0.28 | -1.95 | +0.30 | -1.31 | +1.48 | -0.09 | +1.05 | +1.58 |
| `7x-d StratB` (42) | +0.32 | -0.64 | -0.37 | -0.69 | +0.89 | -0.94 | -0.17 | +1.46 |
| **Pooled `3x±d ALL StratB` (120)** | **-0.35** | **+0.30** | **+0.47** | **+0.92** | **-0.94** | **-0.85** | **-0.64** | **-0.79** |

#### Table 4B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` disjoint cells + pooled `3x±d ALL StratB`)

| Stratum ($N$) | `O1_MC_Hol` | `O2_Kur_Ob2` | `O3_Mas_Ob3` | `O4_KS_Curv` | `O5_Gerst` | `O6_Pink_T2` | `O7_TT_BV` | `O8_KS_Tor` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+d StratA` (92) | -0.04 | -0.52 | -0.16 | -0.78 | -0.53 | +0.14 | -0.61 | +0.28 |
| `3x+d StratB` (41) | -0.43 | -0.01 | +0.57 | +0.30 | -1.66 | -0.72 | +0.25 | -0.07 |
| `3x-d StratB` (79) | +1.00 | +0.05 | +0.45 | +0.48 | -0.21 | -0.49 | -0.42 | -0.50 |
| `5x+d StratA` (34) | -0.02 | +0.71 | +1.15 | +0.52 | -1.79 | -0.34 | +0.44 | -1.29 |
| `5x+d StratB` (74) | -0.06 | -0.49 | -0.38 | -0.73 | +1.35 | -2.01 | -1.21 | +1.18 |
| `5x-d StratA` (10) | +0.33 | +1.42 | +0.67 | +1.01 | -1.93 | -0.51 | +0.36 | -1.03 |
| `5x-d StratB` (21) | +0.96 | -1.16 | -1.01 | -1.99 | +0.44 | -1.28 | -1.26 | +1.39 |
| `7x+d StratA` (10) | +0.01 | +0.84 | +0.76 | +0.68 | -0.18 | -0.44 | -0.46 | -0.92 |
| `7x+d StratB` (6) | -0.53 | -0.94 | -1.02 | -1.50 | +0.73 | +0.41 | -1.36 | +0.96 |
| `7x-d StratA` (4) | +0.72 | -1.02 | +0.67 | -0.57 | +0.43 | +0.36 | +1.27 | +0.91 |
| `7x-d StratB` (42) | +2.23 | -1.36 | -1.44 | -1.50 | +1.86 | -1.93 | -1.22 | +1.97 |
| **Pooled `3x±d ALL StratB` (120)** | **+0.55** | **+0.04** | **+0.70** | **+0.56** | **-1.15** | **-0.82** | **-0.19** | **-0.44** |

### 4.3 Matrix Verdict (`[R]`)
- **Bonferroni $\alpha = 0.01$ (`176` tests, $|Z| \ge 4.026$):** **`0 / 176`** hits (`0 / 88` under $\mathcal{P}(\mathbf{v})$, `0 / 88` under $\mathcal{G}(L, S)$).
- **Secondary threshold ($|Z| \ge 3.574$):** **`1 / 176`** marginal cell (`5x-d StratB`, `O1_MC_Hol`, $Z = +3.76$ under $\mathcal{P}(\mathbf{v})$, unconfirmed under $\mathcal{G}(L, S)$ at $+0.96$ and absent in all `3x±d` strata).
- **Pooled `3x±d ALL StratB` (`120` cycles):** **`0 / 16`** hits at both `3.574` and `4.026` (max $|Z| = 0.94$ under $\mathcal{P}(\mathbf{v})$, $1.15$ under $\mathcal{G}(L, S)$).

---

## Section 5: Structural Diagnosis & Final Disposition

1. **Why Algebraic & Complex Deformation Theory Fails as a Collatz Obstruction Mechanism (`[P][R]`):**
   - **Local $2$-adic & prime-affine blindness (`[P1a]`, `[P1b]`):** Every finite-level $2$-adic parity-word Maurer–Cartan connection is strictly gauge-equivalent across all odd $(q, d)$, and every prime-affine Schreier DGLA / Kuranishi representation at $p \nmid d$ is strictly isomorphic across `3x+1 == 3x-1 == 3x+5` via $\phi_d(x) = dx \pmod p$. No cohomological obstruction ($H^2$, $T^2$, $HH^3$) constructed purely from $2$-adic or mod-$p$ data can distinguish `3x+1` from cycle-bearing `3x-1` or `3x+5`.
   - **High-altitude bulk blindness (`[P2]`):** In the 512-bit bulk, valuation-driven DGLA curvature matches i.i.d. $\mathrm{Geom}(1/2)$ while carry-driven Maurer–Cartan and Schlessinger–Pinkham obstructions lock onto the exact $d$-independent irrational-rotation Sturmian law of slope $\alpha_3 = \log_2 3 - 1$, leaving `3x+1` indistinguishable from `3x-1, 3x+5, 3x-5, 3x+7, 3x+11` to $O(2^{-B_{\min}})$.
   - **Primitive cycle valuation words (`[P3]`):** Across all `413` primitive cycles, cyclic holonomy, Kuranishi $\mathrm{ob}_2/\mathrm{ob}_3$, Kodaira–Spencer curvature/torsion, Gerstenhaber associators, Pinkham $T^2$ norms, and Tian–Todorov BV defects exhibit **`0 / 176`** Bonferroni-significant deviations (`|Z| >= 4.026`) despite `8 / 8` observables passing strict cyclic invariance (`0 / 6,017`) and massive sorted-multiset positive controls (`|Z| = 16.10..71.58`).

2. **Reproducibility (`[C]`):** Running `replay.sh` compiles and executes `inst1_deformation_mc.c`, `inst2_bulk_deformation.c`, and `inst3_cycle_deformation.c` under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, and `timeout 12s` per binary, completing in **`5.37 s`** (`< 20 s`) with **`0` errors** and **`0` overflows**.

**Final Epistemic Status:** **`[R]` Eliminated (`C487`, Test `524`).**

---

## Part II — Continent 488 (`Test 525`): Modular Curves $X_0(N)/X_1(N)$, Mazur's Eisenstein Ideal, Atkin–Lehner Involutions & Ribet Level-Lowering

# Wave 205B-B — Continent `C488` (Elimination Filter Test `525`): Modular Curves $X_0(N), X_1(N)$, Mazur's Eisenstein Ideal & Cuspidal Torsion, Atkin–Lehner Involutions, Brandt Matrices, and Ribet Level-Lowering on the Collatz Map

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific cycle obstruction (`0 / 176` Bonferroni exceedances at BOTH $|Z| \ge 3.574$ and $|Z| \ge 4.026$ across the complete `413`-cycle primitive atlas; `max |Z| = 1.13` under $\mathcal{P}(\mathbf{v})$ and `0.99` under $\mathcal{G}(L, S)$ in pooled `3x±d ALL StratB`; exact $2$-adic `5`-map conjugacy `[P1a]`, exact prime-affine `3`-map $d$-invariance `[P1b]`, and complete 512-bit bulk $d$-blindness `[P2]` certified at `0` replay errors).

---

## Executive Summary

Continent `C488` (Test `525`, strictly virgin `[0-HIT]` against the prior elimination ledger) tests whether the arithmetic geometry of modular curves—specifically Ogg's genus/cusp formulas for $X_0(N)$ and $X_1(N)$, Mazur's Eisenstein ideal $\mathfrak{I} = (T_\ell - (\ell+1), w_p + 1)$ and cuspidal torsion subgroup $|C(p)| = \operatorname{num}((p-1)/12)$, Atkin–Lehner involutions $w_p$, Eichler–Brandt quaternion matrices $B(\ell)$ on $B_{p,\infty}$, and Ribet's level-lowering congruences—can separate the Syracuse–Collatz map $T_{3,1}(x) = (3x+1)/2^{v_2(3x+1)}$ from its cycle-bearing siblings $T_{3,-1}, T_{3,5}, T_{3,d}$ or detect nontrivial cycle obstructions across the canonical `413`-cycle primitive atlas.

Across three standalone strict-C11 instruments (`inst1_modular_curves.c`, `inst2_bulk_modular_curves.c`, `inst3_cycle_modular_curves.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary in **`5.504s`** total wall time with **`0` errors**):

1. **Classical Modular-Curve Theorems Certified to `0` Errors `[C]`:** Exact Riemann–Hurwitz & Ogg genus/cusp verification for $X_0(N), X_1(N)$ ($N = 1 \dots 200$: all `15` $X_0$ genus-$0$, all `12` $X_0$ genus-$1$, all `11` $X_1$ genus-$0$ Mazur torsion levels, and $g(X_0^+(p))$ via Hurwitz class numbers); exact Manin–Heilbronn modular-symbol Hecke operators $T_\ell$ and Atkin–Lehner $w_p$ on $S_2^+(\Gamma_0(p))$ across all `16` primes $p \in [11, 71]$ verifying $[T_\ell, T_q] = [T_\ell, w_p] = 0$, $w_p^2 = I$, and exact Mazur Eisenstein divisibility $n_p \mid \det(T_\ell - (\ell+1)I)|_{\ker(w_p + I)}$; exact quaternion Brandt matrices $B(2), B(3), B(5)$ in $B_{p,\infty}$ across all `9` primes $p \equiv 3 \pmod 4$ in $[11, 71]$ verifying exact Eichler mass $\sum 1/e_i = (p-1)/12$ and exact Eichler–Brandt–Manin characteristic-polynomial isomorphism $\det(xI - B(\ell)) = (x - (\ell+1))\det(xI - T_\ell|_{S_2^+})$; and `4` explicit Ribet level-lowering witnesses (`37a` vs `37b` $\bmod 3$, `N=55 -> N=11` $\bmod 7$, `N=57 -> N=19` $\bmod 2$, `N=38 -> N=19` $\bmod 3$).
2. **Exact Structural $d$-Blindness Proved & Certified `[P1a]`, `[P1b]`, `[P2]`:** Modular-curve monodromy functionals of the $2$-adic Terras parity word are strictly identical across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, `992 / 992` checks, `0` diffs, `[P1a]`); prime-affine Schreier invariants on $\mathbb{Z}/p\mathbb{Z}$ are strictly identical across `3x+1 == 3x-1 == 3x+5` for all `10` primes $p \in [11, 43]$ (`0` diffs) while separating `5x+1` (`8/10`), `7x+1` (`9/10`), and Abelian `3x+p` (`10/10`, `[P1b]`); and high-altitude 512-bit bulk dynamics (`12` ensembles $\times$ `2,000` windows $\times$ `64` steps, `0` overflows) obey exact i.i.d. $\mathrm{Geom}(1/2)$ laws on Channel A and exact $\alpha_3$-Sturmian laws on Channel B (`0` `00`-collisions, `0` `111`-collisions, `0` balance violations across `768,000` `3x+d` steps), certifying complete bulk $d$-blindness (`max |t| = 2.14` across all `30` `3x+d` comparisons) while separating `SyncVM3(0.25)` at `51σ–60σ` (Channel A), rate-matched `IID-Carry(a3)` at `43σ–264σ` (Channel B), and `F2[t]` phase lock (`0 / 128,000` carries).
3. **Complete `413`-Cycle Primitive Atlas Null `[P3]`, `[C]`, `[R]`:** Eight strictly cyclic-shift-invariant (`0 / 6,017` shift errors, `max abs diff = 1.776e-15`), strongly arrangement-sensitive (`8 / 8` sorted-multiset positive controls at `10.9σ–66.3σ`) modular-curve observables yield **`0 / 176` Bonferroni exceedances** at both `3.574` and `4.026`, with pooled `3x±d ALL StratB` (`120` cycles) strictly null (`max |Z| = 1.13` under $\mathcal{P}(\mathbf{v})$, `0.99` under $\mathcal{G}(L, S)$).

---

## 1. Instrument 1 — Classical Modular Curves, Mazur's Eisenstein Ideal, Brandt Matrices, Ribet Level-Lowering & Structural Collatz Theorems (`inst1_modular_curves.c`)

### 1.1 Exact Riemann–Hurwitz & Ogg Genus/Cusp Audit (`N = 1..200`) `[C]`

For $X_0(N)$, with index $\mu_0(N) = N \prod_{p\mid N}(1 + 1/p)$, elliptic-point counts
$$\nu_2(N) = \begin{cases} 0 & 4 \mid N, \\ \prod_{p \mid N}\!\left(1 + \left(\frac{-4}{p}\right)\right) & 4 \nmid N, \end{cases} \qquad \nu_3(N) = \begin{cases} 0 & 9 \mid N, \\ \prod_{p \mid N}\!\left(1 + \left(\frac{-3}{p}\right)\right) & 9 \nmid N, \end{cases}$$
and Ogg's cusp formula $\nu_\infty(N) = \sum_{d \mid N} \varphi(\gcd(d, N/d))$, Riemann–Hurwitz gives $g(X_0(N)) = 1 + \frac{\mu_0(N)}{12} - \frac{\nu_2(N)}{4} - \frac{\nu_3(N)}{3} - \frac{\nu_\infty(N)}{2}$. For $X_1(N)$ ($N \ge 5$), $\mu_1(N) = \frac{1}{2}N^2\prod_{p\mid N}(1 - p^{-2})$, $\nu_{\infty,1}(N) = \frac{1}{2}\sum_{d\mid N}\varphi(d)\varphi(N/d)$, and $g(X_1(N)) = 1 + \frac{\mu_1(N)}{12} - \frac{\nu_{\infty,1}(N)}{2}$.

Exact verification across $N = 1 \dots 200$ (`0` errors):
- **All `15` genus-$0$ levels of $X_0(N)$:** `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25}`.
- **All `12` genus-$1$ levels of $X_0(N)$:** `{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49}`.
- **All `11` genus-$0$ levels of $X_1(N)$ (Mazur's Torsion Theorem):** `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}`; higher levels verified: $g(X_1(11, 13, 17, 19)) = (1, 2, 5, 7)$.
- **Ogg prime genus formula:** $g(X_0(p)) = \lfloor(p+1)/12\rfloor - \mathbf{1}[p \equiv 1 \pmod{12}]$ holds for every prime $5 \le p \le 199$ (`0` errors), including $g(X_0(37, 43, 53, 67, 71)) = (2, 3, 4, 5, 6)$.
- **Atkin–Lehner quotient genus $g(X_0^+(p))$:** Via Hurwitz class-number fixed-point counts $\nu(w_p) = h(-4p)$ ($p \equiv 1 \pmod 4$) and $\nu(w_p) = h(-p) + h(-4p)$ ($p \equiv 3 \pmod 4$), Riemann–Hurwitz $2g(X_0(p)) - 2 = 2(2g(X_0^+(p)) - 2) + \nu(w_p)$ matches $\dim \ker(w_p - I)|_{S_2^+(\Gamma_0(p))}$ with **`0` errors** across all `16` primes $p \in [11, 71]$, confirming $g(X_0^+(37)) = 1$ and Ogg's maximal supersingular prime $g(X_0^+(71)) = 0$.

### 1.2 Exact Manin Modular Symbols, Mazur's Eisenstein Ideal $\mathfrak{I} = (T_\ell - (\ell+1), w_p + 1)$, & Quaternion Brandt Matrices `[C]`

For each squarefree level $N$, `inst1_modular_curves.c` constructs $M_2^+(\Gamma_0(N)) = \mathbb{Q}[\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})] / \langle [x]+[xS], [x]+[xR]+[xR^2], [x]-[\iota x] \rangle$ and the cuspidal homology $S_2^+(\Gamma_0(N)) = \ker(\delta)$ in exact 128-bit rational arithmetic, computes exact Hecke operators $T_\ell$ ($\ell \in \{2, 3, 5, 7, 11, 13\}, \ell \neq p$) via Heilbronn–Merel matrices ($a > b \ge 0, d > c \ge 0, ad - bc = \ell$) and exact Atkin–Lehner involutions $w_p$ via Manin continued fractions of $d/p$, and independently cross-checks `rat_det` against Faddeev–LeVerrier exact integer characteristic polynomials.

For all `9` primes $p \equiv 3 \pmod 4$ in $[11, 71]$, the instrument independently constructs the definite quaternion algebra $B_{p,\infty} = \left(\frac{-1,-p}{\mathbb{Q}}\right)$ from the maximal order $\mathcal{O}_0 = \mathbb{Z} + \mathbb{Z}i + \mathbb{Z}\frac{1+j}{2} + \mathbb{Z}\frac{i+k}{2}$, enumerates all $H(p)$ right ideal classes via $\ell$-subideal BFS certified by the exact Eichler mass formula $\sum_{i=1}^{H} 1/e_i = (p-1)/12$, computes exact Brandt matrices $B(2), B(3), B(5)$ by 4D LLL + Fincke–Pohst short-vector counting, and verifies:
1. Row sums $\sum_j B_{ij}(\ell) = \ell + 1$, Eichler-weight symmetry $e_j B_{ij}(\ell) = e_i B_{ji}(\ell)$, and commutativity $[B(\ell), B(q)] = 0$;
2. **Exact Eichler–Brandt–Manin Isospectrality:** $\det(xI - B(\ell)) = (x - (\ell+1))\det(xI - T_\ell|_{S_2^+(\Gamma_0(p))})$ across all `9` primes $\times$ `3` Hecke primes (`0` errors). Explicitly, at $p=11$ ($H=2, e=(2,3)$): $B(2) = \begin{pmatrix}1 & 2 \\ 3 & 0\end{pmatrix}$; at $p=23$ ($H=3, e=(2,1,3)$): $B(2) = \begin{pmatrix}1 & 2 & 0 \\ 1 & 1 & 1 \\ 0 & 3 & 0\end{pmatrix}$.

| $p$ | $g(X_0(p))$ | $g^+$ ($w_p=+1$) | $g^-$ ($w_p=-1$) | $n_p = \operatorname{num}(\frac{p-1}{12})$ | $\det(T_2 - 3I)\big\|_{S_2}$ | $\det(T_2 - 3I)\big\|_{\ker(w_p+I)}$ | Divisible by $n_p$ ($\forall \ell \in \{2,3,5,7,11,13\}$) | Independent Verification |
|---:|---:|---:|---:|---:|---:|---:|:---:|:---|
| `11` | `1` | `0` | `1` | `5` | `-5` | `-5` | `YES` | Manin + Mazur + Brandt ($H=2$) |
| `13` | `0` | `0` | `0` | `1` | `—` | `—` | trivial | $g=0$ |
| `17` | `1` | `0` | `1` | `4` | `-4` | `-4` | `YES` | Manin + Mazur |
| `19` | `1` | `0` | `1` | `3` | `-3` | `-3` | `YES` | Manin + Mazur + Brandt ($H=2$) |
| `23` | `2` | `0` | `2` | `11` | `11` | `11` | `YES` | Manin + Mazur + Brandt ($H=3$) |
| `29` | `2` | `0` | `2` | `7` | `14` | `14` | `YES` | Manin + Mazur |
| `31` | `2` | `0` | `2` | `5` | `5` | `5` | `YES` | Manin + Mazur + Brandt ($H=3$) |
| `37` | `2` | `1` | `1` | `3` | `15` | `-3` | `YES` | Manin + Mazur (`37b` Eis, `37a` non-Eis) |
| `41` | `3` | `0` | `3` | `10` | `-20` | `-20` | `YES` | Manin + Mazur |
| `43` | `3` | `1` | `2` | `7` | `-35` | `7` | `YES` | Manin + Mazur + Brandt ($H=4$) |
| `47` | `4` | `0` | `4` | `23` | `23` | `23` | `YES` | Manin + Mazur + Brandt ($H=5$) |
| `53` | `4` | `1` | `3` | `13` | `104` | `-26` | `YES` | Manin + Mazur |
| `59` | `5` | `0` | `5` | `29` | `-58` | `-58` | `YES` | Manin + Mazur + Brandt ($H=6$) |
| `61` | `4` | `1` | `3` | `5` | `40` | `-10` | `YES` | Manin + Mazur |
| `67` | `5` | `2` | `3` | `11` | `-209` | `-11` | `YES` | Manin + Mazur + Brandt ($H=6$) |
| `71` | `6` | `0` | `6` | `35` | `315` | `315` | `YES` | Manin + Mazur + Brandt ($H=7$) |

Observe that at every split level ($p \in \{37, 43, 53, 61, 67\}$ with $g^+ > 0$), Mazur's divisibility $n_p \mid \det(T_\ell - (\ell+1)I)$ localizes strictly to the Atkin–Lehner $-1$ eigenspace $\ker(w_p + I)$ (e.g., at $p=37$: $\det(T_2-3I)|_{37a} = -5 \not\equiv 0 \pmod 3$, whereas $\det(T_2-3I)|_{37b} = -3 \equiv 0 \pmod 3$), directly certifying both generators of $\mathfrak{I} = (T_\ell - (\ell+1), w_p + 1)$.

### 1.3 Exact Ribet Level-Lowering Congruence Witnesses `[C]`

Computing exact Manin-symbol characteristic polynomials of $T_\ell$ on $S_2^+(\Gamma_0(N))$ and dividing out oldform factors $(x - a_\ell(f_{N_2}))^2$ certifies four Ribet congruences with `0` errors across `6` primes $\ell \nmid N_1$ each:
1. **`37a` vs `37b` $\bmod 3$:** `37b` ($w_{37}=-1$) satisfies $a_\ell(37b) \equiv \ell+1 \pmod 3$ on `6/6` primes $\ell \in \{2,3,5,7,11,13\}$, while `37a` ($w_{37}=+1$, analytic rank $1$) fails Eisenstein congruence on `5/6` primes.
2. **`N = 55 -> N = 11` $\bmod 7$:** Ribet level-raising criterion $7 \mid (5+1)^2 - a_5(11a)^2 = 36 - 1 = 35$ with $\bar{\rho}_{11a, 7}$ irreducible; exact newform polynomial $P^{\text{new}}_{55,\ell}(a_\ell(11a)) \equiv 0 \pmod 7$ for all `6` primes $\ell \in \{2,3,7,13,17,19\}$.
3. **`N = 57 -> N = 19` $\bmod 2$:** $2 \mid (3+1)^2 - a_3(19a)^2 = 16 - 4 = 12$ with $\bar{\rho}_{19a, 2}$ irreducible (since $|E_{19a}(\mathbb{Q})_{\text{tors}}| = 3$ is odd); $P^{\text{new}}_{57,\ell}(a_\ell(19a)) \equiv 0 \pmod 2$ for all `6` primes $\ell \in \{2,5,7,11,13,17\}$.
4. **`N = 38 -> N = 19` $\bmod 3$:** $3 \mid (2+1)^2 - a_2(19a)^2 = 9$; $P^{\text{new}}_{38,\ell}(a_\ell(19a)) \equiv 0 \pmod 3$ for all `6` primes $\ell \in \{3,5,7,11,13,17\}$.

*(Sharpness remark: at $N = 33 = 3 \cdot 11$, although $5 \mid (3+1)^2 - a_3(11a)^2 = 15$, $\bar{\rho}_{11a, 5}$ is reducible/Eisenstein, and indeed `33a` is NOT congruent to `11a` $\bmod 5$ — confirming the exact necessity of Ribet's irreducibility hypothesis.)*

### 1.4 Theorem `[P1a]`: Exact $2$-Adic Ruler-Word Modular-Curve Monodromy Conjugacy

**Theorem `[P1a]`:** *For every $k \ge 1$ and every pair of odd integers $(q, d)$, the $k$-step Terras parity-vector map $\Phi_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$, $\Phi_{q,d}^{(k)}(x) = (b_0(x), \dots, b_{k-1}(x))$ with $\tilde{T}_{q,d}(n) = n/2$ ($2\mid n$) and $(qn+d)/2$ ($2\nmid n$), is a bijection. Consequently, for ANY representation $\rho: \{0,1\}^* \to \operatorname{End}(H_1(X_0(p), \mathbb{Z}))$ (including non-commuting Brandt/Atkin–Lehner monodromy words $\rho(\mathbf{b}) = \prod_{j=0}^{k-1} M_{b_j}$), the multiset $\{\operatorname{tr}(\rho(\Phi_{q,d}^{(k)}(x))) : x \in \mathbb{Z}/2^k\mathbb{Z}\}$ is strictly independent of $(q, d)$.*

*Proof:* Induct on $k$. For $k=1$, $\Phi_{q,d}^{(1)}(x) = x \bmod 2$ is bijective on $\mathbb{Z}/2\mathbb{Z}$. For the inductive step, if $x \equiv y \pmod{2^{k-1}}$ with $y = x + 2^{k-1}$, then $b_0(x) = b_0(y)$; if $2\mid x$ then $\tilde{T}_{q,d}(y) = \tilde{T}_{q,d}(x) + 2^{k-2}$, while if $2\nmid x$ then $\tilde{T}_{q,d}(y) = \tilde{T}_{q,d}(x) + q \cdot 2^{k-2} \equiv \tilde{T}_{q,d}(x) + 2^{k-2} \pmod{2^{k-1}}$ because $q$ is odd. Inductively, the first $k-1$ parity bits coincide while the $k$-th bit flips: $b_{k-1}(x + 2^{k-1}) = 1 - b_{k-1}(x)$. Thus $\Phi_{q,d}^{(k)}$ is injective on the finite set $\mathbb{Z}/2^k\mathbb{Z}$, hence bijective. Any observable depending solely on $\Phi_{q,d}^{(k)}(x)$ therefore pushes the uniform counting measure on $\mathbb{Z}/2^k\mathbb{Z}$ forward to the identical uniform measure on $\{0,1\}^k$ for all odd $(q, d)$. $\square$

**Computational Audit `[C]`:** Verified across $k = 3 \dots 7$ and all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) using the non-commuting $X_0(11)$ Brandt/Atkin–Lehner generators $M_0 = B(2) = \begin{pmatrix}1 & 2 \\ 3 & 0\end{pmatrix}$ and $M_1 = \begin{pmatrix}0 & 1 \\ -1 & 0\end{pmatrix}$: exact bijection + exact sorted trace multiset identity across **`992 / 992` checks (`0` diffs)**.

### 1.5 Theorem `[P1b]`: Prime-Affine Schreier $X_0(p)$ / Eisenstein-Ideal Rigidity

**Theorem `[P1b]`:** *Let $p$ be an odd prime with $p \nmid 2qd$, and let $G_p(q, d)$ be the $2$-regular Collatz affine Schreier digraph on $\mathbb{Z}/p\mathbb{Z}$ with edges $E_0(x) = 2^{-1} x \bmod p$ and $E_1(x) = 2^{-1}(qx + d) \bmod p$. Then the scaling map $\psi_d(x) = d \cdot x \bmod p$ is a digraph isomorphism $G_p(q, 1) \xrightarrow{\sim} G_p(q, d)$. In contrast, for $d \equiv 0 \pmod p$ (the Abelian map $3x+p$), $0$ is a common fixed point of $E_0$ and $E_1$, the digraph disconnects into $\ge 2$ components, and the commutator $[E_0, E_1]$ acts trivially (whereas for $p \nmid d$, $[E_0, E_1](x) = x + \frac{d(q-1)}{2q} \bmod p$ has exact order $p$ when $p \nmid (q-1)$).*

*Proof:* Since $p \nmid d$, $\psi_d$ is a bijection on $\mathbb{Z}/p\mathbb{Z}$. Moreover,
$$E_0(\psi_d(x)) = 2^{-1}(dx) = d(2^{-1}x) = \psi_d(E_0(x)), \qquad E_1^{(d)}(\psi_d(x)) = 2^{-1}(qdx + d) = d \cdot 2^{-1}(qx + 1) = \psi_d(E_1^{(1)}(x)).$$
Hence every graph-isomorphism, spectral, cycle-decomposition, commutator, or $X_0(p)$-coupled invariant of $G_p(q, d)$ is strictly independent of $d \in (\mathbb{Z}/p\mathbb{Z})^\times$. For $d \equiv 0 \pmod p$, both $E_0$ and $E_1$ are linear multiplications ($x \mapsto 2^{-1}x$ and $x \mapsto 2^{-1}qx$), which commute ($[E_0, E_1] = \mathrm{id}$, $p$ fixed points) and leave $\{0\}$ isolated from $(\mathbb{Z}/p\mathbb{Z})^\times$. $\square$

**Computational Audit `[C]`:** Verified across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$: explicit $\psi_d$ edge-intertwining verified (`0` errs), exact `3`-map $d$-invariance **`3x+1 == 3x-1 == 3x+5` (`10/10` primes, `0` diffs)** across all `10` Schreier invariants (`n_components, n_fixed_both, comm_fixed, E1 cycles, E0E1 cycles, tr(A^3), tr(A^4), tr(A^5)`), while strictly separating `5x+1` (`8/10`), `7x+1` (`9/10`), and Abelian `3x+p` (`10/10`).

---

## 2. Instrument 2 — High-Altitude 512-Bit Bulk $X_0(N)$ Cuspidal-Torsion, Atkin–Lehner Parity & Eisenstein-Congruence Dynamics (`inst2_bulk_modular_curves.c`)

### 2.1 Theorem `[P2]`: Exact Bulk $\mathrm{Geom}(1/2)$ Valuation Law, $\alpha_3$-Sturmian Carry Law, $\mathbb{F}_2[t]$ Phase Lock & $d$-Blindness

**Theorem `[P2]`:** *On a Benford-stationary high-altitude odd orbit $x_t \ge 2^{300}$ of $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ ($q \in \{3, 5, 7\}$, odd $|d| \le 11$) over a window of $W = 64$ odd steps:*
1. *(Channel A — Valuation Law):* By `[P1a]`, the $2$-adic valuation word $(v_0, \dots, v_{W-1})$ is i.i.d. $\mathrm{Geom}(1/2)$ up to $O(2^{-300})$ boundary truncation, independent of $d$ and $q$. Therefore:
   - $\mathbb{E}[\mathrm{A1\_WL37}] = \mathbb{E}[\operatorname{tr}(M(v_t)M(v_{t+1}))]$ on $H_1^+(X_0(37), \mathbb{Z})$ ($M(1)=w_{37}=\mathrm{diag}(+1,-1)$, $M(\ge 2)=T_2=\mathrm{diag}(-2,0)$) equals $\frac{1}{4}(2) + \frac{1}{2}(-2) + \frac{1}{4}(4) = \mathbf{1/2 = 0.500000}$ (vs. $\mathbf{9/8 = 1.125000}$ under `SyncVM3(0.25)`).
   - $\mathbb{E}[\mathrm{A2\_Eis}] = \mathbb{E}[(e(v_t)-e(v_{t+1}))^2]$ ($e \in \{5,4,3\}$ from $|a_2(E_p)-3|$ at $X_0(11,17,19)$) equals $2\operatorname{Var}(e) = \mathbf{11/8 = 1.375000}$ (vs. $\mathbf{33/32 = 1.031250}$ under `SyncVM3(0.25)`).
   - $\mathbb{E}[\mathrm{A3\_Gen}] = \mathbb{E}[|g(v_t)-g(v_{t+1})|]$ ($g \in \{0,1,2,3\}$ at $X_0(13,11,23,43)$) equals $\mathbf{35/32 = 1.093750}$ (vs. $\mathbf{105/128 = 0.8203125}$ under `SyncVM3(0.25)`).
2. *(Channel B — Exact $\alpha_3$-Sturmian Carry Law & $\mathbb{F}_2[t]$ Phase Lock):* Let $\theta_t = \{\log_2 x_t\} \in [0, 1)$ and $c_t = B(qx_t+d) - B(x_t) - \lfloor \log_2 q \rfloor \in \{0, 1\}$. Since $\log_2(qx_t + d) = \log_2 x_t + \log_2 q + O(x_t^{-1})$, for $q=3$ with $\alpha_3 = \log_2 3 - 1 \approx 0.5849625 \in (1/2, 2/3)$ and $x_t \ge 2^{300}$, the carry word $(c_t)$ is the exact Sturmian rotation word $c_t = \mathbf{1}[\theta_t + \alpha_3 \ge 1]$ up to $O(2^{-300})$ measure near the cutpoint, strictly forbidding `00` and `111`, obeying exact Sturmian balance $|\#_1(I) - \#_1(J)| \le 1$ and discrepancy $\le 1$, with exact $2$-letter frequencies $\mathbb{P}(00)=0, \mathbb{P}(01)=\mathbb{P}(10)=1-\alpha_3, \mathbb{P}(11)=2\alpha_3-1$ and $3$-letter frequencies $\mathbb{P}(010)=2-3\alpha_3, \mathbb{P}(011)=\mathbb{P}(110)=2\alpha_3-1, \mathbb{P}(101)=1-\alpha_3$. Hence, identically across all six `3x+d` maps:
   - $\mathbb{E}[\mathrm{B1\_Br11}] = \mathbb{E}[\operatorname{tr}(B(c_t)B(c_{t+1})) - (\ell(c_t)+1)(\ell(c_{t+1})+1)] = 5 - 2\log_2 3 = \mathbf{1.830075}$ (vs. $(3-\log_2 3)^2 = \mathbf{2.002331}$ for `IID-Carry(a3)`, and $\mathbf{4.000000}$ for $\mathbb{F}_2[t]$).
   - $\mathbb{E}[\mathrm{B2\_Maz3}] = 12 - 5\log_2 3 = \mathbf{4.075187}$ (vs. $\mathbf{7.170260}$ for `IID-Carry(a3)`, and $\mathbf{11.000000}$ for $\mathbb{F}_2[t]$).
   - $\mathbb{E}[\mathrm{B3\_Rib37}] = \mathbb{E}[(-1)^{c_t+c_{t+1}}] = 4\log_2 3 - 7 = \mathbf{-0.660150}$ (vs. $(3-2\log_2 3)^2 = \mathbf{+0.028875}$ for `IID-Carry(a3)`, $\mathbf{+1.000000}$ for $\mathbb{F}_2[t]$, $9-4\log_2 5 = \mathbf{-0.287712}$ for `5x+1`, and $4\log_2 7 - 11 = \mathbf{+0.229420}$ for `7x+1`).
   - On carry-free $\mathbb{F}_2[t]$, $\deg((t+1)x + 1) = \deg(x) + 1$ identically, forcing the exact phase lock $c_t \equiv 0$. $\square$

### 2.2 Bulk Measurements (`12` Ensembles $\times$ `2,000` Benford-Stationary 512-Bit Windows $\times$ `64` Steps; `0` Overflows) `[C]`

| Ensemble | `A1_WL37` | `A2_Eis` | `A3_Gen` | `B1_Br11` | `B2_Maz3` | `B3_Rib37` | `c_rate` | `#(00)` | `#(111)` | `maxDisc` | `BalViol` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.4991` | `1.3784` | `1.0960` | `1.8301` | `4.0753` | `-0.6602` | `0.5851` | `0` | `0` | `0.9970` | `0` |
| `3x-1` | `0.5061` | `1.3683` | `1.0890` | `1.8303` | `4.0759` | `-0.6606` | `0.5850` | `0` | `0` | `0.9970` | `0` |
| `3x+5` | `0.4976` | `1.3766` | `1.0942` | `1.8304` | `4.0750` | `-0.6607` | `0.5844` | `0` | `0` | `0.9970` | `0` |
| `3x-5` | `0.4968` | `1.3762` | `1.0944` | `1.8303` | `4.0756` | `-0.6605` | `0.5849` | `0` | `0` | `0.9970` | `0` |
| `3x+7` | `0.5092` | `1.3653` | `1.0861` | `1.8299` | `4.0743` | `-0.6599` | `0.5848` | `0` | `0` | `0.9970` | `0` |
| `3x+11` | `0.5063` | `1.3719` | `1.0944` | `1.8299` | `4.0751` | `-0.6599` | `0.5851` | `0` | `0` | `0.9970` | `0` |
| `5x+1` | `0.5037` | `1.3766` | `1.0971` | `2.7122` | `8.7472` | `-0.2878` | `0.3221` | `44,868` | `0` | `17.4376` | `0` |
| `7x+1` | `0.4903` | `1.3789` | `1.0971` | `1.3855` | `6.7617` | `+0.2290` | `0.8071` | `0` | `52,334` | `14.7323` | `0` |
| `F2[t]` | `0.5010` | `1.3767` | `1.0929` | `4.0000` | `11.0000` | `+1.0000` | `0.0000` | `126,000` | `0` | `37.4376` | `0` |
| `SyncVM3(0.25)` | `1.1137` | `1.0328` | `0.8216` | `3.1076` | `9.2973` | `+0.4377` | `0.2505` | `76,711` | `5,917` | `35.4376` | `29,950` |
| `Geom(1/2)` | `0.4933` | `1.3850` | `1.0988` | `2.2481` | `7.3757` | `+0.0014` | `0.5007` | `31,451` | `15,631` | `17.8526` | `30,000` |
| `IID-Carry(a3)` | `0.4949` | `1.3799` | `1.0981` | `2.0037` | `7.1715` | `+0.0301` | `0.5847` | `21,788` | `24,803` | `13.0978` | `30,000` |

### 2.3 Welch $t$-Statistics vs. `3x+1` `[C]`

| Ensemble | `t(A1)` | `t(A2)` | `t(A3)` | `t(B1)` | `t(B2)` | `t(B3)` | `t(rate)` |
|:---|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | `+0.64` | `-1.45` | `-1.50` | `+0.96` | `+1.11` | `-0.96` | `-0.35` |
| `3x+5` | `-0.14` | `-0.25` | `-0.39` | `+1.24` | `-0.50` | `-1.24` | `-2.79` |
| `3x-5` | `-0.22` | `-0.31` | `-0.35` | `+0.79` | `+0.59` | `-0.79` | `-0.70` |
| `3x+7` | `+0.94` | `-1.90` | `-2.14` | `-0.66` | `-1.68` | `+0.66` | `-0.99` |
| `3x+11` | `+0.67` | `-0.93` | `-0.33` | `-0.59` | `-0.34` | `+0.59` | `+0.38` |
| `5x+1` | `+0.42` | `-0.26` | `+0.25` | **`+2277.17`** | **`+6915.02`** | **`+778.61`** | `-1081.50` |
| `7x+1` | `-0.83` | `+0.08` | `+0.25` | **`-1950.03`** | **`+2489.83`** | **`+1950.03`** | `+924.83` |
| `F2[t]` | `+0.18` | `-0.24` | `-0.66` | **`+13402.48`** | **`+16613.79`** | **`+5126.97`** | `-3369.79` |
| `SyncVM3(0.25)` | **`+56.90`** | **`-51.28`** | **`-59.68`** | `+245.67` | `+491.91` | `+372.09` | `-213.96` |
| `Geom(1/2)` | `-0.54` | `+0.94` | `+0.59` | `+96.11` | `+278.50` | `+234.19` | `-59.10` |
| `IID-Carry(a3)` | `-0.40` | `+0.22` | `+0.44` | **`+43.31`** | **`+263.87`** | **`+243.81`** | `-0.29` |

**Bulk Diagnosis `[R][C]`:** Complete **bulk $d$-blindness** holds across all six `3x+d` maps (`max |t| = 2.14` across all `30` Channel A/B comparisons; `0 / 768,000` `00`-collisions, `0 / 768,000` `111`-collisions, `0` balance violations, `maxDisc = 0.9970 < 1.0`), while Channel A cleanly detects synthetic Markov memory in `SyncVM3(0.25)` (`+56.90σ, -51.28σ, -59.68σ`) and Channel B separates `3x+d` from all six non-`3x+d` controls—including exact rate-matched `IID-Carry(a3)` (`t(rate) = -0.29`) at `+43.31σ` (`B1`), `+263.87σ` (`B2`), and `+243.81σ` (`B3`).

---

## 3. Instrument 3 — Complete `413`-Cycle Primitive Modular-Curve Atlas (`inst3_cycle_modular_curves.c`)

### 3.1 Lemma `[P3]` & Canonical Census Certification `[C]`

**Lemma `[P3]`:** *On the canonical primitive cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, |d|) = 1$, $\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, minimal period $L \ge 5$), stratified into `StratA` ($x_{\min} < |d|$) and `StratB` ($x_{\min} > |d|$), every positive cycle of $T_{q,-|d|}$ satisfies $x_{\min} \ge |d|/(q-2)$. For $q=3$, this yields $x_{\min} \ge |d|$, and since $\gcd(x_{\min}, |d|) = 1$ with $L \ge 5$ excludes $x_{\min} = |d|$, the stratum `3x-d StratA` is strictly empty (`0` cycles).*

*Proof:* At the minimum element $x_{\min}$ of a positive cycle of $T_{q,-|d|}$, the next iterate satisfies $x_{\min} \le T_{q,-|d|}(x_{\min}) = (q x_{\min} - |d|)/2^{v_0} \le (q x_{\min} - |d|)/2$, whence $(q-2) x_{\min} \ge |d|$. For $q=3$, $x_{\min} \ge |d|$; equality with $\gcd(x_{\min}, |d|) = 1$ forces $x_{\min} = |d| = 1$, which is the $L=1$ fixed point $T_{3,-1}(1)=1$. $\square$

**Census Audit `[C]`:** Exact **`413` primitive cycles**, `max_L = 167`, `max_S = 393`, `0` step-by-step closure errors, `11` non-empty disjoint strata (`3x-d StratA = 0`), **`120` cycles** in pooled `3x±d ALL StratB` (`41` in `3x+d StratB` + `79` in `3x-d StratB`), and **`6,017` non-trivial cyclic shifts** ($\sum (L_c - 1)$).

### 3.2 Eight Strictly Cyclic-Shift-Invariant Modular-Curve Observables & Self-Audits `[C]`

On each cycle's valuation word $\mathbf{v} = (v_0, \dots, v_{L-1})$ (indices mod $L$), we evaluate:
1. **`O1_WL37`**: Cyclic $X_0(37)$ Atkin–Lehner $w_{37}$ / Hecke $T_2$ pair trace $\frac{1}{L}\sum \operatorname{tr}(M(v_i)M(v_{i+1}))$.
2. **`O2_Br11`**: Cyclic $B_{11,\infty}$ Brandt $B(2), B(3), B(5)$ Eisenstein-subtracted cuspidal pair trace $\frac{1}{L}\sum a_{\ell(v_i)}(11a)a_{\ell(v_{i+1})}(11a)$.
3. **`O3_EisD`**: Cyclic Mazur Eisenstein-ideal defect energy $\frac{1}{L}\sum (e(v_i)-e(v_{i+1}))^2$ ($e \in \{5,4,3,11\}$ from $X_0(11,17,19,23)$).
4. **`O4_OggG`**: Cyclic Ogg $X_0(p)$ genus transition gradient $\frac{1}{L}\sum |g(X_0(p(v_i))) - g(X_0(p(v_{i+1})))|$.
5. **`O5_Br23`**: Cyclic 3-step non-commuting $3\times 3$ Brandt $B_{23,\infty}$ word trace $\frac{1}{L}\sum \operatorname{tr}(A(v_i)A(v_{i+1})A(v_{i+2}))$ with $A \in \{\frac{1}{3}B(2), \frac{1}{9}B(2)^2, \mathrm{diag}(1,-1,0)\}$.
6. **`O6_MonC`**: Cyclic non-abelian $\mathrm{SO}(3)$ Mazur-torsion monodromy commutator curvature $\frac{1}{L}\sum \|[R(v_i), R(v_{i+1})]\|_F^2$ (rotations by $2\pi/n_p$ for $n_p \in \{5, 3, 11, 7\}$).
7. **`O7_SL5R`**: Cyclic 4-step non-abelian $\mathrm{SL}_2(\mathbb{F}_5)$ ($n_{11}=5$) modular-curve monodromy trace $\frac{1}{L}\sum \cos(2\pi \operatorname{tr}(G(v_i)G(v_{i+1})G(v_{i+2})G(v_{i+3}))/5)$.
8. **`O8_Cov2`**: Cyclic lag-2 Mazur cuspidal-torsion autocovariance $\frac{1}{L}\sum (\log n_{p(v_i)} - \bar{c})(\log n_{p(v_{i+2})} - \bar{c})$.

**Self-Audits (`0` errors):**
- **Cyclic-shift invariance:** **`0 / 6,017`** errors across all `413` cycles $\times$ `8` observables (`max abs diff = 1.776e-15`).
- **Sorted-multiset positive control (arrangement sensitivity, pooled `413` cycles under $\mathcal{P}(\mathbf{v})$):** **`8 / 8` sensitive** (`O1=+53.2`, `O2=+51.9`, `O3=-33.3`, `O4=-66.3`, `O5=+20.6`, `O6=-52.2`, `O7=-16.7`, `O8=+10.9`).

### 3.3 Complete `176`-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls, $M = 1{,}000$ Samples/Cycle/Null) `[C]`

Bonferroni $\alpha = 0.01$ thresholds: `4.026` (full `176`-cell family) and `3.574` (sub-family benchmark).

#### Table 3A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`n`) | `O1_WL37` | `O2_Br11` | `O3_EisD` | `O4_OggG` | `O5_Br23` | `O6_MonC` | `O7_SL5R` | `O8_Cov2` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` (`92`) | `+0.27` | `+0.93` | `-0.58` | `-0.36` | `+0.93` | `+0.68` | `+0.37` | `-0.77` |
| `3x+d StratB` (`41`) | `-0.26` | `-0.78` | `-0.55` | `+0.30` | `-0.73` | `-0.57` | `-0.56` | `-1.13` |
| `3x-d StratB` (`79`) | `-1.21` | `-0.26` | `-0.62` | `+0.77` | `-0.25` | `+1.38` | `+0.62` | `+0.05` |
| `5x+d StratA` (`34`) | `-0.03` | `-0.32` | `+1.00` | `+0.49` | `-1.92` | `+0.16` | `+1.07` | `+1.95` |
| `5x+d StratB` (`74`) | `+1.41` | `+0.82` | `+0.05` | `-1.25` | `+0.73` | `-1.48` | `-2.73` | `+0.30` |
| `5x-d StratA` (`10`) | `-1.09` | `-0.74` | `-0.58` | `+1.02` | `-1.94` | `+0.93` | `-1.35` | `-0.42` |
| `5x-d StratB` (`21`) | `+0.87` | `+1.82` | `+1.20` | `-1.42` | `+1.38` | `+0.54` | `-0.40` | `+1.10` |
| `7x+d StratA` (`10`) | `-0.62` | `+0.10` | `+1.20` | `+0.60` | `+0.40` | `+1.72` | `-0.26` | `+1.50` |
| `7x+d StratB` (`6`) | `+0.35` | `+1.43` | `-1.08` | `-1.48` | `+1.54` | `+0.46` | `-0.05` | `-0.57` |
| `7x-d StratA` (`4`) | `+0.66` | `+1.46` | `-1.42` | `-1.35` | `+0.32` | `+0.13` | `+0.38` | `-2.65` |
| `7x-d StratB` (`42`) | `+1.89` | `+0.36` | `-0.51` | `-1.16` | `+0.41` | `-3.51` | `+0.93` | `+0.53` |
| **`3x±d ALL StratB` (`120`)** | **`-1.13`** | **`-0.66`** | **`-0.82`** | **`+0.80`** | **`-0.63`** | **`+0.80`** | **`+0.18`** | **`-0.62`** |

#### Table 3B: Geometric Composition Null $\mathcal{G}(L, S)$ (`88` Disjoint Cells + Pooled `3x±d ALL StratB`)

| Stratum (`n`) | `O1_WL37` | `O2_Br11` | `O3_EisD` | `O4_OggG` | `O5_Br23` | `O6_MonC` | `O7_SL5R` | `O8_Cov2` |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d StratA` (`92`) | `-0.31` | `+0.91` | `-0.92` | `+0.21` | `+1.23` | `+0.86` | `+0.25` | `-0.48` |
| `3x+d StratB` (`41`) | `-0.17` | `+0.56` | `+0.36` | `+0.42` | `+0.03` | `-0.45` | `-0.88` | `-1.10` |
| `3x-d StratB` (`79`) | `-1.10` | `+0.10` | `-0.32` | `+0.36` | `+0.48` | `+0.90` | `+0.44` | `-0.26` |
| `5x+d StratA` (`34`) | `-0.90` | `+0.36` | `-0.22` | `+2.03` | `-2.14` | `+0.28` | `+0.08` | `+0.99` |
| `5x+d StratB` (`74`) | `+1.56` | `-0.26` | `+0.51` | `-1.32` | `-0.15` | `-1.51` | `-1.58` | `+1.18` |
| `5x-d StratA` (`10`) | `-0.92` | `-0.60` | `+0.06` | `+1.00` | `-1.44` | `-1.09` | `-1.99` | `-0.82` |
| `5x-d StratB` (`21`) | `+1.13` | `+1.10` | `+0.02` | `-1.19` | `+1.07` | `-0.26` | `-0.42` | `+0.85` |
| `7x+d StratA` (`10`) | `-0.74` | `-0.11` | `+1.70` | `+0.51` | `-0.31` | `-0.55` | `-0.64` | `+1.49` |
| `7x+d StratB` (`6`) | `+0.23` | `+0.82` | `-0.56` | `-1.03` | `+0.93` | `+0.60` | `-0.32` | `-0.52` |
| `7x-d StratA` (`4`) | `+0.20` | `+1.46` | `-0.82` | `-0.60` | `+0.25` | `+0.05` | `+0.07` | `-2.60` |
| `7x-d StratB` (`42`) | `+2.93` | `+0.43` | `+0.25` | `-2.10` | `+0.33` | `+0.03` | `+2.24` | `+0.20` |
| **`3x±d ALL StratB` (`120`)** | **`-0.99`** | **`+0.41`** | **`-0.05`** | **`+0.54`** | **`+0.41`** | **`+0.46`** | **`-0.15`** | **`-0.85`** |

**Cycle-Atlas Diagnosis `[R][C]`:**
- **`0 / 176` cells** reach $|Z| \ge 3.574$ and **`0 / 176` cells** reach $|Z| \ge 4.026$ (`max |Z| = 3.51` under $\mathcal{P}(\mathbf{v})$ and `2.93` under $\mathcal{G}(L, S)$ across all `176` disjoint tests).
- In the target pooled **`3x±d ALL StratB` (`120` cycles)** regime, all `16` tests sit inside `[-1.13, +0.80]` (`max |Z| = 1.13` under $\mathcal{P}(\mathbf{v})$, `0.99` under $\mathcal{G}(L, S)$).

---

## 4. Final Epistemic Verdict `[R]`

**Continent `C488` (Test `525` — Modular Curves $X_0(N), X_1(N)$, Mazur's Eisenstein Ideal & Cuspidal Torsion, Ogg's Formulas, Atkin–Lehner Involutions, Brandt Matrices & Ribet Level-Lowering) is `[R]` ELIMINATED as a $3x+1$-specific cycle obstruction.**

Every classical theorem of the domain verifies to exactness (`0` errors across `200` levels, `16` prime-level Manin–Heilbronn/Atkin–Lehner/Mazur spaces, `9` exact quaternion Brandt-matrix primes, and `4` Ribet level-lowering witnesses), yet the mechanism fails the Elimination Filter at every structural scale:
1. **$2$-Adic Scale (`[P1a]`):** Parity-vector bijectivity collapses all modular-curve monodromy distributions across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`0` diffs).
2. **Prime-Affine Scale (`[P1b]`):** Explicit scaling isomorphism $\psi_d(x) = dx \bmod p$ collapses `3x+1 == 3x-1 == 3x+5` for all $p \nmid 30$ (`10/10` primes, `0` diffs).
3. **High-Altitude Bulk Scale (`[P2]`):** All six `3x+d` maps share identical $\mathrm{Geom}(1/2)$ Channel A laws and identical $\alpha_3$-Sturmian Channel B laws (`max |t| = 2.14` across `30` comparisons, `0` forbidden factors in `768,000` steps).
4. **Real Primitive Cycle Atlas (`[P3]`):** Across all `413` primitive cycles, `8` strictly cyclic-invariant (`0 / 6,017` shift errors), arrangement-sensitive (`8/8` positive controls) modular-curve observables yield **`0 / 176` Bonferroni hits** and **`max |Z| <= 1.13`** in pooled `3x±d ALL StratB`.
