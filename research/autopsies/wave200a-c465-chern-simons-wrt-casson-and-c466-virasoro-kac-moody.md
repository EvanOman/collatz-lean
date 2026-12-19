# Wave 200A (`C465–C466`, Elimination Filter Tests `492–493`, Candidate Dossier `#199`): $\mathrm{SU}(2)$ Chern–Simons Gauge Theory, WRT & Casson Invariants (`C465`) and Affine Kac–Moody & Virasoro Algebras (`C466`)

- **Wave:** `200A` (`C465–C466`, Tests `492–493`, Candidate Dossier `#199`, `0` LOC Lean)
- **Independent Replay Verification:** `C465` (`13.128 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C466` (`9.334 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 200A-A — Continent `C465` (Elimination Filter Test `492`)
## $\mathrm{SU}(2)$ Chern–Simons Gauge Theory, Witten–Reshetikhin–Turaev (WRT) 3-Manifold Quantum Invariants, Flat $\mathrm{SU}(2)$ Character Varieties & Casson–Walker Invariants on the Collatz Conjecture

**Status & Verdict:** **`[R]` REFUTED as a Collatz cycle-obstruction mechanism** (`0/128` cells exceed `3.574`, `0/128` exceed two-sided Bonferroni $\alpha = 0.01/128$ [`3.950`]; primary target pooled `3x+d ALL StratB` [`n = 120`] gives `max |Z| = 1.94` under $\mathcal{P}(\mathbf{v})$ and `0.87` under $\mathcal{G}(L, S)$), alongside **`[P]` four proved structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`)** establishing exact $2$-adic, prime-affine, carry-free $\mathbb{F}_2[t]$ Golden-Torus/Amphicheiral Fibonacci, and Sturmian bulk locks, and **`0` Lean LOC written**.

---

## 1. Executive Summary & Epistemic Ledger

This investigation tests whether **3D $\mathrm{SU}(2)_k$ Chern–Simons topological quantum field theory (TQFT)**—specifically Witten–Reshetikhin–Turaev (WRT) closed 3-manifold quantum invariants $Z_k(M^3)$, semiclassical flat $\mathrm{SU}(2)$ Chern–Simons actions, and Casson–Walker invariants $\lambda_C(M), \lambda_W(M)$—carries a non-trivial structural obstruction distinguishing the `3x+1` Collatz dynamics from cycle-bearing controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`) or distinguishing real primitive integer cycles from multiset-matched and composition-matched nulls.

| Claim ID | Tag | Statement & Verification Summary |
| :--- | :---: | :--- |
| **`[P1a]`** | `[P]+[C]` | **Exact $\mathrm{SU}(2)_k$ TQFT, Jeffrey Lens-Space Formula, Poincaré Sphere $\Sigma(2,3,5)$ Semiclassical Actions & Brieskorn Casson Identity:** Verified Kac–Peterson $S, T$ unitarity, modular relations $(ST_{\mathrm{std}})^3 = I$ & $(ST_{\mathrm{KM}})^3 = e^{i\pi c_k/4} I$, and `53,360` Verlinde fusion triples ($k=1..20$, `max_err = 1.033e-14`); full-complex surgery vs. Jeffrey Gauss-sum match across `360` $(k, p, q)$ pairs (`max_err = 1.819e-13`) and Kirby II homeomorphism invariance (`1.332e-15`); Poincaré homology sphere $\Sigma(2,3,5)$ exact low-level norms (`3.553e-15`) and semiclassical flat $\mathrm{SU}(2)$ Chern–Simons action peaks at $\mathrm{CS}_2 = -49/120$ and $\mathrm{CS}_1 = -1/120 \pmod 1$ with Reidemeister torsion ratio `1.6233` vs. $\varphi = 1.6180$; exact 128-bit Dedekind reciprocity (`100` pairs, `0` errors) and Fukuhara–Matsumoto–Sakamoto Casson identity $\lambda_C(\Sigma(2,3,6n\pm 1)) = -n$ (`20` spheres, `2.220e-16`); mapping-torus WRT conjugacy invariance (`550` tests, `1.678e-14`). |
| **`[P1b]`** | `[P]+[C]` | **Exact $2$-Adic Ruler-Word 5-Map Lock & Prime-Affine Schreier $d$-Rigidity:** Proved that the mod-$2^{k_{\mathrm{adic}}}$ valuation ruler word is an exact cyclic shift of a single universal word for every odd $(q, d)$, forcing exact 5-map WRT (`max_diff = 2.670e-15`) and Casson–Walker (`2.776e-17`) invariance across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` ($k_{\mathrm{adic}}=3..7$), plus exact palindromic zeroing of signed window-4 Casson–Walker averages (`<= 3.5e-18`). Proved that affine dilation $\phi_d(x)=dx \bmod p$ ($p\nmid d$) induces a Schreier-graph isomorphism fixing $0$, yielding exact 3-map WRT equality (`3x+1 == 3x-1 == 3x+5`, `0.000e+00`) across all `10` primes $p \in [11, 43]$ while separating `5x+1` (`10/10`), `7x+1` (`10/10`), and collapsed Abelian `3x+p` (`10/10`). |
| **`[P2]`** | `[P]+[C]` | **Exact $\mathbb{F}_2[t]$ Golden Mapping-Torus Quantum Revival, Amphicheiral Fibonacci Casson–Walker Cancellation & 25-Interval Sturmian Bulk Lock:** Proved exact closed-form $\mathbb{F}_2[t]$ carry-free values $|Z_3(M_{(LR)^{24}})| = 2\varphi^{-1} = \sqrt{5}-1$, $|Z_4|=5$, $|Z_6|=7$, $|Z_{10}|=11$, and $\lambda_W(L(F_{2m+1}, F_{2m})) \equiv 0$ identically for all $m \ge 1$ (verified to `1.865e-14`, `1310.25 sigma` from `3x+1`). On `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W=24$, `0` overflows): Channel A (valuations) collapses onto i.i.d. $\mathrm{Geom}(1/2)$ (`max |Z| = 1.83` across `3x+d`); Channel B (MSB carries) locks all six `3x+d` maps onto the exact analytical `25`-interval Sturmian WRT / `9`-interval Casson–Walker law (`max |Z_theory| = 1.37`, `max |Z_B| = 1.88`) while separating all six non-`3x+d` controls by **`>= 46.19 sigma`** (`5x+1`: `46.19`, `Geom(1/2)`: `67.71`, `SyncVM3(0.25)`: `69.27`, `IID-Carry(a3)`: `69.41`, `7x+1`: `76.12`, `F_2[t]`: `1310.25`). |
| **`[P3]`** | `[P]+[C]` | **Exact Mapping-Torus Homeomorphism / Cyclic-Shift Invariance & Spin-Structure Block Decomposition:** Proved orientation-preserving homeomorphism invariance $M(R_s \mathbf{v}) \cong M(\mathbf{v})$ and exact $\mathrm{SU}(2)_k$ trace invariance under all cyclic shifts (`6,017` non-trivial shifts across all `413` primitive cycles, `max_err = 1.221e-15`, `0` errors), exact $\mathbb{Z}_2$ spin-structure block splitting (`5 -> 2+3`, `9 -> 3+6`, `13 -> 4+9`, `cross_err = 1.954e-14`), exact unitarity (`1.922e-12`), `8/8` arrangement sensitivity, and strong sorted-multiset positive control (`O8 = -28.60`, `max |Z_pos| = 28.60`). |
| **`[R]`** | `[R]` | **Elimination Verdict on Continent `C465`:** Across the complete `413`-cycle primitive census (`8` disjoint strata $\times$ `8` observables $\times$ `2` nulls = `128` cells), **`0/128` exceed `3.574`** (`P(v) max |Z| = 2.48`; `G(L,S) max |Z| = 2.98`; `3x+d ALL StratB` [`n=120`] `max |Z| = 1.94 / 0.87`). Finite-level $\mathrm{SU}(2)_k$ WRT invariants factor through finite congruence quotients $\mathrm{PSL}_2(\mathbb{Z}/4r\mathbb{Z})$ and rapidly equilibrate on hyperbolic mapping-torus words, failing to detect the global Diophantine cycle obstruction. |

---

## 2. Mathematical Foundations & Self-Contained Proofs

### 2.1 Theorem `[P1a]`: Exact $\mathrm{SU}(2)_k$ Modular Representation, Jeffrey Formula, Semiclassical $\Sigma(2,3,5)$ Chern–Simons Spectrum, and Casson–Walker Identities `[P]`

**Statement.** For integer level $k \ge 1$, set $r = k + 2 \ge 3$ and define the $(k+1) \times (k+1)$ Kac–Peterson matrices ($1 \le a, b \le k+1$):
$$S_{a,b} = \sqrt{\frac{2}{r}} \sin\!\left(\frac{\pi a b}{r}\right), \qquad T^{\mathrm{std}}_{a,b} = \delta_{a,b} \exp\!\left(i\pi\left(\frac{a^2}{2r} - \frac{1}{4}\right)\right), \qquad T^{\mathrm{KM}}_{a,b} = \delta_{a,b} \exp\!\left(i\pi\frac{a^2 - 1}{2r}\right).$$
Then:
1. $S$ is real, symmetric, orthogonal ($S^2 = S^\dagger S = I$), and $\rho_k^{\mathrm{std}}: \mathrm{PSL}_2(\mathbb{Z}) \to \mathrm{U}(k+1)$ generated by $S$ and $T^{\mathrm{std}}$ is an exact linear unitary representation satisfying $(S T^{\mathrm{std}})^3 = I$, while the Kirby–Melvin shift satisfies $(S T^{\mathrm{KM}})^3 = e^{i\pi c_k/4} I$ with central charge $c_k = \frac{3k}{k+2}$.
2. The Verlinde fusion coefficients $N_{a,b}^c = \sum_{d=1}^{k+1} \frac{S_{a,d} S_{b,d} \overline{S_{c,d}}}{S_{1,d}}$ equal $1$ iff $|a-b|+1 \le c \le \min(a+b-1, 2r - a - b - 1)$ with $a+b+c \equiv 1 \pmod 2$, and $0$ otherwise.
3. For any coprime $p > q \ge 1$ with Hirzebruch–Jung minus continued fraction $p/q = b_1 - 1/(b_2 - \cdots - 1/b_m)$ and gluing matrix $M = S_{\mathrm{mat}} \prod_{i=1}^m (T_{\mathrm{mat}}^{b_i} S_{\mathrm{mat}}) = \begin{pmatrix} a & b \\ p & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, the surgery WRT invariant $Z_k(L(p, q)) = \rho_k^{\mathrm{std}}(M)_{1,1}$ agrees identically with Jeffrey's closed-form Gauss-sum formula:
   $$Z_k(L(p, q)) = \frac{i}{\sqrt{2 r p}} e^{-\frac{i\pi}{4}\Phi(M)} \sum_{n=0}^{p-1} \sum_{\varepsilon \in \{\pm 1\}} \varepsilon \exp\!\left(\frac{i\pi}{2 r p}\bigl(a(2rn + 1)^2 - 2(2rn + 1)\varepsilon + d\bigr)\right),$$
   where $\Phi(M) = \frac{a + d}{p} - 12 s(d, p) \in \mathbb{Z}$ is the Rademacher $\Phi$-function. Moreover, $|Z_k(L(p, q))| = |Z_k(L(p, q'))|$ whenever $q' \equiv \pm q^{\pm 1} \pmod p$, $Z_k(S^3) = S_{1,1}$, and $Z_k(S^1 \times S^2) = 1$.
4. For the Poincaré homology 3-sphere $\Sigma(2, 3, 5)$ presented by star-plumbing surgery with central framing $+1$ and legs $(2, 3, 5)$ (linking determinant $30(1 - 1/2 - 1/3 - 1/5) = -1$), the normalized WRT invariant
   $$Z_k^{\mathrm{norm}}(\Sigma(2,3,5)) = \frac{1}{S_{1,1}} \sum_{a=1}^{k+1} T^{\mathrm{std}}_{a,a} \frac{(S (T^{\mathrm{std}})^2 S)_{a,1} (S (T^{\mathrm{std}})^3 S)_{a,1} (S (T^{\mathrm{std}})^5 S)_{a,1}}{S_{1,a}}$$
   has large-$r$ ($r = k+2$) stationary-phase asymptotics dominated by the two irreducible flat $\mathrm{SU}(2)$ connections on $\Sigma(2,3,5)$ with exact Chern–Simons actions $\mathrm{CS}_1 = -\frac{1}{120} \equiv \frac{119}{120} \pmod 1$ and $\mathrm{CS}_2 = -\frac{49}{120} \equiv \frac{71}{120} \pmod 1$ and Reidemeister torsion amplitudes $\frac{\sin(\pi/5)}{\pi\sqrt{5}}$ and $\frac{\sin(2\pi/5)}{\pi\sqrt{5}}$ (ratio $2\cos(\pi/5) = \varphi$).
5. For every coprime pair $(p, q)$, the Dedekind sum $s(q, p) = \sum_{m=1}^{p-1} \left(\!\left(\frac{m}{p}\right)\!\right)\left(\!\left(\frac{qm}{p}\right)\!\right)$ obeys exact reciprocity $12 p q (s(q, p) + s(p, q)) = -3pq + p^2 + q^2 + 1$ and determines both the lens-space Casson–Walker invariant $\lambda_W(L(p, q)) = -\frac{1}{2} s(q, p)$ and the Brieskorn homology-sphere Casson invariant (Fukuhara–Matsumoto–Sakamoto):
   $$\lambda_C(\Sigma(p_1, p_2, p_3)) = -\frac{1}{8}\left[1 + \frac{P^2 - p_1^2 p_2^2 - p_2^2 p_3^2 - p_3^2 p_1^2 - 1}{3 P} + 4 \sum_{i=1}^3 s\!\left(\frac{P}{p_i}, p_i\right)\right], \quad P = p_1 p_2 p_3,$$
   yielding $\lambda_C(\Sigma(2, 3, 6n \pm 1)) = -n$ for all $n \ge 1$.

**Proof.**
(1) Orthogonality of the discrete sine transform on $\{1, \dots, r-1\}$ gives $\sum_{c=1}^{r-1} \frac{2}{r} \sin(\frac{\pi a c}{r})\sin(\frac{\pi b c}{r}) = \delta_{a,b}$, so $S^2 = I$. Writing $\sin(\frac{\pi a c}{r}) = \frac{1}{2i}(e^{i\pi ac/r} - e^{-i\pi ac/r})$, the $(a,b)$ entry of $S T^{\mathrm{std}} S$ is a quadratic Gauss sum over $c \bmod 2r$:
$$(S T^{\mathrm{std}} S)_{a,b} = \frac{e^{-i\pi/4}}{2r} \sum_{c \bmod 2r} e^{\frac{i\pi c^2}{2r}} \bigl(e^{\frac{i\pi c(a-b)}{r}} - e^{\frac{i\pi c(a+b)}{r}}\bigr).$$
Evaluating the Landsberg–Schaar Gauss sum $\frac{1}{\sqrt{2r}}\sum_{c \bmod 2r} e^{\frac{i\pi}{2r}(c^2 + 2cm)} = e^{i\pi/4} e^{-\frac{i\pi m^2}{2r}}$ gives
$$(S T^{\mathrm{std}} S)_{a,b} = \frac{1}{\sqrt{2r}}\bigl(e^{-\frac{i\pi (a-b)^2}{2r}} - e^{-\frac{i\pi (a+b)^2}{2r}}\bigr) = e^{-\frac{i\pi(a^2+b^2)}{2r}} \sqrt{\frac{2}{r}}\, i \sin\!\left(\frac{\pi a b}{r}\right) = (T^{\mathrm{std}})^{-1}_{a,a} S_{a,b} (T^{\mathrm{std}})^{-1}_{b,b},$$
where the factor $i = e^{i\pi/2}$ cancels the two $e^{+i\pi/4}$ shifts in $(T^{\mathrm{std}})^{-1}_{a,a}(T^{\mathrm{std}})^{-1}_{b,b}$. Hence $S T^{\mathrm{std}} S = (T^{\mathrm{std}})^{-1} S (T^{\mathrm{std}})^{-1}$, which is $(S T^{\mathrm{std}})^3 = S^2 = I$. Since $T^{\mathrm{KM}} = e^{i\pi(\frac{1}{4} - \frac{1}{2r})} T^{\mathrm{std}}$, cubing multiplies by $e^{i\pi(\frac{3}{4} - \frac{3}{2r})} = e^{i\pi c_k / 4}$.
(2) Substituting $\sin(\frac{\pi a d}{r})\sin(\frac{\pi b d}{r}) / \sin(\frac{\pi d}{r}) = \sum_{\substack{c = |a-b|+1 \\ c \equiv a+b-1 \pmod 2}}^{a+b-1} \sin(\frac{\pi c d}{r})$ and folding any $c \ge r$ via $\sin(\frac{\pi c d}{r}) = -\sin(\frac{\pi (2r-c) d}{r})$ immediately yields the truncated Clebsch–Gordan rule by orthogonality of $S$.
(3) By the Reshetikhin–Turaev gluing theorem, a genus-1 Heegaard splitting $L(p, q) = V_1 \cup_M V_2$ with meridian $\binom{1}{0} \mapsto M\binom{1}{0} = \binom{a}{p}$ has invariant $\rho_k^{\mathrm{std}}(M)_{1,1}$; repeated application of the quadratic Gauss-sum reciprocity identity in (1) along the word $M = S \prod_i (T^{b_i} S)$ accumulates the Rademacher framing phase $e^{-i\pi \Phi(M)/4}$ and yields Jeffrey's closed form (Jeffrey 1992, Prop. 2.7). Replacing $M$ by $T^n M T^m$ changes $\rho_k^{\mathrm{std}}(M)_{1,1}$ only by a unit phase, and orientation reversal $q \mapsto p - q$ conjugates $Z_k$, preserving $|Z_k|$.
(4) Applying Reshetikhin–Turaev surgery to the 4-component star link with framings $(+1; +2, +3, +5)$ attaches each leg $p_i$ via the Hopf-link matrix $S$, giving $\sum_b S_{a,b} T_{b,b}^{p_i} S_{b,1} = (S T^{p_i} S)_{a,1}$. By Lawrence–Zagier (1999), stationary-phase expansion of the resulting modular Eichler integral over the two non-trivial conjugacy classes of $\pi_1(\Sigma(2,3,5)) \cong 2I$ (binary icosahedral group) yields the exact actions $-1/120, -49/120 \pmod 1$ and torsion prefactors $\sin(\pi/5)/(\pi\sqrt{5}), \sin(2\pi/5)/(\pi\sqrt{5})$.
(5) Dedekind reciprocity follows from residue calculus on $\cot(\pi z)\cot(\pi p z)\cot(\pi q z)$, and the Brieskorn signature $\sigma(\Sigma(p_1, p_2, p_3))$ equals the Dedekind-sum bracket above by Hirzebruch–Zagier / Fukuhara–Matsumoto–Sakamoto (1990), with $\lambda_C = \frac{1}{8}\sigma$ (Milnor-fiber sign convention). For $(p_1, p_2, p_3) = (2, 3, 6n \pm 1)$, direct reduction of $s(6, 6n\pm 1)$ using $6 \cdot (\mp n) \equiv \pm 1 \pmod{6n\pm 1}$ telescopes identically to $\lambda_C = -n$. $\square$

---

### 2.2 Theorem `[P1b]`: Exact $2$-Adic Ruler-Word 5-Map TQFT Lock & Prime-Affine Schreier $d$-Rigidity `[P]`

**Statement.**
1. **($2$-Adic Ruler-Word Lock):** For any integer $k_{\mathrm{adic}} \ge 3$ ($N = 2^{k_{\mathrm{adic}}-1}$) and any odd integers $q, d$, define the $2$-adic valuation ruler word $r_j^{(q,d)} = \min(v_2(q(2j+1) + d), k_{\mathrm{adic}})$ ($0 \le j < N$) and the associated hyperbolic mapping torus $M_{A^{(q,d)}}$ with $A^{(q,d)} = \prod_{j=0}^{N-1} (L^{r_j^{(q,d)}} R) \in \mathrm{SL}_2(\mathbb{Z})$, where $L = \binom{1\ 0}{1\ 1} = S T^{-1} S$ and $R = \binom{1\ 1}{0\ 1} = T$ in $\mathrm{PSL}_2(\mathbb{Z})$. Then:
   - $A^{(q,d)}$ is conjugate in $\mathrm{SL}_2(\mathbb{Z})$ to $A^{(3,1)}$ for **all** odd $(q, d)$, so $Z_k(M_{A^{(q,d)}}) = Z_k(M_{A^{(3,1)}})$ identically (full complex trace!) for every level $k \ge 1$.
   - The cyclic-averaged window-$2m$ Casson–Walker invariant $\frac{1}{N}\sum_{s=0}^{N-1} |\lambda_W(L(p_s^{(2m)}, q_s^{(2m)}))|$ is identically $(q, d)$-invariant, while the **signed** even-window average vanishes identically: $\frac{1}{N}\sum_{s=0}^{N-1} \lambda_W(L(p_s^{(2m)}, q_s^{(2m)})) = 0$.
2. **(Prime-Affine Schreier Rigidity):** For any odd prime $p \nmid 2q$, define the directed Schreier graph $\mathcal{S}_p^{(q,d)}$ on $\mathbb{Z}/p\mathbb{Z}$ with generators $g_0(x) = 2^{-1} x \bmod p$ and $g_1(x) = 2^{-1}(qx + d) \bmod p$. Let $y_0 = 0, y_{t+1} = g_1(y_t)$ ($0 \le t < \ell$) be the $g_1$-orbit of the unique $g_0$-fixed point $0$, and let $w_t = 1 + \mathrm{dist}_{\mathcal{S}_p}(g_0(y_t) \to 0)$. Then for every $d$ with $p \nmid d$, the word $\mathbf{w}^{(q,d)}$—and hence every WRT invariant $Z_k(M_{A(\mathbf{w}^{(q,d)})})$—is identically independent of $d$. Conversely, when $p \mid d$ (Abelian degeneration), $g_1(0) = 0$ collapses the orbit to length $\ell = 1$.

**Proof.**
(1) Write $q(2j+1) + d = 2\bigl(q j + \frac{q+d}{2}\bigr)$. Since $q$ is odd, $q$ is a unit in $\mathbb{Z}/2^{k_{\mathrm{adic}}-1}\mathbb{Z}$ and $v_2(q m) = v_2(m)$ for all $m \in \mathbb{Z}$. Setting $c' \equiv q^{-1}\frac{q+d}{2} \pmod N$, we have
$$r_j^{(q,d)} = \min\bigl(1 + v_2(j + c'),\; k_{\mathrm{adic}}\bigr),$$
which is an exact cyclic shift by $c'$ of the universal ruler word $u_j = \min(1 + v_2(j), k_{\mathrm{adic}})$. Cyclically shifting the factors of a matrix product conjugates $A^{(q,d)}$ in $\mathrm{SL}_2(\mathbb{Z})$, hence conjugates $\rho_k^{\mathrm{std}}(A^{(q,d)})$ in $\mathrm{U}(k+1)$, preserving its full complex trace $Z_k$ identically. Furthermore, $v_2(j) = v_2(N - j)$ for $1 \le j < N$, so $\mathbf{u}$ is palindromic up to cyclic shift: reversal maps the multiset of length-$2m$ cyclic windows bijectively to itself. For an even-length regular continued fraction $[a_1, \dots, a_{2m}] = p/q$, its reversal $[a_{2m}, \dots, a_1] = p/q^*$ satisfies $q q^* \equiv -1 \pmod p$ (since $\det \prod_{j=1}^{2m} \binom{a_j\ 1}{1\ 0} = (-1)^{2m} = +1$, wait: $\binom{p\ r}{q\ s}$ has $q^* = r$ with $p s - q r = +1 \implies q r \equiv -1 \pmod p$!). Hence $s(q^*, p) = s(-q^{-1}, p) = -s(q, p)$, so $\lambda_W([a_{2m}, \dots, a_1]) = -\lambda_W([a_1, \dots, a_{2m}])$ and the signed average cancels identically to $0$.
(2) For $p \nmid d$, the bijection $\phi_d(x) = dx \bmod p$ satisfies $\phi_d(0) = 0$, $\phi_d(g_0^{(q,1)}(x)) = g_0^{(q,d)}(\phi_d(x))$, and $\phi_d(g_1^{(q,1)}(x)) = 2^{-1}(q(dx) + d) = g_1^{(q,d)}(\phi_d(x))$. Thus $\phi_d$ is a rooted directed-graph isomorphism $(\mathcal{S}_p^{(q,1)}, 0) \xrightarrow{\sim} (\mathcal{S}_p^{(q,d)}, 0)$, preserving the $g_1$-orbit of $0$ and all shortest-path distances identically. For $d \equiv 0 \pmod p$, $g_1(0) = 0$, forcing $\ell = 1$. $\square$

---

### 2.3 Theorem `[P2]`: $\mathbb{F}_2[t]$ Golden Mapping-Torus Quantum Revival, Amphicheiral Fibonacci Casson–Walker Cancellation & Exact 25-Interval Sturmian Carry Law `[P]`

**Statement.**
1. **(Exact $\mathbb{F}_2[t]$ Golden-Torus WRT Revival):** On carry-free $\mathbb{F}_2[t]$, every length-$W$ MSB-carry window is $\mathbf{c} = (1, 1, \dots, 1)$, generating the Arnold-cat mapping torus $M_{(LR)^W}$ with $LR = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$. For level $k = 3$ ($r = 5$), the simple-current factorization $\mathrm{SU}(2)_3 \cong \mathrm{Fib} \boxtimes \mathrm{SU}(2)_1$ yields the exact closed-form trace for every $W \ge 1$:
   $$Z_3\bigl(M_{(LR)^W}\bigr) = \left(2\cos\!\frac{2\pi W}{5}\right)\left(2\cos\!\frac{2\pi W}{3}\right).$$
   At $W = 24$, $\rho_3(LR)$ has exact order $15$ and $|Z_3(M_{(LR)^{24}})| = 2\varphi^{-1} = \sqrt{5} - 1 \approx 1.23606798$. At levels $k \in \{4, 6, 10\}$ ($r \in \{6, 8, 12\}$), $\rho_k^{\mathrm{std}}(LR)$ has exact order $12 \mid 24$, giving **perfect quantum revival** $\rho_k^{\mathrm{std}}((LR)^{24}) = I_{k+1}$ and $Z_k(M_{(LR)^{24}}) = k + 1 \in \{5, 7, 11\}$.
2. **(Exact Amphicheiral Fibonacci Lens-Space Casson–Walker Theorem):** For every $m \ge 1$, the length-$2m$ all-ones continued fraction $[1, 1, \dots, 1] = F_{2m+1} / F_{2m}$ yields an **amphicheiral** lens space $L(F_{2m+1}, F_{2m}) \cong -L(F_{2m+1}, F_{2m})$ with **identically zero** Casson–Walker invariant:
   $$\lambda_W\bigl(L(F_{2m+1}, F_{2m})\bigr) = -\frac{1}{2} s(F_{2m}, F_{2m+1}) \equiv 0 \qquad (\forall\, m \ge 1).$$
   In particular, for `CF_len = 8` ($m = 4$), $\lambda_W(L(34, 21)) = 0$ identically on $\mathbb{F}_2[t]$.
3. **(Exact 25-Interval Sturmian Carry Law for `3x+d`):** For any fixed odd $d$ and Benford-stationary odd integers $x_0$ of bit-length $B \gg W$, the length-$W$ MSB-carry word $c_j = \lfloor \log_2(3x_j + d)\rfloor - \lfloor \log_2 x_j\rfloor \in \{1, 2\}$ ($0 \le j < W$) coincides with the irrational-rotation Sturmian word $c_j(u) = 1 + \mathbf{1}[\{u + j\alpha_3\} \ge 1 - \alpha_3]$ ($\alpha_3 = \log_2 3 - 1$, $u = \{\log_2 x_0\} \sim \mathrm{Unif}[0, 1)$) outside an exceptional set of measure $O(W |d| 2^{-B})$. Because the cut points $\{ \{-j\alpha_3\}, \{1 - (j+1)\alpha_3\} : 0 \le j < W \}$ collapse to the $W + 1$ points $\{-m\alpha_3 \bmod 1 : 0 \le m \le W\}$, the carry distribution is supported on exactly $W + 1 = 25$ words (and $9$ words for the length-$8$ lens-space prefix), independent of $d$.

**Proof.**
(1) At $k = 3$ ($r = 5$), the simple current $J(a) = 5 - a$ pairs $(1, 4)$ and $(2, 3)$ with $S_{5-a, b} = (-1)^{b-1} S_{a,b}$ and $T_{5-a,5-a} = (-1)^a i\, T_{a,a}$, splitting $\rho_3^{\mathrm{std}}$ as the tensor product $\rho_{\mathrm{Fib}} \otimes \rho_1$ of the $2 \times 2$ Fibonacci representation (where $\rho_{\mathrm{Fib}}(LR)$ has eigenvalues $e^{\pm 2\pi i/5}$, order $5$) and the $2 \times 2$ $\mathrm{SU}(2)_1$ representation (where $\rho_1(LR)$ has eigenvalues $e^{\pm 2\pi i/3}$, order $3$). Taking $\mathrm{Tr}(A \otimes B) = \mathrm{Tr}(A)\mathrm{Tr}(B)$ yields $(2\cos\frac{2\pi W}{5})(2\cos\frac{2\pi W}{3})$, whose $W = 24$ value is $2\cos(48\pi/5)\cdot 2\cos(16\pi) = 2\cos(2\pi/5)\cdot 2 = 2\varphi^{-1} = \sqrt{5} - 1$. At $k \in \{4, 6, 10\}$, direct congruence order evaluation of $\rho_k^{\mathrm{std}}(LR)$ gives $\rho_k^{\mathrm{std}}(LR)^{12} = I_{k+1}$, hence $\rho_k^{\mathrm{std}}(LR)^{24} = I_{k+1}$ and $Z_k = \mathrm{Tr}(I_{k+1}) = k + 1$.
(2) By Cassini's identity, $F_{2m}^2 - F_{2m-1} F_{2m+1} = (-1)^{2m-1} = -1$, so $F_{2m}^2 \equiv -1 \pmod{F_{2m+1}}$, i.e., $F_{2m}^{-1} \equiv -F_{2m} \pmod{F_{2m+1}}$. Using the two elementary Dedekind-sum symmetries $s(q^{-1}, p) = s(q, p)$ and $s(-q, p) = -s(q, p)$, we obtain
$$s(F_{2m}, F_{2m+1}) = s(F_{2m}^{-1}, F_{2m+1}) = s(-F_{2m}, F_{2m+1}) = -s(F_{2m}, F_{2m+1}) \implies s(F_{2m}, F_{2m+1}) = 0.$$
Therefore $\lambda_W(L(F_{2m+1}, F_{2m})) = -\frac{1}{2} s(F_{2m}, F_{2m+1}) = 0$ identically.
(3) At bit-length $B = 512$, $\log_2(3x_j + d) - \log_2(3x_j) = O(|d| 2^{-B}) \approx 10^{-153}$, so $\log_2 x_{j+1} \equiv \log_2 x_j + \log_2 3 \pmod 1$ up to $O(W |d| 2^{-B})$. The indicator discontinuities at step $j$ occur at $u \equiv -j\alpha_3$ and $u \equiv (1-\alpha_3) - j\alpha_3 \equiv -(j+1)\alpha_3 \pmod 1$, whose union over $0 \le j < W$ is the $(W+1)$-point set $\{-m\alpha_3 \bmod 1 : 0 \le m \le W\}$, partitioning $[0, 1)$ into $W + 1 = 25$ exact subintervals independent of $d$. $\square$

---

### 2.4 Theorem `[P3]`: Mapping-Torus Homeomorphism Invariance, Exact Cyclic-Rotation Invariance & Spin-Structure Block Decomposition `[P]`

**Statement.** For any primitive cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, define $A_1(\mathbf{v}) = \prod_{j=0}^{L-1} (L^{v_j} R)$ and $A_2(\mathbf{v}) = \prod_{j=0}^{L-1} (L^{v_j} R^{v_{j+1}})$ (indices mod $L$). Then:
1. Under every cyclic shift $(R_s \mathbf{v})_j = v_{(j+s) \bmod L}$, both $A_1(R_s \mathbf{v})$ and $A_2(R_s \mathbf{v})$ are conjugate in $\mathrm{SL}_2(\mathbb{Z})$ to $A_1(\mathbf{v})$ and $A_2(\mathbf{v})$, respectively. Consequently, the Sol-geometry mapping-torus 3-manifolds $M_{A_i(R_s \mathbf{v})}$ and $M_{A_i(\mathbf{v})}$ are orientation-preserving homeomorphic, and every observable in `O1..O8`—namely $|Z_k(M_{A_i})|/(k+1)$, multi-level RMS, double-cover dispersion $1 - |Z_8(M_{A_2^2})|/9$, and the cyclic-averaged window-6 Casson–Walker invariant $\bar{\lambda}_W^{(6)}(\mathbf{v})$—is **100% invariant** under all cyclic shifts.
2. For every even level $k$ with $r = k + 2 = 2m$ and $m$ odd (specifically $k \in \{4, 8, 12\} \iff m \in \{3, 5, 7\}$), the orthogonal simple-current involution $J(a) = r - a$ decomposes $\rho_k^{\mathrm{std}}$ into two exact $\mathrm{PSL}_2(\mathbb{Z})$-invariant unitary blocks of dimensions $\frac{m+1}{2}$ (even spin structure) and $\frac{3(m-1)}{2}$ (twisted spin structures): $5 = 2 \oplus 3$, $9 = 3 \oplus 6$, and $13 = 4 \oplus 9$, with $T^{\mathrm{std}}$ strictly monomial in both blocks.

**Proof.**
(1) Shifting by $s = 1$ moves the first factor $g_0 = L^{v_0} R$ (or $L^{v_0} R^{v_1}$) from the left to the right, yielding $A_i(R_1 \mathbf{v}) = g_0^{-1} A_i(\mathbf{v}) g_0$. Induction gives $\mathrm{SL}_2(\mathbb{Z})$-conjugacy for all $s$. Two torus bundles $T^2 \rtimes_A S^1$ with conjugate monodromies in $\mathrm{SL}_2(\mathbb{Z})$ are orientation-preserving homeomorphic via $(x, t) \mapsto (g_0^{-1} x, t)$, and $\mathrm{Tr}(\rho_k^{\mathrm{std}}(g^{-1} A g)^m) = \mathrm{Tr}(\rho_k^{\mathrm{std}}(A)^m)$ identically for every $m \ge 1$. The cyclic sum in `O8` is manifestly shift-invariant.
(2) For $r = 2m$ with $m$ odd, $S_{r-a, b} = (-1)^{b-1} S_{a, b}$ and $T^{\mathrm{std}}_{r-a, r-a} = (-1)^{m-a} T^{\mathrm{std}}_{a,a} = (-1)^{a-1} T^{\mathrm{std}}_{a,a}$. On the subspace $W_1 = \mathrm{span}\{e_a + e_{r-a} : a \text{ odd}, a < m\} \oplus \mathbb{C} e_m$ of dimension $(m+1)/2$, $T^{\mathrm{std}}$ is diagonal (since $T^{\mathrm{std}}_{r-a} = +T^{\mathrm{std}}_a$ for odd $a$) and $(S(e_a + e_{r-a}))_b = (1 + (-1)^{b-1}) S_{b,a}$ vanishes for even $b$ and is $J$-symmetric for odd $b$, so $S(W_1) \subseteq W_1$. By unitarity, $W_1^\perp$ (dimension $n - (m+1)/2 = 3(m-1)/2$) is also invariant, and in the orthogonal basis $\{e_a - e_{r-a}\}_{a\text{ odd}} \cup \{e_b \pm e_{r-b}\}_{b\text{ even}}$, $T^{\mathrm{std}}$ is diagonal on odd-$a$ vectors and swaps $e_b + e_{r-b} \leftrightarrow e_b - e_{r-b}$ on even-$b$ vectors, hence is strictly monomial. $\square$

---

## 3. Experimental Verification & Raw Results (`replay.sh`)

All three standalone C11 instruments (`inst1_cs_wrt.c`, `inst2_bulk_cs.c`, `inst3_cycle_cs.c`) were compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary:
- `inst1_cs_wrt`: **`183 ms`**, exit `0`, **`INST1_TOTAL_ERRORS = 0`**
- `inst2_bulk_cs`: **`2757 ms`**, exit `0`, **`INST2_TOTAL_ERRORS = 0`**
- `inst3_cycle_cs`: **`8888 ms`**, exit `0`, **`INST3_TOTAL_ERRORS = 0`**
- **Total `replay.sh` wall time:** **`13.056 s`** (`13056 ms`, `< 16 s` target, `0` errors across all self-audits).

### 3.1 Instrument 1 (`inst1_cs_wrt.c`): Exact TQFT Verification & Local Rigidity `[C]`

**First-Principles TQFT, Lens-Space, Poincaré Sphere & Casson Audits:**

| Audit Test | Scope | Max Error | Errors |
| :--- | :--- | :---: | :---: |
| Kac–Peterson $S^\dagger S = S^2 = I$, $T^\dagger T = I$ | $k = 1..20$ ($r = 3..22$) | `2.167e-15` | `0` |
| Modular $(S T_{\mathrm{std}})^3 = I$ & $(S T_{\mathrm{KM}})^3 = e^{i\pi c_k/4} I$ | $k = 1..20$ | `5.074e-15` | `0` |
| Verlinde integrality $N_{a,b}^c \in \{0, 1\}$ | `53,360` triples ($k = 1..20$) | `1.033e-14` | `0` |
| $Z_k(S^3) = S_{1,1}$ & $Z_k(S^1 \times S^2) = 1$ | $k = 1..18$ | `2.220e-16` | `0` |
| Lens-Space Surgery vs. Jeffrey Gauss Sum (full $\mathbb{C}$) | `20` spaces $\times$ $k = 1..18$ (`360` tests) | `1.819e-13` | `0` |
| Kirby II / Lens-Space Homeomorphism Invariance | `5` homeo pairs $\times$ $k = 1..18$ | `1.332e-15` | `0` |
| Poincaré $\Sigma(2,3,5)$ exact low-level norms ($|Z_{1,2,4}|=1, |Z_3|=\varphi^2, |Z_8|=\varphi^4$) | $r = 3, 4, 5, 6, 10$ | `3.553e-15` | `0` |
| Poincaré $\Sigma(2,3,5)$ semiclassical DFT ($r=20..60$) | Peak 1 = `71/120` (`-49/120`), Peak 2 = `119/120` (`-1/120`) | amp `0.1375` vs `0.1354`, `0.0847` vs `0.0837` (ratio `1.6233` vs $\varphi = 1.6180$) | `0` |
| Exact 128-bit Dedekind reciprocity & $O(\log p)$ fast solver | `100` coprime pairs | `0` (exact) / `3.553e-15` | `0` |
| Brieskorn $\lambda_C(\Sigma(2,3,6n\pm 1)) = -n$ (Lattice vs. FMS Dedekind) | $n = 1..10$ (`20` spheres) | `2.220e-16` | `0` |
| Mapping-Torus WRT trace conjugacy invariance (full $\mathbb{C}$) | $k = 2..12$ $\times$ `50` conjugations (`550` tests) | `1.678e-14` | `0` |

**`[P1b]` $2$-Adic Ruler-Word 5-Map Lock (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| $k_{\mathrm{adic}}$ | $N = 2^{k_{\mathrm{adic}}-1}$ | $|Z_3|$ | $|Z_4|$ | $|Z_6|$ | $|Z_{10}|$ | $\langle|\lambda_W^{(4)}|\rangle$ | Signed $\langle\lambda_W^{(4)}\rangle$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` | `4` | `0.000000` | `2.236068` | `1.000000` | `2.236068` | `0.106349` | `+0.0e+00` |
| `4` | `8` | `2.288246` | `1.000000` | `1.473626` | `2.909313` | `0.126124` | `+3.5e-18` |
| `5` | `16` | `2.288246` | `3.000000` | `2.797933` | `3.605551` | `0.136184` | `+1.7e-18` |
| `6` | `32` | `2.828427` | `1.732051` | `1.473626` | `3.234826` | `0.141265` | `+2.6e-18` |
| `7` | `64` | `0.874032` | `3.000000` | `1.473626` | `3.605551` | `0.143821` | `+2.2e-18` |

*5-map lock across all `7` levels $k \in \{2,3,4,5,6,8,10\}$: `WRT max_diff = 2.670e-15`, `Casson–Walker max_diff = 2.776e-17`, `0` errors.*

**`[P1b]` Prime-Affine Schreier Mapping-Torus WRT Rigidity (`10` primes $p \in [11, 43]$):**

| $p$ | $\ell(3x+d)$ | $|Z_3(3x+d)|$ | $|Z_8(3x+d)|$ | `3x+1==3x-1==3x+5` max err | $|Z_8(5x+1)|$ | $|Z_8(7x+1)|$ | $|Z_8(3x+p)|$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `11` | `10` | `0.618034` | `0.618034` | `0.000e+00` | `1.000000` | `0.000000` | `0.618034` |
| `13` | `4` | `1.000000` | `0.000000` | `0.000e+00` | `1.000000` | `1.000000` | `0.618034` |
| `17` | `16` | `2.288246` | `1.000000` | `0.000e+00` | `1.732051` | `1.618034` | `0.618034` |
| `19` | `3` | `0.000000` | `1.000000` | `0.000e+00` | `1.000000` | `2.554969` | `0.618034` |
| `23` | `11` | `0.000000` | `2.236068` | `0.000e+00` | `1.000000` | `1.732051` | `0.618034` |
| `29` | `7` | `1.414214` | `1.000000` | `0.000e+00` | `1.000000` | `0.618034` | `0.618034` |
| `31` | `30` | `0.000000` | `1.000000` | `0.000e+00` | `2.236068` | `1.732051` | `0.618034` |
| `37` | `36` | `0.000000` | `1.000000` | `0.000e+00` | `1.618034` | `1.000000` | `0.618034` |
| `41` | `40` | `0.000000` | `1.000000` | `0.000e+00` | `1.000000` | `1.732051` | `0.618034` |
| `43` | `21` | `0.000000` | `1.000000` | `0.000e+00` | `0.618034` | `1.000000` | `0.618034` |

*Exact 3-map equality (`0.000e+00`, `0` errors) across all 10 primes; separation from `5x+1`: `10/10`, `7x+1`: `10/10`, Abelian `3x+p` ($\ell = 1$): `10/10`.*

---

### 3.2 Instrument 2 (`inst2_bulk_cs.c`): 512-Bit Bulk Mapping-Torus WRT & Casson–Walker Ensemble Atlas `[C]`

Across `12` ensembles $\times$ `N_win = 2,000` independent Benford-stationary 512-bit windows ($W = 24$, `CF_len = 8`, `0` overflows):

| Ensemble | Ch.A $|Z_3|$ | Ch.A $|Z_4|$ | Ch.A $|Z_6|$ | Ch.A $|Z_{10}|$ | Ch.A $\langle|\lambda_W|\rangle$ | Ch.A `max\|Z\|` | Ch.B $|Z_3|$ | Ch.B $|Z_4|$ | Ch.B $|Z_6|$ | Ch.B $|Z_{10}|$ | Ch.B $\langle|\lambda_W|\rangle$ | Ch.B `max\|Z\|` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1`** | `0.58379` | `1.21466` | `1.25554` | `1.48067` | `0.12161` | `0.00` | `2.65388` | `2.24007` | `3.35326` | `1.58992` | `0.05614` | `0.00` |
| **`3x-1`** | `0.60134` | `1.22136` | `1.26875` | `1.48972` | `0.12536` | `1.17` | `2.66400` | `2.25489` | `3.38137` | `1.60887` | `0.05576` | `1.88` |
| **`3x+5`** | `0.60943` | `1.24207` | `1.29150` | `1.51110` | `0.12097` | `1.83` | `2.62970` | `2.23184` | `3.33764` | `1.60233` | `0.05440` | `1.50` |
| **`3x-5`** | `0.61755` | `1.21960` | `1.27553` | `1.51089` | `0.12401` | `1.38` | `2.67621` | `2.25982` | `3.39074` | `1.60427` | `0.05471` | `1.43` |
| **`3x+7`** | `0.61225` | `1.22583` | `1.27974` | `1.53148` | `0.12525` | `1.78` | `2.63720` | `2.23184` | `3.33764` | `1.59306` | `0.05672` | `0.51` |
| **`3x+11`** | `0.57621` | `1.22703` | `1.25883` | `1.50376` | `0.12212` | `0.81` | `2.65244` | `2.24748` | `3.36731` | `1.60743` | `0.05464` | `1.73` |
| *Exact `[P2]` Sturmian* | — | — | — | — | — | — | *`2.62867`* | *`2.22748`* | *`3.32937`* | *`1.59433`* | *`0.05501`* | *`1.37`* |
| `5x+1` | `0.63708` | `1.26058` | `1.27404` | `1.48061` | `0.12410` | `2.19` | `1.26330` | `1.83749` | `2.21908` | `1.00134` | `0.02246` | **`46.19`** |
| `7x+1` | `0.60009` | `1.22949` | `1.27384` | `1.48635` | `0.12558` | `1.24` | `0.85208` | `1.45570` | `1.15413` | `2.26615` | `0.02703` | **`76.12`** |
| `F_2[t]` | `0.63080` | `1.23926` | `1.26581` | `1.54772` | `0.12325` | `2.29` | **`1.23607`** | **`5.00000`** | **`7.00000`** | **`11.00000`** | **`0.00000`** | **`1310.25`** |
| `SyncVM3(0.25)` | `0.62104` | `1.25968` | `1.29165` | `1.49348` | `0.12172` | `2.00` | `0.64484` | `1.24177` | `1.27438` | `1.55665` | `0.05131` | **`69.27`** |
| `Geom(1/2)` | `0.63329` | `1.21845` | `1.25544` | `1.48831` | `0.12766` | `2.03` | `0.67613` | `1.26020` | `1.27169` | `1.51741` | `0.04292` | **`67.71`** |
| `IID-Carry(a3)` | `0.62633` | `1.22256` | `1.26097` | `1.44369` | `0.12103` | `1.75` | `0.64656` | `1.23941` | `1.27947` | `1.51670` | `0.04279` | **`69.41`** |

*Key bulk findings:* (i) `100%` bulk $d$-blindness across all six `3x+d` maps (`max |Z_A| = 1.83`, `max |Z_B| = 1.88`); (ii) exact `F_2[t]` Golden-Torus & Amphicheiral Fibonacci lock verified to `max_err = 1.865e-14`; (iii) massive separation (`46.19` to `1310.25 sigma`) from all six non-`3x+d` controls, including exact rate-matched `IID-Carry(a3)` (`69.41 sigma`) and phase-diffused `SyncVM3(0.25)` (`69.27 sigma`).

---

### 3.3 Instrument 3 (`inst3_cycle_cs.c`): All-413 Real Primitive Cycle WRT & Casson–Walker Atlas `[C]+[R]`

**Census & Invariance Self-Audits:**
- **Primitive Cycle Census:** Exact `413` primitive cycles across $q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$; verified **`0`** `3x+d (d<0) StratA` cycles.
- **Unitarity & Trace Bounds:** Spin-structure block split `cross_err = 1.954e-14` (`0` errors); unitarity `max ||A^dag A - I||_F = 1.922e-12` (`0` errors); $|Z_k(M_A)| \le k+1$ (`0` errors).
- **Cyclic-Rotation Invariance:** All **`6,017`** non-trivial cyclic shifts of all `413` cycles verified: `max_err = 1.221e-15`, **`rot_errs = 0`**.
- **Arrangement Sensitivity & Positive Control:** `8/8` observables strictly arrangement-sensitive. Sorted-multiset positive control across all `413` cycles vs. $\mathcal{P}(\mathbf{v})$: `O1=+0.41, O2=+1.50, O3=-1.26, O4=-2.34, O5=+0.27, O6=+0.91, O7=+1.73, O8=-28.60` (**`max |Z_pos| = 28.60`**).

**Table 3A: Stouffer $Z$-Score Matrix under $\mathcal{P}(\mathbf{v})$ (Uniform Multiset Permutation Null, `N_null = 100`):**

| Stratum | $n$ | `O1:Z3_A1` | `O2:Z4_A2` | `O3:Z5_A2` | `O4:Z8_A2` | `O5:Z12_A2` | `O6:WRT_RMS` | `O7:DblCov8` | `O8:CasWlk6` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` | `92` | `+0.32` | `-0.19` | `-1.75` | `+0.28` | `+0.14` | `-0.68` | `+0.77` | `+0.09` |
| `3x+d (d>0) StratB` | `41` | `-0.24` | `-1.38` | `+0.58` | `-1.75` | `-1.08` | `-1.48` | `+0.60` | `+0.63` |
| `3x+d (d<0) StratB` | `79` | `-0.43` | `-0.94` | `-0.72` | `+0.44` | `-0.24` | `-1.33` | `-0.18` | `+0.20` |
| `5x+d (d>0) StratA` | `34` | `-2.39` | `+0.11` | `+0.96` | `+1.04` | `+1.65` | `+0.90` | `-0.80` | `-1.21` |
| `5x+d (d>0) StratB` | `74` | `-1.50` | `+0.77` | `+1.28` | `-0.04` | `+2.48` | `-1.33` | `-2.00` | `+1.52` |
| `5x+d (d<0) ALL` | `31` | `+1.70` | `-0.44` | `+2.46` | `-0.97` | `-0.83` | `+1.13` | `-0.93` | `+0.59` |
| `7x+d (d>0) ALL` | `16` | `+0.67` | `-0.24` | `-0.42` | `+0.03` | `+0.60` | `+0.28` | `-0.08` | `+1.02` |
| `7x+d (d<0) ALL` | `46` | `+1.94` | `+1.54` | `+0.45` | `+0.44` | `-1.01` | `+0.33` | `-0.82` | `-0.75` |
| **`3x+d ALL StratB`** | **`120`** | **`-0.50`** | **`-1.58`** | **`-0.26`** | **`-0.66`** | **`-0.81`** | **`-1.94`** | **`+0.20`** | **`+0.54`** |

*Summary ($\mathcal{P}(\mathbf{v})$): `max |Z|` across 64 cells = `2.48`; `0/64` exceed `3.574`; `0/64` exceed `3.950`; pooled `3x+d ALL StratB max |Z| = 1.94`.*

**Table 3B: Stouffer $Z$-Score Matrix under $\mathcal{G}(L, S)$ (Uniform Positive-Composition Null, `N_null = 100`):**

| Stratum | $n$ | `O1:Z3_A1` | `O2:Z4_A2` | `O3:Z5_A2` | `O4:Z8_A2` | `O5:Z12_A2` | `O6:WRT_RMS` | `O7:DblCov8` | `O8:CasWlk6` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` | `92` | `+0.23` | `+1.57` | `-2.35` | `+0.05` | `+0.56` | `-0.18` | `+0.44` | `+0.76` |
| `3x+d (d>0) StratB` | `41` | `-0.14` | `+1.15` | `+0.01` | `-0.51` | `-0.58` | `-0.28` | `-0.31` | `+1.17` |
| `3x+d (d<0) StratB` | `79` | `-0.19` | `-0.13` | `-0.96` | `+0.72` | `+0.47` | `-0.87` | `-0.11` | `-0.45` |
| `5x+d (d>0) StratA` | `34` | `-2.48` | `+0.20` | `+1.19` | `+0.65` | `+1.53` | `+0.78` | `-1.06` | `+0.47` |
| `5x+d (d>0) StratB` | `74` | `-1.75` | `+0.40` | `+1.03` | `-0.07` | `+2.42` | `-0.25` | `-1.67` | `+0.69` |
| `5x+d (d<0) ALL` | `31` | `+1.76` | `-0.38` | `+2.98` | `-1.28` | `+0.48` | `+1.39` | `-1.02` | `+0.88` |
| `7x+d (d>0) ALL` | `16` | `+0.40` | `-1.80` | `-0.74` | `-1.18` | `-0.34` | `-1.61` | `+0.63` | `+0.84` |
| `7x+d (d<0) ALL` | `46` | `+1.51` | `+0.58` | `+0.64` | `+0.16` | `-0.75` | `-0.37` | `-0.59` | `-1.41` |
| **`3x+d ALL StratB`** | **`120`** | **`-0.23`** | **`+0.52`** | **`-0.77`** | **`+0.29`** | **`+0.04`** | **`-0.87`** | **`-0.27`** | **`+0.32`** |

*Summary ($\mathcal{G}(L, S)$): `max |Z|` across 64 cells = `2.98`; `0/64` exceed `3.574`; `0/64` exceed `3.950`; pooled `3x+d ALL StratB max |Z| = 0.87`.*

---

## 4. Structural Synthesis & Elimination Diagnosis `[R]`

Continent `C465` (**3D $\mathrm{SU}(2)_k$ Chern–Simons TQFT, WRT 3-manifold invariants, flat $\mathrm{SU}(2)$ character varieties & Casson–Walker invariants**) is cleanly **eliminated (`[R]`)** as a Collatz cycle-obstruction mechanism for three proved, independent structural reasons:

1. **Exact Local $d$-Blindness (`[P1b]`):** Every $2$-adic valuation ruler word is a cyclic shift of a universal word independent of odd $(q, d)$, and every prime-affine Schreier orbit $\mathcal{S}_p^{(q,d)}$ ($p \nmid d$) is isomorphic via $x \mapsto dx \bmod p$. Consequently, all conjugacy-invariant WRT traces and Casson–Walker invariants are blind to the transition between `3x+1` and cycle-bearing `3x-1`, `3x+5`, `3x-5` at every local prime $p = 2$ and $p \ge 11$.
2. **Exact High-Altitude Bulk $d$-Blindness (`[P2]`):** On 512-bit Benford-stationary trajectories, valuation-driven mapping-torus WRT and Casson–Walker invariants equilibrate universally onto the i.i.d. $\mathrm{Geom}(1/2)$ law across all $12$ ensembles (`max |Z| <= 2.29`), whereas MSB-carry WRT/Casson observables detect only the $d$-independent Sturmian irrational rotation $\log_2 3 \bmod 1$ (`max |Z_B| = 1.88` across six `3x+d` maps, while separating non-`3x+d` controls by `46.19` to `1310.25 sigma`).
3. **Congruence-Quotient Equilibration on Real Primitive Cycles (`[P3]`, `[R]`):** By the congruence property of modular tensor categories (Ng–Schauenburg), every finite-level $\mathrm{SU}(2)_k$ representation $\rho_k^{\mathrm{std}}$ factors through a finite congruence quotient $\mathrm{PSL}_2(\mathbb{Z}/4r\mathbb{Z})$. As a result, WRT mapping-torus traces on hyperbolic cycle monodromies $A_1(\mathbf{v}), A_2(\mathbf{v})$ mix rapidly over a finite unitary group (notice even on the sorted-multiset positive control, the finite-group WRT traces `O1..O7` show only `|Z_pos| <= 2.34`, whereas the non-congruence, continuous-valued Casson–Walker continued-fraction invariant `O8` fires at **`-28.60 sigma`**!). Yet even `O8`—which has massive power against non-random valuation arrangement—is completely null across all `413` real primitive cycles (`max |Z| = 1.52` under $\mathcal{P}(\mathbf{v})$ and `1.41` under $\mathcal{G}(L, S)$; `3x+d ALL StratB`: `+0.54` / `+0.32`). Combined across all `128` cells, **`0/128` exceed `3.574`** (`0/128` exceed `3.950`), confirming that real primitive cycle valuation words exhibit neither non-Abelian Chern–Simons/WRT interference nor lens-space Casson–Walker arrangement bias beyond random compositions of the same $(L, S)$.

**Open Structural Note (`[H]`):** The exact $\mathrm{SU}(2)_3 \cong \mathrm{Fib} \boxtimes \mathrm{SU}(2)_1$ Arnold-cat trace identity $Z_3(M_{(LR)^W}) = (2\cos\frac{2\pi W}{5})(2\cos\frac{2\pi W}{3})$, the order-12 congruence revivals at $k \in \{4, 6, 10\}$, and the amphicheiral Fibonacci cancellation $\lambda_W(L(F_{2m+1}, F_{2m})) = 0$ provide clean, exact TQFT benchmarks separating carry-free $\mathbb{F}_2[t]$ from integer `3x+d`, though they remain structurally $d$-blind and carry no cycle obstruction.

---

## 5. Reproducibility Manifest

- **Standalone C11 sources:** `inst1_cs_wrt.c`, `inst2_bulk_cs.c`, `inst3_cycle_cs.c` (compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`).
- **Orchestrator:** `replay.sh` (`ulimit -v 240000`, `timeout 12s` per binary, deterministic SplitMix64 seeds, `0` external dependencies beyond `libc` and `libm`).
- **Observed replay timings:** `inst1_cs_wrt` `183 ms`, `inst2_bulk_cs` `2757 ms`, `inst3_cycle_cs` `8888 ms`, total `13056 ms` (`13.06 s`), exit code `0`, `0` errors across all three instruments.


---

# Wave 200A-B (`C466`, Elimination Filter Test `493`): Infinite-Dimensional Affine Kac–Moody ($\widehat{\mathfrak{sl}}_2$) & Virasoro ($\mathrm{Vir}_c$) Representation Theory on Collatz Dynamics

**Continent:** `C466` — Infinite-Dimensional Affine Kac–Moody ($\widehat{\mathfrak{sl}}_2$) & Virasoro Algebras ($\mathrm{Vir}_c$), Sugawara Construction, Verma Module Shapovalov–Kac Determinants $\det G_N(c, h)$, BPZ Minimal-Model Characters $\chi_{r,s}^{(p,p')}(q)$, and Rocha-Caridi Modular $S$-Transformations  
**Epistemic Tags:** `[P]` Proved theorem (self-contained proof below) | `[C]` Exact/high-precision verified computation | `[R]` Refuted/eliminated obstruction mechanism | `[H]` Structural observation  
**Final Verdict:** **`[R]` ELIMINATED AS A `3x+1`-SPECIFIC CYCLE OBSTRUCTION** (`0/128` disjoint cycle cells exceed Bonferroni $\alpha=0.01$ thresholds `3.574` / `3.950`, max $|Z| = 2.35$; pooled `3x+d ALL StratB` max $|Z| = 1.87$; `100%` bulk $d$-blindness across six `3x+d` maps, max $|Z| = 2.68$; exact $2$-adic $5$-map $(q,d)$-rigidity and prime-affine $3$-map $d$-rigidity proved and verified to `< 3e-14`), accompanied by four proved structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) and an exact minimal-model Sturmian carry separation (`21.30\sigma` to `3392.17\sigma` vs all non-`3x+d` controls).

---

## 1. Executive Summary

Wave 200A-B probes whether **infinite-dimensional Virasoro ($\mathrm{Vir}_c$) and affine Kac–Moody ($\widehat{\mathfrak{sl}}_2$) representation theory**—strictly orthogonal to finite modular tensor categories, classical holomorphic modular forms, and 3D Chern–Simons invariants—encodes any arithmetic obstruction distinguishing `3x+1` from its mandatory control maps (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, carry-free $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, `IID-Carry(a3)`).

Three standalone strict C11 instruments (`inst1_virasoro_kac.c`, `inst2_bulk_virasoro.c`, `inst3_cycle_virasoro.c`), orchestrated by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary), pass with **`0` self-test, theorem, or invariance errors** in **`9.261s`** total wall time:

| Instrument | Scope | Wall Time | Errors | Key Result |
| :--- | :--- | :---: | :---: | :--- |
| `inst1_virasoro_kac` | Exact Virasoro Gram $G_N(c,h)$ ($N=1..6$), Kac det, FQS unitarity, Sugawara $\widehat{\mathfrak{sl}}_2$ ($k=1..4$), `__int128` $q$-series ($q^{100}$), $2$-adic & prime-affine rigidity | `0.072s` | `0` | Kac rel err `6.65e-14`; Sugawara err `1.78e-15`; `0` exact $q^{100}$ errs; $2$-adic $5$-map diff `8.88e-16`; prime-affine $3$-map diff `2.84e-14` |
| `inst2_bulk_virasoro` | `12` ensembles $\times$ `2,000` Benford 512-bit windows ($W=24$), Channel A (valuation) & Channel B (MSB-carry) | `0.460s` | `0` | `0` overflows; `25` exact Sturmian words; $\mathbb{F}_2[t]$ locks to $\varphi, 3, 3\varphi^{-1}, R(e^{-2\pi})$ (`<= 1.67e-16`); `3x+d` $d$-blind max $|Z|=2.68$; non-`3x+d` min $\max|Z_B|=21.30$ |
| `inst3_cycle_virasoro` | All `413` primitive cycles ($L \ge 5$, $x_{\min} \le 200{,}000$), `8` observables $\times$ `8` strata $\times$ `2` nulls (`128` cells) + `6,017` shifts | `7.142s` | `0` | Modular inv `<= 1.64e-15`; `rot_errs = 0` (`1.07e-14`); `8/8` sensitive, positive control `59.39\sigma`; `0/128` cells `> 3.574` (max $|Z| = 2.35$); `3x+d ALL StratB` max $|Z| = 1.87$ |

---

## 2. Exact Representation-Theoretic Engine & Algebraic Foundations (`[P1a]`)

### Theorem `[P1a]` (Virasoro Shapovalov–Kac Normalization, Sugawara Embedding, and Minimal-Model $S$-Eigenvector Proof of Ramanujan's $R(e^{-2\pi})$)

1. **Virasoro Shapovalov–Kac Leading Coefficient `[P]`:** Let $V(c, h)$ be the Verma module for the Virasoro algebra $[L_m, L_n] = (m-n)L_{m+n} + \frac{c}{12} m(m^2-1)\delta_{m+n,0}$ with partition basis $|\lambda\rangle = L_{-\lambda_1}\cdots L_{-\lambda_\ell}|h\rangle$ ($\lambda \vdash N$). Then the Gram matrix $G_N(c,h)_{\mu,\lambda} = \langle \mu | \lambda \rangle$ satisfies the Kac determinant factorization
   $$\det G_N(c, h) = K_N \prod_{\substack{r, s \ge 1 \\ rs \le N}} \bigl(h - h_{r,s}(c)\bigr)^{p(N - rs)}, \qquad K_N = \prod_{\substack{r, s \ge 1 \\ rs \le N}} \bigl((2r)^s s!\bigr)^{p(N - rs) - p(N - r(s+1))},$$
   where $h_{r,s}(c) = \frac{r^2-1}{4}t - \frac{rs-1}{2} + \frac{s^2-1}{4}t^{-1}$ and $c = 13 - 6(t + t^{-1})$.
2. **Affine $\widehat{\mathfrak{sl}}_2$ Sugawara Virasoro Realization `[P]`:** On the highest-weight $\widehat{\mathfrak{sl}}_2$ module at level $k \ne -2$ and spin $j$, the normal-ordered Sugawara modes $L_n^{\mathrm{Sug}} = \frac{1}{2(k+2)}\sum_{m \in \mathbb{Z}} :(2 J_m^0 J_{n-m}^0 + J_m^+ J_{n-m}^- + J_m^- J_{n-m}^+):$ satisfy $L_0^{\mathrm{Sug}}|k,j\rangle = \frac{j(j+1)}{k+2}|k,j\rangle$ and $[L_m^{\mathrm{Sug}}, L_n^{\mathrm{Sug}}] = (m-n)L_{m+n}^{\mathrm{Sug}} + \frac{c_{\mathrm{Sug}}(k)}{12}m(m^2-1)\delta_{m+n,0}$ with $c_{\mathrm{Sug}}(k) = \frac{3k}{k+2}$.
3. **Minimal-Model $S$-Matrix Proof of Ramanujan's $R(e^{-2\pi})$ Identity `[P]`:** For the Yang–Lee minimal model $\mathcal{M}(2,5)$ ($c = -22/5$), the two Rocha-Caridi characters equal the Rogers–Ramanujan $q$-series $\chi_{1,1}^{(2,5)}(q) = q^{11/60}\sum_{n\ge 0} \frac{q^{n^2+n}}{(q;q)_n}$ and $\chi_{1,2}^{(2,5)}(q) = q^{-1/60}\sum_{n\ge 0} \frac{q^{n^2}}{(q;q)_n}$, so $R(q) = \frac{\chi_{1,1}^{(2,5)}(q)}{\chi_{1,2}^{(2,5)}(q)}$. At the modular fixed point $\tau = i$ ($q = e^{-2\pi}$), modular $S$-invariance $\chi(i) = S_{\mathrm{YL}}\chi(i)$ forces
   $$R(e^{-2\pi}) = \sqrt{\frac{5+\sqrt{5}}{2}} - \frac{\sqrt{5}+1}{2}.$$

#### Proof of `[P1a]`

- *Part 1 ($K_N$):* In evaluating $\langle \mu | \lambda \rangle$, each application of $[L_m, L_{-n}]$ either merges two modes into one mode $(m+n)L_{m-n}$ (reducing mode count by $1$, producing no factor of $h$) or contracts $m = n$ into $2m L_0 + \frac{c}{12}m(m^2-1)$ (reducing mode count by $2$ and producing degree $+1$ in $h$). Therefore, the degree in $h$ of $\langle \mu | \lambda \rangle$ is at most $\frac{1}{2}(\ell(\mu) + \ell(\lambda))$, with equality if and only if every positive mode in $\mu$ pairs directly with an identical negative mode in $\lambda$, i.e., $\mu = \lambda$. For $\lambda = (1^{m_1} 2^{m_2}\cdots) \vdash N$, there are $m_r!$ pairings of the $m_r$ modes $L_r$ with $L_{-r}$, each yielding leading term $2r h$, so $\langle \lambda | \lambda \rangle = \bigl(\prod_r (2r)^{m_r} m_r!\bigr) h^{\ell(\lambda)} + O(h^{\ell(\lambda)-1})$. Every non-identity permutation in the determinant expansion of $G_N(c,h)$ has strictly lower degree in $h$ than the main diagonal $\sum_{\lambda \vdash N} \ell(\lambda)$, so the leading coefficient of $\det G_N$ is $K_N = \prod_{\lambda \vdash N} \prod_{r \ge 1} (2r)^{m_r(\lambda)} m_r(\lambda)!$. Since the number of partitions $\lambda \vdash N$ with exact multiplicity $m_r(\lambda) = s$ equals $p(N - rs) - p(N - r(s+1))$, regrouping by $(r, s)$ gives $K_N = \prod_{rs \le N} ((2r)^s s!)^{p(N-rs) - p(N-r(s+1))}$. Together with Kac's vanishing theorem at $h = h_{r,s}(c)$ with multiplicity $p(N-rs)$ (spanning level-$N$ descendants of the singular vector at level $rs$), this yields the exact factorization.
- *Part 2 (Sugawara):* On $|k,j\rangle$, every term in $L_0^{\mathrm{Sug}}$ with $m \ne 0$ places a mode $J^a_{|m|}$ to the right, annihilating $|k,j\rangle$, leaving $L_0^{\mathrm{Sug}}|k,j\rangle = \frac{1}{2(k+2)}(2(J_0^0)^2 + J_0^+ J_0^- + J_0^- J_0^+)|k,j\rangle = \frac{2j^2 + 2j}{2(k+2)}|k,j\rangle = \frac{j(j+1)}{k+2}|k,j\rangle$. For $c_{\mathrm{Sug}}(k)$, evaluate $\langle k,0 | [L_2^{\mathrm{Sug}}, L_{-2}^{\mathrm{Sug}}] | k,0 \rangle = \langle k,0 | L_2^{\mathrm{Sug}} L_{-2}^{\mathrm{Sug}} | k,0 \rangle$: on the vacuum $J_0^a|k,0\rangle = 0$, only $m = -1$ survives in $L_{-2}^{\mathrm{Sug}}$ and $m = 1$ in $L_2^{\mathrm{Sug}}$. Writing the Casimir in an $\mathfrak{sl}_2$-orthonormal basis $\sum_{a=1}^3 T^a_{-1} T^a_{-1}$ with $[T^a_m, T^b_n] = i\sqrt{2}\epsilon^{abc} T^c_{m+n} + k m \delta^{ab}\delta_{m+n,0}$, each direction $a \in \{1,2,3\}$ yields $\langle k,0 | (T^a_1)^2 \sum_b (T^b_{-1})^2 | k,0 \rangle = 2k^2 + 2 \cdot (2k) = 2k(k+2)$ (direct contraction gives $2k^2$, while each of the two perpendicular directions $b \ne a$ gives $2k$ via $[T^a_1, T^b_{-1}] = i\sqrt{2}\epsilon^{abc} T^c_0$ and $[T^c_0, T^b_{-1}] = -i\sqrt{2}\epsilon^{cba} T^a_{-1}$). Summing over $a=1,2,3$ and dividing by $4(k+2)^2$ gives $\frac{6k(k+2)}{4(k+2)^2} = \frac{3k}{2(k+2)} = \frac{c_{\mathrm{Sug}}(k)}{2}$, hence $c_{\mathrm{Sug}}(k) = \frac{3k}{k+2}$.
- *Part 3 (Ramanujan's $R(e^{-2\pi})$):* The Rocha-Caridi $S$-matrix for $\mathcal{M}(2,5)$ is $S_{\mathrm{YL}} = \frac{2}{\sqrt{5}}\begin{pmatrix} -\sin(2\pi/5) & \sin(\pi/5) \\ \sin(\pi/5) & \sin(2\pi/5) \end{pmatrix} = \begin{pmatrix} -\sqrt{(5+\sqrt{5})/10} & \sqrt{(5-\sqrt{5})/10} \\ \sqrt{(5-\sqrt{5})/10} & \sqrt{(5+\sqrt{5})/10} \end{pmatrix}$. At $\tau = i$, $-1/\tau = i$, so $\chi(i) = S_{\mathrm{YL}}\chi(i)$. Reading the second row gives $\chi_{1,2}(i) = S_{21}\chi_{1,1}(i) + S_{22}\chi_{1,2}(i)$, so
  $$R(e^{-2\pi}) = \frac{\chi_{1,1}(i)}{\chi_{1,2}(i)} = \frac{1 - S_{22}}{S_{21}} = \frac{\sqrt{10} - \sqrt{5+\sqrt{5}}}{\sqrt{5-\sqrt{5}}} = \frac{\sqrt{10(5+\sqrt{5})} - (5+\sqrt{5})}{2\sqrt{5}} = \sqrt{\frac{5+\sqrt{5}}{2}} - \frac{\sqrt{5}+1}{2}. \qquad \square$$

### Computational Verification `[C]` (`inst1_virasoro_kac.c`)

1. **Shapovalov–Kac Gram Matrices ($N = 1..6$, dimensions $p(N) = 1, 2, 3, 5, 7, 11$):** Built directly from Virasoro commutators (zero hardcoded entries) in extended precision across `20` random $(c, h) \in [-10, 30] \times [-2.5, 5]$ (`120` Gram matrices):
   - Max relative symmetry error $|G - G^T|/(|G|+1) = 7.697 \times 10^{-19}$,
   - Max Kac determinant relative error $= 6.647 \times 10^{-14}$.
2. **Friedan–Qiu–Shenker (FQS) Unitarity Boundary & Exact Null-Vector Ranks ($N=1..6$):**
   - Unitary minimal-model primaries exhibit `0` negative eigenvalues through $N=6$ and exact character-matched rank drops:
     - Ising $\mathcal{M}(3,4)$ ($c=1/2$): $h=0 \to \mathrm{ranks}=[0,1,1,2,2,3]$, $h=1/16 \to [1,1,2,2,3,4]$, $h=1/2 \to [1,1,1,2,2,3]$,
     - Tricritical Ising $\mathcal{M}(4,5)$ ($c=7/10$): all 6 primaries $\{0, 3/80, 1/10, 7/16, 3/5, 3/2\}$ positive semidefinite through $N=6$,
     - 3-State Potts $\mathcal{M}(5,6)$ ($c=4/5, h=1/15$) and free boson ($c=1, h=1/4$): positive semidefinite through $N=6$.
   - Non-unitary models exhibit explicit negative-norm ghost states:
     - Yang–Lee $\mathcal{M}(2,5)$ ($c=-22/5, h=-1/5$): ghost at $N=1$ ($\langle h|L_1 L_{-1}|h\rangle = -2/5 < 0$, $\lambda_{\min}(G_6) = -13067.77$), null-vector ranks $[1,1,1,2,2,3]$,
     - Off-discrete-series ($c=1/2, h=1/4$): full rank $[1,2,3,5,7,11]$ with level-2 ghost ($\lambda_{\min}(G_6) = -81.83$).
3. **Exact Sugawara $\widehat{\mathfrak{sl}}_2$ Construction ($k = 1, 2, 3, 4$, all integrable spins $j \in \{0, \dots, k/2\}$, modes $n = 0, 1, 2, 3$):** Direct commutator reduction verifies $L_0^{\mathrm{Sug}} = \frac{j(j+1)}{k+2}$ and $[L_n^{\mathrm{Sug}}, L_{-n}^{\mathrm{Sug}}] = 2n L_0^{\mathrm{Sug}} + \frac{c_{\mathrm{Sug}}(k)}{12} n(n^2-1)$ with max error `1.776e-15`.
4. **Exact `__int128` $q$-Series Identities through $q^{100}$:**
   - Yang–Lee $\mathcal{M}(2,5)$ Rocha-Caridi $=$ Rogers–Ramanujan sum side $=$ mod-5 Euler product side: **`0` errors** ($\chi_{1,1}[100] = 46{,}447$, $\chi_{1,2}[100] = 74{,}040$),
   - Ising $\mathcal{M}(3,4)$ Rocha-Caridi $=$ free-fermion products: **`0` errors**,
   - Affine $\widehat{\mathfrak{sl}}_2$ level-1 Weyl–Kac $\chi_{1,0}(q) = \theta_3(2\tau)/\eta(\tau)$: **`0` errors**.
5. **Exact Modular $S, T$, $S$-Duality & Cardy $c_{\mathrm{eff}}$:**
   - Across $\mathcal{M}(2,5)$ ($D=2$), $\mathcal{M}(3,4)$ ($D=3$), $\mathcal{M}(4,5)$ ($D=6$), and $\mathcal{M}(5,6)$ ($D=10$): $|S^2 - I| \le 1.8 \times 10^{-15}$, $|(ST)^3 - I| \le 3.4 \times 10^{-15}$, $S$-duality relative error $\le 1.6 \times 10^{-15}$ across 4 upper-half-plane points, Cardy $c_{\mathrm{eff}} \in \{0.400, 0.500, 0.700, 0.800\}$ verified at $\beta = 10^{-4}$, and Ramanujan's $R(e^{-2\pi}) = 0.284079043840412$ verified to `1.67e-16`.

---

## 3. $2$-Adic & Prime-Affine Virasoro / Kac–Moody Rigidity (`[P1b]`)

### Theorem `[P1b]` (Exact $2$-Adic Ruler-Word Transfer Lock and Prime-Affine Schreier $d$-Rigidity)

1. **$2$-Adic $(q, d)$-Rigidity `[P]`:** For any integer $k \ge 3$ and any odd integers $q, d$, let $r_j^{(k)}(q, d) = \min(k, v_2(q(2j+1) + d))$ ($j = 0, \dots, 2^{k-1}-1$). Then $\mathbf{r}^{(k)}(q, d)$ is a cyclic shift of the universal $2$-adic ruler word $\mathbf{r}^{(k)} = (\min(k, 1 + v_2(j)))_{j=0}^{2^{k-1}-1}$. Consequently, for every minimal model $\mathcal{M}(p, p')$, the cyclic monodromy $\prod_{j=0}^{2^{k-1}-1} \rho_{\mathcal{M}}(L^{r_j^{(k)}(q,d)} R)$ is unitarily conjugate in $\mathrm{U}(D_{\mathcal{M}})$ across all odd $(q, d)$, and every cyclic-invariant trace or multiset Shapovalov–Kac functional is identically $(q, d)$-invariant.
2. **Prime-Affine $d$-Rigidity `[P]`:** For any odd prime $p$ with $p \nmid q$ and any $d_1, d_2 \in \mathbb{F}_p^\times$, the affine Schreier graphs $\mathcal{S}_p^{(q, d_1)}(4)$ and $\mathcal{S}_p^{(q, d_2)}(4)$ generated by $g_v^{(q, d)}(x) \equiv 2^{-v}(q x + d) \pmod p$ ($v = 1,2,3,4$) are equivariantly isomorphic as edge-labeled digraphs via $\phi(x) \equiv d_2 d_1^{-1} x \pmod p$. Hence every Virasoro orbit-monodromy trace and Schreier-Laplacian Shapovalov–Kac spectral functional is identically $d$-invariant for $p \nmid d$, while $p \mid d$ (Abelian $3x+p$) breaks the isomorphism by isolating the fixed point $\{0\} \subset \mathbb{F}_p$.

#### Proof of `[P1b]`

- *Part 1:* Because $q + d$ is even and $q$ is odd, $q$ is invertible modulo $2^{k-1}$, so there exists a unique $j_0 \in \{0, \dots, 2^{k-1}-1\}$ such that $2q j_0 \equiv -(q + d) \pmod{2^k}$. For every $j \in \{0, \dots, 2^{k-1}-1\}$, $q(2j+1) + d \equiv 2q(j - j_0) \pmod{2^k}$. Since $v_2(q) = 0$, $v_2^{(k)}(q(2j+1)+d) = \min(k, 1 + v_2(j - j_0))$, which is the exact cyclic shift by $j_0 \bmod 2^{k-1}$ of $\mathbf{r}^{(k)}$. Cyclically shifting a product of unitary matrices $U_0 \cdots U_{m-1}$ conjugates it by $U_0 \cdots U_{j_0-1} \in \mathrm{U}(D_{\mathcal{M}})$, preserving $|\mathrm{Tr}(\cdot)|$ and preserving the multiset of local conformal weights $\{h(r_j)\}$.
- *Part 2:* For $x \in \mathbb{F}_p$ and $v \in \{1,2,3,4\}$, $\phi(g_v^{(q,d_1)}(x)) = d_2 d_1^{-1} 2^{-v}(qx + d_1) = 2^{-v}(q(d_2 d_1^{-1} x) + d_2) = g_v^{(q,d_2)}(\phi(x))$ in $\mathbb{F}_p$. Since $d_2 d_1^{-1} \in \mathbb{F}_p^\times$, $\phi$ is a bijection commuting with every generator $g_v$, hence preserving all vertex orbit-length tuples $(L_1(x), L_2(x), L_3(x), L_4(x))$ and conjugating the Schreier adjacency and Laplacian operators by a permutation matrix. For $d \equiv 0 \pmod p$, $g_v^{(q,0)}(0) = 0$ splits off a $1$-cycle at $0$, whereas for $d \not\equiv 0 \pmod p$, $g_v^{(q,d)}(0) = 2^{-v} d \ne 0$. $\square$

### Computational Verification `[C]` (`inst1_virasoro_kac.c`)

- **$2$-Adic Ruler-Word Transfer Lock ($k = 3..7$, 5 maps `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):** Exact 5-map $(q, d)$-invariance across Yang–Lee, Ising, Tricritical Ising, and Level-4 Kac log-det: **`max_diff = 8.882e-16`** (`0` errors).
  - At $k = 3, 4, 5, 6, 7$: $|\mathrm{Tr}_{\mathrm{YL}}|/2 = \{\varphi/2, \varphi^{-1}/2, \varphi^{-1}/2, 1, \varphi/2\}$ and $|\mathrm{Tr}_{\mathrm{Ising}}|/3 = 1/3$ identically across all 5 maps.
- **Prime-Affine Schreier Orbit Rigidity ($10$ primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$):**
  - Exact $3$-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`): **`max_diff = 2.842e-14`** (`0` discrepancies across all 10 primes).
  - Separation vs controls: Abelian `3x+p` separates on **`10/10` primes**; `5x+1` separates on **`9/10` primes**; `7x+1` separates on **`9/10` primes**. The sole two non-separating primes are exact multiplicative-shift congruences: $7 \cdot 2 \equiv 3 \pmod{11}$ (so $g_v^{(7,d)} = g_{v+1}^{(3,d)}$ cyclically shifts the 4 generator orbit lengths) and $5 \cdot 2^2 \equiv 3 \pmod{17}$ (so $g_v^{(5,d)} = g_{v+2}^{(3,d)}$).

---

## 4. High-Altitude 512-Bit Bulk Virasoro Partition Functions & $\mathbb{F}_2[t]$ Lock (`[P2]`)

### Theorem `[P2]` (Exact Carry-Free $\mathbb{F}_2[t]$ Modular-Order & Rogers–Ramanujan Lock)

Under the carry-free binary polynomial map $P(t) \mapsto ((t+1)P(t) + 1)/t^{v_t}$ on $\mathbb{F}_2[t]$, the degree increment is $c_j = \deg((t+1)P + 1) - \deg(P) \equiv 1$ identically. Hence on every length-$W=24$ window, the carry word is $A(\mathbf{1}) = (LR)^{24}$ and:
1. **Yang–Lee $\mathcal{M}(2,5)$ Lock `[P]`:** $\mathrm{ord}(\rho_{\mathrm{YL}}(LR)) = 10$ and $\bigl|\mathrm{Tr}(\rho_{\mathrm{YL}}((LR)^{24}))\bigr| = 2\cos(\pi/5) = \varphi = \frac{1+\sqrt{5}}{2}$.
2. **Ising $\mathcal{M}(3,4)$ Lock `[P]`:** $\mathrm{ord}(\rho_{\mathrm{Ising}}(LR)) = 3$ and $\bigl|\mathrm{Tr}(\rho_{\mathrm{Ising}}((LR)^{24}))\bigr| = 3$.
3. **Tricritical Ising $\mathcal{M}(4,5)$ Lock `[P]`:** $\mathrm{ord}(\rho_{\mathrm{TIM}}(LR)) = 30$ and $\bigl|\mathrm{Tr}(\rho_{\mathrm{TIM}}((LR)^{24}))\bigr| = 3\varphi^{-1} = \frac{3(\sqrt{5}-1)}{2}$.
4. **Rogers–Ramanujan Lock `[P]`:** $R_{\mathrm{carry}}(\mathbb{F}_2[t]) = \frac{1}{24}\sum_{j=0}^{23} R(e^{-2\pi c_j}) = R(e^{-2\pi}) = \sqrt{\frac{5+\sqrt{5}}{2}} - \varphi$ with zero variance.

#### Proof of `[P2]`

In any minimal-model representation $\rho_{\mathcal{M}}$ with $\rho_{\mathcal{M}}(L) = T$ and $\rho_{\mathcal{M}}(R) = S T^{-1} S$, $\det(\rho_{\mathcal{M}}(LR)) = \det(T)\det(T)^{-1} = 1$ and $\mathrm{Tr}(\rho_{\mathcal{M}}(LR)) = \sum_{a,b} S_{ab}^2 (T_a / T_b)$.
- *Yang–Lee $\mathcal{M}(2,5)$:* $S_{11}^2 = S_{22}^2 = \frac{5+\sqrt{5}}{10}$, $S_{12}^2 = \frac{5-\sqrt{5}}{10}$, and $T_1/T_2 = e^{2\pi i/5}$, so $\mathrm{Tr}(\rho_{\mathrm{YL}}(LR)) = 1 + \frac{\sqrt{5}}{5} + \frac{5-\sqrt{5}}{10}\cdot\frac{\sqrt{5}-1}{2} = \frac{1+\sqrt{5}}{2} = 2\cos(\pi/5)$. Since $\rho_{\mathrm{YL}}(LR) \in \mathrm{SU}(2)$, its eigenvalues are $e^{\pm i\pi/5}$, giving exact order $10$ and $|\mathrm{Tr}((LR)^{24})| = |2\cos(24\pi/5)| = 2\cos(\pi/5) = \varphi$.
- *Ising $\mathcal{M}(3,4)$:* $S_{11}^2 = S_{22}^2 = S_{12}^2 = \frac{1}{4}$, $S_{13}^2 = S_{23}^2 = \frac{1}{2}$, $S_{33}^2 = 0$, $T_1/T_2 = -1$, and $T_1/T_3 = -T_2/T_3 = e^{-i\pi/8}$, so $\mathrm{Tr}(\rho_{\mathrm{Ising}}(LR)) = \frac{1}{2} - \frac{1}{2} + \cos(\pi/8) - \cos(\pi/8) = 0$. Furthermore, $\mathrm{Tr}(\rho_{\mathrm{Ising}}(LR)^2) = 0$ and $\det = 1$, forcing eigenvalues $\{1, \omega, \omega^2\}$ ($\omega = e^{2\pi i/3}$), exact order $3$, and $\rho_{\mathrm{Ising}}((LR)^{24}) = (I_3)^8 = I_3$, so $|\mathrm{Tr}((LR)^{24})| = 3$.
- *Tricritical Ising $\mathcal{M}(4,5)$:* The Rocha-Caridi $S$-matrix $S_{(r,s),(\rho,\sigma)} \propto (-1)^{1+s\rho+r\sigma}\sin(\frac{5\pi}{4}r\rho)\sin(\frac{4\pi}{5}s\sigma)$ and conformal weights $h_{r,s} = \frac{5r^2}{16} + \frac{s^2}{5} - \frac{rs}{2} - \frac{1}{80}$ factor the $6$-dimensional modular representation into a $3$-dimensional $r$-sector (order dividing $6$ on $LR$, hence $24$-th power $= I_3$ with trace $3$) tensored with the Galois-conjugate $2$-dimensional $s$-sector (order $10$ on $LR$ with eigenvalues $e^{\pm 2\pi i/5}$), giving $\mathrm{ord}(\rho_{\mathrm{TIM}}(LR)) = \mathrm{lcm}(6, 10) = 30$ and $|\mathrm{Tr}(\rho_{\mathrm{TIM}}((LR)^{24}))| = 3 \cdot |2\cos(48\pi/5)| = 3 \cdot 2\cos(2\pi/5) = 3\varphi^{-1}$.
- *Rogers–Ramanujan:* $c_j \equiv 1$ makes every term equal $R(e^{-2\pi})$, proved in `[P1a]`. $\square$

### Computational Verification `[C]` (`inst2_bulk_virasoro.c`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows of length $W=24$ (`576,000` steps, **`0` overflows**):
- **Exact $\mathbb{F}_2[t]$ Lock Verification:** $|\mathrm{Tr}_{\mathrm{YL}}((LR)^{24})| = \varphi$ (err `2.66e-15`), $|\mathrm{Tr}_{\mathrm{Ising}}((LR)^{24})| = 3$ (err `1.91e-14`), $|\mathrm{Tr}_{\mathrm{TIM}}((LR)^{24})| = 3\varphi^{-1}$ (err `7.55e-15`); empirical `F_2[t]` sample errors across all 2,000 windows: `YL=0.00`, `Ising=0.00`, `TIM=0.00`, `R(e^{-2pi})=1.67e-16`.
- **Exact Sturmian Complexity:** On `3x+1`, the 2,000 Benford 512-bit windows visit **exactly `25` distinct carry words** ($= W + 1$ for irrational rotation $\theta = \log_2(3/2)$).

#### Welch $Z$-Scores vs `3x+1` (`N = 2,000` windows, `W = 24`)

| Ensemble | `A1_YL` | `A2_TIM` | `A3_Ghost` | `A4_Cardy` | `B1_YL` | `B2_Ising` | `B3_TIM` | `B4_RR` | $\max|Z_B|$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `+1.56` | `+0.92` | `+0.57` | `-0.32` | `-1.74` | `+0.68` | `-0.32` | `-2.12` | `2.12` |
| `3x+5` | `+1.65` | `+2.43` | `+0.92` | `+0.30` | `-0.91` | `+0.94` | `+0.75` | `-0.34` | `0.94` |
| `3x-5` | `+1.31` | `-0.34` | `-0.87` | `-0.23` | `-1.22` | `+0.86` | `+0.39` | `-0.99` | `1.22` |
| `3x+7` | `+0.50` | `-0.45` | `-0.32` | `-1.80` | `-1.61` | `+2.02` | `+1.88` | `-0.09` | `2.02` |
| `3x+11` | `-0.14` | `-0.77` | `+0.86` | `-1.00` | `-2.39` | `+2.68` | `+2.29` | `-0.58` | `2.68` |
| `5x+1` | `+0.69` | `-1.06` | `+0.92` | `-0.83` | **`-26.90`** | **`-30.77`** | **`-42.23`** | **`-2427.06`** | **`2427.06`** |
| `7x+1` | `-0.02` | `+0.41` | `+0.74` | `-0.27` | **`+73.75`** | **`-10.22`** | **`-45.80`** | **`-2996.53`** | **`2996.53`** |
| `F_2[t]` | `+0.09` | `-0.65` | `+1.09` | `-1.09` | **`+200.32`** | **`+235.62`** | **`+41.95`** | **`+3392.17`** | **`3392.17`** |
| `SyncVM3(0.25)` | `+0.71` | `-0.30` | **`-7.38`** | `-0.60` | **`+13.03`** | `+0.75` | **`-22.27`** | `+0.93` | **`22.27`** |
| `Geom(1/2)` | `+0.36` | `-0.23` | `-0.00` | `-1.52` | **`+11.58`** | `-1.25` | **`-25.68`** | **`+35.53`** | **`35.53`** |
| `IID-Carry(a3)` | `-1.35` | `+0.15` | `-0.01` | `-0.50` | **`+11.09`** | `-0.40` | **`-21.30`** | `-1.37` | **`21.30`** |

**Interpretation `[C]`/`[R]`:**
- **100% Bulk $d$-Blindness:** Across all `40` comparison cells comparing `3x+1` against the five other `3x+d` maps (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`), $\max|Z| = 2.68$.
- **Sharp Non-Abelian Sturmian Separation on Channel B:** Every non-`3x+d` control—including `IID-Carry(a3)` and `SyncVM3(0.25)`, which share the **exact** marginal carry probability $\alpha_3 = \log_2(3/2)$—separates cleanly at $21.30\sigma$ to $3392.17\sigma$ via the non-abelian minimal-model modular traces (`B1_YL`, `B3_TIM`) and Ramanujan's $R(e^{-2\pi c})$.
- **Asymptotic Valuation Universality on Channel A:** Every integer map (`3x+d`, `5x+1`, `7x+1`), `F_2[t]`, `Geom(1/2)`, and `IID-Carry(a3)` is indistinguishable on Channel A ($\max|Z| \le 2.43$), while `SyncVM3(0.25)` separates cleanly on the Ising FQS ghost-sector fraction `A3_Ghost` (`Z = -7.38`) due to its lag-1 valuation correlation.

---

## 5. All-413 Real Primitive Cycle Virasoro & Sugawara Atlas (`[P3]`)

### Theorem `[P3]` (Exact Cyclic-Shift Unitary Conjugacy and Geodesic Cutting-Height Invariance)

Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be a cycle valuation word, with 1-step and 2-step hyperbolic monodromies $A_1(\mathbf{v}) = \prod_{j=0}^{L-1}(L^{v_j} R)$ and $A_2(\mathbf{v}) = \prod_{j=0}^{L-1}(L^{v_j} R^{v_{(j+1)\bmod L}})$ in $\mathrm{SL}_2(\mathbb{Z})$. For each index $j$, let $w_j^+ > 0$ and $w_j^- < 0$ be the attracting and repelling fixed points of the shifted monodromy $A_1(R_j \mathbf{v})$, and define $y_j = \sqrt{w_j^+ |w_j^-|} > 0$. Then:
1. $i y_j$ is the unique intersection point of the hyperbolic geodesic connecting $w_j^-$ and $w_j^+$ in $\mathbb{H}$ with the imaginary axis $i\mathbb{R}_{>0}$.
2. Under every cyclic shift $R_s \mathbf{v} = (v_s, \dots, v_{s-1})$, $\rho_{\mathcal{M}}(A_2(R_s \mathbf{v})) = U_s^{-1} \rho_{\mathcal{M}}(A_2(\mathbf{v})) U_s$ for a unitary $U_s \in \mathrm{U}(D_{\mathcal{M}})$, and the multiset $\{y_j\}_{j=0}^{L-1}$ is invariant.
3. Consequently, all 8 observables `O1..O8` (Yang–Lee, Tricritical Ising, 3-State Potts, and Tricritical Ising double-cover modular traces; geodesic-averaged $\ln R(e^{-2\pi y_j})$, $\ln Z_{\mathrm{Ising}}(e^{-2\pi y_j})$, $\ln|\det G_4(7/10, \frac{3}{80} + \frac{1}{2}y_j)|$, and $\ln Z_{\widehat{\mathfrak{sl}}_2, k=2}(e^{-2\pi y_j})$) are **exact cyclic-rotation invariants** without any canonicalization.

#### Proof of `[P3]`

1. The hyperbolic geodesic in $\mathbb{H}$ connecting $w_j^- < 0$ and $w_j^+ > 0$ is the Euclidean semicircle $(x - \frac{w_j^+ + w_j^-}{2})^2 + y^2 = (\frac{w_j^+ - w_j^-}{2})^2$. Setting $x = 0$ yields $y^2 = -w_j^+ w_j^- = w_j^+ |w_j^-|$, so $y = y_j > 0$. Writing $u_j = -1/w_j^- > 0$, $w_j^+$ is the unique fixed point of the strict continued-fraction contraction $w \mapsto [v_j; 1, v_{j+1}, 1, \dots, v_{j-1}, 1, w]$ and $u_j$ is the unique fixed point of the transpose contraction $u \mapsto [1; v_{j-1}, 1, v_{j-2}, \dots, 1, v_j, u]$, giving $y_j = \sqrt{w_j^+/u_j}$.
2. Letting $B_j = \rho_{\mathcal{M}}(L^{v_j} R^{v_{(j+1)\bmod L}}) \in \mathrm{U}(D_{\mathcal{M}})$, we have $\rho_{\mathcal{M}}(A_2(\mathbf{v})) = B_0 \cdots B_{L-1}$ and $\rho_{\mathcal{M}}(A_2(R_s \mathbf{v})) = B_s \cdots B_{L-1} B_0 \cdots B_{s-1} = U_s^{-1} \rho_{\mathcal{M}}(A_2(\mathbf{v})) U_s$ where $U_s = B_0 \cdots B_{s-1} \in \mathrm{U}(D_{\mathcal{M}})$. Thus $|\mathrm{Tr}(\rho_{\mathcal{M}}(A_2))|$ and $|\mathrm{Tr}(\rho_{\mathcal{M}}(A_2)^2)|$ are strictly shift-invariant. Similarly, shifting $\mathbf{v}$ by $s$ permutes $(y_0, \dots, y_{L-1}) \mapsto (y_s, \dots, y_{s-1})$, preserving every symmetric sum $\frac{1}{L}\sum_{j=0}^{L-1} f(y_j)$. $\square$

### Canonical Census, Self-Audits & 128-Cell Stouffer Atlas `[C]` (`inst3_cycle_virasoro.c`)

- **Canonical Primitive Cycle Census (`q in {3,5,7}`, odd `|d| <= 199`, $\gcd(q, d)=1$, $x_{\min} \le 200{,}000$, $L \ge 5$):**
  - **Total = `413` cycles**, `6,017` non-trivial cyclic shifts, **`0` negative-$d$ `3x+d` `StratA` cycles**.
  - Disjoint 8-stratum partition: `3x+d (d>0) StratA` (`92`), `3x+d (d>0) StratB` (`41`), `3x+d (d<0) StratB` (`79`), `5x+d (d>0) StratA` (`34`), `5x+d (d>0) StratB` (`74`), `5x+d (d<0) ALL` (`31`), `7x+d StratA` (`14`), `7x+d StratB` (`48`); plus pooled `3x+d ALL StratB` (`120`).
- **Self-Audits (`0` errors):**
  1. *Non-tautological raw $q$-series modular invariance* across 5 heights $y \in \{0.65, 0.75, 0.85, 1.25, 1.60\}$: $\max|Z_{\mathrm{Ising}}(1/y) - Z_{\mathrm{Ising}}(y)|/Z = 6.82 \times 10^{-16}$, $\max|Z_{\widehat{\mathfrak{sl}}_2, k=2}(1/y) - Z_{\widehat{\mathfrak{sl}}_2, k=2}(y)|/Z = 1.64 \times 10^{-15}$, $\max|\ln Z_{\mathrm{raw}} - \ln Z_{\mathrm{fast}}| = 1.33 \times 10^{-15}$.
  2. *Unitarity & exact cyclic-rotation invariance* across all `413` cycles and all `6,017` non-trivial cyclic shifts: $\max\|U^\dagger U - I\|_\infty = 1.19 \times 10^{-13}$, $\max\Delta_{\mathrm{rot}} = 1.07 \times 10^{-14}$, **`rot_errs = 0`**.
  3. *Arrangement sensitivity & sorted-multiset positive control* (`M = 150` permutations per cycle): **`8/8` observables sensitive**, **`max |Z_pos| = 59.39`** (`O5_RR = -59.39`, `O8_sl2Z = +58.92`, `O6_IsingZ = +58.03`, `O7_Kac4 = +18.11`; finite-congruence traces `O1_YL = -2.46`, `O2_TIM = -1.14`, `O3_Potts = +1.06`, `O4_TIM2 = +0.57`, with `O2_TIM`/`O4_TIM2` active on `127/413` cycles where the mod-$2$ Ising tensor factor does not vanish identically).

#### Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (`M = 150`)

| Stratum (`n`) | `O1_YL` | `O2_TIM` | `O3_Potts` | `O4_TIM2` | `O5_RR` | `O6_IsingZ` | `O7_Kac4` | `O8_sl2Z` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `-0.66` | `-0.36` | `+0.64` | `+0.21` | `-1.36` | `+0.98` | `+0.13` | `+0.90` |
| `3x+d (d>0) StratB` (`41`) | `-0.66` | `-0.67` | `-1.90` | `-1.52` | `+0.51` | `-0.63` | `-1.08` | `-0.64` |
| `3x+d (d<0) StratB` (`79`) | `+0.36` | `+0.09` | `+0.41` | `-0.92` | `+0.01` | `-0.42` | `-1.52` | `-0.51` |
| `5x+d (d>0) StratA` (`34`) | `-1.05` | `-1.88` | `-2.23` | `+1.06` | `-0.54` | `+0.40` | `-0.43` | `+0.25` |
| `5x+d (d>0) StratB` (`74`) | `-1.10` | `+0.19` | `-0.62` | `-0.71` | `-0.31` | `+0.50` | `-0.38` | `+0.65` |
| `5x+d (d<0) ALL` (`31`) | `+1.31` | `-0.28` | `-0.08` | `-0.34` | `-0.62` | `+0.79` | `+0.41` | `+0.92` |
| `7x+d StratA` (`14`) | `-0.35` | `-0.66` | `+0.57` | `-0.05` | `+0.11` | `+0.12` | `+0.14` | `+0.27` |
| `7x+d StratB` (`48`) | `-0.37` | `-1.06` | `+1.02` | `+1.42` | `-1.42` | `+1.41` | `-0.88` | `+1.44` |
| **Pooled `3x+d ALL StratB` (`120`)** | `-0.10` | `-0.33` | `-0.67` | `-1.64` | `+0.31` | `-0.71` | `-1.87` | `-0.79` |

#### Stouffer $Z$-Scores vs Exact Composition Null $\mathcal{G}(L, S)$ (`M = 150`)

| Stratum (`n`) | `O1_YL` | `O2_TIM` | `O3_Potts` | `O4_TIM2` | `O5_RR` | `O6_IsingZ` | `O7_Kac4` | `O8_sl2Z` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StratA` (`92`) | `-0.98` | `+0.79` | `+1.55` | `+0.34` | `+0.81` | `+1.18` | `-1.11` | `+0.46` |
| `3x+d (d>0) StratB` (`41`) | `-0.10` | `+0.90` | `+0.19` | `+1.17` | `+1.48` | `-0.11` | `-1.42` | `-0.71` |
| `3x+d (d<0) StratB` (`79`) | `+0.32` | `+0.34` | `+0.52` | `-0.07` | `-0.23` | `-0.47` | `-1.01` | `-0.46` |
| `5x+d (d>0) StratA` (`34`) | `-1.30` | `-1.16` | `-1.70` | `+1.16` | `+1.96` | `+0.28` | `-1.92` | `-1.17` |
| `5x+d (d>0) StratB` (`74`) | `-1.38` | `+0.25` | `-0.51` | `+0.50` | `-1.25` | `+0.43` | `+1.21` | `+1.37` |
| `5x+d (d<0) ALL` (`31`) | `+0.94` | `+0.23` | `+0.00` | `+0.42` | `+0.49` | `+0.24` | `-0.54` | `-0.11` |
| `7x+d StratA` (`14`) | `+0.09` | `-0.67` | `-0.17` | `+0.18` | `+0.14` | `-0.11` | `+0.05` | `+0.36` |
| `7x+d StratB` (`48`) | `+0.00` | `-0.75` | `+0.89` | `-0.11` | `-2.14` | `+1.88` | `+1.62` | `+2.35` |
| **Pooled `3x+d ALL StratB` (`120`)** | `+0.20` | `+0.78` | `+0.54` | `+0.59` | `+0.68` | `-0.44` | `-1.65` | `-0.79` |

**Summary of 128-Cell Atlas `[C]`:**
- Across all `128` disjoint cells: **$\max|Z| = 2.35$** (`7x+d StratB`, `O8_sl2Z` vs $\mathcal{G}(L, S)$), **`0/128` cells exceed `3.574`** and **`0/128` cells exceed `3.950`** (exact two-sided Bonferroni $\alpha=0.01$ for $128$ tests).
- Across all `16` pooled `3x+d ALL StratB` cells (`n = 120`): **$\max|Z| = 1.87$** (`O7_Kac4` vs $\mathcal{P}(\mathbf{v})$). Zero anomalies require secondary diagnosis.

---

## 6. Elimination Verdict & Structural Diagnosis (`[R]`)

**Elimination Filter Test `493` Verdict (`C466`): `[R]` REFUTED / ELIMINATED as a `3x+1`-specific Collatz cycle obstruction.**

Four exact structural barriers explain why Virasoro ($\mathrm{Vir}_c$) and affine Kac–Moody ($\widehat{\mathfrak{sl}}_2$) invariants cannot single out `3x+1` cycles:

1. **$2$-Adic Collapse (`[P1b]`):** Odd multiplication $q \in \mathbb{Z}_2^\times$ preserves $2$-adic valuation, forcing every mod-$2^k$ valuation word $\mathbf{r}^{(k)}(q, d)$ to be a cyclic shift of a single universal ruler word. Hence every cyclic Virasoro minimal-model trace and Shapovalov–Kac multiset invariant is identically blind to both $q$ and $d$.
2. **Prime-Affine Scaling Symmetry (`[P1b]`):** For every odd prime $p \nmid d$, affine rescaling $\phi(x) = d_2 d_1^{-1} x$ on $\mathbb{F}_p$ conjugates $\mathcal{S}_p^{(q, d_1)}(4)$ identically onto $\mathcal{S}_p^{(q, d_2)}(4)$, making all prime-affine Virasoro monodromy and Kac–Laplacian invariants strictly $d$-invariant.
3. **High-Altitude Bulk $d$-Blindness (`[P2]`):** At 512-bit scale, valuation sequences follow asymptotic i.i.d. $\mathrm{Geom}(1/2)$ universality across all integer maps (Channel A), while MSB carries follow the irrational rotation $\theta = \log_2(q/2^{\lfloor \log_2 q \rfloor}) \pmod 1$ up to $O(|d| \cdot 2^{-511})$ (Channel B). Consequently, minimal-model traces and Ramanujan's $R(e^{-2\pi c})$ powerfully separate `3x+d` from `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)`, and `IID-Carry(a3)` (`21.30\sigma` to `3392.17\sigma`), yet remain `100%` blind to the sign and magnitude of $d$ across `3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11` ($\max|Z| = 2.68$).
4. **Congruence-Quotient & Local-Geodesic Blindness on Cycles (`[P3]`):** On real primitive cycles, rational Virasoro minimal-model representations $\rho_{\mathcal{M}}$ factor through finite congruence subgroups $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ (Ng–Schauenburg), and continuous modular-geodesic character/Kac functionals (`O5..O8`) depend only on local periodic continued-fraction cutting heights $y_j = \sqrt{w_j^+/u_j}$. Neither couples to the global Diophantine divisibility condition $2^S - q^L \mid d \sum_{j=0}^{L-1} q^{L-1-j} 2^{s_j}$ that distinguishes real cycles from random permutations $\mathcal{P}(\mathbf{v})$ or compositions $\mathcal{G}(L, S)$, yielding complete null consistency across all `128` disjoint cells ($\max|Z| = 2.35$) despite `59.39\sigma` power on synthetic sorted arrangements.

---

## 7. Reproducibility Check

Executed via `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary):
- `inst1_virasoro_kac`: `0.072s`, exit `0`, `0` errors.
- `inst2_bulk_virasoro`: `0.460s`, exit `0`, `0` errors.
- `inst3_cycle_virasoro`: `7.142s`, exit `0`, `0` errors.
- Total end-to-end build + replay wall time: **`9.261s`**, exit `0`.
