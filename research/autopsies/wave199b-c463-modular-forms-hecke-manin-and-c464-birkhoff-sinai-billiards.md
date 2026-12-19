# Wave 199B (`C463–C464`, Elimination Filter Tests `490–491`, Candidate Dossier `#198`): Classical Modular Forms, Hecke Operators & Manin Symbols (`C463`) and Curved Mathematical Billiards: Birkhoff–Poncelet & Sinai Chaos (`C464`)

- **Wave:** `199B` (`C463–C464`, Tests `490–491`, Candidate Dossier `#198`, `0` LOC Lean)
- **Independent Replay Verification:** `C463` (`6.451 s`, exit `0`, `0` errors across all 3 strict-C11 instruments); `C464` (`8.027 s`, exit `0`, `0` errors across all 3 strict-C11 instruments).

---

# Wave 199B-A — Continent `C463` (Elimination Filter Test `490`): Classical Modular Forms, Hecke Algebra, Petersson Inner Product, Manin Modular Symbols & Katok Hyperbolic Periods

**Verdict:** **`[R]` REFUTED (Elimination Filter Test `490` — KILLED).** Classical modular forms on $\mathrm{SL}_2(\mathbb{Z})$ and $\Gamma_0(N)$, Hecke operators $T_p$ and eigenforms ($S_{12}, S_{16}, S_{18}, S_{20}, S_{24}$), Petersson cusp densities, $j$-invariants, Eisenstein CM-ratios, Heilbronn–Merel Manin modular symbols $\mathcal{M}_2(\Gamma_0(N))$, and Katok hyperbolic geodesic period integrals of $\Delta$ and $E_4$ exhibit **zero** obstruction signal separating $3x + 1$ from $3x + d$ ($d \neq 1$) or real primitive cycles from aperiodic combinatorial nulls:

- **`[P1b]` / `[C]` Local $2$-Adic & Prime-Affine Rigidity:** On $2$-adic parity-quotient ruler words ($M = 4..7$, $N = 2^{M-1}$), all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) produce strictly $\mathrm{SL}_2(\mathbb{Z})$-conjugate closed geodesics with identical Petersson density, $j$-height, CM-ratio, and Katok $\Delta$-period (`max_5map_diff = 7.130e-16`, `0` shift errors). On prime-affine Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$ across 10 primes $p \in [11, 43]$, the projective scaling bijection $\psi_d(x) \equiv dx \pmod p$ enforces exact spectral equality (`max_3map_spec_diff = 7.994e-15`) AND exact equality of the canonical Manin-symbol cuspidal homology class $\Phi_p(q, d) = \Phi_p(q, 1) \in \mathcal{S}_2(\Gamma_0(p))$ across `3x+1 == 3x-1 == 3x+5` (`0` discrepancies, `0` boundary errors).
- **`[P2]` / `[C]` Bulk 512-Bit Modular Geodesics & $\mathbb{F}_2[t]$ CM-Point Lock:** Across $N_{\mathrm{win}} = 2{,}000$ independent 512-bit Benford-stationary windows of length $W = 24$ (`0` overflows), all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are 100% mutually indistinguishable (`max |Z| = 1.47` on valuation geodesics, `2.05` on MSB-carry geodesics) and match the exact 25-interval Three-Distance Sturmian prediction (`max |Z| = 0.96`). By contrast, `3x+1` separates cleanly from `5x+1` (`2315.34\sigma`), `7x+1` (`2768.32\sigma`), carry-free $\mathbb{F}_2[t]$ (`4148.74\sigma`, locked identically to the CM point $\tau = i$ with $j(i) = 1728$, $E_6(i) = 0$, and exact Hecke $T_2$ Petersson ratio $= 5/4$), `SyncVM3(0.25)` (`8.00\sigma` valuation), and `IID-Carry(a3)` (`28.85\sigma` carry).
- **`[P3]` / `[C]` 413-Cycle Closed-Geodesic Modular Atlas:** Across all 413 real primitive cycles ($q \in \{3,5,7\}$, odd $|d| \le 199$, $x_{\min} \le 200{,}000$, $L \ge 5$, $\max L = 167$) and 8 arrangement-sensitive (`8/8` shift), exact cyclic-rotation-invariant (`6,017` shifts, `rot_errs = 0`, `max_rel = 8.523e-14`) modular-form, Hecke $T_2$, and Katok period observables, the sorted-multiset positive control triggers **`max |Z_pos| = 58.15`** (`13.2\sigma` to `58.2\sigma` across all 8 observables), yet **0 / 128** disjoint cells reach the Bonferroni $\alpha = 0.01$ threshold `3.574` (`max |Z| = 1.97` vs $\mathcal{P}(\mathbf{v})$, `2.65` vs $\mathcal{G}(L, S)$; pooled `3x+d ALL StratB`, $N = 120$: `[-1.07, +1.00]` vs $\mathcal{P}(\mathbf{v})$ and `[-0.37, +1.10]` vs $\mathcal{G}(L, S)$).

---

## 1. Domain Definition & Epistemic Tagging

Continent `C463` investigates **Classical Modular Forms, Hecke Operators, Petersson Inner Products, Manin Modular Symbols, and Katok Hyperbolic Geodesic Periods** — strictly orthogonal to elliptic-curve isogeny graphs (`C346`) and Schottky / Farey curve complexes (`C451`/`C460`). Every claim below is tagged:
- **`[P]`** Proved theorem with a complete, self-contained proof in this report.
- **`[C]`** Exact integer, finite-field, or high-precision numerical verification from the standalone strict-C11 harness (`inst1_modular_hecke.c`, `inst2_bulk_modular.c`, `inst3_cycle_modular.c`, orchestrated by `replay.sh`).
- **`[R]`** Refuted / killed obstruction hypothesis.
- **`[H]`** Open structural observation.

All three standalone C11 instruments compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, and pass with `0` failures in **6.378 s** total wall time (compilation + execution: `0.041 s`, `0.281 s`, `4.478 s`).

---

## 2. Theoretical Foundation & Self-Contained Proofs

### Theorem `[P1a]` — Exact Graded Ring $M_k(\mathrm{SL}_2(\mathbb{Z}))$, Hecke Algebra, Katok Differential-Form Identity, and Manin–Heilbronn Modular Symbols

**Statement `[P1a]`.**
1. *(Graded Ring & Hecke Algebra)* Let $E_4(\tau) = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n \in M_4(\mathrm{SL}_2(\mathbb{Z}))$, $E_6(\tau) = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n \in M_6(\mathrm{SL}_2(\mathbb{Z}))$ ($q = e^{2\pi i \tau}$), and $\Delta(\tau) = (E_4^3 - E_6^2)/1728 = q \prod_{m \ge 1} (1 - q^m)^{24} = \sum_{n \ge 1} \tau(n) q^n \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$. On any one-dimensional cusp space $S_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \in \{12, 16, 18, 20\}$), the unique normalized cusp form $f_k = \sum_{n \ge 1} a_k(n) q^n$ is a simultaneous Hecke eigenform satisfying
   $$a_k(mn) = a_k(m) a_k(n) \quad (\gcd(m, n) = 1), \qquad a_k(p^2) = a_k(p)^2 - p^{k-1}, \qquad |a_k(p)| \le 2 p^{(k-1)/2},$$
   and $\tau(n) \equiv \sigma_{11}(n) \pmod{691}$. On the first two-dimensional cusp space $S_{24}(\mathrm{SL}_2(\mathbb{Z})) = \mathrm{span}(b_1, b_2)$ with Victor Miller echelon basis $b_1 = \Delta E_4^3 - 696 \Delta^2 = q + 0 q^2 + O(q^3)$ and $b_2 = \Delta^2 = q^2 - 48 q^3 + O(q^4)$, the Hecke operators $\{T_p\}$ commute pairwise, satisfy $T_{p^2} = T_p^2 - p^{23} I$, are self-adjoint under the Petersson inner product $\langle f, g \rangle_{\mathrm{Pet}} = \iint_{\mathcal{F}} f(\tau)\overline{g(\tau)} y^{22}\,dx\,dy$, and $T_2$ has exact characteristic polynomial $\lambda^2 - 1080\lambda - 20468736 = 0$ with eigenvalues $\lambda_\pm = 540 \pm 12\sqrt{144169}$ and Petersson-orthogonal eigenforms $f_\pm = b_1 + \lambda_\pm b_2$.
2. *(Exact Katok Differential-Form Identity)* Let $f_k \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ have even weight $k \ge 4$. On $\mathbb{H}$ equipped with hyperbolic arc-length element $ds_{\mathbb{H}} = |d\tau|/y$ and unit Euclidean tangent $u = d\tau/|d\tau|$, define the complex-valued 1-form
   $$\Omega_k(\tau; u)\, ds_{\mathbb{H}} := y^{k/2} f_k(\tau) u^{k/2}\, ds_{\mathbb{H}}.$$
   Then $\Omega_k(\tau; u)\, ds_{\mathbb{H}}$ is strictly $\mathrm{SL}_2(\mathbb{Z})$-invariant. Along any oriented hyperbolic geodesic $\gamma_M \subset \mathbb{H}$ of a hyperbolic element $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ ($\mathrm{tr}\,M > 2$) joining its repelling fixed point $w_-$ to its attracting fixed point $w_+$, with binary quadratic form $Q_M(\tau, 1) = c\tau^2 + (d - a)\tau - b = c(\tau - w_-)(\tau - w_+)$ and discriminant $D_M = (\mathrm{tr}\,M)^2 - 4 = c^2 (w_+ - w_-)^2$, one has the exact identity
   $$\frac{1}{D_M^{(k-2)/4}} \int_{z_0}^{M z_0} f_k(\tau) Q_M(\tau, 1)^{k/2 - 1}\, d\tau = (-1)^{k/2 - 1} \int_{\gamma_M} y^{k/2} f_k(\tau) \left(\frac{d\tau}{|d\tau|}\right)^{k/2} ds_{\mathbb{H}}.$$
3. *(Manin Modular Symbols & Heilbronn–Merel Hecke Action)* For squarefree $N \ge 1$, the Manin modular symbol space $\mathcal{M}_2(\Gamma_0(N)) = \mathbb{Q}[\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})] / \mathrm{span}\{[x] + [xS],\, [x] + [xU] + [xU^2]\}$ (with $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, $U = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$) admits the exact boundary map $\delta([c:d]) = [\gcd(c, N)] - [\gcd(d, N)] \in \mathbb{Q}[\mathrm{Div}(N)]$ with cuspidal kernel $\mathcal{S}_2(\Gamma_0(N)) = \ker \delta$ of dimension $2 g(X_0(N))$. For every prime $\ell \nmid N$, the Heilbronn–Merel sum $T_\ell([x]) = \sum_{ad - bc = \ell,\, a > b \ge 0,\, d > c \ge 0} [x \cdot \begin{pmatrix} a & b \\ c & d \end{pmatrix}]$ descends cleanly to $\mathcal{M}_2(\Gamma_0(N))$, preserves $\mathcal{S}_2(\Gamma_0(N))$, and matches the Hecke action on $S_2(\Gamma_0(N)) \oplus \overline{S_2(\Gamma_0(N))}$.

**Proof `[P1a]`.**
(1) Standard valence formula on $\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ gives $\dim S_k = 1$ for $k \in \{12, 16, 18, 20\}$ and $\dim S_{24} = 2$. Because $b_1 = q + 0 q^2 + O(q^3)$ and $b_2 = 0 q + q^2 + O(q^3)$, any $f = \sum c(n) q^n \in S_{24}$ satisfies $f = c(1) b_1 + c(2) b_2$. For $T_2(f)(n) = f(2n) + 2^{23} f(n/2)$, $[T_2 b_1](1) = b_1(2) = 0$, $[T_2 b_2](1) = b_2(2) = 1$, and $[T_2 b_2](2) = b_2(4) = [q^4](\Delta^2) = 2\tau(1)\tau(3) + \tau(2)^2 = 504 + 576 = 1080$, while $[T_2 b_1](2) = b_1(4) + 2^{23} = 20468736$. Hence $T_2$ has matrix $\begin{pmatrix} 0 & 1 \\ 20468736 & 1080 \end{pmatrix}$, trace $1080$, determinant $-20468736$, discriminant $1080^2 + 4\cdot 20468736 = 83041344 = 24^2 \cdot 144169$, and eigenvalues $540 \pm 12\sqrt{144169}$. Since $T_2$ is Petersson self-adjoint with distinct real eigenvalues, $f_+$ and $f_-$ are Petersson-orthogonal.

(2) Let $g(\tau) = \frac{a\tau + b}{c\tau + d} \in \mathrm{SL}_2(\mathbb{Z})$. Since $\mathrm{Im}(g\tau) = y / |c\tau + d|^2$, $f_k(g\tau) = (c\tau + d)^k f_k(\tau)$, $d(g\tau) = (c\tau + d)^{-2} d\tau$, and $ds_{\mathbb{H}}$ is $\mathrm{SL}_2(\mathbb{Z})$-invariant, we compute:
$$\mathrm{Im}(g\tau)^{k/2} f_k(g\tau) \left(\frac{d(g\tau)}{|d(g\tau)|}\right)^{k/2} = \frac{y^{k/2}}{|c\tau+d|^k} (c\tau+d)^k f_k(\tau) \left(\frac{|c\tau+d|^2}{(c\tau+d)^2} \frac{d\tau}{|d\tau|}\right)^{k/2} = y^{k/2} f_k(\tau) u^{k/2}.$$
Along the semicircle $\gamma_M$ with center $c_0 = \frac{w_+ + w_-}{2}$ and radius $R = \frac{w_+ - w_-}{2}$ parameterized by $\tau(\theta) = c_0 - R\cos\theta + i R\sin\theta$ ($\theta \in (0, \pi)$), we have $y = R\sin\theta$, $d\tau = i R e^{-i\theta} d\theta$, $u = d\tau/|d\tau| = i e^{-i\theta}$, and
$$\tau - w_- = 2R\sin(\theta/2) e^{i(\pi/2 - \theta/2)}, \qquad \tau - w_+ = 2R\cos(\theta/2) e^{i(\pi - \theta/2)}.$$
Multiplying gives $(\tau - w_-)(\tau - w_+) = 2R^2 \sin\theta\, e^{i(3\pi/2 - \theta)} = -2i R^2 \sin\theta\, e^{-i\theta} = -2 R\, y\, u$. Since $Q_M(\tau, 1) / \sqrt{D_M} = (\tau - w_-)(\tau - w_+)/(w_+ - w_-) = (\tau - w_-)(\tau - w_+)/(2R) = -y u$ and $d\tau = u |d\tau| = y u\, ds_{\mathbb{H}}$, raising to the $(k/2 - 1)$-th power yields
$$\frac{Q_M(\tau, 1)^{k/2 - 1}}{D_M^{(k-2)/4}}\, d\tau = (-1)^{k/2 - 1} y^{k/2 - 1} u^{k/2 - 1} \cdot (y u\, ds_{\mathbb{H}}) = (-1)^{k/2 - 1} y^{k/2} u^{k/2}\, ds_{\mathbb{H}}.$$
Integrating against $f_k(\tau)$ over a fundamental arc $[z_0, M z_0]$ yields the exact identity.

(3) Every $x = (c:d) \in \mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$ lifts to $g = \begin{pmatrix} a & b \\ c' & d' \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ representing the geodesic $\{g(0), g(\infty)\} = \{b/d', a/c'\}$. For squarefree $N$, $\Gamma_0(N)$-equivalence classes of cusps $u/v$ are indexed bijectively by $\gcd(v, N) \mid N$, so $\delta([x]) = [\gcd(c, N)] - [\gcd(d, N)]$ annihilates both $[x] + [xS]$ and $[x] + [xU] + [xU^2]$ identically. Merel's theorem (1994) guarantees that $\mathcal{H}_\ell = \{M \in M_2(\mathbb{Z}) : \det M = \ell,\, a > b \ge 0,\, d > c \ge 0\}$ realizes the Hecke correspondence $T_\ell$ directly on Manin symbols. $\square$

---

### Theorem `[P1b]` — $2$-Adic Ruler-Word Modular Geodesic Conjugacy & Prime-Affine Manin-Symbol Homology $d$-Invariance

**Statement `[P1b]`.**
1. *(2-Adic Ruler-Word Modular Geodesic Conjugacy)* For any odd $(q, d)$ and resolution $M \ge 3$ ($N = 2^{M-1}$), let $v_j^{(q,d)} = \min(v_2(|q(2j+1) + d|), M)$ ($0 \le j < N$) and define the hyperbolic matrix $M^{(q,d)}_M = \prod_{j=0}^{N-1} L^{v_j^{(q,d)}} R \in \mathrm{SL}_2(\mathbb{Z})$ ($L = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $R = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$). Then the closed geodesic $\gamma(v^{(q,d)}) \subset \mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ is **independent of $(q, d)$**. In particular, every $\mathrm{SL}_2(\mathbb{Z})$-invariant modular-form observable on $\gamma(v^{(q,d)})$ — mean $\ln(y^6|\Delta|)$, mean $\ln(1 + |j|)$, Eisenstein CM-ratio, and Katok hyperbolic periods of $\Delta$ and $E_4$ — takes the **exact same value** across all odd $(q, d)$.
2. *(Prime-Affine Schreier & Cuspidal Manin-Symbol $d$-Invariance)* For any prime $p \ge 5$, $q$ with $p \nmid q$, and $d \not\equiv 0 \pmod p$, let $\mathcal{S}_p^{(q,d)}(4)$ be the symmetric Schreier graph on $\mathbb{Z}/p\mathbb{Z}$ with edges $x \leftrightarrow (qx + d)2^{-v} \bmod p$ ($v \in \{1, 2, 3, 4\}$, $y \neq x$), and define the canonical Manin-symbol class
   $$\Phi_p(q, d) := \sum_{\substack{x \in \mathbb{Z}/p\mathbb{Z},\; v \in \{1..4\} \\ (x, y_{q,d,v}(x)) \neq (0,0)}} \bigl[(x : y_{q,d,v}(x))\bigr] \in \mathcal{M}_2(\Gamma_0(p)), \qquad y_{q,d,v}(x) \equiv (qx + d) 2^{-v} \pmod p.$$
   Then: (i) $\mathcal{S}_p^{(q,d)}(4) \cong \mathcal{S}_p^{(q,1)}(4)$ via $\psi_d(x) \equiv dx \pmod p$, yielding identical adjacency spectra; (ii) $\Phi_p(q, d)$ lies strictly in the **cuspidal homology** $\mathcal{S}_2(\Gamma_0(p)) = \ker \delta$; and (iii) $\Phi_p(q, d) = \Phi_p(q, 1)$ **identically as an element of $\mathcal{S}_2(\Gamma_0(p))$** for every $d \not\equiv 0 \pmod p$.

**Proof `[P1b]`.**
(1) Since $q$ and $d$ are odd, $q x_* \equiv -d \pmod{2^M}$ has a unique odd solution $x_* = 2j_* + 1 \in \{1, 3, \dots, 2^M - 1\}$. For any $0 \le j < 2^{M-1}$, $q(2j + 1) + d \equiv q\bigl((2j+1) - (2j_*+1)\bigr) = 2q(j - j_*) \pmod{2^M}$. Because $q$ is odd, $\min(v_2(|q(2j+1)+d|), M) = \min(1 + v_2(j - j_*), M) = R_M((j - j_*) \bmod N)$, an exact cyclic shift of the universal ruler word $R_M$. Cyclically shifting a matrix product conjugates $M^{(q,d)}_M$ inside $\mathrm{SL}_2(\mathbb{Z})$, leaving the closed geodesic $\gamma \subset \mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$ and all its $\mathrm{SL}_2(\mathbb{Z})$-invariant modular observables identical.

(2) For $d \not\equiv 0 \pmod p$, $\psi_d(x) = dx \pmod p$ is a bijection on $\mathbb{Z}/p\mathbb{Z}$ satisfying $y_{q,d,v}(\psi_d(x)) = (qdx + d)2^{-v} = d\, y_{q,1,v}(x) = \psi_d(y_{q,1,v}(x))$, proving (i). For (ii), every edge with $x = 0$ has $y_{q,d,v}(0) = d 2^{-v} \not\equiv 0 \pmod p$ (boundary $[p] - [1]$, occurring 4 times across $v = 1..4$), every edge with $y = 0$ has $x = -d q^{-1} \not\equiv 0 \pmod p$ (boundary $[1] - [p]$, occurring 4 times), and all other edges satisfy $\gcd(x, p) = \gcd(y, p) = 1$ (boundary $0$). Hence $\delta(\Phi_p(q, d)) = 4([p]-[1]) + 4([1]-[p]) = 0$, so $\Phi_p(q, d) \in \mathcal{S}_2(\Gamma_0(p))$. For (iii), re-indexing the sum by $x' = dx$ maps each projective point $(x' : y_{q,d,v}(x')) = (dx : d\, y_{q,1,v}(x)) = (x : y_{q,1,v}(x))$ identically in $\mathbb{P}^1(\mathbb{Z}/p\mathbb{Z})$ because $d \in (\mathbb{Z}/p\mathbb{Z})^\times$ acts trivially on projective coordinates. $\square$

---

### Theorem `[P2]` — Exact $\mathbb{F}_2[t]$ Golden-Geodesic CM-Point Lock ($\tau = i$, $j = 1728$, $T_2$-Ratio $= 5/4$) & Sturmian Carry Modular Geodesics

**Statement `[P2]`.**
Let $g_a = L^a R = \begin{pmatrix} a+1 & a \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ ($a \ge 1$). For any periodic word $\mathbf{a} = (a_0, \dots, a_{W-1})$, the shifted hyperbolic matrix $M_j = g_{a_j} g_{a_{j+1}} \cdots g_{a_{j-1}}$ has purely periodic continued-fraction fixed points
$$w_j^+ = [\overline{a_j, 1, a_{j+1}, 1, \dots, a_{j-1}, 1}] > 1, \qquad w_j^- = -\frac{1}{u_j} < 0, \qquad u_j = [\overline{1, a_{j-1}, 1, a_{j-2}, \dots, 1, a_j}] > 1,$$
and its $j$-th Farey vertical cutting point ($\mathrm{Re}\,z_j = 0$ on the geodesic semicircle joining $w_j^-$ to $w_j^+$) is $z_j = i \sqrt{w_j^+ / u_j} \in \mathbb{H}$.
1. *(Exact $\mathbb{F}_2[t]$ CM-Point Lock)* On the carry-free polynomial Collatz map $Q = (t+1)P + 1$ over $\mathbb{F}_2[t]$, the degree-carry sequence satisfies $c_j \equiv 1$ identically. Consequently, every cutting point locks strictly to the CM elliptic point $z_j \equiv i$, giving the exact closed-form constants:
   $$y_j = 1, \qquad E_6(i) = 0, \qquad j(i) = 1728, \qquad \ln(1 + |j(i)|) = \ln(1729), \qquad \mathrm{CMRatio}(i) = 0,$$
   and the exact three-neighbor Hecke $T_2$ Petersson ratio
   $$\mathcal{T}_2(\Delta; i) := \frac{(1/2)^6|\Delta(i/2)| + (1/2)^6|\Delta((i+1)/2)| + 2^6|\Delta(2i)|}{|\Delta(i)|} = \frac{5}{4} = 1.25.$$
2. *(Sturmian Three-Distance Law for $qx + d$)* In the high-altitude Benford-stationary regime ($x \sim 2^{511 + U}$, $U \sim \mathrm{Unif}[0, 1)$, $W \ll \log_2 x$), the MSB-carry sequence $c_j = \lfloor \log_2(q x_j + d) \rfloor - \lfloor \log_2 x_j \rfloor$ coincides with the Sturmian rotation word $c_j = \lfloor \log_2 q \rfloor + \mathbf{1}_{\{\mathrm{frac}(U + j\alpha_q) + \alpha_q \ge 1\}}$ ($\alpha_q = \mathrm{frac}(\log_2 q)$) up to $O(2^{-470})$ boundary probability. Its exact expectation on every modular-form observable is a finite weighted average over the $W + 1$ Three-Distance intervals of $\mathbb{R}/\mathbb{Z}$ cut by $\{-k\alpha_q \bmod 1 : 1 \le k \le W\}$, strictly independent of $d$.

**Proof `[P2]`.**
Since $g_a(z) = \frac{(a+1)z + a}{z + 1} = a + \frac{1}{1 + 1/z}$, iterating $g_{a_j}$ around the cycle yields the purely periodic continued fraction $w_j^+ = [\overline{a_j, 1, \dots}]$. Similarly, $g_a^{-1}(-1/u) = -\frac{au + 1}{(a+1)u + 1} = -\bigl(1 + \frac{1}{a + 1/u}\bigr)^{-1}$, giving $u_j = [\overline{1, a_{j-1}, \dots}]$. The semicircle through $w_j^- < 0 < w_j^+$ satisfies $(x - \frac{w_j^+ + w_j^-}{2})^2 + y^2 = (\frac{w_j^+ - w_j^-}{2})^2$, so setting $x = 0$ gives $y_j^2 = -w_j^+ w_j^- = w_j^+ / u_j$, i.e. $z_j = i \sqrt{w_j^+ / u_j}$.

(1) For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg(P) + 1$ whenever $\deg(P) \ge 1$, so $c_j \equiv 1$, $w_j^+ = u_j = \varphi = (1+\sqrt{5})/2$, and $z_j = i\sqrt{\varphi/\varphi} = i$. By $S$-modularity, $E_6(i) = E_6(-1/i) = i^6 E_6(i) = -E_6(i) \implies E_6(i) = 0$, hence $\Delta(i) = E_4(i)^3/1728$, $j(i) = E_4(i)^3/\Delta(i) = 1728$, $\ln(1+|j(i)|) = \ln(1729)$, and $\mathrm{CMRatio}(i) = 0$. For the exact Hecke $T_2$ ratio, recall the exact eigenform identity
$$(T_2 \Delta)(\tau) = 2^{11} \Delta(2\tau) + \frac{1}{2}\Bigl(\Delta(\tau/2) + \Delta((\tau+1)/2)\Bigr) = \tau(2)\Delta(\tau) = -24\Delta(\tau).$$
At $\tau = i$: $S(i/2) = 2i \implies \Delta(i/2) = (2i)^{12}\Delta(2i) = 2^{12}\Delta(2i)$ (with $\Delta(2i) > 0$ and $\Delta(i) > 0$ since $q \in (0, 1)$ and $\prod (1-q^m)^{24} > 0$). Meanwhile $S((i+1)/2) = -1 + i$, so $\Delta((i+1)/2) = \bigl(\frac{i+1}{2}\bigr)^{-12} \Delta(-1 + i) = (-2^{-6})^{-1} \Delta(i) = -2^6 \Delta(i)$. Substituting into $(T_2 \Delta)(i) = -24\Delta(i)$ gives
$$2^{11}\Delta(2i) + \frac{1}{2}\bigl(2^{12}\Delta(2i) - 2^6\Delta(i)\bigr) = -24\Delta(i) \implies 2^{12}\Delta(2i) = 8\Delta(i) \implies \frac{2^6 \Delta(2i)}{\Delta(i)} = \frac{1}{8}.$$
Hence $(1/2)^6|\Delta(i/2)|/|\Delta(i)| = 2^6|\Delta(2i)|/|\Delta(i)| = 1/8$ and $(1/2)^6|\Delta((i+1)/2)|/|\Delta(i)| = 1$, summing to $\mathcal{T}_2(\Delta; i) = \frac{1}{8} + 1 + \frac{1}{8} = \frac{5}{4}$.

(2) Under Benford-stationary odd integers with $\min_j \log_2 x_j \ge 470$, $\log_2(qx_j + d) = \log_2 x_j + \log_2 q + O(2^{-470})$, so the bit-length increments follow the irrational rotation by $\alpha_q = \mathrm{frac}(\log_2 q)$ on $\mathbb{R}/\mathbb{Z}$. The map $U \mapsto (c_0, \dots, c_{W-1})$ is piecewise constant on the $W + 1$ intervals determined by the discontinuity points $\{-k\alpha_q \bmod 1 : 1 \le k \le W\}$, yielding an exact finite-sum expectation independent of $d$. $\square$

---

### Theorem `[P3]` — Exact $\mathrm{SL}_2(\mathbb{Z})$-Conjugacy & Cyclic-Rotation Invariance of Closed-Geodesic Modular Observables

**Statement `[P3]`.**
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be a primitive cycle valuation word, with 1-step hyperbolic matrix $M(\mathbf{v}) = \prod_{j=0}^{L-1} L^{v_j} R$ and 2-step coupled hyperbolic matrix $M^{(2)}(\mathbf{v}) = \prod_{j=0}^{L-1} L^{v_j} R^{v_{j+1}}$ ($h_{a,b} = L^a R^b = \begin{pmatrix} ab+1 & a \\ b & 1 \end{pmatrix}$, $h_{a,b}(z) = a + \frac{1}{b + 1/z}$). Define the 8 observables `O1..O8`:
- `O1`: $\frac{1}{L}\sum_{j=0}^{L-1} \ln\bigl(y_j^6 |\Delta(z_j)|\bigr)$ on $\gamma(\mathbf{v})$,
- `O2`: $\frac{1}{L}\sum_{j=0}^{L-1} \ln\bigl((y_j^{(2)})^6 |\Delta(z_j^{(2)})|\bigr)$ on $\gamma^{(2)}(\mathbf{v})$,
- `O3`: $\frac{1}{L}\sum_{j=0}^{L-1} \ln\bigl(1 + |j(z_j^{(2)})|\bigr)$ on $\gamma^{(2)}(\mathbf{v})$,
- `O4`: $\frac{1}{L}\sum_{j=0}^{L-1} \frac{|E_6(z_j^{(2)})|^2}{|E_4(z_j^{(2)})|^3 + |E_6(z_j^{(2)})|^2}$ on $\gamma^{(2)}(\mathbf{v})$,
- `O5`: $\frac{1}{L}\sum_{j=0}^{L-1} \mathcal{T}_2(\Delta; z_j)$ (Hecke $T_2$ Petersson ratio) on $\gamma(\mathbf{v})$,
- `O6`: $\mathrm{Var}_j\bigl(\ln((y_j^{(2)})^6 |\Delta(z_j^{(2)})|)\bigr)$ on $\gamma^{(2)}(\mathbf{v})$,
- `O7`: $\frac{1}{\ell(\gamma(\mathbf{v}))} \bigl|\int_{\gamma(\mathbf{v})} y^6 \Delta(\tau) (d\tau/|d\tau|)^6\, ds_{\mathbb{H}}\bigr|$ (Katok $\Delta$-period),
- `O8`: $\frac{1}{\ell(\gamma(\mathbf{v}))} \bigl|\int_{\gamma(\mathbf{v})} y^2 E_4(\tau) (d\tau/|d\tau|)^2\, ds_{\mathbb{H}}\bigr|$ (Katok $E_4$-period).

Then every observable `O1..O8` is **strictly invariant** under every cyclic rotation $R_s \mathbf{v} = (v_s, v_{s+1}, \dots, v_{s-1})$, while remaining **genuinely arrangement-sensitive** across distinct aperiodic permutations of the same multiset.

**Proof `[P3]`.**
Shifting $\mathbf{v} \mapsto R_s \mathbf{v}$ cyclically permutes the index $j \mapsto (j + s) \bmod L$, which permutes the multisets of Farey cutting points $\{z_j\}_{j=0}^{L-1}$ and $\{z_j^{(2)}\}_{j=0}^{L-1}$ without changing any value, hence `O1..O6` (symmetric sums/variances over $j$) are identically invariant. For `O7` and `O8`, the closed geodesic $\gamma(\mathbf{v})$ partitions into $L$ disjoint segments $[z_j, g_{v_j}(z_{j+1})]$ mapped by $g_{v_0}\cdots g_{v_{j-1}} \in \mathrm{SL}_2(\mathbb{Z})$ onto a full period $[z_0, M(\mathbf{v}) z_0]$. By Theorem `[P1a](2)`, $\Omega_k(\tau; u)\, ds_{\mathbb{H}}$ ($k \in \{4, 12\}$) is $\mathrm{SL}_2(\mathbb{Z})$-invariant, so the period integral equals the sum of the $L$ segment integrals $\sum_{j=0}^{L-1} \int_{z_j}^{g_{v_j}(z_{j+1})} \Omega_k\, ds_{\mathbb{H}}$ and the total hyperbolic length equals $\sum_{j=0}^{L-1} d_{\mathbb{H}}(z_j, g_{v_j}(z_{j+1}))$, both invariant under cyclic permutation of $j$. Arrangement sensitivity holds because $w_j^+, u_j$ depend non-commutatively on the cyclic order of $(v_0, \dots, v_{L-1})$ (explicitly witnessed on `wA` vs `wB` and the sorted-multiset control below). $\square$

---

## 3. Experimental Verification & Complete Numerical Tables (`[C]`)

### 3.1 Instrument 1 (`inst1_modular_hecke.c`, `0.041 s`, `failures = 0`)

#### Table 1A — Graded Ring $M_k(\mathrm{SL}_2(\mathbb{Z}))$, Hecke Algebra, Petersson Inner Product & Eichler–Shimura (`[P1a]`, `[C]`)

| Verification Check | Exact Target / Law | Observed Error / Result | Status |
| :--- | :--- | :--- | :---: |
| $\Delta = (E_4^3 - E_6^2)/1728$ vs $q\prod(1-q^n)^{24}$ ($n \le 250$) | `0` integer error; $\tau(1..5)=(1,-24,252,-1472,4830)$ | `q_errs = 0` | PASS |
| Hecke mult., $p^2$ law, $\tau(n) \equiv \sigma_{11}(n)\pmod{691}$, Deligne ($S_{12..20}$) | `0` errors / violations ($n \le 250$) | `mult=0, p2=0, mod691=0, deligne=0` | PASS |
| Sato–Tate angles on 53 primes $p \le 250$ | $\mathbb{E}[\theta_p]=\pi/2 \approx 1.5708$, $\mathbb{E}[\cos^2]=0.25$ | `mean(theta)=1.54725`, `mean(cos^2)=0.20823` | PASS |
| $S_{24}$ Hecke algebra ($15$ primes $p \le 47$): closure, $[T_p, T_\ell]=0$, $T_{p^2}$, Deligne | `0` integer errors, `0` violations | `pres=0, comm=0, p2=0, deligne=0`, `eig_res=9.774e-15` | PASS |
| $S_{24}$ $T_2$ characteristic polynomial | $\lambda^2 - 1080\lambda - 20468736 = 0$, $\Delta_2 = 576 \cdot 144169$ | `lam_pm = 5096.351172, -4016.351172` (exact) | PASS |
| $\mathrm{SL}_2(\mathbb{Z})$ modularity & $\Omega_4, \Omega_{12}$ invariance (50 pts) | $< 10^{-12}$ rel. error | `mod=8.525e-15`, `diff-form=1.759e-13` | PASS |
| Petersson norm $\langle \Delta, \Delta \rangle_{\mathrm{Pet}}$ (2D GL $24\times 32$) | $1.035362056804321 \times 10^{-6}$ (Zagier/Haberland) | `1.035362056804313e-06` (`rel_err=7.772e-15`) | PASS |
| $S_{24}$ Hecke self-adjointness ($p=2,3,5$) & $\langle f_+, f_- \rangle_{\mathrm{Pet}} = 0$ | $< 10^{-12}$ rel. error | `max_sa=1.530e-14`, `cos(f+,f-)=1.574e-14` | PASS |
| Eichler–Shimura period poly $r_\Delta(X)$ | $r_\Delta\|(1+S)=0$, $r_\Delta\|(1+U+U^2)=0$, ratios $36/691, 4/25$ | `1+S=8.640e-15`, `1+U+U^2=1.949e-13`, `ratio=2.276e-15` | PASS |
| Katok hyperbolic period quadrature & cyclic invariance | $< 10^{-11}$ conv., $< 10^{-13}$ rot. | `quad_conv=3.984e-12`, `rot_err=1.277e-15` | PASS |

#### Table 1B — Exact Manin Modular Symbols $\mathcal{M}_2(\Gamma_0(N))$ & Heilbronn–Merel Hecke Matrices (`[P1a]`, `[C]`)

| Level $N$ | $|\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})|$ | Cusps $c(N)$ | $\dim \mathcal{M}_2$ | $\dim \mathcal{S}_2$ | Genus $g$ | Verified Hecke $T_\ell$ Spectrum on $\mathcal{S}_2(\Gamma_0(N))$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 11 | 12 | 2 | 3 | 2 | 1 | $a_2=-2,\, a_3=-1,\, a_5=1,\, a_7=-2$ (`0` err vs $\eta(\tau)^2\eta(11\tau)^2$) |
| 14 | 24 | 4 | 5 | 2 | 1 | $T_3$: $(x + 2)^2 \implies a_3 = -2$ |
| 15 | 24 | 4 | 5 | 2 | 1 | $T_2$: $(x + 1)^2 \implies a_2 = -1$ |
| 17 | 18 | 2 | 3 | 2 | 1 | $T_2$: $(x + 1)^2 \implies a_2 = -1$ |
| 19 | 20 | 2 | 3 | 2 | 1 | $T_2$: $x^2 \implies a_2 = 0$ |
| 23 | 24 | 2 | 5 | 4 | 2 | $T_2$: $(x^2 + x - 1)^2 \implies a_2 = \frac{-1 \pm \sqrt{5}}{2}$ (field $\mathbb{Q}(\sqrt{5})$) |
| 37 | 38 | 2 | 5 | 4 | 2 | $T_2$: $x^2(x + 2)^2 \implies a_2 \in \{0, -2\}$ (two rational newforms) |

All 7 levels verify exact dimension identities, Hecke well-definedness on $\mathcal{M}_2$, preservation of $\mathcal{S}_2$, and pairwise Hecke commutativity with **`manin_errs = 0`**.

#### Table 1C — $2$-Adic Ruler-Word Modular Geodesic Conjugacy (`5` Maps, `[P1b]`, `[C]`)

| $M$ | $N = 2^{M-1}$ | Mean $\ln(y^6|\Delta|)$ | Mean $\ln(1 + |j|)$ | CMRatio | Katok $|\Delta|$-Period | Max 5-Map Diff |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 4 | 8 | `-6.680422` | `8.527435` | `0.319263` | `7.434239e-04` | `5.185e-16` |
| 5 | 16 | `-6.715212` | `8.603880` | `0.322367` | `7.213190e-04` | `7.130e-16` |
| 6 | 32 | `-6.732379` | `8.638394` | `0.323365` | `7.130194e-04` | `5.037e-16` |
| 7 | 64 | `-6.740791` | `8.654198` | `0.323717` | `7.097596e-04` | `3.003e-16` |

Exact cyclic-shift match across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`: **`ruler_shift_errs = 0`**, global **`max_5map_mod_diff = 7.130e-16`**.

#### Table 1D — Prime-Affine Schreier Graphs $\mathcal{S}_p^{(q,d)}(4)$ vs Level-$p$ Hecke $\mathcal{S}_2(\Gamma_0(p))$ (`10` Primes, `[P1b]`, `[C]`)

| $p$ | $g(X_0(p))$ | $\rho(T_2|_{\mathcal{S}_2})$ | `3x+d` $\lambda_2$ | 3-Map Spec Diff | $\Phi_p(3,d)$ in $\mathcal{M}_2$ | 3-Map Manin Err | `5x+1` $\lambda_2$ | `7x+1` $\lambda_2$ | `3x+p` $\lambda_2$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 11 | 1 | `2.0000` | `1.97134` | `5.329e-15` | `2/3 nz` | `0` | `2.20440` | `1.97134` | `1.23607` |
| 13 | 0 | `0.0000` | `2.49484` | `5.329e-15` | `0/1 nz` | `0` | `2.88483` | `2.52897` | `2.73205` |
| 17 | 1 | `1.0000` | `2.91742` | `3.997e-15` | `2/3 nz` | `0` | `2.91742` | `3.10575` | `1.84776` |
| 19 | 1 | `0.0000` | `3.85949` | `4.441e-15` | `2/3 nz` | `0` | `3.53012` | `3.30235` | `1.87939` |
| 23 | 2 | `1.6180` | `3.26276` | `7.105e-15` | `2/5 nz` | `0` | `3.66962` | `4.06815` | `4.00000` |
| 29 | 2 | `2.4142` | `3.96481` | `4.441e-15` | `2/5 nz` | `0` | `4.11294` | `4.34364` | `6.56244` |
| 31 | 2 | `1.6180` | `4.79681` | `6.217e-15` | `2/5 nz` | `0` | `4.56788` | `4.55758` | `4.00000` |
| 37 | 2 | `2.0000` | `4.69243` | `7.105e-15` | `2/5 nz` | `0` | `4.63177` | `4.51124` | `6.46410` |
| 41 | 3 | `2.7093` | `4.83681` | `7.105e-15` | `0/7 nz` | `0` | `4.69654` | `4.47979` | `6.15537` |
| 43 | 3 | `2.0000` | `4.73259` | `7.994e-15` | `4/7 nz` | `0` | `4.95325` | `4.72771` | `6.08559` |

Across all 10 primes: **`max_3map_spec_diff = 7.994e-15`**, **`manin_3map_errs = 0`**, **`cusp_bnd_errs = 0`** ($\Phi_p(q, d) \in \mathcal{S}_2(\Gamma_0(p))$ identically), and **`hecke_deligne_viols = 0`** (all $\rho(T_2) \le 2\sqrt{2} \approx 2.8284$).

---

### 3.2 Instrument 2 (`inst2_bulk_modular.c`, `0.281 s`, `failures = 0`)

#### Table 2A — 512-Bit Bulk Valuation & Sturmian MSB-Carry Modular Geodesics ($N_{\mathrm{win}} = 2{,}000 \times W = 24$, `[P2]`, `[C]`)

| Ensemble | MinB | Val `PetDel` | Val `ln(1+|j|)` | Val `CMRat` | Val `HeckeT2` | Carry `PetDel` | Carry `ln(1+|j|)` | Carry `CMRat` | Carry `HeckeT2` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 477 | `-6.82941` | `8.82700` | `0.27756` | `5.11954` | `-6.53395` | `8.14387` | `0.28806` | `1.84177` |
| `3x-1` | 476 | `-6.83685` | `8.84454` | `0.27911` | `5.33289` | `-6.53362` | `8.14286` | `0.28787` | `1.84068` |
| `3x+5` | 476 | `-6.83170` | `8.82987` | `0.27655` | `5.33699` | `-6.53403` | `8.14412` | `0.28810` | `1.84204` |
| `3x-5` | 479 | `-6.83075` | `8.82949` | `0.27712` | `5.27612` | `-6.53381` | `8.14345` | `0.28798` | `1.84132` |
| `3x+7` | 474 | `-6.83111` | `8.82963` | `0.27676` | `5.19851` | `-6.53396` | `8.14391` | `0.28806` | `1.84182` |
| `3x+11` | 470 | `-6.82884` | `8.82549` | `0.27760` | `5.17794` | `-6.53395` | `8.14387` | `0.28806` | `1.84177` |
| `5x+1` | 486 | `-6.82819` | `8.82442` | `0.27757` | `5.73155` | `-7.03979` | `9.58020` | `0.46245` | `3.90876` |
| `7x+1` | 490 | `-6.82978` | `8.82529` | `0.27603` | `5.34154` | `-7.42566` | `10.51631` | `0.48513` | `6.20010` |
| `F_2[t]` | 465 | `-6.83121` | `8.82711` | `0.27589` | `5.26837` | `-6.32813` | `7.45530` | `0.00000` | `1.25000` |
| `SyncVM3(.25)` | — | `-6.85044` | `8.85735` | `0.26255` | `6.86579` | `-6.53385` | `8.14357` | `0.28800` | `1.84145` |
| `Geom(1/2)` | — | `-6.82354` | `8.81154` | `0.27523` | `5.08204` | `-6.53375` | `8.14324` | `0.28794` | `1.84109` |
| `IID-Carry(a3)` | — | `-6.82821` | `8.82375` | `0.27639` | `5.22102` | `-6.56178` | `8.21929` | `0.27330` | `1.95114` |

**Exact Theoretical Benchmarks & Separation Diagnostics (`[P2]`, `[C]`):**
- **$\mathbb{F}_2[t]$ Exact CM $\tau = i$ Lock (48,000 steps):** `carry_errs = 0`, `max|y - 1| = 0.000e+00`, `max|j - 1728| = 4.547e-13`, `max|E_6(i)| = 2.220e-16`, `ln(1+|j|) = 7.455298 = ln(1729)`, `HeckeT2 = 1.250000 = 5/4`.
- **Exact 25-Interval Sturmian Theory:** `Sturm(q=3)` = `(-6.533884, 8.143667, 0.288018, 1.841553)`, `Sturm(q=5)` = `(-7.040068, 9.580907, 0.462482, 3.910114)`, `Sturm(q=7)` = `(-7.425923, 10.516930, 0.485141, 6.201800)`. Empirical match across `3x+1, 5x+1, 7x+1`: **`max |Z| = 0.96`**.
- **6-Map `3x+d` Bulk $d$-Blindness:** **`max |Z| Val = 1.47`**, **`max |Z| Carry = 2.05`** (`total_overflows = 0`).
- **Control Separations (`3x+1` vs control, `max |Z|`):**
  - `5x+1`: `1.13\sigma` Val, **`2315.34\sigma`** Carry;
  - `7x+1`: `1.36\sigma` Val, **`2768.32\sigma`** Carry;
  - `F_2[t]`: `1.09\sigma` Val, **`4148.74\sigma`** Carry;
  - `SyncVM3(0.25)`: **`8.00\sigma`** Val, `0.57\sigma` Carry;
  - `Geom(1/2)`: `1.40\sigma` Val, `1.24\sigma` Carry (indistinguishable from bulk `3x+d`);
  - `IID-Carry(a3)`: `0.70\sigma` Val, **`28.85\sigma`** Carry.

---

### 3.3 Instrument 3 (`inst3_cycle_modular.c`, `4.478 s`, `failures = 0`)

- **Census:** `413` real primitive cycles ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $x_{\min} \le 200{,}000$, $L \ge 5$, $\max L = 167$, `3x+d (d<0) StratA = 0`, `7x+d = 14A + 48B`).
- **Self-Test A (Arrangement Sensitivity on `wA` vs `wB`, $L=9, S=19$):** **`8 / 8`** shift.
- **Self-Test B (Exact Cyclic-Rotation Invariance):** **`6,017`** non-trivial shifts across all 413 cycles: **`rot_errs = 0`**, **`max_rel = 8.523e-14`**.
- **Self-Test C (Sorted-Multiset Positive Control vs $\mathcal{P}(\mathbf{v})$):** Stouffer $Z = \bigl[-58.2,\; +15.0,\; -15.7,\; -22.8,\; +50.5,\; +13.2,\; +58.0,\; +50.0\bigr]$ (**`max |Z_pos| = 58.15`**).
- **Active Cycles:** `[409, 410, 410, 410, 410, 410, 412, 409] / 413` vs $\mathcal{P}(\mathbf{v})$; `[412, 413, 412, 413, 412, 412, 413, 412] / 413` vs $\mathcal{G}(L, S)$.

#### Table 3-1 — Stouffer $Z$-Scores vs Exact Aperiodic Permutation Null $\mathcal{P}(\mathbf{v})$ ($R = 150$/cycle, `[C]`)

| Stratum | $N$ | `O1` Pet$\Delta$ | `O2` Pet$\Delta^{(2)}$ | `O3` $\ln(1+|j|)$ | `O4` CMRat | `O5` Hecke$T_2$ | `O6` VarPet | `O7` Katok$\Delta$ | `O8` Katok$E_4$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StrA` | 92 | `-1.06` | `+1.64` | `-1.62` | `-1.32` | `+1.36` | `-1.88` | `+0.88` | `+0.68` |
| `3x+d (d>0) StrB` | 41 | `+0.97` | `-0.80` | `+0.80` | `+0.85` | `-0.87` | `+0.54` | `-1.00` | `-0.97` |
| `3x+d (d<0) StrB` | 79 | `+0.54` | `+0.86` | `-0.86` | `-0.84` | `-0.18` | `-0.75` | `-0.60` | `-0.49` |
| **`3x+d ALL StrB` (pooled)** | **120** | **`+1.00`** | **`+0.24`** | **`-0.23`** | **`-0.19`** | **`-0.65`** | **`-0.29`** | **`-1.07`** | **`-0.97`** |
| `5x+d (d>0) StrA` | 34 | `-0.29` | `-0.45` | `+0.46` | `+0.63` | `+0.74` | `-0.07` | `+0.02` | `+0.10` |
| `5x+d (d>0) StrB` | 74 | `-0.77` | `-0.87` | `+0.85` | `+0.53` | `+0.56` | `+1.97` | `+1.08` | `+0.71` |
| `5x+d (d<0) StrA` | 10 | `+0.75` | `+0.56` | `-0.57` | `-0.70` | `-0.45` | `+0.52` | `-0.57` | `-0.50` |
| `5x+d (d<0) StrB` | 21 | `-1.27` | `+1.71` | `-1.70` | `-1.54` | `+0.43` | `-1.66` | `+1.59` | `+1.46` |
| `7x+d all` | 62 | `-1.23` | `-0.06` | `+0.05` | `+0.01` | `+0.89` | `+0.57` | `+1.27` | `+1.25` |

#### Table 3-2 — Stouffer $Z$-Scores vs Exact Uniform Aperiodic Composition Null $\mathcal{G}(L, S)$ ($R = 150$/cycle, `[C]`)

| Stratum | $N$ | `O1` Pet$\Delta$ | `O2` Pet$\Delta^{(2)}$ | `O3` $\ln(1+|j|)$ | `O4` CMRat | `O5` Hecke$T_2$ | `O6` VarPet | `O7` Katok$\Delta$ | `O8` Katok$E_4$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d (d>0) StrA` | 92 | `-0.78` | `+0.98` | `-0.96` | `-0.67` | `+2.27` | `-1.42` | `+1.02` | `+1.24` |
| `3x+d (d>0) StrB` | 41 | `+0.61` | `-1.17` | `+1.16` | `+1.02` | `+1.48` | `+1.62` | `+0.06` | `+1.64` |
| `3x+d (d<0) StrB` | 79 | `+0.38` | `+0.53` | `-0.53` | `-0.56` | `+0.28` | `-0.49` | `-0.50` | `-0.09` |
| **`3x+d ALL StrB` (pooled)** | **120** | **`+0.67`** | **`-0.26`** | **`+0.25`** | **`+0.14`** | **`+1.10`** | **`+0.55`** | **`-0.37`** | **`+0.89`** |
| `5x+d (d>0) StrA` | 34 | `+0.60` | `-1.45` | `+1.47` | `+1.63` | `+1.85` | `+0.82` | `+0.29` | `+1.86` |
| `5x+d (d>0) StrB` | 74 | `-1.06` | `+0.52` | `-0.53` | `-0.70` | `-0.76` | `+0.14` | `+0.37` | `-1.20` |
| `5x+d (d<0) StrA` | 10 | `+1.57` | `-0.85` | `+0.83` | `+0.58` | `+2.65` | `+1.58` | `-0.23` | `+1.58` |
| `5x+d (d<0) StrB` | 21 | `-1.16` | `+1.22` | `-1.21` | `-1.14` | `+0.40` | `-1.37` | `+1.59` | `+0.27` |
| `7x+d all` | 62 | `-2.29` | `+1.35` | `-1.36` | `-1.37` | `-0.93` | `-1.14` | `+1.66` | `-1.37` |

**Disjoint 128-Cell Verdict Summary (`[C]`):**
- **Bonferroni $\alpha = 0.01$ hits (`|Z| >= 3.574`):** **`0 / 128`** (also `0 / 128` at strict 128-cell two-sided $\alpha = 0.01$ threshold `3.950`).
- **Global disjoint `max |Z|`:** **`1.97`** vs $\mathcal{P}(\mathbf{v})$ and **`2.65`** vs $\mathcal{G}(L, S)$.
- **Pooled `3x+d ALL StratB` ($N = 120$):** `[-1.07, +1.00]` vs $\mathcal{P}(\mathbf{v})$ and `[-0.37, +1.10]` vs $\mathcal{G}(L, S)$.

---

## 4. Structural Synthesis & Final Verdict (`[R]`)

1. **Why Classical Modular Forms & Manin Symbols Cannot Obstruct $3x + 1$ Cycles (`[P]` + `[R]`):**
   - **Local $2$-adic & prime-affine obstruction is killed algebraically (`[P1b]`):** Any $\mathrm{SL}_2(\mathbb{Z})$-invariant modular-form observable on $2$-adic parity-quotient geodesics is identically invariant across all odd $(q, d)$, and any prime-affine Schreier spectrum or projective Manin-symbol cuspidal homology class $\Phi_p(q, d) \in \mathcal{S}_2(\Gamma_0(p))$ is identically invariant across all $d \not\equiv 0 \pmod p$ via $\psi_d(x) \equiv dx \pmod p$.
   - **Bulk high-altitude dynamics are governed solely by $q$ and carry-vs-carry-free arithmetic (`[P2]`):** Valuation geodesics on 512-bit trajectories are indistinguishable from i.i.d. $\mathrm{Geom}(1/2)$ (`max |Z| = 1.40`), while MSB-carry geodesics follow the exact $(W+1)$-interval Three-Distance Sturmian law determined solely by $\log_2 q$ (`max |Z| = 0.96`, completely blind to $d$ with `max |Z| = 2.05`), separating sharply from carry-free $\mathbb{F}_2[t]$ (locked identically to the CM point $\tau = i$ with $j(i) = 1728$ and $\mathcal{T}_2(\Delta; i) = 5/4$ at `4148.74\sigma`).
   - **Cycle-level closed-geodesic modular geometry is indistinguishable from random aperiodic words (`[P3]` + `[C]`):** Despite strong non-linear sensitivity to cyclic word arrangement (`8/8` shift, `max |Z_pos| = 58.15` on sorted multisets), all 8 modular-form, Hecke $T_2$, and Katok hyperbolic period observables show **`0 / 128`** Bonferroni hits across the full 413-cycle census (`max |Z| = 1.97` vs $\mathcal{P}(\mathbf{v})$, `2.65` vs $\mathcal{G}(L, S)$).
2. **Classification:** Continent **`C463`** (Classical Modular Forms, Hecke Operators, Petersson Inner Product, Manin Modular Symbols & Katok Hyperbolic Periods) is **`[R]` REFUTED** as an obstruction mechanism for $3x + 1$ (Elimination Filter Test `490` closed cleanly with `0` harness errors).


---

# Wave 199B-B (`C464`, Elimination Filter Test `491`): Curved Mathematical Billiards — Birkhoff–Poncelet Elliptic Integrability, Mather Length-Spectrum Hessians, and Sinai Dispersing Wavefront Chaos vs. the Collatz Conjecture

**Status:** **REFUTED (`[R]`)** as a `3x+1`-specific cycle-obstruction mechanism; **PROVED (`[P]`)** & **VERIFIED (`[C]`)** for all curved-billiard theorems, $2$-adic/prime-affine rigidity laws, exact $\mathbb{F}_2[t]$ dispersing crystal locks, and all-413-cycle statistical audits (`0` self-test errors, `0/128` Bonferroni exceedances).

**Epistemic Legend:**
- `[P]` — Proved mathematical theorem with complete, self-contained proof in this report.
- `[C]` — High-precision or exact computational verification produced by the standalone strict-C11 harness (`inst1_billiard_caustic.c`, `inst2_bulk_billiard.c`, `inst3_cycle_billiard.c`, orchestrated by `replay.sh`).
- `[R]` — Refuted/eliminated obstruction mechanism against the Collatz Conjecture (`3x+1` vs. mandatory controls).
- `[H]` — Structural observation / open architectural implication.

---

## 1. Executive Verdict & Motivation

Continent **`C464`** explores **Curved Mathematical Billiards** — strictly orthogonal to flat translation surfaces / zero-curvature rational polygons (`C427`) and abstract symplectic Williamson capacities (`C450`). In a planar domain $\Omega \subset \mathbb{R}^2$ with smooth boundary curvature $\kappa(s)$, specular optical reflection induces an exact area-preserving symplectic map $T : (s, u) \mapsto (s', u')$ ($u = \cos\theta$) governed by the chord-length generating function $H(s, s') = -\|\gamma(s) - \gamma(s')\|$. Curved billiards span the classical integrable-to-hyperbolic dichotomy:

1. **Integrable Elliptical Birkhoff Billiards & Poncelet Porism:** Every trajectory inside the ellipse $x^2/a^2 + y^2/b^2 = 1$ preserves the exact Joachimsthal confocal caustic parameter $\lambda \in [0, a^2]$; whenever a trajectory closes in $n$ bounces, every trajectory tangent to the same confocal caustic closes in $n$ bounces with identical perimeter.
2. **Sinai Dispersing Billiards & Wojtkowski Cone-Field Hyperbolicity:** Strictly convex scatterers ($\kappa > 0$) obey the exact optical wavefront Riccati curvature law $B^+ = B^- + 2\kappa/\cos\varphi$, $B^-_{\mathrm{next}} = B^+/(1 + \tau B^+)$, preserving the positive cone $B > 0$ and generating strictly positive Lyapunov exponents via non-commuting $\mathrm{SL}_2(\mathbb{R}_{>0})$ transfer matrices.
3. **Birkhoff–Mather Marked Length Spectrum & Perimeter-Action Hessians:** Inscribed convex polygons on $S^1$ maximize perimeter at regular polygons ($\beta(p/q) = -2\sin(\pi p/q)$), and the second variation $-H_{\mathrm{perim}}$ defines an exact cyclic-invariant weighted Laplacian whose spectral gap and (1+2)-step Fredholm log-determinant quantify geometric stability.

We test whether translating Collatz valuation sequences $\mathbf{v} = (v_0, \dots, v_{L-1})$ and Sturmian MSB-carry sequences $\mathbf{c} = (c_0, \dots, c_{W-1})$ into exact Sinai dispersing optical chains and Birkhoff–Mather convex polygons separates `3x+1` from its affine controls (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11, 5x+1, 7x+1, F_2[t]`) or reveals any non-random arrangement signature across all `413` primitive real cycles (`L >= 5, x_min <= 200,000`).

### Headline Findings

| Tier | Scope | Core Result | Epistemic Tag |
| :--- | :--- | :--- | :---: |
| **1. First-Principles Curved Billiards** | Ellipse $(2,1)$ (`20,000` bounces), Poncelet $n=3,4$ (`50+50` starts), deformed oval (`5,000` bounces), finite-horizon 2-disk Sinai torus (`20,000` hits), Mather $S^1$ concavity (`600` $q$-gons) | All exact identities verified to `1e-13..1e-15`; Poncelet `50/50` closure & constant perimeter (`err <= 8.3e-14`); Sinai Riccati–Jacobian identity `err = 1.11e-14`, `0` cone violations, $\lambda_{\mathrm{Sinai}} = 0.96409151$ vs. ellipse $\lambda \to 0$. | `[P1a]`, `[C]` |
| **2. Local $2$-Adic & Prime-Affine Rigidity** | $2$-adic ruler-word Sinai chains ($k = 3..7$, `5` maps); prime-affine Schreier scattering $\mathcal{S}_p^{(q,d)}$ (`10` primes $p \in [11, 43]$, `6` maps) | Exact `5`-map $(q,d)$-conjugacy (`max_diff = 8.88e-16`); exact `3`-map $d$-invariance on $\mathcal{S}_p^{(q,d)}$ (`max_diff = 2.55e-15`) with `10/10` separation from `5x+1`, `7x+1`, and Abelian `3x+p`. | `[P1b]`, `[C]`, `[R]` |
| **3. 512-Bit Bulk Wavefront & Crystal Atlas** | `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows ($W = 48$, `0` overflows) | Carry-free $\mathbb{F}_2[t]$ locks exactly onto $\lambda = \ln(2+\sqrt{3}) = 1.316957896925$ (`err = 1.11e-15`), $B^+ = \sqrt{3}+1$ (`err = 1.78e-15`), $R_1 \equiv 1$ (`err = 5.55e-16`). Sturmian `3x+d` forbids `11` and `222` (`0` hits in `12,000` windows), separates all `6` non-`3x+d` controls by $\ge 144.26\sigma$, yet exhibits **100% bulk $d$-blindness** across all six `3x+d` maps (`max |Z| = 2.13` across `45` cells). | `[P2]`, `[C]`, `[R]` |
| **4. All-413 Primitive Cycle Billiard Atlas** | `413` primitive cycles across `8` disjoint strata $\times$ `8` observables (`O1..O8`) $\times$ `2` nulls ($\mathcal{P}(\mathbf{v}), \mathcal{G}(L,S)$) = `128` cells + pooled `3x+d ALL StratB` | `0` rotation errors (`6,017` shifts, `max_rel = 4.71e-14`), `0` cone errors, `1.78e-15` wavefront-monodromy error, `0` dense-Jacobi errors, `8/8` positive control (`|Z_pos|` up to `75.27\sigma`). **Result: `0/64` exceed `3.574` under $\mathcal{P}(\mathbf{v})$ (`max |Z| = 1.91`, `3x+d StratB <= 1.23`) and `0/64` under $\mathcal{G}(L,S)$ (`max |Z| = 2.41`, `3x+d StratB <= 0.79`).** | `[P3]`, `[C]`, `[R]` |

---

## 2. Exact Mathematical Theorems & Complete Self-Contained Proofs

### Theorem `[P1a]` — Exact Curved Billiard Laws (Joachimsthal, Cayley–Poncelet, Birkhoff Symplecticity, Sinai Wavefront Riccati–Jacobian Identity, and Mather Concavity)

1. **(Joachimsthal Confocal Caustic Integral `[P]`):** Let $E = \{(x,y)\in\mathbb{R}^2 : x^2/a^2 + y^2/b^2 = 1\}$ with $a > b > 0$, and let $(\mathbf{x}, \mathbf{v})$ be a boundary state with unit velocity $\|\mathbf{v}\| = 1$. Define
   $$\lambda(\mathbf{x}, \mathbf{v}) := a^2 v_y^2 + b^2 v_x^2 - (x v_y - y v_x)^2.$$
   Then $\lambda(\mathbf{x}, \mathbf{v}) \in [0, a^2]$ is strictly conserved along every free flight and across every specular reflection on $E$. Specifically, $\lambda \in (0, b^2)$ corresponds to tangency to the confocal ellipse $\frac{x^2}{a^2-\lambda} + \frac{y^2}{b^2-\lambda} = 1$, $\lambda = b^2$ passes through the foci $(\pm\sqrt{a^2-b^2}, 0)$, and $\lambda \in (b^2, a^2)$ corresponds to tangency to the confocal hyperbola $\frac{x^2}{a^2-\lambda} - \frac{y^2}{\lambda-b^2} = 1$.

   *Proof.* Along a free-flight segment $\mathbf{x}(t) = \mathbf{x} + t\mathbf{v}$, the velocity $\mathbf{v}$ is constant and the angular momentum $x(t)v_y - y(t)v_x = (x + t v_x)v_y - (y + t v_y)v_x = x v_y - y v_x$ is invariant; hence $\lambda(\mathbf{x}(t), \mathbf{v})$ is identically constant along every chord. At any boundary point $\mathbf{x} \in E$, applying Lagrange's identity to the vectors $(x/a, y/b)$ and $(v_x/a, v_y/b)$ and substituting $x^2/a^2 + y^2/b^2 = 1$ yields
   $$1 \cdot \left(\frac{v_x^2}{a^2} + \frac{v_y^2}{b^2}\right) - \left(\frac{x v_x}{a^2} + \frac{y v_y}{b^2}\right)^2 = \frac{(x v_y - y v_x)^2}{a^2 b^2}.$$
   Multiplying through by $a^2 b^2$ gives the exact boundary identity
   $$\lambda(\mathbf{x}, \mathbf{v}) = a^2 b^2 \left(\frac{x v_x}{a^2} + \frac{y v_y}{b^2}\right)^2 = a^2 b^2 \|\mathbf{g}(\mathbf{x})\|^2 (\mathbf{v} \cdot \hat{\mathbf{n}}(\mathbf{x}))^2,$$
   where $\mathbf{g}(\mathbf{x}) = (x/a^2, y/b^2)$ and $\hat{\mathbf{n}} = \mathbf{g}/\|\mathbf{g}\|$ is the outward unit normal. Specular reflection maps $\mathbf{v} \mapsto \mathbf{v}' = \mathbf{v} - 2(\mathbf{v}\cdot\hat{\mathbf{n}})\hat{\mathbf{n}}$, which negates $\mathbf{v}\cdot\hat{\mathbf{n}}$ and therefore leaves $(\mathbf{v}\cdot\hat{\mathbf{n}})^2$ — and hence $\lambda(\mathbf{x}, \mathbf{v})$ — identically invariant. Finally, the squared support function of the confocal conic $\frac{x^2}{a^2-\lambda} + \frac{y^2}{b^2-\lambda} = 1$ in normal direction $(-v_y, v_x)$ is $p^2 = (a^2-\lambda)v_y^2 + (b^2-\lambda)v_x^2 = a^2 v_y^2 + b^2 v_x^2 - \lambda$, matching $(x v_y - y v_x)^2$ identically. $\square$

2. **(Closed-Form Cayley–Poncelet Period-3 and Period-4 Confocal Caustics `[P]`):** Inside $E$, every ray tangent to the confocal ellipse with semi-axes $(a', b') = (\sqrt{a^2-\lambda}, \sqrt{b^2-\lambda})$ closes in period $3$ iff $\frac{a'}{a} + \frac{b'}{b} = 1$, uniquely giving
   $$\lambda_3 = \frac{3 a^2 b^2}{a^2 + b^2 + 2\sqrt{a^4 - a^2 b^2 + b^4}},$$
   and closes in period $4$ iff $\frac{a'^2}{a^2} + \frac{b'^2}{b^2} = 1$, uniquely giving
   $$\lambda_4 = \frac{a^2 b^2}{a^2 + b^2}, \qquad P_4 \equiv 4\sqrt{a^2 + b^2}.$$

   *Proof.* Setting $u = \sqrt{1 - \lambda/a^2}$ and $v = \sqrt{1 - \lambda/b^2}$ in $u + v = 1$, squaring $v = 1 - u$ yields $2u = 1 + \lambda(b^{-2} - a^{-2})$, and squaring once more gives the quadratic $(a^2 - b^2)^2\lambda^2 + 2a^2 b^2(a^2 + b^2)\lambda - 3a^4 b^4 = 0$ with discriminant $16 a^4 b^4 (a^4 - a^2 b^2 + b^4)$; rationalizing the unique positive root in $(0, b^2)$ yields $\lambda_3$. For period $4$, $(1 - \lambda/a^2) + (1 - \lambda/b^2) = 1$ gives $\lambda_4 = a^2 b^2/(a^2 + b^2)$. By Poncelet's Porism and Birkhoff–Poritsky perimeter constancy along a confocal family, all period-$4$ orbits share the perimeter of the inscribed rhombus $(a,0)\to(0,b)\to(-a,0)\to(0,-b)\to(a,0)$, which has caustic parameter $\lambda = a^2 b^2/(a^2+b^2) = \lambda_4$ and perimeter $4\sqrt{a^2 + b^2}$. $\square$

3. **(Exact Birkhoff Symplectic Jacobian `[P]`):** In canonical boundary coordinates $(s, u = \cos\theta)$ (arclength $s$, outgoing angle $\theta \in (0, \pi)$ with forward tangent, curvature $\kappa$, chord length $\tau$), the differential $DT$ of the reflection map satisfies
   $$DT = \begin{pmatrix} \frac{\tau\kappa - \sin\theta}{\sin\theta'} & -\frac{\tau}{\sin\theta\sin\theta'} \\ -(\tau\kappa\kappa' - \kappa\sin\theta' - \kappa'\sin\theta) & \frac{\tau\kappa' - \sin\theta'}{\sin\theta} \end{pmatrix}, \qquad \det(DT) = \frac{(\tau\kappa-\sin\theta)(\tau\kappa'-\sin\theta') - \tau(\tau\kappa\kappa'-\kappa\sin\theta'-\kappa'\sin\theta)}{\sin\theta\sin\theta'} \equiv 1.$$
   *Proof.* Direct algebraic cancellation of the $\tau^2\kappa\kappa'$, $\tau\kappa\sin\theta'$, and $\tau\kappa'\sin\theta$ terms in the numerator leaves $\sin\theta\sin\theta'$, giving $\det(DT) \equiv 1$. $\square$

4. **(Exact Sinai Wavefront Riccati–Jacobian Identity `[P]`):** In a dispersing billiard with strictly convex scatterers ($\kappa_n > 0$) and incidence angles $\varphi_n \in (-\pi/2, \pi/2)$ ($\cos\varphi_n > 0$), the differential of flight $\tau_n$ followed by reflection at $\kappa_n$ in normal wavefront coordinates $(d\xi, d\alpha)$ is $D\Phi_n = R_n F_n = -\begin{pmatrix} 1 & \tau_n \\ 2\kappa_n/\cos\varphi_n & 1 + 2\kappa_n\tau_n/\cos\varphi_n \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. Tracking post-reflection wavefront curvature $B_n^+ = d\alpha_n^+/d\xi_n^+$ via
   $$B_n^- = \frac{B_n^+}{1 + \tau_n B_n^+}, \qquad B_{n+1}^+ = B_n^- + \frac{2\kappa_n}{\cos\varphi_n}$$
   strictly preserves the positive cone $B_n^\pm > 0$ and satisfies the exact finite-$N$ identity for unit tangent vector $\mathbf{u}_0 = (1, B_0^+)^T/\sqrt{1+(B_0^+)^2}$:
   $$\sum_{n=0}^{N-1} \ln(1 + \tau_n B_n^+) + \frac{1}{2}\ln\frac{1 + (B_N^+)^2}{1 + (B_0^+)^2} \equiv \sum_{n=0}^{N-1} \ln\|D\Phi_n \mathbf{u}_n\|.$$

   *Proof.* Setting $(d\xi_0, d\alpha_0)^T = (1, B_0^+)^T$, induction gives $(d\xi_n, d\alpha_n)^T = d\xi_n (1, B_n^+)^T$ with $|d\xi_{n+1}| = (1 + \tau_n B_n^+)|d\xi_n|$. Since $\|(d\xi_N, d\alpha_N)\| = |d\xi_N|\sqrt{1+(B_N^+)^2}$ and $\prod_{n=0}^{N-1}\|D\Phi_n \mathbf{u}_n\| = \|(d\xi_N, d\alpha_N)\|/\|(d\xi_0, d\alpha_0)\|$, taking logarithms produces the exact identity at every finite $N$. Positivity of $\tau_n, \kappa_n, \cos\varphi_n$ guarantees $B_n^\pm > 0$ for all $n \ge 0$. $\square$

5. **(Birkhoff–Mather $S^1$ Concave Perimeter Bound `[P]`):** For any inscribed $q$-gon on $S^1$ with positive angular gaps $\Delta\theta_0, \dots, \Delta\theta_{q-1} \in (0, 2\pi)$ summing to $2\pi p$ ($1 \le p < q$),
   $$P(\Delta\boldsymbol{\theta}) = \sum_{j=0}^{q-1} 2\sin\left(\frac{\Delta\theta_j}{2}\right) \le 2q\sin\left(\frac{\pi p}{q}\right),$$
   with equality iff $\Delta\theta_j \equiv 2\pi p/q$, establishing the exact Mather minimal-action function $\beta(p/q) = -P_{\max}(p/q)/q = -2\sin(\pi p/q)$.

   *Proof.* The function $f(x) = \sin(x)$ is strictly concave on $(0, \pi)$ ($f''(x) = -\sin x < 0$). Jensen's inequality applied to $x_j = \Delta\theta_j/2 \in (0, \pi)$ with mean $\bar{x} = \pi p/q$ yields $\frac{1}{q}\sum f(x_j) \le f(\bar{x})$ with equality iff all $x_j = \bar{x}$. $\square$

---

### Theorem `[P1b]` — $2$-Adic Ruler-Word Billiard Universal $(q, d)$-Conjugacy & Prime-Affine Scattering $d$-Invariance

1. **($2$-Adic Ruler-Word Universal $(q,d)$-Conjugacy `[P]`):** For any odd $q, d \in \mathbb{Z}$ and any precision $k \ge 1$, the length-$2^{k-1}$ capped valuation word $r_k^{(q,d)}(j) := \min(v_2(q(2j+1) + d), k)$ ($0 \le j < 2^{k-1}$) is an exact cyclic shift of the universal ruler word $r_k^*(t) := \min(1 + v_2(t), k)$. Consequently, every cyclic-shift-invariant Sinai wavefront monodromy invariant ($\lambda_{\mathrm{Sinai}}, \overline{B^{*+}}$) and Birkhoff polygon perimeter ratio ($R_1, R_2$) built from $r_k^{(q,d)}$ is **identically equal across all odd $(q, d)$**.

   *Proof.* Because $q$ is odd and $q + d$ is even, there is a unique index $j_0 \in \{0, \dots, 2^{k-1}-1\}$ solving $q(2j_0 + 1) + d \equiv 0 \pmod{2^k}$, namely $j_0 \equiv -q^{-1}\frac{q+d}{2} \pmod{2^{k-1}}$. For every $j$,
   $$q(2j + 1) + d \equiv 2q(j - j_0) \pmod{2^k}.$$
   Since $\gcd(q, 2) = 1$, $v_2(2q(j - j_0)) = 1 + v_2(j - j_0)$, so $r_k^{(q,d)}(j) = r_k^*((j - j_0) \bmod 2^{k-1})$. Cyclic shifting conjugates the periodic monodromy product $M_{\mathrm{cyc}} = \prod_j M_j$ by a prefix matrix, preserving its trace, top eigenvalue $\mu_{\max}$, periodic wavefront multiset $\{B_j^{*+}\}$, and circular chord sums identically. $\square$

2. **(Prime-Affine Schreier Billiard $d$-Invariance `[P]`):** For any odd prime $p$ with $p \nmid q$ and $p \nmid d$, let $\mathcal{S}_p^{(q,d)}(4)$ be the $4$-regular Schreier multigraph on $\mathbb{Z}/p\mathbb{Z}$ generated by $T_0^{\pm 1}$ ($T_0(x) = 2^{-1} x \bmod p$, optical length $\tau_0 = 1$) and $T_1^{\pm 1}$ ($T_1(x) = 2^{-1}(qx + d) \bmod p$, optical length $\tau_1 = 2$). Then the scaling bijection $\psi_d(x) = dx \bmod p$ is a color-preserving graph isomorphism $\mathcal{S}_p^{(q,1)}(4) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(4)$. Hence both the optical scattering transfer spectral gap $\Delta\lambda_{\mathrm{opt}}(A_{\mathrm{opt}})$ and the $T_1$-orbit Sinai wavefront Lyapunov exponent $\bar{\lambda}_{\mathrm{Sinai}}$ (with canonical flight length $\tau(x) = 1 + \mathrm{dist}_{\mathcal{S}_p}(T_0^2(x), T_1^2(x))$) are **identically invariant for all $d$ with $p \nmid d$**. Conversely, for the Abelian control $d \equiv 0 \pmod p$ (`3x+p`), $0$ becomes an isolated fixed point of both $T_0$ and $T_1$, forcing $\ge 2$ connected components and $\Delta\lambda_{\mathrm{opt}} \equiv 0$.

   *Proof.* For every $x \in \mathbb{Z}/p\mathbb{Z}$, $\psi_d(T_0^{(q,1)}(x)) = d(2^{-1} x) = 2^{-1}(dx) = T_0^{(q,d)}(\psi_d(x))$ and $\psi_d(T_1^{(q,1)}(x)) = d\cdot 2^{-1}(qx + 1) = 2^{-1}(q(dx) + d) = T_1^{(q,d)}(\psi_d(x))$. Since $p \nmid d$, $\psi_d$ is a bijection commuting with both generators and their inverses, so it conjugates $A_{\mathrm{opt}}$ by a permutation matrix and preserves all graph distances and $T_1$-cycle lengths identically. When $d \equiv 0 \pmod p$, $T_0(0) = T_1(0) = 0$ isolates $\{0\}$ from $(\mathbb{Z}/p\mathbb{Z})^\times$, so the Perron eigenvalue $2(e^{-1}+e^{-2})$ has multiplicity $\ge 2$ and $\Delta\lambda_{\mathrm{opt}} = \lambda_1 - \lambda_2 = 0$. $\square$

---

### Theorem `[P2]` — Exact $\mathbb{F}_2[t]$ Dispersing Crystal & Sturmian Anti-Clumping Separation

1. **($\mathbb{F}_2[t]$ Exact Dispersing Crystal `[P]`):** On carry-free polynomial Collatz over $\mathbb{F}_2[t]$ ($y = (t+1)x + 1$ followed by removing trailing $t$-factors), every odd polynomial of degree $D \ge 1$ satisfies $c_j := \deg((t+1)x + 1) - \deg(x) \equiv 1$. Consequently, the Channel-B normal-incidence Sinai dispersing matrix is the constant unimodular matrix
   $$M(1) = \begin{pmatrix} 3 & 1 \\ 2 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_{>0}),$$
   with exact eigenvalues $\mu_\pm = 2 \pm \sqrt{3}$, exact Sinai Lyapunov exponent
   $$\lambda_{\mathrm{Sinai}}(\mathbb{F}_2[t]) = \ln(2 + \sqrt{3}) = \operatorname{arccosh}(2) = 1.3169578969248166\dots,$$
   exact Riccati fixed-point wavefront curvatures $B^- = \sqrt{3} - 1$, $B^+ = \sqrt{3} + 1$, identically zero wavefront dispersion $\mathrm{std}(B^+) \equiv 0$, and exact Birkhoff polygon perimeter saturation $R_1(\mathbf{1}) = R_2(\mathbf{1}) \equiv 1$.

   *Proof.* In $\mathbb{F}_2[t]$, there are no carries between degree terms, so adding $t x + x + 1$ to a degree-$D$ polynomial ($D \ge 1$) leaves leading term $t^{D+1}$, giving $c_j \equiv 1$. For $M(1) = \begin{pmatrix} 3 & 1 \\ 2 & 1 \end{pmatrix}$, $\det M(1) = 1$ and $\mathrm{tr}\,M(1) = 4$, giving characteristic polynomial $\mu^2 - 4\mu + 1 = 0 \implies \mu_{\max} = 2 + \sqrt{3}$. The Riccati fixed-point equation $B^- = (B^- + 2)/(1 + B^- + 2)$ becomes $(B^-)^2 + 2B^- - 2 = 0$, whose unique positive root is $B^- = \sqrt{3} - 1$, giving $B^+ = B^- + 2 = \sqrt{3} + 1$ and $1 + B^+ = 2 + \sqrt{3}$. Constant $c_j \equiv 1$ places vertices at regular spacing $2\pi/W$ on $S^1$, achieving equality in Theorem `[P1a](5)`. $\square$

2. **(Sturmian Word Restrictions & Anti-Clumping Trace Boost `[P]`):** On high-altitude `3x+d` trajectories ($x \gg |d|$), the MSB bit-length jump $c_j = b(3x_j + d) - b(x_j) \in \{1, 2\}$ is the Sturmian coding of the irrational circle rotation $u \mapsto (u + \alpha_3) \bmod 1$ ($\alpha_3 = \log_2 3 - 1 \approx 0.5849625$) on the partition $[0, 1-\alpha_3) \cup [1-\alpha_3, 1)$, which strictly forbids both `11` and `222`. Moreover, because $M(1)$ and $M(2)$ do not commute and satisfy
   $$\mathrm{tr}\bigl((M(1)M(2))^2\bigr) = 482 > 478 = \mathrm{tr}\bigl(M(1)^2 M(2)^2\bigr),$$
   Sturmian anti-clumping strictly increases the Sinai wavefront Lyapunov exponent $\lambda_{\mathrm{Sinai}}$ and 2-step Birkhoff regularity $R_2$ while strictly decreasing wavefront dispersion $\mathrm{std}(B^+)$ relative to `IID-Carry(a3)` at the identical first-order density $P(c=2) = \alpha_3$.

   *Proof.* Since $1 - \alpha_3 = 2 - \log_2 3 \approx 0.41504 < \alpha_3$, rotating any $u \in [0, 1-\alpha_3)$ by $\alpha_3$ lands in $[\alpha_3, 1) \subset [1-\alpha_3, 1)$, forbidding `11`. Similarly, if $c_0 = c_1 = 2$ then $u_0 \in [2 - 2\alpha_3, 1)$ and $u_2 = u_0 + 2\alpha_3 - 2 \in [0, 2\alpha_3 - 1) \subset [0, 1 - \alpha_3)$ (since $2\alpha_3 - 1 \approx 0.16993 < 0.41504$), forcing $c_2 = 1$ and forbidding `222`. Direct matrix multiplication gives $M(1)M(2) = \begin{pmatrix}17&7\\12&5\end{pmatrix}$ ($\mathrm{tr} = 22 \implies \mathrm{tr}((M(1)M(2))^2) = 22^2 - 2 = 482$), while $M(1)^2 = \begin{pmatrix}11&4\\8&3\end{pmatrix}$ and $M(2)^2 = \begin{pmatrix}29&12\\12&5\end{pmatrix}$ give $\mathrm{tr}(M(1)^2 M(2)^2) = 319 + 48 + 96 + 15 = 478 < 482$. $\square$

---

### Theorem `[P3]` — Periodic Sinai Wavefront Uniqueness, Cyclic Conjugacy, Birkhoff–Mather Hessian Structure & Negative-$d$ `3x+d` StratA Impossibility

1. **(Unique Positive Periodic Sinai Wavefront & Exact Cyclic Monodromy Identity `[P]`):** For any periodic sequence of positive flights $\tau_j > 0$ and curvatures $\kappa_j > 0$ ($j = 0, \dots, L-1$), let $M_j = \begin{pmatrix} 1 + 2\kappa_j\tau_j & \tau_j \\ 2\kappa_j & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R}_{>0})$ and $M_{\mathrm{cyc}} = M_{L-1}\cdots M_0 = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. Then:
   - $M_{\mathrm{cyc}}$ is strictly hyperbolic ($\mathrm{tr}\,M_{\mathrm{cyc}} = A + D > 2$),
   - the cyclic Riccati map possesses a **unique strictly positive periodic wavefront** $\{B_j^{*-} > 0, B_j^{*+} = B_j^{*-} + 2\kappa_j > 0\}$, with
     $$B_0^{*-} = \frac{-(A - D) + \sqrt{(A + D)^2 - 4}}{2B} > 0,$$
   - the wavefront Lyapunov sum obeys the exact monodromy identity
     $$\frac{1}{L}\sum_{j=0}^{L-1} \ln(1 + \tau_j B_j^{*+}) \equiv \frac{1}{L}\operatorname{arccosh}\!\left(\frac{\mathrm{tr}\,M_{\mathrm{cyc}}}{2}\right),$$
   - every cyclic shift $R_s$ conjugates $M_{\mathrm{cyc}}$, preserving $\lambda_{\mathrm{Sinai}}$ and the cyclic multiset $\{B_j^{*+}\}$ identically.

   *Proof.* Every $M_j$ has strictly positive entries with diagonal entries $\ge 1$ and $M_{j,11} > 1$, so $A, B, C, D > 0$, $AD - BC = 1$, and $A + D > 2$. The fixed-point equation $B_0 = (C + D B_0)/(A + B B_0)$ reduces to $B B_0^2 + (A - D)B_0 - C = 0$; since $B, C > 0$, the product of roots $-C/B < 0$, yielding a unique positive root $B_0^{*-} > 0$. Using $(A-D)^2 + 4BC = (A+D)^2 - 4$, the associated eigenvector $\binom{1}{B_0^{*-}}$ has eigenvalue $\mu_{\max} = A + B B_0^{*-} = \frac{1}{2}(A + D + \sqrt{(A+D)^2 - 4}) = e^{\operatorname{arccosh}((A+D)/2)}$. Propagating $\binom{1}{B_0^{*-}}$ step-by-step multiplies the first component by $1 + \tau_j B_j^{*+}$ at step $j$ and returns to $\mu_{\max}\binom{1}{B_0^{*-}}$, proving $\prod_{j=0}^{L-1}(1 + \tau_j B_j^{*+}) = \mu_{\max}$. Cyclic shift $R_s$ replaces $M_{\mathrm{cyc}}$ by $U M_{\mathrm{cyc}} U^{-1}$, leaving $\mathrm{tr}\,M_{\mathrm{cyc}}$ and $\{B_j^{*+}\}$ invariant. $\square$

2. **(Birkhoff–Mather Polygon Perimeter Hessian & Kirchhoff Arrangement Dichotomy `[P]`):** On $S^1$ with vertices $\theta_j = \frac{2\pi}{S}\sum_{i<j} v_i$, the negative Hessian $-H_{\mathrm{perim}}^{(1)}$ of the $1$-step Birkhoff perimeter $P_1(\boldsymbol{\theta}) = \sum_{j=0}^{L-1} 2\sin\frac{\theta_{j+1}-\theta_j}{2}$ is the exact cyclic weighted graph Laplacian $L_w$ with strictly positive edge weights $w_j^{(1)} = \frac{1}{2}\sin(\pi v_j / S)$ and single zero mode $\mathbf{1}$. By Kirchhoff's Matrix-Tree Theorem, its reduced determinant $\det'(L_w) = L \sum_{k=0}^{L-1}\prod_{j\neq k} w_j^{(1)}$ depends **solely on the multiset** $\{v_j\}$ (arrangement-blind!). In contrast:
   - the **spectral gap** `O6` $= \lambda_{\max}(L_w)/\lambda_{\min,>0}(L_w)$ IS strictly arrangement-sensitive and cyclic-invariant, and
   - the **$(1+2)$-step Birkhoff–Mather action Hessian** $-H_{\mathrm{perim}}^{(1+2)}$ (adding 2-step chords with weights $w_j^{(2)} = \frac{1}{2}\sin(\pi(v_j + v_{j+1})/S)$) has a strictly arrangement-sensitive, cyclic-invariant reduced log-determinant `O7` $= \frac{1}{L}\ln\det'(-H_{\mathrm{perim}}^{(1+2)})$, computable in exact $O(L)$ flops via Kirchhoff's cofactor identity $\det'(L^{(1+2)}) = L\cdot\det(L^{(1+2)}_{[0..L-2,0..L-2]})$ and Schur complement against the pure pentadiagonal SPD submatrix $P = L^{(1+2)}_{[1..L-2,1..L-2]}$.

   *Proof.* Differentiating $P_1(\boldsymbol{\theta})$ twice gives $-\partial^2 P_1/\partial\theta_j^2 = w_{j-1}^{(1)} + w_j^{(1)}$ and $-\partial^2 P_1/\partial\theta_j\partial\theta_{j+1} = -w_j^{(1)}$, which is the cycle Laplacian $L_w$. On a cycle graph $C_L$, every spanning tree deletes a single edge $k$, so $\det'(L_w) = L\sum_k \prod_{j\neq k} w_j^{(1)}$ is symmetric in $(w_0^{(1)}, \dots, w_{L-1}^{(1)})$. For $L \ge 4$ with $(w_0,\dots,w_3) = (1,1,2,2)$ vs. $(1,2,1,2)$, $\mathrm{tr}(L_w^2) = 58 \neq 56$, proving individual eigenvalues (and `O6`) are arrangement-sensitive. Adding $2$-step chords $w_j^{(2)}$ couples adjacent sums $v_j + v_{j+1}$ and creates a $2$-circulant graph whose spanning-tree polynomial depends non-trivially on cyclic ordering; deleting vertex $L-1$ and applying Schur complement to vertex $0$ leaves the strictly positive-definite pure pentadiagonal Dirichlet sub-Laplacian $P$, giving exact $O(L)$ evaluation via banded Cholesky $P = R^T R$. $\square$

3. **(Impossibility of Negative-$d$ `3x+d` StratA Cycles `[P]`):** Every positive primitive cycle of $T_{3,-|d|}(x) = (3x - |d|)/2^{v_2(3x-|d|)}$ ($|d| \ge 1$) satisfies $x_{\min} \ge |d|$ (`0` StratA cycles).

   *Proof.* At the cycle minimum $x_{\min} > 0$, positivity requires $3x_{\min} - |d| > 0$ and minimality requires $x_{\min} \le T_{3,-|d|}(x_{\min}) \le (3x_{\min} - |d|)/2$. Multiplying by $2$ gives $2x_{\min} \le 3x_{\min} - |d| \iff x_{\min} \ge |d|$. $\square$

---

## 3. Computational Verification (`[C]`)

All three standalone strict-C11 instruments compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and execute under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`.

| Instrument | Wall Time | Exit | Self-Audit Errors |
| :--- | :---: | :---: | :---: |
| `inst1_billiard_caustic.c` (Birkhoff/Poncelet/Sinai & Rigidity) | `79 ms` | `0` | `0` |
| `inst2_bulk_billiard.c` (512-bit Bulk Wavefront & Crystal) | `177 ms` | `0` | `0` |
| `inst3_cycle_billiard.c` (All-413 Cycle Monodromy & Hessian) | `6686 ms` | `0` | `0` |
| **Total `replay.sh` (including compilation)** | **`7939 ms`** | **`0`** | **`0`** |

### 3.1 Instrument 1: First-Principles Curved Billiards & Local Rigidity (`[C]`)

#### A. Continuous Curved Billiard Verification (`[P1a]`)
- **Integrable Ellipse $(a, b) = (2.0, 1.0)$ (`20,000` total bounces):**
  - Elliptical caustic ($\lambda_0 = 0.5$): $\lambda_{\mathrm{Lyap}}(10^4) = 9.347 \times 10^{-4} \to 0$.
  - Hyperbolic caustic ($\lambda_0 = 2.0$): $\lambda_{\mathrm{Lyap}}(10^4) = 6.485 \times 10^{-4} \to 0$.
  - Exact Joachimsthal conservation: $\max|\lambda_n - \lambda_0| = 1.035 \times 10^{-13}$.
  - Exact symplectic preservation: $\max|\det(DT) - 1| = 3.553 \times 10^{-15}$; finite-difference Jacobian cross-check: $\max\text{err} = 9.682 \times 10^{-9}$.
- **Poncelet Porism (`50/50` arbitrary boundary starts each):**
  - Period $3$: $\lambda_3 = 0.982712244857$, constant perimeter $P_3 = 8.530841645649$, $\max\text{closure\_err} = 8.317 \times 10^{-14}$, $\max\text{perim\_spread} = 4.619 \times 10^{-14}$.
  - Period $4$: $\lambda_4 = 0.800000000000$, constant perimeter $P_4 = 8.944271909999$, $\max\text{closure\_err} = 3.037 \times 10^{-14}$, $\max\text{perim\_spread} = 1.243 \times 10^{-14}$, exact analytic $4\sqrt{a^2+b^2}$ error $= 0.000 \times 10^0$.
- **Non-Integrable Deformed Birkhoff Oval ($r(\phi) = 1 + 0.22\cos 2\phi + 0.09\cos 3\phi$, $\min\kappa = -1.0585$, `5,000` bounces):** Strongly chaotic $\lambda_{\mathrm{Lyap}} = 0.727341 \gg 0$ with exact symplectic $\max|\det(DT)-1| = 1.066 \times 10^{-14}$.
- **Finite-Horizon 2-Disk Sinai Periodic Lorentz Gas on $\mathbb{T}^2$ ($R_1 = 0.36, R_2 = 0.34$, `20,000` hits):** $\tau_{\max} = 1.8023$, $\lambda_{\mathrm{Sinai}} = 0.96409151$, `0` cone violations, `0` missed hits, $\max|\det(D\Phi)-1| = 1.421 \times 10^{-14}$, exact finite-$N$ Riccati–Jacobian identity error $= 1.110 \times 10^{-14}$, independent orthogonal-vector asymptotic agreement $= 6.831 \times 10^{-5}$.
- **Birkhoff–Mather $S^1$ Concavity (`600` random $q$-gons, $q \in \{3,4,5,6,8,12\}$):** $\max(P/P_{\max}) = 0.999909 \le 1$, `0` violations.

#### B. $2$-Adic Ruler-Word Sinai Billiard Universal $(q,d)$-Conjugacy (`[P1b]`)

| $k$ | $M = 2^{k-1}$ | $\lambda_{\mathrm{Sinai}}(\text{3x+1})$ | $\overline{B^{*+}}$ | $R_1^{\mathrm{Birk}}$ | $R_2^{\mathrm{Birk}}$ | `max_5map_diff` | `max_mono_err` |
| :-: | :-: | :---: | :---: | :---: | :---: | :---: | :---: |
| 3 | 4 | `1.6223006554` | `2.5307553345` | `0.9279103746` | `0.9749279122` | `0.000e+00` | `2.220e-16` |
| 4 | 8 | `1.6519293361` | `2.5214454865` | `0.9720992195` | `0.9845545284` | `2.220e-16` | `6.661e-16` |
| 5 | 16 | `1.6638963888` | `2.5185155252` | `0.9908630679` | `0.9938810131` | `4.441e-16` | `2.220e-16` |
| 6 | 32 | `1.6689162768` | `2.5175084757` | `0.9972907723` | `0.9980033809` | `8.882e-16` | `4.441e-16` |
| 7 | 64 | `1.6710782805` | `2.5171410562` | `0.9992449815` | `0.9994137653` | `6.661e-16` | `2.220e-16` |

All five maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) agree identically across $k = 3..7$ (`max_5map_diff = 8.882e-16`, `max_mono_err = 6.661e-16`). Notice $\lambda_{\mathrm{Sinai}}$ converges smoothly to $\approx 1.671$, matching the 512-bit bulk stationary `Geom(1/2)` Sinai Lyapunov exponent in Instrument 2.

#### C. Prime-Affine Billiard Scattering on $\mathcal{S}_p^{(q,d)}(4)$ (`[P1b]`)

| $p$ | $\Delta\lambda_{\mathrm{opt}}(\text{3x+1})$ | `3map_diff` | $\bar{\lambda}_{\mathrm{Sinai}}(\text{3x+1})$ | `3map_diff` | $\Delta\lambda_{\mathrm{opt}}(\text{5x+1})$ | $\Delta\lambda_{\mathrm{opt}}(\text{7x+1})$ | $\Delta\lambda_{\mathrm{opt}}(\text{3x+p})$ | Comp(`3x+p`) |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :-: |
| 11 | `0.23609400` | `8.882e-16` | `1.97769693` | `0.000e+00` | `0.23609400` | `0.19541789` | `0.00000000` | 2 |
| 13 | `0.19522605` | `4.441e-16` | `1.96903557` | `0.000e+00` | `0.16701677` | `0.21904344` | `0.00000000` | 2 |
| 17 | `0.17632440` | `7.772e-16` | `2.03585518` | `0.000e+00` | `0.18664985` | `0.17632440` | `0.00000000` | 2 |
| 19 | `0.15866834` | `4.441e-16` | `2.05957653` | `0.000e+00` | `0.18201919` | `0.16552813` | `0.00000000` | 2 |
| 23 | `0.18344429` | `7.772e-16` | `1.97990284` | `4.441e-16` | `0.16893295` | `0.14639942` | `0.00000000` | 3 |
| 29 | `0.16556673` | `2.554e-15` | `2.14975119` | `0.000e+00` | `0.14686307` | `0.14816473` | `0.00000000` | 2 |
| 31 | `0.12643215` | `2.220e-15` | `2.15600444` | `0.000e+00` | `0.14033434` | `0.14033434` | `0.00000000` | 2 |
| 37 | `0.14670059` | `8.882e-16` | `2.20599656` | `0.000e+00` | `0.13807443` | `0.15722732` | `0.00000000` | 2 |
| 41 | `0.15103990` | `1.332e-15` | `2.20742172` | `0.000e+00` | `0.14023219` | `0.16570246` | `0.00000000` | 2 |
| 43 | `0.14128445` | `1.554e-15` | `2.22536469` | `4.441e-16` | `0.13911144` | `0.15233805` | `0.00000000` | 2 |

Exact $3$-map $d$-invariance (`3x+1 == 3x-1 == 3x+5`) holds across all `10` primes (`max_diff = 2.554e-15`), while `5x+1`, `7x+1`, and Abelian `3x+p` separate on `10/10` primes. (Remarkably, at $p=11$ where $3\cdot 5 \equiv 2^2 \pmod{11}$ and $p=17$ where $3\cdot 7 \equiv 2^2 \pmod{17}$, the undirected optical spectral gaps coincide by generator inversion $T_1^{(q')} \sim (T_1^{(3)})^{-1}$, while the directed $T_1$-orbit Sinai wavefront invariant $\bar{\lambda}_{\mathrm{Sinai}}$ still cleanly distinguishes them.)

---

### 3.2 Instrument 2: 512-Bit Bulk Sinai Wavefront & Birkhoff Caustic Atlas (`[C]`)

Twelve ensembles are evaluated across `N_win = 2,000` independent Benford-stationary 512-bit windows of length $W = 48$ after a 16-step burn-in (`0` overflows, `0` cone errors, `0` Birkhoff–Jensen violations, `max_mono_err = 8.882e-16`). The synthetic controls are: `SyncVM3(0.25)` (stationary Markov chains with exact `Geom(1/2)` valuations and Bernoulli($\alpha_3$) carries, each with lag-1 persistence $\rho = 0.25$), `Geom(1/2)` (IID geometric valuations and Bernoulli($1/2$) carries), and `IID-Carry(a3)` (IID geometric valuations and IID Bernoulli($\alpha_3$) carries matching the exact Benford carry density of `3x+d`).

#### Channel A & Channel B Ensemble Means

| Ensemble | `A1_lamSin` | `A2_stdBp` | `A3_angSin` | `A4_R1Birk` | `A5_LazMin` | `B1_lamSin` | `B2_stdBp` | `B3_R1Birk` | `B4_R2Birk` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `1.670407` | `0.201648` | `1.927512` | `0.998532` | `0.032975` | `1.581741` | `0.141746` | `0.999801` | `0.999871` |
| `3x-1` | `1.669982` | `0.201584` | `1.926756` | `0.998499` | `0.032965` | `1.581663` | `0.141754` | `0.999800` | `0.999872` |
| `3x+5` | `1.669623` | `0.201804` | `1.926820` | `0.998508` | `0.032988` | `1.581709` | `0.141749` | `0.999801` | `0.999871` |
| `3x-5` | `1.667287` | `0.201373` | `1.922582` | `0.998507` | `0.033129` | `1.581659` | `0.141754` | `0.999800` | `0.999872` |
| `3x+7` | `1.668432` | `0.201530` | `1.924028` | `0.998508` | `0.033059` | `1.581613` | `0.141759` | `0.999800` | `0.999872` |
| `3x+11` | `1.667822` | `0.201232` | `1.922662` | `0.998506` | `0.033100` | `1.581573` | `0.141763` | `0.999800` | `0.999872` |
| `5x+1` | `1.668611` | `0.201414` | `1.924797` | `0.998505` | `0.033060` | `1.860168` | `0.055853` | `0.999909` | `0.999908` |
| `7x+1` | `1.667232` | `0.201002` | `1.920435` | `0.998513` | `0.033154` | `2.005855` | `0.046947` | `0.999961` | `0.999935` |
| `F_2[t]` | `1.666862` | `0.201073` | `1.920758` | `0.998520` | `0.033173` | `1.316958` | `0.000000` | `1.000000` | `1.000000` |
| `SyncVM3(0.25)` | `1.669162` | `0.201892` | `1.925304` | `0.998566` | `0.033193` | `1.579213` | `0.147170` | `0.999802` | `0.999513` |
| `Geom(1/2)` | `1.668543` | `0.201175` | `1.923253` | `0.998527` | `0.033102` | `1.542542` | `0.149023` | `0.999764` | `0.999540` |
| `IID-Carry(a3)` | `1.670456` | `0.201575` | `1.927312` | `0.998515` | `0.032958` | `1.580364` | `0.146017` | `0.999802` | `0.999606` |

#### Welch $Z$-Scores vs. `3x+1`

| Ensemble | `A1_Z` | `A2_Z` | `A3_Z` | `A4_Z` | `A5_Z` | `B1_Z` | `B2_Z` | `B3_Z` | `B4_Z` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `-0.23` | `-0.19` | `-0.22` | `-1.45` | `-0.09` | `-0.95` | `+0.95` | `-0.95` | `+0.95` |
| `3x+5` | `-0.42` | `+0.47` | `-0.20` | `-1.11` | `+0.13` | `-0.39` | `+0.39` | `-0.39` | `+0.39` |
| `3x-5` | `-1.67` | `-0.81` | `-1.42` | `-1.15` | `+1.44` | `-1.01` | `+1.01` | `-1.01` | `+1.01` |
| `3x+7` | `-1.07` | `-0.35` | `-1.02` | `-1.14` | `+0.79` | `-1.59` | `+1.59` | `-1.59` | `+1.59` |
| `3x+11` | `-1.39` | `-1.22` | `-1.40` | `-1.22` | `+1.17` | `-2.12` | `+2.12` | `-2.13` | `+2.13` |
| `5x+1` | `-0.95` | `-0.69` | `-0.77` | `-1.27` | `+0.79` | `+3047.97` | `-7307.24` | `+1665.36` | `+204.81` |
| `7x+1` | `-1.72` | `-1.93` | `-2.07` | `-0.86` | `+1.70` | `+5018.69` | `-4752.87` | `+2141.72` | `+392.80` |
| `F_2[t]` | `-1.89` | `-1.71` | `-1.95` | `-0.56` | `+1.86` | `-4504.98` | `-23855.20` | `+3106.68` | `+1070.91` |
| `SyncVM3(0.25)` | `-0.57` | `+0.62` | `-0.55` | `+1.48` | `+1.78` | `-2.85` | `+37.69` | `+1.50` | `-144.26` |
| `Geom(1/2)` | `-0.99` | `-1.38` | `-1.22` | `-0.24` | `+1.18` | `-55.35` | `+124.61` | `-55.23` | `-174.68` |
| `IID-Carry(a3)` | `+0.03` | `-0.22` | `-0.06` | `-0.82` | `-0.16` | `-1.95` | `+39.46` | `+1.72` | `-146.54` |

**Exact `[P2]` Verification:**
- On `F_2[t]` across all `2,000` windows: $|\lambda - \ln(2+\sqrt{3})| \le 1.110 \times 10^{-15}$, $|\overline{B^+} - (\sqrt{3}+1)| \le 1.776 \times 10^{-15}$, $\mathrm{std}(B^+) = 0.000$, $|R_1 - 1| \le 5.551 \times 10^{-16}$.
- Across all `12,000` high-altitude `3x+d` windows: `0` occurrences of `11` and `0` occurrences of `222`.
- Notice the exact Sturmian Balance phenomenon on Channel B: for $W = 48$, every Sturmian window has `count_2` $\in \{28, 29\}$ (since $48\alpha_3 = 28.0782$), making `B1..B4` collinear across `3x+d` windows (hence identical $|Z|$ magnitudes across `B1..B4` for each `3x+d` map).
- **Bulk $d$-blindness certified (`[R]`):** Across all `45` cells comparing `3x-1, 3x+5, 3x-5, 3x+7, 3x+11` against `3x+1`, $\max|Z| = 2.13$, while every non-`3x+d` control is separated by $\ge 144.26\sigma$.

---

### 3.3 Instrument 3: All-413 Real Primitive Cycle Billiard Atlas (`[C]`)

#### A. Canonical Census & Exact Self-Audits
Exhaustive primitive cycle discovery across $q \in \{3, 5, 7\}$, odd $|d| \le 199$ ($\gcd(q, |d|) = 1$), $x_{\min} \le 200{,}000$, $L \ge 5$ (peak bound $10^{12}$, capturing the high-peak $q=5, d=-39, x_{\min}=2029, L=115$ cycle with peak $4.38 \times 10^{11}$) recovers **exactly `413` primitive cycles** (`max_L = 167`, `max_S = 393`, `6,017` non-trivial cyclic shifts, and **`0` negative-$d$ `3x+d` StratA cycles**, confirming Theorem `[P3](3)`):

- `S1: 3x+d (d>0) StratA` ($n = 92$), `S2: 3x+d (d>0) StratB` ($n = 41$), `S3: 3x+d (d<0) StratB` ($n = 79$),
- `S4: 5x+d (d>0) StratA` ($n = 34$), `S5: 5x+d (d>0) StratB` ($n = 74$), `S6: 5x+d (d<0) ALL` ($n = 31$: `10 A + 21 B`),
- `S7: 7x+d (d>0) ALL` ($n = 16$: `10 A + 6 B`), `S8: 7x+d (d<0) ALL` ($n = 46$: `4 A + 42 B`).

All eight observables `O1..O8` are evaluated via $O(L)$ exact algorithms (Riccati fixed point for `O1, O2, O3, O8`; circular chord sums for `O4, O5`; Sturm + partial-pivoting tridiagonal Schur bisection for `O6`; pentadiagonal banded-Cholesky Schur complement for `O7`):
- **Wavefront-vs-Monodromy identity (`413` cycles + `165,200` null draws $\times$ `3` Sinai channels = `496,839` checks):** $\max|\lambda_{\mathrm{wave}} - \lambda_{\mathrm{mono}}| = 1.776 \times 10^{-15}$, `0` cone violations.
- **Exact cyclic-rotation invariance (`6,017` non-trivial shifts $\times$ `8` observables = `48,136` checks):** `rot_errs = 0`, $\max\text{rel\_err} = 4.709 \times 10^{-14}$.
- **Dense-Jacobi eigensolver cross-check (`O6` and `O7` across all $L \le 80$ cycles):** `dense_errs = 0`, $\max\text{err}(\text{O6}) = 3.614 \times 10^{-13}$, $\max\text{err}(\text{O7}) = 9.256 \times 10^{-16}$.
- **Arrangement sensitivity & Sorted-Multiset Positive Control (`413` cycles vs. $\mathcal{P}(\mathbf{v})$ using Welford online variance):** Exactly `6` of the `413` cycles are 1-spike circuits `(a, ..., a, b)` possessing only one cyclic equivalence class; all remaining **`407/407`** multi-class cycles exhibit strictly positive permutation variance across **all `8/8` observables**, with massive positive-control Stouffer $Z$-scores:

| Observable | `O1_Sin2` | `O2_Sin1` | `O3_CVBp` | `O4_R2Bk` | `O5_R3Bk` | `O6_HGap` | `O7_HDet` | `O8_SinR` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Sensitive cycles | `407/413` | `407/413` | `407/413` | `407/413` | `407/413` | `407/413` | `407/413` | `407/413` |
| Sorted-Multiset $Z_{\mathrm{pos}}$ | `-66.12` | `-51.87` | `+39.38` | `-42.72` | `-53.13` | `+16.33` | `-54.11` | `-75.27` |

#### B. Stouffer $Z$-Score Matrix vs. Multiset-Permutation Null $\mathcal{P}(\mathbf{v})$ (Bonferroni Threshold `3.574`)

| Stratum | $n$ | `O1_Sin2` | `O2_Sin1` | `O3_CVBp` | `O4_R2Bk` | `O5_R3Bk` | `O6_HGap` | `O7_HDet` | `O8_SinR` |
| :--- | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d(d>0) StratA` | 92 | `-1.06` | `-0.70` | `+0.23` | `-0.40` | `-1.20` | `-0.83` | `-0.91` | `-0.16` |
| `3x+d(d>0) StratB` | 41 | `+0.72` | `+0.54` | `-0.51` | `+0.59` | `+0.66` | `-1.14` | `+0.73` | `+0.03` |
| `3x+d(d<0) StratB` | 79 | `+0.37` | `+0.92` | `-1.15` | `+0.27` | `+0.16` | `-0.58` | `+0.62` | `+1.03` |
| `5x+d(d>0) StratA` | 34 | `+0.27` | `-0.14` | `-0.10` | `-0.46` | `-0.14` | `+0.80` | `-0.26` | `+0.76` |
| `5x+d(d>0) StratB` | 74 | `-1.39` | `-0.85` | `+1.43` | `-0.02` | `-0.74` | `-1.23` | `-0.50` | `-1.08` |
| `5x+d(d<0) ALL` | 31 | `-1.80` | `-0.99` | `+1.10` | `-1.02` | `-1.75` | `-0.25` | `-1.29` | `-0.03` |
| `7x+d(d>0) ALL` | 16 | `-1.45` | `-0.75` | `+0.77` | `-0.53` | `-1.19` | `-0.39` | `-0.87` | `+0.18` |
| `7x+d(d<0) ALL` | 46 | `-1.41` | `-1.18` | `+1.24` | `-1.22` | `-1.24` | `+0.30` | `-1.20` | `-1.91` |
| **`3x+d ALL StratB`** | **120** | **`+0.72`** | **`+1.06`** | **`-1.23`** | **`+0.56`** | **`+0.52`** | **`-1.14`** | **`+0.93`** | **`+0.86`** |

- **Exceedances above `3.574`:** **`0 / 64`** (`max |Z| = 1.91`; pooled `3x+d ALL StratB max |Z| = 1.23`).

#### C. Stouffer $Z$-Score Matrix vs. Exact Composition Null $\mathcal{G}(L, S)$ (Bonferroni Threshold `3.574`)

| Stratum | $n$ | `O1_Sin2` | `O2_Sin1` | `O3_CVBp` | `O4_R2Bk` | `O5_R3Bk` | `O6_HGap` | `O7_HDet` | `O8_SinR` |
| :--- | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+d(d>0) StratA` | 92 | `-0.16` | `-0.91` | `+0.36` | `-1.51` | `-1.81` | `+1.28` | `-1.25` | `-0.33` |
| `3x+d(d>0) StratB` | 41 | `+1.02` | `-1.26` | `-0.49` | `-1.51` | `-1.16` | `+0.94` | `-0.95` | `-0.53` |
| `3x+d(d<0) StratB` | 79 | `-0.01` | `+0.26` | `-0.60` | `+0.12` | `+0.10` | `-0.45` | `+0.36` | `+0.58` |
| `5x+d(d>0) StratA` | 34 | `+1.73` | `-2.00` | `+1.15` | `-1.81` | `-1.54` | `+2.11` | `-1.83` | `+0.77` |
| `5x+d(d>0) StratB` | 74 | `-1.46` | `+1.05` | `-0.06` | `+1.10` | `+0.61` | `-1.78` | `+0.85` | `-1.00` |
| `5x+d(d<0) ALL` | 31 | `-0.66` | `-0.88` | `+0.20` | `-1.48` | `-1.75` | `+0.95` | `-1.18` | `-0.88` |
| `7x+d(d>0) ALL` | 16 | `-0.46` | `+0.18` | `+0.32` | `+0.24` | `-0.40` | `+0.31` | `+0.12` | `+0.18` |
| `7x+d(d<0) ALL` | 46 | `-2.41` | `+1.60` | `-1.31` | `+0.74` | `+0.57` | `-2.20` | `+0.72` | `-1.73` |
| **`3x+d ALL StratB`** | **120** | **`+0.59`** | **`-0.53`** | **`-0.77`** | **`-0.79`** | **`-0.60`** | **`+0.19`** | **`-0.27`** | **`+0.16`** |

- **Exceedances above `3.574`:** **`0 / 64`** (`max |Z| = 2.41`; pooled `3x+d ALL StratB max |Z| = 0.79`).

---

## 4. Structural Verdict & Why `C464` Fails as a Collatz Obstruction (`[R]`)

Continent **`C464`** (Curved Mathematical Billiards: Birkhoff–Poncelet elliptic integrability, Mather marked length-spectrum Hessians, and Sinai dispersing wavefront Riccati chaos) is **decisively refuted (`[R]`)** under Elimination Filter Test `491`:

1. **Exact Local Blindness (`[P1b]`, `[R]`):** $2$-adic valuation ruler words are universally conjugate by a cyclic shift across all odd $(q, d)$, forcing every cyclic-invariant Sinai monodromy or Birkhoff length-spectrum functional to vanish identically as a discriminator (`max_5map_diff = 8.88e-16`). Similarly, prime-affine billiard scattering on $\mathcal{S}_p^{(q,d)}(4)$ is strictly $d$-invariant across `3x+1, 3x-1, 3x+5` (`max_diff = 2.55e-15`) whenever $p \nmid d$.
2. **Exact Bulk $d$-Blindness (`[P2]`, `[R]`):** Even though Sinai wavefront chains and Birkhoff chord ratios on Channel B sharply detect Sturmian MSB carry dynamics (separating `3x+1` from `5x+1`, `7x+1`, `F_2[t]`, `SyncVM3(0.25)`, `Geom(1/2)`, and `IID-Carry(a3)` by $144.26\sigma$ to $23{,}855\sigma$, and locking carry-free $\mathbb{F}_2[t]$ onto $\ln(2+\sqrt{3})$ to `1.11e-15`), they remain **100% blind to $d$ across all six `3x+d` maps** (`max |Z| = 2.13` across `45` cells).
3. **Complete Absence of Real-Cycle Billiard Obstruction (`[P3]`, `[R]`):** Across all `413` primitive real cycles, `8` strictly arrangement-sensitive curved-billiard observables (validated to `75.27\sigma` on the sorted-multiset positive control, with `0` invariance or eigensolver errors), and both null models $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$, **zero of `128` stratum cells (and zero of `16` pooled `3x+d ALL StratB` cells) exceed `3.574`** — indeed, not a single cell out of `144` even exceeds `2.41\sigma`.
4. **Architectural Diagnosis (`[H]`):** Non-commutative $\mathrm{SL}_2(\mathbb{R}_{>0})$ dispersing wavefront chaos and convex Birkhoff–Mather perimeter Hessians faithfully register combinatorial clumping (`|Z_pos| = 16.3..75.3\sigma`) and Sturmian carry rigidity (`> 144\sigma`), yet real primitive cycles of `3x+d`, `5x+d`, and `7x+d` sit squarely inside the bulk interior of the valuation-multiset and positive-composition ensembles. Consequently, curved billiard geometry cannot isolate a `3x+1`-specific cycle obstruction without coupling directly to the exact arithmetic divisibility constraint $(2^S - 3^L) \mid \sum_{j=0}^{L-1} 3^{L-1-j} 2^{A_j}$.
