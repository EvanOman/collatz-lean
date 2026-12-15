# Wave 119A Autopsy — Cumulative Syracuse Spectra & Binary Spacetime Damage Spreading (Continents 141–142, Tests 170–171)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #38** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All `17` source files and `19/19` exact-arithmetic output certificates passed SHA-256 verification and manuscript-table cross-checking (`< 12s` per binary, `ulimit -v 240000`, peak RSS `101 MB`). **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 119A resolved two completely distinct mathematical systems:
1. **Continent 141 (`Test 170`) — Exact spectral theory of Tao's cumulative-gap Syracuse operator** $S f(x) = \sum_{g \ge 1} p(1-p)^{g-1} f(2^{-g}(qx+1))$ ($q \in \{3, 5\}$) on Haar $L^a(\mathbb{Z}_q)$, Sobolev $H^s$, Hölder $C^\gamma$, $C(\mathbb{Z}_q, \mathbb{C}_q)$, and $\mathbb{C}_q$ Tate algebras $A_r$, directly separating cumulative Syracuse from Wave 118A's independent-offset operator $U_p$.
2. **Continent 142 (`Test 171`) — Binary spacetime damage spreading** $D_t(x, k) = T^t(x) \oplus T^t(x \oplus 2^k)$, carry-overshoot distribution, light-cone velocities, invariant digit-statistic barriers, and exact single-bit-flip self-healing laws across $3x+1, 3x-1, 3x+5, 5x+1$, and carry-free $\mathbb{F}_2[[z]]$.

Both proposed direct proof interfaces stop at **Gate 0**:
- **Spectral interface kill (C141):** At fairness ($q = 3, p = 1/2$), the $L^2/\mathbb{C}$ quotient spectral radius is **exactly $1$** (with unbounded powers $\|T^n\|_2 \ge \sqrt{1 + c_3 n}$), and unit scaling conjugates all local norms identically to $3x-1$ and $3x+5$, supplying zero exponential exclusion margin against an individual cycle word.
- **Damage interface kill (C142):** Although every nonrepeating multiplier-$3$ integer orbit forbids balanced high-bit healing and forces healing-position gaps $\to \infty$, simultaneous almost-sure Haar healing across all bit positions $k$ coexists with $3x-1$'s nontrivial cycles and with sparse $O(\log X)$ escaping rays without producing a pointwise source of high-bit balanced integer mergers.

---

## Continent 141 — Cumulative-Gap Syracuse Operator $S$ (`Test 170`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Full vs. Quotient Norm Identity (Theorem 141.1, `[P]`):** For every $1 \le a \le \infty$ ($1/a + 1/b = 1$) and every $n \ge 1$,
   $$\|S^n\|_{L^a} = \|T^n\|_{L^a/\mathbb{C}} = N_{n,a} = \|W_n\|_b = q^{n/a}\|d_n\|_{\ell^b},$$
   attained on arbitrarily high single detail spaces $V_{M+n} \to V_M$ via coherent odd character packets $P_J$, **even though** every nonconstant Hilbert row satisfies $\sup_{\eta \ne 0}\|(S^n)^*\chi_\eta\|_2^2 < B_n = \|(S^n)^* 1\|_2^2$.
2. **Exact Rényi Pressure & Complex Closed-Disk Spectra (Theorem 141.2, `[P][R: Dossier #15]`):** Extending the output-power-tilt entropy proof to every odd prime $q$, $\lim_{n\to\infty} N_{n,a}^{1/n} = \max\{1,\; q^{1-1/b} p (1-h^b)^{-1/b}\}$. On $L^a/\mathbb{C}$, $H^s/\mathbb{C}$, and $C^\gamma/\mathbb{C}$, the quotient spectrum is the **exact closed disk** $\{|z| \le R\}$ (with $\sigma(S) = \sigma(T) \cup \{1\}$):
   - $L^a/\mathbb{C}$: $R = \max(1, q^{1-1/b} p/(1-h^b)^{1/b})$; at $a = 2$, $R = \max(1, \sqrt{qp/(2-p)})$ with flat phase through $p = 2/(q+1)$ — giving **exact fair ternary $L^2$ radius $R = 1$** (vs. $U_{1/2}$'s $[1.03697, 1.04216]$ in C137), **despite unbounded powers $\|T^n\|_2 \ge \sqrt{1 + c_q n}$** at $p = 2/(q+1)$, and fair quinary radius $\sqrt{5/3}$.
   - $H^s/\mathbb{C}$: $R = q^{-s}\max(1, \sqrt{qp/(2-p)})$; $C^\gamma/\mathbb{C}$: $R = q^{-\gamma}$.
   - Whenever $q^{b-1}\sum w_g^b \ge 1$ (including fair $L^2$ and $H^s$ at both primes, and fair quinary $C^\gamma, L^\infty$), **every interior point of the disk is an eigenvalue**; exact limit characterization $R_{\mathrm{pt}} = \sup\{u : \exists m,\, \inf_{n \ge m} C_{m,n}(u) > 0\}$.
3. **Primitive Fourier Bounds & Exhaustive Census (`[P][C][R: Tao, Dossier #15]`):**
   - **Suffix projection lemma (`[P]`):** Converts real concentration into primitive Fourier mass without assuming single-frequency capture, proving $M_n(3) \gg n^{1 - 5\alpha_3/2}\rho_*^{\alpha_3 n}$ (upgraded by multi-center kernels to $\liminf M_n(3)^{1/n} \ge \rho_*^{\inf_s \alpha_3(s)}$) and **$M_n(5) \gg n^{-\alpha_5/2}$** combined with $M_n(5) \ll n^{-\log_5(3)/4}$, establishing **exact polynomial order $-\log M_n(5) = \Theta(\log n)$** (ruling out superpolynomial decay at $q = 5$!).
   - **Exhaustive primitive scan (`[C]`):** Certified unique conjugate winners $\pm r \bmod q^n$ and exact 9-digit floors through **$3^{16}$** (`14,348,907` pairs; $r = 2^{20}$, $M_{16}(3) = 0.014409493\ldots$) and **$5^{11}$** (`19,531,250` pairs; $r = 196608$, $M_{11}(5) = 0.085075768\ldots$).
4. **$\mathbb{C}_q$ Tate Algebra Spectrum, Defective Fair Resonance, & Moment Valuations (Theorems A, B, C, `[P][C]`):**
   - **Theorem A:** Exact boundedness & complete-continuity radii coincide ($r \ge 1$ for $|h|_q < 1$; $r > 1$ for coefficientwise fair specialization $b_k = 1/(2^{k+1}-1)$), with $\sigma(S) = \{0\} \cup \{\lambda_k = q^k b_k\}$ and Fredholm determinant $\det(1 - zS) = \prod_{k \ge 0}\bigl(1 - \frac{p q^k z}{2^k - 1 + p}\bigr)$. Every nonzero eigenvalue is simple **except at $(q, p) = (3, 1/2)$, where $\lambda_0 = \lambda_1 = 1$ forms a single size-$2$ Jordan block** ($S 1 = 1$, $S x = x + 1/3$)!
   - **Theorem B:** On $C(\mathbb{Z}_q, \mathbb{C}_q)$ ($|h|_q < 1$), $\sigma(S) = \{1\} \cup \{|\lambda|_q < 1\}$ (every point an eigenvalue; not completely continuous).
   - **Theorem C:** Exact closed-form permutation/major-index rational moments $m_k(p) = p N_k(p)/\prod_{j=1}^k D_j$; at $(5, 1/2)$, $v_5(m_k) = -\delta_5(k)$ defines a unique invariant functional on $A_r$ ($r > 1$), whereas at $(3, 1/2)$ **no normalized invariant functional exists even on polynomials** ($m_k = R_k/u + F_k + O(u)$ in $u = 1 - 2p$ has a simple pole for all $k \ge 1$). Exact valuations: $v_3(R_k) = 1 + v_3(k) - \delta_3(k)$ and $v_3(F_k) = 0$ ($k$ even), $-1$ ($k \equiv 3 \bmod 6$), $-1 - 2v_3(k+1)$ ($k \equiv 5 \bmod 6$), and **$v_3(t - \tau)$** ($k = 1 + 6t$) for a unique $\tau \in 1 + 3\mathbb{Z}_3$ lifted to $\tau \equiv 46132375050658 \pmod{3^{30}}$ (`[C]`, $F_k/R_k > 0$ rules out integer $\tau$).

---

## Continent 142 — Binary Spacetime Damage Spreading & Bit-Flip Self-Healing (`Test 171`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Pre-Impact Carry Overshoot & Light-Cone Velocities (Theorem 142.1, `[P]`):** Almost surely $R_t = k - t$ and $L_t = k - t + \lfloor \log_2 a^{K_t} \rfloor + G_t$ with exact conditional overshoot $\Pr(G_t \ge g \mid u) = B/2^{l+g-1}$, limiting law $\Pr(G_t = 0) \to 1 - \frac{1}{2\log 2}$, $\Pr(G_t = g) \to \frac{2^{-g}}{2\log 2}$, mean $\mathbb{E} G_t \to 1/\log 2$, and exact velocities $(R_t - k)/t = -1$, $(L_t - k)/t \to \frac{1}{2}\log_2 a - 1$ (changing sign at $a = 4$).
2. **Damage Mass & Sharp Invariant-Measure Barrier (Theorem 142.2, `[P][C][R: Davis]`):** $|\mathbb{E} H_t - \mathbb{E}\Psi(a^J)| \le 1$ ($\operatorname{Var}(H_t \mid u) = O(1+l)$), where every subsequential limit $\nu$ of $\nu_t$ is $(\times 2, \times a)$-invariant with $\mathbb{E} H_t / t \to \frac{\alpha}{2}\int f\,d\nu$ and sharp joint-invariance bounds $0 \le \int f\,d\nu \le 3/5$ ($a = 3$) and $2/3$ ($a = 5$) — **proving $(\times 2, \times a)$-invariance alone cannot force $\int f\,d\nu = 1/2$!** Exact integer binomial checks at $t = 3000$ give $\mathbb{E}\Psi(a^J)/t \approx 0.39754$ ($a=3$) and $0.58041$ ($a=5$).
3. **Linear $\Theta_{\Pr}(k)$ Self-Healing for $3x \pm 1$ vs. Zero/Exponential Healing Controls (Theorem 142.3 & Expanding/Carry-Free Theorems, `[P][C]`):**
   - **$3x+1$ and $3x-1$:** Every bit position $k$ heals simultaneously almost surely under Haar input, with **linear scaling $\Delta = \Theta_{\Pr}(k)$** (NOT $k^2$!), infinite mean $\mathbb{E}\Delta = \infty$, exponential pre-threshold exclusion $\Pr(\Delta \le (\tau_* - \epsilon)k) \ll_\epsilon e^{-c_\epsilon k}$ ($\tau_* = \frac{\log 3}{\log(4/3)}$), far tail $\Pr(\Delta > n) \sim \frac{2A_k}{\sqrt{\pi n}}$ ($n/(k+1) \to \infty$, $1 \le A_k \ll \sqrt{k+1}$), and linear-scale profile $\Pr(\Delta > Ck) = \mathbb{E}\operatorname{erf}(m_{\lfloor ck\rfloor}/\sqrt{(C-c)k}) + o(1)$. Exact Haar median at bit $k = 1$ for $3x+1$ is certified as **`102` post-impact steps** (`[C]`).
   - **$3x+5$:** Balanced meeting requires $5 \mid 3^{r+J}$, hence **exact zero Haar healing probability $P_k = 0$** for all $k$ (despite negative drift).
   - **$5x+1$:** Exponentially rare healing **$0 < c r_-^k \le P_k \le 2 \cdot 17^\kappa r_+^k \le 60 \cdot 5^{-k/8}$** (proved via one-arm martingale $U$ + `33,792`-state integer subsolution certificate in `five.c`), **strictly $< 3/8$ for EVERY $k$** (`quinary.c` upper certificate $\implies$ all unconditional medians/quartiles $= +\infty$), with **linear conditional duration** $\Pr(c_0 k \le \Delta_{\mathrm{heal}} \le c_1 k \mid \Delta_{\mathrm{heal}} < \infty) \ge 1 - C e^{-c_2 k}$!
   - **Carry-free $\mathbb{F}_2[[z]]$:** Exact cone $G_t = 0, H_t = 2^{s_2(K_t)}$ (oscillating moment exponents $\beta/2$ vs $(\beta+u)/2$), exact healing criterion $\Delta_{\mathrm{cf}} = \inf\{s \ge 0 : m_s = 0, Z_s > j\}$, linear scaling $\Delta_{\mathrm{cf}} = \Theta_{\Pr}(k)$ with dyadic concentration $\Delta_{\mathrm{cf}}/k \to 1$ along $k = 2^d$, exact polynomial plateau $\Delta_{\mathrm{cf}}(f, k) = 2^{\lceil \log_2(k - \deg f) \rceil}$, and all `40` Haar medians certified (`[C]`).
4. **Pointwise Nonrepeating Integer Obstruction & $40\text{M}$-Pair Census (`[P][C]`):**
   - For every nonrepeating positive $a = 3$ integer orbit, **no sufficiently high balanced flip can heal** and successive gaps between ANY healed positions (even unbalanced) tend to $\infty$ (zero upper Banach density). For periodic starts of cycle odd frequency $\alpha$, high balanced healing is impossible for $d = -1$ and locked to $\Delta = \frac{\alpha\log a}{\log 2 - \alpha\log a} k + O_x(1)$ ($a=3$) / $O_x(\log k)$ ($a=5$) for $d > 0$.
   - Exhaustive integer census across $1 \le x \le 10^6$ and $1 \le k \le 40$ (`40,000,000` ordered pairs per rule): e.g. at $k = 40$, $3x+1$ records `504,374` total / `26,400` balanced meetings (`Q50/75/90 = 134, 172, 218`), $3x-1$ `81,445` / `3`, and $3x+5$ `67,922` / `0`.

---

## Controls & Meta-Barrier Audit

All five controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $13, 31, 35$, and sparse $O(\log X)$ escaping ray from $7$ reaching $303$ bits in $512$ steps with $245$ edits) passed exact verification, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: fair ternary Fourier decay class, exact limiting digit density $\int f\,d\nu$, unconditional linear-time survival profile, subcritical point-spectrum classification, and exact quinary healing exponent.
