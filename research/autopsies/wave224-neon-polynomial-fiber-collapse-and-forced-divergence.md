# Wave 224-Neon (Part I): Complete Polynomial Collapse of Horner Residue Fibers ($\max_r N_D(r) = O(S^{\mu+3})$, Linear-Floor $M_2(D) = N^{1+o(1)}$, Full Square-Root Fourier, & Adelic Golden-Mean Laws, `Test 574`), and Backwards Forced-Divergence Disproof Engine & Mod-$3^{a_k}$ Component-Minimum Sieve (`Test 575`)

> **Candidate Dossier `#240`** · **Zero-Incrementalism / Big-Break Markdown (`0` LOC Lean)** · Both parts independently replayed (`9.12 s` and `3.26 s`, `0` errors) and hygiene-verified.
>
> - **Part I (`Wave 224-Neon-B`, `Test 574` — Landmark Polynomial Collapse of Horner Residue Fibers & Adelic Golden-Mean Dual):**
>   - **Complete polynomial collapse (`Theorem 1.1` & `Corollary 1.2`, `[P][C]`):** Rotating every word $w \in \mathcal{F}_r$ to the global maximum $\ell(w)$ of $t - K_t(w)\log_2 3$ forces $Q(\sigma_\ell w) \le \frac{K}{3}\max(2^S, 3^K)$ and proves in 8 elementary lines that $\max_{r \bmod M} N_M(r) \le |\mathcal{P}(K, S)|\cdot\lceil \frac{K\max(2^S, 3^K)}{3 M}\rceil$ for every $M \mid |D|$ — slashing $\max_{r \bmod D} N_D(r)$ from exponential $2^{0.221507 S}$ all the way to **purely polynomial $O(S^{\mu + 3}) = O(S^{10.616})$** (`0.000000 S` exponent!; $N_D(0) = O(S^{\mu + 2})$; $O_{\varepsilon_0}(S^3)$ outside convergent tubes; at `(665, 1054)` drops by $2.9 \times 10^{58}$ from $2^{233.47}$ to $2^{39.26}$).
>   - **Instant exact linear-floor corollaries (`[P]`):** additive energy $M_2(D) = O(S^{\mu+3} N) = N^{1+o(1)}$ and $M_k(D) = O_k(S^{(\mu+3)(k-1)} N)$ for all $k \ge 2$; **first unconditional full square-root $L^2$-Fourier cancellation** $\operatorname{RMS}_{h\ne 0}|F_D(h)| = O(S^{(\mu+3)/2}\sqrt{N_1}) = N_1^{1/2 + o(1)}$; **full-entropy image size** $|\operatorname{Im}(Q_1 \bmod D)| = \Omega(S^{-(\mu+3)} N_1) = N_1^{1-o(1)}$; and polynomial non-coalescence rigidity $|\mathcal{Q}_r| = O(S^{\mu+3})$.
>   - **General-modulus sub-$2^S$ energy (`Theorem 2.1`, `[P][C]`):** Even for $M \nmid D$ ($\gcd(M,6)=1$), proves $M_2(M) \le S^{O(1)} 2^{0.993848 S} \ll 2^S$ (sharp for black-box two-sided Archimedean injectivity); refutes naive small-gap non-coalescence ($R(1) = 2,642$ at `(17, 27)`).
>   - **Adelic Golden-Mean laws (`Theorems 4.1–5.1`, `[P][C][R]`):** Proves universal valley recurrence (`3,060,780` verified transitions), Bugeaud–Laurent $2$-adic defect bound eliminating $s_i$ in $\Sigma_{\mathrm{no}\,00}$, exact Mersenne-valley LTE survival density `1/6`, and supercritical dimension-sum threshold $d_2(p_1)+d_3(p_1) < 1 \iff p_1 > 0.82196121$ (`0` hits through $J=13$).
> - **Part II (`Wave 224-Neon-C`, `Test 575` — Backwards Forced-Divergence Disproof Engine & Component-Minimum Obstructions):**
>   - **Record glides & peaks engineered across 32–512 bits (`[C]`):** $O(d)$-addition telescoping inversion + 16-bit LUT shatters `2^m - 1`'s $\log_2 3 = 1.58496$ ceiling at every bit-width (`2.09873` at 32 bits; `1.87031` and $G/\log_2 n = 8.9159$ at 64 bits; `1.61516` and $G = 2555$ at 512 bits), while `5x+1` hits `99.8%–100.0%` runaway under identical steering; exact Jacobian/Liouville conservation law ($\theta^*(3x+1) = 1$ vs $\theta^*(5x+1) = 0$) bounds backward tree shrinking to $\Delta_{\max}(B) \approx \frac{\log_2 B}{1+\theta^*}$ (`5.00` predicted vs `5.02` observed).
>   - **Mod-$3^{a_k}$ spine decoupling & binary-run coalescence uniqueness (`Theorems 4–6`, `[P][C]`):** Proves spine residue $x_k \bmod 3^{a_k}$ is $x_0$-independent, unconditionally eliminating **61.13%** of all classical Terras–Garner forward-minimal residue classes for any hypothetical divergent/cycle component minimum by $k = 28$; proves $T^{m+1}((x_0-1)/2) = T^{m+2}(x_0)$ for all $m \ge 1$ and proves **$a = 3$ is the unique odd integer $\ge 3$** with this arbitrary-length coalescence wall; calibrates against `5x+1`'s component minimum `x_0 = 7` (49 steps with zero off-spine odd preimages).

---

## Part I (`Wave 224-Neon-B`, `Test 574`): Polynomial Collapse of Horner Residue Fibers & Adelic Golden-Mean Dual

# Polynomial Collapse of Horner Residue Fibers ($\max_r N_D(r) = O(S^{\mu + 3})$), Full Square-Root $L^2$-Fourier Cancellation, General-Modulus Sub-$2^S$ Additive Energy, and Simultaneous $(2, 3, \infty)$ Adelic Coupling for Supercritical Golden-Mean Orbits

> **Epistemic Tag Legend:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible C11/Python replay, `8.54 s`); `[R]` refuted dead-end or proved structural barrier; `[H]` open conjecture or sharpest surviving target.

---

## Executive Summary

Previous work reached two sharp structural walls:
1. **Half 2 (Modular Horner Fibers & Additive Energy):** Unconditional residue-fiber multiplicity stood at the exponential ceiling $\max_{r \bmod D} N_D(r) \le S^{O(1)} 2^{0.221507 S}$ ($< N^{1/4}$), additive energy at $M_2(D) \le C S^\mu 2^S = N^{1.05268}$, $L^2$-Fourier cancellation at $\operatorname{RMS}_{h\ne 0}|F_D(h)| \le C S^{\mu/2} 2^{S/2}$, and image size at $|\operatorname{Im}(Q_1 \bmod D)| \ge c S^{-\mu - 1} 2^{0.899911 S}$.
2. **Half 1 (Supercritical Linear-Drift Divergent Orbits):** Strip subshifts $\mathcal{B}_W$ ($\dim \nearrow 0.949956$) and sublinear stammering were eliminated unconditionally, leaving **supercritical linear-drift orbits** ($K_v \log_2 3 - v \ge c v$, $c > 0$) inside the injective Golden-Mean dual $(U_3, G)$ and full $3x + 1$.

We deliver **five major breakthroughs (`[P][C]`)** and **three decisive barrier refutations (`[R]`)**:

1. **Landmark Breakthrough — Complete Polynomial Collapse of Horner Residue Fibers (`Theorem 1.1`, `[P][C]`):**
   Using the exact cyclic-shift identity $2^\ell Q(\sigma_\ell w) - 3^{k_\ell} Q(w) = D \cdot A$ and rotating every word $w \in \mathcal{F}_r$ to the global maximum $\ell(w)$ of its discrepancy curve $f_w(t) = t - K_t(w)\log_2 3$, we prove in eight elementary lines that for **every** $1 \le K < S$ with $D = 2^S - 3^K \ne 0$ and **every** divisor $M \mid |D|$:
   $$\max_{r \bmod M} N_M(r) \;\le\; |\mathcal{P}(K, S)| \cdot \left\lceil \frac{K \cdot \max(2^S, 3^K)}{3 M} \right\rceil, \qquad |\mathcal{P}(K, S)| \;\le\; \frac{K(S - K)}{2} + S \;\approx\; 0.1164\,S^2.$$
   At $M = |D|$, this **completely annihilates the exponential multiplicity barrier**, slashing the exponent from `0.221507 S` all the way to **`0.000000 S`** ($N^{o(1)}$):
   - **Unconditional polynomial ceiling (via Rhin 1987, $\mu = 7.616$):** $\max_{r \bmod D} N_D(r) \le C \cdot S^{\mu + 3} = O(S^{10.616})$ uniformly over **every** residue $r \bmod |D|$ (and $N_D(0) \le O(S^{\mu + 2})$; outside convergent tubes $|S - K\log_2 3| \ge \varepsilon_0$, $O_{\varepsilon_0}(S^3)$!).
   - **Completely effective bound (via Laurent–Mignotte–Nesterenko 1995):** $\max_{r \bmod D} N_D(r) \le 2^{O((\log S)^2)} \ll 2^{\varepsilon S}$.
   - At $(K, S) = (665, 1054)$ ($|D| \approx 2^{1039.5}$), the rigorous bound plunges from $2^{233.47}$ (`0.2215 S`) to **$2^{39.26}$** — a factor of **$2.9 \times 10^{58}$**.
   - **Immediate Exact Linear-Floor Corollaries (`Corollary 1.2`, `[P]`):**
     - **Additive energy & all higher moments hit the linear floor $N^{1 + o(1)}$:** $M_2(D) \le C S^{\mu + 3} N = O(S^{\mu + 3} 2^{0.949956 S})$, and $M_k(D) \le C_k S^{(\mu + 3)(k - 1)} N$ for every fixed $k \ge 2$.
     - **First unconditional full square-root $L^2$-Fourier cancellation:** $\operatorname{RMS}_{h \ne 0} |F_D(h)| \le C S^{(\mu + 3)/2} \sqrt{N_1} = N_1^{1/2 + o(1)}$ (`0.474978 S`, zero BGK, zero prime factorization).
     - **Full-entropy image size:** $|\operatorname{Im}(Q_1 \bmod D)| \ge c S^{-(\mu + 3)} N_1 = N_1^{1 - o(1)}$ (`0.949956 S`).
     - **Unconditional polynomial non-coalescence rigidity on $\mathcal{Q}_r$:** for every $(n_0, y_0) \in \mathbb{Z}^2$, $\#\{q \in \mathbb{Z} : n_0 + q \in [0, 2^S),\; K_S(n_0 + q) = K,\; T_3^S(n_0 + q) = y_0 + q\} \le O(S^{\mu + 3})$.
2. **Breaking the $2^S$ Barrier Even for Arbitrary Non-Divisor Moduli $M \nmid D$ (`Theorem 2.1`, `[P][C]`):**
   When $M \nmid D$ ($\gcd(M, 6) = 1$, $M \ge c \cdot 2^S S^{-\mu}$), cyclic shift-invariance fails. Partitioning $\mathcal{W}(K, S)$ into $O(S^5)$ disjoint **4-interval buckets** conditioning on the exact prefix `1`-count $k_L$ and suffix `0`-count $z_s$, and certifying the minimax via an exact separable **Lagrangian dual** ($t^* = 0.5522$), we prove unconditionally:
   $$M_2(M) \;\le\; S^{O(1)} 2^{\mathbf{0.993848}\,S} \;\ll\; 2^S \qquad (\forall\, M \ge c \cdot 2^S S^{-\mu},\;\; \gcd(M, 6) = 1),$$
   strictly improving every higher moment ($k = 3$: `1.1430 -> 1.1058`; $k = 4$: `1.3484 -> 1.2579`; $k = 10$: `2.6652 -> 2.4574`; $k = 20$: `4.8742 -> 4.6530`), while proving via an explicit coset construction that `0.993848 S` is sharp for black-box two-sided Archimedean injectivity (`[R]`).
3. **Exact Valuation Laws & Refutation of Naive Consecutive-Gap Non-Coalescence (`Theorem 3.1`, `[P][C][R]`):**
   Across all `6,933,865` colliding pairs at `(7, 11)`, `(12, 19)`, `(17, 27)`, we prove and verify with `0` errors that every difference $Q(w_2) - Q(w_1) = m |D|$ satisfies **$v_2(m) = \mathrm{lcp}(w_1, w_2)$ identically** and **$v_3(m) \ge k_R(w_1, w_2)$**. However, consecutive slope-$+1$ pairs ($q_2 - q_1 = 1$, i.e., $T_3^S(n + 1) - T_3^S(n) = +1$ with zero coalescence) **do** occur abundantly for both signs of $D$ (`2,642` pairs at `(17, 27)`, `66` pairs at `(14, 22)` with $D < 0$), refuting naive small-gap exclusion (`[R]`).
4. **Universal Full-$3x+1$ Valley Recurrence, $2$-Adic Bugeaud–Laurent Defect Law, & Exact Mersenne-Valley LTE Death Law (`Theorems 4.1 & 4.2`, `[P][C]`):**
   Every odd-valley transition of **full** $3x + 1$ satisfies $2^{r_{i+1} + z_i} m_{i+1} - 3^{r_i} m_i = 2^{z_i} - 1$ (`3,060,780` transitions verified on $[3, 2^{19})$, `0` errors). Applying Bugeaud–Laurent (1996) ($2$-adic linear forms in two logarithms) eliminates $s_i$ completely in $\Sigma_{\mathrm{no}\,00}$ to prove the unconditional **Two-Step Valley-Defect Law**:
   $$2 s_i \;\le\; C_2 (\ln m_i + 1) (\ln \max(r_i, 3))^2, \qquad r_{i+1} \;\le\; C_{\mathrm{GM}} (\ln m_i + 1) (\ln \max(r_i, 3))^4,$$
   unconditionally killing sub-exponential odd-part valleys ($\log_2 m_i = o(r_i / (\ln r_i)^4)$) from sustaining two consecutive long `1`-runs. For exact Mersenne valleys ($m_i = 1$, $u_i = 2^{r_i+1} - 1$), LTE proves that exactly density $1/6$ ($r_i = 4^k d$, $k \ge 1$, $d$ odd) survive onto $\Sigma_{\mathrm{no}\,00}$ with $s_i = k + 1$ (`r = 1..200`, `33/200` exact survivors, `0` errors), and every survivor suffers immediate odd-part explosion $m_{i+1} \ge u_i^{\log_2 3 - o(1)}$.
5. **Simultaneous $(2, 3, \infty)$ Supercritical Cantor Dimension Threshold & Honest Barrier Separation (`Theorem 5.1`, `[P][C][R]`):**
   Inside $\Sigma_{\mathrm{no}\,00}$ at $f_1$-fraction $p_1$, $d_2(p_1) + d_3(p_1) = \frac{H_2(p_1)}{2 - p_1} + \frac{H_2(p_1)}{\log_2 3}$ drops strictly below `1` precisely at **$p_1 > p_1^* = \mathbf{0.82196121}$** (and $d_2(p_1) + \log_3 2 < 1$ at **$p_1 > \mathbf{0.92113195}$**). Exhaustive simultaneous $K_2^{(p_1)} \cap K_3^{(p_1)}$ census through $J = 13$ ($3^{13} = 1{,}594{,}323$) finds **`0` hits** for $3x + 1$ at $p_1 \ge 0.75$ and $p_1 \ge 0.822$ (vs. `43` for full $\Sigma_{\mathrm{no}\,00}$ and unique fixed point `{1}` for $3x - 1$). Nevertheless, we prove cleanly (`[R]`) why Shmerkin/Wu ($\times 2, \times 3$ on $[0, 1]$) and Parseval on $\mathbb{Z}/(2^M 3^J)\mathbb{Z}$ cannot rule out integer points in $K_2^{(p_1)} \cap K_3^{(p_1)}$, and show that supercritical linear-drift orbits reduce to an exact multi-branch Mahler $Z$-number problem ($1 < \frac{3^J}{2^{a_J}}\xi(n) - u_J < 7$ on $\Sigma_{\mathrm{GM}, s=1}$), identically for $3x + 1$ and $5x + 1$.

---

## 1. Landmark Breakthrough: Cyclic Peak-Rotation Collapse of Horner Fibers to Polynomial $O(S^{\mu + 3})$

Let $1 \le K < S$ with $D := 2^S - 3^K \ne 0$, $\mathcal{W}(K, S) = \{w \in \{0, 1\}^S : |w|_1 = K\}$ ($N = \binom{S}{K}$), and $\mathcal{W}_1(K, S) = \{w \in \mathcal{W}(K, S) : w_0 = 1\}$ ($N_1 = \binom{S-1}{K-1}$). For $w \in \mathcal{W}(K, S)$ with `1`-positions $0 \le a_0 < \dots < a_{K-1} < S$, write $Q(w) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j}$. For any modulus $M \ge 1$ and residue $r \in \mathbb{Z}/M\mathbb{Z}$, set $\mathcal{F}_r = \{w \in \mathcal{W}(K, S) : Q(w) \equiv r \pmod M\}$, $N_M(r) = |\mathcal{F}_r|$, $M_k(M) = \sum_{r \bmod M} N_M(r)^k$, and $F_M(h) = \sum_{w \in \mathcal{W}_1(K, S)} e^{2\pi i h Q(w)/M}$.

### Theorem 1.1 (Cyclic Peak-Rotation Polynomial Fiber Theorem) `[P][C]`
Let $1 \le K < S$ with $D = 2^S - 3^K \ne 0$, and let $M \ge 1$ be **any** positive divisor of $|D|$ (in particular $M = |D|$). Define the feasible peak-index set
$$\mathcal{P}(K, S) \;:=\; \Big\{(\ell, k) \in \{0, \dots, S-1\} \times \{0, \dots, K\} \;:\; 2^\ell \ge 3^k,\;\; K - k \le S - \ell,\;\; (\ell = 0 \text{ or } k \le \ell - 1)\Big\}$$
(with the additional constraint $k \le K - 1$ whenever $2^S < 2 \cdot 3^K$). Then:
1. **(Universal Fiber Bound for Every Residue $r \bmod M$):**
   $$\max_{r \bmod M} N_M(r) \;\le\; |\mathcal{P}(K, S)| \cdot \left\lceil \frac{K \cdot \max(2^S, 3^K)}{3 M} \right\rceil, \qquad |\mathcal{P}(K, S)| \;\le\; \frac{K(S - K)}{2} + S.$$
2. **(Sharper Shift-Invariant Bound at `r = 0` and Zero-Divisor Cosets $d_0 \mid |D|$):**
   $$N_D(0) \;\le\; S \cdot \left\lceil \frac{K \cdot \max(2^S, 3^K)}{3 |D|} \right\rceil, \qquad \sum_{c = 0}^{d_0 - 1} N_D\!\left(\frac{c |D|}{d_0}\right) \;\le\; S \cdot \left\lceil \frac{d_0 K \cdot \max(2^S, 3^K)}{3 |D|} \right\rceil.$$
3. **(Asymptotic & Effective Consequences at $M = |D|$):**
   - **Unconditional polynomial bound (Rhin 1987, $\mu = 7.616$):** $\max_{r \bmod D} N_D(r) \le C \cdot S^{\mu + 3} = O(S^{10.616})$ and $N_D(0) \le C \cdot S^{\mu + 2} = O(S^{9.616})$.
   - **Completely effective bound (Laurent–Mignotte–Nesterenko 1995):** $\max_{r \bmod D} N_D(r) \le K^2 S \exp(C_{\mathrm{LMN}}(\ln S)^2) = 2^{O((\log S)^2)} \ll 2^{\varepsilon S}$.
   - **Outside convergent tubes ($|S - K\log_2 3| \ge \varepsilon_0 > 0$):** $\max_{r \bmod D} N_D(r) \le C_{\varepsilon_0} K^2 S = O_{\varepsilon_0}(S^3)$.

*Proof.* Fix $w \in \mathcal{F}_r$ and define the cyclic left shift $(\sigma_\ell w)_i := w_{(i + \ell) \bmod S}$ ($0 \le \ell < S$). Let $k_\ell := \sum_{i=0}^{\ell - 1} w_i$, and decompose $Q(w) = 3^{K - k_\ell} A + 2^\ell B$, where $A = \sum_{j=0}^{k_\ell - 1} 3^{k_\ell - 1 - j} 2^{a_j}$ and $B = \sum_{j=k_\ell}^{K - 1} 3^{K - 1 - j} 2^{a_j - \ell}$. Under $\sigma_\ell$, the $K - k_\ell$ ones on $[\ell, S)$ move to $[0, S - \ell)$ (multiplying $B$ by $3^{k_\ell}$), while the $k_\ell$ ones on $[0, \ell)$ move to $[S - \ell, S)$ (multiplying $A$ by $2^{S - \ell}$), giving $Q(\sigma_\ell w) = 3^{k_\ell} B + 2^{S - \ell} A$. Hence, identically over $\mathbb{Z}$:
$$2^\ell Q(\sigma_\ell w) - 3^{k_\ell} Q(w) \;=\; (2^S - 3^K) A \;=\; D \cdot A \;\equiv\; 0 \pmod M.$$
Since $M \mid |D|$ and $\gcd(D, 6) = 1$, $2^\ell$ is invertible mod $M$, so $Q(\sigma_\ell w) \equiv 2^{-\ell} 3^{k_\ell} r \pmod M$ depends **only** on $(r, \ell, k_\ell)$.

Next, set $f_w(t) := t - K_t(w)\log_2 3$ for $t \in \{0, \dots, S\}$ ($f_w(0) = 0$, $f_w(S) = S - K\log_2 3 =: \delta$), and let $\ell = \ell(w) \in \{0, \dots, S - 1\}$ be the **smallest** index maximizing $f_w$ over $\{0, \dots, S - 1\}$. Set $\tilde{w} := \sigma_\ell(w)$. Then:
- Since $f_w(\ell) \ge f_w(0) = 0$, $2^\ell \ge 3^{k_\ell}$. If $\ell \ge 1$, minimality of $\ell$ gives $f_w(\ell) > f_w(\ell - 1)$, forcing $w_{\ell - 1} = 0$ and hence $k_\ell \le \ell - 1$. Clearly $K - k_\ell \le S - \ell$. Moreover, if $2^S < 2 \cdot 3^K$ (so $\delta < 1$), then $w_\ell = 1$ (if $\ell < S - 1$, $w_\ell = 0$ gives $f_w(\ell + 1) = f_w(\ell) + 1 > f_w(\ell)$; if $\ell = S - 1$, $w_{S - 1} = 0$ gives $f_w(S - 1) = \delta - 1 < 0 = f_w(0)$), so $\tilde{w}_0 = 1$ and $k_\ell \le K - 1$. Thus $(\ell(w), k_{\ell(w)}(w)) \in \mathcal{P}(K, S)$.
- For every $s \in \{0, \dots, S - 1\}$: if $0 \le s < S - \ell$, then $f_{\tilde{w}}(s) = f_w(\ell + s) - f_w(\ell) \le 0$; if $S - \ell \le s < S$, writing $t' = \ell + s - S \in \{0, \dots, \ell - 1\}$ gives $f_{\tilde{w}}(s) = \delta + f_w(t') - f_w(\ell) \le \delta$. Hence at every `1`-position $s = \tilde{a}_j$ of $\tilde{w}$ ($0 \le j \le K - 1$, where $K_{\tilde{a}_j}(\tilde{w}) = j$):
  $$\tilde{a}_j - j\log_2 3 \;\le\; \max(0, \delta) \;\Longrightarrow\; 3^{K - 1 - j} 2^{\tilde{a}_j} \;=\; 3^{K - 1} 2^{\tilde{a}_j - j\log_2 3} \;\le\; \frac{1}{3}\max(2^S, 3^K).$$
  Summing over $j = 0, \dots, K - 1$ yields the universal peak-rotated ceiling
  $$0 \;<\; Q(\tilde{w}) \;\le\; \frac{K}{3} \max(2^S, 3^K).$$

Finally, partition $\mathcal{F}_r = \bigsqcup_{(\ell, k) \in \mathcal{P}(K, S)} \mathcal{F}_r(\ell, k)$ by $(\ell(w), k_{\ell(w)}(w))$. For each fixed $(\ell, k)$, $\sigma_\ell$ is a bijection on $\mathcal{W}(K, S)$, and $Q$ is strictly $\mathbb{Z}$-injective on $\mathcal{W}(K, S)$, so $w \mapsto Q(\sigma_\ell w)$ injects $\mathcal{F}_r(\ell, k)$ into integers in $(0, \frac{K}{3}\max(2^S, 3^K)]$ congruent to the single residue $2^{-\ell} 3^k r \pmod M$. At most $\lceil \frac{K \max(2^S, 3^K)}{3 M} \rceil$ such integers exist. Summing over $(\ell, k) \in \mathcal{P}(K, S)$ proves (1). For (2), every $w$ in the $d_0$-coset maps under $\sigma_{\ell(w)}$ to a peak-rotated $\tilde{w}$ with $(|D|/d_0) \mid Q(\tilde{w})$ and $Q(\tilde{w}) \le \frac{K}{3}\max(2^S, 3^K)$, and each $\tilde{w}$ has at most $S$ cyclic preimages $w = \sigma_{-\ell}(\tilde{w})$. $\square$

### Corollary 1.2 (Linear-Floor Moments, True Square-Root $L^2$-Fourier Cancellation, Full-Entropy Image, & Polynomial Non-Coalescence Rigidity) `[P]`
Let $B(K, S) := |\mathcal{P}(K, S)| \cdot \lceil \frac{K \max(2^S, 3^K)}{3 |D|} \rceil = O(S^{\mu + 3})$. For every $1 \le K < S$ with $D = 2^S - 3^K \ne 0$:
1. **(Exact Linear-Floor Additive Energy & All Higher Moments):**
   $$M_2(D) \;\le\; B(K, S) \cdot N \;=\; O(S^{\mu + 3} N) \;=\; N^{1 + o(1)}, \qquad M_k(D) \;\le\; B(K, S)^{k - 1} N \;=\; O_k\!\big(S^{(\mu + 3)(k - 1)} N\big) \;\;(\forall k \ge 2).$$
2. **(Unconditional Full Square-Root $L^2$-Fourier Cancellation):** By Parseval ($\frac{1}{|D|}\sum_{h=1}^{|D|-1}|F_D(h)|^2 = M_{2, 1}(D) - N_1^2/|D| \le B(K, S) N_1$):
   $$\operatorname{RMS}_{h \ne 0} |F_D(h)| \;\le\; \sqrt{B(K, S)} \cdot \sqrt{N_1} \;=\; O\!\big(S^{(\mu + 3)/2} \sqrt{N_1}\big) \;=\; N_1^{\mathbf{1/2} + o(1)} \qquad \big(\text{exponent } \mathbf{0.474978\,S}\big).$$
3. **(Full-Entropy Image Size):**
   $$\big|\operatorname{Im}(Q_1 \bmod D)\big| \;\ge\; \frac{N_1}{\max_r N_{D, 1}(r)} \;\ge\; \frac{N_1}{B(K, S)} \;=\; \Omega\!\big(S^{-(\mu + 3)} N_1\big) \;=\; N_1^{\mathbf{1} - o(1)} \qquad \big(\text{exponent } \mathbf{0.949956\,S}\big).$$
4. **(Unconditional Polynomial Non-Coalescence Rigidity on $\mathcal{Q}_r$):** For **every** integer pair $(n_0, y_0) \in \mathbb{Z}^2$,
   $$\#\Big\{q \in \mathbb{Z} \;:\; n_0 + q \in [0, 2^S),\;\; K_S(n_0 + q) = K,\;\; T_3^S(n_0 + q) = y_0 + q\Big\} \;\le\; B(K, S) \;=\; O(S^{\mu + 3}).$$
   *(Proof: Every such $q$ obeys $3^K(n_0 + q) + Q(w(n_0 + q)) = 2^S(y_0 + q)$, hence $Q(w(n_0 + q)) \equiv 2^S y_0 - 3^K n_0 \pmod{|D|}$; by Bernstein's $S$-bit bijection $\Phi_{3, S}$, distinct $q$ yield distinct words in a single fiber $\mathcal{F}_r$.)*

### Exact Verification & Five-Level Multiplicity Ladder (`exp1` & `exp2`, `[C]`)
Exhaustive C11 verification over all `8,487,003` words of `(7, 11)`, `(12, 19)`, `(17, 27)` and big-integer verification across large convergents up to `(665, 1054)` (`|D| \approx 2^{1039.5}`) confirm **`0` congruence errors, `0` $Q(\tilde{w})$ ceiling violations, and `0` $\tilde{w}_0 \ne 1$ violations**:

| $(K, S)$ | $\log_2 |D|$ | Level 0 ($\log_2 N$) | Level 1 (Fixed Pref.) | Level 2 (Kraft) | Level 3 (`0.2215 S`) | **Level 4 (`Thm 1.1`, NEW)** | **`r = 0` (`Thm 1.1`)** | Gain vs Level 3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `(17, 27)` | `22.28` | `23.01` | `14.67` | `11.56` | `5.98` | `13.86` (`14,850`) | `11.98` | small-$S$ crossover |
| `(41, 65)` | `58.54` | `58.46` | `30.44` | `23.98` | `14.40` | `19.26` (`630,000`) | `16.25` | beats Kraft (`23.98`) |
| `(190, 301)` | `297.74` | `281.47` | `114.41` | `90.14` | `66.67` | **`22.78`** (`7.18M`) | **`17.63`** | **`-43.89 bits` ($1.6 \times 10^{13}\times$)** |
| `(306, 485)` | `475.07` | `455.99` | `188.93` | `148.86` | `107.43` | **`31.36`** (`2.76B`) | **`25.53`** | **`-76.07 bits` ($8.1 \times 10^{22}\times$)** |
| `(665, 1054)` | `1039.52` | `995.96` | `403.48` | `317.90` | `233.47` | **`39.26`** (`6.59e11`) | **`32.32`** | **`-194.21 bits` ($2.9 \times 10^{58}\times$)** |

---

## 2. General-Modulus Sub-$2^S$ Additive Energy ($M \nmid D$) via 4-Interval Dyadic-Shell Stratification & Lagrangian Dual Certification

When $M \nmid D$, the cyclic-shift congruence $2^\ell Q(\sigma_\ell w) \equiv 3^{k_\ell} Q(w) \pmod M$ fails, so Theorem 1.1 does not apply. Nevertheless, refining the dyadic-shell bucket decomposition breaks the $2^S$ additive-energy barrier unconditionally for **every** coprime modulus $M \ge c \cdot 2^S S^{-\mu}$:

### Theorem 2.1 (4-Interval Refined Dyadic-Shell Moment Bounds for Arbitrary Moduli $M$) `[P][C]`
Let $K / S = \alpha + O(1/S)$ ($\alpha = 1/\log_2 3$), and let $M \ge c \cdot 2^S S^{-\mu}$ satisfy $\gcd(M, 6) = 1$ (without requiring $M \mid D$). Partition $\mathcal{W}(K, S)$ into $\mathcal{B}_0 = \{w : Q(w) \le M\}$ and $T = O(S^5)$ disjoint buckets $\mathcal{B}(u, t_1, k_1, k_L, z_s)$ where:
- $2^{u-1} M < Q(w) \le 2^u M$ ($u \ge 1$), with dominant term index $(t_1, k_1)$ satisfying $t_1 - k_1 \log_2 3 > u - 1 - \delta_M$ ($\delta_M = O(\log S)$);
- $u_0 := \min(u, t_1)$ (so $0 \le u - u_0 \le \delta_M + 1$, giving $O(S^{O(1)})$ multiplicity per prefix $[0, u_0)$) and $k_L := |w_{[0, u_0)}|_1$;
- $k'_R := \lceil u / \log_2 3 \rceil$, $\tilde{k}_R := \min(k'_R, K - k_1)$, and $z_s$ is the exact number of zeros in the suffix $s(w) = w_{[p_R, S)}$ beginning at the $\tilde{k}_R$-th `1` from the right ($p_R \ge t_1$).

Then $[0, u_0)$, $[u_0, t_1)$, $[t_1, p_R)$, $[p_R, S)$ form an **exact pairwise-disjoint partition** of $[0, S)$, every bucket obeys $\max_r |\mathcal{F}_r \cap \mathcal{B}_j| \le S^{O(1)} \min\!\big(\binom{u_0}{k_L},\; \binom{\tilde{k}_R + z_s}{\tilde{k}_R}\big)$, and Hölder's inequality gives
$$M_k(M) \;\le\; S^{O(k)} \cdot 2^{\psi_k^* S} \qquad (\forall\, k \ge 2),$$
where $\psi_k^*$ is certified globally (zero local-optimum risk) via the separable Lagrangian dual $\min(b_L, b_R) \le t\, b_L + (1 - t)\, b_R$ (`exp2_peak_scaling_and_4int_dual.py`, `[C]`):

| Moment $k$ | Prior $M_k$ Exponent (`2^S` / Peak-Balance) | **4-Interval Dual Certificate $\psi_k^*$ `[P][C]`** | Primal Check (Gap) | Dual Weight $t^*$ | Saving vs Prior |
|---:|---:|---:|---:|---:|---:|
| **$2$** | `1.000000 S` | **`0.993848 S`** (`< 1`!) | `0.993832 S` (`1.6e-5`) | `0.5522` | **`-0.006152 S`** |
| **$3$** | `1.143043 S` | **`1.105753 S`** | `1.105738 S` (`1.6e-5`) | `0.5752` | **`-0.037290 S`** |
| **$4$** | `1.348362 S` | **`1.257943 S`** | `1.256658 S` (`1.3e-3`) | `0.5832` | **`-0.090419 S`** |
| **$5$** | `1.566417 S` | **`1.434044 S`** | `1.433500 S` (`5.4e-4`) | `0.5868` | **`-0.132373 S`** |
| **$10$** | `2.665151 S` | **`2.457448 S`** | `2.457435 S` (`1.3e-5`) | `0.5862` | **`-0.207703 S`** |
| **$20$** | `4.874171 S` | **`4.652994 S`** | `4.652431 S` (`5.6e-4`) | `0.5809` | **`-0.221177 S`** |

In particular, even for arbitrary non-divisor moduli $M \nmid D$ with $M \approx 2^S$, $M_2(M) \ll 2^{(1 - 0.00615) S}$ breaks the $2^S$ barrier, giving strictly sub-half-entropy Fourier cancellation $\operatorname{RMS}_{h \ne 0}|F_M(h)| \le S^{O(1)} 2^{0.496924 S}$ and image size $\ge c S^{-O(1)} 2^{0.906063 S}$.

**Exact Structural Sharpness for $M \nmid D$ (`[P][R]`):** On a bucket $\mathcal{B}_j$, write $Q(p, m, s) = A(p) + B(m) + C(s)$ over $P \times M_{\mathrm{mid}} \times S_R$ ($|P| = |S_R| = L = 2^{0.0834 S}$ at the $k = 2$ saddle). An adversarial middle map $M_{\mathrm{mid}} = M_0 \times \{1, \dots, L\}$ with $B(m_0, i) = B_0(m_0) - A(p_i) - C(s_i)$ keeps both $A + B$ and $B + C$ strictly injective mod $M$ yet collapses $L$ triples per $m_0$ onto $B_0(m_0) \pmod M$, saturating $M_2^{(j)} = |\mathcal{B}_j| \cdot L$. Thus `0.993848 S` is the exact ceiling of black-box two-sided Archimedean injectivity when $M \nmid D$.

---

## 3. Exact Anatomy of $\mathcal{Q}_r$, $(2, 3)$-Adic Pair Laws, & Refutation of Naive Small-Gap Non-Coalescence

Write $M_2(D) = N + 2 \sum_{m \ge 1} R(m)$, where $R(m) := \#\{(w_1, w_2) \in \mathcal{W}(K, S)^2 : Q(w_2) - Q(w_1) = m |D|\}$. Under Bernstein's bijection, $R(m)$ counts $n \in [0, 2^S)$ with $K_S(n) = K_S(n + m) = K$ and $T_3^S(n + m) - T_3^S(n) = m$ (up to wrap-around).

### Theorem 3.1 (Exact $(2, 3)$-Adic Valuation Laws & Small-Gap Non-Coalescence Audit) `[P][C][R]`
1. **(Exact Pair Valuation Laws `[P][C]`):** For every colliding pair $(w_1, w_2)$ with $Q(w_2) - Q(w_1) = m |D|$ ($m \ge 1$):
   $$v_2(m) \;=\; \mathrm{lcp}(w_1, w_2) \quad (\text{exact equality!}), \qquad v_3(m) \;\ge\; k_R(w_1, w_2),$$
   where $k_R(w_1, w_2)$ is the number of `1`s strictly after the rightmost differing bit. *(Proof: at $A = \mathrm{lcp}(w_1, w_2)$, $Q(w_2) - Q(w_1) \equiv \pm 3^{K-1-k_L} 2^A \pmod{2^{A+1}}$, and $Q(w_2) - Q(w_1) = 3^{k_R}(H(v_2) - H(v_1))$; since $\gcd(D, 6) = 1$, both follow immediately.)* Verified across all **`6,933,865`** colliding pairs at `(7, 11)`, `(12, 19)`, `(17, 27)` with **`0` mismatches and `0` violations**.
2. **(Refutation of Naive Consecutive-Gap Exclusion `[C][R]`):** Consecutive slope-$+1$ pairs ($q_2 - q_1 = 1$, zero coalescence for all $S$ steps) occur abundantly for **both** signs of $D$ once $S \ge 21$:
   - `(17, 27)` ($D = +5{,}077{,}565$): **`R(1) = 2,642`** (`R(1..6) = [2642, 12316, 22022, 20408, 7005, 32377]`, showing strong amplification at multiples of `2` and `3` matching (1)); e.g., at $r = 2$, $n_1 = 52{,}091{,}518$ and $n_2 = 52{,}091{,}519$ jump to separation $5.2 \times 10^7$ at $t = 1$, hit separation `1` three times at intermediate steps ($t = 13, 25$ and endpoint $t = 27$) without coalescing!
   - `(14, 22)` ($D = -588{,}665 < 0$): **`R(1) = 66`** (while `(7, 11)` and `(12, 19)` have `R(1) = 0` solely because tiny $|D|$ sits far below typical $\mathrm{lcp}=0, k_R=0$ gaps).

---

## 4. Front 2: Universal Full-$3x+1$ Valley Recurrence, $2$-Adic Bugeaud–Laurent Defect Law, & Exact Mersenne-Valley LTE Death Law

### Theorem 4.1 (Universal Full-$3x+1$ Valley Recurrence & Two-Step Bugeaud–Laurent Defect Law) `[P][C]`
1. **(Exact Universal Recurrence of Full $3x + 1$ `[P][C]`):** Write every odd iterate of full $3x + 1$ as a valley $u_i = 2^{r_i} m_i - 1$ ($r_i = v_2(u_i + 1) \ge 1$, $m_i \ge 1$ odd). After $r_i$ consecutive `(3x+1)/2` steps, $3^{r_i} m_i - 1 = 2^{z_i} u_{i+1}$ ($z_i \ge 1$, $u_{i+1} = 2^{r_{i+1}} m_{i+1} - 1$ odd), yielding the exact $S$-unit transition identity
   $$2^{r_{i+1} + z_i} m_{i+1} \;-\; 3^{r_i} m_i \;=\; 2^{z_i} - 1.$$
   Verified across **`3,060,780`** transitions on $[3, 2^{19})$ with **`0` errors** (`exp3_adelic_golden_mean.c`).
2. **(Unconditional Two-Step Valley-Defect Law for Full $3x + 1$ and $\Sigma_{\mathrm{no}\,00}$ `[P]`):**
   Applying Bugeaud–Laurent (1996) ($2$-adic linear forms in two logarithms) to $r_{i+1} + z_i = v_2(3^{r_i} m_i + (2^{z_i} - 1))$ gives an absolute effective constant $C_2 > 0$ such that for every transition of full $3x + 1$:
   $$r_{i+1} + z_i \;\le\; C_2 \cdot \max(\ln m_i,\; z_i \ln 2,\; 1) \cdot \big(\ln \max(r_i, 3)\big)^2 \quad \Longrightarrow \quad \big(\log_2(u_i + 1) - r_i\big) + z_i \;\ge\; \frac{c_2(r_{i+1} + z_i)}{(\ln \max(r_i, 3))^2}.$$
   *(Empirically across all `3,060,780` transitions, the ratio $(r_{i+1}+z_i)/(\max(\log_2 m_i, z_i, 1)(\log_2(r_i+2))^2)$ never exceeds `0.6858`, attained at $u = 9 \to 7$.)*
   Inside the **Golden-Mean subshift** $\Sigma_{\mathrm{no}\,00}$ ($u_i = 2^{r_i + 1} m_i - 1$, $3^{r_i} m_i - 1 = 2^{2 s_i} n_i$, $2^{r_{i+1} + 2 s_i} m_{i+1} - 3^{r_i + s_i} m_i = 4^{s_i} - 3^{s_i}$), two successive applications of Bugeaud–Laurent (first to $2 s_i = v_2(3^{r_i} m_i - 1)$, then to $r_{i+1} + 2 s_i = v_2(3^{r_i + s_i} m_i + (4^{s_i} - 3^{s_i}))$ with $A_i = 4^{s_i} - 3^{s_i}$ of log-height $\le 2 s_i \ln 2$) **eliminate $s_i$ completely**:
   $$2 s_i \;\le\; C_2 (\ln m_i + 1) (\ln \max(r_i, 3))^2, \qquad r_{i+1} \;\le\; C_{\mathrm{GM}} (\ln m_i + 1) (\ln \max(r_i, 3))^4.$$
   Consequently, **no** divergent orbit in $\Sigma_{\mathrm{no}\,00}$ can have sub-exponential odd part $\log_2 m_i = o(r_i / (\ln r_i)^4)$ along two consecutive long `1`-runs, nor sustain maximal-exponent growth $\log_2 u_{i+1} \ge (\log_2 3 - o(1/(\ln\log_2 u_i)^4))\log_2 u_i$ across consecutive valleys.

### Theorem 4.2 (Exact Mersenne-Valley LTE Death Law in $\Sigma_{\mathrm{no}\,00}$) `[P][C]`
For a Mersenne valley $u_i = 2^{r_i + 1} - 1$ ($m_i = 1$, $r_i \ge 1$), the peak $v_i = 2 \cdot 3^{r_i} - 1$ satisfies $v_2(v_i - 1) = 1 + v_2(3^{r_i} - 1)$. By Lifting The Exponent (LTE):
- If $r_i$ is odd, $v_2(v_i - 1) = 2$ (even), forcing **immediate exit** from $\Sigma_{\mathrm{no}\,00}$ onto $5 \pmod 8$.
- If $r_i$ is even, $v_2(v_i - 1) = v_2(r_i) + 3$, which is odd ($= 2 s_i + 1$) **if and only if $v_2(r_i) = 2 k \ge 2$ is even** (i.e., $r_i = 4^k d$, $k \ge 1$, $d$ odd — exact asymptotic density **$\sum_{k \ge 1} \frac{1}{2} 4^{-k} = \frac{1}{6}$**!), in which case $s_i = k + 1 \le \frac{1}{2}\log_2 r_i + 1$ and Bugeaud–Laurent forces $r_{i+1} = O((\ln r_i)^3)$ and immediate odd-part explosion $m_{i+1} \ge u_i^{\log_2 3 - o(1)}$.
*(Verified for $r_i = 1 \dots 200$ in `exp4_front2_theorems.py`: exactly `33/200` survivors, `167/200` immediate exits, `0` errors.)*

---

## 5. Simultaneous $(2, 3, \infty)$ Supercritical Cantor Coupling: Exact Threshold, Census, & Honest Barrier Diagnosis

Inside $\Sigma_{\mathrm{no}\,00}$, a word with $f_1$-fraction $p_1 \in (2 - \log_2 3, 1]$ has supercritical drift $+ (p_1 - 0.4150375)$ bits/odd-step, forward $2$-adic Hausdorff dimension $d_2(p_1) = \frac{H_2(p_1)}{2 - p_1}$, and backward $3$-adic Hausdorff dimension $d_3(p_1) = \frac{H_2(p_1)}{\log_2 3}$ under the exact injective dual $(U_3, G)$.

### Theorem 5.1 (Exact Supercritical Dimension-Sum Thresholds & Multi-Branch Mahler $Z$-Number Equivalence) `[P][C][R]`
1. **(Exact Dimension-Sum Thresholds `[P][C]`):**
   - For $3x + 1$: $d_2(p_1) + d_3(p_1) < 1 \iff p_1 > p_1^* = \mathbf{0.82196121}$ (drift $> +0.406924$ bits/odd-step; $d_2 = 0.573638$, $d_3 = 0.426362$), and $d_2(p_1) + \log_3 2 < 1 \iff p_1 > \mathbf{0.92113195}$.
   - Control $5x + 1$: $d_2(p_1) + d_5(p_1) < 1 \iff p_1 > \mathbf{0.74889227}$, and $d_2(p_1) + \log_5 2 < 1 \iff p_1 > \mathbf{0.82503645}$.
2. **(Exact Simultaneous $K_2^{(p_1)} \cap K_3^{(p_1)}$ Census Through $J = 13$, $3^{13} = 1{,}594{,}323$ `[C]`):**
   In `exp3_adelic_golden_mean.c`, enumerating every odd $y \in [1, q^J)$ surviving $J$ backward dual steps $G^J$ and $M = \lfloor J \log_2 q \rfloor$ forward shortcut bits in $\Sigma_{\mathrm{no}\,00}$:
   - **$3x + 1$ ($J = 5 \dots 13$):** Full Golden-Mean intersection $|K_2 \cap K_3^{(J)}|$ grows from `9` ($J=5$) to **`43`** ($J=13$, matching $d_2 + d_3 = 1.325 > 1$), whereas at $p_1 \ge 0.75$ and at the supercritical threshold $p_1 \ge 0.822$, **`|K_2^(p1) cap K_3^(p1)| = 0` for EVERY $J = 5 \dots 13$** (out of `189` and `46` backward survivors at $J = 13$).
   - **$3x - 1$ ($J = 5 \dots 13$):** Identical growth (`3 -> 47`) for full Golden-Mean, and **exact unique hit `{1}`** (fixed point of $f_1$) at $p_1 \ge 0.75$ and $p_1 \ge 0.822$.
   - **$5x + 1$ ($J = 5 \dots 8$, $5^8 = 390{,}625$):** **`0` hits** at $p_1 \ge 0.75$ and $p_1 \ge 0.822$ across all $J = 5 \dots 8$.
3. **(Exact Multi-Branch Mahler $Z$-Number Equivalence & Honest Barrier Diagnosis `[P][R]`):**
   Every supercritical linear-drift orbit ($K_v \log_2 3 - v \ge c v - C$, $c > 0$) has convergent real limit $\xi(n) := n + \sum_{j=0}^\infty 2^{a_j} 3^{-j-1}$ with $\frac{3^J}{2^{a_J}}\xi(n) - u_J = \eta_J := \sum_{k=0}^\infty 2^{a_{J+k} - a_J} 3^{-k-1}$ (on the strictly increasing subshift $\Sigma_{\mathrm{GM}, s=1}$ forbidding $f_2^2$, exact envelope $1 < \eta_J < 7$, verified to `1e-12`).
   - **Why Shmerkin (2019) / Wu (2019) & Fourier Do Not Close $K_2^{(p_1)} \cap K_3^{(p_1)} \cap \mathbb{N}$ (`[R]`):**
     (i) Shmerkin/Wu controls Hausdorff dimension of $\times 2, \times 3$-invariant subsets of $\mathbb{R}/\mathbb{Z}$ (most-significant Archimedean digits), whereas $K_2 \subset \mathbb{Z}_2$ and $K_3 \subset \mathbb{Z}_3$ live in distinct $p$-adic completions (least-significant digits) and $\mathbb{Z}$ already has Hausdorff dimension `0`; even in $[0, 1]$, $\dim_H(A) + \dim_H(B) < 1$ never rules out integer points (Erdős's 1979 conjecture on $2^n$ vs ternary Cantor set $C_3$ has $\dim = 0 + 0.6309 < 1$ and remains open).
     (ii) Parseval on $\mathbb{Z}/(2^M 3^J)\mathbb{Z}$ yields only $|\mathcal{A}_2 \cap \mathcal{A}_3| \le \sqrt{|\mathcal{A}_2||\mathcal{A}_3|}$, which is strictly weaker than $\min(|\mathcal{A}_2|, |\mathcal{A}_3|)$.
     (iii) The $5x + 1$ control has the identical supercritical $d_2(p_1) + d_5(p_1) < 1$ regime ($p_1 > 0.7489$) and identical Mahler $Z$-number structure, confirming that closing supercritical linear-drift orbits requires genuinely new Diophantine input beyond dimensional counting.

---

## 6. The Surviving Frontier (`[H]`)

| Problem | Previous Unconditional State | **New Unconditional State (`[P][C]`)** | Exact Remaining Gap (`[H]`) |
|---|---|---|---|
| **Max Fiber $\max_r N_D(r)$** | $S^{O(1)} 2^{0.221507 S}$ ($< N^{1/4}$) | **$O(S^{\mu + 3})$ (`0.000000 S` exponent!)** | Purely polynomial: $O(S^{10.62}) \to K = \alpha S$ |
| **Additive Energy $M_2(D)$** | $C S^\mu 2^S$ ($N^{1.0527}$) | **$O(S^{\mu + 3} N) = N^{1 + o(1)}$** (`0.949956 S`) | Polynomial factor $O(S^{\mu + 3}) \to O(1)$ |
| **$L^2$-Fourier RMS $|F_D(h)|$** | $C S^{\mu/2} 2^{S/2}$ ($N_1^{0.5263}$) | **$O(S^{(\mu+3)/2} \sqrt{N_1}) = N_1^{1/2 + o(1)}$** | True square-root barrier achieved up to $S^{5.31}$! |
| **Image Size $|\operatorname{Im}(Q_1 \bmod D)|$** | $\Omega(S^{-\mu-1} 2^{0.899911 S})$ | **$\Omega(S^{-(\mu+3)} N_1) = N_1^{1 - o(1)}$** | Polynomial factor $S^{-(\mu + 3)} \to c$ |
| **General Moduli $M_2(M)$ ($M \nmid D$)** | $C S^\mu 2^S$ (`1.000000 S`) | **$S^{O(1)} 2^{0.993848 S}$ (`-0.00615 S`)** | Additive structure of middle block $B(m) \bmod M$ |
| **Supercritical Divergent Orbits** | Unbounded $r_i, s_i$, no odd-part floor | **Two-step defect $r_{i+1} \le C(\ln m_i + 1)(\ln r_i)^4$; LTE density-$1/6$ Mersenne death** | Generic supercritical linear drift with $m_i \ge 2^{c r_i}$ (multi-branch Mahler $Z$-number wall) |

**Single Highest-Leverage Next Step (`[H]`):**
Theorem 1.1 just collapsed the **entire exponential chasm** between unconditional fiber bounds and `(H_max)` (effective finiteness of all primitive $3x + 1$ cycles!) down to a **purely polynomial factor**: $N_D(0) \le S \cdot B_0$ ($O(S^{\mu + 2})$) and $\max_r N_D(r) \le |\mathcal{P}(K, S)| \cdot B_0$ ($O(S^{\mu + 3})$), where $B_0 = \lceil \frac{K \max(2^S, 3^K)}{3 |D|} \rceil$ counts integers $Q(\tilde{w}) \equiv r' \pmod{|D|}$ in $(0, \frac{K}{3}\max(2^S, 3^K)]$ with $\tilde{w} \in \mathcal{W}_{\mathrm{peak}}(K, S)$. Notice that on $\mathcal{W}_{\mathrm{peak}}(K, S)$ itself, the quotient $q(\tilde{w}) = Q(\tilde{w})/|D| \le B_0$ is already **polynomial** in $S$! The sharpest unblocked attack now is **Polynomial-Height Cycle / Peak-Word Rigidity**: proving that inside the tiny polynomial window $Q(\tilde{w}) \le \frac{K}{3}\max(2^S, 3^K)$, the number of peak-rotated words hitting a fixed residue $r' \bmod |D|$ is **$o(B_0)$** (or directly $< 1$ at `r = 0`, using the exact $2$-adic lifting / non-stammering discrepancy of $\tilde{w}$ at polynomial height $y_{\min} \le B_0$ where $y_{\min}$ has only $O(\log S)$ bits!!).

---

## 7. Reproducible Verification Ledger `[C]`

All computational artifacts compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11` and execute under `ulimit -v 240000` and `timeout 12s` per stage via `replay.sh`:
- `exp1_cyclic_peak_and_Qr.c`: Exhaustive verification of Theorem 1.1 (`0` congruence, ceiling, and $\tilde{w}_0$ errors across `8,487,003` words at `(7, 11)`, `(12, 19)`, `(17, 27)`), exact $(2, 3)$-adic pair valuation laws across `6,933,865` colliding pairs (`0` errors), exact `R(1..6)` gap spectra, explicit `gap = 1` non-coalescence trace at `(17, 27)`, and direct `R(1) = 66` check at `(14, 22)` ($D < 0$).
- `exp2_peak_scaling_and_4int_dual.py`: Exact big-integer verification of Theorem 1.1 up to `(665, 1054)` (`|D| \approx 2^{1039.5}`, `0` errors) with full 5-level multiplicity ladder comparison, plus exact separable Lagrangian dual certification of Theorem 2.1 for $k = 2, 3, 4, 5, 10, 20$ ($\psi_2^* = 0.993848 < 1$, primal-dual gap `1.6e-5`).
- `exp3_adelic_golden_mean.c`: Exact verification of the universal full-$3x+1$ valley recurrence across `3,060,780` transitions on $[3, 2^{19})$ (`0` errors, max Bugeaud–Laurent ratio `0.6858`), plus exhaustive simultaneous $K_2^{(p_1)} \cap K_3^{(p_1)}$ census through $J = 13$ ($3^{13} = 1{,}594{,}323$) for $3x \pm 1$ and $J = 8$ ($5^8 = 390{,}625$) for $5x + 1$.
- `exp4_front2_theorems.py`: Exact computation of supercritical dimension-sum thresholds ($p_1^* = 0.82196121$ for $3x+1$, `0.74889227` for $5x+1$), exact Mersenne-valley LTE verification for $r = 1 \dots 200$ (`33/200` exact survivors, `0` errors), and exact Mahler $Z$-number envelope verification ($1 < \eta_J < 7$, `0` errors).
- **Total Replay Runtime (`replay.sh`):** **`8.54 s`** (`< 15 s`), **`0` errors**, **`0` warnings**, **`0` repository edits**.


---

## Part II (`Wave 224-Neon-C`, `Test 575`): Backwards Forced-Divergence Disproof Engine & Component-Minimum Sieve

# Backwards Forced-Divergence Engines, Conservation Laws, and Component-Minimum Obstructions for the $3x+1$ Map

**Epistemic Tags:** `[P]` Proved rigorously · `[C]` Computed & independently verified (exact arithmetic) · `[R]` Refuted / ruled out · `[H]` Heuristic / stochastic benchmark

---

## Executive Summary

We attack the divergence half of the Collatz conjecture in reverse: instead of brute-forcing forward trajectories up to $2^{71}$, we build exact arbitrary-precision backwards-forcing engines across $32$ to $512$ bits to engineer extreme upward excursions ($G(n)/\log_2 n$ and $\log M(n)/\log n$) for the compressed map $T_{3,1}(n) = n/2$ (even) or $(3n+1)/2$ (odd), contrast them head-to-head against $T_{3,-1}$ and the supercritical map $T_{5,1}$, and prove exact structural obstructions governing both backward forcing and the global minimum $x_{\min}$ of any hypothetical divergent connected component.

**Headline Results:**
1. **Exact Peak & Glide Excursions Across 32–512 Bits `[C]`:** Using an exact $O(d)$-addition modular inversion formula for $\Phi_m(w)$ and $T^m(\Phi_m(w)) \bmod 2^{64}$ paired with a 16-bit Collatz lookup table (64 exact post-horizon steps in 4 lookups), we break the $2^m-1$ ceiling ($\log M/\log n = \log_2 3 \approx 1.58496$) at **every** scale from 32 to 512 bits—exceeding the Lagarias–Weiss asymptotic limit $2.0$ at 32 bits (`peak = 2.09873`, `G/log2 n = 12.9666`), reaching `peak = 1.87031` and `G/log2 n = 8.9159` (`G = 525`) at 64 bits, `peak = 1.72305` (`log2 M = 216.21`) and `G/log2 n = 6.8957` (`G = 791`) at 128 bits, `peak = 1.64633` (`G = 1365`) at 256 bits, and `peak = 1.61516` (`log2 M = 825.42`, `G = 2555`, `G/log2 n = 5.0148`) at 512 bits. All 25 hex records are independently verified to the last bit in arbitrary-precision Python.
2. **Exact Jacobian / Liouville Backward-Tree Wall `[P]` + `[C]`:** For any odd $a \ge 3$, backward multiplicity per fixed target $y_0$ at depth $k$ and odd-fraction $p$ satisfies the exact conservation identity
   $$\mu_{\mathrm{bwd}}(k, p) = \frac{\binom{k}{pk}}{a^{pk}} = 2^{-k I_{\mathrm{bits}}(p) - \Delta}, \qquad \Delta := k(p \log_2 a - 1).$$
   Because $I_{\mathrm{bits}}(p) = 1 - H_2(p) \ge 0$, **the shrinking cone ($\Delta > 0$) of any single fixed seed $y_0$ is exponentially subcritical even for $5x+1$**, while a pool of $B$ seeds shrinks at most $\Delta_{\max} \approx \log_2 B / (1 + \theta^*)$ bits ($\theta^* = 1$ for $3x+1$, predicting $5.00$ bits for $B = 1024$; observed: $5.02$ bits).
3. **Exact Finite-Budget Steering Trade-Off Law & MITM Suboptimality `[P]` + `[C]`:** For $m$-bit integers with Stage-1 odd-density $p_1$, the unconstrained peak gain is $\Delta_{\mathrm{tot}}(p_1) = m(p_1 \log_2 3 - 1 + H_2(p_1))$, which is **strictly maximized at the Lundberg tilt $p_1^* = 3/4$** where $\Delta_{\mathrm{tot}}(3/4) = m$ identically ($\log M/\log n = 2$). Under a finite evaluation budget $N = 2^b$, optimal steering chooses the largest $p_1$ with $\binom{m}{p_1 m} \ge N$, and single-stage optimal-weight steering with post-horizon runout strictly dominates single-collision 2-stage Meet-in-the-Middle (MITM) at the same budget because forward runout automatically samples at $p_2^* = 3/4$ (efficiency $1.000$ bit/bit) whereas $k_2 = 2b$ MITM is locked to $p_2 \approx 0.86$ (efficiency $\approx 0.74$ bit/bit).
4. **Component-Minimum Obstruction & Exact Binary-Run Coalescence Theorem `[P]` + `[C]`:** Let $x_0 = \min \mathcal{C}$ be the global minimum of any connected component $\mathcal{C}$ of $T_{3,1}$. Because $2^k x_k = 3^{a_k} x_0 + C(w_{0..k-1})$, the spine residue $x_k \bmod 3^{a_k}$ is **completely independent of $x_0$**, turning off-spine backward minimality ($b_{\mathrm{odd}} \le a_k$) into a **purely $2$-adic sieve**. Combined with the root constraint $x_0 \not\equiv 2 \pmod 3$, this eliminates **$61.13\%$** of all classical Terras–Garner forward-minimal residue classes at depth $k = 28$ (`2,054,885` of `3,524,586` survive 2-adically; `38.87%` total). Furthermore, we prove the infinite exact coalescence identity
   $$T^{m+1}\!\left(\frac{x_0 - 1}{2}\right) = T^{m+2}(x_0) \quad \forall m \ge 1,\ \forall x_0 = 2^m(q+1)-1 \text{ with } 3^m(q+1) \equiv 1 \pmod 4,$$
   and prove **$a = 3$ is the unique odd integer $a \ge 3$** satisfying the run-coalescence equation $1 + 2^{r-1}(a-2) = a$ ($r = \operatorname{ord}_a(2)$).

---

## 1. Exact Mathematical Foundations

Fix the compressed generalized Collatz map $T_{a,b}$ on $\mathbb{Z}_{\ge 1}$ (for odd $a \ge 3$, $b \in \{\pm 1\}$):
$$T_{a,b}(n) = \begin{cases} n/2 & n \equiv 0 \pmod 2, \\ (an + b)/2 & n \equiv 1 \pmod 2. \end{cases}$$
For $n \ge 2$, define:
- **Glide (compressed stopping time):** $G(n) := \min\{k \ge 1 : T^k(n) < n\}$ (or $\infty$ if no such $k$ exists),
- **Total stopping time:** $\sigma_\infty(n) := \min\{k \ge 0 : T^k(n) = 1\}$,
- **Peak value and peak exponent:** $M(n) := \max_{k \ge 0} T^k(n)$, with exponent $\beta(n) := \frac{\log M(n)}{\log n} = \frac{\log_2 M(n)}{\log_2 n}$.

### 1.1 Exact Large-Deviation Benchmarks (`[P]` for stochastic model, `[H]` for Collatz)

For an i.i.d. random walk with step $X_i \in \{\log_2(3/2), -1\}$ with probability $1/2$ each:
- **Drift:** $\mathbb{E}[X_i] = \frac{1}{2}\log_2(3/4) \approx -0.207519$ bits/step.
- **Zero-drift odd fraction:** $p_0(3) = \frac{1}{\log_2 3} \approx 0.630930$.
- **Glide Cramér rate:** $\delta_3 := I_{\mathrm{bits}}(0) = 1 - H_2(1/\log_2 3) = \mathrm{KL}(1/\log_2 3 \,\|\, 1/2) = 0.05004445\dots$ bits/step, giving the Lagarias–Weiss glide ratio benchmark
  $$\frac{1}{\delta_3} = 19.982227\dots$$
- **Lundberg / Cramér peak exponent:** The positive root $\theta^* > 0$ of $M(\theta) = \frac{3^\theta + 1}{2^{\theta+1}} = 1$ satisfies $3^1 + 1 = 2 \cdot 2^1$, hence **$\theta^* = 1$ identically** `[P]`. By Cramer–Lundberg duality, $\mathbb{P}(\max_k S_k \ge y) \asymp 2^{-\theta^* y} = 2^{-y}$, yielding the Lagarias–Weiss peak-exponent limit $\limsup \frac{\log M(n)}{\log n} = 1 + 1/\theta^* = 2$ `[H]`.
- **Contrast with $T_{5,1}$:** Drift is $+\frac{1}{2}\log_2(5/4) \approx +0.160964 > 0$, so $M_5(\theta) > 1$ for all $\theta > 0$ and $\theta^*_5 = 0$.

### 1.2 Exact $O(d)$-Addition $2$-Adic Steering Formula `[P]`

For any parity word $w \in \{0,1\}^m$ with $a = m - d$ ones and $d$ zeros at positions $0 \le z_0 < z_1 < \dots < z_{d-1} < m$, let $T_{3,1}^m(x) = (3^a x + C(w))/2^m$.

**Proposition 1 (Telescoping $C(w)$ and $O(d)$ Post-Horizon State) `[P]`:**
1. Splitting $[0,m)$ into $d+1$ maximal all-ones blocks and telescoping gives
   $$C(w) = 3^a - 2^m + \sum_{q=0}^{d-1} 3^{r_q} 2^{z_q}, \qquad r_q := a - (z_q - q).$$
2. The unique $m$-bit residue $n = \Phi_m(w) \in [0, 2^m)$ executing $w$ is $n = 2^m - R$, where
   $$S_{\mathrm{raw}} := 1 + \sum_{q=0}^{d-1} u_q(z_q) = c \cdot 2^m + R \quad (0 \le R < 2^m,\ c \in \{0,\dots,d\}),$$
   with precomputed table $u_q(z) := (3^{-(z-q)} 2^z) \bmod 2^m$.
3. Defining the precomputed 64-bit table $v_q(z) := \frac{3^a u_q(z) - 3^{r_q} 2^z}{2^m} \bmod 2^{64}$ (exact integer since $3^a u_q(z) \equiv 3^{r_q} 2^z \pmod{2^m}$), the post-horizon state $y = T^m(\Phi_m(w))$ satisfies the **exact** identity
   $$y \equiv (c + 1) 3^a - 1 - \sum_{q=0}^{d-1} v_q(z_q) \pmod{2^{64}}.$$

*Proof:* Substituting $\Phi_m(w) = (c+1)2^m - 1 - \sum_{q=0}^{d-1} u_q(z_q)$ into $3^a \Phi_m(w) + C(w)$ cancels $\pm 3^a$ identically:
$$3^a \Phi_m(w) + C(w) = \big((c+1)3^a - 1\big) 2^m - \sum_{q=0}^{d-1} \big(3^a u_q(z_q) - 3^{r_q} 2^{z_q}\big).$$
Dividing by $2^m$ and reducing modulo $2^{64}$ yields the result. $\square$

This eliminates **all** multi-limb multiplications from the inner loop: evaluating $n$ and the exact next 64 post-horizon Collatz steps (via four 16-bit LUT lookups on $y \bmod 2^{64}$) takes $d$ additions + 4 table lookups at any bit-width $m \le 512$.

---

## 2. Front 1: Backwards Forcing Engines & Record Excursions

### 2.1 Engine 1A — Backward Tree-Climbing Beam Search & The Jacobian Wall `[P]` + `[C]`

**Theorem 2 (Exact Jacobian / Liouville Conservation Law) `[P]`:**
For any odd $a \ge 3$, depth $k \ge 1$, and odd-fraction $p = r/k$:
$$\underbrace{\mu_{\mathrm{bwd}}(k,p)}_{\binom{k}{pk} a^{-pk}} = \frac{\mu_{\mathrm{fwd}}(k,p)}{J(k,p)} = 2^{-k I_{\mathrm{bits}}(p) - k(p \log_2 a - 1)}, \qquad I_{\mathrm{bits}}(p) := 1 - H_2(p) \ge 0.$$
Consequently:
1. For **every** $a \ge 3$ and **every** $p \ge 1/\log_2 a$ (the shrinking/neutral cone $J(k,p) \ge 1$), $\mu_{\mathrm{bwd}}(k,p) \le 2^{-k I_{\mathrm{bits}}(p)} \le 1$, and strictly $< 1$ whenever $a \neq 4$ (since $p = 1/\log_2 a \neq 1/2$).
2. Starting from $B$ independent seeds around $2^{m_0}$, the expected number of backward preimages shrinking by $\Delta = \log_2(y_0 / n) > 0$ bits is bounded by $B \cdot 2^{-(1 + \theta^*)\Delta}$, capping achievable backward shrinkage at
   $$\Delta_{\max}(B) \approx \frac{\log_2 B}{1 + \theta^*}.$$
   For $T_{3,1}$ ($\theta^* = 1$) and $B = 1024$ ($10$ bits), this predicts **$\Delta_{\max} \approx 5.00$ bits**; for $T_{5,1}$ ($\theta^*_5 = 0$), $\Delta_{\max} \le 10$ bits.

**Experimental Verification (40-step backward beam search from $2^{60}$, `engine_backwards_steer.c`) `[C]`:**

| Map | Mode | Init $\log_2 y_0$ | Min $\log_2 n$ | Shrink $\Delta$ (bits) | Depth / Odds | Forward $G(n)$ | Forward Peak $\log M/\log n$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $3x+1$ | Single seed | $60.00$ | $59.42$ | $+0.58$ | $1 / 1$ | $8$ | $1.0394$ |
| $3x+1$ | Pool $B=1024$ | $60.00$ | $54.98$ | **$+5.02$** | $14 / 12$ | $34$ | $1.1339$ |
| $3x-1$ | Single seed | $60.00$ | $60.00$ | $+0.00$ | $0 / 0$ | $2$ | $1.0922$ |
| $3x-1$ | Pool $B=1024$ | $60.00$ | $55.32$ | **$+4.68$** | $8 / 8$ | $46$ | $1.0924$ |
| $5x+1$ | Single seed | $60.00$ | $58.46$ | $+1.54$ | $24 / 11$ | $\infty$ (`-1`) | $> 9.998$ (diverging) |
| $5x+1$ | Pool $B=1024$ | $60.00$ | $52.42$ | **$+7.58$** | $11 / 8$ | $\infty$ (`-1`) | $> 10.344$ (diverging) |

**Structural verdict `[R]`:** Direct backward tree-climbing from fixed seeds is **structurally blocked** from forcing large glides or peaks on $3x+1$ because $\Delta_{\max}$ scales only as $\frac{1}{2}\log_2 B$ (requiring $B \sim 4^{\Delta}$ seeds to force $\Delta$ bits of climb). Notice the exact match: $5.02$ bits observed vs. $5.00$ bits predicted.

---

### 2.2 Engine 1B — Exact Multi-Stage $2$-Adic Steering Across 32–512 Bits `[C]`

Baseline $n = 2^m - 1$ ($w = 1^m$) achieves peak exponent **exactly** $\log_2 3 \approx 1.58496$ and suffers an immediate post-horizon crash on even $m$ because $v_2(3^m - 1) = 2 + v_2(m)$ (Lifting the Exponent), giving $G/\log_2 n \in [2.98, 3.89]$.

Our $O(d)$-addition steering engine + 64-step post-horizon LUT filter **shatters** the $1.58496$ ceiling at every bit width from $32$ to $512$ bits (all records independently verified in exact Python bigints by `verify_records.py`):

| Scale $m$ | Baseline $2^m-1$ (`peak` / `G/lg`) | Best Engineered Peak $\frac{\log M}{\log n}$ | Peak Record Details ($\log_2 n \to \log_2 M$, $G$) | Best Engineered Glide $\frac{G}{\log_2 n}$ | Glide Record Details ($G$, $\log_2 n$, `peak`, $\sigma_\infty$) |
| :---: | :---: | :---: | :--- | :---: | :--- |
| **32** | $1.58496$ / $3.4375$ | **$2.09873$** | $28.25 \to 59.29$, $G=262$ (`m32_d6`) | **$12.9666$** | $G=344$, $\log_2 n=26.53$, `pk=1.8301`, $\sigma_\infty=507$ |
| **48** | $1.58496$ / $2.9792$ | **$1.87895$** | $39.08 \to 73.42$, $G=281$ (`m48_d5`) | **$9.3374$** | $G=444$, $\log_2 n=47.55$, `pk=1.7782`, $\sigma_\infty=620$ |
| **64** | $1.58496$ / $3.1562$ | **$1.87031$** | $62.88 \to 117.60$, $G=401$ (`m64_d5`) | **$8.9159$** | $G=525$, $\log_2 n=58.88$, `pk=1.7044`, $\sigma_\infty=831$ |
| **128** | $1.58496$ / $3.6562$ | **$1.72305$** | $125.48 \to 216.21$, $G=791$ (`m128_d3`) | **$6.8957$** | $G=791$, $\log_2 n=114.71$, `pk=1.6230`, $\sigma_\infty=1207$ |
| **256** | $1.58496$ / $3.7109$ | **$1.64633$** | $245.82 \to 404.71$, $G=977$ (`m256_d3`) | **$5.3744$** | $G=1365$, $\log_2 n=253.98$, `pk=1.6311`, $\sigma_\infty=2614$ |
| **512** | $1.58496$ / $3.8945$ | **$1.61516$** | $511.04 \to 825.42$, $G=2289$ (`m512_d2`) | **$5.0148$** | $G=2555$, $\log_2 n=509.49$, `pk=1.5988`, $\sigma_\infty=5095$ |

**Explicit Verified Record Hex Seeds `[C]`:**
- `m=32` peak (`2.09873`): `0x130fd59f` ($319{,}804{,}831$, recovers the classical 29-bit path record automatically); glide (`12.9666`): `0x5c651ef` ($96{,}883{,}183$).
- `m=64` peak (`1.87031`): `0x75bea8d3c4749fff`; glide (`8.9159`, $G=525$): `0x76105c887b1c71b`.
- `m=128` peak (`1.72305`): `0x2c9840d1b567ffffffffffffffffffff`; glide (`6.8957`, $G=791$): `0x68aa9e6fab18e7f9626c8c9f59eff`.
- `m=256` peak (`1.64633`): `0x38a6d614a225d3d13969ffffffffffffffffffffffffffffffffffffffffff`; glide (`5.3744`, $G=1365$): `0x3f2e236d7c0faf93215208bc6a53501bd922f1af52fc65aa497bfe7effffffff`.
- `m=512` peak (`1.61516`): `0x840aa4a297ece2ef82b2f29b875c86404e5e81554883881c471f9e13c7968813fd74b4a7beea8de12d1fb330d47def3469b74d445322fd86dbfa6046f5bfffff`; glide (`5.0148`, $G=2555$): `0x2d03cac565d76107efc994ec1c7a616ee26ada3ab9e95d1b1d45016feca2450e171e80878458f242f537ac5a594f03146f7c24dd56b3c39d4bcbdd7aa04dbfff`.

### 2.3 Exact Finite-Budget Trade-Off Law & MITM vs. Post-Horizon Runout `[P]` + `[C]`

**Theorem 3 (Stage-1 Weight Trade-Off & Lundberg Optimality) `[P]`:**
Suppose an $m$-bit integer executes a Stage-1 parity word $w_1 \in \{0,1\}^m$ of odd-density $p_1 = a_1/m$. Under a stochastic post-horizon model ($\theta^* = 1$), testing all $\binom{m}{p_1 m} \approx 2^{m H_2(p_1)}$ choices yields total expected peak gain
$$\Delta_{\mathrm{tot}}(p_1) = m \cdot \big(p_1 \log_2 3 - 1 + H_2(p_1)\big).$$
Differentiating gives $\frac{d}{dp_1}\Delta_{\mathrm{tot}} = m \log_2\!\left(\frac{3(1-p_1)}{p_1}\right) = 0 \iff p_1^* = \mathbf{\frac{3}{4}}$, at which
$$p_1^* \log_2 3 - 1 + H_2(3/4) = \frac{3\log_2 3 - 4}{4} + \frac{8 - 3\log_2 3}{4} \equiv \mathbf{1} \quad \text{identically}.$$
Under a **finite** compute budget $N = 2^b \ll 2^{m H_2(3/4)}$, however, the post-horizon extreme-value gain is capped at $\approx b$ bits regardless of $p_1$, so maximizing $\Delta_1 + b$ **strictly requires maximizing $p_1$** subject to $\binom{m}{p_1 m} \ge N$ (i.e., near-all-ones $p_1 \to 1 - O(b / (m \log m))$).

**Empirical Confirmation (Structured Tilt & 2-Stage MITM, `engine_backwards_steer.c`) `[C]`:**
- **Fixed-budget tilt sweep ($N = 2000$ at $m=32,64$; $N=1000$ at $m=128$):**
  - $m = 64$: `p = 1/lg3` $\to$ peak `1.1837`, `G/lg = 1.104`; `p = 3/4` $\to$ peak `1.3755`, `G/lg = 4.417`; **`p = near-1` ($a=60$) $\to$ peak `1.6725`, `G/lg = 7.091`**.
  - $m = 128$: `p = 1/lg3` $\to$ peak `1.1262`, `G/lg = 1.279`; `p = 3/4` $\to$ peak `1.2635`, `G/lg = 3.649`; **`p = near-1` ($a=124$) $\to$ peak `1.6639`, `G/lg = 5.990`**.
- **2-Stage MITM (`k2 = 36, a2 = 31`, $N_2 = 2^{18}$ table $\times$ $N_1 = 2^{19}$ stream):**
  - Produces exact post-horizon collisions (`4`, `2`, `2` collisions at $m = 32, 48, 64$), achieving peak ratios `1.7847`, `1.7336`, `1.7087`—respectable, yet **strictly beaten** at the same compute cost by 1-stage optimal-weight + 64-step LUT screening (`2.0987`, `1.8790`, `1.8703`), confirming the theoretical efficiency gap ($0.74$ bit/bit for $k_2 = 2b$ MITM vs. $1.00$ bit/bit for natural Lundberg runout at $p_2^* = 3/4$).

### 2.4 Engine 1C — Direct $3x+1$ vs. $3x-1$ vs. $5x+1$ Phase Transition `[C]`

Applying the **exact same** high-weight $2$-adic steering ($d = 3, 4$ zeros) across $m = 32, 64, 128$ bits (cap $2500$ steps / $1280$ bits):

| Bit Width $m$ | $3x+1$ Runaway % (Max Peak / Max $G/\log_2 n$) | $3x-1$ Runaway % (Max Peak / Max $G/\log_2 n$) | $5x+1$ Runaway % (Max Peak) |
| :---: | :---: | :---: | :---: |
| **32** ($N=500$) | $0.0\%$ ($1.7204$ / $8.198$) | $0.0\%$ ($1.7475$ / $9.592$) | **$99.8\%$** ($> 21.45$, 499/500 runaway) |
| **64** ($N=500$) | $0.0\%$ ($1.6990$ / $7.920$) | $0.0\%$ ($1.6757$ / $6.891$) | **$100.0\%$** ($> 11.74$, 500/500 runaway) |
| **128** ($N=300$) | $0.0\%$ ($1.6067$ / $5.809$) | $0.0\%$ ($1.6050$ / $6.377$) | **$100.0\%$** ($> 6.59$, 300/300 runaway) |

The subcritical/supercritical divide at $a = 4$ is razor-sharp: every single steered trajectory of $3x+1$ and $3x-1$ collapses back below $n$ once its $m$-bit parity horizon is spent, while $5x+1$ immediately locks onto runaway divergence ($99.8\%$–$100\%$).

---

## 3. Front 2: Component-Minimum Obstructions for Hypothetical Divergent Orbits

Suppose $T_{3,1}$ admits a divergent orbit (or nontrivial cycle) with connected component $\mathcal{C} = \{y \in \mathbb{Z}_{\ge 1} : \exists j,k,\ T^k(y) = T^j(x)\}$, and let $x_0 := \min \mathcal{C}$ be its **unique global minimum**. Then along its entire forward spine $x_0, x_1, x_2, \dots$:
$$\forall j \ge 0,\ \forall d \ge 0,\ \forall y \in T^{-d}(x_j):\quad y \ge x_0. \tag{$\star$}$$

### 3.1 Pure $2$-Adic Decoupling of Spine Residues `[P]`

**Theorem 4 (Mod-$3^{a_k}$ Spine Independence & Component-Minimum Sieve) `[P]`:**
Let $w \in \{0,1\}^k$ be a forward parity word with $a_k$ ones and affine constant $C_k = C(w)$, so $2^k x_k = 3^{a_k} x_0 + C_k$. Then:
1. $x_k \equiv 2^{-k} C_k \pmod{3^{a_k}}$ is **completely independent of $x_0$**.
2. Any off-spine backward path $v \in \{0,1\}^d$ from $x_k$ using $b \le a_k$ odd preimages yields an integer $y = \frac{3^{a_k - b} x_0 + \beta(w,v)}{2^{k-d}}$ whose integrality ($3^b \mid 2^{d-k}C_k - C(v)$) and slope $\frac{3^{a_k - b}}{2^{k-d}}$ depend **only on the $2$-adic parity word $w$** (i.e., $x_0 \bmod 2^k$), never on $x_0 \bmod 3^r$.
3. Whenever $v$ is off-spine, integral, and $3^{a_k - b} < 2^{k-d}$ (which forces $d < k$), **every** sufficiently large $x_0 \equiv \Phi_k(w) \pmod{2^k}$ satisfies $y < x_0$ and **cannot** be the global minimum of any divergent component.
4. Independently, at $j = 0$, $(\star)$ forces $x_0 \not\equiv 2 \pmod 3$ (else $(2x_0-1)/3 < x_0$), cutting surviving density by an exact independent factor of $2/3$.

**First Exact Killed Congruence Classes (`component_min_sieve.c`) `[C]`:**
- **$k = 6$, $w = 111100$, $x_0 \equiv 15 \pmod{64}$:** Passes forward minimality ($x_6 = \frac{81x_0+65}{64} \approx 1.2656\, x_0 > x_0$), yet $x_6 \equiv 2 \pmod 3$ spawns depth-1 odd preimage $y = \frac{27x_0+11}{32} < x_0$ for **all** $x_0 \equiv 15 \pmod{64}$ (e.g., $x_0=15 \to x_6=20$, $T(13)=20$, $13 < 15$).
- **$k = 7$, $w = 1111100$, $x_0 \equiv 95 \pmod{128}$:** Passes forward minimality ($x_7 \approx 1.8984\, x_0$), killed by depth-5 off-spine path `OEOOO` (slope $3/4$).
- **$k = 8$, $w = 11111100$, $x_0 \equiv 63 \pmod{256}$:** Passes forward minimality ($x_8 \approx 2.8477\, x_0$), killed by depth-6 off-spine path `OEOOOO` (slope $3/4$).

### 3.2 Exact Binary-Run Coalescence Theorem & Uniqueness of $a = 3$ `[P]`

The $k = 6, 7, 8$ kills above generalize to an exact infinite family that annihilates **arbitrarily high** excursions of $1^m 0 0$:

**Theorem 5 (Binary-Run Coalescence Wall) `[P]`:**
For every $m \ge 1$ and every $x_0 = 2^m(q+1) - 1$ with $3^m(q+1) \equiv 1 \pmod 4$ (i.e., $4 \mid T^m(x_0)$, which holds in particular for $x_0 = 2^m - 1$ whenever $m$ is even):
$$T^{m+1}\!\left(\frac{x_0 - 1}{2}\right) = T^{m+2}(x_0).$$
*Proof:* Let $z = (x_0 - 1)/2 = 2^{m-1}(q+1) - 1$. For $m \ge 2$, $z \equiv -1 \pmod{2^{m-1}}$, so $T^{m-1}(z) = 3^{m-1}(q+1) - 1$. Since $3^m(q+1) \equiv 1 \pmod 4$, $q+1$ is odd and $3^{m-1}(q+1) \equiv 3 \pmod 4$. Hence $T^{m-1}(z) \equiv 2 \pmod 4$ is even, so $T^m(z) = \frac{3^{m-1}(q+1)-1}{2}$ is odd, and
$$T^{m+1}(z) = \frac{3 \cdot \frac{3^{m-1}(q+1)-1}{2} + 1}{2} = \frac{3^m(q+1)-1}{4} = \frac{T^m(x_0)}{4} = T^{m+2}(x_0).$$
For $m=1$, $x_0 = 2q+1$ with $3(q+1) \equiv 1 \pmod 4 \implies q \equiv 2 \pmod 4$, $z = q$ is even, $T(z) = q/2$ (odd), $T^2(z) = (3q+2)/4 = (3x_0+1)/8 = T^3(x_0)$. $\square$

For all $m \ge 4$, $x_{m+2} \approx (3^m/2^{m+2}) x_0 > x_0$ passes forward minimality by an exponentially large margin $(3/2)^m / 4$, yet still coalesces with $(x_0 - 1)/2 < x_0$ at step $m+2$. Verified for $120/120$ cases in C11 ($m=1..40$) and $300/300$ cases in Python ($m=1..100$) `[C]`.

**Theorem 6 (Uniqueness of $a = 3$ for Arbitrary-Length Run Coalescence) `[P]`:**
For the generalized map $T_{a,1}$ (odd $a \ge 3$), let $r = \operatorname{ord}_a(2) \ge 2$ be the minimal run of even steps required after an odd-step fixed-point climb $x_m = \frac{a^m q - 1}{a - 2}$ so that $x_{m+r} = x_m / 2^r \equiv 2^{-1} \pmod a$ admits an off-spine odd preimage $y_1 = (2x_{m+r}-1)/a$. Then
$$y_1 = \frac{a^m q - \big(1 + 2^{r-1}(a-2)\big)}{2^{r-1} a (a-2)}.$$
Restoring the exact fixed-point shift $-1$ (so $2^{r-1} y_1 = \frac{a^{m-1} q - 1}{a-2}$ cascades backwards $m-1$ times) holds if and only if $1 + 2^{r-1}(a-2) = a$, i.e.
$$(2^{r-1} - 1) a = 2^r - 1 = 2(2^{r-1} - 1) + 1 \iff (2^{r-1} - 1) \mid 1 \iff r = 2,\ a = 3.$$
Thus **$a = 3$ is the unique odd integer $a \ge 3$** possessing this arbitrary-length binary-run coalescence mechanism (verified across all odd $a \in [3, 10001]$ `[C]`). For $a = 5$ ($r = 4$), the shift evaluates to $1 + 8\cdot 3 = 25 = 5 \cdot 5$, leaving a residual $-5 \equiv 0 \pmod 5$ dead end!

### 3.3 Exact Component-Minimum Sieve Densities (`k = 1..28`) & Contrast with $5x+1$ `x_0 = 7` `[C]`

Exact DFS enumeration (`component_min_sieve.c`, `0.5s`, exact 128-bit arithmetic) comparing classical forward-only minimality (`fwd_cnt`) against off-spine backward minimality at depths $D = 1, 4, 10$ plus the root factor $2/3$ ($x_0 \not\equiv 2 \pmod 3$):

| Depth $k$ | `fwd_cnt` | `d1_cnt` | `d4_cnt` | `d10_cnt` | `d10/fwd` | Total `tot/fwd` ($\times \frac{2}{3}$) | Total Density |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 5 | $4$ | $4$ | $4$ | $4$ | $1.00000$ | $0.66667$ | $0.083333$ |
| 6 | $8$ | $7$ | $7$ | $7$ | $0.87500$ | $0.58333$ | $0.072917$ |
| 9 | $38$ | $32$ | $32$ | $27$ | $0.71053$ | $0.47368$ | $0.035156$ |
| 11 | $128$ | $102$ | $102$ | $80$ | $0.62500$ | $0.41667$ | $0.026042$ |
| 14 | $734$ | $593$ | $579$ | $439$ | $0.59809$ | $0.39873$ | $0.017863$ |
| 19 | $14{,}990$ | $11{,}723$ | $11{,}551$ | $8{,}628$ | $0.57558$ | $0.38372$ | $0.010971$ |
| 22 | $93{,}222$ | $73{,}939$ | $71{,}982$ | $53{,}566$ | $0.57461$ | $0.38307$ | $0.008514$ |
| 26 | $1{,}037{,}374$ | $859{,}743$ | $840{,}641$ | $624{,}163$ | $0.60168$ | $0.40112$ | $0.006201$ |
| **28** | **$3{,}524{,}586$** | **$2{,}799{,}667$** | **$2{,}747{,}022$** | **$2{,}054{,}885$** | **$0.58301$** | **$0.38868$** | **$0.005103$** |

**Exact Calibration Against $5x+1$ Component Minimum $x_0 = 7$ `[C]`:**
- All $n \in \{1, 2, 3, 4, 6\}$ enter the 5-cycle $\{1,2,3,4,8\}$, and $n = 5$ enters the 7-cycle $\{13,26,33,52,83,104,208\}$. Thus $x_0 = 7$ is the **exact global minimum** of its apparent divergent component.
- At $j = 0$, $7 \equiv 2 \not\equiv 3 \pmod 5$ (no odd preimage). Because $\operatorname{ord}_5(2) = 4$, an even-arrival spine vertex $x_j$ spawns an off-spine odd preimage only after a run of $\ge 4$ consecutive even steps. Along the spine of $7$, the **first** such event does not occur until **$j = 50$**, by which time $y = (2 x_{50}-1)/5$ is already **$2^{+16.12} \approx 7.12 \times 10^4$ times larger than $7$**!

---

## 4. The Exact Mathematical Wall Stopping Backward Divergence-Forcing

Synthesizing Fronts 1 and 2 reveals **one unified structural wall** governing both directions:

1. **Why backward forcing cannot construct a divergent orbit of $3x+1$ `[P]` + `[H]`:**
   - Every $m$-bit integer grants **at most $m$ bits** of exact $2$-adic parity control before the binary horizon expires.
   - Pushing past the horizon by $k_2$ steps via either backward tree-climbing (Engine 1A), post-horizon resonance screening (Engine 1B), or exact 2-stage MITM (Engine 1B-2) faces the **exact conservation identity** $\mu_{\mathrm{bwd}}(k,p) = 2^{-k I_{\mathrm{bits}}(p) - \Delta}$: forcing $+\Delta$ extra bits of post-horizon height costs **at least $\theta^* \Delta = \Delta$ bits of search entropy** (at the optimal tilt $p^* = 3/4$), and forcing $+k_2$ neutral glide steps costs **at least $\delta_3 k_2 = 0.050044\, k_2$ bits of search entropy**.
   - Thus with any polynomial or exponential-in-$b$ compute budget $N = 2^b$, engineered records satisfy the hard envelope
     $$\frac{\log M(n)}{\log n} \lesssim \log_2 3 + \frac{b}{m} \quad (b \ll m), \qquad \frac{G(n)}{\log_2 n} \lesssim 3.5 + \frac{b}{\delta_3 m},$$
     which visibly decays toward $\log_2 3 = 1.585$ as $m$ grows from $32 \to 512$ at fixed compute budget $b \approx 21$ (matching our empirical curve $2.099 \to 1.879 \to 1.870 \to 1.723 \to 1.646 \to 1.615$!).

2. **Why component-minimum backward trees alone cannot yet rule out a divergent orbit `[P]` + `[H]`:**
   - The **exact same** subcritical shrinking-cone exponent $1 + \theta^* = 2$ that blocks Engine 1A also limits the killing power of off-spine backward trees once a hypothetical spine escapes the boundary band $x_j / x_0 = O(1)$: at height $x_j = 2^{S_j} x_0$, an off-spine preimage drops below $x_0$ with generic probability $\Theta(2^{-2 S_j})$.
   - Consequently, as confirmed by our exact DFS up to $k = 28$ (`tot/fwd` stabilizing at `0.38–0.41`), the Component-Minimum Sieve **cuts the boundary prefactor by $\sim 61\%$ unconditionally** (and kills exact resonance families like $1^m 00$ at arbitrary height via Theorem 5), **without** raising the asymptotic exponential decay rate above $\delta_3 = 0.050044$.
   - **Sharp open frontier:** Breaking past $\delta_3$ unconditionally requires coupling the **global** $2$-adic / $3$-adic constraints across *non-local* spine returns or proving that a hypothetical divergent spine cannot avoid infinitely many boundary-band or resonant-coalescence hits (`3^r | x_j + 1`)—the exact point where linear modular sieves end and Baker-type / ergodic non-concentration theory must take over.

---

## 5. Reproducibility Manifest `[C]`

All computations compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11` under `ulimit -v 240000` and `timeout 12s`:
- `engine_backwards_steer.c`: Front 1A (backward beam search), Front 1B ($O(d)$-addition steering + 16-bit LUT + 2-stage MITM + tilt sweep across $m = 32..512$), Front 1C ($3x+1$ vs. $3x-1$ vs. $5x+1$).
- `component_min_sieve.c`: Front 2A (exact DFS mod-$2^k$ sieve up to $k=28$), Front 2B (Binary-Run Coalescence & $a=3$ uniqueness check), Front 2C ($5x+1$ component minimum $x_0=7$ audit).
- `verify_records.py`: Independent exact arbitrary-precision Python verification of all 25 emitted hex records, 300/300 coalescence checks ($m=1..100$), and $5x+1$ spine audit.
- `replay.sh`: Full compile + run + verify pipeline completing in **`3.14 seconds`** with **`0 errors`**.
