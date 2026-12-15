# Stage-2 Certified Permanent-Theory Proof — `Theorem Div-Sing` (Universal `q`-Adic Empirical Singularity & Local-Dimension Floor for All Divergent `T_{q, d}` Orbits)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (Stage-1 Wave 96 + Hostile Referee Certification Wave 97, errata `E1–E4` absorbed; erratum `E2` on `ρ_0` resolved in Wave 102A & Stage-2 certified in Wave 104)** — completely self-contained for all odd $q \ge 3$ and $\gcd(d, 2q) = 1$, using zero Wave 31B input, zero martingale machinery, and zero Diophantine assumptions.
> **Scope Boundary:** Permanent divergence theory in Meta-Barrier classes `F1` (`3n - 1` satisfies the theorem verbatim) and `F8` (`5n + 1` satisfies it with $c_*(5) \approx 0.012712$ and observed $5$-adic dimension $\approx 0.81 < 1$). Provides **zero** standalone leverage toward `NoDivergence` without an archimedean theorem forcing integer orbits to be $3$-adically equidistributed.

---

## 1. Main Theorem

For any odd integer $q \ge 3$ and odd integer $d$ with $\gcd(d, 2q) = 1$, let $T_{q, d} : \mathbb{Z} \to \mathbb{Z}$ be the generalized Terras map
$$T_{q, d}(x) := \begin{cases} (qx + d)/2 & \text{if } x \text{ is odd,} \\ x/2 & \text{if } x \text{ is even.} \end{cases}$$
Let $x_t = T_{q, d}^t(x_0)$ ($t \ge 0$) be a **divergent** orbit in $\mathbb{N}$ ($x_t \to \infty$), with empirical measures
$$\mu_N := \frac{1}{N}\sum_{t=0}^{N-1} \delta_{x_t} \in \mathcal{P}(\mathbb{Z}_2), \qquad \nu_N := \frac{1}{N}\sum_{t=0}^{N-1} \delta_{x_t} \in \mathcal{P}(\mathbb{Z}_q).$$
Set $\theta_q := 1 / \log_2 q \in (0, 1)$, let $H_2(p) := -p \log_2 p - (1 - p) \log_2 (1 - p)$ be binary entropy (with $0 \log_2 0 := 0$), and for every $s \in (H_2(\theta_q), 1]$ let $p_s(q) \in (0, \theta_q)$ be the unique root of
$$H_2(p) = s \cdot p \log_2 q \qquad (p \in (0, 1)),$$
writing $p_c(q) := p_1(q)$ and
$$c_*(q) := \frac{\theta_q - p_c(q)}{1 - p_c(q)} \;>\; 0.$$
For any Borel probability measure $\nu$ on $\mathbb{Z}_q$, let $B_k(z) := z + q^k \mathbb{Z}_q$ (with $\mathrm{Haar}(B_k(z)) = q^{-k}$), let $\nu = \nu_{\mathrm{ac}} + \nu_{\mathrm{sing}}$ be its Lebesgue decomposition with respect to normalized $q$-adic Haar measure, define the $G_\delta$ singular locus
$$D_\nu := \left\{z \in \mathbb{Z}_q : \sup_{k \ge 0} \frac{\nu(B_k(z))}{q^{-k}} = \infty\right\},$$
and define the upper local $q$-adic dimension
$$\overline{\dim}_{\mathrm{loc}}(\nu, z) := \limsup_{k \to \infty} \frac{-\log_q \nu(B_k(z))}{k}.$$

> **Theorem Div-Sing (Stage-2 Certified, `[P][C][R]`):**
> Let $q \ge 3$ be odd, $\gcd(d, 2q) = 1$, and let $(x_t)_{t \ge 0} \subset \mathbb{N}$ be any divergent $T_{q, d}$-orbit ($x_t \to \infty$). Let $\nu$ be any weak-* cluster point of $(\nu_N)$ on $\mathbb{Z}_q$, and let $\mu$ be any weak-* cluster point of $(\mu_N)$ on $\mathbb{Z}_2$. Then:
> 1. **($q$-divisibility exclusion):** $\nu(q\mathbb{Z}_q) = 0$.
> 2. **(Two-sided graph domination):** There exists a shift-invariant Borel probability measure $\tilde\mu$ on $\Omega = \{0, 1\}^{\mathbb{Z}}$ with $\tilde\mu([\omega_0 = 1]) \ge \theta_q$ such that, on the $G_\delta$ set $U_\infty := \{\omega \in \Omega : \#\{k < 0 : \omega_k = 1\} = \infty\}$ with Borel limit map $\pi_q : U_\infty \to \mathbb{Z}_q$,
>    $$\nu(E) \;\ge\; \tilde\mu\!\left(U_\infty \cap \pi_q^{-1}(E)\right) \qquad \text{for every Borel set } E \subset \mathbb{Z}_q.$$
> 3. **(Universal $q$-adic singular floor & local-dimension spectrum):** $c_*(q) > 0$, $\mathrm{Haar}(D_\nu) = 0$, and
>    $$\nu_{\mathrm{sing}}(\mathbb{Z}_q) \;\ge\; \nu(D_\nu) \;\ge\; c_*(q) \;>\; 0.$$
>    More precisely, for every $s \in (H_2(\theta_q), 1)$,
>    $$\nu\!\left(\left\{z \in \mathbb{Z}_q : \overline{\dim}_{\mathrm{loc}}(\nu, z) \le s\right\}\right) \;\ge\; \frac{\theta_q - p_s(q)}{1 - p_s(q)} \;>\; 0,$$
>    and at the endpoint $s = H_2(\theta_q)$ one has $\nu(\{z : \overline{\dim}_{\mathrm{loc}}(\nu, z) \le H_2(\theta_q)\}) > 0$.
> 4. **($2$-adic singular floor for $q = 3$):** For $q = 3$ (including $3n \pm 1$), $\mu$ is $T_{3, d}$-invariant with
>    $$\mu_{\mathrm{sing}}(\mathbb{Z}_2) \;\ge\; 2\theta_3 - 1 \;>\; 0.2618595.$$

### Certified Exact Rational / Interval Brackets (`[C]`, width $< 1.5 \times 10^{-13}$)

Computed via exact rational (`Fraction`) `atanh` series with geometric remainder bounds and certified-sign bisection:

| $q$ | $\theta_q = 1/\log_2 q$ | $p_c(q)$ | $c_*(q)$ | $H_2(\theta_q)$ | $2\theta_q - 1$ |
|---|---|---|---|---|---|
| **$3$** | $[0.6309297535714, \dots 5]$ | $[0.6090897679238, \dots 9]$ | **$[0.0558695676283, \dots 5]$** | $[0.9499555271882, \dots 3]$ | **$+0.2618595071429$** |
| **$5$** | $[0.4306765580733, \dots 4]$ | $[0.4233459495632, \dots 3]$ | $[0.0127123159969, \dots 70]$ | $[0.9860887958182, \dots 3]$ | $-0.1386468838532$ |
| **$7$** | $[0.3562071871079, \dots 80]$ | $[0.3234814851693, \dots 4]$ | $[0.0483736974246, \dots 7]$ | $[0.9394897616668, \dots 9]$ | $-0.2875856257840$ |

For $q = 3$, the explicit local-dimension mass floor $(\theta_3 - p_s)/(1 - p_s)$ increases smoothly from $0$ at $s = H_2(\theta_3) \approx 0.949956$ to $c_*(3) \approx 0.055870$ as $s \uparrow 1$:

| $s$ | $0.95$ | $0.96$ | $0.97$ | $0.98$ | $0.99$ | $\to 1^-$ |
|---|---|---|---|---|---|---|
| $p_s(3)$ | $0.63091024$ | $0.62652724$ | $0.62215332$ | $0.61778886$ | $0.61343422$ | $p_c(3) = 0.60908977$ |
| $\nu(\overline{\dim}_{\mathrm{loc}} \le s) \ge$ | $0.000053$ | $0.011788$ | $0.023227$ | $0.034381$ | $0.045259$ | $c_*(3) = 0.055870$ |

*(Note: there is **no** uniform dimension ceiling strictly below $1$ on the full $c_*(q)$ mass, because $H_2(p)/(p \log_2 q) \uparrow 1$ as $p \downarrow p_c(q)$.)*

---

## 2. Complete Self-Contained Proof (`[P][R]`)

### Step 1: Elementary Odd-Density Floor & Clause (1)
Let $w_t := x_t \bmod 2 \in \{0, 1\}$, let $0 \le t_0 < t_1 < \dots$ be the odd times, and let $K(N) := \#\{t < N : w_t = 1\}$. Along any orbit in $\mathbb{N}$:
$$\log_2 x_N \;=\; \log_2 x_0 + K(N) \log_2 q - N + \sum_{\substack{t < N \\ w_t = 1}} \log_2\!\left(1 + \frac{d}{q x_t}\right).$$
Since $x_t \to \infty$, we have $\log_2(1 + d/(q x_t)) \to 0$, so the sum is $o(K(N))$. Because $x_N \ge 1$ for all $N$, dividing by $N$ gives
$$\liminf_{N \to \infty} \frac{K(N)}{N} \;\ge\; \frac{1}{\log_2 q} \;=\; \theta_q.$$
In particular, $K(N) \to \infty$ (there are infinitely many odd steps). For every odd step $x$, $T_{q, d}(x) = (qx + d)/2 \equiv d/2 \not\equiv 0 \pmod q$ (as $\gcd(d, 2q) = 1$), and halving preserves $q \nmid x$. Hence $q \mid x_t$ holds for at most finitely many $t \le t_0$; since $q\mathbb{Z}_q$ is clopen, $\nu(q\mathbb{Z}_q) = 0$, proving **(1)**.

### Step 2: Two-Sided Shift Embedding & Borel Graph Domination (Clause 2)
Pad the pre-time-$0$ past with zeros and set $\omega_t := \sigma^t(\dots 000 \mid w_0 w_1 \dots) \in \Omega = \{0, 1\}^{\mathbb{Z}}$, so $\omega_{t+1} = \sigma \omega_t$ identically. Choose a subsequence $(N_i)$ along which $\nu_{N_i} \to \nu$; passing to a further subsequence by compactness of $\Omega \times \mathbb{Z}_q$, the joint empirical measures
$$\Gamma_N := \frac{1}{N} \sum_{t=0}^{N-1} \delta_{(\omega_t, x_t)}$$
converge weak-* to a probability measure $\Gamma$ on $\Omega \times \mathbb{Z}_q$ with marginals $(\tilde\mu, \nu)$. Because $\omega_{t+1} = \sigma \omega_t$, $\tilde\mu$ is $\sigma$-invariant, and since $[\omega_0 = 1]$ is clopen,
$$\tilde\mu([\omega_0 = 1]) \;=\; \lim_{i \to \infty} \frac{K(N_i)}{N_i} \;\ge\; \theta_q.$$

For $m \ge 1$, let $U_m := \{\omega \in \Omega : \#\{k < 0 : \omega_k = 1\} \ge m\}$ (open in $\Omega$) and let $0 < s_0(\omega) < s_1(\omega) < \dots < s_{m-1}(\omega)$ be the backward distances to the $m$ most recent past $1$s ($\omega_{-s_i(\omega)} = 1$). Define the locally constant map $g_m : U_m \to \mathbb{Z}/q^m\mathbb{Z}$ by
$$g_m(\omega) \;:=\; d \sum_{i=0}^{m-1} q^i \, 2^{-s_i(\omega)} \pmod{q^m}.$$
Expanding the recurrence yields $2^t x_t = q^{K(t)} x_0 + d \sum_{j=0}^{K(t)-1} q^{K(t)-1-j} 2^{t_j}$. Because the pre-time-$0$ padding contributes no $1$s, $\omega_t \in U_m \iff K(t) \ge m$, and whenever $\omega_t \in U_m$ every term with $K(t) - 1 - j \ge m$ vanishes mod $q^m$, giving
$$x_t \;\equiv\; g_m(\omega_t) \pmod{q^m} \qquad \text{for EVERY } t \ge 0 \text{ with } \omega_t \in U_m.$$
Therefore the open set $A_m := \{(\omega, z) \in U_m \times \mathbb{Z}_q : z \not\equiv g_m(\omega) \pmod{q^m}\}$ satisfies $\Gamma_N(A_m) = 0$ for all $N$, so portmanteau gives $\Gamma(A_m) \le \liminf \Gamma_{N_i}(A_m) = 0$. On the $G_\delta$ set $U_\infty := \bigcap_{m \ge 1} U_m$, the projective limit $\pi_q(\omega) := \lim_{m \to \infty} g_m(\omega) \in \mathbb{Z}_q$ is Borel measurable and satisfies $\{(\omega, z) \in U_\infty \times \mathbb{Z}_q : z \neq \pi_q(\omega)\} \subset \bigcup_{m \ge 1} A_m$. Hence $\Gamma$-a.e. $(\omega, z) \in U_\infty \times \mathbb{Z}_q$ obeys $z = \pi_q(\omega)$. For every Borel $E \subset \mathbb{Z}_q$,
$$\nu(E) \;=\; \Gamma(\Omega \times E) \;\ge\; \Gamma(U_\infty \times E) \;=\; \Gamma\big((U_\infty \cap \pi_q^{-1}(E)) \times \mathbb{Z}_q\big) \;=\; \tilde\mu(U_\infty \cap \pi_q^{-1}(E)),$$
proving **(2)**. (By Poincaré recurrence for $\sigma^{-1}$ on $[\omega_k = 1]$, $\tilde\mu(\Omega \setminus (U_\infty \cup \{0^{\mathbb{Z}}\})) = 0$, so $\nu = \pi_{q*}(\tilde\mu|_{U_\infty}) + \rho_0$ where $\rho_0$ is the $\mathbb{Z}_q$-marginal of $\Gamma|_{\{0^{\mathbb{Z}}\} \times \mathbb{Z}_q}$, with mass $\lambda_0 = \tilde\mu(\{0^{\mathbb{Z}}\})$ and $\rho_0(q\mathbb{Z}_q) = 0$; no further structure of $\rho_0$ is needed for Clauses (1)–(4).)

> **Resolution of Erratum `E2` (Wave 102A, Stage-2 certified Wave 104 — see [Dossier #9](divergent-orbit-atoms-complexity-hankel.md)):** Refining the subsequence to a joint weak-* cluster point $\Gamma'$ of $N^{-1}\sum \delta_{(\omega_t, x_t, x_t)}$ on $\Omega \times \mathbb{Z}_2 \times \mathbb{Z}_q$, $\{0^{\mathbb{Z}}\}$ coincides up to a null set with the dyadic fiber $\{x = 0\}$. Since $T_{q, d}^{-1}\{0\} = \{0, -d/q\}$ and the second preimage is null, $\rho_0$ is invariant under $z \mapsto 2z$ and carried by $\mathbb{Z}_q^\times$. The closed subgroup $H_q := \overline{\langle 2 \rangle} \subset \mathbb{Z}_q^\times$ is open (with $N = \operatorname{lcm}_{p \mid q}(p - 1)$, $2^N$ generates $\prod_{p \mid q} N \log_p(2)\,\mathbb{Z}_p$ by CRT density). Hence **$\rho_0$ is always absolutely continuous with constant density on the $[\mathbb{Z}_q^\times : H_q]$ cosets of $H_q$, never contributes singular mass, and satisfies $\rho_0 = \lambda_0\,\mathrm{Haar}_{\mathbb{Z}_q^\times}$ iff $H_q = \mathbb{Z}_q^\times$** (true for $q = 3, 5, 9, 11, 13, 19, 25, 27, 29$; false for $q = 7, 15, 17, 21, 23, 31$). In particular, for $q = 3$, $\rho_0 = \mu(\{0\})\,\mathrm{Haar}_{\mathbb{Z}_3^\times}$, $\nu$ is determined by $\mu$, and $\nu_{\mathrm{sing}}(\mathbb{Z}_q) = (\pi_{q*}\tilde\mu|_{U_\infty})_{\mathrm{sing}}$ for every admissible $q$.

### Step 3: Non-Ergodic SMB on Past Cylinders & Full-$\limsup$ Local Dimension
Time reversal $\tau(\omega)_k := \omega_{-1-k}$ conjugates $(\Omega, \sigma^{-1}, \tilde\mu)$ to a stationary shift whose forward cylinders are the past cylinders $[\omega_{-n..-1}]$. Since $\sigma$ and $\sigma^{-1}$ share the same invariant $\sigma$-algebra, ergodic decomposition $\tilde\mu = \int \mu_e \, d\eta(e)$ is identical and $h_{\mathrm{KS}}(\mu_e, \sigma^{-1}) = h_{\mathrm{KS}}(\mu_e, \sigma)$. By the stationary non-ergodic Shannon–McMillan–Breiman theorem (Barron 1985; Algoet–Cover 1988 `[R]`) and Birkhoff's ergodic theorem for $\sigma^{-1}$, for $\tilde\mu$-a.e. $\omega \in \Omega$:
$$-\frac{1}{n} \log_2 \tilde\mu([\omega_{-n..-1}]) \;\longrightarrow\; h(\omega) := h_{\mathrm{KS}}(\mu_{e(\omega)}), \qquad \frac{1}{n}\sum_{j=1}^n \omega_{-j} \;\longrightarrow\; p(\omega) := \mu_{e(\omega)}([\omega_0 = 1]),$$
with the one-block bound $h(\omega) \le H(\omega_0 \mid \mu_{e(\omega)}) = H_2(p(\omega))$.

Fix any typical $\omega \in \Omega$ with $p(\omega) > 0$. Then $\omega \in U_\infty$ (hence avoids $0^{\mathbb{Z}}$). For **every** integer $k \ge 1$, let $n_k(\omega) := \min\{n \ge 1 : \sum_{j=1}^n \omega_{-j} = k\}$. Because the partial sum increments by $0$ or $1$, $n_k(\omega)$ exists for **all** $k \ge 1$ and obeys $n_k(\omega)/k \to 1/p(\omega)$. Moreover, every $\omega' \in [\omega_{-n_k..-1}] \cap U_\infty$ agrees with $\omega$ on its $k$ most recent past $1$s, hence $g_k(\omega') = g_k(\omega)$ and $\pi_q(\omega') \in B_k(\pi_q(\omega))$. Because $[\omega_{-n_k..-1}]$ contains $k \ge 1$ ones, it is disjoint from $\{0^{\mathbb{Z}}\}$, so $\tilde\mu([\omega_{-n_k..-1}] \cap U_\infty) = \tilde\mu([\omega_{-n_k..-1}])$. Applying **(2)** gives, for every $\varepsilon > 0$ and all $k \ge k_0(\omega, \varepsilon)$,
$$\nu\!\left(B_k(\pi_q(\omega))\right) \;\ge\; \tilde\mu\!\left([\omega_{-n_k..-1}]\right) \;\ge\; 2^{-n_k(\omega)(h(\omega) + \varepsilon)},$$
and taking $-\frac{1}{k} \log_q(\cdot)$ and $\limsup_{k \to \infty}$ yields
$$\overline{\dim}_{\mathrm{loc}}(\nu, \pi_q(\omega)) \;\le\; \frac{h(\omega)}{p(\omega) \log_2 q} \;\le\; \frac{H_2(p(\omega))}{p(\omega) \log_2 q}.$$

### Step 4: Three-Line Ultrametric Maximal-Ball Proof of $\mathrm{Haar}(D_\nu) = 0$ & Clause (3)
Write $M(z) := \sup_{k \ge 0} \nu(B_k(z)) q^k$. Each map $z \mapsto \nu(B_k(z)) q^k$ is locally constant, so $M$ is lower semicontinuous and $D_\nu = \bigcap_{m=1}^\infty \{M > m\}$ is $G_\delta$. For any $\lambda \ge 1$, the open set $\{M > \lambda\}$ is a union of clopen balls $B$ satisfying $\nu(B) > \lambda \cdot \mathrm{Haar}(B)$. Since $\mathbb{Z}_q$ itself fails this inequality ($\nu(\mathbb{Z}_q) = 1 \le \lambda$), every such ball is contained in a **maximal** one. By the ultrametric property, distinct maximal balls are pairwise disjoint, hence
$$\mathrm{Haar}(\{M > \lambda\}) \;=\; \sum_{B \text{ max}} \mathrm{Haar}(B) \;<\; \frac{1}{\lambda} \sum_{B \text{ max}} \nu(B) \;\le\; \frac{1}{\lambda}.$$
Letting $\lambda \to \infty$ gives $\mathrm{Haar}(D_\nu) = 0$, hence $\nu_{\mathrm{ac}}(D_\nu) = 0$ and $\nu_{\mathrm{sing}}(\mathbb{Z}_q) \ge \nu(D_\nu)$.

For every $s \in (0, 1]$, the function $f_s(p) := H_2(p) - s p \log_2 q$ is strictly concave on $[0, 1]$ with $f_s(0) = 0$, $f_s'(0^+) = +\infty$, and $f_s(1) = -s \log_2 q < 0$, so it has a unique root $p_s(q) \in (0, 1)$, and $H_2(p)/p$ is strictly decreasing on $(0, 1]$ (derivative numerator $\log_2(1 - p) < 0$). At $p = \theta_q$, $H_2(\theta_q) < 1 = \theta_q \log_2 q$ because $\theta_q = 1/\log_2 q \neq 1/2$ for every odd $q \ge 3$; hence $p_s(q) < \theta_q$ for all $s \in (H_2(\theta_q), 1]$, and in particular $c_*(q) = (\theta_q - p_c(q))/(1 - p_c(q)) > 0$.

Now fix $s \in (H_2(\theta_q), 1)$ and let $E_s := \{z \in \mathbb{Z}_q : \overline{\dim}_{\mathrm{loc}}(\nu, z) \le s\} \subset D_\nu$. By Step 3, $\tilde\mu$-a.e. $\omega$ with $p(\omega) \ge p_s(q)$ satisfies $\pi_q(\omega) \in E_s$. Since $0 \le p(\omega) \le 1$ and $\mathbb{E}_{\tilde\mu}[p] = \tilde\mu([\omega_0 = 1]) \ge \theta_q$, Markov's inequality on $1 - p(\omega)$ yields
$$\nu(E_s) \;\ge\; \tilde\mu(p(\omega) \ge p_s(q)) \;\ge\; \frac{\theta_q - p_s(q)}{1 - p_s(q)}.$$
Letting $s \uparrow 1$ gives $\nu_{\mathrm{sing}}(\mathbb{Z}_q) \ge \nu(D_\nu) \ge c_*(q)$, and $\mathbb{E}_{\tilde\mu}[p] \ge \theta_q$ forces $\tilde\mu(p(\omega) \ge \theta_q) > 0$, giving $\nu(E_{H_2(\theta_q)}) > 0$. This proves **(3)**.

### Step 5: $2$-Adic Singular Floor for $q = 3$ (Clause 4)
Because $T_{3, d}$ is continuous on $\mathbb{Z}_2$, every weak-* cluster point $\mu$ of $(\mu_N)$ is $T_{3, d}$-invariant with $\mu(\text{odd}) \ge \theta_3$. Moreover $T_{3, d}$ preserves $\mathbb{Z}_2$-Haar measure and doubles Haar on each parity half, so $T_{3, d}$ and $T_{3, d}^{-1}$ preserve Haar-null sets. Hence the Lebesgue decomposition $\mu = \mu_{\mathrm{ac}} + \mu_{\mathrm{sing}}$ is $T_{3, d}$-equivariant, so both parts are invariant. Because Haar is ergodic (exact), $\mu_{\mathrm{ac}} = a \cdot \mathrm{Haar}$ for some $a \in [0, 1]$. Thus $\theta_3 \le \mu(\text{odd}) = a/2 + \mu_{\mathrm{sing}}(\text{odd}) \le a/2 + (1 - a) = 1 - a/2$, giving $1 - a = \mu_{\mathrm{sing}}(\mathbb{Z}_2) \ge 2\theta_3 - 1$, proving **(4)**. $\blacksquare$

---

## 3. Load-Bearing Hypothesis, Method Sharpness, & General $2^a$-Periodic Tables

1. **Why "IFS branch = parity" is load-bearing (`[P][C]`):** For a general $2^a$-periodic RCWA table $T_r$ (see [`rcwa-haar-entropy-classification.md`](rcwa-haar-entropy-classification.md)), the $q$-adic branch symbol is $(x \bmod 2, r_{x \bmod 2^a})$. That process is a factor of $(\mathbb{Z}_2, T_r, \mu)$, whose KS entropy is bounded by $h_{\mathrm{top}}(T_r) = 1$ bit (`Lemma 0`), yielding the general local-dimension ceiling $h_\mu(T_r)/(p \log_2 q) \le 1/(p \log_2 q)$. At $p = \theta_q$, $1/(\theta_q \log_2 q) = 1$ is vacuous. Only when the branch depends on parity alone does the parity partition generate, tightening $1$ to $H_2(p) < 1$ and forcing $c_*(q) > 0$. This explains both Wave 96 empirical controls cleanly:
   - `W8` ($M = 16$, $p = 98/113 \approx 0.867$): general ceiling $1/(p \log_2 3) \approx 0.730$, matching empirical $3$-adic increments $\approx 0.73$ (while $H_2(p)/(p \log_2 3) = 0.420$ is violated).
   - `T_8` ($M = 8$, $p = 1$): general ceiling $1/\log_2 3 = 0.6309$, matching empirical increments $0.631$ (while $H_2(1) = 0$ is violated).
2. **Method sharpness (`[P]`):** Using only shift invariance, $\mathbb{E}[p] \ge \theta_q$, $p \le 1$, and $h \le H_2(p)$, the extremal mixture $(1 - c_*(q)) \cdot \mathrm{Bernoulli}(p_c(q)) + c_*(q) \cdot \delta_{1^{\mathbb{Z}}}$ achieves $\mathbb{E}[p] = \theta_q$ and certifies singular mass exactly $c_*(q)$. Improving $c_*(q)$ therefore requires genuinely new input on the actual dimension of $\pi_{q*} \mathrm{Bernoulli}(p)$ below $p_c(q)$.
