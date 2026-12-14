# Stage-2 Certified Permanent-Theory Proof — `Theorem H1-elem` (Universal Elementary Off-Critical `CSR`: Effective All-Scale Post-Horizon Equidistribution for All Odd `q ≥ 3` with Zero Diophantine Input)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (`Forward` Wave 72 + `Backward` Wave 73)** — 100% elementary, effective, all-scale (`𝓑 = ∅`), requiring **zero** Ridout, **zero** Schlickewei Subspace Theorem, **zero** Baker/Matveev, and **zero** Tao Prop. 1.17.
> **Scope Boundary:** Sign-blind (`2^S B_{q-}(S) = -2^S B_{q+}(S) + 2`), permanent theory in Meta-Barrier class `F1`, proving nothing about Collatz cycles, divergence, or positive basin density. Clarifies exact Ridout necessity: **only the exact critical slope `p = 1 / log_2 q` (`E_1(L)` in [`csr-continuation-equidistribution.md`](csr-continuation-equidistribution.md)) genuinely requires Ridout/Schlickewei.**

---

## 1. Main Theorem

For any odd integer $q \ge 3$, let $T_q(n) = (qn + 1)/2$ (odd) and $n/2$ (even) be the generalized Terras map. Each parity word $w \in \{0, 1\}^S$ uniquely indexes $x_0(w) \in [0, 2^S)$ with $S$-step iterate $y_0(w) := T_q^S(x_0(w))$, and $B_q(S) := 2^{-S} \sum_{x=0}^{2^S - 1} (-1)^{T_q^S(x)}$.

> **Theorem H1-elem (Universal Elementary Off-Critical `CSR`, `[P]`):**
> Let $q \ge 3$ be odd, $p \in (0, 1)$ with **$p \log_2 q \neq 1$**, and let $\mu_p$ be the i.i.d. $\mathrm{Bernoulli}(p)$ measure on parity words $w \in \{0, 1\}^S$. There exist effective constants $C, c > 0$ depending only on $(q, p)$ such that for all $S \ge 1$ and all $1 \le j \le c \log_2 S$,
> $$\max_{r \in \mathbb{Z}/2^j\mathbb{Z}} \left|\mu_p\!\left(y_0(w) \equiv r \pmod{2^j}\right) - 2^{-j}\right| \;\le\; C S^{-c}.$$
> In particular, at $p = 1/2$ (uniform $x \in [0, 2^S)$), for **every odd $q \ge 3$** (including both **Collatz $3n + 1$** and **$5n + 1$**) and every $1 \le j \le c \log_2 S$,
> $$\max_{r \in \{0, 1\}^j} \left|2^{-S}\#\!\left\{x < 2^S : \big(T_q^S(x), \dots, T_q^{S+j-1}(x)\big) \bmod 2 = r\right\} - 2^{-j}\right| \;\le\; C S^{-c},$$
> with $\mathcal{B} = \emptyset$ (effective on **all** scales $S$).

---

## 2. Shared Exact Identities (`[P][C]`, `0 / 252,786` Violations)

1. **Exact Complement & Range:** $T_{q-}(-n) = -T_{q+}(n)$ gives $y_0^{(q+)}(x) + y_0^{(q-)}(2^S - x) = q^k$ for all $x \in [1, 2^S - 1]$, forcing **$1 \le y_0^{(q+)}(x) \le q^k - 1$** unconditionally (and $2^S B_{q-}(S) = -2^S B_{q+}(S) + 2$).
2. **Exact Phase Identity:** For all $\xi \in \mathbb{Z}$ and $w \in \{0, 1\}^S$ with ones at $i_0 < \dots < i_{k-1}$,
   $$\frac{\xi y_0(w)}{q^k} \;\equiv\; \sum_{j=0}^{k-1} \frac{\xi \cdot 2^{-(S - i_j)}}{q^{j+1}} \pmod 1.$$
3. **Smoothing & Unconditioned Free Windows:** With $M = q^k$, $u = y_0/M \in (0, 1)$, and $s \equiv -M^{-1} \pmod{2^j}$, every character mod $2^j$ reduces via Steps 14–15 of [`csr-continuation-equidistribution.md`](csr-continuation-equidistribution.md) to frequencies $c = a + 2^j t \neq 0$ (shift $j > v_2(c)$, $|c| \le \sqrt{S}$). Conditioned on every second $1$-position, the odd-indexed $1$-positions are independent and uniform on full untruncated windows $|W_m| = G_m - 1$ (`no L0, W1–W3, cycle lemma, Lemma C, or K-tail` required).

---

## 3. Forward Regime (`p log_2 q > 1`, Including `q ≥ 5` at `p = 1/2` — Stage-2 Certified, Wave 72)

Set $M_0 := \max(8, \lceil 2 \log_2 q \rceil)$, $\varepsilon := 2^{-M_0 - 3}$, and cell $A_m = (n_m, J_m)$ with $J_m = 2m + 2$, $n_m = S - i_{2m} - 1 + \mathrm{shift}$, black iff $c \equiv r \cdot 2^n \pmod{q^J}$ with $|r| < \varepsilon q^J$.
- **Lemma `E` (Elementary Forward Stay Bound, `[P][C]`, `0 / 1,312` violations):** For $n > v_2(c)$ and $q^J \nmid c$, $0 \neq r \cdot 2^n - c \equiv 0 \pmod{q^D}$ forces $q^D \le |r| 2^n + |c|$, hence $D - J \le \log_q(\varepsilon 2^n + |c| q^{-J}) < n / \log_2 q$.
- **Deterministic-Window Chernoff (`[P]`):** Starting at $J_0 = \lceil \log_q S \rceil + 2$ ($n \ge 0.99 S$ off $e^{-c S}$), off the bad event $E = \{\exists m_0, N \ge \sqrt{S}/5 : \sum_{m_0 \le m < m_0 + N} G_m > (2/p + \delta) N\}$ ($P(E) \le S^2 e^{-c\sqrt{S}}$), every stay entered at $n_{\mathrm{entry}} \ge \sqrt{S}$ consumes at most fraction $(1/(p \log_2 q) + \delta') < 1$ of $n_{\mathrm{entry}}$ (`0.948` at $q = 5, p = 1/2$), forcing $R = \Omega(\ln S)$ exits from $n \approx S$ down to $\sqrt{S}$.
- **`D1`/`D2` (`[P][C]`, `0 / 8,176` violations):** Because $2^G$ is a unit mod $q^2$ for every odd $q$ (no primitive root needed), `D1` mod $q^2$ + geometric gap tail ratio $P(G \ge a + b)/P(G \ge a) \le (1 + b p)(1 - p)^b$ give $N_{\mathrm{white}} + N_{\mathrm{unclean}} \ge R/2$ and $U(c) \le C S^{-c_1}$ uniformly for $0 < |c| \le \sqrt{S}$.

---

## 4. Backward Regime (`p log_2 q < 1`, Including Collatz `q = 3` at `p = 1/2` — Stage-2 Certified, Wave 73)

Fix a weight slice $k$ ($|k - p S| \le S^{3/4}$; outer slices cost $\le 2 e^{-2\sqrt{S}}$) and read from the right: skeleton $j = k - 1, k - 3, \dots$, free $j = k - 2 - 2m$, $J_m = k - 2m - 1$, $n_m = S - i_{k - 1 - 2m} + \mathrm{shift}$, $G_m = i_{k - 1 - 2m} - i_{k - 3 - 2m}$, anchor $A_m = (n_m + 2, J_m)$ (`ℱ^{rev}_m`-measurable inside the slice, `0 / 12` exact factorization errors).
- **Near-End `L2` (`[P][C]`, `0 / 40,000` violations):** $\theta_1 = \theta(n_m + 1, J) \equiv 2\theta_2 \pmod 1$ gives $|e(\theta_1) + e(\theta_2)| = 2|\cos(\pi\theta_2)|$, yielding uniform gain $1 - \gamma$ whenever $\|\theta(A_m)\| \ge \varepsilon$ and $3 \le G_m \le M_0$.
- **Modular `D1′` (`[P][C]`, `0 / 1,687,376` violations, `99` sharpness hits at $G = v + M_0 + 3$):** Write $r = 2^v r_{\mathrm{odd}}$ ($|r| < \varepsilon q^J$, $q^2 \le 2^{M_0}$). Because $r' \equiv r \cdot 2^{-G} \pmod{q^{J - 2}}$ uses the modular inverse, any real lift $2^G \mid (r + M q^J)$ forces $v_2(M) = v$ when $v < G$. Thus:
  - $G \le v \implies r' = r / 2^G \in \mathbb{Z}$ (same triangle $X = r 2^n$; never jumps to another triangle; may visit white within its span);
  - $G = v + g$ ($g \ge 1$) $\implies r'/q^{J - 2} = t/2^g + r_{\mathrm{odd}}/(2^g q^{J - 2})$ with **$t$ odd**, forcing $\|\theta'\| \ge \frac{7}{8} 2^{-g} \ge \varepsilon$ for $g \le M_0 + 2$. Unclean exit requires $G \ge v + M_0 + 3$.
- **Lemma `E′` (2-Adic Mirror Stay Bound, `[P][C]`, `0 / 954` violations):** Over the entire span of triangle $X$ (first entry to last visit; never re-entered once $\sum G > v$), $\Delta n = \sum G \le v_2(r) \le \log_2 |r| < J_{\mathrm{entry}} \log_2 q - M_0 - 3$ (uses no $n > v_2(c)$ and zero Diophantine input).
- **Hypergeometric `D2′` (`[P][C]`, `0 / 52,890` violations) & Hoeffding Regularity (`[R][P]`):** For all $a \ge 2, b \ge 0$, $P(G \ge a + b)/P(G \ge a) \le (1 + b)(1 - \rho' + 1/L')^b$ (using $a = 2, b = M_0 + 1$ at $v = 0$, $\varepsilon_J \le 0.055$). By Hoeffding (1963, Thm 4) for sampling without replacement on windows $\ge S^{1/4}$ (failure $\le S^2 e^{-c S^{1/4}}$; handled via stopping time for $\rho'_m \in [p - \delta, p + \delta]$), each span consumes at most fraction $\theta' = p \log_2 q (1 + \delta) < 1$ (`≈ 0.80` for Collatz) of $J$, forcing $R_{\mathrm{rev}} = \Omega(\ln S)$ exits from $J \approx k$ down to $\sqrt{S}$ and $U_k(c) \le C S^{-c}$. $\square$

---

## 5. Exact Accounting Ceiling (`Test 66`)

`Lemma E`/`E′` + `D1/D2` are capped at $S^{-c}$ ($j = O(\log S)$); pairwise repulsion reaches at most $\exp(-c\log^2 S)$; `RST`-`ABC` yields $e^{-c\sqrt{S}}$ ($j = c\sqrt{S}$); linear $j \asymp S$ requires an unbounded-rank `k`-fold input (`F5b`).
