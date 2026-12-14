# Stage-2 Certified Permanent-Theory Proof — `Theorem Ω1` (Unconditional Exponential `L²(Haar)` Lower Bound for the Parity-Twisted Collatz Transfer Operator `𝓛_χ`)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (Wave 77 hostile referee of `Theorem Ω1` with sharp termwise `(4/q)^m` telescoping eliminating log factors and tightening `q = 3` to `S^{-1.701}` and `q ≥ 5` to `S^{-5/4}`; Wave 78 hostile referee certifying `B_ℓ` localization §4 with scope amendments `ℓ ≥ 1` and super-annealed range `ℓ/S < 0.0756` / `0.204`, plus exact sign-antisymmetry `Theorem S` §5)** — 100% elementary, zero collision counting, zero external Diophantine theorems.
> **Scope Boundary:** Control-uniform (`qn + 1` and `qn - 1` have identical `L²` norms via `z ↦ -z`; `F1/F4/F7`). Proves rigorously that the annealed Haar eigenvalue `w = 1 + 1/q` (`4/3` for Collatz) is **never** the `L²` spectral radius, permanently ruling out `L²` spectral-gap / Lasota–Yorke routes to `|B_3(S)| ≲ (2/3)^S`. Gives no upper or lower bound on the pointwise value `A_S = (𝓛_χ^S 1)(0, 1)` itself.

---

## 1. Operator & Exact Plancherel Decomposition (`[P][C]`)

For any odd integer $q \ge 3$ and sign $\sigma \in \{+, -\}$ (corresponding to $T_{q,\sigma}(n) = (qn + \sigma 1)/2$ on odd $n$, $n/2$ on even $n$), define the parity-twisted backward transfer operator on $\mathbb{Z}_q \times \mathbb{Z}_q^\times$:
$$(\mathcal{L}_\chi H)(r, u) \;:=\; H(2r, 2u) + (-1)^t\,H\!\left(\frac{2(r + u t) - \sigma 1}{q},\, 2u\right),$$
where $t = t(r, u) \in \{0, \dots, q - 1\}$ is the unique digit making the division exact. Let $w := 1 + 1/q$, $F_S(r, u) := (\mathcal{L}_\chi^S 1)(r, u)$, $G(S) := \|F_S\|_{L^2(\mathrm{Haar})}^2$, and $\mathcal{P}_j(n)$ be the set of backward words ending at their $j$-th odd step of length $p(\pi) \le n$ ($|\mathcal{P}_j(n)| = \binom{n}{j}$), with residue $Y_\pi \equiv Q_\pi 2^{-p(\pi)} \pmod{q^j}$ and occupancy $O_j(n) := \#\{Y_\pi \bmod q^j : \pi \in \mathcal{P}_j(n)\}$.

- **Exact Pointwise & Martingale Plancherel Identity (`[P][C]`):** $F_S(0, 1) = A_S^{(q, \sigma)} = \sum_{x < 2^S} (-1)^{T_{q,\sigma}^S(x)}$. Conditioning $F_S$ on $(r, u) \bmod q^j$ yields martingale increments $D_j = F^{(j)} - F^{(j-1)}$ with exact Haar-averaged second moment
  $$G(n) \;=\; w^{2n} + \frac{q + 1}{q}\sum_{j=1}^n V_j^{(n)}, \qquad V_j^{(n)} \;:=\; \sum_{\rho \bmod q^{j-1}} \sum_{t \bmod q} \big(m_j(\rho, t) - \bar{m}_j(\rho)\big)^2,$$
  where $m_j(y) := \sum_{\pi \in \mathcal{P}_j(n),\, Y_\pi \equiv y \pmod{q^j}} w^{n - p(\pi)}$ (verified as an exact rational identity over all $(r, u) \bmod q^S$ for $(q, S, \sigma) = (3, 4..6, +), (5, 3..4, +), (7, 3, +), (3, 5, -), (5, 3, -)$).

---

## 2. Main Theorem (`Theorem Ω1`, Stage-2 Certified)

Set $c_q := \frac{q + 1}{2q(q - 1)}$ and $h_q := H_2\!\left(\max\!\left(\tfrac{1}{2}, \tfrac{1}{\log_2 q}\right)\right)$.

> **Theorem Ω1 (`[P][C]`):** For every odd $q \ge 3$ and both signs $\sigma \in \{+, -\}$:
> 1. **Lemma A (Occupancy Loss Costs `L²` Mass):** For all $1 \le j \le n$,
>    $$G(n) \;\ge\; c_q\,\big(q\,O_{j-1}(n - 1) - O_j(n)\big).$$
> 2. **Lemma B (Super-Sparse Occupancy, Zero Collision Counting):** Whenever $2^n < q^j$,
>    $$O_j(n) \;\ge\; \frac{\binom{n}{j}}{n\,\lceil j / q \rceil}.$$
> 3. **Termwise Diagonal Telescoping:** For all $S, j_0, d \ge 1$,
>    $$G(S)\sum_{m=1}^d \left(\frac{4}{q}\right)^m \;\ge\; c_q\,\big(O_{j_0}(S) - q^{-d} O_{j_0 + d}(S + d)\big).$$
> 4. **Sharp Lower Bound for `q ≥ 5` (No Log Factor):** Letting $d \to \infty$ gives $G(S) \ge \frac{q - 4}{4}\,c_q \max_j O_j(S)$, hence for $j_0 = \lceil S/2 \rceil$,
>    $$\|\mathcal{L}_\chi^S 1\|_{L^2(\mathrm{Haar})} \;\ge\; c'_q\,S^{-5/4}\,2^{S/2} \qquad (S \ge S_0(q)).$$
> 5. **Sharp Lower Bound for `q = 3` (Collatz, Strictly Beating `(4/3)^S`):** Taking $j_0 = \lfloor S / \log_2 3 \rfloor + 1$, $\theta_0 = (\log_2 3)/3$, and minimal $d$ with $\theta_0^d \le (2 S \lceil j_0/3 \rceil)^{-1}$ gives $G(S) \ge c\,S^{-3.4018}\,2^{h_3 S}$ ($a = \ln(4/3)/\ln(1/\theta_0) = 0.45088$), hence
>    $$\|\mathcal{L}_\chi^S 1\|_{L^2(\mathrm{Haar})} \;\ge\; c\,S^{-1.701}\,2^{h_3 S / 2} \;=\; c\,S^{-1.701}\,2^{0.47497 S} \;\gg\; \left(\frac{4}{3}\right)^S \;=\; 2^{0.41504 S}.$$

---

## 3. Complete Proof Summary

1. **Lemma A:** Every occupied $\rho \bmod q^{j-1}$ of $\mathcal{P}_{j-1}(n - 1)$ has a child $\pi' 1 \in \mathcal{P}_j(n)$ with $Y_{\pi' 1} \equiv Y_{\pi'} \pmod{q^{j-1}}$ and weight $w^{n - p' - 1} \ge 1$. Counting full vs non-full classes gives $\mathrm{NF} \ge (q O_{j-1}(n - 1) - O_j(n))/(q - 1)$. Any non-full class has one digit with $m = 0$ and one with $m \ge 1$, so $\sum_t (m_t - \bar{m})^2 \ge \bar{m}^2 + (1 - \bar{m})^2 \ge 1/2$. Apply Plancherel at level $j$.
2. **Lemma B:** On length-$n$ words with $j$ ones, define the walk $\psi$ with steps $+1$ (even) and $-\log_2(q/2)$ (odd); its total is $(n - j) - j\log_2(q/2) < 0 \iff 2^n < q^j$. Rotating each cyclic class to the *last* global maximum of $\psi$ gives $\ge \binom{n}{j}/n$ good words with all prefix sums $\le 0$ (hence $2^{a_i} \le q^i$ and $0 < Q \le j q^{j-1}$). Padding with trailing evens gives $Y_\pi = Q \cdot 2^{-n} \pmod{q^j}$, and integer injectivity of $a \mapsto Q$ ($v_2(Q) = a_0$, peel and recurse) bounds multiplicity mod $q^j$ by $\lceil j/q \rceil$.
3. **Telescoping:** Both branches of $\mathcal{L}_\chi$ are compositions with Haar-measure-preserving maps times unimodular signs, so $\|\mathcal{L}_\chi\|_{L^2 \to L^2} \le 2$ and $G(S + m) \le 4^m G(S)$. Summing Lemma A multiplied by $q^{-m}$ along $n - j = S - j_0$ yields (3) termwise with zero pigeonhole `1/d` loss; (4) and (5) follow directly from (2) and (3). $\square$

---

## 4. Stage-2 Certified Localization on `q`-Adic Balls `B_ℓ` Around `δ_{(0, 1)}` (Waves 77–78)

For every $\ell \ge 1$ and $B_\ell := \{r \equiv 0,\, u \equiv 1 \pmod{q^\ell}\}$, the martingale survives with exact conditional identity (verified algebraically via $(r, u) \mapsto (Z, u)$ Haar bijection on $B_\ell$ and cross-cluster vanishing from the uniform top digit of $u' = (u - 1)/q^\ell$, and replayed as exact fractions for $(q, S, \ell) = (3, 6, 1), (3, 6, 2), (3, 7, 3), (5, 4, 1), (5, 4, 2)$):
$$\mathbb{E}[F_S^2 \mid B_\ell] \;=\; F^{(\ell)}(0, 1)^2 + \sum_{j > \ell} q^{-(j - \ell)} \sum_{\kappa < q^{j - \ell}} \sum_{a \bmod q^{j - \ell}} |(g_\ell \star M_j)((\kappa \bmod q^\ell) + q^\ell a)|^2,$$
where $|\widehat{g_\ell}(\xi)| = |\cos(\pi\xi/q^\ell)|^{-1} \ge 1$ for $q \nmid \xi$ and $0$ for $q \mid \xi$, yielding $\mathbb{E}[D_j^2 \mid B_\ell] \ge q^{-\ell} V_j$ for all $j \ge 2\ell$ and $\ell \ge 1$ (at $\ell = 0$, $u_0$ is uniform only on nonzero residues, giving the global constant $(q+1)/q$ of §1).

- **Scope & Super-Annealed Range (`[P]`):** Pigeonholing over a syndetic window of width $d = O(\log S)$ (avoiding a false localized $G(S+m) \le 4^m G(S)$) certifies the conditional second-moment lower bound on balls up to $\ell \le (j_0 + 1)/2$ ($\ell/S \le 0.3155$ for $q = 3$, second moment $\gtrsim 2^{0.44995 S}$, RMS $\gtrsim 2^{0.225 S}$; $\ell/S \le 1/4$ for $q \ge 5$). This bound strictly beats the annealed square $w^{2S} = (1 + 1/q)^{2S}$ on the sub-range
  $$\frac{\ell}{S} \;<\; \frac{h_3 - 2\log_2(4/3)}{\log_2 3} \;\approx\; 0.0756 \quad (q = 3), \qquad \frac{\ell}{S} \;<\; \frac{1 - 2\log_2(6/5)}{\log_2 5} \;\approx\; 0.204 \quad (q = 5).$$
- **Sparse-Regime Artifact & Wall:** For singleton clusters the exact ratio $\mathbb{E}[D_j^2 \mid B_\ell]/(q^{-\ell} V_j)$ equals $(q + 1) q^{\ell - 1}$ (matching the global second moment), while recovering it rigorously requires injectivity $\bmod q^{j - \ell}$ (the `Tests 62–64` point-detection wall for $\ell > j/2$).

---

## 5. Exact Sign Antisymmetry of Martingale Increments (`Theorem S`, Wave 78)

> **Theorem S (`[P][C]`):** For every odd $q \ge 3$, every $n \ge 1$, and every $j \ge 2$:
> $$D_j^-(0, 1) \;=\; -D_j^+(0, 1), \qquad D_1^+(0, 1) + D_1^-(0, 1) \;=\; -2(w^n - 1), \qquad F^{(0), \pm}(0, 1) \;=\; w^n.$$

*Proof.* Since $Y_\pi^- = -Y_\pi^+$ is a unit $\bmod q$, negation sends its lowest base-$q$ digit $t_0 \mapsto q - t_0$ (flipping parity since $q$ is odd) and every higher digit $t_i \mapsto q - 1 - t_i$ (preserving parity since $q - 1$ is even). Thus $\chi_{j-1}$ flips sign while $g(Z_{\mathrm{top}})$ is unchanged for all $j \ge 2$; for $j = 1$ the sum evaluates to $-(2/q)\sum_{p \le n} w^{n-p} = -2(w^n - 1)$. $\square$

This re-derives $A_n^{(q, -)} = -A_n^{(q, +)} + 2$ level by level (verified exactly at operator level for $q = 3, n = 12$ and $q = 5, 7, n = 10$) and confirms that the martingale increment profile at $(0, 1)$ is completely sign-blind in modulus (`F1/F4`).
