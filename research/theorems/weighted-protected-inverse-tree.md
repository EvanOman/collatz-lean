# Stage-2 Certified Permanent-Theory Dossier #8 — Weighted First-Landing Protection Theorem, Sharp `c_* (\ln X)^2` Zero-Density Escape-Edit Threshold, & Proof of `Conjecture W` (`M_∞ > 0`)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (Stage-1 Wave 100A + Cross-Model Hostile Referee Certification Wave 102, errata `E1–E8` absorbed).**
> **Explicit External Dependency Map (`[R]`):**
> - **Theorem 3 (`Conjecture W`, $M_\infty > 0$, §4):** Uses **ONLY Tao (2019), `arXiv:1909.03562`, Prop. 1.14 (eq. (1.26)–(1.27))** (Baker-free per Tao Remark 7.5), with zero Petojević–Tamura input.
> - **Theorem 1 (Weighted First-Landing Protection, §2) & Theorem 2 (Sharp $c_*(\ln X)^2$ Zero-Density Escape-Edit Cost, §3):** Use **Tao (2019), Prop. 1.14** (Steps A–E) and **Petojević–Tamura (2026), `arXiv:2611.39424`, Thm 13.19, Lemma 13.39, Cor. 13.41, Remark 13.42** (Step F only; 2026 preprint, not independently kernel-checked here).
>
> **Scope Boundary:** Permanent inverse-tree & density theory (`Theorem 1` holds verbatim for $3n - 1$ and $3n + 5$). Carries zero cycle-uniqueness or `NoDivergence` leverage on `Collatz.Conjecture`.

---

## 1. Main Theorems

For fixed odd $d \ge -1$ with $3 \nmid d$, let $T_d(2n) = n$, $T_d(2n + 1) = (3(2n + 1) + d)/2$, and let $U_d(x) := \operatorname{oddpart}(3x + d)$ on odd $x \in \mathbb{N}$. Natural densities use all positive integers as denominator.

> **Theorem 1 (Weighted First-Landing Protection, `[P][C][R]`):**
> Fix $0 < \theta < 1$ and odd $d \ge -1$ with $3 \nmid d$. There exist constants $c, \eta > 0$ depending only on $(d, \theta)$ such that for **every** integer floor $L \ge 1$, **every** odd $3$-unit $y \le L$, and **every** set $D$ of odd marks satisfying
> $$\sum_{v \in D} \left(\frac{L}{v}\right)^\theta \;\le\; \eta,$$
> the set $A$ of odd sources whose **first odd state $\le L$ under $U_d$ is $y$**, avoiding $D$ up to and including that visit, satisfies
> $$\underline{\delta}_{\mathrm{nat}}(A) \;\ge\; \frac{c}{L}$$
> (constants $c, \eta$ uniform in $L, y, D$; onset need not be uniform).

> **Theorem 2 (Sharp $c_* (\ln X)^2$ Edit Threshold for Zero-Density Escapes, `[P][C][R]`):**
> Let $V(x) = \operatorname{oddpart}(3x + d(x))$ on odd $x \in \mathbb{N}$ with $d(x) \in \{1, 7, 13, 19, 25, 31, 37, 43\}$ and edit count $E(X) := \#\{x \le X \text{ odd} : d(x) \ne 1\} = O(\ln^2 X)$. Put $c_* := \frac{1}{6 \ln 2 \ln(3/2)} \approx 0.59315$. Then:
> 1. Every component $C$ of $V$ has either **natural density $0$** (with $O(\ln X)$ odd $3$-units and $O(\ln^2 X)$ total odd states through $X$) or **positive lower natural density**.
> 2. Every zero-density escaping component $C$ forces **$E(X) \ge c_* (\ln X)^2 - O_C(\ln X)$** (additive across finitely many disjoint zero-density escaping components).
> 3. Conversely, an explicit map starting at $h = 109$ realizes a zero-density escaping component with **$|E(X) - c_* (\ln X)^2| = O(\ln X)$** (`E8`, observed remainder $\approx -3.5 \ln X$).

> **Theorem 3 (Resolution of Dossier #5 `Conjecture W`, `[P][C][R]` — Tao Prop. 1.14 Only):**
> For $D_n := L_{\mathrm{acc}}^n 1$ on $\mathbb{Z}/3^n\mathbb{Z}$ (Dossier #5 [`backward-tree-harmonic-martingale.md`](backward-tree-harmonic-martingale.md)), $M_n := \min_{\xi \in \mathbb{Z}_3^\times} D_n(\xi)$ satisfies **$M_\infty := \lim_{n \to \infty} M_n = \inf_{n \ge 1} M_n > 0$** (`E1`), activating Dossier #5 `Theorem P3` unconditionally: $\underline{\delta}_{\log}(\mathrm{Basin}(1)) \ge M_\infty / (20 \ln 2) > 0$.

---

## 2. Proof of `Theorem 1` (Steps A–F, `[P][C][R]`)

### Step A: Finite Transfer `(1)`
On $G_k := \mathbb{Z}/3^k\mathbb{Z}$, let $\rho_k(z) := 3^k \mathbb{P}(\sum_{i=1}^k d\,3^{i-1} 2^{-A_i} \equiv z \pmod{3^k})$ ($A_i = e_1 + \dots + e_i$, i.i.d. $\mathbb{P}(e_i = a) = 2^{-a}$, $\rho_0 := 1$; mean $1$). By **Tao (2019), Prop. 1.14 (eq. (1.26)–(1.27))** and Remark 1.13 tuple reversal (and multiplying by the unit $d$), normalized $L^1$ mixing gives $\|\rho_q - \rho_m\|_1 \ll_A m^{-A}$ uniformly for $q \ge m \ge 1$ and every $A > 0$.

Read a reverse word $w = (e_1, \dots, e_s)$ from a root, $W := 3^s 2^{-A_s}$, $\beta_w := \sum_{i \le s} d\,3^{i-1} 2^{-A_i}$, and define $(T_w f)(z) := W f(x)$ on the image of $x \mapsto W x + \beta_w : G_{Q - s} \hookrightarrow G_Q$ ($0$ outside), giving $\|T_w f\|_1 = 2^{-A_s} \|f\|_1$. For any prefix-free set $\mathcal{V}$ of lengths $\le h$, $p := \sum_{w \in \mathcal{V}} 2^{-A_s}$, $Q = h + k$, and $1 \le \ell \le Q$, replacing $\rho_k$ by $\rho_{Q - s}$ inside each term (completing $\mathcal{V}$ to a maximal prefix code of depth $\le h$) and applying mixing gives
$$\left\|\sum_{w \in \mathcal{V}} T_w \rho_k - \rho_\ell\right\|_1 \;\le\; 1 - p + O_A(k^{-A} + \ell^{-A}). \tag{1}$$

### Step B: Moving Blocks & Uniform Histogram `(2)–(3)`
Pick integer $J \ge 100$ so $(1 - \theta)(0.15 J - 3) > 6$ (e.g., $J \ge 101$ at $\theta = 1/2$). For sufficiently large $b_0 \ge 2J$ ($b_0 \ge 658$ suffices), set $b_{i+1} := b_i + \lfloor b_i/J \rfloor$, $s_n := \sum_{i < n} b_i$, $b := b_n$, so $J(b - b_0) \le s_n \le 2J(b - b_0)$. Central block $i$ accepts fixed-length-$b_i$ words with $|A_{b_i} - 2 b_i| \le b_i^{2/3}$ (missing mass $O(e^{-c_0 b_i^{1/3}})$, weight $\le 2^{-0.3 b_i}$). Composition bounds every cumulative offset through block $n$ plus any partial block of length $\le 2b$ by $C_0 := |d|\sum_{i \ge 0} 2^{2b_i - 0.3 s_i} \le 2|d|\,4^{b_0}$. For any odd seed $M \ge 16^{b_0}(|d| + 1) L \ge 2 C_0$, all such vertices $v$ obey
$$\frac{M}{2} \;\le\; W_{\mathrm{prefix}} v \;\le\; 2M, \qquad v \;\ge\; \frac{M}{2}\,2^{0.3 s_n - 2b} \;>\; L \qquad (\text{strict positivity for } d = -1, 1, 5). \tag{2}$$
For **any** subset of histories after $n$ complete central blocks, let $H_q(r)$ sum their weights at endpoints $R \equiv r \pmod{3^q}$. Grouping by total valuation gives $2\sum_{i < n} b_i^{2/3} + 1 = O_J(b^{2/3})$ (`E7`) groups; within a group, $W$ is fixed, determinism makes $R$ distinct, $R$ lies in an interval of length $2 C_0 / W$, and for $q \le 3b$ we have $3^q W \le 3^{3b} 2^{-0.3 s_n} \le 3^{3b_0}$ uniformly in $n, M$. Hence
$$\max_r 3^q H_q(r) \;\ll_{b_0, J, d}\; b^{2/3} \;\le\; b \qquad (q \le 3b). \tag{3}$$

### Step C: Nonperiodic Uniform Seed `M`
Let $Z_n(M)$ sum central history weights times $\rho_b(R)$. By `(1)` ($Q = b_n + b_{n+1} \le 2.01 b \le 3b$) and `(3)`, $|Z_{n+1} - Z_n| \le E_n \ll b(b^{-6} + e^{-c_0 b^{1/3}})$ (summable, valid on any subset). Choose $b_0$ so the product of central acceptance probabilities exceeds $0.99$, then $N$ so $\sum_{n \ge N} E_n < 0.05$ and $b_N \ge 2 b_0$. Because $Z_N$ is a function mod $3^q$ ($q = s_N + b_N$) supported on $3$-units with mean $\ge 0.99$, some unit class $c \bmod 3^q$ has $Z_N \ge 0.99$. Among $M_j = (2^{e + 2j} y - d)/3$, $v_3(M_j - M_{j'}) = v_3(j - j')$, so $3^q$ consecutive $j$ sweep all residues mod $3^q$; two periods past $16^{b_0}(|d| + 1) L$ give two candidates $M \in [16^{b_0}(|d| + 1) L, C_1 L]$ with $U_d(M) = y$. At most one is periodic (the unique cycle predecessor of $y$); fix the nonperiodic $M$.

### Steps D–E: Terminal Block & Unique-Depth Mark Charging `(4)`
For large $X$, pick the largest $n$ with $M (4/3)^{s_n + b_n/2} \le X$ and set $l := \lceil \log_2(2X/R) \rceil \in [\frac{1}{2}\gamma b - O(b^{2/3}), (1.5 + 1/(2J))\gamma b + O(b^{2/3})]$ ($\gamma := \log_2(4/3)$). Append a prefix-free terminal word stopping at the first $s \le 2b$ with $A_s \ge H_s := l + \lceil s \log_2 3 \rceil$ and excess $A_s - H_s \le b$ (failure $O(e^{-c_2 b} + 2^{-b})$; `(1)` + `(3)` with $Q = 3b$ over $O(b)$ groups of $l$ gives $O(b^2(b^{-6} + \dots)) = o(1)$).

Remove any history in the first block where it visits $D$. Choosing $\eta$ small enough excludes marks through block $N - 1$ (including $M$ and $y$). Because $M$ is nonperiodic, each subsequent mark $v \in D$ fixes a **unique** inverse prefix from $M$, hence a unique depth and block for a given $X$. Its prefix weight is $\le 2M/v$ by `(2)`, suffix sum is $\le \sum_{j=0}^{2b} 3^j \le 1.5 \cdot 3^{2b}$, endpoint density is $\le 3^{b_{i+1}}$ (total exponent $(2 + 1 + 1/J)\log_2 3 \le 4.78 < 5$), and for $b \ge 2 b_0$ we have $s \ge J b/2$ and $v/M \ge 2^{0.3 s - 2b - 1} \ge 2^{(0.15 J - 3) b}$ (`E7`). Thus the total lost marked mass at the end of that block is
$$\le\; C \frac{M}{v} 2^{5b} \;\le\; C' \left(\frac{M}{v}\right)^\theta. \tag{4}$$
Telescoping surviving mass $S_{i+1} \ge S_i - E_i - L_i$ charges each mark at most once, with total loss $\le C' C_1^\theta \eta < 1/4$, leaving surviving terminal mass $\ge 1/2$ for all large $X$.

### Step F: Shortening `Ψ_j` & Residue Equidistribution `(5)`
Reduce the final exponent by $2j$ ($j := \lfloor (A_s - H_s)/2 \rfloor \le b/2$; stays $\ge 1$ since $A_{s-1} < H_s$). The reduced source $x$ is odd, positive, lies in $[X, 32X)$, satisfies $U_d(x) = U_d(\Psi_j(x))$ where $\Psi_j(x) := 4^j x + d(4^j - 1)/3$, and uniquely determines the history via $(x, j)$. Any reduced $x \notin D$ belongs to $A$ (since $\Psi_j(x) \notin D$ was enforced in Step E), yielding
$$\frac{1}{2} \;\le\; \frac{2M}{X} \sum_{x \in (A \cup D) \cap [X, 32X)} \sum_{0 \le j \le b/2} 4^{-j} \rho_b(\Psi_j(x)). \tag{5}$$
At fixed $m \le b$, replacing $\rho_b$ by $\rho_m$ costs $O(M m^{-6}) \le 1/8$ (since $3^b \le X$ eventually and $\Psi_j$ permutes $G_b$), while $x \in D$ contributes $O(X^{\theta - 1}) = o(1)$ because $D(u) \le \eta (u/L)^\theta$.

By **Petojević–Tamura (2026), `arXiv:2611.39424`, Lemma 13.39 (with $v = d$ on $\mathbb{Z}_2$ Haar, all starts), Thm 13.19 (at $c = \pm 2$ under (13.21) for $(2, 3)$), Cor. 13.41 ($d_r = |d|$), and Remark 13.42** (`E6`), shifts $x \mapsto x + 2|d|$ (applied to all $2$-adic starts) coalesce in balanced time $t$ outside density $f_t(2|d|) + O(2^t/X)$. Before merger, defects come only from hitting $\{\text{odd} \le L\} \cup D$ within $t$ steps (at most $2^{t+2}(L + D(C_{t,d} X) + 1) = o(X)$ starts). Sending $X \to \infty$ then $t \to \infty$ gives $1_A(x) = 1_A(x + 2|d|)$ off $o(X)$ inputs. Because $\gcd(2|d|, 3) = 1$, $A$ is equidistributed mod $3^m$ up to $o(X)$; since $\rho_m \circ \Psi_j$ has mean $1$, `(5)` gives $3/8 \le \frac{8M}{3X} \#(A \cap [X, 32X)) + o(1)$. Setting $X = Y/32$ yields $\underline{\delta}_{\mathrm{nat}}(A) \ge \frac{9}{2048 M} \ge \frac{1}{512 C_1 L}$. $\blacksquare$

---

## 3. Proof of `Theorem 2` (Sharp `c_* (\ln X)^2` Threshold, `[P][C]`)

1. **Dichotomy:** Every odd $3$-unit $y$ has two ordinary unit parents $< 22 y$ among exponents $1..6$, so $A(22 X) \ge 2 A(X) - E(22 X)$. Either $A(X) \gg X^{\ln 2 / \ln 22}$ (power-law) or $A(X) = O(\ln^2 X)$, refined to $A(X) = O(\ln X)$ by counting unit parents of targets $\le \sqrt{X}$ (total odd count $O(\ln^2 X)$, density $0$).
2. **Power-law $\implies$ positive lower density:** Taking $N = A(Y) \gg Y^{0.224}$ unit targets and $r = E(\lceil \exp((22 Y)^{1/12}) \rceil) = O(Y^{1/6}) = o(N)$ marks, the directed-forest bound $\sum (\deg^- - 1)_+ \le r$ leaves $\ge N - r$ unedited chosen parents $y \le 22 Y$ whose entire ordinary inverse trees avoid all edits up to $Z = \lceil \exp((22 Y)^{1/12}) \rceil$. The tail $\theta$-sum of edits above $Z$ is $\ll_\theta (y/Z)^\theta \ln^2 Z \to 0$, so `Theorem 1` yields positive lower natural density along unchanged paths.
3. **Lower bound & attainment at $h = 109$:** Along any zero-density escape, odd unit iterates obey $y_j + 43 \le (y_0 + 43)(3/2)^j$, each having $\ln(X/y_j)/(3\ln 2) + O(1)$ unit parents $\le X$; summing through $j \le \ln(X/(y_0 + 43))/\ln(3/2)$ and subtracting $A(X) = O(\ln X)$ gives $E(X) \ge c_* (\ln X)^2 - O_C(\ln X)$. Conversely, iterating $F(x) = (3x + e)/2$ ($e = 1$ for $3 \bmod 4$, $7$ for $1 \bmod 4$) from $h = 109$ stays $2 \bmod 3$ after $109$, and diverting every off-ray odd unit parent of the ray (explicitly including the unit parents of $109$ itself, `E8`) via $(3x + e')/4$ ($e' \in \{1, 7, 13, 19\}$, $+24$ if landing on $109$, outputs $1 \bmod 6$) creates a zero-density escaping component with $|E(X) - c_* (\ln X)^2| = O(\ln X)$. $\blacksquare$

---

## 4. Proof of `Theorem 3` (`Conjecture W`, $M_\infty > 0$ — Tao Prop. 1.14 Only, `E1–E5`)

1. **Exact identification (`E3`):** At $d = 1$, iterating Dossier #5's $(L_{\mathrm{acc}} h)(x) = 3 \sum_{2^a x \equiv 1 (3)} 2^{-a} h((2^a x - 1)/3)$ gives $D_k(z) = \rho_k(z)$ identically on $\mathbb{Z}/3^k\mathbb{Z}$ (zero on non-units; Tao Lemma 1.12 + Remark 1.13 reversal).
2. **Central-block lower bound on a single favorable unit class (`E2`):** Enlarge $N$ in Step C (at $L = 1$, $d = 1$) so that $K_{\mathrm{hist}} b_n^{-5} \le 0.04$ for all $n \ge N$, and fix one favorable unit class $c \bmod 3^{q_N}$ ($q_N := s_N + b_N$) with $Z_N \ge 0.99$. For any $k \ge s_N + b_N$ and any unit $z' \equiv c \pmod{3^{q_N}}$, pick the largest $n \ge N$ with $s_n + b_n \le k$; then $b_n \le k - s_n < 3 b_n$. Choose a large odd integer $M \equiv z' \pmod{3^k}$ satisfying `(2)` at $L = 1$. Restricting the exact identity $\rho_k(z') = \sum_{|w| = s_n} 3^{s_n} 2^{-A} \rho_{k - s_n}(R_w)$ to central-accepted histories gives a lower bound (since $\rho \ge 0$); by `(3)` with $q = k - s_n < 3 b_n$ and Tao Prop. 1.14, replacing $\rho_{k - s_n}$ by $\rho_{b_n}$ costs $\le K_{\mathrm{hist}} b_n^{-5} \le 0.04$, yielding $\rho_k(z') \ge Z_n(M) - 0.04 \ge 0.99 - 0.05 - 0.04 = 0.90$.
3. **One-step entry from every unit:** For any unit $z \in \mathbb{Z}_3^\times$, the Step C residue sweep finds an exponent $a \le 2 \cdot 3^{q_N} + 2$ with $2^a z \equiv 1 \pmod 3$ and $z' := (2^a z - 1)/3 \equiv c \pmod{3^{q_N}}$. Hence for all $k > s_N + b_N$,
   $$D_k(z) \;=\; \rho_k(z) \;\ge\; 3 \cdot 2^{-a} \rho_{k - 1}(z') \;\ge\; 2^{-2 \cdot 3^{q_N}} \cdot 0.9 \;>\; 0.$$
   For finitely many small $k \le s_N + b_N$, $D_k > 0$ on all units because unit parents always exist. Therefore $M_\infty := \lim_{k \to \infty} M_k = \inf_{k \ge 1} M_k > 0$ (`E1`, qualitative/ineffective, `E5`; $\operatorname{ess\,inf} W_\infty \ge M_\infty$ follows from a.e. convergence of $D_k = \mathbb{E}[W_\infty \mid \mathcal{F}_k]$), and Dossier #5 `Theorem P3` immediately gives $\underline{\delta}_{\log}(\mathrm{Basin}(1)) \ge M_\infty / (20 \ln 2) > 0$ using Tao Prop. 1.14 alone. $\blacksquare$
