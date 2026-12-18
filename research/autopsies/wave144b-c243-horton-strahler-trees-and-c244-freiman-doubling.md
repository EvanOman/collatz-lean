# Wave 144B: Horton–Strahler Branching Order & Tokunaga Self-Similarity (`Continent 243`) & Freiman `$3K - 4$` Small-Doubling Cycle Exclusion (`Continent 244`)

**Wave:** 144B (Stage-1 Exploration Reports — Candidate Dossier `#88`, Elimination Filter Tests `270–271`, 0 LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md))
**Status:** Independently replay-verified (`bellman_cert.c`, `exact_trees.c`, `iid_controls.c`, `value_trees.c`, `basin_trees.c`, `verify.py`, `p1_congruent_rhin.py`, `p2_freiman_3k4.py`, `p3_consec_3ap_gp.py`, `p3_ap_gp_and_census.c`; `0` warnings, `0` errors, under `ulimit -v 240000` and `timeout 12s`).

---

## Part I — Continent 243 (`Test 270`): Horton–Strahler Branching Order, Mod-$q^k$ Tropical Bellman Envelopes, and Tokunaga Self-Similarity of Inverse Collatz Trees

# Horton–Strahler Branching Order, Mod-$q^k$ Tropical Bellman Envelopes, Tokunaga Structure, and Complete-Binary-Tree Capacity of Inverse Collatz Trees

**Scope & Epistemic Tagging:** Every claim is tagged `[P]` (rigorously proved, with finite certificates verified by exact arithmetic where applicable), `[C]` (exact or Monte Carlo computational finding), `[R: ...]` (standard reference), or `[H]` (heuristic / open conjecture). All computational artifacts (`bellman_cert.c`, `exact_trees.c`, `iid_controls.c`, `value_trees.c`, `basin_trees.c`, `verify.py`) are orchestrated by `replay.sh` and verified under strict memory (`240 MB`) and wall-clock (`12s` per binary) caps with zero warnings (`-O2 -Wall -Wextra -Werror -std=c11`) and independent pure-Python cross-checks.

---

## Executive Summary & Headline Theorems

We investigate the **nonlinear tropical Horton–Strahler (register) number** $\mathrm{HS}(T)$ — equivalently, the maximum height $k-1$ of a complete binary tree $K_2^{(k-1)}$ embedding as a rooted topological minor (subdivision) — of the finite inverse Collatz trees $\mathcal{B}_H(r; q, d)$ (depth-$H$ truncation) and $\mathcal{B}_{\le X}(r; q, d)$ / $\mathcal{T}^{\mathrm{basin}}_{\le X}(r; q, d)$ (value-bounded and full basin truncations) across $3x+1$, $3x-1$, $3x+5$, $5x+1$, and $7x+1$.

1. **Certified Tropical Bellman Sandwich Theorem (`[P]` + `[C]`):** For every odd $q \ge 3$ and odd $d$ with $\gcd(q, d) = 1$, lifting the inverse branching automaton modulo $2q^k$ with worst-case $\min$ / $\max$ over unknown higher $q$-adic digits yields monotone, additively shift-equivariant tropical Bellman operators on the **live coset** $S_k = \{c \in \mathbb{Z}/2q^k\mathbb{Z} : c \bmod q \in d \cdot \langle 2 \rangle\}$ (for all $k \ge 2$). Finite shift-certificate inequalities $L_{H_0+P} \ge L_{H_0} + G$ (with $\min_{S_k} L_{H_0} \ge 2$) and $U_{H_0+P} \le U_{H_0} + G$ unconditionally prove uniform asymptotic bounds valid for **every** live root $r \ge 1$ ($r \bmod q \in d \cdot \langle 2 \rangle$):
   - **Standard $3x+1$** (and all $3x+d$ with $\gcd(d, 6) = 1$), $k = 11$ ($M = 354{,}294$):
     $$\frac{22}{87} = 0.2528736 \;\le\; \liminf_{H\to\infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \limsup_{H\to\infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \frac{53}{199} = 0.2663317.$$
     This strictly beats the naive leaf-count log-bound $\log_2(\lambda_{\mathrm{std}}(3)) = 0.3377255$ by **$21.1\%$** (and already at $k=2$, Mod 18, a 5-line hand proof gives $[1/5, 1/3] = [0.2000, 0.3333]$, strictly beating $\log_2(\lambda_{\mathrm{std}}(3))$!).
   - **Compressed $3x+1$** ($T(n) = n/2, (3n+1)/2$, where leaf growth is $4/3$ and $\log_2(4/3) = 0.4150375$), $k = 12$ ($M = 531{,}441$):
     $$\frac{28}{95} = 0.2947368 \;\le\; \liminf_{H\to\infty} \frac{\mathrm{HS}(\mathcal{B}_H^{\mathrm{comp}}(r))}{H} \;\le\; \limsup_{H\to\infty} \frac{\mathrm{HS}(\mathcal{B}_H^{\mathrm{comp}}(r))}{H} \;\le\; \frac{37}{122} = 0.3032787.$$
     This beats $\log_2(4/3)$ by **$26.9\%$** within a certified window of width $0.00854$.
   - **Standard $5x+1$** ($k = 7$, $M = 156{,}250$): $\gamma_{\mathrm{HS}}^{\mathrm{std}}(5, 1) \in \bigl[\frac{1}{6},\, \frac{5}{27}\bigr] = [0.1666667,\, 0.1851852]$ vs $\log_2(\lambda_{\mathrm{std}}(5)) = 0.2275198$.
   - **Standard $7x+1$** ($k = 6$, $M = 235{,}298$): Because $\omega_7 = \mathrm{ord}_7(2) = 3 < \phi(7) = 6$, **$4/7$ of all integers** ($r \equiv 0, 3, 5, 6 \pmod 7$) spawn dead unary rays ($\mathrm{HS} \equiv 1$, $\gamma_{\mathrm{HS}} = 0$). On the live quadratic-residue coset $\{1, 2, 4\} \pmod 7$ (density $3/7$), $\gamma_{\mathrm{HS}}^{\mathrm{std}}(7, 1) \in \bigl[\frac{16}{147},\, \frac{2}{15}\bigr] = [0.1088435,\, 0.1333333]$ vs $\log_2(\lambda_{\mathrm{std}}(7)) = 0.1722099$.

2. **Exact $\omega_q$-Invariant Leaf-Growth Theorem (`[P]`):** For every odd $q \ge 3$ and odd $d$ with $\gcd(q, d) = 1$, on the live coset $d \cdot \langle 2 \rangle \pmod q$ of density $\omega_q / q$, the multiplicative order $\omega_q = \mathrm{ord}_q(2)$ cancels identically out of the Markov leaf-count characteristic equation, yielding exact closed-form growth rates independent of $\omega_q$:
   $$\lambda_{\mathrm{std}}(q) = \frac{1 + \sqrt{1 + 4/q}}{2}, \qquad \lambda_{\mathrm{comp}}(q) = \frac{q + 1}{q}.$$
   In contrast, the Horton–Strahler efficiency $\gamma_{\mathrm{HS}} / \log_2 \lambda_{\mathrm{std}}$ **does** depend on $\omega_q$: it drops from $\approx 0.77$ ($q=3, 5$, primitive roots) to $\approx 0.70$ ($q=7$, where $4/7$ dead-ray waste inflates $R_B(1) = 3.468$).

3. **Counterintuitive Mod-18 Anti-Resonance Boost (`[P]` + `[C]`):** Contrary to the naive guess that mod-18 anti-resonance depresses branching order, exact survival-function DP for a matched **Mod-6 i.i.d.** tree (identical $\lambda_{\mathrm{std}}(3)$ and identical $1/3$ dead-ray probability, but without mod-18 anti-resonance) yields $\gamma_{\mathrm{HS}}^{\mathrm{mod6}} = 0.2375938$. Our certified Collatz lower bound $\frac{22}{87} = 0.2528736$ **strictly exceeds** $\gamma_{\mathrm{HS}}^{\mathrm{mod6}}$ (`+6.4%` minimum proved; `+9.5%` empirical at $\approx 0.260$). Mechanism: deterministic mod-18 anti-bunching ($4 \to 16 \to 10 \to 4 \pmod{18}$) prevents consecutive dead branches along any left spine, collapsing subtree variance from $0.472$ to $\approx 0.14$–$0.24$ and boosting equal-order collisions $\mathrm{HS}(k, k) = k + 1$.

4. **Failure of Classical Tokunaga Self-Similarity & Discovery of the Banded + Boundary-Spike Law (`[C]` + `[P]`):** On $\mathcal{B}_{73}(1)$ ($82.7\text{M}$ nodes, $17.3\text{M}$ leaves, $\mathrm{HS} = 20$), classical exponential Tokunaga scaling $T_{i, i-k} = a c^{k-1}$ is **killed**. Instead, $\mathcal{B}_H(1)$ obeys a **sparse banded + rank-1 boundary law**:
   - $T_{i, i-1} \approx 0.445$, $T_{i, i-2} \approx 0.026$, and **$T_{i, j} = 0$ identically for all $2 \le j \le i - 3$** (zero occurrences across $82.7\text{M}$ nodes, vs $T_{i, i-3} \approx 0.018$ in the Mod-6 i.i.d. control);
   - a persistent **$j = 1$ boundary spike** $T_{i, 1} \approx 0.482$ (independent of $i \ge 4$) generated exclusively by dead $0 \pmod 3$ side-rays;
   - $R_B(i) \to 2.456$ (matching $\lambda_{\mathrm{std}}(3)^{1/\gamma_{\mathrm{HS}}}$ and the exact Tokunaga conservation identity $R_B = 2 + T_1 + T_2/R_B$ to 4 digits) and $R_L(i) \to 1.000$ (constant mean stream length $\approx 4.23$ vertices).

5. **Truncation Phase Transition in Value-Bounded & Full Basin Trees (`[C]`):** Switching from depth-truncation $\mathcal{B}_H(1)$ to value-bounded $\mathcal{B}_{\le X}(1)$ ($X \le 10^7$) or full basin $\mathcal{T}^{\mathrm{basin}}_{\le X}(1)$ ($X \le 5 \times 10^5$) triggers a sharp structural transition: $R_B$ jumps from $2.456$ to $\approx 3.75$–$3.85$ (near the critical Galton–Watson value $4$, giving $\mathrm{HS}(\mathcal{B}_{\le X}(1)) \approx \frac{1}{2} \log_2 X$), the interior Tokunaga band-gap disappears ($T_{i, i-k} > 0$ for all $k$, peaking at $k = 3$ then decaying), while $R_L \to 1$ persists ($\bar{v}_i \approx 18$ vertices). Strictly value-bounded density $|\mathcal{B}_{\le X}(1)| / X \to 0.3971$ for $3x+1$ (partitioned into three nearly equal thirds $0.131, 0.127, 0.138$ across $r = 1, 5, 17$ for $3x-1$), whereas positive-drift maps $5x+1$ and $7x+1$ collapse to $6.7 \times 10^{-4} X$ ($\mathrm{HS} = 6$) and $4.4 \times 10^{-5} X$ ($\mathrm{HS} = 4$).

6. **Generalized $(\mathbb{Z}/2q^k\mathbb{Z})^\times$ Unit-Scaling Invariance & Honest Global Barrier (`[P]` + `[C]`):** For every odd $d$ coprime to $q$, multiplication $c \mapsto d c \pmod{2q^k}$ is an **exact graph isomorphism** between the mod-$2q^k$ inverse branching automata of $qx + 1$ and $qx + d$ (verified with $0$ mismatches across $3x\pm 1$, $3x\pm 5$, $5x\pm 1$, $5x+3$, $7x-1$). Therefore **every** depth-based Horton–Strahler, Tokunaga, and complete-binary-tree minor invariant is 100% blind to the distinction between $3x+1$ (conjectured single cycle) and $3x-1$ / $3x+5$ (multiple cycles). Pure tree topology cannot prove the Collatz conjecture without coupling to Archimedean value-bounds.

---

## 1. Definitions, Live Cosets, and Exact Leaf-Growth Algebra

### 1.1 Inverse Trees and Horton–Strahler Order
For odd $q \ge 3$ and odd $d$ with $\gcd(q, d) = 1$, consider the standard map $C_{q, d}(n) = n/2$ ($n$ even), $qn + d$ ($n$ odd). Each positive integer $x \ge 1$ has:
- a **left child** $2x$ (always valid and positive), and
- a **right child** $y = (x - d)/q$ whenever $x \equiv d + q \pmod{2q}$ and $y$ is a positive odd integer distinct from the root $r$.

Since $C_{q, d}$ is a function (every vertex has out-degree $1$ forward, hence in-degree $1$ in the inverse graph), the only possible cycle-closing edge encountered in an inverse traversal from $r$ is the unique back-edge $C_{q, d}(r) \to r$ when $r$ lies on a cycle. Omitting $y = r$ therefore yields a genuine acyclic rooted binary tree $\mathcal{B}(r; q, d)$, whose depth-$H$ truncation is $\mathcal{B}_H(r; q, d)$.

We also analyze the **compressed map** $T_{q, d}(n) = n/2$ ($n$ even), $(qn + d)/2$ ($n$ odd), where branching occurs at $x \equiv d \cdot 2^{-1} \pmod q$ with left child $2x$ and right child $(2x - d)/q$ (automatically odd whenever $q \mid (2x - d)$), yielding $\mathcal{B}_H^{\mathrm{comp}}(r; q, d)$.

The **Horton–Strahler (register) number** $\mathrm{HS}(T)$ `[R: Ershov 1958; Flajolet–Raoult–Vuillemin 1979]` is defined recursively by $\mathrm{HS}(\text{leaf}) = 1$, $\mathrm{HS}(u) = \mathrm{HS}(u_1)$ for unary nodes, and $\mathrm{HS}(u) = \mathrm{HS}_{\oplus}(\mathrm{HS}(u_1), \mathrm{HS}(u_2))$ for binary nodes, where
$$\mathrm{HS}_{\oplus}(a, b) := \max(a, b) + \mathbf{1}_{a = b}.$$

**Lemma 1.1 (Complete-Binary-Tree Minor Equivalence & Leaf Bound `[P]`):** For every finite rooted tree $T$, $\mathrm{HS}(T) \ge k$ if and only if the complete binary tree $K_2^{(k-1)}$ of height $k - 1$ embeds in $T$ as a rooted topological minor (subdivision). Consequently, $|L(T)| \ge 2^{\mathrm{HS}(T) - 1}$, $|V(T)| \ge 2^{\mathrm{HS}(T)} - 1$, and $\mathrm{HS}(T) \le \lfloor \log_2 |L(T)| \rfloor + 1$.

*Proof:* Standard induction on $k$: $K_2^{(0)}$ is a single vertex ($\mathrm{HS} = 1$). If $\mathrm{HS}(v) = k$ arises from two children $u, w$ with $\mathrm{HS}(u) = \mathrm{HS}(w) = k - 1$, disjoint subdivisions of $K_2^{(k-2)}$ inside the subtrees of $u$ and $w$ combine at $v$ into a subdivision of $K_2^{(k-1)}$; if $\mathrm{HS}(v) = k$ is inherited from one child, the subdivision is inherited directly. Conversely, $\mathrm{HS}$ is non-decreasing under edge subdivision and tree inclusion, and $\mathrm{HS}(K_2^{(k-1)}) = k$. $\square$

### 1.2 Live Cosets and Exact $\omega_q$-Invariant Leaf-Growth Theorem
Let $\omega_q := \mathrm{ord}_q(2)$ be the multiplicative order of $2$ modulo $q$, and let $\langle 2 \rangle \le (\mathbb{Z}/q\mathbb{Z})^\times$ be the subgroup generated by $2$.

**Proposition 1.2 (Live-Coset Dichotomy `[P]`):** A positive integer $r$ ever reaches a branching residue $x \equiv d + q \pmod{2q}$ under repeated doubling $x \mapsto 2x$ if and only if $r \bmod q \in d \cdot \langle 2 \rangle \pmod q$. Every integer outside this live coset (exact asymptotic density $1 - \omega_q / q$) spawns a **dead unary ray** $\{r, 2r, \dots, 2^H r\}$ with $|L(\mathcal{B}_H(r))| = 1$ and $\mathrm{HS}(\mathcal{B}_H(r)) = 1$ for all $H \ge 0$.

- For $q = 3$: $\omega_3 = 2 = \phi(3)$, live density $2/3$, dead density $1/3$ ($r \equiv 0 \pmod 3$).
- For $q = 5$: $\omega_5 = 4 = \phi(5)$, live density $4/5$, dead density $1/5$ ($r \equiv 0 \pmod 5$).
- For $q = 7$: $\omega_7 = 3 = \phi(7)/2$, live density **$3/7$** ($r \equiv 1, 2, 4 \pmod 7$ for $d = 1$), dead density **$4/7$** ($r \equiv 0, 3, 5, 6 \pmod 7$).

**Theorem 1.3 (Exact $\omega_q$-Invariant Leaf-Growth Rates `[P]`):** On the live coset $d \cdot \langle 2 \rangle \pmod q$, the exact Markov mean leaf-count growth rates $\lambda_{\mathrm{std}}(q)$ (standard map) and $\lambda_{\mathrm{comp}}(q)$ (compressed map) are independent of $\omega_q$:
$$\lambda_{\mathrm{std}}(q) = \frac{1 + \sqrt{1 + 4/q}}{2}, \qquad \lambda_{\mathrm{comp}}(q) = \frac{q + 1}{q}.$$

*Proof:* Starting from the unique branching residue $c^* \equiv d + q \pmod{2q}$, the left spine $x \mapsto 2x$ returns to $c^*$ after exact delay $\omega_q$. The right child $y = (x - d)/q$ is odd and uniformly distributed across all $q$ residue classes mod $q$; the $\omega_q$ live classes $2^{-s} d \pmod q$ ($s = 1, \dots, \omega_q$) require exactly $s$ doublings to reach $c^*$, giving total right-branch delays $1 + s$ ($s = 1, \dots, \omega_q$) with probability $1/q$ each, and a dead ray with probability $1 - \omega_q / q$. The renewal equation for exponential growth $\lambda^H$ is therefore
$$1 = \lambda^{-\omega_q} + \frac{1}{q} \sum_{s = 1}^{\omega_q} \lambda^{-(s + 1)} = \lambda^{-\omega_q} + \frac{1}{q \lambda} \cdot \frac{1 - \lambda^{-\omega_q}}{\lambda - 1}.$$
For $\lambda > 1$, dividing both sides by $1 - \lambda^{-\omega_q} > 0$ cancels $\omega_q$ identically and yields $q \lambda(\lambda - 1) = 1$, whose unique root $> 1$ is $\lambda_{\mathrm{std}}(q) = \frac{1 + \sqrt{1 + 4/q}}{2}$. In the compressed map, right-branch delays are $s = 1, \dots, \omega_q$ (one step shorter), giving $1 - \lambda^{-\omega_q} = \frac{1}{q} \cdot \frac{1 - \lambda^{-\omega_q}}{\lambda - 1}$ and hence $\lambda_{\mathrm{comp}}(q) = (q + 1)/q$. $\square$

Explicitly (verified to $< 10^{-13}$ for all odd $q = 3, \dots, 21$ in `verify.py` `[C]`):
- $q = 3$: $\lambda_{\mathrm{std}}(3) = \frac{3 + \sqrt{21}}{6} = 1.2637626$ ($\log_2 \lambda = 0.3377255$); $\lambda_{\mathrm{comp}}(3) = \frac{4}{3}$ ($\log_2 \lambda = 0.4150375$).
- $q = 5$: $\lambda_{\mathrm{std}}(5) = \frac{5 + 3\sqrt{5}}{10} = 1.1708204$ ($\log_2 \lambda = 0.2275198$); $\lambda_{\mathrm{comp}}(5) = \frac{6}{5}$ ($\log_2 \lambda = 0.2630344$).
- $q = 7$: $\lambda_{\mathrm{std}}(7) = \frac{7 + \sqrt{77}}{14} = 1.1267832$ ($\log_2 \lambda = 0.1722099$; matches exact $\mathcal{B}_{110}(1)$ empirical $L^{1/110} = 1.126791$ to 5 digits!); $\lambda_{\mathrm{comp}}(7) = \frac{8}{7}$ ($\log_2 \lambda = 0.1926451$).

---

## 2. Pillar 1: Mod-$2q^k$ Tropical Bellman Envelopes & Certified Rates

### 2.1 Operator Theory and Finite-Certificate Soundness
Fix odd $q \ge 3$, odd $d$ ($\gcd(q, d) = 1$), and precision $k \ge 2$. Let $M_k = 2 q^k$ (standard map) or $M_k = q^k$ (compressed map), with step $s_k = M_k / q$, live subspace $S_k = \{c \in \mathbb{Z}/M_k\mathbb{Z} : c \bmod q \in d \cdot \langle 2 \rangle\}$, and dead subspace $Z_k = (\mathbb{Z}/M_k\mathbb{Z}) \setminus S_k$.

Define the upper and lower tropical Bellman sequences $U_H^{(k)}, L_H^{(k)}: \mathbb{Z}/M_k\mathbb{Z} \to \mathbb{Z}_{\ge 1}$ by $U_0^{(k)}(c) = L_0^{(k)}(c) = 1$ and, for $H \ge 1$:
- If $c$ is not a branching residue: $U_H^{(k)}(c) = U_{H-1}^{(k)}(2c \bmod M_k)$ and $L_H^{(k)}(c) = L_{H-1}^{(k)}(2c \bmod M_k)$.
- If $c$ is a branching residue with $q$ inverse lifts $y_j(c) = \frac{c - d}{q} + j \cdot s_k \bmod M_k$ ($j = 0, \dots, q-1$; or $\frac{2c - d}{q} + j \cdot s_k$ for compressed):
  $$U_H^{(k)}(c) = \mathrm{HS}_{\oplus}\!\Bigl(U_{H-1}^{(k)}(2c),\, \max_{0 \le j < q} U_{H-1}^{(k)}(y_j(c))\Bigr), \qquad L_H^{(k)}(c) = \mathrm{HS}_{\oplus}\!\Bigl(L_{H-1}^{(k)}(2c),\, \min_{0 \le j < q} L_{H-1}^{(k)}(y_j(c))\Bigr).$$

**Theorem 2.1 (Uniform Bellman Sandwich & Finite-Certificate Soundness `[P]`):**
1. *(Exact Monotonicity & Shift-Equivariance on $S_k$):* The binary operation $\mathrm{HS}_{\oplus}(a, b)$ is monotone non-decreasing in both arguments and satisfies $\mathrm{HS}_{\oplus}(a + \Delta, b + \Delta) = \mathrm{HS}_{\oplus}(a, b) + \Delta$ for all $\Delta \in \mathbb{Z}$. Moreover, for every $k \ge 2$, all $q$ lifts $y_0(c), \dots, y_{q-1}(c)$ of a branching state $c \in S_k$ share the **same** residue modulo $q$ (since $q \mid s_k$ for $k \ge 2$), so either all $q$ lifts lie in $S_k$, or all $q$ lifts lie in $Z_k$ (where $U_H = L_H \equiv 1$). On the cone $\mathcal{K}_k = \{f : \mathbb{Z}/M_k\mathbb{Z} \to \mathbb{Z}_{\ge 1} \mid f|_{S_k} \ge 2,\; f|_{Z_k} \equiv 1\}$, any branching state with lifts in $Z_k$ satisfies $\mathrm{HS}_{\oplus}(f(2c), 1) = f(2c)$ (since $f(2c) \ge 2 > 1$). Hence both $\mathcal{T}_U^{(k)}$ and $\mathcal{T}_L^{(k)}$ are **monotone and additively shift-equivariant** on $\mathcal{K}_k$: shifting $f|_{S_k} \mapsto f|_{S_k} + \Delta$ ($\Delta \ge 0$) shifts $(\mathcal{T} f)|_{S_k} \mapsto (\mathcal{T} f)|_{S_k} + \Delta$.
2. *(Root-Uniform Sandwich):* For $d = 1$, every positive $x \equiv q + 1 \pmod{2q}$ satisfies $(x - 1)/q \ge 1$, so the only omitted right child in $\mathcal{B}_H(r)$ can be the single cycle-closing edge $C_{q,1}(r) \to r$. Because omitting a child never increases $\mathrm{HS}$,
   $$\mathrm{HS}(\mathcal{B}_H(r)) \le U_H^{(k)}(r \bmod M_k) \qquad \forall r \ge 1,\ \forall H \ge 0.$$
   Conversely, if $r \in S_k$ does **not** lie on a cycle of $C_{q, 1}$, zero edges are omitted anywhere in $\mathcal{B}_H(r)$, so
   $$L_H^{(k)}(r \bmod M_k) \le \mathrm{HS}(\mathcal{B}_H(r)) \le U_H^{(k)}(r \bmod M_k) \qquad \forall H \ge 0.$$
   If $r$ lies on a finite cycle $\mathcal{C}$, let $s(r) \ge 1$ be minimal with $2^{s(r)} r \notin \mathcal{C}$ (e.g., $s(1) = 3$, $2^3 \cdot 1 = 8$ for $3x+1$). Then $2^{s(r)} r$ is cycle-free, live, and sits at depth $s(r)$ in $\mathcal{B}_H(r)$, so $L_{H - s(r)}^{(k)}(2^{s(r)} r \bmod M_k) \le \mathrm{HS}(\mathcal{B}_H(r))$ for all $H \ge s(r)$.
3. *(Finite-Certificate Asymptotic Bounds):* If for some $H_0 \ge 1$, $P \ge 1$, and integers $G_L, G_U \ge 1$ we have $\min_{c \in S_k} L_{H_0}^{(k)}(c) \ge 2$ and
   $$L_{H_0 + P}^{(k)}(c) \ge L_{H_0}^{(k)}(c) + G_L, \qquad U_{H_0 + P}^{(k)}(c) \le U_{H_0}^{(k)}(c) + G_U \qquad (\forall c \in S_k),$$
   then by induction on $m \ge 0$ via Part 1, $L_{H_0 + mP}^{(k)} \ge L_{H_0}^{(k)} + m G_L$ and $U_{H_0 + mP}^{(k)} \le U_{H_0}^{(k)} + m G_U$ on $S_k$, proving unconditionally for every live root $r$:
   $$\frac{G_L}{P} \;\le\; \liminf_{H \to \infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \limsup_{H \to \infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \frac{G_U}{P}. \qquad \square$$

### 2.2 Hand Proof at $k = 2$ (Mod 18): Beating $\log_2(\lambda_{\mathrm{std}}(3))$ Elementary-Style
Modulo $18$ for $3x + 1$, the branching residues are $\{4, 10, 16\}$. At $c = 10$, all three lifts $\{3, 9, 15\}$ are dead ($0 \pmod 3$), while $2 \cdot 10 \equiv 2 \to 4 \pmod{18}$ in delay $2$; hence once $f|_{S_2} \ge 2$, $f_H(10) = f_{H-2}(4)$. Eliminating $f_H(10)$ collapses the entire 18-state Bellman recurrence to a **2-state system** in $x_H = f_H(4)$ and $y_H = f_H(16)$ (`[P]`, verified identically for $H = 10, \dots, 120$ in `verify.py`):
- At $c = 4$: left child reaches $16$ in delay $2$ ($y_{H-2}$); lifts $\{1, 7, 13\}$ reach $\{4, 10, 16\}$ in delay $3$, yielding $\{x_{H-3}, x_{H-5}, y_{H-3}\}$.
- At $c = 16$: left child reaches $10$ in delay $2$ ($= x_{H-4}$, total delay **4**!); lifts $\{5, 11, 17\}$ reach $\{10, 4, 16\}$ in delay $2$, yielding $\{x_{H-4}, x_{H-2}, y_{H-2}\}$.

Thus:
$$U_H(4) = \mathrm{HS}_{\oplus}\!\bigl(U_{H-2}(16),\, \max(U_{H-3}(4), U_{H-3}(16), U_{H-5}(4))\bigr), \quad U_H(16) = \mathrm{HS}_{\oplus}\!\bigl(U_{H-4}(4),\, \max(U_{H-2}(4), U_{H-2}(16), U_{H-4}(4))\bigr),$$
and symmetrically for $L_H$ with $\min$. By exact finite verification for $H \le 35$ (`verify.py`), $U_{H+3}(c) = U_H(c) + 1$ and $L_{H+5}(c) = L_H(c) + 1$ identically for all $c \in S_2$ and $H \ge 30$. This yields an **elementary, hand-checkable proof (`[P]`)** that for all live $r \not\equiv 0 \pmod 3$:
$$\frac{1}{5} = 0.2000000 \;\le\; \liminf_{H \to \infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \limsup_{H \to \infty} \frac{\mathrm{HS}(\mathcal{B}_H(r))}{H} \;\le\; \frac{1}{3} = 0.3333333 \;<\; 0.3377255 = \log_2 \lambda_{\mathrm{std}}(3).$$

### 2.3 Certified Bellman Envelope Hierarchy (`bellman_cert.c`, `[P]` + `[C]`)

All lower certificates satisfy $\min_{c \in S_k} L_{H_0}(c) \ge 17 \ge 2$ (`Lmin(s)` verified explicitly by `bellman_cert.c`). Entries marked `exact per.` achieved exact constant increment across all states in $S_k$.

#### Table 2.1 — Standard (Uncompressed) $3x + 1$ ($\log_2 \lambda_{\mathrm{std}}(3) = 0.3377255$)
| $k$ | $M_k = 2 \cdot 3^k$ | $H_0 \to H_{\max}$ | Certified Lower $\underline{\gamma}_k$ (`[P]`) | Certified Upper $\overline{\gamma}_k$ (`[P]`) | Gap $\overline{\gamma}_k - \underline{\gamma}_k$ |
|---:|---:|---:|---|---|---:|
| 2 | 18 | $250 \to 500$ | $1/5 = 0.2000000$ (exact per.) | $1/3 = 0.3333333$ (exact per.) | $0.13333$ |
| 3 | 54 | $250 \to 500$ | $2/9 = 0.2222222$ (exact per.) | $5/17 = 0.2941176$ (exact per.) | $0.07190$ |
| 4 | 162 | $250 \to 500$ | $1/4 = 0.2500000$ (exact per.) | $2/7 = 0.2857143$ (exact per.) | $0.03571$ |
| 5 | 486 | $250 \to 500$ | $1/4 = 0.2500000$ (exact per.) | $3/11 = 0.2727273$ (exact per.) | $0.02273$ |
| 6 | 1,458 | $250 \to 500$ | $1/4 = 0.2500000$ (exact per.) | $16/59 = 0.2711864$ (exact per.) | $0.02119$ |
| 7 | 4,374 | $250 \to 500$ | $1/4 = 0.2500000$ (exact per.) | $24/89 = 0.2696629$ (exact per.) | $0.01966$ |
| 8 | 13,122 | $250 \to 500$ | $1/4 = 0.2500000$ (exact per.) | $25/93 = 0.2688172$ (exact per.) | $0.01882$ |
| 9 | 39,366 | $300 \to 600$ | $1/4 = 0.2500000$ (exact per.) | $64/239 = 0.2677824$ | $0.01778$ |
| 10 | 118,098 | $300 \to 600$ | $24/95 = 0.2526316$ (exact per.) | $67/251 = 0.2669323$ | $0.01430$ |
| **11** | **354,294** | **$300 \to 600$** | **$22/87 = 0.2528736$ (exact per.)** | **$53/199 = 0.2663317$** | **$0.01346$** |

#### Table 2.2 — Compressed $3x + 1$ ($\log_2(4/3) = 0.4150375$)
| $k$ | $M_k = 3^k$ | Certified Lower $\underline{\gamma}_k^{\mathrm{comp}}$ (`[P]`) | Certified Upper $\overline{\gamma}_k^{\mathrm{comp}}$ (`[P]`) | Gap |
|---:|---:|---|---|---:|
| 2 | 9 | $1/4 = 0.2500000$ (exact per.) | $1/3 = 0.3333333$ (exact per.) | $0.08333$ |
| 4 | 81 | $7/24 = 0.2916667$ (exact per.) | $5/16 = 0.3125000$ (exact per.) | $0.02083$ |
| 8 | 6,561 | $19/65 = 0.2923077$ (exact per.) | $34/111 = 0.3063063$ (exact per.) | $0.01400$ |
| 10 | 59,049 | $72/245 = 0.2938776$ | $21/69 = 0.3043478$ | $0.01047$ |
| **12** | **531,441** | **$28/95 = 0.2947368$** | **$37/122 = 0.3032787$** | **$0.00854$** |

#### Table 2.3 — Standard $5x + 1$ and $7x + 1$ (Live Coset Only)
| System | Live Density | $\log_2 \lambda_{\mathrm{std}}(q)$ | Best $k$ ($M_k$) | Certified Lower $\underline{\gamma}_k$ (`[P]`) | Certified Upper $\overline{\gamma}_k$ (`[P]`) | Efficiency $\gamma / \log_2 \lambda$ |
|---|---:|---:|---:|---|---|---|
| $3x + 1$ | $2/3$ | $0.3377255$ | $11$ ($354{,}294$) | $22/87 = 0.2528736$ | $53/199 = 0.2663317$ | $[0.749,\, 0.789]$ |
| $5x + 1$ | $4/5$ | $0.2275198$ | $7$ ($156{,}250$) | $1/6 = 0.1666667$ | $5/27 = 0.1851852$ | $[0.733,\, 0.814]$ |
| $7x + 1$ | **$3/7$** | $0.1722099$ | $6$ ($235{,}298$) | $16/147 = 0.1088435$ | $2/15 = 0.1333333$ | $[0.632,\, 0.774]$ (emp. $\approx 0.70$) |

### 2.4 Matched Stochastic Controls: Proved Variance-Suppression Boost from Mod-18 Anti-Resonance
Using the exact numerically stable survival-function identity for independent $A, B$ (`iid_controls.c`, $q_X(m) := \mathbb{P}(X \ge m)$):
$$q_{\mathrm{HS}_{\oplus}(A, B)}(m) = q_A(m) + q_B(m) - q_A(m) q_B(m) + \bigl(q_A(m-1) - q_A(m)\bigr)\bigl(q_B(m-1) - q_B(m)\bigr),$$
we compute exact asymptotic Horton–Strahler speeds ($H = 1500$, slope over $[1200, 1500]$) across four progressively faithful stochastic controls:

| Model (all matched to $\lambda_{\mathrm{std}}(3)$ or $\lambda_{\mathrm{comp}}(3)$) | Standard $3x+1$ $\gamma$ | Std $\mathrm{Var}(H)$ | Compressed $3x+1$ $\gamma$ | Comp $\mathrm{Var}(H)$ |
|---|---:|---:|---:|---:|
| Control 1: Unstructured i.i.d. GW ($p = \lambda - 1$) | $0.21842087$ | $1.0012$ | $0.27147480$ | $0.8996$ |
| Control 2: Mod-$2q$ i.i.d. (**NO** mod-18 anti-resonance, $1/3$ dead rays) | **$0.23759384$** | **$0.4717$** | **$0.28374975$** | **$0.5869$** |
| Control 3: Mod-$2q^2$ Markov ($k=2$, **WITH** mod-18 anti-resonance) | $0.25660149$ | $0.2081$ | $0.30379356$ | $0.0842$ |
| Control 4: Mod-$2q^3$ Markov ($k=3$) | $0.25919286$ | $0.1777$ | $0.30029331$ | $0.0800$ |
| Control 5: Mod-$2q^4$ Markov ($k=4$) | $0.26159019$ | $0.2497$ | $0.30000001$ | $3 \times 10^{-6}$ |
| Control 6: Mod-$2q^5$ Markov ($k=5$) | $0.26001083$ | $0.0034$ | $0.29999442$ | $1 \times 10^{-6}$ |
| **Real Deterministic Collatz (Certified Bellman `[P]`)** | **$[0.25287, 0.26633]$** | **$\approx 0.14$–$0.24$** | **$[0.29474, 0.30328]$** | **$\approx 0.12$–$0.25$** |

**Key Insight (`[P]` + `[C]`):** Real deterministic Collatz ($3x+1$) is **unconditionally proved** to have strictly higher Horton–Strahler growth rate than the matched Mod-6 i.i.d. tree ($\underline{\gamma}_{11} = 0.25287 > 0.23759 = \gamma_{\mathrm{mod6}}$; compressed $\underline{\gamma}_{12}^{\mathrm{comp}} = 0.29474 > 0.28375 = \gamma_{\mathrm{mod3}}$). Because $\mathrm{HS}_{\oplus}(a, b)$ rewards *equal* subtree orders, the periodic mod-18 anti-bunching of dead rays ($4 \to 16 \to 10 \to 4 \pmod{18}$) prevents consecutive dead branches along left spines, slashing subtree variance by $> 2\times$ and strictly accelerating register-number growth.

**Honest Negative Finding on Rational Speed Locking (`[C]`):** Although the finite-state Markov models at $k = 5, 6$ exhibit dramatic wave-steepening ($\mathrm{Var} \to 10^{-6}$) and apparent rational locking onto $0.3000000 = 3/10$ (compressed) and $0.2600000 = 13/50$ (standard), testing $k = 7$ ($M = 2{,}187$) on compressed $3x+1$ **unlocked** the speed from $3/10$ to $0.2971631$ (`var = 1e-5`). Meanwhile, true deterministic Collatz bulk roots at $H = 30, \dots, 54$ maintain persistent $O(1)$ variance ($0.14$–$0.25$, spread $1$–$2$). Thus finite-state Markov wave-steepening is an Arnold-tongue artifact of independent-lift truncation, and we explicitly do **not** conjecture exact rationality ($\gamma = 3/10$ or $13/50$) without proof (`[H]`).

---

## 3. Pillar 2: Exact Horton Ratios & Tokunaga Structure of $\mathcal{B}_H(r)$

Using zero-storage $O(H)$-stack DFS with 128-bit integer arithmetic (`exact_trees.c`, `< 10 KB` stack RAM), we traverse $\mathcal{B}_{73}(1)$ for standard $3x+1$ ($82{,}738{,}325$ nodes, $17{,}268{,}507$ leaves, $\mathrm{HS} = 20$), $\mathcal{B}_{56}^{\mathrm{comp}}(1)$ for compressed $3x+1$ ($26{,}640{,}717$ nodes, $6{,}660{,}211$ leaves, $\mathrm{HS} = 18$), and a $103.3\text{M}$-node realization of Control 2 (Mod-6 i.i.d., $H = 70$).

### 3.1 Exact Conservation Identity (`[P]`)
Let $N_i$ be the number of maximal connected streams of Horton–Strahler order $i$, and let $T_{i, j} := M_{i, j} / N_i$ be the mean number of order-$j$ side-branches ($1 \le j < i$) entering an order-$i$ stream. Every order-$i$ stream ($1 \le i < \mathrm{HS}$) either merges with another order-$i$ stream to initiate an order-$(i+1)$ stream (accounting for $2 N_{i+1}$ streams) or enters a higher-order stream as a side-branch. Hence, **identically** (`[P]`, verified bit-for-bit in `verify.py`):
$$N_i = 2 N_{i+1} + \sum_{m = i+1}^{\mathrm{HS}} N_m T_{m, i} \iff R_B(i) := \frac{N_i}{N_{i+1}} = 2 + T_{i+1, i} + \frac{T_{i+2, i}}{R_B(i+1)} + \frac{T_{i+3, i}}{R_B(i+1) R_B(i+2)} + \cdots$$

### 3.2 Head-to-Head Comparison: $\mathcal{B}_{73}(1)$ vs. Mod-6 i.i.d. Control (`[C]`)

| Order $i$ | $\mathcal{B}_{73}(1)$ $N_i$ | $R_B(i)$ | $\bar{v}_i$ | $T_{i, i-1}$ | $T_{i, i-2}$ | $T_{i, i-3}$ | $T_{i, 1}$ | **Mod-6 i.i.d.** $R_B(i)$ | $\bar{v}_i$ | $T_{i, i-1}$ | $T_{i, i-2}$ | $T_{i, i-3}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 17,268,507 | 2.6748 | 2.626 | — | — | — | — | 2.6745 | 2.625 | — | — | — |
| 2 | 6,456,047 | 2.6039 | 3.027 | 0.3982 | — | — | 0.3982 | 2.4465 | 3.055 | 0.4110 | — | — |
| 3 | 2,479,420 | 2.4593 | 4.287 | 0.6039 | 0.3762 | — | 0.3762 | 2.5985 | 3.867 | 0.4133 | 0.3725 | — |
| 4 | 1,008,186 | 2.4278 | 4.243 | 0.4480 | 0.0000 | 0.5117 | 0.5117 | 2.6543 | 4.459 | 0.5483 | 0.0820 | 0.4289 |
| 5 | 415,265 | 2.4892 | 4.175 | 0.4154 | 0.0273 | **0.0000** | 0.4853 | 2.6703 | 4.751 | 0.5975 | 0.1272 | **0.0115** |
| 6 | 166,826 | 2.4577 | 4.313 | 0.4810 | 0.0309 | **0.0000** | 0.4805 | 2.6753 | 4.848 | 0.6106 | 0.1448 | **0.0161** |
| 7 | 67,878 | 2.4498 | 4.216 | 0.4456 | 0.0201 | **0.0000** | 0.4817 | 2.6781 | 4.896 | 0.6160 | 0.1521 | **0.0179** |
| 8 | 27,708 | 2.4540 | 4.227 | 0.4435 | 0.0298 | **0.0000** | 0.4789 | 2.6749 | 4.915 | 0.6198 | 0.1513 | **0.0192** |
| 9 | 11,291 | 2.4599 | 4.172 | 0.4428 | 0.0154 | **0.0000** | 0.4659 | 2.6780 | 4.894 | 0.6201 | 0.1488 | **0.0196** |
| 10 | 4,590 | 2.4691 | 4.281 | 0.4490 | 0.0275 | **0.0000** | 0.5011 | 2.6705 | 4.881 | 0.6149 | 0.1383 | **0.0175** |

Three structural laws emerge directly from this table:
1. **Exact Scaling Relation $\gamma_{\mathrm{HS}} = \ln \lambda / \ln R_B$:** For $3x+1$ bulk orders $i = 5..12$, $R_B \approx 2.456$, giving $\ln \lambda_{\mathrm{std}}(3) / \ln(2.456) = 0.234093 / 0.89853 = \mathbf{0.26053}$ (dead center of our certified Bellman interval $[0.25287, 0.26633]$!). For Mod-6 i.i.d., $R_B \approx 2.675$, giving $\ln \lambda_{\mathrm{std}}(3) / \ln(2.675) = \mathbf{0.23791}$ (matching survival DP $0.23759$!). For compressed $3x+1$ ($\mathcal{B}_{56}^{\mathrm{comp}}(1)$), $R_B \approx 2.596$, giving $\ln(4/3)/\ln(2.596) = \mathbf{0.3016}$ (inside $[0.29474, 0.30328]$!).
2. **Hard Interior Tokunaga Band-Gap (`T_{i, j} = 0` for $2 \le j \le i - 3$):** At every branching vertex at remaining depth $h$ whose right child is live, both children are live roots at identical depth $h - 1$. Across all $82.7\text{M}$ nodes of $\mathcal{B}_{73}(1)$ (and all $26.6\text{M}$ nodes of $\mathcal{B}_{56}^{\mathrm{comp}}(1)$, and $5x+1$, $7x+1$), live siblings **never** differ in $\mathrm{HS}$ order by $\ge 3$ (matching our bulk root sampling: spread $\max_r \mathrm{HS} - \min_r \mathrm{HS} \in \{1, 2\}$ for all $H = 30..48$). Thus $T_{i, j} = 0$ identically for all $2 \le j \le i - 3$, killing classical exponential Tokunaga scaling $T_k = a c^{k-1}$. By contrast, Mod-6 i.i.d. exhibits thousands of $k = 3$ side-branches ($T_{i, i-3} \approx 0.018$) and $5.8\times$ more $k = 2$ side-branches ($0.150$ vs $0.026$).
3. **Dead-Ray $j = 1$ Boundary Spike:** The $1 - \omega_q / q$ dead-ray fraction produces a constant-amplitude order-$1$ side-branching floor $T_{i, 1}$ independent of $i \ge 4$: $T_{6, 1} = 0.4805$ for $3x+1$ (dead fraction $1/3$), $0.2367$ for $5x+1$ (dead fraction $1/5$), and $1.4249$ for $7x+1$ (dead fraction $4/7$ from $\omega_7 = 3$). Plugging $T_{m, 1} \approx 0.482$ into the conservation identity explains why $R_B(1) = 2.6748$ exceeds the bulk $R_B = 2.456$ by $+0.219$.

### 3.3 Cross-Family Gate-0 Depth-$H$ Controls (`exact_trees.c`, `[C]`)
| System | $H$ | $\mathrm{HS}$ | Leaves $L_H$ | $L_H^{1/H}$ | $R_B(1)$ | $R_B(5)$ | $T_{6, 5}$ | $T_{6, 4}$ | $T_{6, 3}$ | $T_{6, 1}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $3x+1$ ($r=1$) | 66 | 18 | 3,354,459 | 1.25566 | 2.6745 | 2.4890 | 0.4795 | 0.0290 | 0.0000 | 0.4793 |
| $3x-1$ ($r=1$) | 66 | 17 | 3,066,683 | 1.25396 | 2.6744 | 2.4938 | 0.4859 | 0.0313 | 0.0000 | 0.4813 |
| $3x-1$ ($r=5$) | 66 | 18 | 4,888,298 | 1.26285 | 2.6751 | 2.4859 | 0.4776 | 0.0298 | 0.0000 | 0.4753 |
| $3x-1$ ($r=17$) | 66 | 18 | 6,801,552 | 1.26918 | 2.6748 | 2.4876 | 0.4790 | 0.0304 | 0.0000 | 0.4796 |
| $3x+5$ ($r=1$) | 66 | 17 | 1,995,306 | 1.24582 | 2.6753 | 2.4858 | 0.4784 | 0.0319 | 0.0000 | 0.4745 |
| $3x+5$ ($r=19$) | 66 | 18 | 7,543,198 | 1.27118 | 2.6753 | 2.4909 | 0.4826 | 0.0313 | 0.0000 | 0.4803 |
| $3x+5$ ($r=23$) | 66 | 18 | 6,016,340 | 1.26683 | 2.6750 | 2.4837 | 0.4748 | 0.0298 | 0.0000 | 0.4808 |
| $5x+1$ ($r=1$) | 90 | 17 | 1,027,277 | 1.16626 | 2.4357 | 2.4268 | 0.4198 | 0.0137 | 0.0000 | 0.2367 |
| $7x+1$ ($r=1$) | 110 | 14 | 504,408 | 1.12679 | 3.4682 | 2.7272 | 0.6841 | 0.1203 | 0.0000 | 1.4249 |

Every single $3x+d$ root ($3x+1$, $3x-1$, $3x+5$) exhibits identical $R_B(1) \approx 2.675$, $R_B(5) \approx 2.488$, $T_{6,5} \approx 0.480$, $T_{6,4} \approx 0.030$, $T_{6,3} = 0$, and $T_{6,1} \approx 0.479$, confirming bulk invariance.

---

## 4. Pillar 3: Value-Bounded Trees, Full Basin Trees, and Divergent-Spine Capacity

### 4.1 Strictly Value-Bounded Inverse Trees $\mathcal{B}_{\le X}(r)$ (`value_trees.c`, `[C]`)
Let $\mathcal{B}_{\le X}(r)$ be the connected component of $r$ in the inverse graph induced on $\{1, \dots, X\}$ (integers $n \le X$ whose entire forward trajectory to $r$ stays $\le X$).

#### Table 4.1 — Scaling of $\mathcal{B}_{\le X}(1)$ for $3x+1$ ($X = 10^3..10^7$)
| $X$ | $\mathrm{HS}$ | $\mathrm{HS}/\log_2 X$ | Nodes $|\mathcal{B}_{\le X}(1)|$ | Nodes$/X$ | Leaves | Max Depth | $R_B(4)$ | $R_B(6)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^3$ | 4 | 0.4014 | 340 | 0.34000 | 54 | 50 | — | — |
| $10^4$ | 6 | 0.4515 | 4,235 | 0.42350 | 709 | 161 | 2.500 | — |
| $10^5$ | 8 | 0.4817 | 39,706 | 0.39706 | 6,614 | 203 | 3.310 | 3.000 |
| $10^6$ | 9 | 0.4515 | 397,068 | 0.39707 | 66,186 | 297 | 3.727 | 3.765 |
| **$10^7$** | **11** | **0.4731** | **3,970,918** | **0.39709** | **661,803** | **383** | **3.678** | **3.629** |

#### Table 4.2 — Cross-Family Value-Bounded ($X = 10^7$) & Full Basin ($X = 5 \times 10^5$) Comparison
| System | $\mathcal{B}_{\le 10^7}$ $\mathrm{HS}$ | $\mathcal{B}_{\le 10^7}$ Nodes$/X$ | $\mathcal{B}_{\le 10^7}$ $R_B(3)$ | $\mathcal{B}_{\le 10^7}$ $T_{5,4}, T_{5,3}, T_{5,1}$ | $\mathcal{T}^{\mathrm{basin}}_{\le 5\cdot 10^5}$ $\mathrm{HS}$ | BasinIn$X / X$ | $\mathcal{T}^{\mathrm{basin}}$ $R_B(3)$ |
|---|---:|---:|---:|---|---:|---:|---:|
| $3x+1$ ($r=1$) | 11 | 0.39709 | 3.972 | 1.100, 1.761, 1.062 | 10 | 1.0000 | 3.738 |
| $3x-1$ ($r=1$) | 11 | 0.13065 | 3.946 | 1.172, 1.868, 1.031 | 9 | 0.3284 | 3.719 |
| $3x-1$ ($r=5$) | 10 | 0.12717 | 3.983 | 1.027, 1.695, 0.995 | 9 | 0.3225 | 3.766 |
| $3x-1$ ($r=17$) | 11 | 0.13823 | 3.948 | 1.131, 1.756, 1.139 | 9 | 0.3492 | 3.807 |
| $3x+5$ ($r=1$) | 9 | 0.05579 | 3.951 | 1.166, 1.900, 1.003 | 8 | 0.1412 | 3.860 |
| $3x+5$ ($r=19$) | 11 | 0.19589 | 3.946 | 1.100, 1.755, 0.985 | 9 | 0.4957 | 3.812 |
| $3x+5$ ($r=23$) | 10 | 0.03678 | 3.931 | 1.243, 1.847, 1.123 | 8 | 0.0932 | 3.579 |
| $5x+1$ ($r=1$) | **6** | **0.00067** | 4.300 | 1.333, 2.667, 1.333 | — | (divergent) | — |
| $7x+1$ ($r=1$) | **4** | **0.00004** | 2.000 | 0.000, 0.000, 0.000 | — | (divergent) | — |

**Key Structural Findings (`[C]`):**
1. **Truncation Phase Transition:** Value-bounding destroys the equal-depth balance of $\mathcal{B}_H(r)$: $R_B$ jumps from $2.456$ to $\approx 3.75$–$3.95$ (giving $\mathrm{HS} \approx \log_2 X / \log_2 R_B \approx 0.50 \log_2 X$), and the interior Tokunaga band-gap vanishes ($T_{i, i-k}$ is strictly positive for all $k$, peaking around $k = 3$ at $T_{6, 3} = 2.15$, then turning over and decaying for $k \ge 4$ instead of growing exponentially like $2^{k-1}$ in critical Galton–Watson trees). Mean stream length still saturates ($R_L \to 1$, $\bar{v}_i \approx 16$–$19$ vertices) rather than doubling ($R_L = 2$), showing $\mathcal{B}_{\le X}(1)$ is **not** in the critical Galton–Watson universality class despite $R_B \approx 3.85$.
2. **Exact Density Conservation & Drift Collapse:** In $3x+1$, $|\mathcal{B}_{\le X}(1)| / X \to 0.3971$ with an exact leaf-to-node ratio $661{,}803 / 3{,}970{,}918 = 0.16666 = 1/6$ (reflecting that leaves are even integers in $(X/2, X]$ not $\equiv 4 \pmod 6$). In $3x-1$, the three basins ($r = 1, 5, 17$) partition $100\%$ of $[1, 5 \times 10^5]$ ($32.84\%, 32.25\%, 34.92\%$) and sum to the exact same strictly value-bounded density $0.3961 X$ ($0.1307, 0.1272, 0.1382$), with **every** basin sharing the same local $R_B \approx 3.8$–$3.95$ and Tokunaga profile. In contrast, positive-drift maps $5x+1$ and $7x+1$ suffer power-law density collapse ($0.00067 X$, $\mathrm{HS} = 6$ and $0.00004 X$, $\mathrm{HS} = 4$).

### 4.2 Uniform Divergent-Spine Complete-Binary-Tree Capacity Theorem (`[P]`)

**Theorem 4.1 (Uniform Off-Spine Binary-Tree Embedding Capacity `[P]`):** Let $(x_t)_{t \ge 0}$ be any hypothetical divergent orbit of $C_{3, 1}$ (or any orbit entering a non-trivial cycle). At every odd step $x_t$ along the orbit ($t \ge 1$), the vertex $y_t := 2(3x_t + 1) \equiv 8 \pmod{12}$ satisfies:
1. $y_t \not\equiv 0 \pmod 3$ (so $y_t$ lies in the live coset $S_k$ for all $k$),
2. $y_t$ is not on the orbit $(x_t)$ (since $C_{3,1}(y_t) = 3x_t + 1 = x_{t+1}$, and $x_t$ is the unique odd preimage of $x_{t+1}$ on the orbit), and the entire infinite inverse trees $\{\mathcal{B}(y_t)\}$ across distinct odd orbit steps are **pairwise vertex-disjoint** and cycle-free.
3. Consequently, by Lemma 1.1 and Theorem 2.1 ($k = 11$ certificate $22/87$), for every odd step $x_t$ and every depth $H \ge 0$, the off-spine tree $\mathcal{B}_H(y_t)$ embeds a complete binary tree $K_2^{(m-1)}$ of height
   $$m - 1 \;\ge\; L_H^{(11)}(y_t \bmod 2 \cdot 3^{11}) - 1 \;=\; \frac{22}{87} H - O(1) \;\approx\; 0.2528736\, H - O(1),$$
   and hence contains at least $2^{(22/87) H - O(1)}$ depth-$H$ ancestors, **uniformly with zero dependence on the orbit**. $\square$

---

## 5. Pillar 4: Generalized Unit-Scaling Invariance & Honest Global Barrier

**Theorem 5.1 (Generalized $(\mathbb{Z}/2q^k\mathbb{Z})^\times$ Unit-Scaling Invariance `[P]`):** Fix odd $q \ge 3$ and any odd $d$ with $\gcd(q, d) = 1$. Then for every $k \ge 1$, the ring automorphism $\phi_d(c) := d \cdot c \pmod{2 q^k}$ is an **exact directed-graph isomorphism** from the mod-$2q^k$ inverse branching automaton of $qx + 1$ onto that of $qx + d$ (and extends to a homeomorphic isomorphism of the $q$-adic inverse tree on $\mathbb{Z}_q \times \mathbb{Z}/2\mathbb{Z}$).

*Proof:* Since $\gcd(d, 2q) = 1$, $\phi_d$ is a bijection on $\mathbb{Z}/2q^k\mathbb{Z}$ satisfying:
1. $\phi_d(2c) = 2 \phi_d(c) \pmod{2 q^k}$ (intertwines left-child edges);
2. since $d$ is odd, $c \equiv 1 + q \pmod{2q} \iff d c \equiv d + d q \equiv d + q \pmod{2q}$ (preserves branching states);
3. if $c = 1 + q y$ in $\mathbb{Z}/2q^k\mathbb{Z}$, then $d c = d + q(d y)$, so $\phi_d$ maps the $q$ inverse lifts $\{(c - 1)/q + j \cdot 2q^{k-1}\}$ bijectively onto the $q$ inverse lifts $\{(\phi_d(c) - d)/q + j' \cdot 2q^{k-1}\}$.

By induction on $H$, $(L_H^{(q, d)}(dc),\, U_H^{(q, d)}(dc)) = (L_H^{(q, 1)}(c),\, U_H^{(q, 1)}(c))$ identically for all $H \ge 0$, $k \ge 1$, and $c \in \mathbb{Z}/2q^k\mathbb{Z}$. $\square$

We explicitly verified $0$ mismatches across all states in `bellman_cert.c` and `verify.py` (`[C]`) for $(3, +1) \leftrightarrow (3, -1), (3, +5), (3, -5), (3, +7)$, $(5, +1) \leftrightarrow (5, -1), (5, +3)$, and $(7, +1) \leftrightarrow (7, -1)$.

**Corollary 5.2 (Honest Global Barrier Against Purely Tree-Topological Proofs of Collatz `[P]` + `[H]`):**
1. **Complete blindness to cycles:** Every depth-based Horton–Strahler growth rate, Bellman envelope, Tokunaga matrix, and complete-binary-tree embedding bound (including Theorem 4.1!) is **100% identical** for $3x+1$, $3x-1$ (three positive cycles: $1, 5, 17$), and $3x+5$ (at least six positive cycles: $1, 5, 19, 23, 187, 347$).
2. **Complete blindness to divergence in the $q$-adic topology:** Even $5x+1$ (which has overwhelming empirical divergence) and $7x+1$ (on its live coset) satisfy positive uniform complete-binary-tree embedding rates ($\ge 1/6$ and $\ge 16/147$). Only when coupled to the **Archimedean boundary $x \le X$** (Section 4.1) does $5x+1$ / $7x+1$ separate sharply from $3x+1$, and even under value-bounding, $3x+1$, $3x-1$, and $3x+5$ still share identical local $R_B \approx 3.85$ and Tokunaga profiles!
3. Therefore, **no purely combinatorial/topological property of $\mathcal{B}_H(r)$ can distinguish $3x+1$ from $3x-1$ or prove the Collatz conjecture.**

---

## 6. Brutally Honest Verdict: What Survived vs. What Was Killed

### What Survived (Banked Theorems & Verified Phenomena)
- **`[P]` Certified Tropical Bellman Sandwich:** Unconditional uniform bounds $\gamma_{\mathrm{HS}}^{\mathrm{std}}(3, d) \in [\frac{22}{87}, \frac{53}{199}] = [0.25287, 0.26633]$ ($21.1\%$ strictly below $\log_2 \lambda_{\mathrm{std}}(3)$) and $\gamma_{\mathrm{HS}}^{\mathrm{comp}}(3, d) \in [\frac{28}{95}, \frac{37}{122}] = [0.29474, 0.30328]$ ($26.9\%$ strictly below $\log_2(4/3)$), plus an elementary 2-state Mod-18 hand proof of $[1/5, 1/3]$, and certified bounds for $5x+1$ ($[\frac{1}{6}, \frac{5}{27}]$) and $7x+1$ live coset ($[\frac{16}{147}, \frac{2}{15}]$).
- **`[P]` Exact $\omega_q$-Invariant Leaf-Growth Theorem:** $\lambda_{\mathrm{std}}(q) = (1 + \sqrt{1 + 4/q})/2$ and $\lambda_{\mathrm{comp}}(q) = (q+1)/q$ on the live coset $d \cdot \langle 2 \rangle \pmod q$, independent of $\omega_q = \mathrm{ord}_q(2)$, alongside the $4/7$ dead-ray phenomenon for $q = 7$.
- **`[P]` + `[C]` Proved Mod-18 Anti-Resonance Variance-Suppression Boost:** Real Collatz $\gamma_{\mathrm{HS}} \ge 0.25287$ strictly **exceeds** the matched Mod-6 i.i.d. branching control ($0.23759$), reversing naive intuition via dead-ray anti-bunching.
- **`[C]` + `[P]` Banded + Boundary-Spike Tokunaga Law for $\mathcal{B}_H(r)$:** Hard interior band-gap $T_{i, j} = 0$ ($2 \le j \le i - 3$), persistent dead-ray spike $T_{i, 1} \approx 0.482$, $R_B \to 2.456$, $R_L \to 1.000$, and exact Tokunaga conservation match.
- **`[C]` Value-Bounded Truncation Phase Transition:** Jump $R_B: 2.456 \to 3.85$, $\mathrm{HS}(\mathcal{B}_{\le X}(1)) \approx \frac{1}{2}\log_2 X$, vanishing interior band-gap, density $0.3971 X$ ($3x+1$, split evenly into thirds for $3x-1$), and power-law collapse for $5x+1$ / $7x+1$.
- **`[P]` Generalized $(\mathbb{Z}/2q^k\mathbb{Z})^\times$ Unit-Scaling Invariance & Global Barrier:** Exact isomorphism of all depth-based inverse tree invariants across $qx + d$ ($\gcd(d, 2q) = 1$).

### What Was Killed
- **KILLED — Leaf-Count Optimality ($\gamma_{\mathrm{HS}} = \log_2 \lambda$):** Unconditionally refuted by $> 21\%$ (standard) and $> 26\%$ (compressed); even Mod-18 alone kills $\gamma_{\mathrm{HS}} = \log_2 \lambda_{\mathrm{std}}(3)$.
- **KILLED — Naive Mod-18 Suppression Guess:** Mod-18 anti-resonance **boosts** $\mathrm{HS}$ growth above i.i.d. Mod-6 branching by suppressing variance, rather than depressing it.
- **KILLED — Classical Exponential Tokunaga Self-Similarity ($T_k = a c^{k-1}$):** Refuted on **both** depth-bounded trees (exact interior zero band-gap $T_{i, j} = 0$ for $2 \le j \le i - 3$) and value-bounded/basin trees (non-monotonic turnover after $k = 3$ and $R_L \to 1$ instead of $R_L = 2$).
- **KILLED — Naive Rational Lock Conjecture from Finite-State Markov DP:** The apparent $3/10$ rational speed lock at $k = 5, 6$ in compressed Markov DP unlocked to $0.29716$ at $k = 7$, exposing it as finite-state nonlinear wave-steepening rather than an established exact rational limit.
- **KILLED — Purely Tree-Topological Attack on Collatz Cycles/Divergence:** Blocked unconditionally by Theorem 5.1 ($(\mathbb{Z}/2q^k\mathbb{Z})^\times$ unit-scaling invariance across $3x+1$, $3x-1$, and $3x+5$).

---

## 7. Verification Manifest

All results reproduce from `replay.sh` (`11.91s` total wall time, every binary under `ulimit -v 240000` and `timeout 12s`, zero compiler warnings with `gcc -O2 -Wall -Wextra -Werror -std=c11`, exit code `0`):
- `bellman_cert.c`: Certified tropical Bellman bounds for standard $3x+1$ ($k = 2..11$), compressed $3x+1$ ($k = 2..12$), $5x+1$ ($k = 2..7$), $7x+1$ ($k = 2..6$), plus 6 exact unit-scaling isomorphism checks (`0` mismatches).
- `exact_trees.c`: Zero-RAM `u128` DFS for $\mathcal{B}_{73}(1)$, $\mathcal{B}_{56}^{\mathrm{comp}}(1)$, Mod-6 i.i.d. control, cross-family controls ($3x\pm 1$, $3x+5$, $5x+1$, $7x+1$), and bulk root spread sampling.
- `iid_controls.c`: Exact survival-function DP for unstructured GW, Mod-$2q$ i.i.d., and Mod-$2q^k$ Markov controls.
- `value_trees.c` & `basin_trees.c`: Strictly value-bounded $\mathcal{B}_{\le X}(r)$ ($X \le 10^7$) and full basin trees $\mathcal{T}^{\mathrm{basin}}_{\le X}(r)$ ($X \le 5 \times 10^5$).
- `verify.py`: Independent pure-Python cross-verification of Theorem 1.3 ($q = 3..21$), exact small-$H$ DFS trees and Tokunaga conservation laws, exact 2-state Mod-18 hand-proof recurrence, sandwich inequality across all live roots $r \in [5, 250]$ ($H = 1..16$), unit-scaling isomorphism, and exact small-$X$ value-bounded and basin trees.


---

## Part II — Continent 244 (`Test 271`): Freiman `$3K - 4$` Small-Doubling Cycle Exclusion, Sublinear AP Containment, Congruent Orbits, and Consecutive 3-AP / GP Rigidity

# Additive Combinatorics of Collatz Cycles and Orbits: Complete Elimination of the Freiman $3K - 4$ Regime, Sublinear AP Containment, Congruent-Orbit Anatomy, and the Sidon Global Barrier

**Scope:** Additive structure of the odd Syracuse orbit/cycle set $C = \{x_0, \dots, x_{K-1}\} \subset \mathbb{Z}_{\mathrm{odd}}^+$ itself under $T(x) = (3x + 1)/2^{v_2(3x + 1)}$: exact sumsets $C + C$, difference sets $C - C$, Freiman's $3K - 4$ regime, arithmetic-progression containment density, congruent and 2-class modular orbits, consecutive 3-AP/3-GP classification, and doubling/Sidon/additive-energy scaling across $404$ primitive cycles of $3x \pm d$ ($|d| \le 299$) and six canonical $3x+1$ glides.

**Epistemic Tags:** `[P]` proved rigorously from first principles; `[C]` exact computational verification (exact integer / rational `Fraction` / 960-digit `Decimal` / C11); `[R: ...]` cited literature result; `[H]` heuristic or conjectural interpretation.

---

## Executive Summary & Headline Results

1. **Landmark Elementary Theorem — Complete Elimination of the Entire Freiman $3K - 4$ Regime (`[P]` + `[C]` + `[R: Freiman 1959, Lev–Smeliansky 1995]`, Theorem 2B):**
   Every nontrivial positive $3x+1$ cycle $C$ of length $K = |C| \ge 2$ satisfies
   $$|C + C| \;\ge\; 3K - 3 \qquad \text{and} \qquad |C - C| \;\ge\; 3K - 3 \quad (\text{and } |C - C| \ge 3K - 2 \text{ when } K \text{ is odd}).$$
   The proof uses **zero Baker, zero Rhin, zero Barina, and zero Hercher** — only Freiman's $3K - 4$ theorem (and Lev–Smeliansky's asymmetric $3K - 4$ theorem for $C - C$) coupled with exact strict modular slot cutoffs modulo $24$ (Case A: $3 \nmid \delta$, asymptotic density $\frac{103}{216} = 0.476852 < \frac{1}{2}$, analytic tail kill $N \ge 261$) and modulo $16$ (Case B: $3 \mid \delta$, asymptotic density $\frac{23}{54} = 0.425926 < \frac{1}{2}$, analytic tail kill $N \ge 42$), plus exhaustive exact-integer verification of all $3 \le N \le 300$ showing **zero survivors** across every valid progression.

2. **Landmark Elementary Theorem — Unconditional Sublinear Power-Law AP Containment Barrier (`[P]` + `[C]`, Theorem 2C):**
   Every nontrivial positive $3x+1$ cycle $C$ of length $K \ge 2$ contained in **any** arithmetic progression $P$ of length $N = |P|$ satisfies the explicit non-asymptotic power-law sparsity bound
   $$K \;\le\; 5.5 \cdot N^{1 - \kappa}, \qquad \kappa = 0.020739 > \frac{1}{49} \qquad \Longleftrightarrow \qquad |P| \;\ge\; c \cdot K^{1.02118},$$
   with **zero Baker, zero Rhin, zero Barina**. In Case A ($3 \nmid \delta$) this follows from exact backward mod-$3^k$ counting with the unconditional offset bound $c_k/2^{B_k} \le (3/2)^k - 1$; in Case B ($3 \mid \delta$) the exact number of odd residues modulo $2^m$ with all determined exponents odd equals the **exact Fibonacci number $F_{m+1}$** (`[P]` + `[C]`), yielding the far stronger exponent $\kappa_B = 1 - \log_2 \phi = 0.305758$ ($K \le 3.4\, N^{0.69425}$).

3. **Exact Residue-Class & 2-Class Union Exclusions (`[P]` + `[C]`, Theorems 1A & 1C):**
   - **1-Class Exclusion (Theorem 1A `[P]`):** For every $\delta \ge 3$ and $r \not\equiv -1 \pmod{\delta}$, and for every $\delta$ with $4 \mid \delta$ (any $r$), **zero** nontrivial positive $3x+1$ cycles and **zero** divergent orbits satisfy $x_t \equiv r \pmod{\delta}$. When $\delta = 2^e \delta_{\mathrm{odd}}$ ($e \in \{0,1\}$, $\delta_{\mathrm{odd}} \ge 3$) and $r \equiv -1 \pmod{\delta}$, staying in $r \pmod{\delta}$ is **equivalent** to $a_t \equiv 1 \pmod{d}$ at every step, where $d = \operatorname{ord}_{\delta_{\mathrm{odd}}}(2) \ge 2$.
   - **2-Class Exclusion (Theorem 1C `[P]` + `[C]`):** Modulo $8$, **5 of 6** odd pairs are rigorously impossible for all nontrivial positive $3x+1$ cycles and divergent orbits (only $\{1, 3\} \pmod{8}$ survives). Modulo $16$ and modulo $24$, **100% of all pairs** (`28/28` mod $16$, `28/28` mod $24$, `120/120` mod $32$) are rigorously killed: $27/28$ fail graph connectivity or force $S \ge 2K$, while the sole remaining pair $\{-7, -5\} \equiv \{9, 11\} \pmod{16}$ (resp. $\{17, 19\} \pmod{24}$) forces strictly alternating exponents $(1, 2, 1, 2, \dots)$ and hence $8^m \mid (x_0 + 5)$ for all $m \ge 1$, leaving only the negative 2-cycle $\{-5, -7\}$.

4. **Honest Kill — Sub-Rhin Entropy $\beta_d < 3^{1/14.3}$ Does Not Deterministically Exclude Cycles for Any Fixed $d$ (`[P]` + `[C]` + `[R: Rhin 1987, Barina 2021, Hercher 2023]`, Theorem 1B):**
   The exact saddle-point entropy $\beta_d = (1 + \alpha)^{1+\alpha}/\alpha^\alpha$ ($\alpha = (\log_2 3 - 1)/d$) crosses the effective Rhin threshold $3^{1/14.3} = 1.07985420$ at **$d_{\mathrm{Rhin}} = 40$** ($\beta_{40} = 1.07952207$) and the asymptotic Rhin threshold $3^{1/8.616} = 1.13599440$ at **$d_{\mathrm{asym}} = 22$** ($\beta_{22} = 1.13132023$). Using a 960-digit exact unimodular Farey-cone solver, we certify exact minimum cycle lengths $K_{\min}(d)$ under Barina ($2^{68}$ and $2^{71}$) + Hercher ($m \ge 92$) + $d \mid (S - K)$. **However**, we explicitly construct **Balanced Sturmian Rational-Cycle Countermodels** for $d = 40, 50, 100, 500$ satisfying **every** local inequality simultaneously ($a_t \equiv 1 \pmod d$, $m \gg 92$, $\log_2 x_{\min} \gg 68$, $x_{\min} \ll K^{14.3}$, $L_{\max} \approx 1.71 d \ll \log_2 x_{\min} < \log_2 x_{\max}$). Therefore, $\beta_d < 3^{1/14.3}$ + staircase + Farey cascade does **not** prove deterministic zero-cycle exclusion for any fixed $d$; it yields strong Borel–Cantelli heuristics (`[H]`) and explicit $K_{\min}(d)$ / $x_{\max}(d)$ lower bounds (`[P]` + `[C]`), while integer divisibility $(2^S - 3^K) \mid C(w)$ remains open.

5. **Exact Consecutive 3-AP/3-GP Classification & Complete Real-Cycle / Glide Census (`[P]` + `[C]`):**
   - Across all positive odd integers and all three orderings, $3x+1$ has **exactly two** non-constant consecutive 3-APs — $(3, 5, 1)$ and $(9, 7, 11)$ — and **zero** non-constant consecutive 3-GPs; hence **no** nontrivial positive $3x+1$ cycle or divergent orbit contains a consecutive 3-AP or 3-GP.
   - Across all **$404$ primitive positive cycles** of $3x \pm d$ ($|d| \le 299$, $K \ge 2$): all $14$ cycles of length $K = 2$ are trivial 2-APs; among all **$390$ cycles with $K \ge 3$**, **zero** are exact APs, **zero** violate $|C + C| \ge 3K - 3$, **zero** violate $|C - C| \ge 3K - 3$, `53.6%` (`209/390`) are **exact Sidon sets**, and `71.0%` (`277/390`) contain **zero 3-APs**.
   - **Honest Global Barrier (Pillar 4):** Generic Collatz orbits and cycles are **Sidon / near-Sidon** ($|C + C| \approx \binom{K+1}{2} = \Theta(K^2)$, $E^+(C)/K^2 \to 2$). On the canonical glide of `63728127` ($K = 358$, $x_{\max} = 3.22 \times 10^{11}$), $|C + C| = 64{,}221 / 64{,}261$ (**`99.938%` Sidon**), $E^+(C)/K^2 = 1.9997$, and the only two 3-APs (`(5,11,17)` and `(5,17,29)`) live in the tiny convergence tail $\le 29$. Thus Freiman small-doubling exclusions eliminate the structured low-doubling corner without touching the generic Sidon bulk.

---

## Pillar 1 — Congruent Orbits, Exact Entropy $\beta_d$, Unimodular Farey Bounds, Countermodel Audit, and 2-Class Unions

### 1.1 Theorem 1A: Exact Residue-Class Exclusion (`[P]`)

**Theorem 1A (`[P]`).** *Let $(x_t)_{t \ge 0} \subset \mathbb{Z}_{\mathrm{odd}}^+$ be either a nontrivial positive $3x+1$ cycle ($K \ge 2$, or $x_{\min} \ge 3$) or a divergent positive orbit ($\limsup_{t \to \infty} x_t = \infty$), with exponents $a_t = v_2(3x_t + 1) \ge 1$ satisfying $2^{a_t} x_{t+1} = 3 x_t + 1$. Let $\delta \ge 3$ and $r \in \mathbb{Z}/\delta\mathbb{Z}$.*
1. *If $x_t \equiv r \pmod{\delta}$ for all $t$ (or all $t \ge t_0$), then necessarily $r \equiv -1 \pmod{\delta}$ and $4 \nmid \delta$.*
2. *Consequently, for every $\delta \ge 3$ with $r \not\equiv -1 \pmod{\delta}$, and for every $\delta$ divisible by $4$ (any $r$), **zero** nontrivial positive $3x+1$ cycles and **zero** divergent orbits satisfy $x_t \equiv r \pmod{\delta}$.*
3. *Write $\delta = 2^e \delta_{\mathrm{odd}}$ with $e \in \{0, 1\}$ and $\delta_{\mathrm{odd}} \ge 3$ odd, and let $d = \operatorname{ord}_{\delta_{\mathrm{odd}}}(2) \ge 2$. An odd orbit with $x_0 \equiv -1 \pmod{\delta}$ satisfies $x_t \equiv -1 \pmod{\delta}$ for all $t \ge 0$ **if and only if** $a_t \equiv 1 \pmod{d}$ for all $t \ge 0$.*

**Proof (`[P]`).**
- *Existence of $a_t = 1$:* If $a_t \ge 2$ for all $t \ge t_0$, then whenever $x_t > 1$ we have $x_{t+1} = (3x_t + 1)/2^{a_t} \le (3x_t + 1)/4 < x_t$, so the orbit strictly decreases to $1$, contradicting both nontrivial cycling (where $x_{\min} \ge 3$ forces $a(x_{\min}) = 1$) and divergence. Hence there exists $t \ge t_0$ with $a_t = 1$.
- *Forcing $r \equiv -1 \pmod{\delta}$:* At any step with $a_t = 1$, $2 x_{t+1} = 3 x_t + 1 \implies 2 r \equiv 3 r + 1 \pmod{\delta} \implies r \equiv -1 \pmod{\delta}$.
- *Eliminating $4 \mid \delta$:* If $4 \mid \delta$, then $x_t \equiv -1 \equiv 3 \pmod{4}$ for all $t \ge t_0$, whence $3 x_t + 1 \equiv 2 \pmod{4}$ and $a_t = 1$ for all $t \ge t_0$. Iterating $x_{t+1} + 1 = \frac{3}{2}(x_t + 1)$ gives $2^m \mid (x_{t_0} + 1)$ for every $m \ge 1$, forcing $x_{t_0} = -1$, impossible in $\mathbb{Z}_{\mathrm{odd}}^+$.
- *Equivalence with $a_t \equiv 1 \pmod{d}$:* Since $x_t$ is odd, $x_t \equiv -1 \pmod{2\delta_{\mathrm{odd}}} \iff x_t \equiv -1 \pmod{\delta_{\mathrm{odd}}}$. For every $t$, $2^{a_t} x_{t+1} = 3 x_t + 1$. Assuming $x_t \equiv -1 \pmod{\delta_{\mathrm{odd}}}$, we have $x_{t+1} \equiv -1 \pmod{\delta_{\mathrm{odd}}} \iff -2^{a_t} \equiv -2 \pmod{\delta_{\mathrm{odd}}} \iff 2^{a_t - 1} \equiv 1 \pmod{\delta_{\mathrm{odd}}}$ (using $\gcd(2, \delta_{\mathrm{odd}}) = 1$) $\iff d \mid (a_t - 1)$. $\blacksquare$

#### Gate-0 Control on $3x \pm m$ ($|m| \le 299$, `[P]` + `[C]`)
Generalizing Theorem 1A to $T_m(x) = (3x + m)/2^{a_t}$ (odd $m \ne 0$): any cycle containing an $a_t = 1$ step and satisfying $x_t \equiv r \pmod{\delta}$ must obey $4 \nmid \delta$, $r \equiv -m \pmod{\delta}$, and $a_t \equiv 1 \pmod{\operatorname{ord}_{\delta_{\mathrm{odd}}/\gcd(\delta_{\mathrm{odd}},|m|)}(2)}$. However, when $m > 1$ and $x_{\min} < m$, an orbit can satisfy $(3x_{\min} + m)/4 > x_{\min}$ and cycle with $a_t \ge 2$ at every step, cleanly bypassing the $a_t = 1$ hypothesis!

Our C11 scan of all $404$ primitive positive cycles of $3x \pm m$ ($|m| \le 299$) finds **$44$ congruent cycles** with $\delta = \gcd(C - C) \ge 3$. Representative verification (`[C]`):

| Map $3x + m$ | $K$ | $x_{\min}$ | $\delta$ ($\delta_{\mathrm{odd}}$) | $x \bmod \delta$ | $-m \bmod \delta$ | Exponents $(a_t)$ | Status under Generalized Thm 1A |
|---:|---:|---:|---:|---:|---:|---|---|
| $3x - 139$ | $7$ | $2059$ | $30$ ($15$) | $19$ | $19$ | $(1,1,1,1,1,1,5)$ | $a=1$ present $\implies 4\nmid\delta,\; a_t \equiv 1 \pmod 4$ |
| $3x + 5$ | $3$ | $19$ | $6$ ($3$) | $1$ | $1$ | $(1,1,3)$ | $a=1$ present $\implies 4\nmid\delta,\; a_t \equiv 1 \pmod 2$ |
| $3x + 13$ | $5$ | $211$ | $14$ ($7$) | $1$ | $1$ | $(1,1,1,1,4)$ | $a=1$ present $\implies 4\nmid\delta,\; a_t \equiv 1 \pmod 3$ |
| $3x + 229$ | $3$ | $19$ | $62$ ($31$) | $19$ | $19$ | $(1,1,6)$ | $a=1$ present $\implies 4\nmid\delta,\; a_t \equiv 1 \pmod 5$ |
| $3x + 247$ | $2$ | $5$ | $126$ ($63$) | $5$ | $5$ | $(1,7)$ | $a=1$ present $\implies 4\nmid\delta,\; a_t \equiv 1 \pmod 6$ |
| $3x + 97$ | $3$ | $13$ | $4$ ($1$) | $1$ | $3$ | $(3,2,4)$ | No $a=1$ ($x_{\min}=13 < 97$) $\implies$ bypasses $4\nmid\delta$ |
| $3x + 281$ | $4$ | $41$ | $4$ ($1$) | $1$ | $3$ | $(2,3,2,4)$ | No $a=1$ ($x_{\min}=41 < 281$) $\implies$ bypasses $4\nmid\delta$ |

Every single congruent cycle with an $a_t = 1$ step obeys Theorem 1A without exception, and every $4 \mid \delta$ example on $3x + m$ has $x_{\min} < m$ and zero $a_t = 1$ steps.

---

### 1.2 Theorem 1B: Exact Closed-Form Entropy $\beta_d$, 960-Digit Unimodular Farey Cone, and Countermodel Audit

Let $N_d(K, S)$ be the number of exponent words $(a_0, \dots, a_{K-1}) \in (1 + d\mathbb{Z}_{\ge 0})^K$ with $\sum_{t=0}^{K-1} a_t = S$. Writing $a_t = 1 + d b_t$ ($b_t \ge 0$) requires $d \mid (S - K)$ and $M := (S - K)/d \in \mathbb{Z}_{\ge 0}$, giving the exact stars-and-bars count (`[P]`):
$$N_d(K, S) \;=\; \binom{M + K - 1}{K - 1} \;\le\; \inf_{z \in (0, 1)} z^{-S}\left(\frac{z}{1 - z^d}\right)^K.$$
Setting $x = z^d \in (0, 1)$ and $\alpha := (\log_2 3 - 1)/d$, minimizing $x^{-\alpha}/(1-x)$ at $x^* = \alpha/(1+\alpha)$ yields the **exact closed-form topological entropy** (`[P]`):
$$\beta_d \;=\; \frac{(1 + \alpha)^{1 + \alpha}}{\alpha^\alpha}, \qquad \alpha = \frac{\log_2 3 - 1}{d}.$$

Comparing against the Rhin (1987) thresholds (`[R: Rhin 1987]`: effective irrationality measure $\mu_{\mathrm{eff}} + 1 = 14.3$, $3^{1/14.3} = 1.079854202321$; asymptotic $\mu_{\mathrm{asym}} + 1 = 8.616$, $3^{1/8.616} = 1.135994399251$) at 960-digit precision (`[C]`):
- **Asymptotic Rhin crossing:** **$d_{\mathrm{asym}} = 22$** ($\beta_{21} = 1.13653286 > 1.13599440 > \beta_{22} = 1.13132023$).
- **Effective Rhin crossing:** **$d_{\mathrm{Rhin}} = 40$** ($\beta_{39} = 1.08123452 > 1.07985420 > \beta_{40} = 1.07952207$).

| $d$ | $\alpha = (\log_2 3 - 1)/d$ | $\beta_d$ (exact) | $1 / \log_3(\beta_d)$ | Sub-Rhin status |
|---:|---:|---:|---:|---|
| $2$ | $0.292481$ | $1.9960438215$ | $1.590$ | above |
| $3$ | $0.194988$ | $1.7017198155$ | $2.066$ | above |
| $5$ | $0.116993$ | $1.4544215459$ | $2.933$ | above |
| $10$ | $0.058496$ | $1.2538683610$ | $4.856$ | above |
| $21$ | $0.027855$ | $1.1365328598$ | $8.584$ | just above $3^{1/8.616}$ |
| **$22$** | **$0.026589$** | **$1.1313202318$** | **$8.904$** | **first $< 3^{1/8.616}$** |
| $39$ | $0.014999$ | $1.0812345232$ | $14.066$ | just above $3^{1/14.3}$ |
| **$40$** | **$0.014624$** | **$1.0795220673$** | **$14.357$** | **first $< 3^{1/14.3}$** |
| $50$ | $0.011699$ | $1.0658881360$ | $17.217$ | sub-Rhin |
| $100$ | $0.005850$ | $1.0365955486$ | $30.566$ | sub-Rhin |

#### 960-Digit Exact Unimodular Farey-Cone Lower Bounds on $K_{\min}(d)$ (`[P]` + `[C]` + `[R: Barina 2021, Barina 2025, Hercher 2023]`)
Every cycle satisfies $0 < \frac{S}{K} - \log_2 3 < \varepsilon(x_{\min}) := \frac{1}{3\ln 2 \cdot x_{\min}}$, $d \mid (S - K)$, and (by Hercher 2023, $\ge 92$ local minima) $M = (S - K)/d \ge 92$. Since the convergents $q_{21} = 6{,}586{,}818{,}670$ ($p_{21}/q_{21} - \log_2 3 = 2^{-68.61} > \varepsilon(2^{68}) = 2^{-69.06}$) and $q_{22} = 65{,}470{,}613{,}321$ ($p_{22}/q_{22} < \log_2 3$) satisfy $p_{21} q_{22} - q_{21} p_{22} = +1$, **every** integer pair $(K, S)$ entering the cycle wedge is uniquely of the form $(K, S) = a(q_{21}, p_{21}) + b(q_{22}, p_{22})$ with integers $a, b \ge 1$. Solving this exact unimodular lattice problem gives the provably global minimum cycle length $K_{\min}(d)$ (`[C]`):

| $d$ | Exact $K_{\min}(d)$ under Barina $2^{68}$ | Basis $(a,b)$ | Exact $K_{\min}(d)$ under Barina $2^{71}$ | Basis $(a,b)$ |
|---:|---:|:---:|---:|:---:|
| $1$ | $72{,}057{,}431{,}991$ | $(1,1)$ | $72{,}057{,}431{,}991$ | $(1,1)$ |
| $2$ | $78{,}644{,}250{,}661$ ($1.09\times$) | $(2,1)$ | $144{,}114{,}863{,}982$ ($2.00\times$) | $(2,2)$ |
| $3$ | $202{,}998{,}658{,}633$ ($2.82\times$) | $(1,3)$ | $202{,}998{,}658{,}633$ ($2.82\times$) | $(1,3)$ |
| $5$ | $85{,}231{,}069{,}331$ ($1.18\times$) | $(3,1)$ | $137{,}528{,}045{,}312$ ($1.91\times$) | $(1,2)$ |
| $6$ | $209{,}585{,}477{,}303$ ($2.91\times$) | $(2,3)$ | $209{,}585{,}477{,}303$ ($2.91\times$) | $(2,3)$ |
| $22$ | $91{,}817{,}888{,}001$ ($1.27\times$) | $(4,1)$ | $405{,}997{,}317{,}266$ ($5.63\times$) | $(2,6)$ |
| $40$ | $222{,}759{,}114{,}643$ ($3.09\times$) | $(4,3)$ | $222{,}759{,}114{,}643$ ($3.09\times$) | $(4,3)$ |
| $50$ | $433{,}934{,}885{,}462$ ($6.02\times$) | $(46,2)$ | $1{,}113{,}795{,}573{,}215$ ($15.46\times$) | $(20,15)$ |
| $100$ | $486{,}231{,}861{,}443$ ($6.75\times$) | $(44,3)$ | $1{,}113{,}795{,}573{,}215$ ($15.46\times$) | $(20,15)$ |

In addition, every drop $a_t \ge 1 + d$ forces $x_{\max} \ge (2^{d+1} x_{\min} - 1)/3 > (2^{d+69} - 1)/3$ (`[P]` + `[R: Barina 2021]`), and pigeonhole on the $r \le M = (S - K)/d$ drops forces a rising run of length $L_{\max} \ge \lceil K/M - 1 \rceil \approx 1.7095 d - 1$, giving $x_{\max} \ge 3^{L_{\max}} - 1$ (`[P]`). Moreover, for large $\delta_{\mathrm{odd}}$, $x_{\min} \equiv -1 \pmod{\delta_{\mathrm{odd}}}$ forces $x_{\min} \ge \delta_{\mathrm{odd}} - 1$.

#### Critical Epistemic Audit — Balanced Sturmian Countermodel Kills Deterministic Exclusion from $\beta_d < 3^{1/14.3}$ (`[P]` + `[C]`)
Does coupling $\beta_d < 3^{1/14.3}$ with the deep-drop staircase bound ($a_t \ge 1 + d$, $v_2(x_t + 1) \le \log_2(x_{\max} + 1)$) and the Farey downward cascade prove **deterministic zero-cycle exclusion** for all $d \ge d_0$?

**NO (`[P]` + `[C]`).** For **any** fixed $d \ge 2$ (including $d = 40, 50, 100, 500$), pick an odd convergent $p_n/q_n > \log_2 3$ with $\log_2 q_n \ge 1.2 d$, set $K = d' q_n$, $S = d' p_n$ with $d' = d/\gcd(d, p_n - q_n)$, and form the **balanced Sturmian word** $w_K \in \{1, 1 + d\}^K$ with $M = (S - K)/d$ drops spaced evenly every $L \in \{\lfloor (K-M)/M \rfloor, \lceil (K-M)/M \rceil\} \approx 1.71 d$ steps. Its exact rational cycle $x_t = C(\sigma^t w_K)/(2^S - 3^K) \in \mathbb{Q}^+$ automatically satisfies $x_t \equiv -1 \pmod{\delta_{\mathrm{odd}}}$ (since $C(w_K) \equiv 3^K - 2^K \equiv -(2^S - 3^K) \pmod{\delta_{\mathrm{odd}}}$ for every $w \in (1 + d\mathbb{Z}_{\ge 0})^K$) and satisfies **every** local, staircase, Barina, Hercher, and Rhin inequality simultaneously (`[C]`):

| $d$ | CF index $n$ | $\log_2 K$ | $\log_2 M$ ($\ge 92$?) | Run lengths $L$ | $\log_2 x_{\min}$ | Rhin cap $14.3\log_2 K$ | $\log_2 x_{\max}$ | $L_{\max} < \log_2 x_{\min}$? |
|---:|---:|---:|---:|:---:|---:|---:|---:|:---:|
| $40$ | $39$ | $64.6$ | $58.5$ (yes) | $\{67, 68\}$ | $123.3$ | $923.4$ | $163.1$ | $68 < 123.3$ (yes) |
| $50$ | $39$ | $66.9$ | $60.5$ (yes) | $\{84, 85\}$ | $123.0$ | $956.6$ | $172.7$ | $85 < 123.0$ (yes) |
| $100$ | $73$ | $126.2$ | $118.8$ (yes) | $\{169, 170\}$ | $233.5$ | $1804.3$ | $333.0$ | $170 < 233.5$ (yes) |
| $500$ | $355$ | $608.5$ | $598.7$ (yes) | $\{853, 854\}$ | $1189.1$ | $8701.2$ | $1688.6$ | $854 < 1189.1$ (yes) |

Why no contradiction occurs: for fixed $d$, $L_{\max} \approx 1.71 d$ is **constant** while $x_{\min}$ grows polynomially in $K$ along convergents, and Simons–de Weger/Hercher's staircase bound $K \le 1.548^m \log_2 x_{\min}$ is vacuous once $m = M = \Theta(K)$. Only the global integrality obstruction $(2^S - 3^K) \mid C(w)$ separates this countermodel from a real cycle, and word-space sparsity $N_d(K,S) \le \beta_d^K < 3^{K/14.3}$ gives an overwhelming Borel–Cantelli heuristic (`[H]`) rather than a deterministic zero-cycle proof.

---

### 1.3 Theorem 1C: Complete Classification of 2-Class Unions (`[P]` + `[C]`)

Consider orbits confined to a 2-class union $x_t \in \{r_1, r_2\} \pmod{\delta}$ ($r_1 \not\equiv r_2 \pmod{\delta}$).

**Theorem 1C (`[P]` + `[C]`).**
1. **Modulo $8$ (5-of-6 Kill `[P]`):** Out of all $\binom{4}{2} = 6$ pairs of odd residues modulo $8$, **five are impossible** for every nontrivial positive $3x+1$ cycle and every divergent orbit:
   - $\{1, 5\} \pmod{8}$: $x_t \equiv 1 \pmod{4} \implies a_t \ge 2$ always (contradicts $a_t = 1$ existence).
   - $\{3, 7\} \pmod{8}$: $x_t \equiv 3 \pmod{4} \implies a_t = 1$ forever (forces $x_0 = -1$).
   - $\{5, 7\}$ and $\{1, 7\} \pmod{8}$: every $x \equiv 7 \pmod{8}$ maps to $T(x) = (3x+1)/2 \equiv 3 \pmod{4}$, which cannot land in $1$ or $5 \pmod{8}$; hence any orbit touching $7 \pmod{8}$ is trapped in $7 \pmod{8} \subset 3 \pmod{4}$ forever ($x_0 = -1$), while avoiding $7 \pmod{8}$ traps it in $1 \pmod{4}$ ($a_t \ge 2$ forever).
   - $\{3, 5\} \pmod{8}$: every $x \equiv 3 \pmod{8}$ has $a = 1$ and maps to $1 \pmod{4}$, hence to $5 \pmod{8}$; every $x \equiv 5 \pmod{8}$ has $a \ge 3$. Thus $K_3 \le K_5$, forcing $S \ge K_3 + 3 K_5 \ge 2 K$, contradicting $2^S/3^K = \prod(1 + 1/(3x_t)) \le (10/9)^K < (4/3)^K$ for every positive cycle with $x_{\min} \ge 3$ (and forcing exponential decay $(3/2)(3/8) = 9/16 < 1$ on any divergent orbit).
   - **Sole survivor mod $8$:** $\{1, 3\} \pmod{8}$ (where $a_t \in \{1, 2\}$ with no two consecutive $a_t = 1$ steps).
2. **Complete Mod-$16$ and Mod-$24$ Collapse (`[P]` + `[C]`):** For **every** modulus $\delta$ divisible by $16$ or by $24$ and **every** pair $\{r_1, r_2\} \pmod{\delta}$ (`28/28` odd pairs mod $16$; `28/28` valid pairs mod $24$; `120/120` odd pairs mod $32$), **zero** nontrivial positive $3x+1$ cycles and **zero** divergent orbits satisfy $x_t \in \{r_1, r_2\} \pmod{\delta}$.

**Proof of the Unique Critical Pair $\{-7, -5\}$ (`[P]`):** Exhaustive transition-graph analysis kills $27/28$ pairs mod $16$ (and $27/28$ mod $24$) by reducibility to 1-class Theorem 1A or minimum cycle mean $\mu_{\min} \ge 2$. The unique remaining pair is $\{9, 11\} \equiv \{-7, -5\} \pmod{16}$ (resp. $\{17, 19\} \equiv \{-7, -5\} \pmod{24}$):
- Every $x \equiv 11 \pmod{16}$ has $a = 1$ and $T(x) \equiv 1 \pmod{4}$, so it **must** jump to $9 \pmod{16}$.
- Every $x \equiv 9 \pmod{16}$ has $a = 2$ and $T(x) = (3(16m+9)+1)/4 = 12m + 7 \equiv 3 \pmod{4}$, so it **cannot** self-loop to $9 \pmod{16}$ and **must** jump back to $11 \pmod{16}$.
- (Similarly mod $24$: $19 \xrightarrow{a=1} 17 \pmod{24}$ and $17 \xrightarrow{a=2} 1 \pmod{3} \implies 19 \pmod{24}$.)
- Therefore the exponent sequence is forced to alternate $(1, 2, 1, 2, \dots)$ forever, giving $T^2(x) = (9x + 5)/8 \implies T^2(x) + 5 = \frac{9}{8}(x + 5)$, hence $8^m \mid (x_0 + 5)$ for all $m \ge 1$. The **only** integer solution in $\mathbb{Z}$ is $x_0 = -5$, i.e. the negative 2-cycle $\{-5, -7\}$. $\blacksquare$

Summary of exact 2-class union scan across $\delta \in \{4, \dots, 32\}$ (`[C]`):
- $\delta = 5$: `6/10` killed (`4` survive); $\delta = 7$: `19/21` killed (`2` survive: $\{0,2\}, \{3,6\}$); $\delta = 8$: `5/6` killed (`1` survives: $\{1,3\}$); $\delta = 9$: `9/15` killed (`6` survive); $\delta = 12$: `4/6` killed (`2` survive: $\{5,7\}, \{5,11\}$); **$\delta = 16$: `28/28` killed (`0` survive); $\delta = 24$: `28/28` killed (`0` survive); $\delta = 32$: `120/120` killed (`0` survive)**.

---

## Pillar 2 — Universal Exact-AP Impossibility, Complete Freiman $3K - 4$ Elimination, and Sublinear AP Containment

### 2.1 Theorem 2A: Universal Exact-AP Cycle Impossibility (`[P]`)

**Theorem 2A (`[P]`, zero computer).** *No nontrivial positive $3x+1$ cycle $C$ ($K = |C| \ge 2$) is an arithmetic progression $C = \{x_{\min} + j\delta : 0 \le j \le K - 1\}$ for any $\delta \ge 1$. Consequently, every nontrivial positive $3x+1$ cycle satisfies $|C + C| \ge 2K$ and $|C - C| \ge 2K$.*

**Proof (`[P]`).**
- *$K = 2$:* If $C = \{x_{\min}, x_{\max}\}$ ($3 \le x_{\min} < x_{\max}$), then $T(x_{\min}) = x_{\max}$ forces $a(x_{\min}) = 1$, so $x_{\max} = (3x_{\min}+1)/2$. Then $T(x_{\max}) = x_{\min}$ gives $2^a x_{\min} = 3 x_{\max} + 1 = (9 x_{\min} + 5)/2 \implies (2^{a+1} - 9) x_{\min} = 5$. For $a = 2$, $x_{\min} = -5 < 0$; for $a = 3$, $7 \nmid 5$; for $a \ge 4$, $2^{a+1} - 9 \ge 23 > 5$. Thus zero $K = 2$ positive cycles exist.
- *$K \ge 3$, $\delta$ parity:* All $x \in C$ are odd, so $2 \mid \delta$. By Theorem 1A, $4 \nmid \delta$. Hence $\delta \equiv 2 \pmod{4}$.
- *$K \ge 3$, $3 \nmid \delta$:* Since $\gcd(3, \delta) = 1$, $\{x_{\min}, x_{\min}+\delta, x_{\min}+2\delta\}$ contains a multiple of $3$. Yet every $x \in C$ has a predecessor $y \in C$ with $2^a x = 3 y + 1 \equiv 1 \pmod{3}$, so $3 \nmid x$, contradiction.
- *$K \ge 4$, $3 \mid \delta$:* Since $3 \nmid x$ for all $x \in C$, all elements share a residue mod $3$; by Theorem 1A, $x \equiv 2 \pmod{3}$ and $a(x)$ is **odd** for every $x \in C$. Because $\delta \equiv 2 \pmod{4}$, $\{x_{\min} + j\delta : 0 \le j \le 3\}$ covers all four odd residues modulo $8$, including $1 \pmod{8}$, where $a(x) = 2$ (even), contradiction.
- *$K = 3$, $3 \mid \delta$:* Since $T(x_{\min}) > x_{\min}$, $a(x_{\min}) = 1$, so $x_{\min} \equiv 3 \pmod{4}$. Then $x_{\max} = x_{\min} + 2\delta \equiv 3 + 4 \equiv 3 \pmod{4}$, so $a(x_{\max}) = 1$ and $T(x_{\max}) = (3 x_{\max}+1)/2 > x_{\max}$, contradiction.
- Since $|C + C| = 2K - 1$ (resp. $|C - C| = 2K - 1$) holds iff $C$ is an exact AP, $|C + C| \ge 2K$ and $|C - C| \ge 2K$. $\blacksquare$

*(Notice the exact same argument rules out all $K \ge 3$ primitive exact-AP cycles of $3x \pm m$ for every odd $m$, while allowing $K = 2$ exact APs such as $\{5, 7\}$ on $3x - 1$ — verified 100% by our 404-cycle census in Pillar 3!)*

---

### 2.2 Theorem 2B: Complete Elimination of the Entire Freiman $3K - 4$ Regime (`[P]` + `[C]` + `[R: Freiman 1959, Lev–Smeliansky 1995]`)

**Theorem 2B (`[P]` + `[C]`, zero Baker/Rhin/Barina).** *Every nontrivial positive $3x+1$ cycle $C \subset \mathbb{Z}_{\mathrm{odd}}^+$ of length $K = |C| \ge 2$ satisfies:*
$$|C + C| \;\ge\; 3K - 3 \qquad \text{and} \qquad |C - C| \;\ge\; 3K - 3 \quad (\text{and } |C - C| \ge 3K - 2 \text{ for odd } K).$$

**Proof (`[P]` + `[C]`).**
The cases $K = 2$ ($3K - 3 = 3 \le |C+C|, |C-C|$) and $K = 3$ ($3K - 4 = 5 = 2K - 1$, killed by Theorem 2A) are immediate. Assume $K \ge 4$ and suppose for contradiction that $|C + C| \le 3K - 4$ or $|C - C| \le 3K - 4$.

1. **Freiman / Lev–Smeliansky Reduction (`[R: Freiman 1959, Lev–Smeliansky 1995]`):**
   Let $\delta = \gcd(C - C)$ and $N = (x_{\max} - x_{\min})/\delta + 1$, so $C \subset P = \{x_{\min} + j\delta : 0 \le j \le N - 1\}$ with $x_{\min}, x_{\max} \in C$ and $N \ge K \ge 4$.
   - If $|C + C| \le 3K - 4$, Freiman's $3K - 4$ theorem applied to $(C - x_{\min})/\delta \subset [0, N-1]$ gives $N \le |C + C| - K + 1 \le 2K - 3$.
   - If $|C - C| \le 3K - 4$, Lev–Smeliansky's asymmetric $3K - 4$ theorem applied to $A = (C - x_{\min})/\delta$ and $B = (x_{\max} - C)/\delta$ ($|A|=|B|=K$, $\min A = \min B = 0$, $\max A = \max B = N - 1$, $\gcd(A \cup B) = 1$, $|A + B| = |C - C|$) gives $N \le |C - C| - K + 1 \le 2K - 3$.
   In both cases, **$K \ge \lceil (N + 3)/2 \rceil$** and **$\delta \equiv 2 \pmod{4}$** (by Theorem 1A).

2. **Universal Endpoint Constraints (`[P]`):**
   - $x_{\min} \ge 3$ satisfies $T(x_{\min}) > x_{\min} \implies a(x_{\min}) = 1 \implies x_{\min} \equiv 3 \pmod{4}$ and $x_{\min} \not\equiv 0 \pmod{3}$.
   - $x_{\max}$ satisfies $T(x_{\max}) < x_{\max} \implies x_{\max} \equiv 1 \pmod{4}$; $x_{\max} \not\equiv 0 \pmod{3}$; and $x_{\max} \not\equiv 1 \pmod{3}$ (else its predecessor $y = (2^b x_{\max} - 1)/3$ has even $b \ge 2$, forcing $y \ge (4 x_{\max} - 1)/3 > x_{\max}$). Hence **$x_{\max} \equiv 5 \pmod{12}$** universally!

3. **Strict Linear Index Cutoffs (Zero $L$-Dependence! `[P]`):**
   Writing $x = x_{\min} + j\delta$ and $x_{\max} = x_{\min} + (N - 1)\delta$:
   - *Forward $s$-step cutoff:* Whenever $T^s(x) = (3^s x + c_s)/2^{A_s} \le x_{\max}$ with $3^s > 2^{A_s}$ and $c_s > 0$,
     $$3^s j\delta \;\le\; 2^{A_s}(N - 1)\delta - (3^s - 2^{A_s}) x_{\min} - c_s \;<\; 2^{A_s}(N - 1)\delta \implies \mathbf{j \;<\; \frac{2^{A_s}}{3^s}(N - 1)}.$$
   - *Backward $1 \pmod{3}$ cutoff:* Whenever $x \equiv 1 \pmod{3}$, its predecessor $y \in C$ satisfies $y \ge (4x - 1)/3 \le x_{\max}$, so
     $$4 j\delta \;\le\; 3(N - 1)\delta - (x_{\min} - 1) \;<\; 3(N - 1)\delta \quad (\text{since } x_{\min} \ge 3) \implies \mathbf{j \;<\; \frac{3}{4}(N - 1)}.$$
   Crucially, **neither cutoff depends on $\lambda = (x_{\max} - x_{\min})/x_{\min}$** — the terms $-(3^s - 2^{A_s}) x_{\min}$ and $-(x_{\min} - 1)$ are strictly negative for all $x_{\min} \ge 3$!

4. **Case A ($3 \nmid \delta$): Exact Mod-$24$ Certificate (`[P]` + `[C]`):**
   Since $\delta \equiv 2 \pmod{4}$ and $3 \nmid \delta$, $\gcd(\delta/2, 12) = 1$, so $j \mapsto x_{\min} + j\delta \bmod 24$ visits all $12$ odd residues modulo $24$ with exact period $12$:

   | Residue classes mod $24$ | Count | Mechanism | Exact index bound | $\alpha_r$ |
   |---|---:|---|---|---:|
   | $3, 9, 15, 21$ | $4$ | $x \equiv 0 \pmod{3}$ forbidden | none | $0$ |
   | $7, 23$ | $2$ | $a_0 = a_1 = 1 \implies T^2(x) = (9x+5)/4 \le x_{\max}$ | $j < \frac{4}{9}(N - 1)$ | $4/9$ |
   | $11, 19$ | $2$ | $a_0 = 1 \implies T(x) = (3x+1)/2 \le x_{\max}$ | $j < \frac{2}{3}(N - 1)$ | $2/3$ |
   | $1, 13$ | $2$ | $x \equiv 1 \pmod{3} \implies T^{-1}(x) \ge (4x-1)/3 \le x_{\max}$ | $j < \frac{3}{4}(N - 1)$ | $3/4$ |
   | $5, 17$ | $2$ | $x \equiv 1 \pmod{4},\; 2 \pmod{3}$ | $j \le N - 1$ | $1$ |

   The exact average density across the $12$ classes is
   $$\bar{\alpha}_A \;=\; \frac{1}{12}\left(2\cdot\frac{4}{9} + 2\cdot\frac{2}{3} + 2\cdot\frac{3}{4} + 2\cdot 1\right) \;=\; \mathbf{\frac{103}{216}} \;=\; 0.476852 \;<\; \frac{1}{2}.$$
   Counting at most $\alpha_r(N-1)/12 + 1$ indices per surviving class ($8$ surviving classes) gives
   $$K \;\le\; M_{\mathrm{adm}}(N) \;\le\; \frac{103}{216}(N - 1) + 8.$$
   Comparing with $K \ge (N + 3)/2$:
   $$\frac{103}{216}(N - 1) + 8 < \frac{N + 3}{2} \iff 1301 < 5 N \iff \mathbf{N \ge 261}.$$
   For all remaining $3 \le N \le 260$ (verified up to $N = 300$), exhaustive exact-integer evaluation across all $16$ valid pairs $(x_{\min} \bmod 24,\; \delta \bmod 24) \in \{7,11,19,23\} \times \{2,10,14,22\}$ with $x_{\max} \equiv 5 \pmod{12}$ yields **0 survivors** (`[C]`; tightest margin across $[3, 300]$ is $N = 4$: $M_{\mathrm{adm}} = 3 < \lceil 7/2 \rceil = 4$, margin $-1$; maximum observed excess over $\frac{103}{216}(N-1)$ is $\frac{557}{216} = 2.5787 \ll 8$).

5. **Case B ($3 \mid \delta$): Exact Mod-$16$ Certificate (`[P]` + `[C]`):**
   By Theorem 1A, every $x \in C$ has $x \equiv 2 \pmod{3}$, so $a_s(x)$ is **odd** at every step $s \ge 0$, and $x_{\max} \equiv 5 \pmod{8}$ ($a(x_{\max}) \ge 3$ odd). Since $\gcd(\delta/2, 8) = 1$, $j \mapsto x_{\min} + j\delta \bmod 16$ visits all $8$ odd residues mod $16$ with exact period $8$:

   | Residue classes mod $16$ | Count | Mechanism | Exact index bound | $\alpha_r$ |
   |---|---:|---|---|---:|
   | $1, 9$ | $2$ | $a_0 = 2$ (even) forbidden | none | $0$ |
   | $11$ | $1$ | $a_0 = 1, a_1 = 2$ (even) forbidden | none | $0$ |
   | $15$ | $1$ | $a_0 = a_1 = a_2 = 1 \implies T^3(x) \le x_{\max}$ | $j < \frac{8}{27}(N - 1)$ | $8/27$ |
   | $7$ | $1$ | $a_0 = a_1 = 1 \implies T^2(x) \le x_{\max}$ | $j < \frac{4}{9}(N - 1)$ | $4/9$ |
   | $3$ | $1$ | $a_0 = 1 \implies T(x) \le x_{\max}$ | $j < \frac{2}{3}(N - 1)$ | $2/3$ |
   | $5, 13$ | $2$ | $a_0 \ge 3$ (may be odd) | $j \le N - 1$ | $1$ |

   The exact average density across the $8$ classes is
   $$\bar{\alpha}_B \;=\; \frac{1}{8}\left(\frac{8}{27} + \frac{4}{9} + \frac{2}{3} + 2\right) \;=\; \mathbf{\frac{23}{54}} \;=\; 0.425926 \;<\; \frac{1}{2}.$$
   With at most $+5$ remainder across the $5$ surviving classes,
   $$\frac{23}{54}(N - 1) + 5 < \frac{N + 3}{2} \iff 166 < 4 N \iff \mathbf{N \ge 42}.$$
   Exhaustive exact-integer verification for all $3 \le N \le 300$ across all $16$ valid pairs $(x_{\min} \bmod 16,\; \delta \bmod 16) \in \{3,7,11,15\} \times \{2,6,10,14\}$ with $x_{\max} \equiv 5 \pmod{8}$ yields **0 survivors** (`[C]`; tightest margin is $N = 6$: $M_{\mathrm{adm}} = 4 < 5$, margin $-1$; max observed excess $\frac{137}{54} = 2.5370 \ll 5$).

6. Finally, because $C - C$ is symmetric around $0$, $|C - C|$ is always odd; when $K$ is odd, $3K - 3$ is even, so $|C - C| \ge 3K - 3$ upgrades automatically to $|C - C| \ge 3K - 2$. $\blacksquare$

---

### 2.3 Theorem 2C: Unconditional Sublinear Power-Law AP Containment Barrier (`[P]` + `[C]`)

Iterating the backward corridor constraint $x_0 = T^k(x_k) \in C$ ($x_k \in C \subset [x_{\min}, x_{\max}]$) reveals that the survival density inside **any** arithmetic progression $P \supset C$ decays to **zero** as a power law in $|P|$!

Exact backward-tree survival densities $\rho_k = \mathbb{E}_{u \bmod 3^k}[1/M_k(u)]$ (where $M_k(u)$ is the minimum possible $\max_{0 \le i \le k-1} 2^{B_i}/3^i$ over valid backward paths avoiding $0 \pmod{3}$) computed in exact `Fraction` arithmetic (`[C]`):

| Depth $k$ | Modulus $3^k$ | Exact $\rho_k$ | Decimal $\rho_k$ | Combined mod $2^6 \cdot 3^k$ density |
|---:|---:|---:|---:|---:|
| $1$ | $3$ | $2/3$ | $0.666667$ | $0.466735$ |
| $2$ | $9$ | $65/144$ | $0.451389$ | $0.348693$ |
| $3$ | $27$ | $577/1728$ | $0.333912$ | $0.269049$ |
| $4$ | $81$ | $2371/9216$ | $0.257270$ | $0.214373$ |
| $5$ | $243$ | $407069/1990656$ | $0.204490$ | — |

**Theorem 2C (Sublinear Power-Law AP Containment Barrier `[P]` + `[C]`).** *For every nontrivial positive $3x+1$ cycle $C$ of length $K \ge 2$ and every arithmetic progression $P \supset C$ of length $N = |P|$:*
1. **Case B ($3 \mid \delta$, Exact Fibonacci Survival `[P]` + `[C]`):** For every $m \ge 1$, the exact number $A_m$ of odd residues modulo $2^m$ whose determined Syracuse exponents are all odd satisfies $A_1 = 1 = F_2$, $A_2 = 2 = F_3$, and $A_m = A_{m-1} + A_{m-3} + \dots + 1 = A_{m-1} + A_{m-2}$, hence **$A_m = F_{m+1}$** (verified identically for $m = 4, 6, 8, 10, 12, 14$: $5, 13, 34, 89, 233, 610$). Choosing $2^{m-1} \le N < 2^m$ yields
   $$K \;\le\; 2 F_{m+1} \;<\; 3.4 \cdot N^{\log_2 \phi} \;=\; 3.4 \cdot N^{1 - 0.305758}.$$
2. **Case A ($3 \nmid \delta$, Backward Mod-$3^k$ Chernoff Bound `[P]` + `[C]`):** Let $k = \lfloor \log_3 N \rfloor$ (so $N/3 < 3^k \le N$ and $\lceil N/3^k \rceil \le 3$) and $\eta \in (0, 1)$. Every $x_0 \in C$ has a $k$-step predecessor $x_k \in C$ with $2^{B_k} x_0 = 3^k x_k + c_k$ ($B_k = \sum_{i=1}^k b_i$, $b_i \ge 1$) and exact offset
   $$\frac{c_k}{2^{B_k}} \;=\; \sum_{j=1}^k \frac{3^{j-1}}{2^{B_j}} \;\le\; \sum_{j=1}^k \frac{3^{j-1}}{2^j} \;=\; \left(\frac{3}{2}\right)^k - 1 \;<\; \left(\frac{3}{2}\right)^k \;\le\; N^{1 - \log_3 2}.$$
   Since $x_k \le x_{\max}$, every $x_0 = x_{\min} + j\delta \in C$ with $j > \eta(N - 1) + (3/2)^k/2$ must satisfy $x_0 > \eta x_{\max} + c_k/2^{B_k}$, forcing $2^{B_k}/3^k < 1/\eta$, i.e. $B_k < S_{\max} := k\log_2 3 + \log_2(1/\eta)$. Each tuple $(b_1, \dots, b_k)$ uniquely determines $x_0 \equiv 2^{-B_k} c_k \pmod{3^k}$. For any $z \in (0, 1)$, the non-asymptotic Chernoff bound counts at most $z^{-S_{\max}} (z/(1-z))^k = \eta^{-\lambda(z)} (3 f(z))^k$ valid tuples, where $f(z) = z^{1 - \log_2 3}/(3(1-z))$ and $\lambda(z) = \log_2(1/z)$. Writing $\theta(z) = -\log_3 f(z)$ and choosing $\eta = N^{-\kappa(z)}$ with $\kappa(z) = \theta(z)/(1 + \lambda(z))$ gives
   $$K \;\le\; \eta N + \frac{1}{2} N^{1 - \log_3 2} + 1 + 3\,\eta^{-\lambda(z)} N^{1 - \theta(z)} \;\le\; 5.5 \cdot N^{1 - \kappa(z)} \qquad \forall N \ge 1.$$
   Optimizing jointly over $z \in (0, 1)$ gives $z^* = 0.381889$, $\theta(z^*) = 0.049540$, $\lambda(z^*) = 1.388774$, and **$\kappa_A^* = 0.020739 > 1/49$** (exact rational certificate at $z = 3/8$: $\kappa_A(3/8) = 0.020677$).
3. **Universal Corollary:** In both cases, **$K \le 5.5 \cdot |P|^{0.979261}$** (hence $|P| \ge c \cdot K^{1.02118}$) for every nontrivial positive $3x+1$ cycle $C$ and every arithmetic progression $P \supset C$. $\blacksquare$

#### Honest Boundary Beyond $3K - 4$ (2-AP Unions and Higher-Rank GAPs `[P]` + `[H]`)
Does Theorem 2C extend via Freiman–Ruzsa to kill $|C + C| \le c K$ for $c \ge 3$? **Not directly (`[P]`):** at $|C + C| = 3K - 3$, $C$ may split into two disjoint APs $P_1 \cup P_2$ separated by a large gap $M$, where $P_1 \subset [x_{\min}, \eta x_{\max}]$ sits entirely below the upper-cutoff $\eta x_{\max}$ while $P_2$ sits near $x_{\max}$. Our upper-cutoff bound still forces $|C \cap P_2| \le 5.5\, |P_2|^{0.9793}$ on the upper component (when $\max P_2 = x_{\max}$), but does not constrain a dense lower AP $P_1$ whose elements already satisfy $x \le \eta x_{\max}$. Ruling out $c \ge 3$ therefore requires coupling the forward dynamics $T(P_1) \subset P_1 \cup P_2$ across components.

---

## Pillar 3 — Exact Consecutive 3-AP / 3-GP Classification & 404-Cycle / Glide Census

### 3.1 Exact Classification of Consecutive 3-APs & 3-GPs (`[P]` + `[C]`)

For $T_{c,m}(x) = (cx + m)/2^a$ ($c \in \{3, 5\}$ odd, $m$ odd) and three consecutive odd iterates $(x_0, x_1, x_2)$, expressing $x_0 = (2^{a_0} x_1 - m)/c$ and $x_2 = (c x_1 + m)/2^{a_1}$ converts each 3-AP ordering into $D(a_0, a_1) x_1 = N(a_1) m$, where $D = \gamma(a_0) 2^{a_1} + \delta_D$ and $N = (\alpha_N 2^{a_1} + \beta_N) m$. Eliminating $2^{a_1}$ yields $D \mid R(a_0) := m(\gamma(a_0)\beta_N - \alpha_N \delta_D)$, and because $c$ is odd, $\gamma(a_0) \ne 0$ and $R(a_0) \ne 0$ identically in all three orderings (`[P]`):
- **Ordering 1 ($x_0 + x_2 = 2x_1$):** $R_1(a_0) = m c(c - 2^{a_0}) \ne 0$.
- **Ordering 2 ($x_0 + x_1 = 2x_2$):** $R_2(a_0) = 2 m c(2^{a_0} + 2c) \ne 0$.
- **Ordering 3 ($x_1 + x_2 = 2x_0$):** $R_3(a_0) = m c(2^{a_0+1} + c) \ne 0$.

This proves unconditional finiteness of consecutive 3-APs with an explicit box $(a_0 \le 16, a_1 \le a_1^*(a_0))$ verified 100% against direct exhaustive scan of all odd $x_0 \le 100{,}000$ (`[P]` + `[C]`):

| Map | Constant 3-APs | All non-constant consecutive 3-APs $(x_0, x_1, x_2)$ | Sorted 3-AP | $(a_0, a_1)$ | Ordering |
|---|---|---|---|---:|---|
| **$3x + 1$** | $(1,1,1)$ | **$(3, 5, 1)$**, **$(9, 7, 11)$** (exactly $2$!) | $\{1,3,5\}$, $\{7,9,11\}$ | $(1,4)$, $(2,1)$ | Both Ord 3 ($x_1+x_2=2x_0$) |
| $3x - 1$ | $(1,1,1)$ | $(13, 19, 7)$ (exactly $1$!) | $\{7,13,19\}$ | $(1,3)$ | Ord 3 |
| $3x + 5$ | $(1,1,1)$, $(5,5,5)$ | $(15, 25, 5)$, $(45, 35, 55)$ (both $5\times$ non-primitive; **0 primitive!**) | $\{5,15,25\}$, $\{35,45,55\}$ | $(1,4)$, $(2,1)$ | Both Ord 3 |
| $5x + 1$ | none | $(11, 7, 9)$ (exactly $1$!) | $\{7,9,11\}$ | $(3,2)$ | Ord 2 ($x_0+x_1=2x_2$) |

**Corollary (`[P]`):** Because $1, 3, 5, 7, 9, 11$ all reach $1$, **no** nontrivial positive $3x+1$ cycle and **no** divergent orbit contains three consecutive odd iterates forming a 3-AP in any order.

**Theorem 3B (Zero Non-Constant Consecutive 3-GPs `[P]`):** On $3x + 1$ (and $3x - 1$, $5x + 1$, and primitive $3x + 5$), $2^{a_0} x_1 = c x_0 \pm 1$ implies $\gcd(x_0, x_1) = 1$ and $\gcd(x_1, x_2) = 1$. Hence:
- $x_0 x_2 = x_1^2 \implies \gcd(x_1^2, x_0 x_2) = 1 \implies x_1 = 1 \implies (1,1,1)$.
- $x_0 x_1 = x_2^2 \implies x_1 \mid x_2^2 \implies x_1 = 1 \implies (1,1,1)$.
- $x_1 x_2 = x_0^2 \implies x_1 \mid x_0^2 \implies x_1 = 1 \implies (1,1,1)$.
Direct scan up to $x_0 \le 100{,}000$ confirms zero non-constant consecutive 3-GPs across all four maps (`[C]`).

---

### 3.2 Complete Additive-Combinatorics Census: 404 Primitive $3x \pm d$ Cycles, $5x+1$ Cycles, and 6 Canonical Glides (`[C]`)

Our strict C11 scan (`gcc -O2 -Wall -Wextra -Werror -std=c11`) finds **all $404$ primitive positive cycles** of $3x \pm d$ ($|d| \le 299$ odd, $K \ge 2$): $14$ of length $K = 2$ (all trivial 2-APs) and $390$ of length $K \ge 3$.

- **Exact APs ($K \ge 3$):** **`0 / 390`**.
- **Violations of $|C + C| \ge 3K - 3$ ($K \ge 3$):** **`0 / 390`** (minimum $|C + C|/K = 2.0000$ achieved at $K = 3$, where $|C+C| = 6 = 3K - 3 = \binom{4}{2}$, exact Sidon!).
- **Violations of $|C - C| \ge 3K - 3$ ($K \ge 3$):** **`0 / 390`** (minimum $|C - C|/K = 2.3333$ at $K = 3$, $|C-C| = 7 = 3K - 2$).
- **Exact Sidon cycles ($|C + C| = K(K+1)/2$, $K \ge 3$):** **`209 / 390` (`53.6%`)**.
- **Zero 3-AP cycles ($r_3(C) = 0$, $K \ge 3$):** **`277 / 390` (`71.0%`)**.
- **Scaling across cycle length $K$ (`3x ± d`, $|d| \le 299$):**

| Length bucket | Count | Mean $|C+C|/K$ | Mean Sidon $\frac{|C+C|}{K(K+1)/2}$ | Exact Sidon | $r_3 = 0$ | Mean $r_3$ | Mean $E^+/K^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $K \in [3, 4]$ | $44$ | $2.27$ | $0.99773$ | $43$ | $43$ | $0.02$ | $1.7178$ |
| $K \in [5, 9]$ | $148$ | $3.75$ | $0.99129$ | $127$ | $137$ | $0.09$ | $1.8776$ |
| $K \in [10, 19]$ | $112$ | $7.39$ | $0.94914$ | $32$ | $70$ | $1.43$ | $2.1366$ |
| $K \in [20, 39]$ | $50$ | $12.11$ | $0.90678$ | $5$ | $21$ | $3.08$ | $2.3785$ |
| $K \ge 40$ | $36$ | $20.74$ | $0.79289$ | $2$ | $6$ | $20.53$ | $3.2041$ |

*(For $5x+1$: all three primitive cycles $\{1,3\}$ ($K=2$), $\{13,33,83\}$ ($K=3, \delta=10$), and $\{17,43,27\}$ ($K=3, \delta=2$) are 100% exact Sidon with $r_3 = 0$. Notable $3x-1$ cycles: $\{5,7\}$ ($K=2$, exact 2-AP), $\{17,\dots,91\}$ ($K=7$, $|C+C|=26 = 3.71K$, Sidon $= 0.9286$, $r_3 = 0$, $E^+/K^2 = 2.1837$).)*

- **Canonical $3x+1$ Glides (`[C]`):**

| Seed | $K$ | $x_{\max}$ | $|C+C|$ | $|C-C|$ | $|C+C|/K$ | Sidon ratio | $r_3(C)$ | $E^+(C)/K^2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `27` | $42$ | $3{,}077$ | $587$ | $929$ | $13.98$ | $0.65006$ | $43$ | $3.9649$ |
| `703` | $63$ | $83{,}501$ | $1{,}945$ | $3{,}637$ | $30.87$ | $0.96478$ | $4$ | $2.1313$ |
| `26623` | $114$ | $35{,}452{,}673$ | $6{,}209$ | $11{,}843$ | $54.46$ | $0.94722$ | $24$ | $2.2565$ |
| `77031` | $130$ | $7{,}311{,}005$ | $8{,}355$ | $16{,}185$ | $64.27$ | $0.98121$ | $2$ | $2.0723$ |
| `837799` | $196$ | $991{,}661{,}525$ | $18{,}841$ | $37{,}051$ | $96.13$ | $0.97591$ | $42$ | $2.1394$ |
| **`63728127`** | **$358$** | **$322{,}205{,}345{,}153$** | **$64{,}221$** | **$127{,}657$** | **$179.39$** | **$0.99938$** | **$2$** | **$1.9997$** |

---

## Pillar 4 — Honest Global Barrier: Why Generic Collatz Cycles Are Sidon (`[P]` + `[C]` + `[H]`)

Why does eliminating the entire Freiman $3K - 4$ regime (Theorem 2B) and proving power-law AP sparsity $K \le 5.5\,|P|^{0.9793}$ (Theorem 2C) **not** threaten the global Collatz cycle conjecture?

1. **Birthday / Exponential-Spread Sidon Mechanism (`[H]` + `[C]`):** For a generic subset $C \subset [x_{\min}, x_{\max}]$ of size $K$ with no additive correlations, the expected number of additive quadruples $a + b = c + d$ (beyond the $2K^2 - K$ trivial ones) scales as $O(K^4 / x_{\max})$ (or $O(K^4 / \Delta)$ across the occupied scale $\Delta$). Whenever $x_{\max} \gg K^4$ — or even $x_{\max} \gg K^2$ — $C$ is **near-Sidon**: $|C + C| = \binom{K+1}{2} - O(K^4/x_{\max}) = \Theta(K^2)$, $E^+(C)/K^2 \to 2$, and $r_3(C) \approx 0$.
2. **Direct Empirical Confirmation (`[C]`):**
   - In the $3x \pm d$ census, the only dip in mean Sidon ratio (to $0.793$ for $K \ge 40$) occurs because small-$|d|$ long cycles have small $x_{\max}$ relative to $K^2$ (exactly as `seed = 27` has $K^2/2 = 903 \approx 0.29\, x_{\max}$, causing $43$ birthday 3-APs).
   - Once $x_{\max} \gg K^2$, additive collisions vanish: for `63728127` ($K = 358$, $K^2/2 = 64{,}261 \ll x_{\max} = 3.22 \times 10^{11}$), the orbit is **`99.938%` Sidon** ($E^+/K^2 = 1.9997$ vs. exact Sidon $2 - 1/358 = 1.9972$), and **both** of its 3-APs (`(5, 11, 17)` and `(5, 17, 29)`) sit inside the tiny low-value tail $\le 29$ — the $350$-element glide body above $29$ has **zero 3-APs**.
3. **Scale of Hypothetical $3x+1$ Cycles (`[R: Barina 2021, Hercher 2023]` + `[H]`):** Any hypothetical nontrivial positive $3x+1$ cycle has $x_{\min} \ge 2^{68}$ (and $2^{71}$), $K \ge 7.2 \times 10^{10}$, and typical peak $x_{\max} \gg x_{\min}$ (often exponentially spread across $\log x$); its doubling $|C + C|/K$ is expected to be $\Theta(K) \gtrsim 10^{10}$, lying **ten orders of magnitude** above the Freiman $3K - 4$ boundary.
4. **Conclusion:** Theorems 2A, 2B, and 2C are genuine, airtight, elementary structural exclusions that close the entire low-doubling / 1D-AP regime of Collatz cycles — but additive-combinatorics doubling bounds alone cannot reach the generic $\Theta(K^2)$-sumset Sidon bulk.

---

## Brutally Honest Verdict: What Survived vs. What Was Killed

### Survived (Rigorous, Airtight, Verified)
- **Theorem 2B (Complete Freiman $3K - 4$ Elimination `[P]` + `[C]`):** $|C + C| \ge 3K - 3$ and $|C - C| \ge 3K - 3$ (and $\ge 3K - 2$ for odd $K$) for **every** nontrivial positive $3x+1$ cycle ($K \ge 2$), completely elementary (mod $24$ + mod $16$), zero Baker/Rhin/Barina.
- **Theorem 2C (Sublinear Power-Law AP Containment Barrier `[P]` + `[C]`):** $K \le 5.5 \cdot |P|^{0.979261}$ for every AP $P \supset C$ (with exact Fibonacci survival $A_m = F_{m+1}$ and $K \le 3.4\, |P|^{0.69425}$ when $3 \mid \delta$), zero Baker/Rhin/Barina.
- **Theorem 2A (Universal Exact-AP Impossibility `[P]`):** 5-line elementary proof that no $K \ge 2$ positive $3x+1$ cycle is an exact AP.
- **Theorem 1A & Theorem 1C (1-Class & 2-Class Modular Exclusions `[P]` + `[C]`):** Complete 1-class exclusion for $r \not\equiv -1 \pmod{\delta}$ and $4 \mid \delta$; complete 5-of-6 mod-$8$ kill and **100% kill of all 2-class unions mod $16$ (`28/28`) and mod $24$ (`28/28`)** via the negative-cycle trap $\{-7, -5\}$.
- **Exact Unimodular Farey-Cone Bounds (`[P]` + `[C]`):** Certified exact global $K_{\min}(d)$ under Barina $2^{68}$ / $2^{71}$ + Hercher $m \ge 92$ + $d \mid (S - K)$ (e.g., $d=2$ jumps $2.00\times$ to $144.1\text{B}$ under Barina $2^{71}$; $d = 50, 100$ jump $15.46\times$ to $1.114\text{T}$).
- **Exact Consecutive 3-AP / 3-GP Classifications (`[P]` + `[C]`):** Exactly $2$ non-constant consecutive 3-APs on $3x+1$ (`(3,5,1)` and `(9,7,11)`), $0$ non-constant consecutive 3-GPs; complete $404$-cycle + $6$-glide census confirming zero violations of $|C+C| \ge 3K-3$ and the Sidon scaling law.

### Killed (Honestly Refuted or Bounded)
- **Deterministic Zero-Cycle Exclusion for $d \ge d_{\mathrm{Rhin}} = 40$ from $\beta_d < 3^{1/14.3}$ + Staircase + Farey Cascade (`[P]` + `[C]`):** **KILLED** by explicit Balanced Sturmian Rational-Cycle Countermodels for $d = 40, 50, 100, 500$ that satisfy every local, staircase, Barina, Hercher, and Rhin inequality simultaneously. Only the global divisibility $(2^S - 3^K) \mid C(w)$ blocks them.
- **Direct Extension of Theorem 2C to $|C + C| \le cK$ ($c \ge 3$, 2-AP unions / higher-rank GAPs) (`[P]`):** **BLOCKED** by two-component configurations $P_1 \cup P_2$ where a dense lower AP $P_1 \subset [x_{\min}, \eta x_{\max}]$ sits below the backward upper-cutoff threshold.
- **Additive Doubling as a Global Attack on Generic Cycles (`[H]` + `[C]`):** **KILLED** by the Sidon Global Barrier (`99.938%` Sidon on `63728127`, `53.6%` exact Sidon across $K \ge 3$ real primitive cycles).

---

## Reproducibility & Verification Summary
All scripts (`p1_congruent_rhin.py`, `p2_freiman_3k4.py`, `p3_consec_3ap_gp.py`, and C11 `p3_ap_gp_and_census.c` compiled with `-O2 -Wall -Wextra -Werror -std=c11`) are orchestrated by `replay.sh` and verified end-to-end under `ulimit -v 240000` (240 MB) and `timeout 12s` per command, completing in `8.2s` total with zero compiler warnings and exit code `0`.
