# Wave 47 Autopsy — Engine #2 (`K_{8/9} ∩ ℤ = {0, 1, 8, 9}`) Demotion to Benchmark / Control

> **Epistemic Status:** **`DEMOTED`** from active closure engine to verified reduction / benchmark control (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 34** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Spec & Gauntlet:** [`research/engines/engine2-nine-eighths-survival.md`](../engines/engine2-nine-eighths-survival.md), [`scripts/gauntlet_engine2_nine_eighths.py`](../../scripts/gauntlet_engine2_nine_eighths.py).

---

## 1. Verdict Summary

Engine #2 Gap #1 (`u_min(m) → ∞` for `8 u_{n+1} = 9 u_n + b_n`, `b_n ∈ {0, 1}`, equivalent to `K_{8/9} ∩ ℤ = {0, 1, 8, 9}`) is **exact-equivalent** to a classical Mahler-type window problem for `9/8` at **twice** the window width excluded by Flatto–Lagarias–Pollington (1995) and `1.78×` Dubickas's (2006) Thue–Morse radius. All three carry-driven attack angles (sumset/additive combinatorics, `2`-adic+Archimedean Diophantine approximation, and automaton/solenoid rigidity) fail the control matrix. The reduction, `m = 36` MITM data, and Wave 44B Lean bridge remain valid, so Engine #2 is **demoted** to a permanent benchmark and control rather than an active closure engine.

---

## 2. Exact Classical Reduction & Archimedean Vacuity (`PROVED`)

### 2.1 Theorem 1 — Exact Mahler Window Equivalence
Set $f_m := \frac{1}{9}\sum_{j \ge 0} b_{m+j} (8/9)^j \in [0, 1]$, $\lambda := u_0 + f_0$, $\xi := \lambda / 8$, and $N_m := (u_m + b_m)/8 \in \mathbb{Z}$. Then $\lambda(9/8)^m - u_m = f_m \in [0, 1]$ and
$$\xi \left(\frac{9}{8}\right)^m - N_m \;=\; \frac{f_{m+1} - b_m}{9} \;\in\; \left[-\frac{1}{9},\, \frac{1}{9}\right].$$
For every real $\lambda > 0$, the following are equivalent:
1. $u_m = \lfloor \lambda (9/8)^m \rfloor$ satisfies $8 u_{m+1} = 9 u_m + b_m$ with $b_m \in \{0, 1\}$ for all $m \ge 0$;
2. $\{(\lambda/8)(9/8)^m\} \in [0, 1/9) \cup [8/9, 1)$ for all $m \ge 0$.

Consequently,
$$K_{8/9} \cap \mathbb{Z} = \{0, 1, 8, 9\} \;\Longleftrightarrow\; \text{no } \xi > 0 \text{ satisfies } \left\|\xi \left(\frac{9}{8}\right)^n\right\| \le \frac{1}{9} \;\;(\forall n \ge 0),$$
i.e., $Z_{9/8}([-1/9, 1/9)) = \emptyset$ (window length $2/p = 2/9$ for $p/q = 9/8$).

*Proof sketch.* Writing $x = \lambda(9/8)^m = u + f$, step $m$ is valid iff ($u \equiv 0 \pmod 8$ and $f < 8/9$) or ($u \equiv 7 \pmod 8$ and $f \ge 1/9$). In both cases $f' = (9f - b)/8 \in [0, 1)$, so $\lfloor 9x/8 \rfloor = (9u + b)/8$. That disjunction is $x \bmod 8 \in [0, 8/9) \cup [8 - 8/9, 8)$, i.e. (2). Conversely, every integer survivor has $f_m < 1$ unless $b_j \equiv 1$ eventually (forcing $u = -1$). $\square$

### 2.2 Theorem 2 — Archimedean Vacuity
Putting $s_n := b_{n+1} - b_n \in \{-1, 0, 1\}$, we have $8 N_{n+1} = 9 N_n + s_n$ with tail error $e_n = \frac{1}{9}\sum_{j \ge 0} s_{n+j}(8/9)^j = (f_{n+1} - b_n)/9 \in [-1/9, 1/9]$ for **every** binary word $b \in \{0, 1\}^{\mathbb{N}}$. Thus the entire Flatto–Lagarias–Pollington / Dubickas Archimedean tail-sum toolkit is provably vacuous on $D_2$: every aperiodic $\{0, 1\}$-word passes it automatically.

### 2.3 Where Classical Theorems Stop

| Classical Result | Excluded Window for `9/8` | Needed for Gap #1 | Shortfall |
|---|---|---|---|
| Flatto–Lagarias–Pollington (1995, Thm 1.4) | Any interval of length `< 1/p = 1/9` | Length `2/9` | `2.00×` |
| Dubickas (2006, Thue–Morse bound) | Radius `< ≈ 0.062` (`T(8/9) ≈ 0.004427`) | Radius `1/9 ≈ 0.111` | `≈ 1.78×` |
| Counting heuristic | Length `< q/p = 8/9` | Length `2/9` | No known denominator-`q` proof |

Integrality of $u_0$ is **not** an extra hook over Mahler's $Z$-number problem: Mahler's own reduction already places one candidate in each $[g, g+1)$ under $g \mapsto \lceil 3g/2 \rceil$, and Theorem 1 is the identical reduction for $9/8$.

---

## 3. Two New Sharp Controls & Kill of Angles A, B, C

### 3.1 Exact Structural Controls Found
1. **Plain Base-8 Cantor Isometry (`K'`):** $K_{8/9} = \Phi(K')$, where $K' = \{\sum_{r \ge 0} b_r 8^r : b_r \in \{0, 1\}\}$ is the standard base-8 Cantor set and $\Phi$ is a non-additive $2$-adic isometry. $K'$ has **identical** $|S_m - S_m| = 3^m$, $E(S_m) = 6^m$, and $7 S_m = \mathbb{Z}/8^m\mathbb{Z}$, yet $\min(K' \setminus \{0\}) = 1$.
2. **Rational Periodic Points (`3n - 17`):** Periodic binary words produce exact rational points in $K_{8/9} \cap \mathbb{Q} \cap [-1, 0]$ such as $-9/17, -8/17, -153/217$, corresponding to `{12, 21}` cycles of $3n - d$ with $d \mid 9^p - 8^p$ (for $d = 17$: `101 → 143 → 103 → 73`, pattern `(1, 2, 2, 1)`). Hence integrality alone is not load-bearing; divergence ($\lambda \neq 0$ at rate $9/8$, which fails in $\mathbb{F}_2[t]$ where $|(t^3+1)/t^3| = 1$) is essential.
3. **Exact Euler-Transform / Geometric-Law Identities (hold verbatim on `D_8`):** $T(u) = u + \lceil u/8 \rceil$, $-u_0 = \sum_{n \ge 0} (\Delta^n b)(0) \cdot 8^n$ in $\mathbb{Z}_2$, and with $\mu_r = \frac{1}{9}(8/9)^r$, $-u_0 = \mathbb{E}_\mu[b]$ in $\mathbb{Z}_2$ while $\lambda - u_0 = \mathbb{E}_\mu[b]$ in $\mathbb{R}$ (double convergence implies only aperiodicity of $b$, which holds on $D_8$ too).

### 3.2 Fast-Kill Matrix for Angles A, B, and C

| Angle | Verdict | Exact Reason for Kill |
|---|---|---|
| **Angle A** (Sumset / additive energy / approximate subgroup on `S_m ⊂ ℤ/8^m ℤ`) | **`KILLED`** | All statistics (`|S-S|=3^m`, `E=6^m`, `7S=ℤ/8^m`) depend only on $v_2(w_r) = 3r$ and hold identically on $K'$ (which contains `1`). |
| **Angle B** (Ridout / Subspace / Padé / Baker on double convergence) | **`KILLED`** | Approximants $R_m = F_m(8/9)$ have height $\approx 9^m$, $2$-adic error $8^{-m}$, and real error $\asymp (8/9)^m$: product formula yields only $u_m + c \ge 1$ (same on $D_8$). Ridout needs $9^{-\varepsilon m}$ real saving + algebraic $\lambda$. Baker bites only at maximal run boundaries $9^L j + 1 = 8^{L'} j'$ (zero-entropy corner; typical runs are $O(1)$). |
| **Angle C** (Automaton / Newton polygon / solenoid rigidity) | **`KILLED`** | $9 u_0 + F(X) = (8 - 9X) U(X)$ reproduces only the run–valuation identity. On $(\mathbb{R} \times \mathbb{Q}_2 \times \mathbb{Q}_3)/\mathbb{Z}[1/6]$, $\times 9/8$ is rank-one (no higher-rank rigidity); transversality gives a.e. fibers, never the named leaf $\mathbb{R} \times \{0\}$. |

---

## 4. Strategic Selection Rule Extracted

- **Do not spend further waves attacking `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` directly** unless a genuinely new denominator-$q$ theorem beats Flatto–Lagarias–Pollington's $1/p$ wall.
- **Selection Rule for Future Positive Engines:** The encoder must produce Diophantine approximations or structural constraints that are **exponentially stronger than the height/dimension allows** (giving genuine Baker/Subspace/rigidity margin), or lift to a **family across fibers $d$** where rigidity/transversality applies before isolating $d = 1$.
