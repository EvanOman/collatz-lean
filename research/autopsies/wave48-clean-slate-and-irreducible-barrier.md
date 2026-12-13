# Wave 48 Autopsy — Clean-Slate Engine Audit (`E0–E4`) & The Irreducible Statistical-vs-Pointwise Barrier

> **Epistemic Status:** **`KILLED` (`E0–E3`) / Barrier Diagnosed (`Test 36`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 36** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Experiment:** [`research/experiments/wave48-family-and-bmin-gauntlet.md`](../experiments/wave48-family-and-bmin-gauntlet.md) (`Test 37`).

---

## 1. Verdict Summary

Five clean-slate global engine candidates (`E0–E4`) — including the inherited `ℤ / 2^S ℤ` top-zero-block short-vector proposal from Wave 47 (`E0`), a toric GCD / Vojta engine for `b_min(K) → ∞` (`E1`), a higher-rank solenoid lift (`E2`), the exact algebraic symmetry `T(4x + 1) = T(x)` (`E3`), and orbitwise steering-entropy (`E4`) — were rigorously stress-tested against the full 7-control matrix. **None survives as a Stage-1 closure engine.**

What emerges is a sharp structural diagnosis (**Test 36**): **every exponential margin in the Collatz problem (`δ₀ := 1 - H₂(1 / log₂ 3) = 0.05004` bits per halving, `0.0794` bits per odd step) is statistical (counting starting points), whereas every exact-arithmetic structure in the pointwise regime has margin identically zero.** The single concrete structural target meriting a Gate-0 test is the **Multi-Pass Terras Tail (MPT)** (`#{x < 2^L : σ(x) > p L} ≤ 2^{L(1 - δ₀ p) + o(L)}` uniformly up to `p ≈ 20`).

---

## 2. Five Exact Normal Forms (`PROVED`)

Notation: $T(x) = (3x + 1)/2^{a(x)}$ on odd $x$, $A_n = \sum_{j < n} a_j$, $\delta_0 := 1 - H_2(1/\log_2 3) \approx 0.050044$ bits per halving.

1. **`N1` (Exact Digit Series):** For any offset system $x_{j+1} = (3 x_j + d_j)/2^{a_j}$, $-x_0 = \sum_{j \ge 0} d_j 2^{A_j} 3^{-(j+1)}$ in $\mathbb{Z}_2$. Whenever the real tail $e_n := \sum_{k \ge 0} d_{n+k} 2^{A_{n+k} - A_n} 3^{-(k+1)}$ converges, $\lambda \cdot 3^n / 2^{A_n} = x_n + e_n$ for a real $\lambda > 0$.
2. **`N2` (Closed-Form Neutrality):** With all $d_j \ge 1$ and $a_j \ge 1$, $e_n \ge \frac{1}{3}\sum_{k \ge 0} (2/3)^k = 1$. The six-form $\{\infty, 2, 3\}$ product at $(3^n, Q_n)$ equals **$e_n \ge 1$ identically** for every digit system — collapsing Tests 21 and 32 into one closed-form identity.
3. **`N3` (Exact Terras Identification):** For $R(A) := (-\sum_{j=0}^{K-1} 3^{-(j+1)} 2^{A_j}) \bmod 2^S$, the set $\mathcal{W}_{K,S} = \{R(A)\}$ is **identically equal** to $\{\text{odd } x \bmod 2^S : A_{K-1}(x) < S \le A_K(x)\}$ (peeling $3^K x + Q(A) \equiv 0 \pmod{2^S}$ forces $v_2(3x + 1) = A_1$; induct).
4. **`N4` (Exact Steering):** For every odd $x$, exactly one of $3x + 1, 3x + 7$ is $\equiv 2 \pmod 4$, and $\{1, 7, 13, 19, 25, 31, 37, 43\}$ makes $3x + d$ hit every even residue mod $16$, so any $a \in \{1, 2, 3\}$ is steerable at every step.
5. **`N5` (Non-Interiority of Sparse Test 28b):** Pushing the ray start $r_0 \to \infty$, the Sparse Test 28b maps converge to $T$ pointwise and in every weighted norm with summable weight. Hence **any functional inequality with slack holding for $T$ also holds for some escaping Test 28b map**.

---

## 3. Fast-Kill Matrix for Clean-Slate Candidates `E0–E4`

| Candidate | Target | Verdict | Exact Kill Reason |
|---|---|---|---|
| **`E0` (`ℤ/2^S ℤ` Top-Zero-Block Short Vector)** | `NoNontrivialCycles` | **`KILLED`** | By `N3`, $\mathcal{W}_{K,S} \cap [1, 2^L)$ is simply the set of odd $x < 2^L$ whose orbit crosses its starting level at step $K$ (at $L = 12$, every odd $3 \le x < 4096$ hits some $\mathcal{W}_{K, \lceil K \log_2 3 \rceil}$, exceeding the density model `5×` at $K = 40$ via `27`-highway coalescence). Demanding avoidance for $L \le c S$ is a uniform stopping-time bound strictly stronger than `Collatz.Conjecture` (Test 35 trap); all-rotations is tautologically $T^K(x) = x$. |
| **`E1` (Toric GCD / Bugeaud–Corvaja–Zannier / Levin)** | `b_min(K) → ∞` | **`KILLED`** | Gives $b \ge D^{1-\varepsilon}$ at fixed rank, but $Q(A)$ is a sum of $K$ $S$-units (fixed rank = banned $m \le M$ circuits); exceptional toric subgroups are precisely the cyclotomic families of Tests 25–27; no growing-rank version is even conjectured. |
| **`E2` (Higher-Rank Solenoid Lift)** | `NoDivergence` | **`KILLED`** | The staircase orbit $(e_n, -x_n, -x_n)$ on $(\mathbb{R} \times \mathbb{Q}_2 \times \mathbb{Q}_3)/\mathbb{Z}[1/6]$ is a rank-one cocycle section (no $\mathbb{Z}^2$-invariance for Einsiedler–Lindenstrauss), has zero margin by `N2`, holds verbatim on Test 28b, and limit measures forget the named leaf $\mathbb{R} \times \{0\}$. |
| **`E3` (Uniform Algebraic Equivariance `T(4x+1)=T(x)`)** | `NoDivergence` | **`KILLED`** | Proved that among bounded $d \equiv 1 \pmod 6$, $U(4x + 1) = U(x)$ holds iff $d \equiv 1$ (breaking Test 28b at $r_j$), **but** conjugate symmetries hold identically on $3n - 1$ (`4x - 1`), $3n + 5$ (`4x + 5`), $5n + 1$ (`16x + 3`), and $\mathbb{F}_2[t]$ (local backward-tree invariance). |
| **`E4` (Orbitwise Steering Entropy `ρ** ≈ 0.007`)** | Filter A Refinement | **Filter Refinement (Not an Engine)** | First-moment steering threshold $H(\rho) + 3\rho = 0.0794$ gives $\rho^{**} \approx 0.007$. Checked computationally: myopic steering escapes at $m = 4$ ($\rho = 0.127$, mean $a = 1.496$) and fails at $m = 5$ ($\rho = 0.072$); beam adversary escapes at $\rho = 0.02$ and fails at $\rho = 0.005$. Refines Filter A: a valid proof need not break at $d \not\equiv 1$ everywhere, but **must** break once orbitwise digit entropy reaches $\delta_0$ bits/halving. |

---

## 4. The Irreducible Statistical-vs-Pointwise Margin Barrier (**Test 36**)

| Mathematical Source | Margin | Regime / Nature |
|---|---|---|
| $2$-adic Terras entropy deficit (per pass) | $\delta_0 = 0.05004$ codimension | Statistical (counting starts) |
| $3$-adic entropy deficit (Mechanism 1C) | $0.05$ codimension | Statistical (conditional) |
| Baker / Rhin linear forms in logs | $\Lambda > K^{-13.3}$ | Polynomial |
| Product formula on recurrence data (`N2`) | **Exactly `0`** ($e_n \ge 1$) | Exact arithmetic (pointwise) |
| $\ell^1$ Fourier on $Q(A) \bmod D$ | $\ge 1$ (Parseval) | Cannot certify emptiness |
| Effective $\times 2 \times 3$ on $(\log D)^2$ grid | $(\log \log \log D)^{-c}$ | Sub-logarithmic vs. $2^{-0.05 S}$ needed |

1. **One-pass ceiling (`PROVED`):** By Terras, $\#\{x < 2^L : \sigma(x) > S\} = 2^{L-S} N_{\mathrm{adm}}(S) \approx 2^{L - \delta_0 S}$ for $S \le L$ (reproducing Test 33's $x_{\max} \ge S^{1.0527}$).
2. **Multi-pass threshold (`HEURISTIC`):** Killing a cycle with $x_{\max} = 2^L$, $x_{\min} = 2^{\beta L}$, $K = 2^{L/A}$ requires a tail bound out to $p = S/L > (2 - \beta - 1/A)/\delta_0$ passes ($\approx 20(1 - 1/A)$ passes at $\beta = 1$; up to $\approx 40$ if $\beta < 1$). Known technology reaches $p = 1$ unconditionally and $p = 2$ conditionally (capped at $K^{1.111}$).
3. **Pointwise regime:** Beyond $p \approx (2 - \beta)/\delta_0$, expected counts drop below $1$ (stopping-time tautology, Test 35 / `E0`). Divergence lives 100% in this pointwise regime (at most one future-minimum per scale), where the only exact-arithmetic structure is `N1`, whose margin is `0` (`N2`) and which is steerable (`N4`).

---

## 5. Single Gate-0 Target Worth Testing Next — Multi-Pass Terras Tail (`MPT`)

- **Statement:** For $p \ge 2$ uniformly up to $p \approx 20$, $\#\{x < 2^L : \sigma(x) > p L\} \le 2^{L(1 - \delta_0 p) + o(L)}$.
- **Asymmetric Interface:** Any cycle with $x_{\max} < 2^L$ gives $K$ integers below $2^L$ with $\sigma = \infty$, forcing $K \le 2^{L(1 - \delta_0 p) + o(L)}$ — killing all large cycles once $p > 20$ (with zero mention of cycles in the obstruction half).
- **Kill Switches:** Fails on $5n + 1$ (positive drift, zero decay), $\mathbb{F}_2[t]$ $5n + 1$ (zero drift, critical), and steered $m = 4$ / Test 28b maps (orbitwise entropy $\ge \delta_0$); holds on $3n - 1$ and $3n + 5$ (correct for finiteness of cycles).
- **Load-Bearing Gaps (Must Be Solved Together — Fixed $p = 2$ Is Banned Incrementalism):**
  1. **Gap #1 (Exponential Averaged Mixing):** Replacing Tao's $O_A(n^{-A})$ pointwise decay with averaged $e^{-c n}$ mixing across passes.
  2. **Gap #2 (Uniform Pass-Iteration $p \to p + 1$ up to $p \approx 20$):** After Pass 1 consumes all $L$ binary bits of $x < 2^L$, Pass $p + 1$ asks whether the deterministic multiplication/shear $T^L(E_p)$ intersects the $0.95$-dimensional admissible set $E_1$ with density $\le 2^{-\delta_0 L}$ uniformly across $p = 1, \dots, 20$.
