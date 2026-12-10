# Wave 19F — Krasikov (1989) & Krasikov–Lagarias (2003) Exact `3^k` Difference-Inequality System & World-Record Frozen-`Collatz.iter` Reach-1 Lower Bound (`π_1(N) ≥ c · N^{21/25}`, i.e. `N^{0.84}`)

## Summary

Wave 19F delivers **12 kernel-verified public theorems** in `Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **83.50 s** wall time, **4.05 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 12/12 public theorems audited via `#print axioms` as a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact pure-Python `int`/`Fraction` verification in `scripts/wave19_19f.py` (**0.85 s** wall time, **23.0 MiB** peak RSS).

Built directly on frozen `Collatz.Statement` (`Collatz.iter`) with strictly targeted pre-built Mathlib imports (zero monolithic `import Mathlib`, zero measure theory, zero continuity/limit assumptions), Wave 19F breaks past both Wave 19B's `0.78` and Applegate–Lagarias (1995)'s `0.81` to formally kernel-certify **Krasikov–Lagarias (2003)'s all-time world record `α = 21 / 25 = 84 / 100 = 0.84`** directly on frozen `Collatz.iter`:

1. **Pillar 1 — Exact Krasikov–Lagarias `3^k` Difference Identities on Frozen `Collatz.iter`:**
   - `krasikov_even_doubling_eq`: For all `k r x : ℕ` with `r < 3^k`,
     `evenReach (3^k) ((2 * r) % 3^k) x = allReach (3^k) r (x / 2)`.
   - `krasikov_odd_triple_sum_eq`: For all `k ≥ 1`, `r < 3^(k - 1)`, `x : ℕ`,
     `evenReach (3^k) (3 * r + 1) (3 * x + 1) = oddReach (3^k) r x + oddReach (3^k) (r + 3^(k - 1)) x + oddReach (3^k) (r + 2 * 3^(k - 1)) x`.
   - `krasikov_syracuse_difference_system`: Iterated `evenReach` elimination to arbitrary depth `A ≥ 1`, giving both the exact equality with remainder `evenReach` and the pure lower-bound inequality on `oddReach`.
   - `krasikov_allReach_difference_eq`: Exact 3-term finite identity directly on `allReach` with zero remainder.

2. **Pillar 2 — Exact Discrete Abel-Summation Dual-LP Soundness & Pure-Kernel `k = 11` (`0.84`) Certificate:**
   - `krasikov_dual_weighted_ineq` & `krasikov_lagarias_power_lower_bound_of_dual_cert`: General soundness theorem proving that ANY integer dual certificate `(Q, D, A, B, E, Qmax)` modulo `3^k` (`k ≥ 2`) implies an explicit power-law lower bound `nonMult3ReachCount k N ≥ (E / (D · Qmax · 2^{p/q})) · N^{p/q}` for **every** `N ≥ 2` via finite summation by parts (zero integrals, zero limits, zero floor-error loss).
   - `krasikov_lagarias_cert11_verified`: Pure-kernel `decide` verification of all **118,098** residue classes `a ∈ [1, 3^{11})` with `3 ∤ a` (`M = 3^{11} = 177,147`, `D = 10^6`, `A = 1405777`, `B = 558643`, `E = 55327`, `Qmax = 261510`) for **`α = 21 / 25 = 0.84`**.
   - `krasikov_lagarias_reach_one_power_lower_bound_84`, `krasikov_lagarias_reach_one_power_lower_bound`, `krasikov_lagarias_reach_one_power_lower_bound_84_pct`, and `krasikov_lagarias_reach_one_power_lower_bound_81`: Unconditional total and odd-only reach-1 lower bounds on frozen `Collatz.iter` in both real (`c · N^α ≤ count`) and exact natural-number (`N^p ≤ C · count^q`) forms for every `N ≥ 1`, at **`α = 21 / 25 = 84 / 100 = 0.84`** and **`α = 81 / 100 = 0.81`**.

---

## Pillar 1 — Exact `3^k` Difference Identities Directly on `Collatz.iter`

Using the canonical frozen predicate `ReachesOne n := ∃ t : ℕ, Collatz.iter t n = 1` and exact modular inverse `inv2Step k := (3^k + 1) / 2` (satisfying `2 · inv2Step k = 3^k + 1` with zero `ZMod` or Bézout overhead):

- **Even-doubling bijection (`krasikov_even_doubling_eq`):** `n ↦ 2 * n` maps `{n ∈ Icc 1 (x/2) : n % 3^k = r, ReachesOne n}` bijectively onto `{m ∈ Icc 1 x : m % 2 = 0, m % 3^k = (2 * r) % 3^k, ReachesOne m}`, since `ReachesOne (2 * n) ↔ ReachesOne n` for `1 ≤ n` and `gcd(2, 3^k) = 1`.
- **Odd triple-sum bijection (`krasikov_odd_triple_sum_eq`):** `m ↦ 3 * m + 1` maps `{m ∈ Icc 1 x : m % 2 = 1, m % 3^(k-1) = r, ReachesOne m}` bijectively onto `{n ∈ Icc 1 (3*x+1) : n % 2 = 0, n % 3^k = 3*r + 1, ReachesOne n}` (noting `m = 1 ↦ 4` satisfies `ReachesOne 1` and `ReachesOne 4`, and every even `n ≡ 1 (mod 3)` satisfies `n ≥ 4`), and partitioning `m % 3^(k-1) = r` into the 3 disjoint lifts `r, r + 3^(k-1), r + 2 * 3^(k-1) (mod 3^k)` yields the exact sum of three `oddReach` counts.
- **Iterated Syracuse unrolling (`krasikov_syracuse_difference_system`) & 3-term `allReach` equation (`krasikov_allReach_difference_eq`):** Combining the two bijections yields both the arbitrary-depth Syracuse unrolling with exact `evenReach` remainder and the remainder-free 3-term identity on `allReach`:
  $$A_{(3r+1)/2}\!\left(\left\lfloor \frac{3x+1}{2} \right\rfloor\right) + \sum_{j=0}^{2} A_{(r + j \cdot 3^{k-1})/2}\!\left(\left\lfloor \frac{x}{2} \right\rfloor\right) = \sum_{j=0}^{2} A_{r + j \cdot 3^{k-1}}(x).$$

---

## Pillar 2 — Dual-LP Formulation, Discrete Abel Summation & `k = 11` (`0.84`) Kernel Verification

### 1. Eliminating `min`-Collapse Loss via the Nonlinear Perron–Frobenius Dual

On the `|R_k| = 2 · 3^{k-1}` residue classes `R_k = {a < 3^k : 3 ∤ a}`, every nonnegative weight function `Q : R_k → ℕ` defines `μ_r := min(Q_r, Q_{r + 3^{k-1}}, Q_{r + 2 · 3^{k-1}})` for `r ∈ R_{k-1}` and
$$M_a := \begin{cases} \mu_r & \text{if } (2a) \bmod 3^k = 3r + 1 \text{ with } r \in R_{k-1}, \\ 0 & \text{otherwise.} \end{cases}$$
Because `Q_a ≥ μ_{a mod 3^{k-1}}` and `oddReach ≥ 0`, reindexing `evenReach` via `a ↦ (2a) mod 3^k` yields the **exact pointwise additive `ℕ` inequality (`krasikov_dual_weighted_ineq`)** for every `x ∈ ℕ`:
$$\sum_{a \in R_k} M_a \cdot A_a\!\left(\left\lfloor \frac{3x+1}{2} \right\rfloor\right) + \sum_{a \in R_k} Q_{(2a) \bmod 3^k} \cdot A_a\!\left(\left\lfloor \frac{x}{2} \right\rfloor\right) \le \sum_{a \in R_k} Q_a \cdot A_a(x).$$

A Farkas/dual certificate for exponent `α = p / q` is simply a strictly positive vector `Q : R_k → ℕ` bounded by `Qmax` satisfying the nonlinear Perron–Frobenius super-eigenvector inequality:
$$D \cdot Q_a + E \le A \cdot M_a + B \cdot Q_{(2a) \bmod 3^k} \qquad (\forall a \in R_k),$$
together with the two scalar integer power bounds `A^q · 2^p ≤ D^q · 3^p` (`A / D ≤ (3/2)^α`) and `B^q · 2^p ≤ D^q` (`B / D ≤ 2^{-α}`).

### 2. Zero-Floor-Loss Proof via Discrete Abel Summation (`krasikov_lagarias_power_lower_bound_of_dual_cert`)

Multiplying `krasikov_dual_weighted_ineq` by the nonnegative telescoping weight `W(x) - W(x + 1)` with `W(n) = n^{-α}` and summing over `x ∈ Icc 1 N` (`N ≥ 2`), exact finite summation by parts (`abel_sum_monotone`) with increments `ΔA_a(u) = A_a(u) - A_a(u - 1) ≥ 0` yields three crucial exact cancellations:

1. **Exact `W(N + 1)` boundary cancellation:** The boundary terms `-W(N + 1) · (∑ M_a A_a((3N+1)/2) + ∑ Q_{2a} A_a(N/2) - ∑ Q_a A_a(N))` drop out with the **favorable sign** by applying `krasikov_dual_weighted_ineq` directly at `x = N`.
2. **Exact `u ≡ 2 (mod 3)` floor bonus (zero floor error for EVERY `u ≥ 1`):** For `g_1(x) = ⌊(3x + 1)/2⌋`, the exact threshold inverse is `xmin(u) = ⌊(2u + 1)/3⌋`. Whenever `M_a > 0`, we have `(2a) mod 3^k ≡ 1 (mod 3)`, which forces **`a ≡ 2 (mod 3)`**. Since `ΔA_a(u)` vanishes unless `u ≡ a (mod 3^k)`, every active increment has `u ≡ 2 (mod 3)`, so
   $$3 \cdot \left\lfloor \frac{2u + 1}{3} \right\rfloor = 2u - 1 < 2u \implies W\!\left(\left\lfloor \frac{2u + 1}{3} \right\rfloor\right) > \left(\frac{3}{2}\right)^\alpha W(u).$$
   Meanwhile `W(2u) = 2^{-α} W(u)` is exact. Hence **every** bulk term `u ∈ Icc 1 (N/2)` is lower-bounded by `(E / D) · ΔA_a(u) · W(u) ≥ 0` with **no `X_0` threshold and no asymptotic limit**.
3. **Single-point anchor at `(a = 1, u = 1)`:** Since `1 ∈ R_k` and `ReachesOne 1` holds (`Collatz.iter 0 1 = 1`), `ΔA_1(1) · W(1) = 1`, yielding
   $$\frac{E}{D} \le Q_{\max} \cdot 2^\alpha N^{-\alpha} \cdot \mathrm{nonMult3ReachCount}(k, N)$$
   for every `N ≥ 2`. The odd-only lower bound follows in three elementary lines from the `k = 1` identities: `nonMult3ReachCount k (N / 2) = A_1^{(3)}(N/2) + A_2^{(3)}(N/2) ≤ 2 · A_2^{(3)}(2 · (N/2)) ≤ 2 · A_2^{(3)}((3N+1)/2) = 2 · evenReach 3 1 (3N+1) = 2 · reachOneOddCount N`.

### 3. Exact `k = 2 .. 11` Krasikov–Lagarias Frontier

| Level `k` | Modulus `M = 3^k` | Classes `\|R_k\|` | Optimal LP threshold `α*(k)` | Verified integer cert (`scripts/wave19_19f.py` / Lean) |
|---:|---:|---:|---:|---|
| 2 | 9 | 6 | `0.436589` | `43/100 = 0.43` (pure Python exact int; matches Krasikov 1989) |
| 3 | 27 | 18 | `0.611252` | `61/100 = 0.61` (pure Python exact int) |
| 4 | 81 | 54 | `0.689108` | `68/100 = 0.68` (pure Python exact int) |
| 5 | 243 | 162 | `0.733588` | `73/100 = 0.73` (pure Python exact int) |
| 6 | 729 | 486 | `0.760820` | `76/100 = 0.76` (pure Python exact int) |
| 7 | 2,187 | 1,458 | `0.782574` | `78/100 = 0.78` (pure Python exact int) |
| 8 | 6,561 | 4,374 | `0.803198` | `80/100 = 0.80` (pure Python exact int) |
| 9 | 19,683 | 13,122 | `0.816832` | surpasses `0.81` (`81/100`, `163/200`) |
| 10 | 59,049 | 39,366 | `0.829546` | surpasses `0.82` (`41/50`, `33/40`) |
| **11** | **177,147** | **118,098** | **`0.841758`** | **`21/25 = 84/100 = 0.84` (Lean 4 kernel `by decide` + pure Python exact int!)** |

The optimal thresholds match Krasikov–Lagarias (2003, Table 1 & Theorem 1.1: `k = 2..6` `0.4365, 0.6112, 0.6891, 0.7335, 0.7608`, and `k = 11` `≈ 0.84175`) across the entire frontier.

### 4. Kernel-Engineering Breakthrough Making `k = 11` (`118,098` Classes) Verify in `83.5 s`

Naively checking `118,098` residue classes via `match r % 3` on an inductive tree in Lean 4's kernel would exceed 20 minutes. Three pure-kernel optimizations (zero `native_decide`) yielded a >300x speedup:
1. **Kernel-primitive `Nat.beq` / `Nat.ble` + `Bool` matching** instead of `Nat.casesOn` (`16x` speedup on tree lookups).
2. **27-entry base-`2^18` packed `Nat` leaves (`4,374` depth-5 leaves split across 18 subtrees `sub_b_d0_d1`):** compacts all `118,098` 18-bit weights (`Q ∈ [1500, 261510]`) into 689 KB with `< 2s` elaboration.
3. **Algebraic chunk hoisting (`18x` lookup reduction):** For all `27` entries `a(i) = a_lo + 6561 · i` in a leaf, `(2 · a(i)) % 6561 = (2 · a_lo) % 6561` is invariant, so **all 27 `Q_{2a}` lookups hit a single cached chunk `c2a`**, and for active leaves all 27 `μ_r` lookups hit **only 3 cached chunks `mc0, mc1, mc2`** (`8,748` total tree lookups instead of `157,464`).

---

## Verification & Proof-Audit Summary

- **Lean 4 kernel check:**
  `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean`
  - Exit status: `0` (zero errors, zero warnings)
  - Wall clock time: `83.50 s` (`1:23.50`, `<= 90 s` target)
  - Peak RSS: `4,242,620 KiB` (`4.05 GiB`, `<= 8 GiB` target)
  - Public theorems: **12**, all audited at EOF via `#print axioms` as exact subsets of `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Exact Python audit:**
  `timeout 30 /usr/bin/time -f "wall=%es rss=%MKB" python3 scripts/wave19_19f.py`
  - Exit status: `0`
  - Wall clock time: `0.85 s` (`< 15 s` target), peak RSS `23.0 MiB` (`< 200 MiB` target)
  - Independently parses and verifies all `118,098` `k = 11` certificate entries directly from `Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean` in exact Python `int` arithmetic, together with Pillar 1 identities (`k = 1..3`), discrete Abel summation (`Fraction`), and exact integer dual certificates for `k = 2..8`.
