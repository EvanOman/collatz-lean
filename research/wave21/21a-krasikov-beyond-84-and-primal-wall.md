# Wave 21A — Surpassing Krasikov–Lagarias (2003)'s `0.84` Record (`α = 17 / 20 = 0.85` at Level `k = 12`) & Exact Primal Weak-Duality Ceiling on `3^k` Difference-Inequality LPs

## Summary

Wave 21A delivers **13 kernel-verified public theorems** in `Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean`, backed by a zero-import packed certificate core (`Collatz/Wave21/Krasikov12Core.lean`), **18 pure-core verification shards** (`Collatz/Wave21/Krasikov12Shards/Shard00.lean`–`Shard17.lean`), and pure-Python exact `int`/`Fraction` verification in `scripts/wave21_21a.py` (**0.41 s** wall time, **31.5 MiB** peak RSS):

- **`Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean`:** Verified via single-file `lake env lean` under `MemoryMax=12G` in **54.40 s** wall time and **5.69 GiB** peak RSS (`5,964,644 KB`), exit status `0`, zero warnings, zero `sorry` / `admit` / `native_decide` / custom `axiom`, strictly targeted pre-built imports (zero monolithic `import Mathlib`), and all **13/13** public theorems audited via EOF `#print axioms` as `[propext, Classical.choice, Quot.sound]`.
- **`Collatz/Wave21/Krasikov12Core.lean`:** Zero-import Lean 4 core module verified in **8.89 s** wall time and **0.87 GiB** peak RSS (`914,800 KB`), exit status `0`, zero warnings.
- **`Collatz/Wave21/Krasikov12Shards/Shard00.lean`–`Shard17.lean`:** 18 pure-core shards (importing only `Collatz.Wave21.Krasikov12Core`, zero Mathlib), each verified via `decide +kernel` under `MemoryMax=12G` in **6.91 s – 13.59 s** wall time and **1.05 – 1.61 GiB** peak RSS, exit status `0`, zero warnings.

Built directly on frozen `Collatz.Statement` (`Collatz.iter`) and Wave 19F (`Collatz.Wave19.KrasikovLagariasLPAndReachOne81`), Wave 21A achieves two complementary milestones:

1. **Pillar 1 — Breaking Strictly Past `0.84` to `α = 17 / 20 = 0.85` Directly on Frozen `Collatz.iter`:**
   - Certifies all **354,294** non-multiple-of-3 residue classes modulo `3^12 = 531,441` (`krasikov_lagarias_cert12_verified`) with exact integer parameters `D = 1,000,000`, `A = 1,411,489`, `B = 554,784`, `E = 244,704`, `Qmax = 259,602 < 2^18`.
   - Instantiates Wave 19F's discrete Abel-summation soundness theorem (`krasikov_lagarias_power_lower_bound_of_dual_cert`) to prove **`krasikov_lagarias_beyond_84_reach_one`** and **`krasikov_lagarias_reach_one_power_lower_bound_85`**:
     $$\frac{21}{25} < \frac{17}{20}, \qquad \exists c > 0,\ \forall N \ge 1,\quad c \cdot N^{17/20} \le \pi_1(N) \quad (\text{total and odd-only}),$$
     $$\exists C > 0,\ \forall N \ge 1,\quad N^{17} \le C \cdot \pi_1(N)^{20} \quad (\text{total and odd-only}).$$

2. **Pillar 2 — Exact Primal Weak-Duality Ceiling Theorem & Universal All-`k` Wall:**
   - **`krasikov_dual_cert_weak_duality`:** General primal weak-duality obstruction ruling out `HasKrasikovDualCert k α` for any level `k ≥ 2` and real `α` whenever a positive-mass nonnegative vector `v` and triple-split weights `s` satisfy `(3/2)^α · s(c % 3^(k-1), c / 3^(k-1)) + 2^(-α) · v(2^(-1) c mod 3^k) ≤ v(c)` on `nonMult3Set k`.
   - **`krasikov_dual_cert_weak_duality_interval`:** Convexity lift of a deterministic integer primal witness `(j*, v)` verified at both endpoints `[b₁, b₂]`, ruling out every real `α ∈ [b₁, b₂]` continuously.
   - **`krasikov_lp_all_k_primal_ceiling_one_to_two` & `krasikov_lp_all_k_strictly_below_one`:** Universal ALL-`k` (`∀ k ≥ 2`) impossibility: the uniform witness `v ≡ 1, s ≡ 1/3` proves purely via LP weak duality that NO level `k ≥ 2` can certify ANY real `α ∈ [1, 2]` (since `(3/2)^1 / 3 + 2^(-1) = 1` and `(3/2)^2 / 3 + 2^(-2) = 1`, convex on `[1, 2]`), and combining with Wave 19F soundness rules out EVERY rational `p / q ≥ 1` at EVERY level `k ≥ 2`.
   - **`krasikov_lp_ceiling_k2`..`krasikov_lp_ceiling_k5` & `krasikov_lp_level_ceilings_certified`:** 17 kernel-certified deterministic integer sub-interval primal witnesses tightly bracketing the optimal LP thresholds `α*(k)` from above:
     - `k = 2` (`mod 9`): no dual cert for `α ∈ [0.44, 2]` or any rational `p/q ≥ 44/100` (vs `α*(2) ≈ 0.4366`);
     - `k = 3` (`mod 27`): no dual cert for `α ∈ [0.62, 2]` or any rational `p/q ≥ 62/100` (vs `α*(3) ≈ 0.6113`);
     - `k = 4` (`mod 81`): no dual cert for `α ∈ [0.69, 2]` or any rational `p/q ≥ 69/100` (vs `α*(4) ≈ 0.6891`);
     - `k = 5` (`mod 243`): no dual cert for `α ∈ [0.74, 2]` or any rational `p/q ≥ 74/100` (vs `α*(5) ≈ 0.7336`).

---

## Pillar 1 — Level `k = 12` (`α = 17 / 20 = 0.85`) Dual-LP Certificate & Sharded Kernel Architecture

### 1. Extended Krasikov–Lagarias `3^k` LP Frontier (`k = 2 .. 13`)

Extending the nonlinear Perron–Frobenius spectral computation of Wave 19F (`k = 2..11`) through `k = 13` reveals that **level `k = 12` (`M = 3^{12} = 531,441`, `|R_{12}| = 354,294`) crosses `17 / 20 = 0.85` with comfortable margin (`+0.003136`)**:

| Level `k` | Modulus `M = 3^k` | Classes `\|R_k\|` | Optimal LP threshold `α*(k)` | Dual Lower Cert / Primal Upper Wall |
|---:|---:|---:|---:|---|
| 2 | 9 | 6 | `0.43658840` | `0.43` (dual OK) `< α*(2) <` **`0.44` (Lean primal wall)** |
| 3 | 27 | 18 | `0.61126219` | `0.61` (dual OK) `< α*(3) <` **`0.62` (Lean primal wall)** |
| 4 | 81 | 54 | `0.68910892` | `0.68` (dual OK) `< α*(4) <` **`0.69` (Lean primal wall)** |
| 5 | 243 | 162 | `0.73357985` | `0.73` (dual OK) `< α*(5) <` **`0.74` (Lean primal wall)** |
| 6 | 729 | 486 | `0.76081881` | `0.76` (pure Python exact dual OK) |
| 7 | 2,187 | 1,458 | `0.78256871` | `0.78` (pure Python exact dual OK) |
| 8 | 6,561 | 4,374 | `0.80319686` | `0.80` (pure Python exact dual OK) |
| 9 | 19,683 | 13,122 | `0.81683106` | surpasses `0.81` |
| 10 | 59,049 | 39,366 | `0.82954625` | surpasses `0.82` |
| 11 | 177,147 | 118,098 | `0.84175660` | **`21/25 = 0.84`** (Wave 19F Lean kernel certified) |
| **12** | **531,441** | **354,294** | **`0.85313627`** | **`17/20 = 0.85` (Wave 21A Lean kernel certified!)** |
| 13 | 1,594,323 | 1,062,882 | `0.86300578` | numerical frontier (`> 0.86`) |

### 2. Exact `k = 12` Integer Certificate Parameters (`α = 17 / 20 = 0.85`)

At `α = 17 / 20 = 0.85` with `D = 1,000,000`:
- `A = 1,411,489` satisfies `1411489^{20} · 2^{17} ≤ 1000000^{20} · 3^{17}` (`A / D = 1.411489 ≤ (3/2)^{0.85} ≈ 1.41148923`).
- `B = 554,784` satisfies `554784^{20} · 2^{17} ≤ 1000000^{20}` (`B / D = 0.554784 ≤ 2^{-0.85} ≈ 0.55478474`).
- The nonlinear Perron–Frobenius eigenvector has spectral radius `λ ≈ 1.00084494 > 1` and dynamic range `max(Q) / min(Q) ≈ 259.6016`.
- Scaling `min(Q) = 1000` yields integer weights `Q_a ∈ [1000, 259602]` — every weight fits strictly below `BASE12 = 2^{18} = 262,144` — with uniform positive slack `min_a (A · M_a + B · Q_{2a} - D · Q_a) = 244,704 = E > 0`.
- Explicit constant ratio: `E / (D · Qmax) = 244704 / (10^6 · 259602) = 2549 / 2704187500 ≈ 9.4261 × 10^{-7}`.

### 3. Hoisted-Chunk Pure-Core Sharded Verification (`Krasikov12Core` + `Shard00..17`)

Since `3^{12} = 531,441 = 19,683 × 27 = 3^9 × 27` and `3^{11} = 177,147 = 9 × 19,683`:
- Every leaf packs `27` 18-bit weights (`a = a_lo + 19683 · i`, `i = 0..26`) into a single `486`-bit `Nat`, giving `13,122` leaves split across `18` depth-6 ternary subtrees `sub12_b_d0_d1` (`729` leaves = `19,683` residue classes per subtree, indexed by `b ∈ {1, 2}`, `d0, d1 ∈ {0, 1, 2}`).
- Algebraic chunk hoisting reduces all `27` `Q_{2a}` lookups per leaf to **1 cached chunk `c2a = getChunk12 ((2 * a_lo) % 19683)`**, and all `27` active `μ_r` lookups to **3 cached chunks `mc0, mc1, mc2`** at `r_base, r_base + 6561, r_base + 13122` (with `r, r + 3^{11}, r + 2 · 3^{11}` inside the same chunk at slots `j/3, j/3 + 9, j/3 + 18`).
- Separating the pure-core data table (`Collatz/Wave21/Krasikov12Core.lean`, zero imports, `8.89 s`, `0.87 GiB`) from the 18 shard verification files (`Collatz/Wave21/Krasikov12Shards/Shard00..17.lean`, each proving one `ok12_b_d0_d1` via `by decide +kernel` in `6.91–13.59 s` and `1.05–1.61 GiB`) keeps every single file well below `60 s` and `6 GiB` RSS while maintaining 100% pure-kernel trust (zero `native_decide`).

---

## Pillar 2 — Primal Weak-Duality Obstruction & Universal All-`k` Ceiling

### 1. Exact Weak Duality (`krasikov_dual_cert_weak_duality`)

Let `HasKrasikovDualCert k α` assert the existence of integer weights `Q : ℕ → ℕ` and `D, E > 0`, `A, B : ℕ` with `A / D ≤ (3/2)^α`, `B / D ≤ 2^{-α}`, and
$$D \cdot Q_a + E \le A \cdot \mathrm{dualM}(k, Q, a) + B \cdot Q_{(2a) \bmod 3^k} \qquad (\forall a \in R_k).$$
Given any nonnegative primal vector `v : R_k → ℝ` with `∑_{c ∈ R_k} v_c > 0` and nonnegative triple-split weights `s_{r, j} ≥ 0` (`r ∈ R_{k-1}, j ∈ {0, 1, 2}`) covering `v_{a(r)} ≤ s_{r, 0} + s_{r, 1} + s_{r, 2}` (where `a(r) = (2^{-1}(3r + 1)) mod 3^k`), multiplying the divided dual inequality by `v_a ≥ 0`, summing over `a ∈ R_k`, and reindexing via the exact bijections `r ↦ a(r)`, `(r, j) ↦ r + j · 3^{k-1}`, and `a ↦ (2a) mod 3^k` yields:
$$\sum_{c \in R_k} v_c Q_c + \frac{E}{D} \sum_{c \in R_k} v_c \le \sum_{c \in R_k} \left[\left(\frac{3}{2}\right)^\alpha s_{c \bmod 3^{k-1},\; \lfloor c / 3^{k-1} \rfloor} + 2^{-\alpha} v_{(2^{-1} c) \bmod 3^k}\right] Q_c.$$
Whenever the bracket is `≤ v_c` for every `c ∈ R_k`, this forces `(E / D) ∑_{c ∈ R_k} v_c ≤ 0`, contradicting `E > 0` and `∑ v_c > 0`.

### 2. Universal All-`k` Ceiling (`α < 1` for EVERY `k ≥ 2`)

Choosing the **uniform primal witness** `v_c ≡ 1` and `s_{r, j} ≡ 1 / 3` gives, for EVERY level `k ≥ 2` and EVERY `c ∈ R_k`:
$$f(\alpha) := \frac{1}{3} \left(\frac{3}{2}\right)^\alpha + 2^{-\alpha}.$$
Direct evaluation gives **`f(1) = 1/2 + 1/2 = 1`** and **`f(2) = 3/4 + 1/4 = 1`**. By convexity of `α ↦ a^α` (`rpow_convex_comb`, proved elementarily from `Real.log_le_sub_one_of_pos`), **`f(α) ≤ 1` for every real `α ∈ [1, 2]`**, proving `krasikov_lp_all_k_primal_ceiling_one_to_two` purely by LP weak duality with zero dependence on Collatz orbit dynamics.

Furthermore, for any rational `p / q > 1`, Wave 19F's soundness theorem `krasikov_lagarias_power_lower_bound_of_dual_cert` would force `c · N^{p/q} ≤ nonMult3ReachCount k N ≤ N` for all `N ≥ 2`, contradicting `N = C + 2` in the integer form `N^p ≤ C · N^q`. Combining both yields **`krasikov_lp_all_k_strictly_below_one`**: NO level `k ≥ 2` can certify ANY rational exponent `p / q ≥ 1`.

*(Note on lifted `mod 3^m` witnesses with uniform split `w = 1/3`: for any `m ≥ 1`, the lifted linear operator `(L_m V)(c) = ((3/2)^β / 3) V(a_m(c mod 3^{m-1})) + 2^{-β} V(2^{-1} c mod 3^m)` has constant row sums `f(β)`, so its Perron–Frobenius eigenvalue is identically `f(β) > 1` for all `β < 1` and equals `1` at `β = 1`. Beating `β = 1` therefore genuinely requires non-uniform triple-split policies `s_{r, j}` that exploit the top base-3 digit `⌊c / 3^{k-1}⌋` at finite level `k`.)*

### 3. Continuous-Interval Deterministic Primal Witnesses for `k = 2, 3, 4, 5`

For a fixed level `k` and exponent sub-interval `[b₁, b₂] ⊆ (α*(k), 1]`, selecting the deterministic policy `j*(r) = argmin_j Q^*_{r + j · 3^{k-1}}` at the midpoint and iterating the nonlinear Neumann map `v_{t+1}(c) = 1 + max(L_{j*}(b₁)^T v_t(c), L_{j*}(b₂)^T v_t(c))` yields a compact integer vector `v` satisfying the primal inequality at **both** rational endpoints `b₁` and `b₂` simultaneously. By `krasikov_dual_cert_weak_duality_interval` (convexity of `(3/2)^α` and `2^{-α}`), **17 tiny integer witnesses** partition and continuously cover `[β_k, 1]` for all four levels:

- **`k = 2` (`mod 9`, `α*(2) ≈ 0.4366`):** 4 witnesses covering `[11/25, 12/25] ∪ [12/25, 3/5] ∪ [3/5, 4/5] ∪ [4/5, 1] = [0.44, 1]` (`max v ≤ 1,685`).
- **`k = 3` (`mod 27`, `α*(3) ≈ 0.6113`):** 3 witnesses covering `[31/50, 33/50] ∪ [33/50, 4/5] ∪ [4/5, 1] = [0.62, 1]` (`max v ≤ 1,218`).
- **`k = 4` (`mod 81`, `α*(4) ≈ 0.6891`):** 5 witnesses covering `[69/100, 173/250] ∪ [173/250, 7/10] ∪ [7/10, 3/4] ∪ [3/4, 17/20] ∪ [17/20, 1] = [0.69, 1]` (`max v ≤ 167,054`).
- **`k = 5` (`mod 243`, `α*(5) ≈ 0.7336`):** 5 witnesses covering `[37/50, 3/4] ∪ [3/4, 19/25] ∪ [19/25, 41/50] ∪ [41/50, 9/10] ∪ [9/10, 1] = [0.74, 1]` (`max v ≤ 36,468`).

---

## Verification & Proof-Audit Summary

- **Main Lean 4 module (`Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean`):**
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean -o .lake/build/lib/lean/Collatz/Wave21/KrasikovBeyond84AndPrimalWall.olean Collatz/Wave21/KrasikovBeyond84AndPrimalWall.lean`
  - Exit status: `0` (zero errors, zero warnings)
  - Wall time: **54.40 s** (`<= 90 s`), Peak RSS: **5,964,644 KB = 5.69 GiB** (`<= 6 GiB`)
  - Public theorems: **13** (all 13 audited by EOF `#print axioms`, every theorem strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry` / `admit` / `native_decide` / custom `axiom`)
- **Zero-import certificate core (`Collatz/Wave21/Krasikov12Core.lean`):**
  - Exit status: `0` (zero warnings), Wall time: **8.89 s**, Peak RSS: **914,800 KB = 0.87 GiB**
- **18 pure-core shards (`Collatz/Wave21/Krasikov12Shards/Shard00.lean`–`Shard17.lean`):**
  - All 18 exit status: `0` (zero warnings)
  - Inactive shards (`Shard00..08`, `Shard12..14`): **6.91 s – 7.77 s**, **1.05 GiB** peak RSS
  - Active shards (`Shard09..11`, `Shard15..17`): **12.56 s – 13.59 s**, **1.61 GiB** peak RSS
- **Pure-Python exact verifier (`scripts/wave21_21a.py`):**
  - Command: `timeout 30 /usr/bin/time -v python3 scripts/wave21_21a.py`
  - Exit status: `0`, Wall time: **0.41 s**, Peak RSS: **32,216 KB = 31.5 MiB**
  - Independently parses and verifies in exact `int`/`Fraction` arithmetic all `354,294` `k = 12` residue classes from `Krasikov12Core.lean`, all 18 shard signatures, the universal all-`k` uniform witness, all 17 sub-interval primal witnesses (`68` exact endpoint power checks) from `KrasikovBeyond84AndPrimalWall.lean`, and the `k = 2..5` dual-vs-primal brackets.
