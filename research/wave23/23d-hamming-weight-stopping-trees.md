# Wave 23D — Exact Binary-Extension Popcount Stopping-Time Trees, Unconditional Hamming-Weight Cycle/Divergence Floors & `3n ± 1` / `5n + 1` Separation

## Status & Verification

- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing in this module proves or refutes `Collatz.Conjecture`. The finite stopping-time theorems apply unconditionally across all `n ∈ ℕ` (`1 < n`) of bounded binary Hamming weight `popcount n ≤ 6`; extending to arbitrary `w : ℕ` is formally equivalent to `Collatz.Conjecture` (`finite_stopping_time_all_iff_collatz`), and the exception tree `|E_w|` grows exponentially (`~17.4×` per bit at `w = 5, 6, 7`).
- **Lean module:** `Collatz/Wave23/HammingWeightStoppingAndBranching.lean` — **68 public theorems, 21 public definitions/inductives** (zero shards).
- **Single-file build (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean`):** **31.50 s** wall (`0:31.50`), **2.96 GiB** (`3,104,268` KiB) peak RSS, **0 errors, 0 warnings**.
- **Axiom audit:** Zero `sorry`, `admit`, `native_decide`, or custom `axiom`. EOF `#print axioms` executed on all **68 public theorems**: every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Import discipline:** Targeted imports only (`Collatz.Statement`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`; zero monolithic `import Mathlib`).
- **Companion script:** `scripts/wave23_23d.py` — exact Python `int` tree explorer, census generator, Lean `StopTree` emitter, and control-map verifier (`2.02 s` up to `w = 7`, `< 200 MiB` RAM).
- **Repo integration:** Standalone Wave 23D module; no existing repository files modified.

---

## Core Mathematical Mechanism

### 1. Exact Binary-Extension Stopping-Time Lifting on Frozen `Collatz.iter`

Define the standard Terras shortcut step `terrasStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`, its `S`-fold iterate `terrasIter S n`, and odd-step counter `terrasOddCount S n`. Because every even Terras step consumes `1` Collatz step and `1` factor of `2`, while every odd Terras step consumes `2` Collatz steps (`3n + 1` followed by its mandatory halving `(3n + 1)/2`) and `1` factor of `2`, frozen `Collatz.iter` satisfies two unconditional identities for all `S, q, r : ℕ`:

```
collatz_iter_terras       : Collatz.iter (S + K) r = terrasIter S r
collatz_iter_add_mul_pow2 : Collatz.iter (S + K) (q * 2^S + r) = 3^K * q + Collatz.iter (S + K) r
```

where `K = terrasOddCount S r`. Notice there are **zero side conditions** on `S`, `q`, or `r`.

Setting `q = 2^(a - S)` for any `a ≥ S` yields **`stopping_time_lift_add_pow2`**: whenever `3^K < 2^S` and `Collatz.iter (S + K) r ≤ r` (captured by `LiftDropsAt S r`), **every** binary extension `2^a + r` with `a ≥ S` (all the way to `∞`) follows the exact same parity vector for `S + K` steps and strictly drops:

```
Collatz.iter (S + K) (2^a + r) = 3^K * 2^(a - S) + Collatz.iter (S + K) r < 2^a + r
```

Crucially, `r = 1` itself satisfies `LiftDropsAt 2 1` (`K = 1`, `S = 2`, `3^1 < 2^2`, `Collatz.iter 3 1 = 1 ≤ 1`), which handles all `2^a + 1` (`a ≥ 2`) inside the exact same mechanism without any special case.

### 2. Recursive Finite-Tree Reduction (`popcount_tree_reduction` & `checkTree_sound`)

Define `LiftCovered T x` to mean `∃ S q r, 0 < q ∧ x = q * 2^S + r ∧ LiftDropsAt S r ∧ S + terrasOddCount S r ≤ T`. Any `LiftCovered T r` is **upward-closed** under adding any higher `1`-bit `2^a` with `r < 2^a` (`LiftCovered.add_pow2`), because `2^S ≤ q * 2^S ≤ r < 2^a` forces `S < a`, hence `2^a + r = (2^(a - S) + q) * 2^S + r`.

Therefore, for every odd `x` of binary Hamming weight `w + 1`, splitting off its top `1`-bit `x = 2^a + r` (`r < 2^a`, `r` odd of weight `w`, `bitLen r ≤ a`) yields the **Recursive Finite-Tree Reduction Theorem (`popcount_tree_reduction`)**:

- Either `r` is already `LiftCovered T r`, so `x` is automatically `LiftCovered T x`,
- Or `r` lies in the finite weight-`w` exception set `E_w` with lifting depth `S(r)`:
  - if `a ≥ S(r)`, `x` inherits `r`'s drop (`LiftCovered T x`),
  - if `bitLen r ≤ a < S(r)`, `x` enters the **finite** child set `E_{w+1} = {2^a + r | r ∈ E_w, bitLen r ≤ a < S(r)}`.

If `S(r) ≤ bitLen r`, the child interval `[bitLen r, S(r))` is empty and the branch **terminates** permanently (the first terminating node is `r = 23 ∈ E_4`, where `bitLen 23 = 5` and `S = 5`).

### 3. Compact Reflected `StopTree` Certification (`w ≤ 6`, Zero Shards)

Instead of storing large integer literals or running membership searches, `StopTree` stores only the Terras step counts `S` in a compact tree (`L S`, `B S cs`, `BL S ss`) rooted at `r = 1` with `bitLen 1 = 1`. Passing `(r, L = bitLen r)` down recursively computes each child's bit-length as `a + 1` in `O(1)` (`bitLen_add_pow2_of_lt`) and checks every node using kernel-accelerated GMP `Nat` arithmetic (`terrasRun`, `Nat.ble`, `Nat.blt`). The entire `w ≤ 6` certificate covering all **1,898 nodes** (`112` internal lifting nodes in `E_1..E_5` + `1,786` leaves in `E_6`) occupies **120 lines (~9.5 KiB)** and kernel-verifies in a single file with zero shards.

---

## Exact Popcount Exception Tree Census (`w = 1..7`) & Certified Sharp Bounds (`w = 1..6`)

Exact census computed by `scripts/wave23_23d.py --max-weight 7` (`2.023 s`):

| `w` | `\|E_w\|` | Cumul `∑\|E_j\|` | Surviving (`S > bitLen`) | Terminated (`S ≤ bitLen`) | Growth `\|E_w\|/\|E_{w-1}\|` | `max S` | Exact `T_max(≤ w)` | Sharpness Witness `n_w` (set bits) | Kernel-Certified? |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | 1 | 1 | 1 | 0 | — | 2 | **1** | `2` (`[1]`) | **YES** |
| 2 | 1 | 2 | 1 | 0 | `1.00×` | 4 | **6** | `3` (`[0, 1]`) | **YES** |
| 3 | 2 | 4 | 2 | 0 | `2.00×` | 7 | **11** | `7` (`[0, 1, 2]`) | **YES** |
| 4 | 5 | 9 | 4 | 1 | `2.50×` | 59 | **96** | `27` (`[0, 1, 3, 4]`) | **YES** |
| 5 | 103 | 112 | 101 | 2 | `20.60×` | 137 | **223** | `549,755,813,915 = 2^39 + 27` (`[0, 1, 3, 4, 39]`) | **YES** |
| 6 | 1,786 | 1,898 | 1,697 | 89 | `17.34×` | 214 | **349** | `598,134,325,510,171 = 2^49 + 2^45 + 27` (`[0, 1, 3, 4, 45, 49]`) | **YES** |
| 7 | 31,207 | 33,105 | 29,552 | 1,655 | `17.47×` | 365 | `595` | `316,912,650,057,057,491,661,419,970,631` (`[0, 1, 2, 6, 39, 47, 98]`) | Python census only |

### Explicit Exception Levels `E_1..E_4`

- **`E_1` (1 node):** `1` (`S = 2, K = 1, t = 3, y = 1`, `1` child: `3`).
- **`E_2` (1 node):** `3` (`S = 4, K = 2, t = 6, y = 2`, `2` children: `7, 11`).
- **`E_3` (2 nodes):**
  - `7` (`S = 7, K = 4, t = 11, y = 5`, `4` children: `15, 23, 39, 71`).
  - `11` (`S = 5, K = 3, t = 8, y = 10`, `1` child: `27`).
- **`E_4` (5 nodes):**
  - `15` (`S = 7, K = 4, t = 11, y = 10`, `3` children).
  - `23` (`S = 5, K = 3, t = 8, y = 20`, **`0` children — terminates!**).
  - `39` (`S = 8, K = 5, t = 13, y = 38`, `2` children).
  - `71` (`S = 51, K = 32, t = 83, y = 61`, `44` children).
  - `27` (`S = 59, K = 37, t = 96, y = 23`, `54` children).

All six uniform stopping-time bounds `T_max(1..6) = (1, 6, 11, 96, 223, 349)` are proven **exact** (both all-`ℕ` upper bounds in `collatz_popcount_le_1..6_finite_stopping_time` and attained lower bounds in `stopping_time_bounds_sharp_le_6`).

---

## Flagship Theorems on Frozen `Collatz.iter`

1. **Unconditional All-`ℕ` Stopping-Time Bound (`collatz_popcount_le_6_finite_stopping_time`):**
   ```lean
   ∀ n : ℕ, 1 < n → popcount n ≤ 6 → ∃ t ≤ 349, Collatz.iter t n < n
   ```
   (Plus exact level-by-level theorems for `popcount n ≤ 1, 2, 3, 4, 5` with sharp bounds `1, 6, 11, 96, 223`.)
2. **Unconditional Nontrivial-Cycle Minimum Hamming-Weight Floor (`collatz_nontrivial_cycle_min_popcount_ge`):**
   For any periodic orbit (`0 < p`, `0 < x`, `Collatz.iter p x = x`, `x ∉ {1, 2, 4}` — proved equivalent to `∀ k, Collatz.iter k x ≠ 1` in `collatz_periodic_avoids_one_iff`), the minimum element `x_min` of the cycle satisfies **`7 ≤ popcount x_min`**. Zero `RawFloor`, all `n : ℕ`.
3. **Unconditional Divergent-Orbit Minimum Hamming-Weight Floor (`collatz_divergent_min_popcount_ge`):**
   For any positive `n` with unbounded orbit (`∀ M, ∃ k, M < Collatz.iter k n`), the orbit attains a minimum element `x_min` satisfying `1 < x_min`, `∀ t, x_min ≤ Collatz.iter t x_min`, and **`7 ≤ popcount x_min`** (also directly for any non-dropping start via `collatz_never_drops_popcount_ge_7`).
4. **Closed-Form Infinite Parametric Families & Mersenne Contrast:**
   - `collatz_pow2_add_1_closed_form`: `∀ a ≥ 2, iter 3 (2^a + 1) = 3 * 2^(a - 2) + 1 < 2^a + 1`
   - `collatz_pow2_add_3_closed_form`: `∀ a ≥ 4, iter 6 (2^a + 3) = 9 * 2^(a - 4) + 2 < 2^a + 3`
   - `collatz_pow2_add_7_closed_form`: `∀ a ≥ 7, iter 11 (2^a + 7) = 81 * 2^(a - 7) + 5 < 2^a + 7`
   - `collatz_pow2_add_11_closed_form`: `∀ a ≥ 5, iter 8 (2^a + 11) = 27 * 2^(a - 5) + 10 < 2^a + 11`
   - `collatz_pow2_add_27_closed_form`: `∀ a ≥ 59, iter 96 (2^a + 27) = 3^37 * 2^(a - 59) + 23 < 2^a + 27`
   - `mersenne_popcount_and_stopping_lower_bound`: for all `m : ℕ`, `popcount (2^m - 1) = m`, `Collatz.iter (2 * m) (2^m - 1) = 3^m - 1`, and `∀ t ≤ 2 * m, 2^m - 1 ≤ Collatz.iter t (2^m - 1)` — showing that zero `0`-bits (`popcount = m`) yields unbounded stopping time `> 2m`, contrasting sharply with bounded `1`-bit count.
5. **Sharp Control-Map Separation at `popcount = 2` (`popcount_two_separates_3n1_from_3n_minus_1_and_5n_plus_1`):**
   - Frozen `3n + 1` (`Collatz.iter`): every `n > 1` with `popcount n = 2` drops in `≤ 6` steps (and every `n > 1` with `popcount n ≤ 6` drops in `≤ 349` steps).
   - `3n - 1` (`iterMinus`): `popcount 5 = 2` (period-5 cycle `[5, 14, 7, 20, 10]`) and `popcount 17 = 2` (period-18 cycle `[17, 50, ..., 34]`) satisfy `∀ t, 5 ≤ iterMinus t 5` and `∀ t, 17 ≤ iterMinus t 17`.
   - `5n + 1` (`iterFive`): `popcount 17 = 2` (period-10 cycle `[17, 86, ..., 34]`) and `popcount 13 = 3` (period-10 cycle `[13, 66, ..., 26]`) satisfy `∀ t, 17 ≤ iterFive t 17` and `∀ t, 13 ≤ iterFive t 13`.

---

## Honest Epistemic Walls (`wave23d_honest_walls`)

1. **Equivalence to the full conjecture (`finite_stopping_time_all_iff_collatz`):**
   `Collatz.Conjecture ↔ ∀ w, ∀ n > 1, popcount n = w → HasFiniteStoppingTime n`. Certifying any fixed finite `W` leaves all `popcount n ≥ W + 1` open.
2. **Non-invariance of bounded popcount under stopping-time drops (`popcount_can_increase_on_drop`, `popcount_can_increase_above_six_on_drop`):**
   - For every `a ≥ 3`, `n = 2^a + 1` has `popcount n = 2` and drops in `3` steps to `3 * 2^(a - 2) + 1 < n`, whose popcount is `3 > 2`.
   - For every `a ≥ 64`, `n = 2^a + 27` has `popcount n = 5 ≤ 6` and drops in `96` steps to `3^37 * 2^(a - 59) + 23 < n`, whose popcount is `popcount (3^37) + popcount 23 = 34 + 4 = 38 ≫ 6`.
   Consequently, proving finite stopping time for `popcount n ≤ W` does **not** by itself prove `ReachesOne` for all `popcount n ≤ W`, because a single drop immediately ejects the orbit into high Hamming weight.
3. **Exponential branching wall of `|E_w|`:**
   After the initial low-weight bottleneck (`1 → 1 → 2 → 5`), the emergence of long-glide residues (`27` with `54` children and `71` with `44` children at `E_4`) causes `|E_w|` to grow by roughly `17.4×` per bit (`5 → 103 → 1,786 → 31,207`, extrapolating to `~5.4 × 10^5` at `w = 8` and `> 10^8` by `w = 10`). Finite-tree certification therefore hits an exponential wall well before reaching large weights.
