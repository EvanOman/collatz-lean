# Wave 19B — Applegate–Lagarias (1995) Power-Law Lower Bound on the Frozen `Collatz.iter` Reach-1 Set (`π_1(N) ≥ c · N^{39/50}`) & `5n + 1` Multi-Tree Control-Map Barrier

## Summary

Wave 19B delivers **12 kernel-verified public theorems** in `Collatz/Wave19/ReachOnePowerLowerBound.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **50.38 s** wall time, **7.21 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 12/12 public theorems audited via `#print axioms` as a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact integer verification in `scripts/wave19_19b.py` (**1.39 s** wall time, **17.2 MiB** peak RSS).

Built directly on Wave 18D (`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`) with strictly targeted imports (zero monolithic `import Mathlib`, zero measure theory), Wave 19B delivers two complementary results:

1. **Pillar 1 — Applegate–Lagarias (1995) Power-Law Lower Bound Directly on Frozen `Collatz.iter`:**
   - Proves a **uniform backward-tree lower bound** at exponent **`α = 39 / 50 = 0.78`** (exceeding both `3 / 4 = 0.75` and `77 / 100 = 0.77`) for EVERY odd `u ≥ 5` with `3 ∤ u` and `SyrReachesOne u`: `backTreeCount u x ≥ cTree78 · (x / u)^{39/50}` for all `x ≥ u`.
   - Instantiating at `u = 5` (`syr 5 = 1`) proves directly on the frozen target `Collatz.iter` (`ReachesOne n := ∃ k, Collatz.iter k n = 1`):
     - **`α = 39 / 50 = 0.78`:** `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c · N^{39/50}` and exact integer form `∃ C > 0, ∀ N ≥ 1, C · (reachOneCount N)^{50} ≥ N^{39}` (plus odd-only versions);
     - **`α = 77 / 100 = 0.77`:** `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c · N^{77/100}` and `∃ C > 0, ∀ N ≥ 1, C · (reachOneCount N)^{100} ≥ N^{77}`;
     - **`α = 3 / 4 = 0.75`:** `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c · N^{3/4}` and `∃ C > 0, ∀ N ≥ 1, C · (reachOneCount N)^4 ≥ N^3` (plus odd-only versions).
2. **Pillar 2 — Red-Team Control-Map Barrier on `5n + 1`:**
   - Certifies directly in Lean that `1`, `13`, and `17` lie on three pairwise-disjoint `5n + 1` Syracuse cycles `{1, 3}`, `{13, 33, 83}`, and `{17, 43, 27}`, whose basins `Basin5 1`, `Basin5 13`, and `Basin5 17` are 100% pairwise disjoint, with verified non-cycle backward-tree roots `19`, `211`, and `691`.
   - Certifies via a pure-kernel `mod 25` (`k = 2`, `a_max = 20`) backward-tree inequality that **all three** pairwise-disjoint basins simultaneously obey power-law lower bounds `≥ c · N^{1/4}` (and exact `C · (basin5Count t N)^4 ≥ N`), so at least `2 c · N^{1/4}` odd integers in `Icc 1 N` lie outside `Basin5 1` even while `Basin5 1` itself has `≥ c · N^{1/4}` elements.

---

## Pillar 1 — Applegate–Lagarias Power-Law Lower Bound on `Collatz.iter`

### Proof Architecture (Cardinality Strong Induction & Balanced Ternary-Tree DP)

1. **Exact Backward Step & Zero-Collision Disjointness (`syracuse_back_step_props`, `syracuse_backward_tree_disjoint`):**
   For any odd `u ≥ 5` and `a ≥ 1` with `3 ∣ (2^a · u - 1)`, `v := backStep a u = (2^a · u - 1) / 3` satisfies:
   - `3 · v = 2^a · u - 1 < 2^a · u` (strict multiplicative bound with **zero additive error**),
   - `v` is odd, `3 ≤ v`, and whenever `3 ∤ v` automatically **`5 ≤ v`** (closing the set of valid roots `{u ≥ 5 : Odd u, 3 ∤ u}` under all valid backward steps, with no large cutoff `U_0 > 5` needed!),
   - `syrVal v = a`, `syr v = u`, and `Collatz.iter (a + 1) v = u`.
   Defining `syrDist u` as the least `k` with `syrIter k u = 1`, every `w` with `syrIter d w = u` (`u > 1`) satisfies `syrDist w = d + syrDist u` (since `syrIter m 1 = 1` prevents passing through `1` before hitting `u`). Hence every valid child `v = backStep a u` has `syrDist v = 1 + syrDist u`, which immediately forces `u ∉ InBackTree v` and 100% pairwise disjointness across distinct valid `a₁ ≠ a₂`. In particular, for any `x ≥ u` and finite set `A` of valid exponents `a`:
   $$\forall a \in A,\quad \text{backTreeCount}(\text{backStep } a\, u, x) < \text{backTreeCount}(u, x) \quad \text{strictly},$$
   $$\sum_{a \in A} \text{backTreeCount}(\text{backStep } a\, u, x) \le \text{backTreeCount}(u, x).$$

2. **Eliminating Circularity on Contracting `a = 1` Steps via Strong Induction on `backTreeCount u x` (`reach_tree_lower_bound_of_dp_cert`):**
   A naive strong induction on `⌊x / u⌋` fails when `a = 1` because `v = (2 u - 1) / 3 < u` increases `x / v > x / u`. Instead, fixing `x` and inducting strongly on the finite cardinality `s = backTreeCount u x`:
   - **Base regime (`x < M^{k-1} · u`, where `M = 2^{16} / 3`):** `u ∈ backTreeSet u x` gives `backTreeCount u x ≥ 1 ≥ (c(u) / Cnorm) · (x / u)^α` whenever `Cnorm = cMax · (M^{k-1})^α`.
   - **Inductive regime (`M^{k-1} · u ≤ x`):** every valid child `v_a` of `u` has `backTreeCount v_a x < s` **strictly** — even for `a = 1` — and satisfies `M^{k-2} · v_a < M^{k-1} · u ≤ x`. An inner induction on precision depth `d = 0..k-2` then propagates the bottom-up DP lower bound across `dp 0, ..., dp (k - 2)` to the root inequality `B · c(u) ≤ stepSum3 w (k - 2) (dp (k - 2)) u`.

3. **Balanced Ternary-Tree (`TTree`) Pure-Kernel `k = 7` Certificate (`α = 39 / 50 = 0.78`):**
   - Residue weights mod `3^{d+1}` (on `3 ∤ r`) are stored as a pair of depth-`d` LSD-first full ternary trees (`TTable := TTree × TTree`), giving `O(d)` (`≤ 6` steps) kernel lookups and automatic modulo reduction `t.get d (r % 3^{d+1}) = t.get d r`.
   - At `k = 7` (`mod 2187`, `1458` classes), `a_max = 16`, `B = 10000`, `c_range = [769, 26303]`, pure-kernel `decide` verifies:
     - all 16 step-weight bounds `w3Cert a ^ 50 * (2 ^ a) ^ 39 ≤ 10000 ^ 50 * 3 ^ 39` (`w3[1..16] = [13719, 7990, 4653, 2709, 1578, 919, 535, 311, 181, 105, 61, 35, 20, 12, 7, 4]`),
     - all 6 intermediate DP tables `dp3_0 .. dp3_5` (728 total leaves) against `TTree.collapse` minima and 1-step sums,
     - the root inequality `10000 * c3(r) ≤ stepSum3 w3Cert 5 dp3_5 r` across all `1458` classes (split into 6 depth-5 subtrees of `243` leaves each to bound peak kernel heap).

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `syracuse_back_step_props` | For odd `u ≥ 5`, `a ≥ 1`, `3 ∣ (2^a u - 1)`: `3 v = 2^a u - 1 < 2^a u`, `v` odd, `3 ≤ v`, `3 ∤ v → 5 ≤ v`, `syrVal v = a`, `syr v = u`, `Collatz.iter (a + 1) v = u`, and reach-1 preservation. |
| `syracuse_backward_tree_disjoint` | Exact subtree inclusion, non-self-membership (`¬ InBackTree v u`), pairwise disjointness across distinct `a₁ ≠ a₂`, strict child count drop `backTreeCount (backStep a u) x < backTreeCount u x`, and disjoint sum bound `∑ backTreeCount (backStep a u) x ≤ backTreeCount u x`. |
| `reach_tree_lower_bound_of_dp_cert` | General soundness theorem: any verified `k`-level ternary-tree DP certificate yields `backTreeCount u x ≥ (c(u) / Cnorm) · (x / u)^(p / q)` for all odd `u ≥ 5` (`3 ∤ u`, `SyrReachesOne u`) and `x ≥ u`. |
| `collatz_reaches_one_odd_tree_lower_bound_78` | Uniform `α = 39 / 50 = 0.78` lower bound `backTreeCount u x ≥ cTree78 · (x / u)^{39/50}` for all odd `u ≥ 5` (`3 ∤ u`, `SyrReachesOne u`) and `x ≥ u`. |
| `collatz_reaches_one_odd_tree_lower_bound` | Uniform `α = 3 / 4 = 0.75` lower bound `backTreeCount u x ≥ cTree78 · (x / u)^{3/4}` for all odd `u ≥ 5` (`3 ∤ u`, `SyrReachesOne u`) and `x ≥ u`. |
| `collatz_reaches_one_power_lower_bound_78` | Direct on frozen `Collatz.iter`: `∃ c > 0, ∀ N ≥ 1, reachOneCount N ≥ c · N^{39/50}` and `∃ C > 0, ∀ N ≥ 1, C · (reachOneCount N)^{50} ≥ N^{39}` (plus odd-only versions). |
| `collatz_reaches_one_power_lower_bound_77` | Direct on frozen `Collatz.iter`: `α = 77 / 100 = 0.77` real and exact `ℕ` (`C · count^{100} ≥ N^{77}`) bounds for total and odd counts. |
| `collatz_reaches_one_power_lower_bound` | Iconic `α = 3 / 4 = 0.75` theorem directly on frozen `Collatz.iter`: `reachOneCount N ≥ c · N^{3/4}` and `C · (reachOneCount N)^4 ≥ N^3` (plus odd-only versions) for all `N ≥ 1`. |

---

## Pillar 2 — Red-Team Control-Map Barrier on `5n + 1`

### Three Disjoint Cycles & Simultaneous `N^{1/4}` Basins

Under `syr5 x = (5 x + 1) / 2^{v_2(5 x + 1)}`, three pairwise-disjoint finite cycles are certified directly via `twoVal_unique`:
- `C_1 = {1, 3}` (`syr5 1 = 3`, `syr5 3 = 1`), with non-cycle backward-tree root `u_1 = 19` (`syr5 19 = 3`, `5 ∤ 19`);
- `C_2 = {13, 33, 83}` (`syr5 13 = 33`, `syr5 33 = 83`, `syr5 83 = 13`), with non-cycle root `u_2 = 211` (`syr5 211 = 33`, `5 ∤ 211`);
- `C_3 = {17, 43, 27}` (`syr5 17 = 43`, `syr5 43 = 27`, `syr5 27 = 17`), with non-cycle root `u_3 = 691` (`syr5 691 = 27`, `5 ∤ 691`).

Because each `C_i` is forward-invariant under `syr5`, no node in the backward tree rooted at `u_i ∉ C_i` can re-enter `C_i`. Hence the exact distance-to-cycle `distC5 C_i` increments by `+1` on every valid `backStep5 a u = (2^a u - 1) / 5` (`5 ∣ 2^a u - 1`, `5 ∤ v`), giving 100% pairwise disjointness and strict cardinality drop inside `backTree5Set u x`. A compact 20-class `mod 25` certificate (`k = 2`, `a_max = 20`, `B = 10000`, `c5 ∈ [496, 1668]`, `base5 = [496, 590, 834, 701]`) then proves `backTree5Count u x ≥ c5Tree · (x / u)^{1/4}` uniformly across all three roots.

### Pillar 2 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `five_n_plus_one_three_disjoint_cycles` | Certifies the three `5n + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`, forward invariance, 100% pairwise disjointness of `Basin5 1`, `Basin5 13`, `Basin5 17`, and verified non-cycle roots `19`, `211`, `691`. |
| `five_n_plus_one_tree_power_lower_bound` | Uniform `β = 1 / 4` lower bound `backTree5Count u x ≥ c5Tree · (x / u)^{1/4}` for every odd `u ≥ 1` (`5 ∤ u`) outside any forward-invariant cycle `C` that reaches `C`. |
| `five_n_plus_one_three_disjoint_power_trees` | All three pairwise-disjoint basins `Basin5 1` (`N ≥ 1`), `Basin5 13` (`N ≥ 13`), and `Basin5 17` (`N ≥ 17`) simultaneously satisfy `≥ c · N^{1/4}` and exact `N ≤ C · (basin5Count t N)^4`. |
| `sublinear_reach_one_barrier_on_five_n_plus_one` | Contrasts `3n + 1` (`reachOneCount N ≥ c₃ · N^{39/50} ≥ c₃ · N^{3/4}`) against `5n + 1`, where `basin5Count 1 N ≥ c₅ · N^{1/4}` coexists with `nonBasin5OneCount N ≥ 2 c₅ · N^{1/4}` from the two disjoint nontrivial-cycle basins `Basin5 13` and `Basin5 17`. |

### Epistemic Calibration

Pillar 1 upgrades the repository's unconditional reach-1 lower bound directly on frozen `Collatz.iter` to `π_1(N) ≥ c · N^{39/50}` (`0.78`), while Pillar 2 formally proves why backward-tree branching alone cannot close the gap from any sub-linear exponent `α < 1` to `α = 1` (or exclude nontrivial cycles): on `5n + 1`, the exact same single-root backward-tree mechanism simultaneously populates at least three pairwise-disjoint power-law basins (`Basin5 1`, `Basin5 13`, and `Basin5 17`).

---

## Verification & Audit Summary

- **Python verification (`scripts/wave19_19b.py`):** exit code `0`, **1.39 s** wall time, **17.2 MiB** peak RSS (`timeout 30`). Verified `3n + 1` `k = 7` (`mod 2187`, `a_max = 16`, `B = 10000`, `α = 39 / 50`) integer DP certificate (`min_gap = 1`), `5n + 1` `k = 2` (`mod 25`, `a_max = 20`, `B = 10000`, `β = 1 / 4`) certificate (`min_gap = 1`), backward-step `Collatz.iter` bridge, and empirical counts up to `N = 5000` (`|T(5) ∩ [1..5000]| = 2353 / 2500` odd integers; `Basin5(1) = 51`, `Basin5(13) = 98`, `Basin5(17) = 19` within 200 steps).
- **Lean kernel verification (`Collatz/Wave19/ReachOnePowerLowerBound.lean`):** single-file `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean`, exit code `0`, **50.38 s** wall time, **7.21 GiB** peak RSS (`7,556,048` KiB), **0 errors**, **0 warnings**.
- **Axiom & Hygiene Audit:** all **12/12** public theorems depend solely on `[propext, Classical.choice, Quot.sound]`; zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `import Mathlib`, and zero non-public metadata.
