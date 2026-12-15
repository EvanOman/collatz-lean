# Wave 90 Synthesis & Autopsy — Continent 53 (Proof Complexity of `Cycle_{K, S}`: `NS-Collatz` & `RES-Collatz` Collapse) & Continent 54 (Prime-Transfer Flow & Coupled `ABC`) Kills (`Test 84`)

> **Epistemic Status:** **Continent 53 (Propositional Proof Complexity of `Cycle_{K, S}`) `KILLED`** (`Theorem NS-Collatz` proves `max(S - K, B - 1) ≤ deg g ≤ (S - K) + B` on the direct polynomial encoding as a control-blind subset-sum artifact, while **`Theorem RES-Collatz` collapses propositional hardness completely**: every true `Cycle_{K, S}` transition CNF admits a tree-like Resolution refutation of polynomial size `O(X* S(S + log X*)) = poly(K)` via Rhin's `X* ≤ K S^{13.3}`, refuting any meta-barrier `F10`); and **Continent 54 (Prime-Transfer Flow & Coupled `ABC`) `KILLED`** (`22` verified factored primitive `3n ± d` cycles match random integers, max `ABC` `q = 0.631`, Lag-`k` reuse law `p ∣ Q_{i, k}` verified `1,072/1,072` under `F5a`, and coupled `ABC` is vacuous) (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 84** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 53 (Proof Complexity of `Cycle_{K, S}`): **`KILLED`**

Let `F := Q(w) - D ∑ 2^j b_j`, `D = 2^S - 3^K`, `X*(K, S) := ⌊1/(2^{S/K} - 3)⌋`, `Λ := S - K log_2 3 > 0`.
1. **Encoding completeness note (`[P][C]`):** `B_m = ⌈log_2(3^K/D)⌉ + 1` is incomplete at upper convergents (`(41, 65)`: `2^{B_m} = 256 < X* = 1,192`; `(15601, 24727)`: `131,072 < 285,817,586`); soundness requires `B ≥ ⌈log_2(X* + 1)⌉` (with `x` minimal) or `B_{\mathrm{full}} = \mathrm{bitlen}(⌊Q_{\max}/D⌋)`.
2. **`Theorem NS-Collatz` (Direct Encoding Subset-Sum Artifact, `[P][C]`):** For UNSAT `F = 0, ∑ w_i = K, v^2 = v` over `char 0` (`K < S < 2K`), every Nullstellensatz refutation `1 = g F + h(∑ w - K) + ∑ r_v(v^2 - v)` obeys **`max(S - K, B - 1) ≤ deg g ≤ (S - K) + B`**. Proof via pair-subcube substitution (`w_{2l} = u_l, w_{2l+1} = 1 - u_l`) making `Q(u) = C_0 - ∑ c_l u_l` affine (`c_l > 0`) so `1/Q` has nonzero top multilinear coefficient (`(1/t)^{(m)}` constant sign). Verified mod `2^{61} - 1` across `(3, 5), (4, 7), (5, 8), (6, 10)` hitting `deg g = S - K + B_m`; linear one-hot LP & **Sherali–Adams level 2** are feasible on all five instances (via 3-item pair-subcube knapsacks). Completely control-blind (identical on UNSAT `3n - 1`, `5n + 1`, `3n + d` shapes).
3. **`Theorem RES-Collatz` (Propositional Collapse — No `F10`, `[P][C][R]`):** On the transition ripple-carry CNF encoding (`x_0 ≤ X*` odd minimum), branching on the `⌈log_2(X* + 1)⌉` bits of `x_0` + unit propagation produces a **tree-like Resolution refutation of size `O(X* · S · (S + log X*))`**. Since `X* ≤ K / (3 ln 2 · Λ)` (`≤ K S^{13.3}` by Rhin; empirically `log_K X* ≤ 2.02` through `(15601, 24727)`), **every true `Cycle_{K, S}` transition CNF has `poly(K)` refutations** in Resolution (`O(log K)` width), `PC`, `Cutting Planes`, and `Extended Frege`. Cycle hardness lives strictly in uniformity over `(K, S)`, not per-`(K, S)` propositional proof complexity.

---

## 2. Mission 2 — Continent 54 (Prime-Transfer Flow & Coupled `ABC`): **`KILLED`**

1. **Exact Factored Census (`22` verified primitive `3n ± d` cycles, `[C]`):** Across `d ∈ {±1, 5, 7, ±11, 13}` plus Wave 79's giants (`d = -467, -5137, +17021, +343, -15217`), distinct odd primes per step `|P(C)|/K` (`0.88–1.76`), radical ratio (`0.748–1.000`), and prime reuse (`0.000–0.286`) match random odd integers coprime to `3d` within sampling noise. Maximum single-triple `ABC` quality across all `22` cycles is **`0.631`** (`3n - 1` `17`-cycle; all others `≤ 0.606`, near generic `1/2`), with `q_{\mathrm{cyc}} ∈ [1.05, 1.50]`.
2. **Proof-or-Kill (`[P][C]`):**
   - Termwise `v_p(3 x_i + d) = v_p(x_{i+1})` makes the valuation balance a tautology.
   - **Lag-`k` Recurrence Law (`1,072 / 1,072` ordered reuse events):** `p ∣ x_i` and `p ∣ x_{i+k}` (`p ∤ d`) implies `p ∣ Q_{i, k}` (`k = 2` is `Test 58`'s `p ∣ 2^{a_i} + 3`; `k = K` is `D x_i = d Q_i`), which is `F5a`-type local data invariant under `d → -d`.
   - **Coupled `ABC` is vacuous:** `rad(x_i) rad(x_{i+1}) ≫_ε x_i^{1/(1+ε)}` holds outside a sparse `O(X^{1 - η/2})` powerful-part set, multiplying across `K` triples only weakens it, and `3n - 1` cycles satisfy it with `q ≤ 0.631` (`F1`).
