# Wave 29B — Zero-Density Low-Complexity Binary Steps via Benford's Law, T13 Sturmian `bitLen`-Walk Coupling, Universal Excess-Drift Sublinear-Run Refutations & Astronomical `aperSeq` Floor

**Lean module:** `Collatz/Wave29/BenfordPopcountAndCriticalDriftObstructions.lean`  
**Verification script:** `scripts/wave29_29b.py` (`0.142s` script / `0.23s` wall, exact `int` / `Fraction`, peak RSS `12.25 MB`)  
**Build & Audit:** `43.35s` (peak RSS `7.03 GB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`; **7 public theorems**, **0 errors**, **0 warnings**, **0 `sorry`/`admit`/`native_decide`/custom axioms**; every public theorem audited strictly within `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

Wave 29B deepens **Test 15 (Aperiodic Integrality Gate)** directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) across two pillars — upgrading Wave 28B's Benford leading-prefix law and T13 Sturmian windows into **asymptotic density `0` obstructions for all low-binary-complexity steps** and an **exact `< 1` `bitLen`-walk lock**, while establishing a **universal excess-drift integrality lock** that unconditionally refutes even **`O(log K)`-run** critical-drift aperiodic shadows and drives the unconditional `aperSeq` start floor **`> 2^{219}×` past Bařina's `2^{71}` verification frontier**:

1. **Pillar 1 — Zero-Density Low-`popcount`, Low-`zeroCount` & Low-`bitTransitions` Steps + Exact T13 Sturmian `bitLen`-Walk Coupling:**
   - **Unified Prefix-Monotone Benford Zero-Density Engine:** For any complexity functional `f : ℕ → ℕ` that is monotone under taking the leading `b`-bit prefix `prefix(x, b) = ⌊x / 2^{bitLen x - b}⌋` and has at most `∑_{j=0}^{B} \binom{b - 1}{j}` prefixes `w ∈ [2^{b-1}, 2^b)` with `f(w) ≤ B`, Wave 28B's exact Benford leading-prefix density `log₂(1 + 1 / w) ≤ 2 / (2^b \ln 2)` forces the asymptotic upper density of `{K : f(syrOdd x₀ K) ≤ B}` on every finite-`c_∞` divergent orbit (`Summable (syrTerm x₀)`) to be bounded by `(1 / \ln 2) · (∑_{j=0}^{B} \binom{b - 1}{j}) / 2^{b - 1} → 0` as `b → ∞`.
   - **Zero-Density Low-`popcount` Theorem (`divergent_low_popcount_zero_density`):**
     - Proves leading-prefix monotonicity `popcount (x / 2^{bitLen x - b}) ≤ popcount x`, exact prefix count `|{w ∈ [2^{b-1}, 2^b) : popcount w ≤ B}| ≤ ∑_{j=0}^{B} \binom{b - 1}{j}`, and therefore for **every** odd `x₀` with `Summable (syrTerm x₀)` and **every** `B : ℕ`:
       $$\lim_{N \to \infty} \frac{|\{K < N : \mathrm{popcount}(\mathrm{syrOdd}\, x_0\, K) \le B\}|}{N} = 0.$$
   - **Simultaneous Zero-Density Low-`zeroCount` & Low-`bitTransitions` Theorem (`divergent_low_zeros_and_transitions_zero_density`):**
     - Defining `zeroCount x := bitLen x - popcount x` (number of binary `0`-bits inside the `bitLen x` representation) and `bitTransitions x := |{i < bitLen x - 1 : testBit x i ≠ testBit x (i + 1)}|` (number of `01`/`10` run boundaries, ruling out `O(1)`-block binary numbers), we prove leading-prefix monotonicity for both and establish the exact **Gray-code injection** `w ↦ (w ⊕ ⌊w / 2⌋) - 2^{b - 1}` mapping `{w ∈ [2^{b-1}, 2^b) : bitTransitions w ≤ B}` into `{y < 2^{b-1} : popcount y ≤ B}` (and bitwise complement for `zeroCount`).
     - Consequently, on **every** odd `x₀` with `Summable (syrTerm x₀)` and **every** `B : ℕ`, **both** `{K : zeroCount (syrOdd x₀ K) ≤ B}` and `{K : bitTransitions (syrOdd x₀ K) ≤ B}` have **asymptotic natural density `0`** — sharply contrasting with `3n - 1`'s `5`-cycle (`5 → 7 → 5`), where `popcount ≤ 3`, `zeroCount ≤ 1`, and `bitTransitions ≤ 2` all hold with exact density `1`.
   - **Exact T13 Sturmian `bitLen`-Walk Coupling (`divergent_t13_sturmian_bitlen_walk_coupling`):**
     - Proves the exact integer telescoping identity on **every** odd orbit `x₀`:
       $$\mathrm{bitLen}(x_{a + L}) - \mathrm{bitLen}(x_a) = L + \mathrm{syrMsbWindow}(x_0, a, L) - (S_{a + L} - S_a).$$
     - Coupling this with Wave 28B's T13 exponential-window Sturmian agreement (`divergent_exp_t13_sturmian_windows_and_balance`), on **every** exponentially growing divergent orbit (`x_K ≥ C β^K`, `β > 1`), there exist `K₁, c_win > 0` such that for every `K ≥ K₁` there is a contiguous window `[K', K' + W')` (`K' ≥ K`, `W' ≥ c_win · β^{K / 9} ≥ c_win · β^{K / 10}`) where for **every** subwindow `[a, a + L) ⊆ [K', K' + W')`:
       1. **Exact integer Sturmian walk formula:** `bitLen (x_{a + L}) - bitLen (x_a) = L + sturmianWindow (log₂ c_∞) a L - (S_{a + L} - S_a)`;
       2. **Sub-unit `bitLen`-walk error lock:**
          $$\Bigl|\bigl(\mathrm{bitLen}(x_{a + L}) - \mathrm{bitLen}(x_a)\bigr) - \bigl(L \log_2 3 - (S_{a + L} - S_a)\bigr)\Bigr| < 1;$$
       3. **Exact `± 1` equal-length `bitLen + S` balance:** for all equal-length subwindows `[a, a + L), [b, b + L) ⊆ [K', K' + W')`,
          $$\Bigl|\bigl(\mathrm{bitLen}(x_{a + L}) + S_{a + L} - \mathrm{bitLen}(x_a) - S_a\bigr) - \bigl(\mathrm{bitLen}(x_{b + L}) + S_{b + L} - \mathrm{bitLen}(x_b) - S_b\bigr)\Bigr| \le 1.$$

2. **Pillar 2 — Universal Excess-Drift Sublinear-Run Obstruction, Unconditional Refutation of an Explicit `O(log K)`-Run Critical-Drift Shadow, Astronomical `aperSeq` Floor Past Bařina's `2^{71}` & Honest Wall:**
   - **Universal Excess-Drift Global Integrality Lock (`divergent_excess_drift_sublinear_run_obstruction`):**
     - For **every** odd `x₀` and **every** nonempty expanding valuation block `p` (`D = 3^{|p|} - 2^{S(p)} > 0`, `C = patCarry p`), combining `2^{L S(p) + 1} ≤ D x_K + C` with `log₂ x_K = E_K + log₂(syrScaled x₀ K)` (where `E_K := K log₂ 3 - S_K` is the excess drift) gives:
       - **Unconditional lock (no `c_∞ < ∞` assumed):**
         $$L \cdot S(p) + 1 \le E_K + \log_2(\mathrm{syrScaled}\, x_0\, K) + \log_2(D + C) \le E_K + \log_2\bigl((D + C) x_0\bigr) + \frac{1}{3 \ln 2} \sum_{j < K} \frac{1}{x_j}.$$
       - **Finite-`c_∞` sharp lock (`Summable (syrTerm x₀)`):**
         $$L \cdot S(p) + 1 < E_K + \log_2\bigl((D + C) c_\infty\bigr), \qquad\text{and when } 2^{S_K} \le 3^K:\quad L \cdot S(p) + 1 < E_K + \log_2(D c_\infty + C).$$
         Hence **no** finite-`c_∞` orbit can have runs `p^{L_m}` at `K_m` with `L_m S(p) - E_{K_m} → +∞` — **eliminating arbitrarily slow sublinear runs (`O(log K)`, `O(log log K)`, `O(√K)`) with zero linear-run requirement**.
       - **Unconditional divergent asymptotic cap (`IsDivergentOrbit x₀`, `c_∞ = ∞` allowed):** Using Wave 26B's subexponential Euler product (`divergent_euler_product_subexponential`), for every `ε > 0` and all sufficiently large `K`, `L · S(p) ≤ E_K + ε K`.
   - **Explicit Critical-Drift `O(log K)`-Run Aperiodic Shadow Killed 100% Unconditionally (`wave29b_kills_critical_drift_sublinear_shadow`):**
     - Define the smooth critical-drift target `critTarget k := k log₂ 3 - 2 log₂(k + 8) + 6` (`critTarget 0 = 0`, `1 < critTarget(k + 1) - critTarget k < 2`, base sequence `critBaseVal k := ⌊critTarget(k + 1)⌋ - ⌊critTarget k⌋ ∈ {1, 2}`), and overwrite the doubly-exponential windows `I_m = [K_m, K_m + 2 L_m)` (`m ≥ 3`, `K_m = 2^{2^m}`, `L_m = 2^m = log₂ K_m`) with alternating `[1, 2]^{L_m}` to form `critSubSeq : ℕ → ℕ`.
     - We prove all seven properties formally in Lean:
       1. Binary `{1, 2}` alphabet: `∀ k, critSubSeq k = 1 ∨ critSubSeq k = 2`;
       2. Exact **logarithmic** `[1, 2]`-runs `L_m = 2^m = Nat.log 2 K_m` at `K_m = 2^{2^m}` (`m ≥ 3`), with **diverging excess-drift violation margin**
          $$3 L_m - E_{K_m} \ge \frac{4}{5} \cdot 2^m - 2 m + 3 \xrightarrow{m \to \infty} +\infty;$$
       3. Strictly sublinear run fraction `L_m / K_m = 2^m / 2^{2^m} → 0` (evading Wave 26B's `0.196 K` and Wave 27B's `0.0284 K` linear caps by an unbounded factor);
       4. **Automatic `c_∞ < ∞` convergence:** `∑ 2^{critSubSum k} / 3^{k + 1} < ∞` (since `2^{critSubSum k} / 3^{k+1} ≤ (256 / 3) / (k + 8)^2`), so `Summable (syrTerm x₀)` holds **automatically** for every integer orbit realizing `critSubSeq` from any shift `K₀`!
       5. **Critical drift:** `critSubSum K / K → log₂ 3`;
       6. **Strict aperiodicity:** `∀ K₀, ∀ P ≥ 1, ∃ k, critSubSeq (K₀ + k + P) ≠ critSubSeq (K₀ + k)`;
       7. **100% Unconditional Refutation on Frozen `Collatz.iter`:**
          $$\forall x_0\, K_0 \in \mathbb{N},\quad x_0 \equiv 1 \pmod{2} \implies \neg\bigl(\forall k,\; \mathrm{syrVal}(\mathrm{syrOdd}\, x_0\, (K_0 + k)) = \mathrm{critSubSeq}\, k\bigr).$$
   - **Astronomical Unconditional `aperSeq` Floor Past Bařina's `2^{71}` (`aperSeq_forces_astronomical_start_past_barina`):**
     - Extends Wave 28B's coupled recurrence from `m ≥ 1` down to **`m = 0`** (`aperSeq 0..6 = [1, 1, 2, 1, 1, 1, 2]`, `twoVal (x_{K₀ + 1} + 5) = 5`, `q₀ % 8 = 5`, and exact starting identity `3 x₀ + 11 = 64 q₀` when `K₀ = 0`), yielding for **every** `m ≥ 0` and **every** shift `K₀`:
       $$9^{4m + 2} q_m = 2^{12m + 17} q_{m + 1} + 5, \qquad 3^{8m + 4} \;\Bigm|\; \bigl(2^{12m + 17} q_{m + 1} + 5\bigr),$$
       and the exact `M`-step product inequality `2^{6 M^2 + 11 M} q_M < 9^{2 M^2} q_0` (`M ≥ 1`).
     - At `M = 16` (`m = 0..15`), the pure product (`q₁₆ ≥ 5` alone, `2^{1712} · 5 < 9^{512} q_0`) immediately yields at `K₀ = 0`:
       $$q_0 > 2^{91} \quad(\log_2 q_0 > 91.32), \qquad x_0 > 2^{95} \quad(\log_2 x_0 > 95.74,\; > 2^{24}\times \text{Bařina's } 2^{71}).$$
     - Activating the **`3^{124}` modular lock** at `m = 15` (`3^{124} ∣ 2^{197} q₁₆ + 5` with `q₁₆ ≡ 5 (mod 8)`) forces `q₁₆ ≥ r₃ + 3^{124} = 245676923392072743738641138517873133558009508681492124144077 > 2^{197}` (since `r₃ ≡ 4 (mod 8)` and `3^{124} ≡ 1 (mod 8)`, so `r₃ + 3^{124} ≡ 5 (mod 8)` is the exact minimal admissible residue), boosting the unconditional floor by nearly **200 bits**:
       - **Arbitrary shift `K₀`:** `q₁₆ > 2^{197}`, `q₀ > 2^{286}`, `q₁ > 2^{275}`, and **`syrOdd x₀ (K₀ + 5) > 2^{292}`**;
       - **At `K₀ = 0`:** **`q₀ > 2^{286}`** and **`x₀ > 2^{290}`** (**`> 2^{219}×` past Bařina's `2^{71}`** — verified in Lean via symbolic 64-digit power certificates with zero large-exponent kernel reduction!).
     - *(Exact Python comparison: extending the same lock to its optimal single-step index `M = 33` with `3^{268}` pushes `x₀ > 2^{412.93}`, far stronger than the `H = 100` `2`-adic cylinder alone, whose `S_{100} = 145` gives only a 145-bit residue.)*
   - **Honest Wall & `3n - 1` Contrast (`wave29b_honest_wall`):**
     - **Pillar 1 `3n - 1` Contrast:** Along `5 → 7 → 5`, `popcount 5 = 2`, `popcount 7 = 3`, `zeroCount 5 = 1`, `zeroCount 7 = 0`, `bitTransitions 5 = 2`, `bitTransitions 7 = 0`, so `lowPopcountCountMinus 5 3 N = lowZeroCountMinus 5 1 N = lowTransitionCountMinus 5 2 N = N` for all `N` — exact density **`1`** (vs. **`0`** on every finite-`c_∞` divergent `3n + 1` orbit).
     - **Pillar 2 `aperSeq` Excess-Drift Wall:** Because `aperSeq` has linear excess `E_K = K log₂ 3 - aperSum K ≈ 0.085 K` while its `[1, 2]`-run lengths grow only as `L ≤ 2 √K + 2`, we prove formally that `3 L < K log₂ 3 - aperSum K` for **all** `K ≥ 5500` and `L ≤ 2 √K + 2`. This cleanly separates **critical/polylog-excess sublinear-run shadows** (killed unconditionally by Pillar 2's excess-drift lock) from **linear-excess `O(√K)`-run shadows like `aperSeq`** (which survive excess-drift locking and require global infinite-horizon `2`-adic / `3`-adic coupled recurrence obstruction).

---

## Theorem Inventory (`Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions`)

| # | Public Theorem | Pillar | Key Content |
|---|---|---|---|
| 1 | `divergent_low_popcount_zero_density` | 1 | Leading-prefix `popcount` monotonicity, exact binomial prefix cap `≤ ∑_{j=0}^{B} C(b-1, j)`, and asymptotic density `0` of `{K : popcount (syrOdd x₀ K) ≤ B}` on every odd `x₀` with `Summable (syrTerm x₀)` and every `B : ℕ` |
| 2 | `divergent_low_zeros_and_transitions_zero_density` | 1 | Leading-prefix monotonicity for `zeroCount` and `bitTransitions`, exact Gray-code bijection cap, and simultaneous asymptotic density `0` for `{K : zeroCount (syrOdd x₀ K) ≤ B}` and `{K : bitTransitions (syrOdd x₀ K) ≤ B}` on every finite-`c_∞` divergent orbit |
| 3 | `divergent_t13_sturmian_bitlen_walk_coupling` | 1 | Exact integer telescoping identity `bitLen(x_{a+L}) - bitLen(x_a) = L + syrMsbWindow - (S_{a+L} - S_a)`, plus T13 exponential windows (`W' ≥ c_win · β^{K/9} ≥ c_win · β^{K/10}`) with exact Sturmian `bitLen`-walk formula, `< 1` error lock `|(bitLen(x_{a+L}) - bitLen(x_a)) - (L log₂ 3 - (S_{a+L} - S_a))| < 1`, and exact `± 1` equal-length `bitLen + S` balance |
| 4 | `divergent_excess_drift_sublinear_run_obstruction` | 2 | Universal excess-drift lock `L S(p) + 1 ≤ E_K + log₂(syrScaled x₀ K) + log₂(D + C)` + harmonic-sum bound, sharp finite-`c_∞` lock (`log₂(D c_∞ + C)` when `2^{S_K} ≤ 3^K`) refuting any run sequence with `L_m S(p) - E_{K_m} → +∞`, and unconditional divergent asymptotic cap `L S(p) ≤ E_K + ε K` |
| 5 | `wave29b_kills_critical_drift_sublinear_shadow` | 2 | Explicit `{1, 2}`-valued, strictly aperiodic, critical-drift (`S_K / K → log₂ 3`), automatically finite-`c_∞` shadow `critSubSeq` with logarithmic `[1, 2]`-runs `L_m = 2^m = log₂ K_m` (`L_m / K_m → 0`) and diverging excess margin `≥ (4/5) 2^m - 2m + 3`, proved **100% unconditionally impossible** on frozen `Collatz.iter` for every odd `x₀` and every shift `K₀` |
| 6 | `aperSeq_forces_astronomical_start_past_barina` | 2 | Extends `aperSeq` coupled recurrence to `m = 0` (`9^{4m+2} q_m = 2^{12m+17} q_{m+1} + 5`, `3^{8m+4} ∣ 2^{12m+17} q_{m+1} + 5`), proves `M`-step product bound `2^{6M²+11M} q_M < 9^{2M²} q_0`, arbitrary-shift floor `q₁₆ > 2^{197}`, `q₀ > 2^{286}`, `q₁ > 2^{275}`, `syrOdd x₀ (K₀ + 5) > 2^{292}`, and `K₀ = 0` floors `q₀ > 2^{91}, x₀ > 2^{95}` (pure product) and **`q₀ > 2^{286}, x₀ > 2^{290}`** (`3^{124}` modular lock, `> 2^{219}×` past `2^{71}`) |
| 7 | `wave29b_honest_wall` | 2 | Exact `3n - 1` `5`-cycle density-`1` contrast (`popcount ≤ 3`, `zeroCount ≤ 1`, `bitTransitions ≤ 2`), plus exact `aperSeq` excess-drift survival wall (`3 L < K log₂ 3 - aperSum K` for all `K ≥ 5500`, `L ≤ 2 √K + 2`) |

---

## Verification & Hygiene Checklist

- **Lean build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave29/BenfordPopcountAndCriticalDriftObstructions.lean` — exit code `0`, `43.35s`, peak RSS `7.03 GB` (`7372032 KB`), `0` errors, `0` warnings.
- **Axiom audit:** All 7 public theorems printed via `#print axioms` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Exact Python script:** `timeout 30 python3 scripts/wave29_29b.py` — exit code `0`, `0.142s` (`0.23s` wall), peak RSS `12.25 MB`, verifying:
  - Prefix monotonicity & exact binomial / Gray-code prefix counts (`b = 1..12`, `B = 0..b`, plus `b = 60` Benford upper bounds `≤ 8.58e-14` for `B = 3`, `≤ 1.95e-7` for `B = 10`) and `3n - 1` `5`-cycle values;
  - `critSubSeq` exact `{1, 2}` membership (`k = 0..319`), exact excess-drift margins `3 L_m - E_{K_m}` (`m = 3..8`: `11.00, 16.64, 28.92, 54.48, 106.61, 211.86`) with `L_m / K_m = 3.13e-2 → 2.21e-75`;
  - `aperSeq` `m = 0..15` pure-product floor (`q₀ > 2^{91.32}`, `x₀ > 2^{95.74}`), `m = 15` `3^{124}` modular lock (`q₁₆ ≥ 245676923392072743738641138517873133558009508681492124144077 > 2^{197}`, `q₀ > 2^{286}`, `x₀ > 2^{290}`, arbitrary-shift `q₁ > 2^{275}`, `x_{K₀ + 5} > 2^{292}`), optimal `M = 33` `3^{268}` comparison (`x₀ > 2^{412.93}`), `H = 100` `2`-adic cylinder comparison (`S_{100} = 145`), and honest wall on `aperSeq` (`min(E_K - 3 L_max) = 56.29 > 0` on `K = 5500..6999`).
- **Frozen statement & existing files untouched:** Only the three new Wave 29B files were created; no existing modules, ledgers, or status files were modified.
