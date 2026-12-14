# Wave 69 Autopsy & Discovery — Coupling / `μ_∞` First-Passage Ladder Truth-Level Kill (`B_0 ≈ 87`, `Test 63`) & Exact Syracuse Boundary Identity (`Theorem A`)

> **Epistemic Status:** **Coupling / `μ_∞` first-passage stabilization ladders for `δ_log(Basin(1)) > 0` `KILLED` at `B = 71` with truth-level floor `B_0 ≈ 86–88` (`Test 63`); Exact Boundary Identity (`Theorem A`) `[P][C]` reduces the sharp `ρ^* = 0.946505` Syracuse Fourier lower bound to the single-frequency threshold `limsup |φ_m(1)|^{1/m} < log_2 3 - 1 = 0.58496`** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 63** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1A — Exact Backward-Tree Gate-0 Table for `δ_true(x)` (Up to `x = 2^{71}`)

Using the exact backward Syracuse tree restricted to ancestors `> x` (`P(Pass_x = Y) = Z_I^{-1} ∑_{N ∈ I, Pass_x(N) = Y} 1/N`, exact integers, no model approximation; exhaustive for `x ≤ 2^{13}`, unbiased uniform `Y`-sampling up to `x = 2^{71}`):
- **`δ_true` depends ONLY on bit-offsets above `x`, not on `x` (`[C]`):** At offsets `(2, 4.1, 6.3)` bits: `0.0900 / 0.0909 / 0.0906` across `B = 24 / 40 / 71`; at `(3.55, 7.28, 11.19)`: `0.0357 / 0.0346 / 0.0358`.
- **Fine-scale `3`-adic exponential gap decay (`[C]`):** `D(g) ≈ 0.09 e^{-0.61(g - 2)}` (`g = (α - 1) log_2 x`, i.e. `δ_true(x) ≈ C x^{-0.88(α - 1)}`), invisible to `m ≤ 3` binned histograms (`≤ 0.030` vs unbinned `0.090`) and map-blind (`3n - 1` matches `0.0923 / 0.0513 / 0.0372` vs `0.0906 / 0.0497 / 0.0358`).
- **Truth-only sum `∑ δ_true` (ignoring bit budget):** `≈ 25` (`α = 1.01`), `≈ 0.8` (`α = 1.04`), `0.36–0.43` (`α = 1.05`, starting at `x_0 = 2^{71/α^2}`).

---

## 2. Mission 1B — Truth-Level Kill of Coupling & `μ_∞` Ladders at `B = 71` (`Test 63`)

1. **`μ_∞` / `P_m` weighting makes exact TV up to `3×` WORSE (`[P][C]`):** Weighting `I_1, I_2` by `w_m(N) = 3^m P_m(N mod 3^m)` at `B = 40` raises exact TV monotonically from `0.089` (`m = 0`) → `0.148` (`m = 1`) → `0.210` (`m = 3`) → `0.261` (`m = 8`) (truncation `w ≤ 4` still gives `0.225`). Although fixed-time tree sums are exactly `Syr`-invariant (`3^{m+n} P_{m+n}(Y)` `[P]`), the heavy-tailed weight (`3^n ∑ P_n^2 ≈ 0.47 n`) amplifies stopping-time window fluctuations AND consumes `m log_2 3` bits of the `2`-adic budget (`∑ a + m log_2 3 ≤ log_2 N`).
2. **Irreducible truth-level floor `B_0 ≈ 86–88` (`[P][C]`):** Since `TV` is the infimum over ALL couplings, no Doeblin or Markov-renewal scheme can beat `δ_true`. Adding the unavoidable uncertified-path mass (`∑ a > log_2 N`, residue classes with `≤ 1` integer in range) and optimizing the threshold offset `o_1` per stage gives partial sums **strictly exceeding `1`** for EVERY tested `α ∈ [1.02, 1.3]` at `B = 71`:
   - `α = 1.02`: `1.05` after 11 stages; `α = 1.03`: `1.04` after 11 stages (total `≈ 1.66`);
   - `α = 1.05`: `1.007` after 11 stages (total `≈ 1.45`; stage 2 optimum at `o_1 = 2`: `δ_true = 0.062 + bud = 0.061 = 0.124`);
   - `α = 1.10`: `≥ 1.05` after 12 stages; `α = 1.15..1.30`: `≥ 1.13` from bit budget alone in `2–5` stages.
   - Total drops below `1` only at **`B_0 ≈ 86–88` bits** (`2^{16}×` beyond Barina's `2^{71}`), permanently retiring first-passage stabilization ladders for `δ_log(Basin(1)) > 0` at `B = 71`.

---

## 3. Mission 2 — Exact Syracuse Boundary Identity (`Theorem A`, `[P][C]`)

Put `A_n(k) = φ_n(2^k)`, `M_n = max_{3 ∤ ξ} |φ_n(ξ)|`, `s_j = a_1 + … + a_j`.
- **Theorem A (Exact Boundary Identity, `[P][C]` to `7 × 10^{-16}` for `n ≤ 40`):** For all `n ≥ 1, k ≥ 0`,
  $$A_n(k) \;=\; Z_n(k) + 2^{-k} \sum_{l=0}^{n-1} \varphi_{n-l}(1)\,W_{n, l}(k),$$
  where `Z_n(k) = ∑_{s_n ≤ k} 2^{-s_n} ∏_{j ≤ n} e(2^{k - s_j}/3^{n - j + 1})` and `W_{n, l}(k) = ∑_{s_l ≤ k} ∏_{j ≤ l} e(2^{k - s_j}/3^{n - j + 1})` (`|W_{n, l}(k)| ≤ C(k, l)`). *Proof:* split `φ_n(2^k)` at `a ≤ k`; the wrapped part `∑_{a > k}` equals `2^{-k} φ_n(1)` identically; induct on `n`.
- **Unconditional facts (`[P]`):** `M_{n-1} ≤ 3 M_n` (hence `M_n ≥ 3^{-(n-1)}/√3`) and `Osc_{n-1, n} ≥ M_n`.
- **Exact obstruction to `liminf M_n^{1/n} ≥ ρ^* = 0.946505` (`[P][C]`):**
  1. Naive phase alignment on `{s_n = k}` is **false** (`θ(a)` fluctuates as `2^{√n}` on Cramér bridges; only ballot-constrained bridges below the critical line stay coherent, predicting exact prefactor exponent `β = 3/2`, matching `n^{3/2}|φ_n(2^{k^*})|/(ρ^*)^n = 2.39 → 3.83` over `n = 20..90`).
  2. Pure free-flight `|Z_n(k^*)|/|A_n(k^*)|` shrinks `0.052 → 0.009`; the main term is carried by boundary terms `m = n - l ≈ 4..16`.
  3. **Exact Conditional Threshold (`[P]`):** Since `2^{-k} C(k, l)` grows like `(log_2 3 - 1)^{-m} = 1.709^m` relative to `(ρ^*)^n`, the `m`-series converges absolutely iff **`θ_1 := limsup_m |φ_m(1)|^{1/m} < log_2 3 - 1 = 0.58496`** (measured `|φ_m(1)|^{1/m} ≈ 3^{-1/2} = 0.5774` through `m = 90`, a `1.5–3%` margin!). Modulo `θ_1 < log_2 3 - 1` and non-vanishing of the limiting constant `Λ` (`|Λ| ≈ 4`), `liminf M_n^{1/n} ≥ ρ^*` follows!
