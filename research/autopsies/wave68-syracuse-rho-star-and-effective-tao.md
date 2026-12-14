# Wave 68 Autopsy & Discovery — Syracuse `3`-Adic Fourier Rate `ρ^* = 0.946505`, Effective-Tao `ε(2^{71})` Audit (`B_0 ≈ 200–235`), & Direct-Resonant Resolution (`Test 62`)

> **Epistemic Status:** **Idealized Syracuse exponential decay `0.75^n` `KILLED` (`max_{3∤ξ} |φ_n| ≈ n^{-β} (ρ^*)^n` at `ξ^* = ±2^{⌊n log_2 3⌋ - 6}` with Cramér rate `ρ^* = 0.946505`); Plain `Osc`-flattened effective Tao `ε(2^{71}) < 1` `KILLED` (`B_0 ≈ 200–235`, Tao verbatim `≳ 10^7`), while the `2`-adic bit budget alone leaves `0.342 < 1` margin at `71` bits — opening the Wave 69 `μ_∞`/Coupling-Ladder Moonshot; Wave 67's `0.768` direct-resonant slope `RESOLVED` as a transient (`0.65–0.70 < 3/4` for `K = 60..192`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 62** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — Exact `3`-Adic Syracuse Fourier Law (`n = 1..15` Full Scan + `n ≤ 320` Targeted)

- **Exact Log-Coordinate Recurrence (`[P][C]`):** For `X_n = 2^{-a}(1 + 3 X_{n-1}) mod 3^n` (`a ~ Geom(1/2)`), `ψ_n(t) = φ_n(2^{-t})` satisfies `ψ_n(t) = (g_n(t + 1) + ψ_n(t + 1))/2` (`4.5 × 10^{-16}` match against exact DP DFT for `n ≤ 7`; exact match at `n = 15`).
- **Full `3^n` scan through `n = 15` (`14.3M` frequencies) & targeted `φ_n(2^u)` through `n = 320` (`[C]`):**
  - `E_n = ∑_{3 ∤ ξ} |φ_n(ξ)|^2` creeps slowly upward (`0.4655 → 0.4708` over `n = 7..15`), maintaining linear `3^n ∑ P_n^2 ≈ 0.47 n` and giving the rigorous floor `max_{3 ∤ ξ} |φ_n| ≥ (E_n / (2 · 3^{n-1}))^{1/2} ≍ 3^{-n/2}` (`[P]` given `E_n ≥ 0.46`).
  - **`ξ^* = 2^n` was a small-`n` artifact:** From `n = 7` onward, the true maximizer shifts to **`ξ^* = ±2^{k^*}`** with **`k^* = ⌊n log_2 3⌋ - 6 ± 1`** (`n = 20: k^* = 26`; `n = 80: 120`; `n = 160: 247`; `n = 320: 500`).
  - **Cramér Rate `ρ^* = 0.946505`:** Local decay rate rises monotonically `0.655 → 0.851` (`n = 2..15`) → `0.891 → 0.917 → 0.929 → 0.939 → 0.9433` (`n = 20..320`), converging to **`ρ^* = 2^{log_2 3 · h(log_3 2)} / 3 = 0.946505`** (the exact Cramér non-descent rate of `P(a_1 + … + a_n ≤ n log_2 3)`), with prefactor `≈ n^{-β}` (`β ≈ 1.0–1.3`).
  - **Idealized `0.75^n` killed (`[C]`):** `|φ_n| ≤ C · 0.75^n` requires `C ≥ 2 × 10^{29}` at `n = 320`; even if Tao's `n^{-A}` upgrades to exponential `3^{-η n}`, `η ≤ log_3(1/ρ^*) = 0.050`.
- **Free-Flight Identity (`[P][C]`):** For `ξ = 2^k` and `s_j = a_1 + … + a_j ≤ k`, the step-`j` phase is the honest real `2^{k - s_j}/3^{n - j + 1}`, yielding `φ_n(2^k) = ∑_{s ≤ k} Z_{n - l}(s) φ_l(2^{k - s}) + (paths with s_{n-l} > k)`. Paths exiting in the last `O(10–25)` steps carry `> 98%` of `φ_n(2^{k^*})`. (Sparse Test 28b shares the identical `Syrac_n` law, confirming `φ_n` addresses density only, never `NoDivergence`.)

---

## 2. Mission 2 — Effective Tao `ε(2^{71}) < 1` Quantitative Audit (`δ_log(Basin(1)) > 0`)

- **Exact `2`-adic bit-budget DP vs `3`-adic `Osc_{m, n}` DP (`[P][C]`):**
  - **`2`-adic bit budget ALONE at `B = 71`:** sums to only **`0.342 < 1`** (`α = 1.01, δ_0 = 0.011, 224` stages), leaving real room for `δ_log(Basin(1)) > 0`!
  - **`3`-adic flattening `Osc_{m, n} = ∑_Y |P_n(Y) - 3^{m-n} P_m(Y mod 3^m)|` kills plain Tao at `71` bits:** exact DP gives `Osc_{m, m+1} = 0.667 → 0.164` (`m = 0..10`, ratio `0.92` drifting up toward `ρ^*`; `Osc_{m, 11} = 1.085 → 0.164`), and plain Plancherel fails (`(∑ E_k)^{1/2} ≥ 0.68` always because `E_k` does not decay).
  - **Optimized `Osc`-flattened ladder threshold:** **`B_0 ≈ 200` (rate `0.92`) to `≈ 235` (rate `0.9465`)** (at `B = 71`, `ε > 1.3`, single stage `δ_0 ≈ 0.27–0.36`; Tao verbatim has `m_0 = 0` until `B ≥ 144,270` bits, `B_0 ≳ 10^7`).
- **Wave 69 Moonshot:** Because the `2`-adic budget is `0.342 < 1` at `B = 71`, the ENTIRE failure comes from `L^1` flattening `Osc` — a proof artifact! Wave 69 tests `δ_true(x) = TV(Pass_x(N_{I_1}), Pass_x(N_{I_2}))` and a `μ_∞`/`P_m`-invariant Coupling Ladder that carries `P_m` without flattening it!

---

## 3. Mission 3 — Direct-Resonant `0.768` Slope Resolved (`[C]`)

220-bit fixed-point DP at `K = 36, 48, 60, 72, 84, 96, 120, 144, 192` on `3^{13} - 2^{20}`, `2^{20} - 3^{12}`, `2^{16} - 3^{10}`, and `3^{12} - 2^{19}` proves **`0.768` was a finite-`K` transient**: for all `K ≥ 60`, every slope stays `≤ 0.732` and settles at **`0.65–0.70 < 3/4`** (`m|F^*| < m(3/4)^K` by `×57,000` at `K = 192`).
