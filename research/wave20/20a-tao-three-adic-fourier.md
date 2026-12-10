# Wave 20A — Tao (2022)'s Projective `3`-Adic Syracuse Measure `μ` on `ℤ₃`: Exact Pullback Law, Exponential `L^∞` / `L^2` Decay, Exact Fourier Recursion (Eq. 6.1), Parseval Spectral Decay & `5n + 1` Parity

## Summary

Wave 20A delivers **16 kernel-verified public theorems** in `Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean` (2,889 lines; verified via single-file `lake env lean` under a 12 GiB memory cap in **13.78 s** wall time, **2.79 GiB** (`2,921,580` KiB) peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 16/16 public theorems audited via `#print axioms` as exact subsets of `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` verification in `scripts/wave20_20a.py` (**0.05 s** wall time, **12.4 MiB** peak RSS).

This module is completely self-contained (importing only `Collatz.Statement` plus targeted Mathlib arithmetic/trigonometric modules, with zero monolithic `import Mathlib`, zero measure theory, and zero `ZMod` overhead) and establishes three pillars:

1. **Pillar 1 — Exact `3`-Adic Syracuse Pullback Law, Projective Consistency on `ℤ₃`, Non-Atomicity (`L^∞ ≤ (2/3)^m`) & Exponential Collision Decay (`L^2 ≤ (5/9)^m`):**
   - **Functorial `proj3` / `liftMap3` factorization:** Proves `syrMarkovStep (m + 1) ν = liftMap3 m (proj3 m ν)` and `proj3 m (syrMarkovStep (m + 1) ν) = syrMarkovStep m (proj3 m ν)` for all `m ≥ 1`, simultaneously yielding `m`-step nilpotent mixing (`tao_syracuse_markov_m_step_mixing`), the exact level-to-level pullback law (`tao_mu_exact_pullback_identity`), and inverse-limit projective consistency on `ℤ₃` (`tao_mu_projective_consistency`, `tao_mu_prob_dist`).
   - **Non-atomicity via sharp `L^∞` decay (`tao_mu_linf_exp_decay`, `tao_mu_nonatomic`):** For all `m ≥ 1` and `y : Fin (3 ^ m)`, `y.val % 3 = 1 → taoMu m y ≤ (1/3) * (2/3)^(m-1)`, `y.val % 3 = 2 → taoMu m y ≤ (2/3)^m`, and `taoMu m y ≤ (2/3)^m` everywhere; an elementary Bernoulli bound immediately yields non-atomicity on `ℤ₃`.
   - **Exponential `L^2` collision-probability decay (`tao_mu_l2_step_contraction`, `tao_mu_l2_exp_decay`):** Weighted Cauchy–Schwarz on `liftMap3` combined with the exact pullback bijection `y ↔ ((2^a * y % 3^(m+1)) - 1) / 3` gives `‖μ_{m+1}‖₂² ≤ (5/9) ‖μ_m‖₂²` and `‖μ_m‖₂² ≤ (5/9)^m` for all `m ≥ 1`.

2. **Pillar 2 — Exact Fourier Transform `\widehat{μ}_m(ξ)` on `ℤ / 3^m ℤ`, Tao (2022) Eq. (6.1) Recursion, Exact Parseval Identity & Strict Spectral Gap:**
   - **Projection compatibility (`tao_fourier_projection_compatibility`):** `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` and `fourierMu m 0 = 1` for all `m ≥ 1` and `ξ : ℕ`.
   - **Tao (2022) Equation (6.1) (`tao_fourier_recursion`):** Using the explicit modular inverse `inv2 m a = ((3^m + 1) / 2)^a`, proves for every `m ≥ 1` and `ξ : ℕ`:
     $$\widehat{\mu}_{m+1}(\xi) \;=\; \frac{1}{2^{L} - 1} \sum_{a = 1}^{L} 2^{L - a}\, e_{3^{m+1}}\!\left(2^{-a} \xi\right)\, \widehat{\mu}_m\!\left(2^{-a} \xi\right), \qquad L = \mathrm{ord}_3(m + 1) = 2 \cdot 3^m.$$
   - **Exact finite Parseval & Chebyshev frequency concentration (`tao_fourier_parseval_and_exp_decay`, `tao_fourier_large_set_exp_small`):** Proves `∑_{ξ < 3^m} ‖fourierMu m ξ‖^2 = 3^m ∑_y (taoMu m y)^2 ≤ (5/3)^m`, so for every `ε > 0` the fraction of frequencies with `‖fourierMu m ξ‖ ≥ ε` is at most `(1 / ε^2) * (5/9)^m`.
   - **Exact `m = 1` spectrum & universal strict spectral gap (`tao_fourier_mod_3_exact_and_spectral_gap`):** Proves `‖fourierMu 1 1‖^2 = ‖fourierMu 1 2‖^2 = 1/3` algebraically via `1 + ω + ω^2 = 0`, and proves inductively `taoMu m 1 > 0 ∧ taoMu m 2 > 0` for all `m ≥ 1`, forcing `‖fourierMu m ξ‖ < 1` whenever `¬ (3^m ∣ ξ)`.

3. **Pillar 3 — Exact `5n + 1` Analogue on `ℤ₅` (Clarifying the Role of Archimedean Drift):**
   - **Exact `5`-adic stationary measure (`tao_mu5_projective_and_exp_decay`):** Proves projective consistency on `ℤ₅`, unit probability mass, `L^∞ ≤ (8/15)^m`, and `L^2 ≤ (17/45)^m` for `taoMu5 m` (`m = 1` base `(0, 1/15, 2/15, 8/15, 4/15)`).
   - **Calibration parity (`three_vs_five_adic_fourier_parity`):** Formally demonstrates that `5n + 1` on `ℤ₅` actually enjoys **strictly faster** `p`-adic `L^∞` and `L^2` decay than `3n + 1` on `ℤ₃` (`8/15 < 2/3` and `17/45 < 5/9`). Thus `p`-adic Fourier decay alone does not separate `3n + 1` from `5n + 1`; it must be coupled with the opposite Archimedean drift sign (`3 < 2^2 < 5`, i.e., `log₂ 3 < 2 < log₂ 5`).

---

## Exact Numerical Verification (`scripts/wave20_20a.py`)

| System & Level | Exact `L^∞` Max | `L^∞` Bound | Exact `L^2` (`∑ μ(y)^2`) | `L^2` Bound | `max_{p^m \nmid ξ} |hat(μ)_m(ξ)|` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3n + 1`, `m = 1` (`mod 3`) | `2 / 3` (`0.666667`) | `2 / 3` | `5 / 9` (`0.555556`) | `5 / 9` | `1 / √3` (`0.577350`) |
| `3n + 1`, `m = 2` (`mod 9`) | `22 / 63` (`0.349206`) | `4 / 9` | `5 / 21` (`0.238095`) | `25 / 81` | `1 / √3` (`0.577350`) |
| `3n + 1`, `m = 3` (`mod 27`) | `46570 / 262143` (`0.177651`) | `8 / 27` | `177005 / 1835001` (`0.096460`) | `125 / 729` | `1 / √3` (`0.577350`) |
| `5n + 1`, `m = 1` (`mod 5`) | `8 / 15` (`0.533333`) | `8 / 15` | `17 / 45` (`0.377778`) | `17 / 45` | — |
| `5n + 1`, `m = 2` (`mod 25`) | `282368 / 1048575` (`0.269287`) | `64 / 225` | `37247 / 285975` (`0.130246`) | `289 / 2025` | — |

Exact verification highlights from `scripts/wave20_20a.py`:
- `m = 1`: `taoMu 1 = (0, 1/3, 2/3)`.
- `m = 2`: `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)`.
- `m = 3`: exact 18 nonzero unit-residue fractions mod `27` (max `taoMu 3 (26) = 46570 / 262143`, min `taoMu 3 (7) = 344 / 37449`) satisfy `lift_map_3(2, mu2) == mu3` and `proj_3(2, mu3) == mu2` identically in exact `Fraction` arithmetic.
- One-step `L^2` contraction ratios: `L^2(2) / L^2(1) = 3/7 ≈ 0.428571 ≤ 5/9`, and `L^2(3) / L^2(2) = 35401/87381 ≈ 0.405134 ≤ 5/9`.
- Projection compatibility and Tao Eq. (6.1) verified across all frequencies at `m = 1 → 2` and `m = 2 → 3` with max floating discrepancy `3.06 × 10⁻¹⁶`.

---

## Complete Theorem Inventory (`Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean`)

| # | Public Theorem | Mathematical Content |
| ---: | :--- | :--- |
| 1 | `two_pow_ord3_modEq` | `2 ^ ord3 m ≡ 1 [MOD 3 ^ m]` and `2 ^ ord3 m % 3 ^ m = 1` for all `m ≥ 1`. |
| 2 | `tao_syracuse_markov_m_step_mixing` | `syrMarkovIter m m ν = taoMu m` for every probability distribution `ν`, and `syrMarkovStep m (taoMu m) = taoMu m`. |
| 3 | `tao_mu_exact_pullback_identity` | Vanishing on `3 ∣ y.val`, and exact weighted pullback of `taoMu (m + 1)` from `taoMu m` on `3 ∤ y.val`. |
| 4 | `tao_mu_projective_consistency` | `taoMu (m+1) r + taoMu (m+1) (r + 3^m) + taoMu (m+1) (r + 2*3^m) = taoMu m r`. |
| 5 | `tao_mu_prob_dist` | `0 ≤ taoMu m y` for all `y` and `∑ y, taoMu m y = 1`. |
| 6 | `tao_mu_linf_exp_decay` | Residue-sharp `L^∞` decay: `≤ (1/3)(2/3)^(m-1)` (`1 mod 3`), `≤ (2/3)^m` (`2 mod 3`), and `≤ (2/3)^m` universally. |
| 7 | `tao_mu_nonatomic` | `∀ ε > 0, ∃ m ≥ 1, ∀ y : Fin (3^m), (taoMu m y : ℝ) < ε`. |
| 8 | `tao_mu_l2_step_contraction` | `∑ y, (taoMu (m+1) y)^2 ≤ (5/9) * ∑ x, (taoMu m x)^2` for all `m ≥ 1`. |
| 9 | `tao_mu_l2_exp_decay` | `∑ y, (taoMu m y)^2 ≤ (5/9)^m` for all `m ≥ 1`. |
| 10 | `tao_fourier_projection_compatibility` | `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` and `fourierMu m 0 = 1`. |
| 11 | `tao_fourier_recursion` | Exact Tao (2022) Eq. (6.1) recursion for `fourierMu (m + 1) ξ`. |
| 12 | `tao_fourier_parseval_and_exp_decay` | Exact Parseval `∑_{ξ < 3^m} ‖fourierMu m ξ‖^2 = 3^m ∑_y (taoMu m y)^2 ≤ (5/3)^m`. |
| 13 | `tao_fourier_large_set_exp_small` | Chebyshev frequency concentration: fraction with `‖fourierMu m ξ‖ ≥ ε` is `≤ (1/ε^2) (5/9)^m`. |
| 14 | `tao_fourier_mod_3_exact_and_spectral_gap` | `‖fourierMu 1 1‖^2 = ‖fourierMu 1 2‖^2 = 1/3`, and `¬ (3^m ∣ ξ) → ‖fourierMu m ξ‖ < 1` for all `m ≥ 1`. |
| 15 | `tao_mu5_projective_and_exp_decay` | Projective consistency on `ℤ₅`, unit mass, `taoMu5 m y ≤ (8/15)^m`, and `∑ y, (taoMu5 m y)^2 ≤ (17/45)^m`. |
| 16 | `three_vs_five_adic_fourier_parity` | Unified `3n + 1` vs. `5n + 1` parity: `8/15 < 2/3` and `17/45 < 5/9` alongside `3 < 2^2 < 5`. |

---

## Proof Audit & Hygiene Verification

- **Lean verification:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave20/TaoThreeAdicMeasureAndFourier.lean` exited `0` in **13.78 s** wall time and **2.79 GiB** peak RSS with zero warnings.
- **Axiom audit:** All 16 public theorems print `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom `axiom`.
- **Script verification:** `timeout 30 python3 scripts/wave20_20a.py` exited `0` in **0.05 s** and **12.4 MiB** peak RSS.
- **Public-repo hygiene:** Self-contained targeted imports, zero edits to frozen or existing files, zero local paths or personal/private metadata.
