# Wave 23B — Pointwise Super-Polynomial `3`-Adic Fourier Decay, Sharp `m = 5` Primitive Spectrum & Quantitative `ℤ₃` vs. `ℤ₅` Renewal

**Status:** Complete & Lean-verified (`Collatz/Wave23/TaoSuperPolynomialDecayAndRenewal.lean`, 15 public theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`, 0 warnings).
**Target Closed:** Open PR Target #2 — direct all-`m` pointwise super-polynomial `3`-adic Fourier decay on the Wave 20A/20D/21C `taoMu` / `fourierMu` algebraic pipeline, sharp `m = 5` primitive spectrum & first breakdown of the Mersenne pattern `1 / (2^{m+1} - 1)`, quantitative all-`m` `L^2` / last-digit / `syrPushforwardDensity` equidistribution & Stage-1 → Stage-2 transfer upgrade, and quantitative `ℤ₅` (`5n + 1`) + `3n - 1` calibration.

---

## 1. Executive Summary

Wave 20A/20D/21C constructed the exact rational `3`-adic Syracuse Markov stationary measure `taoMu m` on `Fin (3 ^ m)`, proved its exact Eq. (6.1) Fourier recursion on `fourierMu m ξ`, established strict primitive drops `fourierSqNorm m ξ ≤ 1 / (2^{m+1} - 1)` for `m = 1, 2, 3, 4` (`1/3, 1/7, 1/15, 1/31`), and connected `fourierMu` to the Stage-1 → Stage-2 logarithmic-weight transfer. Two key gaps remained:

1. **Direct all-`m` super-polynomial decay on `fourierMu`:** Wave 5 / Theory T4 (`Collatz/Theory/FourierAndRenewal.lean` + `Collatz/Wave5/TaoProp117AndTransfer.lean`) already proved Tao's Proposition 1.17 (`O_A(m^{-A})` decay via renewal-pair splitting on `ord_{3^k}(2) = 2 · 3^{k-1}`) on `Theory.syrLawQ` / `Wave5.syrMass` / `Theory.fourierCoeff`, while the Wave 20A/20D/21C pipeline worked with `taoMu` / `fourierMu` on `Fin (3 ^ m)` and only had finite-level primitive caps up to `m = 4`.
2. **Sharp `m ≥ 5` primitive spectrum & `ℤ₅` / `3n - 1` calibration:** It was open whether `max_{3 ∤ ξ} |fourierMu m ξ|^2 ≤ 1 / (2^{m+1} - 1)` persisted at `m = 5` (`1/63`), how `5n + 1` behaves on pointwise primitive Fourier modes vs. `L^∞` / `L^2`, and what structural barrier super-polynomial `p`-adic Fourier decay actually encodes.

**Wave 23B resolves all four pillars completely in Lean 4:**

1. **Exact Bridge & All-`m` Super-Polynomial Decay (`Pillar 1`):**
   - Proves exact identity between Wave 20A's `taoMu` / `fourierMu`, Wave 20D/21C's `taoMu` / `fourierMu`, and Theory T4 / Wave 5's `syrLawQ` / `fourierCoeff` (`wave20a_eq_wave20d_taoMu_and_fourierMu`, `taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff`).
   - Lifts `tao_prop_1_17` directly onto `fourierMu` with zero duplication: for EVERY `A : ℕ` (and real `A > 0`), `∃ C > 0` such that
     `‖fourierMu m ξ‖ ≤ C / m^A` for all `m ≥ 1, 3 ∤ ξ`,
     and stratified by `3`-adic valuation `v_3(ξ) = r < m`,
     `‖fourierMu m (3^r * η)‖ = ‖fourierMu (m - r) η‖ ≤ C / (m - r)^A` (`tao_fourier_projective_pow`, `tao_fourier_superpolynomial_decay`).
2. **Exact `m = 1..8` Primitive Spectrum Census, Sharp `m ≥ 5` Cap (`≤ 1/59`) & First Mersenne Breakdown at `m = 5, ξ = 32` (`Pillar 2`):**
   - Discovers and formally certifies that **`m = 5` is the EXACT first level where `1 / (2^{m+1} - 1)` fails**! At Tao's dyadic resonance frequency `ξ = 32 = 2^5`,
     `1/63 = 0.015873... < 1/60 < fourierSqNorm 5 32 = 0.0167116563... < 1/59 = 0.016949...`
   - Proves the sharp all-`m ≥ 5` primitive upper bound `fourierSqNorm m ξ ≤ 1/59` for all `m ≥ 5, 3 ∤ ξ` (`tao_fourier_m5_strict_primitive_drop`) and the explicit lower-bound refutation witness `1/63 < 1/60 < fourierSqNorm 5 32 ≤ 1/59` (`tao_fourier_m5_breaks_mersenne_bound`), powered by an exact `1 / 2^A` truncation lemma (`trunc_eq61_error_bound`) on Eq. (6.1).
3. **Quantitative All-`m` `L^2` / Last-Digit / Syracuse Pushforward Equidistribution & Stage-1 → Stage-2 Transfer Upgrade (`Pillar 3`):**
   - Upgrades Wave 21C's `taoMu` total-variation / `L^1`-Fourier machinery to arbitrary super-polynomial precision `O_A(h^{-A})` directly on `taoMu` (`tao_mu_superpolynomial_l2_and_last_digit`), and proves that for every `A : ℕ`, `h ≥ 1`, `d : ℕ`, and fine-scale mean-zero observable `f` on `Fin (3 ^ (h + d))` (including `syrPushforwardDensity`), both `L^1`-Fourier and `L^2` discrepancies decay as `O_A(h^{-A})`, upgrading `tao_pushforward_log_weight_transfer_theorem` to a coarse-plus-`O_A(h^{-A})`-fine decomposition (`tao_syrPushforward_superpolynomial_equidistribution`).
4. **Productive Tension / Red-Team `ℤ₅` (`5n + 1`) & `3n - 1` Calibration (`Pillar 4`):**
   - Derives the exact `5`-adic Fourier projection, Eq. (6.1)-style recursion, `p = 5` LTE lift (`2^{ord₅(m)} ≡ 1 + 3 · 5^m mod 5^{m+1}`), and strict quintic fiber-folding contraction directly on Wave 20A's `taoMu5` (`tao_fourier5_projection_and_recursion`, `two_pow_ord5_lte_lift_and_quintic_fold`).
   - Proves exact `m = 1` closed forms `fourierSqNorm5 1 1 = (10 + 3√5)/45`, `fourierSqNorm5 1 2 = (10 - 3√5)/45`, uniform gap `< 3/8` (`tao_fourier5_mod_5_exact_and_uniform_gap`), and sharp `m ≥ 2` (`≤ 9/50`) and `m ≥ 3` (`≤ 1/10`) drops with **three-level spectral inversion witnesses** against `3n + 1`: `1/3 < fourierSqNorm5 1 1`, `1/7 < fourierSqNorm5 2 12`, `1/15 < fourierSqNorm5 3 48` (`tao_fourier5_m2_and_m3_strict_drops_and_inversion`).
   - Uncovers a sharp **`log₂ p = 2` phase transition**: unlike `L^∞`/`L^2` (where `5n + 1` beats `3n + 1`: `8/15 < 2/3`, `17/45 < 5/9`), pointwise super-polynomial `p`-adic Fourier decay actually **fails on `5n + 1`** at the critical-drift dyadic resonance `ξ = 2^{2m}`, saturating at `√m · |fourierMu5 m (2^{2m})| → 0.114...` (`Θ(m^{-1/2})`) because the reverse-carry series `∑ 2^{c_1+…+c_t} / 5^{t+1}` converges a.s. (`4/5 < 1 < 4/3`, pair-triangle slope `3^2 < 2^4 < 5^2`, `five_adic_reverse_carry_identity`).
   - Seals the true **sign-blindness** boundary via `3n - 1`: `taoMuMinus m y = taoMu m (-y)` satisfies the exact `3n - 1` pullback law, has **identical** Fourier modulus `‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖`, and therefore obeys the exact same `O_A(m^{-A})` super-polynomial decay despite `3n - 1` having nontrivial positive cycles (`5 → 7 → 10 → 5`, i.e., `-5 → -7 → -10 → -5` in `3n + 1`) (`tao_fourier_minus_identical_modulus_and_calibration`).

---

## 2. Exact Primitive Fourier Spectrum Census (`scripts/wave23_23b.py`)

Reproduced in `3.08s` (`< 100 MiB` RAM) via exact complex recursion on `scripts/wave23_23b.py`:

### 2.1 `3n + 1` (`3`-Adic) Primitive Spectrum (`m = 1..8`)

| `m` | `3^m` | `max_{3∤ξ} |μ̂_m(ξ)|` | `max_{3∤ξ} |μ̂_m(ξ)|^2` | `1 / max |μ̂_m|^2` | `1 / (2^{m+1} - 1)` | Worst `ξ` | `|μ̂_m(1)|^2` | Status vs. `1/(2^{m+1}-1)` |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 1 | 3 | `0.577350269` | `0.3333333333` | `3.0000` | `0.3333333333` (`1/3`) | `1 = 2^0` | `0.3333333333` | **Exact equality** (Wave 20A/20D) |
| 2 | 9 | `0.377923632` | `0.1428262715` | `7.0015` | `0.1428571429` (`1/7`) | `4 = 2^2` | `0.0493489553` | **Holds** (`≤ 1/7`, Wave 20D) |
| 3 | 27 | `0.252236838` | `0.0636234223` | `15.7175` | `0.0666666667` (`1/15`) | `8 = 2^3` | `0.0243796325` | **Holds** (`≤ 1/15`, Wave 20D) |
| 4 | 81 | `0.176998876` | `0.0313286022` | `31.9197` | `0.0322580645` (`1/31`) | `16 = 2^4` | `0.0139279520` | **Holds** (`≤ 1/31`, Wave 21C) |
| **5** | **243** | **`0.129273571`** | **`0.0167116563`** | **`59.8385`** | **`0.0158730159` (`1/63`)** | **`32 = 2^5`** | `0.0073990841` | **FIRST BREAKDOWN!** (`1/63 < 1/60 < max ≤ 1/59`, Wave 23B) |
| 6 | 729 | `0.096106391` | `0.0092364385` | `108.2668` | `0.0078740157` (`1/127`) | `64 = 2^6` | `0.0002315601` | Exceeds `1/127` |
| 7 | 2187 | `0.075870038` | `0.0057562627` | `173.7238` | `0.0039215686` (`1/255`) | `256 = 2^8` | `0.0004512681` | Exceeds `1/255` |
| 8 | 6561 | `0.060890739` | `0.0037076821` | `269.7103` | `0.0019569472` (`1/511`) | `512 = 2^9` | `0.0001205137` | Exceeds `1/511` |

**Structural takeaway:** The worst-case primitive frequency at every level `m ≥ 2` is a pure power of two `ξ = 2^k` (Tao's resonance frequency `k ≈ m · log₂(3/2)`–`m · log₂(3)` aligning with the deepest "black triangle" of length `L = 2^{k+1}`). While `|μ̂_m(1)|^2` drops rapidly (`0.00740` at `m = 5`, `0.000121` at `m = 8`), the dyadic resonance `ξ = 2^k` overtakes `1 / (2^{m+1} - 1)` for the very first time at `m = 5, ξ = 32 = 2^5` — matching the transition from exponential low-`m` shrinkage to super-polynomial `O_A(m^{-A})` decay.

### 2.2 `5n + 1` (`5`-Adic) Primitive Spectrum (`m = 1..6`) & Inversion Against `3n + 1`

| `m` | `5^m` | `max_{5∤ξ} |μ̂_{5,m}(ξ)|` | `max_{5∤ξ} |μ̂_{5,m}(ξ)|^2` | `1 / max^2` | Worst `ξ` | `3n + 1` Cap at `m` | Lean-Certified `5n + 1` Status |
|---:|---:|---:|---:|---:|---:|---:|:---|
| 1 | 5 | `0.609338511` | `0.3712934207` | `2.6933` | `1` | `1/3 = 0.3333` | Exact `(10 + 3√5)/45`, `1/3 < max < 3/8` |
| 2 | 25 | `0.418178853` | `0.1748735529` | `5.7184` | `12 = 3 · 2^2` | `1/7 = 0.1429` | Certified `1/7 < |μ̂_{5,2}(12)|^2 ≤ 9/50 = 0.18` |
| 3 | 125 | `0.302858934` | `0.0917235342` | `10.9023` | `48 = 3 · 2^4` | `1/15 = 0.0667` | Certified `1/15 < |μ̂_{5,3}(48)|^2 ≤ 1/10 = 0.10` |
| 4 | 625 | `0.244814060` | `0.0599339241` | `16.6850` | `96 = 3 · 2^5` | `1/31 = 0.0323` | Exceeds `1/31` |
| 5 | 3125 | `0.190556957` | `0.0363119538` | `27.5391` | `384 = 3 · 2^7` | `1/59 = 0.0169` | Exceeds `1/59` |
| 6 | 15625 | `0.163772424` | `0.0268214069` | `37.2837` | `768 = 3 · 2^8` | `0.0092` | Exceeds `3n + 1` by `2.9×` |

### 2.3 Critical-Drift `5n + 1` Resonance at `ξ = 2^{2m}` (`log₂ 5 > 2` Phase Transition)

Using exact negative-binomial convolution (`scripts/wave23_23b.py`), the `5n + 1` Fourier coefficient at the mean-drift dyadic frequency `ξ = 2^{2m}` obeys the `Θ(m^{-1/2})` saturation law:

| `m` | `|fourierMu5 m (2^{2m})|` | `√m · |fourierMu5 m (2^{2m})|` |
|---:|---:|---:|
| 40 | `0.013936` | `0.08814` |
| 80 | `0.011241` | `0.10055` |
| 200 | `0.007693` | `0.10880` |
| 1000 | `0.003579` | `0.11319` |
| 5000 | `0.001613` | `0.11406` |

**Why this happens (and why `3n - 1` is the sharper red-team control):**
- For any `pn + 1` Syracuse Markov chain, at `ξ = 2^k` the modular phase `2^k y mod p^m` cancels the denominator `2^{c_1 + … + c_m}` whenever `c_1 + … + c_m ≤ k`, leaving `2^{k - S_m} · ∑_{t=0}^{m-1} 2^{c_1+…+c_t} / p^{t+1} (mod 1)`.
- When `p = 5`, `E[2^{c_i}]` vs. `5` puts the typical geometric ratio at `4/5 < 1` (since `log₂ 5 > 2`, and Tao's pair-triangle slope satisfies `5^2 = 25 > 16 = 2^4`), so the reverse-carry random series `Z_∞ = ∑_{t=0}^∞ 2^{c_1+…+c_t} / 5^{t+1}` converges almost surely to a smooth non-degenerate real law, and the central limit theorem on `S_m = 2m + O(√m)` produces a non-vanishing `Θ(m^{-1/2})` resonant peak!
- Thus **pointwise super-polynomial `p`-adic Fourier decay actually DOES separate `3n + 1` (`log₂ 3 < 2`) from `5n + 1` (`log₂ 5 > 2`)** — in contrast to `L^∞` / `L^2` exponential decay, which favored `5n + 1`!
- However, `3n - 1` (which also has `log₂ 3 < 2`, yet possesses nontrivial cycles like `5 → 7 → 10 → 5`) has the **exact same `3`-adic Fourier modulus** `‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖` and hence the **exact same `O_A(m^{-A})` decay**! Consequently, super-polynomial `3`-adic Fourier decay encodes the sub-critical drift condition `log₂ 3 < 2`, while ruling out nontrivial cycles (the distinction between `3n + 1` and `3n - 1`) still lies strictly outside `3`-adic Fourier analysis.

---

## 3. Lean 4 Theorem Inventory (`Collatz/Wave23/TaoSuperPolynomialDecayAndRenewal.lean`)

All **15 public theorems** live in `Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal`:

| # | Theorem | Pillar | Mathematical Content |
|---:|:---|:---:|:---|
| 1 | `wave20a_eq_wave20d_taoMu_and_fourierMu` | 1 | Exact equality of Wave 20A and Wave 20D/21C `taoMu` and `fourierMu` for all `m ≥ 1`. |
| 2 | `taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff` | 1 | Exact bridge `taoMu m y = Theory.syrLawQ m y` and `fourierMu m ξ = Theory.fourierCoeff (3^m) (Wave5.syrMass m) ξ` for all `m, ξ`. |
| 3 | `tao_fourier_projective_pow` | 1 | Exact projective valuation reduction `fourierMu m (3^r * η) = fourierMu (m - r) η` for `r < m`. |
| 4 | `tao_fourier_superpolynomial_decay` | 1 | All-`m` pointwise super-polynomial decay `‖fourierMu m ξ‖ ≤ C / m^A` (`A : ℕ` & real `A > 0`), plus all-frequency `v_3(ξ) = r < m` stratification `≤ C / (m - r)^A`. |
| 5 | `trunc_eq61_error_bound` | 2 | Exact `1 / 2^A` Eq. (6.1) finite-prefix truncation bound `‖(1/(2^L-1)) ∑_{a=1}^L 2^{L-a} g a - (1/2^A) ∑_{a=1}^A 2^{A-a} g a‖ ≤ 1 / 2^A` for `1 ≤ A ≤ L`, `‖g a‖ ≤ 1`. |
| 6 | `tao_fourier_m5_strict_primitive_drop` | 2 | Sharp all-`m ≥ 5` primitive upper bound `fourierSqNorm m ξ ≤ 1 / 59` for all `m ≥ 5, 3 ∤ ξ`. |
| 7 | `tao_fourier_m5_breaks_mersenne_bound` | 2 | Certified first refutation of `1 / (2^{m+1} - 1)` at `m = 5, ξ = 32 = 2^5`: `1/63 < 1/60 < fourierSqNorm 5 32 ≤ 1/59`. |
| 8 | `tao_mu_superpolynomial_l2_and_last_digit` | 3 | All-`m` `L^2` Haar smoothing `≤ 1/3^d + (C / h^A)^2` and last-digit fiber discrepancy `≤ (2/3) * (C / (m+1)^A)^2` directly on `taoMu`. |
| 9 | `tao_syrPushforward_superpolynomial_equidistribution` | 3 | Fine-scale `O_A(h^{-A})` `L^1`-Fourier & `L^2` equidistribution for mean-zero observables (`syrPushforwardDensity`) and Stage-1 → Stage-2 coarse-plus-fine log-weight transfer upgrade. |
| 10 | `tao_fourier5_projection_and_recursion` | 4 | Normalization, projective compatibility, exact Eq. (6.1)-style `5`-adic Fourier recursion, and monotone primitive decay propagation on `taoMu5`. |
| 11 | `two_pow_ord5_lte_lift_and_quintic_fold` | 4 | Exact `p = 5` LTE lift `2^{ord₅(m)} ≡ 1 + 3 · 5^m [MOD 5^{m+1}]`, exact quintic fiber-folding identity, and strict contraction `‖fiberFold5 m (e5 1 d)‖ < ∑ 2^{(4-t) ord₅(m)}` for all `m ≥ 1, 5 ∤ d`. |
| 12 | `tao_fourier5_mod_5_exact_and_uniform_gap` | 4 | Exact `m = 1` closed forms `(10 ± 3√5)/45`, sharp uniform gap `< 3/8` for all `m ≥ 1, 5^m ∤ ξ`, and first inversion `1/3 < fourierSqNorm5 1 1`. |
| 13 | `tao_fourier5_m2_and_m3_strict_drops_and_inversion` | 4 | Certified `m ≥ 2` (`≤ 9/50`) and `m ≥ 3` (`≤ 1/10`) `5n + 1` primitive drops + spectral inversion witnesses `1/7 < fourierSqNorm5 2 12` and `1/15 < fourierSqNorm5 3 48`. |
| 14 | `five_adic_reverse_carry_identity` | 4 | Exact modular reverse-carry identity at `ξ = 2^k`, convergent typical word `reverseCarry5 (replicate m 2) = 1 - (4/5)^m < 1`, and phase-transition inequalities `4/5 < 1 < 4/3`, `3^2 < 2^4 < 5^2`. |
| 15 | `tao_fourier_minus_identical_modulus_and_calibration` | 4 | Exact `3n - 1` pullback law on `taoMuMinus`, identical Fourier modulus `‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖`, full `O_A(m^{-A})` super-polynomial decay on `3n - 1`, and bundled 3-way calibration (`3n + 1` vs. `3n - 1` vs. `5n + 1`). |

---

## 4. Verification & Axiom Audit

- **Lean build:** Verified via `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave23/TaoSuperPolynomialDecayAndRenewal.lean` (`2m59.7s`, exit `0`; targeted imports only; zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero warnings).
- **Axioms:** All 15 `#print axioms` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python census script:** `python3 scripts/wave23_23b.py` executes cleanly in `3.08s` (`< 100 MiB` RAM) and reproduces all spectrum tables and certified integer rational tables (`--emit-tables`).
