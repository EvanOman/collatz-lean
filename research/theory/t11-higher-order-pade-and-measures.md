# Theory Track T11: Sylvester-2310 LCM Bounds, Asymmetric (5:4) Kummer Padé Separation, and Exponent-11 Effective Two-Log Measures

- **Lean module:** [`Collatz/Theory/HigherOrderPadeAndMeasures.lean`](../../Collatz/Theory/HigherOrderPadeAndMeasures.lean) (`46` public theorems/lemmas; `3,098` lines)
- **Exact certificate script:** [`scripts/theory_t11.py`](../../scripts/theory_t11.py)
- **Verification:** `lake env lean Collatz/Theory/HigherOrderPadeAndMeasures.lean` exits `0` in `52.5s` with `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms. Every public theorem/lemma has an EOF `#print axioms` check showing only subsets of `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement check:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged).

---

## 1. Headline Improvements over T8 (`ChebyshevAndSharpPade.lean`)

| Quantity | T8 Baseline (`ChebyshevAndSharpPade.lean`) | T11 Record (`HigherOrderPadeAndMeasures.lean`) | Improvement |
| --- | --- | --- | --- |
| Effective `lcmUpto n` upper bound | `lcmUpto n ≤ 3^n` (Hanson) | `lcmUpto n ≤ (29/10)^n` (`lcmUpto_le_sharp`) | `3.00 → 2.90` (`ψ(n) ≤ n log 2.9`) |
| Effective `lcmUpto n` lower bound | `(49/20)^n / 4 ≤ lcmUpto n` (`2.45^n/4`) | `(127/50)^n ≤ lcmUpto n` for `n ≥ 97` (`lcmUpto_lower_sharp_of_ge`), `(127/50)^n ≤ 5 · lcmUpto n` all `n` (`lcmUpto_lower_sharp`) | `2.45 → 2.54` (unit prefactor for `n ≥ 97`) |
| Effective moving-shift Padé separation | `t ≤ 2^174 · M^14` | `t ≤ 2^335 · M^8` (`moving_shift_effective_pow_eight`) | `M^14 → M^8` (beats T8's PNT `M^9` effectively!) |
| Effective multi-circuit growth base | `√2.4704 ≈ 1.57175^m` | `√2.4390 ≈ 1.56173^m` (`multiCircuit_effective_sub_delta_eight`) | Beats T8 effective (`1.57175`) AND T8 PNT (`1.56435`) |
| Weak-PNT moving-shift Padé separation | `∃ A, t ≤ 2^A · M^9` | `∃ A, t ≤ 2^A · M^6` (`moving_shift_pnt_pow_six`) | `M^9 → M^6` |
| Weak-PNT multi-circuit growth base | `√2.4472 ≈ 1.56435^m` | `√2.4147 ≈ 1.55393^m` (`multiCircuit_pnt_sub_delta_six`) | Beats T8 PNT (`1.56435`) and Wave 9A (`1.558383`) |
| Effective two-log power bound (asymptotic) | `10^{-69} · K^{-17}` | `10^{-33} · K^{-32/3}` (`two_log_power_bound_thirtytwo_thirds`, `32/3 ≈ 10.667`) | `-6.33` in exponent, `+36` orders of magnitude in prefactor |
| Effective two-log measure (all heights, `log(4/3)` prefactor) | `log(4/3) / K^18` (`1 / K^18` for `K ≥ 2`) | `log(4/3) / K^11` (`two_log_power_bound_eleven`), `1 / K^11` for `K ≥ 2` (`two_log_power_bound_eleven_of_two_le`), `LinearFormBound` (`sharp_linearFormBound_eleven`) | **`18 → 11`** (strictly unconditional & effective) |
| Weak-PNT two-log irrationality measure | *(not in T8)* | `∃ C > 0, C / K^9 ≤ |S log 2 - K log 3|` (`two_log_power_bound_nine_pnt`, `μ ≈ 8.929 < 9`) | First single-digit unconditional two-log exponent in the repo |

---

## 2. Proof Architecture (Three Reusable Sub-Libraries)

### Section 1 (`SylvesterLCM`, 8 public theorems)
- **Tight elementary Stirling sandwich (`stirling_log_factorial_bounds`):** Proves `m log m - m + (1/2) log m + 5/6 ≤ log(m!) ≤ m log m - m + (1/2) log m + 11/12` (gap `1/12`) for all `m ≥ 1` via a short derivative monotonicity argument on `log(m!) - (m + 1/2) log m + m`.
- **Sylvester-2310 coupled Chebyshev identity (`sylvester2310_upper_dvd`, `sylvester2310_lower_dvd`):** Uses the period-`2310` identity
  $$1 + \frac{1}{6} + \frac{1}{10} + \frac{1}{2310} = \frac{1}{2} + \frac{1}{3} + \frac{1}{5} + \frac{1}{7} + \frac{1}{11}$$
  with residue weight `F(k) ∈ {-1, 0, 1, 2}` and `log C = 0.998405`. Conditioning the residual function `φ(r)` on the exact value of `F(r)` via pure-`ℤ` `decide +kernel` certificates over `0 ≤ r < 2310` keeps the coupled upper/lower induction tight enough to close at `n ≥ 3500`.
- **Compressed base verification + corollaries (`lcmUpto_le_sharp`, `lcmUpto_lower_sharp_of_ge`, `lcmUpto_lower_sharp`, `psi_le_log_sharp`, `theta_le_log_sharp`):** Base range `[0, 3500)` is certified in seconds via 200 small steps plus 49 monotonicity checkpoints (`sylvCheckpointCheck`), yielding `(Nat.lcmUpto n : ℝ) ≤ (29/10)^n` for all `n` and `(127/50)^n ≤ (Nat.lcmUpto n : ℝ)` for all `n ≥ 97` (`(127/50)^n ≤ 5 · lcmUpto n` for all `n`).

### Section 2 (`KummerPade54`, 22 public theorems)
- **Reusable Kummer double-carry API (`double_carry_forces_choose_carry`, `doubleCarryExp_le_factorization_Q_term`, `dvd_pade_polynomials_of_Q_terms`):** For any Padé row `(n, b)` and any prime power `q = p^i`, the condition `2 ⌊n/q⌋ + ⌊b/q⌋ + 2 ≤ ⌊(2n + b + 1)/q⌋` forces at least one base-`p` carry in `binom(b + j, j)` or `binom(2n - j, n)` for every `0 ≤ j ≤ n`. This extracts the full common binomial GCD across all terms of `padeQ` and (via `padeP` / `padeE` integral identities) divides both `9^n padeP` and `9^n padeQ`.
- **Asymmetric `(5:4)` Padé rows at `z = 1/9`:** Balancing `n : b = 5 : 4` (rows `(5r - 1, 4r)` and `(5r, 4r - 1)` targeting `9^{9r} = 3^{18r}` vs `8^{9r} = 2^{27r}`) equalizes the `Q`- and `E`-slack. Exact 3-piece unimodal derivative bounds (`pade54_integrand_Q_le`, `pade54_integrand_E_le`) certify `M_Q ≤ 2895/10^7` and `M_E ≤ 7818/10^7` with zero grid certificates, giving `|Q_r| ≤ 4096 · 76000000^r / G(r)` and `|E_r| ≤ 4096 · 22800000^r / G(r)`.
- **Effective `M^8` and Weak-PNT `M^6`:**
  - Effective single-interval divisor `pade54DivisorEff r = lcmUpto(7r - 1) / lcmUpto(5r)` grows at rate `(127/50)^7 / (29/10)^5 > 133/40 = 3.325`, yielding `u = 16.94`, `u^7 > 9^9`, hence `t ≤ 2^335 · M^8` (`moving_shift_effective_pow_eight`) and multi-circuit base `√2.4390 ≈ 1.56173` (`multiCircuit_effective_sub_delta_eight`).
  - Weak-PNT 3-interval divisor `pade54DivisorPNT r` over `(5r, 7r-1] ⊔ (5r/2, (14r-1)/5] ⊔ (5r/3, (14r-1)/8]` has total logarithmic length `2.3833r` (`L = 10.7 < exp(2.371)`), yielding `u = 54.5`, `u^5 > 9^9`, hence `∃ A, t ≤ 2^A · M^6` (`moving_shift_pnt_pow_six`) and multi-circuit base `√2.4147 ≈ 1.55393` (`multiCircuit_pnt_sub_delta_six`).

### Section 3 (`BalancedLaurentTwoLog`, 16 public theorems)
- **Eliminating the residual lower-bound factor `T` (`effective_two_log_of_opposite_sign_rows`):** Replaces T5/T8's 2×2 determinant non-vanishing argument (which lost a huge `T`-factor in the exponent denominator) with two rows `(q₁, a₁, b₁)` and `(q₂, a₂, b₂)` having opposite denominator signs `q₁ · q₂ < 0` and matching residual signs `r_k < 0 < s_k`. For any positive `m, n`, the two integer combinations `m a_k - n b_k` cannot both vanish because their difference from `(m α - n β) q_k` has opposite signs relative to `q_k`, immediately yielding `μ = log Q / log ρ` with zero `T`-loss.
- **Balanced `(3, 4, 6, 5)` positive-root kernel:** Using the unimodular basis `log(4/3) = 2 log 2 - log 3`, `log(3/2) = log 3 - log 2` (where `K < S < 2K` gives `m + n = K`, `two_log_power_transfer_346`) and the degree-8 kernel
  $$K(x) = \frac{(x - 3)^2 (x - 4)^3 (x - 6)^2 (x - 5)}{x^4}, \qquad P_n(x) = K_{\mathrm{num}}(x)^{2n} (x - 4),$$
  every root is strictly positive (`3, 4, 5, 6`), so `pos_root_alternating_mul` proves that adjacent coefficients `(balPolynomial n).coeff (8n)` and `(balPolynomial n).coeff (8n - 1)` have strictly opposite signs (`balCoeff_opposite_sign`). Both shifted integrals clear with `lcmUpto (8n + 2)` (`bal_two_row_approximants`), a 2100-cell rational grid certifies `|K(x)| ≤ 163/50000` on `[3, 6]` (`balKernel_abs_le`), and `∫_4^6 (x - 4) dx = 2` keeps the remainder prefactor at `2 · L^2`.
- **Two-log measure records:**
  - General LCM-to-measure bridge (`two_log_of_lcm_bound`).
  - Effective `32/3` bound (`two_log_power_bound_thirtytwo_thirds`): `1 / (10^33 · K^{32/3}) ≤ |S log 2 - K log 3|` (from `Q = 39 · 10^{12}`, `ρ = 18809/1000`, `Q^3 ≤ ρ^{32}`).
  - All-height `K^{11}` records (`two_log_power_bound_eleven_of_two_le`, `two_log_power_bound_eleven`, `sharp_linearFormBound_eleven`): bridged across `K ≤ 20` (`65/41`), `K ≤ 10^{10}` (`217976794617/137528045312`), `K ≤ 10^{100}` (`log_two_log_three_finite_gap`), and `K > 10^{100}` (`10^{33} ≤ K^{1/3}`).
  - Weak-PNT `K^9` record (`two_log_power_bound_nine_pnt`): using `L = 272/100 > e`, `Q = 24 · 10^{12}`, `ρ = 31`, `Q ≤ ρ^9` (`μ ≈ 8.929 < 9`).

---

## 3. Recommended Wave 12 / T12 Priorities

1. **Immediate wiring into Wave 9A / 10 / 11 overlap & circuit-elimination engines:**
   - Substitute `sharp_linearFormBound_eleven` (replacing T8's `K^18`) and `multiCircuit_effective_sub_delta_eight` / `multiCircuit_pnt_sub_delta_six` (replacing T8's `1.57175` / `1.56435`) directly into the multi-circuit and low-`S/K` elimination pipelines; the `18 → 11` drop slashes the effective cutoff height `K_0` exponentially in Baker-free cycle bounds.
2. **Effective two-log exponent `< 9` (toward Rhin–Wu `μ < 8`):**
   - Apply Kummer prime-cancellation to the `(3, 4, 6, 5)` balanced Laurent integral (or a 2D Beukers/Rhin-style integral over `[0, 1]^2` for `log(4/3)` and `log(3/2)`). Cancelling even a single prime-power interval of logarithmic length `~0.6r` in `lcmUpto(8n + 2)` drops the effective exponent from `10.67` straight below `8.5` (and Weak-PNT below `7.5`).
3. **Effective moving-shift Padé `M^7` and Weak-PNT `M^5`:**
   - Combine a sharper Sylvester/Chebyshev identity (e.g., period `30030` pushing `lcmUpto n ≤ 2.83^n` and `≥ 2.60^n`) with two-interval effective Kummer cancellation on the `(5:4)` (or `(6:5)`) Padé sequence to reach `t ≤ 2^A · M^7` effectively (`base < 1.558`, beating Wave 9A's `1.558383` completely effectively!).
   - For Weak-PNT `M^5`, explore higher-order Padé / Hermite–Padé simultaneous approximants to `(1 - z)^{1/3}, (1 - z)^{2/3}` or `(1 - 1/9)^k` with Bennett/Chudnovsky denominator cancellation.
