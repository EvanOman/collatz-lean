# Theory Track T13: Usable-Prefactor Two-Log Measures, Unit-Constant Sylvester-30030, and an Effective `M^7` Kummer Divisor

- **Lean module:** [`Collatz/Theory/EffectiveLinearFormsAndPade.lean`](../../Collatz/Theory/EffectiveLinearFormsAndPade.lean) (`43` public theorems, `16` public definitions, `1,738` lines; imports only `Collatz.Theory.RhinWuTwoLogAndHermitePade` and `Collatz.Theory.InterpolationDeterminantTwoLogs`).
- **Exact certificate script:** [`scripts/theory_t13.py`](../../scripts/theory_t13.py) (pure standard library; `37` exact checks in about `4 s` and `23 MB`; `--search` adds the Kummer-scheme search and a 38th check; `--emit` prints the certificate data).
- **Verification:** `lake env lean Collatz/Theory/EffectiveLinearFormsAndPade.lean` exits `0` with `0` errors and `0` warnings. The last two runs on the final file took `48.7 s` and `47.7 s` (an earlier run took `62.8 s`); peak RSS `7.7 GB`, of which about `6.7 GB` is the import. No `sorry`, `admit`, `native_decide` or custom axiom. All `43` EOF `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`, except `kummerDen_pos`, which uses no axioms.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T13 files were created.

Throughout, `Λ = S log 2 − K log 3`. Everything below is effective and uses no Prime Number Theorem.

---

## 1. Results

| Quantity | Before | T13 | Theorem |
| --- | --- | --- | --- |
| All-height bound, optimal prefactor | T11: `log(4/3) / K^11` | **`log(4/3) / K^8.95`**, hence **`log(4/3) / K^9`** | `two_log_power_bound_sub_nine`, `two_log_power_bound_nine` |
| Unit prefactor, `K ≥ 2` | T11: `1 / K^11` | **`1 / K^8.95`**, **`1 / K^9`** | `two_log_power_bound_sub_nine_of_two_le`, `two_log_power_bound_nine_of_two_le` |
| Practical asymptotic bound | T12: `10^-176 / K^9.2`; `e^(-3·10^12) / K^8.84` | **`10^-174 / K^8.9`** | `two_log_power_bound_eightynine_tenths` |
| Exponent-one window, sharp constant | T5: flat `10^-101` for `K ≤ 10^100` | **`1 / (82 K)`** for `1 ≤ K ≤ 10^105` | `two_log_window_sharp`, `_nat` |
| Exponent-one window, long | none | **`1 / (12000 K)`** for `1 ≤ K ≤ 10^3500` | `two_log_window_large`, `_nat` |
| Three-regime floor | none | `twoLogFloor K ≤ |Λ|` | `two_log_floor_bound`, `twoLogFloor_linearFormBound` |
| Irrationality measure of `log 3 / log 2` | T12: `e^(-3·10^12) / K^10` | **`log(4/3) / K^9.95`** | `log_two_three_irrationality_measure_sub_ten` |
| `lcm(1..n)` upper bound, constant `1` | T11: `2.9^n` | **`2.86^n`** for all `n` | `lcmUpto_le_unit`, `psi_le_unit` |
| `lcm(1..n)` lower bound, constant `1` | T11: `2.54^n` for `n ≥ 97` | **`2.588^n`** for `n ≥ 101`; `2.588^n ≤ 8 lcm` for all `n` | `lcmUpto_ge_unit`, `lcmUpto_ge_unit_all`, `psi_ge_unit` |
| Effective `(5:4)` Padé divisor base | T11: `3.325`; T12: `4.18` with `e^(2·10^11)` | **`16/3`**, constant `2^22` (true rate `5.76`) | `kummerDivisor_growth` |
| Effective moving-shift separation | T11: `t ≤ 2^335 M^8` | **`t ≤ 2^399 M^7`** | `moving_shift_effective_pow_seven` |
| Effective multi-circuit base | T11: `√2.4390 ≈ 1.56173` | **`√2.4286 ≈ 1.55840`** | `twoCircuit_effective_sub_delta_seven`, `multiCircuit_effective_sub_delta_seven` |
| Inhomogeneous form `m log 2 + log e − k log 3 − log d` | none | `Λ'^7 ≥ 3^k d / (2^399 (2^m e)^7)` | `sunit_gap_pow_seven`, `inhomogeneous_three_log_bound` |

`sharp_linearFormBound_nine` packages `log(4/3) / K^9` as a `LinearFormBound`.

**What these do at Collatz scale.** For `K = 10^30` the certified floors are: T11 `10^-330.5`, T12 `10^-452`, T13 `10^-31.9`. With the sharp window the Wave 12D closing inequality `m (B^m log₂ X) < X / 82` at `B = 1.54812`, `X = 2^71` holds for every `m ≤ 82` and fails at `m = 83` (`window_closes_at_two_pow_71`, `window_fails_at_eighty_three`). Wave 12D's hypothetical unit-constant exponent-one line was `m ≤ 92`; T12's exponent with unit constant gave `m ≤ 2`, and with its real constant nothing.

---

## 2. How it works

### 2.1 Kernel logarithms and continued-fraction windows (Section 1)

- `serLoop a b` evaluates lower and upper integer bounds of `10^D Σ (a/b)^(i+1)/(i+1)` in `ℕ`, rounding outward at each step. `logSeries_enclosure` turns this into `logSeriesLo ≤ 10^D · (−log(1 − a/b)) ≤ logSeriesHi` for any `a < b`, any `D`, any number of terms. The values are never written as literals; the kernel computes them inside the certificate.
- `log_two_three_enclosure` uses the unimodular basis `log(9/8)`, `log(256/243)`.
- `best_approx_of_adjacent`: if `P₁Q₂ − P₂Q₁ = ±1` and the residuals `Pᵢu − Qᵢv` have opposite signs, then `|Su − Kv| ≥ |P₁u − Q₁v|` for every `0 < K < Q₂`.
- `cfLoop` walks the convergents of `log 3 / log 2`. Partial quotients are the base-`10^5` digits of one numeral. The state is two denominators and integer enclosures of `T|λᵢ|`, updated by `|λᵢ₊₁| = |λᵢ₋₁| − a|λᵢ|`, so a step costs one large multiplication. Each step checks `T ≤ c · Qᵢ · (lower bound of T|λᵢ|)`. `cfLoop_sound` is stated for arbitrary real `u, v`. `two_log_window_of_cfCheck` gives `|Λ| ≥ 1/(cK)` on `1 ≤ K ≤ Kmax`.
- Two instances: `c = 82`, `Kmax = 10^105` (213 partial quotients, 230 digits) and `c = 12000`, `Kmax = 10^3500` (6,753 partial quotients, 7,020 digits).
- The constants are forced by partial quotients. The script's running maxima of `⌈1/(q|qlog3 − plog2|)⌉` are `82` (from `a = 55`) until `q` has 107 digits, then `145, 1392, 3516, 4775, 7040, 11872` at `107, 115, 168, 273, 1408, 2235` digits. The sharp window cannot be extended past `10^106` with `c = 82`.

### 2.2 Unit-constant Sylvester-30030 (Section 2)

- T12 iterated its two step profiles six times from T11's bounds, and each step multiplied the additive error by 34. T13 uses the same profiles in a **coupled induction with pure linear hypotheses** `ψ(m) ≤ a m` for `m < n` and `b m ≤ ψ(m)` for `101 ≤ m < n`, with `a = log 2.86`, `b = log 2.588` (`sylv_unit_step`). The only error terms are T12's Stirling term `13(1 + log(n+1))` and one floor loss `b` per profile step.
- Per-`n` slack is `0.00189` (upper) and `0.00223` (lower), which closes the induction at `n ≥ 101000`. Every profile step is at most `1000`, so every `⌊n/s⌋ ≥ 101` and the lower hypothesis needs no constant.
- Base range `n < 101000`: `lcmTinyCheck` for `n < 300`, then `lcmCheckpointCheck` with 125 monotonicity checkpoints. `lcmRun` multiplies only when `gcd(k, l) ≠ k`, so the kernel creates about 9,700 large numerals. The base certificate takes roughly 6 s.
- The profile pair's fixed point is `2.8451 / 2.6007`. A smaller base than `2.86` needs a larger base range: `2.855` needs about `n ≈ 158000`.

### 2.3 Two-log measures (Section 3)

- T12's bridge `two_log_of_lcm_bound_rw` with `C = 1`, `L = 143/50`, `Q = 1106·10^148`, `ρ = 9464·10^13` gives `log Q / log ρ = 8.8974 ≤ 8.9` and prefactor `10^-174`.
- All-height statements glue three regimes: sharp window (`82K ≤ K^8` for `K ≥ 2`), long window (`12000K ≤ K^8`), and the asymptotic bound beyond `10^3500` (`10^174 ≤ K^(1/20)`). `K = 1` uses T6's `two_log_power_bound_optimal`.
- An all-height exponent `e` needs a window to `10^N` with `N ≥ 174/(e − 8.9)`: `N = 159` for `10`, `291` for `9.5`, `1741` for `9`, `3481` for `8.95`, `8701` for `8.92`.

### 2.4 Tailored Chebyshev scheme for the Kummer divisor (Section 4)

- T11's double-carry criterion says a prime power `q` divides every coefficient of the `(5:4)` rows when `2⌊n/q⌋ + ⌊b/q⌋ + 2 ≤ ⌊(2n+b+1)/q⌋`. T11 and T12 bounded the product of such primes as a difference of two Chebyshev bounds. T13 bounds it directly by a factorial quotient whose Legendre exponents sit under the double-carry indicator.
- `kummerDivisor r` is `(7r−1)! (2r−1)! W₁ W₂ / ((5r)! (4r)!)` in lowest terms, with `W₁, W₂` the prime powers in `(7r/2, 4r−1]` and `(7r/3, (14r−1)/5]`.
- `kummer_pointwise` reduces to a 280-case table in `A' = ⌊(140r−1)/q⌋`, `A = ⌊140r/q⌋ ∈ {A', A'+1}`. `kummerNum_factorization_le` sums it over prime powers. `kummerDivisor_dvd_Q_term` covers both rows `(5r−1, 4r)` and `(5r, 4r−1)`.
- Growth: Stirling gives `7 log 7 + 2 log 2 − 5 log 5 − 4 log 4 = 1.4153` per `r`; the two windows add `6.8 b − 5.8333 a = 0.3362` using Section 2. Total rate `1.7515`, base `5.76`. `M^7` needs `5.2966`.
- `pade54_row_separation_of_Q_divisor` and `moving_shift_of_Q_divisor` restate T11's transfer for **any** common divisor of the `Q`-coefficients. T11's versions required a divisor of its three-interval product, and `kummerDivisor` is not one.
- The reflection identity `F(x) + F(1−x) = −Σε` for integer floor combinations forces `Σε = 0` under `F ≤` (double-carry indicator). The exhaustive search (`--search`, periods 140 to 840) finds exactly two feasible schemes, zero and this one.

---

## 3. What the roadmap asked for and what is actually true

1. **"`log(4/3)/K^10` or `K^9.5` for all `K`."** Exceeded: `log(4/3)/K^8.95`.
2. **"A new exponent record below `8.84`."** Not obtained. T13's exponent with a usable constant is `8.9`. What changed is the prefactor at an exponent below `9`: `10^-174` in place of `e^(-3·10^12)`.
3. **"Effective `M^7` gives base `< 1.556`."** `M^7` is proved, but its base is `√(δ² − (δ−1)/7) = 1.5584`. A base below `1.556` is `M^6` (`1.5539`).
4. **"Effective `M^6`."** Not reachable this way. It needs divisor base `10.24`; this scheme gives `5.76`, and the full double-carry set gives about `16` under PNT. Reaching `10.24` needs `ψ(n)/n` within about `±1%` with unit constants, which no Chebyshev scheme provides.
5. **"Effective Baker / LMN bound."** For the homogeneous form this is already T10's `two_log_interpolation_bound`, `|Λ| ≥ exp(−145000 (log K + 1)²)`. For fixed bases `2, 3` it is weaker than every power bound here for large `K`. A Baker-type bound for the inhomogeneous form needs a three-variable zero estimate (Matveev / Baker–Wüstholz) and was not attempted.
6. **`inhomogeneous_three_log_bound` is not Baker-type.** It says `Λ' ≫ (3^k d)^(−6/7)` when `2^399 max(d,e)^7 < 3^k d`, against the trivial exponent `1`. It is exponential in `k`. It is one-sided (`3^k d < 2^m e`), as is T11's moving-shift lemma.

**Caveats.**
- The module uses `open private` on T11 lemmas `lcm_interval_card`, `divided_54_row`, `factor_blocks_54`, `delta_bounds'`, `bitHeight_nonneg''` and T12 lemmas `sylv_minorant`, `sylv_majorant`, `sylv_stirling`, `sigma_bounds`, `log_ratio_le`, `rwWeight_cast`, `log_aux_enclosures`, plus T12's private profile lists. Renaming any of these breaks T13.
- The closing-inequality theorems are numeric statements. They are not stated through Wave 12D's `Closes`, because that module is not imported.
- A scratch local search over schemes that violate the indicator and repair it with profile corrections found nothing better than the shipped scheme. That search was not exhaustive and is not in the shipped script.

---

## 4. Wiring formulas for Wave 13 / 14

1. **Linear-form floor.** Replace `sharp_linearFormBound_eleven` by `twoLogFloor_linearFormBound` wherever a `LinearFormBound` is consumed (`linearForm_chain_filter`, `circuit_denominator_of_linearFormBound`). For `K = circuitOdds cs ≤ 10^105` the floor is `1/(82K)`; `twoLogFloor_pos` supplies the positivity hypothesis.
2. **Cycle denominator.** With item 1, `circuit_denominator_of_linearFormBound` gives `2^S − 3^K ≥ 3^K / (82 K)` for `K ≤ 10^105`, and `≥ 3^K / (12000 K)` for `K ≤ 10^3500`.
3. **Fixed-base exclusion.** Given `Λ < m/X` and `K ≤ B^m log₂ X ≤ 10^105`, the contradiction is `82 · m · B^m · log₂ X < X`. At `X = 2^71`, `B = 1.54812`: every `m ≤ 82`.
4. **Multi-circuit height.** `circuitOdds cs ≤ 41 · m · bitHeight x · (√2.4286)^m` with `m = cs.length` replaces T11's `32 · m · bitHeight x · (√2.4390)^m`. Feeding this `K` into item 1 needs `K ≤ 10^105`, which holds for every `m` that item 3 can close at current valley floors.
5. **Moving shift.** `t = 3^k d`, `t + D = 2^m e` implies `t ≤ 2^399 max(D, d, e)^7`. Two-circuit form: `bitHeight z ≤ 2.4286 · bitHeight x + 35`.
6. **Chebyshev inputs.** `lcmUpto_le_unit` and `lcmUpto_ge_unit` replace `lcmUpto_le_sharp` and `lcmUpto_lower_sharp_of_ge` in the same shape (the lower bound starts at `n = 101` instead of `97`). T11's single-interval divisor `lcm(7r−1)/lcm(5r)` improves from base `3.325` to `2.588^7 / 2.86^5 ≈ 4.06`.
7. **Reusable engines.** `two_log_window_of_cfCheck` proves a window for any `c`, `Kmax` and word; `cfLoop_sound` works for any real pair `(u, v)` given enclosures. `logSeries_enclosure` gives any rational logarithm to any precision. `moving_shift_of_Q_divisor` accepts any divisor with `L^r ≤ 2^N G r`.

---

## 5. Suggested next steps

1. **Exponent `≈ 8.84` with constant `10^-174`.** Sharpen the Stirling term to `(F(n) − 3/2) log n + O(1)` using `−1 ≤ F ≤ 4`. A scratch estimate (not in the script) puts the reachable base near `2.851` at the same `n = 101000`.
2. **All-height `8.92`.** Extend the long window to `10^8701`. Kernel cost scales roughly quadratically in the digit count.
3. **Symmetric moving shift.** The case `3^k d = 2^m e + D` needs the mirrored Padé rows.
4. **`M^6`.** Needs a different row family or explicit `ψ` bounds of Rosser–Schoenfeld quality.
