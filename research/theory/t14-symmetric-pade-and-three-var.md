# Theory Track T14: Two-Sided Moving Shift, `2.85^n` Sylvester, `K^-8.84` with a Usable Prefactor, and the Three-Log Determinant

- **Lean module:** [`Collatz/Theory/SymmetricPadeAndThreeVarDet.lean`](../../Collatz/Theory/SymmetricPadeAndThreeVarDet.lean) (`41` public theorems, `5` public definitions, `2,088` lines; imports only `Collatz.Theory.EffectiveLinearFormsAndPade` and `Collatz.Theory.InterpolationDeterminantTwoLogs`).
- **Certificate script:** [`scripts/theory_t14.py`](../../scripts/theory_t14.py) (pure standard library; `58` checks, `38` exact and `20` floating-point, in about `9 s` and `21 MB`; `--emit` prints the checkpoint gap list).
- **Verification:** `lake env lean Collatz/Theory/SymmetricPadeAndThreeVarDet.lean` exits `0` with `0` errors and `0` warnings in `32 s` and `35 s` on the last two runs of the final file (peak RSS `7.8 GB`, of which about `6.8 GB` is the import). No `sorry`, `admit`, `native_decide` or custom axiom. All `41` EOF `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T14 files were created.

Throughout, `Λ = S log 2 − K log 3`, `δ = log₂ 3`, and `X = max(3^k d, 2^m e)`. Sections 1–4 of the Lean file are unconditional, effective, and use no Prime Number Theorem. Section 6 ends in a conditional theorem; its one open hypothesis is named in §2.5.

---

## 1. Results

| Quantity | T13 | T14 | Theorem |
| --- | --- | --- | --- |
| Moving shift, exponent `7` | one-sided (`3^k d < 2^m e`): `t ≤ 2^399 M^7` | **both signs:** `X ≤ 2^400 M^7` when `\|3^k d − 2^m e\|, d, e ≤ M` | `symmetric_sunit_gap_pow_seven`, `symmetric_sunit_gap_pow_seven_abs`, `moving_shift_effective_pow_seven_down` |
| Moving shift, best exponent | `7` | **`6.8`:** `X^5 ≤ 2^2083 M^34`, both signs | `symmetric_sunit_gap_frac`, `moving_shift_effective_frac_up`, `moving_shift_effective_frac_down` |
| Inhomogeneous form `Λ' = m log 2 + log e − k log 3 − log d` | one-sided | **both signs:** `\|Λ'\|^7 ≥ 1 / (2^400 X^6)` when `2^400 max(d,e)^7 < X` | `inhomogeneous_three_log_two_sided` |
| Two-circuit slope / multi-circuit base | `2.4286` / `√2.4286 ≈ 1.55840` | **`2.4261`** / **`√2.4261 ≈ 1.55759`** | `twoCircuit_effective_frac`, `multiCircuit_effective_frac` |
| `lcm(1..n)` upper bound, constant `1` | `2.86^n` | **`2.85^n`** for all `n` | `lcmUpto_le_unit_sharp`, `psi_le_unit_sharp` |
| `lcm(1..n)` lower bound, constant `1` | `2.588^n`, `n ≥ 101` | **`2.5968^n`**, `n ≥ 223`; with factor `3/2` from `n = 101`; with factor `9` for all `n` | `lcmUpto_ge_unit_sharp`, `_of_ge`, `_all`, `psi_ge_unit_sharp` |
| Stirling for `⌊n/d⌋!` | error `O(log n)` per factorial | exact `(1/2 − {n/d}) log n` term, constants `547/600`, `201/200` | `log_factorial_div_sharp` |
| Two-log, usable prefactor | `10^-174 / K^8.9` | **`10^-174 / K^8.84`** | `two_log_power_bound_884` |
| Two-log, all heights | `log(4/3) / K^8.95` | **`log(4/3) / K^8.89`**; `1 / K^8.89` for `K ≥ 2` | `two_log_power_bound_889`, `two_log_power_bound_889_of_two_le` |
| Three-regime floor | `twoLogFloor` | `twoLogFloorSharp K ≤ \|Λ\|` (tail `10^-174 / K^8.84`) | `two_log_floor_sharp_bound`, `twoLogFloorSharp_pos`, `twoLogFloorSharp_linearFormBound` |
| Irrationality measure of `log 3 / log 2` | `log(4/3) / K^9.95` | **`log(4/3) / K^9.89`** | `log_two_three_irrationality_measure_989` |
| `(5:4)` Kummer divisor growth | `(16/3)^r ≤ 2^22 G(r)` | **`5.94^r ≤ 2^27 G(r)`** | `kummerDivisor_growth_sharp` |
| Schwarz lemma for determinants | one variable, exponent `C(n,2)` | keyed, any number of variables; two-variable exponent `Σ_{T≤W} (n − T(T+1)/2)` | `det_keyed_mode_sums_le`, `det_keyed_series_add_error_le`, `det_exp_polynomial_two_var_add_error_le` |
| Three-logarithm lower bound | none | **conditional:** `\|Λ₃\| > q^W b₃ / (2 L R₃)` from one nonvanishing determinant, or from `ThreeLogZeroEstimate` | `three_log_of_nonvanishing_det`, `three_log_of_zero_estimate`, `three_log_collatz_of_zero_estimate` |
| Three-log zero estimate | none | proved only on large grids `K₁ L ≤ R₁ + 1`, `K₂ ≤ R₂ + 1` | `threeLogZeroEstimate_of_large_grid` |

Generic engines behind the first two rows: `sunit_block_cap`, `moving_shift_two_sided_of_Q_divisor`, `moving_shift_two_sided_frac_of_Q_divisor` (any common divisor `G` of the `Q`-coefficients with `L^r ≤ 2^N G(r)`, any rational exponent `(p+q)/q` with `(3^18)^q ≤ u^p`).

---

## 2. How it works

### 2.1 Two-sided moving shift (Section 1)

- T13's proof never used the sign of `3^k d − 2^m e`. With `r` the common block exponent, `3^k d = (3^18)^r a`, `2^m e = (2^27)^r b` and a row `(3^18)^r P − (2^27)^r Q = E`, the identity
  `(3^18)^r (bP − aQ) = E b + ((2^27)^r b − (3^18)^r a) Q`
  holds for either sign of the bracket, and only its absolute value `≤ M` is used. `sunit_block_cap` proves the cap `u^r ≤ 2^(40+N) M` this way from the **same two adjacent `(5:4)` rows**.
- T13's note said the case `3^k d = 2^m e + D` "needs the mirrored Padé rows". That was wrong. The script also confirms it numerically: the rows at the mirrored point `z = −1/8` give the same exponent as `z = 1/9` for all 46 coprime `p:q` with `q ≤ p ≤ 12`.
- Constants: `4096 (2^27 + 2) ≤ 2^40`; `u = 27`, `L = 16/3`, `3^18 = 27^6`, exponent of two `28 + 62·6 = 400`.

### 2.2 Sylvester-30030 with the sharp logarithmic term (Section 2)

- `log_factorial_div_sharp`: for `x = n/d`, `m = ⌊x⌋ ≥ 100`,
  `log m! = x (log x − 1) + (1/2 − {x}) log n ± (1/2) log d + c`, `c ∈ [547/600, 201/200]`.
- Summed over the Sylvester lists (`Σ ±1/d = 0`, `F(n) = Σ ±⌊n/d⌋ ∈ [−1, 4]`), the factorial combination satisfies `|T(n) − C n| ≤ (5/2) log n + {20.77 below, 15.02 above}` for `n ≥ 100100`. T12 and T13 used `13 (1 + log(n+1))`.
- Coupled induction with `a = log(57/20)`, `b = log(1623/625)`. The exact lower hypothesis starts at `223`, because `n = 222` is the only failure in `[101, 223)`. Four profile steps (`521, 629, 839` up, `494` down) can land in `[101, 223)` near `n = 101000`; they use the lossy hypothesis `b m − log(3/2) ≤ ψ(m)`.
- Slack at `n = 101000`: `9.01` (upper) and `8.14` (lower); per-`n` slopes `0.00067`.
- Base range `n < 101000`: `lcmTinyCheck2` for `n < 300` (four inequalities per `n`), then T13's `lcmCheckpointCheck` with `135` greedy gaps, both by `decide +kernel`.
- Kernel logarithms: `log(57/20) ∈ [1.047318967, 1.047319040]`, `log(1623/625) ∈ [0.954279891, 0.954279962]`, from T13's `logSeries_enclosure`.

### 2.3 Two-log measures (Section 3)

- T12's bridge `two_log_of_lcm_bound_rw` with `C = 1`, `L = 57/20`, `Q = 8594·10^147`, `ρ = 1217·10^14`: `Q^25 ≤ ρ^221`, so `log Q / log ρ = 8.8342 ≤ 8.84`. Prefactor: `(380 L² Q)^25 · 147^221 ≤ 10^4350` (true value `10^-173.6`).
- All-height `8.89`: T13's windows `1/(82K)` to `10^105` and `1/(12000K)` to `10^3500`, then `10^174 ≤ K^(1/20)`.

### 2.4 Exponent `6.8` (Section 4)

- Same divisor `kummerDivisor` and the same divisibility theorem as T13. Only the growth estimate changes: rate `7 log 7 − 6 log 2 − 5 log 5 + 6.8 b − 5.8333 a = 1.79504` per `r` (base `6.02`), against `1.7515` (base `5.76`) with T13's `a, b`.
- `kummerDivisor_growth_sharp` proves base `297/50 = 5.94` with the tangent `log r ≤ r/256 + 8 log 2 − 1`; additive loss `18.38 ≤ 27 log 2`.
- Transfer: `u = 121/4` satisfies `u · 76000000 ≤ 5.94 · 3^18` and `(3^18)^5 ≤ u^29`, so the exponent is `(29 + 5)/5 = 6.8` and the power of two is `28·5 + 67·29 = 2083`.
- Circuits: `circuitWindow_of_movingShift` and `twoCircuit_of_separation_window` with `A = 2083/5`, `L = 34/5` give slope `δ² − (δ − 1)·5/34 ≤ 2.4261`.

### 2.5 Three-logarithm determinant (Sections 5–6)

- **Keyed Schwarz lemma.** Rows are sums of modes of size `q^e`. Modes of weight below `W` are "pure": equal to a shape `v x` indexed by a key `x` of that weight. If at most `N(T)` keys have weight below `T`, then `|det| ≤ n! · q^(Σ_{T=1}^{W} (n − N(T))) · Π_i Σ_k |c_ik|`. `det_keyed_series_add_error_le` is the version for absolutely convergent series over any index type plus an entrywise error `B_i q^W`.
- **Two variables.** Keys are bidegrees, `N(T) = T(T+1)/2` (`card_bidegree_lt_le`). `det_exp_polynomial_two_var_add_error_le` bounds the determinant of `x_j^a y_j^b exp(λ_i x_j + μ_i y_j) + E_ij` on the polydisc of radius `qR` by `n! · q^schwarzExponent₂(n, W) · Π (R^(a+b) e^((|λ|+|μ|)R) + B_i)`. For `W ≈ √(2n)` the exponent is `≈ (2√2/3) n^(3/2)`.
- **The matrix.** `threeLogMatrix α₁ α₂ α₃ b₁ b₂ b₃ k m l r s t` has entries `u^k v^m (α₁^r α₂^s α₃^t)^l` with `u = r b₃ − t b₁`, `v = s b₃ − t b₂`. `threeLog_factorization`:
  `(α₁^r α₂^s α₃^t)^l = exp(l (β₁ u + β₂ v)) · exp(l t Λ₃ / b₃)`, `βᵢ = log αᵢ / b₃`, `Λ₃ = b₁ log α₁ + b₂ log α₂ + b₃ log α₃`.
- **Liouville.** `det_liouville_of_column_denominators` is exact for any rational matrix with column denominators. `threeLog_liouville` specialises it: a nonzero determinant with `αᵢ = pᵢ/dᵢ` has `|det| ≥ (d₁^R₁ d₂^R₂ d₃^R₃)^(−LN)`.
- **Conditional bound.** `three_log_of_nonvanishing_det`: if one `N × N` determinant (row degrees `k + m ≤ K`, `l ≤ L`; column exponents `≤ R₁, R₂, R₃`) is nonzero and
  `N! · q^schwarzExponent₂(N, W) · (2 Rad^K exp(L (|log α₁| + |log α₂|) Rad / b₃))^N · (d₁^R₁ d₂^R₂ d₃^R₃)^(LN) < 1`,
  with `R₁ b₃ + R₃ |b₁| ≤ q Rad` and `R₂ b₃ + R₃ |b₂| ≤ q Rad`, then `q^W b₃ < 2 L R₃ |Λ₃|`.
- **The single open lemma.** `ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃` states: no nonzero rational polynomial of degree `< K₁, < K₂, < L` in `(u, v, Y)` vanishes at all points `(r b₃ − t b₁, s b₃ − t b₂, α₁^r α₂^s α₃^t)`, `r ≤ R₁`, `s ≤ R₂`, `t ≤ R₃`. `threeLog_minor_of_zero_estimate` turns it into a nonzero minor (via T10's `exists_nonzero_column_minor`), and `three_log_of_zero_estimate` is the lower bound with this as the only non-numerical hypothesis (`N = K₁ K₂ L`, `K = K₁ + K₂`).
- **What is proved about it.** `threeLogZeroEstimate_of_large_grid`: it holds when `α₁ > 0`, `α₁ ≠ 1`, `α₂ ≠ 0`, `b₃ ≠ 0`, `K₁ L ≤ R₁ + 1`, `K₂ ≤ R₂ + 1`. The proof uses only the slice `t = 0`: T10's two-block estimate in `r`, then a root count in `s`.

---

## 3. What the roadmap asked for and what is actually true

1. **"Mirrored `(5:4)` rows for the downward case."** Not needed; the existing rows prove both signs (§2.1).
2. **"`lcm ≤ 2.851^n` or `2.852^n`."** `2.85^n` is proved. This matters: at `L = 2.851` the degree-72 kernel gives exponent `8.8403`, which misses `8.84`; at `2.85` it gives `8.8342`. The step would fail below about `2.8496` at base range `101000`. The profile pair's fixed point is `2.8451 / 2.6007`.
3. **"Lower bound towards `2.596^n`."** `2.5968^n` is proved, but only from `n = 223`.
4. **"`10^-174 / K^8.85` or `K^-8.84`."** `K^-8.84` with `10^-174` is proved.
5. **"All-height `log(4/3)/K^8.90` or `K^8.88`."** `8.89` is proved. `8.88` needs a window to `10^4350`; the available one stops at `10^3500`.
6. **"Any `(p:q)` family with effective exponent below `7`?"** The `(5:4)` rows themselves now give `6.8`. The script's search found nothing better:
   - Window-only effective divisors (double-carry intervals with the new Chebyshev constants) never reach `7`; the best is `7.21` at `11:9`.
   - Factorial-ratio schemes with at most three factors a side plus compensated windows: `(5:4)` gives `6.771` and the search returns exactly T13's `kummerDivisor`. Next best are `(7:6)` at `7.03` and `(9:8)` at `7.33`; `(6:5)` and `(4:3)` get no scheme and stay at `7.36` and `8.91`.
   - Evaluation point `13/256` (blocks `3^5`, `2^8`) gives no finite exponent for any row.
   - PNT ceilings (full double-carry set): `5.44` at `11:9`, `5.48` at `5:4`. With `kummerDivisor` and PNT-quality Chebyshev constants `(5:4)` would give `5.93`.
   - Simultaneous three-point Padé families were **not** tested.
7. **"Conditional three-log Baker/Laurent bound isolating one zero-estimate lemma."** Done as stated, with these limits:
   - The zero estimate is proved only on large grids. There the analytic budget of the Collatz form can never hold: it needs `(2/3)√(2 K₁K₂L) · log(1/q)` per row to exceed both `L log 3 · (K₁L − 1)/q` and `K₂ log Rad`, which is contradictory for every `K₁, L ≥ 1` (the case `K₁ = L = 1` fails on the `K₂ log Rad` term alone). The script confirms this on its search grid. So **no unconditional three-log bound follows from T14**.
   - At the column-count limit `K₁K₂L ≤ (R₁+1)(R₂+1)(R₃+1)` the budget is satisfiable. For the Collatz form with `h = log max(d, e) = 44.4`, the script finds `−log|Λ'| ≤ 1.2·10^21` at `m = 10^6` and `8.4·10^22` at `m = 10^30`. These are polylogarithmic in `m` but beat the unconditional `(6/7) m log 2` only from `m` between `10^20` and `10^24` on. The constants are far from Matveev's.
   - `ThreeLogZeroEstimate` is not true for all parameters at the column-count limit (it fails, for example, when the `αᵢ` are multiplicatively dependent). T15 has to supply the hypotheses, in the style of Philippon's zero estimate.

**Caveats.**
- The module uses `open private` on T12 lemmas `sylv_minorant`, `sylv_majorant`, `sigma_bounds`, `sylv_tail_lower`, `sylv_tail_upper`, `log_composites`, `log_aux_enclosures` and T12's private lists `upsG`, `downsG`, `upsGt`, `upsH`, `upsHt`, `downsH`, `sPos`, `sNeg`. Renaming any of these breaks T14.
- `three_log_of_nonvanishing_det` requires `b₃ > 0` and is only useful when `b₃` is the largest coefficient; otherwise `Rad / b₃` grows with the coefficients. `three_log_collatz_of_zero_estimate` orders the logarithms as `α = (3, e/d, 2)`, `b = (−k, 1, m)` for this reason.
- The row search and all budget numbers in §3.6–3.7 are floating-point computations in the script. Nothing in the Lean file depends on them.

---

## 4. Wiring formulas for Wave 14 / 15

1. **Symmetric moving shift.** For positive `d, e` and `M ≥ max(|3^k d − 2^m e|, d, e)`: `5 log₂ X ≤ 2083 + 34 log₂ M` (`symmetric_sunit_gap_frac`), and `log₂ X ≤ 400 + 7 log₂ M` (`symmetric_sunit_gap_pow_seven`). No sign hypothesis; `symmetric_sunit_gap_pow_seven_abs` takes `M` as that maximum directly.
2. **One-sided shapes.** `t = 3^k d` with `t + D = 2^m e` or `t = 2^m e + D` gives `t^5 ≤ 2^2083 max(D, d, e)^34` (`moving_shift_effective_frac_up`, `_down`).
3. **Circuits.** `bitHeight z ≤ 2.4261 · bitHeight x + 38` for two fitted circuits; `circuitOdds cs ≤ 44 · m · bitHeight x · (√2.4261)^m`, `m = cs.length`. These replace T13's `2.4286`, `35`, `41`.
4. **Linear-form floor.** `twoLogFloorSharp_linearFormBound` replaces `twoLogFloor_linearFormBound`. Below `10^3500` the two floors agree; above, the tail is `10^-174 / K^8.84`.
5. **Chebyshev inputs.** `ψ(n) ≤ n log 2.85` for all `n`; `ψ(n) ≥ n log 2.5968` for `n ≥ 223`. For a window `(x, y]` with `x ≥ 223`: `ψ(y) − ψ(x) ≥ 0.95428 y − 1.04732 x`.
6. **Any other common divisor.** `moving_shift_two_sided_frac_of_Q_divisor` needs `L^r ≤ 2^N G(r)`, `G(r)` dividing the `Q`-coefficients of both rows, `u · 76000000 ≤ L · 3^18`, `u · 22800000 ≤ L · 2^27`, `(3^18)^q ≤ u^p`. It returns `X^q ≤ 2^(28q + (40+N)p) M^(p+q)`. Exponent `6.5` needs `L ≥ 7.15`; `6` needs `L ≥ 10.24`.
7. **Three logarithms (Wave 15, after T15).** For `Λ' = m log 2 + log e − k log 3 − log d`, with `N = K₁K₂L`, `q ≤ 1 ≤ Rad`, `R₁ m + R₃ k ≤ q Rad`, `R₂ m + R₃ ≤ q Rad`, the hypothesis `ThreeLogZeroEstimate 3 (e/d) 2 (−k) 1 m K₁ K₂ L R₁ R₂ R₃`, and
   `N! · q^schwarzExponent₂(N, W) · (2 Rad^(K₁+K₂) exp(L (log 3 + |log(e/d)|) Rad / m))^N · d^(R₂ L N) < 1`,
   `three_log_collatz_of_zero_estimate` gives `|Λ'| > q^W m / (2 L R₃)`.
8. **Reusable engines.** `det_keyed_series_add_error_le` handles any number of variables once a key-count `N(T)` is supplied (three variables: `N(T) = C(T+2, 3)`). `det_liouville_of_column_denominators` works for any rational matrix.

---

## 5. Suggested next steps

1. **T15: the zero estimate.** Prove `ThreeLogZeroEstimate` for `K₁K₂L ≤ c (R₁+1)(R₂+1)(R₃+1)` under multiplicative independence of `2, 3, e/d` and the subgroup conditions of Philippon's theorem for `G_a² × G_m`. Everything else in the three-log bound is already in Lean.
2. **Better three-log constants.** The row cost `L (log 3 + h) Rad / m` dominates the budget. Removing `h` from the analytic term (it is needed only in the Liouville term) or using Laurent's one-additive-variable layout would cut the bound by orders of magnitude.
3. **All-height `8.88` or `8.86`.** Extend T13's long window to `10^4350` or `10^8700`.
4. **Exponent below `6.77`.** The `(5:4)` scheme's rate is capped at `1.795` by the Chebyshev constants `2.85 / 2.5968`. A larger base range moves them towards `2.8451 / 2.6007`, which gives about `6.74`. Exponent `6` needs base `10.24`, out of reach without explicit `ψ` bounds of Rosser–Schoenfeld quality.
5. **Simultaneous Padé.** Not examined here.
