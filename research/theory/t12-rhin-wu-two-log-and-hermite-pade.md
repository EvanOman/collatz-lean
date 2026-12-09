# Theory Track T12: Sylvester-30030 Chebyshev Bounds, a Degree-72 Rhin-Type Kernel, and the First Completely Effective Single-Digit Two-Log Measure

- **Lean module:** [`Collatz/Theory/RhinWuTwoLogAndHermitePade.lean`](../../Collatz/Theory/RhinWuTwoLogAndHermitePade.lean) (`33` public theorems, `1,851` lines, single import `Collatz.Theory.HigherOrderPadeAndMeasures`).
- **Exact certificate script:** [`scripts/theory_t12.py`](../../scripts/theory_t12.py) (pure standard library, `38` exact integer/rational certificates, `~1.2 s`, `14 MB`; `--design` re-derives the step profiles by dynamic programming and adds a 39th check).
- **Verification:** `lake env lean Collatz/Theory/RhinWuTwoLogAndHermitePade.lean` exits `0` in `33.6 s` (peak RSS about `7.8 GB`, of which about `6.7 GB` is the import alone), `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms. All `33` EOF `#print axioms` lines show exactly `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T12 files were created.

---

## 1. Results

| Quantity | T11 | T12 (this module) | Theorem |
| --- | --- | --- | --- |
| Effective two-log exponent, all `K ≥ 1`, explicit constant, **zero PNT** | `log(4/3) / K^11` (asymptotically `10^-33 / K^10.667`) | **`e^(-3·10^12) / K^8.84`**, hence **`e^(-3·10^12) / K^9`** | `two_log_power_bound_effective_sub_nine`, `two_log_power_bound_nine_effective` |
| Effective irrationality measure of `log 3 / log 2` | `≤ 12` | **`≤ 10`**: `\|log 3/log 2 − S/K\| ≥ e^(-3·10^12) / K^10` | `log_two_three_irrationality_measure_ten` |
| Effective exponent with a *practical* constant (uses only T11's `lcm ≤ 2.9^n`) | `10^-33 / K^10.667` | **`10^-176 / K^9.2`** | `two_log_power_bound_fortysix_fifths` |
| Weak-PNT exponent (`∃ C > 0`) | `C / K^9` (`μ ≈ 8.93`) | **`C / K^8.1`** (`μ ≈ 8.06`) | `two_log_power_bound_eightyone_tenths_pnt` |
| `ψ(n)` upper bound | `n log 2.9` | **`1.0464535 n + 5196160307 (1 + log(n+1))`** (base `2.8475`) | `psi_le_sylvester30030` |
| `ψ(n)` lower bound | `n log 2.54 − log 5` | **`0.9551126 n − 5196160307 (1 + log(n+1))`** (base `2.5990`) | `psi_ge_sylvester30030` |
| `lcm(1..n)` exponential bounds | `≤ 2.9^n`, `≥ 2.54^n / 5` | **`≤ e^(2·10^11) · 2.85^n`**, **`≥ 2.592^n / e^(2·10^11)`** | `lcmUpto_le_sylvester30030`, `lcmUpto_ge_sylvester30030` |
| Effective `(5:4)` Padé common-divisor base | `3.325` | **`4.18`** (moving-shift exponent stays `M^8`) | `pade54_divisor_growth_sylvester30030` |
| Kummer–Lucas prime cancellation | prime-power double-carry criterion for Padé rows | general Frobenius-split criterion for Laurent kernels | `FrobeniusSplit.coeff_dvd`, `.linear_pow`, `.mul` |

`sharp_linearFormBound_nine_effective` packages the `K^9` bound as a `LinearFormBound` for the circuit-chain filters.

**Read the constants carefully.** The single-digit exponent is completely effective, but the prefactor `e^(-3·10^12)` is astronomically small. The `K^8.84` theorem only overtakes `10^-176 / K^9.2` beyond `K ≈ exp(8·10^12)`, and `10^-176 / K^9.2` only overtakes T11's `log(4/3) / K^11` beyond `K ≈ 10^98`. For every height that the cycle-elimination pipelines currently touch, T11's `sharp_linearFormBound_eleven` is still the stronger statement. A `log(4/3) / K^9` all-height bound was **not** obtained.

---

## 2. How it works

### 2.1 Sylvester-30030 by coupled iteration (Section 1, no base-case table)

- **Reusable engine.** `sylvester_profile_dvd` / `sylvester_profile_log`: for lists `A, B` of step positions and `X, Y` of divisors, a pointwise inequality `#{s∈A : s ≤ k} + Σ_X ⌊k/d⌋ ≤ #{s∈B : s ≤ k} + Σ_Y ⌊k/d⌋` yields `∏_A lcm(1..n/s) · ∏_X (n/d)! ∣ ∏_B lcm(1..n/s) · ∏_Y (n/d)!` (Legendre + `factorization_lcmUpto`), and then a linear inequality between values of `ψ` and `log (n/d)!`.
- **Scheme.** Sylvester's `[1, 6, 10, 14, 105; 2, 3, 5, 7, 11, 13, 385, 1001]` (period `30030`, Stirling constant `C = 0.98859892`, floor function `F ∈ [−1, 4]`). The global range of `F` is proved **without** enumerating `30030` residues: split off the period-`210` part (a `210`-row `decide`) and bound the four floors at `11, 13, 385, 1001` by `1/11 + 1/13 + 1/385 + 1/1001 = 36/210` with `linarith`.
- **Profiles.** A 34-jump minorant `G ≤ F` and a 27-jump majorant `F ≤ H`, both truncated at `1000` and found by dynamic programming (`--design`). They skip up/down excursions of `F` shorter than the ratio `a/b`, which is what makes them better than following `F` literally.
- **Stirling.** `|Σ ε_d log ⌊n/d⌋! − C n| ≤ 13 (1 + log(n+1))` from T11's `stirling_log_factorial_bounds`.
- **Iteration.** One step maps bounds `(a, b, B)` to `(C + a σ₁ − b σ₂, C + b σ₃ − a σ₄, 34 B + 45)`. Six steps from T11's `(log 2.9, log 2.54, 2)`:

  | step | upper base | lower base | `B` |
  | --- | --- | --- | --- |
  | 0 (T11) | 2.9000 | 2.5400 | 2 |
  | 1 | 2.8839 | 2.5727 | 113 |
  | 2 | 2.8674 | 2.5846 | 3 887 |
  | 3 | 2.8579 | 2.5914 | 132 203 |
  | 4 | 2.8525 | 2.5954 | 4 494 947 |
  | 5 | 2.8493 | 2.5977 | 152 828 243 |
  | 6 | **2.8475** | **2.5990** | 5 196 160 307 |

  The fixed point of this profile pair is `2.8451 / 2.6007`; with truncation at `2000` it is `2.8413 / 2.6037`, i.e. Sylvester's 1892 constants `1.04423 / 0.95695`.
- **Why the constant is huge.** Each step multiplies the additive error by the number of jumps (`34`). Trading `B (1 + log(n+1))` for a pure exponential costs `e^(31 B) ≈ e^(1.6·10^11)`. Getting a constant near `1` would need T11-style base-case verification up to roughly `n ≈ 10^5`.

### 2.2 The kernel (Section 2)

```
K(x) = (x−8)^14 (x−9)^23 (x−10)^5 (3x−32)^3 (x−11) (x−12)^26 / x^36   on [8, 9] ∪ [9, 12]
```

- Integrals of `K^(2n) (x−9) / x` and `K^(2n) (x−9)` over `[8, 9]` and `[9, 12]` give simultaneous approximants to `log(9/8)` and `log(4/3)` with denominator `lcm(1..72n+2)`; T11's opposite-sign two-row criterion applies unchanged.
- It is the image under `x = 3y` of the integer-root kernel on `[24, 27] ∪ [27, 36]` with roots `24, 27, 30, 32, 33, 36`. That kernel has a `3`-adic surplus `3^33` at all three endpoints; writing it on `[8, 12]` with the non-monic factor `3x − 32` builds the surplus in, so T5's `laurent_integral_cleared` and `laurent_power_endpoint_dvd` apply directly (`rwNumerator_rescale` clears `8^36`, `9^36`, `12^36` exactly).
- New generic lemmas for non-monic factors: `alternating_mul_linear(_pow)`, `weighted_coeff_mul_linear(_pow)`.
- `|K| ≤ 121/10^27` on `[8, 12]` by a 2001-cell integer certificate (`rwKernel_abs_le`; true sup `1.1304·10^-25` at `x ≈ 11.1365`); radius-10 coefficient weight `rwWeight = 18^14 19^23 20^5 62^3 21 22^26`.
- Bridge `two_log_of_lcm_bound_rw`: from `lcm(1..n) ≤ C L^n`, `L^72 W²/10^72 ≤ Q`, `L^72 (121/10^27)² ≤ 1/ρ` to exponent `log Q / log ρ`.

| LCM input | `L` | `Q` | `ρ` | `log Q / log ρ` | claimed |
| --- | --- | --- | --- | --- | --- |
| Sylvester-30030 (T12) | `57/20` | `8594·10^147` | `1217·10^14` | `8.8342` | `221/25 = 8.84` |
| T11 | `29/10` | `3007·10^148` | `3481·10^13` | `9.1573` | `46/5 = 9.2` |
| Mathlib Weak PNT | `272/100` | `2981·10^146` | `3511·10^15` | `8.0599` | `81/10 = 8.1` |

The exponent moves by about `0.18` per `1%` of LCM base, which is why T11's `2.9` cannot give a single digit with this kernel (`9.157`), and why the Chebyshev section was necessary.

---

## 3. What the roadmap asked for and what is actually true

1. **"Sylvester-30030 gives `lcm ≤ 2.83^n`."** Not so. The scheme's limit is Sylvester's own `e^1.04423 = 2.8412` (upper) and `e^0.95695 = 2.6037` (lower); the script reproduces both. T12 proves `2.8475 / 2.5990` at the `ψ` level and `2.85 / 2.592` in exponential form, with a large constant.
2. **"Kummer cancellation on the balanced `(3,4,6,5)` integral drops the exponent below 8.5."** The Lucas/Frobenius criterion needs `Σ {α_i ω} < {β ω}`. Section 4 of the script computes this set exactly: it is **empty** for T11's kernel, for the T12 kernel and for its doubled rows. In the scratch search, kernels that do admit cancellation all had exponent above `10`. The criterion is formalised as a reusable lemma but is not used in any measure here.
3. **"Effective moving-shift `M^7` (base `< 1.558`)."** Not reachable with the `(5:4)` rows. T11's `moving_shift_of_divisor_54` needs divisor base `L ≥ 27 / 5.0976 = 5.2966` for `J = 6`; Sylvester-30030 gives `4.18` (proved), `4.28` from the `ψ`-level rates, and under `4.42` even at Sylvester's limit. It would take a Chebyshev bound within about `±3%`. **Weak-PNT `M^5`** needs base `≥ 27.5`, while the three-interval divisor tops out at `e^2.3833 ≈ 10.84`. The multi-circuit bases are therefore unchanged from T11.
4. **"Weak-PNT `K^8`."** Missed narrowly: `8.06`. A linear-programming relaxation over real exponents put the infimum of this kernel family at about `7.92` (scale 24) and `7.90` (scale 48); integer exponent vectors with pole order up to `60` stayed at or above `7.995`.

Scratch exploration behind items 2 and 4 used a SciPy LP in a temporary directory and is **not** part of the shipped script; the shipped script re-verifies the chosen kernel and profiles exactly but does not reproduce the search. Its findings, for orientation only: adjacent intervals `[8,9] ∪ [9,12]` beat `[3,4] ∪ [4,6]` (`8.42` under PNT) once roots in thirds are allowed; separated intervals and quadratic factors gave no gain.

**Literature.** Rhin (1987) obtained exponent `7.616` for linear forms in `1, log 2, log 3` (irrationality measure `8.616` for `log 3 / log 2`) using the Prime Number Theorem for the denominators; I am quoting these figures from memory and did not re-check the sources in this session. T12's Weak-PNT `8.06` is within `0.45` of that, and the effective `8.84` is, as far as I know, new only in the sense of being machine-checked with an explicit constant.

---

## 4. Suggested next steps

1. **Constants.** Either (a) a Sylvester-30030 induction with constant `≈ 1` (base cases to `n ≈ 10^5`, likely too slow for a 90 s file as one piece), or (b) a continued-fraction finite-gap certificate up to `K ≤ 10^220`, which combined with `two_log_power_bound_fortysix_fifths` would give `log(4/3) / K^10` for all `K`.
2. **Wiring.** Keep `sharp_linearFormBound_eleven` for practical cutoffs; use `sharp_linearFormBound_nine_effective` only where an asymptotic exponent is what matters.
3. **Weak-PNT `K^8`.** Needs a slightly better kernel (pole order `≥ 56` at scale 24 reaches `7.995` before certificate slack) or a genuinely new arithmetic gain.
4. **Padé.** `M^7` needs a different construction, not a better Sylvester scheme.
