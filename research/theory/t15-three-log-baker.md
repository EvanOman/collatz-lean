# Theory Track T15: the Three-Logarithm Zero Estimate and an Unconditional Polylogarithmic Lower Bound

- **Lean module:** [`Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean`](../../Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean) (`34` public theorems, `7` public definitions, `16` private lemmas, `1,540` lines; imports T14, T10 and nine targeted Mathlib files, no `import Mathlib`).
- **Certificate script:** [`scripts/theory_t15.py`](../../scripts/theory_t15.py) (pure standard library; `56` checks, `55` exact and `1` floating-point, all passing, in `1.4 s` and `16 MB`).
- **Verification:** `lake env lean Collatz/Theory/ThreeLogZeroEstimateAndBaker.lean` exits `0` with `0` errors and `0` warnings in `21 s` (peak RSS `7.1 GB`, almost all of it the import). No `sorry`, `admit`, `native_decide` or custom axiom. All `34` EOF `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T15 files were created; `lake build` was never run.

Throughout, `Λ = m log 2 + log e − k log 3 − log d` with `d, e ≥ 1`, `n` is a bit bound for `m` (`m < 2^n`), `H` a bit bound for `d, e` (`d, e ≤ 2^H`), and

```
Thr(n, H) = 8192 · 450^40 · n^120 · H^41        E(n, H) = 42000000 · n^8 · H^3
```

---

## 1. Results

**Main theorem** (`three_log_baker_unconditional`). If `0 < d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n` and `Thr(n, H) < m`, then for every `k`

```
|m log 2 + log e − k log 3 − log d|  ≥  2^(−E(n, H))  =  (1/2)^(42000000 n^8 H^3).
```

No hypothesis is left open: T14's `ThreeLogZeroEstimate` is proved, not assumed. The bound is polylogarithmic in `m`. It holds **only above the threshold** `m > Thr(n, H)`; see §3.

| Statement | Theorem |
| --- | --- |
| Main bound, bit form | `three_log_baker_unconditional` |
| Same, in `m, d, e` only: `n = ⌊log₂ m⌋ + 1`, `H = ⌈log₂ max(d,e)⌉ + 4` | `three_log_baker_unconditional_log` |
| Gap form: `min(3^k d, 2^m e) ≤ 2^E · \|3^k d − 2^m e\|` | `three_log_sunit_gap` |
| Non-vanishing above the threshold: `3^k d ≠ 2^m e` | `collatz_ne_of_threshold` |
| Strictly stronger than T14 above the threshold: `1/(2^400 X^6) < (2^(−E))^7` | `three_log_beats_two_sided` |
| T14's open hypothesis for `(3, e/d, 2)`, `b = (−k, 1, m)` | `threeLogZeroEstimate_collatz` |
| Zero estimate for general `α₁ > 0, α₁ ≠ 1, α₂, α₃ ≠ 0` | `zero_estimate_core` |
| Planar zero estimate: `#zeros ≤ (deg_X + deg_Y)(λ + 1 + Θ)` | `planar_zero_estimate`, `card_zeros_irreducible` |
| Elimination of the multiplicative variable | `exists_eliminant` |
| Non-degeneracy from the two-log measure | `noSmallRelation_of_form_bounded` |
| Schwarz exponent and budget in bits | `schwarzExponent₂_ge`, `budget_of_exponents` |

Supporting public lemmas: `degX_mul`, `degX_shift`, `natDegree_shift`, `evalEval_shift`, `swap_shift`, `coeff_coeff_swap`, `natDegree_coeff_le_degX`, `degX_le_of_coeff`, `eval_eval_eq_evalEval`, `natDegree_resultant_le`, `resultant_eval_eq_zero`, `associated_of_resultant_eq_zero`, `collinear_of_shift_invariant`, `coeff_prod_of_natDegree_le_sum`, `det_natDegree_le`, `det_coeff_sum`, `mem_box`, `card_box`, `card_dbox`, `pt_fst_injOn`, `line_card_le`. Definitions: `degX`, `shift`, `NoSmallRelation`, `ptZ`, `pt`, `box`, `dbox`.

---

## 2. How it works

T14's matrix has rows `(r, s, t)` and entries `u^i v^j Y^l` with `u = r m + t k`, `v = s m − t`, `Y = 3^r (e/d)^s 2^t`. A kernel vector `g` is a polynomial `P(u, v, Y) = Σ_l F_l(u, v) Y^l` vanishing on all rows. T14's budget needs `K₁K₂L` of order `(L · ΣR · h)²`, which rules out large-grid and one-dimensional zero estimates. The route used here loses only a factor of about `L`.

1. **Planar coordinates (Section 5).** `pt(r,s,t) = (x, y) = (r + (k + mν)s − νt, s m − t)`. Then `m x − (k + mν) y = u`, the first coordinate is injective on the box `[0, ν)³` when `ν ≤ m` (`pt_fst_injOn`), and increasing `r` by one moves `x` by one, leaves `y` fixed and multiplies `Y` by `3`.
2. **Eliminating `Y` (Section 4, `exists_eliminant`).** `D(x, y) = det[F_l(x + i, y) · 3^(il)]`, `0 ≤ i, l < L`. If `P` vanishes at the `L` rows `(r + i, s, t)`, the vector `(Y^l)` is in the kernel, so `D(pt) = 0`. `D ≠ 0` by a two-level leading-coefficient argument ending in a Vandermonde determinant in `3^i`. Degrees: `deg_X D ≤ L·A₀`, `deg_Y D ≤ L·B₀`.
3. **Planar zero estimate (Sections 2–3).** Induction over prime factors of `D` in the UFD `ℚ[X][Y]`. For irreducible `P` with `deg_Y P > 0` and zero set `T` inside a finite set `S₀`: for each difference `σ` of two points of `S₀`, either `Res_Y(P, P∘τ_σ) = 0`, so `P` and its translate are associates (Gauss lemma), the zero set is `σ`-invariant, hence collinear along `σ` and has at most `λ` points; or the resultant is a nonzero polynomial in `X` of degree `≤ 2ab` whose roots are the first coordinates of the zeros `p` with `p + σ` also a zero. Counting pairs gives `|T|(|T| − 1) ≤ |Δ| · 2ab`, and with `|Δ| ≤ 2Θ²` the bound `|T| ≤ (a + b)(λ + 1 + Θ)`.
4. **Lines (Section 5, `line_card_le`).** Under `NoSmallRelation k m (2ν²)` (no `a k + b = c m` with `|a|, |b|, |c| ≤ 2ν²` other than zero), every line along a difference direction contains at most `ν` projected box points. So `λ = ν`, `|Δ| ≤ (2ν + 1)³`.
5. **Assembly (Section 6, `zero_estimate_core`).** If `g ≠ 0` then `D ≠ 0` vanishes on all `ν³` points, so `ν³ ≤ L(3K − 3)(ν + 1 + Θ)`. The hypothesis `hcount` is the negation.
6. **Non-degeneracy (Section 8).** If `|Λ| < 1` then `|m log 2 − k log 3| < H + 1`. A relation `a k + b = c m` at level `A` turns this into `m |a log 2 − c log 3| < A(H + 3)`, which contradicts T14's `two_log_power_bound_889` once `m > 4A^10(H + 3)`. With `A = 2ν²` and `H + 3 ≤ 2H` this is `Thr = 4(2ν²)^10 · 2H`.
7. **Budget (Sections 7, 9).** `K₁ = K₂ = K₀ = 7000000 n^7 H^3`, `L = 2n²`, `ρ = 450 n³ H`, `ν = ρ²`, `Θ = 2ρ³ + 2ρ`, `R₁ = ν + L − 2`, `R₂ = R₃ = ν − 1`, `q = 1/8`, `Rad = 8m(R₁ + R₂)`, `W = 2nK₀` (so `W² = 2N`, `N = K₀²L`). In bits, demand over supply is `0.625 + 0.347 + 0.0145 + 1.5/n = 0.9866 + 1.5/n` (script §1, §6). T14's `three_log_collatz_of_zero_estimate` then gives `|Λ| > (1/8)^W m/(2LR₃) ≥ 2^(−3W)` and `3W = E`.

Multiplicative independence of `e/d` from `2, 3` is never used; `Λ ≠ 0` is a consequence, not a hypothesis.

---

## 3. Limits of the result

1. **The threshold is real.** Below `m = Thr(n, H)` the file proves nothing. The first bit length with any admissible `m` (script §7):

   | `H` | formulas cross (`7E < 400 + 6·2^(n−1)`) | theorem valid from | `log₂ E` there | `log₂` of T14's bit loss there |
   | --- | --- | --- | --- | --- |
   | 4 | `n = 84` | `n = 1740` | 117.4 | 1739.1 |
   | 8 | `n = 88` | `n = 1785` | 120.7 | 1784.5 |
   | 64 | `n = 98` | `n = 1921` | 130.6 | 1920.2 |
   | 1024 | `n = 111` | `n = 2100` | 143.6 | 2099.7 |
   | 10⁶ | `n = 144` | `n = 2541` | 175.6 | 2539.9 |

   So the exact crossover of the two *proved* statements is the threshold itself: for `m > Thr` T15 is strictly stronger (`three_log_beats_two_sided`, since `7E ≤ Thr < m`); for `m ≤ Thr` T14's `inhomogeneous_three_log_two_sided` is the only bound. The formulas alone would cross near `m ≈ 2^84` for `H = 4`, but T15 is not proved there. No Collatz computation in this repository has `m` near `2^1740`; T15 is an asymptotic statement.
2. **Why the threshold is so high.** It comes only from step 6: level `A = 2ν² = 2·450⁴ n¹² H⁴` and exponent `10` from the two-log measure. The remaining constraints (`Rs⁴ ≤ m`, `N ≤ 2^n`, `2LR₃ ≤ m`, `ν ≤ m`) would put the threshold near `n ≈ 290` for `H = 4`; that figure is an estimate, not a theorem.
3. **Non-degeneracy cannot simply be dropped.** Script §4 gives exact countermodels to `zero_estimate_core` in which every other hypothesis holds: `k = 0`, `k = m`, and `m = 2k` (relations with coefficients `≤ 2`), each with a nonzero `g` annihilating all rows. Heuristically the same construction works up to level about `√ν`; the gap between that and the assumed level `2ν²` is open.
4. **Exponents `(8, 3)` and the constant.** Matveev's theorem has shape `C · log m · log max(d,e)` with `C ≈ 1.1·10¹¹` in nats for this form. Here the loss is `≈ 1.6·10⁹ (log m)⁸ (log max(d,e))³` nats. At the first valid point (`H = 4`, `n = 1740`) that is `2.3·10³⁵` bits against roughly `5·10¹⁴` for Matveev. Sources of the loss: the factor `L` in the eliminant degree, `Θ ≈ 2ν^(3/2)` from pair counting, the `h`-dependence of the analytic row cost (already noted in T14 §5.2), and no Feldman polynomials.
5. **Wave 14A predicates.** `Baker3Log C` (shape `exp(−C log max(s,k,2) log max(a,b,2))`, all arguments) is not implied: wrong exponents, and a threshold. `PowerLog3 κ ε c` (uniform in `a, b`) is not implied either: the dependence on `H` is cubic and the range is restricted. What does follow on the range `m > Thr` is `|Λ| ≥ 2^(−m/7)` trivially, and the far stronger `2^(−E)`.
6. **Floating point.** One script check is floating-point (`log 2`, `log(3/2)` brackets); the Lean proof uses `Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.exp_one_lt_d9` instead. Matveev's constant in item 4 is quoted from memory of the literature and is not checked here.

---

## 4. Wiring formulas for Wave 15 / 16

All statements are in namespace `Collatz.Theory.ThreeLogZeroEstimateAndBaker`, with `Λ' = (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d`, the same expression as T14's `inhomogeneous_three_log_two_sided`.

1. **Bit form.** `0 < d`, `0 < e`, `d ≤ 2^H`, `e ≤ 2^H`, `4 ≤ H`, `m < 2^n`, `8192 * 450^40 * n^120 * H^41 < m` ⟹ `(1/2)^(42000000 * n^8 * H^3) ≤ |Λ'|` (`three_log_baker_unconditional`). `k` is unrestricted.
2. **Closed form.** `0 < d`, `0 < e`, `8192 * 450^40 * (Nat.log 2 m + 1)^120 * (Nat.clog 2 (max d e) + 4)^41 < m` ⟹ `(1/2)^(42000000 * (Nat.log 2 m + 1)^8 * (Nat.clog 2 (max d e) + 4)^3) ≤ |Λ'|` (`three_log_baker_unconditional_log`).
3. **Moving shift.** Same hypotheses as 1 ⟹ `min (3^k d) (2^m e) ≤ 2^E · |3^k d − 2^m e|` over `ℝ` (`three_log_sunit_gap`). Hence `X ≤ (2^E + 1) · M` for `M ≥ |3^k d − 2^m e|` (one line, not in Lean). Compare T14: `X ≤ 2^400 M^7`.
4. **Regime switch.** A consumer should branch on `Thr(n, H) < m`. Above: items 1–3. Below: `inhomogeneous_three_log_two_sided` (needs `2^400 max(d,e)^7 < X` and `3^k d ≠ 2^m e`). Above the threshold the non-vanishing hypothesis is free (`collatz_ne_of_threshold`).
5. **Zero estimate with other parameters.** `threeLogZeroEstimate_collatz` yields `ThreeLogZeroEstimate 3 (e/d) 2 (−k) 1 m K₁ K₂ L R₁ R₂ R₃` from: `ν ≤ m`, `ν + L ≤ R₁ + 2`, `ν ≤ R₂ + 1`, `ν ≤ R₃ + 1`, `(2ν + 1)³ ≤ 2Θ²`, `NoSmallRelation k m (2ν²)`, `L((K₁−1) + (K₁−1) + (K₂−1))(ν + 1 + Θ) < ν³`. It plugs directly into T14's `three_log_collatz_of_zero_estimate`. `noSmallRelation_of_form_bounded` supplies the non-degeneracy from `4A^10(H + 3) < m` and `|m log 2 − k log 3| < H + 1`; a caller with other information on `(k, m)` can supply it differently.
6. **Budget.** `budget_of_exponents`: `0 < N ≤ 2^n`, `N·w ≤ 3·schwarzExponent₂ N W`, `n + E₁ + E₂ < w`, `0 ≤ B ≤ 2^E₁`, `0 ≤ D ≤ 2^E₂` ⟹ `N! · (1/8)^schwarzExponent₂(N, W) · B^N · D^N < 1`. `schwarzExponent₂_ge`: `W² = 2N` ⟹ `N(2W − 6) ≤ 3·schwarzExponent₂ N W`.
7. **Reusable algebra.** `planar_zero_estimate` works for any finite `S₀ ⊂ ℚ²` with injective first coordinate, a difference set `Δ` with `|Δ| ≤ 2Θ²`, and a line bound `λ`. `exists_eliminant` works for any `y₀` with distinct powers `y₀^i`, `i < L`.

---

## 5. Suggested next steps

1. **Lower the threshold.** Either prove the line bound from a lower non-degeneracy level (the countermodels only need level about `√ν`), or treat the degenerate case separately: a small relation `a k + b = c m` rewrites `aΛ` as `m(a log 2 − c log 3) + b log 3 + a log(e/d)`, a form the two-log measure controls. Target: threshold near `n ≈ 290` for `H = 4`.
2. **Remove the factor `L`.** Replace the `L × L` eliminant by a zero estimate that counts with multiplicity in `Y`, or use `K₂`-direction translates as well. This lowers `ν`, hence `K₀`, `L·ΣR` and both exponents.
3. **Analytic side.** Remove `h` from the row cost (T14 §5.2) and use Feldman polynomials; these change the `H³` to something nearer `H` and reduce the power of `n`.
4. **A weaker but global statement.** Combine item 1 with T14 below the threshold into one all-`m` theorem `|Λ'| ≥ min(T14, T15)`; this is bookkeeping once the regime switch is fixed in a consumer.
