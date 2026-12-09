# Wave 12A — 69 circuits unconditionally, T11 wiring, and multi-circuit carry gaps

**Lean now proves that every nontrivial positive cycle has at least 70 maximal circuits.** `sixty_eight_circuit_exclusion` matches the count of Simons and de Weger (2005), and `sixty_nine_circuit_exclusion` goes one past it. Both are unconditional and reuse Wave 9A's `raw_floor_4563410944` with no new raw scanning.

The step from 66 to 69 did not come from T11's exponents. It came from seven new kernel-checked pair-ceiling rows. T11's `K^-11` and `M^8` act at `K ≳ 10^21`, while the gate that stopped Wave 9A sits at `K = 397,573,379`. T11 does improve the odd-step caps and adds one circuit to the conditional `2^71` ceiling, which is now 112.

- Lean module: [`Collatz/Wave12/SimonsDeWegerAndT11Wiring.lean`](../../Collatz/Wave12/SimonsDeWegerAndT11Wiring.lean)
- Exact replay: [`scripts/wave12_12a.py`](../../scripts/wave12_12a.py)

## Verification

| Check | Result |
|---|---|
| `lake env lean Collatz/Wave12/SimonsDeWegerAndT11Wiring.lean` | exit 0, **74 s** wall, 0 errors, 0 warnings |
| Peak resident memory | 8.74 GiB (9,165,956 KiB), of which 6.56 GiB is the import baseline of the three imported modules |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `import Mathlib` | none |
| `#print axioms` at end of file | all 27 public theorems; 26 report `[propext, Classical.choice, Quot.sound]`, `bigPow_eq` reports `[propext]` |
| `python3 -B scripts/wave12_12a.py` | `ALL EXACT CHECKS PASSED (38566 checks)`, 94 s, 39 MiB |
| `Collatz/Statement.lean` SHA-256 | `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged) |
| Module SHA-256 | `23d145e705dd3570573ce6bc03ae367ca556cbd7deefd431623dfbd9f3202c13` |

The file sets `Elab.async false`. With parallel elaboration the same file checks in 48 s but peaks at 11.8 GiB, so the sequential setting is the one kept. Imports are `Collatz.Wave9.SimonsDeWegerAndCoupling`, `Collatz.Theory.HigherOrderPadeAndMeasures` and `Collatz.Wave11.ArchimedeanSignAndPadicBaker`.

I edited only the three Wave 12A files. `Collatz.lean` does not import the new module yet. The modular inverses are stored as literals, so the compiled `.olean` should be on the order of 100–200 MB (estimated from the literal sizes; I did not build it).

## Pillar 1 — circuit exclusions

### Why 67 was stuck, and what moved it

For a closed path with `K` odd steps and `S` steps, the gap `S log 2 − K log 3` is below the sum of reciprocal valleys. Wave 9A needed that sum below the gap at `630138897/397573379`, which is `59584.587/2^49`. At 66 circuits its bound was `59581/2^49`. One more circuit adds a valley that can sit just above the raw floor and contributes `123,361/2^49`.

The only way to remove that valley is a smaller odd-step budget for long paths from a low valley. Wave 9A's budget for 60 circuits from below `2^49` was 394,510,847, just under 397,573,379. Its tail used the asymptotic T8 heights, where two circuits from height `B` may cost `2.585 B`. A finite pair-ceiling row caps the same two rises near `B`.

### Seven new pair-ceiling rows

A row `PairCeiling B M` says that two consecutive rises from below `2^B` sum to at most `M − 1`. Each row is certified by modular rows `3^k u ≡ 1 (mod 2^h)` plus a 40-bit window test. Two changes to the Wave 5–8 machinery made rows at 6–140 million bits affordable:

- **Tighter grouping.** A group of `t+1` consecutive first rises shares one modular row. Moving `j` rises into the cofactor multiplies the start by `(3/2)^j`, so the bit cap grows by `0.585 t` where the inherited lemma charged `t`. The loss per row is `1.585 t` in place of `2t`.
- **Free guard.** The window length is a parameter (40 bits here), so no cell needs a fallback.

| Row | Start bits `B` | Stride | Two rises ≤ | Next bits | Modular rows |
|---|---:|---:|---:|---:|---:|
| 7 | 6,143,000 | 200,000 | 6,460,050 | 9,922,130 | 31 |
| 8 | 9,922,130 | 380,000 | 10,524,474 | 16,078,948 | 27 |
| 9 | 16,078,948 | 870,000 | 17,457,923 | 26,291,833 | 19 |
| 10 | 26,291,833 | 1,900,000 | 29,303,320 | 43,434,276 | 14 |
| 11 | 43,434,276 | 4,900,000 | 51,200,650 | 73,386,657 | 9 |
| 12 | 73,386,657 | 10,500,000 | 90,028,821 | 126,053,518 | 7 |
| 13 | 126,053,518 | 25,000,000 | 165,677,638 | 222,974,937 | 6 |

The seven rows cost 370,652,876 odd steps for 14 circuits. They replace Wave 8A's rows from 6,143,000 bits, which reached 58,509,000 bits after only 8 circuits at a cost of about 89.5 million and then fell back to the asymptotic tail. The 113 modular rows dominate the checking time; a rows-only file took 46 s with parallel elaboration.

### Budgets and the two closing arguments

With an `n`-circuit prefix certificate from below `2^B` (Wave 9A's rows for 49, 42, 38, 36, 35, 34 bits with `n` = 3, 4, 5, 6, 7, 8), a path of `n + 46 + j` circuits costs at most:

| Tail `j` | 12 | 13 | 14 | 15 | 20 |
|---|---:|---:|---:|---:|---:|
| Odd steps ≤ | 215,480,722 | 341,534,240 | 381,158,360 | 604,133,297 | 5,779,353,730 |

- **67 and 68 circuits.** Once `K ≥ 397,573,379`, every valley is at least `2^35`, and at least 67, 66, 65, 64 valleys reach `2^36`, `2^38`, `2^42`, `2^49`. The reciprocal sum is at most **26,816/2^49**, less than half the gap.
- **69 circuits.** One valley may fall to `[2^34, 2^35)`. The six-band sum is **59,584/2^49** against the gap `59584.587/2^49`. The margin is 0.587 units, about `1.04 × 10^-15`. The 34-digit logarithm enclosures inherited from Wave 5 resolve it.
- **Entry gate.** Wave 9A's argument for `K ≥ 397,573,379` is rerun at size 69. Its last step needs 62 valleys above `2^36`, which the new rows through 43,434,276 bits supply.
- **Exit.** `K ≥ 6,586,818,670` exceeds the 69-circuit budget from below `2^49`, so all valleys are at least `2^49`, and Wave 9A's `finishHistoric` closes.

Public theorems: `sixty_seven_circuit_exclusion`, `sixty_eight_circuit_exclusion`, `sixty_nine_circuit_exclusion`, and the floor-parametrised `sixty_eight_of_floor_4563410944`, `sixty_nine_of_floor_4563410944`.

### Where 70 stops

At 70 circuits a valley below `2^34` survives unless 69 circuits from it cost less than 397,573,379. That needs rows 7–13 plus one more rise to total at most **387,035,128**. The current total is 593,627,813. Even lossless rows starting from 6,143,000 bits would cost 407,717,402. So 70 needs either tighter rows *below* 6,143,000 bits, or a nine-circuit prefix certificate from below `2^34`. The entry gate itself is not the obstacle: at size 70 it needs 63 valleys above `2^36`, and the script checks that the row-11 budget (125,451,901 for 62 circuits from below `2^36`) allows that count. This last point is script arithmetic only, not a Lean theorem.

## Pillar 1 — T11 wiring

`moving_shift_effective_pow_eight` (`t ≤ 2^335 M^8`) has exactly the shape of Wave 8A's `MaxPower 335 8`, so it feeds the existing window machinery directly.

| Quantity | T8 (Wave 8A) | T11 (this wave) |
|---|---:|---:|
| Window `(A, L)` | (110, 9.21) | (212, 5.417) |
| Two-circuit height slope | 2.448595 | **2.404122** (`t11_pair_height`, +25) |
| Three-circuit base per circuit | 1.563503 | **1.54812** (`t11_triple_height`, +62) |

The base 1.54812 is below T8's PNT base 1.552056, Wave 9A's four-edge base 1.558383 and T11's own two-circuit base 1.56173 (`t11_base_comparisons`). `effectiveRiseBudget11` and `open_overlap_rise_budget11` are the integer budget and its soundness theorem.

`t11_rotation_ceilings` reruns Wave 8A's determinant step with the new budget, seeded by the T8 caps:

| Circuits ≤ | T8 cap on `K` | T11 cap on `K` | Ratio |
|---:|---:|---:|---:|
| 100 | 4.3515 × 10^21 | **1.7906 × 10^21** | 0.4115 |
| 150 | 2.9319 × 10^31 | 7.2972 × 10^30 | 0.2489 |
| 200 | 1.8912 × 10^41 | 2.8582 × 10^40 | 0.1511 |
| 300 | 6.7853 × 10^60 | 3.7827 × 10^59 | 0.0557 |
| 400 | 2.2406 × 10^80 | 4.6139 × 10^78 | 0.0206 |
| 500 | 7.0919 × 10^99 | 5.4009 × 10^97 | 0.0076 |
| 600 | 2.1441 × 10^119 | **6.0421 × 10^116** | 0.0028 |

**The exponent 11 does not improve these caps.** `eleven_valley_test` (`N < m K^11`) and `elevenBudget` are proved, but the exponent-only contraction at 100 circuits gives `1.43 × 10^22` (it was `5.97 × 10^22` with exponent 18), and both lose to the finite-determinant cap. The whole gain in the table is the window, i.e. `M^14 → M^8`.

### Conditional ceiling under a `2^71` valley floor

`hundred_twelve_of_valley_floor_71` and `hundred_twelve_of_raw_two_pow_71`: if every positive start below `2^71` converges (a hypothesis, not proved here), every closed path with at most **112** maximal circuits starts at one. The proof lifts the floor three times:

| Floor | Lower bound on `K` | Budget it beats |
|---|---:|---:|
| `2^71` | 3.944 × 10^18 | 3.021 × 10^18 (112 circuits from below `2^84`) |
| `2^84` | 2.927 × 10^22 | 7.250 × 10^18 (112 circuits from below `2^138`) |
| `2^138` | 1.160 × 10^39 | 2.93 × 10^31 (T8 cap for 150 circuits) |

The first lift is the binding one. With the T8 rise budget it reaches 111 circuits; with the T11 budget, 112; 113 fails. The brief's reference point is Hercher's 91-cycle bound. I did not verify that citation, nor how its cycle count maps onto this repo's maximal-circuit count.

## Pillar 2 — multi-circuit carry gaps and `{(3/2)^K}`

Write `q = ⌊(3/2)^K⌋`, `r = 3^K mod 2^K`, so `{(3/2)^K} = r/2^K` (`fract_three_halves_pow`).

**Any number of circuits** (`multi_circuit_carry_gap`, `multi_circuit_real_fract_identity`). On a nonempty positive closed path with fall-sum `F(cs)` from Wave 11A:

$$
q<2^{S-K},\qquad \bigl(2^K g-r\bigr)(x+1)=F(cs),\qquad g-\{(3/2)^K\}=\frac{F(cs)}{2^K(x+1)},\qquad g=2^{S-K}-q\ge 1 .
$$

So `1 − {(3/2)^K} ≤ F(cs)/(2^K(x+1))`: the fractional part is trapped against its upper boundary, up to the integer carry gap `g`.

**Two circuits** (`two_circuit_carry_gap_identity`, `two_circuit_fract_coupling`). With `x+1 = 2^{k₁}a₁`, `y+1 = 2^{k₂}a₂`:

$$
3^{k_1}a_1+(2^{l_1}-1)=2^{l_1+k_2}a_2,\qquad 3^{k_2}a_2+(2^{l_2}-1)=2^{l_2+k_1}a_1,
$$
$$
\bigl(2^K g-r\bigr)a_1=2^{l_1+k_2}(2^{l_2}-1)+3^{k_2}(2^{l_1}-1),\qquad
a_1\{(3/2)^{k_1}\}+\frac{2^{l_1}-1}{2^{k_1}}+\lfloor(3/2)^{k_1}\rfloor a_1=\frac{2^{l_1+k_2}a_2}{2^{k_1}} .
$$

**The `3n−1` twin** (`neg_two_circuit_carry_gap_identity`). Both interface equations change sign, `2^{l₁+l₂} ≤ q`, and `(2^K g⁻ + r) a₁` equals the same right-hand side with `g⁻ = q − 2^{l₁+l₂} ≥ 0`.

### Does Ideal Waring exclude two-circuit `3n+1` cycles? No.

For one circuit the gap is forced to `g = 1`, and Ideal Waring (`r + q ≤ 2^K`) then forces cofactor `a = 1`. For two or more circuits it gives only a ceiling:

- `multi_circuit_waring_valley_ceiling`: `IdealWaring K → q (x+1) ≤ F(cs)` for every circuit count.
- `two_circuit_waring_cofactor_ceiling`: `q a₁ ≤ 2^{l₁+k₂}(2^{l₂}−1) + 3^{k₂}(2^{l₁}−1)`.

The ceiling is implied by the identity plus Ideal Waring, so it removes nothing: in the script every exponent tuple with `g = 1` satisfies it, and integrality of `a₁, a₂` is the only filter. The rigidity lost is exactly the inter-circuit factor `2^{k₂}`. This confirms Wave 11A's open-gap note with an exact statement.

### The signed comparison at two circuits

`two_circuit_sign_breaking` combines `sixty_nine_circuit_exclusion` with the identities:

| | `K` | `⌊(3/2)^K⌋` | `2^{l₁+l₂}` | Carry gap | `{(3/2)^K}` |
|---|---:|---:|---:|---|---:|
| Every positive two-circuit closed path (the doubled loop `1 → 1 → 1`) | 2 | 2 | 4 | two units **above** | 1/4 |
| `3n−1`: `17 → 41 → 17`, rises 4, 3, falls 1, 3 | 7 | 17 | 16 | one unit **below** | 11/128 |

At 17: `a₁ = 1`, `a₂ = 5`, `(2^7·1 + 11)·1 = 139 = 3^7 − 2^11` (`neg_seventeen_two_circuit`). Ideal Waring holds at `K = 7`, and the 17-cycle satisfies every positive-side Waring ceiling. So at two circuits the only thing separating the signs is the side of `⌊(3/2)^K⌋` on which the power of two falls, which is the sign of `2^S − 3^K`. The positive side being empty is a consequence of the heavy exclusion, not of the fractional-part mechanism.

Script enumeration over all rises and falls up to 14: the positive side has only the doubled trivial loop; the negative side has the doubled 5-cycle and the 17-cycle in both rotations, each with `g⁻ = 1`.

## Open gaps

1. **70 circuits.** The requirement is exact (387,035,128 above). It is out of reach of rows starting at 6,143,000 bits.
2. **T11's exponents do not reach the binding gate.** No asymptotic two-log or moving-shift bound in the repo affects `K ≈ 4 × 10^8`; only finite certificates do.
3. **The `2^71` theorem is conditional.** Lean has raw convergence only below 4,563,410,944.
4. **Ideal Waring at two or more circuits is a ceiling, not an obstruction.** A genuine multi-circuit sign-breaking statement would have to constrain the carry gap `g` itself.
5. **An unexplained slow `omega`.** A 22-term nested sum of literals took `omega` 85 s; I replaced it with `simpa only [← Nat.add_assoc]`. Worth knowing when reusing the long prefix chains.

## Wave 13 priorities

1. **Redo the rows from 24,527 to 6,143,000 bits with the tighter grouping.** The inherited rows there grow by about 1.652 per pair against a lossless 1.585. Rows at these sizes cost milliseconds per cell. A lower entry height shrinks every later budget and is the cheapest route to 70 and 71.
2. **A nine-circuit prefix from below `2^34`.** This is the alternative route to 70; Wave 9A's C replay already covers it, the kernel certificate does not.
3. **Second determinant pass on the T11 caps.** Each cap in the table is one pass from the T8 seed. A smaller approximant at the new cap lowers the bit count once more.
4. **Carry-gap constraints.** For two circuits, bound `g` from the interface equations and test whether `g = 1` plus integrality can be excluded without linear forms in logarithms.

The Collatz conjecture remains open.
