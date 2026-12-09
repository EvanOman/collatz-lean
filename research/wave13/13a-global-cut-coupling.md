# Wave 13A — coupled cyclic cuts of `3n+d`, and 71 maximal circuits

**Lean now proves that every nontrivial positive cycle has at least 72 maximal circuits.** `seventy_circuit_exclusion` and `seventy_one_circuit_exclusion` are unconditional and use no new raw scanning: the raw input is still Wave 9A's `raw_floor_4563410944`. The conditional ceiling under a `2^71` valley floor rises from 112 to **114** circuits.

On the coupling question the answer is negative in one direction and exact in the other. For odd `d`, a cycle of `3n+d` with signature `w` exists **if and only if** `2^S − 3^K` divides `d·F(w)` (`dpath_cycle_iff_cut_dvd`). Rise locking, fall locking and all `m` cyclic cuts follow from that single congruence, so "all cuts at once" carries no more information than one cut. What is non-scalar is the residue of `F(w)` modulo a determinant that depends only on `(K, S)`.

- Lean module: [`Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean`](../../Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean)
- Exact replay: [`scripts/wave13_13a.py`](../../scripts/wave13_13a.py)

## Verification

| Check | Result |
|---|---|
| `lake env lean Collatz/Wave13/GlobalCutCouplingAndSignAsymmetry.lean` | exit 0, **61.6 s** wall, 0 errors, 0 warnings |
| Peak resident memory | 8.09 GiB (8,487,568 KiB); the import alone is about 6.7 GiB |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `import Mathlib` | none; the only import is `Collatz.Wave12.Wave12RedTeam` |
| `#print axioms` at end of file | all 59 public theorems; 42 report `[propext, Classical.choice, Quot.sound]`, 17 a subset |
| Large literals | 57 `private noncomputable def` (19 rows × inverse, power of three, mask) |
| `python3 -B scripts/wave13_13a.py` | `ALL EXACT CHECKS PASSED (20089 checks)`, 28 s, 28 MiB |
| `python3 -B scripts/wave13_13a.py --rows 13` | 20,163 checks, 51 s, 30 MiB |
| `Collatz/Statement.lean` SHA-256 | `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged) |
| Module SHA-256 | `63cb1595beaa83f8b5cd3db25f7de398c3a58246e58d5aa742ead5ac5e72c228` |

I created only the three Wave 13A files. `Collatz.lean` does not import the new module, and I never ran `lake build`. The row literals total about 80 MB, so the compiled `.olean` should be of that order (computed from the literal sizes, not measured).

What Python does and does not replay:
- **Replayed exactly:** every arithmetic inequality the Lean proof uses, and the chained-inverse cell test on rows 0–11 by default (rows 0–12 with `--rows 13`).
- **Kernel only:** the cells of rows 13–18 (11 to 131 million bits). Pure Python cannot multiply at that size in reasonable time.
- **Reproducible:** `--emit-generator` writes the Lean program that searched the cell parameters. I reran it (37 s) and its output is identical to the cells in the module.

## Pillar 2 — 71 circuits

### Why 70 was stuck

Wave 12A needed its rows from 6,143,000 bits plus one more rise to total at most 387,035,128 odd steps and had 593,627,813. Its report located the loss in the inherited pair-ceiling rows below 6,143,000 bits. That is where this wave works: the inherited rows are kept only up to 24,527 bits, and everything above is redone.

Write `T(j)` for the odd-step budget of `j` circuits from below `2^84` (without the 13,200 allowed for a prefix).

| | Wave 12A | Wave 13A |
|---|---:|---:|
| Largest even `j` with `T(j)` below the 397.5M gate | 60 (381,145,160) | **62 (384,768,080)** |
| `T(j+1)` | 604,120,097 | 609,857,490 |
| Bits reached after those circuits | 222,974,937 | 225,089,410 |

Two more circuits under the gate is the whole gain. Each valley band then tolerates one fewer low valley than a 71-cycle would need.

### A cheaper pair cell

A pair cell at first rise `k` needs an inverse `u` of `3^k` modulo `2^(M−k)` and a proof that no first fall `l` makes `u(1 − 2^l)` small. Three changes made rows at 100 million bits affordable:

1. **Chained inverses.** One literal per row, the inverse at the largest first rise. Each lower cell multiplies it by `3^s` (an unbalanced product), and the chain must end on an inverse of `3`. Wave 12A stored one Newton inverse per cell and verified each with a full product and a `%` by a power of two. In a kernel benchmark at 100 million bits that `%` cost 4.6 s against 0.7 s for the product itself.
2. **Fall range.** The size comparison `2^(l+M−1) < 3^k 2^B` bounds the first fall by about `1.585k`. Only the top `min(1.585k, M−k)` bits of the inverse are tested.
3. **Five-step window.** Five shift-and steps give the conjunction of 32 evidence bits `p₀ + σ` over subset sums `σ`. The test `X mod 2^(L+1) = 2^L` certifies in one comparison that the evidence bits are ones and that no shift in range reproduces them. Wave 12A used 40 shift-xor-and passes.

`cellTest_sound` proves the cell from the bit-transfer lemma: if a first fall `l` were bad, every bit `p ≥ p₀` of `u` would equal bit `p − l`. `rowCheck_sound` and `rowSound` lift cells to a row with Wave 12A's `(3/2)^j` grouping.

### Nineteen rows

| Row | Start bits | Stride | Cells | Two rises ≤ | Next bits | Growth | Circuits from 84 bits | `T` so far |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 24,527 | 132 | 185 | 25,334 | 39,348 | 1.6043 | 26 | 67,133 |
| 1 | 39,348 | 211 | 186 | 40,280 | 62,912 | 1.5989 | 28 | 107,413 |
| 2 | 62,912 | 337 | 186 | 64,044 | 100,378 | 1.5955 | 30 | 171,457 |
| 3 | 100,378 | 616 | 162 | 101,952 | 160,020 | 1.5942 | 32 | 273,409 |
| 4 | 160,020 | 982 | 162 | 163,674 | 255,770 | 1.5984 | 34 | 437,083 |
| 5 | 255,770 | 1,802 | 141 | 260,724 | 408,294 | 1.5963 | 36 | 697,807 |
| 6 | 408,294 | 3,293 | 123 | 415,611 | 651,427 | 1.5955 | 38 | 1,113,418 |
| 7 | 651,427 | 6,032 | 107 | 663,085 | 1,039,332 | 1.5955 | 40 | 1,776,503 |
| 8 | 1,039,332 | 11,057 | 93 | 1,058,955 | 1,658,821 | 1.5960 | 42 | 2,835,458 |
| 9 | 1,658,821 | 23,040 | 71 | 1,697,436 | 2,651,822 | 1.5986 | 44 | 4,532,894 |
| 10 | 2,651,822 | 42,093 | 62 | 2,720,636 | 4,243,395 | 1.6002 | 46 | 7,253,530 |
| 11 | 4,243,395 | 88,405 | 47 | 4,385,612 | 6,808,978 | 1.6046 | 48 | 11,639,142 |
| 12 | 6,808,978 | 184,027 | 36 | 7,102,752 | 10,964,088 | 1.6102 | 50 | 18,741,894 |
| 13 | 10,964,088 | 378,072 | 28 | 11,565,416 | 17,729,857 | 1.6171 | 52 | 30,307,310 |
| 14 | 17,729,857 | 770,864 | 22 | 18,953,745 | 28,817,798 | 1.6254 | 54 | 49,261,055 |
| 15 | 28,817,798 | 1,600,989 | 17 | 31,357,403 | 47,161,879 | 1.6366 | 56 | 80,618,458 |
| 16 | 47,161,879 | 3,627,837 | 12 | 52,913,963 | 78,116,548 | 1.6563 | 58 | 133,532,421 |
| 17 | 78,116,548 | 7,811,655 | 9 | 90,499,826 | 131,058,947 | 1.6777 | 60 | 224,032,247 |
| 18 | 131,058,947 | 18,722,707 | 6 | 160,735,833 | 225,089,410 | 1.7175 | 62 | 384,768,080 |

That is 1,655 cells. A lossless row grows by 1.585; the strides were chosen by a greedy trade of budget against kernel time, so the cheap low rows are tight and the expensive top rows are loose. In a sequential scratch build of the same rows the kernel checks took about 15.5 s and the elaboration-time inverses about 10 s. Wave 12A reported 46 s for its 113 cells with parallel elaboration.

### The argument at 70 and 71

With an `n`-circuit prefix certificate from below `2^B` (Wave 9A's `compactRow3` … `compactRow8`), a path of `n + j` circuits costs at most `13,200 + T(j)`.

- **Gate** (`gateway71`, private). Wave 9A's four cutoffs rerun at size 71. The last needs 64 valleys above `2^36`, which rows 0–15 supply (`T(56) = 80,618,458`, `T(57) = 127,780,337`).
- **Floor.** `13,200 + T(62) + 32,767 < 397,573,379`, so every valley is at least `2^34`.
- **Bands.** At most 1, 2, 3, 4, 5 valleys lie below `2^35, 2^36, 2^38, 2^42, 2^49`. Those five counts alone give 59,586 units of `2^-49` against a gap of 59,584.587, which fails by 1.4 units.
- **Seventh band.** A count with no closing-rise certificate (`countHigh` at `2^84`, 61 excursion circuits) shows at most 9 valleys below `2^84`. The sum drops to 59,524.0; the Lean bound is 59,555.
- **Exit.** `K ≥ 6,586,818,670` exceeds the 71-circuit budget from below `2^49` (5,834,167,777), so all valleys reach `2^49`, and Wave 9A's closing argument at size 71 (`finish71`, private) ends it.

Public theorems: `seventy_circuit_exclusion`, `seventy_one_circuit_exclusion`, `seventy_one_of_floor_4563410944`.

### Where 72 stops

At 72 circuits a valley may sit between the raw floor 4,563,410,944 and `2^34`, and one such valley alone exceeds the gap. Removing it needs `T(63) < 397.5M`. Lossless pair rows from 24,527 bits give `T(63) ≈ 419.7M`, so no refinement of the rows above 24,527 bits reaches 72. The remaining routes are a nine-circuit prefix certificate from below `2^34`, a higher raw floor, or tighter rows between 84 and 24,527 bits (by my estimate worth at most about 8%, which is not enough on its own).

### Conditional `2^71` ceiling and the T11/T12 question

`hundred_fourteen_of_valley_floor_71` and `hundred_fourteen_of_raw_two_pow_71`: under a `2^71` valley floor (a hypothesis, not proved here), every closed path with at most **114** maximal circuits starts at one. The first lift is the binding one:

| Circuits | Budget from below `2^84` | Lower bound on `K` at floor `2^71` |
|---:|---:|---:|
| 114 | 3.050 × 10^18 | 3.915 × 10^18 |
| 115 | 4.728 × 10^18 | 3.901 × 10^18 (fails) |

The gain over 112 comes from the rows, not from T12 or from T11's `M^6`. The crossover where `10^-176 / K^9.2` beats `K^-11` is near `K ≈ 10^97.5` to `10^97.8` depending on the prefactor (my arithmetic, not a Lean theorem). The gates here sit at `K ≈ 4 × 10^8` and `4 × 10^18`. I did not wire the Weak-PNT `C / K^8.1` bound into a budget: its constant is not explicit, so it cannot enter a `decide`.

## Pillar 1 — the coupled multi-cut system

### Locking and the small systems

- `dfits_rise_locking`, `dfits_fall_locking`, `dfits_affine_nat`: `2^k` divides `x + d` exactly, and the exact quotient of `3^k x + d(3^k − 2^k)` by `2^k` is divisible by `2^l` exactly.
- `dpair_interface`, `dpair_cross_locking`: consecutive cofactors satisfy `3^k a + d(2^l − 1) = 2^(l+k') a'`, and `2^(k+l+k')` divides `3^k x + d(3^k − 2^k) + d·2^(k+l)`.
- `coupled_two_circuit`, `coupled_three_circuit`: both systems with their eliminations by `2^S − 3^K`.

Two things asked for are not here. The eliminations are stated as identities, not as `Matrix.det` objects; for general `m` the Cramer form is `all_cuts_identity`. Only 2-adic locking is formalized: there is no separate 3-adic or prime-`p` lemma.

### One congruence

- `fallSum_rotate`: moving the first circuit to the end gives `2^(k+l) F(σw) = 3^k F(w) + (2^S − 3^K)·2^k(2^l − 1)`.
- `all_cuts_identity`: at every valley `y` of a cycle, `(2^S − 3^K)(y + d) = d·F(σw)` with the same determinant.
- `dpath_cycle_iff_cut_dvd`: for odd `d`, a valid word `w` with `3^K < 2^S` carries a cycle of `3n+d` iff `(2^S − 3^K) ∣ d·F(w)`. The converse direction constructs the path; oddness of every cofactor and every valley comes out automatically.
- `circuit_cycle_iff_cut_dvd`: the frozen case `d = 1`.
- `cut_dvd_rotate`: divisibility at one cut is equivalent to divisibility at any other.
- `reduced_denominator_dvd`: `(2^S − 3^K) / gcd(2^S − 3^K, F(w))` divides `d`.

So the positive-cycle half of the conjecture is equivalent to: `2^S − 3^K` never divides `F(w)` for a valid word other than a power of `(1,1)`. This restates the known cycle equation; what Lean adds is the proof that nothing else is hidden in the coupled system.

### What separates `d = 1` from `d = 5` and `d = 13`

| Signature | Determinant | Cycle of `3n+d` iff | Theorem |
|---|---:|---|---|
| `(2,1),(1,1)` | 5 | `5 ∣ d` | `signature_23_iff` |
| `(3,1),(2,2)` | 13 | `13 ∣ d` | `signature_251_iff` |
| `(1,1),(4,2)` | 13 | `13 ∣ d` | `signature_341_iff` |
| `(3,1),(1,1),(1,1)` | 13 | `13 ∣ d` | `signature_283_iff` |
| `(6,1),(3,1),(2,1),(1,2),(1,1),(4,4)` | 5 · 1,015,513 | `5 ∣ d` | `signature_187_iff` |

`countermodel_signatures_blocked` closes all five to `3n+1`. `negative_signature_blocked` records that the `3n−1` signature `(4,1),(3,3)` has `2^S < 3^K` and so carries no cycle for any positive `d`: the sign is scalar, the dependence on `d` among positive `d` is not.

**`order_matters`.** Swap the first two circuits of the 187-cycle. Every circuit, hence `K`, `S`, `m` and the determinant, is unchanged. The swapped word carries a cycle only when `1,015,513 ∣ d`. The script checks all 720 orders: only the six rotations carry a `3n+5` cycle.

**Census** (`two_circuit_census`, box of rises and falls at most 8): 3,391 signatures have `3^K < 2^S`; the congruence leaves 1 for `d = 1`, 5 for `d = 5`, 11 for `d = 13`. The script gets the same three counts in the box of side 16 (53,450 signatures in 699 scalar classes).

**Sieves.** `two_circuit_coupled_sieve` (rises and falls ≤ 12) and `three_circuit_coupled_sieve` (≤ 5): a two- or three-circuit positive closed path in the box is the trivial loop. These statements already follow from the 71-circuit theorem. What is different is the proof: one divisibility on 20,736 and 15,625 signatures, with no logarithm bound and no raw range.

### A hypothesis that removes the fixed-base ceiling

Wave 12D's wall comes from the budget `K ≤ B^m log₂ X`. If all valleys lie in `[N, 2^T)`, rise locking gives `K ≤ mT` (`rises_le_of_valley_ceiling`), and T11's exponent eleven gives:

- `window_valley_bound`: `N < m (mT)^11`.
- `closesWindow_excludes`, `closesWindow_family`, `no_cycle_in_square_window`: for every `e ≥ 3`, no cycle with at most `2^e` circuits and `K ≥ 2` has all valleys in `[2^(50e), 2^(100e))`.

| Floor | Fixed base 1.54812, exponent 11 | Square window |
|---|---:|---:|
| `2^300` | 29 circuits | 64 |
| `2^500` | 57 | 1,024 |
| `2^1000` | 127 | 1,048,576 |

The middle column is script arithmetic. The window is a hypothesis: nothing here shows that the valleys of a cycle stay within the square of the smallest one.

## Open gaps

1. **72 circuits** needs a new certificate type, as above. It is not a tuning problem.
2. **The congruence is not attacked.** Pillar 1 shows what the coupled system is, not why `2^S − 3^K ∤ F(w)`. The box sieves are finite checks.
3. **The valley window is unproved**, and with exponent 11 it says nothing at the `2^71` floor (`71^11 > 2^67`).
4. **Rows 13–18 have no second implementation.** They are checked by the Lean kernel only.
5. **The `2^71` theorem is conditional.** Lean has raw convergence only below 4,563,410,944.

## Wave 14 implications

1. **For 72 and beyond, build the nine-circuit prefix from below `2^34`.** With `T(62)` already under the gate it gives 72 directly, and the same chain then gives one circuit per further prefix circuit.
2. **Reuse the chained cell for every future row.** By my estimate from the two builds it is roughly three times cheaper per cell-bit than the Wave 12A cell, and it needs one literal per row. Rows below 24,527 bits could be redone with it at a smaller evidence zone.
3. **Treat `F(w) mod (2^S − 3^K)` as the object.** `fallSum_rotate` says the cut residues form one orbit under multiplication by `3^k / 2^(k+l)`. A useful next statement would bound how often that orbit can hit zero inside a scalar class.
4. **Test the valley window on `3n+d` cycles.** If the cycles of small `d` violate it, the bridge is the wrong hypothesis; the script's cycle finder is enough to check.

The Collatz conjecture remains open.
