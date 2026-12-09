# Wave 14A — three logarithms on a circuit, `F(w) mod (2^S − 3^K)`, and the 72-circuit exponent pair

## Outcome in five lines

1. **Unconditional 72 circuits was not reached.** What is proved, with zero axioms beyond the usual three: a nontrivial closed path with at most 72 circuits has **exactly** `(K, S) = (397573379, 630138897)` and a valley in `[4563410944, 2^35)`. Every other exponent pair is excluded.
2. The open case is closed by any one of: raw convergence below `2^35`, a `2^35` valley floor, or non-vanishing of `F(w)` modulo the single integer `2^630138897 − 3^397573379`. All three implications are Lean theorems.
3. **Conditional `2^71` ceiling: 114 → 116**, from two new kernel-checked pair-ceiling rows (225,089,410 → 382,855,892 → 677,824,848 bits). 117 fails.
4. **Three logarithms give a formal barrier, not a reduced base.** A Matveev-shape bound `exp(−C·log s·log h)` provably cannot beat the T13 pair factor 2.4286 once `C·log s ≥ 12`; a fixed exponent `κ < 11.09` on the height would. The one-circuit linear form is `d`-blind.
5. **`F(w) mod D`:** the single-perturbation family `(1,1)^a (k,l) (1,1)^b` and all periodic words `u^r` (`|u| ≤ 71`) are excluded for **every** size, unconditionally.

Module: `Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean` (namespace `Collatz.Wave14A`, 1,840 lines, 54 public theorems).
Script: `scripts/wave14_14a.py`.

## Verified metrics

| Item | Value |
|---|---|
| `lake env lean Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean` | exit 0, **70.1 s** wall (69.6 s on the first run), peak RSS 10.3 GiB |
| Warnings / errors | 0 / 0 |
| `sorry`, `admit`, custom `axiom`, `native_decide`, `import Mathlib` | none |
| `#print axioms` lines | 54, one per public theorem: 40 × `[propext, Classical.choice, Quot.sound]`, 3 × `[propext, Quot.sound]`, 9 × `[propext]`, 2 × none |
| Imports | `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry`, `Collatz.Theory.EffectiveLinearFormsAndPade` |
| Certificate tables | 6 (`rowU19/R19/M19`, `rowU20/R20/M20`), all `private noncomputable def` |
| `python3 -B scripts/wave14_14a.py` | `ALL EXACT CHECKS PASSED (5532378 checks)`, 44 s, peak RSS 18 MiB |
| `Collatz/Statement.lean` SHA-256 | `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged) |
| Module SHA-256 | `69e004c7c3f2d379540290ed33e9035650e5655758d6f85e4f494024e21b0fcb` |

`lake build` was never run. `Collatz.lean` and `research/LEDGER.md` are untouched, so the module is not yet imported by the root file.

## Pillar 2 — 72 circuits

### What is proved

| Theorem | Statement |
|---|---|
| `seventy_two_exponents_pinned` | `CircuitPath x cs x`, `cs ≠ []`, `cs.length ≤ 72`, `x ≠ 1` ⟹ `cs.length = 72 ∧ circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897` |
| `seventy_two_low_valley` | same hypotheses ⟹ `∃ v ∈ circuitValleys x cs, v < 2^35` |
| `seventy_two_valley_profile` | same hypotheses ⟹ all valleys `≥ 4563410944`, and at most 1, 2, 3, 4, 5, 6, 10 valleys below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84` |
| `seventy_two_of_valley_floor_35` | a `2^35` valley floor on nontrivial closed paths ⟹ `x = 1` for `cs.length ≤ 72` |
| `seventy_two_of_raw_two_pow_35` | raw convergence of every `0 < z < 2^35` ⟹ the same |
| `seventy_two_of_stubborn_cut` | if no valid 72-circuit word with `(K, S) = (397573379, 630138897)` has `cutDen w ∣ circuitFallSum w`, then `x = 1` for `cs.length ≤ 72` |
| `exponent_pair_classification` | `0 < K < 6586818670`, `0 < logGap S K < 4·logGap 630138897 397573379` ⟹ `(S, K)` is 1, 2 or 3 times `(630138897, 397573379)` |
| `fallSum_quotient_floor` | nontrivial closed path ⟹ `4563410945 · cutDen cs ≤ circuitFallSum cs` |

### How the argument runs at size 72

- **Gate.** `K ≥ 397573379` still holds at 72. The last gate step now needs 65 valleys above `2^36`, which uses the 58-circuit budget `T58 = 133,532,421` (one more Wave 13A row than size 71 used). The same gate fails at 73.
- **Counts.** With the existing prefix certificates, at least 71, 70, 69, 68, 67, 66, 62 valleys lie above `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. Compared with size 71, one more valley is allowed below every threshold.
- **Bands.** In units of `2^-49` the reciprocal sum is at most 182,917. The gap of `630138897/397573379` is `g = 59,584.587` units, so the sum is below `4g` but not below `g`.
- **Lattice.** `630138897/397573379` and `9809721694/6189245291` are adjacent convergents with determinant 1. Writing `(S, K) = a·(P, Q) + b·(p, q)` and using `K < 6586818670` leaves only `b = 0`, `a ∈ {1, 2, 3}`.
- **`2K*` and `3K*`.** For `2K*` the falls sum to 465,131,036, so the closing-rise bound applies and no valley lies below `2^34`; for `3K*` the 72-circuit budget from 34 bits (966,629,077) is below `K`. Either way the sum drops to 92,323 units, below `2g`.
- **`K ≥ 6586818670`.** Floors `2^42`, then `2^49` (via a cutoff at `10^11`), then `2^84`, then the T8 ceiling for 100 circuits.

### Why the last pair survives

With `(K, S) = (397573379, 630138897)` the gap is exactly `g`. If no valley lies below `2^35`, the band sum is 59,555 units, below `g` by 0.05 %. One valley in `[2^34, 2^35)` raises the bound to 75,939 units, above `g`. So the pair survives exactly when the least valley is below `2^35`, and counting cannot remove it.

Three ways to close it, with measured costs:

| Route | Requirement | Cost seen |
|---|---|---|
| 9-circuit prefix from `2^35` | every 9-circuit path from an odd `x < 2^35` ends below `2^84` | True in an exact 128-bit C scan (`--scan`: 11,716,264 tree nodes, rise cap 278). The existing kernel checker costs about 225 µs per node (8 circuits at 34 bits took 413 s), so roughly 44 minutes. |
| Raw floor `2^35` | kernel raw convergence for `z < 34,359,738,368` | 7.53 × the present floor. The Wave 9A module that carries the 4,563,410,944 certificate took 32.6 minutes to check. |
| Sharper rows | `T(63) < 397,523,884` | Now 609,857,490. Ideal pair rows from 84 bits would give about 361 million, so the whole chain may lose at most about 10 %; the current chain loses about 69 % against that ideal. |

None fits a single 90-second file. The C scan is evidence, not a proof; it is not used by any theorem.

## Pillar 2 — conditional ceiling under a `2^71` valley floor

| Theorem | Statement |
|---|---|
| `hundred_sixteen_of_valley_floor_71` | a `2^71` valley floor on nontrivial closed paths ⟹ `x = 1` for `cs.length ≤ 116` |
| `hundred_sixteen_of_raw_two_pow_71` | raw convergence below `2^71` ⟹ the same |

| New row | Start bits | Stride | Kernel cells | Pair cost | Next height |
|---|---|---|---|---|---|
| 19 | 225,089,410 | 28,136,177 | 7 | 269,686,293 | 382,855,892 |
| 20 | 382,855,892 | 76,571,179 | 4 | 504,220,437 | 677,824,848 |

- The 116-circuit budget from 84 bits is `3.83755·10^18`, below the first cutoff `3.88645·10^18` (Lean uses `385·10^16` between them).
- Row 19 alone gives 115. With both rows 117 fails: budget `5.94·10^18` against `3.87·10^18`.
- The two rows cost about 40 s of the 70 s compile.

## Pillar 1a — three logarithms

Definitions: `Baker3Log C` (bound `exp(−C·log max(s,k,2)·log max(a,b,2))`) and `PowerLog3 κ ε c` (bound `c·max(a,b)^(−κ)·exp(−ε s)`, the ABC / Subspace shape) for `|s log 2 − k log 3 + log(a/b)|`.

| Theorem | Content |
|---|---|
| `dcircuit_three_log_window`, `circuit_three_log_window` | For a `3n+d` circuit `2^l y + d = 3^k a` followed by `y + d = 2^j e`: `0 < (l+j) log 2 − k log 3 + log(e/a) < d/y` |
| `baker3Log_dcircuit`, `baker3Log_circuit` | Under `Baker3Log C`: `y < d·exp(C·log max(l+j,k,2)·log max(e,a,2))`, for every `d ≥ 1` |
| `powerLog3_circuit` | Under `PowerLog3 κ ε c`: `c·y < max(e,a)^κ·exp(ε(l+j))` |
| `tradeoff_two_circuit_bound`, `tradeoff_sharp` | Heights `H0, H1, H2` of two consecutive circuits with rise trade-off `δ`: `H2 ≤ (1+γ)(1+γ−γδ)·H0 + γ(1+γ)η`, and this factor is attained |
| `tradeoff_factor_lt_T13`, `tradeoff_factor_ge_T13` | The factor is `< 2.4286` for `δ ≥ 1/11`, and `≥ 2.4286` for `δ ≤ 0.089` |
| `powerLog3_two_circuit_height` | `PowerLog3 κ ε c`, `κ ≥ 1` ⟹ pair factor `(1+γ)(1+γ−γ/κ)` on `Hb = log₂(v+1)` |
| `baker3Log_two_circuit_height` | `Baker3Log C` ⟹ pair factor `(1+γ)(1+γ−γ/(C·L))`, `L = log max(l₁+k₂, k₁, 2)` |
| `matveev_shape_no_gain` | `C·L ≥ 12` ⟹ that factor is `≥ 2.4286` |
| `logb_two_three_window`, `rise_le_height`, `height_step`, `Hb_nonneg` | `1.5849 < log₂ 3 < 1.585` and the height bookkeeping |

Here `γ = log₂ 3 − 1`.

Reading:

- **The form is `d`-blind.** `baker3Log_dcircuit` holds for every `3n+d`, including those with cycles. It uses the Archimedean sign but no integrality at `d = 1`, so it fails the Wave 13 filter on its own.
- **Shape comparison.** The gain enters only through `δ = 1/κ`, the exponent on the height `max(a,b)`. The threshold is `κ < 11.09–11.13` (script A2). Matveev's exponent is `C·log s`, which exceeds 12 for every real constant, so the Matveev shape gives no base below 1.5584 per circuit. An ABC-shape bound with `κ = 1` would give pair factor 1.585, base 1.2589.
- **No reduced base `B < 1.55` is proved.** It would need a three-logarithm bound that is polynomial in the height with exponent below 11; nothing of that strength is known.

## Pillar 1b — `F(w)` against `D = 2^S − 3^K`

| Theorem | Content |
|---|---|
| `fallSum_trivial_block` | `F((1,1)^n ++ v) − 2·D((1,1)^n ++ v) = 4^n·(F(v) − 2·D(v))` in ℤ |
| `fallSum_ones`, `almostConstant_defect` | `F((1,1)^n) = 2(4^n − 3^n)`; for `(1,1)^n (k,l)` the defect is `4^n·(2·3^k − 2^k − 2^(k+l))` |
| `almostConstant_between`, `almostConstant_not_dvd`, `not_dvd_of_between` | negative defect ⟹ `D < F < 2D`, hence `D ∤ F` |
| `almostConstant_no_cycle` | `CircuitPath x ((1,1)^n ++ [(k,l)]) x` ⟹ `x = 1`, **all** `n, k, l` |
| `single_perturbation_no_cycle` | `CircuitPath x ((1,1)^a ++ (k,l) :: (1,1)^b) x` ⟹ `x = 1`, **all** `a, b, k, l` |
| `fallSum_wordPow`, `geomSum_identity`, `periodic_word_no_cycle` | `F(u^r) = F(u)·G_r` and `D(u^r) = D(u)·G_r`; closed path on `u^r` with `u.length ≤ 71` ⟹ `x = 1`, every `r` |
| `no_cycle_of_fallSum_lt_four`, `fallSum_quotient_floor` | `F < 4D` ⟹ `x = 1`; nontrivial cycle ⟹ `F ≥ 4563410945·D` |
| `word_cycle_at_cutDen` | every valid word with `3^K < 2^S` closes on `3n + D(w)` |

Helpers also public: `ones_succ`, `odds_append`, `steps_append`, `odds_ones`, `steps_ones`, `ones_path`, `fallSum_singleton`, `odds_singleton`, `steps_singleton`, `circuitPath_split`, `circuitPath_singleton`, `closed_path_sign`, `odds_wordPow`, `steps_wordPow`, `geomSum_pos`.

Notes:

- The positive-defect case of the single-perturbation family is the only non-elementary step. It forces `0 < S log 2 − K log 3 < 4/2^max(n,k)`, which contradicts T13's `1/K^9` bound once `max(n,k) ≥ 71`; smaller sizes fall to the 71-circuit theorem. So this family uses integrality at `d = 1`, the sign, and coupling across all circuits.
- No "staircase" family was formalised.
- **Residue experiment** (script A4, exact): words with `m = 3, 4, 5` circuits in boxes of 468,056 / 364,635 / 247,185 words.
  - `F mod D` is far from equidistributed: `⌊F/D⌋ = 1` for 64–78 % of words, and the lowest decile of `(F mod D)/D` holds 13–38 %.
  - At `d = 1` no nontrivial word has `D ∣ F`. The uniform model predicts 1.66, 1.05, 0.48 hits per box, so these boxes do not separate `d = 1` from `d > 1`.
  - At `d = 5, 13` the hit counts (2, 4, 2 and 8, 10, 1) are of the size of the model. At `d = 439` they swing (0, 18, 0 against 10.5, 12.8, 4.9).
  - Every hit was replayed as a real cycle of `3n+d`.

## Honest bottlenecks

- **72 is open** in exactly one exponent pair. The obstruction is one valley in `[2^32.09, 2^35)`; it is a compile-time obstruction, not a mathematical one (the C scan passes).
- **73 fails earlier**, at the gate `K ≥ 397573379`: it would need 66 valleys above `2^36`, hence a 59-circuit budget below about 172 million, against 211.6 million from the current rows.
- **Three logarithms**: only barriers. The result is conditional on predicates (`Baker3Log`, `PowerLog3`) that are not proved, and the unconditional content is that the known shape does not help.
- **Residues**: the small-box experiment shows Archimedean concentration of `F/D` but no `d = 1` signal.
- **Compile margin**: 70 s of 90 s, with a 10.3 GiB peak. The two rows are the main cost (about 40 s measured together); dropping row 20 would leave the ceiling at 115.

## Wave 15 implications

1. **Cheapest unconditional 72**: a kernel-fast 9-circuit prefix certificate from `2^35`. The tree has 11.7 million nodes; it needs about 3 µs per node, i.e. a bit-parallel (SWAR) scan over residue classes rather than the per-node checker. A module of its own, proving `PrefixCap 35 9 278`, plugs straight into `count72` with `h = 71`.
2. **Alternative**: shard the raw-floor certificate to `2^35` over several modules; `seventy_two_of_raw_two_pow_35` then finishes.
3. **A number-theoretic target**: `seventy_two_of_stubborn_cut` reduces 72 to one modulus `D = 2^630138897 − 3^397573379`. By `seventy_two_valley_profile` and `seventy_two_low_valley`, after rotating to the least valley the start is below `2^35`, so the quotient `F/D = x + 1` is at most `2^35`, and at most 10 valleys lie below `2^84`. A 2-adic or 3-adic argument on that single `D` would close 72 without any scan.
4. **Beyond 72**: every further size needs the gate first. Near-lossless rows (at most about 10 % total loss against ideal pair rows) would lift both the gate and `T(63)`; that is the route that scales.
5. **Three logarithms**: do not pursue Matveev-shape inputs for the base. Only a height exponent below 11 matters; `powerLog3_two_circuit_height` is the ready-made consumer if such a bound ever appears.
6. **Conditional ceiling**: each extra circuit above 116 costs roughly one more row at 678 million bits or higher (about 20 s of kernel time each); 117 needs a third row.
7. **Root import**: add `import Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo` to `Collatz.lean` and the ledger entry; this wave did not touch either file.

## Reproduction

```
lake env lean Collatz/Wave14/ThreeCircuitCouplingAndSeventyTwo.lean   # 70 s, 10.3 GiB
python3 -B scripts/wave14_14a.py                                      # 44 s, 18 MiB
python3 -B scripts/wave14_14a.py --scan                               # adds the exact C prefix scan (needs cc)
```
