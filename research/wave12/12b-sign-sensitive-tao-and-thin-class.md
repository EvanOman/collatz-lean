# Wave 12B — Tao's Theorem 1.3 holds for `3n-1`; the four-property route is sealed; no class of `3n-1` is thin

**Wave 10D's dichotomy is resolved in the kernel: the first branch holds and the second is false.** `tao_theorem_1_3_minus` proves `TaoAlmostBounded minusControl`, so `3n-1` has all four properties (positivity, root irreducibility, Tao 1.3, Krasikov–Lagarias `21/25`) and still has two cycles that never reach 1. No argument using only those four properties can prove `Collatz.Conjecture`.

**Every residue class of `3n-1` carries at least `κ Y^(21/25)` starts from the 5-basin and from the 17-basin.** So the hypothesis of `conjecture_of_thin_class` fails for `3n-1` in every class of every modulus, while for the frozen map it is equivalent to the conjecture.

- Lean module: [`Collatz/Wave12/SignSensitiveTaoAndThinClass.lean`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean)
- Exact census: [`scripts/wave12_12b.py`](../../scripts/wave12_12b.py)

## Verification

| Check | Result |
|---|---|
| `lake env lean Collatz/Wave12/SignSensitiveTaoAndThinClass.lean` | exit 0, **54 s** wall, 0 errors, 0 warnings |
| Peak resident memory | 7.67 GiB (8,043,904 KiB); the three imports alone load 6.50 GiB |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `import Mathlib` | none |
| `#print axioms` at end of file | all 165 public theorems; every one is within `[propext, Classical.choice, Quot.sound]` |
| `python3 -B scripts/wave12_12b.py` | exit 0, all checks pass, 18 s, 42 MiB, standard library only |
| `Collatz/Statement.lean` SHA-256 | `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged) |
| Module SHA-256 | `350d9d480a52b20b2e279c60792580118100acfe8fc11722d256020124830f18` |

Imports are `Collatz.Wave10.Wave10RedTeam`, `Collatz.Wave10.IrreducibilityAndShellDecay` and `Collatz.Wave7.TaoFullTheorem13`. I edited only the three Wave 12B files; `Collatz.lean` does not import the new module yet. I never ran `lake build` and never ran two Lean processes at once.

## Pillar 1 — Tao's Theorem 1.3 for `3n-1`

```lean
theorem tao_theorem_1_3_minus : TaoAlmostBounded minusControl
-- ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
--   HasLogDensity {n | 0 < n ∧ ∃ k, minusControl^[k] n ≤ f n} 1
```

| Endpoint | Statement |
|---|---|
| [`tao_theorem_1_3_minus`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6636) | Tao 1.3 for the ordinary `3n-1` map on positive integers |
| [`tao_negative_half_line`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6728) | the same theorem for the frozen integer map `n/2`, `3n+1` on negative starts, via Wave 10D's `tao_minus_iff_negative_half_line` |
| [`tao_minus_quantitative`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6678) | one `c, C > 0` with harmonic proportion of orbits reaching `≤ N₀` at least `1 − C/(log N₀)^c`, at every cutoff |
| [`four_property_route_sealed`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6703) | `¬ ∀ T, positivity → RootIrreducible T → TaoAlmostBounded T → BackwardGrowth T (21/25) … → UniversalOne T` |
| [`no_sign_sensitive_tao_gap`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6696) | `¬ (TaoAlmostBounded Collatz.step ∧ ¬ TaoAlmostBounded minusControl)` |
| [`minus_four_of_four`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6712) | all four properties for `3n-1`, plus the 5-cycle, the 17-cycle and `¬ UniversalOne` |

### How the proof goes, and where the prompt's premise was wrong

There is no black-box transfer from the frozen theorem. `3n-1` on positive integers is `3n+1` on negative integers, and Tao's theorem for positive starts says nothing about negative ones. The proof is a replay of Tao's argument for the Syracuse map `N ↦ (3N−1)/2^ν`.

Wave 6D's unit-offset isomorphism covers Propositions 1.14 and 1.17 only. It does not cover Section 5, where the size ordering on the integers enters. Four places there needed new estimates.

The namespace `TaoMinus` holds 143 public theorems: the part of the Wave 7B replay whose statement or proof depends on the sign, re-proved, plus about ten new lemmas. Every sign-independent declaration is used from `TaoCollatz` unchanged. A token-level dependency closure selected what to re-prove; Lean's type checker then rejects any remaining use of a `3n+1` lemma on a `3n-1` object.

| Ingredient | Change for `3n-1` | Lean |
|---|---|---|
| Affine identity | `2^{|a|}·Syr^n N + F_n(a) = 3^n N`: the offset is subtracted | [`syr_iterate_key`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L264) |
| Lemma 2.1 (valuation tuple ↔ dyadic class) | proved over `ℤ`, since truncated subtraction breaks the upstream route | [`valVec_eq_iff_dvd`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L421) |
| Dyadic residue of a tuple | exactly the negative of the `3n+1` residue | [`valuationResidue_eq_neg`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L710) |
| Proposition 1.9 | same statement, same constants | [`valuation_dist`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L1054) |
| Ternary offset law | reflection `X ↦ −X` of Tao's `Syrac(ℤ/3ⁿℤ)` | [`syracZ_apply`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L479) |
| Proposition 1.14 | oscillation is equal, so the bound holds with Wave 6's own constant | [`osc_syracZ_reflect`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L675), [`fine_scale_mixing_at`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L682) |
| Reconstructed start | `N* = (M·2^{|a|} + F)/3^k`, endpoint residue `−F·2^{−|a|}`; the size guard disappears | [`solvable_iff_fmapZ`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L3917), [`Nstar_mem_logWindow_atX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L4070) |
| Point-mass ↔ harmonic comparison (5.19) | the lower core inequality is new; the upper one follows from the old | [`perNTerm_harmonic_approx_atCX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L4325) |
| Proposition 1.11 | same statement | [`stabilization`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L5450) |

The sign matters most in the orbit bracket. For `3n+1`, `Syr^n N ≥ 3^n N/2^{|a|}` exactly. For `3n-1` the inequality reverses and the lower bound loses an additive `3^n` ([`syr_iterate_bracket`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L1394)). Four proofs consumed the lower bound:

- **Passage-time edge** ([`passtime_edge_of_good_atX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L1767)): absorbed by the spare `log 2` in the upstream margin II.
- **Passage scale** ([`stepback_passage_scale_atX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L2505)): the upper constant becomes 3, and the statement changes accordingly.
- **Step-back window** ([`stepback_size_window_atX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L2698)): same statement, proved from a stronger slack `2·log 2·log^{0.6}x + 2 ≤ log^{0.7}x` ([`slack_minus_at`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L2607)).
- **Early return** ([`reverse_early_return_whp_atCX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L2992)): needs a stronger size contradiction, proved at the unchanged cutoff ([`earlyReturn_size_contra_minus_atX`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L2861)).

No cutoff or exponent of the upstream chain changed. The constants built on the fine-scale constant are restated with identical expressions, because Wave 7B's copy is private.

The upstream replay is Trevor Morris's formalization (Apache 2.0), as adapted in Wave 7B. The new file carries the attribution and the list of changes.

## Pillar 2 — thin classes

```lean
theorem minus_basin_class_growth {a : ℕ} (ha0 : 0 < a) (ha : a % 3 ≠ 0) {M : ℕ} (hM : 0 < M)
    (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin a) c M Y
```

| Theorem | Statement |
|---|---|
| [`minus_basin_class_growth`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6996) | every basin of `3n-1` with target prime to 3 has `≥ κ Y^(21/25)` members in every class of every modulus |
| [`minus_five_and_seventeen_class_growth`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L7071) | the 5-basin and the 17-basin each have that growth in every class, and the basins of 1, 5, 17 are pairwise disjoint |
| [`minus_no_thin_class`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L7142) | `¬ ThinClass minusControl c M` for every `M > 0` and `c` |
| [`thin_class_iff_conjecture`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L7103) | `ThinClass Collatz.step c M ↔ Collatz.Conjecture` for every `M > 0` and `c` |
| [`thin_class_route_needs_sign`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L7161) | both of the above, and no argument from the four shared properties can produce a thin class |

The proof reuses Wave 10B's `ClassRules.saturate` without re-proving it. Counting the members of a `3n-1`-backward-closed set in the class of `−x` satisfies the class rules of the frozen map ([`refl_count_rules`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6797)). That gives domination by any one class ([`minus_class_domination`](../../Collatz/Wave12/SignSensitiveTaoAndThinClass.lean#L6846)), and Wave 10D's `minus_backward_growth` supplies the exponent. Multiples of 3 are handled by replacing the odd part `m` with `4m−1`. The simpler map `m ↦ 3m−1` is not injective: 171 and 192 both go to 512.

### Census to `10^7`

Every start up to `10^7` was resolved for both maps. Under `3n-1` the basins of 1, 5 and 17 have 3,273,791, 3,244,985 and 3,481,224 members. Under `3n+1` all `10^7` starts reach 1.

For each modulus the table gives the range over residue classes at `X = 10^7`. "Bad" means not in the basin of 1. The exponent is the local growth rate of each cell between `10^6` and `10^7`.

| M | 5-basin density | 17-basin density | least bad density | least bad count / `X^0.84` | growth exponent, all cells | `3n+1` bad starts |
|---:|---|---|---:|---:|---|---:|
| 8 | 0.3237–0.3257 | 0.3476–0.3487 | 0.6718 | 1.107 | 0.997–1.004 | 0 |
| 9 | 0.3241–0.3251 | 0.3477–0.3487 | 0.6723 | 0.985 | 0.997–1.004 | 0 |
| 12 | 0.3239–0.3259 | 0.3474–0.3487 | 0.6719 | 0.738 | 0.997–1.005 | 0 |
| 16 | 0.3231–0.3263 | 0.3472–0.3490 | 0.6712 | 0.553 | 0.995–1.005 | 0 |
| 24 | 0.3231–0.3268 | 0.3472–0.3496 | 0.6714 | 0.369 | 0.996–1.007 | 0 |
| 27 | 0.3231–0.3262 | 0.3470–0.3496 | 0.6712 | 0.328 | 0.995–1.006 | 0 |

- No cell is empty at any of the cutoffs `10^4, 10^5, 10^6, 10^7`. The thinnest cells at `10^7` hold 119,672 members of the 5-basin (class 5 mod 27) and 128,520 of the 17-basin (class 1 mod 27).
- Classes divisible by 3 are as full as the others.
- The bad count over `X^0.84` in the thinnest cell mod 27 is 0.101, 0.153, 0.226, 0.328 across the four cutoffs. That is a factor of about `10^0.16` per decade, as linear growth predicts. Values below 1 reflect the constant `0.672/M`, not the exponent.

The script also checks, on finite ranges, the identities the Lean replay depends on: the reversed affine identity and one-sided bracket, the residue reflection, the reflected endpoint law (exact multiset equality mod `3^5` over the 519,252 odd starts below `2^20` whose first five valuations sum below 20), the reflected class rule, and the `4m−1` lift.

### The exact threshold

For the frozen map, the conjecture is equivalent to one class having `o(Y^(21/25))` bad starts along some sequence. For `3n-1`, every class has at least `κ Y^(21/25)` bad starts, and the census shows a density near 0.672 in each class. A thin-class proof must therefore establish a bound that is false for `3n-1` by a factor of order `Y^0.16`.

Lean now rules out positivity, root irreducibility, Tao 1.3 and KL `21/25`, alone or together, as a source of that bound. Any proof by this route must use an arithmetic input that fails for the 5-basin and 17-basin of `3n-1`.

## Wave 13 implications

1. **Retire the four-property family.** Purely ergodic, Fourier, modular-irreducibility and backward-tree arguments are closed as a route to the conjecture, individually and jointly. New work should name the property that fails for `3n-1` before starting.
2. **The surviving sign-sensitive inputs are the ones about cycles.** In this repository those are the sign of `2^S − 3^K` on a cycle (`plus_cycle_sign`, `minus_cycle_sign`), the circuit exclusions of Waves 9A/12A, and the Baker-type gap bounds of T5/T11. This is my reading of what remains, not a theorem.
3. **Use `3n-1` as a mandatory control for any density-upgrade claim.** `tao_minus_quantitative` gives `3n-1` the same quantitative Tao bound as the frozen map, and `minus_basin_class_growth` gives its nonroot basins the full KL exponent in every class. A proposed upgrade from "almost all" to "all" that does not visibly break on `3n-1` is wrong.
4. **The replay is reusable for other unit offsets.** The sign-dependent interface is small: the affine identity, Lemma 2.1, the residue reflection, the reflected offset law and one orbit bracket. A `3n+d` version would need the same four lower-bracket repairs.
5. **Integration.** `Collatz.lean` and `research/LEDGER.md` need the new module and the `KILLED` entry for the four-property route; I did not touch either.

## Reproduction

```sh
lake env lean Collatz/Wave12/SignSensitiveTaoAndThinClass.lean
python3 -B scripts/wave12_12b.py            # X = 10^7
python3 -B scripts/wave12_12b.py 1000000    # 4 s
```
