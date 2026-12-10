# Theory Track T16: the `2.3958` Pair-Factor Wall, Overlapping Moving-Shift Windows, and T15's Threshold

- **Lean module:** [`Collatz/Theory/PrimeCancellationPadeAndPairWall.lean`](../../Collatz/Theory/PrimeCancellationPadeAndPairWall.lean) (`53` public theorems, `10` public definitions, `7` private declarations, `1,339` lines; imports `Collatz.Wave14.Wave14RedTeam` and `Collatz.Theory.ThreeLogZeroEstimateAndBaker` only, no `import Mathlib`).
- **Certificate script:** [`scripts/theory_t16.py`](../../scripts/theory_t16.py) (pure standard library; `47` checks, `44` exact and `3` floating-point, all passing, in `17 s` and `14 MB`).
- **Verification:** `lake env lean Collatz/Theory/PrimeCancellationPadeAndPairWall.lean` exits `0` with `0` errors and `0` warnings in `44 s` (peak RSS `7.76 GB` = `7.40 GiB`, of which about `7.2 GB` is the import). No `sorry`, `admit`, `native_decide` or custom axiom; kernel certificates use `decide +kernel`. All `53` EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T16 files were created; `lake build` was never run.
- **Not registered:** the track rules forbid editing `Collatz.lean`, so the module is not yet imported there. `scripts/ci_audit.py` will flag this until a maintainer adds `import Collatz.Theory.PrimeCancellationPadeAndPairWall`.

Throughout, `δ = log 3 / log 2`, `h(x) = log₂(x + 1)` is the bit height of a valley, `m` the number of circuits of a cycle, `K` its number of odd steps, and `μ` the moving-shift exponent (`μ = 7` in T13, `μ = 6.8` in T14).

---

## 0. The numbers that were asked for

| Quantity | T13 | T14 | T16 | Walls (Wave 14D) |
| --- | --- | --- | --- | --- |
| Pair factor (chain growth per two circuits) | `2.4286` | `2.4261` | **`2.37591396`** `= 1.5414²` | `2.3958` (broken), `2.1883` (**not** reached) |
| Circuits closed at `2^71`, window `1/(82 K)` | `64` | `64` | **`80`** (81 fails) | |
| Circuits closed at `2^100`, window `1/(82 K)` | `106` | `106` | **`125`** (126 fails) | |
| Same, one-sided continued-fraction windows | — | — | **`86`** at `2^71`, **`135`** at `2^100` | |

- `2.37591396 < 2.3958 < 2.4261 < 2.4286` and `2.1883 < 2.37591396` are `t16_pair_factor`.
- The counts are `t16_exact_ceilings`, `t16_strictly_more_circuits` (which also re-proves T13's and T14's `64`/`106` and the failure of `65`/`107`), `t16_shell_71`, `t16_shell_100`, `t16_local_shell_71`, `t16_local_shell_100`.
- **The pair factor is not a new Padé exponent.** It is the amortized growth of the chain from T14's unchanged `μ = 6.8` window. The prime-cancellation Padé survey that the roadmap proposed does not reach the wall (§2.1).
- **Most of the circuit gain is not the pair factor.** Of the `16` extra circuits at `2^71`, the smaller base alone (with T14's prefactor `44 m h`) gives `1` (`65`), the new prefactor alone (with T14's pair factor `2.4261`) gives `15` (`79`); at `2^100` the split is `108` and `122` against `125` (script §4).
- Wave 14A's conditional `116` at the floor `2^71` is still out of reach of the linear-forms chain: `80`, or `86` with one-sided windows.

---

## 1. Results

### Target A: the pair-factor wall

| Statement | Theorem |
| --- | --- |
| T14's `6.8` window holds at **every** consecutive pair of circuits: `h(x) ≤ 416.6 + 6.8·max(fall, cof, cof')` | `circuit_window_frac` |
| Potential step: `Φ' + 69 ≤ 1.5414·(Φ + 69)` | `potR_step`, `pot_step` |
| Chain: heights and rise sums along a circuit path | `overlap_chain` |
| **Budget:** `K ≤ (1.953·h(x) + 85.02)·1.5414^m` for every circuit path with `m` circuits from `x` | `t16_budget` |
| Chain test: `x < 82·m·(1.953 h(x) + 85.02)·1.5414^m` for a cycle with least valley `x` | `t16_window_chain` |
| Decidable closing predicate and soundness | `closes16`, `budget16Le`, `closes16_sound`, `budget16Le_sound`, `t16_window_excludes_shell` |
| Exact ceilings `80` / `125` | `t16_exact_ceilings` |
| Strictly more than T13 and T14 at `2^71` and `2^100` | `t16_strictly_more_circuits` |
| T16 closes whatever T13 or T14 closes, all `F ≤ 200`, `m ≤ 300` | `t16_dominates_t13_t14` |
| No cycle with `≤ 80` circuits and least valley in `[2^71, 2^72)`; `≤ 125` in `[2^100, 2^101)` | `t16_shell_71`, `t16_shell_100` |
| Floor form: `≤ 80` circuits, least valley in `[2^71, 2^H)`, `H ≤ 10^80`; `≤ 125` above `2^100` | `t16_window_ceiling_71`, `t16_window_ceiling_100` |
| One-sided best approximation | `one_sided_best_approx` |
| One-sided window from a kernel certificate | `oneSidedCheck`, `two_log_one_sided_window`, `one_sided_window_71`, `one_sided_window_100` |
| No cycle with `≤ 86` circuits and least valley in `[2^71, 2^72)`; `≤ 135` in `[2^100, 2^101)` | `t16_local_shell_71`, `t16_local_shell_100` |
| `87` and `136` cannot be closed from the T16 budget by any window | `t16_local_ceiling_witnesses` |
| Pair factor against the walls | `t16_pair_factor`, `t16_game_rate_le`, `t14_disjoint_pair_factor_gt_wall` |
| Walls as conditions on `μ`, old and new shape | `disjoint_shape_walls`, `overlap_shape_walls` |
| The overlapping-window rate cannot be improved from its constraints | `overlap_game_tight` |

Exact ceilings of the three chains with the window `1/(82 K)` (script §4; the rows `2^71` and `2^100` are Lean theorems):

| Floor | T13 | T14 | T16 |
| --- | --- | --- | --- |
| `2^36` | 17 | 16 | 28 |
| `2^44` | 27 | 26 | 39 |
| `2^61` | 50 | 49 | 65 |
| `2^71` | 64 | 64 | **80** |
| `2^84` | 83 | 82 | 100 |
| `2^100` | 106 | 106 | **125** |
| `2^128` | 148 | 148 | 169 |
| `2^163` | 200 | 201 | 224 |
| `2^200` | 257 | 257 | 282 |
| `2^364` | 508 | 509 | 542 |

T16 is strictly ahead of both at every floor `2^F`, `14 ≤ F ≤ 400` (script). Bits per circuit: T13 `0.64006`, T14 `0.63932`, T16 `0.62424`.

### Target B (Pillar 3): T15's threshold

| Statement | Theorem |
| --- | --- |
| Exponent-one windows as a hypothesis: `1/(82 K)` to `10^105`, `1/(12000 K)` to `10^3500` | `TwoLogWindow`, `twoLogWindow_sharp`, `twoLogWindow_large` |
| Inside a window, `\|a log 2 − b log 3\| ≥ 1/(c·A)` for `a ≠ 0`, `\|b\| ≤ A` | `two_log_int_lower_of_window` |
| Non-degeneracy once `m > c·A²·(H + 3)` (T15: `m > 4·A¹⁰·(H + 3)`) | `noSmallRelation_of_window` |
| T15's bound above `8c·450⁸·n²⁴·H⁹`, level `2(450 n³ H)⁴` inside the window | `three_log_baker_of_window` |
| Threshold `656·450⁸·n²⁴·H⁹`, level `≤ 10^105` | `three_log_baker_window_sharp` |
| Threshold `96000·450⁸·n²⁴·H⁹`, level `≤ 10^3500` | `three_log_baker_window_large` |
| First admissible bit length for `H = 4`: `1740 → 295` | `t16_first_bit_length` |

The conclusion is T15's, unchanged: `|m log 2 + log e − k log 3 − log d| ≥ 2^(−42000000 n⁸ H³)`.

| `H` | first `n` with an admissible `m < 2^n`, T15 | T16, window `82` | T16, window `12000` |
| --- | --- | --- | --- |
| 4 | 1740 | **295** | 303 |
| 8 | 1785 | 305 | 314 |
| 64 | 1921 | 336 | 344 |
| 1024 | 2100 | 376 | 384 |
| `10^6` | 2541 | 473 | 481 |

(The `H = 4` row for T15 and window `82` is a Lean theorem; the others are exact script evaluations.)

**All-height two-logarithm bound: no improvement.** T14's `log(4/3)/K^8.89` is unchanged. T16 adds no two-log Padé input, and `8.88` would need an exponent-one window through `10^4350` (script §7).

---

## 2. How it works

### 2.1 The Padé survey (script §2): the proposed route does not reach the wall

In the disjoint-pair shape of T13/T14 the pair factor is `δ² − (δ − 1)/μ`. `disjoint_shape_walls` proves that `2.3958` needs `μ ≤ 5.03` and `2.1883` needs `μ ≤ 1.81`.

The script evaluates the `[A/B]` Padé rows of `(1 − z)^N` at `z = 1/9, −1/8, 1/3, 1/4, −1/3, 8/9, 13/256` over asymmetric degree grids, with exact integers, and divides by the **true gcd** of the evaluated triple, which is at least as large as any Legendre/Kummer `v_p` divisor `Δ_n`.

- Only `z = 1/9` and its mirror `−1/8` give a finite exponent. `z = 1/3, 1/4, −1/3, 8/9, 13/256` give none.
- The best rows are diagonal, near `A = B = 0.55 N`: the `(5:4)`/`(11:9)` family T11–T14 already use.
- Finite-degree exponents with the true gcd: `5.210` (`N = 360`, `A = B = 200`), `5.278` (`N = 360`, grid optimum), `5.714` (`N = 720`). These are optimistic at small `N`; T14's asymptotic double-carry ceilings are `5.44` and `5.48`.
- No surveyed row has `μ ≤ 5.03`. At `μ = 5.21` the disjoint-pair factor is `2.3998 > 2.3958`.

These exponents are floating-point evaluations of exact integer rows; nothing in the Lean file depends on them. The verdict is negative: prime cancellation on this Padé family cannot bring the disjoint-pair factor under `2.3958`.

### 2.2 Overlapping windows (Section 1)

T14's moving shift gives, for consecutive circuits `a : x → y`, `b : y → z`,

```
h(x) ≤ 416.6 + 6.8 · fall(a)     or     h(x) ≤ 416.6 + 6.8 · max(cof(a), cof(b)).
```

T13/T14 apply this to disjoint pairs `(1,2), (3,4), …`. It holds for every pair `(i, i+1)` (`circuit_window_frac`), and a large cofactor then pays for two windows.

With the edge cost `h(y) + ε·cof(a) + (fall(a) − 1) ≤ D·h(x)`, `D = 1.584963`, `ε = 0.584962` (`edge_cost_rational`), define

```
Φ(h, c) = D h − ε c            if h ≤ 416.6 + 6.8 c   (covered)
Φ(h, c) = κ (D h − ε c)        otherwise,   κ = 1.5414 / D.
```

`potR_step` proves `Φ' + 69 ≤ 1.5414 (Φ + 69)` in all four cases by linear arithmetic. An uncovered circuit forces the next one to be covered, which is where the factor `κ` is recovered. Per two circuits the growth is `1.5414² = 2.37591396`, against the exact rate `δ(δ − (δ − 1)/6.8) ∈ (2.3757, 2.3758)` of the constraint system (`t16_game_rate_le`).

`overlap_game_tight` shows the rate is sharp for these constraints: cofactor `(D h − 416.6)/6.8` on every second circuit satisfies all windows and grows by exactly `D(D − ε/6.8)` per period.

### 2.3 Budget and chain (Sections 1–2)

Summing the potential bound geometrically gives `t16_budget`: `K ≤ (1.953 h(x) + 85.02)·1.5414^m`. T13 and T14 bound each rise by the largest height and get `41 m h·2.4286^(m/2)`, `44 m h·2.4261^(m/2)`; the factor `m` disappears here.

The chain is T13's: a cycle with least valley `x` has `0 < S log 2 − K log 3 < m/x`, and `|S log 2 − K log 3| ≥ 1/(82 K)` for `K ≤ 10^105`. So `x < 82·m·K` and

```
closes16 82 m F :   82 · m · (1953 (F + 1) + 85020) · 15414^m  ≤  2^F · 1000 · 10000^m.
```

### 2.4 One-sided windows (Section 3)

The cycle form is positive, so only approximations from one side matter. `one_sided_best_approx`: for adjacent `(P₁, Q₁)`, `(P₂, Q₂)` with residuals `l₁ ≥ 0 ≥ l₂`, every positive form with `0 < K < Q₁ + (j + 1) Q₂` is at least `l₁ + j·l₂`. `oneSidedCheck` verifies the hypotheses in the kernel from 80-digit enclosures of `log 2`, `log 3`.

| Floor | Range of `K` | Positive form `≥` | Closes | Convergent index, `j` |
| --- | --- | --- | --- | --- |
| `2^71` | `K < 4640282259296926456 ≈ 2^62.01` | `1/6592538796884170119 ≈ 2^−62.52` | `86` | 35, `j = 0` |
| `2^100` | `K < 8360810638231427833453149306 ≈ 2^92.76` | `1/7473217968876085168632088020 ≈ 2^−92.59` | `135` | 53, `j = 1` |

`t16_local_ceiling_witnesses` certifies positive forms with `K` inside the T16 budget of `87` (resp. `136`) circuits that are smaller than `87/2^71` (resp. `136/2^100`). So `86` and `135` are the exact reach of the T16 budget at these shells, whatever lower bound is used. Two-sided windows give `86` and `133` (script).

### 2.5 T15's threshold (Section 5)

T15's `Thr = 8192·450⁴⁰·n¹²⁰·H⁴¹` is `4·A¹⁰·2H` with `A = 2(450 n³ H)⁴`: the level-`A` non-degeneracy was fed by `log(4/3)/K^8.89`, rounded to exponent nine. Inside an exponent-one window the same step costs `c·A²·(H + 3)`, giving `8c·450⁸·n²⁴·H⁹`. `thr_facts_window` re-derives the other conditions of T15 (`n ≥ 200`, `(3ρ²)⁴ ≤ m`, `K₀²L ≤ 2^n`, `2Lρ² ≤ m`) from the new threshold; the rest of T15's proof is reused through its lemmas.

---

## 3. Limits

1. **`2.1883` is not reached.** In the T16 shape `δ(δ − (δ − 1)/μ)` it needs `μ ≤ 2.87` (`overlap_shape_walls`). The survey's least finite-degree exponent is `5.21` and T14's asymptotic ceiling is `5.44`, where the T16-shape factor would be about `2.342`.
2. **The pair factor is amortized.** It is a growth rate of the chain per two circuits, from the same `μ = 6.8` input. `t14_disjoint_pair_factor_gt_wall` records that T14's disjoint-pair factor is still above `2.3958`.
3. **Counts are per shell.** `80`/`125` and `86`/`135` exclude cycles whose least valley lies in the stated dyadic shell. `t16_window_ceiling_71` and `t16_window_ceiling_100` extend `80`/`125` to all least valleys below `2^(10^80)`; the one-sided `86`/`135` have no such extension here, because each certificate covers one range of `K`.
4. **Still below Wave 14A.** Under the floor `2^71`, Wave 14A's pair-ceiling rows give `116` circuits; the linear-forms chain gives `80` (`86`). Wave 13A already excludes `71` circuits with no floor.
5. **The Padé survey is numerical.** Exact integer rows and gcds, floating-point logarithms, finite degree. It supports a negative verdict and is not a Lean theorem.
6. **Target B has a level cap.** `three_log_baker_window_sharp` needs `2(450 n³ H)⁴ ≤ 10^105` (for `H = 4`: `n ≤ 43,633,829`); `three_log_baker_window_large` needs `≤ 10^3500`. Beyond that only T15's threshold is available.
7. **Target B moves the threshold, not the bound.** The first admissible `m` drops from about `2^1739` to about `2^294.8`, and the lower bound is still `2^(−42000000 n⁸ H³)` (about `2^(−1.5·10^29)` at `n = 295`, `H = 4`). It is no closer to a Collatz floor.
8. **The new threshold is balanced.** `(3ρ²)⁴ = 81·450⁸·n²⁴·H⁸` from the radius condition `Rs⁴ ≤ 2^n` has the same order as the non-degeneracy term `656·450⁸·n²⁴·H⁹`. A better two-log input cannot lower it further; T15's parameters would have to change.

---

## 4. Wiring formulas for Wave 16 / 17

```
budget        K ≤ (1.953 h(x) + 85.02) · 1.5414^m                               t16_budget
chain         x < 82 m (1.953 h(x) + 85.02) · 1.5414^m      (K ≤ 10^105)        t16_window_chain
shell test    closes16 82 m F  ∧  budget16Le m F (10^105)                       t16_window_excludes_shell
monotone      closes16 c m F → closes16 c m F'  (F ≤ F')                        closes16_mono
local test    oneSidedCheck D n1 n2 P1 Q1 P2 Q2 j R  ∧  closesLocal Q1 Q2 j R m F   t16_local_excludes_shell
              closesLocal:  budget(m, F) < Q1 + (j+1) Q2   and   m R ≤ 2^F
three logs    TwoLogWindow c N,  2 (450 n^3 H)^4 ≤ N,  m > 8 c 450^8 n^24 H^9   three_log_baker_of_window
```

- New certificates for other shells come from `python3 scripts/theory_t16.py --emit` (function `best_local`).
- Any future moving-shift exponent `μ` enters the chain as base `≈ sqrt(δ(δ − (δ − 1)/μ))`; `potR_step` has to be re-run with the new window constants `(A, μ)`.
- A red-team pair-factor test should now use the T16 shape and the T16 prefactor: with them, one more circuit at `2^71` (81) is the next target, not `2.3958`.

---

## 5. Suggested next steps

1. **Lower the additive constants.** The budget prefactor `1.953 h + 85.02` carries the shift `69` and the window constant `416.6`. A joint choice of the window constant and the potential shift should gain a few circuits at `2^71` without any new exponent.
2. **One-sided windows for all shells.** A table of certificates for `F = 71 … ≈ 80`, joined to `closes16_mono` above, would turn `86` into a floor statement like `t16_window_ceiling_71`.
3. **Three-circuit windows.** `overlap_game_tight` says pairwise windows are exhausted at `δ(δ − (δ − 1)/μ)`. A window coupling three consecutive circuits is the only way left to lower the rate at fixed `μ`.
4. **Target B.** Re-balance T15's parameters (`ρ`, `L`, `K₀`) against the radius condition now that non-degeneracy is no longer dominant; a combined theorem that falls back to T15's threshold above the level cap would remove the cap from the statement.
5. **Register the module** in `Collatz.lean` (maintainer step, see header).
