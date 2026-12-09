# Wave 14D (Red-Team Wave 14): CRT Gap Filter Reach, Automaticity Audit, T14 Ceilings & the Three-Log Wall

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it. No Wave 14 theorem was found unsound; the findings are about reach, circularity and vacuous gain.
- **Lean module:** [`Collatz/Wave14/Wave14RedTeam.lean`](../../Collatz/Wave14/Wave14RedTeam.lean) — **68 public theorems**, 14 private lemmas, 8 small defs (2,070 lines). `lake env lean` exit 0 in **17.0 s** wall, peak RSS **7.63 GiB** (import mapping), zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, no `import Mathlib` (six targeted imports). All 68 EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`. There are no large numeric certificate defs.
- **Exact script:** [`scripts/wave14_14d.py`](../../scripts/wave14_14d.py) — exit 0, **1,256,449 exact integer/rational checks** in 9.6 s, peak RSS 28 MiB, standard library only.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three owned files were written. `lake build` was never run.

## Headline findings
1. **14H's quotient-gap filter is blind on the whole convergent-close corridor.** `F(σw) < crtMinQ·D` can only fire when `3^(K−k₀) < 5·D`. For every `N` there is a primitive word with at least `N` circuits that passes at every rotation, has `F(σw)/D > 4563410945` at every rotation, and has `D ≡ 1 (mod p)` for all of `5, 7, 11, 13, 17, 19, 23` (`crt_gap_filter_failure_census_primes`).
2. **14H's full open-interval CRT filter is exactly the test `D ∤ F`** (`valley_mod_gap_iff_not_dvd`). The lattice adds no exclusion beyond exact non-divisibility.
3. **`conjecture_iff_kAutomatic_unconditional` is correctly stated but circular as a route.** It is about the frozen statement, but an automaton for `Basin(1)` exists iff it is the positivity indicator (`kAutomatic_iff_trivial_indicator`), and the same equivalence holds inside `3n+5`, `3n+11`, `3n+13`, which do not coalesce (`scaled_root_basin_automatic_iff`).
4. **T14's `6.8` moving shift closes zero additional circuits at `2^71` and `2^100`**, and one *fewer* than T13 at `2^36, 2^44, 2^61, 2^84, 2^99`. Its first gain is at `2^163`.
5. **The three-log route cannot beat the pair wall even with `ThreeLogZeroEstimate` proved.** Its bound decays like `d^(−κ)` with `κ = R₂·L ≥ 405` at Collatz scale (`k ≥ 100`); a gain needs `κ < 11.1`.

---

## Strike 1 — The CRT quotient-gap filter (14H) and two perturbations (14A)

**Reach of the inequality.**
- `crt_filter_reach`: if `F(c₀::rest) < crtMinQ·D` then `3^(K−k₀) < 5·D`. `crt_corridor_pass` is the contrapositive: `5·D ≤ 3^(K−k₀)` makes the filter silent for every last fall.
- `valley_mod_gap_iff_not_dvd`: for a valid positive-sign word, the hypothesis of `no_cycle_of_valley_mod_gap` (below `crtMinQ`, or strictly inside an open CRT interval) holds **iff** `D ∤ F(w)`.
- Script, all 65,622 positive-sign words with `m ≤ 4`, `k, l ≤ 4`: both statements hold; the only words with `D | F` are the four trivial powers `(1,1)^m`. The 99.97% census lives where `D` is comparable to `3^K`.

**The flat family** (`Strip`, `Flat`, `Primitive`): words over `{(1,1), (2,1)}` whose prefixes stay in `8/9 < 2^S/3^K ≤ 4/3`.
| Property | Lean |
|---|---|
| A flat word exists at every strip signature | `flat_exists` |
| Positive-sign flat words are primitive | `flat_primitive` |
| `8·m·D ≤ 9·F(σw)` at **every** rotation | `flat_rotation_quotient` (via `fallSum_ge_of_prefix_ratio`, `flat_rotation_prefix`) |
| `F(σw) ≥ crtMinQ·D` at every rotation once `m ≥ 23` | `flat_passes_crt_min` |
| `F(σw) > 4563410945·D` at every rotation once `m ≥ 5133837314` | `flat_exceeds_raw_floor` |

**Small-prime evasion.** `cutDen_mod_prime_eq_one`: on signatures `K = 1 + L·i`, `S = 2 + L·j`, every prime `p ≥ 5` with `(p−1) | L` has `D ≡ 1 (mod p)`. `strip_congruence_points` (Kronecker density, from the Cobham module) puts such signatures arbitrarily close to the line: for every `C`, `3^K < 2^S < (1 + 1/C)·3^K`.

**Headline** `crt_gap_filter_systematic_failure (L C N)`: a primitive valid word with `≥ N` circuits, positive sign, `C·D < 3^K`, `D ≡ 1 (mod p)` for every prime `p ≥ 5` with `(p−1) | L`, and at every rotation `F > 4563410945·D`, no such `p` divides `D`, and `F ≥ crtMinQ·D` for every last fall. `crt_gap_filter_failure_census_primes` is the case `L = 7920`.

Script evidence (exact):
- All 11,700 strip points with `K ≤ 20000` carry a flat word. All 250 positive-sign strip signatures with `K ≤ 600` were checked at every rotation; observed `min F/(m·D) = 1.2426` against the proved `8/9`.
- Congruence signatures checked at every rotation, with `D ≡ 1` for the listed primes:

| `L` | primes with `(p−1) \| L` | `(K, S)` | circuits | `3^K/D ≥` |
|---|---|---|---|---|
| 4 | 5 | (97, 154) | 57 | 5 |
| 12 | 5, 7, 13 | (781, 1238) | 457 | 9 |
| 60 | 5, 7, 11, 13, 31, 61 | (6361, 10082) | 3721 | 26 |

- `L = 7920` covers 23 primes below `10^4` (5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 61, 67, 73, 89, 181, …, 1321). Its first strip point, located with an exact rational bracket of `log₂ 3`, is `K = 128,826,721`, `S = 204,185,522`.

**Two perturbations.**
- `defectZ w = F − 2·D` is a cocycle (`defectZ_append`) that vanishes on trivial blocks (`defectZ_ones`); `two_perturbation_defect` is the closed form `4^a·(3^(b+k₂)·δ₁ + 2^(k₁+l₁)·4^b·δ₂)`; `cycle_defect`: on a closed path `D·(x − 1) = defectZ w`.
- `two_perturbation_sign_dichotomy_breaks`: in `(1,1)(1,2)(1,1)^b(3,1)` the perturbations have defects `−4` and `+30`, the word has positive sign, and the defect is positive at the start and both perturbation cuts, for every `b`. The trap `D < F < 2D` of `single_perturbation_no_cycle` never fires.
- What survives: `block_start_defect_ge` — a nontrivial cycle on `(1,1)^n ++ v` has `4^n | x − 1` and `D ≤ defectZ v`. This is a size constraint, not a sign constraint.
- Script: in the box `a, b ≤ 24`, `k, l ≤ 6` there are 806,776 positive-sign two-perturbation words and none has `D | F`. The same search on negative-sign words recovers the cycles through `−5`, `−17`, `−41`.

**Limits.**
- The flat words are not cycles and no 14H theorem is contradicted. What fails is coverage: on this family the inequality and the small-prime obstructions say nothing, and what remains is the divisibility test itself.
- The `4563410945` clause needs `m ≥ 5,133,837,314`; such words exist by the Lean theorem but were not materialised. The `L = 7920` word was located, not built.
- A general `two_perturbation_no_cycle` is **not** formalised. Only the broken mechanism, the surviving constraint and the finite box are.

## Strike 2 — Automaticity (14G, Cobham) and backward-tree invariants (14B)

**Audit of the equivalence.**
- `collatzInd_eq_true_iff`, `conjecture_iff_collatzInd`: `collatzInd n = true ↔ 0 < n ∧ ∃ k, Collatz.iter k n = 1`, and `Collatz.Conjecture ↔ ∀ n > 0, collatzInd n = true`. No definition mismatch.
- `isKAutomatic_one`, `isKAutomatic_zero`: every sequence is `1`- and `0`-automatic, so the hypothesis `2 ≤ k` is needed and present. Not vacuous.
- `kAutomatic_iff_trivial_indicator`: for `k ≥ 2`, `IsKAutomatic k collatzInd ↔ collatzInd = (0 < ·)`. The equivalence reformulates the conjecture; it offers no automaton to search for other than the trivial one.

**Barrier on progressions.**
| Classifier | Cannot separate | Where | Lean |
|---|---|---|---|
| ultimately periodic | `5`-basin / `17`-basin of `3n−1` | every class `c mod M`, above any bound | `periodic_classifier_cannot_separate_minus` |
| ultimately periodic | counterexample / `Basin(1)` | same | `periodic_classifier_cannot_separate_counterexample` |
| `k`-automatic, `g(p·n) = g(n)`, `p, k` independent | `5`-basin / `17`-basin | multiples of any `M₀` | `symmetric_classifier_cannot_separate_minus` |
| same | counterexample / `Basin(1)` | multiples of any `M₀` | `symmetric_classifier_cannot_separate_counterexample` |

- `minus_basin_separator_not_automatic`: a doubling-invariant Boolean function that is `true` on the `5`-basin and `false` on the `17`-basin is not `k`-automatic for any `k` independent of `2`. So the `5`-basin indicator of `3n−1` is not `k`-automatic for any `k ≥ 2` that is not a power of two. Unconditional.
- `collatzInd_multiples_automatic_iff`: for `k ≥ 2` not a power of two and any `M₀ > 0`, `n ↦ collatzInd (M₀·n)` is `k`-automatic iff the conjecture holds.
- Supporting: `counterexample_meets_every_progression`, `ultimatelyPeriodic_congr`, `symmetric_classifier_const_on_multiples`.

**`3n + d`, `d ∈ {5, 11, 13}`.**
- `scaled_root_tree_iff`: `(stepD d)^[j] n = d ↔ ∃ m, n = d·m ∧ step^[j] m = 1`, at every depth `j`, for every odd `d` prime to 3.
- `scaled_root_basin_automatic_iff`: `IsKAutomatic k (rootInd d) ↔ Collatz.Conjecture` for every `k ≥ 2`. `scaled_root_not_coalescing`: `1 ∉ basinD d d` for `d > 1`.
- `three_n_plus_d_instances`: for `d = 5, 11, 13`, a cycle through `1` (lengths 4, 8, 5) disjoint from the root basin, the scaled root tree, the automaticity equivalence, and `HasPositivityBlock d`.
- `positivity_block_is_label_dependent`: the root `1` of `3n+d` has a positivity block, the root `d` of the same map has none. The invariant of `pos_odd_no_positivity_block_iff` records which label was chosen as root, not whether the map coalesces.
- `root_family_spectral_gap` (14B) is a depth-one fact about `d = 2^k₀ − 3`: whether the first child `2^k₀ + 1` of the root is divisible by 3. It puts `d = 1` (`k₀ = 2`) and `d = 13` (`k₀ = 4`) in the same "live first child" class, and `3n+13` has two disjoint basins (`three_n_plus_d_instances`). `d = 5` (`k₀ = 3`) is in the other class and also does not coalesce. The dichotomy does not track coalescence.
- `finite_depth_root_tree_blind (D B)`: a map that equals the frozen map off one point `c > max(B, 2^71)`, has the same depth-`D` backward tree of `1`, and fixes `c`. Every invariant computed from a finite-depth root tree (branching, dead leaves, first live child) takes the same value on a map that does not coalesce.

**Limits.**
- "No finite automaton separates the two basins on a progression" is proved only for periodic classifiers and for automatic classifiers with one dilation symmetry independent of the base. For base `2^a`, and for automatic classifiers with no symmetry, it is open here: the question is the automaticity of the basin itself.
- The automatic-classifier results are on homogeneous progressions `M₀·ℕ`; arbitrary `c mod M` is proved only for periodic classifiers.
- `finite_depth_root_tree_blind` grafts a fixed point by hand. It shows the invariants are local; it does not show that a `3n+d`-type map realises the graft.

## Strike 3 — What the `6.8` shift buys, and the three-log wall

**Exact chain ceilings** (window `1/(82K)`, budget inside `10^105`; `closesLin14`, `budgetLe14` with soundness `closesLin14_sound`, `budgetLe14_sound`, `t14_window_chain`, `t14_window_excludes_shell`).
| Floor | T13 `41·m·h·(√2.4286)^m` | T14 `44·m·h·(√2.4261)^m` | Lean |
|---|---|---|---|
| `2^36` | 17 | **16** | `t14_first_gain_and_loss` |
| `2^44`, `2^61`, `2^84`, `2^99` | 27, 50, 83, 105 | **26, 49, 82, 104** | `t14_loss_floors` |
| `2^71` | 64 | 64 | `t14_exact_ceilings` |
| `2^100` | 106 | 106 | `t14_exact_ceilings` |
| `2^163` | 200 | **201** | `t14_first_gain_and_loss` |
| `2^364` | 508 | 509 | script |

- `t14_no_gain_below_163`: for every floor exponent `F ≤ 162` and every `m ≤ 260`, whatever the T14 chain closes the T13 chain closes too.
- The losses come from the prefactor `44` against `41`. With prefactor `41` and base `2.4261` the counts at `2^71` and `2^100` are still 64 and 106 (script).
- Per-circuit base `1.55840 → 1.55759`. To close **one** more circuit at `2^71` the chain needs pair factor `≤ 2.3958`; to reach 14A's 72 it needs `≤ 2.1883`; to pass 116 it needs `≤ 1.5925`. T13 → T14 moved it by `0.0025`.
- Raising the floor is worth about 1.44 circuits per bit between `2^71` and `2^100`.

**The three-log wall** (hypotheses copied from `three_log_collatz_of_zero_estimate`).
- `schwarzExponent₂_le`: `schwarzExponent₂ n W ≤ n·min(W, ⌊√(2n)⌋)`.
- `three_log_budget_shape`: the budget forces `q^min(W, ⌊√(2N)⌋)·Rad^(K₁+K₂)·exp(L·log 3·Rad/m)·d^(R₂L) < 1`, `N = K₁K₂L`.
- `three_log_bound_height_exponent`: hence `q^W·d^(R₂L) < 1`. The delivered bound `q^W·m/(2LR₃)` is below `m·d^(−R₂L)/(2LR₃)`. The height exponent is `κ = R₂·L`.
- `zeroEstimate_column_count`: `ThreeLogZeroEstimate` forces `K₁K₂L ≤ (R₁+1)(R₂+1)(R₃+1)`.
- `three_log_height_exponent_wall`: with `m ≤ 2k`, `L ≥ 3`, `R₂ ≥ 5`, `κ ≥ 15`.
- `three_log_height_exponent_wall_large`: with `k ≥ 100`, **`κ ≥ 405`**. If `q ≥ 1/k`, the factor `Rad^(K₁+K₂)` forces `L ≥ 9` and `R₂ ≥ 45`; if `q < 1/k`, the exponential factor forces `R₂ ≥ 171`.
- `three_log_R₃_pos`: the side condition `R₃ ≥ 1` is automatic (with `R₃ = 0` T14's own conclusion reads `q^W·m < 0`).
- `three_log_no_gain_over_pair_wall`: combined with 14A's `matveev_shape_no_gain`, the two-circuit factor is at least `2.4286`. Script: break-even is `κ ∈ (11.10, 11.11)`; at `κ = 15` the factor is already `≥ 2.4503`.

**Limits.**
- The wall is for the theorem as stated: monomial basis, the factor `(d^R₂)^(L·N)`, the radius condition `R₁m + R₃k ≤ q·Rad`. A differently built auxiliary function is not covered.
- `m ≤ 2k` and `k ≥ 100` are extra hypotheses; both hold for the exponent pair of any nontrivial cycle.
- `15` and `405` are lower bounds from a loose column estimate. A box search over the same constraints gives `κ ≥ 18` in the general case; the true minimum is not determined.
- Whether the hypothesis set of `three_log_collatz_of_zero_estimate` is satisfiable at Collatz scale was not checked.

---

## Wave 15 Elimination Filter

**Dead (do not fund).**
| Route | Killed by |
|---|---|
| Scaling the CRT quotient-gap census as a cycle filter | `crt_filter_reach`, `valley_mod_gap_iff_not_dvd`, `crt_gap_filter_systematic_failure` |
| Small-prime obstructions (`p` divides `D` but not `F`) as a uniform filter | `cutDen_mod_prime_eq_one`, `crt_gap_filter_failure_census_primes` |
| Sign-of-defect arguments beyond one perturbation | `two_perturbation_sign_dichotomy_breaks` |
| Searching for an automaton, or any Cobham-style route to coalescence | `kAutomatic_iff_trivial_indicator`, `scaled_root_basin_automatic_iff` |
| Finite-depth backward-tree invariants as a coalescence criterion | `finite_depth_root_tree_blind`, `positivity_block_is_label_dependent` |
| More decimals on the moving shift at floors `2^71`–`2^162` | `t14_exact_ceilings`, `t14_no_gain_below_163`, `t14_loss_floors` |
| Proving `ThreeLogZeroEstimate` to feed `three_log_collatz_of_zero_estimate` | `three_log_height_exponent_wall_large`, `three_log_no_gain_over_pair_wall` |

**Alive.**
- **Size constraints at trivial blocks.** `block_start_defect_ge` gives `4^n | x − 1` and `D ≤ defectZ v` with no sign assumption. Combined with `t13_sharp_valley_test` this should bound the longest trivial block of any cycle in terms of the remaining circuits.
- **Raising the floor.** About 1.44 circuits per bit, against zero from T14 below `2^163`.
- **Base-two automaticity of the `3n−1` basins.** Not excluded here; of independent interest, not on a path to the conjecture.

**Acceptance tests for any Wave 15 proposal.**
1. *Corridor test.* A new cycle filter must exclude a word of the family in `crt_gap_filter_systematic_failure` by something other than computing `F mod D`. If it is silent there, it is census noise.
2. *Coalescence test.* A new structural invariant must take different values on the root `d` of `3n+d` (`d = 5, 11, 13`) and on the root `1` of `3n+1`. By `scaled_root_tree_iff` no function of the root tree does.
3. *Graft test.* A criterion that reads finitely many levels of the backward tree of `1` must fail on `finite_depth_root_tree_blind`.
4. *Pair-factor test.* A new linear-forms input must be stated as a pair factor and compared with `2.3958` (one more circuit at `2^71`) and `2.1883` (14A's 72). A height exponent `κ ≥ 11.11` is an automatic reject.

**Highest-leverage next attacks.**
1. Formalise the multi-perturbation exclusion through `block_start_defect_ge`: no cycle on words with `r` nontrivial circuits once the longest trivial block exceeds an explicit function of `r`. The two-perturbation box (806,776 words, no cycle) is the test case.
2. Attack the corridor directly: a structural statement about flat words at strip signatures, which is where every Wave 14 combinatorial filter is silent and where only the linear-forms window applies.
3. If the linear-forms line continues, target the window constant and budget jointly for a pair factor below `2.3958`; anything short of that closes no circuit at the Bařina floor.
