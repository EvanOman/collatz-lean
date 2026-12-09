# Wave 13D (Red-Team Wave 13): Valley Spread & T13 Ceilings, Sign-Blind Word Collapse, Vacuous Switch Counts

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it.
- **Lean module:** [`Collatz/Wave13/Wave13RedTeam.lean`](../../Collatz/Wave13/Wave13RedTeam.lean) — **89 public theorems** (1,830 lines). `lake env lean` exit 0 in **12.1 s** wall, peak RSS **7.22 GiB** (import mapping), zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, no `import Mathlib`. All 89 EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact script:** [`scripts/wave13_13d.py`](../../scripts/wave13_13d.py) — exit 0, **331,080 exact integer checks** in 12.4 s, peak RSS 17 MB.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three owned files were written.

## Headline findings
1. **`switch_count_lower_bound` (13E) is vacuous.** Its conclusion is strictly weaker than the third clause of `window_rigidity`, which already holds under the same hypotheses. It never forces `r·B ≥ 2`. The same goes for the switch clause of `barina_n27_switch_rigidity`.
2. **T13's window closes 64 circuits at `2^71`, not 82** — fewer than the 71 that 13A already excludes with no floor. The 82 in `window_closes_at_two_pow_71` uses 12A's base `1.54812` with no prefactor; with T13's own proved budget (`41·m·h·(√2.4286)^m`) the exact ceiling is 64.
3. **`every_word_reaches_one_above` (13B) holds verbatim for `3n−1` and `3n+5`, and for any target.** Every finite parity word of `3n−1` has positive followers ending in each of the three cycles. On `3n+1` itself every word is compatible with landing on any `c` prime to 3.
4. **The square-window hypothesis of `no_cycle_in_square_window` (13A) does not follow from cycle structure.** A primitive 48-circuit integer cycle of `3n+439` and explicit rational cycles violate it; for rational two-circuit cycles `max ≤ min^C` fails for every `C`.

---

## Strike 1 — Valley spread and the exact T13 ceilings

**How far valleys can spread (all `d`).**
- Upper bound: `dfits_exponent`, `dpath_valley_exponent` — one circuit gives `(2^fall·y + d)^5 ≤ (x + d)^8`, so `m` circuits give `(z + d)^(5^m) ≤ (x + d)^(8^m)`. This is the exponential budget of Wave 12D, nothing better.
- Sharpness: `mersenne_circuit_saturates` — on the frozen map, `2^k − 1 → (3^k − 1)/2` for odd `k` attains exponent `log₂ 3` exactly.
- Lower bound: `dpath_drift_le` — `3^K (x + d) ≤ 2^S (z + d)` on every arc. Hence `window_forces_flat_arcs`: a valley window `[N, 2^T)` forces `3^K·N ≤ 2^(S+T)` on **every arc**. The square window is a flatness condition on the parity word (every arc drift `≤ 2^(50e)`).

**Witnesses outside the window.**
| Witness | Circuits | Least valley | Greatest valley | Lean |
|---|---|---|---|---|
| `3n+439`, primitive integer cycle, `(K,S) = (126,200)` | 48 | `4513 > 10·439` | `48,355,007 > 4513²` | `plus439_escapes_square_window` |
| `3n+13`, in units of `d` | 5 | `131/13 ≈ 10.08` | `1393/13 ≈ 107.2 > 10.08²` | `plus13_escapes_rational_square_window` |
| word `1^40 0 1 0^23`, `D = 2^65 − 3^41`, primitive | 2 | `86 ≤ x/D < 87` | `y/D ≥ (x/D)^4` | `square_window_escape_41_65` |
| word `1^305 0 1 0^178`, `D = 2^485 − 3^306` | 2 | `977 ≤ x/D < 978` | `y/D ≥ (x/D)^18` | `square_window_escape_306_485` |
| family, every `C` | 2 | `2 ≤ x/D ≤ 8` | `y/D ≥ (x/D)^(C+1)` | `rational_no_polynomial_ceiling` |

- `two_circuit_rational_cycle` gives the closed form: every signature `(k₁,1),(k₂,l)` with `3^(k₁+k₂) < 2^(k₁+k₂+l+1)` is a cycle of `3n + D` at explicit valleys.
- Census (script, `d < 1000`): 1,149 multi-circuit primitive cycles; 44 lie outside the rational square window with floor `≥ 2d`; exactly one (`d = 439`) lies outside the integer one.
- **Scope.** These do not contradict `no_cycle_in_square_window`: the rational cycles have huge `D`, and the `3n+439` cycle sits at floor `4513`, far below the theorem's `2^150`. They show that the 13A machinery (cycle identity, valuation locking, cut congruences — all valid for every `d`) cannot supply the ceiling. A polynomial ceiling `max ≤ min^C` would give `K ≤ m·C·log₂ X`, i.e. base `B = 1` in the 12D wall, so proving it is at least as hard as breaking that wall.

**Exact ceilings of the T13 chain** (`1/(82K)` ∘ `M^7` budget; `closesLin`, `budgetLe`, `closesPow9` are decidable forms, with `closesLin_sound`, `t13_window_excludes_shell`, `t13_window_ceiling_71` proving the chain really excludes what the predicate says).
| Floor | `1/(82K)` window | `1/(12000K)` window | Exponent-nine bound | Budget inside `10^105` up to |
|---|---|---|---|---|
| `2^71` | **64** (fails at 65) | 53 | 0 | `m = 512` |
| `2^100` | **106** (fails at 107) | 95 | 0 | `m = 512` |
| `2^364` | 508 | — | — | `m = 509` (cutoff not binding) |
| `2^365` | would close 510, **budget exceeds `10^105`** | 499 | 32 | `m = 509` |
| `2^11655` | — | would close 18114, **budget exceeds `10^3500`** | **1974** | `m = 18113` |

- Lean: `t13_exact_ceilings`, `t13_cutoff_slack`, `t13_cutoff_crossover`, `t13_large_cutoff_crossover`, `t13_power_bound_ceilings`.
- The `10^105` cutoff is irrelevant below floor `2^365`. The real jump back to the power bound happens at `2^11655`, where the closable count drops by a factor of about nine.
- For comparison at `2^71`: T13 chain 64; 13A unconditional 71; 13A conditional 114.

## Strike 2 — Word collapse is sign-blind, `d`-blind and target-blind

- **General theorem** `every_word_hits_target`: for every `d` prime to 6 (either sign), every `c` prime to 3, every word `w` and every bound `M`, some `n₀ ≥ M`, `n₀ > 0` follows `w` under `3n+d`, sits on `c·2^N` after `|w|` steps, and reaches `c`. Built on `shadowZ` (shadow tracking for all `d`) and `exists_scaled_two_pow_cong`.
- **`3n−1`:** `every_word_hits_cycle_minus` — for every `w`, three positive followers of the same `w` reach `1`, `5`, `17` respectively and provably never reach the other two. `no_prefix_classifier_minus` — no function of a finite parity prefix names the basin.
- **`3n+5`:** `every_word_hits_cycle_plus5` (cycles through `1`, `19`, `23`). **`3n+1`:** `every_word_hits_target_plus` — the word that "reaches 1" equally reaches any `c` prime to 3.
- **Size of a collapsing realizer:** `all_odd_collapse_lower` — a follower of `1^L` that sits on `2^N` has `N ≥ 3^(L−1)` and more than `L + 3^(L−1) − L·log₂3` bits. `all_odd_collapse_attained` — `N = 3^(L−1)` is attained, so 13B's bound `N ≤ 2·3^(K−1)` is sharp up to the factor two. `all_odd_collapse_lower_minus` — `2·3^(L−1)` for `3n−1`.
- **Terras–Everett:** `oddCountZ_minus_eq` — odd-step counts of `n` under `3n−1` equal those of `2^B − n` under `3n+1`. So `card_oddCountZ_minus_eq` (binomial law) and `card_coefficientSurvivorsMinus` (equal counts at every `B`). `terras_survivors_minus_exp_decay` — the true survivors of `3n−1` obey the stronger `0.96891^B`. `minus_cycle_survivors` — yet `5` and `17` survive every horizon.

## Strike 3 — Switch counts

- **Vacuity:** `switch_count_lower_bound_vacuous` — under 13E's exact hypotheses, `D·2^κ < 2^ℓ·3^κ ≤ r·B·2^ℓ·3^κ`. `switch_count_bound_of_window` proves the 13E conclusion strictly for all `r, B ≥ 1` with no switch path. `barina_n27_switch_clause_vacuous` does the same at the Bařina signature. Script: all 45,291 colliding pairs with `S ≤ 11` satisfy it with `r·B = 1` (largest ratio 0.4913). What survives of 13E Pillar 2 is `window_rigidity` and `window_span_lower`.
- **The bound that binds:** `weighted_switch_bound` — `D ≤ Σ 2^|p|·3^(k_t)·|commutator|` over the switches (`WSwitchPath`). 13E's bound replaces every weight by its maximum, which is the whole numerator range.
- **Collisions at `r = 2`, `B = 1`, every scale:** `unit_switch_collision` — for every word `mid`, `(10·mid)²` and `(01·mid)²` are distinct, two adjacent transpositions apart, and both divisible by `M = 2^x + 3^y`. `unit_switch_weight` — their weighted sum is exactly `3^k(mid)·M`, so the weighted bound is attained up to a unit.
- **Exact threshold for the non-local double switch:** `half_period_double_switch` — switching a block at two sites a half-period `(s,k)` apart moves the numerator by a multiple of `2^s + 3^k`, for every word. `half_period_collision_iff` — it collides modulo the full `D = 2^(2s) − 3^(2k)` **iff** `2^s − 3^k` divides the commutator of one block. A collision at `(2s, 2k)` is a divisibility at `(s, k)`.

---

## Wave 14 Elimination Filter

**Countermodel test.** Before spending a wave on a mechanism, check its hypotheses on these five kernel-verified objects. If they all hold there, the mechanism cannot prove the conjecture.
1. `3n−1` with cycles `1`, `5`, `17` (sign).
2. `3n+5` with cycles `1`, `19`, `23`, `187`, `347` (small `d`).
3. `3n+439`, 48 circuits, valleys `4513 … 48,355,007` (integer valley spread).
4. The rational family `famD / famX / famY` (two circuits, arbitrary spread exponent).
5. Squares `(10·mid)²`, `(01·mid)²` modulo `2^x + 3^y` (switch collisions).

| Mechanism | Status after Wave 13 | Kernel evidence |
|---|---|---|
| Finite parity prefixes, word realizers, "every word reaches 1" | **DEAD** — sign-, `d`- and target-blind; realizers need `3^(L−1)` bits | `every_word_hits_target`, `every_word_hits_cycle_minus`, `no_prefix_classifier_minus`, `all_odd_collapse_lower` |
| Terras–Everett survivor counting / exponential decay | **DEAD** — identical counts for `3n−1`, whose survivor set is never empty | `card_coefficientSurvivorsMinus`, `terras_survivors_minus_exp_decay`, `minus_cycle_survivors` |
| Mersenne affine coalescence as a cycle or divergence obstruction | **DEAD** — conjugate to `3n−1` | 13B `affine_pair_sign_blind`, plus the two rows above |
| Switch-count lower bounds (`r ≥ f(D)`) | **DEAD** — vacuous; `r = 2`, `B = 1` collisions at every scale | `switch_count_lower_bound_vacuous`, `unit_switch_collision` |
| Polynomial valley ceiling / square window, as something to derive from cycle identities and cut congruences | **DEAD as a derivation** — fails on `3n+439` and on rational cycles for every exponent | `plus439_escapes_square_window`, `rational_no_polynomial_ceiling`, `window_forces_flat_arcs` |
| T13 window `1/(82K)` + `M^7` at a fixed floor | **FINITE CEILING, already dominated** — 64 at `2^71`, 106 at `2^100` | `t13_exact_ceilings`, `t13_window_ceiling_71`, `t13_cutoff_crossover` |
| Better two-log exponents or wider CF windows alone | **FINITE CEILING** — base `1.5584` per circuit fixes the count; cutoffs bind only at `2^365` and `2^11655` | `t13_large_cutoff_crossover`, 12D `circuit_ceiling_finite` |
| Earlier seals (ergodic/Tao, residue filters, Ideal Waring at `m ≥ 2`, balanced-block `Q_g`, shadow chaining) | **DEAD** | Wave 12 filter |

**What survives.**
1. **13A's pair-ceiling rows** (`seventy_one_circuit_exclusion`). The only method that currently raises the unconditional circuit count. It is a finite computation per circuit, not a route to all `m`.
2. **The exact cut divisibility** `2^S − 3^K ∣ d·F(w)` with `order_matters` (13A). It is the one statement that separates `d = 1` from every countermodel above, because it is an equivalence. Using it needs a lower bound on `F(w) mod (2^S − 3^K)`, which is open.
3. **A per-circuit budget below exponential.** Every finite ceiling above comes from `K ≤ B^m log₂ X` with `B > 1`. T13's base `1.5584` comes from a two-circuit `S`-unit gap; this is my reading, not a theorem: pairwise gaps cannot push the base to 1, because full and tiny rises can alternate, so a sub-exponential budget needs an effective inequality coupling three or more circuits at once.
4. **Weighted switch rigidity and half-period descent** (`weighted_switch_bound`, `half_period_collision_iff`, 13E `window_span_lower`). These are exact, but so far they only constrain non-primitive words.

**Sharp requirement for Wave 14.** A viable argument must use, at the same time, integrality at `d = 1`, the sign of `2^S − 3^K`, and a coupling across at least three circuits. Arguments that use only one or two of these are covered by the table.
