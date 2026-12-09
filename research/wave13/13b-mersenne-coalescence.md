# Wave 13B: Mersenne-Core Affine Coalescence, the Post-Escape Crash Law, and General Word Collapse

## Status

- **Counterexample found: NO.** Nothing here proves or refutes `Collatz.Conjecture`.
- **Lean** (`Collatz/Wave13/MersenneCoalescenceAndCarryRenewal.lean`): 91 public theorems, 1303 lines. `lake env lean` exits 0 in 14.8 s wall with peak RSS 2.59 GB; zero errors, zero warnings; no `sorry`, `admit`, custom `axiom`, `native_decide` or `import Mathlib`. The kernel computations use `decide +kernel`, which adds no axiom. The 91 `#print axioms` lines show only subsets of `[propext, Classical.choice, Quot.sound]` (44 use all three, 40 use `[propext, Quot.sound]`, 5 use `[propext]`, 2 use none).
- **Imports:** `Collatz.Statement`, `Collatz.Theory.ValuationsAndOrders`, and seven Mathlib leaf modules. The file does not import Wave 12F or Wave 10A (their Mathlib closure costs 7 GB). The shortcut map `T` is re-declared locally with the same body as Wave 10A's `T1`, and `T_iterate_eq_iter` is the bridge to the frozen `Collatz.iter`. No theorem here identifies `T` with `T1`; that is a one-line `rfl` for any file that imports both.
- **Script** (`scripts/wave13_13b.py`): exact `int`/`Fraction` arithmetic; full run 82 s, peak RSS 202 MB, ends with `OK`; `--quick` 4 s. Floats appear only in one display line (local decay exponents).
- **Frozen target:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

## Headline answers

**Why do 953 Mersenne cores collapse to 41 clusters?** Because consecutive escape values satisfy `y = 3x + 2`, and whether such a pair merges within `s` steps is decided by `x mod 2^s` alone. The script reproduces 41 and splits it into three layers:

1. Every odd `L` merges with `L + 1` two steps after escape (Lean `mersenne_merge_odd`): 953 cores become 477 odd-even blocks.
2. 359 of the 476 even `L` merge with `L + 1` before the `2^71` floor: 118 runs of consecutive `L`.
3. Non-adjacent merges `(L, L + j)`, `j ≥ 3`, glue 77 more runs: 41 clusters. The clusters are not runs of consecutive `L`.

A prediction test confirms the mechanism is the affine relation and not anything special about `2^L - 1`: cores `2^L m - 1` with one fixed odd 16-bit `m` for all `L` (which keep `y = 3x + 2`) give 43, 44 and 47 clusters for three values of `m`; a fresh random `m` per `L` (12F's control) gives 949 clusters of 953. Random affine pairs `(x, 3x + 2)` of the same sizes merge above the floor in 404 of 476 trials; independent random pairs in 0 of 476.

**Is the merge rate size-independent? Yes, exactly, but it is slow.** The proportion of `x < 2^s M` in a merging class is `mergeCount s / 2^s` for every `M` (Lean `merge_density_exact`): `1/4, 3/8, 7/16, 15/32, 31/64, 63/128, 128/256, 260/512, 527/1024` for `s = 2..10` (Lean `mergeCount_table`), and `0.5738` at `s = 29` (script, exact). The unmerged fraction then decays roughly like `s^(-1/2)`: `0.367, 0.200, 0.081, 0.057` at `s = 100, 1000, 10^4, 2·10^4` (4000 Monte Carlo trials), with local exponent rising from 0.11 to 0.50.

**The prompt's even-`L` families do not exist.** There is no merge family for `L ≡ 2 (mod 4)`, `L ≡ 4 (mod 8)` or `L ≡ 0 (mod 8)`. Modulo 2, 4, 8, 16 and 32 exactly the odd exponents are certified (Lean `mersenne_certified_table`). The first even family is `L ≡ 30 (mod 64)`, merging 8 steps after escape. What holds for every even `L` is an exact affine relation, not a merge (Lean `mersenne_even_post_crash_relation`): when `2^L - 1` finishes its crash on the odd number `u`, its neighbour sits at `3^(v/2+1) u + (2 - v mod 2)` with `v = 2 + v₂(L)`. That is `9u + 1` for `L ≡ 2 (mod 4)`, `27u + 2` for `L ≡ 4 (mod 8)`, `27u + 1` for `L ≡ 8 (mod 16)`. The crash itself pushes the pair to affine height at least 9, and a merge needs height 1.

**Sign-blind or sign-sensitive?** The automaton is sign-blind and multiplier-sensitive.

- `3n - 1`: class `r` merges for `(x, 3x + 2)` under `3n + 1` iff class `-r` merges for `(x, 3x - 2)` under `3n - 1` (Lean `affine_pair_sign_blind`; script: identical counts for `s ≤ 14`). Its cores `2^L + 1` collapse the same way, 953 to 37 clusters, with the parities swapped: even `L` always merge at step 2. The crash law is sign-sensitive: `v₂(3^L + 1) ≤ 2`, so `3n - 1` has no long crash.
- `5n + 1`: no coalescence. `(x, 5x + 1)` merges with probability `1/2` at step 1 and `0.5012` by step 22 (exact), and the tail stays at `0.504` out to 3000 steps. For the shadow pair `(x, 25x + 8)`, 2 of 180 core pairs merge within 2000 steps. Coalescence needs the contraction of `3n ± 1`, not its sign.

## Pillar 1: the affine-pair automaton (script) and its Lean core

**Automaton.** A pair of orbits is tracked by the relation `c·y = a·x + b` with `a, c` coprime powers of 3. One synchronized step with parity bit `e_x` of `x` forces `e_y = e_x XOR (b mod 2)` and gives

`c 3^(e_x) · y' = a 3^(e_y) · x' + (b 3^(e_x+e_y) - a e_x 3^(e_y) + c e_y 3^(e_x)) / 2`,

reduced by the common power of 3. The merged state is `(1, 0, 1)`. From `(3, 2, 1)`: bit 1 stays, bit 0 goes to `(3, 1, 1)`; from `(3, 1, 1)`: bit 1 merges, bit 0 goes to `(9, 2, 1)`. All merges pass through `y = 3x + 1` with `x` odd or its mirror. The script checks the relation along true orbits (five pair types, three maps) and checks the exact state distribution against brute force over all residues for `s ≤ 18`.

| Theorem | Statement |
|---|---|
| `shadow_tracking`, `oddCount_shadow`, `shadow_parity` | `T^t (r + 2^t m) = T^t r + 3^K(t,r) m`; `K` and the first `t` parities depend only on `r` |
| `affine_pair_coalescence` | if `T^s r = T^s (a r + b)` and `3^K(r) = a 3^K(a r + b)`, every `x ≡ r (mod 2^s)` satisfies `T^s x = T^s (a x + b)` |
| `affine_pair_merge_rigid` | if `3^K(r) ≠ a 3^K(a r + b)`, at most one `x ≡ r (mod 2^s)` merges at step `s` |
| `ClassMerge`, `ClassMerge.merges`, `classMerge_add`, `classMerge_mono` | the merging classes of `(x, 3x + 2)`: periodic mod `2^s`, monotone in `s` |
| `merge_density_exact`, `mergeCount_table` | exactly `mergeCount s · M` of the `x < 2^s M` lie in merging classes; values for `s ≤ 10` |
| `first_level_merge` | `x + 1 = 2^k m`, `3^k m ≡ 3 (mod 4)` implies `T^(k+2) x = T^(k+2) (3x + 2)` |
| `mersenne_merge_of_class` | one kernel check on `3^r - 1`, `3^(r+j) - 1` with `s ≤ a + 3` gives `T^(L+s)(2^L - 1) = T^(L+j+s)(2^(L+j) - 1)` for all `L = r + 2^(a+1) q` |
| `mersenne_merge_odd` | odd `L`: both orbits equal `(3^(L+1) - 1)/4` at times `L + 2` and `L + 3` |
| `mersenne_merge_30_mod_64`, `_78_mod_128`, `_110_mod_256`, `_198_mod_256` | the first four even families (merge steps 8, 9, 10, 10) |
| `mersenne_merge_29_mod_64_gap_three` | a multi-step merge: `L ≡ 29 (mod 64)` with `L + 3`, 8 steps after escape |
| `mersenne_merge_of_classMerge`, `classMerge_mersenne_periodic`, `mersenne_certified_density` | certification depends only on `L mod 2^(a+1)`; certified exponents have exact density |
| `mersenne_certified_table` | certified residues mod `2, 4, …, 1024`: `1, 2, 4, 8, 16, 33, 67, 136, 275, 554` |
| `pair_after_crash`, `mersenne_even_post_crash_relation` | the post-crash affine height `3^(v/2+1)` for even `L` |
| `Tz_neg`, `Tz_iterate_neg`, `affine_pair_sign_blind` | `3n - d` is `3n + d` on negated integers; merges correspond exactly |

`first_level_merge` covers one class mod `2^(k+2)` for each `k`, total density `1/2` (the sum is by hand). `mersenne_merge_odd` is its case `k = 0`, `m = 3^L`.

The script lists all primitive families up to modulus `2^15`: 188 families for gap 1 (certified density `0.556`), 219 for gap 3, each verified on true orbits up to `L = 1100`.

**Model check.** Starting the automaton from the post-crash relation and feeding uniform bits predicts 134.1 even `L` unmerged with `L + 1` above the floor; 117 are observed (by `v`: 56.1/49, 39.1/39, 18.2/14, 10.4/8, 5.1/4, 5.0/3). The model is the right order but about 15% high.

## Pillar 2: the exact post-escape crash law (Lean)

| Theorem | Statement |
|---|---|
| `v2_three_pow_sub_one_odd` | `v₂(3^L - 1) = 1` for odd `L` |
| `v2_three_pow_sub_one_even` | `v₂(3^L - 1) = 2 + v₂(L)` for even `L > 0` (Theory T1 `lte_two_sub_of_even`) |
| `mersenne_escape`, `mersenne_shadow` | `T^L (2^L - 1) = 3^L - 1`; `n + 1 = 2^L m` gives `T^L n + 1 = 3^L m` |
| `crash_exact`, `mersenne_crash` | `T^(L+j)(2^L - 1) = (3^L - 1)/2^j` for `j ≤ v`, even for `j < v`, odd at `j = v` |
| `mersenne_crash_odd`, `mersenne_crash_even` | exactly 1 halving (odd `L`), exactly `2 + v₂(L)` halvings (even `L`) |
| `mersenne_odd_double_crash` | odd `L`: one halving, one odd step, then exactly `v₂(L + 1)` halvings, ending on the odd part of `3^(L+1) - 1` |
| `mersenne_even_post_crash_step` | even `L`: `T^(L+v+1)(2^L - 1) = (3^(L+1) + 2^v - 3)/2^(v+1)` |
| `mersenne_two_mod_four_post_crash` | `L ≡ 2 (mod 4)`: `T^(L+3) = (3^L - 1)/8` (odd), `T^(L+4) = (3^(L+1) + 5)/16` |
| `three_pow_two_pow`, `post_crash_residue` | `L = 2^(k+1) l`: `(3^L - 1)/2^(k+3) = l w + 2^(k+3) c`, with `w = (3^(2^(k+1)) - 1)/2^(k+3)` odd |
| `post_crash_mod_eight` | post-crash state is `l (mod 8)` if `L ≡ 2 (mod 4)`, `5l (mod 8)` if `4 ∣ L` (`l` the odd part of `L`) |
| `second_crash_of_mod_eight` | `u ≡ 3 (mod 4)`: next state odd; `u ≡ 1 (mod 8)`: one halving; `u ≡ 5 (mod 8)`: at least two |
| `post_escape_parity_periodic` | the first `a + 3` post-escape parities of `2^L - 1` depend only on `L mod 2^(a+1)` |

Parity/valuation coupling, read off from the last three rows: the second crash of an even `L` is decided by the odd part `l` of `L` modulo 8. For `L ≡ 2 (mod 4)` it has length 1, 0, at least 2 for `l ≡ 1 (mod 8)`, `3 (mod 4)`, `5 (mod 8)`; for `4 ∣ L` the roles of 1 and 5 swap. The low `k + 3` bits after the crash are the bits of `l·w`.

## Pillar 3: word collapse and the counting wall (Lean)

| Theorem | Statement |
|---|---|
| `Follows`, `follows_iff`, `follows_shadow`, `oddCount_of_follows`, `exists_follower` | parity words, their followers, and existence of a follower |
| `exists_two_pow_cong` | if `K = 0` or `3 ∤ y`, some `2^N = y + 3^K m` with `m` arbitrarily large (Theory T1 `two_generates_mod_pow_three`) |
| `every_word_reaches_one_above` | for every word `w` and floor `M`: some `n₀ ≥ M`, `n₀ > 0`, follows `w`, has `T^|w| n₀ = 2^N`, and `∃ t, Collatz.iter t n₀ = 1` |
| `every_word_reaches_one` | for every word `w`: `∃ n₀ > 0, Follows w n₀ ∧ ∃ t, Collatz.iter t n₀ = 1` |
| `oddCount_gf` | `∑_{n < 2^B} a^K(n) b^(B - K(n)) = (a + b)^B` |
| `card_oddCount_eq` | `#{n < 2^B : K_B(n) = k} = C(B, k)` |
| `card_mul_le_of_oddCount_ge`, `card_pow_le_of_ratio` | Chernoff bounds: `K ≥ k₀` on `S` gives `#S · a^k₀ b^(B-k₀) ≤ (a + b)^B`; `K/B ≥ p/q` gives `#S^q (a^p b^(q-p))^B ≤ ((a+b)^q)^B` |
| `growth_with_floor`, `survivor_coefficient`, `survivor_oddCount` | states `≥ m` for `t` steps: `2^t m^K T^t n ≤ (3m + 1)^K n`; a survivor `n ≥ 3` has `4B ≤ 7K` |
| `terras_survivors_exp_decay` | `#survivors(B)^7 · 6912^B ≤ 823543^B` |
| `coefficient_survivors_exp_decay` | `#coefficientSurvivors(B)^8 · 84375^B ≤ 16777216^B` |

`survivors B` is the set of `3 ≤ n < 2^B` with `T^t n ≥ n` for all `t ≤ B` (0 and 1 survive trivially, 2 never). Its proportion is at most `(823543/884736)^(B/7) ≈ 0.98981^B`. `coefficientSurvivors B` is the set of `n < 2^B` with `3^K(n) ≥ 2^B`, i.e. `K > B/log₂ 3`; its proportion is at most `(65536/84375)^(B/8) ≈ 0.96891^B`, against the entropy optimum `0.9659^B`. Measured at `B = 20`: 27 328 survivors (`0.0261`) and 137 980 coefficient survivors (`0.1316`).

The script builds the collapse witness for all 8191 words of length at most 12 and replays it; the largest exponent used is `N = 177147 = 3^11`.

## Honest gaps

1. **`p_s → 1` is not proved.** Lean has the exact density for each `s`, values for `s ≤ 10`, and families of total density `1/2`. The `s^(-1/2)` tail is a measurement with 4000 trials.
2. **The number 41 is reproduced, not derived.** Layer 1 is a theorem. Layers 2 and 3 are replays; the uniform-bit model overshoots layer 2 by about 15% and I built no model for the 77 non-adjacent merges.
3. **Family instances stop at modulus 256** (census table to 1024). `mersenne_merge_of_class` handles any further family with one `decide +kernel`; the script lists them to `2^15`.
4. **The survivor rate is far from sharp.** `0.98981` comes from the floor `m = 3`. `growth_with_floor` is proved for every `m`, but only `m = 3` is instantiated; a floor of 16 would give about `0.9735` at the price of excluding `n < 16`.
5. **`3n - 1` and `5n + 1` censuses are numerics.** Only the conjugacy `affine_pair_sign_blind` is in Lean.
6. **`post_crash_residue` uses a `k`-dependent constant `w`.** The Lean proof shows `w_(k+1) = w_k + 2^(k+2) w_k²`, so the `w_k` converge 2-adically; I did not identify the limit (it should be `log 9 / 8` in `ℤ₂`, unchecked).

## Wave 14 implications

1. **Structured sweeps are not independent trials.** Any family whose members satisfy a fixed low-height affine relation after their forced phase behaves like about 40 trials per 950 members at this floor. Shadow-forcing searches should use a fresh cofactor per start, or count clusters instead of starts.
2. **The obstruction to fast merging is affine height.** A merge needs the height exponent `K_y + 1 - K_x` to return to 0 with offset 0. The exponent moves only when the two parities differ, which is governed by the parity of `b`. Proving `p_s ≥ 1 - C/√s` is a carry-mixing statement about `b`, the same kind as the post-horizon carry problem of 12F. A cheaper Lean target is `lim p_s ≥ 1/2 + ε` from explicit second-level families.
3. **Long crashes delay coalescence.** `mersenne_even_post_crash_relation` gives height `3^(2 + ⌊v₂(L)/2⌋)` after the crash, so exponents divisible by high powers of 2 are the most independent cores, and they also lose the most bits. For forcing this trade is unfavourable.
4. **No finite itinerary decides anything.** `every_word_reaches_one_above` closes 12F's gap 5: every finite prefix, of any growth, is realised above any floor by an orbit that then falls straight to 1. The witness is large (`N` up to the order `2·3^(K-1)`), so the open question is quantitative: how small can a collapsing realizer of `w` be compared with `2^|w|`?
5. **A formal density-one theorem is in reach.** `coefficientSurvivors` is a union of classes mod `2^B` with proportion at most `0.96891^B`, and `card_pow_le_of_ratio` is reusable. What is missing for a Lean statement of Terras–Everett ("almost every `n` has finite stopping time") is the link from coefficient below 1 to `T^B n < n` for `n` above an explicit bound.

## Reproduction

```
lake env lean Collatz/Wave13/MersenneCoalescenceAndCarryRenewal.lean   # 14.8 s, 2.59 GB RSS, exit 0, 91 axiom lines
python3 scripts/wave13_13b.py                                         # 82 s, 202 MB, ends with OK
python3 scripts/wave13_13b.py --quick                                 # 4 s
```
