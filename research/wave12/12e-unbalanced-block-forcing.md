# Wave 12E (Post-Pivot Cycle Forcing XV): Unbalanced Multi-Weight Block Forcing

## Status

- **Counterexample found: NO.** `Collatz.Conjecture` is not refuted. Every exact search returned zero `3n+1` cycle words, and all 837 integer-lift replays at the Bařina scale dropped below `2^71`.
- **Lean** (`Collatz/Wave12/UnbalancedBlockAndExactForcing.lean`): 68 public theorems; `lake env lean` exits 0 in 48 to 57 s wall time (two runs, measured while other waves were compiling); zero errors, zero warnings, no `sorry`, `admit`, custom `axiom` or `native_decide`; no `import Mathlib` (12 targeted imports, and it does not import Wave 11E, which does use `import Mathlib`). The 68 `#print axioms` lines at the end of the file show only subsets of `[propext, Classical.choice, Quot.sound]`.
- **Script** (`scripts/wave12_12e.py`): exact `int` arithmetic and integer interval arithmetic only; full run 102 s, peak RSS 443 MB.
- **Frozen target:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

## What unbalanced weights do and do not change

Notation: word `w`, `S = |w|`, `K` odd steps, `C(w) = ghostSum w`, `D = 2^S - 3^K`; base pair `(k, s)`, `A = 2^s`, `B = 3^k`, `Q_g = (A^g - B^g)/(A - B)`.

1. **They break the partial walls.** At `g = 4` on both of Wave 11E's wall signatures, a genuinely unbalanced primitive word cancels `Φ_4(A, B)`, which no non-periodic balanced word does. At `(5,8)`, `g = 3` and `(4,7)`, `g = 4` an unbalanced primitive word cancels all of `Q_g`.
2. **They do not break the full `Q_g` wall at `(2,4)` or `(3,5)`.** For every word of signature `(2g, 4g)` or `(3g, 5g)`, with no balance assumption and for every `g`, `Q_g | C(w)` forces `w = b^g`. This is now a Lean theorem, and it is strictly stronger than 11E's balanced statement. The mechanism is a minimum-state bound, not a range bound.
3. **For `g = 2` they change nothing.** Every word of signature `(2k, 2s)` has a balanced rotation (Lean), and divisibility of `C(w)` is rotation invariant (Lean), so "genuinely unbalanced" needs `g ≥ 3`.
4. **At the Bařina scale** the unbalanced switch of the convergent blocks `(12,19)` and `(5,8)` turns the search into an exact subset-sum problem. It cancels every targeted small prime of `D` while keeping a certified floor above `2^71`, but that is 39 to 75 bits of a denominator with `10^11` to `10^14` bits. It is no evidence for a cycle.

## Pillar 1 — Unbalanced block identity and the wall

**Identity (Lean, `ghostSum_unbalanced_blocks`).** For blocks `b_0, …, b_{g-1}` of arbitrary weights `(k_r, s_r)`:

$$C(b_0 \cdots b_{g-1}) = \sum_{r} 2^{s_0 + \dots + s_{r-1}} \, 3^{k_{r+1} + \dots + k_{g-1}} \, C(b_r).$$

`unbalanced_reduces_to_balanced` recovers 11E's `P_g(2^s, 3^k; C)` when all weights agree. `ghostTrace_equation` gives the block relation `2^S y = 3^K x + q C(w)` and `ghostTrace_append` splits a trace at any block boundary.

**Exhaustive census** (all primitive necklaces; "unbalanced" means no rotation is a concatenation of `g` blocks of weight `(k, s)`):

| Base, `g` | `D` | Best balanced `gcd(C, D)` | Best unbalanced `gcd(C, D)` | Reached only by unbalanced words |
|---|---|---|---|---|
| `(2,4)`, 2 | `5²·7` | `7` | none exist | — |
| `(2,4)`, 3 | `7·13·37` | `37` | `37` | — |
| `(2,4)`, 4 | `5²·7·337` | `175 = 5²·7` | `2359 = 7·337` | prime `337 = Φ_4` |
| `(2,4)`, 5 | `7·11·71·181` | `781 = 11·71` | `5467 = 7·11·71` | gcds `1267, 1991, 5467` |
| `(2,4)`, 6 | `5²·7·13·37·193` | `16835 = 5·7·13·37` | `249935 = 5·7·37·193` | gcds up to `249935`, e.g. `92833 = Φ_3 Φ_6` |
| `(3,5)`, 2 | `5·59` | `5` | none exist | — |
| `(3,5)`, 3 | `5·2617` | `5` | `5` | — |
| `(3,5)`, 4 | `5·59·1753` | `295 = 5·59` | `1753` | prime `1753 = Φ_4` |
| `(3,5)`, 5 | `5²·768221` | `25` | `25` | — |

In all nine rows the number of primitive words with `Q_g | C` is zero. The `(2,4)`, `g = 6` balanced optimum `16835` is larger than the `Φ_1 Φ_3` entry in 11E's table, which counted whole cyclotomic factors only.

**Lean witnesses.**
- `phi4_unbalanced_break_2_4`: `w = 1111101000011000`, signature `(8,16)`, primitive, no balanced rotation, `7·337 | C(w)`; it is the `3n+25` cycle through `7`. `w24_unbalanced_decomposition` writes it as blocks of weights `(4,4), (2,4), (1,4), (1,4)`.
- `phi4_unbalanced_break_3_5`: `w = 11111110100001111000`, signature `(12,20)`, `1753 | C(w)`; the `3n+295` cycle through `601`.
- `phi4_balanced_wall_2_4`, `phi4_balanced_wall_3_5`: for four balanced blocks, `Φ_4 | C` forces `b_0 = b_2` and `b_1 = b_3` (kernel-checked over all `6^4` and `10^4` block tuples).
- `full_cancellation_unbalanced_5_8`: the `3n+13` cycle through `131`, signature `(15,24)`, no balanced rotation, `C = 131·Q_3`.
- `full_cancellation_unbalanced_4_7`: the `3n+47` cycle through `25`, signature `(16,28)`, no balanced rotation, `C = 25·Q_4`.

**The full wall for all words (Lean).** `Q_g | C(w)` is the same as `w` being a cycle word of `3n + (2^s - 3^k)` with slope `s/k`. `cycle_mem_of_valley` shows such a cycle passes through an odd state `n` with `n^k 2^s ≤ (3n+q)^k`:
- `full_Q_wall_2_4_all_words`: `q = 7`, bound `n ≤ 7`; the only cycles are `5→11→20→10` and `7→14`, so `w = b^g` with `b` one of six 4-letter blocks.
- `full_Q_wall_3_5_all_words`: `q = 5`, bound `n ≤ 28`; the cycles through `1` and `5` have the wrong slope and are removed by the ceiling bound, leaving the two 5-cycles through `19` and `23`.

**Complete classification of `Q_g | C(w)` (script, every `g`, every word):**

| Base | `q = 2^s - 3^k` | Valley bound `n*` | Non-periodic full-`Q_g` solutions | Genuinely unbalanced among them |
|---|---:|---:|---|---|
| `(2,4)` | 7 | 7 | 0 | — |
| `(3,5)` | 5 | 28 | 0 | — |
| `(4,7)` | 47 | 129 | 1 (`g=4`, min 25) | 1 |
| `(5,8)` | 13 | 413 | 1 (`g=3`, min 131) | 1 |
| `(7,12)` | 1909 | 6785 | 17 (`g = 2,3,4,6,12`) | 7 (three at `g=3`, all at `g=4,6,12`) |
| `(12,20)` | 517135 | 2958402 | 1459 (`g = 2..10`) | 397 (none at `g=2`, all at `g ≥ 5`) |

No state of any of these cycles is divisible by `q`, which is the remaining condition for a `3n+1` cycle.

**`g = 2` (Lean).** `exists_balanced_rotation_two` is the necklace-splitting statement; `dvd_ghostSum_rotate` is rotation invariance for any `M | D` prime to 6. The script confirms the first on all 174,762 words with `S ≤ 18`.

## Pillar 2 — Exact MITM / knapsack forcing

### Calibration (blind: given only `q` and `(K, S)`)

The two-half MITM runs over every weight split `(k_u, K - k_u)`, so both halves are unbalanced blocks.

| Map, signature | Modulus | Recovered primitive cycle minima |
|---|---|---|
| `3n-1`, `(2,3)` / `(7,11)` | `1` / `139` | `5` / `17` |
| `3n+5`, `(3,5)` / `(17,27)` | `1` / `1015513` | `19, 23` / `187, 347` |
| `3n+13`, `(5,8)` / `(15,24)` | `1` / `186793` | seven minima `211…319` / `131` (no balanced rotation) |
| `3n+29`, `(9,17)` | `3841` | `11` |
| `3n+29`, `(41,65)` | — | `3811, 7055` via the valley bound (`n* = 34570`) |

The `(41,65)` case was not done by MITM: it needs `2^32` half-words. The valley bound finds both cycles in 0.01 s.

### Genuine `3n+1`, tight signatures

Complete MITM over all words (`D | C(w)`):

| `(K, S)` | `D` | Half-words | Words with `D \| C` |
|---|---|---:|---:|
| `(5,8)` | `13` | 15 + 15 | 0 |
| `(10,16)` | `13·499` | 247 + 247 | 0 |
| `(15,24)` | `13·186793` | 4017 + 4017 | 0 |
| `(20,32)` | `5·13·499·24917` | 64839 + 64839 | 0 |
| `(25,40)` | `11·13·191·251·36791` | 1042380 + 1042380 | 0 |
| `(17,27)` | `5·71·14303` | 8100 + 15914 | 0 |
| `(29,46)` | `39409·44110909` (41 bits) | 8344056 + 8344056 | 0 (7 s) |

Nearest misses ("all but one prime of `D`"): `3n+5` at `(17,27)` (187, 347), `3n+71` at `(17,27)` (five cycles), `3n+13` at `(15,24)` (131, unbalanced), `3n+499` at `(20,32)` (six cycles, unbalanced), `3n+191` at `(25,40)` (961 and 2405, unbalanced).

`(41,65)`: `D = 19·29·17021·44835377399` (59 bits). No MITM was run.

**All four slopes are closed in Lean for every multiple of the signature and every word** (`no_cycle_slope_8_5`, `_27_17`, `_46_29`, `_65_41`, from `no_cycle_of_slope`): a cycle of slope `s/k` needs an odd state at most `31`, `146`, `386`, `1192` respectively, and every such `n` reaches `1`. These closures are far weaker than Bařina's verification; their value is that the argument is self-contained and covers all `g` at once.

### Bařina-clearing signatures (`n = 23` and `n = 27` convergents)

Construction: the standard word `W_n` of the convergent, as a straight-line program; blocks `P = W_4 = (12,19)` (climbing) and `Q = W_3 = (5,8)` (falling); a site is an occurrence of `W_5 = P^3 Q`, switched to `P^2 Q P`. A switch preserves `(K, S)` exactly and adds `2^{prefix} 3^{suffix} (C(QP) - C(PQ))` to the numerator, independently for disjoint sites, so cancellation modulo `M` is a subset-sum problem. It is solved by a k-tree merge layered along CRT sub-moduli (up to 16 lists of `2^16`).

| Signature | Primes `< 2^24` dividing `D` | Cancelled `M` | Switched sites | Certified floor | Lifts |
|---|---|---|---:|---|---:|
| `n=23`, `g=1` | none | nothing to cancel | — | `> 2^74` | 16 |
| `n=23`, `g=2` | `67` | 7 bits | 6 | `> 2^74` | 21 |
| `n=23`, `g=3` | `7, 73, 425857` | 28 bits | 17 | `> 2^74` | 33 |
| `n=23`, `g=4` | `5, 61, 67, 137, 613, 7366361` | 54 bits (all) | 63 | `> 2^74` | 79 |
| `n=23`, `g=6` | `7, 67, 73, 425857` | 34 bits (all) | 27 | `> 2^74` | 42 |
| `n=27`, `g=1` | `23, 563, 1907, 18661` | 39 bits (all) | 30 | `> 2^87` | 45 |
| `n=27`, `g=2` | 8 primes | 66 bits (dropped `2131231`) | 119 | `> 2^87` | 134 |
| `n=27`, `g=3` | 6 primes | 43 bits (dropped `1427281`) | 32 | `> 2^87` | 47 |
| `n=27`, `g=4` | 10 primes | 75 bits (dropped `2131231`) | 121 | `> 2^87` | 137 |
| `n=27`, `g=6` | 13 primes | 74 bits (dropped `18661, 1427281, 2131231`) | 123 | `> 2^87` | 139 |

- **Floor.** The rational states are certified by exact interval arithmetic on the affine block maps (640-bit fixed point, directed rounding). The bound is a lower bound for every state of the cycle; it loses at most a factor 4 against 11E's `~2^76` and `~2^88` estimates of the true minimum.
- **Aperiodicity.** For `g = 1` it follows from `gcd(K, S) = 1`. For `g > 1` each site position is used in only one copy, so no shift by a multiple of `S` preserves the word.
- **Lifts.** 837 lift replays in total: 160 on the unswitched words (16 spread offsets per signature) and 677 on the switched words (the same offsets plus every switched site; the table column counts these). Each lift is the smallest integer `≥ 2^71` following a 192-letter prefix. All fall below `2^71`, at shortcut steps 628 to 1047.
- **Kernel-checked in Lean** via `runTri_sound` (a summary evaluator for straight-line words, proved sound against the expanded word): `barina_n27_knapsack_witness` (`1.8·10^13` letters, 39-bit `M`, primitive), `barina_n23_g4_knapsack_witness` (54-bit `M`, five primes of `Φ_4`), `barina_n27_g4_knapsack_witness` (75-bit `M`, primes of `Φ_1`, `Φ_2`, `Φ_4` together). Each proves the exact length, the exact odd count, `M | C(w)` and `M | 2^S - 3^K`.

Limits of this part:
- The floor certificates, the aperiodicity of the `g > 1` words and the lift replays are script results, not Lean theorems.
- The switch is the smallest possible perturbation. For consecutive standard words `PQ` and `QP` differ only in their last two letters, so `C(QP) - C(PQ) = 2^25` exactly and each switch moves one odd step by one position. In effect this is 11E's elementary shift, reached through the block structure.
- The prime sieve stops at `2^24`. Nothing is known about the remaining `10^11`-bit cofactors, and the full `Φ_d` factors cannot be tested numerically.

## Pillar 3 — Structural obstructions on block switching (Lean)

- **Exact drift window.** `block_drift_lower`: `3^K (x+q) ≤ 2^S y + q 2^K`, sharp for `1^K 0^{S-K}`. `block_drift_upper`: `2^S y ≤ 3^K x + q 2^{S-K}(3^K - 2^K)`, sharp for `0^{S-K} 1^K`. `block_climb_ceiling`: `3^K (x+q) ≤ 2^S (y+q)`.
- **Valley and ceiling.** `valley_product_bound`: if every odd state of a block is at least `m`, then `m^K 2^S y ≤ (3m+q)^K x`. `ceiling_product_bound`: if every odd state is at most `M`, then `(3M+q)^K x ≤ M^K 2^S y`.
- **Excursion window.** `block_excursion_window` and `barina_block_excursion`: a block whose states stay in `[2^71, M]` has `(2^71)^{K+1} 2^S ≤ (3·2^71+1)^K M` and `(3M+1)^K 2^71 ≤ M^{K+1} 2^S`. `barina_floor_signature_constraint` is the closed-orbit case.
- **Switching.** `ghostSum_commutator`: `C(vu) - C(uv) = D_v C(u) - D_u C(v)`. `climb_fall_swap_lt`: a climbing `u` and a falling `v` never commute, `C(uv) < C(vu)`. `switching_rigidity`: if two words differing by one such switch both have numerators divisible by `D`, then `D ≤ C(vu) - C(uv)`. At the Bařina scale `D > 2^{S-200}` against a commutator of `2^25`, so no two cycle words differ by one switch.

The valley product bound is the classical cycle product inequality. What is new here is its use as an all-words wall for `Q_g` cancellation and its formalisation for general `q` on `ghostTrace`. I did not check whether an earlier wave already has an equivalent lemma in another form.

## Wave 13 priorities

1. **Use valley-forced classification instead of block CRT for small bases.** `Q_g | C(w)` is equivalent to a slope-`s/k` cycle of `3n + (2^s - 3^k)`, and the valley bound makes the list finite and complete for all `g`. Extending it to `(17,27)`, `(29,46)`, `(41,65)` needs about `10^9` odd starts (`n* ≈ 7.5·10^8` at `(17,27)`), which is beyond pure Python. The quantity to track is how often a state is divisible by `q`; it was never divisible in the 1,478 non-periodic solutions found.
2. **Prove the floor certificate in Lean.** Extend the summary evaluator with interval bounds on `3^K/2^S` and `C/2^S`, so the `2^71` floor of a straight-line word becomes a kernel-checked statement rather than a script result.
3. **Larger switches.** Exchange non-consecutive standard words (for example `W_4` and `W_2`), whose commutators are not single transpositions, and test whether `switching_rigidity` generalises to a lower bound on the number of switches separating two cycle words.
4. **Close the `g = 2` case in one theorem.** Combine `exists_balanced_rotation_two`, `dvd_ghostSum_rotate` and 11E's `g = 2` CRT split into: for every word of signature `(2k, 2s)` with `W(k,s) < 2^s + 3^k`, `(2^s + 3^k) | C(w)` forces period `s`.
5. **Sieve further.** At `n = 23`, `g = 1` no prime below `2^24` divides `D`; a sieve to `2^32` would say whether that signature has any small prime at all.
