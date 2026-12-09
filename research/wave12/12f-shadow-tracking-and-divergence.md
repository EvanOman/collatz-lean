# Wave 12F (Post-Pivot Divergence & Shadow Forcing XVI): Exact Shadow Tracking, Multi-Stage Chaining, and the Horizon Wall

## Status

- **Counterexample found: NO.** No divergent or unusually persistent orbit was found. All 38,648 starts the script replays in full crossed below `2^71` and reached `1`. Almost all lie between `2^71` and `2^1024`; the exceptions are `2^71 - 1`, three small collapse witnesses, and one 2183-bit collapse witness. The 1,906 control starts of the coalescence census are run only down to the `2^71` floor.
- **Lean** (`Collatz/Wave12/ShadowTrackingAndDivergence.lean`): 84 public theorems; `lake env lean` exits 0 in 8.4 s wall; zero errors, zero warnings; no `sorry`, `admit`, custom `axiom` or `native_decide`; one import (`Collatz.Wave10.TwoAdicConjugacyAndTransfer`), no `import Mathlib` in this file. The 84 `#print axioms` lines show only subsets of `[propext, Classical.choice, Quot.sound]` (43 use all three, 31 use `[propext, Quot.sound]`, 2 use `[propext]`, 8 use none).
- **Memory caveat:** peak RSS of the Lean run is 7.0 GB. That is the Mathlib olean closure, which Wave 10A's own `import Mathlib` pulls in transitively. A self-contained version (re-declaring `Tz`, `T1` and the two bridge lemmas) would be much lighter but would fork Wave 10A's definitions; I kept the import the prompt named.
- **Script** (`scripts/wave12_12f.py`): exact `int` arithmetic only, logs in exact millibits; full run 248 s, peak RSS 92 MB; `--quick` 5 s.
- **Frozen target:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

## Answers to the two critical questions

**Can shadows be chained? Yes, exactly, and with no restriction.** For any list of stages `(r_1, L_1), …, (r_J, L_J)` (arbitrary integer targets, arbitrary lengths, any offset `d`), the integers that shadow `r_1` for `L_1` steps, then `r_2` for `L_2` steps, and so on, are exactly one residue class modulo `2^B`, `B = L_1 + … + L_J` (Lean: `multi_stage_shadow_chain`). Realizers exist above any floor (`chain_realizer_ge`).

**Can chaining give net positive growth forever? No deterministic construction can.** Four Lean facts say why:

1. A `B`-step chain fixes exactly the low `B` bits of `n_0` and nothing else; its gain is exactly `3^K / 2^B` on the free high part (`chain_growth_exact`), with `K ≤ B`.
2. The maximal gain `K = B` is realised only by `n_0 ≡ -1 (mod 2^B)`: the best chain *is* the single Mersenne shadow (`chain_all_odd_is_mersenne`). Mixing in `-5`, `-17` or gaps only lowers `K`.
3. No start below `2^B` is above the Mersenne core `2^B - 1` at any time `t ≤ B` (`mersenne_dominates`), so inside its own designed horizon a `B`-bit start never exceeds `3^B ≈ n_0^{1.585}`.
4. After the horizon the state is `T^B(c) + 3^K m`, an affine function of the unconstrained high part `m`, and it can be steered into *any* residue class mod `2^N` (`chain_free_continuation`). The same freedom that lets you re-land on a shadow lets the orbit land on `N` halvings, or exactly on a power of two (`shadow_then_collapse`).

An infinite chain needs one integer in infinitely many nested classes. Two integers with the same infinite itinerary are equal (`eternal_itinerary_unique`), so the only candidate is the `2`-adic limit of the CRT lifts, and whether that limit is a positive integer is the divergence question itself.

## Pillar 1: exact shadow tracking (Lean)

All statements are for `Tz d` on `ℤ` (Wave 10A), so `-1`, `-5`, `-17` are honest periodic points; `par` is the parity bit and `oddCount d t r` counts odd states of `r` in `t` steps.

| Theorem | Statement |
|---|---|
| `shadow_tracking_exact` | `T^t (r + 2^t m) = T^t r + 3^{K(t,r)} m` for all integers `r, m`, all `d` |
| `shadow_tracking_partial` | `T^j (r + 2^L m) = T^j r + 3^{K(j,r)} 2^{L-j} m` for `j ≤ L` |
| `shadow_iff` | parity agrees with `r` for `L` steps iff `2^L ∣ n - r` |
| `shadow_escape_exact` | if `2^L` exactly divides `n - r`, the parities differ at step `L` |
| `shadow_growth_at_escape` | `T^L (2^L m - 1) = 3^L m - 1` |
| `neg_five_shadow_growth` | `T^{3j} (2^{3j} m - 5) = 9^j m - 5` |
| `neg_seventeen_shadow_growth` | `T^{11j} (2^{11j} m - 17) = 2187^j m - 17` |
| `periodic_shadow_growth` | period `S`, `K` odd steps: `T^{Sj} (r + 2^{Sj} m) = r + (3^K)^j m` |
| `rational_shadow_tracking` | `q n ≡ a (mod 2^L)`: `q · T_1^L n = T_q^L a + 3^K (q n - a)/2^L` |
| `nineteen_fifths_shadow` | the `19/5` shadow contracts by `27/32` per period |
| `multi_stage_shadow_chain` | realizers of any chain are exactly one class mod `2^B` |
| `chain_oddCount`, `chain_growth_exact` | the realizer has the designed `K`; post-chain state `T^B c + 3^K m` |
| `worked_three_stage_chain` | kernel-checked 72-bit chain `-1 ∣ -5 ∣ -17` (24 steps each) |

Growth rates per designed step: `-1` gives `log₂(3/2) = 0.585` bits, `-5` gives `log₂(9/8)/3 = 0.057`, `-17` gives `log₂(2187/2048)/11 = 0.0086`. Positive rational cycles (`19/5`, `23/5`, `187/5`, `211/13`) contract; only negative cycles grow, and `-1` is the fastest possible word.

**Worked example.** `c = 3869690771112164589567` (72 bits, above `2^71`) shadows `-1`, then `-5`, then `-17` for 24 steps each and reaches `428851405954143895524499097` at step 72 (designed gain 16.757 bits). Replay: peak gain 18.587 bits at step 67, below its start at step 148, below `2^71` at step 150 with value `1916791415851476414190`, reaches `1` at step 427.

## Bit cost versus gain (Lean)

| Theorem | Statement |
|---|---|
| `growth_upper`, `growth_lower` | for `n ≥ 0`: `3^K n ≤ 2^t n_t` and `2^K (n_t + 1) ≤ 3^K (n + 1)` |
| `all_odd_iff_mersenne` | `L` consecutive odd steps iff `2^L ∣ n + 1` |
| `designed_horizon_cap` | `n + 1 ≤ 2^B`, `t ≤ B`: `n_t + 1 ≤ 3^t 2^{B-t}` |
| `mersenne_dominates` | `n < 2^B`, `t ≤ B`: `T^t n ≤ T^t (2^B - 1)` |
| `chain_stage_cost` | a stage `(r, L)` with `r < 0` after `K` odd steps: `2^{L+K} ≤ 3^K (n_0 - r)` |
| `chain_all_odd_is_mersenne` | a chain with `K = B` is realised only by `n ≡ -1 (mod 2^B)` |

`chain_stage_cost` reads `L_j ≤ log₂(n_0 + |r_j|) + K_{<j} · log₂(3/2)`: a stage can be as long as the current state has bits. With `ℓ = log₂(n_0 + max|r_j|)` it gives, by hand, total designed length `≤ ℓ (1.585^J - 1)/0.585` for a `J`-stage chain of negative targets, so a bounded number of stages has horizon `O(log n_0)`.

## Pillar 3: the horizon wall (Lean)

| Theorem | Statement |
|---|---|
| `shadow_horizon_theorem` | any word `w` (length `L`, `K` odd steps), any `d`: realizers are one class `c + 2^L ℤ`, `0 ≤ c < 2^L`, and `T^L (c + 2^L m) = T^L c + 3^K m` |
| `terras_bijection` | exactly one integer in `[0, 2^L)` follows `w` |
| `word_least_positive_realizer` | least positive realizer `1 ≤ n_0 ≤ 2^L`, with the gain window `3^K n ≤ 2^L n_L`, `2^K (n_L + 1) ≤ 3^K (n + 1)` |
| `shadow_horizon`, `negative_shadow_horizon` | `n ≠ r` share `L` parities only if `2^L ≤ |n - r|`; for `n > 0 ≥ r`, `2^L ≤ n - r` |
| `shadow_must_break`, `no_eternal_negative_shadow` | distinct integers differ in parity at some `t` with `2^t ≤ |n - r|` |
| `eternal_itinerary_unique`, `realizer_stabilizes` | an infinite itinerary has at most one integer realizer; unbounded canonical CRT representatives have none |
| `chain_free_continuation` | after any chain, the horizon state hits any class `a (mod 2^N)` |
| `shadow_excursions_unbounded` | for all `G, M`: some `n ≥ M` has `Collatz.iter k n ≥ G n` |
| `mersenne_71_excursion`, `mersenne_1024_excursion` | `2^71 - 1` reaches `3^71 - 1 > 2^41 n`; `2^1024 - 1` reaches `3^1024 - 1 > 2^599 n` |
| `shadow_then_collapse` | for every `L` a start with `2^{L+1} ∣ n + 1` that lands exactly on `2^{3^L}` after `L+1` steps and reaches `1` |

So shadow forcing gives `sup_t n_t / n_0 → ∞` along explicit families, and equally explicit families with the same deterministic growth phase that then fall straight to `1`. The prefix decides nothing.

## Pillar 2: measurements (exact replays)

Peak gain is `max_t log₂(n_t / n_0)` for the shortcut orbit (the frozen map's peak is 1 bit higher); "glide" is the first step below `n_0`; steps are shortcut steps.

**Designed chains at total designed length `B`.** Columns 2 to 5 are the realised peak gain in bits; "designed" is `K log₂3 - B` at `B = 1024`; the last two columns are for `B = 1024`.

| Family | B=128 | B=256 | B=512 | B=1024 | designed | glide | reaches 1 at |
|---|---|---|---|---|---|---|---|
| Mersenne `2^B - 1` | 74.875 | 149.750 | 299.500 | 599.001 | 599.001 | 4066 | 9144 |
| `-1 ∣ 00 ∣ -1` (re-landing) | 71.705 | 148.920 | 296.330 | 595.831 | 595.831 | 3961 | 8770 |
| gap chain `(1^7 0)*` | 50.515 | 101.541 | 200.762 | 397.126 | 396.126 | 2983 | 8042 |
| `-1 ∣ -5` | 42.875 | 83.181 | 165.194 | 330.822 | 329.557 | 2723 | 7232 |
| `-1 ∣ -17` | 41.175 | 78.917 | 154.929 | 306.858 | 305.783 | 2452 | 7785 |
| `-1 ∣ -5 ∣ -17` | 31.496 | 60.577 | 115.720 | 226.365 | 223.365 | 1982 | 6639 |
| single `-5` shadow `2^B - 5` | 10.646 | 15.443 | 32.397 | 58.944 | 58.529 | 1303 | 6226 |
| single `-17` shadow `2^B - 17` | 4.042 | 5.178 | 7.357 | 11.810 | 9.395 | 1059 | 6096 |
| `-1` for `B/2`, then `B/2` forced halvings | 37.437 | 74.875 | 149.750 | 299.500 | -212.500 | 812 | 5161 |
| random `B`-bit lifts, max (median) | 11.418 (1.339) | 7.718 (1.169) | 7.774 (1.169) | 10.738 (1.509) | n/a | 65 max | 5604 max |

Budgets 72, 96, 192, 384, 768 are in the script output and show the same ordering. In every case the realised peak is the designed gain plus a few bits of post-horizon luck (for the last designed row, the gain of its `-1` half), and the Mersenne core wins.

**Bařina crossings of the headline starts** (step, exact value): `2^128 - 1`: 619, `1245077255625497999177`; `2^256 - 1`: 1688, `1721851460910909958322`; `2^512 - 1`: 4114, `1513222547506912328413`; `2^1024 - 1`: 8771, `1209628104055061137406`. The script prints the step and value for every logged start.

**Every Mersenne core `L = 71..1024`** (954 orbits): `Σ peak gain / Σ L = 0.585` bits per bit, i.e. the deterministic `log₂(3/2)` and nothing more; 764 cores have zero post-escape luck (the peak is the escape value `3^L - 1`), the largest luck is 8.229 bits (`L = 997`). `Σ glide / Σ L = 3.787` and `Σ reach-1 / Σ L = 8.551`, against the random-walk predictions `1 + 0.585/0.2075 = 3.82` and `1 + 1.585/0.2075 = 8.64`. Extremes: glide/L from 2.800 (`L = 80`) to 5.335 (`L = 131`).

**Luck versus search effort** (heuristic, measured). Best peak gain among the first `2^k` random 128-bit starts: 3.8 bits at `k = 5`, 10.6 at `k = 8`, 11.2 at `k = 10`, 12.1 at `k = 12`, 14.0 at `k = 14`. About one bit of gain per bit of search, consistent with `P(gain ≥ x) ≈ 2^{-x}`.

**Mersenne core plus searched high bits**, `n = 2^{B-s} m - 1`: with 4096 samples and `s = 16`, the best peak is 77.649 bits at `B = 128` and 151.981 at `B = 256` (pure Mersenne 74.875 and 149.750), and 301.013 at `B = 512` with 1024 samples (pure 299.500); with `s = 32` the best is below pure Mersenne at every `B`. Trading `s` designed bits (worth `0.585 s`) for luck pays only while `s ≲ log₂(samples)`. The longest glide found is 796 steps at 128 bits (6.2 per bit, `m = 33683`) and 4478 steps at 1024 bits.

**Shadows of small glide records** (`27` through `12235060455`, lifted as `g + 2^L m`): the lift inherits the record's glide exactly (e.g. 547 steps for `12235060455` at a cost of 547 designed bits, peak gain 15.371 bits), about one glide step per bit. The same-cost Mersenne core glides 2250 steps and gains 319.974 bits.

## New observation: Mersenne cores coalesce

The 953 cores `2^L - 1`, `L = 72..1024`, pass through only **41 distinct values** when they first drop below `2^71`. Classes are near-runs of consecutive `L` (the largest has 118 members, `L` from 869 to 1000), and in all 41 classes the crossing step minus `L` is constant, so the cores merge with step offset equal to the difference of their `L`. Controls: `2^L m - 1` with a random odd 16-bit `m` per `L` gives 950 distinct values of 953; random odd `L`-bit starts give 953 of 953. `2^1024 - 1` and `2^997 - 1` share the crossing value `1209628104055061137406`; an ad hoc check outside the script found that they already merge at a 1234-bit value, whereas eight random 128-bit pairs merged only at values of 4 to 11 bits.

- **Proved (Lean, `mersenne_odd_merge`):** for odd `L`, `T^{L+2}(2^L - 1) = T^{L+3}(2^{L+1} - 1) = (3^{L+1} - 1)/4`. The script confirms it for all 477 odd `L`.
- **Not proved:** the deeper merging. The likely mechanism is that `3^{L+1} - 1 = 3(3^L - 1) + 2` keeps the two orbits in an affine relation of small height (`x' = 3x + 1` with `x` odd merges in one step, and so on), so they merge at a rate that does not depend on their size. This is a hypothesis; I did not test it beyond the census.

Consequence for forcing: sweeping Mersenne cores is not a sweep of independent trials.

## Honest gaps

1. **No chain-level horizon in terms of `n_0` alone.** `chain_stage_cost` bounds each stage by the bits of the *current* state. A bound `Σ L_j = O(log n_0)` for unboundedly many stages would bound glides by `O(log n)`, which is open; the least realizer of a growing word can be accidentally small (`27` follows a 59-step glide with 5 bits).
2. **Targets are integers or rationals `a/q`.** Shadowing a general element of `ℤ_2` is Wave 10A's `two_pow_dvd_Phi_sub_iff`; I did not restate it here.
3. **The `J`-stage bound `ℓ(1.585^J - 1)/0.585`** is a hand corollary of `chain_stage_cost`, not a Lean theorem.
4. **Luck-versus-search and the drift constants** are measurements against a random-walk heuristic, not theorems.
5. **`shadow_then_collapse` covers only the `-1` shadow.** The general statement (every finite word is a prefix of an orbit reaching `1`) needs `2` to be a primitive root mod `3^K` and is not formalized.
6. **Search coverage is small:** at most 4096 samples per configuration. Nothing here says extreme glides do not exist; it says designed bits and searched bits both buy at most about one bit of gain each.

## Wave 13 priorities

1. **Explain the coalescence.** Build the affine-relation automaton for pairs `(x, 3x + 2)`, prove more merge families in Lean (even `L` by residue of `L` mod `2^a`), and decide whether the merge rate is size-independent.
2. **Post-escape crash of pure cores.** `v₂(3^L - 1)` is `1` for odd `L` and `2 + v₂(L)` for even `L` (Mathlib's `Int.two_pow_sub_pow`), so `2^L - 1` takes `v₂(L) + 2` forced halvings right after its peak. Formalize, and iterate the idea to describe the first few post-escape steps exactly.
3. **Post-horizon carry renewal.** The horizon state is `T^B c + 3^K m`. Controlling divergence means controlling the binary digits of `3^K m`; connect this to Wave 10C's base-6 automaton rather than to more shadow design.
4. **General collapse theorem:** every finite parity word is a prefix of an orbit that reaches `1`.
5. **Counting form of the wall:** the number of `n < 2^B` whose first `B` steps stay above `n` (Terras survivors), as a `Finset.card` theorem with an explicit exponential decay rate.
6. **For 12D (red team):** `chain_stage_cost`, `mersenne_dominates`, `chain_all_odd_is_mersenne` and `chain_free_continuation` are the importable barrier statements; the formal `J`-stage corollary is the natural next lemma.

## Reproduction

```
lake env lean Collatz/Wave12/ShadowTrackingAndDivergence.lean   # 8.4 s, exit 0, 84 axiom lines
python3 scripts/wave12_12f.py                                   # 248 s, 92 MB, ends with OK
python3 scripts/wave12_12f.py --quick                           # 5 s
```
