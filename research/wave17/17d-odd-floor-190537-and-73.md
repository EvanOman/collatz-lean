# Wave 17D — Universal Floor `6.174B`, Odd-Step Floor `K ≥ 190,537`, Cascaded Raney `r ≤ 17`, and `m = 73` Pinning

## Executive Summary

Wave 17D delivers three coupled breakthroughs in `Collatz/Wave17/OddFloor190537AndSeventyThree.lean` (30 public theorems, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, verified in **27.09s** wall time and **7.16 GiB** peak RSS):

1. **Pillar 1 — Universal Valley Floor `6,174,023,680` (`> 6B`), Sharp `2/(7X-1)` Log-Gap Bound & Odd-Step Floor `K ≥ 190,537`:**
   - Verified via 4096-lane SWAR SIMD (`Collatz/Wave17/DropFloorCore.lean` + 8 zero-import shards `Collatz/Wave17/DropFloorShards/Shard0..7.lean`, 294 depth-12 leaves / 5,008 packets) covering `[4,563,410,944, 6,174,023,680)` (`3 · 2^29 = 1,610,612,736` integers).
   - Proves `raw_floor_6174023680`, `universal_min_valley_ge_6174023680`, and `universal_min_valley_ge_6B`: every nontrivial positive Collatz cycle has every odd iterate (and minimal valley) `≥ 6,174,023,680 > 6,000,000,000`.
   - Proves a sharper universal log-gap bound `universal_logGap_two_sevenths_bound`: `logGap S K < 2K / (7X - 1)` for every nontrivial Collatz cycle (`1.167×` sharper than Eliahou's `K / (3X)` and `3.50×` sharper than Hercher's `K / X`).
   - Re-exports Wave 9A's unconditional `K ≥ 190,537` (`unconditional_min_odds_ge_190537`) as the unified Wave 17+ entry point (`2.40×` above Wave 15D/16B/17C's `79,335` floor).

2. **Pillar 2 — Immediate `2.40×` Cascade Across Raney Multi-Perturbation, Flat Words, Strip Swaps & Christoffel Cocycles:**
   - **Raney all-sign classes (`1 ≤ r ≤ 17`, `262,142` classes — `4×` Wave 17C's `65,534`):** A new self-damped Raney recurrence (`raney_self_damped_K_bound`) exploits the `(17/41) · b_j.triv` damping tail inside each shifted word `G_{j-1}`, cutting the `r = 17` ceiling from `198,967` to `183,461 < 190,537` and closing every sign pattern through `r = 17` (`raney_all_sign_classes_no_cycle_le_17`).
   - **Fixed-`q` arbitrary-position caps (`q ≤ 1..9`):** Upgraded caps under `K₀ = 190,537`: `q ≤ 1 → r ≤ 3,184`, `q ≤ 2 → r ≤ 1,956`, `q ≤ 3 → r ≤ 1,245`, `q ≤ 4 → r ≤ 760`, `q ≤ 5 → r ≤ 483`, `q ≤ 6 → r ≤ 307`, `q ≤ 7 → r ≤ 196`, `q ≤ 8 → r ≤ 122`, `q ≤ 9 → r ≤ 80`.
   - **Flat-word & strip-swap cascade:** Unconditional exclusion up to `K ≤ 190,536` (`flat_word_no_cycle_unconditional_le_190536`, `flat_word_not_dvd_defectZ_le_190536`, `strip_one_swap_no_cycle_le_190536`), lifting the unconditional flat-word circuit floor from `m ≥ 46,408` to the exact sharp threshold **`m ≥ 111,457`** (see sharp-bound note below).
   - **Christoffel cascade:** `3^190000 < cutDen w ∧ 2^301000 < cutDen w` (`unconditional_cycle_cutDen_gt_pow_190000`) and all Christoffel-balanced circuit pairs with `c_i ≤ 72,000` excluded (`christoffel_all_circuit_pairs_le_72000_no_cycle`, up from `≤ 30,000`).

3. **Pillar 3 — Unconditional Pinning of `m = 73` Circuits & Wave 18 Corridor Roadmap:**
   - Proves `seventy_three_exponents_pinned`: every nontrivial `73`-circuit Collatz cycle is **uniquely pinned** to the single convergent **`(K, S) = (397,573,379, 630,138,897)`**!
   - The new `6B` floor is strictly required: at `4.563B`, the `gateway73` closure sum was `1.884e-9 > 1.75e-9` (failing `cut397573379`); at `6B`, it drops to `1.464e-9 < 1.75e-9`.
   - The `A = 2` double-convergent `(795,146,758, 1,260,277,794)` is killed in Lean without any new search by reusing Wave 17B's `corridor_residual_5B_to_2_35`!
   - Proves the exact 73-circuit valley profile (`seventy_three_valley_profile`), forces a valley `< 2^36` (`seventy_three_low_valley`), and packages the two Wave 18 closure interfaces (`seventy_three_of_valley_floor_36`, `seventy_three_of_stubborn_cut`).
   - Exhaustive C verification (`scripts/wave17_17d.c`) confirms the residual 11-slot `m = 73` corridor `[6,174,023,680, 2^36)` is **100% empty (`ok = 1, fails = 0`)** with exact tree cost `167,567,433` (`7.75×` Wave 17B's `21,620,606`).

---

## Pillar 1: Universal Floor `6,174,023,680`, `2/(7X-1)` Bound & `K ≥ 190,537`

### Benchmark: Pure Scalar `dropScan` vs. 4096-Lane SWAR SIMD `ownScan`

Per the benchmark cap, we first tested a pure-`Nat` scalar symbolic affine drop-checker (`scripts/wave17_17d.c`, mode `count`) on `[4,563,410,944, 6,000,000,000)`:

| Method | Coverage | Nodes / Leaves | Solo Steps / Packets | Lean Kernel Feasibility |
| --- | --- | ---: | ---: | --- |
| Scalar `dropScan` (`count`) | `[4,563,410,944, 6,000,000,000)` | `34,741,304` nodes | `272,621,182` solo steps (`cost = 170,982,467`) | Infeasible (`> 4h` kernel) |
| 4096-lane SWAR SIMD `ownScan` | `[4,563,410,944, 6,174,023,680)` (`3 · 2^29`) | `294` depth-12 leaves | `5,008` packets across 8 shards | **8 × ~60s shards + 27s assembly** |

Why the `34,000×` gap? Even with uniform affine kills (`3^k < 2^s`), surviving classes mod `2^d` up to `6B` still branch into `34.7M` scalar nodes. Wave 9A's 4096-lane SWAR SIMD (`jump8` + `packetRound` + 10-row inverse coalescence) collapses 4,096 consecutive residues `a + 2^12 · j` into a single big-integer bitmask operation, verifying the wider range `[4,563,410,944, 6,174,023,680)` (`1,610,612,736` numbers, `174M` past `6B`) in 5,008 packets split across 8 zero-import shards.

To keep assembly under 30s and `< 8 GiB` RSS, `Collatz/Wave17/DropFloorCore.lean` defines a zero-import mirror of `ownScan` (`DropFloorCore.runScan`) whose pruning check (`DropFloorCore.prune`) is purely structural; `OddFloor190537AndSeventyThree.lean` bridges `DropFloorCore.runScan` directly to `Collatz.Wave9A.ownScan` without unfolding any packet bitmasks in the assembly module.

### Sharp Universal `2/(7X-1)` Log-Gap Inequality

For every circuit `(k, l)` with `k, l ≥ 1` sending odd `x` to `y = (3^k x + 3^k - 2^k) / 2^{k+l}`:
$$2^{k+l}(7y - 1) = 3^k(7x - 1) + \bigl(8 \cdot 3^k - (7 + 2^l) \cdot 2^k\bigr) \le 3^k(7x - 1 + 2k).$$
Dividing by `3^k(7x - 1)`, taking logarithms with `\log(1 + u) < u`, and telescoping around any nontrivial cycle yields `universal_logGap_two_sevenths_bound`:
$$\operatorname{logGap}(S, K) < \frac{2K}{7X - 1}.$$
At `q₁₁ = (79,335, 125,743)`, this tightens the `x_min` ceiling from Eliahou's `7,216,102,493` to `6,185,230,709` (`1.167×` tighter). Combined with Wave 9A's `Collatz.Wave9A.odd_floor_all_lengths_190537` (which already closed `[2^32, 7,216,102,493)` via `anchorScan`), `unconditional_min_odds_ge_190537` exports `190,537 ≤ circuitOdds cs` unconditionally for every nontrivial Collatz cycle.

---

## Pillar 2: Exact `2.40×` Cascade Under `K₀ = 190,537`

### 1. Self-Damped Raney Closure of ALL `1 ≤ r ≤ 17` (`262,142` Sign Classes)

In Wave 17C, the universal two-regime constant `24` (still valid under `K₀ = 190,537` because `83 · 190,537 = 15,814,571 < 2^24 = 16,777,216`) gave `K ≤ 24 · raneyA r q + raneyB r q`. At `r = 17` (`C = 6`):
- Unmodified Wave 17C bound: `24 · raneyA 17 17 + raneyB 17 17 = 198,967.37 > 190,537` (and `q = 16`: `193,067.38 > 190,537`), narrowly missing `r = 17`.
- **Wave 17D Self-Damping Improvement:** Inside `shiftedWords bs`, the trailing `ones b_j.triv` of block `b_j` (`j ≥ 1`) sits at the **end** of the preceding shifted word `G_{j-1}`, contributing `- (17/41) · b_j.triv` to `wordLogRatio G_{j-1}`. Coupling this directly into the `b_j.triv < (53/84) · (L + C + M_j - 1)` bound solves for `b_j.triv` with self-damping factor `1 / (1 + (53/84)·(17/41)) = 3444 / 4345`, lowering the `b_j.triv` coefficient from `53/84 ≈ 0.63095` to **`2173/4345 ≈ 0.50012`** (and total `b_j.pos.rise + b_j.triv` coefficient from `137/84` to **`6518/4345`**) for every `j ≥ 1`!
- Formally proved in `raney_self_damped_K_bound`: at `r = 17, q = 17, C = 6`, the self-damped ceiling drops to **`183,461 < 190,537`**, unconditionally closing **all `2^r` sign classes for every `1 ≤ r ≤ 17`** (`262,142` classes, `4×` Wave 17C's `65,534`, `raney_all_sign_classes_no_cycle_le_17`).
- Note on `r = 18`: even with full `t_j`-coupled DP, `r = 18` gives `K ≤ 248,662 > 190,537`, so `r = 17` is the exact sharp limit of `K₀ = 190,537` under `C = 6`.

### 2. Fixed-`q` Arbitrary-Position Caps (`q ≤ 1..9`)

| Positive defects `q` | Wave 17C max `r` (`K₀ = 79,335`) | Wave 17D max `r` (`K₀ = 190,537`) | Ratio | Lean Theorem |
| --- | ---: | ---: | ---: | --- |
| `q ≤ 1` | `1,326` | **`3,184`** | `2.40×` | `single_pos_defect_no_cycle_le_3184` |
| `q ≤ 2` | `812` | **`1,956`** | `2.41×` | `two_pos_defect_no_cycle_le_1956` |
| `q ≤ 3` | `515` | **`1,245`** | `2.42×` | `three_pos_defect_no_cycle_le_1245` |
| `q ≤ 4` | `312` | **`760`** | `2.44×` | `four_pos_defect_no_cycle_le_760` |
| `q ≤ 5` | `196` | **`483`** | `2.46×` | `five_pos_defect_no_cycle_le_483` |
| `q ≤ 6` | `122` | **`307`** | `2.52×` | `six_pos_defect_no_cycle_le_307` |
| `q ≤ 7` | `75` | **`196`** | `2.61×` | `seven_pos_defect_no_cycle_le_196` |
| `q ≤ 8` | `43` | **`122`** | `2.84×` | `eight_pos_defect_no_cycle_le_122` |
| `q ≤ 9` | `25` | **`80`** | `3.20×` | `nine_pos_defect_no_cycle_le_80` |

### 3. Flat Words, Strip Swaps & Christoffel Cocycles

- **Flat words & strip swaps (`flat_word_no_cycle_unconditional_le_190536`, `flat_word_not_dvd_defectZ_le_190536`, `strip_one_swap_no_cycle_le_190536`):** Every flat word and every single-swap perturbation of a strip word with `K ≤ 190,536` (and hence every nontrivial cycle with `K < 190,537`) is unconditionally excluded.
- **Exact flat-word circuit floor (`m ≥ 111,457`):** Note an exact arithmetic refinement versus the prompt's `111,458` estimate: at the first surviving convergent `q₁₃ = (K, S) = (190,537, 301,994)`, the exact circuit count of a flat word with `a = 32,377` and `b = 79,080` is `m = S - K = 301,994 - 190,537 = 111,457` (satisfying `1054 · K < 665 · S` and `logGap = 6.45 × 10^{-8} < 2b / (3 · 6.174B)`). Thus `m ≥ 111,457` is the exact sharp flat-word circuit floor implied by `K ≥ 190,537` (up from Wave 15D's `46,408`).
- **Christoffel denominator & circuit pairs (`unconditional_cycle_cutDen_gt_pow_190000`, `christoffel_bounded_det_no_cycle_190000`, `christoffel_all_circuit_pairs_le_72000_no_cycle`):** Every nontrivial cycle satisfies `3^190000 < cutDen w ∧ 2^301000 < cutDen w` (via `2^84 < 3^53 ⇒ 2^301056 < 3^189952`), unconditionally excluding all Christoffel-balanced circuit pairs with `c_i ≤ 72,000` (up `2.40×` from Wave 16B's `≤ 30,000`).

---

## Pillar 3: Exact Pinning of `m = 73` Circuits & Wave 18 Roadmap

### How `m = 73` Pins Uniquely to `(397,573,379, 630,138,897)`

1. **`gateway73` (unlocked strictly by `universal_min_valley_ge_6B`):**
   Starting from Wave 17B's `K ≥ 26,338,101` and our new `6,000,000,000` valley floor, four bootstrap steps push `K` past `64,497,107`, `118,212,940`, `171,928,773`, and finally `397,573,379`:
   - At `4,563,410,944` (Wave 9A), step 4 gave `8 / 4.563B + 9 / 2^36 + 56 / 2^49 = 1.884 × 10^{-9} > 1.75 × 10^{-9}` (`cut397573379` failed).
   - At `6,000,000,000` (Wave 17D), step 4 gives `8 / 6.0B + 9 / 2^36 + 56 / 2^49 = 1.464 × 10^{-9} < 1.75 × 10^{-9}`, forcing `K ≥ 397,573,379` cleanly!
2. **Upper tail `K ≥ 6,586,818,670` killed cleanly:**
   - `compactRow5` (`B = 38, n = 5`) composed with `t68` (`5 + 68 = 73`) forces all 73 valleys `≥ 2^38`.
   - `compactRow3` (`B = 49, n = 3`) composed with `t63`/`t68` via `countHigh` (`h = 70`, `E = 93,000,000`) forces at least `71` valleys `≥ 2^49` (at most `2` below `2^49`), yielding `logGap ≤ 4167 / 2^49`.
   - `linear_gap_cutoff` at `(103768467013, 65470613321)` forces `K > 4 × 10^{10}`, which exceeds `o49_70` (`3 + 70 = 73`, budget `14.28B`), forcing all 73 valleys `≥ 2^49`, which `finish73` (`compactRow2` + `t71` + `effectiveRiseBudget 23 17909000 = 927.5B < 10^{12}`) kills immediately.
3. **5-multiple classification (`exponent_pair_classification_5`):**
   For `397,573,379 ≤ K < 6,586,818,670`, the 8-band profile (`counts73` at `6B` with caps `(2, 3, 4, 5, 6, 7, 11)` below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)`) gives `logGap · 2^49 ≤ 247,174 < 5 · logGap(630138897, 397573379) · 2^49 = 297,923`, leaving ONLY `A ∈ {1, 2, 3, 4}` multiples of `(397,573,379, 630,138,897)`.
4. **Killing `A = 3, 4` (`counts73_triple`) and `A = 2` (`kill_double_73`):**
   - For `A ∈ {3, 4}` (`K ≥ 1,192,720,137`), `countHigh` tightens caps to `(1, 2, 3, 4, 5, 6, 10)`, giving `logGap · 2^49 ≤ 153,350 < 3 · 59,584.59 = 178,754`. Contradiction!
   - For `A = 2` (`K = 795,146,758, S = 1,260,277,794`), `S - K = 465,131,036 ≤ 553,000,000`, so `countCompletedCapped` (`counts73_double`) recovers the exact Wave 17B caps `(1, 2, 3, 4, 5, 6, 10)` (`allow = 1023`), forces a minimal valley `n ∈ [6B, 2^35)`, and is immediately killed by **Wave 17B's `corridor_residual_5B_to_2_35`**!
5. **Surviving single convergent (`A = 1`):**
   - `seventy_three_exponents_pinned`: `K = 397,573,379 ∧ S = 630,138,897`.
   - `seventy_three_valley_profile`: every valley `≥ 6,174,023,680`, and counts below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)` are at most `(2, 3, 4, 5, 6, 7, 11)`.
   - `seventy_three_low_valley`: at least one valley lies in `[6,174,023,680, 2^36)` (without a valley `< 2^36`, `sum · 2^49 ≤ 43,140 < 59,585`).

### Exact Wave 18 Corridor Roadmap for `m = 73`

Measured with `scripts/wave17_17d.c` (`corridor73`, 11-slot mask `allow = 2047`, caps `(2, 3, 4, 5, 6, 7, 11)`):

| Corridor Interval | Result | Tree Nodes | Solo Members | Solo Steps | Cost Units | Ratio vs. Wave 17B (`m = 72`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `[6,000,000,000, 2^36)` | **EMPTY (`fails = 0`)** | `100,071,525` | `35,112,265` | `135,589,708` | `167,866,003` | `7.76×` |
| `[6,174,023,680, 2^36)` | **EMPTY (`fails = 0`)** | `99,861,999` | `35,064,674` | `135,410,869` | `167,567,433` | `7.75×` |

Wave 18 can either:
1. Raise the universal floor further via SIMD (pushing above `2^33 = 8.59B` or `2^34 = 17.18B` cuts the `< 2^34` and `< 2^35` slots out of `m = 73` dramatically), **or**
2. Shard `[6,174,023,680, 2^36)` with Wave 17B's zero-import corridor-shard architecture (`~8×` Wave 17B's shard volume, or far less if combined with a higher SIMD floor).

---

## Theorem Inventory, Verification Metrics & Audit

### Public Theorems (30 Total — ALL `[propext, Classical.choice, Quot.sound]`)

1. `raw_floor_6174023680`
2. `universal_min_valley_ge_6174023680`
3. `universal_min_valley_ge_6B`
4. `universal_logGap_two_sevenths_bound`
5. `unconditional_min_odds_ge_190537`
6. `master_two_regime_contradiction_190537`
7. `raney_multi_perturbation_no_cycle_190537`
8. `raney_self_damped_K_bound`
9. `raney_all_sign_classes_no_cycle_le_17`
10. `single_pos_defect_no_cycle_le_3184`
11. `two_pos_defect_no_cycle_le_1956`
12. `three_pos_defect_no_cycle_le_1245`
13. `four_pos_defect_no_cycle_le_760`
14. `five_pos_defect_no_cycle_le_483`
15. `six_pos_defect_no_cycle_le_307`
16. `seven_pos_defect_no_cycle_le_196`
17. `eight_pos_defect_no_cycle_le_122`
18. `nine_pos_defect_no_cycle_le_80`
19. `flat_word_no_cycle_unconditional_le_190536`
20. `flat_word_not_dvd_defectZ_le_190536`
21. `strip_one_swap_no_cycle_le_190536`
22. `unconditional_cycle_cutDen_gt_pow_190000`
23. `christoffel_bounded_det_no_cycle_190000`
24. `christoffel_all_circuit_pairs_le_72000_no_cycle`
25. `exponent_pair_classification_5`
26. `seventy_three_exponents_pinned`
27. `seventy_three_valley_profile`
28. `seventy_three_low_valley`
29. `seventy_three_of_valley_floor_36`
30. `seventy_three_of_stubborn_cut`

### Verification & Resource Audit

| Target | Command (all under `systemd-run --user --scope -p MemoryMax=12G`) | Wall Time | Peak RSS | Warnings / Errors |
| --- | --- | ---: | ---: | --- |
| `Collatz.Wave17.DropFloorCore` | `lake build --no-ansi Collatz.Wave17.DropFloorCore` | `2.24s` | `0.81 GiB` | `0 / 0` |
| `DropFloorShards/Shard0..3` | `lake build --no-ansi Collatz.Wave17.DropFloorShards.Shard0..3` | `57–76s` each | `2.50 GiB` | `0 / 0` |
| `DropFloorShards/Shard4..7` | `lake build --no-ansi Collatz.Wave17.DropFloorShards.Shard4..7` | `59–65s` each | `1.85 GiB` | `0 / 0` |
| `OddFloor190537AndSeventyThree.lean` | `/usr/bin/time -v lake env lean Collatz/Wave17/OddFloor190537AndSeventyThree.lean` | **`27.09s`** | **`7.16 GiB`** | **`0 / 0`** |

### Owned Files

- `Collatz/Wave17/DropFloorCore.lean`
- `Collatz/Wave17/DropFloorShards/Shard0.lean` .. `Shard7.lean`
- `Collatz/Wave17/OddFloor190537AndSeventyThree.lean`
- `scripts/wave17_17d.py`
- `scripts/wave17_17d.c`
- `research/wave17/17d-odd-floor-190537-and-73.md`
