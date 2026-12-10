# Wave 18D — Unconditional `m = 74` Pinning, Exact Exponential Decay of Escaping/Cycle Prefixes (`3n + 1` vs. `5n + 1`) & 2-Adic Valuation Density

## Summary

Wave 18D delivers **19 kernel-verified public theorems** in `Collatz/Wave18/SeventyFourPinningAndEscapeDecay.lean` (verified via single-file `lake env lean` in **37.74 s** wall time, **7.14 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and every public theorem audited via `#print axioms` as a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact integer/rational verification and 12-slot corridor cost measurement in `scripts/wave18_18d.py` (**5.11 s** wall time, **28.7 MiB** peak RSS).

The module advances three orthogonal frontiers directly on top of Wave 18A, Wave 18B, and Wave 18C:

1. **Pillar 1 — Unconditional Classification & Unique Pinning of `m = 74` Circuits (`m = 74..77` Frontier):** proves unconditionally that even at **`m = 74`** (the first circuit count beyond Wave 18B's `≥ 74` exclusion), EVERY nontrivial 74-circuit Collatz cycle STILL pins uniquely to the SINGLE convergent **`(K, S) = (397,573,379, 630,138,897)`** (`seventy_four_exponents_pinned`), proves its exact 12-slot valley profile (`≤ (3, 4, 5, 6, 7, 8, 12)` below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)`), proves the tightened reciprocal-sum ceiling **`< 57,196,000,000`** (`seventy_four_low_valley_tight`, cutting `18.42%` off `[6,174,023,680, 2^36)`), classifies all admissible `(K, S)` pairs across `m = 74..77` (showing `q_21 = (6,586,818,670, 10,439,860,591)` first enters at **`m = 75`**), and measures the honest 12-slot compressed `m = 74` corridor cost (**`217,267,297`** cost units on `[6,174,023,680, 57,196,000,000)` — empirically empty, `4.79×` Wave 18B's `m = 73` cost).
2. **Pillar 2 — Exact Exponential Chernoff Decay of Escaping & Cycle Prefixes (`3n + 1` vs. `5n + 1` Quantitative `0` vs. `≥ 1/2` Separation):** proves in pure elementary exact arithmetic (zero measure theory) the exact Syracuse residue bijection (`syracuse_prefix_residue_count`), the exact coin-flip / negative-binomial duality (`syracuse_short_sum_exact_binomial`), the algebraic binomial Chernoff decay **`≤ (19 / 20)^K`** (`syracuse_short_sum_chernoff_bound`, `escaping_and_cycle_prefix_exp_decay`, `escaping_set_zero_upper_density`), and the sharp **`0` vs. `≥ 1/2`** quantitative separation against `5n + 1` (`five_n_plus_one_no_chernoff_decay`, where the survival fraction for `syr5ValSum n K ≤ 2 K` is exactly `1/2 + C(2K, K) / 2^{2K+1} > 1/2` for ALL `K ≥ 1`, with exponential `(5/4)^K` growth on every surviving class).
3. **Pillar 3 — Exact 2-Adic Valuation (`v_2(3x + 1)`) Density & Mod-4 Laws on Escaping Orbits & Cycles:** links `CircuitPath` directly to raw Syracuse odd iterates `syrIter i x` and frozen `Collatz.iter`, proving `∑_{i < K} v_2(3 x_i + 1) = S`, `#{i < K : x_i % 4 = 3} = K - m`, and `#{i < K : x_i % 4 = 1} = m` (`syracuse_odd_step_valuation_identities`), and deducing directly on frozen odd iterates of every nontrivial cycle (`cycle_three_mod_four_density`) and every escaping `3n + 1` orbit (`escaping_orbit_three_mod_four_density`) that arbitrarily long prefixes satisfy `avg v_2 < 1.5849625008`, **`#{i < K : x_i % 4 = 3} > 41.5037%`**, and **`#{i < K : x_i % 4 = 1} < 58.4963%`**.

---

## Pillar 1 — Unconditional `m = 74` Pinning & Exact `m = 74..77` Classification

### Key Structural Mechanism for `m = 74`

Two upgrades combine to pin `m = 74` uniquely to `(K, S) = (397,573,379, 630,138,897)` with zero external axioms:

1. **Killing ALL `K ≥ q_21 = 6,586,818,670` via `to62 + step19 + step20 + T11`:** Wave 17D's `effectiveRiseBudget` (T8) gave `5 + 69 = 74` budget `9.12B > q_21`, which would have let `q_21` leak in at `m = 74`. Upgrading the 84-bit tail with Wave 14's `step19 + step20` and Wave 12's `open_overlap_rise_budget11` drops the `B = 38` (`5 + 69 = 74`) budget to **`4,540,413,818 < 6,586,818,670`**, immediately forcing `2^38 ≤ v` for all 74 valleys, `72 ≤ High(2^49)`, `sum(1/v) ≤ 4,168 / 2^49`, `K > 4 * 10^10` via `q_22`, `2^49 ≤ v` via `o49_71 = 10,973,069,783`, `K > 10^12`, `2^84 ≤ v` via `t74_sharp = 40,886,685,944`, `K > 13 * 10^21`, contradicting `t8_rotation_ceilings`.
2. **Killing ALL higher multiples `A ∈ {2, 3, 4, 5}` in one blow via Wave 18A + Wave 18B's `CorridorEmpty73`:** Joining `corridor73_floor_certificate` (`[6,174,023,680, 6,250,000,000)`) and `corridor73_residual_6250M_to_45757M` (`[6,250,000,000, 45,757,000,000)`) yields `corridor73_full_6174M_to_45757M : CorridorEmpty73 6174023680 45757000000`. At `m = 74`, EVERY `A ∈ {2, 3, 4, 5}` (`counts74_double` for `A = 2`, `counts74_triple` for `A = 3, 4, 5`) has `High ≥ (72, 71, 70, 69, 68, 67, 63)` — i.e. caps `≤ (2, 3, 4, 5, 6, 7, 11) = allow73 2047` — and forces a minimal valley `n < 2^35 < 45,757,000,000`, so all four collapse directly into `corridor73_full_6174M_to_45757M`.

### Exact Classification Table for `m = 74, 75, 76, 77` (`scripts/wave18_18d.py`)

Using exact 34-digit `narrow_logs` bounds and sharp `to62 + step19 + step20 + T11` open budgets:

| Floor `X_0` | `m` | Gateway `K` lower bound | Raw `A * q_20` cap | Surviving `A * q_20` (after T11 + `CorridorEmpty73`) | Full floor at `K ≥ q_21` | `q_21` `sum(1/v) * 2^49` (vs `5698.81`) | `q_21` enters? |
| :--- | :---: | :--- | :---: | :--- | :---: | :---: | :---: |
| `6,174,023,680` | **`74`** | `≥ 397,573,379` (`< 1.75e-9`) | `A ≤ 5` | **`[1]` (UNIQUELY PINNED!)** | `2^38` | `2,179.0` | **No** |
| `6,174,023,680` | **`75`** | `≥ 397,573,379` (`< g_17`) | `A ≤ 7` | `[1, 2]` | `2^36` | `10,371.0` | **Yes (FIRST ENTRY!)** |
| `6,174,023,680` | `76` | `≥ 171,928,773` (gateway open) | `A ≤ 8` | `[1, 2]` (+ `< K_20` candidates) | `2^35` | `26,755.0` | **Yes** |
| `6,174,023,680` | `77` | `≥ 171,928,773` (gateway open) | `A ≤ 10` | `[1, 2, 3, 4]` (+ `< K_20` candidates) | `2^34` | `59,523.0` | **Yes** |
| `6,250,000,000` | **`74`** | `≥ 397,573,379` (`< 1.75e-9`) | `A ≤ 5` | **`[1]` (UNIQUELY PINNED!)** | `2^38` | `2,179.0` | **No** |
| `6,250,000,000` | **`75`** | `≥ 397,573,379` (`< 1.75e-9`) | `A ≤ 7` | `[1, 2]` | `2^36` | `10,371.0` | **Yes (FIRST ENTRY!)** |
| `6,250,000,000` | `76` | `≥ 171,928,773` (gateway open) | `A ≤ 8` | `[1, 2]` (+ `< K_20` candidates) | `2^35` | `26,755.0` | **Yes** |
| `6,250,000,000` | `77` | `≥ 171,928,773` (gateway open) | `A ≤ 10` | `[1, 2, 3, 4]` (+ `< K_20` candidates) | `2^34` | `59,523.0` | **Yes** |

**Exact entry threshold for `q_21 = (6,586,818,670, 10,439,860,591)`:** `q_21` is unconditionally excluded at `m = 74` and **first enters at `m = 75`** (where `sum(1/v) * 2^49 ≤ 10,371.0 > 5,698.81 = logGap(q_21) * 2^49`, while `2 * q_21` is still excluded since `10,371.0 < 11,397.63`).

### Honest Compressed 12-Slot `m = 74` Corridor Cost

At `m = 74`, `seventy_four_low_valley_tight` cuts the upper corridor endpoint from `2^36 = 68,719,476,736` to **`57,196,000,000`** (exact reciprocal-sum ceiling `57,195,728,682.65`, saving `11,523,476,736` = **`18.42%`** of `[6,174,023,680, 2^36)`).

Running the exact 12-slot compressed checker (caps `≤ (3, 4, 5, 6, 7, 8, 12)`, `R = 4095`, `tryJumpP` + `soloMod3` + `SOLO_MAX = 4`, verified 1-to-1 against pure Python in `scripts/wave18_18d.py`):
- **Tight corridor `[6,174,023,680, 57,196,000,000)`:** **EMPTY (`ok = 1, fails = 0`)** in **4.73 s** C wall time: `70,400,536` tree nodes, `293,733,523` solo steps, **`217,267,297`** total cost units (`14,192,425` multi-bit jumps, `10,902,256` jump bulk-kills, `25,838,063` mod-3 kills).
- Compared against `[6,174,023,680, 2^36)` (`263,804,783` cost units), the `57.196B` tight ceiling saves **`46,537,486` (`17.64%`)** of total kernel verification work.
- At Wave 17B/18B's `400,000` cost units per Lean shard, a full kernel-verified `m = 74` exclusion (`≥ 75` circuits) requires **`~544` shards** (`4.79×` Wave 18B's `45.32M` cost / 114 shards).

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `exponent_pair_classification_6` | Below `6,586,818,670`, `0 < logGap S K < 6 * logGap 630138897 397573379` forces `(S, K) = A * (630138897, 397573379)` for `A ∈ {1, 2, 3, 4, 5}`. |
| `corridor73_full_6174M_to_45757M` | `CorridorEmpty73 6174023680 45757000000` (joins Wave 18A + Wave 18B certificates). |
| `seventy_four_exponents_pinned` | Every nontrivial closed path with `cs.length ≤ 74` has **`cs.length = 74 ∧ circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897`**. |
| `seventy_four_valley_profile` | All 74 valleys `≥ 6,174,023,680` and caps `≤ (3, 4, 5, 6, 7, 8, 12)` below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)`. |
| `seventy_four_low_valley_tight` | Every nontrivial 74-circuit cycle has a valley **`< 57,196,000,000`**. |
| `seventy_four_low_valley` | Every nontrivial 74-circuit cycle has a valley `< 2^36`. |
| `seventy_four_minimal_valley_window` | Minimal valley `n ∈ [6,174,023,680, 57,196,000,000)` with `n % 12 = 7 ∨ n % 12 = 11`. |
| `seventy_four_of_valley_floor_57196M` | `74`-circuit exclusion from a `57,196,000,000` valley floor. |
| `seventy_four_of_stubborn_cut` | `74`-circuit exclusion from the single stubborn determinant `2^630138897 - 3^397573379`. |

---

## Pillar 2 — Exact Exponential Chernoff Decay (`3n + 1` vs. `5n + 1` Separation)

### Algebraic Proof Without Measure Theory

For any odd multiplier `c` (`c % 2 = 1`, simultaneously covering `3n + 1` and `5n + 1`), we define elementary exact `twoVal`, `syrCVal c x = twoVal (c * x + 1)`, `syrC c x = (c * x + 1) / 2^(syrCVal c x)`, `syrCValVec`, `syrCValSum`, and the exact odd-residue count `syrShortCount c K M = #{j < 2^M : syrCValSum c (2j + 1) K ≤ M}`:

1. **Exact Syracuse Residue Bijection (`syracuse_prefix_residue_count`):** By induction on `pat`, every positive pattern `pat = (a_1, ..., a_K)` with `S = pat.sum` is realized by a UNIQUE odd residue `r < 2^{S+1}` (exact count **`1`** mod `2^{S+1}`, and **`2^{M - S}`** mod `2^{M+1}` for all `M ≥ S`, i.e., exact density `2^{-S}`).
2. **Exact Coin-Flip / Negative-Binomial Duality (`syracuse_short_sum_exact_binomial`):** Via the single-step Syracuse bijection recurrence `syrShortCount c (K + 1) M = ∑_{a=1}^{M-K} syrShortCount c K (M - a)`:
   $$\text{syrShortCount}(c, K, M) = \sum_{S = K}^{M} \binom{S - 1}{K - 1} 2^{M - S} = \sum_{j = K}^{M} \binom{M}{j}.$$
3. **Algebraic Binomial Chernoff Decay (`syracuse_short_sum_chernoff_bound`):** For any `t ≥ 1`, `add_pow` gives `t^K * ∑_{j=K}^M C(M, j) ≤ (1 + t)^M`, hence `∑_{S=K}^M C(S - 1, K - 1) 2^{-S} ≤ ((1 + t) / 2)^M / t^K`. Setting **`t = 5/3`** (`r = 3/4`) and using the exact integer certificate **`4^44 ≤ 19^17 * 3^10`** (`309,485,009,821,345,068,724,781,056 ≤ 323,611,363,565,334,784,277,512,011`), every `(K, M)` with `10^10 * M ≤ 15849625008 * K` (in fact `17 * M ≤ 27 * K`) satisfies:
   $$\sum_{S = K}^{M} \binom{S - 1}{K - 1} 2^{-S} \le \left(\frac{19}{20}\right)^K.$$
4. **Non-Decreasing / Escaping / Cycle Zero Upper Density (`escaping_and_cycle_prefix_exp_decay`, `escaping_set_zero_upper_density`):** Using `log(3 + 1 / 6174023680) < (15849625008 / 10^10) * log 2`, every odd `n` staying `≥ 6,174,023,680` with `n ≤ syrIter K n` obeys `syrValSum n K ≤ ⌊(15849625008/10^10) * K⌋` and falls into this `≤ (19 / 20)^K`-density filter (which is `< ε` for every `ε > 0` via Bernoulli's `(20/19)^K ≥ 1 + K/19`).
5. **Sharp `0` vs. `≥ 1/2` Separation on `5n + 1` (`five_n_plus_one_no_chernoff_decay`):** By exact binomial symmetry `C(2K, j) = C(2K, 2K - j)`, for EVERY `K ≥ 1`:
   $$\frac{\text{syrShortCount}(5, K, 2K)}{2^{2K}} = \frac{1}{2} + \frac{\binom{2K}{K}}{2^{2K+1}} > \frac{1}{2},$$
   and every surviving `5n + 1` class obeys exponential growth `5^K * n < 4^K * syr5Iter K n` (hence `n < syr5Iter K n`). Thus for every `ε > 0`, there exists `K ≥ 1` where `3n + 1`'s non-decreasing prefix density is `< ε` while `5n + 1`'s exponentially-growing prefix density exceeds `1/2`.

---

## Pillar 3 — Exact 2-Adic Valuation Density & Mod-4 Laws on Escaping Orbits & Cycles

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `syracuse_val_mod_four_iff` | For every odd `x`: `1 ≤ syrVal x`, `2^(syrVal x) * syr x = 3x + 1`, `syr x % 2 = 1`, **`syrVal x = 1 ↔ x % 4 = 3`**, **`2 ≤ syrVal x ↔ x % 4 = 1`**, and **`syr x = Collatz.iter (syrVal x + 1) x`**. |
| `syracuse_odd_step_valuation_identities` | Along ANY `CircuitPath x w y` (`K = circuitOdds w`, `S = circuitSteps w`, `m = w.length`): `syrIter K x = y`, **`syrValSum x K = S`**, **`countMod4Three x K = countValOne x K = K - m`**, **`countMod4One x K = countValGeTwo x K = m`**, and every `syrIter i x` (`i ≤ K`) is a frozen `Collatz.iter t x` iterate. |
| `cycle_three_mod_four_density` | On EVERY nontrivial Collatz cycle (`K = circuitOdds cs`): `15849625007 * K < 10^10 * syrValSum x K < 15849625008 * K`, **`4150374992 * K < 10^10 * countMod4Three x K`** (`> 41.5037%`), and **`10^10 * countMod4One x K < 5849625008 * K`** (`< 58.4963%`). |
| `escaping_orbit_three_mod_four_density` | On EVERY odd escaping `3n + 1` orbit `n`, for every `N_0` and `M ≥ 1`, starting at frozen iterate `x_0 = orbitValley n N_0`, there exists `K ≥ M` such that all `K` frozen odd iterates `syrIter i x_0` satisfy **`10^10 * syrValSum x_0 K < 15849625008 * K`**, **`4150374992 * K < 10^10 * countMod4Three x_0 K`** (`> 41.5037%`), and **`10^10 * countMod4One x_0 K < 5849625008 * K`** (`< 58.4963%`). |

---

## Verification & Audit

- **Lean 4 kernel verification:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave18/SeventyFourPinningAndEscapeDecay.lean`
  - **Exit status:** `0`
  - **Wall time:** `37.74 s` (target `≤ 90 s`)
  - **Peak RSS:** `7,487,696 KB` (`7.14 GiB`, target `≤ 8 GiB`)
  - **Errors / warnings / `sorry` / `admit` / `native_decide` / custom `axiom`:** `0`
  - **Axiom audit (`#print axioms` on all 19 public theorems):** every single public theorem depends ONLY on `[propext, Classical.choice, Quot.sound]`.
- **Python exact verification:** `timeout 30 /usr/bin/time -v python3 scripts/wave18_18d.py`
  - **Exit status:** `0`
  - **Wall time:** `5.11 s` (target `< 15 s`)
  - **Peak RSS:** `29,416 KB` (`28.7 MiB`, target `< 100 MiB`)
