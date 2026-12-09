# Wave 13F (Post-Pivot Divergence & Carry-Automaton Forcing XVIII): Horizon-to-Base-6 Carry Coupling, Budget Conservation & Wavefront Exhaustion

## Status & Verification
- **Counterexample found: NO.** All **25,051** replayed starts (`scripts/wave13_13f.py --quick`, 37.9s, 40 MB RSS, exact integer arithmetic only) crossed below $2^{71}$ and reached `1`.
- **Lean module:** [`Collatz/Wave13/CarryAutomatonAndDriftForcing.lean`](../../Collatz/Wave13/CarryAutomatonAndDriftForcing.lean) — **71 public theorems** (`1,111` lines), independently audited via `lake env lean` (`AUDIT_13F_EXIT=0`, **8.8s** wall time, peak RSS **6.51 GiB**, zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide` / monolithic `import Mathlib`). All 71 EOF `#print axioms` lines depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Pillar 1 — Exact Horizon-to-Base-6 Carry Coupling & Budget Conservation (Lean 4)
- **General `p`-adic & Base-6 light cone:** `sharp_cap_general`, **`padic_lightcone`** ($\lfloor T^t(n) / p^K \rfloor = \lfloor n / 2^t \rfloor$ and $T^t(n) \bmod p^K = T^t(n \bmod 2^t)$), `ternary_lightcone`, **`base6_lightcone_from_ternary`**, `mersenne_cap`, `mersenne_cap_eq`.
- **Exact Base-6 decomposition of the horizon state:** **`horizon_base6_coupling`**, `horizon_mixed_radix`, `horizon_prefix`, `horizon_injected`, `horizon_digit` prove that for $n = 2^B m + s$ ($s < 2^B$ with $K$ odd steps),
  $$T^B(2^B m + s) = 6^K \lfloor m / 2^K \rfloor + \big(3^K (m \bmod 2^K) + T^B(s)\big)$$
  with the injected lower bracket strictly below $6^K$.
- **Exact information-theoretic budget conservation (`two_zone_steering`, `budget_conservation`):**
  - `post_horizon_word_class`, `post_horizon_word_card`, `post_horizon_streak_card`, `post_horizon_streak_exact` ($v_2(3^K m + T^B(s) + 1)$) prove that for EVERY odd $p$, EVERY shadow $s$, and EVERY post-horizon parity word of length $j$, the realizing multipliers $m$ form **exactly one residue class modulo $2^j$**.
  - `prefix_parity_blind`, `prefix_passes_through`, `streak_drains_prefix`, **`two_zone_steering`**, and **`budget_conservation`** prove that coordinating the high Base-6 prefix $P$ with a low $2$-adic shadow **cannot cheat the bit-cost budget**: each forced post-horizon odd step still costs 1 bit of $m$ and drains 2 bits of the Base-6 prefix $P$.
  - Kernel-checked $> 2^{71}$ worked instances: **`worked_two_zone`** ($n_0 = 76{,}588{,}719{,}655{,}003{,}305{,}537{,}151$, 77 bits, drops $< 2^{71}$ at step 237, reaches 1 at step 542) and **`worked_two_zone_neg_five`** (77 bits, reaches 1 at step 437).

---

## Pillar 2 — Adversarial Base-6 Wavefront, Two-Zone Carry Renewal & Coalescence-Evasion Census
- **All-fives collapses straight into Mersenne cores:** `6^D - 1` landed on the **identical** $2^{71}$ floor value as Mersenne `2^{2D} - 1` in **46/46** cases (`32·6^D - 1` also hit Mersenne floor values in `46/47` cases; hybrid `m = 6^{L//8} - 1` hit `59/60`).
- **Coalescence evasion works, but does not beat Mersenne's deterministic rate:** Fresh odd-digit Base-6 starts, `(135)*`, `all-threes`, `all-ones`, and two-zone `gap | steer | fresh odd-digit prefix` starts gave **0/47 to 0/60** Mersenne-floor collisions (58/58 distinct clusters for two-zone fresh prefixes!), yet averaged `0.220` gain/bit and `1.498` glide/bit vs. Mersenne's `0.585` gain/bit.
- **Best 72-bit luck records across all 25,051 replayed starts:**
  - Best peak gain/bit: **`0.6177/bit`** (`n_0 = 4550869409059376726015`, 72 bits, peak `+44.44` bits at step 141, drops $< 2^{71}$ at step 290, hits `1` at step 535).
  - Best glide/bit: **`6.350/bit`** (`n_0 = 2387477221986202025983`, 72 bits, glide 451 steps, drops $< 2^{71}$ at step 451, hits `1` at step 775).

---

## Pillar 3 — Quantitative Base-6 Wavefront Exhaustion & Controls (Lean 4)
- **Exact exhaustion bounds:** `undrained_iff`, `base6_drain`, `full_exhaustion`, `exhaustion_general`, **`wavefront_exhaustion`** ($106 t < 65 L$ for undrained Base-6 wavefront on $n < 2^L$), **`wavefront_exhaustion_3n_minus_1`**, and **`wavefront_exhaustion_5n_plus_1`** ($103 t < 72 L$).
- **Exact Base-6 digit-block dynamics:** `allFives_lifetime`, **`allFives_crash`** ($T^{D+3}(6^D - 1) = (9^D - 1)/8$), `odd_digit_block_streak_le`, `threes_block_one_step`, `ones_block_two_steps`, `allFives_prefix_state`, and **`allOnes_decay`** (proving Base-6 all-ones is a forced descending wavefront!).
- **Control separation:** **`control_exhausted_yet_persistent`** vs. **`collatz_exhausted_cycle_contracts`** contrasts exhausted wavefront persistence on control maps against contraction on `3n+1`.

## Wave 14 Implications
- Together with Wave 12F and Wave 13D, deterministic $2$-adic shadow chaining and high-bit Base-6 wavefront steering are both **strictly budget-conserved** (1 bit of input per steered step). Any future divergence-side attack must target *unsteered* carry correlation rather than prefix/wavefront engineering.
