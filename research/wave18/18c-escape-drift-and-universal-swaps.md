# Wave 18C — `3n + 1` vs. `5n + 1` Escape-Drift Separation, Universal Smooth Multi-Swap Algebra, Bařina `2^71` Raney Cascade (`1 ≤ r ≤ 43`) & Bounded-Rise Tradeoffs

## Summary

Wave 18C delivers **21 kernel-verified public theorems** in `Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean` (verified via single-file `lake env lean` in **35.83 s** wall time, **6.96 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and every public theorem audited via `#print axioms` as a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact rational/integer computation in `scripts/wave18_18c.py` (**0.008 s** runtime).

The module advances three completely orthogonal frontiers:

1. **Pillar 1 — Genuine `3n + 1` vs. `5n + 1` Escape-Drift Separation (`log₂ 3 < 2 < log₂ 5`):** proves escaping-orbit structural and density laws anchored to frozen `Collatz.iter` that strictly require `3 < 4` and strictly fail on `5n + 1` (`4 < 5`), accompanied by an arbitrary-length `⟨1, 1⟩`-only strictly increasing `5n + 1` control-map witness family.
2. **Pillar 2 — Universal Smooth Two-Circuit Multi-Swap (`t`-Swap) Algebra (`{c₁, c₂}`):** lifts Wave 17E's flat multi-swap cocycle jump and `q`-pinning from `{(1,1), (2,1)}` to arbitrary two-circuit alphabets `{c₁, c₂}`, proves an exact universal exponent law for `StandardPair`, proves automatic `{2, 3}`-cancelled S-unit reduction for every `{2, 3}`-smooth alphabet, closes single-sign non-flat smooth alphabets unconditionally for arbitrary swap counts, and delivers the **first all-`K` non-flat mixed-sign multi-swap obstruction** on `{(3, 2), (4, 2)}` (`Δ = -648`) alongside mixed-sign pinning on `{(2, 1), (1, 2)}` (`Δ = 26`).
3. **Pillar 3 — Bařina `2^71` Raney Global-Balance Cascade (`1 ≤ r ≤ 43`, `> 17.59 Trillion` Sign Classes) & Unconditional `K₀ = 190,537` Tradeoffs:** couples `barina_min_odds_all_cycles` (`K ≥ 72,057,431,991` under `RawFloor 71`) with `raney_self_damped_K_bound` to close all `2^r` sign classes for every `1 ≤ r ≤ 43` (`17,592,186,044,414` sign classes) and arbitrary-position fixed-`q` caps up to `r ≤ 686,181,561` (`q ≤ 1`), while upgrading unconditional `B`-bounded-rise and maximum-rise tradeoffs to `K₀ = 190,537` coupled with Wave 18A's density laws.

---

## Pillar 1 — Genuine `3n + 1` vs. `5n + 1` Escape-Drift Separation

Wave 17E proved that 2-adic expanding-tail aperiodicity holds identically on `5n + 1`, leaving open genuinely `3n + 1`-specific escaping-orbit obstructions that separate `3n + 1` from `5n + 1` via `log₂ 3 < 2 < log₂ 5`.

### Formalized Theorems (`Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean`)

| Theorem | Exact Statement / Mathematical Content |
| :--- | :--- |
| `k_eq_one_circuit_strictly_decreases` | For every circuit `c` with `c.rise = 1` (and any `c.fall ≥ 1`) and every `x ≥ 2`, `c.Fits x y` forces `4 * y ≤ 3 * x + 1 < 4 * x`, hence `y < x` strictly. |
| `escaping_3n1_no_bounded_rise_one` | On every odd escaping `3n + 1` orbit: (1) every non-decreasing valley pair `orbitValley n N₁ ≤ orbitValley n N₂` (`N₁ < N₂`) has an intervening rise `k_j ≥ 2`; (2) no escaping orbit can eventually use only `k_i = 1` circuits; (3) infinitely many rises `k_i ≥ 2` occur. |
| `escaping_3n1_high_rise_density_lower` | On every odd escaping `3n + 1` orbit, for every `N₀` and `M ≥ 1`, there exists `len ≥ M` such that `w = orbitSubword n N₀ len` simultaneously obeys: `10^10 * S < 15849625008 * K`, `10^10 * m < 5849625008 * K` (`m / K < 0.5850`, average rise `> 1.7095`), **`4150374992 * K < 10^10 * highRiseOdds w`** (`> 41.5037%` of all odd steps lie in rises `k_i ≥ 2`), `10^10 * riseOneCount w < 1699250016 * K + 10^10 * riseExcessAboveTwo w`, `17 * K ≤ 100 * trivCount w → 0 < riseExcessAboveTwo w`, and `70951129 * nonposDefectCount w + 170951129 * posDefectCount w < 10^8 * posDefectOdds w + 12 * K`. |
| `five_n_plus_one_one_one_strictly_increases` | On `5n + 1` (`fiveStep`, `fiveIter`), every `⟨1, 1⟩` step `FiveOneOneStep x y` (`4 y = 5 x + 1`, `x, y` odd) satisfies `fiveIter 3 x = y` and `4 x < 4 y`, hence `x < y` strictly for all `x ≥ 1`. |
| `five_n_plus_one_escape_drift_separation` | Explicit control-map witness family: for every `r ≥ 1` and `m ≥ 1`, `x_j = 2 m · 4^(r - j) · 5^j - 1` (`0 ≤ j ≤ r`) executes `r` consecutive `FiveOneOneStep` transitions (`fiveIter (3 * r) x_0 = x_r`, `4^r (x_r + 1) = 5^r (x_0 + 1)`, strictly increasing at every step, e.g. `7 → 9` and `127 → 159 → 199 → 249`), while its circuit word `⟨1, 1⟩^r` has `highRiseOdds = 0` (`0%` rises `k_i ≥ 2`), `m / K = 1` (`> 0.5850`), and `100% ≥ 17%` `(1, 1)` density with `riseExcessAboveTwo = 0` — simultaneously violating every `3n + 1` escaping-orbit density law. |

---

## Pillar 2 — Universal Smooth Two-Circuit Multi-Swap (`t`-Swap) Algebra (`{c₁, c₂}`)

Building on Wave 16B's `StandardPair [c₁] [c₂] u v` and `cocycleDet`, we lift Wave 17E's flat multi-swap algebra to arbitrary two-circuit alphabets `{c₁, c₂}`:

1. **Universal Exact-Exponent Law (`standardPair_det_exact_exponents`):** For any two seed words `u₀, v₀` and any `StandardPair u₀ v₀ u v`:
   $$\operatorname{cocycleDet}(u, v) = 2^{S(v) - S(v_0)} \cdot 3^{K(u) - K(u_0)} \cdot \operatorname{cocycleDet}(u_0, v_0).$$
   This eliminates existential exponent quantification (`∃ X Y`) from Wave 16B's `standardPair_det_smooth` and pins the exact `u`- and `v`-side exponents universally as `X_u = S(u ++ v) - S([c₂])`, `Y_u = K(u) - K([c₁])`, `X_v = S(v) - S([c₂])`, `Y_v = K(u ++ v) - K([c₁])`.
2. **Universal `t`-Swap Jump & `q`-Pinning (`universal_multi_swap_defectZ_jump`, `universal_multi_swap_exact_u_v_identities`, `universal_multi_swap_cycle_q_pinning`):** For any chain `steps` of `t` adjacent `c₁ c₂ ↔ c₂ c₁` swaps transforming `w₀ = u ++ v` into `w`:
   $$\operatorname{defectZ}(w) = \operatorname{defectZ}(w_0) + \Delta \cdot \operatorname{univSwapSum}(\text{steps}), \qquad \Delta = \operatorname{cocycleDet}([c_1], [c_2]),$$
   and on any closed cycle `CircuitPath x w x`:
   $$D_Z(w_0) \mid \Delta \cdot \bigl(D_Z(u)\,\operatorname{univSwapSum} - 2^{X_u} 3^{Y_u}\bigr), \qquad D_Z(w_0) \mid \Delta \cdot \bigl(D_Z(v)\,\operatorname{univSwapSum} + 2^{X_v} 3^{Y_v}\bigr).$$
3. **Automatic `{2, 3}`-Smooth S-Unit Cancellation (`universal_smooth_multi_swap_sunit_reduction`):** Whenever `oddCoprime3 |Δ| = 1`, `IsCoprime Δ (cutDen w₀)` holds automatically, cancelling `Δ` and yielding exact divisibility `cutDen w₀ ∣ (D_Z(v) * univSwapSum + 2^{X_v} * 3^{Y_v})` and exact `q_u, q_v` pinning `Δ * q_v = (x - 1) * D_Z(v) - defectZ(v)`.

### Concrete Smooth & Mixed-Sign Non-Flat Applications

| Alphabet `{c₁, c₂}` | `Δ` | `oddCoprime3` | `defectZ` signs | `cutDenZ` signs | Proved Multi-Swap Obstruction |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `{(1,1), (1,2)}` | `4` | `1` | `(0, -4)` | `(+1, +5)` | `smooth_nonflat_alphabet_sign_obstructions`: all words / all `t`-swaps force `x = 1`. |
| `{(1,1), (2,2)}` | `2` | `1` | `(0, -2)` | `(+1, +7)` | `smooth_nonflat_alphabet_sign_obstructions`: all words / all `t`-swaps force `x = 1`. |
| `{(1,1), (1,3)}` | `12` | `1` | `(0, -12)` | `(+1, +13)` | `smooth_nonflat_alphabet_sign_obstructions`: all words / all `t`-swaps force `x = 1`. |
| `{(2,1), (3,1)}` | `-36` | `1` | `(+6, +30)` | `(-1, -11)` | `smooth_nonflat_alphabet_sign_obstructions`: no positive cycle exists on any nonempty word / `t`-swap. |
| `{(3,2), (4,2)}` | `-648` | `1` | `(+14, +82)` | `(+5, -17)` | **`mixed_sign_smooth_32_42_multi_swap_obstruction`:** exact smooth `q_v`-pinning (`6174023679 * (3^{K(v)} - 2^{S(v)}) < 648 * q_v`) AND **all-`K` Band-Strip `t`-swap size bound** (`112 l_n u_d m ≤ 6642 l_d u_d K(v) + 64 u_n l_d t` via T13, and `≤ 81 l_d u_d K(v)^9 + 64 u_n l_d t` for all `K → ∞` via Padé!). |
| `{(2,1), (1,2)}` | `26` | `13` | `(+6, -4)` | `(-1, +5)` | **`mixed_sign_21_12_multi_swap_obstruction`:** exact `2`-cancelled divisibility modulo `cutDen w₀`, conditional `13 ∤ cutDen w₀` pinning (`6174023679 * D_Z(v) ≤ 26 * q_v` when `D_Z(v) > 0, defectZ(v) ≤ 0`), plus 9-decimal alphabet ratio pinning `8 * count(1,2) < count(2,1)` and `m ≥ 95,269`. |

---

## Pillar 3 — Bařina `2^71` Raney Cascade (`1 ≤ r ≤ 43`) & Unconditional `K₀ = 190,537` Tradeoffs

### Bařina `2^71` (`RawFloor 71`) Raney Global-Balance Cascade

Using Wave 15D's `barina_min_odds_all_cycles` (`K₀ = 72,057,431,991` under `RawFloor 71`) together with `83 * 72,057,431,991 = 5,980,766,855,253 < 2^43` (`master_two_regime_contradiction_barina`) and Wave 17D's self-damped Raney bound (`raney_self_damped_K_bound`):

- **`raney_all_sign_classes_no_cycle_of_barina` (`R_71 = 43`):** Under `RawFloor 71`, every nontrivial Collatz cycle has at least `44` nontrivial perturbations (`r ≥ 44`), closing **all `2^r` sign classes for every `1 ≤ r ≤ 43`** — a total of **`17,592,186,044,414` sign classes (`> 17.59 trillion`)**, over `67,108,864×` Wave 17D's unconditional `r ≤ 17` (`262,142` classes). At `r = 43` (`C = 7`), `43 * raneySD_A 43 43 + raneySD_B 43 43 7 ≈ 49.904B < 72.057B` (margin `22.153B`), while `r = 44` reaches `79.117B ≥ 72.057B`.
- **`raney_fixed_q_caps_of_barina`:** Under `RawFloor 71`, arbitrary-position fixed-`q` caps jump by `> 215,000×` over Wave 17D:
  - `q ≤ 1` (`C = 2`): **`r ≤ 686,181,561`** (note: `lg(83 K₀) ≈ 42.44` increases the slope from `24` to `43`, so the exact self-damped `q ≤ 1` threshold is `686.18M`, not `> 10^9`),
  - `q ≤ 2` (`C = 3`): **`r ≤ 426,260,553`**,
  - `q ≤ 3` (`C = 3`): **`r ≤ 270,088,774`**,
  - `q ≤ 4` (`C = 4`): **`r ≤ 167,097,167`**,
  - `q ≤ 5` (`C = 4`): **`r ≤ 105,586,215`**.
- **Honest Structural Limitation (Wave 16D Lesson):** Because `raneySD_A r r` grows exponentially as `(65/41)^r`, the closed perturbation count `R_71 = 43` scales only logarithmically (`O(log K₀)`) in `K₀ = 72.057B`. It remains `o(K₀)` and is structurally blind to linear-density corridors where `r = Θ(K)`.

### Unconditional `K₀ = 190,537` Bounded-Rise & Maximum-Rise Tradeoffs

- **`bounded_rise_no_cycle_unconditional_190537`:** Upgrades Wave 15D's `79,335 ≤ B * m` by `2.40×` to **`190,537 ≤ B * m`**, and for `B = 2` couples `K₀ = 190,537` with Wave 18A's `cycle_circuit_density_upper` to force **`m ≥ 95,269`**, `m_2 > 0.4150374992 * K`, and **`highRiseOdds > 0.8300749984 * K`** (`> 83.0074%` of all odd steps in any `B = 2` cycle lie in rise-2 circuits).
- **`max_rise_lower_bound_of_small_m`:** Proves the universal unconditional tradeoff `∃ c ∈ w, 190537 ≤ c.rise * w.length` (`max_rise ≥ ⌈190,537 / m⌉`), paired with `4150374992 * K < 10^10 * highRiseOdds w` and concrete milestones:
  - `m ≤ 95,268 ⇒ ∃ c ∈ w, c.rise ≥ 3`,
  - `m ≤ 10,000 ⇒ ∃ c ∈ w, c.rise ≥ 20`,
  - `m ≤ 1,000 ⇒ ∃ c ∈ w, c.rise ≥ 191`,
  - `m ≤ 73 ⇒ ∃ c ∈ w, c.rise ≥ 2,611`,
  - plus under `RawFloor 71`: `∃ c ∈ w, 72057431991 ≤ c.rise * w.length`.

---

## Verification & Audit Record

- **Lean module:** `Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean`
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean`
  - Result: **exit 0**, **35.83 s** wall time, **6.96 GiB** (`7,300,564 KiB`) peak RSS, **0 errors**, **0 warnings**.
  - Public theorems: **21** — every theorem audited via EOF `#print axioms`; all axioms are subsets of `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, zero custom axioms.
- **Verification script:** `scripts/wave18_18c.py`
  - Command: `timeout 30 python3 scripts/wave18_18c.py`
  - Result: **exit 0**, **0.008 s** wall time, exact `int`/`Fraction` verification of all constants and witness chains.
