# Wave 19G — Full Eliahou (1993) / Hercher (2023) Frozen-`Collatz.iter` Cycle-Length & Convergent-Decomposition Theorems + Universal Böhm–Sontacchi `3n + d` Realization Atlas

## Summary

Wave 19G delivers **15 kernel-verified public theorems** in `Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **20.06 s** wall time, **7.35 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all **15/15** public theorems audited via `#print axioms` as subsets of `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` arithmetic verification in `scripts/wave19_19g.py` (**0.055 s** wall time, **12.00 MiB** peak RSS).

Built directly on frozen `Collatz.Statement` (`Collatz.iter`) with only two targeted imports (`Collatz.Wave17.OddFloor190537AndSeventyThree` and `Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi`; zero monolithic `import Mathlib`), Wave 19G establishes two completely orthogonal landmark pillars with **zero flatness or circuit-count hypotheses**:

1. **Pillar 1 — Full Eliahou (1993) & Hercher (2023) Cycle-Length, Maximum-Element & Unimodular Convergent-Decomposition Theorems Directly on Frozen `Collatz.iter`:**
   - **Exact Frozen-Orbit Product & Eliahou Window (`frozen_cycle_exact_step_ratio_and_min`):** For EVERY nontrivial periodic orbit of frozen `Collatz.iter` (`IsNontrivialFrozenCycle n L`, equivalent to `1 ≤ L ∧ Collatz.iter L n = n ∧ n ∉ {0, 1, 2, 4}`, and automatically satisfied by every odd periodic point `n > 1`), letting `K = oddCount L n` and `S = evenCount L n` (`K + S = L`):
     $$2^S \prod_{i \in \mathrm{odds}} x_i = \prod_{i \in \mathrm{odds}} (3 x_i + 1), \qquad 3^K < 2^S, \qquad 2^S x_{\min}^K < (3 x_{\min} + 1)^K,$$
     $$0 < S \ln 2 - K \ln 3 < \frac{K}{3 x_{\min}},$$
     where `x_min` is the unique orbit minimum (odd, `≥ 6,174,023,681`), together with an exact zero-loss bridge to `CircuitPath x_min cs x_min` matching `circuitOdds cs = K`, `circuitSteps cs = S`, and `circuitTicks cs = L`.
   - **100% Unconditional Cycle-Length & Orbit-Maximum Theorem (`unconditional_frozen_cycle_length_ge_492531`):** With zero external axioms, EVERY nontrivial frozen `Collatz.iter` cycle (minimal period or any positive period) satisfies:
     - `x_min ≥ 6,174,023,681 > 6,174,023,680`,
     - `K ≥ 190,537` odd steps,
     - `S ≥ 301,994` even halving steps,
     - **`L = K + S ≥ 492,531`** total frozen `Collatz.iter` steps,
     - **`x_max ≥ 6,174,404,753`** (via `≥ 190,537` pairwise-distinct odd orbit elements `≥ 6,174,023,681`).
   - **Eliahou (1993) / Hercher (2023) Landmark under Bařina's `2^71` Floor (`eliahou_hercher_barina_cycle_length_ge_186_billion`):** Assuming ONLY `RawFloor 71` (proved equivalent to Bařina's descent floor `DescentFloor 71` in `rawFloor_iff_descentFloor`), EVERY nontrivial frozen `Collatz.iter` cycle satisfies:
     - `x_min ≥ 2^71 + 1 > 2^71`,
     - `K ≥ 72,057,431,991` (`= q_{21} + q_{22}` — over 72 billion odd steps),
     - `S ≥ 114,208,327,604` (`= p_{21} + p_{22}` — over 114 billion halvings),
     - **`L = K + S ≥ 186,265,759,595`** (**over 186.26 billion** frozen `Collatz.iter` steps),
     - **`x_max ≥ 2^71 + 144,114,863,980`** (in fact `≥ 2^71 + 144,114,863,981`).
   - **Exact Unimodular Convergent-Lattice Decompositions (`eliahou_convergent_decomposition_below_q23`, `unconditional_convergent_decomposition_below_q15`):**
     - Under `RawFloor 71`, EVERY nontrivial cycle with `K < q_{23} = 137,528,045,312` MUST have **uniquely** `(a, b) = (1, 1)` in the unimodular basis `(q_{21}, p_{21}) = (6586818670, 10439860591)`, `(q_{22}, p_{22}) = (65470613321, 103768467013)`, pinning `(K, S) = (72057431991, 114208327604)` and `L = 186,265,759,595`.
     - 100% unconditionally, EVERY nontrivial cycle with `K < q_{15} = 10,781,274` satisfies `(K, S) = a · (190537, 301994) + b · (111202, 176251)` with **`1 ≤ a ≤ 135`**, **`-a ≤ b ≤ 0`**, and `a + b = 0 → 3 ≤ a` (equivalently `K = u · 190537 + v · 79335`, `S = u · 301994 + v · 125743` with `u, v ∈ ℕ`, `u + v ≤ 135`).

2. **Pillar 2 — Universal Böhm–Sontacchi `3n + d` Realization Theorem & Kernel-Verified 25-Cycle Primitive Atlas:**
   - **Odd-Factor Dilation Invariance & Exact Bijection (`TD_dilation_invariance`, `TD_iter_eq_collatzD_iter`, `TD_cycle_bohm_sontacchi_identity`):** For odd `c, d`, `TD_iter (c · d) k (c · n) = c · TD_iter d k n` and `collatzD_iter (c · d) k (c · n) = c · collatzD_iter d k n`, preserving all parity words; every primitive (`Nat.gcd x d = 1`) `TD_iter d` cycle satisfies `(2^L - 3^k) · x = d · wordBohmNum w` and uniquely recovers `reducedBohmMod w = d` and `reducedBohmStart w = x`.
   - **Universal Realization Theorem (`every_bohm_word_realizes_3n_plus_d_cycle`):** Every nonempty binary word `w` with `k = w.count true ≥ 1` and `3^k < 2^w.length` realizes an exact integer cycle of `3n + d` at `d = 2^L - 3^k`, `x = wordBohmNum w`, and dividing by `g = Nat.gcd x d` yields a **primitive (`Nat.gcd x' d' = 1`)** cycle of `3n + d'` with the exact same parity word `w`.
   - **Exact Reduced-Modulus Equivalence (`collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one`, `collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one`):** Frozen `Collatz.iter` has no nontrivial cycle if and only if every non-trivial positive binary word has `reducedBohmMod w > 1`.
   - **25-Cycle Primitive `3n + d` Atlas & `d = 1` vs `d = 5` Phase Transition (`three_n_plus_d_primitive_cycle_atlas`, `phase_transition_d1_vs_d5`):** Full pure-kernel certification of **25 primitive cycles** across `d ∈ {5, 7, 11, 13, 17, 19, 23, 25}` (5 disjoint cycles at `d = 5`, 1 at `d = 7`, 2 at `d = 11`, 9 at `d = 13`, 2 at `d = 17`, 1 at `d = 19`, 3 at `d = 23`, 2 at `d = 25`), contrasting sharply with `d = 1`.

---

## Pillar 1 — Eliahou (1993) & Hercher (2023) Frozen-`Collatz.iter` Cycle Bounds

### Proof Architecture

1. **Direct Frozen-`Collatz.iter` Cycle Product Identity (`frozen_cycle_exact_step_ratio_and_min`):**
   Inducting on `t` tracks `2^(evenCount t n) · ∏_{i < t} iter (i+1) n = (∏_{even} x_i) · (∏_{odd} (3 x_i + 1))` directly in `ℕ`. On a periodic orbit (`iter L n = n`), the cyclic product shift cancels `∏_{even} x_i > 0` to yield the exact natural-number identity
   $$2^S \prod_{i \in \mathrm{odds}} x_i = \prod_{i \in \mathrm{odds}} (3 x_i + 1).$$
   Since every `x_i ≥ x_min ≥ 3` gives `x_min (3 x_i + 1) ≤ (3 x_min + 1) x_i` and coprimality `gcd(x_min, 3 x_min + 1) = 1` rules out equality `2^S x_min^K = (3 x_min + 1)^K`, we obtain the strict integer bound `2^S · x_min^K < (3 x_min + 1)^K`, hence `0 < S ln 2 - K ln 3 < K / (3 x_min)` via `ln(1 + t) < t`. Passing through `periodic_circuit_decomposition` proves `oddCount L n = circuitOdds cs` and `evenCount L n = circuitSteps cs` with zero loss.

2. **Minimal-Period Distinctness & Orbit-Maximum Pigeonhole Bound:**
   Extracting the minimal period `L_min ≤ L` via `Nat.find` ensures `i ↦ iter i n` is injective on `Finset.range L_min`. Since every odd orbit element is odd and `≥ X_odd` (`6,174,023,681` unconditionally, `2^71 + 1` under `RawFloor 71`), the injective map `i ↦ (iter i n - X_odd) / 2` forces at least one odd orbit element `≥ X_odd + 2 (K_min - 1)`:
   - Unconditional (`K_min ≥ 190,537`): `6,174,023,681 + 2 · 190,536 = 6,174,404,753`.
   - Under `RawFloor 71` (`K_min ≥ 72,057,431,991`): `(2^71 + 1) + 2 · 72,057,431,990 = 2^71 + 144,114,863,981 > 2^71 + 144,114,863,980`.

3. **Unimodular Convergent-Lattice Arithmetic (Pure Exact Rational Enclosures):**
   Using the 26-digit kernel-certified enclosure `log23_enclosure_26` from `EffectiveLinearFormsAndPade.log_two_three_enclosure 29 34 25`:
   - **Bařina `2^71` basis `(q_{21}, p_{21}) = (6586818670, 10439860591)`, `(q_{22}, p_{22}) = (65470613321, 103768467013)` (`det = +1`):**
     With `g_{21} = p_{21} ln 2 - q_{21} ln 3 > 101230 / 10^16` and `g_{22} = q_{22} ln 3 - p_{22} ln 2 ∈ (46108 / 10^16, 46126 / 10^16)`:
     - `b ≤ 0` forces `a ≥ 1`, `K ≤ a · q_{21}`, and `gap / a > g_{21} > q_{21} / (3 · 2^71)`, contradiction.
     - `b ≥ 1` and `gap > 0` forces `a ≥ 1`, immediately yielding `K ≥ q_{21} + q_{22} = 72,057,431,991` and `S ≥ p_{21} + p_{22} = 114,208,327,604`.
     - Below `q_{23} = q_{21} + 2 q_{22} = 137,528,045,312`, `b ≥ 2` is impossible so `b = 1`; and `a ≥ 2` fails because `a · g_{21} - g_{22} > (a · q_{21} + q_{22}) / (3 · 2^71)` (positive slope and strictly positive at `a = 2`), pinning `(a, b) = (1, 1)` uniquely!
   - **Unconditional basis `(q_{13}, p_{13}) = (190537, 301994)`, `(q_{12}, p_{12}) = (111202, 176251)` (`det = +1`):**
     With `g_{12} > 55 · g_{13}`, `b ≥ 1` forces `a ≥ 56` and `K ≥ 56 · 190537 + 111202 = 10,781,274 = q_{15}`, so `b ≤ 0`. Combining `c = -b ≥ 0` with Wave 17D's sharp `2 / (7 · 6174023680 - 1)` gap bound yields `1000 c < 1001 a`, forcing `a ≤ 136`, hence `c ≤ a`, hence `a ≤ 135`.

### Pillar 1 Summary Table

| Regime | Floor Hypothesis | Min Element `x_min` | Odd Steps `K` | Halvings `S` | Total Period `L = K + S` | Orbit Max `x_max` | Unique/Lattice Window |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Unconditional** | None (Wave 17D `6,174,023,680`) | `≥ 6,174,023,681` | `≥ 190,537` | `≥ 301,994` | **`≥ 492,531`** | `≥ 6,174,404,753` | Below `q_{15} = 10,781,274`: `1 ≤ a ≤ 135, -a ≤ b ≤ 0` |
| **Bařina `2^71`** | `RawFloor 71` (`↔ DescentFloor 71`) | `≥ 2^71 + 1` | `≥ 72,057,431,991` | `≥ 114,208,327,604` | **`≥ 186,265,759,595`** | `≥ 2^71 + 144,114,863,980` | Below `q_{23} = 137,528,045,312`: **unique** `(a, b) = (1, 1)` |

---

## Pillar 2 — Universal Böhm–Sontacchi `3n + d` Realization & Primitive Cycle Atlas

### Algebraic Architecture

For every nonempty binary word `w : List Bool` with `k = w.count true ≥ 1` and `3^k < 2^L` (`L = w.length`), setting `d := 2^L - 3^k` (odd, `≥ 1`) and `x := wordBohmNum w` (`≥ 1`), direct algebraic check on both head bits `b ∈ {false, true}` proves
$$\mathrm{TD}_d(\mathrm{wordBohmNum}(b :: w)) = \mathrm{wordBohmNum}(w ++ [b]),$$
so `TD_iter d t x = wordBohmNum (w.rotate t)` is an exact integer cycle of `3n + d` realizing parity word `w`. Dividing by the odd factor `g = gcd(x, d)` via `TD_dilation_invariance` produces a **primitive (`gcd(x', d') = 1`)** cycle of `3n + d'` with `d' = reducedBohmMod w` and `x' = reducedBohmStart w` realizing the exact same parity word `w`.

Conversely, for any odd `d`, every primitive cycle `TD_iter d L x = x` (`gcd(x, d) = 1`) satisfies `(2^L - 3^k) x = d · wordBohmNum w`, which by uniqueness of reduced fractions forces `reducedBohmMod w = d` and `reducedBohmStart w = x`. Specializing to `d = 1` yields the sharp equivalence: frozen `Collatz.iter` has no nontrivial cycle if and only if every non-trivial positive binary word has `reducedBohmMod w > 1`.

### Kernel-Verified Primitive `3n + d` Cycle Atlas (`three_n_plus_d_primitive_cycle_atlas`)

Every entry below is kernel-certified in Lean (pure `decide`, zero `native_decide`) for exact odd modulus `d`, primitivity `gcd(x_min, d) = 1`, exact compressed period `L_T`, exact uncompressed period `L_raw = L_T + k`, exact minimality of `L_T` and `x_min`, exact Böhm–Sontacchi recovery `reducedBohmMod w = d` & `reducedBohmStart w = x_min`, and pairwise orbit disjointness across all cycles sharing a modulus `d`:

| Modulus `d` | # Disjoint Primitive Cycles | `x_min` | `L_T` | `k` | `L_raw` | `2^{L_T} - 3^k` | `gcd(wordBohmNum w, 2^{L_T}-3^k)` | Parity Word `w` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`1`** | `1` (trivial only below `492,531` / `186.26B`) | `1` | `2` | `1` | `3` | `1` | `1` | `10` |
| **`5`** | **`5`** | `1` | `3` | `1` | `4` | `5` | `1` | `100` |
| | | `19` | `5` | `3` | `8` | `5` | `1` | `11100` |
| | | `23` | `5` | `3` | `8` | `5` | `1` | `11010` |
| | | `187` | `27` | `17` | `44` | `5,077,565` | `1,015,513` | `111111011101101001011110000` |
| | | `347` | `27` | `17` | `44` | `5,077,565` | `1,015,513` | `111110011111010100011011010` |
| **`7`** | **`1`** | `5` | `4` | `2` | `6` | `7` | `1` | `1100` |
| **`11`** | **`2`** | `1` | `6` | `2` | `8` | `55` | `5` | `110000` |
| | | `13` | `14` | `8` | `22` | `9,823` | `893` | `11101011100100` |
| **`13`** | **`9`** | `1` | `4` | `1` | `5` | `13` | `1` | `1000` |
| | | `131` | `24` | `15` | `39` | `2,428,309` | `186,793` | `111100111111011011010000` |
| | | `211` | `8` | `5` | `13` | `13` | `1` | `11111000` |
| | | `227` | `8` | `5` | `13` | `13` | `1` | `11110100` |
| | | `251` | `8` | `5` | `13` | `13` | `1` | `11101100` |
| | | `259` | `8` | `5` | `13` | `13` | `1` | `11110010` |
| | | `283` | `8` | `5` | `13` | `13` | `1` | `11101010` |
| | | `287` | `8` | `5` | `13` | `13` | `1` | `11011100` |
| | | `319` | `8` | `5` | `13` | `13` | `1` | `11011010` |
| **`17`** | **`2`** | `1` | `7` | `2` | `9` | `119` | `7` | `1010000` |
| | | `23` | `31` | `18` | `49` | `1,760,063,159` | `103,533,127` | `1110110100111101010111000110010` |
| **`19`** | **`1`** | `5` | `11` | `5` | `16` | `1,805` | `95` | `11101000100` |
| **`23`** | **`3`** | `5` | `5` | `2` | `7` | `23` | `1` | `11000` |
| | | `7` | `5` | `2` | `7` | `23` | `1` | `10100` |
| | | `41` | `43` | `26` | `69` | `6,254,227,193,879` | `271,922,921,473` | `1111110111010111100010101111010000111001010` |
| **`25`** | **`2`** | `7` | `16` | `8` | `24` | `58,975` | `2,359` | `1111101000011000` |
| | | `17` | `8` | `4` | `12` | `175` | `7` | `10110100` |

Note the striking algebraic structure at `d = 13`: since `2^8 - 3^5 = 13` is prime, all `C(8, 5) / 8 = 7` cyclic necklaces of length `8` with `5` ones realize 7 pairwise-disjoint primitive cycles (`x_min ∈ {211, 227, 251, 259, 283, 287, 319}`), alongside `x_min = 1` (`2^4 - 3^1 = 13`) and the high-GCD reduced cycle `x_min = 131` (`2^24 - 3^15 = 13 · 186,793`).

---

## Complete Public Theorem & Axiom Audit (`15 / 15` Clean)

| # | Public Theorem | Axioms (`#print axioms`) |
| :-: | :--- | :--- |
| 1 | `rawFloor_iff_descentFloor` | `[propext, Quot.sound]` |
| 2 | `nontrivial_frozen_cycle_of_odd_gt_one` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `frozen_cycle_exact_step_ratio_and_min` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `unconditional_frozen_cycle_length_ge_492531` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `eliahou_hercher_barina_cycle_length_ge_186_billion` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `eliahou_convergent_decomposition_below_q23` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `unconditional_convergent_decomposition_below_q15` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `TD_dilation_invariance` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `TD_iter_eq_collatzD_iter` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `TD_cycle_bohm_sontacchi_identity` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `every_bohm_word_realizes_3n_plus_d_cycle` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `collatz_no_nontrivial_cycle_iff_reduced_bohm_modulus_gt_one` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `collatz_no_nontrivial_odd_cycle_iff_reduced_bohm_modulus_gt_one` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `three_n_plus_d_primitive_cycle_atlas` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `phase_transition_d1_vs_d5` | `[propext, Classical.choice, Quot.sound]` |

## Verification Metrics

- **Lean module:** `Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean`
  - Single-file `lake env lean` inside `MemoryMax=12G`: **20.06 s** wall time, **7.35 GiB** (`7,709,788 KiB`) peak RSS, exit status `0`, zero warnings.
- **Exact Python script:** `scripts/wave19_19g.py`
  - `timeout 30 python3 scripts/wave19_19g.py`: **0.055 s** wall time, **12.00 MiB** peak RSS, exit status `0`.
