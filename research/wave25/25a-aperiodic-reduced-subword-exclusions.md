# Wave 25A — Universal `gcd(|D(T)|, C(T))` Reduced-Subword Cancellation & Exponential Aperiodic (`w(ε) ++ w(¬ε)` / Cube-Free Thue–Morse) Cycle Exclusions

## Executive Summary

Wave 24B (`Collatz/Wave24/NonFlatSBDescentAndGeneralCycles.lean`) excluded cycles containing an `O(log K)` Christoffel subword (`143..640` odd steps), and Wave 24D (`Collatz/Wave24/UniversalPeriodicSubwordExclusions.lean`) excluded cycles containing an `O(log K)` periodic power `p^L` (`28..56` odd steps) across all signatures `(K, S)`. The uncovered frontier was **completely aperiodic cycles** avoiding both Christoffel subwords and periodic powers `p^L`.

Wave 25A (`Collatz/Wave25/AperiodicReducedSubwordExclusions.lean`, 58 public theorems, zero `sorry`, zero `native_decide`, zero warnings, strict `[propext, Classical.choice, Quot.sound]` axiom audit) crosses that frontier with a **universal reduced-subword cancellation engine** that works for **ANY** nonempty circuit word `T` — periodic or completely aperiodic — whenever `g = gcd(|D(T)|, C(T))` is large, and deploys it to ban **exponentially large (`2^M`) families of strictly aperiodic, non-Christoffel, non-flat, cube-free (including Thue–Morse) subwords `T` of length `O(log K)`** across **every** signature `(K, S)` in `ℕ` (convergent, semiconvergent, and non-convergent), anchored directly to frozen `Collatz.iter`.

---

## Pillar 1 — Universal Reduced-Subword Cancellation Engine

For ANY circuit word `T : List Circuit` and ANY reduced pair `(D₀, C₀ : ℤ)` arising from a common factor `g` with `cutDenZ T = g * D₀` and `(circuitOffset T : ℤ) = g * C₀`:

1. **Exact Reduced-Subword Elimination (`reduced_subword_exact_elim`, `reduced_subword_exact_elim_prefix`):**
   Defining `reducedResidue D₀ C₀ w := D₀ * circuitOffset w - C₀ * cutDenZ w`, the common factor `g` cancels **identically in `ℤ` with zero `gcd(g, D(w))` loss**:
   - `reducedResidue D₀ C₀ (X' ++ T) = 3^(circuitOdds T) * reducedResidue D₀ C₀ X'`
   - `reducedResidue D₀ C₀ (T ++ X') = 2^(circuitSteps T) * reducedResidue D₀ C₀ X'`
   Wave 24D's periodic cancellation (`wordPow p L`) is recovered as the special case `g = geomPow (2^S(p)) (3^K(p)) L`, `D₀ = cutDenZ p`, `C₀ = circuitOffset p` (`wordPow_reduced_factor`).
2. **Closed-Cycle Equation & Universal Divisibility (`reduced_subword_cycle_equation`, `reduced_subword_cycle_dvd`):**
   On any rotation `DPath d x (A ++ T ++ B) x` (`A ++ T ++ B ≠ []`), since `IsCoprime (cutDenZ w) (3^(circuitOdds T))`:
   `cutDenZ (A ++ T ++ B) ∣ d * reducedResidue D₀ C₀ (B ++ A)`.
3. **Three-Regime Non-Vanishing (`reduced_subword_residue_ne_zero`):**
   - **Regime 1 (Expanding `D₀ < 0 < C₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on every `DPath d x (X' ++ T) x` (`0 < d`) with **ZERO `x_min` floor** (breaks `3n + 1` vs `3n - 1` sign symmetry).
   - **Regime 2 (Strictly Contracting `0 < D₀`, `C₀ < D₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on every `CircuitPath x (X' ++ T) x` with **ZERO `x_min` floor** (excludes even `x = 1`).
   - **Regime 3 (General Contracting `0 < D₀`, `C₀ < 6174023680 * D₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on every nontrivial `CircuitPath x (X' ++ T) x` (`x ≠ 1`) via Wave 17D's valley floor.
4. **Universal Exclusion Criteria:**
   - **Bounded-discrepancy (`universal_reduced_subword_bounded_disc_no_cycle`, `_allK`, `_t13`):** bans any cycle containing `T` whenever `G * (|D₀| * K + |C₀|) * 2^(B + 1) < 3^(circuitOdds T)` (`G = K^9 + 1` for all `K ≥ 2`, and `G = 82 K + 1` for `K ≤ 10^105`).
   - **Unrestricted (`universal_reduced_subword_unrestricted_no_cycle`, `_allK`, `_t13`):** bans any arbitrary-parity cycle containing `T` whenever `G * (|D₀| + 2 * |C₀|) * 2^(S - K) < 2 * 2^(S(T) - K(T)) * 3^(K(T))`.

---

## Pillar 2 — Exponential (`2^M`) Aperiodic Families & Cube-Free Thue–Morse Exclusions

Given any two distinct valid blocks `A, B : List Circuit` of the same signature `(k, s)` (`A.length = B.length`, `A ≠ B`, `C(A) ≠ C(B)`), define `compPairWord A B ε := blockWord A B ε ++ blockWord A B (ε.map (!·))` for any bitstring `ε` of length `M ≥ 1`.

### Exact Exponential-GCD & Sharp Convex Ratio Bound (`compPairWord_geom_dvd_gcd`)
Let `a = 2^s`, `b = 3^k`, `G_M = geomPow a b M > 0`. For **every** `ε ∈ {0, 1}^M`:
- `cutDenZ (compPairWord A B ε) = G_M * D₀`, where `D₀ = cutDenZ A * (a^M + b^M)`.
- `circuitOffset (compPairWord A B ε) = G_M * C₀`, where
  `C₀ = b^M * C(A) + a^M * C(B) - cutDenZ A * (C(B) - C(A)) * bitWeight a b ε`.
- **Sharp `ε`-independent convex bound (both signs of `D(A)`):**
  `min(C(A), C(B)) * (a^M + b^M) ≤ C₀ ≤ max(C(A), C(B)) * (a^M + b^M)`.
- Because `(a^M + b^M)` cancels in `C₀ / D₀`, the ratio satisfies `min(C(A), C(B)) / D(A) ≤ C₀ / D₀ ≤ max(C(A), C(B)) / D(A)` uniformly across all `2^M` words and all `M ≥ 1`, preserving the full `3^(M * k)` exponential cancellation gain and zero-floor non-vanishing.

### General `r`-Fold Balanced Family (`balanced_rfold_aperiodic_gcd`)
For ANY list `E` of `r` bitstrings of length `M ≥ 1` with constant column sum `c` at every position `j < M`, since `a^M ≡ b^M (mod G_M)`, `G_M` divides BOTH `cutDenZ (multiBlockWord A B E)` and `circuitOffset (multiBlockWord A B E)` with the exact same convex ratio bound `min(C(A), C(B)) * G_r ≤ C₀ ≤ max(C(A), C(B)) * G_r`.

### Strict Aperiodicity, Cube-Freeness, and Non-Sturmianness
- `compPairWord_finset_card`: exact cardinality `2^M` distinct subwords for every `M`.
- `compPairWord_not_square`: every `compPairWord A B ε` (`M ≥ 1`) is strictly non-square (`∀ u, T ≠ u ++ u`).
- `compPairWord_not_power_of_pow2`: when `M = 2^m` and `A.length = B.length = 2^t`, every one of the `2^(2^m)` subwords is completely non-power (`∀ p r, 2 ≤ r → T ≠ wordPow p r`).
- `thueMorseWord_succ_eq_compPair`: `thueMorseWord A B (n + 1) = compPairWord A B (thueMorseBits n)`.
- `thueMorseBits_overlap_free` & `thueMorseBits_cube_free`: formal proof via the Thue–Morse morphism `tmMorph` that `thueMorseBits n` has no overlaps and no nonempty cubes `u ++ u ++ u`.
- `thueMorseBits_non_sturmian`: for all `n ≥ 3`, `thueMorseBits n` contains both `[false, false]` and `[true, true]` (difference `2 > 1`, violating Christoffel/Sturmian `1`-balancedness).
- `thueMorseWord_not_power`: for `n ≥ 1`, `A.length = B.length = 2^t`, `thueMorseWord A B n ≠ wordPow p r` for all `r ≥ 2`.

### Certified Same-Signature Pair Catalog (`wave25a_pair_catalog`)

| Pair | `(k, s)` | `D(A)` | `C(A), C(B)` | Regime | Role |
|---|---|---|---|---|---|
| `pairExp46` (`[⟨3,1⟩,⟨1,1⟩]` / rev) | `(4, 6)` | `-17` | `73, 103` | Expanding (`0`-floor) | `O(log K)` + `54.4%` unrestricted |
| `pairExp711` (`[⟨2,1⟩,⟨2,1⟩,⟨2,1⟩,⟨1,1⟩]` / swap) | `(7, 11)` | `-139` | `3767, 4583` | Expanding (`0`-floor) | Near-`log₂ 3` `O(log K)` (`B = 2..5`) & Thue–Morse |
| `pairCon58` (`[⟨2,1⟩,⟨2,1⟩,⟨1,1⟩]` / rev) | `(5, 8)` | `+13` | `319, 421` | Contracting (Wave 17D) | Sharp `B = 1` `O(log K)` & Thue–Morse |
| `pairScon25` (`[⟨1,2⟩,⟨1,1⟩]` / rev) | `(2, 5)` | `+23` | `11, 7` | Strictly Contracting (`0`-floor) | **`68.0%` unrestricted all-`K`** |
| `pairScon26` (`[⟨1,3⟩,⟨1,1⟩]` / rev) | `(2, 6)` | `+55` | `19, 7` | Strictly Contracting (`0`-floor) | **`71.6%` unrestricted all-`K`** |
| `pairExp17` (`[⟨4,1⟩,⟨3,3⟩]` / rev) | `(7, 11)` | `-139` | `17·139, 41·139` | Expanding (`0`-floor) | `3n - 1` `17`-cycle sign-breaking |

### Pure-Rational All-`K` Unrestricted Linear-Density Aperiodic Exclusions (Zero `K` Cap!)
- `universal_unrestricted_aperiodic_scon25_no_cycle`: `1000 * M ≥ 80 * K` (`32.0%` fixed, **`68.0%` completely unrestricted**, all `2^M` aperiodic subwords, `0`-floor non-vanishing).
- `universal_unrestricted_aperiodic_scon26_no_cycle`: `1000 * M ≥ 71 * K` (`28.4%` fixed, **`71.6%` completely unrestricted**, all `2^M` aperiodic subwords, `0`-floor non-vanishing).
- `universal_unrestricted_aperiodic_exp46_no_cycle`: `1000 * M ≥ 57 * K` (`45.6%` fixed, **`54.4%` completely unrestricted**, all `2^M` expanding aperiodic subwords, `0`-floor non-vanishing).

---

## Pillar 3 — Mandatory Tests 8–10, Frozen `Collatz.iter` Anchoring, & Honest Wall

### Test 8 — Exponential Strictly Non-Flat Witnesses (Convergent & Non-Convergent)

**Bounded-Discrepancy `O(log K)` & Cube-Free Thue–Morse (`wave25a_aperiodic_ologk_nonflat_witnesses`):**

| Signature `(K, S)` | Pair | `M` (`Tset.card`) | `K(T)` | `B` | Full Non-Flat `W.card` | Notes |
|---|---|---|---|---|---|---|
| Non-conv `(200,000, 316,993)` | `pairExp711` | `5` (`2^5`) | `70` | `2` | `≥ 2^33,980` | `0`-floor expanding |
| Non-conv `(200,000, 316,993)` | `pairExp711` | `8` (`2^8`) | `112` | `3` | `≥ 2^33,977` | All `2^8` non-power, incl. TM `n = 4` |
| Non-conv `(1,000,000, 1,584,963)` | `pairExp711` | `8` (`2^8`) | `112` | `3` | `≥ 2^169,917` | All `2^8` non-power, incl. TM `n = 4` |
| `q_13` `(190,537, 301,994)` | `pairExp711` | `5` / `8` | `70` / `112` | `2` / `3` | `≥ 2^32,371` / `≥ 2^32,368` | Incl. TM `n = 4` |
| `q_21 + q_22` `(72.06B, 114.21B)` | `pairExp711` | `9` / `16` | `126` / `224` | `3` / `5` | `≥ 2^12,244,359,225` / `2^12,244,359,218` | Incl. `2^16` non-power & TM `n = 5` |
| `q_23` `(137.53B, 217.98B)` | `pairExp711` | `9` / `16` | `126` / `224` | `3` / `5` | `≥ 2^23,369,453,288` / `2^23,369,453,281` | Incl. `2^16` non-power & TM `n = 5` |
| Non-conv `(200,000, 316,993)` | `pairCon58` | `7` (`2^7`) | `70` | **`1`** | `≥ 2^33,978` | Sharp `B = 1`! |
| `q_23` `(137.53B, 217.98B)` | `pairCon58` | `12` (`2^12`) | `120` | **`1`** | `≥ 2^23,369,453,285` | Sharp `B = 1`! |

**Unrestricted Arbitrary-Parity-Word (`wave25a_aperiodic_unrestricted_nonflat_witnesses`, `pairScon25`, `68.1%` free, `0`-floor):**
- `q_13`: `2^15,190` aperiodic subwords × `≥ 2^20,316` complements = `≥ 2^35,506` strictly non-flat words.
- Non-conv `(200,000, 316,993)`: `2^15,944` aperiodic subwords × `≥ 2^21,328` complements = `≥ 2^37,272` words.
- Non-conv `(1,000,000, 1,584,963)`: `2^79,702` aperiodic subwords × `≥ 2^106,750` complements = `≥ 2^186,452` words.
- `q_23`: `2^10,960,544,061` aperiodic subwords × `≥ 2^14,685,484,938` complements = `≥ 2^25,646,028,999` words.

### Test 9 — `3n - 1` Sign-Breaking & Deletion Countermodels
- `wave25a_three_n_minus_one_sign_breaking`: certifies `pairExp17A`/`pairExp17B` (`17 → 41 → 17` and `41 → 17 → 41` on `3n - 1`, `139 * G_M ∣ gcd(|D(T)|, C(T))` for all `ε`), plus exact sign-flipped solutions `D₀ * (-C₀) = (-D₀) * C₀` for every expanding `D₀ < 0 < C₀`.
- `wave25a_deletion_countermodels`: certifies two coprime `3n + d` cycles carrying strictly non-square aperiodic subwords when `d = 1` / threshold is deleted:
  1. `w₁ = [⟨2, 1⟩] ++ thueMorseWord pairScon25A pairScon25B 2` (`K = 10, S = 23`, `DPath 8329559 3641789 w₁ 3641789`, `Nat.Coprime 3641789 8329559`).
  2. `w₂ = [⟨1, 3⟩] ++ compPairWord pairExp46A pairExp46B [false]` (`K = 9, S = 16`, `DPath 45853 206641 w₂ 206641`, `Nat.Coprime 206641 45853`).

### Test 10 — Frozen `Collatz.iter` Anchoring
- `wave25a_classes_anchored_to_frozen_iter`: anchors both `UniversalBoundedDiscReducedSubwordClass` and `UniversalUnrestrictedReducedSubwordClass` across all rotations and powers `r ≥ 1` directly to frozen `Collatz.iter`.

### Honest Wall (`wave25a_honest_wall`)
Wave 25A explicitly formalizes **both** fundamental obstacles that remain open:
1. **Zero-Cancellation (`g = 1`) Impossibility Wall:** For every nonempty valid word `T`, `3^(circuitOdds T) ≤ 3 * circuitOffset T`. Hence when `gcd(|D(T)|, C(T)) = 1`, neither the bounded-discrepancy engine (for any `G ≥ 2`) nor the unrestricted engine (for any `G ≥ 3`) can ever fire.
2. **Subword Entropy / Density Wall:** For block odd-step length `k ≥ 2`, the `2^M` complemented-pair subwords of odd-step length `2 M k` occupy at most a `2^(-(2k - 1) M)` fraction of `{0, 1}^{2Mk}`. At the `O(log K)` threshold where `K < 2^((2k - 1) M)`, the union bound over all `K` starting positions satisfies `K * 2^M < 2^(2 M k)`, so a generic random parity word of length `K` still avoids all `compPairWord` subwords of length `Θ(log K)` (and typically has `gcd(|D(T)|, C(T)) = O(1)` on all short factors).

---

## Verification & Audit
- Exact Python verification script: `scripts/wave25_25a.py` (`< 0.1s`, exact `int`/`Fraction`).
- Lean 4.36.0 + Mathlib4 v4.36.0 build under strict memory limit (`MemoryMax=12G`, `LEAN_NUM_THREADS=2`): zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom `axiom`.
- All 58 public theorems audited via `#print axioms`: strictly a subset of `[propext, Classical.choice, Quot.sound]`.
