# Wave 17E — Multi-Swap (`t`-Swap) All-`K` Flat-Corridor Obstructions & Escaping/Divergent Orbit Density, Contraction, and 2-Adic Aperiodicity Bounds

## Status & Verification

- **Lean module:** [`Collatz/Wave17/MultiSwapCorridorAndEscapeDensity.lean`](../../Collatz/Wave17/MultiSwapCorridorAndEscapeDensity.lean) — **30 public theorems**, 18 private lemmas, 16 definitions/structures.
- **Single-file verification:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave17/MultiSwapCorridorAndEscapeDensity.lean` — **exit 0**, **45.51 s wall time** (`≤ 90 s`), **7.04 GiB peak RSS** (`7,382,376 kB ≤ 8 GiB`), **zero errors, zero warnings**.
- **Axiom & proof hygiene:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, no monolithic `import Mathlib` (imports only `Collatz.Wave17.OddFloor190537AndSeventyThree` and `Collatz.Wave17.GlobalSixPertAndStripSwaps`). All 30 public theorems have EOF `#print axioms` verified as subsets of `[propext, Classical.choice, Quot.sound]`.
- **Verification script:** [`scripts/wave17_17e.py`](../../scripts/wave17_17e.py) — **2,931 exact `int`/`Fraction` checks passed** in **0.39 s wall time** (`< 15 s`), **14.1 MiB peak RSS** (`< 100 MiB`), standard library only.
- **Repo boundary:** Frozen `Collatz/Statement.lean`, `Collatz.lean`, `research/LEDGER.md`, and all existing verified files were untouched; only the three owned Wave 17E files were created.

---

## Pillar 1 — Symmetric `D_Z(u) > 0` & Multi-Swap (`t`-Swap) All-`K` Corridor Obstructions

### 1A. Automatic `D_Z(u) > 0` and Symmetric `u`-Size Obstruction

1. **`standardFlatPair_pos_Du` (Automatic positive sign on `u`):**
   On ANY positive-sign Christoffel flat pair `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` (`3^{K(u ++ v)} < 2^{S(u ++ v)}`), unimodularity `S(u) K(v) = K(u) S(v) + 1` immediately forces `S(u) K(w₀) > K(u) S(w₀)`, hence **`3^{K(u)} < 2^{S(u)}`** (`0 < cutDenZ u`) with **zero extra sign hypothesis**.
2. **`bandFlat_defect_band` (General rational strip `BandFlat l_n l_d u_n u_d`):**
   Generalizes `strip_flat_defect_band` from `(8/9, 4/3]` to any prefix ratio band `l_n / l_d ≤ 2^{S(p)} / 3^{K(p)} ≤ u_n / u_d`:
   ```
   2 * l_n * b * 3^K ≤ 3 * l_d * defectZ w
   3 * u_d * defectZ w ≤ 2 * u_n * b * 3^K
   ```
3. **`strip_flat_one_swap_pos_Du_size_bound` & `strip_flat_one_swap_unbalanced_u_no_cycle`:**
   For any `StripFlat` 1-swap neighbour `w₁ = a ++ [c₂, c₁] ++ b` of `w₀ = u ++ v` (`3^{K(w₀)} < 2^{S(w₀)}`), every prefix of `u` automatically obeys `9 · 2^{S(p)} ≤ 16 · 3^{K(p)}` (`BandFlat 0 1 16 9 u`), yielding the pure integer bound (zero cycle hypothesis, zero sign hypothesis on `u`):
   - `3 * (16 * b - 8) * (2^{S(u)} - 3^{K(u)}) < (32 * countTwoOne u + 27) * 3^{K(u)}`,
   - For `K(u) ≤ 10^{105}` (via T13 `1 / (82 K_u)`): `48 * b < 82 * K(u) * (32 * countTwoOne u + 27) + 24`,
   - For ALL `K → ∞` (via Padé `1 / K_u^9` for `K_u ≥ 2` plus direct `K_u = 1`): `48 * b < 3 * (32 * countTwoOne u + 27) * K(u)^9 + 24`.
4. **`strip_flat_one_swap_both_sides_balanced`:**
   Combines `strip_flat_one_swap_pos_Du_size_bound` with Wave 17C's `strip_flat_one_swap_neg_Dv_size_bound` (`D_Z(v) < 0`), unconditionally forcing **both** `K(u)` and `K(v)` to grow with `b = countTwoOne w₁` for all `K → ∞`.

### 1B. Exact Multi-Swap (`t`-Swap) Cocycle Identity, `q`-Pinning & Additive `t`-Bound

Using `FlatSwapStep`, `IsFlatSwap`, `FlatSwapChain`, and `swapSum steps = ∑_{j=1}^t σ_j · 2^{S(a_j)} · 3^{K(b_j)}`:

1. **`multi_swap_invariants` & `multi_swap_defectZ_jump`:**
   Every sequential `t`-swap chain `FlatSwapChain steps w₀ w` preserves `FlatWord`, `(K, S, b, cutDenZ)` and satisfies the exact linear cocycle jump:
   ```
   defectZ w = defectZ w₀ + 6 * swapSum steps
   ```
2. **`multi_swap_exact_u_v_identities` & `multi_swap_cycle_q_pinning`:**
   For any `t`-swap perturbation `w` of `w₀ = u ++ v` carrying a closed cycle `CircuitPath x w x` (`D = cutDenZ w₀`):
   - `swapSum steps * cutDenZ u + 2^{S(w₀)-3} * 3^{K(u)-1} = q_u * D` with `6 * q_u = (x - 1) * cutDenZ u - defectZ u`,
   - `swapSum steps * cutDenZ v - 2^{S(v)-3} * 3^{K(w₀)-1} = q_v * D` with `6 * q_v = (x - 1) * cutDenZ v - defectZ v`,
   - Whenever `cutDenZ v < 0`, `q_v ≠ 0` and `(x - 1) * (-cutDenZ v) ≤ 6 * |q_v|`;
   - Whenever `defectZ u < (x - 1) * cutDenZ u`, `0 < q_u` (so `q_u ≠ 0`).
3. **`band_flat_multi_swap_neg_Dv_size_bound` (Sharp additive `t`-dependence!):**
   Crucially, because the Christoffel determinant term `6 · 2^{S(v)-3} · 3^{K-1}` is **independent of `t`**, the swap count `t = steps.length` enters **additively** rather than multiplicatively! For any `BandFlat l_n l_d u_n u_d` word with `BandSwapPrefixes u_n u_d steps` and `2^{S(v)} < 3^{K(v)}`:
   ```
   (24 * l_n * u_d * b - 8 * u_n * l_d * t) * (3^{K(v)} - 2^{S(v)}) ≤ 9 * l_d * u_d * 2^{S(v)}
   ```
   yielding two concrete specializations:
   - **`strip_flat_multi_swap_neg_Dv_size_bound` (`StripFlat`, `8/9` to `4/3`):**
     `4 * (16 b - 8 t) * (3^{K(v)} - 2^{S(v)}) ≤ 27 * 2^{S(v)}` ⇒ `64 b ≤ 2214 K(v) + 32 t` (`K(v) ≤ 10^{105}`) and `64 b ≤ 27 K(v)^9 + 32 t` (all `K → ∞`), with cycle corollary `strip_flat_multi_swap_unbalanced_v_no_cycle`.
   - **`wide_band_multi_swap_neg_Dv_size_bound` (`BandFlat 8 9 3 2`, `[8/9, 3/2]`):**
     `(64 b - 36 t) * (3^{K(v)} - 2^{S(v)}) ≤ 27 * 2^{S(v)}` ⇒ `64 b ≤ 2214 K(v) + 36 t` (`K(v) ≤ 10^{105}`) and `64 b ≤ 27 K(v)^9 + 36 t` (all `K → ∞`).
4. **`disjoint_swaps_give_exponential_family`:**
   Formalizes the exact `2^r` family of distinct words obtained by flipping any subset of `r` disjoint `(1,1)(2,1)` blocks via `FlatSwapChain` of length `≤ r`.

### 1C. Honest Wave 16D Acceptance Test #3 (Sparsity Test) Audit

Exact DP counts (`scripts/wave17_17e.py`) reveal a critical geometric fact about `StripFlat` vs wider strips:

| Signature `(K, S)` | Circuits `m` | `(a, b)` | All flat words `C(m, b)` | `StripFlat` `(8/9, 4/3]` | `BandFlat [8/9, 3/2]` (= `2^a` disjoint swaps) | `BandFlat [1/2, 2]` |
|---:|---:|---:|---:|---:|---:|---:|
| `(41, 65)` | `24` | `(7, 17)` | `2^{18.40}` (`0.7667/m`) | `1` (`0.0000/m`) | `2^7 = 128` (`0.2917/m`) | `2^{17.48}` (`0.7284/m`) |
| `(306, 485)` | `179` | `(52, 127)` | `2^{151.69}` (`0.8474/m`) | `1` (`0.0000/m`) | `2^{52}` (`0.2905/m`) | `2^{136.26}` (`0.7613/m`) |
| `(15601, 24727)` | `9126` | `(2651, 6475)` | `2^{7926.94}` (`0.8686/m`) | — | `2^{2651}` (`0.2905/m`) | — |

**Honest assessment:**
1. **`StripFlat` `(8/9, 4/3]` has width `log₂(3/2) ≈ 0.585 < 1` bit**, so it contains literally **1 word** at `(41, 65)` and `(306, 485)` (and **0** 1-swap neighbours of the standard Christoffel word `w₀ = u ++ v`, whose prefix ratio approaches `3/2`).
2. **Widening to `BandFlat 8 9 3 2` (`[8/9, 3/2]`)** captures `w₀ = u ++ v` AND **all `2^a` disjoint `(1,1)(2,1)`-swap perturbations**, giving a genuinely exponential class with constant positive entropy rate `log₂(#words) / m = a / m → (2 log₂ 3 - 3) / (log₂ 3 - 1) ≈ 0.2905 > 0` as `m → ∞`!
3. **Where the coverage lives (no overclaiming):**
   - Below the odd-step floor `K ≤ 190,536` (which includes `(41, 65)`, `(306, 485)`, and `(15601, 24727)`), Wave 17D's `flat_word_no_cycle_unconditional_le_190536` already excludes **all** `C(m, b)` flat words (`0.767`–`0.869` bits/circuit).
   - For **all `K → ∞`** (above any finite floor), `wide_band_multi_swap_neg_Dv_size_bound` holds with **zero cycle hypothesis**: whenever `K(v)` is tiny compared to `K` (`64 b - 36 a > 2214 K(v)` for `K(v) ≤ 10^{105}` or `> 27 K(v)^9` for all `K`, note `36 a ≈ 14.7 b < 64 b`), **every single one of the `2^a` disjoint-swap words** (`0.2905` bits/circuit) is obstructed from remaining inside `BandFlat [8/9, 3/2]`.
   - On **balanced true convergents** above the odd-step floor (where `K(v) log 3 - S(v) log 2 ≈ (log 2)/K`, so `b · (K(v) log 3 - S(v) log 2) ≈ 0.288` is `O(1)`), `2^a` words genuinely inhabit `BandFlat [8/9, 3/2]`, and the pure size inequality does **not** exclude them; closing balanced convergent multi-swaps above `K = 190,537` remains open and requires genuine `q_u, q_v` arithmetic constraints from `multi_swap_cycle_q_pinning`.

---

## Pillar 2 — Divergence / Escaping-Orbit Structural, Contraction, Aperiodicity & Density Obstructions

Anchored directly to frozen `Collatz.iter` and `Collatz.Conjecture` (`Collatz/Statement.lean`):

| Theorem | Statement (informal summary) | Key mechanism |
|---|---|---|
| `reaches_one_not_escapes` | `(∃ k, iter k n = 1) → ¬ Escapes n` | Orbit trapped in `{1, 2, 4}` after hitting `1` |
| `conjecture_iff_no_nontrivial_cycle_and_no_escape` | `Collatz.Conjecture ↔ (all closed circuit paths sit at 1) ∧ (∀ n > 0, ¬ Escapes n)` | Pigeonhole on bounded orbits + Wave 16D `flagships_follow_from_conjecture` / `frozen_cycle_reduction` |
| `escaping_orbit_all_iterates_ge_6174023680` | `0 < n → Escapes n → ∀ k, 6,174,023,680 ≤ iter k n` | Direct transfer from Wave 17D `raw_floor_6174023680` |
| `nextCircuit_fits` | Unique deterministic maximal circuit `(nextCircuit x, circuitStep x)` for every odd `x` | Exact 2-adic stripping on `x + 1` and `3^k a - 1` |
| `escape_circuit_decomposition` | Every odd escaping `n` has an infinite `CircuitPath` with `iter (ticks) n = orbitValley n N`, all valleys `≥ 6,174,023,680`, and `∀ B, ∃ N, B < orbitValley n N` | Per-circuit upper bound `iter j x ≤ 3 (x + 1)^3 + 1` forces unbounded valleys |
| `nonpos_defect_circuit_strictly_decreases` | `c.Fits x y → defectZ [c] ≤ 0 → 2 ≤ x → y < x` | `2^{k+l} ≥ 2·3^k - 2^k ⇒ (2^{k+l} - 3^k) x > 3^k - 2^k` |
| `escaping_orbit_record_requires_pos_defect` | Between any `N₁ < N₂` with `v_{N₁} ≤ v_{N₂}`, `∃ j ∈ [N₁, N₂)` with `0 < defectZ [c_j]` | Induction using strict contraction of non-positive circuits |
| `escaping_orbit_inf_pos_defect` / `_inf_nontriv` | Every escaping odd orbit visits infinitely many positive-defect (hence nontrivial) circuits | Unbounded valleys + record-high lemma |
| `no_orbit_with_expanding_periodic_circuit_tail` | No positive orbit at all can repeat a nonempty circuit word `w` with `2^{S(w)} < 3^{K(w)}` forever | Elementary 2-adic identity `2^{r S} (E x_r + F) = 3^{r K} (E x_0 + F)` forces `2^{r S} ∣ (E x_0 + F) > 0` for all `r` |
| `escaping_orbit_not_eventually_periodic` | No escaping odd orbit can have an eventually periodic circuit sequence `w^∞` for ANY `w ≠ []` | Contracting case (`3^K < 2^S`): `x_r ≤ max(x_0, F)` hits a cycle; Expanding case (`2^S < 3^K`): 2-adic impossibility |
| `escaping_orbit_step_ratio_inf_often` | Arbitrarily long subwords `w` after any `N₀` satisfy `S log 2 - K log 3 < 2 K / 43,218,165,759` and `S / K < log₂ 3 + 10^{-10}` | Open-path `2 / (7 X - 1)` telescoping at `X = 6,174,023,680` between `v_{N₀}` and a higher valley `v_{N₂} > v_{N₀}` |
| `escaping_flat_orbit_twoOne_density` | Any eventually flat escaping orbit has arbitrarily long subwords with `b / K > 415 / 1000` (`> 41/100`) and `b / m > 709 / 1000` | Flat signature bijection + `3^{200} · 10001 < 2^{317} · 10000` |
| `divergent_orbit_step_ratio_liminf` | Any properly divergent orbit (`liminf v_N = ∞`) has arbitrarily long subwords with `S / K < log₂ 3 + ε` for every `ε > 0` | Open-path `2 / (7 X - 1)` with arbitrarily large tail floor `X` |
| `control_map_separation_wave17e` | Explicit separation of `3n + 1`-specific vs map-general Pillar 2 results | Kernel-checked witnesses on `3n + 9`, `3n + 5`, and `5n + 1` |

### Honest Control-Map Separation (Wave 16D Test #2)

`control_map_separation_wave17e` explicitly separates what is `3n + 1`-specific from what is map-general:
1. **`nonpos_defect_circuit_strictly_decreases` uses `d = 1`:** on `3n + 9`, `DPath 9 1 [⟨1, 1⟩] 3` has `defectZ [⟨1, 1⟩] = 0 ≤ 0` yet strictly **increases** `1 < 3`.
2. **`escaping_orbit_all_iterates_ge_6174023680` (and the quantitative `43,218,165,759` denominator) is strictly `3n + 1`-specific:** `3n + 5` has a nontrivial cycle at `23 < 6,174,023,680` (`plus5_two_circuit_cycle`; similarly `3n - 1` cycles at `5` and `5n + 1` cycles at `13`).
3. **`no_orbit_with_expanding_periodic_circuit_tail` is map-general:** the same elementary 2-adic proof rules out `2^3 x_{r+1} = 5^2 x_r + 1` on `5n + 1` (`gcd(8, 25) = 1`), and works whenever `gcd(2^S, M^K) = 1` with positive affine offset `F > 0`.
