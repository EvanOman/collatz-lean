# Wave 15D: Direct Attack on the Flat-Word Strip Corridor (`{(1,1), (2,1)}^*`), Bounded-Rise Cycle Ceilings, All-`K` Christoffel Exclusion & `3n + d` Strip-Flat Witnesses

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes the full conjecture. Every unconditional and conditional boundary is stated explicitly below.
- **Wave 14D Corridor Test: PASSED (unconditionally and to infinity on the Christoffel/Sturmian subfamily).** All four explicit congruence corridor witnesses of Wave 14D (`L = 4, 12, 60, 7920`) are excluded **100% unconditionally** without computing `F mod D`, and the entire infinite Christoffel/Sturmian flat-word subfamily (plus all cyclic rotations and periodic powers) is excluded for **all `K` to infinity** with zero floor and zero Baker bounds.
- **Lean module:** [`Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean`](../../Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean) — **52 public theorems**, 18 private lemmas, 9 definitions, 1 inductive (`StandardFlatPair`), 2,044 lines.
  - Verified via single-file cgroup-capped check (`systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v lake env lean Collatz/Wave15/FlatWordCorridorAndBoundedRise.lean`): **exit 0**, **48.75 s** wall time, peak RSS **7.08 GiB** (`7,425,824 KiB`).
  - **Zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `import Mathlib`** (single targeted already-built import `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo`).
  - All **52 / 52** EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact Python script:** [`scripts/wave15_15d.py`](../../scripts/wave15_15d.py) — **exit 0**, **2.89 s** wall time, peak RSS **13.75 MiB** (`14,080 KiB`), exact `int` / `Fraction` arithmetic only (standard library only).
- **Frozen target & ownership:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). `Collatz.lean` and `research/LEDGER.md` untouched. `lake build` was never run.

---

## Headline Findings

1. **Zero-defect `(1,1)` telescoping gives a sharp pure-`ℕ` and logarithmic flat-word ceiling.**
   On `u = x - 1`, every `(1,1)` step satisfies `4 u' = 3 u` (contributing **zero** to `log(2^S / 3^K)`), while every `(2,1)` step satisfies `8 u' = 9 u + 6`. This yields both the pure-`ℕ` Bernoulli bound `(3 X - 1) · D ≤ 2 b · 2^S` (`flat_min_valley_sharp_bound`) and the sharp logarithmic bound `logGap S K < 2 b / (3 (X - 1))` (`flat_logGap_sharp_bound`), where `b = 2 K - S ≈ 0.41504 K`. Since `2 b / 3 ≈ 0.27669 K`, this tightens general Eliahou (`K / 3`) by `1.205×` and Hercher (`m / X`) by `2.114×`.
2. **Exact unconditional and Bařina-`2^71` cutoffs for ALL cycles, flat words, and `B`-bounded-rise words.**
   Using a single 26-digit rational enclosure from `log_two_three_enclosure 29 34 25` and unimodular convergent bases:
   - **Unconditional (`X₀ = 4,563,410,944`, Wave 9A):** Every nontrivial Collatz cycle has `K ≥ 79,335` (`unconditional_min_odds_all_cycles`); every nontrivial flat-word cycle has `K ≥ 79,335` and **`m ≥ 46,408` circuits** (`flat_word_no_cycle_unconditional_le_79334`). Every `B`-bounded-rise cycle satisfies **`B · m ≥ 79,335`** (`bounded_rise_no_cycle_unconditional`).
   - **Wave 14D Corridor Witnesses — ALL FOUR EXCLUDED UNCONDITIONALLY:** `L = 4` (`(97, 154)`), `L = 12` (`(781, 1238)`), `L = 60` (`(6361, 10082)`), **and Wave 14D's flagship `L = 7920` (`(128,826,721, 204,185,522)`, `m = 75,358,801`, evading 23 small primes!)** are **ALL excluded 100% unconditionally** (`wave14d_corridor_witnesses_excluded`). At `L = 7920`, `logGap ≥ 0.08604`, forcing `x_min ≤ 414,274,518 < 4,563,410,944` (an `11×` margin without needing Bařina!).
   - **Conditional Bařina `2^71` (`RawFloor 71`):** Every nontrivial Collatz cycle has **`K ≥ 72,057,431,991`** (`= q_21 + q_22`, `barina_min_odds_all_cycles`, single-case unimodular proof!); every nontrivial flat-word cycle has **`m ≥ 42,150,895,613` circuits** (> 42.15 billion circuits, `flat_word_no_cycle_of_barina`), killing `D_72 = (397,573,379, 630,138,897)` in one line and closing `2 q_21 + q_22 = 78,644,250,661` (`flat_word_no_cycle_at_2q21_plus_q22_of_barina`, where general `m/X` fails!). Every `B`-bounded-rise cycle satisfies **`B · m ≥ 72,057,431,991`** (`bounded_rise_min_circuits_of_barina`).
3. **NEW ALL-`K` ALGEBRAIC OBSTRUCTION — Complete Exclusion of ALL Christoffel/Sturmian Flat Words to `∞`!**
   Both `flatDefectWeight` and `cutDenZ(w) = 2^S - 3^K` obey the **exact same linear cocycle** `X(u ++ v) = 3^{K_v} X(u) + 2^{S_u} X(v)`. Therefore, on every Stern-Brocot / Christoffel pair `StandardFlatPair u v` generated from `([(1,1)], [(2,1)])` by `L : (u, v) ↦ (u, u ++ v)` and `R : (u, v) ↦ (u ++ v, v)`, the `2 × 2` determinant is a pure `{2, 3}`-smooth unit:
   $$W(u) D_Z(v) - W(v) D_Z(u) = -2^X \cdot 3^Y \qquad (\texttt{christoffel\_det\_smooth}).$$
   Since `gcd(D, 6) = 1` and `D > 1` (mod 8 check for `S ≥ 5`), we get `Nat.Coprime (flatDefectWeight w) (cutDen w)` (`christoffel_coprime_weight_cutDen`), unconditionally excluding **every Christoffel/Sturmian flat word, every cyclic rotation of one, and every periodic power `wordPow (b ++ a) r` (`r ≥ 1`) for ALL `K` to infinity** (`christoffel_flat_rotation_no_cycle`, `christoffel_flat_power_no_cycle`) — zero floor, zero Baker, hitting every positive convergent `p_n / q_n` of `log₂ 3` (`christoffel_exists_coprime`)!
4. **Sharp separation from `3n + d` on the `StripFlat` corridor.**
   Searching all odd `1 ≤ d < 1000` (`3 ∤ d`) uncovered **6** primitive flat-word cycles, of which **3 are genuine `StripFlat` cycles** — all three formally certified in Lean via `DPath` (`three_n_plus_d_flat_word_cycle_witness`):
   - `d = 5`: `29 ↔ 23` on `[(1,1), (2,1)]` (`K = 3, S = 5, D = 5`)
   - `d = 13`: `421 → 319 → 367 → 421` on `[(1,1), (2,1), (2,1)]` (`K = 5, S = 8, D = 13`, convergent `8/5`)
   - `d = 233`: `2465 → 1907 → 2291 → 2723 → 3209 → 2465` on `[(1,1), (2,1), (2,1), (2,1), (1,1)]` (`K = 8, S = 13, D = 1631 = 7 · 233`, demonstrating a **non-Christoffel** `StripFlat` word with nontrivial `gcd(W, D) = 7`!).

---

## Pillar 1 — Exact Flat-Word Anatomy, Mod-144/432 Automaton & Strip Valley Pinning

### Mod-144 / Mod-432 Four-State Valley Automaton (`flat_valley_mod_144_automaton`, `flat_cycle_valley_ge_49`)
Every valley `v` on a nonempty flat-word cycle satisfies `v ≡ 1 (mod 6)` (`flat_cycle_valleys_mod_six`). Feeding `x₀ ≡ 1 (mod 6)` through two consecutive circuits `c₁ → c₂` locks the intermediate valley `x₁` to an exact residue class:

| Transition `c₁ → c₂` | Mod 72 / 144 Class | Mod 216 / 432 Refinement | Min Nontrivial `x₁` |
|---|---|---|---|
| `(1,1) → (1,1)` | `x₁ ≡ 1 (mod 72)` | `1, 73, 145, 217, 289, 361 (mod 432)` | `73` |
| `(1,1) → (2,1)` | `x₁ ≡ 91 (mod 144)` | `91, 235, 379 (mod 432)` | `91` |
| `(2,1) → (1,1)` | `x₁ ≡ 49 (mod 72)` | `x₁ ≡ 49 (mod 216)` | `49` |
| `(2,1) → (2,1)` | `x₁ ≡ 139 (mod 144)` | `x₁ ≡ 427 (mod 432)` | `427` |

*(Exact correction caught during verification: `(2,1) → (2,1)` is `139 (mod 144)` / `427 (mod 432)`, not `43 (mod 144)`, because `43 ≡ 7 ≢ 13 (mod 18)`. Consequently every nontrivial flat-word cycle valley satisfies `x ≥ 49`, and every `(2,1)`-entry valley satisfies `x ≥ 91`.)*

### Exact Defect Formula & Strip Valley Pinning (`flat_defect_pos_sum`, `strip_flat_valley_band`, `strip_flat_rotation_valley_band`, `strip_flat_oscillation_bound`)
- On every `FlatWord w`: `defectZ w = 6 * flatDefectWeight w` (all terms strictly positive), and on a cycle `cutDen w * (x - 1) = 6 * flatDefectWeight w` (`flat_cycle_weight_eq`).
- **Base-cut pinning on `StripFlat w`** (`strip_flat_valley_band`):
  $$16 \cdot b \cdot 3^K < 27 \cdot D \cdot (x_0 - 1) \quad \text{and} \quad 9 \cdot D \cdot (x_0 - 1) \le 8 \cdot b \cdot 3^K.$$
- **All-rotation pinning on `StripFlat w`** (`strip_flat_rotation_valley_band`, exact correction verified across all 49 positive-sign strip signatures `K ≤ 120` where greedy rotations reached `0.5812 < 16/27` and `1.1226 > 8/9`):
  $$4 \cdot b \cdot 3^K < 9 \cdot D \cdot (y - 1) \quad \text{and} \quad D \cdot (y - 1) < b \cdot 2^S \;\;(\le \tfrac{4}{3} b \cdot 3^K).$$
- **Valley oscillation laws:**
  - Universal on `StripFlat` (`strip_flat_oscillation_bound`): `2 · 3^K · (y₁ - 1) < 3 · 2^S · (y₂ - 1)` (observed max `(y_max - 1)/((y_min - 1) · 2^S/3^K) = 1.4860 < 3/2`) and `y₁ - 1 < 2 · (y₂ - 1)`.
  - Cyclic `StripFlat` (`cyclic_strip_flat_oscillation_le_three_halves`): when both rotations lie in `StripFlat`, `2 · (y₁ - 1) < 3 · (y₂ - 1)`.

---

## Pillar 2 — Convergent Cutoffs, Wave 14D Witnesses & Bounded-Rise Ceilings

### Positive-Sign Convergents of `log₂ 3` & Exact Flat-Word Ceilings (`scripts/wave15_15d.py`)

| `n` | `q_n (K)` | `p_n (S)` | `b = 2K - S` | `logGap` (lower) | Flat `x_min` ceiling `2b/(3·gap)` | Uncond (`4.56B`) | Bařina (`2^71`) |
|---:|---:|---:|---:|---:|---:|:---:|:---:|
| 3 | 5 | 8 | 2 | `5.2116e-02` | 26 | CLOSED | CLOSED |
| 5 | 41 | 65 | 17 | `1.1463e-02` | 989 | CLOSED | CLOSED |
| 7 | 306 | 485 | 127 | `1.0222e-03` | 82,825 | CLOSED | CLOSED |
| 9 | 15,601 | 24,727 | 6,475 | `1.8195e-05` | 237,250,032 | CLOSED | CLOSED |
| 11 | **79,335** | 125,743 | 32,927 | `3.6647e-06` | **5,989,906,266** | **FIRST OPEN** | CLOSED |
| 13 | 190,537 | 301,994 | 79,080 | `6.4508e-08` | 817,269,274,654 | OPEN | CLOSED |
| 15 | 10,781,274 | 17,087,915 | 4,474,633 | `1.2207e-08` | 244,375,593,889,694 | OPEN | CLOSED |
| 17 | 171,928,773 | 272,500,658 | 71,356,888 | `1.7892e-09` | 26,587,764,659,811,061 | OPEN | CLOSED |
| 19 (`D_72`) | 397,573,379 | 630,138,897 | 165,007,861 | `1.0584e-10` | 1,039,319,870,278,762,025 | OPEN | CLOSED |
| 21 | 6,586,818,670 | 10,439,860,591 | 2,733,776,749 | `1.0123e-11` | 180,035,095,381,464,603,146 | OPEN | CLOSED |
| `q_21+q_22` | **72,057,431,991** | 114,208,327,604 | 29,906,536,378 | `5.5108e-12` | **3,617,871,264,384,642,362,251** | OPEN | **FIRST OPEN** |
| `2q_21+q_22` | 78,644,250,661 | 124,648,188,195 | 32,640,313,127 | `1.5634e-11` | 1,391,850,281,050,744,996,195 | OPEN | **CLOSED (flat only!)** |
| 23 | 137,528,045,312 | 217,976,794,617 | 57,079,296,007 | `8.9865e-13` | 42,344,247,206,021,053,733,016 | OPEN | OPEN |

### Wave 14D Congruence Corridor Witnesses (`wave14d_corridor_witnesses_excluded`)

| Witness | `(K, S)` | `m = S - K` | `b = 2K - S` | Flat `x_min` ceiling | Status |
|---|---|---:|---:|---:|---|
| `L = 4` | `(97, 154)` | 57 | 40 | `≤ 149` | **EXCLUDED UNCONDITIONALLY** |
| `L = 12` | `(781, 1,238)` | 457 | 324 | `≤ 2,160` | **EXCLUDED UNCONDITIONALLY** |
| `L = 60` | `(6,361, 10,082)` | 3,721 | 2,640 | `≤ 47,432` | **EXCLUDED UNCONDITIONALLY** |
| `L = 7920` | `(128,826,721, 204,185,522)` | 75,358,801 | 53,467,920 | `≤ 414,274,518` | **EXCLUDED UNCONDITIONALLY** (`< 4.56B`!) |
| `D_72` | `(397,573,379, 630,138,897)` | 232,565,518 | 165,007,861 | `≤ 1.039 × 10^{18}` | **EXCLUDED under `RawFloor 71`** (`< 2^71`!) |

### `B`-Bounded-Rise & Quantitative Anti-Flatness (`bounded_rise_no_cycle_unconditional`, `bounded_rise_min_circuits_of_barina`, `small_cycle_requires_large_rise`)
- Any nontrivial cycle with `∀ c ∈ w, c.rise ≤ B` satisfies **`B · m ≥ 79,335`** unconditionally (`m ≥ 39,668` for `B = 2`, `m ≥ 7,934` for `B = 10`) and **`B · m ≥ 72,057,431,991`** under `RawFloor 71` (`m ≥ 36,028,715,996` for `B = 2`).
- Equivalently, any nontrivial cycle with at most `M` circuits MUST contain a circuit with `c.rise ≥ ⌈79,335 / M⌉` unconditionally and `c.rise ≥ ⌈72,057,431,991 / M⌉` under `RawFloor 71` (e.g., any cycle with `M ≤ 10^5` circuits under `2^71` needs a rise `k_i ≥ 720,575`!).
- Coupling `flat_logGap_sharp_bound` with T13's `two_log_window_sharp_nat` (`1 / (82 K)` for `K ≤ 10^105`) gives `1995 · (X - 1) < 45264 · K²` (`flat_word_t13_window_bound`, i.e., `K > 10.20 × 10^9` at `2^71` from `1/(82 K)` alone, while the unimodular lattice pushes it `7.06×` further to `72.057 × 10^9`).

---

## Pillar 3 — `3n + d` Flat-Word Witnesses, Sturmian/StripFlat `mod D` Scan & Honest Frontier

### Genuine Primitive `3n + d` Flat-Word Cycles (`1 ≤ d < 1000`, `d` odd, `3 ∤ d`, plus `3n - 1`)

| Map | `m` | `(K, S)` | `D = 2^S - 3^K` | `gcd(D, defectZ)` | `StripFlat`? | Valleys | Word |
|---|---:|---|---:|---:|:---:|---|---|
| `3n - 1` | 1 | `(2, 3)` | `-1` | 1 | neg-sign flat | `[5]` | `[(2,1)]` |
| **`3n + 5`** | 2 | `(3, 5)` | `5` | 1 | **YES** (Lean) | `[29, 23]` | `[(1,1), (2,1)]` |
| **`3n + 13`** | 3 | `(5, 8)` | `13` | 1 | **YES** (Lean) | `[421, 319, 367]` | `[(1,1), (2,1), (2,1)]` |
| `3n + 47` | 3 | `(4, 7)` | `47` | 1 | no | `[101, 143, 119]` | `[(2,1), (1,1), (1,1)]` |
| **`3n + 233`** | 5 | `(8, 13)` | `1631 = 7·233` | **7** | **YES** (Lean) | `[2465, 1907, 2291, 2723, 3209]` | `[(1,1), (2,1), (2,1), (2,1), (1,1)]` |
| `3n + 269` | 4 | `(5, 9)` | `269` | 1 | no | `[431, 653, 557, 485]` | `[(2,1), (1,1), (1,1), (1,1)]` |
| `3n + 295` | 4 | `(6, 10)` | `295` | 1 | no | `[1213, 1549, 1927, 1519]` | `[(2,1), (2,1), (1,1), (1,1)]` |

### Exact `mod D` Scan Across All Positive-Sign Strip Signatures (`K ≤ 2000`)

| Family | Count | `D \| defectZ` | `gcd(W, D) > 1` | Deciles of `(W mod D) / D` | `χ²` (9 dof) | Closest `min(r, D-r)/D` |
|---|---:|---:|---:|---|---:|---:|
| Canonical `StripFlat` (backward-greedy, all positive Strip sigs) | 830 | **0** | 88 (10.60%) | `[95, 82, 83, 85, 91, 80, 83, 79, 86, 66]` | 6.46 | `1.157e-3` at `(73, 116)` |
| Primitive Christoffel/Sturmian (`gcd(K, S) = 1`) | 503 | **0** | **0 (0.00%!)** | `[50, 40, 47, 65, 59, 52, 51, 36, 53, 50]` | 12.41 | `4.826e-4` at `(1097, 1739)` |

- **Key structural discovery:** The `0 / 503` `gcd(W, D) > 1` count on primitive Christoffel/Sturmian flat words led directly to our exact algebraic theorem `christoffel_det_smooth` / `christoffel_coprime_weight_cutDen`, proving `gcd(W, D) = 1` for **all** coprime `(a, b)` to infinity!
- **Equally honest negative finding:** On **non-Sturmian** `StripFlat` words, `gcd(W, D) > 1` occurs freely (`10.60%`, e.g., `d = 233` with `gcd = 7`), and `(W mod D) / D` shows **zero systematic bias** away from uniform random (`χ² = 6.46` on 9 dof!).

### Honest Open Frontier (`flat_corridor_open_frontier`) & Wave 16 Hooks
- **What is proved:**
  - **All `K` to `∞`:** ALL Christoffel/Sturmian flat words, their cyclic rotations, and their periodic powers are 100% unconditionally excluded (`christoffel_flat_rotation_no_cycle`, `christoffel_flat_power_no_cycle`).
  - **All flat words (arbitrary non-Sturmian permutations):** Excluded for `K ≤ 79,334` (`m ≤ 46,407`) unconditionally (plus Wave 14D's `L = 7920` witness unconditionally), and for `K ≤ 72,057,431,990` (`m ≤ 42,150,895,612`) under `RawFloor 71`.
- **Exact open frontier:** Non-Sturmian flat words (including non-Sturmian `StripFlat` words) at convergent/semiconvergent signatures starting at **`q_11 = (79,335, 125,743)`** unconditionally (`x_min ≤ 5.99 × 10^9`) and **`q_21 + q_22 = (72,057,431,991, 114,208,327,604)`** under Bařina `2^71` (`x_min ≤ 3.62 × 10^{21}`), as certified in `flat_corridor_open_frontier`. Above these cutoffs, every `StripFlat` word automatically satisfies `x_i > X₀` at every cut and evades `1 / (82 K)`, leaving global `D ∤ defectZ(w)` non-divisibility on non-Sturmian flat words as the sole remaining flat-word obstruction.
- **Wave 16 hooks:**
  1. **Generalize the `{2, 3}`-smooth determinant invariant beyond Sturmian words:** classify which bounded-defect / near-Sturmian substitutions or word-morphisms (`L, R` plus bounded local swaps) preserve `gcd(W, D) = 1` or force small-prime / 2-adic / 3-adic obstructions!
  2. **Exploit the mod-432 four-state valley automaton + `StripFlat` oscillation `< 3/2`:** combine the mod-144/432 lattice constraint with the tight `(x_max - 1)/(x_min - 1) < 3/2` valley band at `q_11 = (79,335, 125,743)` (`x_min ∈ [4.56 × 10^9, 5.99 × 10^9]` is only a `1.31×` window — pushing the kernel raw floor from `4.56B` to `6.0B`, i.e., `+31.3%`, immediately closes `q_11` and jumps the unconditional flat-word cutoff straight to `q_13 = 190,537`!).
