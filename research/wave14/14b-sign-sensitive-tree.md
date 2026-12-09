# Wave 14B — Sign-Sensitive Arithmetic Invariants of the Backward Collatz Tree (`3n+1` vs. `3n-1` & `3n+5` Basins)

## Status & Verification

- **Counterexample or proof of `Collatz.Conjecture` found: NO.** Nothing here proves or refutes `Collatz.Conjecture`.
- **Lean module:** [`Collatz/Wave14/SignSensitiveBackwardTree.lean`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean) — **73 public theorems** (1,642 lines).
- **Lean verification:** `systemd-run --user --scope -p MemoryMax=14G lake env lean Collatz/Wave14/SignSensitiveBackwardTree.lean` exited **0** in **13.68 s** wall, peak RSS **7.04 GiB** (`7,381,484 KiB`), **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**, **no `import Mathlib`** (targeted imports: `Collatz.Statement`, `Collatz.Wave12.Wave12RedTeam`). Every one of the 73 EOF `#print axioms` lines is a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact Python script:** [`scripts/wave14_14b.py`](../../scripts/wave14_14b.py) — exit **0**, **1,034 exact integer checks** in **3.29 s**, peak VmHWM **35.0 MiB** (standard library only).
- **Frozen target:** `Collatz/Statement.lean` SHA-256 unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Module SHA-256: `b4722c3d1124f9427ae3f4dff568d2183e120df68358cb34440c0fca63206445`. Only the three Wave 14B files were created/edited.

---

## Headline Findings

1. **Exact algebraic characterization of `3n + 1`'s backward tree (`Pillar 1`):**
   - Among all positive odd `d` coprime to `3`, **`d = 1` is the UNIQUE parameter with zero positivity-blocked backward branches** (`pos_odd_no_positivity_block_iff`). Every `d ≥ 5` loses at least one congruence-valid backward slot at `a = 1` (`k = 1` when `d ≡ 2 mod 3`, `k = 2` when `d ≡ 1 mod 3`).
   - Among all negative odd `d`, **`d = -1` is the UNIQUE parameter preserving `ℕ+`** (`neg_one_unique_neg_pos_preserving`); every `3n - d` with `d ≥ 5` sends `1` to `3 - d < 0`.
   - Across the entire infinite root-loop family `d = 2^{k₀} - 3` (`k₀ ≥ 1`, containing `d ∈ {-1, 1, 5, 13, 29, 61, ...}`), the first two non-root odd predecessors of `1` are `w(k₀ + 2) = 2^{k₀} + 1` and `w(k₀ + 4) = 5 · 2^{k₀} + 1`. When `k₀` is **odd** (`3n-1`, `3n+5`, `3n+29`), `w(k₀ + 2)` is a **dead leaf** (`3 ∣ 2^{k₀} + 1`: `3`, `9`, `33`), forcing a 2-bit spectral jump to `5 · 2^{k₀} + 1` (`11`, `41`, `161`). **`d = 1` (`k₀ = 2`) is the UNIQUE member with both zero positivity blocks and a live first non-root child (`5`)** (`plus_one_unique_root_family`).
   - **Honest negative finding on depth/mixing:** ordinary backward tree growth and residue-mixing speed do **not** favor `3n + 1`. By ordinary depth `D = 22`, `3n-1`'s `5`-tree (`777`), `17`-tree (`1078`), and `3n+5`'s `19`-tree (`1204`) outgrow `3n+1`'s `1`-tree (`546`), and `3n-1`'s root `1`-tree covers all classes mod `27` at depth `14` vs. depth `21` for `3n+1`.

2. **Exact tree-completeness reductions & minimal-counterexample sieve (`Pillar 2`):**
   - **Adjacent & odd-adjacent coalescence:** `Collatz.Conjecture ↔ ∀ m > 0, Coalesce Collatz.step m (m + 1)` (`conjecture_iff_adjacent_coalesce`) and `↔ ∀ k, Coalesce Collatz.step (2k + 1) (2k + 3)` (`conjecture_iff_odd_adjacent_coalesce`). Both genuinely fail on `3n - 1` (`¬ Coalesce minusControl 4 5`) and `3n + 5` (`¬ Coalesce (stepD 5) 2 3`). Moreover, the universal `4u` coalescence gap is sign- and `d`-dependent (`+1` for `3n+1`, `-1` for `3n-1`, `+5` for `3n+5`; `four_mul_coalesce_sign`).
   - **Sign-reversed `3`-adic backward-exclusion sieve:** for any climbing parity word `w` (`2^|w| < 3^{K(w)}`), `backward_word_exclusion` gives a **single congruence class mod `3^{K(w)}`** (no `2`-adic condition needed!) where `m = (2^|w| · n - d · C(w)) / 3^{K(w)}` reaches `n` in `|w|` short steps. For `d = +1`, strict descent `m < n` is **automatic for all `n ≥ 1`** (`plus_backward_word_exclusion`). For `d = -1`, `m < n` requires `(3^K - 2^L) n > C(w)` — and **`5` (`K=2, L=3, C=5`, threshold `6`) and `17` (`K=7, L=11, C=2363`, threshold `18`) sit literally on the fixed-point boundary `m = n`** (`five_and_seventeen_exact_cycle_boundaries`).
   - **Disjoint minimal-counterexample residue sets:** `IsMinBad Collatz.step n` forces `n % 12 ∈ {3, 7}`, `n % 9 ≠ 4`, `n % 16 ∈ {7, 11, 15}`, `n % 36 ∈ {3, 7, 15, 19, 27}`, whereas `IsMinBad minusControl n` forces `n % 12 ∈ {5, 9}` — **completely disjoint** from `{3, 7} mod 12`.
   - **Infinite non-dropping Mersenne-predecessor coalescence family:** for every `t ≥ 0` and `(3^t · a) % 4 = 3`, `n = 2^{t+1} a - 1` coalesces with `m = 2^t a - 1 < n` in `t + 3` vs `t + 2` short steps (`mersenne_pred_coalesce`, `min_bad_not_mersenne_pred`). For every `t ≥ 3` (`3^{t+1} > 2^{t+3}`), this prunes classes that the `(t+3)`-step forward sieve misses AND that contain multiples of `3` (first case: `n_* % 64 ≠ 15`, cutting 18.36% of remaining `2^{20}` forward survivors down to `22,310 / 2^{20}`). Combined with the `3`-adic backward sieve up to `3^7 = 2,187` (`1,174 / 2,187`), only **`1.1421%`** of residue classes mod `2^{20} · 3^7 = 2,293,235,712` survive.

3. **Honest boundary & finite-sieve barrier (`Pillar 3`):**
   - **Asymptotic sieve counts are sign- and `d`-blind:** `r ↦ d · r` is a bijection on both `ZMod (2^L)` (`forward_word_mod_bijection`) and `ZMod (3^K)` (`backward_sieve_class_bijection`), so the **number** of surviving asymptotic classes is identical across `3n+1`, `3n-1`, and `3n+5`. What separates them is the **residue-class shift** and the **Archimedean threshold reversal**.
   - **Hard `1/3` leaf floor:** `no_smaller_reaches_three_dvd` and `three_dvd_escapes_all_backward_words` prove that NO strictly smaller integer can EVER reach a multiple of `3` under any `3n + d` (`3 ∤ d`). The entire `3`-adic backward sieve leaves `3 ∣ n` untouched forever.
   - **Explicit finite-sieve survivor family (`finite_sieve_survivor_family`):** for every `r ≥ 1`, `n = 7 · 2^{2r} - 1` satisfies `3 ∣ n` (escapes all `3`-adic sieves), strictly climbs for `2r` compressed steps (escapes the `2r`-step forward sieve), and misses the `t = 2r - 1` Mersenne coalescence class (`(3^{2r-1} · 7) % 4 = 1 ≠ 3`). Thus no finite-modulus sieve alone can prove `Collatz.Conjecture`.

---

## Pillar 1 — Exact Structural & Algebraic Asymmetries of the Backward Tree

### Core Lean Theorems

| Theorem | Statement | Line |
|---|---|---:|
| [`pos_preserving_iff`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L178) | `(∀ n > 0, 0 < stepZ d n) ↔ -2 ≤ d` | 178 |
| [`neg_one_unique_neg_pos_preserving`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L193) | Among negative odd `d`, `d = -1` is the unique positivity-preserving map | 193 |
| [`isOddPred_iff`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L205) | `(∃ w, IsOddPred d a w k) ↔ 3 ∣ (2^k a - d) ∧ d < 2^k a` | 205 |
| [`no_smaller_reaches_three_dvd`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L255) | No `0 < m < n` can ever reach a multiple of `3` under `stepZ d` (`3 ∤ d`) | 255 |
| [`one_of_three_branches_dead`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L343) | Among 3 consecutive valid branches `k, k+2, k+4`, residues mod `3` are `{0,1,2}` (exact `1/3` dead-leaf periodicity) | 343 |
| [`pos_odd_no_positivity_block_iff`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L421) | For `d > 0`, `d % 2 = 1`, `3 ∤ d`: `¬ HasPositivityBlock d ↔ d = 1` | 421 |
| [`root_family_self_loop`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L447) | For `d = 2^{k₀} - 3`, `1` is a 1-Syracuse-step loop of ordinary length `k₀ + 1` | 447 |
| [`root_family_blocked_below`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L455) | Every `1 ≤ k < k₀` with `k ≡ k₀ (mod 2)` is a positivity-blocked slot at `a = 1` | 455 |
| [`root_family_next_two_children`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L487) | First two non-root odd children of `1` are `2^{k₀} + 1` (`k₀+2`) and `5·2^{k₀} + 1` (`k₀+4`) | 487 |
| [`root_family_spectral_gap`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L538) | `k₀` even `⇒ 2^{k₀}+1` live; `k₀` odd `⇒ 3 ∣ 2^{k₀}+1` (dead leaf) and first live jumps to `5·2^{k₀}+1` | 538 |
| [`root_first_live_comparison`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L557) | Concrete comparison: `3n+1` (`5`), `3n-1` (`3` dead, `11`), `3n+5` (`k=1` blocked, `9` dead, `41`), `3n+13` (`k=2` blocked, `17`) | 557 |
| [`plus_one_unique_root_family`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L574) | `k₀ = 2` (`d = 1`) is unique in `2^{k₀} - 3` with zero positivity blocks and live `2^{k₀} + 1` | 574 |

### Exact Measurements (`scripts/wave14_14b.py`)

**Root-loop family `d = 2^{k₀} - 3`:**

| `k₀` | `d` | Blocked slots at `a = 1` | `w(k₀ + 2)` | `w(k₀ + 4)` | First live odd child of `1` |
|---:|---:|---|---:|---:|---:|
| 1 | `-1` | `0` (`[]`) | `3` (**DEAD**) | `11` (live) | **11** |
| **2** | **`+1`** | **`0` (`[]`)** | **`5` (live)** | `21` (dead) | **5** |
| 3 | `+5` | `1` (`[1]`) | `9` (**DEAD**) | `41` (live) | **41** |
| 4 | `+13` | `1` (`[2]`) | `17` (live) | `81` (dead) | **17** |
| 5 | `+29` | `2` (`[1, 3]`) | `33` (**DEAD**) | `161` (live) | **161** |
| 6 | `+61` | `2` (`[2, 4]`) | `65` (live) | `321` (dead) | **65** |

**Ordinary backward tree growth, minimum-element-per-depth, dead-leaf fraction, and residue-mixing speed:**

| Map (root) | `cum(10)` | `cum(16)` | `cum(22)` | `min(8)` | `min(12)` | `min(16)` | Dead odd frac (`D≤22`) | First depth covering `M=9 / 16 / 27 / 36` |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `3n+1` (1) | 29 | 132 | 546 | 6 | 17 | 7 | 39/113 (0.345) | 15 / 18 / 21 / 21 |
| `3n-1` (1) | 30 | 122 | 494 | 43 | 115 | 53 | 30/102 (0.294) | 10 / 17 / 14 / 22 |
| `3n-1` (5) | 40 | 184 | 777 | 38 | 18 | 47 | 55/163 (0.337) | 10 / 21 / 12 / 20 |
| `3n-1` (17) | 52 | 251 | 1078 | 21 | 55 | 25 | 75/227 (0.330) | 9 / 9 / 13 / 19 |
| `3n+5` (1) | 20 | 80 | 319 | 36 | 106 | 276 | 20/66 (0.303) | 12 / 24 / 18 / 23 |
| `3n+5` (19) | 66 | 292 | 1204 | 14 | 24 | 84 | 82/250 (0.328) | 10 / 11 / 13 / 17 |
| `3n+13` (1) | 19 | 91 | 388 | 34 | 5 | 9 | 27/81 (0.333) | 14 / 22 / 17 / 24 |

**Basin density scan `N_+(d, X)` vs `N_-(d, X)` at `X = 50,000` (selected odd `d ≤ 50`, `3 ∤ d`):**

| `d` | `3n+d` root cycle | `N_+(d, 50000)` | `3n+d` `n_*` | `3n-d` positive-preserving? | `3n-d` cycles hit (`≤ 50000`) |
|---:|---:|---:|---:|---|---|
| **1** | `1` | **50,000 (1.0000)** | none | **YES** (`N_- = 16,477`, `0.3295`, `n_* = 5`) | `[1, 5, 17]` |
| 5 | `1` | 7,080 (0.1416) | `3` | NO (`40,000` hit `≤ 0`) | `[5, 25, 85]` |
| 7 | `5` | 42,858 (0.8572) | `7` | NO (`42,858` hit `≤ 0`) | `[7, 35, 119]` |
| 11 | `1` | 9,910 (0.1982) | `3` | NO (`38,136` hit `≤ 0`) | `[11, 19, 55, 187]` |
| 13 | `1` | 23,724 (0.4745) | `13` | NO (`46,154` hit `≤ 0`) | `[13, 65, 221]` |
| 29 | `1` | 3,977 (0.0795) | `3` | NO (`45,615` hit `≤ 0`) | `[29, 109, 145, 493]` |
| 43 | `1` | 48,838 (0.9768) | `43` | NO (`48,838` hit `≤ 0`) | `[43, 215, 731]` |

*(For `3n + d` with `d > 1`, `d` itself always carries a scaled copy of `3n + 1`, so `N_+(d, X) ≤ (1 - 1/d) X` whenever `1` and `d` lie in disjoint basins; e.g., `d = 7`: `6/7 = 0.8571`, `d = 43`: `42/43 = 0.9767`.)*

---

## Pillar 2 — Tree-Completeness Equivalences & Minimal-Counterexample Sieve

### Core Lean Theorems

| Theorem | Statement | Line |
|---|---|---:|
| [`universalOne_iff_adjacent_coalesce`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L632) | With a `1`-cycle, `UniversalOne T ↔ ∀ m > 0, Coalesce T m (m + 1)` | 632 |
| [`conjecture_iff_adjacent_coalesce`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L658) | `Collatz.Conjecture ↔ ∀ m > 0, Coalesce Collatz.step m (m + 1)` | 658 |
| [`conjecture_iff_odd_adjacent_coalesce`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L665) | `Collatz.Conjecture ↔ ∀ k, Coalesce Collatz.step (2k + 1) (2k + 3)` | 665 |
| [`minus_adjacent_coalesce_fails`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L691) | `¬ Coalesce minusControl 4 5 ∧ ¬ Coalesce minusControl 3 5` | 691 |
| [`plus5_adjacent_coalesce_fails`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L727) | `¬ Coalesce (stepD 5)` on `(2,3)`, `(4,5)`, `(18,19)`, `(22,23)` | 727 |
| [`four_mul_coalesce_sign`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L749) | Universal 3-step coalescence: `(8k+4, 8k+5)` for `3n+1`, `(8k+3, 8k+4)` for `3n-1`, `(8k+4, 8k+9)` for `3n+5` | 749 |
| [`isMinBad_minus_five`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L859) / [`isMinBad_plus5_three`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L868) / [`isMinBad_plus13_thirteen`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L889) | Exact minimal counterexamples: `n_* = 5` (`3n-1`), `n_* = 3` (`3n+5`), `n_* = 13` (`3n+13`) | 859–889 |
| [`shortStepZ_iterate_of_dvd`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L955) | Automatic word-following for all signed odd `d`: `2^|w| ∣ (3^K m + d C(w)) ⇒ 2^|w| (shortStepZ d)^[|w|] m = 3^K m + d C(w)` | 955 |
| [`backward_word_exclusion`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1046) | Master `3`-adic backward exclusion for any climbing word `w` and odd `d` | 1046 |
| [`plus_backward_word_exclusion`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1067) | For `3n+1`, `m < n` is automatic: `3^K ∣ (2^L n - C(w)) ∧ C(w) < 2^L n ⇒ ¬ IsMinBad Collatz.step n` | 1067 |
| [`minus_backward_word_boundary`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1094) | For `3n-1`, `(3^K - 2^L) n > C(w) ⇒ ¬ IsMinBad`; equality `(3^K - 2^L) n = C(w)` gives a fixed point `(shortStepZ (-1))^[|w|] n = n` | 1094 |
| [`min_bad_plus_mod_twelve`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1194) / [`min_bad_plus_mod_36`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1227) / [`min_bad_minus_mod_twelve`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1235) | `3n+1`: `n_* % 12 ∈ {3, 7}`, `n_* % 36 ∈ {3, 7, 15, 19, 27}`; `3n-1`: `n_* % 12 ∈ {5, 9}` (disjoint!) | 1194–1235 |
| [`five_and_seventeen_exact_cycle_boundaries`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1278) | `w₅ = 110` kills `n ≡ 5 (mod 9)` for `n ≥ 6` (`n=5` fixed); `w₁₇ = 11110111000` kills `n ≡ 17 (mod 2187)` for `n ≥ 18` (`n=17` fixed) | 1278 |
| [`mersenne_pred_coalesce`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1310) / [`min_bad_not_mersenne_pred`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1334) | Infinite family: `(3^t a) % 4 = 3 ⇒ 2^{t+1} a - 1` coalesces with `2^t a - 1`, so `¬ IsMinBad` | 1310–1334 |
| [`min_bad_plus_mod_64_ne_15`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1361) | First non-dropping coalescence exclusion (`t = 3`, `3^4 = 81 > 64 = 2^6`): `n_* % 64 ≠ 15` | 1361 |

### Sharpness of the Combined Minimal-Counterexample Sieve (`scripts/wave14_14b.py`)

| Sieve component | Modulus | Surviving classes | Fraction | Notes |
|---|---:|---:|---:|---|
| `2`-adic forward only (`L = 12`) | `4,096` | 226 | `0.055176` | Identical count for `3n±1`, `3n+5`; `max_t = 25, 1, 123` |
| `2`-adic forward only (`L = 16`) | `65,536` | 2,114 | `0.032257` | `max_t(3n+1) = 25` |
| `2`-adic forward + Mersenne coal. (`L = 16`) | `65,536` | 1,720 | `0.026245` | `-394` classes (`-18.64%`), cuts across `3 ∣ n` |
| `2`-adic forward only (`L = 20`) | `1,048,576` | 27,328 | `0.026062` | `max_t(3n+1) = 25` |
| `2`-adic forward + Mersenne coal. (`L = 20`) | `1,048,576` | **22,310** | **`0.021276`** | `-5,018` classes (`-18.36%`) |
| `3`-adic backward (`K ≤ 2`) | `9` | 5 | `0.555556` | `3n+1`: `{0,1,3,6,7}`; `3n-1`: `{0,2,3,6,8}` (`5` at boundary) |
| `3`-adic backward (`K ≤ 7`) | `2,187` | **1,174** | **`0.536808`** | `729/2187` (`1/3`) are multiples of `3`; `445/1458` non-multiples |
| **Joint product (`2^{20} · 3^7`)** | **`2,293,235,712`** | **26,191,940** | **`0.011421`** | **1.1421%** of all integers survive |

---

## Pillar 3 — Honest Boundary Audit Against Wave 13D's 5 Countermodels

### Boundary Theorems

| Theorem | Statement | Line |
|---|---|---:|
| [`three_dvd_escapes_all_backward_words`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1373) | Every `3 ∣ n` escapes ALL `3`-adic backward words (`K ≥ 1`) for every `3 ∤ d` | 1373 |
| [`backward_sieve_class_bijection`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1401) | `r ↦ d · r` is a bijection on `ZMod (3^K)` preserving backward-excluded classes | 1401 |
| [`forward_word_mod_bijection`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1434) | `r ↦ d · r` is a bijection on `ZMod (2^L)` preserving forward word-following classes | 1434 |
| [`finite_sieve_survivor_family`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1473) | `n = 7 · 2^{2r} - 1` satisfies `3 ∣ n`, `2r` strict climbs, and `(3^{2r-1} · 7) % 4 = 1 ≠ 3` | 1473 |
| [`plus439_positivity_blocks_and_cycle`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1521) | `HasPositivityBlock 439`, `4513 % 4 = 1`, `(stepD 439)^[326] 4513 = 4513` | 1521 |
| [`rational_family_positivity_block`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1532) | Every odd `D > 1` with `3 ∤ D` has `HasPositivityBlock D` | 1532 |
| [`wave14b_boundary_summary`](../../Collatz/Wave14/SignSensitiveBackwardTree.lean#L1546) | Master summary bundling exact separations and finite-sieve barrier | 1546 |

### Countermodel Matrix

| Wave 13D Countermodel | What Wave 14B **Separates** | What **Survives** (does NOT separate) |
|---|---|---|
| **1. `3n - 1`** (`1, 5, 17`) | Root dead leaf `w(3) = 3` (jump to `11`); `¬ Coalesce 4 5`; `n_* = 5` and `17` are `5 mod 12` (disjoint from `{3,7} mod 12`); `5` and `17` sit on exact `3`-adic cycle boundaries `m = n` (`K = 2, 7`). | Asymptotic forward mod `2^L` and backward mod `3^K` sieve counts (`forward_word_mod_bijection`, `backward_sieve_class_bijection`), ordinary tree depth growth & residue mixing, Tao 1.3, KL `21/25`. |
| **2. `3n + 5`** (`1, 5, 19, 23, 187, 347`; `n_* = 3`) | Positivity block at `a = 1, k = 1`; root dead leaf `w(5) = 9` (jump to `41`); `¬ Coalesce 2 3`, `¬ Coalesce 4 5`; `4u`-coalescence gap is `+5` not `+1`. | Asymptotic sieve counts; **notably `n_* = 3` IS `3 mod 36` (`3 ∣ n`), surviving `3n+1`'s mod-12 and mod-36 `n_*` residue list** (it escapes `3n+5`'s mod-16 sieve only because `r ↦ 5r` maps `3` to `5^{-1}·3 ≡ 7 mod 16`, a climbing class). |
| **3. `3n + 439`** (`4513`, 48 circuits, 326 steps) | `HasPositivityBlock 439` (4 blocked slots `k ∈ {2,4,6,8}` at `a = 1`); `439 ≡ 3 mod 4` flips the mod-4 class so `4513 ≡ 1 mod 4` (excluded by `3n+1`'s `n_* ≡ 3 mod 4`). | Asymptotic sieve counts; large valley spread `4513 → 48,355,007` is untouched by backward-tree invariants. |
| **4. Rational family `famD/famX/famY`** (`D = 2^S - 3^K > 1`) | Every odd `D > 1` (`3 ∤ D`) fails `pos_odd_no_positivity_block_iff` (`rational_family_positivity_block`); forward threshold scales linearly with `D`. | Asymptotic sieve counts; rational two-circuit spread exponent remains unconstrained by tree-level sieves. |
| **5. Unit-switch squares `(10·mid)²`, `(01·mid)²` mod `2^x + 3^y`** | **Not separated** — orthogonal (modular collisions of cycle numerators, independent of backward-tree coverage). | Completely unaffected by Wave 14B. |

---

## Implications for Wave 15

1. **Retire finite-modulus tree sieves & root-tree mixing as standalone proof routes.** Even combining `2`-adic stopping-time exclusion, full `3`-adic climbing-word backward exclusion, and infinite Mersenne coalescence leaves a positive-density survivor set at every finite modulus, with `n = 7 · 2^{2r} - 1` surviving every finite horizon simultaneously.
2. **What is genuinely new and usable for Wave 15:**
   - The **exact Archimedean threshold reversal** (`plus_backward_word_exclusion` vs `minus_backward_word_boundary`) shows *precisely* how sign enters backward coverage: for `3n - 1`, cycles live literally on the `3`-adic backward-exclusion boundary `(3^K - 2^L) n = C(w)` (`5` at `K=2`, `17` at `K=7`), whereas for `3n + 1` every climbing word has unconditional strict descent `m < n` for all `n > C(w)/2^L`.
   - The **leaf impenetrability theorem** (`no_smaller_reaches_three_dvd`) isolates `3 ∣ n` as the exact bottleneck of backward-tree methods: any backward-coverage proof of `Collatz.Conjecture` MUST route multiples of `3` through **forward-then-backward coalescence** (such as `mersenne_pred_coalesce`) rather than pure backward predecessors.
   - Any viable Wave 15 attack on `Collatz.Conjecture` must couple `d = 1` integrality + the sign of `2^S - 3^K` + global (non-finite-horizon) orbit/circuit constraints — consistent with Wave 13D's sharp requirement.

## Reproduction

```sh
systemd-run --user --scope -p MemoryMax=14G lake env lean Collatz/Wave14/SignSensitiveBackwardTree.lean
python3 -B scripts/wave14_14b.py
```
