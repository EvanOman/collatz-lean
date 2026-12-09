# Wave 15B — Attacking the Convergent-Close `F(w) mod (2^S - 3^K)` Corridor & Prime-Sieve Anatomy of `D_72 = 2^630138897 - 3^397573379`

## Status & Verification

- **Collatz Conjecture status:** Remains **OPEN**. Nothing here proves or refutes `Collatz.Conjecture`.
- **Lean module:** [`Collatz/Wave15/ConvergentCloseCorridor.lean`](../../Collatz/Wave15/ConvergentCloseCorridor.lean) — **39 public theorems** (1,456 lines, SHA-256 `0d10c2a39c1701d51a5bde05ad893d7e54bb9e20e5b5e977f5950f8c3724d006`).
- **Verification command:** `systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v lake env lean Collatz/Wave15/ConvergentCloseCorridor.lean`
  - **Exit code:** `0` — **0 errors, 0 warnings**
  - **Wall time:** **14.58 s** (`11.99 s` user + `2.68 s` sys, well under the 90 s budget)
  - **Peak RSS:** **6.76 GiB** (`7,086,864 KiB`, well under the 8 GiB ceiling; single targeted import `Collatz.Wave14.GlobalResidueObstructions`, zero `import Mathlib`)
  - **Proof-audit hygiene:** ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`; all **39** public theorems verified by EOF `#print axioms` as subsets of `[propext, Classical.choice, Quot.sound]` (2 use `[propext]`, 4 use `[propext, Quot.sound]`, 33 use `[propext, Classical.choice, Quot.sound]`).
- **Exact integer script:** [`scripts/wave15_15b.py`](../../scripts/wave15_15b.py) (SHA-256 `62a4c6061df5191e031b101308dca7f91abdca9751bf0d5dc64300eca119306d`) — `ALL EXACT CHECKS PASSED in 30.71s | Peak RSS (VmHWM): 32.65 MiB`.
- **Frozen target & isolation:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`); `Collatz.lean` and `research/LEDGER.md` untouched; only the three owned Wave 15B files were created.

---

## Pillar 1 — Dissecting & Closing All 215 Wave 14H Convergent-Close Survivors + Full Convergent Families

### Exact Decomposition of the 215 Wave 14H Survivors

Across all 710,607 positive nontrivial `m ∈ {3, 4, 5}` circuit words scanned in Wave 14H, **215 words** (exactly **47 cyclic orbits**) survived `F(σw) < crtMinQ · D` across all cuts. Exact dissection in `scripts/wave15_15b.py` shows **triple simultaneous failure** on 100% of them:

| `(K, S)` | `D = 2^S - 3^K` | Factorisation of `D` | Survivors (orbits) | `m` split | Open CRT gap `t = 0` at some cut | `⌊F/D⌋, ⌈F/D⌉` miss lattice | Multi-cut nearest-`q` fail | Prime fail `p ∣ D, p ∤ F` (per prime) | `3n+5` / `3n+13` hits |
|---|---|---|---:|---|---:|---:|---:|---|---:|
| `(5, 8)` | `13` | `13` | 6 (2) | `m=3: 6` | **6/6** | **6/6** | **6/6** | **6/6** (`13: 6`) | 0 / 6 |
| `(8, 13)` | `1,631` | `7 · 233` | 4 (1) | `m=4: 4` | **4/4** | **4/4** | **4/4** | **4/4** (`7: 4, 233: 4`) | 0 / 0 |
| `(10, 16)` | `6,487` | `13 · 499` | 202 (43) | `m=4: 42, m=5: 160` | **202/202** | **202/202** | **202/202** | **202/202** (`13: 187, 499: 200`) | 0 / 2 |
| `(17, 27)` | `5,077,565` | `5 · 71 · 14303` | 3 (1) | `m=3: 3` | **3/3** | **3/3** | **3/3** | **3/3** (`5: 3, 71: 3, 14303: 3`) | 0 / 0 |
| **Total** | — | — | **215 (47)** | `m=3: 9, 4: 46, 5: 160` | **215/215 (100%)** | **215/215 (100%)** | **215/215 (100%)** | **215/215 (100%)** (`smallest p: 200/215 = 93.02%`) | 0 / 8 |

### Extended Exact Convergent-Close Scans (`All m` and `m = 3..6`)

- **Complete all-`m` scans (0 `d = 1` cycles everywhere):**
  - `(5, 8)` (`m = 1..3`, 15 words): 7/15 below `crtMinQ`, 8/15 in `t = 0` open gap, 15/15 fail `13 ∣ F` (15 `3n+13` cycles).
  - `(8, 13)` (`m = 1..5`, 330 words): 326/330 below `crtMinQ`, 4/330 in `t = 0` open gap (all 4 fail `7` and `233`).
  - `(10, 16)` (`m = 1..6`, 2,002 words): 1,710/2,002 below `crtMinQ`, 292/2,002 in `t = 0` open gap (`13: 271`, `499: 284`, 15 `3n+13` cycles).
  - `(17, 27)` (`m = 1..10`, **2,042,975 words**): **0 `d = 1` cycles** across all `m`; the **only** `3n + 5` cycles are the 6 rotations of `187` (`m = 6`) and 7 rotations of `347` (`m = 7`). As `m` grows (`k_max` shrinks), below-`crtMinQ` survival rises from 0.069% (`m = 3`, 3 words) to 78.93% (`m = 10`, 9,030 / 11,440 words), illustrating the Pillar 3 dense-lattice transition.
- **Extended signatures (`m = 3..6`):**
  - `(12, 20)` (`D = 517,135 = 5 · 59 · 1753`, 28,182 words across `m = 3..6`): **100.000%** killed by `F < crtMinQ · D` (0 survivors; 1 `3n + 5` cycle at `m = 4`).
  - `(15, 24)` (`D = 2,428,309 = 13 · 186793`, 205,114 words across `m = 3..6`): 0 survivors for `m = 3, 4`; 150 (`m = 5`) and 1,382 (`m = 6`) survivors — **100%** killed by `t = 0` open CRT gap and multi-cut failure.
  - `(29, 46)` (`D = 1,738,366,812,781 = 39409 · 44110909`, `m = 3`: 45,360 words) & `(41, 65)` (`m = 3`: 197,340 words): **100.000%** killed by `F < crtMinQ · D` (0 survivors, forced by pigeonhole `k_max ≥ ⌈K/3⌉`).

### Lean 4 Formalization (Sections 1–2 of `ConvergentCloseCorridor.lean`)

- **General rotation-coupling & obstruction engine:**
  - `fallSum_rotate_identity`: `2^{S_a} · F(b ++ a) = 3^{K_a} · F(a ++ b) + D(a ++ b) · F(a)` in `ℕ`.
  - `prime_dvd_fallSum_rotate_iff`: for every prime `p ∣ D`, `p ∣ F(a ++ b) ↔ p ∣ F(b ++ a)`.
  - `no_cycle_of_open_crt_gap_at_rot`, `no_cycle_of_prime_mod_obstruction`, `multi_cut_quotient_coupling`.
  - `wave14h_all_215_survivor_orbits_open_gap_closed` & `wave14h_all_215_survivor_orbits_prime_closed`: kernel-verified closure of **all 47 cyclic orbits** (= all 215 Wave 14H survivors) simultaneously via `checkOpenGapT0` (`t = 0` open CRT gap) AND via an explicit prime factor `p ∈ {5, 7, 13, 499}` with `p ∣ D, p ∤ F(w)`.
- **Complete zero-Baker all-`m` convergent-close family exclusions:**
  - `bernoulli_nat_lower` + `linear_valley_bound_of_eliahou_pow` + `circuitPath_min_valley_linear_bound` + `dpath_min_valley_bounds`: pure-`ℕ` (zero-log, zero-Baker) exact valley ceiling `D · (3 N + d) ≤ d · K · 2^S` for all `3n + d` cycles.
  - `reachesOne_upto_1192` + `circuitPath_reaches_one_eq_one` + `no_nontrivial_cycle_of_eliahou_ceil`: self-contained strong-induction verification that every `1 ≤ n ≤ 1192` reaches `1` under `Collatz.iter`, closing **ALL `m ≥ 1`** for:
    - `convergent_5_8_complete_exclusion` (`x_min ≤ 31`, all 15 words),
    - `convergent_8_13_complete_exclusion` (`x_min ≤ 11`, all 330 words),
    - `convergent_10_16_complete_exclusion` (`x_min ≤ 31`, all 2,002 words),
    - `convergent_17_27_complete_exclusion` (`x_min ≤ 146`, all 2,042,975 words),
    - `convergent_29_46_complete_exclusion` (`x_min ≤ 386`, all `m`),
    - `convergent_41_65_complete_exclusion` (`x_min ≤ 1192`, all `m`).
  - `convergent_separation_d1_vs_d5_d13`: proves `(17, 27)` has zero nontrivial `d = 1` cycles while carrying `3n + 5`'s `187` (`m = 6`) and `347` (`m = 7`) cycles, and `(5, 8)` has zero nontrivial `d = 1` cycles while carrying `3n + 13`'s `251` (`m = 2`) and `283` (`m = 3`) cycles.

---

## Pillar 2 — Exact Prime Sieve & Local-Congruence Anatomy of `D_72 = 2^630138897 - 3^397573379`

Testing all **348,513 primes** `p < 5,000,000` (`pow(2, 630138897, p) == pow(3, 397573379, p)`, 1.34 s in Python) finds **EXACTLY THREE** prime factors of `D_72` below `5,000,000`, all strictly squarefree (`p^2 ∤ D_72`):

| Prime `p` | `p^2 ∣ D_72`? | `ord_p(2)` | `ord_p(3)` | `ord_p(3/2)` | `[(ℤ/pℤ)^× : ⟨2, 3⟩]` | Discrete log `3 ≡ 2^r (mod p)` | `p - 1` |
|---:|:---:|---:|---:|---:|---:|---|---|
| **5** | No | `4` | `4` | `2` | `1` | `3 ≡ 2^3 (mod 5)` | `2^2` |
| **431** | No | **`43`** | **`43`** | **`43`** | **`10`** | `3 ≡ 2^13 (mod 431)` | `2 · 5 · 43` |
| **5233** | No | `1308` | `436` | `654` | `4` | `3 ≡ 2^627 (mod 5233)` | `2^4 · 3 · 109` |

Combined squarefree factor: **`M_72 = 5 · 431 · 5233 = 11,277,115 ∣ D_72`**, with **zero** other prime factors `< 5,000,000`.

### Surrounding Positive Convergents of `log_2 3` (`q_1` through `q_27`, sieved `p < 1,000,000`)

| Convergent | `(K_n, S_n)` | `a_n` | All prime factors `p < 1,000,000` of `2^{S_n} - 3^{K_n}` |
|---|---|---:|---|
| `q_1` | `(1, 2)` | 1 | `[]` (`D = 1`) |
| `q_3` | `(5, 8)` | 2 | `[13]` (`D = 13`) |
| `q_5` | `(41, 65)` | 3 | `[19, 29, 17021]` |
| `q_7` | `(306, 485)` | 5 | `[929]` |
| `q_9` | `(15601, 24727)` | 23 | `[5]` |
| `q_11` | `(79335, 125743)` | 2 | `[23, 42937]` |
| `q_13` | `(190537, 301994)` | 1 | `[15661, 714517]` |
| `q_15` | `(10781274, 17087915)` | 1 | `[17, 41, 47, 2281]` |
| `q_17` | `(171928773, 272500658)` | 3 | `[]` *(no prime `< 10^6`)* |
| **`q_19` (`D_72`)** | **`(397573379, 630138897)`** | **1** | **`[5, 431, 5233]`** *(also complete `< 5 · 10^6`)* |
| `q_21` | `(6586818670, 10439860591)` | 1 | `[79, 1153]` |
| `q_23` | `(137528045312, 217976794617)` | 2 | `[]` *(no prime `< 10^6`)* |
| `q_25` | `(5409303924479, 8573543875303)` | 7 | `[]` *(no prime `< 10^6`)* |
| `q_27` | `(11571718688839, 18340740190704)` | 1 | `[23, 563, 1907, 18661]` |

### Lean 4 Formalization & Honest Boundary (Section 3 of `ConvergentCloseCorridor.lean`)

- **`modPow` / `modPow_eq` + `D72_prime_factors_kernel` + `D72_prime_orders_and_dlogs`:** Structurally recursive binary modular exponentiation (`modPowFuel 32`) kernel-verifies in milliseconds that `5`, `431`, `5233`, and `11,277,115` divide `D_72`, while `5^2`, `431^2`, `5233^2` do NOT, together with `2^43 ≡ 3^43 ≡ 1 (mod 431)` and `3 ≡ 2^13 (mod 431)`.
- **`prime_dvd_stubborn_fallSum` & `stubborn_72_excluded_of_prime_nonvanishing`:** ANY hypothetical 72-circuit cycle pinned by Wave 14A to `(K, S) = (397573379, 630138897)` MUST satisfy `5 ∣ F(cs)`, `431 ∣ F(cs)`, `5233 ∣ F(cs)`, and `11,277,115 ∣ F(b ++ a)` at **every** cyclic rotation `b ++ a`.
- **`fallSum_mod_431_periodic`:** Because `ord_431(2) = ord_431(3) = 43`, `F(w) % 431` is purely **43-periodic** in every circuit's `(k_i, l_i)` — collapsing the 397-million-bit exponent vector to `(k_i mod 43, l_i mod 43)`.
- **Honest Boundary (`boundary_D72_small_primes_insufficient`):** The explicit valid 72-circuit word `w72SmallPrimeWitness = [(1,1)]^70 ++ [(306, 30730), (397573003, 232534718)]` has `(K, S) = (397573379, 630138897)` AND satisfies **`11,277,115 ∣ circuitFallSum w72SmallPrimeWitness`** (kernel-verified via `witness_mod_zero`). Thus local congruences at the three primes `< 5,000,000` dividing `D_72` **cannot alone** close Wave 14A's stubborn cut; closing `m = 72` requires either the remaining `> 189`-million-digit cofactor of `D_72` or Wave 14A's Archimedean valley-profile / `2^35` prefix route.

---

## Pillar 3 — Exact Open-CRT-Gap Scaling vs. Convergent Quality

Combining the exact CRT lattice `x + 1 = crtMinQ k₀ l_last + t · (6 · 2^{k₀})` with the zero-Baker minimum-valley bound `D · (3 x_min + 1) ≤ K · 2^S` yields a **sharp quantitative phase boundary** (Section 4 of `ConvergentCloseCorridor.lean`):

1. **Exact Global Scaling Law (`open_crt_gap_index_bound`):** At the minimum-valley cut (`k₀`), the lattice index `t` satisfies
   $$18 \cdot 2^{k_0} \cdot t \cdot D + (3 \cdot \mathrm{crtMinQ}(k_0, l_{\text{last}}) - 2) \cdot D \le K \cdot 2^S.$$
2. **Sub-Threshold Regime — Pure Lattice Kill (`crt_subthreshold_exclusion_of_min_valley_rise`, `crt_all_rises_large_exclusion`):** Whenever `K · 2^S < (3 · 2^{k_i} - 2) · D` for every circuit `c_i ∈ w` — i.e., `min_i k_i > log_2((K · 2^S + 2D) / (3D))` — **zero** CRT lattice points fit below the cycle ceiling, unconditionally killing `w` with zero mod-`D` arithmetic.
3. **Sparse Single-Gap Regime (`crt_sparse_lattice_at_most_one_candidate`):** Whenever `K · 2^S < (18 · 2^{k_0} + 3 · crtMinQ - 2) · D`, at most **one** lattice point (`t = 0`, `F(w) = crtMinQ · D`) exists below the ceiling; this explains why **215 / 215** Wave 14H survivors (`m ∈ {3, 4, 5}`, where pigeonhole forces `k_max ≥ ⌈K/m⌉`) are trapped in the first open gap `t = 0`.
4. **Dense Convergent Regime — Honest Boundary (`crt_dense_lattice_scaling_lower`, `crt_dense_regime_convergent_witness`):** Once `k_max ≪ log_2(3^K / (6 D))` on a deep convergent, `crtLatticeCount` explodes:
   - On `(17, 27)` (`log_2(3^{17}/D) = 4.67`), `[(2,1)]^7 ++ [(1,1)]^3` (`k_max = 2`) has `crtLatticeCount ≥ 3` at cut 0 and `≥ 16` at cut 7.
   - On `D_72` (`log_2(3^{K_{72}}/D_{72}) ≈ 33.4`), the Wave 14A valley window `< 2^35` contains **`> 2.86 × 10^9`** CRT lattice points for `k₀ = 1` (`crtStep 1 = 12`). Pure CRT lattice spacing cannot close small-`k_max` deep convergents without genuinely global mod-`D` cancellation or orbit-height bounds.

---

## Wave 16 Priorities

1. **Unconditional 72-circuit closure:** Since small primes `< 5M` of `D_72` (`5, 431, 5233`) admit explicit valid 72-circuit solutions (`boundary_D72_small_primes_insufficient`) and the `< 2^35` valley window holds `2.86 × 10^9` CRT lattice points, the fastest unconditional path to 72 circuits remains Wave 14A's bit-parallel (SWAR) kernel-checked 9-circuit prefix certificate from `2^35` (or sharded raw floor to `2^35`).
2. **Push zero-Baker convergent exclusions to `(306, 485)`:** Our `no_nontrivial_cycle_of_eliahou_ceil` already gives `x_min ≤ 99,780` for `(306, 485)` (`q_7`), which plugs straight into Wave 9A's existing kernel raw floor `4,563,410,944` to close `(306, 485)` and `(15601, 24727)` (`q_9`) across ALL `m ≥ 1` in one line.
3. **Couple `fallSum_rotate_identity` with `mod 431` / subgroup-index constraints:** Investigate whether the index-10 subgroup `⟨2, 3⟩ ⊂ (ℤ/431ℤ)^×` (order 43) combined with Wave 14A's `≤ 10` low valleys restricts realizable `(k_i mod 43, l_i mod 43)` profiles on `m = 72`.
