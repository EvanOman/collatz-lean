# Wave 21B — Zero-Baker Convergent Exclusions Beyond `(41, 65)` & Complete Prime-Order Anatomy of Stubborn Determinants `D(q_7) .. D(q_21)`

## Status & Verification

- **Collatz Conjecture status:** Remains **OPEN**. Nothing here proves or refutes `Collatz.Conjecture`.
- **Target addressed:** Open PR Target #3 in [`docs/STATUS.md`](../../docs/STATUS.md) (extending Wave 15B's zero-Baker all-`m` convergent exclusions beyond `q_5 = (41, 65)` through `q_7 = (306, 485)` and analyzing `q_9 .. q_21` + `q_21 + q_22` under all 13 Acceptance Tests from Waves 16D & 17F).
- **Lean module:** [`Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean`](../../Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean) — **29 public theorems** (1,848 lines, SHA-256 `034e11854acf05902822e0e1867a41d7082fd5ba0dc94811f0efc8ec56969401`).
- **Verification command:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave21/HigherConvergentsAndStubbornPrimes.lean`
  - **Exit code:** `0` — **0 errors, 0 warnings**
  - **Wall time:** **47.32 s** (`44.37 s` user + `2.99 s` sys, within `≤ 60 s` budget)
  - **Peak RSS:** **7.05 GiB** (`7,394,928 KiB`, well under `8 GiB` ceiling; single targeted import `Collatz.Wave15.ConvergentCloseCorridor`, ZERO `import Mathlib`, ZERO Baker/Padé imports, ZERO external `RawFloor` imports)
  - **Proof-audit hygiene:** ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`; all **29/29** public theorems verified by EOF `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Exact integer script:** [`scripts/wave21_21b.py`](../../scripts/wave21_21b.py) (363 lines, SHA-256 `c0453a91fe2ae83c598bf5ffbd6b8ba6fd3a4e09934282d9079ea92dc07ef2ad`) — `ALL WAVE 21B EXACT CHECKS PASSED in 5.35s` (`5.37 s` wall) | Peak RSS **20.58 MiB** (`21,076 KiB`), 100% exact `int` arithmetic, stdlib only.
- **Frozen target & isolation:** [`Collatz/Statement.lean`](../../Collatz/Statement.lean) unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`); `Collatz.lean`, `research/LEDGER.md`, and all existing files untouched.

---

## Pillar 1 — Zero-Baker Exclusions Beyond `(41, 65)` & Strict Epistemic Separation

To satisfy Acceptance Test 8 (sign-only non-vacuity), Test 2 (`3n + d` specificity), and the Wave 14D/15B small-prime honesty filter, Wave 21B explicitly separates **three distinct epistemic tiers**:

### Tier A — Strictly Zero-Descent, Zero-Baker, Zero-Floor Purely Arithmetic Exclusions

1. **`q_6 = (53, 84)` — Negative-Sign Lower Convergent (`q6_53_84_negative_sign_no_cycle`, Test 8 Flagged):**
   `2^84 < 3^53` (`D = 2^84 - 3^53 < 0`), so `(53, 84)` carries NO positive `CircuitPath` and NO `DPath d` for ANY `d ≥ 1` purely by sign. Under Acceptance Test 8, this is explicitly classified as a sign-negative lower convergent rather than counted as a positive-sign exclusion.
2. **Pure Prime-Order `m = 1` (1-Circuit Steiner) Exclusions (`no_one_circuit_cycle_of_prime_ord`, `stubborn_convergent_one_circuit_prime_exclusions`):**
   Whenever an odd prime `p ∣ (2^S - 3^K)` satisfies `2^{S - K} ≢ 1 (mod p)` (`ord_p(2) ∤ (S - K)`), `[⟨K, S - K⟩]` carries NO `d = 1` cycle AND NO `3n + d` cycle for ANY odd `d` coprime to `p` — with ZERO descent and ZERO Baker bounds. This unconditionally kills `m = 1` for `q_7` (`p = 929`), `q_9` (`p = 5`), `q_11` (`p = 23`), `q_13` (`p = 15661`), `q_15` (`p = 17`), `q_19` (`p = 5`), and `q_21` (`p = 79`).
3. **Pure Zero-Descent CRT-Subthreshold Exclusions (`crt_subthreshold_zero_descent_semiconvergents_and_q7`):**
   Without ANY descent check, ANY `RawFloor`, ANY Baker bound, or ANY prime factor (covering even `(135, 214) .. (258, 409)` which have ZERO prime factors `< 2,000,000`), every circuit word with `min_i k_i ≥ k_crit` — in particular every `m = 1` word — is unconditionally excluded:

| Signature `(K, S)` | Family / Role | Sign `D` | Primes `p < 2,000,000` (`v_p`) | Exact Eliahou ceil `B` | Zero-descent `k_crit` |
|---|---|---:|---|---:|---:|
| `(41, 65)` | `q_5` (Wave 15B) | `> 0` | `19, 29, 17021` (all `v=1`) | `1,192` | `11` |
| `(53, 84)` | `q_6` (lower conv.) | **`< 0`** | `11, 467` (all `v=1`) | *(sign-neg, Test 8)* | — |
| `(94, 149)` | `q_5 + q_6` (prompt & Farey) | `> 0` | `7^3` (`v=3`), `30809, 1765553` | `3,342` | `12` |
| `(135, 214)` | `q_6 + 2·q_5` (prompt) | `> 0` | `[]` *(0 primes `< 2M`)* | `2,159` | `12` |
| `(176, 279)` | `q_6 + 3·q_5` (prompt) | `> 0` | `[]` *(0 primes `< 2M`)* | `1,816` | `11` |
| `(217, 344)` | `q_6 + 4·q_5` (prompt) | `> 0` | `[]` *(0 primes `< 2M`)* | `1,652` | `11` |
| `(258, 409)` | `q_6 + 5·q_5` (prompt) | `> 0` | `[]` *(0 primes `< 2M`)* | `1,557` | `11` |
| `(147, 233)` | `q_5 + 2·q_6` (Farey) | `> 0` | `5` (`v=1`) | `6,724` | `13` |
| `(200, 317)` | `q_5 + 3·q_6` (Farey) | `> 0` | `2593, 6791` (all `v=1`) | `12,824` | `14` |
| `(253, 401)` | `q_5 + 4·q_6` (Farey) | `> 0` | `53` (`v=1`) | `27,113` | `15` |
| **`(306, 485)`** | **`q_7` (upper conv.)** | **`> 0`** | **`929` (`v=1`)** | **`99,780`** | **`17`** |
| `(15601, 24727)` | `q_9` (upper conv.) | `> 0` | `5^2` (`v=2`), `1051459` (`v=1`) | `285,820,186` *(lin.)* | `29` |

### Tier B — Self-Contained Zero-External-`RawFloor`, Zero-Baker All-`m` Closures Through `q_7` & ALL `1 ≤ K ≤ 970`

Extending Wave 15B's self-contained `reachesOne_upto_1192` + pure-`ℕ` Eliahou engine (still importing ZERO `RawFloor` modules and ZERO Baker/Padé modules):

- **Slope-Monotonicity Engine (`no_nontrivial_cycle_of_slope_ge`):** One ceiling `B` at `(K₀, S₀)` closes EVERY positive-sign pair `(K, S)` with `S₀ · K ≤ K₀ · S` across ALL `m ≥ 1`.
  - Using ONLY Wave 15B's `reachesOne_upto_1192` (`all_multiples_q5_complete_exclusion`): closes **ALL `(K, S)` with `65 · K ≤ 41 · S`**, including **ALL infinitely many multiples `A · q_5 = (41 A, 65 A)` (`∀ A ≥ 1, ∀ m ≥ 1`)**.
- **Self-Contained Mod-32 Compressed Descent (`reachesOne_upto_99780`):** Proves `∀ n ∈ [1, 99780], ∃ t, Collatz.iter t n = 1` via exact algebraic drops on 28/32 residue classes (`0 mod 2`, `1 mod 4`, `3 mod 16`, `11 mod 32`, `23 mod 32`) plus divide-and-conquer compressed descent `checkPow2` on the 4 surviving mod-32 classes `{7, 15, 27, 31}` (`12,472` integers, max `135` compressed steps, `190,760` total compressed steps).
- **Complete All-`m` Zero-Baker Closures Beyond `(41, 65)`:**
  - `slope_q7_complete_exclusion`: EVERY closed `CircuitPath x cs x` with `485 · K ≤ 306 · S` has `x = 1`.
  - `no_cycle_zero_floor_94_149`, `no_cycle_zero_floor_135_214`, `no_cycle_zero_floor_176_279`, `no_cycle_zero_floor_217_344`, `no_cycle_zero_floor_258_409` (all 5 positive prompt intermediate pairs).
  - `no_cycle_zero_floor_farey_semiconvergents` (all 4 true Farey upper semiconvergents `(94, 149), (147, 233), (200, 317), (253, 401)`).
  - **`no_cycle_zero_floor_306_485`** (`q_7 = (306, 485)`, ALL `m ≥ 1`) and **`all_multiples_q7_complete_exclusion`** (ALL infinitely many multiples `A · q_7 = (306 A, 485 A)`, `∀ A ≥ 1, ∀ m ≥ 1`).
  - **`all_odds_le_970_complete_exclusion`:** Kernel-verifies via iterative Farey loop `checkFareyLoop` that EVERY `1 ≤ K ≤ 970` with `3^K < 2^S` satisfies `485 · K ≤ 306 · S` (sharp: the first stricter pair is `q_7 + q_8 = (971, 1539)` with `x_min ≤ 330,749`), closing **ALL `1 ≤ K ≤ 970`, ALL `S`, ALL `m ≥ 1`** with zero Baker bounds and zero external `RawFloor`!
- **Honest Boundary at `q_9 = (15601, 24727)`:** `q_9` has exact linear valley ceiling `285,820,186` (too large for self-contained descent without `RawFloor`), and as proved in Pillar 2 below, its small primes (`5^2, 1051459`) admit an explicit 3-circuit solution. Thus closing `q_9` for all `m` genuinely requires either a descent floor `≥ 2.86 × 10^8` or global mod-`D(q_9)` / higher-prime structure beyond `< 2,000,000`.

---

## Pillar 2 — Complete `< 2,000,000` Prime-Factor, LTE, Order & Periodicity Anatomy of Stubborn Determinants `D(q_7) .. D(q_21)` & `D(q_21 + q_22)`

Sieving ALL **148,931 primes** `5 ≤ p < 2,000,000` (`pow(2, S, p) == pow(3, K, p)`) across all eight stubborn upper convergents `q_7 .. q_21` plus the Bařina `2^71` Eliahou–Hercher minimum `q_21 + q_22` (and kernel-verifying every single prime factor, exact LTE valuation `v_p(D)`, exact multiplicative orders `ord_p(2), ord_p(3)`, and small-prime-free certificates via 64-bit `modPow64` in `stubborn_convergent_prime_divisors`, `no_small_prime_dvd_q17_barina_and_prompt_intermediates`, and `stubborn_convergent_exact_orders`):

| Convergent | `(K, S)` | Prime `p < 2M` | `v_p(D)` | `ord_p(2)` | `ord_p(3)` | `ord_p(3/2)` | Period `L_p` | Index `(p-1)/L_p` | Combined `M(q_k) ∣ D(q_k)` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `q_7` | `(306, 485)` | `929` | `1` | `464` | `928` | `928` | `928` | `1` | `929` |
| `q_9` | `(15601, 24727)` | **`5`** | **`2`** | `4` *(20 mod 25)* | `4` *(20 mod 25)* | `2` | `4` *(20)* | `1` | `26,286,475` |
| `q_9` | `(15601, 24727)` | **`1,051,459`** *(new)* | `1` | `1,051,458` | `1,051,458` | `175,243` | `1,051,458` | `1` | `26,286,475` |
| `q_11` | `(79335, 125743)` | `23` | `1` | `11` | `11` | `11` | `11` | `2` | `987,551` |
| `q_11` | `(79335, 125743)` | `42,937` | `1` | `3,578` | `10,734` | `5,367` | `10,734` | `4` | `987,551` |
| `q_13` *(K₀ floor)* | `(190537, 301994)` | `15,661` | `1` | `15,660` | `7,830` | `15,660` | `15,660` | `1` | `11,190,050,737` |
| `q_13` *(K₀ floor)* | `(190537, 301994)` | `714,517` | `1` | `238,172` | `10,826` | `238,172` | `238,172` | `3` | `11,190,050,737` |
| `q_15` | `(10781274, 17087915)` | `17` | `1` | `8` | `16` | `16` | `16` | `1` | `114,851,996,244,649` |
| `q_15` | `(10781274, 17087915)` | `41` | `1` | `20` | `8` | `40` | `40` | `1` | `114,851,996,244,649` |
| `q_15` | `(10781274, 17087915)` | `47` | `1` | `23` | `23` | `23` | `23` | `2` | `114,851,996,244,649` |
| `q_15` | `(10781274, 17087915)` | `2,281` | `1` | `190` | `228` | `1,140` | `1,140` | `2` | `114,851,996,244,649` |
| `q_15` | `(10781274, 17087915)` | **`1,537,031`** *(new)* | `1` | `768,515` | `153,703` | `69,865` | `768,515` | `2` | `114,851,996,244,649` |
| `q_17` | `(171928773, 272500658)` | *none `< 2M`* | — | — | — | — | — | — | `1` *(kernel: `∤` all `p ≤ 1000`)* |
| `q_19` (`D_72`) | `(397573379, 630138897)` | `5, 431, 5233` | `1,1,1` | `4, 43, 1308` | `4, 43, 436` | `2, 43, 654` | `4, 43, 1308` | `1, 10, 4` | `11,277,115` |
| **`q_21` (`m = 75`)** | **`(6586818670, 10439860591)`** | **`79`** | **`1`** | **`39`** | **`78`** | **`26`** | **`78`** | **`1`** | **`91,087`** |
| **`q_21` (`m = 75`)** | **`(6586818670, 10439860591)`** | **`1,153`** | **`1`** | **`288`** | **`576`** | **`64`** | **`576`** | **`2`** | **`91,087`** |
| **`q_21 + q_22` (`2^71`)** | **`(72057431991, 114208327604)`** | ***none `< 2M`*** | — | — | — | — | — | — | **`1`** *(kernel: `∤` all `p ≤ 1000`)* |

### General Periodic Congruences & Honest Small-Prime / CRT Boundaries

1. **General Periodic `fallSum` & `bohmNum` Reduction (`fallSum_mod_periodic_general`, `bohmNum_mod_periodic_general`, `stubborn_convergent_periodic_fallsum_congruences`):**
   Whenever `2^L ≡ 3^L ≡ 1 (mod M)` (`M > 1, L > 0`), BOTH `circuitFallSum w % M` and Böhm–Sontacchi `bohmNum k d % M` depend purely on exponents modulo `L`. Every closed `CircuitPath` (at every cyclic rotation) and every Böhm–Sontacchi cycle at `q_7 .. q_21` must vanish modulo `M(q_k)`.
2. **Honest Small-Prime & CRT Insufficiency Across ALL Prime-Bearing Stubborn Convergents (`q21_small_prime_census_and_crt_boundary`, `q7_q9_q11_q13_q15_small_prime_insufficient`):**
   Extending Wave 15B's `boundary_D72_small_primes_insufficient` to EVERY remaining stubborn convergent, we kernel-verify explicit valid circuit words `w` with exact `(K, S) = (q_k, p_k)` whose `circuitFallSum w` is simultaneously divisible by the **ENTIRE** `< 2,000,000` prime-power product `M(q_k)`:
   - **`q_7 = (306, 485)` (`M = 929`):** `[⟨1, 48⟩, ⟨305, 131⟩]` (`m = 2`) satisfies `929 ∣ gcd(D(q_7), F(w))`, yielding an **explicit kernel-verified `3n + d` cycle with `d = D(q_7) / 929` (odd, `929 ∤ d`)**!
   - **`q_9 = (15601, 24727)` (`M = 25 · 1,051,459 = 26,286,475`):** `[⟨1, 703⟩, ⟨5, 2058⟩, ⟨15595, 6365⟩]` (`m = 3`).
   - **`q_11 = (79335, 125743)` (`M = 23 · 42,937 = 987,551`):** `[⟨1, 220⟩, ⟨1, 232⟩, ⟨79333, 45956⟩]` (`m = 3`).
   - **`q_13 = (190537, 301994)` (`M = 15,661 · 714,517 = 11,190,050,737`):** `[⟨1, 28830⟩, ⟨3, 22246⟩, ⟨190533, 60381⟩]` (`m = 3`).
   - **`q_15 = (10781274, 17087915)` (`M = 17·41·47·2281·1537031 = 114,851,996,244,649`):** `[⟨1, 299378⟩, ⟨16, 462283⟩, ⟨10781257, 5544980⟩]` (`m = 3`).
   - **`q_21 = (6586818670, 10439860591)` (`m = 75` entry, `M = 79 · 1,153 = 91,087`):** BOTH `[⟨40, 409⟩, ⟨6586818630, 3853041512⟩]` (`m = 2`) AND the exact **75-circuit** witness `[(1,1)]^73 ++ [⟨68, 1678⟩, ⟨6586818529, 3853040170⟩]` (`m = 75`) satisfy `91,087 ∣ circuitFallSum w`. Moreover, `q_21`'s `m = 75` valley window `[2^35, 2^42)` contains **`> 3.636 × 10^{11}`** CRT-admissible lattice points for `k_0 = 1`.
   - **`q_21 + q_22 = (72057431991, 114208327604)` (Bařina `2^71` Eliahou–Hercher minimum):** Satisfies unimodularity `p_21 · q_22 - q_21 · p_22 = 1` and has **ZERO** prime factors `< 2,000,000` (kernel-verified `∤` all `p ≤ 1000`), completely sealing pure small-prime filters at the `2^71` frontier.

---

## Complete Theorem Index (29 Public Theorems, All Audited)

| Section | Theorem | Role |
|---|---|---|
| 1 (Tier A) | `q6_53_84_negative_sign_no_cycle` | Exact `2^84 < 3^53` lower-convergent sign exclusion (Test 8 flagged) |
| 1 (Tier A) | `no_one_circuit_cycle_of_prime_ord` | General zero-descent prime-order `m = 1` exclusion for all `3n + d` (`gcd(d, p) = 1`) |
| 1 (Tier A) | `crt_subthreshold_zero_descent_semiconvergents_and_q7` | Pure zero-descent CRT-subthreshold exclusions for all 9 positive pairs `q_5 .. q_7` |
| 2 (Tier B) | `no_nontrivial_cycle_of_slope_ge` | Slope-monotonicity upgrade of Wave 15B's pure-`ℕ` Eliahou engine |
| 2 (Tier B) | `all_multiples_q5_complete_exclusion` | All `65K ≤ 41S` and all `A · q_5` (`∀ A ≥ 1, m ≥ 1`) via `B = 1192` |
| 2 (Tier B) | `reachesOne_upto_99780` | Self-contained mod-32 algebraic + compressed kernel descent `1 ≤ n ≤ 99,780` |
| 2 (Tier B) | `slope_q7_complete_exclusion` | Master zero-Baker all-`m` exclusion for ALL `485K ≤ 306S` |
| 2 (Tier B) | `no_cycle_zero_floor_94_149` .. `no_cycle_zero_floor_258_409` (5 thms) | Complete all-`m` zero-Baker exclusions for all 5 positive prompt intermediate pairs |
| 2 (Tier B) | `no_cycle_zero_floor_farey_semiconvergents` | Complete all-`m` zero-Baker exclusions for all 4 true Farey upper semiconvergents `q_5 + j·q_6` |
| 2 (Tier B) | `no_cycle_zero_floor_306_485` | Complete all-`m` zero-Baker exclusion of `q_7 = (306, 485)` |
| 2 (Tier B) | `all_multiples_q7_complete_exclusion` | Complete all-`m` zero-Baker exclusion of ALL multiples `A · q_7` (`∀ A ≥ 1`) |
| 2 (Tier B) | `all_odds_le_970_complete_exclusion` | Universal zero-Baker all-`m` exclusion of EVERY `1 ≤ K ≤ 970` (sharp below `q_7 + q_8 = 971`) |
| 3 (Pillar 2A) | `modPow64_eq`, `dvd_two_pow_sub_three_pow_of_modPow64`, `not_dvd_two_pow_sub_three_pow_of_modPow64` | 64-bit fast kernel binary modular exponentiation (`e < 2^64`) |
| 3 (Pillar 2A) | `stubborn_convergent_prime_divisors` | Kernel-verified primality, `p^{v_p} ∣ D`, `p^{v_p+1} ∤ D`, and `M(q_k) ∣ D` for `q_7..q_21` |
| 3 (Pillar 2A) | `intermediate_semiconvergent_prime_divisors` | Kernel-verified prime factors of `(94, 149)` (`7^3 ∣ D`), `(147, 233)`, `(200, 317)`, `(253, 401)` |
| 3 (Pillar 2A) | `no_small_prime_dvd_q17_barina_and_prompt_intermediates` | Kernel proof that NO prime `p ≤ 1000` divides `D(q_17)`, `D(q_21 + q_22)`, or `(135,214)..(258,409)` |
| 3 (Pillar 2A) | `stubborn_convergent_exact_orders` | Kernel-verified exact multiplicative orders `ord_p(2), ord_p(3)` for all key stubborn primes |
| 4 (Pillar 2B) | `fallSum_mod_periodic_general`, `bohmNum_mod_periodic_general` | General `L`-periodicity of `circuitFallSum` and `bohmNum` mod `M` |
| 4 (Pillar 2B) | `stubborn_convergent_periodic_fallsum_congruences` | Periodic congruences + mandatory divisibility at every rotation & on `bohmNum` for `q_7..q_21` |
| 4 (Pillar 2B) | `stubborn_convergent_one_circuit_prime_exclusions` | Zero-descent prime-order `m = 1` exclusions across `q_7..q_21` (all `3n + d`, `gcd(d, p) = 1`) |
| 5 (Pillar 2C) | `q21_small_prime_census_and_crt_boundary` | `q_21` (`m = 2` & `m = 75`) small-prime insufficiency, `> 3.636 × 10^{11}` CRT window, & `q_21 + q_22` census |
| 5 (Pillar 2C) | `q7_q9_q11_q13_q15_small_prime_insufficient` | Explicit small-prime insufficiency witnesses for `q_7..q_15` + explicit `3n + d` (`929 ∤ d`) cycle at `q_7` |
