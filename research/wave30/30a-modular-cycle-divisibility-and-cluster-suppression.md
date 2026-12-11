# Wave 30A: Universal Unconditional `D ∣ C(w)` Cycle Exclusion via Exact `ZMod D` Fourier + AM–GM Switch-Hypercube Anti-Concentration

- **Lean module:** `Collatz/Wave30/ModularCycleDivisibilityAndClusterSuppression.lean` (`23` public theorems, `3,961` lines, `0` errors, `0` warnings, all `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, elapsed wall-clock `53.80s`, peak RSS `7.56 GiB` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave30_30a.py` (`435` lines, exact `int`/`Fraction`, runtime `0.140s`, `0` failures)

---

## 1. Executive Summary

Wave 29R proved **Test 16**: every pure Archimedean `excursionPot` cycle exclusion hits a hard shutoff wall — `ExcludedCompBin = ExcludedValidCompBin = ∅` (`0.000%` excluded) unconditionally at **`q_21`** (`T_u < 1`) and even under `RawFloor 71` at **`q_43`** (`T_71 ≈ 0.6305 < 1`) — and leaves `2^{(1 - o(1)) H S}` surviving words in `ValidCompBin S K` (including `sturmConcat` and the `2^{K/4}` macroscopic-valley subword-avoiding cluster `dualViseSurvivor`) because `excursionPot` completely ignores **exact modular divisibility `D ∣ C(w)`** (`D = 2^S - 3^K`).

Wave 30A breaks the `q_21` / `q_43` shutoff wall **100% unconditionally on frozen `Collatz.iter`** (zero `RawFloor`, zero `x_min`, zero Stirling, zero integrals!) and directly suppresses Wave 29R's Test-16 surviving clusters to `O(1 / √K)` across **ALL** corridor signatures `(K, S) → ∞`:

1. **Exact Rotation-Invariant Divisibility on Frozen `Collatz.iter` (`realizesBinWord_dvd_binOffset`):**
   We prove the exact `ℕ` rotation law for the cycle numerator `C(b) = binOffset S K b`:
   $$2^u \cdot C(\mathrm{rotBin}\; u\; b) = 3^{r_u} \cdot C(b) + (2^S - 3^K) \sum_{\substack{t < u \\ b(t) = 1}} 3^{r_u - 1 - r_t} 2^t.$$
   Since `gcd(2^S - 3^K, 6) = 1`, exact divisibility `D ∣ C(b)` is **rotation-invariant**, and EVERY parity word `b ∈ BinWord S K` realized by a nontrivial periodic orbit of frozen `Collatz.iter` unconditionally satisfies `(2^S - 3^K) ∣ binOffset S K b`.
2. **Pillar 1 — Exact Additive Switch-Hypercube Linearity & `ZMod m` Fourier + AM–GM Anti-Concentration (`binOffset_switchWord_linear`, `zmod_hypercube_zero_count_le`, `switch_hypercube_mod_dvd_le`):**
   - Flipping any subset `ε ∈ {0, 1}^R` of `R` disjoint adjacent `[1, 0]` pairs `(p_j, p_j + 1)` leaves `onesCount` invariant and shifts `binOffset` **linearly and independently**:
     $$C(w_\varepsilon) = C(b_0) + \sum_{j : \varepsilon_j = 1} \delta_j, \qquad \delta_j = 3^{K - 1 - r_j} \cdot 2^{p_j}.$$
   - For **EVERY** modulus `m ≥ 1` with `gcd(m, 6) = 1` (including `m = D = 2^S - 3^K`!), every `δ_j` is a unit in `(ZMod m)ˣ`. Combining discrete Fourier orthogonality on `ZMod m`, elementary 5-line AM–GM, unit reindexing `ξ ↦ ξ · δ_j`, and the pure algebraic identity `‖1 + e_m(η)‖^{2r} = e_m(-r η)(1 + e_m(η))^{2r}` (zero `Real.cos`, zero integrals!) yields for `r := R / 2`:
     $$\frac{\#\{\varepsilon \in \{0,1\}^R : m \mid C(w_\varepsilon)\}}{2^R} \;\le\; \frac{1}{4^r} \sum_{\substack{k = 0 \\ m \mid (k - r)}}^{2r} \binom{2r}{k} \;\le\; \frac{1}{m} + \frac{m - 1}{m} \cdot \frac{\binom{2r}{r}}{4^r} \;\le\; \frac{1}{m} + \frac{1}{\sqrt{2r + 1}},$$
     and for every large modulus `r < m` (automatic for `m = D = 2^S - 3^K` at ALL `K ≥ 34` via T13's `two_log_power_bound_nine_of_two_le`!), ONLY `k = r` survives:
     $$\frac{\#\{\varepsilon \in \{0,1\}^R : D \mid C(w_\varepsilon)\}}{2^R} \;\le\; \frac{\binom{2r}{r}}{4^r} \;\le\; \frac{1}{\sqrt{2r + 1}}.$$
3. **Pillar 2 — Switch-Count Concentration & Universal All-Signature Exclusion Breaking `q_21` and `q_43` (`universal_arith_divisibility_cycle_exclusion`, `wave30a_breaks_q21_and_q43_shutoff_unconditionally`):**
   - Computing the exact first and second factorial moments of `switchCount` on `BinWord n k` (`∑ R = 2 M choose(n - 2, k - 1)`, `∑ R(R - 1) = 4 M(M - 1) choose(n - 4, k - 2)`) proves `Var(R) ≤ μ ≤ 2 K / 5` and `μ ≥ 0.35 K`, so Chebyshev bounds low-switch words (`R < 2 (K / 8)`) by `≤ 40 / K`.
   - Partitioning `CompBin S K` and `ValidCompBin S K` disjointly into canonical switch hypercubes proves that for **EVERY** corridor signature `(K, S)` (`100 ≤ K`, `1584 K ≤ 1000 S ≤ 1585 K`, `3^K < 2^S`), `D ∣ C(w)` **unconditionally** excludes at least
     $$1 - \frac{40}{K} - \frac{1}{\sqrt{2 \lfloor K / 8 \rfloor + 1}} \;\ge\; 1 - \frac{7}{\sqrt{K}} \;\longrightarrow\; 100\%$$
     of ALL `CompBin S K` AND `ValidCompBin S K` words!
   - **Direct Refutation of Wave 29R's Shutoff Signatures (Zero `RawFloor`):**
     - At **`q_21 = (6,586,818,670, 10,439,860,591)`** (`excursionPot` = `0.000%` excluded): **`> 99.99%`** (`≥ 9999 / 10000`, actual bound `≥ 99.9975%`) unconditionally excluded!
     - At **`q_43 = (205,632,218,873,398,596,256, 325,919,355,854,421,968,365)`** (even `RawFloor 71` `excursionPot` = `0.000%` excluded): **`> 99.9999999%`** (`≥ 999999999 / 1000000000`, actual bound `≥ 99.999999986%`) **unconditionally** excluded!
4. **Pillar 3 — Direct Suppression of Wave 29R's Test-16 Clusters & Honest Wall (`sturmConcat_excursion_safe_hypercube_suppression`, `dualViseSurvivor_cluster_arith_suppression`, `wave30a_honest_wall`):**
   - **Construction A (`sturmConcat` / `SurvValid`):** Every excursion-safe (`binDisc(p_j) + K ≤ 0`) `2^R` switch hypercube inside `SurvValid` preserves `ValidCompBin`, `maxBinDisc = 0`, and `excursionPot ≥ m`, and `D ∣ C(w)` unconditionally kills `≥ 1 - 1 / √(2 ⌊R/2⌋ + 1)` of it.
   - **Construction B (`dualViseSurvivor`):** Wave 29R's **ENTIRE** `2^{K/4}` macroscopic-valley cluster partitions disjointly into exact switch hypercubes of `binOffset` (preserving `onesCount v` and hence the trailing `remOnes` block identically!). Exact `Binomial(K/8, 1/2)` moments + Fourier unconditionally kill `≥ 1 - 4 / (K/8) - 1 / √(2 (K/64) + 1)` of ALL `2^{K/4}` words AND `≥ 1 - 8 / (K/8) - 2 / √(2 (K/64) + 1)` of **EVERY** subword-avoiding `AvoidSurv` cluster!
   - **Honest Wall (`wave30a_honest_wall`):** Explicitly certifies (i) the polynomial-vs-exponential entropy-rate wall (`choose(S-1, K-1) / √K` loses only `log K / (2 K) → 0` per odd step), (ii) exact tightness of universal unit-only AM–GM (`δ_j = 1, c_0 = -r` achieves `Hits.card = choose(2r, r)` exactly), and (iii) `3n - 1` control honesty (`5`-cycle `K = 2, D_- = 1` and `17`-cycle `K = 7, D_- = 139` survive cleanly, and the exact same `1 - 40/K - 1/√(2(K/8)+1)` bound holds on large-`K` `3n - 1` signatures!).

---

## 2. Quantitative Summary Table (Certified Unconditional Exclusions vs Wave 29R Shutoff)

| Signature | `K` | `S` | Wave 29R Pure `excursionPot` | Wave 30A Chebyshev `P(R < 2 r_0)` | Wave 30A Fourier `1 / √(2 r_0 + 1)` | Wave 30A Uncond. Survival Upper | Wave 30A Certified Uncond. Exclusion (`CompBin` & `ValidCompBin`) |
|---|---:|---:|---|---:|---:|---:|---|
| `q_15` | `10,781,274` | `17,087,915` | `≥ 99.6%` (uncond) | `3.71 × 10^{-6}` | `6.09 × 10^{-4}` | `6.13 × 10^{-4}` | `≥ 99.9387%` (via `universal_arith_divisibility_cycle_exclusion`) |
| **`q_21`** | `6,586,818,670` | `10,439,860,591` | **`0.000%` (`∅` shutoff!)** | `6.07 × 10^{-9}` | `2.46 × 10^{-5}` | `2.46 × 10^{-5}` | **`> 99.99%`** (`≥ 9999 / 10000`, actual `99.9975%`) |
| **`q_43`** | `205,632,218,873,398,596,256` | `325,919,355,854,421,968,365` | **`0.000%` (`∅` even under `RawFloor 71`!)** | `1.95 × 10^{-19}` | `1.39 × 10^{-10}` | `1.39 × 10^{-10}` | **`> 99.9999999%`** (`≥ 999999999 / 10^9`, actual `99.999999986%`) |
| **All `(K, S)`** (`K ≥ 100`) | arbitrary `K → ∞` | `1.584 K ≤ S ≤ 1.585 K` | **`0.000%` past `q_21` / `q_43`** | `≤ 40 / K` | `≤ 1 / √(2 ⌊K/8⌋ + 1)` | `≤ 7 / √K` | **`≥ 1 - 7 / √K → 100%` for ALL `K → ∞`** |

---

## 3. Strategic Takeaway: What Breaks the Entropy-Rate Wall Next?

Wave 30A proves that universal unit-only AM–GM anti-concentration on switch hypercubes permanently eliminates the `q_21` / `q_43` shutoff wall and kills `1 - O(1/√K) → 100%` of every parity-word space and dual-vise cluster — while `wave30a_honest_wall` pinpoints **exactly** why `O(1/√K)` is the ceiling of AM–GM:
- AM–GM treats all `R` switch steps `δ_j = 3^{K - 1 - r_j} · 2^{p_j} mod D` as if they were identical (`δ_j = 1`, where the hit count is genuinely `choose(2r, r) / 4^r = Θ(1 / √R)`).
- To drop the Shannon entropy rate per odd step (`2^{-c K}` instead of `O(1 / √K)`), future waves must exploit the **specific exponential-progression geometry** of `{3^{K - 1 - r_j} · 2^{p_j} mod D}` (multiplicative order / non-degeneracy of `{2^a 3^b mod D}`, e.g., via Littlewood–Offord / inverse sumset / Bourgain–Katz–Tao / `p`-adic lifting on prime-power divisors of `D`), coupled with sign-sensitive constraints that separate `3n + 1` (`2^S > 3^K`) from `3n - 1` (`3^K > 2^S`).

---

## 4. Formalized Public Theorem Inventory (`23` Public Theorems)

All `23` public theorems in `Collatz/Wave30/ModularCycleDivisibilityAndClusterSuppression.lean` compile with `0` errors, `0` warnings, and strictly `[propext, Classical.choice, Quot.sound]`:

| # | Public Theorem | Section | What It Formally Proves |
|---|---|---|---|
| 1 | `binOffset_rotBin_exact_id` | Sec. 1 | Exact `ℕ` rotation law `2^u · C(rotBin u b) = 3^{r_u} · C(b) + (2^S - 3^K) · tail` |
| 2 | `binOffset_dvd_rotBin_iff` | Sec. 1 | Exact rotation invariance `(2^S - 3^K) ∣ C(rotBin u b) ↔ (2^S - 3^K) ∣ C(b)` |
| 3 | `realizesBinWord_dvd_binOffset` | Sec. 1 | Unconditional frozen-`Collatz.iter` bridge: `RealizesBinWord S K n L b → (2^S - 3^K) ∣ binOffset S K b` |
| 4 | `arithExcluded_not_realized` | Sec. 1 | Every `b ∈ ArithExcludedCompBin S K` is unconditionally impossible as a frozen `Collatz.iter` cycle |
| 5 | `arithExcludedValid_not_realized` | Sec. 1 | Every `b ∈ ArithExcludedValidCompBin S K` is unconditionally impossible as a frozen `Collatz.iter` cycle |
| 6 | `binOffset_switchWord_linear` | Sec. 2 (Pillar 1) | Exact additive linearity `binOffset(switchWord cfg ε) = binOffset(b₀) + ∑_{ε_j = 1} 3^{K - 1 - r_j} 2^{p_j}` |
| 7 | `centralBinom_sq_mul_le` | Sec. 2 (Pillar 1) | Exact `ℕ` induction `(choose(2r, r))^2 * (2r + 1) ≤ 16^r` |
| 8 | `centralBinom_div_four_pow_le` | Sec. 2 (Pillar 1) | `choose(2r, r) / 4^r ≤ 1 / √(2r + 1)` |
| 9 | `mod_sum_choose_le` | Sec. 2 (Pillar 1) | Exact unimodal `ℕ` bound `m * ∑_{k ≡ r (mod m)} choose(2r, k) ≤ 4^r + (m - 1) * choose(2r, r)` |
| 10 | `zmod_hypercube_zero_count_le` | Sec. 2 (Pillar 1) | Pure algebraic `ZMod m` Fourier + AM–GM anti-concentration (exact binomial, general-`m`, and `r < m` bounds) |
| 11 | `switch_hypercube_mod_dvd_le` | Sec. 2 (Pillar 1) | Switch-hypercube `m ∣ binOffset` anti-concentration for every `m ≥ 1` with `Nat.Coprime m 6` |
| 12 | `partition_mod_dvd_bound` | Sec. 3 (Pillar 2) | Master disjoint switch-hypercube partition bound for any pair-flip-closed subset `A ⊆ Fin S → Bool` |
| 13 | `sum_switchCount_binWord` | Sec. 3 (Pillar 2) | Exact first moment `∑_{BinWord n k} switchCount = 2 M choose(n - 2, k - 1)` |
| 14 | `sum_switchCount_mul_pred_binWord` | Sec. 3 (Pillar 2) | Exact second factorial moment `∑_{BinWord n k} R(R - 1) = 4 M(M - 1) choose(n - 4, k - 2)` |
| 15 | `binWord_low_switchCount_chebyshev` | Sec. 3 (Pillar 2) | Corridor Chebyshev concentration `P(R < 2(K/8)) ≤ 40 / K` on `BinWord n k` (`CompBin` & `ValidCompBin`) |
| 16 | `corridor_two_pow_sub_three_pow_gt_S` | Sec. 3 (Pillar 2) | Automatic `S < 2^S - 3^K` for all `K ≥ 34, S ≤ 2K, 3^K < 2^S` via T13 `two_log_power_bound_nine_of_two_le` |
| 17 | `corridor_mod_dvd_exclusion_general` | Sec. 3 (Pillar 2) | Sign-agnostic `m ∣ binOffset` exclusion `≥ 1 - 40/K - 1/√(2(K/8)+1)` on `CompBin` & `ValidCompBin` |
| 18 | `universal_arith_divisibility_cycle_exclusion` | Sec. 3 (Pillar 2) | Universal unconditional `1 - 7/√K → 100%` frozen-`Collatz.iter` exclusion across ALL corridor `(K, S)` (`K ≥ 100`) |
| 19 | `wave30a_breaks_q21_and_q43_shutoff_unconditionally` | Sec. 3 (Pillar 2) | Direct unconditional smash of Wave 29R's `q_21` (`> 99.99%` vs `∅`) and `q_43` (`> 99.9999999%` vs `∅` even under `RawFloor 71`) |
| 20 | `sturmConcat_excursion_safe_hypercube_suppression` | Sec. 4 (Pillar 3) | Direct `1 - 1/√(2(R/2)+1)` suppression of excursion-safe switch hypercubes inside `sturmConcat` / `SurvValid` |
| 21 | `dualViseSurvivor_cluster_arith_suppression` | Sec. 4 (Pillar 3) | Direct `1 - O(1/√K)` suppression of Wave 29R's ENTIRE `2^{K/4}` `dualViseSurvivor` cluster & EVERY `AvoidSurv` cluster |
| 22 | `wave30a_honest_wall` | Sec. 4 (Pillar 3) | Entropy-rate wall (`log K / (2 K)`), exact AM–GM tightness (`choose(2r, r)`), `3n - 1` `5`-cycle/`17`-cycle & large-`K` mirror |
| 23 | `wave30a_modular_cycle_divisibility_master` | Sec. 4 (Capstone) | Master synthesis packaging all three pillars of Wave 30A |

---

## 5. Verification Log

- **Lean check:**
  ```bash
  systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave30/ModularCycleDivisibilityAndClusterSuppression.lean
  ```
  - Exit status: `0`
  - Elapsed wall-clock time: `53.80s`
  - Peak RSS: `7,925,072 KiB` (`7.56 GiB`)
  - Errors / warnings: `0` / `0`
  - `#print axioms` on all `23` public theorems: strictly `[propext, Classical.choice, Quot.sound]`
- **Python check:**
  ```bash
  timeout 30 python3 scripts/wave30_30a.py
  ```
  - Exit status: `0` (`0.140s`, all assertions passed)
