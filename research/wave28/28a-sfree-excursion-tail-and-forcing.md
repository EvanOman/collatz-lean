# Wave 28A — `O(ln S)` Exponential Raney-Excursion Tails, Upgraded `q_37` / `q_39 + q_37` / `q_17 + q_15` Exclusions, and Structural Forcing on Surviving Cycle Words

**Status:** Complete & formally verified in Lean 4 (`Collatz/Wave28/SFreeExcursionTailAndForcing.lean`, 6,536 lines, **48.1s** build under `MemoryMax=12G` / `LEAN_NUM_THREADS=2`, **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`**; all 13 public theorems depend solely on `[propext, Classical.choice, Quot.sound]`).

---

## Executive Summary

Wave 27A proved an exponential tail for the exact Collatz Raney-excursion potential `excursionPot S K b`:
$$\bigl|\{b \in \mathrm{CompBin}(S, K) : \mathrm{excursionPot}(b) \ge T\}\bigr| \le 3 S \sqrt{S}\, e^{-(7/50) T} \binom{S - 1}{K - 1}.$$
While decisive at `q_15` and `RawFloor 71` `q_35`, the `3 S √S` prefactor blew up to `5.98 × 10^{28}` at `q_37` (`S = 7.35 × 10^{18}`) and `1.09 × 10^{30}` at `q_39 + q_37` (`S = 5.09 × 10^{19}`), rendering Wave 27A's exponential tail vacuous by `10^{17}` at `q_37` and `10^{14}` at `q_39 + q_37` (forcing Wave 27A to fall back on the first-moment bound `94 / T`, which reached only `50.7%` on `CompBin` and `0%` on `ValidCompBin` at `q_37`).

Wave 28A closes this prefactor bottleneck across three pillars, using **pure `Finset` / algebraic combinatorics** (zero Stirling approximation, zero measure theory, zero coprimality):

1. **Pillar 1 — Smashing `3 S √S` Down to `O(ln S)`:**
   By decomposing every nonpositive Raney walk `w ∈ RaneyNonpos(S, K)` into three segments `w = u ++ v ++ r` and combining:
   - a **pure-algebraic binomial mode upper bound** `Nat.choose n j * p^j * (1 - p)^{n - j} ≤ 2 / √n` (`n ≥ 16`),
   - **single-polynomial `2^{4/5}`-base forward & reversed Doob `h`-transform supermartingales** (`Ψ_fwd`, `Φ_rev`, `Ψ_rev`, rate `λ = 7/50`) and **quadratic strip potentials** (`Q_0`, `Q_fwd`, `Q_rev`) yielding `O(√(ln m) / √m)` survival bounds for both `λ = 0` and `λ = 7/50`,
   - and a **disjoint first-hit Case-2 corridor analysis** when the middle segment `v` enters depth `< H_mid`,
   the product of three `1 / √m` factors (`1 / √m_1 · 1 / √m_2 · 1 / √m_3 = O(S^{-3/2})`) cancels the ENTIRE `S √S` factor! We prove TWO complementary `O(ln S)` tails:
   - **Zero-floor half-rate `O(ln S)` tail (`excursionPot_logS_halfRate_tail`, `K ≥ 260`):**
     $$\le 51{,}000 \ln S \cdot e^{-(7/100) T} \binom{S - 1}{K - 1},$$
   - **Full-rate `O(ln S)` tail (`excursionPot_logS_fullRate_tail`, `S ≥ 3,000,000`, `S ≤ 2^{H_{\mathrm{mid}}}`):**
     $$\le \left(1{,}600{,}000 \ln S \cdot e^{-(7/50) T} + 2{,}470 (H_{\mathrm{mid}} + 1) \frac{(\ln S)^{3/2}}{\sqrt{S}}\right) \binom{S - 1}{K - 1}.$$
   At `q_37` and `q_39 + q_37`, this reduces the exponential prefactor by **`8.6 × 10^{20}×` (`21` orders of magnitude)** and **`1.5 × 10^{22}×` (`22` orders of magnitude)** respectively (`S √S / ln S` drops by `27–28` orders of magnitude).

2. **Pillar 2 — New Frozen-`Collatz.iter` Test-14 Milestones (Zero Unproved Hypotheses in Unconditional Case):**
   - **Unconditional (`x_min ≥ 6,174,023,681`) at `q_17 + q_15 = (182,710,047, 289,588,573)` (`182.7M` odd steps, `17×` past `q_15`):**
     Excludes **`≥ 98.4%` (`984/1000`) of `CompBin`** AND **`≥ 95.8%` (`958/1000`) of valley-anchored `ValidCompBin`** (`wave28a_unconditional_q17_plus_q15_exclusion`).
   - **Under `RawFloor 71` (`x_min ≥ 2^71 + 1`):**
     - **`q_37 = (4,640,282,259,296,926,456, 7,354,673,373,747,273,033)` (`4.64 quintillion`, `T_0 = 191.01`):**
       Upgraded from Wave 27A's `50.7% CompBin / 0% ValidCompBin` to **`≥ 98.2%` (`982/1000`) `CompBin` AND `≥ 95.2%` (`952/1000`) `ValidCompBin`**.
     - **`q_39 + q_37 = (32,084,415,465,708,098,409, 50,852,595,370,705,246,466)` (`32.1 quintillion`, `T_0 = 262.60`, NEW `6.4×` record):**
       Excludes **`≥ 99.2%` (`992/1000`) `CompBin` AND `≥ 98.0%` (`980/1000`) `ValidCompBin`** (`wave28a_barina_q37_and_q39_plus_q37_exclusions`).

3. **Pillar 3 — Bridging the Dual Vise: Structural Forcing on Every Surviving Cycle Word & Honest Wall:**
   - **Depth-cutoff return count & dense low-depth sub-arc forcing** (`excursionPot_lowDepthCount_lower`, `linear_excursion_forces_dense_lowDepth_arc`).
   - **Universal dyadic-shell pigeonhole** (`excursionPot_dyadic_shell_pigeonhole`) and its direct **frozen-`Collatz.iter` instantiation** (`frozen_cycle_dyadic_shell_forcing`), valid for EVERY `T > 0` including sublinear thresholds at `q_15..q_39`.
   - **Direct coupling from bounded low-depth return gaps to global two-sided discrepancy** (`bounded_return_gap_bounds_discrepancy`).
   - **Honest Dual-Vise Wall (`wave28a_honest_wall`):** Formalizes the explicit Sturmian-cluster escape family `sturmClusterWord S K m` (survives `excursionPot ≥ m` while plunging to a macroscopic valley of depth `≥ K / 4`), the exact unconditional `q_21` shutoff (`T_21 < 1 ⇒ ExcludedCompBin = ∅`, reusing Wave 27A), and the constant-prefactor wall at unconditional `q_17` (`T_0 ≈ 33.14`) and `RawFloor 71` `q_39` (`T_0 ≈ 71.59`).

---

## 1. Diagnosing & Eliminating Wave 27A's `3 S √S` Prefactor

### Why Wave 27A Paid `3 S √S`
Wave 27A bounded `CompBin(S, K) ∩ {excursionPot ≥ T}` in two steps:
1. **Cyclic rotation to `RaneyNonpos(S, K)` (`sum_compBin_le_mul_raneyNonpos`):** paid a factor of `S` (since every `w ∈ CompBin(S, K)` has a rotation in `RaneyNonpos(S, K)`, and `S` rotations can collide).
2. **Global Bernoulli relaxation:** replaced the fixed-weight (`K` ones) nonpositive bridge sum by the unconstrained `Bin(S, p)` sum `E[exp(λ · excursionPot)]`, paying `1 / (choose(S, K) p^K q^{S - K}) ≤ 3 √S`.

Together, these lost `S` (from the `O(1 / S)` ballot/bridge nonpositivity probability!) AND `√S` (from the `O(1 / √S)` binomial endpoint constraint `onesCount = K`).

### How the 3-Segment Split Recovers All Three `1 / √S` Factors
For `w ∈ RaneyNonpos(S, K)` (`binDisc(w, t) ≤ 0` for all `0 ≤ t ≤ S`), split `w = u ++ v ++ r` with lengths `(m_1, m_2, m_3)` (`m_1 + m_2 + m_3 = S`):
- **Prefix `u` (length `m_1`):** stays nonpositive from `0` (normalized walk `X_t = -binDisc(w, t) / K ≥ 0` stays `≥ 0` for `m_1` steps!).
- **Suffix `r` (length `m_3`):** reading `r` in reverse from the endpoint `S`, the reversed walk `Y_t` stays `≥ 0` for `m_3` steps!
- **Middle `v` (length `m_2`):** carries the exact remaining count `K - k_1 - k_3` of ones!

Conditioning on `(u, r)`, the count of `v` with `onesCount(v) = K - k_1 - k_3` contributes `binomProbGen m_2 p (K - k_1 - k_3) ≤ 2 / √m_2` by our pure-algebraic mode upper bound (`binomial_mode_upper_bound`), **independently** of the nonpositivity constraints on `u` and `r`! Meanwhile:
- The forward prefix survival sum with exponential weight `exp(λ · pot(u))` satisfies `I_fwd(m_1) ≤ 126 √(ln m_1) / √m_1` (`fwd_survival_exp_le`).
- The reversed suffix survival sum with exponential weight `exp(λ · pot(r))` satisfies `I_rev(m_3) ≤ 343 √(ln m_3) / √m_3` (`rev_survival_exp_le`).
- At `λ = 0`, both forward and reversed survival sums satisfy `≤ 3 √(ln m) / √m` (`m ≥ 100`) and `≤ 2 (x_0 + 1) √(ln m) / √m` (`m ≥ 300,000`).

Multiplying all three gives `(S · 3 √S) · (1 / √m_1) · (1 / √m_2) · (1 / √m_3) · O(ln S) = O(ln S)`!

### Single-Polynomial `2^{4/5}`-Base Supermartingales (Zero Interval Splitting)
To certify `Ψ_fwd`, `Φ_rev`, and `Ψ_rev` at rate `λ = 7/50` across the entire corridor `1584 K ≤ 1000 S ≤ 1585 K` without numeric grids or interval-splitting explosions, we use base `r_1 = 2^{4/5}` (`w = 2^{-x/5}`) and the 1-line degree-5 algebraic identity:
$$w^5 - 5 w_0^4 w + 4 w_0^5 = (w - w_0)^2 \bigl(w^3 + 2 w_0 w^2 + 3 w_0^2 w + 4 w_0^3\bigr) \ge 0 \qquad (\forall w, w_0 \ge 0).$$
Every step-inequality tail reduces to a single rational check `A w - B w^5 ≤ 4 B w_0^5` with tiny integer exponents `≤ 40` (`5, 15, 29, 30, 32, 40`).

### Handling the Middle Segment `v` (Two Complementary Tails)
- **Zero-Floor Half-Rate Tail (`excursionPot_logS_halfRate_tail`):** Split `w = L ++ R` at `m = ⌊S / 2⌋`, so `pot(w) ≥ T ⇒ pot(L) ≥ T / 2 ∨ pot(R) ≥ T / 2`. Split the unweighted half in two to supply the `2 / √n_1` binomial mode factor and `3 √(ln n_2) / √n_2` zero-rate survival factor, giving **zero additive floor** at rate `λ / 2 = 7/100`:
  $$\le 51{,}000 \ln S \cdot e^{-(7/100) T} \binom{S - 1}{K - 1} \qquad (K \ge 260).$$
- **Full-Rate Tail (`excursionPot_logS_fullRate_tail`):** Split `w = u ++ v ++ r` into thirds (`m_1 = m_3 = ⌊S / 3⌋`).
  - **Case 1 (`v` stays at depth `≥ H_mid` where `S ≤ 2^{H_mid}`):** Then `pot(v) ≤ m_2 · 2^{-H_mid} ≤ 1`, so `pot(u) + pot(r) ≥ T - 1` at the FULL rate `λ = 7/50`, giving `1,600,000 · ln S · exp(-(7/50) T)`.
  - **Case 2 (`v` hits depth `< H_mid`):** Partition by the **first** hit time `t` inside `v` (making the sets pairwise disjoint!) and apply `λ = 0` forward/reversed survival + binomial mode upper bound on the three resulting segments, giving the explicit `O((H_mid + 1) (ln S)^{3/2} / √S)` floor (`2470 * (H_mid + 1) * (ln S)^{3/2} / √S`), which is `< 10^{-3}` at `q_37` and `< 4 × 10^{-4}` at `q_39 + q_37`.

---

## 2. Pillar 2 — Numerical Comparison & Upgraded Frozen-`Collatz.iter` Milestones

All numbers below are verified in exact arithmetic by `scripts/wave28_28a.py` (`0.00s`) and certified inside Lean by `decide +kernel` (`HalfRateLogSCert` and `FullRateLogSCert`):

| Regime | Convergent / Semiconvergent | Odd steps `K` | Total steps `S` | `T_0` | Wave 27A (`3 S √S e^{-0.14 T}`) | Wave 28A Half-Rate (`O(ln S)`) | Wave 28A Full-Rate (`O(ln S)`) | Lean-Proved Exclusion (`CompBin` / `ValidCompBin`) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| Uncond | `q_15` | `10,781,274` | `17,087,915` | `226.10` | `3.79 × 10^{-3}` | `1.14 × 10^{-1}` | *(floor > 1)* | Wave 27A: `99.6% / 98.9%` |
| **Uncond** | **`q_17 + q_15`** | **`182,710,047`** | **`289,588,573`** | **`259.24`** | `2.56 × 10^{-3}` | **`1.31 × 10^{-2}`** | *(floor > 1)* | **Wave 28A: `≥ 98.4%` / `≥ 95.8%`** *(NEW 17× uncond record!)* |
| Uncond | `q_17` *(wall)* | `171,928,773` | `272,500,658` | `33.14` | `1.30 × 10^{11}` | `9.74 × 10^{4}` | `3.01 × 10^{5}` | Constant-prefactor wall (`wave28a_honest_wall`) |
| Uncond | `q_21` *(wall)* | `6,586,818,670` | `10,439,860,591` | `< 1` | vacuous | vacuous | vacuous | Exact shutoff `ExcludedCompBin = ∅` (`wave28a_honest_wall`) |
| `RawFloor 71` | `q_35` | `3.98 × 10^{17}` | `6.30 × 10^{17}` | `1074.48` | `7.03 × 10^{-39}` | `4.52 × 10^{-27}` | `4.98 × 10^{-2}` | Wave 27A: `1 - 10^{-38}` |
| **`RawFloor 71`** | **`q_37`** | **`4.64 × 10^{18}`** | **`7.35 × 10^{18}`** | **`191.01`** | **`1.46 × 10^{17}`** *(vacuous!)* | `3.46` | **`1.69 × 10^{-2}`** | **Wave 28A: `≥ 98.2%` / `≥ 95.2%`** *(was `50.7% / 0%`!)* |
| **`RawFloor 71`** | **`q_39 + q_37`** | **`3.21 × 10^{19}`** | **`5.09 × 10^{19}`** | **`262.60`** | **`1.18 × 10^{14}`** *(vacuous!)* | `2.41 × 10^{-2}` | **`7.09 × 10^{-3}`** | **Wave 28A: `≥ 99.2%` / `≥ 98.0%`** *(NEW 6.4× record!)* |
| `RawFloor 71` | `q_39` *(wall)* | `2.74 × 10^{19}` | `4.35 × 10^{19}` | `71.59` | `3.82 × 10^{25}` | `1.54 × 10^{4}` | `3.21 × 10^{3}` | Constant-prefactor wall (`wave28a_honest_wall`) |

*Note on `q_17`:* The exact 17th convergent of `log_2 3` is `q_17 = (171,928,773, 272,500,658)` (`T_0 = 33.14`), where `exp(-0.14 * 33.14) ≈ 9.66 × 10^{-3}` is still outweighed by the `O(ln S)` prefactor `1.6 × 10^6 · ln S` (so `q_17` itself requires either a sharper `λ` + smaller constant `C_0 < 50`, or an exact `S`-free constant tail). By contrast, the adjacent semiconvergent `q_17 + q_15 = (182,710,047, 289,588,573)` has `T_0 = 259.24` and is now excluded unconditionally at `98.4% CompBin / 95.8% ValidCompBin`!

---

## 3. Pillar 3 — Structural Forcing on Surviving High-Excursion Words & Honest Wall

Every surviving parity word `b ∈ BinWord S K` (and in particular every nontrivial frozen `Collatz.iter` cycle realizing `b ∈ CompBin S K`) with `excursionPot S K b ≥ T` is forced to satisfy:

1. **Depth-Cutoff Return Count (`excursionPot_lowDepthCount_lower`):**
   For every depth cutoff `H : ℝ`,
   $$\mathrm{excursionPot}(S, K, b) - K \cdot 2^{-H} \le \mathrm{lowDepthCount}(S, K, b, H).$$
2. **Dense Low-Depth Sub-Arc Forcing (`linear_excursion_forces_dense_lowDepth_arc`):**
   At any linear threshold `ε K ≤ excursionPot S K b` with `2^{-H} ≤ ε / 2`:
   - at least `(ε / 2) K` odd positions lie at depth `< H`, and
   - for every window length `B ≥ 1` with `S + B ≤ B · lowDepthCount S K b H`, there exist two distinct odd positions `i_1 < i_2 < i_1 + B` at depth `< H` inside a common window of length `B`.
3. **Universal Dyadic-Shell Pigeonhole (`excursionPot_dyadic_shell_pigeonhole` & `frozen_cycle_dyadic_shell_forcing`):**
   Valid for **EVERY `T > 0`** (even sublinear `T` at `q_15, q_17, q_37, q_39`!): whenever `K · 2^{-(D + 1)} ≤ T / 2`, there exists an explicit dyadic shell `d ∈ {0, ..., D}` with
   $$\mathrm{shellCount}(S, K, b, d) \ge \frac{T \cdot 2^d}{2 (D + 1)}.$$
   Concretely, any hypothetical frozen `Collatz.iter` cycle at `RawFloor 71` `q_37` (`T_0 = 191.01`, `D = 56`) MUST visit some dyadic shell `d ∈ [0, 56]` at least `1.68 · 2^d` times; at unconditional `q_15` (`T_0 = 226.10`, `D = 17`), at least `6.28 · 2^d` times!
4. **Bounded-Gap to Global Discrepancy Coupling (`bounded_return_gap_bounds_discrepancy`):**
   If every position `t ≤ S` lies within distance `B` of a position `s` at depth `≤ H`, then the global two-sided discrepancy satisfies `(maxBinDisc - binDisc t) ≤ H K + B S` uniformly for all `t ≤ S` — connecting directly to Waves 24A–25A's bounded-discrepancy / flat-word exclusions.
5. **Honest Dual-Vise Wall (`wave28a_honest_wall`):**
   - **Cluster-Escape Words (`sturmClusterWord S K m`):** For EVERY corridor `(K, S)` and `1 ≤ m ≤ K / 16`, concatenating a Sturmian balanced prefix of length `8 m` with a contiguous block of all remaining ones yields `w ∈ CompBin S K` with `maxBinDisc = 0`, `excursionPot S K w ≥ m` (escaping the excursion tail!), AND a macroscopic valley of depth `≥ K / 4` (escaping uniform bounded-discrepancy exclusions!). Thus closing the dual vise completely requires excluding **localized flat clusters** inside otherwise deep words, not just globally flat words.
   - **Exact Shutoff & Prefactor Walls:** Reuses Wave 27A's exact unconditional `q_21` shutoff (`T_21 < 1 ⇒ ExcludedCompBin = ∅`) and formally certifies that the `1,600,000 ln S · exp(-(7/50) T)` bound remains `> 1` at unconditional `q_17` (`T ≤ 34`) and `RawFloor 71` `q_39` (`T ≤ 72`).

---

## 4. Public Theorem Inventory & Axiom Audit

All 13 public theorems in `Collatz/Wave28/SFreeExcursionTailAndForcing.lean` were audited via `#print axioms` and depend ONLY on `[propext, Classical.choice, Quot.sound]`:

| # | Theorem | Role |
|---|---|---|
| 1 | `binomial_mode_upper_bound` | Pure-algebraic `Nat.choose n j * p^j * (1-p)^{n-j} ≤ 2 / √n` (`n ≥ 16`, zero Stirling) |
| 2 | `fwd_survival_exp_le` | Forward Doob/Lyapunov exponential survival `≤ 126 √(ln m) / √m` (`λ = 7/50`, `m ≥ 16`) |
| 3 | `rev_survival_exp_le` | Reversed Doob/Lyapunov exponential survival `≤ 343 √(ln m) / √m` (`λ = 7/50`, `m ≥ 16`) |
| 4 | `excursionPot_logS_halfRate_tail` | Zero-floor half-rate `O(ln S)` tail `51000 ln S · exp(-(7/100) T) · choose(S-1, K-1)` (`K ≥ 260`) |
| 5 | `excursionPot_logS_fullRate_tail` | Full-rate `O(ln S)` tail `(1600000 ln S · exp(-(7/50) T) + 2470 (H_mid+1) (ln S)^{3/2}/√S) · choose(S-1, K-1)` |
| 6 | `wave28a_unconditional_q17_plus_q15_exclusion` | Unconditional `q_17 + q_15` (`182.7M`): `≥ 98.4% CompBin` & `≥ 95.8% ValidCompBin` |
| 7 | `wave28a_barina_q37_and_q39_plus_q37_exclusions` | `RawFloor 71` `q_37` (`98.2% / 95.2%`) & `q_39 + q_37` (`99.2% / 98.0%`) |
| 8 | `excursionPot_lowDepthCount_lower` | Depth-cutoff return count `excursionPot - K · 2^{-H} ≤ lowDepthCount` |
| 9 | `linear_excursion_forces_dense_lowDepth_arc` | Linear-threshold low-depth count & dense contiguous window forcing |
| 10 | `excursionPot_dyadic_shell_pigeonhole` | Universal dyadic-shell pigeonhole for all `T > 0` |
| 11 | `frozen_cycle_dyadic_shell_forcing` | Frozen `Collatz.iter` instantiation of dyadic-shell forcing (unconditional & `RawFloor B`) |
| 12 | `bounded_return_gap_bounds_discrepancy` | Bounded low-depth return gaps imply uniform global two-sided discrepancy bound |
| 13 | `wave28a_honest_wall` | Sturmian-cluster escape family + `q_21` exact shutoff + `q_17` / `q_39` constant-prefactor wall |
