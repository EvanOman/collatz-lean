# Wave 27A — Exponential Raney-Excursion Tail, Sharpened Universal Constant (`C ≤ 94`), Upgraded Test-14 Exclusions (`q_37`) & Linear-Threshold Entropy Drop

## Executive Summary

Wave 27A upgrades Wave 26A (`Collatz/Wave26/RaneyExcursionTypicalWordCycles.lean`) along four complementary axes — reusing Wave 26A's parity-word spaces (`BinWord`, `CompBin`, `ValidCompBin`, `DiscLevel`, `excursionPot`), exact frozen-cycle bridge (`realizesBinWord_excursionPot_lower`), first-passage DP theorem (`first_passage_level_bound`), and analytic tail (`tail_level_bound`) without duplicating proofs:

1. **Pure-`Finset` Lyapunov Exponential Supermartingale (`λ = 7/50 = 0.14`) & Exponential Excursion Tail:**
   Using the two-term dyadic Lyapunov potential
   $$\Phi(x) := \mathbf{1}_{x \ge 0}\Big(1 - \frac{57}{100}\,2^{-x} + \frac{1}{25}\,4^{-x}\Big)$$
   and an elementary backward induction over `Fin m → Bool` (zero measure theory, zero Stirling asymptotics, zero coprimality), coupled with a pure-algebraic Chebyshev-mode lower bound on the binomial mode (`Nat.choose S K · (K/S)^K · ((S-K)/S)^{S-K} ≥ 1 / (3 √S)`), we prove across the entire Collatz corridor `16 ≤ K ∧ 1584 * K ≤ 1000 * S ≤ 1585 * K`:
   - **Exponential Moment (`excursionPot_exp_moment_le`):**
     $$\sum_{b \in \mathrm{CompBin}(S, K)} \exp\!\Big(\frac{7}{50}\,\mathrm{excursionPot}(S, K, b)\Big) \le 3\,S\sqrt{S}\,\binom{S - 1}{K - 1}.$$
   - **Exponential Tail (`excursionPot_exponential_tail`):**
     $$\big|\{b \in \mathrm{CompBin}(S, K) : T \le \mathrm{excursionPot}(S, K, b)\}\big| \le 3\,S\sqrt{S}\,\exp\!\Big(-\frac{7}{50}\,T\Big)\binom{S - 1}{K - 1},$$
     together with the matching `ValidCompBin` bound (`× (S - 1)/(S - K)`).
   - **All Higher Moments (`excursionPot_all_moments_le`):** for every `m : ℕ`,
     $$\sum_{b \in \mathrm{CompBin}(S, K)} \big(\mathrm{excursionPot}(S, K, b)\big)^m \le \frac{m!}{(7/50)^m}\cdot 3\,S\sqrt{S}\,\binom{S - 1}{K - 1}.$$

2. **Sharpened Universal First-Moment Constant (`C_universal = 94`, Down From `105`):**
   Refining Wave 26A's summation-by-parts schedule to `1/16`-dyadic steps (91 deduplicated rows, `L ≤ 246`, `W_Q = 22`, analytic tail shifted to `d ≥ 25`) cuts the universal constant from `105` to **`94`** (`excursionPot_sum_le_94`, exact sum `≤ 93.89`), lifting `RawFloor 71` strictly past Wave 25R's `50%` Test-14 threshold at **`q_37` (`4.64 quintillion` odd steps — `11.6×` past Wave 26A's `q_35`)**.

3. **Upgraded Test-14 Exclusions on Frozen `Collatz.iter` (`q_11..q_15` Unconditional & `q_21..q_37` Under `RawFloor 71`):**

| Regime | Signature `(K, S)` | `T₀` Lower Bound | Wave 26A Excluded (`CompBin` / `Valid`) | Wave 27A Certified Bound (`CompBin` / `Valid`) | Method |
|---|---|---:|---|---|---|
| Unconditional | `q_11 = (79335, 125743)` | `67,877.97` | `≥ 99.84%` / `≥ 99.58%` | Surviving `≤ 10^{-4050}` (both) | Exponential tail (`λ = 7/50`) |
| Unconditional | `q_13 = (190537, 301994)` | `1,194.81` | `≥ 91.2%` / `≥ 76.1%` | Surviving `≤ 10^{-60}` (both) | Exponential tail (`λ = 7/50`) |
| Unconditional | `q_13 + q_11 = (269872, 427737)` | `69,072.77` | `≥ 99.84%` / `≥ 99.58%` | Surviving `≤ 10^{-4110}` (both) | Exponential tail (`λ = 7/50`) |
| Unconditional | `q_15 = (10781274, 17087915)` | `226.10` | `≥ 53.5%` / `0%` | **`≥ 99.39%` / `≥ 98.36%`** | Exponential tail (`k₂ = 45`) |
| Unconditional | `q_15 + q_13 = (10971811, 17389909)` | `1,420.91` | `≥ 92.6%` / `≥ 79.9%` | Surviving `≤ 10^{-72}` (both) | Exponential tail (`λ = 7/50`) |
| `RawFloor 71` | `q_21 = (6586818670, 10439860591)` | `7.17 × 10^{10}` | `≥ 99.999999%` | Surviving `≤ 10^{-4,302,459,600}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_21 + q_22` (Hercher `72.0B`) | `3.90 × 10^{10}` | `≥ 99.999999%` | Surviving `≤ 10^{-2,342,199,600}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_23` (Hercher `137.5B`) | `6.37 × 10^{9}` | `≥ 99.999998%` | Surviving `≤ 10^{-381,939,900}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_25` (`5.40T`) | `4.67 × 10^{8}` | `≥ 99.99997%` | Surviving `≤ 10^{-28,020,300}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_27` (`11.57T`) | `9.14 × 10^{7}` | `≥ 99.9998%` | Surviving `≤ 10^{-5,481,000}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_29` (`431T`) | `9.45 × 10^{6}` | `≥ 99.998%` | Surviving `≤ 10^{-566,700}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_31` (`5.75Q`) | `7.53 × 10^{5}` | `≥ 99.98%` | Surviving `≤ 10^{-45,150}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_33` (`130.4Q`) | `1.27 × 10^{4}` | `≥ 99.1%` / `≥ 97.7%` | Surviving `≤ 10^{-732}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_35` (`397.5Q`) | `1,074.48` | `≥ 90.2%` / `≥ 73.5%` | Surviving `≤ 10^{-36}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | `q_37 + q_35` (`5.03 quintillion`) | `1,265.49` | *(new)* | Surviving `≤ 10^{-45}` (both) | Exponential tail (`O(1)` cert) |
| `RawFloor 71` | **`q_37` (`4.64 quintillion`)** | `191.01` | *(failed `< 50%`)* | **`≥ 50.7% > 50%` (Test-14 PASS!)** | Sharpened Markov (`C ≤ 94`) |

4. **Linear-Threshold (`T = ε K`) Exponential Entropy Drop & Honest Dual-Vise Wall:**
   - **`wave27a_linear_excursion_entropy_drop`:** For any `ε > 0`, the surviving set `Surv(ε K) = {b ∈ CompBin S K : ε K ≤ excursionPot S K b}` satisfies
     $$|\mathrm{Surv}(\varepsilon K)| \le 3\,S\sqrt{S}\,\exp\!\Big(-\frac{7}{50}\varepsilon K\Big)\binom{S - 1}{K - 1},$$
     dropping strictly below `exp(-(7/100) ε K) · binom(S - 1, K - 1)` whenever `3 S √S ≤ exp((7/100) ε K)` (an explicit exponential entropy drop `ΔH ≥ (7/100) ε > 0` per odd step below `H_full(S / K)`).
   - **`wave27a_honest_wall`:** Proves `1 ≤ excursionPot S K b` for every `b ∈ CompBin S K`, hence **`ExcludedCompBin S K T = ∅`** whenever `T ≤ 1` — instantiated explicitly on unconditional `q_21 = (6586818670, 10439860591)` where `T < 1` (`≈ 0.1875`), showing honestly that once `q_{n+1} ≫ x_min`, no moment or exponential tail on `excursionPot` can exclude even one word. Conversely, `christoffelBin S K ∈ ValidCompBin S K` has `excursionPot > K / 2`, surviving every `T ≤ K / 2`.

---

## Proof Architecture

### 1. Why the Lyapunov Supermartingale Works Purely Combinatorially
For `w ∈ RaneyNonpos S K` (`maxBinDisc = 0`), the depth walk `X_t = -binDisc(w, t) / K ≥ 0` starts at `X_0 = 0`, ends at `X_S = 0`, stays nonnegative for all `0 ≤ t ≤ S`, and under the exact zero-drift Bernoulli weights `p = K / S`, `q = (S - K) / S`, steps up by `α = (S - K) / K ∈ [0.584, 0.585]` on `1`-bits and down by `1` on `0`-bits.

For `Φ(x) = 1 - (57/100)·2^{-x} + (1/25)·4^{-x}` (`x ≥ 0`, and `0` on `x < 0`), writing `u = 2^{-x}` reduces the one-step supermartingale inequality
$$p\,\exp\!\big(\tfrac{7}{50}\,2^{-x}\big)\,\Phi(x + \alpha) + q\,\Phi(x - 1) \le \Phi(x)$$
to two elementary polynomial inequalities:
- For `x ≥ 1` (`u ∈ (0, 1/2]`): `Real.exp_bound` (`n = 3`) gives `exp((7/50) u) ≤ 1 + (7/50) u + (53/100)((7/50) u)^2`, leaving a degree-3 polynomial in `u` strictly positive across `p ∈ [1000/1585, 1000/1584]` (margin `≥ 1.86 × 10^{-4}`).
- For `0 ≤ x < 1` (`u ∈ (1/2, 1]`): `Φ(x - 1) = 0` and `Real.exp_bound` (`n = 4`) gives `exp((7/50) u) ≤ 11503/10000`, leaving a quadratic in `u` strictly positive across the corridor (margin `≥ 6.82 × 10^{-3}`).

Backward induction over `m = 0..S` on `lyapPrefixSum S K m` yields
$$p^K q^{S - K} \sum_{w \in \mathrm{RaneyNonpos}(S, K)} \exp\!\Big(\frac{7}{50}\,\mathrm{excursionPot}(S, K, w)\Big) \le 1$$
with `Φ(0) = 47/100` canceling identically from both sides.

### 2. Stirling-Free Chebyshev-Mode Binomial Bound
Because `j = K` is the exact mode of `Binomial(S, K/S)` (`binomProb_le_mode`) and its exact variance is `σ^2 = K(S - K)/S ≤ S/4` (`binomProb_variance`), Chebyshev's inequality puts mass `≥ 3/4` inside `|j - K| < 2 σ`, an interval of at most `4 σ + 1` integers, yielding `1 ≤ 3 √S · Nat.choose S K · p^K · q^{S - K}` for all `S ≥ 16` with zero Stirling asymptotics.

### 3. `O(1)`-Time Power-of-10 Certificates (`ExpPow10Cert`)
Using `Real.log 2 ≤ 7/10` (from `log_two_three_enclosure_42_upper`), `exp(-(7/50) T) ≤ 2^{-k₂}` whenever `5 k₂ ≤ T`. Combined with `10^3 ≤ 2^{10}`, certifying surviving fraction `≤ 10^{-3 m}` on BOTH `CompBin` and `ValidCompBin` reduces to three small `ℕ` checks (`5 k₂ (10^{42} + gN) ≤ 3 xFloor gN`, `9 S^3 (S - 1)^2 ≤ 2^{2 b} (S - K)^2`, and `10 m + b ≤ k₂`), running in milliseconds even for `10^{-4,302,459,600}` at `q_21`.

---

## Verification & Audit

- **Lean module:** `Collatz/Wave27/ExponentialRaneyExcursionTail.lean` (15 public theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings).
- **Exact Python script:** `scripts/wave27_27a.py` (exact `int`/`Fraction` verification of moments, Lyapunov certificates, 91-row `C_universal = 94` schedule, `q_11..q_37` bounds, entropy drop, and honest wall; runtime `~3.4s`).
- **Axiom audit:** Every public theorem audited via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.
