# Wave 11A — Archimedean Sign-Breaking, ABC / Mahler-(3/2) Reductions, and $p$-adic Valuation Coupling

## 0. Verdict

- **60 kernel-verified public theorems in Lean 4** (`Collatz/Wave11/ArchimedeanSignAndPadicBaker.lean`, `lake env lean` exit 0 in **16 s**, zero warnings, zero `sorry`/`admit`/custom `axiom`/`native_decide`, all 60 `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`).
- **What genuinely breaks $3n+1$ vs. $3n-1$ symmetry (proved):**
  1. **Ideal Waring / Mahler-$(3/2)^K$ sign-breaking [Lean]:** Every positive 1-circuit `3n+1` cycle traps `{(3/2)^K}` at the **upper** boundary `1 - {(3/2)^K} = ⌊(3/2)^K⌋ / (2^K a)`, violating the Ideal Waring condition `(3^K mod 2^K) + ⌊(3/2)^K⌋ ≤ 2^K` for every `a > 1`; combined with Størmer/Catalan for `a = 1`, `IdealWaring K` forces the trivial cycle `x = 1` (`one_circuit_cycle_trivial_of_idealWaring`). By contrast, negative `3n-1` 1-circuit cycles trap `{(3/2)^K}` at the **lower** boundary near `0`, which is completely compatible with Ideal Waring (`neg_one_circuit_compatible_with_idealWaring`, witnessed by `5 → 7 → 10 → 5` at `K = 2, {(3/2)^2} = 1/4`).
  2. **Unit & small-denominator asymmetry (`|2^S - 3^K| ≤ 23`) [Lean]:** Unconditionally (via the repo's exponent-48 Padé/Baker gap + Størmer/Catalan), `2^S - 3^K = 1` has **1** solution `(K, S) = (1, 2)` (giving only `{1, 2}`), whereas `3^K - 2^S = 1` has **2** solutions `(1, 1)` and `(2, 3)` (giving free integer cycles `{-1}` and `{-5, -7, -10}`). Exhaustively over all `|2^S - 3^K| ≤ 23`, every positive integer cycle is trivial (`n ∈ {1, 2}`), while negative integer cycles realize `{1, 5, 7, 10}` (with sporadic `-17` verified at `D = 3^7 - 2^11 = 139`).
- **What ABC, Mahler, and single-prime $p$-adic coupling DO and DO NOT prove (brutally honest):**
  1. **ABC Conjecture [Lean + exact]:** `ABCHypothesis ε C` implies exponential denominator/radical lower bounds, excludes large prime-power denominators `p^e` (`e ≥ 2, ε < 1`), proves **effective finiteness of 1-circuit cycles even at `ε = 1`** (`abc_one_circuit_finite`), proves **effective finiteness of $m$-circuit cycles for every fixed `m ≥ 1`** (`abc_m_circuit_finite`, for `ε < 1/(2^(m+1) - 3)`), and yields zero-loss two-circuit smooth-part separation (`abc_two_circuit_cofactor_bound`). **HOWEVER, ABC alone does NOT imply finitely many general Collatz cycles (arbitrary `m`) and does NOT rule out divergence:** we prove `cycle_equation_primitive_triple` showing that applying ABC directly to `(3^K x, C(a), 2^S x)` collapses primitively back to `(3^K, 2^S - 3^K, 2^S)`, which is automatically satisfied whenever `2^S - 3^K` is nearly squarefree and `m ~ c K`.
  2. **Mahler $Z$-numbers [Lean]:** Formalized for both `[0, 1/2)` (exact `+1` ceiling map `2 g_{k+1} = 3 g_k + (g_k mod 2)`) and `[1/2, 1)` (exact `-1` floor map `2 h_{k+1} = 3 h_k - (h_k mod 2)`). Proved `mahlerZNumber_no_consecutive_odd`: a $Z$-number can NEVER have two consecutive odd steps, contrasting sharply with Collatz trajectories (which have arbitrarily long odd runs). Thus Mahler's $Z$-number nonexistence conjecture does not directly imply `Collatz.Conjecture` (nor vice versa).
  3. **Single-prime $p$-adic equidistribution probe [exact] (answers Wave 10A's open question #1):** Using exact integer DP over all `C(S, K)` parity words for near-critical `(K, S)` up to `S = 40` (`4 ≤ K ≤ 25`, all prime powers `p^e ≤ 5000`), **`C(w) mod p^e` shows NO sign-asymmetric bias away from 0 on the positive side.** In the high-sample regime (`12 ≤ K ≤ 25`, `C(S,K)/p^e ≥ 50`), primitive pairs (`gcd(K, S) = 1`) equidistribute tightly around ratio `1.00` on BOTH signs (e.g., positive `(14, 23) mod 79`: `1.0072`; negative `(12, 19) mod 23`: `1.0147`, `mod 311`: `0.9382`). Every large outlier (`> 1.15`) occurs strictly at `gcd(K, S) > 1` due to algebraic repeat factors annihilating periodic words `u^m` (proved cleanly by `num_repeat_exact`, e.g., `1753 = 2^10 + 3^6` at `(12, 20)` gives ratio `3.4790`).

## 1. Verification Status

| Artifact | Check | Result |
|---|---|---|
| `Collatz/Wave11/ArchimedeanSignAndPadicBaker.lean` | `lake env lean` | **Exit 0**, 16 s, 0 errors, 0 warnings |
| | `sorry` / `admit` / `axiom` / `native_decide` | **None** |
| | `#print axioms` on all 60 public theorems | All strictly `⊆ [propext, Classical.choice, Quot.sound]` |
| `scripts/wave11_11a.py` | `python3 scripts/wave11_11a.py` | `ALL EXACT CHECKS PASSED` (< 2 s, 100% exact `int`/`Fraction`) |
| `Collatz/Statement.lean` | `sha256sum` | Unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) |

Evidence tags below: **[Lean]** kernel-verified, **[exact]** exact integer/rational verification in `scripts/wave11_11a.py`, **[open]** unresolved.

## 2. Kernel-Verified Theorems [Lean]

Namespace: `Collatz.Wave11.ArchimedeanSignAndPadicBaker` (60 public theorems).

### 2.1 Pillar 1A — ABC Conjecture → Collatz (25 theorems)

| Theorem | Statement |
|---|---|
| `rad_pos`, `rad_one`, `rad_dvd_self`, `rad_le_self`, `rad_dvd_of_dvd`, `rad_le_of_dvd`, `rad_mul_le`, `rad_mul_of_coprime`, `rad_pow_of_pos`, `rad_prime`, `rad_two_pow_mul_three_pow` | Complete radical algebra on `ℕ`, including `rad (2^a · 3^b) = 6`. |
| `rad_collatz_triple_pos`, `rad_collatz_triple_neg` | `rad(3^K · (2^S - 3^K) · 2^S) = 6 · rad(2^S - 3^K)` and negative-sign twin. |
| `abc_collatz_denom_pos`, `abc_collatz_denom_neg`, `abc_collatz_gap_pos` | `ABCHypothesis ε C` yields `2^S ≤ C (6 rad(2^S - 3^K))^(1+ε)` (and `3^K` on negative side), exponentially improving Baker's `K^48` gap. |
| `abc_prime_pow_denom_bound`, `abc_square_prime_pow_denom_bound` | If `2^S - 3^K = p^e` (`e ≥ 2`), `2^(((1-ε)/2) S) ≤ C · 6^(1+ε)` (effectively bounding `S` for `ε < 1`). |
| `cycle_equation_primitive_triple` | **Honest ABC barrier:** for `(2^S - 3^K) x = C`, `gcd(3^K x, C) = x` and dividing by `x` recovers `(3^K, 2^S - 3^K, 2^S)` identically — direct ABC on the cycle equation adds zero leverage from `C`. |
| `one_circuit_denom_upper`, `abc_one_circuit_exp_bound`, `abc_one_circuit_finite` | `2^K (2^(K+L) - 3^K) ≤ 2 · 3^K` ⇒ `((2^(1+ε))/3^ε)^K ≤ C · 12^(1+ε)`, giving effective finiteness of 1-circuit cycles for any `ε < log 2 / log(3/2) ≈ 1.7095` (even `ε = 1`!). |
| `abc_m_circuit_tradeoff`, `abc_m_circuit_finite` | Combines Simons–de Weger (`circuit_ratio_bound`) with Hercher chaining (`rise_chain_bound`, `p=2, q=1` ⇒ `2^K ≤ (x+1)^(2^m - 1)`) to prove effective finiteness of all `m`-circuit cycles for EVERY fixed `m ≥ 1` under `ABCHypothesis ε C` with `ε (2^(m+1) - 3) < 1`. |
| `abc_two_circuit_cofactor_bound` | Zero-GCD-loss two-circuit separation: `3^r d + (2^l - 1) = 2^(l+r') e` ⇒ `2^(l+r') e ≤ C (6 d (2^l - 1) e)^(1+ε)`. |

### 2.2 Pillar 1B — Mahler's $(3/2)$-Problem & Ideal Waring (11 theorems)

| Theorem | Statement |
|---|---|
| `one_circuit_floor_eq`, `one_circuit_waring_identity`, `one_circuit_real_fract_trap` | For every 1-circuit cycle `c.Fits x x`: `⌊(3/2)^K⌋ = 2^L - 1`, `(2^K - (3^K mod 2^K)) · a = ⌊(3/2)^K⌋`, and `1 - {(3/2)^K} = (2^L - 1)/(x + 1)`. |
| `one_circuit_trivial_of_cofactor_one` | Unconditional via mod-3 + mod-4 + Størmer/Catalan (`consecutive_two_three_powers_iff`): `x + 1 = 2^K` in a 1-circuit cycle forces `c = ⟨1, 1⟩, x = 1`. |
| `one_circuit_cycle_trivial_of_idealWaring` | **`IdealWaring c.rise` ⇒ `c = ⟨1, 1⟩ ∧ x = 1`**. |
| `neg_one_circuit_compatible_with_idealWaring` | **Sign-asymmetry witness:** `IdealWaring 2` holds while `3^2 - 2^3 = 1`, `(3^2 - 2^3) · 5 = 3^2 - 2^2`, and `{(3/2)^2} = 1/4`. |
| `mahlerZNumber_step_law`, `mahlerZNumber_no_consecutive_odd`, `mahlerZNumber_affine_identity`, `mahlerZNumber_fract_expansion` | Every Mahler `Z`-number (`{(3/2)^k ξ} < 1/2`) obeys `2 g_{k+1} = 3 g_k + (g_k mod 2)`, never has two consecutive odd `g_k`, and satisfies exact affine and base-`(2/3)` expansions matching Wave 10A's Bernstein formula. |
| `dualMahlerZNumber_step_law` | Every dual `Z`-number (`{(3/2)^k ξ} ≥ 1/2`) obeys the `-1` floor map `2 h_{k+1} = 3 h_k - (h_k mod 2)`. |

### 2.3 Pillar 2 — Unconditional Small-Denominator Classification `|2^S - 3^K| ≤ 23` (7 theorems)

| Theorem | Statement |
|---|---|
| `small_denom_exponent_bound` | Unconditional ceiling `K ≤ 254` for all `|2^S - 3^K| ≤ 23` via `two_three_power_gap_nat_refined`. |
| `unit_denom_asymmetry` | `2^S - 3^K = 1 ↔ (K, S) = (1, 2)` (1 pair), while `3^K - 2^S = 1 ↔ (K, S) ∈ {(1, 1), (2, 3)}` (2 pairs). |
| `small_denom_pos_classification` | Exact list of all 7 positive pairs (`1 ≤ K ≤ S, 2^S - 3^K ≤ 23`): `(1,2), (1,3), (3,5), (2,4), (1,4), (5,8), (2,5)`. |
| `small_denom_neg_classification` | Exact list of all 6 negative pairs (`1 ≤ K ≤ S, 3^K - 2^S ≤ 23`): `(1,1), (2,3), (2,2), (3,4), (4,6), (3,3)`. |
| `pos_cycle_eq_trivial_of_denom_le_23` | Every positive integer cycle with `2^S - 3^K ≤ 23` is trivial (`n = 1 ∨ n = 2`). |
| `neg_cycle_classification_of_denom_le_23` | Every negative integer cycle with `3^K - 2^S ≤ 23` satisfies `n ∈ {1, 5, 7, 10}`. |
| `neg_sporadic_cycle_139` | Exact sporadic witness: `3^7 - 2^11 = 139`, `popc 11 239 = 7`, `num 11 239 = 139 · 17`. |

### 2.4 Pillar 3 — $p$-adic Valuation Coupling Extending T10 (17 theorems)

| Theorem | Statement |
|---|---|
| `cycle_padicVal_coupling`, `cycle_lte_valuation_coupling` | `v_p(2^S - 3^K) ≤ v_p(num S w)`, lifting via `padicVal_collatz_denominator` to `v_p(2^(S/g) - 3^(K/g)) + v_p(g) ≤ v_p(num S w)`. |
| `popc_add_mul_two_pow`, `num_add_mul_two_pow`, `popc_rotWord`, `num_rotWord_exact`, `dvd_num_rotWord_iff` | Exact concatenation laws, cyclic rotation identity `2 num(S, rot w) = 3^(w mod 2) num(S, w) + (w mod 2)(2^S - 3^K)`, and `p^e`-divisibility rotation invariance for all primes `p ≥ 5` with `p^e ∣ 2^S - 3^K`. |
| `blockWord_lt`, `popc_blockWord_equal_weight`, `num_blockWord_equal_weight`, `blockWord_lte_moment_congr` | Exact block expansion for equal-weight concatenations `w = w_0 ‖ … ‖ w_{m-1}` and exact **0th-moment (`mod p^a`) and coupled 1st-moment (`mod p^(2a)`) LTE obstructions** when `p^a ∣ 2^S₀ - 3^K₀` (controlling the LTE tower `p ∣ m`). |
| `num_repeat_exact` | `(2^S₀ - 3^K₀) · num(m S₀, u^m) = (2^(m S₀) - 3^(m K₀)) · num(S₀, u)`. |
| `circuitOffset_add_denom_eq_fallSum`, `circuit_cycle_fallSum_eq`, `one_circuit_order_coupling` | Exact `m`-circuit telescoping `(2^S - 3^K)(x + 1) = circuitFallSum(cs)` and 1-circuit order coupling (`p^e ∣ 2^L - 1` and `p^e ∣ 3^K - 2^K`). |
| `posNum_zmod_periodic_grouping`, `five_dvd_posNum_iff_alternating` | General `ord_M(2/3)` periodic grouping of `C(a)` modulo any `M` coprime to 6; specialization at `p = 5` (`ord_5(2/3) = 2`): `5 ∣ C(a)` iff even- and odd-indexed sums of `2^(a_j - j)` agree mod 5. |

## 3. Exact Computational Findings (`scripts/wave11_11a.py`) [exact]

1. **Collatz ABC quality (`1 ≤ K ≤ 50`, 100 closest pairs, 100% deterministic factorization):**
   - Top positive quality: `(K, S) = (5, 8)` (`2^8 - 3^5 = 13`, `q = 1.2728`).
   - Top negative qualities: `(12, 19)` (`3^12 - 2^19 = 23 · 311`, `q = 1.2359`), `(2, 3)` (`3^2 - 2^3 = 1`, `q = 1.2263`), `(14, 22)` (`5 · 7 · 11^2 · 139`, `q = 1.2130`), `(7, 11)` (`139`, `q = 1.1433`).
   - Mean quality is nearly sign-symmetric: positive `0.9843` (3/50 non-squarefree), negative `0.9971` (9/50 non-squarefree).
2. **Ideal Waring margin (`1 ≤ K ≤ 500`):**
   - Margin `2^K - ((3^K mod 2^K) + ⌊(3/2)^K⌋)` equals `0` at `K = 1` (the exact trivial-cycle boundary) and is strictly positive for all `2 ≤ K ≤ 500` (tightest relative upper margin `3.14 × 10^-3` at `K = 455`; tightest lower distance `{(3/2)^K} = 1.09 × 10^-2` at `K = 153`).
3. **Exact DP zero-residue census (`4 ≤ K ≤ 25`, `S ≤ 40`, all `p^e ‖ |2^S - 3^K|` with `p^e ≤ 5000`):**
   - High-sample regime (`12 ≤ K ≤ 25`, `C(S,K)/p^e ≥ 50`):
     - Positive (24 prime powers): mean ratio `1.1057` (driven by `(12, 20) mod 1753`, ratio `3.4790` from `gcd = 4` algebraic repeats); primitive pairs sit right at `1.00` (e.g., `(14, 23) mod 79`: `1.0072`).
     - Negative (22 prime powers): mean ratio `1.0267`, range `[0.9382, 1.2535]`.
   - Full-`D` exact DP (`D ≤ 50,000`, `4 ≤ K ≤ 25`):
     - Positive side: **0 solutions** across all 7 pairs (`(4,7)` through `(10,16)`), including `(5,8)` (`C(8,5)/13 = 4.31` expected, 0 observed) and `(10,16)` (`1.23` expected, 0 observed).
     - Negative side: solutions ONLY at repeats of `-5` (`(4,6), (6,9), (8,12), (10,15)`) and sporadic `-17` at `(7,11)` (`D = 139`, 11 words = 1 rotation orbit, `2.37` expected); notably `(12,19)` (`D = 7153`, `7.04` expected) has **0** solutions!

## 4. Honest Open Gaps & Wave 12 Priorities [open]

1. **General cycles (`m` growing linearly with `K`) remain completely open even under ABC + Ideal Waring:**
   - ABC + Hercher kills every fixed `m`, because `2^K ≤ (x+1)^(2^m - 1)` forces `x` exponential in `K` for fixed `m`. When `m = Θ(K)`, `2^m` blows up, `x` can remain constant (or `N_0 = 4.56 × 10^9`), and `2^S - 3^K` can be a generic squarefree integer of size `~ (m/N) · 3^K`, completely invisible to ABC.
   - Ideal Waring kills `m = 1` unconditionally (and breaks `3n+1` vs `3n-1` sign symmetry!), but for `m ≥ 2` the gap `2^(S-K) - (3/2)^K` is only `O((m/N) (3/2)^K)`, far wider than `2^(-K)` when `N ≪ 2^K`.
2. **Single-prime `p`-adic congruence is equidistributed — close the single-prime local route:**
   - Our exact DP answers Wave 10A's open question #1: for primitive `(K, S)`, `C(w) mod p^e` has no sign-dependent bias on `3n+1` vs `3n-1`. Any future modular obstruction must either couple **simultaneously across ALL primes dividing `2^S - 3^K`** (i.e. global size `C(w) ≥ (2^S - 3^K) · N_0` coupled with exact global divisibility) or use **Archimedean positivity across every intermediate iterate** (`x_j ≥ N_0` at every step, not just the global equation `(2^S - 3^K) x_0 = C(w)`).
3. **Wave 12 priorities:**
   - **Global positivity + multi-circuit carry coupling:** Exploit that `C(w)` is NOT an arbitrary residue mod `D`, and every cyclic rotation `rot^t(w)` must satisfy BOTH `D ∣ C(rot^t(w))` AND the Archimedean floor `C(rot^t(w)) ≥ N_0 · D` (equivalently `x_t ≥ N_0` at every step of the orbit, which severely restricts the valid parity words `w` when `2^S/3^K ≈ 1 + O(1/N_0)` — a global Archimedean-positivity constraint `3n-1` lacks on its small cycles).
   - **Push unconditional circuit/denominator bounds:** Combine sharp effective linear forms in two logs (`SmoothPartsAndSUnits` / Laurent) with the `circuitFallSum` telescoping identity and `p`-adic order constraints on small prime factors of `2^S - 3^K`.
