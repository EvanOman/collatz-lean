# Wave 27B — Sublinear-Gap Aperiodic Divergence Obstructions, Aperiodic `gcd`-Reduced Integrality Locks & Sturmian MSB-Carry Window Rigidity

**Lean module:** `Collatz/Wave27/SublinearAperiodicDivergenceAndCarryCoupling.lean`  
**Verification script:** `scripts/wave27_27b.py` (`0.119s`, exact `int` / `Fraction`)  
**Build & Audit:** `45.4s` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`; **11 public theorems**, **0 errors**, **0 warnings**, **0 `sorry`/`admit`/`native_decide`/custom axioms**; every public theorem audited strictly within `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

Wave 27B pushes Wave 25R's **Test 15 (Aperiodic Integrality Gate)** sharply past Wave 26B's `0.196 K` linear-gap wall on frozen `Collatz.iter` (`Collatz/Statement.lean`) across three concrete pillars:

1. **Pillar 1 — Orbit-Coupled `O(log K)` / `o(√K)` Run Caps (Killing `aperSeq` on Sub-Exponential Orbits) & `7×` Sharper Drift-Coupled Caps (Killing `denseGapSeq`):**
   - **Direct Orbit-Coupled Lock (`divergent_coupled_expanding_run_cap`):** Replacing Wave 26B's crude `(3/2)^K` ceiling with actual `x_K` yields the exact bound
     $$L \cdot S(p) + 1 \le \log_2(x_K) + \log_2(D + C)$$
     for every nonempty expanding block `p` (`D = 3^{K(p)} - 2^{S(p)} > 0`, `C = patCarry p > 0`).
   - **Sub-Pillar 1A (`poly_divergent_expanding_run_ologk`, `aperSeq_impossible_for_subexponential_orbit`):**
     - On **every** polynomial-growth orbit `x_K ≤ C₀ · (K + 1)^d`, any expanding block run `p^L` starting at `K` satisfies **`L · S(p) + 1 ≤ d · log₂(K + 1) + log₂((D + C) · C₀) = O(log K)`**.
     - More generally, on **every** `2^{o(√K)}` orbit (`log(x_K) / √K → 0`), every expanding block run collapses to **`o(√K)`**.
     - **Complete Sub-Exponential Kill of `aperSeq`:** Because `aperSeq` contains exact `[1, 2]`-runs of length `4m + 1` starting at `4m² + 1` (`L ≈ 2 √K`), **NO** odd orbit with `log(x_K) / √K → 0` (and in particular **NO** polynomial-growth orbit `x_K ≤ C₀ · (K + 1)^d`) can realize `aperSeq` from **any** shift `K₀`. Nor can any polynomial-growth orbit realize infinitely many `Ω((log K)²)`-length runs of any expanding block `p`.
   - **Sub-Pillar 1B (`divergent_drift_coupled_run_cap`, `wave27b_kills_seven_times_denser_aperiodic_shadow`):**
     - Coupling actual `x_K` with Wave 26B's sub-exponential Euler-product law `log(syrScaled x₀ K) / K → 0`: whenever `lim inf S_K / K ≥ α` (`α ≤ log₂ 3`), every expanding block run satisfies eventually
       $$L \cdot S(p) \le (\log_2 3 - \alpha + \varepsilon) \cdot K.$$
     - At `α = 3 / 2`, this slashes the `[1, 2]` run cap nearly **`7×`** (`6.90×`), from Wave 26B's `0.196 K` down to **`0.0284 K`** (`10000 * L ≤ 284 * K`), and `[1]` runs down to `0.0852 K` (`10000 * L ≤ 852 * K`).
     - **Sharp Test-15 Refutation of `denseGapSeq`:** Using the exact integer `1.1^m`-growth defect sequence `d_0 = 20`, `d_{m+1} = d_m + 2 · (d_m / 20 + 1)`, we construct `denseGapSeq` (`2` on even non-defects, `1` otherwise), verify all five Wave 24C shadow axioms (`{1, 2}`, strict aperiodicity, `2(S(K+r) - S(K)) ≤ 3r + 1` with `S_K / K → 3/2`, bounded Mahler tail `1 < T_K ≤ 20` obeying `2^{a_K} T_{K+1} = 3 T_K - 1`, unique finite-horizon `2`-adic realizability), prove it **completely evades Wave 26B's `0.196 K` cap by nearly `4×`** (no `[1]`-run of length `4`; all `[1, 2]`/`[2, 1]`-runs satisfy `L ≤ K / 20 + 12`, giving `1000 * L < 195 * K` for all `K ≥ 100`), and prove **unconditionally for every odd `x₀` and every shift `K₀`** that NO integer orbit of frozen `Collatz.iter` can realize `denseGapSeq`.

2. **Pillar 2 — Extending Wave 25A's `g = gcd(|D(T)|, C(T))` Reduced-Subword Integrality Locks to Divergent Orbits (Killing Aperiodic Thue–Morse & `2^M` Complemented-Pair Runs):**
   - **Universal Reduced Lock (`divergent_reduced_subword_integrality_lock`):** For **any** nonempty expanding valuation word `u : List ℕ` (ZERO periodicity required!) with `D = 3^{u.length} - 2^{u.sum} = g · D₀` and `C = patCarry u = g · C₀` (`g > 0`), realizing `u` at step `K` locks
     $$2^{u.\mathrm{sum}} \cdot (D_0 \cdot x_{K + u.\mathrm{length}} + C_0) = 3^{u.\mathrm{length}} \cdot (D_0 \cdot x_K + C_0),$$
     forcing **`2^{u.sum + 1} ∣ (D₀ · x_K + C₀)`** and **`2^{u.sum + 1} ≤ D₀ · x_K + C₀`**.
   - **Exponential `2^M` Aperiodic & Cube-Free Thue–Morse Caps (`valCompPairWord_geom_gcd_and_aperiodicity`, `divergent_aperiodic_compPair_and_thueMorse_cap`):**
     For any two distinct same-signature expanding valuation blocks `A, B` (`k = A.length`, `s = A.sum`, `a = 2^s < 3^k = b`, `D_A = b - a > 0`), `G_M = geomPowNat a b M` divides `gcd(D(T), C(T))` across **all `2^M` strictly non-square complemented-pair words** `valCompPairWord A B ε` and **cube-free, non-Sturmian Thue–Morse words** `valThueMorseWord A B (n + 1)` (strictly non-power when `A.length = 2^t` and `M = 2^m`). Since `s ≥ k` forces `2s - k log₂ 3 ≥ k(2 - log₂ 3) > 0` automatically, every occurrence locks
     $$2^{2 M s} \le (D_A \cdot x_K + C_{\max}) \cdot 3^{M k},$$
     yielding BOTH an **unconditional linear cap** `M · (2s - k log₂ 3) ≤ (log₂ 3 - 1 + ε) · K` across all odd orbits AND an **`O(log K)` cap** on polynomial-growth orbits — instantiated explicitly on `[1, 2]`/`[2, 1]` (`D_A = 1`, `C_max = 7`) and `[1, 1, 2]`/`[2, 1, 1]` (`D_A = 11`, `C_max = 29`, `G_M = (27^M - 16^M) / 11`).

3. **Pillar 3 — Uniform `O(1)` Sturmian-Like MSB-Carry Window Rigidity, Binary-Carry Syndeticity, `3n - 1` Contrast & Honest Wall:**
   - **Uniform Window Rigidity (`divergent_msb_carry_window_rigidity`):** On every odd orbit with `c_∞ < ∞` (`Summable (syrTerm x₀)`), subtracting Wave 26B's two-sided discrepancy law at `K + L` and `K` yields the `K, L`-independent Sturmian bound
     $$\bigl|(M_{K + L} - M_K) - L \cdot (\log_2 3 - 1)\bigr| < W_0 \le \lceil \log_2 c_\infty \rceil - \mathrm{bitLen}(x_0) + 2.$$
   - **Binary-Carry Syndeticity (`divergent_no_long_carry_sparse_or_carry_saturated_windows`):** On every finite-`c_∞` divergent orbit of frozen `Collatz.iter`:
     - No contiguous window of `L ≥ 2 W₀` odd steps can avoid MSB-carry steps, nor can it avoid adjacent `1`-bits (`oddCarry x = 1`, equivalently `(x &&& (x / 2)) = 0`, because Wave 22B's `sparse_msb_carry_reaches_one` forces every divergent MSB-carry step to satisfy `oddCarry x ≥ 3`).
     - No contiguous window of `L ≥ (5 / 2) W₀` odd steps can consist entirely of MSB-carry steps (`L < W₀ / (2 - log₂ 3) < (5 / 2) W₀`).
     - Consequently, **both** MSB-carry (`oddCarry ≥ 3`) steps and non-MSB-carry steps are **syndetic** (uniformly bounded gaps `≤ O(W₀)`).
   - **Exact `3n - 1` Contrast & Honest Wall (`wave27b_honest_wall`):**
     - On `3n - 1`'s `5`-cycle (`5 → 7 → 5`), `M_K^{(-)} = K / 2`, so `M_K^{(-)} / K → 1 / 2 ≠ log₂ 3 - 1` and `M_K^{(-)} - K · (log₂ 3 - 1) ≤ -K · (log₂ 3 - 3 / 2) → -∞` linearly (at rate `-0.08496 K`).
     - Even after Wave 27B's `7×`-sharper `0.0284 K` cap, Wave 24C's `aperSeq` (`L ≤ 2 √K + 2`) still satisfies `10000 * L < 283 * K` and `8^L · 2^{aperSum K} < 3^K` for all `K ≥ 5500`. Thus exponentially growing (`x_K ~ (9/8)^{K/2}`) realizations of `O(√K)`-gap shadows remain outside single-run and single-reduced-subword locks, cleanly isolating **multi-defect `2`-adic integrality coupling** as the exact remaining Test-15 frontier.

---

## Theorem Inventory (`Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling`)

| # | Public Theorem | Pillar | Key Content |
|---|---|---|---|
| 1 | `divergent_coupled_expanding_run_cap` | 1 | Exact orbit-coupled expanding-block lock: `2^{L S(p)+1} ∣ (D x_K + C)`, `2^{L S(p)+1} ≤ (D+C) x_K`, and `L S(p) + 1 ≤ log₂ x_K + log₂(D+C)` |
| 2 | `poly_divergent_expanding_run_ologk` | 1A | Explicit `O(log K)` cap `L S(p) + 1 ≤ d log₂(K+1) + log₂((D+C) C₀)` on polynomial-growth orbits + universal `o(√K)` cap when `log(x_K)/√K → 0` |
| 3 | `aperSeq_impossible_for_subexponential_orbit` | 1A | Exact `4m+1` `[1,2]`-run witness in `aperSeq` + unconditional impossibility of realizing `aperSeq` on ANY `2^{o(√K)}` or polynomial-growth orbit + impossibility of `Ω((log K)²)`-run shadows on polynomial orbits |
| 4 | `divergent_drift_coupled_run_cap` | 1B | Drift-coupled linear cap `L S(p) ≤ (log₂ 3 - α + ε) K` under `lim inf S_K/K ≥ α`; at `α = 3/2`, slashes `[1, 2]` cap nearly `7×` to `10000 L ≤ 284 K` (`0.0284 K`) and `[1]` cap to `10000 L ≤ 852 K` |
| 5 | `wave27b_kills_seven_times_denser_aperiodic_shadow` | 1B | Constructs `1.1^m`-defect `denseGapSeq`: verifies all 5 Wave 24C shadow axioms + exact `3/2` drift + `4×` evasion of Wave 26B's `0.196 K` cap (`L ≤ K/20 + 12`, `< 0.195 K` for `K ≥ 100`) + unconditional refutation on frozen `Collatz.iter` |
| 6 | `divergent_reduced_subword_integrality_lock` | 2 | Exact `g`-reduced divergent lock `2^{u.sum} (D₀ x_{K+u.length} + C₀) = 3^{u.length} (D₀ x_K + C₀)`, `2^{u.sum+1} ∣ (D₀ x_K + C₀)`, `2^{u.sum+1} ≤ D₀ x_K + C₀` for ANY expanding `u` (zero periodicity) |
| 7 | `valCompPairWord_geom_gcd_and_aperiodicity` | 2 | Proves `G_M ∣ gcd(D(T), C(T))`, sharp convex `C₀` bounds, `2^M` distinctness, strict non-squareness, non-powerness (`A.length = 2^t`, `M = 2^m`), and cube-free non-Sturmian Thue–Morse linkage |
| 8 | `divergent_aperiodic_compPair_and_thueMorse_cap` | 2 | `ε`-independent lock `2^{2Ms} ≤ (D_A x_K + C_max) 3^{Mk}`, unconditional linear cap + `O(log K)` polynomial cap for ALL `2^M` complemented-pair & Thue–Morse blocks, instantiated on `[1,2]/[2,1]` and `[1,1,2]/[2,1,1]` |
| 9 | `divergent_msb_carry_window_rigidity` | 3 | Uniform `O(1)` Sturmian window rigidity `|(M_{K+L} - M_K) - L(log₂ 3 - 1)| < W₀ ≤ ⌈log₂ c_∞⌉ - bitLen x₀ + 2` for ALL `K, L` when `c_∞ < ∞` |
| 10 | `divergent_no_long_carry_sparse_or_carry_saturated_windows` | 3 | No MSB-carry-free or sparse (`oddCarry = 1` / `(x &&& (x/2)) = 0`) windows of length `≥ 2 W₀`; no MSB-carry-saturated windows of length `≥ (5/2) W₀`; simultaneous syndeticity of BOTH MSB-carry (`oddCarry ≥ 3`) and non-MSB-carry steps |
| 11 | `wave27b_honest_wall` | 3 | Exact `3n - 1` `5`-cycle contrast (`M_K^{(-)} = K/2`, linear drift `-(log₂ 3 - 3/2) K → -∞`) + honest wall showing exponentially growing `aperSeq` (`L ≤ 2 √K + 2`) evades `0.0284 K` for all `K ≥ 5500` (`10000 L < 283 K`) |

---

## Verification & Hygiene Checklist

- **Lean build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave27/SublinearAperiodicDivergenceAndCarryCoupling.lean` — exit code `0`, `45.4s`, `0` errors, `0` warnings.
- **Axiom audit:** All 11 public theorems printed via `#print axioms` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Exact Python script:** `python3 scripts/wave27_27b.py` — exit code `0`, `0.119s`, verifying `log₂ 3` rational power inequalities, `denseGapSeq` runs and Wave 26B evasion up to `K = 5000`, `aperSeq` `4m + 1` runs, `G_M` factorization on three expanding pairs + exact Thue–Morse Syracuse witness (`len = 16`, `sum = 24`, `G_4 = 2465`, `x = 21602411`), `3n - 1` `5`-cycle MSB-carry count, and honest wall threshold (`K ≥ 5500`).
- **Frozen statement & existing files untouched:** Only the three new Wave 27B files were created; no existing modules or status files were modified.
