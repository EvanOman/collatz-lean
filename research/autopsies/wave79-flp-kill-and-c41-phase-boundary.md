# Wave 79 Synthesis & Autopsy — FLP/Dubickas Adaptive Transplant Kill, Continent 41A (Boolean/Circuit Complexity) Kill, & Continent 41B (Minimal Phase-Boundary Map: `T_8`, `T_12`, & `d = -5137`) (`Test 73`)

> **Epistemic Status:** **Mission 1 (Flatto–Lagarias–Pollington / Dubickas transplant onto adaptive-exponent Collatz divergence `τ_{k+1} = (3 τ_k - 1)/2^{d_k}`) `KILLED` (`Prop A/B` + `T_8` control); Continent 41A (Boolean-function / Huang sensitivity / KKL / `AC^0` / communication complexity) `KILLED` (`Lemma 41A-1` + `F1/F4/F6/F7`); Continent 41B banks three permanent structural results: extremal `3n ± d` giant-cycle census (`|d| ≤ 20,000`, `7.75 × 10^9` starts, record `d = -5137`, `x_min/|d| = 3485.43`), minimal negative-drift congruence-trap maps (`T_8` one-class edit & `T_12` two-class honest minimum, compressing Wave 45's `Mod-768` from `384` classes to `1–2`), and `Lemma 41B` (necessary `r mod 2^a` non-constancy for any trap)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 73** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — FLP / Dubickas on Adaptive-Exponent Divergence: **`KILLED`**

1. **`Prop A` (Dual-Sum Identity & Periodic `ξ = 0`, `[P][C]`):** For any `d ∈ {1, 2, …}^ℕ` with convergent real tail, `τ_0 = +∑ 2^{p_m}/3^{m+1}` in `ℝ` and `x_0 = -∑ 2^{p_m}/3^{m+1}` in `ℤ_2`. Whenever `d` is eventually periodic with `2^S < 3^K`, both geometric sums equal the same rational, forcing `ξ = x_0 + τ_0 = 0` (`x_k = -τ_k < 0`; e.g., `(1, 2)^∞ ↔ (-5, -7)`). Thus `ξ > 0` is not a free quantified parameter (as in FLP), but the conclusion itself.
2. **`Prop B` (Sharp Ceiling of First-Digit Separation, `[P][C]`):** Assuming only `d_k ≥ 2` infinitely often (`x_0 ≠ -1`), `liminf τ_k ≥ 1`, `limsup τ_k ≥ 5/3`, and `limsup τ_k - liminf τ_k ≥ 2/3` (sharp symbolically on `(1^L 2)^∞`).
3. **Why FLP Collapses (`[P]`):** (i) Constant digit `s_k = -1` gives digit gap `0` (killing FLP's integer-jump engine); (ii) the multiplier `2^{d_k}/3` expands on `d_k ≥ 2` (no compact attractor); (iii) FLP outputs non-confinement of tails, whereas `NoDivergence` requires non-existence of convergent tails (type mismatch). Same core wall as Wave 47 `Test 34` (`K_{8/9}`), plus singleton alphabet and unquantified `ξ`.
4. **Controls (`[P][C]`):**
   - **`3n - 1`:** `|τ_k|` obeys the identical recursion (`Prop B` sign-blind).
   - **`5n + 1`:** Symbolic bound `osc ≥ 2/15` has identical shape (`q`-blind); exact `τ_k` along growing orbits `x_0 ∈ {7, 21, 41}` (`k = 0..500`, tail to `N = 6000`, stable to `10^{-226}`) gives `min τ ≈ 0.3344 → 1/3`, `max τ` up to `18,333` (Kesten tail exponent `α = 0.3491`, `{τ_k}` filling `[0, 1)`).
   - **`T_8` & `T_12` integer controls:** `T_8` (`x_0 = 3`) is a proven divergent integer orbit with `d_k ≡ 1`, `r_k ∈ {1, 5}`, `ξ ≈ 6.489082`, `τ_k ∈ [1.069, 4.795]` — refuting any non-existence proof using only `{recursion, integrality, bounded digits, parity coupling}`.

---

## 2. Mission 2A — Continent 41A (Boolean / Circuit Complexity): **`KILLED`**

- **`Lemma 41A-1` (`[P]`):** For any sparse rotation-closed cycle support `A ⊂ {0, 1}^S`, `1_A` has sensitivity `s = S`, real degree `≥ S - log_2 |A|`, and `DT = C = S`; the zero function has all measures `0`. Hence Huang's Sensitivity Theorem `s ≥ √deg` reads `S ≥ √S` or `0 ≥ 0` (vacuous; verified across `S = 11, 12, 15` for `d ∈ {±1, 5, 7}`).
- **Average-case & circuit walls (`[P][C]`):** KKL, Friedgut Junta, and noise sensitivity are Haar averages blind to `μ(F) ≤ 2^{-0.05 S}` (`F4`); empty bins of `w ↦ Q(w) mod |D|` match Poisson (`29.6% vs 29.1%` at `(10, 16)`, `77.9% vs 78.4%` at `(12, 20)`, `F7`); `F_d ∈ TC^0` with communication `≤ log_2 |D| + O(1)` (fooling sets require non-empty support); `[σ > L]` is a sign-blind `L`-junta (`19 / 226 / 2114` survivors at `L = 8 / 12 / 16` identically on `3n ± 1`, `F1`); and low complexity of `[x ∈ Basin(1)]` is circular (`F6`).

---

## 3. Mission 2B — Continent 41B (Phase-Boundary Map Around `3n + 1`)

### 3.1 Extremal Giant Cycles of `3n ± d` (`gcd(d, 6) = 1`, `|d| ≤ 20,000`)
Every primitive cycle obeys `d ∣ D(K, S) = 2^S - 3^K` and `x_min / |d| ≤ 1/|2^{S/K} - 3|`, with every word `w` producing one primitive cycle at `d_0 = D / gcd(D, Q(w))` (`[P]`). Exhaustive box scan (`|d| < x_min ≤ 400|d|`, `7.75 × 10^9` starts; `4,712` positive & `5,798` negative primitive cycles) plus full convergent extension (`K ≤ 1000`, complete for `x_min/|d| ≥ 400`) yields exact verified records (`[C]`):

| `d` | `x_min` | `(K, S)` | `x_min / \|d\|` | Ceiling | Shape |
|---|---|---|---|---|---|
| **`-5137 = -11 · 467`** | `17,904,629` | `(53, 84)` | **`3485.43`** | `8460.7` | CF convergent (`135` cycles `> 400`) |
| `-467` | `1,457,663` | `(53, 84)` | `3121.33` | `8460.7` | CF convergent (`16` cycles `> 400`) |
| `-3377` | `3,735,185` | `(106, 168)` | `1106.07` | `8460.7` | Doubled convergent |
| `+343` | `177,337` | `(94, 149)` | `517.02` | `3342.1` | Mediant `41 + 53` |
| **`+17021`** | `8,013,899` | `(41, 65)` | **`470.82`** | `1192.1` | Record for `3n + d` |
| `-15217` | `6,452,545` | `(65, 103)` | `424.04` | `1385.6` | Mediant `12 + 53` |

Every giant (`ratio ≥ 60`) sits at a convergent, mediant, or multiple of `log_2 3`; over growing `d = |D|`, balanced words reach `x_min/|d| ≈ 2.1 × 10^8` at `(15601, 24727)` (`~72%` of ceiling), with no hidden non-CF resonance.

### 3.2 Minimal-Modulus Negative-Drift Escaping Maps (`T_8`, `T_12`) & `Lemma 41B`
Exhaustive class-graph search over `M ∈ {2, 4, 6, 8, 10}` and `≤ 3`-class edits at `M = 12` (`[P][C]`):
- **`M = 2, 4, 6, 10`:** No trap with `𝔼_odd[v_2] > log_2 3` (`M/2` odd forces parity saturation and an all-even cycle; `M = 4` allows only `𝔼[v_2] = 1`).
- **`T_8` (`M = 8`, ONE modified class: `r_3 = 5`, all other `r_i = 1`, literal minimum):** `{n ≡ 3 mod 4}` is invariant and diverges like `(3/2)^k` (`8t + 3 ↦ 12t + 7`, `8t + 7 ↦ 12t + 11`). Uniform-class valuations `(2, 1, 4, 1)` have mean **exact `2`**, yet Haar measure is NOT preserved (`{3, 7}` is the sole recurrent class, so a.e. `n` diverges) — compressing Wave 45's `Mod-768` (`384` classes) to a **single class**.
- **`T_12` (`M = 12`, TWO modified classes: `r_3 = 9, r_9 = 3`, all other `r_i = 1`, honest minimum):** `{n ≡ 3 mod 6}` diverges like `(3/2)^k`, while on `ℤ \ 3ℤ` the map is **Collatz verbatim** (genuine stationary drift `log_2(3/4)`).
- **`Lemma 41B` (`[P]`):** If `r_i mod 2^a` is constant (`2^a ∥ M`), the mod-`2^a` graph is shift-conjugate to `3n + ρ`, so every closed set reaches `0 mod 2^a` (all-even cycle) and **no congruence trap exists for any `M`**. Traps require `r` to read `2`-adic digits and feed them back (`a ≥ 3` alone `⇒ M_min = 8`, or `a = 2` plus `3`-adic lossless memory `⇒ M_min = 12`). Non-periodic `log_{3/2} N`-sparse edits (`r = 3` on orbit points `≡ 1 mod 4`) reproduce divergence cleanly (`F2/F3`).
