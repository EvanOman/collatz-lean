# Wave 86 Synthesis & Autopsy — `Conjecture W` SURVIVES to `k = 43` (with `4,700×` `5n + 1` Separation & Ball-Propagation Dichotomy) & Continent 51 (`Model Theory` / `C_m` Expansion) Kill (`Test 80`)

> **Epistemic Status:** **`Conjecture W` (`∑_k m_k^{(3)} = ∞ ⟹ ∑_{x ∈ Basin(1)} 1/x = ∞`, where `m_k^{(3)} := min_{ξ ∈ (ℤ/3^{k+1})^\times} W_k(ξ)`) SURVIVES exact branch-and-bound through `k = 43`** (`k · m_k` rising monotonically `0.98 → 1.65`, local exponent `θ` falling `0.874 → 0.602`, `5n + 1` control decaying exponentially to `8.21 × 10^{-6}` at `k = 44` — `4,700×` separation — and `0/238` rational/periodic `ξ_0` disproofs); four exact structural theorems proved (Random-Walk Density = Tao's `ℤ_3` Syracuse law, Spine Identity, `3`-Adic Odometer Bijection, Ball-Propagation Dichotomy, & Finite-Certificate No-Go); and **Continent 51 (51A Model Theory `NIP`/Stability/Presburger & 51B Collatz Congruence Graphs `C_m`) `KILLED`** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 80** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — `Conjecture W`: **`ALIVE` (Exact B&B to `k = 43`, `4,700×` `5n + 1` Separation)**

### 1.1 Five Structural Theorems Banked (`[P]`)
1. **Random-Walk Density Identity (`[P]`):** The Haar-adjoint of `L` is `(L^* g)(u) = ½ [g(u/2) + g((3u + 1)/2)]`, so `W_k` is the exact density on `ℤ_3` of the affine random walk `X → X/2` or `(3X + 1)/2` (`p = 1/2`) started from `w · Haar` (whose stationary limit `W_∞ dHaar` is Tao's `ℤ_3` Syracuse measure `μ_∞`).
2. **Exact Spine Identity (`[P]`):** For `x ≡ 2 (mod 3)` and any `I ≤ k/2`,
   $$W_k(x) \;=\; \frac{3}{2}\sum_{i < I} 4^{-i}\,W_{k - 1 - 2i}(y_i) \;+\; 4^{-I}\,W_{k - 2I}(4^I x), \qquad y_i = \frac{2 \cdot 4^i x - 1}{3},\quad y_{i+1} = 4 y_i + 1,$$
   with `W_k(x) = W_{k-1}(2x)/2` (`x ≡ 1 mod 3`) and `W_k(x) = 0` (`3 ∣ x`).
3. **`3`-Adic Odometer Bijection (`[P]`):** Since `ord_{3^{s+1}}(4) = 3^s`, `i ↦ y_i mod 3^s` is a bijection `ℤ/3^s → ℤ/3^s` (forcing exactly `1/3` dead `≡ 0`, `1/3` `≡ 1`, `1/3` `≡ 2` along every unit's spine, and mod-`9` non-stagnation).
4. **Ball-Propagation Dichotomy (`[P]`):** For every `3`-adic ball `B = a + 3^s ℤ_3`,
   $$m_k \;\ge\; \frac{3}{4}\,4^{-(3^s - 1)} \min_{1 \le j \le 2 \cdot 3^s} \inf_B W_{k - j}.$$
   Hence **either `liminf m_k > 0` (which unconditionally proves `δ_log(Basin(1)) > 0`!), or `inf_B W_k → 0` on EVERY single `3`-adic ball `B`**.
5. **No-Go for Finite Sub-Invariant Certificates (`[P]`):** For any `(s, j)`, letting `F(φ)` apply `L^j` then take min over lifts to level `s`, mass conservation gives `‖F(φ)‖_1 < ‖φ‖_1` strictly for every nonzero `φ` on units — ruling out `F(φ) ≥ φ` at every finite level/unrolling (explaining Wave 85's `μ_s < 1` structurally).

### 1.2 Direct Disproof Hunt & Exact Branch-and-Bound (`[C]`)
- **Direct disproof hunt (`0 / 238` kills):** Exact rational evaluation of all `3`-adic-unit periodic points `Q(w)/(2^S - 3^K)` (`S ≤ 7`) plus named rationals (`1/2, -1/5, 5/11, 2023`) shows every cycle with `2^S > 3^K` plateaus at `0.12–0.5` (`W_k(1) → ~0.37`, `W_{34}(2023) = .0623`), while `2^S < 3^K` blows up (geometric return weight `3^K / 2^S`); greedy minimizers degenerate to small integers (`1, 7`); exact minimizers `ξ_k^*` start `≡ 79 (mod 243)` (`1,2,2,2,0`) and alternate between two prefix families without converging.
- **Exact branch-and-bound `m_k^{(3)}` (`k = 1..43`, exact dyadics to `k = 32`, `~10^{-15}` to `k = 43`):**
  - `m_{15} = .080536`, `m_{20} = .066305`, `m_{30} = .046611`, `m_{40} = .039332`, `m_{43} = .038375` (`∑_{k ≤ 43} m_k = 4.08`).
  - `k · m_k` rises monotonically from `0.98` (`k = 9`) to **`1.650`** (`k = 43`); local power-law exponent `θ` falls monotonically **`0.874 → 0.754 → 0.680 → 0.602`** across `[10, 22], [16, 32], [22, 43], [28, 43]` (consistent with `m_k → ~0.015 > 0` OR `k^{-θ*}` with `θ* ≈ 0.45`, vs i.i.d. spine tail prediction `θ = 1.29` which sits `5×` below exact `m_{38}` — late crossover remains the main open risk).
- **Controls (`[P][C]`):**
  - `3n - 1`: `W_k^{(-)}(ξ) = W_k^{(+)}(-ξ)` identically (`[P]`, checked `ξ < 200, k ≤ 12`), so `m_k^{(-)} = m_k^{(+)}` (consistent: `W` targets harmonic divergence `∑_{Basin(1)} 1/x = ∞`, not Collatz uniqueness).
  - **`5n + 1`:** Exact `m_k^{(5)}` decays **exponentially** (`.03125` at `k = 4` → `.00684` at `k = 9` → `1.34 × 10^{-3}` at `k = 15` → `2.01 × 10^{-4}` at `k = 24` → `8.21 × 10^{-6}` at `k = 44`, rate `0.12–0.21/step`) — a **`4,700×` clean separation**!

---

## 2. Mission 2 — Continent 51 (Model Theory & Congruence Graphs `C_m`): **`KILLED`**

1. **51A — Model Theory & Automatic Structures (`[P][R]`):** `y = T(x) ⇔ (x = y + y) ∨ (y + y = x + x + x + 1)` is Presburger-definable in `(ℕ, +)`, so `(ℕ, +, T)` and `(ℕ, <, T)` are decidable, `NIP`, and `k`-automatic verbatim for `3n ± 1`, `5n + 1`, and Conway-universal maps (`F0/F6`; the conjecture lives in transitive closure). By Hanf/Gaifman locality, `(ℕ, T)` is elementarily equivalent to itself plus arbitrary cycle-free divergent components (not `ω`-stable, continuum many 1-types).
2. **51B — Collatz Congruence Graphs `C_m` (`m` coprime to `6`, `[P][C]`):** `x ↦ dx` gives `C_m^{(3n+1)} ≅ C_m^{(3n+d)}` for all `gcd(d, m) = 1` (`F1 + F5a`, verified `m < 400`); `P_m = (U_0 + U_1)/2` has `σ_2(P_m) = 1` identically (fixing `-1/2`, zero one-step `L²` gap) while `|λ_2| ∈ [0.67, 0.81]` (`mean 0.7255`, `max 0.8090` at `m = 5, 85`) with mixing `t_mix(1/4) ≈ 1.15 log_2 m` and shrinking TV window consistent with cutoff. All expansion data is shared with `3n - 1` and `3n + d`; the sole non-bijective odd prime is `3`, which IS `Conjecture W`.
