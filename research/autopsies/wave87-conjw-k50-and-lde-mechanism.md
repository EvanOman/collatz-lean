# Wave 87 Synthesis & Autopsy — `Conjecture W` Vertical Sprint: Exact `m_k` to `k = 50`, Exponential `N_eff`, Monotone `D_n` Floor Criterion, & Gap Lemma `LDE` (`Test 81`)

> **Epistemic Status:** **`Conjecture W` SURVIVES exact branch-and-bound through `k = 50`** (`m_{50} = .035383`, `k · m_k` rising monotonically to `1.769`, local exponent `θ` falling `0.87 → 0.59 → 0.47`; every disproof attempt plateaus near `0.0365`); **three naive sub-mechanisms killed** (gluing `θ* = 0.45`, ball-around-`-1` shortcut, & i.i.d. spine `θ = 1.29`); and **a concrete positive-floor mechanism is isolated (`Monotone D_n`, `One-Trit Identity`, `Floor Criterion`, exponential `N_eff ~ e^{0.135 k}`, forecasting `liminf m_k ≈ 0.031 ± 0.002 > 0`) reduced to Gap Lemma `LDE` + `m_k ↔ M_n` tightness** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 81** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Exact Data Through `k = 50` & Red-Team Kills (`[P][C]`)

- **Exact `m_k^{(3)}` (`k = 40..50`, splitting root set across ≤ 10.5 s runs):**
  - `m_{40} = .039332`, `m_{44} = .037761`, `m_{45} = .036714`, `m_{46} = .036808`, `m_{47} = .036746`, `m_{48} = .036721`, `m_{49} = .035930`, **`m_{50} = .035383`** (`k · m_k` rising `1.573 → 1.769`; local exponent `θ_loc` falling monotonically `0.87` on `[20, 30]` → `0.59` on `[30, 40]` → **`0.47`** on `[40, 50]`).
  - Upper bounds at fixed integer minimizers out to `k = 60` (`m_{52} ≤ .03629`, …, `m_{60} ≤ .03644`) oscillate around `~0.0365` with zero decay; all minimizers are small integers in two prefix families (`1222012020012…` and `12220200112…`).
- **Three killed sub-routes (`[P][C]`):**
  1. **Gluing `θ* = 0.45`:** `s(1 - μ_s) → 0.45` confirmed (`s ≤ 12`), but prefactor decays as `c_s ~ s^{-0.73}` (`r ≤ 2s` matches exact `m_r`, then decays as `s^{-0.75..-0.80} G(r/s)`).
  2. **Ball-around-`-1` shortcut:** Exact bound `inf_{B(-1, 3^{-s})} W_k ≥ (1/4)(3/2)^{s-1} min_{r ≤ k - s} m_r` (verified at `k = 20, 30, 40`, `s = 1..6`: `≈ 2.4–3 × (3/2)^s m_{k - s}`) gains only `(3/2)^s` against propagation cost `4^{-3^s}`, tending to `0` iff `m_k` does.
  3. **i.i.d. spine prediction `θ = 1.29`:** Permanently violated by the odometer `y_{i+1} = 4 y_i + 1` (single `3^s`-cycle mod `3^s`; at level 2, worst class `7 mod 9` forces next slot `4·7 + 1 ≡ 2 mod 9`, the best class — `2.4×` above i.i.d. at one level). Exact lower tail on `9.5M` units (`n = 15`) has local exponent `ρ = -d ln Φ / d ln ε` rising from `1.4 → 2.8` (steeper than any stretched exponential).

---

## 2. Isolated Positive-Floor Mechanism & Gap Lemma `LDE` (`[P][C]`)

1. **Monotone Reformulation (`[P][C]`):** Let `D_n := L_{\mathrm{acc}}^n 1` where `(L_{\mathrm{acc}} h)(x) = 3 ∑_{a ≥ 1, 2^a x ≡ 1(3)} 2^{-a} h((2^a x - 1)/3)`. Then `D_n(x) = 3^n P(\mathrm{Syr}_\infty \equiv x \bmod 3^n) = \mathbb{E}[W_\infty \mid x \bmod 3^n]`, so **`M_n := min_{units} D_n` is monotone non-increasing** with `M_n ↓ ess inf_{units} W_∞` (zero parity noise; exact `M_8..M_{15} = .0751, .0667, .0609, .0545, .0529, .0501, .0469, .0441 ≈ 0.95 m_{2n}`).
2. **One-Trit Identity (`[P]`):** For `x mod 3^n` and new trit `d ∈ {0, 1, 2}`,
   $$D_{n+1}(x + 3^n d) \;=\; \sum_\gamma \mathrm{wt}_\gamma \cdot w(c_\gamma + 2^{e_\gamma} d), \qquad D_n(x) = \sum_\gamma \mathrm{wt}_\gamma,\quad \mathrm{wt}_\gamma = 3^n 2^{-e_\gamma},$$
   where `d` permutes `{0, 1, 2}` on every frontier path `γ` simultaneously.
3. **Floor Criterion (`[P]`):** If `min_d D_{n+1}(x + 3^n d) ≥ (1 - δ_n) min(D_n(x), κ)` on all units for `n ≥ n_0` with `∑ δ_n < ∞`, then `ess inf W_∞ ≥ min(M_{n_0}, κ) ∏(1 - δ_n) > 0`.
4. **Exponential Participation Law (`[P][C]`):** Set `Q_n := ∑ wt_γ^2` and `N_{\mathrm{eff}} := D_n^2 / Q_n`. `Q_n` is the density martingale of the biased walk `P(\text{odd}) = 3/4` (entropy `0.562 < (3/4) ln 3 = 0.824`, hence singular), driving **exponential growth `N_{\mathrm{eff}} ~ e^{0.135 k}` even at the exact minimizers** (`N_{\mathrm{eff}} = 31, 206, 712, 1910, 3248` at `k = 20, 30, 40, 47, 50`). Mean one-trit imbalance on `{D_n ≤ 1.5 M_n}` decays geometrically (`.215 → .050`, `I · √N_{\mathrm{eff}} ∈ [0.53, 0.65]` across `n = 4..14`), and `-Δ ln m_k ≈ 0.33 / √N_{\mathrm{eff}}` forecasts **`liminf m_k ≈ 0.031 ± 0.002 > 0`** (while `5n + 1` has `ln 2 = 0.693 < (1/2) ln 5 = 0.805`, forcing singular stationary law and no floor).
5. **Wave 88 Vertical Targets:** (i) Attack Gap Lemma **`LDE`** (`Q_n(x) ≤ C e^{-κ n} D_n(x)^2` on `{D_n ≤ κ_0}` + type decorrelation ⇒ `δ_n ≲ √n e^{-κ n/2}`); (ii) exact `M_n, N_{\mathrm{eff}}`, and imbalance to `n ≈ 24` via monotone `D_n` B&B to falsify or confirm `M_n → ~0.03`; (iii) close the `m_k ↔ M_n` link away from `-1` so a positive floor feeds `T2` (`δ_log(Basin(1)) > 0`).
