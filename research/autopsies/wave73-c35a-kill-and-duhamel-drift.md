# Wave 73 Synthesis & Autopsy — Backward `Theorem H1-elem` Stage-2 Certification, Continent `35A` (`ℤ_2 × ℤ_3 × ℝ/ℤ` Furstenberg Rigidity) Kill, & Exact Duhamel Identity (`Test 67`)

> **Epistemic Status:** **Full `Theorem H1-elem` (`forward` Wave 72 + `backward` Wave 73, including Collatz `q = 3, p = 1/2`) `STAGE-2 CERTIFIED` and published to [`research/theorems/off-critical-csr-h1.md`](../theorems/off-critical-csr-h1.md); Continent `35A` (`ℤ_2 × ℤ_3 × ℝ/ℤ` skew-product & Furstenberg `×2, ×3` rigidity) `KILLED` (`Test 67`); Exact Duhamel Identity `A_S = (4/3)^S [1 - (3/2) ∑_{s < S} (3/4)^s D_s]` proved (`[P][C]`), with `|A_S|` tracking `~6.5 (4/3)^S` across `S = 20..58` (`√2` excluded at `2σ`, `q = 5, 7` control queued for Wave 74)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 67** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Backward `Theorem H1-elem`: **`STAGE-2 CERTIFIED`**

All six errata (`E-B1..E-B6`) repaired and absorbed directly into [`research/theorems/off-critical-csr-h1.md`](../theorems/off-critical-csr-h1.md):
- **Suspected `D1′` leak refuted (`[P][C]`):** Because `r' ≡ r · 2^{-G} (mod q^{J - 2})` uses the modular inverse, `2^G ∣ (r + M q^J)` forces `v_2(M) = v_2(r) = v` whenever `v < G`, so `t = M_odd q^2` is ALWAYS odd (`0 / 1,687,376` violations across `q ∈ {3, 5, 7}`; `99` sharpness hits at `G = v + M_0 + 3`).
- **Span repair (`E-B2`):** `G ≤ v` can visit white inside the same triangle (`112,023` instances) and re-enter; defining span as first entry to last visit preserves `Δn ≤ v_2(r) < J_entry log_2 q - M_0 - 3` (`0 / 954` real-walk violations) and only enlarges the exit event in hypergeometric `D2′` (`0 / 52,890` violations, using `a = 2, b = M_0 + 1` at `v = 0`).

---

## 2. Mission 2 — Continent `35A` (`ℤ_2 × ℤ_3 × ℝ/ℤ` Skew-Product & Furstenberg `×2, ×3` Rigidity): **`KILLED` (`Test 67`)**

1. **Rank-1 solvable action (`[P][R]`):** Furstenberg, Rudolph–Johnson, Host, Lindenstrauss, and EKL require a higher-rank commuting hyperbolic action (`⟨×2, ×3⟩ ≅ ℕ^2`) and positive entropy. Collatz is a single map whose branches generate a non-commuting solvable `ax + b` sub-semigroup.
2. **Zero fibre hyperbolicity (`[P]`):** Over the `2`-adic Bernoulli base, the `ℤ_3` fibre is isometric/contracting (`1/3`) and `log_2 x mod 1` rotates by `log_2 3 + O(1/x)` — no fibre expands.
3. **Stationary-measure & solenoid collapse (`[P][R]`):** Benoist–Quint / BFLM require i.i.d. branches (reducing to Tao's `F4` Syracuse variable); on the solenoid `(ℝ × ℚ_2 × ℚ_3)/ℤ[1/6]`, every `x ∈ ℤ[1/6]` collapses to the identity coset `0` (twisting by `ξ` recovers `CSR`).
4. **Controls (`[P]`):** Every periodic word gives a genuine periodic point `Q/D` in the skew product (`F5a`); `(x_2, x_3, x_∞) ↦ -x` conjugates to `3n - 1` (`F1`); cycles give zero-entropy atomic measures (`Test 54`, `27C`).

---

## 3. Mission 3 — `|A_S|` Growth Base (`S ≤ 58`) & Exact Duhamel Identity (`[P][C]`)

- **Exact MITM extension:** `A_{57} = -57,374,226`, `A_{58} = -192,436,190` (`S = 51..58` all negative). Over `S = 20..58`, `|A_S|` tracks `~6.5 · (4/3)^S` across four decades (`7.37 / 7.35 / 6.16 / 6.75`) while `|A_S|/2^{S/2}` falls `1.70 → 1.06 → 0.44 → 0.27` (log-linear fit base `1.328 [1.316, 1.340]`, excluding `√2` at `2σ` on `S ≤ 58`, though `D/(4/3)^S` rises to `3.01` in `50–58`, keeping a `> S = 60` crossover open).
- **Exact Duhamel Identity (`[P][C]`, `0 / 170` exact `Fraction` violations for `S ≤ 17`):**
  $$A_{S, k} \;=\; \binom{S}{k} 3^{-k} - 2\sum_{s < S}\sum_j \binom{S - 1 - s}{k - 1 - j} 3^{-(k - 1 - j)} D_{s, j}, \qquad A_S \;=\; \left(\frac{4}{3}\right)^S\!\left[1 - \frac{3}{2}\sum_{s < S}\left(\frac{3}{4}\right)^s D_s\right].$$
  Proves the `(4/3)^S` drift is the fixed point `x = 0` propagated by `(1, 1/3)` (`(4/3)^S · Bin(S, 1/4)`, peaked at `k = S/4`, refuting a fixed `c_0 (4/3)^S` low-slice constant) and yields the exact dichotomy `base(A) = max(4/3, base(D))` unless `C_∞ = 0`.
