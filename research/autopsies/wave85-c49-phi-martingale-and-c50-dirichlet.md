# Wave 85 Synthesis & Autopsy — Continent 49 (`Φ_k` Critical Backward-Tree Martingale) & Continent 50 (`D_B(s)` Dirichlet Functional Equation) Kills, Plus Knife-Edge `Conjecture W` (`Test 79`)

> **Epistemic Status:** **Continent 49 (`Φ_k` harmonic martingale tail/curvature/`L²`/finite-level routes to `δ_log(Basin(1)) > 0`) & Continent 50 (`D_B(s)` Dirichlet functional equation / residues / Tauberian) `KILLED`** (`T1–T6`, fake backward trees `1 - μ_m ≈ 0.45/m`, `λ_q(β) = 2^{-β}(1 + q^{β-1})`, freezing transition `β_c = 1.40368`, Lagarias–Weiss `1/v_min = 41.6776`, homogeneous functional equation); **one genuine knife-edge residue survives for `∑_{x ∈ Basin(1)} 1/x = ∞` (`Conjecture W`: `∑_k inf_{ξ ∈ ℤ_3^×} W_k(ξ) = ∞`, sidestepping `F9` lift-blindness with `k · min_ξ W_k ≈ 0.98–1.36` flat on `k = 9..14`)**, queued for a decisive Wave 86 branch-and-bound + `5n + 1` control test (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 79** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 49 (`Φ_k` Harmonic Martingale): **`KILLED`** (with `Theorem Φ` Banked)

Let `L_k := T_{\mathrm{pruned}}^{-k}(1)`, `w(x) := x mod 3 ∈ {0, 1, 2}`, and `Φ_k := ∑_{x ∈ L_k} w(x)/x`.
1. **Exact Density Link & Martingale Identity (`[P][C]`):** `∑_{k ≤ K} Φ_k ≤ 2 ∑_{x ∈ B, x ≤ 2^K} 1/x` holds verbatim (`L_k` disjoint, `x ≤ 2^k`), and
   $$\Delta_k := \Phi_{k+1} - \Phi_k = \frac{3}{2}\!\left(\sum_{x \equiv 8(9)} \frac{1}{x} - \sum_{x \equiv 5(9)} \frac{1}{x}\right) + \sum_{x \equiv 2(9)} \frac{3}{2x(2x-1)} + \sum_{x \equiv 8(9)} \frac{6}{2x(2x-1)} - \frac{3}{4}[k = 1]$$
   (verified exactly in `Fraction` for `k ≤ 18` and to `≤ 3 × 10^{-16}` for `k ≤ 62`).
2. **Corrections & Exact Spectrum (`[P][C]`):**
   - No new mod-`3^m` potential exists: `(Lh)(x) = h(2x)/2 + 1[x ≡ 2(3)] (3/2) h((2x-1)/3)` preserves Haar measure (`L^* μ = μ`) and `𝔼[Lw | x mod 3] = w`, so `Φ^{(m)} = Φ` while `L^j w` raises modulus to `3^{j+1}`.
   - Exact annealed eigenvalue for `qn + 1` is **`λ_q(β) = 2^{-β}(1 + q^{β-1})`** — giving **`λ_q(1) = 1` for EVERY odd `q` including `5n + 1`** (discriminated by drift `(ln λ_q)'(1) = ln(√q/2)`: `-0.1438` for `q = 3` vs `+0.1116` for `q = 5`, hence `λ_3(p) < 1` on `1 < p < 2` while `λ_5(p) > 1` for all `p > 1`).
3. **Exact Tree Computations (`[C]`):**
   - `3n + 1` exact DFS to `k = 63` (`3.3 × 10^7` nodes): `Φ_k` stays `~0.104–0.129` (forward sieve to `2 × 10^7` shows `27`-cluster spikes to `≥ 0.171` at `k = 67`); `|Δ_k|` does NOT decay (`~0.003–0.007`), while positive curvature is `10^{-5}–10^{-6}` (`100×` smaller than discrepancy).
   - `3n - 1` (`k ≤ 56`): mean `Φ_k / ln(2/√3)` across `Basin(1), Basin(5), Basin(17)` gives `0.346, 0.348, 0.326` (sum `1.020`, matching `2 × 10^7` densities `0.327, 0.325, 0.348` within finite-`k` noise).
   - `5n + 1` (`k ≤ 100`): `Φ_k` decays exponentially (`8.1 × 10^{-2} → 1.2 × 10^{-4}`, rate `~-0.030/step`, matching frozen-phase `β_c = 0.8080, v_min = 0.01180`).
4. **Why `δ_log(Basin(1)) > 0` Fails (`T1–T6`, `[P][C]`):**
   - **`T1`–`T2`:** `W_k(ξ) := (L^k w)(ξ)` has exact Haar mean `1` (`k ≤ 14`), and `Φ_k ≥ W_k^{\mathrm{pruned}}(1)` with `∑_k W_k(1) = 4 ∑_k W_k^{\mathrm{pruned}}(1) ≤ 8 ∑_{x ∈ B} 1/x`.
   - **`T3` (`L²` critical):** `λ_3(2) = 1` exactly and `𝔼[W_k^2]` grows linearly (`slope ≈ 0.355`, `2.17 → 7.13` over `k = 1..14`), killing `L²` contraction.
   - **`T4` (Fake backward trees at every `3^m`):** Replacing lifts by adversarial `min` satisfies every mod-`3^m` conservation law with spectral radius `μ_m < 1` (`1 - μ_m ≈ 0.45/m` across `m = 6..12`: `.0732 → .0377`), exact `β = 1` zero-slack analogue of Wave 22's `α*(m) < 1`.
   - **`T5`–`T6`:** Root averaging over `a ≤ 2^{71}` reaches only `k ≤ 43` (`y ≈ A^{1.131}`), and frozen record-depth fluctuations `|Δ_k| ≍ e^{-k/41.68}` prevent `∑_{k ≥ k_0} |Δ_k| < Φ_{k_0}` until `k_0 ≳ 240`.
5. **Surviving Knife-Edge Residue — `Conjecture W` (`[P][C]`):** By `T2`, **`∑_k inf_{ξ ∈ ℤ_3^×} W_k(ξ) = ∞ ⟹ ∑_{x ∈ Basin(1)} 1/x = ∞`**. Uniform over all `3`-adic units (escaping `F9` lift-blindness!), exact DP for `k = 5..14` gives `m_k = .250, .156, .109, .101, .0925, .0914, .0836` (`k · m_k ≈ 0.98–1.36`, flat on `k = 9..14`; beam upper bounds `.073 → .061` to `k = 27`). Queued for Wave 86 exact branch-and-bound + `3n - 1`/`5n + 1` control test.

---

## 2. Mission 2 — Continent 50 (`D_B(s)` Dirichlet Functional Equation): **`KILLED`**

- **Exact Functional Equation (`[P]`):** For `Re(s) > 1`, `(1 - 2^{-s}) D_B(s) = (3/2)^s D_2(s) + E_2(s)` with `E_2` holomorphic on `Re(s) > 0`; class system `D_0 = 2^{-s} D_0 + S_5`, `D_1 = 2^{-s} D_2 + S_2`, `D_2 = 2^{-s} D_1 + S_8`.
- **Why `R ≡ 0` Never Closes (`[P]`):** Level-1 forces only `R_2 = R/3` and `R_{5|9} = R_{8|9}` (`R_1/R ∈ [1/6, 2/3]`, NOT `R_0 = R_1 = R_2`). The system is strictly homogeneous (`+1` at root cancels `2 → 1`) and holds identically for `∅`, `ℕ`, each `3n - 1` basin, and finite-height subtrees (with entire boundary term). Wave 32B (`π_1(N) ≥ c_ε N^{1-ε}`) plus Landau's theorem unconditionally certifies a singularity of `D_B(s)` at `s = 1`, without certifying a pole or `D_B(1^+) = ∞`.
- **Free Energy (`[C][R]`):** `f_{\mathrm{ann}}(β) = ln(1 + 3^{β-1}) - β ln 2` is analytic through `β = 1` (`f(1) = 0, f'(1) = -0.143841`) with freezing transition at **`β_c = 1.403680`** (`1/v_min = 41.6776`, Lagarias–Weiss constant), matching exact `k ∈ [38, 50]` numerics to 3 digits for `β ≤ 0.7`.
