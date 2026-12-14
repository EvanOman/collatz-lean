# Wave 76 Breakthrough & Autopsy — Stage-1 Unconditional `L²` `Ω`-Theorem (`Theorem Ω1`: `‖𝓛_χ^S 1‖_{L²} ≥ c S^{-4} 2^{0.47497 S}`), First-Moment `TDN` Kill (`κ_c = 4q/(q+1)²`), & Continent 38 Kill (`Test 70`)

> **Epistemic Status:** **`Theorem Ω1` (`‖𝓛_χ^S 1‖_{L²(Haar)} ≥ c S^{-4} 2^{0.47497 S}` for `q = 3`, strictly beating `(4/3)^S = 2^{0.41504 S}`, and `≥ c S^{-4} 2^{S/2}` for all odd `q ≥ 5`) proved at `STAGE-1` via occupancy-loss telescoping (`Lemmas A & B`, zero collision counting; queued for Wave 77 Stage-2 referee); First-moment `TDN` accidental-pair route `KILLED` for `q = 3` (`κ_c = 4q/(q+1)² = 3/4 > 0.736`); Continent 38 (`A_r ⊂ ℤ / D ℤ` additive combinatorics) `KILLED` (`Test 70`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 70** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1A — Gate-0 Kill of First-Moment `TDN` (`κ_c = 4q/(q+1)²`)

Exact `q`-adic level-`j` counts across `q ∈ {3, 5, 7}` (`S ≤ 30`):
- **First-moment `TDN` fails for `q = 3` (`[C][H]`):** `accidental / N_{11}` crosses `1` at `κ ≤ 0.667` (`1.373` at `(30, 20)`), hits `0.811` at `κ = 0.70`, and still creeps at `κ = 0.75` (`0.351 → 0.415`), governed by the rare-merge threshold `κ_c = 4q / (q + 1)^2` (`3/4`, `5/9`, `7/16` for `q = 3, 5, 7`), which misses `q = 3`'s needed window `κ < 0.736`.
- **Weighted non-full occupancy works (`[P][C]`):** Any class `ρ mod q^{j-1}` with at least one unoccupied top digit contributes `≥ 1/2` to `V_j^{(n)}` regardless of rational weights `w^{n - p} ≥ 1` (carrying `56–74%` of `V_j` for `q = 3`, `78%` for `q = 5`, `97%` for `q = 7`; identical on `3n - 1` via `z ↦ -z`).

---

## 2. Mission 1B — `Theorem Ω1` (Stage-1 Unconditional `L²` Lower Bound)

Let `O_j(n) = #{Y_π mod q^j : π ∈ 𝒫_j(n)}` and `G(n) = ‖𝓛_χ^n 1‖²_{L²(Haar)}`.
- **Lemma A (Occupancy Loss Costs `L²` Mass, `[P][C]`, `0` violations `n ≤ 22`):** `G(n) ≥ c_q (q O_{j-1}(n - 1) - O_j(n))` with `c_q = (q + 1)/(2q(q - 1))` (non-full classes `NF ≥ (q O_{j-1}(n-1) - O_j(n))/(q - 1)`, each contributing `≥ 1/2` at level `j`).
- **Lemma B (Super-Sparse Occupancy via Real-Increment Cycle Lemma, `[P][C]`):** Whenever `2^n < q^j`, rotating to a maximum of `ψ` (`+1` even, `-log_2(q/2)` odd) gives `≥ C(n, j)/n` good words with `0 < Q < (j/q) q^j`, and integer injectivity of `w ↦ Q_w` forces **`O_j(n) ≥ C(n, j) / (n ⌈j/q⌉)`** (zero collision counting!).
- **Theorem `Ω1` (Stage-1 `[P]`):** Telescoping Lemma A along the diagonal `n - j = e` over `d = O(log S)` steps (`j_0 = ⌊S/log_2 q⌋ + 1` for `q = 3`, `⌈S/2⌉` for `q ≥ 5`) + `‖𝓛_χ‖_{L² → L²} ≤ 2` yields, for every odd `q ≥ 3`, both signs `qn ± 1`, and all `S ≥ S_0(q)`:
  $$\|\mathcal{L}_\chi^S 1\|_{L^2(\mathrm{Haar})} \;\ge\; c'_q S^{-4} \, 2^{h_q S / 2}, \qquad h_q = H_2\!\left(\max\!\left(\tfrac{1}{2}, \tfrac{1}{\log_2 q}\right)\right).$$
  For `q = 3`: `2^{0.47497 S} = 1.3899^S` (strictly beating `(4/3)^S = 2^{0.41504 S}`, turning Wave 74's Continent `36A` kill into a theorem); for `q ≥ 5`: `2^{S/2}`. *(Scope: control-uniform `F1/F4/F7`, gives no bound on `A_S` itself; closing `0.47497 → 0.4825` requires fine-scale mixing where `2^n > 3^j`.)*

---

## 3. Mission 2 — Continent 38 (`A_r ⊂ ℤ / D ℤ` Partial-Sum Sets): **`KILLED` (`Test 70`)**

1. **Wrong direction (`[P]`):** Cauchy–Davenport, Kneser, Pollard, and Olson are lower bounds on sumset size (saturation would put `0 ∈ A_K`!).
2. **Affine invariance & sign-blindness (`[P][C]`):** Sumset/Freiman/Ruzsa bounds are invariant under `x ↦ λ x + μ` (`F5a`) and blind to the sign of `D` (`-17` puts `0 ∈ A_7` at `(11, 7)`, `F1`).
3. **Random saturation & `F7` (`[C][R]`):** `|A_r|` matches random placement `D(1 - e^{-C(S,r)/D})` within `0.98–1.07` on `(16, 10), (19, 12), (21, 13)` (no small doubling), and `{2^i}` (`S ≈ log D`) is below BGK's `p^ε` threshold while point detection `0 ∈ A_K` is blocked by `F7`.
