# Wave 78 Synthesis & Autopsy — `B_ℓ` Stage-2 Certification, `Theorem S`, `κ < 3` Shelving, & Continent 40 (`Core(2, 3)` Hierarchy) Kill (`Test 72`)

> **Epistemic Status:** **`B_ℓ` localization (§4 of [`research/theorems/lchi-omega-lower-bound.md`](../theorems/lchi-omega-lower-bound.md)) `STAGE-2 CERTIFIED`** with two scope amendments (`ℓ ≥ 1` and super-annealed range `ℓ/S < 0.0756` for `q = 3` / `0.204` for `q = 5`); **`Theorem S`** proves exact sign-antisymmetry `D_j^-(0, 1) = -D_j^+(0, 1)` for all `j ≥ 2` (closing `3n ± 1` increment separation); **`κ < 3` decorrelation** holds empirically (`Γ_n/G(n) ≤ 0.158` for `n ≥ 3`, negative for `n ≥ 8`, `κ ≤ 2.593`) but is not softly provable and shelved as incremental (`S^{-1.701} → S^{-5/4}`); and **Continent 40 (`Core(2, 3)` hierarchy `P1–P5 × F0–F8`) is `KILLED` as a proof route (`Test 72`)**, banking the `Core(2, 3)` Bedrock Normal Form and exact `n_k` table to `1.5 × 10^9` (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 72** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — `B_ℓ` Stage-2 Referee, `Theorem S`, & Decorrelation Gate

1. **`B_ℓ` Localization (§4) — `STAGE-2 CERTIFIED` (`[P][C]`):**
   - Cross-cluster vanishing holds rigorously for all `ℓ ≥ 1` via the Haar-preserving bijection `(r, u) ↦ (Z, u)` on `B_ℓ = {r ≡ 0, u ≡ 1 mod q^ℓ}` (the top digit of `u' = (u - 1)/q^ℓ` shifts only the top digit of `Z'` uniformly, killing non-cluster pairs since `𝔼[g] = 0`).
   - Exact multiplier `|ĝ_ℓ(ξ)| = 1/|cos(πξ/q^ℓ)| ≥ 1` (`q ∤ ξ`, `0` for `q ∣ ξ`) gives `𝔼[D_j^2 | B_ℓ] ≥ q^{-ℓ} V_j` (`j ≥ 2ℓ`, replayed as exact fractions for `(q, S, ℓ) = (3, 6, 1), (3, 6, 2), (3, 7, 3), (5, 4, 1), (5, 4, 2)` with ratio in `[4, 70]`).
   - **Two amendments applied to §4:** (a) state `ℓ ≥ 1` explicitly (`ℓ = 0` has `u_0` uniform only on nonzero residues, giving global `(q + 1)/q`); (b) the certified second-moment bound `2^{0.44995 S}` at `ℓ/S = 0.3155` has RMS `2^{0.225 S}`, so localized `Ω1` strictly beats the annealed square `(1 + 1/q)^{2S}` only for **`ℓ/S < 0.0756` (`q = 3`)** and **`ℓ/S < 0.204` (`q = 5`)**.
2. **`Theorem S` (Exact Sign Antisymmetry, `[P][C]`):** For all odd `q ≥ 3`, all `n ≥ 1`, and all `j ≥ 2`, `D_j^-(0, 1) = -D_j^+(0, 1)` identically, with `D_1^+ + D_1^- = -2(w^n - 1)` and `F^{(0)} = w^n` (verified exactly at operator level for `q = 3, n = 12` and `q = 5, 7, n = 10`). Re-derives `A^- = -A^+ + 2` level-by-level and seals `D_j` modulus as sign-blind (`F1/F4`).
3. **Decorrelation Gate (`κ < 3`, `[C][P]`):** Exact integer pair-count tables (`q = 3` to `N = 25`, `q = 5` to `N = 23`, `q = 7` to `N = 20`) give `max Γ_n/G(n) = +0.2963` (`n = 2`), `≤ 0.158` (`n ≥ 3`), and negative for all `n ≥ 8` (`-0.0317` at `n = 24`, `κ ≤ 2.593`). Not provable by Cauchy–Schwarz / operator norm (`U_0` unitary, `U_1` `q`-to-1 isometry), requires exponential Rényi-2 anticoncentration past `2^n > 3^j` (the `0.475 → 0.4825` wall), and yields only polynomial `S^{-1.701} → S^{-5/4}` — **shelved cleanly**.

---

## 2. Mission 2 — Continent 40 (`Core(2, 3)` Hierarchy `P1–P5 × F0–F8`): **`KILLED` (`Test 72`)**

### 2.1 Exact Algebraic Structure & Survivor Trees
- **`P1` (Erdős ternary `2^n`):** `P1 ⟺ ℕ ∩ X = {0, 1, 4}` where `X = {m ∈ ℤ_3 : 4^m ∈ C}` is closed, Haar-null, uncountable, with `F1` witnesses `-1/2 = …111_3` and `-1/8 = …0101_3` (`[P]`). The survivor tree is a leafless, perfectly regular `2`-of-`3` tree (`S_k = 2^{k-1}` of `2·3^{k-1}`), so SAT/DP pruning extracts zero gain beyond Narkiewicz `X^{log_3 2}` (`[P]`). Exact `n_k := min{n > 8 : low k trits of 2^n ∈ {0, 1}}` up to `1.5 × 10^9` (`[C]`):
  - `n_1 = 10, n_2 = 12, n_{3..4} = 18, n_{5..7} = 20, n_{8..10} = 24, n_{11} = 72, n_{12..13} = 186, n_{14..15} = 332, n_{16..21} = 1134, n_{22..27} = 25458, n_{28} = 159140, n_{29..36} = 249968, n_{37..42} = 9076914, n_{43..49} = 90062678, n_{50..55} = 301897878` (`n_k ≍ (3/2)^k`, matching random density `(3/4)(2/3)^k`: `8,670,767` vs `8.67 × 10^6` at `L ≥ 12`).
- **`P2` (Mahler `3/2`) & `P3` (`BB(6)` Antihydra):** Exact mirror duality `H(a) = ⌊3a/2⌋ = -M(-a)` where `M(g) = ⌈3g/2⌉` (`[P]`). Mahler two-completion identity `x = Σ_∞(ε) - Σ_2(ε)` (`Φ_M^{-1}(ε) = -∑ ε_n 2^n/3^{n+1}`, verified mod `2^{40}` on `303` values), with `F5a` rational Z-numbers `-Q/(3^S - 2^S) ↔ x = 0` (`-9/19`) and admissible tree growth `W_k/W_{k-1} = 1.50000` (`W_{34} = 1,505,660`, entropy `log_2(3/2) = 0.585`). For Antihydra (`b_0 = 0`), **`117,980 / 500,000` (`23.6%`)** of even starts `a ≤ 10^6` halt (open dense halting set in `ℤ_2`; start `8` survives `200` steps with `b = 112`).
- **Adaptive-Exponent Mahler Reformulation of Collatz Divergence (`[P]`):** Any divergent orbit with `∑ 2^{p_i}/3^i < ∞` sets `ξ := x_0 + Σ_∞ > 0`, giving `ξ · 3^k / 2^{p_k} = x_{p_k} + τ_k` with `τ_{k+1} = (3 τ_k - 1)/2^{d_k}`, `τ_k > 1/3` (matching Wave 31B's unconditional `c_∞ < ∞` tail).

### 2.2 The `P1–P5 × F0–F8` Matrix & `Core(2, 3)` Bedrock Normal Form (`[P]`)

| Problem | `F0` | `F1` | `F2` | `F3` | `F4` | `F5a` | `F5b` | `F6` | `F7` | `F8` | Minimal Signature |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **P1** Erdős `2^n` base-3 | – | ✓ | ✓ | `λ ∈ ℤ_3` | ✓ | – | ✓ | ✓ | ✓ | – | **`F1, F2, F4, F5b, F7`** |
| **P2** Mahler `3/2` | – | ✓ | ✓ | ✓ (AFS) | ✓ | ✓ | – | ✓ | – | partial | **`F1, F3, F4, F5a`** |
| **P3** Antihydra | ✓ | ✓ | ✓ (`23.6%`) | ✓ | ✓ | – | – | – | – | ✓ | **`F0, F1, F2/3, F4, F8`** |
| **P4** `5n + 1` divergence | ✓ | ✓ | ✓ | ✓ | ✓ | – | – | ✓ | – | ✓ | **`F0, F1, F3, F4, F8`** |
| **P5** Collatz | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | **All `F0–F8`** |

- **Verdict:** **`F1 ∧ F4` already blocks every row including `P1`**, and no non-trivial implication among `P1–P5` exists (`P1` sheds `F0, F5a, F8` only by also shedding `D ∣ Q` and integrality outside `{2, 3}`). All five share the **`Core(2, 3)` Bedrock Normal Form** "`Ψ_i(D_i)` vs `E_i`" under a Haar-preserving homeomorphism `Ψ_i` of `ℤ_2` or `ℤ_3`, failing on an explicit dense sibling set (`Theorem M`).
- **Queued Wave 79 Moonshot Gate:** Test transplanting **Flatto–Lagarias–Pollington (`FLP`) / Dubickas (`limsup - liminf ≥ 1/3` for EVERY `ξ > 0`)** — the lone unconditional every-orbit (`F4`-escaping) theorem in `Core(2, 3)` — onto the adaptive-exponent Collatz divergence recursion `τ_{k+1} = (3 τ_k - 1)/2^{d_k}` (checking strictly against Wave 47 `Test 34`, `3n - 1`, and `5n + 1`).
