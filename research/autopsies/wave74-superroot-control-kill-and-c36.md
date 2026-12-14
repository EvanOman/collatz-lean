# Wave 74 Autopsy — Super-Square-Root `|B_3(S)|` Control Failure, Continent `36A` (`𝓛_χ`) Kill, & Continent `36B` (GCD-Graph & `Aut(T_2)` Portrait) Kills (`Test 68`)

> **Epistemic Status:** **`|B_3(S)| ≍ (2/3)^S` super-square-root claim `REFUTED` by `q = 7` control (`Test 68`, Wave 73's "`√2` excluded at `2σ`" retracted); Continent `36A` (twisted backward transfer operator `𝓛_χ`) `KILLED` (`4/3` is annealed Haar eigenvalue only, `C^0` radius `2`, no Lasota–Yorke gap, sparse floor `≥ 1.397^S`); Continent `36B-1` (GCD-graph) & `36B-2` (`Φ ∈ Aut(T_2)` portrait/fixed-point tree) `FAST-KILLED`, banking two permanent facts (`Portrait Identity` & `A_S ≡ 2 mod 4` for all `S ≥ 1`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 68** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — `q = 5, 7` Control Failure & Continent `36A` (`𝓛_χ`) Kill (`Test 68`)

- **`q = 5, 7` Control Gate FAILED (`[C]`):** Exact slice-resolved MITM up to `S = 50` shows `q = 7` exhibits the exact same `5×` decay of `z_q = |A_S^{(q)}| / 2^{S/2}` as `q = 3` (`1.67 → 0.31–0.39` over `S = 28..50`, naive log-linear base `1.344 ± 0.012` vs `8/7 = 1.143`!). Strong lag-1 autocorrelation (`+0.58 / +0.69 / +0.65`) understated Wave 73's fit SE; variance ratio `R = ∑ dev^2 / ∑ C(S, k)` stops decaying on `S = 32..50` (`0.12 → 0.076 → 0.089` vs `0.889^S` prediction `0.12 → 0.06 → 0.03`). Sparse slices (`k > κ^* S = 0.609 S`) maintain Poisson-order variance (`RMS/√N ∈ [0.26, 0.72]`), implying heuristic floor `|A_S| ≳ 2^{0.4825 S} = 1.397^S > (4/3)^S` (`[H]`).
- **Exact Twisted Operator `𝓛_χ` (`Continent 36A`) KILLED (`[P][C]`):**
  - `(𝓛_χ H)(r, u) = H(2r, 2u) + (-1)^t H((2r + 2ut - 1)/3, 2u)` (`r + ut ≡ 2 mod 3`) satisfies **`A_S = (𝓛_χ^S 1)(0, 1)`** (`0` violations through `S = 38`) and exact Haar eigenmeasure **`∫ 𝓛_χ H dm = (4/3) ∫ H dm`** (the Duhamel identity is `δ_0 = m + (δ_0 - m)`).
  - **Kill:** `C^0` spectral radius is `2`; the odd branch is `3`-adically expanding (no Lasota–Yorke on Lipschitz); the adjoint's `(4/3)^S` bound is weaker than trivial `3^N (4/3)^S`; evaluating at `δ_0` requires all `S` levels (`Tests 62–64` non-compactness wall); and exact/MC `‖𝓛_χ^n 1‖_{L^2(Haar)} / 2^{n/2}` grows at base `≈ 1.38 > 4/3` over `n = 16..38` (with `r = 0` typical at rank `0.57–0.94`, and exact second-moment recursion `a_n = 2 a_{n-1} + 2 Γ_{n-1}` showing `Γ/a ≈ -0.04`, not `-1/9`).

---

## 2. Mission 2 — Continent `36B`: GCD-Graph & `Aut(T_2)` Portrait Fast-Kills + Two Permanent Facts

- **`36B-1` (Cycle GCD-Graph & Incidence) KILLED (`[P][C]`):** `gcd(x_i, x_{i+r}) ∣ Q_r` holds on every orbit segment without cycle closure (`F5a`), holds with nontrivial gcds (`5, 11, 7, 19`) on `3n - 1, 3n + 5, 3n + 7, 3n + 11, 3n + 13` (`F1/F3`), reduces to `D ∣ Q` at `r = K` (`C4`), and prime-by-prime is `F1`.
- **`36B-2` (`Φ ∈ Aut(T_2)` Portrait & Fixed-Point Tree) FAST-KILLED (`[P][C]`):** Dies to `F1` (`Φ_{3n-1} = Φ ∘ (-id)` preserves all `Aut(T_2)` invariants; Collatz is dense `Φ(ℤ_{>0}) ⊂ (1/3)ℤ`), `F6` (not finite-state), and `F4/F2` (critical `0`-or-`2` fixed-point branching tree grows `≈ 2.9 n` on both `3x + 1` and `7x + 1`, independent of `Collatz.Conjecture`).
- **Two Banked Small Permanent Facts (`[P][C]`):**
  1. **Portrait Identity:** `B_3(S) = 𝔼_{ℤ_2}[(-1)^{x_S + Φ(x)_S}]` (the unique nonzero first-order Walsh correlation between `x` and `Φ(x)`).
  2. **Exact Parity Theorem:** **`A_S ≡ 2 (mod 4)` for ALL `S ≥ 1`** (forcing `A_S ≠ 0`, `|B_3(S)| ≥ 2^{1 - S}`, and `Φ mod 2^{n+1}` an odd permutation for all `n ≥ 2`; verified `S ≤ 50` + `57, 58`, and observed on `q = 5, 7`).
