# Wave 93 Synthesis & Autopsy — Continent 58 (`p`-Adic Bourgain–Gamburd / Varjú / Hochman `L²`-Flattening) & Continent 59 (`H^2(\mathbb{T})` Hardy-Space Transfer Operators `\mathcal{K}_+` vs `\mathcal{K}_-`) Kills (`Test 87`)

> **Epistemic Status:** **Continent 58 (`p`-adic `L²`-flattening on `ℤ/3^n` for `DDH` / `Conjecture B`) `KILLED`** (primitive-shell energy `P_n` stays flat at `~0.47` through `n = 13`, giving `ε = 0` on `3n + 1` itself; `x ↦ (3x+1)/2` is a non-invertible semigroup; `-X_+ = 2^{-a}(-1 + 3(-X'_+))` makes every `|φ|` / shell-`L²` bound `F1`-symmetric); and **Continent 59 (`H^2(\mathbb{T})` & weighted Bergman operators `\mathcal{K}_+` vs `\mathcal{K}_-`) `KILLED`** (`‖\mathcal{K}_+^k‖ = ‖\mathcal{K}_-^k‖` for every `k ≥ 1`, `σ_p(\mathcal{K}_\pm^*) = ∅`, right semi-Fredholm index `+∞`, `dim ker_{H^2}(\mathcal{K}_\pm - I) = ∞` via finite-energy `ℓ²` harmonic dipoles with backward-tree effective resistance `R ≤ 12`, and no monotone weight makes `\mathcal{K}` compact) (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 87** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 58 (`p`-Adic `L²`-Flattening on `ℤ/3^n`): **`KILLED`**

- **Exact discrete-log DP (`n ≤ 13`, `[C]`):** For `X = 2^{-a}(1 + q X')` (`a ~ Geom(1/2)`), primitive-shell energy `P_n = E_n - E_{n-1} = ∑_{q ∤ ξ} |φ_n(ξ)|^2` stays flat at `0.4616 → 0.4696` (`P_n / P_{n-1} = 1.0014` at `n = 13`), giving **`ε = 0`** on `3n + 1` (while `5n + 1` grows at `5/3` per step = `Test 38` Rényi-2 criticality `q/3`). Fourier sup maximizers sit at powers of `2` (`64, 512, 4096, 8192`) with power-law decay `~n^{-2}` consistent with Tao's `n^{-A}`, not `3^{-sn}`.
- **Theoretical & symmetry kill (`[P][R]`):**
  1. Bourgain–Gamburd / Varjú / Lindenstrauss–Varjú require convolution powers on a **group** (`SL_2` or invertible `Aff(ℤ/p^n)`), whereas `x ↦ (3x + 1)/2` is a non-invertible semigroup contraction on `ℤ_3`.
  2. Bourgain (2005) subgroup exponential sums fail because `2^{-S_j}` (`S_j = 2j ± O(√j)`) has only polynomial support inside `⟨2⟩`; Hochman / Shmerkin give critical `D_2 = min(1, log 3 / log q) = 1` with no exponential shell rate.
  3. **Exact sign-symmetry (`F1`):** `-X_+ = 2^{-a}(-1 + 3(-X'_+))` is identically the `3n - 1` law, so `φ_-(ξ) = \overline{φ_+(ξ)}` under ANY path truncation (`DDH` holds verbatim on `3n - 1`).

---

## 2. Mission 2 — Continent 59 (`H^2(\mathbb{T})` Hardy-Space Operators `\mathcal{K}_+` vs `\mathcal{K}_-`): **`KILLED`**

1. **Identical Operator Invariants (`[P][C]`):** On `H^2(\mathbb{T}) ≅ ℓ²(ℕ)` (`\mathcal{K}_\pm e_n = e_{T_\pm(n)}`):
   - `\mathcal{K}\mathcal{K}^* = I + 1_A` (`A` = density-`1/3` branching class), `‖\mathcal{K}_\pm‖ = √2`, surjective with reduced minimum modulus `γ = 1` and right semi-Fredholm index `+∞` (open unit disc lies in `σ_p` with infinite multiplicity).
   - **Adjoint point spectrum is empty (`σ_p(\mathcal{K}_\pm^*) = ∅`, `[P]`):** `g_{T(n)} = λ g_n` forces `|λ| > 1` on `2^j n` (for `ℓ²`), which contradicts both cycles (`λ^L = 1`) and divergent orbits (`∑ |g|^2 = ∞`).
   - **Exact `k`-th power norm equality (`‖\mathcal{K}_+^k‖ = ‖\mathcal{K}_-^k‖` for ALL `k ≥ 1`, `[P][C]`):** `‖\mathcal{K}^k‖^2 = max_m |T^{-k}(m)|` depends only on `m mod 3^k` and maps `m ↦ -m` between `3n ± 1` (`max|T^{-k}| = 2, 3, 5, 7, 10, 14, 20, 26, 36, 48, 64, 84` for `k = 1..12`; `√(4/3) ≤ r(\mathcal{K}_\pm) ≤ √φ`).
2. **False Kernel Premise & Transience of the Backward Tree (`[P][C]`):** `dim ker_{H^2}(\mathcal{K}_\pm - I) = ∞` for BOTH signs! Along `4^j b`, `(2 · 4^j b ∓ 1)/3` cycles through all residues mod `3`, embedding a binary tree of edge length `≤ 6` with **effective resistance `R ≤ 12`** (`R ≈ 5.74, 4.66` at `b = 8, D = 40` for `3n + 1`; `4.14, 5.67` at `b = 16` for `3n - 1`), so Thomson's principle produces infinite-dimensional `ℓ²` harmonic dipoles. Only `ℓ¹` (finitely supported) fixed points see cycles (`F6`).
3. **Truncations & Weights (`[P][C]`):** Galerkin `P_N \mathcal{K} P_N` merely lists cycles inside `[1, N]` (`F6`; singular values `√2 : 1 : 0` sit at `N/6 : N/2 : N/3` for both signs). On `r^{2n}`, `\mathcal{K}` is unbounded; on **ANY monotone weight `w_n`**, compactness (`w_k/w_{2k} → 0`) contradicts odd-branch boundedness (`w_{2n} ≤ w_{2.25 n} ≤ C^2 w_n`), ruling out trace-class/Fredholm separation.
4. **Pre-Screening Rule Recorded (`±`-Isospectrality / `F1`):** Do not spend further waves on `L²`/operator continents on `ℤ_3`, `H^2`, or weighted `ℓ²` lacking an explicit, provably sign-breaking nonlinear positivity term.
