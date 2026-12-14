# Wave 70 Autopsy & Discovery — Half-Line `ℓ²` Contraction Kill (`Test 64`), Continent `34A` Wrong-Sign Kill, & Continent `34B` `5n + 1` Entropy–Capacity Duality (`Theorem D`, Meta-Barrier `F8`)

> **Epistemic Status:** **Half-line `ℓ²` contraction for `θ_1 < log_2 3 - 1` `KILLED` by exact phase-blindness + `2`-adic resonance (`Test 64`, `sup_n ‖L_{n+r}…L_{n+1}‖^{1/r} = 1/(2√w - 1)`); Continent `34A` (Mayer–Ruelle / Lefschetz on Chamberland's `f`) `KILLED` (wrong sign + `F2/F6`); Continent `34B` (`Reverse-Tao` on `5n + 1`) `KILLED` by `Theorem D` (`Entropy–Capacity Asymmetry`, new Meta-Barrier Row `F8`), isolating the **Horizon+1 Parity Lemma `B_q(S) → 0`** as the minimal universal post-horizon target** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 64** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — `θ_1` Gate-0 to `m = 400` & Half-Line `ℓ²` Contraction Kill (`Test 64`)

- **Gate-0 (`640`-bit fixed point, certified error `≤ 2^{-371.8}`, `[C]`):**
  - Refutes Wave 69's "clean convergence to `3^{-1/2}`": `|φ_m(1)|^{1/m}` crosses `log_2 3 - 1 = 0.58496` at `m = 129` (`0.5863`), `131` (`0.5878`, `c_{131} = 10.4`), and `132` (`0.5854`), while settling to an apparent Lyapunov exponent **`θ_1 ≈ 0.567 ± 0.008`** (`64`-frequency ensemble `0.565–0.569` at `m = 100..360`), below the `L^2` RMS exponent `3^{-1/2} = 0.5774` by a Jensen gap (`[H]`).
  - `|Λ_n| = n^{3/2} (ρ^*)^{-n} |A_n(⌊n log_2 3⌋ - 6)|` stays bounded away from zero (`3.56 → 5.08` over `n = 60..250`, all 8 `{n log_2 3}` bins in `[3.97, 5.11]`), but has not yet converged (`m = 131` spike contributes `22%` of the proxy sum). Correct hypothesis for `Theorem A` is summability `H_θ: ∑_m |φ_m(1)| (log_2 3 - 1)^{-m} m^C < ∞` (`[P]`).
- **Exact Obstruction to Half-Line `ℓ²` Contraction (`Test 64`, `[P][C]`):** Write `L_n = f(S) D_n` (`f(z) = z/(2 - z)`, `D_n = diag e(θ_n(t))`).
  1. **Prop 1 (Phase-blindness `[P]`):** `‖L_n‖_{ℓ²(w^t)} = 1/(2√w - 1)` for `w > 1/4`, independent of phases (`< 0.58496 ⟺ w > w_c = 1.8354`).
  2. **Prop 2 (`2`-adic digit formula `[P][C]`):** `θ_n(t) = ((-3^{-n}) mod 2^t)/2^t + 2^{-t} 3^{-n}`, depending only on `n mod 2^{t-2}` (`ν ↦ L_ν` is not norm-continuous on `ℤ_2`).
  3. **Prop 3 (Integer-point resonance `[P][C]`):** Because `-1/5 ≡ 3 (mod 8)` lies in `closure(3^ℤ) ⊂ ℤ_2`, for every `r, T` a full class `n mod 2^{T-2}` satisfies `2^T ∣ 5 · 3^{n+r} + 1` (verified at `N = 25,907,951,026,933` for `2^{48}`), making all `r` consecutive steps phase-free (`‖L_{n+r}…L_{n+1}‖^{1/r} = 0.993` at `w = 1`).
  4. **Corollary (`[P]`):** `sup_n ‖L_{n+r}…L_{n+1}‖^{1/r}_{ℓ²(w^t)} = 1/(2√w - 1)` for every `r ≥ 1` and `w > 1/4` (at `w > 1.8354`, `‖1_{[0,T]}‖_w = w^{T/2}` reproduces only the phase-free Chernoff bound `|v_m(0)| = 1`). Uniform operator-norm proofs of `θ_1 < 0.58496` are **killed** (`3n - 1` has complex-conjugate phases and identical singular values).

---

## 2. Mission 2A — Continent `34A` (Mayer–Ruelle / Lefschetz on Chamberland's `f`): **`KILLED`**

1. **Wrong sign (`[P]`):** `f'(n) = 1/2` (even), `3/2` (odd), so integer cycle multiplier is `3^K / 2^S`. Positive cycles (`2^S > 3^K`) are **attracting (Fatou set)**, while negative cycles `-1, -5, -17` are **repelling (Julia set)** — any Ruelle/Mayer determinant on the repelling set sees ONLY the control side (`-1, -5, -17`) and is blind to positive cycles!
2. **No finite Lefschetz trace (`[P][R]`):** `f` is transcendental with essential singularity at `∞` and infinitely many critical values (outside nuclear class-B).
3. **Exact `F2` entire witness (`[P]`):** Adding `c_5 h_5 + c_{11} h_{11}` with `h_a(z) = (sin π(z-a)/(π(z-a)))^2` produces an entire extension of the `5 ↔ 11` edited map with unchanged values and derivatives at every other integer; `f + λ sin(π z)` shifts all multipliers while preserving integer dynamics (`F2 + F6`).

---

## 3. Mission 2B — Continent `34B` (`5n + 1` Divergence Paradox): **`Theorem D` & Meta-Barrier Row `F8`**

- **Status (`[R][P]`):** Both `∃ n` divergent under `5n + 1` (Lagarias C3) and `δ̄(Basin_{5n+1}(1)) < 1` remain open. Proved the exact Korec dual (`[P]`): density `1` of `n` satisfy `max_{k ≤ log_2 n} T_5^k(n) ≥ n^{log_4 5 - ε}` (`log_4 5 = 1.16096`, stopping at the `log_2 n` bit budget).
- **Theorem D (Entropy–Capacity Asymmetry, `[P][C]`):** Each Syracuse step consumes `H(Geom(1/2)) = 2` bits of `2`-adic entropy and creates `log_2 q` bits of `q`-adic capacity:
  - `H(Syrac_n^{(q)}) ≤ 2n` and `q^n ∑ P_n^2 ≥ (q/3)^n`.
  - **Negative drift (`log_2 q < 2`) `⟺` similarity dimension `2 / log_2 q > 1`** (overlapping, merging, Tao's fine-scale mixing works: `q = 3`, `Osc_{n-1,n} = 0.164`).
  - **Positive drift (`log_2 q > 2`) `⟺` similarity dimension `2 / log_2 q < 1`** (near-injective, singular: `q = 5`, dim `log 4 / log 5 = 0.861`, `5^n ∑ P_n^2 = 72.5` at `n = 8` [ratio `1.669 ≈ 5/3`], `Osc_{n/2, n} = 1.106 → 2`).
  - Consequently, Tao's mixing engine and positive drift are **mutually exclusive by the same inequality**: `Law(Pass^X(N_y))` is supported on `≤ X^{1/α}` points of `[X, 2.5 X]`, forcing `TV ≥ 1 - K X^{-(1 - 1/α)}` to any uniform proxy (`[P]`). Route I backward-tree counting (`5^k ∣ (2^s - Q_5(A))`) hits `F7` beneath the Parseval floor (`δ_5 = 0.01391`).
- **New Meta-Barrier Row `F8` (Entropy–Capacity / Injectivity):** Any transport of (log-)uniform measure along an injective coding direction (`log_2 q > 2`) is singular at the next scale, voiding comparison-to-fresh-uniform arguments.
- **Wave 71 Live Target:** The **Horizon+1 Parity Lemma** `B_q(S) := 2^{-S} ∑_{r < 2^S} (-1)^{T_q^S(r)} → 0` (and fixed-`j` blocks) — testing whether free-walk `CSR` + Schlickewei `{∞, 2, q}` breaks past the `S`-bit horizon on **BOTH `q = 3` AND singular `q = 5` (`5n + 1`)**!
