# Wave 96 Synthesis & Autopsy — Continent 63 (`Theorem Div-Sing` Stage-1) & Continent 64 (Descriptive Set Theory / Baire / Wadge Complexity) Kill (`Test 90`)

> **Epistemic Status:** **Continent 63 (`Theorem Div-Sing`) banked as Stage-1 permanent divergence theory (`[P][C]`):** for every divergent `3n + 1` orbit and every weak-* cluster point `ν` of its `3`-adic empirical measures `(1/N) ∑_{t < N} δ_{x_t}`, `ν(3ℤ_3) = 0`, `μ_sing(ℤ_2) ≥ 2θ - 1 = 0.261860`, and **`ν_sing(ℤ_3) ≥ c_* = (θ - p_c)/(1 - p_c) = 0.055870`** (with `≥ c_*` mass on points of upper local dimension `≤ H_2(p)/(p log_2 3) < 1`, ceiling `H_2(θ) = 0.949956` at `p = θ`); load-bearing hypothesis **"IFS branch = parity"** isolated via `W8`/`T_8` controls; **`F1`-blind to `3n - 1` and `F8`-satisfied by `5n + 1`** (`c_*(5) = 0.012712`, empirical `5`-adic dim `~0.81 < 0.869`), queued for Wave 97 Stage-2 hostile refereeing as Permanent-Theory Dossier #6. **Continent 64 (Descriptive Set Theory, Baire Category, & Borel/Wadge Complexity on `(ℤ_2, T)`) `KILLED` (`Test 90`)** with the exact classification table banked (`[P]`) (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 90** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 63: `Theorem Div-Sing` (Stage-1 Permanent Theory, `[P][C]`)

### Statement & Key Proof Repairs
> **Theorem Div-Sing (Stage-1, `[P][C]`):** Let `x_t = T^t(x_0)` be any divergent `3n + 1` orbit (`x_0 ∈ ℕ`, `x_t → ∞`), let `μ` be any weak-* cluster point of the `2`-adic empirical measures `(1/N) ∑_{t < N} δ_{x_t}` on `ℤ_2`, and let `ν` be any weak-* cluster point of the `3`-adic empirical measures on `ℤ_3`. Set `θ := 1 / log_2 3 ≈ 0.630930` and let `p_c ≈ 0.609090` be the unique root of `H_2(p) = p log_2 3` on `(1/2, 1)`. Then:
> 1. `μ` is `T`-invariant with `μ(\text{odd}) ≥ θ` and `2`-adic singular part **`μ_sing(ℤ_2) ≥ 2θ - 1 ≈ 0.261860`**;
> 2. `ν(3ℤ_3) = 0`;
> 3. **`ν_sing(ℤ_3) ≥ c_* := (θ - p_c)/(1 - p_c) ≈ 0.055870`**, with `ν`-mass at least `c_*` carried on points of upper local `3`-adic dimension `≤ H_2(p)/(p log_2 3) < 1` (at `p = θ`, `H_2(θ) ≈ 0.949956`).

Two structural gaps in naive ergodic sketches are repaired explicitly:
1. **Mixture trap closed via one universal Haar-null Doob maximal set (`[P]`):** Mixing singular measures does not in general stay singular (`Haar = ∫ δ_z dHaar(z)`). Instead, lift to the two-sided shift `(Ω, σ, μ̃)` (pre-time-`0` padded with zeros) so non-ergodic Shannon–McMillan–Breiman on past cylinders gives `-(1/n) log_2 μ̃[ω_{-n..-1}] → h(ω) = h_{KS}(μ_{e(ω)}) ≤ H_2(p(ω))` while Birkhoff gives `(1/n) #1s → p(ω)`. For `p(ω) > p_c`, `s = (h + ε)/(p log_2 3) < 1` forces `ν(B_k(π_3 ω))/Haar(B_k(π_3 ω)) → ∞`. By Doob's maximal inequality on the `3`-adic tree, **`D_ν := {z ∈ ℤ_3 : sup_k ν(B_k(z))/Haar(B_k(z)) = ∞}`** is a single Haar-null set for every finite `ν`, giving `ν_sing(ℤ_3) ≥ ν(D_ν) ≥ μ̃(p(ω) > p_c) ≥ (θ - p_c)/(1 - p_c)` by Markov on `𝔼_{μ̃}[p] ≥ θ`, `p ≤ 1`.
2. **`p_e = 0` (`0^ℤ`) component handled by portmanteau lower-semicontinuity (`[P]`):** The set of trajectories with finitely many past `1`s and at least one `1` is `μ̃`-null (disjoint shift translates), leaving `U_∞` (infinitely many past `1`s) plus `λ_0 = μ({0})` on `0^ℤ`. Because `φ ∘ g_m · 1_{U_m}` is lower semicontinuous for `φ ≥ 0`, portmanteau gives **`ν ≥ π_3*(μ̃|_{U_∞})`** (equality iff `λ_0 = 0`; the `0^ℤ` mass comes from long halving runs `2^{-j} y` and lands near-uniformly on `ℤ_3^×`, already counted inside `p ≤ p_c`).

### Controls, Constants, & Load-Bearing Hypothesis (`[P][C]`)

| Map / Control | `θ_q` or `p_odd` | `p_c(q)` | `c_*(q)` | `H_2(p)/(p log_2 q)` | Empirical `m = 1..6` `q`-adic increments |
|---|---|---|---|---|---|
| `3n + 1` (theory) | `0.630930` | `0.609090` | **`0.055870`** | `0.949956` | Bernoulli(`p`) mod `3^9` stays strictly `<` ceiling (`p = 0.6309 → 0.858`) |
| `5n + 1`, `x_0 = 7, 21, 41` | `0.496–0.499` (`θ_5 = 0.430677`) | `0.423346` | `0.012712` | `0.863–0.869` | `.711 .793 .808 .814 .807 .773` (obeys ceiling) |
| **`W8`**, `x_0 = 1` | `0.8637` | — | — | `0.420` (exceeded!) | `.853 .894 .791 .731 .770 .741` (true ceiling `1/(p log_2 3) = 0.730`) |
| **`T_8`**, `x_0 = 3` | `1.0000` | — | — | `0.000` (exceeded!) | `.631 .631 .631 .631 .631 .631` (true ceiling `1/log_2 3 = 0.631`) |

- **Red-team catch (`[P][C]`):** `W8` (`mod 16`) and `T_8` (`mod 8`) break the `H_2(p)` ceiling because their IFS branch index depends on higher residues, not parity alone (their generic `1`-bit branch ceiling `1/(p log_2 3)` is trivial at `p = θ`). Thus **"IFS branch = parity"** is a load-bearing hypothesis of `Theorem Div-Sing`.
- **Scope (`[P]`):** Genuine permanent divergence theory (`F1`-blind to `3n - 1`; `F8`-satisfied by `5n + 1`), zero `NoDivergence` leverage without an archimedean equidistribution theorem on `ℤ_3`. Queued for Wave 97 Stage-2 hostile refereeing (including exact certified rational brackets for `p_c, c_*`) to promote as Permanent-Theory Dossier #6.

---

## 2. Mission 2 — Continent 64 (Descriptive Set Theory, Baire Category, & Wadge Complexity): **`KILLED` (`Test 90`)**

Via Lagarias' Haar-preserving homeomorphism `Q : (ℤ_2, T) ≅ ({0, 1}^ℕ, σ)` and `S_n := K_n log 3 - n log 2`, every dynamical locus has exact Borel/Wadge rank, category, and Haar measure (`[P]`):

| Locus in `ℤ_2` | Exact Borel / Wadge Class | Baire Category | Haar Measure | Proof Key |
|---|---|---|---|---|
| `Per(T)` | **`Σ⁰₂`-complete** | meager | `0` | Countable & dense (hence not `G_δ` by Baire) |
| `Basin_{ℤ_2}(1)` | **`Σ⁰₂`-complete** | meager | `0` | Countable (`|T^{-1} y| ≤ 2`) & dense (`Q`-image `{u · (10)^∞}`) |
| `FullSimplex(T)` | **`Π⁰₂`-complete** | **comeager** | `0` | Specification residual (`∀j ∀k ∀N ∃n > N`), Haar-generic complement dense |
| `LimsupDiv(T)` | **`Π⁰₂`-complete** | **comeager** | `0` | `∀M ∀N ∃n ≥ N : S_n > M` open dense; complement dense via `0`-blocks |
| `FormalDiv(T)` | **`Π⁰₃`-complete** | meager | `0` | Continuous reduction from `C_3 = {α ∈ 2^{ℕ×ℕ} : ∀m, row m eventually 0}` |

- **Integer collapse (`[P]`):** On `ℕ`, Wave 31B (`c_∞ < ∞`) forces `ℕ ∩ LimsupDiv(T) = ℕ ∩ FormalDiv(T) = Div(ℕ)`.
- **Kill (`[P]`):** `ℕ` is countable, dense, `Σ⁰₂`-complete, meager, and Haar-null — invariants shared identically by **`D = ℕ ∪ {-1}`** (which meets `FormalDiv(T)` at `-1`) and **`-ℕ`** (via Haar-preserving homeomorphism `φ(x) = -x` conjugating `3n + 1` to `3n - 1`, `F1`). No descriptive, category, measure, or Wadge invariant separates `ℕ` from these controls.
