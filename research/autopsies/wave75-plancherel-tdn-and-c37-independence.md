# Wave 75 Synthesis & Autopsy — Exact `𝓛_χ` Plancherel Decomposition, `TDN` Reduction for the `Ω`-Theorem, General-`q` Parity Theorem, & Continent 37 Independence Kill (`Test 69`)

> **Epistemic Status:** **Exact Plancherel / collision theorem for `‖𝓛_χ^S 1‖²_{L²(Haar)}` proved (`[P][C]`), reducing the Quenched-to-Annealed `Ω`-Theorem to pure integer counting (`TDN`, Stage-0 gate passed across `q = 3, 5, 7`); General Odd-`q` Parity Theorem `A_S^{(q)} ≡ 2 (mod 4)` (`∀ S ≥ 2`) & Wave 74 facts proved (`[P][C]`); Continent 37 (`PA`/`IΣ_1`/`IΔ_0 + exp` independence & non-standard models) `KILLED` (`Test 69`, banking the `Π⁰₁` Trap)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 69** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — Exact `𝓛_χ` Plancherel Identity, `TDN` Reduction, & General-`q` Parity Theorem

1. **Exact Plancherel / Level Decomposition (`[P][C]` exact rationals on `(3,4), (3,5), (5,3), (7,3)`):**
   With `w = 1 + 1/q` and `m_j(ρ, t)` the total weight `w^{S - p(π)}` of `j`-prefixes having `Y_π ≡ ρ + t q^{j - 1} (mod q^j)`,
   $$\|\mathcal{L}_\chi^S 1\|_{L^2(\mathrm{Haar})}^2 \;=\; w^{2S} + \frac{q + 1}{q} \sum_{j=1}^S \sum_{\rho \bmod q^{j-1}} \sum_{t \bmod q} \big(m_j(\rho, t) - \bar{m}_j(\rho)\big)^2.$$
   Every level term is non-negative: the `L^2` norm is identically the annealed mean squared `(4/3)^{2S}` plus top-digit variance at every `q`-adic scale. On fixed weight slice `k` (`N = C(S, k)`), `E_k = (1 + 1/q) P_k - (q^2 - 1) ∑_{j=1}^{k-1} q^{2j - 1 - 2k} P_j - q^{1 - 2k} N^2` where `P_k = ∑_y #{x < 2^S : T^S x = y, k odd}^2` is the exact inverse-tree coalescence second moment.
2. **Stage-0 Gate PASSED (`[C]`):** Exact rational DP shows sparse `q = 3` slices stay strictly above `-1` (`E_k/N - 1`: `-0.095` at `κ = 0.75`, `-0.243` at `κ = 0.667`, threshold minimum flat at `-0.46..-0.48`), with bulk controls `c_5 ≈ 0.60, c_7 ≈ 0.90`, `a_S^{(5)} ≍ 0.81 · 2^S`, `a_S^{(7)} ≍ 1.33 · 2^S`, and `q = 3` local norm base `1.392` at `S = 25` heading toward `2^{0.4825} = 1.397` (`Γ/a = -0.032 → -0.024`). *(Adversarial caveat: against honest diagonal `P_k`, `E_k/P_k` decays slowly and `P_{k-1}/(q P_k) → 1`, ruling out collision-ratio proofs.)*
3. **Exact Reduction to `TDN` (`[P][C]`):** Keeping only the top level gives
   $$E_k \;\ge\; (1 - q^{-2})\,\#\{\rho \bmod q^{k-1} : q \nmid n(\rho)\},$$
   reducing `E_k ≥ c N` to **`TDN`** (at least `c N` classes mod `q^{k-1}` have count not divisible by `q`; empirically rock-solid: `0.408` at `q = 3, κ = 0.75` [`0.389` singletons], `0.266` at `κ = 0.667`, `0.425` at `q = 5, κ = 0.5`). Queued for Wave 76 super-sparse accidental-pair attack.
4. **Four Banked Small Permanent Facts (`[P][C]`):**
   - **General-`q` Parity Theorem:** For **every odd `q ≥ 3` and all `S ≥ 2`**, **`A_S^{(q)} ≡ 2 (mod 4)`** (at `S = 1`: `A_1 = 2` if `q ≡ 3 mod 4`, `A_1 = 0` if `q ≡ 1 mod 4` — correcting Wave 74's `S ≥ 1` slip; `0` violations across `q = 3..15, S = 2..22`).
   - Verified proofs of `A_S = (𝓛_χ^S 1)(0, 1)`, the exact `L^2`-isometry second-moment recursion `a_n = 2 a_{n-1} + 2 Γ_{n-1}`, and the `Portrait Identity` `B_q(S) = 𝔼_{ℤ_2}[(-1)^{x_S + Φ_q(x)_S}]`.

---

## 2. Mission 2 — Continent 37 (Independence from `PA`/`IΣ_1`/`IΔ_0 + exp` & Non-Standard Models): **`KILLED` (`Test 69`)**

1. **`Π⁰₁` Trap (Banked Permanent Fact, `[P]`):** `NoNontrivialCycles` is `Π⁰₁` in `IΔ_0 + exp`. For any consistent `T ⊇ Q`, `T ⊬ φ` (`φ ∈ Π⁰₁`) implies `φ` is **true** in `ℕ` (a false `Π⁰₁` sentence has a standard witness refuted by `T`). Proving `PA ⊬ NoNontrivialCycles` is therefore strictly harder than proving `NoNontrivialCycles`.
2. **Every known independence engine fails (`[P][R][H]`):**
   - *Consistency strength (Gödel/Rosser, Friedman, Wilkie–Paris):* requires `3n + 1` itself to interpret proof search (`φ → Con(T)`).
   - *Growth-rate (Paris–Harrington, Kirby–Paris, Goodstein):* requires witness `τ(n)` to dominate provably total functions, contradicting heuristic `τ(n) ≲ 41.7 log n`.
   - *Witnessing (Buss/KPT):* iterating `T` finds `t` in polytime whenever `τ = O(log n)` (vacuous).
   - *Conway/Kurtz–Simon (`F0`):* applies only to the uniform class; if `3n + 1` simulated arbitrary halting with `halt = reach 1`, non-halting inputs would make Collatz **false**, not independent.
   - *Model constructions (`[P]`):* completeness/compactness is circular (`PA ⊬ φ` as input); ultrapowers preserve `Th(ℕ)` (`[defect_i] ≠ 0`); overspill preserves nonzero `3n + d` denominators (`b(A) = 1` is never produced); bounded-arithmetic forcing needs a free relation `R` (`Δ_0` facts are absolute for cuts/end-extensions); and Shoenfield absoluteness blocks set forcing (`ZFC`).
