# Wave 80 Synthesis & Autopsy — Continent 42 (`3`-Adic Contraction / `SML` / `DML`) & Continent 43 (Algebraic Correspondences / Canonical Heights / `Vojta` / `o`-Minimal `Pila–Wilkie` / Non-Pisot `3/2` Rauzy Tiles) Kills (`Test 74`)

> **Epistemic Status:** **Continent 42 (`3`-adic contraction & Skolem–Mahler–Lech / Bell–Ghioca–Tucker Dynamical Mordell–Lang interpolation) `KILLED` (`Lemmas 42A–42D`); Continent 43 (`2`-to-`2` algebraic correspondence `Γ ⊂ ℙ^1 × ℙ^1` / Kawaguchi–Silverman / canonical heights / Vojta, `o`-minimal `ℝ_{an, exp}` Pila–Wilkie, & non-Pisot `3/2` Rauzy tiles) `KILLED`; one new control-map invariant banked (`T_8` realizes exactly `F_{n+3} - 1` parity words of length `n` — golden-mean subshift entropy `log_2 φ ≈ 0.694 < 1`, failing `ℤ_2` Haar preservation)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 74** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 42 (`SML` / `DML` / `p`-Adic Interpolation): **`KILLED`**

1. **`Lemma 42A` (Interpolation Rigidity, `[P]`):** If `n ↦ f^{r + Nn}(x)` extends continuously to `ℤ_p` and the orbit of `x` is eventually periodic, then `f^r(x)` is already periodic (density of `{n ≥ n_0}` in `ℤ_p`). Thus under `Collatz.Conjecture`, the only interpolable orbit is `{1, 2}` — `SML`/`BGT` cannot even be set up on convergent orbits for any prime `p` or Mahler/Amice basis.
2. **`Lemma 42B` (Triviality on Fixed Words, `[P][C]`):** Along a fixed word `w` (`a = 3^k/2^n`), `A^m(x) = a^m(x - x_w) + x_w` is analytic only for `p ≥ 5` (where `a` is not a root of unity, so `A^m(x) = y` trivially has `≤ 1` solution); at `p = 3` (`|a|_3 < 1`) Mahler coefficients do not vanish (`v_3` flat); at `p = 2` it expands (verified on `a = 3/4, A^{4m}(7)`: `v_5 = 2n`, `v_3 = 1` flat, `v_2 = -(8n - 1)`).
3. **`Lemma 42C` (`DML` Has No Target, `[P]`):** On `𝔸^1`, every proper subvariety is finite, so return sets are trivially finite unions of APs for any self-map. The lifted semigroup `⟨f_0, f_1⟩` is free (`w ↦ Q(w) mod 2^n` injective), where semigroup `DML` imposes no constraint.
4. **`Lemma 42D` (Skew Product Collapses to `Core(2, 3)`, `[P]`):** On `ℤ_2 × ℤ_3`, the expanding base cannot be interpolated, the `ℤ_3` fibre forgets `x_3` at rate `3^{-k}`, and `ℤ` is dense by CRT — recovering `w ↦ ∑ 3^i 2^{-j_i} ∈ ℤ_3` (Wave 78 Bedrock Normal Form).
5. **Control Gauntlet & Exact Probes (`[P][C]`):** `x ↦ -x` preserves every `ℤ_p` (`3n - 1`, `F1`); `T_12 = T` verbatim on `ℤ \ 3ℤ` (verified for all `x < 3 × 10^5` with `3 ∤ x`) while `T_12(3)` diverges at `log_2(3/2)` bits/step; Mahler coefficients `Δ^n F(0)` (`n ∈ [200, 260)`) have `min v_p = 0` (`p ∈ {2, 3, 5}`) and `p`-adic recurrence `max_{k < 200} v_p(x_{k + p^m} - x_k)` stays at random noise `≈ log_p 200` identically across `T, T_12, T_8, 3n - 1`.
6. **New Control-Map Invariant (`[P][C]`):** On `ℤ/2^n`, `T` and `3n - 1` give full bijections (`2^n` words), whereas `T_8` realizes **`88, 609, 4180 = F_{n+3} - 1`** parity words at `n = 8, 12, 16` (golden-mean-type subshift, entropy `log_2 φ ≈ 0.694 < 1`) because its odd branch misses `1 mod 4` (failing `ℤ_2` Haar preservation) — sharpening `Lemma 41B` to an entropy invariant for `2^a`-modulus maps (while `3n - 1` remains full-shift).

---

## 2. Mission 2 — Continent 43 (Correspondences / Vojta, `o`-Minimal `Pila–Wilkie`, & `3/2` Rauzy Tiles): **`KILLED`**

1. **43A — `2`-to-`2` Correspondence `Γ ⊂ ℙ^1 × ℙ^1`, Kawaguchi–Silverman, Canonical Heights, & Vojta (`[P]`):**
   - `Γ = Γ_{f_0} ∪ Γ_{f_1}` has bidegree `(2, 2)`; `Γ^n` has bidegree `(2^n, 2^n)` (`λ_1(Γ) = 2`), while every branch is degree `1` (`h(x_n) ≤ h(x) + n log 3`), forcing arithmetic degree **`α_Γ(x) = 1 < λ_1 = 2`** on every path (Kawaguchi–Silverman void).
   - Pullback degree equals forward degree (ratio `1`), so canonical height `ĥ_Γ` does not exist (re-deriving Wave 65B `31A` non-polarizability by degree count), and zero ramification vacuates Silverman's Riemann–Hurwitz integral-orbit engine.
   - Vojta on `ℙ^1` is Roth/Ridout/`S`-units: integral orbits see only `D = {∞}` (`deg(K + D) = -1 < 0`, unconstrained); the cycle equation is unbounded-rank (`K + 2` terms, `F5a/F5b`); and `x ↦ -x` preserves all local heights (`3n - 1`).
2. **43B — `o`-Minimal Counting (`Pila–Wilkie` in `ℝ_{an, exp}`, `[P][C]`):**
   - Positive Collatz orbits are never eventually monotone (hence not definable curves in any `o`-minimal structure).
   - On fixed-word exponential curves `{(m, a^m c + x_w)}`, Pila–Wilkie `≪ H^ε` is strictly weaker than the trivial `2`-adic bound `O(log H)`.
   - The cycle locus `Z = {(s, k, x, q) : x(2^s - 3^k) = q}` is fibred by lines, so `Z^{alg} = Z` and **`Z^{trans} = ∅`** (Pila–Wilkie vacuous; fixing `w` makes dimension grow with `S`). Moreover, `F5a` rational cycles give `#{H ≤ X} ≥ X^{0.63}` (`0.648–0.657` at `S = 10..14`), forcing them into algebraic blocks, and rational points have Galois-orbit size `1` (no Pila–Zannier amplification; sign-blind via `H(x) = H(-x)`).
3. **43C — Non-Pisot `3/2` Rauzy / Rational Self-Affine Tiles (`[P][R]`):**
   - At the contracting `3`-adic place, `closure(ℕ) = ℤ_3` splits into clopen residue discs mod `3` with empty boundary (carrying only `mod 3^b` data shared by `T_12`).
   - On the expanding `ℝ × ℚ_2` side, the Steiner–Thuswaldner rational tile depends only on base `3/2` and digit translations/reflections (shared across `3n ± r, T_8, T_12`), while non-Pisot failure destroys all Pisot automatic/finiteness engines, reducing back to Mahler `P2` / `Core(2, 3)`.
