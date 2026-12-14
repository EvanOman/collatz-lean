# Wave 77 Synthesis & Autopsy — `Theorem Ω1` Stage-2 Certification (Sharp `S^{-5/4}` / `S^{-1.701}`), `B_ℓ` Localization, & Continent 39 (`u v^r` / Sturmian / Subspace) Kill (`Test 71`)

> **Epistemic Status:** **`Theorem Ω1` `STAGE-2 CERTIFIED` and published as our third permanent-theory dossier in [`research/theorems/lchi-omega-lower-bound.md`](../theorems/lchi-omega-lower-bound.md) (termwise `(4/q)^m` telescoping improves `S^{-4}` to `S^{-5/4}` for `q ≥ 5` with zero log factor and `S^{-1.701}` for `q = 3`); `B_ℓ` ball localization proved at Stage-1 up to `ℓ ≤ j/2` (`ℓ/S ≤ 0.3155` for `q = 3`); Continent 39 (`2`-adic `u v^r` power exclusion & Adamczewski–Bugeaud / Subspace) `KILLED` as redundant with Wave 2's Lean-checked `sameBlock_spacing` + `no_escape_additive_complexity` (`Test 71`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 71** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — `Theorem Ω1` Stage-2 Certification & `B_ℓ` Localization

All four components (`u`-averaged Plancherel constant `(q+1)/q`, `Lemma A`, `Lemma B`, and termwise `(4/q)^m` telescoping) cleared independent hostile refereeing and exact-`Fraction` replays (`0` violations across `q ∈ {3, 5, 7}`, both signs `±`), yielding [`research/theorems/lchi-omega-lower-bound.md`](../theorems/lchi-omega-lower-bound.md):
- **`q ≥ 5`:** `d → ∞` eliminates telescoping length completely (`G(S) ≥ ((q - 4)/4) c_q max_j O_j(S)`), giving **`‖𝓛_χ^S 1‖_{L²} ≥ c'_q S^{-5/4} 2^{S/2}`** (zero log factor!).
- **`q = 3`:** Termwise `(4/3)^m` telescoping gives **`‖𝓛_χ^S 1‖_{L²} ≥ c S^{-1.701} 2^{0.47497 S}`** (beating `(4/3)^S = 2^{0.41504 S}`).
- **`B_ℓ` localization (`Stage-1`):** Exact conditional identity holds on `B_ℓ = {r ≡ 0, u ≡ 1 mod q^ℓ}` up to `ℓ ≤ (j_0 + 1)/2` (`ℓ/S ≤ 0.3155` for `q = 3`, rate `2^{0.44995 S}` on syndetic scales with `O(log n)` gaps); beyond `j/2` only a `q^{-(2ℓ - j)}`-thin slice is probed (`Tests 62–64` point-detection wall; `ℓ = S` collapses trivially to `A_S^2 = F^{(S)}(0, 1)^2`).

---

## 2. Mission 2 — Continent 39 (`u v^r` / Sturmian / Subspace Divergent-Orbit Exclusion): **`KILLED` (`Test 71`)**

1. **Exact redundancy with Wave 2 (`[P][C]`):** Along any actual orbit (`3n ± 1` or `5n + 1`), `D_v y - Q_v = 2^{S_v}(y - T^{S_v} y)` (`0 / 9,000` violations), so `2^M ∣ (D_v y - Q_v)` is literally `Collatz/Wave2/EscapeObstruction.lean`'s Lean-checked `sameBlock_spacing` (`|y - T^{S_v} y| ≥ 2^{M - S_v}`). Sturmian escape is already excluded in Lean by `factor_dictionary_growth` and `no_escape_additive_complexity` (`p_w(m) ≤ m + K`).
2. **Sharpest elementary complexity bound (`[P]`):** For any non-eventually-periodic orbit, `p_w(h) ≥ N(h) := #{t : x_t < 2^h}` forces `p_w(h) ≥ h / log_2(3/2) - O(log x_0) ≈ 1.7095 h` on `3n ± 1` (killing all `liminf p(h)/h < 1.7095`, and forcing `p_w(h)/h → ∞` on any sub-exponential divergent orbit, ruling out `k`-automatic/morphic/linearly-recurrent sub-exponential divergence by Cobham's theorem). Exponentially growing divergent orbits remain open at linear complexity (`N(h) ≤ h/g`).
3. **Adamczewski–Bugeaud / Ridout / Subspace vacuity (`[P]`):** Because the target `x_0 ∈ ℕ` is rational (not algebraic irrational), the product formula (Liouville) is already sharp for rational `2`-adic approximants; Schmidt/Ridout add nothing.
4. **Controls:** Identical on `3n - 1`; on `5n + 1`, `N(h) ≥ h / log_2(5/2) = 0.756 h < h + 1`, leaving Sturmian slopes `β > 0.861` open; fails cleanly on time-varying `F3` offsets.
