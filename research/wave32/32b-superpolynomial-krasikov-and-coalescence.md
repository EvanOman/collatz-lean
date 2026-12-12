# Wave 32B — Superpolynomial Krasikov–Lagarias Convergence (`1 - α*(k) ≪_A k^{-A}`), Basin-1 `N^{1 - ε}` Lower Bounds & Simultaneous Growing-Modulus Coalescence

## Summary

Wave 32B delivers **128 kernel-verified public theorems** in `Collatz/Wave32/SuperpolynomialKrasikovAndCoalescence.lean` (verified under `MemoryMax=12G` with `LEAN_NUM_THREADS=2`, exit status `0`, **zero** errors, **zero** warnings, **zero** `sorry` / `admit` / `native_decide` / custom `axiom`, strictly targeted imports with zero monolithic `import Mathlib`, and **128/128** public theorems audited via standalone EOF `#print axioms` as strictly a subset of `[propext, Classical.choice, Quot.sound]`), backed by exact algebraic and small-scale verification in `scripts/wave32_32b.py`.

Resolving the Krasikov–Lagarias (2003) asymptotic threshold question studied in Wave 23C (`lim_{k → ∞} α*(k) = 1` vs `< β < 1`), Wave 32B proves unconditionally:

1. **Lemma A1 (`joint_affine_sublinear_extra_precision`) — Joint Syracuse Mixing Beyond Word Length Retaining Exact Halving Clock:**
   Extending Wave 5's `TenthBlockBound` / `whiteLaplace_block_le` / `deepRowBound_exists` and Plancherel directly to the joint law `(S_N, β_w mod 3^{N + K})`, for every `B : ℕ` and `θ ∈ [0, 1)`, there exists `C > 0` such that for all `1 ≤ m ≤ N` and `K ≤ N^θ`,
   $$\sum_{s \ge 0} 2\,\mathrm{fineTV}_{N+K, m}\bigl(\mu_{N+K}^{N, s}\bigr) \le \frac{C}{m^B}.$$
2. **Lemma A2 (`grouped_transport_sup_bound`) — Arithmetic Smoothing Inequality:**
   For any finite family `Γ` of length-`d` positive words with `realBackOffset w ≤ F` and `wordWeight w ≤ Ω`, and any clock-indexed family `f_u : ZMod (3^q) → ℝ`,
   $$\left\|\sum_{w \in \Gamma} T_w f_{S(w)}\right\|_\infty \le \bigl(F + 3^q \Omega\bigr) \sum_{u \in S(\Gamma)} \langle |f_u| \rangle_q.$$
3. **Lemma A3 (`common_short_cylinder_minorant`) — Common Short-Cylinder Minorant:**
   For every `A : ℕ` and `θ ∈ [0, 1)`, there exist `D ≥ 1`, `C > 0`, and `h₀ ≥ 2` such that for all `h ≥ h₀` and `K ≤ (101 h²)^θ` (with `n = 101 h²`, `p = 101 h`), there exist nonnegative clock-indexed functions `g_s : ZMod (3^p) → ℝ`, vanishing on multiples of `3` and outside `9 n ≤ 5 s ≤ 3 n`, satisfying simultaneously for every `z ∈ ZMod (3^{n + K})`:
   $$g_s(z \bmod 3^p) \le 3^{n + K} 2^{-s}\,\#\bigl\{w \in \mathrm{wordShell}(n, s) : \mathrm{realBackOffset}(w) \le n^D \wedge \mathrm{backPoint}_{n+K}(w) = z\bigr\},$$
   and
   $$\sum_{s = 0}^{3n} \langle g_s \rangle_p \ge 1 - \frac{C}{n^A}.$$
4. **Theorem A (`krasikov_alphaStar_superpoly_gap`, `krasikov_alphaStar_two_sided_gap`, `krasikov_alphaStar_tendsto_one`, `krasikov_all_subunit_exponents`, `collatz_basin_one_superpoly_exponent`):**
   - **Superpolynomial convergence of `alphaStar k` to `1`:** for every real `A > 0`, there exist `C > 0` and `k₀ ≥ 2` such that for all `k ≥ k₀`,
     $$\frac{1}{32 \cdot 7^{k - 2}} \le 1 - \alpha^*(k) \le C\,k^{-A}.$$
   - **Exact limit:** `Filter.Tendsto alphaStar Filter.atTop (nhds 1)`, and every exponent `0 < α < 1` admits a finite-level Krasikov–Lagarias dual certificate `HasKrasikovDualCert k α`.
   - **Full sub-linear basin-1 exponent on frozen `Collatz.iter`:** for every `ε > 0`, there exists `c > 0` such that for every `N ≥ 1`,
     $$c\,N^{1 - \varepsilon} \le \#\bigl\{1 \le x \le N \mid \exists t,\ \mathrm{Collatz.iter}\ t\ x = 1\bigr\}.$$
5. **Theorem B (`simultaneous_growing_modulus_coalescence`) — Simultaneous Coalescence Across Growing Ternary Moduli `3^{⌊n^θ⌋}`:**
   For every `A : ℕ` and `θ ∈ (0, 1)`, there exist `C > 0` and `H₀ ≥ 2` such that uniformly in every integer interval `(L, L + H]` (`H ≥ H₀`, `L : ℕ`), setting `h = ⌊√(log₂ H / 1010)⌋`, `n = 101 h²`, and `K = ⌊n^θ⌋`, all but at most `C · H / (log H)^A` odd integers in `(L, L + H]` can be partitioned into pairwise disjoint groups of size `3^K`, each containing exactly one starting value in every residue class modulo `3^K` and all reaching the same positive odd endpoint `y` at the exact same frozen `Collatz.iter (s + n)` time with `9 n ≤ 5 s ≤ 3 n`.

---

## Proof Architecture

### 1. Backward Word Shells, Offsets, and Joint Clock-Residue Law (`WordShellsAndOffsets`)

To align Wave 4/5's backward Fourier analysis (`pairTotalsMean`, `whiteLaplace`) with Wave 22's exact backward Collatz identity (`iterGen_exact_backward_eq`), we define `backOffset w := syrOffset w.reverse`, `realBackOffset w := (backOffset w : ℝ) * (1 / 2)^w.sum`, and `backPoint q w ∈ ZMod (3^q)` satisfying:
- `backOffset (e :: w) = 3 * backOffset w + 2 ^ w.sum`
- `backOffset (u ++ v) = 2 ^ v.sum * backOffset u + 3 ^ u.length * backOffset v`
- `backPoint q (u ++ v) = backPoint q u + 3^u.length * 2^{-u.sum} * backPoint q v`
- `(2 : ZMod (3^q))^w.sum * backPoint q w = backOffset w`.

Exact rational Chernoff bounds (requiring no numerical `log₂ 3` approximations) control the halving-clock tails `shellProb N s := (1 / 2)^s * (wordShell N s).card`:
- `2^8 = 256 > 243 = 3^5` (`5 * s ≥ 8 * q ⇒ 2^s ≥ 3^q`),
- `16^32 < 15^15 * 17^17` (upper/lower moderate deviations at `17 q / 20`),
- `10^9 < 9^4 * 11^5` (`Pr(5 S_N < 9 N) ≤ (10/9) (10^9 / (9^4 · 11^5))^{N/5}`),
- `(5/4)^{-3} (5/3) = 64/75 < 1` (`Pr(S_N ≥ 3 N) ≤ (64/75)^N`),
- `(3/2)^{-4} · 3 = 16/27 < 1` (`Pr(S_N ≥ 4 q) ≤ (16/27)^q` for `N ≤ q`).

### 2. Lemma A1 — Joint Mixing Beyond Word Length (`LemmaA1JointMixing`)

Wave 6's `tao_prop_1_14_tv` marginalizes out the halving clock `S_N`. Here we introduce the clock-retaining orbit average `clockOrbitMean` and prove the exact Fourier-transform identity `fourierCoeff_jointLaw_eq_clockOrbitMean`:
$$\widehat{\mu_q^{N, s_0}}(\xi) = \mathrm{clockOrbitMean}\ q\ N\ \bigl(\mathbf{1}_{s = s_0}\,e_q(\xi \cdot)\bigr).$$
Factoring the squared clock-sum via `clockOrbitMean_pair_product`, bounding the truncated Laplace renewal sum directly via Wave 5's `TenthBlockBound` / `whiteLaplace_block_le` / `deepRowBound_exists`, and combining Plancherel on `ZMod (3^q)` with prefix collision energy (`backOffset_inj_on_shell` and `2^8 > 3^5`) yields `joint_affine_high_scale_mixing`, and telescoping scales from `m` up to `N + K` proves `joint_affine_sublinear_extra_precision` (Lemma A1).

### 3. Lemmas A2 & A3 — Arithmetic Smoothing & Iterative Block Refinement (`LemmaA2Transport`, `LemmaA3Minorant`)

- **Lemma A2 (`grouped_transport_sup_bound`):** For each fixed `x ∈ ZMod (3^{d + q})`, the active prefixes `w ∈ Γ` with `x ≡ backPoint d w (mod 3^d)` have distinct `backOffset w` values modulo `3^d`, hence are separated by `≥ 3^d`, and at most `⌊2^u F / 3^d⌋ + 1` words can land in a given `u`-shell. Multiplying by `wordWeight w = 3^d 2^{-u}` gives `∑_{w ∈ Γ_u(x)} 3^d 2^{-u} ≤ F + 3^q Ω`, yielding the pointwise sup-norm bound directly in terms of `∑_u ⟨|f_u|⟩_q`.
- **Lemma A3 (`common_short_cylinder_minorant`):** Setting `n = 101 h²`, `p = 101 h`, `J = 100 (h - 1)`, and `D = 2 A + 3`, we recursively construct prefix sets `stageSet h D j` of length `(100 + j) h` (`0 ≤ j ≤ J`) and stage densities `stageDensity h D j s`. Each block step `j → j + 1` applies Lemma A2 at depth `2 h` to bound the pointwise drop `stageDensity j - stageDensity (j + 1)` by a clock-only error `E_step j s` whose sum over `s ≤ 3 n` is bounded by Lemma A1 at `(2 h, h, 2 h)` plus the single-block clock tail. The final stage `j = J` applies Lemma A2 at depth `h² + K` with Lemma A1 at `(h² + K, h, h²)` (`K ≤ (h²)^{θ'}` for `θ' = (1 + θ)/2`). Telescoping `J` steps and clipping `g_s := max(0, stageDensity 0 s - E_tot s)` on `9 n ≤ 5 s ≤ 3 n` yields the common `mod 3^p` minorant with total mass `≥ 1 - C / n^A`.

### 4. Theorem A — Resolvent Construction, Telescoping Strictification & Basin-1 `N^{1 - ε}` (`TheoremAKrasikovSuperpoly`)

On `ZMod (3^k)` (`k = n + p + 1`, `p = 101 h`, `n = 101 h²`), we define the linear Syracuse resolvent
$$C_\alpha f(x) = \sum_{e \ge 1} 3^\alpha 2^{-e\alpha}\,\mathbf{1}_{(2^e x) \bmod 3 = 1}\,f\!\left(\frac{(2^e x \bmod 3^k) - 1}{3}\right).$$
- **Exact resolvent identity (`C_op_shift_identity`):** `(I - 2^{-α} U) C_α f = (3 / 2)^α M_lin f`.
- **Periodicity lift (`C_op_periodic`, `C_op_iterate_periodic`):** `C_α` raises `3^m`-periodicity to `3^{m + 1}`-periodicity, so `Q := ∑_{j = 1}^n C_α^j f` is `3^{p + n} = 3^{k - 1}`-periodic and vanishes on multiples of `3`, forcing Wave 23C's nonlinear minimum operator `dualMReal k Q` to coincide identically with `M_lin k Q` (`dualMReal_eq_M_lin`).
- **Multi-step minorization (`C_op_iterate_ge_wordSum`):** By induction on `m` using `wordAffine_cons_iff` and `Summable.sum_le_tsum`, `(C_α)^n f(x)` dominates the finite length-`n` word sum. Inserting Lemma A3 at `θ = 3/4`, `K = p = 101 h ≤ n^{3/4}` (`h ≥ 12`), and using `512 = 2^9 > 2 · 3^5 = 486` on `9 n ≤ 5 s`, we obtain for `δ = 1 - α = 21 C_m / n^{A + 1}`:
  $$C_\alpha^n f(x) \ge 2^{\delta n / 5}\bigl(1 - C_m / n^A\bigr) f(x), \qquad 2^{\delta n / 5}\bigl(1 - C_m / n^A\bigr) > 1.$$
- **Telescoping strictification without wraparound loss:** With `R := (3/2)^α M_lin (C_α^n f - f) ≥ 0` (strictly positive at an active witness `a₀ ∈ nonMult3Set k`) and `D = 2 · 3^{k - 1}`, setting
  $$Q'(x) := Q(x) + \sum_{i = 0}^{D - 1} \frac{D - 1 - i}{D}\,2^{-i\alpha}\,R(2^i x)$$
  gives `Q' ≥ Q` (so `dualMReal k Q' ≥ dualMReal k Q = M_lin k Q` by monotonicity) and the exact telescope
  $$T_k(\alpha) Q'(a) - Q'(a) \ge R(a) + 2^{-\alpha} \Delta(2a) - \Delta(a) = \frac{1}{D}\sum_{j = 0}^{D - 1} 2^{-j\alpha}\,R(2^j a) > 0$$
  for every `a ∈ nonMult3Set k` via `two_pow_surj_mod_pow isPrimRoot2Prime_three` (Wave 22).
- **Bridge to `alphaStar` and frozen `Collatz.iter`:** `krasikov_dual_cert_iff_transferOp` and `krasikov_dual_cert_iff_lt_alphaStar` (Wave 23C) give `α < alphaStar k` along `k_h = 101 h² + 101 h + 1`; monotonicity across `k_h ≤ k < k_{h+1} ≤ 4 n` yields `1 - alphaStar k ≤ C k^{-A}` for all `k ≥ k₀`, `alphaStar k → 1`, and via Wave 19F's `krasikov_lagarias_power_lower_bound_of_dual_cert` gives `c · N^{1 - ε} ≤ #{1 ≤ x ≤ N | ∃ t, Collatz.iter t x = 1}` for every `ε > 0`.

### 5. Theorem B — Simultaneous Growing-Modulus Coalescence (`TheoremBCoalescence`)

For `H ≥ H₀ = max(2, 2^{1010 h₀²})`, `h = ⌊√(log₂ H / 1010)⌋`, `n = 101 h²`, `K = ⌊n^θ⌋`, and each `(s, y)` with `9 n ≤ 5 s ≤ 3 n` and odd `y ∈ (ω_s L + n^D, ω_s (L + H)]`, Lemma A3 bounds every residue bucket `W_cell(s, y, r)` (`r ∈ ZMod (3^K)`) uniformly from below by `2^s 3^{-(n + K)} g_s(y mod 3^p)`. Taking `m(s, y) := min_r |W_cell(s, y, r)|` incurs zero rounding loss, and pairing the `t`-th word from each residue class (`0 ≤ t < m(s, y)`) yields `3^K`-element groups via `x = (2^s y - backOffset w) / 3^n`:
- `collatz_iter_of_wordShell_backward` (via `backOffset_eq_backSum` and Wave 22C's `iterGen_exact_backward_eq` + `iterGen_three_true_eq`) proves `Collatz.iter (s + n) x = y` directly on frozen `Collatz.iter`.
- `wordShell_backward_unique` proves exact backward determinism `(w₁, s₁, y₁) = (w₂, s₂, y₂)` at fixed odd depth `n`, guaranteeing global pairwise disjointness across all groups.
- `odd_interval_zmod_sum_ge` sums `g_s(y mod 3^p)` across full periods of length `3^p` of odd integers, proving the uncovered odd count in `(L, L + H]` is at most `C · H / (log H)^A` uniformly in `L`.

---

## Verification & Audit Record

- **Lean module:** `Collatz/Wave32/SuperpolynomialKrasikovAndCoalescence.lean` (7,279 lines)
- **Public theorems:** 128 (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` warnings, targeted imports only)
- **Timed single-module build (`MemoryMax=12G`, `LEAN_NUM_THREADS=2`):** exit status `0`, **2m 43.13s** wall time, **5.25 GiB** (`5,503,848 KiB`) peak RSS
- **Standalone EOF `#print axioms` audit:** **128 / 128** public theorems audited, **0** disallowed axioms (strictly `⊆ [propext, Classical.choice, Quot.sound]`)
- **Python verification script:** `scripts/wave32_32b.py` (exit status `0`; exact constants, resolvent & strictification identities for `k = 2, 3, 4`, 120 backward words, and 536 equal-clock `mod 3` coalescing groups in `[1, 20000]`).
