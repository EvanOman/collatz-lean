# Wave 10A — 2-adic conjugacy `Φ_d`, Bernstein inverse, Mahler basis, transfer operator

## 0. Verdict

- **The framework is now kernel-verified from scratch on `ℤ_[2]`** (159 theorems, standard axioms
  only): `Φ_d` is a bijective isometry conjugating `T_d` to the shift, with Bernstein's closed-form
  inverse, Haar-measure preservation, the scaling law `Φ_d⁻¹ = d·Φ_1⁻¹`, and exact equivalences
  with the frozen `Collatz.Conjecture`.
- **It does not separate `3n+1` from `3n−1` or `3n+5`.** The scaling law is a *barrier theorem*,
  not a handle: multiplication by `d` is an isometric conjugacy `T_1 ≅ T_d`, so every metric,
  topological, measure-theoretic or spectral property of `(ℤ_2, T_d)` is the same for all odd `d`.
  The transfer operators `L_d` are all the Bernoulli operator in the coordinate `Φ_d`; their
  polynomial spectrum `2^{k−1}(1+3^{−k})` does not depend on `d`.
- **What is left is exactly the classical cycle equation.** "Why does `Φ_1⁻¹` hit `−5`, `−17`,
  `19/5` but never `ℤ_{>2}`?" becomes `(2^S − 3^K) n = num(S,w)`, derived here through `Φ⁻¹`. The
  exact census to period 24 shows no structural asymmetry beyond the three solutions of
  `|2^S − 3^K| = 1` and one 1-in-139 coincidence (the `−17` cycle).
- **No progress on `Collatz.Conjecture` itself.** This wave delivers a verified reformulation, a
  precise no-separation barrier, and a short list of the only places `3n+1`-specific information
  can still enter.

## 1. Verification status

| Artifact | Check | Result |
|---|---|---|
| `Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean` | `lake env lean` | 0 errors, 0 warnings, ~9 s |
| | `sorry` / `admit` / `axiom` / `native_decide` | none |
| | `#print axioms` on all 159 theorems + 3 proof-carrying defs | all ⊆ `[propext, Classical.choice, Quot.sound]` |
| `scripts/wave10_10a.py` | default run (`--mahler 128 --op 24 --smax 24 --selfn 16`) | `ALL EXACT CHECKS PASSED`, about 1.5 min |
| `Collatz/Statement.lean` | SHA-256 | unchanged (`9932b904…c74f`) |

The Lean file imports `Collatz.Wave9.SimonsDeWegerAndCoupling` only to reuse the kernel-verified
floor `raw_floor_4563410944`.

Three levels of evidence are kept apart below: **[Lean]** kernel-verified, **[exact]** exact
integer/rational computation by the script, **[open]** not established.

## 2. Corrections to the brief

1. **The shift 2-cycle is `{−1/3, −2/3}`, not `{1/3, 2/3}`.** [Lean] `three_mul_Phi_one_one :
   3·Φ_1(1) = −1`, `three_mul_Phi_one_two : 3·Φ_1(2) = −2`.
2. **The cycle statement "∀ r ∈ ℚ ∩ ℤ_2, Φ_1⁻¹(r) ∈ ℕ_{>0} → Φ_1⁻¹(r) ∈ {1,2}" is false as
   written.** Pre-periodic rationals correspond to integers that merely reach a cycle: [Lean]
   `Psi_one_four : Φ_1⁻¹(−4/3) = 4`. The two correct forms are proved (§3.3): purely periodic `r`
   with conclusion `∈ {1,2}`, or all eventually periodic `r` with conclusion "reaches 1".
3. **The scaling law needs neither `d > 0` nor `3 ∤ d`.** It holds for every odd 2-adic integer
   `d`, and more generally `T_{ed}(e x) = e·T_d(x)` for odd `e, d`.
4. **Bernstein's series needs no case split.** Written over bit positions `k` with exponent
   `1 + #{1-bits below k}`, one convergent series covers finitely and infinitely many 1-bits.
5. **The transfer operator has no `1_{x ≡ 2 mod 3}` on `ℤ_2`.** Both preimages `2x` and
   `(2x−d)/3` always exist 2-adically ([Lean] `T_eq_iff`); the mod-3 condition is an integer
   phenomenon, which is itself a statement of where the difficulty lives.

## 3. Kernel-verified theorems [Lean]

Namespace `Collatz.Wave10.TwoAdic`. `bit x ∈ {0,1}` is the lowest digit, `shift` is `σ`,
`T d` is the 2-adic `3x+d` shortcut map, `Phi d` is `Φ_d`, `Psi d` is Bernstein's series.
Oddness of `d` is the hypothesis `bit d = 1`.

### 3.1 Conjugacy, isometry, inverse

| Theorem | Statement |
|---|---|
| `two_mul_T` | `2·T_d(x) = 3^{bit x}·x + (bit x)·d` |
| `Phi_eq`, `shift_Phi` | `Φ_d(x) = bit x + 2Φ_d(T_d x)`; `σ(Φ_d x) = Φ_d(T_d x)` |
| `two_pow_dvd_Phi_sub_iff` | `2^n ∣ Φ_d x − Φ_d y ↔ 2^n ∣ x − y` |
| `norm_Phi_sub`, `isometry_Phi` | `‖Φ_d x − Φ_d y‖ = ‖x − y‖` |
| `Psi_step` | `3^{bit y}·Ψ_d(y) + (bit y)·d = 2Ψ_d(σ y)` |
| `T_Psi`, `Phi_Psi`, `Psi_Phi` | `T_d∘Ψ_d = Ψ_d∘σ`; `Φ_d∘Ψ_d = id`; `Ψ_d∘Φ_d = id` |
| `PhiIsometryEquiv`, `PhiHomeomorph` | `Φ_d : ℤ_[2] ≃ᵢ ℤ_[2]` with inverse `Ψ_d` |
| `measurePreserving_Phi` | every finite translation-invariant Borel measure is `Φ_d`-invariant |
| `Phi_image_ball` | `Φ_d` maps each class mod `2^n` onto a class mod `2^n` |
| `Psi_unique` | `Ψ_d` is the only `F` with `F(2y) = 2F(y)`, `3F(1+2y) + d = 2F(y)` (no continuity assumed) |

### 3.2 Scaling law and rational points

| Theorem | Statement |
|---|---|
| `T_mul`, `Phi_mul` | `T_{ed}(e x) = e·T_d(x)`; `Φ_{ed}(e x) = Φ_d(x)` for odd `e, d` |
| `Phi_scaling`, `Psi_scaling` | `Φ_d(d x) = Φ_1(x)`; **`Φ_d⁻¹ = d·Φ_1⁻¹`** |
| `T_neg`, `Phi_neg` | `T_{−d}(−x) = −T_d(x)`; `Φ_{−d}(−x) = Φ_d(x)` |
| `Psi_natCast` | `3^K·Ψ_d(w) = −d·num(S,w)` for `w < 2^S` (Bernstein's finite sum) |
| `Psi_affine` | `Ψ_d(w + 2^S y) = Ψ_d(w) + (2^S/3^K)·Ψ_d(y)` (self-affinity on cylinders) |
| `Psi_periodic` | `r = w + 2^S r ⟹ (2^S − 3^K)·Ψ_d(r) = d·num(S,w)` |
| `periodic_iff` | `σ^S r = r ↔ ∃ w < 2^S, (2^S − 1) r = −w` |
| `Psi_rational_of_eventually_periodic` | `Ψ_d` maps eventually periodic points to rationals |
| `Tz_periodic_iff` | integer `m` is `S`-periodic for `3n+d` ⟺ `m = d·Φ_1⁻¹(r)` for some `σ^S r = r` |
| `Tz_periodic_iff_cycle_equation` | … ⟺ `∃ w < 2^S, (2^S − 3^K) m = d·num(S,w)` |

`num(S,w) = Σ_j 3^{K−1−j} 2^{a_j}` is defined by recursion on the bits of `w`; `K = popc S w`.

### 3.3 Equivalences with the frozen statement

`NoNontrivialCycles := ∀ n k, 0 < n → 0 < k → Collatz.iter k n = n → n ∈ {1, 2, 4}`.

| Theorem | Statement |
|---|---|
| `conjecture_iff_shift_orbit` | `Collatz.Conjecture ↔ ∀ n > 0, ∃ k, σ^k(Φ_1 n) ∈ {Φ_1 1, Φ_1 2}` |
| `conjecture_iff_eventually_periodic_and_no_cycles` | `Collatz.Conjecture ↔ (every Φ_1(n) eventually periodic) ∧ NoNontrivialCycles` |
| `noNontrivialCycles_iff_periodic_points` | `↔ ∀ r, σ^S r = r (S > 0) → Φ_1⁻¹(r) = n ∈ ℕ_{>0} → n ∈ {1,2}` |
| `noNontrivialCycles_iff_rational_points` | `↔` every positive-integer value of `Φ_1⁻¹` at an eventually periodic point reaches 1 |
| `noNontrivialCycles_iff_cycle_equation` | `↔ ∀ S > 0, w < 2^S, n > 0, (2^S − 3^K) n = num(S,w) → n ∈ {1,2}` |

### 3.4 Sign, denominator, witnesses

| Theorem | Statement |
|---|---|
| `sign_dichotomy` | at `r = w/(1−2^S)`, `w ≠ 0`, if `Φ_1⁻¹(r) = m/q` (`q > 0`) then `(2^S − 3^K) m = q·num`, `m > 0 ↔ 3^K < 2^S`, `m < 0 ↔ 2^S < 3^K` |
| `positive_integer_point_rigidity` | a positive integer value `n` at a periodic point is `1`, `2`, or else its whole orbit is `≥ 4563410944`, `3^K < 2^S`, and `(2^S − 3^K) ∣ num` |
| `integer_point_of_unit_denominator` | `2^S − 3^K = ±1 ⟹ Φ_1⁻¹(r) = ±num` for every word |
| `Psi_one_neg_one`, `Psi_one_neg_five`, `Psi_one_neg_seventeen` | `Φ_1⁻¹(−1) = −1`, `Φ_1⁻¹(−3/7) = −5`, `Φ_1⁻¹(−239/2047) = −17` |
| `Psi_one_nineteen_fifths` | `Φ_1⁻¹(−7/31) = 19/5` (the `3n+5` cycle through 19) |

### 3.5 Regularity and Mahler coefficients

| Theorem | Statement |
|---|---|
| `Psi_not_differentiable` | for every `y₀`, slope `c`, `n`: some `y` with `‖y−y₀‖ ≤ 2^{−n}` has linearisation error `> ‖y−y₀‖/8` |
| `Psi_nowhere_differentiable`, `Phi_nowhere_differentiable` | neither map is differentiable at any point of `ℤ_2` |
| `two_pow_dvd_fwdDiff_iter_of_lipschitz` | any 1-Lipschitz `f : ℤ_2 → ℤ_2` has `2^m ∣ (Δ^k f)(x)` for `k ≥ 2^m` |
| `two_pow_dvd_mahler_Phi`, `…_Psi` | `v₂(a_k) ≥ ⌊log₂ k⌋` for the Mahler coefficients of `Φ_d`, `Φ_d⁻¹` |
| `hasSum_mahler_Phi` | `Φ_d = Σ_k a_k·binom(x,k)` in `C(ℤ_2, ℤ_2)` |

So `Φ_d` is exactly Lipschitz-1, nowhere differentiable; the obstruction is the single number
`Ψ_d(1) − 2Ψ_d(2) + Ψ_d(3) = 4d/9` (`Psi_second_difference`), transported to every cylinder by
`Psi_unroll`.

### 3.6 Transfer operator

`transfer d f x = (f(2x) + f((2x−d)/3))/2`, `bernoulli g y = (g(2y) + g(1+2y))/2`.

| Theorem | Statement |
|---|---|
| `T_eq_iff` | `T_d z = x ↔ z = 2x ∨ z = (2x−d)/3` (exactly two-to-one) |
| `transfer_comp_T` | `L_d(f ∘ T_d) = f` |
| `transfer_conj` | **`L_d(g ∘ Φ_d) = (L_σ g) ∘ Φ_d`** for every odd `d` |
| `transfer_dilation` | `L_{ed} f (e x) = L_d (f(e·)) (x)` |
| `transfer_const`, `transfer_linear_eigen` | `L_d 1 = 1`; `L_d(2x − d) = (4/3)(2x − d)` |

## 4. Exact computations [exact]

All from `scripts/wave10_10a.py` (integers and `Fraction` only).

**Mahler valuations, `k ≤ 128`.** Writing `e_k = v₂(a_k) − ⌊log₂ k⌋`:

| | `v₂(a_1)` | zero coefficients | `min e_k` (`k ≥ 2`) | `max e_k` | `#{k : e_k = 1}` |
|---|---|---|---|---|---|
| `Φ_1` | 0 | `a_0, a_2` | 1 | 12 | 36 |
| `Φ_{−1}` | 0 | `a_0, a_2` | 1 | 8 | 43 |
| `Φ_5` | 0 | `a_0, a_2` | 1 | 7 | 37 |
| `Φ_1⁻¹` | 0 | `a_0, a_2` | 1 | 11 | 6 |

- All four satisfy Anashin's isometry criterion (`v₂(a_1) = 0`, `e_k ≥ 1` for `k ≥ 2`), one more
  than the Lean bound `e_k ≥ 0`. The `+1` is not formalized.
- `min e_k = 1` in every dyadic block, so `k·|a_k| ↛ 0`: consistent with non-differentiability.
- `Φ_1⁻¹` is more rigid than `Φ_1`: `e_k = 1` exactly at `k = 3·2^m`, and `e_k = 2` only at
  `k = 2^m·u` with odd part `u ∈ {1, 5, 13, 25, 49, 97, 193, 385}` (both checked to `k = 400`
  with `--mahler 400`). Empirical only; and since `Φ_d⁻¹ = d·Φ_1⁻¹` it is the same for every `d`.
- `Φ_1`, `Φ_{−1}`, `Φ_5` show the same qualitative profile. No separation.

**Transfer operator in the Mahler basis, degree `≤ 24`.**

- The matrix of `L_d` is upper triangular with diagonal `λ_k = 2^{k−1}(1 + 3^{−k})` and
  characteristic polynomial `∏(x − λ_k)`, identical for `d = 1, −1, 5`.
- 2-adic slopes `v₂(λ_k)`: `0, 2, 2, 4, 4, 6, 6, …`; real `|λ_k| → ∞`.
- `L_1 D = D L_d` holds exactly for the dilation `(Df)(x) = f(dx)`, `d = −1, 5`; eigenpolynomials
  satisfy `P_k^{(d)}(x) = d^k P_k^{(1)}(x/d)`; the formal invariant functional satisfies
  `ℓ_d(x^k) = d^k ℓ_1(x^k)` (`ℓ_1`: `1, 1/2, 1/22, −8/935, …`). The sign of `d` appears only as
  a sign on odd moments.
- `v₂(ℓ_d(binom(x,k)))` drifts to `−∞` slowly, so `ℓ_d` is not a bounded 2-adic measure.

**Koopman cycle counter.** For `U_{d,n}` = "interpolate `f∘T_d` on `{0..n}`" on polynomials of
degree `≤ n`, `dim ker(U_{d,n} − I)` equals the number of `T_d`-cycles inside `[0,n]` in all 21
tested cases (`n ≤ 199`): always 2 for `d = 1`; 2→3→4 for `d = −1` as `n` passes 10 and 136;
up to 5 for `d = 5`. The lower bound is a proof (cycle sums are invariant functionals); equality
is pinned by rank modulo `2^61 − 1`. This does see `d`, but only because it counts cycles by
construction.

**Census of `Φ_1⁻¹` at all periodic points, `S ≤ 24`** (33.5M words).

- Positive integer values: **only `1` and `2`**.
- Negative integer values: `−1`; `−5, −7, −10`; the eleven points of the `−17` cycle.
- Denominators `q ≤ 31` reproduce the known cycles of `3n ± q` (e.g. `q = 5`: `1, 19, 23, …`;
  `q = 7`: `5, 10, 11, 20`; `q = 11` negative side: `−19, −23, −29, −38`).
- Crude count "words with `|Φ_1⁻¹| ≥ 1`, each integer with probability `1/|2^S − 3^K|`,
  `|2^S − 3^K| ≠ 1`", per cycle, summed to `S = 24`: **2.28 expected on the positive side
  (0 observed), 1.21 on the negative side (1 observed)**.

That last line is the honest answer to the brief's central question. On this heuristic the
positive side is not disfavoured at all. The observed asymmetry is: `3 − 2 = 1` and `9 − 8 = 1`
give `−1` and `{−5,−7,−10}` for free, `4 − 3 = 1` gives `{1,2}` for free, and one sporadic
coincidence `139 ∣ 2363` happened on the negative side. Nothing in the 2-adic structure explains
why the positive side has no sporadic coincidence.

**`Φ_d` iterated as a self-map, mod `2^n`, `n ≤ 16`** (the Bernstein–Lagarias 1996 object).

| `d` | fixed classes at `n = 16` | cycles at `n = 16` | max cycle length |
|---|---|---|---|
| 1 | 182 (growing) | 2523 | `2^{n−4}` |
| −1 | 2 (constant) | 1716 | `2^{n−5}` |
| 5 | 8 (constant from `n = 4`) | 1347 | `2^{n−5}` |
| 7 | 2 (constant) | 30 `= 2n − 2` | `2^{n−2}` |

Since `Φ_d = Φ_1 ∘ (x ↦ x/d)`, this is the one invariant here that the scaling law does not
flatten. It is known, and no link to cycles of `T_d` is known.

## 5. What the 2-adic angle unlocks, and where it stops

**Unlocked.**

- One function for all offsets: cycles of every `3n+d` are the points where `Φ_1⁻¹`, evaluated on
  `{−w/(2^S−1)}`, lands in `(1/d)ℤ` ([Lean] `Tz_periodic_iff`).
- A clean split of the conjecture into "`Φ_1(ℕ_{>0}) ⊆ ℚ`" (no divergence) and "denominator-1
  positive periodic values are `1, 2`" (no cycles) ([Lean]
  `conjecture_iff_eventually_periodic_and_no_cycles`).
- A geometric reading of the sign: by `Psi_affine`, `Φ_1⁻¹(r_w)` is the fixed point of the affine
  map `x ↦ Ψ(w) + (2^S/3^K)x` with `Ψ(w) < 0`. Positive cycles are fixed points of the branches
  that are *expanding* over ℝ, negative cycles of the *contracting* ones. Every branch is a
  2-adic contraction; the real/2-adic mismatch is the whole asymmetry between the two sides.

**Barriers.**

1. **Scaling barrier [Lean].** `T_mul`, `Phi_mul`, `transfer_conj`, `transfer_dilation`,
   `measurePreserving_Phi`: `(ℤ_2, T_d, Haar)` is the Bernoulli shift for every odd `d`. A proof
   that uses only this structure proves the false statement for `d = −1` and `d = 5`; the Lean
   witnesses `−5`, `−17`, `19/5` are the countermodels.
2. **Regularity barrier [Lean].** `Φ_1` is nowhere differentiable and `Ψ_d` is pinned down by two
   functional equations with no room for analytic continuation, so p-adic analytic tools
   (Strassmann, Newton polygons of a power series, Skolem–Chabauty) have nothing to act on. The
   Mahler expansion exists but decays only at the Lipschitz rate.
3. **Lattice barrier.** After 1 and 2, the only `3n+1`-specific data are the lattice `ℤ ⊂ ℤ_2`
   and the Archimedean order, i.e. `(2^S − 3^K) n = num(S,w)` with `n > 0`. That is the equation
   Waves 4–9 already attack with circuits, Simons–de Weger and Padé bounds. This wave adds no
   new inequality to it.
4. **Divergence [open].** `Φ_1(ℚ ∩ ℤ_2) ⊆ ℚ` is Lagarias's Periodicity Conjecture. Nothing here
   bears on it.

## 6. Wave 11 attacks, in order of expected value

1. **Residues of the cycle numerator modulo primes of `2^S − 3^K`.** By `Psi_natCast`,
   `num(S,w) = −3^K·Φ_1⁻¹(w)`: an integer cycle exists iff `Φ_1⁻¹` at the *natural number* `w` is
   divisible by `2^S − 3^K` in `ℤ[1/3]`. For each prime `p ∣ 2^S − 3^K` this is a vanishing
   weighted sum in `⟨2,3⟩ ⊂ (ℤ/p)^×`. Concrete task: exact census of `num mod p` over rotation
   classes for all `(S,K)` with `S ≤ 40` near `K/S ≈ log 2/log 3`, to test whether the residue is
   equidistributed (then only the count heuristic remains) or biased away from 0 on the positive
   side (then there is something to prove). This is the cheapest experiment that could show a
   real asymmetry.
2. **Prove the kernel of the Koopman counter.** Show `ker(U_{d,n}ᵀ − I)` is spanned by cycle
   sums for all `n`. That would make `NoNontrivialCycles ⟺ rank(U_{1,n} − I) = n − 1 ∀ n`, a
   statement about explicit integer matrices. It is a restatement, but it is the only
   operator-theoretic quantity found here that distinguishes `d`, and a determinant identity for
   the relevant minor would be new.
3. **Self-iteration of `Φ_1`.** Formalize the Bernstein–Lagarias order theorem
   (`ord Φ_{1,n} = 2^{n−4}`) and the fixed-class counts, then test whether the `Φ_1`-orbit of a
   `T_1`-periodic rational carries any constraint. Low prior, but it is the only non-equivariant
   2-adic invariant on the table.
4. **Mahler rigidity of `Φ_1⁻¹`.** Prove `e_k = 1 ⟺ k = 3·2^m` and the second-layer pattern.
   Provable-looking and new as far as this campaign goes, but it is `d`-independent, so it
   cannot by itself touch the conjecture.

Recommendation: do 1 as a short computational probe before committing proof effort to 2 or 3.
If 1 shows equidistribution, the 2-adic line should be closed and the campaign should return to
lattice/Archimedean methods.

## 7. Not done

- The classical fact "rational with odd denominator ⟺ eventually periodic digits" is not
  formalized; theorems are stated with the periodicity hypothesis, and `periodic_iff` gives the
  explicit rational form for purely periodic points only.
- Anashin's `+1` in the Mahler bound, the general-`k` eigenvalue statement for `L_d`, and the
  Koopman kernel equality are computational only.
- Haar measure is handled as "any finite translation-invariant Borel measure"; Mathlib at this
  version has no packaged measurable structure on `ℤ_[p]`, so the Borel σ-algebra is a local
  instance inside the file.
