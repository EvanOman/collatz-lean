# Wave 35B — Stopping-Time-Free Arithmetic Operators, Electrical-Network Poincaré Equivalence, `{0,1}`-Polynomial Cycle Rigidity & Weighted / Entropy Barriers

## Summary

Wave 35B kernel-checks, in the single module `Collatz/Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean`, three families of exact reformulations of `Collatz.Conjecture` together with the barriers that bound their reach. The module is anchored to the frozen `Collatz.iter` / `Collatz.Conjecture` (`Collatz/Statement.lean`) and reuses the shortcut-map shell counting of `Collatz/Wave31/DivergentSummabilityAndAffineDefects.lean`. It has zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings, and targeted imports only.

**`Collatz.Conjecture` remains open.** Every equivalence below is a reformulation and carries no new leverage by itself; every unconditional statement is either a negative barrier or holds verbatim for the control maps `3n - 1`, `3n + 5`, `5n + 1`, all of which have nontrivial cycles. The Red-Team section records exactly which routes these theorems close.

Notation: `T(n) = n / 2` (even), `(3n + 1) / 2` (odd); `a(n) = 1/2` (even), `3/2` (odd); `(B f)(n) = f(n) - a(n) f(T n)` (`divOp`); `genT a s` is the generalized shortcut `n ↦ n / 2` (even), `a (n / 2) + s` (odd), so `3n + 1 ↔ (3, 2)`, `3n - 1 ↔ (3, 1)`, `3n + 5 ↔ (3, 4)`, `5n + 1 ↔ (5, 3)`.

| Item | Value |
|---|---|
| Lean module | `Collatz/Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean` |
| Lines | 2335 |
| Public theorems | 32 (plus 70 private lemmas) |
| Axioms | every public theorem `⊆ [propext, Classical.choice, Quot.sound]` |
| Single-file check | `ELAPSED=1:18.01`, `MAX_RSS_KB=7249900` (`LEAN_NUM_THREADS=2`, 12 GiB cap) |
| Script | `scripts/wave35_35b.py` — exit code 0, 326382 exact checks |

---

## Pillar 1 — Stopping-Time-Free Arithmetic Operators

No stopping time, basin indicator, or conjectural weight appears in any definition: the operators are built only from the residue subsampling `n ↦ 2r`, `n ↦ 2r - 1`, `n ↦ 3r - 1`.

### Main Theorems
- `divergent_zero_mode_spec`: the explicit function `zeroMode m = (1/m) ∏_{T^j m odd} 3 T^j m / (3 T^j m + 1)` on positive `m` with unbounded orbit, and `0` elsewhere, is square-summable, satisfies `0 ≤ zeroMode m ≤ 1/m`, solves both kernel equations `2 f(2r) = f(r)` and `2 f(2r - 1) = 3 f(3r - 1)` for all `r ≥ 1`, and is strictly positive at every `n > 0` whose orbit is unbounded. The convergence of the product is exactly the divergent-orbit reciprocal summability of Wave 31B.
- **`div_operator_injective_iff_all_orbits_bounded`**: the two kernel equations have only the zero solution among `f` with `∑ f(n)² < ∞` **iff** every `Collatz.iter` orbit of a positive integer is bounded. The bounded direction combines the iterated relation `f(n) = (∏ a) f(T^k n)` on an eventually periodic orbit with `3^K ≠ 2^P`.
- **`conserved_current_injective_iff_no_nontrivial_cycles`**: the grounded conserved-current equation `j(m) = j(2m) + [m ≡ 2 (mod 3)] j((2m - 1) / 3)` with `j(0) = j(1) = 0` has only the zero solution among `j` with `∑ |j(n)| < ∞` **iff** every `Collatz.iter` cycle is `{1, 2, 4}`. The proof is mass conservation (`∑|j(m)| = ∑|j(2m)| + ∑|j(odd)|`) forcing `|j|` to be an invariant finite measure, which must sit on periodic points.
- `conjecture_iff_bounded_and_no_nontrivial_cycles` and **`combined_arithmetic_operators_iff_conjecture`**: `Collatz.Conjecture` **iff** both kernels are trivial.
- **`div_operator_no_uniform_spectral_gap`**: unconditionally, for every `ε > 0` there is a nonzero `f ∈ ℓ²` with `‖B f‖² ≤ ε ‖f‖²`. Witness: the first-hit ancestor-tree function `treeFn z` of the target `z = 2 · 3^k - 1`, which satisfies `B(treeFn z) = 0` off `z`, `|B(treeFn z)(z)| ≤ 1/z`, and has value `(3/2)^k / z` at the Mersenne ancestor `2^(k+1) - 1` (chain `T^i(2^(k+1) - 1) = 3^i 2^(k+1-i) - 1`), giving ratio `≤ (4/9)^k`.

### Exact moments (script, section G)
With `v = ((2^-n)_{n ≥ 1}, (2^-n)_{n ≥ 2})` and the block form `G = B*B ⊕ J*J`:

| Quantity | Exact value |
|---|---|
| `m_0 = ‖v‖²` | `1/3 + 1/12 = 5/12` |
| `⟨v, B*B v⟩`, `3n + 1` | `11/372` |
| `⟨v, B*B v⟩`, `3n - 1` | `185/2604` |
| `⟨v, B*B v⟩`, `5n + 1` | `205901/3637788` |
| `⟨v, B*B v⟩`, `3n + 5` | `1937/10416` |
| `‖J h‖²`, `3n + 1` | `1875811097/240279621120` |
| `m_1 = ⟨v, G v⟩`, `3n + 1` | `8980853657/240279621120` |

The values are closed-form geometric sums, cross-checked against exact partial sums with an explicit rational tail bound. They are pairwise distinct across the four maps, so the first moment is already sensitive to the affine constant.

---

## Pillar 2 — Electrical-Network Poincaré Inequality

`dirichletEnergy V f = ∑'_{n > 1} n (f(n) - f(V n))²`.

### Main Theorems
- `simple_shortcut_path_reciprocal_sum_le` and `shell_constant_lt_134`: along any finite injective shortcut path `x₀, T x₀, …, T^{r-1} x₀` (`x₀ > 0`), `∑ 1/y ≤ 4 + 4ρ/(1 - ρ)` with `ρ = (1 + √3)/(2√2)`, and this constant is `< 134`. The count is a finite-path version of the Wave 31B dyadic shell argument: a shell `[2^i, 2^(i+1))` holds at most `i + 1` terminal positions plus a parity-window count `≤ 2((1 + √3)/√2)^(i+1)`. (The script brackets the constant exactly in `(114, 400/3)`.)
- **`electrical_poincare_forward_134`**: `Collatz.Conjecture` implies `f(n)² ≤ 134 · E_T(f)` for every `f` with `f(1) = 0` and summable energy terms, for all `n ≥ 1` (weighted Cauchy–Schwarz along the injective path from `n` to `1`).
- **`electrical_poincare_iff_conjecture`**: `Collatz.Conjecture` **iff** there is a constant `C` with `f(n)² ≤ C · E_T(f)` for all bounded grounded `f` of summable energy. The reverse direction uses `counterexample_indicator_zero_energy`: for a starting value that never reaches `1`, the indicator of "does not reach `1`" is grounded, `{0,1}`-valued, has zero energy, and has infinite support.
- `hardy_trap_of_halving` and **`finitely_supported_hardy_trap_unconditional`**: for any map `V` with `V(2m) = m` and `n ≤ 2 V(n)`, every finitely supported `f` has summable energy and `f(n)² ≤ E_V(f) / n` for all `n ≥ 1` (telescoping along the doubling ray `n, 2n, 4n, …`). This holds unconditionally and identically for `T`, `Tminus` (`3n - 1`), `Tquint` (`5n + 1`), and `Tplus5` (`3n + 5`).

### Control (script, section H)
For `3n - 1`, the indicator of the basin of the cycle `{5, 7, 10}` is grounded, bounded, has zero energy (checked on `n ≤ 20000`) and infinite support, so the Poincaré inequality fails for `3n - 1` even though the finitely supported Hardy trap holds there. The equivalence is therefore map-specific; the Hardy trap is not.

---

## Pillar 3 — `{0,1}`-Polynomial Cycle Rigidity

For a finite set `C`, `cycE R C = ∑_{2m ∈ C} X^m` and `cycO R C = ∑_{2m+1 ∈ C} X^m` over a commutative ring `R`.

### Main Theorems
- `gen_cycle_divided_poly_eq`: if `C.image (genT a s) = C` then `E(X²) - E(X) = X^s O(X^a) - X O(X²)`.
- **`shortcut_cycle_divided_poly_eq`**: the `3n + 1` case `E(X²) - E(X) = X² O(X³) - X O(X²)` for every `T`-invariant finite set.
- Controls, all over an arbitrary commutative ring:
  - `control_3n_minus_1_cycle_poly_eq`: `{5, 7, 10}` and the 11-element cycle through `17`, right side `X · O(X³) - X · O(X²)`.
  - `control_3n_plus_5_cycle187_poly_eq`: the 27-element cycle through `187`, right side `X⁴ O(X³) - X O(X²)`.
  - `control_5n_plus_1_cycles_poly_eq`: the 7-element cycles through `13` and `17`, right side `X³ O(X⁵) - X O(X²)`.
- **`finite_poly_solution_is_cycle_combination`**: conversely, over **any commutative ring** (in particular any field), if `E(0) = 0` and `(E, O)` solves the `3n + 1` equation, then the support of `G = E(X²) + X O(X²)` consists of positive integers, is mapped onto itself by `T`, `T` is injective on it, and the coefficient of `G` is constant along `T`. So every polynomial solution is a linear combination of cycle indicators.
- `mod_two_solution_lifts_to_binary`: every solution over `ZMod 2` is `(cycE, cycO)` of a genuine `T`-invariant set of positive integers and therefore solves the equation over every commutative ring. Reduction mod 2 loses nothing — and gains nothing.
- **`false_frobenius_f2_no_nonconstant_poly`**: over `(ZMod 2)[X]`, `u² + u = X² O³ + X O²` forces `O.natDegree = 0` (derivative argument in characteristic 2).
- `frobenius_cube_fails_f2`: `(X² + X³)(X³) ≠ (X² + X³)³` in `(ZMod 2)[X]`, so the replacement `O(X³) ↦ O(X)³` used to reach the previous equation is invalid; the result says nothing about the true cycle equation.
- **`spurious_binary_cyclotomic_witness_14`**: for `S = {4, 5, 11, 20, 29, 41, 46, 53, 65, 68, 70, 71, 77, 152}`: `|S| = 14`, `T` is injective on `S`, `S ∩ T(S) = ∅`, every element exceeds `3`, and `(X³ - 1)³ ∣ ∑_{n ∈ S} X^n - ∑_{n ∈ S} X^{T n}` in `ℤ[X]`, certified by an explicit 70-term quotient and `ring`.

### Exact data (script, sections B, C, I, J)
- The divided identity holds for 13 cycles across the four maps and fails after deleting an element or switching the map.
- Brute force over all supports in `[1, 16]`: the `{0,1}` solutions over `𝔽₂` and over `ℤ` are exactly the unions of cycles. Exact null spaces on `[1, 48]` over `ℚ, 𝔽₂, 𝔽₃, 𝔽₅, 𝔽₇` have dimension equal to the number of cycles.
- False-replacement error `O(X^q) - O(X)^q` over `𝔽₂` has `0, 2, 34, 262, 6, 6` nonzero coefficients on the cycles `3n+1: 1`, `3n-1: 5`, `3n-1: 17`, `3n+5: 187`, `5n+1: 13`, `5n+1: 17`, while the genuine residual is `0` in every case.
- Witness: `T(S) = {2, 8, 10, 17, 23, 34, 35, 44, 62, 76, 80, 98, 107, 116}`; the nine moment identities `∑_{n ≡ r (3)} n^j` (`r, j ∈ {0,1,2}`) match; the quotient has 70 nonzero terms, degree 143, maximum absolute coefficient 160; `(X³ - 1)⁴` does **not** divide the residual.

---

## Pillar 3.5 — Weighted `ℓ²(n^α)` and Entropy Barriers

### Main Theorems
- **`subcritical_weighted_l2_no_gap`**: for every real `α ≤ 1` and `ε > 0` there is `g` with `∑ n^α g(n)² < ∞`, positive weighted norm, and `∑ n^α (B g)(n)² ≤ ε ∑ n^α g(n)²`. For `α < 1` the witness is again a Mersenne-target tree function; at the critical `α = 1` it is the truncated harmonic function `harmFn N` (`1/n` for `1 ≤ n ≤ N`), whose weighted defect is `≤ 4` while its weighted norm is the harmonic number `H_N → ∞`.
- `entropy_deficit_cesaro_floor`: abstract real-analysis lemma — if `H(n) ≤ n ℓ`, `L - (H(n+1) - H(n)) ≤ c τ(n)` with `c > 0`, and `τ` is antitone, then `τ(n) ≥ (L - ℓ)/c` for all `n`.
- `quintic_entropy_floor_constant` and `quintic_syracuse_entropy_floor_of_entropy_inequalities`: specialization to `L = log 5`, `ℓ = log 4`, `c = 5 log 5 / 8`, giving the floor `τ(n) ≥ 8 log(5/4) / (5 log 5) > 0` (the script brackets the constant exactly in `(221/1000, 222/1000)`).

**Scope caveat.** The entropy floor is **conditional**: the entropy growth bound and the per-step deficit inequality are hypotheses of the theorem. The quintic Syracuse random walk, its total-variation distance, and the derivation of those two inequalities are *not* formalized in this wave. Only the Cesàro core and the constant are kernel-checked.

---

## Epistemic Status

- **LEAN_CHECKED (unconditional):** `divergent_zero_mode_spec`, `div_operator_injective_iff_all_orbits_bounded`, `conserved_current_injective_iff_no_nontrivial_cycles`, `conjecture_iff_bounded_and_no_nontrivial_cycles`, `combined_arithmetic_operators_iff_conjecture`, `div_operator_no_uniform_spectral_gap`, `simple_shortcut_path_reciprocal_sum_le`, `shell_constant_lt_134`, `electrical_poincare_iff_conjecture`, `hardy_trap_of_halving`, `finitely_supported_hardy_trap_unconditional`, `gen_cycle_divided_poly_eq`, `shortcut_cycle_divided_poly_eq`, the three `control_*` theorems, `finite_poly_solution_is_cycle_combination`, `mod_two_solution_lifts_to_binary`, `false_frobenius_f2_no_nonconstant_poly`, `frobenius_cube_fails_f2`, `spurious_binary_cyclotomic_witness_14`, `subcritical_weighted_l2_no_gap`, `entropy_deficit_cesaro_floor`, `quintic_entropy_floor_constant`, and the definitional bridges `T_eq_shortcut`, `T_eq_genT`, `Tminus_eq_genT`, `Tquint_eq_genT`, `Tplus5_eq_genT`.
- **LEAN_CHECKED (conditional):** `electrical_poincare_forward_134` (hypothesis `Collatz.Conjecture`); `counterexample_indicator_zero_energy` (hypothesis: a positive integer that never reaches `1`); `quintic_syracuse_entropy_floor_of_entropy_inequalities` (hypotheses: the two entropy inequalities and antitonicity).
- **COMPUTATIONAL_EVIDENCE (exact arithmetic, `scripts/wave35_35b.py`):** the moment table above, the cycle-identity and rigidity brute forces, the false-Frobenius error counts, the witness sharpness, the shell-constant bracket, the largest observed simple-path reciprocal sum for `x₀ ≤ 3000` (`≈ 2.936`, at `x₀ = 1986`), and the `3n - 1` zero-energy control.

---

## Red-Team / Elimination Filter

| Route | Verdict | Kernel-checked reason |
|---|---|---|
| Prove `ker B = {0}` by a coercive lower bound `‖B f‖ ≥ c ‖f‖` on `ℓ²` | **Dead** | `div_operator_no_uniform_spectral_gap`: the infimum is `0` unconditionally. |
| Rescue coercivity with a power weight `n^α`, `α ≤ 1` | **Dead** | `subcritical_weighted_l2_no_gap`, including the critical weight `α = 1`. |
| Treat `ker B = {0}` / `ker J = {0}` as progress | **Circular** | The two equivalences restate "all orbits bounded" and "no nontrivial cycles"; `ker J ≠ {0}` for `3n - 1`, `3n + 5`, `5n + 1` (cycle indicators, script section D). |
| Prove the Poincaré inequality on finitely supported or compactly truncated test functions and pass to a limit | **Dead** | `finitely_supported_hardy_trap_unconditional`: the finitely supported inequality holds for all four maps, including those where the full inequality fails. |
| Use the constant `134` as an unconditional bound | **Conditional only** | `electrical_poincare_forward_134` assumes `Collatz.Conjecture`; `electrical_poincare_iff_conjecture` shows any constant is equivalent to it. |
| Exclude cycles from the polynomial identity over a cleverly chosen ring or field | **Circular** | `finite_poly_solution_is_cycle_combination`: over every commutative ring the solutions are exactly cycle combinations. |
| Reduce the cycle equation mod 2 and apply Frobenius to `O(X³)` | **Dead** | `frobenius_cube_fails_f2`; the Frobenius-replaced equation is rigid (`false_frobenius_f2_no_nonconstant_poly`) but is a different equation, and the replacement error is nonzero on every nontrivial control cycle. |
| Fixed cyclotomic evaluation / bounded-order derivative conditions at roots of unity | **Dead (as a standalone exclusion)** | `spurious_binary_cyclotomic_witness_14`: a binary, injective, disjoint, non-cycle support passes all order-`< 3` conditions at the cube roots of unity. |
| Root conditions whose modulus or order grows with the unknown polynomial | **Alive** | Not addressed; the 14-element witness fails at order `4` (script section J). |
| Finite Hankel / moment positivity of `G = B*B ⊕ J*J` | **Alive but unproven leverage** | Moments are exactly computable (`m_0`, `m_1` above) and map-sensitive; no finite truncation is shown to decide the kernel. |
| `5n + 1` entropy floor | **Conditional** | Only the Cesàro core is checked; the entropy inequalities are hypotheses. |

Audit notes for sibling tracks:
- **Vacuity.** The hypothesis of `counterexample_indicator_zero_energy` is unreachable if the conjecture holds; it is used only inside the equivalence. The hypothesis `_hpos` of `shortcut_cycle_divided_poly_eq` is not needed by the proof (the identity holds for any `T`-invariant finite set, including `{0}`).
- **Statement drift.** `T` is definitionally Wave 31B's `shortcut` (`T_eq_shortcut`); all equivalences are stated against `Collatz.Conjecture` and `Collatz.iter` themselves, with the trivial cycle in the frozen map's form `{1, 2, 4}`.
- **Target floor.** Nothing here improves any cycle or trajectory floor; the gain is confined to eliminating routes.

---

## Verification

```bash
# Lean (single file, memory-capped)
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 \
  /usr/bin/time -f "ELAPSED=%E MAX_RSS_KB=%M" \
  lake env lean Collatz/Wave35/ArithmeticOperatorElectricalAndCyclePoly.lean

# Exact arithmetic script
python3 scripts/wave35_35b.py
```

- Lean: 0 errors, 0 warnings; 32 `#print axioms` lines at EOF — 27 report `[propext, Classical.choice, Quot.sound]`, 4 report `[propext, Quot.sound]`, 1 reports no axioms.
- Script: exit code 0, 99 `[PASS]` lines, 326382 exact checks, integer / `Fraction` / sparse integer polynomial arithmetic only.
- Registration of the module in `Collatz.lean` is left to the wave integration step; this track does not edit shared files.
