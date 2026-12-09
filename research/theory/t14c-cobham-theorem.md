# Theory Track T14C: Cobham's 1969 Theorem & Unconditional Wave 14G Instantiations

**Lean module:** [`Collatz/Theory/CobhamTheorem.lean`](../../Collatz/Theory/CobhamTheorem.lean)  
**Numerical sanity check:** [`scripts/theory_t14c.py`](../../scripts/theory_t14c.py)  
**Namespace:** `Collatz.Theory.CobhamTheorem`

---

## 1. Headline Results (100% Unconditional, Zero `sorry`, Standard Axioms Only)

We formalize **Cobham's 1969 Theorem** in full generality for all multiplicatively independent bases $p, k \ge 2$ (including non-coprime pairs such as $(2, 6)$, $(6, 10)$, $(12, 18)$), and instantiate all four flagship theorems of Wave 14G (`Collatz/Wave14/DilationInvarianceAndAutomaticity.lean`) to eliminate every residual `CobhamTheorem` hypothesis:

| Lean Theorem | Statement |
| :--- | :--- |
| `cobham_theorem_general` | `∀ p k, CobhamTheorem p k` (`MultIndep p k → ∀ {α} (g : ℕ → α), IsKAutomatic p g → IsKAutomatic k g → UltimatelyPeriodic g`) |
| `cobham_theorem` | `(p k : ℕ) (hp : 2 ≤ p) (hk : 2 ≤ k) (hind : MultIndep p k) : CobhamTheorem p k` |
| `conjecture_iff_kAutomatic_unconditional` | `∀ {k : ℕ}, 2 ≤ k → (Collatz.Conjecture ↔ IsKAutomatic k collatzInd)` |
| `minus_basins_not_kAutomatic_unconditional` | `∀ {k : ℕ}, 2 ≤ k → ¬ IsKAutomatic k (minusInd 1) ∧ ¬ IsKAutomatic k (minusInd 5) ∧ ¬ IsKAutomatic k (minusInd 17)` |
| `plus5_basins_not_kAutomatic_unconditional` | `∀ {k : ℕ}, 2 ≤ k → ¬ IsKAutomatic k (plus5Ind 1) ∧ ¬ IsKAutomatic k (plus5Ind 19) ∧ ¬ IsKAutomatic k (plus5Ind 23)` |
| `t17_not_kAutomatic_unconditional` | `∀ {k : ℕ}, 2 ≤ k → ¬ IsKAutomatic k f17` |

---

## 2. Proof Architecture (Elementary Hansel 1982 + Linear Recurrence + Kronecker Overlap)

The proof uses only `import Collatz.Wave14.DilationInvarianceAndAutomaticity` (zero monolithic `import Mathlib`) and breaks into six self-contained sections (24 public theorems/lemmas + 5 private helpers):

1. **Section 1 — Closure Properties & Canonical MSD-State Signature (`msdState`):**
   - `isKAutomatic_comp_left`, `isKAutomatic_comp_affine`, `isKAutomatic_prod`, `isKAutomatic_pi`.
   - For any `k`-automatic sequence `u : ℕ → α`, define its canonical MSD-state signature
     `msdState k u (m : ℕ) : ↥(kKernel k u) → α := fun g => g.1 m`.
   - `finite_range_msdState`: finite range (`≤ |range u|^{|kKernel k u|}`).
   - `msdState_block_eq` / `val_block_eq_of_msdState_eq`: right-congruence on aligned `k^a`-blocks
     (`msdState k u m₁ = msdState k u m₂ → ∀ a r < k^a, u (m₁ * k^a + r) = u (m₂ * k^a + r)`).
   - `msdStep` / `msdState_mul_add`: deterministic 1-digit MSD transition `msdState k u (k * m + d) = msdStep k u (msdState k u m) d hd`.
   - `isKAutomatic_msdState`: when `u` is also `p`-automatic, every `g ∈ kKernel k u` is an affine section of `u` and therefore `p`-automatic (`isKAutomatic_comp_affine`), so `msdState k u` itself is `p`-automatic (`isKAutomatic_pi`).

2. **Section 2 — Kronecker Density for Multiplicatively Independent Bases:**
   - `multIndep_pow`: `MultIndep p k → 1 ≤ e → 1 ≤ d → MultIndep (p ^ e) (k ^ d)`.
   - `kronecker_small_pos_linear_comb`: from `MultIndep p k`, `θ = log p / log k` has no nonzero integer relation `a * θ = b` (`a ≥ 1`); Dirichlet pigeonhole on `⌊M * Int.fract (j * θ)⌋₊` (plus sign-flipping via `m = ⌊1 / δ⌋₊` when negative) yields `a, b ≥ 1` with `0 < a * θ - b < ε`.
   - `kronecker_density_pow_ratio`: for every `0 < α < β`, stepping by `η = a₀ * θ - b₀ < (log β - log α) / log k` yields `a, b ≥ 1` with `α < p^a / k^b < β`.

3. **Section 3 — Hansel's Syndeticity Theorem (`syndetic_of_biAutomatic`):**
   - If `P : ℕ → Bool` is both `p`-automatic and `k`-automatic (`MultIndep p k`) and `{n | P n = true}` is infinite, then `{n | P n = true}` has bounded gaps (`∃ G > 0, ∀ x, ∃ n ∈ [x, x + G), P n = true`).
   - Proof by contradiction:
     - Unbounded gaps + finite representatives of `Set.range (msdState k P)` + subset-automaton (`reachSet`) periodicity produce a periodic tower of all-false `k`-blocks `[A * (k^d)^t, B * (k^d)^t)` (`0 < A < B`).
     - Infinitude + fixed-length base-`p` prefix pigeonhole on `r ∈ [p^(L-1), p^L)` (with `L = A + 2` ensuring `A * (r + 1) < B * r`) + `reachSet` periodicity produce a periodic tower of `true`-hitting `p`-blocks `[C * (p^e)^u, D * (p^e)^u)` with `A / C < B / D`.
     - `kronecker_density_pow_ratio` on `MultIndep (p^e) (k^d)` nests `[C * (p^e)^u, D * (p^e)^u) ⊆ [A * (k^d)^t, B * (k^d)^t)`, contradiction.

4. **Section 4 — Linear Recurrence, Morse–Hedlund, and Kronecker Overlap Periodicity:**
   - `linear_recurrence_of_biAutomatic`: applying `syndetic_of_biAutomatic` to every infinitely-occurring value of the bi-automatic pair-state sequence `m ↦ (msdState k u m, msdState k u (m + 1))` yields a single universal constant `C = k * (G* + 3) ≥ 1` such that every infinitely-occurring factor of length `L ≥ 1` occurs entirely inside `[x, x + C * L)` for every `x : ℕ`.
   - `exists_right_special_of_not_ultimatelyPeriodic`: if `u` has finite range and `¬ UltimatelyPeriodic u`, then for every `P ≥ 1` there exist `a₁, a₂` sharing a `P`-factor (`∀ i < P, u (a₁ + i) = u (a₂ + i)`) with `u (a₁ + P) ≠ u (a₂ + P)` such that both `(P + 1)`-factors occur infinitely often.
   - `exists_overlap_period`: with `R = |Q_p × Q_k × Q_k|` and `1 < p^b / k^a < 1 + 1 / (3 * C * R)`, pigeonhole on `n ∈ Fin (R + 1)` gives `n₁ < n₂ ≤ R` matching `(msdState p u n, msdState k u n, msdState k u (n + 1))`; setting `P = (n₂ - n₁)(p^b - k^a) ≥ 1`, `x = n₂ * k^a + n₁ * (p^b - k^a)`, and `L = k^a ≥ C * (P + 1)` yields exact local periodicity `u (x + i + P) = u (x + i)` for all `i < L` (works for **all** `MultIndep p k` without any coprimality hypothesis).

5. **Section 5 & 6 — Assembly (`cobham_theorem`) & Wave 14G Unconditional Corollaries:**
   - Assuming `¬ UltimatelyPeriodic u`, linear recurrence places both infinitely-occurring `(P + 1)`-extensions of the right-special `P`-factor inside `[x, x + L)`, where `u (y + P) = u y` forces `u (a₁ + P) = u a₁ = u a₂ = u (a₂ + P)`, contradicting `u (a₁ + P) ≠ u (a₂ + P)`.
   - Passing `cobham_theorem_general 2 k` and `cobham_theorem_general 3 2` to Wave 14G's theorems directly discharges all four unconditional corollaries.

---

## 3. Verification & Resource Audit

- **Command:** `systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v lake env lean Collatz/Theory/CobhamTheorem.lean`
- **Result:** Exit status `0`, zero errors, zero warnings.
- **Compile time:** `15.67s` wall clock (`22.26s` user, `2.67s` sys).
- **Peak RSS:** `7,247,580 kB` (`6.91 GiB`, well under the `8 GiB` target and `14 GiB` cgroup cap).
- **Theorem count:** `24` public theorems/lemmas (plus `5` private helper theorems and `2` public definitions `msdState`, `msdStep`).
- **Axiom audit:** Every one of the 24 public theorems/lemmas verified via EOF `#print axioms` to depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`zero sorry`, `zero admit`, `zero custom axiom`, `zero native_decide`).
- **Frozen target check:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).
