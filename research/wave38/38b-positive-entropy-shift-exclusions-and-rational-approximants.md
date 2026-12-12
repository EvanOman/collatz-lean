# Wave 38B — Positive-Entropy Closed Shift-Invariant Exclusions, `{12, 21}^ℕ` Full-Entropy Push, Critical-Drift Arbitrary-Valuation Shift Exclusion, & Simultaneous Archimedean / `2`-Adic Rational-Cycle Escape + Bernstein–Ridout Barrier

## 1. Summary & Verification Metrics

Wave 38B formalizes three major pillars directly anchored to frozen `Collatz.iter` (`Collatz/Statement.lean`), building on Wave 31B's permanent closure of the `c_∞ = ∞` slow-divergence channel (`divergent_summable_syrTerm`), Wave 33A's `9/8` / `{12, 21}^ℕ` confinement framework, and Wave 34B's universal `3^L · 2^{B_L}` and `72^L` CRT reconstruction spectral gaps.

| Artifact | Path | Metrics |
|---|---|---|
| Lean 4 formalization | `Collatz/Wave38/PositiveEntropyShiftExclusionsAndRationalApproximants.lean` | **6,182 lines**, **58 public declarations** (26 theorems + 32 lemmas), **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, targeted imports only |
| Lean kernel build | `lake env lean Collatz/Wave38/PositiveEntropyShiftExclusionsAndRationalApproximants.lean` | **Exit 0**, Elapsed **`2:10.33`**, Peak RSS **`7.65 GiB`** (`8,025,212 KB`) under `LEAN_NUM_THREADS=2`, `MemoryMax=12G` |
| Axiom audit | `#print axioms` on all 58 public declarations at EOF | Every declaration strictly `⊆ [propext, Classical.choice, Quot.sound]` |
| Exact verification script | `scripts/wave38_38b.py` | **Exit 0**, exhaustive small-scale CRT, counting, entropy, and Bernstein–Ridout checks |

---

## 2. Pillar 1 — Closed Shift-Invariant `000`/`111`-Free `{12, 21}^ℕ` Exclusion & Full-Entropy Push Beyond Wave 33A

### 2.1 `000`/`111`-Free Shift-Invariant Exclusion (`no_nine_eighths_orbit_without_triple_runs`)
- **CRT residue injectivity & forbidden-word count (`cantor_crt_residue_injective`, `cantor_forbidden_word_card_le`):**
  For any `L : ℕ`, the two-sided `72^L` CRT residue map on length-`2L` binary words is injective (`cantorPoly_mod_eight_injective` + `cantorPoly_mod_nine_injective`), which forces the count of length-`2L` binary words whose `cantorReconHeight` is `≤ H` to be at most `3 * H^2`.
- **Exact Fibonacci word count (`noTripleRuns_word_count_eq_two_fib`):**
  The `000`/`111`-free language `NoTripleWord n` has exact cardinality `2 * Nat.fib (n + 1)` for every `n ≥ 1`, giving golden-ratio growth `φ = (1 + √5) / 2` (`log₂ φ ≈ 0.694242` bits/symbol).
- **Flagship (`no_nine_eighths_orbit_without_triple_runs`):**
  1. For every `L₀ : ℕ`, the subshift `NoTripleRunsSubshift L₀` is cylinder-closed, shift-invariant, `000`/`111`-free, and unconditionally excludes every `CantorRational b`, every integer orbit `8 u_{n+1} = 9 u_n + b_n` (`u_n ≥ 3`), and every paired `{12, 21}^ℕ` Collatz orbit `Collatz.iter 5 (2 u_n - 5) = 2 u_{n+1} - 5` on frozen `Collatz.iter`.
  2. For EVERY `r` with `3 / 2 < r < φ`, there exists `L₀` such that `NoTripleRunsSubshift L₀` is nonempty and its true infinite-orbit prefix set satisfies `|ExtendiblePrefix (NoTripleLang L₀) m| ≥ r^m` for EVERY `m : ℕ` (proved via weighted golden suffix subtraction + finite-alphabet Kőnig extension `extendible_card_ge_of_lang_growth`).

### 2.2 Pushing `{12, 21}^ℕ` / `9/8` Confinement Beyond Wave 33A (`nine_eighths_active_push`)
Wave 33A's `balanced_18_column_excludes_nine_eighths` achieved a non-shift-invariant `0.857`-dimensional exclusion via the balanced 18-column inequality `9^{17} < 8^{18}`. Because Wave 34B's `nine_eighths_crt_dichotomy` beats any exponential threshold `lam > 9/8` (not merely `3/2`), we push `9/8` / `{12, 21}^ℕ` exclusion all the way to **full shift entropy `1` bit/symbol**:
- **Universal full-entropy push:** For EVERY `r ∈ (5/4, 2)` (so `log₂ r` is arbitrarily close to `1`), there exists `L₀` such that the closed, shift-invariant exclusion `FullShiftNineEighthsExclusion (5/4) L₀` excludes every `CantorRational`, every `9/8` integer orbit, and every paired `{12, 21}^ℕ` Collatz orbit on frozen `Collatz.iter`, while satisfying `|ExtendiblePrefix (FullShiftLang (5/4) L₀) m| ≥ r^m` for EVERY `m : ℕ`.
- **Concrete `> 0.992`-entropy certificate (`L₀ = 10`, `lam = 5/4`, `r = 199/100`):**
  Explicitly kernel-verified: `FullShiftNineEighthsExclusion (5/4) 10` is nonempty, satisfies `|ExtendiblePrefix m| ≥ (199/100)^m` for all `m`, and `2^{992} * 100^{1000} < 199^{1000}` (`log₂(199/100) ≈ 0.992768 > 0.992` bits/symbol, strictly exceeding Wave 33A's `0.857`!).

---

## 3. Pillar 2 — Near-Full Critical-Drift Entropy Arbitrary-Valuation Shift-Invariant Exclusion (`critical_drift_shift_invariant_exclusion`)

- **Zero-Stirling binomial entropy lower bound (`choose_ge_binEntropy_div`) & stars-and-bars (`card_posCompositions_eq_choose`):**
  For `1 ≤ r < s`, maximizing the binomial term `C(s, k) p^k (1 - p)^{s-k}` at `k = r` (`p = r / s`) yields `2^{s H_2(r/s)} / (s + 1) ≤ Nat.choose s r`, and `|PosCompFinset r s| = Nat.choose (s - 1) (r - 1)`.
- **Future-window `3 D^2` counting lemma (`future_window_recon_card_le`):**
  Using injectivity of `compToPar` (`compToPar_injOn`) and exact `2`-adic parity-prefix determinacy (`congr_determines_parVecQ`), for any `L ≤ s` and `1 ≤ D < 2^L`, at most `3 D^2` positive compositions `b ∈ PosCompFinset L s` admit an integer pair `(u, d)` with `1 ≤ d ≤ D`, `|u| ≤ D`, and `2^s ∣ 3^L u + C_L(b) d`.
- **Scheduled block survival (`scheduled_block_survival`):**
  For any block schedule `sched : ℕ → ℕ` with `∀ j, s_r ≤ sched j` and `lam^{2r} < A θ^2` (`A = C(s_r - 1, r - 1)`), varying-alphabet suffix subtraction cancels outer alphabet factors identically, giving an explicit `L₀` where every extension step retains at least fraction `θ` of the block alphabet (`|W_{m+1}| ≥ θ |PosCompFinset r (sched m)| |W_m|`).
- **Flagship (`critical_drift_shift_invariant_exclusion`):**
  1. **Unconditional closed shift-invariant exclusion (`criticalShiftExclusion_properties`, `syr_orbit_is_rationalWord`):**
     For every `L₀`, `CriticalShiftExclusion (31/20) L₀` allows arbitrary unbounded positive valuations `a_i ≥ 1`, is cylinder-closed and shift-invariant, and unconditionally excludes EVERY `RationalWord` sequence and EVERY positive odd Syracuse orbit on frozen `Collatz.iter`.
  2. **Near-full critical-drift entropy `→ H_2(1 / log₂ 3) ≈ 0.949956` bits per shortcut step:**
     For EVERY `ε > 0`, there exist strictly expanding block parameters `1 ≤ r < s_r` with `2^{s_r} < 3^r` and `L₀` such that every infinite orbit in `SubshiftOf (ConstBlockLang r s_r (31/20) L₀)` flattens into `CriticalShiftExclusion (31/20) L₀`, while its true infinite-orbit prefix count satisfies
     $$|\mathrm{ExtendiblePrefix}(m)| \ge 2^{(H_2(1/\log_2 3) - \varepsilon)\, m s_r} \qquad (\forall m \in \mathbb{N}).$$
  3. **Unbounded-valuation strictly expanding witness:**
     Instantiating `scheduled_block_survival` on the power-of-4 spike schedule `spikeBlockSched 31` (`r = 20`, `s_r = 31`, `θ = 9/10`, `C(30, 19) = 54,627,300`) produces an explicit infinite sequence `a ∈ CriticalShiftExclusion (31/20) L₀` with `∀ M, ∃ n, M < a n` and asymptotically expanding drift `valSum a n < n · log₂ 3` eventually.

---

## 4. Pillar 3 — Simultaneous Archimedean + `2`-Adic Rational-Cycle Escape & Bernstein–Ridout Product Barrier

### 4.1 Exact Negative Rational Periodic Infimum (`negCycle_exact_infimum`)
For every `x, L : ℕ`, let `p = shortcutParityList x L`, `k_L = listOddCount p`, `A_L = listAffNum p`, and
$$I_L(x) = \frac{A_L + 2^L}{3^{k_L}} = B_L(x) + \frac{2^L}{3^{k_L}}.$$
1. **Exact lower bound:** Every expanding parity cycle `w` (`1 ≤ |w|`, `2^{|w|} < 3^{k(w)}`) whose negative rational periodic point `z = -A(w) / (3^{k(w)} - 2^{|w|})` satisfies `z ≡ x (mod 2^L)` (`negCycleCong x L w`) obeys `I_L(x) ≤ |z| = negCycleAbs w`. The proof unrolls `w` to length `≥ L` and applies the 3-line universal inequality `3^{k(q)} ≤ listAffNum q + 2^{|q|}` to both prefix and suffix.
2. **Exact tightness:** For every `ε > 0`, the `1`-padded periodic approximant `w_M = p ++ List.replicate M true` satisfies `IsExpandingCycle w_M`, `negCycleCong x L w_M`, and `negCycleAbs w_M < I_L(x) + ε` for sufficiently large `M`.
3. **Exact Syracuse identification:** For odd `x` and every `K : ℕ`, at `L = syrValSum x K`, `k_L = K`, `A_L / 3^K = syrPartialSum x K`, and `I_{S_K}(x) = syrPartialSum x K + 3 · syrTerm x K`.

### 4.2 Exact Simultaneous Escape Equivalence & Dyadic Coalescence Lattice (`rational_periodic_approximant_escape_iff_no_divergence`)
1. **Per-orbit equivalence (every odd `x`):**
   - `IsDivergentOrbit x ↔ ∃ B : ℝ, ∀ L, ∃ w, IsExpandingCycle w ∧ negCycleCong x L w ∧ negCycleAbs w ≤ B`
   - `¬ IsDivergentOrbit x ↔ ∀ B : ℝ, ∃ L₀, ∀ L ≥ L₀, ∀ w, IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w`
2. **Global equivalence on frozen `Collatz.iter`:**
   No positive integer has a divergent orbit on `Collatz.iter` **if and only if** for every odd `x`, every sequence of negative rational periodic points converging `2`-adically to `x` escapes every bounded real interval.
3. **Limit & dyadic coalescence lattice:**
   On every divergent odd orbit `x`, `I_L(x) → ∑' j, syrTerm x j = syrCInfty x - x`, and any two coalescing divergent odd orbits (`syrOdd x a = syrOdd y b`) satisfy
   $$3^a \cdot 2^{S_b(y)} \cdot c_\infty(x) = 3^b \cdot 2^{S_a(x)} \cdot c_\infty(y),$$
   so synchronous coalescence (`a = b`) places `c_\infty(x) / c_\infty(y) ∈ 2^{\mathbb{Z}}`.

### 4.3 Bernstein–Ridout–Subspace Product Lower-Bound Barrier (`bernstein_ridout_product_lower_bound_barrier`)
For every divergent odd `x` (`IsDivergentOrbit x`), setting `B = ∑' j, syrTerm x j`, `q_K = 3^K`, and `A_K = syrCarry x K`:
1. **Exact identities & canonical 6-form bound `≥ 1` (`K ≥ 1`):**
   `q_K x + A_K = 2^{S_K} x_K`, `3 ∤ A_K`, `|q_K|_2 = 1`, `|x q_K + A_K|_2 = 2^{-S_K}`, `|q_K|_3 = 3^{-K}`, `|A_K|_3 = 1`, and
   $$|q_K|_\infty \cdot |B q_K - A_K|_\infty \cdot |q_K|_2 \cdot |x q_K + A_K|_2 \cdot |q_K|_3 \cdot |A_K|_3 \ge 1.$$
2. **General linearly independent 6-form Subspace-Theorem barrier:**
   For ANY linearly independent pairs `(L_{∞,1}, L_{∞,2})` over `ℝ`, `(L_{2,1}, L_{2,2})` over `ℤ`, and `(L_{3,1}, L_{3,2})` over `ℤ`, there exist `c > 0` and `K₀` such that the 6-form product at `(q_K, A_K)` is `≥ c` for all `K ≥ K₀`. Consequently, for EVERY `ε > 0`, the Subspace-Theorem power-saving inequality `< (max(3^K, A_K))^{-ε}` fails for all sufficiently large `K`.
3. **`5x + 1` companion bound (`≥ 1/3`):**
   For any positive valuation sequence with summable `2^{S_j} / 5^{j+1}`, the normalized tail product is bounded below by `∑_{i ≥ 0} 2^i / 5^{i+1} = 1/3`.

---

## 5. Honest Scope & Limitations

- **Why full-entropy shift exclusions still do not exclude all orbits:** Even as the excluded shift-invariant family approaches full entropy (`1` bit/symbol on `{12, 21}^ℕ`, or `H_2(1 / log₂ 3) ≈ 0.949956` bits/shortcut-step on arbitrary-valuation expanding itineraries), a zero-entropy complement (and in particular rational / periodic or low-complexity CRT-compatible itineraries) can still harbor arbitrary `2`-adic solutions without violating any local `3^L · 2^{B_L}` or `72^L` spectral-gap exclusion.
- **Scope of the Bernstein–Ridout barrier:** `bernstein_ridout_product_lower_bound_barrier` rules out all two-dimensional (`(q_K, A_K)`) Subspace-Theorem / Ridout truncation attacks across `{∞, 2, 3}` (even granting algebraicity of `B = ∑ 2^{S_j}/3^{j+1}`). Higher-dimensional Diophantine approximation or functional equations exploiting global integrality remain open.
