import Collatz.Wave242.LowerNatDensityB1Pos

/-!
# Wave 243 Module 2: Spitzer Non-Dipping Backward-Tree Floor,
# Positive Lower Natural Density for Every Odd Attractor Basin,
# and Global Attractor Reciprocal-Sum Convergence

Formalizes the Spitzer non-dipping backward-tree floor and global attractor density-partition
theory, conditioned solely on `(h_tao : Syracuse3Adic.TaoProp114)`:
1. **Unconditional Spitzer Survival & Non-Dipping Structure:**
   - `IsStrictNonDipping` (`3^{i+1} ≤ 2^{prefixSum w i}` for all `i`) and `IsNonDippingGood`
     (strict non-dipping + `wordRbo w ≤ B0_nd + 2`).
   - `prob_strictNonDipping_ge`: elementary quarter-moment proof of `P(IsStrictNonDipping) ≥ 2^{-25}`
     for every word length `L ≥ 1` (zero `Real.exp` / `Real.log` / Spitzer black boxes).
   - `h_m_pure_nd_one_eq`: exact identity `h_m_pure_nd m 1 = h_m m 1` for all `m ≥ 1`.
   - `theorem_nondipping_pole_kill_linear`: uniform linear upper bound
     `h_m_nd m y ≤ (6 m + 1) * (B0_nd + 2) + 3` eliminating all exponential `(3/2)^m` poles.
2. **Conditional ONLY on `(h_tao : TaoProp114)`:**
   - `theorem_spitzer_nondipping_floor`: `∃ β_nd > 0, ∀ m ≥ 1, ∀ y : ZMod (3^m), ¬ 3 ∣ y.val → β_nd ≤ h_m_nd m y`.
   - `theorem_nondipping_tree_lower_log_density_inv_a`: explicit `c_nd / a` lower logarithmic density
     for the non-dipping backward tree `NonDippingBackwardTree a` of every large non-cyclic odd `a` (`3 ∤ a`).
   - `theorem_every_odd_basin_lower_log_density_inv_a` & `theorem_every_odd_basin_upper_nat_density_inv_a`:
     universal `c₀ / a` scaling for every odd attractor grand orbit `SyrGrandOrbit a`.
   - `theorem_every_odd_basin_lower_nat_density_pos` & `theorem_cyclic_basin_lower_nat_density_pos`:
     strictly positive lower natural density (`∃ c_a > 0, ∀ X ≥ a, c_a * X ≤ #(basin ∩ [1, X])`)
     for every odd attractor grand orbit and every cyclic Collatz basin `CollatzBasin a`.
   - `theorem_global_attractor_reciprocal_sum_bound` & `theorem_global_attractor_nat_density_sum_rule`:
     universal constant `c₀ > 0` such that for ANY finite family `S` of odd representatives of
     pairwise disjoint attractor basins (cycles + divergent grand orbits),
     `∑ a ∈ S, c₀ / a ≤ 1` and `∑ a ∈ S, 1 / a ≤ 1 / c₀`.

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Strict Non-Dipping Predicates, Elementary Spitzer Floor, & Pole-Kill -/

/-- Strict Spitzer non-dipping condition: `3^{i+1} ≤ 2^{prefixSum w i}` for every `i : Fin N`. -/
def IsStrictNonDipping {N : ℕ} (w : Fin N → ℕ) : Prop :=
  ∀ i : Fin N, 3 ^ (i.val + 1) ≤ 2 ^ prefixSum w i

/-- Uniform `rbo` threshold `B0_nd = (44 * 2^25)^2`, chosen so `11 / √B0_nd = 2^{-25} / 4`. -/
noncomputable def B0_nd : ℝ := (44 * (2 : ℝ) ^ 25) ^ 2

/-- Strict non-dipping and `rbo`-bounded word class `S_nd(N)`. -/
def IsNonDippingGood {N : ℕ} (w : Fin N → ℕ) : Prop :=
  IsStrictNonDipping w ∧ wordRbo w ≤ B0_nd + 2

/-- Pure non-dipping 3-adic density `h_m^{nd,pure}(y)`. -/
noncomputable def h_m_pure_nd (m : ℕ) (y : ZMod (3 ^ m)) : ℝ :=
  (3 : ℝ) ^ m * ∑' u : Fin m → ℕ, if IsStrictNonDipping u ∧ wordY m u = y then wordWeight u else 0

/-- Spitzer non-dipping `rbo`-bounded 3-adic density `h_m^{nd}(y)`. -/
noncomputable def h_m_nd (m : ℕ) (y : ZMod (3 ^ m)) : ℝ :=
  (3 : ℝ) ^ m * ∑' u : Fin m → ℕ, if IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0

theorem B0_nd_pos : 0 < B0_nd := by unfold B0_nd; positivity

theorem sqrt_B0_nd : Real.sqrt B0_nd = 44 * (2 : ℝ) ^ 25 := by
  unfold B0_nd; exact Real.sqrt_sq (by positivity)

theorem h_m_nd_nonneg (m : ℕ) (y : ZMod (3 ^ m)) : 0 ≤ h_m_nd m y := by
  unfold h_m_nd
  refine mul_nonneg (by positivity) (tsum_nonneg (fun u => ?_))
  split_ifs; exact wordWeight_nonneg u; exact le_rfl

theorem h_m_nd_le_pure (m : ℕ) (y : ZMod (3 ^ m)) : h_m_nd m y ≤ h_m_pure_nd m y := by
  unfold h_m_nd h_m_pure_nd
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Summable.tsum_le_tsum (fun u => ?_)
    (summable_wordWeight_ite m _) (summable_wordWeight_ite m _)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1.1, h1.2⟩
  · exact wordWeight_nonneg u
  · exact le_rfl

theorem h_m_pure_nd_le_h_m (m : ℕ) (y : ZMod (3 ^ m)) : h_m_pure_nd m y ≤ h_m m y := by
  unfold h_m_pure_nd h_m
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Summable.tsum_le_tsum (fun u => ?_)
    (summable_wordWeight_ite m _) (summable_wordWeight_ite m _)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 h1.2
  · exact wordWeight_nonneg u
  · exact le_rfl

private theorem prefixSum_cons_zero_nd {d : ℕ} (a : ℕ) (u : Fin d → ℕ) :
    prefixSum (Fin.cons a u) 0 = a + 1 := by
  have h1 := prefixSum_add_suffixSum (Fin.cons a u) 0
  rw [suffixSum_cons_zero, wordSum_cons] at h1
  omega

private theorem prefixSum_cons_succ_nd {d : ℕ} (a : ℕ) (u : Fin d → ℕ) (j : Fin d) :
    prefixSum (Fin.cons a u) j.succ = (a + 1) + prefixSum u j := by
  have h1 := prefixSum_add_suffixSum (Fin.cons a u) j.succ
  have h2 := prefixSum_add_suffixSum u j
  rw [suffixSum_cons_succ, wordSum_cons] at h1
  omega

theorem prefixSum_eq_wordSum_prefixWord {N : ℕ} (w : Fin N → ℕ) (i : Fin N) :
    prefixSum w i = wordSum (prefixWord (i.val + 1) i.isLt w) := by
  unfold prefixSum wordSum prefixWord
  symm
  refine Finset.sum_nbij (fun j : Fin (i.val + 1) => (⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩ : Fin N))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  · intro j₁ _ j₂ _ heq; ext; simpa using congrArg Fin.val heq
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, Fin.le_def] at hj
    exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩

theorem prefixSum_prefixWord {n N : ℕ} (hn : n ≤ N) (w : Fin N → ℕ) (i : Fin n) :
    prefixSum (prefixWord n hn w) i = prefixSum w ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := by
  rw [prefixSum_eq_wordSum_prefixWord, prefixSum_eq_wordSum_prefixWord]
  congr 1

theorem wordRbo_prefixWord_le {n N : ℕ} (hn : n ≤ N) (w : Fin N → ℕ) :
    wordRbo (prefixWord n hn w) ≤ wordRbo w := by
  rw [wordRbo_eq_sum, wordRbo_eq_sum]
  have hrew : ∑ i : Fin n, (3 : ℝ) ^ i.val * (2 : ℝ)⁻¹ ^ prefixSum (prefixWord n hn w) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < n),
        (3 : ℝ) ^ j.val * (2 : ℝ)⁻¹ ^ prefixSum w j := by
    refine Finset.sum_nbij (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ heq; ext; simpa using congrArg Fin.val heq
    · intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; rw [prefixSum_prefixWord hn w i]
  rw [hrew]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)

theorem isStrictNonDipping_prefixWord {n N : ℕ} (hn : n ≤ N) {w : Fin N → ℕ}
    (hw : IsStrictNonDipping w) : IsStrictNonDipping (prefixWord n hn w) := by
  intro i
  rw [prefixSum_prefixWord hn w i]
  exact hw ⟨i.val, lt_of_lt_of_le i.isLt hn⟩

theorem isNonDippingGood_prefixWord {n N : ℕ} (hn : n ≤ N) {w : Fin N → ℕ}
    (hw : IsNonDippingGood w) : IsNonDippingGood (prefixWord n hn w) :=
  ⟨isStrictNonDipping_prefixWord hn hw.1, (wordRbo_prefixWord_le hn w).trans hw.2⟩

/-- Quarter-moment Markov bound for a shifted random-walk dip:
`P(2^{25 + S(w)} < 3^{r + 1}) ≤ p4 * (q4^25)⁻¹ * r4^r`. -/
private theorem prob_shifted_dip_le (r : ℕ) :
    (∑' w : Fin r → ℕ, if (2 : ℝ) ^ (25 + wordSum w) < (3 : ℝ) ^ (r + 1) then wordWeight w else 0) ≤
      p4 * (q4 ^ 25)⁻¹ * r4 ^ r := by
  have hq_gt1 : (1 : ℝ) < q4 := by linarith [q4_gt]
  have hqinv_pos : (0 : ℝ) < q4⁻¹ := inv_pos.mpr q4_pos
  have hqinv_lt2 : q4⁻¹ < 2 := by linarith [inv_lt_one_of_one_lt₀ hq_gt1]
  have hC_pos : 0 < p4 ^ (r + 1) * (q4 ^ 25)⁻¹ := mul_pos (pow_pos p4_pos _) (inv_pos.mpr (pow_pos q4_pos _))
  have hmarkov : ∀ w : Fin r → ℕ,
      (if (2 : ℝ) ^ (25 + wordSum w) < (3 : ℝ) ^ (r + 1) then wordWeight w else 0) ≤
        p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * (wordWeight w * q4⁻¹ ^ wordSum w) := by
    intro w
    split_ifs with hlt
    · have h4 : (q4 ^ (25 + wordSum w)) ^ 4 < (p4 ^ (r + 1)) ^ 4 := by
        rw [← pow_mul, mul_comm (25 + wordSum w) 4, pow_mul, q4_pow_four,
          ← pow_mul, mul_comm (r + 1) 4, pow_mul, p4_pow_four]
        exact hlt
      have hbase_le : q4 ^ (25 + wordSum w) ≤ p4 ^ (r + 1) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (pow_nonneg p4_pos.le _) (by decide : 4 ≠ 0)
        linarith
      rw [pow_add] at hbase_le
      have hq25_pos : 0 < q4 ^ 25 := pow_pos q4_pos 25
      have hqS_pos : 0 < q4 ^ wordSum w := pow_pos q4_pos (wordSum w)
      have hmul : 1 ≤ p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * q4⁻¹ ^ wordSum w := by
        have h1 : q4 ^ wordSum w ≤ p4 ^ (r + 1) * (q4 ^ 25)⁻¹ := by
          have := mul_le_mul_of_nonneg_right hbase_le (inv_pos.mpr hq25_pos).le
          rwa [mul_comm (q4 ^ 25) _, mul_assoc, mul_inv_cancel₀ hq25_pos.ne', mul_one] at this
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hqS_pos).le
        rw [mul_inv_cancel₀ hqS_pos.ne'] at h2
        rwa [← inv_pow q4 (wordSum w)] at h2
      calc wordWeight w = 1 * wordWeight w := (one_mul _).symm
        _ ≤ (p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * q4⁻¹ ^ wordSum w) * wordWeight w :=
            mul_le_mul_of_nonneg_right hmul (wordWeight_nonneg w)
        _ = p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * (wordWeight w * q4⁻¹ ^ wordSum w) := by ring
    · exact mul_nonneg hC_pos.le (mul_nonneg (wordWeight_nonneg w) (pow_nonneg hqinv_pos.le _))
  have hsum := summable_wordWeight_mul_pow (d := r) hqinv_pos.le hqinv_lt2
  have hmgf := wordWeight_mgf (d := r) hqinv_pos.le hqinv_lt2
  have hmgf_simp : q4⁻¹ / (2 - q4⁻¹) = (2 * q4 - 1)⁻¹ := by
    have hqne : q4 ≠ 0 := q4_pos.ne'
    have hdne : 2 * q4 - 1 ≠ 0 := two_q4_sub_one_pos.ne'
    have hdne2 : 2 - q4⁻¹ ≠ 0 := by
      have : (2 - q4⁻¹) * q4 = 2 * q4 - 1 := by field_simp
      intro hz; rw [hz, zero_mul] at this; exact hdne this.symm
    field_simp
  rw [hmgf_simp] at hmgf
  calc (∑' w : Fin r → ℕ, if (2 : ℝ) ^ (25 + wordSum w) < (3 : ℝ) ^ (r + 1) then wordWeight w else 0)
      ≤ ∑' w : Fin r → ℕ, p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * (wordWeight w * q4⁻¹ ^ wordSum w) :=
        Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite r _) (hsum.mul_left _)
    _ = p4 ^ (r + 1) * (q4 ^ 25)⁻¹ * ((2 * q4 - 1)⁻¹) ^ r := by rw [tsum_mul_left, hmgf]
    _ = p4 * (q4 ^ 25)⁻¹ * (p4 * (2 * q4 - 1)⁻¹) ^ r := by rw [pow_succ, mul_pow]; ring
    _ = p4 * (q4 ^ 25)⁻¹ * r4 ^ r := by rfl

private theorem summable_prod_mul_nd {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

/-- **Elementary Unconditional Spitzer Survival Floor (`Wave 240C` Lemma 2.1):**
For every length `L ≥ 1`, `P(IsStrictNonDipping on Fin L → ℕ) ≥ 2^{-25}` (no `Real.exp` / `Real.log`). -/
theorem prob_strictNonDipping_ge {L : ℕ} (hL : 1 ≤ L) :
    (2 : ℝ)⁻¹ ^ 25 ≤ ∑' u : Fin L → ℕ, if IsStrictNonDipping u then wordWeight u else 0 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  let e := Fin.consEquiv (fun _ : Fin (L' + 1) => ℕ)
  let SafeTail (v : Fin L' → ℕ) : Prop := ∀ j : Fin L', 3 ^ (j.val + 2) ≤ 2 ^ (25 + prefixSum v j)
  -- First factor: `P(a ≥ 24) = 2^{-24}`
  have ha_prob : (∑' a : ℕ, if 24 ≤ a then geomWeight a else 0) = (2 : ℝ)⁻¹ ^ 24 := by
    let f : ℕ → ℝ := fun a => if 24 ≤ a then geomWeight a else 0
    let sh : ℕ → ℕ := fun k => k + 24
    have hsh_inj : Function.Injective sh := fun a b h => by dsimp only [sh] at h; omega
    have hsupp : Function.support f ⊆ Set.range sh := by
      intro a ha
      rw [Function.mem_support] at ha
      have hge : 24 ≤ a := by by_contra hlt; exact ha (ite_eq_right hlt)
      exact ⟨a - 24, by dsimp only [sh]; omega⟩
    change ∑' a, f a = _
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective sh hsh_inj).tsum_eq]
    have hfun : (fun k : ℕ => f (Equiv.ofInjective sh hsh_inj k)) = fun k => (2 : ℝ)⁻¹ ^ 24 * geomWeight k := by
      ext k
      change (if 24 ≤ k + 24 then geomWeight (k + 24) else 0) = _
      rw [ite_eq_left (by omega : 24 ≤ k + 24)]
      unfold geomWeight
      rw [show k + 24 + 1 = 24 + (k + 1) by omega, pow_add]
    rw [hfun, tsum_mul_left, tsum_geomWeight, mul_one]
  -- Second factor: `P(SafeTail) ≥ 1/2` by union bound + quarter-moment Markov
  have hv_prob : (1 / 2 : ℝ) ≤ ∑' v : Fin L' → ℕ, if SafeTail v then wordWeight v else 0 := by
    have hbad_le : (∑' v : Fin L' → ℕ, if ¬ SafeTail v then wordWeight v else 0) ≤ 1 / 2 := by
      have hpt : ∀ v : Fin L' → ℕ, (if ¬ SafeTail v then wordWeight v else 0) ≤
          ∑ j : Fin L', if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0 := by
        intro v
        by_cases hS : SafeTail v
        · rw [ite_eq_right (not_not.mpr hS)]
          exact Finset.sum_nonneg (fun j _ => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)
        · rw [ite_eq_left hS]
          dsimp only [SafeTail] at hS; push Not at hS
          obtain ⟨j₀, hj₀⟩ := hS
          calc wordWeight v = (if 2 ^ (25 + prefixSum v j₀) < 3 ^ (j₀.val + 2) then wordWeight v else 0) :=
                (ite_eq_left hj₀).symm
            _ ≤ ∑ j : Fin L', if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin L' => if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0)
                  (fun j _ => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)
                  (Finset.mem_univ j₀)
      have heach : ∀ j : Fin L',
          (∑' v : Fin L' → ℕ, if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0) ≤
            p4 * (q4 ^ 25)⁻¹ * r4 ^ (j.val + 1) := by
        intro j
        have hrew : (fun v : Fin L' → ℕ =>
              if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0) =
            fun v => if (2 : ℝ) ^ (25 + wordSum (prefixWord (j.val + 1) j.isLt v)) < (3 : ℝ) ^ (j.val + 2)
              then wordWeight v else 0 := by
          ext v
          rw [prefixSum_eq_wordSum_prefixWord v j]
          have hiff : 2 ^ (25 + wordSum (prefixWord (j.val + 1) j.isLt v)) < 3 ^ (j.val + 2) ↔
              (2 : ℝ) ^ (25 + wordSum (prefixWord (j.val + 1) j.isLt v)) < (3 : ℝ) ^ (j.val + 2) := by
            exact_mod_cast Iff.rfl
          by_cases h : 2 ^ (25 + wordSum (prefixWord (j.val + 1) j.isLt v)) < 3 ^ (j.val + 2)
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
        rw [hrew, tsum_lift_prefix_ite j.isLt (fun w => (2 : ℝ) ^ (25 + wordSum w) < (3 : ℝ) ^ (j.val + 2))]
        exact prob_shifted_dip_le (j.val + 1)
      have hq25_gt : (76 : ℝ) < q4 ^ 25 := by
        have hq24 : q4 ^ 24 = 64 := by
          rw [show (24 : ℕ) = 4 * 6 by rfl, pow_mul, q4_pow_four]; norm_num
        rw [pow_succ, hq24]; linarith [q4_gt]
      have hnum : 24 * p4 * (q4 ^ 25)⁻¹ ≤ 1 / 2 := by
        have hq25_pos : 0 < q4 ^ 25 := pow_pos q4_pos 25
        rw [← div_eq_mul_inv, div_le_iff₀ hq25_pos]
        linarith [p4_lt]
      have hsum_r4 : ∑ j : Fin L', r4 ^ (j.val + 1) ≤ 24 := by
        have hbij : ∑ j : Fin L', r4 ^ (j.val + 1) = ∑ r ∈ Finset.Icc 1 L', r4 ^ r := by
          refine Finset.sum_nbij (fun j : Fin L' => j.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _; rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ h; dsimp only at h; ext; omega
          · intro r hr
            simp only [Finset.coe_Icc, Set.mem_Icc] at hr
            exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        rw [hbij]
        exact sum_r4_pow_le L'
      calc (∑' v : Fin L' → ℕ, if ¬ SafeTail v then wordWeight v else 0)
          ≤ ∑' v : Fin L' → ℕ, ∑ j : Fin L',
              if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0 :=
            Summable.tsum_le_tsum hpt (summable_wordWeight_ite L' _)
              (summable_sum (fun j _ => summable_wordWeight_ite L' _))
        _ = ∑ j : Fin L', ∑' v : Fin L' → ℕ,
              if 2 ^ (25 + prefixSum v j) < 3 ^ (j.val + 2) then wordWeight v else 0 :=
            Summable.tsum_finsetSum (fun j _ => summable_wordWeight_ite L' _)
        _ ≤ ∑ j : Fin L', (p4 * (q4 ^ 25)⁻¹ * r4 ^ (j.val + 1)) := Finset.sum_le_sum (fun j _ => heach j)
        _ = p4 * (q4 ^ 25)⁻¹ * ∑ j : Fin L', r4 ^ (j.val + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ p4 * (q4 ^ 25)⁻¹ * 24 :=
            mul_le_mul_of_nonneg_left hsum_r4 (mul_nonneg p4_pos.le (inv_nonneg.mpr (pow_nonneg q4_pos.le _)))
        _ = 24 * p4 * (q4 ^ 25)⁻¹ := by ring
        _ ≤ 1 / 2 := hnum
    have hcomp : (∑' v : Fin L' → ℕ, if SafeTail v then wordWeight v else 0) +
        (∑' v : Fin L' → ℕ, if ¬ SafeTail v then wordWeight v else 0) = 1 := by
      rw [← Summable.tsum_add (summable_wordWeight_ite L' _) (summable_wordWeight_ite L' _), ← tsum_wordWeight L']
      refine tsum_congr (fun v => ?_)
      by_cases h : SafeTail v <;> simp [h]
    linarith
  -- Combine via `Fin.consEquiv`
  have himp : ∀ p : ℕ × (Fin L' → ℕ), 24 ≤ p.1 ∧ SafeTail p.2 → IsStrictNonDipping (e p) := by
    rintro ⟨a, v⟩ ⟨ha, hv⟩ i
    dsimp only at ha hv
    refine Fin.cases ?_ ?_ i
    · change 3 ^ (0 + 1) ≤ 2 ^ prefixSum (Fin.cons a v) 0
      rw [prefixSum_cons_zero_nd]
      calc 3 ^ (0 + 1) = 3 := by norm_num
        _ ≤ 2 ^ 25 := by decide
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    · intro j
      change 3 ^ (j.val + 1 + 1) ≤ 2 ^ prefixSum (Fin.cons a v) j.succ
      rw [prefixSum_cons_succ_nd]
      exact (hv j).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs1 : Summable (fun a : ℕ => if 24 ≤ a then geomWeight a else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs; exact geomWeight_nonneg a; exact le_rfl)
      (fun a => by split_ifs; exact le_rfl; exact geomWeight_nonneg a) summable_geomWeight
  have hs2 : Summable (fun v : Fin L' → ℕ => if SafeTail v then wordWeight v else 0) :=
    summable_wordWeight_ite L' SafeTail
  have hprod := summable_prod_mul_nd (fun a => if 24 ≤ a then geomWeight a else 0)
    (fun v => if SafeTail v then wordWeight v else 0) hs1 hs2
    (fun a => by split_ifs; exact geomWeight_nonneg a; exact le_rfl)
    (fun v => by split_ifs; exact wordWeight_nonneg v; exact le_rfl)
  have hsum_all : Summable (fun p : ℕ × (Fin L' → ℕ) =>
      if IsStrictNonDipping (e p) then wordWeight (e p) else 0) :=
    (e.summable_iff).mpr (summable_wordWeight_ite (L' + 1) _)
  rw [← e.tsum_eq]
  calc (2 : ℝ)⁻¹ ^ 25 = (2 : ℝ)⁻¹ ^ 24 * (1 / 2 : ℝ) := by rw [pow_succ]; ring
    _ ≤ (∑' a : ℕ, if 24 ≤ a then geomWeight a else 0) *
        (∑' v : Fin L' → ℕ, if SafeTail v then wordWeight v else 0) := by
        rw [ha_prob]; exact mul_le_mul_of_nonneg_left hv_prob (by positivity)
    _ = ∑' p : ℕ × (Fin L' → ℕ),
          (if 24 ≤ p.1 then geomWeight p.1 else 0) * (if SafeTail p.2 then wordWeight p.2 else 0) :=
        hs1.tsum_mul_tsum hs2 hprod
    _ ≤ ∑' p : ℕ × (Fin L' → ℕ), if IsStrictNonDipping (e p) then wordWeight (e p) else 0 := by
        refine Summable.tsum_le_tsum (fun ⟨a, v⟩ => ?_) hprod hsum_all
        by_cases h1 : 24 ≤ a <;> by_cases h2 : SafeTail v
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (himp (a, v) ⟨h1, h2⟩)]
          change geomWeight a * wordWeight v ≤ wordWeight (Fin.cons a v)
          rw [wordWeight_cons]
        · rw [ite_eq_right h2, mul_zero]; split_ifs; exact wordWeight_nonneg _; exact le_rfl
        · rw [ite_eq_right h1, zero_mul]; split_ifs; exact wordWeight_nonneg _; exact le_rfl
        · rw [ite_eq_right h1, zero_mul]; split_ifs; exact wordWeight_nonneg _; exact le_rfl

/-- Exact `y = 1` preservation (`Wave 240C` Theorem 2A(4)):
`h_m_pure_nd m 1 = h_m m 1` identically for every `m ≥ 1`. -/
theorem h_m_pure_nd_one_eq {m : ℕ} (_hm : 1 ≤ m) :
    h_m_pure_nd m (1 : ZMod (3 ^ m)) = h_m m (1 : ZMod (3 ^ m)) := by
  unfold h_m_pure_nd h_m
  congr 1
  refine tsum_congr (fun u => ?_)
  by_cases hY : wordY m u = (1 : ZMod (3 ^ m))
  · have hnd : IsStrictNonDipping u := by
      intro i
      let v : Fin (i.val + 1) → ℕ := prefixWord (i.val + 1) i.isLt u
      have hvY : wordY (i.val + 1) v = ((1 : ℕ) : ZMod (3 ^ (i.val + 1))) := by
        have hp := proj3_wordY_prefix i.isLt u
        rw [hY, map_one] at hp
        simpa [v] using hp.symm
      have ⟨hodd, _, haff⟩ := backPreimage_spec (by decide : Odd 1) v hvY
      have hge1 : 1 ≤ backPreimage 1 v := by have := Nat.odd_iff.mp hodd; omega
      rw [prefixSum_eq_wordSum_prefixWord u i]
      change 3 ^ (i.val + 1) ≤ 2 ^ wordSum v
      have hmul : 3 ^ (i.val + 1) ≤ 3 ^ (i.val + 1) * backPreimage 1 v := Nat.le_mul_of_pos_right _ hge1
      omega
    rw [ite_eq_left ⟨hnd, hY⟩, ite_eq_left hY]
  · rw [ite_eq_right (fun h => hY h.2), ite_eq_right hY]

/-- Helper: residue-class count in `[0, N]` is at most `N / q + 1`. -/
private theorem card_mod_eq_le_nd (N q r : ℕ) :
    ((Finset.range (N + 1)).filter (fun c => c % q = r)).card ≤ N / q + 1 := by
  have hinj : Set.InjOn (fun c => c / q)
      (((Finset.range (N + 1)).filter (fun c => c % q = r) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hdiv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    dsimp only at hdiv
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod b q
    rw [ha.2] at h1; rw [hb.2] at h2; rw [hdiv] at h1
    omega
  have hmaps : Set.MapsTo (fun c => c / q)
      (((Finset.range (N + 1)).filter (fun c => c % q = r) : Finset ℕ) : Set ℕ)
      ((Finset.range (N / q + 1) : Finset ℕ) : Set ℕ) := by
    intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hc ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hc.1))
  calc ((Finset.range (N + 1)).filter (fun c => c % q = r)).card
      ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / q + 1 := Finset.card_range _

/-- **Pole-Kill Uniform Linear Bound (`Wave 240C` Theorem 2A(4), 100% Unconditional):**
Unlike unrestricted `h_m` (which grows as `(3/2)^m`), the Spitzer non-dipping density obeys
`h_m_nd m y ≤ (6 m + 1) * (B0_nd + 2) + 3` uniformly for all `m ≥ 1` and all `y : ZMod (3^m)`. -/
theorem theorem_nondipping_pole_kill_linear {m : ℕ} (hm : 1 ≤ m) (y : ZMod (3 ^ m)) :
    h_m_nd m y ≤ (6 * (m : ℝ) + 1) * (B0_nd + 2) + 3 := by
  have hB_pos : 0 < B0_nd + 2 := by linarith [B0_nd_pos]
  have hAmin_ex : ∃ A : ℕ, 3 ^ m ≤ 2 ^ A := ⟨6 * m, by
    calc 3 ^ m ≤ (2 ^ 6) ^ m := Nat.pow_le_pow_left (by decide) m
      _ = 2 ^ (6 * m) := by rw [← pow_mul]⟩
  let A_min : ℕ := Nat.find hAmin_ex
  have hAmin_spec : 3 ^ m ≤ 2 ^ A_min := Nat.find_spec hAmin_ex
  have hAmin_le : A_min ≤ 6 * m := Nat.find_min' hAmin_ex (by
    calc 3 ^ m ≤ (2 ^ 6) ^ m := Nat.pow_le_pow_left (by decide) m
      _ = 2 ^ (6 * m) := by rw [← pow_mul])
  -- Any `IsStrictNonDipping u` satisfies `A_min ≤ wordSum u`
  have hnd_ge_Amin : ∀ u : Fin m → ℕ, IsStrictNonDipping u → A_min ≤ wordSum u := by
    intro u hu
    have hlast := hu ⟨m - 1, by omega⟩
    have hpre : prefixSum u ⟨m - 1, by omega⟩ = wordSum u := by
      unfold prefixSum wordSum
      have : Finset.univ.filter (fun j : Fin m => j ≤ ⟨m - 1, by omega⟩) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
      rw [this]
    rw [show m - 1 + 1 = m by omega, hpre] at hlast
    exact Nat.find_min' hAmin_ex hlast
  -- Split into `wordSum u ≤ 6 * m` and `6 * m < wordSum u`
  have hsplit : h_m_nd m y ≤
      (3 : ℝ) ^ m * (∑' u : Fin m → ℕ,
        if wordSum u ≤ 6 * m ∧ IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0) +
      (3 : ℝ) ^ m * (∑' u : Fin m → ℕ, if 6 * m < wordSum u then wordWeight u else 0) := by
    unfold h_m_nd
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Summable.tsum_add (summable_wordWeight_ite m _) (summable_wordWeight_ite m _)]
    refine Summable.tsum_le_tsum (fun u => ?_) (summable_wordWeight_ite m _)
      ((summable_wordWeight_ite m _).add (summable_wordWeight_ite m _))
    by_cases h6 : wordSum u ≤ 6 * m <;> by_cases hG : IsNonDippingGood u ∧ wordY m u = y
    · rw [ite_eq_left hG, ite_eq_left ⟨h6, hG⟩, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_right (by omega)]; linarith
    · rw [ite_eq_left hG, ite_eq_right (fun h => h6 h.1), ite_eq_left (by omega)]; linarith
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_left (by omega)]
      linarith [wordWeight_nonneg u]
  have htail : (3 : ℝ) ^ m * (∑' u : Fin m → ℕ, if 6 * m < wordSum u then wordWeight u else 0) ≤ 1 :=
    (chernoff_six_bound m).trans (pow_le_one₀ (by norm_num) (by norm_num))
  -- Bound main part by summing over `A ∈ Finset.Icc A_min (6 * m)`
  let box := wordBox m (6 * m)
  have hmain_eq : (∑' u : Fin m → ℕ,
        if wordSum u ≤ 6 * m ∧ IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0) =
      ∑ A ∈ Finset.Icc A_min (6 * m),
        ∑ _u ∈ box.filter (fun u => wordSum u = A ∧ IsNonDippingGood u ∧ wordY m u = y),
          (2 : ℝ)⁻¹ ^ A := by
    rw [tsum_eq_sum (s := box) (fun u hu => ite_eq_right (fun h => hu (mem_wordBox_of_wordSum_le h.1)))]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := wordSum) (t := Finset.Icc A_min (6 * m))
      (fun u hu => by
        have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_Icc.mpr ⟨hnd_ge_Amin u h.2.1.1, h.1⟩)]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    have hfilt : (box.filter (fun u => wordSum u ≤ 6 * m ∧ IsNonDippingGood u ∧ wordY m u = y)).filter
        (fun u => wordSum u = A) =
        box.filter (fun u => wordSum u = A ∧ IsNonDippingGood u ∧ wordY m u = y) := by
      ext u; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hb, _, hG, hY⟩, hS⟩; exact ⟨hb, hS, hG, hY⟩
      · rintro ⟨hb, hS, hG, hY⟩
        have hA6 : A ≤ 6 * m := (Finset.mem_Icc.mp (by assumption)).2
        exact ⟨⟨hb, by omega, hG, hY⟩, hS⟩
    rw [hfilt]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    unfold wordWeight; rw [(Finset.mem_filter.mp hu).2.1]
  have hslice : ∀ A ∈ Finset.Icc A_min (6 * m),
      (3 : ℝ) ^ m * (∑ _u ∈ box.filter (fun u => wordSum u = A ∧ IsNonDippingGood u ∧ wordY m u = y),
        (2 : ℝ)⁻¹ ^ A) ≤ (B0_nd + 2) + (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A := by
    intro A _
    rw [Finset.sum_const, nsmul_eq_mul]
    let SA := box.filter (fun u => wordSum u = A ∧ IsNonDippingGood u ∧ wordY m u = y)
    let NA : ℕ := Nat.floor ((B0_nd + 2) * (2 : ℝ) ^ A)
    let rA : ℕ := ((2 : ZMod (3 ^ m)) ^ A * y).val
    have hinj : Set.InjOn wordC (SA : Set (Fin m → ℕ)) := by
      intro u hu v hv hC
      simp only [SA, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
      exact wordC_injective (hu.2.1.trans hv.2.1.symm) hC
    have hmaps : Set.MapsTo wordC (SA : Set (Fin m → ℕ))
        (((Finset.range (NA + 1)).filter (fun c => c % 3 ^ m = rA) : Finset ℕ) : Set ℕ) := by
      intro u hu
      simp only [SA, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hu ⊢
      obtain ⟨_, hSA, hGu, hYu⟩ := hu
      constructor
      · have hrbo : wordRbo u ≤ B0_nd + 2 := hGu.2
        have hCle : (wordC u : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ A := by
          unfold wordRbo at hrbo; rw [hSA] at hrbo
          have h1 := mul_le_mul_of_nonneg_right hrbo (show (0 : ℝ) ≤ (2 : ℝ) ^ A by positivity)
          have hc : (2 : ℝ)⁻¹ ^ A * (2 : ℝ) ^ A = 1 := by rw [← mul_pow]; norm_num
          linarith [show (wordC u : ℝ) * (2 : ℝ)⁻¹ ^ A * (2 : ℝ) ^ A = (wordC u : ℝ) by
            rw [mul_assoc, hc, mul_one]]
        exact Nat.lt_succ_of_le (Nat.le_floor hCle)
      · have hzeq := (wordY_eq_iff m u y).mp hYu
        rw [hSA] at hzeq
        have := congrArg ZMod.val hzeq
        rwa [ZMod.val_natCast] at this
    have hcard : SA.card ≤ NA / 3 ^ m + 1 :=
      (Finset.card_le_card_of_injOn wordC hmaps hinj).trans (card_mod_eq_le_nd NA (3 ^ m) rA)
    have hcard_real : (SA.card : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ A / (3 : ℝ) ^ m + 1 := by
      have h1 : (SA.card : ℝ) ≤ ((NA / 3 ^ m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((NA / 3 ^ m : ℕ) : ℝ) ≤ (NA : ℝ) / ((3 ^ m : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : (NA : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ A := Nat.floor_le (by positivity)
      have h4 : (NA : ℝ) / (3 : ℝ) ^ m ≤ (B0_nd + 2) * (2 : ℝ) ^ A / (3 : ℝ) ^ m :=
        div_le_div_of_nonneg_right h3 (by positivity)
      push_cast at h1 h2; linarith
    have hcancel : (3 : ℝ) ^ m * ((B0_nd + 2) * (2 : ℝ) ^ A / (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) = B0_nd + 2 := by
      have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ A ≠ 0 := by positivity
      rw [inv_pow]; field_simp
    calc (3 : ℝ) ^ m * ((SA.card : ℝ) * (2 : ℝ)⁻¹ ^ A)
        ≤ (3 : ℝ) ^ m * (((B0_nd + 2) * (2 : ℝ) ^ A / (3 : ℝ) ^ m + 1) * (2 : ℝ)⁻¹ ^ A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_real (by positivity)) (by positivity)
      _ = (3 : ℝ) ^ m * ((B0_nd + 2) * (2 : ℝ) ^ A / (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) +
          (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A := by ring
      _ = (B0_nd + 2) + (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A := by rw [hcancel]
  have hgeom : (3 : ℝ) ^ m * ∑ A ∈ Finset.Icc A_min (6 * m), (2 : ℝ)⁻¹ ^ A ≤ 2 := by
    have hsub : ∑ A ∈ Finset.Icc A_min (6 * m), (2 : ℝ)⁻¹ ^ A =
        (2 : ℝ)⁻¹ ^ A_min * ∑ k ∈ Finset.range (6 * m - A_min + 1), (2 : ℝ)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun A _ => A - A_min)
        (fun A hA => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hA; omega))
        (fun A₁ hA₁ A₂ hA₂ heq => by rw [Finset.mem_Icc] at hA₁ hA₂; omega)
        (fun k hk => ⟨A_min + k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by omega⟩)
        (fun A hA => by rw [Finset.mem_Icc] at hA; rw [← pow_add, Nat.add_sub_of_le hA.1])
    rw [hsub, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hle2 : ((2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1) ≤ 2 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) := by positivity
      have heq : ((2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
          2 * (1 - (2 : ℝ)⁻¹ ^ (6 * m - A_min + 1)) := by ring
      rw [heq]; linarith
    have h32 : (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A_min ≤ 1 := by
      have h1 : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ A_min := by exact_mod_cast hAmin_spec
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact h1
    calc (3 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ A_min * (((2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1)))
        = ((3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A_min) * (((2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1)) := by ring
      _ ≤ 1 * 2 := mul_le_mul h32 hle2 (by
          rw [show ((2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
            2 * (1 - (2 : ℝ)⁻¹ ^ (6 * m - A_min + 1)) by ring]
          have : (2 : ℝ)⁻¹ ^ (6 * m - A_min + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) (by norm_num)
      _ = 2 := one_mul 2
  have hcard_le : ((Finset.Icc A_min (6 * m)).card : ℝ) ≤ 6 * (m : ℝ) + 1 := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 6 * m + 1 - A_min ≤ 6 * m + 1)
  have hmain_le : (3 : ℝ) ^ m * (∑' u : Fin m → ℕ,
        if wordSum u ≤ 6 * m ∧ IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0) ≤
      (6 * (m : ℝ) + 1) * (B0_nd + 2) + 2 := by
    rw [hmain_eq, Finset.mul_sum]
    calc ∑ A ∈ Finset.Icc A_min (6 * m),
            (3 : ℝ) ^ m * ∑ _u ∈ box.filter (fun u => wordSum u = A ∧ IsNonDippingGood u ∧ wordY m u = y),
              (2 : ℝ)⁻¹ ^ A
        ≤ ∑ A ∈ Finset.Icc A_min (6 * m), ((B0_nd + 2) + (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ A) :=
          Finset.sum_le_sum hslice
      _ = ((Finset.Icc A_min (6 * m)).card : ℝ) * (B0_nd + 2) +
          (3 : ℝ) ^ m * ∑ A ∈ Finset.Icc A_min (6 * m), (2 : ℝ)⁻¹ ^ A := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (6 * (m : ℝ) + 1) * (B0_nd + 2) + 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_le hB_pos.le) hgeom
  linarith

/-! ## Section 2: Spitzer-Restricted Growing-Block Telescoping & Uniform Non-Dipping Floor -/

/-- Nested Spitzer non-dipping good prefix sets `G_k^{nd}`. -/
def goodG_nd (L₁ : ℕ) : (k : ℕ) → (Fin (L_seq L₁ k) → ℕ) → Prop
  | 0 => fun u => IsStrictNonDipping u ∧ inWindow L₁ u ∧ wordRbo u ≤ B0_nd
  | k + 1 => concatPred (goodG_nd L₁ k) (inWindow (ell_seq L₁ k))

theorem goodG_nd_inWindow {L₁ : ℕ} (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ) (hu : goodG_nd L₁ k u) :
    inWindow (L_seq L₁ k) u := by
  induction k with
  | zero => exact hu.2.1
  | succ k ih =>
    have hpre := ih (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u) hu.1
    have hsuf : inWindow (ell_seq L₁ k) (wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u) := hu.2
    have hrecon : Fin.append (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u)
        (wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u) = u :=
      (wordAppendEquiv (L_seq L₁ k) (ell_seq L₁ k)).right_inv u
    have hsum : wordSum u = wordSum (wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u) +
        wordSum (wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u) := by
      conv_lhs => rw [← hrecon]; exact wordSum_append _ _
    unfold inWindow at hpre hsuf ⊢
    change 9 * (L_seq L₁ k + ell_seq L₁ k) ≤ 5 * wordSum u ∧ 5 * wordSum u ≤ 11 * (L_seq L₁ k + ell_seq L₁ k)
    rw [hsum]; omega

theorem goodG_nd_rbo_sum_le {L₁ : ℕ} (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ) (hu : goodG_nd L₁ k u) :
    wordRbo u ≤ B0_nd + ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j := by
  induction k with
  | zero => simp [hu.2.2]
  | succ k ih =>
    set p := wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u
    set s := wordSuffix (L_seq L₁ k) (ell_seq L₁ k) u
    have hrecon : Fin.append p s = u := (wordAppendEquiv (L_seq L₁ k) (ell_seq L₁ k)).right_inv u
    have hrbo : wordRbo u = wordRbo p + ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum p) * wordRbo s := by
      conv_lhs => rw [← hrecon]; exact wordRbo_append p s
    have hih := ih p hu.1
    have hstep := rbo_tail_step_le (goodG_nd_inWindow k p hu.1).1 s
    calc wordRbo u = wordRbo p + ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum p) * wordRbo s := hrbo
      _ ≤ (B0_nd + ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j) + (9 / 10 : ℝ) ^ L_seq L₁ k :=
          add_le_add hih hstep
      _ = B0_nd + ∑ j ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ L_seq L₁ j := by
          rw [Finset.sum_range_succ]; ring

theorem goodG_nd_bounds {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ) (u : Fin (L_seq L₁ k) → ℕ)
    (hu : goodG_nd L₁ k u) :
    Amin_seq L₁ k ≤ wordSum u ∧ wordSum u ≤ Amax_seq L₁ k ∧ wordRbo u ≤ B0_nd + 1 := by
  have hwin := goodG_nd_inWindow k u hu
  unfold inWindow at hwin
  refine ⟨by unfold Amin_seq; omega, by unfold Amax_seq; omega, ?_⟩
  have hsum_le : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j ≤ 1 := by
    have hterm : ∀ j ∈ Finset.range k, (9 / 10 : ℝ) ^ L_seq L₁ j ≤ (9 / 10 : ℝ) ^ (2000 + j) := by
      intro j _
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by have := L_seq_ge_add hL j; omega)
    have hgeom : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ (2000 + j) ≤ 10 * (9 / 10 : ℝ) ^ 2000 := by
      have hpull : ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ (2000 + j) =
          (9 / 10 : ℝ) ^ 2000 * ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => pow_add _ _ _)
      rw [hpull, geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
      have hle10 : ((9 / 10 : ℝ) ^ k - 1) / ((9 / 10 : ℝ) - 1) ≤ 10 := by
        have : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ k := by positivity
        rw [show ((9 / 10 : ℝ) ^ k - 1) / ((9 / 10 : ℝ) - 1) = 10 * (1 - (9 / 10 : ℝ) ^ k) by ring]
        linarith
      calc (9 / 10 : ℝ) ^ 2000 * (((9 / 10 : ℝ) ^ k - 1) / (9 / 10 - 1))
          ≤ (9 / 10 : ℝ) ^ 2000 * 10 := mul_le_mul_of_nonneg_left hle10 (by positivity)
        _ = 10 * (9 / 10 : ℝ) ^ 2000 := mul_comm _ _
    have h10 : 10 * (9 / 10 : ℝ) ^ 2000 ≤ 1 := by
      have h5 : (9 / 10 : ℝ) ^ 5 ≤ 6 / 10 := by norm_num
      have h25 : (9 / 10 : ℝ) ^ 25 ≤ 1 / 10 := by
        calc (9 / 10 : ℝ) ^ 25 = ((9 / 10 : ℝ) ^ 5) ^ 5 := by rw [← pow_mul]
          _ ≤ (6 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
          _ ≤ 1 / 10 := by norm_num
      calc 10 * (9 / 10 : ℝ) ^ 2000 ≤ 10 * (9 / 10 : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by norm_num)
        _ ≤ 1 := by linarith
    exact (Finset.sum_le_sum hterm).trans (hgeom.trans h10)
  linarith [goodG_nd_rbo_sum_le k u hu]

/-- Helper: every `goodG_nd L₁ k` word is already `IsStrictNonDipping`. -/
theorem goodG_nd_strictNonDipping {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ)
    (u : Fin (L_seq L₁ k) → ℕ) (hu : goodG_nd L₁ k u) :
    IsStrictNonDipping u := by
  induction k with
  | zero => exact hu.1
  | succ k ih =>
    intro i
    have hpre_eq : wordPrefix (L_seq L₁ k) (ell_seq L₁ k) u =
        prefixWord (L_seq L₁ k) (by rw [L_seq_succ]; omega) u := by ext j; rfl
    have hpre_good : goodG_nd L₁ k (prefixWord (L_seq L₁ k) (by rw [L_seq_succ]; omega) u) := by
      rw [← hpre_eq]; exact hu.1
    by_cases hlt : i.val < L_seq L₁ k
    · have hih := ih _ hpre_good ⟨i.val, hlt⟩
      rwa [prefixSum_prefixWord] at hih
    · have hAmin := (goodG_nd_bounds hL k _ hpre_good).1
      have hi_le : i.val + 1 ≤ L_seq L₁ k + m_seq L₁ k := by
        have hi : i.val < L_seq L₁ (k + 1) := i.isLt
        have hsucc := L_seq_succ L₁ k
        unfold m_seq; omega
      have hS_le : wordSum (prefixWord (L_seq L₁ k) (by rw [L_seq_succ]; omega) u) ≤ prefixSum u i := by
        rw [prefixSum_eq_wordSum_prefixWord u i]
        unfold wordSum prefixWord
        have h1 : ∑ j : Fin (L_seq L₁ k), (u ⟨j.val, lt_of_lt_of_le j.isLt (by rw [L_seq_succ]; omega)⟩ + 1) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (i.val + 1) => j.val < L_seq L₁ k),
              (u ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩ + 1) := by
          refine Finset.sum_nbij (fun j : Fin (L_seq L₁ k) => (⟨j.val, by omega⟩ : Fin (i.val + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _; simp [j.isLt]
          · intro j₁ _ j₂ _ h; ext; simpa using congrArg Fin.val h
          · intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc 3 ^ (i.val + 1) ≤ 3 ^ (L_seq L₁ k + m_seq L₁ k) := Nat.pow_le_pow_right (by decide) hi_le
        _ ≤ 2 ^ Amin_seq L₁ k := three_pow_le_two_pow_Amin L₁ k
        _ ≤ 2 ^ prefixSum u i := Nat.pow_le_pow_right (by decide) (hAmin.trans hS_le)

/-- **Deterministic Buffer Immunity (`Wave 240C` Lemma 2.2(1)):**
If `L_k ≤ N ≤ L_k + m_k` and the length-`L_k` prefix of `w : Fin N → ℕ` lies in `goodG_nd L₁ k`,
then `w` is deterministically `IsNonDippingGood` (`IsStrictNonDipping w ∧ wordRbo w ≤ B0_nd + 2`). -/
theorem deterministic_buffer_immunity {L₁ : ℕ} (hL : 2000 ≤ L₁) (k N : ℕ)
    (hlo : L_seq L₁ k ≤ N) (hhi : N ≤ L_seq L₁ k + m_seq L₁ k)
    (w : Fin N → ℕ) (hw : goodG_nd L₁ k (prefixWord (L_seq L₁ k) hlo w)) :
    IsNonDippingGood w := by
  set u := prefixWord (L_seq L₁ k) hlo w
  have hu_nd := goodG_nd_strictNonDipping hL k u hw
  have hu_bds := goodG_nd_bounds hL k u hw
  have hu_win := goodG_nd_inWindow k u hw
  constructor
  · intro i
    by_cases hlt : i.val < L_seq L₁ k
    · have h1 := hu_nd ⟨i.val, hlt⟩
      rwa [prefixSum_prefixWord] at h1
    · have hi_le : i.val + 1 ≤ L_seq L₁ k + m_seq L₁ k := by have := i.isLt; omega
      have hS_le : wordSum u ≤ prefixSum w i := by
        rw [prefixSum_eq_wordSum_prefixWord w i]
        unfold u wordSum prefixWord
        have h1 : ∑ j : Fin (L_seq L₁ k), (w ⟨j.val, lt_of_lt_of_le j.isLt hlo⟩ + 1) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (i.val + 1) => j.val < L_seq L₁ k),
              (w ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩ + 1) := by
          refine Finset.sum_nbij (fun j : Fin (L_seq L₁ k) => (⟨j.val, by omega⟩ : Fin (i.val + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _; simp [j.isLt]
          · intro j₁ _ j₂ _ h; ext; simpa using congrArg Fin.val h
          · intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc 3 ^ (i.val + 1) ≤ 3 ^ (L_seq L₁ k + m_seq L₁ k) := Nat.pow_le_pow_right (by decide) hi_le
        _ ≤ 2 ^ Amin_seq L₁ k := three_pow_le_two_pow_Amin L₁ k
        _ ≤ 2 ^ prefixSum w i := Nat.pow_le_pow_right (by decide) (hu_bds.1.trans hS_le)
  · -- Uniform `rbo` bound via tail contraction `(3^{L_k} 2^{-S(u)}) * (3/2)^{N - L_k} ≤ 1`
    set v := suffixWord (L_seq L₁ k) hlo w
    have hrbo_split : wordRbo w = wordRbo u + ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * wordRbo v := by
      have hsplit : L_seq L₁ k + (N - L_seq L₁ k) = N := Nat.add_sub_of_le hlo
      rw [wordRbo_eq_sum, wordRbo_eq_sum, wordRbo_eq_sum]
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => j.val < L_seq L₁ k))
          (Finset.univ.filter (fun j : Fin N => ¬ (j.val < L_seq L₁ k))) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
      have hunion : Finset.univ.filter (fun j : Fin N => j.val < L_seq L₁ k) ∪
          Finset.univ.filter (fun j : Fin N => ¬ (j.val < L_seq L₁ k)) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · symm
        refine Finset.sum_nbij (fun i : Fin (L_seq L₁ k) => (⟨i.val, lt_of_lt_of_le i.isLt hlo⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro i _; simp [i.isLt]
        · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro i _; rw [prefixSum_prefixWord hlo w i]
      · rw [Finset.mul_sum]; symm
        refine Finset.sum_nbij (fun j : Fin (N - L_seq L₁ k) => (⟨L_seq L₁ k + j.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val - L_seq L₁ k, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
        · intro j _
          have hpre_j : prefixSum w ⟨L_seq L₁ k + j.val, by omega⟩ = wordSum u + prefixSum v j := by
            rw [prefixSum_eq_wordSum_prefixWord w ⟨L_seq L₁ k + j.val, by omega⟩,
              prefixSum_eq_wordSum_prefixWord v j]
            -- Direct sum split over `Fin (L_seq L₁ k + j.val + 1)`
            unfold wordSum u v prefixWord suffixWord
            have hd2 : Disjoint (Finset.univ.filter (fun t : Fin (L_seq L₁ k + j.val + 1) => t.val < L_seq L₁ k))
                (Finset.univ.filter (fun t : Fin (L_seq L₁ k + j.val + 1) => ¬ (t.val < L_seq L₁ k))) := by
              rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2 h1
            have hu2 : Finset.univ.filter (fun t : Fin (L_seq L₁ k + j.val + 1) => t.val < L_seq L₁ k) ∪
                Finset.univ.filter (fun t : Fin (L_seq L₁ k + j.val + 1) => ¬ (t.val < L_seq L₁ k)) = Finset.univ := by
              ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Classical.em _
            rw [← hu2, Finset.sum_union hd2]
            congr 1
            · symm
              refine Finset.sum_nbij (fun t : Fin (L_seq L₁ k) => (⟨t.val, by omega⟩ : Fin (L_seq L₁ k + j.val + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro t _; simp [t.isLt]
              · intro t₁ _ t₂ _ h; ext; simpa using congrArg Fin.val h
              · intro t ht
                simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ht
                exact ⟨⟨t.val, ht⟩, Finset.mem_univ _, by ext; rfl⟩
            · symm
              refine Finset.sum_nbij (fun t : Fin (j.val + 1) => (⟨L_seq L₁ k + t.val, by omega⟩ : Fin (L_seq L₁ k + j.val + 1))) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · intro t₁ _ t₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
              · intro t ht
                simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ht
                exact ⟨⟨t.val - L_seq L₁ k, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
          rw [hpre_j, pow_add, pow_add]; ring
    have htail_le : ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * wordRbo v ≤ 1 := by
      have hv_le : wordRbo v ≤ (3 / 2 : ℝ) ^ (N - L_seq L₁ k) := wordRbo_universal_le v
      have h8 : 8 * (N - L_seq L₁ k) ≤ L_seq L₁ k := by
        have := eight_m_seq_le L₁ k; omega
      have h40 : (((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (N - L_seq L₁ k)) ^ 40 ≤ 1 := by
        have hS40 : 72 * L_seq L₁ k ≤ 40 * wordSum u := by unfold inWindow at hu_win; omega
        have hN40 : 40 * (N - L_seq L₁ k) ≤ 5 * L_seq L₁ k := by omega
        have hpow2 : (2 : ℝ)⁻¹ ^ (40 * wordSum u) ≤ (2 : ℝ)⁻¹ ^ (72 * L_seq L₁ k) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hS40
        have hpow32 : (3 / 2 : ℝ) ^ (40 * (N - L_seq L₁ k)) ≤ (3 / 2 : ℝ) ^ (5 * L_seq L₁ k) :=
          pow_le_pow_right₀ (by norm_num) hN40
        have hnum : (3 : ℝ) ^ 40 * (2 : ℝ)⁻¹ ^ 72 * (3 / 2 : ℝ) ^ 5 ≤ 1 := by norm_num
        calc (((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (N - L_seq L₁ k)) ^ 40
            = (3 : ℝ) ^ (40 * L_seq L₁ k) * (2 : ℝ)⁻¹ ^ (40 * wordSum u) *
                (3 / 2 : ℝ) ^ (40 * (N - L_seq L₁ k)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              congr 1; congr 1
              · rw [mul_comm]
              · rw [mul_comm]
              · rw [mul_comm]
          _ ≤ (3 : ℝ) ^ (40 * L_seq L₁ k) * (2 : ℝ)⁻¹ ^ (72 * L_seq L₁ k) * (3 / 2 : ℝ) ^ (5 * L_seq L₁ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hpow32 (by positivity) (by positivity)
          _ = ((3 : ℝ) ^ 40 * (2 : ℝ)⁻¹ ^ 72 * (3 / 2 : ℝ) ^ 5) ^ L_seq L₁ k := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ 1 ^ L_seq L₁ k := pow_le_pow_left₀ (by positivity) hnum _
          _ = 1 := one_pow _
      have h1 : ((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (N - L_seq L₁ k) ≤ 1 := by
        have h40' : (((3 : ℝ) ^ L_seq L₁ k * (2 : ℝ)⁻¹ ^ wordSum u) * (3 / 2 : ℝ) ^ (N - L_seq L₁ k)) ^ 40 ≤ 1 ^ 40 := by
          simpa using h40
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 40 ≠ 0)).mp h40'
      exact (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans h1
    linarith [hu_bds.2.2]

private theorem tsum_ite_congr_dec_nd {α : Type*} {P : α → Prop} {d₁ d₂ : DecidablePred P} (f : α → ℝ) :
    (∑' a, @ite ℝ (P a) (d₁ a) (f a) 0) = (∑' a, @ite ℝ (P a) (d₂ a) (f a) 0) :=
  tsum_congr (fun a => by by_cases h : P a <;> simp [h])

/-- Base-block survival probability for `goodG_nd L₁ 0`: at least `2^{-26}` for `L₁ ≥ 10000`. -/
theorem prob_goodG_nd_zero_ge {L₁ : ℕ} (hL : 10000 ≤ L₁) :
    (2 : ℝ)⁻¹ ^ 26 ≤ ∑' u : Fin L₁ → ℕ, if goodG_nd L₁ 0 u then wordWeight u else 0 := by
  have hcomp : ∀ u : Fin L₁ → ℕ,
      (if IsStrictNonDipping u then wordWeight u else 0) ≤
        (if goodG_nd L₁ 0 u then wordWeight u else 0) +
        (if ¬ inWindow L₁ u then wordWeight u else 0) +
        (if B0_nd < wordRbo u then wordWeight u else 0) := by
    intro u
    unfold goodG_nd
    by_cases h0 : IsStrictNonDipping u <;> by_cases h1 : inWindow L₁ u <;> by_cases h2 : wordRbo u ≤ B0_nd
    · rw [ite_eq_left h0, ite_eq_left ⟨h0, h1, h2⟩, ite_eq_right (not_not.mpr h1), ite_eq_right (not_lt.mpr h2)]
      linarith
    · rw [ite_eq_left h0, ite_eq_right (fun h => h2 h.2.2), ite_eq_right (not_not.mpr h1), ite_eq_left (lt_of_not_ge h2)]
      linarith
    · rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2.1), ite_eq_left h1]
      split_ifs <;> linarith [wordWeight_nonneg u]
    · rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2.1), ite_eq_left h1, ite_eq_left (lt_of_not_ge h2)]
      linarith [wordWeight_nonneg u]
    · rw [ite_eq_right h0]; apply add_nonneg (add_nonneg _ _) _ <;> (split_ifs <;> first | exact wordWeight_nonneg u | exact le_rfl)
    · rw [ite_eq_right h0]; apply add_nonneg (add_nonneg _ _) _ <;> (split_ifs <;> first | exact wordWeight_nonneg u | exact le_rfl)
    · rw [ite_eq_right h0]; apply add_nonneg (add_nonneg _ _) _ <;> (split_ifs <;> first | exact wordWeight_nonneg u | exact le_rfl)
    · rw [ite_eq_right h0]; apply add_nonneg (add_nonneg _ _) _ <;> (split_ifs <;> first | exact wordWeight_nonneg u | exact le_rfl)
  have hsND := summable_wordWeight_ite L₁ (fun u : Fin L₁ → ℕ => IsStrictNonDipping u)
  have hsG := summable_wordWeight_ite L₁ (fun u : Fin L₁ → ℕ => goodG_nd L₁ 0 u)
  have hsW := summable_wordWeight_ite L₁ (fun u : Fin L₁ → ℕ => ¬ inWindow L₁ u)
  have hsR := summable_wordWeight_ite L₁ (fun u : Fin L₁ → ℕ => B0_nd < wordRbo u)
  have h1 : (2 : ℝ)⁻¹ ^ 25 ≤
      (∑' u : Fin L₁ → ℕ, if goodG_nd L₁ 0 u then wordWeight u else 0) +
      (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) +
      (∑' u : Fin L₁ → ℕ, if B0_nd < wordRbo u then wordWeight u else 0) := by
    calc (2 : ℝ)⁻¹ ^ 25 ≤ ∑' u : Fin L₁ → ℕ, if IsStrictNonDipping u then wordWeight u else 0 :=
          prob_strictNonDipping_ge (by omega)
      _ ≤ ∑' u : Fin L₁ → ℕ,
            (((if goodG_nd L₁ 0 u then wordWeight u else 0) +
              (if ¬ inWindow L₁ u then wordWeight u else 0)) +
              (if B0_nd < wordRbo u then wordWeight u else 0)) :=
          Summable.tsum_le_tsum hcomp hsND ((hsG.add hsW).add hsR)
      _ = _ := by rw [Summable.tsum_add (hsG.add hsW) hsR, Summable.tsum_add hsG hsW]
  have hW_le : (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) ≤ (2 : ℝ)⁻¹ ^ 25 / 4 := by
    have hpow : (24 / 25 : ℝ) ^ (L₁ / 5) ≤ (2 : ℝ)⁻¹ ^ 30 := by
      have h5 : (24 / 25 : ℝ) ^ 5 ≤ 82 / 100 := by norm_num
      have h20 : (24 / 25 : ℝ) ^ 20 ≤ 1 / 2 := by
        calc (24 / 25 : ℝ) ^ 20 = ((24 / 25 : ℝ) ^ 5) ^ 4 := by rw [← pow_mul]
          _ ≤ (82 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h5 4
          _ ≤ 1 / 2 := by norm_num
      have h2000 : (24 / 25 : ℝ) ^ 2000 ≤ (1 / 2 : ℝ) ^ 100 := by
        calc (24 / 25 : ℝ) ^ 2000 = ((24 / 25 : ℝ) ^ 20) ^ 100 := by rw [← pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ 100 := pow_le_pow_left₀ (by positivity) h20 100
      calc (24 / 25 : ℝ) ^ (L₁ / 5) ≤ (24 / 25 : ℝ) ^ 2000 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ ≤ (1 / 2 : ℝ) ^ 100 := h2000
        _ ≤ (2 : ℝ)⁻¹ ^ 30 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hprob : (∑' u : Fin L₁ → ℕ, if ¬ inWindow L₁ u then wordWeight u else 0) ≤
        6 * (24 / 25 : ℝ) ^ (L₁ / 5) :=
      (tsum_ite_congr_dec_nd wordWeight).trans_le (prob_not_inWindow_le L₁)
    have h6 : 6 * (2 : ℝ)⁻¹ ^ 30 ≤ (2 : ℝ)⁻¹ ^ 25 / 4 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 6)]
  have hR_le : (∑' u : Fin L₁ → ℕ, if B0_nd < wordRbo u then wordWeight u else 0) ≤ (2 : ℝ)⁻¹ ^ 25 / 4 := by
    have hden : (1 / 11 : ℝ) ≤ 2 * Real.sqrt 2 - 1 - Real.sqrt 3 := by
      have h2 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h3 : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hinv : (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ ≤ 11 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hmark : (∑' u : Fin L₁ → ℕ, if B0_nd < wordRbo u then wordWeight u else 0) ≤
        (Real.sqrt B0_nd)⁻¹ * (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ :=
      (tsum_ite_congr_dec_nd wordWeight).trans_le (prob_rbo_gt_le L₁ B0_nd_pos)
    rw [sqrt_B0_nd] at hmark
    have hcalc : (44 * (2 : ℝ) ^ 25)⁻¹ * 11 = (2 : ℝ)⁻¹ ^ 25 / 4 := by rw [inv_pow]; field_simp; ring
    calc (∑' u : Fin L₁ → ℕ, if B0_nd < wordRbo u then wordWeight u else 0)
        ≤ (44 * (2 : ℝ) ^ 25)⁻¹ * (2 * Real.sqrt 2 - 1 - Real.sqrt 3)⁻¹ := hmark
      _ ≤ (44 * (2 : ℝ) ^ 25)⁻¹ * 11 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (2 : ℝ)⁻¹ ^ 25 / 4 := hcalc
  have hhalf : (2 : ℝ)⁻¹ ^ 26 = (2 : ℝ)⁻¹ ^ 25 / 2 := by rw [pow_succ]; ring
  linarith

private theorem card_units_zmod_pow_three_nd {p : ℕ} (hp : 1 ≤ p) :
    (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)).card = 2 * 3 ^ (p - 1) := by
  have hpow : 3 ^ p = 3 * 3 ^ (p - 1) := by
    cases p with
    | zero => omega
    | succ p' => rw [Nat.add_sub_cancel, pow_succ']
  have hdvd_card : (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val)).card = 3 ^ (p - 1) := by
    have hbij : Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val) =
        (Finset.range (3 ^ (p - 1))).image (fun k => ((3 * k : ℕ) : ZMod (3 ^ p))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h3
        refine ⟨x.val / 3, ?_, ?_⟩
        · have hxlt : x.val < 3 * 3 ^ (p - 1) := hpow ▸ ZMod.val_lt x; omega
        · rw [Nat.mul_div_cancel' h3, ZMod.natCast_zmod_val]
      · rintro ⟨k, hk, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact dvd_mul_right 3 k
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have htot : (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val)).card +
      (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)).card = 3 ^ p := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val))
        (Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
    have hunion : Finset.univ.filter (fun x : ZMod (3 ^ p) => 3 ∣ x.val) ∪
        Finset.univ.filter (fun x : ZMod (3 ^ p) => ¬ 3 ∣ x.val) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  omega

theorem exists_base_cylinder_nd {L₁ : ℕ} (hL : 10000 ≤ L₁) :
    ∃ z₀ : ZMod (3 ^ (L₁ + r_seq L₁ 0)),
      ¬ 3 ∣ z₀.val ∧ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 26 ≤ h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) z₀ := by
  set p₀ := L₁ + r_seq L₁ 0
  have hp₀ : 1 ≤ p₀ := by omega
  set U := Finset.univ.filter (fun x : ZMod (3 ^ p₀) => ¬ 3 ∣ x.val)
  have hUcard : U.card = 2 * 3 ^ (p₀ - 1) := card_units_zmod_pow_three_nd hp₀
  have hsum_all : (2 : ℝ)⁻¹ ^ 26 * (3 : ℝ) ^ p₀ ≤
      ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x := by
    have h1 := h_res_sum_eq L₁ (r_seq L₁ 0) (goodG_nd L₁ 0)
    have h2 := prob_goodG_nd_zero_ge hL
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ p₀ := by positivity
    have h3eq : ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x =
        (3 : ℝ) ^ p₀ * ∑' u : Fin L₁ → ℕ, if goodG_nd L₁ 0 u then wordWeight u else 0 := by
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ h3pos.ne', one_mul]
    rw [h3eq]; nlinarith
  have hsum_U : ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x =
      ∑ x : ZMod (3 ^ p₀), h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x := by
    refine Finset.sum_subset (Finset.subset_univ U) (fun x _ hx => ?_)
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact h_res_zero_mod_three hp₀ (goodG_nd L₁ 0) hx
  by_contra hall; push Not at hall
  have hlt : ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x <
      (U.card : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 26) := by
    have hne : U.Nonempty := by rw [← Finset.card_pos, hUcard]; positivity
    calc ∑ x ∈ U, h_res L₁ (r_seq L₁ 0) (goodG_nd L₁ 0) x
        < ∑ _x ∈ U, ((3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 26) :=
          Finset.sum_lt_sum_of_nonempty hne (fun x hx => hall x (Finset.mem_filter.mp hx).2)
      _ = (U.card : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 26) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow : (3 : ℝ) ^ p₀ = 3 * (3 : ℝ) ^ (p₀ - 1) := by
    have : p₀ = (p₀ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hUcast : (U.card : ℝ) = 2 * (3 : ℝ) ^ (p₀ - 1) := by exact_mod_cast hUcard
  rw [hsum_U] at hlt; rw [hUcast] at hlt; rw [hpow] at hsum_all
  linarith

private theorem bernoulli_decay_nd (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n ≤ 48 * (49 / 50 : ℝ) ^ n := by
  have hbern : 1 + (n : ℝ) * (1 / 48 : ℝ) ≤ (1 + (1 / 48 : ℝ)) ^ n :=
    one_add_mul_le_pow (by norm_num) n
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 48 * (49 / 48 : ℝ) ^ n := by
    push_cast
    rw [show (1 : ℝ) + 1 / 48 = 49 / 48 by norm_num] at hbern; linarith
  calc ((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n
      ≤ (48 * (49 / 48 : ℝ) ^ n) * (24 / 25 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 48 * ((49 / 48 : ℝ) * (24 / 25 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = 48 * (49 / 50 : ℝ) ^ n := by norm_num

private theorem zmod_cast_val_eq_nd {N₁ N₂ : ℕ} (h : N₁ = N₂) (x : ZMod (3 ^ N₁)) :
    (cast (by rw [h]) x : ZMod (3 ^ N₂)).val = x.val := by subst h; rfl

private theorem zmod_cast_cast_eq_nd {N₁ N₂ : ℕ} (h₁ : N₁ = N₂) (h₂ : N₂ = N₁) (x : ZMod (3 ^ N₁)) :
    (cast (by rw [h₂]) (cast (by rw [h₁]) x : ZMod (3 ^ N₂)) : ZMod (3 ^ N₁)) = x := by subst h₁; rfl

/-- One-step telescoping bound for `goodG_nd` (identical mechanism to `telescoping_step_bound`). -/
theorem telescoping_step_bound_nd {C : ℝ} (hC : 0 ≤ C)
    (h_tao : ∀ m n : ℕ, 1 ≤ m → m ≤ n → oscL1 m n ≤ C / (m : ℝ) ^ 3)
    {L₁ : ℕ} (hL : 2000 ≤ L₁) (k : ℕ)
    (x : ZMod (3 ^ (L_seq L₁ (k + 1) + r_seq L₁ (k + 1)))) :
    let x' : ZMod (3 ^ (L_seq L₁ k + m_seq L₁ k)) := cast (by rw [L_seq_succ, m_seq, add_assoc]) x
    h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x') -
      h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x ≤
      ((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k +
      ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by
  intro x'
  have hB1 : 0 ≤ B0_nd + 1 := by linarith [B0_nd_pos]
  have hB3 : 0 ≤ B0_nd + 3 := by linarith [B0_nd_pos]
  have hcast_back : (cast (by rw [m_seq, add_assoc]) x' :
      ZMod (3 ^ (L_seq L₁ k + ell_seq L₁ k + r_seq L₁ (k + 1)))) = x :=
    zmod_cast_cast_eq_nd (by rw [L_seq_succ, m_seq, add_assoc]) (by rw [L_seq_succ, m_seq, add_assoc]) x
  have hdecomp : h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x') -
      h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x =
      -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
        h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x')) +
      (h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x) := by ring
  rw [hdecomp]
  have hLk_ge : 2000 ≤ L_seq L₁ k := hL.trans (L_seq_ge_base k)
  have hA : Amin_seq L₁ k ≤ Amax_seq L₁ k := by unfold Amin_seq Amax_seq; omega
  have h32 : 3 ^ (L_seq L₁ k + m_seq L₁ k) ≤ 2 ^ Amin_seq L₁ k := three_pow_le_two_pow_Amin L₁ k
  have hG : ∀ u, goodG_nd L₁ k u → Amin_seq L₁ k ≤ wordSum u ∧ wordSum u ≤ Amax_seq L₁ k ∧
      wordRbo u ≤ B0_nd + 1 := fun u hu => goodG_nd_bounds hL k u hu
  have hcoeff : 2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (B0_nd + 1) ≤
      (B0_nd + 3) * (L_seq L₁ k : ℝ) := by
    have hdiff : Amax_seq L₁ k - Amin_seq L₁ k + 1 ≤ L_seq L₁ k := by unfold Amax_seq Amin_seq; omega
    have hdiff_r : ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) ≤ (L_seq L₁ k : ℝ) := by exact_mod_cast hdiff
    have hLk_r : (1 : ℝ) ≤ (L_seq L₁ k : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_seq L₁ k)
    nlinarith
  have hI : -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
        h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x')) ≤
      ((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
    have h1 := h_res_sub_coarse_eq (r_seq_le_m_seq L₁ k) (goodG_nd L₁ k) x'
    have h2 := lemma_2_1_L1_to_Linf hB1 hA h32 (goodG_nd L₁ k) hG x'
      (fun z₂ => h_m (m_seq L₁ k) z₂ - h_m (r_seq L₁ k) (ZMod.cast z₂))
    have hosc := h_tao (r_seq L₁ k) (m_seq L₁ k) (r_seq_pos hL k) (r_seq_le_m_seq L₁ k)
    have hrk_pos : (0 : ℝ) < (r_seq L₁ k : ℝ) := by exact_mod_cast r_seq_pos hL k
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
    have hinv_r : (L_seq L₁ k : ℝ) / (r_seq L₁ k : ℝ) ^ 3 ≤ 25 ^ 3 / (L_seq L₁ k : ℝ) ^ 2 := by
      have h25r : (L_seq L₁ k : ℝ) ≤ 25 * (r_seq L₁ k : ℝ) := by exact_mod_cast L_seq_le_25_r_seq hL k
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcube : (L_seq L₁ k : ℝ) ^ 3 ≤ (25 * (r_seq L₁ k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h25r 3
      nlinarith
    have hinv_L : (1 : ℝ) / (L_seq L₁ k : ℝ) ^ 2 ≤
        ((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
      have hgeom := L_seq_geom hL k
      have hsq : ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) ^ 2 ≤ (L_seq L₁ k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgeom 2
      calc (1 : ℝ) / (L_seq L₁ k : ℝ) ^ 2
          ≤ (1 : ℝ) / ((L₁ : ℝ) * (26 / 25 : ℝ) ^ k) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ = ((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            have hcancel : ((26 / 25 : ℝ) ^ 2) ^ k * ((25 / 26 : ℝ) ^ 2) ^ k = 1 := by
              rw [← mul_pow, ← mul_pow]; norm_num
            have h1 : ((26 / 25 : ℝ) ^ 2) ^ k ≠ 0 := by positivity
            have h2 : (L₁ : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp; linarith [hcancel]
    calc -(h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
            h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x'))
        ≤ |h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
            h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) (ZMod.cast x')| := neg_le_abs _
      _ ≤ (2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (B0_nd + 1)) * oscL1 (r_seq L₁ k) (m_seq L₁ k) := by
            rw [h1]; exact h2
      _ ≤ ((B0_nd + 3) * (L_seq L₁ k : ℝ)) * (C / (r_seq L₁ k : ℝ) ^ 3) :=
            mul_le_mul hcoeff hosc (by unfold oscL1; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
              (by positivity)
      _ = (B0_nd + 3) * C * ((L_seq L₁ k : ℝ) / (r_seq L₁ k : ℝ) ^ 3) := by ring
      _ ≤ (B0_nd + 3) * C * (25 ^ 3 / (L_seq L₁ k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinv_r (by positivity)
      _ = (B0_nd + 3) * 25 ^ 3 * C * (1 / (L_seq L₁ k : ℝ) ^ 2) := by ring
      _ ≤ (B0_nd + 3) * 25 ^ 3 * C * (((1 : ℝ) / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left hinv_L (by positivity)
      _ = ((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ k := by ring
  have hII : h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x ≤
      ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by
    have h1 := h_res_sub_concat_eq (L_seq L₁ k) (ell_seq L₁ k) (r_seq L₁ (k + 1))
      (goodG_nd L₁ k) (inWindow (ell_seq L₁ k)) x'
    have h1' : h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
        h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x =
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k), W_kernel (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' z₂ *
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ := by
      change h_res (L_seq L₁ k) (ell_seq L₁ k + r_seq L₁ (k + 1)) (goodG_nd L₁ k) x' -
          h_res (L_seq L₁ k + ell_seq L₁ k) (r_seq L₁ (k + 1)) (concatPred (goodG_nd L₁ k) (inWindow (ell_seq L₁ k))) x = _
      rw [← hcast_back]; exact h1
    have h2 := lemma_2_1_L1_to_Linf hB1 hA h32 (goodG_nd L₁ k) hG x'
      (fun z₂ => h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂)
    have habs_eq : ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
        |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂| =
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ :=
      Finset.sum_congr rfl (fun z₂ _ => abs_of_nonneg (h_res_nonneg _ _ _ _))
    have hL1_bad : ((3 : ℝ) ^ m_seq L₁ k)⁻¹ *
        ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
          |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂| ≤
        6 * (24 / 25 : ℝ) ^ (ell_seq L₁ k / 5) := by
      rw [habs_eq]
      change ((3 : ℝ) ^ (ell_seq L₁ k + r_seq L₁ (k + 1)))⁻¹ *
        ∑ z₂ : ZMod (3 ^ (ell_seq L₁ k + r_seq L₁ (k + 1))),
          h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂ ≤ _
      rw [h_res_sum_eq]
      exact (tsum_ite_congr_dec_nd (d₂ := fun _ => instDecidableNot) wordWeight).trans_le
        (prob_not_inWindow_le (ell_seq L₁ k))
    set n := L_seq L₁ k / 100
    have hn_eq : ell_seq L₁ k / 5 = n := by unfold ell_seq n; omega
    have hLk_le : (L_seq L₁ k : ℝ) ≤ 100 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp only [n]; omega : L_seq L₁ k ≤ 100 * (n + 1))
    have hn_ge : L₁ / 100 + k ≤ n := by have := L_seq_ge_add hL k; dsimp only [n]; omega
    have hpow49 : (49 / 50 : ℝ) ^ n ≤ (49 / 50 : ℝ) ^ (L₁ / 100) * (49 / 50 : ℝ) ^ k := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn_ge
    calc h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
          h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x
        ≤ |h_res (L_seq L₁ k) (m_seq L₁ k) (goodG_nd L₁ k) x' -
            h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x| := le_abs_self _
      _ ≤ (2 + ((Amax_seq L₁ k - Amin_seq L₁ k + 1 : ℕ) : ℝ) * (B0_nd + 1)) *
            (((3 : ℝ) ^ m_seq L₁ k)⁻¹ * ∑ z₂ : ZMod (3 ^ m_seq L₁ k),
              |h_res (ell_seq L₁ k) (r_seq L₁ (k + 1)) (fun s => ¬ inWindow (ell_seq L₁ k) s) z₂|) := by
            rw [h1']; exact h2
      _ ≤ ((B0_nd + 3) * (L_seq L₁ k : ℝ)) * (6 * (24 / 25 : ℝ) ^ n) := by
            rw [← hn_eq]; exact mul_le_mul hcoeff hL1_bad (by positivity) (by positivity)
      _ ≤ ((B0_nd + 3) * (100 * ((n + 1 : ℕ) : ℝ))) * (6 * (24 / 25 : ℝ) ^ n) := by gcongr
      _ = (B0_nd + 3) * 6 * 100 * (((n + 1 : ℕ) : ℝ) * (24 / 25 : ℝ) ^ n) := by ring
      _ ≤ (B0_nd + 3) * 6 * 100 * (48 * (49 / 50 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (bernoulli_decay_nd n) (by positivity)
      _ ≤ (B0_nd + 3) * 6 * 100 * (48 * ((49 / 50 : ℝ) ^ (L₁ / 100) * (49 / 50 : ℝ) ^ k)) := by gcongr
      _ = ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ k := by ring
  linarith

/-- Supermartingale property of `h_m_nd`: coarse-level `h_m_nd m y` is at least the average over
all lifts at any finer level `n ≥ m`. -/
theorem h_m_nd_ge_of_lifts {m n : ℕ} (hmn : m ≤ n) {y : ZMod (3 ^ m)} {c : ℝ}
    (hlift : ∀ x : ZMod (3 ^ n), (ZMod.cast x : ZMod (3 ^ m)) = y → c ≤ h_m_nd n x) :
    c ≤ h_m_nd m y := by
  let fib := fiber3 hmn y
  have hfib_card : (fib.card : ℝ) = (3 : ℝ) ^ (n - m) := by
    rw [card_fiber3 hmn y]; push_cast; rfl
  have hsum_ge : c * (3 : ℝ) ^ (n - m) ≤ ∑ x ∈ fib, h_m_nd n x := by
    calc c * (3 : ℝ) ^ (n - m) = ∑ _x ∈ fib, c := by rw [Finset.sum_const, nsmul_eq_mul, hfib_card]; ring
      _ ≤ ∑ x ∈ fib, h_m_nd n x := Finset.sum_le_sum (fun x hx => by
          apply hlift x
          rw [← proj3_eq_cast hmn]
          exact (Finset.mem_filter.mp hx).2)
  have hsum_le : ∑ x ∈ fib, h_m_nd n x ≤ (3 : ℝ) ^ (n - m) * h_m_nd m y := by
    unfold h_m_nd
    rw [← Finset.mul_sum]
    have hswap : (∑ x ∈ fib, ∑' w : Fin n → ℕ, if IsNonDippingGood w ∧ wordY n w = x then wordWeight w else 0) =
        ∑' w : Fin n → ℕ, ∑ x ∈ fib, if IsNonDippingGood w ∧ wordY n w = x then wordWeight w else 0 :=
      (Summable.tsum_finsetSum (fun x _ => summable_wordWeight_ite n _)).symm
    rw [hswap]
    have hpt : ∀ w : Fin n → ℕ,
        (∑ x ∈ fib, if IsNonDippingGood w ∧ wordY n w = x then wordWeight w else 0) ≤
          if IsNonDippingGood (prefixWord m hmn w) ∧ wordY m (prefixWord m hmn w) = y
          then wordWeight w else 0 := by
      intro w
      by_cases hG : IsNonDippingGood w
      · by_cases hmem : wordY n w ∈ fib
        · rw [Finset.sum_eq_single (wordY n w) (fun b _ hne => ite_eq_right (fun h => hne h.2.symm))
            (fun hn => absurd hmem hn), ite_eq_left ⟨hG, rfl⟩]
          have hY : wordY m (prefixWord m hmn w) = y := by
            rw [← proj3_wordY_prefix hmn w]; exact (Finset.mem_filter.mp hmem).2
          rw [ite_eq_left ⟨isNonDippingGood_prefixWord hmn hG, hY⟩]
        · rw [Finset.sum_eq_zero (fun x hx => ite_eq_right (fun h : IsNonDippingGood w ∧ wordY n w = x => hmem (h.2 ▸ hx)))]
          split_ifs; exact wordWeight_nonneg w; exact le_rfl
      · rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (fun h => hG h.1))]
        split_ifs; exact wordWeight_nonneg w; exact le_rfl
    have hle_tsum : (∑' w : Fin n → ℕ, ∑ x ∈ fib,
          if IsNonDippingGood w ∧ wordY n w = x then wordWeight w else 0) ≤
        ∑' u : Fin m → ℕ, if IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0 := by
      calc _ ≤ ∑' w : Fin n → ℕ,
            if IsNonDippingGood (prefixWord m hmn w) ∧ wordY m (prefixWord m hmn w) = y
            then wordWeight w else 0 :=
          Summable.tsum_le_tsum hpt (summable_sum (fun x _ => summable_wordWeight_ite n _))
            (summable_wordWeight_ite n _)
        _ = ∑' u : Fin m → ℕ, if IsNonDippingGood u ∧ wordY m u = y then wordWeight u else 0 :=
          tsum_lift_prefix_ite hmn (fun u => IsNonDippingGood u ∧ wordY m u = y)
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - m) * (3 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_tsum (by positivity)) (by positivity)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - m) := by positivity
  nlinarith

/-- **Lemma 2.2(2) (Spitzer Non-Dipping Uniform Cylinder Floor):**
Assuming `TaoProp114`, there exist `p₀ ≥ 1` and a unit `z₀ : ZMod (3 ^ p₀)` such that
`h_m_nd N x ≥ 2^{-26}` for EVERY `N ≥ p₀` and EVERY `x` lifting `z₀`. -/
theorem lemma_2_2_spitzer_cylinder_floor (h_tao : TaoProp114) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∃ z₀ : ZMod (3 ^ p₀), ¬ 3 ∣ z₀.val ∧
      ∀ N : ℕ, p₀ ≤ N → ∀ x : ZMod (3 ^ N), (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ →
        (2 : ℝ)⁻¹ ^ 26 ≤ h_m_nd N x := by
  obtain ⟨C, hC, h_osc⟩ := h_tao
  set ε_tol : ℝ := (2 : ℝ)⁻¹ ^ 26 / 4
  have hε_pos : 0 < ε_tol := by dsimp only [ε_tol]; positivity
  set K1 : ℝ := 14 * ((B0_nd + 3) * 25 ^ 3 * C)
  set K2 : ℝ := 50 * ((B0_nd + 3) * 6 * 100 * 48)
  have hK1 : 0 ≤ K1 := by dsimp only [K1]; linarith [B0_nd_pos, mul_nonneg (show 0 ≤ (B0_nd + 3) * 25 ^ 3 by linarith [B0_nd_pos]) hC]
  have hK2 : 0 < K2 := by dsimp only [K2]; linarith [B0_nd_pos]
  obtain ⟨M1, hM1⟩ := exists_nat_gt (K1 / ε_tol)
  obtain ⟨M2, hM2⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos hK2) (by norm_num : (49 / 50 : ℝ) < 1)
  set L₁ : ℕ := max 10000 (max M1 (100 * M2))
  have hL10 : 10000 ≤ L₁ := le_max_left _ _
  have hL : 2000 ≤ L₁ := by omega
  have hL_M1 : M1 ≤ L₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_M2 : M2 ≤ L₁ / 100 := by
    have : 100 * M2 ≤ L₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have htail1 : K1 / (L₁ : ℝ) ^ 2 ≤ ε_tol := by
    have hL1_ge1 : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ L₁)
    have hL1_sq : (M1 : ℝ) ≤ (L₁ : ℝ) ^ 2 := by
      have : (M1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL_M1
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hK1_lt : K1 < ε_tol * (M1 : ℝ) := by rwa [div_lt_iff₀ hε_pos, mul_comm] at hM1
    nlinarith
  have htail2 : K2 * (49 / 50 : ℝ) ^ (L₁ / 100) ≤ ε_tol := by
    have hpow : (49 / 50 : ℝ) ^ (L₁ / 100) ≤ (49 / 50 : ℝ) ^ M2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hL_M2
    have hlt : K2 * (49 / 50 : ℝ) ^ M2 < ε_tol := by rwa [lt_div_iff₀' hK2] at hM2
    nlinarith [mul_le_mul_of_nonneg_left hpow hK2.le]
  obtain ⟨z₀, hz₀_unit, hz₀_ge⟩ := exists_base_cylinder_nd hL10
  let p₀ := L₁ + r_seq L₁ 0
  have hp₀ : 1 ≤ p₀ := by dsimp only [p₀]; omega
  refine ⟨p₀, hp₀, z₀, hz₀_unit, ?_⟩
  -- Telescoping bound along `L_seq L₁ k + r_seq L₁ k`
  have hge_seq : ∀ k : ℕ, ∀ x : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k)),
      (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ →
      (2 : ℝ)⁻¹ ^ 26 ≤ h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) x := by
    have htelesc : ∀ k : ℕ, ∀ x : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k)),
        (ZMod.cast x : ZMod (3 ^ p₀)) = z₀ →
        (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 26 -
          ∑ j ∈ Finset.range k,
            (((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ j +
             ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ j) ≤
        h_res (L_seq L₁ k) (r_seq L₁ k) (goodG_nd L₁ k) x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
        have hxeq : x = z₀ := (ZMod.cast_id _ x).symm.trans hx
        rw [hxeq]; exact hz₀_ge
      | succ k ih =>
        intro x hx
        set x' : ZMod (3 ^ (L_seq L₁ k + m_seq L₁ k)) :=
          cast (by rw [L_seq_succ, m_seq, add_assoc]) x
        have hx'_cast : (ZMod.cast (ZMod.cast x' : ZMod (3 ^ (L_seq L₁ k + r_seq L₁ k))) : ZMod (3 ^ p₀)) = z₀ := by
          have hle1 : p₀ ≤ L_seq L₁ k + r_seq L₁ k := by
            have := L_seq_ge_base (L₁ := L₁) k
            change L₁ + L₁ / 20 ≤ L_seq L₁ k + L_seq L₁ k / 20; omega
          have hle2 : L_seq L₁ k + r_seq L₁ k ≤ L_seq L₁ k + m_seq L₁ k :=
            Nat.add_le_add_left (r_seq_le_m_seq L₁ k) _
          have hle3 : p₀ ≤ L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := by
            have : L_seq L₁ k + m_seq L₁ k = L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := by
              rw [L_seq_succ, m_seq, add_assoc]
            omega
          rw [← proj3_eq_cast hle1, ← proj3_eq_cast hle2, ← RingHom.comp_apply,
            show (proj3 hle1).comp (proj3 hle2) = proj3 (hle1.trans hle2) from ZMod.castHom_comp _ _]
          have hproj_cast : proj3 (hle1.trans hle2) x' = proj3 hle3 x := by
            have hval : x'.val = x.val := zmod_cast_val_eq_nd (by rw [L_seq_succ, m_seq, add_assoc]) x
            rw [proj3_eq_cast, proj3_eq_cast, ZMod.cast_eq_val, ZMod.cast_eq_val, hval]
          rw [hproj_cast, proj3_eq_cast, hx]
        have hih := ih (ZMod.cast x') hx'_cast
        have hstep := telescoping_step_bound_nd hC h_osc hL k x
        dsimp only at hstep
        rw [Finset.sum_range_succ]
        linarith
    intro k x hx
    have hsum1 : ∑ j ∈ Finset.range k, ((25 / 26 : ℝ) ^ 2) ^ j ≤ 14 := by
      rw [geom_sum_eq (by norm_num : (25 / 26 : ℝ) ^ 2 ≠ 1)]
      have : (0 : ℝ) ≤ ((25 / 26 : ℝ) ^ 2) ^ k := by positivity
      rw [show (((25 / 26 : ℝ) ^ 2) ^ k - 1) / ((25 / 26 : ℝ) ^ 2 - 1) =
        (676 / 51 : ℝ) * (1 - ((25 / 26 : ℝ) ^ 2) ^ k) by ring]; linarith
    have hsum2 : ∑ j ∈ Finset.range k, (49 / 50 : ℝ) ^ j ≤ 50 := by
      rw [geom_sum_eq (by norm_num : (49 / 50 : ℝ) ≠ 1)]
      have : (0 : ℝ) ≤ (49 / 50 : ℝ) ^ k := by positivity
      rw [show ((49 / 50 : ℝ) ^ k - 1) / ((49 / 50 : ℝ) - 1) = 50 * (1 - (49 / 50 : ℝ) ^ k) by ring]
      linarith
    have hdrop : ∑ j ∈ Finset.range k,
        (((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * ((25 / 26 : ℝ) ^ 2) ^ j +
         ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * (49 / 50 : ℝ) ^ j) ≤
        2 * ε_tol := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hB3 : 0 ≤ B0_nd + 3 := by linarith [B0_nd_pos]
      have h1 : ((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) *
          ∑ j ∈ Finset.range k, ((25 / 26 : ℝ) ^ 2) ^ j ≤ ε_tol := by
        calc _ ≤ ((B0_nd + 3) * 25 ^ 3 * C / (L₁ : ℝ) ^ 2) * 14 :=
              mul_le_mul_of_nonneg_left hsum1 (by positivity)
          _ = K1 / (L₁ : ℝ) ^ 2 := by dsimp only [K1]; ring
          _ ≤ ε_tol := htail1
      have h2 : ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) *
          ∑ j ∈ Finset.range k, (49 / 50 : ℝ) ^ j ≤ ε_tol := by
        calc _ ≤ ((B0_nd + 3) * 6 * 100 * 48 * (49 / 50 : ℝ) ^ (L₁ / 100)) * 50 :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ = K2 * (49 / 50 : ℝ) ^ (L₁ / 100) := by dsimp only [K2]; ring
          _ ≤ ε_tol := htail2
      linarith
    have htel := htelesc k x hx
    dsimp only [ε_tol] at hdrop
    linarith
  -- Extend to EVERY intermediate `N ≥ p₀` using deterministic buffer immunity!
  intro N hN x hx
  have hex_k : ∃ k : ℕ, N < L_seq L₁ k + r_seq L₁ k :=
    ⟨N + 1, by have := L_seq_ge_add hL (N + 1); omega⟩
  have hfind_pos : 1 ≤ Nat.find hex_k := by
    by_contra h0
    have hk0 : Nat.find hex_k = 0 := by omega
    have hlt := Nat.find_spec hex_k
    rw [hk0] at hlt
    change N < p₀ at hlt; omega
  obtain ⟨k, hk_eq⟩ : ∃ k, Nat.find hex_k = k + 1 := ⟨Nat.find hex_k - 1, by omega⟩
  have hk1_gt : N < L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := hk_eq ▸ Nat.find_spec hex_k
  have hlo_N : L_seq L₁ k + r_seq L₁ k ≤ N := by
    have := Nat.find_min hex_k (show k < Nat.find hex_k by omega)
    omega
  have hhi_N : N ≤ L_seq L₁ k + m_seq L₁ k := by
    have : L_seq L₁ k + m_seq L₁ k = L_seq L₁ (k + 1) + r_seq L₁ (k + 1) := by
      rw [L_seq_succ, m_seq, add_assoc]
    omega
  set M := L_seq L₁ (k + 1) + r_seq L₁ (k + 1)
  have hNM : N ≤ M := hk1_gt.le
  -- Average `h_res (L_{k+1}) (r_{k+1}) (goodG_nd L₁ (k+1)) x' ≥ 2^{-26}` over the fiber of `x`
  let fib := fiber3 hNM x
  have hfib_card : (fib.card : ℝ) = (3 : ℝ) ^ (M - N) := by rw [card_fiber3 hNM x]; push_cast; rfl
  have hsum_ge : (2 : ℝ)⁻¹ ^ 26 * (3 : ℝ) ^ (M - N) ≤
      ∑ x' ∈ fib, h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x' := by
    calc (2 : ℝ)⁻¹ ^ 26 * (3 : ℝ) ^ (M - N) = ∑ _x' ∈ fib, (2 : ℝ)⁻¹ ^ 26 := by
          rw [Finset.sum_const, nsmul_eq_mul, hfib_card]; ring
      _ ≤ ∑ x' ∈ fib, h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x' := by
          refine Finset.sum_le_sum (fun x' hx' => hge_seq (k + 1) x' ?_)
          rw [← proj3_eq_cast (hN.trans hNM),
            show proj3 (hN.trans hNM) = (proj3 hN).comp (proj3 hNM) from (ZMod.castHom_comp _ _).symm,
            RingHom.comp_apply, (Finset.mem_filter.mp hx').2, proj3_eq_cast hN, hx]
  have hsum_le : ∑ x' ∈ fib, h_res (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) (goodG_nd L₁ (k + 1)) x' ≤
      (3 : ℝ) ^ (M - N) * h_m_nd N x := by
    unfold h_res h_m_nd
    rw [← Finset.mul_sum]
    have hswap : (∑ x' ∈ fib, ∑' w : Fin M → ℕ,
          if goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) ∧ wordY M w = x' then wordWeight w else 0) =
        ∑' w : Fin M → ℕ, ∑ x' ∈ fib,
          if goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) ∧ wordY M w = x' then wordWeight w else 0 :=
      (Summable.tsum_finsetSum (fun x' _ => summable_wordWeight_ite M _)).symm
    rw [hswap]
    have hpt : ∀ w : Fin M → ℕ,
        (∑ x' ∈ fib,
          if goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) ∧ wordY M w = x' then wordWeight w else 0) ≤
        if IsNonDippingGood (prefixWord N hNM w) ∧ wordY N (prefixWord N hNM w) = x then wordWeight w else 0 := by
      intro w
      by_cases hG : goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w)
      · by_cases hmem : wordY M w ∈ fib
        · rw [Finset.sum_eq_single (wordY M w) (fun b _ hne => ite_eq_right (fun h => hne h.2.symm))
            (fun hn => absurd hmem hn), ite_eq_left ⟨hG, rfl⟩]
          have hY : wordY N (prefixWord N hNM w) = x := by
            rw [← proj3_wordY_prefix hNM w]; exact (Finset.mem_filter.mp hmem).2
          have hLk_le_N : L_seq L₁ k ≤ N := by omega
          have hpre_k : goodG_nd L₁ k (prefixWord (L_seq L₁ k) hLk_le_N (prefixWord N hNM w)) := by
            have hpre_eq : wordPrefix (L_seq L₁ k) (ell_seq L₁ k)
                (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) =
                prefixWord (L_seq L₁ k) hLk_le_N (prefixWord N hNM w) := by
              ext j; rfl
            rw [← hpre_eq]
            exact hG.1
          have hnd_N := deterministic_buffer_immunity hL k N hLk_le_N hhi_N (prefixWord N hNM w) hpre_k
          rw [ite_eq_left ⟨hnd_N, hY⟩]
        · rw [Finset.sum_eq_zero (fun x' hx' => ite_eq_right
            (fun h : goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) ∧ wordY M w = x' =>
              hmem (h.2 ▸ hx')))]
          split_ifs; exact wordWeight_nonneg w; exact le_rfl
      · rw [Finset.sum_eq_zero (fun x' _ => ite_eq_right (fun h => hG h.1))]
        split_ifs; exact wordWeight_nonneg w; exact le_rfl
    have hle_tsum : (∑' w : Fin M → ℕ, ∑ x' ∈ fib,
          if goodG_nd L₁ (k + 1) (wordPrefix (L_seq L₁ (k + 1)) (r_seq L₁ (k + 1)) w) ∧ wordY M w = x' then wordWeight w else 0) ≤
        ∑' u : Fin N → ℕ, if IsNonDippingGood u ∧ wordY N u = x then wordWeight u else 0 := by
      calc _ ≤ ∑' w : Fin M → ℕ,
            if IsNonDippingGood (prefixWord N hNM w) ∧ wordY N (prefixWord N hNM w) = x
            then wordWeight w else 0 :=
          Summable.tsum_le_tsum hpt (summable_sum (fun x' _ => summable_wordWeight_ite M _))
            (summable_wordWeight_ite M _)
        _ = ∑' u : Fin N → ℕ, if IsNonDippingGood u ∧ wordY N u = x then wordWeight u else 0 :=
          tsum_lift_prefix_ite hNM (fun u => IsNonDippingGood u ∧ wordY N u = x)
    have hpow : (3 : ℝ) ^ M = (3 : ℝ) ^ (M - N) * (3 : ℝ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hNM]
    change (3 : ℝ) ^ M * _ ≤ _
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_tsum (by positivity)) (by positivity)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (M - N) := by positivity
  nlinarith

/-- Positive single-step kernel lower bound for `h_m_nd` when `k ≥ 2`:
`3 * 2^{-k} * h_m_nd (m - 1) ((2^k y - 1) / 3) ≤ h_m_nd m y`. -/
theorem h_m_nd_positive_kernel_lower {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (y : ZMod (3 ^ m)) (hmod : (2 ^ k * y.val) % 3 = 1) :
    3 * (2 : ℝ)⁻¹ ^ k * h_m_nd (m - 1) (((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1))) ≤
      h_m_nd m y := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set z : ZMod (3 ^ m') := (((2 ^ (k' + 1) * y.val - 1) / 3 : ℕ) : ZMod (3 ^ m'))
  have h3z : 1 + 3 * ((2 ^ (k' + 1) * y.val - 1) / 3) = 2 ^ (k' + 1) * y.val := by omega
  have hstep_Y : ∀ v : Fin m' → ℕ, wordY m' v = z → wordY (m' + 1) (Fin.cons k' v) = y := by
    intro v hv
    rw [wordY_eq_iff] at hv ⊢
    rw [wordC_cons, wordSum_cons]
    have hmod_nat : wordC v ≡ 2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3) [MOD 3 ^ m'] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simpa [z] using hv
    have hmod_mul3 : 3 * wordC v ≡ 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3))
        [MOD 3 ^ (m' + 1)] := by
      have hm3 := Nat.ModEq.mul_left' 3 hmod_nat
      rwa [Nat.ModEq, ← pow_succ'] at hm3
    have hmod_add := Nat.ModEq.add_left (2 ^ wordSum v) hmod_mul3
    have hrhs_eq : 2 ^ wordSum v + 3 * (2 ^ wordSum v * ((2 ^ (k' + 1) * y.val - 1) / 3)) =
        2 ^ (k' + 1 + wordSum v) * y.val := by
      calc _ = 2 ^ wordSum v * (1 + 3 * ((2 ^ (k' + 1) * y.val - 1) / 3)) := by ring
        _ = 2 ^ wordSum v * (2 ^ (k' + 1) * y.val) := by rw [h3z]
        _ = 2 ^ (k' + 1 + wordSum v) * y.val := by rw [pow_add]; ring
    rw [hrhs_eq, ← ZMod.natCast_eq_natCast_iff] at hmod_add
    simpa [ZMod.natCast_zmod_val] using hmod_add
  have hstep_nd : ∀ v : Fin m' → ℕ, IsNonDippingGood v → IsNonDippingGood (Fin.cons k' v) := by
    intro v ⟨hv_nd, hv_rbo⟩
    constructor
    · intro i
      refine Fin.cases ?_ ?_ i
      · change 3 ^ (0 + 1) ≤ 2 ^ prefixSum (Fin.cons k' v) 0
        rw [prefixSum_cons_zero_nd]
        calc 3 ^ (0 + 1) = 3 := by norm_num
          _ ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      · intro j
        change 3 ^ (j.val + 1 + 1) ≤ 2 ^ prefixSum (Fin.cons k' v) j.succ
        rw [prefixSum_cons_succ_nd, pow_succ (3 : ℕ) (j.val + 1), pow_add (2 : ℕ) (k' + 1) (prefixSum v j)]
        have h2k : 4 ≤ 2 ^ (k' + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hvj := hv_nd j
        calc 3 ^ (j.val + 1) * 3 ≤ 2 ^ prefixSum v j * 4 := Nat.mul_le_mul hvj (by omega)
          _ ≤ 2 ^ prefixSum v j * 2 ^ (k' + 1) := Nat.mul_le_mul_left _ h2k
          _ = 2 ^ (k' + 1) * 2 ^ prefixSum v j := mul_comm _ _
    · have hrbo_cons : wordRbo (Fin.cons k' v) =
          (2 : ℝ)⁻¹ ^ (k' + 1) + 3 * (2 : ℝ)⁻¹ ^ (k' + 1) * wordRbo v := by
        unfold wordRbo
        rw [wordC_cons, wordSum_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_ofNat, pow_add]
        have hc : (2 : ℝ) ^ wordSum v * (2 : ℝ)⁻¹ ^ wordSum v = 1 := by rw [← mul_pow]; norm_num
        calc ((2 : ℝ) ^ wordSum v + 3 * (wordC v : ℝ)) * ((2 : ℝ)⁻¹ ^ (k' + 1) * (2 : ℝ)⁻¹ ^ wordSum v)
            = ((2 : ℝ) ^ wordSum v * (2 : ℝ)⁻¹ ^ wordSum v) * (2 : ℝ)⁻¹ ^ (k' + 1) +
              3 * (2 : ℝ)⁻¹ ^ (k' + 1) * ((wordC v : ℝ) * (2 : ℝ)⁻¹ ^ wordSum v) := by ring
          _ = (2 : ℝ)⁻¹ ^ (k' + 1) + 3 * (2 : ℝ)⁻¹ ^ (k' + 1) * ((wordC v : ℝ) * (2 : ℝ)⁻¹ ^ wordSum v) := by
              rw [hc, one_mul]
      have h2k_le : (2 : ℝ)⁻¹ ^ (k' + 1) ≤ 1 / 4 := by
        calc (2 : ℝ)⁻¹ ^ (k' + 1) ≤ (2 : ℝ)⁻¹ ^ 2 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      rw [hrbo_cons]
      have h1 : 3 * (2 : ℝ)⁻¹ ^ (k' + 1) * wordRbo v ≤ (3 / 4 : ℝ) * (B0_nd + 2) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left h2k_le (by norm_num : (0 : ℝ) ≤ 3))
          hv_rbo (wordRbo_nonneg v) (by norm_num)
        linarith
      linarith [B0_nd_pos]
  -- Restrict `h_m_nd (m'+1) y` to `u = Fin.cons k' v`
  let ck : (Fin m' → ℕ) → (Fin (m' + 1) → ℕ) := fun v => Fin.cons k' v
  have hck_inj : Function.Injective ck := fun v₁ v₂ h => by
    have := congrArg Fin.tail h; simpa [ck] using this
  let g : (Fin (m' + 1) → ℕ) → ℝ := fun u =>
    if u 0 = k' ∧ IsNonDippingGood (Fin.tail u) ∧ wordY m' (Fin.tail u) = z then wordWeight u else 0
  have hsupp : Function.support g ⊆ Set.range ck := by
    intro u hu
    rw [Function.mem_support] at hu
    have hcond : u 0 = k' ∧ IsNonDippingGood (Fin.tail u) ∧ wordY m' (Fin.tail u) = z := by
      by_contra hn; exact hu (ite_eq_right hn)
    refine ⟨Fin.tail u, ?_⟩
    dsimp only [ck]; rw [← hcond.1, Fin.cons_self_tail]
  have hg_eq : (∑' u, g u) =
      (2 : ℝ)⁻¹ ^ (k' + 1) * ∑' v : Fin m' → ℕ, if IsNonDippingGood v ∧ wordY m' v = z then wordWeight v else 0 := by
    rw [← tsum_subtype_eq_of_support_subset hsupp, ← (Equiv.ofInjective ck hck_inj).tsum_eq]
    change ∑' v : Fin m' → ℕ, g (Fin.cons k' v) = _
    have hfun : (fun v : Fin m' → ℕ => g (Fin.cons k' v)) =
        fun v => (2 : ℝ)⁻¹ ^ (k' + 1) * (if IsNonDippingGood v ∧ wordY m' v = z then wordWeight v else 0) := by
      ext v; dsimp only [g]
      have h0 : Fin.cons (α := fun _ => ℕ) k' v 0 = k' := Fin.cons_zero _ _
      have ht : Fin.tail (Fin.cons (α := fun _ => ℕ) k' v) = v := Fin.tail_cons _ _
      by_cases h : IsNonDippingGood v ∧ wordY m' v = z
      · rw [ite_eq_left ⟨h0, ht ▸ h.1, ht ▸ h.2⟩, ite_eq_left h, wordWeight_cons]; unfold geomWeight; ring
      · rw [ite_eq_right (fun hc => h ⟨ht ▸ hc.2.1, ht ▸ hc.2.2⟩), ite_eq_right h, mul_zero]
    rw [hfun, tsum_mul_left]
  have hle : (∑' u, g u) ≤ ∑' u : Fin (m' + 1) → ℕ,
      if IsNonDippingGood u ∧ wordY (m' + 1) u = y then wordWeight u else 0 := by
    refine Summable.tsum_le_tsum (fun u => ?_) (summable_wordWeight_ite (m' + 1) _)
      (summable_wordWeight_ite (m' + 1) _)
    dsimp only [g]
    by_cases h1 : u 0 = k' ∧ IsNonDippingGood (Fin.tail u) ∧ wordY m' (Fin.tail u) = z
    · have hu_eq : u = Fin.cons k' (Fin.tail u) := by rw [← h1.1, Fin.cons_self_tail]
      rw [ite_eq_left h1, ite_eq_left ⟨hu_eq ▸ hstep_nd _ h1.2.1, hu_eq ▸ hstep_Y _ h1.2.2⟩]
    · rw [ite_eq_right h1]; split_ifs; exact wordWeight_nonneg u; exact le_rfl
  unfold h_m_nd
  calc 3 * (2 : ℝ)⁻¹ ^ (k' + 1) * ((3 : ℝ) ^ m' *
          ∑' v : Fin m' → ℕ, if IsNonDippingGood v ∧ wordY m' v = z then wordWeight v else 0)
      = (3 : ℝ) ^ (m' + 1) * ((2 : ℝ)⁻¹ ^ (k' + 1) *
          ∑' v : Fin m' → ℕ, if IsNonDippingGood v ∧ wordY m' v = z then wordWeight v else 0) := by
        rw [pow_succ']; ring
    _ = (3 : ℝ) ^ (m' + 1) * ∑' u, g u := by rw [hg_eq]
    _ ≤ (3 : ℝ) ^ (m' + 1) * ∑' u : Fin (m' + 1) → ℕ,
          if IsNonDippingGood u ∧ wordY (m' + 1) u = y then wordWeight u else 0 :=
        mul_le_mul_of_nonneg_left hle (by positivity)

private theorem two_pow_two_mul_pow_three_mod_nd (r : ℕ) :
    2 ^ (2 * 3 ^ r) % 3 ^ (r + 1) = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h2eq : 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * (2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)) := by
      have hdm := Nat.mod_add_div (2 ^ (2 * 3 ^ r)) (3 ^ (r + 1)); rw [ih] at hdm; exact hdm.symm
    set q := 2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)
    have hcube : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hcube, h2eq]
    have hexp : (1 + 3 ^ (r + 1) * q) ^ 3 =
        1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by
      have h31 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ']
      have h32 : 3 ^ (r + 2) * 3 ^ (r + 1) = 3 * (3 ^ (r + 1)) ^ 2 := by rw [h31]; ring
      have h33 : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = (3 ^ (r + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      calc (1 + 3 ^ (r + 1) * q) ^ 3
          = 1 + 3 * 3 ^ (r + 1) * q + 3 * (3 ^ (r + 1)) ^ 2 * q ^ 2 + (3 ^ (r + 1)) ^ 3 * q ^ 3 := by ring
        _ = 1 + 3 ^ (r + 2) * q + (3 ^ (r + 2) * 3 ^ (r + 1)) * q ^ 2 +
            (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * q ^ 3 := by rw [← h32, ← h33, ← h31]
        _ = 1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by ring
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]

/-- **Theorem 1 (`Wave 240C` Theorem 2A(1) — Uniform Spitzer Non-Dipping Unit-Atom Floor):**
Conditional ONLY on `(h_tao : TaoProp114)`, there exists `β_nd > 0` such that
`h_m_nd m y ≥ β_nd` for EVERY `m ≥ 1` and EVERY unit `y : ZMod (3 ^ m)` (`¬ 3 ∣ y.val`). -/
theorem theorem_spitzer_nondipping_floor (h_tao : TaoProp114) :
    ∃ β_nd : ℝ, 0 < β_nd ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), ¬ 3 ∣ y.val →
      β_nd ≤ h_m_nd m y := by
  obtain ⟨p₀, hp₀, z₀, _, hz₀_floor⟩ := lemma_2_2_spitzer_cylinder_floor h_tao
  set β_nd : ℝ := 3 * (2 : ℝ)⁻¹ ^ (4 * 3 ^ p₀) * (2 : ℝ)⁻¹ ^ 26
  have hβ_pos : 0 < β_nd := by positivity
  have hlarge : ∀ m : ℕ, p₀ + 1 ≤ m → ∀ y : ZMod (3 ^ m), ¬ 3 ∣ y.val → β_nd ≤ h_m_nd m y := by
    intro m hm y hy
    obtain ⟨k, hk1, hk_le, hcong⟩ := primitive_root_two_mod_pow_three z₀ hy
    -- Shift `k' = k + 2 * 3^p₀ ≥ 2` so `2^{k'} ≥ 4 > 3` preserves strict non-dipping!
    set k' : ℕ := k + 2 * 3 ^ p₀
    have hk'2 : 2 ≤ k' := by
      have : 1 ≤ 3 ^ p₀ := Nat.one_le_pow p₀ 3 (by decide)
      dsimp only [k']; omega
    have hk'_le : k' ≤ 4 * 3 ^ p₀ := by dsimp only [k']; omega
    have hcong' : (2 ^ k' * y.val) % 3 ^ (p₀ + 1) = (1 + 3 * z₀.val) % 3 ^ (p₀ + 1) := by
      dsimp only [k']
      rw [pow_add, mul_comm (2 ^ k) (2 ^ (2 * 3 ^ p₀)), mul_assoc, Nat.mul_mod,
        two_pow_two_mul_pow_three_mod_nd p₀, one_mul, Nat.mod_mod, hcong]
    have hmod3 : (2 ^ k' * y.val) % 3 = 1 := by
      have hdvd3 : 3 ∣ 3 ^ (p₀ + 1) := dvd_pow_self 3 (by omega)
      have h1 : (2 ^ k' * y.val) % 3 = ((2 ^ k' * y.val) % 3 ^ (p₀ + 1)) % 3 :=
        (Nat.mod_mod_of_dvd _ hdvd3).symm
      rw [h1, hcong', Nat.mod_mod_of_dvd _ hdvd3]; omega
    have hker := h_m_nd_positive_kernel_lower (by omega : 1 ≤ m) hk'2 y hmod3
    set z : ZMod (3 ^ (m - 1)) := (((2 ^ k' * y.val - 1) / 3 : ℕ) : ZMod (3 ^ (m - 1)))
    have hz_cast : (ZMod.cast z : ZMod (3 ^ p₀)) = z₀ := by
      have hle : p₀ ≤ m - 1 := by omega
      rw [← proj3_eq_cast hle]
      dsimp only [z]; rw [map_natCast]
      have h3eq : 3 * ((2 ^ k' * y.val - 1) / 3) + 1 = 2 ^ k' * y.val := by omega
      have hmod_p1 : 3 * ((2 ^ k' * y.val - 1) / 3) ≡ 3 * z₀.val [MOD 3 ^ (p₀ + 1)] := by
        have h1 : 3 * ((2 ^ k' * y.val - 1) / 3) + 1 ≡ 3 * z₀.val + 1 [MOD 3 ^ (p₀ + 1)] := by
          rw [Nat.ModEq, h3eq, add_comm (3 * z₀.val) 1]; exact hcong'
        exact Nat.ModEq.add_right_cancel' 1 h1
      have hmod_p0 : (2 ^ k' * y.val - 1) / 3 ≡ z₀.val [MOD 3 ^ p₀] := by
        have h1 : 3 * ((2 ^ k' * y.val - 1) / 3) % (3 * 3 ^ p₀) = 3 * z₀.val % (3 * 3 ^ p₀) := by
          rw [← pow_succ']; exact hmod_p1
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
      rw [← ZMod.natCast_eq_natCast_iff] at hmod_p0
      rwa [ZMod.natCast_zmod_val] at hmod_p0
    have hfloor := hz₀_floor (m - 1) (by omega) z hz_cast
    have hpow_le : (2 : ℝ)⁻¹ ^ (4 * 3 ^ p₀) ≤ (2 : ℝ)⁻¹ ^ k' :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk'_le
    calc β_nd = 3 * (2 : ℝ)⁻¹ ^ (4 * 3 ^ p₀) * (2 : ℝ)⁻¹ ^ 26 := rfl
      _ ≤ 3 * (2 : ℝ)⁻¹ ^ k' * h_m_nd (m - 1) z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hfloor (by positivity) (by positivity)
      _ ≤ h_m_nd m y := hker
  refine ⟨β_nd, hβ_pos, fun m hm y hy => ?_⟩
  by_cases hle : p₀ + 1 ≤ m
  · exact hlarge m hle y hy
  · apply h_m_nd_ge_of_lifts (by omega : m ≤ p₀ + 1)
    intro x hx
    apply hlarge (p₀ + 1) le_rfl x
    intro h3x
    have hdvd3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hval : x.val % 3 ^ m = y.val := by
      rw [← proj3_eq_cast (by omega : m ≤ p₀ + 1), ← ZMod.natCast_zmod_val x, map_natCast] at hx
      have := congrArg ZMod.val hx; rwa [ZMod.val_natCast] at this
    have h3y : 3 ∣ y.val := by
      rw [← hval]
      have : x.val % 3 ^ m % 3 = x.val % 3 := Nat.mod_mod_of_dvd _ hdvd3
      omega
    exact hy h3y

/-! ## Section 3: Non-Dipping Backward Trees & Positive Lower Natural Density for Every Odd Basin -/

/-- Full Collatz basin of `a`: `{n | ∃ k, Collatz.iter k n = a}`. -/
def CollatzBasin (a : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, Collatz.iter k n = a}

/-- Odd Syracuse grand orbit (weakly connected attractor basin) of `a`. -/
def SyrGrandOrbit (a : ℕ) : Set ℕ :=
  {n | Odd n ∧ ∃ r s : ℕ, syrIter r n = syrIter s a}

/-- Full Collatz grand orbit (attractor basin) of `a` on `ℕ_{≥ 1}`. -/
def CollatzGrandOrbit (a : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ r s : ℕ, Collatz.iter r n = Collatz.iter s a}

/-- Non-dipping backward Syracuse tree `T_a^{nd}(1/2)`:
odd `x` reaching `a` in `n` steps with every intermediate iterate `≥ a / 2`. -/
def NonDippingBackwardTree (a : ℕ) : Set ℕ :=
  {x | Odd x ∧ ∃ n : ℕ, syrIter n x = a ∧ ∀ r : ℕ, r ≤ n → a ≤ 2 * syrIter r x}

/-- Non-dipping depth-`n` shell `L_n^{nd}(a; 1/2)`. -/
def NonDippingDepthShell (a n : ℕ) : Set ℕ :=
  {x | Odd x ∧ syrIter n x = a ∧ ∀ r : ℕ, r ≤ n → a ≤ 2 * syrIter r x}

theorem syrIter_backPreimage_eq_prefixWord {n : ℕ} :
    ∀ {a : ℕ} (_ha : Odd a) (u : Fin n → ℕ) (_hu : wordY n u = (a : ZMod (3 ^ n)))
      (j : ℕ) (hj : j ≤ n),
      syrIter (n - j) (backPreimage a u) = backPreimage a (prefixWord j hj u) := by
  induction n with
  | zero =>
    intro a _ u _ j hj
    have hj0 : j = 0 := by omega
    subst hj0; simp [backPreimage, syrIter]
  | succ n ih =>
    intro a ha u hu j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero]
      exact (backPreimage_spec ha u hu).2.1
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      -- One backward step: `y₁ = (2^(u 0 + 1) * a - 1) / 3`
      have hspec := backPreimage_spec ha u hu
      set y₁ := (2 ^ (u 0 + 1) * a - 1) / 3
      have hu_eq := (wordY_eq_iff (n + 1) u _).mp hu
      have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      have hCu : wordC u = 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) := by
        conv_lhs => rw [← hcons]; exact wordC_cons (u 0) (Fin.tail u)
      have hSu : wordSum u = (u 0 + 1) + wordSum (Fin.tail u) := by
        conv_lhs => rw [← hcons]; exact wordSum_cons (u 0) (Fin.tail u)
      have hmod_all : 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) ≡
          2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a [MOD 3 ^ (n + 1)] := by
        rw [← hCu, ← hSu, ← ZMod.natCast_eq_natCast_iff]; simpa using hu_eq
      have hmod3 : (2 ^ (u 0 + 1) * a) % 3 = 1 := by
        have hm3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : n + 1 ≠ 0)) hmod_all
        have hm3' : 2 ^ wordSum (Fin.tail u) * 1 ≡
            2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) [MOD 3] := by
          rw [Nat.ModEq] at hm3 ⊢; rw [Nat.add_mul_mod_self_left] at hm3
          rw [mul_one, show 2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) =
            2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a by rw [pow_add]; ring]
          exact hm3
        have h1 := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow_left _).symm hm3'
        rw [Nat.ModEq] at h1; simpa using h1.symm
      have ha_pos : 1 ≤ a := by have := Nat.odd_iff.mp ha; omega
      have h2a_ge : 2 ≤ 2 ^ (u 0 + 1) * a := by
        have : 2 ≤ 2 ^ (u 0 + 1) := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (u 0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      have h3y1 : 3 * y₁ + 1 = 2 ^ (u 0 + 1) * a := by dsimp only [y₁]; omega
      have hy1_odd : Odd y₁ := by
        rw [Nat.odd_iff]
        have h2e : (2 ^ (u 0 + 1) * a) % 2 = 0 := by rw [Nat.mul_mod, pow_succ, Nat.mul_mod]; simp
        omega
      have htail_Y : wordY n (Fin.tail u) = (y₁ : ZMod (3 ^ n)) := by
        rw [wordY_eq_iff]
        have hrhs : 2 ^ wordSum (Fin.tail u) + 3 * (2 ^ wordSum (Fin.tail u) * y₁) =
            2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a := by
          calc _ = 2 ^ wordSum (Fin.tail u) * (3 * y₁ + 1) := by ring
            _ = 2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) := by rw [h3y1]
            _ = 2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a := by rw [pow_add]; ring
        have hcancel_add := Nat.ModEq.add_left_cancel' (2 ^ wordSum (Fin.tail u)) (hrhs ▸ hmod_all)
        have hcancel_3 : wordC (Fin.tail u) ≡ 2 ^ wordSum (Fin.tail u) * y₁ [MOD 3 ^ n] := by
          have h1 : 3 * wordC (Fin.tail u) % (3 * 3 ^ n) =
              3 * (2 ^ wordSum (Fin.tail u) * y₁) % (3 * 3 ^ n) := by rw [← pow_succ']; exact hcancel_add
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
        rw [← ZMod.natCast_eq_natCast_iff] at hcancel_3; simpa using hcancel_3
      have htail_pre : Fin.tail (prefixWord (j' + 1) hj u) = prefixWord j' (by omega) (Fin.tail u) := by
        ext i; rfl
      have h0_pre : prefixWord (j' + 1) hj u 0 = u 0 := rfl
      have hsub : n + 1 - (j' + 1) = n - j' := by omega
      change syrIter (n + 1 - (j' + 1)) (backPreimage y₁ (Fin.tail u)) =
        backPreimage ((2 ^ (prefixWord (j' + 1) hj u 0 + 1) * a - 1) / 3) (Fin.tail (prefixWord (j' + 1) hj u))
      rw [hsub, h0_pre, htail_pre]
      exact ih hy1_odd (Fin.tail u) htail_Y j' (by omega)

/-- Every `IsNonDippingGood` backward path from `a ≥ 2 * (B0_nd + 2)` stays `≥ a / 2` throughout. -/
theorem backPreimage_nondipping_ge_half {n a : ℕ} (ha : Odd a)
    (ha_big : 2 * (B0_nd + 2) ≤ (a : ℝ))
    (u : Fin n → ℕ) (hu_nd : IsNonDippingGood u) (hu_Y : wordY n u = (a : ZMod (3 ^ n))) :
    backPreimage a u ∈ NonDippingDepthShell a n := by
  have ⟨hodd, hiter, _⟩ := backPreimage_spec ha u hu_Y
  refine ⟨hodd, hiter, fun r hr => ?_⟩
  set j := n - r
  have hj : j ≤ n := Nat.sub_le n r
  have hr_eq : n - j = r := Nat.sub_sub_self hr
  rw [← hr_eq, syrIter_backPreimage_eq_prefixWord ha u hu_Y j hj]
  have hgen : ∀ (j : ℕ) (hj : j ≤ n), a ≤ 2 * backPreimage a (prefixWord j hj u) := by
    intro j hj
    cases j with
    | zero =>
      simp only [backPreimage]; omega
    | succ j' =>
      set v := prefixWord (j' + 1) hj u
      have hv_Y : wordY (j' + 1) v = (a : ZMod (3 ^ (j' + 1))) := by
        have hp := proj3_wordY_prefix hj u
        rw [hu_Y] at hp
        have hcast : proj3 hj (a : ZMod (3 ^ n)) = (a : ZMod (3 ^ (j' + 1))) := map_natCast _ a
        rw [hcast] at hp; exact hp.symm
      have ⟨_, _, haff⟩ := backPreimage_spec ha v hv_Y
      have hv_good := isNonDippingGood_prefixWord hj hu_nd
      have h32 : 3 ^ (j' + 1) ≤ 2 ^ wordSum v := by
        have hlast := hv_good.1 ⟨j', Nat.lt_succ_self j'⟩
        have hpre : prefixSum v ⟨j', Nat.lt_succ_self j'⟩ = wordSum v := by
          unfold prefixSum wordSum
          have : Finset.univ.filter (fun t : Fin (j' + 1) => t ≤ ⟨j', Nat.lt_succ_self j'⟩) = Finset.univ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
          rw [this]
        rwa [hpre] at hlast
      -- `3^{j'+1} * y + wordC v = 2^{S(v)} * a`, `wordC v ≤ (B0_nd + 2) * 2^{S(v)} ≤ (a/2) * 2^{S(v)}`
      have haff_r : (3 : ℝ) ^ (j' + 1) * (backPreimage a v : ℝ) + (wordC v : ℝ) =
          (2 : ℝ) ^ wordSum v * (a : ℝ) := by exact_mod_cast haff
      have hC_le : (wordC v : ℝ) ≤ (B0_nd + 2) * (2 : ℝ) ^ wordSum v := by
        have hrbo := hv_good.2; unfold wordRbo at hrbo
        have h1 := mul_le_mul_of_nonneg_right hrbo (show (0 : ℝ) ≤ (2 : ℝ) ^ wordSum v by positivity)
        have hc : (2 : ℝ)⁻¹ ^ wordSum v * (2 : ℝ) ^ wordSum v = 1 := by rw [← mul_pow]; norm_num
        linarith [show (wordC v : ℝ) * (2 : ℝ)⁻¹ ^ wordSum v * (2 : ℝ) ^ wordSum v = (wordC v : ℝ) by
          rw [mul_assoc, hc, mul_one]]
      have h32_r : (3 : ℝ) ^ (j' + 1) ≤ (2 : ℝ) ^ wordSum v := by exact_mod_cast h32
      have hreal : (a : ℝ) ≤ 2 * (backPreimage a v : ℝ) := by
        have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ wordSum v := by positivity
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (j' + 1) := by positivity
        have h1 : (2 : ℝ) ^ wordSum v * ((a : ℝ) / 2) ≤ (3 : ℝ) ^ (j' + 1) * (backPreimage a v : ℝ) := by
          nlinarith
        have h2 : (3 : ℝ) ^ (j' + 1) * ((a : ℝ) / 2) ≤ (2 : ℝ) ^ wordSum v * ((a : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h32_r (by positivity)
        nlinarith
      exact_mod_cast hreal
  exact hgen j hj

/-- Single-shell non-dipping harmonic lower bound at depth `n`. -/
theorem nonDippingDepthShell_harmonic_lower {n a X : ℕ} (ha : Odd a)
    (ha_big : 2 * (B0_nd + 2) ≤ (a : ℝ))
    (hX : (a : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ)) :
    (h_m_nd n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n) / (a : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) := by
  let box := wordBox n (6 * n)
  let S := box.filter (fun u => wordSum u ≤ 6 * n ∧ IsNonDippingGood u ∧ wordY n u = (a : ZMod (3 ^ n)))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
  have hmaps : Set.MapsTo (backPreimage a) (S : Set (Fin n → ℕ))
      (((Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n) : Finset ℕ) : Set ℕ) := by
    intro u hu
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hu ⊢
    obtain ⟨_, hS6, hG, hYa⟩ := hu
    have hnd := backPreimage_nondipping_ge_half ha ha_big u hG hYa
    have ⟨hle_real, _⟩ := backPreimage_bounds ha u hYa
    have hx_ge1 : 1 ≤ backPreimage a u := by have := Nat.odd_iff.mp hnd.1; omega
    have hx_leX : backPreimage a u ≤ X := by
      have h2le : (2 : ℝ) ^ wordSum u ≤ (64 : ℝ) ^ n := by
        calc (2 : ℝ) ^ wordSum u ≤ (2 : ℝ) ^ (6 * n) := pow_le_pow_right₀ (by norm_num) hS6
          _ = (64 : ℝ) ^ n := by rw [pow_mul]; norm_num
      have hreal : (backPreimage a u : ℝ) ≤ (X : ℝ) := by
        calc (backPreimage a u : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ n := hle_real
          _ ≤ (a : ℝ) * (64 : ℝ) ^ n / (3 : ℝ) ^ n := by gcongr
          _ = (a : ℝ) * (64 / 3 : ℝ) ^ n := by rw [div_pow]; ring
          _ ≤ (X : ℝ) := hX
      exact_mod_cast hreal
    exact ⟨⟨hx_ge1, hx_leX⟩, hnd⟩
  have hinj : Set.InjOn (backPreimage a) (S : Set (Fin n → ℕ)) := by
    intro u hu v hv heq
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    exact backPreimage_injective ha hu.2.2.2 hv.2.2.2 heq
  have hharm_ge : ((3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u) / (a : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) := by
    have hrew : ((3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u) / (a : ℝ) =
        ∑ u ∈ S, (3 : ℝ) ^ n * wordWeight u / (a : ℝ) := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.mul_sum]
    rw [hrew]
    calc ∑ u ∈ S, (3 : ℝ) ^ n * wordWeight u / (a : ℝ)
        ≤ ∑ u ∈ S, (1 : ℝ) / (backPreimage a u : ℝ) := Finset.sum_le_sum (fun u hu =>
            (backPreimage_bounds ha u (Finset.mem_filter.mp hu).2.2.2).2)
      _ = ∑ x ∈ S.image (backPreimage a), (1 : ℝ) / (x : ℝ) :=
          (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun u hu v hv heq => hinj hu hv heq)).symm
      _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact hmaps hu
  have hS_eq : (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u =
      (3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
        if wordSum u ≤ 6 * n ∧ IsNonDippingGood u ∧ wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0 := by
    congr 1
    rw [tsum_eq_sum (s := box) (fun u hu => ite_eq_right (fun h => hu (mem_wordBox_of_wordSum_le h.1)))]
    rw [← Finset.sum_filter]
  have hsplit : h_m_nd n (a : ZMod (3 ^ n)) ≤
      (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u +
      (3 : ℝ) ^ n * ∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0 := by
    rw [hS_eq, ← mul_add]; unfold h_m_nd
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Summable.tsum_add (summable_wordWeight_ite n _) (summable_wordWeight_ite n _)]
    refine Summable.tsum_le_tsum (fun u => ?_) (summable_wordWeight_ite n _)
      ((summable_wordWeight_ite n _).add (summable_wordWeight_ite n _))
    by_cases h6 : wordSum u ≤ 6 * n <;> by_cases hG : IsNonDippingGood u ∧ wordY n u = (a : ZMod (3 ^ n))
    · rw [ite_eq_left hG, ite_eq_left ⟨h6, hG⟩, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_right (by omega)]; linarith
    · rw [ite_eq_left hG, ite_eq_right (fun h => h6 h.1), ite_eq_left (by omega)]; linarith
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2), ite_eq_left (by omega)]
      linarith [wordWeight_nonneg u]
  have hnum : h_m_nd n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n ≤ (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u := by
    linarith [chernoff_six_bound n]
  exact (div_le_div_of_nonneg_right hnum ha_pos.le).trans hharm_ge

/-- **Theorem (`Wave 240C` Theorem 2A(2) — Non-Dipping Backward-Tree `c_nd / a` Log-Density Floor):**
Conditional ONLY on `TaoProp114`, there exists a universal `c_nd > 0` such that for EVERY
non-cyclic odd `a` with `¬ 3 ∣ a` and `a ≥ 2 * (B0_nd + 2)`,
`NonDippingBackwardTree a` has lower logarithmic density at least `c_nd / a`. -/
theorem theorem_nondipping_tree_lower_log_density_inv_a (h_tao : TaoProp114) :
    ∃ c_nd : ℝ, 0 < c_nd ∧
      ∀ a : ℕ, Odd a → ¬ 3 ∣ a → IsNonCyclic a → 2 * (B0_nd + 2) ≤ (a : ℝ) →
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (c_nd / (a : ℝ)) * Real.log (X : ℝ) ≤
            ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ NonDippingBackwardTree a), (1 : ℝ) / (x : ℝ) := by
  obtain ⟨β_nd, hβ_pos, hβ_floor⟩ := theorem_spitzer_nondipping_floor h_tao
  have hlog64_pos : 0 < Real.log (64 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_nd : ℝ := β_nd / (4 * Real.log (64 / 3 : ℝ))
  refine ⟨c_nd, by positivity, fun a ha_odd ha_3 ha_nc ha_big => ?_⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 0 < a)
  obtain ⟨n₀', hn₀'⟩ := exists_pow_lt_of_lt_one (half_pos hβ_pos) (by norm_num : (2187 / 3125 : ℝ) < 1)
  set n₀ : ℕ := max 1 n₀'
  have hchern_n₀ : ∀ n : ℕ, n₀ ≤ n → (2187 / 3125 : ℝ) ^ n ≤ β_nd / 2 := fun n hn =>
    (pow_le_pow_of_le_one (by positivity) (by norm_num) ((le_max_right 1 n₀').trans hn)).trans hn₀'.le
  have hhm_a : ∀ n : ℕ, 1 ≤ n → β_nd ≤ h_m_nd n (a : ZMod (3 ^ n)) := by
    intro n hn; apply hβ_floor n hn
    intro h3; rw [ZMod.val_natCast] at h3
    have hmod3 : a % 3 = (a % 3 ^ n) % 3 := (Nat.mod_mod_of_dvd a (dvd_pow_self 3 (by omega))).symm
    exact ha_3 (by omega)
  set T : ℝ := max 1 (2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)))
  obtain ⟨X₀', hX₀'⟩ := exists_nat_gt (Real.exp T)
  refine ⟨max (a + 2) X₀', fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : 2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp T < (X : ℝ) := lt_of_lt_of_le hX₀' (by exact_mod_cast ((le_max_right _ _).trans hX))
    have h2 := Real.log_lt_log (Real.exp_pos T) h1
    rw [Real.log_exp] at h2
    exact (le_max_right _ _).trans h2.le
  set N : ℕ := Nat.floor (Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ))
  have hXa_ge1 : 1 ≤ (X : ℝ) / (a : ℝ) := (one_le_div ha_pos).mpr (by exact_mod_cast (by omega : a ≤ X))
  have hdiv_nonneg : 0 ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
    div_nonneg (Real.log_nonneg hXa_ge1) hlog64_pos.le
  have hN_gt : Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_ge_n₀ : n₀ ≤ N := by
    have hreal : (n₀ : ℝ) < (N : ℝ) + 1 := by
      rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
      have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 1 ≤ a))
      have h1 : (n₀ : ℝ) * Real.log (64 / 3 : ℝ) < Real.log (X : ℝ) - Real.log (a : ℝ) := by
        push_cast at hlogX_ge; nlinarith
      linarith [(lt_div_iff₀ hlog64_pos).mpr h1]
    exact Nat.le_of_lt_succ (by exact_mod_cast hreal)
  have hdisj_sum : ∑ n ∈ Finset.Icc n₀ N,
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingBackwardTree a), (1 : ℝ) / (x : ℝ) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨n, _, hxn⟩ := hx
      rw [Finset.mem_filter] at hxn ⊢; exact ⟨hxn.1, ⟨hxn.2.1, n, hxn.2.2⟩⟩
    · intro m _ n _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hxm hxn
      rw [Finset.mem_filter] at hxm hxn
      exact Set.disjoint_left.mp (depthShell_disjoint ha_nc hne) ⟨hxm.2.1, hxm.2.2.1⟩ ⟨hxn.2.1, hxn.2.2.1⟩
  have hshell_ge : ∀ n ∈ Finset.Icc n₀ N,
      β_nd / (2 * (a : ℝ)) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hn_le_real : (n : ℝ) ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hdiv_nonneg)
    have hX_n : (a : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ) := by
      have h1 := (le_div_iff₀ hlog64_pos).mp hn_le_real
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hX_pos ha_pos), Real.exp_nat_mul, Real.exp_log (by norm_num),
        le_div_iff₀ ha_pos] at h2
      linarith
    have hlow := nonDippingDepthShell_harmonic_lower ha_odd ha_big hX_n
    have hnum : β_nd / 2 ≤ h_m_nd n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n := by
      linarith [hhm_a n ((le_max_left 1 n₀').trans hn.1), hchern_n₀ n hn.1]
    calc β_nd / (2 * (a : ℝ)) = (β_nd / 2) / (a : ℝ) := by ring
      _ ≤ (h_m_nd n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n) / (a : ℝ) :=
          div_le_div_of_nonneg_right hnum ha_pos.le
      _ ≤ _ := hlow
  have hcount_ge : Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) ≤ ((Finset.Icc n₀ N).card : ℝ) := by
    rw [Nat.card_Icc, show N + 1 - n₀ = N - n₀ + 1 by omega]
    have hcast : ((N - n₀ + 1 : ℕ) : ℝ) = (N : ℝ) + 1 - (n₀ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hN_ge_n₀, Nat.cast_one]; ring
    rw [hcast]; rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
    have hmul : Real.log (X : ℝ) / 2 ≤ Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ) := by
      push_cast at hlogX_ge; linarith
    have hdiv2 := div_le_div_of_nonneg_right hmul hlog64_pos.le
    have hne : Real.log (64 / 3 : ℝ) ≠ 0 := hlog64_pos.ne'
    have hl : Real.log (X : ℝ) / 2 / Real.log (64 / 3 : ℝ) = Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) := by ring
    have hr : (Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ)) / Real.log (64 / 3 : ℝ) =
        (Real.log (X : ℝ) - Real.log (a : ℝ)) / Real.log (64 / 3 : ℝ) - (n₀ : ℝ) := by field_simp
    linarith
  calc (c_nd / (a : ℝ)) * Real.log (X : ℝ)
      = (Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ))) * (β_nd / (2 * (a : ℝ))) := by
        dsimp only [c_nd]; ring
    _ ≤ ((Finset.Icc n₀ N).card : ℝ) * (β_nd / (2 * (a : ℝ))) := mul_le_mul_of_nonneg_right hcount_ge (by positivity)
    _ = ∑ _n ∈ Finset.Icc n₀ N, β_nd / (2 * (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc n₀ N,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ NonDippingDepthShell a n), (1 : ℝ) / (x : ℝ) :=
        Finset.sum_le_sum hshell_ge
    _ ≤ _ := hdisj_sum

/-- Quantitative non-cyclic preimage lemma (`Wave 240C` Lemma 1.1):
for every odd `a ≥ 1` with `¬ 3 ∣ a`, there exists non-cyclic odd `a'` with `¬ 3 ∣ a'`,
`a' ≤ 11 * a`, and `BackwardTree a' ⊆ SyrGrandOrbit a`. -/
theorem exists_noncyclic_coprime_three_bounded {a : ℕ} (ha_odd : Odd a) (ha_3 : ¬ 3 ∣ a) :
    ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧ a' ≤ 11 * a ∧
      (a' = a ∨ syrStep a' = syrStep a ∨ syrStep a' = a) := by
  by_cases hnc : IsNonCyclic a
  · exact ⟨a, ha_odd, ha_3, hnc, by omega, Or.inl rfl⟩
  · unfold IsNonCyclic at hnc; push Not at hnc
    obtain ⟨p, hp1, hpa⟩ := hnc
    have ha_mod3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hstep_eq : ∀ x y e : ℕ, Odd y → 3 * x + 1 = 2 ^ e * y → syrStep x = y := by
      intro x y e hy heq
      have hfac := syrStep_factor x
      have hodd := syrStep_odd x
      have hy_mod : y % 2 = 1 := Nat.odd_iff.mp hy
      have hmatch : 2 ^ syrExp x * syrStep x = 2 ^ e * y := hfac.trans heq
      have hle : ∀ p q u v : ℕ, u % 2 = 1 → v % 2 = 1 → 2 ^ p * u = 2 ^ q * v → p ≤ q → p = q := by
        intro p q u v hu _ he hpq
        by_contra hne
        have hpow : 2 ^ p * (2 ^ (q - p) * v) = 2 ^ p * u := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq, he]
        have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ p) hpow
        have h2u : 2 ∣ u := hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
        omega
      have hexp : syrExp x = e := by
        rcases le_total (syrExp x) e with h1 | h2
        · exact hle _ _ _ _ hodd hy_mod hmatch h1
        · exact (hle _ _ _ _ hy_mod hodd hmatch.symm h2).symm
      rw [hexp] at hmatch
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmatch
    rcases ha_mod3 with h1 | h2
    · have ha1 : 1 ≤ a := by have := Nat.odd_iff.mp ha_odd; omega
      have hsib_step : syrStep (4 * a + 1) = syrStep a := by
        have hfac := syrStep_factor a
        exact hstep_eq (4 * a + 1) (syrStep a) (syrExp a + 2)
          (Nat.odd_iff.mpr (syrStep_odd a)) (by rw [pow_add, show 2 ^ 2 = 4 by decide]; linarith)
      refine ⟨4 * a + 1, ⟨2 * a, by ring⟩, by omega, ?_, by omega, Or.inr (Or.inl hsib_step)⟩
      intro k hk heq
      have hkp_pos : 1 ≤ k * p := Nat.mul_pos hk hp1
      have hleft : syrIter (k * p) (4 * a + 1) = 4 * a + 1 := by
        rw [mul_comm]; exact syrIter_mul_fixed heq p
      have hright : syrIter (k * p) (4 * a + 1) = a := by
        obtain ⟨m, hm⟩ : ∃ m, k * p = m + 1 := ⟨k * p - 1, by omega⟩
        calc syrIter (k * p) (4 * a + 1) = syrIter m (syrStep (4 * a + 1)) := by rw [hm, syrIter]
          _ = syrIter m (syrStep a) := by rw [hsib_step]
          _ = syrIter (k * p) a := by rw [hm, syrIter]
          _ = a := syrIter_mul_fixed hpa k
      omega
    · have ha_ge5 : 5 ≤ a := by have := Nat.odd_iff.mp ha_odd; omega
      set y₀ : ℕ := (2 * a - 1) / 3
      set y₁ : ℕ := (8 * a - 1) / 3
      set y₂ : ℕ := (32 * a - 1) / 3
      have hy0_odd : Odd y₀ := by rw [Nat.odd_iff]; omega
      have hy1_odd : Odd y₁ := by rw [Nat.odd_iff]; omega
      have hy2_odd : Odd y₂ := by rw [Nat.odd_iff]; omega
      have hy0_step : syrStep y₀ = a := hstep_eq y₀ a 1 ha_odd (by dsimp only [y₀]; omega)
      have hy1_step : syrStep y₁ = a := hstep_eq y₁ a 3 ha_odd (by dsimp only [y₁]; omega)
      have hy2_step : syrStep y₂ = a := hstep_eq y₂ a 5 ha_odd (by dsimp only [y₂]; omega)
      have hat_most_one : ∀ u v : ℕ, syrStep u = a → syrStep v = a →
          ¬ IsNonCyclic u → ¬ IsNonCyclic v → u = v := by
        intro u v hu hv hcu hcv
        unfold IsNonCyclic at hcu hcv; push Not at hcu hcv
        obtain ⟨k, hk1, hku⟩ := hcu; obtain ⟨j, hj1, hjv⟩ := hcv
        have hkj_pos : 1 ≤ k * j := Nat.mul_pos hk1 hj1
        have hu_eq : syrIter (k * j) u = u := by rw [mul_comm]; exact syrIter_mul_fixed hku j
        have hv_eq : syrIter (k * j) v = v := syrIter_mul_fixed hjv k
        obtain ⟨m, hm⟩ : ∃ m, k * j = m + 1 := ⟨k * j - 1, by omega⟩
        have hst : syrIter (k * j) u = syrIter (k * j) v := by rw [hm, syrIter, syrIter, hu, hv]
        exact hu_eq.symm.trans (hst.trans hv_eq)
      have hrel1 : y₁ = 4 * y₀ + 1 := by omega
      have hrel2 : y₂ = 4 * y₁ + 1 := by omega
      by_cases h0c : IsNonCyclic y₀
      · by_cases h03 : ¬ 3 ∣ y₀
        · exact ⟨y₀, hy0_odd, h03, h0c, by omega, Or.inr (Or.inr hy0_step)⟩
        · by_cases h1c : IsNonCyclic y₁
          · exact ⟨y₁, hy1_odd, by omega, h1c, by omega, Or.inr (Or.inr hy1_step)⟩
          · by_cases h2c : IsNonCyclic y₂
            · exact ⟨y₂, hy2_odd, by omega, h2c, by omega, Or.inr (Or.inr hy2_step)⟩
            · exact absurd (hat_most_one y₁ y₂ hy1_step hy2_step h1c h2c) (by omega)
      · by_cases h1c : IsNonCyclic y₁
        · by_cases h13 : ¬ 3 ∣ y₁
          · exact ⟨y₁, hy1_odd, h13, h1c, by omega, Or.inr (Or.inr hy1_step)⟩
          · by_cases h2c : IsNonCyclic y₂
            · exact ⟨y₂, hy2_odd, by omega, h2c, by omega, Or.inr (Or.inr hy2_step)⟩
            · exact absurd (hat_most_one y₀ y₂ hy0_step hy2_step h0c h2c) (by omega)
        · exact absurd (hat_most_one y₀ y₁ hy0_step hy1_step h0c h1c) (by omega)

/-- Explicit universal `c_0 / a` lower log-density for any non-cyclic odd `a` with `¬ 3 ∣ a`. -/
theorem backward_tree_lower_log_density_explicit (h_tao : TaoProp114) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ a : ℕ, Odd a → ¬ 3 ∣ a → IsNonCyclic a →
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (c₁ / (a : ℝ)) * Real.log (X : ℝ) ≤
            ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ BackwardTree a), (1 : ℝ) / (x : ℝ) := by
  obtain ⟨β, hβ_pos, hβ_floor⟩ := theorem_2A_uniform_unit_atom_floor h_tao
  have hlog64_pos : 0 < Real.log (64 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c₁ : ℝ := β / (4 * Real.log (64 / 3 : ℝ))
  refine ⟨c₁, by positivity, fun a ha_odd ha_3 ha_nc => ?_⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 0 < a)
  obtain ⟨n₀', hn₀'⟩ := exists_pow_lt_of_lt_one (half_pos hβ_pos) (by norm_num : (2187 / 3125 : ℝ) < 1)
  set n₀ : ℕ := max 1 n₀'
  have hchern_n₀ : ∀ n : ℕ, n₀ ≤ n → (2187 / 3125 : ℝ) ^ n ≤ β / 2 := fun n hn =>
    (pow_le_pow_of_le_one (by positivity) (by norm_num) ((le_max_right 1 n₀').trans hn)).trans hn₀'.le
  have hhm_a : ∀ n : ℕ, 1 ≤ n → β ≤ h_m n (a : ZMod (3 ^ n)) := by
    intro n hn; apply hβ_floor n hn
    intro h3; rw [ZMod.val_natCast] at h3
    have hmod3 : a % 3 = (a % 3 ^ n) % 3 := (Nat.mod_mod_of_dvd a (dvd_pow_self 3 (by omega))).symm
    exact ha_3 (by omega)
  set T : ℝ := max 1 (2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)))
  obtain ⟨X₀', hX₀'⟩ := exists_nat_gt (Real.exp T)
  refine ⟨max (a + 2) X₀', fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : 2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp T < (X : ℝ) := lt_of_lt_of_le hX₀' (by exact_mod_cast ((le_max_right _ _).trans hX))
    have h2 := Real.log_lt_log (Real.exp_pos T) h1
    rw [Real.log_exp] at h2
    exact (le_max_right _ _).trans h2.le
  set N : ℕ := Nat.floor (Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ))
  have hXa_ge1 : 1 ≤ (X : ℝ) / (a : ℝ) := (one_le_div ha_pos).mpr (by exact_mod_cast (by omega : a ≤ X))
  have hdiv_nonneg : 0 ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
    div_nonneg (Real.log_nonneg hXa_ge1) hlog64_pos.le
  have hN_gt : Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_ge_n₀ : n₀ ≤ N := by
    have hreal : (n₀ : ℝ) < (N : ℝ) + 1 := by
      rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
      have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 1 ≤ a))
      have h1 : (n₀ : ℝ) * Real.log (64 / 3 : ℝ) < Real.log (X : ℝ) - Real.log (a : ℝ) := by
        push_cast at hlogX_ge; nlinarith
      linarith [(lt_div_iff₀ hlog64_pos).mpr h1]
    exact Nat.le_of_lt_succ (by exact_mod_cast hreal)
  have hdisj_sum : ∑ n ∈ Finset.Icc n₀ N,
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ BackwardTree a), (1 : ℝ) / (x : ℝ) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨n, _, hxn⟩ := hx
      rw [Finset.mem_filter] at hxn ⊢; exact ⟨hxn.1, ⟨hxn.2.1, n, hxn.2.2⟩⟩
    · intro m _ n _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hxm hxn
      rw [Finset.mem_filter] at hxm hxn
      exact Set.disjoint_left.mp (depthShell_disjoint ha_nc hne) hxm.2 hxn.2
  have hshell_ge : ∀ n ∈ Finset.Icc n₀ N,
      β / (2 * (a : ℝ)) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hn_le_real : (n : ℝ) ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hdiv_nonneg)
    have hX_n : (a : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ) := by
      have h1 := (le_div_iff₀ hlog64_pos).mp hn_le_real
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hX_pos ha_pos), Real.exp_nat_mul, Real.exp_log (by norm_num),
        le_div_iff₀ ha_pos] at h2
      linarith
    have hlow := depthShell_harmonic_lower ha_odd hX_n
    have hnum : β / 2 ≤ h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n := by
      linarith [hhm_a n ((le_max_left 1 n₀').trans hn.1), hchern_n₀ n hn.1]
    calc β / (2 * (a : ℝ)) = (β / 2) / (a : ℝ) := by ring
      _ ≤ (h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n) / (a : ℝ) :=
          div_le_div_of_nonneg_right hnum ha_pos.le
      _ ≤ _ := hlow
  have hcount_ge : Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) ≤ ((Finset.Icc n₀ N).card : ℝ) := by
    rw [Nat.card_Icc, show N + 1 - n₀ = N - n₀ + 1 by omega]
    have hcast : ((N - n₀ + 1 : ℕ) : ℝ) = (N : ℝ) + 1 - (n₀ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hN_ge_n₀, Nat.cast_one]; ring
    rw [hcast]; rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
    have hmul : Real.log (X : ℝ) / 2 ≤ Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ) := by
      push_cast at hlogX_ge; linarith
    have hdiv2 := div_le_div_of_nonneg_right hmul hlog64_pos.le
    have hne : Real.log (64 / 3 : ℝ) ≠ 0 := hlog64_pos.ne'
    have hl : Real.log (X : ℝ) / 2 / Real.log (64 / 3 : ℝ) = Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) := by ring
    have hr : (Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ)) / Real.log (64 / 3 : ℝ) =
        (Real.log (X : ℝ) - Real.log (a : ℝ)) / Real.log (64 / 3 : ℝ) - (n₀ : ℝ) := by field_simp
    linarith
  calc (c₁ / (a : ℝ)) * Real.log (X : ℝ)
      = (Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ))) * (β / (2 * (a : ℝ))) := by
        dsimp only [c₁]; ring
    _ ≤ ((Finset.Icc n₀ N).card : ℝ) * (β / (2 * (a : ℝ))) := mul_le_mul_of_nonneg_right hcount_ge (by positivity)
    _ = ∑ _n ∈ Finset.Icc n₀ N, β / (2 * (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc n₀ N,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) :=
        Finset.sum_le_sum hshell_ge
    _ ≤ _ := hdisj_sum

/-- **Universal `c₀ / a` Lower Logarithmic Density for EVERY Odd Attractor Grand Orbit:**
Conditional ONLY on `TaoProp114`, there exists a universal constant `c₀ > 0` (independent of `a`)
such that for every odd `a ≥ 1`, `SyrGrandOrbit a` has lower logarithmic density at least `c₀ / a`. -/
theorem theorem_every_odd_basin_lower_log_density_inv_a (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ a : ℕ, Odd a → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (c₀ / (a : ℝ)) * Real.log (X : ℝ) ≤
          ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a), (1 : ℝ) / (x : ℝ) := by
  obtain ⟨c₁, hc₁, htree⟩ := backward_tree_lower_log_density_explicit h_tao
  refine ⟨c₁ / 22, by positivity, fun a ha_odd => ?_⟩
  set a₁ := syrStep a
  have ha1_odd : Odd a₁ := Nat.odd_iff.mpr (syrStep_odd a)
  have ha1_3 : ¬ 3 ∣ a₁ := by
    intro h3; have hfac := syrStep_factor a
    have : 3 ∣ 3 * a + 1 := hfac ▸ dvd_mul_of_dvd_right h3 _
    omega
  have ha1_le : a₁ ≤ 2 * a := by
    have hfac := syrStep_factor a
    have hexp : 1 ≤ syrExp a := syrExp_pos (Nat.odd_iff.mp ha_odd)
    have h2 : 2 ≤ 2 ^ syrExp a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ syrExp a := Nat.pow_le_pow_right (by decide) hexp
    have ha_ge1 : 1 ≤ a := by have := Nat.odd_iff.mp ha_odd; omega
    nlinarith
  obtain ⟨a', ha'_odd, ha'_3, ha'_nc, ha'_le11, ha'_rel⟩ :=
    exists_noncyclic_coprime_three_bounded ha1_odd ha1_3
  have ha'_le22 : a' ≤ 22 * a := by omega
  have hsub : BackwardTree a' ⊆ SyrGrandOrbit a := by
    rintro x ⟨hodd, n, hn⟩
    refine ⟨hodd, ?_⟩
    rcases ha'_rel with rfl | hst | hst
    · exact ⟨n, 1, by simpa [a₁, syrIter] using hn⟩
    · exact ⟨n + 1, 2, by rw [syrIter_succ_right, hn, hst]; rfl⟩
    · exact ⟨n + 1, 1, by rw [syrIter_succ_right, hn, hst]; rfl⟩
  obtain ⟨X₀, hX₀⟩ := htree a' ha'_odd ha'_3 ha'_nc
  refine ⟨max X₀ 2, fun X hX => ?_⟩
  have hlog_pos : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := (le_max_right X₀ 2).trans hX; omega : 1 ≤ X))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 0 < a)
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := by have := Nat.odd_iff.mp ha'_odd; exact_mod_cast (by omega : 0 < a')
  have hconst_le : (c₁ / 22) / (a : ℝ) ≤ c₁ / (a' : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) ha'_pos]
    have : (a' : ℝ) ≤ 22 * (a : ℝ) := by exact_mod_cast ha'_le22
    nlinarith
  calc ((c₁ / 22) / (a : ℝ)) * Real.log (X : ℝ)
      ≤ (c₁ / (a' : ℝ)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hconst_le hlog_pos
    _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ BackwardTree a'), (1 : ℝ) / (x : ℝ) :=
        hX₀ X ((le_max_left X₀ 2).trans hX)
    _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a), (1 : ℝ) / (x : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hsub hx.2⟩

theorem syrGrandOrbit_subset_collatzGrandOrbit {a : ℕ} (ha : Odd a) :
    SyrGrandOrbit a ⊆ CollatzGrandOrbit a := by
  rintro n ⟨hodd, r, s, hrs⟩
  refine ⟨by have := Nat.odd_iff.mp hodd; omega, ?_⟩
  exact ⟨r + (syrPath r n).sum, s + (syrPath s a).sum, by
    rw [← syrIter_eq_iter r n (Nat.odd_iff.mp hodd), ← syrIter_eq_iter s a (Nat.odd_iff.mp ha), hrs]⟩

theorem syrGrandOrbit_subset_collatzBasin_of_cyclic {a p : ℕ} (_ha : Odd a) (hp : 1 ≤ p)
    (hcyc : syrIter p a = a) : SyrGrandOrbit a ⊆ CollatzBasin a := by
  rintro n ⟨hodd, r, s, hrs⟩
  have hmul := syrIter_mul_fixed hcyc s
  have hs_le : s ≤ s * p := Nat.le_mul_of_pos_right s hp
  have hreach : syrIter (r + (s * p - s)) n = a := by
    rw [syrIter_add, hrs, ← syrIter_add, Nat.add_sub_of_le hs_le, hmul]
  exact ⟨(r + (s * p - s)) + (syrPath (r + (s * p - s)) n).sum,
    (syrIter_eq_iter (r + (s * p - s)) n (Nat.odd_iff.mp hodd)).symm.trans hreach⟩

theorem downwardForwardInvariant_syrGrandOrbit (a : ℕ) :
    DownwardForwardInvariant (fun n => n ∈ SyrGrandOrbit a) := by
  intro n k hodd hn _
  obtain ⟨_, r, s, hrs⟩ := hn
  refine ⟨Nat.odd_iff.mpr (syrIter_odd k n (Nat.odd_iff.mp hodd)), r, k + s, ?_⟩
  rw [← syrIter_add, add_comm k r, syrIter_add, hrs, ← syrIter_add, add_comm s k]

/-- **Theorem 2a (Positive Lower Natural Density for EVERY Odd Attractor Basin `CollatzGrandOrbit a`):**
Conditional ONLY on `(h_tao : TaoProp114)`, for EVERY odd `a ≥ 1`, there exists `c_a > 0` such that
`#((CollatzGrandOrbit a) ∩ [1, X]) ≥ c_a * X` for every `X ≥ a`. -/
theorem theorem_every_odd_basin_lower_nat_density_pos (h_tao : TaoProp114) {a : ℕ} (ha : Odd a) :
    ∃ c_a : ℝ, 0 < c_a ∧ ∀ X : ℕ, a ≤ X →
      c_a * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a)).card : ℝ) := by
  have hnot_log : ¬ LowerLogDensityZeroOdd (fun n => n ∈ SyrGrandOrbit a) := by
    intro hzero
    obtain ⟨c₀, hc₀, hlog⟩ := theorem_every_odd_basin_lower_log_density_inv_a h_tao
    obtain ⟨X₀, hX₀⟩ := hlog a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
    obtain ⟨X, hX_ge, hX_le⟩ := hzero (c₀ / (2 * (a : ℝ))) (by positivity) (max X₀ 2)
    have hX_X₀ : X₀ ≤ X := (le_max_left X₀ 2).trans hX_ge
    have hX_2 : 2 ≤ X := (le_max_right X₀ 2).trans hX_ge
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hge := hX₀ X hX_X₀
    have hfilt_eq : (Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a) =
        (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a) := by
      ext n; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.1, h2⟩
    rw [hfilt_eq] at hX_le
    have : c₀ / (2 * (a : ℝ)) * Real.log (X : ℝ) < (c₀ / (a : ℝ)) * Real.log (X : ℝ) := by
      have : c₀ / (2 * (a : ℝ)) < c₀ / (a : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) ha_pos]; nlinarith
      exact mul_lt_mul_of_pos_right this hlog_pos
    linarith
  have hnot_nat : ¬ LowerNatDensityZeroOdd (fun n => n ∈ SyrGrandOrbit a) := by
    intro hnat
    exact hnot_log
      ((theorem_natural_density_cliff_collapse h_tao (fun n => n ∈ SyrGrandOrbit a)
        (downwardForwardInvariant_syrGrandOrbit a)).mp hnat)
  unfold LowerNatDensityZeroOdd at hnot_nat; push Not at hnot_nat
  obtain ⟨c₁, hc₁, X₀, hge⟩ := hnot_nat
  have ha_ge1 : 1 ≤ a := by have := Nat.odd_iff.mp ha; omega
  set c_a : ℝ := min c₁ ((max X₀ a : ℕ) : ℝ)⁻¹
  have hc_pos : 0 < c_a := lt_min hc₁ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < max X₀ a)))
  refine ⟨c_a, hc_pos, fun X hXa => ?_⟩
  have hsub_col : (Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a) ⊆
      (Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, syrGrandOrbit_subset_collatzGrandOrbit ha hn.2.2⟩
  by_cases hbig : X₀ ≤ X
  · have h1 : c_a * (X : ℝ) ≤ c₁ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg X)
    have h2 : (((Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_col
    linarith [(hge X hbig).le]
  · have hamem : a ∈ (Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ha_ge1, hXa⟩, by omega, 0, 0, rfl⟩
    have hcard_ge1 : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨a, hamem⟩
    have hX_le : (X : ℝ) ≤ ((max X₀ a : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ max X₀ a)
    have hmax_pos : (0 : ℝ) < ((max X₀ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max X₀ a)
    have hmul : ((max X₀ a : ℕ) : ℝ)⁻¹ * (X : ℝ) ≤ 1 := by
      calc _ ≤ ((max X₀ a : ℕ) : ℝ)⁻¹ * ((max X₀ a : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hX_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
    have hca_le : c_a * (X : ℝ) ≤ ((max X₀ a : ℕ) : ℝ)⁻¹ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg X)
    exact (hca_le.trans hmul).trans hcard_ge1

/-- **Theorem 2b (Positive Lower Natural Density for EVERY Cyclic Collatz Basin `CollatzBasin a`):**
For every odd periodic point `a` (e.g., `a = 1` or any nontrivial cycle minimum),
`CollatzBasin a = {n | ∃ k, Collatz.iter k n = a}` has strictly positive lower natural density. -/
theorem theorem_cyclic_basin_lower_nat_density_pos (h_tao : TaoProp114) {a p : ℕ}
    (ha : Odd a) (hp : 1 ≤ p) (hcyc : syrIter p a = a) :
    ∃ c_a : ℝ, 0 < c_a ∧ ∀ X : ℕ, a ≤ X →
      c_a * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzBasin a)).card : ℝ) := by
  have hnot_log : ¬ LowerLogDensityZeroOdd (fun n => n ∈ SyrGrandOrbit a) := by
    intro hzero
    obtain ⟨c₀, hc₀, hlog⟩ := theorem_every_odd_basin_lower_log_density_inv_a h_tao
    obtain ⟨X₀, hX₀⟩ := hlog a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
    obtain ⟨X, hX_ge, hX_le⟩ := hzero (c₀ / (2 * (a : ℝ))) (by positivity) (max X₀ 2)
    have hX_X₀ : X₀ ≤ X := (le_max_left X₀ 2).trans hX_ge
    have hX_2 : 2 ≤ X := (le_max_right X₀ 2).trans hX_ge
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hge := hX₀ X hX_X₀
    have hfilt_eq : (Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a) =
        (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a) := by
      ext n; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.1, h2⟩
    rw [hfilt_eq] at hX_le
    have : c₀ / (2 * (a : ℝ)) * Real.log (X : ℝ) < (c₀ / (a : ℝ)) * Real.log (X : ℝ) := by
      have : c₀ / (2 * (a : ℝ)) < c₀ / (a : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) ha_pos]; nlinarith
      exact mul_lt_mul_of_pos_right this hlog_pos
    linarith
  have hnot_nat : ¬ LowerNatDensityZeroOdd (fun n => n ∈ SyrGrandOrbit a) := by
    intro hnat
    exact hnot_log
      ((theorem_natural_density_cliff_collapse h_tao (fun n => n ∈ SyrGrandOrbit a)
        (downwardForwardInvariant_syrGrandOrbit a)).mp hnat)
  unfold LowerNatDensityZeroOdd at hnot_nat; push Not at hnot_nat
  obtain ⟨c₁, hc₁, X₀, hge⟩ := hnot_nat
  have ha_ge1 : 1 ≤ a := by have := Nat.odd_iff.mp ha; omega
  set c_a : ℝ := min c₁ ((max X₀ a : ℕ) : ℝ)⁻¹
  have hc_pos : 0 < c_a := lt_min hc₁ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < max X₀ a)))
  refine ⟨c_a, hc_pos, fun X hXa => ?_⟩
  have hsub_bas : (Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a) ⊆
      (Finset.Icc 1 X).filter (fun n => n ∈ CollatzBasin a) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, syrGrandOrbit_subset_collatzBasin_of_cyclic ha hp hcyc hn.2.2⟩
  by_cases hbig : X₀ ≤ X
  · have h1 : c_a * (X : ℝ) ≤ c₁ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg X)
    have h2 : (((Finset.Icc 1 X).filter (fun n => Odd n ∧ n ∈ SyrGrandOrbit a)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzBasin a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_bas
    linarith [(hge X hbig).le]
  · have hamem : a ∈ (Finset.Icc 1 X).filter (fun n => n ∈ CollatzBasin a) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ha_ge1, hXa⟩, 0, rfl⟩
    have hcard_ge1 : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzBasin a)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨a, hamem⟩
    have hX_le : (X : ℝ) ≤ ((max X₀ a : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ max X₀ a)
    have hmax_pos : (0 : ℝ) < ((max X₀ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max X₀ a)
    have hmul : ((max X₀ a : ℕ) : ℝ)⁻¹ * (X : ℝ) ≤ 1 := by
      calc _ ≤ ((max X₀ a : ℕ) : ℝ)⁻¹ * ((max X₀ a : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hX_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
    have hca_le : c_a * (X : ℝ) ≤ ((max X₀ a : ℕ) : ℝ)⁻¹ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg X)
    exact (hca_le.trans hmul).trans hcard_ge1

/-- Universal `c₀ / a` upper natural density scaling for every odd attractor basin `CollatzGrandOrbit a`. -/
theorem theorem_every_odd_basin_upper_nat_density_inv_a (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ a : ℕ, Odd a → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (c₀ / (a : ℝ)) * (X : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => n ∈ CollatzGrandOrbit a)).card : ℝ) := by
  obtain ⟨c_log, hc_log, hlog_all⟩ := theorem_every_odd_basin_lower_log_density_inv_a h_tao
  refine ⟨c_log / 2, half_pos hc_log, fun a ha M => ?_⟩
  obtain ⟨X₀, hX₀⟩ := hlog_all a ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
  set c₁ : ℝ := c_log / (a : ℝ)
  have hc₁ : 0 < c₁ := by positivity
  by_contra hno; push Not at hno
  -- Abel summation contradiction, mirroring `corollary_upper_nat_density_B1_pos`
  have habel : ∀ P : ℕ → Prop, ∀ X : ℕ, 1 ≤ X →
      (∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ)) =
        (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) +
        ∑ n ∈ Finset.Icc 1 (X - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro P X hX
    induction X, hX using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self]; rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero]
      by_cases hP1 : P 1
      · have : (Finset.Icc 1 1).filter P = {1} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, hP1⟩⟩
        rw [this]; simp
      · have : (Finset.Icc 1 1).filter P = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          exact fun ⟨⟨h1, h2⟩, hPx⟩ => hP1 ((by omega : x = 1) ▸ hPx)
        rw [this]; simp
    | succ k hk ih =>
      have hIcc_s : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hnot_f : k + 1 ∉ (Finset.Icc 1 k).filter P := fun h => hnot (Finset.mem_filter.mp h).1
      have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc_k, Finset.sum_insert hk_not, hIcc_s, Finset.filter_insert]
      by_cases hPk : P (k + 1)
      · rw [ite_eq_left hPk, Finset.sum_insert hnot_f, Finset.card_insert_of_notMem hnot_f,
          Nat.cast_add, Nat.cast_one, ih]; push_cast; ring
      · rw [ite_eq_right hPk, ih]; push_cast; ring
  have hharm_log : ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
    intro X hX
    induction X, hX using Nat.le_induction with
    | base => simp [Real.log_one]
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hk_not]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiff : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
  set M' := max M 1
  set P : ℕ → Prop := fun n => n ∈ CollatzGrandOrbit a
  set C_M : ℝ := ∑ n ∈ Finset.Icc 1 (M' - 1),
    (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
  set T : ℝ := (2 * (max 0 C_M + c₁)) / c₁
  obtain ⟨X_big, hX_big⟩ := exists_nat_gt (Real.exp T)
  set X : ℕ := max (max M' X₀) (max 2 X_big)
  have hX_ge_M' : M' ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_ge_X₀ : X₀ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX_ge_2 : 2 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX_ge_big : X_big ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hX_ge_M : M ≤ X := le_trans (le_max_left M 1) hX_ge_M'
  have hlower : c₁ * Real.log (X : ℝ) ≤ ∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ) := by
    refine (hX₀ X hX_ge_X₀).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro x hx; rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, syrGrandOrbit_subset_collatzGrandOrbit ha hx.2⟩
  have hhead : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) ≤ c₁ / 2 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [div_le_iff₀ hX_pos]
    have h := (hno X hX_ge_M).le
    change (((Finset.Icc 1 X).filter P).card : ℝ) ≤ (c_log / 2 / (a : ℝ)) * (X : ℝ) at h
    have heq : c_log / 2 / (a : ℝ) = c₁ / 2 := by dsimp only [c₁]; ring
    rwa [heq] at h
  have hsplit : Finset.Icc 1 (X - 1) = Finset.Icc 1 (M' - 1) ∪ Finset.Icc M' (X - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M' - 1)) (Finset.Icc M' (X - 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have htail : ∑ n ∈ Finset.Icc M' (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      (c₁ / 2) * Real.log (X : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc M' (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn; rw [Finset.mem_Icc] at hn
      have hn_M : M ≤ n := (le_max_left M 1).trans hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (le_max_right M 1).trans hn.1; omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff]
      have hcard : (((Finset.Icc 1 n).filter P).card : ℝ) ≤ (c₁ / 2) * (n : ℝ) := by
        have h := (hno n hn_M).le
        change (((Finset.Icc 1 n).filter P).card : ℝ) ≤ (c_log / 2 / (a : ℝ)) * (n : ℝ) at h
        have heq : c_log / 2 / (a : ℝ) = c₁ / 2 := by dsimp only [c₁]; ring
        rwa [heq] at h
      calc _ ≤ ((c₁ / 2) * (n : ℝ)) * ((1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by field_simp
    calc _ ≤ ∑ n ∈ Finset.Icc M' (X - 1), (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
      _ = (c₁ / 2) * ∑ n ∈ Finset.Icc M' (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (c₁ / 2) * ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
          intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      _ ≤ (c₁ / 2) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left (hharm_log X (by omega)) (by positivity)
  have hupper : ∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ) ≤ c₁ / 2 + C_M + (c₁ / 2) * Real.log (X : ℝ) := by
    rw [habel P X (by omega), hsplit, Finset.sum_union hdisj]; linarith
  have hlogX_gt : T < Real.log (X : ℝ) := by
    have h1 : Real.exp T < (X : ℝ) := lt_of_lt_of_le hX_big (by exact_mod_cast hX_ge_big)
    have := Real.log_lt_log (Real.exp_pos T) h1
    rwa [Real.log_exp] at this
  have hcontra : max 0 C_M + c₁ < (c₁ / 2) * Real.log (X : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlogX_gt (half_pos hc₁)
    have hT_eq : (c₁ / 2) * T = max 0 C_M + c₁ := by dsimp only [T]; field_simp
    linarith
  linarith [le_max_right 0 C_M]

/-! ## Section 4: Global Attractor Density Sum Rule & Reciprocal-Sum Convergence -/

private theorem harmonic_sum_le_one_add_log_nd (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 1 = {1} by decide]; simp [Real.log_one]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hdiff : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

/-- **Theorem 3 (`Wave 240C` Theorem 2B(2) — Global Attractor Reciprocal-Sum Convergence):**
Conditional ONLY on `(h_tao : TaoProp114)`, there exists a universal constant `c₀ > 0` such that
for ANY finite collection `S` of odd integers whose Syracuse grand orbits `SyrGrandOrbit a` are
pairwise disjoint (e.g., distinct nontrivial cycles' minima plus `{1}` plus distinct divergent
grand orbits' minima),
`∑ a ∈ S, c₀ / a ≤ 1` and `∑ a ∈ S, 1 / a ≤ 1 / c₀ < ∞`. -/
theorem theorem_global_attractor_reciprocal_sum_bound (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ S : Finset ℕ, (∀ a ∈ S, Odd a) →
        Set.Pairwise (S : Set ℕ) (fun a b => Disjoint (SyrGrandOrbit a) (SyrGrandOrbit b)) →
        ∑ a ∈ S, c₀ / (a : ℝ) ≤ 1 ∧ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ 1 / c₀ := by
  obtain ⟨c₀, hc₀, hlog⟩ := theorem_every_odd_basin_lower_log_density_inv_a h_tao
  refine ⟨c₀, hc₀, fun S hS_odd hS_disj => ?_⟩
  have hsum_le_one : ∑ a ∈ S, c₀ / (a : ℝ) ≤ 1 := by
    by_contra hgt; push Not at hgt
    set ε : ℝ := (∑ a ∈ S, c₀ / (a : ℝ)) - 1
    have hε : 0 < ε := by dsimp only [ε]; linarith
    -- Choose a uniform scale `X` exceeding every `X₀(a)` and `exp(2 / ε)`
    choose X₀ hX₀ using fun a (ha : Odd a) => hlog a ha
    let Xmax : ℕ := S.sup (fun a => if h : Odd a then X₀ a h else 0)
    obtain ⟨X_big, hX_big⟩ := exists_nat_gt (Real.exp (2 / ε))
    set X : ℕ := max (max Xmax 2) X_big
    have hX_ge2 : 2 ≤ X := (le_max_right Xmax 2).trans (le_max_left _ _)
    have hX_ge_big : X_big ≤ X := le_max_right _ _
    have hlogX_gt : 2 / ε < Real.log (X : ℝ) := by
      have h1 : Real.exp (2 / ε) < (X : ℝ) := lt_of_lt_of_le hX_big (by exact_mod_cast hX_ge_big)
      have := Real.log_lt_log (Real.exp_pos (2 / ε)) h1
      rwa [Real.log_exp] at this
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlower : (∑ a ∈ S, c₀ / (a : ℝ)) * Real.log (X : ℝ) ≤
        ∑ a ∈ S, ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a), (1 : ℝ) / (x : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      have hodd_a := hS_odd a ha
      have hXa : X₀ a hodd_a ≤ X := by
        have h1 : (if h : Odd a then X₀ a h else 0) ≤ Xmax := Finset.le_sup (f := fun a => if h : Odd a then X₀ a h else 0) ha
        rw [dite_eq_left hodd_a] at h1
        exact h1.trans ((le_max_left Xmax 2).trans (le_max_left _ _))
      exact hX₀ a hodd_a X hXa
    have hdisj_fin : Set.PairwiseDisjoint (S : Set ℕ)
        (fun a => (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a)) := by
      intro a ha b hb hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      rw [Finset.mem_filter] at hxa hxb
      exact Set.disjoint_left.mp (hS_disj ha hb hne) hxa.2 hxb.2
    have hupper : ∑ a ∈ S, ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ SyrGrandOrbit a), (1 : ℝ) / (x : ℝ) ≤
        1 + Real.log (X : ℝ) := by
      rw [← Finset.sum_biUnion hdisj_fin]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
        (harmonic_sum_le_one_add_log_nd X (by omega))
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨_, _, hx'⟩ := hx
      exact (Finset.mem_filter.mp hx').1
    have h1 : ε * Real.log (X : ℝ) ≤ 1 := by dsimp only [ε]; linarith
    have h2 : 2 < ε * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ hε).mp hlogX_gt; linarith
    linarith
  refine ⟨hsum_le_one, ?_⟩
  have hrew : ∑ a ∈ S, c₀ / (a : ℝ) = c₀ * ∑ a ∈ S, (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hrew] at hsum_le_one
  rw [le_div_iff₀ hc₀, mul_comm]
  exact hsum_le_one

/-- Corollary: for any finite collection `S` of odd representatives of pairwise disjoint
`CollatzGrandOrbit`s (hence also pairwise disjoint cyclic `CollatzBasin`s),
the reciprocal sum `∑ a ∈ S, 1 / a ≤ 1 / c₀`. -/
theorem theorem_disjoint_collatz_basins_reciprocal_sum_bound (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ S : Finset ℕ, (∀ a ∈ S, Odd a) →
        Set.Pairwise (S : Set ℕ) (fun a b => Disjoint (CollatzGrandOrbit a) (CollatzGrandOrbit b)) →
        ∑ a ∈ S, c₀ / (a : ℝ) ≤ 1 ∧ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ 1 / c₀ := by
  obtain ⟨c₀, hc₀, hbound⟩ := theorem_global_attractor_reciprocal_sum_bound h_tao
  refine ⟨c₀, hc₀, fun S hS_odd hS_disj => hbound S hS_odd ?_⟩
  intro a ha b hb hne
  exact Disjoint.mono (syrGrandOrbit_subset_collatzGrandOrbit (hS_odd a ha))
    (syrGrandOrbit_subset_collatzGrandOrbit (hS_odd b hb)) (hS_disj ha hb hne)

/-- Global Attractor Natural-Density Sum Rule:
for any finite family of pairwise disjoint attractor basins `B_i` with lower natural density
constants `c_i` (`∀ X ≥ a_i, c_i * X ≤ #(B_i ∩ [1, X])`), `∑ i, c_i ≤ 1`. -/
theorem theorem_global_attractor_nat_density_sum_rule
    (S : Finset ℕ) (B : ℕ → Set ℕ) (c : ℕ → ℝ)
    (hdisj : Set.Pairwise (S : Set ℕ) (fun a b => Disjoint (B a) (B b)))
    (hlow : ∀ a ∈ S, ∀ X : ℕ, a ≤ X → c a * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n ∈ B a)).card : ℝ)) :
    ∑ a ∈ S, c a ≤ 1 := by
  set X : ℕ := max (S.sup id) 1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdisj_fin : Set.PairwiseDisjoint (S : Set ℕ) (fun a => (Finset.Icc 1 X).filter (fun n => n ∈ B a)) := by
    intro a ha b hb hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hxa hxb
    rw [Finset.mem_filter] at hxa hxb
    exact Set.disjoint_left.mp (hdisj ha hb hne) hxa.2 hxb.2
  have hsum_X : (∑ a ∈ S, c a) * (X : ℝ) ≤ (X : ℝ) := by
    calc (∑ a ∈ S, c a) * (X : ℝ) = ∑ a ∈ S, c a * (X : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ S, (((Finset.Icc 1 X).filter (fun n => n ∈ B a)).card : ℝ) :=
          Finset.sum_le_sum (fun a ha => hlow a ha X ((Finset.le_sup (f := id) ha).trans (le_max_left _ _)))
      _ = ((S.biUnion (fun a => (Finset.Icc 1 X).filter (fun n => n ∈ B a))).card : ℝ) := by
          rw [Finset.card_biUnion hdisj_fin, Nat.cast_sum]
      _ ≤ ((Finset.Icc 1 X).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨_, _, hx'⟩ := hx; exact (Finset.mem_filter.mp hx').1)
      _ = (X : ℝ) := by rw [Nat.card_Icc]; simp
  nlinarith

end Syracuse3Adic

#print axioms Syracuse3Adic.prob_strictNonDipping_ge
#print axioms Syracuse3Adic.h_m_pure_nd_one_eq
#print axioms Syracuse3Adic.theorem_nondipping_pole_kill_linear
#print axioms Syracuse3Adic.deterministic_buffer_immunity
#print axioms Syracuse3Adic.lemma_2_2_spitzer_cylinder_floor
#print axioms Syracuse3Adic.theorem_spitzer_nondipping_floor
#print axioms Syracuse3Adic.theorem_nondipping_tree_lower_log_density_inv_a
#print axioms Syracuse3Adic.theorem_every_odd_basin_lower_log_density_inv_a
#print axioms Syracuse3Adic.theorem_every_odd_basin_upper_nat_density_inv_a
#print axioms Syracuse3Adic.theorem_every_odd_basin_lower_nat_density_pos
#print axioms Syracuse3Adic.theorem_cyclic_basin_lower_nat_density_pos
#print axioms Syracuse3Adic.theorem_global_attractor_reciprocal_sum_bound
#print axioms Syracuse3Adic.theorem_disjoint_collatz_basins_reciprocal_sum_bound
#print axioms Syracuse3Adic.theorem_global_attractor_nat_density_sum_rule
