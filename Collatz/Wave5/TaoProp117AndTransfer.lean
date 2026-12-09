import Collatz.Wave4.DensityAndRenewal

/-!
# The marked renewal process, conductor smoothing, and adaptive descent

`tao_prop_1_17` proves superpolynomial primitive Fourier decay for the exact
Syracuse offset distribution. Its long-crossing estimate counts possible black
columns by the order of nine modulo powers of two and weights them by the
binomial renewal law. The transfer theorems track finite raw-orbit certificates
to the verified floor. Fourier transforms use T4's positive-exponent convention.
-/

namespace Collatz.Wave5
noncomputable section
open Collatz.Theory Collatz.Wave4
open scoped BigOperators

/-! ## Binomial concentration -/

private theorem central_binomial_square (h : ℕ) :
    (2*h+1) * h.centralBinom^2 ≤ 16^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hs : (2*h+3)*(2*h+1) ≤ 4*(h+1)^2 := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (h+1)^2 by positivity)
    calc
      (h+1)^2 * ((2*(h+1)+1)*(h+1).centralBinom^2) =
          (2*h+3)*((h+1)*(h+1).centralBinom)^2 := by ring
      _ = 4*((2*h+3)*(2*h+1))*((2*h+1)*h.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 4*(4*(h+1)^2)*16^h := by gcongr
      _ = (h+1)^2 * 16^(h+1) := by rw [pow_succ]; ring

private theorem choose_square_bound (n j : ℕ) : (n+1) * (n.choose j)^2 ≤ 4^n := by
  obtain ⟨h, he | he⟩ : ∃ h, n = 2*h ∨ n = 2*h+1 := ⟨n/2, by omega⟩
  · subst n
    calc
      _ ≤ (2*h+1) * h.centralBinom^2 := by
        gcongr
        apply Nat.choose_le_centralBinom
      _ ≤ 16^h := central_binomial_square h
      _ = 4^(2*h) := by rw [pow_mul]; rfl
  · subst n
    have hj := Nat.choose_le_middle j (2*h+1)
    rw [show (2*h+1)/2 = h by omega] at hj
    have hmid : (h+1).centralBinom = 2*(2*h+1).choose h := by
      rw [Nat.centralBinom, show 2*(h+1) = (2*h+1)+1 by omega,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      omega
    have hodd : 2*(2*h+1).choose j ≤ (h+1).centralBinom := by rw [hmid]; gcongr
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by decide)
    calc
      4 * ((2*h+1+1) * ((2*h+1).choose j)^2) =
          (2*h+1+1) * (2*(2*h+1).choose j)^2 := by ring
      _ ≤ (2*(h+1)+1) * (h+1).centralBinom^2 := by gcongr; omega
      _ ≤ 16^(h+1) := central_binomial_square _
      _ = 4 * 4^(2*h+1) := by rw [pow_succ, pow_succ, pow_mul]; ring

/-- Point-mass bound for every fair binomial law, including the zero-trial law. -/
theorem fair_binomial_atom_le (n j : ℕ) :
    (n.choose j : ℝ) / 2^n ≤ 1 / Real.sqrt ((n : ℝ)+1) := by
  have hb : ((n : ℝ)+1) * (n.choose j : ℝ)^2 ≤ (4 : ℝ)^n := by
    exact_mod_cast choose_square_bound n j
  have hs : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
  rw [hs] at hb
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact hb

/-! ## Marked pairs, holding times, and first passage -/

/-- The factor paid at a marked pair, with the wait already included in `B`. -/
def whiteVisitFactor {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (j B : ℕ) : ℝ :=
  if ε < phaseDistance (renewalFrequency k j B ξ) then Real.exp (-2 * ε^2) else 1

/-- The white-count Laplace transform for an arbitrary incoming lattice point. -/
def whiteLaplace {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) : ℝ :=
  renewalMean m fun ss ↦ Real.exp (-2 * ε^2 * (whiteCount k ξ ε j B ss : ℝ))

/-- Probability of at least one marked white visit in a prescribed finite horizon. -/
def whiteHitMass {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) : ℝ :=
  renewalMean m fun ss => if 0 < whiteCount k ξ ε j B ss then 1 else 0

/-- Stop at the first pair of total three. A payoff receives the remaining horizon,
the zero-based index of the marked pair and the cumulative wait including it.
If the horizon expires first, the payoff is zero. -/
def firstMarkMean (f : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | m+1, j, B => ∑' s, renewalWeight s *
      (if s = 1 then f m j (B+3) else firstMarkMean f m (j+1) (B+(s+2)))

private theorem pairWeight_nonneg (s : ℕ) : 0 ≤ renewalWeight s := by
  unfold renewalWeight
  positivity

private theorem weighted_summable {f : ℕ → ℝ} (h : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    Summable (fun s ↦ renewalWeight s * f s) :=
  renewalWeight_hasSum.summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (pairWeight_nonneg s) (h s).1)
    (fun s ↦ mul_le_of_le_one_right (pairWeight_nonneg s) (h s).2)

private theorem weighted_unit {f : ℕ → ℝ} (h : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    0 ≤ ∑' s, renewalWeight s * f s ∧ (∑' s, renewalWeight s * f s) ≤ 1 :=
  ⟨tsum_nonneg (fun s ↦ mul_nonneg (pairWeight_nonneg s) (h s).1),
   ((weighted_summable h).tsum_le_tsum
      (fun s ↦ mul_le_of_le_one_right (pairWeight_nonneg s) (h s).2)
      renewalWeight_hasSum.summable).trans_eq renewalWeight_hasSum.tsum_eq⟩

private theorem renew_scale (m : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    renewalMean m (fun ss ↦ c * f ss) = c * renewalMean m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [renewalMean, ih, mul_left_comm (renewalWeight _), tsum_mul_left]

private theorem whiteFactor_unit {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (j B : ℕ) :
    0 ≤ whiteVisitFactor ξ ε j B ∧ whiteVisitFactor ξ ε j B ≤ 1 := by
  unfold whiteVisitFactor
  split
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ε])⟩
  · norm_num

/-- The exact one-pair killed-walk recurrence. Unmarked pairs still move both coordinates. -/
theorem whiteLaplace_step {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) :
    whiteLaplace ξ ε (m+1) j B = ∑' s, renewalWeight s *
      ((if s = 1 then whiteVisitFactor ξ ε j (B+3) else 1) *
        whiteLaplace ξ ε m (j+1) (B+(s+2))) := by
  unfold whiteLaplace
  rw [renewalMean]
  apply tsum_congr
  intro s
  congr 1
  rw [← renew_scale]
  congr 1
  funext ss
  rw [whiteCount, Nat.cast_add, mul_add, Real.exp_add]
  congr 1
  by_cases hs : s = 1
  · subst s
    by_cases hp : ε < phaseDistance (renewalFrequency k j (B+3) ξ) <;>
      simp [whiteVisitFactor, hp]
  · simp [hs]

private theorem whiteLaplace_unit {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) :
    0 ≤ whiteLaplace ξ ε m j B ∧ whiteLaplace ξ ε m j B ≤ 1 := by
  induction m generalizing j B with
  | zero => simp [whiteLaplace, renewalMean, whiteCount]
  | succ m ih =>
    rw [whiteLaplace_step]
    apply weighted_unit
    intro s
    have h := ih (j+1) (B+(s+2))
    split
    · have hf := whiteFactor_unit ξ ε j (B+3)
      exact ⟨mul_nonneg hf.1 h.1, (mul_le_of_le_one_right hf.1 h.2).trans hf.2⟩
    · simpa only [one_mul] using h

private theorem firstMark_unit {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ m j B, 0 ≤ f m j B ∧ f m j B ≤ 1) (m j B : ℕ) :
    0 ≤ firstMarkMean f m j B ∧ firstMarkMean f m j B ≤ 1 := by
  induction m generalizing j B with
  | zero => simp [firstMarkMean]
  | succ m ih =>
    rw [firstMarkMean]
    apply weighted_unit
    intro s
    split
    · exact hf _ _ _
    · exact ih _ _

private theorem noMarkWeight :
    HasSum (fun s ↦ if s = 1 then (0 : ℝ) else renewalWeight s) (3/4) := by
  convert renewalWeight_hasSum.sub (hasSum_ite_eq (1 : ℕ) (1/4 : ℝ)) using 1
  · ext s
    by_cases h : s = 1
    · subst s
      norm_num [renewalWeight]
    · simp [h]
  · norm_num

/-- Finite first-passage disintegration for the actual white-visit transform.
The no-mark remainder is geometric, and the continuation uses the joint
time and cumulative wait at the first mark. -/
theorem whiteLaplace_first_mark {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) :
    whiteLaplace ξ ε m j B = (3/4 : ℝ)^m +
      firstMarkMean (fun r i b ↦ whiteVisitFactor ξ ε i b * whiteLaplace ξ ε r (i+1) b)
        m j B := by
  let f (r i b : ℕ) := whiteVisitFactor ξ ε i b * whiteLaplace ξ ε r (i+1) b
  have hf (r i b : ℕ) : 0 ≤ f r i b ∧ f r i b ≤ 1 := by
    have h := whiteFactor_unit ξ ε i b
    have h' := whiteLaplace_unit ξ ε r (i+1) b
    exact ⟨mul_nonneg h.1 h'.1, (mul_le_of_le_one_right h.1 h'.2).trans h.2⟩
  change whiteLaplace ξ ε m j B = _ + firstMarkMean f m j B
  induction m generalizing j B with
  | zero => simp [whiteLaplace, whiteCount, renewalMean, firstMarkMean]
  | succ m ih =>
    let g (s : ℕ) := if s = 1 then f m j (B+3) else firstMarkMean f m (j+1) (B+(s+2))
    have hg (s : ℕ) : 0 ≤ g s ∧ g s ≤ 1 := by
      dsimp [g]
      split
      · exact hf _ _ _
      · exact firstMark_unit hf _ _ _
    have H := (noMarkWeight.mul_right ((3/4 : ℝ)^m)).add (weighted_summable hg).hasSum
    rw [whiteLaplace_step, firstMarkMean]
    convert H.tsum_eq using 1
    · apply tsum_congr
      intro s
      by_cases hs : s = 1
      · subst s
        simp [g, f]
      · simp only [g, hs, ite_false, one_mul]
        rw [ih]
        ring
    · rw [pow_succ]
      ring

private theorem totalPairTilt (x y : ℝ) (hy : 0 ≤ y) (hy' : y < 2) :
    HasSum (fun s ↦ renewalWeight s * (x * y^(s+2))) (x * (y/(2-y))^2) := by
  have hn : ‖y/2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have H := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_norm_lt_one hn)).mul_right (x*(y/2)^2)
  convert H using 1
  · ext s
    simp only [renewalWeight, show y/2 = (1/2)*y by ring, mul_pow, pow_add]
    ring
  · have hn' : 1-y/2 ≠ 0 := by linarith
    have hd : 2-y ≠ 0 := by linarith
    field_simp
    ring

private theorem unmarkedPairTilt (x y : ℝ) (hy : 0 ≤ y) (hy' : y < 2) :
    HasSum (fun s ↦ if s = 1 then 0 else renewalWeight s * (x * y^(s+2)))
      (x * (y/(2-y))^2 - x*y^3/4) := by
  convert (totalPairTilt x y hy hy').sub (hasSum_ite_eq (1 : ℕ) (x*y^3/4)) using 1
  ext s
  by_cases hs : s = 1
  · subst s
    norm_num [renewalWeight]
    ring
  · simp [hs]

/-- Truncated bivariate generating function of the first marked pair. The powers record
the one-based arrival index and the cumulative vertical wait at that arrival. -/
theorem firstMark_joint_pgf (x y : ℝ) (hy : 0 ≤ y) (hy' : y < 2) (m j B : ℕ) :
    firstMarkMean (fun _ i b ↦ x^(i+1) * y^b) m j B =
      x^j * y^B * (x*y^3/4) *
        ∑ r ∈ Finset.range m, (x*(y/(2-y))^2 - x*y^3/4)^r := by
  let a := x*y^3/4
  let u := x*(y/(2-y))^2 - a
  induction m generalizing j B with
  | zero => simp [firstMarkMean]
  | succ m ih =>
    let S := ∑ r ∈ Finset.range m, u^r
    have hu := unmarkedPairTilt x y hy hy'
    have H := (hasSum_ite_eq (1 : ℕ) (x^j*y^B*a)).add
      (hu.mul_right (x^j*y^B*a*S))
    rw [firstMarkMean]
    convert H.tsum_eq using 1
    · apply tsum_congr
      intro s
      by_cases hs : s = 1
      · subst s
        simp [a, renewalWeight, pow_succ]
        ring
      · simp only [hs, ite_false, zero_add]
        rw [ih]
        change renewalWeight s * (x^(j+1) * y^(B+(s+2)) * a * S) = _
        rw [pow_succ, pow_add y B]
        ring
    · have hgeom : (∑ r ∈ Finset.range (m+1), u^r) = 1 + u*S := by
        rw [Finset.sum_range_succ']
        simp [S, pow_succ', Finset.mul_sum, add_comm]
      change x^j*y^B*a*(∑ r ∈ Finset.range (m+1), u^r) = x^j*y^B*a + u*(x^j*y^B*a*S)
      rw [hgeom]
      ring

/-- Uniform joint tail of the holding increment. A mark beyond the finite horizon
does not contribute. The sum of horizontal and vertical displacements is tested. -/
theorem firstMark_joint_tail (m R : ℕ) :
    firstMarkMean (fun _ i b ↦ if R ≤ i+1+b then 1 else 0) m 0 0 ≤
      3 / (33/32 : ℝ)^R := by
  let t : ℝ := 33/32
  let f (_ i b : ℕ) : ℝ := if R ≤ i+1+b then 1 else 0
  have hf (r i b : ℕ) : 0 ≤ f r i b ∧ f r i b ≤ 1 := by
    dsimp [f]
    split <;> norm_num
  have hpay (r i b : ℕ) : f r i b ≤ t^(i+1+b) / t^R := by
    dsimp [f]
    split
    next he =>
      apply (le_div_iff₀ (by positivity : 0 < t^R)).mpr
      simpa using pow_le_pow_right₀ (show 1 ≤ t by norm_num [t]) he
    next => positivity
  have hb (r j B : ℕ) : firstMarkMean f r j B ≤ 3 * (t^(j+B)/t^R) := by
    induction r generalizing j B with
    | zero => simp only [firstMarkMean]; positivity
    | succ r ih =>
      let G := t^(j+B) / t^R
      let a := t*t^3/4
      let u := t*(t/(2-t))^2-a
      let g (s : ℕ) := if s = 1 then f r j (B+3) else firstMarkMean f r (j+1) (B+(s+2))
      have hg (s : ℕ) : 0 ≤ g s ∧ g s ≤ 1 := by
        dsimp [g]
        split
        · exact hf r j (B+3)
        · exact firstMark_unit hf r (j+1) (B+(s+2))
      have H := (hasSum_ite_eq (1 : ℕ) (G*a)).add
        ((unmarkedPairTilt t t (by norm_num [t]) (by norm_num [t])).mul_right (3*G))
      rw [firstMarkMean]
      refine ((weighted_summable hg).tsum_le_tsum ?_ H.summable).trans ?_
      · intro s
        by_cases hs : s = 1
        · subst s
          simp only [g, ite_true, zero_mul, add_zero]
          apply (mul_le_mul_of_nonneg_left (hpay r j (B+3)) (pairWeight_nonneg 1)).trans_eq
          have he : j+1+(B+3) = j+B+4 := by omega
          rw [he, pow_add t (j+B)]
          norm_num [G, a, renewalWeight, t]
          ring
        · simp only [g, hs, ite_false, zero_add]
          apply (mul_le_mul_of_nonneg_left (ih (j+1) (B+(s+2))) (pairWeight_nonneg s)).trans_eq
          have he : j+1+(B+(s+2)) = j+B+(s+2)+1 := by omega
          rw [he, pow_succ, pow_add t (j+B)]
          dsimp [G]
          ring
      · rw [H.tsum_eq]
        change G*a + u*(3*G) ≤ 3*G
        have h : a + 3*u ≤ 3 := by norm_num [a, u, t]
        have hG : 0 ≤ G := by dsimp [G]; positivity
        nlinarith [mul_le_mul_of_nonneg_right h hG]
  simpa [f, t, div_eq_mul_inv] using hb m 0 0

/-- Test the first marked pair strictly above the height `s` before the horizon. -/
def markedPassageMean (s : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | m+1, j, B => ∑' u, renewalWeight u * (if u = 1 ∧ s < B+3 then f m j (B+3)
      else markedPassageMean s f m (j+1) (B+(u+2)))

private theorem markedPassage_above {s B : ℕ} (hs : s ≤ B) (f : ℕ → ℕ → ℕ → ℝ) (m j : ℕ) :
    markedPassageMean s f m j B = firstMarkMean f m j B := by
  induction m generalizing j B with
  | zero => rfl
  | succ m ih =>
    have ht : s < B+3 := by omega
    simp only [markedPassageMean, firstMarkMean, ht, and_true]
    apply tsum_congr
    intro u
    rw [ih (by omega)]

/-- Crossing on a marked raw pair pays immediately. Crossing on an unmarked raw pair
starts a fresh joint holding increment at the actual crossing position. -/
theorem markedPassage_raw_step (s : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (m j B : ℕ) :
    markedPassageMean s f (m+1) j B = ∑' u, renewalWeight u *
      (if s < B+(u+2) then
        if u = 1 then f m j (B+3) else firstMarkMean f m (j+1) (B+(u+2))
       else markedPassageMean s f m (j+1) (B+(u+2))) := by
  rw [markedPassageMean]
  apply tsum_congr
  intro u
  by_cases hu : u = 1
  · subst u
    simp
  · by_cases hc : s < B+(u+2)
    · simp [hc, hu, markedPassage_above hc.le]
    · simp [hu, hc]

private theorem firstMark_shift (f : ℕ → ℕ → ℕ → ℝ) (m p t j B : ℕ) :
    firstMarkMean f m (p+j) (t+B) =
      firstMarkMean (fun r i b ↦ f r (p+i) (t+b)) m j B := by
  induction m generalizing j B with
  | zero => rfl
  | succ m ih => simp only [firstMarkMean, Nat.add_assoc, ih]

private theorem firstMark_mono_unit (f g : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ r i b, 0 ≤ f r i b ∧ f r i b ≤ 1)
    (hg : ∀ r i b, 0 ≤ g r i b ∧ g r i b ≤ 1)
    (h : ∀ r i b, f r i b ≤ g r i b) (m j B : ℕ) :
    firstMarkMean f m j B ≤ firstMarkMean g m j B := by
  induction m generalizing j B with
  | zero => rfl
  | succ m ih =>
    rw [firstMarkMean, firstMarkMean]
    have hb (F : ℕ → ℕ → ℕ → ℝ) (hF : ∀ r i b, 0 ≤ F r i b ∧ F r i b ≤ 1) (u : ℕ) :
        let v := if u = 1 then F m j (B+3) else firstMarkMean F m (j+1) (B+(u+2))
        0 ≤ v ∧ v ≤ 1 := by
      dsimp
      split
      · exact hF _ _ _
      · exact firstMark_unit hF _ _ _
    apply (weighted_summable (hb f hf)).tsum_le_tsum _ (weighted_summable (hb g hg))
    intro u
    apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg u)
    split
    · exact h _ _ _
    · exact ih _ _

/-- Conditional on a raw crossing at height `B`, an additional wait for a mark
increases the landing height by at least `R` with exponentially small probability. -/
theorem markedPassage_after_crossing_tail (s m j B R : ℕ) (hs : s ≤ B) :
    markedPassageMean s (fun _ _ b ↦ if B+R ≤ b then 1 else 0) m j B ≤
      3 / (33/32 : ℝ)^R := by
  rw [markedPassage_above hs]
  have hshift := firstMark_shift (fun _ _ b ↦ if B+R ≤ b then 1 else 0) m j B 0 0
  simp only [Nat.add_zero, Nat.add_le_add_iff_left] at hshift
  rw [hshift]
  refine (firstMark_mono_unit _ _ ?_ ?_ ?_ m 0 0).trans (firstMark_joint_tail m R)
  · intro r i b; split <;> norm_num
  · intro r i b; split <;> norm_num
  · intro r i b
    split_ifs <;> norm_num
    omega

private theorem pairMultiplicity (a e : ℕ) :
    (∑ s ∈ Finset.range (e+1), (s+1)*a.multichoose (e-s)) = (a+2).multichoose e := by
  have h₁ (n : ℕ) : (∑ p ∈ Finset.antidiagonal n, a.multichoose p.2) = (a+1).multichoose n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.Nat.sum_antidiagonal_succ, Nat.multichoose_succ_succ, ← ih]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (i+1)*a.multichoose j)]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [zero_add, one_mul, add_mul, one_mul, Finset.sum_add_distrib]
    simp only [add_mul, one_mul, Finset.sum_add_distrib] at ih
    rw [ih, h₁, Nat.multichoose_succ_succ (a+1) e, Nat.multichoose_succ_succ a e]
    rw [show a+1+1 = a+2 by omega]
    ac_rfl

private theorem zeroRenewal (m : ℕ) : renewalMean m (fun _ ↦ 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [renewalMean, ih]

/-- Negative-binomial point mass of the total excess over the minimal `2*m` wait. -/
theorem pairExcess_mass (m e : ℕ) :
    renewalMean m (fun ss ↦ if ss.sum = e then 1 else 0) =
      ((2*m).multichoose e : ℝ) * (1/2 : ℝ)^(2*m+e) := by
  induction m generalizing e with
  | zero => cases e <;> simp [renewalMean]
  | succ m ih =>
    rw [renewalMean]
    rw [tsum_eq_sum (s := Finset.range (e+1)) (fun s hs ↦ ?_)]
    · calc
        _ = ∑ s ∈ Finset.range (e+1),
              ((s+1)*((2*m).multichoose (e-s)) : ℕ) * (1/2 : ℝ)^(2*(m+1)+e) := by
            apply Finset.sum_congr rfl
            intro s hs
            have hse : s ≤ e := by simpa [Nat.lt_succ_iff] using hs
            have he (ss : List ℕ) : (s::ss).sum = e ↔ ss.sum = e-s := by
              simp only [List.sum_cons]
              omega
            simp_rw [he, ih]
            have hex : 2*(m+1)+e = (s+2)+(2*m+(e-s)) := by omega
            rw [hex, pow_add]
            push_cast
            unfold renewalWeight
            ring
        _ = _ := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, pairMultiplicity]
            congr 3
    · have hse : e < s := by simpa [Nat.succ_le_iff] using hs
      have he (ss : List ℕ) : (s::ss).sum ≠ e := by
        simp only [List.sum_cons]
        omega
      simp only [he, ite_false, zeroRenewal, mul_zero]

private theorem renewalMean_append (m n : ℕ) (f : List ℕ → ℝ) :
    renewalMean (m+n) f =
      renewalMean m (fun u ↦ renewalMean n (fun v ↦ f (u++v))) := by
  induction m generalizing f with
  | zero => simp [renewalMean]
  | succ m ih => simp only [Nat.succ_add, renewalMean, ih, List.cons_append]

private theorem renew_unit (m : ℕ) (f : List ℕ → ℝ) (hf : ∀ ss, 0 ≤ f ss ∧ f ss ≤ 1) :
    0 ≤ renewalMean m f ∧ renewalMean m f ≤ 1 := by
  induction m generalizing f with
  | zero => exact hf []
  | succ m ih => exact weighted_unit (fun s ↦ ih _ (fun ss ↦ hf (s::ss)))

private theorem renew_add_unit (m : ℕ) (f g : List ℕ → ℝ)
    (hf : ∀ ss, 0 ≤ f ss ∧ f ss ≤ 1) (hg : ∀ ss, 0 ≤ g ss ∧ g ss ≤ 1) :
    renewalMean m (fun ss ↦ f ss + g ss) = renewalMean m f + renewalMean m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [renewalMean, ih _ _ (fun ss ↦ hf (_::ss)) (fun ss ↦ hg (_::ss)), mul_add]
    exact (weighted_summable (fun s ↦ renew_unit m _ (fun ss ↦ hf (s::ss)))).tsum_add
      (weighted_summable (fun s ↦ renew_unit m _ (fun ss ↦ hg (s::ss))))

private theorem finiteExcessTest (m d : ℕ) (f : ℕ → ℝ) (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) :
    renewalMean m (fun ss ↦ if ss.sum < d then f ss.sum else 0) =
      ∑ e ∈ Finset.range d, f e * (((2*m).multichoose e : ℝ) * (1/2 : ℝ)^(2*m+e)) := by
  induction d with
  | zero => simp [zeroRenewal]
  | succ d ih =>
    let g (ss : List ℕ) : ℝ := if ss.sum < d then f ss.sum else 0
    let h (ss : List ℕ) : ℝ := if ss.sum = d then f d else 0
    have he (ss : List ℕ) : (if ss.sum < d+1 then f ss.sum else 0) = g ss + h ss := by
      by_cases ht : ss.sum < d
      · simp [g, h, ht, Nat.lt_succ_of_lt ht, ht.ne]
      · by_cases hd : ss.sum = d
        · simp [g, h, hd]
        · have ht' : ¬ss.sum < d+1 := by omega
          simp [g, h, hd, ht, ht']
    have hg (ss : List ℕ) : 0 ≤ g ss ∧ g ss ≤ 1 := by
      dsimp [g]; split; exact hf _; norm_num
    have hh (ss : List ℕ) : 0 ≤ h ss ∧ h ss ≤ 1 := by
      dsimp [h]; split; exact hf _; norm_num
    simp_rw [he]
    rw [renew_add_unit m g h hg hh, Finset.sum_range_succ]
    have H : renewalMean m h =
        f d * renewalMean m (fun ss ↦ if ss.sum = d then 1 else 0) := by
      rw [← renew_scale]
      congr 1
      funext ss
      simp [h, mul_ite]
    rw [H, pairExcess_mass]
    exact congrArg (· + _) ih

/-- Exact first passage of the unmarked pair process through height `s`, landing at
`2*(m+1)+d` at pair `m+1`. Positive waits make the preterminal height test sufficient.
The sum resolves all possible preterminal heights, including the initial atom. -/
theorem rawCrossing_mass (m d s : ℕ) (hs : s < 2*(m+1)+d) :
    renewalMean (m+1) (fun ss ↦ if 2*m + ss.dropLast.sum ≤ s ∧
        s < 2*(m+1) + ss.sum ∧ ss.sum = d then 1 else 0) =
      ∑ e ∈ Finset.range (d+1), (if 2*m+e ≤ s then renewalWeight (d-e) else 0) *
        (((2*m).multichoose e : ℝ) * (1/2 : ℝ)^(2*m+e)) := by
  rw [renewalMean_append m 1]
  let f (e : ℕ) := if 2*m+e ≤ s then renewalWeight (d-e) else 0
  have hf (e : ℕ) : 0 ≤ f e ∧ f e ≤ 1 := by
    dsimp [f]
    split
    · exact ⟨pairWeight_nonneg _, (renewalWeight_hasSum.summable.le_tsum (d-e)
        (fun i _ ↦ pairWeight_nonneg i)).trans_eq renewalWeight_hasSum.tsum_eq⟩
    · norm_num
  convert finiteExcessTest m (d+1) f hf using 2
  funext u
  simp only [renewalMean, List.dropLast_concat, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  by_cases he : u.sum ≤ d
  · simp only [Nat.lt_succ_iff, he, ite_true]
    have hiff (b : ℕ) : (2*m+u.sum ≤ s ∧ s < 2*(m+1)+(u.sum+b) ∧ u.sum+b=d) ↔
        b=d-u.sum ∧ 2*m+u.sum ≤ s := by omega
    simp_rw [hiff]
    by_cases hz : 2*m+u.sum ≤ s
    · simp [f, hz, mul_ite, tsum_ite_eq]
    · simp [f, hz]
  · have hiff (b : ℕ) : u.sum+b ≠ d := by omega
    simp [he, hiff]

/-- Unrestricted marked-renewal Green mass at a fixed pair index. In physical
coordinates the pair index is `m+1` and the vertical level is `2*m+3+e`.
The count is a single binomial coefficient even when earlier pairs were marked. -/
theorem markedEndpoint_mass (m e : ℕ) :
    renewalMean (m+1) (fun ss ↦ if ss.getLast? = some 1 ∧ ss.dropLast.sum = e then 1 else 0) =
      1/4 * (((2*m+e-1).choose e : ℝ) * (1/2 : ℝ)^(2*m+e)) := by
  rw [renewalMean_append m 1]
  have hr (u : List ℕ) :
      renewalMean 1 (fun v : List ℕ ↦
        if (u++v).getLast? = some 1 ∧ (u++v).dropLast.sum = e then 1 else 0) =
      1/4 * (if u.sum = e then 1 else 0 : ℝ) := by
    simp only [renewalMean, List.getLast?_concat, List.dropLast_concat, Option.some.injEq]
    by_cases h : u.sum = e
    · simp [h, mul_ite, tsum_ite_eq, renewalWeight]
      norm_num
    · simp [h]
  simp_rw [hr]
  rw [renew_scale, pairExcess_mass, Nat.multichoose_eq]

/-- At physical level `2*m+3+e` this marked endpoint has mass at most
`1 / (8*sqrt(2*m+e))` when `2*m+e > 0`. The square form also covers the origin. -/
theorem markedEndpoint_local_bound (m e : ℕ) :
    (2*m+e : ℝ) * (renewalMean (m+1) (fun ss ↦
      if ss.getLast? = some 1 ∧ ss.dropLast.sum = e then 1 else 0))^2 ≤ 1/64 := by
  rw [markedEndpoint_mass]
  rcases hn : 2*m+e with _ | n
  · have h : (2*m+e : ℝ) = 0 := by exact_mod_cast hn
    norm_num [h]
  · have h : (2*m+e : ℝ) = n+1 := by exact_mod_cast hn
    rw [h, Nat.succ_sub_one, pow_succ (1/2 : ℝ) n]
    have hc : ((n:ℝ)+1)*(n.choose e : ℝ)^2 ≤ 4^n := by exact_mod_cast choose_square_bound n e
    have hpow : (4:ℝ)^n * ((1/2:ℝ)^n)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
    have H := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((1/2:ℝ)^n)^2 by positivity)
    rw [hpow] at H
    nlinarith

/-! ## Laplace estimates on geometric time intervals -/

private theorem boundedRenewalMajorant (m : ℕ) (f g : List ℕ → ℝ) (c : ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (h : ∀ u, f u ≤ c + g u) : renewalMean m f ≤ c + renewalMean m g := by
  induction m generalizing f g with
  | zero => exact h []
  | succ m ih =>
    let F (s : ℕ) := renewalMean m (fun u => f (s::u))
    let G (s : ℕ) := renewalMean m (fun u => g (s::u))
    have sf := weighted_summable (f := F) (fun s => renew_unit _ _ (fun u => hf (s::u)))
    have sg := weighted_summable (f := G) (fun s => renew_unit _ _ (fun u => hg (s::u)))
    have sc := renewalWeight_hasSum.summable.mul_right c
    calc
      _ ≤ ∑' s, (renewalWeight s*c + renewalWeight s*G s) := by
        apply sf.tsum_le_tsum _ (sc.add sg)
        intro s
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (ih _ _ (fun u => hf (s::u)) (fun u => hg (s::u)) (fun u => h (s::u))) (pairWeight_nonneg s)
      _ = _ := by rw [sc.tsum_add sg, tsum_mul_right, renewalWeight_hasSum.tsum_eq, one_mul]; rfl

/-- A constant-count lower-tail estimate on a single window bounds its Laplace
transform. Both the threshold and the error budget can be chosen independently
of the window length when applying the geometric-block reduction. -/
theorem whiteLaplace_le_count_tail {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B L : ℕ) :
    whiteLaplace ξ ε m j B ≤ Real.exp (-2*ε^2*L) + renewalMean m
      (fun u => if whiteCount k ξ ε j B u < L then 1 else 0) := by
  let w (u : List ℕ) := whiteCount k ξ ε j B u
  have rate : -2*ε^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hpay (n : ℕ) : 0 ≤ Real.exp (-2*ε^2*n) ∧ Real.exp (-2*ε^2*n) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg rate (Nat.cast_nonneg n))⟩
  apply boundedRenewalMajorant _ _ _ _ (fun u => hpay (w u)) (fun _ => by split <;> norm_num)
  intro u
  change Real.exp (-2*ε^2*(w u : ℝ)) ≤ Real.exp (-2*ε^2*L) + (if w u < L then 1 else 0)
  split_ifs with h
  · linarith [(hpay (w u)).2, (hpay L).1]
  · rw [add_zero]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_of_not_gt h) rate

/-- A prefix transports the pair index and the physical clock of the suffix.
Each stored excess contributes two additional units of waiting time. -/
theorem whiteCount_append {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (j B : ℕ)
    (u v : List ℕ) :
    whiteCount k ξ ε j B (u ++ v) = whiteCount k ξ ε j B u +
      whiteCount k ξ ε (j + u.length) (B + u.sum + 2*u.length) v := by
  induction u generalizing j B with
  | nil => simp [whiteCount]
  | cons s u ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons, whiteCount, ih, Nat.add_assoc]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_left_comm]

/-- Exact concatenation, retaining the actual clock at the random end of the prefix. -/
theorem whiteLaplace_append {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a b j B : ℕ) :
    whiteLaplace ξ ε (a+b) j B = renewalMean a (fun u =>
      Real.exp (-2 * ε^2 * (whiteCount k ξ ε j B u : ℝ)) *
      whiteLaplace ξ ε b (j + u.length) (B + u.sum + 2*u.length)) := by
  unfold whiteLaplace
  rw [renewalMean_append]
  congr 1
  funext u
  simp_rw [whiteCount_append, Nat.cast_add, mul_add, Real.exp_add]
  exact renew_scale ..

/-- A uniform suffix bound can be multiplied by the actual prefix Laplace transform. -/
theorem whiteLaplace_block_le {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a b j B : ℕ) {D : ℝ}
    (tail : ∀ T, whiteLaplace ξ ε b (j+a) T ≤ D) :
    whiteLaplace ξ ε (a+b) j B ≤ whiteLaplace ξ ε a j B * D := by
  induction a generalizing j B with
  | zero => simpa [whiteLaplace, renewalMean, whiteCount] using tail B
  | succ a ih =>
    let guard (s : ℕ) := if s = 1 then whiteVisitFactor ξ ε j (B+3) else 1
    have hg (s : ℕ) : 0 ≤ guard s ∧ guard s ≤ 1 := by
      dsimp [guard]
      split
      · exact whiteFactor_unit ..
      · norm_num
    let term (r s : ℕ) := renewalWeight s *
      (guard s * whiteLaplace ξ ε r (j+1) (B+(s+2)))
    have summ (r : ℕ) : Summable (term r) := by
      apply weighted_summable
      intro s
      have ht := whiteLaplace_unit ξ ε r (j+1) (B+(s+2))
      exact ⟨mul_nonneg (hg s).1 ht.1, (mul_le_of_le_one_right (hg s).1 ht.2).trans (hg s).2⟩
    calc
      _ = ∑' s, term (a+b) s := by rw [Nat.succ_add, whiteLaplace_step]
      _ ≤ ∑' s, term a s * D := by
        apply (summ _).tsum_le_tsum _ ((summ _).mul_right D)
        intro s
        have hh := ih (j+1) (B+(s+2)) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail)
        dsimp [term]
        calc
          _ ≤ renewalWeight s * (guard s * (whiteLaplace ξ ε a (j+1) (B+(s+2)) * D)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hg s).1) (pairWeight_nonneg s)
          _ = _ := by ring
      _ = _ := by rw [tsum_mul_right, whiteLaplace_step]

/-- A uniform contraction on the first nine tenths of the *remaining* horizon.
The conductor, primitive character and actual incoming clock are retained. -/
def TenthBlockBound (ε q : ℝ) : Prop :=
  ∃ R : ℕ, ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ →
    ∀ j r B : ℕ, j+r = m → R ≤ r → whiteLaplace ξ ε (r - (r+9)/10) j B ≤ q

/-- Two constant errors suffice on a geometric block. The count threshold can
depend on the exponent and phase threshold, independently of the remaining horizon. -/
theorem tenthBlockBound_of_quantile {ε q : ℝ} (L R : ℕ)
    (penalty : Real.exp (-2*ε^2*L) ≤ q/2)
    (lowerTail : ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ →
      ∀ j r B : ℕ, j+r = m → R ≤ r → renewalMean (r-(r+9)/10)
        (fun u => if whiteCount (2*m) ξ ε j B u < L then 1 else 0) ≤ q/2) :
    TenthBlockBound ε q := by
  refine ⟨R, ?_⟩
  intro m ξ hξ j r B he hr
  have h := whiteLaplace_le_count_tail ξ ε (r-(r+9)/10) j B L
  linarith [lowerTail m ξ hξ j r B he hr]

/-- One fixed contraction at the requested exponent suffices on each geometric scale.
Rounding the final tenth upwards ensures that the ratio of successive scales is ≤10. -/
theorem whiteLaplace_rpow_of_blocks (A : ℝ) (hA : 0 ≤ A) {ε : ℝ}
    (blocks : TenthBlockBound ε ((10:ℝ)^A)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ →
      ∀ r j B : ℕ, j+r = m → whiteLaplace ξ ε r j B * (r : ℝ)^A ≤ C := by
  obtain ⟨R, hb⟩ := blocks
  let K := ((R:ℝ)+2)^A
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hk, ?_⟩
  intro m ξ hξ r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro j B hmr
    by_cases small : r < R+2
    · have hr : (r : ℝ) ≤ R+2 := by exact_mod_cast small.le
      exact (mul_le_of_le_one_left (by positivity) (whiteLaplace_unit ξ ε r j B).2).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg r) hr hA)
    let t := (r+9)/10
    let a := r-t
    have ht : 0 < t := by dsimp [t]; omega
    have hlt : t < r := by dsimp [t]; omega
    have hrat : r ≤ 10*t := by dsimp [t]; omega
    have eq : a+t = r := by dsimp [a]; omega
    have post : ∀ T, whiteLaplace ξ ε t (j+a) T ≤ K / (t:ℝ)^A := by
      intro T
      apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast ht) A)).mpr
      exact ih t hlt (j+a) T (by omega)
    have join := whiteLaplace_block_le ξ ε a t j B post
    rw [eq] at join
    have pre : whiteLaplace ξ ε a j B ≤ ((10:ℝ)^A)⁻¹ := hb m ξ hξ j r B hmr (by omega)
    have rp : (r:ℝ)^A ≤ (10:ℝ)^A * (t:ℝ)^A := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) (Nat.cast_nonneg t)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrat) hA
    have kt : 0 ≤ K / (t:ℝ)^A := by positivity
    calc
      _ ≤ (((10:ℝ)^A)⁻¹ * (K/(t:ℝ)^A)) * ((10:ℝ)^A * (t:ℝ)^A) :=
        mul_le_mul (join.trans (mul_le_mul_of_nonneg_right pre kt)) rp (by positivity) (by positivity)
      _ = K := by field_simp

theorem whiteLaplace_power_of_blocks (A : ℕ) {ε : ℝ} (blocks : TenthBlockBound ε ((10:ℝ)^A)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ →
      ∀ r j B : ℕ, j+r = m → whiteLaplace ξ ε r j B * (r : ℝ)^A ≤ C := by
  simpa only [Real.rpow_natCast] using whiteLaplace_rpow_of_blocks (A:ℝ) (Nat.cast_nonneg A)
    (ε := ε) (by simpa only [Real.rpow_natCast] using blocks)

private theorem renewal_mono_unit (m : ℕ) (f g : List ℕ → ℝ)
    (hf : ∀ l, 0 ≤ f l) (hfg : ∀ l, f l ≤ g l) (hg : ∀ l, g l ≤ 1) :
    renewalMean m f ≤ renewalMean m g := by
  induction m generalizing f g with
  | zero => exact hfg []
  | succ m ih =>
    exact (weighted_summable (fun s ↦ renew_unit m _ (fun l ↦
      ⟨hf (s::l), (hfg _).trans (hg _)⟩))).tsum_le_tsum
      (fun s ↦ mul_le_mul_of_nonneg_left (ih _ _ (fun l ↦ hf (s::l))
        (fun l ↦ hfg (s::l)) (fun l ↦ hg (s::l))) (pairWeight_nonneg s))
      (weighted_summable (fun s ↦ renew_unit m _ (fun l ↦
        ⟨(hf (s::l)).trans (hfg _), hg _⟩)))

/-- Generating function of the total physical wait in a fixed number of pairs. -/
theorem pairTotal_pgf (m : ℕ) (z : ℝ) (hz : 0 ≤ z) (h₂ : z < 2) :
    renewalMean m (fun l ↦ z^(l.sum+2*m)) = (z/(2-z))^(2*m) := by
  induction m with
  | zero => simp [renewalMean]
  | succ m ih =>
    have he (s : ℕ) (l : List ℕ) : (s::l).sum+2*(m+1) = (s+2)+(l.sum+2*m) := by
      simp only [List.sum_cons]; omega
    have hp (s : ℕ) (l : List ℕ) : z^((s::l).sum+2*(m+1)) =
        z^(s+2) * z^(l.sum+2*m) := by rw [he, pow_add]
    simp only [renewalMean, hp, renew_scale, ih, ← mul_assoc, tsum_mul_right]
    have H := (totalPairTilt 1 z hz h₂).tsum_eq
    simp only [one_mul] at H
    rw [H, show 2*(m+1) = 2 + 2*m by omega, pow_add]

/-- Chernoff lower-deviation estimate for the sum of the raw pair totals. -/
theorem pairTotal_lower_tail (m R : ℕ) (z : ℝ) (hz : 0 < z) (h₁ : z ≤ 1) :
    renewalMean m (fun l ↦ if l.sum+2*m ≤ R then 1 else 0) ≤
      (z/(2-z))^(2*m) / z^R := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm, ← renew_scale, ← pairTotal_pgf m z hz.le (by linarith)]
  apply renewal_mono_unit
  · intro l; split <;> positivity
  · intro l; split
    next h => simpa only [mul_one] using pow_le_pow_of_le_one hz.le h₁ h
    next => simp only [mul_zero]; positivity
  · intro l; exact pow_le_one₀ hz.le h₁

/-- A trajectory at or below slope 7/2 after 2h pairs has exponentially small mass. -/
theorem pairTotal_shallow_tail (h : ℕ) :
    renewalMean (2*h) (fun l ↦ if l.sum+4*h ≤ 7*h then 1 else 0) ≤ (15/16:ℝ)^h := by
  have H := pairTotal_lower_tail (2*h) (7*h) (7/8) (by norm_num) (by norm_num)
  rw [show 2*(2*h) = 4*h by omega] at H
  apply H.trans
  rw [pow_mul, pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Exact probability of one pair overshooting its mandatory two steps by at least R. -/
theorem pairExcess_tail (R : ℕ) :
    HasSum (fun j ↦ renewalWeight (R+j)) (((R:ℝ)+2)*(1/2:ℝ)^(R+1)) := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have H := ((hasSum_coe_mul_geometric_of_norm_lt_one h).add
    ((hasSum_geometric_of_norm_lt_one h).mul_left ((R:ℝ)+1))).mul_right ((1/2:ℝ)^(R+2))
  convert H using 1
  · ext j; simp only [renewalWeight, Nat.cast_add, pow_add]; ring
  · norm_num [pow_succ]; ring

/-- The one-pair overshoot tails, including the certain event at zero, sum to three. -/
theorem pairExcess_tail_sum :
    HasSum (fun R : ℕ ↦ ((R:ℝ)+2)*(1/2:ℝ)^(R+1)) 3 := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have H := ((hasSum_coe_mul_geometric_of_norm_lt_one h).add
    ((hasSum_geometric_of_norm_lt_one h).mul_left 2)).mul_right (1/2:ℝ)
  convert H using 1
  · ext j; simp only [pow_succ]; ring
  · norm_num

private def beforeTop (m s : ℕ) : ℝ :=
  renewalMean m (fun l ↦ if 2*m+l.sum ≤ s then 1 else 0)

/-- The first m raw pairs remain below or at s. The next pair takes the
smallest crossing jump and the pair after it is marked. -/
def shortExitMass (m s : ℕ) : ℝ :=
  renewalMean m (fun l ↦ if 2*m+l.sum ≤ s then
    renewalWeight (s-(2*m+l.sum)-1) * (1/4) else 0)

/-- Explicit two-pair event realizing the short exit. -/
theorem shortExitMass_paths (m s : ℕ) : shortExitMass m s =
    renewalMean m (fun u ↦ renewalMean 2 (fun v ↦
      if 2*m+u.sum ≤ s ∧ v = [s-(2*m+u.sum)-1, 1] then 1 else 0)) := by
  unfold shortExitMass
  congr 1
  funext u
  by_cases h : 2*m+u.sum ≤ s
  · simp only [h, true_and, ite_true, renewalMean, List.cons.injEq, and_true]
    rw [tsum_eq_single (s-(2*m+u.sum)-1)]
    · simp [mul_ite, tsum_ite_eq]; norm_num [renewalWeight]
    · intro b hb; simp [hb]
  · simp [h, zeroRenewal]

private def excessTail (k : ℕ) : ℝ := ((k:ℝ)+2)*(1/2:ℝ)^(k+1)

private theorem prefix_tail (k : ℕ) :
    (∑ i ∈ Finset.range k, renewalWeight i) + excessTail k = 1 := by
  have H := renewalWeight_hasSum.summable.sum_add_tsum_nat_add k
  rw [renewalWeight_hasSum.tsum_eq] at H
  simpa only [excessTail, Nat.add_comm _ k, (pairExcess_tail k).tsum_eq] using H

private theorem prefix_step (x s : ℕ) :
    (∑' u, renewalWeight u * (if x+(u+2) ≤ s then 1 else 0)) =
      ∑ i ∈ Finset.range (s-x-1), renewalWeight i := by
  rw [tsum_eq_sum (s := Finset.range (s-x-1))]
  · apply Finset.sum_congr rfl
    intro i hi
    have : x+(i+2) ≤ s := by simp only [Finset.mem_range] at hi; omega
    simp [this]
  · intro i hi
    have : ¬x+(i+2) ≤ s := by simp only [Finset.mem_range] at hi; omega
    simp [this]

private theorem beforeTop_step (m s : ℕ) :
    beforeTop m s ≤ beforeTop (m+1) s + 16 * shortExitMass m s := by
  let f (l : List ℕ) := ∑ i ∈ Finset.range (s-(2*m+l.sum)-1), renewalWeight i
  let g (l : List ℕ) := if 2*m+l.sum ≤ s then excessTail (s-(2*m+l.sum)-1) else 0
  have hf (l : List ℕ) : 0 ≤ f l ∧ f l ≤ 1 := by
    have H := prefix_tail (s-(2*m+l.sum)-1)
    change 0 ≤ ∑ i ∈ _, renewalWeight i ∧ (∑ i ∈ _, renewalWeight i) ≤ 1
    exact ⟨Finset.sum_nonneg (fun i _ ↦ pairWeight_nonneg i),
      by linarith [show 0 ≤ excessTail (s-(2*m+l.sum)-1) by unfold excessTail; positivity]⟩
  have hg (l : List ℕ) : 0 ≤ g l ∧ g l ≤ 1 := by
    dsimp [g]
    split
    · exact ⟨by unfold excessTail; positivity, by linarith [prefix_tail (s-(2*m+l.sum)-1), (hf l).1]⟩
    · norm_num
  have hpart : beforeTop m s = renewalMean m f + renewalMean m g := by
    rw [← renew_add_unit m f g hf hg]
    unfold beforeTop
    congr 1
    funext l
    by_cases h : 2*m+l.sum ≤ s
    · simp only [h, ite_true, g, f]; exact (prefix_tail _).symm
    · have hz : s-(2*m+l.sum)-1 = 0 := by omega
      simp [f, g, h, hz]
  have hnext : beforeTop (m+1) s = renewalMean m f := by
    rw [beforeTop, renewalMean_append]
    congr 1
    funext u
    simp only [renewalMean, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have he (v : ℕ) : 2*(m+1)+(u.sum+v) = (2*m+u.sum)+(v+2) := by omega
    simp only [he, prefix_step, f]
  have hbound : (1/16:ℝ)*renewalMean m g ≤ shortExitMass m s := by
    rw [← renew_scale, shortExitMass]
    apply renewal_mono_unit
    · intro l; exact mul_nonneg (by norm_num) (hg l).1
    · intro l; dsimp [g]; split
      · generalize s-(2*m+l.sum)-1 = k
        simp only [renewalWeight, excessTail, pow_succ]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ (1/2:ℝ)^k by positivity)]
      · norm_num
    · intro l; split
      · have hw := (renewalWeight_hasSum.summable.le_tsum (s-(2*m+l.sum)-1)
          (fun i _ ↦ pairWeight_nonneg i)).trans_eq renewalWeight_hasSum.tsum_eq
        linarith
      · norm_num
  rw [hpart, hnext]
  linarith

/-- Crossing events indexed by m are disjoint. A sixteenth of the passage
probability by the given horizon has a crossing jump of overshoot at most two
and an immediately following mark. -/
theorem shortExitMass_by_horizon (T s : ℕ) :
    1 - renewalMean T (fun l ↦ if 2*T+l.sum ≤ s then 1 else 0) ≤
      16 * ∑ m ∈ Finset.range T, shortExitMass m s := by
  change 1 - beforeTop T s ≤ _
  induction T with
  | zero => simp [beforeTop, renewalMean]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    linarith [beforeTop_step T s]

private theorem shortExitMass_lower {h s : ℕ} (hh : 32 ≤ h) (hs : s ≤ 11*h) :
    1/32 ≤ ∑ m ∈ Finset.range (3*h), shortExitMass m s := by
  have H := pairTotal_lower_tail (3*h) (11*h) (9/10) (by norm_num) (by norm_num)
  have Hp : (9/10/(2-9/10):ℝ)^(2*(3*h)) / (9/10:ℝ)^(11*h) ≤ (31/32:ℝ)^h := by
    rw [show 2*(3*h) = 6*h by omega, pow_mul, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have Hq : (31/32:ℝ)^h ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh).trans (by norm_num)
  have Hm : beforeTop (3*h) s ≤ beforeTop (3*h) (11*h) := by
    apply renewal_mono_unit
    · intro l; split <;> norm_num
    · intro l
      by_cases h₀ : 2*(3*h)+l.sum ≤ s
      · simp [h₀, h₀.trans hs]
      · simp only [h₀, ite_false]; split <;> norm_num
    · intro l; split <;> norm_num
  have Hb : beforeTop (3*h) (11*h) ≤ 1/2 := by
    simpa only [beforeTop, Nat.add_comm (2*_) _] using H.trans (Hp.trans Hq)
  have J := shortExitMass_by_horizon (3*h) s
  change 1 - beforeTop (3*h) s ≤ _ at J
  linarith

private theorem renew_congr_length (m : ℕ) (f g : List ℕ → ℝ)
    (h : ∀ l, l.length = m → f l = g l) : renewalMean m f = renewalMean m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    rw [renewalMean, renewalMean]
    apply tsum_congr
    intro i
    congr 1
    exact ih _ _ (fun l hl ↦ h (i::l) (by simp [hl]))

/-! ## Periodicity of the horizontal phase -/

/-- The period of nine at a dyadic modulus, from the two-adic LTE formula. -/
theorem orderOf_nine_mod_two_pow (d : ℕ) : orderOf (9 : ZMod (2^(d+3))) = 2^d := by
  have crit (n : ℕ) (hn : 0 < n) : (9 : ZMod (2^(d+3)))^n = 1 ↔ 2^d ∣ n := by
    have hlarge : 1 < (9:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
    have hc : ((9^n-1 : ℕ) : ZMod (2^(d+3))) = (9 : ZMod (2^(d+3)))^n - 1 := by
      rw [Nat.cast_sub hlarge.le, Nat.cast_pow]; norm_num
    have hv := lte_two_sub_of_four_dvd (a := 9) (b := 1) (by decide) hn (by decide) (by decide)
    rw [one_pow, show (9:ℕ)-1 = 2^3 by decide, padicVal_self_pow (by decide)] at hv
    rw [← sub_eq_zero, ← hc, ZMod.natCast_eq_zero_iff, padicVal_dvd_iff (by decide) (by omega),
      hv, padicVal_dvd_iff (by decide) hn]
    omega
  apply (orderOf_eq_iff (by positivity : 0 < (2:ℕ)^d)).mpr
  refine ⟨(crit _ (by positivity)).mpr dvd_rfl, ?_⟩
  exact fun n hlt hn he => Nat.not_le_of_lt hlt (Nat.le_of_dvd hn ((crit n hn).mp he))

open Classical in
/-- In one period, each small signed witness can select at most one exponent.
The multiplier attached to the witness may be a zero divisor. -/
theorem dyadic_window_sieve (d J H : ℕ) (v w : ZMod (2^(d+3))) (hv : IsUnit v) :
    ((Finset.range (2^d)).filter (fun j => ∃ z : ℤ, |z| ≤ (H : ℤ) ∧
      (9 : ZMod (2^(d+3)))^(J+j) * v = (z : ZMod (2^(d+3))) * w)).card ≤ 2*H+1 := by
  classical
  let S := (Finset.range (2^d)).filter (fun j => ∃ z : ℤ, |z| ≤ (H : ℤ) ∧
    (9 : ZMod (2^(d+3)))^(J+j) * v = (z : ZMod (2^(d+3))) * w)
  let T := Finset.Icc (-(H:ℤ)) (H:ℤ)
  have hex (i : S) : ∃ z : ℤ, |z| ≤ (H : ℤ) ∧
      (9 : ZMod (2^(d+3)))^(J+i.val) * v = (z : ZMod (2^(d+3))) * w :=
    (Finset.mem_filter.mp i.property).2
  let pick (i : S) : T := ⟨(hex i).choose, Finset.mem_Icc.mpr (abs_le.mp (hex i).choose_spec.1)⟩
  have finiteOrder : IsOfFinOrder (9 : ZMod (2^(d+3))) :=
    orderOf_ne_zero_iff.mp (by rw [orderOf_nine_mod_two_pow]; positivity)
  have inj : Function.Injective pick := by
    intro i l he
    have hz : (hex i).choose = (hex l).choose := congrArg Subtype.val he
    have powers : (9 : ZMod (2^(d+3)))^(J+i.val) = 9^(J+l.val) := by
      apply hv.mul_left_inj.mp
      rw [(hex i).choose_spec.2, (hex l).choose_spec.2, hz]
    have hmod := finiteOrder.pow_eq_pow_iff_modEq.mp powers
    rw [orderOf_nine_mod_two_pow] at hmod
    have hh := Nat.ModEq.add_left_cancel' J hmod
    have small (u : S) : u.val < 2^d := Finset.mem_range.mp (Finset.mem_filter.mp u.property).1
    apply Subtype.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small l)] using hh
  calc
    _ ≤ T.card := Finset.card_le_card_of_injective inj
    _ = _ := by rw [show T = Finset.Icc (-(H:ℤ)) (H:ℤ) by rfl, Int.card_Icc]; omega

/-! ## Overshoot and marked endpoint probabilities -/

private theorem pairTail_indicator (a : ℕ) :
    HasSum (fun u ↦ if a ≤ u then renewalWeight u else 0) (excessTail a) := by
  rw [← hasSum_nat_add_iff' a]
  have hz : (∑ i ∈ Finset.range a, if a ≤ i then renewalWeight i else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (by simpa using hi : ¬ a ≤ i))
  simpa [hz, excessTail, Nat.add_comm] using pairExcess_tail a

private theorem pairTail_ratio (a R : ℕ) :
    excessTail (a+R) ≤ (((R:ℝ)+1)*(1/2)^R)*excessTail a := by
  unfold excessTail
  rw [show a+R+1 = R+(a+1) by omega, pow_add, Nat.cast_add]
  calc
    _ ≤ (((R:ℝ)+1)*(a+2))*((1/2)^R*(1/2)^(a+1)) := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem markedPassage_unit (s : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ r i b, 0 ≤ f r i b ∧ f r i b ≤ 1) (m j B : ℕ) :
    0 ≤ markedPassageMean s f m j B ∧ markedPassageMean s f m j B ≤ 1 := by
  induction m generalizing j B with
  | zero => simp [markedPassageMean]
  | succ m ih =>
    rw [markedPassageMean]
    apply weighted_unit
    intro u
    split
    · exact hf _ _ _
    · exact ih _ _

/-- The first marked landing across an arbitrary horizontal line has uniform
exponential vertical overshoot. The raw crossing and the possible wait for the
next mark each account for one term. The horizon is finite and arbitrary. -/
theorem markedPassage_overshoot (s R m j B : ℕ) (hB : B ≤ s) :
    markedPassageMean s (fun _ _ b ↦ if s+2*R+2 ≤ b then 1 else 0) m j B ≤
      ((R:ℝ)+1)*(1/2)^R + 3/(33/32 : ℝ)^R := by
  let f (_ _ b : ℕ) : ℝ := if s+2*R+2 ≤ b then 1 else 0
  let W := ((R:ℝ)+1)*(1/2)^R
  let D := 3/(33/32 : ℝ)^R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hf (r i b : ℕ) : 0 ≤ f r i b ∧ f r i b ≤ 1 := by
    dsimp [f]; split <;> norm_num
  change markedPassageMean s f m j B ≤ W+D
  induction m generalizing j B with
  | zero => dsimp [markedPassageMean, W]; positivity
  | succ m ih =>
    let a := s-B-1
    let g (u : ℕ) := if s < B+(u+2) then
        if u=1 then f m j (B+3) else firstMarkMean f m (j+1) (B+(u+2))
      else markedPassageMean s f m (j+1) (B+(u+2))
    have hg (u : ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by
      dsimp [g]
      split
      · split
        · exact hf m j (B+3)
        · exact firstMark_unit hf _ _ _
      · exact markedPassage_unit s f hf _ _ _
    have hcut : HasSum (fun u ↦ if a ≤ u then 0 else renewalWeight u) (1-excessTail a) := by
      convert renewalWeight_hasSum.sub (pairTail_indicator a) using 1
      ext u
      split <;> simp_all
    have H := ((hcut.mul_right (W+D)).add ((pairTail_indicator a).mul_right D)).add
      (pairTail_indicator (a+R))
    rw [markedPassage_raw_step]
    refine ((weighted_summable hg).tsum_le_tsum ?_ H.summable).trans ?_
    · intro u
      have hc : s < B+(u+2) ↔ a ≤ u := by dsimp [a]; omega
      by_cases hx : a ≤ u
      · simp only [hx, ite_true, zero_mul, zero_add]
        by_cases hu : a+R ≤ u
        · simp only [hu, ite_true]
          calc
            _ ≤ renewalWeight u := mul_le_of_le_one_right (pairWeight_nonneg _) (hg u).2
            _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (pairWeight_nonneg _) hD)
        · simp only [hu, ite_false, add_zero]
          apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg u)
          have hv : B+(u+2)+R ≤ s+2*R+2 := by dsimp [a] at hu; omega
          dsimp [g]
          rw [ite_eq_left (hc.mpr hx)]
          split
          next h₁ =>
            have hsmall : ¬s+2*R+2 ≤ B+3 := by dsimp [a] at hu; omega
            simpa [f, hsmall] using hD
          next =>
            let B' := B+(u+2)
            let F (_ _ b : ℕ) : ℝ := if B'+R ≤ b then 1 else 0
            have hF (r i b : ℕ) : 0 ≤ F r i b ∧ F r i b ≤ 1 := by
              dsimp [F]; split <;> norm_num
            have hle (r i b : ℕ) : f r i b ≤ F r i b := by
              dsimp [f, F, B']; split_ifs <;> norm_num
              omega
            apply (firstMark_mono_unit f F hf hF hle m (j+1) B').trans
            have ht := markedPassage_after_crossing_tail s m (j+1) B' R (hc.mpr hx).le
            rwa [markedPassage_above (hc.mpr hx).le] at ht
      · have hu : ¬a+R ≤ u := by omega
        simp only [hx, hu, ite_false, zero_mul, add_zero]
        apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg u)
        simpa [g, hc, hx] using ih (j+1) (B+(u+2)) (by omega)
    · rw [H.tsum_eq]
      dsimp [W]
      linarith [pairTail_ratio a R]

private def pointPay (i b : ℕ) (_ j B : ℕ) : ℝ := if j=i ∧ B=b then 1 else 0

/-- The Laplace loss from the first mark above the threshold onward is a lower
bound for the total loss, including the factor at the landing itself. -/
theorem whiteLaplace_marked_passage {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (s m j B : ℕ) :
    whiteLaplace ξ ε m j B + markedPassageMean s
      (fun r i b ↦ 1-whiteVisitFactor ξ ε i b * whiteLaplace ξ ε r (i+1) b)
        m j B ≤ 1 := by
  let F (r i b : ℕ) := 1-whiteVisitFactor ξ ε i b * whiteLaplace ξ ε r (i+1) b
  have hF (r i b : ℕ) : 0 ≤ F r i b ∧ F r i b ≤ 1 := by
    have h₁ := whiteFactor_unit ξ ε i b
    have h₂ := whiteLaplace_unit ξ ε r (i+1) b
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2),
      sub_le_self _ (mul_nonneg h₁.1 h₂.1)⟩
  change whiteLaplace ξ ε m j B + markedPassageMean s F m j B ≤ 1
  induction m generalizing j B with
  | zero => simp [whiteLaplace, whiteCount, renewalMean, markedPassageMean]
  | succ m ih =>
    let guard (u : ℕ) := if u=1 then whiteVisitFactor ξ ε j (B+3) else 1
    let x (u : ℕ) := guard u * whiteLaplace ξ ε m (j+1) (B+(u+2))
    let y (u : ℕ) := if u=1 ∧ s<B+3 then F m j (B+3)
      else markedPassageMean s F m (j+1) (B+(u+2))
    have hg (u : ℕ) : 0 ≤ guard u ∧ guard u ≤ 1 := by
      dsimp [guard]; split
      · exact whiteFactor_unit _ _ _ _
      · norm_num
    have hx (u : ℕ) : 0 ≤ x u ∧ x u ≤ 1 := by
      have h := whiteLaplace_unit ξ ε m (j+1) (B+(u+2))
      exact ⟨mul_nonneg (hg u).1 h.1,(mul_le_of_le_one_right (hg u).1 h.2).trans (hg u).2⟩
    have hy (u : ℕ) : 0 ≤ y u ∧ y u ≤ 1 := by
      dsimp [y]; split
      · exact hF _ _ _
      · exact markedPassage_unit s F hF _ _ _
    have hxy (u : ℕ) : 0 ≤ x u + y u ∧ x u+y u ≤ 1 := by
      refine ⟨add_nonneg (hx u).1 (hy u).1, ?_⟩
      dsimp only [x,y]; split
      next h =>
        rcases h with ⟨rfl,_⟩
        simp [guard, F]
      next =>
        have h := mul_le_of_le_one_left (whiteLaplace_unit ξ ε m (j+1) (B+(u+2))).1 (hg u).2
        linarith [ih (j+1) (B+(u+2))]
    rw [whiteLaplace_step, markedPassageMean]
    change (∑' u, renewalWeight u * x u) + (∑' u, renewalWeight u * y u) ≤ 1
    rw [← (weighted_summable hx).tsum_add (weighted_summable hy)]
    simpa only [mul_add] using (weighted_unit hxy).2

private theorem pointPay_unit (i b r j B : ℕ) :
    0 ≤ pointPay i b r j B ∧ pointPay i b r j B ≤ 1 := by
  dsimp [pointPay]; split <;> norm_num

private theorem passagePastIndex (s i b h j B : ℕ) (hp : i < j) :
    markedPassageMean s (pointPay i b) h j B = 0 := by
  induction h generalizing j B with
  | zero => rfl
  | succ h ih =>
    have hz (u : ℕ) := ih (j+1) (B+(u+2)) (by omega)
    simp [markedPassageMean, pointPay, hp.ne', hz]

private theorem markedPassage_add_unit (s : ℕ) (f g : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ r i b, 0 ≤ f r i b ∧ f r i b ≤ 1)
    (hg : ∀ r i b, 0 ≤ g r i b ∧ g r i b ≤ 1) (m j B : ℕ) :
    markedPassageMean s (fun r i b ↦ f r i b + g r i b) m j B =
      markedPassageMean s f m j B + markedPassageMean s g m j B := by
  induction m generalizing j B with
  | zero => simp [markedPassageMean]
  | succ m ih =>
    let k (F : ℕ → ℕ → ℕ → ℝ) (u : ℕ) :=
      if u=1 ∧ s<B+3 then F m j (B+3) else markedPassageMean s F m (j+1) (B+(u+2))
    have hu (F : ℕ → ℕ → ℕ → ℝ) (H : ∀ r i b, 0 ≤ F r i b ∧ F r i b ≤ 1) (u : ℕ) :
        0 ≤ k F u ∧ k F u ≤ 1 := by
      dsimp [k]; split
      · exact H _ _ _
      · exact markedPassage_unit _ _ H _ _ _
    change (∑' u, renewalWeight u * k (fun r i b ↦ f r i b + g r i b) u) =
      (∑' u, renewalWeight u * k f u) + (∑' u, renewalWeight u * k g u)
    rw [← (weighted_summable (hu f hf)).tsum_add (weighted_summable (hu g hg))]
    apply tsum_congr
    intro u
    dsimp [k]
    split <;> simp [ih, mul_add]

/-- Any finite set of marked first-passage positions has probability equal to
the sum of its position masses at one common horizon. -/
theorem markedPassage_finset (s m j B : ℕ) (S : Finset (ℕ × ℕ)) :
    markedPassageMean s (fun _ i b ↦ if (i,b) ∈ S then 1 else 0) m j B =
      ∑ z ∈ S, markedPassageMean s (fun _ i b ↦ if i=z.1 ∧ b=z.2 then 1 else 0) m j B := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ite_false, Finset.sum_empty]
    induction m generalizing j B with
    | zero => rfl
    | succ m ih => simp [markedPassageMean, ih]
  | insert z S hz ih =>
    let f (_ i b : ℕ) : ℝ := if (i,b)∈S then 1 else 0
    have hf (r i b : ℕ) : 0 ≤ f r i b ∧ f r i b ≤ 1 := by
      dsimp [f]; split <;> norm_num
    have He (r i b : ℕ) : (if (i,b)∈insert z S then 1 else 0 : ℝ) =
        pointPay z.1 z.2 r i b + f r i b := by
      rcases z with ⟨p,q⟩
      by_cases h : (i,b) = (p,q)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simp [pointPay, f, hz]
      · have hn : ¬(i=p ∧ b=q) := fun ⟨hi,hb⟩ ↦ h (Prod.ext hi hb)
        simp [Finset.mem_insert, h, pointPay, f, hn]
    have Hfun : (fun (_ i b : ℕ) ↦ if (i,b)∈insert z S then (1:ℝ) else 0) =
        (fun r i b ↦ pointPay z.1 z.2 r i b + f r i b) := by
      funext r i b
      exact He r i b
    rw [Hfun]
    rw [markedPassage_add_unit _ _ _ (pointPay_unit _ _) hf, Finset.sum_insert hz, ← ih]
    rfl

private theorem renew_length_congr (m : ℕ) (f g : List ℕ → ℝ)
    (h : ∀ l, l.length = m → f l = g l) : renewalMean m f = renewalMean m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [renewalMean]
    apply tsum_congr; intro u
    rw [ih _ _ (fun l hl ↦ h (u::l) (by simpa using hl))]

private theorem passageTerminalDom (s T h m j B : ℕ) :
    markedPassageMean s (pointPay (j+m) T) (m+1+h) j B ≤
      renewalMean (m+1) (fun l ↦ if l.getLast? = some 1 ∧
        B+2*m+3+l.dropLast.sum = T then 1 else 0) := by
  induction m generalizing j B with
  | zero =>
    rw [show 0+1+h=h+1 by omega, markedPassageMean]
    simp only [renewalMean, Nat.add_zero, Nat.mul_zero, List.getLast?_singleton,
      List.dropLast_singleton, List.sum_nil, Option.some.injEq]
    have hz (u : ℕ) := passagePastIndex s j T h (j+1) (B+(u+2)) (by omega)
    simp only [hz]
    have hcomp (u : ℕ) :
        (if u=1 ∧ s < B+3 then pointPay j T h j (B+3) else 0) ≤
          (if u=1 ∧ B+3=T then 1 else 0 : ℝ) := by
      dsimp [pointPay]; split_ifs <;> grind
    apply (weighted_summable (fun u ↦ ?_)).tsum_le_tsum _ (weighted_summable (fun u ↦ ?_))
    · exact fun u ↦ mul_le_mul_of_nonneg_left (hcomp u) (pairWeight_nonneg u)
    · split
      · exact pointPay_unit _ _ _ _ _
      · norm_num
    · split <;> norm_num
  | succ m ih =>
    let F : ℕ → ℕ → ℕ → ℝ := pointPay (j+(m+1)) T
    let f (u : ℕ) := if u=1 ∧ s<B+3 then F (m+1+h) j (B+3)
      else markedPassageMean s F (m+1+h) (j+1) (B+(u+2))
    let g (u : ℕ) := renewalMean (m+1) (fun l ↦ if (u::l).getLast? = some 1 ∧
      B+2*(m+1)+3+(u::l).dropLast.sum=T then 1 else 0)
    have hf (u : ℕ) : 0 ≤ f u ∧ f u ≤ 1 := by
      dsimp [f]; split
      · exact pointPay_unit _ _ _ _ _
      · exact markedPassage_unit _ _ (pointPay_unit _ _) _ _ _
    have hg (u : ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by
      apply renew_unit
      intro l; split <;> norm_num
    have hle (u : ℕ) : f u ≤ g u := by
      dsimp only [f]; split
      · simpa [F, pointPay, show j ≠ j+(m+1) by omega] using (hg u).1
      · have H := ih (j+1) (B+(u+2))
        have he : j+1+m=j+(m+1) := by omega
        rw [he] at H
        apply H.trans_eq
        apply renew_length_congr
        intro l hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          have hT : B+(u+2)+2*m+3+(x::xs).dropLast.sum =
              B+2*(m+1)+3+(u+(x::xs).dropLast.sum) := by omega
          simp only [List.dropLast_cons_cons, List.sum_cons, ← hT]
          rfl
    change markedPassageMean s F (m+1+1+h) j B ≤ _
    rw [show m+1+1+h = (m+1+h)+1 by omega, markedPassageMean]
    exact (weighted_summable hf).tsum_le_tsum
      (fun u ↦ mul_le_mul_of_nonneg_left (hle u) (pairWeight_nonneg u)) (weighted_summable hg)

/-- A specified atom of the first marked crossing is dominated by the unrestricted
marked Green atom at the same pair index and physical height. The horizon may extend
beyond that index by any number of pairs. -/
theorem markedPassage_atom_le (s h m j B e : ℕ) :
    markedPassageMean s (fun _ i b ↦ if i=j+m ∧ b=B+2*m+3+e then 1 else 0)
        (m+1+h) j B ≤
      renewalMean (m+1) (fun l ↦ if l.getLast? = some 1 ∧ l.dropLast.sum=e then 1 else 0) := by
  change markedPassageMean s (pointPay (j+m) (B+2*m+3+e)) (m+1+h) j B ≤ _
  simpa only [Nat.add_left_cancel_iff] using passageTerminalDom s (B+2*m+3+e) h m j B

private theorem binomialIndexMoment (N : ℕ) :
    (∑ e ∈ Finset.range (N+1), (N.choose e : ℝ)*(2*(e:ℝ)-N)^2) = (N:ℝ)*2^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have H := Finset.sum_choose_succ_mul (fun i _ ↦ (2*(i:ℝ)-(N+1))^2) N
    simp only [Nat.cast_succ] at H ⊢
    rw [show N+1+1 = N+2 by omega, H, ← Finset.sum_add_distrib]
    calc
      _ = ∑ e ∈ Finset.range (N+1), (2*((N.choose e : ℝ)*(2*(e:ℝ)-N)^2) +
            2*(N.choose e : ℝ)) := by
          apply Finset.sum_congr rfl
          intro e _
          ring
      _ = _ := by
          have hsum : (∑ e ∈ Finset.range (N+1), (N.choose e : ℝ)) = 2^N := by
            exact_mod_cast Nat.sum_range_choose N
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, hsum, pow_succ]
          ring

/-- At a fixed arrival height, summing passage atoms outside a horizontal window
costs the binomial Chebyshev tail. The physical height is `B+N+4` and the
zero-based pair-index displacement is `m e`. The relation `2*m e+e=N+1`
makes `2*e-N` the centered displacement in units of four horizontal steps.
The final horizon can be chosen independently in each summand. -/
theorem markedPassage_row_tail (s j B N : ℕ) (S : Finset ℕ) (m h : ℕ → ℕ) (d : ℝ)
    (hrow : ∀ e ∈ S, 2*m e+e=N+1) (hfar : ∀ e ∈ S, d^2 ≤ (2*(e:ℝ)-N)^2) :
    (∑ e ∈ S, markedPassageMean s (fun _ i b ↦ if i=j+m e ∧ b=B+N+4 then 1 else 0)
      (m e+1+h e) j B) * d^2 ≤ (N:ℝ)/8 := by
  let w (e : ℕ) := (N.choose e : ℝ)*(1/2 : ℝ)^N
  have hsum : (∑ e ∈ Finset.range (N+2), w e * (2*(e:ℝ)-N)^2) = (N:ℝ) := by
    rw [Finset.sum_range_succ]
    simp only [w, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    calc
      _ = (∑ e ∈ Finset.range (N+1), (N.choose e : ℝ) * (2*(e:ℝ)-N)^2) * (1/2)^N := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by rw [binomialIndexMoment, mul_assoc, ← mul_pow]; norm_num
  have hat (e : ℕ) (he : e ∈ S) :
      markedPassageMean s (fun _ i b ↦ if i=j+m e ∧ b=B+N+4 then 1 else 0)
        (m e+1+h e) j B ≤ w e / 8 := by
    have H := markedPassage_atom_le s (h e) (m e) j B e
    have ht : B+2*m e+3+e=B+N+4 := by have := hrow e he; omega
    rw [ht, markedEndpoint_mass, hrow e he, Nat.succ_sub_one, pow_succ (1/2:ℝ)] at H
    dsimp [w]
    linarith
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ e ∈ S, (w e * (2*(e:ℝ)-N)^2)/8 := by
      apply Finset.sum_le_sum
      intro e he
      calc
        _ ≤ w e / 8 * d^2 := mul_le_mul_of_nonneg_right (hat e he) (sq_nonneg _)
        _ ≤ w e / 8 * (2*(e:ℝ)-N)^2 :=
          mul_le_mul_of_nonneg_left (hfar e he) (by dsimp [w]; positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply le_trans _ hsum.le
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he; have := hrow e he; simp; omega
      · intro e _ _; dsimp [w]; positivity

/-- Probability of a marked first-passage atom in a set of row indices.
Only positions in the central window enter the counting term. -/
theorem markedPassage_row_sieve (s j B N : ℕ) (S : Finset ℕ) (m h : ℕ → ℕ) {d : ℝ}
    (hd : 0 < d) (hrow : ∀ e ∈ S, 2*m e+e=N+1) :
    (∑ e ∈ S, markedPassageMean s (fun _ i b ↦ if i=j+m e ∧ b=B+N+4 then 1 else 0)
      (m e+1+h e) j B) ≤
      ((S.filter (fun e : ℕ ↦ (2*(e:ℝ)-N)^2 < d^2)).card : ℝ) /
        (8*Real.sqrt ((N:ℝ)+1)) + (N:ℝ)/(8*d^2) := by
  let good (e : ℕ) := (2*(e:ℝ)-N)^2 < d^2
  let F (e : ℕ) := markedPassageMean s
    (fun _ i b ↦ if i=j+m e ∧ b=B+N+4 then (1:ℝ) else 0) (m e+1+h e) j B
  have hat (e : ℕ) (he : e ∈ S) : F e ≤ 1/(8*Real.sqrt ((N:ℝ)+1)) := by
    have H := markedPassage_atom_le s (h e) (m e) j B e
    have ht : B+2*m e+3+e=B+N+4 := by have := hrow e he; omega
    rw [ht, markedEndpoint_mass, hrow e he, Nat.succ_sub_one, pow_succ (1/2 : ℝ)] at H
    apply H.trans
    have hb := fair_binomial_atom_le N e
    rw [div_eq_mul_inv, ← inv_pow] at hb
    calc
      _ = (1/8) * ((N.choose e : ℝ) * (2:ℝ)⁻¹^N) := by ring
      _ ≤ (1/8) * (1 / Real.sqrt ((N:ℝ)+1)) := by gcongr
      _ = _ := by ring
  have hcentral : ∑ e ∈ S.filter good, F e ≤
      ((S.filter good).card : ℝ) / (8*Real.sqrt ((N:ℝ)+1)) := by
    calc
      _ ≤ ∑ _e ∈ S.filter good, 1/(8*Real.sqrt ((N:ℝ)+1)) :=
        Finset.sum_le_sum (fun e he ↦ hat e (Finset.mem_filter.mp he).1)
      _ = _ := by simp [div_eq_mul_inv]
  have htail := markedPassage_row_tail s j B N (S.filter fun e ↦ ¬good e) m h d
    (fun e he ↦ hrow e (Finset.mem_filter.mp he).1)
    (fun e he ↦ le_of_not_gt (Finset.mem_filter.mp he).2)
  have ht : ∑ e ∈ S.filter (fun e ↦ ¬good e), F e ≤ (N:ℝ)/(8*d^2) := by
    rw [← div_div]
    exact (le_div_iff₀ (by positivity)).mpr htail
  change ∑ e ∈ S, F e ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S good F]
  exact add_le_add hcentral ht

private def rowAtom (B L i : ℕ) (u : List ℕ) : ℝ :=
  let v := u.take (i+1)
  if v.getLast? = some 1 ∧ B+2*i+3+v.dropLast.sum=L then 1 else 0

/-- The actual marked black visits on one absolute row. At a mark the pair
adds three units, so the landing height uses `2*i+3` plus the preceding excess. -/
def rowBlackCount {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B L : ℕ) (u : List ℕ) : ℝ :=
  ∑ i ∈ (Finset.range a).filter
    (fun i ↦ phaseDistance (renewalFrequency k (j+i) L ξ) ≤ ε), rowAtom B L i u

def expectedRowCount {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B L : ℕ) : ℝ :=
  renewalMean a (rowBlackCount ξ ε a j B L)

private theorem rowAtom_cons (B L i u : ℕ) (v : List ℕ) (hv : i < v.length) :
    rowAtom B L (i+1) (u::v) = rowAtom (B+(u+2)) L i v := by
  cases he : v.take (i+1) with
  | nil =>
    have h := congrArg List.length he
    simp [List.length_take, Nat.min_eq_left hv] at h
  | cons n ns =>
    have hr : B+2*(i+1)+3+(u+(n::ns).dropLast.sum) = B+(u+2)+2*i+3+(n::ns).dropLast.sum := by omega
    simp only [rowAtom, List.take_succ_cons, he, List.dropLast_cons_cons, List.sum_cons, hr]
    rfl

/-- Reading the next pair removes exactly its own black mark from the given row. -/
theorem rowBlackCount_step {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B L u : ℕ)
    (v : List ℕ) (hlen : v.length = a) :
    rowBlackCount ξ ε (a+1) j B L (u::v) =
      (if u=1 ∧ B+3=L ∧ phaseDistance (renewalFrequency k j L ξ) ≤ ε then 1 else 0) +
        rowBlackCount ξ ε a (j+1) (B+(u+2)) L v := by
  simp only [rowBlackCount, Finset.sum_filter, Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · simp only [Nat.add_zero, rowAtom, zero_add, mul_zero, List.take_succ_cons, List.take_zero,
      List.getLast?_singleton, List.dropLast_singleton, List.sum_nil, Option.some.injEq]
    split_ifs <;> grind
  · apply Finset.sum_congr rfl; intro i hi
    have hv : i<v.length := hlen ▸ Finset.mem_range.mp hi
    rw [rowAtom_cons B L i u v hv, show j+(i+1)=j+1+i by omega]

private theorem mean_finite_tests (a : ℕ) (S : Finset ℕ) (f : ℕ → List ℕ → ℝ)
    (hf : ∀ i ∈ S, ∀ u, 0 ≤ f i u ∧ f i u ≤ 1) :
    renewalMean a (fun u ↦ ∑ i ∈ S, f i u) = ∑ i ∈ S, renewalMean a (f i) := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    simp only [renewalMean, ih _ (fun i hi u ↦ hf i hi (_::u)), Finset.mul_sum]
    exact Summable.tsum_finsetSum
      (fun i hi ↦ weighted_summable (fun n ↦ renew_unit a _ (fun u ↦ hf i hi (n::u))))

private theorem rowAtom_law (B N i a : ℕ) (hi : i<a) :
    renewalMean a (rowAtom B (B+N+4) i) =
      if 2*i ≤ N+1 then ((N.choose (N+1-2*i) : ℝ)/2^N)/8 else 0 := by
  obtain ⟨h,he⟩ : ∃ h, a=i+1+h := Nat.exists_eq_add_of_le hi
  rw [he, renewalMean_append]
  let f (u : List ℕ) : ℝ := if u.getLast? = some 1 ∧ B+2*i+3+u.dropLast.sum=B+N+4 then 1 else 0
  have hconst (c : ℝ) : renewalMean h (fun _ ↦ c) = c := by
    clear he
    induction h with
    | zero => rfl
    | succ h ih => simp only [renewalMean, ih, tsum_mul_right, renewalWeight_hasSum.tsum_eq, one_mul]
  calc
    _ = renewalMean (i+1) f := by
      apply renew_length_congr
      intro u hu
      simpa only [rowAtom, List.take_left' hu] using hconst (f u)
    _ = _ := by
      by_cases hab : 2*i ≤ N+1
      · have hcond (u : List ℕ) : B+2*i+3+u.dropLast.sum=B+N+4 ↔ u.dropLast.sum=N+1-2*i := by omega
        simp only [f, hcond, hab, ite_true]
        rw [markedEndpoint_mass, show 2*i+(N+1-2*i)=N+1 by omega, Nat.succ_sub_one, pow_succ (1/2 : ℝ)]
        rw [div_eq_mul_inv (N.choose _ : ℝ), ← inv_pow]
        ring
      · have hcond (u : List ℕ) : B+2*i+3+u.dropLast.sum≠B+N+4 := by omega
        simp [f, hab, hcond, zeroRenewal]

/-- The finite sum of row histograms commutes with the actual renewal expectation. -/
theorem expectedRowCount_sum {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B : ℕ) (rows : Finset ℕ) :
    renewalMean a (fun u ↦ ∑ L ∈ rows, rowBlackCount ξ ε a j B L u) =
      ∑ L ∈ rows, expectedRowCount ξ ε a j B L := by
  let C : ℝ := (a:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let T (L : ℕ) (u : List ℕ) := rowBlackCount ξ ε a j B L u / C
  have hT (L : ℕ) (u : List ℕ) : 0 ≤ T L u ∧ T L u ≤ 1 := by
    have hf (i : ℕ) : 0 ≤ rowAtom B L i u ∧ rowAtom B L i u ≤ 1 := by
      dsimp [rowAtom]; split <;> norm_num
    refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ ↦ (hf i).1)) hC.le, ?_⟩
    apply (div_le_iff₀ hC).mpr
    rw [one_mul]
    let I := (Finset.range a).filter (fun i ↦ phaseDistance (renewalFrequency k (j+i) L ξ) ≤ ε)
    calc
      _ ≤ ∑ _i ∈ I, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ (hf i).2)
      _ = I.card := by simp
      _ ≤ a := by exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_range a)
      _ ≤ C := by dsimp [C]; linarith
  have H (L : ℕ) (u : List ℕ) : rowBlackCount ξ ε a j B L u = C*T L u := by
    dsimp [T]
    field_simp
  simp only [expectedRowCount, H, ← Finset.mul_sum, renew_scale,
    mean_finite_tests a rows T (fun i _ u ↦ hT i u)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  rw [← renew_scale]
  exact congrArg (renewalMean a) (funext (fun u ↦ (H L u).symm))

/-- An unrestricted row histogram is a binomial sub-sum of the genuine path
expectation. `K` bounds the count of central black indices in the supplied horizon.
The index is zero-based and the row height is absolute. -/
theorem expectedRowCount_le {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B N : ℕ)
    (D : ℝ) (K : ℕ) (hD : 0 < D)
    (hcard : ((Finset.range a).filter (fun i : ℕ ↦ |(N:ℝ)+2-4*i| ≤ D ∧
      phaseDistance (renewalFrequency k (j+i) (B+N+4) ξ) ≤ ε)).card ≤ K) :
    expectedRowCount ξ ε a j B (B+N+4) ≤
      (K:ℝ)/(8*Real.sqrt ((N:ℝ)+1)) + (N:ℝ)/(8*D^2) := by
  let black (i : ℕ) := phaseDistance (renewalFrequency k (j+i) (B+N+4) ξ) ≤ ε
  let I := (Finset.range a).filter black
  let V := I.filter (fun i ↦ 2*i ≤ N+1)
  let idx (i : ℕ) := N+1-2*i
  let w (e : ℕ) := (N.choose e : ℝ)/2^N/8
  let near (i : ℕ) := |(N:ℝ)+2-4*i| ≤ D
  have valid {i} (hi : i∈V) : 2*i ≤ N+1 := (Finset.mem_filter.mp hi).2
  have H : expectedRowCount ξ ε a j B (B+N+4) = ∑ i ∈ V, w (idx i) := by
    unfold expectedRowCount rowBlackCount
    rw [mean_finite_tests _ _ _ (fun i _ u ↦ by dsimp [rowAtom]; split <;> norm_num)]
    change (∑ i ∈ I, renewalMean a (rowAtom B (B+N+4) i)) = _
    conv_rhs => rw [show V = I.filter (fun i ↦ 2*i ≤ N+1) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    exact rowAtom_law B N i a (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  rw [H, ← Finset.sum_filter_add_sum_filter_not V near]
  apply add_le_add
  · have hc : (V.filter near).card ≤ K := by
      apply le_trans (Finset.card_le_card ?_) hcard
      intro i hi
      obtain ⟨hV,hn⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi',hb⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hV).1
      exact Finset.mem_filter.mpr ⟨hi',hn,hb⟩
    calc
      _ ≤ ∑ _i ∈ V.filter near, 1/(8*Real.sqrt ((N:ℝ)+1)) := by
        apply Finset.sum_le_sum; intro i _
        calc
          w (idx i) ≤ (1/Real.sqrt ((N:ℝ)+1))/8 :=
            div_le_div_of_nonneg_right (fair_binomial_atom_le N _) (by norm_num)
          _ = _ := by ring
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        gcongr
  · let F := V.filter (fun i ↦ ¬near i)
    have hinj : ∀ i ∈ F, ∀ l ∈ F, idx i = idx l → i=l := by
      intro i hi l hl
      have h₁ := valid (Finset.mem_filter.mp hi).1
      have h₂ := valid (Finset.mem_filter.mp hl).1
      dsimp [idx]; omega
    have hsub : F.image idx ⊆ Finset.range (N+2) := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      simp [idx]; omega
    have hmoment :
        (∑ e ∈ Finset.range (N+2), w e * (2*(e:ℝ)-N)^2) = (N:ℝ)/8 := by
      rw [Finset.sum_range_succ]
      simp only [w, Nat.choose_succ_self, Nat.cast_zero, zero_div, zero_mul, add_zero]
      calc
        _ = (∑ e ∈ Finset.range (N+1), (N.choose e : ℝ)*(2*(e:ℝ)-N)^2) / 2^N / 8 := by
          rw [Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro e _; ring
        _ = _ := by rw [binomialIndexMoment]; field_simp
    rw [← div_div]
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ F, w (idx i) * (2*(idx i : ℝ)-N)^2 := by
        apply Finset.sum_le_sum; intro i hi
        obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hi
        have hcenter : 2*(idx i : ℝ)-N = N+2-4*(i:ℝ) := by
          dsimp [idx]; rw [Nat.cast_sub (valid hv)]; push_cast; ring
        rw [hcenter]
        apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
        have h' : D < |(N:ℝ)+2-4*i| := lt_of_not_ge hn
        simpa only [sq_abs] using pow_le_pow_left₀ hD.le h'.le 2
      _ = ∑ e ∈ F.image idx, w e * (2*(e:ℝ)-N)^2 :=
        (Finset.sum_image (f := fun e ↦ w e * (2*(e:ℝ)-N)^2) hinj).symm
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ ↦ mul_nonneg (by dsimp [w]; positivity) (sq_nonneg _))).trans_eq hmoment

/-! ## An integer label for every black triangle

Multiplying the centered phase numerator by `2^B / 9^j` gives a signed integer
label. For a fixed nonzero label the congruence gives a lower cutoff on `j`,
divisibility gives an upper cutoff on `B`, and the last inequality gives the
sloping edge. These conditions are global on the nonnegative renewal lattice.
-/

def InPhaseTriangle {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (L : ℤ) (j B : ℕ) : Prop :=
  (2:ℤ)^B ∣ L ∧ (9^j * (L : ZMod (3^k)) = 9^j * (2*ξ)) ∧
    (9:ℝ)^j * |(L : ℝ)| ≤ (3:ℝ)^k * ε * 2^B

private theorem cleared_phase (k j B : ℕ) (ξ : ZMod (3^k)) :
    (2 : ZMod (3^k))^B * (phaseNumerator (renewalFrequency k j B ξ) : ZMod (3^k)) =
      9^j * (2*ξ) := by
  rw [phaseNumerator_cast]
  have h := renewal_frequency_cross_mul k 0 0 j B ξ
  simp only [Nat.zero_add, renewalFrequency, pow_zero, one_mul] at h
  unfold renewalFrequency
  linear_combination 2*h

private theorem phase_nine_dvd (k j B : ℕ) (hj : 2*j ≤ k) (ξ : ZMod (3^k)) :
    (9:ℤ)^j ∣ phaseNumerator (renewalFrequency k j B ξ) := by
  let z := renewalFrequency k j B ξ
  let u : ZMod (3^k) := 2 * ((2 : ZMod (3^k))⁻¹)^B * ξ
  have hc : (phaseNumerator z : ZMod (3^k)) =
      (((9:ℤ)^j * u.val : ℤ) : ZMod (3^k)) := by
    rw [phaseNumerator_cast]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z, u, renewalFrequency]
    ring
  have hn : (9:ℤ)^j ∣ (3:ℤ)^k := by
    rw [show (9:ℤ) = 3^2 by norm_num, ← pow_mul]
    exact pow_dvd_pow _ hj
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  push_cast at hd
  exact (dvd_sub_right (dvd_mul_right _ _)).mp (hn.trans hd)

private theorem short_phase_rep {N : ℕ} [NeZero N] (z : ZMod N) (u : ℤ)
    (hu : (u : ZMod N) = 2*z) (hs : |(u : ℝ)| < N/2) : u = phaseNumerator z := by
  have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hu.trans (phaseNumerator_cast z).symm)
  have hhalf : phaseDistance z ≤ 1/2 := abs_sub_round _
  have htri := abs_sub ((phaseNumerator z : ℤ) : ℝ) (u : ℝ)
  rw [abs_phaseNumerator] at htri
  have hb := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf : |((phaseNumerator z : ℤ) : ℝ) - u| < N := by linarith
  have hi : |phaseNumerator z - u| < (N : ℤ) := by exact_mod_cast hf
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hi ((dvd_abs _ _).mpr hc)
  exact (sub_eq_zero.mp (abs_eq_zero.mp this)).symm

private theorem label_equation {k j B : ℕ} {ξ : ZMod (3^k)} {ε : ℝ} {L : ℤ}
    (hε : ε < 1/2) (h : InPhaseTriangle ξ ε L j B) :
    (9:ℤ)^j * L = (2:ℤ)^B * phaseNumerator (renewalFrequency k j B ξ) := by
  obtain ⟨⟨t, ht⟩, hc, hs⟩ := h
  let z := renewalFrequency k j B ξ
  have hu : (((9:ℤ)^j * t : ℤ) : ZMod (3^k)) = 2*z := by
    have h2 := (ZMod.isUnit_iff_coprime 2 (3^k)).mpr
      ((show Nat.Coprime 2 3 by decide).pow_right k)
    apply (h2.pow B).mul_left_cancel
    have hz := cleared_phase k j B ξ
    rw [phaseNumerator_cast] at hz
    rw [ht] at hc
    push_cast at hc ⊢
    dsimp [z]
    linear_combination hc - hz
  have hs' : |(((9:ℤ)^j * t : ℤ) : ℝ)| < (3^k : ℕ) / 2 := by
    rw [ht] at hs
    push_cast at hs ⊢
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^B)] at hs
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^j)]
    have hb : (9:ℝ)^j * |(t:ℝ)| ≤ 3^k * ε := by
      apply le_of_mul_le_mul_right (a := (2:ℝ)^B) _ (by positivity)
      convert hs using 1
      ring
    linarith [mul_lt_mul_of_pos_left hε (by positivity : (0:ℝ) < 3^k)]
  have hv := short_phase_rep z _ hu hs'
  rw [ht, ← hv]
  ring

/-- A global, disjoint triangle decomposition below the half-period, restricted to
the time range in which the conductor has not expired. -/
theorem black_iff_unique_triangle (k j B : ℕ) (hj : 2*j ≤ k) (ξ : ZMod (3^k))
    {ε : ℝ} (hε : ε < 1/2) :
    phaseDistance (renewalFrequency k j B ξ) ≤ ε ↔ ∃! L : ℤ, InPhaseTriangle ξ ε L j B := by
  let z := renewalFrequency k j B ξ
  have hab := abs_phaseNumerator z
  push_cast at hab
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := phase_nine_dvd k j B hj ξ
    change phaseNumerator z = (9:ℤ)^j * t at ht
    refine ⟨2^B * t, ⟨dvd_mul_right _ _, ?_, ?_⟩, ?_⟩
    · have hc := cleared_phase k j B ξ
      change _ * (phaseNumerator z : ZMod (3^k)) = _ at hc
      rw [ht] at hc
      push_cast at hc ⊢
      linear_combination hc
    · rw [ht] at hab
      push_cast at hab ⊢
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^j)] at hab
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^B)]
      calc
        _ = ((3:ℝ)^k * phaseDistance z) * 2^B := by rw [← hab]; ring
        _ ≤ _ := by dsimp [z]; gcongr
    · intro L hL
      have he := label_equation hε hL
      change _ = _ * phaseNumerator z at he
      rw [ht] at he
      exact mul_left_cancel₀ (by positivity : (9:ℤ)^j ≠ 0) (he.trans (by ring))
  · rintro ⟨L, hL, _⟩
    have he := congrArg (fun v : ℤ ↦ |(v : ℝ)|) (label_equation hε hL)
    push_cast at he
    simp only [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^j),
      abs_of_pos (by positivity : (0:ℝ) < 2^B), abs_phaseNumerator, Nat.cast_pow,
      Nat.cast_ofNat] at he
    have hb := hL.2.2
    rw [he] at hb
    apply le_of_mul_le_mul_left (a := (2:ℝ)^B * 3^k) _ (by positivity)
    linarith only [show (2:ℝ)^B * 3^k * phaseDistance (renewalFrequency k j B ξ) ≤
        (2:ℝ)^B * 3^k * ε by convert hb using 1 <;> ring]

/-- Nearby black sites in the direction of the renewal walk have identical labels.
Thus two distinct triangles cannot occur at these displacements. -/
theorem triangle_separation_ne (k j B a b : ℕ) (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : ε < 1/2) (hclose : ((2:ℝ)^b + 9^a)*ε < 1) (hj : 2*(j+a) ≤ k)
    {L M : ℤ} (h₀ : InPhaseTriangle ξ ε L j B) (h₁ : InPhaseTriangle ξ ε M (j+a) (B+b)) :
    L = M := by
  have black {i T : ℕ} {u : ℤ} (hi : 2*i ≤ k) (hu : InPhaseTriangle ξ ε u i T) :
      phaseDistance (renewalFrequency k i T ξ) ≤ ε := by
    apply (black_iff_unique_triangle k i T hi ξ hε).mpr
    refine ⟨u, hu, fun t ht ↦ ?_⟩
    exact mul_left_cancel₀ (by positivity : (9:ℤ)^i ≠ 0)
      ((label_equation hε ht).trans (label_equation hε hu).symm)
  have hc := bad_phase_cross_mul k j B a b ξ hclose (black (by omega) h₀) (black hj h₁)
  have h₀' := label_equation hε h₀
  have h₁' := label_equation hε h₁
  rw [pow_add, pow_add] at h₁'
  apply mul_left_cancel₀ (by positivity : (9:ℤ)^j * 9^a ≠ 0)
  linear_combination 9^a * h₀' - h₁' - 2^B * hc

/-- Top row of the integer-labelled triangle, for a nonzero label. -/
def triangleTop (L : ℤ) : ℕ := L.natAbs.factorization 2

private theorem label_top_iff {L : ℤ} (hL : L ≠ 0) (B : ℕ) :
    (2 : ℤ)^B ∣ L ↔ B ≤ triangleTop L := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, Int.natCast_dvd]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hL)

private theorem left_cutoff_exists {k : ℕ} (ξ : ZMod (3^k)) (L : ℤ) :
    ∃ i : ℕ, 9^i * (L : ZMod (3^k)) = 9^i * (2*ξ) := by
  refine ⟨k, ?_⟩
  have hzero : (3 : ZMod (3^k))^k = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod (3^k)) (n := 3), ← Nat.cast_pow, ZMod.natCast_self]
  rw [show (9 : ZMod (3^k)) = 3*3 by norm_num, mul_pow, hzero]
  simp

/-- Leftmost pair index satisfying the label congruence. -/
def triangleLeft {k : ℕ} (ξ : ZMod (3^k)) (L : ℤ) : ℕ :=
  Nat.find (left_cutoff_exists ξ L)

/-- Axis-aligned edges and sloping edge in lattice coordinates. -/
theorem phase_triangle_shape {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (L : ℤ)
    (hL : L ≠ 0) (j B : ℕ) : InPhaseTriangle ξ ε L j B ↔
      B ≤ triangleTop L ∧ triangleLeft ξ L ≤ j ∧
        (9:ℝ)^j * |(L:ℝ)| ≤ (3:ℝ)^k * ε * 2^B := by
  rw [InPhaseTriangle, label_top_iff hL]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun hc ↦ Nat.find_min' (left_cutoff_exists ξ L) hc, ?_⟩
  intro hl
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hl
  have hc := Nat.find_spec (left_cutoff_exists ξ L)
  change 9^(triangleLeft ξ L) * (L : ZMod (3^k)) = 9^(triangleLeft ξ L) * (2*ξ) at hc
  rw [ha, pow_add]
  linear_combination 9^a * hc

/-- At primitive conductor an actual visit before the terminal boundary has nonzero
label, so its top row and left column in `phase_triangle_shape` are defined. -/
theorem primitive_triangle_label_ne_zero {k j B : ℕ} {ξ : ZMod (3^k)} (hu : IsUnit ξ)
    (hj : 2*j < k) {ε : ℝ} (hε : ε < 1/2) {L : ℤ} (h : InPhaseTriangle ξ ε L j B) :
    L ≠ 0 := by
  intro hz
  have he := label_equation hε h
  rw [hz, mul_zero, eq_comm, mul_eq_zero] at he
  have hn := he.resolve_left (by positivity)
  have hf := primitive_phase_floor k j B ξ hu hj
  have hab := abs_phaseNumerator (renewalFrequency k j B ξ)
  rw [hn] at hab
  push_cast at hab
  have hd : 0 < phaseDistance (renewalFrequency k j B ξ) := lt_of_lt_of_le (by positivity) hf
  have hp := mul_pos (by positivity : (0:ℝ) < 3^k) hd
  simp only [abs_zero] at hab
  linarith

/-- If the vertical coordinate crosses the top with small overshoot and sufficient
upward slope, the new site is white. This deterministic first-passage test is
uniform in the size of the triangle and in the original frequency. -/
theorem triangle_first_passage_white {k j B a s b : ℕ} (ξ : ZMod (3^k))
    {ε : ℝ} (hε : ε < 1/2) (hclose : ((2:ℝ)^b+1)*ε < 1) (hj : 2*(j+a) ≤ k)
    {L : ℤ} (hL : L ≠ 0) (h : InPhaseTriangle ξ ε L j B)
    (htop : triangleTop L = B+s) (hb : 0 < b) (hslope : (9:ℝ)^a ≤ 2^s) :
    ε < phaseDistance (renewalFrequency k (j+a) (B+s+b) ξ) := by
  have H := (phase_triangle_shape ξ ε L hL j B).mp h
  have upper : InPhaseTriangle ξ ε L (j+a) (B+s) := by
    apply (phase_triangle_shape ξ ε L hL _ _).mpr
    refine ⟨htop.ge, H.2.1.trans (Nat.le_add_right ..), ?_⟩
    rw [pow_add, pow_add]
    calc
      _ = (9^j * |(L:ℝ)|) * 9^a := by ring
      _ ≤ ((3:ℝ)^k * ε * 2^B) * 2^s :=
        mul_le_mul H.2.2 hslope (by positivity) ((by positivity : 0 ≤ (9:ℝ)^j * |(L:ℝ)|).trans H.2.2)
      _ = _ := by ring
  by_contra! hbad
  obtain ⟨M, hm, _⟩ := (black_iff_unique_triangle k (j+a) (B+s+b) hj ξ hε).mp hbad
  have hsame : L = M := triangle_separation_ne k (j+a) (B+s) 0 b ξ hε
    (by simpa using hclose) (by simpa using hj) upper (by simpa using hm)
  have hrow := ((phase_triangle_shape ξ ε L hL _ _).mp (hsame ▸ hm)).1
  omega

private theorem top_odd_part {L : ℤ} (hL : L ≠ 0) :
    ∃ v : ℤ, L = 2^triangleTop L * v ∧ ¬2 ∣ v := by
  obtain ⟨v, hv⟩ := (label_top_iff hL _).mpr (le_refl _)
  refine ⟨v, hv, ?_⟩
  rintro ⟨u, hu⟩
  have hd : (2:ℤ)^(triangleTop L+1) ∣ L := ⟨u, hv.trans (by rw [hu, pow_succ]; ring)⟩
  exact Nat.not_succ_le_self _ ((label_top_iff hL _).mp hd)

/-- The height still to climb inside a triangle is controlled by the remaining
pair clock, including the threshold factor. -/
theorem triangle_height_budget {m j r B s : ℕ} {ξ : ZMod (3^(2*m))} {L : ℤ} {ε : ℝ}
    (hr : j+r = m) (hL : L ≠ 0) (h : InPhaseTriangle ξ ε L j B)
    (ht : triangleTop L = B+s) : (2:ℝ)^s ≤ 9^r * ε := by
  obtain ⟨v, hv, _⟩ := top_odd_part hL
  have hvn : v ≠ 0 := by rintro rfl; exact hL (hv.trans (mul_zero _))
  have hvabs : (1:ℝ) ≤ |(v:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |v| by have := abs_pos.mpr hvn; omega)
  have hs := h.2.2
  rw [hv, ht, pow_add] at hs
  push_cast at hs
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^B * 2^s),
    pow_mul, show (3:ℝ)^2 = 9 by norm_num, ← hr, pow_add] at hs
  apply le_of_mul_le_mul_left (a := (9:ℝ)^j * 2^B) _ (by positivity)
  calc
    _ ≤ 9^j * (2^B * 2^s * |(v:ℝ)|) := by
      convert mul_le_mul_of_nonneg_left hvabs
        (by positivity : (0:ℝ) ≤ 9^j * 2^B * 2^s) using 1 <;> ring
    _ ≤ _ := hs.trans_eq (by ring)

/-- A black site above the top gives a short integer representative modulo `2^b`.
This records the wrap around the odd modulus `3^k` before reducing modulo `2^b`. -/
theorem black_above_top_witness {k i T b : ℕ} {ξ : ZMod (3^k)} {ε : ℝ}
    {L v : ℤ} (hε : ε < 1/2) (h : InPhaseTriangle ξ ε L i T)
    (hv : L = 2^T*v) (h₁ : phaseDistance (renewalFrequency k i (T+b) ξ) ≤ ε) :
    ∃ q : ℤ, |(q:ℝ)| ≤ (2^b+1)*ε ∧
      (9^i * (v : ZMod (2^b)) = (q : ZMod (2^b)) * 3^k) := by
  let z := renewalFrequency k i T ξ
  let w := renewalFrequency k i (T+b) ξ
  have hz : phaseNumerator z = (9:ℤ)^i * v := by
    have he := label_equation hε h
    rw [hv] at he
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^T ≠ 0)
    linear_combination -he
  have hm : (((2:ℤ)^b * phaseNumerator w : ℤ) : ZMod (3^k)) = (phaseNumerator z : ZMod (3^k)) := by
    push_cast
    rw [phaseNumerator_cast, phaseNumerator_cast]
    have he := renewal_frequency_cross_mul k i T 0 b ξ
    simp only [Nat.add_zero, pow_zero, one_mul] at he
    dsimp [w,z]
    linear_combination 2*he
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hm
  push_cast at hq
  refine ⟨q, ?_, ?_⟩
  · have he := congrArg (fun u : ℤ ↦ |(u:ℝ)|) hq
    push_cast at he
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3^k)] at he
    have htop : phaseDistance z ≤ ε := by
      have eqn := label_equation hε h
      have hsize := h.2.2
      have heq := congrArg (fun u : ℤ ↦ |(u:ℝ)|) eqn
      push_cast at heq
      simp only [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^i),
        abs_of_pos (by positivity : (0:ℝ) < 2^T), abs_phaseNumerator,
        Nat.cast_pow, Nat.cast_ofNat] at heq
      rw [heq] at hsize
      apply le_of_mul_le_mul_left (a := (2:ℝ)^T * 3^k) _ (by positivity)
      dsimp only [z]
      convert hsize using 1 <;> ring
    apply le_of_mul_le_mul_left (a := (3:ℝ)^k) _ (by positivity)
    rw [← he]
    calc
      _ ≤ |((phaseNumerator z : ℤ) : ℝ)| + |(2:ℝ)^b * (phaseNumerator w : ℝ)| := abs_sub _ _
      _ = (3:ℝ)^k * phaseDistance z + 2^b * ((3:ℝ)^k * phaseDistance w) := by
        simp [abs_mul, abs_phaseNumerator]
      _ ≤ (3:ℝ)^k * ε + 2^b * ((3:ℝ)^k * ε) := add_le_add
        (mul_le_mul_of_nonneg_left htop (by positivity)) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity))
      _ = _ := by ring
  · rw [hz] at hq
    have hmod := congrArg (fun u : ℤ ↦ (u : ZMod (2^b))) hq
    push_cast at hmod
    have hzero : (2 : ZMod (2^b))^b = 0 := by
      rw [← Nat.cast_ofNat (R := ZMod (2^b)) (n := 2), ← Nat.cast_pow, ZMod.natCast_self]
    rw [hzero, zero_mul, sub_zero] at hmod
    simpa [mul_comm] using hmod

open Classical in
/-- Across one complete horizontal period, count the black sites at a prescribed
height above a common triangle top. The constant is independent of the conductor. -/
theorem black_above_top_count {k : ℕ} (ξ : ZMod (3^k)) (L : ℤ) (hL : L ≠ 0)
    {ε : ℝ} (hε : ε < 1/2) (J d H : ℕ) (hH : ((2:ℝ)^(d+3)+1)*ε ≤ H) :
    ((Finset.range (2^d)).filter fun i ↦ InPhaseTriangle ξ ε L (J+i) (triangleTop L) ∧
      phaseDistance (renewalFrequency k (J+i) (triangleTop L + (d+3)) ξ) ≤ ε).card ≤ 2*H+1 := by
  classical
  obtain ⟨v, hv, hodd⟩ := top_odd_part hL
  have hu : IsUnit (v : ZMod (2^(d+3))) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    push_cast
    exact (Int.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left
  apply le_trans (Finset.card_le_card ?_) (dyadic_window_sieve d J H _ (3^k) hu)
  intro i hi
  obtain ⟨hr, htop, hb⟩ := Finset.mem_filter.mp hi
  obtain ⟨q, hq, hmod⟩ := black_above_top_witness hε htop hv hb
  have hab : |q| ≤ (H:ℤ) := by exact_mod_cast hq.trans hH
  exact Finset.mem_filter.mpr ⟨hr, q, hab, hmod⟩

/-- An arbitrarily small uniform expected count on each of finitely many
rows above the top. The depth cutoff may depend on the width of the slab. -/
def DeepRowBound (ε η : ℝ) : Prop := ∃ b₀ : ℕ, ∀ W : ℕ, ∃ S : ℕ,
    ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ (j r B s a b : ℕ) (L : ℤ),
    j+r=m → S≤s → a≤7*r/8 → b₀<b → b≤b₀+W → L≠0 →
    InPhaseTriangle ξ (8*ε) L j B → triangleTop L=B+s →
    expectedRowCount ξ ε a j B (B+s+b) ≤ η

private theorem period_window (p : ℕ → Prop) [DecidablePred p] (P : ℕ) (hP : 0<P)
    (c : ℝ) (hc : 0 ≤ c) (full : ∀ J, (((Finset.range P).filter fun i ↦ p (J+i)).card : ℝ) ≤ c*P)
    (W J : ℕ) : (((Finset.range W).filter fun i ↦ p (J+i)).card : ℝ) ≤ c*W+P := by
  induction W using Nat.strong_induction_on generalizing J with
  | ind W ih =>
    by_cases hw : W<P
    · have ha : ((Finset.range W).filter fun i ↦ p (J+i)).card ≤ W :=
        (Finset.card_filter_le ..).trans_eq (Finset.card_range W)
      have hz : (0:ℝ) ≤ c*W := by positivity
      have : (W:ℝ) ≤ P := by exact_mod_cast hw.le
      exact (show ((((Finset.range W).filter fun i ↦ p (J+i)).card):ℝ) ≤ W by exact_mod_cast ha).trans
        (by linarith)
    · have he : W = (W-P)+P := by omega
      have first := ih (W-P) (by omega) J
      have second := full (J+(W-P))
      rw [Finset.natCast_card_filter] at first second ⊢
      rw [he, Finset.sum_range_add]
      simp only [← Nat.add_assoc] at *
      push_cast
      linarith

open Classical in
/-- A finite horizontal interval above the top contains a small density of black
sites, with an additive error of one full dyadic period. -/
theorem black_above_top_window {k : ℕ} (ξ : ZMod (3^k)) (L : ℤ) (hL : L ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 33*δ < 1) (J W b : ℕ) (hb : 0<b) :
    (((Finset.range W).filter fun i ↦ InPhaseTriangle ξ δ L (J+i) (triangleTop L) ∧
      phaseDistance (renewalFrequency k (J+i) (triangleTop L+b) ξ) ≤ δ).card : ℝ)
      ≤ 80*δ*W+2^b := by
  classical
  let p (i : ℕ) := InPhaseTriangle ξ δ L i (triangleTop L) ∧
      phaseDistance (renewalFrequency k i (triangleTop L+b) ξ) ≤ δ
  change (((Finset.range W).filter fun i ↦ p (J+i)).card : ℝ) ≤ _
  by_cases ht : ((2:ℝ)^b+1)*δ < 1
  · have empty : ∀ i, ¬p i := by
      intro i hi
      obtain ⟨v, hv, hodd⟩ := top_odd_part hL
      obtain ⟨q, hq, he⟩ := black_above_top_witness (by linarith) hi.1 hv hi.2
      have hz : q = 0 := by
        have hh : |q| < (1:ℤ) := by exact_mod_cast hq.trans_lt ht
        exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg q))
      subst q
      simp only [Int.cast_zero, zero_mul] at he
      have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd ((9:ℤ)^i*v) (2^b)).mp (by push_cast; exact he)
      push_cast at hdiv
      have hd : (2:ℤ) ∣ 9^i*v := dvd_trans (dvd_pow_self _ (by omega : b ≠ 0)) hdiv
      rcases Int.prime_two.dvd_mul.mp hd with h | h
      · exact (by decide : ¬ (2:ℤ) ∣ 9) (Int.prime_two.dvd_of_dvd_pow h)
      · exact hodd h
    simp [empty]
    positivity
  · have hb3 : 3 ≤ b := by
      by_contra! hf
      interval_cases b <;> norm_num at ht <;> linarith
    let d := b-3
    have he : b = d+3 := by dsimp [d]; omega
    let H := ⌈((2:ℝ)^b+1)*δ⌉₊
    have hceil : (H:ℝ) < ((2:ℝ)^b+1)*δ+1 := Nat.ceil_lt_add_one (by positivity)
    have hp : (2:ℝ)^b = 8*2^d := by rw [he, pow_add]; ring
    have hp' : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    have bound (I : ℕ) : (((Finset.range (2^d)).filter fun i ↦ p (I+i)).card : ℝ) ≤ 80*δ*(2^d:ℕ) := by
      have cc := black_above_top_count ξ L hL (by linarith : δ < 1/2) I d H (by rw [← he]; exact Nat.le_ceil _)
      rw [← he] at cc
      have hr : (((Finset.range (2^d)).filter fun i ↦ p (I+i)).card : ℝ) ≤ 2*H+1 := by exact_mod_cast cc
      push_cast
      apply hr.trans
      nlinarith [mul_nonneg (sub_nonneg.mpr hp') hδ, congrArg (· * δ) hp]
    have h := period_window p (2^d) (by positivity) (80*δ) (by positivity) bound W J
    push_cast at h
    linarith [show (0:ℝ) ≤ 2^d by positivity]

private theorem triangle_central_top {k j B s i : ℕ} {ξ : ZMod (3^k)} {δ : ℝ}
    {L : ℤ} (hL : L ≠ 0) (h : InPhaseTriangle ξ δ L j B) (ht : triangleTop L=B+s)
    (hi : 10*i≤3*s) : InPhaseTriangle ξ δ L (j+i) (triangleTop L) := by
  have hs : (9:ℝ)^i ≤ 2^s := by
    have hc : ((9:ℝ)^i)^3 ≤ (2^s)^3 := calc
      _ = ((9:ℝ)^3)^i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((2:ℝ)^10)^i := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ (2^s)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm s]; exact pow_le_pow_right₀ (by norm_num) hi
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hc
  have H := (phase_triangle_shape ξ δ L hL j B).mp h
  apply (phase_triangle_shape ξ δ L hL _ _).mpr
  refine ⟨le_rfl, H.2.1.trans (Nat.le_add_right ..), ?_⟩
  rw [ht, pow_add, pow_add]
  calc
    _ = (9^j * |(L:ℝ)|) * 9^i := by ring
    _ ≤ ((3:ℝ)^k * δ * 2^B) * 2^s := mul_le_mul H.2.2 hs (by positivity)
      ((by positivity : 0 ≤ (9:ℝ)^j * |(L:ℝ)|).trans H.2.2)
    _ = _ := by ring

open Classical in
private theorem central_row_card {k a j B s b N D : ℕ} (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : 33*(8*ε)<1) (hb : 0<b) (hN : N+4=s+b)
    (hs : 10*(D+b+10)≤s) {L : ℤ} (hL : L ≠ 0) (h : InPhaseTriangle ξ (8*ε) L j B)
    (ht : triangleTop L=B+s) :
    (((Finset.range a).filter fun i : ℕ ↦ |(N:ℝ)+2-4*i|≤D ∧
      phaseDistance (renewalFrequency k (j+i) (B+N+4) ξ) ≤ ε).card : ℝ)
        ≤ 80*(8*ε)*(D+2)+2^b := by
  classical
  let lo := (N+2-D)/4
  let S := (Finset.range a).filter fun i : ℕ ↦ |(N:ℝ)+2-4*i|≤D ∧
      phaseDistance (renewalFrequency k (j+i) (B+N+4) ξ) ≤ ε
  have caps {i : ℕ} (hi : i ∈ S) : 4*i≤N+2+D ∧ N+2≤4*i+D := by
    have H := abs_le.mp (Finset.mem_filter.mp hi).2.1
    constructor
    · exact_mod_cast (show 4*(i:ℝ)≤N+2+D by linarith)
    · exact_mod_cast (show (N:ℝ)+2≤4*i+D by linarith)
  have window := black_above_top_window ξ L hL (by positivity : 0≤8*ε) hsmall (j+lo) (D+2) b hb
  have bound : S.card ≤ ((Finset.range (D+2)).filter fun z ↦
      InPhaseTriangle ξ (8*ε) L (j+lo+z) (triangleTop L) ∧
      phaseDistance (renewalFrequency k (j+lo+z) (triangleTop L+b) ξ) ≤ 8*ε).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ i-lo)
    · intro i hi
      have H := caps hi
      have hi' := (Finset.mem_filter.mp hi).2.2
      have hlo : lo ≤ i := by dsimp [lo]; omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by dsimp [lo]; omega), ?_⟩
      rw [show j+lo+(i-lo)=j+i by omega]
      refine ⟨triangle_central_top hL h ht (by omega), ?_⟩
      rw [show triangleTop L+b=B+N+4 by omega]
      exact hi'.trans (by linarith)
    · intro i hi y hy he
      have h₁ := caps hi
      have h₂ := caps hy
      dsimp [lo] at he
      omega
  change (S.card:ℝ) ≤ _
  push_cast at window
  exact (Nat.cast_le.mpr bound).trans window

set_option maxRecDepth 4000 in
/-- The mass in every one of finitely many fixed rows above a deep triangle
is uniformly small. The phase tolerance is selected before the slab width. -/
theorem deepRowBound_exists (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 33*(8*ε)<1 ∧ DeepRowBound ε η := by
  classical
  let M := max 1 (1/η)
  have hM : (1:ℝ) ≤ M := le_max_left ..
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hηM : 1 ≤ M*η := (div_le_iff₀ hη).mp (le_max_right ..)
  have hηM₂ : 1 ≤ η*M^2 := calc
    1 ≤ M*η := hηM
    _ ≤ (M*η)*M := le_mul_of_one_le_right (by positivity) hM
    _ = _ := by ring
  let ε := min (1/1000:ℝ) (η/(1000*(M+3)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hsmall : 33*(8*ε)<1 := by linarith [show ε ≤ 1/1000 from min_le_left ..]
  have htiny : ε*(M+3) ≤ η/1000 := by
    have H := (le_div_iff₀ (show 0 < 1000*(M+3) by positivity)).mp
      (show ε ≤ η/(1000*(M+3)) from min_le_right ..)
    linarith
  refine ⟨ε,hε,hsmall,0,?_⟩
  intro W
  obtain ⟨P,hP⟩ := exists_nat_gt (max ((2:ℝ)^W/η) (40*(M+1)))
  have hp : 2^W < (P:ℝ)*η := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_left ..) hP)
  have hm : 40*(M+1) < P := lt_of_le_of_lt (le_max_right ..) hP
  refine ⟨P^2 + 100*(W+20)+10, ?_⟩
  intro m ξ _ j r B s a b L _ hs _ hb hbW hL htri htop
  let N := s+b-4
  have hN : N+4=s+b := by dsimp [N]; omega
  have hpN : P^2 ≤ N+1 := by omega
  have hsW : 100*(W+20) ≤ s :=
    (Nat.le_add_left _ (P^2)).trans ((Nat.le_add_right _ 10).trans hs)
  let x : ℝ := Real.sqrt (N+1)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx₂ : x^2 = N+1 := Real.sq_sqrt (by positivity)
  have hPx : (P:ℝ) ≤ x := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hx.le).mp
    rw [hx₂]
    exact_mod_cast hpN
  have hx₁ : 1 ≤ x := by linarith
  have hN' : (N:ℝ)+4=s+b := by exact_mod_cast hN
  have hW' : (b:ℝ) ≤ W := by exact_mod_cast (show b≤W by omega)
  have hsW' : (100:ℝ)*(W+20) ≤ s := by exact_mod_cast hsW
  let D := ⌈M*x⌉₊
  have hD₀ : M*x ≤ D := Nat.le_ceil _
  have hD₁ : (D:ℝ) < M*x+1 := Nat.ceil_lt_add_one (by positivity)
  have hDpos : (0:ℝ)<D := (mul_pos hMpos hx).trans_le hD₀
  have hbudget : 10*(D+b+10) ≤ s := by
    have H := mul_le_mul_of_nonneg_right (show 40*M ≤ x by linarith) hx.le
    exact_mod_cast (show (10:ℝ)*((D:ℝ)+b+10) ≤ s by nlinarith)
  let K := ((Finset.range a).filter fun i : ℕ ↦ |(N:ℝ)+2-4*i| ≤ D ∧
    phaseDistance (renewalFrequency (2*m) (j+i) (B+N+4) ξ) ≤ ε).card
  have hK : (K:ℝ) ≤ 80*(8*ε)*(D+2)+2^b :=
    central_row_card ξ hε.le hsmall hb hN hbudget hL htri htop
  have hrow := expectedRowCount_le ξ ε a j B N (D:ℝ) K hDpos le_rfl
  rw [show B+s+b=B+N+4 by omega]
  apply hrow.trans
  change (K:ℝ)/(8*x) + N/(8*(D:ℝ)^2) ≤ η
  have hDx : (D:ℝ)+2 ≤ (M+3)*x := by nlinarith
  have hbPow : (2:ℝ)^b ≤ η*x := calc
    _ ≤ 2^W := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (P:ℝ)*η := hp.le
    _ ≤ η*x := by rw [mul_comm]; gcongr
  have hK' : (K:ℝ)/(8*x) ≤ η/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hDx (show 0 ≤ 80*(8*ε) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right htiny hx.le
    nlinarith [mul_nonneg hη.le hx.le]
  have hK'' : (N:ℝ)/(8*(D:ℝ)^2) ≤ η/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hMpos.le hx.le) hD₀ 2) hη.le
    have h₂ := mul_le_mul_of_nonneg_right hηM₂ (sq_nonneg x)
    nlinarith [mul_nonneg hη.le (sq_nonneg (D:ℝ))]
  linarith

/-- From a black site with remaining vertical height s in (11h-11,11h], a
disjoint family of actual short exits has total mass at least 1/32. Every
selected path has a counted white mark by pair 3h+1. -/
theorem triangle_short_white_exit {k j B s h : ℕ} (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : ε < 1/2) (hclose : 33*ε < 1) (hh : 32 ≤ h)
    (hl : 11*h ≤ s+10) (hu : s ≤ 11*h) (hj : 2*(j+3*h) ≤ k)
    {L : ℤ} (hL : L ≠ 0) (hb : InPhaseTriangle ξ ε L j B) (ht : triangleTop L = B+s) :
    1/32 ≤ ∑ m ∈ Finset.range (3*h), renewalMean m (fun u ↦ renewalMean 2 (fun v ↦
      if 2*m+u.sum ≤ s ∧ v = [s-(2*m+u.sum)-1, 1] ∧
          0 < whiteCount k ξ ε j B (u++v) then 1 else 0)) := by
  apply (shortExitMass_lower hh hu).trans_eq
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_range.mp hm
  rw [shortExitMass_paths]
  apply renew_congr_length
  intro u hulen
  apply congrArg (renewalMean 2)
  funext v
  by_cases hpre : 2*m+u.sum ≤ s
  · by_cases hv : v = [s-(2*m+u.sum)-1, 1]
    · subst v
      let t := s-(2*m+u.sum)-1
      let b := 2*m+u.sum+t+5-s
      have hb₁ : 0 < b := by dsimp [b,t]; omega
      have hb₂ : b ≤ 5 := by dsimp [b,t]; omega
      have hslope : (9:ℝ)^(m+1) ≤ 2^s := calc
        _ ≤ 9^(3*h) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((9:ℝ)^3)^h := pow_mul ..
        _ ≤ ((2:ℝ)^10)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = 2^(10*h) := (pow_mul ..).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have hclose' : ((2:ℝ)^b+1)*ε < 1 := by
        by_cases hε₀ : 0 ≤ ε
        · have H := pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) hb₂
          norm_num at H
          exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)^b+1 ≤ 33) hε₀).trans_lt hclose
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hε₀)).trans_lt zero_lt_one
      have H := triangle_first_passage_white (a := m+1) ξ hε hclose' (by omega)
        hL hb ht hb₁ hslope
      have he : B+s+b = B+u.sum+2*m+(t+2)+(1+2) := by dsimp [b,t]; omega
      rw [he, ← Nat.add_assoc j m 1] at H
      have hw : 0 < whiteCount k ξ ε j B (u++[t,1]) := by
        rw [whiteCount_append, hulen]
        simp only [whiteCount, true_and, H, ite_true, Nat.add_zero]
        omega
      change (if 2*m+u.sum ≤ s ∧ [t,1] = [t,1] then 1 else 0 : ℝ) = _
      simp [hpre, hw, t] at hw ⊢
    · simp [hpre, hv]
  · simp [hpre]

private theorem renew_one (m : ℕ) : renewalMean m (fun _ ↦ 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa only [renewalMean, ih, mul_one] using renewalWeight_hasSum.tsum_eq

private theorem renew_mono_length (m : ℕ) (f g : List ℕ → ℝ)
    (hf : ∀ l, 0 ≤ f l) (hg : ∀ l, 0 ≤ g l ∧ g l ≤ 1)
    (h : ∀ l, l.length = m → f l ≤ g l) : renewalMean m f ≤ renewalMean m g := by
  rw [renew_congr_length m f (fun l => if l.length = m then f l else 0) (by simp_all)]
  apply renewal_mono_unit
  · intro l; split; exact hf l; exact le_rfl
  · intro l; split; exact h l ‹_›; exact (hg l).1
  · exact fun l => (hg l).2

open Classical in
private theorem renewal_disjoint (m : ℕ) (I : Finset ℕ) (E : ℕ → List ℕ → Prop)
    (uniq : ∀ i j l, E i l → E j l → i = j) :
    (∑ i ∈ I, renewalMean m (fun l ↦ if E i l then 1 else 0)) =
    renewalMean m (fun l ↦ @ite ℝ (∃ i ∈ I, E i l)
      (Classical.propDecidable _) 1 0) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [zeroRenewal]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, ih, ← renew_add_unit _ _ _
      (fun l ↦ by split <;> norm_num) (fun l ↦ by split <;> norm_num)]
    apply congrArg (renewalMean m)
    funext l
    by_cases he : E i l
    · have hn : ¬ ∃ j ∈ I, E j l := by
        rintro ⟨j, hj, hE⟩
        exact hi (uniq i j l he hE ▸ hj)
      simp [he, hn]
    · simp [he]

private def prefixHeight (i : ℕ) (l : List ℕ) := 2*i + (l.take i).sum

private theorem prefixHeight_mono (l : List ℕ) : Monotone (fun i ↦ prefixHeight i l) := by
  intro i j hij
  obtain ⟨w, hw⟩ := List.take_prefix_take_left (l := l) hij
  simp only [prefixHeight, ← hw, List.sum_append]
  omega

/-- Single-horizon probability of at least one marked white visit from a large
triangle. The positive raw waits ensure that the cylinder crossing indices
are mutually exclusive on every full trajectory. -/
theorem triangle_white_probability {k j B s h : ℕ} (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : ε < 1/2) (hclose : 33*ε < 1) (hh : 32 ≤ h)
    (hl : 11*h ≤ s+10) (hu : s ≤ 11*h) (hj : 2*(j+3*h) ≤ k)
    {L : ℤ} (hL : L ≠ 0) (hb : InPhaseTriangle ξ ε L j B) (ht : triangleTop L = B+s) :
    1/32 ≤ renewalMean (3*h+1) (fun l ↦ if 0 < whiteCount k ξ ε j B l then 1 else 0) := by
  classical
  let W (l : List ℕ) := 0 < whiteCount k ξ ε j B l
  let E (m : ℕ) (l : List ℕ) := prefixHeight m l ≤ s ∧ s < prefixHeight (m+1) l ∧ W l
  have order (m n : ℕ) (l : List ℕ) (he : E m l) (hf : E n l) : ¬m<n := by
    intro h
    exact (not_lt_of_ge ((prefixHeight_mono l h).trans hf.1)) he.2.1
  have uniq (m n : ℕ) (l : List ℕ) (he : E m l) (hf : E n l) : m = n :=
    le_antisymm (Nat.le_of_not_gt (order n m l hf he)) (Nat.le_of_not_gt (order m n l he hf))
  apply (triangle_short_white_exit ξ hε hclose hh hl hu hj hL hb ht).trans
  calc
    _ ≤ ∑ m ∈ Finset.range (3*h), renewalMean (3*h+1)
        (fun l ↦ @ite ℝ (E m l) (Classical.propDecidable _) 1 0) := by
      apply Finset.sum_le_sum
      intro m hm
      have Hm := Finset.mem_range.mp hm
      let d := 3*h-m-1
      have hd : 3*h+1 = m+(2+d) := by dsimp [d]; omega
      rw [hd, renewalMean_append]
      apply renew_mono_length
      · intro u; exact (renew_unit 2 _ (fun _ ↦ by split <;> norm_num)).1
      · intro u; exact renew_unit _ _ (fun _ ↦ by split <;> norm_num)
      intro u hulen
      rw [renewalMean_append]
      apply renew_mono_length
      · intro v; split <;> norm_num
      · intro v; exact renew_unit _ _ (fun _ ↦ by split <;> norm_num)
      intro v _
      split
      next he =>
        obtain ⟨hpre, hv, hwhite⟩ := he
        have hall (w : List ℕ) : E m (u++(v++w)) := by
          refine ⟨?_, ?_, ?_⟩
          · simpa only [prefixHeight, ← hulen, List.take_left] using (hulen ▸ hpre)
          · subst v
            simp only [prefixHeight, ← hulen, List.take_length_add_append, List.cons_append,
              List.take_succ_cons, List.take_zero, List.sum_append, List.sum_cons, List.sum_nil,
              Nat.add_zero]
            omega
          · dsimp [W]
            rw [← List.append_assoc, whiteCount_append]
            omega
        simp only [hall, ite_true, renew_one, le_rfl]
      next => exact (renew_unit _ _ (fun _ ↦ by split <;> norm_num)).1
    _ = renewalMean (3*h+1) (fun l ↦ @ite ℝ (∃ i ∈ Finset.range (3*h), E i l)
        (Classical.propDecidable _) 1 0) :=
      renewal_disjoint (3*h+1) (Finset.range (3*h)) E uniq
    _ ≤ _ := by
      apply renewal_mono_unit
      · intro l; split <;> norm_num
      · intro l
        by_cases hw : W l
        · change _ ≤ if W l then 1 else 0
          simp only [hw, ite_true]
          split <;> norm_num
        · have hn : ¬∃ i ∈ Finset.range (3*h), E i l := by
            rintro ⟨i, _, he⟩; exact hw he.2.2
          change _ ≤ if W l then 1 else 0
          simp only [hn, hw, ite_false, le_rfl]
      · intro l; split <;> norm_num

/-- The white-visit estimate in the pair clock. The threshold and constant
may depend on the exponent and are uniform in the conductor and primitive character. -/
def WhiteVisitEstimate (A : ℕ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ ξ : ZMod (3^(2*m)), IsUnit ξ →
    renewalMean m (fun ss ↦ Real.exp (-2 * (ε^2 * (whiteCount (2*m) ξ ε 0 0 ss : ℝ)))) *
      (m : ℝ)^A ≤ C

abbrev syrMass (k : ℕ) (x : ZMod (3^k)) : ℂ := (syrLaw k x : ℂ)

/-- For each requested exponent a single sufficiently strong window contraction
gives the global polynomial moment bound. -/
theorem whiteVisitEstimate_of_blocks (A : ℕ) {ε : ℝ} (hε : 0 < ε)
    (blocks : TenthBlockBound ε ((10:ℝ)^A)⁻¹) : WhiteVisitEstimate A := by
  obtain ⟨C, hc, h⟩ := whiteLaplace_power_of_blocks A blocks
  refine ⟨ε, C, hε, hc, fun m _ ξ hξ => ?_⟩
  simpa only [whiteLaplace, mul_assoc] using h m ξ hξ m 0 0 (Nat.zero_add m)

/-- Even levels at pair time `m` imply all levels, including the base conductor.
The factor three in the constant accounts for `2*m+1 ≤ 3*m` at `m ≥ 1`. -/
theorem primitive_fourier_of_white_rpow (A : ℝ) (hA : 0 ≤ A) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ z : ZMod (3^(2*m)), IsUnit z →
      whiteLaplace z ε m 0 0 * (m:ℝ)^A ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ K * (k : ℝ)^(-A) := by
  let K := max 1 (C * 3^A)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro k hk ξ hξ
  rw [Real.rpow_neg (Nat.cast_nonneg _) _, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0 : ℝ) < k) _)]
  by_cases hk1 : k = 1
  · subst k
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    apply (primitive_fourier_sqrt_third hk ξ hξ).trans
    exact (Real.sqrt_le_one.mpr (by norm_num)).trans (le_max_left ..)
  let m := k / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have he (z : ZMod (3^(2*m))) (hz : IsUnit z) :
      ‖fourierCoeff (3^(2*m)) (syrMass (2*m)) z‖ ≤ C / (m : ℝ)^A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hmpos A)).mpr
    have cmp : ‖fourierCoeff _ (syrMass _) z‖ ≤ whiteLaplace z ε m 0 0 := by
      simpa only [whiteLaplace, mul_assoc] using fourier_syrLaw_white_count m z hε.le
    exact (mul_le_mul_of_nonneg_right cmp (Real.rpow_nonneg hmpos.le A)).trans (h m hm z hz)
  have hpar : k = 2*m ∨ k = 2*m+1 := by dsimp [m]; omega
  have hkbound : ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ C / (m : ℝ)^A := by
    rcases hpar with h₀ | h₁
    · revert ξ
      rw [h₀]
      exact he
    · revert ξ
      rw [h₁]
      exact primitive_fourier_bound_step _ he
  have hkm : (k : ℝ) ≤ 3*m := by exact_mod_cast (show k ≤ 3*m by omega)
  calc
    _ ≤ (C / (m : ℝ)^A) * (3*m)^A :=
      mul_le_mul hkbound (Real.rpow_le_rpow (Nat.cast_nonneg _) hkm hA) (by positivity)
        (by positivity)
    _ = C * 3^A := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hmpos.le]; field_simp
    _ ≤ K := le_max_right ..

theorem tao_prop_1_17_of_white_visits (A : ℕ) (hw : WhiteVisitEstimate A) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ K * (k : ℝ)^(-(A : ℝ)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := hw
  apply primitive_fourier_of_white_rpow (A : ℝ) (Nat.cast_nonneg _) hε hC
  simpa only [whiteLaplace, Real.rpow_natCast, mul_assoc] using h

/-- A fixed strict contraction gives the explicit exponent `log₁₀(1/q)`. -/
theorem primitive_fourier_of_block_contraction {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hq' : q < 1) (blocks : TenthBlockBound ε q) :
    0 < Real.logb 10 q⁻¹ ∧ ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ ξ : ZMod (3^k), IsUnit ξ →
        ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ K * (k : ℝ)^(-Real.logb 10 q⁻¹) := by
  have a : 0 < Real.logb 10 q⁻¹ := Real.logb_pos (by norm_num) ((one_lt_inv₀ hq).mpr hq')
  have he : (10:ℝ) ^ Real.logb 10 q⁻¹ = q⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C, hc, bound⟩ := whiteLaplace_rpow_of_blocks _ a.le (ε := ε)
    (by simpa only [he, inv_inv] using blocks)
  exact ⟨a, primitive_fourier_of_white_rpow _ a.le hε hc
    (fun m _ ξ hξ => bound m ξ hξ m 0 0 (Nat.zero_add m))⟩

private theorem unit_iff_three_not_dvd (k : ℕ) (ξ : ZMod (3^(k+1))) :
    IsUnit ξ ↔ ¬3 ∣ ξ.val := by
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := ξ.val) Nat.prime_three (Nat.succ_pos k))

/-- Difference between a law and its average on the three lifts of each residue. -/
def lastDigitError (k : ℕ) (μ : ZMod (3^(k+1)) → ℂ) (x : ZMod (3^(k+1))) : ℂ :=
  μ x - zmodConv _ μ (cyclicUniform _ (3^k)) x

/-- Plancherel isolates exactly the top conductor, with counting measure on both sides. -/
theorem last_digit_energy (k : ℕ) (μ : ZMod (3^(k+1)) → ℂ) :
    (3 : ℝ)^(k+1) * ∑ x, ‖lastDigitError k μ x‖^2 =
      ∑ ξ : ZMod (3^(k+1)) with ¬3 ∣ ξ.val, ‖fourierCoeff _ μ ξ‖^2 := by
  have hδ (ξ : ZMod (3^(k+1))) :
      fourierCoeff _ (lastDigitError k μ) ξ = if 3 ∣ ξ.val then 0 else fourierCoeff _ μ ξ := by
    have he : fourierCoeff _ (lastDigitError k μ) ξ = fourierCoeff _ μ ξ -
        fourierCoeff _ (zmodConv _ μ (cyclicUniform _ (3^k))) ξ := by
      simp only [lastDigitError, fourierCoeff, sub_mul, Finset.sum_sub_distrib]
    rw [he, fourier_conv, fourier_cyclicUniform_three _ _ (Nat.le_succ k)]
    rw [show k + 1 - k = 1 by omega, pow_one]
    split_ifs <;> simp_all
  have hp := (plancherel_zmod _ (lastDigitError k μ)).symm
  push_cast at hp
  rw [hp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hδ]; split_ifs <;> simp_all

private theorem primitive_count (k : ℕ) :
    (Finset.univ.filter (fun ξ : ZMod (3^(k+1)) ↦ ¬3 ∣ ξ.val)).card = 3^k * 2 := by
  classical
  let e : (ZMod (3^(k+1)))ˣ ≃ {ξ : ZMod (3^(k+1)) // ¬3 ∣ ξ.val} :=
    { toFun := fun u ↦ ⟨u, (unit_iff_three_not_dvd k _).mp u.isUnit⟩
      invFun := fun z ↦ ((unit_iff_three_not_dvd k _).mpr z.2).unit
      left_inv := fun u ↦ Units.ext (IsUnit.unit_spec ((unit_iff_three_not_dvd k _).mpr
        ((unit_iff_three_not_dvd k _).mp u.isUnit)))
      right_inv := fun z ↦ Subtype.ext (IsUnit.unit_spec ((unit_iff_three_not_dvd k _).mpr z.2)) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_three]

/-- With unweighted counting ℓ² the primitive coefficient cap gives a scale-free
factor 2/3 in squared error. Converting to TV costs a square root of the modulus. -/
theorem syr_last_digit_bounds (k : ℕ) {D : ℝ}
    (h : ∀ ξ : ZMod (3^(k+1)), IsUnit ξ → ‖fourierCoeff _ (syrMass (k+1)) ξ‖ ≤ D) :
    (∑ x, ‖lastDigitError k (syrMass (k+1)) x‖^2) ≤ (2/3 : ℝ)*D^2 ∧
    (∑ x, ‖lastDigitError k (syrMass (k+1)) x‖) / 2 ≤
      Real.sqrt ((3:ℝ)^k * 2 * D^2) / 2 := by
  let F := Finset.univ.filter (fun ξ : ZMod (3^(k+1)) ↦ ¬3 ∣ ξ.val)
  have bound : (∑ ξ ∈ F, ‖fourierCoeff _ (syrMass (k+1)) ξ‖^2) ≤ (3:ℝ)^k*2*D^2 := by
    calc
      _ ≤ ∑ _ξ ∈ F, D^2 := Finset.sum_le_sum fun ξ hξ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (h _ ((unit_iff_three_not_dvd k _).mpr (Finset.mem_filter.mp hξ).2)) _
      _ = _ := by simp [F, primitive_count, nsmul_eq_mul]
  constructor
  · rw [← last_digit_energy] at bound
    have hpos : (0 : ℝ) < 3^k := by positivity
    apply le_of_mul_le_mul_left (a := (3:ℝ)^(k+1)) _ (by positivity)
    calc
      _ ≤ _ := bound
      _ = _ := by rw [pow_succ]; ring
  · have ht := tv_fiber_smoothing_of_fourier (k+1) k (Nat.le_succ k) (syrMass (k+1))
    simp only [Nat.add_sub_cancel_left, pow_one] at ht
    exact div_le_div_of_nonneg_right (ht.trans (Real.sqrt_le_sqrt bound)) (by norm_num)

/-- Smoothing after adding an independent component. Plancherel replaces the number
of primitive characters by the collision energy of the added law. -/
theorem convolution_last_digit_tv (k : ℕ) (ν : ZMod (3^(k+1)) → ℂ) {D : ℝ}
    (h : ∀ ξ : ZMod (3^(k+1)), IsUnit ξ → ‖fourierCoeff _ (syrMass (k+1)) ξ‖ ≤ D) :
    (∑ x, ‖lastDigitError k (zmodConv _ (syrMass (k+1)) ν) x‖) / 2 ≤
      Real.sqrt (D^2 * ((3:ℝ)^(k+1) * ∑ x, ‖ν x‖^2)) / 2 := by
  let F := Finset.univ.filter (fun ξ : ZMod (3^(k+1)) ↦ ¬3 ∣ ξ.val)
  have ht := tv_fiber_smoothing_of_fourier (k+1) k (Nat.le_succ k)
    (zmodConv _ (syrMass (k+1)) ν)
  simp only [Nat.add_sub_cancel_left, pow_one] at ht
  apply div_le_div_of_nonneg_right (ht.trans (Real.sqrt_le_sqrt ?_)) (by norm_num)
  calc
    _ ≤ ∑ ξ ∈ F, D^2 * ‖fourierCoeff _ ν ξ‖^2 := by
      refine Finset.sum_le_sum fun ξ hξ ↦ ?_
      rw [fourier_conv, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h _ ((unit_iff_three_not_dvd k _).mpr
          (Finset.mem_filter.mp hξ).2)) _) (sq_nonneg _)
    _ ≤ ∑ ξ, D^2 * ‖fourierCoeff _ ν ξ‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by rw [← Finset.mul_sum, plancherel_zmod]; push_cast; rfl

/-- Reduction from positive conductor to the bottom ternary digit. -/
def bottomDigit (k : ℕ) : ZMod (3^(k+1)) →+* ZMod 3 :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left _ _) _

def digitMass {α : Type*} [Fintype α] (π : α → ZMod 3) (μ : α → ℝ) (r : ZMod 3) : ℝ :=
  ∑ x with π x = r, μ x

theorem syr_bottom_digit (k : ℕ) (r : ZMod 3) :
    digitMass (bottomDigit k) (syrLaw (k+1)) r = syrLaw 1 r := by
  have test (k : ℕ) (f : ZMod 3 → ℚ) : (∑ x, syrLawQ (k+1) x * f (bottomDigit k x)) =
      ∑ x, syrLawQ 1 x * f x := by
    induction k with
    | zero =>
      apply Finset.sum_congr rfl
      intro x _
      have hx : bottomDigit 0 x = x := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        exact ZMod.natCast_zmod_val x
      rw [hx]
    | succ k ih =>
      have hc (x : ZMod (3^(k+2))) :
          bottomDigit (k+1) x = bottomDigit k (syrProj (k+1) x) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
      simp_rw [hc]
      exact (syrLawQ_proj_test (k+1) (fun x ↦ f (bottomDigit k x))).trans ih
  have hr := test k (fun y ↦ if y = r then 1 else 0)
  simp [mul_ite, ← Finset.sum_filter] at hr
  unfold digitMass syrLaw
  exact_mod_cast hr

private theorem bottom_fiber_card (k : ℕ) (r : ZMod 3) :
    (Finset.univ.filter (fun x ↦ bottomDigit k x = r)).card = 3^k := by
  have sur : Function.Surjective (bottomDigit k) := ZMod.castHom_surjective _
  have allEq (z : ZMod 3) := AddMonoidHom.card_fiber_eq_of_mem_range
    (bottomDigit k).toAddMonoidHom (sur z) (sur r)
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (3^(k+1)))))
    (t := Finset.univ) (f := bottomDigit k) (fun _ _ ↦ Finset.mem_univ _)
  change ∀ z : ZMod 3, (Finset.univ.filter (fun x ↦ bottomDigit k x = z)).card =
    (Finset.univ.filter (fun x ↦ bottomDigit k x = r)).card at allEq
  simp only [allEq, Finset.card_univ, ZMod.card, Finset.sum_const, nsmul_eq_mul, pow_succ] at h
  omega

private theorem digit_l1_contraction {α : Type*} [Fintype α] (π : α → ZMod 3) (μ ν : α → ℝ) :
    ∑ r, |digitMass π μ r - digitMass π ν r| ≤ ∑ x, |μ x - ν x| := by
  calc
    _ ≤ ∑ r : ZMod 3, ∑ x with π x = r, |μ x - ν x| := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [digitMass, digitMass, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise _ _ _

/-- Additive Haar and the uniform law on units both have a persistent bottom-digit
TV discrepancy. The two bounds hold at every positive conductor. -/
theorem syr_haar_tv_floors (k : ℕ) :
    (1/3 : ℝ) ≤ (∑ x, |syrLaw (k+1) x - (3^(k+1) : ℝ)⁻¹|)/2 ∧
    (1/6 : ℝ) ≤ (∑ x, |syrLaw (k+1) x -
      (if bottomDigit k x = 0 then 0 else (2 * 3^k : ℝ)⁻¹)|)/2 := by
  let μ := syrLaw (k+1)
  let π := bottomDigit k
  have reduced (f : ZMod 3 → ℝ) (r : ZMod 3) :
      digitMass π (fun x ↦ f (π x)) r = 3^k * f r := by
    unfold digitMass
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x ↦ π x = r), f r :=
        Finset.sum_congr rfl fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2
      _ = _ := by simp [π, bottom_fiber_card, nsmul_eq_mul]
  have lower (f : ZMod 3 → ℝ) :
      (∑ r : ZMod 3, |syrLaw 1 r - 3^k * f r|) ≤ ∑ x, |μ x - f (π x)| := by
    simpa only [reduced, μ, π, syr_bottom_digit] using
      digit_l1_contraction π μ (fun x ↦ f (π x))
  have p : (3 : ℝ)^k ≠ 0 := by positivity
  have ha := lower (fun _ ↦ (3^(k+1) : ℝ)⁻¹)
  have hu := lower (fun z ↦ if z = 0 then 0 else (2*3^k : ℝ)⁻¹)
  have ha' : (3 : ℝ)^k * (3^(k+1) : ℝ)⁻¹ = 1/3 := by rw [pow_succ]; field_simp
  have hu' : (3 : ℝ)^k * (2*3^k : ℝ)⁻¹ = 1/2 := by field_simp
  rw [ha'] at ha
  simp only [mul_ite, mul_zero, hu'] at hu
  have hsum (f : ZMod 3 → ℝ) : ∑ r, f r = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  rw [hsum] at ha hu
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    convert ha using 1
    norm_num [syrLaw_mod_three]
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    convert hu using 1
    norm_num [syrLaw_mod_three, show (2:ZMod 3) ≠ 0 by decide]

private theorem white_count_antitone {k : ℕ} (ξ : ZMod (3^k)) {ε δ : ℝ} (h : ε ≤ δ)
    (j B : ℕ) (l : List ℕ) : whiteCount k ξ δ j B l ≤ whiteCount k ξ ε j B l := by
  induction l generalizing j B with
  | nil => rfl
  | cons s l ih =>
    simp only [whiteCount]
    refine Nat.add_le_add ?_ (ih _ _)
    split_ifs with hd he he
    · rfl
    · exact False.elim (he ⟨hd.1, lt_of_le_of_lt h hd.2⟩)
    · decide
    · rfl

private theorem renewal_const_real (m : ℕ) (x : ℝ) : renewalMean m (fun _ ↦ x) = x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [renewalMean, ih, tsum_mul_right, renewalWeight_hasSum.tsum_eq, one_mul]

private theorem white_mass_extend {k : ℕ} (ξ : ZMod (3^k)) {ε δ : ℝ} (hed : ε ≤ δ)
    {n a : ℕ} (hna : n ≤ a) (j B : ℕ) :
    renewalMean n (fun l ↦ if 0 < whiteCount k ξ δ j B l then 1 else 0) ≤
    renewalMean a (fun l ↦ if 0 < whiteCount k ξ ε j B l then 1 else 0) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hna
  rw [renewalMean_append]
  apply renewal_mono_unit
  · intro l; split <;> norm_num
  · intro l
    rw [← renewal_const_real b (if 0 < whiteCount k ξ δ j B l then 1 else 0)]
    refine renewal_mono_unit _ _ _ (fun _ ↦ by split <;> norm_num) ?_
      (fun _ ↦ by split <;> norm_num)
    intro u
    rw [whiteCount_append]
    have hh := white_count_antitone ξ hed j B l
    split_ifs <;> norm_num
    omega
  · exact fun _ ↦ (renew_unit _ _ fun _ ↦ by split <;> norm_num).2

private theorem exit_fits_prefix {r s : ℕ} (hr : 1000 ≤ r)
    (hs : (2:ℝ)^s ≤ 9^r) :
    3*((s+10)/11)+1 ≤ r-(r+9)/10 := by
  have hf : (2:ℝ)^(5*s) ≤ 2^(16*r) := calc
    _ = ((2:ℝ)^s)^5 := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((9:ℝ)^r)^5 := pow_le_pow_left₀ (by positivity) hs _
    _ = ((9:ℝ)^5)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((2:ℝ)^16)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := (pow_mul ..).symm
  have hh := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hf
  omega

/-! ## White visits at shallow starts and after long crossings -/

theorem whiteHitMass_antitone {k : ℕ} (ξ : ZMod (3^k)) {ε δ : ℝ} (h : ε ≤ δ) (m j B : ℕ) :
    whiteHitMass ξ δ m j B ≤ whiteHitMass ξ ε m j B :=
  white_mass_extend ξ h (n := m) le_rfl j B

theorem whiteHitMass_laplace {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (m j B : ℕ) :
    whiteLaplace ξ ε m j B + (1 - Real.exp (-2*ε^2)) * whiteHitMass ξ ε m j B ≤ 1 := by
  let attenuation := Real.exp (-2*ε^2)
  let w (u : List ℕ) := whiteCount k ξ ε j B u
  let f (u : List ℕ) := Real.exp (-2*ε^2*(w u : ℝ))
  let I (u : List ℕ) : ℝ := if 0 < w u then 1 else 0
  let g (u : List ℕ) := (1-attenuation)*I u
  have rate : -2*ε^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hl : 0 ≤ attenuation ∧ attenuation ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr rate⟩
  have hf (u : List ℕ) : 0 ≤ f u ∧ f u ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg rate (Nat.cast_nonneg _))⟩
  have hg (u : List ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by
    by_cases hp : 0 < w u
    · simp only [g, I, hp, ite_true, mul_one]
      exact ⟨sub_nonneg.mpr hl.2, by linarith [hl.1]⟩
    · simp [g, I, hp]
  have hsum (u : List ℕ) : 0 ≤ f u + g u ∧ f u + g u ≤ 1 := by
    refine ⟨add_nonneg (hf _).1 (hg _).1, ?_⟩
    by_cases hp : 0 < w u
    · have hs : f u ≤ attenuation := Real.exp_le_exp.mpr (calc
        -2*ε^2*(w u : ℝ) ≤ -2*ε^2*(1:ℝ) := mul_le_mul_of_nonpos_left (by exact_mod_cast hp) rate
        _ = _ := mul_one _)
      simp only [g, I, hp, ite_true, mul_one]; linarith
    · simpa only [g, I, hp, ite_false, mul_zero, add_zero] using (hf u).2
  have hh := (renew_unit m (fun u => f u + g u) hsum).2
  rw [renew_add_unit m f g hf hg] at hh
  change renewalMean m f + (1-attenuation) * renewalMean m I ≤ 1
  rwa [← renew_scale m (1-attenuation) I]

private theorem replicate_mass_le (N : ℕ) (f : List ℕ → ℝ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    (1/4:ℝ)^N * f (List.replicate N 1) ≤ renewalMean N f := by
  induction N generalizing f with
  | zero => simp [renewalMean]
  | succ N ih =>
    have hu (s : ℕ) := renew_unit N (fun u => f (s::u)) (fun u => hf (s::u))
    have hs := (weighted_summable hu).le_tsum 1 (fun s _ => mul_nonneg (pairWeight_nonneg s) (hu s).1)
    have hh := mul_le_mul_of_nonneg_left (ih _ (fun u => hf (1::u))) (pairWeight_nonneg 1)
    rw [show renewalWeight 1 = 1/4 by norm_num [renewalWeight]] at hs hh
    rw [renewalMean]
    simpa only [List.replicate_succ, pow_succ', mul_assoc] using hh.trans hs

private theorem white_mass_of_forced_marks {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) {N a j B : ℕ}
    (ha : N ≤ a) (hit : 0 < whiteCount k ξ ε j B (List.replicate N 1)) :
    (1/4:ℝ)^N ≤ whiteHitMass ξ ε a j B := by
  let f (u : List ℕ) := renewalMean (a-N) (fun v =>
    if 0 < whiteCount k ξ ε j B (u++v) then 1 else 0)
  have hf (u : List ℕ) : 0 ≤ f u ∧ f u ≤ 1 := renew_unit _ _ (fun _ => by split <;> norm_num)
  have cert (v : List ℕ) : 0 < whiteCount k ξ ε j B (List.replicate N 1 ++ v) := by
    rw [whiteCount_append]; omega
  have one : f (List.replicate N 1) = 1 := by simp only [f, cert, ite_true, renew_one]
  have H := replicate_mass_le N f hf
  rw [one, mul_one] at H
  change _ ≤ renewalMean a _
  conv_rhs => rw [← Nat.add_sub_of_le ha, renewalMean_append]
  exact H

/-- If the incoming phase is white at the stronger threshold, a first mark
scores immediately at the original threshold. -/
theorem white_origin_mass {k j B a : ℕ} (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : 8*ε < 1/2) (hp : 8*ε < phaseDistance (renewalFrequency k j B ξ)) (ha : 1 ≤ a) :
    1/4 ≤ whiteHitMass ξ ε a j B := by
  have hit : ε < phaseDistance (renewalFrequency k j (B+3) ξ) := by
    by_contra! hn
    have hsize : ((9:ℝ)^0 * 2^3) * phaseDistance (renewalFrequency k j (B+3) ξ) < 1/2 := by
      norm_num
      linarith
    have heq := triangle_phase_exact k j B 0 3 ξ hsize
    norm_num at heq
    linarith
  simpa using white_mass_of_forced_marks ξ ε ha (by simp [whiteCount, hit])

private theorem zero_white_on_forced_marks {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (N j B : ℕ)
    (hz : whiteCount k ξ ε j B (List.replicate N 1) = 0) (i : ℕ) (hi : i < N) :
    phaseDistance (renewalFrequency k (j+i) (B+3*(i+1)) ξ) ≤ ε := by
  induction N generalizing i j B with
  | zero => omega
  | succ N ih =>
    rw [List.replicate_succ, whiteCount] at hz
    cases i with
    | zero =>
      simp only [Nat.add_zero, zero_add, Nat.mul_one]
      by_contra! h
      simp [h] at hz
    | succ i =>
      have tail : whiteCount k ξ ε (j+1) (B+3) (List.replicate N 1) = 0 :=
        (Nat.add_eq_zero_iff.mp hz).2
      rw [show j+(i+1) = (j+1)+i by omega,
        show B+3*(i+1+1) = B+3+3*(i+1) by omega]
      exact ih _ _ tail i (by omega)

/-- A shallow black triangle cannot contain an entire sufficiently long run of
marks. Successive black sites on this run have the same triangle label. -/
theorem shallow_triangle_white_mass {k j B s N a : ℕ} (ξ : ZMod (3^k)) {ε δ : ℝ}
    (hed : ε ≤ δ) (hδ : 17*δ < 1) {L : ℤ} (hnz : L ≠ 0) (h : InPhaseTriangle ξ δ L j B)
    (ht : triangleTop L = B+s) (hs : s < 3*N) (hk : 2*(j+N) ≤ k) (ha : N ≤ a) :
    (1/4:ℝ)^N ≤ whiteHitMass ξ ε a j B := by
  apply white_mass_of_forced_marks ξ ε ha
  by_contra! hz
  have dry := zero_white_on_forced_marks ξ ε N j B (by omega)
  have half : δ < 1/2 := by linarith
  have persists (i : ℕ) (hi : i < N) : InPhaseTriangle ξ δ L (j+i) (B+3*(i+1)) := by
    induction i with
    | zero =>
      obtain ⟨M, hm, _⟩ := (black_iff_unique_triangle k _ _ (by omega : 2*(j+0) ≤ k) ξ half).mp
        ((dry 0 hi).trans hed)
      have same : L = M := triangle_separation_ne k j B 0 3 ξ half
        (by norm_num; linarith) (by omega) h (by simpa using hm)
      simpa only [same] using hm
    | succ i ih =>
      obtain ⟨M, hm, _⟩ := (black_iff_unique_triangle k _ _ (by omega : 2*(j+(i+1)) ≤ k) ξ half).mp
        ((dry (i+1) hi).trans hed)
      have next : InPhaseTriangle ξ δ M ((j+i)+1) ((B+3*(i+1))+3) := by
        convert hm using 1
      have same : L = M := triangle_separation_ne k (j+i) (B+3*(i+1)) 1 3 ξ half
        (by norm_num; linarith) (by omega) (ih (by omega)) next
      simpa only [same] using hm
  have last := ((phase_triangle_shape ξ δ L hnz _ _).mp (persists (N-1) (by omega))).1
  omega

private theorem stopped_pay (V : ℕ → ℕ → ℕ → ℝ)
    (hV : ∀ n j B, 0 ≤ V n j B ∧ V n j B ≤ 1)
    (step : ∀ n j B, V (n+1) j B ≤ ∑' u, renewalWeight u * V n (j+1) (B+(u+2)))
    (s P : ℕ) (gain : ℕ → ℕ → ℕ → ℝ)
    (unit : ∀ r i b, 0 ≤ gain r i b ∧ gain r i b ≤ 1)
    (stop : ∀ r i b, s < b → V (r+P) (i+1) b + gain r i b ≤ 1)
    (T j B : ℕ) :
    V (T+P) j B + markedPassageMean s gain T j B ≤ 1 := by
  induction T generalizing j B with
  | zero => simpa [markedPassageMean] using (hV P j B).2
  | succ T ih =>
    let f (u : ℕ) := V (T+P) (j+1) (B+(u+2))
    let g (u : ℕ) := if u=1 ∧ s<B+3 then gain T j (B+3)
      else markedPassageMean s gain T (j+1) (B+(u+2))
    have hf (u : ℕ) : 0 ≤ f u ∧ f u ≤ 1 := hV ..
    have hg (u : ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by
      dsimp only [g]; split; exact unit T j (B+3); exact markedPassage_unit _ _ unit ..
    have hsum (u : ℕ) : f u + g u ≤ 1 := by
      dsimp only [g, f]
      split
      next he => obtain ⟨rfl, hs⟩ := he; exact stop T j (B+3) hs
      next => exact ih _ _
    rw [Nat.succ_add, markedPassageMean]
    apply (add_le_add_left (step (T+P) j B) _).trans
    change (∑' u, renewalWeight u * f u) + (∑' u, renewalWeight u * g u) ≤ _
    rw [← (weighted_summable hf).tsum_add (weighted_summable hg)]
    simp_rw [← mul_add]
    exact (weighted_unit (fun u ↦ ⟨add_nonneg (hf u).1 (hg u).1, hsum u⟩)).2

/-- Ignore all counting before the first marked passage strictly above s,
and keep only a fixed window of P subsequent pairs. A missed passage pays one. -/
theorem whiteLaplace_stopped_window {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (T P j B s : ℕ) :
    whiteLaplace ξ ε (T+P) j B ≤
      (1-markedPassageMean s (fun _ _ _ ↦ 1) T j B) +
      markedPassageMean s (fun _ i b ↦ whiteLaplace ξ ε P (i+1) b) T j B := by
  let f (_ i b : ℕ) := whiteLaplace ξ ε P (i+1) b
  have hf (r i b) : 0 ≤ f r i b ∧ f r i b ≤ 1 := whiteLaplace_unit ..
  have hg (r i b) : 0 ≤ 1-f r i b ∧ 1-f r i b ≤ 1 := by
    constructor <;> linarith [(hf r i b).1, (hf r i b).2]
  have H := markedPassage_add_unit s f (fun r i b ↦ 1-f r i b) hf hg T j B
  simp only [add_sub_cancel] at H
  have step (n i b : ℕ) : whiteLaplace ξ ε (n+1) i b ≤
      ∑' u, renewalWeight u * whiteLaplace ξ ε n (i+1) (b+(u+2)) := by
    rw [whiteLaplace_step]
    let guard (u : ℕ) := if u=1 then whiteVisitFactor ξ ε i (b+3) else 1
    have unit (u : ℕ) : 0 ≤ guard u ∧ guard u ≤ 1 := by
      dsimp [guard]; split; exact whiteFactor_unit ..; norm_num
    have wt (u : ℕ) := whiteLaplace_unit ξ ε n (i+1) (b+(u+2))
    apply (weighted_summable (fun u ↦ ⟨mul_nonneg (unit u).1 (wt u).1,
      (mul_le_of_le_one_left (wt u).1 (unit u).2).trans (wt u).2⟩)).tsum_le_tsum _
      (weighted_summable wt)
    intro u; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (wt u).1 (unit u).2) (pairWeight_nonneg u)
  have J := stopped_pay (whiteLaplace ξ ε) (whiteLaplace_unit ξ ε) step s P
    (fun r i b ↦ 1-f r i b) hg (fun r i b _ ↦ by
      have hlong := whiteLaplace_block_le ξ ε P r (i+1) b
        (D := 1) (fun t ↦ (whiteLaplace_unit ξ ε r _ t).2)
      rw [Nat.add_comm P r, mul_one] at hlong
      dsimp only [f]; linarith) T j B
  change whiteLaplace ξ ε (T+P) j B +
    markedPassageMean s (fun r i b ↦ 1-f r i b) T j B ≤ 1 at J
  change _ ≤ (1-markedPassageMean s (fun _ _ _ ↦ 1) T j B) + markedPassageMean s f T j B
  linarith

private theorem firstMark_probability (H j B : ℕ) :
    1 - firstMarkMean (fun _ _ _ ↦ 1) H j B = (3/4:ℝ)^H := by
  have h := whiteLaplace_first_mark (k := 0) 0 0 H j B
  simp [whiteLaplace, whiteVisitFactor, renew_one] at h
  linarith

/-- Passage timeout by T+H requires either a late raw crossing at pair T, or
an interval of H further pairs without marks. -/
theorem markedPassage_timeout (T H j B s : ℕ) :
    1 - markedPassageMean s (fun _ _ _ ↦ 1) (T+H) j B ≤
      renewalMean T (fun l ↦ if B+2*T+l.sum ≤ s then 1 else 0) + (3/4:ℝ)^H := by
  induction T generalizing j B with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, renewalMean, List.sum_nil]
    by_cases he : B ≤ s
    · simp only [he, ite_true]
      linarith [(markedPassage_unit s (fun _ _ _ ↦ 1) (by intros; norm_num) H j B).1,
        show (0:ℝ) ≤ (3/4)^H by positivity]
    · rw [markedPassage_above (by omega : s ≤ B), firstMark_probability]
      simp [he]
  | succ T ih =>
    let g (u : ℕ) := if u=1 ∧ s<B+3 then (1:ℝ)
      else markedPassageMean s (fun _ _ _ ↦ 1) (T+H) (j+1) (B+(u+2))
    let late (u : ℕ) := renewalMean T (fun l ↦ if B+(u+2)+2*T+l.sum ≤ s then (1:ℝ) else 0)
    have hg (u : ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by
      dsimp only [g]; split; norm_num
      exact markedPassage_unit s _ (by intros; norm_num) ..
    have hl (u : ℕ) : 0 ≤ late u ∧ late u ≤ 1 := renew_unit T _ (fun _ ↦ by split <;> norm_num)
    have Hs := (weighted_summable hg).hasSum.add (weighted_summable hl).hasSum
    have K := (renewalWeight_hasSum.mul_right (1-(3/4:ℝ)^H))
    have le : (1:ℝ) - (3/4)^H ≤ (∑' u, renewalWeight u * g u) + (∑' u, renewalWeight u * late u) := by
      calc
        _ = ∑' u, renewalWeight u * (1-(3/4:ℝ)^H) := by rw [K.tsum_eq, one_mul]
        _ ≤ ∑' u, (renewalWeight u*g u + renewalWeight u*late u) := by
          apply K.summable.tsum_le_tsum _ Hs.summable
          intro u
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg u)
          dsimp only [g]
          split
          · linarith [(hl u).1, show (0:ℝ) ≤ (3/4)^H by positivity]
          · have h := ih (j+1) (B+(u+2))
            change 1-_ ≤ late u + _ at h
            linarith
        _ = _ := Hs.tsum_eq
    rw [Nat.succ_add, markedPassageMean, renewalMean]
    have he (u : ℕ) (l : List ℕ) : B+2*(T+1)+(u::l).sum = B+(u+2)+2*T+l.sum := by
      simp only [List.sum_cons]; omega
    simp only [he]
    change 1-(∑' u, renewalWeight u*g u) ≤ (∑' u, renewalWeight u*late u) + _
    linarith

/-- Count total-three pairs by their post-pair physical height, in (lo,hi]. -/
def slabMarks (lo hi : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | b, u::l => (if u=1 ∧ lo<b+3 ∧ b+3≤hi then 1 else 0) +
    slabMarks lo hi (b+(u+2)) l

private theorem slabMarks_append_le (lo hi b : ℕ) (l w : List ℕ) :
    slabMarks lo hi b l ≤ slabMarks lo hi b (l++w) := by
  induction l generalizing b with
  | nil => simp [slabMarks]
  | cons u l ih => simpa only [List.cons_append, slabMarks, Nat.add_le_add_iff_left] using ih (b+(u+2))

private theorem slabMarks_count (lo hi b : ℕ) (l : List ℕ) (hlo : lo ≤ b)
    (hhi : b+2*l.length+l.sum ≤ hi) : slabMarks lo hi b l = l.count 1 := by
  induction l generalizing b with
  | nil => simp [slabMarks]
  | cons u l ih =>
    simp only [List.length_cons, List.sum_cons] at hhi
    have hb : lo ≤ b+(u+2) := by omega
    have he : b+(u+2)+2*l.length+l.sum ≤ hi := by omega
    by_cases h : u=1
    · subst u
      simp [slabMarks, ih _ hb he, show lo<b+3 by omega, show b+3≤hi by omega, Nat.add_comm]
    · simp [slabMarks, h, ih _ hb he]

private def rareSlab (lo hi L n B : ℕ) :=
  renewalMean n (fun l ↦ if slabMarks lo hi B l ≤ L then 1 else 0)

private theorem rareSlab_unit (lo hi L n B : ℕ) :
    0 ≤ rareSlab lo hi L n B ∧ rareSlab lo hi L n B ≤ 1 :=
  renew_unit n _ (fun _ ↦ by split <;> norm_num)

private theorem rareSlab_step (lo hi L n B : ℕ) :
    rareSlab lo hi L (n+1) B ≤ ∑' u, renewalWeight u * rareSlab lo hi L n (B+(u+2)) := by
  rw [rareSlab, renewalMean]
  have h (u : ℕ) := renew_unit n (fun l ↦ if slabMarks lo hi B (u::l) ≤ L then 1 else 0)
    (fun _ ↦ by split <;> norm_num)
  apply (weighted_summable h).tsum_le_tsum _ (weighted_summable (fun u ↦ rareSlab_unit ..))
  intro u
  apply mul_le_mul_of_nonneg_left _ (pairWeight_nonneg u)
  apply renewal_mono_unit
  · intro l; split <;> norm_num
  · intro l
    by_cases he : slabMarks lo hi B (u::l) ≤ L
    · have hle : slabMarks lo hi (B+(u+2)) l ≤ L := by simp only [slabMarks] at he; omega
      simp [he, hle]
    · simp only [he, ite_false]; split <;> norm_num
  · intro l; split <;> norm_num

private theorem rareSlab_extend (lo hi L P r B : ℕ) :
    rareSlab lo hi L (r+P) B ≤ rareSlab lo hi L P B := by
  rw [rareSlab, Nat.add_comm r P, renewalMean_append]
  apply renewal_mono_unit
  · intro u; exact (renew_unit r _ (fun _ ↦ by split <;> norm_num)).1
  · intro u
    by_cases h : slabMarks lo hi B u ≤ L
    · simpa only [h, ite_true] using (renew_unit r
        (fun w ↦ if slabMarks lo hi B (u++w) ≤ L then 1 else 0) (fun _ ↦ by split <;> norm_num)).2
    · have hn (w : List ℕ) : ¬slabMarks lo hi B (u++w) ≤ L := fun he ↦
        h ((slabMarks_append_le lo hi B u w).trans he)
      simp only [h, hn, ite_false, zeroRenewal, le_rfl]
  · intro u; split <;> norm_num

private theorem pairTotal_upper_raw (m b R : ℕ) (z : ℝ) (hz : 1 ≤ z) (h₂ : z < 2) :
    renewalMean m (fun l ↦ if R < b+(l.sum+2*m) then 1 else 0) ≤
      z^b*(z/(2-z))^(2*m)/z^R := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  induction m generalizing b with
  | zero =>
    simp only [renewalMean, List.sum_nil, Nat.mul_zero, Nat.add_zero, pow_zero, mul_one]
    by_cases he : R < b
    · simp only [he, ite_true]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_pow_right₀ hz he.le)
    · simp only [he, ite_false]; positivity
  | succ m ih =>
    let K := (z/(2-z))^(2*m)/z^R
    have H := (totalPairTilt (z^b) z hz₀.le h₂).mul_right K
    have h (u : ℕ) := renew_unit m
      (fun l ↦ if R < b+(u+2)+(l.sum+2*m) then 1 else 0) (fun _ ↦ by split <;> norm_num)
    have he (u : ℕ) (l : List ℕ) : b+((u::l).sum+2*(m+1)) = b+(u+2)+(l.sum+2*m) := by
      simp only [List.sum_cons]; omega
    rw [renewalMean]
    simp only [he]
    apply ((weighted_summable h).tsum_le_tsum _ H.summable).trans
    · rw [H.tsum_eq, show 2*(m+1) = 2+2*m by omega, pow_add]
      dsimp only [K]; exact le_of_eq (by ring)
    · intro u
      apply (mul_le_mul_of_nonneg_left (ih (b+(u+2))) (pairWeight_nonneg u)).trans_eq
      rw [pow_add z b]; dsimp only [K]; ring

private theorem slab_fresh (P s b L : ℕ) (hs : s < b) (hb : b ≤ s+2*P+2) :
    rareSlab s (s+10*P+2) L P b ≤
      (2:ℝ)^L*(7/8)^P + ((4:ℝ)/(4/3)^8)^P := by
  let f (l : List ℕ) : ℝ := if slabMarks s (s+10*P+2) b l ≤ L then 1 else 0
  let g (l : List ℕ) : ℝ := if l.count 1 ≤ L then 1 else 0
  let t (l : List ℕ) : ℝ := if 8*P < l.sum+2*P then 1 else 0
  have hg (l : List ℕ) : 0 ≤ g l ∧ g l ≤ 1 := by dsimp [g]; split <;> norm_num
  have ht (l : List ℕ) : 0 ≤ t l ∧ t l ≤ 1 := by dsimp [t]; split <;> norm_num
  have hf (l : List ℕ) : 0 ≤ f l ∧ f l ≤ 1 := by dsimp [f]; split <;> norm_num
  have H : renewalMean P (fun l ↦ (1/2:ℝ)*f l) ≤
      renewalMean P (fun l ↦ (1/2:ℝ)*(g l+t l)) := by
    apply renew_mono_length
    · intro l; exact mul_nonneg (by norm_num) (hf l).1
    · intro l; constructor <;> linarith [(hg l).1, (ht l).1, (hg l).2, (ht l).2]
    · intro l hl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hlong : 8*P < l.sum+2*P
      · have h1 : t l = 1 := by simp [t, hlong]
        linarith [(hf l).2, (hg l).1]
      · have he := slabMarks_count s (s+10*P+2) b l hs.le (by omega)
        simp [f, g, t, he, hlong]
  rw [renew_scale, renew_scale, renew_add_unit P g t hg ht] at H
  have Ht := pairTotal_upper_raw P 0 (8*P) (4/3) (by norm_num) (by norm_num)
  simp only [Nat.zero_add] at Ht
  change renewalMean P t ≤ _ at Ht
  have he : (4/3:ℝ)^0 * (4/3/(2-4/3))^(2*P)/(4/3)^(8*P) = ((4:ℝ)/(4/3)^8)^P := by
    rw [pow_zero, one_mul, pow_mul, pow_mul, ← div_pow]; norm_num
  rw [he] at Ht
  have Hg : renewalMean P g ≤ _ := renewal_count_lower_tail P L
  change renewalMean P f ≤ _
  linarith

private theorem markedPassage_scale (s : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (c : ℝ) (m j B : ℕ) :
    markedPassageMean s (fun r i b ↦ c*f r i b) m j B = c*markedPassageMean s f m j B := by
  induction m generalizing j B with
  | zero => simp [markedPassageMean]
  | succ m ih =>
    simp only [markedPassageMean, ih, ← mul_ite, mul_left_comm (renewalWeight _), tsum_mul_left]

/-- Supply of actual total-three pairs in a fixed physical slab before a raw
pair deadline. The four losses represent late arrival, marked overshoot,
too few marks in P new pairs, and excess vertical travel of those P pairs. -/
theorem slab_mark_supply (T H P s B L : ℕ) (hB : B ≤ s) :
    renewalMean ((T+H)+P) (fun l ↦ if slabMarks s (s+10*P+2) B l ≤ L then 1 else 0) ≤
      (renewalMean T (fun l ↦ if B+2*T+l.sum ≤ s then 1 else 0) + (3/4:ℝ)^H) +
      (((P:ℝ)+1)*(1/2)^P + 3/(33/32:ℝ)^P) +
      ((2:ℝ)^L*(7/8)^P + ((4:ℝ)/(4/3)^8)^P) := by
  let β := (2:ℝ)^L*(7/8)^P + ((4:ℝ)/(4/3)^8)^P
  let V (n _ b : ℕ) := rareSlab s (s+10*P+2) L n b
  let good (_ _ b : ℕ) : ℝ := if s+2*P+2 ≤ b then 0 else 1
  let bad (_ _ b : ℕ) : ℝ := if s+2*P+2 ≤ b then 1 else 0
  have hg (r i b : ℕ) : 0 ≤ good r i b ∧ good r i b ≤ 1 := by dsimp [good]; split <;> norm_num
  have hb (r i b : ℕ) : 0 ≤ bad r i b ∧ bad r i b ≤ 1 := by dsimp [bad]; split <;> norm_num
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have ha := markedPassage_timeout T H 0 B s
  have hbnd := markedPassage_overshoot s P (T+H) 0 B hB
  change markedPassageMean s bad (T+H) 0 B ≤ _ at hbnd
  have whole := markedPassage_add_unit s good bad hg hb (T+H) 0 B
  have eq (r i b : ℕ) : good r i b + bad r i b = 1 := by dsimp [good,bad]; split <;> norm_num
  simp only [eq] at whole
  have h₁ := (markedPassage_unit s good hg (T+H) 0 B).2
  change V ((T+H)+P) 0 B ≤ _ + β
  by_cases small : β ≤ 1
  · have J := stopped_pay V (fun n _ b ↦ rareSlab_unit _ _ _ n b)
      (fun n _ b ↦ rareSlab_step _ _ _ n b) s P (fun r i b ↦ (1-β)*good r i b)
      (fun r i b ↦ ⟨mul_nonneg (by linarith) (hg r i b).1,
        (mul_le_of_le_one_left (hg r i b).1 (by linarith)).trans (hg r i b).2⟩)
      (fun r i b hs ↦ by
        by_cases h : s+2*P+2 ≤ b
        · simpa only [good, h, ite_true, mul_zero, add_zero] using (rareSlab_unit s (s+10*P+2) L (r+P) b).2
        · simp only [good, h, ite_false, mul_one]
          have hh := (rareSlab_extend s (s+10*P+2) L P r b).trans (slab_fresh P s b L hs (by omega))
          change V (r+P) (i+1) b ≤ β at hh
          linarith) (T+H) 0 B
    rw [markedPassage_scale] at J
    nlinarith [mul_le_mul_of_nonneg_right h₁ hβ]
  · have hc := (rareSlab_unit s (s+10*P+2) L ((T+H)+P) B).2
    change V ((T+H)+P) 0 B ≤ 1 at hc
    have n₁ := (markedPassage_unit s (fun _ _ _ ↦ 1) (by intros; norm_num) (T+H) 0 B).2
    have n₂ := (markedPassage_unit s bad hb (T+H) 0 B).1
    linarith

private def slabError (L : ℕ) : ℝ :=
  (3/4:ℝ)^(8*L) +
    (((8*L:ℕ):ℝ)+1)*(1/2:ℝ)^(8*L) + 3/(33/32:ℝ)^(8*L) +
    (2:ℝ)^L*(7/8:ℝ)^(8*L) + ((4:ℝ)/(4/3)^8)^(8*L)

open Filter Topology in
private theorem slabError_zero : Tendsto slabError atTop (𝓝 0) := by
  have geom (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hx hx'
  have a := geom ((3/4)^8) (by norm_num) (by norm_num)
  have b := geom ((1/2)^8) (by norm_num) (by norm_num)
  have c := geom (((33/32)^8)⁻¹) (by norm_num) (by norm_num)
  have d := geom (2*(7/8)^8) (by norm_num) (by norm_num)
  have e := geom ((4/(4/3)^8)^8) (by norm_num) (by norm_num)
  have p := tendsto_self_mul_const_pow_of_lt_one (r := (1/2:ℝ)^8) (by norm_num) (by norm_num)
  have H := ((((a.add ((p.const_mul 8).add b)).add (c.const_mul 3)).add d).add e)
  convert H using 1
  · ext L
    simp only [slabError, Nat.cast_mul, Nat.cast_ofNat, pow_mul, mul_pow, inv_pow, div_eq_mul_inv]
    ring
  · norm_num

open Filter Topology in
/-- Fix an error tolerance first. All sufficiently large mark quotas work, for
every fixed lower strip and all sufficiently deep triangles and large horizons.
The interval is shifted by strip and has width 80L+2. -/
theorem slab_mark_supply_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ strip : ℕ, ∃ S R : ℕ, ∀ B s r : ℕ,
      S ≤ s → R ≤ r → (2:ℝ)^s ≤ 9^r →
      renewalMean (7*r/8) (fun l ↦ if slabMarks (B+s+strip) (B+s+strip+(80*L+2)) B l ≤ L
        then 1 else 0) ≤ η := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (slabError_zero.eventually_lt_const (half_pos hη))
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (31/32:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (q.eventually_lt_const (half_pos hη))
  refine ⟨L₀, fun L hL strip ↦ ⟨11*K, 440*(16*L+strip+4), ?_⟩⟩
  intro B s r hs hr hheight
  let h := (s+strip+10)/11
  have high : s+strip ≤ 11*h := by dsimp [h]; omega
  have hstrict := hK h (by dsimp [h]; omega)
  have small := hL₀ L hL
  have hbound : 5*s ≤ 16*r := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      (2:ℝ)^(5*s) = ((2:ℝ)^s)^5 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ((9:ℝ)^r)^5 := pow_le_pow_left₀ (by positivity) hheight _
      _ = ((9:ℝ)^5)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((2:ℝ)^16)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := (pow_mul ..).symm
  have fits : (3*h+8*L)+8*L ≤ 7*r/8 := by dsimp [h]; omega
  have chen := pairTotal_lower_tail (3*h) (11*h) (9/10) (by norm_num) (by norm_num)
  have tilt : (9/10/(2-9/10):ℝ)^(2*(3*h)) / (9/10:ℝ)^(11*h) ≤ (31/32:ℝ)^h := by
    rw [show 2*(3*h) = 6*h by omega, pow_mul, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have slow : renewalMean (3*h) (fun l ↦ if B+2*(3*h)+l.sum ≤ B+s+strip then 1 else 0)
      ≤ (31/32:ℝ)^h := by
    apply le_trans _ (chen.trans tilt)
    apply renewal_mono_unit
    · intro l; split <;> norm_num
    · intro l
      by_cases h₀ : B+2*(3*h)+l.sum ≤ B+s+strip
      · have h₁ : l.sum+2*(3*h) ≤ 11*h := by omega
        simp [h₀, h₁]
      · simp only [h₀, ite_false]; split <;> norm_num
    · intro l; split <;> norm_num
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
  have mono := rareSlab_extend (B+s+strip) (B+s+strip+(80*L+2)) L ((3*h+8*L)+8*L) z B
  rw [hz, Nat.add_comm _ z]
  apply mono.trans
  have supply := slab_mark_supply (3*h) (8*L) (8*L) (B+s+strip) B L (by omega)
  rw [show B+s+strip+10*(8*L)+2 = B+s+strip+(80*L+2) by omega] at supply
  apply supply.trans
  dsimp only [slabError] at small
  linarith

/-! ## Uniform deep-triangle and block estimates -/

/-- The hard first-passage case alone. Its horizon is seven eighths of the pairs
still available, and its initial point lies at least `S` below a triangle top. -/
def DeepTriangleBound (ε q : ℝ) : Prop :=
  ∃ S R : ℕ, ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ →
    ∀ (j r B s : ℕ) (L : ℤ), j+r=m → R≤r → S≤s → L≠0 →
      InPhaseTriangle ξ (8*ε) L j B → triangleTop L = B+s →
      whiteLaplace ξ ε (7*r/8) j B ≤ q

/-- Every marked landing in the slab is a white visit or a black visit to its
unique landing row. White visits outside the slab can only increase the bound. -/
theorem slab_mark_accounting {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (lo hi j B : ℕ)
    (l : List ℕ) : (slabMarks lo hi B l : ℝ) ≤ (whiteCount k ξ ε j B l : ℝ) +
      ∑ L ∈ Finset.Ioc lo hi, rowBlackCount ξ ε l.length j B L l := by
  induction l generalizing j B with
  | nil => simp [slabMarks, whiteCount, rowBlackCount]
  | cons u v ih =>
    let head (L : ℕ) : ℝ :=
      if u=1 ∧ B+3=L ∧ phaseDistance (renewalFrequency k j L ξ) ≤ ε then 1 else 0
    have hhead (L : ℕ) : 0 ≤ head L := by dsimp [head]; split <;> norm_num
    have head_le :
        ((if u=1 ∧ lo<B+3 ∧ B+3≤hi then 1 else 0 : ℕ) : ℝ) ≤
        ((if u=1 ∧ ε < phaseDistance (renewalFrequency k j (B+(u+2)) ξ)
          then 1 else 0 : ℕ) : ℝ) + ∑ L ∈ Finset.Ioc lo hi, head L := by
      by_cases h : u=1 ∧ lo<B+3 ∧ B+3≤hi
      · obtain ⟨rfl, h₁, h₂⟩ := h
        simp only [true_and, h₁, h₂, and_self, ite_true, Nat.cast_one]
        by_cases hw : ε < phaseDistance (renewalFrequency k j (B+3) ξ)
        · simp [hw, Finset.sum_nonneg (fun i _ ↦ hhead i)]
        · have hone : head (B+3) = 1 := by simp [head, le_of_not_gt hw]
          have hs := Finset.single_le_sum (f := head) (fun L _ ↦ hhead L)
            (Finset.mem_Ioc.mpr ⟨h₁,h₂⟩)
          rw [hone] at hs
          simpa [hw] using hs
      · rw [ite_eq_right h, Nat.cast_zero]
        exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun L _ ↦ hhead L))
    simp only [slabMarks, whiteCount, List.length_cons, Nat.cast_add]
    simp_rw [rowBlackCount_step ξ ε v.length j B _ u v rfl]
    rw [Finset.sum_add_distrib]
    dsimp only [head] at head_le
    linarith [ih (j+1) (B+(u+2))]

private theorem slab_row_range {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (a j B L : ℕ)
    (v : List ℕ) : 0 ≤ rowBlackCount ξ ε a j B L v ∧ rowBlackCount ξ ε a j B L v ≤ a := by
  have atom (i : ℕ) : 0 ≤ rowAtom B L i v ∧ rowAtom B L i v ≤ 1 := by
    dsimp [rowAtom]; split <;> norm_num
  let I := (Finset.range a).filter (fun i ↦ phaseDistance (renewalFrequency k (j+i) L ξ) ≤ ε)
  refine ⟨Finset.sum_nonneg (fun i _ ↦ (atom i).1), ?_⟩
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ (atom i).2)
    _ = I.card := by simp
    _ ≤ a := by exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_range a)

/-- Markov's inequality applied to black marks accounts for the cost of
discarding a slab with many marks but few white ones. -/
theorem whiteLaplace_slab_bound {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) (lo hi a j B M : ℕ)
    (hM : 0 < M) : whiteLaplace ξ ε a j B ≤ Real.exp (-2*ε^2*M) +
      renewalMean a (fun l ↦ if slabMarks lo hi B l ≤ 2*M then 1 else 0) +
      (∑ L ∈ Finset.Ioc lo hi, expectedRowCount ξ ε a j B L) / M := by
  let I := Finset.Ioc lo hi
  let f (u : List ℕ) : ℝ := if whiteCount k ξ ε j B u < M then 1 else 0
  let g (u : List ℕ) : ℝ := if slabMarks lo hi B u ≤ 2*M then 1 else 0
  let z (u : List ℕ) := ∑ L ∈ I, rowBlackCount ξ ε a j B L u
  let D : ℝ := 1 + (I.card:ℝ)*a
  have hD : 0 < D := by dsimp [D]; positivity
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : 0 < (M:ℝ) := by positivity
  have gz (u : List ℕ) : 0 ≤ z u ∧ z u ≤ (I.card:ℝ)*a := by
    refine ⟨Finset.sum_nonneg (fun L _ ↦ (slab_row_range ξ ε a j B L u).1), ?_⟩
    exact (Finset.sum_le_sum (s := I) (fun L _ ↦ (slab_row_range ξ ε a j B L u).2)).trans_eq
      (by simp)
  have hg (u : List ℕ) : 0 ≤ g u ∧ g u ≤ 1 := by dsimp [g]; split <;> norm_num
  have gz' (u : List ℕ) : 0 ≤ (M:ℝ)⁻¹ * z u ∧ (M:ℝ)⁻¹ * z u ≤ (I.card:ℝ)*a :=
    ⟨mul_nonneg (by positivity) (gz u).1,
      (mul_le_of_le_one_left (gz u).1 (inv_le_one_of_one_le₀ hM')).trans (gz u).2⟩
  let t (u : List ℕ) := (M:ℝ)⁻¹ * z u
  have H : renewalMean a (fun u ↦ D⁻¹*f u) ≤
      renewalMean a (fun u ↦ D⁻¹*g u + D⁻¹*t u) := by
    apply renew_mono_length
    · intro u; dsimp [f]; split <;> simp [hD.le]
    · intro u
      rw [← mul_add]
      refine ⟨mul_nonneg (inv_nonneg.mpr hD.le) (add_nonneg (hg u).1 (gz' u).1), ?_⟩
      rw [← div_eq_inv_mul, div_le_one hD]
      exact add_le_add (hg u).2 (gz' u).2
    · intro u hu
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hD.le)
      by_cases hf : whiteCount k ξ ε j B u < M
      · rw [show f u = 1 by simp [f,hf]]
        by_cases hscarce : slabMarks lo hi B u ≤ 2*M
        · rw [show g u = 1 by simp [g,hscarce]]
          linarith [(gz' u).1]
        · rw [show g u = 0 by simp [g,hscarce], zero_add]
          change 1 ≤ (M:ℝ)⁻¹ * z u
          rw [← div_eq_inv_mul, le_div_iff₀ hMpos, one_mul]
          have ha := slab_mark_accounting ξ ε lo hi j B u
          rw [hu] at ha
          have hn : 2*(M:ℝ) < slabMarks lo hi B u := by exact_mod_cast lt_of_not_ge hscarce
          have hw : (whiteCount k ξ ε j B u : ℝ) < M := by exact_mod_cast hf
          dsimp [z,I]
          linarith
      · rw [show f u = 0 by simp [f,hf]]
        exact add_nonneg (hg u).1 (gz' u).1
  have normed (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ D) : 0 ≤ D⁻¹*u ∧ D⁻¹*u ≤ 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg hu hD.le, (div_le_one hD).mpr hv⟩
  have h1 : 1 ≤ D := le_add_of_nonneg_right (show 0 ≤ (I.card:ℝ)*a by positivity)
  have hgu (u : List ℕ) := normed _ (hg u).1 ((hg u).2.trans h1)
  have htu (u : List ℕ) := normed _ (gz' u).1 (show _ ≤ D by dsimp [D]; linarith [(gz' u).2])
  rw [renew_add_unit a _ _ hgu htu,
    renew_scale, renew_scale, renew_scale, ← mul_add] at H
  have H' := le_of_mul_le_mul_left H (inv_pos.mpr hD)
  change renewalMean a f ≤ renewalMean a g + renewalMean a (fun u ↦ (M:ℝ)⁻¹*z u) at H'
  rw [renew_scale, show renewalMean a z = _ from expectedRowCount_sum ξ ε a j B I,
    ← div_eq_inv_mul] at H'
  have ht := whiteLaplace_le_count_tail ξ ε a j B M
  change whiteLaplace ξ ε a j B ≤ _ + renewalMean a f at ht
  dsimp only [I,g] at H'
  linarith

open Filter Topology in
/-- Small expected black visitation on each row above the top forces a deep
triangle to supply as many white marks as any prescribed Laplace price needs. -/
theorem deepTriangleBound_of_rows {ε q : ℝ} (hε : 0 < ε) (hsmall : 33*(8*ε)<1)
    (hq : 0 < q) (rows : DeepRowBound ε (q/2000)) : DeepTriangleBound ε q := by
  obtain ⟨b₀, rows⟩ := rows
  obtain ⟨L₀, supply⟩ := slab_mark_supply_asymptotic (show 0<q/4 by linarith)
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-2*ε^2)).le
    (Real.exp_lt_one_iff.mpr (show -2*ε^2<0 by nlinarith [sq_pos_of_pos hε]))
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 (decay.eventually_lt_const (show 0<q/4 by linarith))
  let M := M₀+L₀+1
  let W := 80*(2*M)+2
  have hM : 0<M := by dsimp [M]; omega
  have hM' : 0<(M:ℝ) := by positivity
  have atten : Real.exp (-2*ε^2*M) ≤ q/4 := by
    rw [mul_comm (-2*ε^2),Real.exp_nat_mul]
    exact (hM₀ M (by dsimp [M]; omega)).le
  obtain ⟨S₁,R,supply⟩ := supply (2*M) (by dsimp [M]; omega) b₀
  obtain ⟨S₂,rows⟩ := rows W
  refine ⟨max S₁ S₂,R,?_⟩
  intro m ξ hu j r B s L hjr hr hs hn htri htop
  let lo := B+s+b₀
  have hrare := supply B s r (by omega) hr ((triangle_height_budget hjr hn htri htop).trans
    (mul_le_of_le_one_right (by positivity) (by linarith)))
  have hrw (i : ℕ) (hi : i ∈ Finset.Ioc lo (lo+W)) :
      expectedRowCount ξ ε (7*r/8) j B i ≤ q/2000 := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp hi
    dsimp only [lo] at hi₁ hi₂
    have H := rows m ξ hu j r B s (7*r/8) (i-(B+s)) L hjr (by omega) le_rfl
      (by omega) (by omega) hn htri htop
    rwa [show B+s+(i-(B+s))=i by omega] at H
  have mass : (∑ i ∈ Finset.Ioc lo (lo+W), expectedRowCount ξ ε (7*r/8) j B i) ≤
      (W:ℝ)*(q/2000) := by
    exact (Finset.sum_le_sum hrw).trans_eq (by simp)
  have hwidth : (W:ℝ) ≤ 162*(M:ℝ) := by
    exact_mod_cast (show W ≤ 162*M by dsimp [W]; omega)
  have hfrac : (∑ i ∈ Finset.Ioc lo (lo+W), expectedRowCount ξ ε (7*r/8) j B i) /
      M ≤ q/4 := by
    apply (div_le_iff₀ hM').mpr
    refine mass.trans ((mul_le_mul_of_nonneg_right hwidth (by positivity)).trans ?_)
    nlinarith [mul_nonneg hq.le hM'.le]
  have hw := whiteLaplace_slab_bound ξ ε lo (lo+W) (7*r/8) j B M hM
  change renewalMean (7*r/8) (fun l ↦ if slabMarks lo (lo+W) B l ≤ 2*M then 1 else 0) ≤ q/4 at hrare
  linarith

private theorem whiteLaplace_longer {k : ℕ} (ξ : ZMod (3^k)) (ε : ℝ) {u v : ℕ} (h : u ≤ v)
    (j B : ℕ) : whiteLaplace ξ ε v j B ≤ whiteLaplace ξ ε u j B := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [mul_one] using whiteLaplace_block_le ξ ε u z j B
    (fun T => (whiteLaplace_unit ξ ε z (j+u) T).2)

/-- Bounded-clearance starts pay a fixed positive price in a fixed number of
pairs. After a fixed number of such trials, the accumulated price is decisive.
A visit to a deep triangle ends the induction early. -/
theorem tenthBlockBound_of_deep {ε q : ℝ} (hε : 0 < ε) (hsmall : 33*(8*ε)<1)
    (hq : 0 < q) (deep : DeepTriangleBound ε (q/2)) : TenthBlockBound ε q := by
  obtain ⟨S, R, large⟩ := deep
  let N := S+1
  let v : ℝ := (1/4)^N
  let c := 1 - Real.exp (-2*ε^2)
  let p := 1-c*v
  have hN : 0 < N := Nat.succ_pos _
  have hv : 0 < v := by dsimp [v]; positivity
  have hv' : v ≤ 1/4 := by
    dsimp [v, N]
    rw [pow_succ']
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hε)))
  have hc' : c ≤ 1 := by dsimp [c]; linarith [Real.exp_pos (-2*ε^2)]
  have hp : 0 ≤ p := by
    dsimp [p]
    exact sub_nonneg.mpr ((mul_le_of_le_one_left hv.le hc').trans (hv'.trans (by norm_num)))
  have hp' : p < 1 := by dsimp [p]; linarith [mul_pos hc hv]
  have cases' (m : ℕ) (ξ : ZMod (3^(2*m))) (hξ : IsUnit ξ) (j r B : ℕ) (hjr : j+r=m)
      (hr : R+N ≤ r) :
      whiteLaplace ξ ε (7*r/8) j B ≤ q/2 ∨ whiteLaplace ξ ε N j B ≤ p := by
    have pay (H : v ≤ whiteHitMass ξ ε N j B) : whiteLaplace ξ ε N j B ≤ p := by
      have h := whiteHitMass_laplace ξ ε N j B
      change whiteLaplace ξ ε N j B + c * whiteHitMass ξ ε N j B ≤ 1 at h
      dsimp only [p]
      linarith [mul_le_mul_of_nonneg_left H hc.le]
    by_cases hb : phaseDistance (renewalFrequency (2*m) j B ξ) ≤ 8*ε
    · obtain ⟨L, hL, _⟩ := (black_iff_unique_triangle _ _ _ (by omega) ξ (by linarith)).mp hb
      have hn := primitive_triangle_label_ne_zero hξ (by omega) (by linarith) hL
      have htop := ((phase_triangle_shape ξ _ L hn j B).mp hL).1
      let s := triangleTop L - B
      have eq : triangleTop L = B+s := by dsimp [s]; omega
      by_cases hs : S ≤ s
      · exact Or.inl (large m ξ hξ j r B s L hjr (by omega) hs hn hL eq)
      · apply Or.inr (pay _)
        exact shallow_triangle_white_mass ξ (by linarith) (by linarith) hn hL eq
          (by dsimp [N]; omega) (by omega) le_rfl
    · exact Or.inr (pay (hv'.trans (white_origin_mass ξ (by linarith) (lt_of_not_ge hb) (by omega))))
  have trials (l : ℕ) (m : ℕ) (ξ : ZMod (3^(2*m))) (hξ : IsUnit ξ) (j r B : ℕ)
      (hjr : j+r=m) (hr : R+N+l*N ≤ r) :
      whiteLaplace ξ ε (l*N+7*r/8) j B ≤ q/2 + p^l := by
    induction l generalizing j r B with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, pow_zero]
      linarith [(whiteLaplace_unit ξ ε (7*r/8) j B).2]
    | succ l ih =>
      rw [Nat.succ_mul l N] at hr ⊢
      rcases cases' m ξ hξ j r B hjr (by omega) with H | H
      · exact ((whiteLaplace_longer ξ ε (by omega) j B).trans H).trans
          (le_add_of_nonneg_right (pow_nonneg hp _))
      · have next (T : ℕ) : whiteLaplace ξ ε (l*N+7*r/8) (j+N) T ≤ q/2+p^l :=
          (whiteLaplace_longer ξ ε (show l*N+7*(r-N)/8 ≤ l*N+7*r/8 by omega) _ _).trans
            (ih (j+N) (r-N) T (by omega) (by omega))
        rw [show l*N+N+7*r/8=N+(l*N+7*r/8) by omega]
        calc
          _ ≤ whiteLaplace ξ ε N j B * (q/2+p^l) := whiteLaplace_block_le ξ ε _ _ _ _ next
          _ ≤ p*(q/2+p^l) := mul_le_mul_of_nonneg_right H (by positivity)
          _ ≤ _ := by rw [mul_add, pow_succ']; nlinarith
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (half_pos hq) hp'
  refine ⟨R+N+l*N+40*(l*N+2), ?_⟩
  intro m ξ hξ j r B hjr hr
  have H := trials l m ξ hξ j r B hjr (by omega)
  have longer : l*N+7*r/8 ≤ r-(r+9)/10 := by omega
  exact ((whiteLaplace_longer ξ ε longer _ _).trans H).trans (by linarith)

/-- Uniformly positive probability of at least one white mark in the first nine
tenths of a large remaining time window, with a fixed phase threshold. -/
theorem one_white_in_block (m : ℕ) (ξ : ZMod (3^(2*m))) (hu : IsUnit ξ)
    (j r B : ℕ) (hrm : j+r = m) (hr : 1000 ≤ r) :
    (1/4 : ℝ)^118 ≤ whiteHitMass ξ (1/512) (r-(r+9)/10) j B := by
  let a := r-(r+9)/10
  have hja : j+a ≤ m := by dsimp [a]; omega
  have ha : 118 ≤ a := by dsimp [a]; omega
  by_cases hblack : phaseDistance (renewalFrequency (2*m) j B ξ) ≤ (1/64 : ℝ)
  · obtain ⟨L, hL, _⟩ := (black_iff_unique_triangle (2*m) j B (by omega) ξ
      (by norm_num : (1/64 : ℝ) < 1/2)).mp hblack
    have hn := primitive_triangle_label_ne_zero hu (by omega) (by norm_num) hL
    have ht := ((phase_triangle_shape ξ _ L hn j B).mp hL).1
    let s := triangleTop L - B
    have htop : triangleTop L = B+s := by dsimp [s]; omega
    by_cases hs : s ≤ 351
    · exact shallow_triangle_white_mass ξ (by norm_num : (1/512:ℝ) ≤ 1/64)
        (by norm_num) hn hL htop (by omega : s < 3*118) (by omega) ha
    · let h := (s+10)/11
      have hheight := triangle_height_budget hrm hn hL htop
      have hfit : 3*h+1 ≤ a := exit_fits_prefix hr
        (hheight.trans (mul_le_of_le_one_right (by positivity) (by norm_num)))
      have hp := triangle_white_probability ξ (by norm_num : (1/64 : ℝ) < 1/2)
        (by norm_num) (by dsimp [h]; omega : 32 ≤ h) (by dsimp [h]; omega : 11*h ≤ s+10)
        (by dsimp [h]; omega) (by omega) hn hL htop
      exact (show (1/4:ℝ)^118 ≤ 1/32 by norm_num).trans (hp.trans
        (white_mass_extend ξ (by norm_num : (1/512:ℝ) ≤ 1/64) hfit j B))
  · apply (show (1/4:ℝ)^118 ≤ 1/4 by norm_num).trans
    apply white_origin_mass ξ (by norm_num) _ (by omega : 1 ≤ a)
    norm_num at hblack ⊢
    linarith

set_option maxRecDepth 4000 in
/-- The single-white estimate gives a strictly positive absolute exponent. -/
theorem primitive_fourier_power_decay :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k),
      IsUnit ξ → ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ C*(k:ℝ)^(-α) := by
  let d := 1 - Real.exp (-2*(1/512 : ℝ)^2)
  let p := (1/4 : ℝ)^118
  let q := 1-d*p
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hd1 : d ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; norm_num
  have hq : 0 < q := sub_pos.mpr ((mul_le_of_le_one_left hp.le hd1).trans_lt hp1)
  have hq1 : q < 1 := sub_lt_self _ (mul_pos hd hp)
  have hb : TenthBlockBound (1/512) q := by
    refine ⟨1000, ?_⟩
    intro m ξ hu j r B hrm hr
    have hl := whiteHitMass_laplace ξ (1/512) (r-(r+9)/10) j B
    have hm := mul_le_mul_of_nonneg_left (one_white_in_block m ξ hu j r B hrm hr) hd.le
    change whiteLaplace ξ _ _ _ _ + d * _ ≤ 1 at hl
    change d * p ≤ _ at hm
    dsimp only [q]
    linarith
  exact ⟨_, primitive_fourier_of_block_contraction (by norm_num) hq hq1 hb⟩

/-! ## First-passage schedules and fixed-floor transfer -/

section Transfer

open Wave3.DensityAmplification Filter

/-- A leg stops each positive start at its own raw time. Outside its explicit exception
set, it either meets a certified backward target or enters the next window. The
capacity bounds multiplicities only at endpoints outside the backward bank. -/
structure DropLeg (X Y : ℕ) where
  time : ℕ → ℕ
  bank : Finset ℕ
  bank_hits : ∀ y ∈ bank, ∃ t, iter t y = 1
  exceptions : Finset ℕ
  lands : ∀ n ∈ Finset.Ioc 0 X, n ∉ exceptions →
    iter (time n) n ∈ bank ∨ iter (time n) n ∈ Finset.Ioc 0 Y
  capacity : ℕ
  fibers : ∀ y ∈ Finset.Ioc 0 Y, y ∉ bank →
    (((Finset.Ioc 0 X) \ exceptions).filter fun n => iter (time n) n = y).card ≤ capacity

/-- First successful raw time up to the budget, defaulting to the deadline. -/
def firstVisitTime (budget : ℕ) (hit : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ t, t ≤ budget ∧ hit t then Nat.find h else budget

theorem firstVisitTime_spec (b : ℕ) (hit : ℕ → Prop) :
    firstVisitTime b hit ≤ b ∧
    ∀ t ≤ b, hit t → hit (firstVisitTime b hit) ∧ firstVisitTime b hit ≤ t := by
  classical
  unfold firstVisitTime
  split
  · rename_i h
    exact ⟨(Nat.find_spec h).1, fun t ht hh => ⟨(Nat.find_spec h).2, Nat.find_min' h ⟨ht, hh⟩⟩⟩
  · rename_i h
    exact ⟨le_rfl, fun t ht hh => (h ⟨t, ht, hh⟩).elim⟩

/-- A concrete leg. Each start has a raw budget and drop threshold. A hit meets the
bank or lands in the positive drop interval within the next window. -/
def firstPassageLeg (X Y : ℕ) (budget threshold : ℕ → ℕ) (bank : Finset ℕ)
    (known : ∀ y ∈ bank, ∃ t, iter t y = 1) : DropLeg X Y := by
  classical
  let hit (n t : ℕ) := iter t n ∈ bank ∨ iter t n ∈ Finset.Ioc 0 (min Y (threshold n))
  let time (n : ℕ) := firstVisitTime (budget n) (hit n)
  let exceptions := (Finset.Ioc 0 X).filter fun n => ¬ hit n (time n)
  let fiberSize (y : ℕ) := (((Finset.Ioc 0 X) \ exceptions).filter fun n => iter (time n) n = y).card
  refine ⟨time, bank, known, exceptions, ?_, ((Finset.Ioc 0 Y) \ bank).sup fiberSize, ?_⟩
  · intro n hx he
    have success : hit n (time n) := by
      by_contra h
      exact he (Finset.mem_filter.mpr ⟨hx, h⟩)
    rcases success with hb | hy
    · exact Or.inl hb
    · obtain ⟨hp, hc⟩ := Finset.mem_Ioc.mp hy
      exact Or.inr (Finset.mem_Ioc.mpr ⟨hp, hc.trans (min_le_left _ _)⟩)
  · intro y hy hb
    exact Finset.le_sup (f := fiberSize) (Finset.mem_sdiff.mpr ⟨hy, hb⟩)

private theorem compose_raw_times (i j n : ℕ) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => simpa [Nat.succ_add, iter] using ih (step n)

open Classical in
/-- Convert a predicted residue histogram (in counts) into actual basin certificates.
The losses are the observed histogram discrepancy on the bank residues and every
observed residue match whose integer endpoint misses the bank. -/
theorem residue_meeting_count (m : ℕ) (S bank : Finset ℕ) (time : ℕ → ℕ)
    (pos : ∀ n ∈ S, 0 < n) (known : ∀ y ∈ bank, ∃ t, iter t y = 1)
    (modelCount : ZMod m → ℝ) :
    let R := bank.image fun y : ℕ => (y : ZMod m)
    let residue (n : ℕ) := (iter (time n) n : ZMod m)
    let candidates := S.filter fun n => residue n ∈ R
    let aliases := candidates.filter fun n => iter (time n) n ∉ bank
    let hist (r : ZMod m) : ℝ := (S.filter fun n => residue n = r).card
    (∑ r ∈ R, modelCount r) - (∑ r ∈ R, |modelCount r - hist r|) - aliases.card ≤
      ((S.filter fun n => n ∈ Basin 1).card : ℝ) := by
  classical
  intro R residue candidates aliases hist
  let met := candidates.filter fun n => iter (time n) n ∈ bank
  have mass : (∑ r ∈ R, hist r) = (candidates.card : ℝ) := by
    dsimp only [hist, candidates]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter S R residue
  have partition : met.card + aliases.card = candidates.card :=
    candidates.card_filter_add_card_filter_not _
  have cert : met ⊆ S.filter (fun n => n ∈ Basin 1) := by
    intro n hn
    obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hn
    have hs : n ∈ S := (Finset.mem_filter.mp hc).1
    obtain ⟨t, ht⟩ := known _ hb
    exact Finset.mem_filter.mpr ⟨hs, pos n hs, time n + t, by rwa [compose_raw_times]⟩
  have diff : (∑ r ∈ R, modelCount r) - (∑ r ∈ R, hist r) ≤
      ∑ r ∈ R, |modelCount r - hist r| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => le_abs_self _
  have hcert : (met.card : ℝ) ≤ (S.filter (fun n => n ∈ Basin 1)).card :=
    by exact_mod_cast Finset.card_le_card cert
  have hpart : (met.card : ℝ) + aliases.card = candidates.card := by exact_mod_cast partition
  linarith

/-- A finite coarea bound for the bad starts. It counts retained sources, even when
many different starts stop at the same integer. -/
theorem dropLeg_count {X Y : ℕ} (L : DropLeg X Y) :
    countingFn (Basin 1)ᶜ X ≤ L.exceptions.card + L.capacity * countingFn (Basin 1)ᶜ Y := by
  classical
  let bad (Z : ℕ) := (Finset.Ioc 0 Z).filter fun n => n ∈ (Basin 1)ᶜ
  let fiber (y : ℕ) := ((Finset.Ioc 0 X) \ L.exceptions).filter fun n => iter (L.time n) n = y
  have card (Z : ℕ) : countingFn (Basin 1)ᶜ Z = (bad Z).card := by
    unfold countingFn
    apply congrArg Finset.card
    ext n
    simp only [bad, Finset.mem_filter]
  rw [card X, card Y]
  have cover : bad X ⊆ L.exceptions ∪ (bad Y).biUnion fiber := by
    intro n hn
    obtain ⟨hX, hbad⟩ := Finset.mem_filter.mp hn
    by_cases he : n ∈ L.exceptions
    · exact Finset.mem_union_left _ he
    have noHit : ¬ ∃ t, iter t (iter (L.time n) n) = 1 := by
      rintro ⟨t, ht⟩
      exact hbad ⟨(Finset.mem_Ioc.mp hX).1, L.time n + t, by rwa [compose_raw_times]⟩
    rcases L.lands n hX he with hb | hy
    · exact (noHit (L.bank_hits _ hb)).elim
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hy, fun h => noHit h.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hX, he⟩, rfl⟩⟩
  have hfib : ∀ y ∈ bad Y, (fiber y).card ≤ L.capacity := by
    intro y hy
    obtain ⟨hY, hbad⟩ := Finset.mem_filter.mp hy
    exact L.fibers y hY (fun hb => hbad ⟨(Finset.mem_Ioc.mp hY).1, L.bank_hits y hb⟩)
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add_left
      (by simpa [Nat.mul_comm] using Finset.card_biUnion_le_card_mul (bad Y) fiber L.capacity hfib) _

/-- Each schedule chooses its own depth, cutoffs, stopping times and backward targets. -/
inductive DropSchedule : ℕ → Type
  | floor (X : ℕ) (verified : X ≤ 32767) : DropSchedule X
  | leg {X Y : ℕ} (smaller : Y < X) (stop : DropLeg X Y) (tail : DropSchedule Y) : DropSchedule X

/-- Iterate bounded first-passage legs until the verified floor is reached. Both
the budgets and the per-start thresholds may depend on the current cutoff. -/
def firstPassageSchedule (next : ℕ → ℕ) (smaller : ∀ X, 32767 < X → next X < X)
    (budget threshold : ℕ → ℕ → ℕ) (bank : ℕ → Finset ℕ)
    (known : ∀ X y, y ∈ bank X → ∃ t, iter t y = 1) (X : ℕ) : DropSchedule X :=
  if h : X ≤ 32767 then .floor X h
  else .leg (smaller X (Nat.lt_of_not_ge h))
    (firstPassageLeg X (next X) (budget X) (threshold X) (bank X) (known X))
    (firstPassageSchedule next smaller budget threshold bank known (next X))
termination_by X
decreasing_by exact smaller X (Nat.lt_of_not_ge h)

/-- Expanding this recursion weights each exceptional count by all previous capacities. -/
def DropSchedule.loss : {X : ℕ} → DropSchedule X → ℕ
  | _, .floor _ _ => 0
  | _, .leg _ L tail => L.exceptions.card + L.capacity * tail.loss

/-- The actual unresolved starts of a finite schedule. An exception terminates
the search. A retained start passes to the next leg only outside the exact bank. -/
def DropSchedule.missed : {X : ℕ} → DropSchedule X → Finset ℕ
  | _, .floor _ _ => ∅
  | X, .leg _ L tail => (Finset.Ioc 0 X).filter fun n =>
      n ∈ L.exceptions ∨ (iter (L.time n) n ∉ L.bank ∧ iter (L.time n) n ∈ tail.missed)

private theorem missed_subset {X : ℕ} (S : DropSchedule X) : S.missed ⊆ Finset.Ioc 0 X := by
  cases S with
  | floor => exact Finset.empty_subset _
  | leg => exact Finset.filter_subset _ _

/-- Any positive start outside the basin must remain unresolved. -/
theorem outside_basin_mem_missed {X n : ℕ} (S : DropSchedule X)
    (hx : n ∈ Finset.Ioc 0 X) (hb : n ∉ Basin 1) : n ∈ S.missed := by
  induction S generalizing n with
  | floor X hv =>
    obtain ⟨hp,hx⟩ := Finset.mem_Ioc.mp hx
    exact (hb (verified_floor_32767 n hp (hx.trans hv))).elim
  | leg _ L tail ih =>
    apply Finset.mem_filter.mpr
    refine ⟨hx,?_⟩
    by_cases he : n ∈ L.exceptions
    · exact Or.inl he
    have noHit : ¬ ∃ t, iter t (iter (L.time n) n) = 1 := by
      rintro ⟨t,ht⟩
      exact hb ⟨(Finset.mem_Ioc.mp hx).1, L.time n+t, by rwa [compose_raw_times]⟩
    have hbank : iter (L.time n) n ∉ L.bank := fun h => noHit (L.bank_hits _ h)
    exact Or.inr ⟨hbank, ih ((L.lands n hx he).resolve_left hbank) (fun h => noHit h.2)⟩

/-- Replacing every landing multiplicity by the stage capacity bounds the
exact unresolved count by the weighted stage loss. -/
theorem missed_card_le_loss {X : ℕ} (S : DropSchedule X) : S.missed.card ≤ S.loss := by
  classical
  induction S with
  | floor => simp [DropSchedule.missed, DropSchedule.loss]
  | @leg X Y smaller L tail ih =>
    let F (y : ℕ) := ((Finset.Ioc 0 X) \ L.exceptions).filter fun n => iter (L.time n) n = y
    let T := tail.missed \ L.bank
    have cover : (DropSchedule.leg smaller L tail).missed ⊆ L.exceptions ∪ T.biUnion F := by
      intro n hn
      obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hn
      by_cases he : n ∈ L.exceptions
      · exact Finset.mem_union_left _ he
      obtain ⟨hb,ht⟩ := hr.resolve_left he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨ht,hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,he⟩,rfl⟩⟩)
    have fiber (y : ℕ) (hy : y ∈ T) : (F y).card ≤ L.capacity := by
      obtain ⟨ht,hb⟩ := Finset.mem_sdiff.mp hy
      exact L.fibers y (missed_subset tail ht) hb
    have cardT : T.card ≤ tail.loss := (Finset.card_le_card (Finset.sdiff_subset)).trans ih
    calc
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ _ := Finset.card_union_le ..
      _ ≤ L.exceptions.card + T.card*L.capacity :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul T F L.capacity fiber) _
      _ ≤ _ := Nat.add_le_add_left (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right L.capacity cardT) _

theorem dropSchedule_count {X : ℕ} (S : DropSchedule X) :
    countingFn (Basin 1)ᶜ X ≤ S.loss := by
  classical
  induction S with
  | floor X hv =>
    simp [countingFn, DropSchedule.loss]
    intro n hp hb
    exact verified_floor_32767 n hp (hb.trans hv)
  | leg _ L tail ih =>
    exact (dropLeg_count L).trans (Nat.add_le_add_left (Nat.mul_le_mul_left L.capacity ih) _)

private theorem upperDensity_one_of_counts
    (counts : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop, (countingFn (Basin 1)ᶜ X : ℝ) ≤ ε*X) :
    Wave3.DensityAmplification.upperNaturalDensity (Basin 1) = 1 := by
  rw [Wave3.DensityAmplification.upperNaturalDensity, densityAt_eq_naturalDensityRatio]
  apply le_antisymm (Theory.upperNaturalDensity_le_one _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have lower : 1 - ε ≤ limsup (naturalDensityRatio (Basin 1)) atTop := by
    apply le_limsup_of_frequently_le _
      (isBoundedUnder_of_eventually_le (.of_forall (naturalDensityRatio_le_one _)))
    apply ((counts ε hε).and_eventually (eventually_gt_atTop 0)).mono
    rintro X ⟨hbad,hx⟩
    have total : (countingFn (Basin 1) X : ℝ) + countingFn (Basin 1)ᶜ X = X := by
      exact_mod_cast countingFn_add_compl (Basin 1) X
    rw [naturalDensityRatio, le_div_iff₀ (by exact_mod_cast hx)]
    linarith
  change 1 ≤ limsup (naturalDensityRatio (Basin 1)) atTop + ε
  linarith

/-- Controlling the exact missed count at arbitrarily large cutoffs suffices,
without paying the maximum landing multiplicity of any stage. -/
theorem dropSchedule_exact_upperDensity_one
    (misses : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ∃ S : DropSchedule X, (S.missed.card : ℝ) ≤ ε*X) :
    Wave3.DensityAmplification.upperNaturalDensity (Basin 1) = 1 := by
  classical
  apply upperDensity_one_of_counts
  intro ε hε
  apply (misses ε hε).mono
  rintro X ⟨S,hS⟩
  refine le_trans ?_ hS
  let bad := (Finset.Ioc 0 X).filter fun n => n ∉ Basin 1
  have hcard : countingFn (Basin 1)ᶜ X = bad.card := by
    unfold countingFn
    apply congrArg Finset.card
    ext n
    simp only [bad,Finset.mem_filter,Set.mem_compl_iff]
  have cover : bad ⊆ S.missed := by
    intro n hn
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hn
    exact outside_basin_mem_missed S hx hb
  rw [hcard]
  exact_mod_cast Finset.card_le_card cover

/-- Natural-count control of weighted stage losses also implies Mazur's criterion. -/
theorem dropSchedule_upperDensity_one
    (lossBound : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ∃ S : DropSchedule X, (S.loss : ℝ) ≤ ε * X) :
    Wave3.DensityAmplification.upperNaturalDensity (Basin 1) = 1 := by
  apply dropSchedule_exact_upperDensity_one
  intro ε hε
  apply (lossBound ε hε).mono
  rintro X ⟨S,hS⟩
  exact ⟨S, (show (S.missed.card : ℝ) ≤ S.loss by exact_mod_cast missed_card_le_loss S).trans hS⟩

theorem dropSchedule_implies_conjecture (hM : HasPositiveLowerDensityPredecessors)
    (lossBound : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ∃ S : DropSchedule X, (S.loss : ℝ) ≤ ε * X) : Conjecture :=
  (mazur_reduction_conjecture_iff_upperDensity_one hM).2 (dropSchedule_upperDensity_one lossBound)

/-- Fix all clocks, drop thresholds and reverse banks before selecting any cutoffs.
The sole forward estimate is then a count involving only those finite searches. -/
theorem firstPassage_transfer (hM : HasPositiveLowerDensityPredecessors)
    (next : ℕ → ℕ) (smaller : ∀ X, 32767 < X → next X < X)
    (budget threshold : ℕ → ℕ → ℕ) (bank : ℕ → Finset ℕ)
    (known : ∀ X y, y ∈ bank X → ∃ t, iter t y = 1)
    (lossBound : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ((firstPassageSchedule next smaller budget threshold bank known X).loss : ℝ) ≤ ε * X) :
    Conjecture :=
  dropSchedule_implies_conjecture hM fun ε hε =>
    (lossBound ε hε).mono fun X hX => ⟨firstPassageSchedule next smaller budget threshold bank known X, hX⟩

/-- The fixed first-passage rules may instead be analyzed using the exact
number of starts which exhaust a budget before obtaining a certificate. -/
theorem firstPassage_exact_transfer (hM : HasPositiveLowerDensityPredecessors)
    (next : ℕ → ℕ) (smaller : ∀ X, 32767 < X → next X < X)
    (budget threshold : ℕ → ℕ → ℕ) (bank : ℕ → Finset ℕ)
    (known : ∀ X y, y ∈ bank X → ∃ t, iter t y = 1)
    (misses : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ((firstPassageSchedule next smaller budget threshold bank known X).missed.card : ℝ) ≤ ε*X) :
    Conjecture :=
  (mazur_reduction_conjecture_iff_upperDensity_one hM).2
    (dropSchedule_exact_upperDensity_one fun ε hε => (misses ε hε).mono
      fun X hX => ⟨firstPassageSchedule next smaller budget threshold bank known X,hX⟩)

/-- A comparison dynamical system with a fixed trap just above the floor. -/
def floorTrap (B n : ℕ) : ℕ := if n ≤ B then 1 else B+1

/-- Every moving threshold is met eventually in one step, and the whole floor
reaches one. Yet the set reaching that floor has natural density zero. -/
theorem moving_threshold_fixed_floor_countermodel (B : ℕ) :
    (∀ n ≤ B, floorTrap B n = 1) ∧
    (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      ∀ᶠ n in atTop, (floorTrap B n : ℝ) < f n) ∧
    HasNaturalDensity {n | ∃ t : ℕ, (floorTrap B)^[t] n ≤ B} 0 := by
  refine ⟨fun n hn => by simp [floorTrap, hn], ?_, ?_⟩
  · intro f hf
    filter_upwards [tendsto_atTop.1 hf ((B : ℝ) + 2)] with n hn
    have bound : floorTrap B n ≤ B+1 := by unfold floorTrap; split <;> omega
    have hb : (floorTrap B n : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast bound
    linarith
  · have eq : {n | ∃ t : ℕ, (floorTrap B)^[t] n ≤ B} = (Finset.range (B+1) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨t, ht⟩
        by_contra! hn
        have high (j : ℕ) : B < (floorTrap B)^[j] n := by
          induction j with
          | zero => exact hn
          | succ j ih => simp [Function.iterate_succ_apply', floorTrap, Nat.not_le_of_lt ih]
        exact (high t).not_ge ht
      · exact fun hn => ⟨0, hn⟩
    rw [eq]
    exact HasNaturalDensity.of_finset _

end Transfer

/-! ## Proposition 1.17 and its distributional consequences -/

/-- The renewal Laplace transform is smaller than every inverse power,
uniformly over all primitive characters of even conductor. -/
theorem whiteVisitEstimate_unconditional (A : ℕ) : WhiteVisitEstimate A := by
  let q := ((10:ℝ)^A)⁻¹
  have hq : 0<q := by dsimp [q]; positivity
  obtain ⟨ε, hε, hsmall, rows⟩ := deepRowBound_exists ((q/2)/2000) (by positivity)
  exact whiteVisitEstimate_of_blocks A hε
    (tenthBlockBound_of_deep hε hsmall hq (deepTriangleBound_of_rows hε hsmall (by positivity) rows))

/-- Tao's Proposition 1.17 for the finite Syracuse offset law. -/
theorem tao_prop_1_17 (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ C * (k:ℝ)^(-(A:ℝ)) :=
  tao_prop_1_17_of_white_visits A (whiteVisitEstimate_unconditional A)

/-- The same conclusion for positive real exponents. -/
theorem tao_prop_1_17_real (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ C * (k:ℝ)^(-A) := by
  obtain ⟨C, hC, h⟩ := tao_prop_1_17 ⌈A⌉₊
  refine ⟨C, hC, fun k hk ξ hξ ↦ (h k hk ξ hξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hk) (neg_le_neg (Nat.le_ceil A))) hC.le

/-- Averaging the newest ternary digit costs a superpolynomially small
counting ℓ² error. The conversion to total variation displays its dimension factor. -/
theorem tao_prop_1_17_last_digit (A : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ k : ℕ,
    let D := C*((k+1:ℕ):ℝ)^(-(A:ℝ))
    (∑ x, ‖lastDigitError k (syrMass (k+1)) x‖^2) ≤ (2/3:ℝ)*D^2 ∧
    (∑ x, ‖lastDigitError k (syrMass (k+1)) x‖)/2 ≤ Real.sqrt ((3:ℝ)^k*2*D^2)/2 := by
  obtain ⟨C, hC, h⟩ := tao_prop_1_17 A
  exact ⟨C, hC, fun k ↦ syr_last_digit_bounds k (h (k+1) (by omega))⟩

private theorem syr_fourier_multiple_three (k : ℕ) (z : ZMod (3^k)) :
    fourierCoeff _ (syrMass (k+1)) (3*(z.val : ZMod (3^(k+1)))) =
      fourierCoeff _ (syrMass k) z := by
  classical
  have char (x : ZMod (3^(k+1))) :
      eMod _ (3*(z.val : ZMod (3^(k+1)))*x) = eMod _ (z*syrProj k x) := by
    have hx : syrProj k x = (x.val : ZMod (3^k)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    simpa only [hx, mul_right_comm (3:ZMod (3^(k+1))) x, mul_comm z] using eMod_three_lift k x z
  have mass (y : ZMod (3^k)) :
      (∑ x with syrProj k x = y, syrMass (k+1) x) = syrMass k y := by
    rw [Finset.sum_filter]
    have H := congrArg (fun r : ℝ ↦ (r : ℂ)) (syrLaw_proj k y)
    simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, syrMass] using H
  unfold fourierCoeff
  simp only [char]
  rw [← Finset.sum_fiberwise Finset.univ (syrProj k)
    (fun x ↦ syrMass (k+1) x * eMod _ (z*syrProj k x))]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mass y, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])

private theorem cap_above_conductor (h d : ℕ) (D : ℝ)
    (cap : ∀ t, h < t → ∀ z : ZMod (3^t), IsUnit z → ‖fourierCoeff _ (syrMass t) z‖ ≤ D)
    (ξ : ZMod (3^(h+d))) (high : ¬3^d ∣ ξ.val) : ‖fourierCoeff _ (syrMass _) ξ‖ ≤ D := by
  induction d with
  | zero => simp at high
  | succ d ih =>
    change ZMod (3^(h+d+1)) at ξ
    by_cases hu : IsUnit ξ
    · exact cap _ (by omega) ξ hu
    obtain ⟨t,ht⟩ := not_not.mp (fun h₀ ↦ hu ((unit_iff_three_not_dvd (h+d) ξ).mpr h₀))
    have hlt := ξ.val_lt
    rw [ht, pow_succ'] at hlt
    have ht' : t < 3^(h+d) := Nat.lt_of_mul_lt_mul_left hlt
    let z : ZMod (3^(h+d)) := t
    have hv : z.val = t := ZMod.val_natCast_of_lt ht'
    have he : ξ = 3*(z.val : ZMod (3^(h+d+1))) := by
      rw [hv, ← ZMod.natCast_zmod_val ξ, ht, Nat.cast_mul, Nat.cast_ofNat]
    change ‖fourierCoeff (3^(h+d+1)) (syrMass (h+d+1)) ξ‖ ≤ D
    rw [he, syr_fourier_multiple_three (h+d) z]
    apply ih z
    rw [hv]
    intro h₁
    apply high
    rw [ht, pow_succ']
    exact Nat.mul_dvd_mul_left _ h₁

/-- Unweighted counting ℓ² error of the raw Syracuse law against additive Haar.
At conductor h+d the low characters cost at most 3^(-d), and every high
character descends to a primitive character of conductor greater than h. -/
theorem tao_prop_1_17_haar_l2 (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h d : ℕ), 1 ≤ h →
      (∑ x : ZMod (3^(h+d)), (syrLaw (h+d) x - (1:ℝ)/3^(h+d))^2) ≤
        (1:ℝ)/3^d + (C*(h:ℝ)^(-(A:ℝ)))^2 := by
  classical
  obtain ⟨C,hC,cap⟩ := tao_prop_1_17 A
  refine ⟨C,hC,?_⟩
  intro h d hh
  let k := h+d
  let D := C*(h:ℝ)^(-(A:ℝ))
  let F (x : ZMod (3^k)) := ‖fourierCoeff _ (syrMass k) x‖^2
  let low (x : ZMod (3^k)) := 3^d ∣ x.val
  have ones (ξ : ZMod (3^k)) : F ξ ≤ 1 := by
    have H : ‖fourierCoeff _ (syrMass k) ξ‖ ≤ 1 := calc
      _ ≤ ∑ x, ‖syrMass k x * eMod _ (ξ*x)‖ := norm_sum_le ..
      _ = 1 := by simp [syrMass, Real.norm_eq_abs, abs_of_nonneg (syrLaw_nonneg _ _), syrLaw_sum_one]
    simpa only [F, one_pow] using pow_le_pow_left₀ (norm_nonneg _) H 2
  have highs (ξ : ZMod (3^k)) (hx : ¬low ξ) : F ξ ≤ D^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply cap_above_conductor h d D _ ξ hx
    intro t ht z hz
    refine (cap t (by omega) z hz).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<h by omega))
      (by exact_mod_cast ht.le) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have cardLow : (Finset.univ.filter low).card ≤ 3^h := by
    rw [← Finset.card_range (3^h)]
    apply Finset.card_le_card_of_injOn (fun x ↦ x.val / 3^d)
    · intro x _
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      simpa only [k, pow_add] using x.val_lt
    · intro x hx y hy he
      apply ZMod.val_injective (3^k)
      have hxd := Nat.div_mul_cancel ((Finset.mem_filter.mp hx).2 : 3^d ∣ x.val)
      have hyd := Nat.div_mul_cancel ((Finset.mem_filter.mp hy).2 : 3^d ∣ y.val)
      exact hxd.symm.trans ((congrArg (· * 3^d) he).trans hyd)
  have E : ∑ x, F x ≤ (3:ℝ)^h + (3:ℝ)^k*D^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ low]
    apply add_le_add
    · calc
        _ ≤ ∑ _x ∈ Finset.univ.filter low, (1:ℝ) := Finset.sum_le_sum (fun x _ ↦ ones x)
        _ = ((Finset.univ.filter low).card:ℝ) := by simp
        _ ≤ (3:ℝ)^h := by exact_mod_cast cardLow
    · calc
        _ ≤ ∑ _x ∈ Finset.univ.filter (fun x ↦ ¬low x), D^2 :=
          Finset.sum_le_sum (fun x hx ↦ highs x (Finset.mem_filter.mp hx).2)
        _ ≤ ∑ _x : ZMod (3^k), D^2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset ..) (fun _ _ _ ↦ sq_nonneg _)
        _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  change (∑ x : ZMod (3^k), (syrLaw k x - 1/3^k)^2) ≤ 1/3^d + D^2
  have pl := plancherel_zmod (3^k) (syrMass k)
  change (∑ x, F x) = _ at pl
  simp only [Nat.cast_pow, Nat.cast_ofNat, syrMass, Complex.norm_real, Real.norm_eq_abs, sq_abs] at pl
  have dev : (∑ x, (syrLaw k x - 1/(3:ℝ)^k)^2) =
      (∑ x, (syrLaw k x)^2) - 1/(3:ℝ)^k := by
    have he (x : ZMod (3^k)) : (syrLaw k x-1/(3:ℝ)^k)^2 =
        (syrLaw k x)^2 - (2/3^k)*syrLaw k x + (1/3^k)^2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      syrLaw_sum_one, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  rw [dev]
  have N : (0:ℝ) < 3^k := by positivity
  apply le_of_mul_le_mul_left (a := (3:ℝ)^k) _ N
  rw [mul_sub, ← pl, mul_add]
  have eq : (3:ℝ)^k * (1/3^d) = 3^h := by dsimp [k]; rw [pow_add]; field_simp
  rw [eq]
  linarith [show 0 ≤ (3:ℝ)^k*(1/3^k) by positivity]

/-- The least nonnegative lift from modulus 3ᵏ to modulus 3ᵏ⁺¹. -/
def lowerDigitEmbedding (k : ℕ) : ZMod (3^k) ↪ ZMod (3^(k+1)) where
  toFun x := x.val
  inj' := fun _ _ h ↦ by simpa using congrArg (syrProj k) h

/-- Uniform law on the consecutive representatives 0 through 3ᵏ−1. -/
def lowerDigitShift (k : ℕ) (x : ZMod (3^(k+1))) : ℂ :=
  if x ∈ Finset.univ.map (lowerDigitEmbedding k) then ((3:ℂ)^k)⁻¹ else 0

private theorem lowerDigitShift_test (k : ℕ) (f : ZMod (3^(k+1)) → ℂ) :
    (∑ x, lowerDigitShift k x * f x) = ((3:ℂ)^k)⁻¹ *
      ∑ r : ZMod (3^k), f (r.val : ZMod (3^(k+1))) := by
  simp only [lowerDigitShift, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_map, Finset.mul_sum]
  rfl

private theorem lowerDigitShift_energy (k : ℕ) :
    (3:ℝ)^(k+1) * ∑ x, ‖lowerDigitShift k x‖^2 = 3 := by
  simp only [lowerDigitShift, apply_ite, norm_inv, norm_pow, Complex.norm_ofNat,
    norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_map,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ]
  field_simp

private theorem lowerDigitShift_haar (k : ℕ) (x : ZMod (3^(k+1))) :
    zmodConv _ (zmodConv _ (syrMass (k+1)) (lowerDigitShift k))
      (cyclicUniform _ (3^k)) x = ((3:ℂ)^(k+1))⁻¹ := by
  classical
  let μ := zmodConv _ (syrMass (k+1)) (lowerDigitShift k)
  have hshift (t : ℕ) (ht : t < 3^k) :
      fourierCoeff _ (lowerDigitShift k) (3*(t : ZMod (3^(k+1)))) =
        if t=0 then 1 else 0 := by
    have ht' : t < 3^(k+1) := ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have tv := ZMod.val_natCast_of_lt ht'
    rw [fourierCoeff, lowerDigitShift_test]
    simp only [eMod_three_lift, tv, eMod_orthogonality, mul_ite, mul_zero]
    by_cases he : t=0
    · simp [he]
    · have hn : (t : ZMod (3^k)) ≠ 0 := by
        intro hv
        have := congrArg ZMod.val hv
        simp [ZMod.val_natCast_of_lt ht, he] at this
      simp [hn, he]
  have coeff (ξ : ZMod (3^(k+1))) :
      fourierCoeff _ (zmodConv _ μ (cyclicUniform _ (3^k))) ξ = if ξ=0 then 1 else 0 := by
    rw [fourier_conv, fourier_cyclicUniform_three (k+1) k (by omega)]
    simp only [Nat.add_sub_cancel_left, pow_one, μ, fourier_conv]
    by_cases hz : ξ=0
    · subst ξ
      have hs := hshift 0 (by positivity)
      simp only [Nat.cast_zero, mul_zero, ite_true] at hs
      rw [hs, fourierCoeff_zero]
      have hμ := congrArg (fun r : ℝ ↦ (r:ℂ)) (syrLaw_sum_one (k+1))
      simpa [syrMass] using hμ
    · rw [ite_eq_right hz]
      by_cases hd : 3 ∣ ξ.val
      · obtain ⟨t, ht⟩ := hd
        have hlt := ξ.val_lt
        rw [ht, pow_succ'] at hlt
        have et : ξ = 3*(t : ZMod (3^(k+1))) := by
          rw [← ZMod.natCast_zmod_val ξ, ht, Nat.cast_mul, Nat.cast_ofNat]
        have tn : t ≠ 0 := by rintro rfl; simp [et] at hz
        rw [ite_eq_left (show 3 ∣ ξ.val from ⟨t, ht⟩), et,
          hshift t (Nat.lt_of_mul_lt_mul_left hlt), ite_eq_right tn]
        ring
      · simp [hd]
  change zmodConv _ μ (cyclicUniform _ (3^k)) x = _
  rw [fourier_inversion _ (zmodConv _ μ (cyclicUniform _ (3^k))) x]
  simp [coeff, ite_mul]

/-- After adding an independent uniform lower-digit shift, the entire law
approaches additive Haar in total variation faster than every inverse power. -/
theorem tao_prop_1_17_shifted_tv (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    (∑ x, ‖zmodConv _ (syrMass (k+1)) (lowerDigitShift k) x - ((3:ℂ)^(k+1))⁻¹‖)/2 ≤
      (Real.sqrt 3 / 2) * (C * ((k+1:ℕ):ℝ)^(-(A:ℝ))) := by
  obtain ⟨C,hC,cap⟩ := tao_prop_1_17 A
  refine ⟨C,hC,fun k ↦ ?_⟩
  have bound := convolution_last_digit_tv k (lowerDigitShift k) (cap (k+1) (by omega))
  simp only [lastDigitError, lowerDigitShift_haar, lowerDigitShift_energy] at bound
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at bound
  linarith

/-! ## Axiom audit -/

#print axioms fair_binomial_atom_le
#print axioms whiteLaplace_step
#print axioms whiteLaplace_first_mark
#print axioms firstMark_joint_pgf
#print axioms firstMark_joint_tail
#print axioms markedPassage_raw_step
#print axioms markedPassage_after_crossing_tail
#print axioms pairExcess_mass
#print axioms rawCrossing_mass
#print axioms markedEndpoint_mass
#print axioms markedEndpoint_local_bound
#print axioms whiteLaplace_le_count_tail
#print axioms whiteCount_append
#print axioms whiteLaplace_append
#print axioms whiteLaplace_block_le
#print axioms tenthBlockBound_of_quantile
#print axioms whiteLaplace_rpow_of_blocks
#print axioms whiteLaplace_power_of_blocks
#print axioms pairTotal_pgf
#print axioms pairTotal_lower_tail
#print axioms pairTotal_shallow_tail
#print axioms pairExcess_tail
#print axioms pairExcess_tail_sum
#print axioms shortExitMass_paths
#print axioms shortExitMass_by_horizon
#print axioms orderOf_nine_mod_two_pow
#print axioms dyadic_window_sieve
#print axioms markedPassage_overshoot
#print axioms whiteLaplace_marked_passage
#print axioms markedPassage_finset
#print axioms markedPassage_atom_le
#print axioms markedPassage_row_tail
#print axioms markedPassage_row_sieve
#print axioms rowBlackCount_step
#print axioms expectedRowCount_sum
#print axioms expectedRowCount_le
#print axioms black_iff_unique_triangle
#print axioms triangle_separation_ne
#print axioms phase_triangle_shape
#print axioms primitive_triangle_label_ne_zero
#print axioms triangle_first_passage_white
#print axioms triangle_height_budget
#print axioms black_above_top_witness
#print axioms black_above_top_count
#print axioms black_above_top_window
#print axioms deepRowBound_exists
#print axioms triangle_short_white_exit
#print axioms triangle_white_probability
#print axioms whiteVisitEstimate_of_blocks
#print axioms primitive_fourier_of_white_rpow
#print axioms tao_prop_1_17_of_white_visits
#print axioms primitive_fourier_of_block_contraction
#print axioms last_digit_energy
#print axioms syr_last_digit_bounds
#print axioms convolution_last_digit_tv
#print axioms syr_bottom_digit
#print axioms syr_haar_tv_floors
#print axioms whiteHitMass_antitone
#print axioms whiteHitMass_laplace
#print axioms white_origin_mass
#print axioms shallow_triangle_white_mass
#print axioms whiteLaplace_stopped_window
#print axioms markedPassage_timeout
#print axioms slab_mark_supply
#print axioms slab_mark_supply_asymptotic
#print axioms slab_mark_accounting
#print axioms whiteLaplace_slab_bound
#print axioms deepTriangleBound_of_rows
#print axioms tenthBlockBound_of_deep
#print axioms one_white_in_block
#print axioms primitive_fourier_power_decay
#print axioms firstVisitTime_spec
#print axioms residue_meeting_count
#print axioms dropLeg_count
#print axioms outside_basin_mem_missed
#print axioms missed_card_le_loss
#print axioms dropSchedule_count
#print axioms dropSchedule_exact_upperDensity_one
#print axioms dropSchedule_upperDensity_one
#print axioms dropSchedule_implies_conjecture
#print axioms firstPassage_transfer
#print axioms firstPassage_exact_transfer
#print axioms moving_threshold_fixed_floor_countermodel
#print axioms whiteVisitEstimate_unconditional
#print axioms tao_prop_1_17
#print axioms tao_prop_1_17_real
#print axioms tao_prop_1_17_last_digit
#print axioms tao_prop_1_17_haar_l2
#print axioms tao_prop_1_17_shifted_tv

end
end Collatz.Wave5
