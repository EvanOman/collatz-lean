import Collatz.Wave5.TaoProp117AndTransfer
import Collatz.Wave5.Wave5RedTeam
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Fine-scale Syracuse mixing and signed integer meetings

`tao_prop_1_14` bounds the full ℓ¹ distance between the original Syracuse law and
the uniform lift of its coarse marginal. Fixed-total geometric slices expose the
collision-energy identity. The proof for the full law exposes finitely many fair
bits and bounds the contribution of colliding integer lifts in each mark count.

The integer results give signed meeting witnesses, permanent aliases against
certified backward banks, and a larger explicit exponent for ordinary predecessors.
-/

namespace Collatz.Wave6.FineScale
noncomputable section
open Collatz.Theory Collatz.Wave5
open scoped BigOperators

/-- The chronological Syracuse offset after clearing and restoring its dyadic denominator. -/
def prefixPoint (n : ℕ) (as : List ℕ) : ZMod (3^n) :=
  (syrInvTwo n : ZMod (3^n))^as.sum * (syrOffset as : ZMod (3^n))

private theorem prefix_inv_cancel (n a : ℕ) :
    (syrInvTwo n : ZMod (3^n))^a * (2 : ZMod (3^n))^a = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff (syrInvTwo n * 2) 1 (3^n)).mpr (syrInvTwo_spec n)
  rw [← mul_pow]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, one_pow]

private theorem prefix_residueSum (n : ℕ) (as : List ℕ) :
    (syrResidueSum (syrInvTwo n) as : ZMod (3^n)) = prefixPoint n as := by
  induction as with
  | nil => simp [syrResidueSum, prefixPoint, syrOffset]
  | cons a as ih =>
    simp only [syrResidueSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ih, prefixPoint, syrOffset, List.sum_cons, pow_add]
    have h := prefix_inv_cancel n a
    linear_combination -(syrInvTwo n : ZMod (3^n)) ^ as.sum * (syrOffset as : ZMod (3^n)) * h

/-- A prefix of fixed length and total translates a deterministic dilation of the tail. -/
theorem prefixFold_eq (n : ℕ) (as : List ℕ) (x : ZMod (3^n)) :
    as.foldl (fun y a => ((2 : ZMod (3^n))⁻¹)^a * (3*y+1)) x =
      3^as.length * (syrInvTwo n : ZMod (3^n))^as.sum * x + prefixPoint n as := by
  rw [syrFold_eq_residueSum, prefix_residueSum, syrInvTwo_cast]

private theorem prefix_odd {a : ℕ} (as : List ℕ) (ha : 0 < a) :
    syrOffset (a :: as) % 2 = 1 := by
  have h₃ : 3^as.length % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h₂ : 2^a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  rw [syrOffset, Nat.add_mod, Nat.mul_mod, h₃, h₂]
  simp

private theorem odd_factor_exp_eq {a b u v : ℕ} (hu : u%2 = 1) (hv : v%2 = 1)
    (h : 2^a*u = 2^b*v) : a = b := by
  have pu := padicVal_eq_of_factor (by decide : 2 ≤ 2)
    (Nat.mul_pos (by positivity : 0 < 2^a) (by omega : 0 < u)) rfl (by omega : ¬2 ∣ u)
  have pv := padicVal_eq_of_factor (by decide : 2 ≤ 2)
    (Nat.mul_pos (by positivity : 0 < 2^b) (by omega : 0 < v)) rfl (by omega : ¬2 ∣ v)
  rw [h] at pu
  exact pu.symm.trans pv

private theorem fixed_sum_numerator_inj {as bs : List ℕ}
    (ha : ∀ a ∈ as, 0 < a) (hb : ∀ b ∈ bs, 0 < b)
    (hlen : as.length = bs.length) (hsum : as.sum = bs.sum)
    (he : syrOffset as = syrOffset bs) : as = bs := by
  induction as generalizing bs with
  | nil => simpa using hlen.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hmul : 2^a * syrOffset as = 2^b * syrOffset bs := by
        simpa only [syrOffset, hlen', Nat.add_right_inj] using he
      have ha' : ∀ t ∈ as, 0 < t := fun t ht ↦ ha t (List.mem_cons_of_mem _ ht)
      have hb' : ∀ t ∈ bs, 0 < t := fun t ht ↦ hb t (List.mem_cons_of_mem _ ht)
      have hab : a = b := by
        cases as with
        | nil => cases bs <;> simp_all
        | cons x xs =>
          cases bs with
          | nil => simp at hlen'
          | cons y ys =>
            exact odd_factor_exp_eq (prefix_odd xs (ha' x (by simp)))
              (prefix_odd ys (hb' y (by simp))) hmul
      subst b
      have hnum := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
      rw [ih ha' hb' hlen' (by simpa only [List.sum_cons, Nat.add_right_inj] using hsum) hnum]

/-- Tao v7 Lemma 6.2 for positive waits.  The dyadic offset uniquely determines the
wait word when its length is fixed. -/
theorem dyadicOffset_inj {as bs : List ℕ}
    (ha : ∀ a ∈ as, 0 < a) (hb : ∀ b ∈ bs, 0 < b) (hlen : as.length = bs.length)
    (he : (syrOffset as : ℚ) / 2^as.sum = (syrOffset bs : ℚ) / 2^bs.sum) :
    as = bs := by
  have hn : syrOffset as * 2^bs.sum = syrOffset bs * 2^as.sum := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hsum : bs.sum = as.sum := by
    cases as with
    | nil => cases bs <;> simp_all
    | cons a as =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        apply odd_factor_exp_eq (prefix_odd as (ha a (by simp))) (prefix_odd bs (hb b (by simp)))
        simpa only [mul_comm] using hn
  rw [hsum] at hn
  exact fixed_sum_numerator_inj ha hb hlen hsum.symm
    ((Nat.mul_right_cancel (by positivity : 0 < 2^as.sum)) hn)

/-- At a common denominator and fixed length, no wrap of either integer numerator
suffices for separation modulo the terminal power of three. -/
theorem prefixPoint_inj {n : ℕ} {as bs : List ℕ}
    (ha : ∀ a ∈ as, 0 < a) (hb : ∀ b ∈ bs, 0 < b) (hlen : as.length = bs.length)
    (hsum : as.sum = bs.sum) (hwa : syrOffset as < 3^n) (hwb : syrOffset bs < 3^n)
    (he : prefixPoint n as = prefixPoint n bs) : as = bs := by
  simp only [prefixPoint, ← hsum] at he
  have hd := congrArg (fun z : ZMod (3^n) ↦ (2 : ZMod (3^n))^as.sum*z) he
  have hc := (mul_comm ((2 : ZMod (3^n))^as.sum)
    ((syrInvTwo n : ZMod (3^n))^as.sum)).trans (prefix_inv_cancel n as.sum)
  simp only [← mul_assoc, hc, one_mul] at hd
  have hv := congrArg ZMod.val hd
  rw [ZMod.val_natCast_of_lt hwa, ZMod.val_natCast_of_lt hwb] at hv
  exact fixed_sum_numerator_inj ha hb hlen hsum hv

/-- Product probability of a positive geometric wait word. -/
def wordMass (as : List ℕ) : ℝ := (1/2 : ℝ)^as.sum

private def realOffset (as : List ℕ) : ℝ := (syrOffset as : ℝ) * wordMass as

private def waitBox (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r+1 => (waitBox B r ×ˢ Finset.range B).image (fun p ↦ p.1 ++ [p.2+1])

private theorem mem_waitBox {B : ℕ} (as : List ℕ) (h : ∀ a ∈ as, 0 < a ∧ a ≤ B) :
    as ∈ waitBox B as.length := by
  induction as using List.reverseRecOn with
  | nil => simp [waitBox]
  | append_singleton as a ih =>
    have ha := h a (by simp)
    have has := ih (fun t ht ↦ h t (by simp [ht]))
    simp only [List.length_append, List.length_singleton, waitBox, Finset.mem_image,
      Finset.mem_product, Finset.mem_range]
    exact ⟨(as,a-1), ⟨has, by simp only; omega⟩, by simp [show a-1+1=a by omega]⟩

private theorem waitBox_sum (B r : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ waitBox B (r+1), f w =
      ∑ w ∈ waitBox B r, ∑ i ∈ Finset.range B, f (w ++ [i+1]) := by
  rw [waitBox, Finset.sum_image, Finset.sum_product]
  intro p _ q _ he
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq, Nat.add_left_inj, List.reverse_inj] at hr
  exact Prod.ext hr.2 hr.1

private theorem geom_caps (B : ℕ) :
    (∑ i ∈ Finset.range B, (1/2 : ℝ)^(i+1)) ≤ 1 ∧
    (∑ i ∈ Finset.range B, ((1/2 : ℝ)^(i+1))^2) ≤ 1/3 := by
  have eqn (q : ℝ) : (∑ i ∈ Finset.range B, q^(i+1)) * (1-q) = q*(1-q^B) := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ q B]
      ring
  have hhalf := eqn (1/2)
  have hquarter := eqn (1/4)
  have sq (i : ℕ) : ((1/2 : ℝ)^(i+1))^2 = (1/4 : ℝ)^(i+1) := by
    rw [pow_right_comm]; norm_num
  simp_rw [sq]
  exact ⟨by linarith [show (0:ℝ) ≤ (1/2)^B by positivity],
    by linarith [show (0:ℝ) ≤ (1/4)^B by positivity]⟩

private theorem snoc_num (as : List ℕ) (a : ℕ) :
    syrOffset (as ++ [a]) = 3*syrOffset as + 2^as.sum := by
  induction as with
  | nil => simp [syrOffset]
  | cons b bs ih =>
    simp only [List.cons_append, syrOffset, List.length_append, List.length_singleton, ih,
      List.sum_cons, pow_add, pow_one]
    ring

private theorem snoc_mass (as : List ℕ) (a : ℕ) :
    wordMass (as ++ [a]) = wordMass as * (1/2 : ℝ)^a := by
  simp [wordMass, pow_add]

private theorem snoc_realOffset (as : List ℕ) (a : ℕ) :
    realOffset (as ++ [a]) = (3*realOffset as + 1) * (1/2 : ℝ)^a := by
  have h : (2 : ℝ)^as.sum * wordMass as = 1 := by
    rw [wordMass, ← mul_pow]; norm_num
  simp only [realOffset, snoc_num, snoc_mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow]
  linear_combination (1/2 : ℝ)^a * h

private theorem box_moment (B r : ℕ) :
    (∑ w ∈ waitBox B r, wordMass w) ≤ 1 ∧
    (∑ w ∈ waitBox B r, wordMass w * realOffset w) ≤ (r : ℝ)/3 := by
  induction r with
  | zero => simp [waitBox, wordMass, realOffset, syrOffset]
  | succ r ih =>
    constructor
    · rw [waitBox_sum]
      refine le_trans (Finset.sum_le_sum (fun w _ ↦ ?_)) ih.1
      simp_rw [snoc_mass]
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by unfold wordMass; positivity) (geom_caps B).1
    · rw [waitBox_sum]
      calc
        _ ≤ ∑ w ∈ waitBox B r, (wordMass w*realOffset w + wordMass w/3) := by
          apply Finset.sum_le_sum
          intro w _
          have fact (i : ℕ) : wordMass (w ++ [i+1])*realOffset (w ++ [i+1]) =
              (wordMass w*(3*realOffset w+1))*((1/2 : ℝ)^(i+1))^2 := by
            rw [snoc_mass, snoc_realOffset]; ring
          simp_rw [fact]
          rw [← Finset.mul_sum]
          have hh := mul_le_mul_of_nonneg_left (geom_caps B).2
            (show 0 ≤ wordMass w*(3*realOffset w+1) by unfold realOffset wordMass; positivity)
          linarith
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]
          push_cast
          linarith [ih.1, ih.2]

/-- The first-moment bound for any finite event of length-`r` geometric words.
Each fresh wait multiplies the real affine numerator `3x+1` by a factor of mean `1/3`. -/
theorem prefix_first_moment (S : Finset (List ℕ)) (r B : ℕ)
    (hlen : ∀ w ∈ S, w.length = r) (hw : ∀ w ∈ S, ∀ a ∈ w, 0 < a ∧ a ≤ B) :
    (∑ w ∈ S, wordMass w * ((syrOffset w : ℝ) * wordMass w)) ≤ (r : ℝ)/3 := by
  apply le_trans _ (box_moment B r).2
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w h
    simpa only [hlen w h] using mem_waitBox w (hw w h)
  · intro w _ _
    unfold wordMass
    positivity

/-- Unconditional bound for the discarded wrap events. When every retained word has
total at most `L`, the loss per length is at most `(r/3) 2^L / 3^n`. -/
theorem prefix_wrap_loss (S : Finset (List ℕ)) (n r L : ℕ)
    (hlen : ∀ w ∈ S, w.length = r) (hp : ∀ w ∈ S, ∀ a ∈ w, 0 < a)
    (hsum : ∀ w ∈ S, w.sum ≤ L) (hwrap : ∀ w ∈ S, 3^n ≤ syrOffset w) :
    ((3:ℝ)^n * (1/2 : ℝ)^L) * (∑ w ∈ S, wordMass w) ≤ (r : ℝ)/3 := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun w hw ↦ ?_))
    (prefix_first_moment S r L hlen
      (fun w hw a ha ↦ ⟨hp w hw a ha, (List.le_sum_of_mem ha).trans (hsum w hw)⟩))
  rw [mul_comm (wordMass w)]
  apply mul_le_mul_of_nonneg_right _ (by unfold wordMass; positivity)
  apply mul_le_mul (by exact_mod_cast hwrap w hw) _ (by positivity) (by positivity)
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (hsum w hw)

/-- The half-ℓ¹ oscillation under resampling all digits above precision `m`. -/
def fineTV (n m : ℕ) (μ : ZMod (3^n) → ℂ) : ℝ :=
  (∑ x, ‖μ x - zmodConv _ μ (cyclicUniform _ (3^m)) x‖) / 2

/-- Counting-measure pushforward of a finite complex mass function. -/
def pushMass {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (p : α → ℂ) (y : β) : ℂ :=
  ∑ x, if f x = y then p x else 0

theorem pushMass_test {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : α → ℂ) (g : β → ℂ) :
    ∑ y, pushMass f p y * g y = ∑ x, p x * g (f x) := by
  classical
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem syr_geometric_stationary (n : ℕ) (f : ZMod (3^n) → ℂ) :
    (∑' a : ℕ, (1/2 : ℂ)^(a+1) *
      ∑ x, syrMass n x * f (((2 : ZMod (3^n))⁻¹)^(a+1)*(3*x+1))) =
      ∑ x, syrMass n x * f x := by
  have inv (k : ℕ) : (2 : ZMod (3^k)) * (2 : ZMod (3^k))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right k)
  have qmap : syrProj n ((2 : ZMod (3^(n+1)))⁻¹) = (2 : ZMod (3^n))⁻¹ := by
    apply left_inv_eq_right_inv (a := (2 : ZMod (3^n)))
    · have h := congrArg (syrProj n) (inv (n+1))
      simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
    · exact inv n
  have proj : pushMass (syrProj n) (syrMass (n+1)) = syrMass n := by
    funext y
    simpa only [pushMass, syrMass, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero] using
      congrArg (fun a : ℝ ↦ (a : ℂ)) (syrLaw_proj n y)
  have hm := geometricOrbitMean_map (syrProj n) (2 : ZMod (3^(n+1)))⁻¹ (n+1) f
  rw [qmap, geometricOrbitMean_syrLaw, ← pushMass_test, proj] at hm
  simpa only [geometricOrbitMean, geometricOrbitMean_syrLaw, syrMass] using hm.symm

/-- The exact Syracuse law at fixed modulus is invariant under a fair binary affine step. -/
theorem syr_binary_stationary (n : ℕ) (f : ZMod (3^n) → ℂ) :
    (∑ x, syrMass n x * f x) =
      (1/2:ℂ) * (∑ x, syrMass n x * f ((2:ZMod (3^n))⁻¹*x)) +
      (1/2:ℂ) * (∑ x, syrMass n x * f ((2:ZMod (3^n))⁻¹*(3*x+1))) := by
  let q := (2 : ZMod (3^n))⁻¹
  let H (g : ZMod (3^n) → ℂ) (a : ℕ) := (1/2 : ℂ)^(a+1) *
    ∑ x, syrMass n x * g (q^(a+1)*(3*x+1))
  have sm : Summable (H f) := by
    have h := hasSum_sum (s := Finset.univ) (fun (x : ZMod (3^n)) (_ : x ∈ Finset.univ) ↦
      (syrKernel_hasSum_test n x f).mul_left (syrMass n x))
    apply h.summable.congr
    intro a
    simp only [H, q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have shifted (a : ℕ) : H f (a+1) = (1/2:ℂ) * H (fun x ↦ f (q*x)) a := by
    simp only [H, pow_succ' q (a+1), mul_assoc]
    rw [pow_succ' (1/2:ℂ) (a+1), mul_assoc]
  calc
    _ = ∑' a, H f a := (syr_geometric_stationary n f).symm
    _ = H f 0 + ∑' a, H f (a+1) := sm.tsum_eq_zero_add
    _ = H f 0 + (1/2:ℂ) * ∑' a, H (fun x ↦ f (q*x)) a := by
      simp_rw [shifted]
      rw [tsum_mul_left]
    _ = _ := by
      rw [show (∑' a, H (fun x ↦ f (q*x)) a) = _ from
        syr_geometric_stationary n (fun x ↦ f (q*x))]
      simp only [H, q, Nat.zero_add, pow_one, add_comm]

/-- The exact primitive-and-imprimitive Fourier energy removed by coarse averaging. -/
theorem fine_energy (n m : ℕ) (hm : m ≤ n) (μ : ZMod (3^n) → ℂ) :
    (3:ℝ)^n * ∑ x, ‖μ x - zmodConv _ μ (cyclicUniform _ (3^m)) x‖^2 =
    ∑ ξ : ZMod (3^n) with ¬3^(n-m) ∣ ξ.val, ‖fourierCoeff _ μ ξ‖^2 := by
  let δ (x : ZMod (3^n)) := μ x - zmodConv _ μ (cyclicUniform _ (3^m)) x
  have coeff (ξ : ZMod (3^n)) :
      fourierCoeff _ δ ξ = if 3^(n-m) ∣ ξ.val then 0 else fourierCoeff _ μ ξ := by
    have he : fourierCoeff _ δ ξ = fourierCoeff _ μ ξ -
        fourierCoeff _ (zmodConv _ μ (cyclicUniform _ (3^m))) ξ := by
      simp only [δ, fourierCoeff, sub_mul, Finset.sum_sub_distrib]
    rw [he, fourier_conv, fourier_cyclicUniform_three _ _ hm]
    split_ifs <;> simp
  have hp := (plancherel_zmod _ δ).symm
  push_cast at hp
  rw [show (∑ x, ‖μ x - zmodConv _ μ (cyclicUniform _ (3^m)) x‖^2) =
    ∑ x, ‖δ x‖^2 from rfl, hp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [coeff]; split_ifs <;> simp_all

/-- Any independent prefix costs its collision energy in the high-frequency estimate. -/
theorem convolution_fineTV (n m : ℕ) (hm : m ≤ n) (p q : ZMod (3^n) → ℂ) {D : ℝ}
    (cap : ∀ ξ : ZMod (3^n), ¬3^(n-m) ∣ ξ.val → ‖fourierCoeff _ q ξ‖ ≤ D) :
    fineTV n m (zmodConv _ p q) ≤ Real.sqrt (D^2 * ((3:ℝ)^n * ∑ x, ‖p x‖^2)) / 2 := by
  apply div_le_div_of_nonneg_right ((tv_fiber_smoothing_of_fourier n m hm _).trans
    (Real.sqrt_le_sqrt ?_)) (by norm_num)
  calc
    _ ≤ ∑ ξ : ZMod (3^n) with ¬3^(n-m) ∣ ξ.val, D^2 * ‖fourierCoeff _ p ξ‖^2 := by
      apply Finset.sum_le_sum
      intro ξ hξ
      rw [fourier_conv, norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (cap _ (Finset.mem_filter.mp hξ).2) _) (sq_nonneg _)
    _ ≤ ∑ ξ, D^2 * ‖fourierCoeff _ p ξ‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by rw [← Finset.mul_sum, plancherel_zmod]; push_cast; rfl

private theorem char_nat (N a : ℕ) [NeZero N] :
    eMod N (a : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * a / N) := by
  simpa [eMod] using (ZMod.stdAddChar_coe (N := N) (a : ℤ))

private theorem char_scale (r t a b : ℕ) :
    eMod (3^(r+t)) ((3^r*a*b : ℕ) : ZMod (3^(r+t))) =
    eMod (3^t) ((a*b : ℕ) : ZMod (3^t)) := by
  rw [char_nat, char_nat]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- A character with a factor of three sees the projected Syracuse law exactly. -/
theorem fourier_syr_project (k : ℕ) (z : ZMod (3^k)) :
    fourierCoeff _ (syrMass (k+1)) (3*(z.val : ZMod (3^(k+1)))) =
      fourierCoeff _ (syrMass k) z := by
  have char (x : ZMod (3^(k+1))) :
      eMod _ (3*(z.val : ZMod (3^(k+1)))*x) = eMod _ (z*syrProj k x) := by
    have hx : syrProj k x = (x.val : ZMod (3^k)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    simpa only [hx, mul_right_comm (3:ZMod (3^(k+1))) x, mul_comm z] using eMod_three_lift k x z
  have proj : pushMass (syrProj k) (syrMass (k+1)) = syrMass k := by
    funext y
    simpa only [pushMass, syrMass, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero] using
      congrArg (fun a : ℝ ↦ (a : ℂ)) (syrLaw_proj k y)
  unfold fourierCoeff
  simp_rw [char]
  rw [← proj, pushMass_test]

/-- Uniform cap for every conductor strictly above `h`, including imprimitive frequencies. -/
theorem syr_high_cap (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (h d : ℕ), 1 ≤ h →
    ∀ ξ : ZMod (3^(h+d)), ¬3^d ∣ ξ.val →
      ‖fourierCoeff _ (syrMass (h+d)) ξ‖ ≤ C * (h:ℝ)^(-(A:ℝ)) := by
  obtain ⟨C,hC,hcap⟩ := tao_prop_1_17 A
  refine ⟨C,hC,?_⟩
  intro h d hh
  induction d with
  | zero => simp
  | succ d ih =>
    intro ξ high
    by_cases hu : IsUnit ξ
    · refine (hcap _ (by omega) ξ hu).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<h by omega))
        (by exact_mod_cast (show h ≤ h+(d+1) by omega)) (by simp)
    have hn := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := ξ.val) Nat.prime_three
      (Nat.succ_pos (h+d)))
    change IsUnit (ξ.val : ZMod (3^(h+(d+1)))) ↔ ¬3 ∣ ξ.val at hn
    rw [ZMod.natCast_zmod_val] at hn
    obtain ⟨b,hb⟩ := not_not.mp (hu ∘ hn.mpr)
    have hlt := ξ.val_lt
    rw [hb, show h+(d+1) = (h+d)+1 by omega, pow_succ'] at hlt
    let z : ZMod (3^(h+d)) := b
    have hz : z.val = b := ZMod.val_natCast_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
    have he : ξ = 3*(z.val : ZMod (3^((h+d)+1))) := by
      rw [hz, ← ZMod.natCast_zmod_val ξ, hb, Nat.cast_mul, Nat.cast_ofNat]
    change ‖fourierCoeff (3^((h+d)+1)) (syrMass ((h+d)+1)) ξ‖ ≤ _
    rw [he, fourier_syr_project (h+d) z]
    apply ih z
    rw [hz]
    intro hdiv
    exact high (by rw [hb, pow_succ']; exact Nat.mul_dvd_mul_left 3 hdiv)

/-- Embed a level-`t` tail after `r` outer waits totalling `l`. -/
def tailPoint (r t l : ℕ) (y : ZMod (3^t)) : ZMod (3^(r+t)) :=
  3^r * (syrInvTwo (r+t) : ZMod (3^(r+t)))^l * y.val

def tailMass (r t l : ℕ) := pushMass (tailPoint r t l) (syrMass t)

theorem fourier_tailMass (r t l : ℕ) (ξ : ZMod (3^(r+t))) :
    fourierCoeff _ (tailMass r t l) ξ =
      fourierCoeff _ (syrMass t) ((ξ.val * (syrInvTwo (r+t))^l : ℕ) : ZMod (3^t)) := by
  unfold fourierCoeff tailMass
  rw [pushMass_test]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  have E := char_scale r t (ξ.val * (syrInvTwo (r+t))^l) y.val
  push_cast at E
  simpa only [tailPoint, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, mul_assoc, mul_left_comm, mul_comm] using E

private theorem high_tail (r h d l : ℕ) (ξ : ZMod (3^(r+(h+d)))) (hh : ¬3^d ∣ ξ.val) :
    ¬3^d ∣ (((ξ.val * (syrInvTwo (r+(h+d)))^l : ℕ) : ZMod (3^(h+d))).val) := by
  let n := r+(h+d)
  let a := syrInvTwo n
  have hd : 3^d ∣ 3^(h+d) := Nat.pow_dvd_pow _ (by omega)
  have hd' : 3^d ∣ 3^n := Nat.pow_dvd_pow _ (by dsimp [n]; omega)
  have hinv : (a : ZMod (3^n)) * 2 = 1 := by
    rw [show (a : ZMod (3^n)) = (2:ZMod (3^n))⁻¹ from syrInvTwo_cast n]
    exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime 2 _).mpr
      ((show Nat.Coprime 2 3 by decide).pow_right n))
  let ρ := ZMod.castHom hd' (ZMod (3^d))
  have inv : (a : ZMod (3^d)) * 2 = 1 := by
    simpa only [ρ, map_mul, map_natCast, map_ofNat, map_one] using congrArg ρ hinv
  intro he
  apply hh
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have dv : 3^d ∣ ξ.val * a^l := (Nat.dvd_mod_iff hd).mp (by
    simpa only [ZMod.val_natCast] using he)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at hz
  calc
    _ = ((ξ.val : ZMod (3^d)) * (a : ZMod (3^d))^l) * 2^l := by
      rw [mul_assoc, ← mul_pow, inv, one_pow, mul_one]
    _ = 0 := by rw [hz, zero_mul]

/-- Proposition 1.17 applied to the actual scaled Syracuse tail in a stopped slice. -/
theorem tao_tail_fineTV (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (r h d l : ℕ), 1 ≤ h →
    ∀ p : ZMod (3^(r+(h+d))) → ℂ,
    fineTV (r+(h+d)) (r+h) (zmodConv _ p (tailMass r (h+d) l)) ≤
      Real.sqrt ((C*(h:ℝ)^(-(A:ℝ)))^2 *
        ((3:ℝ)^(r+(h+d)) * ∑ x, ‖p x‖^2)) / 2 := by
  obtain ⟨C,hC,cap⟩ := syr_high_cap A
  refine ⟨C,hC,?_⟩
  intro r h d l hh p
  apply convolution_fineTV _ _ (by omega)
  intro ξ hx
  rw [show r+(h+d)-(r+h)=d by omega] at hx
  rw [fourier_tailMass]
  exact cap h d hh _ (high_tail r h d l ξ hx)

/-- Fixed-total geometric cylinder weight. All lists are in chronological fold order. -/
def wordWeight (l : ℕ) : ℂ := (1/2 : ℂ)^l

def prefixMass (n l : ℕ) (P : Finset (List ℕ)) : ZMod (3^n) → ℂ :=
  pushMass (fun w : P ↦ prefixPoint n w.1) (fun _ ↦ wordWeight l)

/-- For a specified set of outer wait words, keep their original probability mass. -/
def sliceMass (r t l : ℕ) (P : Finset (List ℕ)) : ZMod (3^(r+t)) → ℂ :=
  zmodConv _ (prefixMass (r+t) l P) (tailMass r t l)

private theorem conv_test {N : ℕ} [NeZero N] (p q f : ZMod N → ℂ) :
    ∑ z, zmodConv N p q z * f z = ∑ a, p a * ∑ b, q b * f (b+a) := by
  simp only [zmodConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight a)
  intro z
  simp [mul_assoc]

/-- Test-function form of the conditioned decomposition. The outer words specify the
event and each allowed word acts on an independent, genuine level-`t` Syracuse tail. -/
theorem sliceMass_test (r t l : ℕ) (P : Finset (List ℕ))
    (hr : ∀ w ∈ P, w.length = r) (hl : ∀ w ∈ P, w.sum = l) (f : ZMod (3^(r+t)) → ℂ) :
    ∑ z, sliceMass r t l P z * f z =
      ∑ w : P, wordWeight l * geometricOrbitMean (2 : ZMod (3^t))⁻¹ t
        (fun y ↦ f (w.val.foldl (fun x a ↦ ((2 : ZMod (3^(r+t)))⁻¹)^a * (3*x+1))
          (y.val : ZMod (3^(r+t))))) := by
  rw [sliceMass, conv_test, prefixMass, pushMass_test]
  apply Finset.sum_congr rfl
  intro w _
  rw [geometricOrbitMean_syrLaw, tailMass, pushMass_test]
  simp only [prefixFold_eq, hr _ w.property, hl _ w.property, tailPoint, syrMass]

/-- The retained probability is the number of allowed words times their common mass. -/
theorem sliceMass_total (r t l : ℕ) (P : Finset (List ℕ)) :
    ∑ z, sliceMass r t l P z = P.card * wordWeight l := by
  have eq := conv_test (prefixMass (r+t) l P) (tailMass r t l) (fun _ ↦ 1)
  simp only [mul_one] at eq
  have tail : ∑ y, tailMass r t l y = 1 := by
    have h := pushMass_test (tailPoint r t l) (syrMass t) (fun _ ↦ 1)
    simpa only [tailMass, mul_one, syrMass, ← Complex.ofReal_sum, syrLaw_sum_one, Complex.ofReal_one]
      using h
  have pre := pushMass_test (fun w : P ↦ prefixPoint (r+t) w.1)
    (fun _ ↦ wordWeight l) (fun _ ↦ 1)
  unfold sliceMass
  rw [eq, tail]
  simpa only [mul_one, prefixMass, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using pre

/-- All prefix checks for a geometric cylinder at fixed length and denominator.
The size bound applies to the integer numerator before reduction modulo `3^n`. -/
structure SeparatedSlice (n r l : ℕ) (P : Finset (List ℕ)) : Prop where
  length_eq : ∀ w ∈ P, w.length = r
  sum_eq : ∀ w ∈ P, w.sum = l
  positive : ∀ w ∈ P, ∀ a ∈ w, 0 < a
  below : ∀ w ∈ P, syrOffset w < 3^n

private theorem mass_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (c : ℂ) :
    ∑ y, ‖pushMass f (fun _ ↦ c) y‖^2 = Fintype.card α * ‖c‖^2 := by
  classical
  let R := Finset.univ.image f
  have point (y : β) : pushMass f (fun _ ↦ c) y = if y ∈ R then c else 0 := by
    split_ifs with hy
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      simp [pushMass, hf.eq_iff]
    · have ne : ∀ x, f x ≠ y := fun x h ↦ hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩)
      simp [pushMass, ne]
  have card : R.card = Fintype.card α := by simp [R, Finset.card_image_of_injective _ hf]
  simp only [point, apply_ite (fun z : ℂ ↦ ‖z‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  rw [show Finset.univ.filter (fun y ↦ y ∈ R) = R by ext; simp, Finset.sum_const, nsmul_eq_mul, card]

/-- Equality, with the original subprobability weights. The collision count is diagonal. -/
theorem prefix_collision (n r l : ℕ) (P : Finset (List ℕ)) (S : SeparatedSlice n r l P) :
    ∑ y, ‖prefixMass n l P y‖^2 = P.card * ((1/2:ℝ)^l)^2 := by
  have inj : Function.Injective (fun w : P ↦ prefixPoint n w.val) := by
    intro a b he
    exact Subtype.ext (prefixPoint_inj (S.positive _ a.property) (S.positive _ b.property)
      ((S.length_eq _ a.property).trans (S.length_eq _ b.property).symm)
      ((S.sum_eq _ a.property).trans (S.sum_eq _ b.property).symm)
      (S.below _ a.property) (S.below _ b.property) he)
  have eq := mass_injective _ inj (wordWeight l)
  simpa [prefixMass, wordWeight, norm_pow] using eq

/-- The §6 slice estimate after absorbing the ambient dimension into a denominator ratio.
`K` bounds `3^n / 2^l` and `#P / 2^l` is the retained probability. -/
theorem tao_conditioned_slice_tv (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (r h d l : ℕ), 1 ≤ h →
    ∀ (P : Finset (List ℕ)), SeparatedSlice (r+(h+d)) r l P →
    ∀ K : ℝ, (3:ℝ)^(r+(h+d)) ≤ K * 2^l →
      fineTV (r+(h+d)) (r+h) (sliceMass r (h+d) l P) ≤
      C*(h:ℝ)^(-(A:ℝ)) * Real.sqrt (K * ((P.card:ℝ) / 2^l)) / 2 := by
  obtain ⟨C,hC,cap⟩ := tao_tail_fineTV A
  refine ⟨C,hC,?_⟩
  intro r h d l hh P S K hK
  have hc := cap r h d l hh (prefixMass _ l P)
  rw [prefix_collision _ r l P S] at hc
  have he : (3:ℝ)^(r+(h+d)) * ((P.card:ℝ) * ((1/2:ℝ)^l)^2) ≤ K * (P.card / 2^l) := by
    calc
      _ ≤ (K*2^l) * ((P.card:ℝ) * ((1/2:ℝ)^l)^2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by rw [one_div, inv_pow]; field_simp
  refine hc.trans (div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))).trans_eq ?_) (by norm_num))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end

section Scales

open Collatz.Theory Collatz.Wave5
open scoped BigOperators
noncomputable section

/-- Forget the highest `d` ternary digits. -/
def coarseProj (m d : ℕ) : ZMod (3^(m+d)) →+* ZMod (3^m) :=
  ZMod.castHom (Nat.pow_dvd_pow _ (by omega)) _

private theorem coarseProj_succ (m d : ℕ) (x : ZMod (3^(m+(d+1)))) :
    coarseProj m (d+1) x = coarseProj m d (syrProj (m+d) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

private theorem coarse_fiber_card (m d : ℕ) (r : ZMod (3^m)) :
    (Finset.univ.filter (fun x ↦ coarseProj m d x = r)).card = 3^d := by
  have sur : Function.Surjective (coarseProj m d) := ZMod.castHom_surjective _
  have eqs (z : ZMod (3^m)) := AddMonoidHom.card_fiber_eq_of_mem_range
    (coarseProj m d).toAddMonoidHom (sur z) (sur r)
  change ∀ z : ZMod (3^m), (Finset.univ.filter (fun x ↦ coarseProj m d x = z)).card =
    (Finset.univ.filter (fun x ↦ coarseProj m d x = r)).card at eqs
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod (3^(m+d))))) (t := Finset.univ)
    (f := coarseProj m d) (fun _ _ ↦ Finset.mem_univ _)
  simp only [eqs, Finset.card_univ, ZMod.card, Finset.sum_const, nsmul_eq_mul, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^m) h.symm

private theorem coarse_sum (m d : ℕ) (f : ZMod (3^m) → ℝ) :
    ∑ x, f (coarseProj m d x) = (3:ℝ)^d * ∑ y, f y := by
  rw [← Finset.sum_fiberwise Finset.univ (coarseProj m d), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x ↦ coarseProj m d x = y), f y :=
      Finset.sum_congr rfl (fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2)
    _ = _ := by simp [coarse_fiber_card, nsmul_eq_mul]

private theorem coarse_kernel (m d : ℕ) (z : ZMod (3^(m+d))) :
    z ∈ AddSubgroup.zmultiples (3^m : ZMod (3^(m+d))) ↔ coarseProj m d z = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    simp only [map_zsmul, map_pow, map_ofNat]
    have hz : (3 : ZMod (3^m))^m = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^m)
    rw [hz, zsmul_zero]
  · intro hz
    have eq : coarseProj m d z = (z.val : ZMod (3^m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (eq.symm.trans hz)
    refine ⟨a, ?_⟩
    change (a : ℤ) • (3^m : ZMod (3^(m+d))) = z
    rw [zsmul_eq_mul, Int.cast_natCast, ← ZMod.natCast_zmod_val z, ha]
    push_cast
    ring

/-- Subgroup Haar convolution is pointwise uniform lifting of the coarse marginal.
This identity applies also to subprobabilities and to signed masses. -/
theorem coarse_haar_eq (m d : ℕ) (p : ZMod (3^(m+d)) → ℂ) (x : ZMod (3^(m+d))) :
    zmodConv _ p (cyclicUniform _ (3^m)) x =
      pushMass (coarseProj m d) p (coarseProj m d x) / (3:ℂ)^d := by
  have hcard : Nat.card (AddSubgroup.zmultiples (3^m : ZMod (3^(m+d)))) = 3^d := by
    rw [Nat.card_zmultiples, show (3^m : ZMod (3^(m+d))) = ((3^m : ℕ) : ZMod (3^(m+d))) by simp,
      ZMod.addOrderOf_coe _ (by positivity), Nat.gcd_eq_right (Nat.pow_dvd_pow _ (by omega)),
      pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  unfold zmodConv pushMass cyclicUniform
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [hcard]
  simp only [coarse_kernel, map_sub, sub_eq_zero, Nat.cast_pow, Nat.cast_ofNat]
  by_cases he : coarseProj m d x = coarseProj m d y <;> simp [he, eq_comm, div_eq_mul_inv]

/-- Test-function projection from any higher Syracuse conductor. -/
theorem syr_coarse_test (m d : ℕ) (f : ZMod (3^m) → ℂ) :
    ∑ x, syrMass (m+d) x * f (coarseProj m d x) = ∑ y, syrMass m y * f y := by
  induction d with
  | zero =>
    have h (x : ZMod (3^m)) : coarseProj m 0 x = x := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
    simp [h]
  | succ d ih =>
    have h (y : ZMod (3^(m+d))) :
        pushMass (syrProj (m+d)) (syrMass ((m+d)+1)) y = syrMass (m+d) y := by
      simpa only [pushMass, syrMass, Complex.ofReal_sum, apply_ite, Complex.ofReal_zero] using
        congrArg (fun t : ℝ ↦ (t:ℂ)) (syrLaw_proj (m+d) y)
    simp only [coarseProj_succ]
    calc
      _ = ∑ y, pushMass (syrProj (m+d)) (syrMass ((m+d)+1)) y * f (coarseProj m d y) :=
        (pushMass_test (syrProj (m+d)) (syrMass ((m+d)+1)) (fun y ↦ f (coarseProj m d y))).symm
      _ = _ := by simpa only [h] using ih

/-- The actual law at every higher conductor has exactly the Syracuse law as marginal. -/
theorem syr_coarse_marginal (m d : ℕ) (y : ZMod (3^m)) :
    pushMass (coarseProj m d) (syrMass (m+d)) y = syrMass m y := by
  simpa [pushMass, mul_ite] using syr_coarse_test m d (fun z ↦ if z = y then 1 else 0)

/-- A pointwise formula for the resampled law in Proposition 1.14. -/
theorem syr_coarse_haar (m d : ℕ) (x : ZMod (3^(m+d))) :
    zmodConv _ (syrMass (m+d)) (cyclicUniform _ (3^m)) x =
      syrMass m (coarseProj m d x) / (3:ℂ)^d := by
  rw [coarse_haar_eq, syr_coarse_marginal]

private theorem scales_eq (m d : ℕ) :
    fineTV (m+d) m (syrMass _) =
    (∑ x, ‖syrMass (m+d) x - syrMass m (coarseProj m d x) / (3:ℂ)^d‖)/2 := by
  simp only [fineTV, syr_coarse_haar]

/-- TV at any separation of conductors is bounded by the sum of the actual
single-digit Syracuse oscillations. Uniform lift preserves the counting ℓ¹ norm. -/
theorem syr_fineTV_telescope (m d : ℕ) :
    fineTV (m+d) m (syrMass _) ≤ ∑ i ∈ Finset.range d,
      fineTV (m+i+1) (m+i) (syrMass _) := by
  induction d with
  | zero =>
    have eq (x : ZMod (3^m)) : coarseProj m 0 x = x := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
    rw [scales_eq m 0]
    simp [eq]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    apply le_trans _ (add_le_add ih (le_refl _))
    rw [scales_eq m (d+1), scales_eq m d, scales_eq (m+d) 1]
    have proj (x : ZMod (3^((m+d)+1))) : coarseProj (m+d) 1 x = syrProj (m+d) x := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
    let G (y : ZMod (3^(m+d))) := ‖syrMass (m+d) y - syrMass m (coarseProj m d y) / (3:ℂ)^d‖
    have sums := coarse_sum (m+d) 1 G
    simp only [pow_one, proj] at sums
    have e (x : ZMod (3^((m+d)+1))) :
        ‖syrMass ((m+d)+1) x - syrMass m (coarseProj m (d+1) x) / (3:ℂ)^(d+1)‖ ≤
          ‖syrMass ((m+d)+1) x - syrMass (m+d) (syrProj (m+d) x) / 3‖ +
            G (syrProj (m+d) x) / 3 := by
      rw [coarseProj_succ, pow_succ (3:ℂ) d, ← div_div]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (syrMass (m+d) (syrProj (m+d) x)/3) _).trans_eq
      congr 1
      rw [← sub_div, norm_div]
      simp [G]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ e x)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, sums] at H
    simp only [pow_one, proj]
    dsimp only [G] at H
    exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private theorem inverse_power_interval (m d A : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range d, (1:ℝ) / ((m+i+1:ℕ):ℝ)^(A+2)) ≤
      (1/(m:ℝ)^A) * (1/(m:ℝ) - 1/((m+d:ℕ):ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    let t : ℝ := ((m+d:ℕ):ℝ)
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
    have ht : (m:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (show m ≤ m+d by omega)
    have ht' : 0 < t := hm'.trans_le ht
    have den : (m:ℝ)^A * (t*(t+1)) ≤ (t+1)^(A+2) := by
      rw [pow_add, sq]
      exact mul_le_mul (pow_le_pow_left₀ hm'.le (by linarith) A)
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity) (by positivity)
    have hrec := one_div_le_one_div_of_le (by positivity : 0 < (m:ℝ)^A * (t*(t+1))) den
    have eq : 1/((m:ℝ)^A*(t*(t+1))) = 1/(m:ℝ)^A * (1/t - 1/(t+1)) := by
      field_simp
      ring
    rw [eq] at hrec
    change 1/(m:ℝ)^A*(1/(m:ℝ)-1/t) + 1/((m+d+1:ℕ):ℝ)^(A+2) ≤
      1/(m:ℝ)^A*(1/(m:ℝ)-1/((m+d+1:ℕ):ℝ))
    rw [Nat.cast_add_one]
    change 1/(m:ℝ)^A*(1/(m:ℝ)-1/t) + 1/(t+1)^(A+2) ≤
      1/(m:ℝ)^A*(1/(m:ℝ)-1/(t+1))
    linarith

/-- Summing single-digit estimates at exponent `A+2` gives an `m^(-A)`
multi-digit estimate, uniform in the upper conductor. -/
theorem syr_fineTV_of_adjacent_power (A : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (adj : ∀ k : ℕ, 1 ≤ k → fineTV (k+1) k (syrMass _) ≤ C / ((k+1:ℕ):ℝ)^(A+2))
    (m d : ℕ) (hm : 1 ≤ m) :
    fineTV (m+d) m (syrMass _) ≤ C / (m:ℝ)^A := by
  have h := inverse_power_interval m d A hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have small : 1/(m:ℝ)-1/((m+d:ℕ):ℝ) ≤ 1 := by
    linarith [one_div_le_one_div_of_le zero_lt_one hm',
      show 0 ≤ 1/((m+d:ℕ):ℝ) by positivity]
  calc
    _ ≤ _ := syr_fineTV_telescope m d
    _ ≤ ∑ i ∈ Finset.range d, C * (1 / ((m+i+1:ℕ):ℝ)^(A+2)) :=
      Finset.sum_le_sum (fun i _ ↦ by simpa only [mul_one_div] using adj (m+i) (by omega))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ C * ((1/(m:ℝ)^A) * (1/(m:ℝ) - 1/((m+d:ℕ):ℝ))) := mul_le_mul_of_nonneg_left h hC
    _ ≤ C / (m:ℝ)^A := by
      rw [← mul_one_div C]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) small) hC

/-- The uniform adjacent-digit estimate implies the full range and real exponents
of Tao's Proposition 1.14, in the half-ℓ¹ convention. -/
theorem syr_prop_1_14_of_adjacent
    (adj : ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      fineTV (k+1) k (syrMass _) ≤ C / ((k+1:ℕ):ℝ)^B)
    (A : ℝ) (_hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      fineTV n m (syrMass _) ≤ C * (m:ℝ)^(-A) := by
  obtain ⟨C,hC,cap⟩ := adj (⌈A⌉₊+2)
  refine ⟨C,hC,fun m n hm hmn ↦ ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := syr_fineTV_of_adjacent_power ⌈A⌉₊ C hC.le cap m d hm
  rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg m)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hm) (neg_le_neg (Nat.le_ceil A))) hC.le)

/-- Oscillation is subadditive under finite mixtures of subprobability slices. -/
theorem fineTV_sum (n m : ℕ) {ι : Type*} (S : Finset ι) (p : ι → ZMod (3^n) → ℂ) :
    fineTV n m (fun x ↦ ∑ i ∈ S, p i x) ≤ ∑ i ∈ S, fineTV n m (p i) := by
  have add (x : ZMod (3^n)) :
      zmodConv _ (fun y ↦ ∑ i ∈ S, p i y) (cyclicUniform _ (3^m)) x =
        ∑ i ∈ S, zmodConv _ (p i) (cyclicUniform _ (3^m)) x := by
    simp only [zmodConv, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [fineTV, add, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Finset.sum_le_sum (fun x _ ↦ norm_sum_le ..)).trans_eq Finset.sum_comm

/-- Resampling cannot cost more TV than the total variation mass of the slice. -/
theorem fineTV_le_mass (m d : ℕ) (p : ZMod (3^(m+d)) → ℂ) :
    fineTV (m+d) m p ≤ ∑ x, ‖p x‖ := by
  let π := coarseProj m d
  have total : ∑ y, ‖pushMass π p y‖ ≤ ∑ x, ‖p x‖ := by
    calc
      _ ≤ ∑ y, ∑ x ∈ Finset.univ.filter (fun x ↦ π x = y), ‖p x‖ := by
        apply Finset.sum_le_sum
        intro y _
        rw [pushMass, ← Finset.sum_filter]
        exact norm_sum_le ..
      _ = _ := Finset.sum_fiberwise _ _ _
  have lifted :
      (∑ x, ‖pushMass π p (π x) / (3:ℂ)^d‖) = ∑ y, ‖pushMass π p y‖ := by
    simp only [norm_div, norm_pow, Complex.norm_ofNat, ← Finset.sum_div]
    rw [coarse_sum m d (fun y ↦ ‖pushMass π p y‖), mul_div_cancel_left₀ _ (by positivity)]
  rw [fineTV, div_le_iff₀ (by norm_num)]
  simp only [coarse_haar_eq]
  calc
    _ ≤ ∑ x, (‖p x‖ + ‖pushMass π p (π x) / (3:ℂ)^d‖) :=
      Finset.sum_le_sum (fun x _ ↦ norm_sub_le ..)
    _ ≤ _ := by rw [Finset.sum_add_distrib, lifted]; linarith

end
end Scales

end Collatz.Wave6.FineScale

namespace Collatz.Wave6.FineScale
noncomputable section
open Collatz.Theory Collatz.Wave5
open scoped BigOperators

/-! ## Fixed binary exposure of the stationary Syracuse law -/

/-- A binary word, built by appending its innermost affine map. -/
abbrev Bits : ℕ → Type
  | 0 => Unit
  | l+1 => Bits l × Bool

instance bitsFintype : (l : ℕ) → Fintype (Bits l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l+1 => by letI := bitsFintype l; exact inferInstanceAs (Fintype (Bits l × Bool))

def marks : {l : ℕ} → Bits l → ℕ
  | 0, _ => 0
  | _+1, (w,b) => marks w + b.toNat

/-- Cleared numerator of the translation part after exposing the bits. -/
def bitNum : {l : ℕ} → Bits l → ℕ
  | 0, _ => 0
  | _+1, (w,b) => 2 * bitNum w + b.toNat * 3^(marks w)

private theorem card_bits (l : ℕ) : Fintype.card (Bits l) = 2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    change Fintype.card (Bits l × Bool) = _
    simp [Fintype.card_prod, ih, pow_succ]

private theorem marks_le {l : ℕ} (w : Bits l) : marks w ≤ l := by
  induction l with
  | zero => simp [marks]
  | succ l ih =>
    obtain ⟨w,b⟩ := w
    have h := ih w
    cases b <;> simp [marks] <;> omega

/-- The parity of the numerator records the last bit. At a fixed number of marks
one can undo this bit and recover the complete word. -/
theorem bitNum_inj {l : ℕ} {u v : Bits l} (hm : marks u = marks v)
    (hn : bitNum u = bitNum v) : u = v := by
  induction l with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ l ih =>
    obtain ⟨u,b⟩ := u
    obtain ⟨v,c⟩ := v
    have odd (w : Bits l) : 3^(marks w) % 2 = 1 := by rw [Nat.pow_mod]; simp
    have ho := odd u
    have ho' := odd v
    cases b <;> cases c <;> simp only [marks, bitNum, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, add_zero, Nat.add_right_cancel_iff] at hm hn
    · exact congrArg (fun w : Bits l ↦ (w,false)) (ih hm (by omega))
    · omega
    · omega
    · exact congrArg (fun w : Bits l ↦ (w,true)) (ih hm (by rw [hm] at hn; omega))

private theorem bits_sum_succ {M : Type*} [AddCommMonoid M] (l : ℕ)
    (f : Bits (l+1) → M) : ∑ w, f w = ∑ u : Bits l, ∑ b : Bool, f (u,b) :=
  Fintype.sum_prod_type (fun w : Bits l × Bool ↦ f w)

private theorem marks_power (l c : ℕ) : ∑ w : Bits l, c^(marks w) = (1+c)^l := by
  induction l with
  | zero =>
    simp only [marks, pow_zero, Finset.sum_const, Finset.card_univ]
    rw [card_bits 0]; decide
  | succ l ih =>
    rw [bits_sum_succ]
    simp only [Fintype.sum_bool, marks, Bool.toNat_true, Bool.toNat_false, add_zero, pow_succ,
      Finset.sum_add_distrib, ← Finset.sum_mul, ih]
    ring

/-- Exact first moment of the integer numerator on all binary words. -/
theorem bitNum_moment (l : ℕ) : 4 * ∑ w : Bits l, bitNum w = l*4^l := by
  induction l with
  | zero => simp [Bits, bitNum]
  | succ l ih =>
    rw [bits_sum_succ l]
    simp only [Fintype.sum_bool, bitNum, Bool.toNat_true, Bool.toNat_false, one_mul,
      zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, marks_power]
    rw [pow_succ, show 1+3 = 4 by decide]
    nlinarith

/-- Binary word acting on a tail drawn independently at the same modulus. -/
def bitAct (n l : ℕ) (w : Bits l) (x : ZMod (3^n)) : ZMod (3^n) :=
  (syrInvTwo n : ZMod (3^n))^l * (3^(marks w)*x + bitNum w)

private theorem bitAct_step (n l : ℕ) (w : Bits l) (b : Bool) (x : ZMod (3^n)) :
    bitAct n (l+1) (w,b) x =
      bitAct n l w ((2 : ZMod (3^n))⁻¹ * (if b then 3*x+1 else x)) := by
  have hc := prefix_inv_cancel n 1
  simp only [pow_one] at hc
  rw [← syrInvTwo_cast]
  cases b <;> simp only [bitAct, bitNum, marks, Bool.toNat_false, Bool.toNat_true,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul, zero_mul, add_zero,
    Bool.false_eq_true, ↓reduceIte, pow_succ] <;>
    linear_combination (syrInvTwo n : ZMod (3^n))^l * (bitNum w : ZMod (3^n)) * hc

/-- Exact disintegration of the raw law into equal-weight binary cylinders. -/
theorem syr_binary_words (n l : ℕ) (f : ZMod (3^n) → ℂ) :
    (∑ x, syrMass n x * f x) =
      (∑ w : Bits l, ∑ x, syrMass n x * f (bitAct n l w x)) / 2^l := by
  induction l with
  | zero => simp [bitAct, marks, bitNum]
  | succ l ih =>
    conv_lhs => rw [ih]
    rw [bits_sum_succ l, pow_succ]
    have split (w : Bits l) : (∑ x, syrMass n x * f (bitAct n l w x)) =
        (∑ b : Bool, ∑ x, syrMass n x * f (bitAct n (l+1) (w,b) x)) / 2 := by
      rw [syr_binary_stationary n (fun x ↦ f (bitAct n l w x))]
      simp only [Fintype.sum_bool, bitAct_step, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [split]
    rw [← Finset.sum_div]
    ring

private theorem naturals_packing (S : Finset ℕ) :
    S.card^2 ≤ S.card + 2 * ∑ a ∈ S, a := by
  refine Finset.induction_on_max S (by simp) ?_
  intro a s ha ih
  have hn : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
  have bound : s.card ≤ a := (Finset.card_le_card (t := Finset.range a)
    (fun x hx ↦ Finset.mem_range.mpr (ha x hx))).trans_eq (Finset.card_range a)
  rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn]
  nlinarith

/-- Distinct nonnegative numerators in one residue class occupy distinct quotient
slots. This bounds all collisions, including those that wrap around the modulus. -/
theorem fiber_packing {α : Type*} (S : Finset α) (B : α → ℕ) (N : ℕ) {z : ℕ}
    (hi : Set.InjOn B S) (he : ∀ x ∈ S, B x % N = z) :
    N * S.card^2 ≤ N*S.card + 2 * ∑ x ∈ S, B x := by
  classical
  let q (x : α) := B x / N
  have qi : Set.InjOn q S := by
    intro a ha b hb eq
    apply hi ha hb
    have A := Nat.mod_add_div (B a) N
    have B' := Nat.mod_add_div (B b) N
    rw [he a ha] at A
    rw [he b hb, ← show B a / N = B b / N from eq] at B'
    omega
  have pack := naturals_packing (S.image q)
  rw [Finset.card_image_of_injOn qi, Finset.sum_image qi] at pack
  have bound : N*(∑ x ∈ S, q x) ≤ ∑ x ∈ S, B x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ Nat.mul_div_le (B x) N
  have H := Nat.mul_le_mul_left N pack
  nlinarith only [H, bound]

def markShell (l r : ℕ) : Finset (Bits l) := Finset.univ.filter (fun w ↦ marks w = r)

def bitGroup (n l r : ℕ) (z : ZMod (3^n)) : ℂ :=
  (∑ w ∈ markShell l r, pushMass (bitAct n l w) (syrMass n) z) / 2^l

def bitBase (n l : ℕ) (w : Bits l) : ZMod (3^n) :=
  (syrInvTwo n : ZMod (3^n))^l * bitNum w

def binaryPrefix (n l r : ℕ) : ZMod (3^n) → ℂ :=
  pushMass (fun w : markShell l r ↦ bitBase n l w.val) (fun _ ↦ (1 / 2^l : ℂ))

private theorem reduced_syr_test (n t : ℕ) (ht : t ≤ n) (f : ZMod (3^t) → ℂ) :
    (∑ x : ZMod (3^n), syrMass n x * f (x.val : ZMod (3^t))) = ∑ y, syrMass t y * f y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have red (x : ZMod (3^(t+d))) : coarseProj t d x = (x.val : ZMod (3^t)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  simpa only [red] using syr_coarse_test t d f

private theorem act_reduced (r t l : ℕ) (w : Bits l) (hw : marks w = r) (x : ZMod (3^(r+t))) :
    bitAct (r+t) l w x = tailPoint r t l (x.val : ZMod (3^t)) + bitBase (r+t) l w := by
  have modEq := (Nat.mod_modEq x.val (3^t)).mul_left' (3^r)
  rw [← pow_add] at modEq
  have lift := (ZMod.natCast_eq_natCast_iff _ _ _).mpr modEq
  push_cast at lift
  rw [ZMod.natCast_zmod_val] at lift
  simp only [bitAct, bitBase, tailPoint, ZMod.val_natCast, hw, mul_add]
  linear_combination -(syrInvTwo (r+t) : ZMod (3^(r+t)))^l * lift

private theorem group_test (n l r : ℕ) (f : ZMod (3^n) → ℂ) :
    (∑ z, bitGroup n l r z * f z) =
    (∑ w ∈ markShell l r, ∑ x, syrMass n x * f (bitAct n l w x)) / 2^l := by
  simp only [bitGroup, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ pushMass_test _ _ _

/-- Inside a mark-count slice the dilation of the independent tail is fixed. -/
theorem bitGroup_eq_convolution (r t l : ℕ) :
    bitGroup (r+t) l r = zmodConv _ (binaryPrefix (r+t) l r) (tailMass r t l) := by
  have test (f : ZMod (3^(r+t)) → ℂ) :
      ∑ z, bitGroup (r+t) l r z * f z =
      ∑ z, zmodConv _ (binaryPrefix (r+t) l r) (tailMass r t l) z * f z := by
    rw [group_test, conv_test, binaryPrefix, pushMass_test]
    rw [← Finset.sum_coe_sort, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    have hw : marks w.val = r := (Finset.mem_filter.mp w.property).2
    simp_rw [act_reduced r t l _ hw]
    rw [reduced_syr_test (r+t) t (by omega)
      (fun z ↦ f (tailPoint r t l z + bitBase (r+t) l w.val)), tailMass, pushMass_test]
    ring
  funext z
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    test (fun x ↦ if x = z then 1 else 0)

/-- Integer numerators in a modular collision fiber occupy distinct quotient
slots. Summing their packing bounds costs only the first moment of the
numerator, uniformly over the chosen number of marks. -/
theorem binary_collision (n l r : ℕ) (hN : (3:ℝ)^n ≤ 2*2^l) :
    (3:ℝ)^n * ∑ z, ‖binaryPrefix n l r z‖^2 ≤ 2+(l:ℝ)/2 := by
  classical
  let f : markShell l r → ZMod (3^n) := fun w ↦ bitBase n l w.val
  let B : markShell l r → ℕ := fun w ↦ bitNum w.val
  let S (z : ZMod (3^n)) := Finset.univ.filter (fun w ↦ f w = z)
  have inj : Function.Injective B := by
    intro u v he
    apply Subtype.ext
    exact bitNum_inj ((Finset.mem_filter.mp u.property).2.trans
      (Finset.mem_filter.mp v.property).2.symm) he
  have packs (z : ZMod (3^n)) : 3^n*(S z).card^2 ≤
      3^n*(S z).card + 2*∑ w ∈ S z, B w := by
    apply fiber_packing _ _ _ (z := ((2:ZMod (3^n))^l*z).val) inj.injOn
    intro w hw
    have hw' : f w = z := (Finset.mem_filter.mp hw).2
    have h : (B w : ZMod (3^n)) = 2^l*z := by
      rw [← hw']
      change (B w : ZMod (3^n)) = 2^l*((syrInvTwo n : ZMod (3^n))^l*(B w : ZMod (3^n)))
      rw [← mul_assoc, mul_comm ((2:ZMod (3^n))^l), prefix_inv_cancel, one_mul]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  have cnt : (∑ z, (S z).card) = (markShell l r).card := by
    simpa [S] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f
  have cnt_le : (markShell l r).card ≤ 2^l := by
    simpa only [Finset.card_univ, card_bits] using Finset.card_le_univ (markShell l r)
  have total : (∑ z, ∑ w ∈ S z, B w) = ∑ w : markShell l r, B w :=
    Finset.sum_fiberwise _ f B
  have sub : (∑ w : markShell l r, B w) ≤ ∑ w : Bits l, bitNum w := by
    calc
      _ = ∑ w ∈ markShell l r, bitNum w :=
        (Finset.sum_subtype (markShell l r) (fun _ ↦ Iff.rfl) bitNum).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  have hnat := Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ packs z)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, cnt, total] at hnat
  have hreal : (3:ℝ)^n*(∑ z, ((S z).card : ℝ)^2) ≤
      (3:ℝ)^n*2^l+2*(∑ w : Bits l, (bitNum w : ℝ)) := by
    exact_mod_cast hnat.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cnt_le) (Nat.mul_le_mul_left 2 sub))
  have moment : 4*(∑ w : Bits l, (bitNum w : ℝ)) = (l:ℝ)*((2:ℝ)^l)^2 := by
    have h : (4:ℝ)*(∑ w : Bits l, (bitNum w : ℝ)) = (l:ℝ)*4^l := by exact_mod_cast bitNum_moment l
    rw [← pow_right_comm]
    norm_num at h ⊢
    exact h
  have value (z : ZMod (3^n)) : ‖binaryPrefix n l r z‖ = ((S z).card : ℝ)/2^l := by
    have hv : binaryPrefix n l r z = ((S z).card : ℂ)/2^l := by
      change (∑ w : markShell l r, if f w = z then (1/2^l:ℂ) else 0) = _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp only [S]
      ring
    rw [hv, norm_div, Complex.norm_natCast, norm_pow]
    norm_num
  simp only [value, div_pow, ← Finset.sum_div, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hreal, moment, mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (2:ℝ)^l)]

/-- Each mark count with at least `b` coarse digits left in its tail has polynomial
collision cost. The estimate is for the original unnormalised mark-count event. -/
theorem good_bit_group (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n l r b : ℕ), 1 ≤ b →
    b+r ≤ n → (3:ℝ)^(n+1) ≤ 2*2^l →
    fineTV (n+1) n (bitGroup (n+1) l r) ≤
      C*(b:ℝ)^(-(A:ℝ))*Real.sqrt (2+(l:ℝ)/2)/2 := by
  obtain ⟨C,hC,cap⟩ := tao_tail_fineTV A
  refine ⟨C,hC,?_⟩
  intro n l r b hb hr hN
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  have hh : b ≤ h := by omega
  have bound := cap r h 1 l (by omega) (binaryPrefix (r+(h+1)) l r)
  rw [← bitGroup_eq_convolution r (h+1) l] at bound
  have en := binary_collision (r+(h+1)) l r hN
  have mag : C*(h:ℝ)^(-(A:ℝ)) ≤ C*(b:ℝ)^(-(A:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<b by omega))
      (by exact_mod_cast hh) (by simp)
  apply bound.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_le_mul mag (Real.sqrt_le_sqrt en) (Real.sqrt_nonneg _) (by positivity)

private theorem sum_markShell (l : ℕ) {β : Type*} [AddCommMonoid β] (f : Bits l → β) :
    ∑ r ∈ Finset.range (l+1), ∑ w ∈ markShell l r, f w = ∑ w, f w := by
  exact Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (marks_le w))) f

/-- Exact finite mixture by the number of exposed marked bits. -/
theorem syr_binary_groups (n l : ℕ) :
    syrMass n = fun x ↦ ∑ r ∈ Finset.range (l+1), bitGroup n l r x := by
  funext x
  simp only [bitGroup, ← Finset.sum_div, sum_markShell]
  simpa [mul_ite, pushMass] using syr_binary_words n l (fun y ↦ if y = x then 1 else 0)

private theorem push_mass_norm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : α → ℂ) : ∑ y, ‖pushMass f p y‖ ≤ ∑ x, ‖p x‖ := by
  calc
    _ ≤ ∑ y, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), ‖p x‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [pushMass, ← Finset.sum_filter]
      exact norm_sum_le ..
    _ = _ := Finset.sum_fiberwise _ _ _

private theorem bitGroup_tv_le (n l r : ℕ) :
    fineTV (n+1) n (bitGroup (n+1) l r) ≤ (markShell l r).card / (2:ℝ)^l := by
  refine (fineTV_le_mass n 1 _).trans ?_
  have normMass : ∑ x, ‖syrMass (n+1) x‖ = 1 := by
    simp only [syrMass, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (syrLaw_nonneg _ _),
      syrLaw_sum_one]
  simp only [bitGroup, norm_div, norm_pow, Complex.norm_ofNat, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ z, ∑ w ∈ markShell l r, ‖pushMass (bitAct (n+1) l w) (syrMass (n+1)) z‖ :=
      Finset.sum_le_sum (fun z _ ↦ norm_sum_le ..)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _ ∈ markShell l r, (1:ℝ) :=
      Finset.sum_le_sum fun w _ ↦ (push_mass_norm _ _).trans_eq normMass
    _ = _ := by simp

private theorem binary_aggregate {A : ℕ} {C : ℝ} (hC : 0 < C)
    (good : ∀ (n l r b : ℕ), 1 ≤ b → b+r ≤ n → (3:ℝ)^(n+1) ≤ 2*2^l →
      fineTV (n+1) n (bitGroup (n+1) l r) ≤
        C*(b:ℝ)^(-(A:ℝ))*Real.sqrt (2+(l:ℝ)/2)/2)
    (n : ℕ) (hn : 40 ≤ n) :
    let L := Nat.log 2 (3^(n+1))
    let b := (n+1)/20
    fineTV (n+1) n (syrMass (n+1)) ≤
      ((L:ℝ)+1)*(C*(b:ℝ)^(-(A:ℝ)))*Real.sqrt (2+(L:ℝ)/2)/2 + (3/2:ℝ)^L/2^(19*b) := by
  intro L b
  let K := C*(b:ℝ)^(-(A:ℝ))*Real.sqrt (2+(L:ℝ)/2)/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hN : (3:ℝ)^(n+1) ≤ 2*2^L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (3^(n+1))).le.trans_eq
      (pow_succ' 2 L)
  let W (r : ℕ) := ∑ w ∈ markShell L r, (2:ℝ)^(marks w)
  have shell (r : ℕ) : fineTV (n+1) n (bitGroup (n+1) L r) ≤
      K + (W r / 2^(19*b)) / 2^L := by
    by_cases hr : r < 19*b
    · have h := good n L r b hb (by dsimp [b] at *; omega) hN
      exact le_trans h (le_add_of_nonneg_right (by dsimp [W]; positivity))
    · apply (bitGroup_tv_le n L r).trans
      apply le_trans _ (le_add_of_nonneg_left hK)
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = ∑ _ ∈ markShell L r, (2:ℝ)^(19*b) := by simp [nsmul_eq_mul]
        _ ≤ W r := Finset.sum_le_sum fun w hw ↦ by
          apply pow_le_pow_right₀ (by norm_num)
          rw [(Finset.mem_filter.mp hw).2]
          omega
  have mgf : ∑ r ∈ Finset.range (L+1), W r = (3:ℝ)^L := by
    rw [show (∑ r ∈ Finset.range (L+1), W r) = ∑ w : Bits L, (2:ℝ)^(marks w) from
      sum_markShell L _]
    exact_mod_cast marks_power L 2
  calc
    _ ≤ ∑ r ∈ Finset.range (L+1), fineTV (n+1) n (bitGroup (n+1) L r) := by
      conv_lhs => rw [syr_binary_groups (n+1) L]
      exact fineTV_sum ..
    _ ≤ ∑ r ∈ Finset.range (L+1), (K + (W r / 2^(19*b)) / 2^L) :=
      Finset.sum_le_sum (fun r _ ↦ shell r)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div, ← Finset.sum_div, mgf]
      simp only [K, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one, div_pow]
      ring

/-- Binary disintegration gives a polynomial Fourier term
and an exponentially small large-mark term at the adjacent digit. -/
theorem binary_adjacent_estimate (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 40 ≤ n →
    let L := Nat.log 2 (3^(n+1))
    let b := (n+1)/20
    fineTV (n+1) n (syrMass (n+1)) ≤
      ((L:ℝ)+1)*(C*(b:ℝ)^(-(A:ℝ)))*Real.sqrt (2+(L:ℝ)/2)/2 + (3/2:ℝ)^L/2^(19*b) := by
  obtain ⟨C,hC,good⟩ := good_bit_group A
  exact ⟨C,hC,binary_aggregate hC good⟩

end
end Collatz.Wave6.FineScale

namespace Collatz.Wave6.FineScale

open Collatz.Wave5

private theorem binary_length_budget (j : ℕ) :
    5 * Nat.log 2 (3^j) ≤ 8*j := by
  let L := Nat.log 2 (3^j)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(5*L) = (2^L)^5 := by rw [Nat.mul_comm 5 L, pow_mul]
    _ ≤ (3^j)^5 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by positivity)) _
    _ = (3^5)^j := pow_right_comm ..
    _ ≤ (2^8)^j := Nat.pow_le_pow_left (by decide) _
    _ = 2^(8*j) := (pow_mul ..).symm

set_option maxRecDepth 4096 in
/-- Absorb the polynomial collision factor and the Bernoulli upper tail at the
binary length immediately below `log₂(3^(n+1))`. -/
theorem adjacent_of_binary_estimate
    (H : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 40 ≤ n →
      let L := Nat.log 2 (3^(n+1))
      let b := (n+1)/20
      fineTV (n+1) n (syrMass (n+1)) ≤
        ((L:ℝ)+1)*(C*(b:ℝ)^(-(A:ℝ)))*Real.sqrt (2+(L:ℝ)/2)/2 +
          (3/2:ℝ)^L/2^(19*b)) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, fineTV (n+1) n (syrMass (n+1)) ≤
      C / ((n+1 : ℕ):ℝ)^A := by
  obtain ⟨C,hC,cap⟩ := H (A+2)
  let T := (3/2:ℝ)^32
  let p := T / 2^19
  have hp : |p| < 1 := by norm_num [p, T]
  obtain ⟨V,hV⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one A hp).bddAbove_range
  let E := 1105*C + T*max V 0
  have hE : 0 ≤ E := by dsimp [E,T]; positivity
  let F (n : ℕ) := fineTV (n+1) n (syrMass (n+1))
  have posBound : (0:ℝ) < (1+E)*40^A := mul_pos (by linarith) (by positivity)
  refine ⟨(1+E)*40^A, posBound, ?_⟩
  intro n
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hn : 40 ≤ n
  · let b := (n+1)/20
    let L := Nat.log 2 (3^(n+1))
    have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
    have hb0 : (0:ℝ) < b := by linarith
    have hl : L ≤ 32*(b+1) := by
      have h := binary_length_budget (n+1)
      dsimp [L,b]
      omega
    have hl' : (L:ℝ) ≤ 32*((b:ℝ)+1) := by exact_mod_cast hl
    have hL : (L:ℝ)+1 ≤ 65*b := by linarith
    have hs : Real.sqrt (2+(L:ℝ)/2) ≤ 34*b := by
      have h₁ : 1 ≤ 2+(L:ℝ)/2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
      exact (Real.sqrt_le_self_iff.mpr (Or.inr h₁)).trans (by linarith)
    have main : ((L:ℝ)+1)*(C*(b:ℝ)^(-((A+2:ℕ):ℝ)))*Real.sqrt (2+(L:ℝ)/2)/2 ≤
        1105*C/(b:ℝ)^A := by
      calc
        _ ≤ (65*(b:ℝ))*(C*(b:ℝ)^(-((A+2:ℕ):ℝ)))*(34*b)/2 := by gcongr
        _ = _ := by
          rw [Real.rpow_neg hb0.le, Real.rpow_natCast, pow_add]
          field_simp
          ring
    have moment : (b:ℝ)^A * p^b ≤ max V 0 :=
      (hV (Set.mem_range_self b)).trans (le_max_left ..)
    have tail : (3/2:ℝ)^L / 2^(19*b) ≤ T * max V 0 / (b:ℝ)^A := by
      calc
        _ ≤ (3/2:ℝ)^(32*(b+1)) / 2^(19*b) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
        _ = T*p^b := by
          rw [pow_mul, pow_succ, pow_mul]
          change T^b*T / ((2:ℝ)^19)^b = T*(T/2^19)^b
          rw [div_pow]
          ring
        _ ≤ _ := by
          apply (le_div_iff₀ (by positivity)).mpr
          calc
            _ = T * ((b:ℝ)^A*p^b) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left moment (by dsimp [T]; positivity)
    have hf : F n ≤ E/(b:ℝ)^A := by
      simpa only [E,add_div] using (cap n hn).trans (add_le_add main tail)
    have hsize : ((n+1:ℕ):ℝ) ≤ 40*(b:ℝ) := by exact_mod_cast (show n+1 ≤ 40*b by dsimp [b]; omega)
    calc
      F n * ((n+1:ℕ):ℝ)^A ≤ E/(b:ℝ)^A * ((n+1:ℕ):ℝ)^A :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ ≤ E/(b:ℝ)^A * (40*(b:ℝ))^A := by gcongr
      _ = E*40^A := by rw [mul_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hf : F n ≤ 1 := by
      apply (fineTV_le_mass n 1 (syrMass (n+1))).trans_eq
      simp [syrMass, Real.norm_eq_abs, abs_of_nonneg (Collatz.Theory.syrLaw_nonneg _ _),
        Collatz.Theory.syrLaw_sum_one]
    have hn' : ((n+1:ℕ):ℝ) ≤ 40 := by exact_mod_cast (show n+1 ≤ 40 by omega)
    exact mul_le_mul (hf.trans (by linarith)) (pow_le_pow_left₀ (by positivity) hn' A)
      (by positivity) (by linarith)

end Collatz.Wave6.FineScale

namespace Collatz.Wave6.FineScale
open Collatz.Theory Collatz.Wave5
open scoped BigOperators

/-- Fine-scale mixing for the original Syracuse law at all pairs of conductors.
TV here uses the probabilistic half-ℓ¹ convention. -/
theorem tao_prop_1_14_tv (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      fineTV n m (syrMass n) ≤ C * (m:ℝ)^(-A) := by
  apply syr_prop_1_14_of_adjacent _ A hA
  intro B
  obtain ⟨C,hC,cap⟩ := adjacent_of_binary_estimate binary_adjacent_estimate B
  exact ⟨C,hC,fun k _ ↦ cap k⟩

/-- Tao v7, Proposition 1.14, equations (1.26)–(1.27), in full ℓ¹.
Here the top level is `m+d`, and the marginal on each fiber is the level-`m` law. -/
theorem tao_prop_1_14 (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ m d : ℕ, 1 ≤ m →
      (∑ x : ZMod (3^(m+d)), |syrLaw (m+d) x -
        syrLaw m (coarseProj m d x) / (3:ℝ)^d|) ≤ C * (m:ℝ)^(-A) := by
  obtain ⟨C,hC,cap⟩ := tao_prop_1_14_tv A hA
  refine ⟨2*C, by positivity, ?_⟩
  intro m d hm
  have he := cap m (m+d) hm (by omega)
  rw [scales_eq] at he
  have eq (x : ZMod (3^(m+d))) :
      ‖syrMass (m+d) x - syrMass m (coarseProj m d x) / (3:ℂ)^d‖ =
      |syrLaw (m+d) x - syrLaw m (coarseProj m d x) / (3:ℝ)^d| := by
    have heq := Complex.norm_real (syrLaw (m+d) x - syrLaw m (coarseProj m d x) / (3:ℝ)^d)
    push_cast at heq
    simpa only [syrMass, Real.norm_eq_abs] using heq
  simp_rw [eq] at he
  linarith

end Collatz.Wave6.FineScale

namespace Collatz.Wave6.FineScale
open Collatz.Theory Collatz.Wave5
open scoped BigOperators

/-- Conditional TV on a residue fiber of positive mass. Zero-mass fibers receive
weight zero in the expectation below. -/
noncomputable def conditionalTV (m d : ℕ) (y : ZMod (3^m)) : ℝ :=
  (∑ x : ZMod (3^(m+d)) with coarseProj m d x = y,
    |syrLaw (m+d) x / syrLaw m y - 1/(3:ℝ)^d|) / 2

/-- The global fine-scale distance is exactly the mass-weighted conditional TV.
This formulation handles exceptional coarse residues of zero mass. -/
theorem mean_conditionalTV (m d : ℕ) :
    ∑ y, syrLaw m y * conditionalTV m d y = fineTV (m+d) m (syrMass _) := by
  have marginal (y : ZMod (3^m)) :
      (∑ x : ZMod (3^(m+d)) with coarseProj m d x = y, syrLaw (m+d) x) = syrLaw m y := by
    have h := syr_coarse_marginal m d y
    rw [pushMass, ← Finset.sum_filter] at h
    exact_mod_cast h
  have point (y : ZMod (3^m)) (x : ZMod (3^(m+d))) (hx : coarseProj m d x = y) :
      syrLaw m y * |syrLaw (m+d) x / syrLaw m y - 1/(3:ℝ)^d| =
      |syrLaw (m+d) x - syrLaw m y/(3:ℝ)^d| := by
    by_cases hy : syrLaw m y = 0
    · have small : syrLaw (m+d) x ≤ syrLaw m y := by
        rw [← marginal]
        exact Finset.single_le_sum (fun a _ ↦ syrLaw_nonneg _ a) (Finset.mem_filter.mpr ⟨by simp,hx⟩)
      rw [hy, show syrLaw (m+d) x = 0 by linarith [syrLaw_nonneg (m+d) x]]
      simp
    conv_lhs => lhs; rw [← abs_of_nonneg (syrLaw_nonneg m y)]
    rw [← abs_mul]
    congr 1
    field_simp
  have eq (x : ZMod (3^(m+d))) :
      ‖syrMass (m+d) x - syrMass m (coarseProj m d x)/(3:ℂ)^d‖ =
      |syrLaw (m+d) x - syrLaw m (coarseProj m d x)/(3:ℝ)^d| := by
    have H := Complex.norm_real (syrLaw (m+d) x - syrLaw m (coarseProj m d x)/(3:ℝ)^d)
    push_cast at H
    simpa only [syrMass, Real.norm_eq_abs] using H
  rw [scales_eq]
  simp only [conditionalTV, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div, eq]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (coarseProj m d)
    (fun x ↦ |syrLaw (m+d) x - syrLaw m (coarseProj m d x)/(3:ℝ)^d|)]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  rw [he, point y x he]

/-- Quantitative exceptional coarse mass for the actual conditional distributions. -/
theorem tao_prop_1_14_exceptional_fibers (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ m d : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
      (∑ y : ZMod (3^m) with ε ≤ conditionalTV m d y, syrLaw m y) ≤
        C*(m:ℝ)^(-A)/ε := by
  classical
  obtain ⟨C,hC,cap⟩ := tao_prop_1_14_tv A hA
  refine ⟨C,hC,?_⟩
  intro m d hm ε hε
  apply (le_div_iff₀ hε).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ y : ZMod (3^m) with ε ≤ conditionalTV m d y, syrLaw m y * conditionalTV m d y :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2
        (syrLaw_nonneg _ _)
    _ ≤ ∑ y, syrLaw m y * conditionalTV m d y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ ↦
        mul_nonneg (syrLaw_nonneg _ _) (by unfold conditionalTV; positivity))
    _ ≤ _ := (mean_conditionalTV m d).le.trans (cap m (m+d) hm (by omega))

end Collatz.Wave6.FineScale

namespace Collatz.Wave6.Meetings

open Collatz.Theory Collatz.Wave1.AdversarialBarriers Collatz.Wave3.RedTeam.Basins

/-- Weighted odd inverse edges on ternary residues. The edge from parent
`y` to child `x` with halving count `e` satisfies `3*x + d = 2^e*y`.
The height, the positive half-line and the root bank are absent here. -/
def residueInverseMatrix (k : ℕ) (d : ZMod (3^k)) (E : Finset ℕ) (w : ℕ → ℝ) :
    Matrix (ZMod (3^k)) (ZMod (3^k)) ℝ :=
  fun x y => ∑ e ∈ E, if 3*x+d = 2^e*y then w e else 0

/-- Any unit offset gives the same finite residue transfer matrix up to
permuting the states, for every truncation of the waits and all wait weights. -/
theorem residueInverseMatrix_reindex (k : ℕ) (u : (ZMod (3^k))ˣ) (E : Finset ℕ)
    (w : ℕ → ℝ) :
    Matrix.reindex u.mulLeft.symm u.mulLeft.symm (residueInverseMatrix k u E w) =
      residueInverseMatrix k 1 E w := by
  ext x y
  change (∑ e ∈ E, if 3*((u : ZMod (3^k))*x)+u = 2^e*((u : ZMod (3^k))*y)
    then w e else 0) = _
  apply Finset.sum_congr rfl
  intro e _
  have left : 3*((u : ZMod (3^k))*x)+u = u*(3*x+1) := by ring
  have right : 2^e*((u : ZMod (3^k))*y) = u*(2^e*y) := by ring
  simp only [left, right, u.mulLeft_bijective.injective.eq_iff]

/-- In particular the characteristic polynomial cannot distinguish the
ordinary, reflected and 991 residue models with the same wait weights. -/
theorem residueInverseMatrix_charpoly (k : ℕ) (d : ZMod (3^k)) (hd : IsUnit d)
    (E : Finset ℕ) (w : ℕ → ℝ) :
    (residueInverseMatrix k d E w).charpoly = (residueInverseMatrix k 1 E w).charpoly := by
  obtain ⟨u, rfl⟩ := hd
  rw [← residueInverseMatrix_reindex k u E w, Matrix.charpoly_reindex]

theorem signed_inverse_charpoly (k : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) :
    (residueInverseMatrix k (-1) E w).charpoly = (residueInverseMatrix k 1 E w).charpoly ∧
    (residueInverseMatrix k 991 E w).charpoly = (residueInverseMatrix k 1 E w).charpoly := by
  refine ⟨residueInverseMatrix_charpoly k _ isUnit_one.neg E w, ?_⟩
  exact residueInverseMatrix_charpoly k _ ((ZMod.isUnit_iff_coprime 991 (3^k)).2
    ((by decide : Nat.Coprime 991 3).pow_right k)) E w

/-- Multiplying an odd ternary unit by two can reach any prescribed unit class
in one positive period. Both endpoints may be represented by ordinary naturals. -/
private theorem choose_shift (k y z : ℕ) (hy : y.Coprime 3) (hz : z.Coprime 3) :
    ∃ e, 0 < e ∧ e ≤ 2*3^k ∧ 2^e*y ≡ z [MOD 3^(k+1)] := by
  let D := 2*3^k
  obtain ⟨i, hi, hi'⟩ := two_generates_mod_pow_three (k := k+1) (by omega) hy
  obtain ⟨j, hj, hj'⟩ := two_generates_mod_pow_three (k := k+1) (by omega) hz
  change i < D at hi
  change j < D at hj
  change 2^j ≡ z [MOD 3^(k+1)] at hj'
  have hD : 2^D ≡ 1 [MOD 3^(k+1)] := by
    have hm : 1 < 3^(k+1) := Nat.one_lt_pow (by omega) (by decide)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using
      (two_pow_mod_pow_three_eq_one_iff (k := k+1) (n := D) (by omega)).2 (by simp [D])
  have shift (e : ℕ) : 2^e*y ≡ 2^(e+i) [MOD 3^(k+1)] := by
    rw [pow_add 2 e i]
    exact Nat.ModEq.mul_left _ (Nat.ModEq.symm hi')
  by_cases h : i < j
  · refine ⟨j-i, by omega, by omega, (shift _).trans ?_⟩
    simpa [Nat.sub_add_cancel h.le] using hj'
  · refine ⟨D+j-i, by omega, by omega, (shift _).trans ?_⟩
    rw [Nat.sub_add_cancel (by omega : i ≤ D+j), pow_add 2 D j]
    exact (hD.mul_right _).trans (by simpa only [one_mul] using hj')

/-- A single odd inverse step puts a unit parent in any ternary cylinder.
The parent is recoverable as the odd part of the child's negative odd update. -/
private theorem odd_preimage_in_class (k r y : ℕ) (hu : y%3 ≠ 0) :
    ∃ x e : ℕ, x ≡ r [MOD 3^k] ∧ x%2 = 1 ∧
      3*x-1 = 2^e*y ∧ x ≤ 2^(2*3^k)*y := by
  let v := r + 3^k
  have hv : 0 < v := by dsimp [v]; positivity
  have yc : y.Coprime 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  have zc : (3*v-1).Coprime 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  obtain ⟨e, hp, he, hz⟩ := choose_shift k y (3*v-1) yc zc
  have h : 2^e*y+1 ≡ 3*v [MOD 3^(k+1)] := by
    simpa only [show 3*v-1+1 = 3*v by omega] using hz.add_right 1
  have hthree : 3 ∣ 2^e*y+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h.of_dvd (by rw [pow_succ']; exact dvd_mul_right ..)).trans
      (dvd_mul_right 3 v).modEq_zero_nat
  obtain ⟨x, hx⟩ := hthree
  have hc : x ≡ v [MOD 3^k] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    rwa [← hx, ← pow_succ']
  have hvmod : v ≡ r [MOD 3^k] := by simp [v, Nat.ModEq]
  have even : 2 ∣ 2^e*y := dvd_mul_of_dvd_left (dvd_pow_self 2 hp.ne') y
  have hb := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  exact ⟨x, e, hc.trans hvmod, by omega, by omega, by omega⟩

private theorem odd_part_unique {i j y z : ℕ} (hy : y%2 = 1) (hz : z%2 = 1)
    (h : 2^i*y = 2^j*z) : y = z := by
  have ord (a n : ℕ) (hn : n%2 = 1) : (2^a*n).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self (by decide : Nat.Prime 2),
      Nat.factorization_eq_zero_of_not_dvd (by omega)]
    omega
  have hij : i = j := by rw [← ord i y hy, h, ord j z hz]
  subst j
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- Each ternary cylinder contains a power-sized family of distinct odd
predecessors of each eligible negative target, with a uniform height bound. -/
theorem minus_odd_cylinder_population (k r d a : ℕ) (ha : a%2 = 1) (hu : a%3 ≠ 0) :
    ∃ S : Finset ℕ, 2^d ≤ S.card ∧ ∀ x ∈ S, x ≡ r [MOD 3^k] ∧ x%2 = 1 ∧
      x ≤ 2^(2*3^k)*(22^d*a) ∧ x ∈ basin minusControl a := by
  classical
  obtain ⟨T, ht, hT⟩ := minus_branching_count ha hu d
  have pick (y : T) := odd_preimage_in_class k r y (hT y y.property).2.2.1
  choose x e spec using pick
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · have hinj : Function.Injective x := by
      intro y z h
      apply Subtype.ext
      apply odd_part_unique (hT y y.property).2.1 (hT z z.property).2.1
      rw [← (spec y).2.2.1, ← (spec z).2.2.1, h]
    simpa [Finset.card_image_of_injective _ hinj] using ht
  · intro m hm
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hc, ho, heq, hb⟩ := spec y
    obtain ⟨hyb, _, _, _, t, hit⟩ := hT y y.property
    refine ⟨hc, ho, hb.trans (Nat.mul_le_mul_left _ hyb), by omega, t+(e y+1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply]
    simpa only [minusControl, ho, Nat.one_ne_zero, ite_false, heq, minus_doubling_ladder] using hit

/-- Every ternary residue represented by a certified negative root bank has
at least this many odd integer aliases. No future deterministic stopping rule
can turn any of their trajectories into an actual bank hit. -/
theorem minus_permanent_bank_aliases (k d : ℕ) (bank : Finset ℕ)
    (known : ∀ z ∈ bank, z ∈ basin minusControl 1) {r : ℕ} (hr : r ∈ bank) :
    ∃ S : Finset ℕ, 2^d ≤ S.card ∧ ∀ x ∈ S,
      x ≡ r [MOD 3^k] ∧ r ∈ bank ∧ x%2 = 1 ∧ x ≤ 2^(2*3^k)*(22^d*5) ∧
      ∀ t : ℕ, minusControl^[t] x ∉ bank := by
  obtain ⟨S, hs, hS⟩ := minus_odd_cylinder_population k r d 5 (by decide) (by decide)
  refine ⟨S, hs, fun x hx => ?_⟩
  obtain ⟨hc, ho, hb, hm⟩ := hS x hx
  refine ⟨hc, hr, ho, hb, fun t h => ?_⟩
  obtain ⟨_, i, hi⟩ := known _ h
  exact Set.disjoint_left.mp minus_three_disjoint.1
    (show x ∈ basin minusControl 1 from
      ⟨hm.1, i+t, by rw [Function.iterate_add_apply, hi]⟩) hm

private theorem plus_doubling_ladder (k a : ℕ) : step^[k] (2^k*a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    simpa [step] using ih

/-- For a nontrivial odd offset prime to three (in particular 991), every
ternary cylinder contains an entire arithmetic progression of odd permanent
misses to any certified root bank. Its period gives the exact spacing. -/
theorem offset_bank_alias_progression {d : ℕ} (hd : d%2 = 1) (hd₁ : 1 < d)
    (hunit : d.Coprime 3) (k r : ℕ) (bank : Finset ℕ)
    (known : ∀ z ∈ bank, z ∈ basin (plusControl 3 d) 1) :
    ∃ b < 2*d*3^k, ∀ j : ℕ, let x := b+2*d*3^k*j
      x ≡ r [MOD 3^k] ∧ x%2 = 1 ∧ ∀ t : ℕ, (plusControl 3 d)^[t] x ∉ bank := by
  have hc : (2*d).Coprime (3^k) := ((by decide : Nat.Coprime 2 3).mul_left hunit).pow_right k
  let b := Nat.chineseRemainder hc d r
  refine ⟨b, Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity), fun j => ?_⟩
  dsimp only
  have h₁ : (b : ℕ)+2*d*3^k*j ≡ d [MOD 2*d] := by
    change ((b : ℕ)+2*d*3^k*j) % (2*d) = _
    rw [show 2*d*3^k*j = (2*d)*(3^k*j) by ring, Nat.add_mul_mod_self_left]
    exact b.property.1
  have h₂ : (b : ℕ)+2*d*3^k*j ≡ r [MOD 3^k] := by
    simpa [Nat.ModEq, show 2*d*3^k*j = 3^k*(2*d*j) by ring] using b.property.2
  have hh := h₁.of_dvd (dvd_mul_right 2 d)
  have hdvd : d ∣ (b : ℕ)+2*d*3^k*j := Nat.modEq_zero_iff_dvd.mp
    ((h₁.of_dvd (dvd_mul_left d 2)).trans (dvd_refl d).modEq_zero_nat)
  refine ⟨h₂, Eq.trans hh hd, fun t hit => ?_⟩
  obtain ⟨_, i, hi⟩ := known _ hit
  obtain ⟨n, hn⟩ := hdvd
  rw [← Function.iterate_add_apply, hn, Wave4.RedTeam.Controls.scaled_offset_orbit hd] at hi
  exact hd₁.ne' (Nat.dvd_one.mp ⟨_, hi.symm⟩)

/-- The same integer enters the ordinary root and a specified nonroot signed
cycle. This holds above every height in every invertible ternary cylinder. -/
theorem joint_signed_meeting_in_class (k r H a : ℕ) (hr : r.Coprime 3)
    (ha : a = 5 ∨ a = 17) :
    ∃ x : ℕ, H < x ∧ x ≡ r [MOD 3^k] ∧ x ∈ basin step 1 ∧
      x ∈ basin minusControl a ∧ x ∉ basin minusControl 1 := by
  have ac : a.Coprime 3 := by rcases ha with rfl | rfl <;> decide
  have apos : 0 < a := by omega
  obtain ⟨e, _, _, he⟩ := choose_shift k a r ac hr
  let D := 2*3^k
  have hD : 2^D ≡ 1 [MOD 3^(k+1)] := by
    have hm : 1 < 3^(k+1) := Nat.one_lt_pow (by omega) (by decide)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using
      (two_pow_mod_pow_three_eq_one_iff (k := k+1) (n := D) (by omega)).2 (by simp [D])
  let b := D*(H+1)+e
  have hbig : H < 2^b*a := by
    have h1 : H+1 ≤ D*(H+1) := Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity)
    have h2 := Nat.lt_two_pow_self (n := b)
    have h3 := Nat.le_mul_of_pos_right (2^b) apos
    dsimp [b] at *; omega
  have hc : 2^b*a ≡ r [MOD 3^(k+1)] := by
    have hper : 2^(D*(H+1)) ≡ 1 [MOD 3^(k+1)] := by simpa [pow_mul] using hD.pow (H+1)
    change 2^(D*(H+1)+e)*a ≡ r [MOD 3^(k+1)]
    rw [pow_add 2 (D*(H+1)) e, Nat.mul_assoc]
    simpa only [one_mul] using hper.mul he
  have hp : ∃ j, step^[j] a = 1 := by
    rcases ha with rfl | rfl
    · exact ⟨5, by decide⟩
    · exact ⟨12, by decide⟩
  obtain ⟨t, ht⟩ := hp
  have hminus := minus_ladder_mem apos b
  refine ⟨_, hbig, hc.of_dvd (by rw [pow_succ]; exact dvd_mul_right ..),
    ⟨by omega, t+b, by rw [Function.iterate_add_apply, plus_doubling_ladder, ht]⟩, hminus, ?_⟩
  rcases ha with rfl | rfl
  · exact (Set.disjoint_left.mp minus_three_disjoint.1.symm) hminus
  · exact (Set.disjoint_left.mp minus_three_disjoint.2.1.symm) hminus

end Collatz.Wave6.Meetings

namespace Collatz.Wave6.BackwardGrowth

open Collatz.Theory

private noncomputable abbrev q : ℝ := 6557 / 6250
private noncomputable abbrev p : ℝ := 2051 / 2000

private def weight (a : ℕ) : ℕ :=
  match a % 27 with
  | 2 => 2462 | 5 => 1023 | 8 => 1450 | 11 => 2078 | 14 => 1182
  | 17 => 2565 | 20 => 2130 | 23 => 1000 | 26 => 1872 | _ => 1

private def side (a : ℕ) : ℕ :=
  if a%9 = 2 then 2*((2*a-1)/3) else (2*a-1)/3

private def delay (a : ℕ) : ℕ := if a%9 = 2 then 6 else 1

/-- The existing modulo-27 weights support the larger growth factor. Division
by three in the second branch requires checking all lifts modulo 81. -/
private theorem weight_certificate {a : ℕ} (ha : a%3 = 2) :
    (weight a : ℝ) ≤ weight (4*a)/p^29 +
      (if a%9 = 5 then 0 else (weight (side a) : ℝ)/p^(delay a)) := by
  have tab : ∀ z : Fin 81, z.val%3 = 2 →
      (weight z : ℚ) ≤ weight (4*z.val)/(2051/2000 : ℚ)^29 +
        (if z.val%9 = 5 then 0 else (weight (side z) : ℚ)/(2051/2000 : ℚ)^(delay z)) := by
    decide +kernel
  let z : Fin 81 := ⟨a%81, Nat.mod_lt _ (by decide)⟩
  have h9 : z.val%9 = a%9 := by dsimp [z]; omega
  have wm {u v : ℕ} (h : u%27 = v%27) : weight u = weight v := by unfold weight; rw [h]
  have hs : weight (side z) = weight (side a) := by
    apply wm
    simp only [side, h9]; dsimp [z]; split <;> omega
  have ht := tab z (by dsimp [z]; omega)
  rw [wm (u := z.val) (v := a) (by dsimp [z]; omega),
    wm (u := 4*z.val) (v := 4*a) (by dsimp [z]; omega), hs,
    show delay z = delay a by simp only [delay, h9], h9] at ht
  by_cases h : a%9 = 5 <;> simp only [h, ite_true, ite_false] at ht ⊢ <;> rify at ht <;> exact ht

private theorem child_height {a b d n : ℕ} (hd : d ≤ n) (hb : (b : ℝ) ≤ a*q^d) :
    (b : ℝ)*q^(n-d) ≤ a*q^n := by
  calc
    _ ≤ (a*q^d)*q^(n-d) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd]

/-- Sharpened grid bound for each acyclic ordinary root in the residue
class two modulo three. The tree and its weights are exactly those of T3. -/
theorem improved_kl_tree (n a : ℕ) (ha : a%3 = 2) (hf : klAcyclic a) :
    klResidueWeight a*(2051/2000 : ℝ)^n ≤
      10000*((klTree a ((a : ℝ)*(6557/6250 : ℝ)^n)).card : ℝ) := by
  change (weight a : ℝ)*p^n ≤ 10000*((klTree a ((a : ℝ)*q^n)).card : ℝ)
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hn : n ≤ 29
    · have hw : weight a ≤ 3000 := by unfold weight; split <;> decide
      have hpow := pow_le_pow_right₀ (by norm_num [p] : (1 : ℝ) ≤ p) hn
      have hval : p^29 ≤ 3 := by norm_num [p]
      have hself := klTree_self (a := a) (X := (a:ℝ)*q^n) (by omega)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num [q]) (n := n)))
      have hcard : 1 ≤ ((klTree a ((a : ℝ)*q^n)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨a,hself⟩
      have bound := mul_le_mul (show (weight a : ℝ) ≤ 3000 by exact_mod_cast hw)
        (hpow.trans hval) (by positivity) (by norm_num)
      linarith
    · have shift (d : ℕ) (hd : d ≤ n) (w : ℝ) : w/p^d*p^n = w*p^(n-d) := by
        have hpow : p^n = p^d*p^(n-d) := by rw [← pow_add, Nat.add_sub_of_le hd]
        rw [hpow]; field_simp
      have hw := mul_le_mul_of_nonneg_right (weight_certificate ha) (by positivity : 0 ≤ p^n)
      rw [add_mul, shift 29 (by omega)] at hw
      have hparent : klParent (4*a) = a := by simp [klParent]
      have hb := ih (n-29) (by omega) (4*a) (by omega) (klAcyclic_child hf hparent)
      have hmain := klTree_mono_child hparent (child_height (d := 29) (by omega : 29 ≤ n)
        (show ((4*a : ℕ) : ℝ) ≤ a*q^29 by
          push_cast
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ a by positivity)
            (show 0 ≤ q^29-4 by norm_num [q])]))
      by_cases h : a%9 = 5
      · simp only [h, ite_true, zero_mul, add_zero] at hw
        exact (hw.trans hb).trans (by exact_mod_cast Nat.mul_le_mul_left 10000 (Finset.card_le_card hmain))
      · have hs : (side a)%3 = 2 ∧ klParent (side a) = a ∧ 4*a ≠ side a := by
          unfold side klParent; split <;> split_ifs <;> omega
        have hd : 0 < delay a ∧ delay a ≤ 6 := by unfold delay; split <;> decide
        have hsheight : (side a : ℝ) ≤ a*q^(delay a) := by
          by_cases h₂ : a%9 = 2
          · simp only [side, delay, h₂, ite_true]
            have hnat : 3 * (2*((2*a-1)/3)) ≤ 4*a := by omega
            have hcast : (3 : ℝ)*((2*((2*a-1)/3) : ℕ) : ℝ) ≤ 4*a := by exact_mod_cast hnat
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ a by positivity)
              (show 0 ≤ 3*q^6-4 by norm_num [q])]
          · simp only [side, delay, h₂, ite_false, pow_one]
            have hnat : (2*a-1)/3 ≤ a := by omega
            have hcast : (((2*a-1)/3 : ℕ) : ℝ) ≤ a := by exact_mod_cast hnat
            linarith [show (0 : ℝ) ≤ a by positivity]
        have hside := klTree_mono_child hs.2.1 (child_height (by omega : delay a ≤ n) hsheight)
        have hcount := Finset.card_le_card (Finset.union_subset hmain hside)
        rw [Finset.card_union_of_disjoint (klTree_disjoint hf hparent hs.2.1 hs.2.2)] at hcount
        have hsub := ih (n-delay a) (by omega) (side a) hs.1 (klAcyclic_child hf hs.2.1)
        simp only [h, ite_false, shift (delay a) (by omega)] at hw
        apply (hw.trans (add_le_add hb hsub)).trans
        rw [← mul_add]
        exact_mod_cast Nat.mul_le_mul_left 10000 hcount

/-- Refined exponent from the integer certificate. -/
noncomputable def improvedKLExponent : ℝ := Real.logb (6557/6250) (2051/2000)

theorem improvedKLExponent_gt : (21/40 : ℝ) < improvedKLExponent := by
  apply (Real.lt_logb_iff_rpow_lt (by norm_num [q]) (by norm_num [p])).2
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 40)).1
  rw [← Real.rpow_mul (by positivity)]
  norm_num [p, q, show (21/40 : ℝ)*40 = 21 by norm_num]

theorem klExponent_lt_improved : klExponent < improvedKLExponent := by
  refine lt_trans ?_ improvedKLExponent_gt
  apply (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).2
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 40)).1
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 21/20)]
  norm_num

/-- Every positive cutoff has this many genuine ordinary root predecessors.
The geometric grid is interpolated with a single absolute constant. -/
theorem improved_root_predecessors (X : ℕ) (hX : 1 ≤ X) :
    (1/100 : ℝ)*(X : ℝ)^improvedKLExponent ≤ predecessorCount 1 X := by
  have hq : 1 < q := by norm_num [q]
  have hγ : 0 ≤ improvedKLExponent := by linarith [improvedKLExponent_gt]
  have hγ₁ : improvedKLExponent ≤ 1 := by
    change Real.logb q p ≤ 1
    apply (Real.logb_le_iff_le_rpow hq (by norm_num [p])).2
    norm_num [p,q]
  have hpow : q^improvedKLExponent = p :=
    Real.rpow_logb (by norm_num [q]) hq.ne' (by norm_num [p])
  have hscale : (1/100 : ℝ)*(5*q)^improvedKLExponent ≤ 1023/10000 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num [q] : (1:ℝ) ≤ 5*q) hγ₁
    rw [Real.rpow_one] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/100)).trans (by norm_num [q])
  by_cases h : 5 ≤ X
  · have h₅ : (5:ℝ) ≤ X := by exact_mod_cast h
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (show (1:ℝ) ≤ (X:ℝ)/5 by linarith) hq
    have hlow : 5*q^n ≤ (X:ℝ) := by linarith
    have hhigh : (X:ℝ) ≤ (5*q)*q^n := by
      rw [pow_succ] at hhi
      calc
        (X:ℝ) ≤ (q^n*q)*5 := ((div_lt_iff₀ (by norm_num : (0:ℝ) < 5)).mp hhi).le
        _ = _ := by ring
    have htree := improved_kl_tree n 5 (by decide) klAcyclic_five
    change (1023:ℝ)*p^n ≤ 10000*((klTree 5 ((5:ℝ)*q^n)).card : ℝ) at htree
    calc
      (1/100:ℝ)*(X:ℝ)^improvedKLExponent ≤ (1/100)*((5*q)*q^n)^improvedKLExponent :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhigh hγ) (by norm_num)
      _ = (1/100*(5*q)^improvedKLExponent)*p^n := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by positivity), hpow]
        ring
      _ ≤ (1023/10000)*p^n := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ ((klTree 5 (5*q^n)).card : ℝ) := by linarith
      _ ≤ predecessorCount 1 X := by exact_mod_cast klTree_five_le_predecessorCount hlow
  · have hsmall : (X:ℝ) ≤ 5*q := by
      have : (X:ℝ) < 5 := by exact_mod_cast lt_of_not_ge h
      linarith
    have one : 1 ≤ predecessorCount 1 X := by
      classical
      unfold predecessorCount countingFn
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by decide,hX⟩, 0, rfl⟩⟩
    calc
      (1/100:ℝ)*(X:ℝ)^improvedKLExponent ≤ (1/100)*(5*q)^improvedKLExponent :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsmall hγ) (by norm_num)
      _ ≤ 1023/10000 := hscale
      _ ≤ 1 := by norm_num
      _ ≤ predecessorCount 1 X := by exact_mod_cast one

end Collatz.Wave6.BackwardGrowth

-- Axiom audit
#print axioms Collatz.Wave6.FineScale.prefixFold_eq
#print axioms Collatz.Wave6.FineScale.dyadicOffset_inj
#print axioms Collatz.Wave6.FineScale.prefixPoint_inj
#print axioms Collatz.Wave6.FineScale.prefix_first_moment
#print axioms Collatz.Wave6.FineScale.prefix_wrap_loss
#print axioms Collatz.Wave6.FineScale.pushMass_test
#print axioms Collatz.Wave6.FineScale.syr_binary_stationary
#print axioms Collatz.Wave6.FineScale.fine_energy
#print axioms Collatz.Wave6.FineScale.convolution_fineTV
#print axioms Collatz.Wave6.FineScale.fourier_syr_project
#print axioms Collatz.Wave6.FineScale.syr_high_cap
#print axioms Collatz.Wave6.FineScale.fourier_tailMass
#print axioms Collatz.Wave6.FineScale.tao_tail_fineTV
#print axioms Collatz.Wave6.FineScale.sliceMass_test
#print axioms Collatz.Wave6.FineScale.sliceMass_total
#print axioms Collatz.Wave6.FineScale.prefix_collision
#print axioms Collatz.Wave6.FineScale.tao_conditioned_slice_tv
#print axioms Collatz.Wave6.FineScale.coarse_haar_eq
#print axioms Collatz.Wave6.FineScale.syr_coarse_test
#print axioms Collatz.Wave6.FineScale.syr_coarse_marginal
#print axioms Collatz.Wave6.FineScale.syr_coarse_haar
#print axioms Collatz.Wave6.FineScale.syr_fineTV_telescope
#print axioms Collatz.Wave6.FineScale.syr_fineTV_of_adjacent_power
#print axioms Collatz.Wave6.FineScale.syr_prop_1_14_of_adjacent
#print axioms Collatz.Wave6.FineScale.fineTV_sum
#print axioms Collatz.Wave6.FineScale.fineTV_le_mass
#print axioms Collatz.Wave6.FineScale.bitNum_inj
#print axioms Collatz.Wave6.FineScale.bitNum_moment
#print axioms Collatz.Wave6.FineScale.syr_binary_words
#print axioms Collatz.Wave6.FineScale.fiber_packing
#print axioms Collatz.Wave6.FineScale.bitGroup_eq_convolution
#print axioms Collatz.Wave6.FineScale.binary_collision
#print axioms Collatz.Wave6.FineScale.good_bit_group
#print axioms Collatz.Wave6.FineScale.syr_binary_groups
#print axioms Collatz.Wave6.FineScale.binary_adjacent_estimate
#print axioms Collatz.Wave6.FineScale.adjacent_of_binary_estimate
#print axioms Collatz.Wave6.FineScale.tao_prop_1_14_tv
#print axioms Collatz.Wave6.FineScale.tao_prop_1_14
#print axioms Collatz.Wave6.FineScale.mean_conditionalTV
#print axioms Collatz.Wave6.FineScale.tao_prop_1_14_exceptional_fibers
#print axioms Collatz.Wave6.Meetings.residueInverseMatrix_reindex
#print axioms Collatz.Wave6.Meetings.residueInverseMatrix_charpoly
#print axioms Collatz.Wave6.Meetings.signed_inverse_charpoly
#print axioms Collatz.Wave6.Meetings.minus_odd_cylinder_population
#print axioms Collatz.Wave6.Meetings.minus_permanent_bank_aliases
#print axioms Collatz.Wave6.Meetings.offset_bank_alias_progression
#print axioms Collatz.Wave6.Meetings.joint_signed_meeting_in_class
#print axioms Collatz.Wave6.BackwardGrowth.improved_kl_tree
#print axioms Collatz.Wave6.BackwardGrowth.improvedKLExponent_gt
#print axioms Collatz.Wave6.BackwardGrowth.klExponent_lt_improved
#print axioms Collatz.Wave6.BackwardGrowth.improved_root_predecessors
