import Collatz.Theory.KrasikovLagariasLP
import Collatz.Wave8.HarmonicMeetingsAndQuantTao
import Collatz.Wave8.Wave8RedTeam
import Collatz.Wave8.SixtyPlusCircuits

/-! # Survivor-conditioned banks and quantitative bounds on the frozen root basin -/

local elab "w5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.TaoProp117AndTransfer
      (`Collatz.Wave5 ++ n.getId.eraseMacroScopes))

local elab "w6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.TaoFineScaleAndMeetings
      (`Collatz.Wave6.FineScale ++ n.getId.eraseMacroScopes))


namespace Collatz.Wave9.Effective

open Collatz.Wave5 Collatz.Wave4 Collatz.Theory
open scoped BigOperators
noncomputable section

/-- Phase distance used at Fourier exponent six. -/
def phase : ℝ := 1 / 10^24

theorem phase_pos : 0 < phase := by norm_num [phase]
theorem phase_small : 33*(8*phase) < 1 := by norm_num [phase]

private def quota : ℕ := 10^56
private def width : ℕ := 80*(2*quota)+2
private def rowPeriod (W : ℕ) := 4000000000 * 2^W + 200000000000
/-- Depth and time cutoffs for the primitive character deep-triangle estimate. -/
def deepS : ℕ := max 11264 ((rowPeriod width)^2 + 100*(width+20) + 10)
def deepR : ℕ := 440*(16*(2*quota)+0+4)

set_option maxRecDepth 4000 in
private theorem rowAt (ε η M : ℝ) (W P : ℕ) (hε : 0<ε) (hη : 0<η)
    (hsmall : 33*(8*ε)<1) (hM : 1 ≤ M) (hηM₂ : 1 ≤ η*M^2)
    (htiny : ε*(M+3) ≤ η/1000) (hp : (2:ℝ)^W < (P:ℝ)*η) (hm : 40*(M+1)<P)
    (m : ℕ) (ξ : ZMod (3^(2*m))) (j B s a b : ℕ) (L : ℤ)
    (hs : P^2 + 100*(W+20)+10 ≤ s) (hb : 0<b) (hbW : b≤W)
    (hL : L≠0) (htri : InPhaseTriangle ξ (8*ε) L j B) (htop : triangleTop L=B+s) :
    expectedRowCount ξ ε a j B (B+s+b) ≤ η := by
  classical
  have hMpos : 0 < M := zero_lt_one.trans_le hM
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
    (w5% central_row_card) ξ hε.le hsmall hb hN hbudget hL htri htop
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

private theorem slabPrices (L : ℕ) (hL : 256 ≤ L) :
    (3/4:ℝ)^(8*L) + (((8*L:ℕ):ℝ)+1)*(1/2:ℝ)^(8*L) + 3/(33/32:ℝ)^(8*L) +
      (2:ℝ)^L*(7/8:ℝ)^(8*L) + ((4:ℝ)/(4/3)^8)^(8*L) ≤ 1/16000000 := by
  let g : ℝ := (7/8 : ℝ)^L
  have cap (v : ℝ) (hn : 0 ≤ v) (hv : v ≤ 7/8) : v^L ≤ g := pow_le_pow_left₀ hn hv _
  have a : (3/4:ℝ)^(8*L) ≤ g := by
    rw [pow_mul]; exact cap _ (by norm_num) (by norm_num)
  have c : 3/(33/32:ℝ)^(8*L) ≤ 3*g := by
    rw [pow_mul, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (cap _ (by norm_num) (by norm_num)) (by norm_num)
  have d : (2:ℝ)^L*(7/8:ℝ)^(8*L) ≤ g := by
    rw [pow_mul, ← mul_pow]; exact cap _ (by norm_num) (by norm_num)
  have e : ((4:ℝ)/(4/3)^8)^(8*L) ≤ g := by
    rw [pow_mul]; exact cap _ (by norm_num) (by norm_num)
  have linear : ((8*L:ℕ):ℝ)+1 ≤ 8*(2:ℝ)^L := by
    have hh : (L:ℝ)+1 ≤ (2:ℝ)^L := by exact_mod_cast (Nat.succ_le_of_lt L.lt_two_pow_self)
    push_cast
    linarith
  have b : (((8*L:ℕ):ℝ)+1)*(1/2:ℝ)^(8*L) ≤ 8*g := by
    calc
      _ ≤ (8*(2:ℝ)^L)*(1/2:ℝ)^(8*L) := mul_le_mul_of_nonneg_right linear (by positivity)
      _ = 8*(2*(1/2:ℝ)^8)^L := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cap _ (by norm_num) (by norm_num)) (by norm_num)
  have gt : g ≤ (1/2:ℝ)^32 := calc
    _ ≤ (7/8:ℝ)^(8*32 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have ht : 14*(1/2:ℝ)^32 ≤ 1/16000000 := by norm_num
  linarith

private theorem supplyAt (L strip B s r : ℕ) (hL : 256 ≤ L)
    (hs : 11264 ≤ s) (hr : 440*(16*L+strip+4) ≤ r) (hheight : (2:ℝ)^s ≤ 9^r) :
    renewalMean (7*r/8) (fun l ↦ if slabMarks (B+s+strip) (B+s+strip+(80*L+2)) B l ≤ L
      then 1 else 0) ≤ 1/8000000 := by
  let h := (s+strip+10)/11
  have high : s+strip ≤ 11*h := by dsimp [h]; omega
  have hstrict : (31/32:ℝ)^h ≤ 1/16000000 := calc
    _ ≤ (31/32:ℝ)^(32*32 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by dsimp [h]; omega)
    _ ≤ (1/2:ℝ)^32 := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by norm_num
  have small := slabPrices L hL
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
    apply (w5% renewal_mono_unit)
    · intro l; split <;> norm_num
    · intro l
      by_cases h₀ : B+2*(3*h)+l.sum ≤ B+s+strip
      · have h₁ : l.sum+2*(3*h) ≤ 11*h := by omega
        simp [h₀, h₁]
      · simp only [h₀, ite_false]; split <;> norm_num
    · intro l; split <;> norm_num
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
  have mono := (w5% rareSlab_extend) (B+s+strip) (B+s+strip+(80*L+2)) L ((3*h+8*L)+8*L) z B
  rw [hz, Nat.add_comm _ z]
  apply mono.trans
  have supply := slab_mark_supply (3*h) (8*L) (8*L) (B+s+strip) B L (by omega)
  rw [show B+s+strip+10*(8*L)+2 = B+s+strip+(80*L+2) by omega] at supply
  apply supply.trans
  linarith

set_option maxRecDepth 4000 in
private theorem deepAt (M W : ℕ) (hW : W = 80*(2*M)+2)
    (hquota : 256 ≤ 2*M) (atten : Real.exp (-2*phase^2*M) ≤ 1/8000000)
    (m : ℕ) (ξ : ZMod (3^(2*m))) (j r B s : ℕ) (L : ℤ)
    (hjr : j+r=m) (hr : 440*(16*(2*M)+0+4) ≤ r)
    (hs1 : 11264 ≤ s) (hs2 : (rowPeriod W)^2+100*(W+20)+10 ≤ s)
    (hn : L ≠ 0) (htri : InPhaseTriangle ξ (8*phase) L j B) (htop : triangleTop L=B+s) :
    whiteLaplace ξ phase (7*r/8) j B ≤ (1/1000000:ℝ)/2 := by
  have hM : 0 < M := by omega
  have hM' : (0:ℝ) < M := by positivity
  have hbound := (triangle_height_budget hjr hn htri htop).trans
    (mul_le_of_le_one_right (by positivity) (show 8*phase ≤ 1 by norm_num [phase]))
  have rare := supplyAt (2*M) 0 B s r hquota hs1 hr hbound
  simp only [Nat.add_zero] at rare
  let lo := B+s
  have hrw (i : ℕ) (hi : i ∈ Finset.Ioc lo (lo+W)) :
      expectedRowCount ξ phase (7*r/8) j B i ≤ (1/4000000000:ℝ) := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp hi
    have hp : (2:ℝ)^W < (rowPeriod W:ℝ)*(1/4000000000) := by
      simp only [rowPeriod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      linarith
    have hm : (40:ℝ)*(4000000000+1) < rowPeriod W := by
      simp only [rowPeriod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      linarith [show (0:ℝ) ≤ 2^W by positivity]
    have hh := rowAt phase (1/4000000000) 4000000000 W (rowPeriod W)
      (by norm_num [phase]) (by norm_num) (by norm_num [phase]) (by norm_num)
      (by norm_num) (by norm_num [phase]) hp hm m ξ j B s (7*r/8) (i-lo) L
      hs2 (by omega) (by omega) hn htri htop
    change expectedRowCount ξ phase (7*r/8) j B (lo+(i-lo)) ≤ _ at hh
    rwa [Nat.add_sub_of_le hi₁.le] at hh
  have mass : (∑ i ∈ Finset.Ioc lo (lo+W), expectedRowCount ξ phase (7*r/8) j B i) ≤
      (W:ℝ)*(1/4000000000) := (Finset.sum_le_sum hrw).trans_eq (by simp)
  have hwidth : (W:ℝ) ≤ 162*(M:ℝ) := by
    exact_mod_cast (show W ≤ 162*M by omega)
  have hfrac : (∑ i ∈ Finset.Ioc lo (lo+W), expectedRowCount ξ phase (7*r/8) j B i) /
      M ≤ 1/8000000 := by
    apply (div_le_iff₀ hM').mpr
    linarith
  have hw := whiteLaplace_slab_bound ξ phase lo (lo+W) (7*r/8) j B M hM
  rw [← hW] at rare
  change renewalMean (7*r/8) (fun l ↦ if slabMarks lo (lo+W) B l ≤ 2*M then 1 else 0)
    ≤ 1/8000000 at rare
  linarith

/-- A numerical version of the deep-triangle estimate at the precision needed
for Proposition 1.17 with Fourier exponent six. -/
theorem deepEffective (m : ℕ) (ξ : ZMod (3^(2*m))) (_hu : IsUnit ξ)
    (j r B s : ℕ) (L : ℤ) (hjr : j + r = m) (hr : deepR ≤ r) (hs : deepS ≤ s) (hn : L ≠ 0)
    (htri : InPhaseTriangle ξ (8*phase) L j B) (htop : triangleTop L=B+s) :
    whiteLaplace ξ phase (7*r/8) j B ≤ (1/1000000:ℝ)/2 := by
  have atten : Real.exp (-2*phase^2*quota) ≤ 1/8000000 := by
    have h : 8000000 ≤ Real.exp (2*phase^2*quota) :=
      (show (8000000:ℝ) ≤ 2*phase^2*quota+1 by norm_num [phase, quota]).trans
        (Real.add_one_le_exp _)
    rw [show -2*phase^2*(quota:ℝ) = -(2*phase^2*quota) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  exact deepAt quota width rfl (by norm_num [quota]) atten m ξ j r B s L hjr hr
    ((le_max_left ..).trans hs) ((le_max_right ..).trans hs) hn htri htop

end
end Collatz.Wave9.Effective


namespace Collatz.Wave9.Effective

open Collatz.Wave4 Collatz.Wave5 Collatz.Theory
open scoped BigOperators

private theorem phase_price : 1 / (10:ℝ)^48 ≤ 1 - Real.exp (-2*phase^2) := by
  rw [show -2*phase^2 = -(2*phase^2) by ring, Real.exp_neg]
  have h := inv_anti₀ (by positivity : 0 < 2*phase^2+1) (Real.add_one_le_exp (2*phase^2))
  have hn : 1 / (10:ℝ)^48 ≤ 1 - (2*phase^2+1)⁻¹ := by norm_num [phase]
  linarith

/-- Number of successive trials in the shallow-triangle estimate. -/
def trialCount (S : ℕ) : ℕ := 10^56 * 4^(S+1)

def blockBound (S R : ℕ) : ℕ :=
  R+(S+1)+trialCount S*(S+1)+40*(trialCount S*(S+1)+2)

def blockCutoff : ℕ := blockBound deepS deepR

/-- Fixed cutoffs for the nine-tenths contraction in the Wave 5 renewal proof. -/
private theorem blockAt (S R : ℕ)
    (large : ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ (j r B s : ℕ) (L : ℤ),
      j+r=m → R ≤ r → S ≤ s → L ≠ 0 → InPhaseTriangle ξ (8*phase) L j B →
      triangleTop L = B+s → whiteLaplace ξ phase (7*r/8) j B ≤ (1/1000000:ℝ)/2) :
    ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ j r B : ℕ, j+r=m →
      blockBound S R ≤ r →
      whiteLaplace ξ phase (r-(r+9)/10) j B ≤ (1/1000000 : ℝ) := by
  let ε := phase
  let q := (1/1000000 : ℝ)
  have hε : 0 < ε := phase_pos
  have hsmall : 33*(8*ε)<1 := phase_small
  have hq : 0 < q := by norm_num [q]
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
      linarith [((w5% whiteLaplace_unit) ξ ε (7*r/8) j B).2]
    | succ l ih =>
      rw [Nat.succ_mul l N] at hr ⊢
      rcases cases' m ξ hξ j r B hjr (by omega) with H | H
      · exact (((w5% whiteLaplace_longer) ξ ε (by omega) j B).trans H).trans
          (le_add_of_nonneg_right (pow_nonneg hp _))
      · have next (T : ℕ) : whiteLaplace ξ ε (l*N+7*r/8) (j+N) T ≤ q/2+p^l :=
          ((w5% whiteLaplace_longer) ξ ε (show l*N+7*(r-N)/8 ≤ l*N+7*r/8 by omega) _ _).trans
            (ih (j+N) (r-N) T (by omega) (by omega))
        rw [show l*N+N+7*r/8=N+(l*N+7*r/8) by omega]
        calc
          _ ≤ whiteLaplace ξ ε N j B * (q/2+p^l) := whiteLaplace_block_le ξ ε _ _ _ _ next
          _ ≤ p*(q/2+p^l) := mul_le_mul_of_nonneg_right H (by positivity)
          _ ≤ _ := by rw [mul_add, pow_succ']; nlinarith
  let l := trialCount S
  have hl : p^l < q/2 := by
    have hm : (10:ℝ)^8 ≤ (l:ℝ)*(1-p) := by
      have hcast : (l : ℝ) = 10^56 * (4:ℝ)^N := by
        change ((10^56 * 4^N : ℕ) : ℝ) = _
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hcancel : (4:ℝ)^N * (1/4:ℝ)^N = 1 := by rw [← mul_pow]; norm_num
      have hprice : 1 / (10:ℝ)^48 ≤ c := phase_price
      calc
        (10:ℝ)^8 ≤ 10^56*c := by linarith
        _ = (l:ℝ)*(1-p) := by
          rw [hcast]
          dsimp only [p,v]
          rw [sub_sub_cancel]
          linear_combination -(10:ℝ)^56 * c * hcancel
    have hbp : p ≤ Real.exp (-(1-p)) := by linarith [Real.add_one_le_exp (-(1-p))]
    calc
      p^l ≤ (Real.exp (-(1-p)))^l := pow_le_pow_left₀ hp hbp _
      _ = (Real.exp ((l:ℝ)*(1-p)))⁻¹ := by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
      _ ≤ ((10:ℝ)^8)⁻¹ := inv_anti₀ (by positivity) (by
        linarith [Real.add_one_le_exp ((l:ℝ)*(1-p))])
      _ < q/2 := by norm_num [q]
  change ∀ m ξ, IsUnit ξ → ∀ j r B, j+r=m → R+N+l*N+40*(l*N+2) ≤ r → _
  intro m ξ hξ j r B hjr hr
  have H := trials l m ξ hξ j r B hjr (by omega)
  have longer : l*N+7*r/8 ≤ r-(r+9)/10 := by omega
  exact (((w5% whiteLaplace_longer) ξ ε longer _ _).trans H).trans (by linarith)

/-- Wave 5's strong induction with the base cutoff kept in the conclusion. -/
private theorem whiteEffective (A : ℝ) (hA : 0 ≤ A) {ε : ℝ} (R : ℕ)
    (hb : ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ j r B : ℕ, j+r=m →
      R ≤ r → whiteLaplace ξ ε (r-(r+9)/10) j B ≤ ((10:ℝ)^A)⁻¹) :
    ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ r j B : ℕ, j+r=m →
      whiteLaplace ξ ε r j B * (r : ℝ)^A ≤ ((R:ℝ)+2)^A := by
  let K := ((R:ℝ)+2)^A
  intro m ξ hξ r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro j B hmr
    by_cases small : r < R+2
    · have hr : (r : ℝ) ≤ R+2 := by exact_mod_cast small.le
      exact (mul_le_of_le_one_left (by positivity) ((w5% whiteLaplace_unit) ξ ε r j B).2).trans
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

private theorem fourier_of_white (A : ℝ) (hA : 0 ≤ A) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ z : ZMod (3^(2*m)), IsUnit z →
      whiteLaplace z ε m 0 0 * (m:ℝ)^A ≤ C) :
    ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ max 1 (C*3^A) * (k : ℝ)^(-A) := by
  let K := max 1 (C * 3^A)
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

/-- A numerical prefactor for the exact primitive Fourier exponent used downstream. -/
noncomputable def fourierConstant : ℝ := max 1 (((blockCutoff:ℝ)+2)^6 * 3^6)

theorem fourierConstant_pos : 0 < fourierConstant :=
  lt_of_lt_of_le zero_lt_one (le_max_left ..)

private theorem sixFromBlock (R : ℕ)
    (block : ∀ (m : ℕ) (ξ : ZMod (3^(2*m))), IsUnit ξ → ∀ j r B : ℕ, j+r=m →
      R ≤ r → whiteLaplace ξ phase (r-(r+9)/10) j B ≤ (1/1000000 : ℝ))
    (k : ℕ) (hk : 1 ≤ k) (ξ : ZMod (3^k)) (hu : IsUnit ξ) :
    ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ max 1 (((R:ℝ)+2)^6 * 3^6) * (k : ℝ)^(-(6 : ℝ)) := by
  have hb := whiteEffective (6:ℝ) (by norm_num) R (ε := phase) (by
    simpa only [Real.rpow_ofNat, one_div, show (10:ℝ)^6 = 1000000 by norm_num] using block)
  have h := fourier_of_white (6:ℝ) (by norm_num) phase_pos
    (by positivity : 0 < ((R:ℝ)+2)^(6:ℝ))
    (fun m _ z hz => hb m z hz m 0 0 (by omega)) k hk ξ hu
  simpa only [Real.rpow_ofNat] using h

theorem fourier_six (k : ℕ) (hk : 1 ≤ k) (ξ : ZMod (3^k)) (hu : IsUnit ξ) :
    ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ fourierConstant * (k : ℝ)^(-(6 : ℝ)) :=
  sixFromBlock (blockBound deepS deepR) (blockAt deepS deepR deepEffective) k hk ξ hu

end Collatz.Wave9.Effective


namespace Collatz.Wave9.Effective

open Collatz.Theory Collatz.Wave5 Collatz.Wave6.FineScale
open scoped BigOperators

/-- A numerical primitive Fourier bound of order six, with the full conductor range. -/
def FourierSixBound (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ξ : ZMod (3^k), IsUnit ξ →
    ‖fourierCoeff (3^k) (syrMass k) ξ‖ ≤ C * (k : ℝ)^(-(6 : ℝ))

private theorem highSix {C : ℝ} (hC : 0 < C) (hcap : FourierSixBound C)
    (h d : ℕ) (hh : 1 ≤ h) :
    ∀ ξ : ZMod (3^(h+d)), ¬3^d ∣ ξ.val →
      ‖fourierCoeff _ (syrMass (h+d)) ξ‖ ≤ C * (h:ℝ)^(-(6:ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro ξ high
    by_cases hu : IsUnit ξ
    · refine (hcap _ (by omega) ξ hu).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<h by omega))
        (by exact_mod_cast (show h ≤ h+(d+1) by omega)) (by norm_num)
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

private theorem tailSix {C : ℝ} (hC : 0 < C) (hcap : FourierSixBound C)
    (r h d l : ℕ) (hh : 1 ≤ h) (p : ZMod (3^(r+(h+d))) → ℂ) :
    fineTV (r+(h+d)) (r+h) (zmodConv _ p (tailMass r (h+d) l)) ≤
      Real.sqrt ((C*(h:ℝ)^(-(6:ℝ)))^2 *
        ((3:ℝ)^(r+(h+d)) * ∑ x, ‖p x‖^2)) / 2 := by
  apply convolution_fineTV _ _ (by omega)
  intro ξ hx
  rw [show r+(h+d)-(r+h)=d by omega] at hx
  rw [fourier_tailMass]
  exact highSix hC hcap h d hh _ ((w6% high_tail) r h d l ξ hx)

private theorem goodSix {C : ℝ} (hC : 0 < C) (hcap : FourierSixBound C)
    (n l r b : ℕ) (hb : 1 ≤ b) (hr : b+r ≤ n) (hN : (3:ℝ)^(n+1) ≤ 2*2^l) :
    fineTV (n+1) n (bitGroup (n+1) l r) ≤
      C*(b:ℝ)^(-(6:ℝ))*Real.sqrt (2+(l:ℝ)/2)/2 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  have hh : b ≤ h := by omega
  have bound := tailSix hC hcap r h 1 l (by omega) (binaryPrefix (r+(h+1)) l r)
  rw [← bitGroup_eq_convolution r (h+1) l] at bound
  have en := binary_collision (r+(h+1)) l r hN
  have mag : C*(h:ℝ)^(-(6:ℝ)) ≤ C*(b:ℝ)^(-(6:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<b by omega))
      (by exact_mod_cast hh) (by norm_num)
  apply bound.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_le_mul mag (Real.sqrt_le_sqrt en) (Real.sqrt_nonneg _) (by positivity)

/-- Bernoulli's inequality replaces the unspecified bounded-range witness
in the adjacent-digit estimate. -/
private theorem geometricMoment (b : ℕ) :
    (b : ℝ)^4 * (((3/2 : ℝ)^32 / 2^19)^b) ≤ (25 : ℝ)^4 := by
  let q : ℝ := 26/25
  let p : ℝ := (3/2 : ℝ)^32 / 2^19
  have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/25) b
  rw [show (1:ℝ)+1/25 = q by norm_num [q]] at hb
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b)
    (show (b:ℝ) ≤ 25*q^b by linarith) 4
  have hp : 0 ≤ p := by norm_num [p]
  have hq : 0 ≤ q := by norm_num [q]
  have hpq : q^4*p ≤ 1 := by norm_num [p,q]
  calc (b:ℝ)^4 * p^b ≤ (25*q^b)^4 * p^b := mul_le_mul_of_nonneg_right hpow (pow_nonneg hp _)
       _ = (25:ℝ)^4 * (q^4*p)^b := by rw [mul_pow, mul_pow, pow_right_comm q b 4]; ring
       _ ≤ _ := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (mul_nonneg (pow_nonneg hq _) hp) hpq)

/-- Explicit transfer from the order-six Fourier constant to the full ℓ¹
constant for the finite-conductor exponent 1.7. -/
noncomputable def fineFromFourier (C : ℝ) : ℝ :=
  2 * ((1 + (1105*C + (3/2:ℝ)^32 * 25^4)) * 40^4)

set_option maxRecDepth 4096 in
private theorem adjacentFour {C : ℝ} (hC : 0 < C) (hcap : FourierSixBound C)
    (n : ℕ) : fineTV (n+1) n (syrMass (n+1)) ≤
      ((1+(1105*C+(3/2:ℝ)^32*25^4))*40^4) / ((n+1:ℕ):ℝ)^4 := by
  let A : ℕ := 4
  let T := (3/2:ℝ)^32
  let p := T / 2^19
  let E := 1105*C + T*(25:ℝ)^4
  have hE : 0 ≤ E := by dsimp [E,T]; positivity
  let F (i : ℕ) := fineTV (i+1) i (syrMass (i+1))
  have cap := (w6% binary_aggregate) (A := 6) hC (goodSix hC hcap)
  change F n ≤ ((1+E)*40^A) / ((n+1:ℕ):ℝ)^A
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hn : 40 ≤ n
  · let b := (n+1)/20
    let L := Nat.log 2 (3^(n+1))
    have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
    have hb0 : (0:ℝ) < b := by linarith
    have hl : L ≤ 32*(b+1) := by
      have h := (w6% binary_length_budget) (n+1)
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
    have moment : (b:ℝ)^A * p^b ≤ (25:ℝ)^4 :=
      geometricMoment b
    have tail : (3/2:ℝ)^L / 2^(19*b) ≤ T * (25:ℝ)^4 / (b:ℝ)^A := by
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

theorem fine_scale_of_fourier_six {C : ℝ} (hC : 0 < C) (hcap : FourierSixBound C)
    (m d : ℕ) (hm : 1 ≤ m) :
    (∑ x : ZMod (3^(m+d)), |syrLaw (m+d) x -
        syrLaw m (coarseProj m d x) / (3:ℝ)^d|) ≤ fineFromFourier C * (m:ℝ)^(-(1.7:ℝ)) := by
  let K : ℝ := (1 + (1105*C+(3/2:ℝ)^32*25^4))*40^4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := syr_fineTV_of_adjacent_power 2 K hK (fun k _ => adjacentFour hC hcap k) m d hm
  rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg m)] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hm : (1:ℝ) ≤ m) (by norm_num : -((2:ℕ):ℝ) ≤ -(1.7:ℝ))) hK)
  rw [(w6% scales_eq)] at he
  have eq (x : ZMod (3^(m+d))) :
      ‖syrMass (m+d) x - syrMass m (coarseProj m d x) / (3:ℂ)^d‖ =
      |syrLaw (m+d) x - syrLaw m (coarseProj m d x) / (3:ℝ)^d| := by
    have heq := Complex.norm_real (syrLaw (m+d) x - syrLaw m (coarseProj m d x) / (3:ℝ)^d)
    push_cast at heq
    simpa only [syrMass, Real.norm_eq_abs] using heq
  simp_rw [eq] at he
  change _ ≤ (2*K) * (m:ℝ)^(-(1.7:ℝ))
  linarith

noncomputable def fineConstant : ℝ := fineFromFourier fourierConstant

theorem fineConstant_pos : 0 < fineConstant := by
  have hc := fourierConstant_pos
  unfold fineConstant fineFromFourier
  positivity

theorem fineMix (m d : ℕ) (hm : 1 ≤ m) :
    (∑ x : ZMod (3^(m+d)), |syrLaw (m+d) x -
        syrLaw m (coarseProj m d x) / (3:ℝ)^d|) ≤ fineConstant * (m:ℝ)^(-(1.7:ℝ)) :=
  fine_scale_of_fourier_six fourierConstant_pos fourier_six m d hm

end Collatz.Wave9.Effective


local elab "w7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.TaoFullTheorem13
      (`TaoCollatz ++ n.getId.eraseMacroScopes))

namespace Collatz.Wave9.Effective

open TaoCollatz Collatz.Theory Collatz.Wave6.FineScale

noncomputable def mainBridge : ℝ := 4 * fineConstant * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ))

theorem mainBridge_pos : 0 < mainBridge :=
  mul_pos (mul_pos (by norm_num) fineConstant_pos) (Real.rpow_pos_of_pos (by norm_num) _)

private theorem oscEffective (n m : ℕ) (hmn : m ≤ n) (hm : 1 ≤ m) :
    osc m n hmn (fun Y => ((syracZ n) Y).toReal) ≤ fineConstant * (m : ℝ)^(-(1.7:ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [osc_syracZ_eq_sum_dev]
  have hz : ((m : ℤ) - (↑(m + d) : ℤ)) = -(d : ℤ) := by omega
  refine le_trans ?_ (fineMix m d hm)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro X _
  simp only [(w7% syracZ_toReal_eq_syrLaw), hz, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_comm (((3 : ℝ)^d)⁻¹), coarseProj]

theorem harmBridge :
    ∀ x : ℝ, X_mainZbridge ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |harmZfine x E n - mainZ x E| ≤ mainBridge * (Real.log x) ^ (-c_mainZbridge) := by
  have htwo := two_mZero_le_of_mem_Iy_at
  have hmzlin := mZero_ge_lin_at
  have hCfsm : (0 : ℝ) < fineConstant := fineConstant_pos
  have hfsm := oscEffective
  have hCcnpos : (0 : ℝ) < (4 : ℝ) := by norm_num
  have hcnb := cn_bound_at
  unfold mainBridge X_mainZbridge
  rw [show c_mainZbridge = 1 from rfl]
  set Cfsm : ℝ := fineConstant with hCfsmdef
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set x1 : ℝ := X_twoMZero with hx1def
  set x2 : ℝ := X_mZeroLin with hx2def
  set xcn : ℝ := X_cnBound with hxcndef
  intro x hx E hE y hy n hn
  have h200 : Real.exp 200000 ≤ x := le_trans (le_max_left _ _) hx
  have hrest : max x1 (max x2 xcn) ≤ x := le_trans (le_max_right _ _) hx
  have hxx1 : x1 ≤ x := le_trans (le_max_left _ _) hrest
  have hx2xcn : max x2 xcn ≤ x := le_trans (le_max_right _ _) hrest
  have hxx2 : x2 ≤ x := le_trans (le_max_left _ _) hx2xcn
  have hxxcn : xcn ≤ x := le_trans (le_max_right _ _) hx2xcn
  have hL200 : (200000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 200000]; exact Real.log_le_log (Real.exp_pos _) h200
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hmn : mZero x ≤ n - mZero x := by have := htwo x hxx1 y hy n hn; omega
  have hmzR : (1 / 200000 : ℝ) * Real.log x ≤ (mZero x : ℝ) := hmzlin x hxx2
  have hm1R : (1 : ℝ) ≤ (mZero x : ℝ) := by nlinarith [hmzR, hL200]
  have hm1 : 1 ≤ mZero x := by exact_mod_cast hm1R
  have hcn : ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ Ccn * Real.log x ^ (0.7 : ℝ) :=
    fun X => hcnb x hxxcn E hE y hy n hn X
  have hkey := harmZfine_sub_mainZ_le_osc hmn hcn
  have hosc := hfsm (n - mZero x) (mZero x) hmn hm1
  have hCnn : (0 : ℝ) ≤ Ccn * Real.log x ^ (0.7 : ℝ) := by positivity
  have hc0pos : (0 : ℝ) < (1 / 200000 : ℝ) * Real.log x := by positivity
  have hmono : (mZero x : ℝ) ^ (-(1.7 : ℝ))
      ≤ ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hc0pos hmzR (by norm_num)
  have hsplit : ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ))
      = (1 / 200000 : ℝ) ^ (-(1.7 : ℝ)) * Real.log x ^ (-(1.7 : ℝ)) :=
    Real.mul_rpow (by norm_num) hLpos.le
  have hcomb : Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1.7 : ℝ)) = Real.log x ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  calc |harmZfine x E n - mainZ x E|
      ≤ (Ccn * Real.log x ^ (0.7 : ℝ))
          * osc (mZero x) (n - mZero x) hmn (fun Y => ((syracZ (n - mZero x)) Y).toReal) := hkey
    _ ≤ (Ccn * Real.log x ^ (0.7 : ℝ)) * (Cfsm * (mZero x : ℝ) ^ (-(1.7 : ℝ))) :=
        mul_le_mul_of_nonneg_left hosc hCnn
    _ ≤ (Ccn * Real.log x ^ (0.7 : ℝ)) * (Cfsm * ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hCnn
        exact mul_le_mul_of_nonneg_left hmono hCfsm.le
    _ = (Ccn * Cfsm * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ)))
          * (Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1.7 : ℝ))) := by rw [hsplit]; ring
    _ = (Ccn * Cfsm * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ))) * Real.log x ^ (-(1 : ℝ)) := by rw [hcomb]

end Collatz.Wave9.Effective

namespace Collatz.Wave9.Effective

/- The published argument after the fine-scale bridge uses only its bound and
positivity. Specialize the actual proof terms from Waves 7 and 8. Traverse the
two source modules in dependency order so elaborator-generated auxiliary lemmas
receive exactly the same substitution. Every changed term goes through the
ordinary kernel declaration checker. -/

open Lean in
private partial def specializePrefix (env : Environment) (source₇ source₈ : ModuleIdx)
    (n : Name) : StateT (NameMap Name) CoreM Unit := do
  if (← get).contains n then return
  let mod := env.getModuleIdxFor? n
  unless mod == some source₇ || mod == some source₈ do return
  modify (·.insert n n)
  let ci ← getConstInfo n
  let some body := ci.value? (allowOpaque := true) | return
  let deps := ci.type.getUsedConstants ++ body.getUsedConstants
  for d in deps do specializePrefix env source₇ source₈ d
  let names ← get
  unless deps.any (fun d => (names.find? d).any (· != d)) do return
  let target := mkPrivateNameCore env.mainModule (`Collatz.Wave9.Effective.prefixReplay ++ n)
  let subst (e : Expr) := e.replace fun
    | .const d us => (names.find? d).bind (fun new => if new == d then none else some (.const new us))
    | _ => none
  let ty := subst ci.type
  let val := subst body
  match ci with
  | .defnInfo v =>
    addDecl (.defnDecl { v with name := target, type := ty, value := val, all := [target] })
  | .thmInfo v =>
    addDecl (.thmDecl { v with name := target, type := ty, value := val, all := [target] })
  | _ => throwError "unsupported declaration on the prefix dependency chain: {n}"
  modify (·.insert n target)

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let some source₇ := env.getModuleIdx? `Collatz.Wave7.TaoFullTheorem13
    | throwError "missing Wave 7 prefix proofs"
  let some source₈ := env.getModuleIdx? `Collatz.Wave8.HarmonicMeetingsAndQuantTao
    | throwError "missing Wave 8 frozen prefix proofs"
  let seeds : NameMap Name := ({} : NameMap Name)
    |>.insert `TaoCollatz.C_mainZbridge `Collatz.Wave9.Effective.mainBridge
    |>.insert `TaoCollatz.C_mainZbridge_pos `Collatz.Wave9.Effective.mainBridge_pos
    |>.insert `TaoCollatz.harmZfine_to_mainZ_at `Collatz.Wave9.Effective.harmBridge
  let roots := #[`TaoCollatz.C_syrSum, `Collatz.Wave8.Quant.frozen_constant_exception,
    `Collatz.Wave8.Quant.log2_exception_bound, `Collatz.Wave8.Quant.log2_log2_exception_bound]
  let (_, names) ← (roots.forM (specializePrefix env source₇ source₈)).run seeds
  for n in roots do
    unless (names.find? n).any (· != n) do
      throwError "prefix proof did not specialize: {n}"

local elab "prefixProof% " n:ident : term => do
  let name := Lean.mkPrivateNameCore (← Lean.getEnv).mainModule
    (`Collatz.Wave9.Effective.prefixReplay ++ n.getId.eraseMacroScopes)
  Lean.Meta.mkConstWithFreshMVarLevels name

open Collatz.Theory Collatz.Wave8.Quant

/-- Closed numerical prefactor for all positive frozen starts. -/
noncomputable def prefixConstant : ℝ :=
  2 * (prefixProof% TaoCollatz.C_syrSum) TaoCollatz.X_syrSum

/-- Harmonic exceptional weight through any finite cutoff for a fixed floor. -/
theorem constant_exception (B X : ℕ) (hB : 2 ≤ B) (hX : 2 ≤ X) :
    logDensityRatio (exceptions (fun _ ↦ B)) X ≤
      prefixConstant / (Real.log B) ^ (1 / (640000000 * Real.log 2)) := by
  rw [← prefix_exponent]
  exact (prefixProof% Collatz.Wave8.Quant.frozen_constant_exception) B X hB hX

/-- An effective finite-prefix bound for reaching the binary logarithm. -/
theorem log2_exception (X : ℕ) (hX : 16 ≤ X) :
    logDensityRatio (exceptions (Nat.log 2)) X ≤ (1 + splitIndex X * Real.log 2) / Real.log X +
      prefixConstant / (Real.log (splitIndex X)) ^ (1 / (640000000 * Real.log 2)) := by
  rw [← prefix_exponent]
  exact (prefixProof% Collatz.Wave8.Quant.log2_exception_bound) X hX

/-- An effective finite-prefix bound for reaching the iterated binary logarithm. -/
theorem log2_log2_exception (X : ℕ) (hX : 65536 ≤ X) :
    logDensityRatio (exceptions (fun n ↦ Nat.log 2 (Nat.log 2 n))) X ≤
      (1 + splitIndex X * Real.log 2) / Real.log X +
      prefixConstant / (Real.log (Nat.log 2 (splitIndex X))) ^ (1 / (640000000 * Real.log 2)) := by
  rw [← prefix_exponent]
  exact (prefixProof% Collatz.Wave8.Quant.log2_log2_exception_bound) X hX

end Collatz.Wave9.Effective


namespace Collatz.Wave9.Effective

open TaoCollatz

/-- A coarse common bound for the cutoff tree. All scales preceding the
last raising to 1.001 fit below exp(10^80). -/
private theorem cutoff_log_bound : Real.log X_syrSum ≤ 2*10^80 := by
  let D : ℝ := 10^80
  have hD : (20000000000:ℝ) ≤ D := by norm_num [D]
  have hlog := Real.log_two_lt_d9
  have ht : (2:ℝ)^(2000:ℝ) ≤ Real.exp D := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    linarith
  have ht' : (2:ℝ)^(2000:ℕ) ≤ Real.exp D := by simpa only [Real.rpow_ofNat] using ht
  have hnat (n : ℕ) (hn : n ≤ 2000) : (2:ℝ)^n ≤ Real.exp D :=
    (pow_le_pow_right₀ (by norm_num) hn).trans ht'
  have h1 : 1 ≤ Real.exp D := Real.one_le_exp (by positivity)
  have hw : X_windowBase ≤ Real.exp D := max_le (hnat 11 (by decide)) ht
  have hn : X_firstPassNonescape ≤ Real.exp D := by
    apply le_trans _ ht'
    run_tac
      let gs ← (← Lean.Elab.Tactic.getMainGoal).applyConst
        (Lean.mkPrivateNameCore `Collatz.Wave8.HarmonicMeetingsAndQuantTao
          `Collatz.Wave8.Quant.band_cutoff)
      Lean.Elab.Tactic.replaceMainGoal gs
  have hv : 1/10000000 ≤ c_valuationDist 1 := by
    unfold c_valuationDist
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    unfold finalDecay linearDecay c_geomTail
    norm_num [le_min_iff]
    constructor <;> linarith [Real.log_two_gt_d9]
  have hg : X_logRpowExp 2 (K_Gweight c_geomTail) 0.2 ≤ Real.exp D := by
    norm_num [X_logRpowExp, X_logEpsMul, K_Gweight, c_geomTail, D,
      max_def, min_def, Real.exp_le_exp, Real.rpow_ofNat]
  have hvp : 0 < c_valuationDist 1 := by linarith
  have hh : X_logRpowExp 2 (c_valuationDist 1 / 20) 1 ≤ Real.exp D := by
    have z : 2 / ((c_valuationDist 1 / 20)*1/2) ≤ 10^10 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have zz := pow_le_pow_left₀ (by positivity) z 2
    simp only [X_logRpowExp, X_logEpsMul, one_div_one, Real.rpow_one, Real.exp_le_exp,
      max_le_iff]
    exact ⟨⟨zz.trans (by norm_num [D]), by norm_num [D]⟩,by norm_num [D]⟩
  have hlog4 : (1/4 : ℝ) ≤ Real.log (4/3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at this
    exact this
  have hr : X_earlyReturnSize ≤ Real.exp D := by
    let y : ℝ := 5 / ((alpha-1)/100 * Real.log (4/3)) + 1
    have hy : y ≤ 10^7 := by
      unfold y alpha
      have hpos : 0 < ((1.001:ℝ)-1)/100 * Real.log (4/3) :=
        mul_pos (by norm_num) (by linarith)
      apply le_sub_iff_add_le.mp
      apply (div_le_iff₀ hpos).2
      linarith
    have hp : 0 ≤ y := by dsimp [y,alpha]; positivity
    have hh1 := Real.rpow_le_rpow hp hy (by norm_num : (0:ℝ) ≤ 10/3)
    have hh2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10^7)
      (by norm_num : (10/3:ℝ) ≤ 4)
    apply Real.exp_le_exp.mpr (max_le (by norm_num [D]) _)
    exact hh1.trans (hh2.trans (by norm_num [D, Real.rpow_ofNat]))
  have slack : X_slackKey ≤ Real.exp D := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (3:ℝ)^10 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by norm_num [D]
  have exp1 : Real.exp 1 ≤ Real.exp D := Real.exp_le_exp.mpr (by linarith)
  have hd : X_descLadder ≤ Real.exp D := by
    simp only [X_IyCard, X_IyRatio, X_NstarWindow, X_affineReindex, X_approxToZ,
      X_cnBound, X_descBase, X_descLadder, X_descStep, X_earlyReturn,
      X_edgeMass, X_edgeOfGood, X_fpApprox, X_fpmLeStepped, X_goodTupleDev,
      X_goodTupleWhp, X_goodWhp, X_harmZfine, X_harmonicZ, X_intTestDev,
      X_intTestErr, X_intTestLogUnif, X_mZeroIy, X_mZeroLin, X_mainZ,
      X_mainZbridge, X_passtimeInner, X_passtimeWindow, X_perNHarm, X_perNTermEval,
      X_stab, X_stepbackReduce, X_stepbackScale, X_stepbackSize, X_steppedMid,
      X_syracZsub, X_truncReindex, X_truncation, X_twoMZero, X_windowReduce,
      X_windowStable,
      X_Gweight, hn, hg, hh, hw, hr, slack, X_nZeroPos, X_rpowNZero, hnat 11 (by decide),
      hnat 20 (by decide), ht, h1, exp1, max_le_iff, Real.exp_le_exp, true_and, and_true,
      and_self, alpha]
    norm_num [D]
    positivity
  have raiseBound (x : ℝ) (hx0 : 0 ≤ max x 1) (hx : x ≤ Real.exp D) :
      (max x 1)^alpha ≤ Real.exp (2*D) := by
    have a := Real.rpow_le_rpow hx0 (max_le hx h1) (by norm_num [alpha] : 0 ≤ alpha)
    rw [← Real.exp_mul] at a
    exact a.trans (Real.exp_le_exp.mpr (by dsimp [alpha]; linarith [show 0≤D by positivity]))
  have ra : (max X_descLadder (Real.exp 1))^alpha ≤ Real.exp (2*D) := by
    have h := Real.rpow_le_rpow (le_trans (Real.exp_pos 1).le (le_max_right ..)) (max_le hd exp1)
      (by norm_num [alpha] : 0 ≤ alpha)
    rw [← Real.exp_mul] at h
    exact h.trans (Real.exp_le_exp.mpr (by dsimp [alpha]; linarith [show 0≤D by positivity]))
  have rb := raiseBound X_windowBase (by positivity) hw
  have hzero : 0 < X_syrSum := (Real.exp_pos 1).trans_le (le_max_right ..)
  apply (Real.log_le_iff_le_exp hzero).mpr
  change X_syrSum ≤ Real.exp (2*D)
  have e1 : Real.exp 1 ≤ Real.exp (2*D) := Real.exp_le_exp.mpr (by linarith)
  simp only [X_syrSum, X_windowBad, X_descWhp, max_le_iff, ra, rb, e1, and_self]

theorem smallCutoff : 4*max 1 ((Real.log X_syrSum)^c_ladder) ≤ (10:ℝ)^1000 := by
  have hz : Real.exp 1 ≤ X_syrSum := le_max_right ..
  have hl : 1 ≤ Real.log X_syrSum := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hz
  have hc : c_ladder ≤ 1 := by
    rw [Collatz.Wave8.Quant.prefix_exponent, div_le_iff₀ (by positivity)]
    linarith [Real.log_two_gt_d9]
  have powcap := Real.rpow_le_rpow_of_exponent_le hl hc
  rw [Real.rpow_one] at powcap
  have hu := max_le (by norm_num : (1:ℝ) ≤ 2*10^80) (powcap.trans cutoff_log_bound)
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans
    ((by norm_num : (4:ℝ)*(2*10^80) ≤ 10^85).trans
      (pow_le_pow_right₀ (by norm_num) (by decide : 85 ≤ 1000)))

/-- Arithmetic expansion of the global prefactor. The cutoff branch is
independent of the Fourier estimate. -/
theorem prefixConstant_formula :
    let a : ℝ := 1.001
    let c := 1 / (640000000 * Real.log 2)
    let v : ℝ := 384008 + (16 + mainBridge)
    let z := (2 / Real.log (4/3) + 6000) * v + (v + 1000*(1+20178))*6000
    let u : ℝ := 44 + 4*20178 + 2*(2*z)
    prefixConstant = 2 * max
      (2 * (max 44 (2*u) * (1+(1-a^(-c))⁻¹) * a^c) * a / (a-1))
      (4 * max 1 ((Real.log X_syrSum)^c)) := by
  dsimp only
  have hv : C_valSumGeom = 44 := by
    norm_num [C_valSumGeom, C_valuationDistC, K_intTest, C_geomTail]
  have hf : C_fpApprox = 20178 := by
    norm_num [C_fpApprox, C_windowReduce, C_affineReindex, C_steppedMid,
      C_passtimeWindow, C_passtimeInner, C_edgeMass, C_goodTupleDev, hv,
      C_valuationDistC, K_intTest, C_geomTail]
  have hp : C_perNHarm = 384008 := by norm_num [C_perNHarm, C_epsPerNHarm, alpha]
  have hz : C_harmZfine = 16 := by norm_num [C_harmZfine, C_syracZsub, C_goodWhp, C_geomTail]
  conv_rhs => rw [← hv, ← hf, ← hp, ← hz, ← Collatz.Wave8.Quant.prefix_exponent]
  rfl

private theorem priceAt (c : ℝ) (hlo : 1/1000000000 ≤ c) (hhi : c ≤ 1) :
    0 ≤ (1 - (1.001:ℝ)^(-c))⁻¹ ∧ (1 - (1.001:ℝ)^(-c))⁻¹ ≤ 10^13 ∧
    (1.001:ℝ)^c ≤ 2 := by
  have ha : (1/2000:ℝ) ≤ Real.log 1.001 :=
    (by norm_num : (1/2000:ℝ) ≤ 1-(1.001:ℝ)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have ht : (1/2000000000000:ℝ) ≤ Real.log 1.001*c :=
    (by norm_num : (1/2000000000000:ℝ) ≤ (1/2000)*(1/1000000000)).trans
      (mul_le_mul ha hlo (by norm_num) (by linarith))
  have hbase : (1+1/2000000000000:ℝ) ≤ (1.001:ℝ)^c := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith only [ht, Real.add_one_le_exp (Real.log 1.001*c)]
  have hdec : (1.001:ℝ)^(-c) ≤ (1+1/2000000000000:ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (by norm_num) hbase
  have hd : (1/10^13:ℝ) ≤ 1-(1.001:ℝ)^(-c) := by linarith only [hdec]
  refine ⟨inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1/10^13).trans hd),
    (inv_anti₀ (by norm_num : (0:ℝ) < 1/10^13) hd).trans (by norm_num), ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (1.001:ℝ)) hhi
  rw [Real.rpow_one] at h
  linarith only [h]

private theorem bridgeAt (b : ℕ) :
    4 * fineFromFourier (max 1 (((b:ℝ)+2)^6 * 3^6)) * (1/200000:ℝ)^(-(1.7:ℝ)) ≤
      10^32 * ((b:ℝ)+2)^6 := by
  let Y := ((b:ℝ)+2)^6
  have hy : 1 ≤ Y := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have ht : (1/200000:ℝ)^(-(1.7:ℝ)) ≤ 200000^2 := by
    rw [Real.rpow_neg_eq_inv_rpow, one_div, inv_inv, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hC : max 1 (Y*3^6) = Y*3^6 := max_eq_right (by linarith only [hy])
  have hF : 0 ≤ fineFromFourier (Y*3^6) := by
    unfold fineFromFourier
    positivity
  change 4 * fineFromFourier (max 1 (Y*3^6)) * _ ≤ 10^32 * Y
  rw [hC]
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hF)
  unfold fineFromFourier at hh ⊢
  linarith only [hh, hy]

private theorem globalPrice (Y t c : ℝ) (hy : 1 ≤ Y) (ht : 0 ≤ t)
    (hT : t ≤ 10^32*Y) (hlo : 1/1000000000 ≤ c) (hhi : c ≤ 1) :
    let a : ℝ := 1.001
    let v : ℝ := 384008 + (16+t)
    let z := (2/Real.log (4/3)+6000)*v + (v+1000*(1+20178))*6000
    let u : ℝ := 44+4*20178+2*(2*z)
    2*(max 44 (2*u)*(1+(1-a^(-c))⁻¹)*a^c)*a/(a-1) ≤ 10^60 * Y := by
  intro a v z u
  obtain ⟨hdec0,hdec,hpow⟩ := priceAt c hlo hhi
  have hlog : (1/4:ℝ) ≤ Real.log (4/3) :=
    (by norm_num : (1/4:ℝ) ≤ 1-(4/3:ℝ)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have hcoef : 2 / Real.log (4/3) + 6000 ≤ 6008 := by
    have h := (div_le_iff₀ (show (0:ℝ) < Real.log (4/3) by linarith only [hlog])).mpr
      (show (2:ℝ) ≤ 8*Real.log (4/3) by linarith only [hlog])
    linarith only [h]
  have hv : 0 ≤ v := by dsimp [v]; linarith only [ht]
  have hz : z ≤ 10^38*Y := by
    have hc := mul_le_mul_of_nonneg_right hcoef hv
    dsimp only [z, v] at hc ⊢
    linarith only [hc, hy, hT]
  have hu : max 44 (2*u) ≤ 10^40*Y := by
    apply max_le
    · linarith only [hy]
    · dsimp only [u]; linarith only [hy, hz]
  have hq : max 44 (2*u) * (1+(1-a^(-c))⁻¹) ≤ (10^40*Y)*(1+(10:ℝ)^13) :=
    mul_le_mul hu (by dsimp only [a]; linarith only [hdec]) (by dsimp only [a]; linarith only [hdec0]) (by positivity)
  have h := mul_le_mul hq hpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1.001) _)
    (by positivity)
  have scale (v : ℝ) : 2*v*(1.001:ℝ)/(1.001-1) = 2002*v := by norm_num; ring
  calc
    _ = 2002*(max 44 (2*u)*(1+(1-a^(-c))⁻¹)*a^c) := scale _
    _ ≤ 2002*((10^40*Y)*(1+(10:ℝ)^13)*2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (2002 * (10:ℝ)^40 * (1+10^13) * 2)*Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hy])

private theorem combinePrice {Y U V : ℝ} (hy : 1 ≤ Y)
    (hu : U ≤ 10^60*Y) (hv : V ≤ 10^1000) : 2*max U V ≤ 10^1002*Y := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  have growth (n : ℕ) (hn : 2+n ≤ 1002) : 2*(10:ℝ)^n ≤ 10^1002 := calc
    _ ≤ (10:ℝ)^2 * 10^n := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := (pow_add (10:ℝ) 2 n).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have hy0 : 0 ≤ Y := zero_le_one.trans hy
  apply max_le
  · calc 2*U ≤ 2*(10^60*Y) := mul_le_mul_of_nonneg_left hu (by norm_num)
         _ = (2*10^60)*Y := (mul_assoc ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (growth 60 (by decide)) hy0
  · calc 2*V ≤ 2*10^1000 := mul_le_mul_of_nonneg_left hv (by norm_num)
         _ ≤ (2*10^1000)*Y := le_mul_of_one_le_right (by positivity) hy
         _ ≤ _ := mul_le_mul_of_nonneg_right (growth 1000 (by decide)) hy0

private theorem envelopeFromSmall
    (small : 4*max 1 ((Real.log X_syrSum)^c_ladder) ≤ 10^1000) :
    prefixConstant ≤ 10^1002 * ((blockCutoff:ℝ)+2)^6 := by
  have hc : 1/1000000000 ≤ c_ladder ∧ c_ladder ≤ 1 := by
    rw [Collatz.Wave8.Quant.prefix_exponent]
    have h0 : 0 < (640000000:ℝ)*Real.log 2 := by positivity
    constructor
    · apply one_div_le_one_div_of_le h0
      linarith [Real.log_two_lt_d9]
    · rw [div_le_iff₀ h0]
      linarith [Real.log_two_gt_d9]
  have hbase (b : ℕ) : (1:ℝ) ≤ ((b:ℝ)+2)^6 := one_le_pow₀
    (by linarith [Nat.cast_nonneg (α := ℝ) b])
  let Y := ((blockCutoff:ℝ)+2)^6
  have hy : 1 ≤ Y := hbase blockCutoff
  have hb := globalPrice Y mainBridge c_ladder hy mainBridge_pos.le
    (bridgeAt blockCutoff) hc.1 hc.2
  rw [prefixConstant_formula, ← Collatz.Wave8.Quant.prefix_exponent]
  dsimp only at hb ⊢
  change 2*max _ _ ≤ 10^1002 * Y
  exact combinePrice hy hb small

/-- A single integer expression upper-bounds all constants in the frozen
finite-prefix estimate. -/
theorem prefixConstant_le : prefixConstant ≤ 10^1002 * ((blockCutoff:ℝ)+2)^6 :=
  envelopeFromSmall smallCutoff

/-- Every cutoff and target use the same explicit numerical prefactor. -/
theorem numerical_constant_exception (B X : ℕ) (hB : 2 ≤ B) (hX : 2 ≤ X) :
    Collatz.Theory.logDensityRatio (Collatz.Wave8.Quant.exceptions (fun _ => B)) X ≤
      (10^1002 * ((blockCutoff:ℝ)+2)^6) /
        (Real.log B) ^ (1/(640000000 * Real.log 2)) := by
  refine (constant_exception B X hB hX).trans (div_le_div_of_nonneg_right prefixConstant_le ?_)
  exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))) _

open Collatz.Theory Collatz.Wave8.Quant

theorem numerical_log2_exception (X : ℕ) (hX : 16 ≤ X) :
    logDensityRatio (exceptions (Nat.log 2)) X ≤ (1 + splitIndex X * Real.log 2) / Real.log X +
      (10^1002 * ((blockCutoff:ℝ)+2)^6) /
        (Real.log (splitIndex X))^(1/(640000000 * Real.log 2)) :=
  (log2_exception X hX).trans (add_le_add le_rfl (div_le_div_of_nonneg_right prefixConstant_le
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)))

theorem numerical_log2_log2_exception (X : ℕ) (hX : 65536 ≤ X) :
    logDensityRatio (exceptions (fun n => Nat.log 2 (Nat.log 2 n))) X ≤
      (1 + splitIndex X * Real.log 2) / Real.log X + (10^1002 * ((blockCutoff:ℝ)+2)^6) /
        (Real.log (Nat.log 2 (splitIndex X)))^(1/(640000000 * Real.log 2)) :=
  (log2_log2_exception X hX).trans (add_le_add le_rfl (div_le_div_of_nonneg_right prefixConstant_le
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)))

end Collatz.Wave9.Effective


namespace Collatz.Wave9.Multiscale

open Finset Filter Collatz.Theory Collatz.Wave7.Stopped Collatz.Wave8.Harmonic
open scoped BigOperators Topology

/-- Each start keeps its original reciprocal weight. A genuine integer meeting
removes it from all subsequent stages. -/
def survivors (S : Finset ℕ) (B : ℕ → Finset ℕ) (Y : ℕ → ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => S
  | j+1 => (survivors S B Y j).filter (fun n => Y j n ∉ B j)

private theorem weight_nonneg (S : Finset ℕ) : 0 ≤ harmonicWeight S :=
  sum_nonneg fun _ _ => by positivity

private theorem weight_mono {S T : Finset ℕ} (h : S ⊆ T) : harmonicWeight S ≤ harmonicWeight T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

/-- Error and wrong-level budgets are conditional probabilities at the *same*
stage. Stages with zero remaining harmonic mass need no estimates. -/
theorem survivor_product_clipped (S : Finset ℕ) (B : ℕ → Finset ℕ) (Y : ℕ → ℕ → ℕ)
    (m : ℕ → ℕ) (p ε w : ℕ → ℝ) (J : ℕ)
    (budget : ∀ j < J, let T := survivors S B Y j
      0 < harmonicWeight T →
      |p j - bankEvent T (B j) (m j) (Y j)| ≤ ε j ∧
      harmonicWeight (wrongLevels T (B j) (m j) (Y j)) / harmonicWeight T ≤ w j) :
    harmonicWeight (survivors S B Y J) ≤
      harmonicWeight S * ∏ j ∈ range J, min 1 (max 0 (1 - (p j - ε j - w j))) := by
  induction J with
  | zero => simp [survivors]
  | succ J ih =>
    let T := survivors S B Y J
    have factor : 0 ≤ max 0 (1 - (p J - ε J - w J)) := le_max_left ..
    have step : harmonicWeight (T.filter (fun n => Y J n ∉ B J)) ≤
        harmonicWeight T * max 0 (1 - (p J - ε J - w J)) := by
      rcases (weight_nonneg T).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
        exact (weight_mono (filter_subset _ _)).trans hz.ge
      · obtain ⟨hd,hw⟩ := budget J (by omega) hp
        have ha := hit_weight_of_event T (B J) (m J) (Y J) hp (p J)
        have hwrong := (div_le_iff₀ hp).mp hw
        have hdisc := mul_le_mul_of_nonneg_left hd hp.le
        have hsplit : harmonicWeight (T.filter (fun n => Y J n ∈ B J)) +
            harmonicWeight (T.filter (fun n => Y J n ∉ B J)) = harmonicWeight T :=
          sum_filter_add_sum_filter_not ..
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) hp.le)
        nlinarith only [hdisc, hwrong, ha, hsplit]
    rw [prod_range_succ, ← mul_assoc]
    have clip : harmonicWeight (T.filter (fun n => Y J n ∉ B J)) ≤
        harmonicWeight T * min 1 (max 0 (1 - (p J - ε J - w J))) := by
      rw [mul_min_of_nonneg _ _ (weight_nonneg T)]
      exact le_min (by simpa only [mul_one] using weight_mono (filter_subset _ T)) step
    exact clip.trans (mul_le_mul_of_nonneg_right (ih fun j hj => budget j (by omega))
      (le_min zero_le_one factor))

/-- The multiplicative bound with the positive-part failure factor at each stage. -/
theorem survivor_product (S : Finset ℕ) (B : ℕ → Finset ℕ) (Y : ℕ → ℕ → ℕ)
    (m : ℕ → ℕ) (p ε w : ℕ → ℝ) (J : ℕ)
    (budget : ∀ j < J, let T := survivors S B Y j
      0 < harmonicWeight T →
      |p j - bankEvent T (B j) (m j) (Y j)| ≤ ε j ∧
      harmonicWeight (wrongLevels T (B j) (m j) (Y j)) / harmonicWeight T ≤ w j) :
    harmonicWeight (survivors S B Y J) ≤
      harmonicWeight S * ∏ j ∈ range J, max 0 (1 - (p j - ε j - w j)) := by
  apply (survivor_product_clipped S B Y m p ε w J budget).trans
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg S)
  exact Finset.prod_le_prod₀ (fun _ _ => le_min zero_le_one (le_max_left ..))
    (fun _ _ => min_le_right ..)

private theorem iter_join (i j n : ℕ) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => simpa only [Nat.succ_add, iter] using ih (step n)

open scoped Classical in
/-- A root-certified bank on the frozen raw clock can only remove actual root
starts. This gives the product bound on the never-root portion of the initial cohort. -/
theorem nonroot_product (S : Finset ℕ) (B : ℕ → Finset ℕ) (time : ℕ → ℕ → ℕ)
    (m : ℕ → ℕ) (p ε w : ℕ → ℝ) (J : ℕ)
    (root : ∀ j < J, ∀ b ∈ B j, ∃ t, iter t b = 1)
    (budget : ∀ j < J, let Y := fun i n => iter (time i n) n
      let T := survivors S B Y j
      0 < harmonicWeight T →
      |p j - bankEvent T (B j) (m j) (Y j)| ≤ ε j ∧
      harmonicWeight (wrongLevels T (B j) (m j) (Y j)) / harmonicWeight T ≤ w j) :
    harmonicWeight (S.filter (fun n => ∀ k, iter k n ≠ 1)) ≤
      harmonicWeight S * ∏ j ∈ range J, max 0 (1 - (p j - ε j - w j)) := by
  let Y := fun i n => iter (time i n) n
  apply le_trans _ (survivor_product S B Y m p ε w J budget)
  apply weight_mono
  intro n hn
  obtain ⟨hs, bad⟩ := mem_filter.mp hn
  have keep (i : ℕ) (hi : i ≤ J) : n ∈ survivors S B Y i := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      refine mem_filter.mpr ⟨ih (by omega), fun hit => ?_⟩
      obtain ⟨t,ht⟩ := root i (by omega) _ hit
      exact bad (time i n + t) (by rwa [iter_join])
  exact keep J le_rfl

/-- On a cohort confined to a non-root invariant all candidate event weight is
charged to aliases. Any model mass must be spent on discrepancy or wrong levels. -/
theorem invariant_stage_obstruction (S B : Finset ℕ) (Y : ℕ → ℕ) (m : ℕ)
    (nohit : ∀ n ∈ S, Y n ∉ B) (p : ℝ) :
    p ≤ |p - bankEvent S B m Y| + harmonicWeight (wrongLevels S B m Y) / harmonicWeight S := by
  have empty : S.filter (fun n => Y n ∈ B) = ∅ :=
    filter_eq_empty_iff.mpr nohit
  have h := bank_event_partition S B m Y
  simp only [empty, harmonicWeight, sum_empty, zero_add] at h
  unfold bankEvent
  rw [show harmonicWeight (Wave7.Height.candidates S B m Y) =
    harmonicWeight (wrongLevels S B m Y) from h]
  linarith only [le_abs_self (p - harmonicWeight (wrongLevels S B m Y) / harmonicWeight S)]

open Wave7.RedTeam.Dynamics (Toy)
open Wave3.RedTeam.Basins (basin)

/-- Repeating the Wave 8D clock after its genuine first-stage hits have been
removed gives an empty candidate event. This also covers empty cohorts. -/
theorem toy_second_stage (X : ℕ) :
    let Y := Wave8.RedTeam.Toy.endpoint
    let S := (Ioc 0 X).filter (fun n => Y n ∉ ({1} : Finset ℕ))
    bankEvent S {1} (3^(X+1)) Y = 0 ∧
      wrongLevels S {1} (3^(X+1)) Y = ∅ := by
  intro Y S
  have small : X+1 < 3^(X+1) := Nat.lt_pow_self (by decide)
  have noCandidate : Wave7.Height.candidates S {1} (3^(X+1)) Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hs, hr⟩ := mem_filter.mp hn
    obtain ⟨hbox, hmiss⟩ := mem_filter.mp hs
    obtain ⟨hp,hx⟩ := mem_Ioc.mp hbox
    have hm : Y n ≠ 1 := by simpa only [mem_singleton] using hmiss
    have original : Y n = n := by
      classical
      by_cases h : n ∈ basin Toy 1
      · exfalso
        exact hm (by simpa [Y, Wave8.RedTeam.Toy.endpoint, Wave8.RedTeam.Toy.stop, h]
          using Nat.find_spec h.2)
      · simp [Y, Wave8.RedTeam.Toy.endpoint, Wave8.RedTeam.Toy.stop, h]
    obtain ⟨b,hb,he⟩ := mem_image.mp hr
    obtain rfl := mem_singleton.mp hb
    rw [Nat.mod_eq_of_lt (by omega : 1 < 3^(X+1)),
      Nat.mod_eq_of_lt (by omega : Y n < 3^(X+1))] at he
    exact hm he.symm
  constructor
  · simp [bankEvent, noCandidate, harmonicWeight]
  · rw [wrongLevels_eq_aliases]
    simp [Wave7.Height.aliases, noCandidate]

open Wave3.DensityAmplification Wave8.Quant

/-- The positive starts whose ordinary orbit never reaches one. -/
def badStarts : Set ℕ := {n | 0 < n ∧ n ∉ Basin 1}

/-- The bank experiment can be run directly on a terminal window. Its
prefactor is then the harmonic mass of that window. -/
theorem terminal_bank_bound (A X : ℕ) (B : ℕ → Finset ℕ) (time : ℕ → ℕ → ℕ)
    (m : ℕ → ℕ) (p ε w : ℕ → ℝ) (J : ℕ)
    (root : ∀ j < J, ∀ b ∈ B j, ∃ t, iter t b = 1)
    (budget : ∀ j < J, let Y := fun i n => iter (time i n) n
      let T := survivors (Ioc A X) B Y j
      0 < harmonicWeight T →
      |p j - bankEvent T (B j) (m j) (Y j)| ≤ ε j ∧
      harmonicWeight (wrongLevels T (B j) (m j) (Y j)) / harmonicWeight T ≤ w j) :
    terminalMass badStarts A X ≤ harmonicWeight (Ioc A X) *
      ∏ j ∈ range J, max 0 (1 - (p j - ε j - w j)) := by
  classical
  apply le_trans _ (nonroot_product (Ioc A X) B time m p ε w J root budget)
  apply weight_mono
  intro n hn
  obtain ⟨hn, hp, hb⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, fun k hk => hb ⟨hp, k, hk⟩⟩

/-- Any single failure generates a full backward component with the certified
Krasikov–Lagarias exponent at every cutoff above its anchor. -/
theorem bad_growth (h : ¬ Collatz.Conjecture) :
    ∃ a : ℕ, 0 < a ∧ a % 3 ≠ 0 ∧ a ∈ badStarts ∧ ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
      c * (X : ℝ)^klHighExponent ≤ countingFn badStarts X := by
  classical
  obtain ⟨n, hn⟩ := Classical.not_forall.mp h
  obtain ⟨hp, miss⟩ := not_imp.mp hn
  obtain ⟨a, ha, hu, _, disj⟩ := bad_orbit_hits_coprime_three hp (fun hit => miss hit.2)
  have mod3 : a % 3 ≠ 0 := by omega
  obtain ⟨c, hc, tree⟩ := klHighCertificate.predecessor_lower_bound klHighExponent_pos.le mod3
  have hself : a ∈ Basin a := ⟨ha, 0, rfl⟩
  refine ⟨a, ha, mod3, ⟨ha, Set.disjoint_left.mp disj hself⟩, c, hc, ?_⟩
  intro X hX
  apply (tree X hX).trans
  apply Nat.cast_le.mpr
  unfold predecessorCount countingFn
  apply card_le_card
  intro m hm
  obtain ⟨hm, hit⟩ := mem_filter.mp hm
  have hp' := (mem_Ioc.mp hm).1
  exact mem_filter.mpr ⟨hm, hp', Set.disjoint_left.mp disj ⟨hp', hit⟩⟩

theorem fixed_exceptions_eq_bad {B : ℕ} (hB : 1 ≤ B) (hf : VerifiedFloor B) :
    exceptions (fun _ => B) = badStarts := by
  classical
  ext n
  change (∀ k, B < Collatz.iter k n) ↔ 0 < n ∧ n ∉ Basin 1
  constructor
  · intro h
    have hn : B < n := h 0
    refine ⟨by omega, ?_⟩
    rintro ⟨_, k, hk⟩
    have := h k
    omega
  · rintro ⟨hn, hb⟩ k
    have hm : ¬ orbitMin n ≤ B := fun h => hb ((floor_iff_basin hB hf hn).mp h)
    have ht : orbitMin n ≤ Collatz.iter k n := Nat.find_min' _ ⟨k, rfl⟩
    omega

/-- Wave 8A checks a strict upper endpoint. Its even endpoint takes one further halving. -/
theorem certified_floor : VerifiedFloor 1342185472 := by
  intro n hn hcap
  refine ⟨hn, ?_⟩
  rcases lt_or_eq_of_le hcap with h | rfl
  · exact Collatz.Wave8A.raw_floor hn h
  · obtain ⟨k, hk⟩ := Collatz.Wave8A.raw_floor (z := 671092736) (by decide) (by decide)
    exact ⟨k + 1, hk⟩

theorem floor_upper_density (hM : HasPositiveLowerDensityPredecessors) :
    Collatz.Conjecture ↔ Wave3.DensityAmplification.upperNaturalDensity
      {n | orbitMin n ≤ 1342185472} = 1 :=
  conjecture_iff_verified_floor hM (by decide) certified_floor

/-- Separating the prefix into its old part and its terminal shell loses at
most one factor of X when converting reciprocal weight to count. -/
theorem terminal_count_step (S : Set ℕ) {A X : ℕ} (hAX : A ≤ X) (hX : 0 < X) :
    (countingFn S X : ℝ) ≤ countingFn S A + (X : ℝ) * terminalMass S A X := by
  classical
  let T := (Ioc A X).filter (· ∈ S)
  have hc : countingFn S X ≤ countingFn S A + T.card := by
    unfold countingFn
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) hAX, filter_union]
    exact card_union_le ..
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hw : (T.card : ℝ) / X ≤ terminalMass S A X := by
    calc (T.card : ℝ) / X = ∑ _ ∈ T, (X : ℝ)⁻¹ := by simp [div_eq_mul_inv]
         _ ≤ _ := by
           apply sum_le_sum
           intro n hn
           obtain ⟨ha, hnx⟩ := mem_Ioc.mp (mem_filter.mp hn).1
           exact inv_anti₀ (by exact_mod_cast (Nat.zero_le A).trans_lt ha) (by exact_mod_cast hnx)
  have hw' : (T.card : ℝ) ≤ (X : ℝ) * terminalMass S A X := by
    simpa only [mul_comm] using (div_le_iff₀ hx).mp hw
  exact (show (countingFn S X : ℝ) ≤ (countingFn S A : ℝ) + T.card by exact_mod_cast hc).trans
    (add_le_add le_rfl hw')

/-- Infinitely good count cutoffs at the KL scale suffice without a
positive-density hypothesis on predecessor trees. -/
theorem conjecture_of_cofinal_counts
    (small : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      (countingFn badStarts X : ℝ) < ε * (X : ℝ)^klHighExponent) : Conjecture := by
  by_contra hn
  obtain ⟨a, _, _, _, c, hc, lower⟩ := bad_growth hn
  obtain ⟨X, hu, hx⟩ := ((small c hc).and_eventually (eventually_ge_atTop a)).exists
  exact hu.not_ge (lower X hx)

/-- On geometric shells it suffices that the exceptional mass is
little-o of X^(-4/25) for one fixed ratio greater than one. -/
theorem conjecture_of_geometric_shells (J : ℕ) (hJ : 1 < J)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ((J^(k+1) : ℕ) : ℝ) * terminalMass badStarts (J^k) (J^(k+1)) ≤
       ε * (((J^(k+1) : ℕ) : ℝ)^klHighExponent - ((J^k : ℕ) : ℝ)^klHighExponent)) :
    Collatz.Conjecture := by
  by_contra hn
  obtain ⟨a, _, _, _, c, hc, lower⟩ := bad_growth hn
  let P (i : ℕ) := ((J^i : ℕ) : ℝ)^klHighExponent
  obtain ⟨j, hj⟩ := eventually_atTop.mp (h (c/2) (half_pos hc))
  have budget (i : ℕ) (hi : j ≤ i) : (countingFn badStarts (J^i) : ℝ) ≤
      countingFn badStarts (J^j) + (c/2) * (P i - P j) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hji ih =>
      have inc := terminal_count_step badStarts (pow_right_mono₀ (by omega : 1 ≤ J) (Nat.le_succ i))
        (pow_pos (by omega : 0 < J) (i+1))
      have fee := hj i hji
      change _ ≤ (c/2)*(P (i+1) - P i) at fee
      linarith
  have hjt : Tendsto (fun i : ℕ => J^i) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hJ
  have ht : Tendsto P atTop atTop := (tendsto_rpow_atTop klHighExponent_pos).comp
    (tendsto_natCast_atTop_atTop.comp hjt)
  obtain ⟨i, hij, hia, hib⟩ := ((eventually_ge_atTop j).and ((hjt.eventually_ge_atTop a).and
    (ht.eventually_gt_atTop ((countingFn badStarts (J^j) : ℝ) / (c/2))))).exists
  have big := (div_lt_iff₀ (half_pos hc)).mp hib
  have low : c * P i ≤ countingFn badStarts (J^i) := lower _ hia
  have hjpos : 0 ≤ P j := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [budget i hij, mul_nonneg hc.le hjpos]

/-- With positive lower predecessor densities, each ratio may use its own
cofinal sequence of small terminal masses. -/
theorem conjecture_of_cofinal_terminal (hM : HasPositiveLowerDensityPredecessors)
    (h : ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℕ in atTop, terminalMass badStarts (X/J) X ≤ ε) : Collatz.Conjecture := by
  intro n hn
  by_contra miss
  obtain ⟨a, ha, hu, _, disj⟩ := bad_orbit_hits_coprime_three hn (fun hit => miss hit.2)
  have pos := hM a ha hu
  change 0 < liminf (densityAt (Basin a)) atTop at pos
  rw [Wave4.densityAt_eq_naturalDensityRatio] at pos
  let d := liminf (naturalDensityRatio (Basin a)) atTop
  have hd : 0 < d := pos
  have late := eventually_lt_of_lt_liminf (show d/2 < liminf (naturalDensityRatio (Basin a)) atTop by
    change d/2 < d; linarith) (isBoundedUnder_of_eventually_ge
      (.of_forall (naturalDensityRatio_nonneg (Basin a))))
  have sub : Basin a ⊆ badStarts := fun _ hb => ⟨hb.1, Set.disjoint_left.mp disj hb⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < d/4 by positivity)
  obtain ⟨X, hs, hl, hX⟩ := ((h (j+1) (by omega) (d/4) (by positivity)).and_eventually
    (late.and (eventually_gt_atTop 0))).exists
  have bound := (terminal_mass_bounds badStarts (j+1) X (by omega) hX).1
  push_cast at bound
  linarith [naturalDensityRatio_mono sub X]

/-- Both landmark estimates in the same normalization on the same fixed
exceptional set, for every cutoff above a bad coprime anchor. -/
theorem kl_tao_fixed_floor_gap (fail : ¬ Collatz.Conjecture) :
    ∃ a : ℕ, 0 < a ∧ a % 3 ≠ 0 ∧ a ∈ badStarts ∧ ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, a ≤ X → 2 ≤ X →
        c*(X:ℝ)^klHighExponent / ((X:ℝ)*Real.log X) ≤ logDensityRatio badStarts X ∧
        logDensityRatio badStarts X ≤ Effective.prefixConstant /
          (Real.log 1342185472)^(1 / (640000000 * Real.log 2)) := by
  obtain ⟨a, ha, hu, bad, c, hc, low⟩ := bad_growth fail
  refine ⟨a, ha, hu, bad, c, hc, ?_⟩
  intro X haX hX
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  constructor
  · have cnt := terminal_count_step badStarts (A := 0) (Nat.zero_le X) (by omega : 0 < X)
    rw [show countingFn badStarts 0 = 0 by simp [countingFn], Nat.cast_zero, zero_add] at cnt
    change (countingFn badStarts X : ℝ) ≤ (X:ℝ)*logSum badStarts X at cnt
    rw [← div_div, logDensityRatio]
    apply div_le_div_of_nonneg_right _ hl.le
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using (low X haX).trans cnt)
  · have up := Effective.constant_exception 1342185472 X (by decide) hX
    rw [fixed_exceptions_eq_bad (by decide) certified_floor] at up
    exact up

/-- At the certified floor the numerical Tao upper estimate is at least four. -/
theorem fixed_floor_bound_at_least_four :
    (4:ℝ) ≤ Effective.prefixConstant /
      (Real.log 1342185472)^(1 / (640000000 * Real.log 2)) := by
  have K : (8:ℝ) ≤ Effective.prefixConstant := by
    change 8 ≤ 2 * max _ (4 * max 1 _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith only [le_max_left (1:ℝ) ((Real.log TaoCollatz.X_syrSum)^TaoCollatz.c_ladder)]
  have hL : Real.log (1342185472:ℝ) ≤ 32 := calc
    _ ≤ Real.log ((2:ℝ)^31) := Real.log_le_log (by norm_num) (by norm_num)
    _ ≤ 32 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hc : (1:ℝ)/(640000000 * Real.log 2) ≤ 1/5 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log (1342185472:ℝ) := Real.log_pos (by norm_num)
  have hpow : (Real.log 1342185472)^(1/(640000000*Real.log 2)) ≤ 2 := calc
    _ ≤ (32:ℝ)^(1/(640000000*Real.log 2)) := Real.rpow_le_rpow hp.le hL (by positivity)
    _ ≤ (32:ℝ)^(1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 2 := by
      rw [show (32:ℝ) = (2:ℝ)^(5:ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  linarith

end Collatz.Wave9.Multiscale

-- Kernel dependencies of every public theorem.
#print axioms Collatz.Wave9.Effective.phase_pos
#print axioms Collatz.Wave9.Effective.phase_small
#print axioms Collatz.Wave9.Effective.deepEffective
#print axioms Collatz.Wave9.Effective.fourierConstant_pos
#print axioms Collatz.Wave9.Effective.fourier_six
#print axioms Collatz.Wave9.Effective.fine_scale_of_fourier_six
#print axioms Collatz.Wave9.Effective.fineConstant_pos
#print axioms Collatz.Wave9.Effective.fineMix
#print axioms Collatz.Wave9.Effective.mainBridge_pos
#print axioms Collatz.Wave9.Effective.harmBridge
#print axioms Collatz.Wave9.Effective.constant_exception
#print axioms Collatz.Wave9.Effective.log2_exception
#print axioms Collatz.Wave9.Effective.log2_log2_exception
#print axioms Collatz.Wave9.Effective.smallCutoff
#print axioms Collatz.Wave9.Effective.prefixConstant_formula
#print axioms Collatz.Wave9.Effective.prefixConstant_le
#print axioms Collatz.Wave9.Effective.numerical_constant_exception
#print axioms Collatz.Wave9.Effective.numerical_log2_exception
#print axioms Collatz.Wave9.Effective.numerical_log2_log2_exception
#print axioms Collatz.Wave9.Multiscale.survivor_product_clipped
#print axioms Collatz.Wave9.Multiscale.survivor_product
#print axioms Collatz.Wave9.Multiscale.nonroot_product
#print axioms Collatz.Wave9.Multiscale.invariant_stage_obstruction
#print axioms Collatz.Wave9.Multiscale.toy_second_stage
#print axioms Collatz.Wave9.Multiscale.terminal_bank_bound
#print axioms Collatz.Wave9.Multiscale.bad_growth
#print axioms Collatz.Wave9.Multiscale.fixed_exceptions_eq_bad
#print axioms Collatz.Wave9.Multiscale.certified_floor
#print axioms Collatz.Wave9.Multiscale.floor_upper_density
#print axioms Collatz.Wave9.Multiscale.terminal_count_step
#print axioms Collatz.Wave9.Multiscale.conjecture_of_cofinal_counts
#print axioms Collatz.Wave9.Multiscale.conjecture_of_geometric_shells
#print axioms Collatz.Wave9.Multiscale.conjecture_of_cofinal_terminal
#print axioms Collatz.Wave9.Multiscale.kl_tao_fixed_floor_gap
#print axioms Collatz.Wave9.Multiscale.fixed_floor_bound_at_least_four
