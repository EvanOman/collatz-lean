import Mathlib
import Collatz.Statement
import Collatz.Wave9.SimonsDeWegerAndCoupling

/-! # Wave 10A. The `2`-adic conjugacy `Φ_d`, its Bernstein inverse, the scaling law
`Φ_d⁻¹ = d · Φ_1⁻¹`, rational points, and the transfer operator

Everything is developed on Mathlib's `ℤ_[2]`.  The offset `d` is an arbitrary odd `2`-adic
integer (`bit d = 1`), which covers `3n+1`, `3n-1`, `3n+5`, ... simultaneously. -/

namespace Collatz.Wave10.TwoAdic

open PadicInt

/-! ## Parity bit and shift on `ℤ_[2]` -/

/-- The lowest binary digit of a `2`-adic integer, as a natural number `< 2`. -/
noncomputable def bit (x : ℤ_[2]) : ℕ := x.zmodRepr

theorem bit_lt_two (x : ℤ_[2]) : bit x < 2 := x.zmodRepr_lt_p

theorem bit_eq_zero_or_one (x : ℤ_[2]) : bit x = 0 ∨ bit x = 1 := by
  have := bit_lt_two x
  omega

theorem two_dvd_sub_bit (x : ℤ_[2]) : (2 : ℤ_[2]) ∣ x - (bit x : ℤ_[2]) := by
  have h := x.sub_zmodRepr_mem
  rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  unfold bit
  simpa using h

/-- The `2`-adic shift `σ(y) = (y - (y mod 2)) / 2`. -/
noncomputable def shift (x : ℤ_[2]) : ℤ_[2] := Classical.choose (two_dvd_sub_bit x)

/-- Binary decomposition `x = bit x + 2 σ(x)`. -/
theorem bit_add_two_mul_shift (x : ℤ_[2]) : (bit x : ℤ_[2]) + 2 * shift x = x := by
  have h := Classical.choose_spec (two_dvd_sub_bit x)
  unfold shift
  linear_combination -h

theorem bit_of_decomp {c : ℕ} (hc : c < 2) (z : ℤ_[2]) : bit ((c : ℤ_[2]) + 2 * z) = c := by
  refine zmodRepr_unique _ c hc ?_
  rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact ⟨z, by push_cast; ring⟩

theorem shift_of_decomp {c : ℕ} (hc : c < 2) (z : ℤ_[2]) : shift ((c : ℤ_[2]) + 2 * z) = z := by
  have h := bit_add_two_mul_shift ((c : ℤ_[2]) + 2 * z)
  rw [bit_of_decomp hc] at h
  have h2 : (2 : ℤ_[2]) * shift ((c : ℤ_[2]) + 2 * z) = 2 * z := by linear_combination h
  exact mul_left_cancel₀ two_ne_zero h2

theorem bit_two_mul (z : ℤ_[2]) : bit (2 * z) = 0 := by
  have := bit_of_decomp (c := 0) (by norm_num) z
  simpa using this

theorem shift_two_mul (z : ℤ_[2]) : shift (2 * z) = z := by
  have := shift_of_decomp (c := 0) (by norm_num) z
  simpa using this

theorem bit_one_add_two_mul (z : ℤ_[2]) : bit (1 + 2 * z) = 1 := by
  have := bit_of_decomp (c := 1) (by norm_num) z
  simpa using this

theorem shift_one_add_two_mul (z : ℤ_[2]) : shift (1 + 2 * z) = z := by
  have := shift_of_decomp (c := 1) (by norm_num) z
  simpa using this

theorem bit_eq_zero_iff (x : ℤ_[2]) : bit x = 0 ↔ (2 : ℤ_[2]) ∣ x := by
  constructor
  · intro h
    have := bit_add_two_mul_shift x
    rw [h] at this
    exact ⟨shift x, by push_cast at this; linear_combination -this⟩
  · rintro ⟨z, rfl⟩
    exact bit_two_mul z

theorem two_dvd_intCast_iff (a : ℤ) : (2 : ℤ_[2]) ∣ (a : ℤ_[2]) ↔ (2 : ℤ) ∣ a := by
  have := PadicInt.pow_p_dvd_int_iff (p := 2) 1 a
  simpa using this

theorem not_two_dvd_one : ¬ (2 : ℤ_[2]) ∣ 1 := by
  have := two_dvd_intCast_iff 1
  simp only [Int.cast_one] at this
  rw [this]
  decide

theorem isUnit_of_bit_eq_one {x : ℤ_[2]} (h : bit x = 1) : IsUnit x := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one x) (not_lt.mp fun hlt => ?_)
  rw [PadicInt.norm_lt_one_iff_dvd] at hlt
  have : bit x = 0 := (bit_eq_zero_iff x).mpr (by simpa using hlt)
  omega

theorem bit_one : bit 1 = 1 := by simpa using bit_one_add_two_mul 0

theorem bit_three : bit 3 = 1 := by
  have := bit_one_add_two_mul 1
  norm_num at this
  exact this

theorem bit_zero : bit 0 = 0 := by simpa using bit_two_mul 0

theorem shift_zero : shift 0 = 0 := by simpa using shift_two_mul 0

theorem isUnit_three : IsUnit (3 : ℤ_[2]) := isUnit_of_bit_eq_one bit_three

/-- The inverse of `3` in `ℤ_[2]`. -/
noncomputable def inv3 : ℤ_[2] := ↑(isUnit_three.unit⁻¹)

theorem three_mul_inv3 : (3 : ℤ_[2]) * inv3 = 1 := isUnit_three.mul_val_inv

theorem intCast_decomp (n : ℤ) :
    (n : ℤ_[2]) = (((n % 2).toNat : ℕ) : ℤ_[2]) + 2 * ((n / 2 : ℤ) : ℤ_[2]) := by
  have h1 : n = ((n % 2).toNat : ℤ) + 2 * (n / 2) := by omega
  calc (n : ℤ_[2]) = ((((n % 2).toNat : ℤ) + 2 * (n / 2) : ℤ) : ℤ_[2]) := by rw [← h1]
    _ = _ := by push_cast; ring

theorem bit_intCast (n : ℤ) : bit (n : ℤ_[2]) = (n % 2).toNat := by
  rw [intCast_decomp n]
  exact bit_of_decomp (by omega) _

theorem shift_intCast (n : ℤ) : shift (n : ℤ_[2]) = ((n / 2 : ℤ) : ℤ_[2]) := by
  rw [intCast_decomp n]
  exact shift_of_decomp (by omega) _

theorem bit_natCast (n : ℕ) : bit (n : ℤ_[2]) = n % 2 := by
  have := bit_intCast (n : ℤ)
  rw [Int.cast_natCast] at this
  rw [this]
  omega

/-- A `2`-adic integer divisible by every power of two vanishes. -/
theorem eq_zero_of_forall_two_pow_dvd {z : ℤ_[2]} (h : ∀ n : ℕ, (2 : ℤ_[2]) ^ n ∣ z) : z = 0 := by
  by_contra hz
  have h1 := h (z.valuation + 1)
  have h2 : z ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (z.valuation + 1)} := by
    rw [Ideal.mem_span_singleton]
    simpa using h1
  rw [PadicInt.mem_span_pow_iff_le_valuation z hz] at h2
  omega

theorem two_pow_dvd_iff_norm_le (z : ℤ_[2]) (n : ℕ) :
    (2 : ℤ_[2]) ^ n ∣ z ↔ ‖z‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) z n
  rw [Ideal.mem_span_singleton] at this
  simpa using this.symm

/-- Two `2`-adic integers divisible by the same powers of two have the same norm. -/
theorem norm_eq_of_two_pow_dvd_iff {a b : ℤ_[2]}
    (h : ∀ n : ℕ, (2 : ℤ_[2]) ^ n ∣ a ↔ (2 : ℤ_[2]) ^ n ∣ b) : ‖a‖ = ‖b‖ := by
  by_cases ha : a = 0
  · have hb : b = 0 := eq_zero_of_forall_two_pow_dvd fun n => (h n).mp (by simp [ha])
    rw [ha, hb]
  by_cases hb : b = 0
  · exact absurd (eq_zero_of_forall_two_pow_dvd fun n => (h n).mpr (by simp [hb])) ha
  have key : ∀ {u v : ℤ_[2]}, u ≠ 0 → v ≠ 0 →
      (∀ n : ℕ, (2 : ℤ_[2]) ^ n ∣ u → (2 : ℤ_[2]) ^ n ∣ v) → u.valuation ≤ v.valuation := by
    intro u v hu hv huv
    have h1 : u ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ u.valuation} :=
      (PadicInt.mem_span_pow_iff_le_valuation u hu _).mpr le_rfl
    rw [Ideal.mem_span_singleton] at h1
    have h2 := huv u.valuation (by simpa using h1)
    have h3 : v ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ u.valuation} := by
      rw [Ideal.mem_span_singleton]
      simpa using h2
    exact (PadicInt.mem_span_pow_iff_le_valuation v hv _).mp h3
  have hv : a.valuation = b.valuation :=
    le_antisymm (key ha hb fun n => (h n).mp) (key hb ha fun n => (h n).mpr)
  rw [PadicInt.norm_eq_zpow_neg_valuation ha, PadicInt.norm_eq_zpow_neg_valuation hb, hv]

theorem norm_two : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
  have := PadicInt.norm_p (p := 2)
  simpa using this

theorem summable_mul_two_pow (c : ℕ → ℤ_[2]) : Summable fun k => c k * 2 ^ k := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [norm_mul, norm_pow, norm_two]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

/-! ## The shortcut map `T_d` on `ℤ_[2]` -/

/-- The `2`-adic `3x+d` shortcut map: `x/2` for even `x`, `(3x+d)/2` for odd `x`. -/
noncomputable def T (d x : ℤ_[2]) : ℤ_[2] :=
  if bit x = 0 then shift x else shift (3 * x + d)

/-- The defining equation of `T_d` for odd `d`: `2 T_d(x) = 3^{bit x} x + (bit x) d`. -/
theorem two_mul_T {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) :
    2 * T d x = 3 ^ bit x * x + bit x * d := by
  have hx := bit_add_two_mul_shift x
  have hd' := bit_add_two_mul_shift d
  rw [hd] at hd'
  rcases bit_eq_zero_or_one x with h | h
  · rw [h] at hx
    simp only [T, h, ↓reduceIte]
    push_cast at hx ⊢
    linear_combination hx
  · rw [h] at hx
    push_cast at hx hd'
    have h3 : 3 * x + d = 2 * (3 * shift x + shift d + 2) := by
      linear_combination -3 * hx - hd'
    have h4 : shift (3 * x + d) = 3 * shift x + shift d + 2 := by rw [h3, shift_two_mul]
    simp only [T, h, one_ne_zero, ↓reduceIte]
    rw [h4]
    push_cast
    linear_combination -h3

theorem T_of_bit_zero {d x : ℤ_[2]} (h : bit x = 0) : 2 * T d x = x := by
  have hx := bit_add_two_mul_shift x
  rw [h] at hx
  simp only [T, h, ↓reduceIte]
  push_cast at hx
  linear_combination hx

theorem T_of_bit_one {d x : ℤ_[2]} (hd : bit d = 1) (h : bit x = 1) : 2 * T d x = 3 * x + d := by
  have := two_mul_T hd x
  rw [h] at this
  simpa using this

/-! ## The conjugacy `Φ_d` -/

/-- The Bernstein–Lagarias parity-vector map `Φ_d(x) = Σ_k (T_d^k(x) mod 2) 2^k`. -/
noncomputable def Phi (d x : ℤ_[2]) : ℤ_[2] := ∑' k, (bit ((T d)^[k] x) : ℤ_[2]) * 2 ^ k

/-- Functional equation `Φ_d(x) = bit x + 2 Φ_d(T_d x)`. -/
theorem Phi_eq (d x : ℤ_[2]) : Phi d x = bit x + 2 * Phi d (T d x) := by
  unfold Phi
  rw [(summable_mul_two_pow _).tsum_eq_zero_add]
  simp only [Function.iterate_zero, id, pow_zero, mul_one, Function.iterate_succ_apply]
  congr 1
  rw [← (summable_mul_two_pow _).tsum_mul_left]
  congr 1
  funext k
  rw [pow_succ]
  ring

theorem bit_Phi (d x : ℤ_[2]) : bit (Phi d x) = bit x := by
  rw [Phi_eq]
  exact bit_of_decomp (bit_lt_two x) _

/-- `Φ_d` conjugates `T_d` to the shift. -/
theorem shift_Phi (d x : ℤ_[2]) : shift (Phi d x) = Phi d (T d x) := by
  rw [Phi_eq]
  exact shift_of_decomp (bit_lt_two x) _

theorem Phi_T (d x : ℤ_[2]) : Phi d (T d x) = shift (Phi d x) := (shift_Phi d x).symm

theorem shift_iterate_Phi (d x : ℤ_[2]) (k : ℕ) :
    shift^[k] (Phi d x) = Phi d ((T d)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, shift_Phi, ih, Function.iterate_succ_apply]

/-- `T_d` preserves `2`-adic differences up to the unit `3^b` and one halving, on a parity
class. -/
theorem two_mul_T_sub {d : ℤ_[2]} (hd : bit d = 1) {x y : ℤ_[2]} (h : bit x = bit y) :
    2 * (T d x - T d y) = 3 ^ bit x * (x - y) := by
  have hx := two_mul_T hd x
  have hy := two_mul_T hd y
  rw [← h] at hy
  linear_combination hx - hy

/-- **Isometry of `Φ_d`, divisibility form.** -/
theorem two_pow_dvd_Phi_sub_iff {d : ℤ_[2]} (hd : bit d = 1) (n : ℕ) (x y : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ Phi d x - Phi d y ↔ (2 : ℤ_[2]) ^ n ∣ x - y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hx := bit_add_two_mul_shift x
    have hy := bit_add_two_mul_shift y
    by_cases h : bit x = bit y
    · have e1 : Phi d x - Phi d y = 2 * (Phi d (T d x) - Phi d (T d y)) := by
        rw [Phi_eq d x, Phi_eq d y, h]
        ring
      have e2 : (2 : ℤ_[2]) * (x - y) = 2 * ((isUnit_three.pow (bit x)).unit⁻¹ * (2 * (T d x - T d y))) := by
        rw [two_mul_T_sub hd h]
        have := (isUnit_three.pow (bit x)).val_inv_mul
        linear_combination (-2 * (x - y)) * this
      have e3 : x - y = (isUnit_three.pow (bit x)).unit⁻¹ * (2 * (T d x - T d y)) :=
        mul_left_cancel₀ two_ne_zero e2
      rw [e1, pow_succ', mul_dvd_mul_iff_left two_ne_zero, ih, e3,
        Units.dvd_mul_left, mul_dvd_mul_iff_left two_ne_zero]
    · have hodd : ∀ w : ℤ_[2], ¬ (2 : ℤ_[2]) ^ (n + 1) ∣ ((bit x : ℤ_[2]) - bit y) + 2 * w := by
        intro w hw
        have h2 : (2 : ℤ_[2]) ∣ ((bit x : ℤ_[2]) - bit y) + 2 * w :=
          (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans hw
        have h3 : (2 : ℤ_[2]) ∣ ((bit x : ℤ_[2]) - bit y) := by
          have := dvd_sub h2 (dvd_mul_right 2 w)
          simpa using this
        have h4 : (2 : ℤ_[2]) ∣ (((bit x : ℤ) - (bit y : ℤ) : ℤ) : ℤ_[2]) := by
          push_cast
          exact h3
        rw [two_dvd_intCast_iff] at h4
        have := bit_lt_two x
        have := bit_lt_two y
        omega
      constructor
      · intro hdiv
        exact absurd (by rw [Phi_eq d x, Phi_eq d y] at hdiv; convert hdiv using 1; ring)
          (hodd (Phi d (T d x) - Phi d (T d y)))
      · intro hdiv
        exact absurd (by rw [← hx, ← hy] at hdiv; convert hdiv using 1; ring)
          (hodd (shift x - shift y))

/-- **`Φ_d` is a `2`-adic isometry.** -/
theorem norm_Phi_sub {d : ℤ_[2]} (hd : bit d = 1) (x y : ℤ_[2]) :
    ‖Phi d x - Phi d y‖ = ‖x - y‖ :=
  norm_eq_of_two_pow_dvd_iff fun n => two_pow_dvd_Phi_sub_iff hd n x y

theorem isometry_Phi {d : ℤ_[2]} (hd : bit d = 1) : Isometry (Phi d) :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, norm_Phi_sub hd]

theorem Phi_injective {d : ℤ_[2]} (hd : bit d = 1) : Function.Injective (Phi d) :=
  (isometry_Phi hd).injective

/-! ## Bernstein's closed-form inverse `Ψ_d = Φ_d⁻¹` -/

/-- Number of `1`-bits among the first `k` binary digits of `y`. -/
noncomputable def ones (y : ℤ_[2]) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, bit (shift^[i] y)

theorem ones_succ (y : ℤ_[2]) (k : ℕ) : ones y (k + 1) = bit y + ones (shift y) k := by
  unfold ones
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero, id, Function.iterate_succ_apply]
  ring

/-- **Bernstein's series.**  If the `1`-bits of `y` sit at positions `a_0 < a_1 < ...`, this is
`-d Σ_j 2^{a_j} / 3^{j+1}`; the sum is written over all bit positions `k`, the `j`-th `1`-bit
being the one preceded by exactly `j = ones y k` earlier `1`-bits. -/
noncomputable def Psi (d y : ℤ_[2]) : ℤ_[2] :=
  -d * ∑' k, ((bit (shift^[k] y) : ℤ_[2]) * inv3 ^ (ones y k + 1)) * 2 ^ k

theorem Psi_eq (d y : ℤ_[2]) :
    Psi d y = -d * bit y * inv3 + 2 * inv3 ^ bit y * Psi d (shift y) := by
  unfold Psi
  rw [(summable_mul_two_pow _).tsum_eq_zero_add]
  have e : (fun k => ((bit (shift^[k + 1] y) : ℤ_[2]) * inv3 ^ (ones y (k + 1) + 1)) * 2 ^ (k + 1))
      = fun k => (2 * inv3 ^ bit y) *
          (((bit (shift^[k] (shift y)) : ℤ_[2]) * inv3 ^ (ones (shift y) k + 1)) * 2 ^ k) := by
    funext k
    rw [ones_succ, Function.iterate_succ_apply, pow_succ 2 k,
      show bit y + ones (shift y) k + 1 = bit y + (ones (shift y) k + 1) by ring, pow_add]
    ring
  rw [e, (summable_mul_two_pow _).tsum_mul_left]
  simp only [Function.iterate_zero, id, ones, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_one, pow_zero, mul_one]
  ring

/-- Functional equation of `Ψ_d`: `3^{bit y} Ψ_d(y) + (bit y) d = 2 Ψ_d(σ y)`. -/
theorem Psi_step (d y : ℤ_[2]) :
    3 ^ bit y * Psi d y + bit y * d = 2 * Psi d (shift y) := by
  have h := Psi_eq d y
  rcases bit_eq_zero_or_one y with hb | hb
  · rw [hb] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · rw [hb] at h ⊢
    push_cast at h ⊢
    linear_combination 3 * h + (2 * Psi d (shift y) - d) * three_mul_inv3

theorem Psi_two_mul (d y : ℤ_[2]) : Psi d (2 * y) = 2 * Psi d y := by
  have := Psi_step d (2 * y)
  rw [bit_two_mul, shift_two_mul] at this
  simpa using this

theorem Psi_one_add_two_mul (d y : ℤ_[2]) : 3 * Psi d (1 + 2 * y) + d = 2 * Psi d y := by
  have := Psi_step d (1 + 2 * y)
  rw [bit_one_add_two_mul, shift_one_add_two_mul] at this
  simpa using this

theorem Psi_zero (d : ℤ_[2]) : Psi d 0 = 0 := by
  have := Psi_two_mul d 0
  rw [mul_zero] at this
  linear_combination -this

theorem bit_Psi {d : ℤ_[2]} (hd : bit d = 1) (y : ℤ_[2]) : bit (Psi d y) = bit y := by
  have h := Psi_step d y
  rcases bit_eq_zero_or_one y with hb | hb
  · rw [hb] at h ⊢
    rw [bit_eq_zero_iff]
    exact ⟨Psi d (shift y), by push_cast at h; linear_combination h⟩
  · rw [hb] at h ⊢
    have hd' := bit_add_two_mul_shift d
    rw [hd] at hd'
    push_cast at h hd'
    have e : Psi d y = 1 + 2 * (Psi d (shift y) - Psi d y - shift d - 1) := by
      linear_combination h + hd'
    rw [e]
    exact bit_one_add_two_mul _

/-- `Ψ_d` conjugates the shift back to `T_d`. -/
theorem T_Psi {d : ℤ_[2]} (hd : bit d = 1) (y : ℤ_[2]) : T d (Psi d y) = Psi d (shift y) := by
  have h := two_mul_T hd (Psi d y)
  rw [bit_Psi hd, Psi_step] at h
  exact mul_left_cancel₀ two_ne_zero h

theorem T_iterate_Psi {d : ℤ_[2]} (hd : bit d = 1) (y : ℤ_[2]) (k : ℕ) :
    (T d)^[k] (Psi d y) = Psi d (shift^[k] y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, T_Psi hd, ih, Function.iterate_succ_apply]

/-- `Φ_d ∘ Ψ_d = id`. -/
theorem Phi_Psi {d : ℤ_[2]} (hd : bit d = 1) (y : ℤ_[2]) : Phi d (Psi d y) = y := by
  have key : ∀ n : ℕ, ∀ y : ℤ_[2], (2 : ℤ_[2]) ^ n ∣ Phi d (Psi d y) - y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      obtain ⟨c, hc⟩ := ih (shift y)
      refine ⟨c, ?_⟩
      have hy := bit_add_two_mul_shift y
      rw [Phi_eq, bit_Psi hd, T_Psi hd, pow_succ']
      linear_combination 2 * hc + hy
  exact sub_eq_zero.mp (eq_zero_of_forall_two_pow_dvd fun n => key n y)

/-- `Ψ_d ∘ Φ_d = id`. -/
theorem Psi_Phi {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : Psi d (Phi d x) = x :=
  Phi_injective hd (Phi_Psi hd _)

theorem Phi_bijective {d : ℤ_[2]} (hd : bit d = 1) : Function.Bijective (Phi d) :=
  ⟨Phi_injective hd, fun y => ⟨Psi d y, Phi_Psi hd y⟩⟩

/-- `Φ_d` as an isometric equivalence of `ℤ_[2]` with explicit inverse `Ψ_d`. -/
noncomputable def PhiIsometryEquiv {d : ℤ_[2]} (hd : bit d = 1) : ℤ_[2] ≃ᵢ ℤ_[2] where
  toFun := Phi d
  invFun := Psi d
  left_inv := Psi_Phi hd
  right_inv := Phi_Psi hd
  isometry_toFun := isometry_Phi hd

/-- `Φ_d` as a homeomorphism of `ℤ_[2]`. -/
noncomputable def PhiHomeomorph {d : ℤ_[2]} (hd : bit d = 1) : ℤ_[2] ≃ₜ ℤ_[2] :=
  (PhiIsometryEquiv hd).toHomeomorph

theorem norm_Psi_sub {d : ℤ_[2]} (hd : bit d = 1) (x y : ℤ_[2]) :
    ‖Psi d x - Psi d y‖ = ‖x - y‖ := by
  have := norm_Phi_sub hd (Psi d x) (Psi d y)
  rw [Phi_Psi hd, Phi_Psi hd] at this
  exact this.symm

/-! ## The scaling law `Φ_{ed}(e x) = Φ_d(x)` and `Φ_d⁻¹ = d · Φ_1⁻¹` -/

theorem bit_mul_of_bit_one {e : ℤ_[2]} (he : bit e = 1) (x : ℤ_[2]) : bit (e * x) = bit x := by
  have hx := bit_add_two_mul_shift x
  have he' := bit_add_two_mul_shift e
  rw [he] at he'
  push_cast at he'
  have h : e * x = (bit x : ℤ_[2]) + 2 * (shift e * bit x + e * shift x) := by
    linear_combination (-e) * hx + (-(bit x : ℤ_[2])) * he'
  rw [h]
  exact bit_of_decomp (bit_lt_two x) _

theorem bit_neg_one : bit (-1) = 1 := by
  have := bit_one_add_two_mul (-1)
  norm_num at this
  exact this

/-- **Scaling law for the maps.**  Multiplication by an odd `2`-adic integer `e` conjugates
`T_d` to `T_{ed}`. -/
theorem T_mul {e d : ℤ_[2]} (he : bit e = 1) (hd : bit d = 1) (x : ℤ_[2]) :
    T (e * d) (e * x) = e * T d x := by
  have hed : bit (e * d) = 1 := by rw [bit_mul_of_bit_one he, hd]
  have h1 := two_mul_T hed (e * x)
  have h2 := two_mul_T hd x
  rw [bit_mul_of_bit_one he] at h1
  exact mul_left_cancel₀ two_ne_zero (by linear_combination h1 - e * h2)

theorem T_iterate_mul {e d : ℤ_[2]} (he : bit e = 1) (hd : bit d = 1) (x : ℤ_[2]) (k : ℕ) :
    (T (e * d))^[k] (e * x) = e * (T d)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, T_mul he hd, ih, Function.iterate_succ_apply]

/-- **Scaling law for the conjugacies.** -/
theorem Phi_mul {e d : ℤ_[2]} (he : bit e = 1) (hd : bit d = 1) (x : ℤ_[2]) :
    Phi (e * d) (e * x) = Phi d x := by
  unfold Phi
  congr 1
  funext k
  rw [T_iterate_mul he hd, bit_mul_of_bit_one he]

/-- `Φ_d(d x) = Φ_1(x)` for every odd `d`. -/
theorem Phi_scaling {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : Phi d (d * x) = Phi 1 x := by
  have := Phi_mul hd bit_one x
  rwa [mul_one] at this

/-- **`Φ_d⁻¹ = d · Φ_1⁻¹`**, for every `d`. -/
theorem Psi_scaling (d y : ℤ_[2]) : Psi d y = d * Psi 1 y := by
  unfold Psi
  ring

theorem Psi_mul (e d y : ℤ_[2]) : Psi (e * d) y = e * Psi d y := by
  rw [Psi_scaling (e * d), Psi_scaling d]
  ring

/-- The sign flip `T_{-1}(-x) = -T_1(x)`: the `3n-1` problem is the `3n+1` problem on
negative integers. -/
theorem T_neg {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : T (-d) (-x) = -T d x := by
  have := T_mul bit_neg_one hd x
  simpa using this

theorem Phi_neg {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : Phi (-d) (-x) = Phi d x := by
  have := Phi_mul bit_neg_one hd x
  simpa using this

/-! ## Binary prefixes and unrolling -/

/-- The number represented by the first `S` binary digits of `y`. -/
noncomputable def pref (y : ℤ_[2]) (S : ℕ) : ℕ :=
  ∑ k ∈ Finset.range S, bit (shift^[k] y) * 2 ^ k

theorem pref_lt (y : ℤ_[2]) (S : ℕ) : pref y S < 2 ^ S := by
  induction S with
  | zero => simp [pref]
  | succ S ih =>
    have hb := bit_lt_two (shift^[S] y)
    have e : pref y (S + 1) = pref y S + bit (shift^[S] y) * 2 ^ S := by
      unfold pref
      rw [Finset.sum_range_succ]
    rw [e, pow_succ]
    nlinarith

/-- Binary expansion with remainder: `y = pref_S(y) + 2^S σ^S(y)`. -/
theorem pref_add (y : ℤ_[2]) (S : ℕ) : (pref y S : ℤ_[2]) + 2 ^ S * shift^[S] y = y := by
  induction S with
  | zero => simp [pref]
  | succ S ih =>
    have e : pref y (S + 1) = pref y S + bit (shift^[S] y) * 2 ^ S := by
      unfold pref
      rw [Finset.sum_range_succ]
    have h := bit_add_two_mul_shift (shift^[S] y)
    rw [e, Function.iterate_succ_apply', pow_succ]
    push_cast
    linear_combination ih + (2 : ℤ_[2]) ^ S * h

/-- Number of `1`-bits among the lowest `S` binary digits of `w`. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | S + 1, w => w % 2 + popc S (w / 2)

/-- The cycle numerator `Σ_j 3^{K-1-j} 2^{a_j}` of the length-`S` binary word `w` whose `1`-bits
sit at positions `a_0 < ... < a_{K-1}`. -/
def num : ℕ → ℕ → ℕ
  | 0, _ => 0
  | S + 1, w => 3 ^ popc S (w / 2) * (w % 2) + 2 * num S (w / 2)

theorem natCast_decomp (w S : ℕ) (y : ℤ_[2]) :
    (w : ℤ_[2]) + 2 ^ (S + 1) * y
      = ((w % 2 : ℕ) : ℤ_[2]) + 2 * (((w / 2 : ℕ) : ℤ_[2]) + 2 ^ S * y) := by
  have h := congrArg (Nat.cast : ℕ → ℤ_[2]) (Nat.mod_add_div w 2)
  push_cast at h
  rw [pow_succ]
  linear_combination -h

theorem shift_iterate_unroll (S w : ℕ) (hw : w < 2 ^ S) (y : ℤ_[2]) :
    shift^[S] ((w : ℤ_[2]) + 2 ^ S * y) = y := by
  induction S generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    simp [this]
  | succ S ih =>
    have hw2 : w / 2 < 2 ^ S := by rw [pow_succ] at hw; omega
    rw [Function.iterate_succ_apply, natCast_decomp,
      shift_of_decomp (Nat.mod_lt _ (by norm_num)), ih _ hw2]

/-- **Unrolling `Ψ_d` along a binary prefix.** -/
theorem Psi_unroll (d : ℤ_[2]) (S w : ℕ) (hw : w < 2 ^ S) (y : ℤ_[2]) :
    3 ^ popc S w * Psi d ((w : ℤ_[2]) + 2 ^ S * y) + d * num S w = 2 ^ S * Psi d y := by
  induction S generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    simp [this, popc, num]
  | succ S ih =>
    have hw2 : w / 2 < 2 ^ S := by rw [pow_succ] at hw; omega
    have h1 := ih _ hw2
    have h2 := Psi_step d ((w : ℤ_[2]) + 2 ^ (S + 1) * y)
    have hm : w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [natCast_decomp, bit_of_decomp hm, shift_of_decomp hm] at h2
    rw [natCast_decomp]
    simp only [popc, num]
    rw [pow_add, pow_succ 2 S]
    push_cast
    linear_combination (3 : ℤ_[2]) ^ popc S (w / 2) * h2 + 2 * h1

/-- **Bernstein's formula on natural numbers** (finitely many `1`-bits):
`Ψ_d(w) = -d · num / 3^K`. -/
theorem Psi_natCast (d : ℤ_[2]) (S w : ℕ) (hw : w < 2 ^ S) :
    3 ^ popc S w * Psi d (w : ℤ_[2]) = -(d * num S w) := by
  have := Psi_unroll d S w hw 0
  rw [mul_zero, add_zero, Psi_zero, mul_zero] at this
  linear_combination this

/-- **Exact rational formula at a periodic point.**  If `r = w + 2^S r`, i.e.
`r = w / (1 - 2^S)` has purely periodic binary expansion with period word `w`, then
`Ψ_d(r) = d · num(S, w) / (2^S - 3^K)`. -/
theorem Psi_periodic (d : ℤ_[2]) {S w : ℕ} (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) :
    ((2 : ℤ_[2]) ^ S - 3 ^ popc S w) * Psi d r = d * num S w := by
  have h := Psi_unroll d S w hw r
  rw [← hr] at h
  linear_combination -h

/-- **Self-affinity of `Φ_d⁻¹`.**  On the cylinder `w + 2^S ℤ_2` the function `Ψ_d` is the
affine image `Ψ_d(w) + (2^S / 3^K) Ψ_d(y)` of itself. -/
theorem Psi_affine (d : ℤ_[2]) {S w : ℕ} (hw : w < 2 ^ S) (y : ℤ_[2]) :
    3 ^ popc S w * Psi d ((w : ℤ_[2]) + 2 ^ S * y)
      = 3 ^ popc S w * Psi d (w : ℤ_[2]) + 2 ^ S * Psi d y := by
  have h1 := Psi_unroll d S w hw y
  have h2 := Psi_natCast d S w hw
  linear_combination h1 - h2

/-- **Periodisation.**  The value at the periodic point `w/(1 - 2^S)` is the fixed point of the
affine branch map `x ↦ Ψ_d(w) + (2^S/3^K) x`: `(3^K - 2^S) Ψ_d(r) = 3^K Ψ_d(w)`. -/
theorem Psi_periodic_eq_natCast (d : ℤ_[2]) {S w : ℕ} (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) :
    ((3 : ℤ_[2]) ^ popc S w - 2 ^ S) * Psi d r = 3 ^ popc S w * Psi d (w : ℤ_[2]) := by
  have h1 := Psi_periodic d hw hr
  have h2 := Psi_natCast d S w hw
  linear_combination -h1 - h2

theorem periodic_of_eq {S w : ℕ} (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) : shift^[S] r = r := by
  conv_lhs => rw [hr]
  exact shift_iterate_unroll S w hw r

theorem eq_of_periodic {S : ℕ} {r : ℤ_[2]} (h : shift^[S] r = r) :
    r = (pref r S : ℤ_[2]) + 2 ^ S * r := by
  have := pref_add r S
  rw [h] at this
  exact this.symm

/-- Every binary word of positive length is the period of a (unique) `2`-adic integer,
namely `w / (1 - 2^S)`. -/
theorem exists_periodic {S : ℕ} (hS : 0 < S) (w : ℕ) :
    ∃ r : ℤ_[2], r = (w : ℤ_[2]) + 2 ^ S * r := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have hb : bit ((1 : ℤ_[2]) - 2 ^ (S' + 1)) = 1 := by
    have := bit_one_add_two_mul (-(2 : ℤ_[2]) ^ S')
    rw [show (1 : ℤ_[2]) - 2 ^ (S' + 1) = 1 + 2 * (-(2 : ℤ_[2]) ^ S') by rw [pow_succ]; ring]
    exact this
  have hu := isUnit_of_bit_eq_one hb
  refine ⟨w * ↑(hu.unit⁻¹), ?_⟩
  have := hu.mul_val_inv
  linear_combination (w : ℤ_[2]) * this

theorem two_pow_ne_three_pow {S : ℕ} (hS : 0 < S) (K : ℕ) : (2 : ℤ) ^ S ≠ 3 ^ K := by
  intro h
  have h2 : (2 : ℤ) ∣ 3 ^ K := h ▸ dvd_pow_self 2 (by omega)
  have h3 := Int.prime_two.dvd_of_dvd_pow h2
  omega

theorem num_pos {S w : ℕ} (h0 : 0 < w) (hw : w < 2 ^ S) : 0 < num S w := by
  induction S generalizing w with
  | zero => simp at hw; omega
  | succ S ih =>
    simp only [num]
    rcases Nat.mod_two_eq_zero_or_one w with h | h
    · have hw2 : w / 2 < 2 ^ S := by rw [pow_succ] at hw; omega
      have := ih (w := w / 2) (by omega) hw2
      omega
    · rw [h]
      have : 0 < 3 ^ popc S (w / 2) := by positivity
      omega

/-! ## Integer and natural-number shortcut maps -/

/-- The integer `3n+d` shortcut map. -/
def Tz (d n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- The frozen problem's shortcut map on `ℕ`. -/
def T1 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem bit_intCast_of_odd {d : ℤ} (hd : d % 2 = 1) : bit (d : ℤ_[2]) = 1 := by
  rw [bit_intCast, hd]
  rfl

theorem T_intCast {d : ℤ} (hd : d % 2 = 1) (n : ℤ) :
    T (d : ℤ_[2]) (n : ℤ_[2]) = ((Tz d n : ℤ) : ℤ_[2]) := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ_[2]))
  rw [two_mul_T (bit_intCast_of_odd hd), bit_intCast]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · have e : n = 2 * Tz d n := by
      simp only [Tz, h, ↓reduceIte]
      omega
    rw [h]
    simp only [Int.toNat_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast e
  · have e : 3 * n + d = 2 * Tz d n := by
      simp only [Tz, h, one_ne_zero, ↓reduceIte]
      omega
    rw [h]
    simp only [Int.toNat_one, pow_one, Nat.cast_one, one_mul]
    exact_mod_cast e

theorem T_iterate_intCast {d : ℤ} (hd : d % 2 = 1) (n : ℤ) (k : ℕ) :
    (T (d : ℤ_[2]))^[k] (n : ℤ_[2]) = (((Tz d)^[k] n : ℤ) : ℤ_[2]) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, T_intCast hd, ih, Function.iterate_succ_apply]

theorem Tz_natCast (n : ℕ) : Tz 1 (n : ℤ) = (T1 n : ℤ) := by
  unfold Tz T1
  split_ifs <;> omega

theorem Tz_iterate_natCast (n k : ℕ) : (Tz 1)^[k] (n : ℤ) = (T1^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Tz_natCast, ih, Function.iterate_succ_apply]

theorem T_iterate_natCast (n k : ℕ) : (T 1)^[k] (n : ℤ_[2]) = ((T1^[k] n : ℕ) : ℤ_[2]) := by
  have h := T_iterate_intCast (d := 1) (by norm_num) (n : ℤ) k
  rw [Tz_iterate_natCast] at h
  simpa using h

/-! ## Equivalences with the frozen statement -/

theorem iter_succ' (k n : ℕ) : Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (Collatz.step n)

theorem iter_add (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter a (Collatz.iter b n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => exact ih (Collatz.step n)

theorem T1_eq_iter (n : ℕ) : ∃ a, 1 ≤ a ∧ T1 n = Collatz.iter a n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, le_rfl, by simp [T1, Collatz.iter, Collatz.step, h]⟩
  · refine ⟨2, by norm_num, ?_⟩
    have h2 : (3 * n + 1) % 2 = 0 := by omega
    simp [T1, Collatz.iter, Collatz.step, h, h2]

/-- The shortcut orbit is a sub-orbit of the frozen orbit. -/
theorem T1_iterate_eq_iter (j n : ℕ) : ∃ k, j ≤ k ∧ T1^[j] n = Collatz.iter k n := by
  induction j generalizing n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨a, ha, hTa⟩ := T1_eq_iter n
    obtain ⟨k, hk, hTk⟩ := ih (T1 n)
    exact ⟨k + a, by omega, by rw [Function.iterate_succ_apply, hTk, hTa, iter_add]⟩

theorem shortcut_of_iter (k : ℕ) : ∀ n : ℕ, Collatz.iter k n = 1 → ∃ j, T1^[j] n = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n h
    rcases k with _ | k
    · exact ⟨0, h⟩
    have h' : Collatz.iter k (Collatz.step n) = 1 := h
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hs : Collatz.step n = T1 n := by simp [Collatz.step, T1, hn]
      rw [hs] at h'
      obtain ⟨j, hj⟩ := ih k (by omega) _ h'
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
    · have hs : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, hn]
      rw [hs] at h'
      rcases k with _ | k
      · have : 3 * n + 1 = 1 := h'
        omega
      · have h'' : Collatz.iter k (Collatz.step (3 * n + 1)) = 1 := h'
        have h2 : (3 * n + 1) % 2 = 0 := by omega
        have hs2 : Collatz.step (3 * n + 1) = T1 n := by simp [Collatz.step, T1, hn, h2]
        rw [hs2] at h''
        obtain ⟨j, hj⟩ := ih k (by omega) _ h''
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

/-- The frozen conjecture, in terms of the shortcut map. -/
theorem conjecture_iff_shortcut :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ j, T1^[j] n = 1 := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    exact shortcut_of_iter k n hk
  · intro h n hn
    obtain ⟨j, hj⟩ := h n hn
    obtain ⟨k, -, hk⟩ := T1_iterate_eq_iter j n
    exact ⟨k, by rw [← hk, hj]⟩

theorem shift_iterate_Phi_natCast (n k : ℕ) :
    shift^[k] (Phi 1 (n : ℤ_[2])) = Phi 1 ((T1^[k] n : ℕ) : ℤ_[2]) := by
  rw [shift_iterate_Phi, T_iterate_natCast]

theorem Phi_natCast_injective {a b : ℕ} (h : Phi 1 (a : ℤ_[2]) = Phi 1 (b : ℤ_[2])) : a = b :=
  Nat.cast_injective (Phi_injective bit_one h)

theorem T1_one : T1 1 = 2 := by decide

theorem T1_two : T1 2 = 1 := by decide

/-- **The frozen conjecture as a statement about shift orbits of `Φ_1(ℕ)`.** -/
theorem conjecture_iff_shift_orbit :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n →
      ∃ k, shift^[k] (Phi 1 (n : ℤ_[2])) ∈ ({Phi 1 1, Phi 1 2} : Set ℤ_[2]) := by
  rw [conjecture_iff_shortcut]
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, Or.inl ?_⟩
    rw [shift_iterate_Phi_natCast, hj, Nat.cast_one]
  · rintro ⟨k, hk⟩
    rw [shift_iterate_Phi_natCast] at hk
    rcases hk with hk | hk
    · exact ⟨k, Phi_natCast_injective (b := 1) (by rw [Nat.cast_one]; exact hk)⟩
    · have h2 : T1^[k] n = 2 :=
        Phi_natCast_injective (b := 2) (by rw [Nat.cast_ofNat]; exact hk)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', h2, T1_two]⟩

theorem T_one_one : T 1 (1 : ℤ_[2]) = 2 := by
  have h := T_iterate_natCast 1 1
  rw [Function.iterate_one, Function.iterate_one, T1_one] at h
  exact_mod_cast h

theorem T_one_two : T 1 (2 : ℤ_[2]) = 1 := by
  have h := T_iterate_natCast 2 1
  rw [Function.iterate_one, Function.iterate_one, T1_two] at h
  exact_mod_cast h

/-- `Φ_1(1) = -1/3` (binary digits `1,0,1,0,...`). -/
theorem three_mul_Phi_one_one : 3 * Phi 1 (1 : ℤ_[2]) = -1 := by
  have h1 := Phi_eq 1 1
  have h2 := Phi_eq 1 2
  have hb2 : bit (2 : ℤ_[2]) = 0 := by simpa using bit_two_mul 1
  rw [bit_one, T_one_one] at h1
  rw [hb2, T_one_two] at h2
  push_cast at h1 h2
  linear_combination -h1 - 2 * h2

/-- `Φ_1(2) = -2/3` (binary digits `0,1,0,1,...`). -/
theorem three_mul_Phi_one_two : 3 * Phi 1 (2 : ℤ_[2]) = -2 := by
  have h2 := Phi_eq 1 2
  have hb2 : bit (2 : ℤ_[2]) = 0 := by simpa using bit_two_mul 1
  rw [hb2, T_one_two] at h2
  push_cast at h2
  linear_combination 3 * h2 + 2 * three_mul_Phi_one_one

/-! ## Cycles -/

/-- The frozen map has no cycle in the positive integers other than `1 → 4 → 2 → 1`. -/
def NoNontrivialCycles : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → Collatz.iter k n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- The shortcut map has no cycle in the positive integers other than `1 → 2 → 1`. -/
def NoNontrivialShortcutCycles : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → T1^[k] n = n → n = 1 ∨ n = 2

theorem iter_shortcut_cases (k n : ℕ) :
    ∃ j, (Collatz.iter k n = T1^[j] n ∧ (0 < k → 0 < j)) ∨
      (T1^[j] n % 2 = 1 ∧ Collatz.iter k n = 3 * T1^[j] n + 1) := by
  induction k with
  | zero => exact ⟨0, Or.inl ⟨rfl, fun h => h⟩⟩
  | succ k ih =>
    obtain ⟨j, ⟨h, -⟩ | ⟨hodd, h⟩⟩ := ih
    · rcases Nat.mod_two_eq_zero_or_one (T1^[j] n) with hm | hm
      · refine ⟨j + 1, Or.inl ⟨?_, fun _ => Nat.succ_pos j⟩⟩
        rw [iter_succ', h, Function.iterate_succ_apply']
        simp [Collatz.step, T1, hm]
      · refine ⟨j, Or.inr ⟨hm, ?_⟩⟩
        rw [iter_succ', h]
        simp [Collatz.step, hm]
    · refine ⟨j + 1, Or.inl ⟨?_, fun _ => Nat.succ_pos j⟩⟩
      rw [iter_succ', h, Function.iterate_succ_apply']
      have h2 : (3 * T1^[j] n + 1) % 2 = 0 := by omega
      simp [Collatz.step, T1, hodd, h2]

theorem T1_iterate_one (j : ℕ) : T1^[j] 1 = 1 ∨ T1^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr T1_one
    · exact Or.inl T1_two

theorem T1_iterate_four (j : ℕ) : T1^[j + 1] 4 = 1 ∨ T1^[j + 1] 4 = 2 := by
  have h4 : T1 4 = 2 := by decide
  rw [Function.iterate_succ_apply, h4, ← T1_one, ← Function.iterate_succ_apply]
  exact T1_iterate_one (j + 1)

theorem noNontrivialCycles_iff_shortcut : NoNontrivialCycles ↔ NoNontrivialShortcutCycles := by
  constructor
  · intro h n j hn hj hc
    obtain ⟨k, hk, hT⟩ := T1_iterate_eq_iter j n
    rcases h n k hn (by omega) (by rw [← hT, hc]) with h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      subst h4
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases T1_iterate_four j' with h | h <;> omega
  · intro h n k hn hk hc
    obtain ⟨j, ⟨hT, hpos⟩ | ⟨hodd, hT⟩⟩ := iter_shortcut_cases k n
    · rcases h n j hn (hpos hk) (by rw [← hT, hc]) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rw [hc] at hT
      rcases j with _ | j
      · simp only [Function.iterate_zero, id] at hT
        omega
      · have hn2 : n % 2 = 0 := by omega
        have hT1 : T1 n = n / 2 := by simp [T1, hn2]
        have hT2 : T1 (T1^[j + 1] n) = n / 2 := by
          generalize T1^[j + 1] n = m at hodd hT
          simp only [T1, hodd, one_ne_zero, ↓reduceIte]
          rw [hT]
        have hstep : T1^[j + 1] (T1 n) = T1 n := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hT2, hT1]
        have hpos : 0 < T1 n := by
          rw [hT1]
          omega
        rcases h (T1 n) (j + 1) hpos (Nat.succ_pos j) hstep with h1 | h2
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))

theorem T1_periodic_iff (S n : ℕ) :
    T1^[S] n = n ↔ shift^[S] (Phi 1 (n : ℤ_[2])) = Phi 1 (n : ℤ_[2]) := by
  rw [shift_iterate_Phi_natCast]
  exact ⟨fun h => by rw [h], fun h => Phi_natCast_injective h⟩

/-- **Cycles as periodic (rational) points of `Φ_1⁻¹`.**  The purely periodic `2`-adic integers
`r` (`σ^S r = r`) are exactly the rationals `-w/(2^S - 1)`, `0 ≤ w < 2^S`.  The frozen map has no
nontrivial cycle iff the only positive integers in `Φ_1⁻¹` of that set are `1` and `2`. -/
theorem noNontrivialCycles_iff_periodic_points :
    NoNontrivialCycles ↔ ∀ (r : ℤ_[2]) (S : ℕ), 0 < S → shift^[S] r = r →
      ∀ n : ℕ, 0 < n → Psi 1 r = n → n = 1 ∨ n = 2 := by
  rw [noNontrivialCycles_iff_shortcut]
  constructor
  · intro h r S hS hr n hn hΨ
    have hΦ : Phi 1 (n : ℤ_[2]) = r := by rw [← hΨ, Phi_Psi bit_one]
    exact h n S hn hS ((T1_periodic_iff S n).mpr (by rw [hΦ, hr]))
  · intro h n S hn hS hc
    exact h (Phi 1 n) S hS ((T1_periodic_iff S n).mp hc) n hn (Psi_Phi bit_one _)

/-- **One function for all offsets.**  An integer `m` is `S`-periodic for the `3n+d` shortcut map
iff `m/d` is the value of the single function `Φ_1⁻¹` at an `S`-periodic `2`-adic point. -/
theorem Tz_periodic_iff {d : ℤ} (hd : d % 2 = 1) (S : ℕ) (m : ℤ) :
    (Tz d)^[S] m = m ↔ ∃ r : ℤ_[2], shift^[S] r = r ∧ (d : ℤ_[2]) * Psi 1 r = m := by
  have hbd := bit_intCast_of_odd hd
  constructor
  · intro h
    refine ⟨Phi d m, ?_, ?_⟩
    · rw [shift_iterate_Phi, T_iterate_intCast hd, h]
    · rw [← Psi_scaling, Psi_Phi hbd]
  · rintro ⟨r, hr, hm⟩
    rw [← Psi_scaling] at hm
    have h := T_iterate_Psi hbd r S
    rw [hr, hm, T_iterate_intCast hd] at h
    exact_mod_cast h

/-- **The cycle equation, derived from `Φ_d⁻¹`.**  An integer `m` is `S`-periodic for the `3n+d`
shortcut map iff `(2^S - 3^K) m = d · num(S, w)` for some binary word `w` of length `S`. -/
theorem Tz_periodic_iff_cycle_equation {d : ℤ} (hd : d % 2 = 1) {S : ℕ} (hS : 0 < S) (m : ℤ) :
    (Tz d)^[S] m = m ↔
      ∃ w : ℕ, w < 2 ^ S ∧ ((2 : ℤ) ^ S - 3 ^ popc S w) * m = d * num S w := by
  have hbd := bit_intCast_of_odd hd
  constructor
  · intro h
    have hr : shift^[S] (Phi d m) = Phi d m := by
      rw [shift_iterate_Phi, T_iterate_intCast hd, h]
    refine ⟨pref (Phi d m) S, pref_lt _ _, ?_⟩
    have h1 := Psi_periodic d (pref_lt _ S) (eq_of_periodic hr)
    rw [Psi_Phi hbd] at h1
    exact_mod_cast h1
  · rintro ⟨w, hw, heq⟩
    obtain ⟨r, hr⟩ := exists_periodic hS w
    have h1 := Psi_periodic (d : ℤ_[2]) hw hr
    have h2 := congrArg (Int.cast : ℤ → ℤ_[2]) heq
    push_cast at h2
    have hne : ((2 : ℤ_[2]) ^ S - 3 ^ popc S w) ≠ 0 := by
      have h3 : (((2 : ℤ) ^ S - 3 ^ popc S w : ℤ) : ℤ_[2]) ≠ 0 :=
        Int.cast_ne_zero.mpr (sub_ne_zero.mpr (two_pow_ne_three_pow hS _))
      push_cast at h3
      exact h3
    have hm : Psi (d : ℤ_[2]) r = m := mul_left_cancel₀ hne (h1.trans h2.symm)
    have h := T_iterate_Psi hbd r S
    rw [periodic_of_eq hw hr, hm, T_iterate_intCast hd] at h
    exact_mod_cast h

theorem T1_periodic_iff_cycle_equation {S : ℕ} (hS : 0 < S) (n : ℕ) :
    T1^[S] n = n ↔ ∃ w : ℕ, w < 2 ^ S ∧ ((2 : ℤ) ^ S - 3 ^ popc S w) * n = num S w := by
  have h := Tz_periodic_iff_cycle_equation (d := 1) (by norm_num) hS (n : ℤ)
  rw [Tz_iterate_natCast] at h
  simp only [one_mul] at h
  rw [← h]
  exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

/-- `NoNontrivialCycles` as one Diophantine statement about the cycle numerator. -/
theorem noNontrivialCycles_iff_cycle_equation :
    NoNontrivialCycles ↔ ∀ S w n : ℕ, 0 < S → w < 2 ^ S → 0 < n →
      ((2 : ℤ) ^ S - 3 ^ popc S w) * n = num S w → n = 1 ∨ n = 2 := by
  rw [noNontrivialCycles_iff_shortcut]
  constructor
  · intro h S w n hS hw hn heq
    exact h n S hn hS ((T1_periodic_iff_cycle_equation hS n).mpr ⟨w, hw, heq⟩)
  · intro h n S hn hS hc
    obtain ⟨w, hw, heq⟩ := (T1_periodic_iff_cycle_equation hS n).mp hc
    exact h S w n hS hw hn heq

theorem T1_pos {n : ℕ} (hn : 0 < n) : 0 < T1 n := by
  unfold T1
  split_ifs <;> omega

theorem T1_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T1^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T1_pos ih

/-- A periodic point of the shortcut map whose orbit reaches `1` is `1` or `2`. -/
theorem periodic_reaches_one {n S j : ℕ} (hS : 0 < S) (hc : T1^[S] n = n) (hj : T1^[j] n = 1) :
    n = 1 ∨ n = 2 := by
  have hper : ∀ i, T1^[S * i] n = n := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply, hc, ih]
  have h1 := hper j
  have hle : j ≤ S * j := Nat.le_mul_of_pos_left j hS
  rw [show S * j = (S * j - j) + j by omega, Function.iterate_add_apply, hj] at h1
  rw [← h1]
  exact T1_iterate_one _

/-- **The frozen conjecture = "every `Φ_1(n)` is eventually periodic" + "no nontrivial
cycles".**  Eventual periodicity of the binary digits of `Φ_1(n)` is rationality of `Φ_1(n)`. -/
theorem conjecture_iff_eventually_periodic_and_no_cycles :
    Collatz.Conjecture ↔
      (∀ n : ℕ, 0 < n → ∃ k S, 0 < S ∧
        shift^[S] (shift^[k] (Phi 1 (n : ℤ_[2]))) = shift^[k] (Phi 1 (n : ℤ_[2]))) ∧
      NoNontrivialCycles := by
  rw [conjecture_iff_shortcut, noNontrivialCycles_iff_shortcut]
  constructor
  · intro h
    refine ⟨fun n hn => ?_, fun n S hn hS hc => ?_⟩
    · obtain ⟨j, hj⟩ := h n hn
      refine ⟨j, 2, by norm_num, ?_⟩
      rw [shift_iterate_Phi_natCast, shift_iterate_Phi_natCast, hj]
      rfl
    · obtain ⟨j, hj⟩ := h n hn
      exact periodic_reaches_one hS hc hj
  · rintro ⟨h1, h2⟩ n hn
    obtain ⟨k, S, hS, hper⟩ := h1 n hn
    rw [shift_iterate_Phi_natCast, shift_iterate_Phi_natCast] at hper
    have hc : T1^[S] (T1^[k] n) = T1^[k] n := Phi_natCast_injective hper
    rcases h2 (T1^[k] n) S (T1_iterate_pos hn k) hS hc with h | h
    · exact ⟨k, h⟩
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply', h, T1_two]⟩

/-! ## Sign and denominator of the rational points of `Φ_1⁻¹` -/

/-- **Sign–denominator dichotomy.**  At the periodic point `r = w/(1 - 2^S)`, `w ≠ 0`, write
`Φ_1⁻¹(r) = m/q` with `q > 0`.  Then `(2^S - 3^K) m = q · num(S, w)` with `num > 0`, so the sign
of `Φ_1⁻¹(r)` is the sign of `2^S - 3^K`, and its reduced denominator divides `|2^S - 3^K|`. -/
theorem sign_dichotomy {S w : ℕ} (h0 : 0 < w) (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) {m q : ℤ} (hq : 0 < q)
    (hΨ : (q : ℤ_[2]) * Psi 1 r = m) :
    ((2 : ℤ) ^ S - 3 ^ popc S w) * m = q * num S w ∧
      (0 < m ↔ (3 : ℤ) ^ popc S w < 2 ^ S) ∧ (m < 0 ↔ (2 : ℤ) ^ S < 3 ^ popc S w) := by
  have h := Psi_periodic 1 hw hr
  have heq : ((2 : ℤ) ^ S - 3 ^ popc S w) * m = q * num S w := by
    have h1 : (((2 : ℤ) ^ S - 3 ^ popc S w) * m : ℤ_[2]) = q * num S w := by
      rw [← hΨ]
      linear_combination (q : ℤ_[2]) * h
    exact_mod_cast h1
  have hnum : (0 : ℤ) < num S w := by exact_mod_cast num_pos h0 hw
  have hpos : 0 < ((2 : ℤ) ^ S - 3 ^ popc S w) * m := by
    rw [heq]
    exact mul_pos hq hnum
  refine ⟨heq, ?_, ?_⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => by linarith, fun _ => h2⟩
    · exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => h2⟩

/-- **Denominator-one rigidity on the positive side.**  If `Φ_1⁻¹` takes a positive integer
value `n` at a periodic point with period word `(S, w)`, then either `n ∈ {1, 2}` or:
`n` and its whole orbit lie above the kernel-verified floor `4563410944`, `3^K < 2^S`, and
`2^S - 3^K` divides the cycle numerator. -/
theorem positive_integer_point_rigidity {S w : ℕ} (hS : 0 < S) (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) {n : ℕ} (hn : 0 < n) (hΨ : Psi 1 r = n) :
    (n = 1 ∨ n = 2) ∨
      ((∀ k, 4563410944 ≤ T1^[k] n) ∧ (3 : ℤ) ^ popc S w < 2 ^ S ∧
        ((2 : ℤ) ^ S - 3 ^ popc S w) ∣ (num S w : ℤ)) := by
  have h := Psi_periodic 1 hw hr
  rw [hΨ, one_mul] at h
  have heq : ((2 : ℤ) ^ S - 3 ^ popc S w) * n = num S w := by exact_mod_cast h
  have hc : T1^[S] n = n := (T1_periodic_iff_cycle_equation hS n).mpr ⟨w, hw, heq⟩
  by_cases h12 : n = 1 ∨ n = 2
  · exact Or.inl h12
  refine Or.inr ⟨fun k => ?_, ?_, Dvd.intro _ heq⟩
  · by_contra hlt
    obtain ⟨t, ht⟩ := Collatz.Wave9A.raw_floor_4563410944 (T1_iterate_pos hn k) (not_le.mp hlt)
    obtain ⟨j, hj⟩ := shortcut_of_iter t _ ht
    rw [← Function.iterate_add_apply] at hj
    exact h12 (periodic_reaches_one hS hc hj)
  · have hne := two_pow_ne_three_pow hS (popc S w)
    have hnn : (0 : ℤ) ≤ ((2 : ℤ) ^ S - 3 ^ popc S w) * n := by
      rw [heq]
      positivity
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    by_contra hge
    have h1 : (2 : ℤ) ^ S - 3 ^ popc S w < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hge) with h2 | h2
      · linarith
      · exact absurd h2 hne
    have := mul_neg_of_neg_of_pos h1 hn'
    linarith

/-! ## Witnesses: the same function `Φ_1⁻¹` at negative integers and at fifths -/

/-- `Φ_1⁻¹(0) = 0`, `Φ_1⁻¹(-1/3) = 1`, `Φ_1⁻¹(-2/3) = 2`: the trivial points. -/
theorem Psi_one_trivial {r : ℤ_[2]} (hr : 3 * r = -1) : Psi 1 r = 1 ∧ Psi 1 (2 * r) = 2 := by
  have h := Psi_periodic 1 (S := 2) (w := 1) (r := r) (by norm_num) (by push_cast; linear_combination -hr)
  have e1 : popc 2 1 = 1 := by decide
  have e2 : num 2 1 = 1 := by decide
  rw [e1, e2] at h
  have h1 : Psi 1 r = 1 := by
    push_cast at h
    linear_combination h
  exact ⟨h1, by rw [Psi_two_mul, h1]; norm_num⟩

/-- `Φ_1⁻¹(-1) = -1`: the fixed point `-1` of `3n+1`, i.e. the fixed point `1` of `3n-1`. -/
theorem Psi_one_neg_one : Psi 1 (-1) = -1 := by
  have h := Psi_periodic 1 (S := 1) (w := 1) (r := -1) (by norm_num) (by push_cast; ring)
  have e1 : popc 1 1 = 1 := by decide
  have e2 : num 1 1 = 1 := by decide
  rw [e1, e2] at h
  push_cast at h
  linear_combination -h

/-- `Φ_1⁻¹(-3/7) = -5`: the `3n-1` cycle `5 → 7 → 10`. -/
theorem Psi_one_neg_five {r : ℤ_[2]} (hr : 7 * r = -3) : Psi 1 r = -5 := by
  have h := Psi_periodic 1 (S := 3) (w := 3) (r := r) (by norm_num) (by push_cast; linear_combination -hr)
  have e1 : popc 3 3 = 2 := by decide
  have e2 : num 3 3 = 5 := by decide
  rw [e1, e2] at h
  push_cast at h
  linear_combination -h

/-- `Φ_1⁻¹(-239/2047) = -17`: the `3n-1` cycle through `17` (`S = 11`, `K = 7`,
`3^7 - 2^11 = 139`, numerator `2363 = 139 · 17`). -/
theorem Psi_one_neg_seventeen {r : ℤ_[2]} (hr : 2047 * r = -239) : Psi 1 r = -17 := by
  have h := Psi_periodic 1 (S := 11) (w := 239) (r := r) (by norm_num)
    (by push_cast; linear_combination -hr)
  have e1 : popc 11 239 = 7 := by decide
  have e2 : num 11 239 = 2363 := by decide
  rw [e1, e2] at h
  have h139 : (139 : ℤ_[2]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h139
  push_cast at h
  linear_combination -h

/-- `Φ_1⁻¹(-7/31) = 19/5`: the `3n+5` cycle through `19` (`S = 5`, `K = 3`, `2^5 - 3^3 = 5`). -/
theorem Psi_one_nineteen_fifths {r : ℤ_[2]} (hr : 31 * r = -7) : 5 * Psi 1 r = 19 := by
  have h := Psi_periodic 1 (S := 5) (w := 7) (r := r) (by norm_num) (by push_cast; linear_combination -hr)
  have e1 : popc 5 7 = 3 := by decide
  have e2 : num 5 7 = 19 := by decide
  rw [e1, e2] at h
  push_cast at h
  linear_combination h

/-! ## `Φ_d` permutes residue classes -/

/-- `Φ_d` maps every residue class modulo `2^n` onto a residue class modulo `2^n` (a ball onto
a ball of the same radius).  This is the elementary content of Haar-measure preservation. -/
theorem Phi_image_ball {d : ℤ_[2]} (hd : bit d = 1) (n : ℕ) (x : ℤ_[2]) :
    Phi d '' {x' | (2 : ℤ_[2]) ^ n ∣ x' - x} = {y | (2 : ℤ_[2]) ^ n ∣ y - Phi d x} := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    exact (two_pow_dvd_Phi_sub_iff hd n x' x).mpr hx'
  · intro hy
    refine ⟨Psi d y, ?_, Phi_Psi hd y⟩
    have h := (two_pow_dvd_Phi_sub_iff hd n (Psi d y) x).mp
    rw [Phi_Psi hd] at h
    exact h hy

/-! ## Uniqueness: `Φ_d⁻¹` is determined by two functional equations -/

/-- `Ψ_d` is the unique function with `F(2y) = 2F(y)` and `3F(1+2y) + d = 2F(y)`.  No continuity
is assumed. -/
theorem Psi_unique (d : ℤ_[2]) (F : ℤ_[2] → ℤ_[2]) (h0 : ∀ y, F (2 * y) = 2 * F y)
    (h1 : ∀ y, 3 * F (1 + 2 * y) + d = 2 * F y) : F = Psi d := by
  have key : ∀ n : ℕ, ∀ y : ℤ_[2], (2 : ℤ_[2]) ^ n ∣ F y - Psi d y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      obtain ⟨c, hc⟩ := ih (shift y)
      have hy := bit_add_two_mul_shift y
      rcases bit_eq_zero_or_one y with hb | hb
      · have hy' : y = 2 * shift y := by
          rw [hb] at hy
          push_cast at hy
          linear_combination -hy
        have e1 := h0 (shift y)
        have e2 := Psi_two_mul d (shift y)
        rw [← hy'] at e1 e2
        refine ⟨c, ?_⟩
        rw [pow_succ']
        linear_combination e1 - e2 + 2 * hc
      · have hy' : y = 1 + 2 * shift y := by
          rw [hb] at hy
          push_cast at hy
          linear_combination -hy
        have e1 := h1 (shift y)
        have e2 := Psi_one_add_two_mul d (shift y)
        rw [← hy'] at e1 e2
        refine ⟨inv3 * c, ?_⟩
        rw [pow_succ']
        linear_combination inv3 * (e1 - e2) + 2 * inv3 * hc - (F y - Psi d y) * three_mul_inv3
  funext y
  exact sub_eq_zero.mp (eq_zero_of_forall_two_pow_dvd fun n => key n y)

/-! ## Nowhere differentiability -/

/-- The second difference `Ψ_d(1) - 2Ψ_d(2) + Ψ_d(3) = 4d/9` does not vanish modulo `8`. -/
theorem Psi_second_difference (d : ℤ_[2]) : 9 * (Psi d 1 - 2 * Psi d 2 + Psi d 3) = 4 * d := by
  have h1 := Psi_one_add_two_mul d 0
  have h2 := Psi_two_mul d 1
  have h3 := Psi_one_add_two_mul d 1
  rw [mul_zero, add_zero, Psi_zero, mul_zero] at h1
  rw [mul_one] at h2
  rw [show (1 : ℤ_[2]) + 2 * 1 = 3 by norm_num] at h3
  linear_combination -18 * h2 + 3 * h3 - 7 * h1

/-- **Quantitative non-differentiability, divisibility form.**  In every residue class modulo
`2^n` around `y₀` and for every candidate slope `c`, some `y` has linearisation error
`Ψ_d(y) - Ψ_d(y₀) - c (y - y₀)` not divisible by `2^{n+3}`. -/
theorem Psi_not_differentiable_aux {d : ℤ_[2]} (hd : bit d = 1) (y₀ c : ℤ_[2]) (n : ℕ) :
    ∃ y, (2 : ℤ_[2]) ^ n ∣ y - y₀ ∧
      ¬ (2 : ℤ_[2]) ^ (n + 3) ∣ Psi d y - Psi d y₀ - c * (y - y₀) := by
  by_contra hcon
  push Not at hcon
  have hwlt := pref_lt y₀ n
  have hy0 := pref_add y₀ n
  have hU0 := Psi_unroll d n (pref y₀ n) hwlt (shift^[n] y₀)
  rw [hy0] at hU0
  have key : ∀ z : ℤ_[2], ∃ e, Psi d z - Psi d (shift^[n] y₀)
      - 3 ^ popc n (pref y₀ n) * c * (z - shift^[n] y₀) = 8 * e := by
    intro z
    have hdiv : (2 : ℤ_[2]) ^ n ∣ ((pref y₀ n : ℤ_[2]) + 2 ^ n * z) - y₀ :=
      ⟨z - shift^[n] y₀, by linear_combination hy0⟩
    obtain ⟨e, he⟩ := hcon _ hdiv
    have hU := Psi_unroll d n (pref y₀ n) hwlt z
    refine ⟨3 ^ popc n (pref y₀ n) * e, ?_⟩
    have h2n : (2 : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    apply mul_left_cancel₀ h2n
    rw [pow_add] at he
    linear_combination (3 ^ popc n (pref y₀ n) * c) * hy0 + 3 ^ popc n (pref y₀ n) * he
      - hU + hU0
  obtain ⟨e1, h1⟩ := key 1
  obtain ⟨e2, h2⟩ := key 2
  obtain ⟨e3, h3⟩ := key 3
  have sd := Psi_second_difference d
  have h4 : (4 : ℤ_[2]) ≠ 0 := by norm_num
  have hd2 : d = 2 * (9 * (e1 - 2 * e2 + e3)) := by
    apply mul_left_cancel₀ h4
    linear_combination -sd + 9 * (h1 - 2 * h2 + h3)
  rw [hd2, bit_two_mul] at hd
  omega

/-- **Quantitative non-differentiability, norm form.**  Arbitrarily close to any `y₀`, and for
any slope `c`, the linearisation error is more than `1/8` of the increment. -/
theorem Psi_not_differentiable {d : ℤ_[2]} (hd : bit d = 1) (y₀ c : ℤ_[2]) (n : ℕ) :
    ∃ y, ‖y - y₀‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧
      ‖y - y₀‖ < 8 * ‖Psi d y - Psi d y₀ - c * (y - y₀)‖ := by
  obtain ⟨y, h1, h2⟩ := Psi_not_differentiable_aux hd y₀ c n
  rw [two_pow_dvd_iff_norm_le] at h1 h2
  push Not at h2
  refine ⟨y, h1, ?_⟩
  have e : (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) = 2 ^ (-(n : ℤ)) * (1 / 8) := by
    rw [show (-((n + 3 : ℕ) : ℤ)) = -(n : ℤ) + (-3) by push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [e] at h2
  linarith

theorem exists_two_zpow_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  simpa using hn

/-- **`Φ_d⁻¹` is differentiable at no point of `ℤ_[2]`**: no `c` is a derivative at `y₀`.
(A slope `c ∈ ℚ_[2] \ ℤ_[2]` is excluded already by the isometry property.) -/
theorem Psi_nowhere_differentiable {d : ℤ_[2]} (hd : bit d = 1) (y₀ c : ℤ_[2]) :
    ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - y₀‖ < δ →
      ‖Psi d y - Psi d y₀ - c * (y - y₀)‖ ≤ ε * ‖y - y₀‖ := by
  intro h
  obtain ⟨δ, hδ, hy⟩ := h (1 / 8) (by norm_num)
  obtain ⟨n, hn⟩ := exists_two_zpow_lt hδ
  obtain ⟨y, h1, h2⟩ := Psi_not_differentiable hd y₀ c n
  have := hy y (lt_of_le_of_lt h1 hn)
  linarith

/-- **`Φ_d` is differentiable at no point of `ℤ_[2]`.** -/
theorem Phi_nowhere_differentiable {d : ℤ_[2]} (hd : bit d = 1) (x₀ c : ℤ_[2]) :
    ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, ‖x - x₀‖ < δ →
      ‖Phi d x - Phi d x₀ - c * (x - x₀)‖ ≤ ε * ‖x - x₀‖ := by
  intro h
  rcases bit_eq_zero_or_one c with hc | hc
  · -- a non-unit slope contradicts the isometry property
    obtain ⟨c', rfl⟩ := (bit_eq_zero_iff c).mp hc
    obtain ⟨δ, hδ, hx⟩ := h (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_two_zpow_lt hδ
    have hnorm : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_pow, norm_two, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have e0 : x₀ + 2 ^ n - x₀ = (2 : ℤ_[2]) ^ n := by ring
    have h1 := hx (x₀ + 2 ^ n) (by rw [e0, hnorm]; exact hn)
    rw [e0, hnorm] at h1
    have h2 : ‖Phi d (x₀ + 2 ^ n) - Phi d x₀‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_Phi_sub hd, e0, hnorm]
    have h3 : ‖2 * c' * (2 : ℤ_[2]) ^ n‖ ≤ 1 / 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_mul, norm_mul, norm_two, hnorm]
      have := PadicInt.norm_le_one c'
      nlinarith
    have h4 : ‖Phi d (x₀ + 2 ^ n) - Phi d x₀‖
        ≤ max ‖Phi d (x₀ + 2 ^ n) - Phi d x₀ - 2 * c' * 2 ^ n‖ ‖2 * c' * (2 : ℤ_[2]) ^ n‖ := by
      have := PadicInt.nonarchimedean (Phi d (x₀ + 2 ^ n) - Phi d x₀ - 2 * c' * 2 ^ n)
        (2 * c' * (2 : ℤ_[2]) ^ n)
      simpa using this
    rw [h2] at h4
    rcases le_max_iff.mp h4 with h5 | h5 <;> linarith
  · -- a unit slope would make `Ψ_d` differentiable at `Φ_d x₀`
    have hu := isUnit_of_bit_eq_one hc
    have hcc : c * ↑(hu.unit⁻¹) = 1 := hu.mul_val_inv
    refine Psi_nowhere_differentiable hd (Phi d x₀) ↑(hu.unit⁻¹) fun ε hε => ?_
    obtain ⟨δ, hδ, hx⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hxy : ‖Psi d y - x₀‖ = ‖y - Phi d x₀‖ := by
      have := norm_Psi_sub hd y (Phi d x₀)
      rwa [Psi_Phi hd] at this
    have h1 := hx (Psi d y) (by rw [hxy]; exact hy)
    rw [Phi_Psi hd, hxy] at h1
    have e : Psi d y - Psi d (Phi d x₀) - ↑(hu.unit⁻¹) * (y - Phi d x₀)
        = -↑(hu.unit⁻¹) * (y - Phi d x₀ - c * (Psi d y - x₀)) := by
      rw [Psi_Phi hd]
      linear_combination -(Psi d y - x₀) * hcc
    rw [e, norm_mul, norm_neg]
    have h2 := PadicInt.norm_le_one (↑(hu.unit⁻¹) : ℤ_[2])
    have h3 := norm_nonneg (y - Phi d x₀ - c * (Psi d y - x₀))
    nlinarith

/-! ## Mahler coefficients: the Lipschitz decay `v₂(a_k) ≥ ⌊log₂ k⌋` -/

theorem fwdDiff_iter_shift_sub (c : ℤ_[2]) (n : ℕ) : ∀ f : ℤ_[2] → ℤ_[2],
    (fwdDiff (1 : ℤ_[2]))^[n] (fun x => f (x + c) - f x)
      = fun x => (fwdDiff (1 : ℤ_[2]))^[n] f (x + c) - (fwdDiff (1 : ℤ_[2]))^[n] f x := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    have e : fwdDiff (1 : ℤ_[2]) (fun x => f (x + c) - f x)
        = fun x => fwdDiff (1 : ℤ_[2]) f (x + c) - fwdDiff (1 : ℤ_[2]) f x := by
      funext x
      simp only [fwdDiff]
      rw [show x + 1 + c = x + c + 1 by ring]
      ring
    rw [Function.iterate_succ_apply, e, ih, Function.iterate_succ_apply]

theorem dvd_fwdDiff_iter (c : ℤ_[2]) (n : ℕ) : ∀ u : ℤ_[2] → ℤ_[2], (∀ x, c ∣ u x) →
    ∀ x, c ∣ (fwdDiff (1 : ℤ_[2]))^[n] u x := by
  induction n with
  | zero => intro u hu x; exact hu x
  | succ n ih =>
    intro u hu x
    rw [Function.iterate_succ_apply]
    exact ih _ (fun y => dvd_sub (hu (y + 1)) (hu y)) x

/-- Frobenius for finite differences: `Δ^{2^m} u ≡ u(· + 2^m) - u` modulo `2 · 2^a` whenever
`2^a` divides `u`. -/
theorem fwdDiff_iter_two_pow_congr (a m : ℕ) : ∀ u : ℤ_[2] → ℤ_[2],
    (∀ x, (2 : ℤ_[2]) ^ a ∣ u x) →
    ∀ x, (2 : ℤ_[2]) ^ (a + 1) ∣ (fwdDiff (1 : ℤ_[2]))^[2 ^ m] u x - (u (x + 2 ^ m) - u x) := by
  induction m with
  | zero =>
    intro u _ x
    simp [fwdDiff]
  | succ m ih =>
    intro u hu x
    have hv_div : ∀ x, (2 : ℤ_[2]) ^ a ∣ (fwdDiff (1 : ℤ_[2]))^[2 ^ m] u x :=
      dvd_fwdDiff_iter _ _ u hu
    have e : (fwdDiff (1 : ℤ_[2]))^[2 ^ (m + 1)] u x
        = (fwdDiff (1 : ℤ_[2]))^[2 ^ m] ((fwdDiff (1 : ℤ_[2]))^[2 ^ m] u) x := by
      rw [pow_succ, mul_two, Function.iterate_add_apply]
    have h1 := ih _ hv_div x
    have h2 := ih u hu (x + 2 ^ m)
    have h3 := ih u hu x
    obtain ⟨c1, hc1⟩ := hu (x + 2 ^ m)
    obtain ⟨c2, hc2⟩ := hu x
    have h4 : (2 : ℤ_[2]) ^ (a + 1) ∣ 2 * (u x - u (x + 2 ^ m)) :=
      ⟨c2 - c1, by rw [hc1, hc2, pow_succ]; ring⟩
    have h5 := dvd_add (dvd_sub (dvd_add h1 h2) h3) h4
    rw [e, show x + (2 : ℤ_[2]) ^ (m + 1) = x + 2 ^ m + 2 ^ m by ring]
    convert h5 using 1
    ring

/-- If `f(x + 2^j) ≡ f(x)` modulo `2^j` for all `j ≤ m`, then `2^m` divides `Δ^{2^m} f`. -/
theorem two_pow_dvd_fwdDiff_iter_two_pow (m : ℕ) : ∀ f : ℤ_[2] → ℤ_[2],
    (∀ j ≤ m, ∀ x, (2 : ℤ_[2]) ^ j ∣ f (x + 2 ^ j) - f x) →
    ∀ x, (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[2 ^ m] f x := by
  induction m with
  | zero => intro f _ x; simp
  | succ m ih =>
    intro f hf x
    have hg_div : ∀ x, (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[2 ^ m] f x :=
      ih f fun j hj => hf j (Nat.le_succ_of_le hj)
    have e : (fwdDiff (1 : ℤ_[2]))^[2 ^ (m + 1)] f x
        = (fwdDiff (1 : ℤ_[2]))^[2 ^ m] ((fwdDiff (1 : ℤ_[2]))^[2 ^ m] f) x := by
      rw [pow_succ, mul_two, Function.iterate_add_apply]
    have hf₁ : ∀ x, (2 : ℤ_[2]) ^ m ∣ f (x + 2 ^ m) - f x := hf m (Nat.le_succ m)
    have h1 := fwdDiff_iter_two_pow_congr m m _ hg_div x
    have h2 := fwdDiff_iter_two_pow_congr m m (fun x => f (x + 2 ^ m) - f x) hf₁ x
    rw [fwdDiff_iter_shift_sub] at h2
    have h3 := hf (m + 1) le_rfl x
    obtain ⟨c, hc⟩ := hf₁ x
    have h4 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * (f (x + 2 ^ m) - f x) :=
      ⟨c, by rw [hc, pow_succ]; ring⟩
    have h5 := dvd_sub (dvd_add (dvd_add h1 h2) h3) h4
    rw [e]
    convert h5 using 1
    rw [show x + (2 : ℤ_[2]) ^ (m + 1) = x + 2 ^ m + 2 ^ m by ring]
    ring

/-- **Mahler decay of `1`-Lipschitz functions on `ℤ_[2]`**: `2^m ∣ (Δ^k f)(x)` whenever
`2^m ≤ k`, i.e. `v₂(a_k) ≥ ⌊log₂ k⌋` for the Mahler coefficients `a_k = (Δ^k f)(0)`. -/
theorem two_pow_dvd_fwdDiff_iter_of_lipschitz {f : ℤ_[2] → ℤ_[2]}
    (hf : ∀ (n : ℕ) (x y : ℤ_[2]), (2 : ℤ_[2]) ^ n ∣ x - y → (2 : ℤ_[2]) ^ n ∣ f x - f y)
    {m k : ℕ} (hk : 2 ^ m ≤ k) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[k] f x := by
  have h1 : ∀ x, (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[2 ^ m] f x :=
    two_pow_dvd_fwdDiff_iter_two_pow m f fun j _ x => hf j _ _ ⟨1, by ring⟩
  rw [show k = (k - 2 ^ m) + 2 ^ m by omega, Function.iterate_add_apply]
  exact dvd_fwdDiff_iter _ _ _ h1 x

/-- Mahler coefficients of `Φ_d`: `v₂(a_k(Φ_d)) ≥ ⌊log₂ k⌋`. -/
theorem two_pow_dvd_mahler_Phi {d : ℤ_[2]} (hd : bit d = 1) {m k : ℕ} (hk : 2 ^ m ≤ k) :
    (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[k] (Phi d) 0 :=
  two_pow_dvd_fwdDiff_iter_of_lipschitz
    (fun n x y h => (two_pow_dvd_Phi_sub_iff hd n x y).mpr h) hk 0

/-- Mahler coefficients of `Φ_d⁻¹`: `v₂(a_k(Ψ_d)) ≥ ⌊log₂ k⌋`. -/
theorem two_pow_dvd_mahler_Psi {d : ℤ_[2]} (hd : bit d = 1) {m k : ℕ} (hk : 2 ^ m ≤ k) :
    (2 : ℤ_[2]) ^ m ∣ (fwdDiff (1 : ℤ_[2]))^[k] (Psi d) 0 :=
  two_pow_dvd_fwdDiff_iter_of_lipschitz
    (fun n x y h => by
      have := two_pow_dvd_Phi_sub_iff hd n (Psi d x) (Psi d y)
      rw [Phi_Psi hd, Phi_Psi hd] at this
      exact this.mp h) hk 0

/-- `Φ_d` as a continuous map. -/
noncomputable def PhiC {d : ℤ_[2]} (hd : bit d = 1) : C(ℤ_[2], ℤ_[2]) :=
  ⟨Phi d, (isometry_Phi hd).continuous⟩

/-- **Mahler expansion of `Φ_d`**: `Φ_d = Σ_k a_k · binom(x, k)` with `a_k = (Δ^k Φ_d)(0)`,
convergent in `C(ℤ_[2], ℤ_[2])`. -/
theorem hasSum_mahler_Phi {d : ℤ_[2]} (hd : bit d = 1) :
    HasSum (fun k => mahlerTerm ((fwdDiff (1 : ℤ_[2]))^[k] (Phi d) 0) k) (PhiC hd) :=
  PadicInt.hasSum_mahler (PhiC hd)

/-! ## The transfer operator -/

section Transfer

variable {K : Type*} [Field K] [CharZero K]

/-- The Perron–Frobenius transfer operator of `T_d` for Haar measure on `ℤ_[2]`: the average of
`f` over the two preimages `2x` and `(2x - d)/3` of `x`. -/
noncomputable def transfer (d : ℤ_[2]) (f : ℤ_[2] → K) (x : ℤ_[2]) : K :=
  (f (2 * x) + f ((2 * x - d) * inv3)) / 2

/-- The transfer operator of the one-sided Bernoulli shift on `ℤ_[2]`. -/
noncomputable def bernoulli (g : ℤ_[2] → K) (y : ℤ_[2]) : K :=
  (g (2 * y) + g (1 + 2 * y)) / 2

end Transfer

theorem T_two_mul (d x : ℤ_[2]) : T d (2 * x) = x :=
  mul_left_cancel₀ two_ne_zero (T_of_bit_zero (bit_two_mul x))

theorem bit_branch {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : bit ((2 * x - d) * inv3) = 1 := by
  have hd' := bit_add_two_mul_shift d
  rw [hd] at hd'
  push_cast at hd'
  have e : (2 * x - d) * inv3 = 1 + 2 * (x - (2 * x - d) * inv3 - shift d - 1) := by
    linear_combination hd' + (2 * x - d) * three_mul_inv3
  rw [e]
  exact bit_one_add_two_mul _

theorem T_branch {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) : T d ((2 * x - d) * inv3) = x := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ_[2]))
  rw [T_of_bit_one hd (bit_branch hd x)]
  linear_combination (2 * x - d) * three_mul_inv3

/-- `T_d` is exactly two-to-one on `ℤ_[2]`, with inverse branches `2x` and `(2x - d)/3`.  The
integer condition "`x ≡ 2 mod 3`" has no `2`-adic meaning. -/
theorem T_eq_iff {d : ℤ_[2]} (hd : bit d = 1) (z x : ℤ_[2]) :
    T d z = x ↔ z = 2 * x ∨ z = (2 * x - d) * inv3 := by
  constructor
  · intro h
    rcases bit_eq_zero_or_one z with hb | hb
    · left
      rw [← h, T_of_bit_zero hb]
    · right
      have h2 := T_of_bit_one hd hb
      rw [h] at h2
      linear_combination (-z) * three_mul_inv3 - inv3 * h2
  · rintro (rfl | rfl)
    · exact T_two_mul d x
    · exact T_branch hd x

theorem Phi_two_mul (d x : ℤ_[2]) : Phi d (2 * x) = 2 * Phi d x := by
  rw [Phi_eq, bit_two_mul, T_two_mul]
  simp

theorem Phi_branch {d : ℤ_[2]} (hd : bit d = 1) (x : ℤ_[2]) :
    Phi d ((2 * x - d) * inv3) = 1 + 2 * Phi d x := by
  rw [Phi_eq, bit_branch hd, T_branch hd]
  simp

section Transfer

variable {K : Type*} [Field K] [CharZero K]

/-- `L_d ∘ (Koopman of T_d) = id`. -/
theorem transfer_comp_T {d : ℤ_[2]} (hd : bit d = 1) (f : ℤ_[2] → K) :
    transfer d (f ∘ T d) = f := by
  funext x
  simp only [transfer, Function.comp_apply, T_two_mul, T_branch hd]
  ring

omit [CharZero K] in
/-- **All transfer operators `L_d` are the Bernoulli transfer operator in the coordinate
`Φ_d`.**  No spectral property of `L_d` on a `Φ_d`-invariant function space depends on `d`. -/
theorem transfer_conj {d : ℤ_[2]} (hd : bit d = 1) (g : ℤ_[2] → K) :
    transfer d (g ∘ Phi d) = bernoulli g ∘ Phi d := by
  funext x
  simp only [transfer, bernoulli, Function.comp_apply, Phi_two_mul, Phi_branch hd]

omit [CharZero K] in
/-- Dilation `x ↦ e x` intertwines `L_d` and `L_{ed}`. -/
theorem transfer_dilation (e d : ℤ_[2]) (f : ℤ_[2] → K) (x : ℤ_[2]) :
    transfer (e * d) f (e * x) = transfer d (fun u => f (e * u)) x := by
  simp only [transfer]
  rw [show 2 * (e * x) = e * (2 * x) by ring,
    show (e * (2 * x) - e * d) * inv3 = e * ((2 * x - d) * inv3) by ring]

/-- Constants are fixed by `L_d` (Haar measure is `T_d`-invariant). -/
theorem transfer_const (d : ℤ_[2]) (c : K) : transfer d (fun _ => c) = fun _ => c := by
  funext x
  simp only [transfer]
  ring

end Transfer

/-- The degree-one eigenfunction: `L_d (2x - d) = (4/3)(2x - d)`.  In general `L_d` preserves
polynomials of degree `≤ k` with eigenvalues `2^{k-1}(1 + 3^{-k})`, independent of `d`. -/
theorem transfer_linear_eigen (d x : ℤ_[2]) :
    transfer d (fun u : ℤ_[2] => 2 * (u : ℚ_[2]) - (d : ℚ_[2])) x
      = 4 / 3 * (2 * (x : ℚ_[2]) - (d : ℚ_[2])) := by
  have c2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
    have := PadicInt.coe_natCast (p := 2) 2
    simpa using this
  have c3 : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by
    have := PadicInt.coe_natCast (p := 2) 3
    simpa using this
  have h3 : (3 : ℚ_[2]) * (inv3 : ℚ_[2]) = 1 := by
    have := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) three_mul_inv3
    simpa [c3] using this
  have h3' : (inv3 : ℚ_[2]) = 1 / 3 := by
    field_simp
    linear_combination h3
  simp only [transfer]
  push_cast
  rw [h3', c2]
  ring

/-! ## Periodic points are rational, and `Φ_d⁻¹` maps them to rationals -/

/-- The `σ`-periodic points of period `S` are exactly the rationals `-w/(2^S - 1)`,
`0 ≤ w < 2^S`. -/
theorem periodic_iff (S : ℕ) (r : ℤ_[2]) :
    shift^[S] r = r ↔ ∃ w : ℕ, w < 2 ^ S ∧ ((2 : ℤ_[2]) ^ S - 1) * r = -(w : ℤ_[2]) := by
  constructor
  · intro h
    exact ⟨pref r S, pref_lt r S, by linear_combination -(eq_of_periodic h)⟩
  · rintro ⟨w, hw, h⟩
    exact periodic_of_eq hw (by linear_combination -h)

/-- `Φ_d⁻¹` maps eventually periodic (= rational) points to rationals.  The converse inclusion
`Φ_d(ℚ ∩ ℤ_2) ⊆ ℚ` is Lagarias's Periodicity Conjecture and is open. -/
theorem Psi_rational_of_eventually_periodic (d : ℤ_[2]) {r : ℤ_[2]} {t S : ℕ} (hS : 0 < S)
    (h : shift^[S] (shift^[t] r) = shift^[t] r) :
    ∃ a b : ℤ, b ≠ 0 ∧ (b : ℤ_[2]) * Psi d r = d * (a : ℤ_[2]) := by
  have hU := Psi_unroll d t (pref r t) (pref_lt r t) (shift^[t] r)
  rw [pref_add] at hU
  have hper := Psi_periodic d (pref_lt (shift^[t] r) S) (eq_of_periodic h)
  refine ⟨2 ^ t * (num S (pref (shift^[t] r) S) : ℤ)
      - (2 ^ S - 3 ^ popc S (pref (shift^[t] r) S)) * (num t (pref r t) : ℤ),
    3 ^ popc t (pref r t) * (2 ^ S - 3 ^ popc S (pref (shift^[t] r) S)), ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr (two_pow_ne_three_pow hS _))
  · push_cast
    linear_combination ((2 : ℤ_[2]) ^ S - 3 ^ popc S (pref (shift^[t] r) S)) * hU
      + (2 : ℤ_[2]) ^ t * hper

/-! ## Haar measure -/

section Haar

open MeasureTheory

/-- The residue class of `a` modulo `2^n`. -/
def cyl (a : ℤ_[2]) (n : ℕ) : Set ℤ_[2] := {y | (2 : ℤ_[2]) ^ n ∣ y - a}

theorem cyl_eq_closedBall (a : ℤ_[2]) (n : ℕ) :
    cyl a n = Metric.closedBall a ((2 : ℝ) ^ (-(n : ℤ))) := by
  ext y
  simp only [cyl, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, two_pow_dvd_iff_norm_le]

theorem isOpen_cyl (a : ℤ_[2]) (n : ℕ) : IsOpen (cyl a n) := by
  rw [cyl_eq_closedBall]
  exact IsUltrametricDist.isOpen_closedBall a (by positivity)

theorem isTopologicalBasis_cyl :
    TopologicalSpace.IsTopologicalBasis {s : Set ℤ_[2] | ∃ a n, s = cyl a n} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, n, rfl⟩
    exact isOpen_cyl a n
  · intro a u hau hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu a hau
    obtain ⟨n, hn⟩ := exists_two_zpow_lt hε
    refine ⟨cyl a n, ⟨a, n, rfl⟩, ?_, ?_⟩
    · simp [cyl]
    · rw [cyl_eq_closedBall]
      exact (Metric.closedBall_subset_ball hn).trans hball

theorem cyl_inter_of_le {a b c : ℤ_[2]} {n m : ℕ} (hnm : n ≤ m) (hca : c ∈ cyl a n)
    (hcb : c ∈ cyl b m) : cyl a n ∩ cyl b m = cyl c m := by
  ext y
  simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq] at hca hcb ⊢
  constructor
  · rintro ⟨-, hyb⟩
    simpa using dvd_sub hyb hcb
  · intro hyc
    exact ⟨by simpa using dvd_add ((pow_dvd_pow 2 hnm).trans hyc) hca,
      by simpa using dvd_add hyc hcb⟩

theorem isPiSystem_cyl : IsPiSystem {s : Set ℤ_[2] | ∃ a n, s = cyl a n} := by
  rintro _ ⟨a, n, rfl⟩ _ ⟨b, m, rfl⟩ ⟨c, hca, hcb⟩
  rcases le_total n m with hnm | hmn
  · exact ⟨c, m, cyl_inter_of_le hnm hca hcb⟩
  · exact ⟨c, n, by rw [Set.inter_comm]; exact cyl_inter_of_le hmn hcb hca⟩

/-- The Borel `σ`-algebra on `ℤ_[2]` (Mathlib provides no measurable structure there). -/
noncomputable local instance : MeasurableSpace ℤ_[2] := borel ℤ_[2]

local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- **`Φ_d` preserves Haar measure**: every finite translation-invariant Borel measure on
`ℤ_[2]` is `Φ_d`-invariant. -/
theorem measurePreserving_Phi {d : ℤ_[2]} (hd : bit d = 1) (μ : Measure ℤ_[2])
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] : MeasurePreserving (Phi d) μ μ := by
  have hmeas : Measurable (Phi d) := (isometry_Phi hd).continuous.measurable
  have hcyl : ∀ a n, MeasurableSet (cyl a n) := fun a n => (isOpen_cyl a n).measurableSet
  have htrans : ∀ a n, μ (cyl a n) = μ (cyl 0 n) := by
    intro a n
    have e : cyl a n = (fun y => -a + y) ⁻¹' cyl 0 n := by
      ext y
      simp [cyl, sub_eq_neg_add]
    rw [e, measure_preimage_add]
  refine ⟨hmeas, Eq.symm ?_⟩
  refine ext_of_generate_finite _ ?_ isPiSystem_cyl ?_ ?_
  · rw [← isTopologicalBasis_cyl.borel_eq_generateFrom]
    exact BorelSpace.measurable_eq
  · rintro _ ⟨a, n, rfl⟩
    have e : Phi d ⁻¹' cyl a n = cyl (Psi d a) n := by
      ext y
      simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq]
      have := two_pow_dvd_Phi_sub_iff hd n y (Psi d a)
      rwa [Phi_Psi hd] at this
    rw [Measure.map_apply hmeas (hcyl a n), e, htrans a, htrans (Psi d a)]
  · rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]

end Haar

/-! ## Pre-periodic rational points: the precise form of the cycle statement -/

/-- `Φ_1⁻¹(-4/3) = 4`.  So `-4/3 ∈ ℚ ∩ ℤ_2` is a rational point with `Φ_1⁻¹ ∈ ℕ_{>2}`: the
statement "every rational `r` with `Φ_1⁻¹(r) ∈ ℕ_{>0}` has `Φ_1⁻¹(r) ∈ {1, 2}`" is false as
written, because pre-periodic rationals correspond to integers that merely *reach* a cycle.  The
correct forms are `noNontrivialCycles_iff_periodic_points` (purely periodic `r`) and
`noNontrivialCycles_iff_rational_points` (all eventually periodic `r`, conclusion "reaches 1"). -/
theorem Psi_one_four {r : ℤ_[2]} (hr : 3 * r = -4) : Psi 1 r = 4 := by
  have h1 : (3 : ℤ_[2]) * (-inv3) = -1 := by linear_combination -three_mul_inv3
  have h3 : (3 : ℤ_[2]) ≠ 0 := by norm_num
  have e : r = 2 * (2 * (-inv3)) := mul_left_cancel₀ h3 (by linear_combination hr - 4 * h1)
  rw [e, Psi_two_mul, Psi_two_mul, (Psi_one_trivial h1).1]
  norm_num

/-- **Cycles and all rational points.**  The frozen map has no nontrivial cycle iff every
positive integer value of `Φ_1⁻¹` at an eventually periodic (= rational) `2`-adic point has an
orbit reaching `1`. -/
theorem noNontrivialCycles_iff_rational_points :
    NoNontrivialCycles ↔ ∀ (r : ℤ_[2]) (t S : ℕ), 0 < S →
      shift^[S] (shift^[t] r) = shift^[t] r →
      ∀ n : ℕ, 0 < n → Psi 1 r = n → ∃ k, T1^[k] n = 1 := by
  rw [noNontrivialCycles_iff_shortcut]
  constructor
  · intro h r t S hS hper n hn hΨ
    have hΦ : Phi 1 (n : ℤ_[2]) = r := by rw [← hΨ, Phi_Psi bit_one]
    rw [← hΦ, shift_iterate_Phi_natCast, shift_iterate_Phi_natCast] at hper
    have hc : T1^[S] (T1^[t] n) = T1^[t] n := Phi_natCast_injective hper
    rcases h (T1^[t] n) S (T1_iterate_pos hn t) hS hc with h1 | h2
    · exact ⟨t, h1⟩
    · exact ⟨t + 1, by rw [Function.iterate_succ_apply', h2, T1_two]⟩
  · intro h n S hn hS hc
    obtain ⟨k, hk⟩ := h (Phi 1 n) 0 S hS ((T1_periodic_iff S n).mp hc) n hn (Psi_Phi bit_one _)
    exact periodic_reaches_one hS hc hk

/-- When `2^S - 3^K = ±1` every period word gives an integer point: the Catalan coincidences
`2^2 - 3 = 1`, `3 - 2 = 1`, `3^2 - 2^3 = 1` account for the cycles `{1,2}`, `{-1}`,
`{-5,-7,-10}` with no divisibility condition at all. -/
theorem integer_point_of_unit_denominator {S w : ℕ} (hw : w < 2 ^ S) {r : ℤ_[2]}
    (hr : r = (w : ℤ_[2]) + 2 ^ S * r) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hD : (2 : ℤ) ^ S - 3 ^ popc S w = ε) : Psi 1 r = ((ε * num S w : ℤ) : ℤ_[2]) := by
  have h := Psi_periodic 1 hw hr
  have hD' := congrArg (Int.cast : ℤ → ℤ_[2]) hD
  push_cast at hD' ⊢
  rw [hD', one_mul] at h
  rcases hε with rfl | rfl
  · push_cast at h ⊢
    linear_combination h
  · push_cast at h ⊢
    linear_combination -h

end Collatz.Wave10.TwoAdic

/-! ## Axiom audit -/

#print axioms Collatz.Wave10.TwoAdic.bit_lt_two
#print axioms Collatz.Wave10.TwoAdic.bit_eq_zero_or_one
#print axioms Collatz.Wave10.TwoAdic.two_dvd_sub_bit
#print axioms Collatz.Wave10.TwoAdic.bit_add_two_mul_shift
#print axioms Collatz.Wave10.TwoAdic.bit_of_decomp
#print axioms Collatz.Wave10.TwoAdic.shift_of_decomp
#print axioms Collatz.Wave10.TwoAdic.bit_two_mul
#print axioms Collatz.Wave10.TwoAdic.shift_two_mul
#print axioms Collatz.Wave10.TwoAdic.bit_one_add_two_mul
#print axioms Collatz.Wave10.TwoAdic.shift_one_add_two_mul
#print axioms Collatz.Wave10.TwoAdic.bit_eq_zero_iff
#print axioms Collatz.Wave10.TwoAdic.two_dvd_intCast_iff
#print axioms Collatz.Wave10.TwoAdic.not_two_dvd_one
#print axioms Collatz.Wave10.TwoAdic.isUnit_of_bit_eq_one
#print axioms Collatz.Wave10.TwoAdic.bit_one
#print axioms Collatz.Wave10.TwoAdic.bit_three
#print axioms Collatz.Wave10.TwoAdic.bit_zero
#print axioms Collatz.Wave10.TwoAdic.shift_zero
#print axioms Collatz.Wave10.TwoAdic.isUnit_three
#print axioms Collatz.Wave10.TwoAdic.three_mul_inv3
#print axioms Collatz.Wave10.TwoAdic.intCast_decomp
#print axioms Collatz.Wave10.TwoAdic.bit_intCast
#print axioms Collatz.Wave10.TwoAdic.shift_intCast
#print axioms Collatz.Wave10.TwoAdic.bit_natCast
#print axioms Collatz.Wave10.TwoAdic.eq_zero_of_forall_two_pow_dvd
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_iff_norm_le
#print axioms Collatz.Wave10.TwoAdic.norm_eq_of_two_pow_dvd_iff
#print axioms Collatz.Wave10.TwoAdic.norm_two
#print axioms Collatz.Wave10.TwoAdic.summable_mul_two_pow
#print axioms Collatz.Wave10.TwoAdic.two_mul_T
#print axioms Collatz.Wave10.TwoAdic.T_of_bit_zero
#print axioms Collatz.Wave10.TwoAdic.T_of_bit_one
#print axioms Collatz.Wave10.TwoAdic.Phi_eq
#print axioms Collatz.Wave10.TwoAdic.bit_Phi
#print axioms Collatz.Wave10.TwoAdic.shift_Phi
#print axioms Collatz.Wave10.TwoAdic.Phi_T
#print axioms Collatz.Wave10.TwoAdic.shift_iterate_Phi
#print axioms Collatz.Wave10.TwoAdic.two_mul_T_sub
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_Phi_sub_iff
#print axioms Collatz.Wave10.TwoAdic.norm_Phi_sub
#print axioms Collatz.Wave10.TwoAdic.isometry_Phi
#print axioms Collatz.Wave10.TwoAdic.Phi_injective
#print axioms Collatz.Wave10.TwoAdic.ones_succ
#print axioms Collatz.Wave10.TwoAdic.Psi_eq
#print axioms Collatz.Wave10.TwoAdic.Psi_step
#print axioms Collatz.Wave10.TwoAdic.Psi_two_mul
#print axioms Collatz.Wave10.TwoAdic.Psi_one_add_two_mul
#print axioms Collatz.Wave10.TwoAdic.Psi_zero
#print axioms Collatz.Wave10.TwoAdic.bit_Psi
#print axioms Collatz.Wave10.TwoAdic.T_Psi
#print axioms Collatz.Wave10.TwoAdic.T_iterate_Psi
#print axioms Collatz.Wave10.TwoAdic.Phi_Psi
#print axioms Collatz.Wave10.TwoAdic.Psi_Phi
#print axioms Collatz.Wave10.TwoAdic.Phi_bijective
#print axioms Collatz.Wave10.TwoAdic.norm_Psi_sub
#print axioms Collatz.Wave10.TwoAdic.bit_mul_of_bit_one
#print axioms Collatz.Wave10.TwoAdic.bit_neg_one
#print axioms Collatz.Wave10.TwoAdic.T_mul
#print axioms Collatz.Wave10.TwoAdic.T_iterate_mul
#print axioms Collatz.Wave10.TwoAdic.Phi_mul
#print axioms Collatz.Wave10.TwoAdic.Phi_scaling
#print axioms Collatz.Wave10.TwoAdic.Psi_scaling
#print axioms Collatz.Wave10.TwoAdic.Psi_mul
#print axioms Collatz.Wave10.TwoAdic.T_neg
#print axioms Collatz.Wave10.TwoAdic.Phi_neg
#print axioms Collatz.Wave10.TwoAdic.pref_lt
#print axioms Collatz.Wave10.TwoAdic.pref_add
#print axioms Collatz.Wave10.TwoAdic.natCast_decomp
#print axioms Collatz.Wave10.TwoAdic.shift_iterate_unroll
#print axioms Collatz.Wave10.TwoAdic.Psi_unroll
#print axioms Collatz.Wave10.TwoAdic.Psi_natCast
#print axioms Collatz.Wave10.TwoAdic.Psi_periodic
#print axioms Collatz.Wave10.TwoAdic.Psi_affine
#print axioms Collatz.Wave10.TwoAdic.Psi_periodic_eq_natCast
#print axioms Collatz.Wave10.TwoAdic.periodic_of_eq
#print axioms Collatz.Wave10.TwoAdic.eq_of_periodic
#print axioms Collatz.Wave10.TwoAdic.exists_periodic
#print axioms Collatz.Wave10.TwoAdic.two_pow_ne_three_pow
#print axioms Collatz.Wave10.TwoAdic.num_pos
#print axioms Collatz.Wave10.TwoAdic.bit_intCast_of_odd
#print axioms Collatz.Wave10.TwoAdic.T_intCast
#print axioms Collatz.Wave10.TwoAdic.T_iterate_intCast
#print axioms Collatz.Wave10.TwoAdic.Tz_natCast
#print axioms Collatz.Wave10.TwoAdic.Tz_iterate_natCast
#print axioms Collatz.Wave10.TwoAdic.T_iterate_natCast
#print axioms Collatz.Wave10.TwoAdic.iter_succ'
#print axioms Collatz.Wave10.TwoAdic.iter_add
#print axioms Collatz.Wave10.TwoAdic.T1_eq_iter
#print axioms Collatz.Wave10.TwoAdic.T1_iterate_eq_iter
#print axioms Collatz.Wave10.TwoAdic.shortcut_of_iter
#print axioms Collatz.Wave10.TwoAdic.conjecture_iff_shortcut
#print axioms Collatz.Wave10.TwoAdic.shift_iterate_Phi_natCast
#print axioms Collatz.Wave10.TwoAdic.Phi_natCast_injective
#print axioms Collatz.Wave10.TwoAdic.T1_one
#print axioms Collatz.Wave10.TwoAdic.T1_two
#print axioms Collatz.Wave10.TwoAdic.conjecture_iff_shift_orbit
#print axioms Collatz.Wave10.TwoAdic.T_one_one
#print axioms Collatz.Wave10.TwoAdic.T_one_two
#print axioms Collatz.Wave10.TwoAdic.three_mul_Phi_one_one
#print axioms Collatz.Wave10.TwoAdic.three_mul_Phi_one_two
#print axioms Collatz.Wave10.TwoAdic.iter_shortcut_cases
#print axioms Collatz.Wave10.TwoAdic.T1_iterate_one
#print axioms Collatz.Wave10.TwoAdic.T1_iterate_four
#print axioms Collatz.Wave10.TwoAdic.noNontrivialCycles_iff_shortcut
#print axioms Collatz.Wave10.TwoAdic.T1_periodic_iff
#print axioms Collatz.Wave10.TwoAdic.noNontrivialCycles_iff_periodic_points
#print axioms Collatz.Wave10.TwoAdic.Tz_periodic_iff
#print axioms Collatz.Wave10.TwoAdic.Tz_periodic_iff_cycle_equation
#print axioms Collatz.Wave10.TwoAdic.T1_periodic_iff_cycle_equation
#print axioms Collatz.Wave10.TwoAdic.noNontrivialCycles_iff_cycle_equation
#print axioms Collatz.Wave10.TwoAdic.T1_pos
#print axioms Collatz.Wave10.TwoAdic.T1_iterate_pos
#print axioms Collatz.Wave10.TwoAdic.periodic_reaches_one
#print axioms Collatz.Wave10.TwoAdic.conjecture_iff_eventually_periodic_and_no_cycles
#print axioms Collatz.Wave10.TwoAdic.sign_dichotomy
#print axioms Collatz.Wave10.TwoAdic.positive_integer_point_rigidity
#print axioms Collatz.Wave10.TwoAdic.Psi_one_trivial
#print axioms Collatz.Wave10.TwoAdic.Psi_one_neg_one
#print axioms Collatz.Wave10.TwoAdic.Psi_one_neg_five
#print axioms Collatz.Wave10.TwoAdic.Psi_one_neg_seventeen
#print axioms Collatz.Wave10.TwoAdic.Psi_one_nineteen_fifths
#print axioms Collatz.Wave10.TwoAdic.Phi_image_ball
#print axioms Collatz.Wave10.TwoAdic.Psi_unique
#print axioms Collatz.Wave10.TwoAdic.Psi_second_difference
#print axioms Collatz.Wave10.TwoAdic.Psi_not_differentiable_aux
#print axioms Collatz.Wave10.TwoAdic.Psi_not_differentiable
#print axioms Collatz.Wave10.TwoAdic.exists_two_zpow_lt
#print axioms Collatz.Wave10.TwoAdic.Psi_nowhere_differentiable
#print axioms Collatz.Wave10.TwoAdic.Phi_nowhere_differentiable
#print axioms Collatz.Wave10.TwoAdic.fwdDiff_iter_shift_sub
#print axioms Collatz.Wave10.TwoAdic.dvd_fwdDiff_iter
#print axioms Collatz.Wave10.TwoAdic.fwdDiff_iter_two_pow_congr
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_fwdDiff_iter_two_pow
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_fwdDiff_iter_of_lipschitz
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_mahler_Phi
#print axioms Collatz.Wave10.TwoAdic.two_pow_dvd_mahler_Psi
#print axioms Collatz.Wave10.TwoAdic.hasSum_mahler_Phi
#print axioms Collatz.Wave10.TwoAdic.T_two_mul
#print axioms Collatz.Wave10.TwoAdic.bit_branch
#print axioms Collatz.Wave10.TwoAdic.T_branch
#print axioms Collatz.Wave10.TwoAdic.T_eq_iff
#print axioms Collatz.Wave10.TwoAdic.Phi_two_mul
#print axioms Collatz.Wave10.TwoAdic.Phi_branch
#print axioms Collatz.Wave10.TwoAdic.transfer_comp_T
#print axioms Collatz.Wave10.TwoAdic.transfer_conj
#print axioms Collatz.Wave10.TwoAdic.transfer_dilation
#print axioms Collatz.Wave10.TwoAdic.transfer_const
#print axioms Collatz.Wave10.TwoAdic.transfer_linear_eigen
#print axioms Collatz.Wave10.TwoAdic.periodic_iff
#print axioms Collatz.Wave10.TwoAdic.Psi_rational_of_eventually_periodic
#print axioms Collatz.Wave10.TwoAdic.cyl_eq_closedBall
#print axioms Collatz.Wave10.TwoAdic.isOpen_cyl
#print axioms Collatz.Wave10.TwoAdic.isTopologicalBasis_cyl
#print axioms Collatz.Wave10.TwoAdic.cyl_inter_of_le
#print axioms Collatz.Wave10.TwoAdic.isPiSystem_cyl
#print axioms Collatz.Wave10.TwoAdic.measurePreserving_Phi
#print axioms Collatz.Wave10.TwoAdic.Psi_one_four
#print axioms Collatz.Wave10.TwoAdic.noNontrivialCycles_iff_rational_points
#print axioms Collatz.Wave10.TwoAdic.integer_point_of_unit_denominator
#print axioms Collatz.Wave10.TwoAdic.PhiIsometryEquiv
#print axioms Collatz.Wave10.TwoAdic.PhiHomeomorph
#print axioms Collatz.Wave10.TwoAdic.PhiC
