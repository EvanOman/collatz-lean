import Collatz.Wave10.Wave10RedTeam
import Collatz.Wave10.IrreducibilityAndShellDecay
import Collatz.Wave7.TaoFullTheorem13

/-! # Wave 12B. Tao's Theorem 1.3 for `3n-1`, the closed seal, and thin classes of both signs

The public endpoints are in `Collatz.Wave12.SignSensitive`.

* `tao_theorem_1_3_minus` is Tao's Theorem 1.3 for the ordinary `3n-1` map on the positive
  integers, in the repository's `TaoAlmostBounded` shape; `tao_negative_half_line` is the
  same theorem for the frozen integer map on the negative half-line.
* `four_property_route_sealed` discharges the first branch of Wave 10D's
  `seal_or_sign_sensitive_tao`, and `no_sign_sensitive_tao_gap` refutes its second branch.
* `minus_basin_class_growth` gives every basin of `3n-1` the exponent `21/25` inside every
  residue class; `thin_class_route_needs_sign` records that a thin class is equivalent to
  the conjecture for the frozen map and impossible for `3n-1`.

The namespace `TaoMinus` replays, for the Syracuse map `N ↦ (3N-1)/2^{ν₂(3N-1)}`, exactly
those declarations of the Wave 7B replay whose statements or proofs depend on the sign of the
offset. Every sign-independent declaration is used from `TaoCollatz` unchanged. There is no
black-box transfer from the frozen map: the two theorems concern disjoint half-lines of one
integer map. What transfers verbatim is Proposition 1.14 (`osc_syracZ_reflect`), because the
ternary offset law of `3n-1` is the reflection of Tao's law. -/

/-
The `TaoMinus` sections below are a sign-reflected adaptation of the corresponding sections of
`Collatz/Wave7/TaoFullTheorem13.lean`, which themselves adapt the indicated modules of
gotrevor/tao-collatz, commit 907302e6dcf796ad64261d668b18b12fecdd7096.

Copyright (c) 2026 Trevor Morris. All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file
except in compliance with the License. You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

The full license text accompanies the upstream replay in
`Collatz/Wave7/TaoFullTheorem13.lean`. Changes made here: the odd update `3N+1` is replaced by
`3N-1`; the affine identity, the dyadic residue of a valuation tuple, the ternary offset law
and the reconstructed start `N*` change sign accordingly; one-sided orbit brackets and the
estimates that consume them are re-proved.

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied.
-/

/-! ## Sign-reflected replay of TaoCollatz.Basic.Collatz -/
section
set_option autoImplicit false

namespace TaoMinus
open TaoCollatz

/-- The `3n-1` map: `3N-1` on odds, `N/2` on evens. -/
def col (N : ℕ) : ℕ := if N % 2 = 1 then 3 * N - 1 else N / 2

/-- The least value attained by the `3n-1` orbit of `N`. -/
noncomputable def colMin (N : ℕ) : ℕ := sInf (Set.range fun k => col^[k] N)

/-- The `3n-1` Syracuse map: odd part of `3N-1`. -/
def syr (N : ℕ) : ℕ := oddPart (3 * N - 1)

/-- The least value attained by the `3n-1` Syracuse orbit of `N`. -/
noncomputable def syrMin (N : ℕ) : ℕ := sInf (Set.range fun k => syr^[k] N)

/-- The Syracuse map lands on odd numbers. -/
theorem syr_odd {N : ℕ} (hN : N % 2 = 1) : syr N % 2 = 1 :=
  oddPart_odd (by omega)

/-- Every Syracuse iterate of an odd natural number is odd. -/
theorem syr_iterate_odd (N n : ℕ) (hN : N % 2 = 1) : syr^[n] N % 2 = 1 := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact syr_odd ih

/-- Unconditional single-step identity, with truncated subtraction. -/
theorem two_pow_val_mul_syr' (M : ℕ) :
    2 ^ padicValNat 2 (3 * M - 1) * syr M = 3 * M - 1 :=
  two_pow_mul_oddPart (3 * M - 1)

/-- `col` preserves positivity. -/
theorem col_pos {N : ℕ} (hN : 0 < N) : 0 < col N := by
  unfold col; split_ifs with h <;> omega

/-- Every iterate of a positive start is positive. -/
theorem col_iterate_pos {N : ℕ} (hN : 0 < N) : ∀ k, 0 < col^[k] N := by
  intro k; induction k with
  | zero => simpa using hN
  | succ k ih => rw [Function.iterate_succ_apply']; exact col_pos ih

/-- `col` halves down to the odd part in exactly `padicValNat 2 a` steps. -/
theorem col_iterate_oddPart : ∀ a : ℕ, 0 < a → col^[padicValNat 2 a] a = oddPart a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases hodd : a % 2 = 1
    · rw [padicValNat_two_of_odd hodd, Function.iterate_zero_apply, oddPart_of_odd hodd]
    · have ha2 : 0 < a / 2 := by omega
      have hlt : a / 2 < a := Nat.div_lt_self ha (by norm_num)
      have hxeq : 2 * (a / 2) = a := by omega
      have hval : padicValNat 2 a = padicValNat 2 (a / 2) + 1 := by
        conv_lhs => rw [← hxeq]
        rw [padicValNat_two_two_mul ha2]
      have hcol : col a = a / 2 := by unfold col; rw [ite_eq_right hodd]
      have hop : oddPart (a / 2) = oddPart a := by
        conv_rhs => rw [← hxeq]
        rw [oddPart_two_mul ha2]
      rw [hval, Function.iterate_succ_apply, hcol, ih (a / 2) hlt ha2, hop]

/-- Every Syracuse iterate of `oddPart N` is an ordinary iterate of `N`. -/
theorem col_reaches_syr {N : ℕ} (hN : 0 < N) :
    ∀ j, ∃ k, col^[k] N = syr^[j] (oddPart N) := by
  intro j
  induction j with
  | zero => exact ⟨padicValNat 2 N, by rw [col_iterate_oddPart N hN, Function.iterate_zero_apply]⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    set M := syr^[j] (oddPart N) with hM
    have hModd : M % 2 = 1 := syr_iterate_odd (oddPart N) j (oddPart_odd hN)
    refine ⟨padicValNat 2 (3 * M - 1) + 1 + k, ?_⟩
    calc col^[padicValNat 2 (3 * M - 1) + 1 + k] N
        = oddPart (3 * M - 1) := by
          rw [Function.iterate_add_apply, hk, Function.iterate_succ_apply,
            show col M = 3 * M - 1 from by unfold col; rw [ite_eq_left hModd],
            col_iterate_oddPart (3 * M - 1) (by omega)]
      _ = syr M := rfl
      _ = syr^[j + 1] (oddPart N) := by
          rw [hM]; exact (Function.iterate_succ_apply' syr j (oddPart N)).symm

/-- The odd part of every ordinary iterate of `N` is a Syracuse iterate of `oddPart N`. -/
theorem oddPart_col_iterate {N : ℕ} (hN : 0 < N) :
    ∀ k, ∃ j, oddPart (col^[k] N) = syr^[j] (oddPart N) := by
  intro k
  induction k with
  | zero => exact ⟨0, by rw [Function.iterate_zero_apply, Function.iterate_zero_apply]⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    set x := col^[k] N with hx
    have hxpos : 0 < x := by rw [hx]; exact col_iterate_pos hN k
    rw [Function.iterate_succ_apply']
    by_cases hodd : x % 2 = 1
    · refine ⟨j + 1, ?_⟩
      have hox : oddPart x = x := oddPart_of_odd hodd
      calc oddPart (col x) = oddPart (3 * x - 1) := by
              rw [show col x = 3 * x - 1 from by unfold col; rw [ite_eq_left hodd]]
        _ = syr x := rfl
        _ = syr (oddPart x) := by rw [hox]
        _ = syr^[j + 1] (oddPart N) := by
            rw [hj]; exact (Function.iterate_succ_apply' syr j (oddPart N)).symm
    · refine ⟨j, ?_⟩
      have hx2 : 0 < x / 2 := by omega
      have hxeq : 2 * (x / 2) = x := by omega
      have hop : oddPart (x / 2) = oddPart x := by
        conv_rhs => rw [← hxeq, oddPart_two_mul hx2]
      rw [show col x = x / 2 from by unfold col; rw [ite_eq_right hodd], hop, hj]

/-- The orbit minimum equals the Syracuse minimum of the odd part. -/
theorem colMin_eq_syrMin_oddPart {N : ℕ} (hN : 0 < N) :
    colMin N = syrMin (oddPart N) := by
  apply le_antisymm
  · have hne : (Set.range fun j => syr^[j] (oddPart N)).Nonempty := ⟨oddPart N, 0, rfl⟩
    obtain ⟨j, hj⟩ := Nat.sInf_mem hne
    obtain ⟨k, hk⟩ := col_reaches_syr hN j
    have hmem : syrMin (oddPart N) ∈ Set.range fun k => col^[k] N := by
      refine ⟨k, ?_⟩
      show col^[k] N = syrMin (oddPart N)
      rw [hk]; exact hj
    exact Nat.sInf_le hmem
  · have hne : (Set.range fun k => col^[k] N).Nonempty := ⟨N, 0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem hne
    obtain ⟨j, hj⟩ := oddPart_col_iterate hN k
    have h1 : syr^[j] (oddPart N) ≤ col^[k] N := by
      rw [← hj]; unfold oddPart; exact Nat.div_le_self _ _
    calc syrMin (oddPart N) ≤ syr^[j] (oddPart N) := Nat.sInf_le ⟨j, rfl⟩
      _ ≤ col^[k] N := h1
      _ = colMin N := hk

end TaoMinus

end

/-! ## Sign-reflected replay of TaoCollatz.Basic.Valuation -/
section
set_option autoImplicit false

namespace TaoMinus
open TaoCollatz

open Finset

/-- The valuation vector of the `3n-1` Syracuse orbit: `aᵢ = ν₂(3·syr^[i](N) - 1)`. -/
def valVec (N n : ℕ) : Fin n → ℕ := fun i => padicValNat 2 (3 * syr^[(i : ℕ)] N - 1)

/-- Prefix sum of the valuations along the `3n-1` Syracuse orbit. -/
def valSum (N n : ℕ) : ℕ := ∑ i ∈ Finset.range n, padicValNat 2 (3 * syr^[i] N - 1)

@[simp] theorem valSum_zero (N : ℕ) : valSum N 0 = 0 := by simp [valSum]

theorem valSum_succ (N n : ℕ) :
    valSum N (n + 1) = valSum N n + padicValNat 2 (3 * syr^[n] N - 1) := by
  unfold valSum; rw [Finset.sum_range_succ]

theorem pre_valVec {N n m : ℕ} (hmn : m ≤ n) : pre (valVec N n) m = valSum N m := by
  unfold pre valSum valVec
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dite_eq_left (lt_of_lt_of_le hi hmn)]

theorem fnat_valVec (N n : ℕ) :
    fnat n (valVec N n) = ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m := by
  unfold fnat
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [pre_valVec (le_of_lt hm)]

theorem fnatSum_succ (N n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), 3 ^ (n + 1 - 1 - m) * 2 ^ valSum N m)
      = 3 * (∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m) + 2 ^ valSum N n := by
  rw [Finset.sum_range_succ]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  have h1 : n + 1 - 1 - m = n - m := by omega
  have h2 : n - m = (n - 1 - m) + 1 := by omega
  rw [h1, h2, pow_succ]; ring

/-- Core induction for the affine identity of the `3n-1` Syracuse orbit: the offset is
subtracted, so it appears on the left. -/
theorem key_aux (N n : ℕ) (hN : N % 2 = 1) :
    2 ^ valSum N n * syr^[n] N + ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m
      = 3 ^ n * N := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hodd := syr_iterate_odd N n hN
      have hstep : 2 ^ padicValNat 2 (3 * syr^[n] N - 1) * syr (syr^[n] N)
          = 3 * syr^[n] N - 1 := two_pow_val_mul_syr' (syr^[n] N)
      have h1 : 3 * syr^[n] N - 1 + 1 = 3 * syr^[n] N := by omega
      have h2 : 2 ^ valSum N n * (3 * syr^[n] N - 1) + 2 ^ valSum N n
          = 3 * (2 ^ valSum N n * syr^[n] N) := by
        calc 2 ^ valSum N n * (3 * syr^[n] N - 1) + 2 ^ valSum N n
            = 2 ^ valSum N n * (3 * syr^[n] N - 1 + 1) := by ring
          _ = 3 * (2 ^ valSum N n * syr^[n] N) := by rw [h1]; ring
      rw [valSum_succ, pow_add, Function.iterate_succ_apply', mul_assoc, hstep, fnatSum_succ,
        pow_succ]
      calc 2 ^ valSum N n * (3 * syr^[n] N - 1)
            + (3 * ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m + 2 ^ valSum N n)
          = (2 ^ valSum N n * (3 * syr^[n] N - 1) + 2 ^ valSum N n)
            + 3 * ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m := by ring
        _ = 3 * (2 ^ valSum N n * syr^[n] N
            + ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m) := by rw [h2]; ring
        _ = 3 ^ n * 3 * N := by rw [ih]; ring

/-- **The affine identity for `3n-1`.** For odd `N`:
`2 ^ |a| · syr^[n] N + Fnat n a = 3 ^ n · N`, where `a = valVec N n`. -/
theorem syr_iterate_key (N n : ℕ) (hN : N % 2 = 1) :
    2 ^ pre (valVec N n) n * syr^[n] N + fnat n (valVec N n) = 3 ^ n * N := by
  rw [pre_valVec (le_refl n), fnat_valVec]
  exact key_aux N n hN

theorem valSum_mono (N : ℕ) {m n : ℕ} (h : m ≤ n) : valSum N m ≤ valSum N n := by
  unfold valSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => Nat.zero_le _)

theorem fnat_valVec_le (N n : ℕ) : fnat n (valVec N n) ≤ 2 ^ valSum N n * 3 ^ n := by
  rw [fnat_valVec]
  calc (∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m)
      ≤ ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N n := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_range] at hm
        gcongr
        exact valSum_mono N hm.le
    _ = 2 ^ valSum N n * ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 2 ^ valSum N n * 3 ^ n := by
        exact Nat.mul_le_mul_left _ (sum_three_pow_reflect_le n)

/-- For `3n-1` the Syracuse iterate never exceeds the pure scaling `3ⁿN/2^{|a|}`. -/
theorem syr_iterate_le (N n : ℕ) (hN : N % 2 = 1) :
    2 ^ valSum N n * syr^[n] N ≤ 3 ^ n * N :=
  Nat.le.intro (key_aux N n hN)

theorem syr_descent_bound (N n : ℕ) (hN : N % 2 = 1) :
    2 ^ valSum N n * syr^[n] N ≤ 3 ^ n * N + 2 ^ valSum N n * 3 ^ n :=
  (syr_iterate_le N n hN).trans (Nat.le_add_right _ _)

private def initVec {n : ℕ} (a : Fin (n + 1) → ℕ) : Fin n → ℕ :=
  fun i => a i.castSucc

private theorem pre_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) (m : ℕ) (hm : m ≤ n) :
    pre a m = pre (initVec a) m := by
  unfold pre initVec
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hin : i < n := lt_of_lt_of_le hi hm
  rw [dite_eq_left (lt_trans hin (Nat.lt_succ_self n)), dite_eq_left hin]
  congr

private theorem pre_succ_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) :
    pre a (n + 1) = pre (initVec a) n + a (Fin.last n) := by
  unfold pre
  rw [Finset.sum_range_succ]
  have hn : n < n + 1 := Nat.lt_succ_self n
  rw [dite_eq_left hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dite_eq_left (lt_trans hi hn), dite_eq_left hi]
  rfl

private theorem fnat_succ_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) :
    fnat (n + 1) a = 3 * fnat n (initVec a) + 2 ^ pre (initVec a) n := by
  unfold fnat
  rw [Finset.sum_range_succ]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, one_mul, pre_initVec a n (le_refl n), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [pre_initVec a m (le_of_lt hm)]
  have h1 : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
  rw [h1, pow_succ]
  ring

private theorem padicValNat_two_eq_of_mul_odd {x k q : ℕ} (h : 2 ^ k * q = x)
    (hq : q % 2 = 1) : padicValNat 2 x = k := by
  have hx : x ≠ 0 := by
    intro hx0
    have hq0 : q ≠ 0 := by omega
    exact (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) hq0) (h.trans hx0)
  rw [Nat.padicValNat_def]
  apply le_antisymm
  · by_contra hn
    have hk : k + 1 ≤ multiplicity 2 x := by omega
    have hd := (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := k + 1) (n := x)
      (by omega) hx).2 hk
    obtain ⟨c, hc⟩ := hd
    have heq : 2 ^ k * q = 2 ^ (k + 1) * c := h.trans hc
    have hc' : 2 * c = q := by
      have hp : 0 < 2 ^ k := by positivity
      simp only [pow_succ] at heq
      nlinarith
    omega
  · exact (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := k) (n := x)
      (by omega) hx).1 ⟨q, h.symm⟩

private theorem valVec_of_dvd (n : ℕ) : ∀ (N : ℕ), N % 2 = 1 →
    ∀ (a : Fin n → ℕ), (∀ i, 1 ≤ a i) →
      ((2 : ℤ) ^ (pre a n + 1)) ∣ ((3 : ℤ) ^ n * N - fnat n a - 2 ^ pre a n) →
      a = valVec N n := by
  induction n with
  | zero =>
      intro N hN a ha h
      funext i
      exact i.elim0
  | succ n ih =>
      intro N hN a ha h
      obtain ⟨c, hc⟩ := h
      rw [pre_succ_initVec, fnat_succ_initVec] at hc
      push_cast at hc
      have hx1 : 1 ≤ a (Fin.last n) := ha (Fin.last n)
      obtain ⟨x', hx'⟩ : ∃ x', a (Fin.last n) = x' + 1 := ⟨a (Fin.last n) - 1, by omega⟩
      have hbdvd : (2 : ℤ) ^ (pre (initVec a) n + 1) ∣
          ((3 : ℤ) ^ n * N - fnat n (initVec a) - 2 ^ pre (initVec a) n) := by
        have h3 : (2 : ℤ) ^ (pre (initVec a) n + 1) ∣
            3 * ((3 : ℤ) ^ n * N - fnat n (initVec a) - 2 ^ pre (initVec a) n) := by
          refine ⟨2 ^ (x' + 1) * c - 1 + 2 ^ x', ?_⟩
          rw [hx'] at hc
          linear_combination hc
        have hcop : IsCoprime ((2 : ℤ) ^ (pre (initVec a) n + 1)) 3 :=
          IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        exact hcop.dvd_of_dvd_mul_left h3
      have hbeq : initVec a = valVec N n := ih N hN (initVec a) (fun i => ha i.castSucc) hbdvd
      have hkey := syr_iterate_key N n hN
      rw [← hbeq] at hkey
      have hModd : syr^[n] N % 2 = 1 := syr_iterate_odd N n hN
      have hkeyZ : (2 : ℤ) ^ pre (initVec a) n * (syr^[n] N : ℤ) + (fnat n (initVec a) : ℤ)
          = 3 ^ n * (N : ℤ) := by exact_mod_cast hkey
      have hc2 : (3 : ℤ) * (syr^[n] N : ℤ) - 1 - 2 ^ a (Fin.last n)
          = 2 ^ (a (Fin.last n) + 1) * c := by
        have h2S : (2 : ℤ) ^ pre (initVec a) n ≠ 0 := by positivity
        apply mul_left_cancel₀ h2S
        linear_combination hc + 3 * hkeyZ
      have hMpos : (1 : ℤ) ≤ (syr^[n] N : ℤ) := by
        exact_mod_cast (show 1 ≤ syr^[n] N by omega)
      have h2x : (0 : ℤ) < 2 ^ a (Fin.last n) := by positivity
      have hfac : (3 : ℤ) * (syr^[n] N : ℤ) - 1 = 2 ^ a (Fin.last n) * (2 * c + 1) := by
        rw [pow_succ] at hc2
        linear_combination hc2
      have hcnn : 0 ≤ c := by
        by_contra hneg
        push Not at hneg
        nlinarith
      obtain ⟨q0, rfl⟩ := Int.eq_ofNat_of_zero_le hcnn
      have hnat : 2 ^ a (Fin.last n) * (2 * q0 + 1) = 3 * syr^[n] N - 1 := by
        have hM1 : 1 ≤ 3 * syr^[n] N := by omega
        zify [hM1]
        linear_combination -hfac
      have hxval : a (Fin.last n) = padicValNat 2 (3 * syr^[n] N - 1) :=
        (padicValNat_two_eq_of_mul_odd hnat (by omega)).symm
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [valVec] using hxval
      · simpa [initVec, valVec] using congrFun hbeq j

/-- **Lemma 2.1 for `3n-1`.** For odd `N`, the valuation vector is the unique positive tuple
whose signed affine offset has the right dyadic residue. -/
theorem valVec_eq_iff_dvd (N n : ℕ) (hN : N % 2 = 1) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    valVec N n = a ↔
      ((2 : ℤ) ^ (pre a n + 1)) ∣ ((3 : ℤ) ^ n * N - fnat n a - 2 ^ pre a n) := by
  constructor
  · rintro rfl
    have hkey := syr_iterate_key N n hN
    have hodd := syr_iterate_odd N n hN
    obtain ⟨t, ht⟩ : ∃ t, syr^[n] N = 2 * t + 1 := ⟨syr^[n] N / 2, by omega⟩
    refine ⟨(t : ℤ), ?_⟩
    rw [ht] at hkey
    have hkeyZ : (2 : ℤ) ^ pre (valVec N n) n * (2 * (t : ℤ) + 1) + (fnat n (valVec N n) : ℤ)
        = 3 ^ n * (N : ℤ) := by exact_mod_cast hkey
    rw [pow_succ]
    linear_combination (-1 : ℤ) * hkeyZ
  · intro h
    exact (valVec_of_dvd n N hN a ha h).symm

/-- An exact affine relation with an odd endpoint forces the valuation vector and endpoint. -/
theorem valVec_unique_of_affine (N n : ℕ) (hN : N % 2 = 1) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i)
    (M : ℕ) (hM : M % 2 = 1) (h : 3 ^ n * N = M * 2 ^ pre a n + fnat n a) :
    a = valVec N n ∧ M = syr^[n] N := by
  have ha' : a = valVec N n := by
    refine ((valVec_eq_iff_dvd N n hN a ha).mpr ?_).symm
    obtain ⟨t, ht⟩ : ∃ t, M = 2 * t + 1 := ⟨M / 2, by omega⟩
    refine ⟨(t : ℤ), ?_⟩
    have hZ : (3 : ℤ) ^ n * (N : ℤ) = (2 * (t : ℤ) + 1) * 2 ^ pre a n + (fnat n a : ℤ) := by
      rw [ht] at h
      exact_mod_cast h
    rw [pow_succ]
    linear_combination hZ
  refine ⟨ha', ?_⟩
  subst ha'
  have hkey := syr_iterate_key N n hN
  have hmm : M * 2 ^ pre (valVec N n) n = syr^[n] N * 2 ^ pre (valVec N n) n := by
    have := hkey.trans h
    rw [Nat.mul_comm (2 ^ pre (valVec N n) n)] at this
    exact (Nat.add_right_cancel this).symm
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmm

end TaoMinus

end

/-! ## The reflected ternary offset law -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoMinus
open TaoCollatz

/-- The offset law of the `3n-1` Syracuse map modulo `3ⁿ`: the reflection of Tao's
`Syrac(ℤ/3ⁿℤ)` under `X ↦ -X`. -/
noncomputable def syracZ (n : ℕ) : PMF (ZMod (3 ^ n)) :=
  (TaoCollatz.syracZ n).map fun X => -X

/-- Every mass of the reflected law is the mass of Tao's law at the reflected residue. -/
theorem syracZ_apply (n : ℕ) (X : ZMod (3 ^ n)) :
    syracZ n X = TaoCollatz.syracZ n (-X) := by
  rw [syracZ, PMF.map_apply, tsum_eq_single (-X)]
  · rw [ite_eq_left (neg_neg X).symm]
  · intro Y hY
    exact ite_eq_right (fun h => hY (by rw [h, neg_neg]))

/-- Reduction modulo a smaller power of three commutes with the reflection. -/
theorem syracZ_map_cast {k n : ℕ} (hkn : k ≤ n) :
    (syracZ n).map (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k))) = syracZ k := by
  calc (syracZ n).map (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k)))
      = (TaoCollatz.syracZ n).map
          ((ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k))) ∘ fun X => -X) := by
        rw [syracZ, PMF.map_comp]
    _ = (TaoCollatz.syracZ n).map
          ((fun X => -X) ∘ (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k)))) := by
        congr 1
        funext X
        exact map_neg (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k))) X
    _ = ((TaoCollatz.syracZ n).map
          (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k)))).map (fun X => -X) := by
        rw [PMF.map_comp]
    _ = syracZ k := by rw [TaoCollatz.syracZ_map_cast hkn, syracZ]

/-- The reflected law is the pushforward of the geometric waits under the negated
`fnat` offset. -/
theorem syracZ_eq_rev_fnat (n : ℕ) :
    syracZ n
      = (PMF.iid geomHalf n).map
          (fun a => -((fnat n a : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ ^ pre a n)) := by
  rw [syracZ, TaoCollatz.syracZ_eq_rev_fnat, PMF.map_comp]
  rfl

end TaoMinus

end

namespace TaoMinus
open TaoCollatz

theorem osc_syracZ_eq_sum_dev {m fine : ℕ} (hmn : m ≤ fine) :
    osc m fine hmn (fun Y => ((syracZ fine) Y).toReal)
      = ∑ X : ZMod (3 ^ fine),
          |((syracZ fine) X).toReal
            - (3 : ℝ) ^ ((m : ℤ) - (fine : ℤ))
                * ((syracZ m)
                    (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) X)).toReal| := by
  have hfib : ∀ Y : ZMod (3 ^ fine),
      (∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ fine) =>
          ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y'
            = ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y), ((syracZ fine) Y').toReal)
        = ((syracZ m) (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y)).toReal := by
    intro Y
    rw [← ENNReal.toReal_sum (fun Y' _ => PMF.apply_ne_top _ _)]
    congr 1
    rw [← syracZ_map_cast hmn, PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) a
        = ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y
    · rw [ite_eq_left hc, ite_eq_left hc.symm]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm)]
  rw [osc]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [hfib Y]

end TaoMinus

/-! ## Proposition 1.14 for the reflected law, with the constants of the frozen map -/
namespace TaoMinus
open TaoCollatz

section
open scoped ENNReal Classical
open Collatz.Theory

private noncomputable def bridgeOffset (M : ℕ) {s : ℕ} (v : Fin s → ℕ) : ZMod M :=
  ∑ j ∈ Finset.range s, (3 : ZMod M)^j * (2 : ZMod M)⁻¹ ^ pre v (j+1)

private def preNat {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then a ⟨i, h⟩ else 0

private theorem pre_eq_sum_preNat {n : ℕ} (a : Fin n → ℕ) (m : ℕ) :
    pre a m = ∑ i ∈ Finset.range m, preNat a i := rfl

private theorem pre_succ_tail' {n : ℕ} (a : Fin (n + 1) → ℕ) (m : ℕ) :
    pre a (m + 1) = a 0 + pre (Fin.tail a) m := by
  rw [pre_eq_sum_preNat, pre_eq_sum_preNat, Finset.sum_range_succ']
  have h0 : preNat a 0 = a 0 := by
    unfold preNat; rw [dite_eq_left (Nat.succ_pos n)]; rfl
  have hshift : ∀ i ∈ Finset.range m, preNat a (i + 1) = preNat (Fin.tail a) i := by
    intro i _
    unfold preNat Fin.tail
    by_cases hi : i < n
    · rw [dite_eq_left (by omega : i + 1 < n + 1), dite_eq_left hi]; rfl
    · rw [dite_eq_right (by omega : ¬ i + 1 < n + 1), dite_eq_right hi]
  rw [Finset.sum_congr rfl hshift, h0, add_comm]

private theorem bridgeOffset_cons (M s a : ℕ) (w : Fin s → ℕ) :
    bridgeOffset M (Fin.cons a w) =
      (2 : ZMod M)⁻¹ ^ a * (3 * bridgeOffset M w + 1) := by
  unfold bridgeOffset
  rw [Finset.sum_range_succ']
  have tailTerm (j : ℕ) :
      (3 : ZMod M)^(j+1) * (2 : ZMod M)⁻¹ ^ pre (Fin.cons a w) (j+1+1) =
      (2 : ZMod M)⁻¹ ^ a * (3 * (3^j * (2 : ZMod M)⁻¹ ^ pre w (j+1))) := by
    rw [pre_succ_tail', Fin.cons_zero, Fin.tail_cons, pow_add, pow_succ]
    ring
  simp_rw [tailTerm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, pre_succ_tail', Fin.cons_zero, Fin.tail_cons]
  simp only [show pre w 0 = 0 from rfl, add_zero, pow_zero, one_mul]
  ring

private noncomputable def bridgeMass (M s : ℕ) (P : ZMod M → Prop) : ℝ≥0∞ :=
  ∑' w : Fin s → ℕ, (geomHalf.iid s) w * (if P (bridgeOffset M w) then 1 else 0)

private theorem bridgeMass_le (M s : ℕ) (P : ZMod M → Prop) : bridgeMass M s P ≤ 1 := by
  unfold bridgeMass
  calc _ ≤ ∑' w, (geomHalf.iid s) w := tsum_le_tsum (fun w => by split <;> simp)
       _ = 1 := (geomHalf.iid s).tsum_coe

private theorem bridgeMass_step (M s : ℕ) (P : ZMod M → Prop) :
    bridgeMass M (s+1) P = ∑' a : ℕ, (2⁻¹ : ℝ≥0∞)^(a+1) *
      bridgeMass M s (fun x => P ((2 : ZMod M)⁻¹^(a+1) * (3*x+1))) := by
  let g (a : ℕ) := bridgeMass M s (fun x => P ((2 : ZMod M)⁻¹^a * (3*x+1)))
  calc
    _ = ∑' a : ℕ, geomHalf a * g a := by
      unfold g bridgeMass
      rw [PMF.tsum_iid_succ_mul]
      simp_rw [bridgeOffset_cons]
    _ = ∑' a : ℕ, if a = 0 then 0 else (2⁻¹ : ℝ≥0∞)^a * g a := by
      exact tsum_congr fun a => by by_cases ha : a = 0 <;> simp [geomHalf_apply, ha]
    _ = _ := tsum_ite_zero_eq_succ _

private theorem bridgeMass_mean (M s : ℕ) (P : ZMod M → Prop) :
    (((bridgeMass M s P).toReal : ℝ) : ℂ) =
      geometricOrbitMean (2 : ZMod M)⁻¹ s (fun x => if P x then 1 else 0) := by
  induction s generalizing P with
  | zero =>
    rw [bridgeMass, PMF.tsum_iid_zero_mul]
    by_cases h : P 0 <;> simp [bridgeOffset, geometricOrbitMean, h]
  | succ s ih =>
    rw [bridgeMass_step, ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (by finiteness)
        (ne_top_of_le_ne_top (by simp) (bridgeMass_le _ _ _))),
      Complex.ofReal_tsum, geometricOrbitMean]
    apply tsum_congr
    intro a
    rw [ENNReal.toReal_mul, Complex.ofReal_mul, ih]
    norm_num [ENNReal.toReal_pow, one_div]

private theorem plus_syracZ_toReal_eq_syrLaw (s : ℕ) (y : ZMod (3^s)) :
    ((TaoCollatz.syracZ s) y).toReal = syrLaw s y := by
  have event : (TaoCollatz.syracZ s) y = bridgeMass (3^s) s (fun x => x = y) := by
    rw [TaoCollatz.syracZ, PMF.map_apply, bridgeMass]
    apply tsum_congr
    intro v
    by_cases h : y = bridgeOffset (3^s) v
    · have he := h
      unfold bridgeOffset at he
      simp [he, h.symm]
    · have he := h
      unfold bridgeOffset at he
      simp [he, Ne.symm h]
  have h := bridgeMass_mean (3^s) s (fun x => x = y)
  rw [geometricOrbitMean_syrLaw] at h
  simpa only [← event, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.ofReal_inj] using h

/-- The fine-scale constant: the very constant of Wave 6's Proposition 1.14. -/
noncomputable def C_fineScale (A : ℝ) : ℝ :=
  if h : 0 < A then (Collatz.Wave6.FineScale.tao_prop_1_14 A h).choose else 1

theorem C_fineScale_pos (A : ℝ) : 0 < C_fineScale A := by
  by_cases h : 0 < A
  · simpa [C_fineScale, h] using (Collatz.Wave6.FineScale.tao_prop_1_14 A h).choose_spec.1
  · simp [C_fineScale, h]

set_option maxHeartbeats 1200000 in
private theorem fine_scale_mixing_plus (A : ℝ) (hA : 0 < A) :
    ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      osc m n hmn (fun Y => ((TaoCollatz.syracZ n) Y).toReal) ≤
        C_fineScale A * (m : ℝ)^(-A) := by
  intro n m hmn hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TaoCollatz.osc_syracZ_eq_sum_dev]
  have hz : ((m : ℤ) - (↑(m + d) : ℤ)) = -(d : ℤ) := by omega
  rw [C_fineScale, dite_eq_left hA]
  refine le_trans ?_ ((Collatz.Wave6.FineScale.tao_prop_1_14 A hA).choose_spec.2 m d hm)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro X _
  simp only [plus_syracZ_toReal_eq_syrLaw, hz, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_comm (((3 : ℝ)^d)⁻¹), Collatz.Wave6.FineScale.coarseProj]

/-- **Proposition 1.14 for `3n-1`.** The reflected offset law has the same fine-scale
oscillation as Tao's law, hence the same bound with the same constant. -/
theorem osc_syracZ_reflect {m n : ℕ} (hmn : m ≤ n) :
    osc m n hmn (fun Y => ((syracZ n) Y).toReal)
      = osc m n hmn (fun Y => ((TaoCollatz.syracZ n) Y).toReal) := by
  rw [osc_syracZ_eq_sum_dev, TaoCollatz.osc_syracZ_eq_sum_dev]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun X => ?_)
  simp only [syracZ_apply, Equiv.neg_apply, map_neg]

theorem fine_scale_mixing_at (A : ℝ) (hA : 0 < A) :
    ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      osc m n hmn (fun Y => ((syracZ n) Y).toReal) ≤ C_fineScale A * (m : ℝ)^(-A) := by
  intro n m hmn hm
  rw [osc_syracZ_reflect]
  exact fine_scale_mixing_plus A hA n m hmn hm

end

end TaoMinus

section

set_option autoImplicit false

namespace TaoMinus
open TaoCollatz

open scoped ENNReal

/-! ## Sign-reflected replay of TaoCollatz.Syracuse.ValuationDist -/

/-- The dyadic residue class of odd starts whose first `n` valuations are `a`, for `3n-1`. -/
noncomputable def valuationResidue (n : Nat) (a : Fin n -> Nat) :
    ZMod (2 ^ (pre a n + 1)) :=
  (3 ^ n : ZMod (2 ^ (pre a n + 1)))⁻¹ * (2 ^ pre a n + fnat n a)

/-- The residue for `3n-1` is the 2-adic reflection of the residue for `3n+1`. -/
theorem valuationResidue_eq_neg (n : Nat) (a : Fin n -> Nat) :
    valuationResidue n a = -TaoCollatz.valuationResidue n a := by
  unfold valuationResidue TaoCollatz.valuationResidue
  have h2 : (2 : ZMod (2 ^ (pre a n + 1))) ^ pre a n + 2 ^ pre a n = 0 := by
    have h0 : ((2 ^ (pre a n + 1) : ℕ) : ZMod (2 ^ (pre a n + 1))) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination h0
  linear_combination (3 ^ n : ZMod (2 ^ (pre a n + 1)))⁻¹ * h2

theorem valVec_eq_iff_residue (N n : Nat) (hN : N % 2 = 1) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) :
    valVec N n = a ↔
      (N : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a := by
  rw [valVec_eq_iff_dvd N n hN a ha]
  have hu : IsUnit (3 ^ n : ZMod (2 ^ (pre a n + 1))) := by
    exact ((ZMod.isUnit_iff_coprime _ _).2
      ((by decide : Nat.Coprime 3 2).pow_right (pre a n + 1))).pow n
  have hcast : ((2 : ℤ) ^ (pre a n + 1)) ∣ ((3 : ℤ) ^ n * N - fnat n a - 2 ^ pre a n) ↔
      (3 ^ n : ZMod (2 ^ (pre a n + 1))) * (N : ZMod (2 ^ (pre a n + 1)))
        - (fnat n a : ZMod (2 ^ (pre a n + 1))) - 2 ^ pre a n = 0 := by
    have h := ZMod.intCast_zmod_eq_zero_iff_dvd
      ((3 : ℤ) ^ n * N - fnat n a - 2 ^ pre a n) (2 ^ (pre a n + 1))
    push_cast at h
    exact h.symm
  rw [hcast]
  constructor
  · intro h
    have h' : (3 ^ n : ZMod (2 ^ (pre a n + 1))) * (N : ZMod (2 ^ (pre a n + 1)))
        = 2 ^ pre a n + (fnat n a : ZMod (2 ^ (pre a n + 1))) := by
      linear_combination h
    unfold valuationResidue
    rw [← h', ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro h
    rw [h]
    unfold valuationResidue
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu]
    ring

theorem valuationResidue_odd (n : Nat) (a : Fin n -> Nat) (ha : ∀ i, 1 ≤ a i) :
    (valuationResidue n a).val % 2 = 1 := by
  rw [valuationResidue_eq_neg]
  have h := TaoCollatz.valuationResidue_odd n a ha
  have hz : TaoCollatz.valuationResidue n a ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero] at h
    omega
  have hne : NeZero (2 ^ (pre a n + 1)) := ⟨by positivity⟩
  have hlt := ZMod.val_lt (TaoCollatz.valuationResidue n a)
  have hpow : 2 ^ (pre a n + 1) = 2 * 2 ^ pre a n := by ring
  rw [ZMod.neg_val, ite_eq_right hz]
  omega

theorem odd_and_valVec_eq_iff_cast (n n' : Nat) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) (hL : pre a n < n') (z : ZMod (2 ^ n')) :
    (z.val % 2 = 1 ∧ valVec z.val n = a) ↔
      (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a := by
  have hkn : pre a n + 1 ≤ n' := by omega
  have hdvd : 2 ^ (pre a n + 1) ∣ 2 ^ n' := pow_dvd_pow 2 hkn
  have hcast : (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) =
      (z.val : ZMod (2 ^ (pre a n + 1))) := by
    calc
      (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) =
          ZMod.cast (z.val : ZMod (2 ^ n')) :=
        congrArg (fun w : ZMod (2 ^ n') =>
          (ZMod.cast w : ZMod (2 ^ (pre a n + 1))))
            (ZMod.natCast_zmod_val z).symm
      _ = (z.val : ZMod (2 ^ (pre a n + 1))) :=
        ZMod.cast_natCast (R := ZMod (2 ^ (pre a n + 1))) hdvd z.val
  constructor
  · rintro ⟨hzodd, hzval⟩
    rw [hcast]
    exact (valVec_eq_iff_residue z.val n hzodd a ha).mp hzval
  · intro hz
    have hzr : (z.val : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a :=
      hcast.symm.trans hz
    have hmod := (ZMod.natCast_eq_natCast_iff' z.val (valuationResidue n a).val
      (2 ^ (pre a n + 1))).mp (hzr.trans (ZMod.natCast_zmod_val _).symm)
    have hrlt := (valuationResidue n a).val_lt
    rw [Nat.mod_eq_of_lt hrlt] at hmod
    have h2dvd : 2 ∣ 2 ^ (pre a n + 1) := by
      refine ⟨2 ^ pre a n, ?_⟩
      rw [pow_succ]
      omega
    have hzodd : z.val % 2 = 1 := by
      calc
        z.val % 2 = (z.val % 2 ^ (pre a n + 1)) % 2 :=
          (Nat.mod_mod_of_dvd z.val h2dvd).symm
        _ = (valuationResidue n a).val % 2 := by rw [hmod]
        _ = 1 := valuationResidue_odd n a ha
    exact ⟨hzodd, (valVec_eq_iff_residue z.val n hzodd a ha).mpr hzr⟩

theorem unifOddMod_map_valVec_apply (n n' : Nat) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) (hL : pre a n < n') :
    ((unifOddMod n').map fun z => valVec z.val n) a = (geomHalf.iid n) a := by
  classical
  have hn' : 1 ≤ n' := by omega
  let c : ℝ≥0∞ := (2 ^ (n' - 1) : ℝ≥0∞)⁻¹
  rw [PMF.map_apply]
  have hterm : ∀ z : ZMod (2 ^ n'),
      (@ite ℝ≥0∞ (a = valVec z.val n) (Classical.propDecidable _)
        (unifOddMod n' z) 0) =
        if (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a then c else 0 := by
    intro z
    by_cases hz : (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a
    · obtain ⟨hzodd, hzval⟩ := (odd_and_valVec_eq_iff_cast n n' a ha hL z).mpr hz
      rw [ite_eq_left hz, ite_eq_left hzval.symm, unifOddMod_apply_of_pos n' hn' z, ite_eq_left hzodd]
    · rw [ite_eq_right hz]
      by_cases hzodd : z.val % 2 = 1
      · have hzval : valVec z.val n ≠ a := by
          intro heq
          exact hz ((odd_and_valVec_eq_iff_cast n n' a ha hL z).mp ⟨hzodd, heq⟩)
        rw [ite_eq_right (Ne.symm hzval)]
      · rw [unifOddMod_apply_of_pos n' hn' z, ite_eq_right hzodd]
        split_ifs <;> rfl
  refine (tsum_congr fun z => hterm z).trans ?_
  rw [tsum_fintype]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [card_zmod_two_pow_cast_fiber n' (pre a n + 1) (by omega) (valuationResidue n a)]
  have hexp : n' - 1 = pre a n + (n' - (pre a n + 1)) := by omega
  have hpowNat : 2 ^ (n' - 1) = 2 ^ pre a n * 2 ^ (n' - (pre a n + 1)) := by
    rw [hexp, pow_add]
  have hpowEN : (2 ^ (n' - 1) : ℝ≥0∞) =
      (2 ^ pre a n : ℝ≥0∞) * (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) := by
    exact_mod_cast hpowNat
  dsimp [c]
  rw [hpowEN]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rw [show (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
      ((2 ^ pre a n : ℝ≥0∞)⁻¹ * (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹) =
      (2 ^ pre a n : ℝ≥0∞)⁻¹ * ((2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
        (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹) by ring,
    show (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
      (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹ = 1 by
        exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)]
  rw [mul_one, ENNReal.inv_pow]
  exact (iid_geomHalf_apply_of_pos n a ha).symm

theorem valVec_pos (N n : Nat) (hN : N % 2 = 1) (i : Fin n) : 1 ≤ valVec N n i := by
  unfold valVec
  have hi : syr^[(i : Nat)] N % 2 = 1 := syr_iterate_odd N i hN
  rw [Nat.padicValNat_def]
  apply one_le_multiplicity_of_dvd (by omega)
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem unifOddMod_map_valVec_apply_eq_zero_of_not_pos (n n' : Nat) (hn' : 1 ≤ n')
    (a : Fin n -> Nat) (ha : ¬ ∀ i, 1 ≤ a i) :
    ((unifOddMod n').map fun z => valVec z.val n) a = 0 := by
  classical
  rw [PMF.map_apply]
  apply tsum_eq_zero_iff.mpr
  intro z
  split_ifs with hz
  · by_cases hzodd : z.val % 2 = 1
    · exfalso
      apply ha
      rw [hz]
      exact fun i => valVec_pos z.val n hzodd i
    · rw [unifOddMod]
      rw [dite_eq_right (by omega), PMF.ofFinset_apply]
      rw [ite_eq_right hzodd]
  · rfl

theorem valVec_stable_below (N M n k : Nat) (hN : N % 2 = 1) (hM : M % 2 = 1)
    (hmod : N % 2 ^ k = M % 2 ^ k) (hL : pre (valVec N n) n < k) :
    valVec M n = valVec N n := by
  let a := valVec N n
  have ha : ∀ i, 1 ≤ a i := fun i => valVec_pos N n hN i
  have hkn : pre a n + 1 ≤ k := by
    dsimp [a]
    omega
  have hdvd : 2 ^ (pre a n + 1) ∣ 2 ^ k := pow_dvd_pow 2 hkn
  have hlow : M % 2 ^ (pre a n + 1) = N % 2 ^ (pre a n + 1) := by
    calc
      M % 2 ^ (pre a n + 1) = (M % 2 ^ k) % 2 ^ (pre a n + 1) :=
        (Nat.mod_mod_of_dvd M hdvd).symm
      _ = (N % 2 ^ k) % 2 ^ (pre a n + 1) := by rw [hmod]
      _ = N % 2 ^ (pre a n + 1) := Nat.mod_mod_of_dvd N hdvd
  have hNres : (N : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a :=
    (valVec_eq_iff_residue N n hN a ha).mp rfl
  have hMN : (M : ZMod (2 ^ (pre a n + 1))) = (N : ZMod (2 ^ (pre a n + 1))) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hlow
  exact (valVec_eq_iff_residue M n hM a ha).mpr (hMN.trans hNres)

noncomputable def truncateVal (n k : Nat) (z : ZMod (2 ^ k)) : Option (Fin n -> Nat) :=
  if pre (valVec z.val n) n < k then some (valVec z.val n) else none

theorem truncateVal_natCast (N n k : Nat) (hN : N % 2 = 1) :
    truncateVal n k (N : ZMod (2 ^ k)) =
      if pre (valVec N n) n < k then some (valVec N n) else none := by
  rcases k with _ | k
  · simp [truncateVal]
  unfold truncateVal
  let M := ((N : ZMod (2 ^ (k + 1)))).val
  change (if pre (valVec M n) n < k + 1 then some (valVec M n) else none) = _
  have hmod : M % 2 ^ (k + 1) = N % 2 ^ (k + 1) := by
    dsimp [M]
    rw [ZMod.val_natCast]
    exact Nat.mod_mod _ _
  have hM : M % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ]
      exact ⟨2 ^ k, by rw [mul_comm]⟩
    calc
      M % 2 = (M % 2 ^ (k + 1)) % 2 := (Nat.mod_mod_of_dvd M h2dvd).symm
      _ = (N % 2 ^ (k + 1)) % 2 := by rw [hmod]
      _ = N % 2 := Nat.mod_mod_of_dvd N h2dvd
      _ = 1 := hN
  by_cases hL : pre (valVec N n) n < k + 1
  · have hv := valVec_stable_below N M n (k + 1) hN hM hmod.symm hL
    simp [hv, hL]
  · have hLM : ¬pre (valVec M n) n < k + 1 := by
      intro h
      have hv := valVec_stable_below M N n (k + 1) hM hN hmod h
      rw [← hv] at h
      exact hL h
    simp [hL, hLM]

theorem truncated_uniform_eq_geom (n k : Nat) :
    (((unifOddMod k).map fun z => valVec z.val n).map (truncateVec n k)) =
      (geomHalf.iid n).map (truncateVec n k) := by
  apply PMF.option_ext
  intro a
  rw [PMF.map_truncateVec_some, PMF.map_truncateVec_some]
  by_cases hL : pre a n < k
  · rw [ite_eq_left hL, ite_eq_left hL]
    by_cases ha : ∀ i, 1 ≤ a i
    · exact unifOddMod_map_valVec_apply n k a ha hL
    · have hk : 1 ≤ k := by omega
      rw [unifOddMod_map_valVec_apply_eq_zero_of_not_pos n k hk a ha,
        iid_geomHalf_apply_eq_zero_of_not_pos n a ha]
  · rw [ite_eq_right hL, ite_eq_right hL]

theorem truncated_val_dTV_le (X : PMF Nat) (n k : Nat)
    (hodd : ∀ N ∈ X.support, N % 2 = 1) :
    ((X.map fun N => valVec N n).map (truncateVec n k)).dTV
        ((geomHalf.iid n).map (truncateVec n k)) ≤
      PMF.dTV (PMF.map (fun N => (N : ZMod (2 ^ k))) X) (unifOddMod k) := by
  let castMod : Nat → ZMod (2 ^ k) := fun N => (N : ZMod (2 ^ k))
  have hX : (X.map fun N => valVec N n).map (truncateVec n k) =
      (PMF.map castMod X).map (truncateVal n k) := by
    calc
      (X.map fun N => valVec N n).map (truncateVec n k) =
          X.map (truncateVec n k ∘ fun N => valVec N n) :=
        PMF.map_comp (p := X) (f := fun N => valVec N n) (truncateVec n k)
      _ = X.map (truncateVal n k ∘ castMod) := by
        apply PMF.map_congr_support
        intro N hN
        exact (truncateVal_natCast N n k (hodd N hN)).symm
      _ = (PMF.map castMod X).map (truncateVal n k) := by
        exact (PMF.map_comp (p := X) (f := castMod) (truncateVal n k)).symm
  have hU : ((unifOddMod k).map fun z => valVec z.val n).map (truncateVec n k) =
      (unifOddMod k).map (truncateVal n k) := by
    rw [PMF.map_comp]
    apply PMF.map_congr_support
    intro z hz
    rfl
  rw [hX, ← truncated_uniform_eq_geom n k, hU]
  change _ ≤ (PMF.map (fun z : ZMod (2 ^ k) => z) (PMF.map castMod X)).dTV
    (unifOddMod k)
  rw [show (fun z : ZMod (2 ^ k) => z) = id by rfl, PMF.map_id]
  exact PMF.dTV_map_le (PMF.map castMod X) (unifOddMod k) (truncateVal n k)

theorem valuation_dist_atC (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C_valuationDistC K * (2 : ℝ) ^ (-(c_valuationDist c₀) * (n : ℝ)) := by
  have htail := geomHalf_tail_bound_atC
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  have hc : 0 < c_geomTail := c_geomTail_pos
  set c : ℝ := c_geomTail with hcdef
  let d := c * c₀
  let c₁ := finalDecay d / Real.log 2
  have hc₁eq : c₁ = c_valuationDist c₀ := rfl
  let C := 2 * K + 4 * Ct
  have hd : 0 < d := mul_pos hc hc₀
  have hc₁ : 0 < c₁ := div_pos (finalDecay_pos hd) (Real.log_pos one_lt_two)
  have hC : 0 < C := by dsimp only [C]; positivity
  rw [← hc₁eq, show C_valuationDistC K = C from rfl]
  intro n n' X hsize hodd hmod
  let P := X.map fun N => valVec N n
  let Q := geomHalf.iid n
  let T : ℝ := ∑' a : Fin n → Nat, if n' ≤ pre a n then (Q a).toReal else 0
  have htrunc : (P.map (truncateVec n n')).dTV (Q.map (truncateVec n n')) ≤
      K * (2 : ℝ) ^ (-(n' : ℝ)) := by
    exact (truncated_val_dTV_le X n n' hodd).trans hmod
  have hrec := PMF.dTV_le_of_truncateVec P Q n'
  have hoverG : T ≤ Ct * Gweight (1 + n) (c * (c₀ * n)) := by
    exact geomHalf_overflow_le_Gweight c₀ c Ct hc₀ htail n n' hsize
  have harg : c * (c₀ * (n : ℝ)) = d * n := by dsimp only [d]; ring
  have hoverExp : T ≤ 2 * Ct * Real.exp (-linearDecay d * n) := by
    calc
      T ≤ Ct * Gweight (1 + n) (c * (c₀ * n)) := hoverG
      _ = Ct * Gweight (1 + n) (d * n) := by rw [harg]
      _ ≤ Ct * (2 * Real.exp (-linearDecay d * n)) := by
        gcongr
        exact Gweight_linear_le d hd n
      _ = 2 * Ct * Real.exp (-linearDecay d * n) := by ring
  have hn'n : (n : ℝ) ≤ n' := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hresDecay := two_rpow_neg_nat_le d hd n n' hn'n
  have hgeomDecay := exp_linearDecay_le_two_rpow d n
  have hresDecay' : (2 : ℝ) ^ (-(n' : ℝ)) ≤
      (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by simpa only [c₁] using hresDecay
  have hgeomDecay' : Real.exp (-linearDecay d * n) ≤
      (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by simpa only [c₁] using hgeomDecay
  change P.dTV Q ≤ C * (2 : ℝ) ^ (-c₁ * (n : ℝ))
  have hpow0 : 0 ≤ (2 : ℝ) ^ (-c₁ * (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc
    P.dTV Q ≤ 2 * (P.map (truncateVec n n')).dTV (Q.map (truncateVec n n')) + 2 * T := hrec
    _ ≤ 2 * (K * (2 : ℝ) ^ (-(n' : ℝ))) +
        2 * (2 * Ct * Real.exp (-linearDecay d * n)) := by gcongr
    _ ≤ 2 * K * (2 : ℝ) ^ (-c₁ * (n : ℝ)) +
        4 * Ct * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by
      apply add_le_add
      · simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hresDecay' (mul_nonneg (by norm_num) hK.le)
      · have hm := mul_le_mul_of_nonneg_left hgeomDecay'
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCt.le)
        convert hm using 1; ring
    _ = C * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by dsimp only [C]; ring

/-- `valuation_dist` with the `c`-slot pinned to `c_valuationDist c₀`; only `C` stays
existential. Sibling of the ratified `valuation_dist`, which delegates here.
Now delegates to the fully-pinned `valuation_dist_atC`. -/
theorem valuation_dist_explicit (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C * (2 : ℝ) ^ (-(c_valuationDist c₀) * (n : ℝ)) :=
  ⟨C_valuationDistC K, C_valuationDistC_pos hK, valuation_dist_atC c₀ K hc₀ hK⟩

/-- **Proposition 1.9.** The valuation vector of an odd distribution whose reduction
modulo `2ⁿ'` is close to uniform is exponentially close to `Geom(2)ⁿ`. -/
theorem valuation_dist (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := valuation_dist_explicit c₀ K hc₀ hK
  exact ⟨c_valuationDist c₀, C, c_valuationDist_pos hc₀, hC, h⟩

end TaoMinus

end

section

set_option autoImplicit false

open scoped ENNReal

namespace TaoMinus
open TaoCollatz

/-! ## Sign-reflected replay of TaoCollatz.Sec5.FirstPassage -/

/-- `T_x(N) < ∞`: the Syracuse orbit of `N` eventually drops to `≤ x`. -/
def passes (x N : ℕ) : Prop := ∃ n, syr^[n] N ≤ x

/-- First passage time `T_x(N)` below `x` (junk `0` if it never passes). -/
noncomputable def passTime (x N : ℕ) : ℕ := sInf {n | syr^[n] N ≤ x}

open Classical in
/-- First passage location `Pass_x(N)`, with the paper's `Syr^∞ := 1` convention. -/
noncomputable def passLoc (x N : ℕ) : ℕ := if passes x N then syr^[passTime x N] N else 1

theorem passTime_stepback (x N k : ℕ) (hpass : passes x N) (hk : k ≤ passTime x N) :
    passes x (syr^[k] N) ∧ passTime x (syr^[k] N) = passTime x N - k ∧
      passLoc x (syr^[k] N) = passLoc x N := by
  classical
  set T := passTime x N with hT
  have hne : {n | syr^[n] N ≤ x}.Nonempty := hpass
  have hTmem : syr^[T] N ≤ x := Nat.sInf_mem hne
  -- `syr^[i] (syr^[k] N) = syr^[k+i] N`
  have hshift : ∀ i, syr^[i] (syr^[k] N) = syr^[k + i] N := by
    intro i; rw [← Function.iterate_add_apply]; congr 1; omega
  -- passes: witness `i = T - k`
  have hpassM : passes x (syr^[k] N) := by
    refine ⟨T - k, ?_⟩
    rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
  refine ⟨hpassM, ?_, ?_⟩
  · -- passTime x (syr^[k] N) = T - k
    have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
      Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
    have hle1 : passTime x (syr^[k] N) ≤ T - k := by
      apply Nat.sInf_le
      show syr^[T - k] (syr^[k] N) ≤ x
      rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
    have hle2 : T - k ≤ passTime x (syr^[k] N) := by
      have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by
        rw [← hshift]; exact hMmem
      have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
      omega
    exact Nat.le_antisymm hle1 hle2
  · -- passLoc unchanged
    have hTM : passTime x (syr^[k] N) = T - k := by
      have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
        Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
      have hle1 : passTime x (syr^[k] N) ≤ T - k := by
        apply Nat.sInf_le
        show syr^[T - k] (syr^[k] N) ≤ x
        rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
      have hle2 : T - k ≤ passTime x (syr^[k] N) := by
        have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by rw [← hshift]; exact hMmem
        have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
        omega
      exact Nat.le_antisymm hle1 hle2
    unfold passLoc
    rw [ite_eq_left hpassM, ite_eq_left hpass, hTM, hshift, show k + (T - k) = T from by omega]

theorem valSum_lower_geom_atCX :
    ∀ x : ℝ, X_valSumGeom ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * (2 : ℝ) ^ (-c_valSumGeom * (nZero x : ℝ)) := by
  have herr := integral_test_logUnif_atCX
  set x₀e : ℝ := X_intTestLogUnif with hx₀edef
  have hdist := valuation_dist_atC 1 K_intTest (by norm_num) K_intTest_pos
  have htail := geomHalf_tail_bound_atC
  set Cd : ℝ := C_valuationDistC K_intTest with hCddef
  have hCd : 0 < Cd := C_valuationDistC_pos K_intTest_pos
  set K : ℝ := K_intTest with hKdef
  have hK : 0 < K := K_intTest_pos
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  set cd : ℝ := c_valuationDist 1 with hcddef
  have hcd : 0 < cd := c_valuationDist_pos one_pos
  set d : ℝ := c_geomTail * 0.1 with hddef
  have hd : 0 < d := mul_pos c_geomTail_pos (by norm_num)
  set cg : ℝ := finalDecay d / Real.log 2 with hcgdef
  have hcg : 0 < cg := div_pos (finalDecay_pos hd) (Real.log_pos one_lt_two)
  set c : ℝ := min cd cg with hcdef
  have hc : 0 < c := lt_min hcd hcg
  have hceq : c_valSumGeom = c := rfl
  rw [hceq, show C_valSumGeom = Cd + 2 * Ct from rfl,
    show X_valSumGeom = max x₀e 1 from rfl]
  intro x hx y hy
  have hxe : x₀e ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  have hodd : ∀ N ∈ (logUnifOdd y (y ^ alpha)).support, N % 2 = 1 :=
    fun N hN => (logUnifOdd_support_le hyα1 hN).1
  have hsize : (2 + 1) * (nZero x : ℝ) ≤ ((3 * nZero x : ℕ) : ℝ) :=
    le_of_eq (by push_cast; ring)
  have hmod : PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
      (unifOddMod (3 * nZero x)) ≤ K * (2 : ℝ) ^ (-((3 * nZero x : ℕ) : ℝ)) := by
    rw [show ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) by push_cast; ring]
    exact herr x hxe y hy
  have hdistPQ := hdist (nZero x) (3 * nZero x) (logUnifOdd y (y ^ alpha)) hsize hodd hmod
  set P : PMF (Fin (nZero x) → ℕ) := (logUnifOdd y (y ^ alpha)).map fun N => valVec N (nZero x)
    with hPdef
  set Q : PMF (Fin (nZero x) → ℕ) := geomHalf.iid (nZero x) with hQdef
  set E : Set (Fin (nZero x) → ℕ) := {a | (pre a (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} with hEdef
  have htarget : (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
      = P.expect (Set.indicator E 1) := by
    rw [hPdef, PMF.expect_map_of_nonneg (logUnifOdd y (y ^ alpha)) (fun N => valVec N (nZero x))
      (Set.indicator E 1) (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a)]
    unfold PMF.expect
    apply tsum_congr; intro N
    congr 1
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq, hEdef,
      pre_valVec (le_refl (nZero x)), Pi.one_apply]
  have hQside : Q.expect (Set.indicator E 1)
      ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ))) := by
    have key := geomHalf_underflow_le_Gweight c_geomTail Ct htail (nZero x)
      (0.1 * (nZero x : ℝ)) (by positivity)
    rw [show (2 : ℝ) * (nZero x : ℝ) - 0.1 * (nZero x : ℝ) = 1.9 * (nZero x : ℝ) from by ring] at key
    refine le_trans (le_of_eq ?_) key
    rw [hQdef, hEdef]
    unfold PMF.expect
    apply tsum_congr; intro a
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hevent := PMF.abs_expect_indicator_sub_le_dTV P Q E
  have hXevent : P.expect (Set.indicator E 1) ≤ Q.expect (Set.indicator E 1) + P.dTV Q := by
    have := le_abs_self (P.expect (Set.indicator E 1) - Q.expect (Set.indicator E 1))
    linarith [hevent, this]
  have hGdecay : Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
      ≤ 2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ)) := by
    rw [show c_geomTail * (0.1 * (nZero x : ℝ)) = d * (nZero x : ℝ) from by rw [hddef]; ring]
    refine le_trans (Gweight_linear_le d hd (nZero x)) ?_
    rw [hcgdef]
    have hexp := exp_linearDecay_le_two_rpow d (nZero x)
    linarith [hexp]
  have hcgmono : (2 : ℝ) ^ (-cg * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_right cd cg) (nZero x)
  have hcdmono : (2 : ℝ) ^ (-cd * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_left cd cg) (nZero x)
  rw [htarget]
  calc P.expect (Set.indicator E 1)
      ≤ Q.expect (Set.indicator E 1) + P.dTV Q := hXevent
    _ ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
          + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := add_le_add hQside hdistPQ
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := by
        gcongr
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-c * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by
        gcongr
    _ = (Cd + 2 * Ct) * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by ring

theorem valSum_lower_tail_atCX :
    ∀ x : ℝ, X_valSumTail ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have hgeom := valSum_lower_geom_atCX
  have hconv := two_rpow_neg_nZero_le_atX c_valSumGeom_pos
  set x₀g : ℝ := X_valSumGeom with hx₀gdef
  set x₀c : ℝ := X_rpowNZero with hx₀cdef
  rw [show X_valSumTail = max x₀g x₀c from rfl]
  intro x hx y hy
  have hxg : x₀g ≤ x := le_trans (le_max_left _ _) hx
  have hxc : x₀c ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (hgeom x hxg y hy)
    (mul_le_mul_of_nonneg_left (hconv x hxc) C_valSumGeom_pos.le)

theorem descent_passes_atX :
    ∀ x : ℝ, X_descentPasses ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ N ∈ (logUnifOdd y (y ^ alpha)).support,
        1.9 * (nZero x : ℝ) < (valSum N (nZero x) : ℝ) → passes ⌊x⌋₊ N := by
  obtain ⟨hxa1, hxa⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.99 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxb1, hxb⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.2 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxc1, hpow⟩ := descent_pow_bounds_atX
  set xa : ℝ := X_rpowEps (0.99 : ℝ) (1 / 4 : ℝ) with hxadef
  set xb : ℝ := X_rpowEps (0.2 : ℝ) (1 / 4 : ℝ) with hxbdef
  set xc : ℝ := X_descentPow with hxcdef
  rw [show X_descentPasses = max (max xa xb) (max xc 2) from rfl]
  refine fun x hx y hy N hNsupp hval => ?_
  have hxa' : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb' : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc' : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hone : ∀ z : ℝ, 0 ≤ z → (1 : ℝ) ≤ x ^ z := fun z hz => by
    calc (1 : ℝ) = 1 ^ z := (Real.one_rpow z).symm
      _ ≤ x ^ z := Real.rpow_le_rpow zero_le_one hx1 hz
  have haα : (0 : ℝ) ≤ alpha := by unfold alpha; norm_num
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h]
    · exact hone alpha haα
    · exact hone (alpha ^ 2) (by positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    calc (1 : ℝ) = 1 ^ alpha := (Real.one_rpow alpha).symm
      _ ≤ y ^ alpha := Real.rpow_le_rpow zero_le_one hyge1 haα
  obtain ⟨hodd, hNle⟩ := logUnifOdd_support_le hyα1 hNsupp
  have hNb : (N : ℝ) ≤ x ^ (alpha ^ 3) := by
    refine le_trans hNle ?_
    rcases hy with h | h
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; nlinarith)
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact le_of_eq (by rw [show alpha ^ 2 * alpha = alpha ^ 3 by ring])
  -- descent bound cast to ℝ
  have h2v : (0 : ℝ) < 2 ^ (valSum N (nZero x)) := by positivity
  have hsdR : (2 : ℝ) ^ (valSum N (nZero x)) * (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) + 2 ^ (valSum N (nZero x)) * 3 ^ (nZero x) := by
    exact_mod_cast syr_descent_bound N (nZero x) hodd
  have hsyr_le : (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := by
    have hrhs : (3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x))
          * 2 ^ (valSum N (nZero x))
        = 3 ^ (nZero x) * (N : ℝ) + 3 ^ (nZero x) * 2 ^ (valSum N (nZero x)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ h2v
    rw [hrhs]; nlinarith [hsdR]
  have h2vge : (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ 2 ^ (valSum N (nZero x)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (valSum N (nZero x))]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hval)
  have hfrac : 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
      ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) := by
    have hnumpos : (0 : ℝ) ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) := by positivity
    calc 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
        ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (valSum N (nZero x)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNb (by positivity)) h2v.le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) :=
          div_le_div_of_nonneg_left hnumpos (by positivity) h2vge
  obtain ⟨hp1, hp2⟩ := hpow x hxc'
  have hsyr_final : (syr^[nZero x] N : ℝ) ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := by
    calc (syr^[nZero x] N : ℝ)
        ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := hsyr_le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) + 3 ^ (nZero x) :=
          add_le_add hfrac (le_refl _)
      _ ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := add_le_add hp2 hp1
  have hxx : x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) ≤ x - 1 := by
    have ha := hxa x hxa'
    have hb := hxb x hxb'
    nlinarith [ha, hb, hx2]
  refine ⟨nZero x, ?_⟩
  have hsyrR : (syr^[nZero x] N : ℝ) ≤ x - 1 := le_trans hsyr_final hxx
  have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  exact_mod_cast (lt_of_le_of_lt hsyrR hfloor).le

/-- Universal-cutoff form of `first_passage_nonescape_atC` (X-chase).  This is the c7
branch of the stabilization min-tree at its explicit cutoff. -/
theorem first_passage_nonescape_atCX :
    ∀ x : ℝ, X_firstPassNonescape ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have htail := valSum_lower_tail_atCX
  have hdesc := descent_passes_atX
  set C : ℝ := C_valSumGeom with hCdef
  have hC : 0 < C := C_valSumGeom_pos
  set x₀t : ℝ := X_valSumTail with hx₀tdef
  set x₀d : ℝ := X_descentPasses with hx₀ddef
  rw [show X_firstPassNonescape = max x₀t x₀d from rfl]
  intro x hx y hy
  have hxt : x₀t ≤ x := le_trans (le_max_left _ _) hx
  have hxd : x₀d ≤ x := le_trans (le_max_right _ _) hx
  have htail' := htail x hxt y hy
  have hsummable : ∀ (S : Set ℕ),
      Summable (fun N => ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N) := by
    intro S
    refine Summable.of_nonneg_of_le
      (fun N => mul_nonneg ENNReal.toReal_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) N))
      (fun N => ?_)
      (ENNReal.summable_toReal (logUnifOdd y (y ^ alpha)).tsum_coe_ne_top)
    have hind : Set.indicator S (1 : ℕ → ℝ) N ≤ 1 := by
      by_cases h : N ∈ S <;> simp [Set.indicator, h]
    calc ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N
        ≤ ((logUnifOdd y (y ^ alpha)) N).toReal * 1 :=
          mul_le_mul_of_nonneg_left hind ENNReal.toReal_nonneg
      _ = ((logUnifOdd y (y ^ alpha)) N).toReal := mul_one _
  refine le_trans ?_ htail'
  unfold PMF.expect
  refine Summable.tsum_le_tsum (fun N => ?_)
    (hsummable {N | ¬ passes ⌊x⌋₊ N})
    (hsummable {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)})
  by_cases hsupp : N ∈ (logUnifOdd y (y ^ alpha)).support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hp1 : ¬ passes ⌊x⌋₊ N
    · have hvle : (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ) := by
        by_contra hgt
        push Not at hgt
        exact hp1 (hdesc x hxd y hy N hsupp hgt)
      rw [Set.indicator_of_mem (show N ∈ {N | ¬ passes ⌊x⌋₊ N} from hp1),
          Set.indicator_of_mem
            (show N ∈ {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} from hvle)]
    · rw [Set.indicator_of_notMem
            (show N ∉ {N | ¬ passes ⌊x⌋₊ N} from not_not.mpr (not_not.mp hp1))]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) N
  · have h0 : (logUnifOdd y (y ^ alpha)) N = 0 := by
      rw [PMF.mem_support_iff] at hsupp; exact not_not.mp hsupp
    rw [h0]; simp

end TaoMinus

end

section

set_option autoImplicit false

open scoped ENNReal

namespace TaoMinus
open TaoCollatz

/-! ## Sign-reflected replay of TaoCollatz.Sec5.ApproxFormula -/

theorem syr_iterate_bracket (N n : ℕ) (hN : N % 2 = 1) :
    (3 ^ n * N : ℝ) / 2 ^ valSum N n - 3 ^ n ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ) ≤ (3 ^ n * N : ℝ) / 2 ^ valSum N n + 3 ^ n := by
  have hkey := syr_iterate_key N n hN
  rw [pre_valVec (le_refl n)] at hkey
  have hle := fnat_valVec_le N n
  have hpos : (0 : ℝ) < 2 ^ valSum N n := by positivity
  have hkeyR : (2 ^ valSum N n : ℝ) * (syr^[n] N : ℝ) + (fnat n (valVec N n) : ℝ)
      = (3 ^ n * N : ℝ) := by exact_mod_cast hkey
  have hleR : (fnat n (valVec N n) : ℝ) ≤ (2 ^ valSum N n : ℝ) * 3 ^ n := by exact_mod_cast hle
  have hfnn : (0 : ℝ) ≤ (fnat n (valVec N n) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith [hleR, hkeyR]
  · have hup : (syr^[n] N : ℝ) ≤ (3 ^ n * N : ℝ) / 2 ^ valSum N n := by
      rw [le_div_iff₀ hpos]
      nlinarith [hkeyR, hfnn]
    have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
    linarith

theorem valSum_dev_on_good (x : ℝ) (N n' n : ℕ)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    |(valSum N n : ℝ) - 2 * n| < Real.log x ^ (0.6 : ℝ) := by
  have h := hgood.2 n hn
  rwa [pre_valVec hn] at h

theorem two_rpow_valSum_bounds (x : ℝ) (N n' n : ℕ)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (2 : ℝ) ^ (2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)) < (2 : ℝ) ^ ((valSum N n : ℝ)) ∧
      (2 : ℝ) ^ ((valSum N n : ℝ)) < (2 : ℝ) ^ (2 * (n : ℝ) + Real.log x ^ (0.6 : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (valSum_dev_on_good x N n' n hgood hn)
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]; linarith
  · rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]; linarith

theorem syr_iterate_good_bracket (x : ℝ) (N n' n : ℕ) (hN : N % 2 = 1)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) + Real.log x ^ (0.6 : ℝ)) - 3 ^ n ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ)
        ≤ (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)) + 3 ^ n := by
  obtain ⟨hb_lo, hb_hi⟩ := syr_iterate_bracket N n hN
  obtain ⟨hB_lo, hB_hi⟩ := two_rpow_valSum_bounds x N n' n hgood hn
  rw [← Real.rpow_natCast (2 : ℝ) (valSum N n)] at hb_lo hb_hi
  refine ⟨le_trans ?_ hb_lo, le_trans hb_hi ?_⟩
  · gcongr
  · gcongr

theorem syr_iterate_good_bracket' (x : ℝ) (N n' n : ℕ) (hN : N % 2 = 1)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (3 / 4 : ℝ) ^ n * N * 2 ^ (-(Real.log x ^ (0.6 : ℝ))) - 3 ^ n ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ) ≤ (3 / 4 : ℝ) ^ n * N * 2 ^ (Real.log x ^ (0.6 : ℝ)) + 3 ^ n := by
  obtain ⟨hlo, hhi⟩ := syr_iterate_good_bracket x N n' n hN hgood hn
  have hrw : ∀ s : ℝ, (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) + s) = (3 / 4 : ℝ) ^ n * N * 2 ^ (-s) := by
    intro s
    have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_rpow_two_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_pow]
    field_simp
  rw [hrw] at hlo
  have hup := hrw (-(Real.log x ^ (0.6 : ℝ)))
  rw [neg_neg] at hup
  rw [show 2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)
      = 2 * (n : ℝ) + (-(Real.log x ^ (0.6 : ℝ))) from by ring, hup] at hhi
  exact ⟨hlo, hhi⟩

/-- Paper (5.10): the set `E'` of odd naturals `M` with `T_x(M) = m₀`, `Pass_x(M) ∈ E`, and
`exp(−log^{0.7} x)·(4/3)^{m₀}·x ≤ M ≤ exp(log^{0.7} x)·(4/3)^{m₀}·x`. -/
def Eprime (x : ℝ) (E : Set ℕ) (M : ℕ) : Prop :=
  M % 2 = 1 ∧ passTime ⌊x⌋₊ M = mZero x ∧ passLoc ⌊x⌋₊ M ∈ E ∧
    Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x

open Classical in

noncomputable def approxMainTerm (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
      if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
        (∑' N, if 3 ^ (n - mZero x) * N = M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā
               then (logUnifOdd y (y ^ alpha)) N else 0).toReal
      else 0

theorem not_goodTuple_iff_prefix_dev {x : ℝ} {N n₀ : ℕ} (hN : N % 2 = 1) :
    ¬ goodTuple x n₀ (valVec N n₀) ↔
      ∃ n ∈ Finset.range (n₀ + 1), Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n| := by
  have hpos : ∀ i, 1 ≤ valVec N n₀ i := fun i => valVec_pos N n₀ hN i
  unfold goodTuple
  rw [not_and]
  constructor
  · intro h
    have hdev := h hpos
    push Not at hdev
    obtain ⟨n, hn, hge⟩ := hdev
    exact ⟨n, Finset.mem_range.mpr (by omega), by rwa [pre_valVec (by omega : n ≤ n₀)] at hge⟩
  · rintro ⟨n, hn, hge⟩ _
    rw [Finset.mem_range] at hn
    push Not
    exact ⟨n, by omega, by rw [pre_valVec (by omega : n ≤ n₀)]; exact hge⟩

/-- Universal-cutoff form of `goodTuple_prefix_dev_sum_atC` (X-chase). -/
theorem goodTuple_prefix_dev_sum_atCX :
    ∀ x : ℝ, X_goodTupleDev ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        ∑ n ∈ Finset.range (nZero x + 1),
            (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
          ≤ C_goodTupleDev * (Real.log x) ^ (-c_goodTupleDev) := by
  rw [show c_goodTupleDev = 1 from rfl]
  have herr := integral_test_logUnif_atCX
  have hdist := valuation_dist_atC 1 K_intTest (by norm_num) K_intTest_pos
  have htail := geomHalf_tail_bound_atC
  set Cd : ℝ := C_valuationDistC K_intTest with hCddef
  have hCd : 0 < Cd := C_valuationDistC_pos K_intTest_pos
  set K : ℝ := K_intTest with hKdef
  have hK : 0 < K := K_intTest_pos
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  set ct : ℝ := c_geomTail with hctdef
  have hct : 0 < ct := c_geomTail_pos
  set cd : ℝ := c_valuationDist 1 with hcddef
  have hcd : 0 < cd := c_valuationDist_pos one_pos
  have hκ : 0 < K_Gweight ct := K_Gweight_pos hct
  have hGdecay := Gweight_prefix_decay_atX (d := ct) hct
  have hA := log_rpow_mul_exp_neg_le_one_atX (p := 2) (κ := K_Gweight ct) (θ := 0.2)
    (by norm_num) hκ (by norm_num)
  have hcq : 0 < cd / 20 := by positivity
  have hqle := two_rpow_neg_nZero_le_atX hcd
  have hB := log_rpow_mul_exp_neg_le_one_atX (p := 2) (κ := cd / 20) (θ := 1)
    (by norm_num) hcq (by norm_num)
  set κ : ℝ := K_Gweight ct with hκdef
  set cq : ℝ := cd / 20 with hcqdef
  set x₀e : ℝ := X_intTestLogUnif with hx₀edef
  set x₀A : ℝ := X_logRpowExp 2 κ 0.2 with hx₀Adef
  set x₀q : ℝ := X_rpowNZero with hx₀qdef
  set x₀B : ℝ := X_logRpowExp 2 cq 1 with hx₀Bdef
  set x₀g : ℝ := X_Gweight with hx₀gdef
  rw [show C_goodTupleDev = 2 * Ct + Cd from rfl]
  rw [show X_goodTupleDev
      = max x₀e (max x₀A (max x₀q (max x₀B (max (Real.exp 20) x₀g)))) from rfl]
  intro x hx y hy
  simp only [max_le_iff] at hx
  obtain ⟨hxe, hxA, hxq, hxB, hx20, hxg⟩ := hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
  have hL20 : (20 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hx20
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx20
  have hlam : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  -- window preliminaries (mirror valSum_lower_geom)
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  have hodd : ∀ N ∈ (logUnifOdd y (y ^ alpha)).support, N % 2 = 1 :=
    fun N hN => (logUnifOdd_support_le hyα1 hN).1
  have hsize : (2 + 1) * (nZero x : ℝ) ≤ ((3 * nZero x : ℕ) : ℝ) := le_of_eq (by push_cast; ring)
  have hmod : PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
      (unifOddMod (3 * nZero x)) ≤ K * (2 : ℝ) ^ (-((3 * nZero x : ℕ) : ℝ)) := by
    rw [show ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) by push_cast; ring]
    exact herr x hxe y hy
  have hdistPQ := hdist (nZero x) (3 * nZero x) (logUnifOdd y (y ^ alpha)) hsize hodd hmod
  set P₀ : PMF (Fin (nZero x) → ℕ) := (logUnifOdd y (y ^ alpha)).map fun N => valVec N (nZero x)
    with hP₀def
  set Q₀ : PMF (Fin (nZero x) → ℕ) := geomHalf.iid (nZero x) with hQ₀def
  -- hdistPQ : P₀.dTV Q₀ ≤ Cd * 2^(-cd * n₀)
  -- STEP: per-prefix bound
  have hStep : ∀ n ∈ Finset.range (nZero x + 1),
      (logUnifOdd y (y ^ alpha)).expect
          (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
        ≤ Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) + P₀.dTV Q₀ := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hnle : n ≤ nZero x := by omega
    -- transfer to P₀
    have htarget : (logUnifOdd y (y ^ alpha)).expect
        (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
        = P₀.expect (Set.indicator
            {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1) := by
      rw [hP₀def, PMF.expect_map_of_nonneg (logUnifOdd y (y ^ alpha)) (fun N => valVec N (nZero x))
        (Set.indicator {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a)]
      unfold PMF.expect
      apply tsum_congr; intro N; congr 1
      simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
        pre_valVec hnle, Pi.one_apply]
    have hev := PMF.abs_expect_indicator_sub_le_dTV P₀ Q₀
      {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|}
    have hXe : P₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        ≤ Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
          + P₀.dTV Q₀ := by
      have := le_abs_self (P₀.expect (Set.indicator
        {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        - Q₀.expect (Set.indicator
        {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1))
      linarith [hev, this]
    have hQside : Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        ≤ Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) := by
      have hexpand : Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
          = ∑' a : Fin (nZero x) → ℕ,
              if Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|
                then (Q₀ a).toReal else 0 := by
        unfold PMF.expect
        apply tsum_congr; intro a
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
      rw [hexpand, hQ₀def, iid_prefix_twosided_eq (nZero x) n hnle (Real.log x ^ (0.6 : ℝ))]
      exact htail n (Real.log x ^ (0.6 : ℝ)) hlam
    rw [htarget]; linarith [hXe, hQside]
  -- sum the steps
  have hsum1 := Finset.sum_le_sum hStep
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
  -- bound the Gweight sum by (n₀+1)·(Ct·2·exp(-κ·log^{0.2}x))
  have hGsum : ∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
      ≤ ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
    have hle : ∀ n ∈ Finset.range (nZero x + 1),
        Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
          ≤ Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := fun n hn =>
      mul_le_mul_of_nonneg_left (hGdecay x hxg n (by rw [Finset.mem_range] at hn; omega)) hCt.le
    calc ∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
        ≤ ∑ _n ∈ Finset.range (nZero x + 1), Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
          Finset.sum_le_sum hle
      _ = ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- (n₀+1 : ℝ) ≤ log x
  have hnZ5 : (nZero x : ℝ) ≤ Real.log x / 5 := by
    have hfloor : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le (by positivity)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (by have := Real.log_two_gt_d9; linarith)
    exact le_trans hfloor
      ((div_le_div_iff_of_pos_left hLpos (by linarith) (by norm_num)).mpr (by linarith))
  have hn1L : ((nZero x + 1 : ℕ) : ℝ) ≤ Real.log x := by push_cast; linarith [hnZ5]
  -- the "shrink" step: log x · E ≤ (log x)^{-1} when (log x)^2 · E ≤ 1
  have shrink : ∀ E : ℝ, 0 ≤ E → (Real.log x) ^ (2 : ℝ) * E ≤ 1 →
      Real.log x * E ≤ (Real.log x) ^ (-(1 : ℝ)) := by
    intro E hE0 hE
    have h1 : (Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    calc Real.log x * E = ((Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ)) * E := by rw [h1]
      _ = (Real.log x) ^ (-(1 : ℝ)) * ((Real.log x) ^ (2 : ℝ) * E) := by ring
      _ ≤ (Real.log x) ^ (-(1 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hLpos.le _)
      _ = (Real.log x) ^ (-(1 : ℝ)) := mul_one _
  -- A-term: the Gweight-decay sum contribution
  have hAterm : ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
      ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) := by
    have hE0 : (0 : ℝ) ≤ Real.exp (-κ * Real.log x ^ (0.2 : ℝ)) := (Real.exp_pos _).le
    have hs := shrink _ hE0 (hA x hxA)
    calc ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
        = 2 * Ct * (((nZero x + 1 : ℕ) : ℝ) * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := by ring
      _ ≤ 2 * Ct * (Real.log x * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1L hE0) (by positivity)
      _ ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hs (by positivity)
  -- B-term: the dTV contribution
  have hBterm : ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) ≤ Cd * (Real.log x) ^ (-(1 : ℝ)) := by
    have hdtv : P₀.dTV Q₀ ≤ Cd * x ^ (-cq) :=
      le_trans hdistPQ (mul_le_mul_of_nonneg_left (hqle x hxq) hCd.le)
    have hxexp : x ^ (-cq) = Real.exp (-cq * (Real.log x) ^ (1 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_def_of_pos hxpos, mul_comm (Real.log x) (-cq)]
    have hE0 : (0 : ℝ) ≤ Real.exp (-cq * (Real.log x) ^ (1 : ℝ)) := (Real.exp_pos _).le
    have hs := shrink _ hE0 (hB x hxB)
    calc ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀)
        ≤ ((nZero x + 1 : ℕ) : ℝ) * (Cd * x ^ (-cq)) :=
          mul_le_mul_of_nonneg_left hdtv (by positivity)
      _ = Cd * (((nZero x + 1 : ℕ) : ℝ) * Real.exp (-cq * (Real.log x) ^ (1 : ℝ))) := by
          rw [hxexp]; ring
      _ ≤ Cd * (Real.log x * Real.exp (-cq * (Real.log x) ^ (1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1L hE0) hCd.le
      _ ≤ Cd * (Real.log x) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hs hCd.le
  -- assemble
  calc ∑ n ∈ Finset.range (nZero x + 1),
          (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
      ≤ (∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)))
          + ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) := hsum1
    _ ≤ ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
          + ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) := by linarith [hGsum]
    _ ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) + Cd * (Real.log x) ^ (-(1 : ℝ)) := by
        linarith [hAterm, hBterm]
    _ = (2 * Ct + Cd) * (Real.log x) ^ (-(1 : ℝ)) := by ring

/-- Universal-cutoff form of `approx_good_tuple_whp_atC` (X-chase). -/
theorem approx_good_tuple_whp_atCX :
    ∀ x : ℝ, X_goodTupleWhp ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
          ≤ C_goodTupleDev * (Real.log x) ^ (-c_goodTupleDev) := by
  have hsum := goodTuple_prefix_dev_sum_atCX
  set C : ℝ := C_goodTupleDev with hCdef
  have hC : 0 < C := C_goodTupleDev_pos
  set c : ℝ := c_goodTupleDev with hcdef
  have hc : 0 < c := c_goodTupleDev_pos
  set x₀ : ℝ := X_goodTupleDev with hx₀def
  rw [show X_goodTupleWhp = max x₀ 1 from rfl]
  refine fun x hx y hy => ?_
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    have hy1 : (1 : ℝ) ≤ y := by
      rcases hy with h | h <;> rw [h] <;>
        · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
          exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  set P := logUnifOdd y (y ^ alpha) with hPdef
  have heven0 : P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) = 0 := by
    have hzero : ∀ a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) a = 0 := by
      intro a
      by_cases ha : P a = 0
      · rw [ha]; simp
      · have hmem : a ∈ P.support := ha
        have hodd : a % 2 = 1 := (logUnifOdd_support_le hyα1 hmem).1
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hodd)]; ring
    show ∑' a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 a = 0
    simp_rw [hzero]; exact tsum_zero
  have hpw1 : ∀ N, Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} (1 : ℕ → ℝ) N ≤
      Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 N +
      Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      by_cases hodd : N % 2 = 1
      · have hmem : N ∈ {N | ∃ n ∈ Finset.range (nZero x + 1),
            Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} :=
          (not_goodTuple_iff_prefix_dev hodd).mp hN
        rw [Set.indicator_of_mem hmem, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N : ℕ | ¬ (N % 2 = 1)} from hodd), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hpw2 : ∀ N, Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} (1 : ℕ → ℝ) N ≤
      ∑ n ∈ Finset.range (nZero x + 1),
        Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1 N := by
    intro N
    by_cases hN : N ∈ {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      obtain ⟨n, hn, hdev⟩ := hN
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun k => Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N k : ℝ) - 2 * k|}
          (1 : ℕ → ℝ) N)
        (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) N) hn)
      rw [Set.indicator_of_mem (show N ∈ {M | Real.log x ^ (0.6 : ℝ) ≤ |(valSum M n : ℝ) - 2 * n|}
        from hdev), Pi.one_apply]
    · rw [Set.indicator_of_notMem hN]
      exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) N)
  calc P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
      ≤ P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1)
          + P.expect (Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
              Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpw1
    _ = P.expect (Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
              Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) := by rw [heven0]; ring
    _ ≤ ∑ n ∈ Finset.range (nZero x + 1),
          P.expect (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) :=
        expect_le_sum_of_indicator_le _ _ _ _ hpw2
    _ ≤ C * (Real.log x) ^ (-c) := hsum x hx0 y hy

set_option maxHeartbeats 1600000 in

theorem passtime_edge_of_good_atX :
    1 ≤ X_edgeOfGood ∧ ∀ x : ℝ, X_edgeOfGood ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ N : ℕ, N % 2 = 1 →
        goodTuple x (nZero x) (valVec N (nZero x)) →
        passes ⌊x⌋₊ N → passTime ⌊x⌋₊ N ∉ Iy x y → N ∈ Edge x y := by
  classical
  rw [show X_edgeOfGood = Real.exp 100000 from rfl]
  refine ⟨Real.one_le_exp (by norm_num), fun x hx y hy N hodd hgood hpass hTnotIy => ?_⟩
  -- positivity / basic
  have hxe : Real.exp 100000 ≤ x := hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (100000 : ℝ)]) hxe
  have hxpos : 0 < x := by linarith
  set ℓ := Real.log x with hℓdef
  have hℓbig : (100000 : ℝ) ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hℓpos : 0 < ℓ := by linarith
  -- constants
  have hb_lo : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb_hi : Real.log 2 < (0.694 : ℝ) := by have := Real.log_two_lt_d9; linarith
  have hb_pos : 0 < Real.log 2 := by linarith
  have hg_hi : Real.log (4 / 3) ≤ (1 / 3 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num); linarith
  have hg_lo : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    rw [show (4:ℝ)/3 = (3/4)⁻¹ by norm_num, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num); linarith
  have hg_pos : 0 < Real.log (4 / 3) := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  -- u-substitution basis
  set u := ℓ ^ (0.2 : ℝ) with hudef
  have hupos : 0 < u := Real.rpow_pos_of_pos hℓpos _
  have hu10 : (10 : ℝ) ≤ u := by
    rw [hudef]
    have h1 : ((100000 : ℝ)) ^ (0.2 : ℝ) ≤ ℓ ^ (0.2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hℓbig (by norm_num)
    have h2 : ((100000 : ℝ)) ^ (0.2 : ℝ) = 10 := by
      rw [show (100000:ℝ) = (10:ℝ) ^ (5:ℕ) by norm_num, ← Real.rpow_natCast (10:ℝ) 5,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [h2 ▸ h1]
  have hu3 : ℓ ^ (0.6 : ℝ) = u ^ 3 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 3, ← Real.rpow_mul hℓpos.le]; norm_num
  have hu4 : ℓ ^ (0.8 : ℝ) = u ^ 4 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 4, ← Real.rpow_mul hℓpos.le]; norm_num
  have hu5 : ℓ = u ^ 5 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 5, ← Real.rpow_mul hℓpos.le]; norm_num
  -- abbreviations for s = log^{0.8} x, L = log^{0.6} x
  set s := ℓ ^ (0.8 : ℝ) with hsdef
  set L := ℓ ^ (0.6 : ℝ) with hLdef
  have hspos : 0 < s := Real.rpow_pos_of_pos hℓpos _
  have hLpos : 0 < L := Real.rpow_pos_of_pos hℓpos _
  clear_value ℓ u s L
  -- the three margin inequalities (pure in ℓ,s,L), proved via u-substitution + nlinarith
  have hg1 : (1 - Real.log (4 / 3)) ≥ (2 / 3 : ℝ) := by linarith
  -- (i)   L·b ≤ s·(1-g)
  have hMargI : L * Real.log 2 ≤ s * (1 - Real.log (4 / 3)) := by
    have hinner : Real.log 2 ≤ u * (1 - Real.log (4 / 3)) := by nlinarith [hu10, hg_hi, hupos, hb_hi]
    rw [hu3, hu4]
    have hstep : u ^ 3 * Real.log 2 ≤ u ^ 3 * (u * (1 - Real.log (4 / 3))) :=
      mul_le_mul_of_nonneg_left hinner (pow_pos hupos 3).le
    nlinarith [hstep]
  -- (ii)  L·b + (b+g) ≤ s·(1-g)
  have hMargII : L * Real.log 2 + (Real.log 2 + Real.log (4 / 3)) ≤ s * (1 - Real.log (4 / 3)) := by
    have hinner : Real.log 2 + (Real.log 2 + Real.log (4 / 3)) ≤ u * (u * (1 - Real.log (4 / 3))) := by
      nlinarith [hu10, hg_hi, hupos, hb_hi, hg_lo]
    rw [hu3, hu4]
    have hstep : u ^ 3 * Real.log 2 ≤ u ^ 3 * (u * (1 - Real.log (4 / 3))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hu10, hg_hi, hupos, hb_hi] :
        Real.log 2 ≤ u * (1 - Real.log (4 / 3))) (pow_pos hupos 3).le
    nlinarith [hstep, hinner, pow_pos hupos 3]
  -- (iii) b·L + (g+b) ≤ (30/1000)·ℓ + s   (the T ≤ ν margin)
  have hMargIII : L * Real.log 2 + (Real.log (4 / 3) + Real.log 2)
      ≤ (30 / 1000 : ℝ) * ℓ + s := by
    rw [hu3, hu4, hu5]
    have hbL : u ^ 3 * Real.log 2 ≤ u ^ 4 := by
      have : u ^ 3 * Real.log 2 ≤ u ^ 3 * 1 := by nlinarith [pow_pos hupos 3, hb_hi]
      nlinarith [this, hu10, pow_pos hupos 3]
    nlinarith [hbL, hu10, hg_hi, hb_hi, pow_pos hupos 4, pow_pos hupos 5]
  -- alpha facts
  have halpha1 : (1 : ℝ) ≤ alpha := by unfold alpha; norm_num
  have halpha_pos : (0 : ℝ) < alpha := by unfold alpha; norm_num
  have halpha3 : alpha ^ 3 ≤ (1004 / 1000 : ℝ) := by unfold alpha; norm_num
  have halpha_gt1 : (1 : ℝ) < alpha := by unfold alpha; norm_num
  have halpha_le2 : alpha ≤ alpha ^ 2 := by unfold alpha; norm_num
  -- sEdge x = s
  have hs_eq : sEdge x = s := by rw [sEdge, hsdef, hℓdef]
  -- unfold Edge and do contrapositive
  simp only [Edge, Set.mem_ofPred_eq, hs_eq]
  by_contra hcon
  push Not at hcon
  obtain ⟨hIntLo, hIntHi⟩ := hcon
  -- y > 0
  have hy0 : 0 < y := by rcases hy with h | h <;> rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  set LY := Real.log y with hLYdef
  -- N positive
  have hNRpos : (0 : ℝ) < (N : ℝ) := lt_trans (mul_pos hy0 (Real.exp_pos s)) hIntLo
  -- log of interior bounds
  have hlogNlo : LY + s < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (mul_pos hy0 (Real.exp_pos s)) hIntLo
    rwa [Real.log_mul hy0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hlogNhi : Real.log (N : ℝ) < alpha * LY + (-s) := by
    have h := Real.log_lt_log hNRpos hIntHi
    rwa [Real.log_mul (Real.rpow_pos_of_pos hy0 alpha).ne' (Real.exp_pos _).ne',
      Real.log_rpow hy0, Real.log_exp] at h
  -- log y ≤ alpha^2 · ℓ, hence alpha·log y ≤ alpha^3·ℓ
  have hlogy_le : LY ≤ alpha ^ 2 * ℓ := by
    rcases hy with h | h
    · rw [hLYdef, h, Real.log_rpow hxpos, ← hℓdef]
      calc alpha * ℓ = 1 * (alpha * ℓ) := (one_mul _).symm
        _ ≤ alpha * (alpha * ℓ) :=
            mul_le_mul_of_nonneg_right halpha1 (mul_nonneg halpha_pos.le hℓpos.le)
        _ = alpha ^ 2 * ℓ := by ring
    · rw [hLYdef, h, Real.log_rpow hxpos, ← hℓdef]
  have hlogN_ub : Real.log (N : ℝ) < (1004 / 1000 : ℝ) * ℓ - s := by
    have h1 : alpha * LY ≤ alpha ^ 3 * ℓ := by
      calc alpha * LY ≤ alpha * (alpha ^ 2 * ℓ) := mul_le_mul_of_nonneg_left hlogy_le halpha_pos.le
        _ = alpha ^ 3 * ℓ := by ring
    have h2 : alpha ^ 3 * ℓ ≤ (1004 / 1000 : ℝ) * ℓ := mul_le_mul_of_nonneg_right halpha3 hℓpos.le
    linarith
  -- ν bounds
  set ν := nZero x with hνdef
  have hνnn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg _
  have h10b_pos : (0 : ℝ) < 10 * Real.log 2 := by linarith
  have hν_le : (ν : ℝ) * (10 * Real.log 2) ≤ ℓ := by
    have h : (ν : ℝ) ≤ ℓ / (10 * Real.log 2) := by
      rw [hνdef, hℓdef]; unfold nZero
      exact Nat.floor_le (div_nonneg (Real.log_nonneg hx1.le) (mul_nonneg (by norm_num) hb_pos.le))
    exact (le_div_iff₀ h10b_pos).mp h
  have hν_lb : ℓ < ((ν : ℝ) + 1) * (10 * Real.log 2) := by
    have h : ℓ / (10 * Real.log 2) < (ν : ℝ) + 1 := by
      rw [hνdef, hℓdef]; exact_mod_cast Nat.lt_floor_add_one _
    exact (div_lt_iff₀ h10b_pos).mp h
  clear_value ν
  -- ν·g lower bound (feeds step iii)
  have hgb : (34 / 1000 : ℝ) ≤ Real.log (4 / 3) / (10 * Real.log 2) := by
    rw [le_div_iff₀ h10b_pos]; linarith only [hg_lo, hb_hi]
  have hνg : (34 / 1000 : ℝ) * ℓ - Real.log (4 / 3) ≤ (ν : ℝ) * Real.log (4 / 3) := by
    have hfrac : ℓ / (10 * Real.log 2) - 1 < (ν : ℝ) := by
      have h := (div_lt_iff₀ h10b_pos).mpr hν_lb; linarith only [h]
    have h2 : ℓ / (10 * Real.log 2) * Real.log (4 / 3) - Real.log (4 / 3)
        ≤ (ν : ℝ) * Real.log (4 / 3) := by
      have := mul_le_mul_of_nonneg_right hfrac.le hg_pos.le; nlinarith only [this]
    have h3 : (34 / 1000 : ℝ) * ℓ ≤ ℓ / (10 * Real.log 2) * Real.log (4 / 3) := by
      have hm := mul_le_mul_of_nonneg_left hgb hℓpos.le
      calc (34 / 1000 : ℝ) * ℓ = ℓ * (34 / 1000) := by ring
        _ ≤ ℓ * (Real.log (4 / 3) / (10 * Real.log 2)) := hm
        _ = ℓ / (10 * Real.log 2) * Real.log (4 / 3) := by ring
    linarith only [h2, h3]
  -- 3^ν ≤ x/2  (feeds steps ii,iii)
  have h2ν : 2 * (ν : ℝ) ≤ ℓ - Real.log 2 := by
    have hprod : (0 : ℝ) ≤ (ν : ℝ) * (Real.log 2 - 0.693) :=
      mul_nonneg hνnn (by linarith only [hb_lo])
    nlinarith only [hν_le, hb_lo, hb_hi, hℓbig, hνnn, hprod]
  have h3ν : (3 : ℝ) ^ ν ≤ x / 2 := by
    have hlog : Real.log ((3 : ℝ) ^ ν) ≤ Real.log (x / 2) := by
      rw [Real.log_pow, Real.log_div hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0), ← hℓdef]
      have hle3 : (ν : ℝ) * Real.log 3 ≤ (ν : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog3 hνnn
      linarith only [hle3, h2ν]
    exact (Real.log_le_log_iff (by positivity) (by linarith only [hxpos] : (0 : ℝ) < x / 2)).mp hlog
  -- rewriting helpers for the orbit slack exponent
  have hLval : Real.log x ^ (0.6 : ℝ) = L := by rw [← hℓdef, ← hLdef]
  have hsval : Real.log x ^ (0.8 : ℝ) = s := by rw [← hℓdef, ← hsdef]
  have hlog34 : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  -- reusable log expansion for (3/4)^m · N · 2^e
  have hlogexp : ∀ (m : ℕ) (e : ℝ),
      Real.log ((3 / 4 : ℝ) ^ m * (N : ℝ) * (2 : ℝ) ^ e)
        = (m : ℝ) * Real.log (3 / 4) + Real.log (N : ℝ) + e * Real.log 2 := by
    intro m e
    rw [Real.log_mul (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^m) hNRpos).ne'
          (by positivity : (0:ℝ) < (2:ℝ)^e).ne',
        Real.log_mul (by positivity : (0:ℝ) < (3/4:ℝ)^m).ne' hNRpos.ne',
        Real.log_pow, Real.log_rpow (by norm_num)]
  -- passage-time facts
  set T := passTime ⌊x⌋₊ N with hTdef
  have hne : {n | syr^[n] N ≤ ⌊x⌋₊}.Nonempty := hpass
  have hTmem : syr^[T] N ≤ ⌊x⌋₊ := Nat.sInf_mem hne
  have hxfloor_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hTmemR : (syr^[T] N : ℝ) ≤ x := le_trans (by exact_mod_cast hTmem) hxfloor_le
  -- N > ⌊x⌋₊  (so T ≥ 1)
  have hxα_gt : x < x ^ alpha := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hx1 halpha_gt1
    rwa [Real.rpow_one] at h
  have hyge : x ^ alpha ≤ y := by
    rcases hy with h | h
    · rw [h]
    · rw [h]; exact Real.rpow_le_rpow_of_exponent_le hx1.le halpha_le2
  have hNbig : ((⌊x⌋₊ : ℕ) : ℝ) < (N : ℝ) := by
    have h1 : x ^ alpha ≤ y * Real.exp s :=
      calc x ^ alpha = x ^ alpha * 1 := (mul_one _).symm
        _ ≤ y * Real.exp s := mul_le_mul hyge (Real.one_le_exp hspos.le) (by norm_num) hy0.le
    linarith only [hIntLo, hxα_gt, h1, hxfloor_le]
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h
    · exfalso; rw [h0] at hTmem
      simp only [Function.iterate_zero, id] at hTmem
      have : (N : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hTmem
      linarith only [hNbig, this]
    · exact h
  -- STEP (iii): T ≤ ν
  obtain ⟨_, hUpν⟩ := syr_iterate_good_bracket' x N ν ν hodd hgood (le_refl _)
  rw [hLval] at hUpν
  have hmainν_half : (3 / 4 : ℝ) ^ ν * (N : ℝ) * 2 ^ L ≤ x / 2 := by
    have hlog : Real.log ((3 / 4 : ℝ) ^ ν * (N : ℝ) * 2 ^ L) ≤ Real.log (x / 2) := by
      rw [hlogexp ν L, hlog34, Real.log_div hxpos.ne' (by norm_num : (2:ℝ) ≠ 0), ← hℓdef]
      linarith only [hνg, hlogN_ub, hMargIII]
    exact (Real.log_le_log_iff
      (mul_pos (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^ν) hNRpos) (by positivity : (0:ℝ) < (2:ℝ)^L))
      (by linarith only [hxpos] : (0:ℝ) < x/2)).mp hlog
  have hν_final : (syr^[ν] N : ℝ) ≤ x := le_trans hUpν (by linarith only [hmainν_half, h3ν])
  have hTν : T ≤ ν := by
    rw [hTdef]; exact Nat.sInf_le (Nat.le_floor hν_final)
  -- STEP (i): IyLo ≤ T
  have hIyLo : IyLo x y ≤ (T : ℝ) := by
    obtain ⟨hLoT, _⟩ := syr_iterate_good_bracket' x N ν T hodd hgood hTν
    rw [hLval] at hLoT
    have h3T : (3 : ℝ) ^ T ≤ x / 2 :=
      le_trans (pow_le_pow_right₀ (by norm_num) hTν) h3ν
    have hle : (3 / 4 : ℝ) ^ T * (N : ℝ) * 2 ^ (-L) ≤ 2 * x := by
      linarith only [hLoT, hTmemR, h3T, hxpos]
    have hlogle : (T : ℝ) * Real.log (3 / 4) + Real.log (N : ℝ) + (-L) * Real.log 2
        ≤ Real.log 2 + ℓ := by
      rw [← hlogexp T (-L), hℓdef, ← Real.log_mul (by norm_num) hxpos.ne']
      exact Real.log_le_log
        (mul_pos (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^T) hNRpos) (by positivity : (0:ℝ) < (2:ℝ)^(-L))) hle
    rw [hlog34] at hlogle
    have hTg : Real.log (N : ℝ) - L * Real.log 2 - ℓ - Real.log 2
        ≤ (T : ℝ) * Real.log (4 / 3) := by
      nlinarith only [hlogle]
    have hkey : Real.log y - ℓ + s * Real.log (4 / 3) ≤ (T : ℝ) * Real.log (4 / 3) := by
      linarith only [hTg, hlogNlo, hMargII, hg_pos]
    rw [IyLo, hsval, Real.log_div hy0.ne' hxpos.ne', ← hℓdef, ← hLYdef,
      div_add' _ _ _ hg_pos.ne', div_le_iff₀ hg_pos]
    linarith only [hkey]
  -- STEP (ii): T ≤ IyHi
  have hIyHi : (T : ℝ) ≤ IyHi x y := by
    obtain ⟨_, hUpTm⟩ := syr_iterate_good_bracket' x N ν (T - 1) hodd hgood (by omega : T - 1 ≤ ν)
    rw [hLval] at hUpTm
    have hnm : ¬ (syr^[T - 1] N ≤ ⌊x⌋₊) := by
      intro hle
      have hh : passTime ⌊x⌋₊ N ≤ T - 1 := Nat.sInf_le hle
      rw [← hTdef] at hh; omega
    have hprevnat : ⌊x⌋₊ < syr^[T - 1] N := Nat.lt_of_not_le hnm
    have hprevR : x < (syr^[T - 1] N : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (syr^[T - 1] N : ℝ) := by exact_mod_cast hprevnat
      linarith only [h1, h2]
    have h3Tm : (3 : ℝ) ^ (T - 1) ≤ x / 2 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : T - 1 ≤ ν)) h3ν
    have hmain'half : x / 2 < (3 / 4 : ℝ) ^ (T - 1) * (N : ℝ) * 2 ^ L := by
      linarith only [hprevR, hUpTm, h3Tm]
    have hloglt : Real.log (x / 2)
        < (T : ℝ) * Real.log (3 / 4) - Real.log (3 / 4) + Real.log (N : ℝ) + L * Real.log 2 := by
      have h := Real.log_lt_log (by linarith only [hxpos] : (0:ℝ) < x/2) hmain'half
      rw [hlogexp (T - 1) L] at h
      rw [Nat.cast_sub hT1, Nat.cast_one] at h
      nlinarith only [h]
    rw [Real.log_div hxpos.ne' (by norm_num : (2:ℝ) ≠ 0), ← hℓdef, hlog34] at hloglt
    have hkey2 : (T : ℝ) * Real.log (4 / 3) ≤ alpha * Real.log y - ℓ - s * Real.log (4 / 3) := by
      nlinarith only [hloglt, hlogNhi, hMargII]
    rw [IyHi, hsval, Real.log_div (Real.rpow_pos_of_pos hy0 alpha).ne' hxpos.ne',
      Real.log_rpow hy0, ← hℓdef, ← hLYdef, le_sub_iff_add_le, le_div_iff₀ hg_pos]
    nlinarith only [hkey2]
  -- CONCLUDE: T ∈ Iy x y, contradicting hTnotIy
  have hTin : T ∈ Iy x y :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hνdef]; omega), hIyLo, hIyHi⟩
  exact hTnotIy hTin

/-- Universal-cutoff form of `passtime_window_inner_atC` (X-chase). -/
theorem passtime_window_inner_atCX :
    ∀ x : ℝ, X_passtimeInner ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1)
          ≤ C_passtimeInner * (Real.log x) ^ (-c_passtimeInner) := by
  classical
  have hgoodwhp := approx_good_tuple_whp_atCX
  have hmass := passtime_edge_mass_atCX
  have hx3one := passtime_edge_of_good_atX.1
  have hincl := passtime_edge_of_good_atX.2
  set x1 : ℝ := X_goodTupleWhp with hx1def
  set x2 : ℝ := X_edgeMass with hx2def
  set x3 : ℝ := X_edgeOfGood with hx3def
  set C1 : ℝ := C_goodTupleDev with hC1def
  set C2 : ℝ := C_edgeMass with hC2def
  have hC1 : 0 < C1 := C_goodTupleDev_pos
  have hC2 : 0 < C2 := C_edgeMass_pos
  set c1 : ℝ := c_goodTupleDev with hc1def
  set c2 : ℝ := c_edgeMass with hc2def
  have hc1 : 0 < c1 := c_goodTupleDev_pos
  have hc2 : 0 < c2 := c_edgeMass_pos
  rw [show c_passtimeInner = min c1 c2 from rfl,
    show C_passtimeInner = C1 + C2 from rfl,
    show X_passtimeInner = max (max (max x1 x2) x3) (Real.exp 1) from rfl]
  intro x hx y hy
  have hx1 : x1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hxe
  -- `1 ≤ y^α` (log-uniform support needs the upper endpoint `≥ 1`)
  have hx1le : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    have hy1 : (1 : ℝ) ≤ y := by
      rcases hy with h | h <;> rw [h] <;>
        · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
          exact Real.rpow_le_rpow (by norm_num) hx1le (by unfold alpha; positivity)
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  set P := logUnifOdd y (y ^ alpha) with hPdef
  -- the even set carries no `logUnifOdd`-mass
  have heven0 : P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) = 0 := by
    have hzero : ∀ a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) a = 0 := by
      intro a
      by_cases ha : P a = 0
      · rw [ha]; simp
      · have hmem : a ∈ P.support := ha
        have hodd : a % 2 = 1 := (logUnifOdd_support_le hyα1 hmem).1
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hodd)]; ring
    show ∑' a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 a = 0
    simp_rw [hzero]; exact tsum_zero
  -- the "bad" set: not a good tuple, or in the edge window
  set Sgood : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} with hSgood
  set T : Set ℕ := {N | N ∈ Sgood ∨ N ∈ Edge x y} with hT
  -- pointwise: the target event is dominated by `¬odd ∪ T`
  have hpwUT : ∀ N, Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} (1 : ℕ → ℝ) N
      ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 N + Set.indicator T 1 N := by
    intro N
    have h0odd : (0 : ℝ) ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h0T : (0 : ℝ) ≤ Set.indicator T (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hU : N ∈ {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y}
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      by_cases hodd : N % 2 = 1
      · have hNT : N ∈ T := by
          by_cases hg : goodTuple x (nZero x) (valVec N (nZero x))
          · exact Or.inr (hincl x hx3 y hy N hodd hg hU.1 hU.2)
          · exact Or.inl hg
        rw [Set.indicator_of_mem hNT, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N : ℕ | ¬ (N % 2 = 1)} from hodd), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hU]; linarith
  -- pointwise: `T` is dominated by `¬good ∪ Edge`
  have hpwT : ∀ N, Set.indicator T (1 : ℕ → ℝ) N
      ≤ Set.indicator Sgood 1 N + Set.indicator (Edge x y) 1 N := by
    intro N
    have h0g : (0 : ℝ) ≤ Set.indicator Sgood (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h0e : (0 : ℝ) ≤ Set.indicator (Edge x y) (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hNT : N ∈ T
    · rw [Set.indicator_of_mem hNT, Pi.one_apply]
      rcases hNT with hg | he
      · rw [Set.indicator_of_mem hg, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem he, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hNT]; linarith
  -- exponent-monotonicity closers
  have hmono1 : C1 * (Real.log x) ^ (-c1) ≤ C1 * (Real.log x) ^ (-(min c1 c2)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by simp [neg_le_neg_iff])) hC1.le
  have hmono2 : C2 * (Real.log x) ^ (-c2) ≤ C2 * (Real.log x) ^ (-(min c1 c2)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by simp [neg_le_neg_iff])) hC2.le
  calc P.expect (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1)
      ≤ P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) + P.expect (Set.indicator T 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpwUT
    _ = P.expect (Set.indicator T 1) := by rw [heven0]; ring
    _ ≤ P.expect (Set.indicator Sgood 1) + P.expect (Set.indicator (Edge x y) 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpwT
    _ ≤ C1 * (Real.log x) ^ (-c1) + C2 * (Real.log x) ^ (-c2) := by
        have hg := hgoodwhp x hx1 y hy
        have hm := hmass x hx2 y hy
        rw [← hPdef] at hg hm
        exact add_le_add hg hm
    _ ≤ C1 * (Real.log x) ^ (-(min c1 c2)) + C2 * (Real.log x) ^ (-(min c1 c2)) :=
        add_le_add hmono1 hmono2
    _ = (C1 + C2) * (Real.log x) ^ (-(min c1 c2)) := by ring

/-- Universal-cutoff form of `approx_passtime_window_atC` (X-chase). -/
theorem approx_passtime_window_atCX :
    ∀ x : ℝ, X_passtimeWindow ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)
          ≤ C_passtimeWindow * (Real.log x) ^ (-c_passtimeWindow) := by
  have hesc := first_passage_nonescape_atCX
  have hwin := passtime_window_inner_atCX
  set x₁ : ℝ := X_firstPassNonescape with hx₁def
  set x₂ : ℝ := X_passtimeInner with hx₂def
  set C₁ : ℝ := C_valSumGeom with hC1def
  set C₂ : ℝ := C_passtimeInner with hC2def
  have hC₁ : 0 < C₁ := C_valSumGeom_pos
  have hC₂ : 0 < C₂ := C_passtimeInner_pos
  set c₁ : ℝ := c_valSumTail with hc1def
  set c₂ : ℝ := c_passtimeInner with hc2def
  have hc₁ : 0 < c₁ := c_valSumTail_pos
  have hc₂ : 0 < c₂ := c_passtimeInner_pos
  rw [show c_passtimeWindow = min c₁ c₂ from rfl,
    show C_passtimeWindow = C₁ + C₂ from rfl,
    show X_passtimeWindow = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hpw : ∀ N, Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} (1 : ℕ → ℝ) N ≤
      Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1 N +
      Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N | ¬ passes ⌊x⌋₊ N} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      rcases Classical.em (passes ⌊x⌋₊ N) with hp | hp
      · have hq : passTime ⌊x⌋₊ N ∉ Iy x y := fun hq => hN ⟨hp, hq⟩
        have hmemT : N ∈ {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} := ⟨hp, hq⟩
        rw [Set.indicator_of_mem hmemT, Pi.one_apply]; linarith
      · have hmemS : N ∈ {N | ¬ passes ⌊x⌋₊ N} := hp
        rw [Set.indicator_of_mem hmemS, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hA : x ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    le_trans (escape_to_log hxe hc₁)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂)))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc (logUnifOdd y (y ^ alpha)).expect
          (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)
      ≤ (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          + (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpw
    _ ≤ C₁ * x ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hesc x hx1 y hy) (hwin x hx2 y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

open Classical in
/-- The bridge term for (5.8): the passage-location probability restricted to the good-tuple event
and partitioned by the passage time `T_x(N_y) = n` over the window `I_y` (5.9). -/
noncomputable def firstPassMid (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
        goodTuple x (nZero x) (valVec N (nZero x))} 1)

/-- Universal-cutoff form of `first_passage_window_reduce_atC` (X-chase). -/
theorem first_passage_window_reduce_atCX :
    ∀ x : ℝ, X_windowReduce ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
              - firstPassMid x E y|
            ≤ C_windowReduce * (Real.log x) ^ (-c_windowReduce) := by
  have hgood := approx_good_tuple_whp_atCX
  have hwin := approx_passtime_window_atCX
  set xg : ℝ := X_goodTupleWhp with hxgdef
  set xw : ℝ := X_passtimeWindow with hxwdef
  set Cg : ℝ := C_goodTupleDev with hCgdef
  set Cw : ℝ := C_passtimeWindow with hCwdef
  have hCg : 0 < Cg := C_goodTupleDev_pos
  have hCw : 0 < Cw := C_passtimeWindow_pos
  set cg : ℝ := c_goodTupleDev with hcgdef
  set cw : ℝ := c_passtimeWindow with hcwdef
  have hcg : 0 < cg := c_goodTupleDev_pos
  have hcw : 0 < cw := c_passtimeWindow_pos
  rw [show c_windowReduce = min cg cw from rfl,
    show C_windowReduce = Cg + Cw from rfl,
    show X_windowReduce = max (max xg xw) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hxg : xg ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxw : xw ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  classical
  set P := logUnifOdd y (y ^ alpha) with hP
  -- the big restricted event
  set Sbig : Set ℕ := {N | passTime ⌊x⌋₊ N ∈ Iy x y ∧ passLoc ⌊x⌋₊ N ∈ E ∧
    goodTuple x (nZero x) (valVec N (nZero x))} with hSbig
  have hsum : ∀ (V : Set ℕ), Summable fun a => (P a).toReal * Set.indicator V 1 a := by
    intro V
    have hsumP : Summable fun a => (P a).toReal := ENNReal.summable_toReal P.tsum_coe_ne_top
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) a))
      (fun a => ?_) hsumP
    rw [Set.indicator_apply]; split
    · simp
    · simp
  -- Step 1: firstPassMid = P.expect (ind Sbig)
  have hcollapse : ∀ a, Set.indicator Sbig (1 : ℕ → ℝ) a
      = ∑ n ∈ Iy x y, Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
          goodTuple x (nZero x) (valVec N (nZero x))} 1 a := by
    intro a
    by_cases hP2 : passLoc ⌊x⌋₊ a ∈ E ∧ goodTuple x (nZero x) (valVec a (nZero x))
    · by_cases hT : passTime ⌊x⌋₊ a ∈ Iy x y
      · rw [Set.indicator_of_mem (show a ∈ Sbig from ⟨hT, hP2.1, hP2.2⟩), Pi.one_apply]
        rw [Finset.sum_eq_single (passTime ⌊x⌋₊ a)]
        · rw [Set.indicator_of_mem (show a ∈ {N | passTime ⌊x⌋₊ N = passTime ⌊x⌋₊ a ∧
            passLoc ⌊x⌋₊ N ∈ E ∧ goodTuple x (nZero x) (valVec N (nZero x))} from
            ⟨rfl, hP2.1, hP2.2⟩), Pi.one_apply]
        · intro n _ hne
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_ofPred_eq]; rintro ⟨he, _, _⟩; exact hne he.symm
        · intro hna; exact absurd hT hna
      · rw [Set.indicator_of_notMem (show a ∉ Sbig from fun h => hT h.1)]
        symm
        apply Finset.sum_eq_zero
        intro n hn
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_ofPred_eq]; rintro ⟨he, _, _⟩; exact hT (he ▸ hn)
    · rw [Set.indicator_of_notMem (show a ∉ Sbig from fun h => hP2 ⟨h.2.1, h.2.2⟩)]
      symm
      apply Finset.sum_eq_zero
      intro n _
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]; rintro ⟨_, h2, h3⟩; exact hP2 ⟨h2, h3⟩
  have hmid : firstPassMid x E y = P.expect (Set.indicator Sbig 1) := by
    unfold firstPassMid PMF.expect
    rw [← hP]
    rw [← Summable.tsum_finsetSum (fun n _ => hsum _)]
    apply tsum_congr; intro a
    rw [hcollapse a, Finset.mul_sum]
  -- Step 2: pointwise domination indA ≤ ind Sbig + ind U23, ind U23 ≤ ind¬G + ind¬window
  set U23 : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∨
    ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} with hU23
  have hpw1 : ∀ N, Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} (1 : ℕ → ℝ) N ≤
      Set.indicator Sbig 1 N + Set.indicator U23 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator Sbig (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator U23 (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | passLoc ⌊x⌋₊ N ∈ E}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      by_cases hG : goodTuple x (nZero x) (valVec N (nZero x))
      · by_cases hT : passTime ⌊x⌋₊ N ∈ Iy x y
        · rw [Set.indicator_of_mem (show N ∈ Sbig from ⟨hT, hN, hG⟩), Pi.one_apply]; linarith
        · rw [Set.indicator_of_mem (show N ∈ U23 from Or.inr (fun h => hT h.2)), Pi.one_apply]
          linarith
      · rw [Set.indicator_of_mem (show N ∈ U23 from Or.inl hG), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hpw2 : ∀ N, Set.indicator U23 (1 : ℕ → ℝ) N ≤
      Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1 N +
      Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
      (1 : ℕ → ℝ) N := Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
      (1 : ℕ → ℝ) N := Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ U23
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      rcases hN with hg | hw
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from hg), Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
          from hw), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  -- combine
  have hAbound : P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
      ≤ P.expect (Set.indicator Sbig 1) + (P.expect (Set.indicator
          {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
        + P.expect (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)) := by
    refine le_trans (expect_le_add_of_indicator_le P _ Sbig U23 hpw1) ?_
    gcongr
    exact expect_le_add_of_indicator_le P U23 _ _ hpw2
  -- firstPassMid ≤ P.expect (indA)  (ind Sbig ≤ indA pointwise)
  have hsub : Sbig ⊆ {N | passLoc ⌊x⌋₊ N ∈ E} := fun a ha => ha.2.1
  have hmidle : firstPassMid x E y ≤ P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
    rw [hmid]
    unfold PMF.expect
    refine (hsum Sbig).tsum_le_tsum
      (fun a => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (hsum _)
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) a
  have hA : (Real.log x) ^ (-cg) ≤ (Real.log x) ^ (-(min cg cw)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left cg cw))
  have hB : (Real.log x) ^ (-cw) ≤ (Real.log x) ^ (-(min cg cw)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right cg cw))
  rw [abs_of_nonneg (by linarith [hmidle])]
  have hthis := hAbound
  rw [← hmid] at hthis
  calc P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) - firstPassMid x E y
      ≤ Cg * (Real.log x) ^ (-cg) + Cw * (Real.log x) ^ (-cw) := by
        linarith [hgood x hxg y hy, hwin x hxw y hy, hthis]
    _ ≤ Cg * (Real.log x) ^ (-(min cg cw)) + Cw * (Real.log x) ^ (-(min cg cw)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hCg.le) (mul_le_mul_of_nonneg_left hB hCw.le)
    _ = (Cg + Cw) * (Real.log x) ^ (-(min cg cw)) := by ring

open Classical in

noncomputable def steppedMid (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
        Eprime x E (syr^[n - mZero x] N)} 1)

open Classical in

theorem approxMainTerm_eq_steppedMid (x : ℝ) (E : Set ℕ) (y : ℝ)
    (hy1 : (1 : ℝ) ≤ y ^ alpha) :
    approxMainTerm x E y = steppedMid x E y := by
  classical
  unfold approxMainTerm steppedMid
  refine Finset.sum_congr rfl fun n _ => ?_
  set k := n - mZero x with hk
  set P := logUnifOdd y (y ^ alpha) with hP
  set S : Set ℕ := {N | goodTuple x k (valVec N k) ∧ Eprime x E (syr^[k] N)} with hS
  -- `P N = 0` for even `N` (log-uniform-odd support).
  have hPodd : ∀ N : ℕ, N % 2 ≠ 1 → P N = 0 := by
    intro N hN
    by_contra hne
    exact hN (logUnifOdd_support_le hy1 (hne : N ∈ P.support)).1
  -- any `P`-dominated nonneg sum is `≤ 1` (instance-agnostic in the summand shape).
  have hmass_le : ∀ g : ℕ → ℝ≥0∞, (∀ N, g N ≤ P N) → (∑' N, g N) ≤ 1 :=
    fun g hg => le_trans (tsum_le_tsum hg) (le_of_eq P.tsum_coe)
  -- The (5.18)/(5.19) forcing: any good `ā`, odd `M`, with the exact affine relation IS the diagonal.
  have hforce : ∀ (N : ℕ), N % 2 = 1 → ∀ (ā : Fin k → ℕ) (M : ℕ),
      goodTuple x k ā → Eprime x E M →
      3 ^ k * N = M * 2 ^ pre ā k + fnat k ā → ā = valVec N k ∧ M = syr^[k] N := by
    intro N hodd ā M hg hE' haff
    exact valVec_unique_of_affine N k hodd ā hg.1 M hE'.1 haff
  -- Per-`N` collapse of the `(ā,M)` double sum to the diagonal indicator.
  have hperN : ∀ N : ℕ,
      (∑' (ā : Fin k → ℕ), ∑' (M : ℕ),
        (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0))
      = (if N ∈ S then P N else 0) := by
    intro N
    by_cases hodd : N % 2 = 1
    · by_cases hNS : N ∈ S
      · have hazero : ∀ ā : Fin k → ℕ, ā ≠ valVec N k →
            (∑' M : ℕ, if goodTuple x k ā ∧ Eprime x E M
                ∧ 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) = 0 := by
          intro ā hā
          refine tsum_eq_zero_iff.mpr fun M => ite_eq_right ?_
          rintro ⟨hg, hE', haff⟩
          exact hā (hforce N hodd ā M hg hE' haff).1
        have hMzero : ∀ M : ℕ, M ≠ syr^[k] N →
            (if goodTuple x k (valVec N k) ∧ Eprime x E M
                ∧ 3 ^ k * N = M * 2 ^ pre (valVec N k) k + fnat k (valVec N k) then P N else 0) = 0 := by
          intro M hM
          refine ite_eq_right ?_
          rintro ⟨hg, hE', haff⟩
          exact hM (hforce N hodd (valVec N k) M hg hE' haff).2
        have hcond : goodTuple x k (valVec N k) ∧ Eprime x E (syr^[k] N) ∧
            3 ^ k * N = syr^[k] N * 2 ^ pre (valVec N k) k + fnat k (valVec N k) :=
          ⟨hNS.1, hNS.2, by
            rw [Nat.mul_comm (syr^[k] N) (2 ^ pre (valVec N k) k)]
            exact (syr_iterate_key N k hodd).symm⟩
        rw [ite_eq_left hNS, tsum_eq_single (valVec N k) hazero,
          tsum_eq_single (syr^[k] N) hMzero, ite_eq_left hcond]
      · rw [ite_eq_right hNS]
        refine tsum_eq_zero_iff.mpr fun ā => tsum_eq_zero_iff.mpr fun M => ite_eq_right ?_
        rintro ⟨hg, hE', haff⟩
        obtain ⟨hāeq, hMeq⟩ := hforce N hodd ā M hg hE' haff
        subst hāeq; subst hMeq
        exact hNS ⟨hg, hE'⟩
    · rw [hPodd N hodd]; simp
  -- `if C then (∑' N …) else 0 = ∑' N, if C ∧ … else 0`, to expose the `N`-sum.
  have hEq : ∀ (ā : Fin k → ℕ) (M : ℕ),
      (if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) else 0)
      = ∑' N, (if goodTuple x k ā ∧ Eprime x E M
          ∧ 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) := by
    intro ā M
    by_cases hC : goodTuple x k ā ∧ Eprime x E M
    · rw [ite_eq_left hC]; exact tsum_congr fun N => by simp only [hC, true_and]
    · rw [ite_eq_right hC]
      exact (tsum_eq_zero_iff.mpr fun N => ite_eq_right fun ⟨hg, hE', _⟩ => hC ⟨hg, hE'⟩).symm
  -- The ℝ≥0∞ core identity.
  have hcore : (∑' (ā : Fin k → ℕ), ∑' (M : ℕ),
        (if goodTuple x k ā ∧ Eprime x E M then
          (∑' N, if 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) else 0))
      = ∑' N, (if N ∈ S then P N else 0) := by
    simp_rw [hEq]
    rw [show (∑' (ā : Fin k → ℕ), ∑' (M : ℕ), ∑' N,
          (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0))
        = ∑' (ā : Fin k → ℕ), ∑' N, ∑' (M : ℕ),
          (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0)
        from tsum_congr fun ā => tsum_comm]
    rw [tsum_comm]
    exact tsum_congr fun N => hperN N
  -- finiteness for the `.toReal` pulls
  have hFfin : ∀ (ā : Fin k → ℕ) (M : ℕ),
      (if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) else 0) ≠ ⊤ := by
    intro ā M; split
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (hmass_le _ fun N => by split <;> first | exact le_rfl | exact zero_le)
    · simp
  have hGfin : ∀ ā : Fin k → ℕ,
      (∑' (M : ℕ), if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) else 0) ≠ ⊤ := by
    intro ā
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (∑' (M : ℕ), if goodTuple x k ā ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N = M * 2 ^ pre ā k + fnat k ā then P N else 0) else 0)
          ≤ ∑' (ā' : Fin k → ℕ), ∑' (M : ℕ), if goodTuple x k ā' ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N = M * 2 ^ pre ā' k + fnat k ā' then P N else 0) else 0 :=
            le_tsum (fun ā' : Fin k → ℕ => ∑' (M : ℕ), if goodTuple x k ā' ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N = M * 2 ^ pre ā' k + fnat k ā' then P N else 0) else 0) ā
      _ = ∑' N, (if N ∈ S then P N else 0) := hcore
      _ ≤ 1 := hmass_le _ fun N => by split <;> first | exact le_rfl | exact zero_le
  -- local `expect → sum` over the concrete `S` (so the `N ∈ S` decidability instance matches `hcore`).
  have hexp : P.expect (Set.indicator S 1) = (∑' N, if N ∈ S then P N else 0).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun N => by split; exacts [PMF.apply_ne_top _ _, by simp])]
    unfold PMF.expect
    refine tsum_congr fun N => ?_
    by_cases h : N ∈ S <;> simp [h]
  -- assemble: rewrite the diagonal mass to the double sum, then pull `.toReal` termwise.
  rw [hexp, ← hcore, ENNReal.tsum_toReal_eq hGfin]
  refine tsum_congr fun ā => ?_
  rw [ENNReal.tsum_toReal_eq (hFfin ā)]
  refine tsum_congr fun M => ?_
  split <;> simp

open Classical in

theorem steppedMid_le_approxMainTerm (x : ℝ) (E : Set ℕ) (y : ℝ)
    (hy1 : (1 : ℝ) ≤ y ^ alpha) :
    steppedMid x E y ≤ approxMainTerm x E y :=
  le_of_eq (approxMainTerm_eq_steppedMid x E y hy1).symm

theorem good_nested {x : ℝ} {N n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (hg : goodTuple x n₂ (valVec N n₂)) : goodTuple x n₁ (valVec N n₁) := by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · exact hg.1 ⟨(i : ℕ), lt_of_lt_of_le i.isLt hn⟩
  · have hk2 : k ≤ n₂ := le_trans hk hn
    have h := hg.2 k hk2
    rw [pre_valVec hk2] at h
    rwa [pre_valVec hk]

theorem stepback_passage_scale_atX :
    1 ≤ X_stepbackScale ∧ ∀ x : ℝ, X_stepbackScale ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ N : ℕ, N % 2 = 1 → passTime ⌊x⌋₊ N = n →
          goodTuple x (nZero x) (valVec N (nZero x)) →
            (3 / 8) * x * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) ≤ (3 / 4 : ℝ) ^ n * (N : ℝ) ∧
              (3 / 4 : ℝ) ^ n * (N : ℝ) ≤ 3 * x * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := by
  have hmz := mZero_le_of_mem_Iy_atX.2
  set xmz : ℝ := X_mZeroIy with hxmzdef
  rw [show X_stepbackScale = max xmz (Real.exp 100000) from rfl]
  refine ⟨le_max_of_le_right (Real.one_le_exp (by norm_num)),
    fun x hx y hy n hn N hodd hT hgood => ?_⟩
  have hxmz : xmz ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp 100000 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxexp
  have hxpos : (0 : ℝ) < x := by linarith
  have hLbig : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxexp
  -- positivity of the slack factors
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hcancel : (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hcancel2 : (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  -- index facts
  obtain ⟨hm1, hmn⟩ := hmz x hxmz y hy n hn
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hn_le_n0 : n ≤ nZero x := mem_Iy_le_nZero hn
  have hn1_le_n0 : n - 1 ≤ nZero x := le_trans (Nat.sub_le n 1) hn_le_n0
  -- passes N (from T_x N = n ≥ 1)
  have hpass : passes ⌊x⌋₊ N := by
    by_contra hnp
    have hempty : {k | syr^[k] N ≤ ⌊x⌋₊} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => hnp ⟨k, hk⟩
    have hz : passTime ⌊x⌋₊ N = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  have hne : {k | syr^[k] N ≤ ⌊x⌋₊}.Nonempty := hpass
  have hTs : sInf {k | syr^[k] N ≤ ⌊x⌋₊} = n := hT
  -- passage: Syr^n N ≤ ⌊x⌋ and ⌊x⌋ < Syr^{n−1}N
  have hpassmem : syr^[n] N ≤ ⌊x⌋₊ := by
    have h := Nat.sInf_mem hne; rw [hTs] at h; exact h
  have hmin : ⌊x⌋₊ < syr^[n - 1] N := by
    by_contra hle
    push Not at hle
    have hmem : n - 1 ∈ {k | syr^[k] N ≤ ⌊x⌋₊} := hle
    have hle' : sInf {k | syr^[k] N ≤ ⌊x⌋₊} ≤ n - 1 := Nat.sInf_le hmem
    rw [hTs] at hle'; omega
  -- good bracket at n and n−1
  obtain ⟨hbn_lo, _hbn_hi⟩ := syr_iterate_good_bracket' x N (nZero x) n hodd hgood hn_le_n0
  obtain ⟨_hbn1_lo, hbn1_hi⟩ := syr_iterate_good_bracket' x N (nZero x) (n - 1) hodd hgood hn1_le_n0
  -- pow split for the n−1 bracket
  have hpow1 : (3 / 4 : ℝ) ^ (n - 1) = (4 / 3) * (3 / 4) ^ n := by
    have h := pow_stepback_eq (m := 1) (n := n) hn1; rwa [pow_one] at h
  rw [hpow1] at hbn1_hi
  -- x < Syr^{n−1}N
  have hx_lt : x < (syr^[n - 1] N : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (syr^[n - 1] N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmin
    linarith
  -- 3^{n−1} ≤ x/2
  have h3half : (3 : ℝ) ^ (n - 1) ≤ x / 2 := by
    have hmono : (3 : ℝ) ^ (n - 1) ≤ (3 : ℝ) ^ nZero x := pow_le_pow_right₀ (by norm_num) hn1_le_n0
    have hx15 : (3 : ℝ) ^ nZero x ≤ x ^ ((1 : ℝ) / 5) := three_pow_nZero_le hx1
    have hx15half : x ^ ((1 : ℝ) / 5) ≤ x / 2 := by
      have hxd : (0 : ℝ) < x / 2 := by linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos hxpos _), ← Real.exp_log hxd]
      apply Real.exp_le_exp.mpr
      rw [Real.log_rpow hxpos, Real.log_div (ne_of_gt hxpos) (by norm_num)]
      have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith [hLbig, hlog2le1]
    linarith
  refine ⟨?_, ?_⟩
  · -- lower: (3/8)·x·2^{−L^{0.6}} ≤ (3/4)^n·N
    have hge2 : (3 / 8) * x ≤ (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := by
      have hxlt2 := lt_of_lt_of_le hx_lt hbn1_hi
      nlinarith [hxlt2, h3half]
    have keyL : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ))
        * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) = (3 / 4 : ℝ) ^ n * N := by
      rw [mul_assoc, hcancel2, mul_one]
    have hfin := mul_le_mul_of_nonneg_right hge2 hsn_pos.le
    rw [keyL] at hfin
    exact hfin
  · -- upper: (3/4)^n·N ≤ 3·x·2^{L^{0.6}}; the subtracted offset costs the extra `3^n ≤ 3x/2`
    have hfloorx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hsyr : (syr^[n] N : ℝ) ≤ x := le_trans (by exact_mod_cast hpassmem) hfloorx
    have h3n : (3 : ℝ) ^ n = 3 ^ (n - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hup1 : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) ≤ 3 * x := by
      linarith [hbn_lo, hsyr, h3n, h3half]
    have key : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))
        * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) = (3 / 4 : ℝ) ^ n * N := by
      rw [mul_assoc, hcancel, mul_one]
    have hup2 := mul_le_mul_of_nonneg_right hup1 hs_pos.le
    rw [key] at hup2
    exact hup2

/-- **Slack with room for the subtracted offset.** For `log x ≥ 100000`, the window
`exp(±log^{0.7} x)` absorbs `2^{±2 log^{0.6} x}` together with the constants and the tiny
power `x^{1/5}` that the one-sided `3n-1` orbit bracket produces. -/
theorem slack_minus_at {x : ℝ} (hxexp : Real.exp 100000 ≤ x) :
    3 * (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ)) + 1 ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) ∧
    2 * Real.exp (-(Real.log x ^ (0.7 : ℝ)))
      ≤ (3 / 8) * (2 : ℝ) ^ (-(2 * Real.log x ^ (0.6 : ℝ))) ∧
    x ^ ((1 : ℝ) / 5) ≤ x * Real.exp (-(Real.log x ^ (0.7 : ℝ))) := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxexp
  have hLbig : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxexp
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hL01 : (3 : ℝ) ≤ Real.log x ^ (0.1 : ℝ) := by
    have h3 : ((59049 : ℝ)) ^ ((0.1 : ℝ)) = 3 := by
      rw [show (59049 : ℝ) = (3 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (3 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show ((10 : ℕ) : ℝ) * (0.1 : ℝ) = 1 by push_cast; norm_num, Real.rpow_one]
    have h := Real.rpow_le_rpow (by norm_num) (by linarith : (59049 : ℝ) ≤ Real.log x)
      (by norm_num : (0 : ℝ) ≤ (0.1 : ℝ))
    rwa [h3] at h
  have hL03 : (2 : ℝ) ≤ Real.log x ^ (0.3 : ℝ) := by
    have h8 : ((1024 : ℝ)) ^ ((0.3 : ℝ)) = 8 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((10 : ℕ) : ℝ) * (0.3 : ℝ) = ((3 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast]
      norm_num
    have h := Real.rpow_le_rpow (by norm_num) (by linarith : (1024 : ℝ) ≤ Real.log x)
      (by norm_num : (0 : ℝ) ≤ (0.3 : ℝ))
    rw [h8] at h
    linarith
  have hL06two : (2 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := by
    have h64 : ((1024 : ℝ)) ^ ((0.6 : ℝ)) = 64 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((10 : ℕ) : ℝ) * (0.6 : ℝ) = ((6 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast]
      norm_num
    have h := Real.rpow_le_rpow (by norm_num) (by linarith : (1024 : ℝ) ≤ Real.log x)
      (by norm_num : (0 : ℝ) ≤ (0.6 : ℝ))
    rw [h64] at h
    linarith
  have ht6nn : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht7nn : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hsplit76 : Real.log x ^ (0.1 : ℝ) * Real.log x ^ (0.6 : ℝ) = Real.log x ^ (0.7 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hsplit73 : Real.log x ^ (0.7 : ℝ) * Real.log x ^ (0.3 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hLpos, show (0.7 : ℝ) + 0.3 = 1 by norm_num, Real.rpow_one]
  have hsk2 : 2 * Real.log 2 * Real.log x ^ (0.6 : ℝ) + 2 ≤ Real.log x ^ (0.7 : ℝ) := by
    rw [← hsplit76]
    nlinarith [mul_le_mul_of_nonneg_right hL01 ht6nn,
      mul_nonneg ht6nn (sub_nonneg.mpr hlog2le1)]
  have hL07half : Real.log x ^ (0.7 : ℝ) ≤ Real.log x / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL03 ht7nn, hsplit73]
  have hexp2 : (16 / 3 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.5 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have hpow_exp : (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ))
      = Real.exp (2 * Real.log 2 * Real.log x ^ (0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  have hpown_exp : (2 : ℝ) ^ (-(2 * Real.log x ^ (0.6 : ℝ)))
      = Real.exp (-(2 * Real.log 2 * Real.log x ^ (0.6 : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpow_exp]
    have hE1 : (1 : ℝ) ≤ Real.exp (2 * Real.log 2 * Real.log x ^ (0.6 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by norm_num))) ht6nn)
    have hE2 : Real.exp (2 * Real.log 2 * Real.log x ^ (0.6 : ℝ)) * Real.exp 2
        ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsk2
    have hE3 := mul_le_mul_of_nonneg_left hexp2
      (Real.exp_pos (2 * Real.log 2 * Real.log x ^ (0.6 : ℝ))).le
    linarith [hE1, hE2, hE3]
  · rw [hpown_exp]
    have hE2 : Real.exp (-(Real.log x ^ (0.7 : ℝ))) * Real.exp 2
        ≤ Real.exp (-(2 * Real.log 2 * Real.log x ^ (0.6 : ℝ))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hsk2])
    have hE3 := mul_le_mul_of_nonneg_left hexp2
      (Real.exp_pos (-(Real.log x ^ (0.7 : ℝ)))).le
    linarith [hE2, hE3]
  · have hxe : x * Real.exp (-(Real.log x ^ (0.7 : ℝ)))
        = Real.exp (Real.log x - Real.log x ^ (0.7 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hxpos]
    rw [hxe, Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.mpr (by linarith [hL07half, hLpos])

theorem stepback_size_window_atX :
    1 ≤ X_stepbackSize ∧ ∀ x : ℝ, X_stepbackSize ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ N : ℕ, N % 2 = 1 → passTime ⌊x⌋₊ N = n →
          goodTuple x (nZero x) (valVec N (nZero x)) →
            Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x
                ≤ (syr^[n - mZero x] N : ℝ) ∧
              (syr^[n - mZero x] N : ℝ)
                ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
  have hxps1 := stepback_passage_scale_atX.1
  have hscale := stepback_passage_scale_atX.2
  have hmz := mZero_le_of_mem_Iy_atX.2
  set xps : ℝ := X_stepbackScale with hxpsdef
  set xsk : ℝ := X_slackKey with hxskdef
  set xmz : ℝ := X_mZeroIy with hxmzdef
  rw [show X_stepbackSize = max (max xps xsk) xmz from rfl]
  refine ⟨le_max_of_le_left (le_max_of_le_left hxps1),
    fun x hx y hy n hn N hodd hT hgood => ?_⟩
  have hxps : xps ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxmz : xmz ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans hxps1 hxps
  have hxpos : (0 : ℝ) < x := by linarith
  have hxexp : Real.exp 100000 ≤ x := by
    have h : Real.exp 100000 ≤ xps := by
      rw [hxpsdef]
      exact le_max_right _ _
    exact h.trans hxps
  obtain ⟨hSU0, hSL0, hx15e⟩ := slack_minus_at hxexp
  -- positivity of the slack factors
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hQpos : (0 : ℝ) < (4 / 3 : ℝ) ^ mZero x := by positivity
  have hQ1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ mZero x := one_le_pow₀ (by norm_num)
  -- interval facts
  obtain ⟨_, hmn⟩ := hmz x hxmz y hy n hn
  have hk : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  -- good bracket at k = n − m₀, rewritten via the (3/4)^{n−m₀} split
  obtain ⟨hbr_lo, hbr_hi⟩ := syr_iterate_good_bracket' x N (nZero x) (n - mZero x) hodd hgood hk
  rw [pow_stepback_eq hmn] at hbr_lo hbr_hi
  -- passage scale
  obtain ⟨hsc_lo, hsc_hi⟩ := hscale x hxps y hy n hn N hodd hT hgood
  -- 3^{n−m₀} ≤ (4/3)^{m₀}·x
  have h3k : (3 : ℝ) ^ (n - mZero x) ≤ (4 / 3 : ℝ) ^ mZero x * x := by
    have hmono : (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x :=
      pow_le_pow_right₀ (by norm_num) hk
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
      rwa [Real.rpow_one] at this
    have hxle : x ≤ (4 / 3 : ℝ) ^ mZero x * x := by nlinarith [hQ1, hxpos]
    calc (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x := hmono
      _ ≤ x ^ ((1 : ℝ) / 5) := three_pow_nZero_le hx1
      _ ≤ x := hx15
      _ ≤ (4 / 3 : ℝ) ^ mZero x * x := hxle
  -- square identities for the slack factors
  have hss : (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ))
      = (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hssn : (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))
      = (2 : ℝ) ^ (-(2 * Real.log x ^ (0.6 : ℝ))) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- slack lemmas, folded to the squared factors, with room for the subtracted offset
  have hSU : 3 * ((2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ))) + 1
      ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) := by
    rw [hss]; exact hSU0
  have hSL : 2 * Real.exp (-(Real.log x ^ (0.7 : ℝ)))
      ≤ (3 / 8) * ((2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))) := by
    rw [hssn]; exact hSL0
  -- the subtracted offset is below one unit of the lower window
  have hT3 : (3 : ℝ) ^ (n - mZero x)
      ≤ (4 / 3 : ℝ) ^ mZero x * x * Real.exp (-(Real.log x ^ (0.7 : ℝ))) := by
    have hmono : (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x :=
      pow_le_pow_right₀ (by norm_num) hk
    have hpe : (0 : ℝ) < x * Real.exp (-(Real.log x ^ (0.7 : ℝ))) :=
      mul_pos hxpos (Real.exp_pos _)
    calc (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x := hmono
      _ ≤ x ^ ((1 : ℝ) / 5) := three_pow_nZero_le hx1
      _ ≤ x * Real.exp (-(Real.log x ^ (0.7 : ℝ))) := hx15e
      _ ≤ (4 / 3 : ℝ) ^ mZero x * x * Real.exp (-(Real.log x ^ (0.7 : ℝ))) := by
          linarith only [mul_le_mul_of_nonneg_right hQ1 hpe.le]
  refine ⟨?_, ?_⟩
  · -- lower
    have hC := mul_nonneg (mul_nonneg hQpos.le hsn_pos.le) (sub_nonneg.mpr hsc_lo)
    have hD := mul_nonneg (mul_nonneg hQpos.le hxpos.le) (sub_nonneg.mpr hSL)
    linarith [hbr_lo, hC, hD, hT3]
  · -- upper
    have hA := mul_nonneg (mul_nonneg hQpos.le hs_pos.le) (sub_nonneg.mpr hsc_hi)
    have hB := mul_nonneg (mul_nonneg hQpos.le hxpos.le) (sub_nonneg.mpr hSU)
    linarith [hbr_hi, hA, hB, h3k]

open Classical in

theorem firstPassMid_le_steppedMid_atX :
    1 ≤ X_fpmLeStepped ∧ ∀ x : ℝ, X_fpmLeStepped ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          firstPassMid x E y ≤ steppedMid x E y := by
  have hxw1 := stepback_size_window_atX.1
  have hwin := stepback_size_window_atX.2
  have hint := mZero_le_of_mem_Iy_atX.2
  set xw : ℝ := X_stepbackSize with hxwdef
  set xi : ℝ := X_mZeroIy with hxidef
  rw [show X_fpmLeStepped = max xw xi from rfl]
  refine ⟨le_max_of_le_left hxw1, fun x hx E hE y hy => ?_⟩
  have hxw : xw ≤ x := le_trans (le_max_left _ _) hx
  have hxi : xi ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans hxw1 hxw
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h
    · rw [h]; exact Real.one_le_rpow hx1 (by unfold alpha; norm_num)
    · rw [h]; exact Real.one_le_rpow hx1 (by positivity)
  have hy1 : (1 : ℝ) ≤ y ^ alpha := Real.one_le_rpow hyge1 (by unfold alpha; norm_num)
  unfold firstPassMid steppedMid
  refine Finset.sum_le_sum (fun n hn => ?_)
  refine expect_mono_on_support (logUnifOdd y (y ^ alpha)) _ _ (fun N hNsupp hNS => ?_)
  obtain ⟨hT, hL, hG⟩ := hNS
  have hNodd : N % 2 = 1 := (logUnifOdd_support_le hy1 hNsupp).1
  obtain ⟨hm1, hmn⟩ := hint x hxi y hy n hn
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hpass : passes ⌊x⌋₊ N := by
    by_contra hnp
    have hempty : {k | syr^[k] N ≤ ⌊x⌋₊} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => hnp ⟨k, hk⟩
    have hz : passTime ⌊x⌋₊ N = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  have hk : n - mZero x ≤ passTime ⌊x⌋₊ N := by rw [hT]; omega
  obtain ⟨_hpassM, hTM, hLM⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hk
  have hGnest : goodTuple x (n - mZero x) (valVec N (n - mZero x)) :=
    good_nested (le_trans (Nat.sub_le n (mZero x)) (mem_Iy_le_nZero hn)) hG
  refine ⟨hGnest, syr_iterate_odd N (n - mZero x) hNodd, ?_, ?_, ?_, ?_⟩
  · rw [hTM, hT]; omega
  · rw [hLM]; exact hL
  · exact (hwin x hxw y hy n hn N hNodd hT hG).1
  · exact (hwin x hxw y hy n hn N hNodd hT hG).2

theorem eprime_forces_passTime {x : ℝ} {E : Set ℕ} {N n : ℕ}
    (hpass : passes ⌊x⌋₊ N) (hk : n - mZero x ≤ passTime ⌊x⌋₊ N) (hmn : mZero x ≤ n)
    (hE : Eprime x E (syr^[n - mZero x] N)) : passTime ⌊x⌋₊ N = n := by
  obtain ⟨_, hTM, _⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hk
  have hEm : passTime ⌊x⌋₊ (syr^[n - mZero x] N) = mZero x := hE.2.1
  rw [hTM] at hEm
  omega

/-- `Eprime` at a step-back time forces the base point to pass (given `1 ≤ m₀`): `E'` pins the
first-passage time of `Syr^{k}N` to `m₀ ≥ 1`, so `Syr^{k}N` — hence `N` itself — reaches `≤ ⌊x⌋`. -/
theorem passes_of_eprime {x : ℝ} {E : Set ℕ} {N k : ℕ} (hm : 1 ≤ mZero x)
    (hE : Eprime x E (syr^[k] N)) : passes ⌊x⌋₊ N := by
  have hT : passTime ⌊x⌋₊ (syr^[k] N) = mZero x := hE.2.1
  have hpassM : passes ⌊x⌋₊ (syr^[k] N) := by
    by_contra hnp
    have hempty : {j | syr^[j] (syr^[k] N) ≤ ⌊x⌋₊} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => hnp ⟨j, hj⟩
    have hz : passTime ⌊x⌋₊ (syr^[k] N) = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  obtain ⟨j, hj⟩ := hpassM
  exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

/-- The early-return size contradiction with the room for the subtracted offset that the
`3n-1` lower bracket needs, at the unchanged cutoff. -/
theorem earlyReturn_size_contra_minus_atX : ∀ x : ℝ, X_earlyReturnSize ≤ x →
    (3 / 4 : ℝ) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ))
        + x ^ ((1 : ℝ) / 5)
      < Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x := by
  have hβpos : (0 : ℝ) < (alpha - 1) / 100 := by unfold alpha; norm_num
  have hlg43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlg2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlg2le1 : Real.log 2 ≤ 1 := by
    have : Real.log 2 ≤ Real.log (Real.exp 1) :=
      Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  have hlg43le1 : Real.log (4 / 3) ≤ 1 := by
    have : Real.log (4 / 3) ≤ Real.log (Real.exp 1) :=
      Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  set θ := 5 / ((alpha - 1) / 100 * Real.log (4 / 3)) with hθdef
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  rw [show X_earlyReturnSize = Real.exp (max 1 ((θ + 1) ^ (10 / 3 : ℝ))) from rfl]
  intro x hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (Real.one_le_exp_iff.mpr (le_trans zero_le_one (le_max_left _ _))) hx
  have hLge : max 1 ((θ + 1) ^ (10 / 3 : ℝ)) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hLpos : (0 : ℝ) < Real.log x := lt_of_lt_of_le zero_lt_one hL1
  have hθ5 : (5 : ℝ) ≤ θ := by
    have hd : (0 : ℝ) < (alpha - 1) / 100 * Real.log (4 / 3) := by positivity
    have hd1 : (alpha - 1) / 100 * Real.log (4 / 3) ≤ 1 := by
      have ha : (alpha - 1) / 100 ≤ 1 := by unfold alpha; norm_num
      nlinarith [hlg43pos, hβpos]
    rw [hθdef, le_div_iff₀ hd]
    linarith
  have hL6 : (6 : ℝ) ≤ Real.log x := by
    have h1 : (θ + 1) ^ (1 : ℝ) ≤ (θ + 1) ^ (10 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith [le_trans (le_max_right _ _) hLge]
  set L06 := Real.log x ^ (0.6 : ℝ) with hL06def
  set L07 := Real.log x ^ (0.7 : ℝ) with hL07def
  have hL07pos : (0 : ℝ) < L07 := Real.rpow_pos_of_pos hLpos _
  have h1L07 : (1 : ℝ) ≤ L07 := Real.one_le_rpow hL1 (by norm_num)
  have hL06nn : (0 : ℝ) ≤ L06 := (Real.rpow_pos_of_pos hLpos _).le
  have hL0607 : L06 ≤ L07 := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hm0R : (alpha - 1) / 100 * Real.log x - 1 < (mZero x : ℝ) := by
    have h := Nat.lt_floor_add_one ((alpha - 1) / 100 * Real.log x)
    have heq : (mZero x : ℝ) = (⌊(alpha - 1) / 100 * Real.log x⌋₊ : ℝ) := rfl
    rw [heq]; linarith
  have h43m0 : Real.exp (Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1))
      ≤ (4 / 3 : ℝ) ^ mZero x := by
    rw [← Real.rpow_natCast (4 / 3 : ℝ) (mZero x),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4 / 3) hm0R.le
  -- master polynomial inequality: sublinear LHS < linear RHS
  have hmaster : Real.log 2 + 2 * L06 * Real.log 2 + L07 + Real.log (4 / 3)
      < (alpha - 1) / 100 * Real.log (4 / 3) * Real.log x := by
    have hupper : Real.log 2 + 2 * L06 * Real.log 2 + L07 + Real.log (4 / 3) ≤ 5 * L07 := by
      nlinarith [hlg2le1, hlg43le1, hL0607, h1L07, hL06nn, hlg2pos.le,
        mul_le_mul_of_nonneg_left hlg2le1 hL06nn]
    have hL03 : θ < Real.log x ^ (0.3 : ℝ) := by
      have hpow : ((θ + 1) ^ (10 / 3 : ℝ)) ^ (0.3 : ℝ) = θ + 1 := by
        rw [← Real.rpow_mul (by positivity), show (10 / 3 : ℝ) * 0.3 = 1 by norm_num, Real.rpow_one]
      have hmono : ((θ + 1) ^ (10 / 3 : ℝ)) ^ (0.3 : ℝ) ≤ Real.log x ^ (0.3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hLge) (by norm_num)
      rw [hpow] at hmono; linarith
    have hLsplit : L07 * Real.log x ^ (0.3 : ℝ) = Real.log x := by
      rw [hL07def, ← Real.rpow_add hLpos, show (0.7 : ℝ) + 0.3 = 1 by norm_num, Real.rpow_one]
    have hkey : θ * ((alpha - 1) / 100 * Real.log (4 / 3)) = 5 := by
      rw [hθdef]; exact div_mul_cancel₀ 5 (by positivity)
    have hstepb : 5 * L07 < (alpha - 1) / 100 * Real.log (4 / 3) * Real.log x := by
      have hpos : (0 : ℝ) < (alpha - 1) / 100 * Real.log (4 / 3) := by positivity
      have h5 : 5 < Real.log x ^ (0.3 : ℝ) * ((alpha - 1) / 100 * Real.log (4 / 3)) := by
        nlinarith [mul_lt_mul_of_pos_right hL03 hpos, hkey]
      rw [← hLsplit]
      nlinarith [mul_lt_mul_of_pos_right h5 hL07pos]
    linarith [hupper, hstepb]
  -- exp conversions
  have hxexp : x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
  have hLHS : (3 / 4 : ℝ) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5)
      ≤ Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * L06) := Real.rpow_pos_of_pos (by norm_num) _
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * L06) := Real.one_le_rpow (by norm_num) (by positivity)
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x / 3 := by
      have hxd : (0 : ℝ) < x / 3 := by linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos hxpos _), ← Real.exp_log hxd]
      apply Real.exp_le_exp.mpr
      rw [Real.log_rpow hxpos, Real.log_div (ne_of_gt hxpos) (by norm_num)]
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      linarith [hL6, hlog3]
    have hx15nn : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := (Real.rpow_pos_of_pos hxpos _).le
    have hstep1 : (3 / 4 : ℝ) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * L06)
          + x ^ ((1 : ℝ) / 5)
        ≤ 2 * x * (2 : ℝ) ^ (2 * L06) := by
      have hsum : x + x ^ ((1 : ℝ) / 5) ≤ 4 / 3 * x := by linarith
      have hA : (3 / 4 : ℝ) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * L06)
          ≤ x * (2 : ℝ) ^ (2 * L06) := by
        have h := mul_le_mul_of_nonneg_right hsum h2pos.le
        linarith [h]
      have hxx : x ^ ((1 : ℝ) / 5) ≤ x * (2 : ℝ) ^ (2 * L06) :=
        le_trans (by linarith) (le_mul_of_one_le_right hxpos.le h2ge1)
      linarith [hA, hxx]
    have hexpeq : 2 * x * (2 : ℝ) ^ (2 * L06)
        = Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by
      have ha : (2 : ℝ) * (2 : ℝ) ^ (2 * L06) = (2 : ℝ) ^ (1 + 2 * L06) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      calc 2 * x * (2 : ℝ) ^ (2 * L06)
          = x * ((2 : ℝ) * (2 : ℝ) ^ (2 * L06)) := by ring
        _ = x * (2 : ℝ) ^ (1 + 2 * L06) := by rw [ha]
        _ = Real.exp (Real.log x) * Real.exp (Real.log 2 * (1 + 2 * L06)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hxexp]
        _ = Real.exp (Real.log x + Real.log 2 * (1 + 2 * L06)) := (Real.exp_add _ _).symm
        _ = Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by congr 1; ring
    exact le_trans hstep1 hexpeq.le
  have hRHS : Real.exp (Real.log x + Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1) - L07)
      ≤ Real.exp (-L07) * (4 / 3 : ℝ) ^ mZero x * x := by
    have key : Real.exp (-L07)
          * Real.exp (Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1))
          * Real.exp (Real.log x)
        = Real.exp (Real.log x + Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1) - L07) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← key]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h43m0 (Real.exp_pos _).le) hxexp.ge
      (Real.exp_pos _).le (by positivity)
  refine lt_of_le_of_lt hLHS (lt_of_lt_of_le ?_ hRHS)
  rw [Real.exp_lt_exp]
  nlinarith [hmaster]

/-- Universal-cutoff form of `reverse_early_return_whp_atC` (X-chase). -/
theorem reverse_early_return_whp_atCX :
    ∀ x : ℝ, X_earlyReturn ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          ∑ n ∈ Iy x y, (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
                passTime ⌊x⌋₊ N < n - mZero x} 1)
            ≤ 1 * (Real.log x) ^ (-c_earlyReturn) := by
  have hsize := earlyReturn_size_contra_minus_atX
  have hint := mZero_le_of_mem_Iy_atX.2
  set xs : ℝ := X_earlyReturnSize with hxsdef
  set xi : ℝ := X_mZeroIy with hxidef
  rw [show c_earlyReturn = 1 from rfl]
  rw [show X_earlyReturn = max (max xs xi) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hxs : xs ≤ x := (le_max_left xs xi).trans ((le_max_left _ _).trans hx)
  have hxi : xi ≤ x := (le_max_right xs xi).trans ((le_max_left _ _).trans hx)
  have hexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx_gt1 : (1 : ℝ) < x := by linarith [Real.add_one_le_exp (1 : ℝ), hexp]
  have hx1 : (1 : ℝ) ≤ x := hx_gt1.le
  have hxpos : (0 : ℝ) < x := lt_trans one_pos hx_gt1
  have hlogpos : (0 : ℝ) < Real.log x := Real.log_pos hx_gt1
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h
    · rw [h]; exact Real.one_le_rpow hx1 (by unfold alpha; norm_num)
    · rw [h]; exact Real.one_le_rpow hx1 (by positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := Real.one_le_rpow hyge1 (by unfold alpha; norm_num)
  classical
  set P := logUnifOdd y (y ^ alpha) with hPdef
  have hzero : ∀ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
      (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
      passTime ⌊x⌋₊ N < n - mZero x} 1) ≤ 0 := by
    intro n hn
    obtain ⟨hm1, hmn⟩ := hint x hxi y hy n hn
    refine le_trans (expect_mono_on_support P _ (∅ : Set ℕ) (fun N hNsupp hNS => ?_))
      (by simp [PMF.expect])
    obtain ⟨hgood, hE', hlt⟩ := hNS
    set k := n - mZero x with hk_def
    have hN : N % 2 = 1 := (logUnifOdd_support_le hyα1 hNsupp).1
    have hkn0 : k ≤ nZero x := le_trans (Nat.sub_le n (mZero x)) (mem_Iy_le_nZero hn)
    have hpass : passes ⌊x⌋₊ N := passes_of_eprime hm1 hE'
    have ht_le : passTime ⌊x⌋₊ N ≤ k := le_of_lt hlt
    have hne : {j | syr^[j] N ≤ ⌊x⌋₊}.Nonempty := hpass
    have htmem : syr^[passTime ⌊x⌋₊ N] N ≤ ⌊x⌋₊ := Nat.sInf_mem hne
    have htmemR : (syr^[passTime ⌊x⌋₊ N] N : ℝ) ≤ x :=
      le_trans (by exact_mod_cast htmem) (Nat.floor_le hxpos.le)
    obtain ⟨hblo_t, -⟩ := syr_iterate_good_bracket' x N k (passTime ⌊x⌋₊ N) hN hgood ht_le
    obtain ⟨-, hbhi_k⟩ := syr_iterate_good_bracket' x N k k hN hgood (le_refl k)
    set L06 := Real.log x ^ (0.6 : ℝ) with hL06
    have hs_pos : (0 : ℝ) < (2 : ℝ) ^ L06 := Real.rpow_pos_of_pos (by norm_num) L06
    have hEfloor : Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
        ≤ (syr^[k] N : ℝ) := hE'.2.2.2.1
    -- (3/4)^t · N ≤ x · 2^{L06}
    have h3k : (3 : ℝ) ^ k ≤ x ^ ((1 : ℝ) / 5) :=
      le_trans (pow_le_pow_right₀ (by norm_num) hkn0) (three_pow_nZero_le hx1)
    have h3t : (3 : ℝ) ^ (passTime ⌊x⌋₊ N) ≤ x ^ ((1 : ℝ) / 5) :=
      le_trans (pow_le_pow_right₀ (by norm_num) ht_le) h3k
    have hI : (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N
        ≤ (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ L06 := by
      have h1 : (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N * (2 : ℝ) ^ (-L06)
          ≤ x + x ^ ((1 : ℝ) / 5) := by linarith [hblo_t, htmemR, h3t]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      rwa [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, mul_one] at h2
    -- (3/4)^k ≤ (3/4) · (3/4)^t
    have hkt : (3 / 4 : ℝ) ^ k ≤ (3 / 4) * (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) := by
      rw [show k = passTime ⌊x⌋₊ N + (k - passTime ⌊x⌋₊ N) from (Nat.add_sub_cancel' ht_le).symm,
        pow_add]
      have hkt1 : (3 / 4 : ℝ) ^ (k - passTime ⌊x⌋₊ N) ≤ 3 / 4 := by
        have h1 : 1 ≤ k - passTime ⌊x⌋₊ N := by omega
        calc (3 / 4 : ℝ) ^ (k - passTime ⌊x⌋₊ N) ≤ (3 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
          _ = 3 / 4 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (passTime ⌊x⌋₊ N), hkt1]
    -- (3/4)^k · N · 2^{L06} ≤ (3/4) · x · (2^{L06} · 2^{L06})
    have hpkNrs : (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06
        ≤ (3 / 4) * (x + x ^ ((1 : ℝ) / 5)) * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) := by
      have hstep : (3 / 4 : ℝ) ^ k * N ≤ (3 / 4) * ((x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ L06) := by
        calc (3 / 4 : ℝ) ^ k * N ≤ ((3 / 4) * (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N)) * N :=
              mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg N)
          _ = (3 / 4) * ((3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N) := by ring
          _ ≤ (3 / 4) * ((x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ L06) := mul_le_mul_of_nonneg_left hI (by norm_num)
      calc (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06
          ≤ ((3 / 4) * ((x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ L06)) * (2 : ℝ) ^ L06 :=
            mul_le_mul_of_nonneg_right hstep hs_pos.le
        _ = (3 / 4) * (x + x ^ ((1 : ℝ) / 5)) * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) := by ring
    have hss : (2 : ℝ) ^ L06 * (2 : ℝ) ^ L06 = (2 : ℝ) ^ (2 * L06) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hIV : Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
        ≤ (3 / 4 : ℝ) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5) := by
      calc Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
          ≤ (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06 + (3 : ℝ) ^ k := le_trans hEfloor hbhi_k
        _ ≤ (3 / 4) * (x + x ^ ((1 : ℝ) / 5)) * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) + x ^ ((1 : ℝ) / 5) :=
            add_le_add hpkNrs h3k
        _ = (3 / 4) * (x + x ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5) := by rw [hss]
    exact absurd (lt_of_le_of_lt hIV (hsize x hxs)) (lt_irrefl _)
  calc ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
          (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
          passTime ⌊x⌋₊ N < n - mZero x} 1)
      ≤ ∑ _n ∈ Iy x y, (0 : ℝ) := Finset.sum_le_sum hzero
    _ = 0 := Finset.sum_const_zero
    _ ≤ 1 * (Real.log x) ^ (-(1 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hlogpos.le _)

/-- Universal-cutoff form of `steppedMid_le_firstPassMid_add_atC` (X-chase). -/
theorem steppedMid_le_firstPassMid_add_atCX :
    ∀ x : ℝ, X_steppedMid ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          steppedMid x E y
            ≤ firstPassMid x E y + C_steppedMid * (Real.log x) ^ (-c_steppedMid) := by
  have hgood := approx_good_tuple_whp_atCX
  have hearly := reverse_early_return_whp_atCX
  have hint := mZero_le_of_mem_Iy_atX.2
  set xg : ℝ := X_goodTupleWhp with hxgdef
  set xe : ℝ := X_earlyReturn with hxedef
  set xi : ℝ := X_mZeroIy with hxidef
  set Cg : ℝ := C_goodTupleDev with hCgdef
  have hCg : 0 < Cg := C_goodTupleDev_pos
  set Ce : ℝ := (1 : ℝ) with hCedef
  have hCe : 0 < Ce := by rw [hCedef]; norm_num
  set cg : ℝ := c_goodTupleDev with hcgdef
  set ce : ℝ := c_earlyReturn with hcedef
  have hcg : 0 < cg := c_goodTupleDev_pos
  have hce : 0 < ce := c_earlyReturn_pos
  rw [show c_steppedMid = min cg ce from rfl, show C_steppedMid = Cg + Ce from rfl,
    show X_steppedMid = max (max xg xe) (max xi (Real.exp 1)) from rfl]
  intro x hx E hE y hy
  have hxg : xg ≤ x := (le_max_left xg xe).trans ((le_max_left _ _).trans hx)
  have hxe : xe ≤ x := (le_max_right xg xe).trans ((le_max_left _ _).trans hx)
  have hxi : xi ≤ x := (le_max_left xi (Real.exp 1)).trans ((le_max_right _ _).trans hx)
  have hexp : Real.exp 1 ≤ x := (le_max_right xi (Real.exp 1)).trans ((le_max_right _ _).trans hx)
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hm : ∀ n ∈ Iy x y, 1 ≤ mZero x ∧ mZero x ≤ n := hint x hxi y hy
  classical
  unfold steppedMid firstPassMid
  set P := logUnifOdd y (y ^ alpha) with hPdef
  -- middle (¬good ∧ T_x=n) and early-return (E′ ∧ T_x<n−m₀) event families
  -- per-`n` ternary domination of the stepped-back indicator
  have hpern : ∀ n ∈ Iy x y,
      P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)} 1)
        ≤ P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1)
          + (P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
              passTime ⌊x⌋₊ N = n} 1)
            + P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1)) := by
    intro n hn
    obtain ⟨hm1, hmn⟩ := hm n hn
    set Sn : Set ℕ := {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
      goodTuple x (nZero x) (valVec N (nZero x))} with hSn
    set Gn : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
      passTime ⌊x⌋₊ N = n} with hGn
    set Cn : Set ℕ := {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
      Eprime x E (syr^[n - mZero x] N) ∧ passTime ⌊x⌋₊ N < n - mZero x} with hCn
    have hpw1 : ∀ N, Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)} (1 : ℕ → ℝ) N
        ≤ Set.indicator Sn 1 N + Set.indicator (Gn ∪ Cn) 1 N := by
      intro N
      have h1 : (0 : ℝ) ≤ Set.indicator Sn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      have h2 : (0 : ℝ) ≤ Set.indicator (Gn ∪ Cn) (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      by_cases hT : N ∈ {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)}
      · rw [Set.indicator_of_mem hT, Pi.one_apply]
        obtain ⟨hGnm, hEp⟩ := hT
        by_cases hlt : passTime ⌊x⌋₊ N < n - mZero x
        · have hmemU : N ∈ Gn ∪ Cn := Or.inr ⟨hGnm, hEp, hlt⟩
          rw [Set.indicator_of_mem hmemU, Pi.one_apply]; linarith
        · push Not at hlt
          have hpass : passes ⌊x⌋₊ N := passes_of_eprime hm1 hEp
          have hPT : passTime ⌊x⌋₊ N = n := eprime_forces_passTime hpass hlt hmn hEp
          obtain ⟨_, _, hLM⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hlt
          have hLE : passLoc ⌊x⌋₊ N ∈ E := by rw [← hLM]; exact hEp.2.2.1
          by_cases hG0 : goodTuple x (nZero x) (valVec N (nZero x))
          · have hmemS : N ∈ Sn := ⟨hPT, hLE, hG0⟩
            rw [Set.indicator_of_mem hmemS, Pi.one_apply]; linarith
          · have hmemU : N ∈ Gn ∪ Cn := Or.inl ⟨hG0, hPT⟩
            rw [Set.indicator_of_mem hmemU, Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem hT]; linarith
    have hpw2 : ∀ N, Set.indicator (Gn ∪ Cn) (1 : ℕ → ℝ) N
        ≤ Set.indicator Gn 1 N + Set.indicator Cn 1 N := by
      intro N
      have h1 : (0 : ℝ) ≤ Set.indicator Gn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      have h2 : (0 : ℝ) ≤ Set.indicator Cn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      by_cases hU : N ∈ Gn ∪ Cn
      · rw [Set.indicator_of_mem hU, Pi.one_apply]
        rcases hU with hG | hC
        · rw [Set.indicator_of_mem hG, Pi.one_apply]; linarith
        · rw [Set.indicator_of_mem hC, Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem hU]; linarith
    calc P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
            Eprime x E (syr^[n - mZero x] N)} 1)
        ≤ P.expect (Set.indicator Sn 1) + P.expect (Set.indicator (Gn ∪ Cn) 1) :=
          expect_le_add_of_indicator_le P _ Sn (Gn ∪ Cn) hpw1
      _ ≤ P.expect (Set.indicator Sn 1)
            + (P.expect (Set.indicator Gn 1) + P.expect (Set.indicator Cn 1)) := by
          gcongr
          exact expect_le_add_of_indicator_le P (Gn ∪ Cn) Gn Cn hpw2
  -- middle collapse: ∑_n E[𝟙_{¬good ∧ T_x=n}] ≤ E[𝟙_{¬good}]
  have hmid : ∑ n ∈ Iy x y, P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
        passTime ⌊x⌋₊ N = n} 1)
      ≤ P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1) := by
    have hptwise : ∀ N, ∑ n ∈ Iy x y, Set.indicator {N | ¬ goodTuple x (nZero x)
          (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n} (1 : ℕ → ℝ) N
        ≤ Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1 N := by
      intro N
      by_cases hNG : ¬ goodTuple x (nZero x) (valVec N (nZero x))
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from hNG), Pi.one_apply]
        calc ∑ n ∈ Iy x y, Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
                passTime ⌊x⌋₊ N = n} (1 : ℕ → ℝ) N
            ≤ ∑ n ∈ Iy x y, (if n = passTime ⌊x⌋₊ N then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              by_cases hNn : N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
                  passTime ⌊x⌋₊ N = n}
              · rw [Set.indicator_of_mem hNn, Pi.one_apply, ite_eq_left hNn.2.symm]
              · rw [Set.indicator_of_notMem hNn]; split <;> norm_num
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq' (Iy x y) (passTime ⌊x⌋₊ N) (fun _ => (1 : ℝ))]
              split <;> norm_num
      · rw [Set.indicator_of_notMem (show N ∉ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from by simpa using hNG)]
        refine le_of_eq (Finset.sum_eq_zero (fun n _ => ?_))
        rw [Set.indicator_of_notMem (show N ∉ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
          passTime ⌊x⌋₊ N = n} from fun hmem => hNG hmem.1)]
    exact sum_expect_le_of_indicator_ge P (Iy x y)
      (fun n => {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n})
      {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} hptwise
  -- early-return sum bound
  have hearlyx : ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
        passTime ⌊x⌋₊ N < n - mZero x} 1) ≤ Ce * (Real.log x) ^ (-ce) := by
    rw [hPdef]; exact hearly x hxe E hE y hy
  have hgoodx : P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
      ≤ Cg * (Real.log x) ^ (-cg) := by rw [hPdef]; exact hgood x hxg y hy
  -- assemble
  calc ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
          (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N)} 1)
      ≤ ∑ n ∈ Iy x y, (P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1)
          + (P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
              passTime ⌊x⌋₊ N = n} 1)
            + P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1))) := Finset.sum_le_sum hpern
    _ = (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + ((∑ n ∈ Iy x y, P.expect (Set.indicator {N | ¬ goodTuple x (nZero x)
              (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n} 1))
            + (∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + (Cg * (Real.log x) ^ (-cg) + Ce * (Real.log x) ^ (-ce)) :=
        add_le_add (le_refl _) (add_le_add (hmid.trans hgoodx) hearlyx)
    _ ≤ (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + (Cg + Ce) * (Real.log x) ^ (-(min cg ce)) := by
        have hA : (Real.log x) ^ (-cg) ≤ (Real.log x) ^ (-(min cg ce)) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left cg ce))
        have hB : (Real.log x) ^ (-ce) ≤ (Real.log x) ^ (-(min cg ce)) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right cg ce))
        nlinarith [mul_le_mul_of_nonneg_left hA hCg.le, mul_le_mul_of_nonneg_left hB hCe.le]

/-- Universal-cutoff form of `first_passage_stepback_reduce_atC` (X-chase). -/
theorem first_passage_stepback_reduce_atCX :
    ∀ x : ℝ, X_stepbackReduce ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |firstPassMid x E y - steppedMid x E y|
            ≤ C_steppedMid * (Real.log x) ^ (-c_steppedMid) := by
  have hfwd := firstPassMid_le_steppedMid_atX.2
  have hrev := steppedMid_le_firstPassMid_add_atCX
  set x₁ : ℝ := X_fpmLeStepped with hx₁def
  set x₂ : ℝ := X_steppedMid with hx₂def
  rw [show X_stepbackReduce = max x₁ x₂ from rfl]
  intro x hx E hE y hy
  have h1 := hfwd x (le_trans (le_max_left _ _) hx) E hE y hy
  have h2 := hrev x (le_trans (le_max_right _ _) hx) E hE y hy
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Universal-cutoff form of `truncation_error_bound_atC` (X-chase). -/
theorem truncation_error_bound_atCX :
    ∀ x : ℝ, X_truncation ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          approxMainTerm x E y - steppedMid x E y
            ≤ 1 * (Real.log x) ^ (-c_truncation) := by
  rw [show c_truncation = 1 from rfl, show X_truncation = Real.exp 1 from rfl]
  intro x hx E hE y hy
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp_iff.mpr (by norm_num)) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog1
  have hone : ∀ b z : ℝ, 1 ≤ b → 0 ≤ z → (1 : ℝ) ≤ b ^ z := fun b z hb hz => by
    calc (1 : ℝ) = b ^ (0 : ℝ) := (Real.rpow_zero b).symm
      _ ≤ b ^ z := Real.rpow_le_rpow_of_exponent_le hb hz
  have haz : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have hy1 : (1 : ℝ) ≤ y ^ alpha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hone _ alpha (hone x alpha hx1 haz) haz
    · exact hone _ alpha (hone x (alpha ^ 2) hx1 (by positivity)) haz
  rw [approxMainTerm_eq_steppedMid x E y hy1, sub_self, one_mul]
  exact Real.rpow_nonneg hlogpos.le _

/-- Universal-cutoff form of `first_passage_truncation_reindex_atC` (X-chase). -/
theorem first_passage_truncation_reindex_atCX :
    ∀ x : ℝ, X_truncReindex ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |steppedMid x E y - approxMainTerm x E y|
            ≤ 1 * (Real.log x) ^ (-c_truncation) := by
  have herr := truncation_error_bound_atCX
  set x₀ : ℝ := X_truncation with hx₀def
  rw [show X_truncReindex = max x₀ 1 from rfl]
  intro x hx E hE y hy
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  -- `1 ≤ b^z` from `1 ≤ b`, `0 ≤ z` (via `b^0 = 1 ≤ b^z`)
  have hone : ∀ b z : ℝ, 1 ≤ b → 0 ≤ z → (1 : ℝ) ≤ b ^ z := fun b z hb hz => by
    calc (1 : ℝ) = b ^ (0 : ℝ) := (Real.rpow_zero b).symm
      _ ≤ b ^ z := Real.rpow_le_rpow_of_exponent_le hb hz
  have haz : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have hy1 : (1 : ℝ) ≤ y ^ alpha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hone _ alpha (hone x alpha hx1 haz) haz
    · exact hone _ alpha (hone x (alpha ^ 2) hx1 (by positivity)) haz
  have hdom := steppedMid_le_approxMainTerm x E y hy1
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  exact herr x hx0 E hE y hy

/-- Universal-cutoff form of `first_passage_affine_reindex_atC` (X-chase). -/
theorem first_passage_affine_reindex_atCX :
    ∀ x : ℝ, X_affineReindex ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |firstPassMid x E y - approxMainTerm x E y|
            ≤ C_affineReindex * (Real.log x) ^ (-c_affineReindex) := by
  have hsr := first_passage_stepback_reduce_atCX
  have htr := first_passage_truncation_reindex_atCX
  set x₁ : ℝ := X_stepbackReduce with hx₁def
  set x₂ : ℝ := X_truncReindex with hx₂def
  set C₁ : ℝ := C_steppedMid with hC1def
  have hC₁ : 0 < C₁ := C_steppedMid_pos
  set C₂ : ℝ := (1 : ℝ) with hC2def
  have hC₂ : 0 < C₂ := by rw [hC2def]; norm_num
  set c₁ : ℝ := c_steppedMid with hc1def
  set c₂ : ℝ := c_truncation with hc2def
  have hc₁ : 0 < c₁ := c_steppedMid_pos
  have hc₂ : 0 < c₂ := c_truncation_pos
  rw [show c_affineReindex = min c₁ c₂ from rfl,
    show C_affineReindex = C₁ + C₂ from rfl,
    show X_affineReindex = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hA : (Real.log x) ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc |firstPassMid x E y - approxMainTerm x E y|
      ≤ |firstPassMid x E y - steppedMid x E y|
          + |steppedMid x E y - approxMainTerm x E y| := abs_sub_le _ _ _
    _ ≤ C₁ * (Real.log x) ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hsr x hx1 E hE y hy) (htr x hx2 E hE y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

/-- Universal-cutoff form of `first_passage_approx_atC` (X-chase).  **This is C8 at its
explicit cutoff.** -/
theorem first_passage_approx_atCX :
    ∀ x : ℝ, X_fpApprox ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
              - approxMainTerm x E y|
            ≤ C_fpApprox * (Real.log x) ^ (-c_fpApprox) := by
  have hwr := first_passage_window_reduce_atCX
  have har := first_passage_affine_reindex_atCX
  set x₁ : ℝ := X_windowReduce with hx₁def
  set x₂ : ℝ := X_affineReindex with hx₂def
  set C₁ : ℝ := C_windowReduce with hC1def
  set C₂ : ℝ := C_affineReindex with hC2def
  have hC₁ : 0 < C₁ := C_windowReduce_pos
  have hC₂ : 0 < C₂ := C_affineReindex_pos
  set c₁ : ℝ := c_windowReduce with hc1def
  set c₂ : ℝ := c_affineReindex with hc2def
  have hc₁ : 0 < c₁ := c_windowReduce_pos
  have hc₂ : 0 < c₂ := c_affineReindex_pos
  rw [show c_fpApprox = min c₁ c₂ from rfl, show C_fpApprox = C₁ + C₂ from rfl,
    show X_fpApprox = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hA : (Real.log x) ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
          - approxMainTerm x E y|
      ≤ |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
            - firstPassMid x E y|
          + |firstPassMid x E y - approxMainTerm x E y| := abs_sub_le _ _ _
    _ ≤ C₁ * (Real.log x) ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hwr x hx1 E hE y hy) (har x hx2 E hE y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

end TaoMinus

end

section

set_option autoImplicit false

open scoped ENNReal

namespace TaoMinus
open TaoCollatz

/-! ## Sign-reflected replay of TaoCollatz.Sec5.Stabilization -/

/-- Every passage location of an odd start is odd (Syracuse iterate of an odd, or the default `1`). -/
theorem passLoc_odd (xn N : ℕ) (hN : N % 2 = 1) : passLoc xn N % 2 = 1 := by
  unfold passLoc
  split
  · exact syr_iterate_odd N _ hN
  · rfl

/-- The passage location is `≤ xn` (when it passes) or the default `1`. -/
theorem passLoc_le (xn N : ℕ) : passLoc xn N ≤ xn ∨ passLoc xn N = 1 := by
  unfold passLoc
  split
  · exact Or.inl (Nat.sInf_mem (s := {n | syr^[n] N ≤ xn}) ‹passes xn N›)
  · exact Or.inr rfl

/-- The real bound `(passLoc ⌊x⌋₊ N : ℝ) ≤ x` for `x ≥ 1`. -/
theorem passLoc_le_cast (N : ℕ) (x : ℝ) (hx : 1 ≤ x) : (passLoc ⌊x⌋₊ N : ℝ) ≤ x := by
  rcases passLoc_le ⌊x⌋₊ N with h | h
  · calc (passLoc ⌊x⌋₊ N : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
      _ ≤ x := Nat.floor_le (by linarith)
  · rw [h]; simpa using hx

theorem dTV_passLoc_event_witness (x : ℝ) (hx : 1 ≤ x) :
    ∃ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ 2 * |(logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                    (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
                - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                    (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)| := by
  classical
  set P₁ := (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊) with hP1
  set P₂ := (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊) with hP2
  -- The two windows are `≥ 1`, so their base measures are supported on odds (`logUnifOdd_support_le`).
  have hone : ∀ z : ℝ, 0 ≤ z → (1 : ℝ) ≤ x ^ z := fun z hz => by
    calc (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ z := Real.rpow_le_rpow_of_exponent_le hx hz
  have hhi1 : (1 : ℝ) ≤ x ^ alpha ^ 2 := hone _ (by positivity)
  -- Pushforward support: a positive-mass value is odd and `≤ x`.
  have hsupp1 : ∀ M : ℕ, P₁ M ≠ 0 → M % 2 = 1 ∧ (M : ℝ) ≤ x := by
    intro M hM
    have hmem : M ∈ P₁.support := hM
    rw [hP1, PMF.mem_support_map_iff] at hmem
    obtain ⟨N, hNsupp, hNM⟩ := hmem
    have hNodd : N % 2 = 1 := (logUnifOdd_support_le hhi1 hNsupp).1
    subst hNM
    exact ⟨passLoc_odd _ _ hNodd, passLoc_le_cast _ _ hx⟩
  -- Summability + total mass of the two real densities.
  have hg : Summable (fun v => (P₁ v).toReal) :=
    ENNReal.summable_toReal (by rw [P₁.tsum_coe]; exact ENNReal.one_ne_top)
  have hh : Summable (fun v => (P₂ v).toReal) :=
    ENNReal.summable_toReal (by rw [P₂.tsum_coe]; exact ENNReal.one_ne_top)
  have hsg : ∑' v, (P₁ v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v => P₁.apply_ne_top v), P₁.tsum_coe]; simp
  have hsh : ∑' v, (P₂ v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v => P₂.apply_ne_top v), P₂.tsum_coe]; simp
  have hf : Summable (fun v => (P₁ v).toReal - (P₂ v).toReal) := hg.sub hh
  have hsf : ∑' v, ((P₁ v).toReal - (P₂ v).toReal) = 0 := by
    rw [hg.tsum_sub hh, hsg, hsh]; ring
  refine ⟨{M : ℕ | M % 2 = 1 ∧ (M : ℝ) ≤ x ∧ (P₂ M).toReal ≤ (P₁ M).toReal}, ?_, ?_⟩
  · intro M hM
    exact ⟨hM.1, by have := hM.1; omega, hM.2.1⟩
  · set E := {M : ℕ | M % 2 = 1 ∧ (M : ℝ) ≤ x ∧ (P₂ M).toReal ≤ (P₁ M).toReal} with hEdef
    -- event masses ↔ base-measure expectations
    have hEexp : ∀ μ : PMF ℕ,
        ∑' v, Set.indicator E (fun w => (μ w).toReal) v = μ.expect (Set.indicator E 1) := by
      intro μ
      unfold PMF.expect
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]; simp
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]; simp
    have hD1 : ∑' v, Set.indicator E (fun w => (P₁ w).toReal) v
        = (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
            (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
      rw [hEexp P₁, hP1, expect_map_indicator]
    have hD2 : ∑' v, Set.indicator E (fun w => (P₂ w).toReal) v
        = (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
            (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
      rw [hEexp P₂, hP2, expect_map_indicator]
    -- pointwise Hahn identity: `|g − h| = 2·(𝟙_E g − 𝟙_E h) − (g − h)`
    have key : ∀ v, |(P₁ v).toReal - (P₂ v).toReal|
        = 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
               - Set.indicator E (fun w => (P₂ w).toReal) v)
          - ((P₁ v).toReal - (P₂ v).toReal) := by
      intro v
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv,
            abs_of_nonneg (by have := hv.2.2; linarith)]; ring
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
        have hle : (P₁ v).toReal ≤ (P₂ v).toReal := by
          by_cases hox : v % 2 = 1 ∧ (v : ℝ) ≤ x
          · have hc : ¬ ((P₂ v).toReal ≤ (P₁ v).toReal) := fun hc => hv ⟨hox.1, hox.2, hc⟩
            linarith [not_le.mp hc]
          · have h0 : P₁ v = 0 := by
              by_contra hne; exact hox (hsupp1 v hne)
            rw [h0]; simp
        rw [abs_of_nonpos (by linarith)]; ring
    have hIndG : Summable (Set.indicator E (fun w => (P₁ w).toReal)) := hg.indicator E
    have hIndH : Summable (Set.indicator E (fun w => (P₂ w).toReal)) := hh.indicator E
    have hFsum : Summable (fun v => 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                    - Set.indicator E (fun w => (P₂ w).toReal) v)) :=
      Summable.mul_left 2 (hIndG.sub hIndH)
    calc PMF.dTV P₁ P₂
        = ∑' v, |(P₁ v).toReal - (P₂ v).toReal| := rfl
      _ = ∑' v, (2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                      - Set.indicator E (fun w => (P₂ w).toReal) v)
                 - ((P₁ v).toReal - (P₂ v).toReal)) := tsum_congr key
      _ = (∑' v, 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                      - Set.indicator E (fun w => (P₂ w).toReal) v))
          - ∑' v, ((P₁ v).toReal - (P₂ v).toReal) := hFsum.tsum_sub hf
      _ = 2 * (∑' v, Set.indicator E (fun w => (P₁ w).toReal) v)
          - 2 * (∑' v, Set.indicator E (fun w => (P₂ w).toReal) v) := by
            rw [tsum_mul_left, hIndG.tsum_sub hIndH, hsf]; ring
      _ = 2 * ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
               - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)) := by
            rw [hD1, hD2]; ring
      _ ≤ 2 * |(logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
               - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)| := by
            gcongr; exact le_abs_self _

open Classical in

noncomputable def mainZ (x : ℝ) (E : Set ℕ) : ℝ :=
  ∑' M : ℕ, if Eprime x E M then
      (3 : ℝ) ^ mZero x * ((syracZ (mZero x)) (M : ZMod (3 ^ mZero x))).toReal / (M : ℝ)
    else 0

open Classical in
/-- The per-`n` summand of `approxMainTerm` (5.8): `∑_{ā∈𝒜⁽ⁿ⁻ᵐ⁰⁾} ∑_{M∈E'} ℙ(Aff_ā(N_y)=M)`, i.e. the
contribution of a single first-passage time `n ∈ I_y`. -/
noncomputable def perNTerm (x : ℝ) (E : Set ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
      (∑' N, if 3 ^ (n - mZero x) * N = M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā
             then (logUnifOdd y (y ^ alpha)) N else 0).toReal
    else 0

/-- `approxMainTerm` is the sum of its per-`n` terms over `I_y` (definitional unfolding of (5.8)). -/
theorem approxMainTerm_eq_sum_perNTerm (x : ℝ) (E : Set ℕ) (y : ℝ) :
    approxMainTerm x E y = ∑ n ∈ Iy x y, perNTerm x E y n := rfl

open Classical in

theorem perNTerm_pointmass (x : ℝ) (E : Set ℕ) (y : ℝ) (n : ℕ) :
    perNTerm x E y n
      = ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
          if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
            (if 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) then
              (logUnifOdd y (y ^ alpha)
                ((M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) / 3 ^ (n - mZero x))).toReal
            else 0)
          else 0 := by
  unfold perNTerm
  set k := n - mZero x with hk
  refine tsum_congr fun ā => tsum_congr fun M => ?_
  by_cases hcond : goodTuple x k ā ∧ Eprime x E M
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    set b := fnat k ā with hb
    set c := M * 2 ^ pre ā k with hc
    by_cases hsolv : 3 ^ k ∣ (c + b)
    · rw [ite_eq_left hsolv]
      congr 1
      have hsol : 3 ^ k * ((c + b) / 3 ^ k) = c + b := Nat.mul_div_cancel' hsolv
      rw [tsum_eq_single ((c + b) / 3 ^ k), ite_eq_left hsol]
      intro N hN
      rw [ite_eq_right]
      intro h
      exact hN (Nat.eq_of_mul_eq_mul_left (by positivity) (h.trans hsol.symm))
    · rw [ite_eq_right hsolv,
          tsum_eq_zero_iff.mpr (fun N => ite_eq_right (fun h => hsolv ⟨N, h.symm⟩))]
      simp
  · rw [ite_eq_right hcond, ite_eq_right hcond]

open Classical in

noncomputable def perNHarmonic (x : ℝ) (E : Set ℕ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (n - mZero x) * ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
    then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ) else 0

open Classical in

noncomputable def harmZfine (x : ℝ) (E : Set ℕ) (n : ℕ) : ℝ :=
  ∑' M : ℕ, if Eprime x E M then
      (3 : ℝ) ^ (n - mZero x)
        * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal / (M : ℝ)
    else 0

open Classical in

noncomputable def cn (x : ℝ) (E : Set ℕ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) : ℝ :=
  (3 : ℝ) ^ (n - mZero x)
    * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0

open Classical in

theorem harmonic_reindex (x : ℝ) (E : Set ℕ) (q : ℕ) [NeZero q] (W : ZMod q → ℝ)
    (hsum : ∀ X : ZMod q,
      Summable (fun M : ℕ => if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)) :
    (∑' M : ℕ, if Eprime x E M then W (M : ZMod q) * (M : ℝ)⁻¹ else 0)
      = ∑ X : ZMod q, W X
          * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0 := by
  -- pull `W X` inside each class tsum, then swap `∑_X` past the tsum
  have hstep1 : (∑ X : ZMod q, W X
        * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
      = ∑' M : ℕ, ∑ X : ZMod q,
          W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
    calc (∑ X : ZMod q, W X
          * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
        = ∑ X : ZMod q, ∑' M : ℕ,
            W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl (fun X _ => (Summable.tsum_mul_left (W X) (hsum X)).symm)
      _ = ∑' M : ℕ, ∑ X : ZMod q,
            W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
          (Summable.tsum_finsetSum (fun X _ => (hsum X).mul_left (W X))).symm
  rw [hstep1]
  refine tsum_congr (fun M => ?_)
  -- collapse the finite `∑_X`: only `X = (M : ZMod q)` contributes
  by_cases hEp : Eprime x E M
  · have : ∀ X : ZMod q,
        W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
          = if (M : ZMod q) = X then W X * (M : ℝ)⁻¹ else 0 := by
      intro X; by_cases hX : (M : ZMod q) = X
      · rw [ite_eq_left (And.intro hEp hX), ite_eq_left hX]
      · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX, mul_zero]
    rw [Finset.sum_congr rfl (fun X _ => this X),
      Finset.sum_ite_eq Finset.univ (M : ZMod q) (fun X => W X * (M : ℝ)⁻¹),
      ite_eq_left (Finset.mem_univ _), ite_eq_left hEp]
  · rw [ite_eq_right hEp]
    refine (Finset.sum_eq_zero (fun X _ => ?_)).symm
    rw [ite_eq_right (fun h => hEp h.1), mul_zero]

theorem cn_bound_at :
    ∀ x : ℝ, X_cnBound ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ 4 * (Real.log x) ^ (0.7 : ℝ) := by
  unfold X_cnBound
  intro x hx E hE y hy n hn X
  classical
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1024 : ℝ)]) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _)
      (le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 1024)) hx)
  have ht1 : (1 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) :=
    calc (1 : ℝ) = (1 : ℝ) ^ (0.7 : ℝ) := (Real.one_rpow _).symm
      _ ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_le_rpow (by norm_num) hL1 (by norm_num)
  -- fine scale `n − m₀`, modulus `q = 3^{n−m₀}` (kept explicit to match `cn` after unfolding)
  have hkn0 : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have hq1 : 1 ≤ 3 ^ (n - mZero x) := Nat.one_le_pow _ _ (by norm_num)
  have hqcast : ((3 ^ (n - mZero x) : ℕ) : ℝ) = (3 : ℝ) ^ (n - mZero x) := by push_cast; ring
  have h3kpos : (1 : ℝ) ≤ (3 : ℝ) ^ (n - mZero x) := one_le_pow₀ (by norm_num)
  -- window endpoints (byte-identical to `Eprime`'s (5.10) bounds)
  obtain ⟨hS1, hS2, hhieq⟩ := cn_window_size hx hkn0 (m := mZero x)
  set lo := Real.exp (-(Real.log x ^ (0.7 : ℝ))) * (4 / 3) ^ mZero x * x with hlodef
  set hi := Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x with hidef
  have hlopos : (0 : ℝ) < lo := by nlinarith [hS1, h3kpos]
  have hhipos : (0 : ℝ) < hi := by nlinarith [hS1, hS2, h3kpos]
  have hlo1 : (1 : ℝ) ≤ lo := by nlinarith [hS1, h3kpos]
  have hQle_lo : (3 : ℝ) ^ (n - mZero x) ≤ lo := by nlinarith [hS1, h3kpos]
  have hwide : lo + ((3 ^ (n - mZero x) : ℕ) : ℝ) + 1 ≤ hi := by
    rw [hqcast]; nlinarith [hS1, hS2, h3kpos]
  -- the residue-class harmonic window bound (integral test)
  have hwin := harmonic_class_window_bound hlo1 hq1 hwide X
  -- termwise domination: `Eprime`-mask ≤ window-mask (explicit lambdas; `le_trans` bridges by defeq)
  have hf_nonneg : ∀ M : ℕ,
      0 ≤ (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0) := by
    intro M; split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg M)
    · exact le_rfl
  have hdom : ∀ M : ℕ,
      (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0)
        ≤ (if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X
            then (M : ℝ)⁻¹ else 0) := by
    intro M
    by_cases hA : Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
    · have hwc : lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X := by
        refine ⟨?_, ?_, hA.2⟩
        · rw [hlodef]; exact hA.1.2.2.2.1
        · rw [hidef]; exact hA.1.2.2.2.2
      rw [ite_eq_left hA, ite_eq_left hwc]
    · rw [ite_eq_right hA]; split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg M)
      · exact le_rfl
  have hg_summ : Summable (fun M : ℕ =>
      if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X
        then (M : ℝ)⁻¹ else 0) := by
    refine summable_of_ne_finset_zero
      (s := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod (3 ^ (n - mZero x))) = X))
      (fun b hb => ?_)
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hb (by
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhipos.le]
      exact ⟨⟨h1, h2⟩, h3⟩)
  have hf_summ : Summable (fun M : ℕ =>
      if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0) :=
    Summable.of_nonneg_of_le hf_nonneg hdom hg_summ
  have hcore := le_trans (hf_summ.tsum_le_tsum hdom hg_summ) hwin
  -- assemble: `cn = q·∑ ≤ q·(window bound) ≤ 4 log^{0.7}x`
  have hQne : (3 : ℝ) ^ (n - mZero x) ≠ 0 := by positivity
  have hQdivlo : (3 : ℝ) ^ (n - mZero x) / lo ≤ 1 := (div_le_one hlopos).mpr hQle_lo
  have hlo_le_hi : lo ≤ hi := by nlinarith [hS2, hlopos]
  have hnum : hi + (3 : ℝ) ^ (n - mZero x) ≤ 2 * hi := by nlinarith [le_trans hQle_lo hlo_le_hi]
  have hfrac : (hi + (3 : ℝ) ^ (n - mZero x)) / lo ≤ 2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ)) := by
    rw [div_le_iff₀ hlopos]
    calc hi + (3 : ℝ) ^ (n - mZero x) ≤ 2 * hi := hnum
      _ = 2 * (Real.exp (2 * Real.log x ^ (0.7 : ℝ)) * lo) := by rw [hhieq]
      _ = 2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ)) * lo := by ring
  have hlogbound : Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo)
      ≤ Real.log 2 + 2 * Real.log x ^ (0.7 : ℝ) := by
    have hpos : (0 : ℝ) < (hi + (3 : ℝ) ^ (n - mZero x)) / lo := by positivity
    calc Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo)
        ≤ Real.log (2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ))) := Real.log_le_log hpos hfrac
      _ = Real.log 2 + 2 * Real.log x ^ (0.7 : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have harith : (3 : ℝ) ^ (n - mZero x)
        * (((3 ^ (n - mZero x) : ℕ) : ℝ)⁻¹
            * Real.log ((hi + ((3 ^ (n - mZero x) : ℕ) : ℝ)) / lo) + 1 / lo)
      = Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo) + (3 : ℝ) ^ (n - mZero x) / lo := by
    rw [hqcast, mul_add, ← mul_assoc, mul_inv_cancel₀ hQne, one_mul, mul_one_div]
  rw [cn]
  calc (3 : ℝ) ^ (n - mZero x)
        * (∑' M, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0))
      ≤ (3 : ℝ) ^ (n - mZero x)
          * (((3 ^ (n - mZero x) : ℕ) : ℝ)⁻¹
              * Real.log ((hi + ((3 ^ (n - mZero x) : ℕ) : ℝ)) / lo) + 1 / lo) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo) + (3 : ℝ) ^ (n - mZero x) / lo := harith
    _ ≤ 4 * Real.log x ^ (0.7 : ℝ) := by nlinarith [hlogbound, hQdivlo, hlog2, ht1]

open Classical in
/-- Each residue-class harmonic sum `∑_{M∈E', M≡X} 1/M` is summable: `E'` bounds `M` to the finite
window `[·, ⌊exp(log^{0.7}x)(4/3)^{m₀}x⌋]` (`Eprime`'s upper bound), so the support is finite. -/
theorem cn_class_summable (x : ℝ) (E : Set ℕ) (q : ℕ) (X : ZMod q) :
    Summable (fun M : ℕ => if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) := by
  classical
  refine summable_of_ne_finset_zero
    (s := Finset.range
      (⌊Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x⌋₊ + 1)) (fun b hb => ?_)
  rw [ite_eq_right]
  rintro ⟨hEp, _⟩
  refine hb (Finset.mem_range.mpr ?_)
  have hble : (b : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := hEp.2.2.2.2
  have := Nat.le_floor hble
  omega

open Classical in

theorem harmZfine_eq_sum_cn (x : ℝ) (E : Set ℕ) (n : ℕ) :
    harmZfine x E n
      = ∑ X : ZMod (3 ^ (n - mZero x)), ((syracZ (n - mZero x)) X).toReal * cn x E n X := by
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  have hreindex := harmonic_reindex x E (3 ^ (n - mZero x))
    (fun X => (3 : ℝ) ^ (n - mZero x) * ((syracZ (n - mZero x)) X).toReal)
    (fun X => cn_class_summable x E _ X)
  rw [harmZfine]
  have hconv : (∑' M : ℕ, if Eprime x E M then
        (3 : ℝ) ^ (n - mZero x)
          * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal / (M : ℝ) else 0)
      = ∑' M : ℕ, if Eprime x E M then
        ((3 : ℝ) ^ (n - mZero x)
          * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal) * (M : ℝ)⁻¹ else 0 := by
    refine tsum_congr (fun M => ?_)
    by_cases h : Eprime x E M
    · rw [ite_eq_left h, ite_eq_left h, div_eq_mul_inv]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hconv, hreindex]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [cn]; ring

open Classical in

theorem mainZ_eq_sum_fiber_cn (x : ℝ) (E : Set ℕ) (n : ℕ) (hmn : mZero x ≤ n - mZero x) :
    mainZ x E
      = ∑ X : ZMod (3 ^ (n - mZero x)),
          ((3 : ℝ) ^ ((mZero x : ℤ) - ((n - mZero x : ℕ) : ℤ))
              * ((syracZ (mZero x))
                  (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x)) X)).toReal)
            * cn x E n X := by
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  have hreindex := harmonic_reindex x E (3 ^ (n - mZero x))
    (fun X => (3 : ℝ) ^ mZero x
      * ((syracZ (mZero x)) (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x)) X)).toReal)
    (fun X => cn_class_summable x E _ X)
  rw [mainZ]
  have hconv : (∑' M : ℕ, if Eprime x E M then
        (3 : ℝ) ^ mZero x * ((syracZ (mZero x)) (M : ZMod (3 ^ mZero x))).toReal / (M : ℝ) else 0)
      = ∑' M : ℕ, if Eprime x E M then
        ((3 : ℝ) ^ mZero x * ((syracZ (mZero x))
          (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x))
            (M : ZMod (3 ^ (n - mZero x))))).toReal) * (M : ℝ)⁻¹ else 0 := by
    refine tsum_congr (fun M => ?_)
    by_cases h : Eprime x E M
    · rw [ite_eq_left h, ite_eq_left h, div_eq_mul_inv,
        map_natCast (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x))) M]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hconv, hreindex]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [cn]
  have h3 : (3 : ℝ) ^ mZero x
      = (3 : ℝ) ^ ((mZero x : ℤ) - ((n - mZero x : ℕ) : ℤ)) * (3 : ℝ) ^ (n - mZero x) := by
    rw [← zpow_natCast (3 : ℝ) (n - mZero x), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← zpow_natCast (3 : ℝ) (mZero x)]
    congr 1; ring
  rw [h3]; ring

/-- `c_n(X) ≥ 0` — it is `3^{n−m₀}` times a `tsum` of nonnegative masked reciprocals. -/
theorem cn_nonneg (x : ℝ) (E : Set ℕ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    0 ≤ cn x E n X := by
  classical
  rw [cn]
  refine mul_nonneg (by positivity) (tsum_nonneg (fun M => ?_))
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg M)
  · exact le_rfl

theorem harmZfine_sub_mainZ_le_osc {x : ℝ} {E : Set ℕ} {n : ℕ} (hmn : mZero x ≤ n - mZero x)
    {Ccn : ℝ}
    (hcn : ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ Ccn * Real.log x ^ (0.7 : ℝ)) :
    |harmZfine x E n - mainZ x E|
      ≤ (Ccn * Real.log x ^ (0.7 : ℝ))
          * osc (mZero x) (n - mZero x) hmn (fun Y => ((syracZ (n - mZero x)) Y).toReal) := by
  rw [harmZfine_eq_sum_cn, mainZ_eq_sum_fiber_cn x E n hmn, osc_syracZ_eq_sum_dev hmn,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun X _ => ?_))
  rw [← sub_mul, abs_mul, mul_comm (Ccn * Real.log x ^ (0.7 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (cn_nonneg x E n X)]
  exact hcn X

open Classical in

noncomputable def perNGoodMass (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) : ℝ :=
  ∑' ā : Fin (n - mZero x) → ℕ,
    if goodTuple x (n - mZero x) ā
        ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
      then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0

open Classical in

theorem perNGoodMass_eq_iid (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    perNGoodMass x n X
      = ∑' ā : Fin (n - mZero x) → ℕ,
          if goodTuple x (n - mZero x) ā
              ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                  * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
            then ((geomHalf.iid (n - mZero x)) ā).toReal else 0 := by
  rw [perNGoodMass]
  refine tsum_congr fun ā => ?_
  by_cases h : goodTuple x (n - mZero x) ā
      ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
  · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1.1,
      ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]

open Classical in
/-- **The reflected `syracZ` marginal in `fnat`-pushforward form.**  `syracZ k =
(geomHalf.iid k).map (ā ↦ -(fnat ā)·2^{−pre ā})` (`syracZ_eq_rev_fnat`), so its real mass at
`X` is the iid mass summed over the fiber `{ā | -(fnat ā)·2^{−pre ā} = X}`. -/
theorem syracZ_toReal_eq_tsum_fnat (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    ((syracZ (n - mZero x)) X).toReal
      = ∑' ā : Fin (n - mZero x) → ℕ,
          if -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                  * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
            then ((geomHalf.iid (n - mZero x)) ā).toReal else 0 := by
  rw [syracZ_eq_rev_fnat, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun ā => by split_ifs; exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top])]
  refine tsum_congr fun ā => ?_
  by_cases h : -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
      * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun he => h he.symm), ite_eq_right h, ENNReal.toReal_zero]

theorem solvable_iff_fmapZ (k : ℕ) [NeZero (3 ^ k)] (ā : Fin k → ℕ) (M : ℕ) :
    (3 ^ k ∣ (M * 2 ^ pre ā k + fnat k ā))
      ↔ (M : ZMod (3 ^ k))
          = -((fnat k ā : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k) := by
  have hunit := two_mul_inv_zmod_three_pow k
  have hinv : (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k * 2 ^ pre ā k = 1 := by
    rw [← mul_pow, mul_comm, hunit, one_pow]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    have hM : (M : ZMod (3 ^ k)) * 2 ^ pre ā k = -(fnat k ā : ZMod (3 ^ k)) := by
      linear_combination h
    calc (M : ZMod (3 ^ k))
        = ((M : ZMod (3 ^ k)) * 2 ^ pre ā k) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k := by
          rw [mul_assoc, mul_comm (2 ^ pre ā k), hinv, mul_one]
      _ = -((fnat k ā : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k) := by
          rw [hM]; ring
  · intro h
    rw [h]
    linear_combination (-(fnat k ā : ZMod (3 ^ k))) * hinv

theorem perNHarmonic_eq_sum_cn (x : ℝ) (E : Set ℕ) (n : ℕ)
    (_hx : Real.exp 1024 ≤ x) (_hkn : n - mZero x ≤ nZero x) :
    perNHarmonic x E n
      = ∑ X : ZMod (3 ^ (n - mZero x)), perNGoodMass x n X * cn x E n X := by
  classical
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  -- LHS: solvability mask → residue fiber (`solvable_iff_fmapZ`), inner `M`-sum factors
  have hLHS : perNHarmonic x E n
      = (3 : ℝ) ^ (n - mZero x) * ∑' ā : Fin (n - mZero x) → ℕ,
          (if goodTuple x (n - mZero x) ā then
              ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
                * ∑' M : ℕ, (if Eprime x E M
                    ∧ (M : ZMod (3 ^ (n - mZero x)))
                        = -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x))
                  then (M : ℝ)⁻¹ else 0)
            else 0) := by
    rw [perNHarmonic]
    congr 1
    refine tsum_congr fun ā => ?_
    by_cases hg : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left hg, ← tsum_mul_left]
      refine tsum_congr fun M => ?_
      by_cases hEp : Eprime x E M
      · by_cases hc : (M : ZMod (3 ^ (n - mZero x)))
            = -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x))
        · rw [ite_eq_left ⟨hg, hEp,
              (solvable_iff_fmapZ (n - mZero x) ā M).mpr hc⟩, ite_eq_left ⟨hEp, hc⟩,
              div_eq_mul_inv]
        · rw [ite_eq_right (fun h =>
              hc ((solvable_iff_fmapZ (n - mZero x) ā M).mp h.2.2)),
            ite_eq_right (fun h => hc h.2), mul_zero]
      · rw [ite_eq_right (fun h => hEp h.2.1), ite_eq_right (fun h => hEp h.1), mul_zero]
    · rw [ite_eq_right hg]
      exact (tsum_congr fun M => ite_eq_right (fun h => hg h.1)).trans tsum_zero
  -- summability of the good-restricted fiber (via the iid form, `iid_fiber_summable`)
  have hsummG : ∀ X : ZMod (3 ^ (n - mZero x)),
      Summable (fun ā : Fin (n - mZero x) → ℕ =>
        if goodTuple x (n - mZero x) ā
            ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0) := by
    intro X
    refine (iid_fiber_summable (n - mZero x)
      (fun ā => goodTuple x (n - mZero x) ā
        ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X)).congr fun ā => ?_
    by_cases h : goodTuple x (n - mZero x) ā
        ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
    · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1.1,
        ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  -- RHS termwise: push `cn X` into the `ā`-tsum of `perNGoodMass X`
  have hRHS : ∀ X : ZMod (3 ^ (n - mZero x)),
      perNGoodMass x n X * cn x E n X
        = ∑' ā : Fin (n - mZero x) → ℕ,
            (if goodTuple x (n - mZero x) ā
                ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                    * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
              then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
            * ((3 : ℝ) ^ (n - mZero x)
                * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                    then (M : ℝ)⁻¹ else 0)) := by
    intro X
    rw [perNGoodMass, cn, ← tsum_mul_right]
  rw [hLHS, Finset.sum_congr rfl (fun X _ => hRHS X),
    (Summable.tsum_finsetSum (fun (X : ZMod (3 ^ (n - mZero x))) _ =>
      (hsummG X).mul_right ((3 : ℝ) ^ (n - mZero x)
        * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
            then (M : ℝ)⁻¹ else 0)))).symm, ← tsum_mul_left]
  refine tsum_congr fun ā => ?_
  by_cases hg : goodTuple x (n - mZero x) ā
  · -- collapse the finite `∑_X`: only `X = F ā` survives
    have hterm : ∀ X : ZMod (3 ^ (n - mZero x)),
        (if goodTuple x (n - mZero x) ā
            ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
          * ((3 : ℝ) ^ (n - mZero x)
              * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                  then (M : ℝ)⁻¹ else 0))
        = if -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
              * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
              * ((3 : ℝ) ^ (n - mZero x)
                  * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                      then (M : ℝ)⁻¹ else 0))
          else 0 := by
      intro X
      by_cases hX : -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
      · rw [ite_eq_left ⟨hg, hX⟩, ite_eq_left hX]
      · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX, zero_mul]
    rw [ite_eq_left hg, Finset.sum_congr rfl (fun X _ => hterm X),
      Finset.sum_ite_eq Finset.univ
        (-((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)))
        (fun X => ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
          * ((3 : ℝ) ^ (n - mZero x)
              * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                  then (M : ℝ)⁻¹ else 0))),
      ite_eq_left (Finset.mem_univ _)]
    ring
  · rw [ite_eq_right hg, mul_zero]
    exact (Finset.sum_eq_zero fun X _ => by
      rw [ite_eq_right (fun h => hg h.1), zero_mul]).symm

theorem Nstar_odd {k : ℕ} (ā : Fin k → ℕ) (hpos : ∀ i, 1 ≤ ā i) {M : ℕ} (hM : M % 2 = 1)
    (hdvd : 3 ^ k ∣ (M * 2 ^ pre ā k + fnat k ā)) :
    ((M * 2 ^ pre ā k + fnat k ā) / 3 ^ k) % 2 = 1 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · subst hk0
    have h0 : pre ā 0 = 0 := by simp [pre]
    have hf0 : fnat 0 ā = 0 := by simp [fnat]
    simpa [h0, hf0] using hM
  · obtain ⟨N, hN⟩ := hdvd
    rw [hN, Nat.mul_div_cancel_left N (by positivity)]
    have hf := fnat_odd hk1 ā hpos
    have h3 : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hNprod : (3 ^ k * N) % 2 = N % 2 := by
      rw [Nat.mul_mod, h3, one_mul]; omega
    obtain ⟨c, hc⟩ := (dvd_pow_self 2
      (by have := pre_pos hk1 ā hpos (m := k) hk1; omega : pre ā k ≠ 0)).mul_left M
    omega

set_option maxHeartbeats 1600000 in
open Classical in

theorem Nstar_mem_logWindow_atX :
    ∀ x : ℝ, X_NstarWindow ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ ā : Fin (n - mZero x) → ℕ, goodTuple x (n - mZero x) ā →
          ∀ M : ℕ, M % 2 = 1 →
            Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x ≤ (M : ℝ) →
            (M : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x →
            3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) →
            ((M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) / 3 ^ (n - mZero x))
              ∈ logWindow y (y ^ alpha) := by
  classical
  have htwo := two_mZero_le_of_mem_Iy_at
  set x₁ : ℝ := X_twoMZero with hx₁def
  rw [show X_NstarWindow = max (Real.exp 1073741824) x₁ from rfl]
  intro x hx y hy n hn ā hg M hModd hMlo hMhi hdvd
  have hxbig : Real.exp 1073741824 ≤ x := le_trans (le_max_left _ _) hx
  have hxx1 : x₁ ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxbig
  have hL : (1073741824 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1073741824]; exact Real.log_le_log (Real.exp_pos _) hxbig
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hy0 : (0 : ℝ) < y := by
    rcases (by simpa [Set.mem_insert_iff] using hy : y = x ^ alpha ∨ y = x ^ alpha ^ 2) with h | h <;>
      rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have hx1024 : Real.exp 1024 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hxbig
  -- `E'` dominates the modulus (window floor), so the guard is comfortable: `2·fnat ≤ M·2^{pre}`
  obtain ⟨hS1, -, -⟩ := cn_window_size hx1024 hkn (m := mZero x)
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    have h32 : (0 : ℝ) < 2 * (3 : ℝ) ^ (n - mZero x) + 2 := by positivity
    linarith [hS1, hMlo]
  have hM3nat : 2 * 3 ^ (n - mZero x) ≤ M := by
    have hR : ((2 * 3 ^ (n - mZero x) : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith [hS1, hMlo]
    exact_mod_cast hR
  have hf2 : 2 * fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) :=
    calc 2 * fnat (n - mZero x) ā
        ≤ (2 * 3 ^ (n - mZero x)) * 2 ^ pre ā (n - mZero x) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul le_rfl (fnat_lt_pow_mul _ ā).le
      _ ≤ M * 2 ^ pre ā (n - mZero x) := Nat.mul_le_mul hM3nat le_rfl
  have hf2R : 2 * (fnat (n - mZero x) ā : ℝ) ≤ (M : ℝ) * 2 ^ pre ā (n - mZero x) := by
    exact_mod_cast hf2
  -- rpow margin arithmetic: `log^{0.8}·log(4/3) ≥ log^{0.7} + log^{0.6}·log 2 + log 2`
  have ht6nn : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht7nn : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht8nn : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht61 : (1 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) :=
    calc (1 : ℝ) = (1 : ℝ) ^ (0.6 : ℝ) := (Real.one_rpow _).symm
      _ ≤ Real.log x ^ (0.6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hL01 : (8 : ℝ) ≤ Real.log x ^ (0.1 : ℝ) := by
    have h8 : ((1073741824 : ℝ)) ^ ((0.1 : ℝ)) = 8 := by
      rw [show (1073741824 : ℝ) = (8 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (8 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
        show ((10 : ℕ) : ℝ) * (0.1 : ℝ) = 1 by push_cast; norm_num, Real.rpow_one]
    have h := Real.rpow_le_rpow (by norm_num) hL (by norm_num : (0 : ℝ) ≤ (0.1 : ℝ))
    rwa [h8] at h
  have hsplit87 : Real.log x ^ (0.1 : ℝ) * Real.log x ^ (0.7 : ℝ) = Real.log x ^ (0.8 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hsplit76 : Real.log x ^ (0.1 : ℝ) * Real.log x ^ (0.6 : ℝ) = Real.log x ^ (0.7 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hl43_lb : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h34 : Real.log (3 / 4 : ℝ) ≤ 3 / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log ((3 / 4 : ℝ)⁻¹) = -Real.log (3 / 4 : ℝ) := Real.log_inv _
    rw [show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num] at hinv
    linarith
  have hA : 8 * Real.log x ^ (0.7 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := by
    rw [← hsplit87]; exact mul_le_mul_of_nonneg_right hL01 ht7nn
  have hB : 8 * Real.log x ^ (0.6 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := by
    rw [← hsplit76]; exact mul_le_mul_of_nonneg_right hL01 ht6nn
  have hD : Real.log x ^ (0.6 : ℝ) * Real.log 2 ≤ Real.log x ^ (0.6 : ℝ) :=
    mul_le_of_le_one_right ht6nn hlog2le1
  have hE : Real.log x ^ (0.8 : ℝ) * (1 / 4) ≤ Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) :=
    mul_le_mul_of_nonneg_left hl43_lb ht8nn
  have hmargin : Real.log x ^ (0.7 : ℝ) + Real.log x ^ (0.6 : ℝ) * Real.log 2 + Real.log 2
      ≤ Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) := by linarith
  -- `log M` window bounds
  have hlml : -Real.log x ^ (0.7 : ℝ) + (mZero x : ℝ) * Real.log (4 / 3) + Real.log x
      ≤ Real.log (M : ℝ) := by
    have hlopos : (0 : ℝ) < Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
      positivity
    have h := Real.log_le_log hlopos hMlo
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h
  have hlmh : Real.log (M : ℝ)
      ≤ Real.log x ^ (0.7 : ℝ) + (mZero x : ℝ) * Real.log (4 / 3) + Real.log x := by
    have h := Real.log_le_log hMposR hMhi
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h
  -- good-tuple prefix bound at full length: `|pre − 2k| < log^{0.6}`
  have habs := hg.2 (n - mZero x) le_rfl
  rw [abs_lt] at habs
  have hPlo : 2 * ((n - mZero x : ℕ) : ℝ) - Real.log x ^ (0.6 : ℝ)
      ≤ (pre ā (n - mZero x) : ℝ) := by linarith [habs.1]
  have hPhi : (pre ā (n - mZero x) : ℝ)
      ≤ 2 * ((n - mZero x : ℕ) : ℝ) + Real.log x ^ (0.6 : ℝ) := by linarith [habs.2]
  have hPlo2 : 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2
        - Real.log x ^ (0.6 : ℝ) * Real.log 2
      ≤ (pre ā (n - mZero x) : ℝ) * Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right hPlo hlog2pos.le]
  have hPhi2 : (pre ā (n - mZero x) : ℝ) * Real.log 2
      ≤ 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2
        + Real.log x ^ (0.6 : ℝ) * Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right hPhi hlog2pos.le]
  -- `2·log 2 = log(4/3) + log 3`, and `m₀ + (n − m₀) = n`
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hl43eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  have e2l : ((n - mZero x : ℕ) : ℝ) * Real.log (4 / 3)
      = 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2 - ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
    rw [hl43eq]; ring
  have hm0n : mZero x ≤ n := by have := htwo x hxx1 y hy n hn; omega
  have e3 : (mZero x : ℝ) + ((n - mZero x : ℕ) : ℝ) = (n : ℝ) := by
    push_cast [Nat.cast_sub hm0n]; ring
  have e3l : (mZero x : ℝ) * Real.log (4 / 3) + ((n - mZero x : ℕ) : ℝ) * Real.log (4 / 3)
      = (n : ℝ) * Real.log (4 / 3) := by rw [← add_mul, e3]
  -- `I_y` endpoint bounds, multiplied through by `log(4/3)`
  have hIy1 : Real.log y - Real.log x + Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3)
      ≤ (n : ℝ) * Real.log (4 / 3) := by
    have h := (mem_Iy_bounds hn).1
    rw [IyLo] at h
    have h' := mul_le_mul_of_nonneg_right h hl43pos.le
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hl43pos),
      Real.log_div (ne_of_gt hy0) (ne_of_gt hxpos)] at h'
    linarith
  have hIy2 : (n : ℝ) * Real.log (4 / 3)
      ≤ alpha * Real.log y - Real.log x - Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) := by
    have h := (mem_Iy_bounds hn).2
    rw [IyHi] at h
    have h' := mul_le_mul_of_nonneg_right h hl43pos.le
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hl43pos),
      Real.log_div (Real.rpow_pos_of_pos hy0 alpha).ne' (ne_of_gt hxpos),
      Real.log_rpow hy0] at h'
    linarith
  -- the two multiplicative bounds on `Q = M·2^{pre}`
  have hQpos : (0 : ℝ) < (M : ℝ) * 2 ^ pre ā (n - mZero x) :=
    mul_pos hMposR (by positivity)
  have e1 : Real.log ((M : ℝ) * 2 ^ pre ā (n - mZero x))
      = Real.log (M : ℝ) + (pre ā (n - mZero x) : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hQlo : 2 * y * (3 : ℝ) ^ (n - mZero x) ≤ (M : ℝ) * 2 ^ pre ā (n - mZero x) := by
    have h2y3pos : (0 : ℝ) < 2 * y * (3 : ℝ) ^ (n - mZero x) :=
      mul_pos (mul_pos two_pos hy0) (by positivity)
    have tlo : Real.log (2 * y * (3 : ℝ) ^ (n - mZero x))
        = Real.log 2 + Real.log y + ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_pow]
    have hlog : Real.log (2 * y * (3 : ℝ) ^ (n - mZero x))
        ≤ Real.log ((M : ℝ) * 2 ^ pre ā (n - mZero x)) := by
      rw [tlo, e1]
      linarith [hlml, hPlo2, e2l, e3l, hIy1, hmargin]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log h2y3pos, Real.exp_log hQpos] at h
  have hQhi : 2 * ((M : ℝ) * 2 ^ pre ā (n - mZero x))
      ≤ y ^ alpha * (3 : ℝ) ^ (n - mZero x) := by
    have hyapos : (0 : ℝ) < y ^ alpha * (3 : ℝ) ^ (n - mZero x) :=
      mul_pos (Real.rpow_pos_of_pos hy0 _) (by positivity)
    have thi : Real.log (y ^ alpha * (3 : ℝ) ^ (n - mZero x))
        = alpha * Real.log y + ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hy0 alpha).ne' (by positivity),
        Real.log_rpow hy0, Real.log_pow]
    have hlog : Real.log (2 * ((M : ℝ) * 2 ^ pre ā (n - mZero x)))
        ≤ Real.log (y ^ alpha * (3 : ℝ) ^ (n - mZero x)) := by
      rw [thi, Real.log_mul (by norm_num) hQpos.ne', e1]
      linarith [hlmh, hPhi2, e2l, e3l, hIy2, hmargin]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (mul_pos two_pos hQpos), Real.exp_log hyapos] at h
  -- exact real value of `N*`, then the window bounds
  obtain ⟨N, hN⟩ := hdvd
  have hcastN : (((M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
        / 3 ^ (n - mZero x) : ℕ) : ℝ)
      = ((M : ℝ) * 2 ^ pre ā (n - mZero x) + (fnat (n - mZero x) ā : ℝ))
          / 3 ^ (n - mZero x) := by
    rw [hN, Nat.mul_div_cancel_left N (by positivity)]
    have hNR : (M : ℝ) * 2 ^ pre ā (n - mZero x) + (fnat (n - mZero x) ā : ℝ)
        = 3 ^ (n - mZero x) * (N : ℝ) := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) hN
      push_cast at h
      exact h
    rw [hNR, mul_div_cancel_left₀ _ (by positivity : ((3 : ℝ) ^ (n - mZero x)) ≠ 0)]
  have hfnn : (0 : ℝ) ≤ (fnat (n - mZero x) ā : ℝ) := Nat.cast_nonneg _
  rw [mem_logWindow_iff]
  refine ⟨Nstar_odd ā hg.1 hModd ⟨N, hN⟩, ?_, ?_⟩
  · rw [hcastN, le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x))]
    have hy3 : (0 : ℝ) ≤ y * (3 : ℝ) ^ (n - mZero x) := by positivity
    linarith [hQlo, hfnn]
  · rw [hcastN, div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x))]
    linarith [hQhi, hf2R, hQpos]

/-- **`N*` cast to ℝ** — the exact-division value `(M·2^{pre ā} + fnat)/3^k` as a real quotient
(the division is exact by the affine divisibility). -/
theorem Nstar_cast {k : ℕ} (ā : Fin k → ℕ) {M : ℕ}
    (hdvd : 3 ^ k ∣ (M * 2 ^ pre ā k + fnat k ā)) :
    (((M * 2 ^ pre ā k + fnat k ā) / 3 ^ k : ℕ) : ℝ)
      = ((M : ℝ) * 2 ^ pre ā k + (fnat k ā : ℝ)) / 3 ^ k := by
  obtain ⟨N, hN⟩ := hdvd
  rw [hN, Nat.mul_div_cancel_left N (by positivity)]
  have hNR : (M : ℝ) * 2 ^ pre ā k + (fnat k ā : ℝ) = 3 ^ k * (N : ℝ) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) hN
    push_cast at h
    exact h
  rw [hNR, mul_div_cancel_left₀ _ (by positivity : ((3 : ℝ) ^ k) ≠ 0)]

theorem perNHarmonic_le_at :
    ∀ x : ℝ, max X_cnBound (Real.exp 1024) ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          perNHarmonic x E n ≤ 4 * (Real.log x) ^ (0.7 : ℝ) := by
  classical
  have hcn := cn_bound_at
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set xcn : ℝ := X_cnBound with hxcndef
  have hCcn : (0 : ℝ) < Ccn := by norm_num
  intro x hx E hE y hy n hn
  have hxcn : xcn ≤ x := le_trans (le_max_left _ _) hx
  have hx1024 : Real.exp 1024 ≤ x := le_trans (le_max_right _ _) hx
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  rw [perNHarmonic_eq_sum_cn x E n hx1024 hkn]
  -- pointwise `perNGoodMass ≤ syracZ` (drop the good-restriction)
  have hpoint : ∀ X : ZMod (3 ^ (n - mZero x)),
      perNGoodMass x n X ≤ ((syracZ (n - mZero x)) X).toReal := by
    intro X
    rw [perNGoodMass_eq_iid, syracZ_toReal_eq_tsum_fnat]
    refine (iid_fiber_summable _ _).tsum_le_tsum (fun ā => ?_) (iid_fiber_summable _ _)
    by_cases hgx : goodTuple x (n - mZero x) ā
        ∧ -((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)) = X
    · rw [ite_eq_left hgx, ite_eq_left hgx.2]
    · rw [ite_eq_right hgx]; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  -- total `syracZ` mass is `1`
  have hmass1 : ∑ X : ZMod (3 ^ (n - mZero x)), ((syracZ (n - mZero x)) X).toReal = 1 := by
    have h1 : ∑ X : ZMod (3 ^ (n - mZero x)), (syracZ (n - mZero x)) X = 1 := by
      have h := (syracZ (n - mZero x)).tsum_coe
      rwa [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun X _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  calc ∑ X : ZMod (3 ^ (n - mZero x)), perNGoodMass x n X * cn x E n X
      ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          ((syracZ (n - mZero x)) X).toReal * (Ccn * Real.log x ^ (0.7 : ℝ)) :=
        Finset.sum_le_sum fun X _ => mul_le_mul (hpoint X) (hcn x hxcn E hE y hy n hn X)
          (cn_nonneg x E n X) ENNReal.toReal_nonneg
    _ = Ccn * Real.log x ^ (0.7 : ℝ) := by rw [← Finset.sum_mul, hmass1, one_mul]

set_option maxHeartbeats 1600000 in
open Classical in
/-- Universal-cutoff form of `perNTerm_harmonic_approx_atC` (X-chase). -/
theorem perNTerm_harmonic_approx_atCX :
    ∀ x : ℝ, X_perNHarm ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNTerm x E y n - perNHarmonic x E n / ((alpha - 1) / 2 * Real.log y)|
            ≤ C_perNHarm * (Real.log x) ^ (-c_perNHarm) / ((alpha - 1) / 2 * Real.log y) := by
  rw [show c_perNHarm = 0.3 from rfl]
  classical
  have hw := windowMass_estimate_atCX
  set xw : ℝ := X_windowBase with hxwdef
  have hDlbAll := windowMass_ge_clog_at
  have hHAll := perNHarmonic_le_at
  -- (`set` the pinned constants FIRST, then obtain `Nstar_mem_logWindow` — its statement
  -- carries `4/3` literals that `set Cw := 3`/`set CH := 4` must not abstract)
  set Cw : ℝ := (3 : ℝ) with hCwdef
  set cD : ℝ := (1 / 10000 : ℝ) with hcDdef
  set CH : ℝ := (4 : ℝ) with hCHdef
  set xD : ℝ := (2 : ℝ) ^ (2000 : ℝ) with hxDdef
  set xH : ℝ := max X_cnBound (Real.exp 1024) with hxHdef
  have hCwpos : (0 : ℝ) < Cw := by rw [hCwdef]; norm_num
  have hcDpos : (0 : ℝ) < cD := by rw [hcDdef]; norm_num
  have hCHpos : (0 : ℝ) < CH := by rw [hCHdef]; norm_num
  have hNwin := Nstar_mem_logWindow_atX
  set xN : ℝ := X_NstarWindow with hxNdef
  have halpha1 : (0 : ℝ) < alpha - 1 := by norm_num [alpha]
  have hC1nn : (0 : ℝ) ≤ Cw / cD := (div_pos hCwpos hcDpos).le
  have hC2nn : (0 : ℝ) ≤ 2 * Cw / (alpha - 1) :=
    div_nonneg (by linarith [hCwpos]) halpha1.le
  set Cε : ℝ := 2 + 3 * (Cw / cD) + 2 * Cw / (alpha - 1) with hCεdef
  have hCεpos : 0 < Cε := by rw [hCεdef]; linarith
  have hCeq : C_perNHarm = Cε * CH := by
    rw [hCεdef, hCwdef, hcDdef, hCHdef]; unfold C_perNHarm C_epsPerNHarm; norm_num
  rw [hCeq]
  rw [show X_perNHarm = max (max xw xD) (max (max xH xN) (max (Real.exp 1024) (Real.exp Cε)))
    from rfl]
  intro x hx E hE y hy n hn
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxw, hxD⟩, ⟨hxH, hxN⟩, hx1024, hxCε⟩ := hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx1024
  have hL1024 : (1024 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1024]; exact Real.log_le_log (Real.exp_pos _) hx1024
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hLCε : Cε ≤ Real.log x := by
    rw [← Real.log_exp Cε]; exact Real.log_le_log (Real.exp_pos _) hxCε
  have ha1 : (1 : ℝ) ≤ alpha := by norm_num [alpha]
  have ha2 : (1 : ℝ) ≤ alpha ^ 2 := by norm_num [alpha]
  have hlogy : Real.log x ≤ Real.log y := by
    rcases (by simpa [Set.mem_insert_iff] using hy :
        y = x ^ alpha ∨ y = x ^ alpha ^ 2) with h | h <;> rw [h, Real.log_rpow hxpos]
    · linarith only [mul_nonneg (by linarith only [ha1] : (0 : ℝ) ≤ alpha - 1) hLpos.le]
    · linarith only [mul_nonneg (by linarith only [ha2] : (0 : ℝ) ≤ alpha ^ 2 - 1) hLpos.le]
  set nrm := (alpha - 1) / 2 * Real.log y with hnrmdef
  have hnrmlb : (alpha - 1) / 2 * Real.log x ≤ nrm := by
    rw [hnrmdef]; exact mul_le_mul_of_nonneg_left hlogy (by linarith)
  have hnrmpos : (0 : ℝ) < nrm :=
    lt_of_lt_of_le (mul_pos (by linarith) hLpos) hnrmlb
  set D := windowMass y (y ^ alpha) with hDdef
  have hDest : |D - nrm| ≤ Cw := hw x hxw y hy
  have hDub : D ≤ nrm + Cw := by have := (abs_le.mp hDest).2; linarith
  have hDlb2 : nrm - Cw ≤ D := by have := (abs_le.mp hDest).1; linarith
  have hDlbL : cD * Real.log x ≤ D := hDlbAll x hxD y hy
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (mul_pos hcDpos hLpos) hDlbL
  have hC1L : Cw * Real.log x ≤ Cw / cD * D := by
    have h := mul_le_mul_of_nonneg_left hDlbL hC1nn
    calc Cw * Real.log x = Cw / cD * (cD * Real.log x) := by
          field_simp
      _ ≤ Cw / cD * D := h
  have hC2L : Cw * Real.log x ≤ 2 * Cw / (alpha - 1) * nrm := by
    have h := mul_le_mul_of_nonneg_left hnrmlb hC2nn
    calc Cw * Real.log x = 2 * Cw / (alpha - 1) * ((alpha - 1) / 2 * Real.log x) := by
          field_simp
      _ ≤ 2 * Cw / (alpha - 1) * nrm := h
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have h3M : ∀ M : ℕ, Eprime x E M → 2 * (3 : ℝ) ^ (n - mZero x) + 2 ≤ (M : ℝ) := fun M hEp =>
    le_trans (cn_window_size hx1024 hkn (m := mZero x)).1 hEp.2.2.2.1
  have h3LM : ∀ M : ℕ, Eprime x E M →
      (3 : ℝ) ^ (n - mZero x) * Real.log x ≤ (M : ℝ) := fun M hEp =>
    le_trans (three_pow_log_le_window hx1024 hkn) hEp.2.2.2.1
  -- the two masked integrand families: `A1` = (5.19) point masses, `G2` = harmonic terms
  set A1 : (Fin (n - mZero x) → ℕ) → ℕ → ℝ := fun ā M =>
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
      (if 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) then
        (logUnifOdd y (y ^ alpha)
          ((M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā) / 3 ^ (n - mZero x))).toReal
      else 0)
    else 0 with hA1def
  set G2 : (Fin (n - mZero x) → ℕ) → ℕ → ℝ := fun ā M =>
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
    then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ) else 0 with hG2def
  have hA1nn : ∀ ā M, 0 ≤ A1 ā M := by
    intro ā M; rw [hA1def]; dsimp only
    split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have hG2nn : ∀ ā M, 0 ≤ G2 ā M := by
    intro ā M; rw [hG2def]; dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  -- the (5.19) termwise band: `cL·(3^k·G2) ≤ A1 ≤ cU·(3^k·G2)`
  have hband : ∀ ā M,
      (Real.log x - Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) ≤ A1 ā M
      ∧ A1 ā M ≤ (Real.log x + Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) := by
    intro ā M
    rw [hA1def, hG2def]; dsimp only
    by_cases hcond : goodTuple x (n - mZero x) ā ∧ Eprime x E M
    · obtain ⟨hg, hEp⟩ := hcond
      by_cases hdvd : 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
      · rw [ite_eq_left ⟨hg, hEp, hdvd⟩, ite_eq_left ⟨hg, hEp⟩, ite_eq_left hdvd]
        -- window/size facts for this (ā, M)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x) := by positivity
        have h2Ppos : (0 : ℝ) < (2 : ℝ) ^ pre ā (n - mZero x) := by positivity
        have hM2 : 2 * (3 : ℝ) ^ (n - mZero x) + 2 ≤ (M : ℝ) := h3M M hEp
        have hML : (3 : ℝ) ^ (n - mZero x) * Real.log x ≤ (M : ℝ) := h3LM M hEp
        have hMpos : (0 : ℝ) < (M : ℝ) := by linarith [h3pos]
        have hfQR : (fnat (n - mZero x) ā : ℝ)
            < (3 : ℝ) ^ (n - mZero x) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          exact_mod_cast fnat_lt_pow_mul (n - mZero x) ā
        have hfnn : (0 : ℝ) ≤ (fnat (n - mZero x) ā : ℝ) := Nat.cast_nonneg _
        have hQpos : (0 : ℝ) < (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) :=
          mul_pos hMpos h2Ppos
        have h2f : 2 * (fnat (n - mZero x) ā : ℝ)
            ≤ (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          linarith only [hfQR,
            mul_nonneg (by linarith only [hM2] :
              (0 : ℝ) ≤ (M : ℝ) - 2 * (3 : ℝ) ^ (n - mZero x)) h2Ppos.le]
        have hfL : (fnat (n - mZero x) ā : ℝ) * Real.log x
            ≤ (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          linarith only [mul_le_mul_of_nonneg_right hfQR.le hLpos.le,
            mul_nonneg
              (by linarith only [hML] :
                (0 : ℝ) ≤ (M : ℝ) - (3 : ℝ) ^ (n - mZero x) * Real.log x)
              h2Ppos.le]
        have hQfpos : (0 : ℝ)
            < (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) + (fnat (n - mZero x) ā : ℝ) := by
          linarith [h2f, hQpos, hfnn]
        -- evaluate the point mass at `N*`
        have hNmem := hNwin x hxN y hy n hn ā hg M hEp.1 hEp.2.2.2.1 hEp.2.2.2.2 hdvd
        have hval : (logUnifOdd y (y ^ alpha)
              ((M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
                / 3 ^ (n - mZero x))).toReal
            = (3 : ℝ) ^ (n - mZero x)
              / (((M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) + (fnat (n - mZero x) ā : ℝ)) * D) := by
          rw [logUnifOdd_apply_toReal_of_mem ⟨_, hNmem⟩ hNmem, Nstar_cast ā hdvd,
            inv_div, div_div, ← hDdef]
        have hharm : ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ)
            = ((M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x))⁻¹ := by
          rw [mul_inv, div_eq_mul_inv]; exact mul_comm _ _
        rw [hval, hharm]
        set QR := (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) with hQRdef
        set fR := (fnat (n - mZero x) ā : ℝ) with hfRdef
        -- the two cross-multiplied cores (exact positive combinations; see handoff plan)
        have hQmf : (0 : ℝ) < QR - fR := by linarith only [h2f, hQpos, hfnn]
        have hcoreUPm : Real.log x * nrm * QR ≤ (Real.log x + Cε) * ((QR - fR) * D) := by
          have hB1 := mul_nonneg (mul_nonneg hQpos.le hLpos.le)
            (by linarith only [hDlb2] : (0 : ℝ) ≤ D + Cw - nrm)
          have hB2 := mul_nonneg hQpos.le
            (by linarith only [hC1L] : (0 : ℝ) ≤ Cw / cD * D - Cw * Real.log x)
          have hB3 := mul_nonneg hDpos.le
            (by linarith only [hfL] : (0 : ℝ) ≤ QR - fR * Real.log x)
          have hB4 := mul_nonneg hDpos.le (by linarith only [h2f] : (0 : ℝ) ≤ QR - 2 * fR)
          have hB5 := mul_nonneg (mul_nonneg hC1nn hDpos.le)
            (by linarith only [h2f] : (0 : ℝ) ≤ QR - 2 * fR)
          have hB6 := mul_nonneg (mul_nonneg (by linarith only [hC1nn, hC2nn] :
            (0 : ℝ) ≤ Cw / cD + 2 * Cw / (alpha - 1)) hQmf.le) hDpos.le
          rw [hCεdef]
          linarith only [hB1, hB2, hB3, hB4, hB5, hB6]
        have hcoreUP : Real.log x * nrm * QR ≤ (Real.log x + Cε) * ((QR + fR) * D) := by
          refine hcoreUPm.trans (mul_le_mul_of_nonneg_left ?_
            (by linarith only [hCεpos, hLpos]))
          exact mul_le_mul_of_nonneg_right (by linarith only [hfnn]) hDpos.le
        have haL : (0 : ℝ) ≤ Real.log x - Cε := by linarith only [hLCε]
        have hs1 : (QR + fR) * Real.log x ≤ QR * (Real.log x + 1) := by linarith only [hfL]
        have hs2 : (Real.log x - Cε) * (nrm + Cw) * (Real.log x + 1)
            ≤ Real.log x * Real.log x * nrm := by
          have hA1 := mul_nonneg hLpos.le
            (by linarith only [hC2L] :
              (0 : ℝ) ≤ 2 * Cw / (alpha - 1) * nrm - Cw * Real.log x)
          have hA2 := mul_nonneg
            (by linarith only [hC1nn, hCεdef] : (0 : ℝ) ≤ Cε - 1 - 2 * Cw / (alpha - 1))
            (mul_nonneg hLpos.le hnrmpos.le)
          have hA3 := mul_nonneg
            (by linarith only [hC1nn, hC2nn, hCεdef] : (0 : ℝ) ≤ Cε - 1)
            (mul_nonneg hLpos.le hCwpos.le)
          have hA4 := mul_nonneg hCεpos.le hnrmpos.le
          have hA5 := mul_nonneg hCεpos.le hCwpos.le
          linarith only [hA1, hA2, hA3, hA4, hA5]
        have hcoreDOWN : (Real.log x - Cε) * ((QR + fR) * D) ≤ Real.log x * nrm * QR := by
          have hA : (Real.log x - Cε) * ((QR + fR) * D) * Real.log x
              ≤ (Real.log x - Cε) * (QR * (Real.log x + 1)) * D := by
            have h := mul_le_mul_of_nonneg_left hs1 (mul_nonneg haL hDpos.le)
            linarith only [h]
          have hB : (Real.log x - Cε) * (QR * (Real.log x + 1)) * D
              ≤ (Real.log x - Cε) * (QR * (Real.log x + 1)) * (nrm + Cw) :=
            mul_le_mul_of_nonneg_left hDub
              (mul_nonneg haL (mul_nonneg hQpos.le (by linarith only [hLpos])))
          have hC : (Real.log x - Cε) * (QR * (Real.log x + 1)) * (nrm + Cw)
              ≤ Real.log x * nrm * QR * Real.log x := by
            have h := mul_le_mul_of_nonneg_left hs2 hQpos.le
            linarith only [h]
          exact le_of_mul_le_mul_right (hA.trans (hB.trans hC)) hLpos
        constructor
        · -- DOWN: `cL·3^k/QR ≤ 3^k/((QR−fR)·D)`
          rw [show (Real.log x - Cε) / (Real.log x * nrm)
                * ((3 : ℝ) ^ (n - mZero x) * QR⁻¹)
              = (Real.log x - Cε) * (3 : ℝ) ^ (n - mZero x) / (Real.log x * nrm * QR) by
            rw [← div_eq_mul_inv, div_mul_div_comm, mul_assoc]]
          rw [div_le_div_iff₀ (mul_pos (mul_pos hLpos hnrmpos) hQpos)
            (mul_pos hQfpos hDpos)]
          linarith only [mul_le_mul_of_nonneg_left hcoreDOWN h3pos.le]
        · -- UP: `3^k/((QR−fR)·D) ≤ cU·3^k/QR`
          rw [show (Real.log x + Cε) / (Real.log x * nrm)
                * ((3 : ℝ) ^ (n - mZero x) * QR⁻¹)
              = (Real.log x + Cε) * (3 : ℝ) ^ (n - mZero x) / (Real.log x * nrm * QR) by
            rw [← div_eq_mul_inv, div_mul_div_comm, mul_assoc]]
          rw [div_le_div_iff₀ (mul_pos hQfpos hDpos)
            (mul_pos (mul_pos hLpos hnrmpos) hQpos)]
          linarith only [mul_le_mul_of_nonneg_left hcoreUP h3pos.le]
      · rw [ite_eq_right (fun h => hdvd h.2.2), ite_eq_left ⟨hg, hEp⟩, ite_eq_right hdvd]
        constructor <;> simp
    · rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), ite_eq_right hcond]
      constructor <;> simp
  -- summability plumbing (dominating sides)
  have hCSsumm : Summable (fun M : ℕ => if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range
      (⌊Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x⌋₊ + 1)) (fun b hb => ?_)
    rw [ite_eq_right]
    intro hEp
    exact hb (Finset.mem_range.mpr (by have := Nat.le_floor hEp.2.2.2.2; omega))
  have hdomG2 : ∀ ā M, G2 ā M
      ≤ ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ * (if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    intro ā M
    rw [hG2def]; dsimp only
    by_cases h : goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) + fnat (n - mZero x) ā)
    · rw [ite_eq_left h, ite_eq_left h.2.1, div_eq_mul_inv]
    · rw [ite_eq_right h]
      split_ifs
      · positivity
      · simp
  have hG2M : ∀ ā, Summable (fun M => G2 ā M) := fun ā =>
    Summable.of_nonneg_of_le (hG2nn ā) (hdomG2 ā)
      (hCSsumm.mul_left ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹)
  have hgoodsumm : Summable (fun ā : Fin (n - mZero x) → ℕ =>
      if goodTuple x (n - mZero x) ā then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0) := by
    refine (iid_fiber_summable (n - mZero x)
      (fun ā => goodTuple x (n - mZero x) ā)).congr fun ā => ?_
    by_cases h : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1,
        ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  have hG2inner_le : ∀ ā, (∑' M, G2 ā M)
      ≤ (if goodTuple x (n - mZero x) ā then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
        * (∑' M : ℕ, if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    intro ā
    by_cases hgd : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left hgd, ← tsum_mul_left]
      exact (hG2M ā).tsum_le_tsum (hdomG2 ā) (hCSsumm.mul_left _)
    · rw [ite_eq_right hgd, zero_mul]
      have hz : ∀ M, G2 ā M = 0 := by
        intro M; rw [hG2def]; dsimp only
        exact ite_eq_right (fun h => hgd h.1)
      rw [tsum_congr hz, tsum_zero]
  have hG2outer : Summable (fun ā => ∑' M, G2 ā M) :=
    Summable.of_nonneg_of_le (fun ā => tsum_nonneg (hG2nn ā)) hG2inner_le
      (hgoodsumm.mul_right _)
  -- the two tsum-level bounds
  have hPT : perNTerm x E y n = ∑' ā, ∑' M, A1 ā M := by
    rw [hA1def]; exact perNTerm_pointmass x E y n
  have hHeq : perNHarmonic x E n = (3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M := by
    rw [hG2def]; rfl
  have hgMU : ∀ ā, Summable (fun M =>
      (Real.log x + Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M)) := fun ā =>
    ((hG2M ā).mul_left ((3 : ℝ) ^ (n - mZero x))).mul_left _
  have hpullU : ∀ ā, (∑' M, (Real.log x + Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * G2 ā M))
      = (Real.log x + Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * ∑' M, G2 ā M) := fun ā => by
    rw [tsum_mul_left, tsum_mul_left]
  have hgSU : Summable (fun ā => ∑' M, (Real.log x + Cε) / (Real.log x * nrm)
      * ((3 : ℝ) ^ (n - mZero x) * G2 ā M)) :=
    (((hG2outer.mul_left ((3 : ℝ) ^ (n - mZero x))).mul_left _).congr
      (fun ā => (hpullU ā).symm))
  have hUP : perNTerm x E y n
      ≤ (Real.log x + Cε) / (Real.log x * nrm) * perNHarmonic x E n := by
    rw [hPT, hHeq]
    calc (∑' ā, ∑' M, A1 ā M)
        ≤ ∑' ā, ∑' M, (Real.log x + Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) :=
          tsum_tsum_le_tsum_tsum hA1nn (fun ā M => (hband ā M).2) hgMU hgSU
      _ = (Real.log x + Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M) := by
          rw [tsum_congr hpullU, tsum_mul_left, tsum_mul_left]
  have hA1M : ∀ ā, Summable (fun M => A1 ā M) := fun ā =>
    Summable.of_nonneg_of_le (hA1nn ā) (fun M => (hband ā M).2) (hgMU ā)
  have hA1S : Summable (fun ā => ∑' M, A1 ā M) := by
    refine Summable.of_nonneg_of_le (fun ā => tsum_nonneg (hA1nn ā)) (fun ā => ?_) hgSU
    exact (hA1M ā).tsum_le_tsum (fun M => (hband ā M).2) (hgMU ā)
  have hcLnn : (0 : ℝ) ≤ (Real.log x - Cε) / (Real.log x * nrm) :=
    div_nonneg (by linarith [hLCε]) (mul_pos hLpos hnrmpos).le
  have hpullD : ∀ ā, (∑' M, (Real.log x - Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * G2 ā M))
      = (Real.log x - Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * ∑' M, G2 ā M) := fun ā => by
    rw [tsum_mul_left, tsum_mul_left]
  have hDOWN : (Real.log x - Cε) / (Real.log x * nrm) * perNHarmonic x E n
      ≤ perNTerm x E y n := by
    rw [hPT, hHeq]
    calc (Real.log x - Cε) / (Real.log x * nrm)
          * ((3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M)
        = ∑' ā, ∑' M, (Real.log x - Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) := by
          rw [tsum_congr hpullD, tsum_mul_left, tsum_mul_left]
      _ ≤ ∑' ā, ∑' M, A1 ā M :=
          tsum_tsum_le_tsum_tsum
            (fun ā M => mul_nonneg hcLnn (mul_nonneg (by positivity) (hG2nn ā M)))
            (fun ā M => (hband ā M).1) hA1M hA1S
  -- assemble: relative → absolute error via `perNHarmonic_le`
  have hH : perNHarmonic x E n ≤ CH * Real.log x ^ (0.7 : ℝ) :=
    hHAll x hxH E hE y hy n hn
  have hHnn : 0 ≤ perNHarmonic x E n := by
    rw [hHeq]
    exact mul_nonneg (by positivity)
      (tsum_nonneg fun ā => tsum_nonneg fun M => hG2nn ā M)
  obtain ⟨t3, ht3⟩ : ∃ t, t = Real.log x ^ (-(0.3 : ℝ)) := ⟨_, rfl⟩
  have ht3nn : 0 ≤ t3 := by rw [ht3]; positivity
  have ht7eq : Real.log x ^ (0.7 : ℝ) = t3 * Real.log x := by
    rw [ht3, show Real.log x ^ (0.7 : ℝ) = Real.log x ^ (-(0.3 : ℝ) + 1) by norm_num,
      Real.rpow_add hLpos, Real.rpow_one]
  rw [ht7eq] at hH
  set H := perNHarmonic x E n with hHdef
  have hkey : Cε * H / (Real.log x * nrm) ≤ Cε * CH * t3 / nrm := by
    rw [div_le_div_iff₀ (mul_pos hLpos hnrmpos) hnrmpos]
    linarith only [mul_le_mul_of_nonneg_left hH (mul_nonneg hCεpos.le hnrmpos.le)]
  rw [← ht3, abs_le]
  constructor
  · have hid : (Real.log x - Cε) / (Real.log x * nrm) * H - H / nrm
        = -(Cε * H / (Real.log x * nrm)) := by
      field_simp
      ring
    linarith [hDOWN, hid, hkey]
  · have hid : (Real.log x + Cε) / (Real.log x * nrm) * H - H / nrm
        = Cε * H / (Real.log x * nrm) := by
      field_simp
      ring
    linarith [hUP, hid, hkey]

theorem syracZ_sub_perNGoodMass_bound_atCX :
    ∀ x : ℝ, X_syracZsub ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          (∀ X : ZMod (3 ^ (n - mZero x)),
              perNGoodMass x n X ≤ ((syracZ (n - mZero x)) X).toReal) ∧
            ∑ X : ZMod (3 ^ (n - mZero x)),
                (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
              ≤ C_syracZsub * (Real.log x) ^ (-(1 : ℝ)) := by
  classical
  have hwhp := good_tuple_whp_iid_atCX
  set x₀ : ℝ := X_goodWhp with hx₀def
  rw [show X_syracZsub = x₀ from rfl]
  intro x hx E hE y hy n hn
  set k := n - mZero x with hk
  have hkn : k ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  -- abbreviations for the two masked fiber families
  set F : (Fin k → ℕ) → ZMod (3 ^ k) := fun ā =>
    -((fnat k ā : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k) with hF
  -- summability of the full and good-restricted fibers
  have hFsumm : ∀ X : ZMod (3 ^ k),
      Summable (fun ā : Fin k → ℕ => if F ā = X then ((geomHalf.iid k) ā).toReal else 0) :=
    fun X => iid_fiber_summable k (fun ā => F ā = X)
  have hGsumm : ∀ X : ZMod (3 ^ k),
      Summable (fun ā : Fin k → ℕ =>
        if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) :=
    fun X => iid_fiber_summable k (fun ā => goodTuple x k ā ∧ F ā = X)
  -- pointwise `perNGoodMass ≤ syracZ.toReal`
  have hpoint : ∀ X : ZMod (3 ^ k),
      perNGoodMass x n X ≤ ((syracZ k) X).toReal := by
    intro X
    rw [perNGoodMass_eq_iid, syracZ_toReal_eq_tsum_fnat]
    refine (hGsumm X).tsum_le_tsum (fun ā => ?_) (hFsumm X)
    by_cases hgx : goodTuple x k ā ∧ F ā = X
    · rw [ite_eq_left hgx, ite_eq_left hgx.2]
    · rw [ite_eq_right hgx]; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  refine ⟨hpoint, ?_⟩
  -- the residue sum collapses to `ℙ(¬good)` under the iid law
  have hcollapse :
      ∑ X : ZMod (3 ^ k), (((syracZ k) X).toReal - perNGoodMass x n X)
        = ∑' ā : Fin k → ℕ, if ¬ goodTuple x k ā then ((geomHalf.iid k) ā).toReal else 0 := by
    have hterm : ∀ X : ZMod (3 ^ k),
        ((syracZ k) X).toReal - perNGoodMass x n X
          = ∑' ā : Fin k → ℕ,
              ((if F ā = X then ((geomHalf.iid k) ā).toReal else 0)
                - if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) := by
      intro X
      rw [syracZ_toReal_eq_tsum_fnat, perNGoodMass_eq_iid,
        (hFsumm X).tsum_sub (hGsumm X)]
    rw [Finset.sum_congr rfl (fun X _ => hterm X),
      (Summable.tsum_finsetSum (fun X _ => (hFsumm X).sub (hGsumm X))).symm]
    refine tsum_congr fun ā => ?_
    -- fiber count = 1: `∑_X ([F ā=X] − [good ∧ F ā=X]) = [¬good]`
    rw [Finset.sum_sub_distrib]
    have hfull : ∑ X : ZMod (3 ^ k), (if F ā = X then ((geomHalf.iid k) ā).toReal else 0)
        = ((geomHalf.iid k) ā).toReal := by
      rw [Finset.sum_ite_eq Finset.univ (F ā) (fun _ => ((geomHalf.iid k) ā).toReal),
        ite_eq_left (Finset.mem_univ _)]
    by_cases hg : goodTuple x k ā
    · have hgood : ∑ X : ZMod (3 ^ k),
          (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0)
          = ((geomHalf.iid k) ā).toReal := by
        have hcongr : ∀ X : ZMod (3 ^ k),
            (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0)
              = (if F ā = X then ((geomHalf.iid k) ā).toReal else 0) := by
          intro X
          by_cases hX : F ā = X
          · rw [ite_eq_left ⟨hg, hX⟩, ite_eq_left hX]
          · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX]
        rw [Finset.sum_congr rfl (fun X _ => hcongr X), hfull]
      rw [hfull, hgood, ite_eq_right (not_not.mpr hg), sub_self]
    · have hgood : ∑ X : ZMod (3 ^ k),
          (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) = 0 :=
        Finset.sum_eq_zero (fun X _ => ite_eq_right (fun h => hg h.1))
      rw [hfull, hgood, ite_eq_left hg, sub_zero]
  rw [hcollapse]
  exact hwhp x hx k hkn

theorem perNHarmonic_eq_harmZfine_approx_atCX :
    ∀ x : ℝ, X_harmZfine ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNHarmonic x E n - harmZfine x E n| ≤ C_harmZfine * (Real.log x) ^ (-c_harmZfine) := by
  have hwhp := syracZ_sub_perNGoodMass_bound_atCX
  set x₀w : ℝ := X_syracZsub with hx₀wdef
  have hcn := cn_bound_at
  rw [show c_harmZfine = 0.3 from rfl]
  rw [show X_harmZfine = max (max X_cnBound x₀w) (Real.exp 1024) from rfl]
  intro x hx E hE y hy n hn
  show |perNHarmonic x E n - harmZfine x E n| ≤ 4 * C_syracZsub * Real.log x ^ (-(0.3 : ℝ))
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set Cw : ℝ := C_syracZsub with hCwdef
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxcn, hxw⟩, hxe1024⟩ := hx
  have hLpos : (0 : ℝ) < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1024) hxe1024
    rw [Real.log_exp] at h; linarith
  have hL07 : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  obtain ⟨hle, hsum⟩ := hwhp x hxw E hE y hy n hn
  -- termwise: `|perNGoodMass·cn − syracZ·cn| ≤ (syracZ − perNGoodMass)·(Ccn·log^{0.7})`
  have key : ∀ X : ZMod (3 ^ (n - mZero x)),
      |perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X|
        ≤ (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := by
    intro X
    rw [← sub_mul, abs_mul,
      abs_of_nonpos (by linarith [hle X] : perNGoodMass x n X - ((syracZ (n - mZero x)) X).toReal ≤ 0),
      abs_of_nonneg (cn_nonneg x E n X), neg_sub]
    exact mul_le_mul_of_nonneg_left (hcn x hxcn E hE y hy n hn X)
      (by linarith [hle X])
  -- `log^{0.7}·log^{-1} = log^{-0.3}`
  have hmul : Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1 : ℝ)) = Real.log x ^ (-(0.3 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  rw [perNHarmonic_eq_sum_cn x E n hxe1024
      (le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)),
    harmZfine_eq_sum_cn, ← Finset.sum_sub_distrib]
  calc |∑ X : ZMod (3 ^ (n - mZero x)),
          (perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X)|
      ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          |perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := Finset.sum_le_sum (fun X _ => key X)
    _ = (∑ X : ZMod (3 ^ (n - mZero x)),
          (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X))
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ (Cw * Real.log x ^ (-(1 : ℝ))) * (Ccn * Real.log x ^ (0.7 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = Ccn * Cw * Real.log x ^ (-(0.3 : ℝ)) := by rw [← hmul]; ring

noncomputable def C_mainZbridge : ℝ :=
  4 * C_fineScale 1.7 * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ))

theorem C_mainZbridge_pos : 0 < C_mainZbridge := by
  unfold C_mainZbridge
  exact mul_pos (mul_pos (by norm_num) (C_fineScale_pos 1.7))
    (Real.rpow_pos_of_pos (by norm_num) _)

theorem harmZfine_to_mainZ_at :
    ∀ x : ℝ, X_mainZbridge ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |harmZfine x E n - mainZ x E| ≤ C_mainZbridge * (Real.log x) ^ (-c_mainZbridge) := by
  have htwo := two_mZero_le_of_mem_Iy_at
  have hmzlin := mZero_ge_lin_at
  have hCfsm : (0 : ℝ) < C_fineScale 1.7 := C_fineScale_pos 1.7
  have hfsm := fine_scale_mixing_at 1.7 (by norm_num)
  have hCcnpos : (0 : ℝ) < (4 : ℝ) := by norm_num
  have hcnb := cn_bound_at
  unfold C_mainZbridge X_mainZbridge
  rw [show c_mainZbridge = 1 from rfl]
  set Cfsm : ℝ := C_fineScale 1.7 with hCfsmdef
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

noncomputable def C_harmonicZ : ℝ := C_harmZfine + C_mainZbridge

theorem C_harmonicZ_pos : 0 < C_harmonicZ :=
  add_pos C_harmZfine_pos C_mainZbridge_pos

/-- Sibling of `harmonic_to_Z` with the `c`/`C` slots pinned at
(`c_harmonicZ`, `C_harmonicZ`) and the cutoff at `X_harmonicZ` (X-chase). -/
theorem harmonic_to_Z_atCX :
    ∀ x : ℝ, X_harmonicZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNHarmonic x E n - mainZ x E| ≤ C_harmonicZ * (Real.log x) ^ (-c_harmonicZ) := by
  have h1 := perNHarmonic_eq_harmZfine_approx_atCX
  set x1 : ℝ := X_harmZfine with hx1def
  have h2 := harmZfine_to_mainZ_at
  set C1 : ℝ := C_harmZfine with hC1def
  set C2 : ℝ := C_mainZbridge with hC2def
  set x2 : ℝ := X_mainZbridge with hx2def
  have hC1 : 0 < C1 := C_harmZfine_pos
  have hC2 : 0 < C2 := C_mainZbridge_pos
  set c1 : ℝ := c_harmZfine with hc1def
  set c2 : ℝ := c_mainZbridge with hc2def
  have hc1 : 0 < c1 := c_harmZfine_pos
  have hc2 : 0 < c2 := c_mainZbridge_pos
  rw [show C_harmonicZ = C1 + C2 from rfl, show c_harmonicZ = min c1 c2 from rfl]
  rw [show X_harmonicZ = max (max x1 x2) (Real.exp 1) from rfl]
  intro x hx E hE y hy n hn
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set L := Real.log x with hLdef
  have hLc1 : L ^ (-c1) ≤ L ^ (-(min c1 c2)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_left _ _))
  have hLc2 : L ^ (-c2) ≤ L ^ (-(min c1 c2)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_right _ _))
  have hp1 := h1 x hx1 E hE y hy n hn
  have hp2 := h2 x hx2 E hE y hy n hn
  calc |perNHarmonic x E n - mainZ x E|
      ≤ |perNHarmonic x E n - harmZfine x E n| + |harmZfine x E n - mainZ x E| :=
        abs_sub_le _ _ _
    _ ≤ C1 * L ^ (-c1) + C2 * L ^ (-c2) := add_le_add hp1 hp2
    _ ≤ C1 * L ^ (-(min c1 c2)) + C2 * L ^ (-(min c1 c2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLc1 hC1.le)
          (mul_le_mul_of_nonneg_left hLc2 hC2.le)
    _ = (C1 + C2) * L ^ (-(min c1 c2)) := by ring

noncomputable def C_mainZ : ℝ := C_perNHarm + C_harmonicZ + 1000 * (1 + C_fpApprox)

theorem C_mainZ_pos : 0 < C_mainZ :=
  add_pos (add_pos C_perNHarm_pos C_harmonicZ_pos)
    (by nlinarith [C_fpApprox_pos])

set_option maxHeartbeats 800000 in

theorem mainZ_bound_atCX :
    ∀ x : ℝ, X_mainZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) → |mainZ x E| ≤ C_mainZ := by
  classical
  have hA := perNTerm_harmonic_approx_atCX
  have hB := harmonic_to_Z_atCX
  have h8 := first_passage_approx_atCX
  have hIcard := Iy_card_bracket_atX
  set xA : ℝ := X_perNHarm with hxAdef
  set xB : ℝ := X_harmonicZ with hxBdef
  set x8 : ℝ := X_fpApprox with hx8def
  set xI : ℝ := X_IyCard with hxIdef
  set cA : ℝ := c_perNHarm with hcAdef
  set CA : ℝ := C_perNHarm with hCAdef
  set cB : ℝ := c_harmonicZ with hcBdef
  set CB : ℝ := C_harmonicZ with hCBdef
  set c8 : ℝ := c_fpApprox with hc8def
  set C8 : ℝ := C_fpApprox with hC8def
  have hcA : 0 < cA := c_perNHarm_pos
  have hCA : 0 < CA := C_perNHarm_pos
  have hcB : 0 < cB := c_harmonicZ_pos
  have hCB : 0 < CB := C_harmonicZ_pos
  have hc8 : 0 < c8 := c_fpApprox_pos
  have hC8 : 0 < C8 := C_fpApprox_pos
  rw [show C_mainZ = CA + CB + 1000 * (1 + C8) from rfl]
  rw [show X_mainZ = max (max xA xB)
      (max x8 (max xI (Real.exp ((2000 : ℝ) ^ (5 : ℕ))))) from rfl]
  intro x hx E hE
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxA, hxB⟩, hx8, hxI, hxT⟩ := hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxT
  have hLT5 : (2000 : ℝ) ^ (5 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp ((2000 : ℝ) ^ (5 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) hxT
  have hLbig : (3.2e16 : ℝ) ≤ Real.log x := by
    rw [show (3.2e16 : ℝ) = (2000 : ℝ) ^ (5 : ℕ) by norm_num]; exact hLT5
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  -- work in the window `y = x^α`
  have hy : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
  have hlogy : Real.log (x ^ alpha) = alpha * Real.log x := Real.log_rpow hxpos alpha
  have hnrmpos : (0 : ℝ) < (alpha - 1) / 2 * Real.log (x ^ alpha) := by
    rw [hlogy]
    exact mul_pos (by norm_num [alpha]) (mul_pos (by norm_num [alpha]) hLpos)
  have hnrm_le_L : (alpha - 1) / 2 * Real.log (x ^ alpha) ≤ Real.log x := by
    rw [hlogy]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - (alpha - 1) / 2 * alpha by norm_num [alpha])
      hLpos.le]
  -- `mainZ ≥ 0`
  have hZnn : 0 ≤ mainZ x E := by
    rw [mainZ]
    refine tsum_nonneg fun M => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (Nat.cast_nonneg M)
    · exact le_rfl
  -- per-`n` lower bound: `mainZ − (CA + CB) ≤ perNTerm·norm`
  have hLcA : Real.log x ^ (-cA) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLcB : Real.log x ^ (-cB) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLc8 : Real.log x ^ (-c8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hlow : ∀ n ∈ Iy x (x ^ alpha),
      mainZ x E - (CA + CB)
        ≤ perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
    intro n hn
    have h1 := (abs_le.mp (hA x hxA E hE _ hy n hn)).1
    have h2 := (abs_le.mp (hB x hxB E hE _ hy n hn)).1
    -- clear the divisions in `h1` by multiplying through `norm > 0`
    have h1' : perNHarmonic x E n - CA * Real.log x ^ (-cA)
        ≤ perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hnrmpos.le
      rw [sub_mul, div_mul_cancel₀ _ hnrmpos.ne', neg_mul,
        div_mul_cancel₀ _ hnrmpos.ne'] at hmul
      linarith
    have hCAle : CA * Real.log x ^ (-cA) ≤ CA :=
      mul_le_of_le_one_right hCA.le hLcA
    have hCBle : CB * Real.log x ^ (-cB) ≤ CB :=
      mul_le_of_le_one_right hCB.le hLcB
    linarith
  -- sum over `I_y`, compare with the (5.8) formula and `ℙ ≤ 1`
  have hsum : ((Iy x (x ^ alpha)).card : ℝ) * (mainZ x E - (CA + CB))
      ≤ approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
    have h := Finset.card_nsmul_le_sum (Iy x (x ^ alpha))
      (fun n => perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)))
      (mainZ x E - (CA + CB)) hlow
    rw [nsmul_eq_mul] at h
    rw [approxMainTerm_eq_sum_perNTerm, Finset.sum_mul]
    exact h
  have h8x := (abs_le.mp (h8 x hx8 E hE _ hy)).1
  have hexp1 : (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha)).expect
      (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) ≤ 1 :=
    PMF.expect_indicator_le_one _ _
  have hAMT : approxMainTerm x E (x ^ alpha) ≤ 1 + C8 := by
    have hC8le : C8 * Real.log x ^ (-c8) ≤ C8 := mul_le_of_le_one_right hC8.le hLc8
    linarith
  -- the count lower bound `0.001·log x ≤ #I_y`
  have hcard : 0.001 * Real.log x ≤ ((Iy x (x ^ alpha)).card : ℝ) := by
    have hbr := (hIcard x hxI _ hy).1
    have hlog43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hlog43_ub : Real.log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have hlynn : (0 : ℝ) ≤ Real.log (x ^ alpha) := by
      rw [hlogy]; exact mul_nonneg (by norm_num [alpha]) hLpos.le
    have hwt : 3 * ((alpha - 1) * Real.log (x ^ alpha))
        ≤ (alpha - 1) * Real.log (x ^ alpha) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hlog43pos]
      have h3nn : (0 : ℝ) ≤ 3 * ((alpha - 1) * Real.log (x ^ alpha)) :=
        mul_nonneg (by norm_num)
          (mul_nonneg (show (0 : ℝ) ≤ alpha - 1 by norm_num [alpha]) hlynn)
      nlinarith [mul_le_mul_of_nonneg_left hlog43_ub h3nn]
    have h02 : (2000 : ℝ) ≤ Real.log x ^ (0.2 : ℝ) := by
      have hcomp : ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) = 2000 := by
        rw [← Real.rpow_natCast (2000 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2000),
          show ((5 : ℕ) : ℝ) * (0.2 : ℝ) = 1 by norm_num, Real.rpow_one]
      calc (2000 : ℝ) = ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) := hcomp.symm
        _ ≤ Real.log x ^ (0.2 : ℝ) := Real.rpow_le_rpow (by positivity) hLT5 (by norm_num)
    have hsplit : Real.log x ^ (0.2 : ℝ) * Real.log x ^ (0.8 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos, show (0.2 : ℝ) + 0.8 = 1 by norm_num, Real.rpow_one]
    have h08nn : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hL08 : Real.log x ^ (0.8 : ℝ) ≤ Real.log x / 2000 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
      nlinarith [mul_le_mul_of_nonneg_right h02 h08nn, hsplit]
    have hgrow : 0.003 * Real.log x ≤ 3 * ((alpha - 1) * Real.log (x ^ alpha)) := by
      rw [hlogy]
      nlinarith [mul_le_mul_of_nonneg_right
        (show (0.003 : ℝ) ≤ 3 * ((alpha - 1) * alpha) by norm_num [alpha]) hLpos.le]
    linarith [hbr, hwt, hL08, hgrow, hLbig]
  -- collapse
  rw [abs_of_nonneg hZnn]
  by_cases hZsmall : mainZ x E ≤ CA + CB
  · nlinarith [hC8.le]
  · push Not at hZsmall
    have hpos : (0 : ℝ) < mainZ x E - (CA + CB) := by linarith
    have hA1 : (0.001 * Real.log x) * (mainZ x E - (CA + CB))
        ≤ ((Iy x (x ^ alpha)).card : ℝ) * (mainZ x E - (CA + CB)) :=
      mul_le_mul_of_nonneg_right hcard hpos.le
    have hA2 : approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha))
        ≤ (1 + C8) * Real.log x := by
      have h1 : approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha))
          ≤ (1 + C8) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) :=
        mul_le_mul_of_nonneg_right hAMT hnrmpos.le
      have h2 : (1 + C8) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) ≤ (1 + C8) * Real.log x :=
        mul_le_mul_of_nonneg_left hnrm_le_L (by linarith)
      linarith
    have hfin : 0.001 * (mainZ x E - (CA + CB)) ≤ 1 + C8 := by
      have hchain : (0.001 * Real.log x) * (mainZ x E - (CA + CB)) ≤ (1 + C8) * Real.log x := by
        linarith [hA1, hsum, hA2]
      nlinarith [hchain, hLpos, hpos]
    linarith

noncomputable def C_perNTermEval : ℝ := C_perNHarm + C_harmonicZ

theorem C_perNTermEval_pos : 0 < C_perNTermEval :=
  add_pos C_perNHarm_pos C_harmonicZ_pos

/-- Sibling of `perNTerm_eval` with the `c`/`C` slots pinned at
(`c_perNTermEval`, `C_perNTermEval`) and the cutoff at `X_perNTermEval` (X-chase). -/
theorem perNTerm_eval_atCX :
    ∀ x : ℝ, X_perNTermEval ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNTerm x E y n - mainZ x E / ((alpha - 1) / 2 * Real.log y)|
            ≤ C_perNTermEval * (Real.log x) ^ (-c_perNTermEval)
              / ((alpha - 1) / 2 * Real.log y) := by
  have hA := perNTerm_harmonic_approx_atCX
  have hB := harmonic_to_Z_atCX
  set xA : ℝ := X_perNHarm with hxAdef
  set xB : ℝ := X_harmonicZ with hxBdef
  set CA : ℝ := C_perNHarm with hCAdef
  set CB : ℝ := C_harmonicZ with hCBdef
  have hCA : 0 < CA := C_perNHarm_pos
  have hCB : 0 < CB := C_harmonicZ_pos
  set cA : ℝ := c_perNHarm with hcAdef
  set cB : ℝ := c_harmonicZ with hcBdef
  have hcA : 0 < cA := c_perNHarm_pos
  have hcB : 0 < cB := c_harmonicZ_pos
  rw [show C_perNTermEval = CA + CB from rfl, show c_perNTermEval = min cA cB from rfl]
  rw [show X_perNTermEval = max (max xA xB) (Real.exp 1) from rfl]
  intro x hx E hE y hy n hn
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxA : xA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : xB ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x with hLdef
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  have hLy : 0 < Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hxpos]; exact mul_pos halpha0 hL0
    · rw [Real.log_rpow hxpos]; exact mul_pos (pow_pos halpha0 2) hL0
  have hnormpos : 0 < (alpha - 1) / 2 * Real.log y := mul_pos (by norm_num [alpha]) hLy
  set c := min cA cB with hcdef
  have hccA : c ≤ cA := min_le_left _ _
  have hccB : c ≤ cB := min_le_right _ _
  have hLcA : L ^ (-cA) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hccA)
  have hLcB : L ^ (-cB) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hccB)
  have hApiece := hA x hxA E hE y hy n hn
  have hBpiece := hB x hxB E hE y hy n hn
  set norm := (alpha - 1) / 2 * Real.log y with hnormdef
  -- clean two-term split through the shared harmonic content
  have hsplit : perNTerm x E y n - mainZ x E / norm
      = (perNTerm x E y n - perNHarmonic x E n / norm)
        + (perNHarmonic x E n - mainZ x E) / norm := by
    field_simp; ring
  calc |perNTerm x E y n - mainZ x E / norm|
      ≤ |perNTerm x E y n - perNHarmonic x E n / norm|
        + |(perNHarmonic x E n - mainZ x E) / norm| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ CA * L ^ (-cA) / norm + CB * L ^ (-cB) / norm := by
        refine add_le_add hApiece ?_
        rw [abs_div, abs_of_pos hnormpos]
        exact div_le_div_of_nonneg_right hBpiece hnormpos.le
    _ ≤ CA * L ^ (-c) / norm + CB * L ^ (-c) / norm := by
        refine add_le_add ?_ ?_
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLcA hCA.le) hnormpos.le
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLcB hCB.le) hnormpos.le
    _ = (CA + CB) * L ^ (-c) / norm := by ring

noncomputable def C_approxToZ : ℝ :=
  (2 / Real.log (4 / 3) + 6000) * C_perNTermEval + C_mainZ * 6000

theorem C_approxToZ_pos : 0 < C_approxToZ :=
  add_pos
    (mul_pos (add_pos (by positivity : (0 : ℝ) < 2 / Real.log (4 / 3)) (by norm_num))
      C_perNTermEval_pos)
    (mul_pos C_mainZ_pos (by norm_num))

theorem approxMainTerm_to_Z_atCX :
    ∀ x : ℝ, X_approxToZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |approxMainTerm x E y - 2 / Real.log (4 / 3) * mainZ x E|
            ≤ C_approxToZ * (Real.log x) ^ (-c_approxToZ) := by
  have h9 := Iy_count_ratio_atCX
  have hZb := mainZ_bound_atCX
  have hp := perNTerm_eval_atCX
  set x1 : ℝ := X_IyRatio with hx1def
  set xz : ℝ := X_mainZ with hxzdef
  set x2 : ℝ := X_perNTermEval with hx2def
  set C1 : ℝ := (6000 : ℝ) with hC1def
  set Cz : ℝ := C_mainZ with hCzdef
  set C2 : ℝ := C_perNTermEval with hC2def
  have hC1 : (0 : ℝ) < C1 := by rw [hC1def]; norm_num
  have hCz : 0 < Cz := C_mainZ_pos
  have hC2 : 0 < C2 := C_perNTermEval_pos
  set c1 : ℝ := c_IyRatio with hc1def
  set c2 : ℝ := c_perNTermEval with hc2def
  have hc1 : 0 < c1 := c_IyRatio_pos
  have hc2 : 0 < c2 := c_perNTermEval_pos
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have halpha0 : 0 < alpha := by norm_num [alpha]
  have halpha1 : 0 < alpha - 1 := by norm_num [alpha]
  have hb2 : (0 : ℝ) < 2 / Real.log (4 / 3) := by positivity
  rw [show c_approxToZ = min c1 c2 from rfl,
    show C_approxToZ = (2 / Real.log (4 / 3) + C1) * C2 + Cz * C1 from rfl]
  rw [show X_approxToZ = max (max (max x1 xz) x2) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  -- thresholds
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxz : xz ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  have hLy : 0 < Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hxpos]; exact mul_pos halpha0 hL0
    · rw [Real.log_rpow hxpos]; exact mul_pos (pow_pos halpha0 2) hL0
  set c := min c1 c2 with hc
  have hcc1 : c ≤ c1 := min_le_left _ _
  have hcc2 : c ≤ c2 := min_le_right _ _
  set L := Real.log x with hLdef
  have hLc1 : L ^ (-c1) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hcc1)
  have hLc2 : L ^ (-c2) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hcc2)
  have hLc1le1 : L ^ (-c1) ≤ 1 := by
    rw [show (1 : ℝ) = L ^ (0 : ℝ) from (Real.rpow_zero L).symm]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc1.le])
  have hLcpos : 0 < L ^ (-c) := Real.rpow_pos_of_pos hL0 _
  set norm := (alpha - 1) / 2 * Real.log y with hnorm
  have hnormpos : 0 < norm := mul_pos (by linarith) hLy
  -- (5.9) ratio bound, and nonnegativity of the ratio
  have h9' := h9 x hx1 y hy
  set ratio := ((Iy x y).card : ℝ) / norm with hratio
  have hratio_nn : 0 ≤ ratio := by rw [hratio]; positivity
  have hratio_le : ratio ≤ 2 / Real.log (4 / 3) + C1 * L ^ (-c1) := by
    have := (abs_le.mp h9').2; linarith
  -- Structural split of the target through the shared `mainZ`.
  rw [approxMainTerm_eq_sum_perNTerm]
  have hsplit : (∑ n ∈ Iy x y, perNTerm x E y n) - 2 / Real.log (4 / 3) * mainZ x E
      = (∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm))
        + mainZ x E * (ratio - 2 / Real.log (4 / 3)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hratio]; ring
  rw [hsplit]
  -- Part A: ∑|δ_n| ≤ ratio · C2 L^{-c2}
  have hPartA : (∑ n ∈ Iy x y, |perNTerm x E y n - mainZ x E / norm|)
      ≤ ratio * (C2 * L ^ (-c2)) := by
    calc (∑ n ∈ Iy x y, |perNTerm x E y n - mainZ x E / norm|)
        ≤ ∑ _n ∈ Iy x y, C2 * L ^ (-c2) / norm := by
          refine Finset.sum_le_sum fun n hn => ?_
          have := hp x hx2 E hE y hy n hn
          rw [hnorm, hLdef]; exact this
      _ = ((Iy x y).card : ℝ) * (C2 * L ^ (-c2) / norm) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ratio * (C2 * L ^ (-c2)) := by rw [hratio]; ring
  -- Two component bounds, then a numeric collapse.
  have ha1nn : 0 ≤ L ^ (-c1) := (Real.rpow_pos_of_pos hL0 _).le
  have ha2nn : 0 ≤ L ^ (-c2) := (Real.rpow_pos_of_pos hL0 _).le
  have hAbs : |∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm)| ≤ ratio * (C2 * L ^ (-c2)) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) hPartA
  have hMZ : |mainZ x E * (ratio - 2 / Real.log (4 / 3))| ≤ Cz * (C1 * L ^ (-c1)) := by
    rw [abs_mul]
    exact mul_le_mul (hZb x hxz E hE) h9' (abs_nonneg _) hCz.le
  -- ratio·(C2 a2) ≤ (2/log43 + C1)·C2·a  and  Cz·(C1 a1) ≤ Cz·C1·a
  have hStepA : ratio * (C2 * L ^ (-c2)) ≤ (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) := by
    have h1 : ratio * (C2 * L ^ (-c2))
        ≤ (2 / Real.log (4 / 3) + C1 * L ^ (-c1)) * (C2 * L ^ (-c2)) :=
      mul_le_mul_of_nonneg_right hratio_le (mul_nonneg hC2.le ha2nn)
    have h2 : (2 / Real.log (4 / 3) + C1 * L ^ (-c1)) * (C2 * L ^ (-c2))
        ≤ (2 / Real.log (4 / 3) + C1) * (C2 * L ^ (-c)) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hLc2 hC2.le) (mul_nonneg hC2.le ha2nn)
        (by positivity)
      nlinarith [hLc1le1, hC1.le]
    calc ratio * (C2 * L ^ (-c2)) ≤ (2 / Real.log (4 / 3) + C1) * (C2 * L ^ (-c)) := le_trans h1 h2
      _ = (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) := by ring
  have hStepB : Cz * (C1 * L ^ (-c1)) ≤ Cz * C1 * L ^ (-c) := by
    have : C1 * L ^ (-c1) ≤ C1 * L ^ (-c) := mul_le_mul_of_nonneg_left hLc1 hC1.le
    calc Cz * (C1 * L ^ (-c1)) ≤ Cz * (C1 * L ^ (-c)) := mul_le_mul_of_nonneg_left this hCz.le
      _ = Cz * C1 * L ^ (-c) := by ring
  calc |(∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm))
          + mainZ x E * (ratio - 2 / Real.log (4 / 3))|
      ≤ |∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm)|
        + |mainZ x E * (ratio - 2 / Real.log (4 / 3))| := abs_add_le _ _
    _ ≤ ratio * (C2 * L ^ (-c2)) + Cz * (C1 * L ^ (-c1)) := add_le_add hAbs hMZ
    _ ≤ (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) + Cz * C1 * L ^ (-c) :=
        add_le_add hStepA hStepB
    _ = ((2 / Real.log (4 / 3) + C1) * C2 + Cz * C1) * L ^ (-c) := by ring

noncomputable def C_windowStable : ℝ := 2 * C_approxToZ

theorem C_windowStable_pos : 0 < C_windowStable :=
  mul_pos (by norm_num) C_approxToZ_pos

theorem approxMainTerm_window_stable_atCX :
    ∀ x : ℝ, X_windowStable ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        |approxMainTerm x E (x ^ alpha) - approxMainTerm x E (x ^ alpha ^ 2)|
          ≤ C_windowStable * (Real.log x) ^ (-c_approxToZ) := by
  have hZ := approxMainTerm_to_Z_atCX
  set x₀ : ℝ := X_approxToZ with hx₀def
  set C : ℝ := C_approxToZ with hCdef
  have hC : 0 < C := C_approxToZ_pos
  set c : ℝ := c_approxToZ with hcdef
  have hc : 0 < c := c_approxToZ_pos
  rw [show C_windowStable = 2 * C from rfl]
  rw [show X_windowStable = x₀ from rfl]
  intro x hx E hE
  have hmem1 : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
  have hmem2 : (x ^ alpha ^ 2) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) :=
    Set.mem_insert_of_mem _ rfl
  have h1 := hZ x hx E hE (x ^ alpha) hmem1
  have h2 := hZ x hx E hE (x ^ alpha ^ 2) hmem2
  calc |approxMainTerm x E (x ^ alpha) - approxMainTerm x E (x ^ alpha ^ 2)|
      ≤ |approxMainTerm x E (x ^ alpha) - 2 / Real.log (4 / 3) * mainZ x E|
        + |2 / Real.log (4 / 3) * mainZ x E - approxMainTerm x E (x ^ alpha ^ 2)| :=
        abs_sub_le _ _ _
    _ ≤ C * (Real.log x) ^ (-c) + C * (Real.log x) ^ (-c) := by
        rw [abs_sub_comm (2 / Real.log (4 / 3) * mainZ x E)]; exact add_le_add h1 h2
    _ = 2 * C * (Real.log x) ^ (-c) := by ring

noncomputable def C_stab : ℝ := C_valSumGeom + 4 * C_fpApprox + 2 * C_windowStable

theorem C_stab_pos : 0 < C_stab :=
  add_pos (add_pos C_valSumGeom_pos (mul_pos (by norm_num) C_fpApprox_pos))
    (mul_pos (by norm_num) C_windowStable_pos)

theorem stabilization_atCX :
    ∀ x : ℝ, X_stab ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_stab * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C_stab * (Real.log x) ^ (-c_stab) := by
  have h7 := first_passage_nonescape_atCX
  have h8 := first_passage_approx_atCX
  have hstab := approxMainTerm_window_stable_atCX
  set x7 : ℝ := X_firstPassNonescape with hx7def
  set x8 : ℝ := X_fpApprox with hx8def
  set xs : ℝ := X_windowStable with hxsdef
  set C7 : ℝ := C_valSumGeom with hC7def
  set C8 : ℝ := C_fpApprox with hC8def
  set Cs : ℝ := C_windowStable with hCsdef
  have hC7 : 0 < C7 := C_valSumGeom_pos
  have hC8 : 0 < C8 := C_fpApprox_pos
  have hCs : 0 < Cs := C_windowStable_pos
  set c7 : ℝ := c_valSumTail with hc7def
  set c8 : ℝ := c_fpApprox with hc8def
  set cs : ℝ := c_approxToZ with hcsdef
  have hc7 : 0 < c7 := c_valSumTail_pos
  have hc8 : 0 < c8 := c_fpApprox_pos
  have hcs : 0 < cs := c_approxToZ_pos
  rw [show c_stab = min (min c7 c8) cs from rfl,
    show C_stab = C7 + 4 * C8 + 2 * Cs from rfl]
  rw [show X_stab = max (max (max x7 x8) xs) (Real.exp 1) from rfl]
  intro x hx
  -- thresholds
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx7 : x7 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hx8 : x8 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxs : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by
    calc (1 : ℝ) ≤ Real.exp 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ x := hxe) le_rfl
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx1
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set c := min (min c7 c8) cs with hc
  have hcc7 : c ≤ c7 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcc8 : c ≤ c8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hccs : c ≤ cs := min_le_right _ _
  -- rpow window bridges: `(x^α)^α = x^{α²}` and `(x^{α²})^α = x^{α³}`
  have hpow2 : (x ^ alpha) ^ alpha = x ^ alpha ^ 2 := by
    rw [← Real.rpow_mul hx0, pow_two]
  have hpow3 : (x ^ alpha ^ 2) ^ alpha = x ^ alpha ^ 3 := by
    have he : alpha ^ 2 * alpha = alpha ^ 3 := by ring
    rw [← Real.rpow_mul hx0, he]
  have hμ1 : logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)
      = logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha) := by rw [hpow2]
  have hμ2 : logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)
      = logUnifOdd (x ^ alpha ^ 2) ((x ^ alpha ^ 2) ^ alpha) := by rw [hpow3]
  refine ⟨?_, ?_⟩
  · -- Conjunct 1 = first_passage_nonescape (C7)
    intro y hy
    refine le_trans (h7 x hx7 y hy) ?_
    have hmono : x ^ (-c7) ≤ x ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hcc7)
    calc C7 * x ^ (-c7) ≤ C7 * x ^ (-c) := mul_le_mul_of_nonneg_left hmono hC7.le
      _ ≤ (C7 + 4 * C8 + 2 * Cs) * x ^ (-c) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0 _); nlinarith [hC8, hCs]
  · -- Conjunct 2 = dTV stability, via C8 + the two ribs
    obtain ⟨E, hEodd, hwit⟩ := dTV_passLoc_event_witness x hx1
    -- abbreviations
    set D₁ := (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) with hD1
    set D₂ := (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) with hD2
    set m₁ := approxMainTerm x E (x ^ alpha) with hm1
    set m₂ := approxMainTerm x E (x ^ alpha ^ 2) with hm2
    -- C8 at y = x^α : |D₁ − m₁| ≤ C8 log^{-c8}
    have hmem1 : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
    have hmem2 : (x ^ alpha ^ 2) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) :=
      Set.mem_insert_of_mem _ rfl
    have h8a := h8 x hx8 E hEodd (x ^ alpha) hmem1
    have h8b := h8 x hx8 E hEodd (x ^ alpha ^ 2) hmem2
    rw [← hμ1] at h8a
    rw [← hμ2] at h8b
    -- now h8a : |D₁ − m₁| ≤ C8 log^{-c8}, h8b : |D₂ − m₂| ≤ C8 log^{-c8}
    have hD1m : |D₁ - m₁| ≤ C8 * (Real.log x) ^ (-c8) := h8a
    have hD2m : |D₂ - m₂| ≤ C8 * (Real.log x) ^ (-c8) := h8b
    -- rib B : |m₁ − m₂| ≤ Cs log^{-cs}
    have hmm : |m₁ - m₂| ≤ Cs * (Real.log x) ^ (-cs) := hstab x hxs E hEodd
    -- triangle : |D₁ − D₂| ≤ 2 C8 log^{-c8} + Cs log^{-cs}
    have htri : |D₁ - D₂| ≤ 2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs) := by
      calc |D₁ - D₂| ≤ |D₁ - m₁| + |m₁ - m₂| + |m₂ - D₂| := by
            calc |D₁ - D₂| ≤ |D₁ - m₁| + |m₁ - D₂| := abs_sub_le _ _ _
              _ ≤ |D₁ - m₁| + (|m₁ - m₂| + |m₂ - D₂|) := by gcongr; exact abs_sub_le _ _ _
              _ = |D₁ - m₁| + |m₁ - m₂| + |m₂ - D₂| := by ring
        _ ≤ C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs)
              + C8 * (Real.log x) ^ (-c8) := by
            gcongr
            rw [abs_sub_comm]; exact hD2m
        _ = 2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs) := by ring
    -- log-exponent monotonicity to the shared exponent −c
    have hmono8 : (Real.log x) ^ (-c8) ≤ (Real.log x) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg hcc8)
    have hmonos : (Real.log x) ^ (-cs) ≤ (Real.log x) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg hccs)
    have hLnn : (0 : ℝ) ≤ (Real.log x) ^ (-c) := Real.rpow_nonneg (by linarith) _
    calc PMF.dTV _ _ ≤ 2 * |D₁ - D₂| := hwit
      _ ≤ 2 * (2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs)) := by
          gcongr
      _ ≤ 2 * (2 * C8 * (Real.log x) ^ (-c) + Cs * (Real.log x) ^ (-c)) := by
          have e1 : (2 : ℝ) * C8 * (Real.log x) ^ (-c8) ≤ 2 * C8 * (Real.log x) ^ (-c) :=
            mul_le_mul_of_nonneg_left hmono8 (by linarith)
          have e2 : Cs * (Real.log x) ^ (-cs) ≤ Cs * (Real.log x) ^ (-c) :=
            mul_le_mul_of_nonneg_left hmonos hCs.le
          linarith [e1, e2]
      _ = (4 * C8 + 2 * Cs) * (Real.log x) ^ (-c) := by ring
      _ ≤ (C7 + 4 * C8 + 2 * Cs) * (Real.log x) ^ (-c) := by
          apply mul_le_mul_of_nonneg_right _ hLnn; linarith

theorem stabilization_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_stab * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C_stab * (Real.log x) ^ (-c_stab) :=
  ⟨X_stab, stabilization_atCX⟩

theorem stabilization_explicit :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C * (Real.log x) ^ (-c_stab) := by
  obtain ⟨x₀, h⟩ := stabilization_atC
  exact ⟨C_stab, x₀, C_stab_pos, h⟩

/-- **Proposition 1.11** (stabilization): the passage-location law is stable across the
two nearby log-windows, and non-passage is rare. The spine's key input. -/
theorem stabilization :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C * (Real.log x) ^ (-c) := by
  obtain ⟨C, x₀, hC, h⟩ := stabilization_explicit
  exact ⟨c_stab, C, x₀, c_stab_pos, hC, h⟩

end TaoMinus

end

section

set_option autoImplicit false

namespace TaoMinus
open TaoCollatz

open Filter

/-! ## Sign-reflected replay of TaoCollatz.Sec3.Reduction -/

/-- `Syrmin` can only rise along the orbit: the orbit of `syr^[k] N` is a tail of `N`'s. -/
theorem syrMin_le_syrMin_iterate (N k : ℕ) : syrMin N ≤ syrMin (syr^[k] N) := by
  apply le_csInf (Set.range_nonempty _)
  rintro b ⟨j, rfl⟩
  show syrMin N ≤ syr^[j] (syr^[k] N)
  rw [← Function.iterate_add_apply]
  exact Nat.sInf_le ⟨j + k, rfl⟩

/-- `Syrmin M ≤ M` (the orbit starts at `M`). -/
theorem syrMin_le_self (M : ℕ) : syrMin M ≤ M := Nat.sInf_le ⟨0, rfl⟩

/-- Passing a lower threshold implies passing a higher one. -/
theorem passes_mono {x x' N : ℕ} (h : x ≤ x') : passes x N → passes x' N :=
  fun ⟨n, hn⟩ => ⟨n, le_trans hn h⟩

/-- The passage location is at most the threshold (on passage). -/
theorem passLoc_le_of_passes {x N : ℕ} (h : passes x N) : passLoc x N ≤ x := by
  have hne : {n | syr^[n] N ≤ x}.Nonempty := h
  have hmem : syr^[passTime x N] N ≤ x := Nat.sInf_mem hne
  rw [passLoc, ite_eq_left h]
  exact hmem

/-- A higher threshold is passed no later. -/
theorem passTime_anti {x x' N : ℕ} (hxx' : x ≤ x') (h : passes x N) :
    passTime x' N ≤ passTime x N := by
  have hne : {n | syr^[n] N ≤ x}.Nonempty := h
  have hmem : syr^[passTime x N] N ≤ x := Nat.sInf_mem hne
  exact Nat.sInf_le (le_trans hmem hxx')

/-- For `x ≤ x'` the `x`-passage location sits on the orbit of the `x'`-passage location,
so its `Syrmin` is at least as small (paper p.17: `SyrN(Pass_x) ⊆ SyrN(Pass_{x^α})`). -/
theorem syrMin_passLoc_anti {x x' N : ℕ} (hxx' : x ≤ x') (h : passes x N) :
    syrMin (passLoc x' N) ≤ syrMin (passLoc x N) := by
  have h' : passes x' N := passes_mono hxx' h
  have hloc' : passLoc x' N = syr^[passTime x' N] N := by rw [passLoc, ite_eq_left h']
  have hloc : passLoc x N = syr^[passTime x N] N := by rw [passLoc, ite_eq_left h]
  have hshift : passLoc x N = syr^[passTime x N - passTime x' N] (passLoc x' N) := by
    rw [hloc', ← Function.iterate_add_apply, hloc]
    congr 1
    have := passTime_anti hxx' h
    omega
  rw [hshift]
  exact syrMin_le_syrMin_iterate _ _

/-- The §3 descent event `B_x` (p.17): the orbit passes `≤ x`, and from the passage
location it eventually reaches `≤ N₀`. -/
def descentEvent (x N₀ : ℕ) : Set ℕ := {N | passes x N ∧ syrMin (passLoc x N) ≤ N₀}

/-- `B` is monotone in the threshold (the deterministic inclusion driving the recursion,
p.17: `T_x < ∞ ∧ Pass_x ∈ E_{N₀}` implies `B_{x^α}`). -/
theorem descentEvent_mono {x x' N₀ : ℕ} (hxx' : x ≤ x') :
    descentEvent x N₀ ⊆ descentEvent x' N₀ := by
  rintro N ⟨hp, hs⟩
  exact ⟨passes_mono hxx' hp, le_trans (syrMin_passLoc_anti hxx' hp) hs⟩

/-- On the descent event, `Syrmin(N) ≤ N₀` (p.18: `Syrmin(N_x) ≤ Syrmin(Pass) ≤ N₀`). -/
theorem syrMin_le_of_descentEvent {x N₀ N : ℕ} (h : N ∈ descentEvent x N₀) :
    syrMin N ≤ N₀ := by
  obtain ⟨hp, hs⟩ := h
  have hloc : passLoc x N = syr^[passTime x N] N := by rw [passLoc, ite_eq_left hp]
  rw [hloc] at hs
  exact le_trans (syrMin_le_syrMin_iterate _ _) hs

/-- `ℙ(B_x)` over the log-uniform window `[y, y^α]`. -/
noncomputable def descentProb (x : ℕ) (y : ℝ) (N₀ : ℕ) : ℝ :=
  (logUnifOdd y (y ^ alpha)).expect (Set.indicator (descentEvent x N₀) 1)

noncomputable def C_descStep : ℝ := 2 * C_stab

theorem C_descStep_pos : 0 < C_descStep := mul_pos (by norm_num) C_stab_pos

/-- One-scale recursion at the explicit cutoff `X_descStep` (X-chase). -/
theorem descentProb_step_atCX :
    ∀ x : ℝ, X_descStep ≤ x → ∀ N₀ : ℕ, 1 ≤ N₀ →
      descentProb ⌊x⌋₊ (x ^ alpha) N₀
        ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀
          + C_descStep * (Real.log x) ^ (-c_stab) := by
  have hstab := stabilization_atCX
  set x₀ : ℝ := X_stab with hx₀def
  set C : ℝ := C_stab with hCdef
  have hC : 0 < C := C_stab_pos
  set c : ℝ := c_stab with hcdef
  have hc : 0 < c := c_stab_pos
  rw [show C_descStep = 2 * C from rfl]
  rw [show X_descStep = max x₀ (Real.exp 1) from rfl]
  intro x hx N₀ hN₀
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ x := hxe
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx1
  obtain ⟨hesc, hdTV⟩ := hstab x hx₀
  -- rpow window identifications
  have hw1 : (x ^ alpha) ^ alpha = x ^ alpha ^ 2 := by rw [pow_two, Real.rpow_mul hx0]
  have hw2 : (x ^ alpha ^ 2) ^ alpha = x ^ alpha ^ 3 := by
    conv_rhs => rw [pow_succ, Real.rpow_mul hx0]
  set W₁ := logUnifOdd (x ^ alpha) (x ^ alpha ^ 2) with hW₁
  set W₂ := logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3) with hW₂
  set E : Set ℕ := {M | syrMin M ≤ N₀} with hE
  set B₁ := descentEvent ⌊x⌋₊ N₀ with hB₁
  set B₂ := descentEvent ⌊x ^ alpha⌋₊ N₀ with hB₂
  -- error pieces from `stabilization`
  have hesc₂ : W₂.expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1) ≤ C * x ^ (-c) := by
    have := hesc (x ^ alpha ^ 2) (Set.mem_insert_of_mem _ rfl)
    rwa [hw2] at this
  have hdTV' := PMF.abs_expect_indicator_sub_le_dTV
    (W₁.map (passLoc ⌊x⌋₊)) (W₂.map (passLoc ⌊x⌋₊)) E
  -- the two probability chains
  have hchain1 : descentProb ⌊x⌋₊ (x ^ alpha) N₀
      ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1) + C * (Real.log x) ^ (-c) := by
    have hsub : ∀ N ∈ W₁.support, N ∈ B₁ → N ∈ passLoc ⌊x⌋₊ ⁻¹' E := by
      rintro N _ ⟨_, hs⟩
      exact Set.mem_preimage.mpr hs
    have h1 : descentProb ⌊x⌋₊ (x ^ alpha) N₀
        ≤ W₁.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1) := by
      unfold descentProb
      rw [hw1]
      exact expect_mono_on_support W₁ B₁ _ hsub
    have h2 : W₁.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1)
        = (W₁.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1) :=
      (expect_indicator_map W₁ _ E).symm
    have h3 : (W₁.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
          + C * (Real.log x) ^ (-c) := by
      have := (abs_le.mp hdTV').2
      linarith [le_trans this hdTV]
    linarith
  have hchain2 : (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
      ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ + C * x ^ (-c) := by
    have h4 : (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        = W₂.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1) :=
      expect_indicator_map W₂ _ E
    have hsub2 : ∀ N ∈ W₂.support, N ∈ passLoc ⌊x⌋₊ ⁻¹' E
        → N ∈ B₁ ∪ {N | ¬ passes ⌊x⌋₊ N} := by
      intro N _ hN
      by_cases hp : passes ⌊x⌋₊ N
      · exact Or.inl ⟨hp, Set.mem_preimage.mp hN⟩
      · exact Or.inr hp
    have h5 : W₂.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1)
        ≤ W₂.expect (Set.indicator (B₁ ∪ {N | ¬ passes ⌊x⌋₊ N}) 1) :=
      expect_mono_on_support W₂ _ _ hsub2
    have h6 := expect_indicator_union_le W₂ B₁ {N | ¬ passes ⌊x⌋₊ N}
    -- threshold bump `⌊x⌋ ≤ ⌊x^α⌋`
    have hxxa : x ≤ x ^ alpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ alpha := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [alpha])
    have h7 : W₂.expect (Set.indicator B₁ 1) ≤ W₂.expect (Set.indicator B₂ 1) :=
      expect_mono_on_support W₂ B₁ B₂ fun N _ hN =>
        descentEvent_mono (Nat.floor_mono hxxa) hN
    have h8 : W₂.expect (Set.indicator B₂ 1)
        = descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ := by
      unfold descentProb
      rw [hw2]
    linarith [hesc₂]
  -- `x^{-c} ≤ (log x)^{-c}` for `x ≥ e`
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlogpos : (0 : ℝ) < Real.log x := lt_of_lt_of_le one_pos hlog1
  have herr : x ^ (-c) ≤ (Real.log x) ^ (-c) := by
    rw [Real.rpow_neg hx0, Real.rpow_neg hlogpos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hlogpos _) ?_
    exact Real.rpow_le_rpow hlogpos.le (Real.log_le_self hx0) hc.le
  calc descentProb ⌊x⌋₊ (x ^ alpha) N₀
      ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        + C * (Real.log x) ^ (-c) := hchain1
    _ ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ + C * x ^ (-c)
        + C * (Real.log x) ^ (-c) := by linarith [hchain2]
    _ ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀
        + 2 * C * (Real.log x) ^ (-c) := by nlinarith [herr, hC]

/-- Base case at the explicit cutoff `X_descBase` (X-chase). -/
theorem descentProb_base_atCX :
    ∀ x : ℝ, X_descBase ≤ x → ∀ N₀ : ℕ, x ≤ (N₀ : ℝ) →
      1 - C_valSumGeom * x ^ (-c_valSumTail) ≤ descentProb ⌊x⌋₊ (x ^ alpha) N₀ := by
  have hne := first_passage_nonescape_atCX
  set x₀ : ℝ := X_firstPassNonescape with hx₀def
  set C : ℝ := C_valSumGeom with hCdef
  have hC : 0 < C := C_valSumGeom_pos
  set c : ℝ := c_valSumTail with hcdef
  have hc : 0 < c := c_valSumTail_pos
  rw [show X_descBase = max x₀ 0 from rfl]
  intro x hx N₀ hxN₀
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : (0 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hkey := hne x hx₀ (x ^ alpha) (Set.mem_insert _ _)
  have hfloor : ⌊x⌋₊ ≤ N₀ := by
    calc ⌊x⌋₊ ≤ ⌊(N₀ : ℝ)⌋₊ := Nat.floor_mono hxN₀
      _ = N₀ := Nat.floor_natCast N₀
  unfold descentProb
  rw [expect_indicator_compl]
  have hsub : ∀ N ∈ (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha)).support,
      N ∈ (descentEvent ⌊x⌋₊ N₀)ᶜ → N ∈ {N | ¬ passes ⌊x⌋₊ N} := by
    intro N _ hN
    by_contra hpass
    rw [Set.mem_ofPred_eq, not_not] at hpass
    exact hN ⟨hpass, le_trans
      (le_trans (syrMin_le_self _) (passLoc_le_of_passes hpass)) hfloor⟩
  have hmono := expect_mono_on_support (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha))
    (descentEvent ⌊x⌋₊ N₀)ᶜ {N | ¬ passes ⌊x⌋₊ N} hsub
  linarith [le_trans hmono hkey]

noncomputable def C_descLadder : ℝ := max C_valSumGeom C_descStep

theorem C_descLadder_pos : 0 < C_descLadder :=
  lt_of_lt_of_le C_valSumGeom_pos (le_max_left _ _)

/-- Sibling of `descentProb_ladder` with the `c`/`C` slots pinned at
(`c_ladder`, `C_descLadder`) and the cutoff at `X_descLadder` (X-chase). -/
theorem descentProb_ladder_atCX :
    ∀ N₀ : ℕ, ∀ y : ℝ, X_descLadder ≤ y → y ≤ (N₀ : ℝ) → ∀ j : ℕ,
      1 - C_descLadder * y ^ (-c_ladder)
        - C_descLadder * (Real.log y) ^ (-c_ladder)
            * ∑ i ∈ Finset.range j, (alpha ^ (-c_ladder)) ^ i
        ≤ descentProb ⌊y ^ (alpha ^ j)⌋₊ ((y ^ (alpha ^ j)) ^ alpha) N₀ := by
  have hbase := descentProb_base_atCX
  have hstep := descentProb_step_atCX
  set xb : ℝ := X_descBase with hxbdef
  set xs : ℝ := X_descStep with hxsdef
  set Cb : ℝ := C_valSumGeom with hCbdef
  set Cs : ℝ := C_descStep with hCsdef
  have hCb : 0 < Cb := C_valSumGeom_pos
  have hCs : 0 < Cs := C_descStep_pos
  set cb : ℝ := c_valSumTail with hcbdef
  set cs : ℝ := c_stab with hcsdef
  have hcb : 0 < cb := c_valSumTail_pos
  have hcs : 0 < cs := c_stab_pos
  set c := min cb cs with hcdef
  have hc : 0 < c := lt_min hcb hcs
  set C := max Cb Cs with hCdef
  have hC : 0 < C := lt_of_lt_of_le hCb (le_max_left _ _)
  rw [show c_ladder = c from rfl, show C_descLadder = C from rfl]
  rw [show X_descLadder = max (max xb xs) (Real.exp 1) from rfl]
  intro N₀ y hy hyN j
  have hyb : xb ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hys : xs ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy1 : (1 : ℝ) ≤ y := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ y := hye
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hL1 : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
  have hL0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le one_pos hL1
  have hN₀1 : 1 ≤ N₀ := by exact_mod_cast le_trans hy1 hyN
  have halpha1 : (1 : ℝ) ≤ alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  -- scale monotonicity: `y ≤ y^{α^j}`, and every ladder scale clears the thresholds
  have hpow1 : ∀ i : ℕ, (1 : ℝ) ≤ alpha ^ i := fun i => one_le_pow₀ halpha1
  have hscale : ∀ i : ℕ, y ≤ y ^ (alpha ^ i) := by
    intro i
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (alpha ^ i) := Real.rpow_le_rpow_of_exponent_le hy1 (hpow1 i)
  induction j with
  | zero =>
    have hb := hbase y hyb N₀ hyN
    have h0 : y ^ (alpha ^ (0 : ℕ)) = y := by rw [pow_zero, Real.rpow_one]
    rw [h0, Finset.sum_range_zero, mul_zero, sub_zero]
    have herr : Cb * y ^ (-cb) ≤ C * y ^ (-c) := by
      refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg hy0.le _) hC.le
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by simp [hcdef, neg_le_neg_iff])
    linarith
  | succ j ih =>
    -- one `descentProb_step` at scale `x = y^{α^j}`
    have hxstep : xs ≤ y ^ (alpha ^ j) := le_trans hys (hscale j)
    have hs := hstep (y ^ (alpha ^ j)) hxstep N₀ hN₀1
    -- scale identities
    have hup : (y ^ (alpha ^ j)) ^ alpha = y ^ (alpha ^ (j + 1)) := by
      rw [← Real.rpow_mul hy0.le]
      congr 1
    have hup2 : (y ^ (alpha ^ j)) ^ (alpha ^ 2) = (y ^ (alpha ^ (j + 1))) ^ alpha := by
      rw [← Real.rpow_mul hy0.le, ← Real.rpow_mul hy0.le]
      congr 1
      ring
    rw [hup, hup2] at hs
    rw [hup] at ih
    -- error conversion: `Cs·(log y^{α^j})^{-cs} ≤ C·(α^{-c})^j·(log y)^{-c}`
    have hlogx : Real.log (y ^ (alpha ^ j)) = alpha ^ j * Real.log y :=
      Real.log_rpow hy0 _
    have hbase1 : (1 : ℝ) ≤ alpha ^ j * Real.log y := by
      nlinarith [hpow1 j, hL1]
    have hgeom : ((alpha ^ j : ℝ)) ^ (-c) = (alpha ^ (-c)) ^ j := by
      rw [← Real.rpow_natCast alpha j, ← Real.rpow_natCast (alpha ^ (-c)) j,
        ← Real.rpow_mul halpha0.le, ← Real.rpow_mul halpha0.le]
      congr 1
      ring
    have herrstep : Cs * Real.log (y ^ (alpha ^ j)) ^ (-cs)
        ≤ C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by
      rw [hlogx]
      have h1 : (alpha ^ j * Real.log y) ^ (-cs) ≤ (alpha ^ j * Real.log y) ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 (neg_le_neg (min_le_right cb cs))
      have h2 : (alpha ^ j * Real.log y) ^ (-c)
          = (alpha ^ (-c)) ^ j * Real.log y ^ (-c) := by
        rw [Real.mul_rpow (pow_nonneg halpha0.le j) hL0.le, hgeom]
      have h3 : (0 : ℝ) ≤ (alpha ^ (-c)) ^ j * Real.log y ^ (-c) := by positivity
      calc Cs * (alpha ^ j * Real.log y) ^ (-cs)
          ≤ Cs * (alpha ^ j * Real.log y) ^ (-c) :=
            mul_le_mul_of_nonneg_left h1 hCs.le
        _ = Cs * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by rw [h2]
        _ ≤ C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) :=
            mul_le_mul_of_nonneg_right (le_max_right Cb Cs) h3
    rw [Finset.sum_range_succ, mul_add, mul_comm (C * Real.log y ^ (-c)) ((alpha ^ (-c)) ^ j)]
    have := herrstep
    have hCL : C * Real.log y ^ (-c) * (alpha ^ (-c)) ^ j
        = C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by ring
    linarith [hs, ih]

noncomputable def C_descWhp : ℝ :=
  C_descLadder * (1 + (1 - alpha ^ (-c_ladder))⁻¹) * alpha ^ c_ladder

theorem C_descWhp_pos : 0 < C_descWhp := by
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  have hr1 : alpha ^ (-c_ladder) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg halpha1 (neg_lt_zero.mpr c_ladder_pos)
  exact mul_pos
    (mul_pos C_descLadder_pos
      (add_pos one_pos (inv_pos.mpr (by linarith))))
    (Real.rpow_pos_of_pos halpha0 _)

/-- Sibling of `descent_whp` with the `c`/`C` slots pinned at (`c_ladder`, `C_descWhp`)
and the cutoff at `X_descWhp` (X-chase). -/
theorem descent_whp_atCX :
    ∀ N₀ : ℕ, ∀ x : ℝ, X_descWhp ≤ x → X_descWhp ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ x →
      1 - C_descWhp * (Real.log N₀) ^ (-c_ladder) ≤ descentProb ⌊x ^ (alpha⁻¹)⌋₊ x N₀ := by
  have hlad := descentProb_ladder_atCX
  set xl : ℝ := X_descLadder with hxldef
  set Cl : ℝ := C_descLadder with hCldef
  have hCl : 0 < Cl := C_descLadder_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  set r := alpha ^ (-c) with hrdef
  have hr0 : (0 : ℝ) < r := Real.rpow_pos_of_pos halpha0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg halpha1 (by linarith)
  have hr1' : (0 : ℝ) < 1 - r := by linarith
  set A := max xl (Real.exp 1) with hAdef
  have hAe : Real.exp 1 ≤ A := le_max_right _ _
  have hA1 : (1 : ℝ) ≤ A := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ A := hAe
  have hA0 : (0 : ℝ) < A := lt_of_lt_of_le one_pos hA1
  rw [show C_descWhp = Cl * (1 + (1 - r)⁻¹) * alpha ^ c from rfl]
  rw [show X_descWhp = max (A ^ alpha) (Real.exp 1) from rfl]
  intro N₀ x hx hN₀lb hN₀x
  -- basic sizes
  · have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : (1 : ℝ) ≤ x := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
        _ ≤ x := hxe
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
    have hN₀e : Real.exp 1 ≤ (N₀ : ℝ) := le_trans (le_max_right _ _) hN₀lb
    have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN₀e
    have hLN1 : (1 : ℝ) ≤ Real.log N₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN₀e
    have hLN0 : (0 : ℝ) < Real.log N₀ := lt_of_lt_of_le one_pos hLN1
    have hAα : A ^ alpha ≤ (N₀ : ℝ) := le_trans (le_max_left _ _) hN₀lb
    -- the base-window scale `z = x^{1/α}` and its log
    set z := x ^ (alpha⁻¹) with hzdef
    have hz0 : (0 : ℝ) < z := Real.rpow_pos_of_pos hx0 _
    have hlogz : Real.log z = alpha⁻¹ * Real.log x := Real.log_rpow hx0 _
    have hlogx_ge : Real.log N₀ ≤ Real.log x := Real.log_le_log hN₀0 hN₀x
    have hlogz_lb : Real.log N₀ / alpha ≤ Real.log z := by
      rw [hlogz, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hlogx_ge (by positivity)
    have hlogz0 : (0 : ℝ) < Real.log z := lt_of_lt_of_le (by positivity) hlogz_lb
    -- pick the number of ladder steps
    set R := Real.log z / Real.log N₀ with hRdef
    have hR0 : (0 : ℝ) < R := by positivity
    set j := ⌈Real.logb alpha R⌉₊ with hjdef
    have hαt : alpha ^ Real.logb alpha R = R :=
      Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0
    have hαjR : R ≤ alpha ^ j := by
      calc R = alpha ^ Real.logb alpha R := hαt.symm
        _ ≤ alpha ^ ((j : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le halpha1.le (Nat.le_ceil _)
        _ = alpha ^ j := Real.rpow_natCast alpha j
    have hpj0 : (0 : ℝ) < alpha ^ j := pow_pos halpha0 j
    -- the base scale `y = z^{α^{-j}}`
    set y := z ^ ((alpha ^ j : ℝ)⁻¹) with hydef
    have hy0 : (0 : ℝ) < y := Real.rpow_pos_of_pos hz0 _
    have hyz : y ^ (alpha ^ j) = z := by
      rw [hydef, ← Real.rpow_mul hz0.le, inv_mul_cancel₀ hpj0.ne', Real.rpow_one]
    have hlogy : Real.log y = (alpha ^ j : ℝ)⁻¹ * Real.log z := Real.log_rpow hz0 _
    -- `y ≤ N₀`
    have hzR : Real.log z = R * Real.log N₀ := by rw [hRdef]; field_simp
    have hyN₀ : y ≤ (N₀ : ℝ) := by
      have hlog_le : Real.log y ≤ Real.log N₀ := by
        rw [hlogy, hzR, inv_mul_le_iff₀ hpj0]
        exact mul_le_mul_of_nonneg_right hαjR hLN0.le
      exact (Real.log_le_log_iff hy0 hN₀0).mp hlog_le
    -- `log y ≥ log N₀ / α` (scale lands in `[N₀^{1/α}, N₀]`)
    have hlogy_lb : Real.log N₀ / alpha ≤ Real.log y := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hlogy, hj0, pow_zero, inv_one, one_mul]; exact hlogz_lb
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjpos
        have hklt : (k : ℝ) < Real.logb alpha R := by
          have : k < j := by omega
          exact_mod_cast Nat.lt_ceil.mp (by rw [← hjdef]; exact this)
        have hαk : (alpha : ℝ) ^ k < R := by
          calc (alpha : ℝ) ^ k = alpha ^ ((k : ℕ) : ℝ) := (Real.rpow_natCast alpha k).symm
            _ < alpha ^ Real.logb alpha R := by
                exact Real.rpow_lt_rpow_of_exponent_lt halpha1 hklt
            _ = R := hαt
        have hjk : j = k + 1 := by omega
        rw [hlogy, hjk, pow_succ, hzR]
        have hαk' : (alpha : ℝ) ^ k ≤ R := hαk.le
        have hposk : (0 : ℝ) < alpha ^ k := pow_pos halpha0 k
        have key : Real.log N₀ / alpha
            = (alpha ^ k * alpha)⁻¹ * (alpha ^ k * Real.log N₀) := by
          field_simp
        refine le_trans (le_of_eq key) ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hαk' hLN0.le) (by positivity)
    -- `y ≥ A` (clears the ladder threshold and `e`)
    have hlogA : Real.log (A ^ alpha) = alpha * Real.log A := Real.log_rpow hA0 _
    have hlogN₀_A : alpha * Real.log A ≤ Real.log N₀ := by
      rw [← hlogA]; exact Real.log_le_log (by positivity) hAα
    have hyA : A ≤ y := by
      have : Real.log A ≤ Real.log y := by
        refine le_trans ?_ hlogy_lb
        rw [le_div_iff₀ halpha0]
        linarith
      exact (Real.log_le_log_iff hA0 hy0).mp this
    have hyxl : xl ≤ y := le_trans (le_max_left _ _) hyA
    have hye : Real.exp 1 ≤ y := le_trans hAe hyA
    have hLy1 : (1 : ℝ) ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
    have hLy0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le one_pos hLy1
    -- the ladder
    have hlad' := hlad N₀ y hyxl hyN₀ j
    have hz2 : z ^ alpha = x := by
      rw [hzdef, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ (ne_of_gt halpha0),
        Real.rpow_one]
    rw [hyz, hz2] at hlad'
    -- error algebra: geometric sum + scale conversion to `log N₀`
    have hgeom : ∑ i ∈ Finset.range j, r ^ i ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr1.ne j]
      rw [div_le_iff_of_neg (by linarith : r - 1 < 0)]
      have : (0 : ℝ) ≤ r ^ j := pow_nonneg hr0.le j
      have hexp : (1 - r)⁻¹ * (r - 1) = -1 := by
        field_simp
        ring
      rw [hexp]; linarith
    have hyc : y ^ (-c) ≤ Real.log y ^ (-c) := by
      rw [Real.rpow_neg hy0.le, Real.rpow_neg hLy0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hLy0 _) ?_
      exact Real.rpow_le_rpow hLy0.le (Real.log_le_self hy0.le) hc.le
    have hLyN : Real.log y ^ (-c) ≤ alpha ^ c * Real.log N₀ ^ (-c) := by
      have h1 : Real.log N₀ / alpha ≤ Real.log y := hlogy_lb
      have h2 : (0 : ℝ) < Real.log N₀ / alpha := by positivity
      have h3 : Real.log y ^ (-c) ≤ (Real.log N₀ / alpha) ^ (-c) := by
        rw [Real.rpow_neg hLy0.le, Real.rpow_neg h2.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2 _)
          (Real.rpow_le_rpow h2.le h1 hc.le)
      refine le_trans h3 (le_of_eq ?_)
      rw [Real.div_rpow hLN0.le halpha0.le, div_eq_mul_inv, ← Real.rpow_neg halpha0.le,
        neg_neg, mul_comm]
    -- assemble
    have hLyc0 : (0 : ℝ) ≤ Real.log y ^ (-c) := Real.rpow_nonneg hLy0.le _
    have hsum0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range j, r ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg hr0.le i
    have herr : Cl * y ^ (-c) + Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
        ≤ Cl * (1 + (1 - r)⁻¹) * alpha ^ c * Real.log N₀ ^ (-c) := by
      have e1 : Cl * y ^ (-c) ≤ Cl * Real.log y ^ (-c) :=
        mul_le_mul_of_nonneg_left hyc hCl.le
      have e2 : Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
          ≤ Cl * Real.log y ^ (-c) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have e3 : Cl * Real.log y ^ (-c) + Cl * Real.log y ^ (-c) * (1 - r)⁻¹
          = Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c) := by ring
      have e4 : Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c)
          ≤ Cl * (1 + (1 - r)⁻¹) * (alpha ^ c * Real.log N₀ ^ (-c)) := by
        refine mul_le_mul_of_nonneg_left hLyN ?_
        have : (0 : ℝ) < (1 - r)⁻¹ := by positivity
        positivity
      calc Cl * y ^ (-c) + Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
          ≤ Cl * Real.log y ^ (-c) + Cl * Real.log y ^ (-c) * (1 - r)⁻¹ := by
            linarith
        _ = Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c) := e3
        _ ≤ Cl * (1 + (1 - r)⁻¹) * (alpha ^ c * Real.log N₀ ^ (-c)) := e4
        _ = Cl * (1 + (1 - r)⁻¹) * alpha ^ c * Real.log N₀ ^ (-c) := by ring
    linarith [hlad']

noncomputable def C_windowBad : ℝ := 2 * C_descWhp

theorem C_windowBad_pos : 0 < C_windowBad := mul_pos (by norm_num) C_descWhp_pos

/-- Sibling of `window_bad_sum` with the `c`/`C` slots pinned at (`c_ladder`, `C_windowBad`)
and the cutoff at `X_windowBad` (X-chase). -/
theorem window_bad_sum_atCX :
    ∀ N₀ : ℕ, ∀ x : ℝ, X_windowBad ≤ x → X_windowBad ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ x →
      ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
        ≤ C_windowBad * (Real.log N₀) ^ (-c_ladder) * Real.log x := by
  classical
  have hwhp := descent_whp_atCX
  set x₀d : ℝ := X_descWhp with hx₀ddef
  set C : ℝ := C_descWhp with hCdef
  have hC : 0 < C := C_descWhp_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have hnonempty := logWindow_nonempty_atX
  set x₀z : ℝ := X_windowBase with hx₀zdef
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  set M := max x₀z 1 with hMdef
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  rw [show C_windowBad = 2 * C from rfl]
  rw [show X_windowBad = max (max x₀d (M ^ alpha)) (Real.exp 1) from rfl]
  intro N₀ x hx hN₀lb hN₀x
  -- basic sizes
  have hxd : x₀d ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hN₀d : x₀d ≤ (N₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀lb
  have hxMα : M ^ alpha ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ x := hxe
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlogx0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le one_pos hlogx1
  have hN₀e : Real.exp 1 ≤ (N₀ : ℝ) := le_trans (le_max_right _ _) hN₀lb
  have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN₀e
  have hLN1 : (1 : ℝ) ≤ Real.log N₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN₀e
  have hLN0 : (0 : ℝ) < Real.log N₀ := lt_of_lt_of_le one_pos hLN1
  have hLNc : (0 : ℝ) ≤ (Real.log N₀) ^ (-c) := Real.rpow_nonneg hLN0.le _
  have hxa : x ≤ x ^ alpha := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ alpha := Real.rpow_le_rpow_of_exponent_le hx1 halpha1.le
  -- window nonemptiness, via the `x' = x^{1/α}` reparametrization
  have hxid : (x ^ alpha⁻¹) ^ alpha = x := by
    rw [← Real.rpow_mul hx0.le, inv_mul_cancel₀ halpha0.ne', Real.rpow_one]
  have hx'M : M ≤ x ^ alpha⁻¹ := by
    have h1 : (M ^ alpha) ^ alpha⁻¹ ≤ x ^ alpha⁻¹ :=
      Real.rpow_le_rpow (by positivity) hxMα (by positivity)
    rwa [← Real.rpow_mul hM0.le, mul_inv_cancel₀ halpha0.ne', Real.rpow_one] at h1
  have hx'z : x₀z ≤ x ^ alpha⁻¹ := le_trans (le_max_left _ _) hx'M
  have hne : (logWindow x (x ^ alpha)).Nonempty := by
    have := hnonempty (x ^ alpha⁻¹) hx'z ((x ^ alpha⁻¹) ^ alpha) (Set.mem_insert _ _)
    rwa [hxid] at this
  -- window mass: positive, and `≤ 2 log x`
  have hmass_pos : (0 : ℝ) < windowMass x (x ^ alpha) := by
    refine Finset.sum_pos (fun N hN => ?_) hne
    have hodd : N % 2 = 1 := (mem_logWindow_iff.mp hN).1
    have : (0 : ℕ) < N := by omega
    positivity
  have hmass_ub : windowMass x (x ^ alpha) ≤ 2 * Real.log x := by
    have h1 := windowMass_le_half_log hx1 hxa
    have hlogdiv : Real.log (x ^ alpha / x) = (alpha - 1) * Real.log x := by
      rw [Real.log_div (by positivity) hx0.ne', Real.log_rpow hx0]; ring
    have hx2 : (2 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      linarith [hxe]
    have h2x : 2 / x ≤ 1 := by
      rw [div_le_one hx0]; exact hx2
    have halphale : alpha - 1 ≤ 2 := by norm_num [alpha]
    calc windowMass x (x ^ alpha) ≤ (1/2) * ((alpha - 1) * Real.log x) + 2 / x := by
          rw [← hlogdiv]; exact h1
      _ ≤ (1/2) * (2 * Real.log x) + 1 := by
          have := mul_le_mul_of_nonneg_right halphale hlogx0.le
          linarith
      _ ≤ 2 * Real.log x := by linarith
  -- the descent-event complement has probability ≤ C·(log N₀)^{-c}
  set B := descentEvent ⌊x ^ alpha⁻¹⌋₊ N₀ with hBdef
  have hwhp' := hwhp N₀ x hxd hN₀d hN₀x
  have hcompl : (logUnifOdd x (x ^ alpha)).expect (Set.indicator Bᶜ 1)
      ≤ C * (Real.log N₀) ^ (-c) := by
    have heq := expect_indicator_compl (logUnifOdd x (x ^ alpha)) B
    unfold descentProb at hwhp'
    linarith [heq, hwhp']
  -- convert to the reciprocal-sum form
  have hexpect_eq := logUnifOdd_expect_indicator_eq hne Bᶜ
  have hsum_compl : ∑ N ∈ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ), (N : ℝ)⁻¹
      ≤ C * (Real.log N₀) ^ (-c) * windowMass x (x ^ alpha) := by
    rw [hexpect_eq, div_le_iff₀ hmass_pos] at hcompl
    convert hcompl using 3
  -- bad set ⊆ complement of the descent event
  have hsubset : (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N})
      ⊆ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ) := by
    intro N hN
    rw [Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, fun hmem => ?_⟩
    have h1 : syrMin N ≤ N₀ := syrMin_le_of_descentEvent hmem
    have h2 : N₀ < syrMin N := hN.2
    omega
  have hbad_le : ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
      ≤ ∑ N ∈ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ), (N : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun N _ _ => by positivity
  -- assemble
  calc ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
      ≤ C * (Real.log N₀) ^ (-c) * windowMass x (x ^ alpha) := le_trans hbad_le hsum_compl
    _ ≤ C * (Real.log N₀) ^ (-c) * (2 * Real.log x) := by
        refine mul_le_mul_of_nonneg_left hmass_ub ?_
        positivity
    _ = 2 * C * (Real.log N₀) ^ (-c) * Real.log x := by ring

noncomputable def C_syrSum (X : ℝ) : ℝ :=
  max (C_windowBad * alpha / (alpha - 1)) (4 * max 1 ((Real.log X) ^ c_ladder))

theorem C_syrSum_pos (X : ℝ) : 0 < C_syrSum X :=
  lt_of_lt_of_le
    (div_pos (mul_pos C_windowBad_pos (by norm_num [alpha])) (by norm_num [alpha]))
    (le_max_left _ _)

/-- Sibling of the RATIFY-C6a `tao_syracuse_quantitative_sum` with the `c`-slot pinned to
`c_ladder` and the `C`-slot pinned to the closed `C_syrSum X_syrSum` (X-chase). -/
theorem tao_syracuse_quantitative_sum_atCX :
    ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      logSum {N | N₀ < syrMin N} (oddInterval x)
        ≤ C_syrSum X_syrSum * Real.log x / (Real.log N₀) ^ c_ladder := by
  have hwbs := window_bad_sum_atCX
  set xw : ℝ := X_windowBad with hxwdef
  set Cw : ℝ := C_windowBad with hCwdef
  have hCw : 0 < Cw := C_windowBad_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  have hden : (0 : ℝ) < alpha - 1 := by linarith
  set X := max xw (Real.exp 1) with hXdef
  have hXe : Real.exp 1 ≤ X := le_max_right _ _
  have hX1 : (1 : ℝ) ≤ X := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ X := hXe
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX1
  set K1 := max 1 ((Real.log X) ^ c) with hK1def
  have hK11 : (1 : ℝ) ≤ K1 := le_max_left _ _
  set C := max (Cw * alpha / (alpha - 1)) (4 * K1) with hCdef
  have hC0 : (0 : ℝ) < C := by
    have h1 : (0 : ℝ) < Cw * alpha / (alpha - 1) := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  rw [show X_syrSum = X from rfl, show C_syrSum X = C from rfl]
  intro N₀ x hN₀2 hx2
  -- common size facts
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hN₀2R : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
  have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hLN0 : (0 : ℝ) < Real.log N₀ := Real.log_pos (by linarith)
  have hLc0 : (0 : ℝ) < (Real.log N₀) ^ c := Real.rpow_pos_of_pos hLN0 _
  by_cases hbig : X ≤ (N₀ : ℝ)
  · -- large N₀
    by_cases hxN : x ≤ N₀
    · -- bad set empty: every N in the window has `syrMin N ≤ N ≤ x ≤ N₀`
      have h0 : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ 0 := by
        unfold logSum
        rw [Finset.sum_filter]
        refine le_of_eq (Finset.sum_eq_zero fun N hN => ite_eq_right ?_)
        rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hN
        simp only [Set.mem_ofPred_eq, not_lt]
        have := syrMin_le_self N
        omega
      have hRHS : (0 : ℝ) ≤ C * Real.log x / (Real.log N₀) ^ c := by positivity
      linarith
    · -- covering argument over the windows `[N₀^{α^k}, N₀^{α^{k+1}}]`
      push Not at hxN
      have hN₀x : (N₀ : ℝ) < (x : ℝ) := by exact_mod_cast hxN
      have hLxL : Real.log N₀ < Real.log x := Real.log_lt_log hN₀0 hN₀x
      set R := Real.log x / Real.log N₀ with hRdef
      have hR0 : (0 : ℝ) < R := by positivity
      have hR1 : (1 : ℝ) < R := (one_lt_div hLN0).mpr hLxL
      have hlogb0 : (0 : ℝ) < Real.logb alpha R := Real.logb_pos halpha1 hR1
      set K := ⌈Real.logb alpha R⌉₊ with hKdef
      set z : ℕ → ℝ := fun k => (N₀ : ℝ) ^ (alpha ^ k) with hzdef
      have hz0 : z 0 = (N₀ : ℝ) := by simp [hzdef]
      have hzpos : ∀ k, (0 : ℝ) < z k := fun k => Real.rpow_pos_of_pos hN₀0 _
      have hzsucc : ∀ k, (z k) ^ alpha = z (k + 1) := by
        intro k
        simp only [hzdef]
        rw [← Real.rpow_mul hN₀0.le, ← pow_succ]
      have hlogz : ∀ k, Real.log (z k) = alpha ^ k * Real.log N₀ := by
        intro k
        simp only [hzdef]
        rw [Real.log_rpow hN₀0]
      have hzN₀ : ∀ k, (N₀ : ℝ) ≤ z k := by
        intro k
        have h1 : (N₀ : ℝ) = (N₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        rw [h1]
        simp only [hzdef]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (one_le_pow₀ halpha1.le)
      -- top window covers `x`
      have hzK : (x : ℝ) ≤ z K := by
        have hRK : R ≤ alpha ^ K := by
          calc R = alpha ^ Real.logb alpha R :=
                (Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0).symm
            _ ≤ alpha ^ ((K : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le halpha1.le (Nat.le_ceil _)
            _ = alpha ^ K := Real.rpow_natCast alpha K
        have hlog_le : Real.log x ≤ Real.log (z K) := by
          rw [hlogz K]
          calc Real.log x = R * Real.log N₀ := by rw [hRdef]; field_simp
            _ ≤ alpha ^ K * Real.log N₀ :=
                mul_le_mul_of_nonneg_right hRK hLN0.le
        exact (Real.log_le_log_iff hx0 (hzpos K)).mp hlog_le
      -- every bad `N` lands in some window
      have hstep : ∀ m : ℕ, ∀ N : ℕ, (N₀ : ℝ) < (N : ℝ) → (N : ℝ) ≤ z m →
          ∃ k, k < m ∧ z k ≤ (N : ℝ) ∧ (N : ℝ) ≤ z (k + 1) := by
        intro m
        induction m with
        | zero =>
          intro N hlt hle
          rw [hz0] at hle
          exact absurd hle (not_le.mpr hlt)
        | succ m ih =>
          intro N hlt hle
          rcases le_or_gt (z m) (N : ℝ) with hzm | hzm
          · exact ⟨m, Nat.lt_succ_self m, hzm, hle⟩
          · obtain ⟨k, hk, h1, h2⟩ := ih N hlt hzm.le
            exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      set W : ℕ → Finset ℕ :=
        fun k => (logWindow (z k) ((z k) ^ alpha)).filter (· ∈ {N | N₀ < syrMin N})
        with hWdef
      -- per-window bad-mass bound
      have hwin : ∀ k, ∑ N ∈ W k, ((N : ℝ))⁻¹
          ≤ Cw * (Real.log N₀) ^ (-c) * (alpha ^ k * Real.log N₀) := by
        intro k
        have hXzk : X ≤ z k := le_trans hbig (hzN₀ k)
        have hxwzk : xw ≤ z k := le_trans (le_max_left _ _) hXzk
        have hxwN₀ : xw ≤ (N₀ : ℝ) := le_trans (le_max_left _ _) hbig
        have := hwbs N₀ (z k) hxwzk hxwN₀ (hzN₀ k)
        rw [hlogz k] at this
        exact this
      -- cover: bad filter ⊆ ⋃_{k<K} W k
      have hsubset : (oddInterval x).filter (· ∈ {N | N₀ < syrMin N})
          ⊆ (Finset.range K).biUnion W := by
        intro N hN
        rw [Finset.mem_filter] at hN
        obtain ⟨hNi, hNbad⟩ := hN
        rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hNi
        have hNbad' : N₀ < syrMin N := hNbad
        have hNN₀ : N₀ < N := lt_of_lt_of_le hNbad' (syrMin_le_self N)
        have hNlt : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast hNN₀
        have hNx : (N : ℝ) ≤ (x : ℝ) := by
          have : N ≤ x := by omega
          exact_mod_cast this
        obtain ⟨k, hkK, hzk, hzk1⟩ := hstep K N hNlt (le_trans hNx hzK)
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_range.mpr hkK, ?_⟩
        rw [hWdef, Finset.mem_filter]
        refine ⟨mem_logWindow_iff.mpr ⟨hNi.2, hzk, ?_⟩, hNbad⟩
        rw [hzsucc k]
        exact hzk1
      -- sum over an overlapping cover is at most the sum of window sums
      have hbiu : ∀ u : Finset ℕ, ∑ N ∈ u.biUnion W, ((N : ℝ))⁻¹
          ≤ ∑ k ∈ u, ∑ N ∈ W k, ((N : ℝ))⁻¹ := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hui := Finset.sum_union_inter (s₁ := W a) (s₂ := u.biUnion W)
            (f := fun N : ℕ => ((N : ℝ))⁻¹)
          have hnn : (0 : ℝ) ≤ ∑ N ∈ (W a) ∩ (u.biUnion W), ((N : ℝ))⁻¹ :=
            Finset.sum_nonneg fun N _ => by positivity
          linarith [ih]
      -- geometric sum
      have hgeom : ∑ k ∈ Finset.range K, (alpha : ℝ) ^ k ≤ alpha * R / (alpha - 1) := by
        have hK_le : (alpha : ℝ) ^ K ≤ alpha * R := by
          have h1 : ((K : ℕ) : ℝ) < Real.logb alpha R + 1 :=
            Nat.ceil_lt_add_one hlogb0.le
          calc (alpha : ℝ) ^ K = alpha ^ ((K : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ alpha ^ (Real.logb alpha R + 1) :=
                Real.rpow_le_rpow_of_exponent_le halpha1.le h1.le
            _ = alpha * R := by
                rw [Real.rpow_add halpha0,
                  Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0, Real.rpow_one]
                ring
        rw [geom_sum_eq (ne_of_gt halpha1) K, div_le_div_iff_of_pos_right hden]
        linarith [hK_le]
      -- assemble
      have hL_neg : (Real.log N₀) ^ (-c) = ((Real.log N₀) ^ c)⁻¹ :=
        Real.rpow_neg hLN0.le c
      have hLc : (0 : ℝ) ≤ (Real.log N₀) ^ (-c) := Real.rpow_nonneg hLN0.le _
      have hchain : logSum {N | N₀ < syrMin N} (oddInterval x)
          ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k := by
        unfold logSum
        simp_rw [one_div]
        rw [Finset.filter_congr_decidable]
        calc ∑ N ∈ (oddInterval x).filter (· ∈ {N | N₀ < syrMin N}), ((N : ℝ))⁻¹
            ≤ ∑ N ∈ (Finset.range K).biUnion W, ((N : ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubset fun N _ _ => by positivity
          _ ≤ ∑ k ∈ Finset.range K, ∑ N ∈ W k, ((N : ℝ))⁻¹ := hbiu _
          _ ≤ ∑ k ∈ Finset.range K,
                Cw * (Real.log N₀) ^ (-c) * (alpha ^ k * Real.log N₀) :=
              Finset.sum_le_sum fun k _ => hwin k
          _ = Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      have hLR : Real.log N₀ * R = Real.log x := by
        rw [hRdef]; field_simp
      calc logSum {N | N₀ < syrMin N} (oddInterval x)
          ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k :=
            hchain
        _ ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * (alpha * R / (alpha - 1)) := by
            refine mul_le_mul_of_nonneg_left hgeom ?_
            positivity
        _ = Cw * alpha / (alpha - 1) * Real.log x / (Real.log N₀) ^ c := by
            rw [hL_neg, ← hLR]
            field_simp
        _ ≤ C * Real.log x / (Real.log N₀) ^ c := by
            have hAC : Cw * alpha / (alpha - 1) ≤ C := le_max_left _ _
            gcongr
  · -- small `N₀ < X`: trivial harmonic bound `logSum ≤ windowMass 1 x ≤ 4 log x`
    push Not at hbig
    have hLK : (Real.log N₀) ^ c ≤ K1 := by
      have hNX : Real.log N₀ ≤ Real.log X := Real.log_le_log hN₀0 hbig.le
      rcases le_or_gt (Real.log N₀) 1 with hL1 | hL1
      · exact le_trans (Real.rpow_le_one hLN0.le hL1 hc.le) hK11
      · exact le_trans (Real.rpow_le_rpow hLN0.le hNX hc.le) (le_max_right _ _)
    have hharm : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ windowMass 1 x := by
      unfold logSum windowMass
      simp_rw [one_div]
      rw [Finset.filter_congr_decidable]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
      intro N hN
      rw [Finset.mem_filter] at hN
      have hNi := hN.1
      rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hNi
      rw [mem_logWindow_iff]
      have h1 : 1 ≤ N := by omega
      have h2 : N ≤ x := by omega
      exact ⟨hNi.2, by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hwm := windowMass_le_half_log (le_refl (1 : ℝ)) (le_trans one_le_two hx2R)
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2R
    have hdiv1 : Real.log ((x : ℝ) / 1) = Real.log x := by rw [div_one]
    have h4 : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ 4 * Real.log x := by
      rw [hdiv1] at hwm
      have : (2 : ℝ) / 1 = 2 := by norm_num
      linarith [hharm, hwm]
    rw [le_div_iff₀ hLc0]
    have hCK : 4 * K1 ≤ C := le_max_right _ _
    nlinarith [h4, hLK, hlogx0, hK11, hLc0.le, hC0]

noncomputable def C_spine (X : ℝ) : ℝ := 16 * C_syrSum X

theorem C_spine_pos (X : ℝ) : 0 < C_spine X :=
  mul_pos (by norm_num) (C_syrSum_pos X)

theorem tao_collatz_quantitative_spine_atCX :
    ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C_spine X_syrSum / (Real.log N₀) ^ c_ladder
        ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  have hsum := tao_syracuse_quantitative_sum_atCX
  set X : ℝ := X_syrSum with hXdef
  set Ca : ℝ := C_syrSum X with hCadef
  have hCa : 0 < Ca := C_syrSum_pos X
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  rw [show C_spine X = 16 * Ca from rfl]
  intro N₀ x hN₀2 hx2
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hN₀2R : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
  have hLN0 : (0 : ℝ) < Real.log N₀ := Real.log_pos (by linarith)
  have hLc0 : (0 : ℝ) < (Real.log N₀) ^ c := Real.rpow_pos_of_pos hLN0 _
  set D := logSum Set.univ (Finset.Icc 1 x) with hDdef
  set G := logSum {N | colMin N ≤ N₀} (Finset.Icc 1 x) with hGdef
  set B := logSum {N | N₀ < colMin N} (Finset.Icc 1 x) with hBdef
  -- complement split
  have hsplit : G + B = D := by
    rw [hGdef, hBdef, hDdef]
    unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases h : colMin N ≤ N₀
    · have h1 : N ∈ {N | colMin N ≤ N₀} := h
      have h2 : N ∉ {N | N₀ < colMin N} := by simp only [Set.mem_ofPred_eq]; omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Set.mem_univ N)]
      ring
    · have h1 : N ∉ {N | colMin N ≤ N₀} := h
      have h2 : N ∈ {N | N₀ < colMin N} := by simp only [Set.mem_ofPred_eq]; omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Set.mem_univ N)]
      ring
  have hB0 : (0 : ℝ) ≤ B := by
    rw [hBdef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- `D ≥ 1` (the `N = 1` term)
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hDdef]; unfold logSum
    rw [Finset.filter_congr_decidable]
    have h1mem : 1 ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ) := by
      rw [Finset.mem_filter]
      refine ⟨?_, Set.mem_univ 1⟩
      rw [Finset.mem_Icc]
      omega
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ ∑ N ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ), (1 : ℝ) / N :=
          Finset.single_le_sum (f := fun N : ℕ => (1 : ℝ) / N)
            (fun i _ => by positivity) h1mem
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  -- `D` dominates the odd-window mass, so `log x ≤ 8 D`
  have hDodd : logSum Set.univ (oddInterval x) ≤ D := by
    rw [hDdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, -⟩ := hN
    simp only [oddInterval, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  have hDlog : Real.log x ≤ 8 * D := by
    have := log_le_eight_logSum_univ_oddInterval hx2
    linarith
  -- the bad set pulls back through `oddPart` (paper (1.2))
  have hbad : B ≤ logSum {N | oddPart N ∈ {M | N₀ < syrMin M}} (Finset.Icc 1 x) := by
    rw [hBdef]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun N hN => ?_
    have hN1 : 1 ≤ N := by
      simp only [Finset.mem_Icc] at hN
      exact hN.1
    by_cases h : N ∈ {N | N₀ < colMin N}
    · rw [ite_eq_left h]
      have h' : N₀ < colMin N := h
      have hgood : N ∈ {N | oddPart N ∈ {M | N₀ < syrMin M}} := by
        simp only [Set.mem_ofPred_eq]
        rwa [← colMin_eq_syrMin_oddPart (by omega : 0 < N)]
      rw [ite_eq_left hgood]
    · rw [ite_eq_right h]
      have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      split_ifs <;> linarith
  -- (1.2) pullback + C6a
  have hB8 : B ≤ 16 * Ca * D / (Real.log N₀) ^ c := by
    calc B ≤ logSum {N | oddPart N ∈ {M | N₀ < syrMin M}} (Finset.Icc 1 x) := hbad
      _ ≤ 2 * logSum {M | N₀ < syrMin M} (oddInterval x) :=
          logSum_oddPart_pullback _ x
      _ ≤ 2 * (Ca * Real.log x / (Real.log N₀) ^ c) := by
          have := hsum N₀ x hN₀2 hx2
          linarith
      _ ≤ 2 * (Ca * (8 * D) / (Real.log N₀) ^ c) := by gcongr
      _ = 16 * Ca * D / (Real.log N₀) ^ c := by ring
  -- assemble
  unfold logProb
  rw [← hGdef, ← hDdef]
  have hGD : G = D - B := by linarith
  rw [hGD, sub_div, div_self hD0.ne']
  have hBD : B / D ≤ 16 * Ca / (Real.log N₀) ^ c := by
    have h1 : B / D ≤ (16 * Ca * D / (Real.log N₀) ^ c) / D := by gcongr
    calc B / D ≤ (16 * Ca * D / (Real.log N₀) ^ c) / D := h1
      _ = 16 * Ca / (Real.log N₀) ^ c := by field_simp
  linarith [hBD]

theorem tao_collatz_quantitative_spine_atC :
    ∃ X : ℝ, ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C_spine X / (Real.log N₀) ^ c_ladder
        ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) :=
  ⟨X_syrSum, tao_collatz_quantitative_spine_atCX⟩

theorem tao_collatz_quantitative_spine_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C / (Real.log N₀) ^ c_ladder ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  obtain ⟨X, h⟩ := tao_collatz_quantitative_spine_atC
  exact ⟨C_spine X, C_spine_pos X, h⟩

/-- **Theorem 3.1 (minimum form) for `3n-1`**, in the shape of the frozen-map replay. -/
theorem tao_collatz_quantitative_spine :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C / (Real.log N₀) ^ c ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  obtain ⟨C, hC, h⟩ := tao_collatz_quantitative_spine_explicit
  exact ⟨c_ladder, C, c_ladder_pos, hC, h⟩

/-- **Theorem 1.3 for `3n-1`**, in the shape of the frozen-map replay. -/
theorem tao_collatz_spine (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    AlmostAllPos fun N => (colMin N : ℝ) < f N := by
  obtain ⟨cb, Cb, hcb, hCb, hq⟩ := tao_collatz_quantitative_spine
  unfold AlmostAllPos HasLogDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- pick a fixed `N₀` with `Cb/(log N₀)^cb < ε/3`
  have hlogto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpowto : Tendsto (fun n : ℕ => (Real.log n) ^ cb) atTop atTop :=
    (tendsto_rpow_atTop hcb).comp hlogto
  have h0 : Tendsto (fun n : ℕ => Cb / (Real.log n) ^ cb) atTop (nhds 0) :=
    Tendsto.div_atTop tendsto_const_nhds hrpowto
  have hev : ∀ᶠ n : ℕ in atTop, Cb / (Real.log n) ^ cb < ε / 3 :=
    (tendsto_order.1 h0).2 (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀2, hN₀ε⟩ : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ Cb / (Real.log N₀) ^ cb < ε / 3 := by
    obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 2)).exists
    exact ⟨n, hn.2, hn.1⟩
  -- pick `M` past which `f > N₀`
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.eventually_gt_atTop (N₀ : ℝ))
  set SM := logSum Set.univ (Finset.Icc 1 M) with hSMdef
  have hSM0 : (0 : ℝ) ≤ SM := by
    rw [hSMdef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- eventual threshold in `x`
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hlogto.eventually_gt_atTop (24 * SM / ε)).and (eventually_ge_atTop 2))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hlogx_big, hx2⟩ := hX x hx
  -- per-`x` objects
  set D := logSum Set.univ (Finset.Icc 1 x) with hDdef
  set Sgood := logSum {N | (colMin N : ℝ) < f N} (Finset.Icc 1 x) with hSgooddef
  set S1 := logSum {N | colMin N ≤ N₀} (Finset.Icc 1 x) with hS1def
  set S2 := logSum {N | N < M} (Finset.Icc 1 x) with hS2def
  -- `D ≥ 1` (the `N = 1` term)
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hDdef]; unfold logSum
    rw [Finset.filter_congr_decidable]
    have h1mem : 1 ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ) := by
      rw [Finset.mem_filter]
      refine ⟨?_, Set.mem_univ 1⟩
      rw [Finset.mem_Icc]
      omega
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ ∑ N ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ), (1 : ℝ) / N :=
          Finset.single_le_sum (f := fun N : ℕ => (1 : ℝ) / N)
            (fun i _ => by positivity) h1mem
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  -- `log x ≤ 8D` (dominates the odd-window mass)
  have hDodd : logSum Set.univ (oddInterval x) ≤ D := by
    rw [hDdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, -⟩ := hN
    simp only [oddInterval, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  have hDlog : Real.log x ≤ 8 * D := by
    have := log_le_eight_logSum_univ_oddInterval hx2
    linarith
  have hSgood0 : (0 : ℝ) ≤ Sgood := by
    rw [hSgooddef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  have hS20 : (0 : ℝ) ≤ S2 := by
    rw [hS2def]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- `Sgood ≤ D`
  have hSgoodD : Sgood ≤ D := by
    rw [hSgooddef, hDdef]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun N _ => ?_
    rw [ite_eq_left (Set.mem_univ N)]
    have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    split_ifs <;> linarith
  -- the split: `{colMin ≤ N₀} ⊆ {good} ∪ {N < M}` termwise
  have hkey : S1 ≤ Sgood + S2 := by
    rw [hS1def, hSgooddef, hS2def]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun N _ => ?_
    by_cases h1 : N ∈ {N | colMin N ≤ N₀}
    · rw [ite_eq_left h1]
      have h1' : colMin N ≤ N₀ := h1
      rcases le_or_gt M N with h2 | h2
      · have hgood : N ∈ {N | (colMin N : ℝ) < f N} := by
          simp only [Set.mem_ofPred_eq]
          have hs : (colMin N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast h1'
          exact lt_of_le_of_lt hs (hM N h2)
        rw [ite_eq_left hgood]
        have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        split_ifs <;> linarith
      · have hsmall : N ∈ {N | N < M} := h2
        rw [ite_eq_left hsmall]
        have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        split_ifs <;> linarith
    · rw [ite_eq_right h1]
      have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      split_ifs <;> linarith
  -- `S2 ≤ SM` (the small terms live in `Finset.Icc 1 M`)
  have hS2SM : S2 ≤ SM := by
    rw [hS2def, hSMdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, hNM⟩ := hN
    have hNM' : N < M := hNM
    simp only [Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  -- `S2/D < ε/3` from `24·SM/ε < log x ≤ 8D`
  have hS2D : S2 / D < ε / 3 := by
    have h1 : 24 * SM / ε < 8 * D := lt_of_lt_of_le hlogx_big hDlog
    have h2 : 24 * SM < 8 * D * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hD0]
    nlinarith [hS2SM]
  -- quantitative bound at `N₀`
  have hq' : 1 - Cb / (Real.log N₀) ^ cb ≤ S1 / D := hq N₀ x hN₀2 hx2
  -- assemble
  have hp_eq : logProb {N | (colMin N : ℝ) < f N} (Finset.Icc 1 x) = Sgood / D := rfl
  have h2 : S1 / D ≤ Sgood / D + S2 / D := by
    rw [← add_div]
    gcongr
  have hp_ge : 1 - 2 * ε / 3 < Sgood / D := by
    have := hN₀ε
    linarith
  have hp_le : Sgood / D ≤ 1 := by
    rw [div_le_one hD0]
    exact hSgoodD
  rw [hp_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

end TaoMinus

end

/-! ## Tao's Theorem 1.3 for `3n-1` in the repository's shape, and the closed seal -/

namespace Collatz.Wave12.SignSensitive

open Filter Finset Collatz.Theory
open Collatz.Wave1.AdversarialBarriers (minusControl signedControl)
open Collatz.Wave7.RedTeam.Dynamics (UniversalOne)
open Collatz.Wave9.RedTeam.Joint (TaoAlmostBounded BackwardGrowth collatz_instance)
open Collatz.Wave10.RedTeam.Seal
open Collatz.Wave10.RedTeam.MinusKL (minus_backward_growth)
open scoped BigOperators Topology

/-- The replayed map is the repository's `3n-1` control. -/
theorem col_eq_minusControl : TaoMinus.col = minusControl := by
  funext n
  unfold TaoMinus.col minusControl
  by_cases he : n % 2 = 0
  · simp [he]
  · simp [show n % 2 = 1 by omega]

/-- The attained orbit minimum of the replay is below a bound exactly when some ordinary
`3n-1` iterate is. -/
theorem colMin_le_iff (n B : ℕ) : TaoMinus.colMin n ≤ B ↔ ∃ k : ℕ, minusControl^[k] n ≤ B := by
  unfold TaoMinus.colMin
  rw [col_eq_minusControl]
  obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty (fun j ↦ minusControl^[j] n))
  constructor
  · intro h
    exact ⟨k, hk.trans_le h⟩
  · rintro ⟨j, hj⟩
    exact (Nat.sInf_le (show minusControl^[j] n ∈ Set.range (fun t ↦ minusControl^[t] n) from
      ⟨j, rfl⟩)).trans hj

private theorem harmonicRatio_tendsto :
    Tendsto (fun X : ℕ ↦ (harmonic X : ℝ) / Real.log X) atTop (𝓝 1) := by
  have h := (hasNaturalDensity_arithProg 1 0 (by decide)).hasLogDensity
  classical
  change Tendsto (fun X ↦ logSum {n | n ≡ 0 [MOD 1]} X / Real.log X) atTop (𝓝 (1/(1 : ℕ) : ℝ)) at h
  simpa [logSum, Nat.ModEq, Nat.mod_one, harmonic_eq_sum_Icc,
    show ∀ X : ℕ, Ioc 0 X = Icc 1 X from fun X ↦ by ext n; simp; omega] using h

/-- **Tao's Theorem 1.3 for `3n-1`.** For every natural-valued `f` tending to infinity, the
positive starts whose ordinary `3n-1` orbit visits an integer at most `f n` have logarithmic
density one. Equivalently: the frozen integer map on the negative half-line. -/
theorem tao_theorem_1_3_minus : TaoAlmostBounded minusControl := by
  intro f hf
  classical
  let g : ℕ → ℝ := fun n ↦ ((f n + 1 : ℕ) : ℝ)
  have hg : Tendsto g atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hf)
  have hspine := TaoMinus.tao_collatz_spine g hg
  unfold TaoCollatz.AlmostAllPos TaoCollatz.HasLogDensity at hspine
  set A : Set ℕ := {N | (TaoMinus.colMin N : ℝ) < g N} with hA
  set H : Set ℕ := {n : ℕ | 0 < n ∧ ∃ k : ℕ, minusControl^[k] n ≤ f n} with hH
  have memA (n : ℕ) (hn : 0 < n) : n ∈ A ↔ n ∈ H := by
    change ((TaoMinus.colMin n : ℕ) : ℝ) < ((f n + 1 : ℕ) : ℝ) ↔
      0 < n ∧ ∃ j, minusControl^[j] n ≤ f n
    rw [Nat.cast_lt, Nat.lt_succ_iff, colMin_le_iff]
    exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
  have numerator (X : ℕ) : TaoCollatz.logSum A (Finset.Icc 1 X) = logSum H X := by
    simp only [TaoCollatz.logSum, logSum, one_div]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    by_cases hn : 0 < n
    · simp [hn, show 1 ≤ n by omega, memA n hn]
    · simp [hn, show ¬1 ≤ n by omega]
  have denominator (X : ℕ) :
      TaoCollatz.logSum Set.univ (Finset.Icc 1 X) = (harmonic X : ℝ) := by
    simp [TaoCollatz.logSum, harmonic_eq_sum_Icc, one_div]
  have hproduct := hspine.mul harmonicRatio_tendsto
  rw [one_mul] at hproduct
  apply hproduct.congr'
  filter_upwards [harmonicRatio_tendsto.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)]
    with X hpos
  unfold TaoCollatz.logProb logDensityRatio
  rw [numerator, denominator]
  have hn : (harmonic X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (harmonic X : ℝ) / Real.log X at hpos
    simp [hz] at hpos
  field_simp

/-- **The quantitative form.** With one exponent and one constant, at every cutoff the
`3n-1` orbits that fail to descend to `N₀` have harmonic proportion at most
`C / (log N₀)^c`. -/
theorem tao_minus_quantitative :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C / (Real.log N₀) ^ c ≤
        TaoCollatz.logProb {N | ∃ k : ℕ, minusControl^[k] N ≤ N₀} (Finset.Icc 1 x) := by
  obtain ⟨c, C, hc, hC, h⟩ := TaoMinus.tao_collatz_quantitative_spine
  refine ⟨c, C, hc, hC, fun N₀ x hN hx => ?_⟩
  have hset : {N | ∃ k : ℕ, minusControl^[k] N ≤ N₀} = {N | TaoMinus.colMin N ≤ N₀} := by
    ext N
    exact (colMin_le_iff N N₀).symm
  rw [hset]
  exact h N₀ x hN hx

/-- Tao's Theorem 1.3 holds for both signs. -/
theorem tao_both_signs : TaoAlmostBounded Collatz.step ∧ TaoAlmostBounded minusControl :=
  ⟨collatz_instance.1, tao_theorem_1_3_minus⟩

/-- **The second branch of Wave 10D's dichotomy is false.** There is no sign-sensitive gap
in Tao's theorem. -/
theorem no_sign_sensitive_tao_gap :
    ¬ (TaoAlmostBounded Collatz.step ∧ ¬ TaoAlmostBounded minusControl) :=
  fun h => h.2 tao_theorem_1_3_minus

/-- **The seal.** No argument that uses only positivity, root irreducibility, Tao's
Theorem 1.3 and the Krasikov–Lagarias exponent `21/25` can conclude that every start reaches
one: the map `3n-1` has all four properties and two cycles that avoid one. -/
theorem four_property_route_sealed :
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) →
      Collatz.Wave10.RedTeam.Irreducible.RootIrreducible T → TaoAlmostBounded T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → UniversalOne T :=
  sealed_of_tao_minus tao_theorem_1_3_minus

/-- **Four of four.** The map `3n-1` preserves positivity, is root irreducible, satisfies
Tao's Theorem 1.3, has the full Krasikov–Lagarias exponent at every positive target prime to
three, and still has two cycles that never meet one. -/
theorem minus_four_of_four :
    (∀ n, 0 < n → 0 < minusControl n) ∧
    Collatz.Wave10.RedTeam.Irreducible.RootIrreducible minusControl ∧
    TaoAlmostBounded minusControl ∧
    BackwardGrowth minusControl klHighExponent {a | a % 3 ≠ 0} ∧
    (minusControl^[5] 5 = 5 ∧ ∀ k, minusControl^[k] 5 ≠ 1) ∧
    (minusControl^[18] 17 = 17 ∧ ∀ k, minusControl^[k] 17 ≠ 1) ∧
    ¬ UniversalOne minusControl :=
  ⟨fun _ => minus_pos, Collatz.Wave10.RedTeam.Irreducible.minus_root_irreducible,
    tao_theorem_1_3_minus, minus_backward_growth,
    ⟨minus_cycles.2.1, minus_cycles.2.2.2.1⟩, ⟨minus_cycles.2.2.1, minus_cycles.2.2.2.2.1⟩,
    minus_not_universal⟩

/-- **Tao's theorem on the negative half-line.** For the one integer map `n/2`, `3n+1`,
almost every negative start, in logarithmic density, has an iterate of absolute value at
most `f n`, for every `f` tending to infinity. -/
theorem tao_negative_half_line (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ,
      |(signedControl 1)^[k] (-(n : ℤ))| ≤ (f n : ℤ)} 1 :=
  tao_minus_iff_negative_half_line.mp tao_theorem_1_3_minus f hf

end Collatz.Wave12.SignSensitive

/-! ## Thin classes: every residue class of `3n-1` carries the full exponent in each basin -/

namespace Collatz.Wave12.SignSensitive

open Filter Finset Collatz.Theory
open Collatz.Wave1.AdversarialBarriers (minusControl)
open Collatz.Wave7.RedTeam.Dynamics (UniversalOne)
open Collatz.Wave9.RedTeam.Joint (TaoAlmostBounded BackwardGrowth iter_eq_iterate)
open Collatz.Wave9.Multiscale (badStarts)
open Collatz.Wave10.Irreducibility (ClassRules)
open Collatz.Wave10.ShellDecay (classCount classCount_mono bad_iff conjecture_of_thin_class)
open Collatz.Wave10.RedTeam.Seal
open Collatz.Wave10.RedTeam.MinusKL (minus_backward_growth)

/-- The basin of the target `a` under `3n-1`. -/
def minusBasin (a : ℕ) : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, minusControl^[k] n = a}

/-- Closed under doubling and under the odd inverse branch of `3n-1`. -/
def MinusBackwardClosed (B : Set ℕ) : Prop :=
  (∀ n, n ∈ B → 2 * n ∈ B) ∧ (∀ w, w % 2 = 1 → 3 * w - 1 ∈ B → w ∈ B)

theorem minusBasin_backwardClosed (a : ℕ) : MinusBackwardClosed (minusBasin a) := by
  constructor
  · rintro n ⟨hn, k, hk⟩
    refine ⟨by omega, k + 1, ?_⟩
    rw [Function.iterate_succ_apply, show minusControl (2 * n) = n by simp [minusControl], hk]
  · rintro w hw ⟨-, k, hk⟩
    refine ⟨by omega, k + 1, ?_⟩
    rw [Function.iterate_succ_apply, show minusControl w = 3 * w - 1 by simp [minusControl, hw],
      hk]

/-- A basin member other than the target moves forward inside the basin. -/
theorem minusBasin_forward {a n : ℕ} (h : n ∈ minusBasin a) (hne : n ≠ a) :
    minusControl n ∈ minusBasin a := by
  obtain ⟨hn, k, hk⟩ := h
  rcases k with _ | k
  · exact absurd hk hne
  · exact ⟨minus_pos hn, k, by rwa [Function.iterate_succ_apply] at hk⟩

open scoped Classical in
/-- Members of `B` up to `X` in the class of `-x` modulo `N`. -/
noncomputable def reflCount (B : Set ℕ) (x N X : ℕ) : ℕ :=
  ((Ioc 0 X).filter (fun n => n ∈ B ∧ N ∣ n + x)).card

/-- A congruence rule for a class transports to the reflected class. -/
private theorem refl_core {y N' n A K Q : ℕ}
    (hc : ∀ m, m ≡ y [MOD N'] → A * m ≡ K [MOD Q]) (hn : N' ∣ n + y) : Q ∣ A * n + K := by
  have h0 : A * y ≡ K [MOD Q] := hc y (Nat.ModEq.refl y)
  have hy : y + (n + y) ≡ y [MOD N'] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hn).add_left y
  have h1 : A * (y + (n + y)) ≡ K [MOD Q] := hc _ hy
  have h2 : A * y + A * (n + y) ≡ A * y + 0 [MOD Q] := by
    rw [← mul_add, add_zero]
    exact h1.trans h0.symm
  have h3 : A * (n + y) ≡ 0 [MOD Q] := Nat.ModEq.add_left_cancel' (A * y) h2
  have h4 : A * n + K ≡ A * n + A * y [MOD Q] := h0.symm.add_left (A * n)
  rw [← mul_add] at h4
  exact Nat.modEq_zero_iff_dvd.mp (h4.trans h3)

/-- **Reflection.** For a set closed under the inverse moves of `3n-1`, count domination of
the reflected classes obeys the class rules of the frozen map. This is the unit-offset
isomorphism at the level of residue classes. -/
theorem refl_count_rules {B : Set ℕ} (hB : MinusBackwardClosed B) (c0 M0 : ℕ) :
    ClassRules (fun x N => ∃ C : ℕ, ∀ X, reflCount B x N X ≤ classCount B c0 M0 (C * X)) where
  restrict := fun {x N x' N'} ⟨C, hC⟩ hc => ⟨C, fun X => le_trans (by
    classical
    refine card_le_card fun n hn => ?_
    simp only [mem_filter] at hn ⊢
    have h := refl_core (A := 1) (K := x) (Q := N) (n := n) (y := x') (N' := N')
      (fun m hm => by simpa using hc m hm) hn.2.2
    exact ⟨hn.1, hn.2.1, by simpa using h⟩) (hC X)⟩
  half := fun {x N y N'} ⟨C, hC⟩ hc => ⟨C * 2, fun X => by
    classical
    rw [mul_assoc]
    refine le_trans ?_ (hC (2 * X))
    refine card_le_card_of_injOn (fun n => 2 * n) (fun n hn => ?_)
      (fun a _ b _ hab => by simpa using hab)
    simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hB.1 n hn.2.1, refl_core hc hn.2.2⟩⟩
  odd := fun {x N y N'} ⟨C, hC⟩ hc => ⟨C, fun X => by
    classical
    have pull : ∀ n, N' ∣ n + y → 3 * N ∣ 2 * n + (3 * x + 1) ∧ 3 ∣ 2 * n + 1 := by
      intro n hn
      have hd : 3 * N ∣ 2 * n + (3 * x + 1) := refl_core hc hn
      have h3 : 3 ∣ 2 * n + (3 * x + 1) := (Dvd.intro N rfl).trans hd
      exact ⟨hd, by omega⟩
    refine le_trans ?_ (hC X)
    refine card_le_card_of_injOn (fun n => (2 * n + 1) / 3) (fun n hn => ?_) ?_
    · simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
      obtain ⟨hd, w, hw⟩ := pull n hn.2.2
      have hwdiv : (2 * n + 1) / 3 = w := by omega
      rw [hwdiv]
      refine ⟨⟨by omega, by omega⟩, hB.2 w (by omega) ?_, ?_⟩
      · rw [show 3 * w - 1 = 2 * n by omega]
        exact hB.1 n hn.2.1
      · have h3 : 3 * N ∣ 3 * (w + x) := by
          rw [show 3 * (w + x) = 2 * n + (3 * x + 1) by omega]
          exact hd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h3
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_Ioc] at ha hb
      obtain ⟨-, wa, hwa⟩ := pull a ha.2.2
      obtain ⟨-, wb, hwb⟩ := pull b hb.2.2
      simp only at hab
      omega⟩

open scoped Classical in
/-- **Domination by any one class, for `3n-1`.** For a set closed under the inverse moves of
`3n-1` and any residue class of any positive modulus, the members prime to three up to `X`
number at most a constant times the members of that one class up to a constant multiple of
`X`. -/
theorem minus_class_domination {B : Set ℕ} (hB : MinusBackwardClosed B) (c0 : ℕ) {M0 : ℕ}
    (hM : 0 < M0) :
    ∃ Ns C : ℕ, 0 < Ns ∧ ∀ X, ((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).card ≤
      Ns * classCount B c0 M0 (C * X) := by
  have R := refl_count_rules hB c0 M0
  have hsrc : ∃ C : ℕ, ∀ X, reflCount B (c0 * (M0 - 1)) M0 X ≤ classCount B c0 M0 (C * X) :=
    ⟨1, fun X => by
      rw [one_mul]
      refine card_le_card fun n hn => ?_
      simp only [mem_filter] at hn ⊢
      refine ⟨hn.1, hn.2.1, ?_⟩
      obtain ⟨p, hp⟩ : ∃ p, M0 = p + 1 := ⟨M0 - 1, by omega⟩
      have h1 : n + c0 * (M0 - 1) ≡ 0 [MOD M0] := Nat.modEq_zero_iff_dvd.mpr hn.2.2
      have h2 : n + c0 * (M0 - 1) + c0 ≡ 0 + c0 [MOD M0] := h1.add_right c0
      have h3 : n + c0 * (M0 - 1) + c0 = n + M0 * c0 := by
        rw [hp]; simp; ring
      rw [h3, zero_add] at h2
      have h4 : n + M0 * c0 ≡ n [MOD M0] :=
        (Nat.ModEq.refl n).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M0 c0))
      exact h4.symm.trans h2⟩
  obtain ⟨Ns0, hNs0, hN0⟩ := R.saturate hM hsrc
  have hNs : 0 < 3 * Ns0 := by omega
  have hN : ∀ t, ¬ 3 ∣ t →
      ∃ C : ℕ, ∀ X, reflCount B t (3 * Ns0) X ≤ classCount B c0 M0 (C * X) :=
    fun t ht => R.refine (hN0 t ht) (Dvd.intro_left 3 rfl)
  have key : ∀ r : ℕ, ∃ C : ℕ, ¬ 3 ∣ r →
      ∀ X, reflCount B (r * (3 * Ns0 - 1)) (3 * Ns0) X ≤ classCount B c0 M0 (C * X) := by
    intro r
    by_cases hr : 3 ∣ r
    · exact ⟨0, fun h => absurd hr h⟩
    · have ht : ¬ 3 ∣ r * (3 * Ns0 - 1) := by
        intro hd
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hd with h | h
        · exact hr h
        · omega
      obtain ⟨C, hC⟩ := hN _ ht
      exact ⟨C, fun _ => hC⟩
  choose Cf hCf using key
  refine ⟨3 * Ns0, (range (3 * Ns0)).sup Cf, hNs, fun X => ?_⟩
  rw [card_eq_sum_card_fiberwise (f := fun n => n % (3 * Ns0)) (t := range (3 * Ns0))
    (fun n _ => mem_range.mpr (Nat.mod_lt n hNs))]
  calc _ ≤ ∑ _r ∈ range (3 * Ns0),
        classCount B c0 M0 ((range (3 * Ns0)).sup Cf * X) := by
        refine sum_le_sum fun r hr => ?_
        by_cases h3 : 3 ∣ r
        · have he : (((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).filter
              (fun n => n % (3 * Ns0) = r)) = ∅ := by
            refine filter_eq_empty_iff.mpr fun n hn hnr => ?_
            simp only [mem_filter] at hn
            apply hn.2.2
            have hdecomp := Nat.mod_add_div n (3 * Ns0)
            obtain ⟨q, hq⟩ := h3
            refine ⟨q + Ns0 * (n / (3 * Ns0)), ?_⟩
            linarith [hdecomp, hnr, hq]
          rw [he]
          simp
        · have h1 := hCf r h3 X
          refine le_trans (le_trans (card_le_card fun m hm => ?_) h1)
            (classCount_mono B c0 M0 (Nat.mul_le_mul_right X (le_sup hr)))
          simp only [mem_filter] at hm ⊢
          refine ⟨hm.1.1, hm.1.2.1, ?_⟩
          have hdecomp := Nat.mod_add_div m (3 * Ns0)
          rw [hm.2] at hdecomp
          have hsucc : 3 * Ns0 - 1 + 1 = 3 * Ns0 := by omega
          have e2 : r * (3 * Ns0 - 1) + r = r * (3 * Ns0) := by
            calc r * (3 * Ns0 - 1) + r = r * (3 * Ns0 - 1 + 1) := by ring
              _ = r * (3 * Ns0) := by rw [hsucc]
          refine ⟨m / (3 * Ns0) + r, ?_⟩
          linarith [hdecomp, e2]
    _ = 3 * Ns0 * _ := by simp

/-- Replace the odd part `m` of `n` by `4m-1`. -/
def lift4m (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if n % 2 = 0 then 2 * lift4m (n / 2) else 4 * n - 1
termination_by n
decreasing_by omega

private theorem lift4m_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) :
    lift4m n = 2 * lift4m (n / 2) := by
  rw [lift4m]; simp [hn.ne', h]

private theorem lift4m_odd {n : ℕ} (h : n % 2 = 1) : lift4m n = 4 * n - 1 := by
  rw [lift4m]; simp [show n ≠ 0 by omega, show ¬ n % 2 = 0 by omega]

private theorem lift4m_facts {a : ℕ} (ha : ¬ 3 ∣ a) (n : ℕ) (hn : 0 < n) :
    0 < lift4m n ∧ lift4m n ≤ 4 * n ∧ lift4m n % 2 = n % 2 ∧
    (3 ∣ n → n ∈ minusBasin a → lift4m n ∈ minusBasin a) ∧ (3 ∣ n → ¬ 3 ∣ lift4m n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (n / 2) (by omega) (by omega)
      rw [lift4m_even hn h]
      refine ⟨by omega, by omega, by omega, fun hd hb => ?_, fun hd => ?_⟩
      · have hfw := minusBasin_forward hb (fun e => ha (e ▸ hd))
        rw [show minusControl n = n / 2 by simp [minusControl, h]] at hfw
        exact (minusBasin_backwardClosed a).1 _ (h4 (by omega) hfw)
      · have := h5 (by omega)
        omega
    · rw [lift4m_odd h]
      refine ⟨by omega, by omega, by omega, fun hd hb => ?_, fun hd => by omega⟩
      have hfw := minusBasin_forward hb (fun e => ha (e ▸ hd))
      rw [show minusControl n = 3 * n - 1 by simp [minusControl, h]] at hfw
      refine (minusBasin_backwardClosed a).2 _ (by omega) ?_
      rw [show 3 * (4 * n - 1) - 1 = 2 * (2 * (3 * n - 1)) by omega]
      exact (minusBasin_backwardClosed a).1 _ ((minusBasin_backwardClosed a).1 _ hfw)

private theorem lift4m_inj : ∀ n, 0 < n → ∀ m, 0 < m → lift4m n = lift4m m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn m hm heq
    have pn := (lift4m_facts (a := 1) (by norm_num) n hn).2.2.1
    have pm := (lift4m_facts (a := 1) (by norm_num) m hm).2.2.1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : m % 2 = 0 := by omega
      rw [lift4m_even hn h, lift4m_even hm h'] at heq
      have := ih (n / 2) (by omega) (by omega) (m / 2) (by omega) (by omega)
      omega
    · have h' : m % 2 = 1 := by omega
      rw [lift4m_odd h, lift4m_odd h'] at heq
      omega

open scoped Classical in
/-- The predecessors of a target prime to three up to `X` are at most twice its
predecessors prime to three up to `4X`. -/
theorem minus_basin_count_le_nonmultiples {a : ℕ} (ha : ¬ 3 ∣ a) (X : ℕ) :
    ((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card ≤
      2 * ((Ioc 0 (4 * X)).filter (fun n => n ∈ minusBasin a ∧ ¬ 3 ∣ n)).card := by
  have hsplit := card_filter_add_card_filter_not
    (s := (Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)) (fun n => 3 ∣ n)
  rw [filter_filter, filter_filter] at hsplit
  have h1 : ((Icc 1 X).filter (fun n => (∃ k, minusControl^[k] n = a) ∧ 3 ∣ n)).card ≤
      ((Ioc 0 (4 * X)).filter (fun n => n ∈ minusBasin a ∧ ¬ 3 ∣ n)).card := by
    refine card_le_card_of_injOn lift4m (fun n hn => ?_) (fun x hx y hy hxy => ?_)
    · simp only [mem_coe, mem_filter, mem_Icc, mem_Ioc] at hn ⊢
      obtain ⟨f1, f2, -, f4, f5⟩ := lift4m_facts ha n (by omega)
      exact ⟨⟨f1, by omega⟩, f4 hn.2.2 ⟨by omega, hn.2.1⟩, f5 hn.2.2⟩
    · simp only [mem_coe, mem_filter, mem_Icc] at hx hy
      exact lift4m_inj x (by omega) y (by omega) hxy
  have h2 : ((Icc 1 X).filter (fun n => (∃ k, minusControl^[k] n = a) ∧ ¬ 3 ∣ n)).card ≤
      ((Ioc 0 (4 * X)).filter (fun n => n ∈ minusBasin a ∧ ¬ 3 ∣ n)).card := by
    refine card_le_card fun n hn => ?_
    simp only [mem_filter, mem_Icc, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, hn.2.1⟩, hn.2.2⟩
  omega

/-- **Every residue class carries the full exponent, in every basin of `3n-1`.** For every
positive target `a` prime to three, every positive modulus `M` and every class `c`, the
`3n-1` predecessors of `a` in the class `c` modulo `M` number at least `κ Y^(21/25)` up to
`Y`, for all large `Y`. -/
theorem minus_basin_class_growth {a : ℕ} (ha0 : 0 < a) (ha : a % 3 ≠ 0) {M : ℕ} (hM : 0 < M)
    (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin a) c M Y := by
  classical
  obtain ⟨c0, hc0, low⟩ := minus_backward_growth a ha ha0
  obtain ⟨Ns, C, hNs, hdom⟩ := minus_class_domination (minusBasin_backwardClosed a) c hM
  set D : ℕ := (C + 1) * 4 with hD
  have hDpos : 0 < D := by omega
  have hγ : 0 < klHighExponent := klHighExponent_pos
  have hden : (0:ℝ) < (2 * (D:ℝ))^klHighExponent * (2 * Ns) := by positivity
  refine ⟨c0 / ((2 * (D:ℝ))^klHighExponent * (2 * Ns)), div_pos hc0 hden, D * a, fun Y hY => ?_⟩
  set X := Y / D with hXdef
  have hXa : a ≤ X := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hY)
  have hDX : D * X ≤ Y := Nat.mul_div_le Y D
  have hYlt : Y < D * (X + 1) := Nat.lt_mul_div_succ Y hDpos
  have hcount : ((((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card : ℕ) : ℝ) ≤
      2 * Ns * (classCount (minusBasin a) c M Y : ℝ) := by
    have h1 := minus_basin_count_le_nonmultiples (a := a) (by omega) X
    have h2 := hdom (4 * X)
    have h3 : classCount (minusBasin a) c M (C * (4 * X)) ≤ classCount (minusBasin a) c M Y :=
      classCount_mono _ _ _ (le_trans (by rw [hD]; nlinarith) hDX)
    have h4 : ((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card ≤
        2 * Ns * classCount (minusBasin a) c M Y := by
      calc _ ≤ 2 * (Ns * classCount (minusBasin a) c M (C * (4 * X))) :=
            h1.trans (Nat.mul_le_mul_left 2 h2)
        _ ≤ 2 * (Ns * classCount (minusBasin a) c M Y) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Ns h3)
        _ = _ := by ring
    exact_mod_cast h4
  have hXY : (Y : ℝ) / (2 * D) ≤ X := by
    rw [div_le_iff₀ (by positivity)]
    have : Y ≤ X * (2 * D) := by nlinarith
    exact_mod_cast this
  have hpow : ((Y : ℝ) / (2 * D))^klHighExponent ≤ (X : ℝ)^klHighExponent :=
    Real.rpow_le_rpow (by positivity) hXY hγ.le
  rw [Real.div_rpow (Nat.cast_nonneg Y) (by positivity)] at hpow
  have hlow := low X hXa
  have hpos : (0:ℝ) < (2 * (D:ℝ))^klHighExponent := by positivity
  have hNsR : (0:ℝ) < Ns := by exact_mod_cast hNs
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have h5 : c0 * ((Y : ℝ)^klHighExponent / (2 * (D:ℝ))^klHighExponent) ≤
      2 * Ns * (classCount (minusBasin a) c M Y : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow hc0.le).trans (hlow.trans hcount)
  rw [mul_div_assoc', div_le_iff₀ hpos] at h5
  nlinarith

/-- A periodic target that avoids another point is avoided by it in turn. -/
private theorem avoid_of_periodic {x y p : ℕ} (hp0 : 0 < p) (hp : minusControl^[p] x = x)
    (h : ∀ k, minusControl^[k] y ≠ x) : ∀ k, minusControl^[k] x ≠ y := by
  intro k hk
  have hfix : minusControl^[p * k] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hp k
  refine h (p * k - k) ?_
  have hsplit : p * k = (p * k - k) + k := by
    have : k ≤ p * k := Nat.le_mul_of_pos_left k hp0
    omega
  rw [hsplit, Function.iterate_add_apply, hk] at hfix
  exact hfix

/-- Basins of targets neither of which reaches the other are disjoint. -/
theorem minusBasin_disjoint {a b : ℕ} (hab : ∀ k, minusControl^[k] a ≠ b)
    (hba : ∀ k, minusControl^[k] b ≠ a) : Disjoint (minusBasin a) (minusBasin b) := by
  refine Set.disjoint_left.mpr ?_
  rintro n ⟨-, i, hi⟩ ⟨-, j, hj⟩
  rcases Nat.le_total i j with h | h
  · refine hab (j - i) ?_
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]
  · refine hba (i - j) ?_
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hi]

/-- **The `5`-basin and the `17`-basin.** They are disjoint from each other and from the
basin of one, and each has at least `κ Y^(21/25)` members up to `Y` in every residue class
of every positive modulus. -/
theorem minus_five_and_seventeen_class_growth {M : ℕ} (hM : 0 < M) (c : ℕ) :
    (∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin 5) c M Y) ∧
    (∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin 17) c M Y) ∧
    Disjoint (minusBasin 5) (minusBasin 1) ∧ Disjoint (minusBasin 17) (minusBasin 1) ∧
    Disjoint (minusBasin 5) (minusBasin 17) := by
  obtain ⟨h1, h5, h17, h51, h171, h175⟩ := minus_cycles
  refine ⟨minus_basin_class_growth (by norm_num) (by norm_num) hM c,
    minus_basin_class_growth (by norm_num) (by norm_num) hM c,
    minusBasin_disjoint h51 (avoid_of_periodic (by norm_num) h1 h51),
    minusBasin_disjoint h171 (avoid_of_periodic (by norm_num) h1 h171),
    minusBasin_disjoint (avoid_of_periodic (by norm_num) h5 h175) h175⟩

/-! ### The thin-class criterion needs the sign -/

/-- Positive starts whose `T`-orbit never reaches one. -/
def badSet (T : ℕ → ℕ) : Set ℕ := {n | 0 < n ∧ ∀ k : ℕ, T^[k] n ≠ 1}

/-- The hypothesis of Wave 10B's `conjecture_of_thin_class`, for an arbitrary map: in the
class `c` modulo `M`, the starts that never reach one fall below `ε Y^(21/25)` at
arbitrarily large `Y`, for every `ε`. -/
def ThinClass (T : ℕ → ℕ) (c M : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℕ in atTop,
    (classCount (badSet T) c M Y : ℝ) < ε * (Y : ℝ) ^ klHighExponent

theorem badSet_step : badSet Collatz.step = badStarts := by
  ext n
  rw [bad_iff]
  simp only [badSet, Set.mem_ofPred_eq, iter_eq_iterate]

/-- **For the frozen map, one thin class is exactly the conjecture.** -/
theorem thin_class_iff_conjecture {M : ℕ} (hM : 0 < M) (c : ℕ) :
    ThinClass Collatz.step c M ↔ Collatz.Conjecture := by
  constructor
  · intro h
    refine conjecture_of_thin_class hM c ?_
    simpa only [ThinClass, badSet_step] using h
  · intro hconj ε hε
    have hempty : ∀ Y, classCount (badSet Collatz.step) c M Y = 0 := by
      intro Y
      classical
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n _ hn => ?_)
      obtain ⟨hpos, hbad⟩ := hn.1
      obtain ⟨k, hk⟩ := hconj n hpos
      exact hbad k (by rw [← iter_eq_iterate]; exact hk)
    refine (eventually_ge_atTop 1).frequently.mono fun Y hY => ?_
    rw [hempty]
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
    simpa using mul_pos hε (Real.rpow_pos_of_pos hYpos klHighExponent)

/-- A basin of a target that never reaches one consists of starts that never reach one. -/
theorem minusBasin_subset_bad {a : ℕ} (h : ∀ k, minusControl^[k] a ≠ 1) :
    minusBasin a ⊆ badSet minusControl := by
  rintro n ⟨hn, i, hi⟩
  refine ⟨hn, fun j hj => ?_⟩
  rcases Nat.le_total i j with hij | hij
  · refine h (j - i) ?_
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]
  · have ha : minusControl^[i - j] 1 = a := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hi]
    have hper : minusControl^[2 * (i - j)] 1 = 1 := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed minus_cycles.1 (i - j)
    refine h (i - j) ?_
    rw [← ha, ← Function.iterate_add_apply, ← two_mul]
    exact hper

/-- **No class of `3n-1` is thin.** In every residue class of every positive modulus the
starts that never reach one number at least `κ Y^(21/25)`; the `5`-basin alone supplies
them, and so does the `17`-basin. -/
theorem minus_no_thin_class {M : ℕ} (hM : 0 < M) (c : ℕ) : ¬ ThinClass minusControl c M := by
  intro thin
  obtain ⟨κ, hκ, Y0, low⟩ :=
    minus_basin_class_growth (a := 5) (by norm_num) (by norm_num) hM c
  obtain ⟨Y, hlt, hY⟩ := ((thin κ hκ).and_eventually (eventually_ge_atTop Y0)).exists
  have hsub : classCount (minusBasin 5) c M Y ≤ classCount (badSet minusControl) c M Y := by
    classical
    refine card_le_card fun n hn => ?_
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, minusBasin_subset_bad minus_cycles.2.2.2.1 hn.2.1, hn.2.2⟩
  have hsubR : (classCount (minusBasin 5) c M Y : ℝ) ≤ classCount (badSet minusControl) c M Y := by
    exact_mod_cast hsub
  exact (lt_irrefl _) (((low Y hY).trans hsubR).trans_lt hlt)

/-- **The thin-class route must use the sign.** No argument that uses only positivity, root
irreducibility, Tao's Theorem 1.3 and the Krasikov–Lagarias exponent can produce a thin
class: `3n-1` has all four and no thin class at all. For the frozen map a thin class is
equivalent to the conjecture, so a proof by this route must use an arithmetic property that
`3n-1` lacks. -/
theorem thin_class_route_needs_sign :
    (∀ M c : ℕ, 0 < M → (ThinClass Collatz.step c M ↔ Collatz.Conjecture)) ∧
    (∀ M c : ℕ, 0 < M → ¬ ThinClass minusControl c M) ∧
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) →
      Collatz.Wave10.RedTeam.Irreducible.RootIrreducible T → TaoAlmostBounded T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → ∃ M c : ℕ, 0 < M ∧ ThinClass T c M :=
  ⟨fun _ c hM => thin_class_iff_conjecture hM c, fun _ c hM => minus_no_thin_class hM c,
    fun hall => by
      obtain ⟨M, c, hM, hthin⟩ := hall minusControl (fun _ => minus_pos)
        Collatz.Wave10.RedTeam.Irreducible.minus_root_irreducible tao_theorem_1_3_minus
        minus_backward_growth
      exact minus_no_thin_class hM c hthin⟩

end Collatz.Wave12.SignSensitive

/-! ## Axiom audit -/

#print axioms TaoMinus.syr_odd
#print axioms TaoMinus.syr_iterate_odd
#print axioms TaoMinus.two_pow_val_mul_syr'
#print axioms TaoMinus.col_pos
#print axioms TaoMinus.col_iterate_pos
#print axioms TaoMinus.col_iterate_oddPart
#print axioms TaoMinus.col_reaches_syr
#print axioms TaoMinus.oddPart_col_iterate
#print axioms TaoMinus.colMin_eq_syrMin_oddPart
#print axioms TaoMinus.valSum_zero
#print axioms TaoMinus.valSum_succ
#print axioms TaoMinus.pre_valVec
#print axioms TaoMinus.fnat_valVec
#print axioms TaoMinus.fnatSum_succ
#print axioms TaoMinus.key_aux
#print axioms TaoMinus.syr_iterate_key
#print axioms TaoMinus.valSum_mono
#print axioms TaoMinus.fnat_valVec_le
#print axioms TaoMinus.syr_iterate_le
#print axioms TaoMinus.syr_descent_bound
#print axioms TaoMinus.valVec_eq_iff_dvd
#print axioms TaoMinus.valVec_unique_of_affine
#print axioms TaoMinus.syracZ_apply
#print axioms TaoMinus.syracZ_map_cast
#print axioms TaoMinus.syracZ_eq_rev_fnat
#print axioms TaoMinus.osc_syracZ_eq_sum_dev
#print axioms TaoMinus.C_fineScale_pos
#print axioms TaoMinus.osc_syracZ_reflect
#print axioms TaoMinus.fine_scale_mixing_at
#print axioms TaoMinus.valuationResidue_eq_neg
#print axioms TaoMinus.valVec_eq_iff_residue
#print axioms TaoMinus.valuationResidue_odd
#print axioms TaoMinus.odd_and_valVec_eq_iff_cast
#print axioms TaoMinus.unifOddMod_map_valVec_apply
#print axioms TaoMinus.valVec_pos
#print axioms TaoMinus.unifOddMod_map_valVec_apply_eq_zero_of_not_pos
#print axioms TaoMinus.valVec_stable_below
#print axioms TaoMinus.truncateVal_natCast
#print axioms TaoMinus.truncated_uniform_eq_geom
#print axioms TaoMinus.truncated_val_dTV_le
#print axioms TaoMinus.valuation_dist_atC
#print axioms TaoMinus.valuation_dist_explicit
#print axioms TaoMinus.valuation_dist
#print axioms TaoMinus.passTime_stepback
#print axioms TaoMinus.valSum_lower_geom_atCX
#print axioms TaoMinus.valSum_lower_tail_atCX
#print axioms TaoMinus.descent_passes_atX
#print axioms TaoMinus.first_passage_nonescape_atCX
#print axioms TaoMinus.syr_iterate_bracket
#print axioms TaoMinus.valSum_dev_on_good
#print axioms TaoMinus.two_rpow_valSum_bounds
#print axioms TaoMinus.syr_iterate_good_bracket
#print axioms TaoMinus.syr_iterate_good_bracket'
#print axioms TaoMinus.not_goodTuple_iff_prefix_dev
#print axioms TaoMinus.goodTuple_prefix_dev_sum_atCX
#print axioms TaoMinus.approx_good_tuple_whp_atCX
#print axioms TaoMinus.passtime_edge_of_good_atX
#print axioms TaoMinus.passtime_window_inner_atCX
#print axioms TaoMinus.approx_passtime_window_atCX
#print axioms TaoMinus.first_passage_window_reduce_atCX
#print axioms TaoMinus.approxMainTerm_eq_steppedMid
#print axioms TaoMinus.steppedMid_le_approxMainTerm
#print axioms TaoMinus.good_nested
#print axioms TaoMinus.stepback_passage_scale_atX
#print axioms TaoMinus.slack_minus_at
#print axioms TaoMinus.stepback_size_window_atX
#print axioms TaoMinus.firstPassMid_le_steppedMid_atX
#print axioms TaoMinus.eprime_forces_passTime
#print axioms TaoMinus.passes_of_eprime
#print axioms TaoMinus.earlyReturn_size_contra_minus_atX
#print axioms TaoMinus.reverse_early_return_whp_atCX
#print axioms TaoMinus.steppedMid_le_firstPassMid_add_atCX
#print axioms TaoMinus.first_passage_stepback_reduce_atCX
#print axioms TaoMinus.truncation_error_bound_atCX
#print axioms TaoMinus.first_passage_truncation_reindex_atCX
#print axioms TaoMinus.first_passage_affine_reindex_atCX
#print axioms TaoMinus.first_passage_approx_atCX
#print axioms TaoMinus.passLoc_odd
#print axioms TaoMinus.passLoc_le
#print axioms TaoMinus.passLoc_le_cast
#print axioms TaoMinus.dTV_passLoc_event_witness
#print axioms TaoMinus.approxMainTerm_eq_sum_perNTerm
#print axioms TaoMinus.perNTerm_pointmass
#print axioms TaoMinus.harmonic_reindex
#print axioms TaoMinus.cn_bound_at
#print axioms TaoMinus.cn_class_summable
#print axioms TaoMinus.harmZfine_eq_sum_cn
#print axioms TaoMinus.mainZ_eq_sum_fiber_cn
#print axioms TaoMinus.cn_nonneg
#print axioms TaoMinus.harmZfine_sub_mainZ_le_osc
#print axioms TaoMinus.perNGoodMass_eq_iid
#print axioms TaoMinus.syracZ_toReal_eq_tsum_fnat
#print axioms TaoMinus.solvable_iff_fmapZ
#print axioms TaoMinus.perNHarmonic_eq_sum_cn
#print axioms TaoMinus.Nstar_odd
#print axioms TaoMinus.Nstar_mem_logWindow_atX
#print axioms TaoMinus.Nstar_cast
#print axioms TaoMinus.perNHarmonic_le_at
#print axioms TaoMinus.perNTerm_harmonic_approx_atCX
#print axioms TaoMinus.syracZ_sub_perNGoodMass_bound_atCX
#print axioms TaoMinus.perNHarmonic_eq_harmZfine_approx_atCX
#print axioms TaoMinus.C_mainZbridge_pos
#print axioms TaoMinus.harmZfine_to_mainZ_at
#print axioms TaoMinus.C_harmonicZ_pos
#print axioms TaoMinus.harmonic_to_Z_atCX
#print axioms TaoMinus.C_mainZ_pos
#print axioms TaoMinus.mainZ_bound_atCX
#print axioms TaoMinus.C_perNTermEval_pos
#print axioms TaoMinus.perNTerm_eval_atCX
#print axioms TaoMinus.C_approxToZ_pos
#print axioms TaoMinus.approxMainTerm_to_Z_atCX
#print axioms TaoMinus.C_windowStable_pos
#print axioms TaoMinus.approxMainTerm_window_stable_atCX
#print axioms TaoMinus.C_stab_pos
#print axioms TaoMinus.stabilization_atCX
#print axioms TaoMinus.stabilization_atC
#print axioms TaoMinus.stabilization_explicit
#print axioms TaoMinus.stabilization
#print axioms TaoMinus.syrMin_le_syrMin_iterate
#print axioms TaoMinus.syrMin_le_self
#print axioms TaoMinus.passes_mono
#print axioms TaoMinus.passLoc_le_of_passes
#print axioms TaoMinus.passTime_anti
#print axioms TaoMinus.syrMin_passLoc_anti
#print axioms TaoMinus.descentEvent_mono
#print axioms TaoMinus.syrMin_le_of_descentEvent
#print axioms TaoMinus.C_descStep_pos
#print axioms TaoMinus.descentProb_step_atCX
#print axioms TaoMinus.descentProb_base_atCX
#print axioms TaoMinus.C_descLadder_pos
#print axioms TaoMinus.descentProb_ladder_atCX
#print axioms TaoMinus.C_descWhp_pos
#print axioms TaoMinus.descent_whp_atCX
#print axioms TaoMinus.C_windowBad_pos
#print axioms TaoMinus.window_bad_sum_atCX
#print axioms TaoMinus.C_syrSum_pos
#print axioms TaoMinus.tao_syracuse_quantitative_sum_atCX
#print axioms TaoMinus.C_spine_pos
#print axioms TaoMinus.tao_collatz_quantitative_spine_atCX
#print axioms TaoMinus.tao_collatz_quantitative_spine_atC
#print axioms TaoMinus.tao_collatz_quantitative_spine_explicit
#print axioms TaoMinus.tao_collatz_quantitative_spine
#print axioms TaoMinus.tao_collatz_spine
#print axioms Collatz.Wave12.SignSensitive.col_eq_minusControl
#print axioms Collatz.Wave12.SignSensitive.colMin_le_iff
#print axioms Collatz.Wave12.SignSensitive.tao_theorem_1_3_minus
#print axioms Collatz.Wave12.SignSensitive.tao_minus_quantitative
#print axioms Collatz.Wave12.SignSensitive.tao_both_signs
#print axioms Collatz.Wave12.SignSensitive.no_sign_sensitive_tao_gap
#print axioms Collatz.Wave12.SignSensitive.four_property_route_sealed
#print axioms Collatz.Wave12.SignSensitive.minus_four_of_four
#print axioms Collatz.Wave12.SignSensitive.tao_negative_half_line
#print axioms Collatz.Wave12.SignSensitive.minusBasin_backwardClosed
#print axioms Collatz.Wave12.SignSensitive.minusBasin_forward
#print axioms Collatz.Wave12.SignSensitive.refl_count_rules
#print axioms Collatz.Wave12.SignSensitive.minus_class_domination
#print axioms Collatz.Wave12.SignSensitive.minus_basin_count_le_nonmultiples
#print axioms Collatz.Wave12.SignSensitive.minus_basin_class_growth
#print axioms Collatz.Wave12.SignSensitive.minusBasin_disjoint
#print axioms Collatz.Wave12.SignSensitive.minus_five_and_seventeen_class_growth
#print axioms Collatz.Wave12.SignSensitive.badSet_step
#print axioms Collatz.Wave12.SignSensitive.thin_class_iff_conjecture
#print axioms Collatz.Wave12.SignSensitive.minusBasin_subset_bad
#print axioms Collatz.Wave12.SignSensitive.minus_no_thin_class
#print axioms Collatz.Wave12.SignSensitive.thin_class_route_needs_sign
