import Collatz.Wave8.CycleForcingTriplePulse

/-! Absolute reverse locks, high-minimum carry tests and periodic pulse schedules. -/

namespace Collatz.Wave9E

/-! Absolute reverse locks and finite integral orbits. -/

namespace Lock

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E Collatz.Wave6E Collatz.Wave7E
open Collatz.Wave8E.Rays

private theorem trace_unique {w : List Bool} {x y z : ℕ}
    (h : ghostTrace 1 w x y) (g : ghostTrace 1 w x z) : y = z := by
  induction w generalizing x with
  | nil => exact h.symm.trans g
  | cons b w ih => exact ih h.2 g.2

/-- Each parity-compatible predecessor and its endpoint share a unique lattice
parameter. The least nonnegative predecessor supplies its origin. -/
theorem trace_lattice (w : List Bool) (z₀ r₀ : ℕ)
    (small : z₀ < 2^w.length)
    (base : 2^w.length*r₀ = ghostMul w*z₀ + ghostSum w) (z r : ℕ) :
    ghostTrace 1 w z r ↔ ∃! n : ℕ,
      z = z₀ + 2^w.length*n ∧ r = r₀ + ghostMul w*n := by
  have translated (n : ℕ) :
      ghostTrace 1 w (z₀ + 2^w.length*n) (r₀ + ghostMul w*n) := by
    apply ghostTrace_of_equation _ 1 _ _ (by decide)
    rw [Nat.mul_add, base]
    ring
  constructor
  · intro h
    have residue := (realizes_prefix_iff w z).mp ⟨r, h⟩
    have h₀ : ghostTrace 1 w z₀ r₀ := by simpa using translated 0
    have residue₀ := (realizes_prefix_iff w z₀).mp ⟨r₀, h₀⟩
    rw [Nat.mod_eq_of_lt small] at residue₀
    rw [← residue₀] at residue
    let n := z / 2^w.length
    have hz : z = z₀ + 2^w.length*n := by
      rw [← residue]
      exact (Nat.mod_add_div z _).symm
    refine ⟨n, ⟨hz, trace_unique h (hz ▸ translated n)⟩, ?_⟩
    intro m hm
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^w.length)
      (Nat.add_left_cancel (hm.1.symm.trans hz))
  · rintro ⟨n, ⟨rfl,rfl⟩, _⟩
    exact translated n

private def seamWord (h : ℕ) := fromGaps ((List.range h).map (fun j => mechanicalGap (j+1)))

set_option maxRecDepth 12000 in
/-- Mechanical absolute odd rank 64 costs 102 actual steps. Keeping all ten
additional absolute ranks gives the second lattice of step sizes 2^118,3^74. -/
theorem absolute_rank_lattices (z r : ℕ) :
    (seamWord 64).length = 102 ∧ (seamWord 64).count true = 64 ∧
    (seamWord 74).length = 118 ∧ (seamWord 74).count true = 74 ∧
    (ghostTrace 1 (seamWord 64) z r ↔ ∃! n : ℕ,
      z = 4103251596383790225516620909049 + 2^102*n ∧
      r = 2778618298795384501450487936323 + 3^64*n) ∧
    (ghostTrace 1 (seamWord 74) z r ↔ ∃! n : ℕ,
      z = 16335989121552897997729537833007929 + 2^118*n ∧
      r = 9967329064787666614978528545029785 + 3^74*n) := by
  have lift64 := trace_lattice (seamWord 64) 4103251596383790225516620909049
    2778618298795384501450487936323 (by decide +kernel) (by decide +kernel) z r
  have lift74 := trace_lattice (seamWord 74) 16335989121552897997729537833007929
    9967329064787666614978528545029785 (by decide +kernel) (by decide +kernel) z r
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    lift64, lift74⟩

private abbrev record : ℕ :=
  2753950267308602928261794759901037823977165357089333870039111603210139327697544093739732411574814507007
private abbrev predecessor : ℕ :=
  4513596502696524567735208294848314368001238867476219408417308084002631120355548996501312210192490265401
private abbrev forwardMask : ℕ :=
  0xc06d272d9962b6447ec320bdb8eaefde6ca2b8e4cf641cd87d4772255a0b18969421ad426446b6b64c8fa0afb62f633bb07121acc3deb494a768adb79650a6ea276a8c23489b82b28e410fd9a443231a869e8f53fd5d22b23758cf99e110604440ddc1347b9e6ca7ff40122621677ef926b01746fc25230865e85ba41b501269a4a6aee8d538209e83f2de093c39870ffcc732ec39474b7b02b856249321a13ee976be6994da338e8780bf99a6e39e37820ae59a8b9154a447aed729089bad04baad4794968fdcc1a5a405920a03a7758e973bc9bf7de2edafb9c83f688b383eedff56adffffffffffffffffffffffffffffffffffffffffffffffffffffffff

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- The record has an integral 74-rank mechanical past, a specified 2048-bit
future, and a first strict floor crossing at shortcut step 2075. -/
theorem locked_record_replay :
    ghostTrace 1 (seamWord 74) predecessor record ∧ minPrefix 118 predecessor = record ∧
    orbitWord 1 2048 record = maskWord 2048 forwardMask ∧
    (orbitWord 1 2048 record).count true = 1126 ∧
    (ghostStep 1)^[2048] record = 147590290552244219435969 ∧
    minPrefix 2048 record = 65595684689886319749319 ∧
    (∀ i < 2075, 2^71 < (ghostStep 1)^[i] record) ∧
    (ghostStep 1)^[2075] record = 1753170749575835918366 ∧
    1753170749575835918366 < 2^71 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, by decide +kernel, by decide⟩
  · apply ghostTrace_of_equation _ 1 _ _ (by decide)
    decide +kernel
  · intro i hi
    have h : 2^71+1 ≤ minPrefix 2074 record := by decide +kernel
    exact (minPrefix_iff _ _ _).mp h i (by omega)

/-- Least seam representative satisfying the mechanical ternary restriction
and an initial run of h odd steps, as used by the five-prime search. -/
private def joinedStart (h : ℕ) : ℕ :=
  let m := 3^74
  ((9967329064787666614978528545029785 + 1) *
    Nat.powMod ((m+1)/2) h m % m) * 2^h - 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- The first crossings of every enlarged-signature representative and both
longest-lived original-cap admissions. Here n counts the safe steps. -/
theorem search_first_crossings :
    ∀ row ∈ ([(joinedStart 64,683,1552454548835905355531),
      (joinedStart 96,1156,1336221821893937020447), (joinedStart 128,1195,1242381130096016752235),
      (joinedStart 160,1622,2157595004091357480079), (joinedStart 192,1821,2137453613086404013085),
      (joinedStart 224,2074,1753170749575835918366),
      (238195975646065900766710441,251,1353072946922686233010),
      (385262999319743292392407315,251,2188487611580887116455)] : List (ℕ × ℕ × ℕ)),
    (∀ i ≤ row.2.1, 2^71 < (ghostStep 1)^[i] row.1) ∧
    (ghostStep 1)^[row.2.1+1] row.1 = row.2.2 ∧ row.2.2 < 2^71 := by
  have cert {r n y : ℕ} (low : 2^71+1 ≤ minPrefix n r)
      (last : (ghostStep 1)^[n+1] r = y) (cut : y < 2^71) :
      (∀ i ≤ n, 2^71 < (ghostStep 1)^[i] r) ∧ (ghostStep 1)^[n+1] r = y ∧ y < 2^71 :=
    ⟨(minPrefix_iff _ _ _).mp low, last, cut⟩
  intro row h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact cert (by decide +kernel) (by decide +kernel) (by decide)

end Lock

/-! High-minimum bounds and asymmetric carries. -/

namespace Carry

set_option exponentiation.threshold 5000
set_option maxRecDepth 10000

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E

/-- Farey neighbors of determinant one. No contracting slope with width below
4701 lies strictly between these two fractions. -/
theorem width_slope {s k : ℕ} (width : s < 4701) (contract : 3^k < 2^s) :
    3647*k ≤ 2301*s := by
  have loglo : (2:ℕ)^1054 < 3^665 := by decide +kernel
  have h : (2:ℕ)^(1054*k) < 2^(665*s) := by
    calc
      2^(1054*k) ≤ (3^665)^k := by rw [pow_mul]; exact Nat.pow_le_pow_left loglo.le k
      _ = (3^k)^665 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (2^s)^665 := Nat.pow_lt_pow_left contract (by decide)
      _ = 2^(665*s) := by rw [← pow_mul, Nat.mul_comm]
  have left : 1054*k < 665*s := by
    by_contra! hh
    exact h.not_ge (Nat.pow_le_pow_right (by decide) hh)
  omega

/-- Irrespective of the number or order of the blocks, any complete positive
orbit with the indicated average weight and width satisfies this global
minimum cap. The explicit constants use the first excluded integer ratio. -/
theorem width_minimum_cap {s k d m R : ℕ} (width : s < 4701)
    (contract : 3^k < 2^s) (hk : 0 < k) (hm : 0 < m) (hR : R ≠ 0)
    (lower : ∀ i < s*R, m ≤ (ghostStep d)^[i] m)
    (closed : (ghostStep d)^[s*R] m = m)
    (weight : (orbitWord d (s*R) m).count true = k*R) : m < 860564*d := by
  have slope := width_slope width contract
  have bound := Collatz.Wave8E.Carries.minimum_bound d m s k R hm hR lower closed weight
  have cross : (2^3647*m^2301)^k ≤ ((3*m+d)^2301)^k := by
    calc
      (2^3647*m^2301)^k = 2^(3647*k)*m^(2301*k) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2^(2301*s)*m^(2301*k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) slope)
      _ = (2^s*m^k)^2301 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s, Nat.mul_comm k]
      _ ≤ ((3*m+d)^k)^2301 := Nat.pow_le_pow_left bound _
      _ = ((3*m+d)^2301)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2301]
  have fixedSlope := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk.ne').mp cross
  have upper : (3*860564+1 : ℕ)^2301 < 2^3647*860564^2301 := by decide +kernel
  by_contra! high
  have factor : (3*m+d)*860564 ≤ (3*860564+1)*m := by omega
  have factors := Nat.pow_le_pow_left factor 2301
  simp only [mul_pow] at factors
  have bad := calc
    (2^3647*m^2301)*860564^2301 ≤ (3*m+d)^2301*860564^2301 :=
      Nat.mul_le_mul_right _ fixedSlope
    _ ≤ (3*860564+1)^2301*m^2301 := factors
    _ < (2^3647*860564^2301)*m^2301 := Nat.mul_lt_mul_of_pos_right upper (Nat.pow_pos hm)
    _ = (2^3647*m^2301)*860564^2301 := mul_right_comm _ _ _
  exact (lt_irrefl _ bad)

private def drops (d m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x => let y := ghostStep d x; decide (y < m) || drops d m t y

private theorem drops_sound {d m t x : ℕ} (ok : drops d m t x = true) :
    ∃ j, 0 < j ∧ j ≤ t ∧ (ghostStep d)^[j] x < m := by
  induction t generalizing x with
  | zero => cases ok
  | succ t ih =>
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with first | rest
    · exact ⟨1, by omega, by omega, first⟩
    · obtain ⟨j,hj,hb,hl⟩ := ih rest
      exact ⟨j+1, by omega, by omega, hl⟩

private def allUp (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && allUp f n

private theorem allUp_sound {f : ℕ → Bool} {i n : ℕ} (ok : allUp f n = true)
    (le : i ≤ n) : f i = true := by
  induction n with
  | zero => simpa [allUp, show i = 0 by omega] using ok
  | succ n ih =>
    simp only [allUp, Bool.and_eq_true] at ok
    rcases lt_or_eq_of_le le with h | rfl
    · exact ih ok.2 (by omega)
    · exact ok.1

private def row107 (a b : ℕ) : Bool :=
  let m := 250001+64*a+b
  decide (250355 < m) || drops 107 m 73 m

private theorem row107_table :
    allUp (fun a => allUp (row107 a) 63) 5 = true := by decide +kernel

private theorem descents_107 {m : ℕ} (lo : 250001 ≤ m) (hi : m ≤ 250355) :
    ∃ j, 0 < j ∧ j ≤ 73 ∧ (ghostStep 107)^[j] m < m := by
  let a := (m-250001)/64
  let b := (m-250001)%64
  have ha : a ≤ 5 := by dsimp [a]; omega
  have hb : b ≤ 63 := by dsimp [b]; omega
  have hm : 250001 + 64*a+b = m := by dsimp [a,b]; omega
  have row := allUp_sound (f:=fun t => allUp (row107 t) 63) (i:=a) (n:=5) row107_table ha
  have h := allUp_sound (f:=row107 a) (i:=b) (n:=63) row hb
  simp only [row107, hm, Bool.or_eq_true, decide_eq_true_eq] at h
  exact drops_sound (h.resolve_left (by omega))

/-- For a signature admitted by both arities at the threshold, a strictly
smaller state occurs for every proposed periodic minimum. -/
theorem narrow_row_exclusion (m R : ℕ) (hm : 250001 ≤ m) (hR : 0 < R)
    (lower : ∀ i < 1368*R, m ≤ (ghostStep 107)^[i] m)
    (weight : (orbitWord 107 (1368*R) m).count true = 863*R) :
    (ghostStep 107)^[1368*R] m ≠ m := by
  intro closed
  have bound := Collatz.Wave8E.Carries.minimum_bound 107 m 1368 863 R
    (by omega) hR.ne' lower closed weight
  have maxm : m ≤ 250355 := by
    by_contra! high
    have edge : (3*m+107)*250356 ≤ (3*250356+107)*m := by omega
    have fac := Nat.pow_le_pow_left edge 863
    simp only [mul_pow] at fac
    have last : (3*250356+107:ℕ)^863 < 2^1368*250356^863 := by decide +kernel
    have bad := calc
      (2^1368*m^863)*250356^863 ≤ (3*m+107)^863*250356^863 := Nat.mul_le_mul_right _ bound
      _ ≤ (3*250356+107)^863*m^863 := fac
      _ < (2^1368*250356^863)*m^863 := Nat.mul_lt_mul_of_pos_right last (Nat.pow_pos (by omega))
      _ = (2^1368*m^863)*250356^863 := mul_right_comm _ _ _
    exact (lt_irrefl _ bad)
  obtain ⟨j, _, hj, drop⟩ := descents_107 hm maxm
  exact drop.not_ge (lower j (by omega))


/-- At the threshold this row clears even the one-block determinant and the
minimum inequality. It also certifies the exact last possible minimum. -/
theorem narrow_row_admission :
    (107 : ℕ) ∣ 2^1368-3^863 ∧ (3:ℕ)^863 < 2^1368 ∧
    2^1368 * (250001:ℕ)^863 ≤ (3*250001+107)^863 ∧
    2^1368 * (250355:ℕ)^863 ≤ (3*250355+107)^863 ∧
    (3*250356+107:ℕ)^863 < 2^1368*250356^863 := by decide +kernel

/-- Two distinct superblock digits and a nonzero boundary carry in an
attainable orbit of the asymmetric weights 2,3,4. -/
theorem three_weight_control :
    let d : ℕ := 2077469
    let x : ℕ := 1701088
    let starts : List ℕ := [1701088,2716444,2585548,5856026,638975,508079]
    let A : ℤ := 2^21
    let B : ℤ := 3^9
    let C₀ : ℤ := 5895392
    let C₁ : ℤ := 1661722
    Nat.Coprime x d ∧ A-B = d ∧ C₀-A*2 = x ∧ C₁+B*2 = x ∧
    (ghostSum (orbitWord d 21 x) : ℤ) = C₀ ∧
    (ghostSum (orbitWord d 21 5856026) : ℤ) = C₁ ∧
    starts.map (fun y => (orbitWord d 7 y).count true) = [2,3,4,2,3,4] ∧
    starts.map (fun y => (ghostStep d)^[7] y) = [2716444,2585548,5856026,638975,508079,x] ∧
    (ghostStep d)^[42] x = x ∧
    (∀ i : Fin 42, i.val = 0 ∨ (ghostStep d)^[i.val] x ≠ x) := by decide +kernel

end Carry

/-! Size of an attainable signed amplitude at a single firing phase. -/

namespace SinglePhase

/-- The increase in a chronological digit caused by delaying odd rank a one slot. -/
def unitWeight (s k a : ℕ) : ℕ := 2^(a*s/k) * 3^(k-1-a)

private theorem unit_le {s k a : ℕ} (ha : a < k) (base : 3^k ≤ 2^s) :
    unitWeight s k a ≤ 2^s := by
  have hk : k ≠ 0 := by omega
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk).mp
  calc
    (unitWeight s k a)^k = 2^((a*s/k)*k)*(3^k)^(k-1-a) := by
      simp only [unitWeight, mul_pow, ← pow_mul, Nat.mul_comm (k-1-a) k]
    _ ≤ 2^(a*s)*(2^s)^(k-1-a) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))
        (Nat.pow_le_pow_left base _)
    _ = (2^s)^(a+(k-1-a)) := by rw [pow_add, ← pow_mul 2 s a, Nat.mul_comm s a]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

def amplitude (s k : ℕ) (sign : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, sign i * unitWeight s k i

/-- All simultaneous signed unit delays at a single phase cost at most k times
the block scale in absolute value, even before removing powers of 2 and 3. -/
theorem amplitude_bound (s k : ℕ) (sign : ℕ → ℤ) (base : 3^k ≤ 2^s)
    (unit : ∀ i < k, |sign i| ≤ 1) :
    |amplitude s k sign| ≤ (k : ℤ) * (2^s : ℕ) := by
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, ((2^s : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have hu := unit i (Finset.mem_range.mp hi)
      have hw := unit_le (Finset.mem_range.mp hi) base
      calc
        _ ≤ 1 * (unitWeight s k i : ℤ) :=
          mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _)
        _ ≤ _ := by exact_mod_cast (by simpa using hw : 1 * unitWeight s k i ≤ 2^s)
    _ = _ := by simp

/-- For a nonzero one-phase amplitude, the complete prime-clock geometric
factor cannot divide it. The result even holds at composite clock lengths. -/
theorem core_not_dvd (s k n : ℕ) (sign : ℕ → ℤ) (base : 3^k < 2^s)
    (unit : ∀ i < k, |sign i| ≤ 1) (active : amplitude s k sign ≠ 0)
    (small : k < 2^s) (clock : 2 ≤ n) :
    ¬ (((2^s)^(n+1)-(3^k)^(n+1))/((2:ℕ)^s-3^k) : ℕ) ∣
      (amplitude s k sign).natAbs := by
  let A := (2:ℕ)^s
  let B := (3:ℕ)^k
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : A^n ≤ (A^(n+1)-B^(n+1))/(A-B) := by
    rw [← geom_sum₂_mul_of_ge (show B ≤ A from base.le),
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt base)]
    have term := Finset.single_le_sum (f := fun i => A^i*B^(n+1-1-i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] using term
  have habs : (amplitude s k sign).natAbs ≤ k*A := by
    have b := amplitude_bound s k sign base.le unit
    rw [← Int.natCast_natAbs] at b
    exact_mod_cast b
  have size : k*A < A^n := calc
    k*A < A*A := Nat.mul_lt_mul_of_pos_right small hA
    _ = A^2 := (sq A).symm
    _ ≤ A^n := Nat.pow_le_pow_right hA clock
  intro h
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr active) h))
    (lt_of_le_of_lt habs (size.trans_le hl))

end SinglePhase

/-! The extended prime clocks and their primitive rational orbit. -/

namespace Pulses

open Collatz.Wave5E Collatz.Wave6E

abbrev s : ℕ := 18340740190704
abbrev k : ℕ := 11571718688839
abbrev laps : ℕ := 315*1009*1013*1019

/-- A marker rank is delayed on the firing block, or on its complement.
The latter implements a negative pulse relative to a constantly delayed rank. -/
def clock (a : ℕ) : ℕ :=
  if a ∈ [13,47,54,10,30,63] then 1009 else
  if a ∈ [3,292] then 1013 else if a ∈ [5,916] then 1019 else
  if a = 8 then 315 else 1

private def reversedRank (a : ℕ) := decide (a ∈ [10,30,63,292,916])

private def bump (a j : ℕ) : Fin 10 :=
  if clock a ≠ 1 ∧ decide (j % clock a = 0) != reversedRank a then 1 else 0

def shift (i : ℕ) := bump (i%k) (i/k)
def position (i : ℕ) := i*s/k + (shift i).val

private theorem lap_add (i c : ℕ) : (i+c*k)*s/k = i*s/k+c*s := by
  rw [Nat.add_mul, mul_right_comm c k s, Nat.add_mul_div_right _ _ (by decide : 0 < k)]

private theorem local_shift (j a : ℕ) (ha : a < k) : shift (j*k+a) = bump a j := by
  rw [shift, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem rank_order (i : ℕ) : position i < position (i+1) := by
  have inc : i*s/k < (i+1)*s/k := by dsimp [s,k]; omega
  by_cases hm : clock (i%k) = 1
  · have z : (shift i).val = 0 := by simp [shift, bump, hm]
    unfold position
    omega
  · have allowed : i%k = 13 ∨ i%k = 47 ∨ i%k = 54 ∨ i%k = 10 ∨ i%k = 30 ∨
        i%k = 63 ∨ i%k = 3 ∨ i%k = 292 ∨ i%k = 5 ∨ i%k = 916 ∨ i%k = 8 := by
      unfold clock at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      split_ifs at hm <;> tauto
    have skip : i*s/k+1 < (i+1)*s/k := by dsimp [s,k] at *; omega
    have bound : (shift i).val ≤ 1 := by unfold shift bump; split <;> decide
    unfold position
    omega

private theorem clock_dvd (a : ℕ) : clock a ∣ laps := by
  unfold clock
  split_ifs <;> decide

/-- Even a repetition starting inside a block must induce a whole-block period.
Each of the four periods is recoverable at its particular odd rank. -/
theorem primitive_positions :
    (∀ i, position (i+laps*k) = position i+laps*s) ∧
    ∀ e t n : ℕ, 0 < e → e*t=laps*s → e*n=laps*k →
      (∀ i, position (i+n) = position i+t) → e=1 := by
  constructor
  · intro i
    have sh : shift (i+laps*k) = shift i := by
      simp only [shift, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0 < k)]
      simp [bump, Nat.add_mod, Nat.mod_eq_zero_of_dvd (clock_dvd (i%k))]
    rw [position, position, lap_add, sh]
    omega
  · intro e t n he ht hn rep
    have de : e ∣ Nat.gcd (laps*s) (laps*k) := Nat.dvd_gcd ⟨t, ht.symm⟩ ⟨n, hn.symm⟩
    rw [show Nat.gcd (laps*s) (laps*k) = laps by decide] at de
    obtain ⟨c, hc⟩ := de
    have et : t = c*s := Nat.eq_of_mul_eq_mul_left he (by rw [ht,hc,Nat.mul_assoc])
    have en : n = c*k := Nat.eq_of_mul_eq_mul_left he (by rw [hn,hc,Nat.mul_assoc])
    have fixed (a : ℕ) (ha : a < k) (h : clock a ≠ 1) (rev : reversedRank a = false) : clock a ∣ c := by
      have eqn := rep a
      rw [position, position, en, et, lap_add, Nat.add_comm a (c*k), local_shift c a ha] at eqn
      have orig : shift a = bump a 0 := by simpa using local_shift 0 a ha
      rw [orig] at eqn
      by_contra no
      simp [bump, h, rev, Nat.mod_eq_zero_of_dvd, Nat.dvd_iff_mod_eq_zero.not.mp no] at eqn
    have per : laps ∣ c := by
      exact (show Nat.lcm (Nat.lcm (Nat.lcm 1009 1013) 1019) 315 = laps by decide) ▸
        Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (fixed 13 (by decide) (by decide) (by decide))
          (fixed 3 (by decide) (by decide) (by decide))) (fixed 5 (by decide) (by decide) (by decide)))
          (fixed 8 (by decide) (by decide) (by decide))
    have pos : 0 < c := by by_contra! hz; simp_all
    have le := Nat.le_of_dvd pos per
    exact le_antisymm (Nat.le_of_mul_le_mul_right (c := c)
      (by simpa only [one_mul, ← hc] using le : e*c ≤ 1*c) pos) he

private theorem floor_aux {s₀ k₀ F b : ℕ} (hk : 0 < k₀) (hb : 3^k₀ ≤ 2^s₀)
    (gap : (2^s₀-3^k₀)*b ≤ 3^k₀) (budget : F*3072 ≤ k₀*b)
    (sh : ℕ → Fin 10) (o r e : ℕ) :
    F*((2^s₀)^r-(3^k₀)^r) ≤ 2^e * Compression.rotatedNumerator s₀ k₀ sh o r := by
  apply Compression.rotated_floor hk hb
  calc
    _ ≤ (k₀*b)*(2^s₀-3^k₀) := Nat.mul_le_mul_right _ budget
    _ = k₀*((2^s₀-3^k₀)*b) := by ac_rfl
    _ ≤ k₀*3^k₀ := Nat.mul_le_mul_left _ gap

/-- A whole extra unit certifies a strict floor at every rational phase. -/
theorem all_phase_floor (o e : ℕ) :
    (2^77+1)*(((2:ℕ)^18340740190704)^laps-(3^11571718688839)^laps) ≤
      2^e * Compression.rotatedNumerator 18340740190704 11571718688839 shift o laps :=
  floor_aux (s₀:=18340740190704) (k₀:=11571718688839) (F:=2^77+1) (b:=2^46)
    (by decide) Slope.target_gap.1.le Slope.target_gap.2.le (by decide +kernel) shift o laps e

private def component (s₀ k₀ a j : ℕ) : ℤ :=
  (3:ℤ)^(k₀-1-a)*2^(a*s₀/k₀+(bump a j).val)

private def clearingProduct (A B : ℤ) :=
  (A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019)

private theorem clock_factor (A B : ℤ) (a : ℕ) : A^(clock a)-B^(clock a) ∣ clearingProduct A B := by
  unfold clock clearingProduct
  split_ifs
  · exact ⟨(A^315-B^315)*(A^1013-B^1013)*(A^1019-B^1019), by ring⟩
  · exact ⟨(A^315-B^315)*(A^1009-B^1009)*(A^1019-B^1019), by ring⟩
  · exact dvd_mul_left ..
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · simp only [pow_one]
    apply dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left _ _) _) _
    exact sub_dvd_pow_sub_pow A B 315

private theorem total_over_ranks (A B : ℤ) (f : ℕ → ℕ → ℤ) (k₀ n : ℕ) :
    blockTotal A B (fun j => ∑ a ∈ Finset.range k₀, f a j) n =
      ∑ a ∈ Finset.range k₀, blockTotal A B (f a) n := by
  induction n with
  | zero => simp [blockTotal]
  | succ n ih =>
    simp only [blockTotal, ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem clears (A B : ℤ) (s₀ k₀ : ℕ) :
    A^laps-B^laps ∣ clearingProduct A B *
      blockTotal A B (fun j => ∑ a ∈ Finset.range k₀, component s₀ k₀ a j) laps := by
  rw [total_over_ranks, Finset.mul_sum]
  apply Finset.dvd_sum
  intro a _
  exact periodic_component_clears A B (component s₀ k₀ a) (clock a) laps
    (by intro i; simp [component, bump]) (clock_dvd a) _ (clock_factor A B a)

private theorem weighted (A B : ℤ) (f : ℕ → ℤ) (r : ℕ) :
    blockTotal A B f r = ∑ j ∈ Finset.range r, B^(r-1-j)*(A^j*f j) := by
  induction r with
  | zero => simp [blockTotal]
  | succ r ih =>
    rw [blockTotal, ih, Finset.mul_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have jlt := Finset.mem_range.mp hj
    rw [show r-j = (r-1-j)+1 by omega, pow_succ]
    ring

private theorem regroup (s₀ k₀ r : ℕ) (sh : ℕ → Fin 10)
    (pos : ∀ j a, a < k₀ → Compression.rotatedRank s₀ k₀ sh 0 (j*k₀+a) =
      j*s₀+(a*s₀/k₀+(bump a j).val)) :
    blockTotal ((2^s₀:ℕ):ℤ) ((3^k₀:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range k₀, component s₀ k₀ a j) r =
      (Compression.rotatedNumerator s₀ k₀ sh 0 r : ℤ) := by
  rw [weighted, Compression.rotatedNumerator]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [pos j a (Finset.mem_range.mp ha), pow_add, Nat.mul_comm j s₀, pow_mul]
  unfold component
  ring

private theorem actual_regroup (r : ℕ) :
    blockTotal ((2^18340740190704:ℕ):ℤ) ((3^11571718688839:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range 11571718688839, component 18340740190704 11571718688839 a j) r =
      (Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 r : ℤ) := by
  apply regroup
  intro j a ha
  have hz : (shift 0).val = 0 := by decide
  rw [Compression.rotatedRank, Nat.zero_add, Nat.zero_mul, Nat.zero_div, hz, Nat.sub_zero,
    local_shift j a ha, Nat.add_comm (j*k) a, lap_add]
  dsimp only [s,k]
  omega

private theorem power_compare (A d D a b m n : ℕ) (ha : 1 < A)
    (hu : d ≤ A^a) (hl : A^b ≤ D) (ex : a*m < b*n) : d^m < D^n := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hu _)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hl _)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_lt_pow_right ha ex

private theorem reduced_bound (A B N : ℕ) (ha : 1 < A) (hab : B < A)
    (cert : A^laps-B^laps ∣ ((A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019))*N) :
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^1000000000 < D^11 := by
  let D := A^laps-B^laps
  let L := (A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019)
  have hD : 0 < D := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by decide))
  have hp {n : ℕ} (hn : n ≠ 0) : 0 < A^n-B^n := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab hn)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hp (by decide)) (hp (by decide)))
    (hp (by decide))) (hp (by decide))
  have hd : D/D.gcd N ∣ L := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left _ hD), Nat.mul_comm]
    exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr cert
  refine ⟨hd, ?_⟩
  have upper : D/D.gcd N ≤ A^3356 := calc
    _ ≤ L := Nat.le_of_dvd hL hd
    _ ≤ A^315*A^1009*A^1013*A^1019 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
        (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have raw : A^(laps-1) ≤ D := by
    change A^(laps-1) ≤ A^((laps-1)+1)-B^((laps-1)+1)
    rw [pow_succ, pow_succ]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ A^(laps-1)+A^(laps-1)*B :=
        Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.pow_le_pow_left hab.le _)) _
      _ = A^(laps-1)*(B+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hab
  dsimp only [D] at upper raw
  exact power_compare A ((A^laps-B^laps)/(A^laps-B^laps).gcd N) (A^laps-B^laps)
    3356 (laps-1) 1000000000 11 ha upper raw (by decide)

private theorem nat_clears (A B N : ℕ) (hab : B < A)
    (h : (A:ℤ)^laps-(B:ℤ)^laps ∣ clearingProduct A B * (N:ℤ)) :
    A^laps-B^laps ∣ ((A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019))*N := by
  have castDiff (n : ℕ) : ((A^n-B^n:ℕ):ℤ) = (A:ℤ)^n-(B:ℤ)^n := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hab.le n), Nat.cast_pow, Nat.cast_pow]
  rw [← Int.natCast_dvd_natCast]
  simp only [Nat.cast_mul, castDiff]
  exact h

private theorem transfer_bound (S K N : ℕ) (hS : S ≠ 0) (gap : 3^K < (2:ℕ)^S)
    (eqn : blockTotal ((2^S:ℕ):ℤ) ((3^K:ℕ):ℤ)
      (fun j => ∑ a ∈ Finset.range K, component S K a j) laps = (N:ℤ)) :
    let A := (2:ℕ)^S
    let B := (3:ℕ)^K
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^1000000000 < D^11 := by
  apply reduced_bound (2^S) (3^K) N (Nat.one_lt_pow hS (by decide)) gap
  have h := clears ((2^S:ℕ):ℤ) ((3^K:ℕ):ℤ) S K
  rw [eqn] at h
  exact nat_clears _ _ _ gap h

/-- Reduced denominator of the actual primitive parity schedule. This power
comparison beats 99.9999989 percent logarithmic cancellation. -/
theorem signed_denominator_witness :
    let A := (2:ℕ)^18340740190704
    let B := (3:ℕ)^11571718688839
    let N := Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps
    let D := A^laps-B^laps
    let d := D / D.gcd N
    d ∣ (A^315-B^315)*(A^1009-B^1009)*(A^1013-B^1013)*(A^1019-B^1019) ∧
      d^1000000000 < D^11 :=
  transfer_bound 18340740190704 11571718688839
    (Compression.rotatedNumerator 18340740190704 11571718688839 shift 0 laps) (by decide) Slope.target_gap.1 (actual_regroup laps)

/-- The amplitude added by delaying local odd rank a by one shortcut. -/
def amplitude (q a : ℕ) : ZMod q := (3 : ZMod q)^(k-1-a)*(2 : ZMod q)^(a*s/k)

def hit (q t : ℕ) (on off : List ℕ) : Prop :=
  (2 : ZMod q)^(s*t) = 3^(k*t) ∧ (2 : ZMod q)^s ≠ 3^k ∧
    (on.map (amplitude q)).sum = (off.map (amplitude q)).sum

private def cut (q b n : ℕ) : ZMod q := Nat.powMod b n q
private theorem cut_eq (q b n : ℕ) : cut q b n = (b : ZMod q)^n := by
  simp [cut, Nat.powMod_def, ZMod.natCast_mod]

private theorem hit_of_cut (q t : ℕ) (on off : List ℕ)
    (eqn : cut q 2 (s*t) = cut q 3 (k*t) ∧ cut q 2 s ≠ cut q 3 k ∧
      (on.map (fun a => cut q 3 (k-1-a)*cut q 2 (a*s/k))).sum =
      (off.map (fun a => cut q 3 (k-1-a)*cut q 2 (a*s/k))).sum) : hit q t on off := by
  unfold hit
  change _ ∧ _ ∧ (on.map (fun a => _)).sum = (off.map (fun a => _)).sum
  simpa only [cut_eq, Nat.cast_ofNat, amplitude] using eqn

/-- Signed collisions at actual primitive-order factors of each prime clock. -/
theorem specialized_signed_hits :
    hit 22993093 1009 [13,47,54] [10,30,63] ∧ hit 2027 1013 [3] [292] ∧
      hit 2039 1019 [5] [916] := by
  refine ⟨hit_of_cut _ _ _ _ ?_, hit_of_cut _ _ _ _ ?_, hit_of_cut _ _ _ _ ?_⟩ <;> decide +kernel

private abbrev cycleOdds := laps*k
private abbrev cycleSteps := laps*s
def raw (S K r : ℕ) : ℕ := (2^S)^r-(3^K)^r
local notation "rawDenominator" => raw 18340740190704 11571718688839 laps
local notation "phase" => (fun o => Compression.rotatedNumerator 18340740190704 11571718688839 shift o laps)

private def flat (p : ℕ → ℕ) (n o : ℕ) :=
  ∑ a ∈ Finset.range n, 2^(p (o+a)-p o)*3^(n-1-a)

private theorem sum_blocks (f : ℕ → ℕ) (r w : ℕ) :
    ∑ i ∈ Finset.range (r*w), f i =
      ∑ j ∈ Finset.range r, ∑ a ∈ Finset.range w, f (j*w+a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem grouped_flat (o : ℕ) : phase o = flat position cycleOdds o := by
  unfold flat cycleOdds Compression.rotatedNumerator
  rw [sum_blocks _ laps k]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← pow_mul, mul_comm, mul_assoc, ← pow_add]
  congr 2
  have hj' := Finset.mem_range.mp hj
  have ha' := Finset.mem_range.mp ha
  dsimp [k,laps] at *
  omega

private theorem rotate_flat (p : ℕ → ℕ) (K S o : ℕ) (hK : 0 < K)
    (inc : StrictMono p) (per : ∀ i, p (i+K)=p i+S) :
    2^(p (o+1)-p o)*flat p K (o+1) + 3^K = 3*flat p K o + 2^S := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  unfold flat
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun a =>
    2^(p (o+a)-p o)*3^(n+1-1-a))]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have mid : ∀ a < n,
      2^(p (o+1)-p o)*(2^(p (o+1+a)-p (o+1))*3^(n+1-1-a)) =
      3*(2^(p (o+(a+1))-p o)*3^(n+1-1-(a+1))) := by
    intro a ha
    have h₁ := inc.monotone (show o ≤ o+1 by omega)
    have h₂ := inc.monotone (show o+1 ≤ o+1+a by omega)
    rw [← mul_assoc, ← pow_add,
      show p (o+1)-p o+(p (o+1+a)-p (o+1))=p (o+1+a)-p o by omega,
      show o+1+a=o+(a+1) by omega,
      show n+1-1-a=(n+1-1-(a+1))+1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun a ha => mid a (Finset.mem_range.mp ha))]
  have h₁ := inc.monotone (show o ≤ o+1 by omega)
  have h₂ := inc.monotone (show o+1 ≤ o+1+n by omega)
  have h₃ : p (o+1+n) = p o+S := by rw [show o+1+n=o+(n+1) by omega, per]
  simp only [show n.succ-1-n=0 by omega, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.add_zero,
    Nat.sub_zero, one_mul, pow_succ 3 n]
  rw [← pow_add, show p (o+1)-p o+(p (o+1+n)-p (o+1))=S by omega]
  ring

private theorem raw_formula (a b r : ℕ) :
    raw a b r = 2^(r*a)-3^(r*b) := by
  unfold raw
  rw [← pow_mul, ← pow_mul, Nat.mul_comm a, Nat.mul_comm b]

private theorem gap_formula (a b r : ℕ) (h : 3^b ≤ (2:ℕ)^a) : 3^(r*b) ≤ (2:ℕ)^(r*a) := by
  rw [Nat.mul_comm r b, Nat.mul_comm r a, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left h r

private theorem phase_edge (p : ℕ → ℕ) (a b r o : ℕ) (pos : 0 < r*b)
    (inc : StrictMono p) (per : ∀ i, p (i+r*b)=p i+r*a) (gap : 3^b ≤ (2:ℕ)^a) :
    2^(p (o+1)-p o)*flat p (r*b) (o+1) = 3*flat p (r*b) o+raw a b r := by
  have h := rotate_flat p (r*b) (r*a) o pos inc per
  have le := gap_formula a b r gap
  rw [raw_formula]
  omega

private theorem phase_relation (o : ℕ) :
    2^(position (o+1)-position o) * phase (o+1) = 3*phase o+rawDenominator := by
  rw [grouped_flat, grouped_flat]
  exact phase_edge position 18340740190704 11571718688839 laps o (by decide)
    (strictMono_nat_of_lt_succ rank_order) primitive_positions.1 Slope.target_gap.1.le

private theorem phase_periodic (o : ℕ) : phase (o+cycleOdds) = phase o := by
  rw [grouped_flat, grouped_flat]
  unfold flat
  apply Finset.sum_congr rfl
  intro a _
  have per (i : ℕ) : position (i+cycleOdds) = position i+cycleSteps := primitive_positions.1 i
  change 2^(position (o+cycleOdds+a)-position (o+cycleOdds))*_ = _
  rw [show o+cycleOdds+a=o+a+cycleOdds by omega, per, per, Nat.add_sub_add_right]

open Collatz.Wave1.AdversarialBarriers

private theorem odd_diff (a b : ℕ) (ha : a ≠ 0) (h : 3^b ≤ (2:ℕ)^a) :
    (2^a-3^b)%2 = 1 := by
  have he := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 ha)
  have ho : 3^b ≡ 1^b [MOD 2] := (show 3 ≡ 1 [MOD 2] by decide).pow b
  simp only [one_pow] at ho
  change 3^b%2=1 at ho
  omega

private theorem raw_odd_aux (a b r : ℕ) (positive : r*a ≠ 0) (gap : 3^b ≤ (2:ℕ)^a) :
    raw a b r % 2 = 1 := by
  rw [raw_formula]
  exact odd_diff _ _ positive (gap_formula a b r gap)

private theorem raw_odd : rawDenominator%2=1 :=
  raw_odd_aux 18340740190704 11571718688839 laps (by decide) Slope.target_gap.1.le

private theorem odd_of_edge {g x y q : ℕ} (hg : 0 < g) (hq : q%2=1)
    (edge : 2^g*y = 3*x+q) : x%2=1 := by
  have he := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 hg.ne') y)
  omega

private theorem phase_odd (o : ℕ) : phase o % 2 = 1 :=
  odd_of_edge (Nat.sub_pos_of_lt (rank_order o)) raw_odd (phase_relation o)

private theorem halve (q e y t : ℕ) (ht : t ≤ e) :
    (ghostStep q)^[t] (2^e*y) = 2^(e-t)*y := by
  induction t generalizing e with
  | zero => simp
  | succ t ih =>
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    rw [Function.iterate_succ_apply]
    have step : ghostStep q (2^(v+1)*y) = 2^v*y := by
      rw [pow_succ, mul_right_comm, ghostStep]
      simp
    rw [step, ih v (by omega), Nat.succ_sub_succ_eq_sub]

private theorem through_edge {q g x y t : ℕ} (eqn : 2^g*y=3*x+q) (ho : x%2=1)
    (ht : 0 < t) (hg : t ≤ g) : (ghostStep q)^[t] x = 2^(g-t)*y := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show g ≠ 0 by omega)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have step : ghostStep q x = 2^e*y := by
    simp only [ghostStep, show x%2≠0 by omega, ite_false]
    rw [← eqn, pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by decide)]
  rw [Function.iterate_succ_apply, step, halve q e y u (by omega), Nat.succ_sub_succ_eq_sub]

private theorem at_position (a : ℕ) :
    (ghostStep rawDenominator)^[position a] (phase 0) = phase a := by
  induction a with
  | zero => rw [show position 0=0 by decide]; rfl
  | succ a ih =>
    have ha := rank_order a
    let g := position (a+1)-position a
    have eqn := through_edge (phase_relation a) (phase_odd a) (Nat.sub_pos_of_lt ha)
      (le_refl g)
    simp only [Nat.sub_self, pow_zero, one_mul] at eqn
    rw [show position (a+1)=g+position a by dsimp only [g]; omega,
      Function.iterate_add_apply, ih, eqn]

private theorem bracket (t : ℕ) : ∃ a, position a ≤ t ∧ t < position (a+1) := by
  have inc := strictMono_nat_of_lt_succ rank_order
  have large : ∃ i, t < position i := ⟨t+1, lt_of_lt_of_le (Nat.lt_succ_self _) (inc.id_le _)⟩
  let b := Nat.find large
  have higher : t < position b := Nat.find_spec large
  have positive : b ≠ 0 := by
    intro hz
    rw [hz, show position 0=0 by decide] at higher
    omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero positive
  refine ⟨a, ?_, (by simpa only [ha] using higher)⟩
  exact Nat.le_of_not_gt (Nat.find_min large (show a < b by omega))

private theorem interior_even (a t : ℕ) (ht : 0 < t) (hg : t < position (a+1)-position a) :
    ((ghostStep rawDenominator)^[t] (phase a))%2=0 := by
  rw [through_edge (phase_relation a) (phase_odd a) ht hg.le]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
    (dvd_pow_self 2 (Nat.sub_pos_of_lt hg).ne') _)

private theorem next_same (a b : ℕ) (eqn : phase a = phase b) :
    position (a+1)-position a=position (b+1)-position b ∧ phase (a+1)=phase (b+1) := by
  let ga := position (a+1)-position a
  let gb := position (b+1)-position b
  have pa : 0 < ga := Nat.sub_pos_of_lt (rank_order a)
  have pb : 0 < gb := Nat.sub_pos_of_lt (rank_order b)
  have next (i : ℕ) : (ghostStep rawDenominator)^[position (i+1)-position i] (phase i) = phase (i+1) := by
    simpa using through_edge (phase_relation i) (phase_odd i)
      (Nat.sub_pos_of_lt (rank_order i)) (le_refl _)
  have gaps : ga=gb := by
    rcases lt_trichotomy ga gb with h | h | h
    · have ev := interior_even b ga pa h
      have od := phase_odd (a+1)
      rw [← next a, eqn] at od
      change ((ghostStep rawDenominator)^[ga] (phase b))%2=1 at od
      omega
    · exact h
    · have ev := interior_even a gb pb h
      have od := phase_odd (b+1)
      rw [← next b, ← eqn] at od
      change ((ghostStep rawDenominator)^[gb] (phase a))%2=1 at od
      omega
  refine ⟨gaps, ?_⟩
  rw [← next a, ← next b, eqn]
  change (ghostStep rawDenominator)^[ga] (phase b) = (ghostStep rawDenominator)^[gb] (phase b)
  rw [gaps]

private theorem translate_of_return {t : ℕ} (ret : (ghostStep rawDenominator)^[t] (phase 0)=phase 0) :
    ∃ n, ∀ i, position (i+n)=position i+t := by
  obtain ⟨n, lo, hi⟩ := bracket t
  have aligned : t=position n := by
    by_contra ne
    have ev := interior_even n (t-position n) (by omega) (by omega)
    rw [← at_position n, ← Function.iterate_add_apply, Nat.sub_add_cancel lo, ret, phase_odd] at ev
    contradiction
  have eqn : phase n=phase 0 := by rw [← at_position n, ← aligned, ret]
  have propagate (i : ℕ) : phase (i+n)=phase i ∧ position (i+n)=position i+t := by
    induction i with
    | zero => simpa [show position 0=0 by decide] using And.intro eqn aligned.symm
    | succ i ih =>
      obtain ⟨gap, st⟩ := next_same (i+n) i ih.1
      have m := rank_order (i+n)
      have m' := rank_order i
      rw [show i+1+n=i+n+1 by omega]
      exact ⟨st, by omega⟩
  exact ⟨n, fun i => (propagate i).2⟩

private theorem times_shift (n t : ℕ) (rep : ∀ i, position (i+n)=position i+t) (e : ℕ) :
    position (e*n)=e*t := by
  induction e with
  | zero => simp [show position 0=0 by decide]
  | succ e ih => rw [Nat.succ_mul, rep, ih, Nat.succ_mul]

/-- First return under the actual integer shortcut at fixed raw odd denominator.
Scaling this entire trace by the raw denominator gives the rational orbit. -/
theorem orbit_period : Function.minimalPeriod (ghostStep rawDenominator) (phase 0) = laps*s := by
  let T := Function.minimalPeriod (ghostStep rawDenominator) (phase 0)
  have full : position cycleOdds=cycleSteps := by
    simpa [show position 0=0 by decide] using primitive_positions.1 0
  have closed : Function.IsPeriodicPt (ghostStep rawDenominator) cycleSteps (phase 0) := by
    change (ghostStep rawDenominator)^[cycleSteps] (phase 0) = phase 0
    rw [← full, at_position]
    simpa using phase_periodic 0
  obtain ⟨e, he⟩ : T ∣ cycleSteps := closed.minimalPeriod_dvd
  obtain ⟨n, rep⟩ := translate_of_return (t:=T) (Function.iterate_minimalPeriod ..)
  have ep : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact (by decide : cycleSteps ≠ 0) (he.trans (by simp [h0]))
  have ht : e*T=cycleSteps := by rw [Nat.mul_comm, ← he]
  have hn : e*n=cycleOdds := (strictMono_nat_of_lt_succ rank_order).injective
    ((times_shift n T rep e).trans (ht.trans full.symm))
  have one := primitive_positions.2 e T n ep ht hn rep
  simpa only [one, one_mul] using ht

private theorem transfer_height (a b r o e : ℕ) (sh : ℕ → Fin 10)
    (h : (2^77+1)*((2^a)^r-(3^b)^r) ≤ 2^e*Compression.rotatedNumerator a b sh o r) :
    (2^77+1)*raw a b r ≤ 2^e*Compression.rotatedNumerator a b sh o r := h

private theorem phase_height (o e : ℕ) : (2^77+1)*rawDenominator ≤ 2^e*phase o :=
  transfer_height 18340740190704 11571718688839 laps o e shift (all_phase_floor o e)

/-- Every natural time, including the interior even phases of a gap. -/
theorem orbit_floor (t : ℕ) :
    (2^77+1)*rawDenominator ≤ (ghostStep rawDenominator)^[t] (phase 0) := by
  obtain ⟨a,lo,hi⟩ := bracket t
  by_cases eqn : t=position a
  · rw [eqn, at_position]
    simpa only [pow_zero, one_mul] using phase_height a 0
  · have tr := through_edge (phase_relation a) (phase_odd a) (t:=t-position a) (by omega) (by omega)
    rw [← at_position a, ← Function.iterate_add_apply, Nat.sub_add_cancel lo] at tr
    rw [tr]
    exact phase_height (a+1) _

end Pulses

end Collatz.Wave9E

#print axioms Collatz.Wave9E.Lock.trace_lattice
#print axioms Collatz.Wave9E.Lock.absolute_rank_lattices
#print axioms Collatz.Wave9E.Lock.locked_record_replay
#print axioms Collatz.Wave9E.Lock.search_first_crossings

#print axioms Collatz.Wave9E.Carry.width_slope
#print axioms Collatz.Wave9E.Carry.width_minimum_cap
#print axioms Collatz.Wave9E.Carry.narrow_row_exclusion
#print axioms Collatz.Wave9E.Carry.narrow_row_admission
#print axioms Collatz.Wave9E.Carry.three_weight_control

#print axioms Collatz.Wave9E.SinglePhase.amplitude_bound
#print axioms Collatz.Wave9E.SinglePhase.core_not_dvd

#print axioms Collatz.Wave9E.Pulses.orbit_floor
#print axioms Collatz.Wave9E.Pulses.orbit_period
#print axioms Collatz.Wave9E.Pulses.specialized_signed_hits
#print axioms Collatz.Wave9E.Pulses.rank_order
#print axioms Collatz.Wave9E.Pulses.primitive_positions
#print axioms Collatz.Wave9E.Pulses.all_phase_floor
#print axioms Collatz.Wave9E.Pulses.signed_denominator_witness
