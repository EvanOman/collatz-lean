import Collatz.Wave1.AdelicSpectral
import Collatz.Wave1.AdversarialBarriers

/-! Escape, least dyadic lifts, and short-interval moments for the compressed map. -/

/-! ## Least dyadic representatives of infinite words -/

namespace Collatz.Wave2.EscapeObstruction

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave1.AdversarialBarriers (CompatibleResidues naturalLift_iff_bounded)

/-- The unique least nonnegative input with the specified chronological prefix. -/
noncomputable def liftRep (w : Nat → Bool) (m : Nat) : Fin (2^m) :=
  Classical.choose ((ParityBijection m).2 (fun i => w i.val))

noncomputable def minimalLift (w : Nat → Bool) (m : Nat) : Nat := (liftRep w m).val

private theorem lift_spec (w : Nat → Bool) (m : Nat) (i : Fin m) :
    bit i.val (minimalLift w m) = w i.val :=
  congrFun (Classical.choose_spec ((ParityBijection m).2 (fun j => w j.val))) i

private theorem bit_mod_of_lt {i m : Nat} (hi : i < m) (n : Nat) :
    bit i (n % 2^m) = bit i n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  let r := n % 2^(i+1+d)
  let k := n / 2^(i+1+d)
  have H : r + 2^i * (2 * (2^d * k)) = n := by
    calc
      _ = r + 2^(i+1+d) * k := by rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
      _ = n := Nat.mod_add_div _ _
  have h := modular_periodicity i r (2 * (2^d * k))
  rw [H, Nat.mul_left_comm (3^_) 2] at h
  unfold bit
  change decide (trajectory i r % 2 = 1) = _
  rw [h]
  simp

/-- An arbitrary input has the prescribed prefix iff its residue is the least lift. -/
theorem minimalLift_eq_mod_iff (w : Nat → Bool) (m n : Nat) :
    n % 2^m = minimalLift w m ↔ ∀ i, i < m → bit i n = w i := by
  constructor
  · intro h i hi
    rw [← bit_mod_of_lt hi, h]
    exact lift_spec w m ⟨i,hi⟩
  · intro h
    let s : Fin (2^m) := ⟨n % 2^m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    apply congrArg Fin.val (a₁ := s) (a₂ := liftRep w m)
    apply (ParityBijection m).1
    funext i
    exact ((bit_mod_of_lt i.isLt n).trans (h i i.isLt)).trans (lift_spec w m i).symm

theorem minimalLift_compatible (w : Nat → Bool) : CompatibleResidues (minimalLift w) := by
  intro i j hij
  apply (minimalLift_eq_mod_iff ..).2
  exact fun k hk => lift_spec w j ⟨k, Nat.lt_of_lt_of_le hk hij⟩

theorem minimalLift_next (w : Nat → Bool) (m : Nat) :
    minimalLift w (m+1) = minimalLift w m ∨
    minimalLift w (m+1) = minimalLift w m + 2^m := by
  have h := minimalLift_compatible w m (m+1) (by omega)
  have hlt := (liftRep w (m+1)).isLt
  change minimalLift w (m+1) < 2^(m+1) at hlt
  rw [Nat.pow_succ] at hlt
  by_cases hs : minimalLift w (m+1) < 2^m
  · left
    rwa [Nat.mod_eq_of_lt hs] at h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The word-level application of the compatible-residue theorem. -/
theorem natural_word_iff_bounded (w : Nat → Bool) :
    (∃ n, ∀ i, bit i n = w i) ↔ ∃ B, ∀ m, minimalLift w m ≤ B := by
  rw [← naturalLift_iff_bounded _ (minimalLift_compatible w)]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i => (minimalLift_eq_mod_iff ..).2 (fun j _ => hn j)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i => (minimalLift_eq_mod_iff ..).1 (hn (i+1)) i (by omega)⟩

def wordOdds (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => if w m then wordOdds w m + 1 else wordOdds w m

theorem wordOdds_itinerary (n m : Nat) : wordOdds (fun i => bit i n) m = oddCount m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wordOdds, ih, oddCount]
    by_cases he : trajectory m n % 2 = 0
    · simp [bit, he]
    · have ho : trajectory m n % 2 = 1 := by omega
      simp [bit, ho]

end Collatz.Wave2.EscapeObstruction

/-! ## Short-interval tilted moment and explicit total stopping time -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral

/-- Positive interval [1,H]; time is measured in compressed steps. -/
def tiltedMass (m : Nat) : Nat → Nat
  | 0 => 0
  | H+1 => tiltedMass m H + 2^(oddCount m (H+1))

/-- Denominators cleared; enlarging real nonnegative constants to natural ceilings is harmless. -/
def ShortIntervalMoment (C A : Nat) : Prop :=
  ∀ H, 0 < H → ∀ m, 2^m * tiltedMass m H ≤ C * H^A * 3^m

private theorem trajectory_positive {n : Nat} (hn : 0 < n) (m : Nat) :
    0 < trajectory m n := by
  induction m with
  | zero => exact hn
  | succ m ih => simp only [trajectory, T]; split <;> omega

private theorem cube_step {x : Nat} (hx : 7 ≤ x) : (3*x+1)^3 ≤ 32*x^3 := by
  have h := Nat.pow_le_pow_left (show 7*(3*x+1) ≤ 22*x by omega) 3
  rw [Nat.mul_pow, Nat.mul_pow] at h
  have hs := Nat.mul_le_mul_right (x^3) (by decide : 22^3 ≤ 7^3*32)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h (by rw [← Nat.mul_assoc]; exact hs)) (by decide)

/-- Until the small odd set is hit, the cube of every step ratio is controlled by 32 per odd. -/
theorem prehit_cube_bound (m n : Nat)
    (h : ∀ i, i < m → trajectory i n % 2 = 1 → 7 ≤ trajectory i n) :
    8^m * (trajectory m n)^3 ≤ n^3 * 32^(oddCount m n) := by
  induction m with
  | zero => simp [trajectory, oddCount]
  | succ m ih =>
    have hi := ih (fun i hi => h i (by omega))
    let x := trajectory m n
    have hT : 2*T x = if x%2 = 0 then x else 3*x+1 := by unfold T; split <;> omega
    have heq : 8^(m+1)*(trajectory (m+1) n)^3 = 8^m * (2*T x)^3 := by
      rw [Nat.pow_succ, Nat.mul_pow, Nat.mul_assoc]
      rfl
    rw [heq, hT]
    by_cases he : x%2 = 0
    · simpa [oddCount, x, he, show trajectory m n % 2 = 0 from he] using hi
    · have ho : x%2 = 1 := by omega
      have hs := cube_step (h m (by omega) ho)
      calc
        _ = 8^m * (3*x+1)^3 := by simp [he]
        _ ≤ 8^m * (32*x^3) := Nat.mul_le_mul_left _ hs
        _ = (8^m * x^3)*32 := by ac_rfl
        _ ≤ (n^3 * 32^(oddCount m n))*32 := Nat.mul_le_mul_right 32 hi
        _ = _ := by simp [oddCount, show trajectory m n % 2 ≠ 0 from he, Nat.pow_succ, Nat.mul_assoc]

private theorem moment_pointwise {C A n : Nat} (h : ShortIntervalMoment C A) (hn : 0 < n)
    (m : Nat) : 2^m * 2^(oddCount m n) ≤ C*n^A*3^m := by
  have ht : 2^(oddCount m n) ≤ tiltedMass m n := by
    cases n with
    | zero => omega
    | succ n => simp [tiltedMass]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (h n hn m)

private theorem moment_pre_hit {C A n m : Nat} (h : ShortIntervalMoment C A) (hn : 0 < n)
    (havoid : ∀ i, i < m → trajectory i n % 2 = 1 → 7 ≤ trajectory i n) :
    256^m ≤ (n^3 * (C*n^A)^5) * 243^m := by
  have cube := prehit_cube_bound m n havoid
  have hpos := trajectory_positive hn m
  have hbase := Nat.le_trans (Nat.le_mul_of_pos_right (8^m) (Nat.pow_pos hpos)) cube
  have hp := Nat.pow_le_pow_left (moment_pointwise h hn m) 5
  have commute (a b c : Nat) : (a^b)^c = (a^c)^b := by
    rw [← Nat.pow_mul, Nat.mul_comm b c, Nat.pow_mul]
  rw [Nat.mul_pow, Nat.mul_pow, commute 2 m 5, commute 2 (oddCount m n) 5,
    commute 3 m 5] at hp
  change 32^m * 32^(oddCount m n) ≤ (C*n^A)^5 * 243^m at hp
  calc
    256^m = 32^m * 8^m := Nat.mul_pow 32 8 m
    _ ≤ 32^m * (n^3 * 32^(oddCount m n)) := Nat.mul_le_mul_left _ hbase
    _ = n^3 * (32^m * 32^(oddCount m n)) := by ac_rfl
    _ ≤ n^3 * ((C*n^A)^5 * 243^m) := Nat.mul_le_mul_left _ hp
    _ = _ := by ac_rfl

private theorem trajectory_add (i j n : Nat) :
    trajectory (i+j) n = trajectory j (trajectory i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

/-- Explicit uniform logarithmic bound for the total compressed hitting time, conditional on (*). -/
theorem shortInterval_stopping_bound {C A : Nat} (h : ShortIntervalMoment C A)
    (n : Nat) (hn : 0 < n) :
    ∃ j, j ≤ 16*((n^3 * (C*n^A)^5).log2 + 1) + 5 ∧ trajectory j n = 1 := by
  let P := n^3 * (C*n^A)^5
  let k := P.log2 + 1
  let m := 16*k
  have hsmall : ∃ i, i < m ∧ trajectory i n % 2 = 1 ∧ trajectory i n < 7 := by
    apply Classical.byContradiction
    intro hnone
    have hu := moment_pre_hit h hn (m := m) (fun i hi ho => by
      exact Nat.le_of_not_lt (fun hz => hnone ⟨i, hi, ho, hz⟩))
    have hl : 2^k * 243^m ≤ 256^m := by
      have hh := Nat.pow_le_pow_left (by decide : 2*243^16 ≤ 256^16) k
      rw [Nat.mul_pow] at hh
      simpa only [m, Nat.pow_mul] using hh
    have hs : 2^k ≤ P := Nat.le_of_mul_le_mul_right (Nat.le_trans hl hu) (Nat.pow_pos (by decide))
    exact Nat.not_le_of_lt (Nat.lt_log2_self (n := P)) hs
  obtain ⟨i, hi, ho, hlt⟩ := hsmall
  have hh : ∃ j, j ≤ 5 ∧ trajectory j (trajectory i n) = 1 := by
    have hc : trajectory i n = 1 ∨ trajectory i n = 3 ∨ trajectory i n = 5 := by omega
    rcases hc with h1 | h3 | h5
    · exact ⟨0, by decide, h1⟩
    · exact ⟨5, by decide, h3 ▸ (by decide : trajectory 5 3 = 1)⟩
    · exact ⟨4, by decide, h5 ▸ (by decide : trajectory 4 5 = 1)⟩
  obtain ⟨j, hj, hhit⟩ := hh
  exact ⟨i+j, by change i+j ≤ m+5; omega, (trajectory_add ..).trans hhit⟩

theorem shortIntervalMoment_implies_conjecture (h : ∃ C A, ShortIntervalMoment C A) :
    Collatz.Conjecture := by
  obtain ⟨C,A,h⟩ := h
  apply conjecture_iff_compressed.2
  intro n hn
  obtain ⟨j, _, hj⟩ := shortInterval_stopping_bound h n hn
  exact ⟨j,hj⟩

end Collatz.Wave2.EscapeObstruction

/-! ## The affine congruence for a least representative -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral

def wordOffset (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => if w m then 3 * wordOffset w m + 2^m else wordOffset w m

private theorem affine_prefix {w : Nat → Bool} {m n : Nat}
    (h : ∀ i, i < m → bit i n = w i) :
    oddCount m n = wordOdds w m ∧ offset m n = wordOffset w m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hc, hd⟩ := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    simp only [bit] at hm
    by_cases he : trajectory m n % 2 = 0
    · simp [← hm, he, hc, hd, oddCount, offset, wordOdds, wordOffset]
    · have ho : trajectory m n % 2 = 1 := by omega
      simp [← hm, ho, hc, hd, oddCount, offset, wordOdds, wordOffset]

/-- Algebraic characterization of the least representative, including the empty prefix.
The multiplier is odd, so this is the division-free form of −C·3^(−o) mod 2^m. -/
theorem minimalLift_congruence (w : Nat → Bool) (m n : Nat) :
    n % 2^m = minimalLift w m ↔ 2^m ∣ 3^(wordOdds w m)*n + wordOffset w m := by
  have dvd_of_prefix (x : Nat) (hx : ∀ i, i < m → bit i x = w i) :
      2^m ∣ 3^(wordOdds w m)*x + wordOffset w m := by
    obtain ⟨ho, hC⟩ := affine_prefix hx
    exact ⟨trajectory m x, by rw [← ho, ← hC, affine_numerator]⟩
  constructor
  · intro h
    exact dvd_of_prefix n ((minimalLift_eq_mod_iff ..).1 h)
  · intro h
    let r := minimalLift w m
    have hr := dvd_of_prefix r (fun i hi => lift_spec w m ⟨i, hi⟩)
    let M := 2^m
    let a := 3^(wordOdds w m)
    let c := wordOffset w m
    have cop : M.Coprime a := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
    have cancel (x y : Nat) (hx : M ∣ a*x+c) (hy : M ∣ a*y+c) (hle : y ≤ x) :
        x%M = y%M := by
      have hd := Nat.dvd_sub hx hy
      rw [Nat.add_sub_add_right, ← Nat.mul_sub] at hd
      obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_left hd
      have he : x = y + M*k := by omega
      simp [he]
    have eq : n%M = r%M := by
      rcases Nat.le_total n r with le | le
      · exact (cancel r n hr h le).symm
      · exact cancel n r h hr le
    exact eq.trans (Nat.mod_eq_of_lt (liftRep w m).isLt)

end Collatz.Wave2.EscapeObstruction

/-! ## Product correction and the exact rational escape threshold -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral

/-- Escape of the compressed trajectory in the ordinary ordering of the naturals. -/
def Escapes (n : Nat) : Prop :=
  ∀ B, ∃ K, ∀ j, K ≤ j → B < trajectory j n

/-- Rational lower cuts for the logarithmic threshold, expressed without logarithms. -/
def MeetsThreshold (c : Nat → Nat) : Prop :=
  ∀ p q : Nat, 3 ^ p < 2 ^ q → ∃ K, ∀ m, K ≤ m → p * m ≤ q * c m

/-- Odd inputs encountered before time m, listed most recent first. -/
def oddInputs : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, n => if trajectory m n % 2 = 0 then oddInputs m n
                else trajectory m n :: oddInputs m n

def correctionProduct (d : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x => 3*x + d)).prod

private theorem esc_twice (x : Nat) :
    2 * T x = if x % 2 = 0 then x else 3*x + 1 := by unfold T; split <;> omega

private theorem oddInputs_mem {m n x : Nat} (h : x ∈ oddInputs m n) :
    ∃ j, j < m ∧ trajectory j n = x := by
  induction m with
  | zero => simp [oddInputs] at h
  | succ m ih =>
    simp only [oddInputs] at h
    split at h
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j, by omega, he⟩
    · rcases List.mem_cons.mp h with he|ht
      · exact ⟨m, by omega, he.symm⟩
      · obtain ⟨j,hj,he⟩ := ih ht
        exact ⟨j, by omega, he⟩

private theorem oddInputs_nodup {m n : Nat} (hi : Function.Injective (fun i => trajectory i n)) :
    (oddInputs m n).Nodup := by
  induction m with
  | zero => simp [oddInputs]
  | succ m ih =>
    simp only [oddInputs]
    split
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro h
      obtain ⟨j,hj,he⟩ := oddInputs_mem h
      have := hi he
      omega

private theorem oddInputs_len (m n : Nat) : (oddInputs m n).length = oddCount m n := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [oddInputs, oddCount]; split <;> simp [ih]

private theorem esc_count_le (m n : Nat) : oddCount m n ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih => simp only [oddCount]; split <;> omega

/-- Integer form of the exact product of (1 + 1/(3x)) over odd inputs x. -/
theorem escape_product_identity (m n : Nat) :
    (2^m * trajectory m n) * correctionProduct 0 (oddInputs m n) =
      (3^(oddCount m n) * n) * correctionProduct 1 (oddInputs m n) := by
  induction m with
  | zero => simp [oddInputs, oddCount, trajectory, correctionProduct]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_assoc _ 2, trajectory, esc_twice]
    simp only [oddInputs, oddCount]
    split
    · exact ih
    · simp only [correctionProduct, List.map_cons, List.prod_cons, Nat.add_zero, Nat.pow_succ] at *
      grind

private theorem correction_sorted {xs : List Nat} (hs : xs.Pairwise (· < ·)) (i : Nat)
    (hi : ∀ x ∈ xs, i < x) :
    correctionProduct 1 xs ^ 3 * (3*i+2) ≤
      correctionProduct 0 xs ^ 3 * (3*(i+xs.length)+2) := by
  induction xs generalizing i with
  | nil => simp [correctionProduct]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    have hxi := hi x (by simp)
    have ht := ih hs (i+1) (fun y hy => by have := hx y hy; omega)
    have hf : (3*x+1)^3 * (3*i+2) ≤ (3*x)^3 * (3*(i+1)+2) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxi
      rw [hd]
      grind
    simp only [List.length_cons, Nat.add_succ]
    change ((3*x+1) * correctionProduct 1 xs)^3 * _ ≤ ((3*x+0) * correctionProduct 0 xs)^3 * _
    simp only [Nat.mul_pow, Nat.add_zero]
    calc
      _ = correctionProduct 1 xs ^ 3 * ((3*x+1)^3 * (3*i+2)) := by grind
      _ ≤ correctionProduct 1 xs ^ 3 * ((3*x)^3 * (3*(i+1)+2)) := Nat.mul_le_mul_left _ hf
      _ = (3*x)^3 * (correctionProduct 1 xs ^ 3 * (3*(i+1)+2)) := by grind
      _ ≤ (3*x)^3 * (correctionProduct 0 xs ^ 3 * (3*(i+1+xs.length)+2)) :=
        Nat.mul_le_mul_left _ ht
      _ = _ := by grind

/-- A finite, denominator-free harmonic correction for distinct positive orbit values. -/
theorem distinct_correction_bound {m n : Nat} (hn : 0 < n)
    (hi : Function.Injective (fun i => trajectory i n)) :
    correctionProduct 1 (oddInputs m n)^3 * 2 ≤
      correctionProduct 0 (oddInputs m n)^3 * (3 * oddCount m n + 2) := by
  let xs := oddInputs m n
  let cmp := fun (a b : Nat) => decide (a ≤ b)
  have hp := List.mergeSort_perm xs cmp
  have hs := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; omega) (by simp [cmp]; omega) xs
  have hd := hp.nodup_iff.mpr (oddInputs_nodup hi)
  have hlt : (xs.mergeSort cmp).Pairwise (· < ·) :=
    (hs.and hd).imp (by simp [cmp]; omega)
  have h := correction_sorted hlt 0 (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := oddInputs_mem (hp.mem_iff.mp hx)
    exact trajectory_positive hn j)
  have hp' (d : Nat) : correctionProduct d (xs.mergeSort cmp) = correctionProduct d xs :=
    (hp.map _).prod_nat
  simpa only [hp', hp.length_eq, Nat.zero_add, Nat.mul_zero, oddInputs_len, xs] using h

/-- Cubing removes the fractional exponent of the harmonic error. -/
theorem distinct_product_bounds {n : Nat} (hn : 0 < n)
    (hi : Function.Injective (fun i => trajectory i n)) (m : Nat) :
    3^(oddCount m n) * n ≤ 2^m * trajectory m n ∧
    (2^m * trajectory m n)^3 * 2 ≤ (3^(oddCount m n)*n)^3 * (3*oddCount m n+2) := by
  refine ⟨by rw [affine_numerator]; omega, ?_⟩
  have hd : 0 < correctionProduct 0 (oddInputs m n) := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := oddInputs_mem hy
    have := trajectory_positive hn j
    dsimp
    omega
  have he := congrArg (fun x : Nat => x^3) (escape_product_identity m n)
  change (_*_)^3 = (_*_)^3 at he
  simp only [Nat.mul_pow] at he
  have hc := Nat.mul_le_mul_left ((3^(oddCount m n)*n)^3) (distinct_correction_bound (m := m) hn hi)
  apply Nat.le_of_mul_le_mul_right (c := correctionProduct 0 (oddInputs m n)^3) _ (Nat.pow_pos hd)
  calc
    _ = ((2^m * trajectory m n)^3 * correctionProduct 0 (oddInputs m n)^3) * 2 := by ac_rfl
    _ = ((3^oddCount m n * n)^3 * correctionProduct 1 (oddInputs m n)^3) * 2 := by
      simpa only [Nat.mul_pow] using congrArg (· * 2) he
    _ ≤ _ := by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc

private theorem esc_linear_slope {n : Nat} (hn : 0 < n)
    (hi : Function.Injective (fun i => trajectory i n)) (m : Nat) :
    2^m ≤ 3^(oddCount m n) * n * (3*m+2) := by
  let a := 2^m * trajectory m n
  let b := 3^(oddCount m n) * n
  let c := 3*m+2
  have h : a^3 * 2 ≤ b^3 * (3*oddCount m n+2) := (distinct_product_bounds hn hi m).2
  have hl := esc_count_le m n
  have hc : 3*oddCount m n+2 ≤ c := by dsimp [c]; omega
  have hcc : c ≤ c^3 := by
    have hh : 1 ≤ c := by dsimp [c]; omega
    simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 3)
  have hab : a ≤ b*c := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by
    change a^3 ≤ (b*c)^3
    rw [Nat.mul_pow b c]
    exact Nat.le_trans (by omega : a^3 ≤ b^3 * (3*oddCount m n+2))
      (Nat.mul_le_mul_left _ (Nat.le_trans hc hcc)))
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (trajectory_positive hn m)) hab

private theorem ratio_bernoulli {a b : Nat} (hab : a < b) (s : Nat) :
    (a+s) * a^s ≤ a * b^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hh : (a+s+1)*a ≤ (a+s)*b := calc
      _ ≤ (a+s)*(a+1) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ hab
    calc
      _ = ((a+s+1)*a)*a^s := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((a+s)*b)*a^s := Nat.mul_le_mul_right _ hh
      _ = ((a+s)*a^s)*b := by ac_rfl
      _ ≤ (a*b^s)*b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem ratio_constant {a b : Nat} (ha : 0 < a) (hab : a < b) (c : Nat) :
    ∃ j, c*a^j < b^j := by
  let j := c*a + 1
  refine ⟨j, ?_⟩
  have h := ratio_bernoulli hab j
  have hj : a*c < a+j := by dsimp [j]; rw [Nat.mul_comm]; omega
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos ha)) h
  rwa [Nat.mul_assoc, Nat.mul_lt_mul_left ha] at hh

private theorem ratio_linear {a b : Nat} (ha : 0 < a) (hab : a < b) (c : Nat) :
    ∃ K, ∀ k, K ≤ k → c * (k+1) * a^k < b^k := by
  obtain ⟨j, hj⟩ := ratio_constant ha hab (c*2*a)
  refine ⟨2*j, ?_⟩
  intro k hk
  let s := k-j
  have he : k = j+s := by dsimp [s]; omega
  have hs : k+1 ≤ 2*(a+s) := by dsimp [s]; omega
  have h₁ := Nat.mul_le_mul_left c hs
  have h₂ := ratio_bernoulli hab s
  calc
    _ ≤ (c*(2*(a+s))) * a^k := Nat.mul_le_mul_right _ h₁
    _ = (c*2*a^j)*((a+s)*a^s) := by rw [he, Nat.pow_add]; ac_rfl
    _ ≤ (c*2*a^j)*(a*b^s) := Nat.mul_le_mul_left _ h₂
    _ = (c*2*a*a^j)*b^s := by ac_rfl
    _ < b^j*b^s := Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos (by omega))
    _ = b^k := by rw [he, Nat.pow_add]

/-- Every injective positive orbit eventually satisfies each strict rational lower cut. -/
theorem threshold_of_injective {n : Nat} (hn : 0 < n)
    (hi : Function.Injective (fun i => trajectory i n)) :
    MeetsThreshold (fun m => oddCount m n) := by
  intro p q hpq
  have hq : 0 < q := by
    by_cases h : q = 0
    · have := Nat.one_le_pow p 3 (by decide)
      simp [h] at hpq
    · omega
  let c := 3^p * n * (3*q+2)
  obtain ⟨K,hK⟩ := ratio_linear (Nat.pow_pos (by decide)) hpq c
  refine ⟨q*K, ?_⟩
  intro m hm
  let k := m/q
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using hm)
  have hlow : k*q ≤ m := Nat.div_mul_le_self m q
  have hhigh : m < (k+1)*q := by simpa [k, Nat.mul_comm] using Nat.lt_mul_div_succ m hq
  apply Classical.byContradiction
  intro hf
  change ¬ p*m ≤ q*oddCount m n at hf
  have ho : oddCount m n ≤ p*(k+1) := by
    have hs : q*oddCount m n < p*m := by omega
    have hh := Nat.le_trans (Nat.le_of_lt hs) (Nat.mul_le_mul_left p (Nat.le_of_lt hhigh))
    rw [← Nat.mul_assoc, Nat.mul_comm _ q] at hh
    exact Nat.le_of_mul_le_mul_left hh hq
  have ht := esc_linear_slope hn hi m
  have hs : 3*m+2 ≤ (3*q+2)*(k+1) := by
    have := Nat.mul_le_mul_left 3 (Nat.le_of_lt hhigh)
    grind
  have hsmall : (2^q)^k ≤ (3^p)^k * (c*(k+1)) := calc
    _ = 2^(k*q) := by rw [← Nat.pow_mul, Nat.mul_comm q]
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hlow
    _ ≤ _ := ht
    _ ≤ 3^(p*(k+1))*n*((3*q+2)*(k+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ho)) hs
    _ = _ := by rw [Nat.pow_mul, Nat.pow_succ]; dsimp [c]; ac_rfl
  have hh := hK k hk
  rw [Nat.mul_comm (c*(k+1))] at hh
  exact (Nat.not_lt_of_ge hsmall) hh

private theorem esc_count_add (s k n : Nat) :
    oddCount (s+k) n = oddCount s n + oddCount k (trajectory s n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change oddCount ((s+k)+1) n = oddCount s n + oddCount (k+1) (trajectory s n)
    simp only [oddCount]
    rw [trajectory_add s k n, ih]
    split <;> omega

private theorem cycle_multiples {x b : Nat} (hret : trajectory b x = x) (k : Nat) :
    trajectory (b*k) x = x ∧ oddCount (b*k) x = oddCount b x * k := by
  induction k with
  | zero => simp [trajectory, oddCount]
  | succ k ih =>
    rw [Nat.mul_succ, trajectory_add, esc_count_add, ih.1, ih.2, hret, Nat.mul_succ]
    exact ⟨rfl,rfl⟩

private theorem esc_injective {n : Nat} (h : Escapes n) :
    Function.Injective (fun i => trajectory i n) := by
  have noRep (i j : Nat) (hij : i < j) (he : trajectory i n = trajectory j n) : False := by
    let b := j-i
    have hb : 0 < b := by dsimp [b]; omega
    have hx : trajectory b (trajectory i n) = trajectory i n := by
      rw [← trajectory_add, show i+b=j by dsimp [b]; omega, ← he]
    obtain ⟨K,hK⟩ := h (trajectory i n)
    have hl : K ≤ i+b*K := by
      have := Nat.le_mul_of_pos_left K hb
      omega
    have hh := hK (i+b*K) hl
    rw [trajectory_add, (cycle_multiples hx K).1] at hh
    omega
  intro i j hij
  by_cases h₁ : i < j
  · exact False.elim (noRep i j h₁ hij)
  by_cases h₂ : j < i
  · exact False.elim (noRep j i h₂ hij.symm)
  omega

private theorem esc_of_injective {n : Nat} (hn : 0 < n)
    (hi : Function.Injective (fun i => trajectory i n)) : Escapes n := by
  intro B
  induction B with
  | zero => exact ⟨0, fun j _ => trajectory_positive hn j⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hex : ∃ t, trajectory t n = B+1
    · obtain ⟨t,ht⟩ := hex
      refine ⟨K+t+1, fun j hj => ?_⟩
      have h := hK j (by omega)
      have hjt : trajectory j n ≠ B+1 := fun he => by have := hi (ht.trans he.symm); omega
      omega
    · refine ⟨K, fun j hj => ?_⟩
      have := hK j hj
      have hne : trajectory j n ≠ B+1 := fun he => hex ⟨j,he⟩
      omega

private theorem positive_cycle_contracts {x b : Nat} (hx : 0 < x) (hb : 0 < b)
    (hr : trajectory b x = x) : 3^oddCount b x < 2^b := by
  have h := (periodic_iff b x).mp hr
  have hle : 3^oddCount b x ≤ 2^b :=
    Nat.le_of_mul_le_mul_right (by omega : 3^oddCount b x * x ≤ 2^b * x) hx
  have hodd : 3^oddCount b x % 2 = 1 := by rw [Nat.pow_mod]; simp
  have heven : 2^b % 2 = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp [Nat.pow_succ]
  omega

private theorem threshold_no_repeat {n : Nat} (hn : 0 < n)
    (h : MeetsThreshold (fun m => oddCount m n)) (i j : Nat) (hij : i < j)
    (he : trajectory i n = trajectory j n) : False := by
  let x := trajectory i n
  let b := j-i
  let o := oddCount b x
  have hb : 0 < b := by dsimp [b]; omega
  have hr : trajectory b x = x := by
    dsimp [x]
    rw [← trajectory_add, show i+b=j by dsimp [b]; omega, ← he]
  have hgap : 3^o < 2^b := positive_cycle_contracts (trajectory_positive hn i) hb hr
  obtain ⟨s,hs⟩ := ratio_constant (Nat.pow_pos (by decide)) hgap 3
  let p := o*s+1
  let q := b*s
  have hcut : 3^p < 2^q := by
    dsimp [p,q]
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mul, Nat.mul_comm]
    exact hs
  obtain ⟨K,hK⟩ := h p q hcut
  let t := K + q*oddCount i n + 1
  have hbt : t ≤ b*t := Nat.le_mul_of_pos_left _ hb
  have ht : K ≤ i+b*t := by dsimp [t] at hbt ⊢; omega
  have hc := hK (i+b*t) ht
  change p*(i+b*t) ≤ q*oddCount (i+b*t) n at hc
  rw [esc_count_add, (cycle_multiples hr t).2] at hc
  change p*(i+b*t) ≤ q*(oddCount i n + o*t) at hc
  have hh : q*oddCount i n < b*t := by dsimp [t] at hbt ⊢; omega
  have heq : p*(b*t) = q*(o*t)+b*t := by dsimp [p,q]; grind
  rw [Nat.mul_add p i, Nat.mul_add q (oddCount i n), heq] at hc
  omega

/-- The threshold includes its endpoint. Positive cycles have a strictly smaller
rational frequency, and every orbit with a repetition has a periodic tail. -/
theorem escapes_iff_threshold {n : Nat} (hn : 0 < n) :
    Escapes n ↔ MeetsThreshold (fun m => oddCount m n) := by
  constructor
  · intro h
    exact threshold_of_injective hn (esc_injective h)
  · intro h
    apply esc_of_injective hn
    intro i j hij
    by_cases h₁ : i < j
    · exact False.elim (threshold_no_repeat hn h i j h₁ hij)
    by_cases h₂ : j < i
    · exact False.elim (threshold_no_repeat hn h j i h₂ hij.symm)
    omega

end Collatz.Wave2.EscapeObstruction

/-! ## Expanding blocks, reduced fixed points and repeated factors -/

namespace Collatz.Wave2.EscapeObstruction

open Collatz.Wave1.AdversarialBarriers

/-- The next letters at compressed time `t`, in chronological order. -/
def BlockAt (n t : Nat) (u : List Bool) : Prop :=
  ∀ i : Fin u.length, decide (shortIter (t + i.val) n % 2 = 1) = u[i]

/-- Each of the `L` consecutive blocks reads the same word `u`. -/
def RepeatsAt (n t : Nat) (u : List Bool) (L : Nat) : Prop :=
  ∀ j, j < L → BlockAt n (t + u.length * j) u

private theorem shortIter_next_block (t n : Nat) :
    shortIter (t + 1) n = shortStep (shortIter t n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact ih (shortStep n)

private theorem blockAffine {n t : Nat} {u : List Bool} (h : BlockAt n t u) :
    2 ^ u.length * shortIter (t + u.length) n =
      ghostMul u * shortIter t n + ghostSum u := by
  induction u generalizing t with
  | nil => simp [ghostMul, ghostSum]
  | cons b u ih =>
    have h₀ := h ⟨0, by simp⟩
    simp only [Nat.add_zero] at h₀
    have h₁ : BlockAt n (t + 1) u := by
      intro i
      simpa [Nat.add_assoc, Nat.add_comm 1 i.val] using h i.succ
    have htail := ih h₁
    have he := congrArg (2 * ·) htail
    rw [shortIter_next_block] at he
    cases b with
    | false =>
      have hpar : shortIter t n % 2 = 0 := by simp at h₀; omega
      have hs : 2 * shortStep (shortIter t n) = shortIter t n := by
        simp [shortStep, hpar]; omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      rw [show t + (u.length + 1) = t + 1 + u.length by omega]
      grind
    | true =>
      have hpar : shortIter t n % 2 = 1 := by simpa using h₀
      have hs : 2 * shortStep (shortIter t n) = 3 * shortIter t n + 1 := by
        simp [shortStep, hpar]; omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      rw [show t + (u.length + 1) = t + 1 + u.length by omega]
      grind

private theorem blockOffset_pos {u : List Bool} (ha : 1 < ghostMul u) : 0 < ghostSum u := by
  induction u with
  | nil => simp [ghostMul] at ha
  | cons b u ih =>
    cases b with
    | false => have hp := ih ha; change 0 < 2 * ghostSum u; omega
    | true =>
      have hp : 0 < ghostMul u := ghostMul_eq u ▸ Nat.pow_pos (by decide)
      change 0 < ghostMul u + 2 * ghostSum u
      omega

/-- Positive denominator of the negative rational fixed point for an expanding block. -/
def blockDelta (u : List Bool) := ghostMul u - 2 ^ u.length

/-- Affine conjugacy to multiplication, with denominators cleared for all L copies. -/
theorem expandingBlock_identity {n t L : Nat} {u : List Bool}
    (hex : 2 ^ u.length < ghostMul u) (h : RepeatsAt n t u L) :
    2 ^ (u.length * L) *
        (blockDelta u * shortIter (t + u.length * L) n + ghostSum u) =
      (ghostMul u) ^ L * (blockDelta u * shortIter t n + ghostSum u) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hp := ih (fun j hj => h j (by omega))
    have he := blockAffine (h L (by omega))
    have hd : ghostMul u = 2 ^ u.length + blockDelta u := by unfold blockDelta; omega
    have h₁ : 2 ^ u.length *
          (blockDelta u * shortIter (t + u.length * L + u.length) n + ghostSum u) =
        ghostMul u * (blockDelta u * shortIter (t + u.length * L) n + ghostSum u) := by
      grind
    rw [Nat.mul_succ, Nat.pow_add, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc, h₁]
    rw [Nat.mul_left_comm, hp]
    ac_rfl

/-- After removing any common factor from Δ and C, the same dyadic divisor persists.
The choice g = gcd(Δ,C) uses the numerator and denominator in lowest terms. -/
theorem expandingBlock_reduced_dvd {n t L g d c : Nat} {u : List Bool}
    (hex : 2 ^ u.length < ghostMul u) (h : RepeatsAt n t u L)
    (hd : blockDelta u = g * d) (hc : ghostSum u = g * c) :
    2 ^ (u.length * L) ∣ d * shortIter t n + c := by
  have hp : 0 < g := by
    cases g with
    | zero => simp [blockDelta] at hd; omega
    | succ _ => omega
  have he := expandingBlock_identity hex h
  rw [hd, hc] at he
  have eqn : 2 ^ (u.length * L) * (d * shortIter (t + u.length * L) n + c) =
      (ghostMul u) ^ L * (d * shortIter t n + c) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = 2 ^ (u.length * L) * (g * d * shortIter (t + u.length * L) n + g * c) := by grind
      _ = _ := he
      _ = _ := by grind
  have cp : (2 ^ (u.length * L)).Coprime ((ghostMul u) ^ L) := by
    rw [ghostMul_eq, ← Nat.pow_mul]
    exact Nat.Coprime.pow _ _ (by decide)
  exact cp.dvd_of_dvd_mul_left (eqn ▸ Nat.dvd_mul_right _ _)

/-- At any starting time the positive distance numerator bounds the entire cylinder size. -/
theorem expandingBlock_size {n t L : Nat} {u : List Bool}
    (hex : 2 ^ u.length < ghostMul u) (h : RepeatsAt n t u L) :
    2 ^ (u.length * L) ≤ blockDelta u * shortIter t n + ghostSum u := by
  have hp := blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hex)
  exact Nat.le_of_dvd (by omega) (expandingBlock_reduced_dvd (g := 1) hex h (by simp) (by simp))

open Collatz.Wave1.AdelicSpectral.RationalWords in
/-- At positive denominator Δ, the plus update fixes numerator −C and the minus
update fixes numerator C. The latter uses the signed offset parameter −Δ in `follows`. -/
theorem expandingBlock_signed_fixedPoints {u : List Bool} (hex : 2 ^ u.length < ghostMul u) :
    0 < blockDelta u ∧ 0 < ghostSum u ∧ blockDelta u % 2 = 1 ∧
    follows u (blockDelta u) (-(ghostSum u : Int)) (-(ghostSum u : Int)) ∧
    follows u (-(blockDelta u : Int)) (ghostSum u) (ghostSum u) := by
  have compat (w : List Bool) :
      wordMul w = (ghostMul w : Int) ∧ wordAdd w = (ghostSum w : Int) := by
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons b w ih => cases b <;> simp [wordMul, wordAdd, ghostMul, ghostSum, ih]
  have hne : u ≠ [] := by intro he; simp [he, ghostMul] at hex
  have hD : 2 ^ u.length + blockDelta u = ghostMul u := by unfold blockDelta; omega
  have hDi := congrArg (fun k : Nat => (k : Int)) hD
  push_cast at hDi
  have hpar := period_denom_odd u hne
  rw [(compat u).1] at hpar
  have hodd : (blockDelta u : Int) % 2 = 1 := by omega
  refine ⟨by unfold blockDelta; omega,
    blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hex), by omega, ?_, ?_⟩
  · rw [periodic_iff _ _ _ hodd, (compat u).1, (compat u).2]
    grind
  · rw [periodic_iff _ _ _ (by omega), (compat u).1, (compat u).2]
    grind

/-- Exact timing constraint with a uniform constant for a specified block.
It applies to a single occurrence, so it also allows the block to vary. -/
theorem expandingBlock_timing {n t L : Nat} {u : List Bool}
    (hex : 2 ^ u.length < ghostMul u) (h : RepeatsAt n t u L) :
    2 ^ (t + u.length * L) ≤ 3 ^ t * (n + 1) * max (blockDelta u) (ghostSum u) := by
  let M := max (blockDelta u) (ghostSum u)
  have hd : blockDelta u ≤ M := Nat.le_max_left ..
  have hc : ghostSum u ≤ M := Nat.le_max_right ..
  have hsize := expandingBlock_size hex h
  have h₁ := Nat.add_le_add (Nat.mul_le_mul_right (shortIter t n) hd) hc
  have h₂ : 2 ^ (u.length * L) ≤ (shortIter t n + 1) * M := by
    calc
      _ ≤ _ := hsize
      _ ≤ _ := h₁
      _ = _ := by grind
  rw [Nat.pow_add]
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^t) h₂
    _ = (2 ^ t * (shortIter t n + 1)) * M := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right M (shiftedHeight_bound t n)

private theorem four_thirds_block (t : Nat) : (t + 3) * 3 ^ t ≤ 3 * 4 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := Nat.mul_le_mul_right 4 ih
    rw [Nat.pow_succ 3 t, Nat.pow_succ 4 t]
    grind

/-- A sparse-defect criterion: no fixed expanding word has arbitrarily late
unbroken copies occupying at least as many positions as preceded them. -/
theorem no_late_long_expanding_blocks (n : Nat) (u : List Bool)
    (hex : 2 ^ u.length < ghostMul u) :
    ¬ ∀ K, ∃ t L, K ≤ t ∧ t ≤ u.length * L ∧ RepeatsAt n t u L := by
  intro h
  let M := max (blockDelta u) (ghostSum u)
  obtain ⟨t,L,ht,hL,hrep⟩ := h (3 * (n + 1) * M + 1)
  have hle : 4 ^ t ≤ 2 ^ (t + u.length * L) := by
    calc
      _ = 2 ^ (2 * t) := (Nat.pow_mul 2 2 t).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hbound := Nat.mul_le_mul_left 3 (Nat.le_trans hle (expandingBlock_timing hex hrep))
  have hfinal : (t + 3) * 3 ^ t ≤ (3 * (n + 1) * M) * 3 ^ t := by
    calc
      _ ≤ _ := four_thirds_block t
      _ ≤ _ := hbound
      _ = _ := by dsimp [M]; ac_rfl
  have := Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide))
  omega

/-- Any positive or zero natural start, after any preperiod, excludes u repeated forever. -/
theorem no_expanding_periodic_tail (n t : Nat) (u : List Bool)
    (hex : 2 ^ u.length < ghostMul u) :
    ¬ ∀ j, BlockAt n (t + u.length * j) u := by
  intro h
  let B := blockDelta u * shortIter t n + ghostSum u
  have hlen : 0 < u.length := by cases u <;> simp_all [ghostMul]
  have hb := expandingBlock_size (L := B) hex (fun j _ => h j)
  have hle : B ≤ u.length * B := Nat.le_mul_of_pos_left _ hlen
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have := Nat.lt_two_pow_self (n := B)
  change 2 ^ (u.length * B) ≤ B at hb
  omega

/-- Subdyadic reduced fixed-point heights along arbitrary expanding prefixes preclude a
natural at the chosen time. The prefixes and their root words may all be different. -/
theorem no_small_height_expanding_prefixes (n t : Nat) :
    ¬ ∀ K : Nat, ∃ (u : List Bool) (L g d c : Nat),
      2 ^ u.length < ghostMul u ∧ RepeatsAt n t u L ∧
      blockDelta u = g * d ∧ ghostSum u = g * c ∧
      K * max d c < 2 ^ (u.length * L) := by
  intro hh
  obtain ⟨u,L,g,d,c,he,hr,hd,hc,hs⟩ := hh (shortIter t n + 1)
  have hp := blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) he)
  have hpos : 0 < c := by cases c <;> simp_all
  have hlow := Nat.le_of_dvd (show 0 < d * shortIter t n + c by omega)
    (expandingBlock_reduced_dvd he hr hd hc)
  have hbound := Nat.add_le_add
    (Nat.mul_le_mul_right (shortIter t n) (Nat.le_max_left d c)) (Nat.le_max_right d c)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (shortIter t n)] at hs
  omega

private theorem shortIter_block_add (s t n : Nat) :
    shortIter (s + t) n = shortIter t (shortIter s n) := by
  induction s generalizing n with
  | zero => simp [shortIter]
  | succ s ih => simp [Nat.succ_add, shortIter, ih]

private theorem spacing_of_blocks {A B C x y : Nat} (hcop : B.Coprime A)
    (hx : B ∣ A * x + C) (hy : B ∣ A * y + C) (hlt : x < y) : B ≤ y - x := by
  have hs := Nat.dvd_sub hy hx
  rw [Nat.add_sub_add_right, ← Nat.mul_sub] at hs
  have := Nat.le_of_dvd (show 0 < y - x by omega) (hcop.dvd_of_dvd_mul_left hs)
  omega

/-- Distinct starts reading the same b letters have distance at least 2^b.
This arithmetic part allows overlap between the two occurrences. -/
theorem sameBlock_spacing {n t s : Nat} {u : List Bool} (h₀ : BlockAt n t u)
    (h₁ : BlockAt n (t + s) u) (hne : shortIter (t + s) n ≠ shortIter t n) :
    2 ^ u.length ≤ max (shortIter t n) (shortIter (t + s) n) -
      min (shortIter t n) (shortIter (t + s) n) := by
  let x := shortIter t n
  let y := shortIter (t + s) n
  let B := 2 ^ u.length
  let A := ghostMul u
  let C := ghostSum u
  have hx : B ∣ A * x + C := ⟨_, (blockAffine h₀).symm⟩
  have hy : B ∣ A * y + C := ⟨_, (blockAffine h₁).symm⟩
  have hc : B.Coprime A := by
    dsimp [A,B]; rw [ghostMul_eq]; exact Nat.Coprime.pow _ _ (by decide)
  change B ≤ max x y - min x y
  rcases Nat.lt_trichotomy x y with hl | he | hg
  · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    exact spacing_of_blocks hc hx hy hl
  · exact False.elim (hne he.symm)
  · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
    exact spacing_of_blocks hc hy hx hg

/-- Shared prefixes constrain return times of the symbolic orbit even without a square. -/
theorem sameBlock_growth {n t s : Nat} {u : List Bool} (h₀ : BlockAt n t u)
    (h₁ : BlockAt n (t + s) u) (hne : shortIter (t + s) n ≠ shortIter t n) :
    2 ^ (s + u.length) ≤ 3 ^ s * (shortIter t n + 1) := by
  let x := shortIter t n
  let y := shortIter (t + s) n
  have hd := sameBlock_spacing h₀ h₁ hne
  have hb : 2 ^ u.length ≤ max x y := Nat.le_trans hd (Nat.sub_le ..)
  have hybound := shiftedHeight_bound s x
  rw [← shortIter_block_add] at hybound
  change 2 ^ s * (y + 1) ≤ 3 ^ s * (x + 1) at hybound
  have hxbound : 2 ^ s * x ≤ 3 ^ s * (x + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) (by omega)
  rw [Nat.pow_add]
  calc
    _ ≤ 2 ^ s * max x y := Nat.mul_le_mul_left _ hb
    _ ≤ _ := by
      rcases Nat.le_total x y with h | h
      · rw [Nat.max_eq_right h]; exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hybound
      · rwa [Nat.max_eq_left h]

/-- Two consecutive copies at a nonperiodic start obey this bound even when the
word is contracting and may vary with its length. -/
theorem squarePrefix_size {n t : Nat} {u : List Bool} (h : RepeatsAt n t u 2)
    (hneq : shortIter (t + u.length) n ≠ shortIter t n) :
    4 ^ u.length ≤ 3 ^ u.length * (shortIter t n + 1) := by
  have h₀ : BlockAt n t u := by simpa using h 0 (by decide)
  have h₁ : BlockAt n (t + u.length) u := by simpa using h 1 (by decide)
  have hsize := sameBlock_growth h₀ h₁ hneq
  rw [← Nat.two_mul, Nat.pow_mul] at hsize
  exact hsize

/-- Beyond the explicit cutoff 3·x, a square prefix with any root forces an
actual return to x at the midpoint. -/
theorem long_squarePrefix_returns {n t : Nat} {u : List Bool} (h : RepeatsAt n t u 2)
    (hlong : 3 * shortIter t n < u.length) : shortIter (t + u.length) n = shortIter t n := by
  apply Classical.byContradiction
  intro hn
  have hsize := squarePrefix_size h hn
  have hbound := Nat.le_trans (four_thirds_block u.length) (Nat.mul_le_mul_left 3 hsize)
  rw [show 3 * (3 ^ u.length * (shortIter t n + 1)) =
    (3 * (shortIter t n + 1)) * 3 ^ u.length by ac_rfl] at hbound
  have := Nat.le_of_mul_le_mul_right hbound (Nat.pow_pos (by decide))
  omega

/-- In particular every expanding square satisfies the same bound, unconditionally. -/
theorem expandingSquare_length {n t : Nat} {u : List Bool}
    (hex : 2 ^ u.length < ghostMul u) (h : RepeatsAt n t u 2) :
    u.length ≤ 3 * shortIter t n := by
  apply Nat.le_of_not_lt
  intro hlong
  have hret := long_squarePrefix_returns h hlong
  have hstep := blockAffine (h 0 (by decide))
  simp only [Nat.mul_zero, Nat.add_zero, hret] at hstep
  have h₁ := Nat.mul_le_mul_right (shortIter t n) (Nat.le_of_lt hex)
  have h₂ := blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hex)
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## Ordinary time and signed control orbits -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral

/-- Every ordinary state is at least its latest compressed state, and at most
one ordinary step lies between successive compressed states. -/
private theorem ordinary_covered (j n : Nat) :
    ∃ i, j ≤ 2*i+1 ∧ trajectory i n ≤ Collatz.iter j n := by
  induction j using Nat.strongRecOn generalizing n with
  | ind j ih =>
    cases j with
    | zero => exact ⟨0, by decide, Nat.le_refl n⟩
    | succ j =>
      have shift (i : Nat) : trajectory (i+1) n = trajectory i (T n) := by
        simpa [Nat.add_comm, trajectory] using trajectory_add 1 i n
      by_cases he : n % 2 = 0
      · obtain ⟨i,hi,hh⟩ := ih j (by omega) (T n)
        refine ⟨i+1, by omega, ?_⟩
        simpa [shift, Collatz.iter, Collatz.step, T, he] using hh
      · have hodd : (3*n+1) % 2 = 0 := by omega
        cases j with
        | zero =>
          exact ⟨0, by decide, by simp [trajectory, Collatz.iter, Collatz.step, he]; omega⟩
        | succ k =>
          obtain ⟨i,hi,hh⟩ := ih k (by omega) (T n)
          refine ⟨i+1, by omega, ?_⟩
          simpa [shift, Collatz.iter, Collatz.step, T, he, hodd] using hh

/-- Escape at compressed times is equivalent to the ordinary escape clause of
Wave 1D's disjunction for the frozen map. -/
theorem escapes_iff_ordinary (n : Nat) :
    Escapes n ↔ ∀ B, ∃ K, ∀ j, K ≤ j → B < Collatz.iter j n := by
  constructor
  · intro he B
    obtain ⟨K,hK⟩ := he B
    refine ⟨2*K, ?_⟩
    intro j hj
    obtain ⟨i,hi,hv⟩ := ordinary_covered j n
    exact Nat.lt_of_lt_of_le (hK i (by omega)) hv
  · intro he B
    obtain ⟨K,hK⟩ := he B
    refine ⟨K, fun m hm => ?_⟩
    rw [trajectory_eq_iter]
    exact hK _ (by omega)

/-- Numeric phases of the three minus-map expanding cycles, including the reflected
plus-map negative cycles, with their exact canceled fixed-point numerators. -/
theorem signed_expanding_phases :
    let check := fun (u : List Bool) (x d c : Int) =>
      RationalWords.wordMul u - (2:Int)^u.length = d ∧ RationalWords.wordAdd u = c ∧
      d*x-c = 0 ∧ RationalWords.follows u (-1) x x ∧ RationalWords.follows u 1 (-x) (-x)
    check [true] 1 1 1 ∧
    check [true,true,false] 5 1 5 ∧
    check [true,true,true,true,false,true,true,true,false,false,false] 17 139 2363 := by
  dsimp only
  simp only [RationalWords.follows]
  decide

end Collatz.Wave2.EscapeObstruction

/-! ## Natural lifts at the threshold and factor complexity -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral
open Collatz.Wave1.AdversarialBarriers (shortIter shiftedHeight_bound)

private theorem positive_word_iff (w : Nat → Bool) :
    (∃ n, 0 < n ∧ ∀ i, bit i n = w i) ↔
      (∃ B, ∀ m, minimalLift w m ≤ B) ∧ ∃ m, 0 < minimalLift w m := by
  constructor
  · rintro ⟨n,hn,hw⟩
    refine ⟨(natural_word_iff_bounded w).1 ⟨n,hw⟩, n+1, ?_⟩
    rw [← (minimalLift_eq_mod_iff w (n+1) n).2 (fun i _ => hw i),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)]
    exact hn
  · rintro ⟨hb,m,hm⟩
    obtain ⟨n,hw⟩ := (natural_word_iff_bounded w).2 hb
    have := (minimalLift_eq_mod_iff w m n).2 (fun i _ => hw i)
    exact ⟨n, by have := Nat.mod_le n (2^m); omega, hw⟩

/-- A single word, the threshold on that word, and a common positive natural lift. -/
theorem escape_exists_iff_bounded_lift :
    (∃ n, 0 < n ∧ Escapes n) ↔ ∃ w : Nat → Bool, MeetsThreshold (wordOdds w) ∧
      (∃ B, ∀ m, minimalLift w m ≤ B) ∧ ∃ m, 0 < minimalLift w m := by
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨fun i => bit i n, ?_, (positive_word_iff _).1 ⟨n, hn, fun _ => rfl⟩⟩
    simpa only [funext (wordOdds_itinerary n)] using (escapes_iff_threshold hn).1 he
  · rintro ⟨w, ht, hw⟩
    obtain ⟨n,hn,hword⟩ := (positive_word_iff w).2 hw
    rw [← funext hword, funext (wordOdds_itinerary n)] at ht
    exact ⟨n, hn, (escapes_iff_threshold hn).2 ht⟩

private theorem threshold_nonzero {w : Nat → Bool} (ht : MeetsThreshold (wordOdds w)) :
    ∃ m, 0 < minimalLift w m := by
  apply Classical.byContradiction
  intro h
  have hz (m : Nat) : minimalLift w m = 0 := by
    exact Nat.eq_zero_of_not_pos (fun hm => h ⟨m, hm⟩)
  have traj0 (m : Nat) : trajectory m 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [trajectory, ih, T]
  have count0 (m : Nat) : oddCount m 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [oddCount, traj0, ih]
  obtain ⟨K,hK⟩ := ht 1 2 (by decide)
  have hw : ∀ i, bit i 0 = w i := fun i =>
    (minimalLift_eq_mod_iff w (i+1) 0).1 (by simp [hz]) i (by omega)
  have hh := hK (K+1) (by omega)
  rw [← funext hw, wordOdds_itinerary, count0] at hh
  omega

theorem bounded_lift_iff_eventually_constant (w : Nat → Bool) :
    (∃ B, ∀ m, minimalLift w m ≤ B) ↔
      ∃ K, ∀ m, K ≤ m → minimalLift w m = minimalLift w K := by
  constructor
  · intro hb
    obtain ⟨n,hn⟩ := (natural_word_iff_bounded w).2 hb
    have hr (j : Nat) (hj : n ≤ j) : minimalLift w j = n := by
      rw [← (minimalLift_eq_mod_iff w j n).2 (fun i _ => hn i),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj Nat.lt_two_pow_self)]
    exact ⟨n,fun m hm => (hr m hm).trans (hr n (Nat.le_refl _)).symm⟩
  · rintro ⟨K,hK⟩
    refine ⟨minimalLift w K, fun m => ?_⟩
    rcases Nat.le_total m K with le | le
    · rw [← minimalLift_compatible w m K le]; exact Nat.mod_le ..
    · exact Nat.le_of_eq (hK m le)

/-- Every threshold word must jump at arbitrarily late positions exactly when no positive
integer escapes. Positivity follows automatically for a threshold word with bounded lifts. -/
theorem no_escape_iff_infinite_jumps :
    (¬ ∃ n, 0 < n ∧ Escapes n) ↔
      ∀ w, MeetsThreshold (wordOdds w) → ∀ K, ∃ m, K ≤ m ∧ minimalLift w m < minimalLift w (m+1) := by
  rw [escape_exists_iff_bounded_lift]
  constructor
  · intro h w ht K
    apply Classical.byContradiction
    intro hnone
    have hconst (d : Nat) : minimalLift w (K+d) = minimalLift w K := by
      induction d with
      | zero => rfl
      | succ d ih =>
        have hle : minimalLift w (K+d+1) ≤ minimalLift w (K+d) :=
          Nat.le_of_not_lt fun hh => hnone ⟨K+d, by omega, hh⟩
        have hrel := minimalLift_next w (K+d)
        change minimalLift w (K+d+1) = _
        rcases hrel with eq | eq
        · exact eq.trans ih
        · have hp := Nat.two_pow_pos (K+d); omega
    apply h
    refine ⟨w, ht, (bounded_lift_iff_eventually_constant w).2 ⟨K,?_⟩, threshold_nonzero ht⟩
    intro m hm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hconst d
  · intro h ⟨w, ht, hb, _⟩
    obtain ⟨K,hK⟩ := (bounded_lift_iff_eventually_constant w).1 hb
    obtain ⟨m, hm, hj⟩ := h w ht K
    rw [hK m hm, hK (m+1) (by omega)] at hj
    omega

/-- Chronological factor of length m beginning at t. -/
def factorAt (w : Nat → Bool) (m t : Nat) (i : Fin m) : Bool := w (t+i.val)

private theorem short_eq_traj (j n : Nat) : shortIter j n = trajectory j n := by
  induction j with
  | zero => rfl
  | succ j ih => rw [shortIter_next_block, ih]; rfl

/-- If every one of the first N+1 states fits in m bits, all corresponding length-m
factors of an injective orbit are distinct. Any dictionary containing them pays that size. -/
theorem factor_dictionary_size {n m N : Nat} (hinj : Function.Injective (fun i => trajectory i n))
    (height : ∀ i, i ≤ N → trajectory i n < 2^m) (D : List (Fin m → Bool))
    (cover : ∀ i, i ≤ N → factorAt (fun j => bit j n) m i ∈ D) :
    N+1 ≤ D.length := by
  let f (i : Fin (N+1)) := factorAt (fun j => bit j n) m i.val
  have hf : Function.Injective f := by
    intro i j he
    let r (k : Fin (N+1)) : Fin (2^m) := ⟨trajectory k.val n, height _ (by omega)⟩
    have hQ : Q m (r i) = Q m (r j) := by
      funext k
      have eq := congrFun he k
      change bit (i.val+k.val) n = bit (j.val+k.val) n at eq
      change bit k.val (trajectory i.val n) = bit k.val (trajectory j.val n)
      simpa only [bit, trajectory_add i.val, trajectory_add j.val] using eq
    exact Fin.ext (hinj (congrArg Fin.val ((ParityBijection m).1 hQ)))
  have hnd : (List.ofFn f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    simp only [List.getElem_ofFn] at he
    have eq : i = j := congrArg Fin.val (hf he)
    omega
  have hsub : List.ofFn f ⊆ D := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact cover _ (by have := i.isLt; omega)
  simpa using hnd.length_le_of_subset hsub

theorem factor_dictionary_growth {n m N : Nat} (hinj : Function.Injective (fun i => trajectory i n))
    (h : 3^N * (n+1) ≤ 2^(m+N)) (D : List (Fin m → Bool))
    (cover : ∀ i, i ≤ N → factorAt (fun j => bit j n) m i ∈ D) :
    N+1 ≤ D.length := by
  apply factor_dictionary_size hinj _ D cover
  intro i hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hb := shiftedHeight_bound i n
  rw [short_eq_traj] at hb
  have hmul := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d) hb
  have he : 2^(i+d)*(trajectory i n+1) ≤ 3^(i+d)*(n+1) := by
    simpa only [Nat.pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
  have hh := Nat.le_trans he h
  rw [Nat.pow_add 2 m, Nat.mul_comm (2^m)] at hh
  have := Nat.le_of_mul_le_mul_left hh (Nat.two_pow_pos _)
  omega

/-- In particular, every Sturmian word (m+1 factors) and every word with at most
m+K factors at every length is excluded as the itinerary of an escaping natural. -/
theorem no_escape_additive_complexity (n K : Nat)
    (small : ∀ m, ∃ D : List (Fin m → Bool), D.length ≤ m+K ∧
      ∀ i, factorAt (fun j => bit j n) m i ∈ D) : ¬ Escapes n := by
  intro he
  obtain ⟨m,hm⟩ := ratio_constant (a := 3) (b := 4) (by decide) (by decide) (3^K*(n+1))
  obtain ⟨D,hl,hD⟩ := small m
  have hh : 3^(m+K)*(n+1) ≤ 2^(m+(m+K)) := by
    calc
      _ = (3^K*(n+1))*3^m := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 4^m := Nat.le_of_lt hm
      _ = 2^(m+m) := by rw [← Nat.two_mul, Nat.pow_mul]
      _ ≤ 2^(m+(m+K)) := Nat.pow_le_pow_right (by decide) (by omega)
  have := factor_dictionary_growth (esc_injective he) hh D (fun i _ => hD i)
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## Delayed squares with a four-step height bound -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdversarialBarriers

/-- At least one even input in each aligned block of four compressed steps. -/
def CappedFours (n : Nat) : Prop :=
  ∀ k, ∃ u : List Bool, u.length = 4 ∧ u.count true ≤ 3 ∧ BlockAt n (4*k) u

private theorem block_coefficient_cap (u : List Bool) :
    ghostMul u ≤ 3 ^ u.length ∧ ghostSum u + 2 ^ u.length ≤ 3 ^ u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    cases b <;> simp only [ghostMul, ghostSum, List.length_cons, Nat.pow_succ] <;> omega

/-- The maximal slope per four-block is 27/16; a common shift of 6 absorbs all offsets. -/
theorem cappedFours_height {n : Nat} (hc : CappedFours n) (j : Nat) :
    16^j * (shortIter (4*j) n + 6) ≤ 27^j * (n + 6) := by
  induction j with
  | zero => simp [shortIter]
  | succ j ih =>
    obtain ⟨u,hl,ho,hb⟩ := hc j
    have ha : ghostMul u ≤ 27 := by
      rw [ghostMul_eq]; exact Nat.pow_le_pow_right (by decide) ho
    have ha' := Nat.mul_le_mul_right (shortIter (4*j) n) ha
    have hC := (block_coefficient_cap u).2
    have he := blockAffine hb
    rw [hl] at he hC
    have hstep : 16 * (shortIter (4*j+4) n + 6) ≤ 27 * (shortIter (4*j) n + 6) := by
      omega
    rw [Nat.mul_succ 4 j, Nat.pow_succ 16 j, Nat.pow_succ 27 j, Nat.mul_assoc]
    calc
      _ ≤ _ := Nat.mul_le_mul_left (16^j) hstep
      _ = 27 * (16^j * (shortIter (4*j) n + 6)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 27 ih
      _ = _ := by ac_rfl

private theorem cappedFours_height_two {n : Nat} (hc : CappedFours n) (j : Nat) :
    shortIter (4*j) n + 6 ≤ 2^j * (n + 6) := by
  have h := cappedFours_height hc j
  have hp : 27^j ≤ 32^j := Nat.pow_le_pow_left (by decide) _
  have h₁ := Nat.le_trans h (Nat.mul_le_mul_right (n + 6) hp)
  have he : (32 : Nat)^j = 16^j * 2^j := Nat.mul_pow 16 2 j
  rw [he, Nat.mul_assoc] at h₁
  exact Nat.le_of_mul_le_mul_left h₁ (Nat.pow_pos (by decide))

/-- For an aligned square beginning one root-length from time zero, a large root
forces a genuine return. The two occurrences need not start at a fixed time. -/
theorem cappedFours_delayedSquare_returns {n j : Nat} {u : List Bool}
    (hc : CappedFours n) (hl : u.length = 4*j) (hr : RepeatsAt n (4*j) u 2)
    (hp : n + 6 < 4^j) : shortIter (8*j) n = shortIter (4*j) n := by
  apply Classical.byContradiction
  intro hne
  have he : 4*j+4*j = 8*j := by omega
  have h₀ : BlockAt n (4*j) u := by simpa using hr 0 (by decide)
  have h₁ : BlockAt n (4*j+4*j) u := by simpa [hl] using hr 1 (by decide)
  have hs := sameBlock_spacing h₀ h₁ (he ▸ hne)
  rw [hl, he] at hs
  have hx := cappedFours_height_two hc j
  have hy := cappedFours_height_two hc (2*j)
  rw [← Nat.mul_assoc, Nat.pow_mul] at hy
  change shortIter (8*j) n + 6 ≤ 4^j * (n+6) at hy
  have hpow := Nat.mul_le_mul_right (n+6) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
  have hmax : max (shortIter (4*j) n) (shortIter (8*j) n) ≤ 4^j * (n+6) :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hb := Nat.le_trans hs (Nat.le_trans (Nat.sub_le ..) hmax)
  have he' : (2:Nat)^(4*j) = 4^j * 4^j := by rw [Nat.pow_mul, ← Nat.mul_pow]
  rw [he'] at hb
  have := Nat.le_of_mul_le_mul_left hb (Nat.pow_pos (by decide))
  omega

/-- An injective orbit with a capped four-letter coding cannot have these delayed
squares at unbounded scales. This applies to the uniform tilted Thue–Morse coding. -/
theorem no_injective_cappedFours_delayedSquares {n : Nat}
    (hinj : Function.Injective (fun k => shortIter k n)) (hc : CappedFours n) :
    ¬ ∀ K, ∃ (j : Nat) (u : List Bool),
      K < j ∧ u.length = 4*j ∧ RepeatsAt n (4*j) u 2 := by
  intro hh
  obtain ⟨j,u,hj,hl,hr⟩ := hh (n+6)
  have hh := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := j))
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
  have := hinj (cappedFours_delayedSquare_returns hc hl hr (by omega))
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## The tilted Thue–Morse word -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdversarialBarriers

/-- μ(0)=01, μ(1)=10 iterated k times from b, then coded by 0↦1101 and 1↦1110. -/
def codedTM : Nat → Bool → List Bool
  | 0, false => [true,true,false,true]
  | 0, true => [true,true,true,false]
  | k+1, b => codedTM k b ++ codedTM k (!b)

private theorem codedTM_counts (k : Nat) (b : Bool) :
    (codedTM k b).length = 4 * 2^k ∧ (codedTM k b).count true = 3 * 2^k := by
  induction k generalizing b with
  | zero => cases b <;> decide
  | succ k ih =>
    simp only [codedTM, List.length_append, List.count_append, (ih b).1, (ih (!b)).1,
      (ih b).2, (ih (!b)).2, Nat.pow_succ]
    omega

private theorem blockAt_append {n t : Nat} {a b : List Bool} (h : BlockAt n t (a ++ b)) :
    BlockAt n t a ∧ BlockAt n (t+a.length) b := by
  constructor
  · intro i
    have ha := h ⟨i.val, by simp; omega⟩
    simpa [List.getElem_append_left i.isLt] using ha
  · intro i
    have hb := h ⟨a.length + i.val, by simp⟩
    simpa [List.getElem_append_right (by omega : a.length ≤ a.length + i.val),
      Nat.add_assoc] using hb

private theorem codedTM_leaf {n t j : Nat} {k : Nat} {b : Bool}
    (h : BlockAt n t (codedTM k b)) (hj : j < 2^k) :
    ∃ c : Bool, BlockAt n (t+4*j) (codedTM 0 c) := by
  induction k generalizing t j b with
  | zero =>
    have : j = 0 := by simpa using hj
    exact ⟨b, by simpa [this] using h⟩
  | succ k ih =>
    obtain ⟨ha,hb⟩ := blockAt_append h
    by_cases hj' : j < 2^k
    · exact ih ha hj'
    · have hj'' : j-2^k < 2^k := by rw [Nat.pow_succ] at hj; omega
      obtain ⟨c,hc⟩ := ih hb hj''
      rw [(codedTM_counts k b).1] at hc
      exact ⟨c, (by rwa [show t+4*2^k+4*(j-2^k) = t+4*j by omega] at hc)⟩

/-- The exact high-density, aperiodic Thue–Morse coding in the experiment has no
ordinary natural lift, including starts that would be eventually periodic. -/
theorem noNatural_codedThueMorse (n : Nat) : ¬ ∀ k, BlockAt n 0 (codedTM k false) := by
  intro h
  have hc : CappedFours n := by
    intro j
    obtain ⟨c,hc⟩ := codedTM_leaf (h j) (Nat.lt_two_pow_self (n := j))
    exact ⟨_, (codedTM_counts 0 c).1, (by rw [(codedTM_counts 0 c).2]; decide), by simpa using hc⟩
  let k := n+6
  let j := 2^k
  let u := codedTM k true
  have hu := codedTM_counts k true
  have hlen : u.length = 4*j := hu.1
  have hp : n + 6 < 4^j := by
    have h₁ : n+6 < j := Nat.lt_two_pow_self (n := k)
    exact Nat.lt_trans h₁ (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := j))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j))
  have ht := blockAt_append (h (k+2))
  have hfirst := (blockAt_append ht.1).2
  have hsecond := (blockAt_append ht.2).1
  simp only [Bool.not_false, Nat.zero_add, (codedTM_counts k false).1] at hfirst
  simp only [Bool.not_false, Nat.zero_add, (codedTM_counts (k+1) false).1, Nat.pow_succ] at hsecond
  have hrep : RepeatsAt n (4*j) u 2 := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa [u, j] using hfirst
    · rw [Nat.mul_one, hlen]
      change BlockAt n (4*2^k+4*2^k) (codedTM k true)
      rwa [show 4*2^k+4*2^k = 4*(2^k*2) by omega]
  have hret := cappedFours_delayedSquare_returns hc hlen hrep hp
  have he := blockAffine (hrep 0 (by decide))
  simp only [Nat.mul_zero, Nat.add_zero] at he
  rw [hlen, show 4*j+4*j = 8*j by omega, hret] at he
  have hex : 2^(4*j) < ghostMul u := by
    rw [ghostMul_eq, hu.2, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 16 < 27) (by dsimp [j]; exact Nat.ne_of_gt (Nat.two_pow_pos _))
  have hh := Nat.mul_le_mul_right (shortIter (4*j) n) (Nat.le_of_lt hex)
  have hs := blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hex)
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## Critical-density multiplier fluctuations -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral

/-- An injective positive orbit must produce large homogeneous multipliers, even when
its limiting odd density is exactly critical. A spike is forced in each finite window. -/
theorem multiplier_spike {n : Nat} (hn : 0 < n)
    (hinj : Function.Injective (fun i => trajectory i n)) (M : Nat) :
    ∃ j, j ≤ M ∧ (2^j*(M+1))^3 * 2 ≤ (3^oddCount j n * n)^3 * (3*M+2) := by
  have large : ∃ j, j ≤ M ∧ M+1 ≤ trajectory j n := by
    apply Classical.byContradiction
    intro h
    let f (i : Fin (M+1)) := trajectory i.val n - 1
    have nd : (List.ofFn f).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij eq
      simp only [List.getElem_ofFn] at eq
      change trajectory i n - 1 = trajectory j n - 1 at eq
      have hi' := trajectory_positive hn i
      have hj' := trajectory_positive hn j
      have := hinj (show trajectory i n = trajectory j n by omega)
      omega
    have sub : List.ofFn f ⊆ List.range M := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hx
      apply List.mem_range.2
      have hle : i.val ≤ M := by have := i.isLt; omega
      have hlt := Nat.lt_of_not_ge (fun H => h ⟨i.val,hle,H⟩)
      have hp := trajectory_positive hn i.val
      dsimp [f]
      omega
    have impossible := nd.length_le_of_subset sub
    simp at impossible
    omega
  obtain ⟨j,hj,hl⟩ := large
  refine ⟨j,hj,?_⟩
  have h := (distinct_product_bounds hn hinj j).2
  have hcount := esc_count_le j n
  exact Nat.le_trans
    (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) _))
    (Nat.le_trans h (Nat.mul_le_mul_left _ (by omega)))

theorem escape_unbounded_multiplier {n : Nat} (hn : 0 < n) (he : Escapes n) (B : Nat) :
    ∃ j, B * 2^j < 3^(oddCount j n) := by
  let P := (B*n)^3
  let M := 3*P+2
  obtain ⟨j,_,hs⟩ := multiplier_spike hn (esc_injective he) M
  refine ⟨j,?_⟩
  apply Nat.lt_of_not_ge
  intro hb
  have h := Nat.mul_le_mul_right (3*M+2) (Nat.pow_le_pow_left (Nat.mul_le_mul_right n hb) 3)
  have cc : (B * 2^j * n)^3 * (3*M+2) = (2^j)^3 * (P*(3*M+2)) := by
    rw [show B*2^j*n = 2^j*(B*n) by ac_rfl, Nat.mul_pow, Nat.mul_assoc]
  rw [cc] at h
  rw [Nat.mul_pow, Nat.mul_assoc] at hs
  have hlow := Nat.le_of_mul_le_mul_left (Nat.le_trans hs h) (Nat.pow_pos (Nat.two_pow_pos _))
  have h₁ : P ≤ M := by dsimp [M]; omega
  have h₂ : 3*M+2 ≤ (M+1)^2 := by dsimp [M]; grind
  have hhi := Nat.mul_le_mul h₁ h₂
  have strict : M*(M+1)^2 < (M+1)^3*2 := by
    calc
      _ < (M+1)*(M+1)^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M)
        (Nat.pow_pos (Nat.zero_lt_succ M))
      _ = (M+1)^3 := by rw [Nat.pow_succ (M+1) 2, Nat.mul_comm]
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by decide)
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## Complementary substitutions with equal multipliers -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdversarialBarriers

/-- The affine numerator of chronological concatenation. -/
theorem concatenation_coefficients (u v : List Bool) :
    ghostMul (u++v) = ghostMul u * ghostMul v ∧
    ghostSum (u++v) = ghostMul v * ghostSum u + 2^u.length * ghostSum v := by
  induction u with
  | nil => simp [ghostMul, ghostSum]
  | cons e u ih =>
    cases e <;> simp only [List.cons_append, List.length_cons, ghostMul, ghostSum,
      ih.1, ih.2, Nat.pow_succ] <;> constructor <;> grind

/-- Complementary doubling of two chronological codewords. -/
def complementaryPair (u v : List Bool) : Nat → List Bool × List Bool
  | 0 => (u,v)
  | k+1 => let p := complementaryPair u v k; (p.1++p.2, p.2++p.1)

/-- At every level the sum of the offsets and the slope gap have the same
factor g. Their ratio is fixed by the initial pair. -/
theorem complementary_invariant {u v : List Bool} (hl : v.length = u.length)
    (hm : ghostMul v = ghostMul u) (he : 2^u.length < ghostMul u) (k : Nat) :
    let p := complementaryPair u v k
    p.1.length = u.length * 2^k ∧ p.2.length = p.1.length ∧
    ghostMul p.1 = (ghostMul u)^(2^k) ∧ ghostMul p.2 = ghostMul p.1 ∧
    ∃ g, 0 < g ∧ ghostMul p.1 = 2^p.1.length + g * blockDelta u ∧
      ghostSum p.1 + ghostSum p.2 = g * (ghostSum u + ghostSum v) := by
  induction k with
  | zero =>
    simp only [complementaryPair, Nat.pow_zero, Nat.pow_one, Nat.mul_one, hl, hm, true_and]
    exact ⟨1, by decide, by unfold blockDelta; omega, by simp⟩
  | succ k ih =>
    let P := (complementaryPair u v k).1
    let Q := (complementaryPair u v k).2
    let M := ghostMul P
    let H := 2^P.length
    let I := ghostSum u + ghostSum v
    let D := blockDelta u
    obtain ⟨hL,hQ,hM,hN,g,hg,hd,hc⟩ := ih
    change P.length = u.length * 2^k at hL
    change Q.length = P.length at hQ
    change M = (ghostMul u)^(2^k) at hM
    change ghostMul Q = M at hN
    change M = H + g*D at hd
    change ghostSum P + ghostSum Q = g*I at hc
    change (P++Q).length = _ ∧ (Q++P).length = (P++Q).length ∧
      ghostMul (P++Q) = _ ∧ ghostMul (Q++P) = ghostMul (P++Q) ∧ ∃ _, _
    have hPQ := concatenation_coefficients P Q
    have hQP := concatenation_coefficients Q P
    have hlen : 2^(P++Q).length = H*H := by rw [List.length_append,hQ,Nat.pow_add]
    have hs₁ : ghostSum (P++Q) = M * ghostSum P + H * ghostSum Q := by
      simpa only [hN] using hPQ.2
    have hs₂ : ghostSum (Q++P) = M * ghostSum Q + H * ghostSum P := by
      simpa only [hQ] using hQP.2
    have hm₁ : ghostMul (P++Q) = M*M := by simpa only [hN] using hPQ.1
    have hm₂ : ghostMul (Q++P) = M*M := by simpa only [hN] using hQP.1
    refine ⟨?_, by simp [List.length_append,hQ], ?_, hm₂.trans hm₁.symm,
      (M+H)*g, ?_, ?_, ?_⟩
    · rw [List.length_append,hQ,hL,Nat.pow_succ]
      grind
    · rw [hm₁,hM,Nat.pow_succ 2,Nat.pow_mul]; simp [Nat.pow_succ]
    · have hH : 0 < H := Nat.two_pow_pos _
      exact Nat.mul_pos (by omega) hg
    · change ghostMul (P++Q) = 2^(P++Q).length + ((M+H)*g)*D
      rw [hm₁, hlen]
      change M*M = H*H + ((M+H)*g)*D
      grind
    · change ghostSum (P++Q) + ghostSum (Q++P) = (M+H)*g*I
      rw [hs₁,hs₂]
      change M*ghostSum P+H*ghostSum Q+(M*ghostSum Q+H*ghostSum P) = (M+H)*g*I
      grind

/-- After one doubling the affine gap and offset have representatives of size O(M)
instead of O(M²), with constants depending only on the starting pair. -/
theorem complementary_reduction {P Q : List Bool} {g D I : Nat}
    (hl : Q.length = P.length) (hm : ghostMul Q = ghostMul P)
    (hd : ghostMul P = 2^P.length + g*D) (hc : ghostSum P + ghostSum Q = g*I) :
    let M := ghostMul P
    let H := 2^P.length
    blockDelta (P++Q) = g * (D*(M+H)) ∧
    ghostSum (P++Q) = g * (D*ghostSum P+H*I) ∧
    D*ghostSum P+H*I ≤ M*I := by
  dsimp only
  have h₁ := (concatenation_coefficients P Q).1
  have h₂ := (concatenation_coefficients P Q).2
  rw [hm] at h₁ h₂
  constructor
  · unfold blockDelta
    rw [h₁,List.length_append,hl,Nat.pow_add]
    have he : ghostMul P * ghostMul P = 2^P.length * 2^P.length + g*(D*(ghostMul P+2^P.length)) := by
      grind
    omega
  constructor
  · rw [h₂]
    grind
  · have hs : D*ghostSum P ≤ D*(g*I) :=
      Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ D*(g*I)+2^P.length*I := Nat.add_le_add_right hs _
      _ = _ := by rw [hd,Nat.add_mul]; ac_rfl

/-- A positive cylinder inequality for each doubled prefix. The exponential on
the right only involves the previous half-word multiplier. -/
theorem complementary_prefix_bound {n t k : Nat} {u v : List Bool} (hl : v.length = u.length)
    (hm : ghostMul v = ghostMul u) (he : 2^u.length < ghostMul u)
    (prefixAt : BlockAt n t (complementaryPair u v (k+1)).1) :
    (4^u.length)^(2^k) ≤
      (2 * blockDelta u * shortIter t n + (ghostSum u + ghostSum v)) * (ghostMul u)^(2^k) := by
  let P := (complementaryPair u v k).1
  let Q := (complementaryPair u v k).2
  let M := ghostMul P
  let H := 2^P.length
  let I := ghostSum u + ghostSum v
  let D := blockDelta u
  let x := shortIter t n
  obtain ⟨hL,hQ,hM,hN,g,hg,hd,hc⟩ := complementary_invariant hl hm he k
  change P.length = u.length * 2^k at hL
  change Q.length = P.length at hQ
  change M = (ghostMul u)^(2^k) at hM
  change ghostMul Q = M at hN
  change M = H + g*D at hd
  change ghostSum P + ghostSum Q = g*I at hc
  have hD : 0 < D := by dsimp [D,blockDelta]; omega
  have hex : H < M := by have := Nat.mul_pos hg hD; omega
  have hdouble : 2^(P++Q).length = H*H := by rw [List.length_append,hQ,Nat.pow_add]
  have hMdouble : ghostMul (P++Q) = M*M := by simpa only [hN] using (concatenation_coefficients P Q).1
  have hex2 : 2^(P++Q).length < ghostMul (P++Q) := by
    rw [hdouble,hMdouble]
    simpa [Nat.pow_succ] using Nat.pow_lt_pow_left hex (by decide : 2 ≠ 0)
  obtain ⟨hd',hc',hb⟩ := complementary_reduction hQ hN hd hc
  have hr : RepeatsAt n t (P++Q) 1 := by
    intro j hj
    have : j = 0 := by omega
    rw [this,Nat.mul_zero,Nat.add_zero]
    change BlockAt n t (P++Q) at prefixAt
    exact prefixAt
  have hpos : 0 < D * ghostSum P + H*I := by
    have ho := blockOffset_pos (u := P)
      (Nat.lt_of_le_of_lt (Nat.two_pow_pos P.length) hex)
    have := Nat.mul_pos hD ho
    omega
  have hh := Nat.le_of_dvd (show 0 < D*(M+H)*x + (D*ghostSum P + H*I) by omega)
    (expandingBlock_reduced_dvd hex2 hr hd' hc')
  simp only [Nat.mul_one,hdouble] at hh
  change D*ghostSum P+H*I ≤ M*I at hb
  have hceil : D*(M+H)*x ≤ D*(M+M)*x := Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_lt hex) _))
  have hlength : H*H = (4^u.length)^(2^k) := by
    rw [← Nat.pow_mul, ← hL]
    exact (Nat.mul_pow 2 2 P.length).symm
  rw [← hlength, ← hM]
  change H*H ≤ (2*D*x+I)*M
  calc
    _ ≤ _ := hh
    _ ≤ D*(M+M)*x + M*I := Nat.add_le_add hceil hb
    _ = _ := by grind

/-- No natural orbit contains all prefixes of an equal-length, equal-weight
expanding complementary substitution, even after a fixed transient. -/
theorem no_natural_complementary_substitution {u v : List Bool} (hl : v.length = u.length)
    (hm : ghostMul v = ghostMul u) (he : 2^u.length < ghostMul u) (n t : Nat) :
    ¬ ∀ k, BlockAt n t (complementaryPair u v k).1 := by
  let M := ghostMul u
  let B := 4^u.length
  let c := 2*blockDelta u*shortIter t n+(ghostSum u+ghostSum v)
  have h₀ : 0 < u.length := by cases u <;> simp_all [ghostMul]
  have hg : M < B := by
    dsimp [M,B]
    rw [ghostMul_eq]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (List.count_le_length ..))
      (Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega))
  have hM : 0 < M := Nat.lt_trans (Nat.two_pow_pos _) he
  obtain ⟨j,hj⟩ := ratio_constant hM hg c
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_two_pow_self (n := j)))
  have hbig : c*M^(2^j) < B^(2^j) := by
    rw [hd,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos hM))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hg) d))
  intro h
  exact (Nat.not_lt_of_ge (complementary_prefix_bound hl hm he (h (j+1)))) hbig

end Collatz.Wave2.EscapeObstruction

/-! ## The converse multiplier criterion -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral
open Collatz.Wave1.AdversarialBarriers (shiftedHeight_bound)

/-- On a positive integer it suffices to detect arbitrarily large homogeneous multipliers.
This weaker-looking, one-subsequence test is equivalent to escape. -/
theorem escapes_iff_unbounded_multiplier {n : Nat} (hn : 0 < n) :
    Escapes n ↔ ∀ B, ∃ j, B * 2^j < 3^(oddCount j n) := by
  refine ⟨escape_unbounded_multiplier hn, ?_⟩
  intro hu
  apply esc_of_injective hn
  suffices h : ∀ i j, i < j → trajectory i n ≠ trajectory j n by
    intro i j he
    rcases Nat.lt_trichotomy i j with hi | hi | hi
    · exact False.elim (h i j hi he)
    · exact hi
    · exact False.elim (h j i hi he.symm)
  intro i j hlt he
  let B := 3^j*(n+1)
  have bounded (m : Nat) : trajectory m n ≤ B := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < j
      · have hs := shiftedHeight_bound m n
        rw [short_eq_traj] at hs
        have hl := Nat.le_mul_of_pos_left (trajectory m n + 1) (Nat.two_pow_pos m)
        have hu := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt hm))
        exact Nat.le_trans (by omega) (Nat.le_trans hs hu)
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
        rw [trajectory_add, ← he, ← trajectory_add]
        exact ih (i+d) (by omega)
  obtain ⟨k,hk⟩ := hu B
  have h₁ := Nat.le_mul_of_pos_right (3^oddCount k n) hn
  have h₂ : 3^oddCount k n * n ≤ 2^k * trajectory k n := by rw [affine_numerator]; omega
  have h₃ := Nat.mul_le_mul_left (2^k) (bounded k)
  rw [Nat.mul_comm B] at hk
  omega

end Collatz.Wave2.EscapeObstruction

/-! ## Word-level tests for jumps and bounded lifts -/

namespace Collatz.Wave2.EscapeObstruction
open Collatz.Wave1.AdelicSpectral
open Collatz.Wave1.AdversarialBarriers (ghostSum ghostMul shortIter)

/-- A computable comparison of two prefix lengths forces an actual lift jump between them.
The longer prefix need not contain any repetition. -/
theorem reduced_height_forces_jump (w : Nat → Bool) {s m g d c : Nat}
    (hs : s < m) (u : List Bool) (hlen : u.length = m)
    (hw : ∀ i : Fin u.length, u[i] = w i.val)
    (hex : 2^u.length < ghostMul u) (hd : blockDelta u = g*d) (hc : ghostSum u = g*c)
    (small : d*minimalLift w s+c < 2^m) :
    ∃ k, s ≤ k ∧ k < m ∧ minimalLift w k < minimalLift w (k+1) := by
  let r := minimalLift w m
  have hr : BlockAt r 0 u := by
    intro i
    rw [Nat.zero_add, short_eq_traj, hw]
    exact lift_spec w m ⟨i.val, hlen ▸ i.isLt⟩
  have rep : RepeatsAt r 0 u 1 := by
    intro j hj
    have : j = 0 := by omega
    simpa [this] using hr
  have dvd := expandingBlock_reduced_dvd hex rep hd hc
  simp only [hlen, Nat.mul_one, shortIter] at dvd
  have posC := blockOffset_pos (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hex)
  have hpos : 0 < c := by cases c <;> simp_all
  have le := Nat.le_of_dvd (show 0 < d*r+c by omega) dvd
  apply Classical.byContradiction
  intro hno
  have hflat (i : Nat) (hi : s+i ≤ m) : minimalLift w (s+i) ≤ minimalLift w s := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have hstep : minimalLift w (s+i+1) ≤ minimalLift w (s+i) :=
        Nat.le_of_not_gt fun H => hno ⟨s+i, by omega, by omega, H⟩
      exact Nat.le_trans hstep (ih (by omega))
  have halt := hflat (m-s) (by omega)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hs)] at halt
  have := Nat.mul_le_mul_left d halt
  change 2^m ≤ d*minimalLift w m+c at le
  omega

/-- Two necessary conditions on a *single* bounded-lift threshold word, concerning
critical fluctuations and the language of its factors. -/
theorem bounded_threshold_word_constraints (w : Nat → Bool) (ht : MeetsThreshold (wordOdds w))
    (hb : ∃ B, ∀ m, minimalLift w m ≤ B) :
    (∀ B, ∃ j, B*2^j < 3^(wordOdds w j)) ∧
    ∀ K, ¬ ∀ m, ∃ D : List (Fin m → Bool), D.length ≤ m+K ∧
      ∀ i, factorAt w m i ∈ D := by
  obtain ⟨n,hn,hword⟩ := (positive_word_iff w).2 ⟨hb,threshold_nonzero ht⟩
  rw [← funext hword, funext (wordOdds_itinerary n)] at ht ⊢
  have he := (escapes_iff_threshold hn).2 ht
  exact ⟨escape_unbounded_multiplier hn he,fun K h => no_escape_additive_complexity n K h he⟩

end Collatz.Wave2.EscapeObstruction

open Collatz.Wave2.EscapeObstruction

#print axioms minimalLift_eq_mod_iff
#print axioms minimalLift_compatible
#print axioms minimalLift_next
#print axioms natural_word_iff_bounded
#print axioms wordOdds_itinerary
#print axioms prehit_cube_bound
#print axioms shortInterval_stopping_bound
#print axioms shortIntervalMoment_implies_conjecture
#print axioms minimalLift_congruence
#print axioms escape_product_identity
#print axioms distinct_correction_bound
#print axioms distinct_product_bounds
#print axioms threshold_of_injective
#print axioms escapes_iff_threshold
#print axioms expandingBlock_identity
#print axioms expandingBlock_reduced_dvd
#print axioms expandingBlock_size
#print axioms expandingBlock_signed_fixedPoints
#print axioms expandingBlock_timing
#print axioms no_late_long_expanding_blocks
#print axioms no_expanding_periodic_tail
#print axioms no_small_height_expanding_prefixes
#print axioms sameBlock_spacing
#print axioms sameBlock_growth
#print axioms squarePrefix_size
#print axioms long_squarePrefix_returns
#print axioms expandingSquare_length
#print axioms escapes_iff_ordinary
#print axioms signed_expanding_phases
#print axioms escape_exists_iff_bounded_lift
#print axioms bounded_lift_iff_eventually_constant
#print axioms no_escape_iff_infinite_jumps
#print axioms factor_dictionary_size
#print axioms factor_dictionary_growth
#print axioms no_escape_additive_complexity
#print axioms cappedFours_height
#print axioms cappedFours_delayedSquare_returns
#print axioms no_injective_cappedFours_delayedSquares
#print axioms noNatural_codedThueMorse
#print axioms multiplier_spike
#print axioms escape_unbounded_multiplier
#print axioms concatenation_coefficients
#print axioms complementary_invariant
#print axioms complementary_reduction
#print axioms complementary_prefix_bound
#print axioms no_natural_complementary_substitution
#print axioms escapes_iff_unbounded_multiplier
#print axioms reduced_height_forces_jump
#print axioms bounded_threshold_word_constraints
