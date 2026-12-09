import Collatz.Wave5.CycleForcingAlgebraic

namespace Collatz.Wave6E.Slope

/-- Directed interval arithmetic, following the private Wave 5 lattice-gluing power bounds. -/
private def powerBounds (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (q,q)
  | n+1, k, s =>
    let (lo,hi) := powerBounds q n (k/2) (s/2)
    let a := 3^(k%2)
    let den := q*2^(s%2)
    (lo^2*a/den, hi^2*a/den+1)

private theorem square_bounds {q a b x y l u lo hi : ℕ} (hq : 0 < q)
    (left : lo*y ≤ q*x) (right : q*x ≤ hi*y)
    (down : l*(q*b) ≤ lo^2*a) (up : hi^2*a ≤ u*(q*b)) :
    l*(y^2*b) ≤ q*(x^2*a) ∧ q*(x^2*a) ≤ u*(y^2*b) := by
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hq
  · calc q*(l*(y^2*b)) = (l*(q*b))*y^2 := by ring
         _ ≤ (lo^2*a)*y^2 := Nat.mul_le_mul_right _ down
         _ = (lo*y)^2*a := by ring
         _ ≤ (q*x)^2*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left left _)
         _ = _ := by ring
  · calc q*(q*(x^2*a)) = (q*x)^2*a := by ring
         _ ≤ (hi*y)^2*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left right _)
         _ = (hi^2*a)*y^2 := by ring
         _ ≤ (u*(q*b))*y^2 := Nat.mul_le_mul_right _ up
         _ = _ := by ring

private theorem bounds_sound (q n k s : ℕ) (hq : 0 < q) (hk : k < 2^n) (hs : s < 2^n) :
    (powerBounds q n k s).1*2^s ≤ q*3^k ∧ q*3^k ≤ (powerBounds q n k s).2*2^s := by
  induction n generalizing k s with
  | zero =>
    have : k = 0 := by simpa using hk
    have : s = 0 := by simpa using hs
    simp [*, powerBounds]
  | succ n ih =>
    rw [pow_succ] at hk hs
    obtain ⟨hl,hu⟩ := ih (k/2) (s/2) (by omega) (by omega)
    have hden : 0 < q*2^(s%2) := by positivity
    have hsplit (a j : ℕ) : a^j = (a^(j/2))^2 * a^(j%2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h := square_bounds (a:=3^(k%2)) (b:=2^(s%2)) hq hl hu
      (Nat.div_mul_le_self _ _) (by
        rw [Nat.mul_comm _ (q*2^(s%2))]
        exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hden))
    rw [hsplit 2 s, hsplit 3 k]
    exact h

private theorem ratio_cert (q n k s m : ℕ) (hq : 0 < q) (hk : k < 2^n) (hs : s < 2^n)
    (ceil : (powerBounds q n k s).2 < q)
    (floor : q*m < (m+1)*(powerBounds q n k s).1) :
    3^k < 2^s ∧ m * 2^s < (m+1)*3^k := by
  have ⟨lo,hi⟩ := bounds_sound q n k s hq hk hs
  constructor
  · exact Nat.lt_of_mul_lt_mul_left (hi.trans_lt (Nat.mul_lt_mul_of_pos_right ceil (by positivity)))
  · apply Nat.lt_of_mul_lt_mul_left (a:=q)
    calc q*(m*2^s) = (q*m)*2^s := by ring
         _ < ((m+1)*(powerBounds q n k s).1)*2^s := Nat.mul_lt_mul_of_pos_right floor (by positivity)
         _ = (m+1)*((powerBounds q n k s).1*2^s) := by ring
         _ ≤ (m+1)*(q*3^k) := Nat.mul_le_mul_left _ lo
         _ = _ := by ring

private theorem as_gap {a b m : ℕ} (h : m*a < (m+1)*b) :
    (a-b)*m < b := by
  have hb : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at h
  rw [Nat.add_mul, Nat.one_mul] at h
  rw [Nat.sub_mul, Nat.mul_comm a, Nat.mul_comm b]
  omega

/-- The determinant of the 18-trillion-step base is positive and smaller
than one part in 2^46 of its power of three. The directed interval uses
45 squarings with 160-bit scale. -/
theorem target_gap :
    3^11571718688839 < (2:ℕ)^18340740190704 ∧
    (2^18340740190704 - 3^11571718688839)*2^46 < (3:ℕ)^11571718688839 := by
  obtain ⟨contract, bound⟩ := ratio_cert (2^160) 45 11571718688839 18340740190704
    (2^46) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨contract, as_gap bound⟩

end Collatz.Wave6E.Slope

/-! # Dyadic pruning and integer carries for twisted shortcut words -/

namespace Collatz.Wave6E.Compression

/-- Relative position of odd rank `i` after rotating to odd rank `o`. A common
translation of the signed displacements turns the band [-7,2] into Fin 10. -/
def rotatedRank (s k : ℕ) (shift : ℕ → Fin 10) (o i : ℕ) : ℕ :=
  (o+i)*s/k + (shift (o+i)).val - (o*s/k + (shift o).val)

/-- The chronological odd-position numerator, grouped into r successive lots of k odds. -/
def rotatedNumerator (s k : ℕ) (shift : ℕ → Fin 10) (o r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, (3^k)^(r-1-j) *
    ∑ a ∈ Finset.range k, 2^rotatedRank s k shift o (j*k+a) * 3^(k-1-a)

private theorem rank_band (s k : ℕ) (hk : 0 < k) (shift : ℕ → Fin 10) (o j a : ℕ) :
    j*s + a*s/k ≤ rotatedRank s k shift o (j*k+a) + 9 := by
  have h₁ : j*s + a*s/k ≤ (j*k+a)*s/k := by
    have hz : j*k*s/k = j*s := by rw [mul_right_comm j k s, Nat.mul_div_cancel _ hk]
    rw [← hz, Nat.add_mul]
    exact Nat.div_add_div_le_add_div
  have h₂ : o*s/k + (j*k+a)*s/k ≤ (o+(j*k+a))*s/k := by
    rw [Nat.add_mul o (j*k+a)]
    exact Nat.div_add_div_le_add_div
  have hb := (shift o).isLt
  unfold rotatedRank
  omega

private theorem rank_weight {s k : ℕ} (hk : 0 < k) (hbase : 3^k ≤ 2^s)
    (shift : ℕ → Fin 10) (o j a : ℕ) (ha : a < k) :
    (2^s)^j * 3^k ≤ 3072 * (2^rotatedRank s k shift o (j*k+a) * 3^(k-1-a)) := by
  have hround : a*s ≤ (a*s/k+1)*k := by
    have h := Nat.div_add_mod (a*s) k
    have h' := Nat.mod_lt (a*s) hk
    rw [Nat.add_mul, one_mul, Nat.mul_comm (a*s/k)]
    omega
  have hpow : 3^a ≤ 2^(a*s/k+1) := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    calc
      (3^a)^k = (3^k)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2^s)^a := Nat.pow_le_pow_left hbase _
      _ ≤ (2^(a*s/k+1))^k := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm s]
        exact Nat.pow_le_pow_right (by decide) hround
  have hpos := rank_band s k hk shift o j a
  have hpow' : (2^s)^j * 3^a ≤ 1024 * 2^rotatedRank s k shift o (j*k+a) := by
    calc
      _ ≤ (2^s)^j * 2^(a*s/k+1) := Nat.mul_le_mul_left _ hpow
      _ = 2^(j*s+(a*s/k+1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm s j]
      _ ≤ 2^(10+rotatedRank s k shift o (j*k+a)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; rfl
  calc
    _ = ((2^s)^j * 3^a) * (3^(k-1-a)*3) := by
      rw [← mul_assoc, mul_assoc ((2^s)^j), ← pow_add, mul_assoc, ← pow_succ,
        show a+(k-1-a)+1 = k by omega]
    _ ≤ _ := (Nat.mul_le_mul_right (3^(k-1-a)*3) hpow').trans_eq (by ring)

/-- At any cyclic odd origin and any number of preceding even halvings,
the exact phase numerator is at least the floor times its raw determinant. -/
theorem rotated_floor {s k F : ℕ} (hk : 0 < k) (hbase : 3^k ≤ 2^s)
    (hgap : F*3072*(2^s-3^k) ≤ k*3^k) (shift : ℕ → Fin 10) (o r halvings : ℕ) :
    F*((2^s)^r-(3^k)^r) ≤ 2^halvings * rotatedNumerator s k shift o r := by
  have hrow (j : ℕ) : k*((2^s)^j * 3^k) ≤
      3072 * ∑ a ∈ Finset.range k, 2^rotatedRank s k shift o (j*k+a) * 3^(k-1-a) := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.range k)
      (fun a ha => rank_weight hk hbase shift o j a (Finset.mem_range.mp ha))
  have hsum : F*((2^s)^r-(3^k)^r) ≤ rotatedNumerator s k shift o r := by
    apply Nat.le_of_mul_le_mul_left (c := 3072) _ (by decide)
    rw [← geom_sum₂_mul_of_ge hbase, rotatedNumerator, ← mul_assoc, ← mul_assoc (3072*F),
      mul_right_comm (3072*F), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ = (F*3072*(2^s-3^k)) * ((2^s)^j*(3^k)^(r-1-j)) := by ring
      _ ≤ (k*3^k) * ((2^s)^j*(3^k)^(r-1-j)) := Nat.mul_le_mul_right _ hgap
      _ = (3^k)^(r-1-j) * (k*((2^s)^j*3^k)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left ((3^k)^(r-1-j)) (hrow j)).trans_eq (by ring)
  exact hsum.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

private def pattern (p q u : Bool) (a : ℕ) : Fin 10 :=
  if a < 77 then
    ([7,7,6,7,6,9,8,7,9,8,9,8,8,8,7,7,6,6,5,4,5,5,7,7,6,6,5,5,4,5,5,4,4,4,4,3,2,3,2,
      2,1,2,1,0,0,0,3,2,1,2,3,5,4,3,3,3,4,5,5,4,3,5,5,5,4,4,4,6,6,6,6,6,6,6,5,5,6] :
      List (Fin 10)).getD a 7
  else if a = 130 then if p then 9 else 6
  else if a = 131 then 9
  else if a = 132 ∨ a = 133 then 8
  else if a = 137 ∧ q then 6
  else if a = 143 ∧ u then 8
  else 7

/-- The actual two- and three-period offset alphabets. Indexing is by global odd
rank. Consecutive blocks share the 77 early odd ranks and the three-slot patch. -/
def interlaceShift (g i : ℕ) : Fin 10 :=
  let block := i/11571718688839
  pattern (block % (g*1009) = 0) (block % (g*1013) = 1)
    (g = 3 ∧ block % (g*1019) = 2) (i%11571718688839)

private theorem initial_order : ∀ p q u : Bool, ∀ a : Fin 145,
    a.val*18340740190704/11571718688839 + (pattern p q u a.val).val <
      (a.val+1)*18340740190704/11571718688839 + (pattern p q u (a.val+1)).val := by
  decide +kernel

private theorem plain_rank (p q u : Bool) (a : ℕ) (ha : 144 ≤ a) : pattern p q u a = 7 := by
  simp [pattern, show ¬a<77 by omega, show a ≠ 130 by omega, show a ≠ 131 by omega,
    show a ≠ 132 by omega, show a ≠ 133 by omega, show a ≠ 137 by omega,
    show a ≠ 143 by omega]

private theorem lap_floor (i s k : ℕ) (hk : 0 < k) :
    i*s/k = i/k*s + (i%k)*s/k := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ hk, Nat.add_comm]

/-- Every edited rank is a distinct, chronological odd position, including block seams. -/
theorem interlace_rank_order (g i : ℕ) :
    i*18340740190704/11571718688839 + (interlaceShift g i).val <
      (i+1)*18340740190704/11571718688839 + (interlaceShift g (i+1)).val := by
  let k := 11571718688839
  let s := 18340740190704
  have hk : 0 < k := by decide
  change i*s/k+_ < (i+1)*s/k+_
  by_cases h : i%k < 145
  · have hn : (i+1)%k = i%k+1 := by dsimp [k] at *; omega
    have hq : (i+1)/k = i/k := by dsimp [k] at *; omega
    rw [lap_floor i s k hk, lap_floor (i+1) s k hk, hn, hq]
    unfold interlaceShift
    change i/k*s+i%k*s/k+(pattern _ _ _ (i%k)).val <
      i/k*s+(i%k+1)*s/k+(pattern _ _ _ ((i+1)%k)).val
    simp only [hn, show (i+1)/11571718688839 = i/11571718688839 from hq]
    simp only [Nat.add_assoc]
    exact Nat.add_lt_add_left (initial_order _ _ _ ⟨i%k,h⟩) _
  · have hp : interlaceShift g i = 7 :=
      plain_rank _ _ _ _ (show 144 ≤ i%k by omega)
    have hnext : (i+1)%k = 0 ∨ 144 ≤ (i+1)%k := by dsimp [k] at *; omega
    have hq : interlaceShift g (i+1) = 7 := by
      rcases hnext with hz | hz
      · unfold interlaceShift
        rw [show (i+1)%11571718688839 = 0 from hz]
        rfl
      · exact plain_rank _ _ _ _ hz
    rw [hp,hq]
    dsimp [s,k]
    omega

private theorem shift_period (g r i : ℕ) (hp : g*1009 ∣ r) (hq : g*1013 ∣ r)
    (hu : g = 3 → g*1019 ∣ r) :
    interlaceShift g (i+11571718688839*r) = interlaceShift g i := by
  have hmod (m : ℕ) (hm : m ∣ r) :
      (i/11571718688839+r)%m = (i/11571718688839)%m := by
    obtain ⟨b, rfl⟩ := hm
    exact Nat.add_mul_mod_self_left _ _ _
  simp only [interlaceShift, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 11571718688839), hmod _ hp, hmod _ hq]
  by_cases hg : g = 3
  · rw [hmod _ (hu hg)]
  · simp [hg]

private theorem rank_return (s k o r : ℕ) (hk : 0 < k) (shift : ℕ → Fin 10)
    (h : shift (o+k*r) = shift o) : rotatedRank s k shift o (k*r) = r*s := by
  unfold rotatedRank
  rw [h, Nat.add_mul o, Nat.mul_assoc k, Nat.add_mul_div_left _ _ hk]
  omega

/-- The two concrete circular rank sequences close after exactly the stated
total lengths (an exhibited return suffices for the height estimate). -/
theorem interlace_rank_returns (o : ℕ) :
    rotatedRank 18340740190704 11571718688839 (interlaceShift 2) o
      (11571718688839*(2*1009*1013)) = (2*1009*1013)*18340740190704 ∧
    rotatedRank 18340740190704 11571718688839 (interlaceShift 3) o
      (11571718688839*(3*1009*1013*1019)) = (3*1009*1013*1019)*18340740190704 := by
  constructor
  · apply rank_return _ _ _ _ (by decide)
    exact shift_period _ _ _ (by decide) (by decide) (by decide)
  · apply rank_return _ _ _ _ (by decide)
    exact shift_period _ _ _ (by decide) (by decide) (by decide)

private theorem from_gap {s k F b : ℕ} (hk : 0 < k) (hbase : 3^k ≤ 2^s)
    (gap : (2^s-3^k)*b ≤ 3^k) (budget : F*3072 ≤ k*b)
    (shift : ℕ → Fin 10) (o r h : ℕ) :
    F*((2^s)^r-(3^k)^r) ≤ 2^h * rotatedNumerator s k shift o r := by
  apply rotated_floor hk hbase
  calc
    _ ≤ (k*b)*(2^s-3^k) := Nat.mul_le_mul_right _ budget
    _ = k*((2^s-3^k)*b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left k gap

/-- The concrete astronomical numerator at every odd rotation, and its preceding
halvings, clears even 2^77 times the determinant. The two exhibited returns use
(g,r)=(2,2*1009*1013) and (3,3*1009*1013*1019). -/
theorem astronomical_all_phase_floor (g o r h : ℕ) :
    2^77 * (((2:ℕ)^18340740190704)^r - (3^11571718688839)^r) ≤
      2^h * rotatedNumerator 18340740190704 11571718688839 (interlaceShift g) o r :=
  from_gap (b := 2^46) (by decide) Slope.target_gap.1.le Slope.target_gap.2.le
    (by decide +kernel) _ _ _ _

end Collatz.Wave6E.Compression

namespace Collatz.Wave6E

open Collatz.Wave1.AdversarialBarriers Collatz.Wave5E

/-- The least nonnegative solution of the affine congruence for a chronological prefix. -/
def leastLift (w : List Bool) : ℕ :=
  (-(ghostSum w : ZMod (2 ^ w.length)) * (ghostMul w : ZMod (2 ^ w.length))⁻¹).val

private theorem slopeCoprime (w : List Bool) : (ghostMul w).Coprime (2 ^ w.length) := by
  rw [ghostMul_eq]
  exact Nat.Coprime.pow _ _ (by decide)

theorem least_lift_spec (w : List Bool) : leastLift w < 2 ^ w.length ∧
    2 ^ w.length ∣ ghostMul w * leastLift w + ghostSum w := by
  have hu := ZMod.coe_mul_inv_eq_one (ghostMul w) (slopeCoprime w)
  refine ⟨ZMod.val_lt _, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, leastLift, ZMod.natCast_zmod_val]
  linear_combination -(ghostSum w : ZMod (2 ^ w.length)) * hu

private theorem prefix_equation {w : List Bool} {x y : ℕ} (h : ghostTrace 1 w x y) :
    2 ^ w.length * y = ghostMul w * x + ghostSum w := by
  induction w generalizing x with
  | nil => simpa [ghostTrace, ghostMul, ghostSum] using h.symm
  | cons b w ih =>
    have he := ih h.2
    have hp := h.1
    cases b with
    | false =>
      change x % 2 = 0 at hp
      simp [ghostStep, hp] at he
      have ht : 2 * (x / 2) = x := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind
    | true =>
      change x % 2 = 1 at hp
      simp [ghostStep, hp] at he
      have ht : 2 * ((3*x+1)/2) = 3*x+1 := by omega
      simp only [List.length_cons, Nat.pow_succ, ghostMul, ghostSum]
      grind

/-- Every lift, including above the first dyadic period, forces exactly these parity bits. -/
theorem realizes_prefix_iff (w : List Bool) (x : ℕ) :
    (∃ y, ghostTrace 1 w x y) ↔ x % 2 ^ w.length = leastLift w := by
  obtain ⟨small, lift⟩ := least_lift_spec w
  constructor
  · rintro ⟨y, hy⟩
    have hx : 2 ^ w.length ∣ ghostMul w * x + ghostSum w := ⟨y, (prefix_equation hy).symm⟩
    have eqn := hx.modEq_zero_nat.trans lift.modEq_zero_nat.symm
    have he := Nat.ModEq.cancel_left_of_coprime (slopeCoprime w).symm
      (Nat.ModEq.add_right_cancel' (ghostSum w) eqn)
    exact Eq.trans he (Nat.mod_eq_of_lt small)
  · intro hx
    have h : x ≡ leastLift w [MOD 2 ^ w.length] := hx.trans (Nat.mod_eq_of_lt small).symm
    obtain ⟨y, hy⟩ := Nat.modEq_zero_iff_dvd.mp
      (((h.mul_left (ghostMul w)).add_right (ghostSum w)).trans lift.modEq_zero_nat)
    exact ⟨y, ghostTrace_of_equation _ 1 x y (by decide) (by simpa using hy.symm)⟩

/-- For U below the dyadic modulus the lift is the only possible start. P can test all
interior states, in addition to the inclusive starting window. -/
theorem prefix_window_iff (w : List Bool) (F U : ℕ) (P : ℕ → Prop) (short : U < 2 ^ w.length) :
    (∃ x y, F ≤ x ∧ x ≤ U ∧ ghostTrace 1 w x y ∧ P x) ↔
      F ≤ leastLift w ∧ leastLift w ≤ U ∧ P (leastLift w) := by
  constructor
  · rintro ⟨x, y, lo, hi, hw, hp⟩
    have h := (realizes_prefix_iff w x).mp ⟨y, hw⟩
    rw [Nat.mod_eq_of_lt (hi.trans_lt short)] at h
    exact h ▸ ⟨lo, hi, hp⟩
  · rintro ⟨lo, hi, hp⟩
    obtain ⟨y, hw⟩ := (realizes_prefix_iff w _).mpr (Nat.mod_eq_of_lt (hi.trans_lt short))
    exact ⟨_, y, lo, hi, hw, hp⟩

/-- The verified descent range is a parameter. Its computational verification is external. -/
def VerifiedFloor (F : ℕ) : Prop := ∀ n, 0 < n → n < F → ∃ j, iter j n = 1

private theorem iter_join (i j x : ℕ) : iter (i+j) x = iter j (iter i x) := by
  induction i generalizing x with
  | zero => simp [iter]
  | succ i ih => simp [Nat.succ_add, iter, ih]

private theorem one_orbit (j : ℕ) : iter j 1 = 1 ∨ iter j 1 = 2 ∨ iter j 1 = 4 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [iter_join j 1]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem iter_positive (j x : ℕ) (hx : 0 < x) : 0 < iter j x := by
  induction j generalizing x with
  | zero => exact hx
  | succ j ih => apply ih; unfold step; split <;> omega

/-- A periodic positive raw orbit entering a verified floor belongs to the trivial cycle.
There is no restriction on the phase or on which parity the dropped state has. -/
theorem orbit_drops_below_floor_kills_cycle {F x p : ℕ} (floor : VerifiedFloor F) (hx : 0 < x)
    (hp : 0 < p) (hret : iter p x = x) (j : ℕ) (drop : iter j x < F) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  obtain ⟨k, hk⟩ := floor _ (iter_positive j x hx) drop
  have hits : iter (j+k) x = 1 := by rw [iter_join, hk]
  have ret (a : ℕ) : iter (a*p) x = x := by
    induction a with
    | zero => simp [iter]
    | succ a ih => rw [Nat.succ_mul, iter_join, ih, hret]
  let t := j+k
  have le : t ≤ t*p := Nat.le_mul_of_pos_right _ hp
  have back := ret t
  rw [← Nat.add_sub_of_le le, iter_join, hits] at back
  simpa only [back] using one_orbit (t*p-t)

private theorem short_raw (n : ℕ) (x : ℕ) : ∃ t, iter t x = (ghostStep 1)^[n] x := by
  induction n generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (ghostStep 1 x)
    rw [Function.iterate_succ_apply]
    by_cases he : x % 2 = 0
    · exact ⟨t+1, by simpa [iter, ghostStep, step, he] using ht⟩
    · have he' : (3*x+1)%2 = 0 := by omega
      exact ⟨(t+1)+1, by simpa [iter, ghostStep, step, he, he'] using ht⟩

/-- A tested shortcut drop excludes every positive return time at a nontrivial raw start. -/
theorem shortcut_drop_excludes_return {F x : ℕ} (floor : VerifiedFloor F) (hx : 0 < x)
    (nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) (j : ℕ) (drop : (ghostStep 1)^[j] x < F) :
    ∀ p, 0 < p → iter p x ≠ x := by
  obtain ⟨t, ht⟩ := short_raw j x
  intro p hp ret
  exact nontriv (orbit_drops_below_floor_kills_cycle floor hx hp ret t (ht ▸ drop))

private theorem affine_carries {A B : ℤ} (cop : IsCoprime A B) (hb : B ≠ 0)
    (F : ℕ → ℤ) (r : ℕ) (x y : ℤ) :
    A^r*y = B^r*x + blockTotal A B F r ↔
    ∃ c : ℕ → ℤ, c 0 = x ∧ c r = y ∧ ∀ i < r, A*c (i+1) = B*c i + F i := by
  induction r generalizing y with
  | zero =>
    simp only [pow_zero, one_mul, blockTotal, add_zero, Nat.not_lt_zero, false_implies,
      implies_true, and_true]
    exact ⟨fun h => ⟨fun _ => x, rfl, h.symm⟩, fun ⟨_, h, g⟩ => g.symm.trans h⟩
  | succ r ih =>
    constructor
    · intro he
      rw [pow_succ, pow_succ, blockTotal] at he
      have hd : B ∣ A^r*(A*y-F r) := by
        refine ⟨B^r*x+blockTotal A B F r, ?_⟩
        linear_combination he
      obtain ⟨z, hz⟩ := cop.symm.pow_right.dvd_of_dvd_mul_left hd
      have rest : A^r*z = B^r*x + blockTotal A B F r := by
        apply mul_left_cancel₀ hb (a := B)
        linear_combination he - A^r * hz
      obtain ⟨c, h0, hr, hs⟩ := (ih z).mp rest
      let c' := fun i => if i = r+1 then y else c i
      refine ⟨c', by simpa only [c', Nat.zero_ne_add_one, ite_false] using h0, by simp [c'], ?_⟩
      intro i hi
      by_cases eq : i = r
      · subst i; simp only [c', ite_true, Nat.left_eq_add, Nat.reduceEqDiff, ite_false, hr]; omega
      · simpa only [c', ite_eq_right (show i+1 ≠ r+1 by omega), ite_eq_right (show i ≠ r+1 by omega)]
          using hs i (by omega)
    · rintro ⟨c, h0, hr, hs⟩
      have h := (ih (c r)).mpr ⟨c, h0, rfl, fun i hi => hs i (by omega)⟩
      have last := hs r (by omega)
      rw [hr] at last
      rw [pow_succ, pow_succ, blockTotal]
      linear_combination B*h + A^r*last

/-- Clearing the repetition cofactor is equivalent to an integer average t and an
integer carry excursion whose two endpoints are zero. -/
theorem repetition_carry_iff {A B : ℤ} (cop : IsCoprime A B) (hb : B ≠ 0)
    (δ : ℕ → ℤ) (r : ℕ) (t : ℤ) :
    blockTotal A B δ r = repetitionFactor A B r * t ↔
      ∃ c : ℕ → ℤ, c 0 = 0 ∧ c r = 0 ∧
        ∀ i < r, A*c (i+1) = B*c i + (δ i-t) := by
  rw [← affine_carries cop hb]
  have h := twisted_repetition_identity A B t (fun i => δ i-t) r
  simp only [add_sub_cancel] at h
  simp only [mul_zero, zero_add]
  constructor <;> intro ht <;> linarith

/-- Both factors cancel exactly when the centered digits have an integer excursion
and its corrected base numerator is a multiple of A-B, including shared prime powers. -/
theorem full_carry_excursion_iff {A B : ℤ} (cop : IsCoprime A B) (hb : B ≠ 0)
    (C : ℤ) (δ : ℕ → ℤ) (r : ℕ) :
    A^r - B^r ∣ blockTotal A B (fun i => C+δ i) r ↔
      ∃ t : ℤ, (A-B ∣ C+t) ∧ ∃ c : ℕ → ℤ, c 0 = 0 ∧ c r = 0 ∧
        ∀ i < r, A*c (i+1) = B*c i + (δ i-t) := by
  rw [full_twist_criterion]
  simp_rw [repetition_carry_iff cop hb]
  exact exists_congr (fun _ => and_comm)

private theorem block_append (A B : ℤ) (F : ℕ → ℤ) (m n : ℕ) :
    blockTotal A B F (m+n) = B^n * blockTotal A B F m +
      A^m * blockTotal A B (fun i => F (m+i)) n := by
  induction n with
  | zero => simp [blockTotal]
  | succ n ih => rw [Nat.add_succ, blockTotal, ih, blockTotal, pow_add, pow_succ]; ring

private theorem periodic_diagonal (A B : ℤ) (F : ℕ → ℤ) (h r : ℕ)
    (per : ∀ i, F (h+i) = F i) (dvd : h ∣ r) :
    (A^h-B^h) * blockTotal A B F r = (A^r-B^r) * blockTotal A B F h := by
  obtain ⟨k, rfl⟩ := dvd
  have long (i : ℕ) : F (h*k+i) = F i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Nat.add_assoc, ih, per]
  have eqn := block_append A B F h (h*k)
  rw [Nat.add_comm h (h*k), block_append A B F (h*k) h] at eqn
  simp only [per, long] at eqn
  linear_combination -eqn

/-- If h divides the block count, its smaller determinant clears this periodic
component of the numerator, even when the two determinants have shared powers. -/
theorem periodic_component_clears (A B : ℤ) (F : ℕ → ℤ) (h r : ℕ)
    (per : ∀ i, F (h+i) = F i) (dvd : h ∣ r) (L : ℤ) (fac : A^h-B^h ∣ L) :
    A^r-B^r ∣ L * blockTotal A B F r := by
  obtain ⟨u, rfl⟩ := fac
  exact ⟨u * blockTotal A B F h, by linear_combination u * periodic_diagonal A B F h r per dvd⟩

private theorem block_add (A B : ℤ) (f g : ℕ → ℤ) (r : ℕ) :
    blockTotal A B (fun i => f i + g i) r = blockTotal A B f r + blockTotal A B g r := by
  induction r with
  | zero => simp [blockTotal]
  | succ r ih => rw [blockTotal, ih, blockTotal, blockTotal]; ring

/-- Three periodic signed pulses on a constant block numerator. Their short determinants
clear the actual weighted block sum. All powers below remain symbolic. -/
theorem interlaced_three_period_forcing (A B C u v w : ℤ) :
    let h := 3027
    let j := 3039
    let k := 3057
    let r := 3*1009*1013*1019
    let N := blockTotal A B (fun i => (C + (if i%h = 0 then u else 0) +
      (if i%j = 1 then v else 0)) + (if i%k = 2 then w else 0)) r
    A^r - B^r ∣ ((A^h-B^h)*(A^j-B^j)*(A^k-B^k)) * N := by
  let h := 3027
  let j := 3039
  let k := 3057
  let r := 3*1009*1013*1019
  let H := A^h-B^h
  let J := A^j-B^j
  let K := A^k-B^k
  let L := H*J*K
  let f := fun i : ℕ => C + (if i%h = 0 then u else 0)
  let g := fun i : ℕ => if i%j = 1 then v else 0
  let t := fun i : ℕ => if i%k = 2 then w else 0
  change A^r-B^r ∣ L * blockTotal A B (fun i => (f i+g i)+t i) r
  rw [block_add, block_add, mul_add, mul_add]
  exact dvd_add (dvd_add
    (periodic_component_clears A B f h r (by simp [f]) (by decide) L ⟨J*K, by simp [L, H, mul_assoc]⟩)
    (periodic_component_clears A B g j r (by simp [g]) (by decide) L ⟨H*K, by dsimp [L,J]; ring⟩))
    (periodic_component_clears A B t k r (by simp [t]) (by decide) L ⟨H*J, by dsimp [L,K]; ring⟩)

private theorem gap_lower {A B : ℕ} (hab : B < A) (r : ℕ) :
    A^r ≤ A^(r+1)-B^(r+1) := by
  apply Nat.le_sub_of_add_le
  rw [pow_succ, pow_succ]
  calc
    A^r + B^r * B ≤ A^r + A^r * B := Nat.add_le_add_left
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_left hab.le r)) _
    _ = A^r * (B+1) := by ring
    _ ≤ A^r * A := Nat.mul_le_mul_left _ hab

private theorem cancellation_of_scaling (A B : ℕ) (hab : B < A) (ha : 1 < A)
    (h j k r M v : ℕ) (hr : 0 < r) (hh : h ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (N : ℤ)
    (ratio : (h+j+k)*M < (r-1)*v)
    (scales : (A:ℤ)^r-(B:ℤ)^r ∣
      (((A:ℤ)^h-(B:ℤ)^h)*((A:ℤ)^j-(B:ℤ)^j)*((A:ℤ)^k-(B:ℤ)^k))*N) :
    let D := A^r - B^r
    (D / D.gcd N.natAbs)^M < D^v := by
  let gap := fun t : ℕ => A^t-B^t
  let D := gap r
  let L := gap h * gap j * gap k
  change (D / D.gcd N.natAbs)^M < D^v
  have castGap (i : ℕ) : (gap i : ℤ) = (A:ℤ)^i - (B:ℤ)^i := by
    simp only [gap, Nat.cast_sub (Nat.pow_le_pow_left hab.le i), Nat.cast_pow]
  have hm : (D:ℤ) ∣ (L:ℤ) * N := by
    dsimp only [D,L]
    simp only [Nat.cast_mul, castGap]
    exact scales
  have clean : D ∣ L * N.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hm
  have gapPos (n : ℕ) (hn : n ≠ 0) : 0 < gap n :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab hn)
  have hD := gapPos r hr.ne'
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (gapPos h hh) (gapPos j hj))
    (gapPos k hk)
  have dL : D / D.gcd N.natAbs ∣ L := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left _ hD), Nat.mul_comm]
    exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr clean
  have boundL : L ≤ A^(h+j+k) := by
    dsimp only [L,gap]
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)) (Nat.sub_le ..)
  have boundD : A^(r-1) ≤ D := by
    have hg := gap_lower hab (r-1)
    rwa [Nat.sub_add_cancel hr] at hg
  calc
    _ ≤ (A^(h+j+k))^M :=
      Nat.pow_le_pow_left ((Nat.le_of_dvd hL dL).trans boundL) _
    _ < (A^(r-1))^v := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right ha ratio
    _ ≤ D^v := Nat.pow_le_pow_left boundD _

/-- Exact integer power comparison between the reduced denominator and the determinant. -/
def ThreePeriodBound (A B : ℕ) (C u v w : ℤ) : Prop :=
  let r := 3*1009*1013*1019
  let D := A^r - B^r
  let N := blockTotal A B (fun i => (C + (if i%3027 = 0 then u else 0) +
    (if i%3039 = 1 then v else 0)) + (if i%3057 = 2 then w else 0)) r
  (D / D.gcd N.natAbs)^1000000 < D^3

/-- The reduced denominator of the actual three-period numerator has at most
three millionths of the logarithmic size of the determinant. The power comparison
is strict and valid for any integer pulse magnitudes and contracting slopes A>B. -/
theorem interlaced_cancellation_bound (A B : ℕ) (hab : B < A) (ha : 1 < A) (C u v w : ℤ) :
    ThreePeriodBound A B C u v w := by
  exact cancellation_of_scaling A B hab ha 3027 3039 3057 (3*1009*1013*1019) 1000000 3
    (by decide) (by decide) (by decide) (by decide) _ (by decide)
    (interlaced_three_period_forcing A B C u v w)

/-- The unmarked block, taken at index three where every defect indicator is zero. -/
def plainAstronomicalOffset : ℤ :=
  let k := 11571718688839
  let s := 18340740190704
  ∑ a ∈ Finset.range k, (3:ℤ)^(k-1-a) *
    2^(a*s/k + (Compression.interlaceShift 3 (3*k+a)).val - 7)

private theorem signature_bound (s k : ℕ) (hs : s ≠ 0) (contract : 3^k < (2:ℕ)^s) (C u v w : ℤ) :
    ThreePeriodBound (2^s) (3^k) C u v w :=
  interlaced_cancellation_bound _ _ contract (Nat.one_lt_pow hs (by decide)) C u v w

private def localOddPosition (j a : ℕ) : ℕ :=
  let k := 11571718688839
  a*18340740190704/k + (Compression.interlaceShift 3 (j*k+a)).val - 7

/-- The offset computed directly from all odd positions of the scheduled block. -/
def localBlockOffset (j : ℕ) : ℤ :=
  ∑ a ∈ Finset.range 11571718688839, (3:ℤ)^(11571718688839-1-a) * 2^localOddPosition j a

private def patchedPosition (p q u : Bool) (a : ℕ) : ℕ :=
  a*18340740190704/11571718688839 + (Compression.pattern p q u a).val - 7

private theorem local_position (j a : ℕ) (ha : a < 11571718688839) :
    localOddPosition j a =
      patchedPosition (j%3027 = 0) (j%3039 = 1) (j%3057 = 2) a := by
  have ht : j*11571718688839+a = a+11571718688839*j := by ac_rfl
  simp only [localOddPosition, patchedPosition, Compression.interlaceShift, ht,
    Nat.add_mul_div_left _ _ (by decide : 0 < 11571718688839), Nat.div_eq_of_lt ha,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, zero_add, true_and,
    show 3*1009 = 3027 by decide, show 3*1013 = 3039 by decide, show 3*1019 = 3057 by decide]

private theorem pulse_weights (p q u : Bool) (a : ℕ) :
    (2:ℤ)^patchedPosition p q u a = 2^patchedPosition false false false a +
      (if a = 130 then if p then 7*2^205 else 0 else 0) +
      (if a = 137 then if q then -(2^216) else 0 else 0) +
      (if a = 143 then if u then 2^226 else 0 else 0) := by
  by_cases h₁ : a = 130
  · subst a; cases p <;> cases q <;> cases u <;> decide +kernel
  by_cases h₂ : a = 137
  · subst a; cases p <;> cases q <;> cases u <;> decide +kernel
  by_cases h₃ : a = 143
  · subst a; cases p <;> cases q <;> cases u <;> decide +kernel
  simp [patchedPosition, Compression.pattern, h₁, h₂, h₃]

private theorem sparse_weighted_sum (k : ℕ) (hk : 143 < k) (z old new : ℕ → ℤ) (u v w : ℤ)
    (h : ∀ a < k, new a = old a + (if a=130 then u else 0) +
      (if a=137 then v else 0) + (if a=143 then w else 0)) :
    ∑ a ∈ Finset.range k, z a * new a = (∑ a ∈ Finset.range k, z a * old a) +
      u*z 130 + v*z 137 + w*z 143 := by
  calc
    _ = ∑ a ∈ Finset.range k, (z a*old a + (if a=130 then u*z 130 else 0) +
        (if a=137 then v*z 137 else 0) + (if a=143 then w*z 143 else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [h a (Finset.mem_range.mp ha)]
      by_cases h₁ : a=130 <;> by_cases h₂ : a=137 <;> by_cases h₃ : a=143 <;>
        simp [h₁, h₂, h₃] <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, show 130 < k by omega, show 137 < k by omega, hk]

private theorem pulse_products (C u v w z₁ z₂ z₃ : ℤ) (p q t : Prop)
    [Decidable p] [Decidable q] [Decidable t] :
    C + (if p then u else 0)*z₁ + (if q then -v else 0)*z₂ + (if t then w else 0)*z₃ =
      C + (if p then u*z₁ else 0) + (if q then -(v*z₂) else 0) + (if t then w*z₃ else 0) := by
  simp only [ite_mul, zero_mul, neg_mul]

/-- Equality of the complete local weighted numerator with the three signed pulses.
Every rank outside their support contributes exactly its unmarked summand. -/
theorem local_block_pulses (j : ℕ) : localBlockOffset j =
    plainAstronomicalOffset + (if j%3027=0 then 7*2^205*3^11571718688708 else 0) +
      (if j%3039=1 then -(2^216*3^11571718688701) else 0) +
      (if j%3057=2 then 2^226*3^11571718688695 else 0) := by
  let u : ℤ := if j%3027=0 then 7*2^205 else 0
  let v : ℤ := if j%3039=1 then -(2^216) else 0
  let w : ℤ := if j%3057=2 then 2^226 else 0
  have eqn (a : ℕ) (ha : a < 11571718688839) :
      (2:ℤ)^localOddPosition j a = 2^localOddPosition 3 a +
        (if a=130 then u else 0) + (if a=137 then v else 0) + (if a=143 then w else 0) := by
    rw [local_position j a ha, local_position 3 a ha]
    rw [show decide (3%3027 = 0) = false by decide, show decide (3%3039 = 1) = false by decide,
      show decide (3%3057 = 2) = false by decide]
    simpa only [u, v, w, decide_eq_true_eq] using
      (pulse_weights (decide (j%3027=0)) (decide (j%3039=1)) (decide (j%3057=2)) a)
  have hc := sparse_weighted_sum 11571718688839 (by decide)
    (fun a => (3:ℤ)^(11571718688839-1-a)) (fun a => 2^localOddPosition 3 a)
    (fun a => 2^localOddPosition j a) u v w eqn
  change localBlockOffset j = plainAstronomicalOffset + u*(3:ℤ)^11571718688708 +
    v*3^11571718688701 + w*3^11571718688695 at hc
  exact hc.trans (pulse_products _ _ _ _ _ _ _ _ _ _)

/-- Each marked block changes exactly the displayed power-of-two weight at its
distinguished rank, relative to the unmarked block at index three. -/
theorem pulse_correction_witness :
    localOddPosition 3 130 = 205 ∧ localOddPosition 0 130 = 208 ∧
    localOddPosition 3 137 = 217 ∧ localOddPosition 1 137 = 216 ∧
    localOddPosition 3 143 = 226 ∧ localOddPosition 2 143 = 227 ∧
    ((2:ℤ)^208-2^205 = 7*2^205) ∧ ((2:ℤ)^216-2^217 = -(2^216)) ∧
    ((2:ℤ)^227-2^226 = 2^226) := by decide +kernel

/-- At odd ranks 130, 137 and 143 the floor positions are 206, 217 and 226.
Their changes of position are respectively 205→208, 217→216 and 226→227.
The displayed power comparison uses the complete astronomical determinant. -/
theorem astronomical_triple_cancellation :
    ThreePeriodBound (2^18340740190704) (3^11571718688839) plainAstronomicalOffset
      (7*2^205*3^11571718688708) (-(2^216*3^11571718688701)) (2^226*3^11571718688695) :=
  signature_bound 18340740190704 11571718688839 (by decide) Slope.target_gap.1
    plainAstronomicalOffset (7*2^205*3^11571718688708) (-(2^216*3^11571718688701))
    (2^226*3^11571718688695)

private theorem block_weighted_sum (A B : ℤ) (f : ℕ → ℤ) (r : ℕ) :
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

private theorem regroup_origin (s k r : ℕ) (shift : ℕ → Fin 10) (e : ℕ → ℕ → ℕ)
    (f : ℕ → ℤ) (positions : ∀ j a, Compression.rotatedRank s k shift 0 (j*k+a) = j*s+e j a)
    (blocks : ∀ j, f j = ∑ a ∈ Finset.range k, (3:ℤ)^(k-1-a)*2^(e j a)) :
    blockTotal ((2^s : ℕ) : ℤ) ((3^k : ℕ) : ℤ) f r =
      (Compression.rotatedNumerator s k shift 0 r : ℤ) := by
  rw [block_weighted_sum, Compression.rotatedNumerator]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [blocks, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [positions, pow_add, Nat.mul_comm j s, pow_mul]
  ring

private theorem split_rank (s k b : ℕ) (pos : 0 < k) (shift : ℕ → Fin 10)
    (start : ∀ j, (shift (j*k)).val = b)
    (ordered : ∀ i, i*s/k+(shift i).val < (i+1)*s/k+(shift (i+1)).val) (j a : ℕ) :
    Compression.rotatedRank s k shift 0 (j*k+a) =
      j*s+(a*s/k+(shift (j*k+a)).val-b) := by
  have lap : (j*k+a)*s/k = j*s+a*s/k := by
    rw [Nat.add_mul, mul_right_comm j k s, Nat.add_comm (j*s*k),
      Nat.add_mul_div_right _ _ pos, Nat.add_comm]
  have mono : Monotone (fun i : ℕ => i*s/k + (shift i).val) :=
    (strictMono_nat_of_lt_succ ordered).monotone
  have h := mono (a := j*k) (b := j*k+a) (Nat.le_add_right _ _)
  change j*k*s/k+(shift (j*k)).val ≤ (j*k+a)*s/k+(shift (j*k+a)).val at h
  rw [start, lap, mul_right_comm j k s, Nat.mul_div_cancel _ pos] at h
  have zero : (shift 0).val = b := by simpa only [Nat.zero_mul] using start 0
  simp only [Compression.rotatedRank, Nat.zero_add, Nat.zero_mul, Nat.zero_div, lap, zero]
  omega

private theorem first_shift (i : ℕ) (h : i%11571718688839 = 0) :
    (Compression.interlaceShift 3 i).val = 7 := by
  unfold Compression.interlaceShift
  rw [h]
  rfl

private theorem origin_position (j a : ℕ) :
    Compression.rotatedRank 18340740190704 11571718688839 (Compression.interlaceShift 3) 0
      (j*11571718688839+a) = j*18340740190704 + localOddPosition j a :=
  split_rank 18340740190704 11571718688839 7 (by decide) (Compression.interlaceShift 3)
    (fun i => first_shift (i*11571718688839) (Nat.mul_mod_left i 11571718688839))
    (Compression.interlace_rank_order 3) j a

/-- The block sum used for determinant cancellation is exactly the rotated numerator
used in the all-phase height proof. This holds for every number of blocks, including zero. -/
theorem astronomical_grouped_identity (r : ℕ) :
    let A := (2^18340740190704 : ℕ)
    let B := (3^11571718688839 : ℕ)
    let f := fun j : ℕ => plainAstronomicalOffset +
      (if j%3027=0 then 7*2^205*3^11571718688708 else 0) +
      (if j%3039=1 then -(2^216*3^11571718688701) else 0) +
      (if j%3057=2 then 2^226*3^11571718688695 else 0)
    blockTotal A B f r = (Compression.rotatedNumerator 18340740190704 11571718688839
      (Compression.interlaceShift 3) 0 r : ℤ) := by
  let A := (2^18340740190704 : ℕ)
  let B := (3^11571718688839 : ℕ)
  exact (congrArg (fun f => blockTotal A B f r) (funext local_block_pulses).symm).trans
    (regroup_origin 18340740190704 11571718688839 r (Compression.interlaceShift 3)
      localOddPosition localBlockOffset origin_position (fun _ => rfl))

private theorem transfer_bound (A B : ℕ) (C u v w : ℤ) (Y : ℕ)
    (bound : ThreePeriodBound A B C u v w)
    (he : blockTotal A B (fun j => C + (if j%3027=0 then u else 0) +
      (if j%3039=1 then v else 0) + (if j%3057=2 then w else 0)) (3*1009*1013*1019) = (Y:ℤ)) :
    let r := 3*1009*1013*1019
    let D := A^r-B^r
    (D / D.gcd Y)^1000000 < D^3 := by
  dsimp only [ThreePeriodBound] at bound
  rw [he, Int.natAbs_natCast] at bound
  exact bound

private theorem at_zero_halvings {X Y : ℕ} (h : X ≤ 2^0 * Y) : X ≤ Y := by
  simpa only [pow_zero,one_mul] using h

/-- At the actual origin the *same* numerator clears the height floor and attains
the stated cancellation ratio. No powers of astronomical size are evaluated. -/
theorem astronomical_rotated_cancellation :
    let r := 3*1009*1013*1019
    let D := ((2:ℕ)^18340740190704)^r - (3^11571718688839)^r
    let N := Compression.rotatedNumerator 18340740190704 11571718688839
      (Compression.interlaceShift 3) 0 r
    2^77*D ≤ N ∧ (D / D.gcd N)^1000000 < D^3 := by
  exact ⟨at_zero_halvings (Compression.astronomical_all_phase_floor 3 0 (3*1009*1013*1019) 0),
    transfer_bound (2^18340740190704) (3^11571718688839) plainAstronomicalOffset
      (7*2^205*3^11571718688708) (-(2^216*3^11571718688701)) (2^226*3^11571718688695) _
      astronomical_triple_cancellation (astronomical_grouped_identity (3*1009*1013*1019))⟩

/-- Chronological bits of a bounded mask start at the least significant bit. -/
def maskWord (n m : ℕ) := (List.range n).map (Nat.testBit m)

/-- Least state over the shortcut prefix, with both endpoints included. -/
def minPrefix : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => min x (minPrefix n (ghostStep 1 x))

private theorem minPrefix_le (n x j : ℕ) (hj : j ≤ n) : minPrefix n x ≤ (ghostStep 1)^[j] x := by
  induction n generalizing x j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ n ih =>
    cases j with
    | zero => exact min_le_left _ _
    | succ j => exact (min_le_right ..).trans (ih _ _ (by omega))

/-- Common prefix of the engineered high-floor interlaced words with all 122 integer states. -/
theorem interlace_prefix_witness :
    let w := maskWord 121 0x9eb6374f2bc9717bdeebf4aff6ce37
    let R := 178129629262943253195626535
    leastLift w = R ∧ R ≤ 1196350919167391910338616358 ∧
      minPrefix 121 R = 71332305761362956800323835 ∧
      ∀ j ≤ 121, 2^71 ≤ (ghostStep 1)^[j] R := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, ?_⟩
  intro j hj
  exact le_trans (by decide +kernel : 2^71 ≤ minPrefix 121 178129629262943253195626535)
    (minPrefix_le _ _ _ hj)

/-- For either period schedule the 78th odd rank is beyond the window.
Together with strict rank order, the 77 ranks in this window give exactly
the recorded mask and its floor-compatible least lift. -/
theorem interlace_prefix_from_ranks (g : ℕ) (hg : g = 2 ∨ g = 3) :
    (List.range 77).map (Compression.rotatedRank 18340740190704 11571718688839
      (Compression.interlaceShift g) 0) =
      (List.range 121).filter (Nat.testBit 0x9eb6374f2bc9717bdeebf4aff6ce37) ∧
    121 ≤ Compression.rotatedRank 18340740190704 11571718688839
      (Compression.interlaceShift g) 0 77 ∧
    leastLift (maskWord 121 0x9eb6374f2bc9717bdeebf4aff6ce37) =
      178129629262943253195626535 := by
  refine ⟨?_, ?_, interlace_prefix_witness.1⟩ <;> rcases hg with rfl | rfl <;> decide +kernel

/-- The first sparse lift passes all 121 steps but its next required even bit fails. -/
theorem sparse_prefix_witness :
    let w := maskWord 121 2395244348125636002441270525421083355
    let R := 2403660112608852101192699
    leastLift w = R ∧ R ≤ 598175459583703669648434071 ∧
      minPrefix 121 R = 1466582226763845606240575 ∧
      (ghostStep 1)^[121] R = 4949715015327978921061943 ∧
      (¬ ∃ x y, x ≤ 598175459583703669648434071 ∧ ghostTrace 1 (w ++ [false]) x y) := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨x,y,hx,ht⟩
  have he := (realizes_prefix_iff _ _).mp ⟨y, ht⟩
  have small : x < 2^(maskWord 121 2395244348125636002441270525421083355 ++ [false]).length :=
    lt_of_le_of_lt hx (by decide +kernel)
  rw [Nat.mod_eq_of_lt small] at he
  have above : 598175459583703669648434071 <
    leastLift (maskWord 121 2395244348125636002441270525421083355 ++ [false]) := by decide +kernel
  omega

/-- A terminal parity word imposes a power-of-three congruence on its endpoint.
The residue can be certified without expanding any earlier part of the word. -/
theorem terminal_residue {w : List Bool} {z x R : ℕ} (h : ghostTrace 1 w z x)
    (hr : 2^w.length * R ≡ ghostSum w [MOD ghostMul w]) :
    x ≡ R [MOD ghostMul w] := by
  have he : 2^w.length*x ≡ ghostSum w [MOD ghostMul w] := by
    rw [prefix_equation h]
    simp [Nat.ModEq, Nat.add_mod]
  exact Nat.ModEq.cancel_left_of_coprime (slopeCoprime w) (he.trans hr.symm)

/-- The 37 marked admissions at four signatures give these 32 distinct starts.
The second coordinate is the first shortcut time strictly below the verified floor. -/
def recordedAdmissions : List (ℕ × ℕ) := [
  (5140661168841361873915,127), (9235838353204882332667,132),
  (2403660112608852101192699,182), (2465050876886157488970747,167),
  (3338688676217041853504507,162), (3772262930125177938226171,250),
  (3905372654161399279148027,165), (4169825177202099411115003,200),
  (4217048842030795863251963,168), (5577090389097253684796411,180),
  (15852959855821601669798907,194), (20537547406828289721785339,183),
  (20839778861731947015461883,169), (27979996983830850578570235,201),
  (32626805602974581468847099,173), (33835731422589210643553275,206),
  (35120215105929754141678587,184), (35989100565131675201717513,176),
  (98639230727828715749323897,197), (123136029288583212694142969,227),
  (130493568503641521779729915,238), (136729440421785290596767339,165),
  (188936338140853167214793993,183), (216822238797324002793909881,196),
  (232584274574931497880439177,169), (264731390198915835322975497,184),
  (281447918841924800733955337,247), (316034150941526142920793195,184),
  (357943740513687743872139257,233), (387326173746771674291277705,216),
  (490645552288085103433412217,227), (491047859505232437047460985,181)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem recorded_first_drops : ∀ b ∈ recordedAdmissions,
    4 < b.1 ∧ 121 < b.2 ∧ b.2 ≤ 250 ∧ 2^71 ≤ minPrefix (b.2-1) b.1 ∧
      (ghostStep 1)^[b.2] b.1 < 2^71 := by decide +kernel

/-- Every listed initial lift is excluded independently of all remaining parity choices. -/
theorem recorded_admissions_no_return (floor : VerifiedFloor (2^71)) {b : ℕ × ℕ}
    (hb : b ∈ recordedAdmissions) : ∀ p, 0 < p → iter p b.1 ≠ b.1 := by
  obtain ⟨hn, _, _, _, hdrop⟩ := recorded_first_drops b hb
  exact shortcut_drop_excludes_return floor (by omega) (by omega) b.2 hdrop

/-- The chronological last 91 bits computed directly at the indicated floor-word indices. -/
def targetTail : List Bool := (List.range 91).map fun j =>
  let S := 18340740190704
  let K := 11571718688839
  let i := S-91+j
  decide ((i*K+S-1)/S < ((i+1)*K+S-1)/S)

/-- The frozen tail excludes all closed endpoints even at the larger high-floor interlace cap,
allowing arbitrary changes before this tail. -/
theorem astronomical_terminal_obstruction :
    targetTail = maskWord 91 883549370631870412057570669 ∧
    ghostMul targetTail = 3^57 ∧
    (¬ ∃ x z, x ≤ 1196350919167391910338616358 ∧ ghostTrace 1 targetTail z x) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨x, z, hx, ht⟩
  let R := 1212410319182130458382294376
  have res : x ≡ R [MOD ghostMul targetTail] := terminal_residue ht (by decide +kernel)
  have ltR : R < ghostMul targetTail := by decide +kernel
  have above : 1196350919167391910338616358 < R := by decide
  change x % ghostMul targetTail = R % ghostMul targetTail at res
  rw [Nat.mod_eq_of_lt (hx.trans_lt (above.trans ltR)), Nat.mod_eq_of_lt ltR] at res
  omega

private theorem modEq_of_powMod {a b e f m : ℕ} (h : Nat.powMod a e m = Nat.powMod b f m) :
    a^e ≡ b^f [MOD m] := by simpa only [Nat.powMod_def, Nat.ModEq] using h

/-- The four-prime product divides the astronomical determinant. Only bounded residues
are evaluated in the numerical certificate. -/
theorem four_prime_determinant :
    2^18340740190704 ≡ 3^11571718688839 [MOD 23*563*1907*18661] :=
  modEq_of_powMod (a:=2) (b:=3) (e:=18340740190704) (f:=11571718688839)
    (m:=23*563*1907*18661) (by decide +kernel)

/-- Four distinct attainable local numerators clear all of the repetition cofactor and
1345 of the 203095 base denominator. Scaling by 151 produces an integral control orbit. -/
theorem four_block_carry_witness :
    let F := fun i : ℕ => [634709,2148524,745654,195418].getD i (0:ℤ)
    let c := fun i : ℕ => [0,1,7,3,0].getD i (0:ℤ)
    let E := repetitionFactor 262144 59049 4
    blockTotal 262144 59049 F 4 = E * 372565 ∧
      (∀ i : Fin 4, 262144*c (i.val+1) = 59049*c i.val + (F i.val-372565)) ∧
      ([277,428,1334,730].map (fun x => ghostSum (orbitWord 151 18 x))) =
        [634709,2148524,745654,195418] ∧
      ([277,428,1334,730].map (fun x => (orbitWord 151 18 x).count true)) = [10,10,10,10] ∧
      ([277,428,1334,730].map (fun x => (ghostStep 151)^[18] x)) = [428,1334,730,277] ∧
      Nat.gcd 372565 203095 = 1345 ∧
      151 * blockTotal 262144 59049 F 4 = (262144^4 - 59049^4) * 277 ∧
      controlCertificate 151 41 72 40 = true := by decide +kernel

/-- Positive first-return replay from each claimed control minimum. -/
theorem calibrated_integer_controls :
    controlCertificate 5 347 27 17 = true ∧ controlCertificate 13 131 24 15 = true ∧
    controlCertificate 29 3811 65 41 = true ∧ controlCertificate 29 7055 65 41 = true := by
  decide +kernel

end Collatz.Wave6E

#print axioms Collatz.Wave6E.least_lift_spec
#print axioms Collatz.Wave6E.realizes_prefix_iff
#print axioms Collatz.Wave6E.prefix_window_iff
#print axioms Collatz.Wave6E.orbit_drops_below_floor_kills_cycle
#print axioms Collatz.Wave6E.shortcut_drop_excludes_return
#print axioms Collatz.Wave6E.repetition_carry_iff
#print axioms Collatz.Wave6E.full_carry_excursion_iff
#print axioms Collatz.Wave6E.periodic_component_clears
#print axioms Collatz.Wave6E.interlaced_three_period_forcing
#print axioms Collatz.Wave6E.interlaced_cancellation_bound
#print axioms Collatz.Wave6E.astronomical_triple_cancellation
#print axioms Collatz.Wave6E.pulse_correction_witness
#print axioms Collatz.Wave6E.local_block_pulses
#print axioms Collatz.Wave6E.interlace_prefix_witness
#print axioms Collatz.Wave6E.sparse_prefix_witness
#print axioms Collatz.Wave6E.four_block_carry_witness
#print axioms Collatz.Wave6E.calibrated_integer_controls

#print axioms Collatz.Wave6E.terminal_residue
#print axioms Collatz.Wave6E.astronomical_terminal_obstruction
#print axioms Collatz.Wave6E.four_prime_determinant

#print axioms Collatz.Wave6E.Slope.target_gap
#print axioms Collatz.Wave6E.Compression.rotated_floor
#print axioms Collatz.Wave6E.Compression.astronomical_all_phase_floor
#print axioms Collatz.Wave6E.Compression.interlace_rank_order
#print axioms Collatz.Wave6E.Compression.interlace_rank_returns
#print axioms Collatz.Wave6E.recorded_first_drops
#print axioms Collatz.Wave6E.recorded_admissions_no_return
#print axioms Collatz.Wave6E.interlace_prefix_from_ranks

#print axioms Collatz.Wave6E.astronomical_grouped_identity
#print axioms Collatz.Wave6E.astronomical_rotated_cancellation
