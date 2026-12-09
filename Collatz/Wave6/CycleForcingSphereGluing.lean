import Collatz.Wave5.CycleForcingLatticeAndGluing

/-! Fixed-length tail redistribution, simultaneous necessary cut conditions, affine
lattice decoding and quotient arithmetic for 200-circuit rational words. -/

namespace Collatz.Wave6.CycleForcingSphereGluing

open Collatz.Theory
open Collatz.Wave1.AdelicSpectral.RationalWords

private theorem mul_cat (u v : List Bool) :
    wordMul (u ++ v) = wordMul u * wordMul v := by
  simp [wordMul_eq, List.count_append, pow_add]

private theorem offset_cat (u v : List Bool) :
    wordAdd (u ++ v) = wordAdd u * wordMul v + 2^u.length * wordAdd v := by
  induction u with
  | nil => simp [wordAdd]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, wordAdd, mul_cat, List.length_cons, pow_succ, ih] <;> ring

private theorem even_offset (n : ℕ) : wordAdd (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wordAdd, ih]

/-- Interleave three variable even runs with four arbitrary, fixed shortcut words. -/
def tailWord (u v w q : List Bool) (f g h : ℕ) : List Bool :=
  u ++ (List.replicate f false ++ (v ++ (List.replicate g false ++
    (w ++ (List.replicate h false ++ q)))))

private theorem expand_tails (u v w q : List Bool) (f g h : ℕ) :
    wordAdd (tailWord u v w q f g h) =
      wordAdd u * wordMul (v ++ w ++ q) +
      2^f * (2^u.length * wordAdd v * wordMul (w ++ q)) +
      2^(f+g) * (2^(u.length+v.length) * wordAdd w * wordMul q) +
      2^(f+g+h) * (2^(u.length+v.length+w.length) * wordAdd q) := by
  have hm (n : ℕ) : wordMul (List.replicate n false) = 1 := by simp [wordMul_eq, List.count_replicate]
  simp only [tailWord, offset_cat, mul_cat, even_offset, hm, List.length_replicate, pow_add]
  ring

/-- At fixed total length, the two independently movable prefix falls supply the
only changes to the numerator. Using prefix sums also handles overlapping edits. -/
theorem three_tail_sensitivity (u v w q : List Bool) (f g h f' g' h' : ℕ)
    (total : f+g+h = f'+g'+h') :
    (tailWord u v w q f g h).length = (tailWord u v w q f' g' h').length ∧
    wordMul (tailWord u v w q f g h) = wordMul (tailWord u v w q f' g' h') ∧
    wordAdd (tailWord u v w q f' g' h') - wordAdd (tailWord u v w q f g h) =
      (2^f' - 2^f) * (2^u.length * wordAdd v * wordMul (w ++ q)) +
      (2^(f'+g') - 2^(f+g)) * (2^(u.length+v.length) * wordAdd w * wordMul q) := by
  refine ⟨by simp [tailWord]; omega, by simp [tailWord, wordMul_eq, List.count_replicate], ?_⟩
  rw [expand_tails, expand_tails, total]
  ring

private theorem arrival {c : Circuit} {x y d : ℕ} (h : c.Fits x y) (hd : d ≤ c.rise) :
    3^d ∣ 2^c.fall*y+1 := by
  obtain ⟨a, _, _, _, eqn, _⟩ := h
  rw [eqn]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hd) _

/-- Two possibly distant arrivals on one itinerary have both ternary residues.
The middle affine equation ties the two endpoints to the same path. -/
theorem simultaneous_arrivals {u v x y : ℕ} {a b : Circuit} {arc : List Circuit}
    (ha : a.Fits u x) (link : CircuitPath x arc v) (hb : b.Fits v y)
    {d e : ℕ} (hd : d ≤ a.rise) (he : e ≤ b.rise) :
    3^d ∣ 2^a.fall*x+1 ∧ 3^e ∣ 2^b.fall*y+1 ∧
    2^(circuitSteps arc + (b.rise+b.fall))*y =
      3^(circuitOdds arc + b.rise)*x +
        3^b.rise*circuitOffset arc + 2^(circuitSteps arc)*(3^b.rise-2^b.rise) := by
  refine ⟨arrival ha hd, arrival hb he, ?_⟩
  rw [pow_add 2, pow_add 3, mul_assoc, hb.affine, mul_add,
    show 2^circuitSteps arc * (3^b.rise*v) = 3^b.rise*(2^circuitSteps arc*v) by ring,
    link.affine]
  ring

private theorem raw_add (i j x : ℕ) : iter (i+j) x = iter j (iter i x) := by
  induction i generalizing x with
  | zero => simp [iter]
  | succ i ih => simp [Nat.succ_add, iter, ih]

/-- Eliminate the intermediate integer between adjacent terminal arrivals. To
test h digits of the earlier arrival from x takes r+h digits, where the later
rise has length r. Looking at two unrelated residues modulo 3^h loses this condition. -/
theorem linked_terminal_digits {u y x : ℕ} {a b : Circuit} (first : a.Fits u y)
    (last : b.Fits y x) {h : ℕ} (depth : h ≤ a.rise) :
    (3:ℤ)^(b.rise+h) ∣ 2^(a.fall+b.rise)*(2^b.fall*(x:ℤ)+1) +
      3^b.rise*(1-2^a.fall) := by
  obtain ⟨v,_,_,hy,hx,_⟩ := last
  obtain ⟨t,ht⟩ := arrival first depth
  have e₁ : (y:ℤ)+1 = 2^b.rise*(v:ℤ) := by exact_mod_cast hy
  have e₂ : 2^b.fall*(x:ℤ)+1 = 3^b.rise*(v:ℤ) := by exact_mod_cast hx
  have e₃ : 2^a.fall*(y:ℤ)+1 = 3^h*(t:ℤ) := by exact_mod_cast ht
  refine ⟨t, ?_⟩
  rw [e₂, pow_add, pow_add]
  linear_combination -(3:ℤ)^b.rise*2^a.fall*e₁ + 3^b.rise*e₃

/-- Every ordinary state of a positive orbit avoiding 1 clears an externally
verified convergence floor. Specializing B to 2^71 gives the pruning rule. -/
theorem raw_floor_of_verified_range {B x : ℕ} (verified : ∀ z, 0 < z → z < B → ∃ j, iter j z = 1)
    (hx : 0 < x) (avoids : ∀ t, iter t x ≠ 1) (i : ℕ) : B ≤ iter i x := by
  have positive (n z : ℕ) (hz : 0 < z) : 0 < iter n z := by
    induction n generalizing z with
    | zero => exact hz
    | succ n ih =>
      apply ih
      unfold step
      split <;> omega
  by_contra! small
  obtain ⟨j, hit⟩ := verified _ (positive i x hx) small
  exact avoids (i+j) ((raw_add i j x).trans hit)

/-- Integer row-span membership for the centered knapsack embedding. The
coefficient of the marker row is fixed by its marker coordinate. -/
def InShiftedLattice {n : ℕ} (w : Fin n → ℤ) (T M Q : ℤ)
    (v : Fin n → ℤ) (marker residue : ℤ) : Prop :=
  ∃ (z : Fin n → ℤ) (j : ℤ), (∀ i, v i = 2*z i - marker) ∧
    residue = Q * ((∑ i, w i*z i) - marker*T + j*M)

def bitValue (b : Bool) : ℤ := if b then 1 else 0

def IsMask {n : ℕ} (w : Fin n → ℤ) (T M : ℤ) (b : Fin n → Bool) : Prop :=
  M ∣ (∑ i, w i * bitValue (b i)) - T

/-- In both directions, the centered vector of a given mask belongs to the
marker-one, residue-zero slice exactly when the original congruence holds. -/
theorem centered_mask_iff {n : ℕ} (w : Fin n → ℤ) (T M Q : ℤ) (hQ : Q ≠ 0)
    (b : Fin n → Bool) :
    InShiftedLattice w T M Q (fun i => 2*bitValue (b i)-1) 1 0 ↔ IsMask w T M b := by
  constructor
  · rintro ⟨z,j,coords,res⟩
    have hz : z = fun i => bitValue (b i) := by funext i; have := coords i; dsimp at this; omega
    subst z
    have h := (mul_eq_zero.mp res.symm).resolve_left hQ
    refine ⟨-j, ?_⟩
    simp only [one_mul] at h
    linear_combination h
  · rintro ⟨j,hj⟩
    refine ⟨fun i => bitValue (b i), -j, fun _ => rfl, ?_⟩
    simp only [one_mul, hj]
    ring

/-- Decoding assigns a unique binary solution to every signed point of the
slice. The reverse implication constructs the point from that same solution. -/
theorem shifted_sphere_bijection {n : ℕ} (w : Fin n → ℤ) (T M Q : ℤ) (hQ : Q ≠ 0)
    (v : Fin n → ℤ) :
    (InShiftedLattice w T M Q v 1 0 ∧ ∀ i, v i = -1 ∨ v i = 1) ↔
    ∃! b : Fin n → Bool, IsMask w T M b ∧ ∀ i, v i = 2*bitValue (b i)-1 := by
  constructor
  · rintro ⟨mem, signs⟩
    let b (i : Fin n) := decide (v i = 1)
    have coords (i) : v i = 2*bitValue (b i)-1 := by
      rcases signs i with h|h <;> simp [b, h, bitValue]
    have same : v = fun i => 2*bitValue (b i)-1 := funext coords
    refine ⟨b, ⟨(centered_mask_iff w T M Q hQ b).mp (same ▸ mem), coords⟩, ?_⟩
    intro c hc
    funext i
    have one := hc.2 i
    cases h : c i <;> rw [h] at one <;> norm_num [bitValue] at one <;>
      simp [b, one]
  · rintro ⟨b, ⟨sol, coords⟩, _⟩
    rw [funext coords]
    refine ⟨(centered_mask_iff w T M Q hQ b).mpr sol, ?_⟩
    intro i
    dsimp only
    cases b i <;> decide

end Collatz.Wave6.CycleForcingSphereGluing


namespace Collatz.Wave6.Repair

open Collatz.Wave5.CycleForcingLatticeAndGluing (giantK giantS giant_power_gap)

/-- Even mod-8 defects and odd mod-50 defects have disjoint supports. -/
def flag (i : ℕ) : ℕ :=
  if (i % 8 = 2 ∨ i % 8 = 4) ∨
      (i % 50 = 1 ∨ i % 50 = 3 ∨ i % 50 = 5 ∨ i % 50 = 7 ∨ i % 50 = 39) then 1 else 0

private theorem flag_period (i : ℕ) : flag (i+200) = flag i := by
  simp [flag, Nat.add_mod]

private theorem flag_le (i : ℕ) : flag i ≤ 1 := by unfold flag; split <;> decide

def repairedWeight (i : ℕ) : ℤ := 2^flag i

private theorem weight_bounds (i : ℕ) : 1 ≤ repairedWeight i ∧ repairedWeight i ≤ 2 := by
  unfold repairedWeight flag
  split <;> decide

/-- Homogeneous polynomial evaluated before any cancellation. -/
def repairedSum {R : Type*} [CommRing R] (a b : R) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, i => a*repairedSum a b n i + b^n * (2: R)^flag (i+n)

private theorem repairedSum_period (a b : ℤ) (n i : ℕ) :
    repairedSum a b n (i+200) = repairedSum a b n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repairedSum, ih, show i+200+n=i+n+200 by omega, flag_period]

private theorem repairedSum_step (a b : ℤ) (n i : ℕ) :
    b*repairedSum a b n (i+1) + a^n*repairedWeight i =
      a*repairedSum a b n i + b^n*repairedWeight (i+n) := by
  induction n with
  | zero => simp [repairedSum]
  | succ n ih =>
    simp only [repairedSum, pow_succ, repairedWeight, show i+1+n = i+(n+1) by omega]
    unfold repairedWeight at ih
    linear_combination a*ih

private theorem repairedSum_floor (a b : ℤ) (ha : 0 ≤ a) (hb : a < b) (n i : ℕ) :
    b^n-a^n ≤ (b-a)*repairedSum a b n i := by
  induction n with
  | zero => simp [repairedSum]
  | succ n ih =>
    have u := (weight_bounds (i+n)).1
    have hpos : 0 ≤ (b-a)*b^n := mul_nonneg (by omega) (pow_nonneg (by omega) _)
    have h₁ := mul_le_mul_of_nonneg_left ih ha
    have h₂ := mul_le_mul_of_nonneg_left u hpos
    simp only [repairedSum, pow_succ]
    change b^n*b-a^n*a ≤ (b-a)*(a*repairedSum a b n i + b^n*repairedWeight (i+n))
    linarith only [show a*(b^n-a^n) + (b-a)*b^n ≤
      a*((b-a)*repairedSum a b n i) + (b-a)*b^n*repairedWeight (i+n) by
        simpa only [mul_one] using add_le_add h₁ h₂]

private theorem giant_ineq {k s : ℕ} (hk : 2 ≤ k)
    (gap : (3:ℕ)^k < 2^s) (near : (2:ℕ)^90*2^s < (2^90+1)*3^k) :
    (3:ℤ)^k < 2^s ∧ 2^83 * ((2:ℤ)^s-3^k) < 3^k-2^k := by
  have hgap : (3:ℤ)^k < 2^s := by exact_mod_cast gap
  have hnear : (2:ℤ)^90*2^s < (2^90+1)*3^k := by exact_mod_cast near
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : (2:ℤ)^j ≤ 3^j := by gcongr; norm_num
  simp only [pow_add] at hnear ⊢
  constructor
  · simpa only [pow_add] using hgap
  · norm_num1 at hnear ⊢
    linarith

/-- The actual fixed points at the 200 cuts, represented with a common factor D
in their denominators. Rotate the phase i to obtain the next fixed point. -/
def repairedValley (k s i : ℕ) : ℚ :=
  ((((3:ℤ)^k-2^k)*repairedSum ((3:ℤ)^k) (2^s) 200 i : ℤ) : ℚ) /
    (((((2:ℤ)^s)^200-((3:ℤ)^k)^200)*repairedWeight i : ℤ) : ℚ)

private theorem repaired_valleys {k s : ℕ} (ks : k+2 ≤ s) (hk : 2 ≤ k)
    (gap : (3:ℕ)^k < 2^s) (near : (2:ℕ)^90*2^s < (2^90+1)*3^k) (i : ℕ) :
    repairedValley k s (i+200) = repairedValley k s i ∧ (2:ℚ)^82 < repairedValley k s i ∧
    (2:ℚ)^(k+((s-k)+flag (i+1)-flag i))*repairedValley k s (i+1) =
      3^k*repairedValley k s i + (3^k-2^k) := by
  have ⟨hab,hhigh⟩ := giant_ineq hk gap near
  let a : ℤ := 3^k
  let b : ℤ := 2^s
  let c : ℤ := a-2^k
  let D : ℤ := b^200-a^200
  let u := repairedWeight i
  let v := repairedWeight (i+1)
  let P := repairedSum a b 200 i
  let T := repairedSum a b 200 (i+1)
  change a < b at hab
  change 2^83*(b-a) < c at hhigh
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  have hu := weight_bounds i
  have hv := weight_bounds (i+1)
  have hc : 0 < c := by linarith
  have hsum : D ≤ (b-a)*P := repairedSum_floor a b ha.le hab 200 i
  have hP : 0 < P := pos_of_mul_pos_right (hD.trans_le hsum) (by omega)
  have hi : 2^82*(D*u) < c*P := by
    have upper := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2^82*D by positivity)
    have lower := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℤ) ≤ 2^83)
    have strict := mul_lt_mul_of_pos_right hhigh hP
    dsimp only [u]
    linarith only [upper,lower,strict]
  have edge := repairedSum_step a b 200 i
  change b*T + a^200*u = a*P + b^200*repairedWeight (i+200) at edge
  rw [repairedWeight, flag_period] at edge
  change b*T+a^200*u = a*P+b^200*u at edge
  have recur : b*T = a*P + D*u := by dsimp [D]; linarith only [edge]
  have ui : (0:ℚ) < u := by exact_mod_cast (show (0:ℤ) < u by dsimp [u]; omega)
  have vi : (0:ℚ) < v := by exact_mod_cast (show (0:ℤ) < v by dsimp [v]; omega)
  have Di : (0:ℚ) < D := by exact_mod_cast hD
  have ai : (a:ℚ) = 3^k := by simp [a]
  have ci : (c:ℚ) = 3^k-2^k := by simp [c,a]
  have eqN : k+((s-k)+flag (i+1)-flag i)+flag i = s+flag (i+1) := by
    have := flag_le i
    omega
  have powers : (2:ℚ)^(k+((s-k)+flag (i+1)-flag i))*(u:ℚ) = (b:ℚ)*v := by
    simp only [u,v,repairedWeight,b,Int.cast_pow,Int.cast_ofNat,← pow_add,eqN]
  refine ⟨?_,?_,?_⟩
  · simp [repairedValley,repairedSum_period,repairedWeight,flag_period]
  · change (2:ℚ)^82 < (↑(c*P):ℚ)/↑(D*u)
    apply (lt_div_iff₀ (by exact_mod_cast mul_pos hD (show 0 < u by omega))).mpr
    exact_mod_cast hi
  · change _ * ((↑(c*T):ℚ)/↑(D*v)) = 3^k*((↑(c*P):ℚ)/↑(D*u))+(3^k-2^k)
    rw [← ci, ← ai]
    push_cast
    field_simp
    have recur' : (b:ℚ)*T = (a:ℚ)*P+(D:ℚ)*u := by exact_mod_cast recur
    linear_combination (T:ℚ)*powers + (v:ℚ)*recur'

/-- At every cut this particular closed positive rational affine path clears
the requested floor. Its 200 positive rise/fall pairs are maximal shortcut runs. -/
theorem giant_repaired_valleys (i : ℕ) :
    repairedValley giantK giantS (i+200) = repairedValley giantK giantS i ∧
    (2:ℚ)^82 < repairedValley giantK giantS i ∧
    (2:ℚ)^(giantK+((giantS-giantK)+flag (i+1)-flag i))*repairedValley giantK giantS (i+1) =
      3^giantK*repairedValley giantK giantS i + (3^giantK-2^giantK) :=
  repaired_valleys (by decide) (by decide) giant_power_gap.1 giant_power_gap.2 i

theorem repaired_falls_primitive : ∀ j : Fin 200, 0 < j.val → ∃ i : Fin 200,
    (flag (i.val+1) : ℤ) - flag i.val ≠
      (flag (i.val+j.val+1) : ℤ) - flag (i.val+j.val) := by
  decide +kernel

private def moment (u : ℕ → ℤ) (a b : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, i => a*moment u a b n i + b^n*u (i+n)

private theorem moment_append (u : ℕ → ℤ) (a b : ℤ) (n h i : ℕ) :
    moment u a b (n+h) i = a^h*moment u a b n i + b^n*moment u a b h (i+n) := by
  induction h with
  | zero => simp [moment]
  | succ h ih =>
    change a*moment u a b (n+h) i + b^(n+h)*u (i+(n+h)) =
      a^(h+1)*moment u a b n i + b^n*(a*moment u a b h (i+n) + b^h*u ((i+n)+h))
    rw [ih,pow_add,pow_succ,Nat.add_assoc]
    ring

private theorem moment_period {u : ℕ → ℤ} {h : ℕ} (period : ∀ i, u (i+h) = u i)
    (a b : ℤ) (n i : ℕ) : moment u a b n (i+h) = moment u a b n i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [moment, ih, show i+h+n = i+n+h by omega,period]

private theorem periodic_quotient {u : ℕ → ℤ} {h : ℕ} (p : ∀ i, u (i+h) = u i)
    (p' : ∀ i, u (i+200) = u i) {a b F Q : ℤ} (nonzero : b^h-a^h ≠ 0)
    (factor : b^200-a^200 = (b^h-a^h)*(F*Q)) : moment u a b 200 0 = F*(Q*moment u a b h 0) := by
  have t := moment_append u a b 200 h 0
  have s := moment_append u a b h 200 0
  rw [Nat.zero_add, Nat.add_comm 200 h, moment_period p' a b h 0] at t
  rw [moment_period p a b 200 0] at s
  have commutation : (b^h-a^h)*moment u a b 200 0 = (b^200-a^200)*moment u a b h 0 := by
    linarith only [t,s]
  apply mul_left_cancel₀ nonzero
  rw [commutation,factor]; ring

private def geom (x y : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => y*geom x y n+x^n

private theorem geom_eq (x y : ℤ) (n : ℕ) :
    (x-y)*geom x y n = x^n-y^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp only [geom,pow_succ]; linear_combination y*ih

private def alt25 (x y : ℤ) := geom x (-y) 25

private theorem alt25_eq (x y : ℤ) : (x+y)*alt25 x y = x^25+y^25 := by
  change (x+y)*geom x (-y) 25 = _
  rw [← sub_neg_eq_add, geom_eq]
  ring

private theorem alt25_lower {x y : ℤ} (hy : 0 < y) (hlt : y < x) :
    x^24 < 2*alt25 x y := by
  have hx : 0 < x := by omega
  have ident := alt25_eq x y
  have pos : 0 < alt25 x y := pos_of_mul_pos_right (by rw [ident]; positivity) (by omega)
  apply lt_of_mul_lt_mul_left (a:=x) _ hx.le
  calc x*x^24 = x^25 := by ring
       _ ≤ x^25+y^25 := le_add_of_nonneg_right (pow_nonneg hy.le _)
       _ = (x+y)*alt25 x y := ident.symm
       _ < _ := by linarith only [mul_lt_mul_of_pos_right (show x+y < 2*x by omega) pos]


def eight (i : ℕ) : ℤ := if i%8=2 ∨ i%8=4 then 2 else 1
def fifty (i : ℕ) : ℤ :=
  if i%50=1 ∨ i%50=3 ∨ i%50=5 ∨ i%50=7 ∨ i%50=39 then 1 else 0

private theorem repairedSum_split (a b : ℤ) (n i : ℕ) :
    repairedSum a b n i = moment eight a b n i + moment fifty a b n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split (j : ℕ) : (2:ℤ)^flag j = eight j + fifty j := by
      unfold flag eight fifty
      split_ifs <;> first | decide | omega
    simp only [repairedSum,moment,ih,split]; ring


/-- The same two homogeneous factors used in the Wave 5 period-8/50 construction. -/
def commonFactor (a b : ℤ) := alt25 (b^2) (a^2)*alt25 (b^4) (a^4)

def quotientD (a b : ℤ) := (b^50-a^50)*((b^2+a^2)*(b^4+a^4))

def quotientSum (a b : ℤ) :=
  geom (b^2) (a^2) 25 * moment eight a b 8 0 +
    ((b^2+a^2)*(b^4+a^4))* moment fifty a b 50 0

/-- The common factor, both exact quotients, and the strict size bound. The actual
numerator of the initial valley has the additional factor `a - 2^k`. -/
theorem repaired_quotient {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    b^200-a^200 = commonFactor a b * quotientD a b ∧
    repairedSum a b 200 0 = commonFactor a b * quotientSum a b ∧
    b^144 < 4*commonFactor a b := by
  let F := alt25 (b^2) (a^2)*alt25 (b^4) (a^4)
  let z := (b^2+a^2)*(b^4+a^4)
  let q := geom (b^2) (a^2) 25
  have factor_alt : F*z = (b^50+a^50)*(b^100+a^100) := by
    calc F*z = ((b^2+a^2)*alt25 (b^2) (a^2))*((b^4+a^4)*alt25 (b^4) (a^4)) := by dsimp [F,z]; ring
         _ = _ := by rw [alt25_eq,alt25_eq]; ring
  have g : (b^2-a^2)*q = b^50-a^50 := by
    change (b^2-a^2)*geom (b^2) (a^2) 25 = _
    rw [geom_eq]
    ring
  have f50 : b^200-a^200 = (b^50-a^50)*(F*z) := by rw [factor_alt]; ring
  have f8 : b^200-a^200 = (b^8-a^8)*(F*q) := by
    rw [f50,← g]
    dsimp only [z]
    ring
  have diff (h : ℕ) (hh : h ≠ 0) : b^h-a^h ≠ 0 := (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le hh)).ne'

  have e₈ := periodic_quotient (u:=eight) (h:=8)
    (by intro i; simp [eight]) (by intro i; simp [eight,Nat.add_mod])
    (diff _ (by decide)) f8
  have e₅₀ := periodic_quotient (u:=fifty) (h:=50)
    (by intro i; simp [fifty]) (by intro i; simp [fifty,Nat.add_mod])
    (diff _ (by decide)) f50
  refine ⟨?_,?_,?_⟩
  · change b^200-a^200 = F*((b^50-a^50)*z)
    rw [f50]; ring
  · rw [repairedSum_split,e₈,e₅₀]
    change F*(q*_) + F*(z*_) = F*(q*_+z*_)
    ring
  change b^144 < 4*F
  have e₂ := alt25_lower (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le (by decide : 2 ≠ 0))
  have e₄ := alt25_lower (pow_pos ha 4) (pow_lt_pow_left₀ hab ha.le (by decide : 4 ≠ 0))
  have hb : 0 < b := ha.trans hab
  calc b^144 = (b^2)^24*(b^4)^24 := by ring
       _ < (2*alt25 (b^2) (a^2))*(2*alt25 (b^4) (a^4)) :=
         (mul_lt_mul_of_pos_right e₂ (by positivity)).trans
           (mul_lt_mul_of_pos_left e₄ ((by positivity : 0 < (b^2)^24).trans e₂))
       _ = _ := by ring


private theorem pow_cast_mod (x e m r : ℕ) (hm : Nat.powMod x e m = r) :
    (x : ZMod m)^e = r := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, hm]

private theorem moment_cast {m : ℕ} (u : ℕ → ℤ) (a b : ℤ) (n i : ℕ)
    (A B : ZMod m) (ea : (a : ZMod m) = A) (eb : (b : ZMod m) = B) :
    ((moment u a b n i : ℤ) : ZMod m) =
      (List.range n).foldl (fun (v : ZMod m) j => A*v+B^j*(u (i+j) : ZMod m)) 0 := by
  induction n with
  | zero => simp [moment]
  | succ n ih => simp [moment, List.range_succ, ih, ea, eb]

private theorem geom_cast {m : ℕ} (x y : ℤ) (n : ℕ) (X Y : ZMod m)
    (ex : (x : ZMod m) = X) (ey : (y : ZMod m) = Y) :
    ((geom x y n : ℤ) : ZMod m) =
      (List.range n).foldl (fun (v : ZMod m) j => Y*v+X^j) 0 := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp [geom, List.range_succ, ih, ex, ey]

/-- The product of all seven residual primes up to 1000 divides both quotient
integers, after removing the symbolic common factor. -/
theorem repaired_residues :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    (1983800176765 : ℤ) ∣ quotientD a b ∧
    (1983800176765 : ℤ) ∣ (a-2^giantK)*quotientSum a b := by
  let m := 1983800176765
  let a := (3:ℤ)^giantK
  let b := (2:ℤ)^giantS
  have ea : (a : ZMod m) = 1788226751216 := by
    simpa [a] using pow_cast_mod 3 giantK m 1788226751216 (by decide +kernel)
  have eb : (b : ZMod m) = 1775681110202 := by
    simpa [b] using pow_cast_mod 2 giantS m 1775681110202 (by decide +kernel)
  have ec : (2 : ZMod m)^giantK = 1689318513591 := by
    simpa using pow_cast_mod 2 giantK m 1689318513591 (by decide +kernel)
  change (m:ℤ) ∣ quotientD a b ∧ (m:ℤ) ∣ (a-2^giantK)*quotientSum a b
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [quotientD,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,ea,eb]
    decide +kernel
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have ea₂ := congrArg (· ^ 2) ea
    have eb₂ := congrArg (· ^ 2) eb
    simp only [← Int.cast_pow] at ea₂ eb₂
    simp only [quotientSum,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,
      moment_cast eight a b 8 0 _ _ ea eb, moment_cast fifty a b 50 0 _ _ ea eb,
      geom_cast (b^2) (a^2) 25 _ _ eb₂ ea₂, ea,eb,ec]
    decide +kernel

/-- After exact cancellation, this is the value at the unmarked cut. -/
theorem repaired_cut_quotient (k s : ℕ) (hab : (3:ℤ)^k < 2^s) :
    let a := (3:ℤ)^k
    let b := (2:ℤ)^s
    repairedValley k s 0 = (↑((a-2^k)*quotientSum a b) : ℚ) / ↑(quotientD a b) := by
  let a := (3:ℤ)^k
  let b := (2:ℤ)^s
  have ⟨hD,hS,hF⟩ := repaired_quotient (a:=a) (b:=b) (by dsimp [a]; positivity) hab
  have hpos : 0 < b^144 := by dsimp [b]; positivity
  have hn : (↑(commonFactor a b) : ℚ) ≠ 0 := by exact_mod_cast (show commonFactor a b ≠ 0 by omega)
  change ((↑((a-2^k)*repairedSum a b 200 0) : ℚ) /
      ↑((b^200-a^200)*repairedWeight 0)) = (↑((a-2^k)*quotientSum a b) : ℚ) / ↑(quotientD a b)
  rw [show repairedWeight 0 = 1 by decide, mul_one,hD,hS]
  push_cast
  rw [← mul_assoc, mul_comm ((a:ℚ) - 2^k), mul_assoc]
  exact mul_div_mul_left _ _ hn

/-- A residual modulus repairs the full common factor exactly when both
quotients vanish modulo that modulus, even when it shares primes with F. -/
theorem quotient_repair_iff {a b : ℤ} (ha : 0 < a) (hab : a < b) (c p : ℤ) :
    (commonFactor a b * p ∣ b^200 - a^200 ∧
      commonFactor a b * p ∣ c * repairedSum a b 200 0) ↔
    (p ∣ quotientD a b ∧ p ∣ c * quotientSum a b) := by
  obtain ⟨hd, hn, size⟩ := repaired_quotient ha hab
  have hb : 0 < b^144 := pow_pos (ha.trans hab) _
  have hf : commonFactor a b ≠ 0 := by omega
  rw [hd, hn, mul_left_comm c, mul_dvd_mul_iff_left hf, mul_dvd_mul_iff_left hf]

private theorem obstruction_mod (a b : ℤ) (k : ℕ)
    (ea : (a : ZMod 11551) = 3850) (eb : (b : ZMod 11551) = 8433)
    (ec : (2:ZMod 11551)^k = 5776) :
    (quotientD a b : ZMod 11551) = 0 ∧
    (↑((a-2^k)*quotientSum a b) : ZMod 11551) = 4189 := by
  constructor
  · simp only [quotientD,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,ea,eb]
    decide +kernel
  · have ea₂ := congrArg (· ^ 2) ea
    have eb₂ := congrArg (· ^ 2) eb
    simp only [← Int.cast_pow] at ea₂ eb₂
    simp only [quotientSum,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,
      moment_cast eight a b 8 0 _ _ ea eb, moment_cast fifty a b 50 0 _ _ ea eb,
      geom_cast (b^2) (a^2) 25 _ _ eb₂ ea₂, ea,eb,ec]
    decide +kernel

/-- The seven repaired primes leave a specific obstruction at 11551. -/
theorem repaired_fractional (z : ℤ) : repairedValley giantK giantS 0 ≠ z := by
  let a := (3:ℤ)^giantK
  let b := (2:ℤ)^giantS
  have castGap (k s : ℕ) (h : (3:ℕ)^k < 2^s) : (3:ℤ)^k < 2^s := by exact_mod_cast h
  have hab : a < b := castGap giantK giantS giant_power_gap.1
  have := repaired_cut_quotient giantK giantS hab
  intro eqn
  have hr : (↑((a-2^giantK)*quotientSum a b) : ℚ) / ↑(quotientD a b) = z := this.symm.trans eqn
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := ha.trans hab
  have hd : 0 < quotientD a b := by
    apply mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide : 50 ≠ 0)))
    positivity
  have h : (a-2^giantK)*quotientSum a b = z*quotientD a b := by
    exact_mod_cast (div_eq_iff (by exact_mod_cast hd.ne' : (quotientD a b : ℚ) ≠ 0)).mp hr
  have ⟨zero,remn⟩ := obstruction_mod a b giantK
    (by simpa [a] using pow_cast_mod 3 giantK 11551 3850 (by decide +kernel))
    (by simpa [b] using pow_cast_mod 2 giantS 11551 8433 (by decide +kernel))
    (by simpa using pow_cast_mod 2 giantK 11551 5776 (by decide +kernel))
  rw [h, Int.cast_mul, zero, mul_zero] at remn
  exact (by decide : (0:ZMod 11551) ≠ 4189) remn

open Collatz.Theory
open Collatz.Wave1.AdelicSpectral.RationalWords
open Collatz.Wave5.CycleForcingLatticeAndGluing (circuitBits)

/-- The 200 positive rise/fall pairs defining the repaired word. -/
def repairedCircuits (k s : ℕ) : List Circuit :=
  (List.range 200).map fun i => ⟨k, s-k+flag (i+1)-flag i⟩

private theorem rise_add (k : ℕ) : wordAdd (List.replicate k true) = (3:ℤ)^k - 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, wordAdd, wordMul_eq, List.count_replicate_self, ih, pow_succ]
    ring

private theorem circuit_coeff (cs : List Circuit) :
    (circuitBits cs).length = circuitSteps cs ∧
    (circuitBits cs).count true = circuitOdds cs ∧
    wordAdd (circuitBits cs) = circuitOffset cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    change _ ∧ _ ∧ wordAdd ((List.replicate c.rise true ++ List.replicate c.fall false) ++
      circuitBits cs) = circuitOffset (c :: cs)
    rw [Collatz.Wave6.CycleForcingSphereGluing.offset_cat, Collatz.Wave6.CycleForcingSphereGluing.offset_cat, wordMul_eq, wordMul_eq, rise_add, Collatz.Wave6.CycleForcingSphereGluing.even_offset, ih.2.2, ih.2.1]
    have hle : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    simpa [circuitBits, circuitOdds, circuitSteps, circuitOffset, List.count_replicate,
      Nat.cast_sub hle, mul_comm, Nat.add_assoc, ih.1, ih.2.1] using
      (show (circuitBits cs).length = circuitSteps cs ∧
         (circuitBits cs).count true = circuitOdds cs from ⟨ih.1,ih.2.1⟩)

private theorem affine_chain (cs : List Circuit) (i : ℕ) (X : ℕ → ℚ)
    (steps : ∀ j c, cs[j]? = some c →
      2^(c.rise+c.fall)*X (i+j+1) = 3^c.rise*X (i+j)+(3^c.rise-2^c.rise)) :
    2^(circuitSteps cs)*X (i+cs.length) =
      3^(circuitOdds cs)*X i + (circuitOffset cs : ℚ) := by
  induction cs generalizing i with
  | nil => simp [circuitOffset,circuitOdds,circuitSteps]
  | cons c cs ih =>
    have one := steps 0 c rfl
    simp only [Nat.add_zero] at one
    have tail := ih (i+1) (by
      intro j d hd
      simpa only [show i+1+j = i+(j+1) by omega] using steps (j+1) d hd)
    have ht : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    change (2:ℚ)^((c.rise+c.fall)+circuitSteps cs)*X (i+(cs.length+1)) =
      3^(c.rise+circuitOdds cs)*X i + (↑(3^(circuitOdds cs)*(3^c.rise-2^c.rise)+
        2^(c.rise+c.fall)*circuitOffset cs) : ℚ)
    rw [show i+(cs.length+1) = i+1+cs.length by omega]
    push_cast [Nat.cast_sub ht]
    linear_combination (2:ℚ)^(c.rise+c.fall)*tail + (3:ℚ)^(circuitOdds cs)*one

private theorem repaired_word {k s : ℕ} (hk : 0 < k) (X : ℕ → ℚ) (closed : X 200 = X 0)
    (stepEq : ∀ i, 2^(k+(s-k+flag (i+1)-flag i))*X (i+1) = 3^k*X i+(3^k-2^k)) :
    let w := circuitBits (repairedCircuits k s)
    let D := (2:ℤ)^w.length - wordMul w
    follows w D (wordAdd w) (wordAdd w) ∧ (wordAdd w : ℚ)/(D:ℚ) = X 0 := by
  let cs := repairedCircuits k s
  let w := circuitBits cs
  have hc : cs.length = 200 := by simp [cs,repairedCircuits]
  have hw : w ≠ [] := by
    intro h
    have hm : (⟨k, s-k+flag 1-flag 0⟩ : Circuit) ∈ cs := by
      apply List.mem_map.mpr
      exact ⟨0,by decide,rfl⟩
    have hnil := List.flatMap_eq_nil_iff.mp h _ hm
    have hlen := congrArg List.length hnil
    simp at hlen
    omega
  refine ⟨periodic_witness w hw,?_⟩
  have hd := period_denom_odd w hw
  have hne : (2:ℤ)^w.length - wordMul w ≠ 0 := by omega
  have eqn := affine_chain cs 0 X (by
    intro j c hj
    have lim : j < 200 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    have ec : (repairedCircuits k s)[j]? = some ⟨k, s-k+flag (j+1)-flag j⟩ := by
      simp [repairedCircuits,List.getElem?_map,List.getElem?_range lim]
    have := Option.some.inj (hj.symm.trans ec)
    subst c
    simpa only [Nat.zero_add] using stepEq j)
  rw [Nat.zero_add,hc,closed] at eqn
  change (wordAdd w : ℚ)/(↑((2:ℤ)^w.length-wordMul w):ℚ) = X 0
  apply (div_eq_iff (by exact_mod_cast hne : (↑((2:ℤ)^w.length-wordMul w):ℚ) ≠ 0)).mpr
  dsimp only [w]
  rw [wordMul_eq,(circuit_coeff cs).1,(circuit_coeff cs).2.1,(circuit_coeff cs).2.2]
  push_cast
  linarith only [eqn]

/-- The giant affine fixed point is the rational point following the actual
concatenated 200-circuit shortcut word, in the odd-denominator numerator model. -/
theorem giant_repaired_parity :
    let w := circuitBits (repairedCircuits giantK giantS)
    let D := (2:ℤ)^w.length-wordMul w
    follows w D (wordAdd w) (wordAdd w) ∧
      (wordAdd w : ℚ)/(D:ℚ) = repairedValley giantK giantS 0 :=
  repaired_word (by decide) (repairedValley giantK giantS) (giant_repaired_valleys 0).1
    (fun i => (giant_repaired_valleys i).2.2)

end Collatz.Wave6.Repair

namespace Collatz.Wave6.CycleForcingSphereGluing

open Collatz.Theory

/-- On the ordinary Collatz clock this is the first strict floor violation. -/
def FirstBelow (B x t : ℕ) : Prop :=
  iter t x < B ∧ ∀ i : Fin t, B ≤ iter i x

private instance (B x t : ℕ) : Decidable (FirstBelow B x t) := by
  unfold FirstBelow
  infer_instance

/-- The two bounded CRT representatives of Wave 5F hit the external verified range. -/
theorem ramp_first_floor_crossings :
    FirstBelow (2^71) 38685626227676764676873471 278 ∧
    iter 278 38685626227676764676873471 = 1873433906082689792677 ∧
    FirstBelow (2^71) 38685626228498017459846655 206 ∧
    iter 206 38685626228498017459846655 = 1440665158077096079001 := by
  decide +kernel

/-- Allow every binary boundary adjustment after the fixed four circuits.
This includes every actual switch pattern on either prefix. -/
def frontArc (rises : List ℕ) (mask : ℕ) : List Circuit :=
  let flag i := if 5 ≤ i ∧ mask.testBit (i-5) then 1 else 0
  rises.zipIdx.map fun (r,i) => ⟨r, 2 + flag (i+1) - flag i⟩

def rampCap : ℕ := 5296673413428764729312537490

private def BoundCert (cs : List Circuit) : Prop :=
  let A := 3^circuitOdds cs
  let B := 2^circuitSteps cs
  let C := circuitOffset cs
  let r := ((-(C:ℤ) * Nat.gcdA A B) % B).toNat
  rampCap ≤ r ∧ r < B ∧ (A*r+C)%B = 0

private instance (cs : List Circuit) : Decidable (BoundCert cs) := by
  unfold BoundCert
  infer_instance

private theorem prefix_bound {cs : List Circuit} {x y : ℕ} (path : CircuitPath x cs y)
    (cert : BoundCert cs) : rampCap ≤ x := by
  let A := 3^circuitOdds cs
  let B := 2^circuitSteps cs
  let C := circuitOffset cs
  let r := ((-(C:ℤ)*Nat.gcdA A B)%B).toNat
  obtain ⟨lo,hi,zero⟩ : rampCap ≤ r ∧ r < B ∧ (A*r+C)%B = 0 := cert
  have aff : B*y = A*x+C := path.affine
  have eqn : A*x+C ≡ A*r+C [MOD B] := by
    change (A*x+C)%B = (A*r+C)%B
    rw [← aff, zero, Nat.mul_mod_right]
  have cop : Nat.gcd B A = 1 := (by decide : Nat.Coprime 2 3).pow _ _
  have res := Nat.ModEq.cancel_left_of_coprime cop (eqn.add_right_cancel' C)
  change x%B = r%B at res
  rw [Nat.mod_eq_of_lt hi] at res
  exact lo.trans (res ▸ Nat.mod_le x B)

/-- For both ramp profiles, the initial dyadic prefix alone exceeds the cap on
a possible minimum, even if every unprotected early boundary is switchable. -/
theorem ramp_front_exclusions :
    (∀ j : Fin 32, ∀ x y, CircuitPath x (frontArc [8,8,9,9,10,11,12,14,17] j) y →
      rampCap ≤ x) ∧
    (∀ j : Fin 8, ∀ x y, CircuitPath x (frontArc [9,9,11,11,12,14,17] j) y →
      rampCap ≤ x) := by
  have h₁ : ∀ j : Fin 32, BoundCert (frontArc [8,8,9,9,10,11,12,14,17] j) := by decide +kernel
  have h₂ : ∀ j : Fin 8, BoundCert (frontArc [9,9,11,11,12,14,17] j) := by decide +kernel
  exact ⟨fun j _ _ h => prefix_bound h (h₁ j), fun j _ _ h => prefix_bound h (h₂ j)⟩

/-- A cut followed by an oversized rise cannot be the bounded integer minimum. -/
theorem oversized_rise_excludes_cut {x y C : ℕ} {c : Circuit} (path : c.Fits x y)
    (big : C < 2^c.rise) : C ≤ x := by
  obtain ⟨a,_,_,ha,_,_⟩ := path
  have pos : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha
  have h := Nat.mul_le_mul_left (2^c.rise) pos
  omega

/-- With the giant equal rise, every possible integer valley exceeds the
short-signature minimum cap, independently of the entire fall pattern. -/
theorem giant_equal_rise_cut {x y f : ℕ}
    (path : (⟨Collatz.Wave5.CycleForcingLatticeAndGluing.giantK, f⟩ : Circuit).Fits x y) :
    rampCap ≤ x := by
  apply oversized_rise_excludes_cut path
  exact lt_of_lt_of_le (by decide : rampCap < 2^100)
    (Nat.pow_le_pow_right (by decide) (by decide : 100 ≤ Collatz.Wave5.CycleForcingLatticeAndGluing.giantK))

end Collatz.Wave6.CycleForcingSphereGluing

namespace Collatz.Wave6.CycleForcingSphereGluing

/-- With marker one and zero last coordinate, the exact squared norm of an
encoded mask is n+1. In particular the 36-switch benchmark lies on sphere 37. -/
theorem centered_mask_norm {n : ℕ} (b : Fin n → Bool) :
    (∑ i, (2*bitValue (b i)-1)^2) + 1 = (n : ℤ)+1 := by
  have unit (i : Fin n) : (2*bitValue (b i)-1)^2 = 1 := by cases b i <;> decide
  simp [unit]

/-- Exact incoming depth of an integer at the end of a fall. -/
def IncomingDepth (L x d : ℕ) : Prop :=
  3^d ∣ 2^L*x+1 ∧ ¬3^(d+1) ∣ 2^L*x+1

private theorem certifyDepth (L x d : ℕ)
    (pass : (Nat.powMod 2 L (3^d)*x+1) % 3^d = 0)
    (fail : (Nat.powMod 2 L (3^(d+1))*x+1) % 3^(d+1) ≠ 0) : IncomingDepth L x d := by
  have eqn (m : ℕ) : (2^L*x+1)%m = (Nat.powMod 2 L m*x+1)%m := by
    have h : Nat.powMod 2 L m ≡ 2^L [MOD m] := by simp [Nat.ModEq,Nat.powMod_def]
    exact ((h.mul_right x).add_right 1).symm
  exact ⟨Nat.dvd_of_mod_eq_zero ((eqn _).trans pass),
    fun h => fail ((eqn _).symm.trans (Nat.mod_eq_zero_of_dvd h))⟩

/-- The four separately adjustable final falls in the two-ramp experiments,
paired with their actual bounded CRT representatives. -/
theorem twin_ramp_arrival_depths :
    IncomingDepth 120461877153056953142144397030 77379845013380273227282943 67 ∧
    IncomingDepth 80463611308424008909394040252 38689922506690136613641471 66 ∧
    IncomingDepth 129898819281959943276112223196 78110845541482128720952319 65 ∧
    IncomingDepth 91360136976606276882946018908 39055422770741064360476159 65 := by
  refine ⟨certifyDepth _ _ _ ?_ ?_, certifyDepth _ _ _ ?_ ?_,
    certifyDepth _ _ _ ?_ ?_, certifyDepth _ _ _ ?_ ?_⟩ <;> decide +kernel

end Collatz.Wave6.CycleForcingSphereGluing

#print axioms Collatz.Wave6.CycleForcingSphereGluing.three_tail_sensitivity
#print axioms Collatz.Wave6.CycleForcingSphereGluing.simultaneous_arrivals
#print axioms Collatz.Wave6.CycleForcingSphereGluing.linked_terminal_digits
#print axioms Collatz.Wave6.CycleForcingSphereGluing.raw_floor_of_verified_range
#print axioms Collatz.Wave6.CycleForcingSphereGluing.centered_mask_iff
#print axioms Collatz.Wave6.CycleForcingSphereGluing.shifted_sphere_bijection
#print axioms Collatz.Wave6.Repair.giant_repaired_valleys
#print axioms Collatz.Wave6.Repair.repaired_falls_primitive
#print axioms Collatz.Wave6.Repair.repaired_quotient
#print axioms Collatz.Wave6.Repair.repaired_residues
#print axioms Collatz.Wave6.Repair.repaired_cut_quotient
#print axioms Collatz.Wave6.Repair.quotient_repair_iff
#print axioms Collatz.Wave6.Repair.repaired_fractional
#print axioms Collatz.Wave6.Repair.giant_repaired_parity
#print axioms Collatz.Wave6.CycleForcingSphereGluing.ramp_first_floor_crossings
#print axioms Collatz.Wave6.CycleForcingSphereGluing.ramp_front_exclusions
#print axioms Collatz.Wave6.CycleForcingSphereGluing.oversized_rise_excludes_cut
#print axioms Collatz.Wave6.CycleForcingSphereGluing.giant_equal_rise_cut
#print axioms Collatz.Wave6.CycleForcingSphereGluing.centered_mask_norm
#print axioms Collatz.Wave6.CycleForcingSphereGluing.twin_ramp_arrival_depths
