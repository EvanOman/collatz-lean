import Collatz.Statement

/-!
# Odd Syracuse iterates and shortcut circuits

For a circuit path, `circuitOdds` counts odd inputs, `circuitSteps` counts shortcut
steps, and `circuitTicks` counts standard steps in `Collatz.Statement`. All powers
and products live in the naturals. The residue results use the inverse of two
modulo a power of three, and the ratio bounds use cleared integer inequalities.
-/

namespace Collatz.Theory

/-- The pair `(a,u)` obtained by stripping all factors of two from a positive integer. -/
private def stripTwos (n : Nat) : Nat × Nat :=
  if h : 0 < n ∧ n % 2 = 0 then
    let p := stripTwos (n / 2)
    (p.1 + 1, p.2)
  else (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem stripTwos_spec (n : Nat) (hn : 0 < n) :
    2 ^ (stripTwos n).1 * (stripTwos n).2 = n ∧ (stripTwos n).2 % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stripTwos]
    split
    · rename_i he
      have hhalf : 0 < n / 2 := by omega
      obtain ⟨hm, ho⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide)) hhalf
      dsimp only
      constructor
      · rw [Nat.pow_succ, Nat.mul_right_comm, hm]
        omega
      · exact ho
    · simp only [Nat.pow_zero, Nat.one_mul, true_and]
      omega

/-- The exponent of two in `3*n+1`. -/
def syrExp (n : Nat) : Nat := (stripTwos (3 * n + 1)).1

/-- The odd part of `3*n+1`. On odd positive inputs this is Tao's Syracuse map. -/
def syrStep (n : Nat) : Nat := (stripTwos (3 * n + 1)).2

theorem syrStep_factor (n : Nat) : 2 ^ syrExp n * syrStep n = 3 * n + 1 :=
  (stripTwos_spec _ (by omega)).1

theorem syrStep_odd (n : Nat) : syrStep n % 2 = 1 :=
  (stripTwos_spec _ (by omega)).2

theorem syrStep_eq_div (n : Nat) : syrStep n = (3 * n + 1) / 2 ^ syrExp n := by
  rw [← syrStep_factor, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

/-- Exact valuation, including maximality. -/
theorem syrExp_exact (n : Nat) :
    2 ^ syrExp n ∣ 3 * n + 1 ∧ ¬ 2 ^ (syrExp n + 1) ∣ 3 * n + 1 := by
  rw [← syrStep_factor, Nat.pow_succ]
  refine ⟨Nat.dvd_mul_right _ _, ?_⟩
  intro ⟨z, hz⟩
  rw [Nat.mul_assoc] at hz
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hz
  have ho := syrStep_odd n
  omega

theorem syrExp_pos {n : Nat} (hn : n % 2 = 1) : 0 < syrExp n := by
  by_cases he : syrExp n = 0
  · have hf := syrStep_factor n
    simp [he] at hf
    have ho := syrStep_odd n
    omega
  · omega

/-- Odd natural numbers are automatically positive. -/
abbrev OddNat := {n : Nat // n % 2 = 1}

/-- Syracuse as an endomorphism of the actual state space of odd positive integers. -/
def oddSyrStep (n : OddNat) : OddNat := ⟨syrStep n.val, syrStep_odd _⟩

/-- Apply `k` odd-to-odd transitions. -/
def syrIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => syrIter k (syrStep n)

/-- Chronologically ordered list of the exact valuations on a Syracuse path. -/
def syrPath : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => syrExp n :: syrPath k (syrStep n)

theorem syrPath_length (k n : Nat) : (syrPath k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [syrPath, ih]

private theorem standardHalves (a u : Nat) : Collatz.iter a (2 ^ a * u) = u := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Collatz.iter]
    simpa [Collatz.step] using ih

private theorem standardAdd (a b n : Nat) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

theorem syrStep_eq_iter {n : Nat} (hn : n % 2 = 1) :
    syrStep n = Collatz.iter (syrExp n + 1) n := by
  rw [Collatz.iter, Collatz.step, ite_eq_right (by omega), ← syrStep_factor, standardHalves]

/-- The standard map uses one odd step and exactly `a_i` even steps per transition. -/
theorem syrIter_eq_iter (k n : Nat) (hn : n % 2 = 1) :
    syrIter k n = Collatz.iter (k + (syrPath k n).sum) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [syrIter, syrPath, List.sum_cons]
    rw [show k + 1 + (syrExp n + (syrPath k (syrStep n)).sum) =
      (syrExp n + 1) + (k + (syrPath k (syrStep n)).sum) by omega,
      standardAdd, ← syrStep_eq_iter hn, ih _ (syrStep_odd _)]

/-- Constant numerator after clearing the dyadic denominator of the path. -/
def syrOffset : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * syrOffset as

/-- Tao's pathwise affine identity with all denominators cleared. -/
theorem syrAffine (k n : Nat) : 2 ^ (syrPath k n).sum * syrIter k n =
    3 ^ k * n + syrOffset (syrPath k n) := by
  induction k generalizing n with
  | zero => simp [syrIter, syrPath, syrOffset]
  | succ k ih =>
    simp only [syrPath, syrIter, List.sum_cons, syrOffset, syrPath_length]
    rw [Nat.pow_add, Nat.mul_assoc, ih, Nat.mul_add,
      Nat.mul_left_comm (2 ^ syrExp n) (3 ^ k), syrStep_factor, Nat.mul_add,
      Nat.pow_succ, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]

theorem syrIter_odd (k n : Nat) (hn : n % 2 = 1) : syrIter k n % 2 = 1 := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih _ (syrStep_odd n)

/-- Iteration on the odd positive state space, with the same underlying orbit. -/
def oddSyrIter (k : Nat) (n : OddNat) : OddNat :=
  ⟨syrIter k n.val, syrIter_odd k n.val n.property⟩

/-- The representative of the inverse of two modulo `3^b`, including modulus one. -/
def syrInvTwo (b : Nat) : Nat := (3 ^ b + 1) / 2

theorem syrInvTwo_spec (b : Nat) : (syrInvTwo b * 2) % 3 ^ b = 1 % 3 ^ b := by
  have ho : 3 ^ b % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [show syrInvTwo b * 2 = 1 + 3 ^ b by unfold syrInvTwo; omega, Nat.add_mod_right]

/-- Sum over chronological positions `j=1,…,k` of
`3^(k-j) * u^(a_j+…+a_k)`. The unreduced representative works for every modulus. -/
def syrResidueSum (u : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length * u ^ (a + as.sum) + syrResidueSum u as

private theorem undoDen (q u a v : Nat) (hu : u * 2 % q = 1 % q) :
    (u ^ a * 2 ^ a * v) % q = v % q := by
  rw [← Nat.mul_pow, ← Nat.mod_mul_mod, Nat.pow_mod, hu, ← Nat.pow_mod,
    Nat.one_pow, Nat.mod_mul_mod, Nat.one_mul]

private theorem offsetRes (q u : Nat) (hu : u * 2 % q = 1 % q) (as : List Nat) :
    (u ^ as.sum * syrOffset as) % q = syrResidueSum u as % q := by
  induction as with
  | nil => simp [syrResidueSum, syrOffset]
  | cons a as ih =>
    simp only [List.sum_cons, syrOffset, syrResidueSum, Nat.mul_add]
    rw [Nat.mul_comm (u ^ (a + as.sum)) (3 ^ as.length)]
    apply Nat.add_mod_eq_add_mod_left
    rw [Nat.pow_add]
    calc
      _ = (u ^ a * 2 ^ a * (u ^ as.sum * syrOffset as)) % q := by ac_rfl
      _ = _ := (undoDen q u a _ hu).trans ih

/-- Forward transition modulo arbitrary `3^b`. The starting point contributes a
multiple of `3^k`, while the residue sum depends only on the valuation tuple. -/
theorem syrTransition (b k n : Nat) :
    syrIter k n % 3 ^ b =
      ((syrInvTwo b) ^ (syrPath k n).sum * (3 ^ k * n) +
        syrResidueSum (syrInvTwo b) (syrPath k n)) % 3 ^ b := by
  calc
    _ = ((syrInvTwo b) ^ (syrPath k n).sum * 2 ^ (syrPath k n).sum *
        syrIter k n) % 3 ^ b := (undoDen _ _ _ _ (syrInvTwo_spec b)).symm
    _ = _ := by
      rw [Nat.mul_assoc, syrAffine, Nat.mul_add]
      exact Nat.add_mod_eq_add_mod_left _ (offsetRes _ _ (syrInvTwo_spec _) _)

/-- At precision `b ≤ k`, the endpoint residue is exactly the positive suffix sum
of the valuation tuple. Taking `b=k` is Tao's deterministic offset formula. -/
theorem syrResidue {b k : Nat} (hb : b ≤ k) (n : Nat) :
    syrIter k n % 3 ^ b = syrResidueSum (syrInvTwo b) (syrPath k n) % 3 ^ b := by
  rw [syrTransition, Nat.add_mod, Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 hb) n) _)]
  simp

/-- The two-step case `3 ↦ 5 ↦ 1` detects a sign reversal or reversal of weights. -/
example : syrPath 2 3 = [1, 4] ∧ syrIter 2 3 % 9 = 1 ∧
    syrResidueSum (syrInvTwo 2) [1,4] % 9 = 1 := by
  simp [syrPath, syrIter, syrInvTwo, syrResidueSum, syrStep, syrExp, stripTwos]

/-! ## Shortcut circuits and their affine equations -/

/-- Run lengths in the shortcut convention: odd steps include the first halving. -/
structure Circuit where
  rise : Nat
  fall : Nat
deriving DecidableEq, Repr

/-- Exact endpoints of a maximal odd run followed by a maximal even run.
The intermediate peak is `3^c.rise * a - 1 = 2^c.fall * y`. -/
def Circuit.Fits (c : Circuit) (x y : Nat) : Prop :=
  ∃ a : Nat, 0 < c.rise ∧ 0 < c.fall ∧ x + 1 = 2^c.rise * a ∧
    2^c.fall * y + 1 = 3^c.rise * a ∧ y % 2 = 1

/-- Consecutive valley-to-valley circuits, with both endpoints explicit. -/
inductive CircuitPath : Nat → List Circuit → Nat → Prop
  | nil (n : Nat) : CircuitPath n [] n
  | cons {x y z : Nat} {c : Circuit} {cs : List Circuit} :
      c.Fits x y → CircuitPath y cs z → CircuitPath x (c :: cs) z

/-- Total odd shortcut steps and total shortcut period, respectively. -/
def circuitOdds (cs : List Circuit) : Nat := (cs.map Circuit.rise).sum

def circuitSteps (cs : List Circuit) : Nat :=
  (cs.map (fun c => c.rise + c.fall)).sum

/-- One summand per circuit. The first local offset is multiplied by all later
powers of three, and each later offset by the preceding powers of two. -/
def circuitOffset : List Circuit → Nat
  | [] => 0
  | c :: cs => 3 ^ circuitOdds cs * (3 ^ c.rise - 2 ^ c.rise) +
      2 ^ (c.rise + c.fall) * circuitOffset cs

/-- The closed-form valley-to-valley equation with all denominators cleared. -/
theorem Circuit.Fits.affine {c : Circuit} {x y : Nat} (h : c.Fits x y) :
    2 ^ (c.rise + c.fall) * y = 3 ^ c.rise * x + (3 ^ c.rise - 2 ^ c.rise) := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  have hs := Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide : 2 ≤ 3) c.rise)
  have he : 2 ^ c.rise * (2 ^ c.fall * y + 1) = 3 ^ c.rise * (x + 1) := by
    rw [hy, hx]; ac_rfl
  rw [Nat.pow_add]
  grind

/-- Iterating the chain equation, valid also on an open list of circuits. -/
theorem CircuitPath.affine {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    2 ^ circuitSteps cs * y = 3 ^ circuitOdds cs * x + circuitOffset cs := by
  induction h with
  | nil => simp [circuitSteps, circuitOdds, circuitOffset]
  | @cons x y z c cs h _ ih =>
    have he := h.affine
    simp only [circuitSteps, circuitOdds, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.pow_add 2, Nat.pow_add 3]
    change _ = _ + (3 ^ circuitOdds cs * _ + _)
    unfold circuitOdds at *
    calc
      _ = 2 ^ (c.rise + c.fall) * (2 ^ circuitSteps cs * z) := by rw [Nat.mul_assoc]; rfl
      _ = _ := by unfold circuitSteps; rw [ih]; grind

/-- The fundamental integer identity for a closed list of `m = cs.length` circuits. -/
theorem CircuitPath.fundamental {x : Nat} {cs : List Circuit} (h : CircuitPath x cs x) :
    (2 ^ circuitSteps cs - 3 ^ circuitOdds cs) * x = circuitOffset cs := by
  have he := h.affine
  rw [Nat.sub_mul]
  omega

/-- Recover the next valley from the starting valley and its run lengths. -/
def Circuit.next (c : Circuit) (x : Nat) : Nat :=
  (3 ^ c.rise * ((x+1) / 2^c.rise) - 1) / 2^c.fall

theorem Circuit.Fits.next_eq {c : Circuit} {x y : Nat} (h : c.Fits x y) : c.next x = y := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  unfold Circuit.next
  rw [hx, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), ← hy]
  simp [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]

/-- Starting valley for each successive circuit, preserving multiplicities. -/
def circuitValleys (x : Nat) : List Circuit → List Nat
  | [] => []
  | c :: cs => x :: circuitValleys (c.next x) cs

theorem CircuitPath.count_bounds {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    cs.length ≤ circuitOdds cs ∧ circuitOdds cs + cs.length ≤ circuitSteps cs := by
  induction h with
  | nil => simp [circuitSteps, circuitOdds]
  | @cons x y z c cs hc _ ih =>
    obtain ⟨_, hr, hf, _⟩ := hc
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem rise_numerator_bound (r N x : Nat) (hx : N ≤ x) :
    (3^r*x + (3^r - 2^r)) * N^r ≤ (3*N+1)^r * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    let b := 3^r*x + (3^r - 2^r)
    have h23 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
    have hsub := Nat.sub_add_cancel h23
    have hsub' := Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (r+1))
    rw [Nat.pow_succ, Nat.pow_succ 2] at hsub'
    have hrec : 3^(r+1)*x + (3^(r+1)-2^(r+1)) = 3*b + 2^r := by
      dsimp [b]; simp only [Nat.pow_succ]; grind
    have hN : 2^r * N ≤ b := by
      exact Nat.le_trans (Nat.mul_le_mul h23 hx) (Nat.le_add_right _ _)
    have hstep : (3*b + 2^r)*N ≤ (3*N+1)*b := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have he : 3*b*N = 3*N*b := by ac_rfl
      omega
    rw [hrec, Nat.pow_succ N, Nat.pow_succ (3*N+1)]
    calc
      _ = ((3*b + 2^r)*N)*N^r := by ac_rfl
      _ ≤ ((3*N+1)*b)*N^r := Nat.mul_le_mul_right _ hstep
      _ = (3*N+1)*(b*N^r) := Nat.mul_assoc .. 
      _ ≤ (3*N+1)*((3*N+1)^r*x) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem path_weight_bound {N : Nat} (A B : Circuit → Nat)
    (block : ∀ {c : Circuit} {x y : Nat}, c.Fits x y → N ≤ x → A c * y ≤ B c * x)
    {x y : Nat} {cs : List Circuit} (hp : CircuitPath x cs y)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    (cs.map A).prod * y ≤ (cs.map B).prod * x := by
  induction hp with
  | nil => simp
  | @cons x y z c cs hc _ ih =>
    simp only [circuitValleys, hc.next_eq, List.mem_cons] at floor
    have hh := block hc (floor x (.inl rfl))
    have ht := ih (fun v hv => floor v (.inr hv))
    simp only [List.map_cons, List.prod_cons]
    calc
      _ = A c * ((cs.map A).prod * z) := Nat.mul_assoc ..
      _ ≤ A c * ((cs.map B).prod * y) := Nat.mul_le_mul_left _ ht
      _ = (cs.map B).prod * (A c * y) := by ac_rfl
      _ ≤ (cs.map B).prod * (B c * x) := Nat.mul_le_mul_left _ hh
      _ = _ := by ac_rfl

private theorem weight_product (base : Nat) (f : Circuit → Nat) (cs : List Circuit) :
    (cs.map (fun c => base ^ f c)).prod = base ^ (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.pow_add]

private theorem paired_products (A B : Circuit → Nat) (cs : List Circuit) :
    (cs.map (fun c => A c * B c)).prod = (cs.map A).prod * (cs.map B).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private theorem offset_pos {x y : Nat} {c : Circuit} {cs : List Circuit}
    (h : CircuitPath x (c :: cs) y) : 0 < circuitOffset (c :: cs) := by
  cases h with
  | cons hc _ =>
    obtain ⟨_, hr, _⟩ := hc
    have ht := Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.ne_of_gt hr)
    have ho := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n := circuitOdds cs))
      (Nat.sub_pos_of_lt ht)
    unfold circuitOffset
    omega

/-- Eliahou's S/K window, in exact integer arithmetic. For floor N > 0 the
upper endpoint reads S/K ≤ log₂(3+1/N); it includes equality for the trivial
cycle at N=1. S counts shortcut steps, K counts odd inputs. -/
theorem CircuitPath.eliahou_bounds {x N : Nat} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    3 ^ circuitOdds cs < 2 ^ circuitSteps cs ∧
    2 ^ circuitSteps cs * N ^ circuitOdds cs ≤ (3*N+1) ^ circuitOdds cs := by
  have xpos : 0 < x := by
    cases cs with
    | nil => contradiction
    | cons c cs => exact Nat.lt_of_lt_of_le hN (floor x (by simp [circuitValleys]))
  constructor
  · have ho : 0 < circuitOffset cs := by
      cases cs with
      | nil => contradiction
      | cons c cs => exact offset_pos hp
    have he := hp.affine
    exact Nat.lt_of_mul_lt_mul_right (show 3^circuitOdds cs*x < 2^circuitSteps cs*x by omega)
  · let A := fun c : Circuit => 2^(c.rise+c.fall) * N^c.rise
    let B := fun c : Circuit => (3*N+1)^c.rise
    have hw := path_weight_bound A B (N := N) (fun {c x y} hc hx => by
      dsimp [A, B]
      rw [Nat.mul_right_comm, hc.affine]
      exact rise_numerator_bound _ _ _ hx) hp floor
    apply Nat.le_of_mul_le_mul_right _ xpos
    unfold A B at hw
    rw [paired_products (fun c : Circuit => 2^(c.rise+c.fall)) (fun c => N^c.rise),
      weight_product, weight_product, weight_product] at hw
    exact hw

/-- Since every falling run takes at least one step, the Eliahou upper endpoint
also gives (K+m)/K ≤ log₂(3+1/N), a lower bound on K/m. -/
theorem CircuitPath.odd_per_valley_bound {x N : Nat} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    2 ^ (circuitOdds cs + cs.length) * N ^ circuitOdds cs ≤ (3*N+1)^circuitOdds cs := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    hp.count_bounds.2)) (hp.eliahou_bounds hne hN floor).2

/-! ## Bounds from the least valley -/
private theorem Circuit.Fits.peak_growth {c : Circuit} {x y p q : Nat} (h : c.Fits x y)
    (hqp : q ≤ p) (hlog : 3 ^ q ≤ 2 ^ p) : (2^c.fall*y+1)^q ≤ (x+1)^p := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  have ha : 0 < a := by
    cases a with
    | zero => simp at hx
    | succ => omega
  rw [hy]
  calc
    _ = (3^q)^c.rise * a^q := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm c.rise q, Nat.pow_mul]
    _ ≤ (2^p)^c.rise * a^p := Nat.mul_le_mul (Nat.pow_le_pow_left hlog _)
      (Nat.pow_le_pow_right ha hqp)
    _ = (x+1)^p := by rw [hx, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm p c.rise, Nat.pow_mul]

/-- Upper bounds for log₂(3) can be supplied by exact integers (3^q ≤ 2^p).
The resulting exponent p/q can approach log₂(3) from above. -/
theorem Circuit.Fits.valley_growth {c : Circuit} {x y p q : Nat} (h : c.Fits x y)
    (hqp : q ≤ p) (hlog : 3 ^ q ≤ 2 ^ p) : (y+1)^q ≤ (x+1)^p := by
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_mul_of_pos_left y
    (Nat.pow_pos (by decide : 0 < 2)))) _) (h.peak_growth hqp hlog)

/-- `2*y+1` fits below the peak plus one. This retains a uniform margin as
p/q decreases to log₂3. -/
theorem Circuit.Fits.doubled_valley_growth {c : Circuit} {x y p q : Nat} (h : c.Fits x y)
    (hqp : q ≤ p) (hlog : 3 ^ q ≤ 2 ^ p) : (2*y+1)^q ≤ (x+1)^p := by
  have hf := h.choose_spec.2.1
  have hf2 : 2 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ c.fall from hf)
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right y hf2)) _)
    (h.peak_growth hqp hlog)

/-- Strict Hercher valley growth at every rational upper approximation
p/q to log₂3 in [1,2]. Here x ≥ 3 is the starting valley and y is its successor. -/
theorem Circuit.Fits.hercher_growth {c : Circuit} {x y p q : Nat} (h : c.Fits x y)
    (hx : 3 ≤ x) (hq : 0 < q) (hqp : q ≤ p) (hp : p ≤ 2*q)
    (hlog : 3 ^ q ≤ 2 ^ p) : y ^ q < x ^ p := by
  have hx2 : (x+1)^2 < 2*x^2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have hscaled : (x+1)^p * x^(2*q-p) ≤ (x+1)^(2*q) := by
    have h := Nat.mul_le_mul_left ((x+1)^p) (Nat.pow_le_pow_left (Nat.le_succ x) (2*q-p))
    rwa [← Nat.pow_add, Nat.add_sub_of_le hp] at h
  have hs : (x+1)^(2*q) < 2^q * x^(2*q) := by
    rw [Nat.pow_mul, Nat.pow_mul x, ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left hx2 (Nat.ne_of_gt hq)
  have ht : (x+1)^p < 2^q * x^p := by
    apply Nat.lt_of_mul_lt_mul_right (a := x^(2*q-p))
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hp]
    exact Nat.lt_of_le_of_lt hscaled hs
  have hu : (2*y)^q ≤ (x+1)^p := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.le_succ _) q) (h.doubled_valley_growth hqp hlog)
  rw [Nat.mul_pow] at hu
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hu ht)

/-- q^m times the geometric sum 1 + p/q + ... + (p/q)^(m-1). -/
def circuitChainWeight (p q : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => q^(m+1) + p * circuitChainWeight p q m

/-- Hercher's chaining inequality in integer powers. Starting at the least
valley gives K/m ≤ log₂(x+1) (1+δ+⋯+δ^(m−1))/m in the limit p/q ↓ δ.
The path version can also be applied to a window of consecutive circuits. -/
theorem CircuitPath.rise_chain_bound {x y p q : Nat} {cs : List Circuit}
    (hp : CircuitPath x cs y) (hqp : q ≤ p) (hlog : 3^q ≤ 2^p) :
    2 ^ (circuitOdds cs * q^cs.length) ≤ (x+1) ^ circuitChainWeight p q cs.length := by
  induction hp with
  | nil => simp [circuitOdds, circuitChainWeight]
  | @cons x y z c cs hc _ ih =>
    have hg := hc.valley_growth hqp hlog
    obtain ⟨a, _, _, hx, _⟩ := hc
    have ha : 0 < a := by cases a with
                           | zero => simp at hx
                           | succ => omega
    have hr : 2^c.rise ≤ x+1 := hx ▸ Nat.le_mul_of_pos_right _ ha
    let d := circuitChainWeight p q cs.length
    have hs : 2 ^ (circuitOdds cs * q^cs.length.succ) ≤ (x+1)^(p*d) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_mul]
      calc
        _ ≤ ((y+1)^d)^q := Nat.pow_le_pow_left ih _
        _ = ((y+1)^q)^d := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d q]
        _ ≤ ((x+1)^p)^d := Nat.pow_le_pow_left hg d
        _ = _ := (Nat.pow_mul ..).symm
    change 2 ^ ((c.rise + circuitOdds cs) * q^cs.length.succ) ≤
      (x+1) ^ (q^cs.length.succ + p*d)
    rw [Nat.add_mul, Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 c.rise]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hs

/-- Numerators of the exact circuit multipliers, one per starting valley x:
3^r*x + (3^r−2^r). The corresponding denominators are the valleys. -/
def circuitGainNumerators (x : Nat) : List Circuit → List Nat
  | [] => []
  | c :: cs => (3^c.rise*x + (3^c.rise-2^c.rise)) :: circuitGainNumerators (c.next x) cs

private theorem circuit_path_product {x y : Nat} {cs : List Circuit} (hp : CircuitPath x cs y) :
    2 ^ circuitSteps cs * y * (circuitValleys x cs).prod =
      x * (circuitGainNumerators x cs).prod := by
  induction hp with
  | nil => simp [circuitSteps, circuitValleys, circuitGainNumerators]
  | @cons x y z c cs hc _ ih =>
    simp only [circuitValleys, circuitGainNumerators, hc.next_eq, List.prod_cons]
    change 2^(c.rise+c.fall + circuitSteps cs) * z * _ = _
    rw [Nat.pow_add]
    calc
      _ = x * (2^(c.rise+c.fall) * (2^circuitSteps cs*z*(circuitValleys y cs).prod)) := by ac_rfl
      _ = x * ((2^(c.rise+c.fall)*y)*(circuitGainNumerators y cs).prod) := by rw [ih]; ac_rfl
      _ = _ := by rw [hc.affine]

/-- Exact m-factor product identity after cancellation of the closing valley. -/
theorem CircuitPath.valley_product {x : Nat} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hx : 0 < x) :
    2 ^ circuitSteps cs * (circuitValleys x cs).prod = (circuitGainNumerators x cs).prod := by
  have h := circuit_path_product hp
  rw [Nat.mul_right_comm, Nat.mul_comm x] at h
  exact Nat.eq_of_mul_eq_mul_right hx h

private theorem block_strict_bound {N x y : Nat} {c : Circuit} (hc : c.Fits x y)
    (hN : 0 < N) (hx : N ≤ x) :
    (2^(c.rise+c.fall)*N)*y < (3^c.rise*(N+1))*x := by
  have ht : 3^c.rise-2^c.rise < 3^c.rise := Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hlo := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht hN) (Nat.mul_le_mul_left (3^c.rise) hx)
  calc
    _ = (2^(c.rise+c.fall)*y)*N := by ac_rfl
    _ = 3^c.rise*x*N + (3^c.rise-2^c.rise)*N := by rw [hc.affine, Nat.add_mul]
    _ < 3^c.rise*x*N + 3^c.rise*x := Nat.add_lt_add_left hlo _
    _ = _ := by grind

private theorem scaled_weight_product (base scale : Nat) (f : Circuit → Nat) (cs : List Circuit) :
    (cs.map (fun c => base^(f c)*scale)).prod = base^(cs.map f).sum * scale^cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
    rw [Nat.pow_add base, Nat.pow_succ scale]
    ac_rfl

/-- Simons–de Weger's run-count bound: log(2^S/3^K) < m log(1+1/N) < m/N.
Keeping the power form avoids a real-logarithm dependency. -/
theorem CircuitPath.circuit_ratio_bound {x N : Nat} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    2 ^ circuitSteps cs * N ^ cs.length < 3 ^ circuitOdds cs * (N+1)^cs.length := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    cases hp with
    | @cons _ y _ _ _ hc hp =>
      simp only [circuitValleys, hc.next_eq, List.mem_cons] at floor
      let A := fun c : Circuit => 2^(c.rise+c.fall)*N
      let B := fun c : Circuit => 3^c.rise*(N+1)
      have ht := path_weight_bound A B (N := N) (fun H Hx => Nat.le_of_lt (block_strict_bound H hN Hx))
        hp (fun v hv => floor v (.inr hv))
      have hh := block_strict_bound hc hN (floor x (.inl rfl))
      have prodA := scaled_weight_product 2 N (fun c : Circuit => c.rise+c.fall)
      have prodB := scaled_weight_product 3 (N+1) Circuit.rise
      change (2 ^ ((c :: cs).map (fun d => d.rise+d.fall)).sum) * _ <
        (3 ^ ((c :: cs).map Circuit.rise).sum) * _
      rw [← prodA, ← prodB]
      apply Nat.lt_of_mul_lt_mul_right (a := x)
      change (A c * (cs.map A).prod) * x < (B c * (cs.map B).prod) * x
      have hpos : 0 < (cs.map B).prod := by dsimp only [B]; rw [prodB]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
      calc
        _ = A c * ((cs.map A).prod * x) := Nat.mul_assoc ..
        _ ≤ A c * ((cs.map B).prod * y) := Nat.mul_le_mul_left _ ht
        _ = (cs.map B).prod * (A c * y) := by ac_rfl
        _ < (cs.map B).prod * (B c * x) := Nat.mul_lt_mul_of_pos_left hh hpos
        _ = _ := by ac_rfl

/-! ## Extracting the circuits from a standard orbit -/

/-- Number of iterations of the original, uncompressed map in a circuit word. -/
def circuitTicks : List Circuit → Nat
  | [] => 0
  | c :: cs => 2 * c.rise + c.fall + circuitTicks cs

/-- A valley in the shortcut orbit: the even predecessor halves to the odd valley. -/
def IsValley (pred x : Nat) : Prop :=
  pred % 2 = 0 ∧ pred / 2 = x ∧ x % 2 = 1

private theorem walk_positive {n : Nat} (h : 0 < n) (d : Nat) : 0 < iter d n := by
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    apply ih
    unfold step
    split <;> omega

private theorem odd_advance {u : Nat} (hu : u % 2 = 1) :
    iter 2 u = (3*u+1)/2 ∧ 2*((3*u+1)/2+1) = 3*(u+1) ∧ u < (3*u+1)/2 := by
  have h₁ : u%2 ≠ 0 := by omega
  have h₂ : (3*u+1)%2 = 0 := by omega
  simp [iter, step, h₁, h₂]
  omega

private theorem min_reachable {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ v, P v ∧ ∀ x, P x → v ≤ x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · exact ⟨n, hn, fun x hx => Nat.le_of_not_gt (fun lt => h ⟨x, lt, hx⟩)⟩

private theorem bound_at_shift {v u : Nat} (h : ∀ i, v ≤ iter i u) (d : Nat) :
    ∀ i, v ≤ iter i (iter d u) := by
  intro i
  rw [← standardAdd]
  exact h _

private theorem odd_budget {n v : Nat} (hn : n%2=1) (hv : v%2=1)
    {q : Nat} (hq : 0<q) (h : iter q n = v) : 2 ≤ q := by
  have : q ≠ 1 := by
    intro e
    have hne : n%2 ≠ 0 := by omega
    simp [e, iter, step, hne] at h
    omega
  omega

private theorem shift_end {q d u v : Nat} (hq : d ≤ q) (h : iter q u = v) :
    iter (q-d) (iter d u) = v := by
  rw [← standardAdd, Nat.add_sub_of_le hq]
  exact h

private theorem finish_runs {v : Nat} (hv : v%2 = 1) (q : Nat)
    (x u k l a : Nat) (hk : 0 < k) (hx : x+1=2^k*a)
    (hu : 2^l*u+1=3^k*a) (hlt : l=0 → v<u) (hmin : ∀ i, v ≤ iter i u)
    (hend : iter q u = v) :
    ∃ c cs, CircuitPath x (c::cs) v ∧ circuitTicks (c::cs) = 2*k+l+q := by
  induction q using Nat.strongRecOn generalizing x u k l a with
  | ind q ih =>
    by_cases hq : q=0
    · subst q
      change u=v at hend
      subst u
      have hl : 0 < l := by
        exact Nat.pos_of_ne_zero (fun e => Nat.lt_irrefl _ (hlt e))
      exact ⟨⟨k,l⟩, [], .cons ⟨a,hk,hl,hx,hu,hv⟩ (.nil _), by simp [circuitTicks]⟩
    by_cases he : u%2=0
    · have hstep : iter 1 u = u/2 := by simp [iter, step, he]
      have hdouble : 2*(u/2)=u := by omega
      have hnext : 2^(l+1)*(u/2)+1 = 3^k*a := by
        rw [Nat.pow_succ, Nat.mul_assoc, hdouble, hu]
      have hb := bound_at_shift hmin 1
      have hh := shift_end (d:=1) (by omega) hend
      rw [hstep] at hb hh
      obtain ⟨c,cs,hpath,ht⟩ := ih (q-1) (by omega) x (u/2) k (l+1) a hk hx
        hnext (by omega) hb hh
      exact ⟨c,cs,hpath,by omega⟩
    · have ho : u%2=1 := by omega
      obtain ⟨hstep, hraw, hinc⟩ := odd_advance ho
      have hq₂ := odd_budget ho hv (by omega) hend
      have hb := bound_at_shift hmin 2
      have hh := shift_end hq₂ hend
      rw [hstep] at hb hh
      have hu₀ : v ≤ u := hmin 0
      by_cases hl : l=0
      · subst l
        simp at hu
        have hmod : (3^k)%2=1 := by rw [Nat.pow_mod]; simp
        have hdiv : a % 2 = 0 := by
          have heq := congrArg (· % 2) hu
          rw [Nat.mul_mod, hmod] at heq
          omega
        have ha : 2*(a/2)=a := by omega
        have hbase : x+1=2^(k+1)*(a/2) := by rw [Nat.pow_succ, Nat.mul_assoc, ha, hx]
        have hval : (3*u+1)/2+1=3^(k+1)*(a/2) := by
          apply Nat.mul_left_cancel (n:=2) (by decide)
          calc
            2*((3*u+1)/2+1) = 3*(u+1) := hraw
            _ = 3*(3^k*a) := by rw [hu]
            _ = 3^(k+1)*(2*(a/2)) := by rw [ha, Nat.pow_succ]; ac_rfl
            _ = 2*(3^(k+1)*(a/2)) := by ac_rfl
        obtain ⟨c,cs,hpath,ht⟩ := ih (q-2) (by omega) x ((3*u+1)/2) (k+1) 0 (a/2)
          (by omega) hbase (by simpa using hval) (by omega) hb hh
        exact ⟨c,cs,hpath,by omega⟩
      · have ha : u+1=2*((u+1)/2) := by omega
        have hval : (3*u+1)/2+1=3*((u+1)/2) := by omega
        obtain ⟨c,cs,hpath,ht⟩ := ih (q-2) (by omega) u ((3*u+1)/2) 1 0 ((u+1)/2)
          (by decide) (by simpa using ha) (by simpa using hval) (by omega) hb hh
        have hf : (Circuit.mk k l).Fits x u := ⟨a,hk,Nat.pos_of_ne_zero hl,hx,hu,ho⟩
        exact ⟨⟨k,l⟩, c::cs, .cons hf hpath, by
          change 2*k+l+circuitTicks (c::cs)=_
          omega⟩

private theorem period_mod {p n : Nat} (hp : 0<p) (h : iter p n=n) (i : Nat) :
    iter (i%p) n=iter i n := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i<p
    · rw [Nat.mod_eq_of_lt hi]
    · have hip : p ≤ i := by omega
      have hs : i%p=(i-p)%p := Nat.mod_eq_sub_mod hip
      rw [hs, ih (i-p) (by omega)]
      conv => rhs; rw [← Nat.add_sub_of_le hip, standardAdd, h]

private theorem follow_rise (k a : Nat) (ha : 0 < a) (x u : Nat)
    (hx : x+1 = 2^k*a) (hu : u+1 = 3^k*a) : iter (2*k) x = u := by
  induction k generalizing x a with
  | zero =>
    simp_all [iter]
    omega
  | succ k ih =>
    have hx₂ : x+1=2*(2^k*a) := by rw [hx, Nat.pow_succ]; ac_rfl
    have hxodd : x%2=1 := by omega
    obtain ⟨hs,hraw,_⟩ := odd_advance hxodd
    let t := (3*x+1)/2
    have ht : t+1=2^k*(3*a) := by
      change (3*x+1)/2+1 = _
      rw [show 2^k*(3*a)=3*(2^k*a) by ac_rfl]
      omega
    have hu' : u+1=3^k*(3*a) := by rw [hu, Nat.pow_succ, Nat.mul_assoc]
    rw [show 2*(k+1)=2+2*k by omega, standardAdd, hs]
    exact ih (3*a) (by omega) t ht hu'

private theorem follow_fall (l y : Nat) : iter l (2^l*y) = y := by
  induction l with
  | zero => simp [iter]
  | succ l ih =>
    have heq : 2^(l+1)*y = 2*(2^l*y) := by rw [Nat.pow_succ]; ac_rfl
    simp [iter, heq, step, ih]

/-- A certified circuit actually traverses its two runs in the standard orbit. -/
theorem Circuit.Fits.iter_eq {c : Circuit} {x y : Nat} (h : c.Fits x y) :
    iter (2*c.rise + c.fall) x = y := by
  obtain ⟨a,_,_,hx,hu,_⟩ := h
  have ha : 0<a := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  rw [standardAdd, follow_rise c.rise a ha x (2^c.fall*y) hx hu, follow_fall]

/-- The peak is even, the terminal valley is odd, and its actual immediate
standard predecessor is the even point twice its value. The odd cofactor
also witnesses the exact exponent of two in the initial valley plus one. -/
theorem Circuit.Fits.boundaries {c : Circuit} {x y : Nat} (h : c.Fits x y) :
    ∃ a, a % 2 = 1 ∧ x+1 = 2^c.rise*a ∧
      iter (2*c.rise) x = 2^c.fall*y ∧ (2^c.fall*y) % 2 = 0 ∧
      iter (2*c.rise + (c.fall-1)) x = 2*y ∧ IsValley (2*y) y := by
  obtain ⟨a,_,hl,hx,hu,hy⟩ := h
  have ha : 0<a := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  have hpeak := follow_rise c.rise a ha x (2^c.fall*y) hx hu
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c.fall from hl)
  have hsplit : 2^c.fall*y=2^l*(2*y) := by rw [he, Nat.add_comm 1 l, Nat.pow_succ, Nat.mul_assoc]
  have heven : (2^c.fall*y)%2=0 := by
    rw [hsplit, show 2^l*(2*y)=2*(2^l*y) by ac_rfl]; omega
  have hodd : a%2=1 := by
    have hp := congrArg (· % 2) hu
    change (2^c.fall*y+1)%2=(3^c.rise*a)%2 at hp
    rw [Nat.add_mod, heven, Nat.mul_mod, Nat.pow_mod] at hp
    simpa using hp.symm
  refine ⟨a,hodd,hx,hpeak,heven,?_,by exact ⟨by omega, by omega, hy⟩⟩
  rw [standardAdd,hpeak,hsplit,show c.fall-1=l by omega,follow_fall]

/-- Every certified circuit word reproduces the original map with its exact clock. -/
theorem CircuitPath.iter_eq {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    iter (circuitTicks cs) x = y := by
  induction h with
  | nil => rfl
  | cons hf _ ih => rw [circuitTicks, standardAdd, hf.iter_eq, ih]

/-- Every positive standard orbit with the given positive return time admits a
rotation into maximal valley-to-valley circuits. The word accounts for that
exact return time, including multiplicities for a nonprimitive return. -/
theorem periodic_circuit_decomposition {n p : Nat} (hn : 0<n) (hp : 0<p)
    (hreturn : iter p n = n) :
    ∃ i v c cs, i < p ∧ v = iter i n ∧ (∀ j, v ≤ iter j n) ∧
      IsValley (2*v) v ∧ CircuitPath v (c::cs) v ∧ circuitTicks (c::cs) = p := by
  obtain ⟨v, ⟨i, hi⟩, hv⟩ := min_reachable (P:=fun x => ∃ i, iter i n=x) n ⟨0,rfl⟩
  have hb (j : Nat) : v ≤ iter j n := hv _ ⟨j,rfl⟩
  have hmin : ∀ j, v ≤ iter j v := by
    simpa only [hi] using bound_at_shift hb i
  have hpos : 0<v := hi ▸ walk_positive hn i
  have hper : iter p v=v := by
    rw [← hi, ← standardAdd, Nat.add_comm i p, standardAdd, hreturn]
  have hvodd : v%2=1 := by
    have he := hmin 1
    by_cases hv₂ : v%2=0
    · simp [iter, step, hv₂] at he
      omega
    · omega
  obtain ⟨hstep,hraw,hinc⟩ := odd_advance hvodd
  have hq₂ := odd_budget hvodd hvodd hp hper
  have hlow := bound_at_shift hmin 2
  have hh := shift_end hq₂ hper
  rw [hstep] at hlow hh
  have ha : v+1=2*((v+1)/2) := by omega
  have hval : (3*v+1)/2+1=3*((v+1)/2) := by omega
  obtain ⟨c,cs,hpath,ht⟩ := finish_runs hvodd (p-2) v ((3*v+1)/2) 1 0 ((v+1)/2)
    (by decide) (by simpa using ha) (by simpa using hval) (by omega) hlow hh
  exact ⟨i%p,v,c,cs,Nat.mod_lt _ hp, by rw [period_mod hp hreturn,hi], hb,
    ⟨by omega, by omega, hvodd⟩, hpath, by omega⟩

/-- Values at the inputs of successive odd shortcut steps, using the standard clock. -/
def riseInputs : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x :: riseInputs k (iter 2 x)

/-- The odd inputs of the entire certified path, in order and with multiplicity. -/
def circuitOddInputs (x : Nat) : List Circuit → List Nat
  | [] => []
  | c :: cs => riseInputs c.rise x ++ circuitOddInputs (c.next x) cs

private theorem rise_product (k a x peak : Nat)
    (hx : x+1=2^k*a) (hpeak : peak+1=3^k*a) :
    let us := riseInputs k x
    us.length = k ∧ (∀ u ∈ us, u%2 = 1) ∧
    (2^k * us.prod) * peak = (us.map (fun u => 3*u+1)).prod * x := by
  induction k generalizing x a with
  | zero =>
    simp_all [riseInputs]
    omega
  | succ k ih =>
    have hdouble : x+1=2*(2^k*a) := by rw [hx,Nat.pow_succ]; ac_rfl
    have hodd : x%2=1 := by omega
    obtain ⟨hstep,hraw,_⟩ := odd_advance hodd
    let t := iter 2 x
    have ht : t+1=2^k*(3*a) := by
      change iter 2 x + 1 = _
      rw [hstep, show 2^k*(3*a)=3*(2^k*a) by ac_rfl]
      omega
    have hpeak' : peak+1=3^k*(3*a) := by rw [hpeak,Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨hlen,hpar,hprod⟩ := ih (3*a) t ht hpeak'
    have hm : 2*t = 3*x+1 := by change 2*iter 2 x = _; rw [hstep]; omega
    change (x :: riseInputs k t).length = _ ∧ _ ∧ _
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with e | e
      · exact e ▸ hodd
      · exact hpar _ e
    · change 2^(k+1)*(x :: riseInputs k t).prod*peak =
          ((x :: riseInputs k t).map _).prod*x
      simp only [Nat.pow_succ, List.map_cons, List.prod_cons]
      calc
        _ = 2*x*(2^k*(riseInputs k t).prod*peak) := by ac_rfl
        _ = _ := by rw [hprod, ←hm]; ac_rfl

private theorem path_odd_product {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    let us := circuitOddInputs x cs
    us.length = circuitOdds cs ∧ (∀ u ∈ us, u%2=1) ∧
    (2^circuitSteps cs * us.prod) * y = (us.map (fun u => 3*u+1)).prod * x := by
  induction h with
  | nil => simp [circuitOddInputs, circuitOdds, circuitSteps]
  | @cons x y z c cs hc _ ih =>
    obtain ⟨hlen,hpar,hprod⟩ := ih
    have hn : c.next x=y := hc.next_eq
    obtain ⟨a,_,_,hx,hp,_⟩ := hc
    obtain ⟨hm,ho,hh⟩ := rise_product c.rise a x (2^c.fall*y) hx hp
    simp only [circuitOddInputs, hn, List.length_append, List.map_append, List.prod_append,
      circuitOdds, circuitSteps, List.map_cons, List.sum_cons, Nat.pow_add, List.mem_append]
    refine ⟨by rw [hm,hlen]; rfl,fun u hu => hu.elim (ho u) (hpar u),?_⟩
    let us := riseInputs c.rise x
    let vs := circuitOddInputs y cs
    let f := fun u : Nat => 3*u+1
    change (2^c.rise*2^c.fall * 2^circuitSteps cs) * (us.prod * vs.prod) * z =
        ((us.map f).prod * (vs.map f).prod) * x
    calc
      _ = 2^c.rise * us.prod * 2^c.fall * (2^circuitSteps cs * vs.prod * z) := by ac_rfl
      _ = _ := by
        change (2^circuitSteps cs*vs.prod)*z = (vs.map f).prod*y at hprod
        rw [hprod]
        calc
          _ = (vs.map f).prod*(2^c.rise*us.prod*(2^c.fall*y)) := by ac_rfl
          _ = _ := by rw [show 2^c.rise*us.prod*(2^c.fall*y)=(us.map f).prod*x from hh]; ac_rfl

/-- Hercher's product over odd inputs in integer form. For a positive closed
path, division by the positive odd inputs gives ∏(3 + 1/u) = 2^S. -/
theorem CircuitPath.odd_product {x : Nat} {cs : List Circuit}
    (h : CircuitPath x cs x) (hx : 0 < x) :
    let us := circuitOddInputs x cs
    us.length = circuitOdds cs ∧ (∀ u ∈ us, u%2=1) ∧
      2^circuitSteps cs * us.prod = (us.map (fun u => 3*u+1)).prod := by
  obtain ⟨hlen,hodd,hprod⟩ := path_odd_product h
  exact ⟨hlen,hodd,Nat.mul_right_cancel hx hprod⟩

/-- Odd entries seen before the endpoint of a standard Collatz segment. -/
def standardOddInputs : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, x =>
    let rest := standardOddInputs j (step x)
    if x%2=1 then x::rest else rest

private theorem odd_inputs_add (a b x : Nat) :
    standardOddInputs (a+b) x = standardOddInputs a x ++ standardOddInputs b (iter a x) := by
  induction a generalizing x with
  | zero => simp [iter, standardOddInputs]
  | succ a ih =>
    rw [Nat.succ_add, standardOddInputs, standardOddInputs, iter, ih]
    split <;> simp

private theorem odd_inputs_rise (k a x : Nat) (hx : x+1=2^k*a) :
    standardOddInputs (2*k) x = riseInputs k x := by
  induction k generalizing a x with
  | zero => rfl
  | succ k ih =>
    have hdouble : x+1=2*(2^k*a) := by rw [hx,Nat.pow_succ]; ac_rfl
    have hodd : x%2=1 := by omega
    obtain ⟨hstep,hraw,_⟩ := odd_advance hodd
    have ht : iter 2 x+1=2^k*(3*a) := by
      rw [hstep,show 2^k*(3*a)=3*(2^k*a) by ac_rfl]; omega
    have hf : step x % 2 ≠ 1 := by simp [step, show x%2 ≠ 0 by omega]; omega
    rw [show 2*(k+1)=2+2*k by omega, odd_inputs_add, ih (3*a) _ ht]
    simp [standardOddInputs,hodd,hf,riseInputs]

private theorem odd_inputs_fall (l y : Nat) : standardOddInputs l (2^l*y) = [] := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have he : 2^(l+1)*y=2*(2^l*y) := by rw [Nat.pow_succ]; ac_rfl
    simp [he,standardOddInputs,step,ih]

/-- The product uses exactly the odd entries of the original orbit segment,
in time order, even for a repeated period. -/
theorem CircuitPath.odd_inputs_eq {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    circuitOddInputs x cs = standardOddInputs (circuitTicks cs) x := by
  induction h with
  | nil => rfl
  | @cons x y z c cs hc _ ih =>
    have hn := hc.next_eq
    have hi := hc.iter_eq
    obtain ⟨a,_,_,hx,hp,_⟩ := hc
    have ha : 0<a := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
    rw [circuitOddInputs, hn, ih, circuitTicks, odd_inputs_add, hi, odd_inputs_add,
      odd_inputs_rise c.rise a x hx, follow_rise c.rise a ha x (2^c.fall*y) hx hp, odd_inputs_fall]
    simp

/-- Each pair is the numerator and denominator of the Simons–de Weger
factor 1 + (2^fall − 1)/(peak + 1) for one circuit. -/
def circuitPeakFactors (x : Nat) : List Circuit → List (Nat × Nat)
  | [] => []
  | c :: cs =>
    let y := c.next x
    let peak := 2^c.fall*y
    (peak + 1 + (2^c.fall - 1), peak + 1) :: circuitPeakFactors y cs

private theorem path_peak_product {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    let fs := circuitPeakFactors x cs
    (2^circuitSteps cs * (fs.map Prod.snd).prod) * (y+1) =
      (3^circuitOdds cs * (fs.map Prod.fst).prod) * (x+1) := by
  induction h with
  | nil => simp [circuitSteps,circuitPeakFactors,circuitOdds]
  | @cons x y z c cs hc _ ih =>
    have hn := hc.next_eq
    obtain ⟨a,_,_,hx,hd,_⟩ := hc
    let d := 2^c.fall*y+1
    let num := d + (2^c.fall-1)
    have hnum : num=2^c.fall*(y+1) := by
      change (2^c.fall*y+1) + (2^c.fall-1)=_
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.pow_pos (n:=c.fall) (by decide : 0<2)
      omega
    have hden : 2^c.rise*d=3^c.rise*(x+1) := by
      change 2^c.rise*(2^c.fall*y+1)=_
      rw [hd,hx]; ac_rfl
    simp only [circuitPeakFactors,hn,List.map_cons,List.prod_cons,
      circuitSteps,circuitOdds,List.sum_cons,Nat.pow_add]
    let fs := circuitPeakFactors y cs
    let ds := (fs.map Prod.snd).prod
    let ns := (fs.map Prod.fst).prod
    change (2^c.rise*2^c.fall*2^circuitSteps cs) * (d*ds)*(z+1) =
      (3^c.rise*3^circuitOdds cs)*(num*ns)*(x+1)
    change (2^circuitSteps cs*ds)*(z+1)=(3^circuitOdds cs*ns)*(y+1) at ih
    calc
      _ = (2^c.rise*d)*2^c.fall*((2^circuitSteps cs*ds)*(z+1)) := by ac_rfl
      _ = _ := by rw [ih,hden,hnum]; ac_rfl

/-- The exact Simons–de Weger Lemma 4 product before taking logarithms,
with one rational factor per valley and its denominator cleared. -/
theorem CircuitPath.peak_product {x : Nat} {cs : List Circuit} (h : CircuitPath x cs x) :
    let fs := circuitPeakFactors x cs
    2^circuitSteps cs * (fs.map Prod.snd).prod =
      3^circuitOdds cs * (fs.map Prod.fst).prod := by
  exact Nat.mul_right_cancel (Nat.zero_lt_succ x) (path_peak_product h)

/-- The standard clock counts one extra step for each odd shortcut input. -/
theorem circuitTicks_eq (cs : List Circuit) :
    circuitTicks cs = circuitSteps cs + circuitOdds cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [circuitTicks, circuitSteps, circuitOdds, List.map_cons, List.sum_cons] at *
    omega

/-- Every valley used by the ratio bounds is an actual orbit point strictly
before the path endpoint on its standard clock. -/
theorem CircuitPath.valley_occurs {x y v : Nat} {cs : List Circuit}
    (h : CircuitPath x cs y) (hv : v ∈ circuitValleys x cs) :
    ∃ j < circuitTicks cs, iter j x = v := by
  induction h with
  | nil => simp [circuitValleys] at hv
  | @cons x y z c cs hc _ ih =>
    simp only [circuitValleys,hc.next_eq,List.mem_cons] at hv
    rcases hv with h | h
    · have hr := hc.choose_spec.1
      exact ⟨0,by change 0 < 2*c.rise+c.fall+circuitTicks cs; omega, h.symm⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨2*c.rise+c.fall+i, by change _ < 2*c.rise+c.fall+circuitTicks cs; omega,
        by rw [standardAdd,hc.iter_eq,he]⟩

/-- Valuations encountered in one rising/falling circuit. Each internal odd
successor follows one halving. The step into the next valley takes one
halving in the odd shortcut itself and then every halving in the falling run. -/
def Circuit.exponents (c : Circuit) : List Nat :=
  List.replicate (c.rise-1) 1 ++ [c.fall+1]

private theorem strip_powers (e u : Nat) (hu : u%2=1) :
    stripTwos (2^e*u) = (e,u) := by
  induction e with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    rw [stripTwos, dite_eq_right (by omega)]
  | succ e ih =>
    have h : 2^(e+1)*u=2*(2^e*u) := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 0 < 2^e*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [h,stripTwos, dite_eq_left (by constructor <;> omega)]
    simpa using congrArg (fun t : Nat × Nat => (t.1+1,t.2)) ih

private theorem syr_of_odd_factor {x e u : Nat} (h : 3*x+1 = 2^e*u) (hu : u%2=1) :
    syrExp x=e ∧ syrStep x=u := by
  simp [syrExp,syrStep,h,strip_powers e u hu]

private theorem run_exponents (r l x y a : Nat) (hy : y%2=1)
    (hx : x+1=2^(r+1)*a) (hp : 2^l*y+1=3^(r+1)*a) :
    syrPath (r+1) x = List.replicate r 1 ++ [l+1] ∧ syrIter (r+1) x = y := by
  induction r generalizing x a with
  | zero =>
    have hx' : x+1=2*a := by simpa using hx
    have hp' : 2^l*y+1=3*a := by simpa using hp
    have h : 3*x+1=2^(l+1)*y := by
      rw [Nat.pow_succ, show 2^l*2*y=2*(2^l*y) by ac_rfl]
      omega
    obtain ⟨he,hs⟩ := syr_of_odd_factor h hy
    simp [syrPath,syrIter,he,hs]
  | succ r ih =>
    have hb : x+1=4*(2^r*a) := by rw [hx,Nat.pow_succ,Nat.pow_succ,show 4=2*2 by decide]; ac_rfl
    let t := (3*x+1)/2
    have ho : t%2=1 := by dsimp [t]; omega
    have hm : 3*x+1 = 2^1*t := by dsimp [t]; omega
    obtain ⟨he,hs⟩ := syr_of_odd_factor hm ho
    have ht : t+1 = 2^(r+1)*(3*a) := by
      rw [Nat.pow_succ,show 2^r*2*(3*a)=6*(2^r*a) by rw [show 6=2*3 by decide]; ac_rfl]
      dsimp [t]; omega
    have hp' : 2^l*y+1=3^(r+1)*(3*a) := by rw [hp,Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨hpath,hit⟩ := ih t (3*a) ht hp'
    rw [syrPath,syrIter,he,hs,hpath,hit,List.replicate_succ]
    simp

private theorem syr_join (a b x : Nat) :
    syrPath (a+b) x = syrPath a x ++ syrPath b (syrIter a x) ∧
    syrIter (a+b) x = syrIter b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrPath,syrIter]
  | succ a ih =>
    obtain ⟨hp,hi⟩ := ih (syrStep x)
    simp only [Nat.succ_add,syrPath,syrIter,hp,hi,List.cons_append,and_self]

/-- Exact bridge between a circuit word and Tao's chronological valuation
tuple, including the terminal Syracuse iterate for an open path. -/
theorem CircuitPath.syr_exponents {x y : Nat} {cs : List Circuit} (h : CircuitPath x cs y) :
    syrPath (circuitOdds cs) x = cs.flatMap Circuit.exponents ∧
    syrIter (circuitOdds cs) x = y := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x y z c cs hc _ ih =>
    obtain ⟨a,hr,_,hx,hp,hy⟩ := hc
    have he : c.rise-1+1=c.rise := by omega
    obtain ⟨ha,hb⟩ := run_exponents (c.rise-1) c.fall x y a hy (by rwa [he]) (by rwa [he])
    rw [he] at ha hb
    obtain ⟨hl,hi⟩ := syr_join c.rise (circuitOdds cs) x
    change syrPath (c.rise+circuitOdds cs) x = c.exponents ++ cs.flatMap Circuit.exponents ∧
      syrIter (c.rise+circuitOdds cs) x = z
    rw [hl,hi,hb,ih.1,ih.2,ha]
    exact ⟨rfl,rfl⟩

/-- Counting Syracuse exponents bigger than one counts the valleys exactly. -/
theorem CircuitPath.count_large_exponents {x y : Nat} {cs : List Circuit}
    (h : CircuitPath x cs y) :
    (syrPath (circuitOdds cs) x).countP (fun a => decide (2 ≤ a)) = cs.length := by
  rw [h.syr_exponents.1]
  induction h with
  | nil => rfl
  | @cons x y z c cs hc _ ih =>
    have hf := hc.choose_spec.2.1
    have hv : 2 ≤ c.fall+1 := by omega
    simp [Circuit.exponents, List.countP_append, List.countP_replicate, hv, ih]

/-- A return of the standard map supplies a nonempty closed circuit word
based at its least element, together with the integer Eliahou window. -/
theorem periodic_eliahou_bounds {n p : Nat} (hn : 0 < n) (hp : 0 < p)
    (closed : Collatz.iter p n = n) :
    ∃ i v cs, i < p ∧ v = Collatz.iter i n ∧ (∀ j, v ≤ Collatz.iter j n) ∧
      cs ≠ [] ∧ CircuitPath v cs v ∧ circuitTicks cs = p ∧
      3 ^ circuitOdds cs < 2 ^ circuitSteps cs ∧
      2 ^ circuitSteps cs * v ^ circuitOdds cs ≤ (3 * v + 1) ^ circuitOdds cs := by
  obtain ⟨i, v, c, cs, hi, hv, least, _, path, ticks⟩ :=
    periodic_circuit_decomposition hn hp closed
  have pos : 0 < v := hv ▸ walk_positive hn i
  have floor : ∀ t ∈ circuitValleys v (c :: cs), v ≤ t := by
    intro t ht
    obtain ⟨j, _, hj⟩ := path.valley_occurs ht
    rw [← hj, hv, ← standardAdd]
    exact hv ▸ least (i + j)
  have ne := List.cons_ne_nil c cs
  exact ⟨i, v, c :: cs, hi, hv, least, ne, path, ticks,
    path.eliahou_bounds ne pos floor⟩

end Collatz.Theory

/-! ## Axiom audit -/

#print axioms Collatz.Theory.syrStep_factor
#print axioms Collatz.Theory.syrStep_odd
#print axioms Collatz.Theory.syrStep_eq_div
#print axioms Collatz.Theory.syrExp_exact
#print axioms Collatz.Theory.syrExp_pos
#print axioms Collatz.Theory.syrPath_length
#print axioms Collatz.Theory.syrStep_eq_iter
#print axioms Collatz.Theory.syrIter_eq_iter
#print axioms Collatz.Theory.syrAffine
#print axioms Collatz.Theory.syrIter_odd
#print axioms Collatz.Theory.syrInvTwo_spec
#print axioms Collatz.Theory.syrTransition
#print axioms Collatz.Theory.syrResidue
#print axioms Collatz.Theory.Circuit.Fits.affine
#print axioms Collatz.Theory.CircuitPath.affine
#print axioms Collatz.Theory.CircuitPath.fundamental
#print axioms Collatz.Theory.Circuit.Fits.next_eq
#print axioms Collatz.Theory.CircuitPath.count_bounds
#print axioms Collatz.Theory.CircuitPath.eliahou_bounds
#print axioms Collatz.Theory.CircuitPath.odd_per_valley_bound
#print axioms Collatz.Theory.Circuit.Fits.valley_growth
#print axioms Collatz.Theory.Circuit.Fits.doubled_valley_growth
#print axioms Collatz.Theory.Circuit.Fits.hercher_growth
#print axioms Collatz.Theory.CircuitPath.rise_chain_bound
#print axioms Collatz.Theory.CircuitPath.valley_product
#print axioms Collatz.Theory.CircuitPath.circuit_ratio_bound
#print axioms Collatz.Theory.Circuit.Fits.iter_eq
#print axioms Collatz.Theory.Circuit.Fits.boundaries
#print axioms Collatz.Theory.CircuitPath.iter_eq
#print axioms Collatz.Theory.periodic_circuit_decomposition
#print axioms Collatz.Theory.CircuitPath.odd_product
#print axioms Collatz.Theory.CircuitPath.odd_inputs_eq
#print axioms Collatz.Theory.CircuitPath.peak_product
#print axioms Collatz.Theory.circuitTicks_eq
#print axioms Collatz.Theory.CircuitPath.valley_occurs
#print axioms Collatz.Theory.CircuitPath.syr_exponents
#print axioms Collatz.Theory.CircuitPath.count_large_exponents
#print axioms Collatz.Theory.periodic_eliahou_bounds
