import Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo

/-!
# Wave 16A — the corridor of the minimal valley of a 72-circuit cycle

Wave 14A pinned every nontrivial closed path with at most 72 maximal circuits to the single
exponent pair `(K, S) = (397573379, 630138897)` and proved its valley profile: at most
`1, 2, 3, 4, 5, 6, 10` valleys lie below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`, and one
valley lies below `2^35`. With the Wave 9A raw floor the minimal valley `n` of such a path
lies in `[4563410944, 2^35)`.

This file turns the profile into a *corridor* for `n`. Starting from `n`, the following
valleys are determined by `n` alone, none of them may drop below `n`, and together with `n`
they must respect the seven counting caps. A Boolean checker `scan` follows whole residue
classes of candidates symbolically and accepts a class only if every member violates the
corridor; `scan_sound` proves it correct.

Results (all axiom-clean; see the `#print axioms` block at the end):

* `scan_sound`, `shard_sound` : soundness of the symbolic corridor checker.
* `seventy_two_minimal_valley` : a nontrivial closed path with at most 72 circuits has a
  minimal valley `n`, odd, in `[4563410944, 2^35)`, which starts a path of 72 circuits with
  all valleys at least `n` and the Wave 14A caps.
* `corridor_floor_certificate` : kernel-checked corridor certificate, no odd
  `n` in `[4563410944, 5000000000)` can be that minimal valley.
* `seventy_two_valley_floor` : every valley of a nontrivial closed path with at most 72
  circuits is at least `5000000000` (up from the raw floor `4563410944`).
* `seventy_two_of_residual_corridor`, `seventy_two_of_residual_scan` : the 72-circuit
  exclusion follows from the emptiness of the residual corridor `[5000000000, 2^35)`, a
  closed statement about `scan`.

**Status.** The 72-circuit exclusion is *not* proved here: the residual corridor
`[5000000000, 2^35)` is a hypothesis of the last two theorems. The kernel budget of a single
module covers only the band certified above.
-/

namespace Collatz.Wave16A

open Collatz.Theory

/-! ## Futures of a valley -/

/-- The seven dyadic thresholds of the Wave 14A valley profile. -/
def thr : ℕ → ℕ
  | 0 => 2^34
  | 1 => 2^35
  | 2 => 2^36
  | 3 => 2^38
  | 4 => 2^42
  | 5 => 2^49
  | _ => 2^84

private theorem thr_mono {i j : ℕ} (h : i ≤ j) (hj : j < 7) : thr i ≤ thr j := by
  interval_cases j <;> interval_cases i <;> simp [thr]

/-- `Arr N y r L`: the value `y` starts an open circuit path of at least `L` circuits all of
whose valleys are at least `N`, with at most `r i` of them below the `i`-th threshold. -/
def Arr (N y : ℕ) (r : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ ds z, CircuitPath y ds z ∧ L ≤ ds.length ∧ (∀ v ∈ circuitValleys y ds, N ≤ v) ∧
    ∀ i, i < 7 → (circuitValleys y ds).countP (fun v => decide (v < thr i)) ≤ r i

/-- `z` lies in the odd run of a circuit which ends at the valley `y`. -/
def RiseEnd (z y : ℕ) : Prop :=
  ∃ j l a, 0 < l ∧ z + 1 = 2^j * a ∧ 2^l * y + 1 = 3^j * a ∧ y % 2 = 1

/-- `x` lies in the even run of a circuit which ends at the valley `y`, or is `y`. -/
def FallEnd (x y : ℕ) : Prop := ∃ l, 2^l * y = x ∧ y % 2 = 1

/-- A future of the current value: the rest of the present circuit and an admissible path. -/
def Fut (prev : Bool) (N x : ℕ) (r : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ y, (match prev with
    | true => RiseEnd x y
    | false => FallEnd x y) ∧ Arr N y r L

/-- One circuit of an admissible path. -/
private theorem arr_step {N y L : ℕ} {r : ℕ → ℕ} (h : Arr N y r L) (hL : 0 < L) :
    N ≤ y ∧ y % 2 = 1 ∧ (∀ i, i < 7 → y < thr i → 0 < r i) ∧
    ∃ y1, RiseEnd y y1 ∧ Arr N y1 (fun i => r i - (if y < thr i then 1 else 0)) (L-1) := by
  obtain ⟨ds,z,p,len,fl,cnt⟩ := h
  cases p with
  | nil => simp at len; omega
  | @cons _ y1 _ c ds' f rest =>
    have hv : circuitValleys y (c :: ds') = y :: circuitValleys y1 ds' := by
      simp [circuitValleys, f.next_eq]
    rw [hv] at fl cnt
    obtain ⟨a,hk,hl,hx,hy,hodd⟩ := f
    have yodd : y % 2 = 1 := by
      obtain ⟨k,hk'⟩ : ∃ k, c.rise = k+1 := ⟨c.rise-1, by omega⟩
      rw [hk', pow_succ] at hx
      have : (y+1) % 2 = 0 := by rw [hx, Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
      omega
    have cnt' : ∀ i, i < 7 → (circuitValleys y1 ds').countP (fun v => decide (v < thr i)) +
        (if y < thr i then 1 else 0) ≤ r i := by
      intro i hi
      have := cnt i hi
      rw [List.countP_cons] at this
      simpa using this
    refine ⟨fl y (by simp), yodd, ?_, y1, ⟨c.rise,c.fall,a,hl,hx,hy,hodd⟩, ds', z, rest,
      ?_, ?_, ?_⟩
    · intro i hi lt
      have := cnt' i hi
      simp only [lt, ↓reduceIte] at this
      omega
    · simp at len; omega
    · exact fun v hv => fl v (by simp [hv])
    · intro i hi
      have := cnt' i hi
      show _ ≤ r i - (if y < thr i then 1 else 0)
      split_ifs at this ⊢ <;> omega

private theorem riseEnd_odd {z y : ℕ} (h : RiseEnd z y) (hz : z % 2 = 1) :
    RiseEnd ((3*z+1)/2) y := by
  obtain ⟨j,l,a,hl,hx,hy,hodd⟩ := h
  cases j with
  | zero =>
    exfalso
    obtain ⟨l,rfl⟩ : ∃ k, l = k+1 := ⟨l-1, by omega⟩
    rw [pow_succ, pow_zero, Nat.one_mul] at hy
    rw [pow_zero, Nat.one_mul] at hx
    have : (2^l*2*y) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega
  | succ j =>
    refine ⟨j,l,3*a,hl,?_,?_,hodd⟩
    · rw [pow_succ] at hx
      have e : z + 1 = 2*(2^j*a) := by rw [hx]; ring
      have : 2^j*(3*a) = 3*(2^j*a) := by ring
      rw [this]
      omega
    · rw [hy, pow_succ]; ring

private theorem riseEnd_even {z y : ℕ} (h : RiseEnd z y) (hz : z % 2 = 0) : FallEnd (z/2) y := by
  obtain ⟨j,l,a,hl,hx,hy,hodd⟩ := h
  cases j with
  | succ j =>
    exfalso
    rw [pow_succ] at hx
    have : (2^j*2*a) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega
  | zero =>
    obtain ⟨l,rfl⟩ : ∃ k, l = k+1 := ⟨l-1, by omega⟩
    refine ⟨l, ?_, hodd⟩
    rw [pow_zero, Nat.one_mul] at hx hy
    rw [pow_succ] at hy
    have e : z = 2*(2^l*y) := by
      have : 2^l*2*y = 2*(2^l*y) := by ring
      omega
    rw [e]
    simp

private theorem fallEnd_even {x y : ℕ} (h : FallEnd x y) (hx : x % 2 = 0) : FallEnd (x/2) y := by
  obtain ⟨l,rfl,hodd⟩ := h
  cases l with
  | zero => simp at hx; omega
  | succ l =>
    refine ⟨l, ?_, hodd⟩
    have : 2^(l+1)*y = 2*(2^l*y) := by rw [pow_succ]; ring
    rw [this]
    simp

private theorem fallEnd_odd {x y : ℕ} (h : FallEnd x y) (hx : x % 2 = 1) : x = y := by
  obtain ⟨l,rfl,_⟩ := h
  cases l with
  | zero => simp
  | succ l =>
    exfalso
    have : (2^(l+1)*y) % 2 = 0 := by rw [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega

private theorem fallEnd_le {x y : ℕ} (h : FallEnd x y) : y ≤ x := by
  obtain ⟨l,rfl,_⟩ := h
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-! ## Free valley slots

The Wave 14A caps `1, 2, 3, 4, 5, 6, 10` say that the valleys below `2^84`, sorted
increasingly, are bounded below by `0, 2^34, 2^35, 2^36, 2^38, 2^42` and four times `2^49`.
A set of still-free slots is a ten-bit mask `R`; a valley takes the largest free slot whose
lower bound it is known to reach. -/

/-- Number of slots usable by a valley below the `i`-th threshold. -/
def lim : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | 4 => 32
  | 5 => 64
  | _ => 1024

/-- The slots usable by a valley below the `i`-th threshold, as a mask. -/
def maskOf : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 15
  | 4 => 31
  | 5 => 63
  | _ => 1023

/-- Number of set bits of a ten-bit number. -/
def pc (x : ℕ) : ℕ :=
  Nat.add (Nat.mod x 2) (Nat.add (Nat.mod (Nat.div x 2) 2) (Nat.add (Nat.mod (Nat.div x 4) 2)
    (Nat.add (Nat.mod (Nat.div x 8) 2) (Nat.add (Nat.mod (Nat.div x 16) 2)
      (Nat.add (Nat.mod (Nat.div x 32) 2) (Nat.add (Nat.mod (Nat.div x 64) 2)
        (Nat.add (Nat.mod (Nat.div x 128) 2) (Nat.add (Nat.mod (Nat.div x 256) 2)
          (Nat.mod (Nat.div x 512) 2)))))))))

/-- `allow R i`: how many more valleys below the `i`-th threshold the free slots `R` permit. -/
def allow (R i : ℕ) : ℕ := pc (Nat.mod R (lim i))

/-- The slot masks which occur: the four top slots are used from the top down. -/
def SlotInv (R : ℕ) : Prop :=
  R < 1024 ∧ (R / 64 = 15 ∨ R / 64 = 7 ∨ R / 64 = 3 ∨ R / 64 = 1 ∨ R / 64 = 0)

/-- `Z` is a threshold below which the free slots `R` permit no further valley. -/
def DeadThr (R Z : ℕ) : Prop := Z = 0 ∨ ∃ i, i < 7 ∧ Z = thr i ∧ allow R i = 0

/-! ## The checker

All functions below are written with raw `Nat` primitives and recursors so that the kernel
evaluates them with its built-in arithmetic. -/

/-- The slot mask of the band of an upper bound `w` of a valley (`0` if `2^84 ≤ w`). -/
noncomputable def bandMask (w : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
   (@Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ)
     (@Bool.rec (fun _ => ℕ)
      (@Bool.rec (fun _ => ℕ)
       (@Bool.rec (fun _ => ℕ)
        (@Bool.rec (fun _ => ℕ) 0 1023 (Nat.ble w 19342813113834066795298815))
        63 (Nat.ble w 562949953421311))
       31 (Nat.ble w 4398046511103))
      15 (Nat.ble w 274877906943))
     7 (Nat.ble w 68719476735))
    3 (Nat.ble w 34359738367))
   1 (Nat.ble w 17179869183)

/-- The lower bound of the lowest free slot. -/
noncomputable def zOf (R : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 0
   (@Bool.rec (fun _ => ℕ) 17179869184
    (@Bool.rec (fun _ => ℕ) 34359738368
     (@Bool.rec (fun _ => ℕ) 68719476736
      (@Bool.rec (fun _ => ℕ) 274877906944
       (@Bool.rec (fun _ => ℕ) 4398046511104
        (@Bool.rec (fun _ => ℕ) 562949953421312 19342813113834066795298816
          (Nat.beq (Nat.mod R 1024) 0))
        (Nat.beq (Nat.mod R 64) 0))
       (Nat.beq (Nat.mod R 32) 0))
      (Nat.beq (Nat.mod R 16) 0))
     (Nat.beq (Nat.mod R 8) 0))
    (Nat.beq (Nat.mod R 4) 0))
   (Nat.beq (Nat.mod R 2) 0)

/-- Remove the largest free slot of `R` inside the mask `M`. -/
noncomputable def take (R M : ℕ) : ℕ := Nat.sub R (Nat.pow 2 (Nat.log2 (Nat.land R M)))

/-- Checker states: a class `n = a + m j`, `j < cnt`, of candidate minimal valleys, the
current value `b + s j`, the phase, the free slots and the dead threshold. -/
abbrev K := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool

/-- States of a single candidate `a` with current value `b`. -/
abbrev KS := ℕ → ℕ → Bool → ℕ → ℕ → Bool

/-! ### A single candidate -/

noncomputable def upS (k : KS) (a b R Z : ℕ) : Bool :=
  k a (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) true R Z

noncomputable def arriveRS (k : KS) (a b R : ℕ) : Bool := upS k a b R (zOf R)

noncomputable def arriveMS (k : KS) (a b R M : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveRS k a b (take R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

/-- The halved value `b`: dead when below the dead threshold or below the candidate. -/
noncomputable def fallS (k : KS) (a b R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a b false R Z) (Nat.ble a b)) (Nat.ble Z b)

noncomputable def oddS (k : KS) (a b : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveMS k a b R (bandMask b)) (upS k a b R Z) prev

/-- One shortcut step of the value `b` of the candidate `a`. -/
noncomputable def stepS (k : KS) : KS := fun a b prev R Z =>
  @Nat.rec (fun _ => Bool) (fallS k a (Nat.div b 2) R Z)
    (fun _ _ => oddS k a b prev R Z) (Nat.mod b 2)

/-- The trajectory of a single candidate, with fuel. -/
noncomputable def solo (f : ℕ) : KS :=
  @Nat.rec (fun _ => KS) (fun _ _ _ _ _ => false) (fun _ k => stepS k) f

/-! ### A class of candidates -/

/-- An odd step `x ↦ (3x+1)/2`, for the values `b + 2 sh j` with `b` odd. -/
noncomputable def up (k : K) (a m b sh cnt R Z : ℕ) : Bool :=
  k a m (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) (Nat.mul 3 sh) cnt true R Z

noncomputable def arriveR (k : K) (a m b sh cnt R : ℕ) : Bool :=
  up k a m b sh cnt R (zOf R)

noncomputable def arriveM (k : K) (a m b sh cnt R M : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveR k a m b sh cnt (take R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

/-- The values `b + 2 sh j` are valleys: they take a slot, or the class is dead. -/
noncomputable def arrive (k : K) (a m b sh cnt R : ℕ) : Bool :=
  arriveM k a m b sh cnt R (bandMask (Nat.add b (Nat.mul (Nat.mul 2 sh) (Nat.sub cnt 1))))

/-- `false` when the values `b + sh j` are below the candidates `a + m j` on the whole
class; `w` is the last value. -/
noncomputable def noDrop (a m b sh cnt w : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble (Nat.add a (Nat.mul m (Nat.sub cnt 1))) w)
    (Nat.ble a b) (Nat.ble sh m)

noncomputable def fallW (k : K) (a m b sh cnt R Z w : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a m b sh cnt false R Z) (noDrop a m b sh cnt w))
    (Nat.ble Z w)

/-- A halving of the even values `b + 2 sh j`: the class is dead when the new values are
below the dead threshold or below the candidates. -/
noncomputable def fall (k : K) (a m b sh cnt R Z : ℕ) : Bool :=
  fallW k a m (Nat.div b 2) sh cnt R Z (Nat.add (Nat.div b 2) (Nat.mul sh (Nat.sub cnt 1)))

noncomputable def odd (k : K) (a m b sh cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arrive k a m b sh cnt R) (up k a m b sh cnt R Z) prev

/-- One shortcut step of the values `b + 2 sh j`, whose parity is that of `b`. -/
noncomputable def step (k : K) (a m b sh cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) (fall k a m b sh cnt R Z)
    (fun _ _ => odd k a m b sh cnt prev R Z) (Nat.mod b 2)

/-- Follow every member of a class separately. -/
noncomputable def soloAll (a m b s cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => @Bool.rec (fun _ => Bool) false ih
      (solo 600 (Nat.add a (Nat.mul m j)) (Nat.add b (Nat.mul s j)) prev R Z)) cnt

/-- Split the class by the parity of `j` when the slope `s` is odd, then step; a class with
at most one member is handed to `solo`. -/
noncomputable def node (k : K) : K := fun a m b s cnt prev R Z =>
  @Bool.rec (fun _ => Bool)
    (@Nat.rec (fun _ => Bool) (step k a m b (Nat.div s 2) cnt prev R Z)
      (fun _ _ => @Bool.rec (fun _ => Bool) false
        (step k (Nat.add a m) (Nat.mul 2 m) (Nat.add b s) s (Nat.div cnt 2) prev R Z)
        (step k a (Nat.mul 2 m) b s (Nat.div (Nat.add cnt 1) 2) prev R Z))
      (Nat.mod s 2))
    (soloAll a m b s cnt prev R Z) (Nat.ble cnt 1)

/-- The corridor checker with fuel. -/
noncomputable def scan (f : ℕ) : K :=
  @Nat.rec (fun _ => K) (fun _ _ _ _ _ _ _ _ => false) (fun _ k => node k) f

/-- The checker on the candidates `c + M q`, `qlo ≤ q < qhi`. -/
noncomputable def shardQ (M c qlo qhi : ℕ) : Bool :=
  scan 200 (Nat.add c (Nat.mul M qlo)) M (Nat.add c (Nat.mul M qlo)) M (Nat.sub qhi qlo)
    false 1023 0

/-- The checker on the residue class `c` modulo `M` of the window `[lo, hi)`. -/
noncomputable def shard (lo hi M c : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (shardQ M c (Nat.div (Nat.sub (Nat.add lo (Nat.sub M 1)) c) M)
      (Nat.div (Nat.sub (Nat.add hi (Nat.sub M 1)) c) M))
    (Nat.ble (Nat.add c 1) M)

/-! ## Soundness -/

/-- A class is dead: no member starts an admissible future. -/
def Sound (a m b s cnt : ℕ) (prev : Bool) (R : ℕ) : Prop :=
  ∀ j, j < cnt → ∀ L, allow R 6 < L → ¬ Fut prev (a + m*j) (b + s*j) (allow R) L

/-- A continuation only accepts dead classes. -/
def KSound (k : K) : Prop :=
  ∀ a m b s cnt prev R Z, SlotInv R → DeadThr R Z → k a m b s cnt prev R Z = true →
    Sound a m b s cnt prev R

/-- A continuation only accepts dead candidates. -/
def KSoundS (k : KS) : Prop :=
  ∀ a b prev R Z, SlotInv R → DeadThr R Z → k a b prev R Z = true →
    ∀ L, allow R 6 < L → ¬ Fut prev a b (allow R) L

private theorem ble_true {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

private theorem ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
  cases h

private theorem brec_eq {α : Type} (c : Bool) (t f : α) :
    @Bool.rec (fun _ => α) f t c = if c = true then t else f := by cases c <;> rfl

private theorem bandMask_spec {w : ℕ} (h : bandMask w ≠ 0) :
    ∃ k, k < 7 ∧ w < thr k ∧ bandMask w = maskOf k := by
  simp only [bandMask, brec_eq, Nat.ble_eq] at h ⊢
  split_ifs at h ⊢
  · exact ⟨0, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨1, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨2, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨3, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨4, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨5, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨6, by decide, by simp only [thr]; omega, rfl⟩
  · exact absurd rfl h

/-- The slot bookkeeping for the band `k` and the mask `R`: a valley below `thr k` either
finds no free slot, and then the allowance is exhausted, or takes one, and then the allowances
of the new mask dominate the decremented and renormalised old ones. -/
abbrev SlotProp (k R : ℕ) : Prop :=
  (Nat.land R (maskOf k) = 0 → allow R k = 0) ∧
  (Nat.land R (maskOf k) ≠ 0 →
    (take R (maskOf k) < 1024 ∧ (take R (maskOf k) / 64 = 15 ∨ take R (maskOf k) / 64 = 7 ∨
      take R (maskOf k) / 64 = 3 ∨ take R (maskOf k) / 64 = 1 ∨ take R (maskOf k) / 64 = 0)) ∧
    allow (take R (maskOf k)) 6 < allow R 6 ∧
    (∀ i, i < 7 →
      (i < k → allow R i ≤ allow (take R (maskOf k)) i ∨
        allow R k - 1 ≤ allow (take R (maskOf k)) i) ∧
      (k ≤ i → allow R i - 1 ≤ allow (take R (maskOf k)) i)) ∧
    (zOf (take R (maskOf k)) = 0 ∨ ∃ i, i < 7 ∧ zOf (take R (maskOf k)) = thr i ∧
      allow (take R (maskOf k)) i = 0))

/-- `SlotProp` on all 320 admissible masks `low + 64 (2^t - 1)`. -/
abbrev SlotStep (k : ℕ) : Prop :=
  ∀ t, t < 5 → ∀ low, low < 64 → SlotProp k (low + 64 * (2^t - 1))

section SlotCheck

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

private theorem slotStep0 : SlotStep 0 := by decide +kernel
private theorem slotStep1 : SlotStep 1 := by decide +kernel
private theorem slotStep2 : SlotStep 2 := by decide +kernel
private theorem slotStep3 : SlotStep 3 := by decide +kernel
private theorem slotStep4 : SlotStep 4 := by decide +kernel
private theorem slotStep5 : SlotStep 5 := by decide +kernel
private theorem slotStep6 : SlotStep 6 := by decide +kernel

end SlotCheck

/-- The slot bookkeeping, checked on all 320 admissible masks and 7 bands. -/
private theorem consume_ok {k : ℕ} (hk : k < 7) {R : ℕ} (hR : SlotInv R) : SlotProp k R := by
  have all : SlotStep k := by
    interval_cases k
    exacts [slotStep0, slotStep1, slotStep2, slotStep3, slotStep4, slotStep5, slotStep6]
  obtain ⟨-, h2⟩ := hR
  have key : ∀ t, t < 5 → R / 64 = 2^t - 1 → SlotProp k R := by
    intro t ht e
    have := all t ht (R % 64) (Nat.mod_lt _ (by decide))
    rwa [show R % 64 + 64 * (2^t - 1) = R by rw [← e]; omega] at this
  rcases h2 with e | e | e | e | e
  · exact key 4 (by decide) e
  · exact key 3 (by decide) e
  · exact key 2 (by decide) e
  · exact key 1 (by decide) e
  · exact key 0 (by decide) e

/-- A value in an even run is at least the dead threshold and the floor. -/
private theorem fall_core {N x y R Z L : ℕ} (hZ : DeadThr R Z) (hL : allow R 6 < L)
    (hf : FallEnd x y) (ha : Arr N y (allow R) L) : Z ≤ x ∧ N ≤ x := by
  obtain ⟨hN, -, pos, -⟩ := arr_step ha (by omega)
  have hy := fallEnd_le hf
  refine ⟨?_, by omega⟩
  by_contra hz
  rcases hZ with rfl | ⟨i, hi7, rfl, hzero⟩
  · omega
  · have := pos i hi7 (by omega)
    omega

/-- A valley `x ≤ w` finds a free slot in the band of `w`, and the rest of the path is
admissible for the remaining slots. -/
private theorem arrive_core {N x w R L : ℕ} (hR : SlotInv R) (hL : allow R 6 < L)
    (ha : Arr N x (allow R) L) (hw : x ≤ w) :
    (bandMask w ≠ 0 → Nat.land R (bandMask w) ≠ 0) ∧
    (Nat.land R (bandMask w) ≠ 0 →
      SlotInv (take R (bandMask w)) ∧
      DeadThr (take R (bandMask w)) (zOf (take R (bandMask w))) ∧
      allow (take R (bandMask w)) 6 < L - 1 ∧
      ∃ y1, RiseEnd ((3*x+1)/2) y1 ∧ Arr N y1 (allow (take R (bandMask w))) (L-1)) := by
  by_cases hM : bandMask w = 0
  · rw [hM]
    exact ⟨fun h => absurd rfl h, fun h => absurd (Nat.and_zero R) h⟩
  obtain ⟨-, hodd, pos, y1, hr, ha1⟩ := arr_step ha (by omega)
  obtain ⟨kk, hkk, hlt, hmask⟩ := bandMask_spec hM
  have hxk : x < thr kk := lt_of_le_of_lt hw hlt
  obtain ⟨c0, c1⟩ := consume_ok hkk hR
  rw [hmask]
  refine ⟨fun _ hav => ?_, fun hav => ?_⟩
  · have := pos kk hkk hxk
    have := c0 hav
    omega
  · obtain ⟨inv', dec, nest, dead'⟩ := c1 hav
    refine ⟨inv', dead', by omega, y1, riseEnd_odd hr hodd, ?_⟩
    obtain ⟨ds, z, p, len, fl, cnt⟩ := ha1
    refine ⟨ds, z, p, len, fl, fun i hi7 => ?_⟩
    obtain ⟨n1, n2⟩ := nest i hi7
    have ci := cnt i hi7
    by_cases hik : i < kk
    · rcases n1 hik with n1 | n1
      · exact (ci.trans (Nat.sub_le _ _)).trans n1
      · have ck := cnt kk hkk
        simp only [hxk, ↓reduceIte] at ck
        refine le_trans (List.countP_mono_left fun v _ hv => ?_) (ck.trans n1)
        simp only [decide_eq_true_eq] at hv ⊢
        exact lt_of_lt_of_le hv (thr_mono hik.le hkk)
    · have hki : kk ≤ i := Nat.le_of_not_lt hik
      have hxi : x < thr i := lt_of_lt_of_le hxk (thr_mono hki hi7)
      simp only [hxi, ↓reduceIte] at ci
      exact ci.trans (n2 hki)

/-! ### Soundness for a single candidate -/

private theorem stepS_sound {k : KS} (hk : KSoundS k) : KSoundS (stepS k) := by
  intro a b prev R Z hR hZ h L hL ⟨y, he, ha⟩
  unfold stepS at h
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [show Nat.mod b 2 = 0 from hb] at h
    have hf : FallEnd (b/2) y := by
      cases prev
      · exact fallEnd_even he hb
      · exact riseEnd_even he hb
    obtain ⟨hz, hn⟩ := fall_core hZ hL hf ha
    have h' : fallS k a (b/2) R Z = true := h
    unfold fallS at h'
    rw [Nat.ble_eq_true_of_le hz, Nat.ble_eq_true_of_le hn] at h'
    exact hk a _ false R Z hR hZ h' L hL ⟨y, hf, ha⟩
  · rw [show Nat.mod b 2 = 1 from hb] at h
    unfold oddS at h
    cases prev
    · have e : b = y := fallEnd_odd he hb
      rw [← e] at ha
      obtain ⟨c0, c1⟩ := arrive_core hR hL ha (Nat.le_refl b)
      unfold arriveMS at h
      cases hav : Nat.beq (Nat.land R (bandMask b)) 0
      · rw [hav] at h
        obtain ⟨inv', dead', hL', y1, hr, ha1⟩ := c1 (Nat.ne_of_beq_eq_false hav)
        exact hk a _ true _ _ inv' dead' h (L-1) hL' ⟨y1, hr, ha1⟩
      · rw [hav] at h
        have : 1 ≤ bandMask b := ble_true h
        exact c0 (by omega) (Nat.eq_of_beq_eq_true hav)
    · exact hk a _ true R Z hR hZ h L hL ⟨y, riseEnd_odd he hb, ha⟩

private theorem solo_sound (f : ℕ) : KSoundS (solo f) := by
  induction f with
  | zero =>
    intro a b prev R Z _ _ h
    cases h
  | succ f ih => exact stepS_sound ih

private theorem soloAll_sound {a m b s : ℕ} {prev : Bool} {R Z : ℕ} (hR : SlotInv R)
    (hZ : DeadThr R Z) {cnt : ℕ} (h : soloAll a m b s cnt prev R Z = true) :
    Sound a m b s cnt prev R := by
  induction cnt with
  | zero =>
    intro j h2
    omega
  | succ n ih =>
    have h' : @Bool.rec (fun _ => Bool) false (soloAll a m b s n prev R Z)
        (solo 600 (a + m*n) (b + s*n) prev R Z) = true := h
    cases h0 : solo 600 (a + m*n) (b + s*n) prev R Z
    · rw [h0] at h'
      cases h'
    · rw [h0] at h'
      intro j h2 L hL
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
      · exact ih h' j h3 L hL
      · exact solo_sound 600 _ _ prev R Z hR hZ h0 L hL

/-! ### Soundness for a class -/

private theorem up_sound {k : K} (hk : KSound k) {a m b sh cnt R Z : ℕ} (hR : SlotInv R)
    (hZ : DeadThr R Z) (h : up k a m b sh cnt R Z = true) (hb : b % 2 = 1) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow R 6 < L) {y : ℕ}
    (hr : RiseEnd ((3*(b + 2*sh*j)+1)/2) y) (ha : Arr (a + m*j) y (allow R) L) : False := by
  have e : (3*(b + 2*sh*j)+1)/2 = (3*b+1)/2 + 3*sh*j := by
    rw [Nat.mul_assoc 2 sh j, Nat.mul_assoc 3 sh j]
    omega
  rw [e] at hr
  exact hk a m _ _ cnt true R Z hR hZ h j h2 L hL ⟨y, hr, ha⟩

private theorem noDrop_false {a m b sh cnt : ℕ}
    (h : noDrop a m b sh cnt (b + sh*(cnt-1)) = false) {j : ℕ} (h2 : j < cnt) :
    b + sh*j < a + m*j := by
  unfold noDrop at h
  cases hs : Nat.ble sh m
  · rw [hs] at h
    have hlt : b + sh*(cnt-1) < a + m*(cnt-1) := ble_false h
    have hms : m < sh := ble_false hs
    obtain ⟨d, hd⟩ : ∃ d, cnt - 1 = j + d := ⟨cnt-1-j, by omega⟩
    rw [hd, Nat.mul_add, Nat.mul_add] at hlt
    have := Nat.mul_le_mul_right d hms.le
    omega
  · rw [hs] at h
    have hlt : b < a := ble_false h
    have hsm : sh ≤ m := ble_true hs
    have := Nat.mul_le_mul_right j hsm
    omega

private theorem fallW_cases {k : K} {a m b sh cnt R Z w : ℕ}
    (h : fallW k a m b sh cnt R Z w = true) :
    w < Z ∨ noDrop a m b sh cnt w = false ∨ k a m b sh cnt false R Z = true := by
  unfold fallW at h
  cases hz : Nat.ble Z w
  · exact Or.inl (ble_false hz)
  · cases hd : noDrop a m b sh cnt w
    · exact Or.inr (Or.inl rfl)
    · rw [hz, hd] at h
      exact Or.inr (Or.inr h)

private theorem fall_sound {k : K} (hk : KSound k) {a m b sh cnt R Z : ℕ} (hR : SlotInv R)
    (hZ : DeadThr R Z) (h : fall k a m b sh cnt R Z = true) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow R 6 < L) {y : ℕ}
    (hf : FallEnd (b/2 + sh*j) y) (ha : Arr (a + m*j) y (allow R) L) : False := by
  obtain ⟨hz', hn'⟩ := fall_core hZ hL hf ha
  have hw : b/2 + sh*j ≤ b/2 + sh*(cnt-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  rcases fallW_cases (w := b/2 + sh*(cnt-1)) h with hz | hd | hc
  · omega
  · have : b/2 + sh*j < a + m*j := noDrop_false hd h2
    omega
  · exact hk a m _ _ cnt false R Z hR hZ hc j h2 L hL ⟨y, hf, ha⟩

private theorem arrive_sound {k : K} (hk : KSound k) {a m b sh cnt R : ℕ} (hR : SlotInv R)
    (h : arrive k a m b sh cnt R = true) (hb : b % 2 = 1) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow R 6 < L)
    (ha : Arr (a + m*j) (b + 2*sh*j) (allow R) L) : False := by
  have hw : b + 2*sh*j ≤ b + 2*sh*(cnt-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  obtain ⟨c0, c1⟩ := arrive_core hR hL ha hw
  have h' : arriveM k a m b sh cnt R (bandMask (b + 2*sh*(cnt-1))) = true := h
  unfold arriveM at h'
  cases hav : Nat.beq (Nat.land R (bandMask (b + 2*sh*(cnt-1)))) 0
  · rw [hav] at h'
    obtain ⟨inv', dead', hL', y1, hr, ha1⟩ := c1 (Nat.ne_of_beq_eq_false hav)
    exact up_sound hk inv' dead' h' hb h2 hL' hr ha1
  · rw [hav] at h'
    have : 1 ≤ bandMask (b + 2*sh*(cnt-1)) := ble_true h'
    exact c0 (by omega) (Nat.eq_of_beq_eq_true hav)

private theorem step_sound {k : K} (hk : KSound k) {a m b sh cnt : ℕ} {prev : Bool}
    {R Z : ℕ} (hR : SlotInv R) (hZ : DeadThr R Z)
    (h : step k a m b sh cnt prev R Z = true) : Sound a m b (2*sh) cnt prev R := by
  intro j h2 L hL ⟨y, he, ha⟩
  unfold step at h
  have par : (b + 2*sh*j) % 2 = b % 2 := by
    rw [Nat.mul_assoc]
    omega
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [show Nat.mod b 2 = 0 from hb] at h
    have half : (b + 2*sh*j)/2 = b/2 + sh*j := by
      rw [Nat.mul_assoc]
      omega
    have hf : FallEnd (b/2 + sh*j) y := by
      rw [← half]
      cases prev
      · exact fallEnd_even he (by omega)
      · exact riseEnd_even he (by omega)
    exact fall_sound hk hR hZ h h2 hL hf ha
  · rw [show Nat.mod b 2 = 1 from hb] at h
    cases prev
    · have e : b + 2*sh*j = y := fallEnd_odd he (by omega)
      rw [← e] at ha
      exact arrive_sound hk hR h hb h2 hL ha
    · exact up_sound hk hR hZ h hb h2 hL (riseEnd_odd he (by omega)) ha

private theorem node_sound {k : K} (hk : KSound k) : KSound (node k) := by
  intro a m b s cnt prev R Z hR hZ h
  unfold node at h
  cases hc : Nat.ble cnt 1
  swap
  · rw [hc] at h
    exact soloAll_sound hR hZ h
  rw [hc] at h
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · rw [show Nat.mod s 2 = 0 from hs] at h
    have := step_sound hk hR hZ h
    rwa [show 2 * Nat.div s 2 = s from by show 2 * (s/2) = s; omega] at this
  · rw [show Nat.mod s 2 = 1 from hs] at h
    cases h0 : step k a (Nat.mul 2 m) b s (Nat.div (Nat.add cnt 1) 2) prev R Z
    · rw [h0] at h
      cases h
    · rw [h0] at h
      have s0 := step_sound hk hR hZ h0
      have s1 := step_sound hk hR hZ h
      intro j h2 L hL hF
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · apply s0 (j/2) (by show j/2 < (cnt+1)/2; omega) L hL
        have e1 : a + Nat.mul 2 m * (j/2) = a + m*j := by
          show a + 2*m*(j/2) = a + m*j
          rw [Nat.mul_comm 2 m, Nat.mul_assoc]
          congr 2
          omega
        have e2 : b + 2*s*(j/2) = b + s*j := by
          rw [Nat.mul_comm 2 s, Nat.mul_assoc]
          congr 2
          omega
        rw [e1, e2]
        exact hF
      · apply s1 (j/2) (by show j/2 < cnt/2; omega) L hL
        have hj2 : j = 2*(j/2) + 1 := by omega
        have e1 : Nat.add a m + Nat.mul 2 m * (j/2) = a + m*j := by
          show a + m + 2*m*(j/2) = a + m*j
          rw [Nat.mul_comm 2 m, Nat.mul_assoc]
          conv_rhs => rw [hj2, Nat.mul_add, Nat.mul_one]
          omega
        have e2 : Nat.add b s + 2*s*(j/2) = b + s*j := by
          show b + s + 2*s*(j/2) = b + s*j
          rw [Nat.mul_comm 2 s, Nat.mul_assoc]
          conv_rhs => rw [hj2, Nat.mul_add, Nat.mul_one]
          omega
        rw [e1, e2]
        exact hF

/-- **Soundness of the corridor checker.** Whatever the fuel, a class accepted by `scan` has
no member with an admissible future. -/
theorem scan_sound (f : ℕ) : KSound (scan f) := by
  induction f with
  | zero =>
    intro a m b s cnt prev R Z _ _ h
    cases h
  | succ f ih => exact node_sound ih

/-! ## Residue classes of a window -/

/-- No odd `n` in `[lo, hi)` is the minimal valley of an admissible 72-circuit path: it would
start a path of 72 circuits with all valleys at least `n` and the Wave 14A caps. -/
def CorridorEmpty (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → n % 2 = 1 → ¬ Fut false n n (allow 1023) 72

/-- The same for the residue class `c` modulo `M`. -/
def ClassEmpty (lo hi M c : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → n % M = c → ¬ Fut false n n (allow 1023) 72

/-- **Soundness of a shard.** -/
theorem shard_sound {lo hi M c : ℕ} (h : shard lo hi M c = true) : ClassEmpty lo hi M c := by
  unfold shard at h
  cases hc : Nat.ble (Nat.add c 1) M
  · rw [hc] at h
    cases h
  rw [hc] at h
  have hcM : c + 1 ≤ M := ble_true hc
  intro n hlo hhi hmod hF
  have dm := Nat.div_add_mod' n M
  have q1 : (lo + (M - 1) - c) / M ≤ n / M := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  have q2 : n / M < (hi + (M - 1) - c) / M := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul]
    omega
  have key := scan_sound 200 _ M _ M _ false 1023 0 ⟨by decide, by decide⟩ (Or.inl rfl) h
    (n / M - (lo + (M - 1) - c) / M)
    (by show n / M - (lo + (M - 1) - c) / M < (hi + (M - 1) - c) / M - (lo + (M - 1) - c) / M
        omega)
    72 (by decide)
  have e : c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M) = n := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' q1, Nat.mul_comm]
    omega
  have key' : ¬ Fut false
      (c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M))
      (c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M))
      (allow 1023) 72 := key
  rw [e] at key'
  exact key' hF

/-- A class modulo `M` is the union of two classes modulo `2 M`. -/
theorem class_split {lo hi M c : ℕ} (h0 : ClassEmpty lo hi (2*M) c)
    (h1 : ClassEmpty lo hi (2*M) (c + M)) : ClassEmpty lo hi M c := by
  intro n hlo hhi hmod
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact h0 n hlo hhi (by simpa using hmod)
  have h2 : n % (2*M) % M = n % M := Nat.mod_mul_left_mod n 2 M
  have h3 : n % (2*M) < 2*M := Nat.mod_lt _ (by omega)
  have h4 := Nat.div_add_mod (n % (2*M)) M
  have h5 : n % (2*M) / M < 2 := by
    rw [Nat.div_lt_iff_lt_mul hM]
    omega
  rw [h2, hmod] at h4
  obtain ⟨t, ht⟩ : ∃ t, t = n % (2*M) / M := ⟨_, rfl⟩
  rw [← ht] at h4 h5
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · rw [Nat.mul_zero, Nat.zero_add] at h4
    exact h0 n hlo hhi h4.symm
  · rw [Nat.mul_one, Nat.add_comm] at h4
    exact h1 n hlo hhi h4.symm

theorem corridor_of_class {lo hi : ℕ} (h : ClassEmpty lo hi 2 1) : CorridorEmpty lo hi :=
  fun n hlo hhi hodd => h n hlo hhi hodd

/-! ## The minimal valley of a 72-circuit cycle -/

section Bridge

open Collatz.Wave14A

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

private theorem valleys_append {x y : ℕ} {a : List Circuit} (b : List Circuit)
    (p : CircuitPath x a y) :
    circuitValleys x (a ++ b) = circuitValleys x a ++ circuitValleys y b := by
  induction p with
  | nil => rfl
  | cons f _ ih => simp only [List.cons_append, circuitValleys, f.next_eq, ih]

/-- **The minimal valley of a 72-circuit cycle.** A nontrivial closed path with at most 72
maximal circuits has a minimal valley `n`; it is odd, at least the Wave 9A raw floor, below
`2^35`, and it starts a path of 72 circuits with all valleys at least `n` and with at most
`1, 2, 3, 4, 5, 6, 10` valleys below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. -/
theorem seventy_two_minimal_valley {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    ∃ n, n ∈ circuitValleys x cs ∧ (∀ v ∈ circuitValleys x cs, n ≤ v) ∧
      4563410944 ≤ n ∧ n < 2^35 ∧ n % 2 = 1 ∧ Fut false n n (allow 1023) 72 := by
  have ex : ∃ v, v ∈ circuitValleys x cs := by
    cases cs with
    | nil => exact absurd rfl ne
    | cons c cs => exact ⟨x, by simp [circuitValleys]⟩
  classical
  obtain ⟨n, mem, least⟩ :
      ∃ n, n ∈ circuitValleys x cs ∧ ∀ v ∈ circuitValleys x cs, n ≤ v :=
    ⟨Nat.find ex, Nat.find_spec ex, fun v hv => Nat.find_min' ex hv⟩
  obtain ⟨floor, -⟩ := seventy_two_valley_profile p ne size nx
  obtain ⟨v, hv, vlt⟩ := seventy_two_low_valley p ne size nx
  obtain ⟨len, -, -⟩ := seventy_two_exponents_pinned p ne size nx
  have nlow := floor n mem
  have nhigh : n < 2^35 := lt_of_le_of_lt (least v hv) vlt
  obtain ⟨a, b, rfl, pa, pb⟩ := (p5% rotateAt) p mem
  have q : CircuitPath n (b ++ a) n := (p5% joinPath) pb pa
  have len' : (b ++ a).length = 72 := by
    rw [List.length_append] at len ⊢
    omega
  have ne' : b ++ a ≠ [] := by
    intro h
    rw [h] at len'
    cases len'
  obtain ⟨-, c34, c35, c36, c38, c42, c49, c84⟩ :=
    seventy_two_valley_profile q ne' (by omega) (by omega)
  have vs : ∀ w, w ∈ circuitValleys n (b ++ a) → w ∈ circuitValleys x (a ++ b) := by
    intro w hw
    rw [valleys_append a pb] at hw
    rw [valleys_append b pa]
    simp only [List.mem_append] at hw ⊢
    exact hw.symm
  have arr : Arr n n (allow 1023) 72 := by
    refine ⟨b ++ a, n, q, len'.ge, fun w hw => least w (vs w hw), fun i hi => ?_⟩
    interval_cases i
    exacts [c34, c35, c36, c38, c42, c49, c84]
  have odd := (arr_step arr (by decide)).2.1
  exact ⟨n, mem, least, nlow, nhigh, odd, n, ⟨0, by simp, odd⟩, arr⟩

/-- **Valley floor from an empty corridor.** If no odd `n` in `[4563410944, N)` can be the
minimal valley, every valley of a 72-circuit cycle is at least `N`. -/
theorem seventy_two_floor_of_corridor {N : ℕ} (h : CorridorEmpty 4563410944 N)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) (nx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, N ≤ v := by
  obtain ⟨n, -, least, nlow, -, odd, fut⟩ := seventy_two_minimal_valley p ne size nx
  intro v hv
  by_contra hlt
  exact h n nlow (by have := least v hv; omega) odd fut

/-- **72 circuits from an empty corridor.** The 72-circuit exclusion follows as soon as no
odd `n` in `[N, 2^35)` can be the minimal valley, given that none below `N` can. -/
theorem seventy_two_of_corridor {N : ℕ} (low : CorridorEmpty 4563410944 N)
    (high : CorridorEmpty N (2^35))
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x = 1 := by
  by_contra nx
  obtain ⟨n, -, -, nlow, nhigh, odd, fut⟩ := seventy_two_minimal_valley p ne size nx
  by_cases hn : n < N
  · exact low n nlow hn odd fut
  · exact high n (by omega) nhigh odd fut

/-! ## The kernel certificate on `[4563410944, 5000000000)`

The band is split into residue classes by `scripts/wave16_16a.py`; each leaf is one kernel
evaluation of the checker, and `class_split` reassembles the odd residues. -/

-- BEGIN GENERATED CERTIFICATE (scripts/wave16_16a.py --update-lean)

private theorem leaf_0 : shard 4563410944 5000000000 4 1 = true := by
  decide +kernel
private theorem leaf_1 : shard 4563410944 5000000000 8 3 = true := by
  decide +kernel
private theorem leaf_2 : shard 4563410944 5000000000 16 7 = true := by
  decide +kernel
private theorem leaf_3 : shard 4563410944 5000000000 32 15 = true := by
  decide +kernel
private theorem leaf_4 : shard 4563410944 5000000000 256 31 = true := by
  decide +kernel
private theorem leaf_5 : shard 4563410944 5000000000 4096 159 = true := by
  decide +kernel
private theorem leaf_6 : shard 4563410944 5000000000 8192 2207 = true := by
  decide +kernel
private theorem leaf_7 : shard 4563410944 5000000000 16384 6303 = true := by
  decide +kernel
private theorem leaf_8 : shard 4563410944 5000000000 32768 14495 = true := by
  decide +kernel
private theorem leaf_9 : shard 4563410944 5000000000 65536 30879 = true := by
  decide +kernel
private theorem leaf_10 : shard 4563410944 5000000000 262144 63647 = true := by
  decide +kernel
private theorem leaf_11 : shard 4563410944 5000000000 262144 194719 = true := by
  decide +kernel
private theorem leaf_12 : shard 4563410944 5000000000 131072 129183 = true := by
  decide +kernel
private theorem leaf_13 : shard 4563410944 5000000000 2048 1183 = true := by
  decide +kernel
private theorem leaf_14 : shard 4563410944 5000000000 1024 671 = true := by
  decide +kernel
private theorem leaf_15 : shard 4563410944 5000000000 512 415 = true := by
  decide +kernel
private theorem leaf_16 : shard 4563410944 5000000000 128 95 = true := by
  decide +kernel
private theorem leaf_17 : shard 4563410944 5000000000 256 63 = true := by
  decide +kernel
private theorem leaf_18 : shard 4563410944 5000000000 512 191 = true := by
  decide +kernel
private theorem leaf_19 : shard 4563410944 5000000000 2048 447 = true := by
  decide +kernel
private theorem leaf_20 : shard 4563410944 5000000000 16384 1471 = true := by
  decide +kernel
private theorem leaf_21 : shard 4563410944 5000000000 65536 9663 = true := by
  decide +kernel
private theorem leaf_22 : shard 4563410944 5000000000 262144 42431 = true := by
  decide +kernel
private theorem leaf_23 : shard 4563410944 5000000000 262144 173503 = true := by
  decide +kernel
private theorem leaf_24 : shard 4563410944 5000000000 131072 107967 = true := by
  decide +kernel
private theorem leaf_25 : shard 4563410944 5000000000 32768 26047 = true := by
  decide +kernel
private theorem leaf_26 : shard 4563410944 5000000000 8192 5567 = true := by
  decide +kernel
private theorem leaf_27 : shard 4563410944 5000000000 4096 3519 = true := by
  decide +kernel
private theorem leaf_28 : shard 4563410944 5000000000 1024 959 = true := by
  decide +kernel
private theorem leaf_29 : shard 4563410944 5000000000 1024 127 = true := by
  decide +kernel
private theorem leaf_30 : shard 4563410944 5000000000 2048 639 = true := by
  decide +kernel
private theorem leaf_31 : shard 4563410944 5000000000 4096 1663 = true := by
  decide +kernel
private theorem leaf_32 : shard 4563410944 5000000000 16384 3711 = true := by
  decide +kernel
private theorem leaf_33 : shard 4563410944 5000000000 32768 11903 = true := by
  decide +kernel
private theorem leaf_34 : shard 4563410944 5000000000 262144 28287 = true := by
  decide +kernel
private theorem leaf_35 : shard 4563410944 5000000000 262144 159359 = true := by
  decide +kernel
private theorem leaf_36 : shard 4563410944 5000000000 131072 93823 = true := by
  decide +kernel
private theorem leaf_37 : shard 4563410944 5000000000 65536 61055 = true := by
  decide +kernel
private theorem leaf_38 : shard 4563410944 5000000000 8192 7807 = true := by
  decide +kernel
private theorem leaf_39 : shard 4563410944 5000000000 1024 383 = true := by
  decide +kernel
private theorem leaf_40 : shard 4563410944 5000000000 4096 895 = true := by
  decide +kernel
private theorem leaf_41 : shard 4563410944 5000000000 32768 2943 = true := by
  decide +kernel
private theorem leaf_42 : shard 4563410944 5000000000 65536 19327 = true := by
  decide +kernel
private theorem leaf_43 : shard 4563410944 5000000000 65536 52095 = true := by
  decide +kernel
private theorem leaf_44 : shard 4563410944 5000000000 16384 11135 = true := by
  decide +kernel
private theorem leaf_45 : shard 4563410944 5000000000 8192 7039 = true := by
  decide +kernel
private theorem leaf_46 : shard 4563410944 5000000000 2048 1919 = true := by
  decide +kernel
private theorem leaf_47 : shard 4563410944 5000000000 2048 255 = true := by
  decide +kernel
private theorem leaf_48 : shard 4563410944 5000000000 4096 1279 = true := by
  decide +kernel
private theorem leaf_49 : shard 4563410944 5000000000 8192 3327 = true := by
  decide +kernel
private theorem leaf_50 : shard 4563410944 5000000000 32768 7423 = true := by
  decide +kernel
private theorem leaf_51 : shard 4563410944 5000000000 65536 23807 = true := by
  decide +kernel
private theorem leaf_52 : shard 4563410944 5000000000 65536 56575 = true := by
  decide +kernel
private theorem leaf_53 : shard 4563410944 5000000000 16384 15615 = true := by
  decide +kernel
private theorem leaf_54 : shard 4563410944 5000000000 2048 767 = true := by
  decide +kernel
private theorem leaf_55 : shard 4563410944 5000000000 4096 1791 = true := by
  decide +kernel
private theorem leaf_56 : shard 4563410944 5000000000 8192 3839 = true := by
  decide +kernel
private theorem leaf_57 : shard 4563410944 5000000000 65536 7935 = true := by
  decide +kernel
private theorem leaf_58 : shard 4563410944 5000000000 131072 40703 = true := by
  decide +kernel
private theorem leaf_59 : shard 4563410944 5000000000 262144 106239 = true := by
  decide +kernel
private theorem leaf_60 : shard 4563410944 5000000000 262144 237311 = true := by
  decide +kernel
private theorem leaf_61 : shard 4563410944 5000000000 32768 24319 = true := by
  decide +kernel
private theorem leaf_62 : shard 4563410944 5000000000 16384 16127 = true := by
  decide +kernel
private theorem leaf_63 : shard 4563410944 5000000000 4096 511 = true := by
  decide +kernel
private theorem leaf_64 : shard 4563410944 5000000000 16384 2559 = true := by
  decide +kernel
private theorem leaf_65 : shard 4563410944 5000000000 32768 10751 = true := by
  decide +kernel
private theorem leaf_66 : shard 4563410944 5000000000 262144 27135 = true := by
  decide +kernel
private theorem leaf_67 : shard 4563410944 5000000000 262144 158207 = true := by
  decide +kernel
private theorem leaf_68 : shard 4563410944 5000000000 131072 92671 = true := by
  decide +kernel
private theorem leaf_69 : shard 4563410944 5000000000 65536 59903 = true := by
  decide +kernel
private theorem leaf_70 : shard 4563410944 5000000000 8192 6655 = true := by
  decide +kernel
private theorem leaf_71 : shard 4563410944 5000000000 4096 1535 = true := by
  decide +kernel
private theorem leaf_72 : shard 4563410944 5000000000 8192 3583 = true := by
  decide +kernel
private theorem leaf_73 : shard 4563410944 5000000000 16384 7679 = true := by
  decide +kernel
private theorem leaf_74 : shard 4563410944 5000000000 65536 15871 = true := by
  decide +kernel
private theorem leaf_75 : shard 4563410944 5000000000 65536 48639 = true := by
  decide +kernel
private theorem leaf_76 : shard 4563410944 5000000000 32768 32255 = true := by
  decide +kernel
private theorem leaf_77 : shard 4563410944 5000000000 8192 1023 = true := by
  decide +kernel
private theorem leaf_78 : shard 4563410944 5000000000 32768 5119 = true := by
  decide +kernel
private theorem leaf_79 : shard 4563410944 5000000000 65536 21503 = true := by
  decide +kernel
private theorem leaf_80 : shard 4563410944 5000000000 131072 54271 = true := by
  decide +kernel
private theorem leaf_81 : shard 4563410944 5000000000 131072 119807 = true := by
  decide +kernel
private theorem leaf_82 : shard 4563410944 5000000000 16384 13311 = true := by
  decide +kernel
private theorem leaf_83 : shard 4563410944 5000000000 8192 3071 = true := by
  decide +kernel
private theorem leaf_84 : shard 4563410944 5000000000 65536 7167 = true := by
  decide +kernel
private theorem leaf_85 : shard 4563410944 5000000000 131072 39935 = true := by
  decide +kernel
private theorem leaf_86 : shard 4563410944 5000000000 262144 105471 = true := by
  decide +kernel
private theorem leaf_87 : shard 4563410944 5000000000 262144 236543 = true := by
  decide +kernel
private theorem leaf_88 : shard 4563410944 5000000000 32768 23551 = true := by
  decide +kernel
private theorem leaf_89 : shard 4563410944 5000000000 16384 15359 = true := by
  decide +kernel
private theorem leaf_90 : shard 4563410944 5000000000 16384 2047 = true := by
  decide +kernel
private theorem leaf_91 : shard 4563410944 5000000000 32768 10239 = true := by
  decide +kernel
private theorem leaf_92 : shard 4563410944 5000000000 262144 26623 = true := by
  decide +kernel
private theorem leaf_93 : shard 4563410944 5000000000 262144 157695 = true := by
  decide +kernel
private theorem leaf_94 : shard 4563410944 5000000000 131072 92159 = true := by
  decide +kernel
private theorem leaf_95 : shard 4563410944 5000000000 65536 59391 = true := by
  decide +kernel
private theorem leaf_96 : shard 4563410944 5000000000 16384 6143 = true := by
  decide +kernel
private theorem leaf_97 : shard 4563410944 5000000000 131072 14335 = true := by
  decide +kernel
private theorem leaf_98 : shard 4563410944 5000000000 131072 79871 = true := by
  decide +kernel
private theorem leaf_99 : shard 4563410944 5000000000 65536 47103 = true := by
  decide +kernel
private theorem leaf_100 : shard 4563410944 5000000000 32768 30719 = true := by
  decide +kernel
private theorem leaf_101 : shard 4563410944 5000000000 32768 4095 = true := by
  decide +kernel
private theorem leaf_102 : shard 4563410944 5000000000 65536 20479 = true := by
  decide +kernel
private theorem leaf_103 : shard 4563410944 5000000000 131072 53247 = true := by
  decide +kernel
private theorem leaf_104 : shard 4563410944 5000000000 131072 118783 = true := by
  decide +kernel
private theorem leaf_105 : shard 4563410944 5000000000 32768 12287 = true := by
  decide +kernel
private theorem leaf_106 : shard 4563410944 5000000000 65536 28671 = true := by
  decide +kernel
private theorem leaf_107 : shard 4563410944 5000000000 262144 61439 = true := by
  decide +kernel
private theorem leaf_108 : shard 4563410944 5000000000 262144 192511 = true := by
  decide +kernel
private theorem leaf_109 : shard 4563410944 5000000000 131072 126975 = true := by
  decide +kernel
private theorem leaf_110 : shard 4563410944 5000000000 65536 8191 = true := by
  decide +kernel
private theorem leaf_111 : shard 4563410944 5000000000 262144 40959 = true := by
  decide +kernel
private theorem leaf_112 : shard 4563410944 5000000000 262144 172031 = true := by
  decide +kernel
private theorem leaf_113 : shard 4563410944 5000000000 131072 106495 = true := by
  decide +kernel
private theorem leaf_114 : shard 4563410944 5000000000 65536 24575 = true := by
  decide +kernel
private theorem leaf_115 : shard 4563410944 5000000000 131072 57343 = true := by
  decide +kernel
private theorem leaf_116 : shard 4563410944 5000000000 131072 122879 = true := by
  decide +kernel
private theorem leaf_117 : shard 4563410944 5000000000 131072 16383 = true := by
  decide +kernel
private theorem leaf_118 : shard 4563410944 5000000000 262144 81919 = true := by
  decide +kernel
private theorem leaf_119 : shard 4563410944 5000000000 262144 212991 = true := by
  decide +kernel
private theorem leaf_120 : shard 4563410944 5000000000 131072 49151 = true := by
  decide +kernel
private theorem leaf_121 : shard 4563410944 5000000000 262144 114687 = true := by
  decide +kernel
private theorem leaf_122 : shard 4563410944 5000000000 262144 245759 = true := by
  decide +kernel
private theorem leaf_123 : shard 4563410944 5000000000 262144 32767 = true := by
  decide +kernel
private theorem leaf_124 : shard 4563410944 5000000000 262144 163839 = true := by
  decide +kernel
private theorem leaf_125 : shard 4563410944 5000000000 262144 98303 = true := by
  decide +kernel
private theorem leaf_126 : shard 4563410944 5000000000 262144 229375 = true := by
  decide +kernel
private theorem leaf_127 : shard 4563410944 5000000000 262144 65535 = true := by
  decide +kernel
private theorem leaf_128 : shard 4563410944 5000000000 262144 196607 = true := by
  decide +kernel
private theorem leaf_129 : shard 4563410944 5000000000 524288 131071 = true := by
  decide +kernel
private theorem leaf_130 : shard 4563410944 5000000000 524288 393215 = true := by
  decide +kernel
private theorem leaf_131 : shard 4563410944 5000000000 524288 262143 = true := by
  decide +kernel
private theorem leaf_132 : shard 4563410944 5000000000 524288 524287 = true := by
  decide +kernel

private theorem floor_cover : ClassEmpty 4563410944 5000000000 2 1 :=
  (class_split (M := 2) (c := 1)
    (shard_sound leaf_0)
    (class_split (M := 4) (c := 3)
      (shard_sound leaf_1)
      (class_split (M := 8) (c := 7)
        (shard_sound leaf_2)
        (class_split (M := 16) (c := 15)
          (shard_sound leaf_3)
          (class_split (M := 32) (c := 31)
            (class_split (M := 64) (c := 31)
              (class_split (M := 128) (c := 31)
                (shard_sound leaf_4)
                (class_split (M := 256) (c := 159)
                  (class_split (M := 512) (c := 159)
                    (class_split (M := 1024) (c := 159)
                      (class_split (M := 2048) (c := 159)
                        (shard_sound leaf_5)
                        (class_split (M := 4096) (c := 2207)
                          (shard_sound leaf_6)
                          (class_split (M := 8192) (c := 6303)
                            (shard_sound leaf_7)
                            (class_split (M := 16384) (c := 14495)
                              (shard_sound leaf_8)
                              (class_split (M := 32768) (c := 30879)
                                (shard_sound leaf_9)
                                (class_split (M := 65536) (c := 63647)
                                  (class_split (M := 131072) (c := 63647)
                                    (shard_sound leaf_10)
                                    (shard_sound leaf_11))
                                  (shard_sound leaf_12)))))))
                      (shard_sound leaf_13))
                    (shard_sound leaf_14))
                  (shard_sound leaf_15)))
              (shard_sound leaf_16))
            (class_split (M := 64) (c := 63)
              (class_split (M := 128) (c := 63)
                (shard_sound leaf_17)
                (class_split (M := 256) (c := 191)
                  (shard_sound leaf_18)
                  (class_split (M := 512) (c := 447)
                    (class_split (M := 1024) (c := 447)
                      (shard_sound leaf_19)
                      (class_split (M := 2048) (c := 1471)
                        (class_split (M := 4096) (c := 1471)
                          (class_split (M := 8192) (c := 1471)
                            (shard_sound leaf_20)
                            (class_split (M := 16384) (c := 9663)
                              (class_split (M := 32768) (c := 9663)
                                (shard_sound leaf_21)
                                (class_split (M := 65536) (c := 42431)
                                  (class_split (M := 131072) (c := 42431)
                                    (shard_sound leaf_22)
                                    (shard_sound leaf_23))
                                  (shard_sound leaf_24)))
                              (shard_sound leaf_25)))
                          (shard_sound leaf_26))
                        (shard_sound leaf_27)))
                    (shard_sound leaf_28))))
              (class_split (M := 128) (c := 127)
                (class_split (M := 256) (c := 127)
                  (class_split (M := 512) (c := 127)
                    (shard_sound leaf_29)
                    (class_split (M := 1024) (c := 639)
                      (shard_sound leaf_30)
                      (class_split (M := 2048) (c := 1663)
                        (shard_sound leaf_31)
                        (class_split (M := 4096) (c := 3711)
                          (class_split (M := 8192) (c := 3711)
                            (shard_sound leaf_32)
                            (class_split (M := 16384) (c := 11903)
                              (shard_sound leaf_33)
                              (class_split (M := 32768) (c := 28287)
                                (class_split (M := 65536) (c := 28287)
                                  (class_split (M := 131072) (c := 28287)
                                    (shard_sound leaf_34)
                                    (shard_sound leaf_35))
                                  (shard_sound leaf_36))
                                (shard_sound leaf_37))))
                          (shard_sound leaf_38)))))
                  (class_split (M := 512) (c := 383)
                    (shard_sound leaf_39)
                    (class_split (M := 1024) (c := 895)
                      (class_split (M := 2048) (c := 895)
                        (shard_sound leaf_40)
                        (class_split (M := 4096) (c := 2943)
                          (class_split (M := 8192) (c := 2943)
                            (class_split (M := 16384) (c := 2943)
                              (shard_sound leaf_41)
                              (class_split (M := 32768) (c := 19327)
                                (shard_sound leaf_42)
                                (shard_sound leaf_43)))
                            (shard_sound leaf_44))
                          (shard_sound leaf_45)))
                      (shard_sound leaf_46))))
                (class_split (M := 256) (c := 255)
                  (class_split (M := 512) (c := 255)
                    (class_split (M := 1024) (c := 255)
                      (shard_sound leaf_47)
                      (class_split (M := 2048) (c := 1279)
                        (shard_sound leaf_48)
                        (class_split (M := 4096) (c := 3327)
                          (shard_sound leaf_49)
                          (class_split (M := 8192) (c := 7423)
                            (class_split (M := 16384) (c := 7423)
                              (shard_sound leaf_50)
                              (class_split (M := 32768) (c := 23807)
                                (shard_sound leaf_51)
                                (shard_sound leaf_52)))
                            (shard_sound leaf_53)))))
                    (class_split (M := 1024) (c := 767)
                      (shard_sound leaf_54)
                      (class_split (M := 2048) (c := 1791)
                        (shard_sound leaf_55)
                        (class_split (M := 4096) (c := 3839)
                          (shard_sound leaf_56)
                          (class_split (M := 8192) (c := 7935)
                            (class_split (M := 16384) (c := 7935)
                              (class_split (M := 32768) (c := 7935)
                                (shard_sound leaf_57)
                                (class_split (M := 65536) (c := 40703)
                                  (shard_sound leaf_58)
                                  (class_split (M := 131072) (c := 106239)
                                    (shard_sound leaf_59)
                                    (shard_sound leaf_60))))
                              (shard_sound leaf_61))
                            (shard_sound leaf_62))))))
                  (class_split (M := 512) (c := 511)
                    (class_split (M := 1024) (c := 511)
                      (class_split (M := 2048) (c := 511)
                        (shard_sound leaf_63)
                        (class_split (M := 4096) (c := 2559)
                          (class_split (M := 8192) (c := 2559)
                            (shard_sound leaf_64)
                            (class_split (M := 16384) (c := 10751)
                              (shard_sound leaf_65)
                              (class_split (M := 32768) (c := 27135)
                                (class_split (M := 65536) (c := 27135)
                                  (class_split (M := 131072) (c := 27135)
                                    (shard_sound leaf_66)
                                    (shard_sound leaf_67))
                                  (shard_sound leaf_68))
                                (shard_sound leaf_69))))
                          (shard_sound leaf_70)))
                      (class_split (M := 2048) (c := 1535)
                        (shard_sound leaf_71)
                        (class_split (M := 4096) (c := 3583)
                          (shard_sound leaf_72)
                          (class_split (M := 8192) (c := 7679)
                            (shard_sound leaf_73)
                            (class_split (M := 16384) (c := 15871)
                              (class_split (M := 32768) (c := 15871)
                                (shard_sound leaf_74)
                                (shard_sound leaf_75))
                              (shard_sound leaf_76))))))
                    (class_split (M := 1024) (c := 1023)
                      (class_split (M := 2048) (c := 1023)
                        (class_split (M := 4096) (c := 1023)
                          (shard_sound leaf_77)
                          (class_split (M := 8192) (c := 5119)
                            (class_split (M := 16384) (c := 5119)
                              (shard_sound leaf_78)
                              (class_split (M := 32768) (c := 21503)
                                (shard_sound leaf_79)
                                (class_split (M := 65536) (c := 54271)
                                  (shard_sound leaf_80)
                                  (shard_sound leaf_81))))
                            (shard_sound leaf_82)))
                        (class_split (M := 4096) (c := 3071)
                          (shard_sound leaf_83)
                          (class_split (M := 8192) (c := 7167)
                            (class_split (M := 16384) (c := 7167)
                              (class_split (M := 32768) (c := 7167)
                                (shard_sound leaf_84)
                                (class_split (M := 65536) (c := 39935)
                                  (shard_sound leaf_85)
                                  (class_split (M := 131072) (c := 105471)
                                    (shard_sound leaf_86)
                                    (shard_sound leaf_87))))
                              (shard_sound leaf_88))
                            (shard_sound leaf_89))))
                      (class_split (M := 2048) (c := 2047)
                        (class_split (M := 4096) (c := 2047)
                          (class_split (M := 8192) (c := 2047)
                            (shard_sound leaf_90)
                            (class_split (M := 16384) (c := 10239)
                              (shard_sound leaf_91)
                              (class_split (M := 32768) (c := 26623)
                                (class_split (M := 65536) (c := 26623)
                                  (class_split (M := 131072) (c := 26623)
                                    (shard_sound leaf_92)
                                    (shard_sound leaf_93))
                                  (shard_sound leaf_94))
                                (shard_sound leaf_95))))
                          (class_split (M := 8192) (c := 6143)
                            (shard_sound leaf_96)
                            (class_split (M := 16384) (c := 14335)
                              (class_split (M := 32768) (c := 14335)
                                (class_split (M := 65536) (c := 14335)
                                  (shard_sound leaf_97)
                                  (shard_sound leaf_98))
                                (shard_sound leaf_99))
                              (shard_sound leaf_100))))
                        (class_split (M := 4096) (c := 4095)
                          (class_split (M := 8192) (c := 4095)
                            (class_split (M := 16384) (c := 4095)
                              (shard_sound leaf_101)
                              (class_split (M := 32768) (c := 20479)
                                (shard_sound leaf_102)
                                (class_split (M := 65536) (c := 53247)
                                  (shard_sound leaf_103)
                                  (shard_sound leaf_104))))
                            (class_split (M := 16384) (c := 12287)
                              (shard_sound leaf_105)
                              (class_split (M := 32768) (c := 28671)
                                (shard_sound leaf_106)
                                (class_split (M := 65536) (c := 61439)
                                  (class_split (M := 131072) (c := 61439)
                                    (shard_sound leaf_107)
                                    (shard_sound leaf_108))
                                  (shard_sound leaf_109)))))
                          (class_split (M := 8192) (c := 8191)
                            (class_split (M := 16384) (c := 8191)
                              (class_split (M := 32768) (c := 8191)
                                (shard_sound leaf_110)
                                (class_split (M := 65536) (c := 40959)
                                  (class_split (M := 131072) (c := 40959)
                                    (shard_sound leaf_111)
                                    (shard_sound leaf_112))
                                  (shard_sound leaf_113)))
                              (class_split (M := 32768) (c := 24575)
                                (shard_sound leaf_114)
                                (class_split (M := 65536) (c := 57343)
                                  (shard_sound leaf_115)
                                  (shard_sound leaf_116))))
                            (class_split (M := 16384) (c := 16383)
                              (class_split (M := 32768) (c := 16383)
                                (class_split (M := 65536) (c := 16383)
                                  (shard_sound leaf_117)
                                  (class_split (M := 131072) (c := 81919)
                                    (shard_sound leaf_118)
                                    (shard_sound leaf_119)))
                                (class_split (M := 65536) (c := 49151)
                                  (shard_sound leaf_120)
                                  (class_split (M := 131072) (c := 114687)
                                    (shard_sound leaf_121)
                                    (shard_sound leaf_122))))
                              (class_split (M := 32768) (c := 32767)
                                (class_split (M := 65536) (c := 32767)
                                  (class_split (M := 131072) (c := 32767)
                                    (shard_sound leaf_123)
                                    (shard_sound leaf_124))
                                  (class_split (M := 131072) (c := 98303)
                                    (shard_sound leaf_125)
                                    (shard_sound leaf_126)))
                                (class_split (M := 65536) (c := 65535)
                                  (class_split (M := 131072) (c := 65535)
                                    (shard_sound leaf_127)
                                    (shard_sound leaf_128))
                                  (class_split (M := 131072) (c := 131071)
                                    (class_split (M := 262144) (c := 131071)
                                      (shard_sound leaf_129)
                                      (shard_sound leaf_130))
                                    (class_split (M := 262144) (c := 262143)
                                      (shard_sound leaf_131)
                                      (shard_sound leaf_132)))))))))))))))))))

-- END GENERATED CERTIFICATE

/-- **Corridor certificate.** No odd `n` in `[4563410944, 5000000000)` starts a path of 72
circuits with all valleys at least `n` and the Wave 14A caps. -/
theorem corridor_floor_certificate : CorridorEmpty 4563410944 5000000000 :=
  corridor_of_class floor_cover

/-- **Valley floor of a 72-circuit cycle (unconditional).** Every valley of a nontrivial
closed path with at most 72 maximal circuits is at least `5000000000`. -/
theorem seventy_two_valley_floor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 5000000000 ≤ v :=
  seventy_two_floor_of_corridor corridor_floor_certificate p ne size nx

/-- **The window of the minimal valley (unconditional).** The minimal valley of a nontrivial
closed path with at most 72 maximal circuits lies in `[5000000000, 2^35)`. -/
theorem seventy_two_minimal_valley_window {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    ∃ n, n ∈ circuitValleys x cs ∧ (∀ v ∈ circuitValleys x cs, n ≤ v) ∧
      5000000000 ≤ n ∧ n < 2^35 ∧ n % 2 = 1 ∧ Fut false n n (allow 1023) 72 := by
  obtain ⟨n, mem, least, -, nhigh, odd, fut⟩ := seventy_two_minimal_valley p ne size nx
  exact ⟨n, mem, least, seventy_two_valley_floor p ne size nx n mem, nhigh, odd, fut⟩

/-- **72 circuits from the residual corridor.** The 72-circuit exclusion follows as soon as
no odd `n` in `[5000000000, 2^35)` can be the minimal valley. -/
theorem seventy_two_of_residual_corridor (high : CorridorEmpty 5000000000 (2^35))
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x = 1 :=
  seventy_two_of_corridor corridor_floor_certificate high p ne size

/-- **72 circuits from one finite computation.** The 72-circuit exclusion follows from 32
evaluations of the corridor checker, one for each odd residue modulo 64 of the residual
window `[5000000000, 2^35)`. -/
theorem seventy_two_of_residual_scan
    (cert : ∀ c, c < 64 → c % 2 = 1 → shard 5000000000 34359738368 64 c = true)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x = 1 := by
  refine seventy_two_of_residual_corridor (fun n hlo hhi hodd => ?_) p ne size
  exact shard_sound (cert (n % 64) (Nat.mod_lt _ (by decide)) (by omega)) n hlo
    (by norm_num at hhi ⊢; exact hhi) rfl

end Bridge

end Collatz.Wave16A

#print axioms Collatz.Wave16A.scan_sound
#print axioms Collatz.Wave16A.shard_sound
#print axioms Collatz.Wave16A.class_split
#print axioms Collatz.Wave16A.corridor_of_class
#print axioms Collatz.Wave16A.seventy_two_minimal_valley
#print axioms Collatz.Wave16A.seventy_two_floor_of_corridor
#print axioms Collatz.Wave16A.seventy_two_of_corridor
#print axioms Collatz.Wave16A.corridor_floor_certificate
#print axioms Collatz.Wave16A.seventy_two_valley_floor
#print axioms Collatz.Wave16A.seventy_two_minimal_valley_window
#print axioms Collatz.Wave16A.seventy_two_of_residual_corridor
#print axioms Collatz.Wave16A.seventy_two_of_residual_scan
