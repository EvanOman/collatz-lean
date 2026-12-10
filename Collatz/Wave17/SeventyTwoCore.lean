/-!
# Wave 17B — Import-Free 72-Circuit Corridor Checker Core

This module extracts the pure core `Nat`/`Bool` corridor checker definitions from
`Collatz.Wave16.SeventyTwoUnconditional` (`Collatz.Wave16A`) verbatim, with zero
imports, so that the 55 residual-window shard modules can be kernel-checked with
minimal memory (`< 900 MB` RSS each) and no Mathlib import overhead.

`Collatz.Wave17.SeventyTwoExcluded` bridges `Collatz.Wave17.SeventyTwoCore.shard`
to `Collatz.Wave16A.shard` and reassembles all 5,008 shard leaves into the
unconditional 72-circuit exclusion.
-/

namespace Collatz.Wave17.SeventyTwoCore

/-! ## The checker

All functions below are written with raw `Nat` primitives and recursors so that the kernel
evaluates them with its built-in arithmetic. -/

/-- The slot mask of the band of an upper bound `w` of a valley (`0` if `2^84 ≤ w`). -/
noncomputable def bandMask (w : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
   (@Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
     (@Bool.rec (fun _ => Nat)
      (@Bool.rec (fun _ => Nat)
       (@Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) 0 1023 (Nat.ble w 19342813113834066795298815))
        63 (Nat.ble w 562949953421311))
       31 (Nat.ble w 4398046511103))
      15 (Nat.ble w 274877906943))
     7 (Nat.ble w 68719476735))
    3 (Nat.ble w 34359738367))
   1 (Nat.ble w 17179869183)

/-- The lower bound of the lowest free slot. -/
noncomputable def zOf (R : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) 0
   (@Bool.rec (fun _ => Nat) 17179869184
    (@Bool.rec (fun _ => Nat) 34359738368
     (@Bool.rec (fun _ => Nat) 68719476736
      (@Bool.rec (fun _ => Nat) 274877906944
       (@Bool.rec (fun _ => Nat) 4398046511104
        (@Bool.rec (fun _ => Nat) 562949953421312 19342813113834066795298816
          (Nat.beq (Nat.mod R 1024) 0))
        (Nat.beq (Nat.mod R 64) 0))
       (Nat.beq (Nat.mod R 32) 0))
      (Nat.beq (Nat.mod R 16) 0))
     (Nat.beq (Nat.mod R 8) 0))
    (Nat.beq (Nat.mod R 4) 0))
   (Nat.beq (Nat.mod R 2) 0)

/-- Remove the largest free slot of `R` inside the mask `M`. -/
noncomputable def take (R M : Nat) : Nat := Nat.sub R (Nat.pow 2 (Nat.log2 (Nat.land R M)))

/-- Checker states: a class `n = a + m j`, `j < cnt`, of candidate minimal valleys, the
current value `b + s j`, the phase, the free slots and the dead threshold. -/
abbrev K := Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool

/-- States of a single candidate `a` with current value `b`. -/
abbrev KS := Nat → Nat → Bool → Nat → Nat → Bool

/-! ### A single candidate -/

noncomputable def upS (k : KS) (a b R Z : Nat) : Bool :=
  k a (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) true R Z

noncomputable def arriveRS (k : KS) (a b R : Nat) : Bool := upS k a b R (zOf R)

noncomputable def arriveMS (k : KS) (a b R M : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveRS k a b (take R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

/-- The halved value `b`: dead when below the dead threshold or below the candidate. -/
noncomputable def fallS (k : KS) (a b R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a b false R Z) (Nat.ble a b)) (Nat.ble Z b)

noncomputable def oddS (k : KS) (a b : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveMS k a b R (bandMask b)) (upS k a b R Z) prev

/-- One shortcut step of the value `b` of the candidate `a`. -/
noncomputable def stepS (k : KS) : KS := fun a b prev R Z =>
  @Nat.rec (fun _ => Bool) (fallS k a (Nat.div b 2) R Z)
    (fun _ _ => oddS k a b prev R Z) (Nat.mod b 2)

/-- The trajectory of a single candidate, with fuel. -/
noncomputable def solo (f : Nat) : KS :=
  @Nat.rec (fun _ => KS) (fun _ _ _ _ _ => false) (fun _ k => stepS k) f

/-! ### A class of candidates -/

/-- An odd step `x ↦ (3x+1)/2`, for the values `b + 2 sh j` with `b` odd. -/
noncomputable def up (k : K) (a m b sh cnt R Z : Nat) : Bool :=
  k a m (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) (Nat.mul 3 sh) cnt true R Z

noncomputable def arriveR (k : K) (a m b sh cnt R : Nat) : Bool :=
  up k a m b sh cnt R (zOf R)

noncomputable def arriveM (k : K) (a m b sh cnt R M : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveR k a m b sh cnt (take R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

/-- The values `b + 2 sh j` are valleys: they take a slot, or the class is dead. -/
noncomputable def arrive (k : K) (a m b sh cnt R : Nat) : Bool :=
  arriveM k a m b sh cnt R (bandMask (Nat.add b (Nat.mul (Nat.mul 2 sh) (Nat.sub cnt 1))))

/-- `false` when the values `b + sh j` are below the candidates `a + m j` on the whole
class; `w` is the last value. -/
noncomputable def noDrop (a m b sh cnt w : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble (Nat.add a (Nat.mul m (Nat.sub cnt 1))) w)
    (Nat.ble a b) (Nat.ble sh m)

noncomputable def fallW (k : K) (a m b sh cnt R Z w : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a m b sh cnt false R Z) (noDrop a m b sh cnt w))
    (Nat.ble Z w)

/-- A halving of the even values `b + 2 sh j`: the class is dead when the new values are
below the dead threshold or below the candidates. -/
noncomputable def fall (k : K) (a m b sh cnt R Z : Nat) : Bool :=
  fallW k a m (Nat.div b 2) sh cnt R Z (Nat.add (Nat.div b 2) (Nat.mul sh (Nat.sub cnt 1)))

noncomputable def odd (k : K) (a m b sh cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arrive k a m b sh cnt R) (up k a m b sh cnt R Z) prev

/-- One shortcut step of the values `b + 2 sh j`, whose parity is that of `b`. -/
noncomputable def step (k : K) (a m b sh cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) (fall k a m b sh cnt R Z)
    (fun _ _ => odd k a m b sh cnt prev R Z) (Nat.mod b 2)

/-- Follow every member of a class separately. -/
noncomputable def soloAll (a m b s cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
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
noncomputable def scan (f : Nat) : K :=
  @Nat.rec (fun _ => K) (fun _ _ _ _ _ _ _ _ => false) (fun _ k => node k) f

/-- The checker on the candidates `c + M q`, `qlo ≤ q < qhi`. -/
noncomputable def shardQ (M c qlo qhi : Nat) : Bool :=
  scan 200 (Nat.add c (Nat.mul M qlo)) M (Nat.add c (Nat.mul M qlo)) M (Nat.sub qhi qlo)
    false 1023 0

/-- The checker on the residue class `c` modulo `M` of the window `[lo, hi)`. -/
noncomputable def shard (lo hi M c : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (shardQ M c (Nat.div (Nat.sub (Nat.add lo (Nat.sub M 1)) c) M)
      (Nat.div (Nat.sub (Nat.add hi (Nat.sub M 1)) c) M))
    (Nat.ble (Nat.add c 1) M)

end Collatz.Wave17.SeventyTwoCore
