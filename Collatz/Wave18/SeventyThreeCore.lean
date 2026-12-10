/-!
# Wave 18B — Import-Free Compressed 73-Circuit Corridor Checker Core

This module extracts the pure core `Nat`/`Bool` compressed 11-slot corridor checker
definitions from `Collatz.Wave18.SeventyThreeCorridorAndDensity` verbatim, with zero
imports, so that the residual-window shard modules can be kernel-checked with minimal
memory (`< 900 MB` RSS each) and no Mathlib import overhead.

`Collatz.Wave18.SeventyThreeExcluded` bridges `Collatz.Wave18.SeventyThreeCore.shard73`
to `Collatz.Wave18.SeventyThreeCorridorAndDensity.shard73` and reassembles all shard
leaves into the unconditional 73-circuit exclusion (`≥ 74` circuits).
-/

namespace Collatz.Wave18.SeventyThreeCore

/-! ## The compressed 11-slot checker

All functions below are written with raw `Nat` primitives and recursors so that the kernel
evaluates them with its built-in arithmetic. -/

/-- The slot mask of the band of an upper bound `w` of a valley (`0` if `2^84 ≤ w`). -/
noncomputable def bandMask73 (w : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
   (@Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
     (@Bool.rec (fun _ => Nat)
      (@Bool.rec (fun _ => Nat)
       (@Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) 0 2047 (Nat.ble w 19342813113834066795298815))
        127 (Nat.ble w 562949953421311))
       63 (Nat.ble w 4398046511103))
      31 (Nat.ble w 274877906943))
     15 (Nat.ble w 68719476735))
    7 (Nat.ble w 34359738367))
   3 (Nat.ble w 17179869183)

/-- The lower bound of the lowest free slot in the 11-bit mask `R`. -/
noncomputable def zOf73 (R : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) 0
   (@Bool.rec (fun _ => Nat) 17179869184
    (@Bool.rec (fun _ => Nat) 34359738368
     (@Bool.rec (fun _ => Nat) 68719476736
      (@Bool.rec (fun _ => Nat) 274877906944
       (@Bool.rec (fun _ => Nat) 4398046511104
        (@Bool.rec (fun _ => Nat) 562949953421312 19342813113834066795298816
          (Nat.beq (Nat.mod R 2048) 0))
        (Nat.beq (Nat.mod R 128) 0))
       (Nat.beq (Nat.mod R 64) 0))
      (Nat.beq (Nat.mod R 32) 0))
     (Nat.beq (Nat.mod R 16) 0))
    (Nat.beq (Nat.mod R 8) 0))
   (Nat.beq (Nat.mod R 4) 0)

/-- Remove the largest free slot of `R` inside the mask `M`. -/
noncomputable def take73 (R M : Nat) : Nat := Nat.sub R (Nat.pow 2 (Nat.log2 (Nat.land R M)))

/-- Checker states: a class `n = a + m j`, `j < cnt`, of candidate minimal valleys, the
current value `b + s j`, the phase, the free slots and the dead threshold. -/
abbrev K73 := Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool

/-- States of a single candidate `a` with current value `b`. -/
abbrev KS73 := Nat → Nat → Bool → Nat → Nat → Bool

/-! ### A single candidate (with O(1) mod-3 minimal-valley filter) -/

noncomputable def upS73 (k : KS73) (a b R Z : Nat) : Bool :=
  k a (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) true R Z

noncomputable def arriveRS73 (k : KS73) (a b R : Nat) : Bool := upS73 k a b R (zOf73 R)

noncomputable def arriveMS73 (k : KS73) (a b R M : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveRS73 k a b (take73 R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

noncomputable def fallS73 (k : KS73) (a b R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a b false R Z) (Nat.ble a b)) (Nat.ble Z b)

noncomputable def oddS73 (k : KS73) (a b : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveMS73 k a b R (bandMask73 b)) (upS73 k a b R Z) prev

noncomputable def stepS73 (k : KS73) : KS73 := fun a b prev R Z =>
  @Nat.rec (fun _ => Bool) (fallS73 k a (Nat.div b 2) R Z)
    (fun _ _ => oddS73 k a b prev R Z) (Nat.mod b 2)

noncomputable def solo73 (f : Nat) : KS73 :=
  @Nat.rec (fun _ => KS73) (fun _ _ _ _ _ => false) (fun _ k => stepS73 k) f

/-- Single-candidate check with O(1) mod-3 minimal-valley kill (`3 ∣ a` dies immediately). -/
noncomputable def soloMod3 (a b : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (solo73 600 a b prev R Z) true (Nat.beq (Nat.mod a 3) 0)

noncomputable def soloAll73 (a m b s cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => @Bool.rec (fun _ => Bool) false ih
      (soloMod3 (Nat.add a (Nat.mul m j)) (Nat.add b (Nat.mul s j)) prev R Z)) cnt

/-! ### A class of candidates (with O(1) certified multi-bit valley jump) -/

noncomputable def up73 (k : K73) (a m b sh cnt R Z : Nat) : Bool :=
  k a m (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) (Nat.mul 3 sh) cnt true R Z

/-- Fast modular inverse of odd `u` modulo `p2 = 2^t`. -/
noncomputable def invPow2Fast (u p2 t : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Nat.rec (fun _ => Nat → Nat) (fun inv => inv)
      (fun _ ih inv =>
        ih (Nat.mod (Nat.mul inv (Nat.sub (Nat.add p2 2) (Nat.mod (Nat.mul u inv) p2))) p2))
      3 u)
    u (Nat.ble t 3)

/-- Heuristic jump depth `t` from `Z` and `w + 1` (capped at `28`). -/
noncomputable def guessT (w1 Z : Nat) : Nat :=
  let q := Nat.div (Nat.mul 2 Z) w1
  @Bool.rec (fun _ => Nat)
    (let t := Nat.div (Nat.mul (Nat.log2 q) 17) 10
     @Bool.rec (fun _ => Nat) 28 t (Nat.ble t 28))
    (@Bool.rec (fun _ => Nat) 0 1 (Nat.ble (Nat.mul 3 w1) (Nat.mul 4 Z)))
    (Nat.ble q 1)

/-- Execute a certified `t`-bit valley jump. -/
noncomputable def jumpExec (k : K73) (a m b sh cnt R Z p2 p3 j0 : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (let p3n := Nat.mul 3 p3
     let b_start := Nat.add b (Nat.mul (Nat.mul 2 sh) j0)
     let b_new := Nat.sub (Nat.mul (Nat.div (Nat.add b_start 1) (Nat.mul 2 p2)) p3n) 1
     let cnt_new := Nat.add (Nat.div (Nat.sub (Nat.sub cnt 1) j0) p2) 1
     k (Nat.add a (Nat.mul m j0)) (Nat.mul m p2) b_new (Nat.mul sh p3n) cnt_new true R Z)
    true (Nat.ble cnt j0)

/-- Certify `(u + sh * j0) % 2^t = 0` before jumping; fallback to `up73` otherwise. -/
noncomputable def jumpCheck (k : K73) (a m b sh cnt R Z p2 p3 u j0 : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (up73 k a m b sh cnt R Z)
    (jumpExec k a m b sh cnt R Z p2 p3 j0)
    (Nat.beq (Nat.mod (Nat.add u (Nat.mul sh j0)) p2) 0)

/-- Certified O(1) multi-bit valley jump rule: checks `3^t * (w + 1) ≤ 2 * 2^t * Z` and `sh % 2 = 1`. -/
noncomputable def tryJumpP (k : K73) (a m b sh cnt R Z w1 t p2 p3 : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (up73 k a m b sh cnt R Z)
    (@Bool.rec (fun _ => Bool)
      (let u := Nat.div (Nat.add b 1) 2
       let inv := invPow2Fast (Nat.mod sh p2) p2 t
       let j0 := Nat.mod (Nat.sub p2 (Nat.mod (Nat.mul u inv) p2)) p2
       jumpCheck k a m b sh cnt R Z p2 p3 u j0)
      (up73 k a m b sh cnt R Z) (Nat.beq (Nat.mod sh 2) 0))
    (Nat.ble (Nat.mul p3 w1) (Nat.mul (Nat.mul 2 p2) Z))

noncomputable def arriveRT73 (k : K73) (a m b sh cnt R Z w1 t : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (tryJumpP k a m b sh cnt R Z w1 t (Nat.pow 2 t) (Nat.pow 3 t))
    (up73 k a m b sh cnt R Z) (Nat.beq t 0)

noncomputable def arriveRZ73 (k : K73) (a m b sh cnt R Z w1 : Nat) : Bool :=
  arriveRT73 k a m b sh cnt R Z w1 (guessT w1 Z)

noncomputable def arriveR73 (k : K73) (a m b sh cnt R w : Nat) : Bool :=
  arriveRZ73 k a m b sh cnt R (zOf73 R) (Nat.add w 1)

noncomputable def arriveM73 (k : K73) (a m b sh cnt R w M : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveR73 k a m b sh cnt (take73 R M) w) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

noncomputable def arriveW73 (k : K73) (a m b sh cnt R w : Nat) : Bool :=
  arriveM73 k a m b sh cnt R w (bandMask73 w)

noncomputable def noDrop73 (a m b sh cnt w : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble (Nat.add a (Nat.mul m (Nat.sub cnt 1))) w)
    (Nat.ble a b) (Nat.ble sh m)

noncomputable def fallW73 (k : K73) (a m b sh cnt R Z w : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a m b sh cnt false R Z) (noDrop73 a m b sh cnt w))
    (Nat.ble Z w)

noncomputable def fall73 (k : K73) (a m b sh cnt R Z : Nat) : Bool :=
  fallW73 k a m (Nat.div b 2) sh cnt R Z (Nat.add (Nat.div b 2) (Nat.mul sh (Nat.sub cnt 1)))

noncomputable def odd73 (k : K73) (a m b sh cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (arriveW73 k a m b sh cnt R (Nat.add b (Nat.mul (Nat.mul 2 sh) (Nat.sub cnt 1))))
    (up73 k a m b sh cnt R Z) prev

noncomputable def step73 (k : K73) (a m b sh cnt : Nat) (prev : Bool) (R Z : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) (fall73 k a m b sh cnt R Z)
    (fun _ _ => odd73 k a m b sh cnt prev R Z) (Nat.mod b 2)

/-- Split the class by parity of `j` when `s` is odd; classes with `cnt ≤ 4` go to `soloAll73`
(with O(1) mod-3 leaf filtering). -/
noncomputable def node73 (k : K73) : K73 := fun a m b s cnt prev R Z =>
  @Bool.rec (fun _ => Bool)
    (@Nat.rec (fun _ => Bool) (step73 k a m b (Nat.div s 2) cnt prev R Z)
      (fun _ _ => @Bool.rec (fun _ => Bool) false
        (step73 k (Nat.add a m) (Nat.mul 2 m) (Nat.add b s) s (Nat.div cnt 2) prev R Z)
        (step73 k a (Nat.mul 2 m) b s (Nat.div (Nat.add cnt 1) 2) prev R Z))
      (Nat.mod s 2))
    (soloAll73 a m b s cnt prev R Z) (Nat.ble cnt 4)

/-- The compressed 11-slot `m = 73` corridor checker with fuel `f`. -/
noncomputable def scan73 (f : Nat) : K73 :=
  @Nat.rec (fun _ => K73) (fun _ _ _ _ _ _ _ _ => false) (fun _ k => node73 k) f

/-- The checker on the candidates `c + M q`, `qlo ≤ q < qhi`. -/
noncomputable def shardQ73 (M c qlo qhi : Nat) : Bool :=
  scan73 200 (Nat.add c (Nat.mul M qlo)) M (Nat.add c (Nat.mul M qlo)) M (Nat.sub qhi qlo)
    false 2047 0

/-- Compressed `m = 73` corridor checker on residue class `c` modulo `M` of `[lo, hi)`. -/
noncomputable def shard73 (lo hi M c : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (shardQ73 M c (Nat.div (Nat.sub (Nat.add lo (Nat.sub M 1)) c) M)
      (Nat.div (Nat.sub (Nat.add hi (Nat.sub M 1)) c) M))
    (Nat.ble (Nat.add c 1) M)

end Collatz.Wave18.SeventyThreeCore
