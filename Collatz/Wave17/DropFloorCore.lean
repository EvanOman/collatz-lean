/-!
# Wave 17D — Zero-Import SIMD Raw-Convergence Floor Checker Core

Extracts the pure `Nat`/`Bool` SIMD packet checker (`ownScan` + `jump8` + `packetRound` +
10 inverse-coalescence rows) verbatim from `Collatz.Wave5.UnconditionalCircuits`,
`Collatz.Wave6.HighCircuitExclusions`, `Collatz.Wave7.FiftyPlusCircuits`, and
`Collatz.Wave9.SimonsDeWegerAndCoupling`, with zero imports, so the 8 drop-floor shards
covering `[4,563,410,944, 6,174,023,680)` can be kernel-checked with minimal RSS and
zero Mathlib overhead.
-/

namespace Collatz.Wave17.DropFloorCore

def shortStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def slope8 (r : Nat) : Nat :=
  (0xcd0a22c5b22d916c83cc1e60f307983cc0a205107983cc03605144581440a205116c806c5b201b16c81440a205100480245b201b16c8b640a2051079814403605107983cc01200907983cc0a200916c8b6403601b028806c0a201b079802401200907983cc0a200944583cc1e60f3079806c0a201b07983cc03601b00d806c03601b07981440a2051079800d11600316c83cc1e60f302881441e600344583cc1e60f316c806c0a201b00d806c03601b02881440a201b07983cc01200907980245b200902881440a205100d806c1e60034458b641e60f307981445b2051028814403601b028814401201b16c83cc1e60f307980241e6009445806c03601b00d806c1e600907983cc03601b16c806c0a201b028814400600316c8b641e600307983cc0a205100d81441e605116c806c03601b028814403600316c8b640a205102881441e605116c8b6401200902881440a200916c806c03601b02880245b200907981440a205100d806c0a200916c81440a205144580241e6009028814401200907983cc036009028814403601b028806c1e601b079806c03601b02881440a2001 >>> (13 * r)) % 8192

def intercept8 (r : Nat) : Nat :=
  (0xcd022285b02d816783c81dc0f207603b00a005007483a4034050401813009804c151006853801a14a812809404a004002050e01a13f09f808e047068811c02e04706703380100080650328086008128894402c016020805808001605f001c00e00705e02f007c00833402d816c0b6059805007601405782bc028014009804c02601405380e00700380520008b620020ef82841420a101a80d41360022ab82601300980de8044062011008004002201101780bc05e011044822400a005043001431600501580b005802c00700380fa00222285b00f207903b00a02bc028013009801a00d012809400800d09f81ac0d606b03380100ca0041bd002c01600b005802c0bc00402d816c01400a083802803a00a00e007000200107903c80a0001026013003401a004006808e01a067002001000800b005800e00105b02d8028014009805007001405082840040020088044022002044801400a00500700080f2002013003401a00d002001001600202d802801400a0790004034001004002000200100a00500040010028014004002002000801400200400040020010010008002000 >>> (13 * r)) % 8192

def jump8 (n : Nat) : Nat :=
  intercept8 (n % 256) + slope8 (n % 256) * (n / 256)

def reachesBelow (a : Nat) : Nat → Nat → Bool
  | 0, b => decide (b < a)
  | t + 1, b => decide (b < a) || reachesBelow a t (jump8 b)

def laneBase : Nat := 2 ^ 54
def laneMask : Nat := 2 ^ 54 - 1

def fastUnits (n : Nat) : Nat := (laneBase ^ n - 1) / laneMask
def fastIndices (n : Nat) : Nat := (n * laneBase ^ n - laneBase * fastUnits n) / laneMask

def packetRound (units half y : Nat) : Nat :=
  let odd := y &&& units
  ((y + ((y &&& (18014398509481983 * odd)) <<< 1) + odd) >>> 1) &&& half

structure InverseRow where
  steps : Nat
  imageStride : Nat
  residue : Nat
  seed : Nat

def inverseRows : List InverseRow :=
  [⟨6, 243, 182, 47⟩, ⟨8, 2187, 1640, 191⟩, ⟨5, 81, 20, 7⟩, ⟨10, 19683, 14762, 767⟩,
   ⟨7, 729, 182, 31⟩, ⟨5, 81, 71, 27⟩, ⟨12, 177147, 132860, 3071⟩,
   ⟨9, 6561, 1640, 127⟩, ⟨13, 531441, 132860, 2047⟩, ⟨2, 9, 8, 3⟩]

def inverseApplies (a m b s : Nat) (r : InverseRow) : Bool :=
  decide (b % r.imageStride = r.residue ∧ s % r.imageStride = 0 ∧
    2 ^ r.steps * b ≤ r.imageStride * a ∧ 2 ^ r.steps * s ≤ r.imageStride * m)

def prune (a m b s : Nat) : Bool :=
  decide ((b < a ∧ s ≤ m) ∨ (b % 3 = 2 ∧ s % 3 = 0 ∧ 2 * b ≤ 3 * a ∧ 2 * s ≤ 3 * m)) ||
    inverseRows.any (inverseApplies a m b s)

def ownFinish : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, _, mask, y => mask == 0 || reachesBelow a 110 (y % 2 ^ 54)
  | e + 1, a, m, mask, y => mask == 0 ||
      let n := 2 ^ e
      let bits := 54 * n
      ownFinish e a m (mask % (1 <<< bits)) (y % (1 <<< bits)) &&
      ownFinish e (a + m * n) m (mask >>> bits) (y >>> bits)

def ownRounds (e a m units half safe bias : Nat) : Nat → Nat → Nat → Bool
  | 0, mask, y => ownFinish e a m mask y
  | k + 1, mask, y => if mask == 0 then true else if y &&& safe == y then
      ownRounds e a m units half safe bias k (mask &&& (y + bias)) (packetRound units half y)
    else ownFinish e a m mask y

def ownScanFast (e slots u idx half safe guardU fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, m, b, s => prune a m b s ||
      let y := b * u + s * idx
      decide (b + s * slots < 2 ^ 54 ∧ a + m * slots ≤ 2 ^ 53) &&
        ownRounds e a m u half safe (guardU - (a * u + m * idx)) fuel guardU y
  | h + 1, a, m, b, s => prune a m b s ||
      (ownScanFast e slots u idx half safe guardU fuel h
          a (2 * m) (shortStep b) (if b % 2 = 0 then s else 3 * s) &&
       ownScanFast e slots u idx half safe guardU fuel h
          (a + m) (2 * m) (shortStep (b + s)) (if (b + s) % 2 = 0 then s else 3 * s))

def runScan (e fuel h a m b s : Nat) : Bool :=
  let slots := 2 ^ e
  let u := fastUnits slots
  let idx := fastIndices slots
  ownScanFast e slots u idx ((2 ^ 53 - 1) * u) ((2 ^ 52 - 1) * u) (2 ^ 53 * u) fuel h a m b s

end Collatz.Wave17.DropFloorCore
