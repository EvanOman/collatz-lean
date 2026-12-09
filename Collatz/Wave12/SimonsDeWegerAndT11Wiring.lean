import Collatz.Wave9.SimonsDeWegerAndCoupling
import Collatz.Theory.HigherOrderPadeAndMeasures
import Collatz.Wave11.ArchimedeanSignAndPadicBaker

/-!
# Wave 12A: 69 maximal circuits, T11 wiring and multi-circuit carry gaps

* `sixty_eight_circuit_exclusion` and `sixty_nine_circuit_exclusion`: every nonempty
  positive closed path with at most 68, then 69, maximal circuits starts at one. The raw
  input is Wave 9A's `raw_floor_4563410944`. The new input is seven kernel-checked
  pair-ceiling rows from 6,143,000 to 222,974,937 bits (113 modular rows).
* `t11_pair_height`, `t11_triple_height`, `open_overlap_rise_budget11`,
  `t11_rotation_ceilings`: T11's separation `t ≤ 2^335 M^8` as a two-circuit window,
  per-circuit base 1.54812, and the resulting odd-step caps through 600 circuits.
* `hundred_twelve_of_valley_floor_71`: 112 circuits under a `2^71` valley floor.
* `multi_circuit_carry_gap`, `two_circuit_carry_gap_identity`,
  `neg_two_circuit_carry_gap_identity`, `two_circuit_sign_breaking`: the carry gap
  `2^(S-K) - ⌊(3/2)^K⌋` and the fractional part of `(3/2)^K` for any circuit count,
  with the two-circuit `3n-1` cycle through 17 as the signed comparison.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave12A

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave6.HighCircuitExclusions Collatz.Wave7.FiftyPlusCircuits
open Collatz.Wave8A Collatz.Wave9A

section PairRows

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₁₂" => (p5% OpenBudget)

/-- An eightfold split keeps every primitive exponent below the kernel limit. -/
def bigPow (b n : ℕ) : ℕ := (b^(n/8))^8 * b^(n%8)

theorem bigPow_eq (b n : ℕ) : bigPow b n = b^n := by
  unfold bigPow
  rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]

private def maskWalk (word needle full : ℕ) : ℕ → ℕ
  | 0 => full
  | j+1 => maskWalk word needle full j &&&
      ((word >>> j) ^^^ (if needle.testBit j then 0 else full))

private theorem maskWalk_eq (w n l j : ℕ) :
    maskWalk w n (2^l-1) j = (p5% windowMask) w n l j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change maskWalk w n (2^l-1) j &&& _ = (p5% windowMask) w n l j &&& _
    rw [ih]

/-- One modular row: the inverse equation, the margin and the absence of a short
dyadic window. The guard `g` is free, so the window can be longer than Wave 5's. -/
private def fastCell (B M k u g : ℕ) : Bool :=
  decide (B+2*k < M) ||
    (decide (u < bigPow 2 (M-k) ∧ bigPow 3 k*u % bigPow 2 (M-k) = 1 % bigPow 2 (M-k)) &&
     (decide (B-k+g ≤ M-k ∧ bigPow 2 (B-k) ≤ u % bigPow 2 (B-k+g)) &&
      decide (maskWalk (u*bigPow 2 (M-k-(B-k+g))) (u/bigPow 2 (B-k+g)) (bigPow 2 (M-k)-1)
        (M-k-(B-k+g)) = 0)))

private theorem cell_ok {B M k u g : ℕ} (ok : fastCell B M k u g = true) :
    (p5% cellCheck) B M k u := by
  simp only [fastCell, bigPow_eq, maskWalk_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  change (decide (B+2*k<M) || (decide (u<2^(M-k) ∧ 3^k*u%2^(M-k)=1%2^(M-k)) &&
    ((((((p5% fastRow) B k (M-k) u (M-B-(B.log2+4))) || _) || _) || _) || _ ||
      (p5% exactRow) B k (M-k) u))) = true
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases ok with triv | ⟨unit, margin, window⟩
  · exact Or.inl triv
  · refine Or.inr ⟨unit, Or.inr ?_⟩
    apply (p5% exactRow_of_fast) (g:=g) unit.1
    change (decide (B-k+g ≤ M-k ∧ 2^(B-k) ≤ u%2^(B-k+g)) &&
      decide ((p5% windowMask) (u*2^(M-k-(B-k+g))) (u/2^(B-k+g)) (M-k) (M-k-(B-k+g)) = 0)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨margin, window⟩

/-- A group of `t+1` consecutive first rises shares one modular row. Moving `j`
rises into the cofactor multiplies the start by `(3/2)^j`, and adds `j` to the sum. -/
private theorem groupSound {B B' M' M k t u : ℕ} (hk : 0 < k)
    (grow : 3^t*2^B ≤ 2^t*2^B') (slack : B' < M') (hM : M'+t ≤ M)
    (ok : (p5% cellCheck) B' M' k u) {c f : Circuit} {x y z : ℕ}
    (a : c.Fits x y) (b : f.Fits y z) (low : x < 2^B)
    (lo : k ≤ c.rise) (hi : c.rise ≤ k+t) : c.rise+f.rise ≤ M-1 := by
  obtain ⟨d,_,hf,eq,ey,odd⟩ := a
  obtain ⟨j,split⟩ := Nat.exists_eq_add_of_le lo
  have jt : j ≤ t := by omega
  let d' := 3^j*d
  let x' := 2^k*d'-1
  let c' : Circuit := ⟨k,c.fall⟩
  have ex : x'+1=2^k*d' := by
    have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
    have hp : 0 < 2^k*d' := by dsimp [d']; positivity
    dsimp [x']; omega
  have reduced : c'.Fits x' y := by
    refine ⟨d',hk,hf,ex,?_,odd⟩
    change 2^c.fall*y+1=3^k*(3^j*d)
    rw [ey,split,pow_add]; ring
  have growj : 3^j*2^B ≤ 2^j*2^B' := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le jt
    have h : 2^r*(3^j*2^B) ≤ 2^r*(2^j*2^B') := calc
      2^r*(3^j*2^B) ≤ 3^r*(3^j*2^B) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)
      _ = 3^(j+r)*2^B := by rw [pow_add]; ring
      _ ≤ 2^(j+r)*2^B' := grow
      _ = _ := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have low' : x' < 2^B' := by
    change x'+1 ≤ _
    rw [ex]
    have h : 2^j*(2^k*d') ≤ 2^j*2^B' := calc
      2^j*(2^k*d') = 3^j*(x+1) := by rw [eq,split,pow_add]; ring
      _ ≤ 3^j*2^B := Nat.mul_le_mul_left _ low
      _ ≤ _ := growj
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have endBound := (p5% cell_sound) reduced b low' slack ⟨_,ok⟩
  change k+f.rise ≤ M'-1 at endBound
  omega

private theorem rowSound {B B' M' M s t n e : ℕ} (hs : s = t+1) (hB : B' = B+e)
    (grow : bigPow 3 t ≤ bigPow 2 (t+e)) (slack : B' < M') (hM : M'+t ≤ M) (cover : B ≤ s*n)
    (cells : ∀ i < n, ∃ u, (p5% cellCheck) B' M' (s*i+1) u) : (p5% PairCeiling) B M := by
  intro c f x y z a b low
  have rise := a.choose_spec.1
  have kB : c.rise ≤ B := by
    obtain ⟨d,_,_,eq,_,_⟩ := a
    have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
    have pow : 2^c.rise ≤ x+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pow.trans low)
  have sp : 0 < s := by omega
  have dm := Nat.div_add_mod (c.rise-1) s
  have ml := Nat.mod_lt (c.rise-1) sp
  have il : (c.rise-1)/s < n := by
    apply Nat.div_lt_of_lt_mul
    omega
  obtain ⟨u,ok⟩ := cells _ il
  rw [bigPow_eq,bigPow_eq] at grow
  have g2 : 3^t*2^B ≤ 2^t*2^B' := by
    rw [hB]
    calc 3^t*2^B ≤ 2^(t+e)*2^B := Nat.mul_le_mul_right _ grow
      _ = _ := by rw [pow_add,pow_add]; ring
  exact groupSound (by omega) g2 slack hM ok a b low (by omega) (by omega)

local elab "unit% " kk:num hh:num : term => do
  let k := kk.getNat
  let h := hh.getNat
  let a := (3:Nat)^k
  let mut bits := 1
  let mut x := 1
  for _ in List.range (h.log2+1) do
    bits := min h (2*bits)
    let modulus := (1:Nat) <<< bits
    let mask := modulus-1
    let residue := ((a &&& mask)*x) &&& mask
    x := (x*(2+modulus-residue)) &&& mask
  return Lean.mkNatLit x

/-! ### Row 7: `6143000` bits, stride `200000` -/
private theorem c7_0 : fastCell 6259992 6260052 (200000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u7_1 : ℕ := unit% 200001 6060051
private theorem c7_1 : fastCell 6259992 6260052 (200000*1+1) u7_1 20 = true := by decide +kernel
private noncomputable def u7_2 : ℕ := unit% 400001 5860051
private theorem c7_2 : fastCell 6259992 6260052 (200000*2+1) u7_2 20 = true := by decide +kernel
private noncomputable def u7_3 : ℕ := unit% 600001 5660051
private theorem c7_3 : fastCell 6259992 6260052 (200000*3+1) u7_3 20 = true := by decide +kernel
private noncomputable def u7_4 : ℕ := unit% 800001 5460051
private theorem c7_4 : fastCell 6259992 6260052 (200000*4+1) u7_4 20 = true := by decide +kernel
private noncomputable def u7_5 : ℕ := unit% 1000001 5260051
private theorem c7_5 : fastCell 6259992 6260052 (200000*5+1) u7_5 20 = true := by decide +kernel
private noncomputable def u7_6 : ℕ := unit% 1200001 5060051
private theorem c7_6 : fastCell 6259992 6260052 (200000*6+1) u7_6 20 = true := by decide +kernel
private noncomputable def u7_7 : ℕ := unit% 1400001 4860051
private theorem c7_7 : fastCell 6259992 6260052 (200000*7+1) u7_7 20 = true := by decide +kernel
private noncomputable def u7_8 : ℕ := unit% 1600001 4660051
private theorem c7_8 : fastCell 6259992 6260052 (200000*8+1) u7_8 20 = true := by decide +kernel
private noncomputable def u7_9 : ℕ := unit% 1800001 4460051
private theorem c7_9 : fastCell 6259992 6260052 (200000*9+1) u7_9 20 = true := by decide +kernel
private noncomputable def u7_10 : ℕ := unit% 2000001 4260051
private theorem c7_10 : fastCell 6259992 6260052 (200000*10+1) u7_10 20 = true := by decide +kernel
private noncomputable def u7_11 : ℕ := unit% 2200001 4060051
private theorem c7_11 : fastCell 6259992 6260052 (200000*11+1) u7_11 20 = true := by decide +kernel
private noncomputable def u7_12 : ℕ := unit% 2400001 3860051
private theorem c7_12 : fastCell 6259992 6260052 (200000*12+1) u7_12 20 = true := by decide +kernel
private noncomputable def u7_13 : ℕ := unit% 2600001 3660051
private theorem c7_13 : fastCell 6259992 6260052 (200000*13+1) u7_13 20 = true := by decide +kernel
private noncomputable def u7_14 : ℕ := unit% 2800001 3460051
private theorem c7_14 : fastCell 6259992 6260052 (200000*14+1) u7_14 20 = true := by decide +kernel
private noncomputable def u7_15 : ℕ := unit% 3000001 3260051
private theorem c7_15 : fastCell 6259992 6260052 (200000*15+1) u7_15 20 = true := by decide +kernel
private noncomputable def u7_16 : ℕ := unit% 3200001 3060051
private theorem c7_16 : fastCell 6259992 6260052 (200000*16+1) u7_16 20 = true := by decide +kernel
private noncomputable def u7_17 : ℕ := unit% 3400001 2860051
private theorem c7_17 : fastCell 6259992 6260052 (200000*17+1) u7_17 20 = true := by decide +kernel
private noncomputable def u7_18 : ℕ := unit% 3600001 2660051
private theorem c7_18 : fastCell 6259992 6260052 (200000*18+1) u7_18 20 = true := by decide +kernel
private noncomputable def u7_19 : ℕ := unit% 3800001 2460051
private theorem c7_19 : fastCell 6259992 6260052 (200000*19+1) u7_19 20 = true := by decide +kernel
private noncomputable def u7_20 : ℕ := unit% 4000001 2260051
private theorem c7_20 : fastCell 6259992 6260052 (200000*20+1) u7_20 20 = true := by decide +kernel
private noncomputable def u7_21 : ℕ := unit% 4200001 2060051
private theorem c7_21 : fastCell 6259992 6260052 (200000*21+1) u7_21 20 = true := by decide +kernel
private noncomputable def u7_22 : ℕ := unit% 4400001 1860051
private theorem c7_22 : fastCell 6259992 6260052 (200000*22+1) u7_22 20 = true := by decide +kernel
private noncomputable def u7_23 : ℕ := unit% 4600001 1660051
private theorem c7_23 : fastCell 6259992 6260052 (200000*23+1) u7_23 20 = true := by decide +kernel
private noncomputable def u7_24 : ℕ := unit% 4800001 1460051
private theorem c7_24 : fastCell 6259992 6260052 (200000*24+1) u7_24 20 = true := by decide +kernel
private noncomputable def u7_25 : ℕ := unit% 5000001 1260051
private theorem c7_25 : fastCell 6259992 6260052 (200000*25+1) u7_25 20 = true := by decide +kernel
private noncomputable def u7_26 : ℕ := unit% 5200001 1060051
private theorem c7_26 : fastCell 6259992 6260052 (200000*26+1) u7_26 20 = true := by decide +kernel
private noncomputable def u7_27 : ℕ := unit% 5400001 860051
private theorem c7_27 : fastCell 6259992 6260052 (200000*27+1) u7_27 20 = true := by decide +kernel
private noncomputable def u7_28 : ℕ := unit% 5600001 660051
private theorem c7_28 : fastCell 6259992 6260052 (200000*28+1) u7_28 20 = true := by decide +kernel
private noncomputable def u7_29 : ℕ := unit% 5800001 460051
private theorem c7_29 : fastCell 6259992 6260052 (200000*29+1) u7_29 20 = true := by decide +kernel
private noncomputable def u7_30 : ℕ := unit% 6000001 260051
private theorem c7_30 : fastCell 6259992 6260052 (200000*30+1) u7_30 20 = true := by decide +kernel
private theorem row7 : (p5% PairCeiling) 6143000 6460051 :=
  rowSound (s:=200000) (t:=199999) (n:=31) (e:=116992) (B':=6259992) (M':=6260052) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c7_0⟩, ⟨_, cell_ok c7_1⟩, ⟨_, cell_ok c7_2⟩, ⟨_, cell_ok c7_3⟩, ⟨_, cell_ok c7_4⟩, ⟨_, cell_ok c7_5⟩, ⟨_, cell_ok c7_6⟩, ⟨_, cell_ok c7_7⟩, ⟨_, cell_ok c7_8⟩, ⟨_, cell_ok c7_9⟩, ⟨_, cell_ok c7_10⟩, ⟨_, cell_ok c7_11⟩, ⟨_, cell_ok c7_12⟩, ⟨_, cell_ok c7_13⟩, ⟨_, cell_ok c7_14⟩, ⟨_, cell_ok c7_15⟩, ⟨_, cell_ok c7_16⟩, ⟨_, cell_ok c7_17⟩, ⟨_, cell_ok c7_18⟩, ⟨_, cell_ok c7_19⟩, ⟨_, cell_ok c7_20⟩, ⟨_, cell_ok c7_21⟩, ⟨_, cell_ok c7_22⟩, ⟨_, cell_ok c7_23⟩, ⟨_, cell_ok c7_24⟩, ⟨_, cell_ok c7_25⟩, ⟨_, cell_ok c7_26⟩, ⟨_, cell_ok c7_27⟩, ⟨_, cell_ok c7_28⟩, ⟨_, cell_ok c7_29⟩, ⟨_, cell_ok c7_30⟩])
private theorem step7 {m A : ℕ} (tail : Open₁₂ 9922130 m A) : Open₁₂ 6143000 (m+2) (6460050+A) :=
  (p5% prefixPair) row7 ((p8% transferBits) (r:=80) (H:=9922130) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 8: `9922130` bits, stride `380000` -/
private theorem c8_0 : fastCell 10144416 10144476 (380000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u8_1 : ℕ := unit% 380001 9764475
private theorem c8_1 : fastCell 10144416 10144476 (380000*1+1) u8_1 20 = true := by decide +kernel
private noncomputable def u8_2 : ℕ := unit% 760001 9384475
private theorem c8_2 : fastCell 10144416 10144476 (380000*2+1) u8_2 20 = true := by decide +kernel
private noncomputable def u8_3 : ℕ := unit% 1140001 9004475
private theorem c8_3 : fastCell 10144416 10144476 (380000*3+1) u8_3 20 = true := by decide +kernel
private noncomputable def u8_4 : ℕ := unit% 1520001 8624475
private theorem c8_4 : fastCell 10144416 10144476 (380000*4+1) u8_4 20 = true := by decide +kernel
private noncomputable def u8_5 : ℕ := unit% 1900001 8244475
private theorem c8_5 : fastCell 10144416 10144476 (380000*5+1) u8_5 20 = true := by decide +kernel
private noncomputable def u8_6 : ℕ := unit% 2280001 7864475
private theorem c8_6 : fastCell 10144416 10144476 (380000*6+1) u8_6 20 = true := by decide +kernel
private noncomputable def u8_7 : ℕ := unit% 2660001 7484475
private theorem c8_7 : fastCell 10144416 10144476 (380000*7+1) u8_7 20 = true := by decide +kernel
private noncomputable def u8_8 : ℕ := unit% 3040001 7104475
private theorem c8_8 : fastCell 10144416 10144476 (380000*8+1) u8_8 20 = true := by decide +kernel
private noncomputable def u8_9 : ℕ := unit% 3420001 6724475
private theorem c8_9 : fastCell 10144416 10144476 (380000*9+1) u8_9 20 = true := by decide +kernel
private noncomputable def u8_10 : ℕ := unit% 3800001 6344475
private theorem c8_10 : fastCell 10144416 10144476 (380000*10+1) u8_10 20 = true := by decide +kernel
private noncomputable def u8_11 : ℕ := unit% 4180001 5964475
private theorem c8_11 : fastCell 10144416 10144476 (380000*11+1) u8_11 20 = true := by decide +kernel
private noncomputable def u8_12 : ℕ := unit% 4560001 5584475
private theorem c8_12 : fastCell 10144416 10144476 (380000*12+1) u8_12 20 = true := by decide +kernel
private noncomputable def u8_13 : ℕ := unit% 4940001 5204475
private theorem c8_13 : fastCell 10144416 10144476 (380000*13+1) u8_13 20 = true := by decide +kernel
private noncomputable def u8_14 : ℕ := unit% 5320001 4824475
private theorem c8_14 : fastCell 10144416 10144476 (380000*14+1) u8_14 20 = true := by decide +kernel
private noncomputable def u8_15 : ℕ := unit% 5700001 4444475
private theorem c8_15 : fastCell 10144416 10144476 (380000*15+1) u8_15 20 = true := by decide +kernel
private noncomputable def u8_16 : ℕ := unit% 6080001 4064475
private theorem c8_16 : fastCell 10144416 10144476 (380000*16+1) u8_16 20 = true := by decide +kernel
private noncomputable def u8_17 : ℕ := unit% 6460001 3684475
private theorem c8_17 : fastCell 10144416 10144476 (380000*17+1) u8_17 20 = true := by decide +kernel
private noncomputable def u8_18 : ℕ := unit% 6840001 3304475
private theorem c8_18 : fastCell 10144416 10144476 (380000*18+1) u8_18 20 = true := by decide +kernel
private noncomputable def u8_19 : ℕ := unit% 7220001 2924475
private theorem c8_19 : fastCell 10144416 10144476 (380000*19+1) u8_19 20 = true := by decide +kernel
private noncomputable def u8_20 : ℕ := unit% 7600001 2544475
private theorem c8_20 : fastCell 10144416 10144476 (380000*20+1) u8_20 20 = true := by decide +kernel
private noncomputable def u8_21 : ℕ := unit% 7980001 2164475
private theorem c8_21 : fastCell 10144416 10144476 (380000*21+1) u8_21 20 = true := by decide +kernel
private noncomputable def u8_22 : ℕ := unit% 8360001 1784475
private theorem c8_22 : fastCell 10144416 10144476 (380000*22+1) u8_22 20 = true := by decide +kernel
private noncomputable def u8_23 : ℕ := unit% 8740001 1404475
private theorem c8_23 : fastCell 10144416 10144476 (380000*23+1) u8_23 20 = true := by decide +kernel
private noncomputable def u8_24 : ℕ := unit% 9120001 1024475
private theorem c8_24 : fastCell 10144416 10144476 (380000*24+1) u8_24 20 = true := by decide +kernel
private noncomputable def u8_25 : ℕ := unit% 9500001 644475
private theorem c8_25 : fastCell 10144416 10144476 (380000*25+1) u8_25 20 = true := by decide +kernel
private noncomputable def u8_26 : ℕ := unit% 9880001 264475
private theorem c8_26 : fastCell 10144416 10144476 (380000*26+1) u8_26 20 = true := by decide +kernel
private theorem row8 : (p5% PairCeiling) 9922130 10524475 :=
  rowSound (s:=380000) (t:=379999) (n:=27) (e:=222286) (B':=10144416) (M':=10144476) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c8_0⟩, ⟨_, cell_ok c8_1⟩, ⟨_, cell_ok c8_2⟩, ⟨_, cell_ok c8_3⟩, ⟨_, cell_ok c8_4⟩, ⟨_, cell_ok c8_5⟩, ⟨_, cell_ok c8_6⟩, ⟨_, cell_ok c8_7⟩, ⟨_, cell_ok c8_8⟩, ⟨_, cell_ok c8_9⟩, ⟨_, cell_ok c8_10⟩, ⟨_, cell_ok c8_11⟩, ⟨_, cell_ok c8_12⟩, ⟨_, cell_ok c8_13⟩, ⟨_, cell_ok c8_14⟩, ⟨_, cell_ok c8_15⟩, ⟨_, cell_ok c8_16⟩, ⟨_, cell_ok c8_17⟩, ⟨_, cell_ok c8_18⟩, ⟨_, cell_ok c8_19⟩, ⟨_, cell_ok c8_20⟩, ⟨_, cell_ok c8_21⟩, ⟨_, cell_ok c8_22⟩, ⟨_, cell_ok c8_23⟩, ⟨_, cell_ok c8_24⟩, ⟨_, cell_ok c8_25⟩, ⟨_, cell_ok c8_26⟩])
private theorem step8 {m A : ℕ} (tail : Open₁₂ 16078948 m A) : Open₁₂ 9922130 (m+2) (10524474+A) :=
  (p5% prefixPair) row8 ((p8% transferBits) (r:=752) (H:=16078948) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 9: `16078948` bits, stride `870000` -/
private theorem c9_0 : fastCell 16587865 16587925 (870000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u9_1 : ℕ := unit% 870001 15717924
private theorem c9_1 : fastCell 16587865 16587925 (870000*1+1) u9_1 20 = true := by decide +kernel
private noncomputable def u9_2 : ℕ := unit% 1740001 14847924
private theorem c9_2 : fastCell 16587865 16587925 (870000*2+1) u9_2 20 = true := by decide +kernel
private noncomputable def u9_3 : ℕ := unit% 2610001 13977924
private theorem c9_3 : fastCell 16587865 16587925 (870000*3+1) u9_3 20 = true := by decide +kernel
private noncomputable def u9_4 : ℕ := unit% 3480001 13107924
private theorem c9_4 : fastCell 16587865 16587925 (870000*4+1) u9_4 20 = true := by decide +kernel
private noncomputable def u9_5 : ℕ := unit% 4350001 12237924
private theorem c9_5 : fastCell 16587865 16587925 (870000*5+1) u9_5 20 = true := by decide +kernel
private noncomputable def u9_6 : ℕ := unit% 5220001 11367924
private theorem c9_6 : fastCell 16587865 16587925 (870000*6+1) u9_6 20 = true := by decide +kernel
private noncomputable def u9_7 : ℕ := unit% 6090001 10497924
private theorem c9_7 : fastCell 16587865 16587925 (870000*7+1) u9_7 20 = true := by decide +kernel
private noncomputable def u9_8 : ℕ := unit% 6960001 9627924
private theorem c9_8 : fastCell 16587865 16587925 (870000*8+1) u9_8 20 = true := by decide +kernel
private noncomputable def u9_9 : ℕ := unit% 7830001 8757924
private theorem c9_9 : fastCell 16587865 16587925 (870000*9+1) u9_9 20 = true := by decide +kernel
private noncomputable def u9_10 : ℕ := unit% 8700001 7887924
private theorem c9_10 : fastCell 16587865 16587925 (870000*10+1) u9_10 20 = true := by decide +kernel
private noncomputable def u9_11 : ℕ := unit% 9570001 7017924
private theorem c9_11 : fastCell 16587865 16587925 (870000*11+1) u9_11 20 = true := by decide +kernel
private noncomputable def u9_12 : ℕ := unit% 10440001 6147924
private theorem c9_12 : fastCell 16587865 16587925 (870000*12+1) u9_12 20 = true := by decide +kernel
private noncomputable def u9_13 : ℕ := unit% 11310001 5277924
private theorem c9_13 : fastCell 16587865 16587925 (870000*13+1) u9_13 20 = true := by decide +kernel
private noncomputable def u9_14 : ℕ := unit% 12180001 4407924
private theorem c9_14 : fastCell 16587865 16587925 (870000*14+1) u9_14 20 = true := by decide +kernel
private noncomputable def u9_15 : ℕ := unit% 13050001 3537924
private theorem c9_15 : fastCell 16587865 16587925 (870000*15+1) u9_15 20 = true := by decide +kernel
private noncomputable def u9_16 : ℕ := unit% 13920001 2667924
private theorem c9_16 : fastCell 16587865 16587925 (870000*16+1) u9_16 20 = true := by decide +kernel
private noncomputable def u9_17 : ℕ := unit% 14790001 1797924
private theorem c9_17 : fastCell 16587865 16587925 (870000*17+1) u9_17 20 = true := by decide +kernel
private noncomputable def u9_18 : ℕ := unit% 15660001 927924
private theorem c9_18 : fastCell 16587865 16587925 (870000*18+1) u9_18 20 = true := by decide +kernel
private theorem row9 : (p5% PairCeiling) 16078948 17457924 :=
  rowSound (s:=870000) (t:=869999) (n:=19) (e:=508917) (B':=16587865) (M':=16587925) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c9_0⟩, ⟨_, cell_ok c9_1⟩, ⟨_, cell_ok c9_2⟩, ⟨_, cell_ok c9_3⟩, ⟨_, cell_ok c9_4⟩, ⟨_, cell_ok c9_5⟩, ⟨_, cell_ok c9_6⟩, ⟨_, cell_ok c9_7⟩, ⟨_, cell_ok c9_8⟩, ⟨_, cell_ok c9_9⟩, ⟨_, cell_ok c9_10⟩, ⟨_, cell_ok c9_11⟩, ⟨_, cell_ok c9_12⟩, ⟨_, cell_ok c9_13⟩, ⟨_, cell_ok c9_14⟩, ⟨_, cell_ok c9_15⟩, ⟨_, cell_ok c9_16⟩, ⟨_, cell_ok c9_17⟩, ⟨_, cell_ok c9_18⟩])
private theorem step9 {m A : ℕ} (tail : Open₁₂ 26291833 m A) : Open₁₂ 16078948 (m+2) (17457923+A) :=
  (p5% prefixPair) row9 ((p8% transferBits) (r:=1463) (H:=26291833) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 10: `26291833` bits, stride `1900000` -/
private theorem c10_0 : fastCell 27403262 27403322 (1900000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u10_1 : ℕ := unit% 1900001 25503321
private theorem c10_1 : fastCell 27403262 27403322 (1900000*1+1) u10_1 20 = true := by decide +kernel
private noncomputable def u10_2 : ℕ := unit% 3800001 23603321
private theorem c10_2 : fastCell 27403262 27403322 (1900000*2+1) u10_2 20 = true := by decide +kernel
private noncomputable def u10_3 : ℕ := unit% 5700001 21703321
private theorem c10_3 : fastCell 27403262 27403322 (1900000*3+1) u10_3 20 = true := by decide +kernel
private noncomputable def u10_4 : ℕ := unit% 7600001 19803321
private theorem c10_4 : fastCell 27403262 27403322 (1900000*4+1) u10_4 20 = true := by decide +kernel
private noncomputable def u10_5 : ℕ := unit% 9500001 17903321
private theorem c10_5 : fastCell 27403262 27403322 (1900000*5+1) u10_5 20 = true := by decide +kernel
private noncomputable def u10_6 : ℕ := unit% 11400001 16003321
private theorem c10_6 : fastCell 27403262 27403322 (1900000*6+1) u10_6 20 = true := by decide +kernel
private noncomputable def u10_7 : ℕ := unit% 13300001 14103321
private theorem c10_7 : fastCell 27403262 27403322 (1900000*7+1) u10_7 20 = true := by decide +kernel
private noncomputable def u10_8 : ℕ := unit% 15200001 12203321
private theorem c10_8 : fastCell 27403262 27403322 (1900000*8+1) u10_8 20 = true := by decide +kernel
private noncomputable def u10_9 : ℕ := unit% 17100001 10303321
private theorem c10_9 : fastCell 27403262 27403322 (1900000*9+1) u10_9 20 = true := by decide +kernel
private noncomputable def u10_10 : ℕ := unit% 19000001 8403321
private theorem c10_10 : fastCell 27403262 27403322 (1900000*10+1) u10_10 20 = true := by decide +kernel
private noncomputable def u10_11 : ℕ := unit% 20900001 6503321
private theorem c10_11 : fastCell 27403262 27403322 (1900000*11+1) u10_11 20 = true := by decide +kernel
private noncomputable def u10_12 : ℕ := unit% 22800001 4603321
private theorem c10_12 : fastCell 27403262 27403322 (1900000*12+1) u10_12 20 = true := by decide +kernel
private noncomputable def u10_13 : ℕ := unit% 24700001 2703321
private theorem c10_13 : fastCell 27403262 27403322 (1900000*13+1) u10_13 20 = true := by decide +kernel
private theorem row10 : (p5% PairCeiling) 26291833 29303321 :=
  rowSound (s:=1900000) (t:=1899999) (n:=14) (e:=1111429) (B':=27403262) (M':=27403322) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c10_0⟩, ⟨_, cell_ok c10_1⟩, ⟨_, cell_ok c10_2⟩, ⟨_, cell_ok c10_3⟩, ⟨_, cell_ok c10_4⟩, ⟨_, cell_ok c10_5⟩, ⟨_, cell_ok c10_6⟩, ⟨_, cell_ok c10_7⟩, ⟨_, cell_ok c10_8⟩, ⟨_, cell_ok c10_9⟩, ⟨_, cell_ok c10_10⟩, ⟨_, cell_ok c10_11⟩, ⟨_, cell_ok c10_12⟩, ⟨_, cell_ok c10_13⟩])
private theorem step10 {m A : ℕ} (tail : Open₁₂ 43434276 m A) : Open₁₂ 26291833 (m+2) (29303320+A) :=
  (p5% prefixPair) row10 ((p8% transferBits) (r:=508) (H:=43434276) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 11: `43434276` bits, stride `4900000` -/
private theorem c11_0 : fastCell 46300592 46300652 (4900000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u11_1 : ℕ := unit% 4900001 41400651
private theorem c11_1 : fastCell 46300592 46300652 (4900000*1+1) u11_1 20 = true := by decide +kernel
private noncomputable def u11_2 : ℕ := unit% 9800001 36500651
private theorem c11_2 : fastCell 46300592 46300652 (4900000*2+1) u11_2 20 = true := by decide +kernel
private noncomputable def u11_3 : ℕ := unit% 14700001 31600651
private theorem c11_3 : fastCell 46300592 46300652 (4900000*3+1) u11_3 20 = true := by decide +kernel
private noncomputable def u11_4 : ℕ := unit% 19600001 26700651
private theorem c11_4 : fastCell 46300592 46300652 (4900000*4+1) u11_4 20 = true := by decide +kernel
private noncomputable def u11_5 : ℕ := unit% 24500001 21800651
private theorem c11_5 : fastCell 46300592 46300652 (4900000*5+1) u11_5 20 = true := by decide +kernel
private noncomputable def u11_6 : ℕ := unit% 29400001 16900651
private theorem c11_6 : fastCell 46300592 46300652 (4900000*6+1) u11_6 20 = true := by decide +kernel
private noncomputable def u11_7 : ℕ := unit% 34300001 12000651
private theorem c11_7 : fastCell 46300592 46300652 (4900000*7+1) u11_7 20 = true := by decide +kernel
private noncomputable def u11_8 : ℕ := unit% 39200001 7100651
private theorem c11_8 : fastCell 46300592 46300652 (4900000*8+1) u11_8 20 = true := by decide +kernel
private theorem row11 : (p5% PairCeiling) 43434276 51200651 :=
  rowSound (s:=4900000) (t:=4899999) (n:=9) (e:=2866316) (B':=46300592) (M':=46300652) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c11_0⟩, ⟨_, cell_ok c11_1⟩, ⟨_, cell_ok c11_2⟩, ⟨_, cell_ok c11_3⟩, ⟨_, cell_ok c11_4⟩, ⟨_, cell_ok c11_5⟩, ⟨_, cell_ok c11_6⟩, ⟨_, cell_ok c11_7⟩, ⟨_, cell_ok c11_8⟩])
private theorem step11 {m A : ℕ} (tail : Open₁₂ 73386657 m A) : Open₁₂ 43434276 (m+2) (51200650+A) :=
  (p5% prefixPair) row11 ((p8% transferBits) (r:=1031) (H:=73386657) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 12: `73386657` bits, stride `10500000` -/
private theorem c12_0 : fastCell 79528763 79528823 (10500000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u12_1 : ℕ := unit% 10500001 69028822
private theorem c12_1 : fastCell 79528763 79528823 (10500000*1+1) u12_1 20 = true := by decide +kernel
private noncomputable def u12_2 : ℕ := unit% 21000001 58528822
private theorem c12_2 : fastCell 79528763 79528823 (10500000*2+1) u12_2 20 = true := by decide +kernel
private noncomputable def u12_3 : ℕ := unit% 31500001 48028822
private theorem c12_3 : fastCell 79528763 79528823 (10500000*3+1) u12_3 20 = true := by decide +kernel
private noncomputable def u12_4 : ℕ := unit% 42000001 37528822
private theorem c12_4 : fastCell 79528763 79528823 (10500000*4+1) u12_4 20 = true := by decide +kernel
private noncomputable def u12_5 : ℕ := unit% 52500001 27028822
private theorem c12_5 : fastCell 79528763 79528823 (10500000*5+1) u12_5 20 = true := by decide +kernel
private noncomputable def u12_6 : ℕ := unit% 63000001 16528822
private theorem c12_6 : fastCell 79528763 79528823 (10500000*6+1) u12_6 20 = true := by decide +kernel
private theorem row12 : (p5% PairCeiling) 73386657 90028822 :=
  rowSound (s:=10500000) (t:=10499999) (n:=7) (e:=6142106) (B':=79528763) (M':=79528823) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c12_0⟩, ⟨_, cell_ok c12_1⟩, ⟨_, cell_ok c12_2⟩, ⟨_, cell_ok c12_3⟩, ⟨_, cell_ok c12_4⟩, ⟨_, cell_ok c12_5⟩, ⟨_, cell_ok c12_6⟩])
private theorem step12 {m A : ℕ} (tail : Open₁₂ 126053518 m A) : Open₁₂ 73386657 (m+2) (90028821+A) :=
  (p5% prefixPair) row12 ((p8% transferBits) (r:=1302) (H:=126053518) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 13: `126053518` bits, stride `25000000` -/
private theorem c13_0 : fastCell 140677580 140677640 (25000000*0+1) 0 20 = true := by decide +kernel
private noncomputable def u13_1 : ℕ := unit% 25000001 115677639
private theorem c13_1 : fastCell 140677580 140677640 (25000000*1+1) u13_1 20 = true := by decide +kernel
private noncomputable def u13_2 : ℕ := unit% 50000001 90677639
private theorem c13_2 : fastCell 140677580 140677640 (25000000*2+1) u13_2 20 = true := by decide +kernel
private noncomputable def u13_3 : ℕ := unit% 75000001 65677639
private theorem c13_3 : fastCell 140677580 140677640 (25000000*3+1) u13_3 20 = true := by decide +kernel
private noncomputable def u13_4 : ℕ := unit% 100000001 40677639
private theorem c13_4 : fastCell 140677580 140677640 (25000000*4+1) u13_4 20 = true := by decide +kernel
private noncomputable def u13_5 : ℕ := unit% 125000001 15677639
private theorem c13_5 : fastCell 140677580 140677640 (25000000*5+1) u13_5 20 = true := by decide +kernel
private theorem row13 : (p5% PairCeiling) 126053518 165677639 :=
  rowSound (s:=25000000) (t:=24999999) (n:=6) (e:=14624062) (B':=140677580) (M':=140677640) rfl rfl (by decide +kernel) (by decide) (by decide) (by decide) (by
    intro i hi; interval_cases i
    exacts [⟨_, cell_ok c13_0⟩, ⟨_, cell_ok c13_1⟩, ⟨_, cell_ok c13_2⟩, ⟨_, cell_ok c13_3⟩, ⟨_, cell_ok c13_4⟩, ⟨_, cell_ok c13_5⟩])
private theorem step13 {m A : ℕ} (tail : Open₁₂ 222974937 m A) : Open₁₂ 126053518 (m+2) (165677638+A) :=
  (p5% prefixPair) row13 ((p8% transferBits) (r:=1012) (H:=222974937) (by decide +kernel) (by decide)) (by omega) tail

end PairRows

/-! ## Sixty-eight maximal circuits -/

section SixtyEight

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))
local elab "p9% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave9.SimonsDeWegerAndCoupling
      (`Collatz.Wave9A ++ n.getId.eraseMacroScopes))

local notation "Open₁₂" => (p5% OpenBudget)
local notation "High₁₂" => (p5% highCount)
local notation "Linear₁₂" => (p8% LinearArc)

private theorem chain8 {m A : ℕ} (tail : Open₁₂ 43434276 m A) :
    Open₁₂ 6143000 (m+8) (63745767+A) := by
  intro x y cs p cap len
  have h := step7 (step8 (step9 (step10 tail))) p cap (by omega)
  omega

private theorem chain12 {m A : ℕ} (tail : Open₁₂ 126053518 m A) :
    Open₁₂ 6143000 (m+12) (204975238+A) := by
  intro x y cs p cap len
  have h := chain8 (step11 (step12 tail)) p cap (by omega)
  omega

private theorem chain14 {m A : ℕ} (tail : Open₁₂ 222974937 m A) :
    Open₁₂ 6143000 (m+14) (370652876+A) := by
  intro x y cs p cap len
  have h := chain12 (step13 tail) p cap (by omega)
  omega

private theorem openNil (B : ℕ) : Open₁₂ B 0 0 := by
  intro x y cs p _ len
  obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
  simp [circuitOdds]

private theorem openOne (B : ℕ) : Open₁₂ B 1 B := by
  intro x y cs p cap len
  have h := (p5% tail_budget) B 1 1 (by intro j bound; interval_cases j <;> decide) p cap len
  omega

/-- Forty-six inherited circuits from 84 bits reach the first new row. -/
private theorem from84to6143000 {m A : ℕ} (tail : Open₁₂ 6143000 m A) :
    Open₁₂ 84 (m+46) (10492284+A) := by
  intro x y cs p cap len
  have h := (p7% fivePairs) ((p7% prefix3738000) tail) p cap (by omega)
  omega

private theorem viaPrefix {B n C j A : ℕ} (b : B≤49) (ns : n≤8) (c : C≤3400)
    (pre : (p8% PrefixCap) B n C) (tail : Open₁₂ 6143000 j A) :
    Open₁₂ B (n+46+j) (10505484+A) := by
  intro x y cs q low len
  by_cases short : cs.length<n
  · have cheap := (p5% tail_budget) 49 7 200
      (fun i hi => by interval_cases i <;> decide +kernel) q
      (low.trans_le (Nat.pow_le_pow_right (by decide) b)) (by omega)
    omega
  let a := cs.take n
  let t := cs.drop n
  have eq : a++t=cs := List.take_append_drop _ _
  obtain ⟨z,front,back⟩ := (p6% block_split) (eq.symm ▸ q)
  have la : a.length=n := by simp [a]; omega
  have lb : t.length≤j+46 := by simp [t]; omega
  have first := pre front low la
  have rest := from84to6143000 tail back first.2 lb
  rw [←eq]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

/-- The four budgets used at one dyadic threshold with an `n`-circuit prefix. -/
private theorem budgets {B n C : ℕ} (b : B≤49) (ns : n≤8) (c : C≤3400)
    (pre : (p8% PrefixCap) B n C) :
    Open₁₂ B (n+58) 215480722 ∧ Open₁₂ B (n+59) 341534240 ∧
    Open₁₂ B (n+60) 381158360 ∧ Open₁₂ B (n+61) 604133297 ∧
    Open₁₂ B (n+66) (381158360+effectiveRiseBudget 6 222974937) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y cs q low len
    exact viaPrefix b ns c pre (chain12 (openNil _)) q low (by omega)
  · intro x y cs q low len
    exact viaPrefix b ns c pre (chain12 (openOne _)) q low (by omega)
  · intro x y cs q low len
    exact viaPrefix b ns c pre (chain14 (openNil _)) q low (by omega)
  · intro x y cs q low len
    exact viaPrefix b ns c pre (chain14 (openOne _)) q low (by omega)
  · intro x y cs q low len
    exact viaPrefix b ns c pre (chain14 (m:=6) (fun pp sm sz =>
      open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))) q low (by omega)

private theorem count12 {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤69) (long : h+1≤cs.length)
    (four : 397573379≤circuitOdds cs) (floor : ∀v∈circuitValleys x cs, 4≤v)
    (b : B≤49) (lo : 60≤h) (hi : h≤67) (elo : 5800000≤E)
    (pay : 381191127≤h*E) (ep : h*E≤397569000)
    (mid : Open₁₂ B (h-2) 215480722) (pre : Open₁₂ B (h-1) 341534240)
    (top : Open₁₂ B h 381158360) (big : Open₁₂ B (h+1) 604133297) :
    h+1≤High₁₂ (2^B) (circuitValleys x cs) := by
  by_cases sm : 3*circuitOdds cs≤4*553000000
  · have charge : cs.length*B+h*E<circuitOdds cs := by
      have q := Nat.mul_le_mul size b
      omega
    apply (p8% countCompletedCapped) (h:=h) (E:=E) p ne long charge
      ((p8% closedFallsAtFour) p ne floor sm) b
    intro u v ds q low nz len
    have rate := Nat.mul_le_mul_left ds.length elo
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      omega
    by_cases before : ds.length≤h-2
    · have cost := mid q low before
      omega
    by_cases prev : ds.length≤h-1
    · have cost := pre q low prev
      omega
    have cost := top q low len
    have el : ds.length = h := by omega
    rw [el]
    omega
  · have charge : cs.length*B+h*10800000<circuitOdds cs := by
      have q := Nat.mul_le_mul size b
      omega
    apply (p7% countHigh) (B:=B) (h:=h) (E:=10800000) p long charge
    intro u v ds q low nz len
    by_cases one : ds.length≤1
    · have cost := (p5% tail_budget) B 1 1
        (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      omega
    by_cases before : ds.length≤h
    · have cost := top q low before
      omega
    have cost := big q low len
    omega

private theorem highCons12 (B v : ℕ) (vs : List ℕ) :
    High₁₂ B (v::vs)=(if B≤v then 1 else 0)+High₁₂ B vs := rfl

private theorem highNil12 (B : ℕ) : High₁₂ B []=0 := rfl

/-- Reciprocal sum in units of `2^-49` above a common 35-bit floor. -/
private theorem fiveBands (vs : List ℕ) (floor : ∀v∈vs, 2^35≤v) :
    (vs.map (fun v : ℕ => 1/(v:ℝ))).sum * 2^49 +
    8192*(High₁₂ (2^36) vs:ℝ) + 6144*(High₁₂ (2^38) vs:ℝ) + 1920*(High₁₂ (2^42) vs:ℝ) +
    127*(High₁₂ (2^49) vs:ℝ) ≤ 16384*(vs.length:ℝ) := by
  induction vs with
  | nil => simp [highNil12]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,highCons12]
    by_cases g5 : 2^49≤v
    · have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^49) (by exact_mod_cast g5 : (2:ℝ)^49≤v)
      simp only [ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,Nat.cast_add,Nat.cast_one]
      linarith only [tail,step]
    by_cases g4 : 2^42≤v
    · have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^42) (by exact_mod_cast g4 : (2:ℝ)^42≤v)
      simp only [ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g3 : 2^38≤v
    · have g2 : 2^36≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^38) (by exact_mod_cast g3 : (2:ℝ)^38≤v)
      simp only [ite_eq_left g2,ite_eq_left g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g2 : 2^36≤v
    · have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^36) (by exact_mod_cast g2 : (2:ℝ)^36≤v)
      simp only [ite_eq_left g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^35) (by exact_mod_cast base : (2:ℝ)^35≤v)
    simp only [ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,Nat.cast_add,Nat.cast_zero]
    linarith only [tail,step]

/-- From the 397,573,379 gate to a contradiction, for 67 or 68 circuits. -/
private theorem close68 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (lo : 67≤cs.length) (size : cs.length≤68) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) : False := by
  obtain ⟨_,_,t35,g35,_⟩ := budgets (B:=35) (n:=7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36,q36,t36,g36,_⟩ := budgets (B:=36) (n:=6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38,q38,t38,g38,_⟩ := budgets (B:=38) (n:=5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42,q42,t42,g42,_⟩ := budgets (B:=42) (n:=4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49,q49,t49,g49,far49⟩ := budgets (B:=49) (n:=3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have all35 : ∀v∈circuitValleys x cs, 2^35≤v := by
    by_cases sm : circuitOdds cs≤604133297
    · exact (p8% closingAtTenth) (B:=35) (m:=68) p ne size four floor (by decide)
        (fun q l n => (g35 q l n).trans (by decide))
        (fun q l n => (t35 q l n).trans (by decide))
    · exact (p5% floorOfBudget) p size (by omega) (fun q l n => g35 q l n)
  have c36 := count12 (B:=36) (h:=66) (E:=6023772) p ne (size.trans (by decide)) (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36 q l n)
    (fun q l n => g36 q l n)
  have c38 := count12 (B:=38) (h:=65) (E:=6116446) p ne (size.trans (by decide)) (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n)
    (fun q l n => g38 q l n)
  have c42 := count12 (B:=42) (h:=64) (E:=6212015) p ne (size.trans (by decide)) (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n)
    (fun q l n => g42 q l n)
  have c49 := count12 (B:=49) (h:=63) (E:=6310619) p ne (size.trans (by decide)) (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m49 q l n) (fun q l n => q49 q l n) (fun q l n => t49 q l n)
    (fun q l n => g49 q l n)
  have r36 : (67:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (66:ℝ) ≤ High₁₂ (2^38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (65:ℝ) ≤ High₁₂ (2^42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (64:ℝ) ≤ High₁₂ (2^49) (circuitValleys x cs) := by exact_mod_cast c49
  have sz : (cs.length:ℝ) ≤ 68 := by exact_mod_cast size
  have mix := fiveBands _ all35
  rw [(p5% valley_len)] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  have big : 6586818670≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le
    norm_num only [logGap,Nat.cast_ofNat]
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r36 r38 r42 r49
    linarith only [mix,r36,r38,r42,r49,sz,l,u,a,b]
  apply (p9% finishHistoric) p ne (size.trans (by decide))
  apply (p5% floorOfBudget) p (size.trans (by decide : 68≤3+66)) _ (fun q l n => far49 q l n)
  exact lt_of_lt_of_le (by decide +kernel : 381158360+effectiveRiseBudget 6 222974937<6586818670) big

/-- The Wave 9A gate argument with the size relaxed to 69. The last step counts
62 valleys above `2^36` using the new rows through 43,434,276 bits. -/
private theorem gateway69 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (lo : 67≤cs.length) (size : cs.length≤69)
    (floor : ∀ v∈circuitValleys x cs, 4563410944≤v) :
    397573379≤circuitOdds cs := by
  have nx : x≠1 := by
    have mem : x∈circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length:ℝ) ≤ 69 := by exact_mod_cast size
  have five : ∀ j, Open₁₂ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r:=5) (B:=36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : Linear₁₂ 36 55 1700000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : Linear₁₂ 36 54 1000000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : Linear₁₂ 36 57 1700000 :=
    (p8% extendLinear) (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₁₂ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : Linear₁₂ 36 58 1700000 :=
    (p8% extendLinear) (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : Linear₁₂ 36 59 1750000 :=
    (p8% extendLinear) (k:=58) (E:=1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have ar60 : Linear₁₂ 36 60 2700000 :=
    (p8% extendLinear) (k:=59) (E:=1750000) ar59 ((p8% tenTail) 1) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=49) p ne (by omega)
      (by omega : cs.length*36+49*219000 < _) (by omega) (by decide) (by decide)
      (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=54) p ne (by omega)
      (by omega : cs.length*36+54*1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=59) p ne (by omega)
      (by omega : cs.length*36+59*1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  by_contra! small
  have hu := (p8% countCompleted) (B:=49) (h:=55) p ne (by omega)
    (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide)
    (fun q l n b => (p8% linear49a) q l n b)
  obtain ⟨_,_,_,_,_⟩ := budgets (B:=36) (n:=6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  have o60 : Open₁₂ 36 60 74251251 := fun q l n =>
    viaPrefix (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (chain8 (openNil _)) q l (by omega)
  have o61 : Open₁₂ 36 61 117685527 := fun q l n =>
    viaPrefix (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (chain8 (openOne _)) q l (by omega)
  have ht := (p8% countCompletedCapped) (B:=36) (h:=61) (E:=2800000) p ne (by omega)
    (by omega : cs.length*36+61*2800000 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
      intro u v ds q low nz len
      by_cases s : ds.length≤51
      · have old := (p7% excursion36_51) q low nz s
        omega
      by_cases before : ds.length≤60
      · have cost := o60 q low before
        omega
      have cost := o61 q low len
      omega)
  have med : (62:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (56:ℝ) ≤ High₁₂ (2^49) (circuitValleys x cs) := by exact_mod_cast hu
  have mix := (p7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    _ floor
  rw [(p5% valley_len)] at mix
  apply small.not_ge
  apply (p7% cut397573379) hk pos
  apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
  norm_num only [Nat.reducePow] at med top
  norm_num
  linarith only [med,top,sz]

/-- A certified valley floor of 4,563,410,944 excludes every size through 68. -/
theorem sixty_eight_of_floor_4563410944 (floor : (p8% ValleyFloor) 4563410944)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤68) :
    x=1 := by
  by_cases sm : cs.length≤66
  · exact sixty_six_circuit_exclusion p ne sm
  by_contra nx
  have f := floor p ne nx
  exact close68 p ne (by omega) size (gateway69 p ne (by omega) (size.trans (by decide)) f)
    (fun v hv => (by decide : 4≤4563410944).trans (f v hv))

/-- **Simons–de Weger's count, unconditionally.** Every nonempty positive closed
path with at most 68 maximal circuits starts at one. -/
theorem sixty_eight_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 68) : x=1 :=
  sixty_eight_of_floor_4563410944
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw_floor_4563410944) p ne size

/-- The same statement at exactly 67 circuits, the size left open by Wave 9A. -/
theorem sixty_seven_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 67) : x=1 :=
  sixty_eight_circuit_exclusion p ne (size.trans (by decide))

/-- At exactly 69 circuits one valley may fall below `2^35`; the six-band sum
59,584/2^49 still lies below the gap at 630,138,897/397,573,379. -/
private theorem close69 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length=69) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) : False := by
  obtain ⟨_,_,t34,g34,_⟩ := budgets (B:=34) (n:=8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨m35,q35,t35,g35,_⟩ := budgets (B:=35) (n:=7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36,q36,t36,g36,_⟩ := budgets (B:=36) (n:=6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38,q38,t38,g38,_⟩ := budgets (B:=38) (n:=5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42,q42,t42,g42,_⟩ := budgets (B:=42) (n:=4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49,q49,t49,g49,far49⟩ := budgets (B:=49) (n:=3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have all34 : ∀v∈circuitValleys x cs, 2^34≤v := by
    by_cases sm : circuitOdds cs≤604133297
    · exact (p8% closingAtTenth) (B:=34) (m:=69) p ne size.le four floor (by decide)
        (fun q l n => (g34 q l n).trans (by decide))
        (fun q l n => (t34 q l n).trans (by decide))
    · exact (p5% floorOfBudget) p size.le (by omega) (fun q l n => g34 q l n)
  have c35 := count12 (B:=35) (h:=67) (E:=5933865) p ne size.le (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m35 q l n) (fun q l n => q35 q l n) (fun q l n => t35 q l n)
    (fun q l n => g35 q l n)
  have c36 := count12 (B:=36) (h:=66) (E:=6023772) p ne size.le (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36 q l n)
    (fun q l n => g36 q l n)
  have c38 := count12 (B:=38) (h:=65) (E:=6116446) p ne size.le (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n)
    (fun q l n => g38 q l n)
  have c42 := count12 (B:=42) (h:=64) (E:=6212015) p ne size.le (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n)
    (fun q l n => g42 q l n)
  have c49 := count12 (B:=49) (h:=63) (E:=6310619) p ne size.le (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m49 q l n) (fun q l n => q49 q l n) (fun q l n => t49 q l n)
    (fun q l n => g49 q l n)
  have r35 : (68:ℝ) ≤ High₁₂ (2^35) (circuitValleys x cs) := by exact_mod_cast c35
  have r36 : (67:ℝ) ≤ High₁₂ (2^36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (66:ℝ) ≤ High₁₂ (2^38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (65:ℝ) ≤ High₁₂ (2^42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (64:ℝ) ≤ High₁₂ (2^49) (circuitValleys x cs) := by exact_mod_cast c49
  have mix := (p9% sixBands66) _ all34
  rw [(p5% valley_len),size] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  have big : 6586818670≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le
    norm_num only [logGap,Nat.cast_ofNat]
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r35 r36 r38 r42 r49
    linarith only [mix,r35,r36,r38,r42,r49,l,u,a,b]
  apply (p9% finishHistoric) p ne (size.le.trans (by decide))
  apply (p5% floorOfBudget) p size.le _ (fun q l n => far49 q l n)
  exact lt_of_lt_of_le (by decide +kernel : 381158360+effectiveRiseBudget 6 222974937<6586818670) big

/-- A certified valley floor of 4,563,410,944 excludes every size through 69. -/
theorem sixty_nine_of_floor_4563410944 (floor : (p8% ValleyFloor) 4563410944)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤69) :
    x=1 := by
  by_cases sm : cs.length≤68
  · exact sixty_eight_of_floor_4563410944 floor p ne sm
  by_contra nx
  have f := floor p ne nx
  have len : cs.length=69 := by omega
  exact close69 p ne len (gateway69 p ne (by omega) size f)
    (fun v hv => (by decide : 4≤4563410944).trans (f v hv))

/-- **One past Simons–de Weger.** Every nonempty positive closed path with at
most 69 maximal circuits starts at one. -/
theorem sixty_nine_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 69) : x=1 :=
  sixty_nine_of_floor_4563410944
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw_floor_4563410944) p ne size

end SixtyEight


/-! ## T11 wiring: the exponent-eight window in the rise budget -/

section T11Wiring

open Collatz.Theory.HigherOrderPadeAndMeasures Collatz.Theory.PadeSmoothSeparation

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₁₂" => (p5% OpenBudget)

/-- T11's separation `t ≤ 2^335 M^8` as a two-circuit window. -/
private theorem window11 : (p8% Window) 212 (5417/1000) := by
  intro x y z a b f g
  have d := (p6% delta_microunits)
  exact (p8% scaledWindow) (B:=212) (L:=5417/1000) (@moving_shift_effective_pow_eight)
    (by push_cast; linarith [d.1]) (by push_cast; linarith [d.1]) f g

/-- Two circuits under the T11 window: slope 2.404122 in place of T8's 2.448595. -/
theorem t11_pair_height {x y z : ℕ} {a b : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) : bitHeight z ≤ (2404122/1000000:ℝ)*bitHeight x+25 := by
  have hi := (p6% delta_microunits).2
  have lo := (p6% delta_microunits).1
  have cap := twoCircuit_of_separation_window (A:=212) (L:=5417/1000)
    (by norm_num) f g (window11 f g)
  have hs : delta^2-(delta-1)/(5417/1000) ≤ 2404122/1000000 := by
    nlinarith only [mul_self_lt_mul_self (by linarith only [lo] : 0 ≤ delta) hi, lo]
  linarith only [cap, mul_le_mul_of_nonneg_right hs ((p6% block_height_nonneg) x),hi]

/-- Three circuits under the T11 window: per-circuit base 1.54812. -/
theorem t11_triple_height {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    bitHeight w ≤ (154812/100000:ℝ)^3*bitHeight x+62 := by
  have cap := (p8% maxPowerTriple) (by norm_num) (by norm_num) window11 f g h
  have coeff := (p8% tripleCoeff) (j:=5417/1000) (q:=154812/100000) (by norm_num) (by norm_num)
  have d := (p6% delta_microunits)
  have add : (delta+1)*(1+(delta-1)/(5417/1000)*212) ≤ 62 := calc
    _ ≤ (1584963/1000000+1:ℝ)*(1+(1584963/1000000-1)/(5417/1000)*212) :=
      mul_le_mul (by linarith [d.2]) (by linarith [d.2]) (by linarith [d.1]) (by norm_num)
    _ ≤ _ := by norm_num
  exact cap.trans (add_le_add (mul_le_mul_of_nonneg_right coeff ((p6% block_height_nonneg) x)) add)

/-- The T11 bases against the earlier effective and PNT bases. -/
theorem t11_base_comparisons :
    (154812/100000:ℝ) < 1563503/1000000 ∧ (154812/100000:ℝ) < 1552056/1000000 ∧
    (154812/100000:ℝ) < 1558383/1000000 ∧ (154812/100000:ℝ) < Real.sqrt (24390/10000) ∧
    (2404122/1000000:ℝ) < 2448595/1000000 :=
  ⟨by norm_num, by norm_num, by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num), by norm_num⟩

/-- One-, two- and three-circuit height majorants in whole bits. -/
def singleNext (u : ℕ) := 1584963*u/1000000 + 1
def pairNext (u : ℕ) := 2404122*u/1000000 + 26
def tripleNext (u : ℕ) := 3710342*u/1000000 + 63

private theorem singleHeight {x y u : ℕ} {a : Circuit} (f : a.Fits x y)
    (h : bitHeight x ≤ u) : bitHeight y ≤ singleNext u := (p7% oneHeight) f h

private theorem pairHeight11 {x y z u : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z)
    (h : bitHeight x ≤ u) : bitHeight z ≤ pairNext u := by
  have h₁ := t11_pair_height f g
  have h₂ := (p7% upperRound) 2404122 1000000 u (by decide)
  simp only [pairNext, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₂ ⊢
  linarith

private theorem tripleHeight11 {x y z w u : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (start : bitHeight x ≤ u) : bitHeight w ≤ tripleNext u := by
  have rounded := (p7% upperRound) 3710342 1000000 u (by decide)
  have coeff : (154812/100000:ℝ)^3 ≤ 3710342/1000000 := by norm_num
  have estimate := mul_le_mul coeff start ((p6% block_height_nonneg) x) (by norm_num)
  simp only [tripleNext, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at rounded ⊢
  linarith only [t11_triple_height f g h, rounded, estimate]

/-- Running sum of the rise majorants, with the two- and three-circuit caps. -/
def riseSum11 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, a, b, c => a + riseSum11 n b c (min (singleNext c) (min (pairNext b) (tripleNext a)))

/-- Integer majorant of the odd steps of `m` circuits from below `2^bits`,
using T11's exponent-eight window. -/
def effectiveRiseBudget11 (m bits : ℕ) : ℕ :=
  riseSum11 m bits (singleNext bits) (min (singleNext (singleNext bits)) (pairNext bits))

private theorem riseSum11_bounds {m a b c x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (ha : bitHeight x ≤ a)
    (hb : ∀ {i : Circuit} {y : ℕ} (_ : i.Fits x y), bitHeight y ≤ b)
    (hc : ∀ {i j : Circuit} {y v : ℕ} (_ : i.Fits x y) (_ : j.Fits y v), bitHeight v ≤ c) :
    circuitOdds cs ≤ riseSum11 m a b c := by
  induction m generalizing a b c x cs with
  | zero => obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
            simp [circuitOdds, riseSum11]
  | succ m ih =>
    cases p with
    | nil => simp [circuitOdds]
    | @cons x y z i cs f tail =>
      have h₀ := (p6% block_edge) f
      have hr : i.rise ≤ a := by exact_mod_cast h₀.1.trans ha
      apply Nat.add_le_add hr
      apply ih tail (by simpa using sz) (hb f) (fun g => hc f g)
      intro j k v w g h
      rw [Nat.cast_min, Nat.cast_min]
      exact le_min (singleHeight h (hc f g))
        (le_min (pairHeight11 g h (hb f)) (tripleHeight11 f g h ha))

/-- The T11 rise budget bounds every open path from a bounded height. -/
theorem open_overlap_rise_budget11 {m bits x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (base : bitHeight x ≤ bits) :
    circuitOdds cs ≤ effectiveRiseBudget11 m bits := by
  apply riseSum11_bounds p sz base (fun f => singleHeight f base)
  intro i j y v f g
  rw [Nat.cast_min]
  exact le_min (singleHeight g (singleHeight f base)) (pairHeight11 f g base)

private theorem rotatedFloor11 {m bits x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (size : cs.length ≤ m)
    (big : effectiveRiseBudget11 m bits < circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^bits ≤ v := by
  intro v hv
  by_contra! small
  obtain ⟨a,b,rfl,pre,post⟩ := (p5% rotateAt) p hv
  have turn := (p5% joinPath) post pre
  have cost := open_overlap_rise_budget11 turn
    (by simpa [List.length_append, add_comm] using size) ((p5% bits_of_cap) small)
  rw [show circuitOdds (b++a) = circuitOdds (a++b) by simp [circuitOdds, add_comm]] at cost
  omega

/-- A coprime approximant beyond the current cap turns the T11 budget at
`log₂(2mQ)` bits into a new cap. -/
theorem finiteBudget11 {m bits x U P Q : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (coprime : IsCoprime (Q:ℤ) (P:ℤ)) (qbig : U ≤ Q) (cross : 2*m*Q ≤ 2^bits)
    (res : |(P:ℝ)*Real.log 2-Q*Real.log 3| ≤ 1/(10*(U:ℝ))) :
    circuitOdds cs ≤ effectiveRiseBudget11 m bits := by
  by_contra! big
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have hu : (0:ℝ) < U := by exact_mod_cast hk.trans old
  have hq : (0:ℝ) < Q := by exact_mod_cast hk.trans (old.trans_le qbig)
  have gap := EffectiveIrrationality.finite_gap_of_coprime_approximant (S:=(circuitSteps cs:ℤ))
    (K:=(circuitOdds cs:ℤ)) (u:=Real.log 2) (v:=Real.log 3) (G:=1/(2*(Q:ℝ))) coprime
    (by exact_mod_cast hk) (by exact_mod_cast old.trans_le qbig) (Real.log_pos (by norm_num)) (by
      push_cast
      have cal := mul_le_mul (by exact_mod_cast old.le : (circuitOdds cs:ℝ) ≤ U) res
        (abs_nonneg _) hu.le
      have qid : (Q:ℝ)*(1/(2*Q))=1/2 := by field_simp
      have uid : (U:ℝ)*(1/(10*U))=1/10 := by field_simp
      rw [qid]; rw [uid] at cal
      linarith only [cal,Real.log_two_gt_d9])
  push_cast at gap
  obtain ⟨pos,_,hi⟩ := circuit_log_gap p ne (by positivity) (rotatedFloor11 p size big)
  change _ ≤ |logGap _ _| at gap
  rw [abs_of_pos pos] at gap
  have combined := (div_lt_div_iff₀ (by positivity : 0 < 2*(Q:ℝ))
    (by positivity : (0:ℝ) < ((2^bits:ℕ):ℝ))).mp (gap.trans_lt hi)
  have fail : 2^bits < 2*cs.length*Q := by
    rw [one_mul] at combined
    convert (show 2^bits < cs.length*(2*Q) by exact_mod_cast combined) using 1; ring
  exact (not_lt_of_ge cross) (fail.trans_le (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 size)))

/-- T11's unit-prefactor inequality as an integer valley test at exponent eleven. -/
theorem eleven_valley_test {x N : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs) (hn : 0<N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) : N < cs.length * (circuitOdds cs)^11 := by
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hn floor
  have low := two_log_power_bound_eleven_of_two_le (circuitSteps cs) (circuitOdds cs) hk
  change _ ≤ |logGap _ _| at low
  rw [abs_of_pos pos] at low
  have gap := (div_lt_div_iff₀ (by positivity : 0 < (circuitOdds cs:ℝ)^11)
    (by exact_mod_cast hn : (0:ℝ) < N)).mp (low.trans_lt high)
  simpa only [one_mul, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt] using gap

/-- One contraction of an odd-step cap using only exponent eleven and the T11 budget. -/
theorem elevenBudget {m bits x U V : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (check : 1 ≤ effectiveRiseBudget11 m bits ∧ m*U^11 ≤ 2^bits ∧
      effectiveRiseBudget11 m bits < V) : circuitOdds cs < V := by
  apply lt_of_le_of_lt _ check.2.2
  by_contra! big
  have base := check.1
  have test := eleven_valley_test p ne (by omega) (by positivity) (rotatedFloor11 p size big)
  have high := Nat.mul_le_mul size (Nat.pow_le_pow_left old.le 11)
  have cross := check.2.1
  omega

/-- Strict odd-step caps with the T11 window in the rise budget. Each seed is the
T8 cap at the same size; the determinant pair and the bit count are unchanged. -/
theorem t11_rotation_ceilings {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) :
    (cs.length ≤ 100 → circuitOdds cs < 1790636070048001378073) ∧
    (cs.length ≤ 150 → circuitOdds cs < 7297175480867996056844321799085) ∧
    (cs.length ≤ 200 → circuitOdds cs < 28581523632210933828603044376130557309782) ∧
    (cs.length ≤ 300 → circuitOdds cs < 378270340736534118571336914474408591976159453214691496800804) ∧
    (cs.length ≤ 400 → circuitOdds cs < 4613852132097038922295396794159811172077851160448621718267906711061683479232575) ∧
    (cs.length ≤ 500 → circuitOdds cs < 54009229901998744622968721979721689536827655793429324759810437936578678894083425969288636692818092) ∧
    (cs.length ≤ 600 → circuitOdds cs < 604208025080285783486687022824258474672601337318915776778125954884331279714372234961323001004207964248013779653366350) := by
  have rl := (p8% rotation_logs)
  simp only [show (p8% floorNineEighths) = 117783035656383454538794109470521705068480712564733141107348638794807720528133786929641528638208114949935615070203674283679447744586647971007591486629326935414142825881648428787826281817046899394115090287498329176573822409983297969313684866976958025828691 from rfl,
    show (p8% floor256Over243) = 52116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689056396161702834776157157644140756412445350997356659244220642430006720710064645625587814769328588250273949338936426036185004212628095864181820410319972005191212 from rfl] at rl
  obtain ⟨⟨a,b⟩,c,d⟩ := rl
  push_cast at a b c d
  have t8 := t8_rotation_ceilings p ne
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=89) (P:=2727782575569043909543559)
      (Q:=1721039188200292347893905) p ne size ((t8.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=120) (P:=3789838685449795842677579543142393)
      (Q:=2391121987886415887128773352409848) p ne size ((t8.2.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=154) (P:=49640751450516424688384944890954638315952916)
      (Q:=31319827079776296150692564373472726097745399) p ne size ((t8.2.2.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=218) (P:=830341152090954301820310400079955726114089240281898879288130935)
      (Q:=523886938468985857873941286095792852119092176957705856203363869) p ne size ((t8.2.2.2.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=282) (P:=10486334756823866801665448641740375839661183610774536201462188895488425502255971310)
      (Q:=6616140603990691330381941321455441759719243296092131359787143146502697769325733659) p ne size ((t8.2.2.2.2.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=349) (P:=911603958004252067107668992586520159682773886360145046145428516023983191823989793599086213637854653849)
      (Q:=575158060578387991140875854633275080422219549235178460078884809295049879241524951494547145598001899140) p ne size ((t8.2.2.2.2.2.1) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · intro size
    refine lt_of_le_of_lt (finiteBudget11 (bits:=412) (P:=9312066641917828578723988416068576355512914212374757325752961847367912456340999829497076744519795689611763984117479414576)
      (Q:=5875259911626204768761029272165536082775190349643465924970912801713553522756801840581945478342253715835216991465738583549) p ne size ((t8.2.2.2.2.2.2) size).2
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) ?_)
      (by decide +kernel)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]


/-! ### Conditional ceiling under a `2^71` valley floor -/

private theorem from138to6143000 {m A : ℕ} (tail : Open₁₂ 6143000 m A) :
    Open₁₂ 138 (m+44) (10492191+A) := by
  intro x y cs p cap len
  have bound :=
    (p6% extend138) ((p6% extend224) ((p6% extend363) ((p6% extend583) ((p6% extend942)
      ((p6% extend1512) ((p6% extend2417) ((p6% extend3852) ((p6% extend6128) ((p6% extend9737)
      ((p6% extend15458) ((p6% extend24527) ((p6% extend39398) ((p6% extend63259)
      ((p6% extend101543) ((p6% extend171000) ((p7% prepend287000) ((p7% prefix482000)
      ((p7% prefix834000) ((p7% prefix1388000) ((p7% prefix2284000)
      ((p7% prefix3738000) tail)))))))))))))))))))))
      p cap (by simp only [Nat.add_assoc] at len ⊢; exact len)
  simpa only [← Nat.add_assoc] using bound

private theorem open84_112 :
    Open₁₂ 84 112 (10492284+(370652876+effectiveRiseBudget11 52 222974937)) := by
  intro x y cs p cap len
  exact from84to6143000 (chain14 (m:=52) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm))) p cap (by omega)

private theorem open138_112 :
    Open₁₂ 138 112 (10492191+(370652876+effectiveRiseBudget11 54 222974937)) := by
  intro x y cs p cap len
  exact from138to6143000 (chain14 (m:=54) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm))) p cap (by omega)

/-- **Conditional ceiling.** If every valley of every nontrivial closed path is at
least `2^71`, then every nonempty closed path with at most 112 maximal circuits
starts at one. -/
theorem hundred_twelve_of_valley_floor_71 (floor : (p8% ValleyFloor) (2^71))
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length≤112) : x=1 := by
  by_contra nx
  have f := floor p ne nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by positivity) f).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 39*10^17 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=6724555128221608268) (q:=4242721909926539673) (by decide) hk pos
      ((p7% commonGap) p ne size (by positivity) f)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f84 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      10492284+(370652876+effectiveRiseBudget11 52 222974937) < 39*10^17) high)
    (fun q l n => open84_112 q l n)
  have big : 29*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f138 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      10492191+(370652876+effectiveRiseBudget11 54 222974937) < 29*10^21) big)
    (fun q l n => open138_112 q l n)
  have huge : 10^39 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=2156746803310104260960438025216078994304)
      (q:=1360755729128472664464206788894048264735)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f138)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).2.1 (size.trans (by decide))).2
  omega

/-- The same ceiling from raw convergence of every positive start below `2^71`. -/
theorem hundred_twelve_of_raw_two_pow_71 (raw : ∀ {z : ℕ}, 0<z → z<2^71 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 112) : x=1 :=
  hundred_twelve_of_valley_floor_71
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

end T11Wiring


/-! ## Multi-circuit carry gaps and the `(3/2)^K` fractional part -/

section MultiCircuitWaring

open Collatz.Wave11.ArchimedeanSignAndPadicBaker

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

/-- The fractional part of `(3/2)^K` is the dyadic remainder of `3^K`. -/
theorem fract_three_halves_pow (K : ℕ) :
    Int.fract ((3/2:ℝ)^K) = ((3^K % 2^K : ℕ):ℝ)/2^K := by
  have h2 : (0:ℝ) < 2^K := by positivity
  have hdm := Nat.div_add_mod (3^K) (2^K)
  have hlt : 3^K % 2^K < 2^K := Nat.mod_lt _ (by positivity)
  have cast : (2:ℝ)^K * ((3^K/2^K : ℕ):ℝ) + ((3^K % 2^K : ℕ):ℝ) = 3^K := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hdm
  have split : (3/2:ℝ)^K = ((3^K/2^K : ℕ):ℝ) + ((3^K % 2^K : ℕ):ℝ)/2^K := by
    rw [div_pow, div_eq_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']
    linear_combination -cast
  rw [split, Int.fract_natCast_add, Int.fract_eq_self]
  exact ⟨by positivity, (div_lt_one h2).mpr (by exact_mod_cast hlt)⟩

/-- **Carry gap for any number of circuits.** On a nonempty positive closed path with
`K` odd steps and `S` steps, the power `2^(S-K)` lies strictly above `⌊(3/2)^K⌋`, and
the gap `g = 2^(S-K) - ⌊(3/2)^K⌋` satisfies `(2^K g - (3^K mod 2^K))(x+1) = F(cs)`. -/
theorem multi_circuit_carry_gap {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) :
    circuitOdds cs ≤ circuitSteps cs ∧
    3^circuitOdds cs/2^circuitOdds cs < 2^(circuitSteps cs-circuitOdds cs) ∧
    2^circuitOdds cs*(2^(circuitSteps cs-circuitOdds cs)-3^circuitOdds cs/2^circuitOdds cs)*(x+1) =
      3^circuitOdds cs % 2^circuitOdds cs*(x+1) + circuitFallSum cs := by
  have lt := (p.eliahou_bounds ne (by decide : 0<1) ((p5% allValleysPos) p)).1
  have ks : circuitOdds cs ≤ circuitSteps cs := by
    by_contra! h
    have a := Nat.pow_le_pow_right (by decide : 0<2) h.le
    have b := Nat.pow_le_pow_left (by decide : 2≤3) (circuitOdds cs)
    omega
  have split : 2^circuitSteps cs = 2^circuitOdds cs*2^(circuitSteps cs-circuitOdds cs) := by
    rw [←pow_add, Nat.add_sub_cancel' ks]
  have ql : 3^circuitOdds cs/2^circuitOdds cs < 2^(circuitSteps cs-circuitOdds cs) :=
    Nat.div_lt_of_lt_mul (split ▸ lt)
  refine ⟨ks,ql,?_⟩
  have hdm := Nat.div_add_mod (3^circuitOdds cs) (2^circuitOdds cs)
  have id := circuit_cycle_fallSum_eq p
  zify [ql.le] at split hdm ⊢
  push_cast at id
  linear_combination id - ((x:ℤ)+1)*split - ((x:ℤ)+1)*hdm

/-- **Waring valley ceiling for every circuit count.** Under the Ideal Waring
inequality at `K`, each valley satisfies `⌊(3/2)^K⌋ (x+1) ≤ F(cs)`. -/
theorem multi_circuit_waring_valley_ceiling {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hw : IdealWaring (circuitOdds cs)) :
    3^circuitOdds cs/2^circuitOdds cs*(x+1) ≤ circuitFallSum cs := by
  obtain ⟨_,ql,id⟩ := multi_circuit_carry_gap p ne
  have gp : 0 < 2^(circuitSteps cs-circuitOdds cs)-3^circuitOdds cs/2^circuitOdds cs :=
    Nat.sub_pos_of_lt ql
  have h1 := Nat.mul_le_mul_right (x+1) (Nat.le_mul_of_pos_right (2^circuitOdds cs) gp)
  have h2 := Nat.mul_le_mul_right (x+1) hw
  rw [Nat.add_mul] at h2
  omega

/-- The real form: `g - {(3/2)^K} = F(cs)/(2^K (x+1))`, so the fractional part sits
within `F(cs)/(2^K (x+1))` of its upper boundary. -/
theorem multi_circuit_real_fract_identity {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) :
    ((2^(circuitSteps cs-circuitOdds cs)-3^circuitOdds cs/2^circuitOdds cs : ℕ):ℝ) -
        Int.fract ((3/2:ℝ)^circuitOdds cs) =
      (circuitFallSum cs:ℝ)/(2^circuitOdds cs*((x+1:ℕ):ℝ)) ∧
    1 - Int.fract ((3/2:ℝ)^circuitOdds cs) ≤
      (circuitFallSum cs:ℝ)/(2^circuitOdds cs*((x+1:ℕ):ℝ)) := by
  obtain ⟨_,ql,id⟩ := multi_circuit_carry_gap p ne
  have gp : 1 ≤ 2^(circuitSteps cs-circuitOdds cs)-3^circuitOdds cs/2^circuitOdds cs :=
    Nat.sub_pos_of_lt ql
  generalize 2^(circuitSteps cs-circuitOdds cs)-3^circuitOdds cs/2^circuitOdds cs = g at id gp
  have idR := congrArg (Nat.cast : ℕ → ℝ) id
  push_cast at idR
  have h2 : (0:ℝ) < 2^circuitOdds cs := by positivity
  have hx : (0:ℝ) < (x:ℝ)+1 := by positivity
  have main : (g:ℝ) - Int.fract ((3/2:ℝ)^circuitOdds cs) =
      (circuitFallSum cs:ℝ)/(2^circuitOdds cs*((x+1:ℕ):ℝ)) := by
    rw [fract_three_halves_pow, eq_div_iff (by positivity)]
    push_cast
    have e : ((g:ℝ) - ((3^circuitOdds cs % 2^circuitOdds cs : ℕ):ℝ)/2^circuitOdds cs) *
        (2^circuitOdds cs*((x:ℝ)+1)) =
        2^circuitOdds cs*g*((x:ℝ)+1) -
          ((3^circuitOdds cs % 2^circuitOdds cs : ℕ):ℝ)*((x:ℝ)+1) := by
      field_simp
    rw [e]
    linarith [idR]
  refine ⟨main,?_⟩
  rw [←main]
  have : (1:ℝ) ≤ g := by exact_mod_cast gp
  linarith

/-! ### Two circuits -/

/-- **Exact two-circuit carry-gap identity.** With cofactors `x+1 = 2^k₁ a₁` and
`y+1 = 2^k₂ a₂`, the two interface equations couple the cofactors, and
`(2^K g - (3^K mod 2^K)) a₁ = 2^(l₁+k₂)(2^l₂-1) + 3^k₂(2^l₁-1)` with `g ≥ 1`. -/
theorem two_circuit_carry_gap_identity {a b : Circuit} {x y : ℕ}
    (f : a.Fits x y) (g : b.Fits y x) :
    ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧ x+1 = 2^a.rise*a₁ ∧ y+1 = 2^b.rise*a₂ ∧
      3^a.rise*a₁+(2^a.fall-1) = 2^(a.fall+b.rise)*a₂ ∧
      3^b.rise*a₂+(2^b.fall-1) = 2^(b.fall+a.rise)*a₁ ∧
      3^(a.rise+b.rise)/2^(a.rise+b.rise) < 2^(a.fall+b.fall) ∧
      2^(a.rise+b.rise)*(2^(a.fall+b.fall)-3^(a.rise+b.rise)/2^(a.rise+b.rise))*a₁ =
        3^(a.rise+b.rise) % 2^(a.rise+b.rise)*a₁ +
          (2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1)) := by
  obtain ⟨a₁,_,_,hx,hy,_⟩ := f
  obtain ⟨a₂,_,hl2,hy2,hx2,_⟩ := g
  have p1 : 1 ≤ 2^a.fall := Nat.one_le_two_pow
  have p2 : 1 ≤ 2^b.fall := Nat.one_le_two_pow
  have a1p : 0 < a₁ := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hx
  have a2p : 0 < a₂ := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hy2
  have I1 : 3^a.rise*a₁+(2^a.fall-1) = 2^(a.fall+b.rise)*a₂ := by
    have e : 2^a.fall*(y+1) = 2^(a.fall+b.rise)*a₂ := by rw [hy2,pow_add]; ring
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  have I2 : 3^b.rise*a₂+(2^b.fall-1) = 2^(b.fall+a.rise)*a₁ := by
    have e : 2^b.fall*(x+1) = 2^(b.fall+a.rise)*a₁ := by rw [hx,pow_add]; ring
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  have T : 3^(a.rise+b.rise)*a₁+(2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1)) =
      2^(a.rise+b.rise)*2^(a.fall+b.fall)*a₁ := by
    zify [p1,p2] at I1 I2 ⊢
    linear_combination (3:ℤ)^b.rise*I1+(2:ℤ)^a.fall*2^b.rise*I2
  have tail : 0 < 2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1) := by
    have two : 2 ≤ 2^b.fall := Nat.pow_le_pow_right (by decide : 0<2) hl2
    have : 0 < 2^(a.fall+b.rise)*(2^b.fall-1) :=
      Nat.mul_pos (by positivity) (by omega)
    omega
  generalize 2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1) = N at T tail ⊢
  have ql : 3^(a.rise+b.rise)/2^(a.rise+b.rise) < 2^(a.fall+b.fall) := by
    apply Nat.div_lt_of_lt_mul
    have : 3^(a.rise+b.rise)*a₁ < 2^(a.rise+b.rise)*2^(a.fall+b.fall)*a₁ := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  refine ⟨a₁,a₂,a1p,a2p,hx,hy2,I1,I2,ql,?_⟩
  have hdm := Nat.div_add_mod (3^(a.rise+b.rise)) (2^(a.rise+b.rise))
  zify [ql.le] at T hdm ⊢
  linear_combination -T-(a₁:ℤ)*hdm

/-- **Two-circuit Waring cofactor ceiling.** Ideal Waring at `K = k₁+k₂` no longer forces
`a₁ = 1`; it caps the cofactor by `⌊(3/2)^K⌋ a₁ ≤ 2^(l₁+k₂)(2^l₂-1) + 3^k₂(2^l₁-1)`. -/
theorem two_circuit_waring_cofactor_ceiling {a b : Circuit} {x y : ℕ}
    (f : a.Fits x y) (g : b.Fits y x) (hw : IdealWaring (a.rise+b.rise)) :
    ∃ a₁ : ℕ, x+1 = 2^a.rise*a₁ ∧
      3^(a.rise+b.rise)/2^(a.rise+b.rise)*a₁ ≤
        2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1) := by
  obtain ⟨a₁,_,_,_,hx,_,_,_,ql,id⟩ := two_circuit_carry_gap_identity f g
  refine ⟨a₁,hx,?_⟩
  have gp : 0 < 2^(a.fall+b.fall)-3^(a.rise+b.rise)/2^(a.rise+b.rise) := Nat.sub_pos_of_lt ql
  have h1 := Nat.mul_le_mul_right a₁ (Nat.le_mul_of_pos_right (2^(a.rise+b.rise)) gp)
  have h2 := Nat.mul_le_mul_right a₁ hw
  rw [Nat.add_mul] at h2
  omega

/-- A valley-to-valley step of the `3n-1` shortcut map: `x-1 = 2^rise a` and
`2^fall y - 1 = 3^rise a`. -/
def NegFits (c : Circuit) (x y : ℕ) : Prop :=
  ∃ a : ℕ, 0 < c.rise ∧ 0 < c.fall ∧ x = 2^c.rise*a+1 ∧ 2^c.fall*y = 3^c.rise*a+1 ∧ y % 2 = 1

/-- **The `3n-1` twin.** The interface equations change sign, the power `2^(l₁+l₂)`
lies at or below `⌊(3/2)^K⌋`, and `(2^K g⁻ + (3^K mod 2^K)) a₁` equals the same
right-hand side, with `g⁻ = ⌊(3/2)^K⌋ - 2^(l₁+l₂) ≥ 0`. -/
theorem neg_two_circuit_carry_gap_identity {a b : Circuit} {x y : ℕ}
    (f : NegFits a x y) (g : NegFits b y x) :
    ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧ x = 2^a.rise*a₁+1 ∧ y = 2^b.rise*a₂+1 ∧
      3^a.rise*a₁ = 2^(a.fall+b.rise)*a₂+(2^a.fall-1) ∧
      3^b.rise*a₂ = 2^(b.fall+a.rise)*a₁+(2^b.fall-1) ∧
      2^(a.fall+b.fall) ≤ 3^(a.rise+b.rise)/2^(a.rise+b.rise) ∧
      (2^(a.rise+b.rise)*(3^(a.rise+b.rise)/2^(a.rise+b.rise)-2^(a.fall+b.fall)) +
          3^(a.rise+b.rise) % 2^(a.rise+b.rise))*a₁ =
        2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1) := by
  obtain ⟨a₁,_,hl1,hx,hy,_⟩ := f
  obtain ⟨a₂,_,hl2,hy2,hx2,_⟩ := g
  have p1 : 1 ≤ 2^a.fall := Nat.one_le_two_pow
  have p2 : 1 ≤ 2^b.fall := Nat.one_le_two_pow
  have t1 : 2 ≤ 2^a.fall := Nat.pow_le_pow_right (by decide : 0<2) hl1
  have t2 : 2 ≤ 2^b.fall := Nat.pow_le_pow_right (by decide : 0<2) hl2
  have a1p : 0 < a₁ := by
    by_contra! e
    obtain rfl := Nat.eq_zero_of_le_zero e
    have yp : 0 < y := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hy
    have := Nat.mul_le_mul t1 yp
    omega
  have a2p : 0 < a₂ := by
    by_contra! e
    obtain rfl := Nat.eq_zero_of_le_zero e
    have xp : 0 < x := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hx2
    have := Nat.mul_le_mul t2 xp
    omega
  have I1 : 3^a.rise*a₁ = 2^(a.fall+b.rise)*a₂+(2^a.fall-1) := by
    have e : 2^a.fall*y = 2^(a.fall+b.rise)*a₂+2^a.fall := by rw [hy2,pow_add]; ring
    omega
  have I2 : 3^b.rise*a₂ = 2^(b.fall+a.rise)*a₁+(2^b.fall-1) := by
    have e : 2^b.fall*x = 2^(b.fall+a.rise)*a₁+2^b.fall := by rw [hx,pow_add]; ring
    omega
  have T : 3^(a.rise+b.rise)*a₁ = 2^(a.rise+b.rise)*2^(a.fall+b.fall)*a₁ +
      (2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1)) := by
    zify [p1,p2] at I1 I2 ⊢
    linear_combination (3:ℤ)^b.rise*I1+(2:ℤ)^a.fall*2^b.rise*I2
  generalize 2^(a.fall+b.rise)*(2^b.fall-1)+3^b.rise*(2^a.fall-1) = N at T ⊢
  have ql : 2^(a.fall+b.fall) ≤ 3^(a.rise+b.rise)/2^(a.rise+b.rise) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have : 2^(a.rise+b.rise)*2^(a.fall+b.fall)*a₁ ≤ 3^(a.rise+b.rise)*a₁ := by omega
    have := Nat.le_of_mul_le_mul_right this a1p
    rwa [Nat.mul_comm] at this
  refine ⟨a₁,a₂,a1p,a2p,hx,hy2,I1,I2,ql,?_⟩
  have hdm := Nat.div_add_mod (3^(a.rise+b.rise)) (2^(a.rise+b.rise))
  zify [ql] at T hdm ⊢
  linear_combination T+(a₁:ℤ)*hdm

/-- The `3n-1` cycle through 17 as two circuits, `17 → 41 → 17`, with rises 4, 3 and
falls 1, 3. Its carry gap is one whole unit below `⌊(3/2)^7⌋ = 17`, its fractional
part is `11/128`, and Ideal Waring holds at `K = 7`. -/
theorem neg_seventeen_two_circuit :
    NegFits ⟨4,1⟩ 17 41 ∧ NegFits ⟨3,3⟩ 41 17 ∧
    3^7/2^7 = 17 ∧ 3^7 % 2^7 = 11 ∧ 3^7/2^7-2^(1+3) = 1 ∧ IdealWaring 7 ∧
    (2^7*(3^7/2^7-2^(1+3))+3^7 % 2^7)*1 = 2^(1+3)*(2^3-1)+3^3*(2^1-1) ∧
    Int.fract ((3/2:ℝ)^7) = 11/128 := by
  refine ⟨⟨1,by decide,by decide,by decide,by decide,by decide⟩,
    ⟨5,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,
    by unfold IdealWaring; decide,by decide,?_⟩
  rw [fract_three_halves_pow]
  norm_num

private theorem fractStep {k l m a₁ a₂ : ℕ} (I : 3^k*a₁+(2^l-1) = 2^m*a₂) :
    (a₁:ℝ)*Int.fract ((3/2:ℝ)^k) + ((2^l-1:ℕ):ℝ)/2^k + ((3^k/2^k:ℕ):ℝ)*a₁ =
      2^m*(a₂:ℝ)/2^k := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have hdm : (2:ℝ)^k*((3^k/2^k:ℕ):ℝ) + ((3^k % 2^k:ℕ):ℝ) = 3^k := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (3^k) (2^k))
  have IR : (3:ℝ)^k*a₁ + ((2^l-1:ℕ):ℝ) = 2^m*a₂ := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) I
  rw [fract_three_halves_pow, eq_div_iff h2.ne']
  have e : ((a₁:ℝ)*(((3^k % 2^k:ℕ):ℝ)/2^k) + ((2^l-1:ℕ):ℝ)/2^k + ((3^k/2^k:ℕ):ℝ)*a₁)*2^k =
      a₁*((3^k % 2^k:ℕ):ℝ) + ((2^l-1:ℕ):ℝ) + ((3^k/2^k:ℕ):ℝ)*a₁*2^k := by
    field_simp
  rw [e]
  linear_combination IR+(a₁:ℝ)*hdm

/-- **Per-circuit fractional coupling.** Each interface ties the fractional part of
`(3/2)^kᵢ`, weighted by its own cofactor, to the next cofactor:
`a₁ {(3/2)^k₁} + (2^l₁-1)/2^k₁ + ⌊(3/2)^k₁⌋ a₁ = 2^(l₁+k₂) a₂ / 2^k₁`, and symmetrically. -/
theorem two_circuit_fract_coupling {a b : Circuit} {x y : ℕ}
    (f : a.Fits x y) (g : b.Fits y x) :
    ∃ a₁ a₂ : ℕ, x+1 = 2^a.rise*a₁ ∧ y+1 = 2^b.rise*a₂ ∧
      (a₁:ℝ)*Int.fract ((3/2:ℝ)^a.rise) + ((2^a.fall-1:ℕ):ℝ)/2^a.rise +
          ((3^a.rise/2^a.rise:ℕ):ℝ)*a₁ = 2^(a.fall+b.rise)*(a₂:ℝ)/2^a.rise ∧
      (a₂:ℝ)*Int.fract ((3/2:ℝ)^b.rise) + ((2^b.fall-1:ℕ):ℝ)/2^b.rise +
          ((3^b.rise/2^b.rise:ℕ):ℝ)*a₂ = 2^(b.fall+a.rise)*(a₁:ℝ)/2^b.rise := by
  obtain ⟨a₁,a₂,_,_,hx,hy,I1,I2,_,_⟩ := two_circuit_carry_gap_identity f g
  exact ⟨a₁,a₂,hx,hy,fractStep I1,fractStep I2⟩

/-- Every positive two-circuit closed path is the doubled trivial loop `1 → 1 → 1`. -/
theorem two_circuit_positive_cycle_trivial {a b : Circuit} {x y : ℕ}
    (f : a.Fits x y) (g : b.Fits y x) : x = 1 ∧ y = 1 ∧ a = ⟨1,1⟩ ∧ b = ⟨1,1⟩ := by
  have hx : x = 1 :=
    sixty_nine_circuit_exclusion (.cons f (.cons g (.nil x))) (by simp) (by simp)
  have hy : y = 1 :=
    sixty_nine_circuit_exclusion (.cons g (.cons f (.nil y))) (by simp) (by simp)
  subst hx hy
  have unit {c : Circuit} (h : c.Fits 1 1) : c = ⟨1,1⟩ := by
    apply (one_circuit_trivial_of_cofactor_one h _).1
    obtain ⟨a₁,hk,_,e,_,_⟩ := h
    have two := Nat.pow_le_pow_right (by decide : 0<2) hk
    have pos : 0 < a₁ := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at e
    have le := Nat.mul_le_mul_right a₁ two
    have a1 : a₁ = 1 := by omega
    subst a1
    omega
  exact ⟨rfl,rfl,unit f,unit g⟩

/-- **Two-circuit sign comparison.** On a positive two-circuit closed path the power
`2^(l₁+l₂)` sits two units *above* `⌊(3/2)^K⌋` with `K = 2` and fractional part `1/4`.
On the `3n-1` two-circuit cycle through 17 it sits one unit *below* `⌊(3/2)^7⌋`,
with fractional part `11/128`. -/
theorem two_circuit_sign_breaking {a b : Circuit} {x y : ℕ}
    (f : a.Fits x y) (g : b.Fits y x) :
    (a.rise+b.rise = 2 ∧
      2^(a.fall+b.fall)-3^(a.rise+b.rise)/2^(a.rise+b.rise) = 2 ∧
      Int.fract ((3/2:ℝ)^(a.rise+b.rise)) = 1/4) ∧
    (NegFits ⟨4,1⟩ 17 41 ∧ NegFits ⟨3,3⟩ 41 17 ∧ 3^7/2^7-2^(1+3) = 1 ∧
      Int.fract ((3/2:ℝ)^7) = 11/128) := by
  obtain ⟨_,_,rfl,rfl⟩ := two_circuit_positive_cycle_trivial f g
  have n := neg_seventeen_two_circuit
  refine ⟨⟨rfl,by decide,?_⟩,n.1,n.2.1,by decide,n.2.2.2.2.2.2.2⟩
  change Int.fract ((3/2:ℝ)^(1+1)) = 1/4
  rw [fract_three_halves_pow]
  norm_num

end MultiCircuitWaring

#print axioms bigPow_eq
#print axioms sixty_eight_of_floor_4563410944
#print axioms sixty_eight_circuit_exclusion
#print axioms sixty_seven_circuit_exclusion
#print axioms sixty_nine_of_floor_4563410944
#print axioms sixty_nine_circuit_exclusion
#print axioms t11_pair_height
#print axioms t11_triple_height
#print axioms t11_base_comparisons
#print axioms open_overlap_rise_budget11
#print axioms finiteBudget11
#print axioms eleven_valley_test
#print axioms elevenBudget
#print axioms t11_rotation_ceilings
#print axioms hundred_twelve_of_valley_floor_71
#print axioms hundred_twelve_of_raw_two_pow_71
#print axioms fract_three_halves_pow
#print axioms multi_circuit_carry_gap
#print axioms multi_circuit_waring_valley_ceiling
#print axioms multi_circuit_real_fract_identity
#print axioms two_circuit_carry_gap_identity
#print axioms two_circuit_waring_cofactor_ceiling
#print axioms neg_two_circuit_carry_gap_identity
#print axioms neg_seventeen_two_circuit
#print axioms two_circuit_fract_coupling
#print axioms two_circuit_positive_cycle_trivial
#print axioms two_circuit_sign_breaking

end Collatz.Wave12A
