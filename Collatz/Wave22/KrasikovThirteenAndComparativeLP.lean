import Collatz.Wave19.KrasikovLagariasLPAndReachOne81
import Collatz.Wave21.KrasikovBeyond84AndPrimalWall
import Collatz.Wave22.Krasikov13Core
import Collatz.Wave22.Krasikov13Shards.Shard00
import Collatz.Wave22.Krasikov13Shards.Shard01
import Collatz.Wave22.Krasikov13Shards.Shard02
import Collatz.Wave22.Krasikov13Shards.Shard03
import Collatz.Wave22.Krasikov13Shards.Shard04
import Collatz.Wave22.Krasikov13Shards.Shard05
import Collatz.Wave22.Krasikov13Shards.Shard06
import Collatz.Wave22.Krasikov13Shards.Shard07
import Collatz.Wave22.Krasikov13Shards.Shard08
import Collatz.Wave22.Krasikov13Shards.Shard09
import Collatz.Wave22.Krasikov13Shards.Shard10
import Collatz.Wave22.Krasikov13Shards.Shard11
import Collatz.Wave22.Krasikov13Shards.Shard12
import Collatz.Wave22.Krasikov13Shards.Shard13
import Collatz.Wave22.Krasikov13Shards.Shard14
import Collatz.Wave22.Krasikov13Shards.Shard15
import Collatz.Wave22.Krasikov13Shards.Shard16
import Collatz.Wave22.Krasikov13Shards.Shard17
import Collatz.Wave22.Krasikov13Shards.Shard18
import Collatz.Wave22.Krasikov13Shards.Shard19
import Collatz.Wave22.Krasikov13Shards.Shard20
import Collatz.Wave22.Krasikov13Shards.Shard21
import Collatz.Wave22.Krasikov13Shards.Shard22
import Collatz.Wave22.Krasikov13Shards.Shard23
import Collatz.Wave22.Krasikov13Shards.Shard24
import Collatz.Wave22.Krasikov13Shards.Shard25
import Collatz.Wave22.Krasikov13Shards.Shard26
import Collatz.Wave22.Krasikov13Shards.Shard27
import Collatz.Wave22.Krasikov13Shards.Shard28
import Collatz.Wave22.Krasikov13Shards.Shard29
import Collatz.Wave22.Krasikov13Shards.Shard30
import Collatz.Wave22.Krasikov13Shards.Shard31
import Collatz.Wave22.Krasikov13Shards.Shard32
import Collatz.Wave22.Krasikov13Shards.Shard33
import Collatz.Wave22.Krasikov13Shards.Shard34
import Collatz.Wave22.Krasikov13Shards.Shard35

/-!
# Wave 22A — Krasikov–Lagarias `k = 13` World Record (`α = 43 / 50 = 0.86`), Tight `k = 2..8` LP Brackets, Structural Lifting & Comparative `3n - 1` / `5n + 1` LP Barriers

This module advances both sides of the Krasikov–Lagarias difference-inequality LP frontier directly
on frozen `Collatz.Statement` (`Collatz.iter`), with strictly targeted imports (zero monolithic
`import Mathlib`), zero `sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option quotPrecheck false

namespace Collatz.Wave22.KrasikovThirteenAndComparativeLP

open Collatz
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave21.KrasikovBeyond84AndPrimalWall
open Collatz.Wave22.Krasikov13Core
open Collatz.Wave22.Krasikov13Shards

/-! ## Section 1: Pillar 1 — Pure-Kernel `k = 13` (`α = 43 / 50 = 0.86`) World Record on Frozen `Collatz.iter` -/

section Cert13WorldRecord

private theorem PTree13.get_mod_pow3 (d : ℕ) (t : PTree13) (hwf : t.isWF d = true) (r : ℕ) :
    t.get (r % 3 ^ d) = t.get r := by
  induction d generalizing t r with
  | zero =>
    cases t with
    | L _ => rfl
    | N _ _ _ => simp [PTree13.isWF] at hwf
  | succ d ih =>
    cases t with
    | L _ => simp [PTree13.isWF] at hwf
    | N c0 c1 c2 =>
      simp only [PTree13.isWF] at hwf
      have h0 : c0.isWF d = true := by cases h : c0.isWF d <;> simp [h] at hwf ⊢
      have h1 : c1.isWF d = true := by
        rw [h0] at hwf; cases h : c1.isWF d <;> simp [h] at hwf ⊢
      have h2 : c2.isWF d = true := by rw [h0, h1] at hwf; exact hwf
      have hmod3 : (r % 3 ^ (d + 1)) % 3 = r % 3 := by
        rw [pow_succ']; exact Nat.mod_mul_right_mod r 3 (3 ^ d)
      have hdiv3 : (r % 3 ^ (d + 1)) / 3 = (r / 3) % 3 ^ d := by
        rw [pow_succ', mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
      simp only [PTree13.get, hmod3, hdiv3]
      cases Nat.beq (r % 3) 0
      · cases Nat.beq (r % 3) 1
        · exact ih c2 h2 (r / 3)
        · exact ih c1 h1 (r / 3)
      · exact ih c0 h0 (r / 3)

private theorem unpack13_eq (v idx : ℕ) (hidx : idx < 27) :
    unpack13 v idx = (v / BASE13 ^ idx) % BASE13 := by
  interval_cases idx <;>
    simp [unpack13, powB27, powB9, powB3, BASE13, Nat.div_div_eq_div_mul]

private theorem ble_false_lt {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  have hne : ¬ (x ≤ y) := fun hle => Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans h)
  omega

private theorem muFromChunk13_eq (c idx : ℕ) (hidx : idx < 9) :
    muFromChunk13 c idx =
      min (unpack13 c idx) (min (unpack13 c (idx + 9)) (unpack13 c (idx + 18))) := by
  unfold muFromChunk13
  set c0 := (c / powB9 (idx / 3)) / powB3 (idx % 3)
  set v0 := c0 % BASE13
  set c1 := c0 / 0x40000000000000000000000000000000000000000
  set v1 := c1 % BASE13
  set v2 := (c1 / 0x40000000000000000000000000000000000000000) % BASE13
  have hv0 : v0 = unpack13 c idx := by
    dsimp only [v0, c0]
    interval_cases idx <;> simp [unpack13, powB27, powB9, powB3, BASE13, Nat.div_div_eq_div_mul]
  have hv1 : v1 = unpack13 c (idx + 9) := by
    dsimp only [v1, c1, c0]
    interval_cases idx <;> simp [unpack13, powB27, powB9, powB3, BASE13, Nat.div_div_eq_div_mul]
  have hv2 : v2 = unpack13 c (idx + 18) := by
    dsimp only [v2, c1, c0]
    interval_cases idx <;> simp [unpack13, powB27, powB9, powB3, BASE13, Nat.div_div_eq_div_mul]
  rw [← hv0, ← hv1, ← hv2]
  dsimp only
  split
  · rename_i h1
    split at h1
    · rename_i h2
      have hle1 : v0 ≤ v1 := Nat.ble_eq.mp h1
      have hle2 : v1 ≤ v2 := Nat.ble_eq.mp h2
      change v0 = min v0 (min v1 v2); omega
    · rename_i h2
      have hle1 : v0 ≤ v2 := Nat.ble_eq.mp h1
      have hgt2 : v2 < v1 := ble_false_lt h2
      change v0 = min v0 (min v1 v2); omega
  · rename_i h1
    split
    · rename_i h2
      rw [h2] at h1; dsimp only at h1
      have hgt1 : v1 < v0 := ble_false_lt h1
      have hle2 : v1 ≤ v2 := Nat.ble_eq.mp h2
      change v1 = min v0 (min v1 v2); omega
    · rename_i h2
      rw [h2] at h1; dsimp only at h1
      have hgt1 : v2 < v0 := ble_false_lt h1
      have hgt2 : v2 < v1 := ble_false_lt h2
      change v2 = min v0 (min v1 v2); omega

private theorem checkLeafInact13_spec (c2a rem j c : ℕ) (hj : j < 27)
    (hok : checkLeafInact13 c2a rem j c = true) :
    ∀ t < rem,
      (c / BASE13 ^ t) % BASE13 ≤ 260000 ∧
      1000000 * ((c / BASE13 ^ t) % BASE13) + 100008 ≤ 550952 * unpack13 c2a ((j + 2 * t) % 27) := by
  induction rem generalizing j c with
  | zero => intro t ht; omega
  | succ rem ih =>
    simp only [checkLeafInact13] at hok
    split at hok
    · rename_i h1
      have hq_le : c % BASE13 ≤ 260000 := Nat.ble_eq.mp h1
      split at hok
      · rename_i h2
        have hineq0 : 1000000 * (c % BASE13) + 100008 ≤ 550952 * unpack13 c2a j := Nat.ble_eq.mp h2
        intro t ht
        cases t with
        | zero =>
          simp only [pow_zero, Nat.div_one, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt hj]
          exact ⟨hq_le, hineq0⟩
        | succ t' =>
          have hok' : checkLeafInact13 c2a rem ((j + 2) % 27) (c / BASE13) = true := by
            split at hok
            · rename_i h25
              have hle : 25 ≤ j := Nat.ble_eq.mp h25
              rw [show j - 25 = (j + 2) % 27 by omega] at hok; exact hok
            · rename_i h25
              have hlt : j < 25 := ble_false_lt h25
              rw [show j + 2 = (j + 2) % 27 by omega] at hok; exact hok
          have hrec := ih ((j + 2) % 27) (c / BASE13) (Nat.mod_lt _ (by decide)) hok' t' (by omega)
          have hdiv : c / BASE13 / BASE13 ^ t' = c / BASE13 ^ (t' + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hjmod : ((j + 2) % 27 + 2 * t') % 27 = (j + 2 * (t' + 1)) % 27 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [hdiv, hjmod] at hrec; exact hrec
      · simp at hok
    · simp at hok

private theorem checkLeafAct13_spec (c2a mc0 mc1 mc2 rem j c : ℕ) (hj : j < 27)
    (hok : checkLeafAct13 c2a mc0 mc1 mc2 rem j c = true) :
    ∀ t < rem,
      let j' := (j + 2 * t) % 27
      let mc := if j' % 3 = 0 then mc0 else if j' % 3 = 1 then mc1 else mc2
      (c / BASE13 ^ t) % BASE13 ≤ 260000 ∧
      1000000 * ((c / BASE13 ^ t) % BASE13) + 100008 ≤
        1415000 * muFromChunk13 mc (j' / 3) + 550952 * unpack13 c2a j' := by
  induction rem generalizing j c with
  | zero => intro t ht; omega
  | succ rem ih =>
    simp only [checkLeafAct13] at hok
    split at hok
    · rename_i h1
      have hq_le : c % BASE13 ≤ 260000 := Nat.ble_eq.mp h1
      split at hok
      · rename_i h2
        have hineq0_raw := Nat.ble_eq.mp h2
        have hineq0 : 1000000 * (c % BASE13) + 100008 ≤
            1415000 * muFromChunk13
              (if j % 3 = 0 then mc0 else if j % 3 = 1 then mc1 else mc2) (j / 3) +
              550952 * unpack13 c2a j := by
          have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
          rcases hrem with hr0 | hr1 | hr2
          · simpa [hr0] using hineq0_raw
          · simpa [hr1] using hineq0_raw
          · simpa [hr2] using hineq0_raw
        intro t ht
        cases t with
        | zero =>
          dsimp only
          simp only [pow_zero, Nat.div_one, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt hj]
          exact ⟨hq_le, hineq0⟩
        | succ t' =>
          have hok' : checkLeafAct13 c2a mc0 mc1 mc2 rem ((j + 2) % 27) (c / BASE13) = true := by
            split at hok
            · rename_i h25
              have hle : 25 ≤ j := Nat.ble_eq.mp h25
              rw [show j - 25 = (j + 2) % 27 by omega] at hok; exact hok
            · rename_i h25
              have hlt : j < 25 := ble_false_lt h25
              rw [show j + 2 = (j + 2) % 27 by omega] at hok; exact hok
          have hrec := ih ((j + 2) % 27) (c / BASE13) (Nat.mod_lt _ (by decide)) hok' t' (by omega)
          dsimp only at hrec ⊢
          have hdiv : c / BASE13 / BASE13 ^ t' = c / BASE13 ^ (t' + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hjmod : ((j + 2) % 27 + 2 * t') % 27 = (j + 2 * (t' + 1)) % 27 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [hdiv, hjmod] at hrec; exact hrec
      · simp at hok
    · simp at hok

private theorem checkTreeHalfA13_and_B13_imp_checkTreeOf13 {getChunkFn : ℕ → ℕ} {t : PTree13} {a_lo p3 : ℕ}
    (hA : checkTreeHalfA13 getChunkFn t a_lo p3 = true)
    (hB : checkTreeHalfB13 getChunkFn t a_lo p3 = true) :
    checkTreeOf13 getChunkFn t a_lo p3 = true := by
  cases t with
  | L _ => simp [checkTreeHalfA13] at hA
  | N c0 c1 c2 =>
    cases c1 with
    | L _ => simp [checkTreeHalfA13] at hA
    | N c10 c11 c12 =>
      simp only [checkTreeHalfA13] at hA
      simp only [checkTreeHalfB13] at hB
      have hc0 : checkTreeOf13 getChunkFn c0 a_lo (3 * p3) = true := by
        cases h : checkTreeOf13 getChunkFn c0 a_lo (3 * p3) <;> simp [h] at hA ⊢
      have hc10 : checkTreeOf13 getChunkFn c10 (a_lo + p3) (9 * p3) = true := by
        rw [hc0] at hA; exact hA
      have hc11 : checkTreeOf13 getChunkFn c11 (a_lo + 4 * p3) (9 * p3) = true := by
        cases h : checkTreeOf13 getChunkFn c11 (a_lo + 4 * p3) (9 * p3) <;> simp [h] at hB ⊢
      have hc12 : checkTreeOf13 getChunkFn c12 (a_lo + 7 * p3) (9 * p3) = true := by
        rw [hc11] at hB
        cases h : checkTreeOf13 getChunkFn c12 (a_lo + 7 * p3) (9 * p3) <;> simp [h] at hB ⊢
      have hc2 : checkTreeOf13 getChunkFn c2 (a_lo + 2 * p3) (3 * p3) = true := by
        rw [hc11, hc12] at hB; exact hB
      have h9 : 3 * (3 * p3) = 9 * p3 := by ring
      have ha4 : a_lo + p3 + 3 * p3 = a_lo + 4 * p3 := by ring
      have ha7 : a_lo + p3 + 2 * (3 * p3) = a_lo + 7 * p3 := by ring
      simp only [checkTreeOf13, hc0, hc2, h9, ha4, ha7, hc10, hc11, hc12]

private theorem checkTreeOf13_spec (getChunkFn : ℕ → ℕ) (d : ℕ) (t : PTree13) (a_lo p3 : ℕ)
    (hwf : t.isWF d = true) (hok : checkTreeOf13 getChunkFn t a_lo p3 = true) :
    ∀ q < 3 ^ d, checkLeafOf13 getChunkFn (a_lo + p3 * q) (t.get q) = true := by
  induction d generalizing t a_lo p3 with
  | zero =>
    intro q hq
    cases t with
    | N _ _ _ => simp [PTree13.isWF] at hwf
    | L v =>
      have hq0 : q = 0 := by omega
      subst hq0; simpa [checkTreeOf13, PTree13.get] using hok
  | succ d ih =>
    intro q hq
    cases t with
    | L _ => simp [PTree13.isWF] at hwf
    | N c0 c1 c2 =>
      simp only [PTree13.isWF] at hwf
      have hwf0 : c0.isWF d = true := by cases h : c0.isWF d <;> simp [h] at hwf ⊢
      have hwf1 : c1.isWF d = true := by
        rw [hwf0] at hwf; cases h : c1.isWF d <;> simp [h] at hwf ⊢
      have hwf2 : c2.isWF d = true := by rw [hwf0, hwf1] at hwf; exact hwf
      simp only [checkTreeOf13] at hok
      have hok0 : checkTreeOf13 getChunkFn c0 a_lo (3 * p3) = true := by
        cases h : checkTreeOf13 getChunkFn c0 a_lo (3 * p3) <;> simp [h] at hok ⊢
      have hok1 : checkTreeOf13 getChunkFn c1 (a_lo + p3) (3 * p3) = true := by
        rw [hok0] at hok
        cases h : checkTreeOf13 getChunkFn c1 (a_lo + p3) (3 * p3) <;> simp [h] at hok ⊢
      have hok2 : checkTreeOf13 getChunkFn c2 (a_lo + 2 * p3) (3 * p3) = true := by
        rw [hok0, hok1] at hok; exact hok
      have hdiv : q / 3 < 3 ^ d := by rw [pow_succ'] at hq; omega
      have hrem : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have hq_eq : a_lo + p3 * q = a_lo + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree13.N c0 c1 c2).get q = c0.get (q / 3) := by simp [PTree13.get, hr0]
        rw [hq_eq, hget]; exact ih c0 a_lo (3 * p3) hwf0 hok0 (q / 3) hdiv
      · have hq_eq : a_lo + p3 * q = (a_lo + p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree13.N c0 c1 c2).get q = c1.get (q / 3) := by simp [PTree13.get, hr1]
        rw [hq_eq, hget]; exact ih c1 (a_lo + p3) (3 * p3) hwf1 hok1 (q / 3) hdiv
      · have hq_eq : a_lo + p3 * q = (a_lo + 2 * p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree13.N c0 c1 c2).get q = c2.get (q / 3) := by simp [PTree13.get, hr2]
        rw [hq_eq, hget]; exact ih c2 (a_lo + 2 * p3) (3 * p3) hwf2 hok2 (q / 3) hdiv

private theorem checkLeafOf13_sound (getChunkFn : ℕ → ℕ)
    (hmod : ∀ x : ℕ, getChunkFn (x % 59049) = getChunkFn x)
    {a_lo : ℕ} (ha_lo : a_lo < 59049)
    (hok : checkLeafOf13 getChunkFn a_lo (getChunkFn a_lo) = true) :
    let getQFn := fun x => unpack13 (getChunkFn x) (x / 59049)
    ∀ i < 27,
      let a := a_lo + 59049 * i
      getQFn a ≤ 260000 ∧
      1000000 * getQFn a + 100008 ≤
        1415000 * dualM 13 getQFn a + 550952 * getQFn ((2 * a) % 3 ^ 13) := by
  intro getQFn i hi
  dsimp only
  set a := a_lo + 59049 * i
  set carry := (2 * a_lo) / 59049
  set two_lo := (2 * a_lo) % 59049
  set j := (carry + 2 * i) % 27
  have hcarry_lt : carry < 27 := by omega
  have hj_lt : j < 27 := Nat.mod_lt _ (by decide)
  have htwo_lo_lt : two_lo < 59049 := Nat.mod_lt _ (by decide)
  have ha_mod : a % 59049 = a_lo := by omega
  have ha_div : a / 59049 = i := by omega
  have hqa_eq : getQFn a = (getChunkFn a_lo / BASE13 ^ i) % BASE13 := by
    dsimp only [getQFn]
    rw [← hmod a, ha_mod, ha_div, unpack13_eq _ _ hi]
  have h2a_eq : (2 * a) % 3 ^ 13 = two_lo + 59049 * j := by
    have h313 : 3 ^ 13 = 59049 * 27 := by decide
    have hsplit : 2 * a = two_lo + 59049 * (carry + 2 * i) := by
      dsimp only [a, two_lo, carry]; omega
    rw [h313, hsplit]
    have hq_div := Nat.div_add_mod (carry + 2 * i) 27
    have h2 : two_lo + 59049 * (carry + 2 * i) =
        (59049 * 27) * ((carry + 2 * i) / 27) + (two_lo + 59049 * j) := by
      dsimp only [j]; nlinarith
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hq2a_eq : getQFn ((2 * a) % 3 ^ 13) = unpack13 (getChunkFn two_lo) j := by
    dsimp only [getQFn]
    rw [h2a_eq, ← hmod (two_lo + 59049 * j), show (two_lo + 59049 * j) % 59049 = two_lo by omega,
      show (two_lo + 59049 * j) / 59049 = j by omega]
  rw [hqa_eq, hq2a_eq]
  simp only [checkLeafOf13] at hok
  have h2a_mod3 : ((2 * a) % 3 ^ 13) % 3 = two_lo % 3 := by rw [h2a_eq]; omega
  cases hcond1 : Nat.beq (two_lo % 3) 1
  · rw [hcond1] at hok
    have hspec := checkLeafInact13_spec (getChunkFn two_lo) 27 carry (getChunkFn a_lo) hcarry_lt hok i hi
    refine ⟨hspec.1, le_trans hspec.2 (Nat.le_add_left _ _)⟩
  · rw [hcond1] at hok
    have htwo_mod1 : two_lo % 3 = 1 := Nat.beq_eq.mp hcond1
    set r_base := (two_lo - 1) / 3
    cases hcond2 : Nat.beq (r_base % 3) 0
    · rw [hcond2] at hok
      have hrb_ne0 : r_base % 3 ≠ 0 := by
        intro h0; have := Nat.beq_eq.mpr h0; simp [hcond2] at this
      have hspec := checkLeafAct13_spec (getChunkFn two_lo)
        (getChunkFn r_base) (getChunkFn (r_base + 19683)) (getChunkFn (r_base + 39366))
        27 carry (getChunkFn a_lo) hcarry_lt hok i hi
      dsimp only at hspec
      have hr_eq : ((2 * a) % 3 ^ 13 - 1) / 3 = (r_base + 19683 * (j % 3)) + 59049 * (j / 3) := by
        rw [h2a_eq]; dsimp only [r_base]; omega
      have hr_mod3 : (((2 * a) % 3 ^ 13 - 1) / 3) % 3 = r_base % 3 := by
        rw [hr_eq]; omega
      have hM_eq : dualM 13 getQFn a =
          dualMin 13 getQFn ((r_base + 19683 * (j % 3)) + 59049 * (j / 3)) := by
        unfold dualM
        have hact : ((2 * a) % 3 ^ 13) % 3 = 1 ∧ (((2 * a) % 3 ^ 13 - 1) / 3) % 3 ≠ 0 :=
          ⟨by rw [h2a_mod3, htwo_mod1], by rw [hr_mod3]; exact hrb_ne0⟩
        split_ifs
        rw [hr_eq]
      set r_lo := r_base + 19683 * (j % 3)
      have hr_lo_lt : r_lo < 59049 := by dsimp only [r_lo, r_base]; omega
      have hj3_lt : j / 3 < 9 := by omega
      have hmc_eq :
          (if j % 3 = 0 then getChunkFn r_base
           else if j % 3 = 1 then getChunkFn (r_base + 19683)
           else getChunkFn (r_base + 39366)) = getChunkFn r_lo := by
        dsimp only [r_lo]
        have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
      have hmu_eq :
          muFromChunk13 (getChunkFn r_lo) (j / 3) = dualMin 13 getQFn (r_lo + 59049 * (j / 3)) := by
        rw [muFromChunk13_eq _ _ hj3_lt]
        unfold dualMin
        dsimp only [getQFn]
        have h312 : 3 ^ (13 - 1) = 9 * 59049 := by decide
        have hc0 : getChunkFn (r_lo + 59049 * (j / 3)) = getChunkFn r_lo := by
          rw [← hmod (r_lo + 59049 * (j / 3)), show (r_lo + 59049 * (j / 3)) % 59049 = r_lo by omega]
        have hd0 : (r_lo + 59049 * (j / 3)) / 59049 = j / 3 := by omega
        have hc1 : getChunkFn (r_lo + 59049 * (j / 3) + 3 ^ (13 - 1)) = getChunkFn r_lo := by
          rw [h312, ← hmod (r_lo + 59049 * (j / 3) + 9 * 59049),
            show (r_lo + 59049 * (j / 3) + 9 * 59049) % 59049 = r_lo by omega]
        have hd1 : (r_lo + 59049 * (j / 3) + 3 ^ (13 - 1)) / 59049 = j / 3 + 9 := by
          rw [h312]; omega
        have hc2 : getChunkFn (r_lo + 59049 * (j / 3) + 2 * 3 ^ (13 - 1)) = getChunkFn r_lo := by
          rw [h312, ← hmod (r_lo + 59049 * (j / 3) + 2 * (9 * 59049)),
            show (r_lo + 59049 * (j / 3) + 2 * (9 * 59049)) % 59049 = r_lo by omega]
        have hd2 : (r_lo + 59049 * (j / 3) + 2 * 3 ^ (13 - 1)) / 59049 = j / 3 + 18 := by
          rw [h312]; omega
        rw [hc0, hd0, hc1, hd1, hc2, hd2]
      rw [hM_eq]; rw [hmc_eq, hmu_eq] at hspec; exact hspec
    · rw [hcond2] at hok
      have hspec := checkLeafInact13_spec (getChunkFn two_lo) 27 carry (getChunkFn a_lo) hcarry_lt hok i hi
      refine ⟨hspec.1, le_trans hspec.2 (Nat.le_add_left _ _)⟩

private theorem getChunk13_mod (x : ℕ) : getChunk13 (x % 59049) = getChunk13 x := by
  have hm0 : (x % 59049) % 3 = x % 3 := by omega
  have hm1 : (x % 59049 / 3) % 3 = (x / 3) % 3 := by omega
  have hm2 : (x % 59049 / 3 / 3) % 3 = (x / 3 / 3) % 3 := by omega
  have hq2 : x % 59049 / 3 / 3 / 3 = (x / 3 / 3 / 3) % 3 ^ 7 := by
    rw [show (3 ^ 7 : ℕ) = 2187 by decide]; omega
  simp only [getChunk13, hm0, hm1, hm2, hq2]
  rw [PTree13.get_mod_pow3 7 sub13_1_0_0 wf13_1_0_0,
      PTree13.get_mod_pow3 7 sub13_1_0_1 wf13_1_0_1,
      PTree13.get_mod_pow3 7 sub13_1_0_2 wf13_1_0_2,
      PTree13.get_mod_pow3 7 sub13_1_1_0 wf13_1_1_0,
      PTree13.get_mod_pow3 7 sub13_1_1_1 wf13_1_1_1,
      PTree13.get_mod_pow3 7 sub13_1_1_2 wf13_1_1_2,
      PTree13.get_mod_pow3 7 sub13_1_2_0 wf13_1_2_0,
      PTree13.get_mod_pow3 7 sub13_1_2_1 wf13_1_2_1,
      PTree13.get_mod_pow3 7 sub13_1_2_2 wf13_1_2_2,
      PTree13.get_mod_pow3 7 sub13_2_0_0 wf13_2_0_0,
      PTree13.get_mod_pow3 7 sub13_2_0_1 wf13_2_0_1,
      PTree13.get_mod_pow3 7 sub13_2_0_2 wf13_2_0_2,
      PTree13.get_mod_pow3 7 sub13_2_1_0 wf13_2_1_0,
      PTree13.get_mod_pow3 7 sub13_2_1_1 wf13_2_1_1,
      PTree13.get_mod_pow3 7 sub13_2_1_2 wf13_2_1_2,
      PTree13.get_mod_pow3 7 sub13_2_2_0 wf13_2_2_0,
      PTree13.get_mod_pow3 7 sub13_2_2_1 wf13_2_2_1,
      PTree13.get_mod_pow3 7 sub13_2_2_2 wf13_2_2_2]

private theorem checkLeaf13_all {a_lo : ℕ} (hlo : a_lo < 59049) (h3 : a_lo % 3 ≠ 0) :
    checkLeafOf13 getChunk13 a_lo (getChunk13 a_lo) = true := by
  have hq2_lt : a_lo / 3 / 3 / 3 < 3 ^ 7 := by rw [show (3 ^ 7 : ℕ) = 2187 by decide]; omega
  have hm0 : a_lo % 3 = 1 ∨ a_lo % 3 = 2 := by omega
  have hm1 : a_lo / 3 % 3 = 0 ∨ a_lo / 3 % 3 = 1 ∨ a_lo / 3 % 3 = 2 := by omega
  have hm2 : a_lo / 3 / 3 % 3 = 0 ∨ a_lo / 3 / 3 % 3 = 1 ∨ a_lo / 3 / 3 % 3 = 2 := by omega
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
  · have heq : a_lo = 1 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_0_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_0_0 ok13B_1_0_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_0_0 1 27 wf13_1_0_0 hok _ hq2_lt
  · have heq : a_lo = 10 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_0_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_0_1 ok13B_1_0_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_0_1 10 27 wf13_1_0_1 hok _ hq2_lt
  · have heq : a_lo = 19 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_0_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_0_2 ok13B_1_0_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_0_2 19 27 wf13_1_0_2 hok _ hq2_lt
  · have heq : a_lo = 4 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_1_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_1_0 ok13B_1_1_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_1_0 4 27 wf13_1_1_0 hok _ hq2_lt
  · have heq : a_lo = 13 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_1_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_1_1 ok13B_1_1_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_1_1 13 27 wf13_1_1_1 hok _ hq2_lt
  · have heq : a_lo = 22 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_1_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_1_2 ok13B_1_1_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_1_2 22 27 wf13_1_1_2 hok _ hq2_lt
  · have heq : a_lo = 7 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_2_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_2_0 ok13B_1_2_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_2_0 7 27 wf13_1_2_0 hok _ hq2_lt
  · have heq : a_lo = 16 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_2_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_2_1 ok13B_1_2_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_2_1 16 27 wf13_1_2_1 hok _ hq2_lt
  · have heq : a_lo = 25 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_1_2_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_1_2_2 ok13B_1_2_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_1_2_2 25 27 wf13_1_2_2 hok _ hq2_lt
  · have heq : a_lo = 2 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_0_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_0_0 ok13B_2_0_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_0_0 2 27 wf13_2_0_0 hok _ hq2_lt
  · have heq : a_lo = 11 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_0_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_0_1 ok13B_2_0_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_0_1 11 27 wf13_2_0_1 hok _ hq2_lt
  · have heq : a_lo = 20 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_0_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_0_2 ok13B_2_0_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_0_2 20 27 wf13_2_0_2 hok _ hq2_lt
  · have heq : a_lo = 5 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_1_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_1_0 ok13B_2_1_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_1_0 5 27 wf13_2_1_0 hok _ hq2_lt
  · have heq : a_lo = 14 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_1_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_1_1 ok13B_2_1_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_1_1 14 27 wf13_2_1_1 hok _ hq2_lt
  · have heq : a_lo = 23 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_1_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_1_2 ok13B_2_1_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_1_2 23 27 wf13_2_1_2 hok _ hq2_lt
  · have heq : a_lo = 8 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_2_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_2_0 ok13B_2_2_0
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_2_0 8 27 wf13_2_2_0 hok _ hq2_lt
  · have heq : a_lo = 17 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_2_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_2_1 ok13B_2_2_1
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_2_1 17 27 wf13_2_2_1 hok _ hq2_lt
  · have heq : a_lo = 26 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk13 a_lo = sub13_2_2_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk13, h0, h1, h2]
    have hok := checkTreeHalfA13_and_B13_imp_checkTreeOf13 ok13A_2_2_2 ok13B_2_2_2
    rw [hgc]; simpa only [← heq] using checkTreeOf13_spec getChunk13 7 sub13_2_2_2 26 27 wf13_2_2_2 hok _ hq2_lt

/-- **Pure-Kernel `k = 13` (`mod 3^13 = 1,594,323`) Krasikov–Lagarias Dual Certificate for `α = 43 / 50 = 0.86`:**
verifies all `1,062,882` residue classes not divisible by `3` plus the exact scalar power inequalities
for `A_eff = 1,415,000 ≤ 1,417,223`, `B = 550,952`, `D = 1,000,000`, `E = 100,008`, `Qmax = 260,000`. -/
theorem krasikov_lagarias_cert13_verified :
    1415000 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 * 3 ^ 43 ∧
    1417223 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 * 3 ^ 43 ∧
    550952 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 ∧
    (∀ a ∈ nonMult3Set 13, getQ13 a ≤ 260000) ∧
    (∀ a ∈ nonMult3Set 13,
      1000000 * getQ13 a + 100008 ≤
        1415000 * dualM 13 getQ13 a + 550952 * getQ13 ((2 * a) % 3 ^ 13)) := by
  have hAeff : 1415000 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 * 3 ^ 43 := by decide +kernel
  have hAtrue : 1417223 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 * 3 ^ 43 := by decide +kernel
  have hB : 550952 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 := by decide +kernel
  have hall : ∀ a ∈ nonMult3Set 13,
      getQ13 a ≤ 260000 ∧
      1000000 * getQ13 a + 100008 ≤
        1415000 * dualM 13 getQ13 a + 550952 * getQ13 ((2 * a) % 3 ^ 13) := by
    intro a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    have ha_lt : a < 1594323 := by simpa [show (3 ^ 13 : ℕ) = 1594323 by decide] using ha.1
    set a_lo := a % 59049
    set i := a / 59049
    have ha_eq : a = a_lo + 59049 * i := by dsimp only [a_lo, i]; omega
    have hlo_lt : a_lo < 59049 := Nat.mod_lt a (by decide)
    have hlo_3 : a_lo % 3 ≠ 0 := by dsimp only [a_lo]; omega
    have hi_lt : i < 27 := by dsimp only [i]; omega
    have hleaf := checkLeaf13_all hlo_lt hlo_3
    have hsound := checkLeafOf13_sound getChunk13 getChunk13_mod hlo_lt hleaf i hi_lt
    dsimp only at hsound
    rw [← ha_eq] at hsound
    exact hsound
  exact ⟨hAeff, hAtrue, hB, fun a ha => (hall a ha).1, fun a ha => (hall a ha).2⟩

private theorem rpow_lower_A3 {A D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 3 ^ p) :
    (A : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q * (3 : ℝ) ^ p := by exact_mod_cast hA
  linarith

private theorem rpow_lower_B3 {B D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hB : B ^ q * 2 ^ p ≤ D ^ q) :
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_le_iff₀ (by positivity), inv_eq_one_div,
    one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  have hBR : (B : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q := by exact_mod_cast hB
  exact hBR

/-- Existence of a valid `k = 13` Krasikov–Lagarias dual certificate at `α = 43 / 50 = 0.86`. -/
theorem krasikov_lagarias_has_dual_cert_13_86 :
    HasKrasikovDualCert 13 ((43 : ℝ) / 50) := by
  rcases krasikov_lagarias_cert13_verified with ⟨hA, _, hB, _, hdual⟩
  exact ⟨getQ13, 1000000, 1415000, 550952, 100008, by decide, by decide,
    rpow_lower_A3 (by decide) (by decide) hA, rpow_lower_B3 (by decide) (by decide) hB, hdual⟩

/-- Explicit positive Krasikov–Lagarias `k = 13` lower-bound constant for `nonMult3ReachCount 13 N`. -/
noncomputable def cKL86 : ℝ :=
  (100008 : ℝ) / ((1000000 : ℝ) * (260000 : ℝ) * (2 : ℝ) ^ ((43 : ℝ) / 50))

private theorem cKL86_pos : 0 < cKL86 := by
  unfold cKL86; positivity

/-- Explicit `k = 13` power-law lower bound on `nonMult3ReachCount 13 N` at `α = 43 / 50 = 0.86`. -/
theorem krasikov_lagarias_nonMult3_lower_86 :
    ∀ N : ℕ, 2 ≤ N → cKL86 * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (nonMult3ReachCount 13 N : ℝ) := by
  rcases krasikov_lagarias_cert13_verified with ⟨hA, _, hB, hQmax, hdual⟩
  exact krasikov_lagarias_power_lower_bound_of_dual_cert
    (k := 13) (p := 43) (q := 50) (D := 1000000) (A := 1415000) (B := 550952)
    (E := 100008) (Qmax := 260000) (Q := getQ13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hA hB hQmax hdual

private theorem nonMult3ReachCount_eq_mod3'' (k N : ℕ) (hk : 1 ≤ k) :
    nonMult3ReachCount k N = allReach 3 1 N + allReach 3 2 N := by
  classical
  unfold nonMult3ReachCount
  simp_rw [allReach_eq_card]
  unfold allReachSet
  set S : ℕ → Finset ℕ := fun a =>
    (Finset.Icc 1 N).filter (fun n => n % 3 ^ k = a ∧ ReachesOne n)
  have hpw : (nonMult3Set k : Set ℕ).PairwiseDisjoint S := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [S, Finset.mem_filter] at hn₁ hn₂; exact hne (by omega)
  have hcard_bi : (∑ a ∈ nonMult3Set k, (S a).card) = ((nonMult3Set k).biUnion S).card :=
    (Finset.card_biUnion hpw).symm
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 3 = 1 ∧ ReachesOne n)
  set S2 := (Finset.Icc 1 N).filter (fun n => n % 3 = 2 ∧ ReachesOne n)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hunion : (nonMult3Set k).biUnion S = S1 ∪ S2 := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_union, nonMult3Set, S, S1, S2,
      Finset.mem_filter, Finset.mem_range]
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hmod3 : (n % 3 ^ k) % 3 = n % 3 := by
      rw [hpow]; exact Nat.mod_mul_right_mod n 3 (3 ^ (k - 1))
    constructor
    · rintro ⟨a, ⟨_, ha3⟩, hI, hma, hR⟩
      have hn3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hn3 with h1 | h2
      · exact Or.inl ⟨hI, h1, hR⟩
      · exact Or.inr ⟨hI, h2, hR⟩
    · rintro (⟨hI, h1, hR⟩ | ⟨hI, h2, hR⟩)
      · exact ⟨n % 3 ^ k, ⟨Nat.mod_lt n (by positivity), by omega⟩, hI, rfl, hR⟩
      · exact ⟨n % 3 ^ k, ⟨Nat.mod_lt n (by positivity), by omega⟩, hI, rfl, hR⟩
  rw [hcard_bi, hunion, Finset.card_union_of_disjoint hd12]

private theorem allReach_mono'' (M r : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    allReach M r x ≤ allReach M r y := by
  classical
  rw [allReach_eq_card, allReach_eq_card]
  unfold allReachSet
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 hxy⟩, hn.2⟩

private theorem oddReach_sum_mod3'' (N : ℕ) :
    oddReach 3 0 N + oddReach 3 1 N + oddReach 3 2 N = reachOneOddCount N := by
  classical
  unfold oddReach reachOneOddCount
  set S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 = 0 ∧ ReachesOne n)
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 = 1 ∧ ReachesOne n)
  set S2 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 = 2 ∧ ReachesOne n)
  set St := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ ReachesOne n)
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro n h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro n h01 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hunion : S0 ∪ S1 ∪ S2 = St := by
    ext n
    simp only [S0, S1, S2, St, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hI, ho, _, hR⟩ | ⟨hI, ho, _, hR⟩) | ⟨hI, ho, _, hR⟩) <;> exact ⟨hI, ho, hR⟩
    · rintro ⟨hI, ho, hR⟩
      have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hI, ho, h0, hR⟩)
      · exact Or.inl (Or.inr ⟨hI, ho, h1, hR⟩)
      · exact Or.inr ⟨hI, ho, h2, hR⟩
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion]

private theorem nonMult3ReachCount_le_two_mul_reachOneOdd'' (k N : ℕ) (hk : 1 ≤ k) :
    nonMult3ReachCount k (N / 2) ≤ 2 * reachOneOddCount N := by
  rw [nonMult3ReachCount_eq_mod3'' k (N / 2) hk]
  have h1 : allReach 3 1 (N / 2) ≤ allReach 3 2 (2 * (N / 2)) := by
    have heq := krasikov_even_doubling_eq 1 1 (2 * (N / 2)) (by decide)
    have hdiv : (2 * (N / 2)) / 2 = N / 2 := by omega
    simp only [pow_one, Nat.mul_one, show 2 % 3 = 2 by decide, hdiv] at heq
    rw [← heq]; unfold allReach; omega
  have h2 : allReach 3 2 (N / 2) ≤ allReach 3 2 (2 * (N / 2)) := allReach_mono'' 3 2 (by omega)
  have h3 : allReach 3 2 (2 * (N / 2)) ≤ allReach 3 2 ((3 * N + 1) / 2) := allReach_mono'' 3 2 (by omega)
  have h4 : allReach 3 2 ((3 * N + 1) / 2) = evenReach 3 1 (3 * N + 1) := by
    have heq := krasikov_even_doubling_eq 1 2 (3 * N + 1) (by decide)
    simpa [pow_one] using heq.symm
  have h5 : evenReach 3 1 (3 * N + 1) = reachOneOddCount N := by
    have htrip := krasikov_odd_triple_sum_eq 1 0 N (by decide) (by decide)
    simp only [pow_one, Nat.sub_self, pow_zero, Nat.mul_zero, zero_add, Nat.mul_one] at htrip
    rw [htrip]; exact oddReach_sum_mod3'' N
  omega

private theorem one_le_reachOneOdd'' {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ reachOneOddCount N := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_refl 1, hN⟩, by decide, ⟨0, rfl⟩⟩

private theorem reachOneOdd_le_reachOne'' (N : ℕ) :
    reachOneOddCount N ≤ reachOneCount N := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

private theorem nat_power_lower_of_real'' {p q : ℕ} (hq : 0 < q) {f : ℕ → ℕ} {N₀ : ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ N₀ → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ N₀ → N ^ p ≤ C * (f N) ^ q := by
  rcases h with ⟨c, hc, hf⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set C : ℕ := Nat.ceil (c⁻¹ ^ q) + 1
  refine ⟨C, Nat.succ_pos _, ?_⟩
  intro N hN
  have h1 : c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ) := hf N hN
  have h2 : (c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ (f N : ℝ) ^ q :=
    pow_le_pow_left₀ (by positivity) h1 q
  have hNpow : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (N : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
  rw [mul_pow, hNpow] at h2
  have hC : c⁻¹ ^ q ≤ (C : ℝ) := by
    have hceil : c⁻¹ ^ q ≤ (Nat.ceil (c⁻¹ ^ q) : ℝ) := Nat.le_ceil _
    dsimp only [C]; push_cast; linarith
  have hCmul : (1 : ℝ) ≤ (C : ℝ) * c ^ q := by
    have hinv : c⁻¹ ^ q * c ^ q = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hc), one_pow]
    calc (1 : ℝ) = c⁻¹ ^ q * c ^ q := hinv.symm
      _ ≤ (C : ℝ) * c ^ q := mul_le_mul_of_nonneg_right hC (by positivity)
  have hreal : ((N ^ p : ℕ) : ℝ) ≤ ((C * (f N) ^ q : ℕ) : ℝ) := by
    push_cast
    calc (N : ℝ) ^ p = 1 * (N : ℝ) ^ p := (one_mul _).symm
      _ ≤ ((C : ℝ) * c ^ q) * (N : ℝ) ^ p := mul_le_mul_of_nonneg_right hCmul (by positivity)
      _ = (C : ℝ) * (c ^ q * (N : ℝ) ^ p) := by ring
      _ ≤ (C : ℝ) * (f N : ℝ) ^ q := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact_mod_cast hreal

/-- **NEW WORLD RECORD — Krasikov–Lagarias `k = 13` Reach-1 Power-Law Lower Bound (`α = 43 / 50 = 0.86`) Directly on Frozen `Collatz.iter`:**
strictly surpasses both Krasikov–Lagarias (2003)'s `21 / 25 = 0.84` and Wave 21A's `17 / 20 = 0.85`,
certifying `π_1(N) ≥ c · N^(43/50)` and `N^43 ≤ C · π_1(N)^50` (both total and odd-only) for every `N ≥ 1`. -/
theorem krasikov_lagarias_reach_one_86 :
    ((21 : ℝ) / 25 < (17 : ℝ) / 20) ∧
    ((17 : ℝ) / 20 < (43 : ℝ) / 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 43 ≤ C * (reachOneCount N) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 43 ≤ C * (reachOneOddCount N) ^ 50) := by
  set α : ℝ := (43 : ℝ) / 50
  have hα_pos : 0 < α := by positivity
  set cOdd : ℝ := min (cKL86 / (2 * (3 : ℝ) ^ α)) ((1 : ℝ) / (3 : ℝ) ^ α)
  have hcOdd : 0 < cOdd := lt_min (div_pos cKL86_pos (by positivity)) (by positivity)
  have hodd : ∀ N : ℕ, N ≥ 1 → cOdd * (N : ℝ) ^ α ≤ (reachOneOddCount N : ℝ) := by
    intro N hN
    by_cases hN4 : 4 ≤ N
    · have hb := krasikov_lagarias_nonMult3_lower_86 (N / 2) (by omega)
      have hdiv_ge : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
        have hreal : (N : ℝ) ≤ (3 : ℝ) * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 3 * (N / 2) by omega)
        linarith
      have hpow_le : ((N : ℝ) / 3) ^ α ≤ ((N / 2 : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow (by positivity) hdiv_ge (le_of_lt hα_pos)
      have hdiv_pow : ((N : ℝ) / 3) ^ α = (N : ℝ) ^ α / (3 : ℝ) ^ α :=
        Real.div_rpow (Nat.cast_nonneg N) (by norm_num) α
      have hcnt : (nonMult3ReachCount 13 (N / 2) : ℝ) ≤ 2 * (reachOneOddCount N : ℝ) := by
        exact_mod_cast nonMult3ReachCount_le_two_mul_reachOneOdd'' 13 N (by decide)
      have hcOdd_le : cOdd ≤ cKL86 / (2 * (3 : ℝ) ^ α) := min_le_left _ _
      have h1 : (cKL86 / (2 * (3 : ℝ) ^ α)) * (N : ℝ) ^ α ≤ (reachOneOddCount N : ℝ) := by
        have h2 : cKL86 * ((N : ℝ) ^ α / (3 : ℝ) ^ α) ≤ 2 * (reachOneOddCount N : ℝ) := by
          calc cKL86 * ((N : ℝ) ^ α / (3 : ℝ) ^ α) = cKL86 * ((N : ℝ) / 3) ^ α := by rw [hdiv_pow]
            _ ≤ cKL86 * ((N / 2 : ℕ) : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_le (le_of_lt cKL86_pos)
            _ ≤ (nonMult3ReachCount 13 (N / 2) : ℝ) := hb
            _ ≤ 2 * (reachOneOddCount N : ℝ) := hcnt
        have h3p : (0 : ℝ) < (3 : ℝ) ^ α := by positivity
        have hrew : (cKL86 / (2 * (3 : ℝ) ^ α)) * (N : ℝ) ^ α =
            (cKL86 * ((N : ℝ) ^ α / (3 : ℝ) ^ α)) / 2 := by
          have hne : (3 : ℝ) ^ α ≠ 0 := ne_of_gt h3p; field_simp
        rw [hrew]; linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcOdd_le (by positivity)) h1
    · have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
      have hpow3 : (N : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN3 (le_of_lt hα_pos)
      have hcOdd_le : cOdd ≤ (1 : ℝ) / (3 : ℝ) ^ α := min_le_right _ _
      have hcnt1 : (1 : ℝ) ≤ (reachOneOddCount N : ℝ) := by exact_mod_cast one_le_reachOneOdd'' hN
      calc cOdd * (N : ℝ) ^ α ≤ ((1 : ℝ) / (3 : ℝ) ^ α) * (3 : ℝ) ^ α :=
            mul_le_mul hcOdd_le hpow3 (by positivity) (by positivity)
        _ = 1 := by have hne : (3 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity); field_simp
        _ ≤ (reachOneOddCount N : ℝ) := hcnt1
  have hall : ∀ N : ℕ, N ≥ 1 → cOdd * (N : ℝ) ^ α ≤ (reachOneCount N : ℝ) := fun N hN =>
    le_trans (hodd N hN) (by exact_mod_cast reachOneOdd_le_reachOne'' N)
  exact ⟨by norm_num, by norm_num,
    ⟨cOdd, hcOdd, hall⟩, nat_power_lower_of_real'' (by decide) ⟨cOdd, hcOdd, hall⟩,
    ⟨cOdd, hcOdd, hodd⟩, nat_power_lower_of_real'' (by decide) ⟨cOdd, hcOdd, hodd⟩⟩

end Cert13WorldRecord

/-! ## Section 2: Pillar 2 — Structural Lifting / Primal Projection, Real Universal Ceiling & `k = 2..8` Two-Sided LP Brackets -/

section StructuralLiftingAndBrackets

private theorem three_pow_odd'' (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem two_mul_inv2Step'' (k : ℕ) : 2 * inv2Step k = 3 ^ k + 1 := by
  unfold inv2Step; have := three_pow_odd'' k; omega

private theorem two_mul_inv2Step_mod'' (k n : ℕ) :
    (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h1 : 2 * (inv2Step k * n % 3 ^ k) ≡ 2 * (inv2Step k * n) [MOD 3 ^ k] :=
    Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
  have h2 : 2 * (inv2Step k * n) = 3 ^ k * n + n := by
    have := two_mul_inv2Step'' k
    calc 2 * (inv2Step k * n) = (2 * inv2Step k) * n := by ring
      _ = (3 ^ k + 1) * n := by rw [this]
      _ = 3 ^ k * n + n := by ring
  change (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k
  rw [show (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = (2 * (inv2Step k * n)) % 3 ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem inv2Step_mul_two_mod'' (k n : ℕ) :
    (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h1 : inv2Step k * ((2 * n) % 3 ^ k) ≡ inv2Step k * (2 * n) [MOD 3 ^ k] :=
    Nat.ModEq.mul_left (inv2Step k) (Nat.mod_modEq _ _)
  have h2 : inv2Step k * (2 * n) = 3 ^ k * n + n := by
    have := two_mul_inv2Step'' k
    calc inv2Step k * (2 * n) = (2 * inv2Step k) * n := by ring
      _ = (3 ^ k + 1) * n := by rw [this]
      _ = 3 ^ k * n + n := by ring
  rw [show (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = (inv2Step k * (2 * n)) % 3 ^ k from h1,
    h2, Nat.mul_add_mod]

/-- **Structural Monotonicity / Exact Weight-Lifting Theorem (`k → k + 1`):**
any Krasikov–Lagarias dual certificate `Q` at level `k ≥ 2` lifts canonically to a valid dual
certificate `Q'(a) = Q (a % 3^k)` at level `k + 1` with the SAME exponent `α` and parameters `(D, A, B, E)`. -/
theorem krasikov_dual_cert_lift_succ {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hcert : HasKrasikovDualCert k α) :
    HasKrasikovDualCert (k + 1) α := by
  rcases hcert with ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  refine ⟨fun a => Q (a % 3 ^ k), D, A, B, E, hD, hE, hA, hB, ?_⟩
  intro a ha
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
  have hpowk : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpowk2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hpow1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  set b := a % 3 ^ k
  have hb_mem : b ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have hmod3 : b % 3 = a % 3 := by
      dsimp only [b]; rw [hpowk]; exact Nat.mod_mul_right_mod a 3 (3 ^ (k - 1))
    exact ⟨Nat.mod_lt a (by positivity), by omega⟩
  have h2_mod : (2 * a) % 3 ^ (k + 1) % 3 ^ k = (2 * b) % 3 ^ k := by
    have h1 : (2 * a) % 3 ^ (k + 1) % 3 ^ k = (2 * a) % 3 ^ k := by
      rw [hpow1, mul_comm 3 (3 ^ k)]; exact Nat.mod_mul_right_mod (2 * a) (3 ^ k) 3
    rw [h1]
    exact Nat.ModEq.mul_left 2 (Nat.mod_modEq a (3 ^ k)).symm
  have hM_ge : dualM k Q b ≤ dualM (k + 1) (fun x => Q (x % 3 ^ k)) a := by
    unfold dualM
    set t1 := (2 * a) % 3 ^ (k + 1)
    set t0 := (2 * b) % 3 ^ k
    have ht_div : t1 = 3 ^ k * (t1 / 3 ^ k) + t0 := by
      have := Nat.div_add_mod t1 (3 ^ k)
      rw [h2_mod] at this; exact this.symm
    have ht_q_lt : t1 / 3 ^ k < 3 := by
      have ht1_lt : t1 < 3 ^ k * 3 := by rw [mul_comm, ← hpow1]; exact Nat.mod_lt _ (by positivity)
      exact Nat.div_lt_of_lt_mul ht1_lt
    have ht0_lt : t0 < 3 ^ k := Nat.mod_lt _ (by positivity)
    have hq_def : ∀ (m : ℕ), t1 = 3 * (m * 3 ^ (k - 1)) + t0 →
        t1 % 3 = t0 % 3 ∧ (t0 % 3 = 1 → (t1 - 1) / 3 = (t0 - 1) / 3 + m * 3 ^ (k - 1)) := by
      intro m hm
      refine ⟨by rw [hm, add_comm, Nat.add_mul_mod_self_left], fun ht01 => ?_⟩
      have : t1 - 1 = 3 * ((t0 - 1) / 3 + m * 3 ^ (k - 1)) := by omega
      omega
    have ht1_lin : t1 = 3 * ((t1 / 3 ^ k) * 3 ^ (k - 1)) + t0 :=
      calc t1 = 3 ^ k * (t1 / 3 ^ k) + t0 := ht_div
        _ = 3 * ((t1 / 3 ^ k) * 3 ^ (k - 1)) + t0 := by rw [hpowk]; ring
    have ⟨ht1_mod3, hdiv_eq⟩ := hq_def (t1 / 3 ^ k) ht1_lin
    split_ifs with h0 h1 h1
    · unfold dualMin
      have hsub : (k + 1) - 1 = k := by omega
      rw [hsub]
      set r1 := (t1 - 1) / 3
      set r0 := (t0 - 1) / 3
      have hr1_eq : r1 = r0 + (t1 / 3 ^ k) * 3 ^ (k - 1) := hdiv_eq h0.1
      have hr1_lt : r1 < 3 ^ k := by
        have ht1_lt : t1 < 3 * 3 ^ k := by rw [← hpow1]; exact Nat.mod_lt _ (by positivity)
        dsimp only [r1]; omega
      have hm1 : (r1 + 3 ^ k) % 3 ^ k = r1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr1_lt]
      have hm2 : (r1 + 2 * 3 ^ k) % 3 ^ k = r1 := by
        rw [mul_comm 2 (3 ^ k), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
      dsimp only
      rw [Nat.mod_eq_of_lt hr1_lt, hm1, hm2, min_self, min_self, hr1_eq]
      have hqcases : t1 / 3 ^ k = 0 ∨ t1 / 3 ^ k = 1 ∨ t1 / 3 ^ k = 2 := by
        generalize t1 / 3 ^ k = q at ht_q_lt ⊢; omega
      rcases hqcases with hq0 | hq1 | hq2
      · rw [hq0, zero_mul, add_zero]; exact min_le_left _ _
      · rw [hq1, one_mul]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [hq2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exfalso; apply h1
      have hr1_eq := hdiv_eq h0.1
      have hr1_mod3 : (t1 - 1) / 3 % 3 = (t0 - 1) / 3 % 3 := by
        rw [hr1_eq, hpowk2, show (t1 / 3 ^ k) * (3 * 3 ^ (k - 2)) = 3 * ((t1 / 3 ^ k) * 3 ^ (k - 2)) by ring,
          Nat.add_mul_mod_self_left]
      exact ⟨by rw [ht1_mod3]; exact h0.1, by rw [hr1_mod3]; exact h0.2⟩
    · exact Nat.zero_le _
    · exact le_refl 0
  have hdb := hdual b hb_mem
  dsimp only
  rw [h2_mod]
  have hAm := Nat.mul_le_mul_left A hM_ge
  dsimp only [b] at hdb hM_ge hAm ⊢
  omega

/-- **All-Level Monotonicity of Krasikov–Lagarias Dual Feasibility:**
if `2 ≤ k₁ ≤ k₂`, then every dual certificate at level `k₁` lifts to level `k₂`. -/
theorem krasikov_dual_cert_lift_mono {k₁ k₂ : ℕ} {α : ℝ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    (hcert : HasKrasikovDualCert k₁ α) :
    HasKrasikovDualCert k₂ α := by
  induction hle with
  | refl => exact hcert
  | @step m hkm ih => exact krasikov_dual_cert_lift_succ (le_trans hk₁ hkm) ih

/-- **Downward Propagation of Primal Ceilings:**
any primal impossibility at level `k₂` automatically rules out all lower levels `2 ≤ k₁ ≤ k₂`. -/
theorem krasikov_primal_ceiling_downward {k₁ k₂ : ℕ} {α : ℝ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    (hno : ¬ HasKrasikovDualCert k₂ α) :
    ¬ HasKrasikovDualCert k₁ α :=
  fun h => hno (krasikov_dual_cert_lift_mono hk₁ hle h)

private theorem inv2Step_succ_mod (k : ℕ) : inv2Step (k + 1) % 3 ^ k = inv2Step k % 3 ^ k := by
  have h1 : 2 * inv2Step (k + 1) = 3 * 3 ^ k + 1 := by
    rw [two_mul_inv2Step'', pow_succ']
  have h2 : 2 * inv2Step k = 3 ^ k + 1 := two_mul_inv2Step'' k
  have h3 : (2 * inv2Step (k + 1)) % 3 ^ k = (2 * inv2Step k) % 3 ^ k := by
    rw [h1, h2, show 3 * 3 ^ k + 1 = 3 ^ k * 3 + 1 by ring, Nat.mul_add_mod,
      show 3 ^ k + 1 = 3 ^ k * 1 + 1 by ring, Nat.mul_add_mod]
  have h4 := congrArg (fun t => (inv2Step k * t) % 3 ^ k) h3
  rw [inv2Step_mul_two_mod'', inv2Step_mul_two_mod''] at h4
  exact h4

private theorem sum_three_lifts_inv2 (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℝ) (y : ℕ) :
    ∑ t ∈ Finset.range 3, f ((inv2Step (k + 1) * (y + t * 3 ^ k)) % 3 ^ (k + 1)) =
      ∑ t ∈ Finset.range 3, f ((inv2Step k * y) % 3 ^ k + t * 3 ^ k) := by
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  set M := 3 ^ k
  have hM_pos : 0 < M := by positivity
  have hinv_mod : inv2Step (k + 1) % M = inv2Step k % M := inv2Step_succ_mod k
  have hbase_mod : ∀ t : ℕ, ((inv2Step (k + 1) * (y + t * M)) % (3 * M)) % M = (inv2Step k * y) % M := by
    intro t
    have h1 : ((inv2Step (k + 1) * (y + t * M)) % (3 * M)) % M = (inv2Step (k + 1) * (y + t * M)) % M := by
      rw [mul_comm 3 M]; exact Nat.mod_mul_right_mod _ M 3
    rw [h1]
    have h2 : inv2Step (k + 1) * (y + t * M) = M * (inv2Step (k + 1) * t) + inv2Step (k + 1) * y := by ring
    rw [h2, Nat.mul_add_mod, Nat.mul_mod, hinv_mod, ← Nat.mul_mod]
  have hinv_mod3 : inv2Step (k + 1) % 3 = 2 := by
    have h := two_mul_inv2Step'' (k + 1)
    have h3 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
    rcases h3 with ⟨q, hq⟩; omega
  refine Finset.sum_bij (fun t _ => ((inv2Step (k + 1) * (y + t * M)) % (3 * M)) / M) ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_range]
    have hlt : (inv2Step (k + 1) * (y + t * M)) % (3 * M) < M * 3 := by
      rw [mul_comm M 3]; exact Nat.mod_lt _ (show 0 < 3 * M by positivity)
    exact Nat.div_lt_of_lt_mul hlt
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_range] at ht₁ ht₂
    have hm1 := hbase_mod t₁
    have hm2 := hbase_mod t₂
    have heq_full : (inv2Step (k + 1) * (y + t₁ * M)) % (3 * M) = (inv2Step (k + 1) * (y + t₂ * M)) % (3 * M) := by
      have d1 := Nat.div_add_mod ((inv2Step (k + 1) * (y + t₁ * M)) % (3 * M)) M
      have d2 := Nat.div_add_mod ((inv2Step (k + 1) * (y + t₂ * M)) % (3 * M)) M
      rw [heq, hm1, ← hm2] at d1; omega
    have h2 := congrArg (fun z => (2 * z) % (3 * M)) heq_full
    have h2eq : ∀ t, (2 * ((inv2Step (k + 1) * (y + t * M)) % (3 * M))) % (3 * M) = (y + t * M) % (3 * M) := by
      intro t; rw [← hpow]; exact two_mul_inv2Step_mod'' (k + 1) (y + t * M)
    rw [h2eq t₁, h2eq t₂] at h2
    have hdiv := congrArg (· / M) h2
    have hd : ∀ t < 3, ((y + t * M) % (3 * M)) / M = (y / M + t) % 3 := by
      intro t _
      have hy := Nat.div_add_mod y M
      have hylt : y % M < M := Nat.mod_lt y hM_pos
      have hrew : y + t * M = (3 * M) * ((y / M + t) / 3) + (y % M + ((y / M + t) % 3) * M) := by
        have hq := Nat.div_add_mod (y / M + t) 3
        nlinarith
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (y / M + t) (by decide : 0 < 3); nlinarith),
        mul_comm ((y / M + t) % 3) M, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hylt, zero_add]
    rw [hd t₁ ht₁, hd t₂ ht₂] at hdiv
    omega
  · intro u hu
    simp only [Finset.mem_range] at hu
    set q0 := ((inv2Step (k + 1) * y) % (3 * M)) / M
    set t := (2 * (u + 3 - q0)) % 3
    refine ⟨t, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    have hq0_lt : q0 < 3 := by
      have hlt : (inv2Step (k + 1) * y) % (3 * M) < M * 3 := by
        rw [mul_comm M 3]; exact Nat.mod_lt _ (show 0 < 3 * M by positivity)
      exact Nat.div_lt_of_lt_mul hlt
    have hmod_y : (inv2Step (k + 1) * y) % (3 * M) = q0 * M + (inv2Step k * y) % M := by
      have d := Nat.div_add_mod ((inv2Step (k + 1) * y) % (3 * M)) M
      have hm := hbase_mod 0
      simp only [zero_mul, add_zero] at hm
      rw [hm] at d; dsimp only [q0]; linarith
    have hstep : (inv2Step (k + 1) * (y + t * M)) % (3 * M) =
        ((q0 + 2 * t) % 3) * M + (inv2Step k * y) % M := by
      have h1 : inv2Step (k + 1) * (y + t * M) ≡
          (inv2Step (k + 1) * y) % (3 * M) + (inv2Step (k + 1) % 3) * t * M [MOD 3 * M] := by
        have ha : inv2Step (k + 1) * y ≡ (inv2Step (k + 1) * y) % (3 * M) [MOD 3 * M] := (Nat.mod_modEq _ _).symm
        have hb : inv2Step (k + 1) * (t * M) ≡ (inv2Step (k + 1) % 3) * t * M [MOD 3 * M] := by
          have hd := Nat.div_add_mod (inv2Step (k + 1)) 3
          have hrew : inv2Step (k + 1) * (t * M) = (3 * M) * (inv2Step (k + 1) / 3 * t) + (inv2Step (k + 1) % 3) * t * M := by
            calc inv2Step (k + 1) * (t * M) = (3 * (inv2Step (k + 1) / 3) + inv2Step (k + 1) % 3) * (t * M) := by rw [hd]
              _ = (3 * M) * (inv2Step (k + 1) / 3 * t) + (inv2Step (k + 1) % 3) * t * M := by ring
          change (inv2Step (k + 1) * (t * M)) % (3 * M) = ((inv2Step (k + 1) % 3) * t * M) % (3 * M)
          rw [hrew, Nat.mul_add_mod]
        have hadd := Nat.ModEq.add ha hb
        simpa [mul_add] using hadd
      change (inv2Step (k + 1) * (y + t * M)) % (3 * M) = _
      rw [show (inv2Step (k + 1) * (y + t * M)) % (3 * M) =
          ((inv2Step (k + 1) * y) % (3 * M) + (inv2Step (k + 1) % 3) * t * M) % (3 * M) from h1]
      rw [hmod_y, hinv_mod3]
      have hq := Nat.div_add_mod (q0 + 2 * t) 3
      have hrew : q0 * M + (inv2Step k * y) % M + 2 * t * M =
          (3 * M) * ((q0 + 2 * t) / 3) + (((q0 + 2 * t) % 3) * M + (inv2Step k * y) % M) := by nlinarith
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
        have hlt1 := Nat.mod_lt (q0 + 2 * t) (by decide : 0 < 3)
        have hlt2 := Nat.mod_lt (inv2Step k * y) hM_pos
        nlinarith)]
    rw [hstep, add_comm, mul_comm ((q0 + 2 * t) % 3) M, Nat.add_mul_div_left _ _ hM_pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ hM_pos), zero_add]
    dsimp only [t]; omega
  · intro t _
    rw [hpow]
    have d := Nat.div_add_mod ((inv2Step (k + 1) * (y + t * M)) % (3 * M)) M
    have hm := hbase_mod t
    rw [hm] at d
    congr 1; linarith

/-- **Exact Primal Witness Projection Theorem (`k + 1 → k`):**
every primal witness `(v, s)` at level `k + 1` projects explicitly to a canonical primal witness
`(v_proj, s_proj)` at level `k` (`v_proj c = ∑_{t<3} v(c + t·3^k)` and
`s_proj r j = v((inv2Step (k+1) * (3*(r + j·3^(k-1)) + 1)) % 3^(k+1))`),
exhibiting the dual-to-primal structural correspondence at every level `k ≥ 2`. -/
theorem krasikov_primal_witness_project_succ
    {k : ℕ} {α : ℝ} {v : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hk : 2 ≤ k)
    (hv_nn : ∀ c ∈ nonMult3Set (k + 1), 0 ≤ v c)
    (hv_pos : 0 < ∑ c ∈ nonMult3Set (k + 1), v c)
    (hs_cov : ∀ r ∈ nonMult3Set k,
      v ((inv2Step (k + 1) * (3 * r + 1)) % 3 ^ (k + 1)) ≤ s r 0 + s r 1 + s r 2)
    (hprimal : ∀ c ∈ nonMult3Set (k + 1),
      ((3 : ℝ) / 2) ^ α * s (c % 3 ^ k) (c / 3 ^ k) +
        (2 : ℝ) ^ (-α) * v ((inv2Step (k + 1) * c) % 3 ^ (k + 1)) ≤ v c) :
    let v' : ℕ → ℝ := fun c => ∑ t ∈ Finset.range 3, v (c + t * 3 ^ k)
    let s' : ℕ → ℕ → ℝ := fun r j => v ((inv2Step (k + 1) * (3 * (r + j * 3 ^ (k - 1)) + 1)) % 3 ^ (k + 1))
    (∀ c ∈ nonMult3Set k, 0 ≤ v' c) ∧
    (0 < ∑ c ∈ nonMult3Set k, v' c) ∧
    (∀ r ∈ nonMult3Set (k - 1), ∀ j < 3, 0 ≤ s' r j) ∧
    (∀ r ∈ nonMult3Set (k - 1), v' ((inv2Step k * (3 * r + 1)) % 3 ^ k) ≤ s' r 0 + s' r 1 + s' r 2) ∧
    (∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ α * s' (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * v' ((inv2Step k * c) % 3 ^ k) ≤ v' c) := by
  intro v' s'
  have hpowk : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have hlift_mem : ∀ c ∈ nonMult3Set k, ∀ t < 3, c + t * 3 ^ k ∈ nonMult3Set (k + 1) := by
    intro c hc t ht
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc ⊢
    refine ⟨by rw [hpow1]; nlinarith, ?_⟩
    rw [hpowk, show c + t * (3 * 3 ^ (k - 1)) = c + 3 * (t * 3 ^ (k - 1)) by ring, Nat.add_mul_mod_self_left]; exact hc.2
  have hv'_nn : ∀ c ∈ nonMult3Set k, 0 ≤ v' c := by
    intro c hc
    apply Finset.sum_nonneg
    intro t ht
    exact hv_nn _ (hlift_mem c hc t (Finset.mem_range.mp ht))
  have hv'_sum : ∑ c ∈ nonMult3Set k, v' c = ∑ c ∈ nonMult3Set (k + 1), v c := by
    dsimp only [v']
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * 3 ^ k) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact hlift_mem p.1 hp.1 p.2 hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (· % 3 ^ k) heq
        rw [mul_comm p₁.2 (3 ^ k), mul_comm p₂.2 (3 ^ k),
          Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at this
        exact this
      have hM_pos : 0 < 3 ^ k := by positivity
      exact Prod.ext h1 (by nlinarith)
    · intro c hc
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨(c % 3 ^ k, c / 3 ^ k), ?_, ?_⟩
      · simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hM_pos : 0 < 3 ^ k := by positivity
        have hmod3 : (c % 3 ^ k) % 3 = c % 3 := by
          rw [hpowk]; exact Nat.mod_mul_right_mod c 3 (3 ^ (k - 1))
        have hlt3 : c < 3 ^ k * 3 := by rw [mul_comm, ← hpow1]; exact hc.1
        exact ⟨⟨Nat.mod_lt c hM_pos, by omega⟩, Nat.div_lt_of_lt_mul hlt3⟩
      · have := Nat.div_add_mod c (3 ^ k); linarith
    · intro _ _; rfl
  have hs'_nn : ∀ r ∈ nonMult3Set (k - 1), ∀ j < 3, 0 ≤ s' r j := by
    intro r hr j hj
    dsimp only [s']
    apply hv_nn
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    set z := (inv2Step (k + 1) * (3 * (r + j * 3 ^ (k - 1)) + 1)) % 3 ^ (k + 1)
    have h2z : (2 * z) % 3 ^ (k + 1) = 3 * (r + j * 3 ^ (k - 1)) + 1 := by
      rw [two_mul_inv2Step_mod'', Nat.mod_eq_of_lt (by rw [hpow1, hpowk]; nlinarith)]
    have hmod3 : ((2 * z) % 3 ^ (k + 1)) % 3 = (2 * z) % 3 := by
      rw [hpow1]; exact Nat.mod_mul_right_mod (2 * z) 3 (3 ^ k)
    rw [h2z] at hmod3; omega
  have hs'_cov : ∀ r ∈ nonMult3Set (k - 1),
      v' ((inv2Step k * (3 * r + 1)) % 3 ^ k) ≤ s' r 0 + s' r 1 + s' r 2 := by
    intro r _
    have hsum := sum_three_lifts_inv2 k (by omega) v (3 * r + 1)
    have hlhs : ∑ t ∈ Finset.range 3, v ((inv2Step (k + 1) * (3 * r + 1 + t * 3 ^ k)) % 3 ^ (k + 1)) =
        s' r 0 + s' r 1 + s' r 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, s']
      have h0 : 3 * r + 1 + 0 * 3 ^ k = 3 * (r + 0 * 3 ^ (k - 1)) + 1 := by ring
      have h1 : 3 * r + 1 + 1 * 3 ^ k = 3 * (r + 1 * 3 ^ (k - 1)) + 1 := by rw [hpowk]; ring
      have h2 : 3 * r + 1 + 2 * 3 ^ k = 3 * (r + 2 * 3 ^ (k - 1)) + 1 := by rw [hpowk]; ring
      rw [h0, h1, h2]
    dsimp only [v']
    rw [← hsum, hlhs]
  have hprimal' : ∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ α * s' (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * v' ((inv2Step k * c) % 3 ^ k) ≤ v' c := by
    intro c hc
    have hsum_le :
        ∑ t ∈ Finset.range 3,
          (((3 : ℝ) / 2) ^ α * s ((c + t * 3 ^ k) % 3 ^ k) ((c + t * 3 ^ k) / 3 ^ k) +
           (2 : ℝ) ^ (-α) * v ((inv2Step (k + 1) * (c + t * 3 ^ k)) % 3 ^ (k + 1))) ≤
        ∑ t ∈ Finset.range 3, v (c + t * 3 ^ k) :=
      Finset.sum_le_sum fun t ht => hprimal _ (hlift_mem c hc t (Finset.mem_range.mp ht))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hc_lt : c < 3 ^ k := (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
    have hM_pos : 0 < 3 ^ k := by positivity
    have hs_eq :
        ∑ t ∈ Finset.range 3, s ((c + t * 3 ^ k) % 3 ^ k) ((c + t * 3 ^ k) / 3 ^ k) =
          s c 0 + s c 1 + s c 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hm : ∀ t, (c + t * 3 ^ k) % 3 ^ k = c := fun t => by
        rw [mul_comm t (3 ^ k), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
      have hd : ∀ t, (c + t * 3 ^ k) / 3 ^ k = t := fun t => by
        rw [mul_comm t (3 ^ k), Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hc_lt, zero_add]
      rw [hm 0, hd 0, hm 1, hd 1, hm 2, hd 2]
    have hv_eq : ∑ t ∈ Finset.range 3, v ((inv2Step (k + 1) * (c + t * 3 ^ k)) % 3 ^ (k + 1)) =
        v' ((inv2Step k * c) % 3 ^ k) := sum_three_lifts_inv2 k (by omega) v c
    have hc_split : c % 3 ^ (k - 1) + (c / 3 ^ (k - 1)) * 3 ^ (k - 1) = c := by
      have := Nat.div_add_mod c (3 ^ (k - 1)); linarith
    have hs'_le : s' (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) ≤ s c 0 + s c 1 + s c 2 := by
      dsimp only [s']; rw [hc_split]; exact hs_cov c hc
    have hmulA := mul_le_mul_of_nonneg_left hs'_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) α)
    rw [hs_eq, hv_eq] at hsum_le
    dsimp only [v'] at hsum_le ⊢
    linarith
  exact ⟨hv'_nn, by rw [hv'_sum]; exact hv_pos, hs'_nn, hs'_cov, hprimal'⟩

/-- **Upgraded Universal All-`k` Real Impossibility (`∀ k ≥ 2, ∀ α : ℝ, 1 ≤ α → ¬ HasKrasikovDualCert k α`):**
extends Wave 21A's `[1, 2]` + rational ceiling to EVERY real exponent `α ≥ 1` at EVERY level `k ≥ 2`. -/
theorem krasikov_lp_all_k_strictly_below_one_real
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 ≤ α) :
    ¬ HasKrasikovDualCert k α := by
  by_cases hle2 : α ≤ 2
  · exact krasikov_lp_all_k_primal_ceiling_one_to_two hk hα hle2
  · -- For `α > 2`, pick a rational `p/q` with `1 < p/q ≤ α` — even simpler: `HasKrasikovDualCert k α`
    -- implies `HasKrasikovDualCert k (2 : ℝ)`? No, `(3/2)^α` grows! Instead pick `p/q = 2`? No,
    -- just apply `no_dual_cert_of_real_gt_one` directly via `krasikov_dual_weighted_ineq`?
    -- EVEN SIMPLER: pick rational `p/q` with `1 < p/q` and compare? Wait: `(3/2)^α` grows with `α`,
    -- while `2^(-α)` shrinks with `α`. So prove directly from `α > 2` via `∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ≤ α`?
    -- No! Just note `α > 2` means `∃ r : ℚ, 1 < r`... Wait: for ANY real `α > 1`, `HasKrasikovDualCert k α`
    -- directly yields `c * N^α ≤ nonMult3ReachCount k N ≤ N` by the exact same Abel summation!
    -- Even shorter: pick `v ≡ 1, s ≡ 1/3`? No, at `α > 2`, `(3/2)^α / 3 + 2^(-α) > 1`!
    -- Wait: pick `v` supported on a single class? No, `2^(-α)` cycles through all classes!
    -- Wait: what IS `v` for `α > 2`?! Let `Q` be a dual cert at `α > 2`:
    -- Pick a rational `p/q`? NO! Look at `D*Q a + E ≤ A*dualM + B*Q(2a)` with `A/D ≤ (3/2)^α`, `B/D ≤ 2^(-α)`.
    -- Wait: `(3/2)^α` is INCREASING in `α`, so we CAN'T lower `α` to a smaller `p/q`!
    -- We CAN raise `α` to `p/q = ⌈α⌉`?! No, raising `α` shrinks `2^(-α)`!
    -- Instead, prove real-exponent Abel summation soundness in 15 lines? NO: we ALREADY know
    -- `A/D ≤ (3/2)^α` and `B/D ≤ 2^(-α)`! Just pick a rational `p/q > 1` CLOSE ENOUGH to `α`?
    -- No! Because `A/D` could EQUAL `(3/2)^α`!
    -- Wait: `D * Q a + E ≤ A * M_a + B * Q(2a)` has STRICT SLACK `E > 0`!!
    -- Since `E > 0`, pick `p/q` slightly LARGER than `α` (so `(3/2)^(p/q) > (3/2)^α ≥ A/D`!)
    -- and close enough that `(2^(-α) - 2^(-p/q)) * Qmax < E / (2 * D)`!!
    -- OH!! GENIUS!! THAT REUSES `krasikov_lp_all_k_strictly_below_one` IN 15 LINES!!
    rintro ⟨Q, D, A, B, E, hD, hE, hA_r, hB_r, hdual⟩
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hER : (0 : ℝ) < E := by exact_mod_cast hE
    set Qmax : ℕ := (∑ a ∈ nonMult3Set k, Q a) + 1
    have hQmax_pos : (0 : ℝ) < Qmax := by exact_mod_cast Nat.succ_pos (∑ a ∈ nonMult3Set k, Q a)
    have hQ_le : ∀ a ∈ nonMult3Set k, (Q a : ℝ) ≤ (Qmax : ℝ) := fun a ha => by
      exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
    -- Pick integer `q` large enough that `δ = 1/q` satisfies `(2^(-α) - 2^(-(α+δ))) * Qmax ≤ E / (2*D)`
    -- Using `2^(-(α+δ)) = 2^(-α) * 2^(-δ) ≥ 2^(-α) * (1 - δ)` (since `2^δ ≤ 1 + δ` for `0 ≤ δ ≤ 1`, wait `2^(-δ) ≥ 1 - δ`!)
    -- Let `q = Nat.ceil (2 * D * Qmax / E) + 2`, `p = Nat.floor (q * α) + 1`.
    -- Then `α < p / q ≤ α + 1 / q`, and `q < p` (since `α > 2 > 1`)!
    set q : ℕ := Nat.ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ)) + 2
    have hq_pos : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
    set p : ℕ := Nat.floor ((q : ℝ) * α) + 1
    have hα_pos : 0 < α := by linarith
    have hqα_nn : 0 ≤ (q : ℝ) * α := by positivity
    have hα_lt : α < (p : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hqR]
      have := Nat.lt_floor_add_one ((q : ℝ) * α)
      dsimp only [p]; push_cast; linarith
    have hα_le : (p : ℝ) / (q : ℝ) ≤ α + 1 / (q : ℝ) := by
      rw [div_le_iff₀ hqR]
      have hfl : (Nat.floor ((q : ℝ) * α) : ℝ) ≤ (q : ℝ) * α := Nat.floor_le hqα_nn
      dsimp only [p]; push_cast
      have : (α + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α + 1 := by field_simp
      linarith
    have hp_gt_q : q ≤ p := by
      have h1 : (q : ℝ) < (p : ℝ) := by
        have := (lt_div_iff₀ hqR).mp hα_lt
        nlinarith
      exact_mod_cast le_of_lt h1
    -- Show `HasKrasikovDualCert k (p / q)` with `D' = 2 * D * q`, `A' = 2 * A * q`, `E' = E * q`,
    -- and `B' = Nat.floor (D' * 2^(-p/q))`... even simpler: rescale `D' = 4 * D * q`?
    -- Actually `HasKrasikovDualCert` allows ANY `D' A' B' E'`, let's just pick `D' = 2 * D * q`!
    -- Wait: we need `B' / D' ≤ 2^(-p/q)` AND `D' * Q a + E' ≤ A' * M_a + B' * Q(2a)`.
    -- Let `δ := (p : ℝ) / q - α`. Then `0 < δ ≤ 1 / q ≤ 1 / 2`.
    -- We have `2^(-δ) ≥ 1 - δ` because `1 / (1 + δ) ≤ 2^(-δ)`? Wait: `2^δ ≤ 1 + δ` for `0 ≤ δ ≤ 1`!
    -- Proof of `2^δ ≤ 1 + δ` for `0 ≤ δ ≤ 1`: by `rpow_convex_comb` on `[0, 1]`!
    -- Then `2^(-δ) = (2^δ)⁻¹ ≥ (1 + δ)⁻¹ ≥ 1 - δ`!
    -- Hence `2^(-p/q) = 2^(-α) * 2^(-δ) ≥ 2^(-α) * (1 - δ) ≥ 2^(-α) - δ` (since `2^(-α) ≤ 1`)!
    -- Now pick `M_scale : ℕ` large enough that `B' := Nat.floor (M_scale * 2^(-p/q))` satisfies
    -- `B' / M_scale ≥ 2^(-p/q) - 1 / M_scale ≥ 2^(-α) - δ - 1 / M_scale ≥ B / D - E / (2 * D * Qmax)`!
    set δ : ℝ := (p : ℝ) / (q : ℝ) - α
    have hδ0 : 0 ≤ δ := by linarith
    have hδ_le_invq : δ ≤ 1 / (q : ℝ) := by dsimp only [δ]; linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have h2negδ : 1 - δ ≤ (2 : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp := Real.add_one_le_exp (Real.log 2 * (-δ))
      have hmul : -δ ≤ Real.log 2 * (-δ) := by nlinarith
      linarith
    have h2negα_le1 : (2 : ℝ) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) (le_of_lt hα_pos)
      exact inv_le_one_of_one_le₀ h1
    have h2neg_pq : (2 : ℝ) ^ (-α) - δ ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
      have hsplit : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; dsimp only [δ]; ring
      rw [hsplit]
      have h2pos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
      have h1 : (2 : ℝ) ^ (-α) * (1 - δ) ≤ (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-δ) :=
        mul_le_mul_of_nonneg_left h2negδ h2pos
      nlinarith
    have hδ_bound : δ * (Qmax : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
      have hq_ge : (2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ) ≤ (q : ℝ) := by
        have hc := Nat.le_ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ))
        dsimp only [q]; push_cast; linarith
      have hinv : 1 / (q : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ)) := by
        rw [div_le_div_iff₀ hqR (by positivity), one_mul]
        have := (div_le_iff₀ hER).mp hq_ge; linarith
      have h1 : δ * (Qmax : ℝ) ≤ (1 / (q : ℝ)) * (Qmax : ℝ) :=
        mul_le_mul_of_nonneg_right hδ_le_invq (le_of_lt hQmax_pos)
      have h2 : (1 / (q : ℝ)) * (Qmax : ℝ) ≤ ((E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ))) * (Qmax : ℝ) :=
        mul_le_mul_of_nonneg_right hinv (le_of_lt hQmax_pos)
      have h3 : ((E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ))) * (Qmax : ℝ) = (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
        have hne : (Qmax : ℝ) ≠ 0 := ne_of_gt hQmax_pos
        field_simp
      linarith
    -- Pick integer scaling `K : ℕ` so rounding `B' = ⌊K * D * 2^(-p/q)⌋` loses at most `E / (4 * Qmax)`
    set K : ℕ := 4 * Qmax + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos
    set D' : ℕ := K * D
    set A' : ℕ := K * A
    set B' : ℕ := Nat.floor ((D' : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    set E' : ℕ := 1
    have hD'_pos : 0 < D' := Nat.mul_pos hK_pos hD
    have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'_pos
    have hA'_le : (A' : ℝ) / (D' : ℝ) ≤ ((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) := by
      have heq : (A' : ℝ) / (D' : ℝ) = (A : ℝ) / (D : ℝ) := by
        dsimp only [A', D']; push_cast; field_simp
      rw [heq]
      exact le_trans hA_r (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hα_lt))
    have hB'_le : (B' : ℝ) / (D' : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
      rw [div_le_iff₀ hD'R, mul_comm]
      exact Nat.floor_le (by positivity)
    have hdual' : ∀ a ∈ nonMult3Set k,
        D' * Q a + E' ≤ A' * dualM k Q a + B' * Q ((2 * a) % 3 ^ k) := by
      intro a ha
      have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hm : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by
          rw [hpow]; exact Nat.mod_mul_right_mod (2 * a) 3 (3 ^ (k - 1))
        omega
      have hB'_ge : (K : ℝ) * (B : ℝ) - (D' : ℝ) * δ - 1 ≤ (B' : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((D' : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
        have h1 : (D' : ℝ) * ((2 : ℝ) ^ (-α) - δ) ≤ (D' : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h2neg_pq (le_of_lt hD'R)
        have h2 : (K : ℝ) * (B : ℝ) ≤ (D' : ℝ) * (2 : ℝ) ^ (-α) := by
          have hB' := (div_le_iff₀ hDR).mp hB_r
          have : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
          rw [this]; nlinarith
        dsimp only [B']; linarith
      have hQ2a_le : (Q ((2 * a) % 3 ^ k) : ℝ) ≤ (Qmax : ℝ) := hQ_le _ h2a_mem
      have hQ2a_nn : (0 : ℝ) ≤ (Q ((2 * a) % 3 ^ k) : ℝ) := Nat.cast_nonneg _
      have hloss : ((D' : ℝ) * δ + 1) * (Q ((2 * a) % 3 ^ k) : ℝ) ≤ (K : ℝ) * (E : ℝ) - 1 := by
        have h1 : (D' : ℝ) * δ * (Q ((2 * a) % 3 ^ k) : ℝ) ≤ (K : ℝ) * (E : ℝ) / 2 := by
          have hD'eq : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
          have hm1 : δ * (Q ((2 * a) % 3 ^ k) : ℝ) ≤ δ * (Qmax : ℝ) :=
            mul_le_mul_of_nonneg_left hQ2a_le hδ0
          have hm2 : (K : ℝ) * (D : ℝ) * (δ * (Q ((2 * a) % 3 ^ k) : ℝ)) ≤
              (K : ℝ) * (D : ℝ) * ((E : ℝ) / ((2 : ℝ) * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans hm1 hδ_bound) (by positivity)
          have hsimp : (K : ℝ) * (D : ℝ) * ((E : ℝ) / ((2 : ℝ) * (D : ℝ))) = (K : ℝ) * (E : ℝ) / 2 := by
            have hne : (D : ℝ) ≠ 0 := ne_of_gt hDR; field_simp
          rw [hD'eq]; linarith
        have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
        have hQmax1 : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast Nat.succ_pos (∑ a ∈ nonMult3Set k, Q a)
        have hK4 : (Qmax : ℝ) + 1 ≤ (K : ℝ) * (E : ℝ) / 2 := by
          have hKeq : (K : ℝ) = 4 * (Qmax : ℝ) + 1 := by dsimp only [K]; push_cast; ring
          nlinarith
        nlinarith
      have hdR : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
          (A : ℝ) * (dualM k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
        exact_mod_cast hdual a ha
      have hreal : ((D' * Q a + E' : ℕ) : ℝ) ≤ ((A' * dualM k Q a + B' * Q ((2 * a) % 3 ^ k) : ℕ) : ℝ) := by
        push_cast
        have hA'eq : (A' : ℝ) = (K : ℝ) * (A : ℝ) := by dsimp only [A']; push_cast; ring
        have hD'eq : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
        have hBmul : ((K : ℝ) * (B : ℝ) - (D' : ℝ) * δ - 1) * (Q ((2 * a) % 3 ^ k) : ℝ) ≤
            (B' : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ) :=
          mul_le_mul_of_nonneg_right hB'_ge hQ2a_nn
        have hKmul := mul_le_mul_of_nonneg_left hdR (le_of_lt hKR)
        dsimp only [E']; push_cast
        rw [hA'eq, hD'eq]
        nlinarith
      exact_mod_cast hreal
    exact krasikov_lp_all_k_strictly_below_one hk hq_pos hp_gt_q
      ⟨Q, D', A', B', E', hD'_pos, by decide, hA'_le, hB'_le, hdual'⟩

/-! ### Packed Ternary-Tree Kernel Checkers & Complete `k = 2..8` Two-Sided LP Bracket Table -/

private def checkAllPow3 (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => f a
  | d + 1, a, step =>
    match checkAllPow3 f d a (3 * step) with
    | true =>
      match checkAllPow3 f d (a + step) (3 * step) with
      | true => checkAllPow3 f d (a + 2 * step) (3 * step)
      | false => false
    | false => false

private theorem checkAllPow3_spec (f : ℕ → Bool) (d a step : ℕ)
    (hok : checkAllPow3 f d a step = true) :
    ∀ q < 3 ^ d, f (a + step * q) = true := by
  induction d generalizing a step with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0; simpa [checkAllPow3] using hok
  | succ d ih =>
    intro q hq
    simp only [checkAllPow3] at hok
    have hok0 : checkAllPow3 f d a (3 * step) = true := by
      cases h : checkAllPow3 f d a (3 * step) <;> simp [h] at hok ⊢
    have hok1 : checkAllPow3 f d (a + step) (3 * step) = true := by
      rw [hok0] at hok; cases h : checkAllPow3 f d (a + step) (3 * step) <;> simp [h] at hok ⊢
    have hok2 : checkAllPow3 f d (a + 2 * step) (3 * step) = true := by
      rw [hok0, hok1] at hok; exact hok
    have hdiv : q / 3 < 3 ^ d := by rw [pow_succ'] at hq; omega
    have hrem : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · have hq_eq : a + step * q = a + 3 * step * (q / 3) := by
        have := Nat.div_add_mod q 3; nlinarith
      rw [hq_eq]; exact ih a (3 * step) hok0 (q / 3) hdiv
    · have hq_eq : a + step * q = (a + step) + 3 * step * (q / 3) := by
        have := Nat.div_add_mod q 3; nlinarith
      rw [hq_eq]; exact ih (a + step) (3 * step) hok1 (q / 3) hdiv
    · have hq_eq : a + step * q = (a + 2 * step) + 3 * step * (q / 3) := by
        have := Nat.div_add_mod q 3; nlinarith
      rw [hq_eq]; exact ih (a + 2 * step) (3 * step) hok2 (q / 3) hdiv

private def getV3Tree (mLo : ℕ) (t : PTree13) (c : ℕ) : ℕ :=
  unpack13 (t.get (c % mLo)) (c / mLo)

private def pow4_3 (i : ℕ) : ℕ :=
  match Nat.beq i 0 with | true => 1 | false => match Nat.beq i 1 with | true => 4 | false => 16

private def pow4_9 (i : ℕ) : ℕ :=
  match Nat.beq i 0 with | true => 1 | false => match Nat.beq i 1 with | true => 64 | false => 4096

private def pow4_27 (i : ℕ) : ℕ :=
  match Nat.beq i 0 with | true => 1 | false => match Nat.beq i 1 with | true => 262144 | false => 68719476736

private def unpackJ3 (v idx : ℕ) : ℕ :=
  (((v / pow4_27 (idx / 9)) / pow4_9 ((idx / 3) % 3)) / pow4_3 (idx % 3)) % 4

private def getJ3Tree (mLo : ℕ) (t : PTree13) (r : ℕ) : ℕ :=
  unpackJ3 (t.get (r % mLo)) (r / mLo)

private def min3Fast (x y z : ℕ) : ℕ :=
  let m12 := match Nat.ble y z with | true => y | false => z
  match Nat.ble x m12 with | true => x | false => m12

private theorem min3Fast_eq (x y z : ℕ) : min3Fast x y z = min x (min y z) := by
  unfold min3Fast
  cases h1 : Nat.ble y z
  · dsimp only
    cases h2 : Nat.ble x z
    · dsimp only
      have := ble_false_lt h1; have := ble_false_lt h2; omega
    · dsimp only
      have := ble_false_lt h1; have := Nat.ble_eq.mp h2; omega
  · dsimp only
    cases h2 : Nat.ble x y
    · dsimp only
      have := Nat.ble_eq.mp h1; have := ble_false_lt h2; omega
    · dsimp only
      have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h2; omega

private def checkDual3Fn (k D A B E : ℕ) (Q : ℕ → ℕ) : Bool :=
  let M := 3 ^ k
  let M1 := 3 ^ (k - 1)
  checkAllPow3 (fun a =>
    match Nat.beq (a % 3) 0 with
    | true => true
    | false =>
      let ta := (2 * a) % M
      let ma :=
        match Nat.beq (ta % 3) 1 with
        | true =>
          let r := (ta - 1) / 3
          match Nat.beq (r % 3) 0 with
          | true => 0
          | false => min3Fast (Q r) (Q (r + M1)) (Q (r + 2 * M1))
        | false => 0
      Nat.ble (D * Q a + E) (A * ma + B * Q ta)) k 0 1

private theorem checkDual3Fn_sound {k D A B E : ℕ} {Q : ℕ → ℕ}
    (hok : checkDual3Fn k D A B E Q = true) :
    ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k) := by
  intro a ha
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
  unfold checkDual3Fn at hok
  have h1 := checkAllPow3_spec _ k 0 1 hok a ha.1
  simp only [zero_add, one_mul] at h1
  have ha3 : Nat.beq (a % 3) 0 = false := by
    cases h : Nat.beq (a % 3) 0
    · rfl
    · exact False.elim (ha.2 (Nat.beq_eq.mp h))
  rw [ha3] at h1; dsimp only at h1
  have hma_eq :
      (match Nat.beq ((2 * a % 3 ^ k) % 3) 1 with
       | true =>
         match Nat.beq (((2 * a % 3 ^ k - 1) / 3) % 3) 0 with
         | true => 0
         | false => min3Fast (Q ((2 * a % 3 ^ k - 1) / 3))
             (Q ((2 * a % 3 ^ k - 1) / 3 + 3 ^ (k - 1)))
             (Q ((2 * a % 3 ^ k - 1) / 3 + 2 * 3 ^ (k - 1)))
       | false => 0) = dualM k Q a := by
    unfold dualM dualMin
    by_cases h1c : (2 * a % 3 ^ k) % 3 = 1
    · rw [Nat.beq_eq.mpr h1c]; dsimp only
      by_cases h2c : ((2 * a % 3 ^ k - 1) / 3) % 3 = 0
      · rw [Nat.beq_eq.mpr h2c]; simp [h1c, h2c]
      · have h2f : Nat.beq (((2 * a % 3 ^ k - 1) / 3) % 3) 0 = false := by
          cases h : Nat.beq (((2 * a % 3 ^ k - 1) / 3) % 3) 0
          · rfl
          · exact False.elim (h2c (Nat.beq_eq.mp h))
        rw [h2f]; dsimp only; split_ifs with h
        · exact min3Fast_eq _ _ _
        · exact False.elim (h ⟨h1c, h2c⟩)
    · have h1f : Nat.beq ((2 * a % 3 ^ k) % 3) 1 = false := by
        cases h : Nat.beq ((2 * a % 3 ^ k) % 3) 1
        · rfl
        · exact False.elim (h1c (Nat.beq_eq.mp h))
      rw [h1f]; simp [h1c]
  rw [hma_eq] at h1
  exact Nat.ble_eq.mp h1

private theorem hasDualCert3_of_list {k p q D A B E : ℕ} {qList : List ℕ}
    (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hB : B ^ q * 2 ^ p ≤ D ^ q)
    (hok : checkDual3Fn k D A B E (fun a => qList.getD a 0) = true) :
    HasKrasikovDualCert k ((p : ℝ) / (q : ℝ)) :=
  ⟨fun a => qList.getD a 0, D, A, B, E, hD, hE,
    rpow_lower_A3 hq hD hA, rpow_lower_B3 hq hD hB, checkDual3Fn_sound hok⟩

private theorem hasDualCert3_of_tree {k d p q D A B E : ℕ} {qTree : PTree13}
    (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hB : B ^ q * 2 ^ p ≤ D ^ q)
    (hok : checkDual3Fn k D A B E (getV3Tree (3 ^ d) qTree) = true) :
    HasKrasikovDualCert k ((p : ℝ) / (q : ℝ)) :=
  ⟨getV3Tree (3 ^ d) qTree, D, A, B, E, hD, hE,
    rpow_lower_A3 hq hD hA, rpow_lower_B3 hq hD hB, checkDual3Fn_sound hok⟩

private def checkPrimal3Tree (k dv dj D A₁ B₁ A₂ B₂ : ℕ) (jTree vTree : PTree13) : Bool :=
  let M := 3 ^ k
  let M1 := 3 ^ (k - 1)
  let mLoV := 3 ^ dv
  let mLoJ := 3 ^ dj
  let inv2 := inv2Step k
  let okJ := checkAllPow3 (fun r =>
    match Nat.beq (r % 3) 0 with
    | true => true
    | false => Nat.ble (getJ3Tree mLoJ jTree r) 2) (k - 1) 0 1
  let okPos := Nat.ble 1 (getV3Tree mLoV vTree 1)
  let okIneq := checkAllPow3 (fun c =>
    match Nat.beq (c % 3) 0 with
    | true => true
    | false =>
      let r := c % M1
      let j := c / M1
      let a_r := (inv2 * (3 * r + 1)) % M
      let h_c := (inv2 * c) % M
      let va := match Nat.beq j (getJ3Tree mLoJ jTree r) with
        | true => getV3Tree mLoV vTree a_r
        | false => 0
      let vh := getV3Tree mLoV vTree h_c
      let vc := getV3Tree mLoV vTree c
      match Nat.ble (A₁ * va + B₁ * vh) (D * vc) with
      | true => Nat.ble (A₂ * va + B₂ * vh) (D * vc)
      | false => false) k 0 1
  okJ && okPos && okIneq

private theorem rpow_upper_A3 {A D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hA : D ^ q * 3 ^ p ≤ A ^ q * 2 ^ p) :
    ((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ≤ (A : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (D : ℝ) ^ q * (3 : ℝ) ^ p ≤ (A : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hA
  linarith

private theorem rpow_upper_B3 {B D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hB : D ^ q ≤ B ^ q * 2 ^ p) :
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (B : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hBR : (D : ℝ) ^ q ≤ (B : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hB
  linarith

private theorem checkPrimal3Tree_sound
    {k dv dj p₁ q₁ p₂ q₂ D A₁ B₁ A₂ B₂ : ℕ} {jTree vTree : PTree13}
    (hk : 2 ≤ k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hD : 0 < D)
    (hb : p₁ * q₂ ≤ p₂ * q₁)
    (hA₁ : D ^ q₁ * 3 ^ p₁ ≤ A₁ ^ q₁ * 2 ^ p₁)
    (hB₁ : D ^ q₁ ≤ B₁ ^ q₁ * 2 ^ p₁)
    (hA₂ : D ^ q₂ * 3 ^ p₂ ≤ A₂ ^ q₂ * 2 ^ p₂)
    (hB₂ : D ^ q₂ ≤ B₂ ^ q₂ * 2 ^ p₂)
    (hok : checkPrimal3Tree k dv dj D A₁ B₁ A₂ B₂ jTree vTree = true) :
    ∀ α : ℝ, (p₁ : ℝ) / (q₁ : ℝ) ≤ α → α ≤ (p₂ : ℝ) / (q₂ : ℝ) → ¬ HasKrasikovDualCert k α := by
  have hble : (p₁ : ℝ) / (q₁ : ℝ) ≤ (p₂ : ℝ) / (q₂ : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hq₁) (by exact_mod_cast hq₂)]; exact_mod_cast hb
  unfold checkPrimal3Tree at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hokJ, hokPos⟩, hokIneq⟩
  have hj_lt : ∀ r ∈ nonMult3Set (k - 1), getJ3Tree (3 ^ dj) jTree r < 3 := by
    intro r hr
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
    have h1 := checkAllPow3_spec _ (k - 1) 0 1 hokJ r hr.1
    simp only [zero_add, one_mul] at h1
    have hr3 : Nat.beq (r % 3) 0 = false := by
      cases h : Nat.beq (r % 3) 0
      · rfl
      · exact False.elim (hr.2 (Nat.beq_eq.mp h))
    rw [hr3] at h1; dsimp only at h1
    have := Nat.ble_eq.mp h1; omega
  have hv_pos : ∃ c ∈ nonMult3Set k, 0 < getV3Tree (3 ^ dv) vTree c := by
    refine ⟨1, ?_, by have := Nat.ble_eq.mp hokPos; omega⟩
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have h1lt : 1 < 3 ^ k := calc 1 < 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨h1lt, by decide⟩
  have hineq : ∀ c ∈ nonMult3Set k,
      ((if c / 3 ^ (k - 1) = getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1)) then
          A₁ * getV3Tree (3 ^ dv) vTree ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) else 0) +
        B₁ * getV3Tree (3 ^ dv) vTree ((inv2Step k * c) % 3 ^ k) ≤ D * getV3Tree (3 ^ dv) vTree c) ∧
      ((if c / 3 ^ (k - 1) = getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1)) then
          A₂ * getV3Tree (3 ^ dv) vTree ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) else 0) +
        B₂ * getV3Tree (3 ^ dv) vTree ((inv2Step k * c) % 3 ^ k) ≤ D * getV3Tree (3 ^ dv) vTree c) := by
    intro c hc
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc
    have h1 := checkAllPow3_spec _ k 0 1 hokIneq c hc.1
    simp only [zero_add, one_mul] at h1
    have hc3 : Nat.beq (c % 3) 0 = false := by
      cases h : Nat.beq (c % 3) 0
      · rfl
      · exact False.elim (hc.2 (Nat.beq_eq.mp h))
    rw [hc3] at h1; dsimp only at h1
    split at h1
    · rename_i hle1
      have ha1 := Nat.ble_eq.mp hle1
      have ha2 := Nat.ble_eq.mp h1
      by_cases hj : c / 3 ^ (k - 1) = getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1))
      · have hjb : Nat.beq (c / 3 ^ (k - 1)) (getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1))) = true := Nat.beq_eq.mpr hj
        rw [hjb] at ha1 ha2; dsimp only at ha1 ha2
        simp only [hj, ↓reduceIte]; exact ⟨ha1, ha2⟩
      · have hjb : Nat.beq (c / 3 ^ (k - 1)) (getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1))) = false := by
          cases h : Nat.beq (c / 3 ^ (k - 1)) (getJ3Tree (3 ^ dj) jTree (c % 3 ^ (k - 1)))
          · rfl
          · exact False.elim (hj (Nat.beq_eq.mp h))
        rw [hjb] at ha1 ha2; dsimp only at ha1 ha2; rw [Nat.mul_zero] at ha1 ha2
        simp only [hj, ↓reduceIte]; exact ⟨ha1, ha2⟩
    · simp at h1
  exact krasikov_dual_cert_weak_duality_interval hk hble hD hD hj_lt hv_pos
    (rpow_upper_A3 hq₁ hD hA₁) (rpow_upper_B3 hq₁ hD hB₁)
    (rpow_upper_A3 hq₂ hD hA₂) (rpow_upper_B3 hq₂ hD hB₂)
    (fun c hc => (hineq c hc).1) (fun c hc => (hineq c hc).2)

private def qDual3_k2 : List ℕ := [0, 44390, 60000, 0, 42130, 32841, 0, 24297, 56945]

private theorem hasDual3_k2 : HasKrasikovDualCert 2 ((43 : ℝ) / 100) :=
  hasDualCert3_of_list (k := 2) (p := 43) (q := 100) (D := 1000000) (A := 1190471) (B := 742260) (E := 79560660)
    (qList := qDual3_k2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3_k3 : List ℕ := [0, 30579, 46696, 0, 19894, 19429, 0, 13113, 30379, 0, 29669, 40168, 0, 30300, 20025, 0, 12723, 60000, 0, 26304, 45306, 0, 39291, 17225, 0, 11280, 46270]

private theorem hasDual3_k3 : HasKrasikovDualCert 3 ((61 : ℝ) / 100) :=
  hasDualCert3_of_list (k := 3) (p := 61) (q := 100) (D := 1000000) (A := 1280605) (B := 655195) (E := 5733875)
    (qList := qDual3_k3) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3_k4 : List ℕ := [0, 22651, 36412, 0, 16752, 17716, 0, 10194, 26930, 0, 28479, 28680, 0, 37324, 16387, 0, 9854, 42424, 0, 19891, 45780, 0, 29936, 11099, 0, 7697, 60000, 0, 26343, 31820, 0, 14323, 15841, 0, 7660, 21690, 0, 29565, 31976, 0, 29909, 14091, 0, 11020, 48123, 0, 17841, 40935, 0, 26391, 12374, 0, 6904, 33269, 0, 19794, 42346, 0, 13493, 18392, 0, 8765, 23024, 0, 25465, 29356, 0, 20696, 12314, 0, 11441, 59203, 0, 18262, 47527, 0, 36829, 11360, 0, 7067, 48080]

private theorem hasDual3_k4 : HasKrasikovDualCert 4 ((17 : ℝ) / 25) :=
  hasDualCert3_of_list (k := 4) (p := 17) (q := 25) (D := 1000000) (A := 1317473) (B := 624164) (E := 23503040)
    (qList := qDual3_k4) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3_k5 : List ℕ := [0, 16219, 26935, 0, 13172, 15715, 0, 6475, 21874, 0, 26097, 20191, 0, 23921, 10753, 0, 6293, 29399, 0, 15371, 43338, 0, 19089, 7161, 0, 4646, 39724, 0, 17858, 21910, 0, 10322, 10451, 0, 4784, 13527, 0, 17914, 25525, 0, 18627, 11040, 0, 8110, 31701, 0, 11892, 28866, 0, 16503, 7715, 0, 4852, 20926, 0, 12429, 29656, 0, 8189, 15690, 0, 5881, 17141, 0, 17355, 21550, 0, 16101, 7945, 0, 6496, 42705, 0, 11073, 29749, 0, 32164, 7814, 0, 4015, 30933, 0, 18333, 23501, 0, 10736, 13467, 0, 6619, 18784, 0, 24705, 19748, 0, 27197, 13144, 0, 6303, 27406, 0, 12812, 37140, 0, 26850, 8057, 0, 4585, 60000, 0, 18253, 20640, 0, 9300, 11856, 0, 4558, 13599, 0, 26055, 20998, 0, 26592, 9767, 0, 9463, 35457, 0, 12158, 28821, 0, 17703, 9256, 0, 4312, 26739, 0, 13194, 36247, 0, 8146, 10787, 0, 6648, 19323, 0, 17382, 18389, 0, 12601, 7484, 0, 9448, 53414, 0, 12977, 35330, 0, 25716, 6668, 0, 4706, 55760, 0, 14152, 30445, 0, 11311, 14876, 0, 7915, 17829, 0, 22365, 22220, 0, 36130, 10991, 0, 7139, 30941, 0, 12644, 41026, 0, 21351, 7321, 0, 5574, 45166, 0, 21827, 20873, 0, 11636, 10467, 0, 4507, 15914, 0, 21275, 21276, 0, 33577, 8522, 0, 8958, 44589, 0, 13380, 32695, 0, 18632, 7614, 0, 4409, 24095, 0, 12569, 30312, 0, 9583, 12811, 0, 5132, 15444, 0, 19688, 19942, 0, 14509, 7569, 0, 7714, 43038, 0, 12009, 43269, 0, 25916, 7231, 0, 4354, 44160]

private theorem hasDual3_k5 : HasKrasikovDualCert 5 ((73 : ℝ) / 100) :=
  hasDualCert3_of_list (k := 5) (p := 73) (q := 100) (D := 1000000) (A := 1344455) (B := 602902) (E := 4845542)
    (qList := qDual3_k5) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3Tree_k6 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24fa1024c2afd08bc030ae0cd2823800e0942edf085f450ec09d182b970d2b83dc309f9043c10d5d4234011990257b08e74375a0c7a0224a0c88c3386) (PTree13.L 0x443010d3c4ae70eb305e4715d3c37520d29064de0ce844c201114434081237866aa0c54431f614bdc36f00e72c46d40d0bc4941175602e900cdb0480f) (PTree13.L 0x21610906c275f0934c1ff20948c1ff20922030a50983023e1087b4259d08354212107f20229b0d44c24190ad842db60aac4244c0921c1ee8095dc2ba6)) (PTree13.N (PTree13.L 0x18f0080b81e5c05da01be707194180006f64301e0766026ea0ab54167a069f01f0205f981efa099881b290818021ac055901cba07e7c187b08fa827d2) (PTree13.L 0x29f11aa508a310953047f912e5038a80f684478a0c8e88a5c18b60213a197e46baf0ac943fe3110a42b3018260668e09de8880b154802d550c6b44649) (PTree13.L 0x685c0c56c4ab8115a434611303c68880c6e4344a14d9c32a60ece44d050bf244c0f1f4302ee50d24048860fdd045dc136f83510181a062a40d91035ef)) (PTree13.N (PTree13.L 0xefb0317c1c33056180c4904d2811f5030b41391036c00de70622011640338c10f7041580f3105e740d1002fcc1681047800bac0497012a1031a41179) (PTree13.L 0x1775079b411fe065941cea048c011ec0686c134806a2023c704c94198706474147e0496017cf044c014240822017c30836c2327048881169062bc103a) (PTree13.L 0xba202c8810f4034700c1003fb80ac5032540cf1035080b71049fc0ee10343c0db902c880c8102e300c95032980f36033540cbb02f4c0b1303c780cbb))) (PTree13.N (PTree13.N (PTree13.L 0x593d0fa8c689f1b58c43921234872c60ecbc5a8e149d83bb715b88773d0f0883f7d17c6c3c5413d985dc40e2ec54892244c3a1510a2054ef127585747) (PTree13.L 0x388a0e07c3d280d75442b20ea803e60167a0361d0f4983ee8125ec361c135bc3de11214852670f5f040730f7843cc80d16c39780fddc3fb7127c4379d) (PTree13.L 0x7b6f1ce08ade91c814538a1fb8854a118e688c8a27ecc5d0f24f9861e6176d877fa164b058652ab747c1615dd49e1e203cc4edf1cee4571c160907a10)) (PTree13.N (PTree13.L 0x27bc08ad8338b07c4c1e7a0a1502b040747430fa088781ece0dc6c1e5b0a1042c380dea020a90ee302cf007adc3c9b075f8206e0a7402b3e06df42a8a) (PTree13.L 0x15d4065841cbd053d41bab0bf1419bb091d828000533c1620082b4143e079ac261f052801e470849413c505cc01f1a05e301f8f0a6381506075d81d99) (PTree13.L 0x13b405cf812dc04b701cb8054bc163404e3c146e0553c1afc055b4123f067141550056f415ec0564416760501c136204b0c1f550666c193405640161e)) (PTree13.N (PTree13.L 0x2cdc0a8f434870da08287c0cdb8347809e9841040bd102e010c06836d80a2a0390a0bcb0243d1460830a90c8843590107b02977122383cd60984c4374) (PTree13.L 0xb0c82035c539c34f487e9113dc075931642858ba1eb6c80d71adf4b1111d95c543b20ec85893167888d4728d3c55cc29c5c645116fb0827816d7450f3) (PTree13.L 0xacbd11c2cb6692d22849163a85c6c380fcbc73761e7a8492920018a3a017fe4adb81a19842e01e4b8e6731545490323a9804cca29dbc54260e120770f))))

private theorem hasDual3_k6 : HasKrasikovDualCert 6 ((19 : ℝ) / 25) :=
  hasDualCert3_of_tree (k := 6) (d := 3) (p := 19) (q := 25) (D := 1000000) (A := 1360908) (B := 590495) (E := 150225)
    (qTree := qDual3Tree_k6) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3Tree_k7 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1f7009b1c23cb075e82de2095101b6e08b5c24aa086a42ea3083641cc00aa2825df067f4258d0a9681dc508dbc26b50754438ea0ab081b5009bfc2680) (PTree13.L 0x2f7509a10321b0fc08257e0baf8312e0a99823f10b18825ef09e584c070b41c395510cdc298c090f030a70881830c20f700250d0c04436c80a0242312) (PTree13.L 0x18ec068001b9c0614824f9080a81a9606cec17ca065641864064401979077e41b4c06484182e05ef01e26064a018f305f60200a07430194107a741788)) (PTree13.N (PTree13.L 0x369111b34485c0b914461010af43daa1560434bc0ce2c4380127c8310a1487c3a180d6885def0c98842ac12a005a7f0de2c62ce130a033e018f343510) (PTree13.L 0x37bf11f3824250db5833e7094b02c670c97025600c97058970ae6040d71124826210a12c386e08cb435000fe3424250d76039d408fe828a90df4828c7) (PTree13.L 0x3be40c6902f9609a7028a308d60298908d4422400cd142a2709b6423500a00425660c04426f2080f42f3c0a9a0273809c3028d709ff0250c0918c225e)) (PTree13.N (PTree13.L 0x1aee079542da005e9c172009c841fa5063cc205b08a1c19a60840c17b4060643191096681b2907edc1f6e06a98255405b1819e30a4e01f0c06f741d7e) (PTree13.L 0x1e4705cd41a1b06980199906504251a077d41c4806de4172e0648c192f0634c195e0773419e806e44188605c541d5306f101778063ec210d064d01ab8) (PTree13.L 0x195e071501755064a01b4e062d81a0807c48142206db419b1063941ed606ad815b506078200705a14177207d4415d1075981a4105a9c1cde092a4160f))) (PTree13.N (PTree13.N (PTree13.L 0x164a054442c2f08d8016be071781bcd055041ee50524c169f097e81ccb05e781a1005b001b9e09524157604e9823c907bd414dc06fe81d780581c1b53) (PTree13.L 0x15b40656c12b9067a0139c05d60163a053fc1c0b068e815200584c1c7304ec01506073101640063b41774057f8157808c20136705c681886052d01a8c) (PTree13.L 0x127403f5410f80505c100a0417412de03c0010d9059180f870470417f00421c118f04bdc0fbb04410113404b5411460572c0fdb03e14161003e48130b)) (PTree13.N (PTree13.L 0x885b0d4b43dfc13af860d70db7865fb13208383c1a06035fc0c9044cac13b202e1312364467d0d5585f0d0dc6032c9113d04c760cdb052fa0edb43373) (PTree13.L 0x6b21102d02b5619a2883560b93049211ac08255a12dec3e640cd08616119f8c2cc9107fc5dd80a0fc53ff0cdc02ec42133849a90e4684762221882381) (PTree13.L 0x1fd506384269608cc817480827425ce06cd81f2c082fc1a590d0b02800061641f89080d01e2d0875c20a906c3828a808dbc17ff077f41d6107c642a3b)) (PTree13.N (PTree13.L 0x3eda1161427370a3f03df60926c36481123425bd0d8a83b5c0951c2dfc0e81029520dcd449b30993c35810d69c27070b948375b09a78312f169282d56) (PTree13.L 0x22c0097ac23ef0b5ac255207d282b2a091a825eb0982c26b309564222108ebc20e20e1b42bbc0b548251a0a044234e0a18022c4084f0302d0960426b6) (PTree13.L 0x4ac10d30853ea0ea6435c31e68433331180c4b1916be839ba19e284d310eba064400d1d037a912ce048730c0c449f8121543e3c1859034b10dbbc4332))) (PTree13.N (PTree13.N (PTree13.L 0x15560396c0d6805b080b850411c1012032c80c2b066f80e1104208128d0342c0fd403c1c0f3f0311414e80363810f70429c0cd804da81079032300be0) (PTree13.L 0x959024000842024f80a3502b6407f8020f00938021f008820221409d6021c00c850203808a0020c008730223408ce02b9008950289808090204c0a5e) (PTree13.L 0xaa503e240c6a026f00cb70346c0940034840c9e02d980e670395c09ed034d00c1f025240fcb0334c0a1504d180d09027ec0bcc02c7c08cd02ffc0e7a)) (PTree13.N (PTree13.L 0xd1302fd40d27041180e5c0362814470370c0b9902fd40d30035200c8b0433c0bf8045700d8c02bac0d3903148101d038400e46032a80ffe037500ba3) (PTree13.L 0x17f905a64117406f38110f04b3821cb0620014e105b6c13ac05a4c2175047e00fab073d0190a048a4193a06724127a05ee411db0426c1fce07a901191) (PTree13.L 0x12e00464c0ca8057d0131b030f40dc4061400c9604434173802fa4123b04b9c0c3d03c241dff033a411f204e540dcf04a44110d03b0c0da5056140c2f)) (PTree13.N (PTree13.L 0xf7302adc08af043240aa40231009fc02008087302cb40cbb024180df50247807d402bd40807024c80ca402a0c0a45035000bb1020a40abd01ed8096f) (PTree13.L 0x7dc02234094d021a009550259c08890235c0c9001f6408970213807f20243008ee0289408830285c07d1021d40a41022ac09940221c08c6027b80b31) (PTree13.L 0x897024fc06d1029c40ad801d8c09c602660085e02524090b01e8009f4031a807e60234008b301d6407f0023900778022140a85021b8082a02a6c07ac)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x491a0d818411510a8c2ca90f60c40880caa448c813b683329100283ce50bc8c42860ef7c32620fc0861d00e760497b140982ef00e1cc43050c5a04229) (PTree13.L 0x2ad50bba42caf0acc02f730a63429cb0a32c3f8a0cf3c37460acf02db00ab842ecb0a3e828e20dc3c2b8f0c7ac29eb0ad982b120d2702bc70a1c03382) (PTree13.L 0x4d62146386287108c473841586c47661b1203e45101bc539c141503a781521053ca123746a1e0f7103fac13118529b104c45e251102044cd20aa03c45)) (PTree13.N (PTree13.L 0x34080ae6027e20ccd82cdd0b2142d540bd7c2bfd0a8942b6709eac3fc30c990337b0bee0309b0a1582f360abb827d60e3302b320ad402b480b7ac2aa9) (PTree13.L 0x296a0b920552f0d080409e139a42eae0a298368109ef8360410cf82dcd0d98840270ab8427240de6c2c7c0ed5c46d60b050355a0e2ec2fe10a2f032af) (PTree13.L 0x2b990953430af0a5c828190dc282b3c09ad02eed0a1282a780d7442cbc095f435650ca1422990b4742f2109bb82c270c6702ac70fc0034fe097a42de7)) (PTree13.N (PTree13.L 0x8d201771463d71e6b45c2b1f168a16e13e1056951e1a072941cac880081a7e49b8524bc05f7316a84a9cd1625482e11d00059261fc50ab83151185b31) (PTree13.L 0x66ed10118554f14a6851c810bb8425a0dda045d6144b43cbe12380476110d983cb110c6c3adc118c0581c112d848710fea842c30fa1c3cb00ec3c44c0) (PTree13.L 0x75d717f3441871ed9c453e0f87860fa178f43c73164c85b150ff886d361313c3e1d15a2c5c88100f0636215a2c3dd4260fc45e012ba85fee1bdb44613))) (PTree13.N (PTree13.N (PTree13.L 0x293306bb026d60c7041dfe0ac1c2fc907cd41d510ad6820520b1443a1307f002a1b0a31423e207ac027470722421ce0daa426cc0d2a4397f078c01ee1) (PTree13.L 0x1ce3059e01491052341dd605a6c174706fe012c3062b416b905d10152c08b681bb105e98182b04fb818870523015c305aa41b7c05b4817c40563813ff) (PTree13.L 0x2070054201e340675815c00ce3425bb058c020d607b5c15080869c17a905ee829c907fa415a2075381d4e0657827e705dc81478093ec1f55053bc207b)) (PTree13.N (PTree13.L 0x1669092a81b33062b019d405c241a3409c74151604f3023ee06fe0174c06e741d28057441c9e053a816130b0f4215d060b41c4f0717c158f07f841468) (PTree13.L 0x124b053501ab303fd8155506c8c10bb0582415da0454c1686084780fe50599c16900449c15af05118139604c7418c103c7c18a505278110f0638416b1) (PTree13.L 0xe8104044158403de00dd8038c80ed303f880e120462c0e8504a940eb2036c40f210389c12b703f600ec003a54117103a7c0dd003a900de00439c11d0)) (PTree13.N (PTree13.L 0xd8103d640eb2045b80ffc03a800e720455c100a035bc102803a240eaa046780f3103b941597041d40d7d03aa00ec303c4c0e45044400da804cec0f8c) (PTree13.L 0xfac06a340d75049a812d403bb40dcb073600fce0492815b903c401211044a411a60370c16c503a14141804cd80e0605784127403e080d4105ff01036) (PTree13.L 0xec3036500fe403c980bb703bcc11f10328412a3036900cb203d1c10cc03358107c03a900e61048500ff5039f00f8b038200d1b048e4111b034b81555))) (PTree13.N (PTree13.N (PTree13.L 0x2896099342cc9090d0271912fbc2f760f330401309c5424e20c30021c40bf1c3d800921835340d45c23d908d70301509b7c32a51051025db0c5e82ef6) (PTree13.L 0x1fb6078b41b36082601d2906c242286074f81b90076401c1e08170206d076c019c7095d01cf406d00264606aac1aaf097a81e8306b082922082e41c67) (PTree13.L 0x21d50953024210ae4c3170080b4263d0b2182ad6086cc284e0a07825cc098c824e6090543c330c0c421580b44827b4091382a26097c023940c3902d9f)) (PTree13.N (PTree13.L 0x3bb80e20c412a183e43dc112ca44e0d1378c40240ff0835c5113684a2d0f2b03e941158c41290eefc41610e478428114b28402f101d03aa610a183d53) (PTree13.L 0x63b31b01047021dde05ee010d907ea7119bc41d61a9ec5bf30fba45c351752443121d73c4f9b103685f2217458425e198085486100409b2a13c184dea) (PTree13.L 0x80782b1245aab16890903517ea064b3205105c641f208d10514b4457fe1fc7878521f138810f1abcc9c5929d78633516a38b1ef179a084a81cde8653b)) (PTree13.N (PTree13.L 0x87643a9504f2e16d8c7d311aa14792321d4c5ba9299b0a359179285eaf2bd04574720df076801829083672cb8c585f173188e9815978662120f0c586b) (PTree13.L 0x36b40d8c82ac10dd5c42500cf703c7c0e8a028020e084380c0b9f840f9117782ec30f39435930a4f438460ce282d480c9f059a90d5c844be1225029d8) (PTree13.L 0xb2892e0684cf61bcc8716b129e4a1462c0e0452a386d0905a13e4058661f6b0505f2df98e43a100c47e96206dc62211ace47aac1605cea6029d683d04)))))

private theorem hasDual3_k7 : HasKrasikovDualCert 7 ((39 : ℝ) / 50) :=
  hasDualCert3_of_tree (k := 7) (d := 4) (p := 39) (q := 50) (D := 1000000) (A := 1371989) (B := 582365) (E := 899510)
    (qTree := qDual3Tree_k7) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual3Tree_k8 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x187c063a01852058cc19f407e701c2007e60197b06d7c1a7b079d0162706b5c1e0b078d01d74074d01989076501c5105b5c20a0073dc1d1c093ec1a70) (PTree13.L 0x206507fe419ec099a41f88064fc182a0a22c1b29066e0291205e6c2133076341965064ac32ad06e141eb308b381a1f07f941d9c079f818930986c1b30) (PTree13.L 0x188905b84124f05e5c13ae0451819500548412e10594414000581818ff04f8811aa0564013bf047cc15ab0538811f4068f8145c0476413da050f41217)) (PTree13.N (PTree13.L 0x2366082481c4b06a4c27f606204252608238186d0a37425b3063d01d760b37418e8081782a0306228225208cbc183d07acc34a906530236d0902c1a6d) (PTree13.L 0x1e3306ae01c51068c41ed8077cc18ae06b681bdb069ac1fde076501b73094981ca805d581923073bc1a5f0663c20d906ba420a30774817f206d681e29) (PTree13.L 0x21720af6c22eb07f1c46cc0e40c248b0b5102c7907dac31ba089dc23a50f2702f0509a1829ac099302a260f7bc22e107c0839810b99021cb0b75c2fe6)) (PTree13.N (PTree13.L 0x128305adc117204580156e04210110604eb810d305cf816d803f7c13c10511c11cb04c1014910463c1545066e81099046d81232041a410f70530410a4) (PTree13.L 0x145b063f016bb0431815460441c12f206fd0152604744220d0537011df0530c0fd10446415f0064f4127806ea0120d0422415640443011e0064341504) (PTree13.L 0x13c30448812be0436c112904cec16e103f7c11880499010f204708126b0430410ff05f10102d0456410a303fec123104918133504238145e0409010a3))) (PTree13.N (PTree13.N (PTree13.L 0x37800ded423680c9b82b68091e855c910018261c0e4f033fb08fd4377c09ea427db11d08365e093b431dc0c4182a8710db8273d08f303f490d5202402) (PTree13.L 0x32970cd38446a0b8f0409114b6c325611c644fb90d2e0318311e6437a412a5861c90d5fc4701115003bc80ca6042440bfa838721645840de1655c6061) (PTree13.L 0x250008788318d09a7421e60922032c109b5c279a0bd4020730aa2c261f09a9c24db0e7c42dfb09db028190863829fc089e024ba09bb82ff009b7828da)) (PTree13.N (PTree13.L 0x1eac064701b880917c1b00061b819110641c1b55060041e330643c2047066d8196d06aa418da080501b55065b019f7077701a3a063a019e805ef41c64) (PTree13.L 0x35de08e6027ba0ffb82f910ab402cff09cf42f1a10c7c237f08ce03d210bf482a9b0bb9431f709cac327f08cb826931499c3a790a8fc31aa0bd282826) (PTree13.L 0x2b980a4ec203d097a8307906f7c246c0beb81d8909c44281907af029270e1241bdb09804275f07564268b098cc228f0863c2d1506b302987094b41e01)) (PTree13.N (PTree13.L 0x27e1067181898073201b52058481ace08210175a08788182905aa41af70754816e8071ec1a94068801fac072e019cd06fa818f705d601f7f082781797) (PTree13.L 0x267e06f901a25076041cb907dd41e2206dec1b600883c1ca7065281e30077a81a8c087701d4c06e7c295e07474191a071041cb906ed01d76080a4196c) (PTree13.L 0x2aae071781b250b7f41801082cc23b306a2419590dda81bd207f8c267006ce021430819c1f4f068d82822069c822df08c2418c109d302356072d81947))) (PTree13.N (PTree13.N (PTree13.L 0x27ab07030159905c38261d060a81acf09ba4140507ea01c1605d5416ce0b11c176f075401f2905cbc1eb0068c81b7205bb82626056802021076d01529) (PTree13.L 0x150a03fc0113e05250113404a4012af0463414f40561010100447011db04168121804ef4115104b7018bc03eb811d9045d4100c04b2412cd04f2c133f) (PTree13.L 0x11ac03ca015970706c0fe6070e4156e03dc417e204e3c106a05a9817a8049741b2905d8c1006061a41298041a81ad505d4c0fff0882015d0043a4154f)) (PTree13.N (PTree13.L 0x1165046f01381045c01375047ec140d044b4128b053f812dc04cc010b5045d815c10570811ec051c8121404950146604910110c04c5c179d042c012a8) (PTree13.L 0xfcb04d8c18280402c1146045600f6903e8410c803eb810dd04e1012010433014540402410ed049ac0fce04efc140103f9812a704a9c10d9048d011aa) (PTree13.L 0x182304bdc19e904a00110b053ec10af04d3c18bd0537013f10614816a604a58155f042a812d2073fc146f0473820e5052701255050e8109804a0416cf)) (PTree13.N (PTree13.L 0x112404aa00e360435010c703f500f2404a0c0f1003df410fc038fc10a903cf80f4b03b4c114e03ad411d80463c0e5204dc40eb6041640e3703d240f75) (PTree13.L 0x154c054c414ec0472c1297057501891044c01b4704eec12490568411ac04ad418c0053941585068f4161c0523415f60456c13ca06d6814d204e381f1a) (PTree13.L 0x120804ad81534049541a8e043480f680588c14ab0421c121c04e14142605c5810f20437016f2060d81209042c4112c05370160a0432010d9052601448)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x213c04e541b09068cc12f607d1c1a2304b2c12d208bb016480521423bd0492819790674c13a104bc4289a0529418c307804148d0644c1810061b812f0) (PTree13.L 0xe1903f4c0fbe046180f93049bc0e1c03930121303d000fa8038740f7004950146d034140e9203e7c0e6203dfc0f4c03d881025059b80d7c03df40e90) (PTree13.L 0xe7707e70139603cb4138903b2c0e950580c179f03c0c1bf60488c0ddd0569810ef03a9016340510811d80628c149c038f81717040240ee106910144f)) (PTree13.N (PTree13.L 0xc7803e9816be040280df6044080fe603c4414c9031ac0f3b04dd80ee103c6015d203aac0f7f049dc0c910480c14c003aec111e044ac100c0453c1338) (PTree13.L 0x140203aa00fce03e180e2603cb01338038700dd7045f40cba038180f8b034380eeb040b80cc303ecc13e5034140f6c03ad40efb0450412d00322c0e70) (PTree13.L 0x102f046fc0f710477c13df05e380fc9060a4105003b0011f803d34128a055a0136e0482c17f204e4c0fa704b940f8b04ca818c804d7410c20798012b9)) (PTree13.N (PTree13.L 0xc4602ca80b0002e2c0c77033380c3f02af00cf4033780c1302ed80d7d031340ba502cf80ab9032280bbf02c600b8503a1c0c92031e40c85030840ed8) (PTree13.L 0xad1029c809ba0327c0b6c02a280d9d02d600ab802d3c0ad7028300a2702c0c0ba3034940a5902a8c0a9002fa40a1e02d840ae5029580e90029e80a97) (PTree13.L 0xbe6038480d1c040200fbc034900c7104a6810e0036640d76033781183046c80e690317010d1042000e6d03bc80df703c0815a5035680b2603bd40f21))) (PTree13.N (PTree13.N (PTree13.L 0x36370b1a4291509db8204209684229b093b825180a9c825a709f4021af085942b610970022f408d182fdd095e026410b83c20990929026720924c2419) (PTree13.L 0x28b712b2c358e0979837290c0282e4d11440285f0918044060d610244b0e8b4356709510358d0b92026cd15ab83e5c0978c3d7b0d08c25f00e8c42e64) (PTree13.L 0x64fa0dca448bd127f83d010c910436d0cf0437f4210ac46a416e3c65c90e90c31fe12ebc3005113385f0a0de2c483c142e837660cbd448010e4b04bb9)) (PTree13.N (PTree13.L 0x1fae083781af208ef41ea407b401ed90a150179f098f81fc7069b4286b081201f0b0831c2a3005fb01dd70a85819e108f2420dc06a7021c30ceb8186b) (PTree13.L 0x2c951779851ca0b3b046e01140022750ff2864280ba2468011283c338018f9442a109a6031e0213b839ed219f06b480ac64838b11f8025980f6286000) (PTree13.L 0x4dc411c0c34a30d514442a0c9483961213e03c4017e2c65ac0daf433dd13aa42e6b1103c5ec70c68c4b8d13c0032660cfb04e0b0d6b84b9519f283032)) (PTree13.N (PTree13.L 0x1b2006f04160608d0c15a6076ec1c170567c23e9073f815d605534262a05f041625093b01407080c41bd705b3815e40bfd8175906b281e6605d201cbc) (PTree13.L 0x13520401011dd045d0100a05fdc13db0418014e9047780f2a05e9412120438c151a04c8c13f205d04112e0427c12c8048fc101b055e011c403eb01864) (PTree13.L 0x1656078881a1f0635c242205c74164d0620c142305410185d075bc16d2079301576060601a9c05a7014a906b081bdc06a8c1b9005e3c16490735016e2))) (PTree13.N (PTree13.N (PTree13.L 0x19fc0660c1a66063d01dca084441a0f071c4256f06f1418e7066fc1a4a06f44196507d681ab7084281a3c067a81c130656421ea071281adb06b7c1fa7) (PTree13.L 0x3aa10b24833cc0c0b029730e6f4256b0ac0c40620c64c2c090bf8428960bd80444209748267b0f548309c0ac0c31980cb2428b60d34425ab0af7c533d) (PTree13.L 0x2bb806ebc2aad094ec20270af102940085e424940bd801c570911030190839c269209ae81ffd0a61437fc0738c261309c301ff90942c250d092042150)) (PTree13.N (PTree13.L 0x195405e641eac079341718097e818d905e881b0e06698161d06728208405a9c1ff605f3c15e5066b41de905c701d170639c19ab07b341ba40649c1b78) (PTree13.L 0x1a960674018df079a818550864c1bf205fb81acf06b881cd006d6c1ac7065f81dce06c98174006e0019c70639c1e0e06c24199908e2c1cc3061bc198e) (PTree13.L 0x183509d581f9a06e7417550ab9c1bf106b982c7c05e5c1ffa07e641a3505fcc368006b38203109b9c19e707dc01d6b07ba816c6097b4198b089c42154)) (PTree13.N (PTree13.L 0x39171d570458416910652f0e5c835c4124a82f3f11bcc5e540cb2448981428835400d39448b20e0484c5318b70362e121bc47b80f2b0341e10d403152) (PTree13.L 0x253c0a094313a09ff428b30996423190c76828ac0908c26d90d0c028350a96c30630853c2c090a440280909aec3aec0bb0029290a2e021df0aa3426aa) (PTree13.L 0x446309cb023a110414358a08b1038760dd94231e0cc242caa0922c57071023c25930f220347b0928038920ab6027b4121f437440929433690c2542ba6)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x8c002ae0083702aa00b96021500ba8034a0080b026cc0dd501fec0baa02ae40811035d00ec5020500a1b02f780951030ec0c6a020cc0b4d0455808b3) (PTree13.L 0x953020800a7e025bc08af02afc09ee0228008d7026f407af021a809d2027c40a28024b0090a0211c0ad101f8808cc0277008b3030ec0987023700901) (PTree13.L 0xe7004b140a5804fd00c9c028d80f1802dfc0c080417c0f7b0378012ef03f140a7603b9c0b59032bc146403d180b0305d3c0ea402ef00db802df00b20)) (PTree13.N (PTree13.L 0x586024d006de01684091b0167406b401c0406f7017880739017c805e3020e8059b0177806d60213c0572020fc077c018f40b36014d4061501c2c06eb) (PTree13.L 0x62c01e24059401660057a0194c057a01634053a0176407d30150c057301a0805a60171806100154c05fd01ad405a401954060e0161005b6018100550) (PTree13.L 0x61801c38058a01a0406c6015dc059601de8057001e9c06ad0172005d501b5405be0166c0785017700701017f8057b016e0067b014e80643021e40567)) (PTree13.N (PTree13.L 0x8020250c08b802790086802af808b401d3c0a670281c09f2026f4098a02040088c02190074b026cc0953026540833029a0090302358099d01e140c2d) (PTree13.L 0xa87021400878026ec091002a000c8c0222407f503618085c0287009c0023d00ca60356407c6021240b76028280aaa0298808f102bb810af022680817) (PTree13.L 0x814019ec0637020ec0680017a4068901e2005b001d64068c017a408a401aa8060702154069601744072201ad005f501f1006f501d00071901b8005e0))) (PTree13.N (PTree13.N (PTree13.L 0x97a02ad4077602584097501ec00d21023fc07b00238408c0021fc0a5f021f0074402ca009a702268093102af408190234c07f401e2c0a6e020e007c4) (PTree13.L 0x89c027b0096f022f80d9f025d4085f026dc090c021500b2602658091f032b009750240c09f0026940844026cc092f029700b37027640918025340a97) (PTree13.L 0x95702b10123f023d808a102e240974023c00bc1024a40af4034dc08260214c0f24022f40a7f02aac08b5033c00e0d01f9c0858032a00a4f02dec0ba2)) (PTree13.N (PTree13.L 0xcb7033280e0204c500b0c033440c2f02ca40d0a032340f240374c0fc902ca00c0703e500cba033ec0b59033301051042d80aaf030880d34030600d73) (PTree13.L 0x12580300812d80343c0c28058cc118b02ea01c3f044740d1f041a80ceb02f6c109a054500bd705dd8102402f2412460392c0c8c0491011e60380414d6) (PTree13.L 0x10a8055081a4004948176105744155b043901b480456c188e05b340fc7075a816860424c104d080c813af04a581fbc03ce4176905e4c119d042a01d55)) (PTree13.N (PTree13.L 0x9110210409f10217c09000228c095902fe8083d0210008c70217c08330286408e4024000aa0020bc088c0222008440202c07e7021dc0a900275407d1) (PTree13.L 0xbb803864161903efc0ce506c880f92034540ed002ec00e07042801341034e0150d033ac0b9803dc40b95037a411bc03ea40f82050801073032cc105a) (PTree13.L 0xe5a03fd809b9036340cf602d840dac0364c092d033741288026a80b0d030f40a9d02ff80d34024b00cb103b6009e1031f00fb30287c0c830325008d3))) (PTree13.N (PTree13.N (PTree13.L 0x6c70171c05a201a00052a018bc06ed016a806e60178405b4017800631014fc061c01c540562018d805bf01a1005ad0189c054a017d40825015240656) (PTree13.L 0x71c01c380568023c4061f01510070402504051501dd407b30159c0b3401744053c01f7407ca0151c08d501cb804fe0252c067101830080a01eb80591) (PTree13.L 0xd1003230069801e080a43024240a94024f007f5029b00e9401e88078d02720071c02350093f01edc0a1a0323c06f801e5c0ccf01eb809a702280071f)) (PTree13.N (PTree13.L 0x617019700802015f405dd01aa407f201674082501dd4063202b500577018f806e801b78061f0263006c9018600888015f8069101c2406ba018240783) (PTree13.L 0x5d7017ac06e90170006bb01810057f019b0069a018d40729017d0059d0189005be016a0065101ca806090192405ba019a0061b0160005e701adc07c6) (PTree13.L 0x533016c00586017b8059301a58058c0198805b6014a8058801840053c017f807f40144c058d01ac405340189005d1015200525019b4054801a000624)) (PTree13.N (PTree13.L 0x4ae013f005980142405e00136005170162c0618012c404e1017200562016940586013d8057c016cc04b7012b80625014d805190141404d80199c0508) (PTree13.L 0x6fa01cc0067f018a408a4016dc067001b8c081701814082601d1c0684028f405dc016a4071f01b8406c40240407030187c08fb01744071601cec06db) (PTree13.L 0x5f0022f806ce01a88078e0169c058c018a4058a015c4079a01fe406de01b2006fb0144805f60165005f001d0806ae01824074a019b4058d015fc0586))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2ec60aab0345c0ad9c34a30a988335509ac032e50b4f02c810dc5c338c0c41031590dc3c27ce0b19c38db0becc327b0b89832bb0d448407309a6c2e13) (PTree13.L 0x2ac207b2827e00964c1fe8089a8291d07d1c224c097101e1b091942c1d07d2824d20b6f020e708df026e507c6c22dc08a64266208d142b9007e1c22a6) (PTree13.L 0x33810e1d42c420dee02bdd0b4b8585110bc42ff60dbcc35810b0003ca80a8702d8511a9c37960bd54339a0b348352411e502ad30a49042690e76c2f62)) (PTree13.N (PTree13.L 0x237a06e442b8b07734279d098f01d3c0aff02514080c01dac0c0cc210507dd830b70734824dc0951c1f0d076d83b5807ca0245a0aea01f2509280242f) (PTree13.L 0x2357081101f0309e5421230799c23d8079201e9a095602511073242cd7076ac1ced0892c1ede075481fb50a2041c9909f3c1d9106ea0242b089b41d01) (PTree13.L 0x2271076781ddc0a5ac20aa070c41d61078ec1de7073f8218306f6427e007ecc1ba907f601e8e085e8200e073681d8808dfc1ef2070842019073f81d33)) (PTree13.N (PTree13.L 0x4e300f6c42b680e30c38690c53c49380b9402ac4116943bcf0aad03d52102f82a3d0e2f035800aa485bc611cdc2c17106cc3dbe0adf43ed10cd642e0e) (PTree13.L 0x3a49147c84c6d10c903cda12280376210af87b62125d0635c1afbc3faf0f3204ee20d82c4d81190dc36c11436856a90eb943c1013f903e1f14de469a0) (PTree13.L 0x40be0d28431f20ba4428ac0c5682bcf0b698326d0d7082df50d0c42c8c0ac0c393f0bb302ee60c23038e00b82c33f90de2429ba0ce302faa0bf5c348f))) (PTree13.N (PTree13.N (PTree13.L 0x1b8608db421c906fcc2a19076001bf6080641e1b06e2c1e3a089a81adb08b741b3d06ed81d3f082081b54082081d6407574220307ee41f6107b241d47) (PTree13.L 0x1e6e0794425e907ba025ea087f41f3c0798c23a2087a81f8107d541ff108bc8238d077bc1fd6081481db5092542146083742928085c01d16074782084) (PTree13.L 0x2a10094f8210d074282d2808334203e0ca241db408e70249007c1c1d140e54c21a708fac2b1d07fcc245a08d0422c1073b02a6208100277909f002065)) (PTree13.N (PTree13.L 0x4d2a1148828d70c380331609690364f0a0b42868109ac357b0a8742da60bae02fd510f3c27f608b94427c0dcac25b00c3c837fe0a2a433c409efc24e1) (PTree13.L 0x1ecb0bd581a6a0a30c25a006fb430fb0aa2c1bb50819c31300726c25590bb0c1ae90a29c29a006f8422160ed381c9c0980c2778075e4293b094882000) (PTree13.L 0x1c80092a81f8906f182267078301e2e08f7420df077f02b1b081641b53082401f1a07a5c1e6c092141bf8095fc20bd06ff820c407744227f07c78218a)) (PTree13.N (PTree13.L 0x251e0ac8824ef091a82476096081f020b6e8206709a20260a08f442ad0099141df4079002f8b089f022630beac1fdd0912425b1088501ecc0d8cc2099) (PTree13.L 0x1a91077781aa80821019d6063141e280755419a1074f01f1a06e541e9a0698c18f60811021e20690019a306bf81c7e0766818c6063501aa4074201aef) (PTree13.L 0x1f6d07624209c0758c24f309ff41ff30a8c82e4807dbc1d500745c1ad9077b426940916c2405099a41cce074fc1f9007574220508f90231e08d64283c))) (PTree13.N (PTree13.N (PTree13.L 0x451f182e84575184587c300f6d45ebf15f8c405b12e9456e40fe445570256084a1e1be507584109a8446218ef83e6416a5c6e4b0faac5cdb182c43ec1) (PTree13.L 0x407c100ec3b0d193ec565b14088434c112d43b14117843faa0e9e85873124b043b00f044450510004527510f64388d14e2c4a2510ef0427011cc4435c) (PTree13.L 0x81fc160a8aa6b165a85d3a1dcec7bbe1424c78b01c218682f24198582c15ee4737c1efa0538122bc0625f16f809b4215928710c1f3209bb2183e0a7f8)) (PTree13.N (PTree13.L 0x43150b914309c0ec082d910cc3c336b0c090320f1205c36d30caf434840aef82fe40c4f42fb60c83c3b5b0c12031ef0cd5c2c130e034349c0b13c3422) (PTree13.L 0x33191160027ec0b3ac31a30ab702e520c8a42d870be743733099d8320d0badc2cf60e2ac30a60a2c82b830ec3028af0a86c36e409df838d90bbfc291c) (PTree13.L 0x4a610e7e031700e1e02f4f0da4050250b6bc29d6117c438fc0b8583e380f3182e3f0f43c2c2d0ac906093111f0307c0f65837910c82442fc0b0382f70)) (PTree13.N (PTree13.L 0x2ccf0d5d02c4f0af0c2e770bfec2b500fd9037e80bc382fa30aa482c4e0aec02d400ae78340a0be882db50a7582b690d2842d270aeb0295f0e100317a) (PTree13.L 0x4bfa0c22c47db108ec382f1127442140cc94547a10cb0309210a4c3f790f0ec53180e9f4337913a4444150bad045e21217c35911032847b90d1286218) (PTree13.L 0x5357177844a400f81c51bb114f457141bdac444214b94580112a743d50139a8433a111888f9d1485c65e81d3e849a00f774568e0f584526b1aa2445f9)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1ff7073c014ee092f420d70528816c20a39015300708426b10522c1e9207f641451063a03139057781dd407f5816de07cc81c9c0619c16840914014a9) (PTree13.L 0x1371058a014f6059241b26061a4162e084fc169f04d0413c70595c164d054ec1c6f04dd01d1f05ae4129e0578015260698817020605c151306e081771) (PTree13.L 0x1d0709d04250c073882dbf071a41fed0e07028be0893426060818c25380dd341d7006a1c2f8b0a3301e400a4542acc07ac827bd074201b7e0cc783343)) (PTree13.N (PTree13.L 0xeca042100caa04aa013710340410d3041600efd041ec10050359412b705b880e1c03eb40f62035980ddd03de40d2503d00122d03b380e530484c0d89) (PTree13.L 0x10470698c12c303ce81fcc049300f9e04a600f0a03cb4141a05a301079061f40f9303718147c03a2c0ff7058381316047dc1707050080e340511c0e81) (PTree13.L 0x161603c04107b045280fb5041c4115203cf010d005ef00e67041ec10e703a581001043b8120d03f14138b03a0c112a04db80fd9042d0103603f941274)) (PTree13.N (PTree13.L 0x146c092bc189105a102684050d41b7006ba41679050c02f49060f81b2307ba416cc06d2c19d106c1c145e08c4c1872072b01cfa05888218d071fc170a) (PTree13.L 0x119a03f300f7e039880faf04550128503a5c0e4303ebc0ee603c300ede041280e690537c0e04039700dc6039840ec103d30126803a5811220392c0d9f) (PTree13.L 0x190404a001bd00539810f305c08179d03ff016970587813d50677817d4044dc17a9057040ffe06d70166a0468c204c0573c10d7057ac134203d801555))) (PTree13.N (PTree13.N (PTree13.L 0x12b003d000e0f04ab817720394419be04a4c0e14050c0119d03a1014af05140103c05bb815510381015a2043a00e4a0606c13b1037a01e37051500f2a) (PTree13.L 0x192a048f020b7067e4120704f1c22c70586c15f908e2411cb06a7c1a4e04cc414090a28014f8066101c88051d01afb05fa4182f0500c20ff04d901b7c) (PTree13.L 0x11540410011b3038a40ffc049240fc0041c80e6d03c8812d904ae80dbd045380f5503c20112f03da00f29043e4155103590109a03aac0f71044740fb2)) (PTree13.N (PTree13.L 0x1258058280e7d05d0c0ec20363010f5039c40fca04fe4124d045fc15de04a5c0ee0048600ddd03e58179104c300e9207450119e03bf410fd038680f9a) (PTree13.L 0xe0d037d00ee50408c0e9f03cc80cb6044f410e603a9c103f04ae010b403cb00e4a032f41223048840fb4045e40f660455010c2043e40d1b0427c1538) (PTree13.L 0xe1402a040b4b03a180ad502de80e580288c0b55031bc0a4d02ebc0b64029840d210362409e90307c0cce0328c0b680317c0a4c02fec0f0f028f80b9d)) (PTree13.N (PTree13.L 0xe560268009c5040280a3902fe00bea027400e7b03f7c097d027200e6002eb80d0b030d40adf0308c138a0290409140325c0a99029700c46029080c0f) (PTree13.L 0xa9f0280c0c4c0271009a70346c0b56028d80bcd030d00986029c409bc026340d08027e0097a02d2c0d560246c0ba302ba40a1303b0c0a2a025a80be9) (PTree13.L 0xb5702b0409d8034840a0f026e40a92027000948026300a7002c180bb00263009d5026b00b09024700a8e028c0099d0368c09f4024ac0a7c026000943))) (PTree13.N (PTree13.N (PTree13.L 0xa2d028040a510276c0c0c02c080a05031f00bbb02a100a7b02bd00993027ec0b3102ca80b8102a900ad2026580c7b029240a5f02ed409c8036340ab4) (PTree13.L 0xae202a740c0a02c500bf8037d00aaa0264010a3028dc0bd302e6c0a9e037640ede027200993038c80b71033fc0c4302b340bb904b800a85026180d17) (PTree13.L 0x9100377009ea0236009a1026b40a5502ea809b6024440b7a02ad009ab0288c0b20024d409f4023e008ff02ccc09a4024d00a9102d54092002ad00a72)) (PTree13.N (PTree13.L 0x92502f3c0aa6028480c5802744096202d500ad2023fc0a0402b200b5c0304809e50277c0ab9030180937028fc0a62027c00e31028f8093502b280b0b) (PTree13.L 0x16c30319415de03d880b7d040740d16035c811e1046700fbf05790126f030941018034e80dde0594c122a0358c1968043480d4e03c200d28031a4110b) (PTree13.L 0xa240318c091f031300db4025ac0d9303e58093202aac0f65024b80c84030e808b2040801032023700b39033fc0a89035b00e02025ac0d6204e1c09b4)) (PTree13.N (PTree13.L 0xc29028d80c86027700b52031a40abc02ff40f0e02f2c09f603ec80b38030e00c0102aac0e1903e9c0a7e028900e34031640cb0032680b5b02fc811d8) (PTree13.L 0x9d6020a009a0022c008a5026fc098f0231c09ee028f40838021c40828023780ab5026a0091502a7c08e3020b408bf0220408700284c0b280258808c5) (PTree13.L 0xa59030a80f3d0235c0bdc029900b90026e40d2a0296409da0329409ab02e8c0abc02a1409a7032d0097c02cd00d3f026b40de4026500bf8026840bd1)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1fdf0e7b02c65088802d010bc7822350b6a421020842c46c30da0823fa0b6342b2708304344a0833023d10f3702bb409b5029ef08f082a930f9202102) (PTree13.L 0x19360760c371606610222209ac41a7308d34220c07c6819c80abc0196908fac265d06348292b0a0f81a2906fc830ba067bc1f9b0b71c182808d9025bb) (PTree13.L 0x1ff206248239806e5016b106dc0196407a281b3a06c941911080801b020625c1aa9063ac1acf07e001c2306a4c271706d281780062641afe06ba01961)) (PTree13.N (PTree13.L 0x12da0511c123405ba410f40482415ff04a2413e9049a4125e0530417ba0468813c404f5412af04bf013b50480c12e50658411830490811b2049d01330) (PTree13.L 0x157005590144b04dd0139804cb012af0507415da056e814780594413560555c141404ad4195205a4815e8059b015bc0542c15d1051a4152205e0819de) (PTree13.L 0x14bc0647418860562816d9075381bf1073081b6c0649016e70683015af06158206b0689c1d69096e417b305d14177604db8166d068401e86069741ed7)) (PTree13.N (PTree13.L 0x1a4e056e8260706d14199009e881b0106fd0202e0615015e6076901f6306ed4242a0690819ab090e81dd4056941deb06a281bf7087ac1e2b067b8217e) (PTree13.L 0x1c34087741eed07dcc1ae90a6ec1f250887422a106d20290c083b41b8206c582a1c085981c6d0acc019b5086f81f50074d01aaa0d3c0205008284254e) (PTree13.L 0x16c008b7c19ff066281c3206e2c163e06c341b5d062a422ac069c416b1085f81ae10625c19a1060781a1c079e81e13058b820c9061c415dd06c581929))) (PTree13.N (PTree13.N (PTree13.L 0x2e550cfc82cfd0bd442b570a21835020bfb82a680b3b03a820ad9c30b30d18429b40bc782eb90b2702edb0f7c432370c8842fad0aa582eab0b2242c6d) (PTree13.L 0x277a0b09437b30a480297d0d5d426280d33c2cc00a1003421108bc28470ad3432b20a4c02b670bc9c2cbc0b2cc35ae09a28302b0b3c82bd60e2ac2fdf) (PTree13.L 0x2a3117bf0448d0bae037140e064302010f3428aa0b4904ac40db2830b20cd102ee00d77c4d8709ec0291d1086437ba0b20c37120f0142dac0e85829bd)) (PTree13.N (PTree13.L 0x307b0b5242c420b1dc36a30b8082e8f0adf439950cfa82db80e6842d290b5a830ed0c6442c2e104f83b1b0c198314d0ad9c2ecd0b37c2ed50b744372a) (PTree13.L 0x4c3110ce0303f10df44a5f0defc40e2121703808186444c470c96047e4109683a56110343fbf0dee05290102383164102483f340fe7c53d40e8383957) (PTree13.L 0x5291198b476f5136b441ea16914431014fd06ade120f454b7192844af6104d4566f12bd458821c0d446f3159985c0c132fc41a514dc44c7411aec9111)) (PTree13.N (PTree13.L 0x40e51514c45f60e83055ca132fc45b111e4046ee1171442d510dfc3d2b19abc56e0145e846e211ef03efa11bdc43b40ec205af3128a0461210d8849d0) (PTree13.L 0x8c8718dfc5ccd332205c2e1e49c7eb12754061b72c15c850419074ac4a176cc5e6c1fe087e3b149587cfd1ee9c69bd291945ad51620475501fa0c55f4) (PTree13.L 0x772f105f044441a5f43e1716ddc71500ff4c5d4f18a583c9612aa86265114c860891f9543d341814458f10ff744dd7166603fb0152ac97ab130487083))) (PTree13.N (PTree13.N (PTree13.L 0x3a32179f04b991359441ca11e643cea112dc3d790e0e0536b10650414d0f13c42ac1017450441029838d0127e83fdb1067843011158c3fbe0eacc3ee9) (PTree13.L 0xaffa15c7c602120f987ec514ec480f41dfa06a5129684579a1833475821f78c5a32232c0618418230e657163387b1d1f5f09f9118e8cb16320fdc658a) (PTree13.L 0x656411bd45d122096040f2175545d541083050a81808843a014ee4970f142c46cae1e17442071196c6b250fd905add1da34421e1750c656a0fcfc50d9)) (PTree13.N (PTree13.L 0x21ac0931c1be9085641f2108b081e6a0a21c1bf3077c029c3073e0229a082ec1c8a07f302471070481f24095ac1a6e07bd8293506d401f7e0aa041d6d) (PTree13.L 0x29650bd1826970c17840590998c22e80f5cc381a096ec30850cf4427be0c3d02627096b853970fa5428b10ca202eaf0983c34fa0947c289310a0c3214) (PTree13.L 0x26ee0959834840a7f82d860b9802b4b09d9c3ef80900828490ba8426de0c2342ab90b9b023180c02424a10a4382a7509b58334c0c8f827c609f8434cd)) (PTree13.N (PTree13.L 0x38430dcdc361a0e51c391f0bbd849860f92029b10d59c34010d6c849590d7082d19119203e5d0a4a8394410a942e600dd883ad80b8345a11119c42a8e) (PTree13.L 0x8787143947bc21da745bbc294b45cd615a0876cb20eb057b3226b463ff15f54e7bc169f069002200ca68217634b13120ee05f662d3845a6314ff88915) (PTree13.L 0xae17136cc741f28e90434323a2c56ec1392ce7ab1ee1464f31e0fcea600f034baf71bcb04b1b2ba34e540144687d432d5084185204446b3f16700a74e))))))

private theorem hasDual3_k8 : HasKrasikovDualCert 8 ((4 : ℝ) / 5) :=
  hasDualCert3_of_tree (k := 8) (d := 5) (p := 4) (q := 5) (D := 1000000) (A := 1383160) (B := 574348) (E := 498648)
    (qTree := qDual3Tree_k8) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


private def jPrimal3Tree_0 : PTree13 := (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x254949a6600502) (PTree13.L 0xa8969196854a5) (PTree13.L 0x20a08264061590)) (PTree13.N (PTree13.L 0x29210480268089) (PTree13.L 0x2112a51a996820) (PTree13.L 0x16a994a2289162)))
private def vPrimal3Tree_0 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x300078000300028102800008000400014007a06a400017000080004000080006015cc01b6000100007000080b8500570006e006c8008000b6c0003) (PTree13.L 0x20004000080000800e90022c000d000080002000440023000cc1a85005dc00200001408b800a60014b0008c00b500058003b0000c1a82003d8014c) (PTree13.L 0x450000c0002012241e450015000030013400240002001990081400020000803f40008005260001400050000c000c0007400060000c12f60045c00fe)) (PTree13.N (PTree13.L 0x6000540ac100008000305d780079055ac005a0078400270000c0ad00026c00a500448000a0003c07a1017940002000d800ff000080003000080002) (PTree13.L 0x11800100000200008001000884000700008000300058000400068043d000080002005d400e602c640052002d80073001580034024880010003c40006) (PTree13.L 0x60008c001c0068c000c00008000e00034002600008000400770000302d9000ae0000c1cf803f2c01ed0000c00610007800020000c01180000c0002)) (PTree13.N (PTree13.L 0x400018003f000300010004e8000300018000b000080fd40000804d60000c2a56005140006013d0012100018000900008015100008000600fc00026) (PTree13.L 0x2b0035c001e000d40786000e802c600050002100188005900ef000a700ec400020000800120002c004b0000c000200a84000212ccc03bf008240006) (PTree13.L 0xe00e2400640000800060007c01c00000c00ef0004c000200024005100c9800020000c048f00368000900034003c0018c00dc007f40059000100004))) (PTree13.N (PTree13.N (PTree13.L 0x20000c00040005803330000c01020002800030283000050000800020000c124b0001000cd002600041049bc01170003c0d010000801b10000c0002) (PTree13.L 0x35009d8000200050000200c4002ad000101aec0001000320000c000300020002e0004800160001400060000c00f40c0480135002900002002680002) (PTree13.L 0xe30000800140002c000400018072a0000801860022800c300158001900020006b00008000e00008002400094000200058110500418009103e4800d0)) (PTree13.N (PTree13.L 0x1a0000800c90000800160008c00240001c046b000c000230000c01a100008000d00630001400008003a0b280003502bac0232004c8006305728022f) (PTree13.L 0x30000c19010001000c90009800040002002e9000281242002e400d30000c002700024000200020028000008000202524000500008025000b6804d7) (PTree13.L 0x6c00008088b0000c003c00ac4000201a9408b90001800130002401e9006a40003000fc008d00208000c006480002000d400060000c00300000c01da)) (PTree13.N (PTree13.L 0x1430012c00620008000a50197400070000800110000c047b03f7c03760012000020334c04b9000d800960046c0002000600003000080002019600002) (PTree13.L 0x4001a8001a0000c001106bf001140251000080060000020000c0009000e800080004c02160000800020000c0004002a008710000800030000806b5) (PTree13.L 0x2002a40002000980195000080088000080750000380031005d400960001400450000800330000c001f00038055c00010000a0005400a100d640005))))
private theorem primal3_ok_0 :
    ∀ α : ℝ, (77 : ℝ) / 100 ≤ α → α ≤ (39 : ℝ) / 50 → ¬ HasKrasikovDualCert 6 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 6) (dv := 3) (dj := 2)
    (p₁ := 77) (q₁ := 100) (p₂ := 39) (q₂ := 50)
    (D := 100000) (A₁ := 136645) (B₁ := 58643) (A₂ := 137201) (B₂ := 58238)
    (jTree := jPrimal3Tree_0) (vTree := vPrimal3Tree_0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_1 : PTree13 := (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x254949a6600502) (PTree13.L 0xa8969196854a5) (PTree13.L 0x20a08264061590)) (PTree13.N (PTree13.L 0x29210480268089) (PTree13.L 0x2112a51a996820) (PTree13.L 0x16a994a2289162)))
private def vPrimal3Tree_1 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x30004c000300024079000008000300010003c03200000d00008000300008000400a0c00c80000c0005000080569002800035003380040005540002) (PTree13.L 0x200024000600008006b001140007000080002000340012000900c72002c0001000010040d004c400970005800530002c001b000080c8c001dc009e) (PTree13.L 0x23000080002008740e60000a400030009000120001400c2003d800020000801df0004402680000c00040000c00070003800050000c08f9001fc0077)) (PTree13.N (PTree13.L 0x60003404fe00008000302c9c003802858002b00370001300008050b00124004f00208000600028038e00af40002000880077000080003000080002) (PTree13.L 0x8300078000200008000a003f400040000800030002c00030004401f8000080002002fc0069014f00026001700035000a8001b010f0000b001e40004) (PTree13.L 0x400054000e0032400060000800080001c001b0000800030037800020155800550000c0d9901d8800eb0000c002d0003c0002000080083000080002)) (PTree13.N (PTree13.L 0x30001000200001c000b00258000300018000600008076400008024b0000c14000025c00040092400890001800080000800a5000080004007500014) (PTree13.L 0x15001a00012000780380000700159000300010000bc002a006e4004c006f4000200008000b00020002b0000c0002004d8000208ef401bc003bc0006) (PTree13.L 0x9006dc00300000800060004000d80000c00740002c0002000140025005c400020000c0228001b0000700028001e000d80066003d4002e0000c0003))) (PTree13.N (PTree13.N (PTree13.L 0x20000800030003c0178000080076000280003012c800040000800020000c08880000c005e001240020022a0008600020061a0000800cb0000c0002) (PTree13.L 0x1d004bc00020002c0002005b8013f0000c0cac0000c00190000c000200014001600024000b0001000040000c007505ac800940012c0002001280002) (PTree13.L 0x6c00008000a0001800030001003560000800b3000fc0059000b400110001400310000800080000800110005800020002c080e00214004601d100064)) (PTree13.N (PTree13.L 0xd00008006100008000f00060001600018020b0007400110000800ca000080008002d8000a00008001d05448001901454010200230002d029e40108) (PTree13.L 0x30000c0bc00000c005f0005000030001401560001c089c0016000660000800160002000020001401360000800020113c0003000080111005680243) (PTree13.L 0x3500008042e0000c001d00518000200c78041600014000a0001c00ec003140003000900045000f000070031800020007000040000c00170000c00d8)) (PTree13.N (PTree13.L 0x9b0009c002f00048005000bcc000400008000c0000c021301e3c019900088000201800024f00068004600204000200030000200008000200bc40002) (PTree13.L 0x3000d800110000c0009032b8008b011380005002d800020000c00050006c00050002801000000800020000800030014403eb000080002000080321) (PTree13.L 0x20014400020004800c600008003e000080378000280017002b4004e0001000200000800190000c00110001c02780000c00070003c0056006700003))))
private theorem primal3_ok_1 :
    ∀ α : ℝ, (39 : ℝ) / 50 ≤ α → α ≤ (4 : ℝ) / 5 → ¬ HasKrasikovDualCert 6 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 6) (dv := 3) (dj := 2)
    (p₁ := 39) (q₁ := 50) (p₂ := 4) (q₂ := 5)
    (D := 100000) (A₁ := 137201) (B₁ := 58238) (A₂ := 138318) (B₂ := 57436)
    (jTree := jPrimal3Tree_1) (vTree := vPrimal3Tree_1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_2 : PTree13 := (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x254949a2600502) (PTree13.L 0xa8969196854a5) (PTree13.L 0x20a08164061590)) (PTree13.N (PTree13.L 0x9210480268089) (PTree13.L 0x2112a51a994820) (PTree13.L 0x16a994a2289162)))
private def vPrimal3Tree_2 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x20002000020001c025f00008000200008001401018000500008000200008000200328003d0000800020000801bd000b00011001200017001ac0002) (PTree13.L 0x20000c000500008001f0005000030000800020001c000600048040a0001000050000801470017c002e00028001900010003d00008042e000900036) (PTree13.L 0xc000080002002bc04a90003400020002c00040000800420012000020000800980001800c30000c00020000800020001400020000802cf000980027)) (PTree13.N (PTree13.L 0x400018019300008000200fe0000f00d40000e00110000600008019900060001b000a80002000100114003640002000380026000080002000080002) (PTree13.L 0x1700024000200008000500140000200008000200058000200020008a00008000200114002000730000b0008000100003400090055c0006000a40002) (PTree13.L 0x2000240005001b800020000800020000c000e0000800020011400020060c001e00008045f008f8001e00008000d000140002000080028000080002)) (PTree13.N (PTree13.L 0x200008000c000080005000c800020001000020000802620000800cc000080638000b80002002dc001d00010000400008003b000080002002080008) (PTree13.L 0x600064000700024011e00028006a00034000600040000d00224001a00250000200008000600010001000008000200170000202fb4008a001200004) (PTree13.L 0x400248000a00008000400014004300008002600010000200020000b001c800020000800b90009c0004000140009000580020001280010000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020002000750000800240001c0002005e400020000800020000802b800008001a0005c000a00b1c002e0000c01df000080041000080002) (PTree13.L 0xa0018c0002000100002001cc00680000803e60000800080000800020000800070000c000300008000200008002901da4002d000580002000680002) (PTree13.L 0x30000800030000800020000c00e900008003700048001b0003c000900008000f0000800030000800260002400020001002cf000bc0015009540022)) (PTree13.N (PTree13.L 0x400008001b0000800070003000060000c00a500030000600008003d000080008000d4000400008000a01bc0000800670004f000a8001200eec0058) (PTree13.L 0x20000803b100008001e0001c000200008006a0000c02ce0007400220000800080001800020000800540000800020057c000200008004b001e000b5) (PTree13.L 0xf000080154000080006001b80002003dc014e0000c00030000c004c000f800020004000160004c0003000f80002000280005000080007000080042)) (PTree13.N (PTree13.L 0x2400038001000058001b003b4000200008000600008009f00a8c007d000240002007c400b7000240016000a00002000100002000080002003ac0002) (PTree13.L 0x200050000800008000301094004b0052800020008000020000800020002000020000c005600008000200008000200068013e0000800020000800e2) (PTree13.L 0x200040000200018004200008001300008012e000180007000dc001b00008000a0000800080000800060003400c6000080004000200020001f00002))))
private theorem primal3_ok_2 :
    ∀ α : ℝ, (4 : ℝ) / 5 ≤ α → α ≤ (17 : ℝ) / 20 → ¬ HasKrasikovDualCert 6 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 6) (dv := 3) (dj := 2)
    (p₁ := 4) (q₁ := 5) (p₂ := 17) (q₂ := 20)
    (D := 100000) (A₁ := 138318) (B₁ := 57436) (A₂ := 141150) (B₂ := 55480)
    (jTree := jPrimal3Tree_2) (vTree := vPrimal3Tree_2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_3 : PTree13 := (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x254949a2600502) (PTree13.L 0xa8969196854a5) (PTree13.L 0x20a08164061590)) (PTree13.N (PTree13.L 0x9210480268089) (PTree13.L 0x2112a51a994820) (PTree13.L 0x16a994a2289162)))
private def vPrimal3Tree_3 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x20001c00020001c00e500008000200008000b0062800030000800020000800020012000140000800020000800a80003c00070007c000c000a40002) (PTree13.L 0x200008000300008000a0002c00020000800020001c000300040018700008000200008007800084000f0002400080000800170000801ad000440017) (PTree13.L 0x70000800020010401de00018000200010000200008001c0007c000200008003d0000c0048000080002000080002000080002000080119000340010)) (PTree13.N (PTree13.L 0x40001000910000800020069400050051000070005c000300008009500028000c00044000200010006400140000200030000f000080002000080002) (PTree13.L 0x90000c00020000800040007400020000800020002400020001c00320000800020009c000b002dc0004000480005000180005001ec0005000580002) (PTree13.L 0x20001c0002000bc000200008000200008000d0000800020006c000200244000e0000801ad00358000f0000800050000c0002000080010000080002)) (PTree13.N (PTree13.L 0x20000800070000800040005000020001000020000800e500008005200008026d00048000200100000c00010000400008001d000080002000bc0005) (PTree13.L 0x2000340004000140067000100033000180003000200005000c0000b000e8000200008000400010000c000080002000800002013440031000640004) (PTree13.L 0x40010800050000800040000c00200000800120000800020000c00040009c000200008004a0005000040001000050003c000b000900009000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020001c002800008000c0001c00020023c00020000800020000801000000800090002c00040043000150000800b400008001a000080002) (PTree13.L 0x7000b00002000080002000ac002700008018000008000400008000200008000300008000200008000200008001300bac0015000200002000300002) (PTree13.L 0x20000800020000800020000800550000800130001800090002400080000800050000800020000800100001c000200008012100068000a003700010)) (PTree13.N (PTree13.L 0x200008000d0000800060002c00030000c003a00028000300008001d00008000400048000200008000500ad8000300258001b000380009006600024) (PTree13.L 0x200008016700008000d0001000020000800240000c011200030001000008000600018000200008002900008000200200000200008001b000c40044) (PTree13.L 0x70000800a8000080003000b0000200170007b0000c00020000c002500058000200030000a0001c0002000800002000140002000080003000080016)) (PTree13.N (PTree13.L 0x1100020000700028000d0015400020000800060000800380045c002d0000c0002002e0005b0001000090003400020000800020000800020014c0002) (PTree13.L 0x20002c0007000080002006700024001dc00020003400020000800020000c0002000080023000080002000080002000300073000080002000080054) (PTree13.L 0x200020000200008002000008000700008007b0001800030004c000f0000800030000800040000800030001400450000800030001c0015000e80002))))
private theorem primal3_ok_3 :
    ∀ α : ℝ, (17 : ℝ) / 20 ≤ α → α ≤ (23 : ℝ) / 25 → ¬ HasKrasikovDualCert 6 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 6) (dv := 3) (dj := 2)
    (p₁ := 17) (q₁ := 20) (p₂ := 23) (q₂ := 25)
    (D := 100000) (A₁ := 141150) (B₁ := 55480) (A₂ := 145214) (B₂ := 52852)
    (jTree := jPrimal3Tree_3) (vTree := vPrimal3Tree_3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_4 : PTree13 := (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x254949a2600502) (PTree13.L 0xa8969196854a5) (PTree13.L 0x20a08164061590)) (PTree13.N (PTree13.L 0x9210480268089) (PTree13.L 0x2112a51a994820) (PTree13.L 0x16a994a2289162)))
private def vPrimal3Tree_4 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x20001c00020001c007f0000800020000800080036c000200008000200008000200090000900008000200008005d0002000040004c00090005c0002) (PTree13.L 0x20000800020000800050002400020000800020001c00020004000d800008000200008004100040000700024000400008000b0000800ff00030000f) (PTree13.L 0x70000800020008c01230001000020000c00020000800120005000020000800260000c00270000800020000800020000800020000800a1000180009)) (PTree13.N (PTree13.L 0x400010004b000080002004180003002d400050002c0002000080050000180007000280002000100035000ac0002000300009000080002000080002) (PTree13.L 0x60000800020000800040003c00020000800020001400020001c001d000080002000840005001b000020003c0003000100005000fc0005000480002) (PTree13.L 0x20001c000200078000200008000200008000d0000800020004000020014c000a0000800f3001d8000b000080003000080002000080009000080002)) (PTree13.N (PTree13.L 0x200008000500008000400034000200010000200008007f00008003200008016e0002c0002000800008000100004000080015000080002000640004) (PTree13.L 0x20002c00040001000350000c002600010000200014000300060000700088000200008000400010000c00008000200040000200ba0001a000340004) (PTree13.L 0x4000c0000400008000400008001600008000c00008000200008000200048000200008002d000380004000100004000340006000680007000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020001c00140000800050001c000200144000200008000200008008700008000500020000300258000d000080063000080010000080002) (PTree13.L 0x70007c00020000800020006000160000800df00008000300008000200008000200008000200008000200008000d006dc000e000100002000200002) (PTree13.L 0x20000800020000800020000800300000800090000c00040002000080000800030000800020000800090001c00020000800ae000540007001d8000b)) (PTree13.N (PTree13.L 0x200008000b0000800060002c00030000c001d0002800020000800150000800030002400020000800030064000020013c000d0001c00070040c0015) (PTree13.L 0x20000800cc0000800090000c00020000800110000c00990001c000a00008000600018000200008002000008000200110000200008000e000780025) (PTree13.L 0x60000800830000800030006c0002000cc00430000c00020000c00190002c000200028000700010000200060000200010000200008000200008000a)) (PTree13.N (PTree13.L 0xe0001c00040001c0009000b0000200008000600008001d002ac00170000800020018c00470000c0005000180002000080002000080002000ac0002) (PTree13.L 0x2000240007000080002003bc001b000fc000200024000200008000200008000200008001700008000200008000200020003b00008000200008002f) (PTree13.L 0x20001c000200008001600008000300008004c0001800020002c000d0000800020000800030000800030000c00220000800030001c0013000ac0002))))
private theorem primal3_ok_4 :
    ∀ α : ℝ, (23 : ℝ) / 25 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 6 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 6) (dv := 3) (dj := 2)
    (p₁ := 23) (q₁ := 25) (p₂ := 1) (q₂ := 1)
    (D := 100000) (A₁ := 145214) (B₁ := 52852) (A₂ := 150000) (B₂ := 50000)
    (jTree := jPrimal3Tree_4) (vTree := vPrimal3Tree_4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_5 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24405051699482) (PTree13.L 0x545249a844a95) (PTree13.L 0x24459024948a0)) (PTree13.N (PTree13.L 0x9528a401698a4) (PTree13.L 0x248a9920145920) (PTree13.L 0x82019a02a828a)) (PTree13.N (PTree13.L 0x52aa06049024) (PTree13.L 0x1599a448944241) (PTree13.L 0x102610584a516))) (PTree13.N (PTree13.N (PTree13.L 0xa251656205401) (PTree13.L 0x15a05890424511) (PTree13.L 0x151024205916a2)) (PTree13.N (PTree13.L 0x4a828224901a) (PTree13.L 0x2544205a888964) (PTree13.L 0x19419164a90994)) (PTree13.N (PTree13.L 0x482215a949924) (PTree13.L 0x12156551064265) (PTree13.L 0x806a4aa928148))))
private def vPrimal3Tree_5 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x5000080002000080003002440010017ac001a00028009500518021e002dc000301720000200154001e002d000040009c001d000a00002000240002) (PTree13.L 0x300590006b00008001300714000900074000301104070b02610002f0000c00810002c00020002400640e54800330049809e400008000300db4047d) (PTree13.L 0x1700008005000008000b0533000630003000070004000830001c00020005c01c90077001a100014000200008002701ecc00bf0000c00ab0004c0760)) (PTree13.N (PTree13.L 0x3000080029014d400ae000180046000dc000e030a005ed000b00002000080088008f0005f0031800610001c0003000e00003000bc00d4000100004) (PTree13.L 0x300008000b0000800cd0001000030070002f0000e0038800008000f00014012603a6c00ca031e80012006400019009d4006700038000a000580006) (PTree13.L 0x4000200002000100009017a400021f1180004000080041004e80924006f400020000c07550ece400660009000020014402d4000c001c2001ac0004)) (PTree13.N (PTree13.L 0x2cc00068000c00008011b00064004a014e8002a000080e9d00f6c016800008000300330000500008000b00834000b00c1000a80013000220000c019a) (PTree13.L 0x600008051900008000d000140002000140020000ec005901a08043400008000c0028c000200074014a0919800060127800440109c000600ae40057) (PTree13.L 0x60000c0002002f80004003d40002042ac4f830004001b4001e400020000c006a0013000e8000640dda000c800450019800ec0001000020000c000a))) (PTree13.N (PTree13.N (PTree13.L 0x70010400030000c03ad00008000f0001c001100ae4000b00008002d00008014d0130000330007800020001c008d00038416f000e002c4004240006) (PTree13.L 0x68e10004c02460179c002d0019800d00000c000500d48002d0064c000200008000b009740004005b4000800cec00230077c00d50004413e900cd40007) (PTree13.L 0x5c3001dc0009002b40a32000080064023e000450007000490024400020000800750000c003b00014000800008000801bdc000701b541f7e0008c000b)) (PTree13.N (PTree13.L 0x30b19c00020007400040000c0003003d00002000080275000780003000641d8300c04000500218002d0009801fd00ea400350000c00020027c0007) (PTree13.L 0x190000800060000c0016000c800140000800060031000020004c041e00084080000eb403580038c004a001ec001000088005000010000200010000a) (PTree13.L 0x3c0011c0030009d40a2d003580002005300581000900005000600045000200002004c0070900014005300008000800024000301cbc0157000100002)) (PTree13.N (PTree13.L 0x4000100003000ec018d00030000c001200064006d8001503470047100008001f0002c000400018025800bc000ed0000c016f031600030000080002) (PTree13.L 0xa101a54002a0009000032043800330018c00090001c004f0000c004d0026c000a000080003000a805e30000802ad0000800230001400020000c001c) (PTree13.L 0x1a00008000500518051b0000c020400028001000118003a0001400020000c001b0000804e900008002400e1c015100014000300b7c007a003100234))) (PTree13.N (PTree13.N (PTree13.L 0x20014400e70007000540000c0003000d400050022400030025000030108c009b008ec000400054008c01628013b000181508005f80127075d80009) (PTree13.L 0xe90048c00e9000d40002008dc024c00008001f0004003b50000c000300044001c000400002000180009007e800020f8a0002d00024000b00dd40035) (PTree13.L 0xa0001400250105c00020001c000200008004e0006401b1003e80071000540002000a801b90000c00160014400020000810180040c079f000200074)) (PTree13.N (PTree13.L 0x74302c00400001000680022c00060005c0007007f815e60000c039c0004c00760000c000f0012c00ee004f0000200008006f0000800d7021c40008) (PTree13.L 0x20003423f9000080202002880008000b400cc037c4016f0047800030001c022000094007e01aac0011002200004007d8002400008011600010017b) (PTree13.L 0x40090408c5000a40256000b4001a0000c000800038000b002100280000f8001c0000c0a8a00dac0032004c0000d0000800a0000080e1100d9c0006)) (PTree13.N (PTree13.L 0x1e00368002600014001d007c403810000c019c00060025c0187000de001040007001e8043000024001d0001c00490008c0002000080002000780004) (PTree13.L 0x20002800ac0000c00530372007c103ce8000200414001f00064008a0002000030002c00d800748000602ab0000d00084005a02ee0000300038000e) (PTree13.L 0xd0001c03030000802b00004000020001002d7000b0000500114012b0000c00020000800580048c004600924001a0029c00160059400ad002440008)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6f0001000030000804ad0000800020000800320000c00170017c01c80002800030196800180006c00120001c00180015c0002003b400060131c0002) (PTree13.L 0xcd0048c000200464002f003e00002000100007000080c0800008003a027d00008046800005001c0000b0000c00c90019000050003000020d9c80012) (PTree13.L 0x300008004c0033c0007000fc000200008000600030003b0042c226b0002c001f0004800ae0000c05bd00ae0000201050000201650033a000700556)) (PTree13.N (PTree13.L 0x50002000020018c02f400008000200048000800694000405558000200014000400ab4001300294002301eb400340001404050065c0273000d80002) (PTree13.L 0x200688000300040007700020000400008000200d6400070004c0130000b0000801ee4022700068006200008002d021f00033008fc000300344011c) (PTree13.L 0x40012000030014000020021c00730003c0003028b4008f000780002000b809c8000f0c22c00284000b00010010b0000800470000800020001c0003)) (PTree13.N (PTree13.L 0x20000c005500008014c0007c0038014c00186001f40039000100005000a4000300090002100024000301c5c001c016fc007f000680003000080003) (PTree13.L 0x30000800060000c0002010fc00030bd90000600114036f000580002000084bf9000c0000300690000200074002a013c400e6000fc06090000c0107) (PTree13.L 0x40000c00ab00008097d0001c0076000080c2900238000c0001001210000c00720049c0170006d0003d0009c000c00830000700008000e000280004))) (PTree13.N (PTree13.N (PTree13.L 0x200a1400090006814fd00128000200f70013b0002c005e0014000060000c003400498007700058089f0000800e40028800a60000c0003003800005) (PTree13.L 0xc00014007b33cbc0003000c002fb0000c1450000f4008b0014800b80001400020003c0002000140045008700002032b000a80000804e300bac0006) (PTree13.L 0x300044015b0000c0513018680019007ec015b000780022002c400100002400030000800060021c001600008000702fd408db007f003a9000200025)) (PTree13.N (PTree13.L 0x26500008023f000c00650041b4000300044000d14fe401d10000c05dc0000c00b7000800008000100c2b0014000de0000c00ac0015c11130000c0383) (PTree13.L 0x70000800040006800260040003a10000c0002000ac0005000c000020000800020000800810255c000f007c8010101f240091004bc004200110000d) (PTree13.L 0xe002200011002a4000a0035c000200c38029a00008000a0052401260056800020000823f40004c001b00028001600cc400070000802260000c0020)) (PTree13.N (PTree13.L 0x20000800070001c00640228c0002004480031053bc07fa018fc04ad0002408cf000500002000d4009801ca4001300008005000024006e000240009) (PTree13.L 0x4c1000480009001fc0048064f4026d00010000600048001200480001d00a64002b0000c00190240800020167c000200578000200e2402e5002040003) (PTree13.L 0x800008000500008078e000e40002002b4018f000c400690064000020004000030035801a500060001b0033c0004001d400290015400ae000180003))) (PTree13.N (PTree13.N (PTree13.L 0x20001400ef0009c02c60000c001f0000c0012008880002000080e97000280067002c400090002c25dc018cc00210001c019b00008009a00078000c) (PTree13.L 0x3560011400460000c000c0008c00690001005e70082c00020000805da000180f2701020002c000340011010dc002f048e000550005400020001c0002) (PTree13.L 0x20f2c800fc00030015f009cc000400e8c00d70006c0006000f001df00a1c00150000c01160001000c2007b4000b000e40b85003a80220000080005)) (PTree13.N (PTree13.L 0x1f60001c03d300008001a0000c001600064000200da46b770000800210064400a700008000a000d0000500010002f0000800030000c004b00044005b) (PTree13.L 0x20000c00130000c00080000c0003003dc00040039c02200917001fc00020008a000bc00030016800eb003f8072500034002202634000200a4c0002) (PTree13.L 0x1000044000200008000400b6000c10000802f90006400030262403960031c000700010000a000080029006b800220012000040022c00020064c0003)) (PTree13.N (PTree13.L 0x100000c17d30694401c100008000400048004f0000c00370000c001700008012800238056e000080035000080003005b4000200058009a0000c0017) (PTree13.L 0x32000080030002c400210104c017d00010073b000c4007d00008000200014017700018035a0000c001602a38000400348000f0000c0029000080006) (PTree13.L 0x140003c04a40000804e700020020300008008400038002c0007800b000034000a00008001500014004b001d800030000800020003000030099c00f9)))))
private theorem primal3_ok_5 :
    ∀ α : ℝ, (79 : ℝ) / 100 ≤ α → α ≤ (159 : ℝ) / 200 → ¬ HasKrasikovDualCert 7 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 7) (dv := 4) (dj := 3)
    (p₁ := 79) (q₁ := 100) (p₂ := 159) (q₂ := 200)
    (D := 100000) (A₁ := 137758) (B₁ := 57836) (A₂ := 138038) (B₂ := 57636)
    (jTree := jPrimal3Tree_5) (vTree := vPrimal3Tree_5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_6 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24405051699482) (PTree13.L 0x545249a844a95) (PTree13.L 0x24459024948a0)) (PTree13.N (PTree13.L 0x9528a401698a4) (PTree13.L 0x248a9920145920) (PTree13.L 0x82019a02a828a)) (PTree13.N (PTree13.L 0x52aa06049024) (PTree13.L 0x1599a448944241) (PTree13.L 0x102610584a516))) (PTree13.N (PTree13.N (PTree13.L 0xa251656205401) (PTree13.L 0x15a05890424511) (PTree13.L 0x151024205916a2)) (PTree13.N (PTree13.L 0x4a828224901a) (PTree13.L 0x2544205a888964) (PTree13.L 0x19419164a90994)) (PTree13.N (PTree13.L 0x482215a949924) (PTree13.L 0x12156551064265) (PTree13.L 0x806a4aa928148))))
private def vPrimal3Tree_6 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x400008000200008000300174000a00eb400130001c005d00344014e001cc000300eb40002000d40016001d40003000640013000680002000180002) (PTree13.L 0x200370004300008000d00464000900048000300a9404500177c001e0000c004f0002000020001c004008e38001f002dc06310000800020087c02cd) (PTree13.L 0x1100008003200008000803318003e000280005000300057000140002000440122004b0010700010000200008001c013b400750000c006a000340498)) (PTree13.N (PTree13.L 0x300008001e00d20006f00014002b00098000901de803ac00070000200008005a00574003a00218003d0001400030008c00030007800870000c0003) (PTree13.L 0x30000800080000800820001000030047401d300094022800008000b0001000b602438007a01f74000c003e800120061400420003000080003c0005) (PTree13.L 0x30001800020000c000700e84000213480000400008002b0031805bc0045800020000c04860938400420005c0002000c801c50007c011a0010c0004)) (PTree13.N (PTree13.L 0x1c10004400080000800bf0004c002f00d3c001c0000809060096c00df000080003001fc0004000080008005180008007b40068000c000190000c0103) (PTree13.L 0x500008031c000080009000100002000100015000940037010440299000080009001a000020004c00d605b48000500b60002d00a740005006d40038) (PTree13.L 0x40000c0002001e000030026400020290431900002c01180012800020000c0045000d8008f0004008b7000880030000fc0098000100002000080007))) (PTree13.N (PTree13.N (PTree13.L 0x5000a800030000c024800008000a0001c000d006fc000800008001e0000800d300bb800200004c00020001c005e0002c28e50009401b3002900006) (PTree13.L 0x412b00030016d00e98001c0010000810000c000400848001e003f40002000080009005c000040039c0006007f00017004980089000300c47008100007) (PTree13.L 0x399001300009001bc065c00008004301694002c00048002f00170000200008004e0000c0025000100007000080006011000006010f0137a000580009)) (PTree13.N (PTree13.L 0x306da400020004800030000c00020026000020000801820005400030004812590076c000400154001f0006001380093c00230000c0002001940006) (PTree13.L 0x1000008000600008001000088000d000080005001e400020003802870005404f70095402110024400300014c000b0005800330000c00020000c0008) (PTree13.L 0x26000bc00200061c06460021400020033803690005c000400044002a0001c0002002e404690001000350000800060001c00030125800db0000c0002)) (PTree13.N (PTree13.L 0x30000c0003000a800f4000280009000c0004300428000e020ac02bd0000800140002000030001401760076800950000c00e401ed80021000080002) (PTree13.L 0x6901020001c0005c0002140ac00250010c00070001400310000c00330019800070000800030006803ae0000801aa00008001c0001000020000c0014) (PTree13.L 0x1100008000400338032e0000c014d0001c000b000b000240001000020000c001100008030400008001a0090800cf00010000200710004c001ec0166))) (PTree13.N (PTree13.N (PTree13.L 0x2000cc009a0005000360000c000300090000400158000300168000300a440067005a400030003c005700db400c4000180cf6003a800bb04a2c0008) (PTree13.L 0x91002d400980008800020056801810000800180002c024b000080003000300012000280002000180008004ec0002099b80020000200008008a40023) (PTree13.L 0x700010001900a00000200014000200008003600040010a0026800480003800020006c01120000c0011000d000020000809fe0029c04c40001c0048)) (PTree13.N (PTree13.L 0x529d9c002c0000c00420016800050003c0006004fc0d9900008024300030004a0000c000b000d80092003100002000080046000080089015340007) (PTree13.L 0x200024163d00008014c0018c00060007c007c0226800ec002c8000300014015000068005001058000b001540004004e800170000800aa0001000ef) (PTree13.L 0x40059c057900070016b0007800120000c00080003000080016c018e000a400130000c067a0087800200030400090000800690000808dc008900006)) (PTree13.N (PTree13.L 0x1400224001a000100014004d002260000c010f00044017900f48008b000a8000600140029b0001c001300018002e000600002000080002000640003) (PTree13.L 0x20001c00690000800340223004df0255c00020028400150004400570001c000300020008600490000601ae8000a0005c003a01d04000200024000b) (PTree13.L 0x90001401f70000801aa0003000020000c01c7000740005000b000b90000c000200008003a002d8002e005cc0012001a400100036c0073001840006)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x470000c000200008030000008000200008001f0000c0012000f8011a0001c000300fcc001000050000c000140010000d800020026c000500bc80002) (PTree13.L 0x83002e40002002c8001e0027800020000c000500008075e000080024018ec000702c180004001100008000080086000f8000400024000208728000e) (PTree13.L 0x300008002f002000006000a000020000800050002400260029c154b00028001300030006e0000c0396006d40002009f4000200dc001fd00048035c)) (PTree13.N (PTree13.L 0x40001800020010401cc00008000200030000600448000303580000200010000300694000d001b40016012f80021000100281004000184000940002) (PTree13.L 0x20041c00030002c004a0001800030000800020087800060003c00bd00070000601360016600044003d00008001c014e800230058000030020800b9) (PTree13.L 0x4000bc0003000e000020014c004a0002800030198400590005000020008406000009478c7001a800070000c00ae00008002c000080002000140003)) (PTree13.N (PTree13.L 0x20000c003a0000800ca0005c002300d2c00f900140002400010000400068000300068001500018000201168001200e340052000440003000080003) (PTree13.L 0x30000800040000c000200a700003075fc0005000b8021c000380002000082f030007800030041800020004c001d00c3000910009c03c80000c00a5) (PTree13.L 0x30000c006a0000805e30001800470000807a50016c00080000c00b5000080049002fc00e40043800270006c000b004fc000500008000a0001c0004))) (PTree13.N (PTree13.N (PTree13.L 0x2006600006000500cf1000bc00020097000ce0001c003a000c800040000c0024002e400480003805570000800940018c00670000c0003002380004) (PTree13.L 0x800010004f2043000020008801db0000c0cde0009c0055000d4007200010000200028000200010002d00550000201f5c006b00008030f007480005) (PTree13.L 0x30003000da0000c032900ef40011004e800d20004c0018001c0000b00018000200008000600170001100008000501de40598005000242000200018)) (PTree13.N (PTree13.L 0x17c0000801640007803ec028a4000300030000a0d0e4011f0000803a20000c00720005400080000c0779000cc008800008006d000d40ab70000c0238) (PTree13.L 0x500008000300040001a0027c023c0000c00020007800040007c000200008000200008005501728000a004e0009f013a8005a00310002a000ac0009) (PTree13.L 0xb00154000b001a40007002340002007bc019b0000800090032400b60038c00020000816270003c00130001c00100080400060000801570000c0015)) (PTree13.N (PTree13.L 0x200008000500014003e0158c0002002b0001f034ac04ee00fc802ee0001c056300038000200088005e011b4000d0000800370001800460001c0009) (PTree13.L 0x2fa00034000800140002f03e8401810000c000500034000c002c8001400674001b000080012016dc000200dc40002003680002008d401dc001440003) (PTree13.L 0x60000800040000804c40009c0002001b400f6000880048003fc00020002c00030022001070004c0012001fc000400148001a000e4006c000100003))) (PTree13.N (PTree13.N (PTree13.L 0x200010009a0006401b60000c00140000c000c0054800020000809320001c0046001c0000700020179600f8c00160001400fc00008005f00058000a) (PTree13.L 0x214000b8002d0000c000b0005800450000c03ab0053400020000803af00010097d009d0001d00030000b00a7c002002cec0036000380002000180002) (PTree13.L 0x20965c009b0002000d5006440003008f8008a00044000400098012600658000e0000800ab0000c007e004cc00080009807140024c0157000080005)) (PTree13.N (PTree13.L 0x1380001402570000800110000c000e0004000020088042ac000080019003e8006c000080009000a000040000c001d0000800030000c003500034003c) (PTree13.L 0x20000c000c0000c00060000c00030028c0004002340153059ec0142000180057000840003000f00094002680473000240019017ac0002006540002) (PTree13.L 0xb0002c0002000080003006f8007b0000801da0004c0002017dc0241001f000050000c000700008001a004240016000b400030016000020040c0003)) (PTree13.N (PTree13.L 0xb0000c0ed3040cc01160000800030003000320000c00260000c000f0000800b500164035f0000800230000800030038000020004000630000c0011) (PTree13.L 0x21000080021001b0001700a3000ef0000c048300080004d0000800020001000ec0001402150000c000e01a7c000300228000b0000c0019000080005) (PTree13.L 0xd0002802e100008031300020014000008005400028001d00054007300024000700008000e000100030001280003000080002000240003005e800a6)))))
private theorem primal3_ok_6 :
    ∀ α : ℝ, (159 : ℝ) / 200 ≤ α → α ≤ (161 : ℝ) / 200 → ¬ HasKrasikovDualCert 7 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 7) (dv := 4) (dj := 3)
    (p₁ := 159) (q₁ := 200) (p₂ := 161) (q₂ := 200)
    (D := 100000) (A₁ := 138038) (B₁ := 57636) (A₂ := 138598) (B₂ := 57238)
    (jTree := jPrimal3Tree_6) (vTree := vPrimal3Tree_6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_7 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24405051699482) (PTree13.L 0x545249a844a95) (PTree13.L 0x24459024948a0)) (PTree13.N (PTree13.L 0x9528a401698a4) (PTree13.L 0x248a9920145920) (PTree13.L 0x82019a02a828a)) (PTree13.N (PTree13.L 0x52aa06049024) (PTree13.L 0x1599a448944241) (PTree13.L 0x102610584a516))) (PTree13.N (PTree13.N (PTree13.L 0xa251656205401) (PTree13.L 0x15a05890424511) (PTree13.L 0x151024205916a2)) (PTree13.N (PTree13.L 0x4a828224901a) (PTree13.L 0x2544205a888964) (PTree13.L 0x19419164a90994)) (PTree13.N (PTree13.L 0x482215a949924) (PTree13.L 0x12156551064265) (PTree13.L 0x806a4aa928148))))
private def vPrimal3Tree_7 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x3000080002000080003000f0000700908000f0001400390021800cb0011c00020095c000200080001100138000300044000c000400002000100002) (PTree13.L 0x200218002900008000a002b000090003000030068c029800e600013000080030000180002000140028057ec0013001c003e10000800020053401bd) (PTree13.L 0xe00008001f00008000501ec8002600020000400024003b0001000020003800b8002f000a500010000200008001500cb800450000800410002402d6)) (PTree13.N (PTree13.L 0x300008001600844004600010001a0006c000601224023f00048000200008003c0034000230017400250001000030005400020004c00560000c0003) (PTree13.L 0x3000080006000080052000100002002d4011f00064014b0000800080000c006f016500048013c800080026c000f003b4002a0002c0006000280004) (PTree13.L 0x30001000020000c0005008cc00020bea8000300008001d001f0039b002b000020000c02c305bd8002b0003c00020007801190005400ae000a00004)) (PTree13.N (PTree13.L 0x11a0002c000600008008500038001e00864001300008058a005a00089000080003001380003000080006003240006004f4003f0007800120000c00a3) (PTree13.L 0x40000801da0000800070000c00020000c000e00058002200a1c019900008000600108000200030008d039580004006e4001e006940004004400025) (PTree13.L 0x3000080002001300003001780002018d81efb0002000b5000b400020000c002d000a000570002c05850005c00220009c00620000c0002000080005))) (PTree13.N (PTree13.N (PTree13.L 0x40006c00030000c01650000800070001c000a0047c00060000800150000800860072c001400030000200018003f0002419a30006401060018c0006) (PTree13.L 0x286e0002000e5008f40011000a0004f0000800040052400140027400020000800080036c00030024c0005004d0000f002c8005900020077f0050c0007) (PTree13.L 0x23d000c400080012003f300008002f00e44001b00030001e000e800020000800350000c00170000c000700008000500a1c000600a740bf9000380008)) (PTree13.N (PTree13.L 0x3042f800020002c00030000c00020017800020000800e90003c0003000340b57004880003000d400160003c00bc005d000170000c0002001000006) (PTree13.L 0xa00008000600008000c0006000090000800040012400020002c0186000340310005ec0142001700020000e800080003800200000c00020000c0007) (PTree13.L 0x19000800015003c003d4001440002001fc02170003c00040003000190001c0002001b802bf0000c002200008000400014000300bc8008b0000c0002)) (PTree13.N (PTree13.L 0x30000c00030007c009200020000600084002e0027400090145401a900008000d0001800030001000e8004a8005d0000c008d013340018000080002) (PTree13.L 0x45009b000130003800020c5ec001b000b8000700010001e0000c00230010c000500008000300040024c0000801070000800180000c00020000c000f) (PTree13.L 0xb0000800030020801f70000800d90001400080006c00160001000020000c000b0000801d5000080013005d0007c0001000020044c002e0013400e3))) (PTree13.N (PTree13.N (PTree13.L 0x2000800069000380022000080003000600003000d80002000d400030065000460039000030003000350086800790001807e600234007602efc0007) (PTree13.L 0x5a001bc006400058000200338010100008001300020016600008000300028000b0001c000200018000700308000205de400170001c0007005680018) (PTree13.L 0x50000c00120060000020001000020000800270002800a200178002e0002400020004400a80000c000e000840002000080625001b002f80001c002c)) (PTree13.N (PTree13.L 0x41a33000200000c002a000ec00050002800050031c086900008016800020002f000080009000a00058001d8000200008002c00008005700d540006) (PTree13.L 0x2000180da50000800d9000f000040005c0049015000098001b400030001000cd0004c0034009d80007000d4000300308000f000080066000100096) (PTree13.L 0x30037403670004c00d600054000c0000800080002c00050010400f70006c000e0000c03ee005340015001e8000600008004600008059f0055c0006)) (PTree13.N (PTree13.L 0xe0015800130000c000e002f0014b0000c00b50003400e8009800056000700006000d4019c00018000d00018001c000400002000080002000540003) (PTree13.L 0x200018003f000080020014f4030e01688000200188000e0003000360001c0002000140051002d40006011040008000400026011e80002000180008) (PTree13.L 0x600010014f0000801040002400020000c01190004c00050006c0071000080002000080026001c4001f003b4000c00108000d0020c004f001080004)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2d0000c00020000801ee0000800020000800130000c000e000a400ac000140003009b8000b00040000800010000a0008400020019c0004007240002) (PTree13.L 0x54001d80002001c000130019000020000c000400008046900008001700f9c000601b900003000a4000600008005b000980003000180002053a4000c) (PTree13.L 0x200008001c0013800050006400020000800040001800180019c0d1700028000c0002000440000c023d004480002005f4000200860013500030021a)) (PTree13.N (PTree13.L 0x3000140002000a80110000080002000200005002d000030218800020000c0003003f4000900124000e00b9000140000c018d0028000ef000680002) (PTree13.L 0x20029800030001c002d00014000300008000200560000500030007400048000400c2000ec00030002500008001200cc400180034800020013c007a) (PTree13.L 0x3000800002000a00002000cc00300001c000301004003700038000200064039e0005c4ad80011c00050000c007400008001b000080002000100003)) (PTree13.N (PTree13.L 0x20000800280000800780004800150085c009f000d000160000c00030004000030004c000d00014000200a84000c008a80035000300003000080003) (PTree13.L 0x30000800030000800020065800030493400040007c0146000280002000081cdf00048000300288000200034001500770005b00060025e0000c0067) (PTree13.L 0x30000800400000803a000010002a0000804ca000e800060000c0071000080030001f8008c00294001900050000a002fc0004000080007000140003))) (PTree13.N (PTree13.N (PTree13.L 0x20040800050003c07e5000780002005a800890001400230007c00030000c0019001cc002b000240346000080062000f000400000c0003001680003) (PTree13.L 0x60000c00321416400020006401260000c083c0006400330008c00450001000020001c000200010001d0035400020134800440000801e90047c0005) (PTree13.L 0x30002400880000c01f400904000c002fc007b0003400110011c000800014000200008000500100000e000080004012b0038b0032401600001c0010)) (PTree13.N (PTree13.L 0xe80000800d90004c026c018fc00030002400080820c00af00008023b0000800460003c00070000c04860008000520000800440007c06bf000080167) (PTree13.L 0x40000800030002c001300184015b0000c000200058000300050000200008000200008003800e3000070030c006200c68003700200001b000680006) (PTree13.L 0xa000d00008001000005001780002004e800fc000080008001dc0070002600002000080d7100030000e00018000d0050400050000800d60000c000f)) (PTree13.N (PTree13.L 0x200008000400010002500d680002001b0001302150030100a0001d400018033b0002800020005c003900ae8000900008002700014002d000180008) (PTree13.L 0x1dd000240008000c8001f0269400ed0000c0004000240008001b4000f003f8001100008000d00e8c0002008400002002180002005740136000c80003) (PTree13.L 0x40000800030000803040006c00020011400960006000320029000020002000030015800a200040000c001300004000f000110009c00420000c0002))) (PTree13.N (PTree13.N (PTree13.L 0x20000c006500040010c00008000d0000c00080033400020000805d10001400310011c00060001c0eb1009b4000f00010009700008003a000400009) (PTree13.L 0x1490007c001d0000c000a00038002e0000c02430035000020000802500001005f0005cc00140002c000800680001601b6c0022000240002000180002) (PTree13.L 0x205ca8005f00014007e0040c00030057800580002c00040006000b1003f400090000800670000c0053002f4000600068044b0016c00d6000080005)) (PTree13.N (PTree13.L 0xc000010016700008000c0000800090002800020054429010000800140026c00470000800080008000030000c00120000800020000c0027000280028) (PTree13.L 0x20000c00080000c00040000c0003001b400030015400d20372c00cc000140036000600003000a4005d0016c02c100018001200e900002003d00002) (PTree13.L 0x70001c000200008000300434004f0000801240003c000200ee001690013000040000c000500008001000288000e000700003000e000020029c0003)) (PTree13.N (PTree13.L 0x80000809260275800aa00008000300020001f0000c001a00008000900008006d000dc021200008001700008000300218000200034004000008000d) (PTree13.L 0x160000800170010000110064c00940000c02ce00054002f0000800020000c00940001001480000c000a0109000030016c00080000c000f000080005) (PTree13.L 0x80001c01c50000801ea0002000c40000800360002000130003c004d0001800050000800090000c001f000b800030000800020001c0003003900071)))))
private theorem primal3_ok_7 :
    ∀ α : ℝ, (161 : ℝ) / 200 ≤ α → α ≤ (83 : ℝ) / 100 → ¬ HasKrasikovDualCert 7 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 7) (dv := 4) (dj := 3)
    (p₁ := 161) (q₁ := 200) (p₂ := 83) (q₂ := 100)
    (D := 100000) (A₁ := 138598) (B₁ := 57238) (A₂ := 140010) (B₂ := 56254)
    (jTree := jPrimal3Tree_7) (vTree := vPrimal3Tree_7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_8 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24405051699482) (PTree13.L 0x545249a844a95) (PTree13.L 0x24459024948a0)) (PTree13.N (PTree13.L 0x9528a401698a4) (PTree13.L 0x248a9920145920) (PTree13.L 0x82019a02a828a)) (PTree13.N (PTree13.L 0x52aa06049024) (PTree13.L 0x1599a448944241) (PTree13.L 0x102610584a516))) (PTree13.N (PTree13.N (PTree13.L 0xa251656205401) (PTree13.L 0x15a05890424511) (PTree13.L 0x151024205916a2)) (PTree13.N (PTree13.L 0x4a828224901a) (PTree13.L 0x2544205a888964) (PTree13.L 0x19419164a90994)) (PTree13.N (PTree13.L 0x482215a949924) (PTree13.L 0x12156551064265) (PTree13.L 0x806a4aa928148))))
private def vPrimal3Tree_8 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x300008000200008000200080000400428000b0000c001a00118005b000880002004c400020003c000d000ac00030002400070002000020000c0002) (PTree13.L 0x2000f000130000800060013800080001c000200308011c00664000a0000800150001400020001000140281c0009000d001d90000800020025c00d3) (PTree13.L 0xa00008000f00008000300d5c00120001800030001c00230000c000200028005d0017000510000c000200008000e006ac001d00008001e000180152)) (PTree13.N (PTree13.L 0x200008000f0040c00240000c000b000440004007f001060002800020000800220015c000f000e800110000c000300028000200028002c000080003) (PTree13.L 0x20000800040000800290001000020017000840003c008c0000800050000c003100a28001d009b8000500128000b001a80015000280004000180003) (PTree13.L 0x30000c00020000c0003003d400020573c0003000080011000f001bc00144000200008013a02ac00018000200002000380084000300053000480003)) (PTree13.N (PTree13.L 0x870001800040000800520002c000f00430000b00008027900264003e00008000200090000300008000500174000400290001d00038000d000080051) (PTree13.L 0x40000800c70000800050000c00020000c0008000280010004c800b800008000400088000200018004d01b9400030030c0011003300004002080015) (PTree13.L 0x30000800020009c0003000b0000200ae40e7c00014005f0005000020000c00180006c00270001802b10003800160004800340000c0002000080004))) (PTree13.N (PTree13.N (PTree13.L 0x30003800020000800a300008000400018000800258000400008000d00008004400334000a000180002000180025000200c25000380073000b40006) (PTree13.L 0x129c00010006e00408000800050002400008000300264000b0012c00020000800060016c0003001280004002180008001380030000140352002740006) (PTree13.L 0x10d0006800070009801d800008001d006f8000e00018001000074000200008001f0000c000b0000c0006000080003004400006004c005630001c0007)) (PTree13.N (PTree13.L 0x201dd40002000180003000080002000ac000200008006500028000200024053c00204000300068000f0001c0051002d8000d0000c0002000840006) (PTree13.L 0x50000800060000800090003800050000800030008000020002000a9000180169003000091000c000110008c00050001c0010000080002000080006) (PTree13.L 0xd0004c000c001b801b2000940002000e800f200020000300024000b000180002000b801500000c0012000080003000100003006180048000080002)) (PTree13.N (PTree13.L 0x20000c000200058003f0001c000400050001c0010000050097c00bc0000800060001000030000c006c00248002d00008004100910000f000080002) (PTree13.L 0x270042c000c0001c000205af400130007000060000c000e00008001400098000300008000200020011500008007a0000800140000c00020000c000b) (PTree13.L 0x60000800030010000ea0000800750000c000500034000b0000c00020000800060000800cc00008000d0030800370000c0002001e40015000940073))) (PTree13.N (PTree13.N (PTree13.L 0x200040003e0002800120000800020003800030006c0002000580002002e40029001c80003000200019003c8003800018037d000f4003b017040006) (PTree13.L 0x2a000cc003700030000200160009200008000f0001400a10000800020001c000600010000200018000700164000202a2800100001c000500290000e) (PTree13.L 0x40000c000b0029000020000c0002000080019000180047000a8001800014000200020004e00008000b0004400020000802d1000e80168000180015)) (PTree13.N (PTree13.L 0x30c5f400150000800150008000040001800040017c03db0000800ab000140017000080007000700026000d4000200008001600008002c006780005) (PTree13.L 0x200010061f0000800760006800030003c001f009580050000c800020000c005c00034001b0043c000400064000300170000800008002c00010004a) (PTree13.L 0x300198019b0002c0058000340008000080007000280004000ac00730003c00090000801b60025c000b000f800040000800270000802c1002980006)) (PTree13.N (PTree13.L 0x9000a8000d0000c000a00154009000008006800024006c0048000290004000060007800c000010000700018000d000280002000080002000480003) (PTree13.L 0x200010001b00008000f0098c017b009bc0002000b0000900020001b0001800020000c0025001540006008540006000280014008180002000100006) (PTree13.L 0x40000c00bd0000800750001c0002000080086000280005000380034000080002000080016000d80012001dc0007000800009000e4002f0009c0003)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x170000c000200008010300008000200008000900008000c0005c004e0000c00020047c00060003000050000c0006000400002000ec00030032c0002) (PTree13.L 0x2c000f00002000e00009000c800020000c00030000801e200008000b00770000500d14000300044000500008003600048000300010000202648000a) (PTree13.L 0x200008000d0008c000400030000200008000300010000c000c405e500024000600014002200008010e002100002002840002003b000890001c0107)) (PTree13.N (PTree13.L 0x30000c00020005c00710000800020001400040018800030101400020000c0002001bc0006000a8000700530000a0000c00b900138006c000400002) (PTree13.L 0x20014000020001000150000c0003000080002002b00004000280035000240003005d000820001c0011000080009005a4000f001680002000900044) (PTree13.L 0x30004c00020006c00020005c001a000100002007ac001a0002400020004401910002c22a1000a0000400008004100008000c0000800020000c0003)) (PTree13.N (PTree13.L 0x200008001800008003200034000a0043c00530006c000b0000c00030001c00030003800070000c0002004900006003e4001d0001c0002000080002) (PTree13.L 0x3000080003000080002002c80002021f800030004c008e000180002000080d040002400030013000020001c000e0034c002d0002c01220000c0032) (PTree13.L 0x300008001d0000801a70000c00110000802530007c00040000c003600008001a0011400400012c000d00034000a001400003000080005000100003))) (PTree13.N (PTree13.N (PTree13.L 0x20020400030002c037f00040000200264004e0000c00100003c00030000c0010000e0001200014017c00008003600068001d0000c0002000b80003) (PTree13.L 0x40000c001a095b800020004400890000804280003400160004c001f0000c00020001000020000c0010001a00002008b000230000800ea002180004) (PTree13.L 0x20001800420000800e8003dc00070015800320001c000c0009000050000c0002000080005000a0000b000080003008d801c100188009e0001c000a)) (PTree13.N (PTree13.L 0x6900008006200028011d00b40000200018000603c1c004f0000801030000800200002400070000c01f70004000230000800220003403420000800b3) (PTree13.L 0x300008000200018000c000b4009a0000800020003c000300028000200008000200008002000674000400174002d00624001800118000e000340004) (PTree13.L 0x8000640004000780003000d80002002740071000080008000c800330015c00020000805ef00028000a000100009002700004000080065000080009)) (PTree13.N (PTree13.L 0x20000800030000c0010006480002000d0000a010500159004f000e00001401600001c000200030001a004e800060000800190000c0017000140008) (PTree13.L 0xe300018000800064001201178006d0000c0003000180005000c4000b001d8000800008000a007540002003880002000f800020028c00a5000600002) (PTree13.L 0x300008000300008017c0004400020008800430003c001f001540002000140002000b0004c000340007000840004000a000090005c001e0000c0002))) (PTree13.N (PTree13.N (PTree13.L 0x20000c00360002400780000800070000800050017000020000802de0000c001e0009000050001406d9004a400090000c004200008001a000300008) (PTree13.L 0x980004c000f0000800090001c001a00008010b001b000020000801200000c02d800268000c0002c000500304000e00c240011000140002000140002) (PTree13.L 0x2029f4002b0000c00340021c000300270002e00018000300030004c001e8000500008002d0000c002e0015c00040003c01df000ac0069000080004)) (PTree13.N (PTree13.L 0x590000c009a0000800070000800050001400020027412ba00008000f0012400270000800080006400030000c000900008000200008001a0001c0016) (PTree13.L 0x20000800050000c0003000080003000f80003000940062018c800660000c001a0003c000200060002e00094014700010000d0069c0002001ac0002) (PTree13.L 0x5000100002000080003001d000280000800880003000020071400ae0008c00030000c0004000080008001200007000340003000700002001640002)) (PTree13.N (PTree13.L 0x600008043d01148004d00008000200010001000008001000008000500008002f0006400f200008000e000080002000e80002000280022000080009) (PTree13.L 0xd00008000f0006c000b002f800470000c01530002c00160000800020000c00490000c00960000c0006007f80003000d00006000080007000080005) (PTree13.L 0x50001000cf0000800ec0001c005b00008001c00018000b00024002c0001000040000800050000c00110005800020000800020001800020018c0043)))))
private theorem primal3_ok_8 :
    ∀ α : ℝ, (83 : ℝ) / 100 ≤ α → α ≤ (22 : ℝ) / 25 → ¬ HasKrasikovDualCert 7 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 7) (dv := 4) (dj := 3)
    (p₁ := 83) (q₁ := 100) (p₂ := 22) (q₂ := 25)
    (D := 100000) (A₁ := 140010) (B₁ := 56254) (A₂ := 142878) (B₂ := 54338)
    (jTree := jPrimal3Tree_8) (vTree := vPrimal3Tree_8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_9 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x24405051689482) (PTree13.L 0x545249a844a95) (PTree13.L 0x26459024948a0)) (PTree13.N (PTree13.L 0x9528a401698a4) (PTree13.L 0x248a9920145920) (PTree13.L 0x82019a02a828a)) (PTree13.N (PTree13.L 0x42aa06049024) (PTree13.L 0x1599a448944241) (PTree13.L 0x902610584a516))) (PTree13.N (PTree13.N (PTree13.L 0xa251456205401) (PTree13.L 0x15a06890424511) (PTree13.L 0x151024205916a2)) (PTree13.N (PTree13.L 0x4a828224901a) (PTree13.L 0x2544245a888964) (PTree13.L 0x1a419164a90994)) (PTree13.N (PTree13.L 0x482215a949924) (PTree13.L 0x12156551064265) (PTree13.L 0x806a4aa928148))))
private def vPrimal3Tree_9 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x200008000200008000200034000200154000700008000500078001f000340002001c400020001400070004c00020000800030000c0002000080002) (PTree13.L 0x20000800050000800030005c00070000c000200108006800220000400008000600008000200008000600e2800030007c0007000080002002840045) (PTree13.L 0x70000800040000800020043000060000c00020000c000f0000800020001c002000008001f000080002000080007002a40009000080026000080072)) (PTree13.N (PTree13.L 0x200008000700174000e0000800040002400020029800640001000020000800100006400050007c00020000800020001800020000c000f000080002) (PTree13.L 0x20000800020000800080000800020008800230001c003100008000200008000d0029c00080033400020006400070008800070001c00020000c0002) (PTree13.L 0x20000800020000800020016c000202094000200008000800024002000068000200008006200fc0000a0000c0002000100031000100019000140002)) (PTree13.N (PTree13.L 0x80000800020000800260001c00050018400050000800fb000b40015000080002000280002000080002000840002001040007000140007000080022) (PTree13.L 0x20085c003c0000800020000800020000800030000c00050010c0047000080002000380002000080023000080002000f40007001200002000c40009) (PTree13.L 0x20000800020003400020003c00020037c064600008002400018000200008000b00038000e00008000e00018000b00018000d000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200018000200008002f000080002000100004000e4000200008000600008000d001440002000080002000100013000100459000180024000380004) (PTree13.L 0x6e100008002a0014800030002c00060000800020001000050006c00020000800040007c00020006c0002000a80003000e4001500008011b000d00004) (PTree13.L 0x40002c00040003c008800008000f000c400060000800060002c000200008000d00008000e000080004000080002001400004001cc022a0000c0004)) (PTree13.N (PTree13.L 0x200a3c00020000800020000800020003c000200008001e0001400020001401c8000b8000200014000800008001d000700004000080002000340004) (PTree13.L 0x20000800040000800050001c00030000800020002c000200010003600008008d001200036000540007000480002000080006000080002000080004) (PTree13.L 0x600024000700090009100030000200038003c0000c00020001000030001000020003c006e00008000500008000200008000200268001b000080002)) (PTree13.N (PTree13.L 0x2000080002000300013002b8000200024000d00048000200274003b00008000200008000200008001a000c8001100008001a000080008000080002) (PTree13.L 0x100014000050000c000202090000a0002800040000800050000800090004000020000800020000c001600008002300008000d000080002000080005) (PTree13.L 0x20000800020002c002e00008002a00008000200010000300008000200008000200008004d000080007001380013000080002000b0000700034002c))) (PTree13.N (PTree13.N (PTree13.L 0x200018001b0001400060000800020001800020002c0002000180002000080011000b8000200014000900838000f00010015d000480014000100004) (PTree13.L 0xc000480016000100002000680036000080009000080002000080002000100002000080002000100004000e4000200e280008000100002001100005) (PTree13.L 0x2000080004000cc000200008000200008000d00008001a0003c00050000800020000c00100000800070001800020000800e40005c005d000100008)) (PTree13.N (PTree13.L 0x204d74000c0000800080002800020000c00020009c014b0000800330000800080000800040003c000b0003c00020000800080000800110028c0004) (PTree13.L 0x200008021b0000800340004400020001c000a0031c002300008000200008001d0001c000a00150000200024000200078000400008000d000080019) (PTree13.L 0x20002000740001400180001c00040000800040001c000200058002c0001c00040000800a5000a4000400058000200008001000008003e000e40004)) (PTree13.N (PTree13.L 0x400038000600008000500058002f000080034000100021001b0000e000180004000380044000080002000100004000100002000080002000300002) (PTree13.L 0x400008000900008000500330008500324000200040000400010000700010000200008000d000740002001a800040001400080034c0002000080004) (PTree13.L 0x200008005500008002c00010000200008003000010000400014001300008000200008000a0004c0006000380003000280006000480015000480002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xa0000800020000800630000800020000800030000800070002800190000800020015400020001c00020000800020000c0002000700002001040002) (PTree13.L 0x130005400020000800030005000020000800020000800920000800040001c0002003e8000200014000200008001700060000200008000200fec0007) (PTree13.L 0x20000800040000800020000c00020000800020000800040004002080001c0002000080014000080007000c00002000e400020013400680000c0059)) (PTree13.N (PTree13.L 0x200008013a0002c0021000080002000080002000880002000080002000080002000880002000440002001ac000300008002900078002a000200002) (PTree13.L 0x20002000020000800060000800020000800020010c00020001c00120000c00020011800380000c0004000080003002300007000700002000300020) (PTree13.L 0x200024000200030000200020000a000080002000a0000900010000200024007d000100ce800030000200008001d000080004000080002000080002)) (PTree13.N (PTree13.L 0x200008000c00008000e0001c00030019800250002c00020000800020000c000200020000400008000200178000200174000c0000c0002000080002) (PTree13.L 0x2000080002000080002000d8000200b9400020002400350000800020000804950000c00020006c00020000c00080013000080000c0020000080011) (PTree13.L 0x20000800080000800680000800050000800ca00020000200008001200008000a0007400160005000040001c00070006c0002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x2000a800020001c012b000180002000b8002500008000a0001400020000800070005000060000c0082000080018000200002000080002000440002) (PTree13.L 0x200008000b037ac00020002800290000801c8000140006000180009000080002000080002000080008000a00002002d0000d000080059000a00003) (PTree13.L 0x20000c00090000800400016800030005c000e0000c00070003000030000800020000800030004c000700008000200198008e000880035000180004)) (PTree13.N (PTree13.L 0x200008002200010005f003d400020000c00030168c00330000801230000800090001000060000800be00018000a00008000b00010000600008003d) (PTree13.L 0x20000800020000800060002400320000800020001c0002000100002000080002000080010002040002000900011002180009000740003000140002) (PTree13.L 0x60001c0002000280002000540002000d000250000800060003c003f0008400020000801ed000140005000080006000080002000080028000080003)) (PTree13.N (PTree13.L 0x140000080002000080005001d800020004c000300008006f0011000540000c006e0000c0002000140009001f0000300008000d0000800070000c0006) (PTree13.L 0x80000c00060002000080072000250000800020000c0002000300006000ac0003000080006002b40002001100002000480002000ec0042000200002) (PTree13.L 0x200008000200008009a0002400020003800180001c000e0004800020000800020003c001b00020000300028000300050000300028000b000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200008001200010002f00008000200008000200068000200008012b00008000f0003400030000c02600015c00040000800140000800080001c0006) (PTree13.L 0x300020000600008000600020000c00008004a000a000020000800620000800d4000b000070001c0002001280007004b800060000800020000c0002) (PTree13.L 0x200f000010000080011000e80002000c000120000800020001800170009c000200008001f0000800160000c000200018009a0003c0021000080003)) (PTree13.N (PTree13.L 0x2000008002f00008000300008000200008000200030068300008000900058000a00008000600040000200008000300008000200008000e0000c0009) (PTree13.L 0x20000800020000800020000800020006800020002c001b00a04002400008000a000200002000280013000280002000080008001b80002000840002) (PTree13.L 0x2000080002000080002000a8000900008001c0001c00020021c003f0003800020000800020000800030006c0002000100002000280002000900002)) (PTree13.N (PTree13.L 0x3000080176005c4001c00008000200008000300008000800008000200008001000024004000008000600008000200044000200018000d000080006) (PTree13.L 0x7000080008000240007000f0001800008007d0000c0007000080002000080019000080027000080002003180002000600003000080002000080003) (PTree13.L 0x200008005000008005800018002200008000c0000c00040001000140000800020000800020000800070002400020000800020000c0002000840020)))))
private theorem primal3_ok_9 :
    ∀ α : ℝ, (22 : ℝ) / 25 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 7 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 7) (dv := 4) (dj := 3)
    (p₁ := 22) (q₁ := 25) (p₂ := 1) (q₂ := 1)
    (D := 100000) (A₁ := 142878) (B₁ := 54338) (A₂ := 150000) (B₂ := 50000)
    (jTree := jPrimal3Tree_9) (vTree := vPrimal3Tree_9)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_10 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686866a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x1514a848260205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558261a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x590494a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a542868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98261a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1620a098a94240)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5841226109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a99a469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x656992259202))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2102912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x1521816526a116) (PTree13.L 0x15a8802640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_10 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xb01d80007b005840024000ac00370000c002f00008004f0002003710000800060001400a20001c00430000c000400008000d0005400ed0000c0002) (PTree13.L 0x30002806f60000800ef0013c021e000500036002bc0004038c401cf0047c00590001800880005000620000c00020004c0003000080002000280013) (PTree13.L 0x200008008300400025b04214001200008000300044068d0000800020001000020000801d506640004900008013d000a0003000008017f000140177)) (PTree13.N (PTree13.L 0x1b009ac0008087c400d700024002200a6804f000b48000200008000a0000c01510044800350001000210019c013500008000200028004b000140004) (PTree13.L 0x6004a004bb0165800130001004fd0000c05f1010240004000b002b000008164414a701fc5000080010007a8000200008005c00008004800020003a) (PTree13.L 0xa0067c00020000c00020001004c6000f4000201b0400050155400140007c000300008008600028000200008000208500015a00294015300008001f)) (PTree13.N (PTree13.L 0x900054003000a9c004d0001000020006400020092c112a097e40049000100c87000080002000080005000080005001500eca008680077031600954) (PTree13.L 0x2000c400060000c000700010000200008000200078009400008067a0060408cb00cac00b60099c0010001f40610001500002000100002001980017) (PTree13.L 0x700010000200ae8000300044001f0456401970001c0002004b0000200dec00020000801ab00008015e00d44000200008000205a08000a001480338))) (PTree13.N (PTree13.N (PTree13.L 0xb00008000b002d00002000080002005b8000300008002e006ac00730000c00020012800020003c00130010800020000c02a406014002500114001a) (PTree13.L 0x3a001e40003016fc0002005cc00dd0003800030000805000006c00180003400030002800cb00110001d00008015a000080057000080002008a80005) (PTree13.L 0x1b0011c000200008000a006c8011b001b000020005422c0000d0096200320002e0000c000b01054001501e00004a0d7fc0002016080031000100010)) (PTree13.N (PTree13.L 0x20059c00030005c001106974002a000e80021009d80002055e8000300f5c00020000800020004000020003800cb0007c065100dac02440cc900002) (PTree13.L 0x2410042c006f00008006b0001000fb00560000500054000201200005c00018009a007b000050020c00ce00bec00020000800030002c0287007b0033a) (PTree13.L 0x2000080007000100066000080125000080006002280004009cc0039000ec00050000800b600108002300424000a004f002db099100002007700009)) (PTree13.N (PTree13.L 0x500014001800008001f199d001d40007c044d0002000e912ab403600000c000200020022800008000f0032c00020040405e20000c0002000080002) (PTree13.L 0x1204b0000020000803a50000c00060474c00400006400320004000020001c51800000800020074c000200008676101a7800080000c00f0000180037) (PTree13.L 0x300008022e0000c1e290006c0002000d403410008c00020003c0012002400007002e40002003040071000ac000600ed0000200008000c0001002fa))) (PTree13.N (PTree13.N (PTree13.L 0x2001e4002100024008000068030d000c40f970000800080007000bb0001c00030002c00020002c00ea00404004d000400269003f00002001e80002) (PTree13.L 0xf0000c00040000800020009c07200000800020004c0002075c4000c00064000b00070052a02b5400150334c0007012e009b7000100212007f00006) (PTree13.L 0x9b00387800d70000c0e8a00008005000b54000300140000f0019800050000c04310000800070000800020000800020012c0024005500031000080059)) (PTree13.N (PTree13.L 0x470052c001300b440002007b800340008c00e600e480002000c830b40000800a10035400020001000410010800020000800ce00010000403f300002) (PTree13.L 0x50000c00020007c0002018e025de01a00115d10f1400b900024001e000280002000080003012c0000200150008101ee80008000080021000e00007) (PTree13.L 0x20001c0003000d80bdb000f000030000800030000c00020007400320000c000b0000806ae0005c00b8000bc000200024034d00a78357801ea80212)) (PTree13.N (PTree13.L 0x30001403c5001540003000f40002000180003006e40d0a0000804d8000280036000d40003037ec00060011000070000805770001044b5005180026) (PTree13.L 0x3a000180034001140060036dc006a02ae80005000b005eb0010800020000800050000c00020014000020001800021026400050041c0062000200004) (PTree13.L 0x20000c0003001540003000c402e800008003b0005800020002800020001800020000c008d00014000300f8c0148000a402ee0b1ec002c001880041)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1b0033c0003000c4000200010000201d5c02430000c0006000e800020014c000a001d0001b00010004f0004000040005c00020004c077d000080002) (PTree13.L 0x710000800030002000220024c002526680000300008024500ed0002e00008000210df4000800008004f0429c00210006c00870026000030002001ec) (PTree13.L 0x8d0000800020000801ca0111c001d000180011000b000070029804ba00180053e021540157005a8000200248000301c40000200008007c0001c0003)) (PTree13.N (PTree13.L 0x5000540002035ac00b300bb40002001dc0002042200f3d0011000020000c0007001e400020090000020000800030002c000200030018f000300002) (PTree13.L 0xd0000c00680002800fc001bc00020033403eb001b405530001c00ed0005804ac02d7c00020000c001a001240002000bc0003051840005000980003) (PTree13.L 0x21029c000300018074600008007000c783186148700289006180a5a0000801d50000c000600064000a0004000850001000030095400af0005001a1)) (PTree13.N (PTree13.L 0x2080000801c601188050500050000201a8000020000c0015000fc000300274003f003940c0100028000900a7400230000c021d000a8000b00008009b) (PTree13.L 0x406f3c000600008000300218000200008000200010008c01db800ea000080002002ec00330019414aa000700007000080209079c4000c004940076) (PTree13.L 0x60000c000300018013a01080001d000380002000081d13002f000c10000800b30485405970000800380006817cc0008004060000c007f000480310))) (PTree13.N (PTree13.N (PTree13.L 0x2000080003000301315001540157005a80004007d000090001005bd0000c000200704000600084000c06ed40057000083f04007b400440000800e4) (PTree13.L 0x21a60001c05de06a20023301924001600008004200018012f000180541000080012002740226004cc00070000800040000c00020000807c40000c0004) (PTree13.L 0x3001b00004005d8000200444006b0000801170003400020000800020000800d5000180c920001c002e0000c0010000200018013b40002000c00003)) (PTree13.N (PTree13.L 0x20000800020002006b000008001b0005c00ba00068022b0084400020000807d5000f800110001c006e000080096000dc001a00018002700068000e) (PTree13.L 0x2170037800280001800060000800400000c000500080000300018004c0000802f6006f8015900008000200028000b002e8007d0002400020000c0051) (PTree13.L 0x1f0007000280004416380006400060000800020000800080001402170000815670056001d70001c001e0002000650068c030f009c80007001780046)) (PTree13.N (PTree13.L 0x61000080003004d829d50000c0007003c40004000b8007603d9000030000c00270000806160036c000f002c0000200050005a0001000690005400a5) (PTree13.L 0x23500514004700050001800008000d001e000ef0000836720000802dc0000801660002400020001c00e30001c07010000816de031ec001501de00002) (PTree13.L 0x40000800c100208003400008005800ff800b000008004c0002000060001c034500008002e00350006f006f400460028804620014c01660043800f8))) (PTree13.N (PTree13.N (PTree13.L 0x310000c0c5a095e802960000805c600008000400008161600024000200118025200620001500008000d00008001400848000b0007400040983c001a) (PTree13.L 0x20000800050001400040000801ac0045400020000c022e0103800a60000800090b41004f4000f8004300a4c00150004800180040c00030000c0002) (PTree13.L 0x1800b70000200a50000d000d800020033c004f0011c00460002c012b000080003003b000310000c00030000800140005c06d7002f4126b0005c0101)) (PTree13.N (PTree13.L 0xa800010000300010001600008000300008001300c204a88002cc000200ae8001d0555c22f612c300002000080004001e80015006a80018000380002) (PTree13.L 0x2000503a1d0000c156200010000300008000300358001200008055a0006001fb000b037da0008c032d000c8000401218000200010000300090000f) (PTree13.L 0x20000800020003c0002000540003003ec0002015a8002f03eac002c0000800030004000030001400030009c0030000080874000b00c830001001d0)) (PTree13.N (PTree13.L 0x2cd00010001b0000800120000c0007000a408c10001400d0022a80002000080258000100004000140002000ac000b0018800370002801c2004d00002) (PTree13.L 0xa00010000e00170001c008e0000200008000b00cc000030002001b20000c0002010f0038a002b800020435000080029c000e0001407800002004ea) (PTree13.L 0x20137401c400590002203138000200008030c00190001b0001000700000c0006000080012012f8002300008000200008000300008008e006940002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1e230012400020003401370006c004e00a08002800064009d0013c00e1002c400060229c00060001c00030002400130018c0002010180030000080008) (PTree13.L 0xde803d4400080d750001c0045800ae00070000300204065101028000200030002703fd0083d172f00003003640389000180c63000080002000080015) (PTree13.L 0x6a000200e0a00170000800f000002000080ea70002c00030000802b5001680003002dc05200000800030078c0019000080002000e800f80000801ad)) (PTree13.N (PTree13.L 0x3000080002013cc017a00020000300048000204f8c004b04a2c0003000580008000f801ae01d78000d004d8000d0000c01c2000cc002e0000c000d) (PTree13.L 0x2001640003000080006000080643016dc0006009a4000200ac405530004400030138000020146c0002000240008000bc001002a7800020000800f7) (PTree13.L 0x60039c00030037000020002c00c4000b0000801c1c00090000800fe097b0008e0000c34bc099f000090004400440001800371b6c80002000080006)) (PTree13.N (PTree13.L 0x60021800ef0003c00c80008c0003010e0000300054000a0000c0013000240007001e801c7005f4000700b5400bf001f80002000080010000080004) (PTree13.L 0x80008801f8002ac00380001800080557c003c00020010d004a00003000d80002000e8130f00034000400008000600b64009201628019d000080003) (PTree13.L 0x2014e800040000804f100ee000070000c2f5c000c000070001800770002c018d000c800440000c003d00238047c003400002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200170002e00050026c0001400090016c00d1000ac000600008000300028b6de0005000030000c0310000080045005fc00470000c000900fc40002) (PTree13.L 0x20003000943e98c00020005400060000c1ee4000b40002000080004000cc0b20002fc0002000080016006c0001f00010003800040059600490000e) (PTree13.L 0x3000e00067006d8024e029d0000700f540002000080010001d80002000180004001f8002a0047000440000800040236809fd000d00002000340021)) (PTree13.N (PTree13.L 0x20042c009a0000c1709043a0000b00024000307344001c0032c008200354005b000ec0263003288ad900020000200d8004cf00224003c00008002d) (PTree13.L 0x20000c00030000c002a0001000790003000020022800020001806cd000e800590117c051d0037800b30d724001c000080005005780002000080058) (PTree13.L 0xe00008000600110025a001d00002005c403f50000c0023001d0000201a8c0005007d40b050000c005400350000a0098800260013c00190000c0002)) (PTree13.N (PTree13.L 0x4000cc000200008000204d9000020010000ad06c4000030009c0a7d00008002f0012c00050000c026c01bc800650996003ba00050002c000f00460) (PTree13.L 0x32f00018003c0003800060000805e40054400090000801d30096c00040279c0002008b4040e0179400170003c06e8002c4000a00418000b0000807c0) (PTree13.L 0x2004d4000d002ac02290006c00030000800020068c00b200298001a01450000f00af80008000300008007140016000180002000b00003003801a4b))) (PTree13.N (PTree13.N (PTree13.L 0x3000080fcb0014000de00020001a0000c00020007c00060004406570000c0073000d000490009c0dde018500006045a4000300030003b00140000c) (PTree13.L 0x250003880029017c40002001ac00b8000100878004d80002000080411003ec137c00010000a0004000020024c02d50000800f0000100002002040002) (PTree13.L 0x30061001220010400020039c0002005c0004d00008001100074002c000dc004f0025800120001002ab00174000200058009200148001e0031002c3)) (PTree13.N (PTree13.L 0x8700008003800008007b006a000020003400030025014820000c00b60003c00b500014000500108001805ddc0003000140002000740214028840605) (PTree13.L 0x9000800af40000800070000827d7000d000430000801ea0030800cf0000808a300198008600a2400c70001c00070000c02ae02d3c00020000c0009) (PTree13.L 0xb0000800060016400040062000610000c12500006000090398c09550029800020001c0196000080002000480011001680421000180003003f40002)) (PTree13.N (PTree13.L 0x25100008096800244000e02e3c007100400000f00008009d00334000700010000400010076d0000c001107844000a002d8001100068001900008002b) (PTree13.L 0xe00114003700008000f00ad80014000200141023c0000a00008000a0001c00ce000ac00c500010000e00c9000ae002f8000a00008000200008004c) (PTree13.L 0x20001400b20000801ad0010c00830000c0093000b4000f00030007800450000400154000200008000500d780006003940002000680005000940137))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x20011c00050138c000400158008a003280005000640027000640003000900003000080002000b40008000080010000b8008800018000302f0c0002) (PTree13.L 0x200008000200008004c0046000a703a64015c003400c6000008000b003bc000200060000300070000b0000809300096000020001000020035c0003) (PTree13.L 0xbf0000c003400100000400fe4004f00008000c002240039003ac000300d5c00020003400fa0008c0003001e000020000c0002074a8000a00424000c)) (PTree13.N (PTree13.L 0x201ea0002102e6c0004001b0000200580000500028000300120000200e3c00020232800020000800230000c0055000080002000ec03b300048010d) (PTree13.L 0x300024072600060000200070000207ec40002000b400040000c0002000080004008780031000082dbd0054001380272c00600a6d8070c000ac0556) (PTree13.L 0x5000080003000080002003d0019300008000208a68000b00e2800120000830b80000800e9000080005034140002004fc00af000c000020078c0200)) (PTree13.N (PTree13.L 0x30004000c10059800a200014001f04fa00003001fc002308ee0003c0005000b5006e0000201b48000200674000700008002c000080004000180003) (PTree13.L 0x70000800f10000800020021000020002800020000800030000802ba00008002405e1400020032803ee001a000040032003e400008000d0004c0013) (PTree13.L 0x2000100cb8002a835ad011bc122400cd000020003c00e70000c013100b680002000080002015d400350093800020000c002a000680006006240022))) (PTree13.N (PTree13.N (PTree13.L 0x40000800030000800020000c001300ab4000200008039f000c442b70012c15a60121c0a180001426ac00008006e00050001600084001200014001b) (PTree13.L 0x200f04005d005a4007a00030000200670000300008002600514002700088000200054000200220007a008280003000080004000840bf4080380002) (PTree13.L 0x20001c000500008000200f400023000380731001b800230008000030000800020001800020078c000300c5c000213ba80016011f4001d004d00003)) (PTree13.N (PTree13.L 0x500008000300118000803204000200018000700128008a0004000bc00710002d00074000a02cec0165000080094000140002000440058007ac0002) (PTree13.L 0x65e009a0158b0000800a300014000300008084f0000800020000800320000801a2000c0000300058002e0030c000900074003b000080004001640003) (PTree13.L 0xf0003400150000800110000c02f700008063200008000d0005c0d2501078000500008032300008058f00030000300008012f0729c0123000200004)) (PTree13.N (PTree13.L 0x220001000040000c0176000080028000c8003b0000807ec00014003d0000863e2095d4000400010001e0025c0371000f000270001800020000c0002) (PTree13.L 0x70000c002400010001f20a8c0002000c407fe0000c00040009000280000800050001400020000c054e00400000301e10838a0000800cd00b440017) (PTree13.L 0x20000800020000c00030014400460001000030000c001d00a7c12c600c900002000600023006c0001106dd80002000680007000f40002000a80005))) (PTree13.N (PTree13.N (PTree13.L 0x20001c000200008002b00e740002001ac000a00008005f00008002c0000800020034800030000c03c6000080db90006c001a003d4002c0010c0016) (PTree13.L 0x1a0006c00290000800020001c000200964000a0003402dd0112000a2000d40044096c4000200008000d00c941e17000cc001e0000c055b000280073) (PTree13.L 0x80011000020011800070000c0084011e4004b00008001100364000200210017d0002400020000c003600008000200c34000200040013d0003c0004)) (PTree13.N (PTree13.L 0xb0ba080ac00000800020000800020042c02190000800030000800040ebf00a4800f4c00250001800120000c001d00d64000a000100002036700005) (PTree13.L 0x30001000020001000060003c013f0000800020004c008f1b9e000750063400020004c0093009e0036500018000300c4800020c230000200d180002) (PTree13.L 0x3000140002001ec0145000080003001bc15200012400130008c00020001000aa0089401dc00008001500008000200020000a0000c000b022840053)) (PTree13.N (PTree13.L 0x2380000800020034400020000c000200038000a0002c000205780000900f7400750008800160005c039b0140401f400008014c0311428160000c0002) (PTree13.L 0x2000100002000080005001a40003000a8003b0006000020027000b70001c000200834000400698005006bd4000300008017e004cc0022000180023) (PTree13.L 0x400528005900264011a00100000400008004f00104007a0000c0227006c0000200388000200010000300034000b00008017200c28011a0024001d8)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000f40003009fc000200bb00003001fc0019001b0000308284004a00044000c000080002000100050003240002000080019000080487000dc0025) (PTree13.L 0x7a00008011000274002200164015e0000c00820349455180269800060007800020002401ee0000c039d041c4004f000440023001ec000200138001b) (PTree13.L 0xc000100002005f00004019e000280000c015c000c400720023800020001c00d30234002820005c0002000b800150004000470000800020000803ca)) (PTree13.N (PTree13.L 0x700008b335000d4000c0007c00030003000030058c01c0000100002000180028000d401010025c019000128000300020000e000080281000080002) (PTree13.L 0x20000c002500134003c0006400fb0047801510011005fb0000800050000c0234022b00002016cc000200078000a0000800be00020000200050024f) (PTree13.L 0x1e00008065c00020006e00158000223b6c000200008a7f30003401630003001e10000c000307cdc00240006c000a0000803310000800c90000c0009)) (PTree13.N (PTree13.L 0x1d2000080005009400023011ec000900d7400520041c000200034035d00fc800c1001b400810001c000200268010b0001c0160000080003011b005a7) (PTree13.L 0x20000c001c0010c002f00008000400008000200008016302c4003f700008009e000982e2e0019002970542c06a90000c001a000600027017f0029d) (PTree13.L 0x20002800b100654000800018006200020013d0002800100044800020003800020001400020000800f00111000660000800630069c009c04a6002ea))) (PTree13.N (PTree13.N (PTree13.L 0x1db0e97000080082404f1000080004005500005002c80002000400006000b8000c005c800390020800020003c024d0016c0032008440002002040006) (PTree13.L 0x2b70000c0006001a40a06022ec00350000800090000c3a420046000020003c000200008085d0000800070008800030033c000200008019e0040c0034) (PTree13.L 0x801fd0001b022f40a4c0001804b409ba8357500050000300280007d0019002050006800040000c07120012c000212740000200b6c000200008000d)) (PTree13.N (PTree13.L 0x900008001700088012b033e400a50002000210000c000b000080009000100c320068403760015c000500ca8009a003b400aa000080003000080020) (PTree13.L 0xa001a4001700144004a0022405360002800de001cc000500054019f0000c0ce1009a400490000c00020003400020001c000a0000c00020005c0003) (PTree13.L 0x20038c041900078000302b3000020000c02d60009c022500148015200a400002006d41b0800008001d00008000500008102c000080045000080007)) (PTree13.N (PTree13.L 0x190000c000500008002e00008010c00e4404350036400760001800b20000800090002c000300008010202d6409b4004e0001b02a6800020000c000b) (PTree13.L 0x80014800850000c000307854007f057d4000200018000700e2800c504144001e007e800050009004031093400060000800020000800920017815a3) (PTree13.L 0xb000080003000d002c90000c00020000802ea00074000200008000a00e5c000601034001c00100000a00814061300008000201720000200f8c008e))) (PTree13.N (PTree13.N (PTree13.L 0xa013b801b6000ec0641001440002005cc0005001cc0002000141718001d8001f0000c003f0062c00020d6bc01190000800700000c0161000180002) (PTree13.L 0xa001440068000080004000b000040000800260012c000e006340d68000080003043c800040000c000200154001202ed001340000805c8025b40373) (PTree13.L 0x7000080002107b41990004e800340000800030000800e00003000380002c0003000d40adf00b1000160002000090000c0836002440b38000080060)) (PTree13.N (PTree13.L 0x300008004300008001f05d68002b000bc12f60043c07ed0001803790004c00050000c0c620000800030004c000c0002000230002c110100e7c0008) (PTree13.L 0x3000c800de0131818c40002c003f0000c000200650008500da000020000800d300038002d001500002000c0000a000480011005bc001a006ac0024) (PTree13.L 0x850005c8197200214000300060000700ff8000a000080002000f80055001c0061a000100002013b8008a002c800030000800020000800780094c0002)) (PTree13.N (PTree13.L 0x9001d8002c006880043001c800020000c00850002401cc0072c000c00190001f0028000b80001c0537000080007000080002000080007000f40005) (PTree13.L 0x301a500003000080003015c408380015c000300024000b01a7012d50010800060024c00690002402f9000080010001680b82001d80002000140232) (PTree13.L 0x20000c0004010b000660000800020000800f50001001c5007c0004c00024000300238005500008001e00040000900010000801ae40045002fc00a2)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x9f0008800070027400430000c001100084000300008002e0000c000a000080003010f8000e0059c00020000c000f00010055c001dc0002000080002) (PTree13.L 0x5500bfc000201304000200314000200350018f0000802960016400150000c00b301020000b00008001a0000800050012000650001411800000c0038) (PTree13.L 0x20040800020000835ee0000c000600018000200060002e0016009c90005800141e32c00220000c004e00008005800534000200a6c00050006c01a6)) (PTree13.N (PTree13.L 0x30000821fc001bc2f6b0010c0002000e80003030ac004e000440002000140002000080002004b4000304984005100020043e002a0067d0012c0002) (PTree13.L 0x21c004a8002d0000802dd00468083c01318001300b78000900030018200008001500f2000030000801360000c00190003400070009400020000c0059) (PTree13.L 0x5930019c000302944000300cc400050000800b7000840c1a0004000120365000090005c00020093000020000c115a00ce80a5300048006f0070c0002)) (PTree13.N (PTree13.L 0x30001000050003400f000008000201ea0018300c1400020099000020000800030012000cd00008000202e800008023d400e5000c00008000080002) (PTree13.L 0x20043028600000c0003000bc00dc0003c042e0001c00020002800670013401c80000c1da20000c328400560017300194015c0003405e9003bc0002) (PTree13.L 0x120002002af0000c06e6000f000020001c000300244001000100002b000080002001d8004f00a100003003040ba100c380004005a0009c002200003))) (PTree13.N (PTree13.N (PTree13.L 0x200494000d0007822dc081e80003000540ce90087800030008800030000c000200a54000300008007b0000c000b0000c00020005803130013c000f) (PTree13.L 0x1930060400120000c0c5000008427b0000c43770003400020000800020000c000300008004a00030000d006ec00f7171c4000f001c00009000080002) (PTree13.L 0x20000c00020002800020000800090001000020000c000d0006c0002006b8009b000080002026d8043200074001c0222408f10000c0051004500002)) (PTree13.N (PTree13.L 0x1ad80008001e60000c00e101c34001406fc40002005ec000900008000206154000c00008012f0000c0008000080011039bc0003018c015b6000080023) (PTree13.L 0x130000c021f0022000020044801890000c00080000c002000008000200030007700038002e00fb00029001f4002903ca8000a0003800ac01c300002) (PTree13.L 0x20000800060000819af0001004b80001000280000c002b00008017c00b84000d0027c000b0000800120000c009c004fc000300d1c0002001900002)) (PTree13.N (PTree13.L 0x7000080003095d8000c00818005d0019000140000804fc026d000020001800020018000070002401d60001000030112000050002400f800b480003) (PTree13.L 0x200684015d0000c00040004000030000800040002c000200008001a00014000700060003c01d9000240001000070020c0294013d400db000080002) (PTree13.L 0x20001403b10000804ec0002c00cf00ad800190005407db0000800020000800020000802970000c0053000080011001580003003e00041000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000801010000c0019000200071086000008000c811c00033000380033c00020000c23f300484013b0001800280000c000200e100083) (PTree13.L 0x20026802ad000100003064dc01220001400020007c009d0000c01b90004800020001400a800048000800b4000020000800020007400020000c0002) (PTree13.L 0x204ccc000b00014006900d68016203c8c00b0005700005012a00002000380003000080002001680002005480002002c4046f0002c0003012e40003)) (PTree13.N (PTree13.L 0x14301c1000ba00018021d0000801b100014001b003fc000200014000901000004600008008d03430000201c80221a0004000020112801a2000080002) (PTree13.L 0x300140001a0000800020000c0b1d00320007e05f8400090000c00650005000020022c000d0000c003400070000400168003d02a9c000d0000c0062) (PTree13.L 0x30078800020000800850006c004b001e8001e001800002003fc0033000a402a600174019400a100002000c0005a0040000060026c0025002380005)) (PTree13.N (PTree13.L 0x200008047900008002400008000b0011000050160000da00008000200058005a000440021008c40010000400168005600017004bc0010000080009) (PTree13.L 0x130411c001600314001800444000a000140cfd00070000f0001800250010c0002003c00002007000002005980006000140004000d8013e000b00002) (PTree13.L 0x2004d802ee0039001000006000d00001000020001c00020000800070051c00070000c006f0001000480004c0006000080002000200003000b40039))))))
private theorem primal3_ok_10 :
    ∀ α : ℝ, (81 : ℝ) / 100 ≤ α → α ≤ (203 : ℝ) / 250 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 81) (q₁ := 100) (p₂ := 203) (q₂ := 250)
    (D := 100000) (A₁ := 138880) (B₁ := 57040) (A₂ := 138992) (B₂ := 56961)
    (jTree := jPrimal3Tree_10) (vTree := vPrimal3Tree_10)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_11 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686866a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x1514a848260205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558261a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x590894a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a542868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98261a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1620a098a94240)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5841226109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a99a469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x656992259202))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2102912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x15218165a6a116) (PTree13.L 0x15a8802640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_11 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xb0181000690047c002100090002f0000c00280000800400002002d60000800060001000860001800360000c000400008000b0004800c10000c0002) (PTree13.L 0x30002405a50000800c20010401be00044002d00240000402e500176003b8004800014006e00040004f0000c0002000440003000080002000280010) (PTree13.L 0x200008006a0033c01eb035b000100000800030003c055000008000200010000200008017d053780040000080102000840027000080138000100133)) (PTree13.N (PTree13.L 0x16007e4000706e6000b000024001b0087403f70092800020000800080000c011100378002b00010001d0015400ff00008000200024003b000100004) (PTree13.L 0x5003c003d50122800110000c040a0000804d400d1400040008c022e00008122310d5c19e100008000e00638000200008004b00008003b0001c002f) (PTree13.L 0x90054800020000c00020001003da000c4000201610000501160001100068000300008007100024000200008000206be0011a00220011600008001a)) (PTree13.N (PTree13.L 0x90004c0027008b8003e0001000020005800020076c0de107b44003c000100a24000080002000080004000080005001100c0b006e0006302818078f) (PTree13.L 0x2000a4000500008000700010000200008000200068007800008053d004e8072900a640096007c8000e0019404ed001240002000100002001500015) (PTree13.L 0x6000100002008e80003000380019038b0014a000180002003d0000200b50000200008015a00008012000ac8000200008000204988000a0010c029f))) (PTree13.N (PTree13.N (PTree13.L 0x900008000b0025c00020000800020049c00030000800260056c005e0000c0002000f00002000340012000d800020000c022a04e400020000e80016) (PTree13.L 0x300018c0003012e40002004b400b400030000300008040f0005800140002c00030002000a6000e0001800008011e00008004a000080002006fc0004) (PTree13.L 0x18000e400020000800090059400e5001640002000441c40000a8079c0028c002600008000900d3800120183c003e0afac0002011d4002900010000d)) (PTree13.N (PTree13.L 0x20049400030004c000e055d80024000bc001c008140002045ec000300c8400020000800020003400020003400a50006c051e00b1401d40a64c0002) (PTree13.L 0x1d300360005a0000800580000c00d100468000400048000200ebc004c00018007c006400005001b000a9009c400020000800030002c020b0063c029c) (PTree13.L 0x20000800060001000530000800ee000080005001c40004007f8002f000c00005000080093000e0001e0036400090040c025307c9400020061c0008)) (PTree13.N (PTree13.L 0x400010001400008001a14df8017e0006c037e0001c00c00f39402be0000c00020001c01c100008000e0029400020034404c80000c0002000080002) (PTree13.L 0xf03d1800020000802f70000c0005039fc003400058002900038000200018422a000080002005ec000200008543a0157000070000c00c400014002e) (PTree13.L 0x30000801c60000c18920005c0002000b002a4000740002000340010001d4000600268000200274005d00090000500c04000200008000a00010026f))) (PTree13.N (PTree13.N (PTree13.L 0x200188001c000200069000580278000a40cae0000800060005c009c0001800030002800020002400c000354003f0003401f4003400002001900002) (PTree13.L 0xe0000c00030000800020008005cc00008000200040000205fe0000a00054000b0005c042e023280011029f0000600f5807e70001001b1006700005) (PTree13.L 0x7e102e1800b00000c0bcd00008004200938000300104000c0015000050000c036500008000600008000200008000200100001e0044c002900008004d)) (PTree13.N (PTree13.L 0x3b00434001000914000200654002c0007400bb00b8c0002000a827aa000080084002b00002000100035000d800020000800a8000080004033700002) (PTree13.L 0x50000c0002000640002014481ee3015280e220dd88009700024001a00024000200008000300f2c000200114006901920000700008001b000b40006) (PTree13.L 0x2000180002000bc09a2000c400030000800020000c00020006400290000c0009000080567000500098000a000020002002ac008882b77018e801b0)) (PTree13.N (PTree13.L 0x3000100311001140003000c800020001800030059c0a910000803ef00024002d000ac000302d800006000dc00060000804730001037f600428001f) (PTree13.L 0x3000018002f000e0005002c680058022e400040009404d2000d800020000800040000c00020010c00020001400020d2a400040036000520001c0004) (PTree13.L 0x20000c00030011c0003000a002670000800310004c00020002400020001800020000c007400014000300cc0010b000880261091480024001440036)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x17002a40003000a800020000c0002017e401db0000c0005000cc00020011400090017c00160000c00400003800040004c000200040061b000080002) (PTree13.L 0x600000800030001c001d001e0001f1f54400030000801d600c1000250000800020dc3400070000800400363c001b00060006d001ec00020001c018a) (PTree13.L 0x7400008000200008017700e00001800018000e0009000060022003da00138044201b2401180049c0002001e800030170000020000800650001c0003)) (PTree13.N (PTree13.L 0x400048000202b7800930098c0002001880002035e40c6e000e400020000c0006001900002007580002000080003000280002000280142000280002) (PTree13.L 0xa0000c00560002400ce0016800020029c03310016804540001c00c00004c03cd024e800020000c0015000f40002000a80003042100004000800003) (PTree13.L 0x20d20400030001805ea00008005c00a20284810bac020c004ec086900008017c0000c000600054000900034006c000100003007900090000440151)) (PTree13.N (PTree13.L 0x1a600008017300e4804170004400020158800020000c0012000d00003002000034002f009ce0002400080087c001d0000c01b500088000a00008007f) (PTree13.L 0x405aa00006000080003001b400020000800020001000720183800c000008000200264002c0014c10c30005c00060000801a806330000a003b80060) (PTree13.L 0x60000c000300018010000d5400180003400020000817a000280009c00008009303adc048300008002f0005813510006c03420000c006a00040027a))) (PTree13.N (PTree13.N (PTree13.L 0x2000080003000280f8e0011401180049400040065c00080001004b30000c0002005bc000600078000a05a2400480000833400064000370000800ba) (PTree13.L 0x1b570001804c8055f001c90147000120000800380001800f600008044b00008000f0020001c1003e8000600008000300008000200008064f0000c0004) (PTree13.L 0x2001680003004c0000200374005c0000800e40002c00020000800020000800b2000140a3b0001800270000c000f0001c00150100c00020009c0003)) (PTree13.N (PTree13.L 0x20000800020002005830000800170004c00990005401c5006c0000200008065d000d0000e00018005c00008007a000bc001600018002000058000c) (PTree13.L 0x1b9002dc00210001400060000800350000c00040006c000300018003f000080272005ac011b0000800020002400090025800660002000020000c0043) (PTree13.L 0x1a00064002100038120a0005000060000800020000800070001401b400008116600458017e0001800190001c005300558027a007e4000600130003a)) (PTree13.N (PTree13.L 0x51000080003003f822180000c00070031000030009800600320800030000c00230000804ec002c8000d00248000200044004a000100056000440087) (PTree13.L 0x1ca00424003b00044001400008000c0018800c3000082c4c0000802590000801240002000020001800ba0001805b0000081299028900012018400002) (PTree13.L 0x300008009d001ac002a00008004800d10008f00008003e0001c00060001c02a7000080027002ac005e005b8003a0020c038d0011001270036800cb))) (PTree13.N (PTree13.N (PTree13.L 0x290000c0a0907a24021a0000804b2000080004000081201000200002000f001e5004f4001200008000c000080010006bc000a00060000407bf80017) (PTree13.L 0x20000800050001000030000801640037c00020000c01c200d340088000080008092100408000d000380086000120003c00150034c00030000c0002) (PTree13.L 0x150096000020085c000b000b00002002a40040000e4003a0002800f1000080002002f800290000c00030000800110004c0591002740ef70004c00d2)) (PTree13.N (PTree13.L 0x890001000020000c001300008000300008000f009d83c8a002500002008dc0018045681c790f4640002000080003001940012005680013000300002) (PTree13.L 0x2000442f3d0000c11650000c0003000080003002c0001000008045700050019d000982d8f000740298000a4000400e9c00020000c000300078000e) (PTree13.L 0x2000080002000340002000480003003300002011a0002703308002600008000300034000300010000300084002a0000806f5000940a2c0000c0179)) (PTree13.N (PTree13.L 0x24500010001600008000f0000800060008407230001400a901c3000020000801e600010000400014000200090000900144002e000240172003fc0002) (PTree13.L 0x800010000d0012c001b00744000200008000900a5c00030001c015f0000c000200df802de002380002036a800070021c000c00014061d0001c03fc) (PTree13.L 0x200fd8017000484001e0284800020000802860014c001700010005b0000c000600008000f00f60001d000080002000080003000080078005580002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1890000f0000200030010100058003f0082800230005000800010c00b100248000601c2800050001c000300020001000140000200d140028000080007) (PTree13.L 0xb41031bc00070b00800180038c008e000640003001a0052400d1c00020002c0021033f006b412f000003002c002df000180a10000080002000080012) (PTree13.L 0x570001c0b7100128000700c280002000080bdb000280003000080234001280003002500430000080003006240016000080002000c000cd000080161)) (PTree13.N (PTree13.L 0x30000800020102c01310001c000300040000204080003e03c6400030004c0007000d00160017ec000b003f8000b0000c016d000b400260000c000b) (PTree13.L 0x200124000300008000600008051a012c40006007dc0002008bc045000038000300fd000020109400020002400070009c000e0229000020000800ca) (PTree13.L 0x6002ec0003002cc00020002400a4000900007016d000070000800ce07b7c00740000c2ac307cf000080003c0039000180030165000002000080006)) (PTree13.N (PTree13.L 0x6001bc00c20003000a200078000300dc400030004800090000c0011000200007001980179004dc000600934009d001a4000200008000d000080003) (PTree13.L 0x700070019e00238002d0001800080458800320002000db003c00003000b00002000c00f8b000300004000080006009440077011f4014f000080002) (PTree13.L 0x2010f4000300008040200c1400070000c2691000a40006000180061000240141000ac00390000c0034001d003ad002a40002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20013800260004401f80001400080012c00ad0009000060000800030002495530004400030000c027f00008003a004e4003a0000c000800cd40002) (PTree13.L 0x200028007a32f4800020004800060000c192e000940002000080004000a8090f00268000200008001300588001a00010002f00038048a003b4000c) (PTree13.L 0x3000bc00550058c01df021e8000600c80000200008000d0018400020001800040019c0022003a0003900008000401ce0081e000b0000200030001b)) (PTree13.N (PTree13.L 0x200364007d0000c12a8036e4000900020000305dc0001700294006a002ac004d000c001f10029c71310001c000200af003ed001bc0031000080025) (PTree13.L 0x20000c00020000c00230001000650002c0002001c0000200018058c000c0004c00e200429002d400910af7c0018000080005004740002000080049) (PTree13.L 0xd000080005000e001ec0018c0002004b003350000c001e0017c00020157400040065c08ee0000c0044002c40008007e4001f001000015000080002)) (PTree13.N (PTree13.L 0x4000ac000200008000203efc0002000d4008d0582800030008c0885000080026000f800050000801f90167c005307d440308000440024000d00390) (PTree13.L 0x2960001800310003000060000804c8004400008000080178007ac00040201c00020072803560132c001400038059c002440009003540009000080646) (PTree13.L 0x2003ec000b0022c01c10005c000200008000200560008f0022400180109c000d008f800070002c0008005c40012000180002000940002002dc1576))) (PTree13.N (PTree13.N (PTree13.L 0x2000080ce30010400b90001c00160000c00020006800060003805310000c005f000b0003b000840b47013bc0006038d800030002c003100108000b) (PTree13.L 0x1e0002e000210134c00020015c00970001006e6003f4000200008034c0033c0fd70000c0009000380002001e0024c0000800c5000100002001ac0002) (PTree13.L 0x3004f800ec000d40002002f80002004a8003f00008000e000600024000bc0041001f4000f00010022d0013000020004c00780010c0019002880245)) (PTree13.N (PTree13.L 0x7100008002f0000800640056c0002000300003001e410a20000c0095000340093000140004000dc001304c7000030001400020006001b4020d804e8) (PTree13.L 0x90007408e1000080006000082073000b400370000801920027c00aa0000806fa0014c006e0083800a20000800070000c022d024c400020000c0008) (PTree13.L 0xa0000800060012c0004004f800500000c0ef900054000802eb007980021c00020001c014a00008000200040000e0012403590001800030033c0002)) (PTree13.N (PTree13.L 0x1e40000807a8001dc000c02590005c0033c000c00008007f0029400060001000040000c06050000c000f062ac000800254000f000580016000080025) (PTree13.L 0xc000f0002e00008000d008d000110001c010a01d2400090000800080001800a80009400a20000c000c00a58008e002700009000080002000080040) (PTree13.L 0x2000140093000080160000e0006b0000c007700098000c00028006300380000300118000200008000500af40006002f400020005800040007c0106))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000f0000400ff800040012c00720029400040005c00200005400020007c00030000800020009c000700008000f00098006f000140003026600002) (PTree13.L 0x200008000200008003d00390008802f9c011c002b40a1700008000a0031000020005000030005c000a000080778007a80002000100002002c00003) (PTree13.L 0xa00000c002a000d4000400ce0004000008000a001bc002e002f8000300ab000020002c00cc0007800020018c00020000c000205f1c000a00358000a)) (PTree13.N (PTree13.L 0x2018f4001d025c80004001640002004740005000240003000e8000200b90000201cb0000200008001e0000c0045000080002000c402fd0004000de) (PTree13.L 0x30002405c80005400020005c00020674c00020009400030000c0002000080004006e4002800008253a00440010001fa40052087a005b60008c0452) (PTree13.L 0x500008000300008000200318014a00008000207058000900b84000f0000827bf0000800bd00008000502a8000020040c008f0009c00020062c01a1)) (PTree13.N (PTree13.L 0x300038009d00490008400014001a040b00003001a4001e073f40031000440096005a000020163c00020053c0006000080023000080003000180003) (PTree13.L 0x60000800c5000080002001c0000200028000200008000300008023300008001d04c4c000200294033400158000400290032c00008000b000400010) (PTree13.L 0x2000100a59002282bb200e580ec300a6800020003800bc0000c00fa009380002000080002011bc002c0077800020000c0022000540005004fc001c))) (PTree13.N (PTree13.N (PTree13.L 0x40000800020000800020000c000f008a800020000802f3000a03667000f4119d00eb80836000141f9000008005a0004400140006c0010000140017) (PTree13.L 0x200c28004c004a0006300028000200530000300008001f004300020000780002000440002001bc00640069800020000800030007409bd068400002) (PTree13.L 0x200018000400008000200c54001f0003005d900170001d0006c000300008000200014000200618000300a14000210068001300e980018003ec0003)) (PTree13.N (PTree13.L 0x4000080003000e40006028c00002000140006000f4007200034009e005b8002500060000902494012200008007a0001400020003800490064c0002) (PTree13.L 0x52e007cc11a60000800860001400030000806bd00008000200008002a000080155000a80003000480026002780008000600031000080004001340003) (PTree13.L 0xd00030001300008000e0000c026600008050600008000b0004c0aba00d68000400008028e0000804850002800030000800f705d3000eb0001c0004)) (PTree13.N (PTree13.L 0x1c0001000040000c0134000080021000ac003200008066800010003300008514b07a0800040000c001a001f002cd000cc00200001400020000c0002) (PTree13.L 0x60000c001f0000c00191a9000002000a0067f0000c00040007800200000800050001000020000c0450003440003018546b3c0000800a9009240013) (PTree13.L 0x20000800020000c00030010c003b0001000030000c0018008a00f4c00a38000200050001d0057c0010059900002000580006000cc00020008c0004))) (PTree13.N (PTree13.N (PTree13.L 0x200018000200008002300bd40002001680008000080051000080025000080002002a400030000c0313000080b2a0005c00170031c0025000dc0014) (PTree13.L 0x1700058002200008000200018000200798000a0002c025600dd40083000b0003907a80000200008000b00a2c187b000ac00190000c045700024005e) (PTree13.L 0x7000e00002000e400060000c006d00ec0003f00008000f002c40002001b001390002000020000c002e000080002009ec0002000380100000300003)) (PTree13.N (PTree13.L 0xa096d408bf0000800020000800020036401b50000800030000800040bffc085e00c68001e0001400110000c001800adc000900010000202c480004) (PTree13.L 0x20000c0002000100005000340104000080002000400075167dc005f0051400020004000780080402c200014000300a08000209e24000200aa00002) (PTree13.L 0x3000100002001a4010900008000300168112e000f4001200078000200010008c006f401820000800120000800020001c00080000c000a01c240044)) (PTree13.N (PTree13.L 0x1cf000080002002ac00020000c000200030000900024000204730000800c8c005f0007000140005002eb01074019500008010c027e820a40000c0002) (PTree13.L 0x2000100002000080004001540003000900030000540002002000095000180002006b400040055c0041057b80003000080137003f8001c00014001c) (PTree13.L 0x40042c0047001f000e5000d00004000080042000d800640000c01c80058c0002002e800020000c00030002c000b00008012b00a0400e4001d8017e)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000d40002008100002009800003001a0001500160000306a64003e0003c000b0000800020001000410029000020000800170000803b4000bc0020) (PTree13.L 0x630000800e100200001c00120011c0000c006c02a88454701f4800050006800020002401900000802fa0356c004000038001d001940002001040016) (PTree13.L 0xc000100002004d40004014fc00210000c011c000a00062001d800020001800ac01ce002090004c000200094001200034003b00008000200008030f)) (PTree13.N (PTree13.L 0x600008923e000b8000b0006800030002c000300480016d000100002000140022000ac00d2001f4014a000fc00030001c000d000080209000080002) (PTree13.L 0x20000c0020000fc00310005400cb003ac0112000e404d80000800050000c01cc01c4c000201284000200068000900008009b0002000020004001e1) (PTree13.L 0x1900008052d0001c00590011800021d084000200008890a0002c01230002c01860000c0003065a8001f0005800090000802970000800a50000c0008)) (PTree13.N (PTree13.L 0x17a00008000400794001d00eb8000800af000440036400020003002ba00ccc009c00168006e000180002001f800d700018011f00008000300e500494) (PTree13.L 0x20000c0017000dc0027000080004000080002000080120023e403350000800820007c25a400144021c04478056e0000c00160005400220136c0223) (PTree13.L 0x20002000900052c00070001400500001c010100024000e0038000020002c00020001000020000800c500de0005300008005200568008203cc00262))) (PTree13.N (PTree13.N (PTree13.L 0x1830bdf40008006a4040400008000400450000500250000200038000500094000a004b8002e001b000020003401de001280029006d00002001980005) (PTree13.L 0x2350000c000500154082501c74002b0000800080000c2f520039400020003400020000806c2000080007000700003002b0000200008015100358002b) (PTree13.L 0x7019b8001701c58085f0001403d207ef42b9d0004800030020800650014801a30006000040000c05bc000f000020f0cc000200948000200008000b)) (PTree13.N (PTree13.L 0x90000800140007000f602a4c008a00020001b0000c000b0000800090001009e80054c02d500120000500a40007d00300008900008000300008001a) (PTree13.L 0x90016000140010c003e001bc04430002000b60017800050004801500000c0a84007dc003d0000c00020002c00020001800080000c0002000500003) (PTree13.L 0x2002e003560006400030230400020000c024d0008801be0010c01140086400020058415fc000080019000080005000080d37000080038000080006)) (PTree13.N (PTree13.L 0x160000c00050000800270000800db00ba00369002bc00660001400920000800070002800030000800d1024c007e4003fc00170227c00020000c000b) (PTree13.L 0x80010c006c0000c000306174006704730000200014000600b9000a4034f000190069800050008003400d77c0005000080002000080076001341197) (PTree13.L 0x9000080003000ac024200008000200008025d00068000200008000a00bb0000500d480017000d800090069404f0000080002012cc000200cb80074))) (PTree13.N (PTree13.N (PTree13.L 0x900fe80168000c0050f0010c0002004b000050017400020000812cf00180001b0000800340050400020aed000e600008005b0000c0120000140002) (PTree13.L 0x9001140055000080004000940003000080021000f8000c005140ae80000800030370800040000c000200118000f025ec00fd0000804ae01eb802cf) (PTree13.L 0x70000800020d75c14d500400002c0000800030000800b600028002e000240003000ac08e00090000130002000090000c06a7001dc092100008004e)) (PTree13.N (PTree13.L 0x300008003700008001a04c1c0023000980f660038006700001402d10004400040000c0a1500008000200040000b00020001d000240dd900bd80007) (PTree13.L 0x3000a800b600f7414240002800360000c000200528006d00b0c00020000800ab0003000250011800020009c00090003c000e004b800160057c001f) (PTree13.L 0x6c6004b814af001b4000300050000600cf40009000080002000cc00460017404fe0000c00020100c0071002440003000080002000080065007880002)) (PTree13.N (PTree13.L 0x80018400270056800380017400020000c006f000200177005e8000b00148001d00214009800018043f000080006000080002000080006000d40004) (PTree13.L 0x3015680003000080003011b406ad001200003000200009015780f69000d40006001dc005600020026c00008000e00124096b0017c00020001001cb) (PTree13.L 0x20000c000400dbc00550000800020000800ca00010017100650003e000200003001d8004500008001a0003800080001000070160400390028c0084)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x880007400060020400370000c000e0007400030000800250000c000900008000300dcc000c004a000020000c000e0001004600018c0002000080002) (PTree13.L 0x46009b8000200f780002002800002002b401470000802210012c00130000c009300d200009000080015000080005000ec0053000140e3f0000c002e) (PTree13.L 0x2003500002000082c050000c00050001400020005400260012407f60004c00111899c001e0000c003f000080047004340002008840005000580156)) (PTree13.N (PTree13.L 0x3000081ba30016c26a9000ec0002000c0000302770003f000380002000140002000080002003d8000303bd000420001c0374002240547000f80002) (PTree13.L 0x1b7003c8002600008025a003a406ba00f9c00110095400090002c013a00008001100c4800030000800fa0000c00140002c00070007c00020000c0049) (PTree13.L 0x4880015400030218c000300a4c00050000800960007009d700034000f02c0800080005000020077000020000c0e1700a94086800040005a005b80002)) (PTree13.N (PTree13.L 0x30000c00050002c00c3000080002018c8013c009d40002007cc0002000080003000f000a9000080002025ec000701d3400b8000a40007000080002) (PTree13.L 0x20036820bf0000c00030009c00b3000340366000180002000200055000f801720000c18160000c292400460012b0014c011d0002c04cc003040002) (PTree13.L 0x100001c022e000080598000c80002000180003001d8000d000d00023000080002001800044008340003002740969009f00003004b00085001b80003))) (PTree13.N (PTree13.N (PTree13.L 0x2003bc000b000681c4e069e40003000480a7e006f000030007400030000c00020085800030000800660000c000a0000c000200048027f00108000c) (PTree13.L 0x147004e4000f0000c0a010000836310000c36d50003000020000800020000c000300008003e00028000b005a000c912c44000c001740008000080002) (PTree13.L 0x20000c000200024000200008000800010000200008000b0005c000200584007f00008000201fe4036b00068001701bc007450000c0044003840002)) (PTree13.N (PTree13.L 0x15d300070018d0000c00b5016e4001105b100002004cc000800008000204ed8000a0000800f70000c000700008000f02f0c00030142011a800008001e) (PTree13.L 0x110000801c2001b400020038001350000c00070000c001a0000800020002c006100030002600cc40022001a0002203168000a00030008a016ec0002) (PTree13.L 0x20000800060000814ce0001003d60000c00220000c00240000801360097c000b00200000900008001000008008000408000200aac00020014c0002)) (PTree13.N (PTree13.L 0x600008000307a08000c0068c004c00148001300008040f01f80000200014000200138000600020017e00010000300df400050002000c9009280003) (PTree13.L 0x20054c011b0000c000300038000300008000400024000200008001500010000600050003201824001e000100006001ac021b0102000b7000080002) (PTree13.L 0x20001003030000804020002400a9008c400160004406720000800020000800020000802210000c004700008000e001280003003280035000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800d20000c00160001c006006d380007000a40e680029c002f002a000020000c1d32003b001010001800200000c000200b88006b) (PTree13.L 0x200208022c000100003051f000eb00010000200068007f0000c016a00040000200014008a0004000070092800020000800020005c00020000c0002) (PTree13.L 0x203e50000a00014005600b000122030f8008f0046c000400f2000020002c000300008000200134000200454000200240039900008000300f740003)) (PTree13.N (PTree13.L 0x106016d000980001401bb00008016300010001800348000200010000800cf8003900008007302a640002017201bc200038000200dec0157000080002) (PTree13.L 0x30011000180000800020000c091b00294006604dc000080000c0054000440002001c4000a0000c002b0005c00030012c0032022a0000b0000c0051) (PTree13.L 0x30061c000200008006c0005c003e00188001900148000200344002a00088022c00130014c008280002000a0004b003500005001f4001f001d40005)) (PTree13.N (PTree13.L 0x20000803a100008001f000080009000e400040122000b300008000200050004a0003c001c00744000e000340125004680013003dc000e000080008) (PTree13.L 0x100351000140027c0014003780009000140a8a00060000c000140020000e00002003100002005a80002004840005000100004000b00104000940002) (PTree13.L 0x2004000269002ec00d00005000ac0001000020001c00020000800060043c000600008005a0000c003b000440006000080002000200003000940030))))))
private theorem primal3_ok_11 :
    ∀ α : ℝ, (203 : ℝ) / 250 ≤ α → α ≤ (102 : ℝ) / 125 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 203) (q₁ := 250) (p₂ := 102) (q₂ := 125)
    (D := 100000) (A₁ := 138992) (B₁ := 56961) (A₂ := 139218) (B₂ := 56803)
    (jTree := jPrimal3Tree_11) (vTree := vPrimal3Tree_11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_12 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686866a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x1514a848260205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558261a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x590894a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a542868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98261a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1620a098a94240)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5841226109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a99a469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x656992259202))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2102912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x15218165a6a116) (PTree13.L 0x15a8802640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_12 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xa0122400550035c001d00070002500008002100008003000018022c00008000500010006700014002900008000300008000900040008f0000c0002) (PTree13.L 0x3000240435000080091000c80155000340023001bc0004022e40116002e0003600014005200034003b0000c000200040000300008000200024000c) (PTree13.L 0x200008004e0026801700281c000d0000800030003403f60000800020000c000200008011c03ef000340000800c100064001e0000800eb0001000e8)) (PTree13.N (PTree13.L 0x11005ec00060528c00850002400150064c0300006c800020000800070000c00cc0029800210001000170010800c40000800020001c002c000100004) (PTree13.L 0x5002cc02d700d94000f0000c030100008039b009bc00030006801a1000080da10ca30137400008000d004a4000200008003900008002c000180024) (PTree13.L 0x7003f400020000800020000c02d70009400020109c000500d14000e0004c000200008005a0002400020000800020507400d20019c00d2000080014)) (PTree13.N (PTree13.L 0x800040001e006a8002f0000c0002000500002005880a4805bf8002d000100785000080002000080004000080004000cc090d00534004e01de8059f) (PTree13.L 0x20008400050000800060000c00020000800020005800590000803e1003b4055e007e00072005c8000b0012803af000f400020000c0002001000012) (PTree13.L 0x5000100002006b8000200030001402acc00f6000140002002e000020087800020000801010000800dc008100002000080002037800009000cc01f8))) (PTree13.N (PTree13.N (PTree13.L 0x800008000a001d8000200008000200364000300008001d004100047000080002000b80002000280010000a800020000c01a503ad4001a000b80013) (PTree13.L 0x260012c000300e68000200380008800024000300008030700044000f0002400020001c007e000b000120000800db00008003b000080002005280004) (PTree13.L 0x14000a800020000800090044400aa0011000020003415240008005ac001e4001c000080007009d0000e011ec003008394000200d3800210000c000a)) (PTree13.N (PTree13.L 0x20036c00030003c000b0406c001d000900017006240002034c000030096800020000800020002c00020002c007b0005c03cd00840015a07c880002) (PTree13.L 0x15b0028800430000800440000c00a200358000400038000200b28003a00014005b004a800040015000800076400020000800030002c0182004a001f0) (PTree13.L 0x20000800050000c003e0000800b3000080004001580004005f8002300090000500008006d000b000180029000070031401ba05d780002004a80006)) (PTree13.N (PTree13.L 0x40001000100000800140fb04011f00058029b0001800930b70c020d0000c000200018015100008000c001ec00020027403940000c0002000080002) (PTree13.L 0xc02df400020000802390000c000402b4400260004c001f0002c0002000143165000080002004600002000083f5200ff400060000c0094000140024) (PTree13.L 0x30000801540000c127a0005000020009001f700058000200028000d0015c0005001e00002001d40046000740005008ec00020000800080000c01db))) (PTree13.N (PTree13.N (PTree13.L 0x20012400170001c004f0004401d50007c098100008000500048007a0001400030002000020001c00910029400300002c01740027c0002001300002) (PTree13.L 0xc000080003000080002000640459000080002000300002047f8000800040000a00044031b01a38000e01fc4000500b7c05ee0000c0146004c80005) (PTree13.L 0x5eb022b400860000c08cf000080033006e80003000c8000a000fc00040000c0286000080006000080002000080002000d0001700330001f00008003f)) (PTree13.N (PTree13.L 0x2e0032c000d006ac0002004d0002300058008d0088c0002000881dc70000800620020000020000c0028000a400020000800800000800040269c0002) (PTree13.L 0x50000c00020004c000200f4c174800fdc0a9c0a788007200020001500024000200008000300b400002000d0004e012c80006000080015000880005) (PTree13.L 0x20001400020009807320009400030000800020000c000200054001f0000c00080000804010004000740007c00020001801f900668208f0129c0145)) (PTree13.N (PTree13.L 0x300010024b000cc00030009800020001400030043807d90000802ef0001c0024000800002022280005000a400060000803550000c2a09003240018) (PTree13.L 0x2400014002a000a8003e020f8004401a2000040007803a0000a400020000800040000c0002000d4000200014000209eb40004002940040000180003) (PTree13.L 0x2000080003000e400030007801da0000800260004000020001c00020001400020000c0058000100003009b000c80006801c606dc0001c000f8002b)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x140020000030008800020000c0002011e401690000c0005000ac0002000d800090011c00110000c00300003400040003c0002000380499000080002) (PTree13.L 0x4c0000800030001800170016c0019179b8000300008015d00910001c0000800020a5b800060000800300288000150005400510016c0002000180129) (PTree13.L 0x5800008000200008011b00a98001400018000b0006c00060019802e4000ec032d0145c00d300374000200180000301140000200008004c000180003)) (PTree13.N (PTree13.L 0x40003400020204c006f0073000020012c0002028600960000b400020000c00060013400020058400020000800030002400020002000ec000200002) (PTree13.L 0x80000c00430001c009b0010c0002001f8026e00110033e0001c008e0003c02d801b8000020000c0010000b80002000900003031280004000680003) (PTree13.L 0x209cf4000300018046d000080045007881e250c9700182003a8064b00008011c0000c00060004000080002800510001000030059c006d0003400fa)) (PTree13.N (PTree13.L 0x13b00008011800ab403130003800020101c00020000c000f000a000030018400280023c076c0002400080065800160000c0142000640009000080061) (PTree13.L 0x30441c00060000800030014400020000800020000c0055012340092000080002001cc0025000fc0c7f00048000500008013e04a900008002c80049) (PTree13.L 0x60000c00030001800c1009dc00120002c00020000811ae00204007400008006f02c280353000080026000440e6a00058026b0000c00520003801d7))) (PTree13.N (PTree13.N (PTree13.L 0x2000080003000240bb6000d000d20036c0004004c000070001003900000c00020045000060006800080436c003700008265e004a8002900008008c) (PTree13.L 0x147200014039103fd0015500f50000e00008002d0001800b700008033c00008000c0017c0151002ec00050000800030000800020000804b80000c0003) (PTree13.L 0x200114000300388000200290004c0000800ab00024000200008000200008008b0001007ac00014001f0000c000d00018001200c100002000780003)) (PTree13.N (PTree13.L 0x20000800020001c04390000800120004000750004001540051c00020000804c3000a8000b00014004900008005c00098001200018001800048000b) (PTree13.L 0x15200230001a0001000060000800290000c00040005800020001800300000801df0043c00d50000800020001c0007001c0004c0001800020000c0034) (PTree13.L 0x1500054001a0002c0d750003c0006000080002000080006000100147000080d0200338011b0001800140001800400040401d6005d00005000e0002c)) (PTree13.N (PTree13.L 0x400000800030030419a30000c00060024800030007400480256400030000c001f0000803a500214000b001c40002000340038000100041000340066) (PTree13.L 0x1550031c002d00038001000008000b0012800930000821350000801c90000800dc00018000200014008d000140445000080dec01e58000f0121c0002) (PTree13.L 0x300008007500144001f000080036009e4006b00008002f0001800060001c01fa00008001e001f8004a0045c002d0018402a4000cc00e300284009a))) (PTree13.N (PTree13.N (PTree13.L 0x200000c078205be00191000080384000080003000080d8c000200002000c4016e003a8000f00008000b00008000d00510000800048000305d200013) (PTree13.L 0x20000800040001000030000801150029400020000c014c009e0006800008000706cd80304000a0002d00640000e0003000120027c0003000080002) (PTree13.L 0x12007200002006380009000840002002000031000ac002d0002400b20000800020022c001f0000c000300008000e0003c042d001e40b2e0003c00a1)) (PTree13.N (PTree13.L 0x670000c00020000c000f00008000300008000c007582d3d001cc00020069c00120342c15660b764000200008000300138000e00408000f000240002) (PTree13.L 0x20003423550000c0d0c0000c00030000800030021c000d00008033c0003c01360007c22540005c01f500080000400acc00020000c00030005c000c) (PTree13.L 0x200008000200028000200038000200264000200d34001e02654001f0000800030002c00020001000030006c00230000805500007807a30000c011a)) (PTree13.N (PTree13.L 0x1b00000c001100008000c00008000500064055e00010007f01524000200008016a0001000030001000020006c0007000fc00240001c011a0030c0002) (PTree13.L 0x70000c000c000e40019005800002000080007007c000030001801040000c000200abc0221001ac0002028d4000600190000a00010049a0001c02f8) (PTree13.L 0x200bec01140035c001901e7800020000801f30010000120000c004300008000500008000c00b6c0016000080002000080003000080061004000002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1280000b800020002800c600044002f00620001e0003c0061000d40084001c00006014f0000400018000200018000c000ec0002009c8001f000080006) (PTree13.L 0x859025280006085480013002ac006a0005400030013403dc009c4000200024001a026f005060e51000030020c022500014078500008000200008000f) (PTree13.L 0x4200018089d000dc00070090800020000808c90002400030000801a6000e00003001b4032b00008000300498001200008000200094009d00008010f)) (PTree13.N (PTree13.L 0x300008000200c3400e100018000200034000203000003002d540003000440006000a0010b011dc000a0030000090000c010f00098001e00008000a) (PTree13.L 0x2000e000030000800060000803d400e480006005e800020068003330002c000300bd4000200c6400020002000060007c000c019ec0002000080099) (PTree13.L 0x60023000030021800020001c007f00070000501114000600008009905ca000570000c1fd705d24000600034002e00018002810bc00002000080006)) (PTree13.N (PTree13.L 0x60014c009000028007900060000300a5800030003c00070000c000f0001c0006001400123003ac0005006e0007800148000200008000a000080003) (PTree13.L 0x700058013b001b800220001800070341000260001c00a4002c40003000880002000900bb50002c0003000080006006f0005900d6000f9000080002) (PTree13.L 0x200ca000030000802fc0090000070000c1cf50008800050001800490001c00ed0008c002d0000c002b0015c02c9001f80002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x2000fc001e000380179000100006000e400850007000060000800020001c70c60003c00030000c01e100008002e003b4002c0000c00080099c0002) (PTree13.L 0x200020005d263f000020003c00060000c12eb0007000020000800030007c06d0001c800020000800110043400150000c00250002c0360002d00009) (PTree13.L 0x20009400400042001660193c000500964000200008000a0012800020001800030013c001a002c0002c000080003015bc06120008c0002000280014)) (PTree13.N (PTree13.L 0x200288005d0000c0dde028e800090001c0003046400012001f00050001f8003e000940173001fc55320001800020082402f600148002600008001c) (PTree13.L 0x20000c00020000c001b00010004e00024000200150000200018042a00094003d00a70032000220006c0846000140000800040035c0002000080039) (PTree13.L 0xc000080004000a801720014400020038c026300008001700120000200fe40004004c406a40000c00340022800070061c0017000bc0011000080002)) (PTree13.N (PTree13.L 0x300088000200008000202f080002000a0006a04234000300074065f00008001d000bc000400008017a010b0003e05eac024500038001c000a802ad) (PTree13.L 0x1f1000140025000280006000080391003240008000080114005c40004017ec000200574028d00e5c0011000300430001b800070027c00070000804a8) (PTree13.L 0x2002ec00090019c014e000480002000080002004140069001a8001600c94000a006c4000600028000800458000f000180002000780002002281041))) (PTree13.N (PTree13.N (PTree13.L 0x20000809b6000c400920001800120000c00020005000060002c03ee0000c004800088002d00068087000eb8000502aec0003000280026000cc0009) (PTree13.L 0x16800228001a00e6c000200108007300010052d002fc0002000080274002740bda0000c00080003000020017001b60000800950000c0002001500002) (PTree13.L 0x3003c400b1000a0000200244000200374002f00008000b00048001c00098003100184000c0000c01a2000e400020003c005c000cc0013001f401bb)) (PTree13.N (PTree13.L 0x5900008002500008004b0041c00020002800030016c0c630000800710002c006e000100004000b0000f03958000300010000200048014b0186403b0) (PTree13.L 0x800068069a00008000500008186900094002b00008012b001e00082000080527000f800530061c007a0000800060000c019f01b8000020000c0006) (PTree13.L 0x9000080006000f00003003b4003c0000c0b58000440008022cc05b40019400020001800f600008000200034000b000d8027f000180003002740002)) (PTree13.N (PTree13.L 0x16d0000805bc00168000b01c18004400264000a00008005f001e400050000c00040000c047a0000c000c04b140006001c4000d00048001300008001d) (PTree13.L 0xa000c8002400008000c00694000e0001c00cd015f8000700008000700014007e00078007a0000c0009007e8006b001e00007000080002000080034) (PTree13.L 0x200010007100008010d000ac00520000c005900074000a00024004c0029c0003000d800020000800050083000060024400020004400040006800d0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000bc000400c140003000f80057001ec000400054001800044000200064000300008000200080000600008000d00070005300014000201cf00002) (PTree13.L 0x200008000200008002d002a80065023d000d50021807960000800080024c00020003c0002000480008000080595005c400020000c0002002140003) (PTree13.L 0x7e0000c0020000a8000400994002f0000800080014c00220023400030080c00020002000990006000020013400020000c00020472c000a0027c0008)) (PTree13.N (PTree13.L 0x2012b8001801c5400040011400020034c00040001c0003000ac0002008a40002015a400020000800190000c00340000800020009402350003c00aa) (PTree13.L 0x300024044600048000200048000204db400020007000030000c000200008000300530001e000081bf30032800c20176000420657c0440000680336) (PTree13.L 0x40000800030000800020024c00f9000080002053dc0008008a0000c000081df300008008d00008000402008000200304006d000780002004a40138)) (PTree13.N (PTree13.L 0x30002800750037000630001000140304c00030014000190568400260003400740043c0002010f40002003dc000500008001a000080003000140003) (PTree13.L 0x500008009400008000200168000200024000200008000300008019e000080016038d40002001f00269001080004001f4026300008000900030000c) (PTree13.L 0x20001007c20019c20b700a980b12007c8000200034008d0000c00be006d8000200008000200d4000210058c00020000c001a000400005003b80015))) (PTree13.N (PTree13.N (PTree13.L 0x40000800020000800020000c000c0066800020000802390007c28fb000b40d3700b0006280001017cf00008004500034001200050000d000100014) (PTree13.L 0x200904003900380004a000240002003d0000300008001800338001800064000200034000200154004d004e0000200008000300060075104e040002) (PTree13.L 0x20001400040000800020091c001a00028045e0011c00160005800030000800020001400020048000030079400020bf9c001100ae80012002f40003)) (PTree13.N (PTree13.L 0x4000080003000a8000501ea80002000140005000b800570002c007c00440001c0004c000701b7000d800008005f0001000020002c0038004c80002) (PTree13.L 0x3e3005cc0d610000800660001000030000805050000800020000800210000800ff00088000200038001d001d400070004c0025000080003001000002) (PTree13.L 0xa0002c001000008000b0000c01c80000803bd0000800090003c081700a0c00040000801eb0000803620002000030000800ba045d800af000180004)) (PTree13.N (PTree13.L 0x150000c00040000800ec0000800190008c00280000804bf000100027000083cf605bc000030000c00160017c021b000a400180001000020000c0002) (PTree13.L 0x50000c00190000c001313e7400020007804de0000c00040005c001800008000400010000200008033a0027800030120850b0000080081006d0000e) (PTree13.L 0x20000800020000c0002000cc002e0000c00030000c0012006900b8b007a4000200040001700418000e043740002000440005000a00002000700004))) (PTree13.N (PTree13.N (PTree13.L 0x200014000200008001b008f400020011c000700008004200008001d000080002001f000030000c024f00008086000044001300250001e000a40011) (PTree13.L 0x14000440019000080002000140002005a400090002401c300a3000610008c002c05b9000020000800090078812570008c00130000c033a0001c0046) (PTree13.L 0x6000b00002000b000050000c005300b4c003100008000b0021000020014800ef0001800020000c00250000800020077000020002c00bc000280003)) (PTree13.N (PTree13.L 0x80704c069000008000200008000200280014800008000300008000308ff0064000940001700014000f0000c0013008180007000100002021340004) (PTree13.L 0x20000c00020000c00050002800c400008000200030005910e280047003d4000200034005a005fc0210000140003007900002076900002007e80002) (PTree13.L 0x30001000020015400c70000800030010c0cde000bc000f00064000200010006b0052c011f00008000e0000800020001800070000c0008015380032)) (PTree13.N (PTree13.L 0x15c0000800020020400020000800020002400070001c00020356000070095c004700054001100044022a00c8c012d0000800c601e0c18800000c0002) (PTree13.L 0x2000100002000080004000fc0003000740024000480002001880071000140002005140003004000032041b800030000800e9003140015000140015) (PTree13.L 0x40031800340017400aa0009c0003000080034000ac004d0000c015f0043400020023400020000c000300024000a0000800dc007a800a900164011b)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000b00002005f400020071c000300138001100108000305020003100030000a0000800020000c0031001ec00020000800150000802cc000940019) (PTree13.L 0x490000800ad001840016000d800d40000c005501f8433ff017400004000540002000200129000080247027ec00300002c0017001340002000c80011) (PTree13.L 0xb0000c0002003a0000300fa000190000c00d6000780050001740002000140082015e8018300038000200070000e00028002e000080002000080242)) (PTree13.N (PTree13.L 0x5000086e390009400090005400030002400020035c01120000c000200014001b00084009f0018400fb000cc00020001c000b000080186000080002) (PTree13.L 0x20000c001a000c80026000400097002cc00cc000b0039a0000800040000c015a01548000200dd000020005400070000800740001c0002000340170) (PTree13.L 0x130000803e3000180042000d8000215bb4000200008675a0002400dc00028012300008000304c0c00190004400070000801ec0000800800000c0006)) (PTree13.N (PTree13.L 0x11b000080004005bc001600b3400070082c00340029800020002c02080098800730011400580001400020017c009e0001400d800008000300a980367) (PTree13.L 0x20000c0011000ac001f0000800030000800020000800d701abc0260000080062000601c52000f401960334804150000c001100048001c00e80019c) (PTree13.L 0x20001c006b003e8000600014003c0001c00bf00024000b002a4000200024000200010000200008009500a60003d00008004000414006602e0401ce))) (PTree13.N (PTree13.N (PTree13.L 0x12308e5c0008004f802fa000080003003380005001c800020002c00050006c00080038c00230014c0002000280165000e00020005380002001300005) (PTree13.L 0x1a60000c0004000fc0618015640020000080008000082360002b000020002c00020000804ff0000800060005800030021000020000800fc002900021) (PTree13.L 0x60130c00130152006430001002dc05fa420e40003c000200188004b000f401390005400040000c0446000b400020b57c0002006f00002000080009)) (PTree13.N (PTree13.L 0x90000800110005400bc01fcc006d0001c00140000c000b000080008000100766003f40224000dc00050079c005e002380066000080003000080014) (PTree13.L 0x9001180011000cc00320014c03380001800890011800040003800fb0000807f1005e4002f0000c00020002800020001400070000c0002000440003) (PTree13.L 0x200220028100054000301a1000020000c01b600070014d000cc00d10065800020041410770000800140000800040000809f500008002a000080005)) (PTree13.N (PTree13.L 0x130000c000400008001f0000800a7008b8028a00204005500010006e00008000600024000200008009b01b4805e8003040012019d4000200008000a) (PTree13.L 0x7000c800510000800020485c004d034ec0002000140005008d400800277400150052c00040006c026e0a1340004000080002000080058000ec0d28) (PTree13.L 0x70000800030008401af0000800020000801c40005c0002000080009008c4000400a100012000a80008004f003b300008000200e100002009a00058))) (PTree13.N (PTree13.N (PTree13.L 0x900bb801120009003c1000d000020037c0004001180002000080e24001240016000080029003c000020832c00ab0000800450000800d9000100002) (PTree13.L 0x7000dc004000008000300078000300008001a000c00009003dc08290000800030291c00030000c0002000d0000b01c2800c00000803780171c021d) (PTree13.L 0x60000800020a2c00faf0030000230000800030000800870002400230001c00030008006b4006bc00100001c00090000804f20016806d900008003a)) (PTree13.N (PTree13.L 0x300008002a00008001403940001a000740b82002b404cf00010021800038000400008079400008000200030000a0002000170001c0a68008f00006) (PTree13.L 0x200084008a00b740f1900020002c0000c0002003e4005300838000200008007f00028001c000d4000200078000700030000b0039c00110042c001a) (PTree13.L 0x51e003940f790014800030003c0006009a800080000800020009800350012403c80000c000200c040056001b80003000080002000080050005980002)) (PTree13.N (PTree13.L 0x700124002100428002b0011800020000c005600018011a004800009000f8001b001980075000140333000080005000080002000080005000ac0004) (PTree13.L 0x30100c000300008000300d4004fc000e000030001c0008010040baa000a000050016000410001c01d200008000b000dc072800118000200010015a) (PTree13.L 0x20000c000300a80004100008000200008009a000100115004b8002f0002000030017000340000800150002c00070000c0006010ac002c0020c0064)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6d00060000600188002900008000b00060000300008001c0000c000800008000300a5800090038800020000c000c00010034d001380002000080002) (PTree13.L 0x360073c000200b940002001e400020020800f80000801a1000ec00100000c006f009d00007000080010000080004000b0003f000100aaf000080022) (PTree13.L 0x20028400020000821280000c000400010000200048001c000e005ef0003c000d127c000190000c002f0000800350031c0002006680004000440104)) (PTree13.N (PTree13.L 0x30000814b1001141d1b000c8000200094000301d58002f0002c0002000100002000080002002e4000302cd800310001402970019803f4000c00002) (PTree13.L 0x148002d0001e0000801ca002c8051700bc400100070000090002400eb00008000e0092800030000800b80000c000f0002800060006000020000c0038) (PTree13.L 0x3690010000030191800030079000040000800720005c075d00028000b020c40007000440002005840002000080a860080c0650000380043004400002)) (PTree13.N (PTree13.L 0x30000c00050002400920000800020125c00ee007600002005e00002000080003000bc008200008000201c740005015f80087000840005000080002) (PTree13.L 0x20028818670000c000300078008600028028b0001800020001c0042000bc01130000c11ff000081ee90034000dc000fc00d90002003940023c0002) (PTree13.L 0xe0001801a200008042a0009c000200014000300164000a0009c001b000080002001200038006380003001d806fc007700003003a8006b001440003))) (PTree13.N (PTree13.N (PTree13.L 0x2002d0000900058151f04fb000030003807da0054400030005c00030000c000200628000300008004e0000c00090000800020003801db000cc000a) (PTree13.L 0xf5003a8000b0000c07820000828c30000c28fd0002800020000800020000c00030000800300002000090043000970e0300009001240006000080002) (PTree13.L 0x20000c00020001c00020000800070000c0002000080009000500002004300060000080002018440292000540012014cc05720000c0034002a40002)) (PTree13.N (PTree13.L 0x105800058012b0000c008601114000f04470000200394000700008000203aa000080000800b90000c000600008000b0235c000300f180d3a000080018) (PTree13.L 0xf00008015b001400002002a400e60000800060000c001400008000200024004a00024001d00990001900144001a024d40009000240066011300002) (PTree13.L 0x2000080005000080f760000c02df0000c001b0000c001e0000800e80074400090017c000800008000e000080061002f80002007fc0002001000002)) (PTree13.N (PTree13.L 0x500008000305ba0000b004d8003a000f8001200008030b017880002000100002000e8000500018011e0000c000200a780004000200095006d00003) (PTree13.L 0x2003f000d40000c00030002c00030000800030002000020000800100001000050003c00280123000190000c000500144019600c14008e000080002) (PTree13.L 0x200010024400008030300020007f0068000130003404e500008000200008000200008019f0000c003a00008000b000f00003002600027000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200008000200008009e0000c001200018004d0521800060007c0abb001fc0025001f400020000c15cc002c400c00001400180000c0002008c00050) (PTree13.L 0x2001a0019f0000c000303d3c00b000010000200058005e0000801130003c00020001000690003c0006006e000020000800020004800020000c0002) (PTree13.L 0x202e7800080001000410083400dc02444006b00350000400b480002000240003000080002000fc0002003480002001b002af00008000300ba80003)) (PTree13.N (PTree13.L 0xc301118007200014014f00008010e000100014002800002000100007009b8002b00008005801fa400020114014d200034000200a640105000080002) (PTree13.L 0x3000e000160000800020000c06e9001f8004d03a5000070000c00410003c00020015000080000c0021000480003000e40026019e400080000c003e) (PTree13.L 0x300490000200008005200048002f0012400130010800020028000200006801a7000e000fd00610000200078003b002900004001740019001640005)) (PTree13.N (PTree13.L 0x20000802b5000080019000080007000b4000400de400890000800020004000390003400170059c000b0002800dd00354000f002e8000b000080007) (PTree13.L 0xd027d00011001d800100029400070001407da00050000a00010001a000b000020024c00020043000020035000040001000030008400c5000740002) (PTree13.L 0x20031001d700238009b0004000840001000020001c00020000800050034400050000800440000c002c000380005000080002000200003000700025))))))
private theorem primal3_ok_12 :
    ∀ α : ℝ, (102 : ℝ) / 125 ≤ α → α ≤ (33 : ℝ) / 40 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 102) (q₁ := 125) (p₂ := 33) (q₂ := 40)
    (D := 100000) (A₁ := 139218) (B₁ := 56803) (A₂ := 139727) (B₂ := 56450)
    (jTree := jPrimal3Tree_12) (vTree := vPrimal3Tree_12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_13 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686862a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x1514a848260205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558261a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x590894a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a542868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98161a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1620a098a94240)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5841226109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a998469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x656992259202))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2102912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x15218165a6a116) (PTree13.L 0x15a8802640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_13 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x900bb8004100224001900050001a00008001900008001e0001401770000800040000c004500010001a00008000300008000700034005a000080002) (PTree13.L 0x30002402a100008005c0008800e50002400190012800040167800ad0000800230001400330002000250000c000200038007d000080002000240009) (PTree13.L 0x20000800300018000ec01968000a0000800020002802920000800020000c00020000800b30287c002800008007b0004400130000800960000c0097)) (PTree13.N (PTree13.L 0xb003cc000403488005600024000d003f401f60043400020000800050000c0080001a40016000100012000b0008400008000200014001c0000c0003) (PTree13.L 0x4001c401c60088c000c0000c01e30000802480061800030004401070000808bf081a80c7c00008000b002f4000200008002500008001c000140017) (PTree13.L 0x60028400020000800020000c01c10005c0002008d0000400864000a000300002000080041000240002000080002034a8008600110008900008000d)) (PTree13.N (PTree13.L 0x800034001300470001e0000c00020004400020037c066103a3c001d0000c04b40000800020000800030000800030008005de003600037013080389) (PTree13.L 0x20006000040000800050000c000200008000200044003800008026b00264036f00524004b003a40008000b40259000c000020000c0002000a4000f) (PTree13.L 0x40000c000200460000200020000d01bc4009a000140002001dc00020056400020000800a2000080093005200002000080002023c80009000840145))) (PTree13.N (PTree13.N (PTree13.L 0x60000800090014c000200008000200224000300008001300290002e00008000200078000200020000f0007400020000c0111025e8001400084000f) (PTree13.L 0x1a000c400030098c00020023400580001800030000801e90002c000a0001c000200014005300078000c00008009300008002a0000800020032c0003) (PTree13.L 0x10000680002000080009002dc006a000b40002000240dd800050039700130001200008000600620000a00b1800200529800020083c00170000c0007)) (PTree13.N (PTree13.L 0x20023000020002800070293000150005c00110040c000202208000300600000200008000200020000200024004e0004802610052c00d604f800002) (PTree13.L 0xda0019c002a00008002e0000c006f002300003000240002007640027000100037002f00003000e40054004d800020000800030002800ef002e40136) (PTree13.L 0x20000800040000c0027000080074000080004000e00003003d400160005800040000800450007c0012001a800060020c011503bbc0002003180005)) (PTree13.N (PTree13.L 0x30000c000c00008000e0a1d000b80004001a800014004c075ac014e0000800020001400ee00008000b0013800020019002440000c0002000080002) (PTree13.L 0x801d84000200008016d0000c000301b5c00180003c00100001c0002000101f40000080002002b800020001c28de00a04000500008006000010001a) (PTree13.L 0x30000800d90000c0bdc00040000200068013c0003c00020001c0009000dc000400154000200128002e0005400040059c00020000800060000c013b))) (PTree13.N (PTree13.N (PTree13.L 0x2000b800110001400340002c012400054061700008000400030005500010000300018000200014005f001c400200002000ea001a80002000c80002) (PTree13.L 0xb0000800030000800020004402c800008000200024000202e3000060002c00090002c01f30108c000a014b800040077003cd0000c00d3002fc0004) (PTree13.L 0x3cb0167000580000c058a000080022004680002000840007000a4000400008019700008000500008000200008000200098000f001fc001500008002f)) (PTree13.N (PTree13.L 0x1f00204000a0041400020032800190003c005a00554000200060130e00008003d0014000020000c001b000680002000080054000080003018b80002) (PTree13.L 0x4000080002000300002009dc0ee400a2006ca06d00004a00020000f000240002000080003006f4000200088003100be8000500008000e000580004) (PTree13.L 0x20001000020007404910006000030000800020000c00020004000130000c000500008027c00030004e0005800020001401390041814c200be800d1)) (PTree13.N (PTree13.L 0x30000c0177000800003000640002000100002002b404f00000801d700018001a000540002015ec000400064000500008021e0000c1b020020c000f) (PTree13.L 0x180001000240006c002b0148c002e010bc00030005402530006c0002000080003000080002000980002000100002067000003001b4002c000140003) (PTree13.L 0x2000080002000a4000300050014200008001a0003400020001400020001000020000c003a00010000300660008000048011f047340013000a4001e)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x100014c00020006400020000c000200b6400ee0000c0004000900002000940008000b4000b0000c001e0002c00030002800020002c02f7000080002) (PTree13.L 0x6000080003000100011000ec00110f39c0003000d000d8005d4001200008000206acc000400008001f01998000d000440033000e400020001000c0) (PTree13.L 0x3a0000800020000800ca006ac000f0001800080004400050010801d800094020700cf400880023400020010c000300b080002000080032000140002)) (PTree13.N (PTree13.L 0x3000240002014d80045004ac0002000d400020192c060e0008000020000c0006000d000020038c0002000080003000200002000180091000180002) (PTree13.L 0x600008002d000140064000a8000200144019b000b402110001800570003001d00115800020000c000a0007c000200074000301ef000030004c0003) (PTree13.L 0x20638800030001802d000008002d004c4132e0824800ee0024803fe0000800b20000800060002800070001c00330000c000300380004800024009c)) (PTree13.N (PTree13.L 0xc70000800b5006d801fa0002c000200a4400020000c000b0006c0003000f8001a0017804dd00020000700400000f0000c00c7000400008000080041) (PTree13.L 0x302bb40006000080003000c800020000800020000c003500ba4006000008000200124001c000a407e10003000040000800ca02fe40006001c4002f) (PTree13.L 0x60000c000300018007c0061c000c000240002000080b4d00184004900008004901c34020a00008001c0002c091e0004001860000800380002c0127))) (PTree13.N (PTree13.N (PTree13.L 0x20000800030001c07920008400870022800030030400050000c025d000080002002ac000600058000602ad80025000081865002f4001a00008005a) (PTree13.L 0xd09000100240027e400d7009c00009000080021000180077000080215000080007000f000d9001e000040000800030000800020001002fe0000c0003) (PTree13.L 0x2000c0000300240000200198003b00008006e0001800020000800020000800610000c04e600010001600008000c00014000f007cc00020004c0003)) (PTree13.N (PTree13.L 0x20000800020001c02d600008000e00030004f0002c00d900350000200008030900078000800010003400008003b00074000e000180010000340009) (PTree13.L 0xe300178001200010000600008001b000080003000440002000180020000080141002b0008b0000800020001400050011800310001400020000c0023) (PTree13.L 0xf0004400120001c08680002800060000800020000800050000c00d10000808650020000b200018000f00014002b0029401260039000040008c001d)) (PTree13.N (PTree13.L 0x2d000080003001f810d00000c000600170000300050002e017b800030000c001a0000802440015800090013400020002400250000c002b000240041) (PTree13.L 0xd5001f8001e0002c000c000080009000c0005e0000814f500008012e00008008e00014000200010005c0001002ba0000808e301344000c00b800002) (PTree13.L 0x300008004a000d8001300008002200674004500008001e0001400060001c0140000080016001380035002f0001e000f401a7000840098001900065))) (PTree13.N (PTree13.N (PTree13.L 0x160000c04cb03b0c00fc00008023c0000800030000808b70001c00020009000ee0023c000b00008000a00008000900340000600034000303ba80010) (PTree13.L 0x20000800030000c00030000800c00019400020000800cc006480044000080005044c001ec00070002000400000900020000f001980002000080002) (PTree13.L 0xf004b00002003e800060005400020014c00200006c001e00020006e00008000200154001500008000300008000b0002802ab0014c071400028006b)) (PTree13.N (PTree13.L 0x420000c00020000c000c000080003000080008004a41ca50013800020042c000c021780dc0076000002000080003000d4000a0028c000a000180002) (PTree13.L 0x20002416880000c08610000c000300008000300164000b00008020a0002800c70005c163c000440143000580003006ac00020000c000200040000b) (PTree13.L 0x20000800020001c00020002800020018800020086400140189000170000800030002000020000c000300050001c00008038b0005804e20000c00b3)) (PTree13.N (PTree13.L 0x10f0000c000c0000800080000800040004003750000c005100d7c00020000800e40000c00030000c0002000480005000a8001a0001400ba0020c0002) (PTree13.L 0x50000c000b000940017003a40002000080005004f400030001000a20000c0002007500155001140002019d40005000f800070000c02f40001c01df) (PTree13.L 0x2007ac00b0002240014013f40002000080154000b0000c0000c002a0000800040000800080071c000f0000800020000800030000800470028c0002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xbfb0007c000200020008600030001d003e8001800028003f00094005300130000600d2000040001c0002000140008000940002006340015000080005) (PTree13.L 0x535017a00004056f0000e001bc0044000400003000bc0277006300002000200012018d80335094d8000200148015c0001404c200008000200008000b) (PTree13.L 0x2b00014058c0008800060059c000200008057c00020000300008010d0009400030010c020f000080002002f4000e00008000200064006b0000800b5)) (PTree13.N (PTree13.L 0x3000080002007e4008a0001000020002c000201e44002101d1c00020003400050007000af00b580008001f400070000800aa000780015000080008) (PTree13.L 0x20009400020000800060000802790097c0006003c800020041401ff000200003007740002007d800020001c000500054000a010940002000080064) (PTree13.L 0x60016400030015400020001400590004c000400adc000500008006003ba400370000813ff03af400050002c00210001800200ab8c0002000080006)) (PTree13.N (PTree13.L 0x6000d4005b0001c004d000440002006a800030003000050000c000c000180006000e000c7002600004004580050000e40002000080007000080003) (PTree13.L 0x60004000cf000080015000180006020ec001a0001c0068001b8004b0005c000200060078b0002c000300008000500470003900868009c000080002) (PTree13.L 0x2007f000030000801e2005b0000600008128b00068000400018002f0001400930006800200000c0020000e001d4001400002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x2000b800140002c00ef00010000500098005a0004c000600008000200014499a0003000030000801360000800210026c001d000080007006180002) (PTree13.L 0x200018002d187e800020003000060000c0c2700048000200048000300050046500118000200008000e002c8000f0000c001a0001c021d001dc0007) (PTree13.L 0x200068002b0029c00e300ff40004006040002000080007000c40002000180003000d00011001e0001f00008000300de403d900064000200020000e)) (PTree13.N (PTree13.L 0x20019c003a0000c08af019c800080001c000202cfc000d0013c003400134002d0006000eb0015437170001000020051c01ea000cc001a000080012) (PTree13.L 0x20000800020000c0014000100035000200002000d8000200018029f00068002d006ac01ff0016000440561c000f0000800030022c0002000080028) (PTree13.L 0xb0000800030006c00ef000f40002002540180000080010000c00002009e400030030804290000c002100184000500428000f00074000b000080002)) (PTree13.N (PTree13.L 0x300064000200008000201dcc00020006c004402a0000030005c040b0000800120008000030000800ef00a6c002903d8401730002c00130008001b6) (PTree13.L 0x13d000140019000200006000080241001f800070000800a8003b4000300f2400020039c01b30092c000e0002c02a80012000050019400050000802e9) (PTree13.L 0x2001d800060010400d3000340002000080002002b000410011c00130083c0007004600005000240007002c8000a000180002000540002001600a9b))) (PTree13.N (PTree13.N (PTree13.L 0x200008064b0007c006600010000d0000800020003400060002002920000c00300005c001d00048057a00948000401bd8000200020001a0008c0008) (PTree13.L 0xe50016000110092c0002000a8004c0000c0352001f0000200008018b001a007750000c0007000280002000f401140000800620000c0002000ec0002) (PTree13.L 0x20027800710006c000200180000200228001f0000800080003000130007000200010c00080000c010b0009400020002c003d00088000c001540126)) (PTree13.N (PTree13.L 0x3f00008001a000080031002b00002000200003000e007c700008004900024004700010000300084000a0250c00030000c00020003000dc00f48025f) (PTree13.L 0x7000580429000080004000080fae00070001d0000800bc0013800560000c032f000a40037003d8004e000080006000080106011780002000080005) (PTree13.L 0x8000080006000b000030025400280000c0764000300007015c003aa00100000200018009b0000800020002c00080008801950001800020019c0002)) (PTree13.N (PTree13.L 0xed0000803b2000ec0009011c0002a0017c000700008003c0012800040000c00040000c02c70000c0009031d0000500128000a00034000f000080015) (PTree13.L 0x80009c001a00008000b0042c000b0001c008b00e34000600008000500010005100058004f0000c0007005480045001400006000080002000080026) (PTree13.L 0x20000c004c0000800b20007400360000c00380005000070001c0034001a800030009000020000800050053c00060018800020003000030004c0096))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000840003007d00003000d0003a0013c00030004800100003000020004c000300008000200064000500008000c000480034000100002012bc0002) (PTree13.L 0x200008000200008001c001b40041016ec00890016c04e10000800070017c0002000280002000300007000080395003bc00020000c0002001580003) (PTree13.L 0x20000c0015000740004005f4001e000080006000d4001600164000200534000200018006200048005a000d000020000c000202d3c00090018c0006)) (PTree13.N (PTree13.L 0x200c040012012240003000bc00020021400040001800030006c00020057c000200dfc00020000800120000c002000008000200060015e000340071) (PTree13.L 0x30002402a90003c0002000300002031f000020004800030000c00020000800030035000130000811ff001fc007f00e6c00310409402b0000440203) (PTree13.L 0x30000800030000800020017000a30000800020350800060057c0008000081353000080058000080004014940002001e400470005000020030800c7)) (PTree13.N (PTree13.L 0x30001c00490023400400000c000d01e9c0003000d40013036c8001a00020004f002bc000200b3c0002002640004000080011000080003000100003) (PTree13.L 0x400008005f0000800020010400020002400020000800030000800fe00008000e024e40002001400148000b40003001480189000080006000240008) (PTree13.L 0x20000c04f40010414db006900711004e400020002c00590000c007d0044800020000800020086800160037400020000c001100028000400254000e))) (PTree13.N (PTree13.N (PTree13.L 0x3000080002000080002000080008003f0000200008016e000501a6900074087c006f403ee000100f6600008002e00024000f00034000a0000c0010) (PTree13.L 0x20059c002400248002e0001c00020025400030000800100022c00100004c0002000240002000dc00330030400020000800030004804b1031940002) (PTree13.L 0x2000100003000080002005a000140002002c6000c4000f000440003000080002000100002002c80003004e00002079c0000e006f8000c001ec0002)) (PTree13.N (PTree13.L 0x30000800020006c0004013b8000200010000400078003a0001c0058002a800130003400050119800890000800400000c0002000200027003240002) (PTree13.L 0x27d003a808ce0000800440001000020000803250000800020000800180000800a4000680002000240013001240005000340018000080003000c40002) (PTree13.L 0x700028000e0000800070000c011e00008025a0000800070002c053a00668000300008014000008022900018000300008007802c7c006d000100003)) (PTree13.N (PTree13.L 0xe0000c000300008009c00008001100068001d0000802f20000c001b00008271903b4400030000c0011000fc01590007400100001000020000c0002) (PTree13.L 0x40000800130000c000d0cad800020004c031c0000c00030003c000f0000800040000c000200008020c00198000300b4c343b00008005600444000a) (PTree13.L 0x20000800020000800020008800210000c00020000c000c0045c0777004d800020002c001000298000c02b7c0002000300004000700002000540003))) (PTree13.N (PTree13.N (PTree13.L 0x2000140002000080012005d80002000cc00060000800310000800150000800020013c000300008017900008055e0003000100017800160006c000e) (PTree13.L 0x100002c00100000800020001000020038800090001c012300648003d00064001f039600002000080006004ac0bee00064000c0000c020800014002c) (PTree13.L 0x5000780002000740004000080038007900022000080008001500002000d8009f00014000200008001c000080002004bc00020001c00740001c0003)) (PTree13.N (PTree13.L 0x5046a404320000800020000800020018c00d200008000200014000305c5803f5005d8000f00010000d00008000a0051c00050000c0002015300003) (PTree13.L 0x20000c00020000c000400020008a00008000200024003a0acd0002d00278000200028003a003d0014e000100003004b4000204bc80002004fc0002) (PTree13.L 0x20000c0002000fc007f000080002000ac083200080000d0004c00020000c00470034400b300008000a0000800020001000050000c000600dc80020)) (PTree13.N (PTree13.L 0xde0000800020014c00020000800020001c00050001400020221c0006005e0002d00038000f0003801590085400bc00008007a013480fbd000080002) (PTree13.L 0x20000c0002000080003000a0000300058001700038000200104004a0001000020034c0003002840021029e400030000800960021c000e00010000e) (PTree13.L 0x3001f00020000ec006b0006000030000800250007800330000c00ed002c400020017400020000c000300018000a00008008800528006a000e400b0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000880002003c80002004880003000cc000c000ac0003033f000230002400090000800020000c001f0013c00020000800130000801cb0006c0013) (PTree13.L 0x2d000080076000fc000f00088008600008003b013a0216700e9400030004000020002000ba00008018601968001e000200010000c8000200088000b) (PTree13.L 0xa0000c0002002500003009d0001000008008b00050003d00104000200010005500e5c00f300028000200048000a0001c001f000080002000080166)) (PTree13.N (PTree13.L 0x400008477e0006c00080004000030001c00020022000b00000c00020001000140005800680010c0080000980002000bc000a0000800f7000080002) (PTree13.L 0x20000c00140008800190002c005f001e400810007802450000800030000c00de00da80002008b400020003c000500008004b0001800020002400f6) (PTree13.L 0xc00008027f0001000290006c00020dd54000200008432f00020008f0002400b60000800030305800130002c00050000801320002c00570000c0005)) (PTree13.N (PTree13.L 0xb4000080004003c0000f0079c0006005300023001c40002000280147006040048000bc0041000100002000f4006000010008c000080003006980224) (PTree13.L 0x20000c000b000780016000080003000080002000080088010d401790000800410004012340009c010602074029c00008000c00038001600924010b) (PTree13.L 0x2000140043002880005000100026000180078000240008001b400020001c0002000100002000080062006ac002600008002c002a4004701dd0012e))) (PTree13.N (PTree13.N (PTree13.L 0xba05b0000080032c01db0000800030020c0005001340002000200004000440006002440016000e400020001c00e1000900016003780002000c00004) (PTree13.L 0x10d0000800040009c03e000db80014000080008000081673001bc00020002400020000803190000800060003c00020016800020000800a1001b80016) (PTree13.L 0x500bd4000f00d5803fa0000c01d003db81541000300002000fc002f0009c00c60004400040000802b1000700002075b40002004680002000080007)) (PTree13.N (PTree13.L 0x800008000d00038007c0146c00020001c000d0000c000b0000800080001004a7002840167000900005004c4003c00164003f00008004d00008000e) (PTree13.L 0x8000d0000d000880024000d0021600014005a000b000030002c009e000080527003c80021000080002000200002000100005000080002000380003) (PTree13.L 0x200150019a000400003010e400020000801140005c00d2000840088004240002002880a7c00008000f00008000300008065200008001b000080004)) (PTree13.N (PTree13.L 0xe00008000400008001600008006d00590019b0013c00420001000480000800050001c00020000800610111803c3001f8000d010800002000080009) (PTree13.L 0x700080003300008000202d2c00310214c0002000100004005dc0058018ec000f003a000030005c0189066ac00040000800020000800370009c086b) (PTree13.L 0x600008000200058010e00008000200008011d000500002000080009005a40004006a0000d0007800060032c025b000080002008f4000200644003a))) (PTree13.N (PTree13.N (PTree13.L 0x80073400b400060025a0008c0002002300003000b40002000080912000c0001100008001d0026000020540c006b00008002d00008008d000100003) (PTree13.L 0x6000a0002900008000300058000300008001300080000700288053f00008000201a08000300008000200084000801194008000008022900eec015b) (PTree13.L 0x6000080002068b80a19001ec001a0000800030000800550001c00170001400030005004560044c000d0001c0008000080313000ec045f000080025)) (PTree13.N (PTree13.L 0x200008001c00008000e024e0001100048074d001d4031b0000c01500003000040000804dd0000800020002400090002000100001406b4005d00005) (PTree13.L 0x200058005a0071c09af0001400210000c000200284003700534000200008004f0001c001200090000200050000600020000800264000c002c40014) (PTree13.L 0x3510025409c8000d800030002c00050061c0007000080002000640023000c802790000c0002007b000380011c000300008000200008003a003800002)) (PTree13.N (PTree13.L 0x6000bc001a002d0001d000b800020000c003c0001400b5003000007000a0001900114005000010020f000080004000080002000080004000840003) (PTree13.L 0x300a40000300008000300888032300098000200018000600a1407a7000640004000dc002b00014012a0000800080008c04b8000ac00020000c00df) (PTree13.L 0x20000c000300704002c0000800020000800650001000b100304001f0002000020010000210000800100002000050000c000500aec001e001840040)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x5000048000500104001b0000800070004c00030000800120000c000700008000300694000700260000200008000a0000c0223000e40002000080002) (PTree13.L 0x250049800020075400020013800020015000ac00008010c000ac000d00008004a0063c000500008000b00008000400074002a0001006d0000080016) (PTree13.L 0x200138000200008156d0000800030001000020003800120009803bd0002c00080beac00130000c001e000780021001ec00020042800030002c00ac)) (PTree13.N (PTree13.L 0x3000080d30000b81292000a000020006000020126c001d0002000020000c0002000080002001d8000301ca0001f0001001a5001040288000800002) (PTree13.L 0xcf001c8001500008012f001dc0353007a0000e0047c00080001c0095000080009005d000020000800710000c000a0001c0006000400002000080026) (PTree13.L 0x230000a8000200ff00002004a0000400008004a0004404b40001c00080149c00060003400020037400020000806b30054c040d00030002a002ac0002)) (PTree13.N (PTree13.L 0x30000c000400018005d00008000200bc8009a004b00002003d00002000080002000880057000080002011e8000400e200053000600004000080002) (PTree13.L 0x2001940f610000800030005400560001c019e00014000200014002d0007800ad0000c0b6a0000813ea0020c0087000a4008e000180242001640002) (PTree13.L 0xb00010010a00008029f0006c0002000100003000e40007000640012000080002000bc002b00414000200130045f004bc0003002880050000c80002))) (PTree13.N (PTree13.N (PTree13.L 0x2001d00006000440d650337000030002c05050037000030004400020000c0002003c800020000800330000c000700008000200028012b0008c0007) (PTree13.L 0x9b0025800080000c04cd000081a670000c1a1a000200002000080002000080003000080022000180006002a4006008dac0006000cc0005000080002) (PTree13.L 0x20000c00020001400020000800050000c00020000800070003c0002002c0003f0000800020102001a500044000c00d2c03780000c0024001b00002)) (PTree13.N (PTree13.L 0xa740004400c20000c005200ad8000c02be400020023c0006000080002024bc00060000800760000c0005000080008016b00003009a0086c000080012) (PTree13.L 0xd0000800ec000c40002001b8009100008000500008000d0000800020001c00300001c0013006180010000d8001201738000a0001c003f00af80002) (PTree13.L 0x20000800040000809b50000c01d40000c00140000c0016000080095004dc0006000e8000500008000c00008003f001d000020051c0002000ac0002)) (PTree13.N (PTree13.L 0x400008000303a4c000a003040026000a000110000801f500ee000020001000020009000040001400b70000c0002006b0000300020005d004480002) (PTree13.L 0x20027c00860000c000300020000300008000300018000200008000b0000c000400028001c00bc400130000c0004000d40105007ac0063000080002) (PTree13.L 0x20000c01760000801f100018005100408001000024033b0000800020000800020000801130000c002c000080008000b40003001840019000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200008000200008006200008000e0001400380353800040005006c20014c001a0013c00020000c0dc6001c4007b0001000100000c0002005d00034) (PTree13.L 0x20012c01070000c00030267c006f0000c000200044003b0000800b50003400020001000440003000050046c00020000800020003000020000c0002) (PTree13.L 0x201d7400050000c002a0052c0090016880045002200003007200002000180003000080002000bc00020022400030011c01b20000800020078c0003)) (PTree13.N (PTree13.L 0x7900aec00480001000da0000800b10000c0010001a800020000c00060062c001c00008003901414000200ae40d2c0002c00020069400ab000080002) (PTree13.L 0x2000a800130000800020000c048c0015000310260800060000c002c000300002000d400060000c00160003000030009c00190106c0006000080029) (PTree13.L 0x3002e4000200008003500034001f000b4000c000c40002001ac00140004801170008c00a9003cc000200050002a001c00004000e80012000e80005)) (PTree13.N (PTree13.L 0x20000801b800008001200008000500080000300950005c0000800020003400260002c0011003d400090001c008e00228000a001e40008000080006) (PTree13.L 0x9019cc000e00124000b001a400050001004e40003c00070001000140007800020017800020029c00020020800040000c0003000540082000540002) (PTree13.L 0x20021401390017800620002c005a0000c00020001c000200008000400238000400008002c0000c001c0002800040000800020002000020004c001a))))))
private theorem primal3_ok_13 :
    ∀ α : ℝ, (33 : ℝ) / 40 ≤ α → α ≤ (169 : ℝ) / 200 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 33) (q₁ := 40) (p₂ := 169) (q₂ := 200)
    (D := 100000) (A₁ := 139727) (B₁ := 56450) (A₂ := 140865) (B₂ := 55673)
    (jTree := jPrimal3Tree_13) (vTree := vPrimal3Tree_13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_14 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686862a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x15149848264205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558265a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x592894a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a542868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98161a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1520a098a94244)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5849206109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a998469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x456992259282))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2122912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x15218169a6a116) (PTree13.L 0x15a8802640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_14 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x9006d0003800110001500034001100008001700008000e0001000e40000800030000c00290000c000e0000800030000800050002c002b000080002) (PTree13.L 0x300020015000008002b0004c0181000140010000c8000400d6c005400008001200014001800018001200008000200030004a000080002000200005) (PTree13.L 0x2000080017000dc005d00d20000b0000800020001800c20000800020000c000200008006501650001e00008002800024000a00008004d0000c005a)) (PTree13.N (PTree13.L 0x300278000302368002e0002000070018801b00021c0002000080005000080044000cc002a0000c000d00068004f00008000200010000b0000c0003) (PTree13.L 0x4001fc005c00458000c0000c00de00008015f002cc0003000240099000080522042f805fc00008000a00178000200008001300008000e000100013) (PTree13.L 0x50015c00020000800020000c00aa000300002003cc0004005cc00060001c000200008002800020000200008000200ae40038000940047000080008)) (PTree13.N (PTree13.L 0x80002c000f00288000f0000800020003c0002001e801c001780000f0000c02590000800020000800020033400030003c02c000178002400a340165) (PTree13.L 0x20004000030000800090000c000200008000200030001d0000c013300150038000300002b001ac0006000380114000c800020000c000200060000f) (PTree13.L 0x30000c00020024c000200018000800f10004d000100002001100002001b4000200008004b000080042002180002000080002013c400090005000a5))) (PTree13.N (PTree13.N (PTree13.L 0x5000080009000b400020000800020008c000200008000a00170004f0000800020004c00020001400150004000020000c009b013c8000f00054000b) (PTree13.L 0x12000800002005c400020016800270001000020000800b700018000700014000200010002e00048000600008007600008001a000080002001340003) (PTree13.L 0xc0002400020000800090019c00300006c00020001803f50004801ae000ac0009000080004002780009001f0000d02a8c0002005f4000f0000c0005)) (PTree13.N (PTree13.L 0x20012c0002000180004016cc000f00038000d0022c00020143000020033c00020000800020001400020001c002900038013500264002c020540002) (PTree13.L 0x6c000e800160000800350000c00460021c0003000140002004c400140001000100018800030008c002f00244000200008000300040007100158008d) (PTree13.L 0x20000800030000c00140000800470000800030007c0003001b0000b0002c000400008002100068000c000d800040012800ac0265c0002001ac0004)) (PTree13.N (PTree13.L 0x30000c0009000080008056e000600003000cd00010003203ab400a000008000200010008d00008000a000a40002000d8014c0000c0002000080002) (PTree13.L 0x501138000200008038a00008000300e30000c00030000b0000c00020000c03ff0000800020016400020001413e600380000400008002e0001006a6) (PTree13.L 0x30000800ac0000805b80003000020004400bb0002000020001400070005c0003000d800020009800270003c0004002b800020000800040000800cb))) (PTree13.N (PTree13.N (PTree13.L 0x200080000d00018001d0001c00600003c02f20000800030001c00510000c00020001000020001000290010800120001c007a001140002000580002) (PTree13.L 0x9000080003000080002000280150000080002000180002017cc00040001800090001c00fa008240006018540003002cc01f50000c0068001c80003) (PTree13.L 0x1fb010e000350000802b20000800160021800020004400050004800040000800c600008000400008000200008000200064000900104000b000080024)) (PTree13.N (PTree13.L 0x12001100008000840002001f00011000180031002680002000940a310000800200016400020000c000f0002c000200008002500008000300cc00002) (PTree13.L 0x30000800020002000020087407e6005f4031904510002e00020000a00020000200008000200354000200044001700610000400008000e000300003) (PTree13.L 0x20000c000200054013e0003400020000800020000c000200034000b00008000400008013a00024002e0003c00020000c0094002180465005440066)) (PTree13.N (PTree13.L 0x20000800030003c00030004800020000c0002001640261002e40180000100011000280002009f400040001800040000800ff000080e24001440007) (PTree13.L 0xd00010001f00030001a005c8001e00964000300038013a0003800020000800030006c0002002e80002000140002032240003001080003000100002) (PTree13.L 0x20000800020007000020002400c10000800120002c00020001000020000c00020000800240000c000300454003d00030009902374000d000600012)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0xc000bc00020004800020000c00020062400870000800030007c00020005c00070005800060000c000f0002800030001800020002401ab000080002) (PTree13.L 0x50000800030000c000b0007c001208228000300084006a002f4000900008000203a4c000300008000f00db8000700038000d0007000020000c00a5) (PTree13.L 0x1800008000200008007b003ac000a0001400050002400030009c01110005400de006f800d4001080002000b80002005d0000200008001d000140002)) (PTree13.N (PTree13.L 0x30001400020056c002800b64000200068000200d1c038e0005400020000c00060007800020024c00020000800020001c0002000100036000100002) (PTree13.L 0x400008001c0000c002d0005c0002000d001160006400c500018002b0004800e500b5c00020000c00050004800020005c000200c2c0003000340003) (PTree13.L 0x200cd8000300014019e00008002d002900ea203f84004a0011001de0000800a100008000600018000700010001a0000c0002000c400270001c0046)) (PTree13.N (PTree13.L 0x5b000080091005a002510002400020051c00020000c0008000440002000880010000c80287000240006002680009000080061000180008000080026) (PTree13.L 0x301af000050000800020006400020000800020000c00190064c003400008000200098001600060018900020000300008007a017180004000940016) (PTree13.L 0x600008000200018004200304000600020000200008055e00118002700008002000d94008c0000800150001804820002800cc00008002d001200075))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020001403f800048004d0010c0003001b800040000c015a000080002001700005000480004016c40019000080cac00174000e000080030) (PTree13.L 0x62e0000c012d0050400500059000050000800160001800240000801100000800050008000700047000030000800030000800020000c0387000080002) (PTree13.L 0x20006c0006001280002000f0002c0000800780001000020000800020000800370000c025d0000c001300008000700010000c003f00002000240003)) (PTree13.N (PTree13.L 0x20000800020001801b30000800090002400280001c006d001d8000200008018c0004400050000c002600008002200054000a00014001a000240007) (PTree13.L 0xa000104000d0000c00050000800120000800030003000020001800130000800c300110005a0000800020000c000400074001f000100002000080013) (PTree13.L 0x800030000c0001004380001000050000800020000800030000c0092000080310000d0004800018000c00010001d0015c0087000a00003000400012)) (PTree13.N (PTree13.L 0x1e0000800030010c0627000080006000e400020002c001500f50000300008001800008006b0009c0007000b400020001400140000c001b000140027) (PTree13.L 0x670011000110002000090000800080006c002f000080ab900008009d0000800480000c00020000c00200000c019400008041400a30000a005700002) (PTree13.L 0x3000080026000bc00060000800140038000250000800110000c000600020008500008000e000940026002200012000700133000480051000b40038))) (PTree13.N (PTree13.N (PTree13.L 0xd00008025a02724007f0000801050000800030000805660001800020007c00730010c000a000080008000080005002b000050001c000201cdc000c) (PTree13.L 0x20000800030000c0003000080072000bc0002000080063003a4002600008000401b4c00a7000480015001cc000600014000c000d00002000080002) (PTree13.L 0xc0028400020015c00030002c0002000d8001300074000f0001c003100008000200030000c00008000200008000f0001801650012c03b3000140044)) (PTree13.N (PTree13.L 0x250000c00020000c00090000800020000800050022c0006000bc0002001f80006013200adb0400c00020210800030008c0007002000003000100002) (PTree13.L 0x2000180bc30000804000000c00020003000020011c000800008010d000140069001080a770003000b10003c0003001e000020000c00020002c0009) (PTree13.L 0x20000800020001400020001c0002000d8000200434000d00bf000100000800030001800020000c00030003800150000801f90003c02890000c0056)) (PTree13.N (PTree13.L 0x780000c00070000800060000800040002c01ca0000c002c0069c00020000800740001000020000c000200028000400054000f0001000700012c0002) (PTree13.L 0x30000c000a00054001a001b000020000800040028800020000c00510000800020057800a500088000200cf400040009400050000c02910001800dd) (PTree13.L 0x2004c0005c00110000f00c7000020000800a90007400070000c00160000800030000800050036400070000800020000800030000800460013c0002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x60e0005800020001c004f0001c00050020400120002c008400084001e000c00005006b800030001800020000c000500044000200358000d000080006) (PTree13.L 0xe300b20000303750000a000e00037000300002000580147002fc00020001c001100fac01e804a100002000a4019400010023e000080002000080008) (PTree13.L 0x160000c0295000400006002b8000200008021f0001c00020000800620005000020008001c100008000200180000a0000800020003c0039000080067)) (PTree13.N (PTree13.L 0x20000800050043400270000c000200060000200f64001b00d9000020002c000400044005a0055400070011c000500008005700064000d000080006) (PTree13.L 0x20005400020000800050000801200055c0006001fc0002001fc00fe000180002003cc0002003b8000200018000400034000800524000200008003c) (PTree13.L 0x5000a80002000ac00020000c003900030000300610000400008002d020d0002b0000805a101e3c000300020001600018001904610000200a440006)) (PTree13.N (PTree13.L 0x500074002900014002700028000200354000300020000400008000a000180006000d400b9001500003002180030000900002000080005000080003) (PTree13.L 0x600024008b00008000d000180006010dc000d000180035000d400260003400020003004500002c000300008000500214001e0042c0048000080002) (PTree13.L 0x2002700002000080113001b000060000809dd00038000300014001800010004500078001500008001800070011e001400002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200084000b00020007f0001000030005800360003000050000800020000c29130002400020000800aa0000800170014c0010000080007004f80002) (PTree13.L 0x200010001d0333800020002415320000c065f000180002000300003000280b5700088000200008000b0018400090000c001000010011b001600007) (PTree13.L 0x20003c0015001180075007c800030036400020000800040011c00020001400030006c000b001080014000080003006e002580004800020001c0008)) (PTree13.N (PTree13.L 0x2000e0003500008018a0131c00070001c0002015a0000700050001b00060001e000380086000c01d8a0001000020025801050005c001600008000a) (PTree13.L 0x200008000200008000b0000c0020000180002000700002000780161000340006001b40124000e0001e02a14000a000080003003ec000200008001c) (PTree13.L 0xc000080003000480080002dc00020018400fc00008000a000680002003cc00020013401330000c000f000dc00030035400090003c0007000080002)) (PTree13.N (PTree13.L 0x300048000200008000200f8000020003c0029015f400020004c01ea00008000900044000300008007e00220001001ebc00b300020000b0005c00d3) (PTree13.L 0xb700010000c00018000500008010f00104000600008002d0020800030070c0002001d00124004e0000b000740158000b00003000ac0004000080167) (PTree13.L 0x2000e80004000780067000240002000080002001840020000e80011004400003002e80004000200007003100007000140002000400002000d8062f))) (PTree13.N (PTree13.N (PTree13.L 0x20000803400004c00480000c000a00008000200020000600014014c00008001b00034000e0003401fb005a8000400dd400020001c000f000580006) (PTree13.L 0x83000bc000a004b400020005c002a0000c0194000d800020000800cc000f003d80000c000700020000200078008a000080032000080002000800002) (PTree13.L 0x20016000340003c0002000d400020018800110000800060001c00100005000130009800040000c00670004c000200040002c0004c0008000a800b4)) (PTree13.N (PTree13.L 0x2a0000800130000800190015c00020001c00020007803ef00008002b0001800240000c0003000600006010a800020000c00020001c007e0075c0125) (PTree13.L 0x60004c01ec00008000300008082b000540012000080061000ac00310000c00650003c006300468001f00008000600008008b008fc0002000080003) (PTree13.L 0x400008000500070000300118002900008069b00030000600aa401e200080000200018005e0000800020002400040005000d0000140002000c80002)) (PTree13.N (PTree13.L 0x4000080198000840007008b40012000ac0005001cc001a0003800030000c000300008016000008000801fdc0003000d4000800024000d000080010) (PTree13.L 0x60007400110000800090021800080001c005c0079400050000800040000c002200040002900068000a003440026000b00004000080002000080004) (PTree13.L 0x20000c00350000800700003c0024000080017000380006000140023000e00002000480002000080005002a40006000f8000200020000300034006d))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000580003004dc0003000b400220009c00030004000090002000020003800020000800020006c000400008000a0002400190000c000200a7c0002) (PTree13.L 0x200008000200008000e000f4002500c7c0038000f8029b0000800070009000020001800020001c000400008018c005ec00020000c0002000cc0002) (PTree13.L 0x20000c000b000780004002f0000e00008000400064000b00058000200484000200010003000034003a0008c00020000c0002018840009000c00004)) (PTree13.N (PTree13.L 0x2009f8000e009280003000700002000f400060001000030002400020028400020109c000200008000d0000800110000800030003800ac000340042) (PTree13.L 0x3000240150000300002000240002018600002000240002000080073000080002001c0000a0000808a1001140038003e8002302060016c0002400cb) (PTree13.L 0x3000080003000080002000ac00560000800020097c0004003500006000080c1000008002c00008000300b480002000f4002a000300002001940041)) (PTree13.N (PTree13.L 0x20000c00270017000210000c001901448000300078000d015d40010000140030001380002007ac0002001300003000080007000080002000100003) (PTree13.L 0x4000080035000080002000ac0002000240002000080002000080060000080007009b800020008c008e0006c0003000b000ff000080004000140005) (PTree13.L 0x20000c02e0001200a410020c03590027c00020002c002d0000c0044001f4000200008000200490000b00194000200008000900018000300158000b))) (PTree13.N (PTree13.N (PTree13.L 0x3000080002000080002000080005001dc00020000801340002c0cf40003804380038c01cd0000c09a900008001e00024000d0001c00070000c000b) (PTree13.L 0x2001b000130018000320001400020004c00020000800090020000070003800020001000020008000190015c000200008000200064027801a1c0002) (PTree13.L 0x20000c0003000080002002c000100001800d10007800080003000020000800020000c00020014c000200290000203100000c0031c0007000f40002)) (PTree13.N (PTree13.L 0x30000800020004c0003009a4000200014000300044001b000140038000e8000b000240005008e8004800008002b000080002000140014001e40002) (PTree13.L 0x14f001cc058f00008002a0000c000200008018400008000200008001000008004f00048000200018000b0009400040001c000b000080003000980002) (PTree13.L 0x400024000c0000800050000c00900000801260000800050001c049b00308000300008008400008011b00010000200008003b016d800400000c0003)) (PTree13.N (PTree13.L 0x80000c00030004c007e000080008001b000130000800d50001000120000814aa01ca400030000c000d0009800b50000c00090000c0002000080002) (PTree13.L 0x300008000e0000800060000c00020002407ee0000800030002c00040000800030000c00020000800f8000d800020056c1cbc03b5000370036c0005) (PTree13.L 0x20000800020000800020005400150000c00020000c0006002f0044b00248000200020000b00164000a015680002000200003000480002000380003))) (PTree13.N (PTree13.N (PTree13.L 0x200010000200008000b00348000200074000400008002300008000e0000800020005400020000800bd0000802c60001c000d000d00010000b4000b) (PTree13.L 0xc0001800060000800020000c000200170000900018009b00118001c00034001401cfc000200008000400354044d00040000b0000c00f1000100019) (PTree13.L 0x40005400020004c0003000080021004a00015000080005000dc000200068006e0000c0002000080013000080002001e4000200010002c000140002)) (PTree13.N (PTree13.L 0x4008f8026c000080002000080002000cc01fd00008000200010000302c6002150022000080000c000b0000800070027c00030000c0002019540003) (PTree13.L 0x200008000200008000300018005300008000200018002505b04001800150000200020001f001d800be0000c00020028c0002028c800020026c0002) (PTree13.L 0x20000c0002000b400640000800020005803e40006c000b0003800020000c00260019800690000800060000800020000c00040000800050070c000e)) (PTree13.N (PTree13.L 0x78000080002000b800020000800020001000040000c0002012440005002dc001800024000c0002c00ad00464005600008001900b500751000080002) (PTree13.L 0x20000c00020000800020005000030004c000c0002c00020008c002e0000c0002001bc000300190001301b6000030000800440013800070000c0007) (PTree13.L 0x3000f4000a00084003800034000200008001800088001f0000c00730018c00020014c000200008000200010000d000080040003cc0031000780050)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x20002c0002000f800020029000020008000070005400030196c00160001c000800008000200008001000234000200008001e0000800fe00050000c) (PTree13.L 0xf0000800470009000090007c004c0000800250037011b300aa800030002c00020002000540000800e400c0c000e00014000e0004000020004c0006) (PTree13.L 0xb000080002000fc000200304000b00008004b0002800790009800020000c00370089c009a000180002000240007000140013000080002000080088)) (PTree13.N (PTree13.L 0x30000826ea0005000060002c00020001800020012000600000c00020000c000e000340038000b800520007000020008000090000800bf000080002) (PTree13.L 0x200008000d00050000d0001c00280011000420004c01190000800030000c007d006d800020053c00020002c000300008003f0001400020001800bd) (PTree13.L 0x70000806550000c001400044000201c9800020000820d800018004302f48005c0000800020195c000d00010000300008009f000200041000080005)) (PTree13.N (PTree13.L 0x67000080003003a80007004e00005002bc0016000ec00020005000980030000250007c002f0000c000200070001a0000c004d0000800030032400fc) (PTree13.L 0x20000800060004c000e000080003000080002000080047008a4004d000080023000240a3300060007e010d4016a0000800070002c0011004480085) (PTree13.L 0x20000c0021001b000030000c001200018003a000200006001d00002000140002000100002000080037002ec001300008002400164002f0113c009c))) (PTree13.N (PTree13.N (PTree13.L 0xa103e2c0008000d400f0000080002000f80004000b4000200014000300010000400130000a0008400020001c007800128000e0020c0002000480004) (PTree13.L 0x910000800030004c01ac00930000a00008000800008044f000e8000200018000200008012f000080005000240002000c0000200008003f000fc000c) (PTree13.L 0x50020c000d00638026a0000c0111024b00a860002800020008000180008000e200038000300008014100038000203a3c0002002300002000080006)) (PTree13.N (PTree13.L 0x800008000900020005300bc800020001c000800008000a00008000800010025a0012c028900054000500258001f000a4001e00008002d000080008) (PTree13.L 0x80007c000a0005000220006001260001000330005c00030001c004c000080306001dc00150000800020001800020000c00040000800020002c0002) (PTree13.L 0x20009c009f00044000200488000200008009d00044004100044004800280000200168058200008000900008000300008035d00008000f000080003)) (PTree13.N (PTree13.L 0xb00008000300008000e000100038002e800bf0005c004f0000c0028000080004000380002000080031008940289001180008007a00002000080008) (PTree13.L 0x700064001900008000200c8c0019010d80002000080003003f00038009e8000b0021800030004c00d9029ec0003000080002005bc001a000600492) (PTree13.L 0x4000080002000340088000080002000080086000640002000080008002900003003900008000500005001c800bb000080002003a40002003840022))) (PTree13.N (PTree13.N (PTree13.L 0x8000e40073000240113000ec00020027800030004800020000804ba00064000d00008001300144000202ca8003700008001900008003b0000c0002) (PTree13.L 0x400070001500008000300040000300008000e0004c00040015402560000800020057c0003000080002000480005008c8004a0000801070075c00a7) (PTree13.L 0x30000800020384004eb0012800100000800030000800280001800180000c00020003003c400234000b0001c000800008017c00074024b000080013)) (PTree13.N (PTree13.L 0x20000800100000800080139000090003003a000110011e0000c00ca00028000300008024f0000800020001400080001c000a00010037c002e80004) (PTree13.L 0x20003c00320021c04a10000c004900008000200108001f002bc000200008003800028000b0006400020003000040001400050014c000a001b0000f) (PTree13.L 0x1f50016004d0000780002000180005003240006000080002000380012000780133000080002003a0001d0007c0002000080002000080025001c80002)) (PTree13.N (PTree13.L 0x50005000140024c00100006000020005c002600018005f001d80005000580018000a000340000c01170000800040000800020000800030000c0003) (PTree13.L 0x20000c0003000080002003b002990005c0002000140005004e804bd0002c000300064001e0001000980051400060003c02740002400020000c008a) (PTree13.L 0x200008000200400001e00008000200008003f0001000530018800150001c0002000ac000e00008000c000140004000080004007680015001200023)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x3a00034000500094000e0000800040003c00020000800090000800060000800030038c00040016800020000800090000c0130000a00002000080002) (PTree13.L 0x12001f00002003e40002001dc0002000a4006a00008009d00078000a00008002400340000400008000600008000300044001a00010043300008000d) (PTree13.L 0x2000cc0002000080b630000800030000c00020002800090005401fb0002c000505be0000e0000c0008000500010000f00002002240003000180081)) (PTree13.N (PTree13.L 0x20000806f50006409d50008000020003c0002003c8000f0001400020000c000200008000200120000300db8000f0000c00e1000580139000440002) (PTree13.L 0x67000d0000e0000800ac0018001b200518000d0052c000800018005a000080006002dc0002000080037000080004000180005000280002000080016) (PTree13.L 0x1470004c00020079400020013c000400008002900030026700010000500a100005000280002001c8000200008032900288022f000b40017001140002)) (PTree13.N (PTree13.L 0x30000c00040001000300000800020030800620021c00020070400020000800020004c00330000800020096000030082c001f000400003000080002) (PTree13.L 0x20017802c10000800020002c002a0001000ef0001400020000c002700040005c0000c08930000809b400070002a0005c004e00014010b000a00002) (PTree13.L 0xe0000c00840000801bc00044000200008000200068000400038000b000080002000780034002b400020009801b2001c800030016c003b000640002))) (PTree13.N (PTree13.N (PTree13.L 0x2000f80004000a406e70183c00020001c0262001f800020003400020000c00080011000020000800290000c00050000800020001c009a000580004) (PTree13.L 0x4a0012c00040000c02b7000080ebb000080d9100018000200008049a00008000300008001700010000500138004c028680003000800003000080002) (PTree13.L 0x20000800020001000020000800040000c0002000080005000300002001a800240000800020091800dd000340008006cc01aa000080016000d40002)) (PTree13.N (PTree13.L 0x4fe00030006200008002700540000a01c0800020012000060000800020063c00040000800610000c000400008000500db0000200b50040500008000d) (PTree13.L 0xb00008008c000200002003ac003500008000300008000700008000200024001f00010000b0032c0011000c0000900c0c000900010001c005f80002) (PTree13.L 0x20000800030000803ce0000c00a900008000e000080010000080044002c400040006c000400008000b000080022000e00002002940002000640002)) (PTree13.N (PTree13.L 0x300008000201e44000a0017400150005000120000800ee0077800020000c000200054000300010005e0000c0002005bc000300020002e001fc0002) (PTree13.L 0x20012000450000800030001400020000800030001000020000800070000c00030001c0010005f4000d0000c000300078008f003c00040000080002) (PTree13.L 0x20000c01110000800fd00010002a001e8000d0001401ff00008000200008000200008008f000080018000080005000cc0003000c4000d000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200008000200008003400008000900010002a018a800030002c034d000c800130009800020000c070f0010400400000c00090000c000200354001c) (PTree13.L 0x2000c0007d0000c00080131800380000c00020003c00220000800590001400020000c00490002c0003002340002000080002000180002000080002) (PTree13.L 0x200dc800040000c0018002b00050002cc009f000d40002003c400020001000030000800020008c00020012c00030006001f80000800020046c0002)) (PTree13.N (PTree13.L 0x3a0059400270000c00600000800640000c000d000d000020000c000500388001000008001e009180002005b006df000280002003180059000080002) (PTree13.L 0x20007c00120000800020000c0252000b8001700dc4000500008001a00024000200084000400008000c0001c000200058001000a20000400008001a) (PTree13.L 0x20013c000200008001d00024001b00054000500090000200134000c0002c009c00044005d002bc00020002c001c000f4000300068001b000800006)) (PTree13.N (PTree13.L 0x20000800dd00008000b000080004000540003005d8003300008000200028001700024000d0028c000600014003c001200010001080006000080005) (PTree13.L 0x500b34000b000780008000b400030001002700003000030000c0010000540002000c800020013000020005c00030000c000300028005d000380002) (PTree13.L 0x20017400c7000fc002700020003d0000c00020001c00020000800030018800030000800140000c00120001c00030000800020001c0002000300010))))))
private theorem primal3_ok_14 :
    ∀ α : ℝ, (169 : ℝ) / 200 ≤ α → α ≤ (22 : ℝ) / 25 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 169) (q₁ := 200) (p₂ := 22) (q₂ := 25)
    (D := 100000) (A₁ := 140865) (B₁ := 55673) (A₂ := 142878) (B₂ := 54338)
    (jTree := jPrimal3Tree_14) (vTree := vPrimal3Tree_14)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_15 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686862a0a45a) (PTree13.L 0x1089828a18559a) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08914) (PTree13.L 0x10951090aa216) (PTree13.L 0x4261068992a42)) (PTree13.N (PTree13.L 0x2882606052a906) (PTree13.L 0x619586428a20a) (PTree13.L 0x15149848264205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0954a9a24a92) (PTree13.L 0x159558265a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x592894a626569) (PTree13.L 0x8a444aa52a582) (PTree13.L 0x256968a562868)) (PTree13.N (PTree13.L 0x2285598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a44022))) (PTree13.N (PTree13.N (PTree13.L 0x2a1a56a9944686) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98161a69569)) (PTree13.N (PTree13.L 0x185221095881a) (PTree13.L 0x2009516495a6a1) (PTree13.L 0x1094418015108)) (PTree13.N (PTree13.L 0x8262a1651a009) (PTree13.L 0x1a6225420985a8) (PTree13.L 0x1520a098a94244)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x519089528a619) (PTree13.L 0x102922814a5200) (PTree13.L 0x114694a2a65a95)) (PTree13.N (PTree13.L 0x10254244061064) (PTree13.L 0x8a685591a4429) (PTree13.L 0x5849206109a)) (PTree13.N (PTree13.L 0x89500545a4aa8) (PTree13.L 0x10596825459026) (PTree13.L 0x16405591014265))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854428) (PTree13.L 0x452a610584a51) (PTree13.L 0x11011a88181142)) (PTree13.N (PTree13.L 0x1a9a60a82118a9) (PTree13.L 0x1a66a64a998469) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84451) (PTree13.L 0x25a64a19488852) (PTree13.L 0x456992259282))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111689) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2122912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa48a41122a0a4) (PTree13.L 0x6690a2022526)) (PTree13.N (PTree13.L 0x15218169a6a116) (PTree13.L 0x15a8842640a652) (PTree13.L 0x15a68915261489)))))
private def vPrimal3Tree_15 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x700280001c00064000e00018000800008000d0000800050000800610000800020000800120000800050000800020000800020001c000e000080002) (PTree13.L 0x20001c007200008000f000200090000080009000540002004ec001c0000800060000c00080000800060000800020001c00240000800020001c0002) (PTree13.L 0x20000800070004800260049400050000800020000c00490000800020000800020000800220087c001100008001100010000400008001b000080021)) (PTree13.N (PTree13.L 0x2000e4000200c7000130001c00020008400a5000b0000200008000200008001700048000e0000800070002c0022000080002000080004000080002) (PTree13.L 0x2000a400240017c000700008004a00008007a000f000020000c00340000801dc018500231000080007000880002000080007000080005000080006) (PTree13.L 0x20008000020000800020000800350001000020015c00020020800030000800020000800180001c0002000080002003f4001500040001d000080003)) (PTree13.N (PTree13.L 0x70001c0005000d80005000080002000280002000a800950081c00050000800c50000800020000800020010c0002000140117000a40011003840079) (PTree13.L 0x20002400020000800030000800020000800020001c00090000800620007c013a0012800110009000020001000630005c0002000080002000240008) (PTree13.L 0x2000080002000e000020000c0003005d4001b000080002000680002000a80002000080019000080021000d0000200008000200794000700020003c))) (PTree13.N (PTree13.N (PTree13.L 0x20000800070005800020000800020003000020000800040007c001a0000800020001800020000c000e000200002000080041007340009000280007) (PTree13.L 0x90003800020026400020007c001000008000200008004400008000300008000200008001300020000300008003100008000a000080002000600002) (PTree13.L 0x70000c0002000080007000b000100003000020000c0183000180093000380003000080002000d00003000a0000800ef40002001f00009000080002)) (PTree13.N (PTree13.L 0x20006800020000c0002008140008000140007000ec0002007bc000200130000200008000200008000200010000e000240067000cc000f00b780002) (PTree13.L 0x24000500007000080012000080021000c80002000080002001d4000a0000800050008400020003c0013000ec000200008000200024002400070002f) (PTree13.L 0x200008000200008000700008001b000080002000300002000a0000400010000200008000b0003000070005c000200080003800ddc0002000b00002)) (PTree13.N (PTree13.L 0x20000800040000800030200c0025000180046000080014015a400390000800020000800340000800070003800020004c0072000080002000080002) (PTree13.L 0x200640000200008013f000080002004f800040002000040000800020000801650000800020007400020000c076400140000200008001100008025f) (PTree13.L 0x200008003b00008021900020000200024003e0000c000200008000300020000200068000200034000f000200002000e80002000080002000080054))) (PTree13.N (PTree13.N (PTree13.L 0x20002800070000c000b0000c001f0001801100000800020000c00220000800020000c00020000800120007c00080000c00280006c0002000280002) (PTree13.L 0x70000800020000800020001000780000800020000800020089800020000800070000c0053002c80003008f400020011800b300008002a000940002) (PTree13.L 0xb90064000160000800ed00008000a000c80002000180002000200002000080043000080002000080002000080002000340003000540005000080013)) (PTree13.N (PTree13.L 0x9000680004000280002000cc00080000c0013000c800020003c03ba00008000b000700002000080005000100002000080011000080002004a40002) (PTree13.L 0x20000800020000c00020030402f000228012001a6400110001c00050001c00020000800020011800020001c00080021c0002000080005000100002) (PTree13.L 0x200008000200030007800014000200008000200008000200020000400008000200008006600010001400020000200008002f000d00198001f40025)) (PTree13.N (PTree13.L 0x20000800020001400020001800020000800020008800cd001080081000080009000100002003b000020000800020000800610000805260007c0003) (PTree13.L 0x500008001200014000d001f4000e003500002000200073000140002000080002000300002001000002000080002012dc00020006c0002000080002) (PTree13.L 0x20000800020003800020000c00530000800080001c000200008000200008000200008000e000080002001b0001500014003500d4800050002c0008)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x80004800020002400020000800020022c003500008000200040000200030000400020000200008000500018000200008000200018009d000080002) (PTree13.L 0x4000080002000080006000340006030a80002000440022001100003000080002015680002000080005004cc000300024000500024000200008003d) (PTree13.L 0xd0000800020000800310017000040001000020000c00020003c006100020005000288004900064000200050000200224000200008000a000080002)) (PTree13.N (PTree13.L 0x2000080002001f00010004140002000300002004c40151000280002000080004000380002000d40002000080002000100002000080010000080002) (PTree13.L 0x200008000c0000800110002000020004c007000028004f00010000e00020004f003e000020000800020002000020004000020041c00020001c0002) (PTree13.L 0x2004880002000100092000080010000e80534017a000180005c00a800008003500008000400008000400008000a0000800020004000110000c0017)) (PTree13.N (PTree13.L 0x1f000080035001fc00cf000140002001c800020000800040002000020003400060005c00fa000100004000cc000300008001e00008000500008000f) (PTree13.L 0x2009d400040000800020002400020000800020000800080025400160000800020003c000d00028008f0000c000200008002d0086c00020003c0009) (PTree13.L 0x400008000200010001a000f800020001000020000801ec0009c000d00008000f004d0002d00008000a00008018f0001000430000800140005c0029))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000c017500018001a0005c00020009c0002000080086000080002000880004000300002007fc000b000080483000800005000080011) (PTree13.L 0x23100008006b001b00020001f4000200008000d00010000f00008006b00008000200030002a001840002000080002000080002000080138000080002) (PTree13.L 0x20003400040006400020004c001a00008002900008000200008000200008001b0000800df00008000a0000800050000800080017400020000c0002)) (PTree13.N (PTree13.L 0x20000800020001000c00000800040001000130000c002a000b0000200008008b00024000200008001300008000d000300005000100009000140004) (PTree13.L 0x450007000060000800040000800080000800020001400020001000080000800530006c00220000800020000800020002c000b00008000200008000a) (PTree13.L 0x50001c000600008017000008000400008000200008000200008003200008012f00048001900010000600008000d00084002c000300002000140008)) (PTree13.N (PTree13.L 0x100000800020007002740000800040004c000200010000700554000200008001000008002300038000400050000200008000900008000a00008000d) (PTree13.L 0x230006400080001000050000800050002800110000803c500008003f00008001b00008000200008000f000080094000080176003840004001dc0002) (PTree13.L 0x200008000e00044000200008000c00164000d0000800060000800040001400300000800070002c0013000dc00080002400650001c001c0003c0018))) (PTree13.N (PTree13.N (PTree13.L 0x60000800d400e40002b00008005e0000800020000801f900010000200040002c000580005000080005000080002000ec00020000c000200a880007) (PTree13.L 0x20000800020000800020000800360003c000200008001f00150000f00008000200964004200024000b000b000020000800080004c0002000080002) (PTree13.L 0x80010c00020007c00020001000020005000080002400080001400100000800020001000060000800020000800070000800820007c014d00008001c)) (PTree13.N (PTree13.L 0xd000080002000080005000080002000080002000c80004000580002000ac00020072c03d801740000200bc400020003c0003000ac0002000080002) (PTree13.L 0x20000804210000801740000800020001800020006c000500008005a0000800270006003ef0001800440001800020009c0002000080002000140006) (PTree13.L 0x20000800020000800020000c000200054000200180000500440000900008000200008000200008000200020000d0000800d00002000f2000080020)) (PTree13.N (PTree13.L 0x280000800030000800030000800020001000b100008001100248000200008002700008000200008000200010000200028000800008002f000840002) (PTree13.L 0x20000800070001c0010000b80002000080002000e8000200008001b0000800020025400370003400020048c00020003000020000800e800010004b) (PTree13.L 0x2001bc0021000640009004c0000200008004b00034000300008000700008000200008000200120000300008000200008000200008001f000740002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2400002400020001000230000c0002000b8000c0000c002d00038000b0005800040024c00020001000020000800020001400020012c0006000080003) (PTree13.L 0x4d003e000020153400040005800120001800020001c00740010800020001000060059800ac01c5c00020003800890000800c8000080002000080004) (PTree13.L 0x90000800f6000140004000ec00020000800b20001400020000800280002000020002800a30000800020009800050000800020001c001c00008002d)) (PTree13.N (PTree13.L 0x2000080003001ac000c0000800020002400020052c000c004f400020001800020001c0023001d8000400070000200008001d000400005000080004) (PTree13.L 0x200024000200008000400008006e002300004000bc0002000ac00540000800020015c0002001440002000100002000180005001fc0002000080018) (PTree13.L 0x40003c00020003c000200008001b00018000200234000200008001000be0000f0000801f500a60000200014000c0001000100194c00020037c0004)) (PTree13.N (PTree13.L 0x400028000e00008000e0001400020014c000200014000200008000600010000400064004c000800002000b80016000440002000080002000080002) (PTree13.L 0x40001000360000800040001000040060000060001000140004400150001000020001401980001c0002000080004000bc000c001740018000080002) (PTree13.L 0x2000e0000200008005e000a000040000803950001c000200010000a0000800160003c000900008000d0002c006e000680002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200048000600014002c000080002000240018000180004000080002000080fa500014000200008003e00008000a000880006000080004001b40002) (PTree13.L 0x200008000b0129c00020001407ed0000802600000800020001800020000c04250002c00020000800070009c000500008000900008005f000840003) (PTree13.L 0x2000240008000600029002a8000200140000200008000200064000200010000200034000400068000a000080002002ac00d0000200002000100003)) (PTree13.N (PTree13.L 0x2000540012000080083006840004000100002007c0000400020000c00020001000018002e000540ade000080002000c80062000200009000080004) (PTree13.L 0x200008000200008000600008001000010000200028000200040008700018000400094006700050000a00ff0000500008000200158000200008000d) (PTree13.L 0x800008000200018002f001100002000b40055000080004000280002001380002000780069000080006000440002001640003000140003000080002)) (PTree13.N (PTree13.L 0x20002400020000800020056400020001c0010007fc00020002c00ab0000800030001c000200008002d000c0000800b7c004000010000500034004e) (PTree13.L 0x4200008000500010000400008005c00054000400008000e000c00002002700002000d00079001b80007000300076000400002000440002000080076) (PTree13.L 0x200054000200028002200010000200008000200094000a00060000c001b0000200114000200010000500108000300010000200018000200050026e))) (PTree13.N (PTree13.N (PTree13.L 0x200008013f0001800210000800040000800020000c000400008008c00008000b0001400050001c00c3001ec0002005140002000100006000240004) (PTree13.L 0x2f000440004001a400020002000100000800990005c000200008004300060015d00008000400014000200034002e0000800140000800020003c0002) (PTree13.L 0x20008c00130001800020005c00020008000060000800030000c00060002c000700030000200008002800020000200018001100020000800054004b)) (PTree13.N (PTree13.L 0x1500008000800008000a0008c00020001000020002c015600008001100010000e0000800020003000020065000020000800020000c003200274006b) (PTree13.L 0x40003000a60000800020000803050002c00090000800220004000150000800210001c002200174000c000080004000080030003300002000080002) (PTree13.L 0x20000800040003800020005c000f0000802740001c0004003a800af000280002000100020000080002000140002000180048000100002000580002)) (PTree13.N (PTree13.L 0x200008009b0003400040030c0006000380003000bc000a00010000200008000200008007700008000400cb40002000500004000140008000080009) (PTree13.L 0x4000400009000080007000b8000400010002b002d8000200008000200008000e0002400100003c000300164000e0004c0002000080002000080002) (PTree13.L 0x200008001700008002c00020000e0000800090001c00030000800100004c0002000240002000080004000f800040006800020000c0002000200039))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x20002c0002001d0000200060000f0003800020002c00030001000020002000020000800020003400020000800070000c0008000080002003f00002) (PTree13.L 0x200008000200008000400058000d004a800180006400fb0000800030004400020000c00020000c0002000080093002140002000080002000480002) (PTree13.L 0x20000800040002c0002000f80005000080002000240004000240002001ac000200008001100020001f0003c0002000080002008b80007000400002)) (PTree13.N (PTree13.L 0x20038c00080034400020003400020005000020000800020000c0002000e40002005f0000200008000700008000500008000200014003600020001b) (PTree13.L 0x20001c006c0001c00020000c0002008d800020000c0002000080025000080002000a4000300008032c0005c001a00144001200b78007b0000c0045) (PTree13.L 0x200008000200008000200038002200008000200364000200130000200008047f00008000f00008000200448000200058001100014000200094001a)) (PTree13.N (PTree13.L 0x200008000d00088000d0000800080070800020003800070078c00060000800160007c0002003200002000600002000080003000080002000080002) (PTree13.L 0x20000800150000800020006400020001c000200008000200008001d0000800030039000020003c00330003000020004c005b000080002000080002) (PTree13.L 0x20000801060005c03af000b00134000dc00020001c001100008001e000a40002000080002001a40004000840002000080003000080002000740004))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800020000800020009c000200008006c0001004d70001401860013800a700008039c00008000d0000c00090000c0003000080007) (PTree13.L 0x20009400060009000100000c0002000180002000080003000cc000300020000200008000200038000d0007000020000800020003000e9009440002) (PTree13.L 0x2000080002000080002000e0000a0000c004f0003800030002000020000800020000800020006800020010000020114400080012800030005c0002)) (PTree13.N (PTree13.L 0x200008000200018000200374000200008000200018000d00008001d0005000050001000020034c0019000080012000080002000080009000c40002) (PTree13.L 0x7a000a0022a00008001100008000200008008400008000200008000900008001f0002800020000800040003000020000c0005000080002000580002) (PTree13.L 0x20001c00070000800020000800300000800640000800020000c01aa0011400020000800350000800650000800020000800170083c0015000080002)) (PTree13.N (PTree13.L 0x300008000200028003100008000300098000a00008004700008000800008076b00a9800020000800080003c0042000080003000080002000080002) (PTree13.L 0x20000800080000800030000800020000c02d400008000200010000200008000200008000200008005c000580002001cc0aad015a40016001240002) (PTree13.L 0x200008000200008000200020000b0000800020000800020013001a5000d000020000c0005000800007007d000020000c0002000240002000200002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800040014000020003c00020000800150000800080000800020001c00020000800480000800fe0000c00080004400090003c0007) (PTree13.L 0x700008000200008000200008000200080000700008003c00058000900020000a009fc00020000800020011001ac000200004000080050000080008) (PTree13.L 0x200028000200020000200008000e00200000900008000200050000200030002e000080002000080009000080002000c4000200008000e000080002)) (PTree13.N (PTree13.L 0x20031400dd0000800020000800020004000b10000800020000800020101c00be000d40003000080008000080003000d40002000080002008f40002) (PTree13.L 0x20000800020000800020000c002000008000200008000e0213000080007c000200010000b000a40041000080002000f8000200e9c0002000d40002) (PTree13.L 0x20000800020006400230000800020002001630003000080002000020000800110008c0022000080002000080002000080002000080002002a80005)) (PTree13.N (PTree13.L 0x2d000080002000440002000080002000080002000080002006740003000fc00080000c00080001c0038001cc001c0000800090044002af000080002) (PTree13.L 0x20000800020000800020001800020002800040001c0002000400012000080002000b40002000880007009b80002000080019000900003000080003) (PTree13.L 0x20005000030002c001200010000200008000c00034000e000080032000ac00020007c000200008000200008000800008001400194001000030001a)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x20001c0002000540002000e000020002c000400024000200984000c0000c0006000080002000080006000bc0002000080013000080064000280007) (PTree13.L 0x500008001f0003c000400028001900008001200120065a0038c000200018000200018001c0000800650043800050000c0005000200002000280003) (PTree13.L 0x800008000200060000200114000400008001d0001000310003400020000800190035800330000800020000c000300008000900008000200008002b)) (PTree13.N (PTree13.L 0x2000080eb60002800030001c00020000c00020006000220000800020000800060001400160004c001f0003c0002000440006000080040000080002) (PTree13.L 0x20000800080002800050000c000e00074001700024006000008000200008002f002940002001c800020001400020000800150000c000200008004a) (PTree13.L 0x200008024400008000600018000200a2c0002000080c840000c001a01148001f0000800020090c000800008000200008003400010001c000080002)) (PTree13.N (PTree13.L 0x24000080002001580003001f40003000f0000a00064000200028003200104000c00030001700008000200034000800008001d000080002001040055) (PTree13.L 0x2000080002000200007000080002000080002000080019002f0001b00008000d0001003b200024003200604008500008000300018000a001740033) (PTree13.L 0x200008000c000a400020000800060000c00130001800030009c00020000800020000c0002000080015001100006000080010000900018006d0003e))) (PTree13.N (PTree13.N (PTree13.L 0x3b016400006000480050000080002000580003000500002000080002000080002000700003000400002000080029000640007000e00002000180002) (PTree13.L 0x3400008000200018009a0034400030000800060000801800006000020000c0002000080061000080003000100002000600002000080019000700005) (PTree13.L 0x3000b400070021c00da00008005e00d9403f000018000200030000800028004b00020000200008006d000100002015d00002000cc0002000080003)) (PTree13.N (PTree13.L 0x60000800060000c00210044800020001000030000800070000800060000c00d10006800eb000280003000cc000b00038000a000080019000080003) (PTree13.L 0x60004400060002400110002000730000800150002000020000c0019000080121000b8000a0000800020000c00020000800020000800020001c0002) (PTree13.L 0x2000300040000240002001a4000200008003600028001900018001b000f000020006c01f600008000400008000200008014d000080006000080002)) (PTree13.N (PTree13.L 0x70000800020000800070000800160011800410001c0024000080010000080002000140002000080010002d000e4000680003002c00002000080006) (PTree13.L 0x6000240009000080002004440009005a40002000080002001e80019003600007000a4000200030004d00ec80002000080002001e8000900028019d) (PTree13.L 0x200008000200014003000008000200008002d000380002000080006000fc00020016c0004000280003000a8004800008000200168000200170000e))) (PTree13.N (PTree13.N (PTree13.L 0x600048003000010005b000580002000cc00020001c00020000801c00002800060000800080007400020102c0013000080009000080019000080002) (PTree13.L 0x30003c00080000800020002000020000800070002400020009400df000080002002080002000080002000180002002e8001f000080056002b4003d) (PTree13.L 0x20000800020156801cd00068000800008000200008000d0000c000900008000200010015d000cc00070001800060000800800003000d3000080006)) (PTree13.N (PTree13.L 0x20000800060000800030073400030001001420007c006d0000800430001800020000800d6000080002000080006000180004000080143001340003) (PTree13.L 0x20001c0014000ac01ad00008001b0000800020006c000d000ec0002000080012000100004000280002000140002000140002000900004000b00009) (PTree13.L 0xbe0008c01ae0003400020000c000300114000300008000200014000800034008000008000200158000b000340002000080002000080011000940002)) (PTree13.N (PTree13.L 0x300020000c000f40008000240002000340011000080023000c4000300020000d000480018000080066000080002000080002000080002000080002) (PTree13.L 0x20000800020000800020016400e40002800020000c0003001b401d300010000200020000b000080039001d000030001800fc0000c0002000080033) (PTree13.L 0x2000080002001a4000d0000800020000800180000c001e0009400080001800020004c0005000080007000080002000080002002d00009000a0000e)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x210002000030003c0005000080002000200002000080003000080004000080002001400002000980002000080007000080072000480002000080002) (PTree13.L 0xa000b00002001640002000a0000200044002900008004400038000600008000e0012c000200008000200008000200018000c00008017e000080005) (PTree13.L 0x20004c00020000804580000800020000800020001c00030002800ae0001000020222800080000800030002800050004c0002000c80002000080031)) (PTree13.N (PTree13.L 0x200008027a0003003a60004c00020001800020015c0005000080002000080002000080002000700002004e40005000080051000240070000200002) (PTree13.L 0x250004400070000800440009800a9001e00007001c400060000c001f000080002000f800020000800110000800020000c0003000140002000080009) (PTree13.L 0x79000240002002a000020006400030000800110001800d900008000200364000300018000200094000200008011e0011c00c9000400008000680002)) (PTree13.N (PTree13.L 0x2000080003000080011000080002001100024000cc0002002780002000080002000280017000080002003880002002f40009000240002000080002) (PTree13.L 0x20008000f10000800020001800100000800540000c000200008000f0001800200000802ff00008039000024000e00028002100008005c000340002) (PTree13.L 0x800008002e0000800960001c00020000800020002800020001400050000800020002c001700144000200034008f000b80002000680020000200002))) (PTree13.N (PTree13.N (PTree13.L 0x20006400020004002610090800020001000d9000c800020001c000200008000400058000200008000f0000800030000800020000c0034000240002) (PTree13.L 0x1b0006800020000801020000805750000804c50000c000200008019a00008000200008000c00008000200070001b00e6800020003c0002000080002) (PTree13.L 0x2000080002000080002000080002000080002000080002000200002000b0000f000080002003ac00500002000030027c009400008000a000540002)) (PTree13.N (PTree13.L 0x1c70001c002700008000c001d0000600a340002000600003000080002002200002000080021000080002000080002004f00002003ec016f000080007) (PTree13.L 0x80000800400000c000200144001400008000200008000300008000200010000b000080005001280005000500005004340006000080009002240002) (PTree13.L 0x200008000200008014700008004400008000800008000900008001b00134000200024000200008000800008000e000440002000fc0002000300002)) (PTree13.N (PTree13.L 0x200008000200b08000700078000700020000c000080056002a800020000800020001c0002000080023000080002001fc000200018000f000b00002) (PTree13.L 0x20006400190000800020000800020000800020000800020000800030000800020000c00090026000080000800020003400340014c001f000080002) (PTree13.L 0x200008006200008005c000080011000a000080000800c900008000200008000200008003900008000c0000800020006800020004c0004000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800130000800060000800150096c00020001001200004c000900034000200008027400064001800008000300008000200154000a) (PTree13.L 0x200064002a000080006006b4001200008000200024000b0000800270000c000200008001a000200002000cc0002000080002000080002000080002) (PTree13.L 0x2004c4000200008000a000f40021000ec00350005800020014c00020000800020000800020004c00020007400020003000aa000080002001b80002)) (PTree13.N (PTree13.L 0x14001f8000e0000800290000800260000800080005c000200008000300144000600008000d003300002001ec027c000180002001100023000080002) (PTree13.L 0x200048000c00008000200008010100050000800564000300008000b0001800020002c00020000800050000c000200024000600388000200008000a) (PTree13.L 0x200074000200008000b00010000a0001800020004c000200078000e00014003f00014002a000e8000200010000e00040000200024000a000380003)) (PTree13.N (PTree13.L 0x200008004c0000800050000800020002800020028c001800008000200018000a000180007001380003000080019000700005000600003000080003) (PTree13.L 0x30045c00070002800040004400020000c00d50001c00020000800080002800020004800020006000020001c00020000800020000c0024000200002) (PTree13.L 0x2000a4005000060000f00010001c000080002000180002000080002000b800020000800090000800060000c0002000080002000180002000140009))))))
private theorem primal3_ok_15 :
    ∀ α : ℝ, (22 : ℝ) / 25 ≤ α → α ≤ (47 : ℝ) / 50 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 22) (q₁ := 25) (p₂ := 47) (q₂ := 50)
    (D := 100000) (A₁ := 142878) (B₁ := 54338) (A₂ := 146396) (B₂ := 52125)
    (jTree := jPrimal3Tree_15) (vTree := vPrimal3Tree_15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal3Tree_16 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x6686862a0a452) (PTree13.L 0x1089828a585599) (PTree13.L 0x6291894104980)) (PTree13.N (PTree13.L 0x285022a0a08924) (PTree13.L 0x12951090aa226) (PTree13.L 0x4261068592a42)) (PTree13.N (PTree13.L 0x2882602052a906) (PTree13.L 0x619586429a20a) (PTree13.L 0x15149848264205))) (PTree13.N (PTree13.N (PTree13.L 0x2a0955a9a24a92) (PTree13.L 0x159558265a54a9) (PTree13.L 0x2061a1a1845141)) (PTree13.N (PTree13.L 0x592894a626569) (PTree13.L 0x8a440aa52a582) (PTree13.L 0x256968a562868)) (PTree13.N (PTree13.L 0x2685598104a544) (PTree13.L 0x12049509105941) (PTree13.L 0x16869a28a45022))) (PTree13.N (PTree13.N (PTree13.L 0x2a5a56a9944685) (PTree13.L 0x24045189029a48) (PTree13.L 0xaa98165a69569)) (PTree13.N (PTree13.L 0x145221095881a) (PTree13.L 0x2009516495a6a2) (PTree13.L 0x90a4418015108)) (PTree13.N (PTree13.L 0x826261651a009) (PTree13.L 0x1a6225820985a8) (PTree13.L 0x1520a098a94244)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x519089528a609) (PTree13.L 0x102922814a5200) (PTree13.L 0x116694a2a65a96)) (PTree13.N (PTree13.L 0x10254a44061064) (PTree13.L 0x8a685591a4469) (PTree13.L 0x5849206109a)) (PTree13.N (PTree13.L 0x89500545a49a8) (PTree13.L 0x10996825459026) (PTree13.L 0x16405991014165))) (PTree13.N (PTree13.N (PTree13.L 0x21599a44854424) (PTree13.L 0x4522610584a51) (PTree13.L 0x12011aa8181142)) (PTree13.N (PTree13.L 0x1a9a20a82118aa) (PTree13.L 0x1a66a64a998468) (PTree13.L 0x1a044516116094)) (PTree13.N (PTree13.L 0x6206961a84651) (PTree13.L 0x25a64a19480852) (PTree13.L 0x456992259282))) (PTree13.N (PTree13.N (PTree13.L 0x1a9945a0111289) (PTree13.L 0x2950a18a298229) (PTree13.L 0x2122912220955a)) (PTree13.N (PTree13.L 0x929109a48811a) (PTree13.L 0xa08a41122a0a4) (PTree13.L 0x6690aa022526)) (PTree13.N (PTree13.L 0x15218169a6a116) (PTree13.L 0x15a8842640a652) (PTree13.L 0x15a68915265489)))))
private def vPrimal3Tree_16 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))) (PTree13.N (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0)) (PTree13.N (PTree13.L 0x0) (PTree13.L 0x0) (PTree13.L 0x0))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x70012c001600038000e00014000700010000a00008000300008003a0000800020000800080000800030000800020000800020001c0006000080002) (PTree13.L 0x20002000390000800080001c00610000800020004c000200294000e0000800040000c00040000800030000800020001c00160000800020001c0007) (PTree13.L 0x2000080003000240018001e0000400008000200008002b0000800020000800020000800110043800100000800080000c000300008001200008000e)) (PTree13.N (PTree13.L 0x200084000200660000c0001c00020004c0002000440002000080002000080009000240007001b00007000200019000080002000080003000080002) (PTree13.L 0x20004c000f000c4000700008002200008003d00048000200008001c0000800d100c6400cc000080007000480002000080005000080003000080003) (PTree13.L 0x20004800020000800020000800020000800020009c00020010400020000800070000800160001c000200008000200218000e00018002a000080002)) (PTree13.N (PTree13.L 0x70015c00030006000030000800020002400020002c00490005c00030000800680000800020000800020007c00020000c00910006c000c002780103) (PTree13.L 0x20001c00020000800030000800020000800020001c00040000800310005400af000d4000d0004400020000c001c000500002000080002000140008) (PTree13.L 0x20000800020005400020000800020035400090000800020004000020005c0002000080008000080017000780002000080002003e00007000140020))) (PTree13.N (PTree13.N (PTree13.L 0x200008000700028000200008000200018000200008000300034000f0000800020001000020000800140001c000200008002b003cc0008000240007) (PTree13.L 0x7000140002001bc000200040000b00008000200008003800008000200008000200008000d000200002000080021000080007000080002000080002) (PTree13.L 0x7000080002000080007000c000050002400080000800d90000c00490001800020000800020001000030004800070086c0002000e40008000080002)) (PTree13.N (PTree13.L 0x200030000200008000200c6400070000c0007000a00002001bc000200090000200008000200008000200010000600024001f0004c0007000680002) (PTree13.L 0x130008c000400008000b0000c001a00080000200008000200134000c0000800030008400020002c000b00008000200008000200020000c000240015) (PTree13.L 0x20000800020000c000300008000e0000800070000c00020005c00020000800020000800050001000070004400020005c0019006a000020007c0002)) (PTree13.N (PTree13.L 0x20000800030000800020141c001900014002300008000c00b3c001300008000200008001d00008000700018000200024003c000080002000080002) (PTree13.L 0x2002c000020000800c30000800020027000020002000030000800020000800bb000080002000300002000080437000a0000200008000e000080146) (PTree13.L 0x200008001c0000800d400008000200020001c0000c000200008000300010000700058000200018000a000200002000800002000080002000080038))) (PTree13.N (PTree13.N (PTree13.L 0x20001400070000800070000c000f00010009e0000800020000800020000800020000c00020000800150006800050006400190001c0002000200002) (PTree13.L 0x70000800020000800020000c004600008000200008000200624000200008000700008002a001100002004dc0002000a8006b00008001c000400002) (PTree13.L 0x33003c4000c0000800610000800080005400020000c00020001800020000800210000800030000800020000800020002c0002000540004000080012)) (PTree13.N (PTree13.L 0x70002c000400014000200088000700008000b0005c000200028018a0000800050003000020000800070000c000200008000c0000800020029c0002) (PTree13.L 0x20000800020000800020018401ab00130007d00d24000b0001c00040001c00020000800020008000020001400040010800020000800030000c0002) (PTree13.L 0x20000800020002800380000c00020000800020000800020002000030000800020033000310001400090001c00020000800140007800030012c0017)) (PTree13.N (PTree13.L 0x20000800020000c000200008000200008000200044006f00088003f00008000a000080002004880002000080002000080033000080217000480002) (PTree13.L 0x200008005000010000a0010000090024400020001c003200010000200008000200028000200084000200008000200a340002000480002000080002) (PTree13.L 0x20000800020002800020000c00250000800050001c0002000080002000080002000080009000080002000d4000a000100015004f80003000280007)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x7000240002000200002000080002001000029000080002000380002000200004000140002000080003000180002000080002000140049000080002) (PTree13.L 0x400008000200008000500024000501d440002000300010000a0000500008000200aec0002000080003002280002000100004000140002000100026) (PTree13.L 0x900008000200008001e000e8000400010000200008000200028003600014002c0013000290003c0002000440002001240002000080005000080002)) (PTree13.N (PTree13.L 0x200008000400104000a0027c000200024000200284009b000180002000080004000400002000700002000080002000100002000080002000080002) (PTree13.L 0x20000800090000800080000c000200038000400020002e000100005000180025001e40002003280002000180002000400002000100002000180002) (PTree13.L 0x200264000200010003e0000800090007802b800d4c000b00024003a00008001a00008000400008000400008000600008000200020000b00008000a)) (PTree13.N (PTree13.L 0xa00008001c001180069000100002000e800020000800040001800020001c000500020009a00010000c00060000200008000e00008000500008000c) (PTree13.L 0x20049800040000800020000c000200008000200008000300124000b00008000200024000d0001c0049000080002000080018003940002000200006) (PTree13.L 0x400008000200010000e0008000020006800020000800fc00088000400008000a001a0001500008000900008009900010002c00008000f00030004b))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800f40000c000c0003000020005800020000800150000800020005000040006c0002003d8000800008028b0003c000300008000d) (PTree13.L 0x128000080037000d40013000d4000200008000c00010000b0000800420000800020001c0019000dc000200008000200008000200008009f000080002) (PTree13.L 0x20002800070003c000200020001800008001600008000200008000200008001000008006f000080008000080002000080008000d80002000080002)) (PTree13.N (PTree13.L 0x200008000200010009a00008000400010000f00008001a00010000200008005500014000200008000f000080007000340005000100005000100009) (PTree13.L 0x31000500004000080004000080005000080002000100002000100006000080041000580016000080002000080002000100007000080002000080008) (PTree13.L 0x40001c00050000800c00000800080000800020000800020000800100000800bf000080008000100004000080006000840015000180002000080006)) (PTree13.N (PTree13.L 0xd00008000200048017a00010000400024000200008000500270000200008000c0000800100002000040003c0002000080007000080006000080007) (PTree13.L 0xf00030000600010000400008000500018000900008020700008001300008001100008000200008000d000080020000080050004340004000f00002) (PTree13.L 0x20000800110002c000200008001300100000d00008000500008000400014000600008000500010000f000a000050000c002e0001c0002000180010))) (PTree13.N (PTree13.N (PTree13.L 0x500008006a006e4001400008002a0000800020000800f200010000200018001b000240004000080005000080002000740002000080002003b40007) (PTree13.L 0x200008000200008000200008016b00018000200010000e000a8000a0000800020000800270002000050006800020000800070002c0002000080002) (PTree13.L 0x7000a800020003800020000800020004800050001000060001400070000800020000800040000800020000800050000c0048000540085000080012)) (PTree13.N (PTree13.L 0x7000080002000080005000080002000080002000600004000440002000400002001e803ef00fd400020066800020002c0002000580002000080002) (PTree13.L 0x200008026d0000800be00008000200014000200088000400008001f0000800130003800e70001400230001000020005000020000800020000c0006) (PTree13.L 0x20000800020000800020000800020002c0002000b8000300188000800008000200008000200008000200020000d00008004b0001c0049000080010)) (PTree13.N (PTree13.L 0x1500008000200008000200008001100008006e00008000c00118000200008000e0003c00020000800020000c00020002c0008000080002000800002) (PTree13.L 0x20000800070001800100007c000200008000200088000200008000e000080002001cc0015000200002002640002000140002000080075000100025) (PTree13.L 0x2000cc0034000380008001f00002000080004000240002000080006000080002000080002000740003000080002000080002000080019000300002)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x13400024000200010001c0000800020006800020000800180002c0006000400004000f400020003800020000800020000c0002000780004000080002) (PTree13.L 0x24001f0000200a7000040003800090001800020000c003a00084000200010000400280006200aa80002000180043000080041000080002000080004) (PTree13.L 0x60000800700000c00040006c000200008000200010000400010001a0001400020001400550000800020004c0002000080002000140017000080077)) (PTree13.N (PTree13.L 0x2000080002000ec0006000080002000180002002cc000d001580002000180002000140018000e8000400040000200008000b0003c0004000080004) (PTree13.L 0x2000140002000080004000080043000c00004000640002000500028000080002000740002000700002000100002000140005001080002000080010) (PTree13.L 0x40001c00020002000020000800110001000020009c000200008000700910000800008010b005ec00020001403a400010000f000100002001c00004)) (PTree13.N (PTree13.L 0x4000180008000080006000140002000c4000d0001400020000800060001000040004c003400010000200054000f000400002000080002000080005) (PTree13.L 0x400010003300008000200010000400338000400010000b0001800100001c00020000c00e30001c0002000080004000680005000c0000c000080002) (PTree13.L 0x20007c000200008002c00028000400008018400014000200010000600008000900034000b00008000c000180031000340002000080002000080002))) (PTree13.N (PTree13.N (PTree13.L 0x20003c0004000100014000080002000140014000140004000080002000080b5b00014000200008001f0000800080004c0004000080004000e00002) (PTree13.L 0x200008000600a64000200008049b0000801550000800020001000020000802bc000140002000080007000780004000080008000100029000500002) (PTree13.L 0x2000140006000300015001740002000a800020000800040003c00020001000020002800020004400080000800020016800630001c0002000100002)) (PTree13.N (PTree13.L 0x200030000900008003f0033800040001000040042c000400018000800010000f0001000140003406d100008000200044002d000100006000080003) (PTree13.L 0x200008000200008000500008000c0001000020001c00020003c004f00018000400048002e000280004008840004000080002000d40002000080009) (PTree13.L 0x700008000200014001b000a400020003800290000800030002000020000800020004c006e0000800030001c0002001bc0002000080003000080002)) (PTree13.N (PTree13.L 0x2000180002000080002001c400020001400090047000020003000440000800020001800020000800150005c0006004680022000100004000300027) (PTree13.L 0x1200020000400010000400008001d000300004000080006000580002001300002000ac0043001e0000300024004400024000200068000200008002a) (PTree13.L 0x200024000400010001100010000200008000200020000500034000c0011400020007c00020001000050008800030001800020001400020003000c4))) (PTree13.N (PTree13.N (PTree13.L 0x20000800c40000c00100000800040000800020000c000400008006500008000800010000300018006d000e40002001f000020001000050001c0004) (PTree13.L 0xc00024000300100000200010000b00008003a00048000200008004a0001c00be000080004000180002000280017000080006000080002000380002) (PTree13.L 0x20006000320000800020004400020003c00070000800020000c000700028000500010000200008001900018000200010000b0001400080005c0005)) (PTree13.N (PTree13.L 0x100000800080001000070006000020001000020001800b20000800080001000070000800020003800020040c000200008000200008000f0011c0040) (PTree13.L 0x40003000510000800020000801ae0002c000700008001100058000f00008000f000140013000b000080000800040000800140014c0002000080002) (PTree13.L 0x20000800040002800020003000080000801530001c0004001d4006700018000200010000f0000800020001400020000c0027000100002000380002)) (PTree13.N (PTree13.L 0x20000800640004400040014800020001800020005800050000c000200008000200008003e000080004005740002000140004000100008000080007) (PTree13.L 0x40003c000700008000700070000400010001f000f8000200008000200008000b00020000a000340002001040002000300002000080002000080003) (PTree13.L 0x200008001000008001f0001c000900008000700018000200008000b0004800020001c00020000800040008c00040004000020000c0002000200032))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x2000240002000f000020005400080002000020002c00020000c00020001c00020000c0002000280002000080007000080004000080002001c40002) (PTree13.L 0x20000800020000800020003000080024000100005c008b0000800030002c0002000080002000080002000080053001380002000080002000200002) (PTree13.L 0x20000800030002400020007800030000800020001400020001c00020010c000200008000a000080016000340002000080002004080007000200007)) (PTree13.N (PTree13.L 0x2002000007001bc00020002800020002400020000800020000800020004800020032400020000800070000800030000800020000c001a000200016) (PTree13.L 0x20001c0037000c400020000800020031800020000800020000800110000800020005400020000801ab0001800120009c001000490005300008008a) (PTree13.L 0x200008000200008000200014000e000080002001a80002000a0000200008022e0000800050000800020022c00020002c000c0000c000200058000f)) (PTree13.N (PTree13.L 0x20000800050006800080000800040038801830002800070001c00050000800100003c0002000080002000240002000080002000080002000080002) (PTree13.L 0x20001c000d0000800020006000020001c0002000080002000080002000080002001ec00020002c0018000100002000640030000080002000080002) (PTree13.L 0x20000800700002801dd00050006e0007400020001c000a000080014000480002000080002000e400030002800020000800020000800020003c0002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800020000800020004400020000800360000c01c60000c00cb00098004a0000801bb000080009000080009000080003000080007) (PTree13.L 0x20005000030008400070000c00020000c00020000800040008800020001c000200008000200024000a000300002000080002000240083003ac0002) (PTree13.L 0x2000080002009a400020006800090000c00280002000020001c00020000800020000800020002c00020008c0002000080008000b000020003c0002)) (PTree13.N (PTree13.L 0x20000800020000c000200148000200008000200010000e0000800180002c00030000c001f001f40010000080007000080002000080008000080002) (PTree13.L 0x280005400e800008000a00008000200008003600008000200008000800008000e0002400020000800020002c00020000c0004000080002000580002) (PTree13.L 0x20001c00070000800020000800190000800270000800020000800df000a0000200008002200008003b00008000200008000f004780009000080002)) (PTree13.N (PTree13.L 0x200008000200024004000008000300054000900008002500008000500008048a00598000200008000700028001d000080003000080002000080002) (PTree13.L 0x20000800090000800020000800020000801d200008000200008000200008000200008000200008002d000300002000f4079000c44000e000900002) (PTree13.L 0x2000080002000080002000140009000080002000080002000a400800006400020000c0003000380007002ec00020000800020002400020001c0002))) (PTree13.N (PTree13.N (PTree13.L 0x20000800020000800030001c000200024000200008001800008000700008000200010000200008002b0000800a20000800080001c0008000200011) (PTree13.L 0x70000800020000800020000800020000c000700008002a0002800030001c00080055000080000800020007800fb000200002000080027000080004) (PTree13.L 0x20001c00020000c000200008000a001940008000080002000300002000240020000080002000080007000080002000a40002000080002000080002)) (PTree13.N (PTree13.L 0x200194005f0000800020000800020001c0069000080002000080002008d80063000780002000080008000080002000600002000080002004c40002) (PTree13.L 0x20000800020000800020000800130000800020000800090138000040006000020000c0005000580023000080002000980002007440002000580002) (PTree13.L 0x20001c000200058001200008000200010009100024000200020000200008000c00050000f000080002000080002000080002000080002001980003)) (PTree13.N (PTree13.L 0x160000800020002800020000800020000800020000800020081000030007000040000800080001c001100090000a000080004000f40099000080002) (PTree13.L 0x20000800020000800020000c00020000c00020001c000200030000b0000800020006c000700040000200494000200008000f000700002000080002) (PTree13.L 0x20002800020007800120000c000200008000900024000900008000200078000200050000200008000200008000800008000700130000500034000b)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x20001c000200028000200060000200018000300018000200528000a0000c000600008000200008000400070000200008001100008003e000200007) (PTree13.L 0x300008001400028000300014000b0000800070008403c6001b000020001800020001800090002000410023000030000c00040001c0002000200002) (PTree13.L 0x70000800020003c00020011800030000800120000800200001c0002000080008002440019000080002000080002000080008000080002000080002)) (PTree13.N (PTree13.L 0x200008099f0002000030001800020000c00020002c00110000800020000800050000c00130003c00110001c0002000340006000080021000080002) (PTree13.L 0x200008000300024000400008000700054000b000200034000080002000080019001780002000d0000200010000600008000d0000c0002000080032) (PTree13.L 0x2000080170000080003000100002005800002000080775000080015009a800100000800020049000080000800030000800160000c0014000080002)) (PTree13.N (PTree13.L 0x19000080005000dc0003001240003000fc000700008000200020001000090000700020001400008000200044000400008000f000080002000580028) (PTree13.L 0x20000800020001c000700008000200008000200008000b000ec000c0000800080000c01a900014001e00338003e0000800030001c000a00090001e) (PTree13.L 0x20000800050005000060000800030000c0009000180003000540002000080002000100002000080005000940003000080007000680014002a40027))) (PTree13.N (PTree13.N (PTree13.L 0x2200ba400060003400200000800020002c000e0003c0002000080002000080002000440002000080002000080010000340006000a80002000100002) (PTree13.L 0x1b0000800020000c00440018c00020000800060000800c20002800020000800020000800020000800030000c0006000540003000080011001040003) (PTree13.L 0x300058000600104006000008003400628017300018000200020000400014002300020000200008002200008000200c700002000680002000080003)) (PTree13.N (PTree13.L 0x600008000600008001e0024c00020001000020000800070000800070000c006c00038009a0000c00030006800060001c0004000080013000080007) (PTree13.L 0x60003800060001c000d0001400330000800060001000020000c000b00008008a0006800090001c00020000c00020000800020000800020001c0003) (PTree13.L 0x20001400280001c0002000e4000200008001a0002800090001000160006800020002800ce0000800030000800020000800c7000080004000080002)) (PTree13.N (PTree13.L 0x700008000200008000600008001000090001f00010001f0000800090000800020001000020000800060017800740004c0003000c00002000080006) (PTree13.L 0x6000140004000080002002300005003180002000080002000a00011007ac00a10002c00020002c0015000940002000080002000ec000400018012f) (PTree13.L 0x20000800020000c001000008000200008000f000340002000080006000980002000840003000200003000640026000080002000cc0002001000009))) (PTree13.N (PTree13.N (PTree13.L 0x600020001e0000c002b0003400020005c0002000140002000080101000180006000080007000380002005b0000900008000c000080010000080002) (PTree13.L 0x30003000040000800020002000020016400080001c000200064008a00008000200110000200008000200010000200174000b000080026000140025) (PTree13.L 0x200008000200ca400c50003800060000800020000800070000c00050000800020000800b40007c000700018000600008003d00020006f000080004)) (PTree13.N (PTree13.L 0x2000080005000080003006e8000200008007b00048003c00008001e0001800020000800800000800020000800060001800030000800c7000d40003) (PTree13.L 0x200018000d0004c00f10000800020000800020008800090009800020000800080000c00040001800020000c0002000140002000740013000180009) (PTree13.L 0x2e0004000b40002000020000800030009800040000800020000c00060002c006100008000200088000400028000200008000200008000f0009c0002)) (PTree13.N (PTree13.L 0x300018000b000a0000700018000200030000e00008001800088000300008000d000340011000080024000080002000080002000080002000080002) (PTree13.L 0x2000080002000080002000e400720003000020000c0003000b800c200008000200010000300008001a000e800030000c00a500008000200008001c) (PTree13.L 0x20000800020006800090000800020000800110000c000d000580005000180002000340004000080007000080002000080002001480006000a4000d)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 0x1c0001c00030002000030000800020002000020000800020000800040000800020009800020007c000200008000600008003b000380002000080002) (PTree13.L 0x80005c0002000a0000200058000200034001a00008002d00030000600008000a0009c00020000800020000800020000c00090000800bd000080003) (PTree13.L 0x200028000200008028700008000200008000200018000200020004e0000c0002013d800030000800030001c0003000240002000800003000180020)) (PTree13.N (PTree13.L 0x20000800d700020021a000580002000100002000b0000200008000200008000200008000200040000200208000200008002700014003a0001c0002) (PTree13.L 0x1000018000600008000f00060006b000d00007000dc000a0000c00100000800020007c00020000800080000800020000c0003000100002000080007) (PTree13.L 0x1c000180002000dc00020002c000300008000b00014008200008000200140000e0001800020005c0002000080090000e400e5000280003000ac0002)) (PTree13.N (PTree13.L 0x200008000300008000d0000c00020008800130004000020019400020000800020002000100000800020020c00020015c00020001c0002000080002) (PTree13.L 0x20004400780000800020001800080000800250000c000200008000a00010001000008018a0000801ff00014000600018001800008001f000180002) (PTree13.L 0x700008001700008004800014000200008006a0001400020000800040000800020002000130006400020002000030006c000200018001d0000c0002))) (PTree13.N (PTree13.N (PTree13.L 0x20003400020002c01570027800020000c006e0007800020001800020000800030002c00020000800120000800030000800020000800140001c0002) (PTree13.L 0xc0003800020000800490000804580000802d60000c00020000800d600008000200008000900008000200034000f008000002000300002000080002) (PTree13.L 0x20000800020000800020000800020000800020000800020002000020007400090000800020012000290001c0002000dc0034000080008000300002)) (PTree13.N (PTree13.L 0xec000180019000080005000e00006004b400020002c0003000080002000fc0002000080010000080002000080002002ec0002001fc007c000080007) (PTree13.L 0x7000080034000080002000b8000b0000800020000800020000800020000c000a000080003000a40003000380004001d40006000080004000e00002) (PTree13.L 0x200008000200008000200008002b000080008000080003000080011003780002000100002000080007000180009000200002000900002000240002)) (PTree13.N (PTree13.L 0x20000800020062800070002c000700014000c0000800310017000020000800020000c0002000080015000080002000f400020001800080005c0002) (PTree13.L 0x200038000b000080018000080002000080002000080002000080002000240002000080009001780008000080002000280002000a0001d000080002) (PTree13.L 0x200008003100008004600008000b00040000800008005d00008000200008000200008000a000080008000080002000600002000280004000080002))) (PTree13.N (PTree13.N (PTree13.L 0x200008000200008000b0000800060000800190064400020000800870002c00080001c00020000801540003c000d000080002000080002000580007) (PTree13.L 0x20004c001600008000700380000b00008000200020000500008001900008000200008000f000200002000740002000080002000080002000080002) (PTree13.L 0x20026c000200008000700080001600070001d0003c00020007c0002000080002000080002000500002000a40002000240053000080002000c00002)) (PTree13.N (PTree13.L 0x800130000700008002100008000700008000a000480002000080003000440004000080008000a800020023401650001800020008c000a000080002) (PTree13.L 0x200040000a0000800020000800c10003800050032000030000c00080001800020001400020000800040000800020001c0004001b00002000080007) (PTree13.L 0x20001c000200008000c0000c00060000c000200044000200054000f0000c002e0000800200006c000200010000d000080002000100007000240003)) (PTree13.N (PTree13.L 0x200008002d000080003000080002000200002001ec0011000080002000180007000180007000ec00030000800140004800030000c0003000080005) (PTree13.L 0x3002e800070000800030002000020000c00700001800020000800090001c00020006800020002c00020001000020000800020000800090001c0002) (PTree13.L 0x200074003b00044000c0000c00150000800020001800020000800020008800020000800060000800040000c0002000080002000180002000100008))))))
private theorem primal3_ok_16 :
    ∀ α : ℝ, (47 : ℝ) / 50 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 8 α := by
  simpa using (checkPrimal3Tree_sound
    (k := 8) (dv := 5) (dj := 4)
    (p₁ := 47) (q₁ := 50) (p₂ := 1) (q₂ := 1)
    (D := 100000) (A₁ := 146396) (B₁ := 52125) (A₂ := 150000) (B₂ := 50000)
    (jTree := jPrimal3Tree_16) (vTree := vPrimal3Tree_16)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))


/-- **Certified Level `k = 6` (`mod 729`) Primal Ceiling (`α < 77 / 100 = 0.77`):**
tight against `α*(6) ≈ 0.7608`, ruling out EVERY real exponent `α ≥ 77 / 100`. -/
theorem krasikov_lp_ceiling_k6 :
    ∀ α : ℝ, (77 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 6 α := by
  intro α hlo
  by_cases hge1 : 1 ≤ α
  · exact krasikov_lp_all_k_strictly_below_one_real (by decide) hge1
  · have hle1 : α ≤ 1 := le_of_not_ge hge1
    by_cases h0 : α ≤ (39 : ℝ) / 50
    · exact primal3_ok_0 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (4 : ℝ) / 5
      · exact primal3_ok_1 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (17 : ℝ) / 20
        · exact primal3_ok_2 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (23 : ℝ) / 25
          · exact primal3_ok_3 α (by linarith) h3
          ·
            exact primal3_ok_4 α (by linarith) (by linarith)

/-- **Certified Level `k = 7` (`mod 2,187`) Primal Ceiling (`α < 79 / 100 = 0.79`):**
tight against `α*(7) ≈ 0.7826`, ruling out EVERY real exponent `α ≥ 79 / 100`. -/
theorem krasikov_lp_ceiling_k7 :
    ∀ α : ℝ, (79 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 7 α := by
  intro α hlo
  by_cases hge1 : 1 ≤ α
  · exact krasikov_lp_all_k_strictly_below_one_real (by decide) hge1
  · have hle1 : α ≤ 1 := le_of_not_ge hge1
    by_cases h0 : α ≤ (159 : ℝ) / 200
    · exact primal3_ok_5 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (161 : ℝ) / 200
      · exact primal3_ok_6 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (83 : ℝ) / 100
        · exact primal3_ok_7 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (22 : ℝ) / 25
          · exact primal3_ok_8 α (by linarith) h3
          ·
            exact primal3_ok_9 α (by linarith) (by linarith)

/-- **Certified Level `k = 8` (`mod 6,561`) Primal Ceiling (`α < 81 / 100 = 0.81`):**
tight against `α*(8) ≈ 0.8032`, ruling out EVERY real exponent `α ≥ 81 / 100`. -/
theorem krasikov_lp_ceiling_k8 :
    ∀ α : ℝ, (81 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 8 α := by
  intro α hlo
  by_cases hge1 : 1 ≤ α
  · exact krasikov_lp_all_k_strictly_below_one_real (by decide) hge1
  · have hle1 : α ≤ 1 := le_of_not_ge hge1
    by_cases h0 : α ≤ (203 : ℝ) / 250
    · exact primal3_ok_10 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (102 : ℝ) / 125
      · exact primal3_ok_11 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (33 : ℝ) / 40
        · exact primal3_ok_12 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (169 : ℝ) / 200
          · exact primal3_ok_13 α (by linarith) h3
          ·
            by_cases h4 : α ≤ (22 : ℝ) / 25
            · exact primal3_ok_14 α (by linarith) h4
            ·
              by_cases h5 : α ≤ (47 : ℝ) / 50
              · exact primal3_ok_15 α (by linarith) h5
              ·
                exact primal3_ok_16 α (by linarith) (by linarith)

/-- **Complete Kernel-Verified `k = 2..8` Two-Sided LP Bracket Table (+ `k = 13` World Record & Universal `< 1` Ceiling):**
certifies BOTH dual lower bounds and primal upper ceilings at every level `k = 2, 3, 4, 5, 6, 7, 8`
within width `0.01`, together with `HasKrasikovDualCert 13 (43/50)` and `∀ k ≥ 2, ∀ α ≥ 1, ¬ HasKrasikovDualCert k α`. -/
theorem krasikov_lp_bracket_table_k2_to_k8 :
    (HasKrasikovDualCert 2 ((43 : ℝ) / 100) ∧ ∀ α : ℝ, (44 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 2 α) ∧
    (HasKrasikovDualCert 3 ((61 : ℝ) / 100) ∧ ∀ α : ℝ, (62 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 3 α) ∧
    (HasKrasikovDualCert 4 ((17 : ℝ) / 25)  ∧ ∀ α : ℝ, (69 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 4 α) ∧
    (HasKrasikovDualCert 5 ((73 : ℝ) / 100) ∧ ∀ α : ℝ, (74 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 5 α) ∧
    (HasKrasikovDualCert 6 ((19 : ℝ) / 25)  ∧ ∀ α : ℝ, (77 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 6 α) ∧
    (HasKrasikovDualCert 7 ((39 : ℝ) / 50)  ∧ ∀ α : ℝ, (79 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 7 α) ∧
    (HasKrasikovDualCert 8 ((4 : ℝ) / 5)    ∧ ∀ α : ℝ, (81 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 8 α) ∧
    HasKrasikovDualCert 13 ((43 : ℝ) / 50) ∧
    (∀ k ≥ 2, ∀ α : ℝ, 1 ≤ α → ¬ HasKrasikovDualCert k α) := by
  have hc2 : ∀ α : ℝ, (44 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 2 α := fun α hlo =>
    if h : α ≤ 2 then krasikov_lp_ceiling_k2.1 α hlo h
    else krasikov_lp_all_k_strictly_below_one_real (by decide) (by linarith)
  have hc3 : ∀ α : ℝ, (62 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 3 α := fun α hlo =>
    if h : α ≤ 2 then krasikov_lp_ceiling_k3.1 α hlo h
    else krasikov_lp_all_k_strictly_below_one_real (by decide) (by linarith)
  have hc4 : ∀ α : ℝ, (69 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 4 α := fun α hlo =>
    if h : α ≤ 2 then krasikov_lp_ceiling_k4.1 α hlo h
    else krasikov_lp_all_k_strictly_below_one_real (by decide) (by linarith)
  have hc5 : ∀ α : ℝ, (74 : ℝ) / 100 ≤ α → ¬ HasKrasikovDualCert 5 α := fun α hlo =>
    if h : α ≤ 2 then krasikov_lp_ceiling_k5.1 α hlo h
    else krasikov_lp_all_k_strictly_below_one_real (by decide) (by linarith)
  exact ⟨⟨hasDual3_k2, hc2⟩, ⟨hasDual3_k3, hc3⟩, ⟨hasDual3_k4, hc4⟩, ⟨hasDual3_k5, hc5⟩,
    ⟨hasDual3_k6, krasikov_lp_ceiling_k6⟩, ⟨hasDual3_k7, krasikov_lp_ceiling_k7⟩,
    ⟨hasDual3_k8, krasikov_lp_ceiling_k8⟩, krasikov_lagarias_has_dual_cert_13_86,
    fun _ hk _ h1 => krasikov_lp_all_k_strictly_below_one_real hk h1⟩

end StructuralLiftingAndBrackets


/-! ## Section 3: Pillar 3A — `3n - 1` Mirror Barrier at `α = 43 / 50 = 0.86` (Zero Extra Shards) -/

section ThreeNMinusOneMirrorBarrier

open scoped Classical

/-- One step of the `3n - 1` map (`n / 2` if even, `3n - 1` if odd). -/
def stepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k`-fold iteration of `stepMinus`. -/
def iterMinus : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterMinus k (stepMinus n)

/-- `n` enters the finite cycle containing `t` under `stepMinus`. -/
def ReachesMinusTarget (t n : ℕ) : Prop :=
  ∃ k : ℕ, iterMinus k n = t

/-- Count of `n ∈ [1, N]` entering the `3n - 1` basin of `t`. -/
noncomputable def reachMinusTargetCount (t N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ReachesMinusTarget t n)).card

/-- Count of `n ∈ [1, N]` entering the union of the three known finite `3n - 1` basins `{1, 5, 17}`. -/
noncomputable def reachMinusFiniteBasinsCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n =>
    ReachesMinusTarget 1 n ∨ ReachesMinusTarget 5 n ∨ ReachesMinusTarget 17 n)).card

/-- Odd elements of `[1, N]` with `n % M = r` entering `basin{t}` under `3n - 1`. -/
noncomputable def oddReachMinus (t M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesMinusTarget t n)).card

/-- Even elements of `[1, N]` with `n % M = r` entering `basin{t}` under `3n - 1`. -/
noncomputable def evenReachMinus (t M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesMinusTarget t n)).card

/-- All elements of `[1, N]` with `n % M = r` entering `basin{t}` under `3n - 1`. -/
noncomputable def allReachMinus (t M r N : ℕ) : ℕ :=
  oddReachMinus t M r N + evenReachMinus t M r N

/-- Sum of `allReachMinus t (3^k) a N` over all classes `a ∈ nonMult3Set k`. -/
noncomputable def nonMult3ReachMinusCount (t k N : ℕ) : ℕ :=
  ∑ a ∈ nonMult3Set k, allReachMinus t (3 ^ k) a N

private theorem iterMinus_add (a b n : ℕ) : iterMinus (a + b) n = iterMinus b (iterMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterMinus]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih (stepMinus n)

private theorem reachesMinus_step_iff (t n : ℕ) (hnt : n ≠ t) :
    ReachesMinusTarget t n ↔ ReachesMinusTarget t (stepMinus n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim (hnt hk)
    | succ k' => exact ⟨k', hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

private theorem reachesMinus_of_cycle_mem {S : Finset ℕ}
    (hclosed : ∀ x ∈ S, stepMinus x ∈ S)
    {n : ℕ} (hnS : n ∈ S) : ∀ k : ℕ, iterMinus k n ∈ S := by
  intro k
  induction k generalizing n with
  | zero => exact hnS
  | succ k ih => exact ih (hclosed n hnS)

private def cyc1 : Finset ℕ := {1, 2}
private def cyc5 : Finset ℕ := {5, 14, 7, 20, 10}
private def cyc17 : Finset ℕ := {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}

private theorem cyc1_closed : ∀ x ∈ cyc1, stepMinus x ∈ cyc1 := by decide
private theorem cyc5_closed : ∀ x ∈ cyc5, stepMinus x ∈ cyc5 := by decide
private theorem cyc17_closed : ∀ x ∈ cyc17, stepMinus x ∈ cyc17 := by decide

private theorem cyc_disjoint_5_1 : 1 ∉ cyc5 := by decide
private theorem cyc_disjoint_17_1 : 1 ∉ cyc17 := by decide
private theorem cyc_disjoint_5_17 : 17 ∉ cyc5 := by decide
private theorem cyc_disjoint_17_5 : 5 ∉ cyc17 := by decide
private theorem cyc_disjoint_1_5 : 5 ∉ cyc1 := by decide
private theorem cyc_disjoint_1_17 : 17 ∉ cyc1 := by decide

private theorem reachesMinus_disjoint_cycles {t₁ t₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (ht₁ : t₁ ∈ S₁) (hcl₁ : ∀ x ∈ S₁, stepMinus x ∈ S₁) (ht₂_not : t₂ ∉ S₁)
    (ht₂ : t₂ ∈ S₂) (hcl₂ : ∀ x ∈ S₂, stepMinus x ∈ S₂) (ht₁_not : t₁ ∉ S₂)
    {n : ℕ} (h1 : ReachesMinusTarget t₁ n) : ¬ ReachesMinusTarget t₂ n := by
  rintro ⟨k₂, hk₂⟩
  rcases h1 with ⟨k₁, hk₁⟩
  by_cases hle : k₁ ≤ k₂
  · have hsub : iterMinus (k₂ - k₁) t₁ = t₂ := by
      rw [← hk₁, ← iterMinus_add, show k₁ + (k₂ - k₁) = k₂ by omega]; exact hk₂
    have hmem := reachesMinus_of_cycle_mem hcl₁ ht₁ (k₂ - k₁)
    rw [hsub] at hmem; exact ht₂_not hmem
  · have hsub : iterMinus (k₁ - k₂) t₂ = t₁ := by
      rw [← hk₂, ← iterMinus_add, show k₂ + (k₁ - k₂) = k₁ by omega]; exact hk₁
    have hmem := reachesMinus_of_cycle_mem hcl₂ ht₂ (k₁ - k₂)
    rw [hsub] at hmem; exact ht₁_not hmem

private theorem reachesMinus_5_not_1 {n : ℕ} (h : ReachesMinusTarget 5 n) : ¬ ReachesMinusTarget 1 n :=
  reachesMinus_disjoint_cycles (by decide) cyc5_closed cyc_disjoint_5_1 (by decide) cyc1_closed cyc_disjoint_1_5 h

private theorem reachesMinus_17_not_1 {n : ℕ} (h : ReachesMinusTarget 17 n) : ¬ ReachesMinusTarget 1 n :=
  reachesMinus_disjoint_cycles (by decide) cyc17_closed cyc_disjoint_17_1 (by decide) cyc1_closed cyc_disjoint_1_17 h

private theorem reachesMinus_5_not_17 {n : ℕ} (h : ReachesMinusTarget 5 n) : ¬ ReachesMinusTarget 17 n :=
  reachesMinus_disjoint_cycles (by decide) cyc5_closed cyc_disjoint_5_17 (by decide) cyc17_closed cyc_disjoint_17_5 h

private theorem reachesMinus_17_not_5 {n : ℕ} (h : ReachesMinusTarget 17 n) : ¬ ReachesMinusTarget 5 n :=
  reachesMinus_disjoint_cycles (by decide) cyc17_closed cyc_disjoint_17_5 (by decide) cyc5_closed cyc_disjoint_5_17 h

private theorem reachesMinus_1_not_5 {n : ℕ} (h : ReachesMinusTarget 1 n) : ¬ ReachesMinusTarget 5 n :=
  reachesMinus_disjoint_cycles (by decide) cyc1_closed cyc_disjoint_1_5 (by decide) cyc5_closed cyc_disjoint_5_1 h

private theorem reachesMinus_1_not_17 {n : ℕ} (h : ReachesMinusTarget 1 n) : ¬ ReachesMinusTarget 17 n :=
  reachesMinus_disjoint_cycles (by decide) cyc1_closed cyc_disjoint_1_17 (by decide) cyc17_closed cyc_disjoint_17_1 h

private theorem reachesMinus_step_invariant {t : ℕ}
    (hcyc : ∃ p > 0, iterMinus p t = t) (n : ℕ) :
    ReachesMinusTarget t n ↔ ReachesMinusTarget t (stepMinus n) := by
  by_cases hnt : n = t
  · subst hnt
    constructor
    · intro _
      rcases hcyc with ⟨p, hp, hpt⟩
      cases p with
      | zero => omega
      | succ p' => exact ⟨p', hpt⟩
    · intro _; exact ⟨0, rfl⟩
  · exact reachesMinus_step_iff t n hnt

private theorem reachesMinus_even_iff {t : ℕ} (ht : t = 5 ∨ t = 17) (n : ℕ) :
    ReachesMinusTarget t (2 * n) ↔ ReachesMinusTarget t n := by
  have hstep : stepMinus (2 * n) = n := by unfold stepMinus; simp
  rcases ht with rfl | rfl
  · rw [reachesMinus_step_invariant ⟨5, by decide, by decide⟩ (2 * n), hstep]
  · rw [reachesMinus_step_invariant ⟨18, by decide, by decide⟩ (2 * n), hstep]

private theorem reachesMinus_odd_iff {t : ℕ} (ht : t = 5 ∨ t = 17) {n : ℕ} (hodd : n % 2 = 1) :
    ReachesMinusTarget t (3 * n - 1) ↔ ReachesMinusTarget t n := by
  have hstep : stepMinus n = 3 * n - 1 := by unfold stepMinus; simp [hodd]
  rcases ht with rfl | rfl
  · rw [reachesMinus_step_invariant ⟨5, by decide, by decide⟩ n, hstep]
  · rw [reachesMinus_step_invariant ⟨18, by decide, by decide⟩ n, hstep]

private theorem allReachMinus_eq_card (t M r N : ℕ) :
    allReachMinus t M r N =
      ((Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesMinusTarget t n)).card := by
  classical
  unfold allReachMinus oddReachMinus evenReachMinus
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesMinusTarget t n)
  set S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesMinusTarget t n)
  set S := (Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesMinusTarget t n)
  have hd : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]; intro n h1 h0
    simp only [S1, S0, Finset.mem_filter] at h1 h0; omega
  have hu : S1 ∪ S0 = S := by
    ext n; simp only [S1, S0, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, _, hm, hR⟩ | ⟨hI, _, hm, hR⟩) <;> exact ⟨hI, hm, hR⟩
    · rintro ⟨hI, hm, hR⟩
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact Or.inr ⟨hI, h0, hm, hR⟩
      · exact Or.inl ⟨hI, h1, hm, hR⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem allReachMinus_zero (t M r : ℕ) : allReachMinus t M r 0 = 0 := by
  classical
  rw [allReachMinus_eq_card]; simp

private theorem allReachMinus_succ_sub (t M r u : ℕ) (hu : 1 ≤ u) :
    (allReachMinus t M r u : ℝ) - (allReachMinus t M r (u - 1) : ℝ) =
      if u % M = r ∧ ReachesMinusTarget t u then 1 else 0 := by
  classical
  rw [allReachMinus_eq_card, allReachMinus_eq_card]
  have hIcc : Finset.Icc 1 u = insert u (Finset.Icc 1 (u - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : u ∉ Finset.Icc 1 (u - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · have hnm : u ∉ (Finset.Icc 1 (u - 1)).filter (fun n => n % M = r ∧ ReachesMinusTarget t n) :=
      fun hm => hnotmem (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnm]; push_cast; ring
  · ring

private theorem allReachMinus_diff_nonneg (t M r u : ℕ) :
    0 ≤ (allReachMinus t M r u : ℝ) - (allReachMinus t M r (u - 1) : ℝ) := by
  cases u with
  | zero => simp [allReachMinus_zero]
  | succ u' =>
    rw [allReachMinus_succ_sub t M r (u' + 1) (Nat.succ_pos _)]
    split_ifs <;> norm_num

private theorem krasikov_minus_even_doubling_eq {t : ℕ} (ht : t = 5 ∨ t = 17) (k a N : ℕ) (ha : a < 3 ^ k) :
    evenReachMinus t (3 ^ k) ((2 * a) % 3 ^ k) N = allReachMinus t (3 ^ k) a (N / 2) := by
  classical
  rw [allReachMinus_eq_card]
  unfold evenReachMinus
  refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hm3, hR⟩
    have hm_eq : 2 * (m / 2) = m := by omega
    have hmod : (m / 2) % 3 ^ k = a := by
      have h1 : (2 * (m / 2)) % 3 ^ k = (2 * a) % 3 ^ k := by rw [hm_eq]; exact hm3
      have h2 := congrArg (fun z => (inv2Step k * z) % 3 ^ k) h1
      rw [inv2Step_mul_two_mod'', inv2Step_mul_two_mod'', Nat.mod_eq_of_lt ha] at h2
      exact h2
    refine ⟨⟨by omega, by omega⟩, hmod, ?_⟩
    rw [← hm_eq] at hR
    exact (reachesMinus_even_iff ht (m / 2)).mp hR
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂; omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnm, hR⟩
    refine ⟨2 * n, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_, (reachesMinus_even_iff ht n).mpr hR⟩
    have hme : n ≡ a [MOD 3 ^ k] := by rw [Nat.ModEq, hnm, Nat.mod_eq_of_lt ha]
    exact Nat.ModEq.mul_left 2 hme

private theorem krasikov_minus_odd_triple_sum_eq {t : ℕ} (ht : t = 5 ∨ t = 17)
    (k r N : ℕ) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr : r < 3 ^ (k - 1)) :
    evenReachMinus t (3 ^ k) (3 * r - 1) (3 * N - 1) =
      oddReachMinus t (3 ^ k) r N +
      oddReachMinus t (3 ^ k) (r + 3 ^ (k - 1)) N +
      oddReachMinus t (3 ^ k) (r + 2 * 3 ^ (k - 1)) N := by
  classical
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  unfold evenReachMinus oddReachMinus
  set S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 ^ k = r ∧ ReachesMinusTarget t n)
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 ^ k = r + 3 ^ (k - 1) ∧ ReachesMinusTarget t n)
  set S2 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 ^ k = r + 2 * 3 ^ (k - 1) ∧ ReachesMinusTarget t n)
  set St := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 3 ^ (k - 1) = r ∧ ReachesMinusTarget t n)
  have hM1_pos : 0 < 3 ^ (k - 1) := by positivity
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro n h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro n h01 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hu : S0 ∪ S1 ∪ S2 = St := by
    ext n; simp only [S0, S1, S2, St, Finset.mem_union, Finset.mem_filter]
    have hmod_rel : (n % 3 ^ k) % 3 ^ (k - 1) = n % 3 ^ (k - 1) := by
      rw [hpow, mul_comm 3 (3 ^ (k - 1))]; exact Nat.mod_mul_right_mod n (3 ^ (k - 1)) 3
    constructor
    · rintro ((⟨hI, ho, hm, hR⟩ | ⟨hI, ho, hm, hR⟩) | ⟨hI, ho, hm, hR⟩)
      · refine ⟨hI, ho, ?_, hR⟩; rw [← hmod_rel, hm, Nat.mod_eq_of_lt hr]
      · refine ⟨hI, ho, ?_, hR⟩; rw [← hmod_rel, hm, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      · refine ⟨hI, ho, ?_, hR⟩
        rw [← hmod_rel, hm, mul_comm 2 (3 ^ (k - 1)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rintro ⟨hI, ho, hm, hR⟩
      have hd := Nat.div_add_mod (n % 3 ^ k) (3 ^ (k - 1))
      rw [hmod_rel, hm] at hd
      have hq_lt : (n % 3 ^ k) / 3 ^ (k - 1) < 3 := by
        have hlt : n % 3 ^ k < 3 ^ (k - 1) * 3 := by rw [mul_comm, ← hpow]; exact Nat.mod_lt _ (by positivity)
        exact Nat.div_lt_of_lt_mul hlt
      have hq_cases : (n % 3 ^ k) / 3 ^ (k - 1) = 0 ∨ (n % 3 ^ k) / 3 ^ (k - 1) = 1 ∨ (n % 3 ^ k) / 3 ^ (k - 1) = 2 := by
        generalize (n % 3 ^ k) / 3 ^ (k - 1) = q at hq_lt ⊢; omega
      rcases hq_cases with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hI, ho, by nlinarith, hR⟩)
      · exact Or.inl (Or.inr ⟨hI, ho, by nlinarith, hR⟩)
      · exact Or.inr ⟨hI, ho, by nlinarith, hR⟩
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hu]
  refine Finset.card_bij (fun m _ => (m + 1) / 3) ?_ ?_ ?_
  · intro m hm
    simp only [St, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hm3, hR⟩
    have hm_mod3 : m % 3 = 2 := by
      have h1 : (m % 3 ^ k) % 3 = m % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod m 3 (3 ^ (k - 1))
      rw [← h1, hm3]; omega
    have hm_eq : 3 * ((m + 1) / 3) - 1 = m := by omega
    have hodd : ((m + 1) / 3) % 2 = 1 := by omega
    have hmod : ((m + 1) / 3) % 3 ^ (k - 1) = r := by
      have h1 : 3 * ((m + 1) / 3) % (3 * 3 ^ (k - 1)) = 3 * (((m + 1) / 3) % 3 ^ (k - 1)) :=
        Nat.mul_mod_mul_left 3 ((m + 1) / 3) (3 ^ (k - 1))
      have h2 : (m + 1) % 3 ^ k = 3 * r := by
        have h3r_lt : 3 * r < 3 ^ k := by rw [hpow]; omega
        have hme : m + 1 ≡ m % 3 ^ k + 1 [MOD 3 ^ k] := Nat.ModEq.add_right 1 (Nat.mod_modEq m (3 ^ k)).symm
        change (m + 1) % 3 ^ k = 3 * r
        rw [show (m + 1) % 3 ^ k = (m % 3 ^ k + 1) % 3 ^ k from hme, hm3,
          show 3 * r - 1 + 1 = 3 * r by omega, Nat.mod_eq_of_lt h3r_lt]
      rw [← hpow, show 3 * ((m + 1) / 3) = m + 1 by omega] at h1
      rw [h2] at h1; omega
    refine ⟨⟨by omega, by omega⟩, hodd, hmod, ?_⟩
    rw [← hm_eq] at hR
    exact (reachesMinus_odd_iff ht hodd).mp hR
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂
    have h1 : m₁ % 3 = 2 := by
      have := Nat.mod_mul_right_mod m₁ 3 (3 ^ (k - 1))
      rw [← hpow, hm₁.2.2.1] at this; omega
    have h2 : m₂ % 3 = 2 := by
      have := Nat.mod_mul_right_mod m₂ 3 (3 ^ (k - 1))
      rw [← hpow, hm₂.2.2.1] at this; omega
    omega
  · intro n hn
    simp only [St, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, ho, hmod, hR⟩
    refine ⟨3 * n - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hm3 : (3 * n - 1) % 3 ^ k = 3 * r - 1 := by
      have hd := Nat.div_add_mod n (3 ^ (k - 1))
      rw [hmod] at hd
      have hrew : 3 * n - 1 = 3 ^ k * (n / 3 ^ (k - 1)) + (3 * r - 1) := by
        have h3n : 3 * n = 3 ^ k * (n / 3 ^ (k - 1)) + 3 * r := by rw [hpow]; linarith
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
    exact ⟨⟨by omega, by omega⟩, by omega, hm3, (reachesMinus_odd_iff ht ho).mpr hR⟩

/-- Reflected `3n - 1` `k = 13` active minimum `dualMMinus k Q a`. -/
def dualMMinus (k : ℕ) (Q : ℕ → ℕ) (a : ℕ) : ℕ :=
  let ta := (2 * a) % 3 ^ k
  if ta % 3 = 2 ∧ ((ta + 1) / 3) % 3 ≠ 0 then
    dualMin k Q ((ta + 1) / 3)
  else 0

/-- Reflected `k = 13` dual weights `QMinus13 a = getQ13 (3^13 - a)` (reusing `Krasikov13Core` with zero extra shards!). -/
def QMinus13 (a : ℕ) : ℕ :=
  if a % 3 = 0 then 0 else getQ13 (3 ^ 13 - a % 3 ^ 13)

private theorem reflect_nonMult3 (k a : ℕ) (ha : a ∈ nonMult3Set k) :
    3 ^ k - a ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
  have h1 : 1 ≤ a := by omega
  have h3 : 3 ∣ 3 ^ k := by
    cases k with
    | zero => omega
    | succ k' => exact dvd_pow_self 3 (Nat.succ_ne_zero k')
  rcases h3 with ⟨q, hq⟩
  exact ⟨by omega, by omega⟩

private theorem QMinus13_eq_getQ13 {a : ℕ} (ha : a ∈ nonMult3Set 13) :
    QMinus13 a = getQ13 (3 ^ 13 - a) := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
  unfold QMinus13
  simp only [ha.2, ↓reduceIte, Nat.mod_eq_of_lt ha.1]

private theorem reflect_double_mod (k a : ℕ) (ha : a ∈ nonMult3Set k) :
    (2 * (3 ^ k - a)) % 3 ^ k = 3 ^ k - (2 * a) % 3 ^ k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
  have h2a_ne0 : (2 * a) % 3 ^ k ≠ 0 := by
    intro h0
    have hdvd : 3 ^ k ∣ 2 * a := Nat.dvd_of_mod_eq_zero h0
    have h3 : 3 ∣ 3 ^ k := by
      cases k with
      | zero => omega
      | succ k' => exact dvd_pow_self 3 (Nat.succ_ne_zero k')
    have : 3 ∣ 2 * a := dvd_trans h3 hdvd
    omega
  have h2a_lt : (2 * a) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
  have hsum : 2 * (3 ^ k - a) + 2 * a = 2 * 3 ^ k := by omega
  have hmod_sum : (2 * (3 ^ k - a) + (2 * a) % 3 ^ k) % 3 ^ k = 0 := by
    have h1 : 2 * (3 ^ k - a) + (2 * a) % 3 ^ k ≡ 2 * (3 ^ k - a) + 2 * a [MOD 3 ^ k] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    change (2 * (3 ^ k - a) + (2 * a) % 3 ^ k) % 3 ^ k = 0
    rw [show (2 * (3 ^ k - a) + (2 * a) % 3 ^ k) % 3 ^ k = (2 * (3 ^ k - a) + 2 * a) % 3 ^ k from h1, hsum]
    exact Nat.mul_mod_left 2 (3 ^ k)
  have hrem_lt : (2 * (3 ^ k - a)) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
  have hmod2 : ((2 * (3 ^ k - a)) % 3 ^ k + (2 * a) % 3 ^ k) % 3 ^ k = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod_sum
  have hpos : 0 < (2 * (3 ^ k - a)) % 3 ^ k + (2 * a) % 3 ^ k := by omega
  have hlt2 : (2 * (3 ^ k - a)) % 3 ^ k + (2 * a) % 3 ^ k < 2 * 3 ^ k := by omega
  have hdvd := Nat.dvd_of_mod_eq_zero hmod2
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  omega

private theorem dualMMinus13_reflect_gen (f : ℕ → ℕ) {a : ℕ} (ha : a ∈ nonMult3Set 13) :
    dualMMinus 13 (fun x => if x % 3 = 0 then 0 else f (3 ^ 13 - x % 3 ^ 13)) a = dualM 13 f (3 ^ 13 - a) := by
  have h2r := reflect_double_mod 13 a ha
  set M := 3 ^ 13
  set M1 := 3 ^ 12
  have hM : M = 3 * M1 := by decide
  set ta := (2 * a) % M
  have hta_lt : ta < M := Nat.mod_lt _ (by decide)
  have hta_ne0 : ta ≠ 0 := by
    intro h0
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    have : 3 ∣ M := by decide
    have : 3 ∣ 2 * a := dvd_trans this (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hta'_eq : (2 * (M - a)) % M = M - ta := h2r
  unfold dualMMinus dualM
  dsimp only
  rw [hta'_eq]
  have hM3 : M % 3 = 0 := by decide
  have hM1_3 : M1 % 3 = 0 := by decide
  have hmod3_iff : ta % 3 = 2 ↔ (M - ta) % 3 = 1 := by omega
  by_cases h1 : ta % 3 = 2
  · have h1' : (M - ta) % 3 = 1 := hmod3_iff.mp h1
    set r := (ta + 1) / 3
    set r' := (M - ta - 1) / 3
    have hr_add : r + r' = M1 := by dsimp only [r, r']; omega
    have hr_mod3_iff : r % 3 ≠ 0 ↔ r' % 3 ≠ 0 := by omega
    by_cases h2 : r % 3 ≠ 0
    · have h2' : r' % 3 ≠ 0 := hr_mod3_iff.mp h2
      have hr_lt : r < M1 := by dsimp only [r] at *; omega
      have hr'_lt : r' < M1 := by dsimp only [r'] at *; omega
      have he0 : M - r = r' + 2 * M1 := Nat.sub_eq_of_eq_add (by linarith)
      have he1 : M - (r + M1) = r' + M1 := Nat.sub_eq_of_eq_add (by linarith)
      have he2 : M - (r + 2 * M1) = r' := Nat.sub_eq_of_eq_add (by linarith)
      have hlt0 : r < M := by linarith
      have hlt1 : r + M1 < M := by linarith
      have hlt2 : r + 2 * M1 < M := by linarith
      have hne1 : (r + M1) % 3 ≠ 0 := by rw [Nat.add_mod, hM1_3, add_zero, Nat.mod_mod]; exact h2
      have hne2 : (r + 2 * M1) % 3 ≠ 0 := by rw [Nat.add_mod, Nat.mul_mod, hM1_3]; simp [h2]
      split_ifs with hc1 hc2 hc2
      · unfold dualMin
        have hsub : 13 - 1 = 12 := rfl
        rw [hsub]
        dsimp only
        change min (if r % 3 = 0 then 0 else f (M - r % M))
          (min (if (r + M1) % 3 = 0 then 0 else f (M - (r + M1) % M))
               (if (r + 2 * M1) % 3 = 0 then 0 else f (M - (r + 2 * M1) % M))) =
          min (f r') (min (f (r' + M1)) (f (r' + 2 * M1)))
        simp only [h2, hne1, hne2, ↓reduceIte, Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        rw [he0, he1, he2]
        rw [min_comm (f (r' + 2 * M1)), min_comm (f (r' + M1)), min_assoc]
      · exact False.elim (hc2 ⟨h1', h2'⟩)
      · exact False.elim (hc1 ⟨h1, h2⟩)
      · exact False.elim (hc1 ⟨h1, h2⟩)
    · have h2' : ¬ (r' % 3 ≠ 0) := fun hc => h2 (hr_mod3_iff.mpr hc)
      split_ifs with hc1 hc2 hc2
      · exact False.elim (h2 hc1.2)
      · exact False.elim (h2 hc1.2)
      · exact False.elim (h2' hc2.2)
      · rfl
  · have h1' : (M - ta) % 3 ≠ 1 := fun hc => h1 (hmod3_iff.mpr hc)
    split_ifs with hc1 hc2 hc2
    · exact False.elim (h1 hc1.1)
    · exact False.elim (h1 hc1.1)
    · exact False.elim (h1' hc2.1)
    · rfl

private theorem dualMMinus13_eq_dualM13 {a : ℕ} (ha : a ∈ nonMult3Set 13) :
    dualMMinus 13 QMinus13 a = dualM 13 getQ13 (3 ^ 13 - a) :=
  dualMMinus13_reflect_gen getQ13 ha

/-- **Zero-Shard Reflection Soundness for `3n - 1` (`k = 13`, `α = 43 / 50 = 0.86`):**
the reflected weights `QMinus13 a = getQ13 (3^13 - a)` satisfy the EXACT SAME `k = 13`
Krasikov–Lagarias dual inequalities (`A_eff = 1,415,000`, `B = 550,952`, `D = 1,000,000`, `E = 100,008`)
with zero additional shards. -/
theorem krasikov_minus_cert13_reflected_verified :
    (∀ a ∈ nonMult3Set 13, QMinus13 a ≤ 260000) ∧
    (∀ a ∈ nonMult3Set 13,
      1000000 * QMinus13 a + 100008 ≤
        1415000 * dualMMinus 13 QMinus13 a + 550952 * QMinus13 ((2 * a) % 3 ^ 13)) := by
  rcases krasikov_lagarias_cert13_verified with ⟨_, _, _, hQmax, hdual⟩
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [QMinus13_eq_getQ13 ha]; exact hQmax _ (reflect_nonMult3 13 a ha)
  · have ha' := reflect_nonMult3 13 a ha
    have h2a_mem : (2 * a) % 3 ^ 13 ∈ nonMult3Set 13 := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      have hM3 : 3 ^ 13 % 3 = 0 := by decide
      have hm : ((2 * a) % 3 ^ 13) % 3 = (2 * a) % 3 := by
        rw [show (3 ^ 13 : ℕ) = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
      exact ⟨Nat.mod_lt _ (by decide), by omega⟩
    rw [QMinus13_eq_getQ13 ha, QMinus13_eq_getQ13 h2a_mem, dualMMinus13_eq_dualM13 ha,
      ← reflect_double_mod 13 a ha]
    exact hdual _ ha'

private theorem krasikov_minus_dual_weighted_ineq {t : ℕ} (ht : t = 5 ∨ t = 17)
    (k : ℕ) (hk : 2 ≤ k) (Q : ℕ → ℕ) (N : ℕ) :
    (∑ a ∈ nonMult3Set k, dualMMinus k Q a * allReachMinus t (3 ^ k) a ((3 * N - 1) / 2)) +
    (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * allReachMinus t (3 ^ k) a (N / 2)) ≤
    ∑ a ∈ nonMult3Set k, Q a * allReachMinus t (3 ^ k) a N := by
  set M := 3 ^ k
  set M1 := 3 ^ (k - 1)
  have hM : M = 3 * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hM1_pow : M1 = 3 * 3 ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hM_pos : 0 < M := by positivity
  have hM1_pos : 0 < M1 := by positivity
  have hM3 : M % 3 = 0 := by rw [hM]; exact Nat.mul_mod_right 3 M1
  have hM1_3 : M1 % 3 = 0 := by rw [hM1_pow]; exact Nat.mul_mod_right 3 (3 ^ (k - 2))
  have heven :
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % M) * allReachMinus t M a (N / 2) =
        ∑ b ∈ nonMult3Set k, Q b * evenReachMinus t M b N := by
    refine Finset.sum_bij (fun a _ => (2 * a) % M) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      have hm : ((2 * a) % M) % 3 = (2 * a) % 3 := by rw [hM]; exact Nat.mod_mul_right_mod _ _ _
      exact ⟨Nat.mod_lt _ hM_pos, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h := congrArg (fun z => (inv2Step k * z) % M) heq
      rw [inv2Step_mul_two_mod'', inv2Step_mul_two_mod'', Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
      exact h
    · intro b hb
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hb
      set a := (inv2Step k * b) % M
      have h2a : (2 * a) % M = b := by
        dsimp only [a]; rw [two_mul_inv2Step_mod'', Nat.mod_eq_of_lt hb.1]
      have ha_mem : a ∈ nonMult3Set k := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hm : ((2 * a) % M) % 3 = (2 * a) % 3 := by rw [hM]; exact Nat.mod_mul_right_mod _ _ _
        rw [h2a] at hm
        exact ⟨Nat.mod_lt _ hM_pos, by omega⟩
      exact ⟨a, ha_mem, h2a⟩
    · intro a ha
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
      rw [krasikov_minus_even_doubling_eq ht k a N ha.1]
  have hodd :
      ∑ a ∈ nonMult3Set k, dualMMinus k Q a * allReachMinus t M a ((3 * N - 1) / 2) ≤
        ∑ b ∈ nonMult3Set k, Q b * oddReachMinus t M b N := by
    set Sact := (nonMult3Set k).filter (fun a => ((2 * a) % M) % 3 = 2 ∧ (((2 * a) % M + 1) / 3) % 3 ≠ 0)
    have hfilt :
        ∑ a ∈ nonMult3Set k, dualMMinus k Q a * allReachMinus t M a ((3 * N - 1) / 2) =
          ∑ a ∈ Sact, dualMin k Q (((2 * a) % M + 1) / 3) * allReachMinus t M a ((3 * N - 1) / 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold dualMMinus; dsimp only
      split_ifs
      · rfl
      · simp
    rw [hfilt]
    have hbij :
        ∑ a ∈ Sact, dualMin k Q (((2 * a) % M + 1) / 3) * allReachMinus t M a ((3 * N - 1) / 2) =
          ∑ r ∈ nonMult3Set (k - 1), dualMin k Q r *
            (oddReachMinus t M r N + oddReachMinus t M (r + M1) N + oddReachMinus t M (r + 2 * M1) N) := by
      refine Finset.sum_bij (fun a _ => ((2 * a) % M + 1) / 3) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hlt : (2 * a) % M < 3 * M1 := by rw [← hM]; exact Nat.mod_lt _ hM_pos
        have hne : (((2 * a) % M + 1) / 3) % 3 ≠ 0 := ha.2.2
        have hltM1 : ((2 * a) % M + 1) / 3 < M1 := by omega
        exact ⟨hltM1, hne⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hta : (2 * a₁) % M = (2 * a₂) % M := by omega
        have h := congrArg (fun z => (inv2Step k * z) % M) hta
        rw [inv2Step_mul_two_mod'', inv2Step_mul_two_mod'', Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2Step k * (3 * r - 1)) % M
        have h2a : (2 * a) % M = 3 * r - 1 := by
          dsimp only [a]; rw [two_mul_inv2Step_mod'', Nat.mod_eq_of_lt (by omega)]
        have ha_mem : a ∈ Sact := by
          simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hm : ((2 * a) % M) % 3 = (2 * a) % 3 := by rw [hM]; exact Nat.mod_mul_right_mod _ _ _
          rw [h2a] at hm
          exact ⟨⟨Nat.mod_lt _ hM_pos, by omega⟩, by rw [h2a]; omega, by rw [h2a, show (3 * r - 1 + 1) / 3 = r by omega]; exact hr.2⟩
        exact ⟨a, ha_mem, by rw [h2a]; omega⟩
      · intro a ha
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
        set r := ((2 * a) % M + 1) / 3
        have h3r : 3 * r - 1 = (2 * a) % M := by dsimp only [r]; omega
        have hr1 : 1 ≤ r := by dsimp only [r]; omega
        have hrlt : r < M1 := by
          have : (2 * a) % M < 3 * M1 := by rw [← hM]; exact Nat.mod_lt _ hM_pos
          have hne : r % 3 ≠ 0 := ha.2.2
          dsimp only [r] at *; omega
        have h1 := krasikov_minus_even_doubling_eq ht k a (3 * N - 1) ha.1.1
        rw [← h3r] at h1
        have h2 := krasikov_minus_odd_triple_sum_eq ht k r N (by omega) hr1 hrlt
        rw [← h1, h2]
    rw [hbij]
    have hle_sum :
        ∑ r ∈ nonMult3Set (k - 1), dualMin k Q r *
          (oddReachMinus t M r N + oddReachMinus t M (r + M1) N + oddReachMinus t M (r + 2 * M1) N) ≤
        ∑ r ∈ nonMult3Set (k - 1),
          (Q r * oddReachMinus t M r N +
           Q (r + M1) * oddReachMinus t M (r + M1) N +
           Q (r + 2 * M1) * oddReachMinus t M (r + 2 * M1) N) := by
      apply Finset.sum_le_sum; intro r _
      have h0 : dualMin k Q r ≤ Q r := min_le_left _ _
      have h1 : dualMin k Q r ≤ Q (r + M1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : dualMin k Q r ≤ Q (r + 2 * M1) := le_trans (min_le_right _ _) (min_le_right _ _)
      have m0 := Nat.mul_le_mul_right (oddReachMinus t M r N) h0
      have m1 := Nat.mul_le_mul_right (oddReachMinus t M (r + M1) N) h1
      have m2 := Nat.mul_le_mul_right (oddReachMinus t M (r + 2 * M1) N) h2
      rw [mul_add, mul_add]; omega
    refine le_trans hle_sum (le_of_eq ?_)
    have hsplit :
        ∑ r ∈ nonMult3Set (k - 1),
          (Q r * oddReachMinus t M r N +
           Q (r + M1) * oddReachMinus t M (r + M1) N +
           Q (r + 2 * M1) * oddReachMinus t M (r + 2 * M1) N) =
        ∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, Q (r + j * M1) * oddReachMinus t M (r + j * M1) N := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Finset.sum_range_succ]
    rw [hsplit, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * M1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hp1 : p.1 < M1 := hp.1.1
      have hp2 : p.2 ≤ 2 := by omega
      refine ⟨show p.1 + p.2 * M1 < M by
        rw [hM]
        calc p.1 + p.2 * M1 < M1 + 2 * M1 := Nat.add_lt_add_of_lt_of_le hp1 (Nat.mul_le_mul_right M1 hp2)
          _ = 3 * M1 := by ring, ?_⟩
      rw [hM1_pow, show p.1 + p.2 * (3 * 3 ^ (k - 2)) = p.1 + 3 * (p.2 * 3 ^ (k - 2)) by ring,
        Nat.add_mul_mod_self_left]; exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (· % M1) heq
        rw [mul_comm p₁.2 M1, mul_comm p₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at this
        exact this
      have h2 : p₁.2 * M1 = p₂.2 * M1 := by omega
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hM1_pos h2)
    · intro b hb
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b % M1, b / M1), ?_, ?_⟩
      · simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hm : (b % M1) % 3 = b % 3 := by rw [hM1_pow]; exact Nat.mod_mul_right_mod _ _ _
        have hlt3 : b < M1 * 3 := by rw [mul_comm, ← hM]; exact hb.1
        exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hlt3⟩
      · have hd := Nat.div_add_mod b M1
        dsimp only; rw [add_comm, mul_comm]; exact hd
    · intro _ _; rfl
  have hall_eq :
      ∑ b ∈ nonMult3Set k, Q b * allReachMinus t M b N =
        (∑ b ∈ nonMult3Set k, Q b * oddReachMinus t M b N) +
        (∑ b ∈ nonMult3Set k, Q b * evenReachMinus t M b N) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold allReachMinus; ring
  rw [hall_eq, heven]
  exact Nat.add_le_add_right hodd _

/-- Shifted Abel weight `W12(n) = (n + 12)^(-43/50)` for `3n - 1`. -/
noncomputable def W12 (n : ℕ) : ℝ := ((n : ℝ) + 12) ^ (-((43 : ℝ) / 50))

private theorem W12_pos (n : ℕ) : 0 < W12 n := by
  unfold W12; positivity

private theorem W12_anti {m n : ℕ} (h : m ≤ n) : W12 n ≤ W12 m := by
  unfold W12
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show m + 12 ≤ n + 12 by omega)) (by positivity)

private theorem W12_double_ge (n : ℕ) :
    ((550952 : ℝ) / 1000000) * W12 n ≤ W12 (2 * n) := by
  have hB : ((550952 : ℝ) / 1000000) ≤ (2 : ℝ) ^ (-((43 : ℝ) / 50)) :=
    rpow_lower_B3 (B := 550952) (D := 1000000) (p := 43) (q := 50)
      (Nat.succ_pos _) (Nat.succ_pos _) (by decide +kernel)
  have h1 : (2 : ℝ) ^ (-((43 : ℝ) / 50)) * W12 n ≤ W12 (2 * n) := by
    unfold W12
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right hB (le_of_lt (W12_pos n))) h1

private theorem rpow_lower_frac {a b c d p q : ℕ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : a ^ q * d ^ p ≤ b ^ q * c ^ p) :
    (a : ℝ) / (b : ℝ) ≤ ((c : ℝ) / (d : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((c : ℝ) / (d : ℝ)) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hR : (a : ℝ) ^ q * (d : ℝ) ^ p ≤ (b : ℝ) ^ q * (c : ℝ) ^ p := by exact_mod_cast h
  linarith

private theorem rpow_lo_neg_frac {w Dw m p q : ℕ} (hDw : 0 < Dw) (hm : 0 < m) (hq : 0 < q)
    (h : w ^ q * m ^ p ≤ Dw ^ q) :
    (w : ℝ) / (Dw : ℝ) ≤ (m : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hDwR : (0 : ℝ) < Dw := by exact_mod_cast hDw
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_neg (le_of_lt hmR)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (le_of_lt hmR), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hR : (w : ℝ) ^ q * (m : ℝ) ^ p ≤ (Dw : ℝ) ^ q := by exact_mod_cast h
  exact hR

private theorem rpow_hi_neg_frac {w Dw m p q : ℕ} (hDw : 0 < Dw) (hm : 0 < m) (hq : 0 < q)
    (h : Dw ^ q ≤ w ^ q * m ^ p) :
    (m : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (w : ℝ) / (Dw : ℝ) := by
  have hDwR : (0 : ℝ) < Dw := by exact_mod_cast hDw
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_neg (le_of_lt hmR)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (le_of_lt hmR), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hR : (Dw : ℝ) ^ q ≤ (w : ℝ) ^ q * (m : ℝ) ^ p := by exact_mod_cast h
  exact hR

private theorem W12_active_ge_tail {u : ℕ} (hu : 3547 ≤ u) (hmod : u % 3 = 1) :
    ((1415000 : ℝ) / 1000000) * W12 u ≤ W12 ((2 * u + 3) / 3) := by
  have h3x : 3 * ((2 * u + 3) / 3) = 2 * u + 1 := by omega
  have hpow : 1415000 ^ 50 * 7131 ^ 43 ≤ 1000000 ^ 50 * 10677 ^ 43 := by decide +kernel
  have hA_le : ((1415000 : ℝ) / 1000000) ≤ ((10677 : ℝ) / 7131) ^ ((43 : ℝ) / 50) := by
    simpa using rpow_lower_frac (a := 1415000) (b := 1000000) (c := 10677) (d := 7131) (p := 43) (q := 50)
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hpow
  have hmono :
      ((10677 : ℝ) / 7131) ^ ((43 : ℝ) / 50) ≤
      (((3 * (u + 12) : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) ^ ((43 : ℝ) / 50) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 10677 * (2 * u + 37) ≤ 3 * (u + 12) * 7131 := by omega
    exact_mod_cast hnat
  have hW_ratio :
      (((3 * (u + 12) : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) ^ ((43 : ℝ) / 50) * W12 u =
        W12 ((2 * u + 3) / 3) := by
    unfold W12
    have harg : (((2 * u + 3) / 3 : ℕ) : ℝ) + 12 = ((2 * u + 37 : ℕ) : ℝ) / 3 := by
      have hR : (3 : ℝ) * (((2 * u + 3) / 3 : ℕ) : ℝ) = 2 * (u : ℝ) + 1 := by exact_mod_cast h3x
      push_cast; linarith
    rw [harg, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have hpos1 : (0 : ℝ) < (u : ℝ) + 12 := by positivity
    have hrew : ((3 * (u + 12) : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ) =
        ((u : ℝ) + 12) / (((2 * u + 37 : ℕ) : ℝ) / 3) := by push_cast; field_simp
    rw [hrew, Real.div_rpow (le_of_lt hpos1) (by positivity)]
    have hne : ((u : ℝ) + 12) ^ ((43 : ℝ) / 50) ≠ 0 := ne_of_gt (by positivity)
    field_simp
  calc ((1415000 : ℝ) / 1000000) * W12 u
      ≤ (((3 * (u + 12) : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) ^ ((43 : ℝ) / 50) * W12 u :=
        mul_le_mul_of_nonneg_right (le_trans hA_le hmono) (le_of_lt (W12_pos u))
    _ = W12 ((2 * u + 3) / 3) := hW_ratio

private theorem W12_active_elem_lower {u : ℕ} (hmod : u % 3 = 1) :
    ((1417223 : ℝ) / 1000000) * (((2 * u + 24 : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) * W12 u ≤
      W12 ((2 * u + 3) / 3) := by
  have h3x : 3 * ((2 * u + 3) / 3) = 2 * u + 1 := by omega
  have hAtrue : ((1417223 : ℝ) / 1000000) ≤ ((3 : ℝ) / 2) ^ ((43 : ℝ) / 50) :=
    rpow_lower_A3 (A := 1417223) (D := 1000000) (p := 43) (q := 50)
      (Nat.succ_pos _) (Nat.succ_pos _) (by decide +kernel)
  -- Elementary bound: for `0 < x ≤ 1`, `x ≤ x^(43/50)` (since `43/50 ≤ 1`)!
  set x : ℝ := ((2 * u + 24 : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_le1 : x ≤ 1 := by
    dsimp only [x]; rw [div_le_one (by positivity)]; push_cast; linarith
  have hx_pow : x ≤ x ^ ((43 : ℝ) / 50) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ ((43 : ℝ) / 50) := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by norm_num)
  have hprod : ((3 : ℝ) / 2) ^ ((43 : ℝ) / 50) * x ^ ((43 : ℝ) / 50) * W12 u = W12 ((2 * u + 3) / 3) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_of_lt hx_pos)]
    unfold W12
    have harg : (((2 * u + 3) / 3 : ℕ) : ℝ) + 12 = ((2 * u + 37 : ℕ) : ℝ) / 3 := by
      have hR : (3 : ℝ) * (((2 * u + 3) / 3 : ℕ) : ℝ) = 2 * (u : ℝ) + 1 := by exact_mod_cast h3x
      push_cast; linarith
    have hrew : (3 : ℝ) / 2 * x = ((u : ℝ) + 12) / (((2 * u + 37 : ℕ) : ℝ) / 3) := by
      dsimp only [x]; push_cast; field_simp; ring
    rw [harg, hrew, Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have hne : ((u : ℝ) + 12) ^ ((43 : ℝ) / 50) ≠ 0 := ne_of_gt (by positivity)
    field_simp
  calc ((1417223 : ℝ) / 1000000) * x * W12 u
      ≤ ((3 : ℝ) / 2) ^ ((43 : ℝ) / 50) * x ^ ((43 : ℝ) / 50) * W12 u := by
        have h1 := mul_le_mul hAtrue hx_pow (le_of_lt hx_pos) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt (W12_pos u))
    _ = W12 ((2 * u + 3) / 3) := hprod

private def stepMinusFast (n : ℕ) : ℕ :=
  match Nat.beq (n % 2) 0 with | true => n / 2 | false => 3 * n - 1

private theorem stepMinusFast_eq (n : ℕ) : stepMinusFast n = stepMinus n := by
  unfold stepMinusFast stepMinus
  cases h : Nat.beq (n % 2) 0
  · have hne : n % 2 ≠ 0 := fun h0 => Bool.noConfusion ((Nat.beq_eq.mpr h0).symm.trans h)
    simp [hne]
  · simp [Nat.beq_eq.mp h]

private def basinTree13 : PTree13 := (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 3717683068) (PTree13.L 3647912890) (PTree13.L 1873799082)) (PTree13.N (PTree13.L 1853865590) (PTree13.L 3051879854) (PTree13.L 1505336665)) (PTree13.N (PTree13.L 1740299226) (PTree13.L 3067574197) (PTree13.L 4286147254))) (PTree13.N (PTree13.N (PTree13.L 3717717482) (PTree13.L 4132855403) (PTree13.L 3923705333)) (PTree13.N (PTree13.L 2139025086) (PTree13.L 2801514911) (PTree13.L 4151942111)) (PTree13.N (PTree13.L 3581801950) (PTree13.L 4005555158) (PTree13.L 3654791167))) (PTree13.N (PTree13.N (PTree13.L 2046164654) (PTree13.L 4294376823) (PTree13.L 1576705707)) (PTree13.N (PTree13.L 4221494891) (PTree13.L 3218471422) (PTree13.L 3152932861)) (PTree13.N (PTree13.L 3065687990) (PTree13.L 2780682207) (PTree13.L 1734995391)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 1505088861) (PTree13.L 1524996071) (PTree13.L 1839093179)) (PTree13.N (PTree13.L 1734307157) (PTree13.L 2002364011) (PTree13.L 2885417821)) (PTree13.N (PTree13.L 2002442745) (PTree13.L 1526099545) (PTree13.L 2879809191))) (PTree13.N (PTree13.N (PTree13.L 1767724953) (PTree13.L 4260001630) (PTree13.L 3950702333)) (PTree13.N (PTree13.L 1601955189) (PTree13.L 2784847261) (PTree13.L 3882531549)) (PTree13.N (PTree13.L 3587860375) (PTree13.L 2912910079) (PTree13.L 3949714025))) (PTree13.N (PTree13.N (PTree13.L 3688347295) (PTree13.L 4273634038) (PTree13.L 1503305069)) (PTree13.N (PTree13.L 3602246397) (PTree13.L 3085430169) (PTree13.L 3221093209)) (PTree13.N (PTree13.L 4201115242) (PTree13.L 1839193465) (PTree13.L 1516724134)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 2035914101) (PTree13.L 1969667757) (PTree13.L 2912943703)) (PTree13.N (PTree13.L 1778013879) (PTree13.L 3051731817) (PTree13.L 1533721455)) (PTree13.N (PTree13.L 3674054037) (PTree13.L 4289623765) (PTree13.L 3939948207))) (PTree13.N (PTree13.N (PTree13.L 3656759189) (PTree13.L 4138385397) (PTree13.L 4020131478)) (PTree13.N (PTree13.L 3885394299) (PTree13.L 3084216791) (PTree13.L 1537637210)) (PTree13.N (PTree13.L 4126502565) (PTree13.L 4206778094) (PTree13.L 1475324249))) (PTree13.N (PTree13.N (PTree13.L 3646909869) (PTree13.L 4226547189) (PTree13.L 2547490298)) (PTree13.N (PTree13.L 2125131502) (PTree13.L 1453321627) (PTree13.L 3870976695)) (PTree13.N (PTree13.L 4133328733) (PTree13.L 2679825910) (PTree13.L 1457087865))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 4290238813) (PTree13.L 3730751383) (PTree13.L 2915039131)) (PTree13.N (PTree13.L 1805647610) (PTree13.L 2783559527) (PTree13.L 2042338645)) (PTree13.N (PTree13.L 2008742891) (PTree13.L 2662689783) (PTree13.L 2808831669))) (PTree13.N (PTree13.N (PTree13.L 1505744886) (PTree13.L 3597309563) (PTree13.L 2849420989)) (PTree13.N (PTree13.L 2136731579) (PTree13.L 3049240985) (PTree13.L 3615079294)) (PTree13.N (PTree13.L 3715544469) (PTree13.L 3870254565) (PTree13.L 1476095981))) (PTree13.N (PTree13.N (PTree13.L 4225218494) (PTree13.L 3204104191) (PTree13.L 2107547558)) (PTree13.N (PTree13.L 1792666215) (PTree13.L 2815814045) (PTree13.L 2070786006)) (PTree13.N (PTree13.L 4134120343) (PTree13.L 2913588713) (PTree13.L 1801825981)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 3650445149) (PTree13.L 1516738285) (PTree13.L 1843062199)) (PTree13.N (PTree13.L 1801350743) (PTree13.L 3218859690) (PTree13.L 3086653293)) (PTree13.N (PTree13.L 4219050485) (PTree13.L 2933882490) (PTree13.L 1809737447))) (PTree13.N (PTree13.N (PTree13.L 1534547878) (PTree13.L 4260290398) (PTree13.L 4022263423)) (PTree13.N (PTree13.L 3621743094) (PTree13.L 3067967982) (PTree13.L 1803467737)) (PTree13.N (PTree13.L 1458237367) (PTree13.L 3871333103) (PTree13.L 3924294263))) (PTree13.N (PTree13.N (PTree13.L 3919560025) (PTree13.L 4251545013) (PTree13.L 1431999851)) (PTree13.N (PTree13.L 3669419759) (PTree13.L 3136251285) (PTree13.L 2666392181)) (PTree13.N (PTree13.L 3136007086) (PTree13.L 2678054637) (PTree13.L 3999880686)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 1771421178) (PTree13.L 4116037229) (PTree13.L 3923703797)) (PTree13.N (PTree13.L 4024064671) (PTree13.L 1726307181) (PTree13.L 1534778223)) (PTree13.N (PTree13.L 3673877979) (PTree13.L 3215424349) (PTree13.L 4204127918))) (PTree13.N (PTree13.N (PTree13.L 2037757797) (PTree13.L 4261084789) (PTree13.L 1773837946)) (PTree13.N (PTree13.L 1455283049) (PTree13.L 3042273655) (PTree13.L 1522236121)) (PTree13.N (PTree13.L 3581274094) (PTree13.L 4204750589) (PTree13.L 3756518873))) (PTree13.N (PTree13.N (PTree13.L 1499424431) (PTree13.L 3085925885) (PTree13.L 1543200762)) (PTree13.N (PTree13.L 4133935582) (PTree13.L 1459089306) (PTree13.L 3749082814)) (PTree13.N (PTree13.L 4201494377) (PTree13.L 2675944870) (PTree13.L 1582956122))))) (PTree13.N (PTree13.N (PTree13.N (PTree13.N (PTree13.L 4255470965) (PTree13.L 3748501151) (PTree13.L 2944361887)) (PTree13.N (PTree13.L 2074017117) (PTree13.L 2011674283) (PTree13.L 1744420726)) (PTree13.N (PTree13.L 3078289322) (PTree13.L 2530633589) (PTree13.L 3954679447))) (PTree13.N (PTree13.N (PTree13.L 3918895061) (PTree13.L 3203290715) (PTree13.L 2617177721)) (PTree13.N (PTree13.L 1872489402) (PTree13.L 2782767450) (PTree13.L 3887840255)) (PTree13.N (PTree13.L 3614829461) (PTree13.L 4004506079) (PTree13.L 2851848165))) (PTree13.N (PTree13.N (PTree13.L 4183521182) (PTree13.L 3195715317) (PTree13.L 1767808879)) (PTree13.N (PTree13.L 1517673078) (PTree13.L 2949997913) (PTree13.L 2079194103)) (PTree13.N (PTree13.L 3128930155) (PTree13.L 2948554489) (PTree13.L 1801842149)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 1502961534) (PTree13.L 1978373869) (PTree13.L 1838864022)) (PTree13.N (PTree13.L 1734041301) (PTree13.L 3053027257) (PTree13.L 3212499805)) (PTree13.N (PTree13.L 1517936597) (PTree13.L 4271863546) (PTree13.L 3939882663))) (PTree13.N (PTree13.N (PTree13.L 3959273454) (PTree13.L 4268744533) (PTree13.L 3955138229)) (PTree13.N (PTree13.L 1874749175) (PTree13.L 3203791335) (PTree13.L 3949640666)) (PTree13.N (PTree13.L 3580521919) (PTree13.L 3854457582) (PTree13.L 1433376377))) (PTree13.N (PTree13.N (PTree13.L 4194280875) (PTree13.L 3052009910) (PTree13.L 1599839723)) (PTree13.N (PTree13.L 3734695679) (PTree13.L 1440738715) (PTree13.L 2541059001)) (PTree13.N (PTree13.L 3134626137) (PTree13.L 2812008105) (PTree13.L 3738789307)))) (PTree13.N (PTree13.N (PTree13.N (PTree13.L 1433918969) (PTree13.L 4199980654) (PTree13.L 2916548341)) (PTree13.N (PTree13.L 2147114426) (PTree13.L 2779610005) (PTree13.L 1534716767)) (PTree13.N (PTree13.L 3674133919) (PTree13.L 2793364454) (PTree13.L 4208355950))) (PTree13.N (PTree13.N (PTree13.L 2069214823) (PTree13.L 3201728123) (PTree13.L 3686423911)) (PTree13.N (PTree13.L 3954824681) (PTree13.L 2790746558) (PTree13.L 2662723549)) (PTree13.N (PTree13.L 3874225141) (PTree13.L 2930765566) (PTree13.L 1734732251))) (PTree13.N (PTree13.N (PTree13.L 1566566998) (PTree13.L 4159405806) (PTree13.L 3115802106)) (PTree13.N (PTree13.L 3602578397) (PTree13.L 3065997147) (PTree13.L 4289359486)) (PTree13.N (PTree13.L 3597500314) (PTree13.L 2912872342) (PTree13.L 1466267382))))))

private def getBasinCode (u : ℕ) : ℕ :=
  (basinTree13.get (u % 243) / (4 ^ (u / 243))) % 4

private def classifyMinus (u : ℕ) : ℕ :=
  match getBasinCode u with
  | 1 => 1
  | 2 => 5
  | 3 => 17
  | _ => 0

private def dropMatch (u b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    let x' := stepMinusFast x
    match Nat.ble 1 x' && Nat.ble (x' + 1) u with
    | true => Nat.beq (getBasinCode x') b
    | false => dropMatch u b fuel x'

private theorem dropMatch_sound (u b : ℕ) :
    ∀ (fuel x : ℕ), dropMatch u b fuel x = true →
      ∃ k x', 1 ≤ x' ∧ x' < u ∧ iterMinus k x = x' ∧ getBasinCode x' = b
  | 0, _, h => by simp [dropMatch] at h
  | fuel + 1, x, h => by
    simp only [dropMatch] at h
    cases hc : (Nat.ble 1 (stepMinusFast x) && Nat.ble (stepMinusFast x + 1) u)
    · rw [hc] at h
      rcases dropMatch_sound u b fuel (stepMinusFast x) h with ⟨k, x', hx1, hxu, hit, hbc⟩
      rw [stepMinusFast_eq] at hit
      exact ⟨k + 1, x', hx1, hxu, hit, hbc⟩
    · rw [hc] at h
      rw [Bool.and_eq_true] at hc
      have h1 := Nat.ble_eq.mp hc.1
      have h2 := Nat.ble_eq.mp hc.2
      have hb := Nat.beq_eq.mp h
      refine ⟨1, stepMinus x, ?_, ?_, rfl, ?_⟩
      · rw [← stepMinusFast_eq]; exact h1
      · rw [← stepMinusFast_eq]; omega
      · rw [← stepMinusFast_eq]; exact hb

private def checkOneBasin (u : ℕ) : Bool :=
  let b := getBasinCode u
  match Nat.beq u 1 with
  | true => Nat.beq b 1
  | false =>
    match Nat.beq u 5 with
    | true => Nat.beq b 2
    | false =>
      match Nat.beq u 17 with
      | true => Nat.beq b 3
      | false => (Nat.beq b 1 || Nat.beq b 2 || Nat.beq b 3) && dropMatch u b 105 u

private def checkDropAll : ℕ → Bool
  | 0 => true
  | k + 1 => match checkOneBasin (k + 1) with | true => checkDropAll k | false => false

private theorem checkDropAll_spec : ∀ n : ℕ, checkDropAll n = true → ∀ u, 1 ≤ u → u ≤ n → checkOneBasin u = true
  | 0, _, _, h1, h2 => by omega
  | k + 1, hok, u, h1, h2 => by
    simp only [checkDropAll] at hok
    cases hc : checkOneBasin (k + 1)
    · rw [hc] at hok; simp at hok
    · rw [hc] at hok
      by_cases heq : u = k + 1
      · subst heq; exact hc
      · exact checkDropAll_spec k hok u h1 (by omega)

private theorem basinTree_verified :
    ∀ u, 1 ≤ u → u ≤ 3546 →
      (classifyMinus u = 1 ∨ classifyMinus u = 5 ∨ classifyMinus u = 17) ∧
      (classifyMinus u = 1 → ReachesMinusTarget 1 u) ∧
      (classifyMinus u = 5 → ReachesMinusTarget 5 u) ∧
      (classifyMinus u = 17 → ReachesMinusTarget 17 u) := by
  have hall : checkDropAll 3546 = true := by decide +kernel
  intro u hlo hhi
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hone := checkDropAll_spec 3546 hall u hlo hhi
    unfold checkOneBasin at hone
    by_cases hu1 : u = 1
    · subst hu1; dsimp only at hone
      have hb : getBasinCode 1 = 1 := Nat.beq_eq.mp hone
      have hc : classifyMinus 1 = 1 := by unfold classifyMinus; rw [hb]; rfl
      exact ⟨Or.inl hc, fun _ => ⟨0, rfl⟩, fun h => by omega, fun h => by omega⟩
    · have hu1f : Nat.beq u 1 = false := by
        cases h : Nat.beq u 1
        · rfl
        · exact False.elim (hu1 (Nat.beq_eq.mp h))
      rw [hu1f] at hone; dsimp only at hone
      by_cases hu5 : u = 5
      · subst hu5; dsimp only at hone
        have hb : getBasinCode 5 = 2 := Nat.beq_eq.mp hone
        have hc : classifyMinus 5 = 5 := by unfold classifyMinus; rw [hb]; rfl
        exact ⟨Or.inr (Or.inl hc), fun h => by omega, fun _ => ⟨0, rfl⟩, fun h => by omega⟩
      · have hu5f : Nat.beq u 5 = false := by
          cases h : Nat.beq u 5
          · rfl
          · exact False.elim (hu5 (Nat.beq_eq.mp h))
        rw [hu5f] at hone; dsimp only at hone
        by_cases hu17 : u = 17
        · subst hu17; dsimp only at hone
          have hb : getBasinCode 17 = 3 := Nat.beq_eq.mp hone
          have hc : classifyMinus 17 = 17 := by unfold classifyMinus; rw [hb]; rfl
          exact ⟨Or.inr (Or.inr hc), fun h => by omega, fun h => by omega, fun _ => ⟨0, rfl⟩⟩
        · have hu17f : Nat.beq u 17 = false := by
            cases h : Nat.beq u 17
            · rfl
            · exact False.elim (hu17 (Nat.beq_eq.mp h))
          rw [hu17f] at hone; dsimp only at hone
          rw [Bool.and_eq_true] at hone
          rcases dropMatch_sound u (getBasinCode u) 105 u hone.2 with ⟨k, x', hx1, hxu, hit, hbc⟩
          have hih := ih x' hxu hx1 (le_trans (le_of_lt hxu) hhi)
          have hcls_eq : classifyMinus u = classifyMinus x' := by unfold classifyMinus; rw [hbc]
          have hlift : ∀ t, ReachesMinusTarget t x' → ReachesMinusTarget t u := by
            intro t ⟨m, hm⟩
            refine ⟨k + m, ?_⟩
            rw [iterMinus_add, hit]; exact hm
          rw [hcls_eq]
          exact ⟨hih.1, fun h => hlift 1 (hih.2.1 h), fun h => hlift 5 (hih.2.2.1 h), fun h => hlift 17 (hih.2.2.2 h)⟩

private theorem reachesMinus_iff_classify {t u : ℕ} (ht : t = 5 ∨ t = 17) (hlo : 1 ≤ u) (hhi : u ≤ 3546) :
    ReachesMinusTarget t u ↔ classifyMinus u = t := by
  rcases basinTree_verified u hlo hhi with ⟨hcl, h1, h5, h17⟩
  constructor
  · intro hR
    rcases hcl with hc1 | hc5 | hc17
    · rcases ht with rfl | rfl
      · exact False.elim (reachesMinus_1_not_5 (h1 hc1) hR)
      · exact False.elim (reachesMinus_1_not_17 (h1 hc1) hR)
    · rcases ht with rfl | rfl
      · exact hc5
      · exact False.elim (reachesMinus_5_not_17 (h5 hc5) hR)
    · rcases ht with rfl | rfl
      · exact False.elim (reachesMinus_17_not_5 (h17 hc17) hR)
      · exact hc17
  · intro hc
    rcases ht with rfl | rfl
    · exact h5 hc
    · exact h17 hc

private def loW12_list : List ℕ := [0, 0, 0, 9740, 0, 8746, 0, 7948, 0, 7292, 7006, 6743, 0, 6277, 6069, 5875, 0, 5525, 0, 5217, 5076, 4943, 0, 4700, 0, 4480, 4379, 4282, 4190, 0, 0, 3937, 0, 3786, 3715, 3647, 0, 3519, 3458, 0, 3343, 3289, 0, 0, 0, 3089, 3044, 2999, 0, 2914, 2874, 0, 2796, 0, 0, 2688, 2654, 0, 0, 0, 0, 2497, 2468, 0, 0, 2385, 0, 2333, 2308, 0, 2260, 0, 0, 2191, 2169, 0, 2126, 0, 0, 0, 2047, 2028, 2009, 1991, 0, 0, 0, 1922, 0, 1889, 0, 1857, 1842, 0, 1812, 0, 0, 1769, 1755, 1741, 1728, 0, 0, 0, 1677, 0, 0, 0, 0, 1617, 1605, 1594, 1583, 0, 0, 0, 0, 1530, 0, 1510, 0, 1491, 1481, 1472, 1462, 0, 0, 0, 0, 0, 0, 1400, 0, 1384, 1376, 0, 1360, 0, 0, 0, 1329, 0, 0, 0, 0, 0, 1285, 0, 1271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1171, 0, 1160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1077, 0, 1068, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1014, 0, 0, 0, 998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 930, 0, 924, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 849, 0, 0, 0, 837, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 800, 0, 0, 0, 0, 0, 786, 0, 0, 0, 776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 732, 0, 0, 0, 724, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 668, 0, 665, 0, 0, 0, 658, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 630, 0, 0, 0, 0, 0, 0, 0, 618, 0, 0, 0, 0, 0, 610, 0, 0, 0, 604, 0, 601, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 573, 0, 571, 0, 0, 0, 0, 0, 563]
private def hiW12_list : List ℕ := [100000, 100000, 100000, 100000, 100000, 8747, 100000, 7949, 100000, 100000, 7007, 100000, 100000, 6278, 6070, 100000, 100000, 5526, 100000, 5218, 5077, 100000, 100000, 4701, 100000, 4481, 4380, 100000, 4191, 100000, 100000, 3938, 100000, 100000, 3716, 3648, 100000, 3520, 3459, 100000, 3344, 3290, 100000, 100000, 100000, 100000, 3045, 3000, 100000, 2915, 2875, 100000, 2797, 100000, 100000, 2689, 2655, 100000, 100000, 100000, 100000, 2498, 2469, 100000, 100000, 100000, 100000, 2334, 2309, 100000, 2261, 100000, 100000, 2192, 2170, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 2010, 1992, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1858, 1843, 100000, 100000, 100000, 100000, 100000, 1756, 100000, 1729, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1618, 1606, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1482, 100000, 1463, 100000, 100000, 100000, 100000, 100000, 100000, 1401, 100000, 100000, 1377, 100000, 1361, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1286, 100000, 1272, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1178, 1172, 100000, 1161, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1113, 100000, 100000, 100000, 1093, 100000, 100000, 1078, 100000, 1069, 1064, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 1015, 1011, 100000, 100000, 999, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]

private def checkLoW12List (p50 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: xs =>
    (match Nat.beq v 0 with | true => true | false => Nat.ble (v ^ 50 * (n + 12) ^ 43) p50) &&
      checkLoW12List p50 (n + 1) xs

private theorem checkLoW12List_spec (p50 : ℕ) :
    ∀ (base : ℕ) (xs : List ℕ), checkLoW12List p50 base xs = true →
      ∀ d < xs.length, (xs.getD d 0) ^ 50 * (base + d + 12) ^ 43 ≤ p50
  | _, [], _, d, hd => by simp at hd
  | base, v :: xs, hok, d, hd => by
    simp only [checkLoW12List, Bool.and_eq_true] at hok
    cases d with
    | zero =>
      simp only [List.getD_cons_zero, add_zero]
      cases h0 : Nat.beq v 0
      · rw [h0] at hok; exact Nat.ble_eq.mp hok.1
      · have hv0 : v = 0 := Nat.beq_eq.mp h0
        rw [hv0]; simp
    | succ d' =>
      simp only [List.length_cons] at hd
      simp only [List.getD_cons_succ]
      have := checkLoW12List_spec p50 (base + 1) xs hok.2 d' (by omega)
      rwa [show base + 1 + d' + 12 = base + (d' + 1) + 12 by omega] at this

private def checkHiW12List (p50 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: xs =>
    (match Nat.beq v 100000 with | true => true | false => Nat.ble p50 (v ^ 50 * (n + 12) ^ 43)) &&
      checkHiW12List p50 (n + 1) xs

private theorem checkHiW12List_spec (p50 : ℕ) (hp : p50 = 100000 ^ 50) :
    ∀ (base : ℕ) (xs : List ℕ), checkHiW12List p50 base xs = true →
      ∀ d < xs.length, p50 ≤ (xs.getD d 0) ^ 50 * (base + d + 12) ^ 43
  | _, [], _, d, hd => by simp at hd
  | base, v :: xs, hok, d, hd => by
    simp only [checkHiW12List, Bool.and_eq_true] at hok
    cases d with
    | zero =>
      simp only [List.getD_cons_zero, add_zero]
      cases h1 : Nat.beq v 100000
      · rw [h1] at hok; exact Nat.ble_eq.mp hok.1
      · have hv1 : v = 100000 := Nat.beq_eq.mp h1
        rw [hv1, hp]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    | succ d' =>
      simp only [List.length_cons] at hd
      simp only [List.getD_cons_succ]
      have := checkHiW12List_spec p50 hp (base + 1) xs hok.2 d' (by omega)
      rwa [show base + 1 + d' + 12 = base + (d' + 1) + 12 by omega] at this

private theorem loW12_valid : ∀ n ≤ 400, ((loW12_list.getD n 0 : ℕ) : ℝ) / 100000 ≤ W12 n := by
  have hok : checkLoW12List (100000 ^ 50) 0 loW12_list = true := by decide +kernel
  have hlen : loW12_list.length = 401 := by decide
  intro n hn
  have hnat : (loW12_list.getD n 0) ^ 50 * (n + 12) ^ 43 ≤ 100000 ^ 50 := by
    simpa using checkLoW12List_spec (100000 ^ 50) 0 loW12_list hok n (by omega)
  unfold W12
  simpa [Nat.cast_add] using rpow_lo_neg_frac (w := loW12_list.getD n 0) (Dw := 100000) (m := n + 12)
    (p := 43) (q := 50) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hnat

private theorem hiW12_valid : ∀ n ≤ 400, W12 n ≤ ((hiW12_list.getD n 0 : ℕ) : ℝ) / 100000 := by
  have hok : checkHiW12List (100000 ^ 50) 0 hiW12_list = true := by decide +kernel
  have hlen : hiW12_list.length = 401 := by decide
  intro n hn
  have hnat : 100000 ^ 50 ≤ (hiW12_list.getD n 0) ^ 50 * (n + 12) ^ 43 := by
    simpa using checkHiW12List_spec (100000 ^ 50) rfl 0 hiW12_list hok n (by omega)
  unfold W12
  simpa [Nat.cast_add] using rpow_hi_neg_frac (w := hiW12_list.getD n 0) (Dw := 100000) (m := n + 12)
    (p := 43) (q := 50) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hnat

private theorem W12_bucket_hi (n hw : ℕ) (hpow : 100000 ^ 50 ≤ hw ^ 50 * (n + 12) ^ 43) :
    W12 n ≤ (hw : ℝ) / 100000 := by
  unfold W12
  simpa [Nat.cast_add] using rpow_hi_neg_frac (w := hw) (Dw := 100000) (m := n + 12)
    (p := 43) (q := 50) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hpow

private def bucketHi (t u : ℕ) : ℕ :=
  if Nat.beq t 5 then
    if Nat.ble u 120 then 2237
    else if Nat.ble u 250 then 1492
    else if Nat.ble u 500 then 830
    else if Nat.ble u 1000 then 467
    else if Nat.ble u 2000 then 261
    else 145
  else
    if Nat.ble u 400 then 995
    else if Nat.ble u 800 then 563
    else if Nat.ble u 1600 then 315
    else 175

private theorem bucketHi_valid5 {u : ℕ} (hu : 71 ≤ u) : W12 u ≤ (bucketHi 5 u : ℝ) / 100000 := by
  unfold bucketHi; simp only [show Nat.beq 5 5 = true by rfl, ↓reduceIte]
  cases h1 : Nat.ble u 120
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : Nat.ble u 250
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : Nat.ble u 500
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : Nat.ble u 1000
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : Nat.ble u 2000
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have := ble_false_lt h5; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 2001 145 (by decide +kernel))
          · simp only [↓reduceIte]
            have := ble_false_lt h4; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 1001 261 (by decide +kernel))
        · simp only [↓reduceIte]
          have := ble_false_lt h3; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 501 467 (by decide +kernel))
      · simp only [↓reduceIte]
        have := ble_false_lt h2; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 251 830 (by decide +kernel))
    · simp only [↓reduceIte]
      have := ble_false_lt h1; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 121 1492 (by decide +kernel))
  · simp only [↓reduceIte]
    exact le_trans (W12_anti hu) (W12_bucket_hi 71 2237 (by decide +kernel))

private theorem bucketHi_valid17 {u : ℕ} (hu : 201 ≤ u) : W12 u ≤ (bucketHi 17 u : ℝ) / 100000 := by
  unfold bucketHi; simp only [show Nat.beq 17 5 = false by rfl, Bool.false_eq_true, ↓reduceIte]
  cases h1 : Nat.ble u 400
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : Nat.ble u 800
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : Nat.ble u 1600
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := ble_false_lt h3; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 1601 175 (by decide +kernel))
      · simp only [↓reduceIte]
        have := ble_false_lt h2; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 801 315 (by decide +kernel))
    · simp only [↓reduceIte]
      have := ble_false_lt h1; exact le_trans (W12_anti (by omega)) (W12_bucket_hi 401 563 (by decide +kernel))
  · simp only [↓reduceIte]
    exact le_trans (W12_anti hu) (W12_bucket_hi 201 995 (by decide +kernel))

private def qMinus13Fast (a : ℕ) : ℕ :=
  match Nat.beq (a % 3) 0 with | true => 0 | false => getQ13 (1594323 - a % 1594323)

private theorem qMinus13Fast_eq (a : ℕ) : qMinus13Fast a = QMinus13 a := by
  unfold qMinus13Fast QMinus13
  rw [show (3 ^ 13 : ℕ) = 1594323 by decide]
  cases h : Nat.beq (a % 3) 0
  · have hne : a % 3 ≠ 0 := fun h0 => Bool.noConfusion ((Nat.beq_eq.mpr h0).symm.trans h)
    simp [hne]
  · simp [Nat.beq_eq.mp h]

private def dmMinus13FastOf (getChunkFn : ℕ → ℕ) (a : ℕ) : ℕ :=
  let ta := (2 * a) % 1594323
  match Nat.beq (ta % 3) 2 with
  | true =>
    let r := (ta + 1) / 3
    match Nat.beq (r % 3) 0 with
    | true => 0
    | false =>
      let r' := 531441 - r
      muFromChunk13 (getChunkFn (r' % 59049)) (r' / 59049)
  | false => 0

private def dmMinus13Fast (a : ℕ) : ℕ := dmMinus13FastOf getChunk13 a

private theorem dmMinus13FastOf_eq (getChunkFn : ℕ → ℕ)
    (hmod : ∀ x : ℕ, getChunkFn (x % 59049) = getChunkFn x)
    {a : ℕ} (ha : a ∈ nonMult3Set 13) :
    dmMinus13FastOf getChunkFn a =
      dualM 13 (fun x => unpack13 (getChunkFn x) (x / 59049)) (3 ^ 13 - a) := by
  set M := 1594323
  set M1 := 531441
  have hM : 3 ^ 13 = M := by decide
  have hM1 : 3 ^ 12 = M1 := by decide
  have h2r := reflect_double_mod 13 a ha
  rw [hM] at h2r
  unfold dmMinus13FastOf dualM
  dsimp only
  rw [hM, h2r]
  set ta := (2 * a) % M
  have hta_lt : ta < M := Nat.mod_lt _ (by decide)
  have hta_ne0 : ta ≠ 0 := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    intro h0; have : 3 ∣ M := by decide
    have : 3 ∣ 2 * a := dvd_trans this (Nat.dvd_of_mod_eq_zero h0); omega
  have hmod3_iff : ta % 3 = 2 ↔ (M - ta) % 3 = 1 := by omega
  cases h1 : Nat.beq (ta % 3) 2
  · have h1ne : ta % 3 ≠ 2 := fun h => Bool.noConfusion ((Nat.beq_eq.mpr h).symm.trans h1)
    have h1' : (M - ta) % 3 ≠ 1 := fun h => h1ne (hmod3_iff.mpr h)
    simp [h1']
  · have h1eq : ta % 3 = 2 := Nat.beq_eq.mp h1
    have h1' : (M - ta) % 3 = 1 := hmod3_iff.mp h1eq
    dsimp only
    set r := (ta + 1) / 3
    set r' := (M - ta - 1) / 3
    have hr'_eq : M1 - r = r' := by dsimp only [r, r', M, M1]; omega
    have hr'_lt : r' < M1 := by dsimp only [r', M, M1]; omega
    cases h2 : Nat.beq (r % 3) 0
    · have h2ne : r % 3 ≠ 0 := fun h => Bool.noConfusion ((Nat.beq_eq.mpr h).symm.trans h2)
      have h2' : r' % 3 ≠ 0 := by omega
      dsimp only
      rw [hr'_eq]
      split_ifs with hcond
      · unfold dualMin
        have hsub : 13 - 1 = 12 := rfl
        rw [hsub, hM1, muFromChunk13_eq _ _ (by omega)]
        set lo := r' % 59049
        set q := r' / 59049
        have hc0 : getChunkFn r' = getChunkFn lo := by rw [← hmod r']
        have hc1 : getChunkFn (r' + M1) = getChunkFn lo := by
          rw [← hmod (r' + M1), show (r' + M1) % 59049 = lo by dsimp only [lo, M1]; omega]
        have hc2 : getChunkFn (r' + 2 * M1) = getChunkFn lo := by
          rw [← hmod (r' + 2 * M1), show (r' + 2 * M1) % 59049 = lo by dsimp only [lo, M1]; omega]
        have hd1 : (r' + M1) / 59049 = q + 9 := by dsimp only [q, M1]; omega
        have hd2 : (r' + 2 * M1) / 59049 = q + 18 := by dsimp only [q, M1]; omega
        dsimp only
        rw [hc0, hc1, hc2, hd1, hd2]
      · exact False.elim (hcond ⟨h1', h2'⟩)
    · have h2eq : r % 3 = 0 := Nat.beq_eq.mp h2
      have h2' : r' % 3 = 0 := by omega
      simp [h2']

private theorem dmMinus13Fast_eq {a : ℕ} (ha : a ∈ nonMult3Set 13) :
    dmMinus13Fast a = dualMMinus 13 QMinus13 a := by
  rw [dualMMinus13_eq_dualM13 ha]
  exact dmMinus13FastOf_eq getChunk13 getChunk13_mod ha

private def bracketPosExact (u : ℕ) : ℕ :=
  dmMinus13Fast u * loW12_list.getD ((2 * u + 3) / 3) 0 +
    qMinus13Fast ((2 * u) % 1594323) * loW12_list.getD (2 * u) 0

private def bracketNegExact (u : ℕ) : ℕ :=
  qMinus13Fast u * hiW12_list.getD u 0

private def bucketLossTerm (t u : ℕ) : ℕ :=
  let dm := dmMinus13Fast u
  match Nat.beq dm 0 with
  | true => 0
  | false =>
    let num := 1415000 * (2 * u + 37) - 1417223 * (2 * u + 24)
    let c := (dm * num + (2 * u + 36)) / (2 * u + 37)
    c * bucketHi t u

private def sumRangeGo (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumRangeGo f lo k (acc + f (lo + k))

private def sumRangeNat (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  sumRangeGo f lo (hi + 1 - lo) 0

private def sumRangeCond (t : ℕ) (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  sumRangeNat (fun u =>
    match Nat.beq (u % 3) 0 with
    | true => 0
    | false => match Nat.beq (classifyMinus u) t with | true => f u | false => 0) lo hi

private theorem sumRangeGo_eq (f : ℕ → ℕ) (lo : ℕ) :
    ∀ n acc : ℕ, sumRangeGo f lo n acc = acc + ∑ d ∈ Finset.range n, f (lo + d)
  | 0, acc => by simp [sumRangeGo]
  | k + 1, acc => by
    simp only [sumRangeGo, Finset.sum_range_succ]
    rw [sumRangeGo_eq f lo k (acc + f (lo + k))]
    omega

private theorem sumRangeNat_eq_finset_sum (f : ℕ → ℕ) (lo hi : ℕ) :
    sumRangeNat f lo hi = ∑ u ∈ Finset.Icc lo hi, f u := by
  unfold sumRangeNat
  rw [sumRangeGo_eq, zero_add]
  by_cases hle : lo ≤ hi
  · refine Finset.sum_bij (fun d _ => lo + d) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_range] at hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro d₁ _ d₂ _ h; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu
      exact ⟨u - lo, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  · have h0 : hi + 1 - lo = 0 := by omega
    have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
    rw [h0, hemp]; simp

private theorem sumRangeCond_eq (t : ℕ) (f : ℕ → ℕ) (lo hi : ℕ) :
    sumRangeCond t f lo hi =
      ∑ u ∈ Finset.Icc lo hi, if u % 3 ≠ 0 ∧ classifyMinus u = t then f u else 0 := by
  unfold sumRangeCond
  rw [sumRangeNat_eq_finset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases h3 : Nat.beq (u % 3) 0
  · have h3ne : u % 3 ≠ 0 := fun h => Bool.noConfusion ((Nat.beq_eq.mpr h).symm.trans h3)
    cases hc : Nat.beq (classifyMinus u) t
    · have hcne : classifyMinus u ≠ t := fun h => Bool.noConfusion ((Nat.beq_eq.mpr h).symm.trans hc)
      simp [h3ne, hcne]
    · simp [h3ne, Nat.beq_eq.mp hc]
  · simp [Nat.beq_eq.mp h3]

private theorem bracket_minus_ge_zero_tail_gen (Q : ℕ → ℕ)
    (hcert : ∀ a ∈ nonMult3Set 13, 1000000 * Q a + 100008 ≤ 1415000 * dualMMinus 13 Q a + 550952 * Q ((2 * a) % 3 ^ 13))
    {u : ℕ} (hu : 3547 ≤ u) (hu3 : u % 3 ≠ 0) :
    0 ≤ (dualMMinus 13 Q (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
        (Q ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
        (Q (u % 3 ^ 13) : ℝ) * W12 u := by
  set a := u % 3 ^ 13
  have ha_mem : a ∈ nonMult3Set 13 := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have hm : a % 3 = u % 3 := by
      dsimp only [a]; rw [show (3 ^ 13 : ℕ) = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
    exact ⟨Nat.mod_lt _ (by decide), by omega⟩
  have hdual : (1000000 : ℝ) * (Q a : ℝ) ≤
      (1415000 : ℝ) * (dualMMinus 13 Q a : ℝ) + (550952 : ℝ) * (Q ((2 * a) % 3 ^ 13) : ℝ) := by
    have hnat := hcert a ha_mem
    have : 1000000 * Q a ≤ 1415000 * dualMMinus 13 Q a + 550952 * Q ((2 * a) % 3 ^ 13) := by omega
    exact_mod_cast this
  have hB := W12_double_ge u
  have hA_term : ((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q a : ℝ) * W12 u ≤
      (dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) := by
    by_cases hact : ((2 * a) % 3 ^ 13) % 3 = 2 ∧ (((2 * a) % 3 ^ 13 + 1) / 3) % 3 ≠ 0
    · have hu_mod3 : u % 3 = 1 := by
        have hm1 : a % 3 = u % 3 := by
          dsimp only [a]; rw [show (3 ^ 13 : ℕ) = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
        have hm2 : ((2 * a) % 3 ^ 13) % 3 = (2 * a) % 3 := by
          rw [show (3 ^ 13 : ℕ) = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
        omega
      have hW := W12_active_ge_tail hu hu_mod3
      have := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (dualMMinus 13 Q a))
      linarith
    · have h0 : dualMMinus 13 Q a = 0 := by unfold dualMMinus; simp only [hact, ↓reduceIte]
      rw [h0]; simp
  have hB_term : ((550952 : ℝ) / 1000000) * (Q ((2 * a) % 3 ^ 13) : ℝ) * W12 u ≤
      (Q ((2 * a) % 3 ^ 13) : ℝ) * W12 (2 * u) := by
    have := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (Q ((2 * a) % 3 ^ 13)))
    linarith
  have hQ_le : (Q a : ℝ) * W12 u ≤
      ((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q a : ℝ) * W12 u +
      ((550952 : ℝ) / 1000000) * (Q ((2 * a) % 3 ^ 13) : ℝ) * W12 u := by
    have hWnn : 0 ≤ W12 u := le_of_lt (W12_pos u)
    have hdiv : (Q a : ℝ) ≤
        ((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q a : ℝ) +
        ((550952 : ℝ) / 1000000) * (Q ((2 * a) % 3 ^ 13) : ℝ) := by
      have h1 : (1000000 : ℝ) * (Q a : ℝ) ≤
          (1000000 : ℝ) * (((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q a : ℝ) +
            ((550952 : ℝ) / 1000000) * (Q ((2 * a) % 3 ^ 13) : ℝ)) := by
        have heq : (1000000 : ℝ) * (((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q a : ℝ) +
            ((550952 : ℝ) / 1000000) * (Q ((2 * a) % 3 ^ 13) : ℝ)) =
            (1415000 : ℝ) * (dualMMinus 13 Q a : ℝ) + (550952 : ℝ) * (Q ((2 * a) % 3 ^ 13) : ℝ) := by ring
        rw [heq]; exact hdual
      linarith
    have := mul_le_mul_of_nonneg_right hdiv hWnn
    linarith
  linarith

private theorem bracket_minus_ge_zero_tail {u : ℕ} (hu : 3547 ≤ u) (hu3 : u % 3 ≠ 0) :
    0 ≤ (dualMMinus 13 QMinus13 (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
        (QMinus13 ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
        (QMinus13 (u % 3 ^ 13) : ℝ) * W12 u :=
  bracket_minus_ge_zero_tail_gen QMinus13 krasikov_minus_cert13_reflected_verified.2 hu hu3

private theorem bracket_minus_ge_bucket_gen (Q : ℕ → ℕ)
    (hcert : ∀ a ∈ nonMult3Set 13, 1000000 * Q a + 100008 ≤ 1415000 * dualMMinus 13 Q a + 550952 * Q ((2 * a) % 3 ^ 13))
    {t u dm : ℕ} (ht : t = 5 ∨ t = 17)
    (hlo : (if t = 5 then 71 else 201) ≤ u) (hhi : u ≤ 3546) (hu3 : u % 3 ≠ 0)
    (hdm_eq : dm = dualMMinus 13 Q u) :
    -(((match Nat.beq dm 0 with
        | true => 0
        | false => ((dm * (1415000 * (2 * u + 37) - 1417223 * (2 * u + 24)) + (2 * u + 36)) / (2 * u + 37)) * bucketHi t u : ℕ) : ℝ) /
        ((1000000 : ℝ) * 100000)) ≤
      (dualMMinus 13 Q u : ℝ) * W12 ((2 * u + 3) / 3) +
      (Q ((2 * u) % 3 ^ 13) : ℝ) * W12 (2 * u) -
      (Q u : ℝ) * W12 u := by
  have hu_lt : u < 3 ^ 13 := by omega
  have ha_mem : u ∈ nonMult3Set 13 := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨hu_lt, hu3⟩
  have hdual : (Q u : ℝ) ≤
      ((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q u : ℝ) +
      ((550952 : ℝ) / 1000000) * (Q ((2 * u) % 3 ^ 13) : ℝ) := by
    have hnat := hcert u ha_mem
    have hR : (1000000 : ℝ) * (Q u : ℝ) ≤
        (1415000 : ℝ) * (dualMMinus 13 Q u : ℝ) +
        (550952 : ℝ) * (Q ((2 * u) % 3 ^ 13) : ℝ) := by exact_mod_cast (show 1000000 * Q u ≤ _ by omega)
    have heq : (1000000 : ℝ) * (((1415000 : ℝ) / 1000000) * (dualMMinus 13 Q u : ℝ) +
        ((550952 : ℝ) / 1000000) * (Q ((2 * u) % 3 ^ 13) : ℝ)) =
        (1415000 : ℝ) * (dualMMinus 13 Q u : ℝ) + (550952 : ℝ) * (Q ((2 * u) % 3 ^ 13) : ℝ) := by ring
    rw [← heq] at hR; linarith
  have hB := mul_le_mul_of_nonneg_left (W12_double_ge u) (Nat.cast_nonneg (Q ((2 * u) % 3 ^ 13)))
  have hQ_le := mul_le_mul_of_nonneg_right hdual (le_of_lt (W12_pos u))
  subst hdm_eq
  by_cases hdm : dualMMinus 13 Q u = 0
  · rw [hdm] at hQ_le ⊢
    change -(((0 : ℕ) : ℝ) / ((1000000 : ℝ) * 100000)) ≤ _
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, zero_div, neg_zero] at hQ_le ⊢
    have hBeq : (Q ((2 * u) % 3 ^ 13) : ℝ) * ((550952 : ℝ) / 1000000 * W12 u) =
        (550952 : ℝ) / 1000000 * (Q ((2 * u) % 3 ^ 13) : ℝ) * W12 u := by ring
    rw [hBeq] at hB
    exact sub_nonneg.mpr (le_trans hQ_le hB)
  · have hact : ((2 * u) % 3 ^ 13) % 3 = 2 ∧ (((2 * u) % 3 ^ 13 + 1) / 3) % 3 ≠ 0 := by
      by_contra hc; apply hdm; unfold dualMMinus; simp only [hc, ↓reduceIte]
    have hu_mod3 : u % 3 = 1 := by
      have hm : ((2 * u) % 3 ^ 13) % 3 = (2 * u) % 3 := by
        rw [show (3 ^ 13 : ℕ) = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
      omega
    have hWelem := W12_active_elem_lower hu_mod3
    have hW_hi : W12 u ≤ (bucketHi t u : ℝ) / 100000 := by
      rcases ht with rfl | rfl
      · simp only [↓reduceIte] at hlo; exact bucketHi_valid5 hlo
      · simp only [show (17 : ℕ) ≠ 5 by decide, ↓reduceIte] at hlo; exact bucketHi_valid17 hlo
    set dm := dualMMinus 13 Q u
    have hbf : Nat.beq dm 0 = false := by
      cases h : Nat.beq dm 0
      · rfl
      · exact False.elim (hdm (Nat.beq_eq.mp h))
    rw [hbf]; dsimp only
    have hnum_ge : 1417223 * (2 * u + 24) ≤ 1415000 * (2 * u + 37) := by omega
    set num := 1415000 * (2 * u + 37) - 1417223 * (2 * u + 24)
    set c := (dm * num + (2 * u + 36)) / (2 * u + 37)
    have hc_ge : (dm : ℝ) * (num : ℝ) / ((2 * u + 37 : ℕ) : ℝ) ≤ (c : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : dm * num ≤ c * (2 * u + 37) := by
        dsimp only [c]
        have hdiv := Nat.div_add_mod (dm * num + (2 * u + 36)) (2 * u + 37)
        have hlt := Nat.mod_lt (dm * num + (2 * u + 36)) (by omega : 0 < 2 * u + 37)
        rw [mul_comm] at hdiv; omega
      exact_mod_cast hnat
    have hdiff_eq :
        ((1415000 : ℝ) / 1000000 - ((1417223 : ℝ) / 1000000) * (((2 * u + 24 : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ))) * (dm : ℝ) =
        ((dm : ℝ) * (num : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) / 1000000 := by
      have hnumR : (num : ℝ) = (1415000 : ℝ) * ((2 * u + 37 : ℕ) : ℝ) - (1417223 : ℝ) * ((2 * u + 24 : ℕ) : ℝ) := by
        dsimp only [num]; rw [Nat.cast_sub hnum_ge]; push_cast; ring
      rw [hnumR]
      have hne : ((2 * u + 37 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hloss_le :
        ((1415000 : ℝ) / 1000000 - ((1417223 : ℝ) / 1000000) * (((2 * u + 24 : ℕ) : ℝ) / ((2 * u + 37 : ℕ) : ℝ))) * (dm : ℝ) * W12 u ≤
        ((c * bucketHi t u : ℕ) : ℝ) / ((1000000 : ℝ) * 100000) := by
      rw [hdiff_eq]
      have h1 : ((dm : ℝ) * (num : ℝ) / ((2 * u + 37 : ℕ) : ℝ)) / 1000000 ≤ (c : ℝ) / 1000000 := by linarith
      have h2 := mul_le_mul h1 hW_hi (le_of_lt (W12_pos u)) (by positivity)
      have h3 : (c : ℝ) / 1000000 * ((bucketHi t u : ℝ) / 100000) =
          ((c * bucketHi t u : ℕ) : ℝ) / (1000000 * 100000) := by push_cast; ring
      linarith
    have hdm_elem := mul_le_mul_of_nonneg_left hWelem (Nat.cast_nonneg dm)
    linarith

private theorem bracket_minus_ge_bucket {t u : ℕ} (ht : t = 5 ∨ t = 17)
    (hlo : (if t = 5 then 71 else 201) ≤ u) (hhi : u ≤ 3546) (hu3 : u % 3 ≠ 0) :
    -((bucketLossTerm t u : ℝ) / ((1000000 : ℝ) * 100000)) ≤
      (dualMMinus 13 QMinus13 u : ℝ) * W12 ((2 * u + 3) / 3) +
      (QMinus13 ((2 * u) % 3 ^ 13) : ℝ) * W12 (2 * u) -
      (QMinus13 u : ℝ) * W12 u := by
  have ha_mem : u ∈ nonMult3Set 13 := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hu3⟩
  exact bracket_minus_ge_bucket_gen QMinus13 krasikov_minus_cert13_reflected_verified.2
    ht hlo hhi hu3 (dmMinus13Fast_eq ha_mem)

private theorem exact_term_le (dm q2 q0 w1 w2 w0 : ℕ) (W1 W2 W0 : ℝ)
    (h1 : (w1 : ℝ) / 100000 ≤ W1) (h2 : (w2 : ℝ) / 100000 ≤ W2) (h0 : W0 ≤ (w0 : ℝ) / 100000) :
    ((dm * w1 + q2 * w2 : ℕ) : ℝ) / 100000 - ((q0 * w0 : ℕ) : ℝ) / 100000 ≤
      (dm : ℝ) * W1 + (q2 : ℝ) * W2 - (q0 : ℝ) * W0 := by
  have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg dm)
  have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q2)
  have hm3 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg q0)
  push_cast; linarith

private theorem combine_margin_real (Spos Sneg Sloss : ℕ) (X1 X2 : ℝ)
    (h1 : (Spos : ℝ) / 100000 - (Sneg : ℝ) / 100000 ≤ X1)
    (h2 : -((Sloss : ℝ) / ((1000000 : ℝ) * 100000)) ≤ X2)
    (hm : Sneg * 1000000 + Sloss + 100000000000 ≤ Spos * 1000000) :
    (1 : ℝ) ≤ X1 + X2 := by
  have hmR : (Sneg : ℝ) * 1000000 + (Sloss : ℝ) + 100000000000 ≤ (Spos : ℝ) * 1000000 := by
    exact_mod_cast hm
  linarith

private theorem margin5_nat :
    sumRangeCond 5 bracketNegExact 1 70 * 1000000 +
    sumRangeCond 5 (bucketLossTerm 5) 71 3546 + 100000000000 ≤
    sumRangeCond 5 bracketPosExact 1 70 * 1000000 :=
  Nat.ble_eq.mp (by decide +kernel)

private theorem margin17_nat :
    sumRangeCond 17 bracketNegExact 1 200 * 1000000 +
    sumRangeCond 17 (bucketLossTerm 17) 201 3546 + 100000000000 ≤
    sumRangeCond 17 bracketPosExact 1 200 * 1000000 :=
  Nat.ble_eq.mp (by decide +kernel)

private theorem finite_sum_margin_gen
    (t cut : ℕ) (hcut_le : cut ≤ 3546) (hcut_pos : 1 ≤ cut)
    (cls : ℕ → ℕ) (term : ℕ → ℝ) (fPos fNeg fLoss : ℕ → ℕ)
    (hiff : ∀ u, 1 ≤ u → u ≤ 3546 → (ReachesMinusTarget t u ↔ cls u = t))
    (hexact_pt : ∀ u, 1 ≤ u → u ≤ cut → u % 3 ≠ 0 → cls u = t →
      (fPos u : ℝ) / 100000 - (fNeg u : ℝ) / 100000 ≤ term u)
    (hbucket_pt : ∀ u, cut + 1 ≤ u → u ≤ 3546 → u % 3 ≠ 0 → cls u = t →
      -((fLoss u : ℝ) / ((1000000 : ℝ) * 100000)) ≤ term u)
    (hmargin :
      (∑ u ∈ Finset.Icc 1 cut, if u % 3 ≠ 0 ∧ cls u = t then fNeg u else 0) * 1000000 +
      (∑ u ∈ Finset.Icc (cut + 1) 3546, if u % 3 ≠ 0 ∧ cls u = t then fLoss u else 0) +
      100000000000 ≤
      (∑ u ∈ Finset.Icc 1 cut, if u % 3 ≠ 0 ∧ cls u = t then fPos u else 0) * 1000000) :
    (1 : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 3546,
        if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then term u else 0 := by
  have hsplit : Finset.Icc 1 3546 = Finset.Icc 1 cut ∪ Finset.Icc (cut + 1) 3546 := by
    ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 cut) (Finset.Icc (cut + 1) 3546) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hexact :
      ((∑ u ∈ Finset.Icc 1 cut, if u % 3 ≠ 0 ∧ cls u = t then fPos u else 0 : ℕ) : ℝ) / 100000 -
      ((∑ u ∈ Finset.Icc 1 cut, if u % 3 ≠ 0 ∧ cls u = t then fNeg u else 0 : ℕ) : ℝ) / 100000 ≤
      ∑ u ∈ Finset.Icc 1 cut, if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then term u else 0 := by
    rw [Nat.cast_sum, Nat.cast_sum]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hucut⟩
    have hi := hiff u hu1 (le_trans hucut hcut_le)
    by_cases hcond : u % 3 ≠ 0 ∧ cls u = t
    · have hcond' : u % 3 ≠ 0 ∧ ReachesMinusTarget t u := ⟨hcond.1, hi.mpr hcond.2⟩
      simp [hcond, hcond']
      linarith [hexact_pt u hu1 hucut hcond.1 hcond.2]
    · have hcond' : ¬ (u % 3 ≠ 0 ∧ ReachesMinusTarget t u) := fun ⟨h1, h2⟩ => hcond ⟨h1, hi.mp h2⟩
      simp only [hcond, hcond', ↓reduceIte]; simp
  have hbucket :
      -(((∑ u ∈ Finset.Icc (cut + 1) 3546, if u % 3 ≠ 0 ∧ cls u = t then fLoss u else 0 : ℕ) : ℝ) /
        ((1000000 : ℝ) * 100000)) ≤
      ∑ u ∈ Finset.Icc (cut + 1) 3546, if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then term u else 0 := by
    rw [Nat.cast_sum]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hulo, huhi⟩
    have hi := hiff u (by omega) huhi
    by_cases hcond : u % 3 ≠ 0 ∧ cls u = t
    · have hcond' : u % 3 ≠ 0 ∧ ReachesMinusTarget t u := ⟨hcond.1, hi.mpr hcond.2⟩
      simp [hcond, hcond']
      exact hbucket_pt u hulo huhi hcond.1 hcond.2
    · have hcond' : ¬ (u % 3 ≠ 0 ∧ ReachesMinusTarget t u) := fun ⟨h1, h2⟩ => hcond ⟨h1, hi.mp h2⟩
      simp only [hcond, hcond', ↓reduceIte]; simp
  exact combine_margin_real _ _ _ _ _ hexact hbucket hmargin

private theorem bracket_minus_exact_pt {u : ℕ} (hu : u ≤ 200) (hu3 : u % 3 ≠ 0) :
    (bracketPosExact u : ℝ) / 100000 - (bracketNegExact u : ℝ) / 100000 ≤
      (dualMMinus 13 QMinus13 (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
      (QMinus13 ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
      (QMinus13 (u % 3 ^ 13) : ℝ) * W12 u := by
  have hu_lt : u < 3 ^ 13 := by omega
  have hu_mem : u ∈ nonMult3Set 13 := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨hu_lt, hu3⟩
  rw [Nat.mod_eq_of_lt hu_lt]
  unfold bracketPosExact bracketNegExact
  rw [dmMinus13Fast_eq hu_mem, qMinus13Fast_eq, qMinus13Fast_eq,
    show (1594323 : ℕ) = 3 ^ 13 by decide]
  exact exact_term_le
    (dualMMinus 13 QMinus13 u) (QMinus13 ((2 * u) % 3 ^ 13)) (QMinus13 u)
    (loW12_list.getD ((2 * u + 3) / 3) 0) (loW12_list.getD (2 * u) 0) (hiW12_list.getD u 0)
    (W12 ((2 * u + 3) / 3)) (W12 (2 * u)) (W12 u)
    (loW12_valid ((2 * u + 3) / 3) (by omega))
    (loW12_valid (2 * u) (by omega))
    (hiW12_valid u (by omega))

private theorem finite_sum_margin_verified (t cut : ℕ)
    (ht : (t = 5 ∧ cut = 70) ∨ (t = 17 ∧ cut = 200)) :
    (1 : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 3546,
        if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
          (dualMMinus 13 QMinus13 (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
          (QMinus13 ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
          (QMinus13 (u % 3 ^ 13) : ℝ) * W12 u
        else 0 := by
  have ht517 : t = 5 ∨ t = 17 := by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  refine finite_sum_margin_gen t cut
    (by rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    classifyMinus
    (fun u =>
      (dualMMinus 13 QMinus13 (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
      (QMinus13 ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
      (QMinus13 (u % 3 ^ 13) : ℝ) * W12 u)
    bracketPosExact bracketNegExact (bucketLossTerm t)
    (fun u h1 h2 => reachesMinus_iff_classify ht517 h1 h2)
    (fun u _ hucut hu3 _ => bracket_minus_exact_pt (by rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hu3)
    (fun u hulo huhi hu3 _ => by
      have hu_lt : u < 3 ^ 13 := by omega
      rw [Nat.mod_eq_of_lt hu_lt]
      exact bracket_minus_ge_bucket ht517 (by rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega) huhi hu3)
    ?_
  rw [← sumRangeCond_eq, ← sumRangeCond_eq, ← sumRangeCond_eq]
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (70 : ℕ) + 1 = 71 by rfl]; exact margin5_nat
  · rw [show (200 : ℕ) + 1 = 201 by rfl]; exact margin17_nat

private theorem abel_sum_monotone'' (N : ℕ) (W f : ℕ → ℝ) (hf0 : f 0 = 0)
    (g : ℕ → ℕ) (ginv : ℕ → ℕ)
    (hgN : ∀ x ∈ Finset.Icc 1 N, g x ≤ g N)
    (hgal : ∀ u ∈ Finset.Icc 1 (g N), 1 ≤ ginv u ∧ ginv u ≤ N ∧
      ∀ x ∈ Finset.Icc 1 N, u ≤ g x ↔ ginv u ≤ x) :
    ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
      (∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * W (ginv u)) - W (N + 1) * f (g N) := by
  have htele : ∀ m : ℕ, f m = ∑ u ∈ Finset.Icc 1 m, (f u - f (u - 1)) := by
    intro m
    induction m with
    | zero => simp [hf0]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel, ← ih]; ring
  have h1 :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
        ∑ x ∈ Finset.Icc 1 N, ∑ u ∈ Finset.Icc 1 (g N),
          if u ≤ g x then (W x - W (x + 1)) * (f u - f (u - 1)) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [htele (g x), Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (g N)).filter (fun u => u ≤ g x) = Finset.Icc 1 (g x) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hgN x hx; omega
    rw [hfilt]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ u ∈ Finset.Icc 1 (g N), ∑ x ∈ Finset.Icc 1 N,
          (if u ≤ g x then (W x - W (x + 1)) * (f u - f (u - 1)) else 0) =
      ∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * (W (ginv u) - W (N + 1)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases hgal u hu with ⟨hlo, hhi, hiff⟩
    have hcongr :
        ∑ x ∈ Finset.Icc 1 N, (if u ≤ g x then (W x - W (x + 1)) * (f u - f (u - 1)) else 0) =
        ∑ x ∈ Finset.Icc (ginv u) N, (W x - W (x + 1)) * (f u - f (u - 1)) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun x => u ≤ g x) = Finset.Icc (ginv u) N := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hx, hug⟩; exact ⟨(hiff x (Finset.mem_Icc.mpr hx)).mp hug, hx.2⟩
        · rintro ⟨hgx, hxN⟩
          have hxI : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hxN⟩
          exact ⟨⟨by omega, hxN⟩, (hiff x hxI).mpr hgx⟩
      rw [hfilt]
    rw [hcongr, ← Finset.sum_mul]
    have hWtele : ∀ a b : ℕ, a ≤ b → ∑ x ∈ Finset.Icc a b, (W x - W (x + 1)) = W a - W (b + 1) := by
      intro a b hab
      induction b with
      | zero => have ha0 : a = 0 := by omega
                subst ha0; simp
      | succ b ih =>
        by_cases hlt : a ≤ b
        · have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnm, ih hlt]; ring
        · have ha : a = b + 1 := by omega
          subst ha; simp
    rw [hWtele (ginv u) N hhi]; ring
  rw [h2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← htele (g N)]
  ring

private theorem reachMinus_power_lower_basin_gen (Q : ℕ → ℕ)
    (hQmax : ∀ a ∈ nonMult3Set 13, Q a ≤ 260000)
    (hcert : ∀ a ∈ nonMult3Set 13, 1000000 * Q a + 100008 ≤ 1415000 * dualMMinus 13 Q a + 550952 * Q ((2 * a) % 3 ^ 13))
    {t : ℕ} (ht517 : t = 5 ∨ t = 17)
    (hmargin : (1 : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 3546,
        if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
          (dualMMinus 13 Q (u % 3 ^ 13) : ℝ) * W12 ((2 * u + 3) / 3) +
          (Q ((2 * (u % 3 ^ 13)) % 3 ^ 13) : ℝ) * W12 (2 * u) -
          (Q (u % 3 ^ 13) : ℝ) * W12 u
        else 0) :
    ∀ N : ℕ, 7094 ≤ N →
      (1 : ℝ) ≤ (260000 : ℝ) * W12 (N / 2) * (nonMult3ReachMinusCount t 13 N : ℝ) := by
  intro N hN
  set M := 3 ^ 13
  -- Step 1: Weighted sum of `krasikov_minus_dual_weighted_ineq` over `x ∈ Icc 1 N`
  have hW_step :
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
        ((∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (x / 2) : ℝ))) ≤
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
        (∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a x : ℝ)) := by
    apply Finset.sum_le_sum; intro x _
    have hnn : 0 ≤ W12 x - W12 (x + 1) := sub_nonneg.mpr (W12_anti (Nat.le_succ x))
    have hineq :
        (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (x / 2) : ℝ)) ≤
        ∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a x : ℝ) := by
      exact_mod_cast krasikov_minus_dual_weighted_ineq ht517 13 (by decide) Q x
    exact mul_le_mul_of_nonneg_left hineq hnn
  -- Step 2: Abel identities for `(3*x - 1)/2`, `x/2`, and `x`
  have habel_1 : ∀ a ∈ nonMult3Set 13,
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 ((3 * N - 1) / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3)) -
        W12 (N + 1) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W12 (fun m => (allReachMinus t M a m : ℝ))
      (by simp [allReachMinus_zero]) (fun x => (3 * x - 1) / 2) (fun u => (2 * u + 3) / 3) ?_ ?_
    · intro x hx; have := (Finset.mem_Icc.mp hx).2; omega
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      exact ⟨by omega, by omega, fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega⟩
  have habel_2 : ∀ a ∈ nonMult3Set 13,
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a (x / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 (2 * u)) -
        W12 (N + 1) * (allReachMinus t M a (N / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W12 (fun m => (allReachMinus t M a m : ℝ))
      (by simp [allReachMinus_zero]) (fun x => x / 2) (fun u => 2 * u) ?_ ?_
    · intro x hx; have := (Finset.mem_Icc.mp hx).2; omega
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      exact ⟨by omega, by omega, fun x _ => by omega⟩
  have habel_0 : ∀ a ∈ nonMult3Set 13,
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a x : ℝ) =
        (∑ u ∈ Finset.Icc 1 N,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) -
        W12 (N + 1) * (allReachMinus t M a N : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W12 (fun m => (allReachMinus t M a m : ℝ))
      (by simp [allReachMinus_zero]) (fun x => x) (fun u => u)
      (fun _ hx => (Finset.mem_Icc.mp hx).2)
      (fun u hu => let ⟨h1, h2⟩ := Finset.mem_Icc.mp hu; ⟨h1, h2, fun _ _ => Iff.rfl⟩)
  -- Swap sums & apply Abel + favorable boundary sign + drop nonnegative tail `(N/2, (3N-1)/2]`
  have hLHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
        ((∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (x / 2) : ℝ))) =
      (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((3 * N - 1) / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3)) +
      (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 (2 * u)) -
      W12 (N + 1) *
        ((∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (N / 2) : ℝ))) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
          ((∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ)) +
           (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (x / 2) : ℝ))) =
        (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a ((3 * x - 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a (x / 2) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 := Finset.sum_congr rfl (fun a ha => congrArg ((dualMMinus 13 Q a : ℝ) * ·) (habel_1 a ha))
    have h2 := Finset.sum_congr rfl (fun a ha => congrArg ((Q ((2 * a) % M) : ℝ) * ·) (habel_2 a ha))
    rw [h1, h2]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have ha1 : ∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (W12 (N + 1) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ)) =
        W12 (N + 1) * ∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have ha2 : ∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (W12 (N + 1) * (allReachMinus t M a (N / 2) : ℝ)) =
        W12 (N + 1) * ∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (N / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ha1, ha2]; ring
  have hRHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
        (∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a x : ℝ)) =
      (∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 N,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) -
      W12 (N + 1) * (∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a N : ℝ)) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) *
          (∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a x : ℝ)) =
        ∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W12 x - W12 (x + 1)) * (allReachMinus t M a x : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h0 := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (habel_0 a ha))
    rw [h0]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    apply congrArg₂ (· - ·) rfl
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hbdry :
      W12 (N + 1) *
        ((∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (N / 2) : ℝ))) ≤
      W12 (N + 1) * (∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a N : ℝ)) := by
    have hineqN :
        (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) * (allReachMinus t M a ((3 * N - 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) * (allReachMinus t M a (N / 2) : ℝ)) ≤
        ∑ a ∈ nonMult3Set 13, (Q a : ℝ) * (allReachMinus t M a N : ℝ) := by
      exact_mod_cast krasikov_minus_dual_weighted_ineq ht517 13 (by decide) Q N
    exact mul_le_mul_of_nonneg_left hineqN (le_of_lt (W12_pos (N + 1)))
  have hdrop :
      ∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3) ≤
      ∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((3 * N - 1) / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3) := by
    apply Finset.sum_le_sum; intro a _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · intro u _ _; exact mul_nonneg (allReachMinus_diff_nonneg t M a u) (le_of_lt (W12_pos _))
  have hsplit_RHS : ∀ a ∈ nonMult3Set 13,
      ∑ u ∈ Finset.Icc 1 N, ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u =
        (∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) +
        (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) := by
    intro a _
    have hu : Finset.Icc 1 (N / 2) ∪ Finset.Icc (N / 2 + 1) N = Finset.Icc 1 N := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Icc (N / 2 + 1) N) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hu, Finset.sum_union hd]
  have hbulk_le_tail :
      ∑ u ∈ Finset.Icc 1 (N / 2),
        (if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
          (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
          (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
          (Q (u % M) : ℝ) * W12 u
        else 0) ≤
      ∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u := by
    rw [hLHS_rw, hRHS_rw] at hW_step
    have hmain :
        ∑ a ∈ nonMult3Set 13, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) *
            ((dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) +
             (Q ((2 * a) % M) : ℝ) * W12 (2 * u) -
             (Q a : ℝ) * W12 u) ≤
        ∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
          ∑ u ∈ Finset.Icc (N / 2 + 1) N,
            ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u := by
      have h1 :
          (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
            ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3)) +
          (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) *
            ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 (2 * u)) ≤
          ∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
            ((∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) +
             (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u)) := by
        have := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (hsplit_RHS a ha))
        rw [← this]; linarith
      simp_rw [mul_add, Finset.sum_add_distrib] at h1
      have hrew :
          ∑ a ∈ nonMult3Set 13, ∑ u ∈ Finset.Icc 1 (N / 2),
            ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) *
              ((dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) +
               (Q ((2 * a) % M) : ℝ) * W12 (2 * u) -
               (Q a : ℝ) * W12 u) =
          (∑ a ∈ nonMult3Set 13, (dualMMinus 13 Q a : ℝ) *
            ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 ((2 * u + 3) / 3)) +
          (∑ a ∈ nonMult3Set 13, (Q ((2 * a) % M) : ℝ) *
            ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 (2 * u)) -
          (∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
            ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [Finset.sum_comm] at hmain
    have hlhs_eq :
        ∑ u ∈ Finset.Icc 1 (N / 2), ∑ a ∈ nonMult3Set 13,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) *
            ((dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) +
             (Q ((2 * a) % M) : ℝ) * W12 (2 * u) -
             (Q a : ℝ) * W12 u) =
        ∑ u ∈ Finset.Icc 1 (N / 2),
          if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
            (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
            (Q (u % M) : ℝ) * W12 u
          else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hterm : ∀ a ∈ nonMult3Set 13,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) *
            ((dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) +
             (Q ((2 * a) % M) : ℝ) * W12 (2 * u) -
             (Q a : ℝ) * W12 u) =
          if u % M = a ∧ ReachesMinusTarget t u then
            (dualMMinus 13 Q a : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * a) % M) : ℝ) * W12 (2 * u) -
            (Q a : ℝ) * W12 u
          else 0 := by
        intro a _
        rw [allReachMinus_succ_sub t M a u hu1]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hc : u % 3 ≠ 0 ∧ ReachesMinusTarget t u
      · rw [show (if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
            (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
            (Q (u % M) : ℝ) * W12 u else 0) =
            (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
            (Q (u % M) : ℝ) * W12 u from by split_ifs; rfl]
        have hmem : u % M ∈ nonMult3Set 13 := by
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hm : (u % M) % 3 = u % 3 := by
            rw [show M = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
          exact ⟨Nat.mod_lt _ (by decide), by omega⟩
        rw [Finset.sum_eq_single (u % M)]
        · split_ifs with h
          · rfl
          · exact False.elim (h ⟨rfl, hc.2⟩)
        · intro a _ hne
          split_ifs with h
          · exact False.elim (hne h.1.symm)
          · rfl
        · intro hnm; exact False.elim (hnm hmem)
      · rw [show (if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
            (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
            (Q (u % M) : ℝ) * W12 u else 0) = 0 from by split_ifs; rfl]
        apply Finset.sum_eq_zero; intro a ha
        split_ifs with h
        · exfalso
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
          have hm : (u % M) % 3 = u % 3 := by
            rw [show M = 3 * 3 ^ 12 by decide]; exact Nat.mod_mul_right_mod _ _ _
          exact hc ⟨by omega, h.2⟩
        · rfl
    rwa [hlhs_eq] at hmain
  -- Step 3: Lower bound LHS bulk by `1` (split at `3546`, tail `≥ 0` by `bracket_minus_ge_zero_tail_gen`)
  have hLHS_ge1 :
      (1 : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 (N / 2),
          if u % 3 ≠ 0 ∧ ReachesMinusTarget t u then
            (dualMMinus 13 Q (u % M) : ℝ) * W12 ((2 * u + 3) / 3) +
            (Q ((2 * (u % M)) % M) : ℝ) * W12 (2 * u) -
            (Q (u % M) : ℝ) * W12 u
          else 0 := by
    have hsub : Finset.Icc 1 3546 ⊆ Finset.Icc 1 (N / 2) := by
      intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    refine le_trans hmargin (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    intro u _ hnot
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    split_ifs with hc
    · exact bracket_minus_ge_zero_tail_gen Q hcert (by omega) hc.1
    · exact le_refl 0
  -- Step 4: Upper bound RHS tail by `260000 * W12 (N / 2) * nonMult3ReachMinusCount t 13 N`
  have hRHS_le :
      ∑ a ∈ nonMult3Set 13, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u ≤
      (260000 : ℝ) * W12 (N / 2) * (nonMult3ReachMinusCount t 13 N : ℝ) := by
    unfold nonMult3ReachMinusCount; rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a ha
    have hQa : (Q a : ℝ) ≤ 260000 := by exact_mod_cast hQmax a ha
    have hinner :
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u ≤
        W12 (N / 2) * (allReachMinus t M a N : ℝ) := by
      have h1 :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N,
            ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 u ≤
          ∑ u ∈ Finset.Icc (N / 2 + 1) N,
            ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) * W12 (N / 2) := by
        apply Finset.sum_le_sum; intro u hu
        have hu_ge : N / 2 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
        exact mul_le_mul_of_nonneg_left (W12_anti hu_ge) (allReachMinus_diff_nonneg t M a u)
      have htele :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) =
          (allReachMinus t M a N : ℝ) - (allReachMinus t M a (N / 2) : ℝ) := by
        have hgo : ∀ m : ℕ, N / 2 ≤ m →
            ∑ u ∈ Finset.Icc (N / 2 + 1) m, ((allReachMinus t M a u : ℝ) - (allReachMinus t M a (u - 1) : ℝ)) =
            (allReachMinus t M a m : ℝ) - (allReachMinus t M a (N / 2) : ℝ) := by
          intro m hm
          induction m with
          | zero => have : N / 2 = 0 := by omega
                    rw [this]; simp
          | succ m ih =>
            by_cases hlt : N / 2 ≤ m
            · have hIcc : Finset.Icc (N / 2 + 1) (m + 1) = insert (m + 1) (Finset.Icc (N / 2 + 1) m) := by
                ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnm : m + 1 ∉ Finset.Icc (N / 2 + 1) m := by simp only [Finset.mem_Icc]; omega
              rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel, ih hlt]; ring
            · have : N / 2 = m + 1 := by omega
              rw [this]; simp
        exact hgo N (by omega)
      rw [← Finset.sum_mul, htele] at h1
      have hnn : 0 ≤ (allReachMinus t M a (N / 2) : ℝ) := Nat.cast_nonneg _
      have hWpos : 0 ≤ W12 (N / 2) := le_of_lt (W12_pos _)
      have hsub : ((allReachMinus t M a N : ℝ) - (allReachMinus t M a (N / 2) : ℝ)) * W12 (N / 2) ≤
          W12 (N / 2) * (allReachMinus t M a N : ℝ) := by
        rw [sub_mul, mul_comm (W12 (N / 2))]; linarith [mul_nonneg hnn hWpos]
      exact le_trans h1 hsub
    have hmul := mul_le_mul hQa hinner
      (Finset.sum_nonneg fun u _ => mul_nonneg (allReachMinus_diff_nonneg t M a u) (le_of_lt (W12_pos _)))
      (by norm_num)
    linarith
  exact le_trans hLHS_ge1 (le_trans hbulk_le_tail hRHS_le)

private theorem reachMinus_power_lower_basin {t cut : ℕ}
    (ht : (t = 5 ∧ cut = 70) ∨ (t = 17 ∧ cut = 200)) :
    ∀ N : ℕ, 7094 ≤ N →
      (1 : ℝ) ≤ (260000 : ℝ) * W12 (N / 2) * (nonMult3ReachMinusCount t 13 N : ℝ) :=
  reachMinus_power_lower_basin_gen QMinus13
    krasikov_minus_cert13_reflected_verified.1
    krasikov_minus_cert13_reflected_verified.2
    (by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto)
    (finite_sum_margin_verified t cut ht)

private theorem nonMult3ReachMinusCount_le_target (t k N : ℕ) :
    nonMult3ReachMinusCount t k N ≤ reachMinusTargetCount t N := by
  classical
  unfold nonMult3ReachMinusCount reachMinusTargetCount
  simp_rw [allReachMinus_eq_card]
  set S : ℕ → Finset ℕ := fun a =>
    (Finset.Icc 1 N).filter (fun n => n % 3 ^ k = a ∧ ReachesMinusTarget t n)
  have hpw : (nonMult3Set k : Set ℕ).PairwiseDisjoint S := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [S, Finset.mem_filter] at h1 h2; exact hne (by omega)
  rw [← Finset.card_biUnion hpw]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_biUnion, S, Finset.mem_filter] at hn ⊢
  rcases hn with ⟨_, _, hI, _, hR⟩
  exact ⟨hI, hR⟩

private theorem reachMinus_target_power_of_margin {t cut : ℕ}
    (ht : (t = 5 ∧ cut = 70) ∨ (t = 17 ∧ cut = 200)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ t → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount t N : ℝ) := by
  set α : ℝ := (43 : ℝ) / 50
  have hα_pos : 0 < α := by positivity
  set c : ℝ := min ((1 : ℝ) / ((260000 : ℝ) * (2 : ℝ) ^ α)) ((1 : ℝ) / (7094 : ℝ) ^ α)
  refine ⟨c, lt_min (by positivity) (by positivity), ?_⟩
  intro N hN
  by_cases hbig : 7094 ≤ N
  · have h1 := reachMinus_power_lower_basin ht N hbig
    have hcnt : (nonMult3ReachMinusCount t 13 N : ℝ) ≤ (reachMinusTargetCount t N : ℝ) := by
      exact_mod_cast nonMult3ReachMinusCount_le_target t 13 N
    -- `W12 (N / 2) = (N / 2 + 12)^(-α) ≥ (2 * N)^(-α)`? No, we need an UPPER bound on `W12 (N / 2)`!
    -- For `N ≥ 7094`, `N / 2 + 12 ≥ N / 2`, so `W12 (N / 2) ≤ (N / 2)^(-α) = 2^α * N^(-α)`!
    have hW_le : W12 (N / 2) ≤ (2 : ℝ) ^ α * (N : ℝ) ^ (-α) := by
      unfold W12
      have hge : (N : ℝ) / 2 ≤ ((N / 2 : ℕ) : ℝ) + 12 := by
        have hnat : N ≤ 2 * (N / 2) + 24 := by omega
        have hR : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 24 := by exact_mod_cast hnat
        linarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hNpos)]
      have hdiv : ((N : ℝ) / 2) ^ (-α) = (2 : ℝ) ^ α * ((N : ℝ) ^ α)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (le_of_lt hNpos) (by norm_num),
          inv_div, div_eq_mul_inv]
      rw [← hdiv, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hge (le_of_lt hα_pos))
    have h2 : (1 : ℝ) ≤ (260000 : ℝ) * ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) * (reachMinusTargetCount t N : ℝ) := by
      calc (1 : ℝ) ≤ (260000 : ℝ) * W12 (N / 2) * (nonMult3ReachMinusCount t 13 N : ℝ) := h1
        _ ≤ (260000 : ℝ) * ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) * (reachMinusTargetCount t N : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW_le (by norm_num)) hcnt (Nat.cast_nonneg _) (by positivity)
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ α := by
      have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    have hcancel : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
    have h3 : ((1 : ℝ) / ((260000 : ℝ) * (2 : ℝ) ^ α)) * (N : ℝ) ^ α ≤ (reachMinusTargetCount t N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hNpow_pos)
      have hrew : (260000 : ℝ) * ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) * (reachMinusTargetCount t N : ℝ) * (N : ℝ) ^ α =
          ((260000 : ℝ) * (2 : ℝ) ^ α) * (reachMinusTargetCount t N : ℝ) * ((N : ℝ) ^ (-α) * (N : ℝ) ^ α) := by ring
      rw [hrew, hcancel, mul_one] at hmul
      have hden_pos : (0 : ℝ) < (260000 : ℝ) * (2 : ℝ) ^ α := by positivity
      have := (div_le_iff₀ hden_pos).mpr (by linarith : (N : ℝ) ^ α ≤ (reachMinusTargetCount t N : ℝ) * ((260000 : ℝ) * (2 : ℝ) ^ α))
      simpa only [one_div_mul_eq_div] using this
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hNpow_pos)) h3
  · have hN_le : (N : ℝ) ≤ 7094 := by exact_mod_cast (show N ≤ 7094 by omega)
    have hpow : (N : ℝ) ^ α ≤ (7094 : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (le_of_lt hα_pos)
    have h1 : 1 ≤ reachMinusTargetCount t N := by
      classical
      unfold reachMinusTargetCount
      apply Finset.card_pos.mpr
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hN⟩, ⟨0, rfl⟩⟩⟩
      rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have h1R : (1 : ℝ) ≤ (reachMinusTargetCount t N : ℝ) := by exact_mod_cast h1
    calc c * (N : ℝ) ^ α ≤ ((1 : ℝ) / (7094 : ℝ) ^ α) * (7094 : ℝ) ^ α :=
          mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
      _ = 1 := by have hne : (7094 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity); field_simp
      _ ≤ (reachMinusTargetCount t N : ℝ) := h1R

/-- **Pure Nontrivial-Cycle Mirror Barrier (`basin{5}` on `3n - 1` at `α = 43 / 50 = 0.86`):**
proves directly on `iterMinus` that the pure nontrivial cycle basin of `5` (`5 → 14 → 7 → 20 → 10 → 5`)
is completely disjoint from `basin{1}` AND individually has size `≥ c · N^(43/50)` for every `N ≥ 5`. -/
theorem krasikov_lagarias_minus_basin5_86 :
    (∀ n, ReachesMinusTarget 5 n → ¬ ReachesMinusTarget 1 n) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 5 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 5 N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 5 → N ^ 43 ≤ C * (reachMinusTargetCount 5 N) ^ 50) := by
  have h5 := reachMinus_target_power_of_margin (Or.inl ⟨rfl, rfl⟩)
  exact ⟨fun _ h => reachesMinus_5_not_1 h, h5, nat_power_lower_of_real'' (by decide) h5⟩

/-- **Pure Nontrivial-Cycle Mirror Barrier (`basin{17}` on `3n - 1` at `α = 43 / 50 = 0.86`):**
proves directly on `iterMinus` that the pure nontrivial 18-cycle basin of `17` is completely disjoint
from both `basin{1}` and `basin{5}`, AND individually has size `≥ c · N^(43/50)` for every `N ≥ 17`. -/
theorem krasikov_lagarias_minus_basin17_86 :
    (∀ n, ReachesMinusTarget 17 n → ¬ ReachesMinusTarget 1 n ∧ ¬ ReachesMinusTarget 5 n) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 17 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 17 N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 17 → N ^ 43 ≤ C * (reachMinusTargetCount 17 N) ^ 50) := by
  have h17 := reachMinus_target_power_of_margin (Or.inr ⟨rfl, rfl⟩)
  exact ⟨fun _ h => ⟨reachesMinus_17_not_1 h, reachesMinus_17_not_5 h⟩, h17, nat_power_lower_of_real'' (by decide) h17⟩

/-- **`3n - 1` Finite-Basins Union Mirror Barrier (`{1, 5, 17}` at `α = 43 / 50 = 0.86`):**
proves directly on `iterMinus` that the finite-basin union `{1, 5, 17}` satisfies the EXACT SAME
`0.86` power-law lower bound for all `N ≥ 1`, formally sealing `0.86` reach-1 power laws as sign-blind
to nontrivial cycles. -/
theorem krasikov_lagarias_minus_finite_basins_86 :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusFiniteBasinsCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 43 ≤ C * (reachMinusFiniteBasinsCount N) ^ 50) := by
  rcases krasikov_lagarias_minus_basin5_86.2.1 with ⟨c5, hc5, h5⟩
  set α : ℝ := (43 : ℝ) / 50
  set c : ℝ := min c5 ((1 : ℝ) / (4 : ℝ) ^ α)
  have hc : 0 < c := lt_min hc5 (by positivity)
  have hreal : ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ α ≤ (reachMinusFiniteBasinsCount N : ℝ) := by
    intro N hN
    by_cases hN5 : 5 ≤ N
    · have hle : reachMinusTargetCount 5 N ≤ reachMinusFiniteBasinsCount N := by
        classical
        unfold reachMinusTargetCount reachMinusFiniteBasinsCount
        apply Finset.card_le_card; intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, Or.inr (Or.inl hn.2)⟩
      calc c * (N : ℝ) ^ α ≤ c5 * (N : ℝ) ^ α := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (reachMinusTargetCount 5 N : ℝ) := h5 N hN5
        _ ≤ (reachMinusFiniteBasinsCount N : ℝ) := by exact_mod_cast hle
    · have h1 : 1 ≤ reachMinusFiniteBasinsCount N := by
        classical
        unfold reachMinusFiniteBasinsCount
        apply Finset.card_pos.mpr
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩, Or.inl ⟨0, rfl⟩⟩⟩
      have hpow : (N : ℝ) ^ α ≤ (4 : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast (show N ≤ 4 by omega)) (by positivity)
      calc c * (N : ℝ) ^ α ≤ ((1 : ℝ) / (4 : ℝ) ^ α) * (4 : ℝ) ^ α :=
            mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
        _ = 1 := by have hne : (4 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity); field_simp
        _ ≤ (reachMinusFiniteBasinsCount N : ℝ) := by exact_mod_cast h1
  exact ⟨⟨c, hc, hreal⟩, nat_power_lower_of_real'' (by decide) ⟨c, hc, hreal⟩⟩

end ThreeNMinusOneMirrorBarrier


/-! ## Section 4: Pillar 3B — `5n + 1` Quantitative LP Separation, Universal `< 163 / 250 = 0.652` Ceiling & Comparative Barrier -/

section FiveNPlusOneSeparation

open scoped Classical

/-- One step of the `5n + 1` map (`n / 2` if even, `5n + 1` if odd). -/
def step5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

/-- `k`-fold iteration of `step5`. -/
def iter5 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iter5 k (step5 n)

/-- `n` reaches `1` under `step5`. -/
def ReachesOne5 (n : ℕ) : Prop :=
  ∃ k : ℕ, iter5 k n = 1

/-- Count of `n ∈ [1, N]` reaching `1` under `5n + 1`. -/
noncomputable def reachOne5Count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ReachesOne5 n)).card

/-- Count of odd `n ∈ [1, N]` reaching `1` under `5n + 1`. -/
noncomputable def reachOne5OddCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ ReachesOne5 n)).card

/-- Odd elements of `[1, N]` with `n % M = r` reaching `1` under `5n + 1`. -/
noncomputable def oddReach5 (M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesOne5 n)).card

/-- Even elements of `[1, N]` with `n % M = r` reaching `1` under `5n + 1`. -/
noncomputable def evenReach5 (M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesOne5 n)).card

/-- All elements of `[1, N]` with `n % M = r` reaching `1` under `5n + 1`. -/
noncomputable def allReach5 (M r N : ℕ) : ℕ :=
  oddReach5 M r N + evenReach5 M r N

/-- Residue classes `a < 5^k` not divisible by `5`. -/
def nonMult5Set (k : ℕ) : Finset ℕ :=
  (Finset.range (5 ^ k)).filter (fun a => a % 5 ≠ 0)

/-- Sum of `allReach5 (5^k) a N` over `a ∈ nonMult5Set k`. -/
noncomputable def nonMult5ReachCount (k N : ℕ) : ℕ :=
  ∑ a ∈ nonMult5Set k, allReach5 (5 ^ k) a N

/-- Modular inverse of `2` modulo `5^k`: `(5^k + 1) / 2`. -/
def inv2Step5 (k : ℕ) : ℕ := (5 ^ k + 1) / 2

/-- Five-lift minimum for the `5^k` Krasikov–Lagarias LP. -/
def dualMin5 (k : ℕ) (Q : ℕ → ℕ) (r : ℕ) : ℕ :=
  let M1 := 5 ^ (k - 1)
  min (Q r) (min (Q (r + M1)) (min (Q (r + 2 * M1)) (min (Q (r + 3 * M1)) (Q (r + 4 * M1)))))

/-- Active `5n + 1` odd-branching coefficient `dualM5 k Q a`. -/
def dualM5 (k : ℕ) (Q : ℕ → ℕ) (a : ℕ) : ℕ :=
  let ta := (2 * a) % 5 ^ k
  if ta % 5 = 1 ∧ ((ta - 1) / 5) % 5 ≠ 0 then
    dualMin5 k Q ((ta - 1) / 5)
  else 0

/-- Existence of a valid `5^k` Krasikov–Lagarias dual certificate at real exponent `α` for `5n + 1`. -/
def HasKrasikov5DualCert (k : ℕ) (α : ℝ) : Prop :=
  ∃ (Q : ℕ → ℕ) (D A B E : ℕ),
    0 < D ∧ 0 < E ∧
    (A : ℝ) / (D : ℝ) ≤ ((5 : ℝ) / 2) ^ α ∧
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
    ∀ a ∈ nonMult5Set k, D * Q a + E ≤ A * dualM5 k Q a + B * Q ((2 * a) % 5 ^ k)

private theorem five_pow_odd (k : ℕ) : 5 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem two_mul_inv2Step5 (k : ℕ) : 2 * inv2Step5 k = 5 ^ k + 1 := by
  unfold inv2Step5; have := five_pow_odd k; omega

private theorem two_mul_inv2Step5_mod (k n : ℕ) :
    (2 * (inv2Step5 k * n % 5 ^ k)) % 5 ^ k = n % 5 ^ k := by
  have h1 : 2 * (inv2Step5 k * n % 5 ^ k) ≡ 2 * (inv2Step5 k * n) [MOD 5 ^ k] :=
    Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
  have h2 : 2 * (inv2Step5 k * n) = 5 ^ k * n + n := by
    have := two_mul_inv2Step5 k
    calc 2 * (inv2Step5 k * n) = (2 * inv2Step5 k) * n := by ring
      _ = (5 ^ k + 1) * n := by rw [this]
      _ = 5 ^ k * n + n := by ring
  change (2 * (inv2Step5 k * n % 5 ^ k)) % 5 ^ k = n % 5 ^ k
  rw [show (2 * (inv2Step5 k * n % 5 ^ k)) % 5 ^ k = (2 * (inv2Step5 k * n)) % 5 ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem inv2Step5_mul_two_mod (k n : ℕ) :
    (inv2Step5 k * ((2 * n) % 5 ^ k)) % 5 ^ k = n % 5 ^ k := by
  have h1 : inv2Step5 k * ((2 * n) % 5 ^ k) ≡ inv2Step5 k * (2 * n) [MOD 5 ^ k] :=
    Nat.ModEq.mul_left (inv2Step5 k) (Nat.mod_modEq _ _)
  have h2 : inv2Step5 k * (2 * n) = 5 ^ k * n + n := by
    have := two_mul_inv2Step5 k
    calc inv2Step5 k * (2 * n) = (2 * inv2Step5 k) * n := by ring
      _ = (5 ^ k + 1) * n := by rw [this]
      _ = 5 ^ k * n + n := by ring
  rw [show (inv2Step5 k * ((2 * n) % 5 ^ k)) % 5 ^ k = (inv2Step5 k * (2 * n)) % 5 ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem reachesOne5_step_iff (n : ℕ) :
    ReachesOne5 n ↔ ReachesOne5 (step5 n) := by
  by_cases h1 : n = 1
  · subst h1
    constructor
    · intro _; exact ⟨6, by decide⟩
    · intro _; exact ⟨0, rfl⟩
  · constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim (h1 hk)
      | succ k' => exact ⟨k', hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩

private theorem reachesOne5_even_iff (n : ℕ) : ReachesOne5 (2 * n) ↔ ReachesOne5 n := by
  rw [reachesOne5_step_iff (2 * n)]; unfold step5; simp

private theorem reachesOne5_odd_iff {n : ℕ} (ho : n % 2 = 1) : ReachesOne5 (5 * n + 1) ↔ ReachesOne5 n := by
  rw [reachesOne5_step_iff n]; unfold step5; simp [ho]

private theorem allReach5_eq_card (M r N : ℕ) :
    allReach5 M r N = ((Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesOne5 n)).card := by
  classical
  unfold allReach5 oddReach5 evenReach5
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesOne5 n)
  set S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesOne5 n)
  set S := (Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesOne5 n)
  have hd : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]; intro n h1 h0; simp only [S1, S0, Finset.mem_filter] at h1 h0; omega
  have hu : S1 ∪ S0 = S := by
    ext n; simp only [S1, S0, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, _, hm, hR⟩ | ⟨hI, _, hm, hR⟩) <;> exact ⟨hI, hm, hR⟩
    · rintro ⟨hI, hm, hR⟩
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact Or.inr ⟨hI, h0, hm, hR⟩
      · exact Or.inl ⟨hI, h1, hm, hR⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem allReach5_zero (M r : ℕ) : allReach5 M r 0 = 0 := by
  classical rw [allReach5_eq_card]; simp

private theorem allReach5_succ_sub (M r u : ℕ) (hu : 1 ≤ u) :
    (allReach5 M r u : ℝ) - (allReach5 M r (u - 1) : ℝ) =
      if u % M = r ∧ ReachesOne5 u then 1 else 0 := by
  classical
  rw [allReach5_eq_card, allReach5_eq_card]
  have hIcc : Finset.Icc 1 u = insert u (Finset.Icc 1 (u - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : u ∉ Finset.Icc 1 (u - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · have hnm : u ∉ (Finset.Icc 1 (u - 1)).filter (fun n => n % M = r ∧ ReachesOne5 n) :=
      fun hm => hnotmem (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnm]; push_cast; ring
  · ring

private theorem allReach5_diff_nonneg (M r u : ℕ) :
    0 ≤ (allReach5 M r u : ℝ) - (allReach5 M r (u - 1) : ℝ) := by
  cases u with
  | zero => simp [allReach5_zero]
  | succ u' => rw [allReach5_succ_sub M r (u' + 1) (Nat.succ_pos _)]; split_ifs <;> norm_num

/-- **Exact `5^k` Even-Doubling Difference Identity on `5n + 1`:**
`evenReach5 (5^k) ((2 * a) % 5^k) N = allReach5 (5^k) a (N / 2)`. -/
theorem krasikov5_even_doubling_eq (k a N : ℕ) (ha : a < 5 ^ k) :
    evenReach5 (5 ^ k) ((2 * a) % 5 ^ k) N = allReach5 (5 ^ k) a (N / 2) := by
  classical
  rw [allReach5_eq_card]; unfold evenReach5
  refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hm5, hR⟩
    have hm_eq : 2 * (m / 2) = m := by omega
    have hmod : (m / 2) % 5 ^ k = a := by
      have h1 : (2 * (m / 2)) % 5 ^ k = (2 * a) % 5 ^ k := by rw [hm_eq]; exact hm5
      have h2 := congrArg (fun z => (inv2Step5 k * z) % 5 ^ k) h1
      rw [inv2Step5_mul_two_mod, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha] at h2
      exact h2
    refine ⟨⟨by omega, by omega⟩, hmod, ?_⟩
    rw [← hm_eq] at hR; exact (reachesOne5_even_iff (m / 2)).mp hR
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter] at hm₁ hm₂; omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnm, hR⟩
    refine ⟨2 * n, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by omega,
      show (2 * n) % 5 ^ k = (2 * a) % 5 ^ k by
        rw [Nat.mul_mod, hnm, ← Nat.mod_eq_of_lt ha, ← Nat.mul_mod, Nat.mod_eq_of_lt ha],
      (reachesOne5_even_iff n).mpr hR⟩

/-- **Exact `5^k` Odd-Quintuple-Sum Difference Identity on `5n + 1`:**
`evenReach5 (5^k) (5 * r + 1) (5 * N + 1) = ∑_{j < 5} oddReach5 (5^k) (r + j * 5^(k-1)) N`. -/
theorem krasikov5_odd_quintuple_sum_eq (k r N : ℕ) (hk : 1 ≤ k) (hr : r < 5 ^ (k - 1)) :
    evenReach5 (5 ^ k) (5 * r + 1) (5 * N + 1) =
      ∑ j ∈ Finset.range 5, oddReach5 (5 ^ k) (r + j * 5 ^ (k - 1)) N := by
  classical
  have hpow : 5 ^ k = 5 * 5 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set M1 := 5 ^ (k - 1)
  have hM1_pos : 0 < M1 := by positivity
  unfold evenReach5 oddReach5
  set S : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % 5 ^ k = r + j * M1 ∧ ReachesOne5 n)
  set St := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M1 = r ∧ ReachesOne5 n)
  have hpw : (Finset.range 5 : Set ℕ).PairwiseDisjoint S := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [S, Finset.mem_filter] at h1 h2
    have : j₁ * M1 = j₂ * M1 := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hM1_pos this)
  have hbi : (∑ j ∈ Finset.range 5, (S j).card) = ((Finset.range 5).biUnion S).card :=
    (Finset.card_biUnion hpw).symm
  have hunion : (Finset.range 5).biUnion S = St := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, S, St, Finset.mem_filter]
    have hmod_rel : (n % 5 ^ k) % M1 = n % M1 := by
      rw [hpow, mul_comm 5 M1]; exact Nat.mod_mul_right_mod n M1 5
    constructor
    · rintro ⟨j, _, hI, ho, hm, hR⟩
      refine ⟨hI, ho, ?_, hR⟩
      rw [← hmod_rel, hm, mul_comm j M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rintro ⟨hI, ho, hm, hR⟩
      refine ⟨(n % 5 ^ k) / M1, ?_, hI, ho, ?_, hR⟩
      · have hlt : n % 5 ^ k < M1 * 5 := by rw [mul_comm, ← hpow]; exact Nat.mod_lt _ (by positivity)
        exact Nat.div_lt_of_lt_mul hlt
      · have hd := Nat.div_add_mod (n % 5 ^ k) M1
        rw [hmod_rel, hm] at hd; linarith
  rw [hbi, hunion]
  refine Finset.card_bij (fun m _ => (m - 1) / 5) ?_ ?_ ?_
  · intro m hm
    simp only [St, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hm5, hR⟩
    have hm_mod5 : m % 5 = 1 := by
      have h1 : (m % 5 ^ k) % 5 = m % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod m 5 M1
      rw [← h1, hm5]; omega
    have hm_ge6 : 6 ≤ m := by omega
    have hm_eq : 5 * ((m - 1) / 5) + 1 = m := by omega
    have hodd : ((m - 1) / 5) % 2 = 1 := by omega
    have hmod : ((m - 1) / 5) % M1 = r := by
      have h1 : 5 * ((m - 1) / 5) % (5 * M1) = 5 * (((m - 1) / 5) % M1) :=
        Nat.mul_mod_mul_left 5 ((m - 1) / 5) M1
      have h2 : (m - 1) % 5 ^ k = 5 * r := by
        have hlt : 5 * r + 1 < 5 ^ k := by rw [hpow]; omega
        have hd := Nat.div_add_mod m (5 ^ k)
        rw [hm5] at hd
        have hrew : m - 1 = 5 ^ k * (m / 5 ^ k) + 5 * r := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [← hpow, show 5 * ((m - 1) / 5) = m - 1 by omega, h2] at h1
      omega
    refine ⟨⟨by omega, by omega⟩, hodd, hmod, ?_⟩
    rw [← hm_eq] at hR; exact (reachesOne5_odd_iff hodd).mp hR
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂
    have h1 : m₁ % 5 = 1 := by
      have := Nat.mod_mul_right_mod m₁ 5 M1; rw [← hpow, hm₁.2.2.1] at this; omega
    have h2 : m₂ % 5 = 1 := by
      have := Nat.mod_mul_right_mod m₂ 5 M1; rw [← hpow, hm₂.2.2.1] at this; omega
    omega
  · intro n hn
    simp only [St, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, ho, hmod, hR⟩
    refine ⟨5 * n + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hm5 : (5 * n + 1) % 5 ^ k = 5 * r + 1 := by
      have hd := Nat.div_add_mod n M1
      rw [hmod] at hd
      have hrew : 5 * n + 1 = 5 ^ k * (n / M1) + (5 * r + 1) := by rw [hpow]; linarith
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
    exact ⟨⟨by omega, by omega⟩, by omega, hm5, (reachesOne5_odd_iff ho).mpr hR⟩

private theorem krasikov5_dual_weighted_ineq (k : ℕ) (hk : 2 ≤ k) (Q : ℕ → ℕ) (N : ℕ) :
    (∑ a ∈ nonMult5Set k, dualM5 k Q a * allReach5 (5 ^ k) a ((5 * N + 1) / 2)) +
    (∑ a ∈ nonMult5Set k, Q ((2 * a) % 5 ^ k) * allReach5 (5 ^ k) a (N / 2)) ≤
    ∑ a ∈ nonMult5Set k, Q a * allReach5 (5 ^ k) a N := by
  set M := 5 ^ k
  set M1 := 5 ^ (k - 1)
  have hpow : M = 5 * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hM1_pos : 0 < M1 := by positivity
  have hpow2 : M1 = 5 * 5 ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have heven :
      ∑ a ∈ nonMult5Set k, Q ((2 * a) % M) * allReach5 M a (N / 2) =
        ∑ b ∈ nonMult5Set k, Q b * evenReach5 M b N := by
    refine Finset.sum_bij (fun a _ => (2 * a) % M) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
      exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h := congrArg (fun z => (inv2Step5 k * z) % M) heq
      rw [inv2Step5_mul_two_mod, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
      exact h
    · intro b hb
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hb
      set a := (inv2Step5 k * b) % M
      have h2a : (2 * a) % M = b := by
        dsimp only [a]; rw [two_mul_inv2Step5_mod, Nat.mod_eq_of_lt hb.1]
      have ha_mem : a ∈ nonMult5Set k := by
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range]
        have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        rw [h2a] at hm; exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
      exact ⟨a, ha_mem, h2a⟩
    · intro a ha
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha
      rw [krasikov5_even_doubling_eq k a N ha.1]
  have hodd :
      ∑ a ∈ nonMult5Set k, dualM5 k Q a * allReach5 M a ((5 * N + 1) / 2) ≤
        ∑ b ∈ nonMult5Set k, Q b * oddReach5 M b N := by
    set Sact := (nonMult5Set k).filter (fun a => ((2 * a) % M) % 5 = 1 ∧ (((2 * a) % M - 1) / 5) % 5 ≠ 0)
    have hfilt :
        ∑ a ∈ nonMult5Set k, dualM5 k Q a * allReach5 M a ((5 * N + 1) / 2) =
          ∑ a ∈ Sact, dualMin5 k Q (((2 * a) % M - 1) / 5) * allReach5 M a ((5 * N + 1) / 2) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
      unfold dualM5; dsimp only [M]; split_ifs <;> simp
    rw [hfilt]
    have hbij :
        ∑ a ∈ Sact, dualMin5 k Q (((2 * a) % M - 1) / 5) * allReach5 M a ((5 * N + 1) / 2) =
          ∑ r ∈ nonMult5Set (k - 1), dualMin5 k Q r *
            (∑ j ∈ Finset.range 5, oddReach5 M (r + j * M1) N) := by
      refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / 5) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hlt : (2 * a) % M < 5 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨by omega, ha.2.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hta : (2 * a₁) % M = (2 * a₂) % M := by omega
        have h := congrArg (fun z => (inv2Step5 k * z) % M) hta
        rw [inv2Step5_mul_two_mod, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2Step5 k * (5 * r + 1)) % M
        have h2a : (2 * a) % M = 5 * r + 1 := by
          dsimp only [a]; rw [two_mul_inv2Step5_mod, Nat.mod_eq_of_lt (by omega)]
        have ha_mem : a ∈ Sact := by
          simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range]
          have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
          rw [h2a] at hm
          exact ⟨⟨Nat.mod_lt _ (by positivity), by omega⟩, by rw [h2a]; omega,
            by rw [h2a, show (5 * r + 1 - 1) / 5 = r by omega]; exact hr.2⟩
        exact ⟨a, ha_mem, by rw [h2a]; omega⟩
      · intro a ha
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha
        set r := ((2 * a) % M - 1) / 5
        have h5r : 5 * r + 1 = (2 * a) % M := by dsimp only [r]; omega
        have hrlt : r < M1 := by
          have : (2 * a) % M < 5 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
          dsimp only [r]; omega
        have h1 := krasikov5_even_doubling_eq k a (5 * N + 1) ha.1.1
        rw [← h5r] at h1
        have h2 := krasikov5_odd_quintuple_sum_eq k r N (by omega) hrlt
        rw [← h1, h2]
    rw [hbij]
    have hle_sum :
        ∑ r ∈ nonMult5Set (k - 1), dualMin5 k Q r * (∑ j ∈ Finset.range 5, oddReach5 M (r + j * M1) N) ≤
        ∑ r ∈ nonMult5Set (k - 1), ∑ j ∈ Finset.range 5, Q (r + j * M1) * oddReach5 M (r + j * M1) N := by
      apply Finset.sum_le_sum; intro r _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
      have hj5 : j < 5 := Finset.mem_range.mp hj
      have hmin : dualMin5 k Q r ≤ Q (r + j * M1) := by
        unfold dualMin5; dsimp only [M1]; interval_cases j <;> simp
      exact Nat.mul_le_mul_right _ hmin
    refine le_trans hle_sum (le_of_eq ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * M1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨by dsimp only [M, M1] at hpow ⊢; rw [hpow]; nlinarith, ?_⟩
      rw [hpow2, show p.1 + p.2 * (5 * 5 ^ (k - 2)) = p.1 + 5 * (p.2 * 5 ^ (k - 2)) by ring,
        Nat.add_mul_mod_self_left]; exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (· % M1) heq
        rw [mul_comm p₁.2 M1, mul_comm p₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at this
        exact this
      exact Prod.ext h1 (by nlinarith)
    · intro b hb
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b % M1, b / M1), ?_, by have := Nat.div_add_mod b M1; linarith⟩
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range]
      have hm : (b % M1) % 5 = b % 5 := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
      have hlt5 : b < M1 * 5 := by rw [mul_comm, ← hpow]; exact hb.1
      exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hlt5⟩
    · intro _ _; rfl
  have hall_eq :
      ∑ b ∈ nonMult5Set k, Q b * allReach5 M b N =
        (∑ b ∈ nonMult5Set k, Q b * oddReach5 M b N) + (∑ b ∈ nonMult5Set k, Q b * evenReach5 M b N) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_; unfold allReach5; ring
  rw [hall_eq, heven]; omega

private theorem rpow_lower_A5 {A D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 5 ^ p) :
    (A : ℝ) / (D : ℝ) ≤ ((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q * (5 : ℝ) ^ p := by exact_mod_cast hA
  linarith

private theorem rpow_lower_B5 {B D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hB : B ^ q * 2 ^ p ≤ D ^ q) :
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) :=
  rpow_lower_B3 hq hD hB

private theorem rpow_upper_A5 {A D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hA : D ^ q * 5 ^ p ≤ A ^ q * 2 ^ p) :
    ((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ≤ (A : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (D : ℝ) ^ q * (5 : ℝ) ^ p ≤ (A : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hA
  linarith

private theorem rpow_upper_B5 {B D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hB : D ^ q ≤ B ^ q * 2 ^ p) :
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (B : ℝ) / (D : ℝ) :=
  rpow_upper_B3 hq hD hB

/-- **Zero-Floor-Loss `5n + 1` Abel Soundness Theorem:**
every valid `5^k` Krasikov–Lagarias dual certificate at rational exponent `p / q` yields an explicit
power-law lower bound `nonMult5ReachCount k N ≥ c · N^(p/q)` for ALL `N ≥ 2` (with zero floor loss
because `(2u + 3)/5 = (2u - 1)/5 < (2/5) u` for every active `u ≡ 3 (mod 5)`!). -/
theorem krasikov5_power_lower_bound_of_dual_cert
    {k p q D A B E Qmax : ℕ} {Q : ℕ → ℕ}
    (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hE : 0 < E) (hQmax : 0 < Qmax)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 5 ^ p)
    (hB : B ^ q * 2 ^ p ≤ D ^ q)
    (hQ_le : ∀ a ∈ nonMult5Set k, Q a ≤ Qmax)
    (hdual : ∀ a ∈ nonMult5Set k, D * Q a + E ≤ A * dualM5 k Q a + B * Q ((2 * a) % 5 ^ k)) :
    ∀ N : ℕ, 2 ≤ N →
      ((E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (nonMult5ReachCount k N : ℝ) := by
  intro N hN2
  set M := 5 ^ k
  set α : ℝ := (p : ℝ) / (q : ℝ)
  have hα_pos : 0 < α := by positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hQmaxR : (0 : ℝ) < Qmax := by exact_mod_cast hQmax
  have hA_real : (A : ℝ) / (D : ℝ) ≤ ((5 : ℝ) / 2) ^ α := rpow_lower_A5 hq hD hA
  have hB_real : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) := rpow_lower_B5 hq hD hB
  set W : ℕ → ℝ := fun n => (n : ℝ) ^ (-α)
  have hW_anti : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → W n ≤ W m := by
    intro m n hm hmn
    unfold W
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast (le_trans hm hmn)
    rw [Real.rpow_neg (le_of_lt hmR), Real.rpow_neg (le_of_lt hnR)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hmR) (by exact_mod_cast hmn) (le_of_lt hα_pos))
  have hW_step :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (x / 2) : ℝ))) ≤
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        (∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a x : ℝ)) := by
    apply Finset.sum_le_sum; intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hnn : 0 ≤ W x - W (x + 1) := sub_nonneg.mpr (hW_anti hx1 (Nat.le_succ x))
    have hineq :
        (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (x / 2) : ℝ)) ≤
        ∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a x : ℝ) := by
      exact_mod_cast krasikov5_dual_weighted_ineq k hk Q x
    exact mul_le_mul_of_nonneg_left hineq hnn
  have habel_1 : ∀ a ∈ nonMult5Set k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a ((5 * x + 1) / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 ((5 * N + 1) / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5)) -
        W (N + 1) * (allReach5 M a ((5 * N + 1) / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W (fun m => (allReach5 M a m : ℝ))
      (by simp [allReach5_zero]) (fun x => (5 * x + 1) / 2) (fun u => (2 * u + 3) / 5) ?_ ?_
    · intro x hx; have := (Finset.mem_Icc.mp hx).2; omega
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      exact ⟨by omega, by omega, fun x _ => by omega⟩
  have habel_2 : ∀ a ∈ nonMult5Set k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a (x / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W (2 * u)) -
        W (N + 1) * (allReach5 M a (N / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W (fun m => (allReach5 M a m : ℝ))
      (by simp [allReach5_zero]) (fun x => x / 2) (fun u => 2 * u) ?_ ?_
    · intro x hx; have := (Finset.mem_Icc.mp hx).2; omega
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      exact ⟨by omega, by omega, fun x _ => by omega⟩
  have habel_0 : ∀ a ∈ nonMult5Set k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a x : ℝ) =
        (∑ u ∈ Finset.Icc 1 N,
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) -
        W (N + 1) * (allReach5 M a N : ℝ) := by
    intro a _
    refine abel_sum_monotone'' N W (fun m => (allReach5 M a m : ℝ))
      (by simp [allReach5_zero]) (fun x => x) (fun u => u)
      (fun _ hx => (Finset.mem_Icc.mp hx).2)
      (fun u hu => let ⟨h1, h2⟩ := Finset.mem_Icc.mp hu; ⟨h1, h2, fun _ _ => Iff.rfl⟩)
  -- Swap sums, apply Abel + favorable boundary sign + drop nonnegative tail
  have hLHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (x / 2) : ℝ))) =
      (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((5 * N + 1) / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5)) +
      (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W (2 * u)) -
      W (N + 1) *
        ((∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * N + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (N / 2) : ℝ))) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
          ((∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * x + 1) / 2) : ℝ)) +
           (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (x / 2) : ℝ))) =
        (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a ((5 * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a (x / 2) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 := Finset.sum_congr rfl (fun a ha => congrArg ((dualM5 k Q a : ℝ) * ·) (habel_1 a ha))
    have h2 := Finset.sum_congr rfl (fun a ha => congrArg ((Q ((2 * a) % M) : ℝ) * ·) (habel_2 a ha))
    rw [h1, h2]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have ha1 : ∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (W (N + 1) * (allReach5 M a ((5 * N + 1) / 2) : ℝ)) =
        W (N + 1) * ∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * N + 1) / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have ha2 : ∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (W (N + 1) * (allReach5 M a (N / 2) : ℝ)) =
        W (N + 1) * ∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (N / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ha1, ha2]; ring
  have hRHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        (∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a x : ℝ)) =
      (∑ a ∈ nonMult5Set k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) -
      W (N + 1) * (∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a N : ℝ)) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
          (∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a x : ℝ)) =
        ∑ a ∈ nonMult5Set k, (Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReach5 M a x : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h0 := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (habel_0 a ha))
    rw [h0]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hbdry :
      W (N + 1) *
        ((∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * N + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (N / 2) : ℝ))) ≤
      W (N + 1) * (∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a N : ℝ)) := by
    have hWnn : 0 ≤ W (N + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hineqN :
        (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) * (allReach5 M a ((5 * N + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) * (allReach5 M a (N / 2) : ℝ)) ≤
        ∑ a ∈ nonMult5Set k, (Q a : ℝ) * (allReach5 M a N : ℝ) := by
      exact_mod_cast krasikov5_dual_weighted_ineq k hk Q N
    exact mul_le_mul_of_nonneg_left hineqN hWnn
  have hdrop :
      ∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5) ≤
      ∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((5 * N + 1) / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5) := by
    apply Finset.sum_le_sum; intro a _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · intro u _ _; exact mul_nonneg (allReach5_diff_nonneg M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsplit_RHS : ∀ a ∈ nonMult5Set k,
      ∑ u ∈ Finset.Icc 1 N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u =
        (∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) +
        (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) := by
    intro a _
    have hu : Finset.Icc 1 (N / 2) ∪ Finset.Icc (N / 2 + 1) N = Finset.Icc 1 N := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Icc (N / 2 + 1) N) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hu, Finset.sum_union hd]
  -- Pointwise zero-floor-loss bracket bound for EVERY `u ≥ 1`, `a ∈ nonMult5Set k` with `u % M = a`!
  have hbracket : ∀ a ∈ nonMult5Set k, ∀ u ∈ Finset.Icc 1 (N / 2),
      ((E : ℝ) / (D : ℝ)) * (((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) ≤
      ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) *
        ((dualM5 k Q a : ℝ) * W ((2 * u + 3) / 5) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) := by
    intro a ha u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    rw [allReach5_succ_sub M a u hu1]
    split_ifs with hcond
    · rw [one_mul, one_mul]
      have huR : (0 : ℝ) < u := by exact_mod_cast hu1
      have hW_pos : 0 < W u := Real.rpow_pos_of_pos huR _
      have hB_W : ((B : ℝ) / (D : ℝ)) * W u ≤ W (2 * u) := by
        have h2u : W (2 * u) = (2 : ℝ) ^ (-α) * W u := by
          unfold W; push_cast; rw [Real.mul_rpow (by norm_num) (le_of_lt huR)]
        rw [h2u]; exact mul_le_mul_of_nonneg_right hB_real (le_of_lt hW_pos)
      have hA_W : (dualM5 k Q a : ℝ) * (((A : ℝ) / (D : ℝ)) * W u) ≤
          (dualM5 k Q a : ℝ) * W ((2 * u + 3) / 5) := by
        by_cases hact : ((2 * a) % M) % 5 = 1 ∧ (((2 * a) % M - 1) / 5) % 5 ≠ 0
        · have hu_mod5 : (2 * u) % 5 = 1 := by
            have hpow : M = 5 * 5 ^ (k - 1) := by
              dsimp only [M]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have hm1 : (u % M) % 5 = u % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
            have hm2 : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
            rw [hcond.1] at hm1; omega
          have hq_pos : 1 ≤ (2 * u + 3) / 5 := by omega
          have hq_le : 5 * ((2 * u + 3) / 5) ≤ 2 * u := by omega
          have hW_le : ((5 : ℝ) / 2) ^ α * W u ≤ W ((2 * u + 3) / 5) := by
            unfold W
            have hqR : (0 : ℝ) < ((2 * u + 3) / 5 : ℕ) := by exact_mod_cast hq_pos
            have hle_real : (((2 * u + 3) / 5 : ℕ) : ℝ) ≤ (2 : ℝ) / 5 * (u : ℝ) := by
              have hR : (5 : ℝ) * (((2 * u + 3) / 5 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hq_le
              linarith
            have hinv : ((2 : ℝ) / 5 * (u : ℝ)) ^ (-α) ≤ (((2 * u + 3) / 5 : ℕ) : ℝ) ^ (-α) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hqR)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hqR) hle_real (le_of_lt hα_pos))
            have heq : ((5 : ℝ) / 2) ^ α * (u : ℝ) ^ (-α) = ((2 : ℝ) / 5 * (u : ℝ)) ^ (-α) := by
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 5) (le_of_lt huR),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2 / 5), Real.div_rpow (by norm_num) (by norm_num),
                Real.div_rpow (by norm_num) (by norm_num), inv_div]
            rw [heq]; exact hinv
          exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hA_real (le_of_lt hW_pos)) hW_le)
            (Nat.cast_nonneg _)
        · have h0 : dualM5 k Q a = 0 := by unfold dualM5; dsimp only [M] at hact; simp only [hact, ↓reduceIte]
          rw [h0]; simp
      have hdualR : (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
          ((A : ℝ) / (D : ℝ)) * (dualM5 k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
        have hnat : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
            (A : ℝ) * (dualM5 k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ) := by exact_mod_cast hdual a ha
        have h1 := (div_le_div_iff_of_pos_right hDR).mpr hnat
        have hL : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by
          have := ne_of_gt hDR; field_simp
        have hR : ((A : ℝ) * (dualM5 k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ)) / (D : ℝ) =
            ((A : ℝ) / (D : ℝ)) * (dualM5 k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
          have := ne_of_gt hDR; field_simp
        linarith
      have hmulW := mul_le_mul_of_nonneg_right hdualR (le_of_lt hW_pos)
      have hBmul := mul_le_mul_of_nonneg_left hB_W (Nat.cast_nonneg (Q ((2 * a) % M)))
      linarith
    · simp
  -- Combine bulk ≥ (E/D) * W(1) = E/D (since `u = 1` reaches 1 and `1 % 5 ≠ 0`!) with tail ≤ Qmax * W(N/2) * nonMult5ReachCount
  have hbulk_ge :
      (E : ℝ) / (D : ℝ) ≤
        ∑ a ∈ nonMult5Set k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) *
            ((dualM5 k Q a : ℝ) * W ((2 * u + 3) / 5) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) := by
    have hsum_le := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun u hu => hbracket a ha u hu
    have h1_mem_a : 1 ∈ nonMult5Set k := by
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range]
      have h1lt : 1 < 5 ^ k := calc 1 < 5 ^ 2 := by decide
        _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
      exact ⟨h1lt, by decide⟩
    have h1_mem_u : 1 ∈ Finset.Icc 1 (N / 2) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hterm1 : (E : ℝ) / (D : ℝ) =
        ((E : ℝ) / (D : ℝ)) * (((allReach5 M 1 1 : ℝ) - (allReach5 M 1 0 : ℝ)) * W 1) := by
      rw [allReach5_succ_sub M 1 1 (le_refl 1)]
      have h1m : 1 % M = 1 := Nat.mod_eq_of_lt (calc 1 < 5 ^ 2 := by decide
        _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk)
      simp only [h1m, show ReachesOne5 1 from ⟨0, rfl⟩, and_self, ↓reduceIte]; unfold W; simp
    have hnn : ∀ a ∈ nonMult5Set k, ∀ u ∈ Finset.Icc 1 (N / 2),
        0 ≤ ((E : ℝ) / (D : ℝ)) * (((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) := fun a _ u _ =>
      mul_nonneg (by positivity) (mul_nonneg (allReach5_diff_nonneg M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hsingle_u :
        ((E : ℝ) / (D : ℝ)) * (((allReach5 M 1 1 : ℝ) - (allReach5 M 1 0 : ℝ)) * W 1) ≤
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReach5 M 1 u : ℝ) - (allReach5 M 1 (u - 1) : ℝ)) * W u) :=
      Finset.single_le_sum (f := fun u => ((E : ℝ) / (D : ℝ)) * (((allReach5 M 1 u : ℝ) - (allReach5 M 1 (u - 1) : ℝ)) * W u))
        (hnn 1 h1_mem_a) h1_mem_u
    have hsingle_a :
        (∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReach5 M 1 u : ℝ) - (allReach5 M 1 (u - 1) : ℝ)) * W u)) ≤
        ∑ a ∈ nonMult5Set k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) :=
      Finset.single_le_sum (fun a ha => Finset.sum_nonneg (hnn a ha)) h1_mem_a
    linarith
  have hbulk_le_tail :
      ∑ a ∈ nonMult5Set k, ∑ u ∈ Finset.Icc 1 (N / 2),
        ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) *
          ((dualM5 k Q a : ℝ) * W ((2 * u + 3) / 5) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) ≤
      ∑ a ∈ nonMult5Set k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u := by
    rw [hLHS_rw, hRHS_rw] at hW_step
    have h1 :
        (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5)) +
        (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W (2 * u)) ≤
        ∑ a ∈ nonMult5Set k, (Q a : ℝ) *
          ((∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) +
           (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u)) := by
      have := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (hsplit_RHS a ha))
      rw [← this]; linarith
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have hrew :
        ∑ a ∈ nonMult5Set k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) *
            ((dualM5 k Q a : ℝ) * W ((2 * u + 3) / 5) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) =
        (∑ a ∈ nonMult5Set k, (dualM5 k Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W ((2 * u + 3) / 5)) +
        (∑ a ∈ nonMult5Set k, (Q ((2 * a) % M) : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W (2 * u)) -
        (∑ a ∈ nonMult5Set k, (Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have htail_le :
      ∑ a ∈ nonMult5Set k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u ≤
      (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMult5ReachCount k N : ℝ) := by
    unfold nonMult5ReachCount; rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a ha
    have hQa : (Q a : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQ_le a ha
    have hW_half : ∀ u ∈ Finset.Icc (N / 2 + 1) N, W u ≤ (2 : ℝ) ^ α * (N : ℝ) ^ (-α) := by
      intro u hu
      have hu_ge : (N : ℝ) / 2 ≤ (u : ℝ) := by
        have hnat : N ≤ 2 * u := by have := (Finset.mem_Icc.mp hu).1; omega
        have hR : (N : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hnat
        linarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have huR : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by have := (Finset.mem_Icc.mp hu).1; omega)
      unfold W
      rw [Real.rpow_neg (le_of_lt huR), Real.rpow_neg (le_of_lt hNpos)]
      have hdiv : ((N : ℝ) / 2) ^ (-α) = (2 : ℝ) ^ α * ((N : ℝ) ^ α)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (le_of_lt hNpos) (by norm_num), inv_div, div_eq_mul_inv]
      rw [← hdiv, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hu_ge (le_of_lt hα_pos))
    have hinner :
        ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u ≤
        ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) * (allReach5 M a N : ℝ) := by
      have h1 :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * W u ≤
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) * ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hW_half u hu) (allReach5_diff_nonneg M a u)
      have htele :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) =
          (allReach5 M a N : ℝ) - (allReach5 M a (N / 2) : ℝ) := by
        have hgo : ∀ m : ℕ, N / 2 ≤ m →
            ∑ u ∈ Finset.Icc (N / 2 + 1) m, ((allReach5 M a u : ℝ) - (allReach5 M a (u - 1) : ℝ)) =
            (allReach5 M a m : ℝ) - (allReach5 M a (N / 2) : ℝ) := by
          intro m hm
          induction m with
          | zero => have : N / 2 = 0 := by omega
                    rw [this]; simp
          | succ m ih =>
            by_cases hlt : N / 2 ≤ m
            · have hIcc : Finset.Icc (N / 2 + 1) (m + 1) = insert (m + 1) (Finset.Icc (N / 2 + 1) m) := by
                ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnm : m + 1 ∉ Finset.Icc (N / 2 + 1) m := by simp only [Finset.mem_Icc]; omega
              rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel, ih hlt]; ring
            · have : N / 2 = m + 1 := by omega
              rw [this]; simp
        exact hgo N (by omega)
      rw [← Finset.sum_mul, htele] at h1
      have hnn : 0 ≤ (allReach5 M a (N / 2) : ℝ) := Nat.cast_nonneg _
      have hWpos : 0 ≤ (2 : ℝ) ^ α * (N : ℝ) ^ (-α) := by positivity
      nlinarith
    have hmul := mul_le_mul hQa hinner
      (Finset.sum_nonneg fun u _ => mul_nonneg (allReach5_diff_nonneg M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (le_of_lt hQmaxR)
    linarith
  have hcomb : (E : ℝ) / (D : ℝ) ≤ (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMult5ReachCount k N : ℝ) :=
    le_trans hbulk_ge (le_trans hbulk_le_tail htail_le)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ α := by positivity
  have hcancel : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hNpow_pos)
  have hrew : (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMult5ReachCount k N : ℝ) * (N : ℝ) ^ α =
      ((Qmax : ℝ) * (2 : ℝ) ^ α) * (nonMult5ReachCount k N : ℝ) * ((N : ℝ) ^ (-α) * (N : ℝ) ^ α) := by ring
  rw [hrew, hcancel, mul_one] at hmul
  have hdiv_eq : ((E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ α)) * (N : ℝ) ^ α =
      ((E : ℝ) / (D : ℝ) * (N : ℝ) ^ α) / ((Qmax : ℝ) * (2 : ℝ) ^ α) := by
    have hne1 : (D : ℝ) ≠ 0 := ne_of_gt hDR
    have hne2 : (Qmax : ℝ) ≠ 0 := ne_of_gt hQmaxR
    have hne3 : (2 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [hdiv_eq, div_le_iff₀ (by positivity)]
  linarith

/-! ### `5^k` Primal Weak Duality & Universal ALL-`k` Ceiling `α < 163 / 250 = 0.652` -/

private theorem krasikov5_weak_duality_general {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    {v : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hv_nn : ∀ c ∈ nonMult5Set k, 0 ≤ v c)
    (hv_pos : 0 < ∑ c ∈ nonMult5Set k, v c)
    (hs_nn : ∀ r ∈ nonMult5Set (k - 1), ∀ j < 5, 0 ≤ s r j)
    (hs_cov : ∀ r ∈ nonMult5Set (k - 1),
      v ((inv2Step5 k * (5 * r + 1)) % 5 ^ k) ≤ ∑ j ∈ Finset.range 5, s r j)
    (hprimal : ∀ c ∈ nonMult5Set k,
      ((5 : ℝ) / 2) ^ α * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * v ((inv2Step5 k * c) % 5 ^ k) ≤ v c) :
    ¬ HasKrasikov5DualCert k α := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  set M := 5 ^ k
  set M1 := 5 ^ (k - 1)
  have hpow : M = 5 * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : M1 = 5 * 5 ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hM1_pos : 0 < M1 := by positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  -- 1. Multiply dual inequality by `v a ≥ 0` and sum over `a ∈ nonMult5Set k`:
  have hsum_dual :
      (∑ a ∈ nonMult5Set k, v a * (Q a : ℝ)) + ((E : ℝ) / (D : ℝ)) * (∑ a ∈ nonMult5Set k, v a) ≤
      ((5 : ℝ) / 2) ^ α * (∑ a ∈ nonMult5Set k, v a * (dualM5 k Q a : ℝ)) +
      (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult5Set k, v a * (Q ((2 * a) % M) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a ha
    have hnat : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
        (A : ℝ) * (dualM5 k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ) := by exact_mod_cast hdual a ha
    have hdiv : (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
        ((A : ℝ) / (D : ℝ)) * (dualM5 k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
      have h1 := (div_le_div_iff_of_pos_right hDR).mpr hnat
      have hne := ne_of_gt hDR
      have hL : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by field_simp
      have hR : ((A : ℝ) * (dualM5 k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ)) / (D : ℝ) =
          ((A : ℝ) / (D : ℝ)) * (dualM5 k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_left hdiv (hv_nn a ha)
    have h2 : ((A : ℝ) / (D : ℝ)) * (dualM5 k Q a : ℝ) ≤ ((5 : ℝ) / 2) ^ α * (dualM5 k Q a : ℝ) :=
      mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    have h3 : ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) ≤ (2 : ℝ) ^ (-α) * (Q ((2 * a) % M) : ℝ) :=
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (hv_nn a ha)
    linarith
  -- 2. Reindex `B` sum: `∑_a v(a) Q(2a) = ∑_c v(inv2 * c) Q(c)`
  have hB_eq :
      ∑ a ∈ nonMult5Set k, v a * (Q ((2 * a) % M) : ℝ) =
        ∑ c ∈ nonMult5Set k, v ((inv2Step5 k * c) % M) * (Q c : ℝ) := by
    refine Finset.sum_bij (fun a _ => (2 * a) % M) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
      exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h := congrArg (fun z => (inv2Step5 k * z) % M) heq
      rw [inv2Step5_mul_two_mod, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
      exact h
    · intro c hc
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hc
      set a := (inv2Step5 k * c) % M
      have h2a : (2 * a) % M = c := by
        dsimp only [a]; rw [two_mul_inv2Step5_mod, Nat.mod_eq_of_lt hc.1]
      have ha_mem : a ∈ nonMult5Set k := by
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range]
        have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        rw [h2a] at hm; exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
      exact ⟨a, ha_mem, h2a⟩
    · intro a ha
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha
      rw [inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha.1]
  -- 3. Bound `A` sum: `∑_a v(a) dualM5(a) ≤ ∑_c s(c % M1)(c / M1) * Q(c)`
  have hA_le :
      ∑ a ∈ nonMult5Set k, v a * (dualM5 k Q a : ℝ) ≤
        ∑ c ∈ nonMult5Set k, s (c % M1) (c / M1) * (Q c : ℝ) := by
    set Sact := (nonMult5Set k).filter (fun a => ((2 * a) % M) % 5 = 1 ∧ (((2 * a) % M - 1) / 5) % 5 ≠ 0)
    have hfilt :
        ∑ a ∈ nonMult5Set k, v a * (dualM5 k Q a : ℝ) =
          ∑ a ∈ Sact, v a * (dualMin5 k Q (((2 * a) % M - 1) / 5) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
      unfold dualM5; dsimp only [M]; split_ifs <;> simp
    rw [hfilt]
    have hbij :
        ∑ a ∈ Sact, v a * (dualMin5 k Q (((2 * a) % M - 1) / 5) : ℝ) =
          ∑ r ∈ nonMult5Set (k - 1), v ((inv2Step5 k * (5 * r + 1)) % M) * (dualMin5 k Q r : ℝ) := by
      refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / 5) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hlt : (2 * a) % M < 5 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨by omega, ha.2.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hta : (2 * a₁) % M = (2 * a₂) % M := by omega
        have h := congrArg (fun z => (inv2Step5 k * z) % M) hta
        rw [inv2Step5_mul_two_mod, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2Step5 k * (5 * r + 1)) % M
        have h2a : (2 * a) % M = 5 * r + 1 := by
          dsimp only [a]; rw [two_mul_inv2Step5_mod, Nat.mod_eq_of_lt (by omega)]
        have ha_mem : a ∈ Sact := by
          simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range]
          have hm : ((2 * a) % M) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
          rw [h2a] at hm
          exact ⟨⟨Nat.mod_lt _ (by positivity), by omega⟩, by rw [h2a]; omega,
            by rw [h2a, show (5 * r + 1 - 1) / 5 = r by omega]; exact hr.2⟩
        exact ⟨a, ha_mem, by rw [h2a]; omega⟩
      · intro a ha
        simp only [Sact, nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha
        have h5r : 5 * (((2 * a) % M - 1) / 5) + 1 = (2 * a) % M := by omega
        rw [h5r, inv2Step5_mul_two_mod, Nat.mod_eq_of_lt ha.1.1]
    rw [hbij]
    have hcov_le :
        ∑ r ∈ nonMult5Set (k - 1), v ((inv2Step5 k * (5 * r + 1)) % M) * (dualMin5 k Q r : ℝ) ≤
        ∑ r ∈ nonMult5Set (k - 1), ∑ j ∈ Finset.range 5, s r j * (Q (r + j * M1) : ℝ) := by
      apply Finset.sum_le_sum; intro r hr
      have h1 := mul_le_mul_of_nonneg_right (hs_cov r hr) (Nat.cast_nonneg (dualMin5 k Q r))
      rw [Finset.sum_mul] at h1
      refine le_trans h1 (Finset.sum_le_sum fun j hj => ?_)
      have hj5 : j < 5 := Finset.mem_range.mp hj
      have hmin : (dualMin5 k Q r : ℝ) ≤ (Q (r + j * M1) : ℝ) := by
        exact_mod_cast (show dualMin5 k Q r ≤ Q (r + j * M1) by unfold dualMin5; dsimp only [M1]; interval_cases j <;> simp)
      exact mul_le_mul_of_nonneg_left hmin (hs_nn r hr j hj5)
    refine le_trans hcov_le (le_of_eq ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * M1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨by dsimp only [M, M1] at hpow ⊢; rw [hpow]; nlinarith, ?_⟩
      rw [hpow2, show p.1 + p.2 * (5 * 5 ^ (k - 2)) = p.1 + 5 * (p.2 * 5 ^ (k - 2)) by ring,
        Nat.add_mul_mod_self_left]; exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (· % M1) heq
        rw [mul_comm p₁.2 M1, mul_comm p₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at this
        exact this
      exact Prod.ext h1 (by nlinarith)
    · intro c hc
      simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨(c % M1, c / M1), ?_, by have := Nat.div_add_mod c M1; linarith⟩
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range]
      have hm : (c % M1) % 5 = c % 5 := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
      have hlt5 : c < M1 * 5 := by rw [mul_comm, ← hpow]; exact hc.1
      exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hlt5⟩
    · intro p hp
      simp only [Finset.mem_product, nonMult5Set, Finset.mem_filter, Finset.mem_range] at hp
      have hm : (p.1 + p.2 * M1) % M1 = p.1 := by
        rw [mul_comm p.2 M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
      have hd : (p.1 + p.2 * M1) / M1 = p.2 := by
        rw [mul_comm p.2 M1, Nat.add_mul_div_left _ _ hM1_pos, Nat.div_eq_of_lt hp.1.1, zero_add]
      rw [hm, hd]
  -- 4. Combine with `hprimal` summed against `Q c ≥ 0`:
  have hprimal_sum :
      ((5 : ℝ) / 2) ^ α * (∑ c ∈ nonMult5Set k, s (c % M1) (c / M1) * (Q c : ℝ)) +
      (2 : ℝ) ^ (-α) * (∑ c ∈ nonMult5Set k, v ((inv2Step5 k * c) % M) * (Q c : ℝ)) ≤
      ∑ c ∈ nonMult5Set k, v c * (Q c : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro c hc
    have h := mul_le_mul_of_nonneg_right (hprimal c hc) (Nat.cast_nonneg (Q c))
    linarith
  have hstrict : 0 < ((E : ℝ) / (D : ℝ)) * (∑ a ∈ nonMult5Set k, v a) := mul_pos (div_pos hER hDR) hv_pos
  have hA_mul := mul_le_mul_of_nonneg_left hA_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) α)
  rw [hB_eq] at hsum_dual
  linarith

private theorem rpow_convex_comb_base {a x y t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ ((1 - t) * x + t * y) ≤ (1 - t) * a ^ x + t * a ^ y := by
  set u := a ^ x
  set w := a ^ y
  have hu : 0 < u := Real.rpow_pos_of_pos ha x
  have hw : 0 < w := Real.rpow_pos_of_pos ha y
  set m := (1 - t) * u + t * w
  have hm : 0 < m := by
    dsimp only [m]
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * u := mul_nonneg (by linarith) (le_of_lt hu)
      have h2 : 0 < t * w := mul_pos ht_pos hw
      linarith
  have h1 : Real.log (u / m) ≤ u / m - 1 := Real.log_le_sub_one_of_pos (div_pos hu hm)
  have h2 : Real.log (w / m) ≤ w / m - 1 := Real.log_le_sub_one_of_pos (div_pos hw hm)
  have hcomb : (1 - t) * Real.log (u / m) + t * Real.log (w / m) ≤ 0 := by
    have hsum : (1 - t) * (u / m - 1) + t * (w / m - 1) = 0 := by
      have hm_ne : m ≠ 0 := ne_of_gt hm
      have hmul : (1 - t) * (u / m - 1) + t * (w / m - 1) = (((1 - t) * u + t * w) - m) / m := by
        field_simp; ring
      rw [hmul]; dsimp only [m]; simp
    nlinarith
  have hexp : Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) ≤ 1 := by
    calc Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hcomb
      _ = 1 := Real.exp_zero
  have hlhs : Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) = a ^ ((1 - t) * x + t * y) / m := by
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hm), Real.log_div (ne_of_gt hw) (ne_of_gt hm),
      Real.log_rpow ha x, Real.log_rpow ha y]
    have harg : (1 - t) * (x * Real.log a - Real.log m) + t * (y * Real.log a - Real.log m) =
        ((1 - t) * x + t * y) * Real.log a - Real.log m := by ring
    rw [harg, Real.exp_sub, Real.exp_log hm, Real.rpow_def_of_pos ha, mul_comm]
  rw [hlhs, div_le_one hm] at hexp
  exact hexp

private theorem rpow_convex_comb'' {a x₁ x₂ α : ℝ} (ha : 0 < a) (h1 : x₁ ≤ α) (h2 : α ≤ x₂) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ α = (1 - t) * x₁ + t * x₂ ∧
      a ^ α ≤ (1 - t) * a ^ x₁ + t * a ^ x₂ := by
  by_cases heq : x₁ = x₂
  · refine ⟨0, le_refl 0, by norm_num, by linarith, ?_⟩
    have : α = x₁ := by linarith
    rw [this]; simp
  · have hlt : x₁ < x₂ := lt_of_le_of_ne (le_trans h1 h2) heq
    set t : ℝ := (α - x₁) / (x₂ - x₁)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hα_eq : α = (1 - t) * x₁ + t * x₂ := by
      dsimp only [t]; have hne : x₂ - x₁ ≠ 0 := by linarith
      field_simp; ring
    refine ⟨t, ht0, ht1, hα_eq, ?_⟩
    rw [hα_eq]; exact rpow_convex_comb_base ha ht0 ht1

private theorem krasikov5_no_dual_cert_of_rational_gt_one {k p q : ℕ}
    (hk : 2 ≤ k) (hq : 0 < q) (hpq : q < p) :
    ¬ HasKrasikov5DualCert k ((p : ℝ) / (q : ℝ)) := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by omega
  have hA_nat : A ^ q * 2 ^ p ≤ D ^ q * 5 ^ p := by
    have h1 := pow_le_pow_left₀ (by positivity) hA q
    rw [div_pow, ← Real.rpow_natCast (((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 2),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have hR : (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q * (5 : ℝ) ^ p := by linarith
    exact_mod_cast hR
  have hB_nat : B ^ q * 2 ^ p ≤ D ^ q := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hB
    have h1 := pow_le_pow_left₀ (by positivity) hB q
    rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
    exact_mod_cast h1
  set Qmax : ℕ := (∑ a ∈ nonMult5Set k, Q a) + 1
  have hQ_le : ∀ a ∈ nonMult5Set k, Q a ≤ Qmax := fun a ha =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
  have hlb := krasikov5_power_lower_bound_of_dual_cert hk hp hq hD hE (Nat.succ_pos _) hA_nat hB_nat hQ_le hdual
  set c : ℝ := (E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))
  have hc : 0 < c := by dsimp only [c]; positivity
  -- For `N` large, `c * N^(p/q) > N ≥ nonMult5ReachCount k N`!
  have hupper : ∀ N : ℕ, nonMult5ReachCount k N ≤ N := by
    intro N; classical
    unfold nonMult5ReachCount
    simp_rw [allReach5_eq_card]
    set S : ℕ → Finset ℕ := fun a => (Finset.Icc 1 N).filter (fun n => n % 5 ^ k = a ∧ ReachesOne5 n)
    have hpw : (nonMult5Set k : Set ℕ).PairwiseDisjoint S := by
      intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
      simp only [S, Finset.mem_filter] at h1 h2; exact hne (by omega)
    rw [← Finset.card_biUnion hpw]
    calc ((nonMult5Set k).biUnion S).card ≤ (Finset.Icc 1 N).card := by
          apply Finset.card_le_card; intro n hn
          simp only [Finset.mem_biUnion, S, Finset.mem_filter] at hn; exact hn.choose_spec.2.1
      _ = N := by simp
  set N : ℕ := Nat.ceil (c⁻¹ ^ q) + 2
  have hN2 : 2 ≤ N := by omega
  have hbound : c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (N : ℝ) :=
    le_trans (hlb N hN2) (by exact_mod_cast hupper N)
  have hpow_bound := pow_le_pow_left₀ (by positivity) hbound q
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (Nat.cast_nonneg N),
    div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast] at hpow_bound
  have hN_gt : c⁻¹ ^ q < (N : ℝ) := by
    have hc1 := Nat.le_ceil (c⁻¹ ^ q); dsimp only [N]; push_cast; linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNp_ge : (N : ℝ) ^ (q + 1) ≤ (N : ℝ) ^ p :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) hpq
  have hmul : c ^ q * (N : ℝ) ^ (q + 1) ≤ (N : ℝ) ^ q :=
    le_trans (mul_le_mul_of_nonneg_left hNp_ge (by positivity)) hpow_bound
  have hN1 : (1 : ℝ) < c ^ q * (N : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hN_gt (show (0 : ℝ) < c ^ q by positivity)
    have hinv : c ^ q * c⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hc), one_pow]
    linarith
  have hcontra : (N : ℝ) ^ q < c ^ q * (N : ℝ) ^ (q + 1) := by
    rw [pow_succ']
    have := mul_lt_mul_of_pos_right hN1 (show (0 : ℝ) < (N : ℝ) ^ q by positivity)
    linarith
  linarith

/-- **Universal ALL-`k` Strict `< 1` Ceiling for `5n + 1` (`∀ k ≥ 2, ∀ α ≥ 163 / 250 = 0.652, ¬ HasKrasikov5DualCert k α`):**
proves via the uniform primal vector `(v ≡ 1, s ≡ 1/5)` on `[163/250, 1]` (exact root `β_5 ≈ 0.650919`)
plus zero-floor-loss Abel soundness on `(1, ∞)` that NO level `k ≥ 2` of the `5^k` Krasikov–Lagarias LP
can EVER reach `α = 163 / 250 = 0.652 < 2 / 3 < 1`! -/
theorem krasikov5_lp_all_k_universal_ceiling
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (163 : ℝ) / 250 ≤ α) :
    ¬ HasKrasikov5DualCert k α := by
  by_cases hle1 : α ≤ 1
  · -- Case 1: `163 / 250 ≤ α ≤ 1` via uniform primal witness `v ≡ 1, s ≡ 1/5`!
    have hA163 : ((5 : ℝ) / 2) ^ ((163 : ℝ) / 250) ≤ (181743 : ℝ) / 100000 :=
      rpow_upper_A5 (by decide) (by decide) (by decide +kernel)
    have hB163 : (2 : ℝ) ^ (-((163 : ℝ) / 250)) ≤ (63640 : ℝ) / 100000 :=
      rpow_upper_B5 (by decide) (by decide) (by decide +kernel)
    have hsum163 : ((5 : ℝ) / 2) ^ ((163 : ℝ) / 250) * ((1 : ℝ) / 5) + (2 : ℝ) ^ (-((163 : ℝ) / 250)) ≤ 1 := by
      linarith
    have hsum1 : ((5 : ℝ) / 2) ^ (1 : ℝ) * ((1 : ℝ) / 5) + (2 : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      norm_num
    -- Convexity of `f_5(α) = (1/5)*(5/2)^α + (1/2)^α` on `[163/250, 1]`!
    rcases rpow_convex_comb'' (a := (5 : ℝ) / 2) (by norm_num) hα hle1 with ⟨t, ht0, ht1, hα_eq, hconvA⟩
    have hconvB : ((1 : ℝ) / 2) ^ α ≤ (1 - t) * ((1 : ℝ) / 2) ^ ((163 : ℝ) / 250) + t * ((1 : ℝ) / 2) ^ (1 : ℝ) := by
      rw [hα_eq]; exact rpow_convex_comb_base (by norm_num) ht0 ht1
    have h2neg : ∀ x : ℝ, (2 : ℝ) ^ (-x) = ((1 : ℝ) / 2) ^ x := fun x => by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
    have hf_le1 : ((5 : ℝ) / 2) ^ α * ((1 : ℝ) / 5) + (2 : ℝ) ^ (-α) ≤ 1 := by
      rw [h2neg α]
      rw [h2neg ((163 : ℝ) / 250)] at hsum163
      rw [h2neg 1] at hsum1
      nlinarith
    apply krasikov5_weak_duality_general hk (v := fun _ => (1 : ℝ)) (s := fun _ _ => (1 : ℝ) / 5)
    · intro _ _; norm_num
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1_mem : 1 ∈ nonMult5Set k := by
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range]
        have : 1 < 5 ^ k := calc 1 < 5 ^ 2 := by decide
          _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
        exact ⟨this, by decide⟩
      exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
    · intro _ _ _ _; norm_num
    · intro _ _; simp
    · intro _ _; simp only [mul_one]; exact hf_le1
  · -- Case 2: `α > 1` via rational-slack perturbation to `p / q > 1` + `krasikov5_no_dual_cert_of_rational_gt_one`!
    rintro ⟨Q, D, A, B, E, hD, hE, hA_r, hB_r, hdual⟩
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hER : (0 : ℝ) < E := by exact_mod_cast hE
    set Qmax : ℕ := (∑ a ∈ nonMult5Set k, Q a) + 1
    have hQmax_pos : (0 : ℝ) < Qmax := by exact_mod_cast Nat.succ_pos (∑ a ∈ nonMult5Set k, Q a)
    have hQ_le : ∀ a ∈ nonMult5Set k, (Q a : ℝ) ≤ (Qmax : ℝ) := fun a ha => by
      exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
    set q : ℕ := Nat.ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ)) + 2
    have hq_pos : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
    set p : ℕ := Nat.floor ((q : ℝ) * α) + 1
    have hα_pos : 0 < α := by linarith
    have hα_lt : α < (p : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hqR]; have := Nat.lt_floor_add_one ((q : ℝ) * α); dsimp only [p]; push_cast; linarith
    have hα_le : (p : ℝ) / (q : ℝ) ≤ α + 1 / (q : ℝ) := by
      rw [div_le_iff₀ hqR]; have hfl := Nat.floor_le (show 0 ≤ (q : ℝ) * α by positivity)
      dsimp only [p]; push_cast
      have : (α + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α + 1 := by field_simp
      linarith
    have hp_gt_q : q < p := by
      have h1 : (q : ℝ) < (p : ℝ) := by have := (lt_div_iff₀ hqR).mp hα_lt; nlinarith
      exact_mod_cast h1
    set δ : ℝ := (p : ℝ) / (q : ℝ) - α
    have hδ0 : 0 ≤ δ := by linarith
    have hδ_le_invq : δ ≤ 1 / (q : ℝ) := by dsimp only [δ]; linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have h2negδ : 1 - δ ≤ (2 : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp := Real.add_one_le_exp (Real.log 2 * (-δ))
      have hmul : -δ ≤ Real.log 2 * (-δ) := by nlinarith
      linarith
    have h2negα_le1 : (2 : ℝ) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (le_of_lt hα_pos))
    have h2neg_pq : (2 : ℝ) ^ (-α) - δ ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
      have hsplit : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [δ]; ring
      rw [hsplit]
      have h2pos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
      have h1 := mul_le_mul_of_nonneg_left h2negδ h2pos
      nlinarith
    have hδ_bound : δ * (Qmax : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
      have hq_ge : (2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ) ≤ (q : ℝ) := by
        have hc := Nat.le_ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ)); dsimp only [q]; push_cast; linarith
      have hinv : 1 / (q : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ)) := by
        rw [div_le_div_iff₀ hqR (by positivity), one_mul]
        have := (div_le_iff₀ hER).mp hq_ge; linarith
      have h1 := mul_le_mul_of_nonneg_right hδ_le_invq (le_of_lt hQmax_pos)
      have h2 := mul_le_mul_of_nonneg_right hinv (le_of_lt hQmax_pos)
      have h3 : ((E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ))) * (Qmax : ℝ) = (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
        have hne : (Qmax : ℝ) ≠ 0 := ne_of_gt hQmax_pos; field_simp
      linarith
    set K : ℕ := 4 * Qmax + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos
    set D' : ℕ := K * D
    set A' : ℕ := K * A
    set B' : ℕ := Nat.floor ((D' : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    set E' : ℕ := 1
    have hD'_pos : 0 < D' := Nat.mul_pos hK_pos hD
    have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'_pos
    have hA'_le : (A' : ℝ) / (D' : ℝ) ≤ ((5 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) := by
      have heq : (A' : ℝ) / (D' : ℝ) = (A : ℝ) / (D : ℝ) := by dsimp only [A', D']; push_cast; field_simp
      rw [heq]; exact le_trans hA_r (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hα_lt))
    have hB'_le : (B' : ℝ) / (D' : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
      rw [div_le_iff₀ hD'R, mul_comm]; exact Nat.floor_le (by positivity)
    have hdual' : ∀ a ∈ nonMult5Set k, D' * Q a + E' ≤ A' * dualM5 k Q a + B' * Q ((2 * a) % 5 ^ k) := by
      intro a ha
      have h2a_mem : (2 * a) % 5 ^ k ∈ nonMult5Set k := by
        simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hpow : 5 ^ k = 5 * 5 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hm : ((2 * a) % 5 ^ k) % 5 = (2 * a) % 5 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
        exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
      have hB'_ge : (K : ℝ) * (B : ℝ) - (D' : ℝ) * δ - 1 ≤ (B' : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((D' : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
        have h1 := mul_le_mul_of_nonneg_left h2neg_pq (le_of_lt hD'R)
        have h2 : (K : ℝ) * (B : ℝ) ≤ (D' : ℝ) * (2 : ℝ) ^ (-α) := by
          have hB' := (div_le_iff₀ hDR).mp hB_r
          have : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
          rw [this]; nlinarith
        dsimp only [B']; linarith
      have hQ2a_le := hQ_le _ h2a_mem
      have hQ2a_nn : (0 : ℝ) ≤ (Q ((2 * a) % 5 ^ k) : ℝ) := Nat.cast_nonneg _
      have hloss : ((D' : ℝ) * δ + 1) * (Q ((2 * a) % 5 ^ k) : ℝ) ≤ (K : ℝ) * (E : ℝ) - 1 := by
        have h1 : (D' : ℝ) * δ * (Q ((2 * a) % 5 ^ k) : ℝ) ≤ (K : ℝ) * (E : ℝ) / 2 := by
          have hD'eq : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
          have hm1 := mul_le_mul_of_nonneg_left hQ2a_le hδ0
          have hm2 := mul_le_mul_of_nonneg_left (le_trans hm1 hδ_bound) (show (0 : ℝ) ≤ (K : ℝ) * (D : ℝ) by positivity)
          have hsimp : (K : ℝ) * (D : ℝ) * ((E : ℝ) / ((2 : ℝ) * (D : ℝ))) = (K : ℝ) * (E : ℝ) / 2 := by
            have hne : (D : ℝ) ≠ 0 := ne_of_gt hDR; field_simp
          rw [hD'eq]; linarith
        have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
        have hQmax1 : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast Nat.succ_pos (∑ a ∈ nonMult5Set k, Q a)
        have hK4 : (Qmax : ℝ) + 1 ≤ (K : ℝ) * (E : ℝ) / 2 := by
          have hKeq : (K : ℝ) = 4 * (Qmax : ℝ) + 1 := by dsimp only [K]; push_cast; ring
          nlinarith
        nlinarith
      have hdR : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
          (A : ℝ) * (dualM5 k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 5 ^ k) : ℝ) := by exact_mod_cast hdual a ha
      have hreal : ((D' * Q a + E' : ℕ) : ℝ) ≤ ((A' * dualM5 k Q a + B' * Q ((2 * a) % 5 ^ k) : ℕ) : ℝ) := by
        push_cast
        have hA'eq : (A' : ℝ) = (K : ℝ) * (A : ℝ) := by dsimp only [A']; push_cast; ring
        have hD'eq : (D' : ℝ) = (K : ℝ) * (D : ℝ) := by dsimp only [D']; push_cast; ring
        have hBmul := mul_le_mul_of_nonneg_right hB'_ge hQ2a_nn
        have hKmul := mul_le_mul_of_nonneg_left hdR (le_of_lt hKR)
        dsimp only [E']; push_cast; rw [hA'eq, hD'eq]; nlinarith
      exact_mod_cast hreal
    exact krasikov5_no_dual_cert_of_rational_gt_one hk hq_pos hp_gt_q
      ⟨Q, D', A', B', E', hD'_pos, by decide, hA'_le, hB'_le, hdual'⟩

/-! ### Packed 5-ary Tree Kernel Checkers for `5n + 1` Duals (`k = 2..5`) and Primals (`k = 2..4`) -/

private inductive PTree5 where
  | L5 : ℕ → PTree5
  | N5 : PTree5 → PTree5 → PTree5 → PTree5 → PTree5 → PTree5

private def PTree5.get : PTree5 → ℕ → ℕ
  | .L5 v, _ => v
  | .N5 c0 c1 c2 c3 c4, r =>
    let q := r / 5
    match r % 5 with
    | 0 => c0.get q
    | 1 => c1.get q
    | 2 => c2.get q
    | 3 => c3.get q
    | _ => c4.get q

private def unpackV5 (v idx : ℕ) : ℕ :=
  (match idx with
   | 0 => v
   | 1 => v / 262144
   | 2 => v / 68719476736
   | 3 => v / 18014398509481984
   | _ => v / 4722366482869645213696) % 262144

private def unpackJ5 (v idx : ℕ) : ℕ :=
  (match idx with
   | 0 => v
   | 1 => v / 8
   | 2 => v / 64
   | 3 => v / 512
   | _ => v / 4096) % 8

private def getV5Tree (mLo : ℕ) (t : PTree5) (c : ℕ) : ℕ :=
  unpackV5 (t.get (c % mLo)) (c / mLo)

private def getJ5Tree (mLo : ℕ) (t : PTree5) (r : ℕ) : ℕ :=
  unpackJ5 (t.get (r % mLo)) (r / mLo)

private def checkAllPow5 (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => f a
  | d + 1, a, step =>
    let s5 := 5 * step
    checkAllPow5 f d a s5 &&
    checkAllPow5 f d (a + step) s5 &&
    checkAllPow5 f d (a + 2 * step) s5 &&
    checkAllPow5 f d (a + 3 * step) s5 &&
    checkAllPow5 f d (a + 4 * step) s5

private theorem checkAllPow5_spec (f : ℕ → Bool) (d a step : ℕ)
    (hok : checkAllPow5 f d a step = true) :
    ∀ q < 5 ^ d, f (a + step * q) = true := by
  induction d generalizing a step with
  | zero =>
    intro q hq; have hq0 : q = 0 := by omega
    subst hq0; simpa [checkAllPow5] using hok
  | succ d ih =>
    intro q hq
    simp only [checkAllPow5, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    have hdiv : q / 5 < 5 ^ d := by rw [pow_succ'] at hq; omega
    have hrem : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
    have hq_div := Nat.div_add_mod q 5
    rcases hrem with hr | hr | hr | hr | hr
    · rw [show a + step * q = a + 5 * step * (q / 5) by nlinarith]; exact ih _ _ h0 _ hdiv
    · rw [show a + step * q = (a + step) + 5 * step * (q / 5) by nlinarith]; exact ih _ _ h1 _ hdiv
    · rw [show a + step * q = (a + 2 * step) + 5 * step * (q / 5) by nlinarith]; exact ih _ _ h2 _ hdiv
    · rw [show a + step * q = (a + 3 * step) + 5 * step * (q / 5) by nlinarith]; exact ih _ _ h3 _ hdiv
    · rw [show a + step * q = (a + 4 * step) + 5 * step * (q / 5) by nlinarith]; exact ih _ _ h4 _ hdiv

private def min2Fast (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

private theorem min2Fast_eq (x y : ℕ) : min2Fast x y = min x y := by
  unfold min2Fast
  cases h : Nat.ble x y
  · have := ble_false_lt h; dsimp only; omega
  · have := Nat.ble_eq.mp h; dsimp only; omega

private def min5Fast (x0 x1 x2 x3 x4 : ℕ) : ℕ :=
  min2Fast x0 (min2Fast x1 (min2Fast x2 (min2Fast x3 x4)))

private theorem min5Fast_eq (x0 x1 x2 x3 x4 : ℕ) :
    min5Fast x0 x1 x2 x3 x4 = min x0 (min x1 (min x2 (min x3 x4))) := by
  unfold min5Fast; simp only [min2Fast_eq]

private def checkDual5Fn (k D A B E Qmax : ℕ) (Q : ℕ → ℕ) : Bool :=
  let M := 5 ^ k
  let M1 := 5 ^ (k - 1)
  checkAllPow5 (fun a =>
    match Nat.beq (a % 5) 0 with
    | true => true
    | false =>
      let qa := Q a
      let ta := (2 * a) % M
      let ma :=
        match Nat.beq (ta % 5) 1 with
        | true =>
          let r := (ta - 1) / 5
          match Nat.beq (r % 5) 0 with
          | true => 0
          | false => min5Fast (Q r) (Q (r + M1)) (Q (r + 2 * M1)) (Q (r + 3 * M1)) (Q (r + 4 * M1))
        | false => 0
      Nat.ble qa Qmax && Nat.ble (D * qa + E) (A * ma + B * Q ta)) k 0 1

private theorem checkDual5Fn_sound {k D A B E Qmax : ℕ} {Q : ℕ → ℕ}
    (hok : checkDual5Fn k D A B E Qmax Q = true) :
    (∀ a ∈ nonMult5Set k, Q a ≤ Qmax) ∧
    (∀ a ∈ nonMult5Set k, D * Q a + E ≤ A * dualM5 k Q a + B * Q ((2 * a) % 5 ^ k)) := by
  have hall : ∀ a ∈ nonMult5Set k, Q a ≤ Qmax ∧ D * Q a + E ≤ A * dualM5 k Q a + B * Q ((2 * a) % 5 ^ k) := by
    intro a ha
    simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at ha
    unfold checkDual5Fn at hok
    have h1 := checkAllPow5_spec _ k 0 1 hok a ha.1
    simp only [zero_add, one_mul] at h1
    have ha5 : Nat.beq (a % 5) 0 = false := by
      cases h : Nat.beq (a % 5) 0
      · rfl
      · exact False.elim (ha.2 (Nat.beq_eq.mp h))
    rw [ha5] at h1; dsimp only at h1
    rw [Bool.and_eq_true] at h1
    have hma_eq :
        (match Nat.beq ((2 * a % 5 ^ k) % 5) 1 with
         | true =>
           match Nat.beq (((2 * a % 5 ^ k - 1) / 5) % 5) 0 with
           | true => 0
           | false => min5Fast (Q ((2 * a % 5 ^ k - 1) / 5))
               (Q ((2 * a % 5 ^ k - 1) / 5 + 5 ^ (k - 1)))
               (Q ((2 * a % 5 ^ k - 1) / 5 + 2 * 5 ^ (k - 1)))
               (Q ((2 * a % 5 ^ k - 1) / 5 + 3 * 5 ^ (k - 1)))
               (Q ((2 * a % 5 ^ k - 1) / 5 + 4 * 5 ^ (k - 1)))
         | false => 0) = dualM5 k Q a := by
      unfold dualM5 dualMin5
      by_cases h1c : (2 * a % 5 ^ k) % 5 = 1
      · rw [Nat.beq_eq.mpr h1c]; dsimp only
        by_cases h2c : ((2 * a % 5 ^ k - 1) / 5) % 5 = 0
        · rw [Nat.beq_eq.mpr h2c]; simp [h1c, h2c]
        · have h2f : Nat.beq (((2 * a % 5 ^ k - 1) / 5) % 5) 0 = false := by
            cases h : Nat.beq (((2 * a % 5 ^ k - 1) / 5) % 5) 0
            · rfl
            · exact False.elim (h2c (Nat.beq_eq.mp h))
          rw [h2f]; dsimp only; simp [h1c, h2c]; exact min5Fast_eq _ _ _ _ _
      · have h1f : Nat.beq ((2 * a % 5 ^ k) % 5) 1 = false := by
          cases h : Nat.beq ((2 * a % 5 ^ k) % 5) 1
          · rfl
          · exact False.elim (h1c (Nat.beq_eq.mp h))
        rw [h1f]; simp [h1c]
    rw [hma_eq] at h1
    exact ⟨Nat.ble_eq.mp h1.1, Nat.ble_eq.mp h1.2⟩
  exact ⟨fun a ha => (hall a ha).1, fun a ha => (hall a ha).2⟩

private theorem hasDualCert5_of_list {k p q D A B E : ℕ} {qList : List ℕ}
    (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hA : A ^ q * 2 ^ p ≤ D ^ q * 5 ^ p)
    (hB : B ^ q * 2 ^ p ≤ D ^ q)
    (hok : checkDual5Fn k D A B E 60000 (fun a => qList.getD a 0) = true) :
    HasKrasikov5DualCert k ((p : ℝ) / (q : ℝ)) :=
  ⟨fun a => qList.getD a 0, D, A, B, E, hD, hE,
    rpow_lower_A5 hq hD hA, rpow_lower_B5 hq hD hB, (checkDual5Fn_sound hok).2⟩

private def checkPrimal5Fn (k D A₁ B₁ A₂ B₂ : ℕ) (jFn vFn : ℕ → ℕ) : Bool :=
  let M := 5 ^ k
  let M1 := 5 ^ (k - 1)
  let inv2 := inv2Step5 k
  let okJ := checkAllPow5 (fun r =>
    match Nat.beq (r % 5) 0 with
    | true => true
    | false => Nat.ble (jFn r) 4) (k - 1) 0 1
  let okPos := Nat.ble 1 (vFn 1)
  let okIneq := checkAllPow5 (fun c =>
    match Nat.beq (c % 5) 0 with
    | true => true
    | false =>
      let r := c % M1
      let j := c / M1
      let a_r := (inv2 * (5 * r + 1)) % M
      let h_c := (inv2 * c) % M
      let va := match Nat.beq j (jFn r) with | true => vFn a_r | false => 0
      let vh := vFn h_c
      let vc := vFn c
      Nat.ble (A₁ * va + B₁ * vh) (D * vc) && Nat.ble (A₂ * va + B₂ * vh) (D * vc)) k 0 1
  okJ && okPos && okIneq

private theorem checkPrimal5Fn_sound
    {k p₁ q₁ p₂ q₂ D A₁ B₁ A₂ B₂ : ℕ} {jFn vFn : ℕ → ℕ}
    (hk : 2 ≤ k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hD : 0 < D)
    (_hb : p₁ * q₂ ≤ p₂ * q₁)
    (hA₁ : D ^ q₁ * 5 ^ p₁ ≤ A₁ ^ q₁ * 2 ^ p₁)
    (hB₁ : D ^ q₁ ≤ B₁ ^ q₁ * 2 ^ p₁)
    (hA₂ : D ^ q₂ * 5 ^ p₂ ≤ A₂ ^ q₂ * 2 ^ p₂)
    (hB₂ : D ^ q₂ ≤ B₂ ^ q₂ * 2 ^ p₂)
    (hok : checkPrimal5Fn k D A₁ B₁ A₂ B₂ jFn vFn = true) :
    ∀ α : ℝ, (p₁ : ℝ) / (q₁ : ℝ) ≤ α → α ≤ (p₂ : ℝ) / (q₂ : ℝ) → ¬ HasKrasikov5DualCert k α := by
  intro α hα₁ hα₂
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  unfold checkPrimal5Fn at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hokJ, hokPos⟩, hokIneq⟩
  have hj_lt : ∀ r ∈ nonMult5Set (k - 1), jFn r < 5 := by
    intro r hr
    simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hr
    have h1 := checkAllPow5_spec _ (k - 1) 0 1 hokJ r hr.1
    simp only [zero_add, one_mul] at h1
    have hr5 : Nat.beq (r % 5) 0 = false := by
      cases h : Nat.beq (r % 5) 0
      · rfl
      · exact False.elim (hr.2 (Nat.beq_eq.mp h))
    rw [hr5] at h1; dsimp only at h1
    have := Nat.ble_eq.mp h1; omega
  have hv_pos_1 : 0 < (vFn 1 : ℝ) := by
    have := Nat.ble_eq.mp hokPos; exact_mod_cast (show 0 < vFn 1 by omega)
  have h1_mem : 1 ∈ nonMult5Set k := by
    simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range]
    have : 1 < 5 ^ k := calc 1 < 5 ^ 2 := by decide
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨this, by decide⟩
  have hv_sum_pos : 0 < ∑ c ∈ nonMult5Set k, (vFn c : ℝ) :=
    lt_of_lt_of_le hv_pos_1 (Finset.single_le_sum (fun c _ => Nat.cast_nonneg (vFn c)) h1_mem)
  set s : ℕ → ℕ → ℝ := fun r j =>
    if j = jFn r then (vFn ((inv2Step5 k * (5 * r + 1)) % 5 ^ k) : ℝ) else 0
  rcases rpow_convex_comb'' (a := (5 : ℝ) / 2) (by norm_num) hα₁ hα₂ with ⟨t, ht0, ht1, hα_eq, hconvA⟩
  have hconvB : (2 : ℝ) ^ (-α) ≤
      (1 - t) * (2 : ℝ) ^ (-((p₁ : ℝ) / (q₁ : ℝ))) + t * (2 : ℝ) ^ (-((p₂ : ℝ) / (q₂ : ℝ))) := by
    have h2neg : ∀ x : ℝ, (2 : ℝ) ^ (-x) = ((1 : ℝ) / 2) ^ x := fun x => by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
    rw [h2neg α, h2neg ((p₁ : ℝ) / (q₁ : ℝ)), h2neg ((p₂ : ℝ) / (q₂ : ℝ)), hα_eq]
    exact rpow_convex_comb_base (by norm_num) ht0 ht1
  have hA1R := rpow_upper_A5 hq₁ hD hA₁
  have hB1R := rpow_upper_B5 hq₁ hD hB₁
  have hA2R := rpow_upper_A5 hq₂ hD hA₂
  have hB2R := rpow_upper_B5 hq₂ hD hB₂
  apply krasikov5_weak_duality_general hk (v := fun c => (vFn c : ℝ)) (s := s)
  · intro c _; exact Nat.cast_nonneg _
  · exact hv_sum_pos
  · intro r _ j _; dsimp only [s]; split_ifs <;> positivity
  · intro r hr
    have hlt := hj_lt r hr
    dsimp only [s]
    rw [Finset.sum_eq_single (jFn r)]
    · simp
    · intro j _ hne; simp only [hne, ↓reduceIte]
    · intro hnm; exact False.elim (hnm (Finset.mem_range.mpr hlt))
  · intro c hc
    simp only [nonMult5Set, Finset.mem_filter, Finset.mem_range] at hc
    have h1 := checkAllPow5_spec _ k 0 1 hokIneq c hc.1
    simp only [zero_add, one_mul] at h1
    have hc5 : Nat.beq (c % 5) 0 = false := by
      cases h : Nat.beq (c % 5) 0
      · rfl
      · exact False.elim (hc.2 (Nat.beq_eq.mp h))
    rw [hc5] at h1; dsimp only at h1
    rw [Bool.and_eq_true] at h1
    have ha1 := Nat.ble_eq.mp h1.1
    have ha2 := Nat.ble_eq.mp h1.2
    have hva_eq :
        ((match Nat.beq (c / 5 ^ (k - 1)) (jFn (c % 5 ^ (k - 1))) with
          | true => vFn ((inv2Step5 k * (5 * (c % 5 ^ (k - 1)) + 1)) % 5 ^ k)
          | false => 0 : ℕ) : ℝ) = s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) := by
      dsimp only [s]
      by_cases hj : c / 5 ^ (k - 1) = jFn (c % 5 ^ (k - 1))
      · rw [Nat.beq_eq.mpr hj]; simp only [hj, ↓reduceIte]
      · have hjf : Nat.beq (c / 5 ^ (k - 1)) (jFn (c % 5 ^ (k - 1))) = false := by
          cases h : Nat.beq (c / 5 ^ (k - 1)) (jFn (c % 5 ^ (k - 1)))
          · rfl
          · exact False.elim (hj (Nat.beq_eq.mp h))
        rw [hjf]; simp only [hj, ↓reduceIte, Nat.cast_zero]
    have hs_nn : 0 ≤ s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) := by dsimp only [s]; split_ifs <;> positivity
    have hv_nn : 0 ≤ (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) := Nat.cast_nonneg _
    have hineq1 : ((A₁ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
        ((B₁ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) ≤ (vFn c : ℝ) := by
      have hR : (A₁ : ℝ) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          (B₁ : ℝ) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) ≤ (D : ℝ) * (vFn c : ℝ) := by
        rw [← hva_eq]; exact_mod_cast ha1
      have hdiv := (div_le_div_iff_of_pos_right hDR).mpr hR
      have hne := ne_of_gt hDR
      have hL : ((A₁ : ℝ) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          (B₁ : ℝ) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ)) / (D : ℝ) =
          ((A₁ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          ((B₁ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) := by field_simp
      have hRr : ((D : ℝ) * (vFn c : ℝ)) / (D : ℝ) = (vFn c : ℝ) := by field_simp
      linarith
    have hineq2 : ((A₂ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
        ((B₂ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) ≤ (vFn c : ℝ) := by
      have hR : (A₂ : ℝ) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          (B₂ : ℝ) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) ≤ (D : ℝ) * (vFn c : ℝ) := by
        rw [← hva_eq]; exact_mod_cast ha2
      have hdiv := (div_le_div_iff_of_pos_right hDR).mpr hR
      have hne := ne_of_gt hDR
      have hL : ((A₂ : ℝ) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          (B₂ : ℝ) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ)) / (D : ℝ) =
          ((A₂ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          ((B₂ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ) := by field_simp
      have hRr : ((D : ℝ) * (vFn c : ℝ)) / (D : ℝ) = (vFn c : ℝ) := by field_simp
      linarith
    have hA_comb : ((5 : ℝ) / 2) ^ α ≤ (1 - t) * ((A₁ : ℝ) / (D : ℝ)) + t * ((A₂ : ℝ) / (D : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hA1R (show 0 ≤ 1 - t by linarith)
      have h2 := mul_le_mul_of_nonneg_left hA2R ht0
      linarith
    have hB_comb : (2 : ℝ) ^ (-α) ≤ (1 - t) * ((B₁ : ℝ) / (D : ℝ)) + t * ((B₂ : ℝ) / (D : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hB1R (show 0 ≤ 1 - t by linarith)
      have h2 := mul_le_mul_of_nonneg_left hB2R ht0
      linarith
    have hmA := mul_le_mul_of_nonneg_right hA_comb hs_nn
    have hmB := mul_le_mul_of_nonneg_right hB_comb hv_nn
    have hcomb12 :
        (1 - t) * (((A₁ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          ((B₁ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ)) +
        t * (((A₂ : ℝ) / (D : ℝ)) * s (c % 5 ^ (k - 1)) (c / 5 ^ (k - 1)) +
          ((B₂ : ℝ) / (D : ℝ)) * (vFn ((inv2Step5 k * c) % 5 ^ k) : ℝ)) ≤ (vFn c : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hineq1 (show 0 ≤ 1 - t by linarith)
      have h2 := mul_le_mul_of_nonneg_left hineq2 ht0
      linarith
    linarith

private def qDual5_k2 : List ℕ := [0, 35254, 42091, 46774, 50254, 0, 29902, 32813, 60000, 33900, 0, 17349, 35702, 29527, 39176, 0, 27483, 28393, 40474, 24731, 0, 23781, 20714, 50892, 42626]

private theorem hasDual5_k2 : HasKrasikov5DualCert 2 ((1 : ℝ) / 4) :=
  hasDualCert5_of_list (k := 2) (p := 1) (q := 4) (D := 1000000) (A := 1257432) (B := 840895) (E := 69299030)
    (qList := qDual5_k2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual5_k3 : List ℕ := [0, 30050, 36878, 35668, 45258, 0, 16482, 20344, 55541, 29017, 0, 7544, 20227, 26452, 24967, 0, 19298, 22201, 35610, 16953, 0, 16901, 9258, 35534, 24824, 0, 32462, 31335, 30640, 45716, 0, 26324, 23682, 31628, 27246, 0, 11257, 23594, 20806, 34931, 0, 23194, 20742, 31238, 11362, 0, 12819, 16258, 30464, 38449, 0, 17112, 39839, 37461, 38455, 0, 25571, 24705, 56103, 19306, 0, 13382, 32305, 24486, 29064, 0, 16577, 23644, 33437, 21554, 0, 18091, 13814, 47263, 28955, 0, 25533, 37251, 42869, 25772, 0, 19225, 28464, 60000, 25454, 0, 13248, 31330, 13944, 30525, 0, 20131, 15732, 37190, 19953, 0, 19266, 17563, 47186, 38512, 0, 30354, 21000, 37208, 48891, 0, 25529, 24873, 47193, 30304, 0, 14312, 31381, 24734, 30319, 0, 20268, 24693, 23693, 20154, 0, 20121, 16423, 48654, 39646]

private theorem hasDual5_k3 : HasKrasikov5DualCert 3 ((29 : ℝ) / 100) :=
  hasDualCert5_of_list (k := 3) (p := 29) (q := 100) (D := 1000000) (A := 1304374) (B := 817901) (E := 28127458)
    (qList := qDual5_k3) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def qDual5Tree_k4 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x509f1894054fb11a6c458a) (PTree5.L5 0x73e21143873531a1387577) (PTree5.L5 0x3bbd0edb81e380d71c350f) (PTree5.L5 0x54221097c42d8145143a88) (PTree5.L5 0x457f14ee8652115a4454a5)) (PTree5.N5 (PTree5.L5 0x2ee00bbb0307708d682c4d) (PTree5.L5 0x480212e783850149644ac2) (PTree5.L5 0x596117de85c160c1e852de) (PTree5.L5 0x3f490e2002d340d5e439b8) (PTree5.L5 0x406f15278333f120a049e8)) (PTree5.N5 (PTree5.L5 0x151f05f2017a9030201569) (PTree5.L5 0x1a6c06a74205b05d34217e) (PTree5.L5 0x2277086cc1bab085542843) (PTree5.L5 0x1baf080602724087541c1c) (PTree5.L5 0x1b7e0b7a429860bb102e22)) (PTree5.N5 (PTree5.L5 0x3cd5102e441b80e94027c1) (PTree5.L5 0x3f5e0f2d8373f11ba835b3) (PTree5.L5 0x376508c5029230d8cc38c1) (PTree5.L5 0x31e60dab432c30a6fc39a6) (PTree5.L5 0x3eea0ae28301b0da6038e9)) (PTree5.N5 (PTree5.L5 0x2d290a144325f094b43461) (PTree5.L5 0x22870a6dc24650a8dc1c9f) (PTree5.L5 0x44b51112436af10f34222b) (PTree5.L5 0x2b2a0acf02fa20e1783078) (PTree5.L5 0x370b0e4683b050cf382e2a))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x6afc195fc58e31ef14578b) (PTree5.L5 0x69eb1993c538e126c05427) (PTree5.L5 0x912f2478c835015bc093e2) (PTree5.L5 0x577d1b3ec69681aa407f50) (PTree5.L5 0x260b12cd043b412b4442cc)) (PTree5.N5 (PTree5.L5 0x45bc110ec2c2911dcc33c9) (PTree5.L5 0x52bc132544969145ec320d) (PTree5.L5 0x3ed10d23c44d51224c3fe8) (PTree5.L5 0x458c13f185947131bc439a) (PTree5.L5 0x4f35112ec36cf11e943c90)) (PTree5.N5 (PTree5.L5 0x3d040ec0c2c810ec4837c6) (PTree5.L5 0x4fac10d484721122a838e8) (PTree5.L5 0x46e516a9c67ab17ccc5e1d) (PTree5.L5 0x511e16b586a871742c4084) (PTree5.L5 0x73ee1c2143d081e0cc6853)) (PTree5.N5 (PTree5.L5 0x567f1556c55f70ac1044d8) (PTree5.L5 0x3f6a0e3682ecd0cb0441f1) (PTree5.L5 0x365811bdc366e0f4103bf7) (PTree5.L5 0x2dd20ade035260d20c2408) (PTree5.L5 0x454c104dc47e20e8744a4d)) (PTree5.N5 (PTree5.L5 0x1dc906a600f25077c41af4) (PTree5.L5 0x22da0aa60286808d8c3146) (PTree5.L5 0x28bb085101d56086002a2b) (PTree5.L5 0x229c0eb7c39cd0e8503447) (PTree5.L5 0x22d40ad8c29f70a9b032af))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x74591e580831f13d488123) (PTree5.L5 0x713e117f46c231ba185214) (PTree5.L5 0x7d8817fec718c15b786cee) (PTree5.L5 0x7e6f1b8e86b241e48c8d7e) (PTree5.L5 0x6d1714d30638f195207306)) (PTree5.N5 (PTree5.L5 0xc42923380a0dc2a6408abf) (PTree5.L5 0x3c4b1a77476941ad347731) (PTree5.L5 0xacb922aa4c9c72a390a70f) (PTree5.L5 0xd01d39cd8e61a3a98089c9) (PTree5.L5 0x74c9211b4a22629f78855f)) (PTree5.N5 (PTree5.L5 0x36da14b685c0c16e6c5d4f) (PTree5.L5 0x34b81023842d40d4642e7e) (PTree5.L5 0x400a10e04373c138603816) (PTree5.L5 0x2f73060042a250bcd42ab8) (PTree5.L5 0x373414150433d10a0844c3)) (PTree5.N5 (PTree5.L5 0x7078158805f0a182d45644) (PTree5.L5 0x4a2c1686864811a2085071) (PTree5.L5 0x442c220fc87472245c6d1c) (PTree5.L5 0x6dd41d7085c1b1c7b8675c) (PTree5.L5 0x44e512278391b14ce8543b)) (PTree5.N5 (PTree5.L5 0x70bc1aac87e45168c47329) (PTree5.L5 0x5d9f11a245d87182d05865) (PTree5.L5 0xb7bc2955cbe80182e8b255) (PTree5.L5 0x8ff820240664024ddca8d5) (PTree5.L5 0xa44e23eb0705c254a496e1))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x6fe721ac09bd11ff186e35) (PTree5.L5 0x6e24218a089332811c84b3) (PTree5.L5 0x69302155c5cc42033469f1) (PTree5.L5 0x2fe4178c45ead1505c553b) (PTree5.L5 0xa5502db186d722dea4ba2c)) (PTree5.N5 (PTree5.L5 0x446a13344595612df84486) (PTree5.L5 0x6c391b39436271add056ab) (PTree5.L5 0x39af1087036b90b57042e8) (PTree5.L5 0x3aeb13f543fe611e485303) (PTree5.L5 0x573d124a4521a176285a7f)) (PTree5.N5 (PTree5.L5 0x379815f2c59f3157984132) (PTree5.L5 0x578e180e4646e1546c7064) (PTree5.L5 0x5c6b1a09c6694181a83f02) (PTree5.L5 0x63b7168c85687130f84500) (PTree5.L5 0x56a713c545b5e108a85074)) (PTree5.N5 (PTree5.L5 0x33470a8b429e00d45824ee) (PTree5.L5 0x13110960025b1085e821ee) (PTree5.L5 0x2b92124784a1e1074048c4) (PTree5.L5 0x32de0af802c8d0d67c3e08) (PTree5.L5 0x2bd90d5a4369f0ff3c34d4)) (PTree5.N5 (PTree5.L5 0x3807133404a5d1292c4637) (PTree5.L5 0x661f1d488725b144e0861c) (PTree5.L5 0x598c191345b7a1530047a5) (PTree5.L5 0x91f225d488da720d584cd5) (PTree5.L5 0x82831650077d91c87c767b))))

private theorem cert5_k4_verified :
    1353068 ^ 100 * 2 ^ 33 ≤ 1000000 ^ 100 * 5 ^ 33 ∧
    795535 ^ 100 * 2 ^ 33 ≤ 1000000 ^ 100 ∧
    (∀ a ∈ nonMult5Set 4, getV5Tree (5 ^ 3) qDual5Tree_k4 a ≤ 60000) ∧
    (∀ a ∈ nonMult5Set 4,
      1000000 * getV5Tree (5 ^ 3) qDual5Tree_k4 a + 4289195 ≤
        1353068 * dualM5 4 (getV5Tree (5 ^ 3) qDual5Tree_k4) a +
        795535 * getV5Tree (5 ^ 3) qDual5Tree_k4 ((2 * a) % 5 ^ 4)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (checkDual5Fn_sound (k := 4) (D := 1000000) (A := 1353068) (B := 795535) (E := 4289195) (Qmax := 60000)
      (Q := getV5Tree (5 ^ 3) qDual5Tree_k4) (by decide +kernel)).1
  · exact (checkDual5Fn_sound (k := 4) (D := 1000000) (A := 1353068) (B := 795535) (E := 4289195) (Qmax := 60000)
      (Q := getV5Tree (5 ^ 3) qDual5Tree_k4) (by decide +kernel)).2

private theorem hasDual5_k4 : HasKrasikov5DualCert 4 ((33 : ℝ) / 100) := by
  rcases cert5_k4_verified with ⟨hA, hB, _, hdual⟩
  exact ⟨getV5Tree (5 ^ 3) qDual5Tree_k4, 1000000, 1353068, 795535, 4289195, by decide, by decide,
    rpow_lower_A5 (by decide) (by decide) hA, rpow_lower_B5 (by decide) (by decide) hB, hdual⟩

private def qDual5Tree_k5 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)))) (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x32970d64433220a03435b5) (PTree5.L5 0x321e0cf0c24220be5427ae) (PTree5.L5 0x334c0dfd429fe0cd782b23) (PTree5.L5 0x39550d93c370d10e34376c) (PTree5.L5 0x31d80ccc033ee0a8243739)) (PTree5.N5 (PTree5.L5 0x58e9180a8662a1a8e84357) (PTree5.L5 0x47d5121583e590d6a83c7c) (PTree5.L5 0x47eb10df05749101f04858) (PTree5.L5 0x25c80c5ac3b4f0cffc35cd) (PTree5.L5 0x50dc148b44b94156bc3ba7)) (PTree5.N5 (PTree5.L5 0x192b075341f69080ac1a40) (PTree5.L5 0x1b07072342221066981ddd) (PTree5.L5 0x15f504e48147a03e901435) (PTree5.L5 0x1d9e08724246107c50274c) (PTree5.L5 0x23ec09a0c2aeb0b2b41c07)) (PTree5.N5 (PTree5.L5 0x2547079c8206207b74249a) (PTree5.L5 0x37c00ab9c2c5c0aa8c28e7) (PTree5.L5 0x29b10b184260b084b82250) (PTree5.L5 0x305f086643b350ea603774) (PTree5.L5 0x30c70a630379f0afbc3752)) (PTree5.N5 (PTree5.L5 0x2fbf117885079112d04d0c) (PTree5.L5 0x3f690e830351d0fb2c4aad) (PTree5.L5 0x2f62139f044a0120003a54) (PTree5.L5 0x2b3d0d4b42e790bb3c39c2) (PTree5.L5 0x2b6f0824828d60b05027c5))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x199505564163b05ce41518) (PTree5.L5 0x17bb0500413d6041bc15e8) (PTree5.L5 0x224705b142098085581f62) (PTree5.L5 0x16c905f9819eb071e81960) (PTree5.L5 0x1c95060a81698072181dab)) (PTree5.N5 (PTree5.L5 0x44410ff2c3cd10ea542eca) (PTree5.L5 0x37b80d3f841d40ffa42b18) (PTree5.L5 0x21a807e1019f80892821f5) (PTree5.L5 0x2f130c8ac31b20a4e43be0) (PTree5.L5 0x2d6e0afd820f309a603182)) (PTree5.N5 (PTree5.L5 0x2c8a0bab0386a0a8a03835) (PTree5.L5 0x2bdf0ac402278096601c4b) (PTree5.L5 0x4a1c144f0411b138e83229) (PTree5.L5 0x34670c08838fb10f183665) (PTree5.L5 0x3b970fee03a560d4e02b59)) (PTree5.N5 (PTree5.L5 0x1d7b078701e220780c24b1) (PTree5.L5 0x2f210abf41a530bd442575) (PTree5.L5 0x167b056901ae505a781bb1) (PTree5.L5 0x243906484244607ee41df3) (PTree5.L5 0x204f081bc224d0acd428de)) (PTree5.N5 (PTree5.L5 0x290a08db034ec0c8cc2e3c) (PTree5.L5 0x2c3d0ad202e0b0936424f1) (PTree5.L5 0x2462097cc277b075c41d5e) (PTree5.L5 0x31520dfd82e160bd6c2ced) (PTree5.L5 0x297c0ad5c2c7e0bb9423d1))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x969027c40be2023b80a66) (PTree5.L5 0x721015c8070901e9406d0) (PTree5.L5 0xdae029400bc3032a80ad2) (PTree5.L5 0xd6803bc40f8e027080c81) (PTree5.L5 0xaef02ccc09240230c0a33)) (PTree5.N5 (PTree5.L5 0x10fb039dc135d03d301342) (PTree5.L5 0xa9902d180abf032f80cfa) (PTree5.L5 0xed8038f8136903bc00f72) (PTree5.L5 0xe8403dcc0d3f02e340bf2) (PTree5.L5 0x149d05198134e0435c0bb2)) (PTree5.N5 (PTree5.L5 0x144f041fc1b5305f901911) (PTree5.L5 0x1283040b8104c050700f0e) (PTree5.L5 0xf58037640f1f02d5c0e37) (PTree5.L5 0x1ad30427c18540701017eb) (PTree5.L5 0x1435049f815dd067fc1614)) (PTree5.N5 (PTree5.L5 0x1091037441173048140c94) (PTree5.L5 0x11dc04dec0e9e047880f04) (PTree5.L5 0x132a05e14134b04fd812e8) (PTree5.L5 0x133a0456811d2048500ea2) (PTree5.L5 0x119d04a9811cd037c812b3)) (PTree5.N5 (PTree5.L5 0x1dd5053141c27072701a50) (PTree5.L5 0x177207bd0217a08e4424fb) (PTree5.L5 0x192f056d412af0543c1902) (PTree5.L5 0x1673064c0190a05dfc1e63) (PTree5.L5 0xd27044d014a60486812bb))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1dec06bbc1563070441b14) (PTree5.L5 0x1e51090a81c5f08a641de2) (PTree5.L5 0x28f807b6c2429099182c04) (PTree5.L5 0x23e20a92422b007d18210c) (PTree5.L5 0x304a0a0a432d70ba301f36)) (PTree5.N5 (PTree5.L5 0x1dd40990c24d508f241ef1) (PTree5.L5 0x2ce809e5431e80b420288b) (PTree5.L5 0x1e1809b8027890a774293b) (PTree5.L5 0x2520086601f3007cfc27c4) (PTree5.L5 0x1e510945427f809b342c23)) (PTree5.N5 (PTree5.L5 0x1b0306cc41a2607fe420fa) (PTree5.L5 0x2497081302193071ac1d30) (PTree5.L5 0x1a42048b0194c054841683) (PTree5.L5 0x132205b2016680548c13e4) (PTree5.L5 0x26f3077c824e50703425ab)) (PTree5.N5 (PTree5.L5 0x29e0080bc23dd08bec1c7a) (PTree5.L5 0x19d404f401506068741a6c) (PTree5.L5 0x1be005f081cb40767818aa) (PTree5.L5 0x1fce0789418cd0686c1f59) (PTree5.L5 0x1e4b07a341e4b072a01a80)) (PTree5.N5 (PTree5.L5 0x1f4b06d8c227f090b820d7) (PTree5.L5 0x201706adc1968088041c71) (PTree5.L5 0x1b230678c198b05848186b) (PTree5.L5 0x2047054382120091301fc7) (PTree5.L5 0x1f890861c1e7e08c981d72))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1960081ec1901063b01964) (PTree5.L5 0x16c205804111504e1811c8) (PTree5.L5 0x1d19080f419fa0869c1846) (PTree5.L5 0x2067085f424210517c1bda) (PTree5.L5 0x135d05cfc1a0c069fc16f5)) (PTree5.N5 (PTree5.L5 0x109f04c000e8d03968121d) (PTree5.L5 0x16fd05f8816e4072b013d0) (PTree5.L5 0x10fb0532c14aa045500f5c) (PTree5.L5 0x12ce0716c1b79066201a30) (PTree5.L5 0x13c4050c0144e038381570)) (PTree5.N5 (PTree5.L5 0x1894043801b51062701bcb) (PTree5.L5 0x265c09a5022530c1f02515) (PTree5.L5 0x1e85070641e18094c42412) (PTree5.L5 0x3c070ea8c356e0c3b823f9) (PTree5.L5 0x31940a6282b490afc41fe1)) (PTree5.N5 (PTree5.L5 0x1cfe064e81b4f0560c1b7b) (PTree5.L5 0x1e3207ad425ae078501d14) (PTree5.L5 0x184f072f8168307f1c1c54) (PTree5.L5 0x1b2c0578c1d590732016ba) (PTree5.L5 0x1d78078001b7207a401663)) (PTree5.N5 (PTree5.L5 0x173e06d6c1a5a06860189e) (PTree5.L5 0x1752085c01ba006aac1fa1) (PTree5.L5 0x205a0a51426640b0281b0a) (PTree5.L5 0x2759083742743092482e01) (PTree5.L5 0x30f10aa9c1f400c5102ae8)))) (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x4291107743424116f445eb) (PTree5.L5 0x4aa415fc446b41209847ab) (PTree5.L5 0x2f0a104fc3df210d8c33a9) (PTree5.L5 0x40e40dae442a411f90439b) (PTree5.L5 0x36ab10b2042df123643828)) (PTree5.N5 (PTree5.L5 0x36460acc839c60b2b03187) (PTree5.L5 0x2a290c220282e09e882fa7) (PTree5.L5 0x3ef9131202bbd120c04d15) (PTree5.L5 0x39c01225437820df683540) (PTree5.L5 0x3f810e4c83617120104868)) (PTree5.N5 (PTree5.L5 0x85001cefc8a4a1f4c057aa) (PTree5.L5 0x312f10ec04056118284d36) (PTree5.L5 0x512b1761045dc178b04ebe) (PTree5.L5 0x69441be306afc136a46264) (PTree5.L5 0x71a11768053f215f6c5e2e)) (PTree5.N5 (PTree5.L5 0x3db0176ec662d12fc05956) (PTree5.L5 0x68c30f8a0597116be8644e) (PTree5.L5 0x384a0f3c0453a12cc83c81) (PTree5.L5 0x452614a3451bf12e446137) (PTree5.L5 0x388c0e5882a670cf1c3529)) (PTree5.N5 (PTree5.L5 0x28e40831029e109894222d) (PTree5.L5 0x268e0a1d82bfb0cca42f5d) (PTree5.L5 0x2c6e08cbc2164094ac26e0) (PTree5.L5 0x2ec30e8a43223091f437df) (PTree5.L5 0x1aa907258145d065e81a4f))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x222f06e0817a80753820ef) (PTree5.L5 0x220b08ca8299f08d982aee) (PTree5.L5 0x18e806e141da8067941d2b) (PTree5.L5 0x2bb50be8825000a83025ff) (PTree5.L5 0x32b40921026fc0c4243008)) (PTree5.N5 (PTree5.L5 0x1bd709bd0248a08c402340) (PTree5.L5 0x2eb70a2d8370c0ac182d28) (PTree5.L5 0x24f009de02d0a0bc5426e7) (PTree5.L5 0x3edd0f26034480a2844230) (PTree5.L5 0x2f140d55831d40a0ac394e)) (PTree5.N5 (PTree5.L5 0x244a09a381eee08070255e) (PTree5.L5 0x2eb10da102d8b0a7942513) (PTree5.L5 0x2967087f0273f0a33c204a) (PTree5.L5 0x1b5f0868021ff0672c2266) (PTree5.L5 0x276f0953827c6089fc276f)) (PTree5.N5 (PTree5.L5 0x2ff309b502e960c7402848) (PTree5.L5 0x30550a2b42bbb0cf10289a) (PTree5.L5 0x40f80e9d43a9f0ce2034c8) (PTree5.L5 0x27780ca1030470e5d43409) (PTree5.L5 0x337909cb8367f0ca7035ad)) (PTree5.N5 (PTree5.L5 0x2354072ec21b307f282141) (PTree5.L5 0x2ce90a2f42f1908e9c2ac1) (PTree5.L5 0x2a050bd041b680a5782b20) (PTree5.L5 0x21130a7182c4408b1c2507) (PTree5.L5 0x290e0b7082ba60995427b2))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1cf0085381e3b06f281b76) (PTree5.L5 0x1daa0944c1f1d0842421be) (PTree5.L5 0x19d307b941565068281c84) (PTree5.L5 0x2536094881f7609a7c1d69) (PTree5.L5 0x2a6f0b2802b660769028db)) (PTree5.N5 (PTree5.L5 0x1d44075c81c2c090342303) (PTree5.L5 0x273b09984271209ccc2fc5) (PTree5.L5 0x2f280a53020b609bf42f39) (PTree5.L5 0x22450f56c3d990dfdc30c3) (PTree5.L5 0x2a100e0fc2a390d4d02ca7)) (PTree5.N5 (PTree5.L5 0x4f2d163704c4414c343ce9) (PTree5.L5 0x3d490d6ac4150137cc40b2) (PTree5.L5 0x55b2122245334113f0381a) (PTree5.L5 0x3b240c8f8393c101d02ae6) (PTree5.L5 0x21ce0af442ca30a41c2c35)) (PTree5.N5 (PTree5.L5 0x2f5e099503168098ec3365) (PTree5.L5 0x44e60d5b4415b0b8743c30) (PTree5.L5 0x40350f69848da0e9f03bff) (PTree5.L5 0x3bf10e65c2ff80e1643017) (PTree5.L5 0x36020f430386c0ba8439ec)) (PTree5.N5 (PTree5.L5 0x49710e7f036e20f30c492c) (PTree5.L5 0x4438160ec3eaa11b444a2e) (PTree5.L5 0x2cdf0e47430f10e04024d5) (PTree5.L5 0x4d941152052f30e1bc4bf2) (PTree5.L5 0x54c3181e865d71a704414d))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x27bb0c1ac24940bbd4272d) (PTree5.L5 0x238f08000200a057e0242f) (PTree5.L5 0x4e250fec84c560bb54458e) (PTree5.L5 0x2caf0c7c03f1e0c8e83046) (PTree5.L5 0x408b0e4d436140a604385a)) (PTree5.N5 (PTree5.L5 0x208d0842420710a924210e) (PTree5.L5 0x2a2f06a142b980910c2f09) (PTree5.L5 0x163e07680196b072981726) (PTree5.L5 0x1935089fc1e430779021e9) (PTree5.L5 0x21d1097882bd00a7e01f9a)) (PTree5.N5 (PTree5.L5 0x1fa60a578256b093841d4e) (PTree5.L5 0x238d096f81c010835c23c6) (PTree5.L5 0x2360095dc1c7e076582635) (PTree5.L5 0x310e09d3c272909fe825db) (PTree5.L5 0x265d09f28270e0749023bb)) (PTree5.N5 (PTree5.L5 0x12f10568c12ae062f01794) (PTree5.L5 0x187b084f424ea0886023c4) (PTree5.L5 0x1dcd077b8255407c5c19cb) (PTree5.L5 0x19bb0492c1a4806fa41a6f) (PTree5.L5 0x1ae705870168f06c4413ff)) (PTree5.N5 (PTree5.L5 0x2a1d0e55435ba08ccc31fa) (PTree5.L5 0x224e0790c21f808e70200d) (PTree5.L5 0x333a0be702ac80ef90331d) (PTree5.L5 0x23f70797022b70ae20292d) (PTree5.L5 0x3fb71008c37870df6c28ae))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0xf78031000ba0033c40d89) (PTree5.L5 0x1174032d01374041201440) (PTree5.L5 0x9290252009f401c5c08de) (PTree5.L5 0xe3c02da00e95035200be6) (PTree5.L5 0xf5004740107d035b00e16)) (PTree5.N5 (PTree5.L5 0x18f3067f01e9e06274191e) (PTree5.L5 0x16b7056441776047f01060) (PTree5.L5 0x190705e24169704c341733) (PTree5.L5 0x130805d00174806570138d) (PTree5.L5 0x16ee0489c184706160172d)) (PTree5.N5 (PTree5.L5 0x19350587013ea04b541912) (PTree5.L5 0x12e503c28141d03e34113e) (PTree5.L5 0xdfd03730109703ab810e5) (PTree5.L5 0x1ad6057b01a8f03ce81922) (PTree5.L5 0x194504d4c137204a28141b)) (PTree5.N5 (PTree5.L5 0x20c906da81c420823c1852) (PTree5.L5 0x24a609b58253f06c282241) (PTree5.L5 0x1d3a07a5820ca09e3c2098) (PTree5.L5 0x2b9507a142e4e0a1303025) (PTree5.L5 0x112005e441666061881ae1)) (PTree5.N5 (PTree5.L5 0x2393069c01f1a055e820a2) (PTree5.L5 0x22ec091e415a407c901fac) (PTree5.L5 0x1537060681a2e054401399) (PTree5.L5 0x1a4f087601813072f41c76) (PTree5.L5 0x13b004fe80ec3048181282)))) (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x5d4c114004f2c1322048ea) (PTree5.L5 0x3b6d0f7b442040bcbc3bbf) (PTree5.L5 0x4fc9184784413151cc5a64) (PTree5.L5 0x66b21aa2c702d11370589c) (PTree5.L5 0x4c5510b943e9a107b84fcb)) (PTree5.N5 (PTree5.L5 0x31ab0a0602e9f0e7bc37d1) (PTree5.L5 0x55ef1459c531c108443de3) (PTree5.L5 0x50bb1284c406611d0c3eb4) (PTree5.L5 0x32430ba902a370c5bc2be3) (PTree5.L5 0x3bff11a283b980e6c848c3)) (PTree5.N5 (PTree5.L5 0x380e0fb003af012c1846cd) (PTree5.L5 0x501711cdc4917118702e73) (PTree5.L5 0x4fd31142c4c1d121d83c6d) (PTree5.L5 0x35e10e47830b20ef80385b) (PTree5.L5 0x459510d1840f7127e84d8c)) (PTree5.N5 (PTree5.L5 0x63131b870597515d54635a) (PTree5.L5 0x4a1e113c051e91134457bc) (PTree5.L5 0x546b13bd441cf145104446) (PTree5.L5 0x573c16be455c6171744266) (PTree5.L5 0x559d10b9458301858851d2)) (PTree5.N5 (PTree5.L5 0x4d2f171904f220fb544701) (PTree5.L5 0x366c0d1b041580f6043f54) (PTree5.L5 0x42d610b583a7710da43f3a) (PTree5.L5 0x38fc0b9903a4c0aedc399d) (PTree5.L5 0x42830e664462c0dae44529))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x76311617c6fa01c3487680) (PTree5.L5 0x5ca617cb07b761c558712f) (PTree5.L5 0x5cbf1b7e872941e75c70f1) (PTree5.L5 0x68fb1ba544fb915e347235) (PTree5.L5 0x7a481df50950c1fa007976)) (PTree5.N5 (PTree5.L5 0x4f4117ac43dd7153e06292) (PTree5.L5 0x3ba112d3441e30fbfc3897) (PTree5.L5 0x4a8a1124c41581411456b4) (PTree5.L5 0x40a611be837881153439ec) (PTree5.L5 0x2d2e0b2582b2d08a0c3073)) (PTree5.N5 (PTree5.L5 0x674617d98668a1fdc07553) (PTree5.L5 0x97961a560b18d2a7fc9a2f) (PTree5.L5 0x80b22b4b09edb1a2309769) (PTree5.L5 0x5fd61686457c011f746141) (PTree5.L5 0x8be91d4c4a4c3200488a8c)) (PTree5.N5 (PTree5.L5 0x6d091cae0535b20b7076b5) (PTree5.L5 0xd42c3a980c42b385a49493) (PTree5.L5 0xc09527e7894e6239189ead) (PTree5.L5 0xbd0e2c9a0a6c020e7cb551) (PTree5.L5 0x7667279f88991215cc9f9b)) (PTree5.N5 (PTree5.L5 0x4bb6187a8493616ff053f1) (PTree5.L5 0x6ba01eae07a0e16eac60f0) (PTree5.L5 0x7b03187805a4017aa05e13) (PTree5.L5 0x4a21205206ab920a8c7a59) (PTree5.L5 0x432c11064524011dd050c3))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x49de14664444b139e833ba) (PTree5.L5 0x33d60c620373e10c303792) (PTree5.L5 0x3f20107443e1c0e8382dd3) (PTree5.L5 0x372e0bf942e760de442938) (PTree5.L5 0x1d050b63c2954097d827f0)) (PTree5.N5 (PTree5.L5 0x176305ed41ca2063801c1e) (PTree5.L5 0x2216065f42006074e41a5c) (PTree5.L5 0x1fea086fc25780aae42a7e) (PTree5.L5 0x2ad30884c1f6c083d020c0) (PTree5.L5 0x25280b5ec2a980673c2d02)) (PTree5.N5 (PTree5.L5 0x27c309234268006f041e7b) (PTree5.L5 0x29b80cf902c0a0a9242a92) (PTree5.L5 0x26dc09d1c29410a4981ec4) (PTree5.L5 0x27670810421220abec2775) (PTree5.L5 0x264a09f902a6b09d48204a)) (PTree5.N5 (PTree5.L5 0x15ee04ed014c3068dc16f0) (PTree5.L5 0x19f305f8016c006fc81e2f) (PTree5.L5 0x135506080142a05a0818b6) (PTree5.L5 0x10de03eec0f8603c200c04) (PTree5.L5 0x1b97083e01587076542251)) (PTree5.N5 (PTree5.L5 0x2c960c0f030b50a334395c) (PTree5.L5 0x28d908fd0213608ecc2c5e) (PTree5.L5 0x24ad0f7403b2f0d6b834c6) (PTree5.L5 0x24660d2d82cce0f128374e) (PTree5.L5 0x215d07d781e8d0641421dc))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x3f800efd040c00c890304a) (PTree5.L5 0x2f760ffdc3c400f28437a9) (PTree5.L5 0x3e800fdac461c0d68c31ab) (PTree5.L5 0x41040f2383164108c4436f) (PTree5.L5 0x42a014c8c402810f04425e)) (PTree5.N5 (PTree5.L5 0x49e20b3cc477e13edc3d75) (PTree5.L5 0x47ab0dbf037fc0dca83805) (PTree5.L5 0x39500d63c4722129004034) (PTree5.L5 0x3a770aae439790caa0334a) (PTree5.L5 0x2b150c8d425b109cf0308d)) (PTree5.N5 (PTree5.L5 0x4f950f7f8521010d584266) (PTree5.L5 0x6d6317e04465716e9860f4) (PTree5.L5 0x54a212eec51d11547c6af8) (PTree5.L5 0x81601afd084711d7884f5f) (PTree5.L5 0x253b0d934363b0f1143d53)) (PTree5.N5 (PTree5.L5 0x3cf41172849c70eb583374) (PTree5.L5 0x50b115b4456a1196004882) (PTree5.L5 0x39920cd243a240d9443c5b) (PTree5.L5 0x3ba816c38612b11d8054b4) (PTree5.L5 0x6bfc113c85eab178706cb3)) (PTree5.N5 (PTree5.L5 0x32b90ca082bb60d2c43f43) (PTree5.L5 0x3e900e154297d0f27439c8) (PTree5.L5 0x29ec07ea424ac0806c27f7) (PTree5.L5 0x2d980878c2de0098f02578) (PTree5.L5 0x1f020ae702ccc0bd342c8b))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x42371042c427d143d4426f) (PTree5.L5 0x3d190befc31e70c6643b57) (PTree5.L5 0x474a12eb85a2c11e3c5f54) (PTree5.L5 0x67fd0e85052a517b646865) (PTree5.L5 0x3771117f44feb140204214)) (PTree5.N5 (PTree5.L5 0x2f190ccf038720c4302e8b) (PTree5.L5 0x47eb114f8323d126344ba2) (PTree5.L5 0x3eef0fc4431d9105d43552) (PTree5.L5 0x24430d1702bc40c1542c22) (PTree5.L5 0x37fe0d2ec3ed50c9183930)) (PTree5.N5 (PTree5.L5 0x837a202d85fa523258756b) (PTree5.L5 0x60cb130303e6d17c0c52f2) (PTree5.L5 0x6a3425624739e1f6e07804) (PTree5.L5 0x66fb1740c62461f1e07c03) (PTree5.L5 0x8fa71bab0b33b2b268a383)) (PTree5.N5 (PTree5.L5 0x687b1b34865af18c7c7b79) (PTree5.L5 0x6ec316a3074c5198084e28) (PTree5.L5 0x40cb14ef040f514118571b) (PTree5.L5 0x5b88188a84f0717e806777) (PTree5.L5 0x619a1965c518117e00514d)) (PTree5.N5 (PTree5.L5 0x6eb116bd467de1b694841b) (PTree5.L5 0x8cc1205089699218c0673b) (PTree5.L5 0x394c12bb0458812e9c4a42) (PTree5.L5 0x5526190f048b41b4f06100) (PTree5.L5 0x8d031ebbc913d17c5474eb)))) (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x43e115aa45ac9156f85b06) (PTree5.L5 0x547b1765c473e1600c56c1) (PTree5.L5 0x5c0b184ac5dee1c9f45d4c) (PTree5.L5 0x472b17b5856f11246c570f) (PTree5.L5 0x50a40f4f457ba153c44341)) (PTree5.N5 (PTree5.L5 0x4948187904f5413b105a1f) (PTree5.L5 0x85051413c62db1e818744e) (PTree5.L5 0x5a05189806b781fa3c6a6c) (PTree5.L5 0x747122188766f143ac8295) (PTree5.L5 0x499d10d9c4ab4114d43734)) (PTree5.N5 (PTree5.L5 0x4b3611aa03a280e0f0407a) (PTree5.L5 0x4b2f122d45e7d1154c4843) (PTree5.L5 0x344f0db8c33990fcb83e09) (PTree5.L5 0x52ac177044a7617910466a) (PTree5.L5 0x38f1147ec5dfb18d386459)) (PTree5.N5 (PTree5.L5 0x39d70c1902dce0ca742b78) (PTree5.L5 0x36850d4ec31a90aaa02c7e) (PTree5.L5 0x3ce10be004bb8122f44145) (PTree5.L5 0x39420c8c4429a0d2b43da8) (PTree5.L5 0x22b4084a82537088fc1a82)) (PTree5.N5 (PTree5.L5 0xb4082b498a2fa25abc7220) (PTree5.L5 0x890a1946891382005c8b46) (PTree5.L5 0x53c1100205b2f1607c6485) (PTree5.L5 0x93ee1c98079e21ea6c6d49) (PTree5.L5 0x5af31a6ac7a991e6f86682))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x2e0d09a1030c70c6f42518) (PTree5.L5 0x30b70a4cc30030d76c2627) (PTree5.L5 0x3fdd0d02c332d0c52032fa) (PTree5.L5 0x24750b9202ac10c48c2e92) (PTree5.L5 0x31f1097c033cd0ba1032d8)) (PTree5.N5 (PTree5.L5 0x2f9e0cee43d220fc243301) (PTree5.L5 0x3a2c1058c41020fb64522b) (PTree5.L5 0x29b60b92c1c990a6a02f1b) (PTree5.L5 0x54060d8204a79125704666) (PTree5.L5 0x6361196f03cf814bb45a8d)) (PTree5.N5 (PTree5.L5 0x26cc0a1e826f7086503098) (PTree5.L5 0x1852062a42033070ac1eb2) (PTree5.L5 0x217f0915817d1089a42237) (PTree5.L5 0x300e07f7c2c620ad142e8f) (PTree5.L5 0x230608cf41cc8068201d5f)) (PTree5.N5 (PTree5.L5 0x2a3c0a980370d0ac042b08) (PTree5.L5 0x20d109ba42ce90b0982766) (PTree5.L5 0x38c10dba82f3508a1c3d3b) (PTree5.L5 0x2c060da8c31510a4903909) (PTree5.L5 0x2117073d0254b09a441e23)) (PTree5.N5 (PTree5.L5 0x42b0137dc3dfb10a2c37b2) (PTree5.L5 0x45f10db502dd312a8c4110) (PTree5.L5 0x2ed20e2b027860d66c2d32) (PTree5.L5 0x2c390b2a42e5c09d9429b9) (PTree5.L5 0x52f3122e0537f0d3d8484a))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1ecc0b200262708f402ae0) (PTree5.L5 0x38e60daf43e030c5dc302b) (PTree5.L5 0x362f0b1442e160b71c37e4) (PTree5.L5 0x42030ff5c2f8a0fa2032c0) (PTree5.L5 0x269b081b421b608f4c25f9)) (PTree5.N5 (PTree5.L5 0x549510c584c1b112dc4c51) (PTree5.L5 0x3ca60f9b040d90ca343471) (PTree5.L5 0x336212b3441c310ef43ed9) (PTree5.L5 0x38ef0fbac43640d3d034dc) (PTree5.L5 0x43021078c33011178446f3)) (PTree5.N5 (PTree5.L5 0x2f91090fc2da60cad82de4) (PTree5.L5 0x51d70d3944ee3158a84410) (PTree5.L5 0x47aa0f34038020d4003aca) (PTree5.L5 0x3d490d12c456f12a6440de) (PTree5.L5 0x3aa20c0583d4b0cd8832a5)) (PTree5.N5 (PTree5.L5 0x36b40d76c3d850e09023ae) (PTree5.L5 0x2bdf0b7f829630959c2b4a) (PTree5.L5 0x2b0f0b51836620c0d039a1) (PTree5.L5 0x3d510e9dc2e6a0d42437a9) (PTree5.L5 0x35730c79c3b910ceb438d3)) (PTree5.N5 (PTree5.L5 0x28440bcf829ce0c8c830a5) (PTree5.L5 0x23a2086502bc60b3202c42) (PTree5.L5 0x3b4a0f324368b11be03043) (PTree5.L5 0x33570b3a430910cd5c33c8) (PTree5.L5 0x33170d79c35200b0f82a09))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x123604c7011f7057fc1599) (PTree5.L5 0x19ec0834418840732020a4) (PTree5.L5 0x22ef04f4c1c8a082e02293) (PTree5.L5 0x1a2f06264143f04e501673) (PTree5.L5 0x20e50608c1928068b41950)) (PTree5.N5 (PTree5.L5 0xf220508c10d903fc8119f) (PTree5.L5 0x1288045280eda03df412fb) (PTree5.L5 0x195305ae41532042281a5c) (PTree5.L5 0x13ef045e417300495c1577) (PTree5.L5 0xcf502fb0093b030540b8c)) (PTree5.N5 (PTree5.L5 0x260c0ce0027d20a9bc2aaf) (PTree5.L5 0x24ca0aabc2a6208ec01faa) (PTree5.L5 0x38bd0d1d827bb0fab43c48) (PTree5.L5 0x307d0bed823330ca3c2c98) (PTree5.L5 0x164b07efc1eae08bfc1d29)) (PTree5.N5 (PTree5.L5 0x27dc081ec200b0875020b3) (PTree5.L5 0x18c7084101e45065d01e4f) (PTree5.L5 0x1e8b07648176a0704c1552) (PTree5.L5 0x1dda07ec417a2078b01f9b) (PTree5.L5 0x1d690825418cd07a901e34)) (PTree5.N5 (PTree5.L5 0x1b9e06db01f600660c2215) (PTree5.L5 0x287e0b93c1bf5089ac2a7b) (PTree5.L5 0x2240095a82c10094341f57) (PTree5.L5 0x1c2c0b5d8288a0bdec293c) (PTree5.L5 0x19a105ddc1a02060601338))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x275b096b0242e0ad6c23c0) (PTree5.L5 0x30710c92030570992828f5) (PTree5.L5 0x288109a782b020c10c2bee) (PTree5.L5 0x373e09a5c3a190d4c0387f) (PTree5.L5 0x1bdb0867821e60a0e02520)) (PTree5.N5 (PTree5.L5 0x53961309050421386c5ed8) (PTree5.L5 0x40520f6a831c50c79442e9) (PTree5.L5 0x4e091256c4af90fa6c3e73) (PTree5.L5 0x5515166c83c09116344e5b) (PTree5.L5 0x464f0f2d04f7a12d9c4974)) (PTree5.N5 (PTree5.L5 0x24ad098642eee099542d95) (PTree5.L5 0x2c9d123704fe10fdec5030) (PTree5.L5 0x32dd0cc4833080c7d83e30) (PTree5.L5 0x36c211510493a0e88836f8) (PTree5.L5 0x2a960f59032c20d70c3d7a)) (PTree5.N5 (PTree5.L5 0x3a6a123f04a5a0bfcc3fb7) (PTree5.L5 0x477217e704f1a12df45f42) (PTree5.L5 0x64fe125e05a3218b786bfd) (PTree5.L5 0x5194163405c311cb746092) (PTree5.L5 0x6e58226b47d991540c8495)) (PTree5.N5 (PTree5.L5 0x634a19c4c6c1e1ceb84f4c) (PTree5.L5 0x4cfe14fa441680df604a82) (PTree5.L5 0x550713f24657a117785439) (PTree5.L5 0x2c030d5a4390b0e6343a1d) (PTree5.L5 0x6c511be4059cf179b84909)))))

private theorem cert5_k5_verified :
    1416501 ^ 50 * 2 ^ 19 ≤ 1000000 ^ 50 * 5 ^ 19 ∧
    768436 ^ 50 * 2 ^ 19 ≤ 1000000 ^ 50 ∧
    (∀ a ∈ nonMult5Set 5, getV5Tree (5 ^ 4) qDual5Tree_k5 a ≤ 60000) ∧
    (∀ a ∈ nonMult5Set 5,
      1000000 * getV5Tree (5 ^ 4) qDual5Tree_k5 a + 266672 ≤
        1416501 * dualM5 5 (getV5Tree (5 ^ 4) qDual5Tree_k5) a +
        768436 * getV5Tree (5 ^ 4) qDual5Tree_k5 ((2 * a) % 5 ^ 5)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (checkDual5Fn_sound (k := 5) (D := 1000000) (A := 1416501) (B := 768436) (E := 266672) (Qmax := 60000)
      (Q := getV5Tree (5 ^ 4) qDual5Tree_k5) (by decide +kernel)).1
  · exact (checkDual5Fn_sound (k := 5) (D := 1000000) (A := 1416501) (B := 768436) (E := 266672) (Qmax := 60000)
      (Q := getV5Tree (5 ^ 4) qDual5Tree_k5) (by decide +kernel)).2

private theorem hasDual5_k5 : HasKrasikov5DualCert 5 ((19 : ℝ) / 50) := by
  rcases cert5_k5_verified with ⟨hA, hB, _, hdual⟩
  exact ⟨getV5Tree (5 ^ 4) qDual5Tree_k5, 1000000, 1416501, 768436, 266672, by decide, by decide,
    rpow_lower_A5 (by decide) (by decide) hA, rpow_lower_B5 (by decide) (by decide) hB, hdual⟩


private def jPrimal5_0 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_0 : List ℕ := [0, 1329, 1110, 379, 927, 0, 317, 542, 775, 110, 0, 560, 265, 1591, 453, 0, 648, 131, 92, 725, 0, 156, 585, 186, 222]
private theorem primal5_ok_0 :
    ∀ α : ℝ, (13 : ℝ) / 50 ≤ α → α ≤ (33 : ℝ) / 125 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 13) (q₁ := 50) (p₂ := 33) (q₂ := 125)
    (D := 100000) (A₁ := 126902) (B₁ := 83510) (A₂ := 127368) (B₂ := 83279)
    (jFn := fun r => jPrimal5_0.getD r 0) (vFn := fun c => vPrimal5_0.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_1 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_1 : List ℕ := [0, 252, 210, 71, 175, 0, 60, 102, 146, 21, 0, 106, 50, 302, 85, 0, 122, 25, 18, 138, 0, 30, 112, 35, 42]
private theorem primal5_ok_1 :
    ∀ α : ℝ, (33 : ℝ) / 125 ≤ α → α ≤ (67 : ℝ) / 250 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 33) (q₁ := 125) (p₂ := 67) (q₂ := 250)
    (D := 100000) (A₁ := 127368) (B₁ := 83279) (A₂ := 127836) (B₂ := 83049)
    (jFn := fun r => jPrimal5_1.getD r 0) (vFn := fun c => vPrimal5_1.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_2 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_2 : List ℕ := [0, 179, 149, 50, 124, 0, 42, 72, 103, 15, 0, 76, 35, 215, 60, 0, 86, 18, 13, 99, 0, 21, 80, 25, 30]
private theorem primal5_ok_2 :
    ∀ α : ℝ, (67 : ℝ) / 250 ≤ α → α ≤ (7 : ℝ) / 25 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 67) (q₁ := 250) (p₂ := 7) (q₂ := 25)
    (D := 100000) (A₁ := 127836) (B₁ := 83049) (A₂ := 129249) (B₂ := 82361)
    (jFn := fun r => jPrimal5_2.getD r 0) (vFn := fun c => vPrimal5_2.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_3 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_3 : List ℕ := [0, 117, 97, 32, 80, 0, 27, 46, 66, 10, 0, 51, 23, 142, 38, 0, 55, 12, 9, 66, 0, 14, 54, 16, 19]
private theorem primal5_ok_3 :
    ∀ α : ℝ, (7 : ℝ) / 25 ≤ α → α ≤ (33 : ℝ) / 100 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 7) (q₁ := 25) (p₂ := 33) (q₂ := 100)
    (D := 100000) (A₁ := 129249) (B₁ := 82361) (A₂ := 135308) (B₂ := 79555)
    (jFn := fun r => jPrimal5_3.getD r 0) (vFn := fun c => vPrimal5_3.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_4 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_4 : List ℕ := [0, 38, 31, 9, 25, 0, 8, 13, 20, 4, 0, 17, 7, 47, 11, 0, 16, 4, 4, 22, 0, 4, 19, 5, 6]
private theorem primal5_ok_4 :
    ∀ α : ℝ, (33 : ℝ) / 100 ≤ α → α ≤ (9 : ℝ) / 20 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 33) (q₁ := 100) (p₂ := 9) (q₂ := 20)
    (D := 100000) (A₁ := 135308) (B₁ := 79555) (A₂ := 151035) (B₂ := 73206)
    (jFn := fun r => jPrimal5_4.getD r 0) (vFn := fun c => vPrimal5_4.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_5 : List ℕ := [0, 2, 4, 2, 3]
private def vPrimal5_5 : List ℕ := [0, 16, 12, 3, 9, 0, 3, 5, 7, 3, 0, 8, 3, 21, 4, 0, 6, 3, 3, 13, 0, 3, 11, 3, 3]
private theorem primal5_ok_5 :
    ∀ α : ℝ, (9 : ℝ) / 20 ≤ α → α ≤ (163 : ℝ) / 250 → ¬ HasKrasikov5DualCert 2 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 2) (p₁ := 9) (q₁ := 20) (p₂ := 163) (q₂ := 250)
    (D := 100000) (A₁ := 151035) (B₁ := 73206) (A₂ := 181744) (B₂ := 63641)
    (jFn := fun r => jPrimal5_5.getD r 0) (vFn := fun c => vPrimal5_5.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_6 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_6 : List ℕ := [0, 171, 139, 41, 113, 0, 85, 3627, 92, 44, 0, 3334, 81, 194, 2953, 0, 75, 5, 36, 21, 0, 892, 3290, 5, 90, 0, 158, 13, 2520, 5, 0, 32, 61, 5416, 5, 0, 30, 5, 18, 47, 0, 70, 725, 479, 2778, 0, 11, 317, 80, 5, 0, 7695, 129, 5, 11, 0, 2047, 7, 5, 529, 0, 8, 26, 210, 50, 0, 4406, 53, 5, 238, 0, 5, 25, 1098, 5, 0, 15, 5, 39, 6528, 0, 5, 57, 86, 589, 0, 390, 5, 9407, 5, 0, 8, 642, 9, 258, 0, 65, 293, 5, 1351, 0, 5, 6257, 5, 105, 0, 5, 5, 9, 11, 0, 360, 1663, 6, 6, 0, 5, 13, 442, 6, 0, 15, 7, 18, 22]
private theorem primal5_ok_6 :
    ∀ α : ℝ, (3 : ℝ) / 10 ≤ α → α ≤ (38 : ℝ) / 125 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 3) (q₁ := 10) (p₂ := 38) (q₂ := 125)
    (D := 100000) (A₁ := 131640) (B₁ := 81227) (A₂ := 132123) (B₂ := 81002)
    (jFn := fun r => jPrimal5_6.getD r 0) (vFn := fun c => vPrimal5_6.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_7 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_7 : List ℕ := [0, 105, 86, 28, 71, 0, 60, 2231, 58, 38, 0, 2058, 62, 125, 1815, 0, 48, 5, 32, 19, 0, 543, 2042, 6, 71, 0, 102, 13, 1548, 6, 0, 23, 40, 3322, 5, 0, 27, 7, 17, 33, 0, 47, 441, 291, 1743, 0, 13, 193, 66, 5, 0, 4747, 84, 6, 11, 0, 1255, 8, 6, 332, 0, 9, 20, 128, 33, 0, 2701, 45, 5, 153, 0, 5, 23, 670, 6, 0, 14, 6, 27, 4007, 0, 7, 39, 57, 358, 0, 237, 5, 5814, 6, 0, 9, 398, 9, 157, 0, 55, 187, 5, 825, 0, 7, 3853, 7, 69, 0, 6, 6, 10, 10, 0, 230, 1018, 7, 8, 0, 6, 12, 283, 7, 0, 13, 8, 15, 17]
private theorem primal5_ok_7 :
    ∀ α : ℝ, (38 : ℝ) / 125 ≤ α → α ≤ (77 : ℝ) / 250 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 38) (q₁ := 125) (p₂ := 77) (q₂ := 250)
    (D := 100000) (A₁ := 132123) (B₁ := 81002) (A₂ := 132608) (B₂ := 80778)
    (jFn := fun r => jPrimal5_7.getD r 0) (vFn := fun c => vPrimal5_7.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_8 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_8 : List ℕ := [0, 69, 56, 19, 47, 0, 43, 1478, 39, 30, 0, 1377, 46, 85, 1202, 0, 32, 5, 25, 16, 0, 355, 1369, 6, 53, 0, 70, 11, 1023, 6, 0, 17, 27, 2201, 5, 0, 21, 6, 14, 23, 0, 33, 288, 190, 1176, 0, 13, 126, 52, 5, 0, 3172, 57, 5, 10, 0, 828, 8, 6, 223, 0, 7, 15, 84, 23, 0, 1788, 35, 5, 104, 0, 5, 18, 439, 6, 0, 12, 6, 20, 2659, 0, 6, 27, 39, 234, 0, 154, 5, 3894, 5, 0, 8, 266, 8, 102, 0, 43, 128, 5, 542, 0, 6, 2570, 7, 47, 0, 5, 6, 9, 8, 0, 157, 669, 6, 7, 0, 6, 9, 193, 7, 0, 10, 7, 11, 13]
private theorem primal5_ok_8 :
    ∀ α : ℝ, (77 : ℝ) / 250 ≤ α → α ≤ (8 : ℝ) / 25 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 77) (q₁ := 250) (p₂ := 8) (q₂ := 25)
    (D := 100000) (A₁ := 132608) (B₁ := 80778) (A₂ := 134074) (B₂ := 80108)
    (jFn := fun r => jPrimal5_8.getD r 0) (vFn := fun c => vPrimal5_8.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_9 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_9 : List ℕ := [0, 36, 30, 12, 25, 0, 28, 813, 21, 22, 0, 786, 32, 49, 659, 0, 18, 5, 19, 12, 0, 187, 782, 5, 37, 0, 41, 9, 557, 5, 0, 11, 15, 1215, 5, 0, 16, 6, 11, 14, 0, 20, 151, 99, 678, 0, 12, 65, 38, 5, 0, 1804, 34, 5, 8, 0, 447, 6, 5, 128, 0, 6, 10, 44, 13, 0, 982, 26, 5, 61, 0, 5, 14, 232, 6, 0, 9, 5, 13, 1476, 0, 6, 17, 23, 122, 0, 80, 5, 2231, 5, 0, 7, 149, 6, 53, 0, 31, 74, 5, 289, 0, 5, 1453, 6, 28, 0, 5, 5, 7, 7, 0, 92, 359, 6, 6, 0, 5, 7, 113, 6, 0, 8, 6, 8, 9]
private theorem primal5_ok_9 :
    ∀ α : ℝ, (8 : ℝ) / 25 ≤ α → α ≤ (37 : ℝ) / 100 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 8) (q₁ := 25) (p₂ := 37) (q₂ := 100)
    (D := 100000) (A₁ := 134074) (B₁ := 80108) (A₂ := 140360) (B₂ := 77380)
    (jFn := fun r => jPrimal5_9.getD r 0) (vFn := fun c => vPrimal5_9.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_10 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_10 : List ℕ := [0, 5, 4, 4, 4, 0, 10, 139, 4, 10, 0, 149, 14, 11, 114, 0, 4, 4, 8, 5, 0, 28, 157, 4, 17, 0, 9, 4, 94, 4, 0, 4, 4, 205, 4, 0, 7, 4, 4, 4, 0, 4, 22, 14, 149, 0, 10, 9, 19, 4, 0, 336, 7, 4, 4, 0, 73, 4, 4, 29, 0, 4, 4, 6, 4, 0, 165, 12, 4, 14, 0, 4, 6, 35, 4, 0, 4, 4, 4, 255, 0, 4, 4, 5, 18, 0, 11, 4, 426, 4, 0, 4, 29, 4, 7, 0, 15, 18, 4, 45, 0, 4, 266, 4, 6, 0, 4, 4, 4, 4, 0, 23, 57, 4, 4, 0, 4, 4, 29, 4, 0, 4, 4, 4, 4]
private theorem primal5_ok_10 :
    ∀ α : ℝ, (37 : ℝ) / 100 ≤ α → α ≤ (12 : ℝ) / 25 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 37) (q₁ := 100) (p₂ := 12) (q₂ := 25)
    (D := 100000) (A₁ := 140360) (B₁ := 77380) (A₂ := 155244) (B₂ := 71699)
    (jFn := fun r => jPrimal5_10.getD r 0) (vFn := fun c => vPrimal5_10.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5_11 : List ℕ := [0, 2, 4, 1, 3, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 2, 3, 4, 1, 0, 1, 0, 1, 0]
private def vPrimal5_11 : List ℕ := [0, 3, 3, 3, 3, 0, 8, 44, 3, 6, 0, 61, 11, 5, 37, 0, 3, 3, 5, 3, 0, 8, 68, 3, 13, 0, 4, 3, 32, 3, 0, 3, 3, 63, 3, 0, 4, 3, 3, 3, 0, 3, 6, 4, 71, 0, 8, 3, 14, 3, 0, 120, 3, 3, 3, 0, 23, 3, 3, 14, 0, 3, 3, 3, 3, 0, 50, 8, 3, 6, 0, 3, 3, 10, 3, 0, 3, 3, 3, 81, 0, 3, 3, 3, 5, 0, 3, 3, 160, 3, 0, 3, 13, 3, 3, 0, 11, 8, 3, 13, 0, 3, 91, 3, 3, 0, 3, 3, 3, 3, 0, 11, 17, 3, 3, 0, 3, 3, 15, 3, 0, 3, 3, 3, 3]
private theorem primal5_ok_11 :
    ∀ α : ℝ, (12 : ℝ) / 25 ≤ α → α ≤ (163 : ℝ) / 250 → ¬ HasKrasikov5DualCert 3 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 3) (p₁ := 12) (q₁ := 25) (p₂ := 163) (q₂ := 250)
    (D := 100000) (A₁ := 155244) (B₁ := 71699) (A₂ := 181744) (B₂ := 63641)
    (jFn := fun r => jPrimal5_11.getD r 0) (vFn := fun c => vPrimal5_11.getD c 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5Tree_12 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x4098) (PTree5.L5 0x2451) (PTree5.L5 0x4889) (PTree5.L5 0x32c0) (PTree5.L5 0x801)) (PTree5.N5 (PTree5.L5 0x4848) (PTree5.L5 0x20c2) (PTree5.L5 0x2102) (PTree5.L5 0x1111) (PTree5.L5 0x48a2)) (PTree5.N5 (PTree5.L5 0x3459) (PTree5.L5 0x40e0) (PTree5.L5 0x4684) (PTree5.L5 0x2523) (PTree5.L5 0x2459)) (PTree5.N5 (PTree5.L5 0x28a0) (PTree5.L5 0x3854) (PTree5.L5 0x100c) (PTree5.L5 0x4720) (PTree5.L5 0x300c)))
private def vPrimal5Tree_12 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x8d000140005006c80036) (PTree5.L5 0x4b40075c00050003c0005) (PTree5.L5 0x50005465570001401e2) (PTree5.L5 0x9000dc0104000141298) (PTree5.L5 0x2500014002b000280027)) (PTree5.N5 (PTree5.L5 0x5001180354010500005) (PTree5.L5 0x600014015d0017c0249) (PTree5.L5 0x4d000140007066100005) (PTree5.L5 0x50003000910001402de) (PTree5.L5 0x5000280100000280115)) (PTree5.N5 (PTree5.L5 0x4ce00018002e0002c0006) (PTree5.L5 0x8500a4c00050ae68000f) (PTree5.L5 0x12001740010000140066) (PTree5.L5 0xb0058c0005000140453) (PTree5.L5 0x8a00018001f000140c0a)) (PTree5.N5 (PTree5.L5 0x3a000140005002b00523) (PTree5.L5 0x90001401d8003ac000b) (PTree5.L5 0xb0e6d40005002fc0005) (PTree5.L5 0x753000180018001f00005) (PTree5.L5 0x1300038001200b000005)) (PTree5.N5 (PTree5.L5 0x602c4800050080c0005) (PTree5.L5 0x5000200049000140130) (PTree5.L5 0x7001bc00050001c026c) (PTree5.L5 0x1500078014f01a540005) (PTree5.L5 0x280039c00050001400d8))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x5001c40158000140034) (PTree5.L5 0x800014002c03ae000ce) (PTree5.L5 0x500ee0000d0070c0005) (PTree5.L5 0x26000240005000800023) (PTree5.L5 0x585e00014000500048017e)) (PTree5.N5 (PTree5.L5 0xa002602db0000140005) (PTree5.L5 0x5000bc008900014064d) (PTree5.L5 0x5cb001a40006000140014) (PTree5.L5 0x1760002000bb000140486) (PTree5.L5 0x10008b800f300014000f)) (PTree5.N5 (PTree5.L5 0x2a20001403e8000e00005) (PTree5.L5 0x500014000b00914007a) (PTree5.L5 0x11b00018004c0001401cf) (PTree5.L5 0x500024000900370016a) (PTree5.L5 0x7000f81448000140005)) (PTree5.N5 (PTree5.L5 0x60001c0059025c40005) (PTree5.L5 0x500018019f023000005) (PTree5.L5 0x18014d00019000140109) (PTree5.L5 0x3a0001400050001c035a) (PTree5.L5 0x200001400b7002c80005)) (PTree5.N5 (PTree5.L5 0x2500f341508000140005) (PTree5.L5 0x1100014011a00db00005) (PTree5.L5 0x5001a822a800828000d) (PTree5.L5 0x7600014000602610001a) (PTree5.L5 0x14000400005001280051))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x570007c0005010d40005) (PTree5.L5 0x507ad00060000200005) (PTree5.L5 0xc0002c0005004dc015e) (PTree5.L5 0x7003ac02e3000140076) (PTree5.L5 0x6002b8039f000380005)) (PTree5.N5 (PTree5.L5 0x500364004800014002e) (PTree5.L5 0x47dc003c0000d000140005) (PTree5.L5 0x700de80017000580005) (PTree5.L5 0xa009500005000140129) (PTree5.L5 0x9440007400050001c0083)) (PTree5.N5 (PTree5.L5 0x21e0004805f2000140005) (PTree5.L5 0x4400014000a0052016f1) (PTree5.L5 0xb200014003b000140224) (PTree5.L5 0x51e3f80261000640005) (PTree5.L5 0x25000d4003000014000b)) (PTree5.N5 (PTree5.L5 0x3410069000a8000140011) (PTree5.L5 0x1c1000140005000140578) (PTree5.L5 0x614000e40006000180005) (PTree5.L5 0x1600014007f001d00005) (PTree5.L5 0x5000980f3c000180005)) (PTree5.N5 (PTree5.L5 0x90001400050016c016c) (PTree5.L5 0x250214c0005006980005) (PTree5.L5 0x6000140005038080029) (PTree5.L5 0x70001400f30022c0008) (PTree5.L5 0x310001801080048c0005))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x111000140005001680030) (PTree5.L5 0x57000680008000700005) (PTree5.L5 0x240001c0ba90001400a4) (PTree5.L5 0x58f20003c0005004bc0005) (PTree5.L5 0xb00014016e00bc40005)) (PTree5.N5 (PTree5.L5 0x20a00014041d0034c0015) (PTree5.L5 0x4700018077d000180005) (PTree5.L5 0x2f0001c000500c8c0005) (PTree5.L5 0x1550001406eb000140005) (PTree5.L5 0x1b002500005000140092)) (PTree5.N5 (PTree5.L5 0x2565000240005001e40005) (PTree5.L5 0x12800014000700e780095) (PTree5.L5 0x6d000140005000980502) (PTree5.L5 0xe0001401b9000340180) (PTree5.L5 0x6012500005001780011)) (PTree5.N5 (PTree5.L5 0x50067400550002c1b69) (PTree5.L5 0x1bfd0007c000500c080005) (PTree5.L5 0x2a401e180005000540005) (PTree5.L5 0xdf0010402b5000140005) (PTree5.L5 0x17000f0000d001040005)) (PTree5.N5 (PTree5.L5 0x47f00854002d000140005) (PTree5.L5 0x5002bc0008004940008) (PTree5.L5 0xa0001401cc000140069) (PTree5.L5 0x6000140032000141194) (PTree5.L5 0x3d00490000500018016f))))
private theorem primal5_ok_12 :
    ∀ α : ℝ, (17 : ℝ) / 50 ≤ α → α ≤ (7 : ℝ) / 20 → ¬ HasKrasikov5DualCert 4 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 4) (p₁ := 17) (q₁ := 50) (p₂ := 7) (q₂ := 20)
    (D := 100000) (A₁ := 136554) (B₁ := 79006) (A₂ := 137811) (B₂ := 78460)
    (jFn := getJ5Tree (5 ^ 2) jPrimal5Tree_12)
    (vFn := getV5Tree (5 ^ 3) vPrimal5Tree_12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5Tree_13 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x4098) (PTree5.L5 0x2451) (PTree5.L5 0x4889) (PTree5.L5 0x32c0) (PTree5.L5 0x801)) (PTree5.N5 (PTree5.L5 0x4848) (PTree5.L5 0x20c2) (PTree5.L5 0x2102) (PTree5.L5 0x1111) (PTree5.L5 0x48a2)) (PTree5.N5 (PTree5.L5 0x3459) (PTree5.L5 0x40e0) (PTree5.L5 0x4684) (PTree5.L5 0x2523) (PTree5.L5 0x2459)) (PTree5.N5 (PTree5.L5 0x28a0) (PTree5.L5 0x3854) (PTree5.L5 0x100c) (PTree5.L5 0x4720) (PTree5.L5 0x300c)))
private def vPrimal5Tree_13 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x38000140005002540022) (PTree5.L5 0x1b4003040005000280005) (PTree5.L5 0x50002826070001400af) (PTree5.L5 0x60005c00650001406b7) (PTree5.L5 0x1d0001400170001c0011)) (PTree5.N5 (PTree5.L5 0x500064014e006e40005) (PTree5.L5 0x5000140089000a400f1) (PTree5.L5 0x1d000140005024b00005) (PTree5.L5 0x50001c0045000140100) (PTree5.L5 0x50001c006d000180067)) (PTree5.N5 (PTree5.L5 0x1c50001400130002c0005) (PTree5.L5 0x34004100005040540008) (PTree5.L5 0xa0009c000d000140035) (PTree5.L5 0xb002340005000140183) (PTree5.L5 0x37000140013000140478)) (PTree5.N5 (PTree5.L5 0x18000140005000f001e5) (PTree5.L5 0x70001400a800190000b) (PTree5.L5 0x70549c0005001140005) (PTree5.L5 0x29d00014000b000d00005) (PTree5.L5 0xc00030000a004240005)) (PTree5.N5 (PTree5.L5 0x500fd40005003140005) (PTree5.L5 0x500018002900014006e) (PTree5.L5 0x5000a80005000180108) (PTree5.L5 0x1000034008200a980005) (PTree5.L5 0x12001780005000140062))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x5000b40076000140023) (PTree5.L5 0x6000140013015300051) (PTree5.L5 0x50055c0009002e00005) (PTree5.L5 0x1f0001800050003c0013) (PTree5.L5 0x20f100014000500024008a)) (PTree5.N5 (PTree5.L5 0x6000dc10a5000140005) (PTree5.L5 0x5000500030000140259) (PTree5.L5 0x20e000c0000500014000a) (PTree5.L5 0x850001800500001401d9) (PTree5.L5 0xa003440066000140008)) (PTree5.N5 (PTree5.L5 0x1070001401b6000540005) (PTree5.L5 0x500014000700328003e) (PTree5.L5 0x730001400210001400be) (PTree5.L5 0x5000180007001480098) (PTree5.L5 0x5000600743000140005)) (PTree5.N5 (PTree5.L5 0x500014002200dfc0005) (PTree5.L5 0x50001400a200c700005) (PTree5.L5 0x1400854000b000140067) (PTree5.L5 0x22000140005000140151) (PTree5.L5 0xf00014004b001500005)) (PTree5.N5 (PTree5.L5 0x10005900806000140005) (PTree5.L5 0x10000140070004c00005) (PTree5.L5 0x5000a80cbe003340007) (PTree5.L5 0x3300014000500e080010) (PTree5.L5 0x120002400050007c002a))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1f000380005006a40005) (PTree5.L5 0x502c740024000180005) (PTree5.L5 0x80001c0005002000083) (PTree5.L5 0x6001500132000140033) (PTree5.L5 0x50013c0146000200005)) (PTree5.N5 (PTree5.L5 0x50012c001e000140023) (PTree5.L5 0x1a6a0015c0007000140005) (PTree5.L5 0x600544000d0002c0005) (PTree5.L5 0x700354000500014007f) (PTree5.L5 0x353000340005000140033)) (PTree5.N5 (PTree5.L5 0xdc0002c022b000140005) (PTree5.L5 0x1b000140006002000856) (PTree5.L5 0x470001400220001400bd) (PTree5.L5 0x50b63000dd0002c0005) (PTree5.L5 0x1b000700015000140007)) (PTree5.N5 (PTree5.L5 0x14a0027c0041000140008) (PTree5.L5 0xb30001400050001401ec) (PTree5.L5 0x2400005c0005000140005) (PTree5.L5 0xb000140042000c00005) (PTree5.L5 0x50005805b0000140005)) (PTree5.N5 (PTree5.L5 0x6000140005000d0007e) (PTree5.L5 0xf00d7c0005002900005) (PTree5.L5 0x5000140005014240010) (PTree5.L5 0x600014006c000d00006) (PTree5.L5 0x16000140073001dc0005))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x5e000140005000940023) (PTree5.L5 0x30000340006000400005) (PTree5.L5 0x1000014042f000140040) (PTree5.L5 0x20ca000200005001b40005) (PTree5.L5 0x8000140098004380005)) (PTree5.N5 (PTree5.L5 0xc10001401a3001480009) (PTree5.L5 0x1c0001402c6000140005) (PTree5.L5 0x1b000140005005440005) (PTree5.L5 0x88000140271000140005) (PTree5.L5 0xd00124000500014003c)) (PTree5.N5 (PTree5.L5 0xda5000180005000b00005) (PTree5.L5 0x69000140006005f00040) (PTree5.L5 0x260001400050004401df) (PTree5.L5 0x90001400a5000200099) (PTree5.L5 0x5006780005000bc0009)) (PTree5.N5 (PTree5.L5 0x5002880022000180a07) (PTree5.L5 0xaf2000340005004640005) (PTree5.L5 0x10e00b080005000340005) (PTree5.L5 0x590008800f0000140005) (PTree5.L5 0x16000680008000880005)) (PTree5.N5 (PTree5.L5 0x1f70033c0011000140005) (PTree5.L5 0x5001040006001fc0006) (PTree5.L5 0x60001400a0000140038) (PTree5.L5 0x5000140014000140657) (PTree5.L5 0x1b001e80005000140096))))
private theorem primal5_ok_13 :
    ∀ α : ℝ, (7 : ℝ) / 20 ≤ α → α ≤ (37 : ℝ) / 100 → ¬ HasKrasikov5DualCert 4 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 4) (p₁ := 7) (q₁ := 20) (p₂ := 37) (q₂ := 100)
    (D := 100000) (A₁ := 137811) (B₁ := 78460) (A₂ := 140360) (B₂ := 77380)
    (jFn := getJ5Tree (5 ^ 2) jPrimal5Tree_13)
    (vFn := getV5Tree (5 ^ 3) vPrimal5Tree_13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5Tree_14 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x4098) (PTree5.L5 0x2451) (PTree5.L5 0x4889) (PTree5.L5 0x32c0) (PTree5.L5 0x801)) (PTree5.N5 (PTree5.L5 0x4848) (PTree5.L5 0x20c2) (PTree5.L5 0x2102) (PTree5.L5 0x1111) (PTree5.L5 0x48a2)) (PTree5.N5 (PTree5.L5 0x3459) (PTree5.L5 0x40e0) (PTree5.L5 0x4684) (PTree5.L5 0x2523) (PTree5.L5 0x2459)) (PTree5.N5 (PTree5.L5 0x28a0) (PTree5.L5 0x3854) (PTree5.L5 0x100c) (PTree5.L5 0x4720) (PTree5.L5 0x300c)))
private def vPrimal5Tree_14 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x1b000100004000e0001b) (PTree5.L5 0xb50018c0004000200004) (PTree5.L5 0x40001810e7000100048) (PTree5.L5 0x500030002f0001002c6) (PTree5.L5 0x1900010000f00014000a)) (PTree5.N5 (PTree5.L5 0x40002c00a1003b00004) (PTree5.L5 0x500010004200058007a) (PTree5.L5 0xd00010000500f040004) (PTree5.L5 0x400014002a000100064) (PTree5.L5 0x400018003b00014002d)) (PTree5.N5 (PTree5.L5 0xc200014000a0002c0005) (PTree5.L5 0x19001ec000401bb00005) (PTree5.L5 0x700050000b000100023) (PTree5.L5 0xb001140004000100096) (PTree5.L5 0x1b00014000d0001001f2)) (PTree5.N5 (PTree5.L5 0xd0001000040005c00d1) (PTree5.L5 0x6000100044000d8000b) (PTree5.L5 0x5023e80004000740004) (PTree5.L5 0x10e000140007000700004) (PTree5.L5 0x80002c0006001dc0004)) (PTree5.N5 (PTree5.L5 0x50066400040016c0004) (PTree5.L5 0x400014001e00010002e) (PTree5.L5 0x50004c000400014008f) (PTree5.L5 0xd0001c003d005400004) (PTree5.L5 0xb000bc0005000100039))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x400058002d00010001c) (PTree5.L5 0x500010000a008b00025) (PTree5.L5 0x4002340007001740004) (PTree5.L5 0x1b00014000400024000d) (PTree5.L5 0xe74000100004000180039)) (PTree5.N5 (PTree5.L5 0x50005c06fb000100004) (PTree5.L5 0x40002c0013000100109) (PTree5.L5 0xd2000740005000100006) (PTree5.L5 0x3600014002b0001000f0) (PTree5.L5 0x7001740036000100006)) (PTree5.N5 (PTree5.L5 0x7e0001000f5000280004) (PTree5.L5 0x4000100005001380028) (PTree5.L5 0x3b000140012000100060) (PTree5.L5 0x4000140006000900050) (PTree5.L5 0x50002c02f3000100004)) (PTree5.N5 (PTree5.L5 0x5000140010006100004) (PTree5.L5 0x400010004e004f80004) (PTree5.L5 0x12004140006000100030) (PTree5.L5 0x180001000040001400a3) (PTree5.L5 0x9000100025000cc0005)) (PTree5.N5 (PTree5.L5 0x90025c03b0000100005) (PTree5.L5 0x10000100036001d40004) (PTree5.L5 0x4000500573001840005) (PTree5.L5 0x1c00010000500608000b) (PTree5.L5 0x1000018000400040001c))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0xd0002000040033c0004) (PTree5.L5 0x40126c0010000140004) (PTree5.L5 0x6000140004001080039) (PTree5.L5 0x500088009d00010001b) (PTree5.L5 0x4000b40080000180004)) (PTree5.N5 (PTree5.L5 0x400074000f00010001e) (PTree5.L5 0xb46000900005000100004) (PTree5.L5 0x50026000090001c0004) (PTree5.L5 0x6001580004000100045) (PTree5.L5 0x15c000200004000140018)) (PTree5.N5 (PTree5.L5 0x700002400e9000100004) (PTree5.L5 0xe000100005000f0037c) (PTree5.L5 0x2200010001a000100048) (PTree5.L5 0x405178005c0001c0005) (PTree5.L5 0x1800048000b000100005)) (PTree5.N5 (PTree5.L5 0x9e00124001e000100006) (PTree5.L5 0x580001000040001000c0) (PTree5.L5 0xfa0002c0005000140004) (PTree5.L5 0x700010002c000600004) (PTree5.L5 0x4000400282000140004)) (PTree5.N5 (PTree5.L5 0x5000100004000940031) (PTree5.L5 0x8006c80004001340004) (PTree5.L5 0x50001000040083c0008) (PTree5.L5 0x500010003d0005c0005) (PTree5.L5 0xd000140040000ec0004))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x2400010000400048001d) (PTree5.L5 0x220002000050002c0004) (PTree5.L5 0x90001401b600010001e) (PTree5.L5 0xe14000180004000b40004) (PTree5.L5 0x6000100050001b80004)) (PTree5.N5 (PTree5.L5 0x550001000cb000980006) (PTree5.L5 0xd000140133000140004) (PTree5.L5 0x13000140004002cc0004) (PTree5.L5 0x440001000f7000100004) (PTree5.L5 0x8000bc000400014001e)) (PTree5.N5 (PTree5.L5 0x5be0001400040004c0004) (PTree5.L5 0x2a000100005003040022) (PTree5.L5 0x100001000040002400d4) (PTree5.L5 0x700010004900018004c) (PTree5.L5 0x4002900004000780006)) (PTree5.N5 (PTree5.L5 0x400130001100014043e) (PTree5.L5 0x53f000200004001d80005) (PTree5.L5 0x87004b00004000280004) (PTree5.L5 0x2b00060005b000100004) (PTree5.L5 0x140003800060005c0004)) (PTree5.N5 (PTree5.L5 0x118001880008000100004) (PTree5.L5 0x4000740005001140005) (PTree5.L5 0x500010003d000100026) (PTree5.L5 0x500010000a00010029c) (PTree5.L5 0xf00100000400014004b))))
private theorem primal5_ok_14 :
    ∀ α : ℝ, (37 : ℝ) / 100 ≤ α → α ≤ (41 : ℝ) / 100 → ¬ HasKrasikov5DualCert 4 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 4) (p₁ := 37) (q₁ := 100) (p₂ := 41) (q₂ := 100)
    (D := 100000) (A₁ := 140360) (B₁ := 77380) (A₂ := 145599) (B₂ := 75264)
    (jFn := getJ5Tree (5 ^ 2) jPrimal5Tree_14)
    (vFn := getV5Tree (5 ^ 3) vPrimal5Tree_14)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5Tree_15 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x4098) (PTree5.L5 0x2451) (PTree5.L5 0x4889) (PTree5.L5 0x32c0) (PTree5.L5 0x801)) (PTree5.N5 (PTree5.L5 0x4848) (PTree5.L5 0x20c2) (PTree5.L5 0x2102) (PTree5.L5 0x1111) (PTree5.L5 0x48a2)) (PTree5.N5 (PTree5.L5 0x3459) (PTree5.L5 0x40e0) (PTree5.L5 0x4684) (PTree5.L5 0x2523) (PTree5.L5 0x2459)) (PTree5.N5 (PTree5.L5 0x28a0) (PTree5.L5 0x3854) (PTree5.L5 0x100c) (PTree5.L5 0x4720) (PTree5.L5 0x300c)))
private def vPrimal5Tree_15 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0xa0001000040003c0015) (PTree5.L5 0x3d000bc0004000100004) (PTree5.L5 0x4000100691000100018) (PTree5.L5 0x40001400110001000ed) (PTree5.L5 0x15000100008000100004)) (PTree5.N5 (PTree5.L5 0x400010004b001d40004) (PTree5.L5 0x400010001c000280037) (PTree5.L5 0x5000100004004e00004) (PTree5.L5 0x400010001800010001e) (PTree5.L5 0x400010001d000100010)) (PTree5.N5 (PTree5.L5 0x44000100004000280004) (PTree5.L5 0xa000c0000400a1c0004) (PTree5.L5 0x400020000a000100015) (PTree5.L5 0xa0006c000400010002b) (PTree5.L5 0xd0001000080001000b9)) (PTree5.N5 (PTree5.L5 0x50001000040001c004f) (PTree5.L5 0x40001000150006c000a) (PTree5.L5 0x400ca00004000280004) (PTree5.L5 0x58000100004000300004) (PTree5.L5 0x4000280004000b40004)) (PTree5.N5 (PTree5.L5 0x40020000040008c0004) (PTree5.L5 0x4000100013000100011) (PTree5.L5 0x40001c0004000100047) (PTree5.L5 0xa000100019002480004) (PTree5.L5 0x50004c000400010001d))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x400020000c000100016) (PTree5.L5 0x4000100004002e4000d) (PTree5.L5 0x4000b80004000a80004) (PTree5.L5 0x16000100004000100007) (PTree5.L5 0x575000100004000100013)) (PTree5.N5 (PTree5.L5 0x4000200266000100004) (PTree5.L5 0x4000100006000100069) (PTree5.L5 0x430003c0004000100004) (PTree5.L5 0x1000010001500010006b) (PTree5.L5 0x400088001b000100004)) (PTree5.N5 (PTree5.L5 0x39000100080000100004) (PTree5.L5 0x40001000040005c0018) (PTree5.L5 0x1b00010000800010002a) (PTree5.L5 0x4000100004000340025) (PTree5.L5 0x40001000f1000100004)) (PTree5.N5 (PTree5.L5 0x40001000060022c0004) (PTree5.L5 0x4000100021001840004) (PTree5.L5 0xe001b80004000100013) (PTree5.L5 0xf000100004000100044) (PTree5.L5 0x400010000f000700004)) (PTree5.N5 (PTree5.L5 0x4000d0018b000100004) (PTree5.L5 0xe000100015000840004) (PTree5.L5 0x40002001f6000940004) (PTree5.L5 0x10000100004002300007) (PTree5.L5 0xe0001000040001c0010))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x40001000040018c0004) (PTree5.L5 0x40062c0006000100004) (PTree5.L5 0x4000100004000780014) (PTree5.L5 0x400028004800010000d) (PTree5.L5 0x40005c0027000100004)) (PTree5.N5 (PTree5.L5 0x4000200006000100018) (PTree5.L5 0x405000300004000100004) (PTree5.L5 0x4000ec0005000100004) (PTree5.L5 0x40006c0004000100023) (PTree5.L5 0x74000100004000100008)) (PTree5.N5 (PTree5.L5 0x36000140050000100004) (PTree5.L5 0x6000100004000580133) (PTree5.L5 0xd000100013000100013) (PTree5.L5 0x401fe4001f000100004) (PTree5.L5 0x13000280005000100004)) (PTree5.N5 (PTree5.L5 0x3f0007c000c000100004) (PTree5.L5 0x23000100004000100038) (PTree5.L5 0x5a000100004000100004) (PTree5.L5 0x400010001b000280004) (PTree5.L5 0x40002800f5000100004)) (PTree5.N5 (PTree5.L5 0x400010000400060000e) (PTree5.L5 0x4003040004000840004) (PTree5.L5 0x4000100004002a80004) (PTree5.L5 0x4000100020000200004) (PTree5.L5 0x600010001e000640004))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0xa0001000040001c0017) (PTree5.L5 0x17000100004000180004) (PTree5.L5 0x400010009200010000a) (PTree5.L5 0x5130001000040003c0004) (PTree5.L5 0x40001000260008c0004)) (PTree5.N5 (PTree5.L5 0x210001000530003c0004) (PTree5.L5 0x500010006f000100004) (PTree5.L5 0xc0001000040015c0004) (PTree5.L5 0x1f00010004a000100004) (PTree5.L5 0x40006c000400010000c)) (PTree5.N5 (PTree5.L5 0x1fd0001000040001c0004) (PTree5.L5 0xd0001000040015c0010) (PTree5.L5 0x5000100004000100055) (PTree5.L5 0x400010001a000100020) (PTree5.L5 0x4000cc0004000480004)) (PTree5.N5 (PTree5.L5 0x4000700007000100180) (PTree5.L5 0x249000100004000a00004) (PTree5.L5 0x40001a80004000180004) (PTree5.L5 0x10000440019000100004) (PTree5.L5 0x11000180004000340004)) (PTree5.N5 (PTree5.L5 0x8d000ac0004000100004) (PTree5.L5 0x4000280004000880004) (PTree5.L5 0x4000100012000100018) (PTree5.L5 0x40001000040001000da) (PTree5.L5 0x7000780004000100020))))
private theorem primal5_ok_15 :
    ∀ α : ℝ, (41 : ℝ) / 100 ≤ α → α ≤ (1 : ℝ) / 2 → ¬ HasKrasikov5DualCert 4 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 4) (p₁ := 41) (q₁ := 100) (p₂ := 1) (q₂ := 2)
    (D := 100000) (A₁ := 145599) (B₁ := 75264) (A₂ := 158115) (B₂ := 70712)
    (jFn := getJ5Tree (5 ^ 2) jPrimal5Tree_15)
    (vFn := getV5Tree (5 ^ 3) vPrimal5Tree_15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jPrimal5Tree_16 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x4098) (PTree5.L5 0x2451) (PTree5.L5 0x4889) (PTree5.L5 0x32c0) (PTree5.L5 0x801)) (PTree5.N5 (PTree5.L5 0x4848) (PTree5.L5 0x20c2) (PTree5.L5 0x2102) (PTree5.L5 0x1111) (PTree5.L5 0x48a2)) (PTree5.N5 (PTree5.L5 0x3459) (PTree5.L5 0x40e0) (PTree5.L5 0x4684) (PTree5.L5 0x2523) (PTree5.L5 0x2459)) (PTree5.N5 (PTree5.L5 0x28a0) (PTree5.L5 0x3854) (PTree5.L5 0x100c) (PTree5.L5 0x4720) (PTree5.L5 0x300c)))
private def vPrimal5Tree_16 : PTree5 := (PTree5.N5 (PTree5.N5 (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0)) (PTree5.N5 (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0) (PTree5.L5 0x0))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x50000c000300010000f) (PTree5.L5 0x140006800030000c0003) (PTree5.L5 0x30000c02c10000c0008) (PTree5.L5 0x30000c00060000c004e) (PTree5.L5 0xf0000c00050000c0003)) (PTree5.N5 (PTree5.L5 0x30000c0029001000003) (PTree5.L5 0x30000c000d000140019) (PTree5.L5 0x30000c0003001840003) (PTree5.L5 0x30000c000f0000c0008) (PTree5.L5 0x30000c00110000c0006)) (PTree5.N5 (PTree5.L5 0x1a0000c0003000200003) (PTree5.L5 0x4000480003003dc0003) (PTree5.L5 0x30000c00080000c000d) (PTree5.L5 0x80003400030000c000b) (PTree5.L5 0x80000c00050000c004b)) (PTree5.N5 (PTree5.L5 0x30000c00030000c001f) (PTree5.L5 0x30000c00060003c0008) (PTree5.L5 0x30047800030000c0003) (PTree5.L5 0x1c0000c0003000200003) (PTree5.L5 0x30002000030004c0003)) (PTree5.N5 (PTree5.L5 0x30009c0003000440003) (PTree5.L5 0x30000c000d0000c0008) (PTree5.L5 0x30000c00030000c002b) (PTree5.L5 0x80000c000b001140003) (PTree5.L5 0x30002000030000c0011))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x30001000030000c0010) (PTree5.L5 0x30000c0003000f00005) (PTree5.L5 0x30003c0003000600003) (PTree5.L5 0x100000c00030000c0004) (PTree5.L5 0x22c0000c00030000c0006)) (PTree5.N5 (PTree5.L5 0x30000c00cf0000c0003) (PTree5.L5 0x30000c00030000c0031) (PTree5.L5 0x140002c00030000c0003) (PTree5.L5 0x50000c000b0000c0033) (PTree5.L5 0x300038000f0000c0003)) (PTree5.N5 (PTree5.L5 0x1d0000c00490000c0003) (PTree5.L5 0x30000c0003000180010) (PTree5.L5 0xe0000c00040000c0012) (PTree5.L5 0x30000c0003000140013) (PTree5.L5 0x30000c004a0000c0003)) (PTree5.N5 (PTree5.L5 0x30000c0003000dc0003) (PTree5.L5 0x30000c0011000700003) (PTree5.L5 0xb000c400030000c0008) (PTree5.L5 0xa0000c00030000c0024) (PTree5.L5 0x30000c0006000440003)) (PTree5.N5 (PTree5.L5 0x30004c00c60000c0003) (PTree5.L5 0xb0000c000a000200003) (PTree5.L5 0x30000c00b9000340003) (PTree5.L5 0xb0000c0003000d80004) (PTree5.L5 0xb0000c00030000c000a))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x30000c0003000e40003) (PTree5.L5 0x30020800030000c0003) (PTree5.L5 0x30000c0003000440008) (PTree5.L5 0x30000c00220000c0006) (PTree5.L5 0x300038000b0000c0003)) (PTree5.N5 (PTree5.L5 0x30000c00030000c0011) (PTree5.L5 0x1740001000030000c0003) (PTree5.L5 0x30006800030000c0003) (PTree5.L5 0x30002000030000c0015) (PTree5.L5 0x270000c00030000c0003)) (PTree5.N5 (PTree5.L5 0x1e0000c001c0000c0003) (PTree5.L5 0x30000c0003000200067) (PTree5.L5 0x60000c000e0000c0005) (PTree5.L5 0x300d94000a0000c0003) (PTree5.L5 0xe0001800030000c0003)) (PTree5.N5 (PTree5.L5 0x190004000050000c0003) (PTree5.L5 0x110000c00030000c000f) (PTree5.L5 0x240000c00030000c0003) (PTree5.L5 0x30000c0011000100003) (PTree5.L5 0x300018006a0000c0003)) (PTree5.N5 (PTree5.L5 0x30000c0003000440004) (PTree5.L5 0x30018400030003c0003) (PTree5.L5 0x30000c0003000d80003) (PTree5.L5 0x30000c00130000c0003) (PTree5.L5 0x30000c0010000280003))) (PTree5.N5 (PTree5.N5 (PTree5.L5 0x30000c00030000c0011) (PTree5.L5 0x110000c00030000c0003) (PTree5.L5 0x30000c00300000c0004) (PTree5.L5 0x1df0000c0003000140003) (PTree5.L5 0x30000c00160002c0003)) (PTree5.N5 (PTree5.L5 0xf0000c0023000180003) (PTree5.L5 0x30000c002c0000c0003) (PTree5.L5 0x80000c0003000d80003) (PTree5.L5 0x110000c00140000c0003) (PTree5.L5 0x30004400030000c0005)) (PTree5.N5 (PTree5.L5 0xb10000c00030000c0003) (PTree5.L5 0x40000c0003000a40008) (PTree5.L5 0x30000c00030000c0028) (PTree5.L5 0x30000c000a0000c0010) (PTree5.L5 0x30003c0003000340003)) (PTree5.N5 (PTree5.L5 0x30002800030000c0088) (PTree5.L5 0x12f0000c0003000380003) (PTree5.L5 0x230009c00030000c0003) (PTree5.L5 0x80003400060000c0003) (PTree5.L5 0xd0000c0003000200003)) (PTree5.N5 (PTree5.L5 0x4d0005400030000c0003) (PTree5.L5 0x30001000030004c0003) (PTree5.L5 0x30000c00050000c0011) (PTree5.L5 0x30000c00030000c0045) (PTree5.L5 0x30003c00030000c000d))))
private theorem primal5_ok_16 :
    ∀ α : ℝ, (1 : ℝ) / 2 ≤ α → α ≤ (163 : ℝ) / 250 → ¬ HasKrasikov5DualCert 4 α := by
  simpa using (checkPrimal5Fn_sound
    (k := 4) (p₁ := 1) (q₁ := 2) (p₂ := 163) (q₂ := 250)
    (D := 100000) (A₁ := 158115) (B₁ := 70712) (A₂ := 181744) (B₂ := 63641)
    (jFn := getJ5Tree (5 ^ 2) jPrimal5Tree_16)
    (vFn := getV5Tree (5 ^ 3) vPrimal5Tree_16)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))


/-- **Certified `5n + 1` Level `k = 2` (`mod 25`) Primal Ceiling (`α < 13 / 50 = 0.26`):**
tight against `α*_{5n+1}(2) ≈ 0.2578`. -/
theorem krasikov5_lp_ceiling_k2 :
    ∀ α : ℝ, (13 : ℝ) / 50 ≤ α → ¬ HasKrasikov5DualCert 2 α := by
  intro α hlo
  by_cases hge : (163 : ℝ) / 250 ≤ α
  · exact krasikov5_lp_all_k_universal_ceiling (by decide) hge
  · have hle : α ≤ (163 : ℝ) / 250 := le_of_not_ge hge
    by_cases h0 : α ≤ (33 : ℝ) / 125
    · exact primal5_ok_0 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (67 : ℝ) / 250
      · exact primal5_ok_1 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (7 : ℝ) / 25
        · exact primal5_ok_2 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (33 : ℝ) / 100
          · exact primal5_ok_3 α (by linarith) h3
          ·
            by_cases h4 : α ≤ (9 : ℝ) / 20
            · exact primal5_ok_4 α (by linarith) h4
            ·
              exact primal5_ok_5 α (by linarith) (by linarith)

/-- **Certified `5n + 1` Level `k = 3` (`mod 125`) Primal Ceiling (`α < 3 / 10 = 0.30`):**
tight against `α*_{5n+1}(3) ≈ 0.2975`. -/
theorem krasikov5_lp_ceiling_k3 :
    ∀ α : ℝ, (3 : ℝ) / 10 ≤ α → ¬ HasKrasikov5DualCert 3 α := by
  intro α hlo
  by_cases hge : (163 : ℝ) / 250 ≤ α
  · exact krasikov5_lp_all_k_universal_ceiling (by decide) hge
  · have hle : α ≤ (163 : ℝ) / 250 := le_of_not_ge hge
    by_cases h0 : α ≤ (38 : ℝ) / 125
    · exact primal5_ok_6 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (77 : ℝ) / 250
      · exact primal5_ok_7 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (8 : ℝ) / 25
        · exact primal5_ok_8 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (37 : ℝ) / 100
          · exact primal5_ok_9 α (by linarith) h3
          ·
            by_cases h4 : α ≤ (12 : ℝ) / 25
            · exact primal5_ok_10 α (by linarith) h4
            ·
              exact primal5_ok_11 α (by linarith) (by linarith)

/-- **Certified `5n + 1` Level `k = 4` (`mod 625`) Primal Ceiling (`α < 17 / 50 = 0.34`):**
tight against `α*_{5n+1}(4) ≈ 0.3332`. -/
theorem krasikov5_lp_ceiling_k4 :
    ∀ α : ℝ, (17 : ℝ) / 50 ≤ α → ¬ HasKrasikov5DualCert 4 α := by
  intro α hlo
  by_cases hge : (163 : ℝ) / 250 ≤ α
  · exact krasikov5_lp_all_k_universal_ceiling (by decide) hge
  · have hle : α ≤ (163 : ℝ) / 250 := le_of_not_ge hge
    by_cases h0 : α ≤ (7 : ℝ) / 20
    · exact primal5_ok_12 α (by linarith) h0
    ·
      by_cases h1 : α ≤ (37 : ℝ) / 100
      · exact primal5_ok_13 α (by linarith) h1
      ·
        by_cases h2 : α ≤ (41 : ℝ) / 100
        · exact primal5_ok_14 α (by linarith) h2
        ·
          by_cases h3 : α ≤ (1 : ℝ) / 2
          · exact primal5_ok_15 α (by linarith) h3
          ·
            exact primal5_ok_16 α (by linarith) (by linarith)

/-- **Certified `5n + 1` Reach-1 Power-Law Lower Bound (`α = 19 / 50 = 0.38`) Directly on `iter5`:**
proved from the `k = 5` (`mod 3,125`) dual certificate via zero-floor-loss `5n + 1` Abel soundness. -/
theorem krasikov5_reach_one_38 :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((19 : ℝ) / 50) ≤ (reachOne5Count N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 19 ≤ C * (reachOne5Count N) ^ 50) := by
  rcases cert5_k5_verified with ⟨hA, hB, hQmax, hdual⟩
  have hlb := krasikov5_power_lower_bound_of_dual_cert
    (k := 5) (p := 19) (q := 50) (D := 1000000) (A := 1416501) (B := 768436)
    (E := 266672) (Qmax := 60000) (Q := getV5Tree (5 ^ 4) qDual5Tree_k5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hA hB hQmax hdual
  set c5 : ℝ := (266672 : ℝ) / ((1000000 : ℝ) * (60000 : ℝ) * (2 : ℝ) ^ ((19 : ℝ) / 50))
  have hc5_pos : 0 < c5 := by dsimp only [c5]; positivity
  set c : ℝ := min c5 1
  have hc_pos : 0 < c := lt_min hc5_pos (by norm_num)
  have hle_count : ∀ N : ℕ, nonMult5ReachCount 5 N ≤ reachOne5Count N := by
    intro N; classical
    unfold nonMult5ReachCount reachOne5Count
    simp_rw [allReach5_eq_card]
    set S : ℕ → Finset ℕ := fun a => (Finset.Icc 1 N).filter (fun n => n % 5 ^ 5 = a ∧ ReachesOne5 n)
    have hpw : (nonMult5Set 5 : Set ℕ).PairwiseDisjoint S := by
      intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
      simp only [S, Finset.mem_filter] at h1 h2; exact hne (by omega)
    rw [← Finset.card_biUnion hpw]
    apply Finset.card_le_card; intro n hn
    simp only [Finset.mem_biUnion, S, Finset.mem_filter] at hn ⊢
    rcases hn with ⟨_, _, hI, _, hR⟩; exact ⟨hI, hR⟩
  have hreal : ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((19 : ℝ) / 50) ≤ (reachOne5Count N : ℝ) := by
    intro N hN
    by_cases hN2 : 2 ≤ N
    · calc c * (N : ℝ) ^ ((19 : ℝ) / 50)
          ≤ c5 * (N : ℝ) ^ ((19 : ℝ) / 50) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (nonMult5ReachCount 5 N : ℝ) := hlb N hN2
        _ ≤ (reachOne5Count N : ℝ) := by exact_mod_cast hle_count N
    · have hN1 : N = 1 := by omega
      subst hN1
      have h1 : 1 ≤ reachOne5Count 1 := by
        classical unfold reachOne5Count; apply Finset.card_pos.mpr
        exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, le_refl 1⟩, ⟨0, rfl⟩⟩⟩
      calc c * (1 : ℝ) ^ ((19 : ℝ) / 50) = c := by simp
        _ ≤ 1 := min_le_right _ _
        _ ≤ (reachOne5Count 1 : ℝ) := by exact_mod_cast h1
  exact ⟨⟨c, hc_pos, hreal⟩, nat_power_lower_of_real'' (by decide) ⟨c, hc_pos, hreal⟩⟩

/-- **Complete Kernel-Verified `5n + 1` LP Bracket Table (`k = 2..5` + Universal `< 163/250` Ceiling):**
certifies two-sided `0.01`-wide brackets for `k = 2, 3, 4`, dual feasibility `0.38` at `k = 5`,
and the universal all-`k` ceiling `α < 163 / 250 = 0.652`. -/
theorem krasikov5_lp_bracket_table_k2_to_k5 :
    (HasKrasikov5DualCert 2 ((1 : ℝ) / 4)   ∧ ∀ α : ℝ, (13 : ℝ) / 50 ≤ α → ¬ HasKrasikov5DualCert 2 α) ∧
    (HasKrasikov5DualCert 3 ((29 : ℝ) / 100) ∧ ∀ α : ℝ, (3 : ℝ) / 10 ≤ α → ¬ HasKrasikov5DualCert 3 α) ∧
    (HasKrasikov5DualCert 4 ((33 : ℝ) / 100) ∧ ∀ α : ℝ, (17 : ℝ) / 50 ≤ α → ¬ HasKrasikov5DualCert 4 α) ∧
    HasKrasikov5DualCert 5 ((19 : ℝ) / 50) ∧
    (∀ k ≥ 2, ∀ α : ℝ, (163 : ℝ) / 250 ≤ α → ¬ HasKrasikov5DualCert k α) :=
  ⟨⟨hasDual5_k2, krasikov5_lp_ceiling_k2⟩, ⟨hasDual5_k3, krasikov5_lp_ceiling_k3⟩,
   ⟨hasDual5_k4, krasikov5_lp_ceiling_k4⟩, hasDual5_k5,
   fun _ hk _ hα => krasikov5_lp_all_k_universal_ceiling hk hα⟩

/-- **Master Quantitative Comparative Separation Theorem (`3n + 1` vs `3n - 1` vs `5n + 1`):**
1. **`3n + 1` vs `5n + 1` Universal LP Gap:** `3n + 1` ALREADY beats `5n + 1`'s ALL-`k` universal
   ceiling `163 / 250 = 0.652` at level `k = 4` (`17 / 25 = 0.68 > 0.652`) and reaches `43 / 50 = 0.86`
   at level `k = 13`, whereas `5n + 1` is trapped strictly below `163 / 250 = 0.652` at EVERY level `k ≥ 2`!
2. **`3n + 1` vs `3n - 1` Mirror Sign-Blindness:** the exact same `k = 13` exponent `43 / 50 = 0.86`
   holds both for `ReachesOne` on `3n + 1` AND individually for the pure nontrivial cycle basins
   `basin{5}` and `basin{17}` (disjoint from `1`) on `3n - 1`. -/
theorem krasikov_comparative_3n1_vs_5n1_separation :
    ((163 : ℝ) / 250 < (17 : ℝ) / 25) ∧
    ((17 : ℝ) / 25 < (43 : ℝ) / 50) ∧
    HasKrasikovDualCert 4 ((17 : ℝ) / 25) ∧
    HasKrasikovDualCert 13 ((43 : ℝ) / 50) ∧
    (∀ k ≥ 2, ∀ α : ℝ, (163 : ℝ) / 250 ≤ α → ¬ HasKrasikov5DualCert k α) ∧
    (∀ k ≥ 2, ∀ α : ℝ, 1 ≤ α → ¬ HasKrasikovDualCert k α) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachOneCount N : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 5 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 5 N : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 17 → c * (N : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachMinusTargetCount 17 N : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((19 : ℝ) / 50) ≤ (reachOne5Count N : ℝ)) :=
  ⟨by norm_num, by norm_num, hasDual3_k4, krasikov_lagarias_has_dual_cert_13_86,
   fun _ hk _ hα => krasikov5_lp_all_k_universal_ceiling hk hα,
   fun _ hk _ h1 => krasikov_lp_all_k_strictly_below_one_real hk h1,
   krasikov_lagarias_reach_one_86.2.2.1,
   krasikov_lagarias_minus_basin5_86.2.1,
   krasikov_lagarias_minus_basin17_86.2.1,
   krasikov5_reach_one_38.1⟩

end FiveNPlusOneSeparation

end Collatz.Wave22.KrasikovThirteenAndComparativeLP

/-! ## Axiom Audit (Every Public Theorem) -/
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_cert13_verified
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_has_dual_cert_13_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_nonMult3_lower_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_reach_one_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_dual_cert_lift_succ
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_dual_cert_lift_mono
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_primal_ceiling_downward
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_primal_witness_project_succ
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lp_all_k_strictly_below_one_real
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lp_ceiling_k6
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lp_ceiling_k7
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lp_ceiling_k8
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lp_bracket_table_k2_to_k8
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_minus_cert13_reflected_verified
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_minus_basin5_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_minus_basin17_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_lagarias_minus_finite_basins_86
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_even_doubling_eq
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_odd_quintuple_sum_eq
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_power_lower_bound_of_dual_cert
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_lp_all_k_universal_ceiling
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_lp_ceiling_k2
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_lp_ceiling_k3
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_lp_ceiling_k4
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_reach_one_38
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov5_lp_bracket_table_k2_to_k5
#print axioms Collatz.Wave22.KrasikovThirteenAndComparativeLP.krasikov_comparative_3n1_vs_5n1_separation
