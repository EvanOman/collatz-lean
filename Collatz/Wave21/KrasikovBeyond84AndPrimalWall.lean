import Collatz.Wave19.KrasikovLagariasLPAndReachOne81
import Collatz.Wave21.Krasikov12Core
import Collatz.Wave21.Krasikov12Shards.Shard00
import Collatz.Wave21.Krasikov12Shards.Shard01
import Collatz.Wave21.Krasikov12Shards.Shard02
import Collatz.Wave21.Krasikov12Shards.Shard03
import Collatz.Wave21.Krasikov12Shards.Shard04
import Collatz.Wave21.Krasikov12Shards.Shard05
import Collatz.Wave21.Krasikov12Shards.Shard06
import Collatz.Wave21.Krasikov12Shards.Shard07
import Collatz.Wave21.Krasikov12Shards.Shard08
import Collatz.Wave21.Krasikov12Shards.Shard09
import Collatz.Wave21.Krasikov12Shards.Shard10
import Collatz.Wave21.Krasikov12Shards.Shard11
import Collatz.Wave21.Krasikov12Shards.Shard12
import Collatz.Wave21.Krasikov12Shards.Shard13
import Collatz.Wave21.Krasikov12Shards.Shard14
import Collatz.Wave21.Krasikov12Shards.Shard15
import Collatz.Wave21.Krasikov12Shards.Shard16
import Collatz.Wave21.Krasikov12Shards.Shard17

/-!
# Wave 21A — Breaking Krasikov–Lagarias (2003)'s `0.84` Record (`α = 17 / 20 = 0.85` at `k = 12`) & Exact Primal Weak-Duality Ceiling on `3^k` Difference-Inequality LPs

This module delivers two pure-kernel pillars directly on top of frozen `Collatz.Statement`
(`Collatz.iter`) and Wave 19F (`Collatz.Wave19.KrasikovLagariasLPAndReachOne81`), with strictly
targeted pre-built imports (zero monolithic `import Mathlib`), zero `sorry` / `admit` /
`native_decide` / custom `axiom`, and zero warnings:

## Pillar 1 — Surpassing `0.84` to `α = 17 / 20 = 0.85` Directly on Frozen `Collatz.iter`
- **`krasikov_lagarias_cert12_verified`:** Pure-kernel verification of all `354,294` residue
  classes modulo `3^12 = 531,441` (`nonMult3Set 12`) at exponent **`α = 17 / 20 = 0.85`**
  (`D = 1,000,000`, `A = 1,411,489`, `B = 554,784`, `E = 244,704`, `Qmax = 259,602 < 2^18`),
  reassembled from 18 pure-core hoisted-chunk shards (`Collatz.Wave21.Krasikov12Shards.Shard00..17`).
- **`krasikov_lagarias_beyond_84_reach_one` & `krasikov_lagarias_reach_one_power_lower_bound_85`:**
  Instantiates Wave 19F's `krasikov_lagarias_power_lower_bound_of_dual_cert` at `k = 12`, proving
  explicitly `(21 : ℝ) / 25 < (17 : ℝ) / 20` together with total and odd-only reach-1 lower bounds
  `c · N^(17/20) ≤ reachOneCount N` and `N^17 ≤ C · (reachOneCount N)^20` for every `N ≥ 1`.

## Pillar 2 — Exact Primal Weak-Duality Obstruction & Universal `3^k` LP Ceiling
- **`krasikov_dual_cert_weak_duality`:** General primal weak-duality obstruction: any positive-mass
  nonnegative vector `v` and triple-split weights `s` satisfying
  `(3/2)^α · s(c % 3^(k-1), c / 3^(k-1)) + 2^(-α) · v(2^(-1) c mod 3^k) ≤ v(c)` on `nonMult3Set k`
  rules out EVERY Krasikov–Lagarias dual certificate `(Q, D, A, B, E)` with `E > 0` at level `k`
  and exponent `α`.
- **`krasikov_dual_cert_weak_duality_interval`:** Exact convexity lift of a deterministic integer
  primal witness verified at both endpoints `[b₁, b₂]`, ruling out every real exponent `α ∈ [b₁, b₂]`.
- **`krasikov_lp_all_k_primal_ceiling_one_to_two` & `krasikov_lp_all_k_strictly_below_one`:**
  Universal ALL-`k` (`∀ k ≥ 2`) impossibility: the uniform witness `v ≡ 1, s ≡ 1/3` proves purely
  via LP weak duality that NO level `k ≥ 2` can certify ANY real `α ∈ [1, 2]` (in particular `α = 1`),
  and combining with Wave 19F soundness rules out EVERY rational `p / q ≥ 1` at EVERY level `k ≥ 2`.
- **`krasikov_lp_level_ceilings_certified`:** Certified tight primal obstruction witnesses ruling out:
  - `k = 2` (`mod 9`): every `α ∈ [44/100, 2]` and every rational `p/q ≥ 44/100` (vs `α*(2) ≈ 0.4366`);
  - `k = 3` (`mod 27`): every `α ∈ [62/100, 2]` and every rational `p/q ≥ 62/100` (vs `α*(3) ≈ 0.6113`);
  - `k = 4` (`mod 81`): every `α ∈ [69/100, 2]` and every rational `p/q ≥ 69/100` (vs `α*(4) ≈ 0.6891`);
  - `k = 5` (`mod 243`): every `α ∈ [74/100, 2]` and every rational `p/q ≥ 74/100` (vs `α*(5) ≈ 0.7336`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option quotPrecheck false

namespace Collatz.Wave21.KrasikovBeyond84AndPrimalWall

open Collatz
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave21.Krasikov12Core
open Collatz.Wave21.Krasikov12Shards

/-! ## Section 1: Pillar 1 — Pure-Kernel Soundness & `k = 12` (`α = 17 / 20 = 0.85`) Dual Certificate -/

section Cert12Soundness

private theorem PTree12.get_mod_pow3 (d : ℕ) (t : PTree12) (hwf : t.isWF d = true) (r : ℕ) :
    t.get (r % 3 ^ d) = t.get r := by
  induction d generalizing t r with
  | zero =>
    cases t with
    | L _ => rfl
    | N _ _ _ => simp [PTree12.isWF] at hwf
  | succ d ih =>
    cases t with
    | L _ => simp [PTree12.isWF] at hwf
    | N c0 c1 c2 =>
      simp only [PTree12.isWF] at hwf
      have h0 : c0.isWF d = true := by cases h : c0.isWF d <;> simp [h] at hwf ⊢
      have h1 : c1.isWF d = true := by
        rw [h0] at hwf; cases h : c1.isWF d <;> simp [h] at hwf ⊢
      have h2 : c2.isWF d = true := by rw [h0, h1] at hwf; exact hwf
      have hmod3 : (r % 3 ^ (d + 1)) % 3 = r % 3 := by
        rw [pow_succ']; exact Nat.mod_mul_right_mod r 3 (3 ^ d)
      have hdiv3 : (r % 3 ^ (d + 1)) / 3 = (r / 3) % 3 ^ d := by
        rw [pow_succ', mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
      simp only [PTree12.get, hmod3, hdiv3]
      cases Nat.beq (r % 3) 0
      · cases Nat.beq (r % 3) 1
        · exact ih c2 h2 (r / 3)
        · exact ih c1 h1 (r / 3)
      · exact ih c0 h0 (r / 3)

private theorem unpack12_eq (v idx : ℕ) (hidx : idx < 27) :
    unpack12 v idx = (v / BASE12 ^ idx) % BASE12 := by
  interval_cases idx <;>
    simp [unpack12, powB27, powB9, powB3, BASE12, Nat.div_div_eq_div_mul]

private theorem ble_false_lt {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  have hne : ¬ (x ≤ y) := fun hle => Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans h)
  omega

private theorem muFromChunk12_eq (c idx : ℕ) (hidx : idx < 9) :
    muFromChunk12 c idx =
      min (unpack12 c idx) (min (unpack12 c (idx + 9)) (unpack12 c (idx + 18))) := by
  unfold muFromChunk12
  set c0 := (c / powB9 (idx / 3)) / powB3 (idx % 3)
  set v0 := c0 % BASE12
  set c1 := c0 / 0x40000000000000000000000000000000000000000
  set v1 := c1 % BASE12
  set v2 := (c1 / 0x40000000000000000000000000000000000000000) % BASE12
  have hv0 : v0 = unpack12 c idx := by
    dsimp only [v0, c0]
    interval_cases idx <;> simp [unpack12, powB27, powB9, powB3, BASE12, Nat.div_div_eq_div_mul]
  have hv1 : v1 = unpack12 c (idx + 9) := by
    dsimp only [v1, c1, c0]
    interval_cases idx <;> simp [unpack12, powB27, powB9, powB3, BASE12, Nat.div_div_eq_div_mul]
  have hv2 : v2 = unpack12 c (idx + 18) := by
    dsimp only [v2, c1, c0]
    interval_cases idx <;> simp [unpack12, powB27, powB9, powB3, BASE12, Nat.div_div_eq_div_mul]
  rw [← hv0, ← hv1, ← hv2]
  dsimp only
  split
  · rename_i h1
    split at h1
    · rename_i h2
      have hle1 : v0 ≤ v1 := Nat.ble_eq.mp h1
      have hle2 : v1 ≤ v2 := Nat.ble_eq.mp h2
      change v0 = min v0 (min v1 v2)
      omega
    · rename_i h2
      have hle1 : v0 ≤ v2 := Nat.ble_eq.mp h1
      have hgt2 : v2 < v1 := ble_false_lt h2
      change v0 = min v0 (min v1 v2)
      omega
  · rename_i h1
    split
    · rename_i h2
      rw [h2] at h1
      dsimp only at h1
      have hgt1 : v1 < v0 := ble_false_lt h1
      have hle2 : v1 ≤ v2 := Nat.ble_eq.mp h2
      change v1 = min v0 (min v1 v2)
      omega
    · rename_i h2
      rw [h2] at h1
      dsimp only at h1
      have hgt1 : v2 < v0 := ble_false_lt h1
      have hgt2 : v2 < v1 := ble_false_lt h2
      change v2 = min v0 (min v1 v2)
      omega

private theorem checkLeafInact12_spec (c2a rem j c : ℕ) (hj : j < 27)
    (hok : checkLeafInact12 c2a rem j c = true) :
    ∀ t < rem,
      (c / BASE12 ^ t) % BASE12 ≤ 259602 ∧
      1000000 * ((c / BASE12 ^ t) % BASE12) + 244704 ≤ 554784 * unpack12 c2a ((j + 2 * t) % 27) := by
  induction rem generalizing j c with
  | zero => intro t ht; omega
  | succ rem ih =>
    simp only [checkLeafInact12] at hok
    split at hok
    · rename_i h1
      have hq_le : c % BASE12 ≤ 259602 := Nat.ble_eq.mp h1
      split at hok
      · rename_i h2
        have hineq0 : 1000000 * (c % BASE12) + 244704 ≤ 554784 * unpack12 c2a j := Nat.ble_eq.mp h2
        intro t ht
        cases t with
        | zero =>
          simp only [pow_zero, Nat.div_one, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt hj]
          exact ⟨hq_le, hineq0⟩
        | succ t' =>
          have hok' : checkLeafInact12 c2a rem ((j + 2) % 27) (c / BASE12) = true := by
            split at hok
            · rename_i h25
              have hle : 25 ≤ j := Nat.ble_eq.mp h25
              rw [show j - 25 = (j + 2) % 27 by omega] at hok
              exact hok
            · rename_i h25
              have hlt : j < 25 := ble_false_lt h25
              rw [show j + 2 = (j + 2) % 27 by omega] at hok
              exact hok
          have hrec := ih ((j + 2) % 27) (c / BASE12) (Nat.mod_lt _ (by decide)) hok' t' (by omega)
          have hdiv : c / BASE12 / BASE12 ^ t' = c / BASE12 ^ (t' + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hjmod : ((j + 2) % 27 + 2 * t') % 27 = (j + 2 * (t' + 1)) % 27 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [hdiv, hjmod] at hrec
          exact hrec
      · simp at hok
    · simp at hok

private theorem checkLeafAct12_spec (c2a mc0 mc1 mc2 rem j c : ℕ) (hj : j < 27)
    (hok : checkLeafAct12 c2a mc0 mc1 mc2 rem j c = true) :
    ∀ t < rem,
      let j' := (j + 2 * t) % 27
      let mc := if j' % 3 = 0 then mc0 else if j' % 3 = 1 then mc1 else mc2
      (c / BASE12 ^ t) % BASE12 ≤ 259602 ∧
      1000000 * ((c / BASE12 ^ t) % BASE12) + 244704 ≤
        1411489 * muFromChunk12 mc (j' / 3) + 554784 * unpack12 c2a j' := by
  induction rem generalizing j c with
  | zero => intro t ht; omega
  | succ rem ih =>
    simp only [checkLeafAct12] at hok
    split at hok
    · rename_i h1
      have hq_le : c % BASE12 ≤ 259602 := Nat.ble_eq.mp h1
      split at hok
      · rename_i h2
        have hineq0_raw := Nat.ble_eq.mp h2
        have hineq0 : 1000000 * (c % BASE12) + 244704 ≤
            1411489 * muFromChunk12
              (if j % 3 = 0 then mc0 else if j % 3 = 1 then mc1 else mc2) (j / 3) +
              554784 * unpack12 c2a j := by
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
          have hok' : checkLeafAct12 c2a mc0 mc1 mc2 rem ((j + 2) % 27) (c / BASE12) = true := by
            split at hok
            · rename_i h25
              have hle : 25 ≤ j := Nat.ble_eq.mp h25
              rw [show j - 25 = (j + 2) % 27 by omega] at hok
              exact hok
            · rename_i h25
              have hlt : j < 25 := ble_false_lt h25
              rw [show j + 2 = (j + 2) % 27 by omega] at hok
              exact hok
          have hrec := ih ((j + 2) % 27) (c / BASE12) (Nat.mod_lt _ (by decide)) hok' t' (by omega)
          dsimp only at hrec ⊢
          have hdiv : c / BASE12 / BASE12 ^ t' = c / BASE12 ^ (t' + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hjmod : ((j + 2) % 27 + 2 * t') % 27 = (j + 2 * (t' + 1)) % 27 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [hdiv, hjmod] at hrec
          exact hrec
      · simp at hok
    · simp at hok

private theorem checkTreeOf12_spec (getChunkFn : ℕ → ℕ) (d : ℕ) (t : PTree12) (a_lo p3 : ℕ)
    (hwf : t.isWF d = true) (hok : checkTreeOf12 getChunkFn t a_lo p3 = true) :
    ∀ q < 3 ^ d, checkLeafOf12 getChunkFn (a_lo + p3 * q) (t.get q) = true := by
  induction d generalizing t a_lo p3 with
  | zero =>
    intro q hq
    cases t with
    | N _ _ _ => simp [PTree12.isWF] at hwf
    | L v =>
      have hq0 : q = 0 := by omega
      subst hq0
      simpa [checkTreeOf12, PTree12.get] using hok
  | succ d ih =>
    intro q hq
    cases t with
    | L _ => simp [PTree12.isWF] at hwf
    | N c0 c1 c2 =>
      simp only [PTree12.isWF] at hwf
      have hwf0 : c0.isWF d = true := by cases h : c0.isWF d <;> simp [h] at hwf ⊢
      have hwf1 : c1.isWF d = true := by
        rw [hwf0] at hwf; cases h : c1.isWF d <;> simp [h] at hwf ⊢
      have hwf2 : c2.isWF d = true := by rw [hwf0, hwf1] at hwf; exact hwf
      simp only [checkTreeOf12] at hok
      have hok0 : checkTreeOf12 getChunkFn c0 a_lo (3 * p3) = true := by
        cases h : checkTreeOf12 getChunkFn c0 a_lo (3 * p3) <;> simp [h] at hok ⊢
      have hok1 : checkTreeOf12 getChunkFn c1 (a_lo + p3) (3 * p3) = true := by
        rw [hok0] at hok
        cases h : checkTreeOf12 getChunkFn c1 (a_lo + p3) (3 * p3) <;> simp [h] at hok ⊢
      have hok2 : checkTreeOf12 getChunkFn c2 (a_lo + 2 * p3) (3 * p3) = true := by
        rw [hok0, hok1] at hok; exact hok
      have hdiv : q / 3 < 3 ^ d := by rw [pow_succ'] at hq; omega
      have hrem : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have hq_eq : a_lo + p3 * q = a_lo + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree12.N c0 c1 c2).get q = c0.get (q / 3) := by simp [PTree12.get, hr0]
        rw [hq_eq, hget]
        exact ih c0 a_lo (3 * p3) hwf0 hok0 (q / 3) hdiv
      · have hq_eq : a_lo + p3 * q = (a_lo + p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree12.N c0 c1 c2).get q = c1.get (q / 3) := by simp [PTree12.get, hr1]
        rw [hq_eq, hget]
        exact ih c1 (a_lo + p3) (3 * p3) hwf1 hok1 (q / 3) hdiv
      · have hq_eq : a_lo + p3 * q = (a_lo + 2 * p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3; nlinarith
        have hget : (PTree12.N c0 c1 c2).get q = c2.get (q / 3) := by simp [PTree12.get, hr2]
        rw [hq_eq, hget]
        exact ih c2 (a_lo + 2 * p3) (3 * p3) hwf2 hok2 (q / 3) hdiv

private theorem checkLeafOf12_sound (getChunkFn : ℕ → ℕ)
    (hmod : ∀ x : ℕ, getChunkFn (x % 19683) = getChunkFn x)
    {a_lo : ℕ} (ha_lo : a_lo < 19683)
    (hok : checkLeafOf12 getChunkFn a_lo (getChunkFn a_lo) = true) :
    let getQFn := fun x => unpack12 (getChunkFn x) (x / 19683)
    ∀ i < 27,
      let a := a_lo + 19683 * i
      getQFn a ≤ 259602 ∧
      1000000 * getQFn a + 244704 ≤
        1411489 * dualM 12 getQFn a + 554784 * getQFn ((2 * a) % 3 ^ 12) := by
  intro getQFn i hi
  dsimp only
  set a := a_lo + 19683 * i
  set carry := (2 * a_lo) / 19683
  set two_lo := (2 * a_lo) % 19683
  set j := (carry + 2 * i) % 27
  have hcarry_lt : carry < 27 := by omega
  have hj_lt : j < 27 := Nat.mod_lt _ (by decide)
  have htwo_lo_lt : two_lo < 19683 := Nat.mod_lt _ (by decide)
  have ha_mod : a % 19683 = a_lo := by omega
  have ha_div : a / 19683 = i := by omega
  have hqa_eq : getQFn a = (getChunkFn a_lo / BASE12 ^ i) % BASE12 := by
    dsimp only [getQFn]
    rw [← hmod a, ha_mod, ha_div, unpack12_eq _ _ hi]
  have h2a_eq : (2 * a) % 3 ^ 12 = two_lo + 19683 * j := by
    have h312 : 3 ^ 12 = 19683 * 27 := by decide
    have hsplit : 2 * a = two_lo + 19683 * (carry + 2 * i) := by
      dsimp only [a, two_lo, carry]; omega
    rw [h312, hsplit]
    have hq_div := Nat.div_add_mod (carry + 2 * i) 27
    have h2 : two_lo + 19683 * (carry + 2 * i) =
        (19683 * 27) * ((carry + 2 * i) / 27) + (two_lo + 19683 * j) := by
      dsimp only [j]; nlinarith
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hq2a_eq : getQFn ((2 * a) % 3 ^ 12) = unpack12 (getChunkFn two_lo) j := by
    dsimp only [getQFn]
    rw [h2a_eq, ← hmod (two_lo + 19683 * j), show (two_lo + 19683 * j) % 19683 = two_lo by omega,
      show (two_lo + 19683 * j) / 19683 = j by omega]
  rw [hqa_eq, hq2a_eq]
  simp only [checkLeafOf12] at hok
  have h2a_mod3 : ((2 * a) % 3 ^ 12) % 3 = two_lo % 3 := by rw [h2a_eq]; omega
  cases hcond1 : Nat.beq (two_lo % 3) 1
  · rw [hcond1] at hok
    have hspec := checkLeafInact12_spec (getChunkFn two_lo) 27 carry (getChunkFn a_lo) hcarry_lt hok i hi
    refine ⟨hspec.1, le_trans hspec.2 (Nat.le_add_left _ _)⟩
  · rw [hcond1] at hok
    have htwo_mod1 : two_lo % 3 = 1 := Nat.beq_eq.mp hcond1
    set r_base := (two_lo - 1) / 3
    cases hcond2 : Nat.beq (r_base % 3) 0
    · rw [hcond2] at hok
      have hrb_ne0 : r_base % 3 ≠ 0 := by
        intro h0; have := Nat.beq_eq.mpr h0; simp [hcond2] at this
      have hspec := checkLeafAct12_spec (getChunkFn two_lo)
        (getChunkFn r_base) (getChunkFn (r_base + 6561)) (getChunkFn (r_base + 13122))
        27 carry (getChunkFn a_lo) hcarry_lt hok i hi
      dsimp only at hspec
      have hr_eq : ((2 * a) % 3 ^ 12 - 1) / 3 = (r_base + 6561 * (j % 3)) + 19683 * (j / 3) := by
        rw [h2a_eq]; dsimp only [r_base]; omega
      have hr_mod3 : (((2 * a) % 3 ^ 12 - 1) / 3) % 3 = r_base % 3 := by
        rw [hr_eq]; omega
      have hM_eq : dualM 12 getQFn a =
          dualMin 12 getQFn ((r_base + 6561 * (j % 3)) + 19683 * (j / 3)) := by
        unfold dualM
        have hact : ((2 * a) % 3 ^ 12) % 3 = 1 ∧ (((2 * a) % 3 ^ 12 - 1) / 3) % 3 ≠ 0 :=
          ⟨by rw [h2a_mod3, htwo_mod1], by rw [hr_mod3]; exact hrb_ne0⟩
        split_ifs
        rw [hr_eq]
      set r_lo := r_base + 6561 * (j % 3)
      have hr_lo_lt : r_lo < 19683 := by dsimp only [r_lo, r_base]; omega
      have hj3_lt : j / 3 < 9 := by omega
      have hmc_eq :
          (if j % 3 = 0 then getChunkFn r_base
           else if j % 3 = 1 then getChunkFn (r_base + 6561)
           else getChunkFn (r_base + 13122)) = getChunkFn r_lo := by
        dsimp only [r_lo]
        have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
      have hmu_eq :
          muFromChunk12 (getChunkFn r_lo) (j / 3) = dualMin 12 getQFn (r_lo + 19683 * (j / 3)) := by
        rw [muFromChunk12_eq _ _ hj3_lt]
        unfold dualMin
        dsimp only [getQFn]
        have h311 : 3 ^ (12 - 1) = 9 * 19683 := by decide
        have hc0 : getChunkFn (r_lo + 19683 * (j / 3)) = getChunkFn r_lo := by
          rw [← hmod (r_lo + 19683 * (j / 3)), show (r_lo + 19683 * (j / 3)) % 19683 = r_lo by omega]
        have hd0 : (r_lo + 19683 * (j / 3)) / 19683 = j / 3 := by omega
        have hc1 : getChunkFn (r_lo + 19683 * (j / 3) + 3 ^ (12 - 1)) = getChunkFn r_lo := by
          rw [h311, ← hmod (r_lo + 19683 * (j / 3) + 9 * 19683),
            show (r_lo + 19683 * (j / 3) + 9 * 19683) % 19683 = r_lo by omega]
        have hd1 : (r_lo + 19683 * (j / 3) + 3 ^ (12 - 1)) / 19683 = j / 3 + 9 := by
          rw [h311]; omega
        have hc2 : getChunkFn (r_lo + 19683 * (j / 3) + 2 * 3 ^ (12 - 1)) = getChunkFn r_lo := by
          rw [h311, ← hmod (r_lo + 19683 * (j / 3) + 2 * (9 * 19683)),
            show (r_lo + 19683 * (j / 3) + 2 * (9 * 19683)) % 19683 = r_lo by omega]
        have hd2 : (r_lo + 19683 * (j / 3) + 2 * 3 ^ (12 - 1)) / 19683 = j / 3 + 18 := by
          rw [h311]; omega
        rw [hc0, hd0, hc1, hd1, hc2, hd2]
      rw [hM_eq]
      rw [hmc_eq, hmu_eq] at hspec
      exact hspec
    · rw [hcond2] at hok
      have hspec := checkLeafInact12_spec (getChunkFn two_lo) 27 carry (getChunkFn a_lo) hcarry_lt hok i hi
      refine ⟨hspec.1, le_trans hspec.2 (Nat.le_add_left _ _)⟩

private theorem getChunk12_mod (x : ℕ) : getChunk12 (x % 19683) = getChunk12 x := by
  have hm0 : (x % 19683) % 3 = x % 3 := by omega
  have hm1 : (x % 19683 / 3) % 3 = (x / 3) % 3 := by omega
  have hm2 : (x % 19683 / 3 / 3) % 3 = (x / 3 / 3) % 3 := by omega
  have hq2 : x % 19683 / 3 / 3 / 3 = (x / 3 / 3 / 3) % 3 ^ 6 := by
    rw [show (3 ^ 6 : ℕ) = 729 by decide]; omega
  simp only [getChunk12, hm0, hm1, hm2, hq2]
  rw [PTree12.get_mod_pow3 6 sub12_1_0_0 wf12_1_0_0, PTree12.get_mod_pow3 6 sub12_1_0_1 wf12_1_0_1, PTree12.get_mod_pow3 6 sub12_1_0_2 wf12_1_0_2,
      PTree12.get_mod_pow3 6 sub12_1_1_0 wf12_1_1_0, PTree12.get_mod_pow3 6 sub12_1_1_1 wf12_1_1_1, PTree12.get_mod_pow3 6 sub12_1_1_2 wf12_1_1_2,
      PTree12.get_mod_pow3 6 sub12_1_2_0 wf12_1_2_0, PTree12.get_mod_pow3 6 sub12_1_2_1 wf12_1_2_1, PTree12.get_mod_pow3 6 sub12_1_2_2 wf12_1_2_2,
      PTree12.get_mod_pow3 6 sub12_2_0_0 wf12_2_0_0, PTree12.get_mod_pow3 6 sub12_2_0_1 wf12_2_0_1, PTree12.get_mod_pow3 6 sub12_2_0_2 wf12_2_0_2,
      PTree12.get_mod_pow3 6 sub12_2_1_0 wf12_2_1_0, PTree12.get_mod_pow3 6 sub12_2_1_1 wf12_2_1_1, PTree12.get_mod_pow3 6 sub12_2_1_2 wf12_2_1_2,
      PTree12.get_mod_pow3 6 sub12_2_2_0 wf12_2_2_0, PTree12.get_mod_pow3 6 sub12_2_2_1 wf12_2_2_1, PTree12.get_mod_pow3 6 sub12_2_2_2 wf12_2_2_2]

private theorem checkLeaf12_all {a_lo : ℕ} (hlo : a_lo < 19683) (h3 : a_lo % 3 ≠ 0) :
    checkLeafOf12 getChunk12 a_lo (getChunk12 a_lo) = true := by
  have hq2_lt : a_lo / 3 / 3 / 3 < 3 ^ 6 := by rw [show (3 ^ 6 : ℕ) = 729 by decide]; omega
  have hm0 : a_lo % 3 = 1 ∨ a_lo % 3 = 2 := by omega
  have hm1 : a_lo / 3 % 3 = 0 ∨ a_lo / 3 % 3 = 1 ∨ a_lo / 3 % 3 = 2 := by omega
  have hm2 : a_lo / 3 / 3 % 3 = 0 ∨ a_lo / 3 / 3 % 3 = 1 ∨ a_lo / 3 / 3 % 3 = 2 := by omega
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
  · have heq : a_lo = 1 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_0_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_0_0 1 27 wf12_1_0_0 ok12_1_0_0 _ hq2_lt
  · have heq : a_lo = 10 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_0_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_0_1 10 27 wf12_1_0_1 ok12_1_0_1 _ hq2_lt
  · have heq : a_lo = 19 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_0_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_0_2 19 27 wf12_1_0_2 ok12_1_0_2 _ hq2_lt
  · have heq : a_lo = 4 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_1_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_1_0 4 27 wf12_1_1_0 ok12_1_1_0 _ hq2_lt
  · have heq : a_lo = 13 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_1_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_1_1 13 27 wf12_1_1_1 ok12_1_1_1 _ hq2_lt
  · have heq : a_lo = 22 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_1_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_1_2 22 27 wf12_1_1_2 ok12_1_1_2 _ hq2_lt
  · have heq : a_lo = 7 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_2_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_2_0 7 27 wf12_1_2_0 ok12_1_2_0 _ hq2_lt
  · have heq : a_lo = 16 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_2_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_2_1 16 27 wf12_1_2_1 ok12_1_2_1 _ hq2_lt
  · have heq : a_lo = 25 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_1_2_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_1_2_2 25 27 wf12_1_2_2 ok12_1_2_2 _ hq2_lt
  · have heq : a_lo = 2 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_0_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_0_0 2 27 wf12_2_0_0 ok12_2_0_0 _ hq2_lt
  · have heq : a_lo = 11 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_0_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_0_1 11 27 wf12_2_0_1 ok12_2_0_1 _ hq2_lt
  · have heq : a_lo = 20 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_0_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_0_2 20 27 wf12_2_0_2 ok12_2_0_2 _ hq2_lt
  · have heq : a_lo = 5 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_1_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_1_0 5 27 wf12_2_1_0 ok12_2_1_0 _ hq2_lt
  · have heq : a_lo = 14 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_1_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_1_1 14 27 wf12_2_1_1 ok12_2_1_1 _ hq2_lt
  · have heq : a_lo = 23 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_1_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_1_2 23 27 wf12_2_1_2 ok12_2_1_2 _ hq2_lt
  · have heq : a_lo = 8 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_2_0.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_2_0 8 27 wf12_2_2_0 ok12_2_2_0 _ hq2_lt
  · have heq : a_lo = 17 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_2_1.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_2_1 17 27 wf12_2_2_1 ok12_2_2_1 _ hq2_lt
  · have heq : a_lo = 26 + 27 * (a_lo / 3 / 3 / 3) := by omega
    have hgc : getChunk12 a_lo = sub12_2_2_2.get (a_lo / 3 / 3 / 3) := by simp [getChunk12, h0, h1, h2]
    rw [hgc]; simpa only [← heq] using checkTreeOf12_spec getChunk12 6 sub12_2_2_2 26 27 wf12_2_2_2 ok12_2_2_2 _ hq2_lt

/-- **Pure-Kernel `k = 12` (`mod 3^12 = 531,441`) Krasikov–Lagarias Dual Certificate for `α = 17 / 20 = 0.85`:**
verifies all `354,294` residue classes not divisible by `3` plus the exact scalar power inequalities
for `A = 1,411,489`, `B = 554,784`, `D = 1,000,000`, `E = 244,704`, `Qmax = 259,602`. -/
theorem krasikov_lagarias_cert12_verified :
    1411489 ^ 20 * 2 ^ 17 ≤ 1000000 ^ 20 * 3 ^ 17 ∧
    554784 ^ 20 * 2 ^ 17 ≤ 1000000 ^ 20 ∧
    (∀ a ∈ nonMult3Set 12, getQ12 a ≤ 259602) ∧
    (∀ a ∈ nonMult3Set 12,
      1000000 * getQ12 a + 244704 ≤
        1411489 * dualM 12 getQ12 a + 554784 * getQ12 ((2 * a) % 3 ^ 12)) := by
  have hA : 1411489 ^ 20 * 2 ^ 17 ≤ 1000000 ^ 20 * 3 ^ 17 := by decide +kernel
  have hB : 554784 ^ 20 * 2 ^ 17 ≤ 1000000 ^ 20 := by decide +kernel
  have hall : ∀ a ∈ nonMult3Set 12,
      getQ12 a ≤ 259602 ∧
      1000000 * getQ12 a + 244704 ≤
        1411489 * dualM 12 getQ12 a + 554784 * getQ12 ((2 * a) % 3 ^ 12) := by
    intro a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    have ha_lt : a < 531441 := by simpa [show (3 ^ 12 : ℕ) = 531441 by decide] using ha.1
    set a_lo := a % 19683
    set i := a / 19683
    have ha_eq : a = a_lo + 19683 * i := by dsimp only [a_lo, i]; omega
    have hlo_lt : a_lo < 19683 := Nat.mod_lt a (by decide)
    have hlo_3 : a_lo % 3 ≠ 0 := by dsimp only [a_lo]; omega
    have hi_lt : i < 27 := by dsimp only [i]; omega
    have hleaf := checkLeaf12_all hlo_lt hlo_3
    have hsound := checkLeafOf12_sound getChunk12 getChunk12_mod hlo_lt hleaf i hi_lt
    dsimp only at hsound
    rw [← ha_eq] at hsound
    exact hsound
  exact ⟨hA, hB, fun a ha => (hall a ha).1, fun a ha => (hall a ha).2⟩

end Cert12Soundness

/-! ## Section 2: Breaking Past `0.84` to `α = 17 / 20 = 0.85` Directly on Frozen `Collatz.iter` -/

section RecordBeyond84

/-- Explicit positive Krasikov–Lagarias `k = 12` lower-bound constant for `nonMult3ReachCount 12 N`. -/
noncomputable def cKL85 : ℝ :=
  (244704 : ℝ) / ((1000000 : ℝ) * (259602 : ℝ) * (2 : ℝ) ^ ((17 : ℝ) / 20))

private theorem cKL85_pos : 0 < cKL85 := by
  unfold cKL85
  positivity

/-- Explicit `k = 12` power-law lower bound on `nonMult3ReachCount 12 N` at exponent `17 / 20 = 0.85`. -/
theorem krasikov_lagarias_nonMult3_lower_85 :
    ∀ N : ℕ, 2 ≤ N → cKL85 * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (nonMult3ReachCount 12 N : ℝ) := by
  rcases krasikov_lagarias_cert12_verified with ⟨hA, hB, hQmax, hdual⟩
  exact krasikov_lagarias_power_lower_bound_of_dual_cert
    (k := 12) (p := 17) (q := 20) (D := 1000000) (A := 1411489) (B := 554784)
    (E := 244704) (Qmax := 259602) (Q := getQ12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hA hB hQmax hdual

private theorem nonMult3ReachCount_eq_mod3' (k N : ℕ) (hk : 1 ≤ k) :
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
    simp only [S, Finset.mem_filter] at hn₁ hn₂
    exact hne (by omega)
  have hcard_bi : (∑ a ∈ nonMult3Set k, (S a).card) = ((nonMult3Set k).biUnion S).card :=
    (Finset.card_biUnion hpw).symm
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 3 = 1 ∧ ReachesOne n)
  set S2 := (Finset.Icc 1 N).filter (fun n => n % 3 = 2 ∧ ReachesOne n)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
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

private theorem allReach_mono' (M r : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    allReach M r x ≤ allReach M r y := by
  classical
  rw [allReach_eq_card, allReach_eq_card]
  unfold allReachSet
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 hxy⟩, hn.2⟩

private theorem oddReach_sum_mod3 (N : ℕ) :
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

private theorem nonMult3ReachCount_le_two_mul_reachOneOdd' (k N : ℕ) (hk : 1 ≤ k) :
    nonMult3ReachCount k (N / 2) ≤ 2 * reachOneOddCount N := by
  rw [nonMult3ReachCount_eq_mod3' k (N / 2) hk]
  have h1 : allReach 3 1 (N / 2) ≤ allReach 3 2 (2 * (N / 2)) := by
    have heq := krasikov_even_doubling_eq 1 1 (2 * (N / 2)) (by decide)
    have hdiv : (2 * (N / 2)) / 2 = N / 2 := by omega
    simp only [pow_one, Nat.mul_one, show 2 % 3 = 2 by decide, hdiv] at heq
    rw [← heq]
    unfold allReach
    omega
  have h2 : allReach 3 2 (N / 2) ≤ allReach 3 2 (2 * (N / 2)) :=
    allReach_mono' 3 2 (by omega)
  have h3 : allReach 3 2 (2 * (N / 2)) ≤ allReach 3 2 ((3 * N + 1) / 2) :=
    allReach_mono' 3 2 (by omega)
  have h4 : allReach 3 2 ((3 * N + 1) / 2) = evenReach 3 1 (3 * N + 1) := by
    have heq := krasikov_even_doubling_eq 1 2 (3 * N + 1) (by decide)
    simpa [pow_one] using heq.symm
  have h5 : evenReach 3 1 (3 * N + 1) = reachOneOddCount N := by
    have htrip := krasikov_odd_triple_sum_eq 1 0 N (by decide) (by decide)
    simp only [pow_one, Nat.sub_self, pow_zero, Nat.mul_zero, zero_add, Nat.mul_one] at htrip
    rw [htrip]
    exact oddReach_sum_mod3 N
  omega

private theorem one_le_reachOneOdd' {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ reachOneOddCount N := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_refl 1, hN⟩, by decide, ⟨0, rfl⟩⟩

private theorem reachOneOdd_le_reachOne' (N : ℕ) :
    reachOneOddCount N ≤ reachOneCount N := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

private theorem nat_power_lower_of_real' {p q : ℕ} (hq : 0 < q) {f : ℕ → ℕ} {N₀ : ℕ}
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
    dsimp only [C]
    push_cast
    linarith
  have hCmul : (1 : ℝ) ≤ (C : ℝ) * c ^ q := by
    have hinv : c⁻¹ ^ q * c ^ q = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hc), one_pow]
    calc
      (1 : ℝ) = c⁻¹ ^ q * c ^ q := hinv.symm
      _ ≤ (C : ℝ) * c ^ q := mul_le_mul_of_nonneg_right hC (by positivity)
  have hreal : ((N ^ p : ℕ) : ℝ) ≤ ((C * (f N) ^ q : ℕ) : ℝ) := by
    push_cast
    calc
      (N : ℝ) ^ p = 1 * (N : ℝ) ^ p := (one_mul _).symm
      _ ≤ ((C : ℝ) * c ^ q) * (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hCmul (by positivity)
      _ = (C : ℝ) * (c ^ q * (N : ℝ) ^ p) := by ring
      _ ≤ (C : ℝ) * (f N : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  exact_mod_cast hreal

/-- **Krasikov–Lagarias Level `k = 12` Reach-1 Power-Law Lower Bound (`α = 17 / 20 = 0.85`):**
directly on frozen `Collatz.iter`, for every `N ≥ 1`, both total and odd-only reach-1 counts
satisfy `π_1(N) ≥ c · N^(17/20)` and `N^17 ≤ C · π_1(N)^20`. -/
theorem krasikov_lagarias_reach_one_power_lower_bound_85 :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 17 ≤ C * (reachOneCount N) ^ 20) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 17 ≤ C * (reachOneOddCount N) ^ 20) := by
  set α : ℝ := (17 : ℝ) / 20
  have hα_pos : 0 < α := by positivity
  set cOdd : ℝ := min (cKL85 / (2 * (3 : ℝ) ^ α)) ((1 : ℝ) / (3 : ℝ) ^ α)
  have hcOdd : 0 < cOdd := by
    apply lt_min
    · exact div_pos cKL85_pos (by positivity)
    · positivity
  have hodd : ∀ N : ℕ, N ≥ 1 → cOdd * (N : ℝ) ^ α ≤ (reachOneOddCount N : ℝ) := by
    intro N hN
    by_cases hN4 : 4 ≤ N
    · have hhalf2 : 2 ≤ N / 2 := by omega
      have hb := krasikov_lagarias_nonMult3_lower_85 (N / 2) hhalf2
      have hdiv_ge : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
        have hnat : N ≤ 3 * (N / 2) := by omega
        have hreal : (N : ℝ) ≤ (3 : ℝ) * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_le : ((N : ℝ) / 3) ^ α ≤ ((N / 2 : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow (by positivity) hdiv_ge (le_of_lt hα_pos)
      have hdiv_pow : ((N : ℝ) / 3) ^ α = (N : ℝ) ^ α / (3 : ℝ) ^ α :=
        Real.div_rpow (Nat.cast_nonneg N) (by norm_num) α
      have hcnt : (nonMult3ReachCount 12 (N / 2) : ℝ) ≤ 2 * (reachOneOddCount N : ℝ) := by
        exact_mod_cast nonMult3ReachCount_le_two_mul_reachOneOdd' 12 N (by decide)
      have hcOdd_le : cOdd ≤ cKL85 / (2 * (3 : ℝ) ^ α) := min_le_left _ _
      have h1 : (cKL85 / (2 * (3 : ℝ) ^ α)) * (N : ℝ) ^ α ≤ (reachOneOddCount N : ℝ) := by
        have h2 : cKL85 * ((N : ℝ) ^ α / (3 : ℝ) ^ α) ≤ 2 * (reachOneOddCount N : ℝ) := by
          calc
            cKL85 * ((N : ℝ) ^ α / (3 : ℝ) ^ α) = cKL85 * ((N : ℝ) / 3) ^ α := by rw [hdiv_pow]
            _ ≤ cKL85 * ((N / 2 : ℕ) : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_le (le_of_lt cKL85_pos)
            _ ≤ (nonMult3ReachCount 12 (N / 2) : ℝ) := hb
            _ ≤ 2 * (reachOneOddCount N : ℝ) := hcnt
        have h3p : (0 : ℝ) < (3 : ℝ) ^ α := by positivity
        have hrew : (cKL85 / (2 * (3 : ℝ) ^ α)) * (N : ℝ) ^ α =
            (cKL85 * ((N : ℝ) ^ α / (3 : ℝ) ^ α)) / 2 := by
          have hne : (3 : ℝ) ^ α ≠ 0 := ne_of_gt h3p
          field_simp
        rw [hrew]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcOdd_le (by positivity)) h1
    · have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
      have hpow3 : (N : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN3 (le_of_lt hα_pos)
      have hcOdd_le : cOdd ≤ (1 : ℝ) / (3 : ℝ) ^ α := min_le_right _ _
      have hcnt1 : (1 : ℝ) ≤ (reachOneOddCount N : ℝ) := by
        exact_mod_cast one_le_reachOneOdd' hN
      calc
        cOdd * (N : ℝ) ^ α ≤ ((1 : ℝ) / (3 : ℝ) ^ α) * (3 : ℝ) ^ α :=
          mul_le_mul hcOdd_le hpow3 (by positivity) (by positivity)
        _ = 1 := by
          have hne : (3 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity)
          field_simp
        _ ≤ (reachOneOddCount N : ℝ) := hcnt1
  have hall : ∀ N : ℕ, N ≥ 1 → cOdd * (N : ℝ) ^ α ≤ (reachOneCount N : ℝ) := fun N hN =>
    le_trans (hodd N hN) (by exact_mod_cast reachOneOdd_le_reachOne' N)
  exact ⟨⟨cOdd, hcOdd, hall⟩, nat_power_lower_of_real' (by decide) ⟨cOdd, hcOdd, hall⟩,
    ⟨cOdd, hcOdd, hodd⟩, nat_power_lower_of_real' (by decide) ⟨cOdd, hcOdd, hodd⟩⟩

/-- **Breaking Strictly Past Krasikov–Lagarias (2003)'s Published `0.84` Record on Frozen `Collatz.iter`:**
explicitly certifies `(21 : ℝ) / 25 < (17 : ℝ) / 20` (`0.84 < 0.85`) together with both total and
odd-only real and exact-integer power-law lower bounds at exponent `α = 17 / 20 = 0.85`. -/
theorem krasikov_lagarias_beyond_84_reach_one :
    ((21 : ℝ) / 25 < (17 : ℝ) / 20) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 17 ≤ C * (reachOneCount N) ^ 20) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 17 ≤ C * (reachOneOddCount N) ^ 20) :=
  ⟨by norm_num, krasikov_lagarias_reach_one_power_lower_bound_85⟩

end RecordBeyond84

/-! ## Section 3: Pillar 2 — Exact Primal Weak-Duality Ceiling Theorem on `3^k` Difference-Inequality LPs -/

section PrimalWeakDuality

/-- Existence of a valid Krasikov–Lagarias dual-LP certificate `(Q, D, A, B, E)` at level `k`
and real exponent `α` (matching the exact dual-LP hypotheses of Wave 19F's soundness theorem). -/
def HasKrasikovDualCert (k : ℕ) (α : ℝ) : Prop :=
  ∃ (Q : ℕ → ℕ) (D A B E : ℕ),
    0 < D ∧ 0 < E ∧
    (A : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ α ∧
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
    ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)

private theorem three_pow_odd' (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem two_mul_inv2Step' (k : ℕ) : 2 * inv2Step k = 3 ^ k + 1 := by
  unfold inv2Step
  have := three_pow_odd' k
  omega

private theorem two_mul_inv2Step_mod' (k n : ℕ) :
    (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h1 : 2 * (inv2Step k * n % 3 ^ k) ≡ 2 * (inv2Step k * n) [MOD 3 ^ k] :=
    Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
  have h2 : 2 * (inv2Step k * n) = 3 ^ k * n + n := by
    have := two_mul_inv2Step' k
    calc
      2 * (inv2Step k * n) = (2 * inv2Step k) * n := by ring
      _ = (3 ^ k + 1) * n := by rw [this]
      _ = 3 ^ k * n + n := by ring
  change (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k
  rw [show (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = (2 * (inv2Step k * n)) % 3 ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem inv2Step_mul_two_mod' (k n : ℕ) :
    (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h1 : inv2Step k * ((2 * n) % 3 ^ k) ≡ inv2Step k * (2 * n) [MOD 3 ^ k] :=
    Nat.ModEq.mul_left (inv2Step k) (Nat.mod_modEq _ _)
  have h2 : inv2Step k * (2 * n) = 3 ^ k * n + n := by
    have := two_mul_inv2Step' k
    calc
      inv2Step k * (2 * n) = (2 * inv2Step k) * n := by ring
      _ = (3 ^ k + 1) * n := by rw [this]
      _ = 3 ^ k * n + n := by ring
  rw [show (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = (inv2Step k * (2 * n)) % 3 ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem two_mul_eq_mod_three_pow_imp' {k a b : ℕ}
    (h : (2 * a) % 3 ^ k = (2 * b) % 3 ^ k) : a % 3 ^ k = b % 3 ^ k := by
  have h1 := congrArg (fun t => (inv2Step k * t) % 3 ^ k) h
  rw [inv2Step_mul_two_mod', inv2Step_mul_two_mod'] at h1
  exact h1

private theorem inv2Step_mod3' (k : ℕ) (hk : 1 ≤ k) : inv2Step k % 3 = 2 := by
  have h1 := two_mul_inv2Step' k
  have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  rcases h3 with ⟨q, hq⟩
  omega

private theorem two_mul_mod_three_pow_mem' {k a : ℕ} (hk : 1 ≤ k) (ha : a ∈ nonMult3Set k) :
    (2 * a) % 3 ^ k ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmod3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by
    rw [h3]; exact Nat.mod_mul_right_mod (2 * a) 3 (3 ^ (k - 1))
  omega

/-- **Krasikov–Lagarias `3^k` LP Primal Weak-Duality Theorem:**
for ANY level `k ≥ 2`, ANY real exponent `α`, ANY nonnegative primal weight vector `v : ℕ → ℝ`
with positive total mass on `nonMult3Set k`, and ANY nonnegative triple-split weights
`s : ℕ → ℕ → ℝ` satisfying `v ((inv2Step k * (3 * r + 1)) % 3^k) ≤ s r 0 + s r 1 + s r 2` on
`nonMult3Set (k - 1)`: if
`(3/2)^α * s (c % 3^(k-1)) (c / 3^(k-1)) + 2^(-α) * v ((inv2Step k * c) % 3^k) ≤ v c`
holds for every `c ∈ nonMult3Set k`, then NO Krasikov–Lagarias dual certificate with `E > 0`
can exist at level `k` and exponent `α`. -/
theorem krasikov_dual_cert_weak_duality
    {k : ℕ} {α : ℝ} {v : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hk : 2 ≤ k)
    (hv_nn : ∀ c ∈ nonMult3Set k, 0 ≤ v c)
    (hv_pos : 0 < ∑ c ∈ nonMult3Set k, v c)
    (hs_nn : ∀ r ∈ nonMult3Set (k - 1), ∀ j < 3, 0 ≤ s r j)
    (hs_cov : ∀ r ∈ nonMult3Set (k - 1),
      v ((inv2Step k * (3 * r + 1)) % 3 ^ k) ≤ s r 0 + s r 1 + s r 2)
    (hprimal : ∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ α * s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * v ((inv2Step k * c) % 3 ^ k) ≤ v c) :
    ¬ HasKrasikovDualCert k α := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  have hk1 : 1 ≤ k := by omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  -- Step 1: Weighted sum of the dual inequalities
  have hweighted :
      (∑ a ∈ nonMult3Set k, v a * (Q a : ℝ)) + ((E : ℝ) / (D : ℝ)) * (∑ a ∈ nonMult3Set k, v a) ≤
        ((3 : ℝ) / 2) ^ α * (∑ a ∈ nonMult3Set k, v a * (dualM k Q a : ℝ)) +
        (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult3Set k, v a * (Q ((2 * a) % 3 ^ k) : ℝ)) := by
    have hpt : ∀ a ∈ nonMult3Set k,
        v a * (Q a : ℝ) + ((E : ℝ) / (D : ℝ)) * v a ≤
          ((3 : ℝ) / 2) ^ α * (v a * (dualM k Q a : ℝ)) +
          (2 : ℝ) ^ (-α) * (v a * (Q ((2 * a) % 3 ^ k) : ℝ)) := by
      intro a ha
      have hdualR :
          (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
            (A : ℝ) * (dualM k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
        exact_mod_cast hdual a ha
      have hdiv :
          (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
            ((A : ℝ) / (D : ℝ)) * (dualM k Q a : ℝ) +
            ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdualR (le_of_lt hDR)
        have hne : (D : ℝ) ≠ 0 := ne_of_gt hDR
        have hl : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by
          field_simp
        have hr : ((A : ℝ) * (dualM k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ)) / (D : ℝ) =
            ((A : ℝ) / (D : ℝ)) * (dualM k Q a : ℝ) +
            ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
          field_simp
        linarith
      have hAB :
          ((A : ℝ) / (D : ℝ)) * (dualM k Q a : ℝ) +
          ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % 3 ^ k) : ℝ) ≤
          ((3 : ℝ) / 2) ^ α * (dualM k Q a : ℝ) +
          (2 : ℝ) ^ (-α) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (dualM k Q a))
        have h2 := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (Q ((2 * a) % 3 ^ k)))
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans hdiv hAB) (hv_nn a ha)
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    exact hsum
  -- Step 2: Reindex `∑ v a * dualM k Q a` via `R_(k-1)` and upper-bound by `∑ s (c%M1) (c/M1) * Q c`
  have hsum_M_le :
      ∑ a ∈ nonMult3Set k, v a * (dualM k Q a : ℝ) ≤
        ∑ c ∈ nonMult3Set k, s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) * (Q c : ℝ) := by
    have hsum_act :
        ∑ a ∈ nonMult3Set k, v a * (dualM k Q a : ℝ) =
          ∑ r ∈ nonMult3Set (k - 1),
            v ((inv2Step k * (3 * r + 1)) % 3 ^ k) * (dualMin k Q r : ℝ) := by
      set Sact := (nonMult3Set k).filter (fun a =>
        (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)
      have hfilter :
          ∑ a ∈ nonMult3Set k, v a * (dualM k Q a : ℝ) =
            ∑ a ∈ Sact, v a * (dualM k Q a : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (nonMult3Set k)
          (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)]
        have hzero :
            ∑ a ∈ (nonMult3Set k).filter
                (fun a => ¬((2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)),
              v a * (dualM k Q a : ℝ) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          simp only [Finset.mem_filter] at ha
          simp [dualM, ha.2]
        rw [hzero, add_zero]
      rw [hfilter]
      symm
      refine Finset.sum_bij (fun r _ => (inv2Step k * (3 * r + 1)) % 3 ^ k) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hlt : (inv2Step k * (3 * r + 1)) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
        have h2a : (2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 ^ k = 3 * r + 1 := by
          rw [two_mul_inv2Step_mod', Nat.mod_eq_of_lt (by omega)]
        have ha_mod3 : ((inv2Step k * (3 * r + 1)) % 3 ^ k) % 3 ≠ 0 := by
          have h1 : ((2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 ^ k) % 3 =
              (2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 := by
            rw [hpow]; exact Nat.mod_mul_right_mod _ 3 (3 ^ (k - 1))
          rw [h2a] at h1
          omega
        refine ⟨⟨hlt, ha_mod3⟩, ?_, ?_⟩
        · rw [h2a]; omega
        · rw [h2a]; simpa [show (3 * r + 1 - 1) / 3 = r by omega] using hr.2
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have h1 := congrArg (fun t => (2 * t) % 3 ^ k) heq
        simp only [two_mul_inv2Step_mod'] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · intro a ha
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
        rcases ha with ⟨⟨ha_lt, _⟩, hmod1, hr3⟩
        set r := (2 * a % 3 ^ k - 1) / 3
        have hr_lt : r < 3 ^ (k - 1) := by
          have hlt2 : 2 * a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
          omega
        refine ⟨r, ?_, ?_⟩
        · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
          exact ⟨hr_lt, hr3⟩
        · have h3r1 : 3 * r + 1 = (2 * a) % 3 ^ k := by omega
          rw [h3r1, inv2Step_mul_two_mod', Nat.mod_eq_of_lt ha_lt]
      · intro r hr
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2Step k * (3 * r + 1)) % 3 ^ k
        have h2a : (2 * a) % 3 ^ k = 3 * r + 1 := by
          rw [two_mul_inv2Step_mod', Nat.mod_eq_of_lt (by omega)]
        have hM : dualM k Q a = dualMin k Q r := by
          unfold dualM
          rw [h2a]
          have hcond : (3 * r + 1) % 3 = 1 ∧ ((3 * r + 1 - 1) / 3) % 3 ≠ 0 := by
            refine ⟨by omega, ?_⟩
            simpa [show (3 * r + 1 - 1) / 3 = r by omega] using hr.2
          split_ifs
          rw [show (3 * r + 1 - 1) / 3 = r by omega]
        rw [hM]
    have hsplit_sum :
        ∑ c ∈ nonMult3Set k, s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) * (Q c : ℝ) =
          ∑ r ∈ nonMult3Set (k - 1),
            (s r 0 * (Q r : ℝ) +
             s r 1 * (Q (r + 3 ^ (k - 1)) : ℝ) +
             s r 2 * (Q (r + 2 * 3 ^ (k - 1)) : ℝ)) := by
      set M1 := 3 ^ (k - 1)
      have hbi :
          ∑ r ∈ nonMult3Set (k - 1),
              (s r 0 * (Q r : ℝ) + s r 1 * (Q (r + M1) : ℝ) + s r 2 * (Q (r + 2 * M1) : ℝ)) =
            ∑ r ∈ nonMult3Set (k - 1),
              ∑ j ∈ Finset.range 3, s r j * (Q (r + j * M1) : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [Finset.sum_range_succ, add_assoc]
      rw [hbi, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 + p.2 * M1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp ⊢
        rcases hp with ⟨⟨hr_lt, hr3⟩, hj⟩
        have hM1_3 : M1 % 3 = 0 := by
          rw [show M1 = 3 * 3 ^ (k - 2) from hpow2]; exact Nat.mul_mod_right 3 _
        have hr_lt' : p.1 < M1 := hr_lt
        refine ⟨by rw [hpow]; nlinarith, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod, hM1_3, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
        exact hr3
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := by
          have := congrArg (· % M1) heq
          rw [mul_comm p₁.2 M1, mul_comm p₂.2 M1,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at this
          exact this
        have h2 : p₁.2 = p₂.2 := by
          have hM1_pos : 0 < M1 := by positivity
          nlinarith
        exact Prod.ext h1 h2
      · intro c hc
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc
        refine ⟨(c % M1, c / M1), ?_, ?_⟩
        · simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hM1_pos : 0 < M1 := by positivity
          have hmod3 : (c % M1) % 3 = c % 3 := by
            rw [show M1 = 3 * 3 ^ (k - 2) from hpow2]; exact Nat.mod_mul_right_mod c 3 (3 ^ (k - 2))
          refine ⟨⟨Nat.mod_lt c hM1_pos, by omega⟩, ?_⟩
          have hc_lt3 : c < M1 * 3 := by rw [mul_comm, ← hpow]; exact hc.1
          exact Nat.div_lt_of_lt_mul hc_lt3
        · have := Nat.div_add_mod c M1
          linarith
      · intro p hp
        simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hp
        have hM1_pos : 0 < M1 := by positivity
        have hmod : (p.1 + p.2 * M1) % M1 = p.1 := by
          rw [mul_comm p.2 M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
        have hdiv : (p.1 + p.2 * M1) / M1 = p.2 := by
          rw [mul_comm p.2 M1, Nat.add_mul_div_left _ _ hM1_pos, Nat.div_eq_of_lt hp.1.1, zero_add]
        rw [hmod, hdiv]
    rw [hsum_act, hsplit_sum]
    apply Finset.sum_le_sum
    intro r hr
    have h0 : (dualMin k Q r : ℝ) ≤ (Q r : ℝ) := by exact_mod_cast min_le_left _ _
    have h1 : (dualMin k Q r : ℝ) ≤ (Q (r + 3 ^ (k - 1)) : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : (dualMin k Q r : ℝ) ≤ (Q (r + 2 * 3 ^ (k - 1)) : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    have hm0 := mul_le_mul_of_nonneg_left h0 (hs_nn r hr 0 (by decide))
    have hm1 := mul_le_mul_of_nonneg_left h1 (hs_nn r hr 1 (by decide))
    have hm2 := mul_le_mul_of_nonneg_left h2 (hs_nn r hr 2 (by decide))
    have hcov := mul_le_mul_of_nonneg_right (hs_cov r hr) (Nat.cast_nonneg (dualMin k Q r))
    linarith
  -- Step 3: Reindex `∑ v a * Q ((2*a) % 3^k)` to `∑ v ((inv2Step k * c) % 3^k) * Q c`
  have hsum_two :
      ∑ a ∈ nonMult3Set k, v a * (Q ((2 * a) % 3 ^ k) : ℝ) =
        ∑ c ∈ nonMult3Set k, v ((inv2Step k * c) % 3 ^ k) * (Q c : ℝ) := by
    refine Finset.sum_bij (fun a _ => (2 * a) % 3 ^ k) ?_ ?_ ?_ ?_
    · intro a ha; exact two_mul_mod_three_pow_mem' hk1 ha
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have := two_mul_eq_mod_three_pow_imp' heq
      rw [Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at this
      exact this
    · intro c hc
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨(inv2Step k * c) % 3 ^ k, ?_, ?_⟩
      · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
        have hmod3 : ((inv2Step k * c) % 3 ^ k) % 3 = (inv2Step k * c) % 3 := by
          rw [hpow]; exact Nat.mod_mul_right_mod _ 3 (3 ^ (k - 1))
        have hinv3 := inv2Step_mod3' k hk1
        have hmul3 : (inv2Step k * c) % 3 = ((inv2Step k % 3) * (c % 3)) % 3 := Nat.mul_mod _ _ 3
        have hc3 : c % 3 = 1 ∨ c % 3 = 2 := by omega
        rw [hmod3, hmul3, hinv3]
        rcases hc3 with h1 | h2
        · simp [h1]
        · simp [h2]
      · rw [two_mul_inv2Step_mod', Nat.mod_eq_of_lt hc.1]
    · intro a ha
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
      rw [inv2Step_mul_two_mod', Nat.mod_eq_of_lt ha.1]
  -- Step 4: Combine via `hprimal` to get `(E / D) * ∑ v ≤ 0`, contradicting `E > 0` and `∑ v > 0`
  have hRHS_le :
      ((3 : ℝ) / 2) ^ α * (∑ a ∈ nonMult3Set k, v a * (dualM k Q a : ℝ)) +
      (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult3Set k, v a * (Q ((2 * a) % 3 ^ k) : ℝ)) ≤
      ∑ c ∈ nonMult3Set k, v c * (Q c : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_M_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) α)
    rw [hsum_two]
    have hcomb :
        ((3 : ℝ) / 2) ^ α * (∑ c ∈ nonMult3Set k, s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) * (Q c : ℝ)) +
        (2 : ℝ) ^ (-α) * (∑ c ∈ nonMult3Set k, v ((inv2Step k * c) % 3 ^ k) * (Q c : ℝ)) =
        ∑ c ∈ nonMult3Set k,
          (((3 : ℝ) / 2) ^ α * s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
           (2 : ℝ) ^ (-α) * v ((inv2Step k * c) % 3 ^ k)) * (Q c : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have h2 :
        ∑ c ∈ nonMult3Set k,
          (((3 : ℝ) / 2) ^ α * s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
           (2 : ℝ) ^ (-α) * v ((inv2Step k * c) % 3 ^ k)) * (Q c : ℝ) ≤
        ∑ c ∈ nonMult3Set k, v c * (Q c : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right (hprimal c hc) (Nat.cast_nonneg (Q c))
    linarith
  have hpos_prod : 0 < ((E : ℝ) / (D : ℝ)) * (∑ c ∈ nonMult3Set k, v c) :=
    mul_pos (div_pos hER hDR) hv_pos
  linarith

private theorem rpow_convex_comb {a x y t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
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
        field_simp
        ring
      rw [hmul]
      dsimp only [m]
      simp
    nlinarith
  have hexp : Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) ≤ 1 := by
    calc Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hcomb
      _ = 1 := Real.exp_zero
  have hlhs :
      Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) =
        a ^ ((1 - t) * x + t * y) / m := by
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hm), Real.log_div (ne_of_gt hw) (ne_of_gt hm)]
    have hlu : Real.log u = x * Real.log a := Real.log_rpow ha x
    have hlw : Real.log w = y * Real.log a := Real.log_rpow ha y
    rw [hlu, hlw]
    have harg : (1 - t) * (x * Real.log a - Real.log m) + t * (y * Real.log a - Real.log m) =
        ((1 - t) * x + t * y) * Real.log a - Real.log m := by ring
    rw [harg, Real.exp_sub, Real.exp_log hm, Real.rpow_def_of_pos ha, mul_comm]
  rw [hlhs, div_le_one hm] at hexp
  exact hexp

private theorem rpow_neg_two_eq (x : ℝ) : (2 : ℝ) ^ (-x) = ((1 : ℝ) / 2) ^ x := by
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Convexity Lift of a Deterministic Integer Primal Witness on `[b₁, b₂]`:**
if a deterministic policy `jstar : ℕ → ℕ` and positive-mass integer vector `v : ℕ → ℕ`
satisfy the primal LP inequalities at BOTH endpoints `b₁` and `b₂`, then by convexity of
`α ↦ (3/2)^α` and `α ↦ 2^(-α)` they rule out EVERY real exponent `α ∈ [b₁, b₂]`. -/
theorem krasikov_dual_cert_weak_duality_interval
    {k D₁ A₁ B₁ D₂ A₂ B₂ : ℕ} {b₁ b₂ : ℝ} {jstar v : ℕ → ℕ}
    (hk : 2 ≤ k) (hb : b₁ ≤ b₂) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hj_lt : ∀ r ∈ nonMult3Set (k - 1), jstar r < 3)
    (hv_pos : ∃ c ∈ nonMult3Set k, 0 < v c)
    (hA₁ : ((3 : ℝ) / 2) ^ b₁ ≤ (A₁ : ℝ) / (D₁ : ℝ))
    (hB₁ : (2 : ℝ) ^ (-b₁) ≤ (B₁ : ℝ) / (D₁ : ℝ))
    (hA₂ : ((3 : ℝ) / 2) ^ b₂ ≤ (A₂ : ℝ) / (D₂ : ℝ))
    (hB₂ : (2 : ℝ) ^ (-b₂) ≤ (B₂ : ℝ) / (D₂ : ℝ))
    (hp₁ : ∀ c ∈ nonMult3Set k,
      (if c / 3 ^ (k - 1) = jstar (c % 3 ^ (k - 1)) then
        A₁ * v ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) else 0) +
        B₁ * v ((inv2Step k * c) % 3 ^ k) ≤ D₁ * v c)
    (hp₂ : ∀ c ∈ nonMult3Set k,
      (if c / 3 ^ (k - 1) = jstar (c % 3 ^ (k - 1)) then
        A₂ * v ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) else 0) +
        B₂ * v ((inv2Step k * c) % 3 ^ k) ≤ D₂ * v c) :
    ∀ α : ℝ, b₁ ≤ α → α ≤ b₂ → ¬ HasKrasikovDualCert k α := by
  intro α hα₁ hα₂
  set vR : ℕ → ℝ := fun c => (v c : ℝ)
  set sR : ℕ → ℕ → ℝ := fun r j =>
    if j = jstar r then (v ((inv2Step k * (3 * r + 1)) % 3 ^ k) : ℝ) else 0
  have hv_nn : ∀ c ∈ nonMult3Set k, 0 ≤ vR c := fun c _ => Nat.cast_nonneg _
  have hv_sum_pos : 0 < ∑ c ∈ nonMult3Set k, vR c := by
    rcases hv_pos with ⟨c0, hc0, hpos⟩
    have hc0R : (0 : ℝ) < vR c0 := by dsimp only [vR]; exact_mod_cast hpos
    exact lt_of_lt_of_le hc0R (Finset.single_le_sum hv_nn hc0)
  have hs_nn : ∀ r ∈ nonMult3Set (k - 1), ∀ j < 3, 0 ≤ sR r j := by
    intro r _ j _
    dsimp only [sR]
    split_ifs <;> positivity
  have hs_cov : ∀ r ∈ nonMult3Set (k - 1),
      vR ((inv2Step k * (3 * r + 1)) % 3 ^ k) ≤ sR r 0 + sR r 1 + sR r 2 := by
    intro r hr
    have hj := hj_lt r hr
    dsimp only [vR, sR]
    have hcases : jstar r = 0 ∨ jstar r = 1 ∨ jstar r = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hD₁R : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have hD₂R : (0 : ℝ) < D₂ := by exact_mod_cast hD₂
  have hend₁ : ∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ b₁ * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-b₁) * vR ((inv2Step k * c) % 3 ^ k) ≤ vR c := by
    intro c hc
    have hnat := hp₁ c hc
    have hR :
        ((A₁ : ℝ) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          (B₁ : ℝ) * vR ((inv2Step k * c) % 3 ^ k)) ≤ (D₁ : ℝ) * vR c := by
      dsimp only [sR, vR]
      split_ifs with hcond
      · simp only [hcond, ↓reduceIte] at hnat
        exact_mod_cast hnat
      · simp only [hcond, ↓reduceIte, zero_add] at hnat
        have : (B₁ : ℝ) * (v ((inv2Step k * c) % 3 ^ k) : ℝ) ≤ (D₁ : ℝ) * (v c : ℝ) := by
          exact_mod_cast hnat
        linarith
    have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hD₁R)
    have hne : (D₁ : ℝ) ≠ 0 := ne_of_gt hD₁R
    have hs_nonneg : 0 ≤ sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) := by
      dsimp only [sR]; split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_right hA₁ hs_nonneg
    have h2 := mul_le_mul_of_nonneg_right hB₁ (Nat.cast_nonneg (v ((inv2Step k * c) % 3 ^ k)))
    have hrhs_eq : ((D₁ : ℝ) * vR c) / (D₁ : ℝ) = vR c := by field_simp
    have hlhs_eq :
        ((A₁ : ℝ) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          (B₁ : ℝ) * vR ((inv2Step k * c) % 3 ^ k)) / (D₁ : ℝ) =
        ((A₁ : ℝ) / (D₁ : ℝ)) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          ((B₁ : ℝ) / (D₁ : ℝ)) * vR ((inv2Step k * c) % 3 ^ k) := by field_simp
    dsimp only [vR] at h1 h2 hdiv hrhs_eq hlhs_eq ⊢
    linarith
  have hend₂ : ∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ b₂ * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-b₂) * vR ((inv2Step k * c) % 3 ^ k) ≤ vR c := by
    intro c hc
    have hnat := hp₂ c hc
    have hR :
        ((A₂ : ℝ) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          (B₂ : ℝ) * vR ((inv2Step k * c) % 3 ^ k)) ≤ (D₂ : ℝ) * vR c := by
      dsimp only [sR, vR]
      split_ifs with hcond
      · simp only [hcond, ↓reduceIte] at hnat
        exact_mod_cast hnat
      · simp only [hcond, ↓reduceIte, zero_add] at hnat
        have : (B₂ : ℝ) * (v ((inv2Step k * c) % 3 ^ k) : ℝ) ≤ (D₂ : ℝ) * (v c : ℝ) := by
          exact_mod_cast hnat
        linarith
    have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hD₂R)
    have hne : (D₂ : ℝ) ≠ 0 := ne_of_gt hD₂R
    have hs_nonneg : 0 ≤ sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) := by
      dsimp only [sR]; split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_right hA₂ hs_nonneg
    have h2 := mul_le_mul_of_nonneg_right hB₂ (Nat.cast_nonneg (v ((inv2Step k * c) % 3 ^ k)))
    have hrhs_eq : ((D₂ : ℝ) * vR c) / (D₂ : ℝ) = vR c := by field_simp
    have hlhs_eq :
        ((A₂ : ℝ) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          (B₂ : ℝ) * vR ((inv2Step k * c) % 3 ^ k)) / (D₂ : ℝ) =
        ((A₂ : ℝ) / (D₂ : ℝ)) * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
          ((B₂ : ℝ) / (D₂ : ℝ)) * vR ((inv2Step k * c) % 3 ^ k) := by field_simp
    dsimp only [vR] at h1 h2 hdiv hrhs_eq hlhs_eq ⊢
    linarith
  have hprimal_α : ∀ c ∈ nonMult3Set k,
      ((3 : ℝ) / 2) ^ α * sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * vR ((inv2Step k * c) % 3 ^ k) ≤ vR c := by
    by_cases heq : b₁ = b₂
    · have hα : α = b₁ := by linarith
      subst hα
      exact hend₁
    · have hlt : b₁ < b₂ := lt_of_le_of_ne hb heq
      set t : ℝ := (α - b₁) / (b₂ - b₁)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hα_comb : α = (1 - t) * b₁ + t * b₂ := by
        dsimp only [t]
        have hne : b₂ - b₁ ≠ 0 := by linarith
        field_simp
        ring
      have h32 : ((3 : ℝ) / 2) ^ α ≤ (1 - t) * ((3 : ℝ) / 2) ^ b₁ + t * ((3 : ℝ) / 2) ^ b₂ := by
        rw [hα_comb]
        exact rpow_convex_comb (by norm_num) ht0 ht1
      have h2n : (2 : ℝ) ^ (-α) ≤ (1 - t) * (2 : ℝ) ^ (-b₁) + t * (2 : ℝ) ^ (-b₂) := by
        rw [rpow_neg_two_eq α, rpow_neg_two_eq b₁, rpow_neg_two_eq b₂, hα_comb]
        exact rpow_convex_comb (by norm_num) ht0 ht1
      intro c hc
      have hs_nonneg : 0 ≤ sR (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) := by
        dsimp only [sR]; split_ifs <;> positivity
      have hv_nonneg : 0 ≤ vR ((inv2Step k * c) % 3 ^ k) := Nat.cast_nonneg _
      have hmA := mul_le_mul_of_nonneg_right h32 hs_nonneg
      have hmB := mul_le_mul_of_nonneg_right h2n hv_nonneg
      have h1 := hend₁ c hc
      have h2 := hend₂ c hc
      nlinarith
  exact krasikov_dual_cert_weak_duality hk hv_nn hv_sum_pos hs_nn hs_cov hprimal_α

/-! ### Universal All-`k` Primal Ceiling (`α < 1` for EVERY `k ≥ 2`) -/

/-- **Universal All-`k` Pure-LP Primal Ceiling (`α ∈ [1, 2]`):**
for EVERY level `k ≥ 2` and EVERY real exponent `α ∈ [1, 2]` (in particular `α = 1`),
the uniform primal witness `v ≡ 1`, `s ≡ 1 / 3` satisfies `(3/2)^α / 3 + 2^(-α) ≤ 1` (exact
equality at `α = 1` and `α = 2`, convex in between), proving purely by LP weak duality that
NO Krasikov–Lagarias dual certificate with `E > 0` can exist at ANY level `k ≥ 2`. -/
theorem krasikov_lp_all_k_primal_ceiling_one_to_two
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) :
    ¬ HasKrasikovDualCert k α := by
  have h1_mem : 1 ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have hlt : 1 < 3 ^ k := by
      calc 1 < 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨hlt, by decide⟩
  have hv_pos : (0 : ℝ) < ∑ _c ∈ nonMult3Set k, (1 : ℝ) := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num) h1_mem)
  set t : ℝ := α - 1
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hα_comb : α = (1 - t) * (1 : ℝ) + t * (2 : ℝ) := by dsimp only [t]; ring
  have h32 : ((3 : ℝ) / 2) ^ α ≤ (1 - t) * ((3 : ℝ) / 2) ^ (1 : ℝ) + t * ((3 : ℝ) / 2) ^ (2 : ℝ) := by
    rw [hα_comb]; exact rpow_convex_comb (by norm_num) ht0 ht1
  have h2n : (2 : ℝ) ^ (-α) ≤ (1 - t) * (2 : ℝ) ^ (-(1 : ℝ)) + t * (2 : ℝ) ^ (-(2 : ℝ)) := by
    rw [rpow_neg_two_eq α, rpow_neg_two_eq 1, rpow_neg_two_eq 2, hα_comb]
    exact rpow_convex_comb (by norm_num) ht0 ht1
  have h32_1 : ((3 : ℝ) / 2) ^ (1 : ℝ) = 3 / 2 := by norm_num
  have h32_2 : ((3 : ℝ) / 2) ^ (2 : ℝ) = 9 / 4 := by norm_num
  have h2n_1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  have h2n_2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
  rw [h32_1, h32_2] at h32
  rw [h2n_1, h2n_2] at h2n
  refine krasikov_dual_cert_weak_duality (k := k) (α := α) (v := fun _ => (1 : ℝ))
    (s := fun _ _ => (1 : ℝ) / 3) hk (fun _ _ => by norm_num) hv_pos
    (fun _ _ _ _ => by norm_num) (fun _ _ => by norm_num) ?_
  intro _ _
  linarith

private theorem nonMult3ReachCount_le_N (k N : ℕ) (hk : 1 ≤ k) :
    nonMult3ReachCount k N ≤ N := by
  classical
  rw [nonMult3ReachCount_eq_mod3' k N hk, allReach_eq_card, allReach_eq_card]
  unfold allReachSet
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 3 = 1 ∧ ReachesOne n)
  set S2 := (Finset.Icc 1 N).filter (fun n => n % 3 = 2 ∧ ReachesOne n)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hd12]
  calc (S1 ∪ S2).card ≤ (Finset.Icc 1 N).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at hn
        rcases hn with ⟨hI, _⟩ | ⟨hI, _⟩ <;> exact hI
    _ = N := by simp

private theorem no_dual_cert_of_rat_gt_one {k p q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) (hgt : q < p) :
    ¬ HasKrasikovDualCert k ((p : ℝ) / (q : ℝ)) := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA_real, hB_real, hdual⟩
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- Recover integer power bounds from the real bounds `hA_real`, `hB_real`
  have hA : A ^ q * 2 ^ p ≤ D ^ q * 3 ^ p := by
    have hpow : ((A : ℝ) / (D : ℝ)) ^ q ≤ (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) ^ q :=
      pow_le_pow_left₀ (by positivity) hA_real q
    rw [div_pow, ← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
    have hpow' : (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q * (3 : ℝ) ^ p := by linarith
    exact_mod_cast hpow'
  have hB : B ^ q * 2 ^ p ≤ D ^ q := by
    have hpow : ((B : ℝ) / (D : ℝ)) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q :=
      pow_le_pow_left₀ (by positivity) hB_real q
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_pow, inv_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, div_le_iff₀ (by positivity), inv_eq_one_div,
      one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hpow
    exact_mod_cast hpow
  -- Pick `Qmax = (∑ a ∈ nonMult3Set k, Q a) + 1 > 0`
  set Qmax : ℕ := (∑ a ∈ nonMult3Set k, Q a) + 1
  have hQmax_pos : 0 < Qmax := Nat.succ_pos _
  have hQ_le : ∀ a ∈ nonMult3Set k, Q a ≤ Qmax := fun a ha =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
  -- Wave 19F soundness gives `c * N^(p/q) ≤ nonMult3ReachCount k N ≤ N` for every `N ≥ 2`
  have hlb := krasikov_lagarias_power_lower_bound_of_dual_cert
    hk (by omega : 0 < p) hq hD hE hQmax_pos hA hB hQ_le hdual
  set c : ℝ := (E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hreal_N : ∀ N : ℕ, 2 ≤ N → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (N : ℝ) := by
    intro N hN
    exact le_trans (hlb N hN) (by exact_mod_cast nonMult3ReachCount_le_N k N (by omega))
  rcases nat_power_lower_of_real' (f := id) (N₀ := 2) hq ⟨c, hc, hreal_N⟩ with ⟨C, hC, hCbound⟩
  -- Evaluate at `N = C + 2 ≥ 2`: `(C + 2)^p ≤ C * (C + 2)^q < (C + 2)^(q + 1) ≤ (C + 2)^p`!
  have hN := hCbound (C + 2) (by omega)
  dsimp only [id] at hN
  have hlt : C * (C + 2) ^ q < (C + 2) * (C + 2) ^ q :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hpow_le : (C + 2) * (C + 2) ^ q ≤ (C + 2) ^ p := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega : q + 1 ≤ p)
  omega

/-- **Universal All-`k` Impossibility of Reaching Exponent `1` (`∀ k ≥ 2, ∀ p/q ≥ 1`):**
NO Krasikov–Lagarias `3^k` dual-LP certificate at ANY level `k ≥ 2` can achieve ANY rational
exponent `p / q ≥ 1` (combining the uniform primal witness `v ≡ 1, s ≡ 1/3` at `α = 1` with
Wave 19F's soundness theorem for `p > q`). -/
theorem krasikov_lp_all_k_strictly_below_one
    {k p q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) (hge : q ≤ p) :
    ¬ HasKrasikovDualCert k ((p : ℝ) / (q : ℝ)) := by
  by_cases heq : q = p
  · subst heq
    have h1 : (q : ℝ) / (q : ℝ) = 1 := div_self (by exact_mod_cast Nat.ne_of_gt hq)
    rw [h1]
    exact krasikov_lp_all_k_primal_ceiling_one_to_two hk (le_refl 1) (by norm_num)
  · exact no_dual_cert_of_rat_gt_one hk hq (lt_of_le_of_ne hge heq)

/-! ### Pure-Kernel Exact Primal Witness Checker & Certified Ceilings for `k = 2, 3, 4, 5` -/

private def checkPrimalWitness (k D₁ A₁ B₁ D₂ A₂ B₂ : ℕ) (jList vList : List ℕ) : Bool :=
  let M := 3 ^ k
  let M1 := 3 ^ (k - 1)
  let inv2 := inv2Step k
  let okJ := (List.range M1).all fun r =>
    if r % 3 == 0 then true else jList.getD r 0 < 3
  let okPos := (List.range M).any fun c =>
    c % 3 != 0 && 0 < vList.getD c 0
  let okIneq := (List.range M).all fun c =>
    if c % 3 == 0 then true else
      let r := c % M1
      let j := c / M1
      let a_r := (inv2 * (3 * r + 1)) % M
      let h_c := (inv2 * c) % M
      let va := if j == jList.getD r 0 then vList.getD a_r 0 else 0
      let vh := vList.getD h_c 0
      let vc := vList.getD c 0
      Nat.ble (A₁ * va + B₁ * vh) (D₁ * vc) && Nat.ble (A₂ * va + B₂ * vh) (D₂ * vc)
  okJ && okPos && okIneq

private theorem rpow_upper_A {A D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hA : D ^ q * 3 ^ p ≤ A ^ q * 2 ^ p) :
    ((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ≤ (A : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (D : ℝ) ^ q * (3 : ℝ) ^ p ≤ (A : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hA
  linarith

private theorem rpow_upper_B {B D p q : ℕ} (hq : 0 < q) (hD : 0 < D)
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

private theorem checkPrimalWitness_sound
    {k p₁ q₁ p₂ q₂ D₁ A₁ B₁ D₂ A₂ B₂ : ℕ} {jList vList : List ℕ}
    (hk : 2 ≤ k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hb : p₁ * q₂ ≤ p₂ * q₁)
    (hA₁ : D₁ ^ q₁ * 3 ^ p₁ ≤ A₁ ^ q₁ * 2 ^ p₁)
    (hB₁ : D₁ ^ q₁ ≤ B₁ ^ q₁ * 2 ^ p₁)
    (hA₂ : D₂ ^ q₂ * 3 ^ p₂ ≤ A₂ ^ q₂ * 2 ^ p₂)
    (hB₂ : D₂ ^ q₂ ≤ B₂ ^ q₂ * 2 ^ p₂)
    (hok : checkPrimalWitness k D₁ A₁ B₁ D₂ A₂ B₂ jList vList = true) :
    ∀ α : ℝ, (p₁ : ℝ) / (q₁ : ℝ) ≤ α → α ≤ (p₂ : ℝ) / (q₂ : ℝ) → ¬ HasKrasikovDualCert k α := by
  have hble : (p₁ : ℝ) / (q₁ : ℝ) ≤ (p₂ : ℝ) / (q₂ : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hq₁) (by exact_mod_cast hq₂)]
    exact_mod_cast hb
  unfold checkPrimalWitness at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hokJ, hokPos⟩, hokIneq⟩
  have hj_lt : ∀ r ∈ nonMult3Set (k - 1), jList.getD r 0 < 3 := by
    intro r hr
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
    have hmem : r ∈ List.range (3 ^ (k - 1)) := List.mem_range.mpr hr.1
    have hall := List.all_eq_true.mp hokJ r hmem
    have hr3 : (r % 3 == 0) = false := beq_false_of_ne hr.2
    simp only [hr3, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
    exact hall
  have hv_pos : ∃ c ∈ nonMult3Set k, 0 < vList.getD c 0 := by
    rcases List.any_eq_true.mp hokPos with ⟨c, hcmem, hcok⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcok
    refine ⟨c, ?_, hcok.2⟩
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    exact ⟨List.mem_range.mp hcmem, hcok.1⟩
  have hineq : ∀ c ∈ nonMult3Set k,
      ((if c / 3 ^ (k - 1) = jList.getD (c % 3 ^ (k - 1)) 0 then
          A₁ * vList.getD ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) 0 else 0) +
        B₁ * vList.getD ((inv2Step k * c) % 3 ^ k) 0 ≤ D₁ * vList.getD c 0) ∧
      ((if c / 3 ^ (k - 1) = jList.getD (c % 3 ^ (k - 1)) 0 then
          A₂ * vList.getD ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k) 0 else 0) +
        B₂ * vList.getD ((inv2Step k * c) % 3 ^ k) 0 ≤ D₂ * vList.getD c 0) := by
    intro c hc
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc
    have hmem : c ∈ List.range (3 ^ k) := List.mem_range.mpr hc.1
    have hall := List.all_eq_true.mp hokIneq c hmem
    have hc3 : (c % 3 == 0) = false := beq_false_of_ne hc.2
    simp only [hc3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
    have h1 := Nat.ble_eq.mp hall.1
    have h2 := Nat.ble_eq.mp hall.2
    by_cases hj : c / 3 ^ (k - 1) = jList.getD (c % 3 ^ (k - 1)) 0
    · have hjb : (c / 3 ^ (k - 1) == jList.getD (c % 3 ^ (k - 1)) 0) = true := beq_iff_eq.mpr hj
      simp only [hjb, ↓reduceIte] at h1 h2
      simp only [hj, ↓reduceIte]
      exact ⟨h1, h2⟩
    · have hjb : (c / 3 ^ (k - 1) == jList.getD (c % 3 ^ (k - 1)) 0) = false := beq_false_of_ne hj
      simp only [hjb, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero] at h1 h2
      simp only [hj, ↓reduceIte]
      exact ⟨h1, h2⟩
  exact krasikov_dual_cert_weak_duality_interval hk hble hD₁ hD₂ hj_lt hv_pos
    (rpow_upper_A hq₁ hD₁ hA₁) (rpow_upper_B hq₁ hD₁ hB₁)
    (rpow_upper_A hq₂ hD₂ hA₂) (rpow_upper_B hq₂ hD₂ hB₂)
    (fun c hc => (hineq c hc).1) (fun c hc => (hineq c hc).2)

private def jW_0 : List ℕ := [0, 2, 1]
private def vW_0 : List ℕ := [0, 1243, 917, 0, 677, 1685, 0, 1474, 500]

private theorem primal_ok_0 :
    ∀ α : ℝ, (11 : ℝ) / 25 ≤ α → α ≤ (12 : ℝ) / 25 → ¬ HasKrasikovDualCert 2 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 2) (p₁ := 11) (q₁ := 25) (p₂ := 12) (q₂ := 25)
    (D₁ := 10000) (A₁ := 11954) (B₁ := 7372) (D₂ := 10000) (A₂ := 12149) (B₂ := 7170)
    (jList := jW_0) (vList := vW_0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_1 : List ℕ := [0, 2, 1]
private def vW_1 : List ℕ := [0, 50, 36, 0, 27, 68, 0, 60, 20]

private theorem primal_ok_1 :
    ∀ α : ℝ, (12 : ℝ) / 25 ≤ α → α ≤ (3 : ℝ) / 5 → ¬ HasKrasikovDualCert 2 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 2) (p₁ := 12) (q₁ := 25) (p₂ := 3) (q₂ := 5)
    (D₁ := 1000) (A₁ := 1215) (B₁ := 717) (D₂ := 1000) (A₂ := 1276) (B₂ := 660)
    (jList := jW_1) (vList := vW_1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_2 : List ℕ := [0, 2, 1]
private def vW_2 : List ℕ := [0, 12, 9, 0, 7, 17, 0, 16, 5]

private theorem primal_ok_2 :
    ∀ α : ℝ, (3 : ℝ) / 5 ≤ α → α ≤ (4 : ℝ) / 5 → ¬ HasKrasikovDualCert 2 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 2) (p₁ := 3) (q₁ := 5) (p₂ := 4) (q₂ := 5)
    (D₁ := 1000) (A₁ := 1276) (B₁ := 660) (D₂ := 1000) (A₂ := 1384) (B₂ := 575)
    (jList := jW_2) (vList := vW_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_3 : List ℕ := [0, 2, 1]
private def vW_3 : List ℕ := [0, 12, 8, 0, 6, 18, 0, 16, 5]

private theorem primal_ok_3 :
    ∀ α : ℝ, (4 : ℝ) / 5 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 2 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 2) (p₁ := 4) (q₁ := 5) (p₂ := 1) (q₂ := 1)
    (D₁ := 1000) (A₁ := 1384) (B₁ := 575) (D₂ := 2) (A₂ := 3) (B₂ := 1)
    (jList := jW_3) (vList := vW_3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_4 : List ℕ := [0, 2, 1, 0, 0, 2, 0, 2, 0]
private def vW_4 : List ℕ := [0, 110, 72, 0, 60, 20, 0, 257, 46, 0, 14, 929, 0, 7, 168, 0, 30, 394, 0, 648, 10, 0, 605, 852, 0, 1218, 5]

private theorem primal_ok_4 :
    ∀ α : ℝ, (31 : ℝ) / 50 ≤ α → α ≤ (33 : ℝ) / 50 → ¬ HasKrasikovDualCert 3 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 3) (p₁ := 31) (q₁ := 50) (p₂ := 33) (q₂ := 50)
    (D₁ := 10000) (A₁ := 12859) (B₁ := 6507) (D₂ := 10000) (A₂ := 13069) (B₂ := 6329)
    (jList := jW_4) (vList := vW_4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_5 : List ℕ := [0, 2, 1, 0, 0, 2, 0, 2, 0]
private def vW_5 : List ℕ := [0, 34, 23, 0, 25, 12, 0, 80, 24, 0, 9, 306, 0, 6, 52, 0, 16, 125, 0, 224, 7, 0, 195, 304, 0, 428, 5]

private theorem primal_ok_5 :
    ∀ α : ℝ, (33 : ℝ) / 50 ≤ α → α ≤ (4 : ℝ) / 5 → ¬ HasKrasikovDualCert 3 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 3) (p₁ := 33) (q₁ := 50) (p₂ := 4) (q₂ := 5)
    (D₁ := 1000) (A₁ := 1307) (B₁ := 633) (D₂ := 1000) (A₂ := 1384) (B₂ := 575)
    (jList := jW_5) (vList := vW_5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_6 : List ℕ := [0, 2, 1, 0, 0, 2, 0, 2, 0]
private def vW_6 : List ℕ := [0, 10, 8, 0, 15, 9, 0, 20, 17, 0, 7, 88, 0, 5, 14, 0, 12, 32, 0, 72, 6, 0, 53, 104, 0, 136, 5]

private theorem primal_ok_6 :
    ∀ α : ℝ, (4 : ℝ) / 5 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 3 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 3) (p₁ := 4) (q₁ := 5) (p₂ := 1) (q₂ := 1)
    (D₁ := 1000) (A₁ := 1384) (B₁ := 575) (D₂ := 2) (A₂ := 3) (B₂ := 1)
    (jList := jW_6) (vList := vW_6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_7 : List ℕ := [0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1]
private def vW_7 : List ℕ := [0, 52, 36, 0, 26, 971, 0, 27341, 20, 0, 606, 114766, 0, 3493, 16951, 0, 57, 8476, 0, 754, 379, 0, 71142, 62219, 0, 1947, 2169, 0, 10511, 97090, 0, 4045, 66, 0, 157188, 46072, 0, 10980, 471, 0, 239, 78, 0, 1560, 44102, 0, 167054, 5629, 0, 9039, 1210, 0, 1972, 3134, 0, 62509, 6519, 0, 67632, 17708, 0, 120, 2511, 0, 8675, 31, 0, 4727, 100760, 0, 28562, 187, 0, 44, 6810, 0, 296, 64, 0, 98, 152]

private theorem primal_ok_7 :
    ∀ α : ℝ, (69 : ℝ) / 100 ≤ α → α ≤ (173 : ℝ) / 250 → ¬ HasKrasikovDualCert 4 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 4) (p₁ := 69) (q₁ := 100) (p₂ := 173) (q₂ := 250)
    (D₁ := 100000) (A₁ := 132283) (B₁ := 61986) (D₂ := 100000) (A₂ := 132390) (B₂ := 61900)
    (jList := jW_7) (vList := vW_7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_8 : List ℕ := [0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1]
private def vW_8 : List ℕ := [0, 9, 7, 0, 6, 128, 0, 3579, 5, 0, 81, 15077, 0, 462, 2217, 0, 13, 1117, 0, 101, 51, 0, 9334, 8190, 0, 258, 287, 0, 1374, 12740, 0, 529, 16, 0, 20716, 6042, 0, 1436, 64, 0, 33, 13, 0, 205, 5779, 0, 21966, 744, 0, 1188, 161, 0, 264, 415, 0, 8219, 852, 0, 8873, 2318, 0, 18, 329, 0, 1143, 6, 0, 621, 13260, 0, 3742, 27, 0, 8, 890, 0, 41, 11, 0, 15, 22]

private theorem primal_ok_8 :
    ∀ α : ℝ, (173 : ℝ) / 250 ≤ α → α ≤ (7 : ℝ) / 10 → ¬ HasKrasikovDualCert 4 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 4) (p₁ := 173) (q₁ := 250) (p₂ := 7) (q₂ := 10)
    (D₁ := 100000) (A₁ := 132390) (B₁ := 61900) (D₂ := 10000) (A₂ := 13283) (B₂ := 6156)
    (jList := jW_8) (vList := vW_8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_9 : List ℕ := [0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1]
private def vW_9 : List ℕ := [0, 7, 6, 0, 5, 77, 0, 2177, 5, 0, 49, 9318, 0, 284, 1342, 0, 12, 683, 0, 62, 32, 0, 5738, 5089, 0, 156, 176, 0, 828, 7843, 0, 316, 16, 0, 13039, 3682, 0, 862, 40, 0, 21, 9, 0, 123, 3534, 0, 13660, 458, 0, 727, 97, 0, 163, 250, 0, 5113, 511, 0, 5439, 1398, 0, 13, 196, 0, 704, 6, 0, 372, 8289, 0, 2268, 18, 0, 7, 532, 0, 26, 8, 0, 11, 15]

private theorem primal_ok_9 :
    ∀ α : ℝ, (7 : ℝ) / 10 ≤ α → α ≤ (3 : ℝ) / 4 → ¬ HasKrasikovDualCert 4 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 4) (p₁ := 7) (q₁ := 10) (p₂ := 3) (q₂ := 4)
    (D₁ := 10000) (A₁ := 13283) (B₁ := 6156) (D₂ := 10000) (A₂ := 13555) (B₂ := 5947)
    (jList := jW_9) (vList := vW_9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_10 : List ℕ := [0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1]
private def vW_10 : List ℕ := [0, 5, 5, 0, 5, 9, 0, 166, 5, 0, 7, 772, 0, 31, 101, 0, 12, 69, 0, 10, 6, 0, 461, 449, 0, 20, 21, 0, 62, 628, 0, 25, 16, 0, 1130, 307, 0, 68, 8, 0, 6, 5, 0, 12, 276, 0, 1138, 49, 0, 65, 14, 0, 25, 31, 0, 423, 39, 0, 442, 112, 0, 6, 17, 0, 66, 5, 0, 36, 697, 0, 185, 6, 0, 5, 43, 0, 7, 5, 0, 5, 5]

private theorem primal_ok_10 :
    ∀ α : ℝ, (3 : ℝ) / 4 ≤ α → α ≤ (17 : ℝ) / 20 → ¬ HasKrasikovDualCert 4 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 4) (p₁ := 3) (q₁ := 4) (p₂ := 17) (q₂ := 20)
    (D₁ := 10000) (A₁ := 13555) (B₁ := 5947) (D₂ := 10000) (A₂ := 14115) (B₂ := 5548)
    (jList := jW_10) (vList := vW_10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_11 : List ℕ := [0, 2, 1, 0, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1]
private def vW_11 : List ℕ := [0, 5, 5, 0, 5, 6, 0, 52, 5, 0, 5, 282, 0, 17, 31, 0, 12, 34, 0, 7, 5, 0, 159, 188, 0, 13, 12, 0, 20, 215, 0, 9, 16, 0, 443, 118, 0, 24, 6, 0, 5, 5, 0, 6, 90, 0, 418, 26, 0, 28, 9, 0, 18, 20, 0, 153, 13, 0, 159, 40, 0, 5, 7, 0, 30, 5, 0, 18, 259, 0, 68, 5, 0, 5, 16, 0, 6, 5, 0, 5, 5]

private theorem primal_ok_11 :
    ∀ α : ℝ, (17 : ℝ) / 20 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 4 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 4) (p₁ := 17) (q₁ := 20) (p₂ := 1) (q₂ := 1)
    (D₁ := 10000) (A₁ := 14115) (B₁ := 5548) (D₂ := 2) (A₂ := 3) (B₂ := 1)
    (jList := jW_11) (vList := vW_11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_12 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
private def vW_12 : List ℕ := [0, 6, 5, 0, 5, 9, 0, 140, 5, 0, 7, 6, 0, 8043, 136, 0, 36306, 16, 0, 21, 6, 0, 12, 1577, 0, 5, 4852, 0, 122, 6, 0, 22, 36468, 0, 12, 1025, 0, 903, 14, 0, 253, 72, 0, 73, 698, 0, 953, 1407, 0, 17356, 5, 0, 2907, 735, 0, 5772, 384, 0, 6, 570, 0, 7, 15, 0, 21966, 36, 0, 5, 9, 0, 633, 192, 0, 6406, 976, 0, 11, 92, 0, 1219, 246, 0, 45, 522, 0, 18202, 53, 0, 420, 191, 0, 302, 595, 0, 844, 85, 0, 6534, 16945, 0, 5, 61, 0, 378, 1743, 0, 461, 14, 0, 154, 4400, 0, 2138, 72, 0, 7, 6, 0, 343, 887, 0, 111, 6, 0, 11, 216, 0, 7, 13414, 0, 24, 31, 0, 313, 5, 0, 7, 34, 0, 44, 638, 0, 117, 37, 0, 2346, 26780, 0, 668, 8459, 0, 949, 8, 0, 57, 5, 0, 286, 739, 0, 150, 25, 0, 381, 29, 0, 315, 500, 0, 139, 10908, 0, 79, 628, 0, 19, 253, 0, 116, 8, 0, 1459, 183, 0, 358, 8, 0, 48, 508, 0, 53, 5, 0, 58, 3914, 0, 10997, 1581, 0, 5, 5, 0, 38, 621, 0, 832, 228, 0, 1046, 29, 0, 10, 2419, 0, 10, 78, 0, 6, 94, 0, 2637, 5, 0, 999, 1387, 0, 45, 13, 0, 126, 6, 0, 5, 321, 0, 19, 208, 0, 533, 28, 0, 43, 69]

private theorem primal_ok_12 :
    ∀ α : ℝ, (37 : ℝ) / 50 ≤ α → α ≤ (3 : ℝ) / 4 → ¬ HasKrasikovDualCert 5 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 5) (p₁ := 37) (q₁ := 50) (p₂ := 3) (q₂ := 4)
    (D₁ := 10000) (A₁ := 13500) (B₁ := 5988) (D₂ := 10000) (A₂ := 13555) (B₂ := 5947)
    (jList := jW_12) (vList := vW_12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_13 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
private def vW_13 : List ℕ := [0, 5, 5, 0, 5, 6, 0, 54, 5, 0, 6, 5, 0, 2236, 53, 0, 10313, 8, 0, 9, 5, 0, 12, 528, 0, 5, 1350, 0, 50, 5, 0, 9, 10262, 0, 7, 347, 0, 298, 7, 0, 78, 26, 0, 29, 199, 0, 323, 385, 0, 4927, 5, 0, 805, 243, 0, 1655, 120, 0, 5, 161, 0, 6, 8, 0, 6145, 14, 0, 5, 6, 0, 218, 64, 0, 1846, 310, 0, 6, 31, 0, 370, 78, 0, 17, 186, 0, 5104, 26, 0, 120, 69, 0, 86, 205, 0, 231, 26, 0, 1812, 4763, 0, 5, 31, 0, 105, 481, 0, 157, 8, 0, 46, 1256, 0, 597, 28, 0, 5, 5, 0, 98, 264, 0, 34, 5, 0, 7, 76, 0, 6, 3743, 0, 10, 12, 0, 92, 5, 0, 6, 12, 0, 23, 225, 0, 40, 14, 0, 644, 7574, 0, 228, 2356, 0, 268, 6, 0, 20, 5, 0, 87, 229, 0, 48, 14, 0, 136, 12, 0, 112, 141, 0, 40, 3044, 0, 35, 173, 0, 10, 74, 0, 43, 6, 0, 428, 53, 0, 124, 6, 0, 17, 139, 0, 18, 5, 0, 19, 1080, 0, 3069, 447, 0, 5, 5, 0, 20, 214, 0, 234, 65, 0, 288, 13, 0, 6, 703, 0, 7, 25, 0, 5, 29, 0, 749, 5, 0, 338, 390, 0, 18, 7, 0, 38, 5, 0, 5, 97, 0, 9, 60, 0, 159, 11, 0, 15, 22]

private theorem primal_ok_13 :
    ∀ α : ℝ, (3 : ℝ) / 4 ≤ α → α ≤ (19 : ℝ) / 25 → ¬ HasKrasikovDualCert 5 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 5) (p₁ := 3) (q₁ := 4) (p₂ := 19) (q₂ := 25)
    (D₁ := 10000) (A₁ := 13555) (B₁ := 5947) (D₂ := 10000) (A₂ := 13610) (B₂ := 5905)
    (jList := jW_13) (vList := vW_13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_14 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
private def vW_14 : List ℕ := [0, 5, 5, 0, 5, 5, 0, 134, 5, 0, 5, 6, 0, 12, 150, 0, 5, 18, 0, 15, 5, 0, 12, 1600, 0, 5, 32, 0, 119, 7, 0, 5, 5, 0, 13, 958, 0, 458, 11, 0, 335, 50, 0, 91, 1084, 0, 954, 2202, 0, 4680, 5, 0, 21, 669, 0, 2807, 81, 0, 6, 386, 0, 6, 5, 0, 5, 43, 0, 5, 10, 0, 588, 135, 0, 4680, 578, 0, 8, 114, 0, 897, 317, 0, 32, 491, 0, 21, 63, 0, 642, 175, 0, 398, 590, 0, 1302, 5, 0, 9203, 2809, 0, 5, 39, 0, 7, 14, 0, 411, 12, 0, 227, 3135, 0, 3118, 64, 0, 7, 6, 0, 230, 635, 0, 142, 6, 0, 5, 209, 0, 6, 5, 0, 27, 21, 0, 464, 5, 0, 8, 5, 0, 41, 587, 0, 82, 51, 0, 3415, 6589, 0, 396, 3617, 0, 650, 7, 0, 69, 5, 0, 197, 539, 0, 189, 17, 0, 347, 21, 0, 292, 670, 0, 6, 21, 0, 46, 8, 0, 17, 381, 0, 105, 8, 0, 1053, 237, 0, 351, 8, 0, 32, 771, 0, 5, 5, 0, 82, 5465, 0, 1672, 1097, 0, 5, 5, 0, 25, 571, 0, 1132, 6, 0, 11, 26, 0, 11, 1764, 0, 9, 51, 0, 6, 136, 0, 1853, 5, 0, 953, 1913, 0, 40, 15, 0, 83, 6, 0, 5, 225, 0, 22, 138, 0, 377, 33, 0, 53, 86]

private theorem primal_ok_14 :
    ∀ α : ℝ, (19 : ℝ) / 25 ≤ α → α ≤ (41 : ℝ) / 50 → ¬ HasKrasikovDualCert 5 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 5) (p₁ := 19) (q₁ := 25) (p₂ := 41) (q₂ := 50)
    (D₁ := 10000) (A₁ := 13610) (B₁ := 5905) (D₂ := 10000) (A₂ := 13945) (B₂ := 5665)
    (jList := jW_14) (vList := vW_14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_15 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
private def vW_15 : List ℕ := [0, 5, 5, 0, 5, 5, 0, 38, 5, 0, 5, 5, 0, 12, 41, 0, 5, 7, 0, 6, 5, 0, 12, 400, 0, 5, 24, 0, 37, 5, 0, 5, 5, 0, 6, 242, 0, 128, 6, 0, 71, 15, 0, 25, 224, 0, 236, 456, 0, 998, 5, 0, 16, 160, 0, 610, 31, 0, 5, 73, 0, 5, 5, 0, 5, 11, 0, 5, 6, 0, 148, 35, 0, 1019, 139, 0, 5, 25, 0, 199, 68, 0, 11, 123, 0, 14, 23, 0, 129, 43, 0, 77, 146, 0, 260, 5, 0, 2052, 601, 0, 5, 22, 0, 6, 11, 0, 101, 6, 0, 45, 660, 0, 675, 17, 0, 5, 5, 0, 43, 133, 0, 28, 5, 0, 5, 50, 0, 5, 5, 0, 9, 7, 0, 94, 5, 0, 5, 5, 0, 18, 146, 0, 22, 12, 0, 714, 1417, 0, 112, 769, 0, 124, 5, 0, 16, 5, 0, 43, 122, 0, 40, 11, 0, 90, 8, 0, 72, 132, 0, 5, 17, 0, 23, 7, 0, 7, 75, 0, 27, 5, 0, 217, 46, 0, 85, 5, 0, 9, 150, 0, 5, 5, 0, 18, 1188, 0, 352, 215, 0, 5, 5, 0, 15, 143, 0, 230, 6, 0, 8, 9, 0, 6, 366, 0, 6, 12, 0, 5, 28, 0, 376, 5, 0, 237, 401, 0, 12, 6, 0, 17, 5, 0, 5, 46, 0, 7, 27, 0, 77, 9, 0, 12, 18]

private theorem primal_ok_15 :
    ∀ α : ℝ, (41 : ℝ) / 50 ≤ α → α ≤ (9 : ℝ) / 10 → ¬ HasKrasikovDualCert 5 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 5) (p₁ := 41) (q₁ := 50) (p₂ := 9) (q₂ := 10)
    (D₁ := 10000) (A₁ := 13945) (B₁ := 5665) (D₂ := 10000) (A₂ := 14404) (B₂ := 5359)
    (jList := jW_15) (vList := vW_15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

private def jW_16 : List ℕ := [0, 2, 1, 0, 1, 1, 0, 1, 2, 0, 2, 1, 0, 0, 2, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 0, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
private def vW_16 : List ℕ := [0, 5, 5, 0, 5, 5, 0, 10, 5, 0, 5, 5, 0, 12, 8, 0, 5, 6, 0, 5, 5, 0, 29, 84, 0, 14, 23, 0, 7, 5, 0, 5, 5, 0, 5, 5, 0, 28, 5, 0, 41, 15, 0, 21, 139, 0, 54, 272, 0, 438, 170, 0, 15, 85, 0, 294, 6, 0, 14, 34, 0, 5, 5, 0, 5, 8, 0, 11, 5, 0, 13, 40, 0, 652, 27, 0, 5, 15, 0, 24, 39, 0, 10, 42, 0, 14, 21, 0, 84, 16, 0, 40, 40, 0, 148, 5, 0, 1124, 270, 0, 101, 21, 0, 6, 10, 0, 48, 5, 0, 50, 360, 0, 413, 8, 0, 5, 136, 0, 21, 12, 0, 15, 5, 0, 5, 15, 0, 5, 5, 0, 7, 6, 0, 139, 8, 0, 5, 5, 0, 5, 32, 0, 24, 14, 0, 396, 741, 0, 47, 432, 0, 60, 5, 0, 10, 16, 0, 56, 219, 0, 23, 10, 0, 33, 8, 0, 25, 71, 0, 5, 21, 0, 21, 6, 0, 5, 68, 0, 11, 5, 0, 17, 24, 0, 24, 5, 0, 6, 82, 0, 5, 5, 0, 22, 635, 0, 156, 107, 0, 25, 64, 0, 13, 45, 0, 128, 5, 0, 8, 6, 0, 5, 28, 0, 5, 7, 0, 5, 37, 0, 195, 43, 0, 66, 234, 0, 7, 5, 0, 10, 5, 0, 75, 7, 0, 6, 13, 0, 9, 7, 0, 8, 10]

private theorem primal_ok_16 :
    ∀ α : ℝ, (9 : ℝ) / 10 ≤ α → α ≤ (1 : ℝ) / 1 → ¬ HasKrasikovDualCert 5 α :=
  by
    simpa using (checkPrimalWitness_sound
    (k := 5) (p₁ := 9) (q₁ := 10) (p₂ := 1) (q₂ := 1)
    (D₁ := 10000) (A₁ := 14404) (B₁ := 5359) (D₂ := 2) (A₂ := 3) (B₂ := 1)
    (jList := jW_16) (vList := vW_16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))


/-- **Certified Level `k = 2` (`mod 9`) Primal Ceiling (`α < 44 / 100 = 0.44`):**
no Krasikov–Lagarias dual certificate at level `k = 2` exists for any real `α ∈ [44/100, 2]`
or any rational `p / q ≥ 44 / 100` (tight against `α*(2) ≈ 0.4366`). -/
theorem krasikov_lp_ceiling_k2 :
    (∀ α : ℝ, (44 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 2 α) ∧
    (∀ p q : ℕ, 0 < q → (44 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 2 ((p : ℝ) / (q : ℝ))) := by
  have hreal : ∀ α : ℝ, (44 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 2 α := by
    intro α hlo hhi
    by_cases h1 : α ≤ (12 : ℝ) / 25
    · exact primal_ok_0 α (by linarith) h1
    · by_cases h2 : α ≤ (3 : ℝ) / 5
      · exact primal_ok_1 α (by linarith) h2
      · by_cases h3 : α ≤ (4 : ℝ) / 5
        · exact primal_ok_2 α (by linarith) h3
        · by_cases h4 : α ≤ 1
          · exact primal_ok_3 α (by linarith) (by linarith)
          · exact krasikov_lp_all_k_primal_ceiling_one_to_two (by decide) (by linarith) hhi
  refine ⟨hreal, ?_⟩
  intro p q hq hge
  by_cases hle : (p : ℝ) / (q : ℝ) ≤ 2
  · exact hreal ((p : ℝ) / (q : ℝ)) hge hle
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hgt : q < p := by
      have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by
        have := (lt_div_iff₀ hqR).mp (not_le.mp hle); linarith
      have : 2 * q < p := by exact_mod_cast this
      omega
    exact no_dual_cert_of_rat_gt_one (by decide) hq hgt

/-- **Certified Level `k = 3` (`mod 27`) Primal Ceiling (`α < 62 / 100 = 0.62`):**
no Krasikov–Lagarias dual certificate at level `k = 3` exists for any real `α ∈ [62/100, 2]`
or any rational `p / q ≥ 62 / 100` (tight against `α*(3) ≈ 0.6113`). -/
theorem krasikov_lp_ceiling_k3 :
    (∀ α : ℝ, (62 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 3 α) ∧
    (∀ p q : ℕ, 0 < q → (62 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 3 ((p : ℝ) / (q : ℝ))) := by
  have hreal : ∀ α : ℝ, (62 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 3 α := by
    intro α hlo hhi
    by_cases h1 : α ≤ (33 : ℝ) / 50
    · exact primal_ok_4 α (by linarith) h1
    · by_cases h2 : α ≤ (4 : ℝ) / 5
      · exact primal_ok_5 α (by linarith) h2
      · by_cases h3 : α ≤ 1
        · exact primal_ok_6 α (by linarith) (by linarith)
        · exact krasikov_lp_all_k_primal_ceiling_one_to_two (by decide) (by linarith) hhi
  refine ⟨hreal, ?_⟩
  intro p q hq hge
  by_cases hle : (p : ℝ) / (q : ℝ) ≤ 2
  · exact hreal ((p : ℝ) / (q : ℝ)) hge hle
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hgt : q < p := by
      have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by
        have := (lt_div_iff₀ hqR).mp (not_le.mp hle); linarith
      have : 2 * q < p := by exact_mod_cast this
      omega
    exact no_dual_cert_of_rat_gt_one (by decide) hq hgt

/-- **Certified Level `k = 4` (`mod 81`) Primal Ceiling (`α < 69 / 100 = 0.69`):**
no Krasikov–Lagarias dual certificate at level `k = 4` exists for any real `α ∈ [69/100, 2]`
or any rational `p / q ≥ 69 / 100` (tight against `α*(4) ≈ 0.6891`). -/
theorem krasikov_lp_ceiling_k4 :
    (∀ α : ℝ, (69 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 4 α) ∧
    (∀ p q : ℕ, 0 < q → (69 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 4 ((p : ℝ) / (q : ℝ))) := by
  have hreal : ∀ α : ℝ, (69 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 4 α := by
    intro α hlo hhi
    by_cases h1 : α ≤ (173 : ℝ) / 250
    · exact primal_ok_7 α hlo h1
    · by_cases h2 : α ≤ (7 : ℝ) / 10
      · exact primal_ok_8 α (by linarith) h2
      · by_cases h3 : α ≤ (3 : ℝ) / 4
        · exact primal_ok_9 α (by linarith) h3
        · by_cases h4 : α ≤ (17 : ℝ) / 20
          · exact primal_ok_10 α (by linarith) h4
          · by_cases h5 : α ≤ 1
            · exact primal_ok_11 α (by linarith) (by linarith)
            · exact krasikov_lp_all_k_primal_ceiling_one_to_two (by decide) (by linarith) hhi
  refine ⟨hreal, ?_⟩
  intro p q hq hge
  by_cases hle : (p : ℝ) / (q : ℝ) ≤ 2
  · exact hreal ((p : ℝ) / (q : ℝ)) hge hle
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hgt : q < p := by
      have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by
        have := (lt_div_iff₀ hqR).mp (not_le.mp hle); linarith
      have : 2 * q < p := by exact_mod_cast this
      omega
    exact no_dual_cert_of_rat_gt_one (by decide) hq hgt

/-- **Certified Level `k = 5` (`mod 243`) Primal Ceiling (`α < 74 / 100 = 0.74`):**
no Krasikov–Lagarias dual certificate at level `k = 5` exists for any real `α ∈ [74/100, 2]`
or any rational `p / q ≥ 74 / 100` (tight against `α*(5) ≈ 0.7336`). -/
theorem krasikov_lp_ceiling_k5 :
    (∀ α : ℝ, (74 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 5 α) ∧
    (∀ p q : ℕ, 0 < q → (74 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 5 ((p : ℝ) / (q : ℝ))) := by
  have hreal : ∀ α : ℝ, (74 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 5 α := by
    intro α hlo hhi
    by_cases h1 : α ≤ (3 : ℝ) / 4
    · exact primal_ok_12 α (by linarith) h1
    · by_cases h2 : α ≤ (19 : ℝ) / 25
      · exact primal_ok_13 α (by linarith) h2
      · by_cases h3 : α ≤ (41 : ℝ) / 50
        · exact primal_ok_14 α (by linarith) h3
        · by_cases h4 : α ≤ (9 : ℝ) / 10
          · exact primal_ok_15 α (by linarith) h4
          · by_cases h5 : α ≤ 1
            · exact primal_ok_16 α (by linarith) (by linarith)
            · exact krasikov_lp_all_k_primal_ceiling_one_to_two (by decide) (by linarith) hhi
  refine ⟨hreal, ?_⟩
  intro p q hq hge
  by_cases hle : (p : ℝ) / (q : ℝ) ≤ 2
  · exact hreal ((p : ℝ) / (q : ℝ)) hge hle
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hgt : q < p := by
      have : (2 : ℝ) * (q : ℝ) < (p : ℝ) := by
        have := (lt_div_iff₀ hqR).mp (not_le.mp hle); linarith
      have : 2 * q < p := by exact_mod_cast this
      omega
    exact no_dual_cert_of_rat_gt_one (by decide) hq hgt

/-- **Master Certified Primal-Wall Package (`k = 2, 3, 4, 5` Tight Ceilings + Universal All-`k` Wall):**
packages all four kernel-verified level ceilings (`0.44`, `0.62`, `0.69`, `0.74`) together with
the universal `∀ k ≥ 2` impossibility of reaching exponent `1`. -/
theorem krasikov_lp_level_ceilings_certified :
    (∀ k ≥ 2, ∀ α : ℝ, 1 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert k α) ∧
    (∀ k ≥ 2, ∀ p q : ℕ, 0 < q → q ≤ p → ¬ HasKrasikovDualCert k ((p : ℝ) / (q : ℝ))) ∧
    (∀ α : ℝ, (44 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 2 α) ∧
    (∀ p q : ℕ, 0 < q → (44 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 2 ((p : ℝ) / (q : ℝ))) ∧
    (∀ α : ℝ, (62 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 3 α) ∧
    (∀ p q : ℕ, 0 < q → (62 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 3 ((p : ℝ) / (q : ℝ))) ∧
    (∀ α : ℝ, (69 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 4 α) ∧
    (∀ p q : ℕ, 0 < q → (69 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 4 ((p : ℝ) / (q : ℝ))) ∧
    (∀ α : ℝ, (74 : ℝ) / 100 ≤ α → α ≤ 2 → ¬ HasKrasikovDualCert 5 α) ∧
    (∀ p q : ℕ, 0 < q → (74 : ℝ) / 100 ≤ (p : ℝ) / (q : ℝ) →
      ¬ HasKrasikovDualCert 5 ((p : ℝ) / (q : ℝ))) :=
  ⟨fun _ hk _ h1 h2 => krasikov_lp_all_k_primal_ceiling_one_to_two hk h1 h2,
   fun _ hk _ _ hq hle => krasikov_lp_all_k_strictly_below_one hk hq hle,
   krasikov_lp_ceiling_k2.1, krasikov_lp_ceiling_k2.2,
   krasikov_lp_ceiling_k3.1, krasikov_lp_ceiling_k3.2,
   krasikov_lp_ceiling_k4.1, krasikov_lp_ceiling_k4.2,
   krasikov_lp_ceiling_k5.1, krasikov_lp_ceiling_k5.2⟩

end PrimalWeakDuality

end Collatz.Wave21.KrasikovBeyond84AndPrimalWall

/-! ## Axiom Audit of All Public Theorems -/

#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lagarias_cert12_verified
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lagarias_nonMult3_lower_85
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lagarias_reach_one_power_lower_bound_85
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lagarias_beyond_84_reach_one
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_dual_cert_weak_duality
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_dual_cert_weak_duality_interval
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_all_k_primal_ceiling_one_to_two
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_all_k_strictly_below_one
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_ceiling_k2
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_ceiling_k3
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_ceiling_k4
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_ceiling_k5
#print axioms Collatz.Wave21.KrasikovBeyond84AndPrimalWall.krasikov_lp_level_ceilings_certified
