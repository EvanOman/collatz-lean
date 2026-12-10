import Collatz.Wave17.DropFloorCore
import Collatz.Wave17.DropFloorShards.Shard0
import Collatz.Wave17.DropFloorShards.Shard1
import Collatz.Wave17.DropFloorShards.Shard2
import Collatz.Wave17.DropFloorShards.Shard3
import Collatz.Wave17.DropFloorShards.Shard4
import Collatz.Wave17.DropFloorShards.Shard5
import Collatz.Wave17.DropFloorShards.Shard6
import Collatz.Wave17.DropFloorShards.Shard7
import Collatz.Wave17.GlobalSixPertAndStripSwaps
import Collatz.Wave17.SeventyTwoExcluded

/-!
# Wave 17D — Universal Floor `6,174,023,680` (`> 6B`), Odd-Step Floor `190,537` Cascades, and Exact `m = 73` Pinning

This module delivers three unconditional pillars (zero external axioms, zero monolithic `import Mathlib`):

1. **Pillar 1 — Universal Raw & Minimal-Valley Floor `≥ 6,174,023,680` (`> 6B`), Sharp Universal `2/(7X-1)` Log-Gap Bound & Odd-Step Floor `K ≥ 190,537`:**
   - Bridges the 8 zero-import SIMD shards (`Shard0` .. `Shard7`, 294 depth-12 leaves, 5,008 4096-lane packets) to `Wave9A.ownGridHits`, certifying raw Collatz convergence for every `0 < z < 6,174,023,680` (`raw_floor_6174023680`), hence `universal_min_valley_ge_6B` and `universal_min_valley_ge_6174023680`.
   - Proves the universal `7y - 1` circuit inequality `universal_logGap_two_sevenths_bound`:
     `logGap (circuitSteps cs) (circuitOdds cs) < 2 * K / (7 * X - 1)` for every nontrivial Collatz cycle (`1.167×` sharper than Eliahou `K / (3 X)` and `3.50×` sharper than Hercher `K / X`).
   - Re-exports Wave 9A's unconditional `unconditional_min_odds_ge_190537` (`190,537 ≤ circuitOdds cs`).

2. **Pillar 2 — Immediate `2.40×` Cascade Across Wave 17C, Wave 15D & Wave 16B:**
   - Upgrades `master_two_regime_contradiction` to `K₀ = 190,537` (`24 * A + B < 190,537`).
   - Proves the self-damped Raney bound (`raney_self_damped_K_bound`), exploiting `- (17/41) * b_j.triv` at the tail of `G_{j-1}` to tighten `53/84 → 2173/4345` for every `j ≥ 1`, unconditionally closing **ALL `2^r` sign classes for EVERY `1 ≤ r ≤ 17`** (`262,142` sign classes — `4×` Wave 17C's `65,534`!) in `raney_all_sign_classes_no_cycle_le_17`.
   - Upgrades ALL arbitrary-position fixed-`q` caps (`q ≤ 1..9`: `r ≤ 3184, 1956, 1245, 760, 483, 307, 196, 122, 80`).
   - Upgrades flat-word exclusions (`flat_word_no_cycle_unconditional_le_190536`, proving `K ≥ 190,537` and the sharp circuit floor `m ≥ 111,457`; `flat_word_not_dvd_defectZ_le_190536`; `strip_one_swap_no_cycle_le_190536`).
   - Upgrades Christoffel exclusions (`unconditional_cycle_cutDen_gt_pow_190000`: `3^190000 < cutDen w ∧ 2^301000 < cutDen w`; `christoffel_bounded_det_no_cycle_190000`; `christoffel_all_circuit_pairs_le_72000_no_cycle`).

3. **Pillar 3 — Exact Classification & Pinning of `m = 73` Circuits:**
   - Using our new `6,000,000,000` valley floor (which unlocks `gateway73` past `4.563B`'s `1.884e-9 > 1.75e-9` barrier!), `exponent_pair_classification_5`, `compactRow5 + t68` for `K ≥ 6,586,818,670`, `t63` counts for `A = 3, 4`, and Wave 17B's `corridor_residual_5B_to_2_35` to kill `A = 2` directly, pins EVERY nontrivial `73`-circuit cycle to the SINGLE unique convergent `(K, S) = (397,573,379, 630,138,897)` (`seventy_three_exponents_pinned`), proves its exact valley profile (`seventy_three_valley_profile`: caps `≤ 2, 3, 4, 5, 6, 7, 11` below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`), proves it requires a valley `< 2^36` (`seventy_three_low_valley`), and states its `2^36` and stubborn-cut reductions (`seventy_three_of_valley_floor_36`, `seventy_three_of_stubborn_cut`).
-/

namespace Collatz.Wave17.OddFloor190537AndSeventyThree

open Collatz Collatz.Theory Collatz.Wave1.AdversarialBarriers
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave6.HighCircuitExclusions
open Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A Collatz.Wave9A
open Collatz.Wave12A Collatz.Wave13A Collatz.Wave14A
open Collatz.Wave15.MultiPerturbationExclusion Collatz.Wave15D
open Collatz.Wave16.ChristoffelCocycleAndFourPert Collatz.Wave16D
open Collatz.Wave17.GlobalSixPertAndStripSwaps
open Collatz.Wave17.SeventyTwoExcluded
open Collatz.Wave17.DropFloorCore Collatz.Wave17.DropFloorShards

/-! ## Section 1: Pillar 1 — Universal Floor `6,174,023,680` (`> 6B`), Sharp `2/(7X-1)` Bound & `K ≥ 190,537` -/

section Pillar1Floor

set_option quotPrecheck false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

local elab "g5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A.Descent ++ n.getId.eraseMacroScopes))
local elab "g6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "g7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "g9% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave9.SimonsDeWegerAndCoupling
      (`Collatz.Wave9A ++ n.getId.eraseMacroScopes))

private theorem shortStep_bridge (n : ℕ) :
    DropFloorCore.shortStep n = Collatz.Wave1.AdversarialBarriers.shortStep n := rfl

private theorem slope8_bridge (r : ℕ) : DropFloorCore.slope8 r = (g5% slope8) r := rfl
private theorem intercept8_bridge (r : ℕ) : DropFloorCore.intercept8 r = (g5% intercept8) r := rfl
private theorem jump8_bridge (n : ℕ) : DropFloorCore.jump8 n = (g5% jump8) n := rfl

private theorem reachesBelow_bridge (a t b : ℕ) :
    DropFloorCore.reachesBelow a t b = (g5% reachesBelow) a t b := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih =>
    change (decide (b < a) || DropFloorCore.reachesBelow a t (DropFloorCore.jump8 b)) =
      (decide (b < a) || (g5% reachesBelow) a t ((g5% jump8) b))
    rw [jump8_bridge, ih]

private theorem fastUnits_bridge (n : ℕ) : DropFloorCore.fastUnits n = (g6% fastUnits) n := rfl
private theorem fastIndices_bridge (n : ℕ) : DropFloorCore.fastIndices n = (g6% fastIndices) n := rfl

private theorem packetRound_bridge (u h y : ℕ) :
    DropFloorCore.packetRound u h y = (g7% packetRound) u h y := rfl

private theorem prune_bridge (a m b s : ℕ) :
    DropFloorCore.prune a m b s = (g7% prune) a m b s := by
  unfold DropFloorCore.prune
  change (decide ((b < a ∧ s ≤ m) ∨ (b % 3 = 2 ∧ s % 3 = 0 ∧ 2 * b ≤ 3 * a ∧ 2 * s ≤ 3 * m)) ||
      DropFloorCore.inverseRows.any (DropFloorCore.inverseApplies a m b s)) =
    (decide ((b < a ∧ s ≤ m) ∨ (b % 3 = 2 ∧ s % 3 = 0 ∧ 2 * b ≤ 3 * a ∧ 2 * s ≤ 3 * m)) ||
      (g7% inverseRows).any ((g7% inverseApplies) a m b s))
  rfl

private theorem ownFinish_bridge (e a m mask y : ℕ) :
    DropFloorCore.ownFinish e a m mask y = (g9% ownFinish) e a m mask y := by
  induction e generalizing a mask y with
  | zero =>
    change (mask == 0 || DropFloorCore.reachesBelow a 110 (y % 2 ^ 54)) =
      (mask == 0 || (g5% reachesBelow) a 110 (y % 2 ^ 54))
    rw [reachesBelow_bridge]
  | succ e ih =>
    change (mask == 0 ||
        (DropFloorCore.ownFinish e a m (mask % (1 <<< (54 * 2 ^ e))) (y % (1 <<< (54 * 2 ^ e))) &&
         DropFloorCore.ownFinish e (a + m * 2 ^ e) m (mask >>> (54 * 2 ^ e)) (y >>> (54 * 2 ^ e)))) =
      (mask == 0 ||
        ((g9% ownFinish) e a m (mask % (1 <<< (54 * 2 ^ e))) (y % (1 <<< (54 * 2 ^ e))) &&
         (g9% ownFinish) e (a + m * 2 ^ e) m (mask >>> (54 * 2 ^ e)) (y >>> (54 * 2 ^ e))))
    rw [ih, ih]

private theorem ownRounds_bridge (e a m u half safe bias k mask y : ℕ) :
    DropFloorCore.ownRounds e a m u half safe bias k mask y =
      (g9% ownRounds) e a m u half safe bias k mask y := by
  induction k generalizing mask y with
  | zero => exact ownFinish_bridge e a m mask y
  | succ k ih =>
    change (if mask == 0 then true else if y &&& safe == y then
        DropFloorCore.ownRounds e a m u half safe bias k (mask &&& (y + bias)) (DropFloorCore.packetRound u half y)
      else DropFloorCore.ownFinish e a m mask y) =
      (if mask == 0 then true else if y &&& safe == y then
        (g9% ownRounds) e a m u half safe bias k (mask &&& (y + bias)) ((g7% packetRound) u half y)
      else (g9% ownFinish) e a m mask y)
    rw [packetRound_bridge, ownFinish_bridge, ih]

private theorem ownScanFast_bridge (e cut fuel h a m b s : ℕ) :
    DropFloorCore.ownScanFast e (2 ^ e) (DropFloorCore.fastUnits (2 ^ e))
      (DropFloorCore.fastIndices (2 ^ e))
      ((2 ^ 53 - 1) * DropFloorCore.fastUnits (2 ^ e))
      ((2 ^ 52 - 1) * DropFloorCore.fastUnits (2 ^ e))
      (2 ^ 53 * DropFloorCore.fastUnits (2 ^ e)) fuel h a m b s =
    (g9% ownScan) e cut fuel h a m b s := by
  induction h generalizing a m b s with
  | zero =>
    change (DropFloorCore.prune a m b s ||
        (decide (b + s * 2 ^ e < 2 ^ 54 ∧ a + m * 2 ^ e ≤ 2 ^ 53) &&
          DropFloorCore.ownRounds e a m (DropFloorCore.fastUnits (2 ^ e))
            ((2 ^ 53 - 1) * DropFloorCore.fastUnits (2 ^ e))
            ((2 ^ 52 - 1) * DropFloorCore.fastUnits (2 ^ e))
            (2 ^ 53 * DropFloorCore.fastUnits (2 ^ e) - (a * DropFloorCore.fastUnits (2 ^ e) + m * DropFloorCore.fastIndices (2 ^ e)))
            fuel (2 ^ 53 * DropFloorCore.fastUnits (2 ^ e))
            (b * DropFloorCore.fastUnits (2 ^ e) + s * DropFloorCore.fastIndices (2 ^ e)))) =
      ((g7% prune) a m b s ||
        (decide (b + s * 2 ^ e < 2 ^ 54 ∧ a + m * 2 ^ e ≤ 2 ^ 53) &&
          (g9% ownRounds) e a m ((g6% fastUnits) (2 ^ e))
            ((2 ^ 53 - 1) * (g6% fastUnits) (2 ^ e))
            ((2 ^ 52 - 1) * (g6% fastUnits) (2 ^ e))
            (2 ^ 53 * (g6% fastUnits) (2 ^ e) - (a * (g6% fastUnits) (2 ^ e) + m * (g6% fastIndices) (2 ^ e)))
            fuel (2 ^ 53 * (g6% fastUnits) (2 ^ e))
            (b * (g6% fastUnits) (2 ^ e) + s * (g6% fastIndices) (2 ^ e))))
    rw [prune_bridge, fastUnits_bridge, fastIndices_bridge, ownRounds_bridge]
  | succ h ih =>
    change (DropFloorCore.prune a m b s ||
        (DropFloorCore.ownScanFast e (2 ^ e) (DropFloorCore.fastUnits (2 ^ e))
          (DropFloorCore.fastIndices (2 ^ e))
          ((2 ^ 53 - 1) * DropFloorCore.fastUnits (2 ^ e))
          ((2 ^ 52 - 1) * DropFloorCore.fastUnits (2 ^ e))
          (2 ^ 53 * DropFloorCore.fastUnits (2 ^ e)) fuel h
          a (2 * m) (DropFloorCore.shortStep b) (if b % 2 = 0 then s else 3 * s) &&
         DropFloorCore.ownScanFast e (2 ^ e) (DropFloorCore.fastUnits (2 ^ e))
          (DropFloorCore.fastIndices (2 ^ e))
          ((2 ^ 53 - 1) * DropFloorCore.fastUnits (2 ^ e))
          ((2 ^ 52 - 1) * DropFloorCore.fastUnits (2 ^ e))
          (2 ^ 53 * DropFloorCore.fastUnits (2 ^ e)) fuel h
          (a + m) (2 * m) (DropFloorCore.shortStep (b + s)) (if (b + s) % 2 = 0 then s else 3 * s))) =
      ((g7% prune) a m b s ||
        ((g9% ownScan) e cut fuel h a (2 * m) (Collatz.Wave1.AdversarialBarriers.shortStep b) (if b % 2 = 0 then s else 3 * s) &&
         (g9% ownScan) e cut fuel h (a + m) (2 * m) (Collatz.Wave1.AdversarialBarriers.shortStep (b + s)) (if (b + s) % 2 = 0 then s else 3 * s)))
    rw [prune_bridge, shortStep_bridge, shortStep_bridge, ih, ih]

private theorem runScan_bridge (e cut fuel h a m b s : ℕ) :
    DropFloorCore.runScan e fuel h a m b s = (g9% ownScan) e cut fuel h a m b s :=
  ownScanFast_bridge e cut fuel h a m b s

private theorem runScan_prune {e fuel h a m b s : ℕ} (hp : DropFloorCore.prune a m b s = true) :
    DropFloorCore.runScan e fuel (h + 1) a m b s = true := by
  simp only [DropFloorCore.runScan, DropFloorCore.ownScanFast, hp, Bool.true_or]

private theorem runScan_join {e fuel h a m b s : ℕ}
    (l : DropFloorCore.runScan e fuel h a (2 * m) (DropFloorCore.shortStep b)
      (if b % 2 = 0 then s else 3 * s) = true)
    (r : DropFloorCore.runScan e fuel h (a + m) (2 * m) (DropFloorCore.shortStep (b + s))
      (if (b + s) % 2 = 0 then s else 3 * s) = true) :
    DropFloorCore.runScan e fuel (h + 1) a m b s = true := by
  simp only [DropFloorCore.runScan, DropFloorCore.ownScanFast, Bool.or_eq_true, Bool.and_eq_true] at l r ⊢
  exact Or.inr ⟨l, r⟩

local macro "prune%" : term => `(runScan_prune (by decide +kernel))

private theorem dropTable : ∀ r : Fin 3,
    DropFloorCore.runScan 12 80 17 (4563410944 + r.val) 3 (4563410944 + r.val) 3 = true := by
  intro r
  fin_cases r
  · exact (runScan_join prune% (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf1 dropLeaf2) (runScan_join dropLeaf3 dropLeaf4)) prune%) (runScan_join (runScan_join (runScan_join prune% dropLeaf5) (runScan_join dropLeaf6 dropLeaf7)) (runScan_join prune% (runScan_join dropLeaf8 dropLeaf9)))) (runScan_join prune% (runScan_join (runScan_join (runScan_join dropLeaf10 dropLeaf11) prune%) (runScan_join (runScan_join dropLeaf12 dropLeaf13) (runScan_join dropLeaf14 dropLeaf15))))) (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf16 dropLeaf17) prune%) (runScan_join (runScan_join dropLeaf18 dropLeaf19) (runScan_join dropLeaf20 dropLeaf21))) (runScan_join prune% (runScan_join (runScan_join prune% dropLeaf22) (runScan_join dropLeaf23 dropLeaf24)))))) (runScan_join (runScan_join prune% (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf25 dropLeaf26) (runScan_join prune% dropLeaf27))) (runScan_join (runScan_join (runScan_join prune% dropLeaf28) (runScan_join dropLeaf29 dropLeaf30)) (runScan_join (runScan_join dropLeaf31 dropLeaf32) prune%)))) prune%)) prune%)) (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf33 dropLeaf34) (runScan_join dropLeaf35 dropLeaf36)) (runScan_join prune% (runScan_join dropLeaf37 dropLeaf38))) prune%) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf39 dropLeaf40) (runScan_join dropLeaf41 dropLeaf42)) (runScan_join (runScan_join prune% dropLeaf43) (runScan_join dropLeaf44 dropLeaf45))) (runScan_join (runScan_join (runScan_join dropLeaf46 dropLeaf47) (runScan_join dropLeaf48 dropLeaf49)) (runScan_join (runScan_join dropLeaf50 dropLeaf51) (runScan_join dropLeaf52 dropLeaf53))))) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf54 prune%) (runScan_join dropLeaf55 dropLeaf56)) prune%) (runScan_join (runScan_join prune% (runScan_join dropLeaf57 dropLeaf58)) (runScan_join (runScan_join dropLeaf59 dropLeaf60) (runScan_join dropLeaf61 dropLeaf62)))) prune%))) (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf63 dropLeaf64) (runScan_join dropLeaf65 dropLeaf66)) (runScan_join (runScan_join dropLeaf67 dropLeaf68) (runScan_join dropLeaf69 dropLeaf70))) (runScan_join (runScan_join (runScan_join dropLeaf71 dropLeaf72) (runScan_join dropLeaf73 prune%)) (runScan_join (runScan_join dropLeaf74 dropLeaf75) (runScan_join dropLeaf76 dropLeaf77))))) (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf78 dropLeaf79) (runScan_join dropLeaf80 dropLeaf81))) (runScan_join (runScan_join (runScan_join prune% dropLeaf82) (runScan_join dropLeaf83 dropLeaf84)) (runScan_join (runScan_join dropLeaf85 dropLeaf86) prune%))) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf87 dropLeaf88) (runScan_join dropLeaf89 dropLeaf90)) (runScan_join (runScan_join dropLeaf91 dropLeaf92) (runScan_join dropLeaf93 dropLeaf94))) prune%))) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf95 dropLeaf96) (runScan_join dropLeaf97 dropLeaf98)) (runScan_join (runScan_join dropLeaf99 dropLeaf100) (runScan_join dropLeaf101 dropLeaf102))) (runScan_join (runScan_join (runScan_join dropLeaf103 prune%) (runScan_join dropLeaf104 dropLeaf105)) (runScan_join (runScan_join dropLeaf106 dropLeaf107) (runScan_join dropLeaf108 dropLeaf109)))) (runScan_join (runScan_join (runScan_join prune% (runScan_join dropLeaf110 dropLeaf111)) (runScan_join (runScan_join dropLeaf112 dropLeaf113) (runScan_join dropLeaf114 dropLeaf115))) prune%)) prune%))) (runScan_join (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf116 dropLeaf117) (runScan_join prune% dropLeaf118))) (runScan_join (runScan_join (runScan_join dropLeaf119 dropLeaf120) (runScan_join dropLeaf121 dropLeaf122)) (runScan_join (runScan_join dropLeaf123 dropLeaf124) prune%)))) (runScan_join (runScan_join (runScan_join (runScan_join prune% (runScan_join dropLeaf125 dropLeaf126)) (runScan_join (runScan_join dropLeaf127 dropLeaf128) (runScan_join dropLeaf129 dropLeaf130))) prune%) (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf131 dropLeaf132) (runScan_join dropLeaf133 dropLeaf134))) (runScan_join (runScan_join (runScan_join dropLeaf135 dropLeaf136) prune%) (runScan_join (runScan_join prune% dropLeaf137) (runScan_join dropLeaf138 dropLeaf139)))))) (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf140 dropLeaf141) (runScan_join prune% dropLeaf142)) (runScan_join prune% (runScan_join dropLeaf143 dropLeaf144))) (runScan_join (runScan_join (runScan_join dropLeaf145 prune%) (runScan_join dropLeaf146 dropLeaf147)) prune%)) prune%))) prune%))) prune%))
  · exact prune%
  · exact (runScan_join prune% (runScan_join prune% (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf148 dropLeaf149) (runScan_join dropLeaf150 prune%)) (runScan_join prune% (runScan_join dropLeaf151 dropLeaf152))) (runScan_join (runScan_join (runScan_join prune% dropLeaf153) (runScan_join dropLeaf154 dropLeaf155)) prune%)) prune%)) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join prune% (runScan_join dropLeaf156 dropLeaf157)) (runScan_join (runScan_join dropLeaf158 dropLeaf159) (runScan_join dropLeaf160 dropLeaf161))) prune%) (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf162 dropLeaf163) (runScan_join dropLeaf164 dropLeaf165))) (runScan_join (runScan_join (runScan_join dropLeaf166 dropLeaf167) prune%) (runScan_join (runScan_join dropLeaf168 prune%) (runScan_join dropLeaf169 dropLeaf170))))) (runScan_join (runScan_join (runScan_join prune% (runScan_join (runScan_join dropLeaf171 dropLeaf172) (runScan_join dropLeaf173 prune%))) (runScan_join (runScan_join (runScan_join dropLeaf174 dropLeaf175) (runScan_join dropLeaf176 dropLeaf177)) (runScan_join (runScan_join dropLeaf178 dropLeaf179) prune%))) prune%)))) prune%) (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf180 dropLeaf181) (runScan_join prune% dropLeaf182)) prune%) (runScan_join (runScan_join (runScan_join dropLeaf183 dropLeaf184) prune%) (runScan_join (runScan_join dropLeaf185 dropLeaf186) (runScan_join dropLeaf187 prune%)))) prune%) prune%) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf188 dropLeaf189) (runScan_join dropLeaf190 dropLeaf191)) (runScan_join prune% (runScan_join dropLeaf192 dropLeaf193))) (runScan_join (runScan_join (runScan_join prune% dropLeaf194) (runScan_join dropLeaf195 dropLeaf196)) prune%)) prune%) (runScan_join (runScan_join (runScan_join (runScan_join prune% (runScan_join dropLeaf197 dropLeaf198)) (runScan_join (runScan_join dropLeaf199 dropLeaf200) (runScan_join dropLeaf201 prune%))) (runScan_join (runScan_join (runScan_join dropLeaf202 dropLeaf203) (runScan_join dropLeaf204 dropLeaf205)) prune%)) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf206 dropLeaf207) (runScan_join dropLeaf208 dropLeaf209)) (runScan_join prune% (runScan_join dropLeaf210 dropLeaf211))) prune%))))) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf212 dropLeaf213) prune%) (runScan_join (runScan_join dropLeaf214 dropLeaf215) (runScan_join dropLeaf216 dropLeaf217))) (runScan_join prune% (runScan_join (runScan_join prune% dropLeaf218) (runScan_join dropLeaf219 dropLeaf220)))) prune%) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf221 dropLeaf222) (runScan_join dropLeaf223 dropLeaf224)) (runScan_join (runScan_join dropLeaf225 dropLeaf226) (runScan_join dropLeaf227 dropLeaf228))) (runScan_join (runScan_join (runScan_join dropLeaf229 dropLeaf230) (runScan_join dropLeaf231 prune%)) (runScan_join (runScan_join dropLeaf232 dropLeaf233) (runScan_join dropLeaf234 dropLeaf235)))) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf236 dropLeaf237) prune%) (runScan_join (runScan_join dropLeaf238 dropLeaf239) (runScan_join dropLeaf240 dropLeaf241))) prune%))) prune%) (runScan_join (runScan_join prune% (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join dropLeaf242 dropLeaf243) (runScan_join dropLeaf244 dropLeaf245)) (runScan_join prune% (runScan_join dropLeaf246 dropLeaf247)))) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf248 dropLeaf249) (runScan_join dropLeaf250 dropLeaf251)) (runScan_join (runScan_join dropLeaf252 dropLeaf253) (runScan_join dropLeaf254 dropLeaf255))) (runScan_join (runScan_join (runScan_join dropLeaf256 dropLeaf257) (runScan_join dropLeaf258 dropLeaf259)) (runScan_join (runScan_join prune% dropLeaf260) (runScan_join dropLeaf261 dropLeaf262)))))) (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf263 prune%) (runScan_join dropLeaf264 dropLeaf265)) (runScan_join (runScan_join dropLeaf266 dropLeaf267) (runScan_join dropLeaf268 dropLeaf269))) (runScan_join (runScan_join (runScan_join dropLeaf270 dropLeaf271) (runScan_join dropLeaf272 dropLeaf273)) (runScan_join (runScan_join dropLeaf274 dropLeaf275) (runScan_join dropLeaf276 dropLeaf277)))) prune%) (runScan_join (runScan_join prune% (runScan_join (runScan_join (runScan_join dropLeaf278 dropLeaf279) (runScan_join dropLeaf280 dropLeaf281)) (runScan_join (runScan_join dropLeaf282 dropLeaf283) (runScan_join dropLeaf284 dropLeaf285)))) (runScan_join (runScan_join (runScan_join (runScan_join dropLeaf286 dropLeaf287) (runScan_join dropLeaf288 dropLeaf289)) prune%) (runScan_join (runScan_join prune% (runScan_join dropLeaf290 dropLeaf291)) (runScan_join (runScan_join dropLeaf292 prune%) (runScan_join dropLeaf293 dropLeaf294))))))))))))

/-- **Pillar 1 — Certified Raw Collatz Convergence up to `6,174,023,680` (`> 6B`, 100% Unconditional):**
Extends Wave 9A's `raw_floor_4563410944` by `3 · 2^29 = 1,610,612,736` via 8 zero-import SIMD shards
(294 depth-12 leaves, 5,008 4096-lane packets). -/
theorem raw_floor_6174023680 {z : ℕ} (hz : 0 < z) (cap : z < 6174023680) :
    ∃ t, Collatz.iter t z = 1 :=
  (g9% ownGridHits) (base := 4563410944) (e := 12) (cut := 1073741824) (fuel := 80) (depth := 17)
    hz (by decide) raw_floor_4563410944 cap
    (fun r => (runScan_bridge 12 1073741824 80 17 _ 3 _ 3) ▸ dropTable r)

/-- **Pillar 1 Flagship — Universal Unconditional Minimum-Valley Floor `≥ 6,174,023,680`:**
Every valley of every nontrivial positive Collatz cycle (arbitrary circuit count `m ≥ 1`)
is at least `6,174,023,680`. -/
theorem universal_min_valley_ge_6174023680 {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 6174023680 ≤ v :=
  (g5% floor_of_hits) p ne nx raw_floor_6174023680

/-- **Pillar 1 Flagship — Universal Unconditional Minimum-Valley Floor `≥ 6,000,000,000`:**
Every valley of every nontrivial positive Collatz cycle (arbitrary circuit count `m ≥ 1`)
is at least `6,000,000,000`. -/
theorem universal_min_valley_ge_6B {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v :=
  fun v hv => (by decide : 6000000000 ≤ 6174023680).trans
    (universal_min_valley_ge_6174023680 p ne nx v hv)

private theorem two_sevenths_circuit_aux : ∀ k : ℕ, 1 ≤ k →
    8 * (3 : ℤ) ^ k - 9 * (2 : ℤ) ^ k ≤ 2 * (k : ℤ) * (3 : ℤ) ^ k := by
  intro k hk
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · norm_num
  · norm_num
  · norm_num
  · have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    have hk4z : (8 : ℤ) ≤ 2 * (k : ℤ) := by omega
    have hmul : 8 * (3 : ℤ) ^ k ≤ (2 * (k : ℤ)) * (3 : ℤ) ^ k :=
      mul_le_mul_of_nonneg_right hk4z h3
    linarith

private theorem circuit_fits_two_sevenths_step {X x y : ℕ} {c : Circuit}
    (hX : 1 ≤ X) (hf : c.Fits x y) (hx : X ≤ x) :
    ((c.rise + c.fall : ℕ) : ℝ) * Real.log 2 - (c.rise : ℝ) * Real.log 3 +
      Real.log (7 * (y : ℝ) - 1) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (c.rise : ℝ)) / (7 * (X : ℝ) - 1) := by
  obtain ⟨a, hk, hl, hxeq, hyeq, hodd⟩ := hf
  have hy1 : 1 ≤ y := by omega
  have hx1 : 1 ≤ x := hX.trans hx
  have h7x : (0 : ℝ) < 7 * (x : ℝ) - 1 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    linarith
  have h7y : (0 : ℝ) < 7 * (y : ℝ) - 1 := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    linarith
  have h7X : (0 : ℝ) < 7 * (X : ℝ) - 1 := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have h7le : 7 * (X : ℝ) - 1 ≤ 7 * (x : ℝ) - 1 := by
    have : (X : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  -- Exact circuit identity: 2^(k+l) * y = 3^k * x + 3^k - 2^k
  have hidN : 2 ^ (c.rise + c.fall) * y + 2 ^ c.rise = 3 ^ c.rise * x + 3 ^ c.rise := by
    calc 2 ^ (c.rise + c.fall) * y + 2 ^ c.rise
        = 2 ^ c.rise * (2 ^ c.fall * y + 1) := by rw [pow_add]; ring
      _ = 2 ^ c.rise * (3 ^ c.rise * a) := by rw [hyeq]
      _ = 3 ^ c.rise * (2 ^ c.rise * a) := by ring
      _ = 3 ^ c.rise * (x + 1) := by rw [← hxeq]
      _ = 3 ^ c.rise * x + 3 ^ c.rise := by ring
  have hidZ : (2 : ℤ) ^ (c.rise + c.fall) * (7 * (y : ℤ) - 1) =
      (3 : ℤ) ^ c.rise * (7 * (x : ℤ) - 1) +
        (8 * (3 : ℤ) ^ c.rise - (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise) := by
    have hZ : (2 : ℤ) ^ (c.rise + c.fall) * (y : ℤ) + (2 : ℤ) ^ c.rise =
        (3 : ℤ) ^ c.rise * (x : ℤ) + (3 : ℤ) ^ c.rise := by exact_mod_cast hidN
    have hpow : (2 : ℤ) ^ (c.rise + c.fall) = (2 : ℤ) ^ c.rise * (2 : ℤ) ^ c.fall := pow_add 2 _ _
    linarith
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ c.fall := by
    have : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
    exact_mod_cast this
  have hdefZ : 8 * (3 : ℤ) ^ c.rise - (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise ≤
      2 * (c.rise : ℤ) * (3 : ℤ) ^ c.rise := by
    have hsub : (9 : ℤ) * (2 : ℤ) ^ c.rise ≤ (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [two_sevenths_circuit_aux c.rise hk]
  have hmulZ : (2 : ℤ) ^ (c.rise + c.fall) * (7 * (y : ℤ) - 1) ≤
      (3 : ℤ) ^ c.rise * (7 * (x : ℤ) - 1 + 2 * (c.rise : ℤ)) := by
    linarith
  have hmulR : (2 : ℝ) ^ (c.rise + c.fall) * (7 * (y : ℝ) - 1) ≤
      (3 : ℝ) ^ c.rise * (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) := by
    exact_mod_cast hmulZ
  have hlog := Real.log_le_log (by positivity) hmulR
  rw [Real.log_mul (by positivity) h7y.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  have hratio : Real.log (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := by
    rw [← Real.log_div (by positivity) h7x.ne']
    have hdiv : (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) =
        1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := by field_simp
    rw [hdiv]
    have hkpos : (0 : ℝ) < 2 * (c.rise : ℝ) := by
      have : (1 : ℝ) ≤ c.rise := by exact_mod_cast hk
      linarith
    have hpos : (0 : ℝ) < (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := div_pos hkpos h7x
    have hlt := Real.log_lt_sub_one_of_pos
      (by linarith : (0 : ℝ) < 1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1))
      (by linarith : 1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) ≠ 1)
    linarith
  have hmono : (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) ≤ (2 * (c.rise : ℝ)) / (7 * (X : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by positivity) h7X h7le
  push_cast at hlog ⊢
  linarith

private theorem circuitPath_two_sevenths_aux {X x y : ℕ} {cs : List Circuit}
    (hX : 1 ≤ X) (p : CircuitPath x cs y) (ne : cs ≠ [])
    (hfloor : ∀ v ∈ circuitValleys x cs, X ≤ v) :
    (circuitSteps cs : ℝ) * Real.log 2 - (circuitOdds cs : ℝ) * Real.log 3 +
      Real.log (7 * (y : ℝ) - 1) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (circuitOdds cs : ℝ)) / (7 * (X : ℝ) - 1) := by
  induction p with
  | nil => exact absurd rfl ne
  | @cons x y z c rest hf p' ih =>
    have hv : circuitValleys x (c :: rest) = x :: circuitValleys y rest := by
      simp [circuitValleys, hf.next_eq]
    rw [hv] at hfloor
    have hstep := circuit_fits_two_sevenths_step hX hf (hfloor x (by simp))
    cases rest with
    | nil =>
      cases p'
      simp only [circuitSteps, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact hstep
    | cons c2 rest2 =>
      have htail := ih (by simp) (fun v hv' => hfloor v (by simp [hv']))
      push_cast at hstep
      simp only [circuitSteps, circuitOdds, List.map_cons, List.sum_cons, Nat.cast_add] at htail ⊢
      have hdiv : 2 * ((c.rise : ℝ) + ((c2.rise : ℝ) + ((rest2.map Circuit.rise).sum : ℝ))) /
          (7 * (X : ℝ) - 1) =
          2 * (c.rise : ℝ) / (7 * (X : ℝ) - 1) +
          2 * ((c2.rise : ℝ) + ((rest2.map Circuit.rise).sum : ℝ)) / (7 * (X : ℝ) - 1) := by ring
      linarith

/-- **Pillar 1 — Sharp Universal `2 / (7 X - 1)` Log-Gap Bound (ALL Collatz Cycles):**
For EVERY nontrivial positive Collatz cycle `CircuitPath x cs x` with all valleys `≥ X ≥ 1`:
`logGap (circuitSteps cs) (circuitOdds cs) < 2 * circuitOdds cs / (7 * X - 1)`.
Improves Eliahou's `K / (3 X)` by `7/6 ≈ 1.167×` and Hercher's `K / X` by `3.50×`, using
the elementary `7 y - 1` shift (`8 · 3^k - (7 + 2^l) · 2^k ≤ 2 k · 3^k` for all `k, l ≥ 1`). -/
theorem universal_logGap_two_sevenths_bound {X x : ℕ} {cs : List Circuit}
    (hX : 1 ≤ X) (p : CircuitPath x cs x) (ne : cs ≠ [])
    (hfloor : ∀ v ∈ circuitValleys x cs, X ≤ v) :
    logGap (circuitSteps cs) (circuitOdds cs) <
      (2 * (circuitOdds cs : ℝ)) / (7 * (X : ℝ) - 1) := by
  have h := circuitPath_two_sevenths_aux hX p ne hfloor
  unfold logGap
  linarith

/-- **Pillar 1 Flagship — Unconditional Odd-Step Floor `K ≥ 190,537` (ALL Collatz Cycles):**
Every nontrivial positive Collatz cycle (arbitrary `m ≥ 1`, zero external axioms) has at least
`190,537` odd steps — upgrading Wave 8A/15D's `79,335` by `2.40×` via `Wave9A.odd_floor_all_lengths_190537`. -/
theorem unconditional_min_odds_ge_190537 {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) :
    190537 ≤ circuitOdds cs :=
  Collatz.Wave9A.odd_floor_all_lengths_190537 p ne nx

end Pillar1Floor

/-! ## Section 2: Pillar 2a — Raney Multi-Perturbation Cascade (`1 ≤ r ≤ 17` & `q ≤ 1..9`) -/

section Pillar2Raney

set_option quotPrecheck false

local elab "p15c% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave15.MultiPerturbationExclusion
      (`Collatz.Wave15.MultiPerturbationExclusion ++ n.getId.eraseMacroScopes))
local elab "p17c% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave17.GlobalSixPertAndStripSwaps
      (`Collatz.Wave17.GlobalSixPertAndStripSwaps ++ n.getId.eraseMacroScopes))

local notation "defectZ₁₅" => Collatz.Wave15.MultiPerturbationExclusion.defectZ
local notation "wordLogRatio₁₇" => (p17c% wordLogRatio)

private theorem lg_83_mul_190537_lt_24 : lg (83 * 190537) < 24 := by
  have h : (83 * 190537 : ℝ) < (2 : ℝ) ^ 24 := by norm_num
  have hlg := lg_lt_lg (by norm_num) h
  rwa [lg_pow, lg_two, mul_one] at hlg

/-- **Upgraded Master Two-Regime Contradiction (`K₀ = 190,537`):**
Because `83 * 190,537 = 15,814,571 < 2^24 = 16,777,216`, the slope constant stays `24`
while the ceiling jumps `2.40×` from `79,335` to `190,537`! -/
theorem master_two_regime_contradiction_190537 {x : ℕ} {w : List Circuit} {A B : ℝ}
    (p : CircuitPath x w x) (ne : w ≠ []) (hx : x ≠ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : (circuitOdds w : ℝ) ≤ A * lg (cycleU w) + B)
    (hcheck1 : 24 * A + B < 190537) : False := by
  have hU1 := cycleU_gt_one p ne
  by_cases h105 : circuitOdds w ≤ 10 ^ 105
  · have hK := unconditional_min_odds_ge_190537 p ne hx
    have hKr : (190537 : ℝ) ≤ circuitOdds w := by exact_mod_cast hK
    have hU83 := cycleU_le_83_mul p ne hx h105
    have hlgU : lg (cycleU w) ≤ lg 83 + lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU83
      rw [lg_mul (by norm_num) (by positivity)] at h1
      exact h1
    have hlgK := (p15c% lg_linearize) (x₀ := 190537) (by norm_num) hKr
    have hlg83K : lg 83 + lg 190537 < 24 := by
      rw [← lg_mul (by norm_num) (by norm_num)]
      exact lg_83_mul_190537_lt_24
    have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - 190537 := by linarith only [hKr]
    have hstep1 : lg (cycleU w) ≤ 24 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 190537) / 190537) := by
      have heq : (circuitOdds w : ℝ) / 190537 - 1 = ((circuitOdds w : ℝ) - 190537) / 190537 := by ring
      rw [heq] at hlgK
      linarith only [hlgU, hlgK, hlg83K]
    have hA_bound : 3 * A ≤ 2 * 190537 := by linarith only [hcheck1, hA, hB]
    have hlin2 : (circuitOdds w : ℝ) ≤
        24 * A + B + (3 * A / (2 * 190537)) * ((circuitOdds w : ℝ) - 190537) := by
      have hmul : A * lg (cycleU w) ≤ A * (24 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 190537) / 190537)) :=
        mul_le_mul_of_nonneg_left hstep1 hA
      linarith only [hlin, hmul]
    have hslope : (3 * A / (2 * 190537)) * ((circuitOdds w : ℝ) - 190537) ≤ (circuitOdds w : ℝ) - 190537 := by
      have hle1 : 3 * A / (2 * 190537) ≤ 1 := (div_le_one (by norm_num)).mpr hA_bound
      exact mul_le_of_le_one_left hdiff hle1
    linarith only [hlin2, hslope, hcheck1]
  · have hKbig : 10 ^ 105 < circuitOdds w := Nat.lt_of_not_ge h105
    have hU9 := cycleU_le_two_pow9 p ne hx
    have hlgU : lg (cycleU w) ≤ 1 + 9 * lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU9
      rw [lg_mul (by norm_num) (by positivity), lg_two, lg_pow] at h1
      exact h1
    have hbig_aux : ∀ T : ℝ, 0 < T → (10 : ℝ) ^ 8 ≤ T → T ≤ circuitOdds w → lg T < 350 → False := by
      intro T hTpos hTbig hKr hlgT
      have hcheck2_8 : 3151 * A + B < (10 : ℝ) ^ 8 := by linarith only [hcheck1, hA, hB]
      have hcheck2 : 3151 * A + B < T := hcheck2_8.trans_le hTbig
      have hlgK := (p15c% lg_linearize) (x₀ := T) hTpos hKr
      have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - T := by linarith only [hKr]
      have hstep1 : lg (circuitOdds w) ≤ 350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T) := by
        have heq : (circuitOdds w : ℝ) / T - 1 = ((circuitOdds w : ℝ) - T) / T := by
          field_simp [hTpos.ne']
        rw [heq] at hlgK
        linarith only [hlgK, hlgT]
      have hA_bound : 27 * A ≤ 2 * T := by linarith only [hcheck2, hA, hB]
      have hlin2 : (circuitOdds w : ℝ) ≤
          3151 * A + B + (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) := by
        have hmul : A * lg (cycleU w) ≤
            A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlgU, hstep1]) hA
        have halg : A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T))) =
            3151 * A + (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) := by ring
        linarith only [hlin, hmul, halg]
      have hslope : (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) ≤ (circuitOdds w : ℝ) - T := by
        have hle1 : 27 * A / (2 * T) ≤ 1 := (div_le_one (by positivity)).mpr hA_bound
        exact mul_le_of_le_one_left hdiff hle1
      linarith only [hlin2, hslope, hcheck2]
    have hKr105 : (10 : ℝ) ^ 105 ≤ circuitOdds w := by
      have h' : ((10 ^ 105 : ℕ) : ℝ) ≤ (circuitOdds w : ℝ) := by exact_mod_cast hKbig.le
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h'
    exact hbig_aux ((10 : ℝ) ^ 105) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide)) hKr105 (p15c% lg_10_pow_105_lt)

/-- **Upgraded Raney Multi-Perturbation Exclusion (`K₀ = 190,537`):** -/
theorem raney_multi_perturbation_no_cycle_190537 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x)
    (hpos : 0 < segPosCount segs) {C : ℕ} (hC : 2 * (segPosCount segs + 1) ≤ 2 ^ C)
    (hcap : 24 * raneyA segs.length (segPosCount segs) + raneyB segs.length (segPosCount segs) C < 190537) :
    x = 1 := by
  by_contra hx
  have hne_s : segs ≠ [] := by intro h; subst h; simp [segPosCount] at hpos
  have ne_w : segWord segs ≠ [] := by
    cases segs with
    | nil => exact absurd rfl hne_s
    | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
  have hC2 : 2 ≤ C := by
    by_contra hlt; have : C = 0 ∨ C = 1 := by omega
    rcases this with rfl | rfl <;> simp at hC <;> omega
  have hlin := raney_multi_perturbation_K_bound p hx hpos hC
  exact master_two_regime_contradiction_190537 p ne_w hx
    ((p17c% raneyA_nonneg) _ _) ((p17c% raneyB_nonneg) hC2) hlin hcap

private theorem raney_le_q_no_cycle_190537 {x q rMax C : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ rMax) (hq : segPosCount segs ≤ q) (hqr : q ≤ rMax)
    (hC2 : 2 ≤ C) (hC : 2 * (q + 1) ≤ 2 ^ C)
    (hcap : 24 * raneyA rMax q + raneyB rMax q C < 190537) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact (p17c% zero_pos_no_cycle) p hne h0
  · have hC' : 2 * (segPosCount segs + 1) ≤ 2 ^ C := by omega
    have hA_le : raneyA segs.length (segPosCount segs) ≤ raneyA rMax q :=
      ((p17c% raneyA_mono_r) hr).trans ((p17c% raneyA_mono_q) hq hqr)
    have hB_le : raneyB segs.length (segPosCount segs) C ≤ raneyB rMax q C :=
      ((p17c% raneyB_mono_r) hr hC2).trans ((p17c% raneyB_mono_q) hq hqr hC2)
    exact raney_multi_perturbation_no_cycle_190537 p hpos hC' (by linarith)

/-! ### Self-Damped Raney Bound Closing ALL `2^r` Sign Classes for `1 ≤ r ≤ 17` -/

/-- Exact self-damped Raney slope `A_sd(r, q)`: for every positive block `j ≥ 1`,
`ones b_j.triv` sits at the tail of `G_{j-1}`, contributing `- (17/41) * b_j.triv` to
`wordLogRatio G_{j-1}` and self-damping `b_j.triv` from `(53/84) * (S_j - 1)` down to
`(2173/4345) * (S_j - 1)`. -/
noncomputable def raneySD_A (r q : ℕ) : ℝ :=
  (6518 / 4345 : ℝ) * (41 / 24) * ((65 / 41 : ℝ) ^ q - 1) +
    (53 / 84 - 2173 / 4345 : ℝ) +
    (3 / 2 : ℝ) * ((r - q : ℕ) : ℝ) * (65 / 41 : ℝ) ^ q

/-- Exact self-damped Raney intercept `B_sd(r, q, C)` for `2 * (q + 1) ≤ 2^C`. -/
noncomputable def raneySD_B (r q C : ℕ) : ℝ :=
  raneySD_A r q * ((C : ℝ) - 41 / 24) +
    (53 / 84 - 2173 / 4345 : ℝ) * (17 / 24 : ℝ) +
    (6518 / 4345 * (41 / 24) - 2173 / 4345 : ℝ) * (q : ℝ) +
    (33 / 16 : ℝ) * ((r - q : ℕ) : ℝ)

private theorem raneySD_A_nonneg (r q : ℕ) : 0 ≤ raneySD_A r q := by
  unfold raneySD_A
  have h1 : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((r - q : ℕ) : ℝ) * (65 / 41 : ℝ) ^ q := by positivity
  linarith

private theorem raneySD_B_nonneg {r q C : ℕ} (hC : 2 ≤ C) : 0 ≤ raneySD_B r q C := by
  unfold raneySD_B
  have hA := raneySD_A_nonneg r q
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : 0 ≤ raneySD_A r q * ((C : ℝ) - 41 / 24) := mul_nonneg hA (by linarith)
  have h2 : (0 : ℝ) ≤ (6518 / 4345 * (41 / 24) - 2173 / 4345 : ℝ) * (q : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (33 / 16 : ℝ) * ((r - q : ℕ) : ℝ) := by positivity
  linarith

private theorem lg_three_quarters_le : lg (3 / 4 : ℝ) ≤ -(17 / 41 : ℝ) := by
  have h1 : (3 / 4 : ℝ) = (1 / 2 : ℝ) * (3 / 2 : ℝ) := by norm_num
  rw [h1, lg_mul (by norm_num) (by norm_num), (p17c% lg_one_half)]
  linarith [(p17c% lg_three_halves_lt_24_41)]

private theorem wordLogRatio_posBlock_damped (b : PosBlock) (m : ℕ)
    (hb : 0 < defectZ₁₅ [b.pos] ∧ ∀ s ∈ b.negTail, defectZ₁₅ [s.2] ≤ 0) (hlb : 1 ≤ b.pos.fall) :
    wordLogRatio₁₇ ([b.pos] ++ segWord b.negTail ++ ones m) ≤
      (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 - (17 / 41 : ℝ) * (m : ℝ) := by
  obtain ⟨_, hrat⟩ := posBlock_shifted_defect_lt (m := 0) hb.1 hlb hb.2
  simp only [ones, List.replicate_zero, List.append_nil] at hrat
  have hdiv0 : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail) /
      (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail) ≤
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlg0 := lg_le_lg (by positivity) hdiv0
  rw [lg_mul (by norm_num) (by positivity), (p17c% lg_one_half), lg_pow] at hlg0
  have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
    mul_le_mul_of_nonneg_left (p17c% lg_three_halves_lt_24_41).le (Nat.cast_nonneg _)
  have hsplit : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones m) /
      (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones m) =
      ((3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail) /
        (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail)) * (3 / 4 : ℝ) ^ m := by
    rw [odds_append, steps_append, odds_ones, steps_ones, pow_add, pow_add,
      show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num, div_pow]
    ring
  change lg ((3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones m) /
      (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones m)) ≤ _
  rw [hsplit, lg_mul (by positivity) (by positivity), lg_pow]
  have h34 : (m : ℝ) * lg (3 / 4 : ℝ) ≤ (m : ℝ) * (-(17 / 41 : ℝ)) :=
    mul_le_mul_of_nonneg_left lg_three_quarters_le (Nat.cast_nonneg _)
  linarith

private theorem shiftedWords_take_damped_last (bs pref0 : List PosBlock) (b_prev b : PosBlock)
    (suf : List PosBlock) (hsplit : bs = (pref0 ++ [b_prev]) ++ (b :: suf))
    (hb_prev : 0 < defectZ₁₅ [b_prev.pos] ∧ ∀ s ∈ b_prev.negTail, defectZ₁₅ [s.2] ≤ 0)
    (hlb_prev : 1 ≤ b_prev.pos.fall) :
    ∃ G_prev, (shiftedWords bs).take (pref0 ++ [b_prev]).length =
        (shiftedWords bs).take pref0.length ++ [G_prev] ∧
      wordLogRatio₁₇ G_prev ≤ (24 / 41 : ℝ) * (b_prev.pos.rise : ℝ) - 1 - (17 / 41 : ℝ) * (b.triv : ℝ) := by
  have htake_aux : ∀ (t : ℕ) (p : List PosBlock),
      (shiftedWordsAux t (p ++ [b_prev] ++ (b :: suf))).take (p.length + 1) =
        (shiftedWordsAux t (p ++ [b_prev] ++ (b :: suf))).take p.length ++
          [[b_prev.pos] ++ segWord b_prev.negTail ++ ones b.triv] := by
    intro t p
    induction p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.length_nil, zero_add,
        shiftedWordsAux, List.take_succ_cons, List.take_zero, List.nil_append]
    | cons x xs ih =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.length_singleton,
          shiftedWordsAux, List.take_succ_cons, List.take_zero]
      | cons y ys =>
        have ih' := ih
        simp only [List.cons_append, List.length_cons, shiftedWordsAux, List.take_succ_cons] at ih' ⊢
        rw [ih']
  cases hpref : pref0 with
  | nil =>
    rw [hpref] at hsplit
    simp only [List.nil_append] at hsplit ⊢
    refine ⟨[b_prev.pos] ++ segWord b_prev.negTail ++ ones b.triv, ?_,
      wordLogRatio_posBlock_damped b_prev b.triv hb_prev hlb_prev⟩
    rw [hsplit]
    simp [shiftedWords, shiftedWordsAux]
  | cons p0 p_rest =>
    rw [hpref] at hsplit
    refine ⟨[b_prev.pos] ++ segWord b_prev.negTail ++ ones b.triv, ?_,
      wordLogRatio_posBlock_damped b_prev b.triv hb_prev hlb_prev⟩
    have hlen : (p0 :: p_rest ++ [b_prev]).length = (p0 :: p_rest).length + 1 := by simp
    rw [hlen, hsplit]
    have hsw : shiftedWords ((p0 :: p_rest ++ [b_prev]) ++ (b :: suf)) =
        shiftedWordsAux p0.triv ((p0 :: p_rest) ++ [b_prev] ++ (b :: suf)) := by
      simp [shiftedWords, List.cons_append, List.append_assoc]
    rw [hsw]
    exact htake_aux p0.triv (p0 :: p_rest)

/-- Self-damped induction across a Raney-rotated `PosBlock` list: tightens every `j ≥ 1`
trivial-block bound from `(53/84) * (S_j - 1)` to `(2173/4345) * (S_j - 1)`. -/
private theorem raney_self_damped_blocks_bound {x : ℕ} {bs : List PosBlock}
    (p : CircuitPath x (segWord (blocksToSegs bs)) x) (hx : x ≠ 1)
    (hbv : BlocksValid bs) (hne : bs ≠ [])
    {C : ℕ} (hC : 2 * (bs.length + 1) ≤ 2 ^ C)
    (hran : ∀ u t : List ℝ, (shiftedWords bs).map wordLogRatio₁₇ = u ++ t → t.sum ≤ 0) :
    let w := segWord (blocksToSegs bs)
    let L := lg (cycleU w)
    (bs.map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum ≤
      (6518 / 4345 : ℝ) * ((List.range bs.length).map ((p17c% raneyS) L C)).sum +
        (53 / 84 - 2173 / 4345 : ℝ) * (L + (C : ℝ) - 1) -
        (2173 / 4345 : ℝ) * (bs.length : ℝ) := by
  let w := segWord (blocksToSegs bs)
  set L : ℝ := lg (cycleU w)
  have ne_w : w ≠ [] := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b _ => simp [w, blocksToSegs, PosBlock.toSegs, segWord_cons]
  have hLpos : 0 < L := by
    have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne_w); rwa [lg_one] at this
  have hC2 : 2 ≤ C := by
    have hlen1 : 1 ≤ bs.length := List.length_pos_of_ne_nil hne
    by_contra hlt; have : C = 0 ∨ C = 1 := by omega
    rcases this with rfl | rfl
    · have : 2 ^ 0 = 1 := rfl; omega
    · have : 2 ^ 1 = 2 := rfl; omega
  have hv_all := segWord_valid_of_path p
  have hind := (p17c% raney_blocks_inductive_bound) p hx hbv hne hC hran
  dsimp only at hind ⊢
  -- Prove stronger statement for every prefix `pref` of `bs = pref ++ suf`:
  suffices hpref : ∀ pref suf : List PosBlock, bs = pref ++ suf → pref ≠ [] →
      (pref.map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum ≤
        (6518 / 4345 : ℝ) * ((List.range pref.length).map ((p17c% raneyS) L C)).sum +
          (53 / 84 - 2173 / 4345 : ℝ) * (L + (C : ℝ) - 1) -
          (2173 / 4345 : ℝ) * (pref.length : ℝ) by
    exact hpref bs [] (by simp) hne
  intro pref
  induction pref using List.reverseRecOn with
  | nil => intro _ _ h; exact absurd rfl h
  | append_singleton pref0 b ih =>
    intro suf hbs_eq _
    have hsplit : bs = pref0 ++ (b :: suf) := by simpa [List.append_assoc] using hbs_eq
    cases pref0 using List.reverseRecOn with
    | nil =>
      have h0 := (hind [b] suf (by simpa using hsplit)).1
      simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton, List.range_one, (p17c% raneyS_zero), Nat.cast_one] at h0 ⊢
      linarith
    | append_singleton pref00 b_prev =>
      set pref_p := pref00 ++ [b_prev]
      have hih := ih (b :: suf) hsplit (by simp [pref_p])
      have hrot_segs : blocksToSegs bs = blocksToSegs pref_p ++ blocksToSegs (b :: suf) := by
        rw [hsplit, (p17c% blocksToSegs_append)]
      obtain ⟨y, hy, py, hUy, -⟩ := (p17c% blocksToSegs_segWord_eq_of_rot) (by rwa [hrot_segs] at p) hx
      have py' : CircuitPath y (segWord (blocksToSegs ((b :: suf) ++ pref_p))) y := by
        rwa [(p17c% blocksToSegs_append)]
      have hUy' : cycleU (segWord (blocksToSegs ((b :: suf) ++ pref_p))) = cycleU w := by
        rw [(p17c% blocksToSegs_append)]; simpa [w, hrot_segs] using hUy
      set M_exact : ℝ :=
        (((shiftedWords bs).take pref_p.length).map (fun G => max 0 (wordLogRatio₁₇ G))).sum
      have hM_nn : 0 ≤ M_exact := by
        apply List.sum_nonneg
        intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact le_max_left 0 _
      have hGs_rot_suf : ∀ U T : List (List Circuit),
          shiftedWords ((b :: suf) ++ pref_p) = U ++ T → T ≠ [] →
          (T.map wordLogRatio₁₇).sum ≤ M_exact := by
        obtain ⟨G1, G2, hG1len, _, hG_ab, hG_ba⟩ :=
          (p17c% shiftedWords_rotate) pref_p (b :: suf) (by simp [pref_p]) (by simp)
        rw [← hsplit] at hG_ab
        have htake : (shiftedWords bs).take pref_p.length = G1 := by
          rw [hG_ab, List.take_left' hG1len]
        intro U T hUT _
        rw [hG_ba] at hUT
        have hmap_ab : (shiftedWords bs).map wordLogRatio₁₇ =
            G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ := by rw [hG_ab, List.map_append]
        have hmap_ba : G2.map wordLogRatio₁₇ ++ G1.map wordLogRatio₁₇ =
            U.map wordLogRatio₁₇ ++ T.map wordLogRatio₁₇ := by rw [← List.map_append, hUT, List.map_append]
        have hran' : ∀ u t : List ℝ, G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ = u ++ t → t.sum ≤ 0 := by
          intro u t hut; exact hran u t (by rw [hmap_ab, hut])
        have hbound := raney_rotated_suffix_sum_le hran' hmap_ba
        rw [List.map_map] at hbound
        have hcomp : (fun x => max 0 x) ∘ wordLogRatio₁₇ = (fun G => max 0 (wordLogRatio₁₇ G)) := rfl
        rw [hcomp, ← htake] at hbound
        exact hbound
      have hbv_rot : BlocksValid ((b :: suf) ++ pref_p) := by
        intro z hz; exact hbv z (by rw [hsplit]; simp only [List.mem_append] at hz ⊢; exact hz.symm)
      have hlen_rot : ((b :: suf) ++ pref_p).length = bs.length := by
        simp only [hsplit, pref_p, List.length_append, List.length_cons, List.length_nil]; omega
      have hcut := (p17c% posBlock_cut_of_suffix_bound) (b₀ := b) (rest := suf ++ pref_p)
        (by simpa [List.append_assoc] using py') hy
        (by simpa [List.append_assoc] using hbv_rot)
        (by simpa [List.append_assoc, ← hlen_rot] using hC)
        hM_nn (by simpa [List.append_assoc] using hGs_rot_suf)
      have hUeq : cycleU (segWord (blocksToSegs (b :: (suf ++ pref_p)))) = cycleU w := by
        simpa [List.append_assoc] using hUy'
      dsimp only at hcut
      rw [hUeq] at hcut
      have hM_le_S : M_exact ≤ (p17c% raneyS) L C pref_p.length - (L + (C : ℝ)) :=
        (hind pref_p (b :: suf) hsplit).2.1
      have hb_prev_v := hbv b_prev (by rw [hsplit]; simp [pref_p])
      have hlb_prev : 1 ≤ b_prev.pos.fall := by
        have hmem : (b_prev.triv, b_prev.pos) ∈ blocksToSegs bs := by
          rw [hsplit, (p17c% blocksToSegs_append)]
          apply List.mem_append_left
          simp only [pref_p, (p17c% blocksToSegs_append)]
          apply List.mem_append_right
          simp [blocksToSegs, PosBlock.toSegs]
        exact (hv_all _ hmem).2
      obtain ⟨G_prev, htake_prev, hlr_prev⟩ :=
        shiftedWords_take_damped_last bs pref00 b_prev b suf hsplit hb_prev_v hlb_prev
      have hM_split : M_exact =
          (((shiftedWords bs).take pref00.length).map (fun G => max 0 (wordLogRatio₁₇ G))).sum +
          max 0 (wordLogRatio₁₇ G_prev) := by
        dsimp only [M_exact]
        rw [htake_prev, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hM0_le : (((shiftedWords bs).take pref00.length).map (fun G => max 0 (wordLogRatio₁₇ G))).sum ≤
          (p17c% raneyS) L C pref00.length - (L + (C : ℝ)) :=
        (hind pref00 (b_prev :: b :: suf) (by simpa [pref_p, List.append_assoc] using hsplit)).2.1
      have hprev_rise : (b_prev.pos.rise : ℝ) ≤ (p17c% raneyS) L C pref00.length := by
        have hsplit0 : bs = pref00 ++ (b_prev :: b :: suf) := by
          simpa [pref_p, List.append_assoc] using hsplit
        have hrot0 : blocksToSegs bs = blocksToSegs pref00 ++ blocksToSegs (b_prev :: b :: suf) := by
          rw [hsplit0, (p17c% blocksToSegs_append)]
        have p0 : CircuitPath x (segWord (blocksToSegs pref00 ++ blocksToSegs (b_prev :: b :: suf))) x := by
          rw [← hrot0]; exact p
        obtain ⟨y0, hy0, py0, hUy0, -⟩ := (p17c% blocksToSegs_segWord_eq_of_rot) p0 hx
        have py0' : CircuitPath y0 (segWord (blocksToSegs ((b_prev :: b :: suf) ++ pref00))) y0 := by
          rwa [(p17c% blocksToSegs_append)]
        have hUy0' : cycleU (segWord (blocksToSegs ((b_prev :: b :: suf) ++ pref00))) = cycleU w := by
          rw [(p17c% blocksToSegs_append), hUy0, ← hrot0]
        set M0 : ℝ := (p17c% raneyS) L C pref00.length - (L + (C : ℝ))
        have hM0_nn : 0 ≤ M0 := by
          have hnn : 0 ≤ (((shiftedWords bs).take pref00.length).map (fun G => max 0 (wordLogRatio₁₇ G))).sum := by
            apply List.sum_nonneg
            intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact le_max_left 0 _
          linarith
        have hGs0_suf : ∀ U T : List (List Circuit),
            shiftedWords ((b_prev :: b :: suf) ++ pref00) = U ++ T → T ≠ [] →
            (T.map wordLogRatio₁₇).sum ≤ M0 := by
          cases hpf : pref00 with
          | nil =>
            intro U T hUT _
            simp only [List.append_nil] at hUT
            have hbs0 : bs = b_prev :: b :: suf := by rw [hpf] at hsplit0; simpa using hsplit0
            have hle := hran (U.map wordLogRatio₁₇) (T.map wordLogRatio₁₇)
              (by rw [hbs0, hUT, List.map_append])
            simpa [M0, hpf, (p17c% raneyS_zero)] using hle
          | cons q0 q_rest =>
            obtain ⟨G1, G2, hG1len, _, hG_ab, hG_ba⟩ :=
              (p17c% shiftedWords_rotate) (q0 :: q_rest) (b_prev :: b :: suf) (by simp) (by simp)
            rw [hpf] at hsplit0
            rw [← hsplit0] at hG_ab
            have htake : (shiftedWords bs).take (q0 :: q_rest).length = G1 := by
              rw [hG_ab, List.take_left' hG1len]
            intro U T hUT _
            rw [hG_ba] at hUT
            have hmap_ab : (shiftedWords bs).map wordLogRatio₁₇ =
                G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ := by rw [hG_ab, List.map_append]
            have hmap_ba : G2.map wordLogRatio₁₇ ++ G1.map wordLogRatio₁₇ =
                U.map wordLogRatio₁₇ ++ T.map wordLogRatio₁₇ := by rw [← List.map_append, hUT, List.map_append]
            have hran' : ∀ u t : List ℝ, G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ = u ++ t → t.sum ≤ 0 := by
              intro u t hut; exact hran u t (by rw [hmap_ab, hut])
            have hbound := raney_rotated_suffix_sum_le hran' hmap_ba
            rw [List.map_map] at hbound
            have hcomp : (fun x => max 0 x) ∘ wordLogRatio₁₇ = (fun G => max 0 (wordLogRatio₁₇ G)) := rfl
            rw [hcomp, ← htake] at hbound
            rw [hpf] at hM0_le
            exact hbound.trans hM0_le
        have hbv0 : BlocksValid ((b_prev :: b :: suf) ++ pref00) := by
          intro z hz; exact hbv z (by rw [hsplit0]; simp only [List.mem_append] at hz ⊢; exact hz.symm)
        have hlen0 : ((b_prev :: b :: suf) ++ pref00).length = bs.length := by
          rw [hsplit0, List.length_append, List.length_append, Nat.add_comm]
        have hcut0 := (p17c% posBlock_cut_of_suffix_bound) (b₀ := b_prev) (rest := (b :: suf) ++ pref00)
          (by simpa [List.append_assoc] using py0') hy0
          (by simpa [List.append_assoc] using hbv0)
          (by simpa [List.append_assoc, ← hlen0] using hC)
          hM0_nn (by simpa [List.append_assoc] using hGs0_suf)
        have hUeq0 : cycleU (segWord (blocksToSegs (b_prev :: ((b :: suf) ++ pref00)))) = cycleU w := by
          simpa [List.append_assoc] using hUy0'
        dsimp only at hcut0
        rw [hUeq0] at hcut0
        linarith [hcut0.1]
      have hlen_p : pref_p.length = pref00.length + 1 := by simp [pref_p]
      have hS_step : (p17c% raneyS) L C pref_p.length =
          (p17c% raneyS) L C pref00.length + ((24 / 41 : ℝ) * (p17c% raneyS) L C pref00.length - 1) := by
        rw [hlen_p, (p17c% raneyS_succ)]; ring
      have hC3 : 3 ≤ C := by
        have hbs2 : 2 ≤ bs.length := by
          simp only [hsplit, pref_p, List.length_append, List.length_cons, List.length_nil]; omega
        by_contra hlt; have : C = 2 := by omega
        subst this; simp at hC; omega
      have hS0_ge : 3 < (p17c% raneyS) L C pref00.length := by
        change 3 < (65 / 41 : ℝ) ^ pref00.length * (L + (C : ℝ) - 41 / 24) + 41 / 24
        have hpow : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ pref00.length := one_le_pow₀ (by norm_num)
        have hCr : (3 : ℝ) ≤ C := by exact_mod_cast hC3
        have hp : 0 < L + (C : ℝ) - 41 / 24 := by linarith
        nlinarith
      have hkb : (b.pos.rise : ℝ) < (p17c% raneyS) L C pref_p.length := by linarith [hcut.1, hM_le_S]
      have hnb : (b.triv : ℝ) < (2173 / 4345 : ℝ) * ((p17c% raneyS) L C pref_p.length - 1) := by
        rcases le_or_gt (wordLogRatio₁₇ G_prev) 0 with hlr0 | hlr_pos
        · have hmax0 : max 0 (wordLogRatio₁₇ G_prev) = 0 := max_eq_left hlr0
          rw [hmax0, add_zero] at hM_split
          have htriv0 : (b.triv : ℝ) < (53 / 84 : ℝ) * ((p17c% raneyS) L C pref00.length - 1) := by
            linarith [hcut.2, hM_split, hM0_le]
          have hS_eq : (p17c% raneyS) L C pref_p.length = (65 / 41 : ℝ) * (p17c% raneyS) L C pref00.length - 1 := by
            rw [hlen_p, (p17c% raneyS_succ)]
          rw [hS_eq]
          linarith
        · have hmax_pos : max 0 (wordLogRatio₁₇ G_prev) = wordLogRatio₁₇ G_prev := max_eq_right hlr_pos.le
          rw [hmax_pos] at hM_split
          have hM_damp : M_exact ≤
              (p17c% raneyS) L C pref_p.length - (L + (C : ℝ)) - (17 / 41 : ℝ) * (b.triv : ℝ) := by
            linarith [hM_split, hM0_le, hlr_prev, hprev_rise, hS_step]
          have htriv_damp : (b.triv : ℝ) <
              (53 / 84 : ℝ) * ((p17c% raneyS) L C pref_p.length - (17 / 41 : ℝ) * (b.triv : ℝ) - 1) := by
            linarith [hcut.2, hM_damp]
          linarith
      have hsum_lhs : ((pref_p ++ [b]).map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum =
          (pref_p.map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum + ((b.pos.rise : ℝ) + (b.triv : ℝ)) := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hsum_rng : ((List.range (pref_p ++ [b]).length).map ((p17c% raneyS) L C)).sum =
          ((List.range pref_p.length).map ((p17c% raneyS) L C)).sum + (p17c% raneyS) L C pref_p.length := by
        rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
      have hlen_cast : ((pref_p ++ [b]).length : ℝ) = (pref_p.length : ℝ) + 1 := by
        rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      rw [hsum_lhs, hsum_rng, hlen_cast]
      linarith

/-- **Pillar 2a — Self-Damped Universal Raney `K`-Bound (ARBITRARY `r, q ≥ 1`):**
Tightens `raney_multi_perturbation_K_bound` by self-damping `b_j.triv` (`j ≥ 1`) via
`- (17/41) * b_j.triv` at the tail of `G_{j-1}`, giving `K ≤ raneySD_A r q * lg (cycleU w) + raneySD_B r q C`. -/
theorem raney_self_damped_K_bound {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hx : x ≠ 1)
    (hpos : 0 < segPosCount segs) {C : ℕ} (hC : 2 * (segPosCount segs + 1) ≤ 2 ^ C) :
    (circuitOdds (segWord segs) : ℝ) ≤
      raneySD_A segs.length (segPosCount segs) * lg (cycleU (segWord segs)) +
        raneySD_B segs.length (segPosCount segs) C := by
  obtain ⟨A0, n0, c0, rest0, hseg_eq, hc0⟩ := (p17c% exists_first_pos_split) segs hpos
  obtain ⟨y0, hy0, py0, hUy0, hKy0⟩ :=
    (p17c% blocksToSegs_segWord_eq_of_rot) (a := A0) (b := (n0, c0) :: rest0) (by rwa [← hseg_eq]) hx
  have hlen_rot0 : (((n0, c0) :: rest0) ++ A0).length = segs.length := by
    rw [hseg_eq, List.length_append, List.length_append, Nat.add_comm]
  have hq_rot0 : segPosCount (((n0, c0) :: rest0) ++ A0) = segPosCount segs := by
    rw [hseg_eq]; unfold segPosCount; rw [List.countP_append, List.countP_append, Nat.add_comm]
  obtain ⟨bs0, hbs0_ne, hbv0, hbs0_eq⟩ :=
    (p17c% partition_into_posBlocks) (rest0 ++ A0).length n0 c0 (rest0 ++ A0) le_rfl hc0
  have py_bs0 : CircuitPath y0 (segWord (blocksToSegs bs0)) y0 := by
    simpa [hbs0_eq, List.cons_append] using py0
  have hU_bs0 : cycleU (segWord (blocksToSegs bs0)) = cycleU (segWord segs) := by
    simpa [hbs0_eq, hseg_eq, List.cons_append] using hUy0
  have hK_bs0 : circuitOdds (segWord (blocksToSegs bs0)) = circuitOdds (segWord segs) := by
    simpa [hbs0_eq, hseg_eq, List.cons_append] using hKy0
  have hlen_bs0 : (blocksToSegs bs0).length = segs.length := by
    rw [hbs0_eq, ← hlen_rot0]; simp
  have hq_bs0 : bs0.length = segPosCount segs := by
    rw [← (p17c% blocksToSegs_posCount) hbv0, hbs0_eq, ← hq_rot0]; simp
  set Gs0 := shiftedWords bs0
  have hGs0_len : Gs0.length = bs0.length := (p17c% shiftedWords_length) bs0
  have hGs0_ne : Gs0 ≠ [] := by
    intro h; rw [h] at hGs0_len; exact hbs0_ne (List.eq_nil_of_length_eq_zero hGs0_len.symm)
  have hys0_sum : (Gs0.map wordLogRatio₁₇).sum ≤ 0 := by
    rw [(p17c% wordLogRatio_sum_eq_flatten)]
    have hne_w0 : segWord (blocksToSegs bs0) ≠ [] := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b _ => simp [blocksToSegs, PosBlock.toSegs, segWord_cons]
    have hsign := closed_path_sign py_bs0 hne_w0
    have hK_gs : circuitOdds Gs0.flatten = circuitOdds (segWord (blocksToSegs bs0)) := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b rest =>
        simp only [Gs0, (p17c% shiftedWords_flatten_eq), (p17c% blocksToSegs_cons), PosBlock.toSegs,
          segWord_append, segWord_cons, show b.pos :: segWord b.negTail = [b.pos] ++ segWord b.negTail from rfl,
          odds_append, odds_ones, List.append_assoc]
        omega
    have hS_gs : circuitSteps Gs0.flatten = circuitSteps (segWord (blocksToSegs bs0)) := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b rest =>
        simp only [Gs0, (p17c% shiftedWords_flatten_eq), (p17c% blocksToSegs_cons), PosBlock.toSegs,
          segWord_append, segWord_cons, show b.pos :: segWord b.negTail = [b.pos] ++ segWord b.negTail from rfl,
          steps_append, steps_ones, List.append_assoc]
        omega
    change lg ((3 : ℝ) ^ circuitOdds Gs0.flatten / (2 : ℝ) ^ circuitSteps Gs0.flatten) ≤ 0
    rw [hK_gs, hS_gs]
    have hltR : (3 : ℝ) ^ circuitOdds (segWord (blocksToSegs bs0)) /
        (2 : ℝ) ^ circuitSteps (segWord (blocksToSegs bs0)) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast hsign)
    have hlg := lg_lt_lg (by positivity) hltR
    rw [lg_one] at hlg
    exact hlg.le
  obtain ⟨u, v, huv_eq, _, hran_uv⟩ :=
    raney_cyclic_min_prefix (by simp [hGs0_ne] : Gs0.map wordLogRatio₁₇ ≠ []) hys0_sum
  have hu_le : u.length ≤ bs0.length := by
    have : u.length + v.length = bs0.length := by
      have := congrArg List.length huv_eq; simp [hGs0_len] at this; omega
    omega
  set bsA := bs0.take u.length
  set bsB := bs0.drop u.length
  have hbs0_split : bs0 = bsA ++ bsB := (List.take_append_drop u.length bs0).symm
  set bs := bsB ++ bsA
  have hbs_len : bs.length = bs0.length := by
    rw [List.length_append, List.length_drop, List.length_take]; omega
  have hbs_ne : bs ≠ [] := by
    intro h; rw [h] at hbs_len; exact hbs0_ne (List.eq_nil_of_length_eq_zero hbs_len.symm)
  have hbv : BlocksValid bs := by
    intro b hb; exact hbv0 b (by rw [hbs0_split]; simp only [bs, List.mem_append] at hb ⊢; exact hb.symm)
  have hrot_bs : blocksToSegs bs0 = blocksToSegs bsA ++ blocksToSegs bsB := by
    rw [hbs0_split, (p17c% blocksToSegs_append)]
  obtain ⟨y, hy, py, hUy, hKy⟩ :=
    (p17c% blocksToSegs_segWord_eq_of_rot) (by rwa [hrot_bs] at py_bs0) hy0
  have py_bs : CircuitPath y (segWord (blocksToSegs bs)) y := by
    rwa [(p17c% blocksToSegs_append)]
  have hU_bs : cycleU (segWord (blocksToSegs bs)) = cycleU (segWord segs) := by
    rw [← hU_bs0]; rw [(p17c% blocksToSegs_append)]; simpa [hrot_bs] using hUy
  have hK_bs : circuitOdds (segWord (blocksToSegs bs)) = circuitOdds (segWord segs) := by
    rw [← hK_bs0]; rw [(p17c% blocksToSegs_append)]; simpa [hrot_bs] using hKy
  have hlen_bs : (blocksToSegs bs).length = segs.length := by
    rw [← hlen_bs0, hrot_bs, (p17c% blocksToSegs_append), List.length_append, List.length_append, Nat.add_comm]
  have hq_bs : bs.length = segPosCount segs := by rw [hbs_len, hq_bs0]
  have hran_bs : ∀ u' t' : List ℝ, (shiftedWords bs).map wordLogRatio₁₇ = u' ++ t' → t'.sum ≤ 0 := by
    by_cases hA_nil : bsA = []
    · have hbs_eq_bs0 : bs = bs0 := by
        simp only [bs, hA_nil, List.append_nil]; simpa [hA_nil] using hbs0_split.symm
      have hu_nil : u = [] := by
        have : bsA.length = u.length := by simp [bsA, hu_le]
        rw [hA_nil] at this; exact List.eq_nil_of_length_eq_zero this.symm
      rw [hbs_eq_bs0]
      intro u' t' hut'
      apply hran_uv u' t'
      rw [hu_nil] at huv_eq ⊢
      simpa [Gs0] using huv_eq.symm.trans hut'
    · by_cases hB_nil : bsB = []
      · have hbs_eq_bs0 : bs = bs0 := by
          simp only [bs, hB_nil, List.nil_append]; simpa [hB_nil] using hbs0_split.symm
        have hv_nil : v = [] := by
          have h1 : bsB.length = bs0.length - u.length := by simp [bsB]
          have h2 : u.length + v.length = bs0.length := by
            have := congrArg List.length huv_eq; simp [hGs0_len] at this; omega
          rw [hB_nil, List.length_nil] at h1
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [hbs_eq_bs0]
        intro u' t' hut'
        apply hran_uv u' t'
        rw [hv_nil] at huv_eq ⊢
        simpa [Gs0] using huv_eq.symm.trans hut'
      · obtain ⟨G1, G2, hG1len, _, hG_ab, hG_ba⟩ :=
          (p17c% shiftedWords_rotate) bsA bsB hA_nil hB_nil
        rw [← hbs0_split] at hG_ab
        have hlen_u : u.length = G1.length := by rw [hG1len]; simp [bsA, hu_le]
        have hmap_ab : Gs0.map wordLogRatio₁₇ = G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ := by
          simp only [Gs0, hG_ab, List.map_append]
        have hmap_eq : u ++ v = G1.map wordLogRatio₁₇ ++ G2.map wordLogRatio₁₇ := huv_eq.symm.trans hmap_ab
        have hu_eq : u = G1.map wordLogRatio₁₇ := by
          have := congrArg (List.take u.length) hmap_eq
          rw [List.take_left, List.take_left' (by simp [hlen_u])] at this; exact this
        have hv_eq : v = G2.map wordLogRatio₁₇ := by
          have := congrArg (List.drop u.length) hmap_eq
          rw [List.drop_left, List.drop_left' (by simp [hlen_u])] at this; exact this
        have hmap_ba : (shiftedWords bs).map wordLogRatio₁₇ = v ++ u := by
          simp only [bs, hG_ba, List.map_append, hu_eq, hv_eq]
        intro u' t' hut'; exact hran_uv u' t' (hmap_ba.symm.trans hut')
  -- Apply self-damped positive block bound + Wave 17C's negative-tail bound!
  set L : ℝ := lg (cycleU (segWord segs))
  have hpos_sd := raney_self_damped_blocks_bound py_bs hy hbv hbs_ne (by rwa [hq_bs]) hran_bs
  have hind := (p17c% raney_blocks_inductive_bound) py_bs hy hbv hbs_ne (by rwa [hq_bs]) hran_bs
  have hpos_excess := (hind bs [] (by simp)).2.2.2
  dsimp only at hpos_sd hpos_excess
  rw [hU_bs] at hpos_sd hpos_excess
  set E_log : ℝ := (p17c% raneyS) L C bs.length - (L + (C : ℝ))
  have hEnn : 0 ≤ E_log := by
    have hLpos : 0 < L := by
      have hne_s : segWord segs ≠ [] := by rw [hseg_eq]; simp [segWord_append, segWord_cons]
      have := lg_lt_lg (by norm_num) (cycleU_gt_one p hne_s); rwa [lg_one] at this
    have hC2 : 2 ≤ C := by
      by_contra hlt; have : C = 0 ∨ C = 1 := by omega
      rcases this with rfl | rfl
      · have : 2 ^ 0 = 1 := rfl; omega
      · have : 2 ^ 1 = 2 := rfl; omega
    have hge : L + (C : ℝ) ≤ (p17c% raneyS) L C bs.length := by
      change L + (C : ℝ) ≤ (65 / 41 : ℝ) ^ bs.length * (L + (C : ℝ) - 41 / 24) + 41 / 24
      have hpow : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ bs.length := one_le_pow₀ (by norm_num)
      have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
      have hp : 0 < L + (C : ℝ) - 41 / 24 := by linarith
      nlinarith
    linarith
  have hneg_all :
      (bs.map (fun b => ((segTriv b.negTail + segNtOdds b.negTail : ℕ) : ℝ))).sum ≤
        ((3 / 2 : ℝ) * (p17c% raneyS) L C bs.length - 1 / 2) *
          (((bs.map (fun b => b.negTail.length)).sum : ℕ) : ℝ) := by
    have hrec_neg : ∀ bs1 bs2 : List PosBlock, bs = bs1 ++ bs2 →
        (bs1.map (fun b => ((segTriv b.negTail + segNtOdds b.negTail : ℕ) : ℝ))).sum ≤
          ((3 / 2 : ℝ) * (p17c% raneyS) L C bs.length - 1 / 2) *
            (((bs1.map (fun b => b.negTail.length)).sum : ℕ) : ℝ) := by
      intro bs1
      induction bs1 using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton bs1' b ih =>
        intro bs2 hbs_sp
        have hsp : bs = bs1' ++ (b :: bs2) := by simpa [List.append_assoc] using hbs_sp
        have hih := ih (b :: bs2) hsp
        let P_b := blocksToSegs bs2 ++ blocksToSegs bs1' ++ [(b.triv, b.pos)]
        have hrot_b2 : blocksToSegs bs =
            (blocksToSegs bs1' ++ [(b.triv, b.pos)] ++ b.negTail) ++ blocksToSegs bs2 := by
          rw [hsp, (p17c% blocksToSegs_append), (p17c% blocksToSegs_cons), PosBlock.toSegs]
          simp [List.append_assoc]
        obtain ⟨y1, hy1, py1, hUy1, -⟩ :=
          (p17c% blocksToSegs_segWord_eq_of_rot) (by rwa [hrot_b2] at py_bs) hy
        have py_Pb : CircuitPath y1 (segWord (P_b ++ b.negTail)) y1 := by
          simpa [P_b, List.append_assoc] using py1
        have hU_Pb : cycleU (segWord (P_b ++ b.negTail)) = cycleU (segWord segs) := by
          rw [← hU_bs]
          have h1 : cycleU (segWord (P_b ++ b.negTail)) =
              cycleU (segWord ((blocksToSegs bs1' ++ [(b.triv, b.pos)] ++ b.negTail) ++ blocksToSegs bs2)) := by
            simpa [P_b, List.append_assoc] using hUy1
          rwa [← hrot_b2] at h1
        have hP_posCount : segPosCount P_b = bs.length := by
          have h1 : segPosCount (P_b ++ b.negTail) = segPosCount (blocksToSegs bs) := by
            rw [hrot_b2]; unfold segPosCount; simp only [P_b, List.countP_append]; omega
          have hb_neg0 : segPosCount b.negTail = 0 := by
            unfold segPosCount; rw [List.countP_eq_zero]
            intro s hs; simp only [decide_eq_true_eq, not_lt]
            exact (hbv b (by rw [hsp]; simp)).2 s hs
          have h2 : segPosCount (P_b ++ b.negTail) = segPosCount P_b := by
            unfold segPosCount at hb_neg0 ⊢; rw [List.countP_append, hb_neg0, Nat.add_zero]
          rw [← h2, h1, (p17c% blocksToSegs_posCount) hbv]
        have hP_fac : segPosFactor P_b = segPosFactor (blocksToSegs bs) := by
          have hb_neg1 : segPosFactor b.negTail = 1 :=
            (p17c% segPosFactor_nonpos) (hbv b (by rw [hsp]; simp)).2
          have h1 : segPosFactor (blocksToSegs bs) =
              segPosFactor (blocksToSegs bs1') * segPosFactor [(b.triv, b.pos)] *
                segPosFactor b.negTail * segPosFactor (blocksToSegs bs2) := by
            rw [hrot_b2, (p17c% segPosFactor_append), (p17c% segPosFactor_append), (p17c% segPosFactor_append)]
          have h2 : segPosFactor P_b =
              segPosFactor (blocksToSegs bs2) * segPosFactor (blocksToSegs bs1') *
                segPosFactor [(b.triv, b.pos)] := by
            simp only [P_b, (p17c% segPosFactor_append)]
          rw [h1, h2, hb_neg1]; ring
        have hE_Pb : lg (segPosFactor P_b) ≤ E_log := by
          rw [hP_fac]; exact ((p17c% lg_segPosFactor_blocksToSegs) hbv).trans hpos_excess
        have hnb := (p17c% nonpos_seg_bound_of_posFactor) py_Pb hy1
          (hbv b (by rw [hsp]; simp)).2
          (by rw [hP_posCount, hq_bs]; exact hC)
          (by rw [hP_posCount]; exact List.length_pos_of_ne_nil hbs_ne)
          hEnn hE_Pb
        dsimp only at hnb
        rw [hU_Pb] at hnb
        have hSE : L + (C : ℝ) + E_log = (p17c% raneyS) L C bs.length := by simp [E_log]
        rw [hSE] at hnb
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Nat.cast_add (m := (bs1'.map (fun b => b.negTail.length)).sum)]
        linarith
    exact hrec_neg bs [] (by simp)
  have hsplit_K := (p17c% blocksToSegs_split_odds) bs
  have hneg_cnt : (bs.map (fun b => b.negTail.length)).sum = segs.length - segPosCount segs := by
    have := hsplit_K.2; rw [hlen_bs, hq_bs] at this; omega
  have hsum_S := (p17c% sum_raneyS) L C (segPosCount segs)
  rw [hq_bs] at hpos_sd hneg_all
  rw [hK_bs] at hsplit_K
  rw [hneg_cnt] at hneg_all
  have hS_q : (p17c% raneyS) L C (segPosCount segs) =
      (65 / 41 : ℝ) ^ segPosCount segs * (L + (C : ℝ) - 41 / 24) + 41 / 24 := rfl
  rw [hS_q] at hneg_all
  have hcf :
      (6518 / 4345 : ℝ) * ((41 / 24 : ℝ) * ((65 / 41 : ℝ) ^ segPosCount segs - 1) * (L + (C : ℝ) - 41 / 24) +
        (41 / 24 : ℝ) * (segPosCount segs : ℝ)) +
      (53 / 84 - 2173 / 4345 : ℝ) * (L + (C : ℝ) - 1) -
      (2173 / 4345 : ℝ) * (segPosCount segs : ℝ) +
      ((3 / 2 : ℝ) * ((65 / 41 : ℝ) ^ segPosCount segs * (L + (C : ℝ) - 41 / 24) + 41 / 24) - 1 / 2) *
        ((segs.length - segPosCount segs : ℕ) : ℝ) =
      raneySD_A segs.length (segPosCount segs) * L + raneySD_B segs.length (segPosCount segs) C := by
    unfold raneySD_B raneySD_A; ring
  linarith [hsplit_K.1, hpos_sd, hneg_all, hsum_S, hcf]

private theorem raneySD_A_mono_r {r₁ r₂ q : ℕ} (h : r₁ ≤ r₂) : raneySD_A r₁ q ≤ raneySD_A r₂ q := by
  unfold raneySD_A
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right h q
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  nlinarith

private theorem raneySD_B_mono_r {r₁ r₂ q C : ℕ} (h : r₁ ≤ r₂) (hC : 2 ≤ C) :
    raneySD_B r₁ q C ≤ raneySD_B r₂ q C := by
  unfold raneySD_B
  have hA := raneySD_A_mono_r (q := q) h
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right h q
  nlinarith

private theorem raneySD_A_step_q {r q : ℕ} (hq : q + 1 ≤ r) : raneySD_A r q ≤ raneySD_A r (q + 1) := by
  unfold raneySD_A
  have hsub : ((r - q : ℕ) : ℝ) = ((r - (q + 1) : ℕ) : ℝ) + 1 := by
    have : r - q = r - (q + 1) + 1 := by omega
    exact_mod_cast this
  rw [hsub, pow_succ']
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  have hnn : (0 : ℝ) ≤ ((r - (q + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem raneySD_A_mono_q {r q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r) :
    raneySD_A r q₁ ≤ raneySD_A r q₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step q hle ih => exact (ih (by omega)).trans (raneySD_A_step_q (by omega))

private theorem raneySD_B_mono_q {r q₁ q₂ C : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r) (hC : 2 ≤ C) :
    raneySD_B r q₁ C ≤ raneySD_B r q₂ C := by
  unfold raneySD_B
  have hA := raneySD_A_mono_q h12 h2r
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hq : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast h12
  have hsub1 : ((r - q₁ : ℕ) : ℝ) = (r : ℝ) - q₁ := by rw [Nat.cast_sub (h12.trans h2r)]
  have hsub2 : ((r - q₂ : ℕ) : ℝ) = (r : ℝ) - q₂ := by rw [Nat.cast_sub h2r]
  rw [hsub1, hsub2]
  nlinarith

/-- **Pillar 2a Flagship — Complete Unconditional Closure of ALL `2^r` Sign Classes for EVERY `1 ≤ r ≤ 17`!**
Every nontrivial positive Collatz cycle has AT LEAST `18` nontrivial perturbations (`r ≥ 18`) —
unconditionally closing ALL **`262,142`** sign classes across `1 ≤ r ≤ 17` (`4×` Wave 17C's `65,534`!)
by combining `K₀ = 190,537` with the self-damped Raney bound (`raney_self_damped_K_bound`). -/
theorem raney_all_sign_classes_no_cycle_le_17 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x)
    (hne : segs ≠ []) (hr : segs.length ≤ 17) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact (p17c% zero_pos_no_cycle) p hne h0
  · by_contra hx
    have ne_w : segWord segs ≠ [] := by
      cases segs with
      | nil => exact absurd rfl hne
      | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
    have hq_le_r : segPosCount segs ≤ segs.length := List.countP_le_length
    have hC : 2 * (segPosCount segs + 1) ≤ 2 ^ 6 := by omega
    have hA_le : raneySD_A segs.length (segPosCount segs) ≤ raneySD_A 17 17 :=
      (raneySD_A_mono_q hq_le_r le_rfl).trans
        ((raneySD_A_mono_r hr).trans (raneySD_A_mono_q hr le_rfl))
    have hB_le : raneySD_B segs.length (segPosCount segs) 6 ≤ raneySD_B 17 17 6 :=
      (raneySD_B_mono_q hq_le_r le_rfl (by decide)).trans
        ((raneySD_B_mono_r hr (by decide)).trans (raneySD_B_mono_q hr le_rfl (by decide)))
    have h17 : 24 * raneySD_A 17 17 + raneySD_B 17 17 6 < 190537 := by
      unfold raneySD_B raneySD_A; norm_num
    have hlin := raney_self_damped_K_bound p hx hpos hC
    exact master_two_regime_contradiction_190537 p ne_w hx
      (raneySD_A_nonneg _ _) (raneySD_B_nonneg (by decide)) hlin (by linarith)

/-- **Upgraded `q ≤ 1` Exclusion (`r ≤ 3,184`, up `2.40×` from Wave 17C's `1,326`):** -/
theorem single_pos_defect_no_cycle_le_3184 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 3184) (hq : segPosCount segs ≤ 1) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 2) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 2` Exclusion (`r ≤ 1,956`, up `2.40×` from `815`):** -/
theorem two_pos_defect_no_cycle_le_1956 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 1956) (hq : segPosCount segs ≤ 2) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 3) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 3` Exclusion (`r ≤ 1,245`, up `2.40×` from `519`):** -/
theorem three_pos_defect_no_cycle_le_1245 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 1245) (hq : segPosCount segs ≤ 3) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 3) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 4` Exclusion (`r ≤ 760`, up `2.39×` from `318`):** -/
theorem four_pos_defect_no_cycle_le_760 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 760) (hq : segPosCount segs ≤ 4) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 5` Exclusion (`r ≤ 483`, up `2.38×` from `203`):** -/
theorem five_pos_defect_no_cycle_le_483 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 483) (hq : segPosCount segs ≤ 5) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 6` Exclusion (`r ≤ 307`, up `2.36×` from `130`):** -/
theorem six_pos_defect_no_cycle_le_307 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 307) (hq : segPosCount segs ≤ 6) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 7` Exclusion (`r ≤ 196`, up `2.33×` from `84`):** -/
theorem seven_pos_defect_no_cycle_le_196 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 196) (hq : segPosCount segs ≤ 7) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 8` Exclusion (`r ≤ 122`, up `2.26×` from `54`):** -/
theorem eight_pos_defect_no_cycle_le_122 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 122) (hq : segPosCount segs ≤ 8) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 5) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **New Arbitrary-Position `q ≤ 9` Exclusion (`r ≤ 80`):** -/
theorem nine_pos_defect_no_cycle_le_80 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 80) (hq : segPosCount segs ≤ 9) : x = 1 :=
  raney_le_q_no_cycle_190537 (C := 5) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

end Pillar2Raney

/-! ## Section 3: Pillar 2b — Flat-Word (`K ≥ 190,537`, `m ≥ 111,457`) & Christoffel (`3^190000`, `≤ 72,000`) Cascades -/

section Pillar2FlatChristoffel

set_option quotPrecheck false

local elab "p16b% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave16.ChristoffelCocycleAndFourPert
      (`Collatz.Wave16.ChristoffelCocycleAndFourPert ++ n.getId.eraseMacroScopes))
local elab "p17c2% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave17.GlobalSixPertAndStripSwaps
      (`Collatz.Wave17.GlobalSixPertAndStripSwaps ++ n.getId.eraseMacroScopes))

/-- **Pillar 2b — Unconditional Flat-Word Exclusion (`K ≤ 190,536`, `m ≥ 111,457`):**
100% unconditionally, every nontrivial positive flat-word Collatz cycle has
`190,537 ≤ circuitOdds w` and `111,457 ≤ w.length` (the exact sharp bound attained by
`S - K = 301,994 - 190,537 = 111,457` at the convergent `q_13`). -/
theorem flat_word_no_cycle_unconditional_le_190536 {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    190537 ≤ circuitOdds w ∧ 111457 ≤ w.length := by
  have hK := unconditional_min_odds_ge_190537 hp hne hx
  have hfloor := universal_min_valley_ge_6B hp hne hx
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by decide) hfloor).1
  have hrat := positive_sign_ratio_q8 (by omega) hgap_pos
  have hbij := flat_signature_bijection hw
  have hm : 111457 ≤ w.length := by omega
  exact ⟨hK, hm⟩

/-- **Unconditional Size-Based Closure of ALL Flat Words with `K ≤ 190,536`:** -/
theorem flat_word_not_dvd_defectZ_le_190536 {w : List Circuit}
    (hw : FlatWord w) (hb : 1 ≤ countTwoOne w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) (hK : circuitOdds w ≤ 190536) :
    ¬ ((cutDen w : ℤ) ∣ Collatz.Wave15.MultiPerturbationExclusion.defectZ w) ∧
      ¬ (cutDen w ∣ flatDefectWeight w) := by
  have h1 : ¬ ((cutDen w : ℤ) ∣ Collatz.Wave15.MultiPerturbationExclusion.defectZ w) := by
    intro hdvd
    obtain ⟨hne, x, hx1, hp⟩ := (p17c2% flat_cycle_of_cutDen_dvd_defectZ) hw hb hlt hdvd
    have hmin := (flat_word_no_cycle_unconditional_le_190536 hw hp hne hx1).1
    omega
  refine ⟨h1, fun hW => h1 ?_⟩
  rw [(p17c2% flat_defectZ_eq) hw]
  exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hW) 6

/-- **Upgraded Unconditional Strip 1-Swap Christoffel Exclusion (`K ≤ 190,536`):** -/
theorem strip_one_swap_no_cycle_le_190536 {u v a b a' b' : List Circuit} {c₁ c₂ : Circuit}
    {r x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hK : circuitOdds (u ++ v) ≤ 190536)
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b') (hr : 1 ≤ r)
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  obtain ⟨hfw1, hb1, hK1, _⟩ := (p17c2% flatWord_of_one_swap) huv heq hswap
  have hfw_rot : FlatWord (b' ++ a') := Collatz.Wave15D.flat_rotate (hrot ▸ hfw1)
  have hv_rot : ValidWord (b' ++ a') := Collatz.Wave15D.flat_valid hfw_rot
  have hne_rot : b' ++ a' ≠ [] := by
    intro hnil
    have : circuitOdds (b' ++ a') = 0 := by rw [hnil]; rfl
    have hK_eq : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    have ⟨hKu, _, _, _⟩ := (p17c2% standardFlatPair_counts_ge) huv
    rw [hK_eq, odds_append] at this; omega
  obtain ⟨hlt_rot, hdvd_rot, -⟩ := power_cycle_descends hr hv_rot hne_rot hp
  have hb_rot : 1 ≤ countTwoOne (b' ++ a') := by
    have : countTwoOne (b' ++ a') = countTwoOne (a ++ [c₂, c₁] ++ b) := by
      rw [hrot, Collatz.Wave15D.countTwoOne_append, Collatz.Wave15D.countTwoOne_append, Nat.add_comm]
    omega
  have hK_rot : circuitOdds (b' ++ a') ≤ 190536 := by
    have : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    omega
  exact (flat_word_not_dvd_defectZ_le_190536 hfw_rot hb_rot hlt_rot hK_rot).1 hdvd_rot

private theorem pow9_lt_three_pow_from_190537 : ∀ m : ℕ, (190537 + m) ^ 9 < 3 ^ (537 + m) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    have h1 : 190537 < 2 ^ 18 := by decide
    have h2 : 190537 ^ 9 < (2 ^ 18) ^ 9 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : (2 ^ 18) ^ 9 = (2 ^ 3) ^ 54 := by rw [← pow_mul, ← pow_mul]
    have h4 : (2 ^ 3) ^ 54 < (3 ^ 2) ^ 54 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h5 : (3 ^ 2) ^ 54 ≤ 3 ^ 537 := by
      rw [← pow_mul]
      have h108 : 2 * 54 ≤ 537 := by decide
      exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 3) h108
    exact lt_of_lt_of_le (h2.trans (h3 ▸ h4)) h5
  | succ m ih =>
    have h11 : 11 ^ 9 < 3 * 10 ^ 9 := by decide
    have hlin : 10 * (190537 + m + 1) ≤ 11 * (190537 + m) := by omega
    have hpow : (10 * (190537 + m + 1)) ^ 9 ≤ (11 * (190537 + m)) ^ 9 :=
      Nat.pow_le_pow_left hlin 9
    rw [mul_pow, mul_pow] at hpow
    have hstep : 10 ^ 9 * (190537 + m + 1) ^ 9 < 10 ^ 9 * (3 * (190537 + m) ^ 9) := by
      have hpos : 0 < (190537 + m) ^ 9 := by positivity
      calc 10 ^ 9 * (190537 + m + 1) ^ 9 ≤ 11 ^ 9 * (190537 + m) ^ 9 := hpow
        _ < (3 * 10 ^ 9) * (190537 + m) ^ 9 := Nat.mul_lt_mul_of_pos_right h11 hpos
        _ = 10 ^ 9 * (3 * (190537 + m) ^ 9) := by ring
    have hnext : (190537 + m + 1) ^ 9 < 3 * (190537 + m) ^ 9 := Nat.lt_of_mul_lt_mul_left hstep
    calc (190537 + (m + 1)) ^ 9 = (190537 + m + 1) ^ 9 := by rw [Nat.add_assoc]
      _ < 3 * (190537 + m) ^ 9 := hnext
      _ < 3 * 3 ^ (537 + m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (537 + (m + 1)) := by rw [show 537 + (m + 1) = (537 + m) + 1 by omega, pow_succ']

/-- **Pillar 2b Flagship — Unconditional Global Denominator Floor (`3^190000 < cutDen w` & `2^301000 < cutDen w`):**
Upgrades Wave 16B's `3^79200` / `2^125000` by `2.40×` via `unconditional_min_odds_ge_190537` + T13 Padé. -/
theorem unconditional_cycle_cutDen_gt_pow_190000 {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    3 ^ 190000 < cutDen w ∧ 2 ^ 301000 < cutDen w := by
  have hK := unconditional_min_odds_ge_190537 hp hne hx
  have hlt := closed_path_sign hp hne
  have hpade := three_pow_le_pow9_mul_cutDen (by omega) hlt
  obtain ⟨m, hm⟩ : ∃ m, circuitOdds w = 190537 + m := ⟨circuitOdds w - 190537, by omega⟩
  have h9 := pow9_lt_three_pow_from_190537 m
  have hmul : circuitOdds w ^ 9 * 3 ^ 190000 < circuitOdds w ^ 9 * cutDen w := by
    calc circuitOdds w ^ 9 * 3 ^ 190000
        = (190537 + m) ^ 9 * 3 ^ 190000 := by rw [hm]
      _ < 3 ^ (537 + m) * 3 ^ 190000 := Nat.mul_lt_mul_of_pos_right h9 (by positivity)
      _ = 3 ^ (190537 + m) := by rw [← pow_add]; congr 1; omega
      _ = 3 ^ circuitOdds w := by rw [hm]
      _ ≤ circuitOdds w ^ 9 * cutDen w := hpade
  have h3gt : 3 ^ 190000 < cutDen w := Nat.lt_of_mul_lt_mul_left hmul
  -- 2^84 < 3^53, so 2^301056 = (2^84)^3584 < (3^53)^3584 = 3^189952 ≤ 3^190000
  have h2_301056 : 2 ^ 301056 < 3 ^ 189952 :=
    (p16b% nat_pow_lt_pow_mul) 2 3 84 53 3584 301056 189952 (by decide) (by decide) (by decide) (by decide)
  have h2_mono : 2 ^ 301000 ≤ 2 ^ 301056 := pow_le_pow_right₀ (by decide) (by decide)
  have h3_mono : 3 ^ 189952 ≤ 3 ^ 190000 := pow_le_pow_right₀ (by decide) (by decide)
  exact ⟨h3gt, lt_of_le_of_lt h2_mono (lt_of_lt_of_le h2_301056 (h3_mono.trans h3gt.le))⟩

/-- **Upgraded Bounded-Det All-`K` Unconditional Christoffel Exclusion (`≤ 3^190000`):** -/
theorem christoffel_bounded_det_no_cycle_190000 {u₀ v₀ a b : List Circuit} {r x : ℕ}
    (hu₀ : ValidWord u₀) (hv₀ : ValidWord v₀) (hne_u : u₀ ≠ []) (_hne_v : v₀ ≠ [])
    (hdet_ne : cocycleDet u₀ v₀ ≠ 0)
    (hdet_le : oddCoprime3 (cocycleDet u₀ v₀).natAbs ≤ 3 ^ 190000)
    (hr : 1 ≤ r) (hw : IsChristoffelWord u₀ v₀ (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  obtain ⟨u, v, huv, heq⟩ := hw
  have hvalid_ab : ValidWord (a ++ b) := heq ▸ (p16b% validWord_of_standardPair) hu₀ hv₀ huv
  have hvalid_ba : ValidWord (b ++ a) := by
    intro c hc; exact hvalid_ab c (by simp only [List.mem_append] at hc ⊢; exact hc.symm)
  have hmem := (p16b% standardPair_mem_subset) huv
  have hne_u' : u ≠ [] := by
    cases hu_eq : u₀ with
    | nil => exact absurd hu_eq hne_u
    | cons c _ =>
      intro hnil
      have hc : c ∈ u := hmem.1 c (by rw [hu_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hne_ab : a ++ b ≠ [] := by
    intro hnil; rw [hnil] at heq
    exact hne_u' (List.append_eq_nil_iff.mp heq.symm).1
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
    rw [hnil] at this; exact hne_ab (List.eq_nil_of_length_eq_zero this.symm)
  have ⟨hK_ab, hS_ab⟩ := (p16b% odds_steps_pos_of_valid_ne) hvalid_ab hne_ab
  obtain ⟨hlt_ba, hdvd_ba, ⟨y, hpy⟩⟩ := power_cycle_descends hr hvalid_ba hne_ba hp
  have hy_ne : y ≠ 1 := (p16b% nontrivial_of_standardPair_det_ne_zero) huv heq.symm hdet_ne hpy
  have hlt_ab : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b) := by
    rwa [circuitOdds_rotate, circuitSteps_rotate] at hlt_ba
  rw [cutDen_rotate a b] at hdvd_ba
  have hdvd_det := standardPair_gcd_divides_det huv heq.symm (by omega) (by omega) hlt_ab
    (cutDen (a ++ b)) (dvd_refl _) hdvd_ba
  have hpos_odd : 0 < oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    oddCoprime3_pos_of_pos (Int.natAbs_pos.mpr hdet_ne)
  have hD_le : cutDen (a ++ b) ≤ oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    Nat.le_of_dvd hpos_odd hdvd_det
  have hD_gt := (unconditional_cycle_cutDen_gt_pow_190000 hpy hne_ba hy_ne).1
  rw [cutDen_rotate a b] at hD_gt
  exact absurd (hD_le.trans hdet_le) (not_le.mpr hD_gt)

/-- **Pillar 2b Flagship — ALL Distinct Valid Circuit Pairs up to `72,000` Excluded for ALL `K`:**
Upgrades Wave 16B's `≤ 30,000` by `2.40×` to `≤ 72,000` (100% unconditional, all Christoffel words,
rotations, and periodic powers for all `K` to `∞`). -/
theorem christoffel_all_circuit_pairs_le_72000_no_cycle {c₁ c₂ : Circuit}
    (hc1 : 1 ≤ c₁.rise ∧ 1 ≤ c₁.fall) (hc2 : 1 ≤ c₂.rise ∧ 1 ≤ c₂.fall)
    (hne : c₁ ≠ c₂)
    (hb1 : c₁.rise ≤ 72000 ∧ c₁.fall ≤ 72000) (hb2 : c₂.rise ≤ 72000 ∧ c₂.fall ≤ 72000)
    {a b : List Circuit} {r x : ℕ} (hr : 1 ≤ r)
    (hw : IsChristoffelWord [c₁] [c₂] (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  have hdet_ne : cocycleDet [c₁] [c₂] ≠ 0 := by
    intro h0; exact hne ((cocycleDet_zero_iff hc1 hc2).mp h0)
  have h3_72000 : 3 ^ 72000 ≤ 2 ^ 144000 :=
    (p16b% nat_pow_le_pow_mul) 3 2 2 72000 144000 (by decide) (by decide)
  have hF_le : ∀ c : Circuit, c.rise ≤ 72000 → c.fall ≤ 72000 →
      (Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum [c] : ℤ).natAbs ≤ 2 ^ 144000 := by
    rintro ⟨k, l⟩ hr' hf'
    simp only at hr' hf'
    simp only [Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum, circuitOdds,
      List.map_nil, List.sum_nil, pow_zero, one_mul, mul_zero, add_zero, Int.natAbs_natCast]
    have hkl : k + l ≤ 144000 := Nat.add_le_add hr' hf'
    calc 2 ^ k * (2 ^ l - 1) ≤ 2 ^ k * 2 ^ l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (k + l) := (pow_add 2 k l).symm
      _ ≤ 2 ^ 144000 := pow_le_pow_right₀ (by decide) hkl
  have hD_le : ∀ c : Circuit, c.rise ≤ 72000 → c.fall ≤ 72000 →
      (cutDenZ [c]).natAbs ≤ 2 ^ 144000 := by
    rintro ⟨k, l⟩ hr' hf'
    simp only at hr' hf'
    unfold cutDenZ
    simp only [steps_singleton, odds_singleton]
    have hkl : k + l ≤ 144000 := Nat.add_le_add hr' hf'
    have h2 : 2 ^ (k + l) ≤ 2 ^ 144000 := pow_le_pow_right₀ (by decide) hkl
    have h3 : 3 ^ k ≤ 2 ^ 144000 := (pow_le_pow_right₀ (by decide) hr').trans h3_72000
    have hcast : ((2 ^ (k + l) : ℕ) : ℤ) - ((3 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ (k + l) - 3 ^ k := by
      push_cast; rfl
    rw [← hcast]
    exact (p16b% natAbs_sub_le_of_le) h2 h3
  have hdet_natAbs : (cocycleDet [c₁] [c₂]).natAbs ≤ 2 ^ 288001 := by
    rw [cocycleDet_eq_fallSum_det]
    have htri := Int.natAbs_sub_le
      ((Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum [c₁] : ℤ) * cutDenZ [c₂])
      ((Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum [c₂] : ℤ) * cutDenZ [c₁])
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have h1 := Nat.mul_le_mul (hF_le c₁ hb1.1 hb1.2) (hD_le c₂ hb2.1 hb2.2)
    have h2 := Nat.mul_le_mul (hF_le c₂ hb2.1 hb2.2) (hD_le c₁ hb1.1 hb1.2)
    have hsum := Nat.add_le_add h1 h2
    exact htri.trans (hsum.trans_eq ((p16b% two_pow_sq_add_sq) 144000 288001 (by decide)))
  have h2_288001 : 2 ^ 288001 ≤ 3 ^ 190000 := by
    have h1 : 2 ^ 288001 ≤ 2 ^ 301056 := pow_le_pow_right₀ (by decide) (by decide)
    have h2 : 2 ^ 301056 < 3 ^ 189952 :=
      (p16b% nat_pow_lt_pow_mul) 2 3 84 53 3584 301056 189952 (by decide) (by decide) (by decide) (by decide)
    have h3 : 3 ^ 189952 ≤ 3 ^ 190000 := pow_le_pow_right₀ (by decide) (by decide)
    exact h1.trans (h2.le.trans h3)
  have hdet_le : oddCoprime3 (cocycleDet [c₁] [c₂]).natAbs ≤ 3 ^ 190000 :=
    (oddCoprime3_le _).trans (hdet_natAbs.trans h2_288001)
  exact christoffel_bounded_det_no_cycle_190000
    (fun c hc => by simp at hc; rw [hc]; exact hc1)
    (fun c hc => by simp at hc; rw [hc]; exact hc2)
    (by simp) (by simp) hdet_ne hdet_le hr hw hp

end Pillar2FlatChristoffel

/-! ## Section 4: Pillar 3 — Exact Classification & Pinning of `m = 73` Circuits -/

section Pillar3SeventyThree

set_option quotPrecheck false

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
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
local elab "p13% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
      (`Collatz.Wave13A ++ n.getId.eraseMacroScopes))
local elab "p14% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo
      (`Collatz.Wave14A ++ n.getId.eraseMacroScopes))

local notation "Open₁₇" => (p5% OpenBudget)
local notation "High₁₇" => (p5% highCount)

private theorem t70 : Open₁₇ 84 70 (384768080 + effectiveRiseBudget 8 225089410) := by
  intro x y cs p cap len
  exact (p13% to62) (m := 8) (fun pp sm sz =>
    open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm)) p cap (by omega)

/-- Reciprocal sum in units of `2^-49` above `6,000,000,000`, with eight bands (`ceil(2^49 / 6B) = 93,825`). -/
private theorem eightBands6B (vs : List ℕ) (floor : ∀ v ∈ vs, 6000000000 ≤ v) :
    (vs.map (fun v : ℕ => 1 / (v : ℝ))).sum * 2 ^ 49 +
    61057 * (High₁₇ (2 ^ 34) vs : ℝ) + 16384 * (High₁₇ (2 ^ 35) vs : ℝ) + 8192 * (High₁₇ (2 ^ 36) vs : ℝ) +
    6144 * (High₁₇ (2 ^ 38) vs : ℝ) + 1920 * (High₁₇ (2 ^ 42) vs : ℝ) + 127 * (High₁₇ (2 ^ 49) vs : ℝ) +
    (1 / 2) * (High₁₇ (2 ^ 84) vs : ℝ) ≤ 93825 * (vs.length : ℝ) := by
  induction vs with
  | nil => simp [(p14% highNil14)]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, (p14% highCons14)]
    by_cases g6 : 2 ^ 84 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have g4 : 2 ^ 42 ≤ v := by omega
      have g5 : 2 ^ 49 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 84) (by exact_mod_cast g6 : (2 : ℝ) ^ 84 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_left g5, ite_eq_left g6, Nat.cast_add, Nat.cast_one]
      linarith only [tail, step]
    by_cases g5 : 2 ^ 49 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have g4 : 2 ^ 42 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 49) (by exact_mod_cast g5 : (2 : ℝ) ^ 49 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_left g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g4 : 2 ^ 42 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 42) (by exact_mod_cast g4 : (2 : ℝ) ^ 42 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g3 : 2 ^ 38 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 38) (by exact_mod_cast g3 : (2 : ℝ) ^ 38 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g2 : 2 ^ 36 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 36) (by exact_mod_cast g2 : (2 : ℝ) ^ 36 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g1 : 2 ^ 35 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 35) (by exact_mod_cast g1 : (2 : ℝ) ^ 35 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g0 : 2 ^ 34 ≤ v
    · have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 34) (by exact_mod_cast g0 : (2 : ℝ) ^ 34 ≤ v)
      simp only [ite_eq_left g0, ite_eq_right g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6000000000)
      (by exact_mod_cast base : (6000000000 : ℝ) ≤ v)
    simp only [ite_eq_right g0, ite_eq_right g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
      ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_zero]
    linarith only [tail, step]

/-- **Pillar 3 — Generalized Convergent Lattice Classification (`< 5 · logGap`):**
Below `6,586,818,670`, a positive `logGap S K < 5 · logGap 630138897 397573379` forces `(S, K)`
to be one of the first FOUR multiples (`1×, 2×, 3×, 4×`) of `(630138897, 397573379)`. -/
theorem exponent_pair_classification_5 {S K : ℕ} (hK : 0 < K) (hlt : K < 6586818670)
    (pos : 0 < logGap S K) (small : logGap S K < 5 * logGap 630138897 397573379) :
    (S = 630138897 ∧ K = 397573379) ∨ (S = 1260277794 ∧ K = 795146758) ∨
      (S = 1890416691 ∧ K = 1192720137) ∨ (S = 2520555588 ∧ K = 1590293516) := by
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = (S : ℤ) * 6189245291 - (K : ℤ) * 9809721694 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (K : ℤ) * 630138897 - (S : ℤ) * 397573379 := ⟨_, rfl⟩
  have hS : (S : ℤ) = A * 630138897 + B * 9809721694 := by rw [hA, hB]; ring
  have hK' : (K : ℤ) = A * 397573379 + B * 6189245291 := by rw [hA, hB]; ring
  have hSr : (S : ℝ) = (A : ℝ) * 630138897 + (B : ℝ) * 9809721694 := by exact_mod_cast hS
  have hKr : (K : ℝ) = (A : ℝ) * 397573379 + (B : ℝ) * 6189245291 := by exact_mod_cast hK'
  have gpos : 0 < (630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3 := by linarith only [l, u, a, b]
  have lpos : 0 < (6189245291 : ℝ) * Real.log 3 - 9809721694 * Real.log 2 := by linarith only [l, u, a, b]
  have key : logGap S K = (A : ℝ) * ((630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3) -
      (B : ℝ) * ((6189245291 : ℝ) * Real.log 3 - 9809721694 * Real.log 2) := by
    rw [logGap, hSr, hKr]; ring
  have gval : logGap 630138897 397573379 = (630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3 := by
    norm_num only [logGap, Nat.cast_ofNat]
  rw [gval] at small
  rw [key] at pos small
  have kpos : (0 : ℤ) < K := by exact_mod_cast hK
  have klt : (K : ℤ) < 6586818670 := by exact_mod_cast hlt
  rcases lt_trichotomy B 0 with hb | hb | hb
  · exfalso
    have hA16 : (16 : ℤ) ≤ A := by omega
    have h1 : (16 : ℝ) ≤ A := by exact_mod_cast hA16
    have h2 : (B : ℝ) ≤ 0 := by exact_mod_cast hb.le
    have t1 := mul_le_mul_of_nonneg_right h1 gpos.le
    have t2 := mul_nonneg (neg_nonneg.mpr h2) lpos.le
    linarith only [t1, t2, small, gpos]
  · subst hb
    simp only [Int.cast_zero, zero_mul, sub_zero] at pos small
    have hApos : (0 : ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp pos
    have hAlt : (A : ℝ) < 5 := lt_of_mul_lt_mul_right small gpos.le
    have i1 : (0 : ℤ) < A := by exact_mod_cast hApos
    have i2 : A < (5 : ℤ) := by exact_mod_cast hAlt
    clear hA hB hSr hKr key pos small
    simp only [zero_mul, add_zero] at hS hK'
    interval_cases A
    · left; constructor <;> omega
    · right; left; constructor <;> omega
    · right; right; left; constructor <;> omega
    · right; right; right; constructor <;> omega
  · exfalso
    have h2 : (0 : ℝ) < B := by exact_mod_cast hb
    have t2 := mul_pos h2 lpos
    have hApos : (0 : ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp (by linarith only [t2, pos])
    have i1 : (0 : ℤ) < A := by exact_mod_cast hApos
    omega

/-- The `397,573,379 ≤ K` gate at size `73`, unlocked by our new `6,000,000,000` universal floor. -/
private theorem gateway73 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (lo : 73 ≤ cs.length) (size : cs.length ≤ 73)
    (floor : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v) :
    397573379 ≤ circuitOdds cs := by
  have nx : x ≠ 1 := by
    have mem : x ∈ circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length : ℝ) ≤ 73 := by exact_mod_cast size
  have five : ∀ j, Open₁₇ 36 (j + 55) (30602450 + effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r := 5) (B := 36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : (p8% LinearArc) 36 55 1700000 :=
    (p8% extendLinear) (k := 51) (E := 820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : (p8% LinearArc) 36 54 1000000 :=
    (p8% extendLinear) (k := 51) (E := 820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : (p8% LinearArc) 36 57 1700000 :=
    (p8% extendLinear) (k := 55) (E := 1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₁₇ 36 (j + 57) (57002450 + effectiveRiseBudget j 33354000) := by
    intro u v ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m := j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : (p8% LinearArc) 36 58 1700000 :=
    (p8% extendLinear) (k := 57) (E := 1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : (p8% LinearArc) 36 59 1750000 :=
    (p8% extendLinear) (k := 58) (E := 1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 49) p ne (by omega)
      (by omega : cs.length * 36 + 49 * 219000 < _) (by omega) (by decide) (by decide)
      (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 54) p ne (by omega)
      (by omega : cs.length * 36 + 54 * 1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 59) p ne (by omega)
      (by omega : cs.length * 36 + 59 * 1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  by_contra! small
  have hu := (p8% countCompleted) (B := 49) (h := 55) p ne (by omega)
    (by omega : cs.length * 49 + 55 * 3120000 < _) (by omega) (by decide) (by decide)
    (fun q l n b => (p8% linear49a) q l n b)
  have o62 : Open₁₇ 36 62 (13200 + 80618458) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t56) q l n) q l (by omega)
  have o63 : Open₁₇ 36 63 (13200 + 127780337) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t57) q l n) q l (by omega)
  have o64 : Open₁₇ 36 64 (13200 + 133532421) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p14% t58) q l n) q l (by omega)
  have ht := (p8% countCompletedCapped) (B := 36) (h := 64) (E := 2686344) p ne (by omega)
    (by omega : cs.length * 36 + 64 * 2686344 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
      intro u v ds q low nz len
      by_cases s : ds.length ≤ 51
      · have old := (p7% excursion36_51) q low nz s; omega
      by_cases before : ds.length ≤ 62
      · have cost := o62 q low before; omega
      by_cases prev : ds.length ≤ 63
      · have cost := o63 q low prev; omega
      have cost := o64 q low len; omega)
  have med : (65 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (56 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast hu
  have mix := (p7% twiceDiscounted) (T := 2 ^ 36) (U := 2 ^ 49) (by decide) (by decide) (by decide) _ floor
  rw [(p5% valley_len)] at mix
  apply small.not_ge
  apply (p7% cut397573379) hk pos
  apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
  norm_num only [Nat.reducePow] at med top
  norm_num
  linarith only [med, top, sz]

/-- General valley counting helper at size `73` (`397,573,379 ≤ K`). -/
private theorem count73_base {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (long : h + 1 ≤ cs.length)
    (four : 397573379 ≤ circuitOdds cs) (floor : ∀ v ∈ circuitValleys x cs, 4 ≤ v)
    (b : B ≤ 49) (b34 : 34 ≤ B) (lo : 65 ≤ h) (hi : h ≤ 70) (elo : 5000000 ≤ E) (ehi : E ≤ 7000000)
    (pay : 384814047 ≤ h * E) (ep : h * E ≤ 397569000)
    (mid : Open₁₇ B (h - 2) (13200 + 224032247)) (pre : Open₁₇ B (h - 1) (13200 + 355091194))
    (top : Open₁₇ B h (13200 + 384768080)) (big : Open₁₇ B (h + 1) (13200 + 609857490)) :
    h + 1 ≤ High₁₇ (2 ^ B) (circuitValleys x cs) := by
  by_cases sm : 3 * circuitOdds cs ≤ 4 * 553000000
  · have charge : cs.length * B + h * E < circuitOdds cs := by
      have q := Nat.mul_le_mul size b; omega
    apply (p8% countCompletedCapped) (h := h) (E := E) p ne long charge
      ((p8% closedFallsAtFour) p ne floor sm) b
    intro u v ds q low nz len
    have rate := Nat.mul_le_mul_left ds.length elo
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases before : ds.length ≤ h - 2
    · have cost := mid q low before; omega
    by_cases prev : ds.length ≤ h - 1
    · have cost := pre q low prev
      have el : ds.length = h - 1 := by omega
      have e1 : (h - 1) * E + E = h * E := by
        obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
        simp [Nat.succ_mul]
      rw [el]; omega
    have cost := top q low len
    have el : ds.length = h := by omega
    rw [el]; omega
  · have charge : cs.length * B + h * 10000000 < circuitOdds cs := by
      have q := Nat.mul_le_mul size b; omega
    apply (p7% countHigh) (B := B) (h := h) (E := 10000000) p long charge
    intro u v ds q low nz len
    by_cases one : ds.length ≤ 1
    · have cost := (p5% tail_budget) B 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases before : ds.length ≤ h
    · have cost := top q low before; omega
    have cost := big q low len; omega

/-- Seven valley counts at `m = 73` (`397,573,379 ≤ K`): at least `71, 70, 69, 68, 67, 66, 62` valleys
lie at or above `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84` (caps `≤ 2, 3, 4, 5, 6, 7, 11`). -/
private theorem counts73 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 73 ≤ cs.length) (size : cs.length ≤ 73) (four : 397573379 ≤ circuitOdds cs)
    (floor : ∀ v ∈ circuitValleys x cs, 4 ≤ v) :
    71 ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) ∧ 70 ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) ∧
    69 ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) ∧ 68 ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) ∧
    67 ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) ∧ 66 ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) ∧
    62 ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by
  obtain ⟨m34, q34, t34, g34, _⟩ := (p14% budgets72) (B := 34) (n := 8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨m35, q35, t35, g35, _⟩ := (p14% budgets72) (B := 35) (n := 7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36, q36, t36', g36, _⟩ := (p14% budgets72) (B := 36) (n := 6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38, q38, t38, g38, _⟩ := (p14% budgets72) (B := 38) (n := 5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42, q42, t42, g42, _⟩ := (p14% budgets72) (B := 42) (n := 4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49, q49, t49, g49, _⟩ := (p14% budgets72) (B := 49) (n := 3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have c34 := count73_base (B := 34) (h := 70) (E := 5600000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m34 q l n) (fun q l n => q34 q l n) (fun q l n => t34 q l n) (fun q l n => g34 q l n)
  have c35 := count73_base (B := 35) (h := 69) (E := 5761000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m35 q l n) (fun q l n => q35 q l n) (fun q l n => t35 q l n) (fun q l n => g35 q l n)
  have c36 := count73_base (B := 36) (h := 68) (E := 5846000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36' q l n) (fun q l n => g36 q l n)
  have c38 := count73_base (B := 38) (h := 67) (E := 5933000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n) (fun q l n => g38 q l n)
  have c42 := count73_base (B := 42) (h := 66) (E := 6023000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n) (fun q l n => g42 q l n)
  have c49 := count73_base (B := 49) (h := 65) (E := 6116000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m49 q l n) (fun q l n => q49 q l n) (fun q l n => t49 q l n) (fun q l n => g49 q l n)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 61) (E := 6517495) p (by omega)
    (by omega : cs.length * 84 + 61 * 6517495 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      by_cases s60 : ds.length ≤ 60
      · have cost := (p13% t60) q low s60; omega
      by_cases s61 : ds.length ≤ 61
      · have cost := (p13% t61) q low s61; omega
      have cost := (p13% t62) q low len; omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Sharper valley counts at `m = 73` for the double convergent `(795146758, 1260277794)`:
since `S - K = 465,131,036 ≤ 553,000,000`, `countCompletedCapped` applies with `h = n + 63`
and recovers the EXACT Wave-14A / Wave-17B caps `≤ (1, 2, 3, 4, 5, 6, 10)` (`72, 71, 70, 69, 68, 67, 63`)! -/
private theorem counts73_double {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 73 ≤ cs.length) (size : cs.length ≤ 73)
    (hK2 : circuitOdds cs = 795146758) (hS2 : circuitSteps cs = 1260277794) :
    72 ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) ∧ 71 ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) ∧
    70 ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) ∧ 69 ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) ∧
    68 ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) ∧ 67 ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) ∧
    63 ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by
  have hfalls : (p8% BoundedFalls) cs := by
    have hsplit : circuitSteps cs = circuitOdds cs + (cs.map Circuit.fall).sum :=
      (p14% steps_split) cs
    intro c hc
    have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := Circuit.fall) hc)
    omega
  have stepCap : ∀ (B n C : ℕ) (b : B ≤ 49) (hn3 : 3 ≤ n) (hn : n ≤ 8) (hc : C ≤ 3400)
      (pre : (p8% PrefixCap) B n C) (h : ℕ) (hh : h = n + 63) (hle : h + 1 ≤ cs.length),
      h + 1 ≤ High₁₇ (2 ^ B) (circuitValleys x cs) := by
    intro B n C b hn3 hn hc pre h hh hle
    obtain ⟨m60, _, _, g63, _⟩ := (p14% budgets72) b hn hc pre
    have hcharge : cs.length * B + h * 11100000 < circuitOdds cs := by
      have q1 := Nat.mul_le_mul size b; omega
    apply (p8% countCompletedCapped) (B := B) (h := h) (E := 11100000) p ne hle hcharge hfalls b
    intro u v ds q low nz len
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases s60 : ds.length ≤ n + 60
    · have cost := m60 q low s60; omega
    have cost := g63 q low (by omega)
    omega
  have c34 := stepCap 34 8 3400 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow8) q l n) 71 rfl (by omega)
  have c35 := stepCap 35 7 150 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow7) q l n) 70 rfl (by omega)
  have c36 := stepCap 36 6 135 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow6) q l n) 69 rfl (by omega)
  have c38 := stepCap 38 5 122 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow5) q l n) 68 rfl (by omega)
  have c42 := stepCap 42 4 108 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow4) q l n) 67 rfl (by omega)
  have c49 := stepCap 49 3 92 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow3) q l n) 66 rfl (by omega)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 62) (E := 12800000) p (by omega)
    (by omega : cs.length * 84 + 62 * 12800000 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      by_cases s60 : ds.length ≤ 60
      · have cost := (p13% t60) q low s60; omega
      have cost := (p13% t63) q low (by omega); omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Sharper valley counts at `m = 73` for `K ≥ 1,192,720,137` (`A = 3, 4`):
uses `countHigh` with `o64 = 966,629,077 ≤ 66 * 16,700,000` to obtain `(72, 71, 70, 69, 68, 67, 63)`. -/
private theorem counts73_triple {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (lo : 73 ≤ cs.length) (size : cs.length ≤ 73) (hK3 : 1192720137 ≤ circuitOdds cs) :
    72 ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) ∧ 71 ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) ∧
    70 ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) ∧ 69 ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) ∧
    68 ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) ∧ 67 ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) ∧
    63 ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by
  have hcap64 : 13200 + (384768080 + effectiveRiseBudget 2 225089410) ≤ 66 * 16700000 := by
    decide +kernel
  have stepHigh : ∀ (B n C : ℕ) (b : B ≤ 49) (hn3 : 3 ≤ n) (hn : n ≤ 8) (hc : C ≤ 3400)
      (pre : (p8% PrefixCap) B n C) (h : ℕ) (hh : h = n + 63) (hle : h + 1 ≤ cs.length),
      h + 1 ≤ High₁₇ (2 ^ B) (circuitValleys x cs) := by
    intro B n C b hn3 hn hc pre h hh hle
    obtain ⟨_, _, _, g63, o64, _, _⟩ := (p14% budgets72) b hn hc pre
    have hcharge : cs.length * B + h * 16700000 < circuitOdds cs := by
      have q1 := Nat.mul_le_mul size b; omega
    apply (p7% countHigh) (B := B) (h := h) (E := 16700000) p hle hcharge
    intro u v ds q low nz len
    by_cases one : ds.length ≤ 1
    · have cost := (p5% tail_budget) B 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases s63 : ds.length ≤ n + 63
    · have cost := g63 q low s63; omega
    have cost := o64 q low (by omega)
    have hrate : 66 * 16700000 ≤ (ds.length - 1) * 16700000 := Nat.mul_le_mul_right 16700000 (by omega)
    omega
  have c34 := stepHigh 34 8 3400 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow8) q l n) 71 rfl (by omega)
  have c35 := stepHigh 35 7 150 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow7) q l n) 70 rfl (by omega)
  have c36 := stepHigh 36 6 135 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow6) q l n) 69 rfl (by omega)
  have c38 := stepHigh 38 5 122 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow5) q l n) 68 rfl (by omega)
  have c42 := stepHigh 42 4 108 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow4) q l n) 67 rfl (by omega)
  have c49 := stepHigh 49 3 92 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow3) q l n) 66 rfl (by omega)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 62) (E := 19200000) p (by omega)
    (by omega : cs.length * 84 + 62 * 19200000 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      have cost := (p13% t63) q low (by omega); omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Closing argument above a 49-bit floor at size `73`. -/
private theorem finish73 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (floor : ∀ v ∈ circuitValleys x cs, 2 ^ 49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a, b, c, d⟩ := (p7% growthLogs)
  have high : 10 ^ 12 < circuitOdds cs := by
    apply linear_gap_cutoff (p := 1193652440098) (q := 753110839881) (by decide) hk pos
      ((p7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a, b, c, d]
    · norm_num; linarith only [a, b, c, d]
  have small : 30602300 + effectiveRiseBudget 23 17909000 < 10 ^ 12 := by decide +kernel
  have f84 := (p5% floorOfBudget) p (size.trans (by decide : 73 ≤ 23 + 50)) (small.trans high)
    ((p8% from84) (m := 23) (fun q low len => open_overlap_rise_budget q len ((p5% bits_of_cap) low)))
  have big : 13 * 10 ^ 21 < circuitOdds cs := by
    apply linear_gap_cutoff (p := 12261796429850908150604) (q := 7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a, b, c, d]
    · norm_num; linarith only [a, b, c, d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega

private theorem valleys_append_17d {x y : ℕ} {a : List Circuit} (b : List Circuit)
    (p : CircuitPath x a y) :
    circuitValleys x (a ++ b) = circuitValleys x a ++ circuitValleys y b := by
  induction p with
  | nil => rfl
  | cons f _ ih => simp only [List.cons_append, circuitValleys, f.next_eq, ih]

/-- Kills the `A = 2` double-convergent case `(795146758, 1260277794)` at `m = 73` directly
via Wave 17B's `corridor_residual_5B_to_2_35` (`CorridorEmpty 5000000000 (2^35)`), because
`counts73_double` gives the EXACT Wave 17B caps `(1, 2, 3, 4, 5, 6, 10)` (`allow 1023`) and
forces the minimal valley below `2^35`! -/
private theorem kill_double_73 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 73 ≤ cs.length) (size : cs.length ≤ 73)
    (floor : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v)
    (hK : circuitOdds cs = 795146758) (hS : circuitSteps cs = 1260277794) : False := by
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := counts73_double p ne lo size hK hS
  have vl := (p5% valley_len) x cs
  have len73 : cs.length = 73 := by omega
  -- First, there must exist a valley < 2^35 (otherwise sum(1/v)*2^49 ≤ 59555 < 119169 = 2*logGap*2^49)
  have hlow35 : ∃ v ∈ circuitValleys x cs, v < 2 ^ 35 := by
    by_contra! all35
    have e34 := (p14% highAll14) (fun v hv => (by decide : 2 ^ 34 ≤ 2 ^ 35).trans (all35 v hv))
    have e35 := (p14% highAll14) all35
    rw [vl] at e34 e35
    have h34 : (High₁₇ (2 ^ 34) (circuitValleys x cs) : ℝ) = 73 := by exact_mod_cast e34.trans len73
    have h35 : (High₁₇ (2 ^ 35) (circuitValleys x cs) : ℝ) = 73 := by exact_mod_cast e35.trans len73
    have r36 : (70 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast c36
    have r38 : (69 : ℝ) ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast c38
    have r42 : (68 : ℝ) ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast c42
    have r49 : (67 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast c49
    have r84 : (63 : ℝ) ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast c84
    have lr : (cs.length : ℝ) = 73 := by exact_mod_cast len73
    have mix := eightBands6B _ floor
    rw [vl] at mix
    have gapSum := individual_reciprocal_gap p ne
    obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
    rw [hS, hK] at gapSum
    norm_num only [logGap, Nat.cast_ofNat] at gapSum
    norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix h34 h35 r36 r38 r42 r49 r84
    linarith only [mix, h34, h35, r36, r38, r42, r49, r84, lr, gapSum, l, u, a, b]
  -- Pick the minimal valley n of cs
  classical
  have ex : ∃ v, v ∈ circuitValleys x cs := by
    cases cs with
    | nil => exact absurd rfl ne
    | cons _ _ => exact ⟨x, by simp [circuitValleys]⟩
  let n := Nat.find ex
  have hn_mem : n ∈ circuitValleys x cs := Nat.find_spec ex
  have hn_min : ∀ v ∈ circuitValleys x cs, n ≤ v := fun v hv => Nat.find_min' ex hv
  have hn_lo : 5000000000 ≤ n := (by decide : 5000000000 ≤ 6000000000).trans (floor n hn_mem)
  obtain ⟨v0, hv0_mem, hv0_lt⟩ := hlow35
  have hn_hi : n < 2 ^ 35 := lt_of_le_of_lt (hn_min v0 hv0_mem) hv0_lt
  -- Rotate the cycle to start at n
  obtain ⟨a, b, rfl, ha, hb⟩ := (p5% rotateAt) p hn_mem
  have q := (p5% joinPath) hb ha
  have hodd : n % 2 = 1 := by
    have hne' : b ++ a ≠ [] := by
      intro h
      have hlen_ba : (b ++ a).length = 0 := by rw [h]; rfl
      have hlen_eq : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
      omega
    cases hba : b ++ a with
    | nil => exact absurd hba hne'
    | cons c rest =>
      rw [hba] at q
      cases q with
      | cons f _ =>
        obtain ⟨k, hk, _, hx', _, _⟩ := f
        obtain ⟨k', hk'⟩ : ∃ k', c.rise = k' + 1 := ⟨c.rise - 1, by omega⟩
        rw [hk', pow_succ] at hx'
        have h2 : (n + 1) % 2 = 0 := by rw [hx', Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
        have : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        omega
  have hval_perm : (circuitValleys n (b ++ a)).Perm (circuitValleys x (a ++ b)) := by
    rw [valleys_append_17d a hb, valleys_append_17d b ha]
    exact List.perm_append_comm
  have hmin_rot : ∀ v ∈ circuitValleys n (b ++ a), n ≤ v :=
    fun v hv => hn_min v (hval_perm.subset hv)
  have hlen_rot : 72 ≤ (b ++ a).length := by simp [Nat.add_comm] at len73 ⊢; omega
  have hcnt : ∀ i, i < 7 →
      (circuitValleys n (b ++ a)).countP (fun v => decide (v < Collatz.Wave16A.thr i)) ≤
        Collatz.Wave16A.allow 1023 i := by
    intro i hi
    rw [hval_perm.countP_eq]
    have e34 := (p14% high_add_countP) (2 ^ 34) (circuitValleys x (a ++ b))
    have e35 := (p14% high_add_countP) (2 ^ 35) (circuitValleys x (a ++ b))
    have e36 := (p14% high_add_countP) (2 ^ 36) (circuitValleys x (a ++ b))
    have e38 := (p14% high_add_countP) (2 ^ 38) (circuitValleys x (a ++ b))
    have e42 := (p14% high_add_countP) (2 ^ 42) (circuitValleys x (a ++ b))
    have e49 := (p14% high_add_countP) (2 ^ 49) (circuitValleys x (a ++ b))
    have e84 := (p14% high_add_countP) (2 ^ 84) (circuitValleys x (a ++ b))
    have ha0 : Collatz.Wave16A.allow 1023 0 = 1 := by decide
    have ha1 : Collatz.Wave16A.allow 1023 1 = 2 := by decide
    have ha2 : Collatz.Wave16A.allow 1023 2 = 3 := by decide
    have ha3 : Collatz.Wave16A.allow 1023 3 = 4 := by decide
    have ha4 : Collatz.Wave16A.allow 1023 4 = 5 := by decide
    have ha5 : Collatz.Wave16A.allow 1023 5 = 6 := by decide
    have ha6 : Collatz.Wave16A.allow 1023 6 = 10 := by decide
    interval_cases i
    · rw [ha0]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha1]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha2]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha3]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha4]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha5]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha6]; simp only [Collatz.Wave16A.thr]; omega
  have hFut : Collatz.Wave16A.Fut false n n (Collatz.Wave16A.allow 1023) 72 :=
    ⟨n, ⟨0, by simp, hodd⟩, b ++ a, n, q, hlen_rot, hmin_rot, hcnt⟩
  exact corridor_residual_5B_to_2_35 n hn_lo hn_hi hodd hFut

/-- Core pinning of size-73 cycles above `6,000,000,000`. -/
private theorem pin73 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 73 ≤ cs.length) (size : cs.length ≤ 73)
    (floor : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v) :
    circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897 := by
  have four := gateway73 p ne lo size floor
  have floor4 : ∀ v ∈ circuitValleys x cs, 4 ≤ v :=
    fun v hv => (by decide : 4 ≤ 6000000000).trans (floor v hv)
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := counts73 p ne lo size four floor4
  have r34 : (71 : ℝ) ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) := by exact_mod_cast c34
  have r35 : (70 : ℝ) ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) := by exact_mod_cast c35
  have r36 : (69 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (68 : ℝ) ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67 : ℝ) ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62 : ℝ) ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast c84
  have sz : (cs.length : ℝ) ≤ 73 := by exact_mod_cast size
  have mix := eightBands6B _ floor
  rw [(p5% valley_len)] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have gapSum := individual_reciprocal_gap p ne
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  by_cases hbig : 6586818670 ≤ circuitOdds cs
  · exfalso
    -- compactRow5 (B=38, n=5) + t68 (m=6): 5 + 68 = 73!
    obtain ⟨_, _, _, _, _, o38_68, _⟩ := (p14% budgets72) (B := 38) (n := 5) (by decide) (by decide)
      (by decide) (fun q l n => (p9% compactRow5) q l n)
    have f38 := (p5% floorOfBudget) p (size.trans (by decide : 73 ≤ 5 + 68))
      (lt_of_lt_of_le
        (by decide +kernel : 13200 + (384768080 + effectiveRiseBudget 6 225089410) < 6586818670) hbig)
      (fun q l n => o38_68 q l n)
    -- compactRow3 (B=49, n=3) + t63 / t68: h = 70 => 71 ≤ High (2^49) (at most 2 valleys < 2^49)!
    obtain ⟨_, _, _, o49_63, _, o49_68, _⟩ := (p14% budgets72) (B := 49) (n := 3) (by decide) (by decide)
      (by decide) (fun q l n => (p9% compactRow3) q l n)
    have h49_71 : 71 ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by
      have hch : cs.length * 49 + 70 * 93000000 < circuitOdds cs := by omega
      apply (p7% countHigh) (B := 49) (h := 70) (E := 93000000) p (by omega) hch
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · exact ((p5% tail_budget) 49 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one).trans
          (Nat.le_add_right _ _)
      by_cases s : ds.length ≤ 54
      · exact ((p7% excursion49_54) q low nz s).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide : 3120000 ≤ 93000000)) _)
      by_cases s66 : ds.length ≤ 66
      · have cost := o49_63 q low (by omega)
        have hcap : 13200 + (384768080 + effectiveRiseBudget 1 225089410) ≤ 49 + 54 * 93000000 := by
          decide +kernel
        have hrate : 54 * 93000000 ≤ (ds.length - 1) * 93000000 := Nat.mul_le_mul_right 93000000 (by omega)
        exact cost.trans (hcap.trans (Nat.add_le_add_left hrate 49))
      have cost := o49_68 q low (by omega)
      have hcap : 13200 + (384768080 + effectiveRiseBudget 6 225089410) ≤ 49 + 66 * 93000000 := by
        decide +kernel
      have hrate : 66 * 93000000 ≤ (ds.length - 1) * 93000000 := Nat.mul_le_mul_right 93000000 (by omega)
      exact cost.trans (hcap.trans (Nat.add_le_add_left hrate 49))
    have r49_71 : (71 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast h49_71
    have mix2 := (p5% reciprocal_by_count) (T := 2 ^ 49) (by decide) (by decide) f38
    rw [(p5% valley_len)] at mix2
    obtain ⟨a', b', c', d'⟩ := (p7% growthLogs)
    have high : 4 * 10 ^ 10 < circuitOdds cs := by
      apply linear_gap_cutoff (p := 103768467013) (q := 65470613321) (G := 4167 / 2 ^ 49) (by decide) hk pos
      · apply gapSum.trans_le (mix2.trans ?_)
        norm_num only [Nat.reducePow, Nat.cast_ofNat] at r49_71 ⊢
        linarith only [r49_71, sz]
      · push_cast; linarith only [a', b', c', d']
      · norm_num; linarith only [a', b', c', d']
    have o49_70 : Open₁₇ 49 (3 + 70) (13200 + (384768080 + effectiveRiseBudget 8 225089410)) :=
      (p13% viaPrefix13) (B := 49) (n := 3) (by decide) (by decide) (by decide)
        (fun q l n => (p9% compactRow3) q l n) t70
    apply finish73 p ne size
    exact (p5% floorOfBudget) p (size.trans (by decide : 73 ≤ 3 + 70))
      (lt_trans
        (by decide +kernel : 13200 + (384768080 + effectiveRiseBudget 8 225089410) < 4 * 10 ^ 10) high)
      (fun q l n => o49_70 q l n)
  · have small : logGap (circuitSteps cs) (circuitOdds cs) < 5 * logGap 630138897 397573379 := by
      apply gapSum.trans_le
      norm_num only [logGap, Nat.cast_ofNat]
      norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix r34 r35 r36 r38 r42 r49 r84
      linarith only [mix, r34, r35, r36, r38, r42, r49, r84, sz, l, u, a, b]
    rcases exponent_pair_classification_5 hk (by omega) pos small with
        ⟨hS, hK⟩ | ⟨hS, hK⟩ | ⟨hS, hK⟩ | ⟨hS, hK⟩
    · exact ⟨hK, hS⟩
    · exact False.elim (kill_double_73 p ne lo size floor hK hS)
    · -- A = 3: K = 1192720137, counts73_triple gives sum(1/v)*2^49 ≤ 153350 < 3*logGap*2^49!
      exfalso
      obtain ⟨d34, d35, d36, d38, d42, d49, d84⟩ := counts73_triple p lo size (by omega)
      have rd34 : (72 : ℝ) ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) := by exact_mod_cast d34
      have rd35 : (71 : ℝ) ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) := by exact_mod_cast d35
      have rd36 : (70 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast d36
      have rd38 : (69 : ℝ) ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast d38
      have rd42 : (68 : ℝ) ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast d42
      have rd49 : (67 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast d49
      have rd84 : (63 : ℝ) ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast d84
      rw [hS, hK] at gapSum
      norm_num only [logGap, Nat.cast_ofNat] at gapSum
      norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix rd34 rd35 rd36 rd38 rd42 rd49 rd84
      linarith only [mix, rd34, rd35, rd36, rd38, rd42, rd49, rd84, sz, gapSum, l, u, a, b]
    · -- A = 4: K = 1590293516, counts73_triple gives sum(1/v)*2^49 ≤ 153350 < 4*logGap*2^49!
      exfalso
      obtain ⟨d34, d35, d36, d38, d42, d49, d84⟩ := counts73_triple p lo size (by omega)
      have rd34 : (72 : ℝ) ≤ High₁₇ (2 ^ 34) (circuitValleys x cs) := by exact_mod_cast d34
      have rd35 : (71 : ℝ) ≤ High₁₇ (2 ^ 35) (circuitValleys x cs) := by exact_mod_cast d35
      have rd36 : (70 : ℝ) ≤ High₁₇ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast d36
      have rd38 : (69 : ℝ) ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast d38
      have rd42 : (68 : ℝ) ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast d42
      have rd49 : (67 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast d49
      have rd84 : (63 : ℝ) ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast d84
      rw [hS, hK] at gapSum
      norm_num only [logGap, Nat.cast_ofNat] at gapSum
      norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix rd34 rd35 rd36 rd38 rd42 rd49 rd84
      linarith only [mix, rd34, rd35, rd36, rd38, rd42, rd49, rd84, sz, gapSum, l, u, a, b]

/-- **Pillar 3 Flagship — Exact Exponent Pinning at `m = 73` Circuits (100% Unconditional):**
Every nontrivial positive closed Collatz path with at most `73` maximal circuits has
EXACTLY `73` circuits, EXACTLY `397,573,379` odd steps, and EXACTLY `630,138,897` halvings.
Every other exponent pair `(K, S)` — including all higher multiples `2×, 3×, 4×` and all
`K ≥ 6,586,818,670` — is unconditionally excluded! -/
theorem seventy_three_exponents_pinned {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    cs.length = 73 ∧ circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897 := by
  have lo : 73 ≤ cs.length := min_nontrivial_cycle_circuits_ge_73 p ne nx
  have floor := universal_min_valley_ge_6B p ne nx
  obtain ⟨hK, hS⟩ := pin73 p ne lo size floor
  exact ⟨by omega, hK, hS⟩

/-- **Pillar 3 Flagship — Exact Valley Profile of Any Surviving `73`-Circuit Cycle:**
All 73 valleys are at least `6,174,023,680` (hence `≥ 6,000,000,000`), and at most
`2, 3, 4, 5, 6, 7, 11` of them lie below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. -/
theorem seventy_three_valley_profile {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    (∀ v ∈ circuitValleys x cs, 6174023680 ≤ v) ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 34)) ≤ 2 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 35)) ≤ 3 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 36)) ≤ 4 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 38)) ≤ 5 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 42)) ≤ 6 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 49)) ≤ 7 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 84)) ≤ 11 := by
  obtain ⟨len, hK, -⟩ := seventy_three_exponents_pinned p ne size nx
  have floor := universal_min_valley_ge_6174023680 p ne nx
  have floor4 : ∀ v ∈ circuitValleys x cs, 4 ≤ v :=
    fun v hv => (by decide : 4 ≤ 6174023680).trans (floor v hv)
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := counts73 p ne (by omega) size (by omega) floor4
  have vl := (p5% valley_len) x cs
  have e34 := (p14% high_add_countP) (2 ^ 34) (circuitValleys x cs)
  have e35 := (p14% high_add_countP) (2 ^ 35) (circuitValleys x cs)
  have e36 := (p14% high_add_countP) (2 ^ 36) (circuitValleys x cs)
  have e38 := (p14% high_add_countP) (2 ^ 38) (circuitValleys x cs)
  have e42 := (p14% high_add_countP) (2 ^ 42) (circuitValleys x cs)
  have e49 := (p14% high_add_countP) (2 ^ 49) (circuitValleys x cs)
  have e84 := (p14% high_add_countP) (2 ^ 84) (circuitValleys x cs)
  refine ⟨floor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Any surviving `73`-circuit cycle needs a valley below `2^36` (`68,719,476,736`):**
If all 73 valleys were at least `2^36`, their reciprocals would sum to at most
`43,140 / 2^49`, strictly below `logGap 630138897 397573379 = 59,584.58… / 2^49`. -/
theorem seventy_three_low_valley {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    ∃ v ∈ circuitValleys x cs, v < 2 ^ 36 := by
  by_contra! all
  obtain ⟨len, hK, hS⟩ := seventy_three_exponents_pinned p ne size nx
  have floor := universal_min_valley_ge_6B p ne nx
  have floor4 : ∀ v ∈ circuitValleys x cs, 4 ≤ v :=
    fun v hv => (by decide : 4 ≤ 6000000000).trans (floor v hv)
  obtain ⟨-, -, -, c38, c42, c49, c84⟩ := counts73 p ne (by omega) size (by omega) floor4
  have e34 := (p14% highAll14) (fun v hv => (by decide : 2 ^ 34 ≤ 2 ^ 36).trans (all v hv))
  have e35 := (p14% highAll14) (fun v hv => (by decide : 2 ^ 35 ≤ 2 ^ 36).trans (all v hv))
  have e36 := (p14% highAll14) all
  rw [(p5% valley_len)] at e34 e35 e36
  have h34 : (High₁₇ (2 ^ 34) (circuitValleys x cs) : ℝ) = 73 := by exact_mod_cast e34.trans len
  have h35 : (High₁₇ (2 ^ 35) (circuitValleys x cs) : ℝ) = 73 := by exact_mod_cast e35.trans len
  have h36 : (High₁₇ (2 ^ 36) (circuitValleys x cs) : ℝ) = 73 := by exact_mod_cast e36.trans len
  have r38 : (68 : ℝ) ≤ High₁₇ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67 : ℝ) ≤ High₁₇ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66 : ℝ) ≤ High₁₇ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62 : ℝ) ≤ High₁₇ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast c84
  have lr : (cs.length : ℝ) = 73 := by exact_mod_cast len
  have mix := eightBands6B _ floor
  rw [(p5% valley_len)] at mix
  have gapSum := individual_reciprocal_gap p ne
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  rw [hS, hK] at gapSum
  norm_num only [logGap, Nat.cast_ofNat] at gapSum
  norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix h34 h35 h36 r38 r42 r49 r84
  linarith only [mix, h34, h35, h36, r38, r42, r49, r84, lr, gapSum, l, u, a, b]

/-- **`73` circuits from a `2^36` valley floor.** -/
theorem seventy_three_of_valley_floor_36
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds ≠ [] → u ≠ 1 →
      ∀ v ∈ circuitValleys u ds, 2 ^ 36 ≤ v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 73) : x = 1 := by
  by_contra nx
  obtain ⟨v, hv, lt⟩ := seventy_three_low_valley p ne size nx
  exact absurd (floor p ne nx v hv) (by omega)

/-- **`73` circuits from the single stubborn determinant `2^630138897 - 3^397573379`.** -/
theorem seventy_three_of_stubborn_cut
    (stub : ∀ w : List Circuit, ValidWord w → w.length = 73 → circuitOdds w = 397573379 →
      circuitSteps w = 630138897 →
      ¬ cutDen w ∣ Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum w)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 73) : x = 1 := by
  by_contra nx
  obtain ⟨len, hK, hS⟩ := seventy_three_exponents_pinned p ne size nx
  have v : ValidWord cs := dpath_valid (Collatz.Wave12.RedTeam.dpath_one_iff.mpr p)
  exact stub cs v len hK hS
    ((circuit_cycle_iff_cut_dvd v ne (closed_path_sign p ne)).mp ⟨x, p⟩)

end Pillar3SeventyThree

/-! ## Public Theorem Axiom Audit -/

#print axioms raw_floor_6174023680
#print axioms universal_min_valley_ge_6174023680
#print axioms universal_min_valley_ge_6B
#print axioms universal_logGap_two_sevenths_bound
#print axioms unconditional_min_odds_ge_190537
#print axioms master_two_regime_contradiction_190537
#print axioms raney_multi_perturbation_no_cycle_190537
#print axioms raney_self_damped_K_bound
#print axioms raney_all_sign_classes_no_cycle_le_17
#print axioms single_pos_defect_no_cycle_le_3184
#print axioms two_pos_defect_no_cycle_le_1956
#print axioms three_pos_defect_no_cycle_le_1245
#print axioms four_pos_defect_no_cycle_le_760
#print axioms five_pos_defect_no_cycle_le_483
#print axioms six_pos_defect_no_cycle_le_307
#print axioms seven_pos_defect_no_cycle_le_196
#print axioms eight_pos_defect_no_cycle_le_122
#print axioms nine_pos_defect_no_cycle_le_80
#print axioms flat_word_no_cycle_unconditional_le_190536
#print axioms flat_word_not_dvd_defectZ_le_190536
#print axioms strip_one_swap_no_cycle_le_190536
#print axioms unconditional_cycle_cutDen_gt_pow_190000
#print axioms christoffel_bounded_det_no_cycle_190000
#print axioms christoffel_all_circuit_pairs_le_72000_no_cycle
#print axioms exponent_pair_classification_5
#print axioms seventy_three_exponents_pinned
#print axioms seventy_three_valley_profile
#print axioms seventy_three_low_valley
#print axioms seventy_three_of_valley_floor_36
#print axioms seventy_three_of_stubborn_cut

end Collatz.Wave17.OddFloor190537AndSeventyThree
