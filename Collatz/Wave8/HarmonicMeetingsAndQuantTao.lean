import Collatz.Wave7.TaoFullTheorem13
import Collatz.Wave7.Wave7RedTeam

/-! # Harmonic mass of integer bank meetings and quantitative Collatz descent -/

namespace Collatz.Wave8.Harmonic

open Finset Collatz.Theory Collatz.Wave7 Collatz.Wave7.Stopped Collatz.Wave7.Height
open scoped BigOperators

/-- Starts in an occupied residue fiber whose quotient is absent from that fiber. -/
def wrongLevels (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => (bankLevels B m (Y n % m)).Nonempty ∧
    Y n / m ∉ bankLevels B m (Y n % m)

theorem wrongLevels_eq_aliases (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :
    wrongLevels S B m Y = aliases S B m Y := by
  ext n
  simp only [wrongLevels, aliases, candidates, mem_filter, ← alias_iff_missing_level, and_assoc]

/-- Exact start-weighted identity, valid with collisions among endpoints and bank residues. -/
theorem bank_event_partition (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :
    harmonicWeight (candidates S B m Y) =
      harmonicWeight (S.filter fun n => Y n ∈ B) + harmonicWeight (wrongLevels S B m Y) := by
  rw [wrongLevels_eq_aliases]
  have hit : (candidates S B m Y).filter (fun n => Y n ∈ B) = S.filter (fun n => Y n ∈ B) := by
    ext n
    simp only [candidates, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,mem_image_of_mem _ h.2⟩,h.2⟩⟩
  rw [← hit]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Empirical bank-event probability, conditional on the chosen cohort. -/
noncomputable def bankEvent (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) : ℝ :=
  harmonicWeight (candidates S B m Y) / harmonicWeight S

/-- Refining the modulus cannot introduce a wrong integer level. -/
theorem wrongLevels_subset_of_dvd (S B : Finset ℕ) (Y : ℕ → ℕ) {m l : ℕ} (h : m ∣ l) :
    wrongLevels S B l Y ⊆ wrongLevels S B m Y := by
  simp only [wrongLevels_eq_aliases, aliases, candidates, mem_filter, mem_image, subset_iff]
  rintro n ⟨⟨hn, b, hb, he⟩, hmiss⟩
  have hr := congrArg (· % m) he
  simp only [Nat.mod_mod_of_dvd _ h] at hr
  exact ⟨⟨hn, b, hb, hr⟩, hmiss⟩

/-- At fixed bank and clock, refining the ternary precision loses exactly the event
mass of the eliminated quotient aliases. This identity does not use a model law. -/
theorem precision_tradeoff (S B : Finset ℕ) (Y : ℕ → ℕ) {k j : ℕ} (hk : k ≤ j)
    (hS : 0 < harmonicWeight S) :
    harmonicWeight S * (bankEvent S B (3^k) Y - bankEvent S B (3^j) Y) =
      harmonicWeight (wrongLevels S B (3^k) Y \ wrongLevels S B (3^j) Y) := by
  have h := wrongLevels_subset_of_dvd S B Y (pow_dvd_pow 3 hk)
  unfold bankEvent
  rw [mul_sub, mul_div_cancel₀ _ hS.ne', mul_div_cancel₀ _ hS.ne',
    bank_event_partition, bank_event_partition, add_sub_add_left_eq_sub]
  exact (sum_sdiff_eq_sub h).symm

/-- A one-sided model deficit only charges overprediction. -/
theorem hit_weight_of_one_sided_event (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ)
    (hS : 0 < harmonicWeight S) (u : ℝ) :
    harmonicWeight S * min u (bankEvent S B m Y) - harmonicWeight (wrongLevels S B m Y) ≤
      harmonicWeight (S.filter fun n => Y n ∈ B) := by
  have h := (le_div_iff₀ hS).mp (min_le_right u (bankEvent S B m Y))
  rw [bank_event_partition, mul_comm] at h
  linarith

/-- Only one scalar comparison with a proposed model event mass is needed.
This form also applies to survivor cohorts and to signed endpoints. -/
theorem hit_weight_of_event (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ)
    (hS : 0 < harmonicWeight S) (u : ℝ) :
    harmonicWeight S * (u - |u - bankEvent S B m Y|) - harmonicWeight (wrongLevels S B m Y) ≤
      harmonicWeight (S.filter fun n => Y n ∈ B) := by
  have h : u - |u - bankEvent S B m Y| ≤ bankEvent S B m Y := by
    linarith only [le_abs_self (u - bankEvent S B m Y)]
  have hh := (le_div_iff₀ hS).mp h
  rw [bank_event_partition, mul_comm] at hh
  linarith

def bankResidues (B : Finset ℕ) (k : ℕ) := B.image (fun b : ℕ => (b : ZMod (3^k)))

/-- Comparison to the same normalized histogram used by Wave 7B. -/
theorem stopped_bankEvent_eq (X k : ℕ) (B : Finset ℕ) (time : ℕ → ℕ) :
    bankEvent (Ioc 0 X) B (3^k) (fun n => Collatz.iter (time n) n) =
      ∑ r ∈ bankResidues B k, residueLaw X k time r := by
  classical
  let S := Ioc 0 X
  let Y := fun n => Collatz.iter (time n) n
  let g := fun n => (Y n : ZMod (3^k))
  have hc : S.filter (fun n => g n ∈ bankResidues B k) = candidates S B (3^k) Y := by
    ext n
    simp only [candidates, mem_filter, bankResidues, mem_image, g, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq]
  unfold bankEvent residueLaw
  rw [← sum_div]
  apply congrArg (· / harmonicWeight S)
  unfold harmonicWeight
  rw [← hc]
  exact (sum_fiberwise_eq_sum_filter S (bankResidues B k) g (fun n => (n : ℝ)⁻¹)).symm

private theorem iter_join (i j n : ℕ) : Collatz.iter (i+j) n = Collatz.iter j (Collatz.iter i n) := by
  induction i generalizing n with
  | zero => simp [Collatz.iter]
  | succ i ih => simpa only [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

/-- Wave 7B's stopped-residue inequality with an exact quotient loss and a scalar
bank-event discrepancy. The empirical probability is the sum in `stopped_bankEvent_eq`. -/
theorem logDensityRatio_of_stopped_bank_event (X k : ℕ) (hX : 1 < X) (time f : ℕ → ℕ)
    (B : Finset ℕ) (hB : ∀ n ∈ Ioc 0 X, ∀ b ∈ B, ∃ j, Collatz.iter j b ≤ f n) :
    let S := Ioc 0 X
    let Y := fun n => Collatz.iter (time n) n
    let u := ∑ r ∈ bankResidues B k, syrLaw k r
    (harmonicWeight S * (u - |u - bankEvent S B (3^k) Y|) -
      harmonicWeight (wrongLevels S B (3^k) Y)) / Real.log X ≤ logDensityRatio (Tao.collatzHits f) X := by
  classical
  dsimp only
  let S := Ioc 0 X
  let Y := fun n => Collatz.iter (time n) n
  have hS : 0 < harmonicWeight S := sum_pos (fun n hn => inv_pos.mpr
    (by exact_mod_cast (mem_Ioc.mp hn).1)) ⟨1, mem_Ioc.mpr ⟨by decide, by omega⟩⟩
  have hs : S.filter (fun n => Y n ∈ B) ⊆ S.filter (· ∈ Tao.collatzHits f) := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨j,hj⟩ := hB n hn _ hb
    exact mem_filter.mpr ⟨hn,(mem_Ioc.mp hn).1, time n+j, by rwa [iter_join]⟩
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hX.le))
  exact (hit_weight_of_event S B _ Y hS _).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))

/-- The observed scalar discrepancy is bounded by the original full ℓ¹ charge. -/
theorem event_discrepancy_le_full (X k : ℕ) (B : Finset ℕ) (time : ℕ → ℕ) :
    |(∑ r ∈ bankResidues B k, syrLaw k r) -
      bankEvent (Ioc 0 X) B (3^k) (fun n => Collatz.iter (time n) n)| ≤
      ∑ r : ZMod (3^k), |syrLaw k r - residueLaw X k time r| := by
  rw [stopped_bankEvent_eq, ← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))

/-- Reciprocal-weighted Markov bound of any natural order, including a restricted tail. -/
theorem weighted_moment_bound (S D : Finset ℕ) (Y : ℕ → ℕ) (L p : ℕ)
    (hD : D ⊆ S) (hL : ∀ n ∈ D, L ≤ Y n) :
    (L : ℝ)^p * harmonicWeight D ≤ ∑ n ∈ S, (Y n : ℝ)^p * (n : ℝ)⁻¹ := by
  rw [harmonicWeight, mul_sum]
  exact (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL n hn) p) (by positivity))).trans
    (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity))

theorem wrongLevel_moment (S B : Finset ℕ) (Y : ℕ → ℕ) (m p : ℕ)
    (hB : ∀ b ∈ B, b < m) :
    (m : ℝ)^p * harmonicWeight (wrongLevels S B m Y) ≤
      ∑ n ∈ S, (Y n : ℝ)^p * (n : ℝ)⁻¹ := by
  rw [wrongLevels_eq_aliases]
  have ht := alias_height_tail S B m Y hB
  exact weighted_moment_bound S _ Y m p (ht.trans (filter_subset _ _))
    (fun n hn => (mem_filter.mp (ht hn)).2)

/-- Two odd integers with equal residues modulo an odd modulus differ by an even
multiple. When the bank fits below m, a false match must therefore be at least 2m. -/
theorem odd_wrongLevel_tail (S B : Finset ℕ) (Y : ℕ → ℕ) (m : ℕ) (hm : m % 2 = 1)
    (hB : ∀ b ∈ B, b < m ∧ b % 2 = 1) (hY : ∀ n ∈ S, Y n % 2 = 1) :
    wrongLevels S B m Y ⊆ S.filter (fun n => 2*m ≤ Y n) := by
  rw [wrongLevels_eq_aliases]
  intro n hn
  obtain ⟨hc, hmiss⟩ := mem_filter.mp hn
  obtain ⟨hs, hr⟩ := mem_filter.mp hc
  obtain ⟨b, hb, he⟩ := mem_image.mp hr
  obtain ⟨hl, ho⟩ := hB b hb
  have he' : b = Y n % m := (Nat.mod_eq_of_lt hl).symm.trans he
  refine mem_filter.mpr ⟨hs, ?_⟩
  have hnlo : m ≤ Y n := by
    by_contra! hy
    rw [Nat.mod_eq_of_lt hy] at he'
    exact hmiss (he' ▸ hb)
  by_contra! hy
  have hdiff : Y n - m < m := by omega
  rw [Nat.mod_eq_sub_mod hnlo, Nat.mod_eq_of_lt hdiff] at he'
  have hodd := hY n hs
  omega

theorem odd_wrongLevel_moment (S B : Finset ℕ) (Y : ℕ → ℕ) (m p : ℕ) (hm : m % 2 = 1)
    (hB : ∀ b ∈ B, b < m ∧ b % 2 = 1) (hY : ∀ n ∈ S, Y n % 2 = 1) :
    ((2*m : ℕ) : ℝ)^p * harmonicWeight (wrongLevels S B m Y) ≤
      ∑ n ∈ S, (Y n : ℝ)^p * (n : ℝ)⁻¹ := by
  have ht := odd_wrongLevel_tail S B Y m hm hB hY
  exact weighted_moment_bound S _ Y _ p (ht.trans (filter_subset _ _))
    (fun n hn => (mem_filter.mp (ht hn)).2)

/-- Signed odd observation after stripping the initial twos, as in the census. -/
noncomputable def signedObservation (d : ℤ) (t n : ℕ) : ℕ :=
  (fun y : ℕ => TaoCollatz.oddPart (3*(y : ℤ)+d).toNat)^[t] (TaoCollatz.oddPart n)

/-- Actual raw stopping time, including the initial dyadic stripping on even starts. -/
theorem ordinary_observation_eq_iter (t n : ℕ) (hn : 0 < n) :
    signedObservation 1 t n = Collatz.iter
      (padicValNat 2 n + (t + (syrPath t (TaoCollatz.oddPart n)).sum)) n := by
  have hs : (fun y : ℕ => TaoCollatz.oddPart (3*(y : ℤ)+1).toNat) = TaoCollatz.syr := by
    funext y
    exact congrArg TaoCollatz.oddPart (by omega : (3*(y : ℤ)+1).toNat = 3*y+1)
  have halves (a u : ℕ) : Collatz.iter a (2^a*u) = u := by
    induction a with
    | zero => simp [Collatz.iter]
    | succ a ih =>
      rw [pow_succ, Nat.mul_right_comm, Collatz.iter]
      simpa [Collatz.step] using ih
  have h := halves (padicValNat 2 n) (TaoCollatz.oddPart n)
  rw [TaoCollatz.two_pow_mul_oddPart] at h
  rw [signedObservation, hs, iter_join, h]
  exact Tao.tao_syr_iterate_eq_frozen t _ (TaoCollatz.oddPart_odd hn)

private def maxOddHeight (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 => (3 * maxOddHeight A j + 991) / 2

/-- Each signed odd step removes at least one factor of two. Ten steps from this
box therefore fit below the first possible wrong odd lift at precision sixteen. -/
private theorem signed_clock_bound (d : ℤ) (hd : d = 1 ∨ d = -1 ∨ d = 991) (A t n : ℕ)
    (ht : t ≤ 10) (hn : n ∈ Ioc 0 A) :
    signedObservation d t n ≤ maxOddHeight A 10 ∧ signedObservation d t n % 2 = 1 := by
  have hmono : Monotone (maxOddHeight A) := monotone_nat_of_le_succ (by
    intro j
    change maxOddHeight A j ≤ (3 * maxOddHeight A j + 991) / 2
    omega)
  have hg (j : ℕ) : signedObservation d j n ≤ maxOddHeight A j ∧
      signedObservation d j n % 2 = 1 := by
    induction j with
    | zero =>
      exact ⟨(Nat.div_le_self ..).trans (mem_Ioc.mp hn).2, TaoCollatz.oddPart_odd (mem_Ioc.mp hn).1⟩
    | succ j ih =>
      let y := signedObservation d j n
      let z := (3*(y : ℤ)+d).toNat
      have ho : y % 2 = 1 := ih.2
      have hh : 0 < z ∧ z % 2 = 0 ∧ z ≤ 3*y+991 := by
        dsimp [z]
        rcases hd with rfl | rfl | rfl <;> omega
      have half : 0 < z/2 := by omega
      have heq : z = 2 * (z/2) := by omega
      have he : TaoCollatz.oddPart z = TaoCollatz.oddPart (z/2) :=
        (congrArg TaoCollatz.oddPart heq).trans (TaoCollatz.oddPart_two_mul half)
      rw [signedObservation, Function.iterate_succ_apply']
      change TaoCollatz.oddPart z ≤ (3 * maxOddHeight A j + 991) / 2 ∧ _
      refine ⟨?_, TaoCollatz.oddPart_odd hh.1⟩
      rw [he]
      have hy : y ≤ maxOddHeight A j := ih.1
      exact (Nat.div_le_self ..).trans (by omega)
  exact ⟨(hg t).1.trans (hmono ht), (hg t).2⟩

theorem signed_clock_height (d : ℤ) (hd : d = 1 ∨ d = -1 ∨ d = 991) (t n : ℕ)
    (ht : t ≤ 10) (hn : n ∈ Ioc 0 1000000) :
    signedObservation d t n ≤ 57721157 ∧ signedObservation d t n % 2 = 1 :=
  signed_clock_bound d hd 1000000 t n ht hn

/-- At precision 14 or 15 a false lift can only come from the indicated terminal
start interval. This unconditional harmonic budget needs no sampled moment. -/
theorem million_intermediate_start_tail (d : ℤ) (hd : d = 1 ∨ d = -1 ∨ d = 991)
    (S B : Finset ℕ) (t : ℕ → ℕ) (hS : S ⊆ Ioc 0 1000000)
    (hB : ∀ b ∈ B, b ≤ 1000000 ∧ b % 2 = 1) (ht : ∀ n ∈ S, t n ≤ 10)
    (k A : ℕ) (hpair : (k = 14 ∧ A = 164914) ∨ (k = 15 ∧ A = 496690)) :
    harmonicWeight (wrongLevels S B (3^k) (fun n => signedObservation d (t n) n)) ≤
      harmonicWeight (Ioc A 1000000) := by
  have hlow : 1000000 < 3^k ∧ maxOddHeight A 10 < 2*3^k := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨hs, hhi⟩ := mem_filter.mp (odd_wrongLevel_tail S B _ (3^k) (by simp [Nat.pow_mod])
    (fun b hb => ⟨(hB b hb).1.trans_lt hlow.1, (hB b hb).2⟩)
    (fun n hn => (signed_clock_height d hd _ _ (ht n hn) (hS hn)).2) hn)
  obtain ⟨hnpos, hnle⟩ := mem_Ioc.mp (hS hs)
  refine mem_Ioc.mpr ⟨lt_of_not_ge (fun h => ?_), hnle⟩
  exact hlow.2.not_ge (hhi.trans (signed_clock_bound d hd A _ _ (ht n hs) (mem_Ioc.mpr ⟨hnpos,h⟩)).1)

/-- No endpoint enumeration is needed at k=16 for any of the three ten-step clocks. -/
theorem million_precision_sixteen (d : ℤ) (hd : d = 1 ∨ d = -1 ∨ d = 991)
    (S B : Finset ℕ) (t : ℕ → ℕ) (hS : S ⊆ Ioc 0 1000000)
    (hB : ∀ b ∈ B, b ≤ 1000000 ∧ b % 2 = 1) (ht : ∀ n ∈ S, t n ≤ 10) :
    wrongLevels S B (3^16) (fun n => signedObservation d (t n) n) = ∅ := by
  have hY n (hn : n ∈ S) := signed_clock_height d hd (t n) n (ht n hn) (hS hn)
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hs, hhi⟩ := mem_filter.mp (odd_wrongLevel_tail S B _ (3^16) (by decide)
    (fun b hb => ⟨(hB b hb).1.trans_lt (by decide), (hB b hb).2⟩) (fun n hn => (hY n hn).2) hn)
  exact (by decide : ¬ 2*3^16 ≤ 57721157) (hhi.trans (hY n hs).1)

end Collatz.Wave8.Harmonic

namespace Collatz.Wave8.Box

open Finset Collatz.Wave1.AdversarialBarriers Collatz.Wave3.RedTeam.Basins

/-- Every raw state, including start and root, is constrained by the height cap. -/
def HitsAt (T : ℕ → ℕ) (X y t : ℕ) : Prop :=
  T^[t] y = 1 ∧ ∀ i : Fin (t + 1), T^[i.val] y ∈ Icc 1 X

instance (T : ℕ → ℕ) (X y t : ℕ) : Decidable (HitsAt T X y t) := by
  unfold HitsAt
  infer_instance

def Captured (T : ℕ → ℕ) (X D y : ℕ) : Prop :=
  ∃ t : Fin (D + 1), HitsAt T X y t.val

instance (T : ℕ → ℕ) (X D y : ℕ) : Decidable (Captured T X D y) := by
  unfold Captured
  infer_instance

/-- Escape has precedence if an orbit later returns and hits one. A later excursion
after a valid root hit does not count as a loss. -/
def Escapes (T : ℕ → ℕ) (X y : ℕ) : Prop :=
  ∃ j, T^[j] y ∉ Icc 1 X ∧ ∀ i < j, T^[i] y ≠ 1

def ConfinedMiss (T : ℕ → ℕ) (X y : ℕ) : Prop :=
  ∀ j : ℕ, T^[j] y ∈ Icc 1 X ∧ T^[j] y ≠ 1

/-- The shortest in-box route to one is simple and uses at most X-1 raw edges. -/
theorem captured_at_exhaustion_iff (T : ℕ → ℕ) (X y : ℕ) :
    Captured T X (X-1) y ↔ ∃ t, HitsAt T X y t := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ht⟩
  intro h
  let k := Nat.find h
  have hk : HitsAt T X y k := Nat.find_spec h
  let f (i : Fin (k+1)) : ↥(Icc 1 X) := ⟨T^[i.val] y, hk.2 i⟩
  have ordered (i j : Fin (k+1)) (hlt : i.val < j.val) : f i ≠ f j := by
    intro he
    have he' : T^[i.val] y = T^[j.val] y := congrArg Subtype.val he
    have hj := j.isLt
    have hs : k - j.val + i.val < k := by omega
    apply Nat.find_min h hs
    refine ⟨?_, fun a => hk.2 ⟨a.val, by have := a.isLt; omega⟩⟩
    rw [Function.iterate_add_apply, he', ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : j.val ≤ k)]
    exact hk.1
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (ordered i j hlt he)
    · exact Fin.ext heq
    · exact False.elim (ordered j i hgt he.symm)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe, Nat.card_Icc] at hc
  exact ⟨⟨k, by omega⟩, hk⟩

private theorem root_excludes_escape {T : ℕ → ℕ} {X y : ℕ}
    (h : ∃ t, HitsAt T X y t) : ¬ Escapes T X y := by
  rintro ⟨j, hout, hprior⟩
  obtain ⟨t, hhit, hpath⟩ := h
  by_cases hj : j ≤ t
  · exact hout (hpath ⟨j, by omega⟩)
  · exact hprior t (by omega) hhit

private theorem confined_of_no_root_no_escape {T : ℕ → ℕ} {X y : ℕ}
    (hroot : ¬ ∃ t, HitsAt T X y t) (he : ¬ Escapes T X y) : ConfinedMiss T X y := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hin : T^[j] y ∈ Icc 1 X := by
      by_contra ho
      exact he ⟨j, ho, fun i hi => (ih i hi).2⟩
    refine ⟨hin, fun hj => hroot ⟨j, hj, ?_⟩⟩
    intro a
    by_cases ha : a.val = j
    · simpa [ha] using hin
    · exact (ih a.val (by have := a.isLt; omega)).1

/-- Confined nonhits repeat a state within the first X+1 observations. -/
theorem confined_miss_repeats {T : ℕ → ℕ} {X y : ℕ} (h : ConfinedMiss T X y) :
    ∃ i j : ℕ, i < j ∧ j ≤ X ∧ T^[i] y = T^[j] y := by
  let f (i : Fin (X+1)) : ↥(Icc 1 X) := ⟨T^[i.val] y, (h i.val).1⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hv : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
  have he' : T^[i.val] y = T^[j.val] y := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact ⟨i.val, j.val, hlt, by have := j.isLt; omega, he'⟩
  · exact ⟨j.val, i.val, hgt, by have := i.isLt; omega, he'.symm⟩

/-- Exact loss accounting for a start-indexed cohort with arbitrary endpoint map.
Weights can be 1, reciprocals, or any other real weights. -/
theorem weighted_box_partition (T : ℕ → ℕ) (X D : ℕ) (S : Finset ℕ)
    (Y : ℕ → ℕ) (w : ℕ → ℝ) :
    letI := Classical.propDecidable
    (∑ n ∈ S, w n) =
      (∑ n ∈ S, if Captured T X D (Y n) then w n else 0) +
      (∑ n ∈ S, if Captured T X (X-1) (Y n) ∧ ¬ Captured T X D (Y n) then w n else 0) +
      (∑ n ∈ S, if Escapes T X (Y n) then w n else 0) +
      (∑ n ∈ S, if ConfinedMiss T X (Y n) then w n else 0) := by
  classical
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases ha : Captured T X (X-1) (Y n)
  · have hex := (captured_at_exhaustion_iff ..).mp ha
    have he := root_excludes_escape hex
    have hc : ¬ ConfinedMiss T X (Y n) := by
      obtain ⟨t, hhit, _⟩ := hex
      exact fun h => (h t).2 hhit
    by_cases hd : Captured T X D (Y n) <;> simp [hd, ha, he, hc]
  · have hx : ¬ ∃ t, HitsAt T X (Y n) t := fun h => ha ((captured_at_exhaustion_iff ..).mpr h)
    have hd : ¬ Captured T X D (Y n) := fun ⟨t, ht⟩ => hx ⟨t, ht⟩
    by_cases he : Escapes T X (Y n)
    · have he' := he
      obtain ⟨j, hout, _⟩ := he'
      have hc : ¬ ConfinedMiss T X (Y n) := fun h => hout (h j).1
      simp [ha, hd, hc, he]
    · simp [ha, hd, he, confined_of_no_root_no_escape hx he]

/-- Every observed member of the negative 5/17 basins subtracts a full start
from the negative meeting count at every depth and every path-height cap. -/
theorem minus_coverage_le_outside_cycles (X D : ℕ) (S : Finset ℕ) (Y : ℕ → ℕ) :
    letI := Classical.propDecidable
    (S.filter (fun n => Captured minusControl X D (Y n))).card +
      (S.filter (fun n => Y n ∈ basin minusControl 5 ∨ Y n ∈ basin minusControl 17)).card
      ≤ S.card := by
  let := Classical.propDecidable
  let C := fun n => Y n ∈ basin minusControl 5 ∨ Y n ∈ basin minusControl 17
  have hsub : S.filter (fun n => Captured minusControl X D (Y n)) ⊆ S.filter (fun n => ¬ C n) := by
    intro n hn
    obtain ⟨hnS, t, ht, hpath⟩ := mem_filter.mp hn
    have hy : 0 < Y n := (mem_Icc.mp (hpath 0)).1
    have hr : Y n ∈ basin minusControl 1 := ⟨hy, t.val, ht⟩
    refine mem_filter.mpr ⟨hnS, ?_⟩
    rintro (h | h)
    · exact Set.disjoint_left.mp minus_three_disjoint.1 hr h
    · exact Set.disjoint_left.mp minus_three_disjoint.2.1 hr h
  have hcard := card_le_card hsub
  have heq := card_filter_add_card_filter_not (s := S) C
  calc
    _ ≤ (S.filter (fun n => ¬ C n)).card + (S.filter C).card := Nat.add_le_add_right hcard _
    _ = _ := by rw [Nat.add_comm]; exact heq

/-- Uniform counting on odd starting endpoints gives the exact inverse-bank size. -/
def oddBank (T : ℕ → ℕ) (X D : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun y => y % 2 = 1 ∧ Captured T X D y)

set_option maxHeartbeats 2000000 in
theorem signed_odd_bank_counts :
    (oddBank Collatz.step 64 12).card = 6 ∧
    (oddBank minusControl 64 12).card = 4 ∧
    (oddBank (plusControl 3 991) 64 12).card = 1 := by decide

/-- Strict ordering of the three exact finite-box meeting counts on the same
uniform odd cohort. Dividing all terms by its size 32 gives meeting probabilities. -/
theorem signed_odd_bank_strict :
    (oddBank (plusControl 3 991) 64 12).card < (oddBank minusControl 64 12).card ∧
    (oddBank minusControl 64 12).card < (oddBank Collatz.step 64 12).card := by
  obtain ⟨hp, hm, ho⟩ := signed_odd_bank_counts
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Dyadic multiples of the same odd endpoint give a common positive-only
family. The minus map enters the 17-cycle and the 991 map preserves divisibility. -/
theorem signed_dyadic_family (j X D : ℕ)
    (hcap : 15064 ≤ X) (hstart : 2^j * 991 ≤ X) (hdepth : 98+j ≤ D) :
    Captured Collatz.step X D (2^j*991) ∧
    (∀ t, minusControl^[t] (2^j*991) ≠ 1) ∧
    (∀ t, (plusControl 3 991)^[t] (2^j*991) ≠ 1) := by
  have hp : ∀ a : ℕ, 2^a*991 ≤ X → HitsAt Collatz.step X (2^a*991) (98+a) := by
    intro a
    induction a with
    | zero =>
      intro _
      have h : Collatz.step^[98] 991 = 1 ∧ ∀ i : Fin 99,
          0 < Collatz.step^[i.val] 991 ∧ Collatz.step^[i.val] 991 ≤ 15064 := by decide
      refine ⟨by simpa using h.1, ?_⟩
      intro i
      obtain ⟨hl, hu⟩ := h.2 i
      simpa using mem_Icc.mpr (And.intro (show 1 ≤ Collatz.step^[i.val] 991 from hl) (hu.trans hcap))
    | succ a ih =>
      intro hs
      rw [pow_succ', Nat.mul_assoc] at hs ⊢
      have h := ih (by omega)
      have hn : Collatz.step (2*(2^a*991)) = 2^a*991 := by simp [Collatz.step]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_succ, Function.iterate_succ_apply, hn]
        exact h.1
      · intro i
        cases hi : i.val with
        | zero =>
          simp only [Function.iterate_zero_apply]
          exact mem_Icc.mpr ⟨show 0 < 2*(2^a*991) by positivity, hs⟩
        | succ b =>
          rw [Function.iterate_succ_apply, hn]
          exact h.2 ⟨b, by have := i.isLt; omega⟩
  refine ⟨⟨⟨98+j, by omega⟩, hp j hstart⟩, ?_, ?_⟩
  · have hm : (2^j*991) ∈ basin minusControl 17 :=
      ⟨by positivity, 42+j, by
        rw [Function.iterate_add_apply, minus_doubling_ladder]
        decide⟩
    exact fun t ht => Set.disjoint_left.mp minus_three_disjoint.2.1
      (show (2^j*991) ∈ basin minusControl 1 from ⟨by positivity, t, ht⟩) hm
  · intro t ht
    rw [Nat.mul_comm (2^j) 991, Wave4.RedTeam.Controls.scaled_offset_orbit (by decide)] at ht
    omega

/-- A growing lower bound for the number of raw starts covered only by the
ordinary bank. This counts the one-sided difference; overlaps cannot cancel it. -/
theorem positive_only_coverage_lower (J X D : ℕ)
    (hcap : 15064 ≤ X) (hstart : 2^J*991 ≤ X) (hdepth : 98+J ≤ D) :
    J+1 ≤ ((Icc 1 X).filter (fun y => Captured Collatz.step X D y ∧
      ¬ Captured minusControl X D y ∧ ¬ Captured (plusControl 3 991) X D y)).card := by
  let f (j : ℕ) := 2^j*991
  have inj : Function.Injective f := by
    intro i j he
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 991) he)
  have hs : (range (J+1)).image f ⊆ (Icc 1 X).filter (fun y => Captured Collatz.step X D y ∧
      ¬ Captured minusControl X D y ∧ ¬ Captured (plusControl 3 991) X D y) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hiJ : i ≤ J := by have := mem_range.mp hi; omega
    have hc := (Nat.mul_le_mul_right 991 (Nat.pow_le_pow_right (by decide : 0 < 2) hiJ)).trans hstart
    obtain ⟨hp, hm, ho⟩ := signed_dyadic_family i X D hcap hc (by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨show 0 < 2^i*991 by positivity, hc⟩, hp,
      fun ⟨t, ht⟩ => hm t.val ht.1, fun ⟨t, ht⟩ => ho t.val ht.1⟩
  simpa only [card_image_of_injective _ inj, card_range] using card_le_card hs

end Collatz.Wave8.Box

namespace Collatz.Wave8.Harmonic

open Finset Collatz.Wave1.AdversarialBarriers Collatz.Wave7.Stopped

/-- All six intermediate precisions for the actual in-box inverse banks and all
three ten-step clocks. The first raw step bounds the height of each nonroot bank
member. No measured maximum, tail estimate, or conjecture is a hypothesis. -/
theorem million_intermediate_moment (d : ℤ) (T : ℕ → ℕ)
    (hmap : (d = 1 ∧ T = Collatz.step) ∨ (d = -1 ∧ T = minusControl) ∨
      (d = 991 ∧ T = plusControl 3 991))
    (S : Finset ℕ) (D k p : ℕ) (t : ℕ → ℕ) (hS : S ⊆ Ioc 0 1000000)
    (ht : ∀ n ∈ S, t n ≤ 10) (hk : k ∈ Icc 12 17) :
    let B := Box.oddBank T 1000000 D
    let Y := fun n => signedObservation d (t n) n
    ((2*3^k : ℕ) : ℝ)^p * harmonicWeight (wrongLevels S B (3^k) Y) ≤
      ∑ n ∈ S, (Y n : ℝ)^p * (n : ℝ)⁻¹ := by
  have hd : d = 1 ∨ d = -1 ∨ d = 991 := hmap.imp And.left (Or.imp And.left And.left)
  have hpow : 333333 < 3^k :=
    lt_of_lt_of_le (by decide : 333333 < 3^12) (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hk).1)
  apply odd_wrongLevel_moment _ _ _ _ _ (by simp [Nat.pow_mod]) _
    (fun n hn => (signed_clock_height d hd _ _ (ht n hn) (hS hn)).2)
  intro b hb
  obtain ⟨ho, j, hj, hpath⟩ := (mem_filter.mp hb).2
  refine ⟨lt_of_le_of_lt ?_ hpow, ho⟩
  by_cases hz : j.val = 0
  · simp [hz] at hj
    omega
  · have hstep : T b ≤ 1000000 :=
      (mem_Icc.mp (hpath ⟨1, by omega⟩)).2
    have he : b % 2 ≠ 0 := by omega
    rcases hmap with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [Collatz.step, minusControl, plusControl, ite_eq_right he] at hstep <;> omega

end Collatz.Wave8.Harmonic

namespace Collatz.Wave8.Quant

open Finset Filter Collatz.Theory
open scoped BigOperators Topology

/-- Starts whose entire frozen raw orbit stays strictly above the supplied threshold. -/
def exceptions (f : ℕ → ℕ) : Set ℕ := {n | ∀ k, f n < Collatz.iter k n}

/-- The exponent in the nonpassage branch of Proposition 1.11. -/
theorem passage_exponent :
    TaoCollatz.c_valSumTail = 1 / (640000000 * Real.log 2) := by
  have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  unfold TaoCollatz.c_valSumTail TaoCollatz.c_valSumGeom TaoCollatz.c_valuationDist
    TaoCollatz.finalDecay TaoCollatz.linearDecay TaoCollatz.c_geomTail
  norm_num
  rw [min_eq_right (by linarith : (1 / 320000 : ℝ) ≤ Real.log 2),
    min_eq_right (by linarith : (1 / 32000000 : ℝ) ≤ Real.log 2),
    min_eq_right (by gcongr; norm_num)]
  ring

/-- The reduction to arbitrary prefixes retains the same exponent. -/
theorem prefix_exponent :
    TaoCollatz.c_ladder = 1 / (640000000 * Real.log 2) := by
  have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h : TaoCollatz.c_valSumTail ≤ 1 / 5 := by
    rw [passage_exponent, div_le_iff₀ (by positivity)]
    linarith
  unfold TaoCollatz.c_ladder TaoCollatz.c_stab TaoCollatz.c_fpApprox TaoCollatz.c_windowReduce
    TaoCollatz.c_passtimeWindow TaoCollatz.c_passtimeInner TaoCollatz.c_affineReindex
    TaoCollatz.c_steppedMid TaoCollatz.c_earlyReturn TaoCollatz.c_truncation
    TaoCollatz.c_goodTupleDev TaoCollatz.c_edgeMass TaoCollatz.c_approxToZ TaoCollatz.c_IyRatio
    TaoCollatz.c_perNTermEval TaoCollatz.c_perNHarm TaoCollatz.c_harmonicZ
    TaoCollatz.c_harmZfine TaoCollatz.c_mainZbridge
  rw [← passage_exponent]
  apply le_antisymm (min_le_left _ _)
  repeat' apply le_min
  all_goals first | exact le_rfl | linarith

private theorem band_cutoff : TaoCollatz.X_firstPassNonescape ≤ (2 : ℝ) ^ (2000 : ℕ) := by
  have hp (n : ℕ) (hn : n ≤ 2000) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2000 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hn
  have hsmall : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ (4 : ℝ) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  have h4 : (4 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (2000 : ℕ) := by
    rw [← show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, ← pow_mul]
    exact hp _ (by decide)
  have h1 : (1 : ℝ) ≤ 2 ^ (2000 : ℕ) := by simpa using hp 0 (by decide)
  have h2 : (2 : ℝ) ≤ 2 ^ (2000 : ℕ) := by simpa using hp 1 (by decide)
  have he : (2 : ℝ) ^ (2000 : ℝ) = (2 : ℝ) ^ (2000 : ℕ) := Real.rpow_natCast _ _
  have hf : (4 : ℝ) ^ (100 : ℝ) = (4 : ℝ) ^ (100 : ℕ) := Real.rpow_natCast _ _
  unfold TaoCollatz.X_firstPassNonescape TaoCollatz.X_valSumTail TaoCollatz.X_descentPasses
    TaoCollatz.X_valSumGeom TaoCollatz.X_rpowNZero TaoCollatz.X_intTestLogUnif
    TaoCollatz.X_intTestErr TaoCollatz.X_intTestDev TaoCollatz.X_windowBase
    TaoCollatz.X_nZeroPos TaoCollatz.X_rpowEps TaoCollatz.X_descentPow
  simp only [max_le_iff, he, one_div_div, div_one,
    show (1 / (1 - 0.99) : ℝ) = 100 by norm_num,
    show (1 / (1 - 0.2) : ℝ) = 5 / 4 by norm_num, hf, h1, h2, h4, hsmall.trans h4,
    hp 11 (by decide), hp 20 (by decide), hp 30 (by decide), le_rfl, and_self]

/-- Harmonic probability of missing the crossing in each of the two odd bands.
The source cutoff belongs to the nonpassage estimate alone. -/
theorem frozen_band_survival (x : ℝ) (hx : (2 : ℝ) ^ (2000 : ℕ) ≤ x)
    (y : ℝ) (hy : y ∈ ({x ^ TaoCollatz.alpha, x ^ TaoCollatz.alpha ^ 2} : Set ℝ)) :
    (TaoCollatz.logUnifOdd y (y ^ TaoCollatz.alpha)).expect
      (Set.indicator (exceptions (fun _ ↦ ⌊x⌋₊)) 1) ≤
      44 * x ^ (-(1 / (640000000 * Real.log 2))) := by
  have hx2 : (2 : ℝ) ≤ x := (show (2 : ℝ) ≤ 2 ^ (2000 : ℕ) by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 2000))).trans hx
  have ha : 0 ≤ TaoCollatz.alpha := by norm_num [TaoCollatz.alpha]
  have hy1 : 1 ≤ y := by
    rcases hy with rfl | rfl
    · exact Real.one_le_rpow (one_le_two.trans hx2) ha
    · exact Real.one_le_rpow (one_le_two.trans hx2) (sq_nonneg _)
  have hh := TaoCollatz.first_passage_nonescape_atCX x (band_cutoff.trans hx) y hy
  rw [passage_exponent, show TaoCollatz.C_valSumGeom = 44 by
    norm_num [TaoCollatz.C_valSumGeom, TaoCollatz.C_valuationDistC,
      TaoCollatz.K_intTest, TaoCollatz.C_geomTail]] at hh
  refine le_trans (TaoCollatz.expect_mono_on_support _ _ _ ?_) hh
  intro n hn hmiss hpass
  have ho := (TaoCollatz.logUnifOdd_support_le (Real.one_le_rpow hy1 ha) hn).1
  obtain ⟨j, h⟩ := hpass
  rw [Wave7.Tao.tao_syr_iterate_eq_frozen j n ho] at h
  exact (hmiss _).not_ge h

/-- An all-positive-start upper bound with the repository's log normalization. -/
theorem frozen_constant_exception (B X : ℕ) (hB : 2 ≤ B) (hX : 2 ≤ X) :
    logDensityRatio (exceptions (fun _ ↦ B)) X ≤
      2 * TaoCollatz.C_syrSum TaoCollatz.X_syrSum / (Real.log B) ^ TaoCollatz.c_ladder := by
  classical
  have hodd := TaoCollatz.tao_syracuse_quantitative_sum_atCX B X hB hX
  have hset : (Ioc 0 X).filter (· ∈ Wave7.Tao.oddSyrMiss B) =
      (TaoCollatz.oddInterval X).filter (· ∈ {n | B < TaoCollatz.syrMin n}) := by
    apply Finset.ext
    intro n
    simp only [Finset.mem_filter, Finset.mem_Ioc, TaoCollatz.oddInterval, Finset.mem_range]
    change ((0 < n ∧ n ≤ X) ∧ n % 2 = 1 ∧ ∀ j, B < syrIter j n) ↔
      ((n < X + 1 ∧ n % 2 = 1) ∧ B < TaoCollatz.syrMin n)
    constructor
    · rintro ⟨⟨_, hx⟩, ho, hall⟩
      refine ⟨⟨by omega, ho⟩, ?_⟩
      obtain ⟨j, hj⟩ := Nat.sInf_mem (Set.range_nonempty (fun j ↦ TaoCollatz.syr^[j] n))
      change TaoCollatz.syr^[j] n = TaoCollatz.syrMin n at hj
      rw [← hj, Wave7.Tao.tao_syr_iterate_eq_syrIter]
      exact hall j
    · rintro ⟨⟨hx, ho⟩, hmin⟩
      refine ⟨⟨by omega, by omega⟩, ho, fun j ↦ ?_⟩
      rw [← Wave7.Tao.tao_syr_iterate_eq_syrIter]
      exact lt_of_lt_of_le hmin (Nat.sInf_le ⟨j, rfl⟩)
  simp only [TaoCollatz.logSum, one_div] at hodd
  have hraw := Wave7.Tao.logSum_collatzMiss_le_twice B X
  unfold logSum at hraw
  rw [hset] at hraw
  rw [logDensityRatio, div_le_iff₀ (Real.log_pos (by exact_mod_cast hX : (1 : ℝ) < X))]
  calc logSum (exceptions (fun _ ↦ B)) X ≤ _ := hraw
       _ ≤ 2 * (TaoCollatz.C_syrSum TaoCollatz.X_syrSum * Real.log X /
           (Real.log B) ^ TaoCollatz.c_ladder) := by
             apply mul_le_mul_of_nonneg_left _ (by norm_num)
             convert hodd using 2
             congr 1
       _ = _ := by ring

private theorem moving_split (f : ℕ → ℕ) (A B X : ℕ) (h : ∀ n ≥ A, B ≤ f n) :
    logSum (exceptions f) X ≤ (harmonic A : ℝ) + logSum (exceptions (fun _ ↦ B)) X := by
  classical
  let S := (Ioc 0 X).filter (· ∈ exceptions f)
  have early : S.filter (· < A) ⊆ Icc 1 A := by
    intro n hn
    simp only [S, mem_filter, mem_Ioc, mem_Icc] at *
    omega
  have late : S.filter (fun n ↦ ¬ n < A) ⊆ (Ioc 0 X).filter (· ∈ exceptions (fun _ ↦ B)) := by
    intro n hn
    obtain ⟨hn, ha⟩ := mem_filter.mp hn
    obtain ⟨hi, hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, fun k ↦ (h n (by omega)).trans_lt (hm k)⟩
  have mono {s t : Finset ℕ} (hst : s ⊆ t) :
      (∑ n ∈ s, (n : ℝ)⁻¹) ≤ ∑ n ∈ t, (n : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ by positivity
  have hh := add_le_add (mono early) (mono late)
  rw [sum_filter_add_sum_filter_not] at hh
  simpa [S, logSum, harmonic_eq_sum_Icc] using hh

/-- Split the prefix at an independently chosen dyadic cutoff. -/
theorem moving_exception_bound (f : ℕ → ℕ) (m B X : ℕ) (hB : 2 ≤ B) (hX : 2 ≤ X)
    (h : ∀ n ≥ 2 ^ m, B ≤ f n) :
    logDensityRatio (exceptions f) X ≤ (1 + m * Real.log 2) / Real.log X +
      2 * TaoCollatz.C_syrSum TaoCollatz.X_syrSum / (Real.log B) ^ TaoCollatz.c_ladder := by
  have hx : (0 : ℝ) < Real.log X := Real.log_pos (by exact_mod_cast hX : (1 : ℝ) < X)
  have hg := moving_split f (2 ^ m) B X h
  have he := harmonic_le_one_add_log (2 ^ m)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at he
  calc logDensityRatio (exceptions f) X ≤
      ((1 + m * Real.log 2) + logSum (exceptions (fun _ ↦ B)) X) / Real.log X :=
        div_le_div_of_nonneg_right (hg.trans (add_le_add_left he _)) hx.le
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add_right (frozen_constant_exception B X hB hX) _

/-- Balancing the small prefix against the fixed target gives a cutoff-only rate. -/
def splitIndex (X : ℕ) := (Nat.log 2 X).sqrt

theorem log2_exception_bound (X : ℕ) (hX : 16 ≤ X) :
    logDensityRatio (exceptions (Nat.log 2)) X ≤ (1 + splitIndex X * Real.log 2) / Real.log X +
      2 * TaoCollatz.C_syrSum TaoCollatz.X_syrSum /
        (Real.log (splitIndex X)) ^ TaoCollatz.c_ladder := by
  have hm : 2 ≤ splitIndex X :=
    Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) (by simpa using hX))
  exact moving_exception_bound _ _ _ _ hm (by omega)
    (fun _ hn ↦ Nat.le_log_of_pow_le (by decide) hn)

theorem log2_log2_exception_bound (X : ℕ) (hX : 65536 ≤ X) :
    logDensityRatio (exceptions (fun n ↦ Nat.log 2 (Nat.log 2 n))) X ≤
      (1 + splitIndex X * Real.log 2) / Real.log X +
      2 * TaoCollatz.C_syrSum TaoCollatz.X_syrSum /
        (Real.log (Nat.log 2 (splitIndex X))) ^ TaoCollatz.c_ladder := by
  have hm : 4 ≤ splitIndex X :=
    Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) (by simpa using hX))
  exact moving_exception_bound _ _ _ _ (Nat.le_log_of_pow_le (by decide) hm) (by omega)
    (fun _ hn ↦ Nat.log_mono_right (Nat.le_log_of_pow_le (by decide) hn))

/-- Under Mazur's predecessor hypothesis, logarithmic density one for the
fixed root basin already suffices for the frozen conjecture. -/
theorem conjecture_of_root_log_density
    (hM : Wave3.DensityAmplification.HasPositiveLowerDensityPredecessors)
    (h : HasLogDensity (Wave3.DensityAmplification.Basin 1) 1) : Collatz.Conjecture := by
  apply (Wave3.DensityAmplification.mazur_reduction_conjecture_iff_upperDensity_one hM).mpr
  rw [Wave3.DensityAmplification.upperNaturalDensity, Wave4.densityAt_eq_naturalDensityRatio]
  exact le_antisymm (upperNaturalDensity_le_one _)
    (h.limsup_eq.symm.trans_le (upperLogDensity_le_upperNaturalDensity _))

/-- Unnormalized harmonic mass in the terminal interval `(A,X]`. -/
noncomputable def terminalMass (S : Set ℕ) (A X : ℕ) : ℝ := by
  classical exact ∑ n ∈ (Ioc A X).filter (· ∈ S), (n : ℝ)⁻¹

/-- Finite comparisons between natural density and reciprocal weights near the upper endpoint. -/
theorem terminal_mass_bounds (S : Set ℕ) (J X : ℕ) (hJ : 0 < J) (hX : 0 < X) :
    naturalDensityRatio S X ≤ 1 / (J : ℝ) + terminalMass S (X / J) X ∧
    terminalMass S (X / J) X ≤ J * naturalDensityRatio S X := by
  classical
  let A := X / J
  let T := (Ioc A X).filter (· ∈ S)
  have hT : T ⊆ (Ioc 0 X).filter (· ∈ S) := by
    intro n hn
    change n ∈ (Ioc A X).filter (· ∈ S) at hn
    obtain ⟨⟨ha, hx⟩, hs⟩ := (show (A < n ∧ n ≤ X) ∧ n ∈ S by simpa only [mem_filter, mem_Ioc] using hn)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le A).trans_lt ha, hx⟩, hs⟩
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hupper : X < (A + 1) * J := by simpa [A, Nat.mul_comm] using Nat.lt_mul_div_succ X hJ
  have hlower : A * J ≤ X := Nat.div_mul_le_self X J
  have csplit : countingFn S X ≤ A + T.card := by
    have hs : (Ioc 0 X).filter (· ∈ S) ⊆ Ioc 0 A ∪ T := by
      intro n hn
      obtain ⟨hi, hs⟩ := mem_filter.mp hn
      obtain ⟨hp, hx⟩ := mem_Ioc.mp hi
      rcases le_or_gt n A with ha | ha
      · exact mem_union_left _ (mem_Ioc.mpr ⟨hp, ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, hx⟩, hs⟩)
    simpa [countingFn] using (card_le_card hs).trans (card_union_le _ _)
  have hlo : A / (X : ℝ) ≤ 1 / (J : ℝ) := by
    rw [div_le_div_iff₀ hx hj, one_mul]
    exact_mod_cast hlower
  constructor
  · have hc : (T.card : ℝ) / X ≤ terminalMass S A X := by
      calc (T.card : ℝ) / X = ∑ _ ∈ T, (X : ℝ)⁻¹ := by simp [div_eq_mul_inv]
           _ ≤ _ := by
             apply sum_le_sum
             intro n hn
             have hi : n ∈ Ioc A X := (mem_filter.mp hn).1
             obtain ⟨ha, hnx⟩ := mem_Ioc.mp hi
             exact inv_anti₀ (by exact_mod_cast (Nat.zero_le A).trans_lt ha) (by exact_mod_cast hnx)
    calc naturalDensityRatio S X ≤ ((A : ℝ) + T.card) / X :=
           div_le_div_of_nonneg_right (by exact_mod_cast csplit) hx.le
         _ ≤ _ := by rw [add_div]; exact add_le_add hlo hc
  · have hc : (T.card : ℝ) ≤ countingFn S X := by exact_mod_cast card_le_card hT
    calc terminalMass S A X ≤ ∑ _ ∈ T, (J : ℝ) / X := by
           apply sum_le_sum
           intro n hn
           have hi : n ∈ Ioc A X := (mem_filter.mp hn).1
           have hAn := (mem_Ioc.mp hi).1
           have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le A).trans_lt hAn
           rw [← one_div, div_le_div_iff₀ hn0 hx, one_mul]
           have hnX : X ≤ n * J :=
             hupper.le.trans (Nat.mul_le_mul_right _ (by omega))
           simpa [mul_comm] using (show (X : ℝ) ≤ (n : ℝ) * J by exact_mod_cast hnX)
         _ = (T.card : ℝ) * (J / (X : ℝ)) := by simp
         _ ≤ (countingFn S X : ℝ) * (J / (X : ℝ)) := by gcongr
         _ = _ := by unfold naturalDensityRatio; ring

/-- Full natural density zero is equivalent to vanishing absolute harmonic mass
on every fixed-ratio terminal window. -/
theorem natural_zero_iff_terminal (S : Set ℕ) :
    HasNaturalDensity S 0 ↔ ∀ J : ℕ, 0 < J →
      Tendsto (fun X ↦ terminalMass S (X / J) X) atTop (𝓝 0) := by
  classical
  constructor
  · intro h J hJ
    have hh := h.const_mul (J : ℝ)
    rw [mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun X ↦ sum_nonneg fun _ _ ↦ inv_nonneg.mpr
      (Nat.cast_nonneg _)) _ hh
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact (terminal_mass_bounds S J X hJ hX).2
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact .of_forall fun X ↦ hb.trans_le (naturalDensityRatio_nonneg S X)
    · intro b hb
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hb)
      have hh := (h (j + 1) (by omega)).eventually_lt_const (half_pos hb)
      filter_upwards [hh, eventually_gt_atTop 0] with X hsmall hX
      have hu := (terminal_mass_bounds S (j+1) X (by omega) hX).1
      push_cast at hu
      linarith

end Collatz.Wave8.Quant

-- Kernel dependency audit for every public theorem.
#print axioms Collatz.Wave8.Harmonic.wrongLevels_eq_aliases
#print axioms Collatz.Wave8.Harmonic.bank_event_partition
#print axioms Collatz.Wave8.Harmonic.wrongLevels_subset_of_dvd
#print axioms Collatz.Wave8.Harmonic.precision_tradeoff
#print axioms Collatz.Wave8.Harmonic.hit_weight_of_one_sided_event
#print axioms Collatz.Wave8.Harmonic.hit_weight_of_event
#print axioms Collatz.Wave8.Harmonic.stopped_bankEvent_eq
#print axioms Collatz.Wave8.Harmonic.logDensityRatio_of_stopped_bank_event
#print axioms Collatz.Wave8.Harmonic.event_discrepancy_le_full
#print axioms Collatz.Wave8.Harmonic.weighted_moment_bound
#print axioms Collatz.Wave8.Harmonic.wrongLevel_moment
#print axioms Collatz.Wave8.Harmonic.odd_wrongLevel_tail
#print axioms Collatz.Wave8.Harmonic.odd_wrongLevel_moment
#print axioms Collatz.Wave8.Harmonic.ordinary_observation_eq_iter
#print axioms Collatz.Wave8.Harmonic.signed_clock_height
#print axioms Collatz.Wave8.Harmonic.million_intermediate_start_tail
#print axioms Collatz.Wave8.Harmonic.million_precision_sixteen
#print axioms Collatz.Wave8.Box.captured_at_exhaustion_iff
#print axioms Collatz.Wave8.Box.confined_miss_repeats
#print axioms Collatz.Wave8.Box.weighted_box_partition
#print axioms Collatz.Wave8.Box.minus_coverage_le_outside_cycles
#print axioms Collatz.Wave8.Box.signed_odd_bank_counts
#print axioms Collatz.Wave8.Box.signed_odd_bank_strict
#print axioms Collatz.Wave8.Box.signed_dyadic_family
#print axioms Collatz.Wave8.Box.positive_only_coverage_lower
#print axioms Collatz.Wave8.Harmonic.million_intermediate_moment
#print axioms Collatz.Wave8.Quant.passage_exponent
#print axioms Collatz.Wave8.Quant.prefix_exponent
#print axioms Collatz.Wave8.Quant.frozen_band_survival
#print axioms Collatz.Wave8.Quant.frozen_constant_exception
#print axioms Collatz.Wave8.Quant.moving_exception_bound
#print axioms Collatz.Wave8.Quant.log2_exception_bound
#print axioms Collatz.Wave8.Quant.log2_log2_exception_bound
#print axioms Collatz.Wave8.Quant.conjecture_of_root_log_density
#print axioms Collatz.Wave8.Quant.terminal_mass_bounds
#print axioms Collatz.Wave8.Quant.natural_zero_iff_terminal
