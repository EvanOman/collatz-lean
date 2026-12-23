import Collatz.Wave242.DualDoobStoppedDensity

/-!
# Module 5: Natural-Density Cliff Collapse (`238C` Theorem 1B + `240A` Errata 4.1c Patches)

Proves unconditionally from `(h_tao : TaoProp114)` that for EVERY downward-forward-invariant
subset `B ⊆ ℕ`:
  `LowerNatDensityZeroOdd B ↔ LowerLogDensityZeroOdd B`.

Structure:
- Section 1: Syracuse path words, `syrOffset = wordC ∘ revWord`, 2-adic cylinder uniqueness,
  and residue-class counting on `[X, 2X)`.
- Section 2: Good stopping event `GoodStart`, exact memoryless overshoot bound, quarter-moment
  slow-stopping bound, and combined bad-event bound `card_badStart_le`.
- Section 3: Exact pointwise transport into `[a₀, 3Y]` with `H_stopped` and block summation
  modulo `Q = 3^{n_max}`.
- Section 4: 1-step small-density propagation, top-down dyadic covering, `m`-fold overlapping
  polynomial band chaining, and `theorem_natural_density_cliff_collapse`.

Fully kernel-verified, zero custom axioms, zero continuous measure theory.
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Syracuse Words, `syrOffset = wordC ∘ revWord`, and 2-Adic Cylinder Counting -/

/-- Downward-forward-invariance under the odd Syracuse map `syrIter`. -/
def DownwardForwardInvariant (B : ℕ → Prop) : Prop :=
  ∀ n k : ℕ, Odd n → B n → syrIter k n < n → B (syrIter k n)

/-- Zero lower natural density on odd positive integers. -/
def LowerNatDensityZeroOdd (B : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    (((Finset.Icc 1 X).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ ε * (X : ℝ)

/-- Zero lower logarithmic density on odd positive integers. -/
def LowerLogDensityZeroOdd (B : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (n : ℝ)) ≤
      ε * Real.log (X : ℝ)

/-- Chronological length-`k` valuation word `(v_2(3 x_i + 1) - 1)_{0 ≤ i < k}` of `N`. -/
def syrWord (k N : ℕ) : Fin k → ℕ :=
  fun i => syrExp (syrIter i.val N) - 1

/-- Convert a valuation word `a : Fin k → ℕ` to the positive-valuation list `[a_0+1, ..., a_{k-1}+1]`. -/
def listOfWord {k : ℕ} (a : Fin k → ℕ) : List ℕ :=
  List.ofFn (fun i => a i + 1)

/-- Predicate: `N` realizes the chronological Syracuse valuation word `a : Fin k → ℕ`. -/
def HasSyrWord (k : ℕ) (a : Fin k → ℕ) (N : ℕ) : Prop :=
  syrPath k N = listOfWord a

theorem listOfWord_length {k : ℕ} (a : Fin k → ℕ) : (listOfWord a).length = k := by
  simp [listOfWord]

theorem listOfWord_cons {k : ℕ} (a₀ : ℕ) (a : Fin k → ℕ) :
    listOfWord (Fin.cons a₀ a) = (a₀ + 1) :: listOfWord a := by
  simp [listOfWord, List.ofFn_succ]

theorem listOfWord_sum {k : ℕ} (a : Fin k → ℕ) : (listOfWord a).sum = wordSum a := by
  induction k with
  | zero => simp [listOfWord, wordSum_zero]
  | succ k ih =>
    conv_lhs => rw [← Fin.cons_self_tail a, listOfWord_cons, List.sum_cons, ih (Fin.tail a)]
    conv_rhs => rw [← Fin.cons_self_tail a, wordSum_cons]

theorem revWord_cons {k : ℕ} (a₀ : ℕ) (a : Fin k → ℕ) :
    revWord (Fin.cons a₀ a) = Fin.snoc (revWord a) a₀ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [revWord]
  · intro j
    simp only [revWord, Fin.snoc_castSucc]
    have hrev : j.castSucc.rev = j.rev.succ := by
      ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [hrev, Fin.cons_succ]

/-- Exact algebraic bridge between `Collatz.Theory.syrOffset` (forward) and `wordC ∘ revWord` (backward). -/
theorem syrOffset_listOfWord {k : ℕ} (a : Fin k → ℕ) :
    syrOffset (listOfWord a) = wordC (revWord a) := by
  induction k with
  | zero => simp [listOfWord, syrOffset, wordC_zero]
  | succ k ih =>
    conv_lhs => rw [← Fin.cons_self_tail a, listOfWord_cons, syrOffset, listOfWord_length, ih]
    conv_rhs => rw [← Fin.cons_self_tail a, revWord_cons, wordC_snoc]
    ring

theorem hasSyrWord_syrWord {k N : ℕ} (hN : Odd N) : HasSyrWord k (syrWord k N) N := by
  induction k generalizing N with
  | zero => simp [HasSyrWord, syrPath, listOfWord]
  | succ k ih =>
    have hexp_pos : 0 < syrExp N := syrExp_pos (Nat.odd_iff.mp hN)
    have htail : Fin.tail (syrWord (k + 1) N) = syrWord k (syrStep N) := by
      ext i; simp [syrWord, Fin.tail, syrIter]
    unfold HasSyrWord
    rw [syrPath, ← Fin.cons_self_tail (syrWord (k + 1) N), listOfWord_cons, htail]
    congr 1
    · simp only [syrWord, Fin.val_zero, syrIter]; omega
    · exact ih (Nat.odd_iff.mpr (syrStep_odd N))

theorem syrWord_eq_of_hasSyrWord {k N : ℕ} {a : Fin k → ℕ} (hN : Odd N) (ha : HasSyrWord k a N) :
    syrWord k N = a := by
  have h1 : listOfWord (syrWord k N) = listOfWord a := (hasSyrWord_syrWord hN).symm.trans ha
  ext i
  have hget := congrArg (fun l => l[i.val]?) h1
  simp only [listOfWord, List.getElem?_ofFn, dite_eq_left i.isLt, Option.some.injEq] at hget
  have hi : (⟨i.val, i.isLt⟩ : Fin k) = i := rfl
  rw [hi] at hget
  omega

theorem prefixWord_syrWord {k n N : ℕ} (hkn : k ≤ n) :
    prefixWord k hkn (syrWord n N) = syrWord k N := by
  ext i; rfl

theorem syrAffine_of_hasSyrWord {k N : ℕ} {a : Fin k → ℕ} (ha : HasSyrWord k a N) :
    2 ^ wordSum a * syrIter k N = 3 ^ k * N + wordC (revWord a) := by
  have h := syrAffine k N
  rw [ha, listOfWord_sum, syrOffset_listOfWord] at h
  exact h

theorem wordY_revWord_of_hasSyrWord {k N : ℕ} {a : Fin k → ℕ} (ha : HasSyrWord k a N) :
    wordY k (revWord a) = (syrIter k N : ZMod (3 ^ k)) := by
  rw [wordY_eq_iff, wordSum_revWord]
  have haff := syrAffine_of_hasSyrWord ha
  have hcast := congrArg (fun m : ℕ => (m : ZMod (3 ^ k))) haff
  push_cast at hcast
  rw [three_pow_eq_zero_zmod, zero_mul, zero_add] at hcast
  exact hcast.symm

theorem sum_three_pow_lt (k : ℕ) : ∑ i : Fin k, 3 ^ i.val < 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ]
    simp only [Fin.val_castSucc]
    omega

theorem wordC_le_three_pow_mul_two_pow {k : ℕ} (u : Fin k → ℕ) :
    wordC u ≤ 3 ^ k * 2 ^ wordSum u := by
  unfold wordC
  calc ∑ i : Fin k, 3 ^ i.val * 2 ^ suffixSum u i
      ≤ ∑ i : Fin k, 3 ^ i.val * 2 ^ wordSum u := by
        refine Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ ?_)
        exact Nat.pow_le_pow_right (by decide) (by have := prefixSum_add_suffixSum u i; omega)
    _ = (∑ i : Fin k, 3 ^ i.val) * 2 ^ wordSum u := (Finset.sum_mul _ _ _).symm
    _ ≤ 3 ^ k * 2 ^ wordSum u := Nat.mul_le_mul_right _ (sum_three_pow_lt k).le

/-- Every length-`k` valuation word `a` uniquely determines `N` modulo `2 ^ (wordSum a + 1)`. -/
theorem syrWord_mod_pow_two_unique {k : ℕ} {a : Fin k → ℕ} {N₁ N₂ : ℕ}
    (h1 : Odd N₁) (h2 : Odd N₂) (ha1 : HasSyrWord k a N₁) (ha2 : HasSyrWord k a N₂) :
    N₁ ≡ N₂ [MOD 2 ^ (wordSum a + 1)] := by
  induction k generalizing N₁ N₂ with
  | zero =>
    rw [wordSum_zero, show 2 ^ (0 + 1) = 2 by decide, Nat.ModEq, Nat.odd_iff.mp h1, Nat.odd_iff.mp h2]
  | succ k ih =>
    have ha1' : syrExp N₁ = a 0 + 1 ∧ HasSyrWord k (Fin.tail a) (syrStep N₁) := by
      unfold HasSyrWord at ha1 ⊢
      rw [syrPath, ← Fin.cons_self_tail a, listOfWord_cons] at ha1
      exact List.cons.inj ha1
    have ha2' : syrExp N₂ = a 0 + 1 ∧ HasSyrWord k (Fin.tail a) (syrStep N₂) := by
      unfold HasSyrWord at ha2 ⊢
      rw [syrPath, ← Fin.cons_self_tail a, listOfWord_cons] at ha2
      exact List.cons.inj ha2
    have hih := ih (Nat.odd_iff.mpr (syrStep_odd N₁)) (Nat.odd_iff.mpr (syrStep_odd N₂)) ha1'.2 ha2'.2
    have hmul : 2 ^ (a 0 + 1) * syrStep N₁ ≡ 2 ^ (a 0 + 1) * syrStep N₂
        [MOD 2 ^ (a 0 + 1) * 2 ^ (wordSum (Fin.tail a) + 1)] :=
      Nat.ModEq.mul_left' (2 ^ (a 0 + 1)) hih
    have hpow : 2 ^ (a 0 + 1) * 2 ^ (wordSum (Fin.tail a) + 1) = 2 ^ (wordSum a + 1) := by
      rw [← pow_add]
      congr 1
      conv_rhs => rw [← Fin.cons_self_tail a, wordSum_cons]
      omega
    rw [hpow, ← ha1'.1, syrStep_factor N₁, ha1'.1, ← ha2'.1, syrStep_factor N₂] at hmul
    have h3 : 3 * N₁ ≡ 3 * N₂ [MOD 2 ^ (wordSum a + 1)] :=
      Nat.ModEq.add_right_cancel' 1 hmul
    have hcop : Nat.Coprime 3 (2 ^ (wordSum a + 1)) :=
      (by decide : Nat.Coprime 3 2).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm h3

/-- Prefix `u` plus a large next valuation `wordSum u + syrExp(U^n(N)) > A_max` uniquely
determines `N` modulo `2 ^ (A_max + 1)`. -/
theorem syrWord_prefix_high_exp_unique {n A_max : ℕ} {u : Fin n → ℕ}
    (hu : wordSum u ≤ A_max) {N₁ N₂ : ℕ}
    (hu1 : HasSyrWord n u N₁) (hu2 : HasSyrWord n u N₂)
    (he1 : A_max < wordSum u + syrExp (syrIter n N₁))
    (he2 : A_max < wordSum u + syrExp (syrIter n N₂)) :
    N₁ ≡ N₂ [MOD 2 ^ (A_max + 1)] := by
  have hdvd : ∀ N : ℕ, HasSyrWord n u N → A_max < wordSum u + syrExp (syrIter n N) →
      2 ^ (A_max + 1) ∣ 3 ^ (n + 1) * N + (3 * wordC (revWord u) + 2 ^ wordSum u) := by
    intro N hN he
    set m := A_max + 1 - wordSum u
    have hm_le : m ≤ syrExp (syrIter n N) := by omega
    have h2m : 2 ^ m ∣ 3 * syrIter n N + 1 :=
      (Nat.pow_dvd_pow 2 hm_le).trans (syrExp_exact (syrIter n N)).1
    have h2all : 2 ^ wordSum u * 2 ^ m ∣ 2 ^ wordSum u * (3 * syrIter n N + 1) :=
      Nat.mul_dvd_mul_left _ h2m
    have hpow : 2 ^ wordSum u * 2 ^ m = 2 ^ (A_max + 1) := by
      rw [← pow_add]; congr 1; omega
    have hrhs : 2 ^ wordSum u * (3 * syrIter n N + 1) =
        3 ^ (n + 1) * N + (3 * wordC (revWord u) + 2 ^ wordSum u) := by
      have haff := syrAffine_of_hasSyrWord hN
      calc 2 ^ wordSum u * (3 * syrIter n N + 1)
          = 3 * (2 ^ wordSum u * syrIter n N) + 2 ^ wordSum u := by ring
        _ = 3 * (3 ^ n * N + wordC (revWord u)) + 2 ^ wordSum u := by rw [haff]
        _ = 3 ^ (n + 1) * N + (3 * wordC (revWord u) + 2 ^ wordSum u) := by rw [pow_succ']; ring
    rwa [hpow, hrhs] at h2all
  have h1 := hdvd N₁ hu1 he1
  have h2 := hdvd N₂ hu2 he2
  have hmod : 3 ^ (n + 1) * N₁ + (3 * wordC (revWord u) + 2 ^ wordSum u) ≡
      3 ^ (n + 1) * N₂ + (3 * wordC (revWord u) + 2 ^ wordSum u) [MOD 2 ^ (A_max + 1)] := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
  have h3 := Nat.ModEq.add_right_cancel' (3 * wordC (revWord u) + 2 ^ wordSum u) hmod
  have hcop : Nat.Coprime (3 ^ (n + 1)) (2 ^ (A_max + 1)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm h3

/-- Any subset `S ⊆ Finset.Ico X (2 * X)` contained in a single residue class modulo `m ≥ 1`
has cardinality at most `X / m + 1` in `ℝ`. -/
theorem card_Ico_unique_mod_le {X m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Ico X (2 * X))
    (hmod : ∀ N₁ ∈ S, ∀ N₂ ∈ S, N₁ ≡ N₂ [MOD m]) :
    (S.card : ℝ) ≤ (X : ℝ) / (m : ℝ) + 1 := by
  by_cases hempty : S = ∅
  · subst hempty; simp; positivity
  · have hcard_nat : S.card ≤ X / m + 1 := by
      have hinj : Set.InjOn (fun N => (N - X) / m) (S : Set ℕ) := by
        intro N₁ h1 N₂ h2 heq
        have h1_Ico := Finset.mem_Ico.mp (hsub h1)
        have h2_Ico := Finset.mem_Ico.mp (hsub h2)
        have hm12 : N₁ ≡ N₂ [MOD m] := hmod N₁ h1 N₂ h2
        have hsub_mod : (N₁ - X) % m = (N₂ - X) % m := by
          have hadd : (N₁ - X) + X ≡ (N₂ - X) + X [MOD m] := by
            rwa [Nat.sub_add_cancel h1_Ico.1, Nat.sub_add_cancel h2_Ico.1]
          exact Nat.ModEq.add_right_cancel' X hadd
        have hrec1 := Nat.mod_add_div (N₁ - X) m
        have hrec2 := Nat.mod_add_div (N₂ - X) m
        dsimp only at heq
        rw [heq, hsub_mod] at hrec1
        omega
      have hmaps : Set.MapsTo (fun N => (N - X) / m) (S : Set ℕ)
          ((Finset.range (X / m + 1) : Finset ℕ) : Set ℕ) := by
        intro N hN
        have hIco := Finset.mem_Ico.mp (hsub hN)
        simp only [Finset.coe_range, Set.mem_Iio]
        have hlt : N - X < X := by omega
        have hle : (N - X) / m ≤ X / m := Nat.div_le_div_right hlt.le
        omega
      calc S.card = (S.image (fun N => (N - X) / m)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (X / m + 1)).card := Finset.card_le_card (fun y hy => by
            obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hy
            exact hmaps hN)
        _ = X / m + 1 := Finset.card_range _
    have hdiv_le : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self X m
    have hcast : (S.card : ℝ) ≤ ((X / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
    linarith

/-- Elementary 3-line word-count bound: any finset `S` of length-`k` words with `2^{wordSum a} ≤ B`
has cardinality `|S| ≤ B`. -/
theorem card_words_bounded_sum {k : ℕ} {B : ℝ} (hB : 0 ≤ B) (S : Finset (Fin k → ℕ))
    (hS : ∀ a ∈ S, (2 : ℝ) ^ wordSum a ≤ B) : (S.card : ℝ) ≤ B := by
  have h1 : (S.card : ℝ) ≤ B * ∑ a ∈ S, wordWeight a := by
    rw [Finset.mul_sum]
    calc (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ S, B * wordWeight a := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have h2 : (2 : ℝ) ^ wordSum a * wordWeight a = 1 := by
          unfold wordWeight; rw [← mul_pow]; norm_num
        have hle := mul_le_mul_of_nonneg_right (hS a ha) (wordWeight_nonneg a)
        linarith
  have h2 : ∑ a ∈ S, wordWeight a ≤ 1 := by
    calc ∑ a ∈ S, wordWeight a ≤ ∑' a : Fin k → ℕ, wordWeight a :=
          Summable.sum_le_tsum S (fun a _ => wordWeight_nonneg a) (summable_wordWeight k)
      _ = 1 := tsum_wordWeight k
  nlinarith

/-- Finite bounding box `[0, M_s]^k` containing all words with `wordSum a ≤ M_s`. -/
def wordBox (k M_s : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.range (M_s + 1))

theorem mem_wordBox_of_wordSum_le {k M_s : ℕ} {a : Fin k → ℕ} (h : wordSum a ≤ M_s) :
    a ∈ wordBox k M_s := by
  rw [wordBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : a i + 1 ≤ wordSum a :=
    Finset.single_le_sum (f := fun j : Fin k => a j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-! ## Section 2: Good Starting Event `GoodStart`, Memoryless Overshoot, & 3 Bad-Event Bounds -/

/-- Good first-passage event on `[X, 2X)_odd`:
stops within `n_max` steps, total valuation `≤ A_max`, and overshoot ratio `≥ 2^{-K}`. -/
def GoodStart (L : ℝ) (n_max A_max K : ℕ) (N : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ n_max ∧
    FirstPassage L n (syrWord n N) ∧
    wordSum (syrWord n N) ≤ A_max ∧
    (2 : ℝ)⁻¹ ^ K ≤ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum (syrWord n N)

/-- Exact memoryless geometric overshoot bound:
`∑_{n=1}^{n_max} P(a ∈ A_n(L) ∧ L * 3^n * 2^{-S(a)} < 2^{-K}) ≤ 2^{-K}`. -/
theorem sum_prob_overshoot_le {L : ℝ} (hL : 1 < L) (n_max K : ℕ) :
    ∑ n ∈ Finset.Icc 1 n_max,
      (∑' a : Fin n → ℕ,
        if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
        then wordWeight a else 0) ≤ (2 : ℝ)⁻¹ ^ K := by
  have hLpos : 0 < L := by linarith
  have hstep : ∀ n ∈ Finset.Icc 1 n_max,
      (∑' a : Fin n → ℕ,
        if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
        then wordWeight a else 0) ≤
      (2 : ℝ)⁻¹ ^ K * (∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0) := by
    intro n hn_mem
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let shiftK : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) :=
      fun a => Fin.snoc (Fin.init a) (a (Fin.last k) + K)
    have hshift_inj : Function.Injective shiftK := by
      intro a₁ a₂ heq
      have hinit : Fin.init a₁ = Fin.init a₂ := by
        have := congrArg Fin.init heq
        simpa [shiftK, Fin.init_snoc] using this
      have hlast : a₁ (Fin.last k) = a₂ (Fin.last k) := by
        have := congrArg (fun f => f (Fin.last k)) heq
        simp only [shiftK, Fin.snoc_last] at this
        omega
      rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, hinit, hlast]
    have hshift_wt : ∀ a : Fin (k + 1) → ℕ, wordWeight (shiftK a) = (2 : ℝ)⁻¹ ^ K * wordWeight a := by
      intro a
      have hsum : wordSum (shiftK a) = wordSum a + K := by
        conv_rhs => rw [← Fin.snoc_init_self a]
        dsimp only [shiftK]
        rw [wordSum_snoc, wordSum_snoc]
        omega
      simp only [wordWeight, hsum, pow_add]; ring
    have hpre : ∀ a : Fin (k + 1) → ℕ,
        FirstPassage L (k + 1) a →
        L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K →
        ∃ a' : Fin (k + 1) → ℕ, shiftK a' = a ∧ FirstPassage L (k + 1) a' := by
      intro a hfp hov
      have hprev : L⁻¹ < (3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum (Fin.init a) := by
        have h := hfp.2.1 k (Nat.lt_succ_self k)
        have heq : prefixWord k (Nat.le_succ k) a = Fin.init a := by ext i; rfl
        rwa [heq] at h
      have hsum_a : wordSum a = wordSum (Fin.init a) + (a (Fin.last k) + 1) := by
        conv_lhs => rw [← Fin.snoc_init_self a]
        exact wordSum_snoc (Fin.init a) (a (Fin.last k))
      have hK_le : K ≤ a (Fin.last k) := by
        by_contra hlt
        push Not at hlt
        have h1 : 1 < L * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum (Fin.init a)) := by
          have := mul_lt_mul_of_pos_left hprev hLpos
          rwa [mul_inv_cancel₀ hLpos.ne'] at this
        have h2 : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1) := by
          rw [inv_pow, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        have h3 : (2 : ℝ)⁻¹ ^ K < L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a := by
          rw [hsum_a, pow_succ (3 : ℝ) k, pow_add (2 : ℝ)⁻¹]
          have hbig : 1 < 3 * (L * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum (Fin.init a))) := by linarith
          have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1) := by positivity
          calc (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1) := h2
            _ = 1 * (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1) := (one_mul _).symm
            _ < (3 * (L * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum (Fin.init a)))) *
                (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1) := mul_lt_mul_of_pos_right hbig hpos
            _ = L * ((3 : ℝ) ^ k * 3) * ((2 : ℝ)⁻¹ ^ wordSum (Fin.init a) * (2 : ℝ)⁻¹ ^ (a (Fin.last k) + 1)) := by ring
        linarith
      let a' : Fin (k + 1) → ℕ := Fin.snoc (Fin.init a) (a (Fin.last k) - K)
      refine ⟨a', ?_, ?_⟩
      · dsimp only [shiftK, a']
        rw [Fin.init_snoc, Fin.snoc_last, Nat.sub_add_cancel hK_le, Fin.snoc_init_self]
      · refine ⟨by omega, ?_, ?_⟩
        · intro j hj
          have hpre_eq : prefixWord j hj.le a' = prefixWord j hj.le a := by
            ext i
            dsimp only [prefixWord, a']
            have hi : i.val < k := by omega
            have hcast : (⟨i.val, lt_of_lt_of_le i.isLt hj.le⟩ : Fin (k + 1)) =
                Fin.castSucc ⟨i.val, hi⟩ := rfl
            rw [hcast, Fin.snoc_castSucc]
            rfl
          rw [hpre_eq]
          exact hfp.2.1 j hj
        · have hsum' : wordSum a = wordSum a' + K := by
            rw [hsum_a]
            dsimp only [a']
            rw [wordSum_snoc]
            omega
          rw [hsum', pow_add (2 : ℝ)⁻¹] at hov
          have h2K_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
          have hcancel : L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a' < 1 := by
            have hov' : (L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a') * (2 : ℝ)⁻¹ ^ K <
                1 * (2 : ℝ)⁻¹ ^ K := by linarith
            exact lt_of_mul_lt_mul_right hov' h2K_pos.le
          have hmul := mul_lt_mul_of_pos_left hcancel (inv_pos.mpr hLpos)
          have hlhs : L⁻¹ * (L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a') =
              (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a' := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
          linarith
    -- Restrict `tsum` to `Set.range shiftK`, reindex by `Equiv.ofInjective shiftK hshift_inj`
    let f : (Fin (k + 1) → ℕ) → ℝ := fun a =>
      if FirstPassage L (k + 1) a ∧ L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
      then wordWeight a else 0
    have hsupp : Function.support f ⊆ Set.range shiftK := by
      intro a ha
      rw [Function.mem_support] at ha
      have hcond : FirstPassage L (k + 1) a ∧
          L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K := by
        by_contra hnot
        exact ha (ite_eq_right hnot)
      obtain ⟨a', ha', _⟩ := hpre a hcond.1 hcond.2
      exact ⟨a', ha'⟩
    have htsum_eq : (∑' a, f a) = ∑' a', f (shiftK a') := by
      rw [← tsum_subtype_eq_of_support_subset hsupp,
        ← (Equiv.ofInjective shiftK hshift_inj).tsum_eq]
      rfl
    change (∑' a, f a) ≤ _
    rw [htsum_eq, ← tsum_mul_left]
    have hsum_f' : Summable (fun a' => f (shiftK a')) :=
      Summable.of_nonneg_of_le
        (fun a' => by dsimp only [f]; split_ifs; exact wordWeight_nonneg _; exact le_rfl)
        (fun a' => by
          dsimp only [f]
          by_cases h1 : FirstPassage L (k + 1) (shiftK a') ∧
              L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum (shiftK a') < (2 : ℝ)⁻¹ ^ K
          · rw [ite_eq_left h1]
            obtain ⟨a'', ha'', hfp''⟩ := hpre (shiftK a') h1.1 h1.2
            have heq : a'' = a' := hshift_inj ha''
            subst heq
            rw [hshift_wt, ite_eq_left hfp'']
          · rw [ite_eq_right h1]
            exact mul_nonneg (by positivity)
              (by by_cases h2 : FirstPassage L (k + 1) a' <;> simp [h2, wordWeight_nonneg]))
        ((summable_wordWeight_ite (k + 1) (FirstPassage L (k + 1))).mul_left ((2 : ℝ)⁻¹ ^ K))
    refine Summable.tsum_le_tsum (fun a' => ?_) hsum_f'
      ((summable_wordWeight_ite (k + 1) (FirstPassage L (k + 1))).mul_left ((2 : ℝ)⁻¹ ^ K))
    dsimp only [f]
    by_cases h1 : FirstPassage L (k + 1) (shiftK a') ∧
        L * (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ wordSum (shiftK a') < (2 : ℝ)⁻¹ ^ K
    · rw [ite_eq_left h1]
      obtain ⟨a'', ha'', hfp''⟩ := hpre (shiftK a') h1.1 h1.2
      have heq : a'' = a' := hshift_inj ha''
      subst heq
      rw [hshift_wt, ite_eq_left hfp'']
    · rw [ite_eq_right h1]
      exact mul_nonneg (by positivity)
        (by by_cases h2 : FirstPassage L (k + 1) a' <;> simp [h2, wordWeight_nonneg])
  calc ∑ n ∈ Finset.Icc 1 n_max,
          (∑' a : Fin n → ℕ,
            if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
            then wordWeight a else 0)
      ≤ ∑ n ∈ Finset.Icc 1 n_max,
          (2 : ℝ)⁻¹ ^ K * (∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0) :=
        Finset.sum_le_sum hstep
    _ = (2 : ℝ)⁻¹ ^ K * ∑ n ∈ Finset.Icc 1 n_max,
          (∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ)⁻¹ ^ K * 1 := mul_le_mul_of_nonneg_left (sum_prob_firstPassage_le_one L n_max) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ K := mul_one _

/-- Quarter-moment Markov bound for Bad Event 1 (slow stopping):
for `L > 1` and `n_max : ℕ`, `P(2^{wordSum a} < L * 3^{n_max}) ≤ L^{1/4} * r4^{n_max}`. -/
theorem prob_slow_stop_le {L : ℝ} (hL : 1 < L) (n_max : ℕ) :
    (∑' a : Fin n_max → ℕ, if (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max then wordWeight a else 0) ≤
      L ^ (1 / 4 : ℝ) * r4 ^ n_max := by
  have hLpos : 0 < L := by linarith
  have hL4_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL4_pow : (L ^ (1 / 4 : ℝ)) ^ 4 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  have hq_gt1 : (1 : ℝ) < q4 := by linarith [q4_gt]
  have hqinv_pos : (0 : ℝ) < q4⁻¹ := inv_pos.mpr q4_pos
  have hqinv_lt2 : q4⁻¹ < 2 := by linarith [inv_lt_one_of_one_lt₀ hq_gt1]
  have hLp_pos : 0 < p4 ^ n_max * L ^ (1 / 4 : ℝ) := mul_pos (pow_pos p4_pos n_max) hL4_pos
  have hmarkov : ∀ a : Fin n_max → ℕ,
      (if (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max then wordWeight a else 0) ≤
        p4 ^ n_max * L ^ (1 / 4 : ℝ) * (wordWeight a * q4⁻¹ ^ wordSum a) := by
    intro a
    have hqpow_pos : 0 < q4 ^ wordSum a := pow_pos q4_pos (wordSum a)
    split_ifs with hlt
    · have h4 : (q4 ^ wordSum a) ^ 4 < (p4 ^ n_max * L ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← pow_mul, mul_comm (wordSum a) 4, pow_mul, q4_pow_four,
          mul_pow, ← pow_mul, mul_comm n_max 4, pow_mul, p4_pow_four, hL4_pow]
        linarith
      have hbase_le : q4 ^ wordSum a ≤ p4 ^ n_max * L ^ (1 / 4 : ℝ) := by
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt hLp_pos.le (by decide : 4 ≠ 0)
        linarith
      have hinv : (p4 ^ n_max * L ^ (1 / 4 : ℝ))⁻¹ ≤ q4⁻¹ ^ wordSum a := by
        rw [inv_pow]
        exact inv_anti₀ hqpow_pos hbase_le
      have hmul : 1 ≤ p4 ^ n_max * L ^ (1 / 4 : ℝ) * q4⁻¹ ^ wordSum a := by
        calc (1 : ℝ) = (p4 ^ n_max * L ^ (1 / 4 : ℝ)) * (p4 ^ n_max * L ^ (1 / 4 : ℝ))⁻¹ :=
              (mul_inv_cancel₀ hLp_pos.ne').symm
          _ ≤ (p4 ^ n_max * L ^ (1 / 4 : ℝ)) * q4⁻¹ ^ wordSum a :=
              mul_le_mul_of_nonneg_left hinv hLp_pos.le
      calc wordWeight a = 1 * wordWeight a := (one_mul _).symm
        _ ≤ (p4 ^ n_max * L ^ (1 / 4 : ℝ) * q4⁻¹ ^ wordSum a) * wordWeight a :=
            mul_le_mul_of_nonneg_right hmul (wordWeight_nonneg a)
        _ = p4 ^ n_max * L ^ (1 / 4 : ℝ) * (wordWeight a * q4⁻¹ ^ wordSum a) := by ring
    · exact mul_nonneg hLp_pos.le (mul_nonneg (wordWeight_nonneg a) (pow_nonneg hqinv_pos.le _))
  have hsum := summable_wordWeight_mul_pow (d := n_max) hqinv_pos.le hqinv_lt2
  have hmgf := wordWeight_mgf (d := n_max) hqinv_pos.le hqinv_lt2
  have hmgf_simp : q4⁻¹ / (2 - q4⁻¹) = (2 * q4 - 1)⁻¹ := by
    have hqne : q4 ≠ 0 := q4_pos.ne'
    have hdne : 2 * q4 - 1 ≠ 0 := two_q4_sub_one_pos.ne'
    have hdne2 : 2 - q4⁻¹ ≠ 0 := by
      have : (2 - q4⁻¹) * q4 = 2 * q4 - 1 := by field_simp
      intro hz; rw [hz, zero_mul] at this; exact hdne this.symm
    field_simp
  rw [hmgf_simp] at hmgf
  calc (∑' a : Fin n_max → ℕ, if (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max then wordWeight a else 0)
      ≤ ∑' a : Fin n_max → ℕ, p4 ^ n_max * L ^ (1 / 4 : ℝ) * (wordWeight a * q4⁻¹ ^ wordSum a) :=
        Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite n_max _) (hsum.mul_left _)
    _ = p4 ^ n_max * L ^ (1 / 4 : ℝ) * ∑' a : Fin n_max → ℕ, wordWeight a * q4⁻¹ ^ wordSum a :=
        tsum_mul_left
    _ = p4 ^ n_max * L ^ (1 / 4 : ℝ) * ((2 * q4 - 1)⁻¹) ^ n_max := by rw [hmgf]
    _ = L ^ (1 / 4 : ℝ) * (p4 * (2 * q4 - 1)⁻¹) ^ n_max := by rw [mul_pow]; ring
    _ = L ^ (1 / 4 : ℝ) * r4 ^ n_max := by rfl

/-- Combined upper bound on all 3 bad starting events (`¬ GoodStart`) in `[X, 2X)_odd`. -/
theorem card_badStart_le {L : ℝ} (hL : 1 < L) {n_max A_max K X : ℕ}
    (hn_max : 1 ≤ n_max) (hA_ge : L * (3 : ℝ) ^ n_max ≤ (2 : ℝ) ^ A_max) :
    (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)).card : ℝ) ≤
      (X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max + (2 : ℝ)⁻¹ ^ K) +
      L * (3 : ℝ) ^ n_max +
      (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) +
      (n_max : ℝ) * (2 : ℝ) ^ A_max := by
  have hLpos : 0 < L := by linarith
  have hLinv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
  let Bad := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)
  let Bad1 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ (2 : ℝ) ^ wordSum (syrWord n_max N) < L * (3 : ℝ) ^ n_max)
  let Bad2 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ ∃ n ∈ Finset.Icc 1 n_max, FirstPassage L n (syrWord n N) ∧ A_max < wordSum (syrWord n N))
  let Bad3 := (Finset.Ico X (2 * X)).filter (fun N =>
    Odd N ∧ ∃ n ∈ Finset.Icc 1 n_max, FirstPassage L n (syrWord n N) ∧
      wordSum (syrWord n N) ≤ A_max ∧
      L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum (syrWord n N) < (2 : ℝ)⁻¹ ^ K)
  -- Show `Bad ⊆ Bad1 ∪ Bad2 ∪ Bad3`
  have hsub : Bad ⊆ (Bad1 ∪ Bad2) ∪ Bad3 := by
    intro N hN
    simp only [Bad, Finset.mem_filter] at hN
    obtain ⟨hIco, hOdd, hNotGood⟩ := hN
    by_cases hstop : ∃ n : ℕ, 1 ≤ n ∧ n ≤ n_max ∧
        (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum (syrWord n N) ≤ L⁻¹
    · let n₀ := Nat.find hstop
      have hn₀_spec := Nat.find_spec hstop
      have hfp : FirstPassage L n₀ (syrWord n₀ N) := by
        refine ⟨hn₀_spec.1, ?_, hn₀_spec.2.2⟩
        intro j hj
        rw [prefixWord_syrWord hj.le]
        by_cases hj0 : j = 0
        · subst hj0; simp only [pow_zero, wordSum_zero, mul_one]; exact inv_lt_one_of_one_lt₀ hL
        · by_contra hle
          push Not at hle
          exact Nat.find_min hstop hj ⟨by omega, hj.le.trans hn₀_spec.2.1, hle⟩
      by_cases hA : wordSum (syrWord n₀ N) ≤ A_max
      · apply Finset.mem_union_right
        simp only [Bad3, Finset.mem_filter]
        refine ⟨hIco, hOdd, n₀, Finset.mem_Icc.mpr ⟨hn₀_spec.1, hn₀_spec.2.1⟩, hfp, hA, ?_⟩
        by_contra hge
        push Not at hge
        exact hNotGood ⟨n₀, hn₀_spec.1, hn₀_spec.2.1, hfp, hA, hge⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [Bad2, Finset.mem_filter]
        exact ⟨hIco, hOdd, n₀, Finset.mem_Icc.mpr ⟨hn₀_spec.1, hn₀_spec.2.1⟩, hfp, by omega⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp only [Bad1, Finset.mem_filter]
      refine ⟨hIco, hOdd, ?_⟩
      push Not at hstop
      have hgt := hstop n_max hn_max le_rfl
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ wordSum (syrWord n_max N) := by positivity
      have hmul := mul_lt_mul_of_pos_left hgt hLpos
      rw [mul_inv_cancel₀ hLpos.ne'] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul h2pos
      have hcancel : (2 : ℝ)⁻¹ ^ wordSum (syrWord n_max N) * (2 : ℝ) ^ wordSum (syrWord n_max N) = 1 := by
        rw [← mul_pow]; norm_num
      have hrhs : L * ((3 : ℝ) ^ n_max * (2 : ℝ)⁻¹ ^ wordSum (syrWord n_max N)) *
            (2 : ℝ) ^ wordSum (syrWord n_max N) = L * (3 : ℝ) ^ n_max := by
        calc _ = L * (3 : ℝ) ^ n_max * ((2 : ℝ)⁻¹ ^ wordSum (syrWord n_max N) *
                  (2 : ℝ) ^ wordSum (syrWord n_max N)) := by ring
          _ = L * (3 : ℝ) ^ n_max * 1 := by rw [hcancel]
          _ = L * (3 : ℝ) ^ n_max := mul_one _
      linarith
  -- Bound `Bad1`
  have hBad1 : (Bad1.card : ℝ) ≤ (X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max) + L * (3 : ℝ) ^ n_max := by
    let S₁ : Finset (Fin n_max → ℕ) := (wordBox n_max A_max).filter (fun a => (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max)
    have hBad1_part : Bad1 ⊆ S₁.biUnion (fun a => (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n_max a N)) := by
      intro N hN
      simp only [Bad1, Finset.mem_filter] at hN
      rw [Finset.mem_biUnion]
      refine ⟨syrWord n_max N, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨mem_wordBox_of_wordSum_le ?_, hN.2.2⟩
        have h2le : (2 : ℝ) ^ wordSum (syrWord n_max N) ≤ (2 : ℝ) ^ A_max := hN.2.2.le.trans hA_ge
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
      · exact Finset.mem_filter.mpr ⟨hN.1, hN.2.1, hasSyrWord_syrWord hN.2.1⟩
    have hcard_le : (Bad1.card : ℝ) ≤
        ∑ a ∈ S₁, (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n_max a N)).card : ℝ) := by
      have hnat := (Finset.card_le_card hBad1_part).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have heach : ∀ a ∈ S₁,
        (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n_max a N)).card : ℝ) ≤
          (X : ℝ) / 2 * wordWeight a + 1 := by
      intro a _
      have hmod := card_Ico_unique_mod_le (X := X) (m := 2 ^ (wordSum a + 1))
        (Nat.one_le_pow _ 2 (by decide))
        (S := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n_max a N))
        (Finset.filter_subset _ _)
        (fun N₁ h1 N₂ h2 =>
          syrWord_mod_pow_two_unique (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
            (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
      have hrew : (X : ℝ) / ((2 ^ (wordSum a + 1) : ℕ) : ℝ) = (X : ℝ) / 2 * wordWeight a := by
        unfold wordWeight; push_cast; rw [pow_succ, inv_pow]; ring
      rwa [hrew] at hmod
    have hS1_sum : ∑ a ∈ S₁, wordWeight a ≤ L ^ (1 / 4 : ℝ) * r4 ^ n_max := by
      calc ∑ a ∈ S₁, wordWeight a
          = ∑ a ∈ S₁, if (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max then wordWeight a else 0 := by
            refine Finset.sum_congr rfl (fun a ha => (ite_eq_left (Finset.mem_filter.mp ha).2).symm)
        _ ≤ ∑' a : Fin n_max → ℕ, if (2 : ℝ) ^ wordSum a < L * (3 : ℝ) ^ n_max then wordWeight a else 0 :=
            Summable.sum_le_tsum S₁
              (fun a _ => by split_ifs; exact wordWeight_nonneg a; exact le_rfl)
              (summable_wordWeight_ite n_max _)
        _ ≤ L ^ (1 / 4 : ℝ) * r4 ^ n_max := prob_slow_stop_le hL n_max
    have hS1_card : (S₁.card : ℝ) ≤ L * (3 : ℝ) ^ n_max :=
      card_words_bounded_sum (by positivity) S₁ (fun a ha => (Finset.mem_filter.mp ha).2.le)
    calc (Bad1.card : ℝ)
        ≤ ∑ a ∈ S₁, ((X : ℝ) / 2 * wordWeight a + 1) := hcard_le.trans (Finset.sum_le_sum heach)
      _ = (X : ℝ) / 2 * (∑ a ∈ S₁, wordWeight a) + (S₁.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max) + L * (3 : ℝ) ^ n_max := by
          have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
          nlinarith
  -- Bound `Bad2`
  have hBad2 : (Bad2.card : ℝ) ≤
      (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
    let Bad2_n (n : ℕ) : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun N =>
      Odd N ∧ FirstPassage L n (syrWord n N) ∧ A_max < wordSum (syrWord n N))
    have hpart2 : Bad2 ⊆ (Finset.Icc 1 n_max).biUnion Bad2_n := by
      intro N hN
      simp only [Bad2, Finset.mem_filter] at hN
      obtain ⟨hIco, hOdd, n, hn_mem, hfp, hA⟩ := hN
      exact Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨hIco, hOdd, hfp, hA⟩⟩
    have hle_sum : (Bad2.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 n_max, ((Bad2_n n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpart2).trans Finset.card_biUnion_le
    have heach_n : ∀ n ∈ Finset.Icc 1 n_max,
        ((Bad2_n n).card : ℝ) ≤ (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
      intro n hn_mem
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      have hn_le : n ≤ n_max := (Finset.mem_Icc.mp hn_mem).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let U : Finset (Fin k → ℕ) := (wordBox k A_max).filter (fun u => (2 : ℝ) ^ wordSum u < L * (3 : ℝ) ^ k)
      have hpart_u : Bad2_n (k + 1) ⊆ U.biUnion (fun u =>
          (Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ HasSyrWord k u N ∧ A_max < wordSum u + syrExp (syrIter k N))) := by
        intro N hN
        simp only [Bad2_n, Finset.mem_filter] at hN
        obtain ⟨hIco, hOdd, hfp, hA⟩ := hN
        let u := syrWord k N
        have hu_lt : (2 : ℝ) ^ wordSum u < L * (3 : ℝ) ^ k := by
          have hprev := hfp.2.1 k (Nat.lt_succ_self k)
          rw [prefixWord_syrWord (Nat.le_succ k)] at hprev
          have hmul := mul_lt_mul_of_pos_left hprev hLpos
          rw [mul_inv_cancel₀ hLpos.ne'] at hmul
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ wordSum u := by positivity
          have hmul2 := mul_lt_mul_of_pos_right hmul h2pos
          have hcancel : (2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u = 1 := by
            rw [← mul_pow]; norm_num
          have hrhs : L * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) * (2 : ℝ) ^ wordSum u = L * (3 : ℝ) ^ k := by
            calc _ = L * (3 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ wordSum u * (2 : ℝ) ^ wordSum u) := by ring
              _ = L * (3 : ℝ) ^ k * 1 := by rw [hcancel]
              _ = L * (3 : ℝ) ^ k := mul_one _
          linarith
        have hu_le_A : wordSum u ≤ A_max := by
          have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2le : (2 : ℝ) ^ wordSum u ≤ (2 : ℝ) ^ A_max := by nlinarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt; linarith
        have hsum_k1 : wordSum (syrWord (k + 1) N) = wordSum u + syrExp (syrIter k N) := by
          have hsnoc : syrWord (k + 1) N = Fin.snoc u (syrExp (syrIter k N) - 1) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [syrWord]
            · intro j; simp [u, syrWord, Fin.snoc_castSucc]
          have hexp_pos : 0 < syrExp (syrIter k N) := syrExp_pos (syrIter_odd k N (Nat.odd_iff.mp hOdd))
          rw [hsnoc, wordSum_snoc]; omega
        rw [Finset.mem_biUnion]
        refine ⟨u, Finset.mem_filter.mpr ⟨mem_wordBox_of_wordSum_le hu_le_A, hu_lt⟩,
          Finset.mem_filter.mpr ⟨hIco, hOdd, hasSyrWord_syrWord hOdd, by omega⟩⟩
      have hcard_u : ((Bad2_n (k + 1)).card : ℝ) ≤
          ∑ u ∈ U, (((Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ HasSyrWord k u N ∧ A_max < wordSum u + syrExp (syrIter k N))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart_u).trans Finset.card_biUnion_le
      have heach_u : ∀ u ∈ U,
          (((Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ HasSyrWord k u N ∧ A_max < wordSum u + syrExp (syrIter k N))).card : ℝ) ≤
          (X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1 := by
        intro u hu
        have hu_le_A : wordSum u ≤ A_max := by
          have hlt := (Finset.mem_filter.mp hu).2
          have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2le : (2 : ℝ) ^ wordSum u ≤ (2 : ℝ) ^ A_max := by nlinarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt; linarith
        have hmod := card_Ico_unique_mod_le (X := X) (m := 2 ^ (A_max + 1))
          (Nat.one_le_pow _ 2 (by decide))
          (S := (Finset.Ico X (2 * X)).filter (fun N =>
            Odd N ∧ HasSyrWord k u N ∧ A_max < wordSum u + syrExp (syrIter k N)))
          (Finset.filter_subset _ _)
          (fun N₁ h1 N₂ h2 =>
            syrWord_prefix_high_exp_unique hu_le_A
              (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.1
              (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2)
        simpa [Nat.cast_pow] using hmod
      have hU_card : (U.card : ℝ) ≤ L * (3 : ℝ) ^ n_max := by
        have h3le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) (by omega)
        exact card_words_bounded_sum (by positivity) U (fun u hu => by
          have hlt := (Finset.mem_filter.mp hu).2
          nlinarith)
      calc ((Bad2_n (k + 1)).card : ℝ)
          ≤ ∑ _u ∈ U, ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := hcard_u.trans (Finset.sum_le_sum heach_u)
        _ = (U.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
    calc (Bad2.card : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 n_max,
            (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) :=
          hle_sum.trans (Finset.sum_le_sum heach_n)
      _ = ((Finset.Icc 1 n_max).card : ℝ) * ((L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) := by
          rw [Nat.card_Icc]; simp [mul_assoc]
  -- Bound `Bad3`
  have hBad3 : (Bad3.card : ℝ) ≤ (X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K + (n_max : ℝ) * (2 : ℝ) ^ A_max := by
    let Bad3_n (n : ℕ) : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun N =>
      Odd N ∧ FirstPassage L n (syrWord n N) ∧ wordSum (syrWord n N) ≤ A_max ∧
        L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum (syrWord n N) < (2 : ℝ)⁻¹ ^ K)
    have hpart3 : Bad3 ⊆ (Finset.Icc 1 n_max).biUnion Bad3_n := by
      intro N hN
      simp only [Bad3, Finset.mem_filter] at hN
      obtain ⟨hIco, hOdd, n, hn_mem, hfp, hA, hov⟩ := hN
      exact Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨hIco, hOdd, hfp, hA, hov⟩⟩
    have hle_sum : (Bad3.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 n_max, ((Bad3_n n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpart3).trans Finset.card_biUnion_le
    have heach_n : ∀ n ∈ Finset.Icc 1 n_max,
        ((Bad3_n n).card : ℝ) ≤
          (X : ℝ) / 2 * (∑' a : Fin n → ℕ,
            if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
            then wordWeight a else 0) + (2 : ℝ) ^ A_max := by
      intro n _
      let S₃ : Finset (Fin n → ℕ) := (wordBox n A_max).filter (fun a =>
        FirstPassage L n a ∧ wordSum a ≤ A_max ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K)
      have hpart_a : Bad3_n n ⊆ S₃.biUnion (fun a =>
          (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n a N)) := by
        intro N hN
        simp only [Bad3_n, Finset.mem_filter] at hN
        obtain ⟨hIco, hOdd, hfp, hA, hov⟩ := hN
        exact Finset.mem_biUnion.mpr ⟨syrWord n N,
          Finset.mem_filter.mpr ⟨mem_wordBox_of_wordSum_le hA, hfp, hA, hov⟩,
          Finset.mem_filter.mpr ⟨hIco, hOdd, hasSyrWord_syrWord hOdd⟩⟩
      have hcard_a : ((Bad3_n n).card : ℝ) ≤
          ∑ a ∈ S₃, (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n a N)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart_a).trans Finset.card_biUnion_le
      have heach_a : ∀ a ∈ S₃,
          (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n a N)).card : ℝ) ≤
            (X : ℝ) / 2 * wordWeight a + 1 := by
        intro a _
        have hmod := card_Ico_unique_mod_le (X := X) (m := 2 ^ (wordSum a + 1))
          (Nat.one_le_pow _ 2 (by decide))
          (S := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ HasSyrWord n a N))
          (Finset.filter_subset _ _)
          (fun N₁ h1 N₂ h2 =>
            syrWord_mod_pow_two_unique (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
              (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
        have hrew : (X : ℝ) / ((2 ^ (wordSum a + 1) : ℕ) : ℝ) = (X : ℝ) / 2 * wordWeight a := by
          unfold wordWeight; push_cast; rw [pow_succ, inv_pow]; ring
        rwa [hrew] at hmod
      have hS3_sum : ∑ a ∈ S₃, wordWeight a ≤
          ∑' a : Fin n → ℕ,
            if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
            then wordWeight a else 0 := by
        calc ∑ a ∈ S₃, wordWeight a
            = ∑ a ∈ S₃,
                if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
                then wordWeight a else 0 := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              have hm := (Finset.mem_filter.mp ha).2
              exact (ite_eq_left ⟨hm.1, hm.2.2⟩).symm
          _ ≤ _ := Summable.sum_le_tsum S₃
              (fun a _ => by split_ifs; exact wordWeight_nonneg a; exact le_rfl)
              (summable_wordWeight_ite n _)
      have hS3_card : (S₃.card : ℝ) ≤ (2 : ℝ) ^ A_max :=
        card_words_bounded_sum (by positivity) S₃ (fun a ha =>
          pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp ha).2.2.1)
      calc ((Bad3_n n).card : ℝ)
          ≤ ∑ a ∈ S₃, ((X : ℝ) / 2 * wordWeight a + 1) := hcard_a.trans (Finset.sum_le_sum heach_a)
        _ = (X : ℝ) / 2 * (∑ a ∈ S₃, wordWeight a) + (S₃.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (X : ℝ) / 2 * (∑' a : Fin n → ℕ,
              if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
              then wordWeight a else 0) + (2 : ℝ) ^ A_max := by
            have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
            nlinarith
    calc (Bad3.card : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 n_max,
            ((X : ℝ) / 2 * (∑' a : Fin n → ℕ,
              if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
              then wordWeight a else 0) + (2 : ℝ) ^ A_max) :=
          hle_sum.trans (Finset.sum_le_sum heach_n)
      _ = (X : ℝ) / 2 * (∑ n ∈ Finset.Icc 1 n_max,
            ∑' a : Fin n → ℕ,
              if FirstPassage L n a ∧ L * (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a < (2 : ℝ)⁻¹ ^ K
              then wordWeight a else 0) + ((Finset.Icc 1 n_max).card : ℝ) * (2 : ℝ) ^ A_max := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K + (n_max : ℝ) * (2 : ℝ) ^ A_max := by
          rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
          have hov := sum_prob_overshoot_le hL n_max K
          have hX0 : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
          nlinarith
  have hunion_nat : Bad.card ≤ Bad1.card + Bad2.card + Bad3.card := by
    calc Bad.card ≤ ((Bad1 ∪ Bad2) ∪ Bad3).card := Finset.card_le_card hsub
      _ ≤ (Bad1 ∪ Bad2).card + Bad3.card := Finset.card_union_le _ _
      _ ≤ Bad1.card + Bad2.card + Bad3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hunion_real : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
    exact_mod_cast hunion_nat
  linarith

/-! ## Section 3: Exact Pointwise Transport & Block Summation Mod `Q = 3^{n_max}` -/

/-- Exact pointwise transport inequality:
on `B ∩ GoodStart ∩ [X, 2X)_odd`, the normalized count is bounded by the `H_stopped`-weighted
harmonic sum over `B ∩ [a₀, 3Y]_odd`. -/
theorem card_goodStart_B_le {B : ℕ → Prop} (hB : DownwardForwardInvariant B)
    {L : ℝ} (hL : 1 < L) {n_max A_max K X Y a₀ : ℕ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hLY : L = (X : ℝ) / (Y : ℝ))
    (h3Y_lt_X : 3 * Y < X) (ha₀_ge1 : 1 ≤ a₀)
    (ha₀_le : (a₀ : ℝ) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ))
    (hQ_le : 2 * (3 : ℝ) ^ n_max ≤ (a₀ : ℝ)) :
    (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)).card : ℝ) /
        (X : ℝ) ≤
      ∑ N' ∈ (Finset.Icc a₀ (3 * Y)).filter (fun m => Odd m ∧ B m),
        (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hLpos : 0 < L := by linarith
  have h3n_le_Y : (3 : ℝ) ^ n_max ≤ (Y : ℝ) := by
    have h2K : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h1 : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) ≤ (Y : ℝ) := by nlinarith
    linarith
  let S_good := (Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)
  let T := (Finset.Icc a₀ (3 * Y)).filter (fun m => Odd m ∧ B m)
  -- For each `N ∈ S_good`, extract stopping time `τ(N)` and image `N'(N) = syrIter (τ N) N`
  let τ (N : ℕ) : ℕ :=
    if h : GoodStart L n_max A_max K N then Nat.find h else 0
  have hτ_spec : ∀ N ∈ S_good,
      1 ≤ τ N ∧ τ N ≤ n_max ∧
      FirstPassage L (τ N) (syrWord (τ N) N) ∧
      wordSum (syrWord (τ N) N) ≤ A_max ∧
      (2 : ℝ)⁻¹ ^ K ≤ L * (3 : ℝ) ^ (τ N) * (2 : ℝ)⁻¹ ^ wordSum (syrWord (τ N) N) := by
    intro N hN
    have hG : GoodStart L n_max A_max K N := (Finset.mem_filter.mp hN).2.2.2
    dsimp only [τ]
    rw [dite_eq_left hG]
    exact Nat.find_spec hG
  -- Show for every `N ∈ S_good`, `syrIter (τ N) N ∈ T` and `1 / X ≤ (4 / N') * (3^n * wordWeight a)`
  have himage_prop : ∀ N ∈ S_good,
      syrIter (τ N) N ∈ T ∧
      (1 : ℝ) / (X : ℝ) ≤ (4 / (syrIter (τ N) N : ℝ)) *
        ((3 : ℝ) ^ (τ N) * wordWeight (syrWord (τ N) N)) := by
    intro N hN
    have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hN).1
    have hOdd := (Finset.mem_filter.mp hN).2.1
    have hBN := (Finset.mem_filter.mp hN).2.2.1
    obtain ⟨hn1, hn_le, hfp, _, hov⟩ := hτ_spec N hN
    set n := τ N
    set a := syrWord n N
    set N' := syrIter n N
    have hOdd' : Odd N' := Nat.odd_iff.mpr (syrIter_odd n N (Nat.odd_iff.mp hOdd))
    have haff := syrAffine_of_hasSyrWord (hasSyrWord_syrWord (k := n) hOdd)
    have haff_real : (2 : ℝ) ^ wordSum a * (N' : ℝ) =
        (3 : ℝ) ^ n * (N : ℝ) + (wordC (revWord a) : ℝ) := by exact_mod_cast haff
    have hC_le : (wordC (revWord a) : ℝ) ≤ (3 : ℝ) ^ n * (2 : ℝ) ^ wordSum a := by
      have h := wordC_le_three_pow_mul_two_pow (revWord a)
      rw [wordSum_revWord] at h
      exact_mod_cast h
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ wordSum a := by positivity
    have hcancel : (2 : ℝ) ^ wordSum a * wordWeight a = 1 := by
      unfold wordWeight; rw [← mul_pow]; norm_num
    have hN'_eq : (N' : ℝ) = ((3 : ℝ) ^ n * wordWeight a) * (N : ℝ) +
        (wordC (revWord a) : ℝ) * wordWeight a := by
      have hmul := congrArg (· * wordWeight a) haff_real
      calc (N' : ℝ) = ((2 : ℝ) ^ wordSum a * wordWeight a) * (N' : ℝ) := by rw [hcancel, one_mul]
        _ = (2 : ℝ) ^ wordSum a * (N' : ℝ) * wordWeight a := by ring
        _ = ((3 : ℝ) ^ n * (N : ℝ) + (wordC (revWord a) : ℝ)) * wordWeight a := hmul
        _ = ((3 : ℝ) ^ n * wordWeight a) * (N : ℝ) + (wordC (revWord a) : ℝ) * wordWeight a := by ring
    have hCwt_le : (wordC (revWord a) : ℝ) * wordWeight a ≤ (3 : ℝ) ^ n := by
      calc (wordC (revWord a) : ℝ) * wordWeight a
          ≤ ((3 : ℝ) ^ n * (2 : ℝ) ^ wordSum a) * wordWeight a :=
            mul_le_mul_of_nonneg_right hC_le (wordWeight_nonneg a)
        _ = (3 : ℝ) ^ n * ((2 : ℝ) ^ wordSum a * wordWeight a) := by ring
        _ = (3 : ℝ) ^ n := by rw [hcancel, mul_one]
    have h3n_le : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ n_max := pow_le_pow_right₀ (by norm_num) hn_le
    -- Lower bound `N' ≥ a₀`
    have hN'_ge_a0 : a₀ ≤ N' := by
      have hXleN : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hIco.1
      have h2K_Y : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) ≤ ((3 : ℝ) ^ n * wordWeight a) * (X : ℝ) := by
        have h1 : (2 : ℝ)⁻¹ ^ K ≤ ((X : ℝ) / (Y : ℝ)) * ((3 : ℝ) ^ n * wordWeight a) := by
          rw [← hLY]; unfold wordWeight; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hY_pos.le
        have hrhs : ((X : ℝ) / (Y : ℝ)) * ((3 : ℝ) ^ n * wordWeight a) * (Y : ℝ) =
            ((3 : ℝ) ^ n * wordWeight a) * (X : ℝ) := by field_simp
        linarith
      have hreal : (a₀ : ℝ) ≤ (N' : ℝ) := by
        have h0 : 0 ≤ (wordC (revWord a) : ℝ) * wordWeight a :=
          mul_nonneg (Nat.cast_nonneg _) (wordWeight_nonneg a)
        have hwt : 0 ≤ (3 : ℝ) ^ n * wordWeight a :=
          mul_nonneg (by positivity) (wordWeight_nonneg a)
        nlinarith
      exact_mod_cast hreal
    -- Upper bound `N' ≤ 3 * Y` and `N' < N`
    have hN'_le_3Y : N' ≤ 3 * Y := by
      have hNlt2X : (N : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hIco.2
      have hLinv_eq : L⁻¹ = (Y : ℝ) / (X : ℝ) := by rw [hLY, inv_div]
      have hratio : (3 : ℝ) ^ n * wordWeight a ≤ (Y : ℝ) / (X : ℝ) := by
        unfold wordWeight; linarith [hfp.2.2, hLinv_eq]
      have hterm1 : ((3 : ℝ) ^ n * wordWeight a) * (N : ℝ) ≤ 2 * (Y : ℝ) := by
        have h1 : ((3 : ℝ) ^ n * wordWeight a) * (N : ℝ) ≤ ((Y : ℝ) / (X : ℝ)) * (2 * (X : ℝ)) :=
          mul_le_mul hratio hNlt2X.le (by positivity) (by positivity)
        have h2 : ((Y : ℝ) / (X : ℝ)) * (2 * (X : ℝ)) = 2 * (Y : ℝ) := by field_simp
        linarith
      have hreal : (N' : ℝ) ≤ (3 * Y : ℕ) := by
        push_cast; linarith
      exact_mod_cast hreal
    have hN'_lt_N : N' < N := by omega
    have hBN' : B N' := hB N n hOdd hBN hN'_lt_N
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN'_ge_a0, hN'_le_3Y⟩, hOdd', hBN'⟩, ?_⟩
    -- Weight bound `1 / X ≤ (4 / N') * (3^n * wordWeight a)`
    have hhalf : (N' : ℝ) / 2 ≤ ((3 : ℝ) ^ n * wordWeight a) * (2 * (X : ℝ)) := by
      have hNlt2X : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hIco.2.le
      have ha0_le_N' : (a₀ : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'_ge_a0
      have hC_half : (wordC (revWord a) : ℝ) * wordWeight a ≤ (N' : ℝ) / 2 := by linarith
      have hwt : 0 ≤ (3 : ℝ) ^ n * wordWeight a := mul_nonneg (by positivity) (wordWeight_nonneg a)
      nlinarith
    rw [div_le_iff₀ hX_pos]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 / (N' : ℝ))
    have hl : (2 / (N' : ℝ)) * ((N' : ℝ) / 2) = 1 := by field_simp
    have hr : (2 / (N' : ℝ)) * (((3 : ℝ) ^ n * wordWeight a) * (2 * (X : ℝ))) =
        4 / (N' : ℝ) * ((3 : ℝ) ^ n * wordWeight a) * (X : ℝ) := by ring
    linarith
  -- Group `S_good` by `(N', n) ∈ T ×ˢ Finset.Icc 1 n_max`
  let grp (p : ℕ × ℕ) : Finset ℕ := S_good.filter (fun N => syrIter (τ N) N = p.1 ∧ τ N = p.2)
  have hpart : S_good = (T ×ˢ Finset.Icc 1 n_max).biUnion grp := by
    ext N
    simp only [Finset.mem_biUnion, Finset.mem_product, grp, Finset.mem_filter]
    constructor
    · intro hN
      refine ⟨(syrIter (τ N) N, τ N),
        ⟨(himage_prop N hN).1, Finset.mem_Icc.mpr ⟨(hτ_spec N hN).1, (hτ_spec N hN).2.1⟩⟩,
        hN, rfl, rfl⟩
    · rintro ⟨_, _, hN, _, _⟩; exact hN
  have hdisj : Set.PairwiseDisjoint (↑(T ×ˢ Finset.Icc 1 n_max) : Set (ℕ × ℕ)) grp := by
    intro p₁ _ p₂ _ hne
    show Disjoint (grp p₁) (grp p₂)
    rw [Finset.disjoint_left]
    intro N h1 h2
    simp only [grp, Finset.mem_filter] at h1 h2
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  -- For each `(N', n)`, `syrWord n` is injective on `grp (N', n)` and yields the exact `H_stopped` term!
  have hgrp_bound : ∀ N' ∈ T, ∀ n ∈ Finset.Icc 1 n_max,
      ((grp (N', n)).card : ℝ) / (X : ℝ) ≤
        (4 / (N' : ℝ)) *
          (if hn : n ≤ n_max then
            (3 : ℝ) ^ n * ∑' a : Fin n → ℕ,
              if FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn (N' : ZMod (3 ^ n_max))
              then wordWeight a else 0
          else 0) := by
    intro N' hN' n hn_mem
    have hn_le : n ≤ n_max := (Finset.mem_Icc.mp hn_mem).2
    rw [dite_eq_left hn_le]
    have hinj : Set.InjOn (syrWord n) (grp (N', n) : Set ℕ) := by
      intro N₁ h1 N₂ h2 heq
      simp only [grp, Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
      have hOdd1 : Odd N₁ := (Finset.mem_filter.mp h1.1).2.1
      have hOdd2 : Odd N₂ := (Finset.mem_filter.mp h2.1).2.1
      have haff1 := syrAffine_of_hasSyrWord (hasSyrWord_syrWord (k := n) hOdd1)
      have haff2 := syrAffine_of_hasSyrWord (hasSyrWord_syrWord (k := n) hOdd2)
      have hiter1 : syrIter n N₁ = N' := h1.2.2 ▸ h1.2.1
      have hiter2 : syrIter n N₂ = N' := h2.2.2 ▸ h2.2.1
      rw [hiter1, heq] at haff1
      rw [hiter2] at haff2
      have h3eq : 3 ^ n * N₁ = 3 ^ n * N₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h3eq
    have himg_cond : ∀ a ∈ (grp (N', n)).image (syrWord n),
        FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn_le (N' : ZMod (3 ^ n_max)) := by
      intro a ha
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp ha
      simp only [grp, Finset.mem_filter] at hN
      obtain ⟨hNS, hiter, hτn⟩ := hN
      have hOdd : Odd N := (Finset.mem_filter.mp hNS).2.1
      have hfp : FirstPassage L n (syrWord n N) := hτn ▸ (hτ_spec N hNS).2.2.1
      have hiter' : syrIter n N = N' := hτn ▸ hiter
      refine ⟨hfp, ?_⟩
      rw [wordY_revWord_of_hasSyrWord (hasSyrWord_syrWord (k := n) hOdd), hiter', map_natCast]
    calc ((grp (N', n)).card : ℝ) / (X : ℝ)
        = ∑ _N ∈ grp (N', n), (1 : ℝ) / (X : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ N ∈ grp (N', n), (4 / (N' : ℝ)) * ((3 : ℝ) ^ n * wordWeight (syrWord n N)) := by
            refine Finset.sum_le_sum (fun N hN => ?_)
            simp only [grp, Finset.mem_filter] at hN
            have h := (himage_prop N hN.1).2
            rwa [hN.2.1, hN.2.2] at h
      _ = (4 / (N' : ℝ)) * ((3 : ℝ) ^ n * ∑ N ∈ grp (N', n), wordWeight (syrWord n N)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (4 / (N' : ℝ)) * ((3 : ℝ) ^ n * ∑ a ∈ (grp (N', n)).image (syrWord n), wordWeight a) := by
            rw [Finset.sum_image (fun N₁ h1 N₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ (4 / (N' : ℝ)) * ((3 : ℝ) ^ n * ∑' a : Fin n → ℕ,
            if FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn_le (N' : ZMod (3 ^ n_max))
            then wordWeight a else 0) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            calc ∑ a ∈ (grp (N', n)).image (syrWord n), wordWeight a
                = ∑ a ∈ (grp (N', n)).image (syrWord n),
                    if FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn_le (N' : ZMod (3 ^ n_max))
                    then wordWeight a else 0 :=
                  Finset.sum_congr rfl (fun a ha => (ite_eq_left (himg_cond a ha)).symm)
              _ ≤ _ := Summable.sum_le_tsum _
                  (fun a _ => by split_ifs; exact wordWeight_nonneg a; exact le_rfl)
                  (summable_wordWeight_ite n _)
  calc (S_good.card : ℝ) / (X : ℝ)
      = (((T ×ˢ Finset.Icc 1 n_max).biUnion grp).card : ℝ) / (X : ℝ) := by rw [hpart]
    _ = (∑ p ∈ T ×ˢ Finset.Icc 1 n_max, ((grp p).card : ℝ)) / (X : ℝ) := by
        rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    _ = ∑ p ∈ T ×ˢ Finset.Icc 1 n_max, ((grp p).card : ℝ) / (X : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    _ = ∑ N' ∈ T, ∑ n ∈ Finset.Icc 1 n_max, ((grp (N', n)).card : ℝ) / (X : ℝ) :=
        Finset.sum_product _ _ _
    _ ≤ ∑ N' ∈ T, ∑ n ∈ Finset.Icc 1 n_max,
          (4 / (N' : ℝ)) *
            (if hn : n ≤ n_max then
              (3 : ℝ) ^ n * ∑' a : Fin n → ℕ,
                if FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn (N' : ZMod (3 ^ n_max))
                then wordWeight a else 0
            else 0) := Finset.sum_le_sum (fun N' hN' => Finset.sum_le_sum (hgrp_bound N' hN'))
    _ = ∑ N' ∈ T, (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max)) := by
        refine Finset.sum_congr rfl (fun N' _ => ?_)
        rw [← Finset.mul_sum, H_stopped_eq_forward]

/-- Exact periodic block summation modulo `Q`:
for `1 ≤ Q ≤ a₀ ≤ b₀` and nonnegative `g : ZMod Q → ℝ` with average `≤ I_tail`,
`∑_{N' ∈ [a₀, b₀]} g(N' mod Q) / N' ≤ (1 + log(b₀ / a₀)) * I_tail`. -/
theorem block_sum_tail_le {Q a₀ b₀ : ℕ} [NeZero Q] (hQ : 1 ≤ Q) (ha₀ : 1 ≤ a₀) (hQa : Q ≤ a₀)
    (hab : a₀ ≤ b₀) (g : ZMod Q → ℝ) (hg : ∀ r, 0 ≤ g r)
    {I_tail : ℝ} (hI : ((Q : ℝ)⁻¹ * ∑ r : ZMod Q, g r) ≤ I_tail) :
    ∑ N' ∈ Finset.Icc a₀ b₀, (1 / (N' : ℝ)) * g (N' : ZMod Q) ≤
      (1 + Real.log ((b₀ : ℝ) / (a₀ : ℝ))) * I_tail := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have ha₀pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
  have hb₀pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  have hI0 : 0 ≤ I_tail := (mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => hg r))).trans hI
  set K_blk := (b₀ - a₀) / Q
  let blk (k : ℕ) : Finset ℕ := Finset.Ico (a₀ + k * Q) (a₀ + (k + 1) * Q)
  have hcov : Finset.Icc a₀ b₀ ⊆ (Finset.range (K_blk + 1)).biUnion blk := by
    intro N' hN'
    simp only [Finset.mem_Icc] at hN'
    rw [Finset.mem_biUnion]
    refine ⟨(N' - a₀) / Q, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
    · have : (N' - a₀) / Q ≤ (b₀ - a₀) / Q := Nat.div_le_div_right (by omega)
      omega
    · have h1 := Nat.div_mul_le_self (N' - a₀) Q
      have h2 : N' - a₀ < ((N' - a₀) / Q + 1) * Q := by
        have := Nat.mod_add_div (N' - a₀) Q
        have hmod : (N' - a₀) % Q < Q := Nat.mod_lt _ (by omega)
        nlinarith
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_blk + 1)) : Set ℕ) blk := by
    intro k₁ _ k₂ _ hne
    show Disjoint (blk k₁) (blk k₂)
    rw [Finset.disjoint_left]
    intro N' h1 h2
    simp only [blk, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * Q ≤ k₂ * Q := Nat.mul_le_mul_right Q (by omega)
      omega
    · have : (k₂ + 1) * Q ≤ k₁ * Q := Nat.mul_le_mul_right Q (by omega)
      omega
  -- Sum over any complete block of length `Q` equals `∑ r : ZMod Q, g r`
  have hblk_sum : ∀ start : ℕ,
      ∑ N' ∈ Finset.Ico start (start + Q), g (N' : ZMod Q) = ∑ r : ZMod Q, g r := by
    intro start
    refine Finset.sum_nbij (fun N' => (N' : ZMod Q)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro N₁ h1 N₂ h2 heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at h1 h2
      have hmod : N₁ % Q = N₂ % Q := by
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast, ZMod.val_natCast] at this
      have hsub : (N₁ - start) % Q = (N₂ - start) % Q := by
        have hadd : (N₁ - start) + start ≡ (N₂ - start) + start [MOD Q] := by
          rwa [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h2.1]
        exact Nat.ModEq.add_right_cancel' start hadd
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    · intro r _
      let j : ℕ := (r - (start : ZMod Q)).val
      have hj_lt : j < Q := ZMod.val_lt _
      refine ⟨start + j, by simp only [Finset.coe_Ico, Set.mem_Ico]; omega, ?_⟩
      dsimp only
      push_cast
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    · intro _ _; rfl
  -- Bound each block `k`
  have hblk_le : ∀ k : ℕ,
      ∑ N' ∈ blk k, (1 / (N' : ℝ)) * g (N' : ZMod Q) ≤
        ((Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)) * I_tail := by
    intro k
    have hstart_pos : (0 : ℝ) < ((a₀ + k * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + k * Q)
    have hblk_eq : blk k = Finset.Ico (a₀ + k * Q) ((a₀ + k * Q) + Q) := by
      dsimp only [blk]; congr 1; ring
    calc ∑ N' ∈ blk k, (1 / (N' : ℝ)) * g (N' : ZMod Q)
        ≤ ∑ N' ∈ blk k, (1 / ((a₀ + k * Q : ℕ) : ℝ)) * g (N' : ZMod Q) := by
          refine Finset.sum_le_sum (fun N' hN' => ?_)
          have hge : a₀ + k * Q ≤ N' := (Finset.mem_Ico.mp hN').1
          have hinv : 1 / (N' : ℝ) ≤ 1 / ((a₀ + k * Q : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hstart_pos (by exact_mod_cast hge)
          exact mul_le_mul_of_nonneg_right hinv (hg _)
      _ = (1 / ((a₀ + k * Q : ℕ) : ℝ)) * ∑ N' ∈ blk k, g (N' : ZMod Q) := (Finset.mul_sum _ _ _).symm
      _ = (1 / ((a₀ + k * Q : ℕ) : ℝ)) * ∑ r : ZMod Q, g r := by rw [hblk_eq, hblk_sum]
      _ = ((Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)) * ((Q : ℝ)⁻¹ * ∑ r : ZMod Q, g r) := by field_simp
      _ ≤ ((Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)) * I_tail :=
          mul_le_mul_of_nonneg_left hI (by positivity)
  -- Telescoping bound on `∑_{k=0}^{K_blk} Q / (a₀ + k Q)`
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ) ≤
        (Q : ℝ) / (a₀ : ℝ) + Real.log (((a₀ + m * Q : ℕ) : ℝ) / (a₀ : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp [Real.log_one, div_self ha₀pos.ne']
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hx_pos : (0 : ℝ) < ((a₀ + m * Q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a₀ + m * Q)
      have hxQ_pos : (0 : ℝ) < ((a₀ + (m + 1) * Q : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < a₀ + (m + 1) * Q)
      have hstep_log : (Q : ℝ) / ((a₀ + (m + 1) * Q : ℕ) : ℝ) ≤
          Real.log (((a₀ + (m + 1) * Q : ℕ) : ℝ) / (a₀ : ℝ)) -
          Real.log (((a₀ + m * Q : ℕ) : ℝ) / (a₀ : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos hxQ_pos)
        rw [Real.log_div hx_pos.ne' hxQ_pos.ne'] at hlog
        have hdiff : 1 - ((a₀ + m * Q : ℕ) : ℝ) / ((a₀ + (m + 1) * Q : ℕ) : ℝ) =
            (Q : ℝ) / ((a₀ + (m + 1) * Q : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [Real.log_div hxQ_pos.ne' ha₀pos.ne', Real.log_div hx_pos.ne' ha₀pos.ne']
        linarith
      linarith
  have hQa_le1 : (Q : ℝ) / (a₀ : ℝ) ≤ 1 := by
    rw [div_le_one ha₀pos]; exact_mod_cast hQa
  have hlog_le : Real.log (((a₀ + K_blk * Q : ℕ) : ℝ) / (a₀ : ℝ)) ≤ Real.log ((b₀ : ℝ) / (a₀ : ℝ)) := by
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ ha₀pos.le
    have hle_nat : a₀ + K_blk * Q ≤ b₀ := by
      dsimp only [K_blk]
      have := Nat.div_mul_le_self (b₀ - a₀) Q
      omega
    exact_mod_cast hle_nat
  calc ∑ N' ∈ Finset.Icc a₀ b₀, (1 / (N' : ℝ)) * g (N' : ZMod Q)
      ≤ ∑ N' ∈ (Finset.range (K_blk + 1)).biUnion blk, (1 / (N' : ℝ)) * g (N' : ZMod Q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun N' _ _ => mul_nonneg (by positivity) (hg _))
    _ = ∑ k ∈ Finset.range (K_blk + 1), ∑ N' ∈ blk k, (1 / (N' : ℝ)) * g (N' : ZMod Q) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range (K_blk + 1), ((Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)) * I_tail :=
        Finset.sum_le_sum (fun k _ => hblk_le k)
    _ = (∑ k ∈ Finset.range (K_blk + 1), (Q : ℝ) / ((a₀ + k * Q : ℕ) : ℝ)) * I_tail :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + Real.log ((b₀ : ℝ) / (a₀ : ℝ))) * I_tail :=
        mul_le_mul_of_nonneg_right (by linarith [htele K_blk, hQa_le1, hlog_le]) hI0

/-! ## Section 4: 1-Step Propagation, Top-Down Dyadic Covering, `m`-Fold Chaining, & Cliff Collapse -/

/-- Elementary `rpow` decay: for `c > 0`, `A ≥ 0`, `ε > 0`, `A * X^{-c} ≤ ε` for all large `X`. -/
private theorem exists_rpow_neg_le {c A ε : ℝ} (hc : 0 < c) (_hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → A * (X : ℝ) ^ (-c) ≤ ε := by
  set B : ℝ := max 1 (A / ε)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨X₀', hX₀'⟩ := exists_nat_gt (Real.exp (Real.log B / c))
  refine ⟨max 2 X₀', le_max_left _ _, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt : Real.exp (Real.log B / c) < (X : ℝ) :=
    lt_of_lt_of_le hX₀' (by exact_mod_cast (le_max_right 2 X₀').trans hX)
  have hlog : Real.log B / c < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt
    rwa [Real.log_exp] at this
  have hmul : Real.log B < c * Real.log (X : ℝ) := by
    have := (div_lt_iff₀ hc).mp hlog
    linarith
  have hB_le : B ≤ (X : ℝ) ^ c := by
    have h1 := Real.exp_le_exp.mpr hmul.le
    rw [Real.exp_log hB_pos] at h1
    rwa [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ)) c]
  have hXc_pos : 0 < (X : ℝ) ^ c := Real.rpow_pos_of_pos hX_pos c
  have hA_le : A ≤ ε * (X : ℝ) ^ c := by
    have h1 : A / ε ≤ B := le_max_right _ _
    have h2 : A / ε ≤ (X : ℝ) ^ c := h1.trans hB_le
    have h3 := mul_le_mul_of_nonneg_left h2 hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h3
  rw [Real.rpow_neg hX_pos.le]
  calc A * ((X : ℝ) ^ c)⁻¹
      ≤ (ε * (X : ℝ) ^ c) * ((X : ℝ) ^ c)⁻¹ := mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ = ε * ((X : ℝ) ^ c * ((X : ℝ) ^ c)⁻¹) := by ring
    _ = ε := by rw [mul_inv_cancel₀ hXc_pos.ne', mul_one]

/-- Elementary `log` vs `rpow` bound: for `c > 0`, `Real.log X ≤ X^c` for all large `X`. -/
private theorem exists_log_le_rpow {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → Real.log (X : ℝ) ≤ (X : ℝ) ^ c := by
  obtain ⟨X₀, hX₀2, hbound⟩ := exists_rpow_neg_le (c := c / 2) (A := 2 / c) (ε := 1)
    (half_pos hc) (by positivity) one_pos
  refine ⟨X₀, hX₀2, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h1 : Real.log ((X : ℝ) ^ (c / 2)) ≤ (X : ℝ) ^ (c / 2) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (c / 2))]
  rw [Real.log_rpow hX_pos] at h1
  have hlog_le : Real.log (X : ℝ) ≤ (2 / c) * (X : ℝ) ^ (c / 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c)
    have hl : (2 / c) * (c / 2 * Real.log (X : ℝ)) = Real.log (X : ℝ) := by field_simp
    linarith
  have h2 : (2 / c) * (X : ℝ) ^ (-(c / 2)) ≤ 1 := hbound X hX
  have hXc : (X : ℝ) ^ c = (X : ℝ) ^ (c / 2) * (X : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  have hmul2 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hX_pos c).le
  have hl2 : (2 / c) * (X : ℝ) ^ (-(c / 2)) * (X : ℝ) ^ c = (2 / c) * (X : ℝ) ^ (c / 2) := by
    rw [mul_assoc, ← Real.rpow_add hX_pos]
    congr 2; ring
  linarith

/-- Concrete rational-power bounds: `(24 / 25)^17 < 1/2` and `3^5 < 2^8`. -/
private theorem r4_pow_17_lt_half : r4 ^ 17 < (1 / 2 : ℝ) := by
  have h1 : r4 ^ 17 ≤ (24 / 25 : ℝ) ^ 17 := pow_le_pow_left₀ r4_nonneg r4_le_bound 17
  have h2 : (24 / 25 : ℝ) ^ 17 < 1 / 2 := by norm_num
  linarith

private theorem three_pow_five_lt_two_pow_eight : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num

/-- Bundled asymptotic parameter bounds and BadStart ratio bound for 1-step dyadic propagation. -/
private theorem one_step_dyadic_setup {ε' : ℝ} (hε' : 0 < ε') (K : ℕ) (hK : (2 : ℝ)⁻¹ ^ K < ε' / 4) :
    ∃ X_min : ℕ, 1024 ≤ X_min ∧ ∀ Y X : ℕ, X_min ≤ Y →
      (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) →
      let L : ℝ := (X : ℝ) / (Y : ℝ)
      let n_max : ℕ := Nat.floor (Real.log (X : ℝ) / (4 * Real.log 2))
      let A_max : ℕ := Nat.floor (3 * Real.log (X : ℝ) / (5 * Real.log 2))
      let a₀ : ℕ := Nat.floor ((2 : ℝ)⁻¹ ^ K * (Y : ℝ))
      1 < L ∧ 1 ≤ n_max ∧ 3 * Y < X ∧ 1 ≤ a₀ ∧
      (2 : ℝ)⁻¹ ^ K * (Y : ℝ) / 2 ≤ (a₀ : ℝ) ∧
      (a₀ : ℝ) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) ∧
      2 * (3 : ℝ) ^ n_max ≤ (a₀ : ℝ) ∧
      (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)).card : ℝ) /
        (X : ℝ) ≤ ε' / 2 := by
  obtain ⟨X₁, _, hE1⟩ := exists_rpow_neg_le (c := 3 / 1360) (A := 2) (ε := ε' / 16)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨X₂, _, hE2⟩ := exists_rpow_neg_le (c := 11 / 20) (A := 1) (ε := ε' / 16)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨X₃, _, hE3⟩ := exists_rpow_neg_le (c := 1 / 10) (A := 2) (ε := ε' / 16)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨X₄, _, hE4⟩ := exists_rpow_neg_le (c := 7 / 20) (A := 1) (ε := ε' / 16)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨X₅, _, hlog5⟩ := exists_log_le_rpow (c := 1 / 20) (by norm_num)
  obtain ⟨X₆, _, h3Y_X⟩ := exists_rpow_neg_le (c := 1 / 50) (A := 4) (ε := 1)
    (by norm_num) (by norm_num) one_pos
  obtain ⟨X₇, _, hQ_a0⟩ := exists_rpow_neg_le (c := 11 / 20) (A := 4 * (2 : ℝ) ^ K) (ε := 1)
    (by norm_num) (by positivity) one_pos
  obtain ⟨X₈, _, hA_cut⟩ := exists_rpow_neg_le (c := 3 / 20) (A := 2) (ε := 1)
    (by norm_num) (by norm_num) one_pos
  obtain ⟨X₉, _, ha0_2⟩ := exists_rpow_neg_le (c := 19 / 20) (A := 4 * (2 : ℝ) ^ K) (ε := 1)
    (by norm_num) (by positivity) one_pos
  set X_min : ℕ := max (max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ X₆) (max X₇ X₈))) (max X₉ 1024)
  refine ⟨X_min, (le_max_right X₉ 1024).trans (le_max_right _ _), ?_⟩
  intro Y X hY hX_lo hX_hi
  dsimp only
  have hY_ge1024 : 1024 ≤ Y := ((le_max_right X₉ 1024).trans (le_max_right _ _)).trans hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hX_ge_Y : Y ≤ X := by
    have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (50 / 49 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
    exact_mod_cast h1.trans hX_lo
  have hX_ge_min : X_min ≤ X := hY.trans hX_ge_Y
  have hX_ge1024 : 1024 ≤ X := hY_ge1024.trans hX_ge_Y
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hY_lo : (X : ℝ) ^ (19 / 20 : ℝ) ≤ (Y : ℝ) := by
    have h1 := Real.rpow_le_rpow hX_pos.le hX_hi (by norm_num : (0 : ℝ) ≤ 19 / 20)
    rw [← Real.rpow_mul hY_pos.le] at h1; norm_num at h1; exact h1
  have hY_hi : (Y : ℝ) ≤ (X : ℝ) ^ (49 / 50 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hY_pos _).le hX_lo (by norm_num : (0 : ℝ) ≤ 49 / 50)
    rw [← Real.rpow_mul hY_pos.le] at h1; norm_num at h1; exact h1
  set L : ℝ := (X : ℝ) / (Y : ℝ)
  have hL_lo : (X : ℝ) ^ (1 / 50 : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hY_pos]
    calc (X : ℝ) ^ (1 / 50 : ℝ) * (Y : ℝ)
        ≤ (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (49 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left hY_hi (Real.rpow_pos_of_pos hX_pos _).le
      _ = (X : ℝ) ^ ((1 / 50 : ℝ) + 49 / 50) := (Real.rpow_add hX_pos _ _).symm
      _ = (X : ℝ) := by norm_num
  have hL_hi : L ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hY_pos]
    calc (X : ℝ) = (X : ℝ) ^ ((1 / 20 : ℝ) + 19 / 20) := by norm_num
      _ = (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := Real.rpow_add hX_pos _ _
      _ ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (Y : ℝ) :=
          mul_le_mul_of_nonneg_left hY_lo (Real.rpow_pos_of_pos hX_pos _).le
  have hL_gt1 : 1 < L := by
    have h1 : (1 : ℝ) < (X : ℝ) ^ (1 / 50 : ℝ) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
    linarith only [h1, hL_lo]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n_max : ℕ := Nat.floor (Real.log (X : ℝ) / (4 * Real.log 2))
  set A_max : ℕ := Nat.floor (3 * Real.log (X : ℝ) / (5 * Real.log 2))
  set a₀ : ℕ := Nat.floor ((2 : ℝ)⁻¹ ^ K * (Y : ℝ))
  have hlogX_ge_10 : 10 * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h210 : ((2 : ℝ) ^ (10 : ℕ)) ≤ (X : ℝ) := by norm_num; exact_mod_cast hX_ge1024
    have h := Real.log_le_log (by positivity) h210
    rw [Real.log_pow] at h; norm_num at h; exact h
  have hn_max_ge1 : 1 ≤ n_max := by
    dsimp only [n_max]; rw [Nat.one_le_floor_iff, le_div_iff₀ (by positivity)]
    linarith only [hlogX_ge_10, hlog2_pos]
  have hn_max_le_real : (n_max : ℝ) ≤ Real.log (X : ℝ) / (4 * Real.log 2) :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hX_ge1) (by positivity))
  have hn_max_gt_real : Real.log (X : ℝ) / (4 * Real.log 2) < (n_max : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hA_max_le_real : (A_max : ℝ) ≤ 3 * Real.log (X : ℝ) / (5 * Real.log 2) :=
    Nat.floor_le (div_nonneg (by positivity [Real.log_nonneg hX_ge1]) (by positivity))
  have hA_max_gt_real : 3 * Real.log (X : ℝ) / (5 * Real.log 2) < ((A_max + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hn_max_le_rpow : (n_max : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h; linarith only [h]
    have h1 : Real.log (X : ℝ) / (4 * Real.log 2) ≤ Real.log (X : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hlog2_ge, Real.log_nonneg hX_ge1]
    have hX5 : X₅ ≤ X := (((le_max_left X₅ X₆).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))).trans hX_ge_min
    exact (hn_max_le_real.trans h1).trans (hlog5 X hX5)
  have h3n_le : (3 : ℝ) ^ n_max ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
    have hlog3 : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
      have h := Real.log_lt_log (by positivity) three_pow_five_lt_two_pow_eight
      rw [Real.log_pow, Real.log_pow] at h; norm_num at h; linarith only [h]
    have hexp : (n_max : ℝ) * Real.log 3 ≤ (2 / 5 : ℝ) * Real.log (X : ℝ) := by
      have h1 : (n_max : ℝ) * (4 * Real.log 2) ≤ Real.log (X : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hn_max_le_real
      have hn0 : (0 : ℝ) ≤ (n_max : ℝ) := Nat.cast_nonneg _
      nlinarith only [hlog3, h1, hn0]
    have h := Real.exp_le_exp.mpr hexp
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    rwa [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ)) (2 / 5 : ℝ)]
  have hL3n_le : L * (3 : ℝ) ^ n_max ≤ (X : ℝ) ^ (9 / 20 : ℝ) := by
    calc L * (3 : ℝ) ^ n_max
        ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) :=
          mul_le_mul hL_hi h3n_le (by positivity) (Real.rpow_pos_of_pos hX_pos _).le
      _ = (X : ℝ) ^ ((1 / 20 : ℝ) + 2 / 5) := (Real.rpow_add hX_pos _ _).symm
      _ = (X : ℝ) ^ (9 / 20 : ℝ) := by norm_num
  have h2A_le : (2 : ℝ) ^ A_max ≤ (X : ℝ) ^ (3 / 5 : ℝ) := by
    have hexp : (A_max : ℝ) * Real.log 2 ≤ (3 / 5 : ℝ) * Real.log (X : ℝ) := by
      have h1 : (A_max : ℝ) * (5 * Real.log 2) ≤ 3 * Real.log (X : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hA_max_le_real
      linarith only [h1]
    have h := Real.exp_le_exp.mpr hexp
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    rwa [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ)) (3 / 5 : ℝ)]
  have h2A1_ge : (X : ℝ) ^ (3 / 5 : ℝ) ≤ (2 : ℝ) ^ (A_max + 1) := by
    have hexp : (3 / 5 : ℝ) * Real.log (X : ℝ) ≤ ((A_max + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 5 * Real.log 2)).mp hA_max_gt_real
      linarith only [h1]
    have h := Real.exp_le_exp.mpr hexp
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    rwa [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ)) (3 / 5 : ℝ)]
  have hA_ge : L * (3 : ℝ) ^ n_max ≤ (2 : ℝ) ^ A_max := by
    have h2A_ge_half : (X : ℝ) ^ (3 / 5 : ℝ) / 2 ≤ (2 : ℝ) ^ A_max := by
      rw [pow_succ] at h2A1_ge; linarith only [h2A1_ge]
    have hX8 : X₈ ≤ X := (((le_max_right X₇ X₈).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))).trans hX_ge_min
    have hcut := hA_cut X hX8
    have hmul := mul_le_mul_of_nonneg_right hcut (Real.rpow_pos_of_pos hX_pos (3 / 5 : ℝ)).le
    have hl : 2 * (X : ℝ) ^ (-(3 / 20 : ℝ)) * (X : ℝ) ^ (3 / 5 : ℝ) = 2 * (X : ℝ) ^ (9 / 20 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
    linarith only [hL3n_le, h2A_ge_half, hmul, hl]
  have hr4_bound : L ^ (1 / 4 : ℝ) * r4 ^ n_max ≤ 4 * (X : ℝ) ^ (-(3 / 1360 : ℝ)) := by
    have hL4 : L ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) := by
      have h := Real.rpow_le_rpow (by linarith only [hL_gt1]) hL_hi (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul hX_pos.le] at h; norm_num at h; exact h
    have hr4_pos : 0 < r4 := div_pos p4_pos two_q4_sub_one_pos
    have hlog_r4 : 17 * Real.log r4 ≤ -Real.log 2 := by
      have h := Real.log_lt_log (pow_pos hr4_pos 17) r4_pow_17_lt_half
      rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
      push_cast at h; linarith only [h]
    have hr4_le : r4 ^ n_max ≤ 2 * (X : ℝ) ^ (-(1 / 68 : ℝ)) := by
      have hexp : (n_max : ℝ) * Real.log r4 ≤ Real.log 2 - (1 / 68 : ℝ) * Real.log (X : ℝ) := by
        have h1 : (n_max : ℝ) * (-Real.log 2) ≤ (-(1 / 4 : ℝ)) * Real.log (X : ℝ) + Real.log 2 := by
          have h := (div_lt_iff₀ (by positivity : 0 < 4 * Real.log 2)).mp hn_max_gt_real
          linarith only [h]
        have h2 : (n_max : ℝ) * (17 * Real.log r4) ≤ (n_max : ℝ) * (-Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_r4 (Nat.cast_nonneg _)
        linarith only [h1, h2, hlog2_pos]
      have h := Real.exp_le_exp.mpr hexp
      rw [Real.exp_nat_mul, Real.exp_log hr4_pos, Real.exp_sub, Real.exp_log (by norm_num)] at h
      have hrhs : (2 : ℝ) / Real.exp ((1 / 68 : ℝ) * Real.log (X : ℝ)) = 2 * (X : ℝ) ^ (-(1 / 68 : ℝ)) := by
        rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ)) (-(1 / 68 : ℝ)),
          neg_mul, Real.exp_neg, div_eq_mul_inv]
      linarith only [h, hrhs]
    calc L ^ (1 / 4 : ℝ) * r4 ^ n_max
        ≤ (X : ℝ) ^ (1 / 80 : ℝ) * (2 * (X : ℝ) ^ (-(1 / 68 : ℝ))) :=
          mul_le_mul hL4 hr4_le (pow_nonneg r4_nonneg _) (Real.rpow_pos_of_pos hX_pos _).le
      _ = 2 * ((X : ℝ) ^ (1 / 80 : ℝ) * (X : ℝ) ^ (-(1 / 68 : ℝ))) := by ring
      _ = 2 * (X : ℝ) ^ (-(3 / 1360 : ℝ)) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ 4 * (X : ℝ) ^ (-(3 / 1360 : ℝ)) := by
          have hpos := Real.rpow_pos_of_pos hX_pos (-(3 / 1360 : ℝ)); linarith only [hpos]
  have h3Y_lt_X : 3 * Y < X := by
    have hX6 : X₆ ≤ X := (((le_max_right X₅ X₆).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))).trans hX_ge_min
    have h := h3Y_X X hX6
    have hmul := mul_le_mul_of_nonneg_right h hX_pos.le
    have hl : 4 * (X : ℝ) ^ (-(1 / 50 : ℝ)) * (X : ℝ) = 4 * (X : ℝ) ^ (49 / 50 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_one hX_pos.ne']; congr 2; norm_num
    have hreal : (3 * Y : ℝ) < (X : ℝ) := by linarith only [hY_hi, hY_pos, hmul, hl]
    exact_mod_cast hreal
  have h2Y : 2 ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) := by
    have hX9 : X₉ ≤ X := ((le_max_left X₉ 1024).trans (le_max_right _ _)).trans hX_ge_min
    have h := ha0_2 X hX9
    have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hX_pos (19 / 20 : ℝ)).le
    have hl : 4 * (2 : ℝ) ^ K * (X : ℝ) ^ (-(19 / 20 : ℝ)) * (X : ℝ) ^ (19 / 20 : ℝ) = 4 * (2 : ℝ) ^ K := by
      rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
    have h1 : 4 * (2 : ℝ) ^ K ≤ (Y : ℝ) := by linarith only [hY_lo, hmul, hl]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K)
    have hcancel : (2 : ℝ)⁻¹ ^ K * (4 * (2 : ℝ) ^ K) = 4 := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    linarith only [h2, hcancel]
  have ha0_ge_half : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) / 2 ≤ (a₀ : ℝ) := by
    have hfl : (2 : ℝ)⁻¹ ^ K * (Y : ℝ) < (a₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h2Y, hfl]
  have ha0_ge1 : 1 ≤ a₀ := by
    have hreal : (1 : ℝ) ≤ (a₀ : ℝ) := by linarith only [h2Y, ha0_ge_half]
    exact_mod_cast hreal
  have ha0_le : (a₀ : ℝ) ≤ (2 : ℝ)⁻¹ ^ K * (Y : ℝ) := Nat.floor_le (by positivity)
  have hQ_le_a0 : 2 * (3 : ℝ) ^ n_max ≤ (a₀ : ℝ) := by
    have hX7 : X₇ ≤ X := (((le_max_left X₇ X₈).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))).trans hX_ge_min
    have h := hQ_a0 X hX7
    have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hX_pos (19 / 20 : ℝ)).le
    have hl : 4 * (2 : ℝ) ^ K * (X : ℝ) ^ (-(11 / 20 : ℝ)) * (X : ℝ) ^ (19 / 20 : ℝ) =
        4 * (2 : ℝ) ^ K * (X : ℝ) ^ (2 / 5 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
    have h1 : 4 * (2 : ℝ) ^ K * (3 : ℝ) ^ n_max ≤ (Y : ℝ) := by
      have h3m : 4 * (2 : ℝ) ^ K * (3 : ℝ) ^ n_max ≤ 4 * (2 : ℝ) ^ K * (X : ℝ) ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left h3n_le (by positivity)
      linarith only [hY_lo, hmul, hl, h3m]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K / 2)
    have hcancel : ((2 : ℝ)⁻¹ ^ K / 2) * (4 * (2 : ℝ) ^ K * (3 : ℝ) ^ n_max) = 2 * (3 : ℝ) ^ n_max := by
      calc _ = 2 * ((2 : ℝ)⁻¹ ^ K * (2 : ℝ) ^ K) * (3 : ℝ) ^ n_max := by ring
        _ = 2 * 1 * (3 : ℝ) ^ n_max := by rw [← mul_pow]; norm_num
        _ = 2 * (3 : ℝ) ^ n_max := by ring
    linarith only [h2, hcancel, ha0_ge_half]
  refine ⟨hL_gt1, hn_max_ge1, h3Y_lt_X, ha0_ge1, ha0_ge_half, ha0_le, hQ_le_a0, ?_⟩
  have hbad := card_badStart_le hL_gt1 hn_max_ge1 hA_ge (K := K) (X := X)
  have hdiv := div_le_div_of_nonneg_right hbad hX_pos.le
  have hX1 : X₁ ≤ X := (((le_max_left X₁ X₂).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hX_ge_min
  have hX2 : X₂ ≤ X := (((le_max_right X₁ X₂).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hX_ge_min
  have hX3 : X₃ ≤ X := (((le_max_left X₃ X₄).trans (le_max_right _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hX_ge_min
  have hX4 : X₄ ≤ X := (((le_max_right X₃ X₄).trans (le_max_right _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))).trans hX_ge_min
  have ht1 : ((X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max)) / (X : ℝ) ≤ ε' / 16 := by
    have h1 : ((X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max)) / (X : ℝ) =
        (L ^ (1 / 4 : ℝ) * r4 ^ n_max) / 2 := by field_simp
    have he1 := hE1 X hX1
    linarith only [h1, hr4_bound, he1]
  have ht2 : ((X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K) / (X : ℝ) ≤ ε' / 8 := by
    have h1 : ((X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K) / (X : ℝ) = (2 : ℝ)⁻¹ ^ K / 2 := by field_simp
    linarith only [h1, hK]
  have ht3 : (L * (3 : ℝ) ^ n_max) / (X : ℝ) ≤ ε' / 16 := by
    calc (L * (3 : ℝ) ^ n_max) / (X : ℝ)
        ≤ (X : ℝ) ^ (9 / 20 : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right hL3n_le hX_pos.le
      _ = 1 * (X : ℝ) ^ (-(11 / 20 : ℝ)) := by
          rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; congr 1; norm_num
      _ ≤ ε' / 16 := hE2 X hX2
  have ht4 : ((n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)) / (X : ℝ) ≤
      ε' / 16 := by
    have hA_inv : (X : ℝ) / (2 : ℝ) ^ (A_max + 1) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (X : ℝ) = (X : ℝ) ^ (2 / 5 : ℝ) * (X : ℝ) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (2 / 5 : ℝ) * (2 : ℝ) ^ (A_max + 1) :=
            mul_le_mul_of_nonneg_left h2A1_ge (Real.rpow_pos_of_pos hX_pos _).le
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have hnum : (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) ≤
        2 * (X : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (9 / 20 : ℝ) :=
        mul_le_mul hn_max_le_rpow hL3n_le (by positivity) (Real.rpow_pos_of_pos hX_pos _).le
      have h2 : (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (9 / 20 : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; congr 1; norm_num
      have h3 : (X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1 ≤ 2 * (X : ℝ) ^ (2 / 5 : ℝ) := by
        linarith only [hA_inv, h1_le]
      calc (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)
          ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_le_mul (h1.trans_eq h2) h3 (by positivity) (Real.rpow_pos_of_pos hX_pos _).le
        _ = 2 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; congr 2; norm_num
    calc ((n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)) / (X : ℝ)
        ≤ (2 * (X : ℝ) ^ (9 / 10 : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hnum hX_pos.le
      _ = 2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ ε' / 16 := hE3 X hX3
  have ht5 : ((n_max : ℝ) * (2 : ℝ) ^ A_max) / (X : ℝ) ≤ ε' / 16 := by
    have hnum : (n_max : ℝ) * (2 : ℝ) ^ A_max ≤ (X : ℝ) ^ (13 / 20 : ℝ) := by
      calc (n_max : ℝ) * (2 : ℝ) ^ A_max
          ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (3 / 5 : ℝ) :=
            mul_le_mul hn_max_le_rpow h2A_le (by positivity) (Real.rpow_pos_of_pos hX_pos _).le
        _ = (X : ℝ) ^ (13 / 20 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    calc ((n_max : ℝ) * (2 : ℝ) ^ A_max) / (X : ℝ)
        ≤ (X : ℝ) ^ (13 / 20 : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right hnum hX_pos.le
      _ = 1 * (X : ℝ) ^ (-(7 / 20 : ℝ)) := by
          rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; congr 1; norm_num
      _ ≤ ε' / 16 := hE4 X hX4
  have hrew : ((X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max + (2 : ℝ)⁻¹ ^ K) +
        L * (3 : ℝ) ^ n_max +
        (n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1) +
        (n_max : ℝ) * (2 : ℝ) ^ A_max) / (X : ℝ) =
      ((X : ℝ) / 2 * (L ^ (1 / 4 : ℝ) * r4 ^ n_max)) / (X : ℝ) +
      ((X : ℝ) / 2 * (2 : ℝ)⁻¹ ^ K) / (X : ℝ) +
      (L * (3 : ℝ) ^ n_max) / (X : ℝ) +
      ((n_max : ℝ) * (L * (3 : ℝ) ^ n_max) * ((X : ℝ) / (2 : ℝ) ^ (A_max + 1) + 1)) / (X : ℝ) +
      ((n_max : ℝ) * (2 : ℝ) ^ A_max) / (X : ℝ) := by ring
  linarith only [hdiv, hrew, ht1, ht2, ht3, ht4, ht5, hε']

/-- **Step 1A (`238C` Theorem 1B): 1-Step Small-Density Propagation on Dyadic Shells `[X, 2X)`.**
For every `ε' > 0`, there exist `δ' > 0` and `Y₀ ≥ 2` such that for all `Y ≥ Y₀`:
if `card(B_odd ∩ [1, 3Y]) ≤ δ' * (3Y)`, then for every `X ∈ [Y^{50/49}, Y^{20/19}]`,
`card(B_odd ∩ [X, 2X)) ≤ ε' * X`. -/
theorem one_step_dyadic_propagation (h_tao : TaoProp114) {B : ℕ → Prop}
    (hB : DownwardForwardInvariant B) :
    ∀ ε' : ℝ, 0 < ε' → ∃ δ' : ℝ, 0 < δ' ∧ ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧
      ∀ Y : ℕ, Y₀ ≤ Y →
        (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ' * ((3 * Y : ℕ) : ℝ) →
        ∀ X : ℕ, (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) →
          (((Finset.Ico X (2 * X)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ ε' * (X : ℝ) := by
  intro ε' hε'
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε' / 4 by positivity)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlog_pos : 0 < 1 + Real.log (6 * (2 : ℝ) ^ K) := by
    have hge1 : (1 : ℝ) ≤ 6 * (2 : ℝ) ^ K := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      linarith
    linarith [Real.log_nonneg hge1]
  set ε_tail : ℝ := ε' / (16 * (1 + Real.log (6 * (2 : ℝ) ^ K)))
  obtain ⟨M, hM_ge1, hM_tail⟩ := dual_doob_uniform_tail h_tao ε_tail (by positivity)
  set δ' : ℝ := ε' / (100 * M * (2 : ℝ) ^ K)
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨X_min, hXmin1024, hsetup⟩ := one_step_dyadic_setup hε' K hK
  refine ⟨δ', hδ'_pos, X_min, by omega, ?_⟩
  intro Y hY hdens X hX_lo hX_hi
  obtain ⟨hL_gt1, hn_max_ge1, h3Y_lt_X, ha0_ge1, ha0_ge_half, ha0_le, hQ_le_a0, hBad_final⟩ :=
    hsetup Y X hY hX_lo hX_hi
  set L : ℝ := (X : ℝ) / (Y : ℝ)
  set n_max : ℕ := Nat.floor (Real.log (X : ℝ) / (4 * Real.log 2))
  set A_max : ℕ := Nat.floor (3 * Real.log (X : ℝ) / (5 * Real.log 2))
  set a₀ : ℕ := Nat.floor ((2 : ℝ)⁻¹ ^ K * (Y : ℝ))
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsplit : ((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N)).card ≤
      ((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)).card +
      ((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)).card := by
    calc ((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N)).card
        ≤ (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)) ∪
           ((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N))).card := by
          refine Finset.card_le_card (fun N hN => ?_)
          simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
          by_cases hG : GoodStart L n_max A_max K N
          · exact Or.inr ⟨hN.1, hN.2.1, hN.2.2, hG⟩
          · exact Or.inl ⟨hN.1, hN.2.1, hG⟩
      _ ≤ _ := Finset.card_union_le _ _
  -- Bound the `GoodStart` part: `≤ ε' / 2` (splitting `H_stopped ≤ M` vs `> M`)
  have hGood_final :
      (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)).card : ℝ) /
        (X : ℝ) ≤ ε' / 2 := by
    have htrans := card_goodStart_B_le hB hL_gt1 (by omega) (by omega) rfl h3Y_lt_X ha0_ge1 ha0_le hQ_le_a0
      (A_max := A_max)
    let T := (Finset.Icc a₀ (3 * Y)).filter (fun m => Odd m ∧ B m)
    let g_tail : ZMod (3 ^ n_max) → ℝ := fun r =>
      if M < H_stopped L n_max r then H_stopped L n_max r else 0
    have hsplit_H : ∀ N' ∈ T,
        (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max)) ≤
          (4 * M) / (a₀ : ℝ) + 4 * ((1 / (N' : ℝ)) * g_tail (N' : ZMod (3 ^ n_max))) := by
      intro N' hN'
      have hN'_ge : a₀ ≤ N' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN').1).1
      have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
      have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
      have hinv : 1 / (N' : ℝ) ≤ 1 / (a₀ : ℝ) := one_div_le_one_div_of_le ha₀_pos (by exact_mod_cast hN'_ge)
      dsimp only [g_tail]
      by_cases hM : M < H_stopped L n_max (N' : ZMod (3 ^ n_max))
      · rw [ite_eq_left hM]
        have hpos : 0 ≤ (4 * M) / (a₀ : ℝ) := by positivity
        have heq : 4 * ((1 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max))) =
            (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max)) := by ring
        linarith
      · rw [ite_eq_right hM, mul_zero, mul_zero, add_zero]
        push Not at hM
        calc (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max))
            ≤ (4 / (N' : ℝ)) * M := mul_le_mul_of_nonneg_left hM (by positivity)
          _ = (4 * M) * (1 / (N' : ℝ)) := by ring
          _ ≤ (4 * M) * (1 / (a₀ : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (4 * M) / (a₀ : ℝ) := by ring
    have hlow_part : (T.card : ℝ) * ((4 * M) / (a₀ : ℝ)) ≤ ε' / 4 := by
      have hT_sub : T ⊆ (Finset.Icc 1 (3 * Y)).filter (fun m => Odd m ∧ B m) := by
        intro m hm
        simp only [T, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        exact ⟨⟨by omega, hm.1.2⟩, hm.2⟩
      have hT_card : (T.card : ℝ) ≤ δ' * ((3 * Y : ℕ) : ℝ) := by
        have hle : (T.card : ℝ) ≤ (((Finset.Icc 1 (3 * Y)).filter (fun m => Odd m ∧ B m)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hT_sub
        exact hle.trans hdens
      have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
      have h1 : (T.card : ℝ) * ((4 * M) / (a₀ : ℝ)) ≤
          (δ' * (3 * (Y : ℝ))) * ((4 * M) / ((2 : ℝ)⁻¹ ^ K * (Y : ℝ) / 2)) := by
        refine mul_le_mul (by push_cast at hT_card; exact hT_card) ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) ha0_ge_half
      have h2 : (δ' * (3 * (Y : ℝ))) * ((4 * M) / ((2 : ℝ)⁻¹ ^ K * (Y : ℝ) / 2)) =
          (24 / 100 : ℝ) * ε' := by
        dsimp only [δ']
        have hYne : (Y : ℝ) ≠ 0 := hY_pos.ne'
        have hMne : M ≠ 0 := by linarith
        have h2Kne : (2 : ℝ) ^ K ≠ 0 := by positivity
        rw [inv_pow]
        field_simp
        ring
      linarith
    have htail_part : 4 * ∑ N' ∈ Finset.Icc a₀ (3 * Y), (1 / (N' : ℝ)) * g_tail (N' : ZMod (3 ^ n_max)) ≤
        ε' / 4 := by
      have hQ_le_a0_nat : 3 ^ n_max ≤ a₀ := by
        have h : ((3 ^ n_max : ℕ) : ℝ) ≤ (a₀ : ℝ) := by
          push_cast; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ n_max by positivity]
        exact_mod_cast h
      have hblk := block_sum_tail_le (Q := 3 ^ n_max) (a₀ := a₀) (b₀ := 3 * Y)
        (Nat.one_le_pow _ _ (by decide)) ha0_ge1 hQ_le_a0_nat
        (by
          have h1 : (a₀ : ℝ) ≤ (Y : ℝ) := by
            have h2K : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            nlinarith
          have : a₀ ≤ Y := by exact_mod_cast h1
          omega)
        g_tail (fun r => by dsimp only [g_tail]; split_ifs; exact H_stopped_nonneg _ _ _; exact le_rfl)
        (by
          have h := hM_tail L hL_gt1 n_max hn_max_ge1
          simpa [Nat.cast_pow, g_tail] using h)
      have hratio_le : ((3 * Y : ℕ) : ℝ) / (a₀ : ℝ) ≤ 6 * (2 : ℝ) ^ K := by
        have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast (by omega : 0 < a₀)
        rw [div_le_iff₀ ha₀_pos]
        push_cast
        have hmul := mul_le_mul_of_nonneg_left ha0_ge_half (by positivity : (0 : ℝ) ≤ 6 * (2 : ℝ) ^ K)
        have hrhs : (6 * (2 : ℝ) ^ K) * ((2 : ℝ)⁻¹ ^ K * (Y : ℝ) / 2) = 3 * (Y : ℝ) := by
          calc _ = 3 * ((2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K) * (Y : ℝ) := by ring
            _ = 3 * 1 * (Y : ℝ) := by rw [← mul_pow]; norm_num
            _ = 3 * (Y : ℝ) := by ring
        linarith
      have hlog_le : Real.log (((3 * Y : ℕ) : ℝ) / (a₀ : ℝ)) ≤ Real.log (6 * (2 : ℝ) ^ K) :=
        Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < 3 * Y))
          (by exact_mod_cast (by omega : 0 < a₀))) hratio_le
      have h4 : 4 * ((1 + Real.log (6 * (2 : ℝ) ^ K)) * ε_tail) = ε' / 4 := by
        dsimp only [ε_tail]; field_simp; ring
      have hε_tail_pos : 0 ≤ ε_tail := by positivity
      nlinarith
    calc (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)).card : ℝ) / (X : ℝ)
        ≤ ∑ N' ∈ T, (4 / (N' : ℝ)) * H_stopped L n_max (N' : ZMod (3 ^ n_max)) := htrans
      _ ≤ ∑ N' ∈ T, ((4 * M) / (a₀ : ℝ) + 4 * ((1 / (N' : ℝ)) * g_tail (N' : ZMod (3 ^ n_max)))) :=
          Finset.sum_le_sum hsplit_H
      _ = (T.card : ℝ) * ((4 * M) / (a₀ : ℝ)) +
          4 * ∑ N' ∈ T, (1 / (N' : ℝ)) * g_tail (N' : ZMod (3 ^ n_max)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (T.card : ℝ) * ((4 * M) / (a₀ : ℝ)) +
          4 * ∑ N' ∈ Finset.Icc a₀ (3 * Y), (1 / (N' : ℝ)) * g_tail (N' : ZMod (3 ^ n_max)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun N' _ _ => mul_nonneg (by positivity) (by
              dsimp only [g_tail]; split_ifs; exact H_stopped_nonneg _ _ _; exact le_rfl))
      _ ≤ ε' / 4 + ε' / 4 := add_le_add hlow_part htail_part
      _ = ε' / 2 := by ring
  have hsplit_real :
      (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N)).card : ℝ) / (X : ℝ) ≤
      (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ ¬ GoodStart L n_max A_max K N)).card : ℝ) / (X : ℝ) +
      (((Finset.Ico X (2 * X)).filter (fun N => Odd N ∧ B N ∧ GoodStart L n_max A_max K N)).card : ℝ) / (X : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) hX_pos.le
  rw [← div_le_iff₀ hX_pos]
  linarith

/-! ### Top-Down Dyadic Halving & `m`-Fold Overlapping Polynomial Band Chaining -/

/-- Top-down dyadic halving step `u ↦ (u + 1) / 2`. -/
def halveStep (u : ℕ) : ℕ := (u + 1) / 2

/-- Iterated top-down halving sequence. -/
def halveIter (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => halveStep (halveIter u k)

theorem halveIter_le_two_mul (u k : ℕ) : halveIter u k ≤ 2 * halveIter u (k + 1) := by
  simp only [halveIter, halveStep]; omega

theorem halveIter_succ_le (u k : ℕ) : halveIter u (k + 1) ≤ halveIter u k := by
  simp only [halveIter, halveStep]; omega

theorem halveIter_antitone (u : ℕ) {i j : ℕ} (hij : i ≤ j) : halveIter u j ≤ halveIter u i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (halveIter_succ_le u j).trans ih

theorem halveIter_self_le_one (u : ℕ) : halveIter u u ≤ 1 := by
  have h : ∀ k u : ℕ, halveIter u k ≤ 1 ∨ halveIter u k + k ≤ u := by
    intro k
    induction k with
    | zero => intro u; right; simp [halveIter]
    | succ k ih =>
      intro u
      rcases ih u with h1 | h2
      · left; exact (halveIter_succ_le u k).trans h1
      · by_cases hge2 : 2 ≤ halveIter u k
        · right; simp only [halveIter, halveStep]; omega
        · left; simp only [halveIter, halveStep]; omega
  rcases h u u with h1 | h2
  · exact h1
  · omega

theorem halveIter_sum_le (u s : ℕ) : ∑ i ∈ Finset.range s, halveIter u (i + 1) ≤ u + s := by
  have h : ∀ s : ℕ, (∑ i ∈ Finset.range s, halveIter u (i + 1)) + halveIter u s ≤ u + s := by
    intro s
    induction s with
    | zero => simp [halveIter]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      have hstep : 2 * halveIter u (s + 1) ≤ halveIter u s + 1 := by
        simp only [halveIter, halveStep]; omega
      omega
  linarith [h s]

theorem halveIter_partition (u s : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Finset.Ico 1 u).filter P, f n ≤
      (∑ n ∈ (Finset.Ico 1 (halveIter u s)).filter P, f n) +
      ∑ i ∈ Finset.range s, ∑ n ∈ (Finset.Ico (halveIter u (i + 1)) (2 * halveIter u (i + 1))).filter P, f n := by
  induction s with
  | zero => simp [halveIter]
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (Finset.Ico 1 (halveIter u s)).filter P ⊆
        (Finset.Ico 1 (halveIter u (s + 1))).filter P ∪
        (Finset.Ico (halveIter u (s + 1)) (2 * halveIter u (s + 1))).filter P := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hn ⊢
      have hle := halveIter_le_two_mul u s
      by_cases hlt : n < halveIter u (s + 1)
      · exact Or.inl ⟨⟨hn.1.1, hlt⟩, hn.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
    have h1 : ∑ n ∈ (Finset.Ico 1 (halveIter u s)).filter P, f n ≤
        (∑ n ∈ (Finset.Ico 1 (halveIter u (s + 1))).filter P, f n) +
        ∑ n ∈ (Finset.Ico (halveIter u (s + 1)) (2 * halveIter u (s + 1))).filter P, f n := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun n _ _ => hf n)
      have hunion := Finset.sum_union_inter
        (s₁ := (Finset.Ico 1 (halveIter u (s + 1))).filter P)
        (s₂ := (Finset.Ico (halveIter u (s + 1)) (2 * halveIter u (s + 1))).filter P) (f := f)
      have hinter : 0 ≤ ∑ n ∈ ((Finset.Ico 1 (halveIter u (s + 1))).filter P ∩
          (Finset.Ico (halveIter u (s + 1)) (2 * halveIter u (s + 1))).filter P), f n :=
        Finset.sum_nonneg (fun n _ => hf n)
      linarith
    linarith

theorem halveIter_steps_le_three_log {u s : ℕ} (hu : 1 ≤ u)
    (hge : ∀ i < s, 10 ≤ halveIter u (i + 1)) : (s : ℝ) ≤ 3 * Real.log (u : ℝ) := by
  have hgeom : ∀ k ≤ s, (19 / 10 : ℝ) ^ k * (halveIter u k : ℝ) ≤ (u : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [halveIter]
    | succ k ih =>
      have h10 : 10 ≤ halveIter u (k + 1) := hge k (by omega)
      have hnat : 19 * halveIter u (k + 1) ≤ 10 * halveIter u k := by
        simp only [halveIter, halveStep] at h10 ⊢; omega
      have hreal : (19 / 10 : ℝ) * (halveIter u (k + 1) : ℝ) ≤ (halveIter u k : ℝ) := by
        have : (19 : ℝ) * (halveIter u (k + 1) : ℝ) ≤ 10 * (halveIter u k : ℝ) := by exact_mod_cast hnat
        linarith
      calc (19 / 10 : ℝ) ^ (k + 1) * (halveIter u (k + 1) : ℝ)
          = (19 / 10 : ℝ) ^ k * ((19 / 10 : ℝ) * (halveIter u (k + 1) : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (19 / 10 : ℝ) ^ k * (halveIter u k : ℝ) :=
            mul_le_mul_of_nonneg_left hreal (by positivity)
        _ ≤ (u : ℝ) := ih (by omega)
  by_cases hs : s = 0
  · subst hs; simp only [Nat.cast_zero]
    have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith [Real.log_nonneg this]
  · have hlast : 1 ≤ halveIter u s := by
      have := hge (s - 1) (by omega)
      have hEq : s - 1 + 1 = s := by omega
      rw [hEq] at this; omega
    have hpow_le : (19 / 10 : ℝ) ^ s ≤ (u : ℝ) := by
      have h1 : (1 : ℝ) ≤ (halveIter u s : ℝ) := by exact_mod_cast hlast
      have h2 := hgeom s le_rfl
      nlinarith [show (0 : ℝ) ≤ (19 / 10 : ℝ) ^ s by positivity]
    have hlog := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog
    have hlog19 : (1 / 3 : ℝ) ≤ Real.log (19 / 10 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 19 by norm_num)
      have hneg : Real.log (10 / 19 : ℝ) = -Real.log (19 / 10 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
      linarith
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith

/-- Next polynomial-band scale `nextScale Y = ⌊Y^{1.025}⌋ = ⌊Y^{41/40}⌋`. -/
noncomputable def nextScale (Y : ℕ) : ℕ :=
  Nat.floor ((Y : ℝ) ^ (41 / 40 : ℝ))

/-- Iterated polynomial-band scale `iterScale Y m`. -/
noncomputable def iterScale (Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | m + 1 => nextScale (iterScale Y m)

/-- **Step 1B (Top-Down Dyadic Covering — `240A` Erratum 4.1c patch):**
Small odd density on `[1, 3Y]` propagates to `[1, 3 * nextScale Y]`. -/
theorem one_step_prefix_propagation (h_tao : TaoProp114) {B : ℕ → Prop}
    (hB : DownwardForwardInvariant B) :
    ∀ ε' : ℝ, 0 < ε' → ∃ δ' : ℝ, 0 < δ' ∧ ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧
      ∀ Y : ℕ, Y₀ ≤ Y →
        (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ' * ((3 * Y : ℕ) : ℝ) →
        (((Finset.Icc 1 (3 * nextScale Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
          ε' * ((3 * nextScale Y : ℕ) : ℝ) := by
  intro ε' hε'
  obtain ⟨δ', hδ'_pos, Y_dyad, hYd2, hdyad⟩ :=
    one_step_dyadic_propagation h_tao hB (ε' / 4) (by positivity)
  obtain ⟨Y₁, _, hY1⟩ := exists_rpow_neg_le (c := 3 / 1000) (A := 2) (ε := ε' / 4)
    (by norm_num) (by norm_num) (by positivity)
  obtain ⟨Y₂, _, hY2⟩ := exists_rpow_neg_le (c := 1 / 1000) (A := 2) (ε := 1)
    (by norm_num) (by norm_num) one_pos
  obtain ⟨Y₃, _, hY3⟩ := exists_rpow_neg_le (c := 27 / 1000) (A := 4) (ε := 1)
    (by norm_num) (by norm_num) one_pos
  obtain ⟨Y₄, _, hY4⟩ := exists_log_le_rpow (c := 1 / 2) (by norm_num)
  obtain ⟨Y₅, _, hY5⟩ := exists_rpow_neg_le (c := 1 / 2) (A := 12) (ε := 1)
    (by norm_num) (by norm_num) one_pos
  set Y₀ := max (max (max Y_dyad Y₁) (max Y₂ Y₃)) (max (max Y₄ Y₅) 1000)
  refine ⟨δ', hδ'_pos, Y₀, by omega, fun Y hY hdens => ?_⟩
  have hY_ge1000 : 1000 ≤ Y := ((le_max_right _ 1000).trans (le_max_right _ _)).trans hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  set Y' := nextScale Y
  have hY'_le : (Y' : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hY'_ge_half : (Y : ℝ) ^ (41 / 40 : ℝ) / 2 ≤ (Y' : ℝ) := by
    have hgt : (Y : ℝ) ^ (41 / 40 : ℝ) < (Y' : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := by
      have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      have : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1000
      linarith
    linarith
  have hY'_ge1 : 1 ≤ Y' := by
    have : (1 : ℝ) ≤ (Y' : ℝ) := by
      have : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1000
      have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      linarith
    exact_mod_cast this
  -- Top-down halving from `U = 3 * Y' + 1` down to `L₀ = ⌊Y^{1.022}⌋`
  set U := 3 * Y' + 1
  set L₀ := Nat.floor ((Y : ℝ) ^ (511 / 500 : ℝ))
  have hL0_ge20 : 20 ≤ L₀ := by
    have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (511 / 500 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
    have h2 : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1000
    have h3 : (20 : ℝ) ≤ (L₀ : ℝ) := by linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (511 / 500 : ℝ))]
    exact_mod_cast h3
  have hex : ∃ k : ℕ, halveIter U k ≤ L₀ := ⟨U, (halveIter_self_le_one U).trans (by omega)⟩
  set s := Nat.find hex
  have hs_le : halveIter U s ≤ L₀ := Nat.find_spec hex
  have hs_gt : ∀ i < s, L₀ < halveIter U i := fun i hi => Nat.lt_of_not_le (Nat.find_min hex hi)
  -- Check that for every `i < s`, `X := halveIter U (i + 1)` lies in `[Y^{50/49}, Y^{20/19}]` and `≥ 10`
  have hshell_ok : ∀ i < s,
      10 ≤ halveIter U (i + 1) ∧
      (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (halveIter U (i + 1) : ℝ) ∧
      (halveIter U (i + 1) : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) := by
    intro i hi
    have hprev_gt : L₀ < halveIter U i := hs_gt i hi
    have htwo := halveIter_le_two_mul U i
    have hge10 : 10 ≤ halveIter U (i + 1) := by omega
    -- Lower bound: `halveIter U (i + 1) ≥ L₀ / 2 ≥ Y^{511/500} / 2 - 1 ≥ Y^{50/49}`
    have hlo : (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (halveIter U (i + 1) : ℝ) := by
      have hY2_le : Y₂ ≤ Y := (((le_max_left Y₂ Y₃).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY
      have hcut := hY2 Y hY2_le
      have hmul := mul_le_mul_of_nonneg_right hcut (Real.rpow_pos_of_pos hY_pos (511 / 500 : ℝ)).le
      have hl : 2 * (Y : ℝ) ^ (-(1 / 1000 : ℝ)) * (Y : ℝ) ^ (511 / 500 : ℝ) = 2 * (Y : ℝ) ^ (1021 / 1000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hY_pos]; congr 2; norm_num
      have hpow_cmp : (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (Y : ℝ) ^ (1021 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      have hL0_gt : (Y : ℝ) ^ (511 / 500 : ℝ) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hreal2 : (L₀ : ℝ) + 1 ≤ 2 * (halveIter U (i + 1) : ℝ) := by exact_mod_cast (by omega : L₀ + 1 ≤ 2 * halveIter U (i + 1))
      linarith
    -- Upper bound: `halveIter U (i + 1) ≤ halveIter U 1 ≤ 2 * Y' + 1 ≤ 4 * Y^{41/40} ≤ Y^{20/19}`
    have hhi : (halveIter U (i + 1) : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) := by
      have hle1 : halveIter U (i + 1) ≤ halveIter U 1 := halveIter_antitone U (by omega)
      have hU1 : halveIter U 1 ≤ 2 * Y' + 1 := by simp only [halveIter, halveStep, U]; omega
      have hY3_le : Y₃ ≤ Y := (((le_max_right Y₂ Y₃).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY
      have hcut := hY3 Y hY3_le
      have hmul := mul_le_mul_of_nonneg_right hcut (Real.rpow_pos_of_pos hY_pos (20 / 19 : ℝ)).le
      have hl : 4 * (Y : ℝ) ^ (-(27 / 1000 : ℝ)) * (Y : ℝ) ^ (20 / 19 : ℝ) =
          4 * (Y : ℝ) ^ (19487 / 19000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hY_pos]; congr 2; norm_num
      have hpow_cmp : (Y : ℝ) ^ (41 / 40 : ℝ) ≤ (Y : ℝ) ^ (19487 / 19000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      have h1 : (halveIter U (i + 1) : ℝ) ≤ 2 * (Y' : ℝ) + 1 := by exact_mod_cast (hle1.trans hU1)
      have hY'1 : (1 : ℝ) ≤ (Y' : ℝ) := by exact_mod_cast hY'_ge1
      linarith
    exact ⟨hge10, hlo, hhi⟩
  -- Apply `halveIter_partition` with `f := fun _ => 1`
  have hpart := halveIter_partition U s (fun n => Odd n ∧ B n) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hIco_eq : Finset.Ico 1 U = Finset.Icc 1 (3 * Y') := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc, U]; omega
  rw [hIco_eq] at hpart
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hpart
  have hhead : (((Finset.Ico 1 (halveIter U s)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
      (ε' / 4) * ((3 * Y' : ℕ) : ℝ) := by
    have hcard : ((Finset.Ico 1 (halveIter U s)).filter (fun n => Odd n ∧ B n)).card ≤ L₀ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)
    have hL0_le : (L₀ : ℝ) ≤ (Y : ℝ) ^ (511 / 500 : ℝ) := Nat.floor_le (by positivity)
    have hY1_le : Y₁ ≤ Y := (((le_max_right Y_dyad Y₁).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hY
    have hcut := hY1 Y hY1_le
    have hmul := mul_le_mul_of_nonneg_right hcut (Real.rpow_pos_of_pos hY_pos (41 / 40 : ℝ)).le
    have hl : 2 * (Y : ℝ) ^ (-(3 / 1000 : ℝ)) * (Y : ℝ) ^ (41 / 40 : ℝ) = 2 * (Y : ℝ) ^ (511 / 500 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hY_pos]; congr 2; norm_num
    have hcard_r : (((Finset.Ico 1 (halveIter U s)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ (L₀ : ℝ) := by
      exact_mod_cast hcard
    push_cast; nlinarith
  have hshells : ∑ i ∈ Finset.range s,
      (((Finset.Ico (halveIter U (i + 1)) (2 * halveIter U (i + 1))).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
      (ε' / 4) * ((U + s : ℕ) : ℝ) := by
    have hYd : Y_dyad ≤ Y := (((le_max_left Y_dyad Y₁).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hY
    calc ∑ i ∈ Finset.range s,
          (((Finset.Ico (halveIter U (i + 1)) (2 * halveIter U (i + 1))).filter (fun n => Odd n ∧ B n)).card : ℝ)
        ≤ ∑ i ∈ Finset.range s, (ε' / 4) * (halveIter U (i + 1) : ℝ) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hok := hshell_ok i (Finset.mem_range.mp hi)
          exact hdyad Y hYd hdens (halveIter U (i + 1)) hok.2.1 hok.2.2
      _ = (ε' / 4) * ∑ i ∈ Finset.range s, (halveIter U (i + 1) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε' / 4) * ((U + s : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast halveIter_sum_le U s
  -- Bound `U + s ≤ 3 * (3 * Y')`
  have hs_le_U : (s : ℝ) ≤ (3 * Y' : ℕ) := by
    have hs3 := halveIter_steps_le_three_log (u := U) (s := s) (by omega) (fun i hi => (hshell_ok i hi).1)
    have hY4_le : Y₄ ≤ Y := (((le_max_left Y₄ Y₅).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hY
    have hY5_le : Y₅ ≤ Y := (((le_max_right Y₄ Y₅).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hY
    have hU_le_Y3 : (U : ℝ) ≤ (Y : ℝ) ^ (3 : ℕ) := by
      have h1 : (Y : ℝ) ^ (41 / 40 : ℝ) ≤ (Y : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      rw [Real.rpow_two] at h1
      have h3 : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1000
      have h4 : (U : ℝ) = 3 * (Y' : ℝ) + 1 := by simp only [U]; push_cast; ring
      have hY3 : (Y : ℝ) ^ (3 : ℕ) = (Y : ℝ) * (Y : ℝ) ^ (2 : ℕ) := by ring
      have hY2_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ (2 : ℕ) := one_le_pow₀ hY_ge1
      have hY3_ge : 4 * (Y : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) ^ (3 : ℕ) := by rw [hY3]; nlinarith [h3, hY2_ge1]
      linarith only [h1, h4, hY'_le, hY2_ge1, hY3_ge]
    have hlogU : Real.log (U : ℝ) ≤ 3 * Real.log (Y : ℝ) := by
      have h := Real.log_le_log (by positivity) hU_le_Y3
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hlogY : Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := hY4 Y hY4_le
    have hcut5 := hY5 Y hY5_le
    have hmul5 := mul_le_mul_of_nonneg_right hcut5 hY_pos.le
    have hl5 : 12 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) * (Y : ℝ) = 12 * (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_one hY_pos.ne']; congr 2; norm_num
    have hY_le_Y' : (Y : ℝ) ≤ 2 * (Y' : ℝ) := by
      have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      linarith
    push_cast; linarith
  have hUs_le : ((U + s : ℕ) : ℝ) ≤ 3 * ((3 * Y' : ℕ) : ℝ) := by
    have hU_eq : (U : ℝ) = 3 * (Y' : ℝ) + 1 := by simp only [U]; push_cast; ring
    have h3Y'_ge1 : (1 : ℝ) ≤ 3 * (Y' : ℝ) := by
      have : (1 : ℝ) ≤ (Y' : ℝ) := by exact_mod_cast hY'_ge1
      linarith
    push_cast at hs_le_U ⊢
    linarith
  have htot : (ε' / 4) * ((U + s : ℕ) : ℝ) ≤ (3 * ε' / 4) * ((3 * Y' : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hUs_le (by positivity : (0 : ℝ) ≤ ε' / 4)
    linarith
  linarith

/-- Growth lower bound for `iterScale Y m`: for `Y` large enough,
`Real.log (iterScale Y m) ≥ (1024 / 1000)^m * Real.log Y`. -/
private theorem iterScale_log_lower :
    ∀ m : ℕ, ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      Y ≤ iterScale Y m ∧
      (1024 / 1000 : ℝ) ^ m * Real.log (Y : ℝ) ≤ Real.log (iterScale Y m : ℝ) := by
  intro m
  induction m with
  | zero =>
    refine ⟨2, le_rfl, fun Y _ => ⟨le_rfl, by simp [iterScale]⟩⟩
  | succ m ih =>
    obtain ⟨Y_ih, hYih2, hih⟩ := ih
    obtain ⟨Y_cut, _, hcut⟩ := exists_rpow_neg_le (c := 1 / 1000) (A := 2) (ε := 1)
      (by norm_num) (by norm_num) one_pos
    set Y₀ := max (max Y_ih Y_cut) 1000
    refine ⟨Y₀, by omega, fun Y hY => ?_⟩
    have ⟨hgeY, hlog_m⟩ := hih Y (((le_max_left Y_ih Y_cut).trans (le_max_left _ _)).trans hY)
    set Z := iterScale Y m
    have hZ_ge : max Y_cut 1000 ≤ Z := by
      have h1 : max Y_cut 1000 ≤ Y := by
        have ha : Y_cut ≤ Y := ((le_max_right Y_ih Y_cut).trans (le_max_left _ _)).trans hY
        have hb : 1000 ≤ Y := (le_max_right _ 1000).trans hY
        omega
      exact h1.trans hgeY
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z)
    have hZ_next_ge : (Z : ℝ) ^ (1024 / 1000 : ℝ) ≤ (nextScale Z : ℝ) := by
      have hc := hcut Z ((le_max_left Y_cut 1000).trans hZ_ge)
      have hmul := mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hZ_pos (41 / 40 : ℝ)).le
      have hl : 2 * (Z : ℝ) ^ (-(1 / 1000 : ℝ)) * (Z : ℝ) ^ (41 / 40 : ℝ) =
          2 * (Z : ℝ) ^ (1024 / 1000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hZ_pos]; congr 2; norm_num
      have hfl := Nat.lt_floor_add_one ((Z : ℝ) ^ (41 / 40 : ℝ))
      have h2 : (2 : ℝ) ≤ (Z : ℝ) ^ (41 / 40 : ℝ) := by
        have h1 : (Z : ℝ) ≤ (Z : ℝ) ^ (41 / 40 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Z : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
        have : (1000 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast ((le_max_right Y_cut 1000).trans hZ_ge)
        linarith
      dsimp only [nextScale]; linarith
    constructor
    · have hZ_le : (Z : ℝ) ≤ (nextScale Z : ℝ) := by
        have h1 : (Z : ℝ) ≤ (Z : ℝ) ^ (1024 / 1000 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Z : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
        exact h1.trans hZ_next_ge
      exact hgeY.trans (by exact_mod_cast hZ_le)
    · have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZ_pos _) hZ_next_ge
      rw [Real.log_rpow hZ_pos] at hlog
      change (1024 / 1000 : ℝ) ^ (m + 1) * Real.log (Y : ℝ) ≤ Real.log (nextScale Z : ℝ)
      rw [pow_succ']
      have hmul := mul_le_mul_of_nonneg_left hlog_m (by norm_num : (0 : ℝ) ≤ 1024 / 1000)
      linarith

/-- **Step 2 (`m`-Fold Overlapping Polynomial Band Chaining):**
For every `m ≥ 1` and `ε_b > 0`, there exist `δ₀ > 0` and `Y_min ≥ 2` such that for all `Y ≥ Y_min`:
if `card(B_odd ∩ [1, 3Y]) ≤ δ₀ * (3Y)`, then for EVERY `X ∈ [Y^{50/49}, iterScale Y m]`,
`card(B_odd ∩ [X, 2X)) ≤ ε_b * X`. -/
theorem m_fold_band_chaining (h_tao : TaoProp114) {B : ℕ → Prop}
    (hB : DownwardForwardInvariant B) :
    ∀ m : ℕ, 1 ≤ m → ∀ ε_b : ℝ, 0 < ε_b →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Y_min : ℕ, 2 ≤ Y_min ∧
        ∀ Y : ℕ, Y_min ≤ Y →
          (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ δ₀ * ((3 * Y : ℕ) : ℝ) →
          ∀ X : ℕ, (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ (iterScale Y m : ℝ) →
            (((Finset.Ico X (2 * X)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤ ε_b * (X : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro ε_b hε_b
    obtain ⟨δ₀, hδ₀, Y₀, hY₀2, hdyad⟩ := one_step_dyadic_propagation h_tao hB ε_b hε_b
    refine ⟨δ₀, hδ₀, Y₀, hY₀2, fun Y hY hdens X hX_lo hX_hi => ?_⟩
    apply hdyad Y hY hdens X hX_lo
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have h1 : (iterScale Y 1 : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (Y : ℝ) ^ (41 / 40 : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
    exact hX_hi.trans (h1.trans h2)
  | succ m hm ih =>
    intro ε_b hε_b
    obtain ⟨δ_m, hδ_m, Y_m, hYm2, hchain_m⟩ := ih ε_b hε_b
    obtain ⟨δ_pref, hδ_pref, Y_pref, hYp2, hpref⟩ := one_step_prefix_propagation h_tao hB δ_m hδ_m
    obtain ⟨δ_dyad, hδ_dyad, Y_dyad, hYd2, hdyad⟩ := one_step_dyadic_propagation h_tao hB ε_b hε_b
    set δ₀ := min δ_pref δ_dyad
    have hδ₀ : 0 < δ₀ := lt_min hδ_pref hδ_dyad
    set Y_min := max (max Y_m Y_pref) (max Y_dyad 1000)
    refine ⟨δ₀, hδ₀, Y_min, by omega, fun Y hY hdens X hX_lo hX_hi => ?_⟩
    have hY_ge1000 : 1000 ≤ Y := ((le_max_right Y_dyad 1000).trans (le_max_right _ _)).trans hY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have hYd : Y_dyad ≤ Y := ((le_max_left Y_dyad 1000).trans (le_max_right _ _)).trans hY
    have hYp : Y_pref ≤ Y := ((le_max_right Y_m Y_pref).trans (le_max_left _ _)).trans hY
    have hYm : Y_m ≤ Y := ((le_max_left Y_m Y_pref).trans (le_max_left _ _)).trans hY
    have hdens_dyad : (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
        δ_dyad * ((3 * Y : ℕ) : ℝ) :=
      hdens.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hdens_pref : (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
        δ_pref * ((3 * Y : ℕ) : ℝ) :=
      hdens.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    by_cases hX_first : (X : ℝ) ≤ (Y : ℝ) ^ (20 / 19 : ℝ)
    · exact hdyad Y hYd hdens_dyad X hX_lo hX_first
    · push Not at hX_first
      -- Overlap check: `(nextScale Y)^{50/49} ≤ Y^{(41/40)*(50/49)} = Y^{205/196} < Y^{20/19} < X`!
      set Y' := nextScale Y
      have hY'_ge_Y : Y ≤ Y' := by
        have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
        exact Nat.le_floor h1
      have hY'_le : (Y' : ℝ) ≤ (Y : ℝ) ^ (41 / 40 : ℝ) := Nat.floor_le (by positivity)
      have hoverlap : (Y' : ℝ) ^ (50 / 49 : ℝ) ≤ (X : ℝ) := by
        have h1 : (Y' : ℝ) ^ (50 / 49 : ℝ) ≤ ((Y : ℝ) ^ (41 / 40 : ℝ)) ^ (50 / 49 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hY'_le (by norm_num)
        rw [← Real.rpow_mul hY_pos.le] at h1
        have h2 : (Y : ℝ) ^ ((41 / 40 : ℝ) * (50 / 49)) ≤ (Y : ℝ) ^ (20 / 19 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
        linarith
      -- Relate `iterScale Y (m + 1)` to `iterScale Y' m`
      have hiter_eq : ∀ k : ℕ, ∀ Z : ℕ, iterScale Z (k + 1) = iterScale (nextScale Z) k := by
        intro k
        induction k with
        | zero => intro Z; rfl
        | succ k ihk =>
          intro Z
          change nextScale (iterScale Z (k + 1)) = nextScale (iterScale (nextScale Z) k)
          rw [ihk Z]
      rw [hiter_eq m Y] at hX_hi
      exact hchain_m Y' (hYm.trans hY'_ge_Y) (hpref Y hYp hdens_pref) X hoverlap hX_hi

/-- Elementary Abel-summation lower bound: harmonic sum over `[1, X]` is at least
`∑_{n=1}^{X-1} card([1, n]) / (n * (n + 1))`. -/
private theorem harmonic_sum_ge_abel (P : ℕ → Prop) [DecidablePred P] (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (X - 1),
      (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
    ∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ) := by
  have hab : ∀ k : ℕ, 1 ≤ k →
      (∑ x ∈ (Finset.Icc 1 k).filter P, (1 : ℝ) / (x : ℝ)) =
        (((Finset.Icc 1 k).filter P).card : ℝ) / (k : ℝ) +
        ∑ n ∈ Finset.Icc 1 (k - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) *
            ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self]
      have hempty : Finset.Icc 1 0 = ∅ := by decide
      rw [hempty, Finset.sum_empty, add_zero]
      by_cases hP1 : P 1
      · have hfilt : (Finset.Icc 1 1).filter P = {1} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · intro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, hP1⟩
        rw [hfilt]; simp
      · have hfilt : (Finset.Icc 1 1).filter P = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          intro ⟨⟨h1, h2⟩, hPx⟩; exact hP1 ((by omega : x = 1) ▸ hPx)
        rw [hfilt]; simp
    | succ k hk ih =>
      have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hfilt_succ : (Finset.Icc 1 (k + 1)).filter P =
          if P (k + 1) then insert (k + 1) ((Finset.Icc 1 k).filter P) else (Finset.Icc 1 k).filter P := by
        rw [hIcc_succ, Finset.filter_insert]
      have hnotmem_f : k + 1 ∉ (Finset.Icc 1 k).filter P := fun h => hnotmem (Finset.mem_filter.mp h).1
      have hIcc_sum : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk_notmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc_sum, Finset.sum_insert hk_notmem]
      by_cases hPk : P (k + 1)
      · rw [hfilt_succ, ite_eq_left hPk, Finset.sum_insert hnotmem_f,
          Finset.card_insert_of_notMem hnotmem_f, Nat.cast_add, Nat.cast_one, ih]
        push_cast; ring
      · rw [hfilt_succ, ite_eq_right hPk, ih]
        push_cast; ring
  have hhead : 0 ≤ (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by positivity
  linarith [hab X hX]

private theorem harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc 1 1 = {1} := by decide
    rw [h1]; simp [Real.log_one]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiff : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private theorem harmonic_tail_ge_log_diff (M X : ℕ) (hM : 1 ≤ M) (hMX : M ≤ X) :
    Real.log ((X + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc M (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  induction X, hMX using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc M (M - 1) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; linarith
  | succ k hk ih =>
    have hsplit : Finset.Icc M k = insert k (Finset.Icc M (k - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc M (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hnot]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog
      have hdiff : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- **Headline Theorem of Module 5 (`238C` Theorem 1B — Natural-Density Cliff Collapse):**
Assuming `TaoProp114`, for every downward-forward-invariant subset `B ⊆ ℕ`,
`B ∩ 𝕆` has lower natural density `0` if and only if it has lower logarithmic density `0`. -/
theorem theorem_natural_density_cliff_collapse (h_tao : TaoProp114)
    (B : ℕ → Prop) (hB : DownwardForwardInvariant B) :
    LowerNatDensityZeroOdd B ↔ LowerLogDensityZeroOdd B := by
  constructor
  · -- Hard direction: `LowerNatDensityZeroOdd B → LowerLogDensityZeroOdd B`
    intro hnat ε hε M_req
    -- Choose `m ≥ 1` such that `(511 / 500) / (1024 / 1000)^m ≤ ε / 3`
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 6 by positivity)
      (by norm_num : (1000 / 1024 : ℝ) < 1)
    set m : ℕ := max 1 m₀
    have hm_ge1 : 1 ≤ m := le_max_left 1 m₀
    have hratio_m : (511 / 500 : ℝ) / (1024 / 1000 : ℝ) ^ m ≤ ε / 3 := by
      have hpow : (1000 / 1024 : ℝ) ^ m ≤ ε / 6 :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right 1 m₀)).trans hm₀.le
      have hinv : ((1024 / 1000 : ℝ) ^ m)⁻¹ = (1000 / 1024 : ℝ) ^ m := by
        rw [← inv_pow]; norm_num
      rw [div_eq_mul_inv, hinv]
      linarith
    -- Invoke `m`-fold band chaining with `ε_b = ε / 12`
    set ε_b : ℝ := ε / 12
    obtain ⟨δ₀, hδ₀, Y_chain, hYc2, hchain⟩ := m_fold_band_chaining h_tao hB m hm_ge1 ε_b (by positivity)
    obtain ⟨Y_grow, hYg2, hgrow⟩ := iterScale_log_lower m
    obtain ⟨Y_ov, _, hov⟩ := exists_rpow_neg_le (c := 1 / 1000) (A := 2) (ε := 1)
      (by norm_num) (by norm_num) one_pos
    -- Pick `Y_big` large enough that `1 + 6 * ε_b ≤ (ε / 3) * Real.log Y`
    obtain ⟨Y_log, hY_log⟩ := exists_nat_gt (Real.exp ((1 + 6 * ε_b) / (ε / 3)))
    set Y_req := max (max (max Y_chain Y_grow) (max Y_ov Y_log)) (max M_req 1000)
    -- Use `LowerNatDensityZeroOdd B` to find `X₀ ≥ 3 * Y_req` with `card(B_odd ∩ [1, X₀]) ≤ (δ₀ / 2) * X₀`
    obtain ⟨X₀, hX₀_ge, hX₀_card⟩ := hnat (δ₀ / 2) (half_pos hδ₀) (3 * Y_req)
    set Y := X₀ / 3
    have hY_ge_req : Y_req ≤ Y := by omega
    have hY_ge1000 : 1000 ≤ Y := ((le_max_right M_req 1000).trans (le_max_right _ _)).trans hY_ge_req
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have hdens_Y : (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ) ≤
        δ₀ * ((3 * Y : ℕ) : ℝ) := by
      have hsub : (Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n) ⊆
          (Finset.Icc 1 X₀).filter (fun n => Odd n ∧ B n) := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
      have hX0_le : (X₀ : ℝ) ≤ 2 * ((3 * Y : ℕ) : ℝ) := by exact_mod_cast (by omega : X₀ ≤ 2 * (3 * Y))
      calc (((Finset.Icc 1 (3 * Y)).filter (fun n => Odd n ∧ B n)).card : ℝ)
          ≤ (((Finset.Icc 1 X₀).filter (fun n => Odd n ∧ B n)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (δ₀ / 2) * (X₀ : ℝ) := hX₀_card
        _ ≤ (δ₀ / 2) * (2 * ((3 * Y : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hX0_le (by positivity)
        _ = δ₀ * ((3 * Y : ℕ) : ℝ) := by ring
    set Z := iterScale Y m
    have hY_grow : Y_grow ≤ Y := (((le_max_right Y_chain Y_grow).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hY_ge_req
    have hY_chain : Y_chain ≤ Y := (((le_max_left Y_chain Y_grow).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hY_ge_req
    have ⟨hY_le_Z, hlogZ_ge⟩ := hgrow Y hY_grow
    have hM_le_Z : M_req ≤ Z :=
      (((le_max_left M_req 1000).trans (le_max_right _ _)).trans hY_ge_req).trans hY_le_Z
    refine ⟨Z, hM_le_Z, ?_⟩
    -- Top-down dyadic halving from `U = Z + 1` down to `L₀ = ⌊Y^{511/500}⌋`
    set U := Z + 1
    set L₀ := Nat.floor ((Y : ℝ) ^ (511 / 500 : ℝ))
    have hL0_ge20 : 20 ≤ L₀ := by
      have h1 : (Y : ℝ) ≤ (Y : ℝ) ^ (511 / 500 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      have h2 : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1000
      have h3 : (20 : ℝ) ≤ (L₀ : ℝ) := by linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (511 / 500 : ℝ))]
      exact_mod_cast h3
    have hex : ∃ k : ℕ, halveIter U k ≤ L₀ := ⟨U, (halveIter_self_le_one U).trans (by omega)⟩
    set s := Nat.find hex
    have hs_le : halveIter U s ≤ L₀ := Nat.find_spec hex
    have hs_gt : ∀ i < s, L₀ < halveIter U i := fun i hi => Nat.lt_of_not_le (Nat.find_min hex hi)
    have hshell_ok : ∀ i < s,
        10 ≤ halveIter U (i + 1) ∧
        (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (halveIter U (i + 1) : ℝ) ∧
        (halveIter U (i + 1) : ℝ) ≤ (Z : ℝ) := by
      intro i hi
      have hprev_gt : L₀ < halveIter U i := hs_gt i hi
      have htwo := halveIter_le_two_mul U i
      have hge10 : 10 ≤ halveIter U (i + 1) := by omega
      have hlo : (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (halveIter U (i + 1) : ℝ) := by
        have hYov : Y_ov ≤ Y := (((le_max_left Y_ov Y_log).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY_ge_req
        have hcut := hov Y hYov
        have hmul := mul_le_mul_of_nonneg_right hcut (Real.rpow_pos_of_pos hY_pos (511 / 500 : ℝ)).le
        have hl : 2 * (Y : ℝ) ^ (-(1 / 1000 : ℝ)) * (Y : ℝ) ^ (511 / 500 : ℝ) = 2 * (Y : ℝ) ^ (1021 / 1000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hY_pos]; congr 2; norm_num
        have hpow_cmp : (Y : ℝ) ^ (50 / 49 : ℝ) ≤ (Y : ℝ) ^ (1021 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
        have hL0_gt : (Y : ℝ) ^ (511 / 500 : ℝ) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hreal2 : (L₀ : ℝ) + 1 ≤ 2 * (halveIter U (i + 1) : ℝ) := by
          exact_mod_cast (by omega : L₀ + 1 ≤ 2 * halveIter U (i + 1))
        linarith
      have hhi : (halveIter U (i + 1) : ℝ) ≤ (Z : ℝ) := by
        have hle1 : halveIter U (i + 1) ≤ halveIter U 1 := halveIter_antitone U (by omega)
        have hU1 : halveIter U 1 ≤ Z := by simp only [halveIter, halveStep, U]; omega
        exact_mod_cast (hle1.trans hU1)
      exact ⟨hge10, hlo, hhi⟩
    have hpart := halveIter_partition U s (fun n => Odd n ∧ B n) (fun n => (1 : ℝ) / (n : ℝ)) (fun _ => by positivity)
    have hIco_eq : Finset.Ico 1 U = Finset.Icc 1 Z := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc, U]; omega
    rw [hIco_eq] at hpart
    -- Head harmonic sum on `[1, halveIter U s) ⊆ [1, L₀]`
    have hhead : ∑ n ∈ (Finset.Ico 1 (halveIter U s)).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (n : ℝ) ≤
        1 + (511 / 500 : ℝ) * Real.log (Y : ℝ) := by
      have hsub : (Finset.Ico 1 (halveIter U s)).filter (fun n => Odd n ∧ B n) ⊆ Finset.Icc 1 L₀ := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (harmonic_sum_le_one_add_log L₀ (by omega))
      have hL0_le : (L₀ : ℝ) ≤ (Y : ℝ) ^ (511 / 500 : ℝ) := Nat.floor_le (by positivity)
      have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < L₀)) hL0_le
      rw [Real.log_rpow hY_pos] at hlog
      linarith
    -- Shell harmonic sum: each of the `s` shells contributes at most `ε_b`!
    have hshells : ∑ i ∈ Finset.range s,
        ∑ n ∈ (Finset.Ico (halveIter U (i + 1)) (2 * halveIter U (i + 1))).filter (fun n => Odd n ∧ B n),
          (1 : ℝ) / (n : ℝ) ≤ (s : ℝ) * ε_b := by
      calc ∑ i ∈ Finset.range s,
            ∑ n ∈ (Finset.Ico (halveIter U (i + 1)) (2 * halveIter U (i + 1))).filter (fun n => Odd n ∧ B n),
              (1 : ℝ) / (n : ℝ)
          ≤ ∑ _i ∈ Finset.range s, ε_b := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hok := hshell_ok i (Finset.mem_range.mp hi)
            set Xi := halveIter U (i + 1)
            have hXi_pos : (0 : ℝ) < (Xi : ℝ) := by exact_mod_cast (by omega : 0 < Xi)
            have hcard := hchain Y hY_chain hdens_Y Xi hok.2.1 hok.2.2
            calc ∑ n ∈ (Finset.Ico Xi (2 * Xi)).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (n : ℝ)
                ≤ ∑ _n ∈ (Finset.Ico Xi (2 * Xi)).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (Xi : ℝ) := by
                  refine Finset.sum_le_sum (fun n hn => ?_)
                  have hge : Xi ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
                  exact one_div_le_one_div_of_le hXi_pos (by exact_mod_cast hge)
              _ = (((Finset.Ico Xi (2 * Xi)).filter (fun n => Odd n ∧ B n)).card : ℝ) * ((1 : ℝ) / (Xi : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (ε_b * (Xi : ℝ)) * ((1 : ℝ) / (Xi : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = ε_b := by field_simp
        _ = (s : ℝ) * ε_b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Bound `s ≤ 3 * Real.log (Z + 1) ≤ 3 * Real.log Z + 3`
    have hs_le_log : (s : ℝ) ≤ 3 * Real.log (Z : ℝ) + 3 := by
      have hs3 := halveIter_steps_le_three_log (u := U) (s := s) (by omega) (fun i hi => (hshell_ok i hi).1)
      have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
      have hU_le : (U : ℝ) ≤ 2 * (Z : ℝ) := by exact_mod_cast (by omega : Z + 1 ≤ 2 * Z)
      have hlogU : Real.log (U : ℝ) ≤ Real.log (Z : ℝ) + 1 := by
        have h1 := Real.log_le_log (by positivity) hU_le
        rw [Real.log_mul (by norm_num) hZ_pos.ne'] at h1
        have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    -- Combine: `≤ (511/500) log Y + 3 ε_b log Z + (1 + 3 ε_b) ≤ (ε/3 + ε/4 + ε/3) log Z ≤ ε log Z`!
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := by
      have : (0 : ℝ) < (1024 / 1000 : ℝ) ^ m * Real.log (Y : ℝ) := by positivity
      linarith
    have hterm1 : (511 / 500 : ℝ) * Real.log (Y : ℝ) ≤ (ε / 3) * Real.log (Z : ℝ) := by
      have h1 : Real.log (Y : ℝ) ≤ Real.log (Z : ℝ) / (1024 / 1000 : ℝ) ^ m := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 511 / 500)
      have hrew : (511 / 500 : ℝ) * (Real.log (Z : ℝ) / (1024 / 1000 : ℝ) ^ m) =
          ((511 / 500 : ℝ) / (1024 / 1000 : ℝ) ^ m) * Real.log (Z : ℝ) := by ring
      rw [hrew] at h2
      nlinarith
    have hterm3 : 1 + 3 * ε_b ≤ (ε / 3) * Real.log (Z : ℝ) := by
      have hYlog : Y_log ≤ Y := (((le_max_right Y_ov Y_log).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hY_ge_req
      have hgt : Real.exp ((1 + 6 * ε_b) / (ε / 3)) < (Y : ℝ) :=
        lt_of_lt_of_le hY_log (by exact_mod_cast hYlog)
      have hlogY_gt : (1 + 6 * ε_b) / (ε / 3) < Real.log (Y : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hgt
        rwa [Real.log_exp] at this
      have h1 : 1 + 6 * ε_b < (ε / 3) * Real.log (Y : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hlogY_gt
        linarith
      have hlogY_le_Z : Real.log (Y : ℝ) ≤ Real.log (Z : ℝ) :=
        Real.log_le_log hY_pos (by exact_mod_cast hY_le_Z)
      have hε_b_pos : 0 < ε_b := by positivity
      nlinarith
    have hterm2 : (s : ℝ) * ε_b ≤ (ε / 4) * Real.log (Z : ℝ) + 3 * ε_b := by
      have h := mul_le_mul_of_nonneg_right hs_le_log (by positivity : 0 ≤ ε_b)
      dsimp only [ε_b] at h ⊢
      linarith
    have hpos : 0 < ε * Real.log (Z : ℝ) := mul_pos hε hlogZ_pos
    linarith only [hpart, hhead, hshells, hterm1, hterm2, hterm3, hpos]
  · -- Easy direction: `LowerLogDensityZeroOdd B → LowerNatDensityZeroOdd B` (Abel summation)
    intro hlog
    by_contra hnot
    unfold LowerNatDensityZeroOdd at hnot
    push Not at hnot
    obtain ⟨c, hc, M, hge⟩ := hnot
    set M' := max M 2
    -- Pick `X_big` large enough that `c * (log X - log (M'+1)) > (c / 2) * log X`
    obtain ⟨X_big, hX_big⟩ := exists_nat_gt (Real.exp (2 * Real.log ((M' + 1 : ℕ) : ℝ)))
    obtain ⟨X, hX_ge, hX_log⟩ := hlog (c / 2) (half_pos hc) (max (max M' X_big) 2)
    have hX_ge_M' : M' ≤ X := (le_max_left M' X_big).trans ((le_max_left _ 2).trans hX_ge)
    have hX_ge_big : X_big ≤ X := (le_max_right M' X_big).trans ((le_max_left _ 2).trans hX_ge)
    have hX_ge2 : 2 ≤ X := (le_max_right _ 2).trans hX_ge
    have habel := harmonic_sum_ge_abel (fun m => Odd m ∧ B m) X (by omega)
    have hsub : Finset.Icc M' (X - 1) ⊆ Finset.Icc 1 (X - 1) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hlow : c * (Real.log ((X + 1 : ℕ) : ℝ) - Real.log ((M' + 1 : ℕ) : ℝ)) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (x : ℝ) := by
      calc c * (Real.log ((X + 1 : ℕ) : ℝ) - Real.log ((M' + 1 : ℕ) : ℝ))
          ≤ c * ∑ n ∈ Finset.Icc M' (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_tail_ge_log_diff M' X (by omega) hX_ge_M') hc.le
        _ = ∑ n ∈ Finset.Icc M' (X - 1), c * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.Icc M' (X - 1),
              (((Finset.Icc 1 n).filter (fun m => Odd m ∧ B m)).card : ℝ) *
                ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hn_M : M ≤ n := (le_max_left M 2).trans (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              have : 2 ≤ n := (le_max_right M 2).trans (Finset.mem_Icc.mp hn).1
              exact_mod_cast (by omega : 0 < n)
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
                (1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [hdiff]
            have hcard := (hge n hn_M).le
            calc c * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
                = (c * (n : ℝ)) * ((1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by field_simp
              _ ≤ (((Finset.Icc 1 n).filter (fun m => Odd m ∧ B m)).card : ℝ) *
                    ((1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ∑ n ∈ Finset.Icc 1 (X - 1),
              (((Finset.Icc 1 n).filter (fun m => Odd m ∧ B m)).card : ℝ) *
                ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hinv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) :=
              one_div_le_one_div_of_le hn_pos (by push_cast; linarith)
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ B n), (1 : ℝ) / (x : ℝ) := habel
    have hlogX_gt : 2 * Real.log ((M' + 1 : ℕ) : ℝ) < Real.log (X : ℝ) := by
      have h1 : Real.exp (2 * Real.log ((M' + 1 : ℕ) : ℝ)) < (X : ℝ) :=
        lt_of_lt_of_le hX_big (by exact_mod_cast hX_ge_big)
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hlogX1_gt : Real.log (X : ℝ) < Real.log ((X + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by omega : 0 < X)) (by push_cast; linarith)
    nlinarith

end Syracuse3Adic

#print axioms Syracuse3Adic.syrOffset_listOfWord
#print axioms Syracuse3Adic.syrWord_mod_pow_two_unique
#print axioms Syracuse3Adic.syrWord_prefix_high_exp_unique
#print axioms Syracuse3Adic.sum_prob_overshoot_le
#print axioms Syracuse3Adic.prob_slow_stop_le
#print axioms Syracuse3Adic.card_badStart_le
#print axioms Syracuse3Adic.card_goodStart_B_le
#print axioms Syracuse3Adic.block_sum_tail_le
#print axioms Syracuse3Adic.one_step_dyadic_propagation
#print axioms Syracuse3Adic.one_step_prefix_propagation
#print axioms Syracuse3Adic.m_fold_band_chaining
#print axioms Syracuse3Adic.theorem_natural_density_cliff_collapse
