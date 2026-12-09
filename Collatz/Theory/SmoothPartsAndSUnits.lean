import Collatz.Theory.EffectiveIrrationality
import Collatz.Theory.ValuationsAndOrders
import Collatz.Wave4.CycleArcStability

/-!
# Smooth parts, rough parts and effective separation of powers of two and three

The two parts of a natural number separate its prime powers according to membership
in a finite set. For the primes two and three, this file classifies consecutive smooth
numbers, bounds the height at any fixed positive shift, and proves an optimal uniform
prefactor at exponent 48 for the logarithmic gap.
-/

namespace Collatz.Theory.SmoothPartsAndSUnits

/-! ## Projection onto a finite set of primes

Mathlib assigns the zero factorization to zero. Accordingly the smooth part of
zero is one and its rough part is zero. Composite elements of the indexing set
have exponent zero, so a separate primality certificate for the set is unnecessary.
-/

/-- Product of the full prime powers in `n` indexed by `S`. -/
def smoothPart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

/-- The cofactor left after removing the full prime powers indexed by `S`. -/
def roughPart (S : Finset ℕ) (n : ℕ) : ℕ := n / smoothPart S n

/-- Mathlib's positive integers all of whose prime divisors belong to `S`. -/
abbrev IsSSmooth (S : Finset ℕ) (n : ℕ) : Prop := n ∈ Nat.factoredNumbers S

/-- A positive integer having no prime divisor in `S`. -/
def IsSRough (S : Finset ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ Disjoint n.primeFactors S

@[simp] theorem smoothPart_zero (S : Finset ℕ) : smoothPart S 0 = 1 := by simp [smoothPart]
@[simp] theorem smoothPart_one (S : Finset ℕ) : smoothPart S 1 = 1 := by simp [smoothPart]
@[simp] theorem roughPart_zero (S : Finset ℕ) : roughPart S 0 = 0 := by simp [roughPart]
@[simp] theorem roughPart_one (S : Finset ℕ) : roughPart S 1 = 1 := by simp [roughPart]

theorem smoothPart_pos (S : Finset ℕ) (n : ℕ) : 0 < smoothPart S n :=
  Finset.prod_pos fun p _ => Nat.ordProj_pos n p

private theorem smoothPart_eq_filtered (S : Finset ℕ) (n : ℕ) :
    smoothPart S n = (n.factorization.filter (· ∈ S)).prod (· ^ ·) := by
  unfold smoothPart
  rw [Finsupp.prod_of_support_subset _ (s := S) (fun p hp => (Finset.mem_filter.mp hp).2)
    (· ^ ·) (by simp)]
  exact Finset.prod_congr rfl fun p hp => by simp [hp]

/-- The prime exponents of the smooth part are the restriction of the original exponents. -/
theorem factorization_smoothPart (S : Finset ℕ) (n p : ℕ) :
    (smoothPart S n).factorization p = if p ∈ S then n.factorization p else 0 := by
  have h : n.factorization.filter (· ∈ S) ≤ n.factorization := by
    intro q
    by_cases hq : q ∈ S <;> simp [hq]
  rw [smoothPart_eq_filtered, Nat.factorization_prod_pow_eq_self_of_le_factorization h]
  rfl

theorem smoothPart_dvd (S : Finset ℕ) (n : ℕ) : smoothPart S n ∣ n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  apply (Nat.factorization_le_iff_dvd (smoothPart_pos S n).ne' hn).mp
  intro p
  by_cases hp : p ∈ S <;> simp [factorization_smoothPart, hp]

theorem roughPart_dvd (S : Finset ℕ) (n : ℕ) : roughPart S n ∣ n :=
  Nat.div_dvd_of_dvd (smoothPart_dvd S n)

theorem smoothPart_mul_roughPart (S : Finset ℕ) (n : ℕ) :
    smoothPart S n * roughPart S n = n := Nat.mul_div_cancel' (smoothPart_dvd S n)

theorem roughPart_pos (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : 0 < roughPart S n :=
  Nat.div_pos (Nat.le_of_dvd hn.bot_lt (smoothPart_dvd S n)) (smoothPart_pos S n)

/-- The complementary restriction of the factorization. This also holds at zero. -/
theorem factorization_roughPart (S : Finset ℕ) (n p : ℕ) :
    (roughPart S n).factorization p = if p ∈ S then 0 else n.factorization p := by
  rw [roughPart, Nat.factorization_div (smoothPart_dvd S n), Finsupp.tsub_apply,
    factorization_smoothPart]
  split <;> simp

theorem primeFactors_smoothPart (S : Finset ℕ) (n : ℕ) :
    (smoothPart S n).primeFactors = n.primeFactors ∩ S := by
  ext p
  change p ∈ (smoothPart S n).factorization.support ↔ _
  rw [Finsupp.mem_support_iff, factorization_smoothPart, Finset.mem_inter]
  change _ ↔ p ∈ n.factorization.support ∧ p ∈ S
  rw [Finsupp.mem_support_iff]
  by_cases h : p ∈ S <;> simp [h]

theorem primeFactors_roughPart (S : Finset ℕ) (n : ℕ) :
    (roughPart S n).primeFactors = n.primeFactors \ S := by
  ext p
  change p ∈ (roughPart S n).factorization.support ↔ _
  rw [Finsupp.mem_support_iff, factorization_roughPart, Finset.mem_sdiff]
  change _ ↔ p ∈ n.factorization.support ∧ p ∉ S
  rw [Finsupp.mem_support_iff]
  by_cases h : p ∈ S <;> simp [h]

theorem coprime_roughPart_of_mem {S : Finset ℕ} {p n : ℕ} (hp : p.Prime)
    (hS : p ∈ S) (hn : n ≠ 0) : p.Coprime (roughPart S n) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hmem := hp.mem_primeFactors h (roughPart_pos S hn).ne'
  simp [primeFactors_roughPart, hS] at hmem

theorem coprime_smoothPart_roughPart (S : Finset ℕ) (n : ℕ) :
    (smoothPart S n).Coprime (roughPart S n) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  apply (Nat.disjoint_primeFactors (smoothPart_pos S n).ne' (roughPart_pos S hn).ne').mp
  rw [primeFactors_smoothPart, primeFactors_roughPart]
  exact Finset.disjoint_left.mpr fun _ hp hq =>
    (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mp hp).2

theorem smoothPart_mul (S : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smoothPart S (m * n) = smoothPart S m * smoothPart S n := by
  simp only [smoothPart, Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib]

theorem roughPart_mul (S : Finset ℕ) (m n : ℕ) :
    roughPart S (m * n) = roughPart S m * roughPart S n := by
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hn := eq_or_ne n 0
  · simp
  simp only [roughPart, smoothPart_mul S hm hn]
  exact (Nat.div_mul_div_comm (smoothPart_dvd S m) (smoothPart_dvd S n)).symm

theorem smoothPart_dvd_of_subset {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
    smoothPart S n ∣ smoothPart T n := by
  apply (Nat.factorization_le_iff_dvd (smoothPart_pos S n).ne' (smoothPart_pos T n).ne').mp
  intro p
  by_cases hp : p ∈ S
  · simp [factorization_smoothPart, hp, h hp]
  · simp [factorization_smoothPart, hp]

theorem roughPart_dvd_of_subset {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
    roughPart T n ∣ roughPart S n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  apply (Nat.factorization_le_iff_dvd (roughPart_pos T hn).ne' (roughPart_pos S hn).ne').mp
  intro p
  by_cases hp : p ∈ S
  · simp [factorization_roughPart, hp, h hp]
  · by_cases ht : p ∈ T <;> simp [factorization_roughPart, hp, ht]

theorem smoothPart_mono {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
    smoothPart S n ≤ smoothPart T n :=
  Nat.le_of_dvd (smoothPart_pos _ _) (smoothPart_dvd_of_subset h n)

theorem roughPart_antitone {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
    roughPart T n ≤ roughPart S n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  exact Nat.le_of_dvd (roughPart_pos _ hn) (roughPart_dvd_of_subset h n)

theorem smoothPart_gcd (S : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smoothPart S (m.gcd n) = (smoothPart S m).gcd (smoothPart S n) := by
  apply Nat.eq_of_factorization_eq (smoothPart_pos _ _).ne'
    (Nat.gcd_ne_zero_left (smoothPart_pos S m).ne')
  intro p
  rw [factorization_smoothPart, Nat.factorization_gcd hm hn,
    Nat.factorization_gcd (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne']
  by_cases hp : p ∈ S <;> simp [Finsupp.inf_apply, factorization_smoothPart, hp]

theorem smoothPart_lcm (S : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smoothPart S (m.lcm n) = (smoothPart S m).lcm (smoothPart S n) := by
  apply Nat.eq_of_factorization_eq (smoothPart_pos _ _).ne'
    (Nat.lcm_ne_zero (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne')
  intro p
  rw [factorization_smoothPart, Nat.factorization_lcm hm hn,
    Nat.factorization_lcm (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne']
  by_cases hp : p ∈ S <;> simp [Finsupp.sup_apply, factorization_smoothPart, hp]

theorem roughPart_gcd (S : Finset ℕ) (m n : ℕ) :
    roughPart S (m.gcd n) = (roughPart S m).gcd (roughPart S n) := by
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hn := eq_or_ne n 0
  · simp
  apply Nat.eq_of_factorization_eq (roughPart_pos S (Nat.gcd_ne_zero_left hm)).ne'
    (Nat.gcd_ne_zero_left (roughPart_pos S hm).ne')
  intro p
  rw [factorization_roughPart, Nat.factorization_gcd hm hn,
    Nat.factorization_gcd (roughPart_pos S hm).ne' (roughPart_pos S hn).ne']
  by_cases hp : p ∈ S <;> simp [Finsupp.inf_apply, factorization_roughPart, hp]

theorem roughPart_lcm (S : Finset ℕ) (m n : ℕ) :
    roughPart S (m.lcm n) = (roughPart S m).lcm (roughPart S n) := by
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hn := eq_or_ne n 0
  · simp
  apply Nat.eq_of_factorization_eq (roughPart_pos S (Nat.lcm_ne_zero hm hn)).ne'
    (Nat.lcm_ne_zero (roughPart_pos S hm).ne' (roughPart_pos S hn).ne')
  intro p
  rw [factorization_roughPart, Nat.factorization_lcm hm hn,
    Nat.factorization_lcm (roughPart_pos S hm).ne' (roughPart_pos S hn).ne']
  by_cases hp : p ∈ S <;> simp [Finsupp.sup_apply, factorization_roughPart, hp]

theorem isSSmooth_smoothPart (S : Finset ℕ) (n : ℕ) : IsSSmooth S (smoothPart S n) :=
  Nat.mem_factoredNumbers_of_primeFactors_subset (smoothPart_pos _ _).ne'
    (by rw [primeFactors_smoothPart]; exact Finset.inter_subset_right)

theorem isSRough_roughPart (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    IsSRough S (roughPart S n) :=
  ⟨(roughPart_pos _ hn).ne', by rw [primeFactors_roughPart]; exact Finset.sdiff_disjoint⟩

theorem isSSmooth_iff_smoothPart_eq {S : Finset ℕ} {n : ℕ} :
    IsSSmooth S n ↔ smoothPart S n = n := by
  constructor
  · intro hs
    obtain ⟨hn, h⟩ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hs
    apply Nat.eq_of_factorization_eq (smoothPart_pos _ _).ne' hn
    intro p
    rw [factorization_smoothPart]
    split_ifs with hp
    · rfl
    · exact (Finsupp.notMem_support_iff.mp (fun hm => hp (h hm))).symm
  · intro h
    exact h ▸ isSSmooth_smoothPart S n

theorem isSSmooth_iff_roughPart_eq_one {S : Finset ℕ} {n : ℕ} :
    IsSSmooth S n ↔ roughPart S n = 1 := by
  rw [isSSmooth_iff_smoothPart_eq]
  constructor
  · intro h
    rw [roughPart, h]
    exact Nat.div_self (h ▸ smoothPart_pos S n)
  · intro h
    simpa [h] using smoothPart_mul_roughPart S n

theorem isSRough_iff_forall_not_dvd {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    IsSRough S n ↔ ∀ p ∈ S, p.Prime → ¬ p ∣ n := by
  simp only [IsSRough, hn, ne_eq, not_false_eq_true, true_and, Finset.disjoint_left]
  constructor
  · intro h p hS hp hpn
    exact h (hp.mem_primeFactors hpn hn) hS
  · intro h p hp hS
    exact h p hS (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem isSRough_iff_smoothPart_eq_one {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    IsSRough S n ↔ smoothPart S n = 1 := by
  constructor
  · intro h
    apply Nat.eq_of_factorization_eq (smoothPart_pos _ _).ne' one_ne_zero
    intro p
    rw [factorization_smoothPart]
    by_cases hp : p ∈ S
    · have hnot : p ∉ n.factorization.support := fun hm => Finset.disjoint_left.mp h.2 hm hp
      simp [hp, Finsupp.notMem_support_iff.mp hnot]
    · simp [hp]
  · intro h
    have hself : roughPart S n = n := by simpa [h] using smoothPart_mul_roughPart S n
    exact hself ▸ isSRough_roughPart S hn

theorem isSRough_iff_roughPart_eq {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    IsSRough S n ↔ roughPart S n = n := by
  constructor
  · intro h
    simpa [(isSRough_iff_smoothPart_eq_one hn).mp h] using smoothPart_mul_roughPart S n
  · intro h
    exact h ▸ isSRough_roughPart S hn

/-- The smooth part is the greatest smooth divisor of a positive integer. -/
theorem dvd_smoothPart_iff {S : Finset ℕ} {d n : ℕ} (hn : n ≠ 0) :
    d ∣ smoothPart S n ↔ d ∣ n ∧ IsSSmooth S d := by
  constructor
  · intro h
    exact ⟨h.trans (smoothPart_dvd _ _), Nat.mem_factoredNumbers_of_dvd (isSSmooth_smoothPart _ _) h⟩
  · rintro ⟨⟨k, rfl⟩, hd⟩
    rw [smoothPart_mul S hd.1 (right_ne_zero_of_mul hn), isSSmooth_iff_smoothPart_eq.mp hd]
    exact dvd_mul_right _ _

/-- The rough part is the greatest rough divisor of a positive integer. -/
theorem dvd_roughPart_iff {S : Finset ℕ} {d n : ℕ} (hn : n ≠ 0) :
    d ∣ roughPart S n ↔ d ∣ n ∧ IsSRough S d := by
  constructor
  · intro h
    have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (roughPart_pos _ hn).ne' h
    refine ⟨h.trans (roughPart_dvd _ _), (isSRough_iff_forall_not_dvd hd).mpr ?_⟩
    intro p hS hp hpd
    exact hp.coprime_iff_not_dvd.mp (coprime_roughPart_of_mem hp hS hn) (hpd.trans h)
  · rintro ⟨⟨k, rfl⟩, hd⟩
    rw [roughPart_mul, (isSRough_iff_roughPart_eq hd.1).mp hd]
    exact dvd_mul_right _ _

/-- A smooth first endpoint and the smooth part of the common divisor give a
lower bound by divisibility, for every shift. -/
theorem smooth_dvd_smoothPart_mul_add {S : Finset ℕ} {t : ℕ} (hs : IsSSmooth S t) (c : ℕ) :
    t * smoothPart S (t.gcd c) ∣ smoothPart S (t * (t + c)) := by
  have ht := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hs).1
  rw [smoothPart_mul _ ht (by omega), isSSmooth_iff_smoothPart_eq.mp hs]
  apply Nat.mul_dvd_mul_left
  apply (dvd_smoothPart_iff (by omega : t + c ≠ 0)).mpr
  exact ⟨(smoothPart_dvd _ _).trans (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)),
    isSSmooth_smoothPart _ _⟩

/-- Comparison of the elementary valuation in T1 with Mathlib's prime factorization. -/
theorem padicVal_eq_factorization {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicVal p n = n.factorization p := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  exact (padicVal_eq_iff hp.two_le hn.bot_lt).mpr
    ⟨Nat.ordProj_dvd n p, Nat.pow_succ_factorization_not_dvd hn hp⟩

/-- The smooth part at the two primes occurring in the Collatz map. -/
abbrev twoThreeSmooth := smoothPart {2, 3}

/-- The complementary factor after stripping twos and threes. -/
abbrev twoThreeRough := roughPart {2, 3}

theorem twoThreeSmooth_eq (n : ℕ) :
    twoThreeSmooth n = 2 ^ padicVal 2 n * 3 ^ padicVal 3 n := by
  rw [padicVal_eq_factorization Nat.prime_two, padicVal_eq_factorization Nat.prime_three]
  simp [twoThreeSmooth, smoothPart]

theorem twoThreeRough_eq_one_iff {n : ℕ} :
    twoThreeRough n = 1 ↔ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  constructor
  · intro h
    exact ⟨_, _, (isSSmooth_iff_smoothPart_eq.mp (isSSmooth_iff_roughPart_eq_one.mpr h)).symm.trans
      (twoThreeSmooth_eq n)⟩
  · rintro ⟨a, b, rfl⟩
    apply isSSmooth_iff_roughPart_eq_one.mp
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by positivity)
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hprime.dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h)
      simp [this]

theorem twoThreeRough_eq_self_iff {n : ℕ} (hn : n ≠ 0) :
    twoThreeRough n = n ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  rw [← isSRough_iff_roughPart_eq hn, isSRough_iff_forall_not_dvd hn]
  simp [Nat.prime_two, Nat.prime_three]

/-! ## A uniform LCM estimate and effective two-logarithm constants -/

section TwoLogConstants

open Collatz.Theory.EffectiveIrrationality
open Finset

/-- The multinomial coefficient attached to the subdivision `6 = 3 + 2 + 1`. -/
private def sixBlock (m : ℕ) := (6*m).choose (3*m) * (3*m).choose (2*m)

private theorem sixBlock_pos (m : ℕ) : 0 < sixBlock m :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private theorem sixBlock_factorial (m : ℕ) :
    sixBlock m * (3*m).factorial * (2*m).factorial * m.factorial = (6*m).factorial := by
  have step (r s : ℕ) := Nat.choose_mul_factorial_mul_factorial
    (show r ≤ r+s by omega)
  have h := step (3*m) (3*m)
  have j := step (2*m) m
  rw [show 3*m + 3*m = 6*m by omega, show 6*m - 3*m = 3*m by omega] at h
  rw [show 2*m + m = 3*m by omega, show 3*m - 2*m = m by omega] at j
  unfold sixBlock
  rw [← h, ← j]
  ring

/-- Every prime power in `(m,6m]` contributes a carry to the multinomial. -/
private theorem sixBlock_dvd (m : ℕ) :
    Nat.lcmUpto (6*m) ∣ Nat.lcmUpto m * sixBlock m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sixBlock]
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
      (mul_ne_zero (Nat.lcmUpto_ne_zero _) (sixBlock_pos _).ne')).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (sixBlock_pos _).ne',
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  let s := Ico 1 (p.log (6*m)+1)
  have hf (u : ℕ) (hu : u ≤ 6*m) :
      u.factorial.factorization p = ∑ i ∈ s, u / p^i :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hu).trans_lt (by omega))
  have h := congrArg (fun k : ℕ ↦ k.factorization p) (sixBlock_factorial m)
  have hpos := sixBlock_pos m
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply] at h
  simp (disch := omega) only [hf] at h
  have carry (q : ℕ) (h0 : 0 < q) (hq : q ≤ 6*m) :
      3*m/q + 2*m/q + m/q + (if m < q then 1 else 0) ≤ 6*m/q := by
    have cv (u d : ℕ) (hd : 0 < d) (he : u*d=6) :
        u*m/q = (6*m/q)/d := by
      rw [Nat.div_div_eq_div_mul, mul_comm q d, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [← he, mul_right_comm, Nat.mul_div_cancel _ hd]
    have cv1 := cv 1 6 (by decide) (by decide)
    rw [one_mul] at cv1
    rw [cv 3 2 (by decide) (by decide), cv 2 3 (by decide) (by decide), cv1]
    split_ifs with hg
    · have hlow := Nat.div_pos hq h0
      have hlt : 6*m/q < 6 := (Nat.div_lt_iff_lt_mul h0).mpr (by omega)
      omega
    · omega
  have hs := sum_le_sum (s := s) (fun i hi ↦ carry (p^i) (pow_pos hp.pos _)
    (Nat.pow_le_of_le_log (by positivity : 6*m ≠ 0) (show i ≤ p.log (6*m) by
      have := (mem_Ico.mp hi).2
      omega)))
  simp only [sum_add_distrib, sum_boole] at hs
  have hh : s.filter (fun i ↦ m < p^i) = Ioc (p.log m) (p.log (6*m)) := by
    ext i
    simp [s, ← Nat.log_lt_iff_lt_pow hp.one_lt hm]
    omega
  rw [hh, Nat.card_Ioc, Nat.cast_id] at hs
  omega

private theorem sixBlock_le (m : ℕ) : sixBlock m ≤ 432^m := by
  have h1 : (6*m).choose (3*m) ≤ 64^m := by
    simpa only [Nat.centralBinom, show 6*m = 2*(3*m) by omega,
      pow_mul, show (4:ℕ)^3 = 64 by decide] using Nat.centralBinom_le_four_pow (3*m)
  have h2 : 4^m * (3*m).choose (2*m) ≤ 27^m := by
    have h := single_le_sum (f := fun j : ℕ ↦ 2^j * 1^(3*m-j) * (3*m).choose j)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (show 2*m < 3*m+1 by omega))
    have he := add_pow (2:ℕ) 1 (3*m)
    simp only [Nat.cast_id] at he
    rw [← he] at h
    simpa only [one_pow, mul_one, pow_mul, show (2:ℕ)^2=4 by decide,
      show (2+1 : ℕ)^3=27 by decide] using h
  unfold sixBlock
  calc
    _ ≤ 64^m * (3*m).choose (2*m) := Nat.mul_le_mul_right _ h1
    _ = 16^m * (4^m * (3*m).choose (2*m)) := by rw [← mul_assoc, ← mul_pow]; rfl
    _ ≤ 16^m * 27^m := Nat.mul_le_mul_left _ h2
    _ = 432^m := by rw [← mul_pow]; rfl

set_option maxRecDepth 16384 in
private theorem lcmUpto_small_seven_halves {n : ℕ} (hn : n ≤ 210) :
    Nat.lcmUpto n * 2^n ≤ 7^n := by
  have cert : (List.range 211).all
      (fun j => decide (Nat.lcmUpto j * 2^j ≤ 7^j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert n (List.mem_range.mpr (by omega)))

/-- A uniform denominator bound with no prefactor. Above 210 the slack between
the multinomial growth `432` and `(7/2)^5` pays for rounding to a multiple of six. -/
theorem lcmUpto_le_seven_halves_pow (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (7/2 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 210
    · rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast lcmUpto_small_seven_halves hn
    let m := (n+5)/6
    have hm : m < n := by dsimp [m]; omega
    have hround : n ≤ 6*m := by dsimp [m]; omega
    have hexp : 6*m ≤ n+5 := by dsimp [m]; omega
    have hg : 35 ≤ m := by dsimp [m]; omega
    have step : Nat.lcmUpto n ≤ Nat.lcmUpto m * 432^m :=
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hround)).trans
        ((Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (sixBlock_pos _))
          (sixBlock_dvd m)).trans (Nat.mul_le_mul_left _ (sixBlock_le m)))
    let r := (7/2 : ℝ)
    have hslack : r^5 ≤ (r^5 / 432)^m :=
      (by norm_num [r] : r^5 ≤ (r^5 / 432)^35).trans
        (pow_le_pow_right₀ (by norm_num [r]) hg)
    have hpaid : r^5 * (432:ℝ)^m ≤ (r^5)^m := by
      rwa [div_pow (r^5) 432, le_div_iff₀ (by positivity)] at hslack
    change _ ≤ r^n
    apply le_of_mul_le_mul_left (a := r^5) _ (by positivity)
    calc
      _ ≤ r^5 * ((Nat.lcmUpto m : ℝ) * (432:ℝ)^m) := by
        gcongr
        exact_mod_cast step
      _ ≤ r^m * (r^5 * 432^m) := by rw [mul_left_comm]; gcongr; exact ih m hm
      _ ≤ r^m * (r^5)^m := by gcongr
      _ = r^(6*m) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ r^(n+5) := pow_le_pow_right₀ (by norm_num [r]) hexp
      _ = r^5 * r^n := by rw [pow_add, mul_comm]

private theorem sixBlock_moment_estimates (i : ℕ) :
    let d := (Nat.lcmUpto (16*i+1) : ℝ)
    |(twoLogCoeff i : ℝ)| ≤ 35*(6*(10:ℝ)^36)^i ∧
    d*|twoLogMomentLeft i| ≤ 7/(52/5 : ℝ)^i ∧
    d*|twoLogMomentRight i| ≤ 7/(52/5 : ℝ)^i ∧
    (1/1000:ℝ)/(7000000000:ℝ)^i ≤ d*twoLogMomentRight i := by
  let r := (7/2 : ℝ)
  let d := (Nat.lcmUpto (16*i+1) : ℝ)
  have hd : d ≤ r^(16*i+1) := lcmUpto_le_seven_halves_pow _
  have hc : |((twoLogPolynomial i).coeff (12*i) : ℝ)| ≤ 10^(28*i+1) := by
    exact_mod_cast twoLogPolynomial_coeff_bound i (12*i)
  refine ⟨?_, ?_⟩
  · simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc
      _ ≤ r^(16*i+1) * 10^(28*i+1) := mul_le_mul hd hc (abs_nonneg _) (by positivity)
      _ = 35*((r^16*10^28)^i) := by
        rw [pow_succ', pow_succ' (10:ℝ), pow_mul, pow_mul, mul_pow]
        dsimp [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num [r]) _) (by norm_num)
  have upper {z : ℝ} (h : |z| ≤ 2*(((9/10)/4^8:ℝ)^(2*i))) :
      d*|z| ≤ 7/(52/5 : ℝ)^i := by
    calc
      _ ≤ r^(16*i+1) * (2*(((9/10)/4^8:ℝ)^(2*i))) :=
        mul_le_mul hd h (abs_nonneg _) (by positivity)
      _ = 7 * (r^16 * (((9/10)/4^8:ℝ)^2))^i := by
        rw [pow_succ', pow_mul, pow_mul, mul_pow]
        dsimp [r]; ring
      _ ≤ 7 * ((52/5 : ℝ)⁻¹)^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num [r]) _) (by norm_num)
      _ = _ := by rw [inv_pow, div_eq_mul_inv 7]
  have hz : 0 ≤ (((9/10)/4^8:ℝ)^(2*i)) := by positivity
  refine ⟨upper (twoLogMoment_abs_le i).1,
    upper ((twoLogMoment_abs_le i).2.trans (by linarith only [hz])), ?_⟩
  have hdlo : (65536:ℝ)^i ≤ d := by
    change _ ≤ (Nat.lcmUpto (16*i+1):ℝ)
    exact_mod_cast (show (65536:ℕ)^i ≤ Nat.lcmUpto (16*i+1) by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Nat.lcmUpto_pos _
      · rw [show (65536:ℕ) = 2^16 by decide, ← pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans
          (Chebyshev.two_pow_le_lcmUpto (by omega)))
  calc
    _ = (1/1000:ℝ)*((1/7000000000:ℝ)^i) := by
      rw [one_div (7000000000:ℝ), inv_pow, div_eq_mul_inv]
    _ ≤ (1/144:ℝ)*(65536*(1/20000000:ℝ)^2)^i :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
        (by positivity) (by positivity)
    _ = (65536:ℝ)^i*((1/144:ℝ)*(1/20000000:ℝ)^(2*i)) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := mul_le_mul hdlo (twoLogMomentRight_lower i) (by positivity) (by dsimp [d]; positivity)

private theorem round_sixBlock_measure {K : ℕ} (hk : 0 < K) :
    let B := 6*(10:ℝ)^36*7000000000
    let μ := Real.log B / Real.log (52/5)
    1 / ((10:ℝ)^132*(K:ℝ)^46) ≤
      min (1/2) (1/1000) / (35*B*(max 1 (8*(7:ℝ)))^μ) * (K:ℝ)^(-μ) := by
  let B := 6*(10:ℝ)^36*7000000000
  let μ := Real.log B / Real.log (52/5)
  change _ ≤ min (1/2:ℝ) (1/1000) / (35*B*(max 1 (8*(7:ℝ)))^μ) * (K:ℝ)^(-μ)
  have hμ : μ ≤ 46 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 52/5))).mpr
    have hb : B ≤ (52/5 : ℝ)^46 := by norm_num [B]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by dsimp [B]; positivity) hb
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have pow46 {x : ℝ} (hx : 1 ≤ x) : x^μ ≤ x^46 := by
    rw [← Real.rpow_natCast x 46]
    exact Real.rpow_le_rpow_of_exponent_le hx hμ
  have hc : 1000 * (35*B*(56:ℝ)^μ) ≤ 10^132 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow46 (by norm_num)) (by positivity))
      (by norm_num)).trans (by norm_num [B])
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    show max 1 (8*(7:ℝ)) = 56 by norm_num, Real.rpow_neg (Nat.cast_nonneg K),
    div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hc (pow46 hk') (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

/-- Applying the signed-moment criterion with the uniform `(7/2)^n` denominator
estimate gives exponent 46 directly, before finite-denominator improvement. -/
theorem two_log_power_bound_forty_six (S K : ℕ) (hk : 0 < K) :
    1 / ((10:ℝ)^132 * (K:ℝ)^46) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  apply two_log_power_transfer (F := fun k => 1 / ((10:ℝ)^132 * (k:ℝ)^46)) _ _ S K hk
  · intro k hk'
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk'
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (100:ℝ) ≤ 10^132).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk₁))
  · intro m n k hm hn hmk hnk
    choose A B hA hB using twoLog_approximants
    apply (round_sixBlock_measure (K := k) (by omega)).trans
    apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
      (c := 1/1000) (D := 35) (E := 7) (ρ := 52/5)
      (Q := 6*10^36) (T := 7000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmk hnk
    · exact fun i => (sixBlock_moment_estimates i).1
    · intro i
      rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
      exact max_le (sixBlock_moment_estimates i).2.1 (sixBlock_moment_estimates i).2.2.1
    · intro i
      rw [hA i, hB i]
      obtain ⟨hl, hr⟩ := twoLogMoment_signs i
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
        (mul_nonneg (by positivity) hr)
    · intro i
      rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
      exact (sixBlock_moment_estimates i).2.2.2.trans (le_max_right _ _)

/-- The convergent `485/306` controls the first 200 denominators. -/
private theorem small_two_log_gap (S K : ℕ) (hk : 0 < K) (hmax : K ≤ 200) :
    1 / (1000 : ℝ) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  have hres : |(485:ℝ)*Real.log 2 - 306*Real.log 3| ≤ 1/900 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
      Real.log_three_lt_d9, Real.log_three_gt_d9]
  have h := finite_gap_of_coprime_approximant (P := 485) (Q := 306) (S := (S:ℤ))
    (K := (K:ℤ)) (u := Real.log 2) (v := Real.log 3) (G := 1/1000)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (by exact_mod_cast hk)
    (by omega) (Real.log_pos (by norm_num))
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h
  apply h
  have hb := mul_le_mul (by exact_mod_cast hmax : (K:ℝ) ≤ 200) hres (abs_nonneg _) (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- Beyond denominator one, the finite certificates and the Laurent bound
give prefactor one at exponent 48. -/
theorem two_log_power_bound_of_two_le (S K : ℕ) (hK : 2 ≤ K) :
    1 / (K : ℝ)^48 ≤ |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  have hk : 0 < K := by omega
  by_cases hsmall : K ≤ 200
  · apply le_trans _ (small_two_log_gap S K hk hsmall)
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (1000 : ℝ) ≤ 2^48 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast hK
  by_cases hmed : K ≤ 10^100
  · apply le_trans _ (finite_two_log_bound hk hmed)
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (10 : ℝ)^110 ≤ 200^48 := by norm_num
      _ ≤ _ := by gcongr; exact_mod_cast (show 200 ≤ K by omega)
  apply le_trans _ (two_log_power_bound_forty_six S K hk)
  apply one_div_le_one_div_of_le (by positivity)
  have hlarge : (10 : ℝ)^100 ≤ K := by exact_mod_cast le_of_lt (lt_of_not_ge hmed)
  calc
    _ ≤ ((10 : ℝ)^100)^2 * (K : ℝ)^46 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (K : ℝ)^2 * K^46 := by gcongr
    _ = _ := by ring

private theorem log_four_thirds_eq :
    Real.log (4/3) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num

/-- The uniform exponent-48 floor with its optimal prefactor, attained at
numerator two and denominator one. -/
theorem two_log_power_bound_optimal (S K : ℕ) (hk : 0 < K) :
    Real.log (4/3) / (K : ℝ)^48 ≤ |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  rcases eq_or_ne K 1 with rfl | h1
  · simp only [Nat.cast_one, one_pow, div_one, one_mul, log_four_thirds_eq]
    by_cases hs : S ≤ 1
    · have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S : ℝ) ≤ 1)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      exact (by linarith [Real.log_two_lt_d9, Real.log_three_gt_d9] :
        2*Real.log 2 - Real.log 3 ≤ -((S : ℝ)*Real.log 2 - Real.log 3)).trans (neg_le_abs _)
    · have h := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 2 ≤ S by omega) : (2 : ℝ) ≤ S)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      exact (sub_le_sub_right h _).trans (le_abs_self _)
  · have hc : Real.log (4/3) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)).trans (by norm_num)
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (two_log_power_bound_of_two_le S K (by omega))

open Collatz.Wave3.TwoSidedCycles in
/-- The optimal exponent-48 floor in the positive-gap interface. -/
theorem optimal_linearFormBound : LinearFormBound (fun k => Real.log (4/3) / (k : ℝ)^48) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S : ℝ)*Real.log 2 - K*Real.log 3 from hg)] using
    two_log_power_bound_optimal S K hk

open Collatz.Wave3.TwoSidedCycles in
/-- A coefficient gives a uniform exponent-48 bound precisely up to
`log (4/3)`. Evaluating the positive-gap interface at `(2,1)` gives necessity. -/
theorem linearFormBound_exponent48_iff (C : ℝ) :
    LinearFormBound (fun k => C / (k : ℝ)^48) ↔ C ≤ Real.log (4/3) := by
  constructor
  · intro h
    have he : logGap 2 1 = Real.log (4/3) := by
      simp only [logGap, Nat.cast_ofNat, Nat.cast_one, one_mul, log_four_thirds_eq]
    have hg : 0 < logGap 2 1 := he ▸ Real.log_pos (by norm_num)
    simpa only [Nat.cast_one, one_pow, div_one, he] using h 2 1 (by decide) hg
  · intro h S K hk hg
    exact (div_le_div_of_nonneg_right h (by positivity)).trans (optimal_linearFormBound S K hk hg)

/-- Rational-coefficient version of the optimal floor for use in integral estimates. -/
theorem two_log_power_bound_refined (S K : ℕ) (hk : 0 < K) :
    1 / (4 * (K : ℝ)^48) ≤ |(S : ℝ)*Real.log 2 - K*Real.log 3| := by
  calc
    1 / (4 * (K : ℝ)^48) = (1/4) / (K : ℝ)^48 := (div_div _ _ _).symm
    _ ≤ Real.log (4/3) / (K : ℝ)^48 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [log_four_thirds_eq]
      linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
    _ ≤ _ := two_log_power_bound_optimal S K hk

open Collatz.Wave3.TwoSidedCycles in
/-- The small-prefactor bound in the interface used by the circuit-chain filter. -/
theorem refined_linearFormBound : LinearFormBound (fun k => 1 / (4 * (k:ℝ)^48)) := by
  intro S K hk hg
  simpa only [logGap, abs_of_pos (show 0 < (S:ℝ)*Real.log 2 - K*Real.log 3 from hg)] using
    two_log_power_bound_refined S K hk

/-- The same floor permits a signed numerator. This form applies directly
to the difference between the exponent vectors of two smooth numbers. -/
theorem two_log_power_bound_refined_int (S K : ℤ) (hk : 0 < K) :
    1 / (4 * (K : ℝ)^48) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  lift K to ℕ using hk.le
  have hK : 0 < K := by exact_mod_cast hk
  by_cases hs : 0 ≤ S
  · lift S to ℕ using hs
    simpa only [Int.cast_natCast] using two_log_power_bound_refined S K hK
  · have h := two_log_power_bound_refined 0 K hK
    have hneg := mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast (le_of_lt (lt_of_not_ge hs)) : (S : ℝ) ≤ 0)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hp : 0 ≤ (K : ℝ) * Real.log 3 := by positivity
    simp only [Nat.cast_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg hp] at h
    simp only [Int.cast_natCast]
    exact h.trans ((by linarith only [hneg] :
      (K : ℝ) * Real.log 3 ≤ -((S : ℝ) * Real.log 2 - K * Real.log 3)).trans (neg_le_abs _))

open Collatz.Wave3.TwoSidedCycles in
/-- Pointwise maximum of the exponent-22, exponent-46, and exponent-48 floors. -/
theorem combined_linearFormBound : LinearFormBound (fun k =>
    max (1 / ((10 : ℝ)^28200 * (k : ℝ)^22))
      (max (1 / ((10 : ℝ)^132 * (k : ℝ)^46)) (Real.log (4/3) / (k : ℝ)^48))) := by
  intro s k hk hg
  apply max_le (polynomial_linearFormBound_twenty_two s k hk hg)
  apply max_le _ (optimal_linearFormBound s k hk hg)
  simpa only [logGap, abs_of_pos (show 0 < (s : ℝ)*Real.log 2 - k*Real.log 3 from hg)] using
    two_log_power_bound_forty_six s k hk

end TwoLogConstants

/-! ## Consecutive powers and consecutive smooth numbers -/

private theorem three_pow_mod_eight (b : ℕ) : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem val_zero_of_not_dvd {p n : ℕ} (h : ¬p ∣ n) : padicVal p n = 0 := by
  rw [padicVal.eq_def]
  simp [h]

private theorem three_primary_two_pow_succ_le {a : ℕ} (ha : 0 < a) :
    3 ^ padicVal 3 (2 ^ a + 1) ≤ 3 * a := by
  by_cases h3 : ¬3 ∣ 2 ^ a + 1
  · rw [val_zero_of_not_dvd h3, pow_zero]
    omega
  push Not at h3
  have hodd : a % 2 = 1 := by
    by_contra hodd
    have he : a = 2 * (a / 2) := by omega
    have hrem : 2 ^ a % 3 = 1 := by
      rw [he, Nat.pow_mul, show 2 ^ 2 = 4 by decide, Nat.pow_mod]
      simp
    omega
  have hv := lte_odd_prime_add (a := 2) (b := 1) isPrime_three (by decide) ha hodd
    (by decide) (by decide)
  have hval : padicVal 3 (2 + 1) = 1 := (padicVal_eq_iff (by decide) (by decide)).2 (by decide)
  simp only [one_pow, hval] at hv
  rw [hv, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd ha (pow_padicVal_dvd (by decide : 2 ≤ 3) a))

private theorem three_mul_lt_two_pow {a : ℕ} (h : 4 ≤ a) : 3 * a < 2 ^ a := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- The two orientations of the elementary Catalan equation for bases two and three.
The exponent of three may vanish, giving the consecutive powers 1 and 2. -/
theorem consecutive_two_three_powers_iff (a b : ℕ) :
    (2 ^ a + 1 = 3 ^ b ∨ 3 ^ b + 1 = 2 ^ a) ↔
      (a, b) ∈ ({(1, 0), (1, 1), (2, 1), (3, 2)} : Finset (ℕ × ℕ)) := by
  constructor
  · intro h
    have ha : a ≤ 3 := by
      by_contra! hlarge
      rcases h with h | h
      · have hle := three_primary_two_pow_succ_le (by omega : 0 < a)
        rw [h, padicVal_self_pow (by decide : 2 ≤ 3)] at hle
        have hlt := three_mul_lt_two_pow (by omega : 4 ≤ a)
        omega
      · have hd : 8 ∣ 2 ^ a := pow_dvd_pow 2 (by omega : 3 ≤ a)
        rw [← h] at hd
        rcases three_pow_mod_eight b with hm | hm <;> omega
    have hb : b ≤ 2 := by
      by_contra! hlarge
      have hpow : 27 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide : 0 < 3) hlarge
      have hsmall : 2 ^ a ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      omega
    interval_cases a <;> interval_cases b <;> norm_num at *
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Integer absolute-difference formulation of the four exponent pairs. -/
theorem abs_two_pow_sub_three_pow_eq_one_iff (a b : ℕ) :
    |(2 : ℤ) ^ a - 3 ^ b| = 1 ↔
      (a, b) ∈ ({(1, 0), (1, 1), (2, 1), (3, 2)} : Finset (ℕ × ℕ)) := by
  rw [← consecutive_two_three_powers_iff, abs_eq (by decide : (0 : ℤ) ≤ 1)]
  rw [show (2 : ℤ) ^ a = ((2 ^ a : ℕ) : ℤ) by norm_cast,
      show (3 : ℤ) ^ b = ((3 ^ b : ℕ) : ℤ) by norm_cast]
  omega

private theorem one_exponent_zero_of_dvd_succ {p n a b : ℕ} (hp : 1 < p)
    (hn : p ^ a ∣ n) (hs : p ^ b ∣ n + 1) : a = 0 ∨ b = 0 := by
  by_contra! h
  have hpn := dvd_trans (dvd_pow_self p h.1) hn
  have hps := dvd_trans (dvd_pow_self p h.2) hs
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hpn).mp hps)
  omega

private theorem consecutive_smooth_values {t a b c d : ℕ}
    (ht : t = 2 ^ a * 3 ^ b) (hs : t + 1 = 2 ^ c * 3 ^ d) :
    t ∈ ({1, 2, 3, 8} : Finset ℕ) := by
  have h2 := one_exponent_zero_of_dvd_succ (by decide : 1 < 2)
    (ht ▸ dvd_mul_right (2 ^ a) (3 ^ b)) (hs ▸ dvd_mul_right (2 ^ c) (3 ^ d))
  have h3 := one_exponent_zero_of_dvd_succ (by decide : 1 < 3)
    (ht ▸ dvd_mul_left (3 ^ b) (2 ^ a)) (hs ▸ dvd_mul_left (3 ^ d) (2 ^ c))
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp at ht hs
  · omega
  · have h := (consecutive_two_three_powers_iff c b).1 (Or.inr (ht ▸ hs))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at * <;> omega
  · have h := (consecutive_two_three_powers_iff a d).1 (Or.inl (ht ▸ hs))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at * <;> omega
  · have : 0 < 2 ^ a * 3 ^ b := by positivity
    omega

/-- Størmer's classification for the primes two and three, including the pair
`(1, 2)`. Both conditions use the actual rough part, so the statement applies
to all natural numbers without a separate positivity assumption. -/
theorem consecutive_twoThreeRough_eq_one_iff (t : ℕ) :
    (twoThreeRough t = 1 ∧ twoThreeRough (t + 1) = 1) ↔
      t ∈ ({1, 2, 3, 8} : Finset ℕ) := by
  simp only [twoThreeRough_eq_one_iff]
  constructor
  · rintro ⟨⟨a, b, ht⟩, ⟨c, d, hs⟩⟩
    exact consecutive_smooth_values ht hs
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> constructor <;>
      first | exact ⟨0, 0, rfl⟩ | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩
            | exact ⟨2, 0, rfl⟩ | exact ⟨3, 0, rfl⟩ | exact ⟨0, 2, rfl⟩

private theorem not_dvd_succ_of_dvd {p n : ℕ} (hp : 1 < p) (hd : p ∣ n) :
    ¬p ∣ n + 1 := fun h => hp.not_ge (Nat.le_of_dvd Nat.zero_lt_one ((Nat.dvd_add_right hd).mp h))

/-- In a successor of a smooth number, each prime dividing the original term
disappears. The other prime contributes at most four on the ternary branch
and at most three times the exponent on the binary branch. -/
theorem twoThreeSmooth_succ_pow_mul_pow_le (a b : ℕ) :
    twoThreeSmooth (2 ^ a * 3 ^ b + 1) ≤ max 4 (3 * a) := by
  rw [twoThreeSmooth_eq]
  obtain rfl | ha := eq_or_ne a 0
  · simp only [pow_zero, one_mul, mul_zero, Nat.max_zero]
    have h3 : ¬3 ∣ 3 ^ b + 1 := by
      obtain rfl | hb := eq_or_ne b 0
      · decide
      · exact not_dvd_succ_of_dvd (by decide) (dvd_pow_self _ hb)
    have hv : padicVal 2 (3 ^ b + 1) ≤ 2 := by
      by_contra! hv
      have hd : 8 ∣ 3 ^ b + 1 := (padicVal_dvd_iff (by decide : 2 ≤ 2) (by positivity)).2 hv
      rcases three_pow_mod_eight b with hm | hm <;> omega
    simpa [val_zero_of_not_dvd h3] using Nat.pow_le_pow_right (by decide : 0 < 2) hv
  · have h2 : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _
    rw [val_zero_of_not_dvd (not_dvd_succ_of_dvd (by decide : 1 < 2) h2), pow_zero, one_mul]
    obtain rfl | hb := eq_or_ne b 0
    · simpa using (three_primary_two_pow_succ_le ha.bot_lt).trans (le_max_right 4 _)
    · have h3 : 3 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_right (dvd_pow_self 3 hb) _
      rw [val_zero_of_not_dvd (not_dvd_succ_of_dvd (by decide : 1 < 3) h3), pow_zero]
      exact (by decide : 1 ≤ 4).trans (le_max_left ..)

/-- Logarithmic bound on the smooth part of the successor of any smooth input. -/
theorem twoThreeSmooth_succ_le_of_smooth {t : ℕ} (ht : twoThreeRough t = 1) :
    twoThreeSmooth (t + 1) ≤ max 4 (3 * Nat.log 2 t) := by
  obtain ⟨a, b, rfl⟩ := twoThreeRough_eq_one_iff.mp ht
  have hle : 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
  exact (twoThreeSmooth_succ_pow_mul_pow_le a b).trans
    (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_log_of_pow_le (by decide) hle)))

/-- A lower bound for the complementary part of the shifted term, in a form
with integral coefficients and no rounding. -/
theorem twoThreeRough_succ_lower_of_smooth {t : ℕ} (ht : twoThreeRough t = 1) :
    t + 1 ≤ max 4 (3 * Nat.log 2 t) * twoThreeRough (t + 1) := by
  calc
    _ = twoThreeSmooth (t + 1) * twoThreeRough (t + 1) := (smoothPart_mul_roughPart _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (twoThreeSmooth_succ_le_of_smooth ht)

/-- An unconditional quadratic-polynomial smooth-part estimate on smooth inputs. -/
theorem twoThreeSmooth_mul_succ_le_of_smooth {t : ℕ} (ht : twoThreeRough t = 1) :
    twoThreeSmooth (t * (t + 1)) ≤ t * max 4 (3 * Nat.log 2 t) := by
  have hs := isSSmooth_iff_roughPart_eq_one.mpr ht
  have hn := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hs).1
  rw [twoThreeSmooth, smoothPart_mul _ hn (by omega), isSSmooth_iff_smoothPart_eq.mp hs]
  exact Nat.mul_le_mul_left _ (twoThreeSmooth_succ_le_of_smooth ht)

/-- Rescaling consecutive integers by a divisor of a smooth input gives an
explicit bound for the quadratic polynomial `t * (t + c)`. -/
theorem twoThreeSmooth_mul_add_le_of_dvd {t c : ℕ} (ht : twoThreeRough t = 1) (hc : c ∣ t) :
    twoThreeSmooth (t * (t + c)) ≤ c * t * max 4 (3 * Nat.log 2 (t / c)) := by
  obtain ⟨s, rfl⟩ := hc
  have ht' := isSSmooth_iff_roughPart_eq_one.mpr ht
  have hn := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp ht').1
  obtain ⟨hc0, hs0⟩ := mul_ne_zero_iff.mp hn
  have hsc := Nat.mem_factoredNumbers_of_dvd ht' (dvd_mul_right c s)
  have hss := Nat.mem_factoredNumbers_of_dvd ht' (dvd_mul_left s c)
  have he : c * s * (c * s + c) = (c*c) * (s * (s+1)) := by ring
  rw [he, Nat.mul_div_cancel_left s hc0.bot_lt, twoThreeSmooth,
    smoothPart_mul _ (mul_ne_zero hc0 hc0) (mul_ne_zero hs0 (by omega)),
    smoothPart_mul _ hc0 hc0, isSSmooth_iff_smoothPart_eq.mp hsc]
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (c*c)
    (twoThreeSmooth_mul_succ_le_of_smooth (isSSmooth_iff_roughPart_eq_one.mp hss))

/-! ## From logarithmic gaps to integer gaps -/

private theorem le_mul_sub_of_log_gap {x y D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < D) (h : 1 / D ≤ Real.log y - Real.log x) :
    y ≤ (D + 1) * (y - x) := by
  rw [← Real.log_div hy.ne' hx.ne'] at h
  have h₁ := h.trans (Real.log_le_sub_one_of_pos (div_pos hy hx))
  have h₂ : 1 / D + 1 ≤ y / x := by linarith
  have h₃ := (le_div_iff₀ hx).mp h₂
  field_simp at h₃
  nlinarith only [h₃]

/-- Exponentiating a reciprocal logarithmic gap costs just one unit in the
denominator, for either ordering of the positive arguments. -/
theorem max_le_mul_abs_sub_of_log_gap {x y D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < D) (h : 1 / D ≤ |Real.log x - Real.log y|) :
    max x y ≤ (D + 1) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy)), neg_sub] at h
    rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact le_mul_sub_of_log_gap hx hy hD h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx))] at h
    rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact le_mul_sub_of_log_gap hy hx hD h

/-- Integral form of the transfer. The signed subtraction takes place in ℤ
so both orderings of the powers give the same natural distance. -/
theorem power_gap_nat_of_log_bound {a b D : ℕ} (hD : 0 < D)
    (h : 1 / (D : ℝ) ≤ |(a : ℝ) * Real.log 2 - b * Real.log 3|) :
    max (2 ^ a) (3 ^ b) ≤ (D + 1) * ((2 : ℤ) ^ a - 3 ^ b).natAbs := by
  have hr := max_le_mul_abs_sub_of_log_gap (x := (2 : ℝ) ^ a) (y := (3 : ℝ) ^ b)
    (by positivity) (by positivity) (D := D) (by exact_mod_cast hD)
    (by simpa only [Real.log_pow] using h)
  apply (Nat.cast_le (α := ℝ)).mp
  simpa only [Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] using hr

/-- Both polynomial estimates from T5, with integer denominators. Taking the
smaller denominator retains the stronger estimate at each exponent. -/
theorem two_three_power_gap_nat (a b : ℕ) (hb : 0 < b) :
    max (2 ^ a) (3 ^ b) ≤
      (min (10 ^ 1300 * b ^ 600) (10 ^ 28200 * b ^ 22) + 1) *
        ((2 : ℤ) ^ a - 3 ^ b).natAbs := by
  apply power_gap_nat_of_log_bound (lt_min (by positivity) (by positivity))
  rcases le_total (10 ^ 1300 * b ^ 600) (10 ^ 28200 * b ^ 22) with h | h
  · rw [min_eq_left h]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      EffectiveIrrationality.two_log_power_bound a b hb
  · rw [min_eq_right h]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      EffectiveIrrationality.two_log_power_bound_twenty_two a b hb

/-- Pillai-type separation in the real normalization, uniform in the larger
of the two powers. The hypothesis on the denominator already implies distinctness. -/
theorem two_three_power_gap (a b : ℕ) (hb : 0 < b) :
    max ((2 : ℝ) ^ a) (3 ^ b) /
      (min (10 ^ 1300 * (b : ℝ) ^ 600) (10 ^ 28200 * (b : ℝ) ^ 22) + 1) ≤
      |(2 : ℝ) ^ a - 3 ^ b| := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  apply max_le_mul_abs_sub_of_log_gap (by positivity) (by positivity) (by positivity)
  simp only [Real.log_pow]
  rcases le_total (10 ^ 1300 * (b : ℝ) ^ 600) (10 ^ 28200 * (b : ℝ) ^ 22) with h | h
  · rw [min_eq_left h]
    exact EffectiveIrrationality.two_log_power_bound a b hb
  · rw [min_eq_right h]
    exact EffectiveIrrationality.two_log_power_bound_twenty_two a b hb

/-- With the refined Laurent estimate the cleared integer denominator is
just `4 * b^48 + 1`. -/
theorem two_three_power_gap_nat_refined (a b : ℕ) (hb : 0 < b) :
    max (2 ^ a) (3 ^ b) ≤ (4 * b ^ 48 + 1) * ((2 : ℤ) ^ a - 3 ^ b).natAbs := by
  apply power_gap_nat_of_log_bound (by positivity)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using two_log_power_bound_refined a b hb

/-- Real Pillai separation with the explicit prefactor `1/5` and exponent 48. -/
theorem two_three_power_gap_refined (a b : ℕ) (hb : 0 < b) :
    max ((2 : ℝ) ^ a) (3 ^ b) / (5 * (b : ℝ) ^ 48) ≤ |(2 : ℝ) ^ a - 3 ^ b| := by
  have h := two_log_power_bound_refined a b hb
  have h' := max_le_mul_abs_sub_of_log_gap (x := (2 : ℝ) ^ a) (y := (3 : ℝ) ^ b)
    (by positivity) (by positivity) (D := 4 * (b : ℝ) ^ 48) (by positivity)
    (by simpa only [Real.log_pow] using h)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  apply h'.trans (mul_le_mul_of_nonneg_right _ (abs_nonneg _))
  linarith [one_le_pow₀ (by exact_mod_cast hb : (1 : ℝ) ≤ b) (n := 48)]

/-! ## Rough parts of sums and differences of pure powers -/

/-- For positive exponents the entire sum is prime to six. -/
theorem twoThreeRough_pow_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoThreeRough (2 ^ a + 3 ^ b) = 2 ^ a + 3 ^ b := by
  apply (twoThreeRough_eq_self_iff (by positivity)).mpr
  constructor
  · intro h
    have hd := (Nat.dvd_add_iff_right (dvd_pow_self 2 ha.ne')).mpr h
    exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
  · intro h
    have hd := (Nat.dvd_add_iff_left (dvd_pow_self 3 hb.ne')).mpr h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- The absolute difference of positive powers of distinct bases two and
three is also entirely rough. -/
theorem twoThreeRough_pow_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoThreeRough (((2 : ℤ) ^ a - 3 ^ b).natAbs) = ((2 : ℤ) ^ a - 3 ^ b).natAbs := by
  have h₂ : ¬ (2 : ℤ) ∣ (3 : ℤ) ^ b := by
    exact_mod_cast (fun h => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h) :
      ¬ 2 ∣ (3 : ℕ) ^ b)
  have h₃ : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ a := by
    exact_mod_cast (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h) :
      ¬ 3 ∣ (2 : ℕ) ^ a)
  have hu : ¬ (2 : ℤ) ∣ (2 : ℤ) ^ a - 3 ^ b :=
    fun h => h₂ ((dvd_sub_right (dvd_pow_self (2 : ℤ) ha.ne')).mp h)
  have hv : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ a - 3 ^ b :=
    fun h => h₃ ((dvd_sub_left (dvd_pow_self (3 : ℤ) hb.ne')).mp h)
  apply (twoThreeRough_eq_self_iff (fun h => hu (by simp [Int.natAbs_eq_zero.mp h]))).mpr
  exact ⟨fun h => hu (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h)),
    fun h => hv (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h))⟩

/-- Effective lower bound on the part of the power difference supported
outside two and three, with integral arithmetic throughout. -/
theorem rough_power_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    max (2 ^ a) (3 ^ b) ≤
      (min (10 ^ 1300 * b ^ 600) (10 ^ 28200 * b ^ 22) + 1) *
        twoThreeRough (((2 : ℤ) ^ a - 3 ^ b).natAbs) := by
  rw [twoThreeRough_pow_sub ha hb]
  exact two_three_power_gap_nat a b hb

theorem rough_power_gap_refined {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    max (2 ^ a) (3 ^ b) ≤
      (4 * b ^ 48 + 1) * twoThreeRough (((2 : ℤ) ^ a - 3 ^ b).natAbs) := by
  rw [twoThreeRough_pow_sub ha hb]
  exact two_three_power_gap_nat_refined a b hb

/-! ## Smooth pairs at an arbitrary positive shift -/

private theorem log_gap_of_lt_three_exponent {a b u v H : ℕ} (hb : b < v) (hv : v ≤ H) :
    1 / (4 * (H : ℝ) ^ 48) ≤
      |((a : ℝ) * Real.log 2 + b * Real.log 3) - (u * Real.log 2 + v * Real.log 3)| := by
  have hk : 0 < v - b := Nat.sub_pos_of_lt hb
  have hfloor : 1 / (4 * (H : ℝ) ^ 48) ≤ 1 / (4 * ((v-b : ℕ) : ℝ) ^ 48) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    exact_mod_cast ((Nat.sub_le v b).trans hv)
  apply hfloor.trans
  have hform : ((a : ℝ) * Real.log 2 + b * Real.log 3) - (u * Real.log 2 + v * Real.log 3) =
      ((a : ℝ) - u) * Real.log 2 - ((v-b : ℕ) : ℝ) * Real.log 3 := by
    rw [Nat.cast_sub hb.le]
    ring
  rw [hform]
  simpa only [Int.cast_sub, Int.cast_natCast] using
    two_log_power_bound_refined_int ((a : ℤ) - u) ((v - b : ℕ) : ℤ) (by exact_mod_cast hk)

private theorem log_gap_of_smooth_exponents {a b u v H : ℕ} (hH : 1 ≤ H)
    (hb : b ≤ H) (hv : v ≤ H) (hne : a ≠ u ∨ b ≠ v) :
    1 / (4 * (H : ℝ) ^ 48) ≤
      |((a : ℝ) * Real.log 2 + b * Real.log 3) - (u * Real.log 2 + v * Real.log 3)| := by
  rcases lt_trichotomy b v with h | rfl | h
  · exact log_gap_of_lt_three_exponent h hv
  · have hau : a ≠ u := hne.resolve_right (not_not_intro rfl)
    have hsep : (1 : ℝ) ≤ |(a : ℝ) - u| := by
      rcases lt_or_gt_of_ne hau with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le)), neg_sub]
        have hh : (a : ℝ) + 1 ≤ u := by exact_mod_cast h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have hh : (u : ℝ) + 1 ≤ a := by exact_mod_cast h
        linarith
    have hlog : (1/4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc
      1 / (4 * (H : ℝ)^48) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by exact_mod_cast hH))
      _ ≤ |(a : ℝ) - u| * Real.log 2 :=
        hlog.trans (le_mul_of_one_le_left (by positivity) hsep)
      _ = |((a : ℝ) - u) * Real.log 2| := by
        rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      _ = _ := congrArg abs (by ring)
  · rw [abs_sub_comm]
    exact log_gap_of_lt_three_exponent h hb

/-- An effective height test for two smooth endpoints at distance `c`. The
height uses only the upper endpoint. Both exponents of three are at most its
base-three logarithm, so their difference lies in the range of the T6 floor. -/
theorem smooth_shift_height_bound {t c : ℕ} (hc : 0 < c) (ht : twoThreeRough t = 1)
    (hy : twoThreeRough (t+c) = 1) :
    t+c ≤ c * (4 * (max 1 (Nat.log 3 (t+c)))^48 + 1) := by
  let H := max 1 (Nat.log 3 (t+c))
  obtain ⟨a, b, hab⟩ := twoThreeRough_eq_one_iff.mp ht
  obtain ⟨u, v, huv⟩ := twoThreeRough_eq_one_iff.mp hy
  have hcap (i j x : ℕ) (hx : x = 2^i * 3^j) (hle : x ≤ t+c) : j ≤ H :=
    (Nat.le_log_of_pow_le (by decide : 1 < 3)
      (calc 3^j ≤ 2^i * 3^j := Nat.le_mul_of_pos_left _ (by positivity)
            _ = x := hx.symm
            _ ≤ t+c := hle)).trans (le_max_right _ _)
  have hlog (i j x : ℕ) (hx : x = 2^i * 3^j) :
      Real.log (x : ℝ) = i * Real.log 2 + j * Real.log 3 := by
    rw [hx, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rfl
  have hne : a ≠ u ∨ b ≠ v := by
    by_contra! h
    rw [← h.1, ← h.2, ← hab] at huv
    omega
  have gap := log_gap_of_smooth_exponents (le_max_left 1 _) (hcap a b t hab (by omega))
    (hcap u v (t+c) huv le_rfl) hne
  rw [← hlog a b t hab, ← hlog u v (t+c) huv, Nat.cast_add] at gap
  have htpos : 0 < t := by rw [hab]; positivity
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hD : (0 : ℝ) < 4 * (H : ℝ)^48 := by positivity
  have hg := max_le_mul_abs_sub_of_log_gap (by exact_mod_cast htpos : (0 : ℝ) < t)
    (by positivity : (0 : ℝ) < t + (c : ℝ)) hD gap
  rw [max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) c]),
    show (t : ℝ) - (t+c) = -(c : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg c),
    mul_comm (4 * (H:ℝ)^48 + 1)] at hg
  exact_mod_cast hg

/-- Every nontrivial positive rough part at two and three is at least five. -/
theorem five_le_twoThreeRough {n : ℕ} (hn : n ≠ 0) (h : twoThreeRough n ≠ 1) :
    5 ≤ twoThreeRough n := by
  have hpos : 0 < twoThreeRough n := roughPart_pos _ hn
  have h₂ : ¬ 2 ∣ twoThreeRough n := Nat.prime_two.coprime_iff_not_dvd.mp
    (coprime_roughPart_of_mem Nat.prime_two (by simp) hn)
  have h₃ : ¬ 3 ∣ twoThreeRough n := Nat.prime_three.coprime_iff_not_dvd.mp
    (coprime_roughPart_of_mem Nat.prime_three (by simp) hn)
  omega

/-- Above the effective smooth-pair threshold the shifted endpoint acquires
a prime divisor outside two and three. -/
theorem five_le_roughPart_shift_of_height {t c : ℕ} (hc : 0 < c) (ht : twoThreeRough t = 1)
    (h : c * (4 * (max 1 (Nat.log 3 (t+c)))^48 + 1) < t+c) :
    5 ≤ twoThreeRough (t+c) :=
  five_le_twoThreeRough (by omega) (fun hy => h.not_ge (smooth_shift_height_bound hc ht hy))

/-- The corresponding effective upper bound for the smooth part of the product. -/
theorem five_mul_smoothPart_shift_le {t c : ℕ} (hc : 0 < c) (ht : twoThreeRough t = 1)
    (h : c * (4 * (max 1 (Nat.log 3 (t+c)))^48 + 1) < t+c) :
    5 * twoThreeSmooth (t * (t+c)) ≤ t * (t+c) := by
  have hh := five_le_roughPart_shift_of_height hc ht h
  have hprod : twoThreeRough (t * (t+c)) = twoThreeRough (t+c) := by
    change roughPart {2, 3} t = 1 at ht
    rw [twoThreeRough, roughPart_mul, ht, one_mul]
  calc
    5 * twoThreeSmooth (t * (t+c)) ≤ twoThreeRough (t+c) * twoThreeSmooth (t * (t+c)) :=
      Nat.mul_le_mul_right _ hh
    _ = _ := by rw [← hprod, mul_comm]; exact smoothPart_mul_roughPart _ _

private theorem log_pow_le_factorial_mul {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (max 1 (Nat.log 3 n)) ^ j ≤ j.factorial * n := by
  rcases le_total (Nat.log 3 n) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact Nat.mul_pos (Nat.factorial_pos _) hn
  rw [max_eq_right h]
  let u := Nat.log 3 n
  have hexp : Real.exp (u : ℝ) ≤ (3 : ℝ) ^ u := by
    rw [← mul_one (u : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
  have hterm := (Real.pow_div_factorial_le_exp (u : ℝ) (Nat.cast_nonneg u) j).trans hexp
  have hpow : u ^ j ≤ 3 ^ u * j.factorial := by
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp hterm
  rw [Nat.mul_comm]
  exact hpow.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 hn.ne'))

/-- Closed finite search limit for the two smooth endpoints at any positive
shift. The logarithmic test in `smooth_shift_height_bound` is usually sharper. -/
theorem smooth_shift_height_le_factorial {t c : ℕ} (hc : 0 < c)
    (ht : twoThreeRough t = 1) (hy : twoThreeRough (t + c) = 1) :
    t + c ≤ 25 * (96 : ℕ).factorial * c ^ 2 := by
  let n := t + c
  let u := max 1 (Nat.log 3 n)
  have hn : 0 < n := by dsimp [n]; omega
  have hu : 1 ≤ u ^ 48 := Nat.one_le_pow _ _ (by dsimp [u]; omega)
  have hb : n ≤ c * (4 * u ^ 48 + 1) := smooth_shift_height_bound hc ht hy
  have hb' : n ≤ c * (5 * u ^ 48) := hb.trans (Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right (a := n) (c := n) _ hn
  calc
    n * n ≤ (c * (5 * u ^ 48)) ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hb' hb'
    _ = 25 * c ^ 2 * u ^ 96 := by ring
    _ ≤ 25 * c ^ 2 * ((96 : ℕ).factorial * n) :=
      Nat.mul_le_mul_left _ (log_pow_le_factorial_mul hn 96)
    _ = _ := by ac_rfl

/-- Beyond the fixed-shift search limit a smooth first endpoint forces a
prime factor at least five in the second. -/
theorem five_le_roughPart_shift_of_factorial {t c : ℕ} (hc : 0 < c)
    (ht : twoThreeRough t = 1) (h : 25 * (96 : ℕ).factorial * c ^ 2 < t + c) :
    5 ≤ twoThreeRough (t + c) :=
  five_le_twoThreeRough (by omega) fun hy => h.not_ge (smooth_shift_height_le_factorial hc ht hy)

/-! ## The case of a zero exponent in a power difference -/

/-- When the power of three is one, the smooth part of the difference is at
most `3a`. Embedding `2^a - 1` in `4^a - 1` permits the same LTE argument
for both parities of `a`. -/
theorem two_pow_sub_one_le_mul_rough {a : ℕ} (ha : 0 < a) :
    2^a - 1 ≤ (3*a) * twoThreeRough (2^a - 1) := by
  have hp : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) ha.ne'
  have hd : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have h₂ : padicVal 2 (2^a - 1) = 0 := val_zero_of_not_dvd (by omega)
  have hdiv : (2:ℕ)^a - 1 ∣ 4^a - 1 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_left ..)
  have hv := (padicVal_dvd_iff (by decide : 2 ≤ 3)
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < 4) ha.ne'))).mp
    ((pow_padicVal_dvd (by decide : 2 ≤ 3) _).trans hdiv)
  have hl := lte_odd_prime_sub (a := 4) (b := 1) isPrime_three (by decide)
    (by decide) ha (by decide) (by decide)
  simp only [one_pow, show 4-1 = 3 by decide, padicVal_self (by decide : 2 ≤ 3)] at hl
  rw [hl] at hv
  have hval : 3^padicVal 3 (2^a-1) ≤ 3*a := by
    apply (Nat.pow_le_pow_right (by decide) hv).trans
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd ha (pow_padicVal_dvd (by decide : 2 ≤ 3) _))
  calc
    _ = twoThreeSmooth (2^a-1) * twoThreeRough (2^a-1) := (smoothPart_mul_roughPart _ _).symm
    _ ≤ _ := by rw [twoThreeSmooth_eq, h₂, pow_zero, one_mul]; exact Nat.mul_le_mul_right _ hval

/-- The dyadic LTE formula at bases three and one for positive even exponents. -/
theorem padicVal_two_three_pow_sub_one_of_even {b : ℕ} (hb : 0 < b) (he : 2 ∣ b) :
    padicVal 2 (3 ^ b - 1) = 2 + padicVal 2 b := by
  have h := lte_two_sub_of_even (a := 3) (b := 1) (by decide) hb he (by decide) (by decide)
  simp only [one_pow, show 3-1 = 2 by decide, show 3+1 = 4 by decide,
    padicVal_self (by decide : 2 ≤ 2),
    show padicVal 2 4 = 2 from padicVal_self_pow (by decide) 2] at h
  omega

/-- When the power of two is one, the smooth part of the difference is at
most `4b`. For odd `b` its dyadic part equals two. -/
theorem three_pow_sub_one_le_mul_rough {b : ℕ} (hb : 0 < b) :
    3^b - 1 ≤ (4*b) * twoThreeRough (3^b - 1) := by
  have hp : 1 < (3:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  have hd : 3 ∣ 3^b := dvd_pow_self 3 hb.ne'
  have h₃ : padicVal 3 (3^b - 1) = 0 := val_zero_of_not_dvd (by omega)
  have hval : 2^padicVal 2 (3^b-1) ≤ 4*b := by
    by_cases he : 2 ∣ b
    · rw [padicVal_two_three_pow_sub_one_of_even hb he, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hb (pow_padicVal_dvd (by decide : 2 ≤ 2) _))
    · have hm : 3^b % 4 = 3 := by
        rw [show b = 2*(b/2)+1 by omega, pow_succ, pow_mul, Nat.mul_mod,
          Nat.pow_mod (3^2) (b/2)]
        simp
      have h := (padicVal_eq_iff (by decide : 2 ≤ 2) (by omega : 0 < 3^b-1) (k := 1)).2
        (by norm_num; omega)
      rw [h, pow_one]
      omega
  calc
    _ = twoThreeSmooth (3^b-1) * twoThreeRough (3^b-1) := (smoothPart_mul_roughPart _ _).symm
    _ ≤ _ := by rw [twoThreeSmooth_eq, h₃, pow_zero, mul_one]; exact Nat.mul_le_mul_right _ hval

/-! ## Shifted dyadic valuations -/

/-- For an unequal pair of valuations the smaller one gives the exact
divisibility cutoff for the shifted numerator of two successive circuits. -/
theorem dyadic_shift_dvd_iff {k d l m : ℕ} (hd : 1 < 3 ^ k * d)
    (hne : padicVal 2 (3 ^ k * d - 1) ≠ l) :
    2 ^ m ∣ 3 ^ k * d + (2 ^ l - 1) ↔ m ≤ min (padicVal 2 (3 ^ k * d - 1)) l := by
  have htwo : 0 < (2 : ℕ) ^ l := by positivity
  have heq : 3 ^ k * d + (2 ^ l - 1) = (3 ^ k * d - 1) + 2 ^ l := by omega
  rw [heq, padicVal_dvd_iff (by decide) (by omega),
    padicVal_add_eq_min (by decide) (by omega) htwo
      (by rwa [padicVal_self_pow (by decide : 2 ≤ 2)]),
    padicVal_self_pow (by decide : 2 ≤ 2)]

/-- LTE gives the cutoff in terms of the exponent alone for unit cofactor
and positive even exponent, except when the two summands have equal valuation. -/
theorem dyadic_shift_one_dvd_iff {k l m : ℕ} (hk : 0 < k) (he : 2 ∣ k)
    (hne : 2 + padicVal 2 k ≠ l) :
    2 ^ m ∣ 3 ^ k + (2 ^ l - 1) ↔ m ≤ min (2 + padicVal 2 k) l := by
  have hv' := padicVal_two_three_pow_sub_one_of_even hk he
  simpa only [mul_one, hv'] using dyadic_shift_dvd_iff (k := k) (d := 1) (l := l) (m := m)
    (by simpa only [mul_one] using one_lt_pow₀ (by decide : 1 < 3) hk.ne')
    (by simpa only [mul_one, hv'] using hne)

/-- If three does not divide the shift, controlling the dyadic valuation
alone gives a lower bound on the full rough cofactor of a shifted multiple of three. -/
theorem shifted_le_pow_mul_rough {k d c m : ℕ} (hk : 0 < k) (hc : ¬ 3 ∣ c)
    (hm : padicVal 2 (3 ^ k * d + c) ≤ m) :
    3 ^ k * d + c ≤ 2 ^ m * twoThreeRough (3 ^ k * d + c) := by
  let n := 3 ^ k * d + c
  have h₃ : ¬ 3 ∣ n := fun h => hc ((Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (dvd_pow_self 3 hk.ne') d)).mpr h)
  have hv : padicVal 3 n = 0 := by rw [padicVal]; simp [h₃]
  calc
    n = twoThreeSmooth n * twoThreeRough n := (smoothPart_mul_roughPart _ n).symm
    _ ≤ _ := by rw [twoThreeSmooth_eq, hv, pow_zero, mul_one]; gcongr

/-- The shifted numerator can have large dyadic valuation at two different
exponents only if the exponent difference has large dyadic valuation. This
bound is uniform in the shift and the odd cofactor, including the case of
equal summand valuations in `dyadic_shift_dvd_iff`. -/
theorem dyadic_shift_spacing {k h d c m : ℕ} (hd : ¬ 2 ∣ d) (hh : 0 < h) (he : 2 ∣ h)
    (h₁ : 2 ^ m ∣ 3 ^ k * d + c) (h₂ : 2 ^ m ∣ 3 ^ (k + h) * d + c) :
    m ≤ 2 + padicVal 2 h := by
  have heq : 3 ^ (k + h) * d + c = 3 ^ k * d + c + (3 ^ k * d) * (3 ^ h - 1) := by
    rw [pow_add, Nat.mul_sub, mul_one]
    have hp : 1 ≤ (3 : ℕ) ^ h := Nat.one_le_pow _ _ (by decide)
    have hle := Nat.mul_le_mul_left (3 ^ k * d) hp
    simp only [mul_one] at hle
    calc
      _ = (3 ^ k * d) * 3 ^ h + c := by ring
      _ = _ := by omega
  rw [heq, ← Nat.dvd_add_iff_right h₁] at h₂
  have hcop : Nat.Coprime (2 ^ m) (3 ^ k * d) :=
    ((Nat.Coprime.pow_right k (by decide : Nat.Coprime 2 3)).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr hd)).pow_left m
  have hv := (padicVal_dvd_iff (by decide : 2 ≤ 2)
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < 3) hh.ne'))).mp
      (hcop.dvd_of_dvd_mul_left h₂)
  simpa only [padicVal_two_three_pow_sub_one_of_even hh he] using hv

/-- Direct rough-part lower bound in the unequal-valuation case. The
ternary hypothesis holds in particular for odd `l`. -/
theorem dyadic_shift_le_mul_rough {k d l : ℕ} (hk : 0 < k) (hd : 1 < 3 ^ k * d)
    (h₃ : ¬ 3 ∣ 2 ^ l - 1) (hne : padicVal 2 (3 ^ k * d - 1) ≠ l) :
    3 ^ k * d + (2 ^ l - 1) ≤
      2 ^ min (padicVal 2 (3 ^ k * d - 1)) l * twoThreeRough (3 ^ k * d + (2 ^ l - 1)) := by
  apply shifted_le_pow_mul_rough hk h₃
  exact (dyadic_shift_dvd_iff hd hne).mp (pow_padicVal_dvd (by decide) _)

/-- A single shifted numerator can be an arbitrarily large pure power of two,
even with fixed `k = l = 1` and an odd cofactor. -/
theorem exists_odd_three_mul_add_one_eq_four_pow (q : ℕ) :
    ∃ d : ℕ, Odd d ∧ 3 * d + 1 = 4 ^ (q + 1) := by
  induction q with
  | zero => exact ⟨1, by decide, rfl⟩
  | succ q ih =>
    obtain ⟨d, _, hd⟩ := ih
    exact ⟨4 * d + 1, ⟨2 * d, by omega⟩, by rw [pow_succ _ (q + 1), ← hd]; ring⟩

/-! ## Quadratic smooth-part estimates and open circuit chains -/

/-- A real upper bound on the full smooth part of the quadratic polynomial
`t * (t + c)`, for a fixed shift and all positive arguments. -/
def QuadraticSmoothPartBound (c : ℕ) (C θ : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → (twoThreeSmooth (t * (t + c)) : ℝ) ≤ C * ((t + c : ℕ) : ℝ) ^ θ

/-- A supplied quadratic estimate transfers to the complementary rough factor
without loss in the constant. -/
theorem QuadraticSmoothPartBound.roughPart_lower {c : ℕ} {C θ : ℝ}
    (bound : QuadraticSmoothPartBound c C θ) (t : ℕ) (ht : 0 < t) :
    ((t * (t + c) : ℕ) : ℝ) ≤
      C * ((t + c : ℕ) : ℝ) ^ θ * (twoThreeRough (t * (t + c)) : ℝ) := by
  have h := mul_le_mul_of_nonneg_right (bound t ht)
    (Nat.cast_nonneg (α := ℝ) (twoThreeRough (t * (t + c))))
  rwa [← Nat.cast_mul, smoothPart_mul_roughPart] at h

/-- When the first endpoint is smooth, all the rough contribution is carried
by the shifted endpoint. -/
theorem QuadraticSmoothPartBound.shifted_lower {c t : ℕ} {C θ : ℝ}
    (bound : QuadraticSmoothPartBound c C θ) (ht : 0 < t) (hs : twoThreeRough t = 1) :
    ((t * (t + c) : ℕ) : ℝ) ≤ C * ((t + c : ℕ) : ℝ) ^ θ * (twoThreeRough (t + c) : ℝ) := by
  simpa only [twoThreeRough, roughPart_mul, hs, one_mul] using bound.roughPart_lower t ht

/-- The exponent-two baseline is available for every shift. -/
theorem quadraticSmoothPartBound_two (c : ℕ) : QuadraticSmoothPartBound c 1 2 := by
  intro t ht
  rw [Real.rpow_two, one_mul]
  exact_mod_cast (Nat.le_of_dvd (by positivity : 0 < t * (t + c)) (smoothPart_dvd _ _)).trans
    (show t * (t + c) ≤ (t + c) ^ 2 by rw [pow_two]; gcongr; omega)

/-- A bound on log height after any two successive maximal circuits.
The additive constant permits effective estimates with a finite initial range. -/
def TwoCircuitEffectiveBound (α C : ℝ) : Prop :=
  ∀ {x y z : ℕ} {a b : Circuit}, a.Fits x y → b.Fits y z →
    Real.log ((z : ℝ) + 1) ≤ α * Real.log ((x : ℝ) + 1) + C

open Collatz.Wave3.TwoSidedCycles

/-- Hercher's one-step estimate gives an unconditional baseline for the
two-circuit interface. -/
theorem twoCircuitEffectiveBound_hercher : TwoCircuitEffectiveBound (delta ^ 2) 0 := by
  intro x y z a b ha hb
  have step {i j : ℕ} {f : Circuit} (h : f.Fits i j) :
      Real.log ((j : ℝ) + 1) ≤ delta * Real.log ((i : ℝ) + 1) :=
    (Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
      (hercher_doubled_log h)
  have hδ : 0 ≤ delta := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  simpa only [pow_two, mul_assoc, add_zero] using
    (step hb).trans (mul_le_mul_of_nonneg_left (step ha) hδ)

/-- A quadratic smooth-part bound forces a corresponding logarithmic gain in the
rough part. Keeping the shift at most the input costs `(θ - 1) * log 2`. -/
theorem QuadraticSmoothPartBound.log_roughPart_lower {c : ℕ} {C θ : ℝ}
    (bound : QuadraticSmoothPartBound c C θ) (hC : 0 < C) (hθ : 1 ≤ θ)
    {t : ℕ} (ht : 0 < t) (hc : c ≤ t) :
    (2 - θ) * Real.log t - (Real.log C + (θ - 1) * Real.log 2) ≤
      Real.log (twoThreeRough (t * (t + c))) := by
  let s := t + c
  have hs : 0 < s := by dsimp [s]; omega
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hm : (0 : ℝ) < twoThreeSmooth (t*s) := by exact_mod_cast smoothPart_pos _ _
  have hr : (0 : ℝ) < twoThreeRough (t*s) := by
    exact_mod_cast roughPart_pos _ (Nat.mul_pos ht hs).ne'
  have hlog := Real.log_le_log hm (bound t ht)
  change Real.log (twoThreeSmooth (t*s)) ≤ Real.log (C * (s : ℝ)^θ) at hlog
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hs' _).ne', Real.log_rpow hs'] at hlog
  have heq : Real.log (twoThreeSmooth (t*s)) + Real.log (twoThreeRough (t*s)) =
      Real.log t + Real.log s := by
    rw [← Real.log_mul hm.ne' hr.ne', ← Nat.cast_mul, smoothPart_mul_roughPart,
      Nat.cast_mul, Real.log_mul ht'.ne' hs'.ne']
  have hsle : (s : ℝ) ≤ 2 * t := by exact_mod_cast (show s ≤ 2 * t by dsimp [s]; omega)
  have hshift := Real.log_le_log hs' hsle
  rw [Real.log_mul (by norm_num) ht'.ne'] at hshift
  change _ ≤ Real.log (twoThreeRough (t*s))
  linarith only [hlog, heq, mul_le_mul_of_nonneg_left hshift (sub_nonneg.mpr hθ)]

open Collatz.Wave4.CycleArcStability in
/-- A BFT-type smooth-part estimate at the *actual* fall gives a height bound
for a pair of adjacent circuits. The cofactor product absorbs the rough part of
the coupled polynomial. -/
theorem twoCircuit_height_of_quadraticSmoothPartBound {C θ : ℝ} (hC : 0 < C)
    (hθ₁ : 1 ≤ θ) (hθ₂ : θ ≤ 2) {x y z : ℕ} {a b : Circuit}
    (ha : a.Fits x y) (hb : b.Fits y z)
    (bound : QuadraticSmoothPartBound (2 ^ a.fall - 1) C θ) :
    Real.log ((z : ℝ) + 1) ≤ (delta^2 - (delta-1)*(2-θ)) * Real.log ((x : ℝ)+1) +
      (delta-1) * (Real.log C + (θ-1)*Real.log 2) := by
  have eqA := step_loss_identity ha
  have eqB := step_loss_identity hb
  have loA := (step_loss_bounds ha).1
  have loB := (step_loss_bounds hb).1
  obtain ⟨d, _, hfall, hx, hy, hyodd⟩ := ha
  obtain ⟨e, _, hfall', hy', _, _⟩ := hb
  have hd : d ≠ 0 := by rintro rfl; simp at hx
  have he : e ≠ 0 := by rintro rfl; simp at hy'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd.bot_lt
  have he' : (0 : ℝ) < e := by exact_mod_cast he.bot_lt
  rw [cofactor, hx, Nat.mul_div_cancel_left _ (by positivity)] at loA
  rw [cofactor, hy', Nat.mul_div_cancel_left _ (by positivity)] at loB
  let t := 3 ^ a.rise * d
  let c := 2 ^ a.fall - 1
  have ht : 0 < t := Nat.mul_pos (by positivity) hd.bot_lt
  have h2 : 0 < (2 : ℕ) ^ a.fall := by positivity
  have hc : c ≤ t := by
    have hle := Nat.le_mul_of_pos_right (2 ^ a.fall) (show 0 < y by omega)
    dsimp [c, t]
    omega
  have hxc : x + 1 ≤ t := hx.le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
  have hs : t+c = 2^(a.fall+b.rise)*e := calc
    _ = 2^a.fall * (y+1) := by dsimp [t,c]; rw [← hy, Nat.mul_add_one]; omega
    _ = _ := by rw [hy', pow_add, Nat.mul_assoc]
  have hp : t*(t+c) = (2^(a.fall+b.rise)*3^a.rise)*(d*e) := by rw [hs]; dsimp [t]; ring
  have hunit : roughPart {2,3} (2^(a.fall+b.rise)*3^a.rise) = 1 :=
    twoThreeRough_eq_one_iff.mpr ⟨_,_,rfl⟩
  have hr : twoThreeRough (t*(t+c)) ≤ d*e := by
    rw [hp, twoThreeRough, roughPart_mul, hunit, one_mul]
    exact Nat.le_of_dvd (Nat.mul_pos hd.bot_lt he.bot_lt) (roughPart_dvd _ _)
  have hpos := roughPart_pos ({2,3} : Finset ℕ) (mul_ne_zero ht.ne' (by omega : t+c ≠ 0))
  have hlog := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < twoThreeRough (t*(t+c)))
    (by exact_mod_cast hr : (twoThreeRough (t*(t+c)) : ℝ) ≤ (d:ℝ)*e)
  rw [Real.log_mul hd'.ne' he'.ne'] at hlog
  have hl := bound.log_roughPart_lower hC hθ₁ ht hc
  have hstart := Real.log_le_log (by positivity : 0 < (x:ℝ)+1)
    (by exact_mod_cast hxc : (x:ℝ)+1 ≤ t)
  have hde : (2-θ)*Real.log ((x:ℝ)+1) - (Real.log C + (θ-1)*Real.log 2) ≤
      Real.log d + Real.log e := by
    linarith only [hl, hlog, mul_le_mul_of_nonneg_left hstart (sub_nonneg.mpr hθ₂)]
  have hδ : 1 ≤ delta := by
    rw [delta, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have fallCost (l : ℕ) (h : 0 < l) : 0 ≤ ((l:ℝ)-1)*Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Real.log_nonneg (by norm_num))
  have hA : (delta-1)*Real.log d ≤ stepLoss a x y := by linarith only [loA, fallCost _ hfall]
  have hB : (delta-1)*Real.log e ≤ stepLoss b y z := by linarith only [loB, fallCost _ hfall']
  have costA : 0 ≤ stepLoss a x y := (mul_nonneg (sub_nonneg.mpr hδ)
    (Real.log_nonneg (by exact_mod_cast hd.bot_lt))).trans hA
  linarith only [hA, hB, mul_le_mul_of_nonneg_left hde (sub_nonneg.mpr hδ),
    mul_nonneg (sub_nonneg.mpr hδ) costA, congrArg (delta * ·) eqA, eqB]

/-- A uniform estimate over fall lengths supplies an iterable two-circuit
bound. The preceding theorem can also be used for just one specified fall. -/
theorem twoCircuitEffectiveBound_of_quadraticSmoothPartBound {C θ : ℝ}
    (hC : 0 < C) (hθ₁ : 1 ≤ θ) (hθ₂ : θ ≤ 2)
    (bound : ∀ l : ℕ, 0 < l → QuadraticSmoothPartBound (2^l-1) C θ) :
    TwoCircuitEffectiveBound (delta^2 - (delta-1)*(2-θ))
      ((delta-1) * (Real.log C + (θ-1)*Real.log 2)) := by
  intro x y z a b ha hb
  exact twoCircuit_height_of_quadraticSmoothPartBound hC hθ₁ hθ₂ ha hb
    (bound _ (by obtain ⟨_, _, hl, _⟩ := ha; exact hl))

/-- Iterate any effective two-circuit estimate, keeping the exact geometric
sum of the additive errors, including the case `α = 1`. -/
theorem TwoCircuitEffectiveBound.chain {α C : ℝ} (bound : TwoCircuitEffectiveBound α C)
    (hα : 0 ≤ α) {x z m : ℕ} {cs : List Circuit}
    (path : CircuitPath x cs z) (hlen : cs.length = 2 * m) :
    Real.log ((z : ℝ) + 1) ≤ α ^ m * Real.log ((x : ℝ) + 1) +
      C * ∑ i ∈ Finset.range m, α ^ i := by
  induction m generalizing x cs with
  | zero =>
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs
    cases path
    simp
  | succ m ih =>
    cases path with
    | nil => simp at hlen
    | cons ha tail =>
      cases tail with
      | nil => simp at hlen; omega
      | cons hb rest =>
        simp only [List.length_cons] at hlen
        have hi := ih rest (by omega)
        have hs := mul_le_mul_of_nonneg_left (bound ha hb) (pow_nonneg hα m)
        rw [Finset.sum_range_succ, pow_succ]
        linarith only [hi, hs]

end Collatz.Theory.SmoothPartsAndSUnits

/-! ## Axiom audit -/

#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_zero
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_one
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_zero
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_one
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_pos
#print axioms Collatz.Theory.SmoothPartsAndSUnits.factorization_smoothPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_dvd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_dvd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_mul_roughPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_pos
#print axioms Collatz.Theory.SmoothPartsAndSUnits.factorization_roughPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.primeFactors_smoothPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.primeFactors_roughPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.coprime_roughPart_of_mem
#print axioms Collatz.Theory.SmoothPartsAndSUnits.coprime_smoothPart_roughPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_mul
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_mul
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_dvd_of_subset
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_dvd_of_subset
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_mono
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_antitone
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_gcd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smoothPart_lcm
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_gcd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.roughPart_lcm
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSSmooth_smoothPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSRough_roughPart
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSSmooth_iff_smoothPart_eq
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSSmooth_iff_roughPart_eq_one
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSRough_iff_forall_not_dvd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSRough_iff_smoothPart_eq_one
#print axioms Collatz.Theory.SmoothPartsAndSUnits.isSRough_iff_roughPart_eq
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dvd_smoothPart_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dvd_roughPart_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smooth_dvd_smoothPart_mul_add
#print axioms Collatz.Theory.SmoothPartsAndSUnits.padicVal_eq_factorization
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeSmooth_eq
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeRough_eq_one_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeRough_eq_self_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.lcmUpto_le_seven_halves_pow
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_forty_six
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_of_two_le
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_optimal
#print axioms Collatz.Theory.SmoothPartsAndSUnits.optimal_linearFormBound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.linearFormBound_exponent48_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_refined
#print axioms Collatz.Theory.SmoothPartsAndSUnits.refined_linearFormBound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_log_power_bound_refined_int
#print axioms Collatz.Theory.SmoothPartsAndSUnits.combined_linearFormBound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.consecutive_two_three_powers_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.abs_two_pow_sub_three_pow_eq_one_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.consecutive_twoThreeRough_eq_one_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeSmooth_succ_pow_mul_pow_le
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeSmooth_succ_le_of_smooth
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeRough_succ_lower_of_smooth
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeSmooth_mul_succ_le_of_smooth
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeSmooth_mul_add_le_of_dvd
#print axioms Collatz.Theory.SmoothPartsAndSUnits.max_le_mul_abs_sub_of_log_gap
#print axioms Collatz.Theory.SmoothPartsAndSUnits.power_gap_nat_of_log_bound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_three_power_gap_nat
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_three_power_gap
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_three_power_gap_nat_refined
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_three_power_gap_refined
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeRough_pow_add
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoThreeRough_pow_sub
#print axioms Collatz.Theory.SmoothPartsAndSUnits.rough_power_gap
#print axioms Collatz.Theory.SmoothPartsAndSUnits.rough_power_gap_refined
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smooth_shift_height_bound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.five_le_twoThreeRough
#print axioms Collatz.Theory.SmoothPartsAndSUnits.five_le_roughPart_shift_of_height
#print axioms Collatz.Theory.SmoothPartsAndSUnits.five_mul_smoothPart_shift_le
#print axioms Collatz.Theory.SmoothPartsAndSUnits.smooth_shift_height_le_factorial
#print axioms Collatz.Theory.SmoothPartsAndSUnits.five_le_roughPart_shift_of_factorial
#print axioms Collatz.Theory.SmoothPartsAndSUnits.two_pow_sub_one_le_mul_rough
#print axioms Collatz.Theory.SmoothPartsAndSUnits.padicVal_two_three_pow_sub_one_of_even
#print axioms Collatz.Theory.SmoothPartsAndSUnits.three_pow_sub_one_le_mul_rough
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dyadic_shift_dvd_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dyadic_shift_one_dvd_iff
#print axioms Collatz.Theory.SmoothPartsAndSUnits.shifted_le_pow_mul_rough
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dyadic_shift_spacing
#print axioms Collatz.Theory.SmoothPartsAndSUnits.dyadic_shift_le_mul_rough
#print axioms Collatz.Theory.SmoothPartsAndSUnits.exists_odd_three_mul_add_one_eq_four_pow
#print axioms Collatz.Theory.SmoothPartsAndSUnits.QuadraticSmoothPartBound.roughPart_lower
#print axioms Collatz.Theory.SmoothPartsAndSUnits.QuadraticSmoothPartBound.shifted_lower
#print axioms Collatz.Theory.SmoothPartsAndSUnits.quadraticSmoothPartBound_two
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoCircuitEffectiveBound_hercher
#print axioms Collatz.Theory.SmoothPartsAndSUnits.QuadraticSmoothPartBound.log_roughPart_lower
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoCircuit_height_of_quadraticSmoothPartBound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.twoCircuitEffectiveBound_of_quadraticSmoothPartBound
#print axioms Collatz.Theory.SmoothPartsAndSUnits.TwoCircuitEffectiveBound.chain
