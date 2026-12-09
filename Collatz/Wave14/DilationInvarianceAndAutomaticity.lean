import Collatz.Wave12.Wave12RedTeam

/-!
# Wave 14G: Dilation Invariance, Integer-Base Automaticity, and `Collatz.Conjecture ↔ IsKAutomatic`

This module formalizes and extends the main results of *"Two cycle basins that no integer-base
automaton can distinguish"* (`T₁₇` and Theorem 6 on dilation-invariant automatic sequences),
applies them to the real `3n + 1`, `3n - 1`, and `3n + 5` maps using Wave 10B / Wave 12B /
Wave 12D's residue-class theorems, and **closes the base-`2^m` gap** for all three maps via
exact Mersenne/all-odd `2^a ↔ 3^a` kernel compression.

## Architecture

* **Section 1 (Automaticity & Theorem 6):** `kKernel`, `IsKAutomatic`, `UltimatelyPeriodic`,
  `MultIndep`, `CobhamTheorem` (always an explicit parameter, never an axiom),
  `dilation_invariance_bi_automatic` (unconditional), and `dilation_invariance_periodic_section`
  (Theorem 6), plus `isKAutomatic_of_pow` and `isKAutomatic_shiftFalse`.
* **Section 2 (Tweet paper toy map `T₁₇`):** Complete formalization of `T₁₇`, its three cycles
  `1 → 6 → 3 → 1`, `5 → 13 → 10 → 5`, `17 → 17`, double dilation invariance `f(2n) = f(3n) = f(n)`,
  Lemma 2, Lemma 3, Theorem 4, Corollary 5, and Theorem 1 (non-automaticity in every base `k ≥ 2`).
* **Section 3 (Real `3n + 1` / `Collatz.Conjecture`):**
  `conjecture_iff_kAutomatic_non_pow_two`, `conjecture_iff_twoAutomatic`, and
  `conjecture_iff_kAutomatic_all_bases` (every base `k ≥ 2`, including powers of `2`).
* **Section 4 (Real `3n - 1`):**
  `minus_basin_not_kAutomatic_non_pow_two`, `minus_basin_not_twoAutomatic`, and
  `minus_basins_not_kAutomatic_all_bases` for basins `1, 5, 17` in every base `k ≥ 2`.
* **Section 5 (Real `3n + 5`):**
  Full residue-class coverage `plus5_basin_meets_every_coprime_class` (including moduli divisible
  by `5`) and `plus5_basins_not_kAutomatic_all_bases` for basins `1, 19, 23` in every base `k ≥ 2`.
-/

namespace Collatz.Wave14.DilationInvariance

open scoped Classical

/-! ## Section 1: `k`-kernels, `k`-automaticity, and Theorem 6 (Dilation Invariance) -/

/-- The `k`-kernel of a sequence `h : ℕ → α`: all subsequences `n ↦ h (k^a * n + r)`
with `0 ≤ r < k^a`. -/
def kKernel {α : Type} (k : ℕ) (h : ℕ → α) : Set (ℕ → α) :=
  {g | ∃ a r : ℕ, r < k ^ a ∧ g = fun n => h (k ^ a * n + r)}

/-- A sequence is `k`-automatic when its `k`-kernel is finite. -/
def IsKAutomatic {α : Type} (k : ℕ) (h : ℕ → α) : Prop :=
  (kKernel k h).Finite

/-- Ultimate periodicity of a sequence on `ℕ`. -/
def UltimatelyPeriodic {α : Type} (g : ℕ → α) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → g (n + P) = g n

/-- Two integer bases `p, k ≥ 2` are multiplicatively independent when no positive powers agree. -/
def MultIndep (p k : ℕ) : Prop :=
  2 ≤ p ∧ 2 ≤ k ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → p ^ i ≠ k ^ j

/-- Cobham's theorem (1969) for a pair of bases `(p, k)`, carried as an explicit hypothesis. -/
def CobhamTheorem (p k : ℕ) : Prop :=
  MultIndep p k → ∀ {α : Type} (g : ℕ → α), IsKAutomatic p g → IsKAutomatic k g →
    UltimatelyPeriodic g

theorem multIndep_two_iff {k : ℕ} (hk : 2 ≤ k) :
    MultIndep 2 k ↔ ¬ ∃ m : ℕ, k = 2 ^ m := by
  constructor
  · rintro ⟨_, _, h⟩ ⟨m, rfl⟩
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · exact hm
    exact h m 1 hm le_rfl (by simp)
  · intro hnot
    refine ⟨le_rfl, hk, fun i j hi hj heq => ?_⟩
    have hdvd : k ∣ 2 ^ i := by
      rw [heq]
      exact dvd_pow_self k (by omega)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact hnot ⟨m, hm⟩

theorem multIndep_three_pow_two {d : ℕ} (hd : 1 ≤ d) : MultIndep (3 ^ d) 2 := by
  refine ⟨?_, le_rfl, fun i j hi hj heq => ?_⟩
  · calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  · have hodd : Odd ((3 ^ d) ^ i) := (by decide : Odd 3).pow.pow
    have heven : Even (2 ^ j) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [heq] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven

theorem multIndep_three_two : MultIndep 3 2 := by
  simpa using multIndep_three_pow_two (d := 1) le_rfl

/-- Every `k`-automatic sequence for `k ≥ 2` has finite range. -/
theorem finite_range_of_isKAutomatic {α : Type} {k : ℕ} (hk : 2 ≤ k) {h : ℕ → α}
    (hauto : IsKAutomatic k h) : (Set.range h).Finite := by
  refine (hauto.image (fun g => g 0)).subset ?_
  rintro _ ⟨r, rfl⟩
  have hlt : r < k ^ r := Nat.lt_pow_self (by omega : 1 < k)
  exact ⟨fun n => h (k ^ r * n + r), ⟨r, r, hlt, rfl⟩, by simp⟩

/-- Every element of `kKernel k h` has its own `k`-kernel contained in `kKernel k h`. -/
theorem kKernel_section_subset {α : Type} {k : ℕ} {h g : ℕ → α} (hg : g ∈ kKernel k h) :
    kKernel k g ⊆ kKernel k h := by
  obtain ⟨a, r, hr, rfl⟩ := hg
  rintro _ ⟨b, s, hs, rfl⟩
  refine ⟨a + b, k ^ a * s + r, ?_, ?_⟩
  · have hk : 0 < k ^ a := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases Nat.eq_zero_or_pos a with rfl | ha <;> simp_all
      · positivity
    calc k ^ a * s + r < k ^ a * s + k ^ a := Nat.add_lt_add_left hr _
      _ = k ^ a * (s + 1) := by ring
      _ ≤ k ^ a * k ^ b := Nat.mul_le_mul_left _ hs
      _ = k ^ (a + b) := (pow_add k a b).symm
  · ext n
    dsimp only
    rw [pow_add]
    ring_nf

theorem isKAutomatic_of_mem_kKernel {α : Type} {k : ℕ} {h g : ℕ → α}
    (hauto : IsKAutomatic k h) (hg : g ∈ kKernel k h) : IsKAutomatic k g :=
  hauto.subset (kKernel_section_subset hg)

/-- A `k^m`-automatic sequence (`k ≥ 1`, `m ≥ 1`) is also `k`-automatic. -/
theorem isKAutomatic_of_pow {α : Type} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {h : ℕ → α}
    (hauto : IsKAutomatic (k ^ m) h) : IsKAutomatic k h := by
  have hS : ((kKernel (k ^ m) h) ×ˢ
      ((Finset.range m : Set ℕ) ×ˢ (Finset.range (k ^ m) : Set ℕ))).Finite :=
    hauto.prod ((Finset.finite_toSet _).prod (Finset.finite_toSet _))
  refine (hS.image fun p : (ℕ → α) × ℕ × ℕ => fun n => p.1 (k ^ p.2.1 * n + p.2.2)).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  set q := a / m
  set s := a % m
  have ha : a = m * q + s := (Nat.div_add_mod a m).symm
  have hs : s < m := Nat.mod_lt a hm
  have hkm : 0 < (k ^ m) ^ q := by positivity
  set r0 := r % (k ^ m) ^ q
  set r1 := r / (k ^ m) ^ q
  have hr_eq : (k ^ m) ^ q * r1 + r0 = r := Nat.div_add_mod r ((k ^ m) ^ q)
  have hr0_lt : r0 < (k ^ m) ^ q := Nat.mod_lt r hkm
  have hr1_lt : r1 < k ^ s := by
    rw [Nat.div_lt_iff_lt_mul hkm]
    have hpow : k ^ a = k ^ s * (k ^ m) ^ q := by
      rw [ha, pow_add, pow_mul, mul_comm]
    omega
  have hr1_ltm : r1 < k ^ m :=
    lt_of_lt_of_le hr1_lt (Nat.pow_le_pow_right hk (le_of_lt hs))
  refine ⟨(fun n => h ((k ^ m) ^ q * n + r0), s, r1), ?_, ?_⟩
  · exact ⟨⟨q, r0, hr0_lt, rfl⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr hs),
      Finset.mem_coe.mpr (Finset.mem_range.mpr hr1_ltm)⟩
  · ext n
    dsimp only
    congr 1
    have hpow : (k ^ m) ^ q * k ^ s = k ^ a := by rw [ha, pow_add, pow_mul]
    calc (k ^ m) ^ q * (k ^ s * n + r1) + r0
        = ((k ^ m) ^ q * k ^ s) * n + ((k ^ m) ^ q * r1 + r0) := by ring
      _ = k ^ a * n + r := by rw [hpow, hr_eq]

/-- Right-shifting a sequence by `1` (filling index `0` with `c0`) preserves `k`-automaticity. -/
def shiftWith {α : Type} (c0 : α) (f : ℕ → α) : ℕ → α
  | 0 => c0
  | n + 1 => f n

theorem isKAutomatic_shiftWith {α : Type} {k : ℕ} (hk : 1 ≤ k) (c0 : α) {f : ℕ → α}
    (hauto : IsKAutomatic k f) : IsKAutomatic k (shiftWith c0 f) := by
  refine (hauto.union (hauto.image (shiftWith c0))).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · right
    have hka : 1 ≤ k ^ a := Nat.one_le_pow a k hk
    refine ⟨fun n => f (k ^ a * n + (k ^ a - 1)), ⟨a, k ^ a - 1, by omega, rfl⟩, ?_⟩
    ext n
    cases n with
    | zero => simp [shiftWith]
    | succ n =>
      have hpos : 1 ≤ k ^ a * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
      have hsub : k ^ a * (n + 1) - 1 = k ^ a * n + (k ^ a - 1) := by
        rw [Nat.mul_add, mul_one]
        omega
      obtain ⟨m, hm⟩ : ∃ m, k ^ a * (n + 1) = m + 1 := ⟨k ^ a * (n + 1) - 1, by omega⟩
      simp only [shiftWith, add_zero, hm]
      congr 1
      omega
  · left
    refine ⟨a, r - 1, by omega, ?_⟩
    ext n
    obtain ⟨m, hm⟩ : ∃ m, k ^ a * n + r = m + 1 := ⟨k ^ a * n + (r - 1), by omega⟩
    rw [hm]
    simp only [shiftWith]
    congr 1
    omega

/-- Constant sequence is `k`-automatic, and so is the positive-indicator `n ↦ decide (0 < n)`. -/
theorem isKAutomatic_pos_indicator (k : ℕ) (hk : 1 ≤ k) :
    IsKAutomatic k (fun n : ℕ => decide (0 < n)) := by
  have hconst : IsKAutomatic k (fun _ : ℕ => true) := by
    refine (Set.finite_singleton (fun _ : ℕ => true)).subset ?_
    rintro _ ⟨_, _, _, rfl⟩
    rfl
  have heq : (fun n : ℕ => decide (0 < n)) = shiftWith false (fun _ : ℕ => true) := by
    ext n
    cases n <;> simp [shiftWith]
  rw [heq]
  exact isKAutomatic_shiftWith hk false hconst

/-- Ultimate periodicity on `n ↦ h (D * n + r)` yields a progression on which `h` is constant. -/
theorem const_on_prog_of_ultimatelyPeriodic {α : Type} {h : ℕ → α} {D r : ℕ} (hD : 0 < D)
    (hper : UltimatelyPeriodic (fun n => h (D * n + r))) :
    ∃ x0 M : ℕ, 0 < M ∧ ∀ j : ℕ, h (x0 + j * M) = h x0 := by
  obtain ⟨N, P, hP, hstep⟩ := hper
  refine ⟨D * N + r, D * P, Nat.mul_pos hD hP, fun j => ?_⟩
  have hind : ∀ j : ℕ, h (D * (N + j * P) + r) = h (D * N + r) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : N ≤ N + j * P := Nat.le_add_right N (j * P)
      have h2 := hstep (N + j * P) h1
      dsimp only at h2
      have h3 : N + (j + 1) * P = N + j * P + P := by ring
      rw [h3, h2, ih]
  have heq : (D * N + r) + j * (D * P) = D * (N + j * P) + r := by ring
  rw [heq]
  exact hind j

/-- Coprime-to-`ℓ` version of `const_on_prog_of_ultimatelyPeriodic`. -/
theorem const_on_prog_of_ultimatelyPeriodic_coprime {α : Type} {h : ℕ → α} {D r ℓ : ℕ}
    (hD : 0 < D) (hper : UltimatelyPeriodic (fun n => h (D * n + r)))
    (hcop : ∃ n0 : ℕ, 0 < D * n0 + r ∧ ¬ ℓ ∣ (D * n0 + r)) :
    ∃ x0 M : ℕ, 0 < x0 ∧ 0 < M ∧ ¬ ℓ ∣ x0 ∧ ∀ j : ℕ, h (x0 + j * M) = h x0 := by
  obtain ⟨N, P, hP, hstep⟩ := hper
  obtain ⟨n0, hpos, hndvd⟩ := hcop
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · -- If ℓ = 0, any positive x0 satisfies ¬ 0 ∣ x0
    set n1 := max N n0
    have hpos1 : 0 < D * n1 + r := by
      have : n0 ≤ n1 := le_max_right N n0
      have : D * n0 + r ≤ D * n1 + r := Nat.add_le_add_right (Nat.mul_le_mul_left D this) r
      omega
    refine ⟨D * n1 + r, D * P, hpos1, Nat.mul_pos hD hP, by omega, fun j => ?_⟩
    have hind : ∀ j : ℕ, h (D * (n1 + j * P) + r) = h (D * n1 + r) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : N ≤ n1 + j * P := le_trans (le_max_left N n0) (Nat.le_add_right n1 _)
        have h2 := hstep (n1 + j * P) h1
        dsimp only at h2
        rw [show n1 + (j + 1) * P = n1 + j * P + P by ring, h2, ih]
    rw [show (D * n1 + r) + j * (D * P) = D * (n1 + j * P) + r by ring]
    exact hind j
  · set n1 := n0 + ℓ * N
    have hNle : N ≤ n1 := by
      have : N ≤ ℓ * N := Nat.le_mul_of_pos_left N hℓpos
      omega
    have hpos1 : 0 < D * n1 + r := by
      have : D * n0 + r ≤ D * n1 + r :=
        Nat.add_le_add_right (Nat.mul_le_mul_left D (Nat.le_add_right n0 _)) r
      omega
    have hndvd1 : ¬ ℓ ∣ (D * n1 + r) := by
      intro hd
      apply hndvd
      have heq : D * n1 + r = (D * n0 + r) + ℓ * (D * N) := by
        dsimp [n1]; ring
      rw [heq] at hd
      exact (Nat.dvd_add_left (dvd_mul_right ℓ (D * N))).mp hd
    refine ⟨D * n1 + r, D * P, hpos1, Nat.mul_pos hD hP, hndvd1, fun j => ?_⟩
    have hind : ∀ j : ℕ, h (D * (n1 + j * P) + r) = h (D * n1 + r) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : N ≤ n1 + j * P := le_trans hNle (Nat.le_add_right n1 _)
        have h2 := hstep (n1 + j * P) h1
        dsimp only at h2
        rw [show n1 + (j + 1) * P = n1 + j * P + P by ring, h2, ih]
    rw [show (D * n1 + r) + j * (D * P) = D * (n1 + j * P) + r by ring]
    exact hind j

/-! ### Proof of Theorem 6 (Dilation Invariance → Bi-automatic / Periodic Section) -/

/-- Value of a base-`p` word read least-significant digit first. -/
private def evalWord (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: w => i + p * evalWord p w

/-- Section obtained by reading a base-`p` word least-significant digit first. -/
private def sectionOfWord {α : Type} (p : ℕ) (g : ℕ → α) (w : List ℕ) : ℕ → α :=
  fun n => g (p ^ w.length * n + evalWord p w)

private def ValidWord (p : ℕ) (w : List ℕ) : Prop :=
  ∀ i ∈ w, i < p

private theorem evalWord_lt {p : ℕ} {w : List ℕ} (hw : ValidWord p w) :
    evalWord p w < p ^ w.length := by
  induction w with
  | nil => simp [evalWord]
  | cons i w ih =>
    have hi : i < p := hw i (by simp)
    have hw' : ValidWord p w := fun x hx => hw x (by simp [hx])
    have ih' := ih hw'
    simp only [evalWord, List.length_cons, pow_succ']
    have hmul : p * evalWord p w + p ≤ p * p ^ w.length := by
      calc p * evalWord p w + p = p * (evalWord p w + 1) := by ring
        _ ≤ p * p ^ w.length := Nat.mul_le_mul_left p ih'
    omega

private theorem evalWord_append (p : ℕ) (w1 w2 : List ℕ) :
    evalWord p (w1 ++ w2) = evalWord p w1 + p ^ w1.length * evalWord p w2 := by
  induction w1 with
  | nil => simp [evalWord]
  | cons i w1 ih =>
    simp only [List.cons_append, evalWord, List.length_cons, ih, pow_succ']
    ring

private theorem sectionOfWord_append {α : Type} (p : ℕ) (g : ℕ → α) (w1 w2 : List ℕ) :
    sectionOfWord p g (w1 ++ w2) = sectionOfWord p (sectionOfWord p g w1) w2 := by
  ext n
  simp only [sectionOfWord, List.length_append, evalWord_append, pow_add]
  congr 1
  ring

private theorem evalWord_take_mod (p : ℕ) (w : List ℕ) (j : ℕ) (hj : j ≤ w.length)
    (hw : ValidWord p w) :
    evalWord p (w.take j) = evalWord p w % p ^ j := by
  have hsplit : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
  have hlen : (w.take j).length = j := List.length_take_of_le hj
  have hw1 : ValidWord p (w.take j) := fun i hi => hw i (List.mem_of_mem_take hi)
  have hlt : evalWord p (w.take j) < p ^ j := by
    have := evalWord_lt hw1
    rwa [hlen] at this
  conv_rhs => rw [hsplit, evalWord_append, hlen]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem exists_word_of_lt {p : ℕ} (hp : 1 ≤ p) :
    ∀ a r : ℕ, r < p ^ a → ∃ w : List ℕ, w.length = a ∧ ValidWord p w ∧ evalWord p w = r := by
  intro a
  induction a with
  | zero =>
    intro r hr
    refine ⟨[], rfl, fun _ h => by simp at h, ?_⟩
    simp at hr; simp [evalWord, hr]
  | succ a ih =>
    intro r hr
    have hq : r / p < p ^ a := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ] using hr
    obtain ⟨w, hlen, hval, hev⟩ := ih (r / p) hq
    refine ⟨(r % p) :: w, by simp [hlen], ?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.mod_lt r hp
      · exact hval i hi
    · simp only [evalWord, hev]
      have := Nat.mod_add_div r p
      omega

/-- A word `w` is readable from `g` inside `S` if every prefix section of `g` lies in `S`. -/
private def ReadableFrom {α : Type} (S : Set (ℕ → α)) (p : ℕ) (g : ℕ → α) (w : List ℕ) : Prop :=
  ∀ j : ℕ, j ≤ w.length → sectionOfWord p g (w.take j) ∈ S

private theorem readableFrom_append_left {α : Type} {S : Set (ℕ → α)} {p : ℕ} {g : ℕ → α}
    {w1 w2 : List ℕ} (h : ReadableFrom S p g (w1 ++ w2)) : ReadableFrom S p g w1 := by
  intro j hj
  have h1 := h j (le_trans hj (by simp))
  rwa [List.take_append_of_le_length hj] at h1

private theorem readableFrom_append_right {α : Type} {S : Set (ℕ → α)} {p : ℕ} {g : ℕ → α}
    {w1 w2 : List ℕ} (h : ReadableFrom S p g (w1 ++ w2)) :
    ReadableFrom S p (sectionOfWord p g w1) w2 := by
  intro j hj
  have h1 := h (w1.length + j) (by simp; omega)
  have htake : (w1 ++ w2).take (w1.length + j) = w1 ++ w2.take j := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right w1.length j)]
    simp
  rwa [htake, sectionOfWord_append] at h1

private theorem dil_pow {α : Type} {p : ℕ} {h : ℕ → α} (hdil : ∀ n, h (p * n) = h n) :
    ∀ j n : ℕ, h (p ^ j * n) = h n := by
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [pow_succ', mul_assoc, hdil, ih]

/-- **Unconditional core of Theorem 6 (Dilation Invariance → Bi-Automatic Section):**
If `h` is `k`-automatic (`k ≥ 2`) and `p`-dilation invariant (`h (p * n) = h n`, `p ≥ 2`),
and `ℓ` is a prime not dividing `p`, then some section `g(n) = h(k^a * n + r)` (`r < k^a`)
is **simultaneously `p`-automatic and `k`-automatic**, and its progression `{k^a * n + r}`
contains a positive integer coprime to `ℓ`. No Cobham assumption is used here! -/
theorem dilation_invariance_bi_automatic {α : Type} {p k ℓ : ℕ}
    (hp : 2 ≤ p) (hk : 2 ≤ k) (hℓ : Nat.Prime ℓ) (hℓp : ¬ ℓ ∣ p)
    {h : ℕ → α} (hauto : IsKAutomatic k h) (hdil : ∀ n, h (p * n) = h n) :
    ∃ a r : ℕ, r < k ^ a ∧
      IsKAutomatic p (fun n => h (k ^ a * n + r)) ∧
      IsKAutomatic k (fun n => h (k ^ a * n + r)) ∧
      ∃ n : ℕ, 0 < k ^ a * n + r ∧ ¬ ℓ ∣ (k ^ a * n + r) := by
  -- Eligible sections S ⊆ kKernel k h whose progression hits a positive integer coprime to ℓ
  let S : Set (ℕ → α) :=
    {g | ∃ a r : ℕ, r < k ^ a ∧ g = (fun n => h (k ^ a * n + r)) ∧
      ∃ n : ℕ, 0 < k ^ a * n + r ∧ ¬ ℓ ∣ (k ^ a * n + r)}
  have hSsub : S ⊆ kKernel k h := fun g ⟨a, r, hr, hgeq, _⟩ => ⟨a, r, hr, hgeq⟩
  have hSfin : S.Finite := hauto.subset hSsub
  -- Key claim: every valid base-p word is readable from SOME state g ∈ S
  have hevery_word : ∀ w : List ℕ, ValidWord p w → ∃ g ∈ S, ReadableFrom S p g w := by
    intro w hw
    set e := w.length
    set d := evalWord p w
    have hpe_pos : 0 < p ^ e := Nat.pow_pos (by omega)
    -- Choose a with D = k^a > 2 * p^e
    have hex_a : ∃ a : ℕ, 2 * p ^ e < k ^ a := by
      refine ⟨2 * p ^ e + 1, ?_⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_of_lt (Nat.lt_pow_self (by omega : 1 < k)))
    obtain ⟨a, ha⟩ := hex_a
    set D := k ^ a
    have hD_pos : 0 < D := by omega
    -- Least nonnegative residue r0 ≡ -D * d (mod p^e)
    set r0 := (p ^ e - (D * d) % p ^ e) % p ^ e
    have hr0_lt : r0 < p ^ e := Nat.mod_lt _ hpe_pos
    have hr0_dvd : p ^ e ∣ D * d + r0 := by
      set q := (D * d) % p ^ e
      have hq_lt : q < p ^ e := Nat.mod_lt _ hpe_pos
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · have hr00 : r0 = 0 := by simp [r0, q, hq0]
        rw [hr00, add_zero]
        exact Nat.dvd_of_mod_eq_zero hq0
      · have hr0_eq : r0 = p ^ e - q := Nat.mod_eq_of_lt (by omega)
        rw [hr0_eq]
        have hdiv : D * d = p ^ e * ((D * d) / p ^ e) + q := (Nat.div_add_mod _ _).symm
        refine ⟨(D * d) / p ^ e + 1, ?_⟩
        have hmul : p ^ e * ((D * d) / p ^ e + 1) = p ^ e * ((D * d) / p ^ e) + p ^ e := by ring
        omega
    -- Choose r ∈ {r0, r0 + p^e} not divisible by ℓ
    have hℓpe : ¬ ℓ ∣ p ^ e := fun hd => hℓp (hℓ.dvd_of_dvd_pow hd)
    have hex_r : ∃ r : ℕ, r < D ∧ p ^ e ∣ D * d + r ∧ ¬ ℓ ∣ r := by
      by_cases h1 : ℓ ∣ r0
      · refine ⟨r0 + p ^ e, by omega, ?_, ?_⟩
        · rw [← add_assoc]
          exact dvd_add hr0_dvd (dvd_refl _)
        · intro h2
          exact hℓpe ((Nat.dvd_add_right h1).mp h2)
      · exact ⟨r0, by omega, hr0_dvd, h1⟩
    obtain ⟨r, hrD, hrdvd, hℓr⟩ := hex_r
    -- Helper: for any r' < D with (¬ ℓ ∣ D ∨ ¬ ℓ ∣ r'), the progression D*n + r' hits a positive
    -- integer coprime to ℓ
    have hcop_prog : ∀ r' : ℕ, (¬ ℓ ∣ D ∨ ¬ ℓ ∣ r') →
        ∃ n : ℕ, 0 < D * n + r' ∧ ¬ ℓ ∣ (D * n + r') := by
      intro r' hor
      have hDℓ_pos : 0 < D * ℓ := Nat.mul_pos hD_pos hℓ.pos
      rcases hor with hℓD | hℓr'
      · by_cases hr'0 : ℓ ∣ r'
        · refine ⟨1, by omega, fun hd => hℓD ?_⟩
          have : ℓ ∣ D * 1 := (Nat.dvd_add_left hr'0).mp hd
          simpa using this
        · refine ⟨ℓ, by omega, fun hd => hr'0 ?_⟩
          have : ℓ ∣ D * ℓ := dvd_mul_left ℓ D
          exact (Nat.dvd_add_right this).mp hd
      · refine ⟨ℓ, by omega, fun hd => hℓr' ?_⟩
        have : ℓ ∣ D * ℓ := dvd_mul_left ℓ D
        exact (Nat.dvd_add_right this).mp hd
    -- Define g(n) = h(D * n + r) and show every prefix lies in S
    let g : ℕ → α := fun n => h (D * n + r)
    have hgS : g ∈ S := ⟨a, r, hrD, rfl, hcop_prog r (Or.inr hℓr)⟩
    refine ⟨g, hgS, fun j hj => ?_⟩
    set dj := evalWord p (w.take j)
    have hdj_eq : dj = d % p ^ j := evalWord_take_mod p w j hj hw
    have hpj_pos : 0 < p ^ j := Nat.pow_pos (by omega)
    have hdj_lt : dj < p ^ j := by rw [hdj_eq]; exact Nat.mod_lt d hpj_pos
    have hpj_dvd_pe : p ^ j ∣ p ^ e := Nat.pow_dvd_pow p hj
    have hd_mod : d = p ^ j * (d / p ^ j) + dj := by
      rw [hdj_eq]; exact (Nat.div_add_mod d (p ^ j)).symm
    have hpj_dvd_num : p ^ j ∣ D * dj + r := by
      have h1 : p ^ j ∣ D * d + r := dvd_trans hpj_dvd_pe hrdvd
      have h2 : D * d + r = D * (p ^ j * (d / p ^ j)) + (D * dj + r) := by
        conv_lhs => rw [hd_mod]
        ring
      rw [h2] at h1
      have h3 : p ^ j ∣ D * (p ^ j * (d / p ^ j)) := ⟨D * (d / p ^ j), by ring⟩
      exact (Nat.dvd_add_right h3).mp h1
    set rj := (D * dj + r) / p ^ j
    have hrj_mul : p ^ j * rj = D * dj + r := Nat.mul_div_cancel' hpj_dvd_num
    have hrj_lt : rj < D := by
      rw [Nat.div_lt_iff_lt_mul hpj_pos]
      have h1 : D * dj + r < D * dj + D := Nat.add_lt_add_left hrD _
      have h2 : D * dj + D = D * (dj + 1) := by ring
      have h3 : D * (dj + 1) ≤ D * p ^ j := Nat.mul_le_mul_left D hdj_lt
      omega
    have hsec_eq : sectionOfWord p g (w.take j) = fun n => h (D * n + rj) := by
      ext n
      simp only [sectionOfWord, List.length_take_of_le hj, g]
      have harg : D * (p ^ j * n + dj) + r = p ^ j * (D * n + rj) := by
        calc D * (p ^ j * n + dj) + r
            = p ^ j * (D * n) + (D * dj + r) := by ring
          _ = p ^ j * (D * n) + p ^ j * rj := by rw [hrj_mul]
          _ = p ^ j * (D * n + rj) := by ring
      rw [harg, dil_pow hdil]
    refine ⟨a, rj, hrj_lt, hsec_eq, hcop_prog rj ?_⟩
    by_cases hℓD : ℓ ∣ D
    · right
      intro hℓrj
      apply hℓr
      have h1 : ℓ ∣ p ^ j * rj := dvd_mul_of_dvd_right hℓrj (p ^ j)
      rw [hrj_mul] at h1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hℓD dj)).mp h1
    · exact Or.inl hℓD
  -- Finite-state word-avoidance pigeonhole: some single g ∈ S reads ALL valid base-p words!
  have hex_univ : ∃ g ∈ S, ∀ w : List ℕ, ValidWord p w → ReadableFrom S p g w := by
    by_contra hall_fail
    push Not at hall_fail
    -- For any valid word w, let A(w) = {g ∈ S | ReadableFrom S p g w} (as a Finset).
    let Sfin : Finset (ℕ → α) := hSfin.toFinset
    have hcard_shrink : ∀ m : ℕ, ∀ w : List ℕ, ValidWord p w →
        (Sfin.filter (fun g => ReadableFrom S p g w)).card ≤ m → False := by
      intro m
      induction m with
      | zero =>
        intro w hw hcard0
        obtain ⟨g, hgS, hgread⟩ := hevery_word w hw
        have hmem : g ∈ Sfin.filter (fun g => ReadableFrom S p g w) :=
          Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hgS, hgread⟩
        have hpos : 0 < (Sfin.filter (fun g => ReadableFrom S p g w)).card :=
          Finset.card_pos.mpr ⟨g, hmem⟩
        omega
      | succ m ih =>
        intro w hw hcard
        obtain ⟨g0, hg0S, hg0read⟩ := hevery_word w hw
        -- The state g1 = sectionOfWord p g0 w lies in S, so it fails some valid word w2!
        have hg1S : sectionOfWord p g0 w ∈ S := by
          have := hg0read w.length le_rfl
          rwa [List.take_length] at this
        obtain ⟨w2, hw2, hfail⟩ := hall_fail (sectionOfWord p g0 w) hg1S
        have hw12 : ValidWord p (w ++ w2) := by
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact hw i h1
          · exact hw2 i h2
        -- Surviving starts for w ++ w2 are a strict subset of surviving starts for w
        have hssub : Sfin.filter (fun g => ReadableFrom S p g (w ++ w2)) ⊂
            Sfin.filter (fun g => ReadableFrom S p g w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun g hg => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hg ⊢
            exact ⟨hg.1, readableFrom_append_left hg.2⟩
          · have hg0mem : g0 ∈ Sfin.filter (fun g => ReadableFrom S p g w) :=
              Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hg0S, hg0read⟩
            rw [← heq] at hg0mem
            exact hfail (readableFrom_append_right (Finset.mem_filter.mp hg0mem).2)
        have hlt := Finset.card_lt_card hssub
        exact ih (w ++ w2) hw12 (by omega)
    exact hcard_shrink Sfin.card [] (fun _ h => by simp at h) (Finset.card_filter_le _ _)
  -- Extract the universal state g ∈ S
  obtain ⟨g, ⟨a, r, hr, rfl, hcop⟩, huniv⟩ := hex_univ
  refine ⟨a, r, hr, ?_, isKAutomatic_of_mem_kKernel hauto ⟨a, r, hr, rfl⟩, hcop⟩
  -- Every element of kKernel p g lies in S (which is finite)
  refine hSfin.subset ?_
  rintro _ ⟨b, s, hs, rfl⟩
  obtain ⟨w, hlen, hval, hev⟩ := exists_word_of_lt (by omega : 1 ≤ p) b s hs
  have hmem := huniv w hval w.length le_rfl
  rw [List.take_length] at hmem
  convert hmem using 1
  ext n
  simp [sectionOfWord, hlen, hev]

/-- **Theorem 6 (Dilation Invariance → Periodic Section via Cobham):**
Let `h` be a `k`-automatic sequence with `h (p * n) = h n` for all `n ≥ 0`, where `p, k ≥ 2`
are multiplicatively independent. Fix a prime `ℓ ∤ p`. Assuming `CobhamTheorem p k`,
some section `n ↦ h (k^a * n + r)` (`r < k^a`) is ultimately periodic and its progression
contains a positive integer coprime to `ℓ`. -/
theorem dilation_invariance_periodic_section {α : Type} {p k ℓ : ℕ}
    (hind : MultIndep p k) (hcob : CobhamTheorem p k)
    (hℓ : Nat.Prime ℓ) (hℓp : ¬ ℓ ∣ p)
    {h : ℕ → α} (hauto : IsKAutomatic k h) (hdil : ∀ n, h (p * n) = h n) :
    ∃ a r : ℕ, r < k ^ a ∧
      UltimatelyPeriodic (fun n => h (k ^ a * n + r)) ∧
      ∃ n : ℕ, 0 < k ^ a * n + r ∧ ¬ ℓ ∣ (k ^ a * n + r) := by
  obtain ⟨a, r, hr, hp_auto, hk_auto, hcop⟩ :=
    dilation_invariance_bi_automatic hind.1 hind.2.1 hℓ hℓp hauto hdil
  exact ⟨a, r, hr, hcob hind _ hp_auto hk_auto, hcop⟩

/-- **Power-dilation variant of Theorem 6:** If `h` is `k`-automatic and `q^d`-dilation
invariant (`d ≥ 1`), then under `CobhamTheorem q k` alone (independent of `d`!), some
section is ultimately periodic on a progression with a positive integer coprime to `ℓ`. -/
theorem dilation_invariance_pow_periodic_section {α : Type} {q d k ℓ : ℕ}
    (hd : 1 ≤ d) (hind : MultIndep q k) (hcob : CobhamTheorem q k)
    (hℓ : Nat.Prime ℓ) (hℓq : ¬ ℓ ∣ q)
    {h : ℕ → α} (hauto : IsKAutomatic k h) (hdil : ∀ n, h (q ^ d * n) = h n) :
    ∃ a r : ℕ, r < k ^ a ∧
      UltimatelyPeriodic (fun n => h (k ^ a * n + r)) ∧
      ∃ n : ℕ, 0 < k ^ a * n + r ∧ ¬ ℓ ∣ (k ^ a * n + r) := by
  have hq1 : 1 ≤ q := by have := hind.1; omega
  have hqd : 2 ≤ q ^ d := by
    calc 2 ≤ q ^ 1 := by simpa using hind.1
      _ ≤ q ^ d := Nat.pow_le_pow_right hq1 hd
  have hℓqd : ¬ ℓ ∣ q ^ d := fun h1 => hℓq (hℓ.dvd_of_dvd_pow h1)
  obtain ⟨a, r, hr, hqd_auto, hk_auto, hcop⟩ :=
    dilation_invariance_bi_automatic hqd hind.2.1 hℓ hℓqd hauto hdil
  have hq_auto : IsKAutomatic q (fun n => h (k ^ a * n + r)) :=
    isKAutomatic_of_pow hq1 hd hqd_auto
  exact ⟨a, r, hr, hcob hind _ hq_auto hk_auto, hcop⟩

/-- Coprime-free specialization of Theorem 6 (picks any prime `ℓ > p`). -/
theorem dilation_invariance_periodic_section_unrestricted {α : Type} {p k : ℕ}
    (hind : MultIndep p k) (hcob : CobhamTheorem p k)
    {h : ℕ → α} (hauto : IsKAutomatic k h) (hdil : ∀ n, h (p * n) = h n) :
    ∃ a r : ℕ, r < k ^ a ∧ UltimatelyPeriodic (fun n => h (k ^ a * n + r)) := by
  obtain ⟨ℓ, hℓge, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have hp0 : 0 < p := by have := hind.1; omega
  have hℓp : ¬ ℓ ∣ p := Nat.not_dvd_of_pos_of_lt hp0 (by omega)
  obtain ⟨a, r, hr, hper, -⟩ :=
    dilation_invariance_periodic_section hind hcob hℓ hℓp hauto hdil
  exact ⟨a, r, hr, hper⟩

/-! ## Section 2: Formalization of the Tweet Paper Toy Map `T₁₇` -/

/-- The tweet paper's toy map `T₁₇(n) = n/2` (even), `(n + 17(n mod 3))/3` (odd). -/
def T17 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n + 17 * (n % 3)) / 3

/-- Basin of `b` under `T₁₇` on positive integers. -/
def T17Basin (b : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ j : ℕ, T17^[j] n = b}

/-- Indicator of the `5`-basin `ℬ₅` on `ℕ`. -/
noncomputable def f17 (n : ℕ) : Bool :=
  decide (n ∈ T17Basin 5)

theorem T17_even {n : ℕ} (h : n % 2 = 0) : T17 n = n / 2 := by
  simp [T17, h]

theorem T17_two_mul (n : ℕ) : T17 (2 * n) = n := by
  simp [T17]

theorem T17_odd_mul_three {n : ℕ} (h : n % 2 = 1) :
    3 * T17 n = n + 17 * (n % 3) := by
  have hne : n % 2 ≠ 0 := by omega
  simp only [T17, hne, ↓reduceIte]
  omega

theorem T17_pos {n : ℕ} (hn : 0 < n) : 0 < T17 n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [T17_even h]; omega
  · have := T17_odd_mul_three h; omega

theorem T17_lt_of_gt_17 {n : ℕ} (hn : 17 < n) : T17 n < n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [T17_even h]; omega
  · have := T17_odd_mul_three h
    have : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega

theorem T17_cycles : T17^[3] 1 = 1 ∧ T17^[3] 5 = 5 ∧ T17^[1] 17 = 17 := by
  decide

theorem T17_dvd17_iff (n : ℕ) : 17 ∣ T17 n ↔ 17 ∣ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : 2 * T17 n = n := by rw [T17_even h]; omega
    conv_rhs => rw [← h2]
    exact ⟨fun hd => dvd_mul_of_dvd_right hd 2,
      fun hd => (Nat.Prime.dvd_mul (by decide : Nat.Prime 17)).mp hd |>.resolve_left (by decide)⟩
  · have h3 := T17_odd_mul_three h
    constructor
    · intro hd
      have h1 : 17 ∣ 3 * T17 n := dvd_mul_of_dvd_right hd 3
      rw [h3] at h1
      exact (Nat.dvd_add_left (dvd_mul_right 17 (n % 3))).mp h1
    · intro hd
      have h1 : 17 ∣ 3 * T17 n := by
        rw [h3]; exact dvd_add hd (dvd_mul_right 17 (n % 3))
      exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 17)).mp h1).resolve_left (by decide)

theorem T17_iter_dvd17_iff (j n : ℕ) : 17 ∣ T17^[j] n ↔ 17 ∣ n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, T17_dvd17_iff]

/-- Every positive integer enters one of the three basins `ℬ₁, ℬ₅, ℬ₁₇`. -/
theorem T17_every_orbit_hits_cycle (n : ℕ) (hn : 0 < n) :
    n ∈ T17Basin 1 ∨ n ∈ T17Basin 5 ∨ n ∈ T17Basin 17 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h17 : n ≤ 17
    · interval_cases n
      · exact Or.inl ⟨by norm_num, 0, by decide⟩
      · exact Or.inl ⟨by norm_num, 1, by decide⟩
      · exact Or.inl ⟨by norm_num, 1, by decide⟩
      · exact Or.inl ⟨by norm_num, 2, by decide⟩
      · exact Or.inr (Or.inl ⟨by norm_num, 0, by decide⟩)
      · exact Or.inl ⟨by norm_num, 2, by decide⟩
      · exact Or.inl ⟨by norm_num, 4, by decide⟩
      · exact Or.inl ⟨by norm_num, 3, by decide⟩
      · exact Or.inl ⟨by norm_num, 2, by decide⟩
      · exact Or.inr (Or.inl ⟨by norm_num, 1, by decide⟩)
      · exact Or.inr (Or.inl ⟨by norm_num, 2, by decide⟩)
      · exact Or.inl ⟨by norm_num, 3, by decide⟩
      · exact Or.inr (Or.inl ⟨by norm_num, 2, by decide⟩)
      · exact Or.inl ⟨by norm_num, 5, by decide⟩
      · exact Or.inr (Or.inl ⟨by norm_num, 1, by decide⟩)
      · exact Or.inl ⟨by norm_num, 4, by decide⟩
      · exact Or.inr (Or.inr ⟨by norm_num, 0, by decide⟩)
    · have hlt : T17 n < n := T17_lt_of_gt_17 (by omega)
      have hpos : 0 < T17 n := T17_pos hn
      rcases ih (T17 n) hlt hpos with ⟨-, j, hj⟩ | ⟨-, j, hj⟩ | ⟨-, j, hj⟩
      · exact Or.inl ⟨hn, j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
      · exact Or.inr (Or.inl ⟨hn, j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩)
      · exact Or.inr (Or.inr ⟨hn, j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩)

/-- `ℬ₁` and `ℬ₅` are disjoint. -/
theorem T17Basin_1_5_disjoint : Disjoint (T17Basin 1) (T17Basin 5) := by
  have hc1 : ∀ j, T17^[j] 1 ∈ ({1, 6, 3} : Finset ℕ) := by
    intro j
    have hrem : T17^[j] 1 = T17^[j % 3] 1 := by
      conv_lhs => rw [← Nat.div_add_mod j 3, add_comm, Function.iterate_add_apply,
        Function.iterate_mul, Function.iterate_fixed T17_cycles.1]
    rw [hrem]
    have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
    interval_cases (j % 3) <;> decide
  have hc5 : ∀ j, T17^[j] 5 ∈ ({5, 13, 10} : Finset ℕ) := by
    intro j
    have hrem : T17^[j] 5 = T17^[j % 3] 5 := by
      conv_lhs => rw [← Nat.div_add_mod j 3, add_comm, Function.iterate_add_apply,
        Function.iterate_mul, Function.iterate_fixed T17_cycles.2.1]
    rw [hrem]
    have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
    interval_cases (j % 3) <;> decide
  rw [Set.disjoint_left]
  rintro n ⟨-, i, hi⟩ ⟨-, j, hj⟩
  rcases le_total i j with hij | hij
  · have h5 : T17^[j - i] 1 = 5 := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]
    have hmem := hc1 (j - i)
    rw [h5] at hmem
    revert hmem; decide
  · have h1 : T17^[i - j] 5 = 1 := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hi]
    have hmem := hc5 (i - j)
    rw [h1] at hmem
    revert hmem; decide

/-- Positive integers not divisible by 17 land in `ℬ₁` or `ℬ₅`. -/
theorem T17_coprime17_hits_1_or_5 {n : ℕ} (hn : 0 < n) (h17 : ¬ 17 ∣ n) :
    n ∈ T17Basin 1 ∨ n ∈ T17Basin 5 := by
  rcases T17_every_orbit_hits_cycle n hn with h1 | h5 | ⟨-, j, hj⟩
  · exact Or.inl h1
  · exact Or.inr h5
  · exfalso
    apply h17
    rw [← T17_iter_dvd17_iff j n, hj]

/-- `T₁₇` basin membership is invariant under one forward step (for `b ∈ {1, 5}`). -/
theorem T17Basin_step_iff {b : ℕ} (hb : T17^[3] b = b) {n : ℕ} (hn : 0 < n) :
    T17 n ∈ T17Basin b ↔ n ∈ T17Basin b := by
  constructor
  · rintro ⟨-, j, hj⟩
    exact ⟨hn, j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
  · rintro ⟨-, j, hj⟩
    cases j with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hj
      subst hj
      exact ⟨T17_pos hn, 2, by rw [← Function.iterate_succ_apply]; exact hb⟩
    | succ j =>
      rw [Function.iterate_succ_apply] at hj
      exact ⟨T17_pos hn, j, hj⟩

/-- Equation (2) of the tweet paper: `f₁₇(2n) = f₁₇(n)` and `f₁₇(3n) = f₁₇(n)` for all `n ≥ 0`. -/
theorem f17_two_mul (n : ℕ) : f17 (2 * n) = f17 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f17]
  · simp only [f17, decide_eq_decide]
    rw [← T17Basin_step_iff T17_cycles.2.1 (by omega : 0 < 2 * n), T17_two_mul]

private theorem T17_iter_two_pow_mul (s u : ℕ) : T17^[s] (2 ^ s * u) = u := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, T17_two_mul, ih]

theorem f17_three_mul (n : ℕ) : f17 (3 * n) = f17 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f17]
  · obtain ⟨s, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hu_pos : 0 < u := hu_odd.pos
    have hiter_iff : ∀ k m, 0 < m → (T17^[k] m ∈ T17Basin 5 ↔ m ∈ T17Basin 5) := by
      intro k
      induction k with
      | zero => intro m _; simp
      | succ k ih =>
        intro m hm
        rw [Function.iterate_succ_apply, ih (T17 m) (T17_pos hm),
          T17Basin_step_iff T17_cycles.2.1 hm]
    simp only [f17, decide_eq_decide]
    have h1 : 2 ^ s * u ∈ T17Basin 5 ↔ u ∈ T17Basin 5 := by
      rw [← hiter_iff s (2 ^ s * u) hn, T17_iter_two_pow_mul]
    have h2 : 3 * (2 ^ s * u) ∈ T17Basin 5 ↔ 3 * u ∈ T17Basin 5 := by
      rw [← hiter_iff s (3 * (2 ^ s * u)) (by omega)]
      have heq : 3 * (2 ^ s * u) = 2 ^ s * (3 * u) := by ring
      rw [heq, T17_iter_two_pow_mul]
    have h3u_odd : (3 * u) % 2 = 1 := by
      obtain ⟨k, rfl⟩ := hu_odd; omega
    have hT3u : T17 (3 * u) = u := by
      have := T17_odd_mul_three h3u_odd
      have hmod3 : (3 * u) % 3 = 0 := Nat.mul_mod_right 3 u
      omega
    have h3 : 3 * u ∈ T17Basin 5 ↔ u ∈ T17Basin 5 := by
      rw [← T17Basin_step_iff T17_cycles.2.1 (by omega : 0 < 3 * u), hT3u]
    rw [h2, h3, h1]

/-- **Lemma 2 of the tweet paper:** For `gcd(Q, 6) = 1` and `b, c ∈ {1, 5}`, there exist
arbitrarily large odd `z ∈ ℬ_b` with `z ≡ c [MOD Q]`. -/
theorem t17_lemma2 {Q b c : ℕ} (hQ : Nat.Coprime Q 6) (hb : b = 1 ∨ b = 5) (hc : c = 1 ∨ c = 5)
    (L : ℕ) : ∃ z : ℕ, L < z ∧ Odd z ∧ z ∈ T17Basin b ∧ z ≡ c [MOD Q] := by
  have hQpos : 0 < Q := by
    by_contra h0
    have hQ0 : Q = 0 := by omega
    subst hQ0
    simp at hQ
  have hQ3 : Nat.Coprime 3 Q := (hQ.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have hQ2 : Nat.Coprime 2 Q := (hQ.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have hQodd : Odd Q := Nat.coprime_two_left.mp hQ2
  have hb_cyc : T17^[3] b = b := by
    rcases hb with rfl | rfl
    · exact T17_cycles.1
    · exact T17_cycles.2.1
  have hb_pos : 0 < b := by rcases hb with rfl | rfl <;> omega
  have hb_odd : Odd b := by rcases hb with rfl | rfl <;> decide
  have hb_mem : b ∈ T17Basin b := ⟨hb_pos, 0, rfl⟩
  -- Left predecessor L(y) = 3 * y preserves oddness and basin
  have hL : ∀ y, Odd y → y ∈ T17Basin b → Odd (3 * y) ∧ 3 * y ∈ T17Basin b := by
    intro y hy hmem
    have h3y_odd : (3 * y) % 2 = 1 := by obtain ⟨k, rfl⟩ := hy; omega
    have hT : T17 (3 * y) = y := by
      have := T17_odd_mul_three h3y_odd
      have hmod3 : (3 * y) % 3 = 0 := Nat.mul_mod_right 3 y
      omega
    exact ⟨(by decide : Odd 3).mul hy,
      (T17Basin_step_iff hb_cyc (by have := hy.pos; omega)).mp (by rwa [hT])⟩
  have hL_pow : ∀ k y, Odd y → y ∈ T17Basin b → Odd (3 ^ k * y) ∧ 3 ^ k * y ∈ T17Basin b := by
    intro k
    induction k with
    | zero => intro y hy hm; simpa using ⟨hy, hm⟩
    | succ k ih =>
      intro y hy hm
      obtain ⟨ho, hbm⟩ := ih y hy hm
      rw [pow_succ', mul_assoc]
      exact hL _ ho hbm
  -- Right predecessor R(y) = 3 * y - 34 (for odd y ≥ 12) preserves oddness and basin
  have hR : ∀ y, 12 ≤ y → Odd y → y ∈ T17Basin b →
      Odd (3 * y - 34) ∧ 3 * y - 34 ∈ T17Basin b := by
    intro y hy12 hy hmem
    have hodd' : Odd (3 * y - 34) := by
      obtain ⟨k, rfl⟩ := hy
      refine ⟨3 * k - 16, ?_⟩
      omega
    have hmod2 : (3 * y - 34) % 2 = 1 := Nat.odd_iff.mp hodd'
    have hmod3 : (3 * y - 34) % 3 = 2 := by omega
    have hT : T17 (3 * y - 34) = y := by
      have := T17_odd_mul_three hmod2
      omega
    exact ⟨hodd', (T17Basin_step_iff hb_cyc (by omega)).mp (by rwa [hT])⟩
  -- Translation step W(y) = 3^φ * y - 34 (for y ≥ 18) strictly increases y and shifts by -34 mod Q
  set φ := Nat.totient Q
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr hQpos
  have h3φ : 3 ^ φ ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hQ3
  have h3φ_ge : 3 ≤ 3 ^ φ := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ φ := Nat.pow_le_pow_right (by norm_num) hφ_pos
  have hW : ∀ y, 18 ≤ y → Odd y → y ∈ T17Basin b →
      y < 3 ^ φ * y - 34 ∧ Odd (3 ^ φ * y - 34) ∧ 3 ^ φ * y - 34 ∈ T17Basin b ∧
      (3 ^ φ * y - 34) + 34 ≡ y [MOD Q] := by
    intro y hy18 hy hmem
    obtain ⟨ho1, hb1⟩ := hL_pow (φ - 1) y hy hmem
    have hge12 : 12 ≤ 3 ^ (φ - 1) * y := by
      have : 1 ≤ 3 ^ (φ - 1) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have heq : 3 * (3 ^ (φ - 1) * y) = 3 ^ φ * y := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hφ_pos]
    obtain ⟨ho2, hb2⟩ := hR (3 ^ (φ - 1) * y) hge12 ho1 hb1
    rw [heq] at ho2 hb2
    have h3y : 3 * y ≤ 3 ^ φ * y := Nat.mul_le_mul_right y h3φ_ge
    have hgt : y < 3 ^ φ * y - 34 := by omega
    have hadd : (3 ^ φ * y - 34) + 34 = 3 ^ φ * y := by omega
    refine ⟨hgt, ho2, hb2, ?_⟩
    rw [hadd]
    simpa using h3φ.mul_right y
  -- Iterated W: shifts by -34 * m mod Q while keeping y ≥ 18 and strictly growing
  have hW_iter : ∀ m y, 18 ≤ y → Odd y → y ∈ T17Basin b →
      ∃ z, y ≤ z ∧ Odd z ∧ z ∈ T17Basin b ∧ z + 34 * m ≡ y [MOD Q] := by
    intro m
    induction m with
    | zero =>
      intro y _ hy hmem
      exact ⟨y, le_rfl, hy, hmem, Nat.ModEq.refl y⟩
    | succ m ih =>
      intro y hy18 hy hmem
      obtain ⟨z1, hle1, ho1, hb1, hmod1⟩ := ih y hy18 hy hmem
      obtain ⟨hgt2, ho2, hb2, hmod2⟩ := hW z1 (le_trans hy18 hle1) ho1 hb1
      refine ⟨3 ^ φ * z1 - 34, by omega, ho2, hb2, ?_⟩
      have h1 : (3 ^ φ * z1 - 34) + 34 * (m + 1) = ((3 ^ φ * z1 - 34) + 34) + 34 * m := by ring
      rw [h1]
      exact (hmod2.add_right (34 * m)).trans hmod1
  -- Pick initial shift r ∈ {0, 5, 11} so 3^r * b ≡ c (mod 17)
  have hex_r : ∃ r : ℕ, 3 ^ r * b ≡ c [MOD 17] := by
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨r, hr17⟩ := hex_r
  -- Boost with 3^(h * φ) so y0 = 3^(r + h * φ) * b > max 18 L
  set h := max 18 (L + 1)
  set y0 := 3 ^ (r + h * φ) * b
  have hy0_ge : max 18 (L + 1) ≤ y0 := by
    have hpow : h < 3 ^ h := Nat.lt_pow_self (by norm_num : 1 < 3)
    have hle1 : h ≤ r + h * φ := by
      have : h * 1 ≤ h * φ := Nat.mul_le_mul_left h hφ_pos
      omega
    have hle2 : 3 ^ h ≤ 3 ^ (r + h * φ) := Nat.pow_le_pow_right (by norm_num) hle1
    have hle3 : 3 ^ (r + h * φ) ≤ y0 := Nat.le_mul_of_pos_right _ hb_pos
    omega
  obtain ⟨hy0_odd, hy0_mem⟩ := hL_pow (r + h * φ) b hb_odd hb_mem
  -- Check gcd(34, Q) divides (y0 - c) in ℤ
  have hg_dvd : (Nat.gcd 34 Q : ℤ) ∣ (y0 : ℤ) - (c : ℤ) := by
    have hg17 : Nat.gcd 34 Q ∣ 17 := by
      have hdiv34 : Nat.gcd 34 Q ∣ 2 * 17 := Nat.gcd_dvd_left 34 Q
      have hcop2 : Nat.Coprime (Nat.gcd 34 Q) 2 :=
        (Nat.coprime_two_right.mpr hQodd).coprime_dvd_left (Nat.gcd_dvd_right 34 Q)
      exact hcop2.dvd_of_dvd_mul_left hdiv34
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hg17 with h1 | h17
    · rw [h1]; simp
    · rw [h17]
      have h17Q : 17 ∣ Q := h17 ▸ Nat.gcd_dvd_right 34 Q
      have h3φ17 : 3 ^ φ ≡ 1 [MOD 17] := h3φ.of_dvd h17Q
      have hy017 : y0 ≡ c [MOD 17] := by
        have h1 : 3 ^ (h * φ) ≡ 1 [MOD 17] := by
          rw [mul_comm, pow_mul]; simpa using h3φ17.pow h
        have h2 : y0 = 3 ^ (h * φ) * (3 ^ r * b) := by
          dsimp [y0]; rw [pow_add]; ring
        rw [h2]
        have h3 : 3 ^ (h * φ) * (3 ^ r * b) ≡ 3 ^ r * b [MOD 17] := by
          simpa using h1.mul_right (3 ^ r * b)
        exact h3.trans hr17
      exact (Nat.modEq_iff_dvd.mp hy017.symm)
  -- Solve c + 34 * m ≡ y0 [MOD Q] using Bézout's identity
  obtain ⟨k, hk⟩ := hg_dvd
  have hbez : (Nat.gcd 34 Q : ℤ) = 34 * Nat.gcdA 34 Q + Q * Nat.gcdB 34 Q :=
    Nat.gcd_eq_gcd_ab 34 Q
  set mZ : ℤ := (Nat.gcdA 34 Q * k) % (Q : ℤ)
  have hmZ_nonneg : 0 ≤ mZ := Int.emod_nonneg _ (by exact_mod_cast hQpos.ne')
  set m : ℕ := mZ.toNat
  have hm_cast : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_nonneg
  have hcm_mod : c + 34 * m ≡ y0 [MOD Q] := by
    rw [Nat.modEq_iff_dvd]
    have hq_dvd_m : (Q : ℤ) ∣ (m : ℤ) - Nat.gcdA 34 Q * k := by
      rw [hm_cast]
      exact ⟨-(Nat.gcdA 34 Q * k / Q), by
        have := Int.emod_add_mul_ediv (Nat.gcdA 34 Q * k) Q
        linarith⟩
    obtain ⟨t, ht⟩ := hq_dvd_m
    refine ⟨Nat.gcdB 34 Q * k - 34 * t, ?_⟩
    push_cast
    linear_combination hk + k * hbez - 34 * ht
  obtain ⟨z, hle, hz_odd, hz_mem, hz_mod⟩ := hW_iter m y0 (le_trans (le_max_left _ _) hy0_ge)
    hy0_odd hy0_mem
  refine ⟨z, ?_, hz_odd, hz_mem, ?_⟩
  · have : L + 1 ≤ y0 := le_trans (le_max_right _ _) hy0_ge
    omega
  · exact Nat.ModEq.add_right_cancel' (34 * m) (hz_mod.trans hcm_mod.symm)

/-- **Lemma 3 of the tweet paper:** Path-lifting along any finite `T₁₇` orbit preserves
branch choices when the endpoint is shifted by an even nonnegative displacement. -/
theorem t17_lemma3 {x c : ℕ} :
    ∀ s : ℕ, T17^[s] x = c →
      ∃ A : ℕ, 0 < A ∧ ∀ y : ℕ, c ≤ y → y % 2 = c % 2 →
        T17^[s] (x + A * (y - c)) = y := by
  intro s
  induction s generalizing x with
  | zero =>
    intro h
    simp only [Function.iterate_zero, id_eq] at h
    refine ⟨1, by norm_num, fun y hy _ => ?_⟩
    simp [h]; omega
  | succ s ih =>
    intro h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨A1, hA1, hpath⟩ := ih h
    rcases Nat.mod_two_eq_zero_or_one x with heven | hodd
    · refine ⟨2 * A1, by omega, fun y hy hpar => ?_⟩
      have harg : x + 2 * A1 * (y - c) = 2 * (T17 x + A1 * (y - c)) := by
        have hmul : 2 * A1 * (y - c) = 2 * (A1 * (y - c)) := by ring
        rw [T17_even heven, hmul]; omega
      rw [Function.iterate_succ_apply, harg, T17_two_mul]
      exact hpath y hy hpar
    · refine ⟨3 * A1, by omega, fun y hy hpar => ?_⟩
      have hdy_even : (y - c) % 2 = 0 := by omega
      have harg_odd : (x + 3 * A1 * (y - c)) % 2 = 1 := by
        have h2 : (3 * A1 * (y - c)) % 2 = 0 := by
          rw [Nat.mul_mod, hdy_even]; simp
        omega
      have harg_mod3 : (x + 3 * A1 * (y - c)) % 3 = x % 3 := by
        have h3 : (3 * (A1 * (y - c))) % 3 = 0 := Nat.mul_mod_right 3 _
        rw [mul_assoc]
        omega
      have hstep : T17 (x + 3 * A1 * (y - c)) = T17 x + A1 * (y - c) := by
        have h1 := T17_odd_mul_three harg_odd
        have h2 := T17_odd_mul_three hodd
        rw [harg_mod3] at h1
        have h3 : 3 * T17 (x + 3 * A1 * (y - c)) = 3 * (T17 x + A1 * (y - c)) := by
          calc 3 * T17 (x + 3 * A1 * (y - c))
              = x + 3 * A1 * (y - c) + 17 * (x % 3) := h1
            _ = (x + 17 * (x % 3)) + 3 * (A1 * (y - c)) := by ring
            _ = 3 * T17 x + 3 * (A1 * (y - c)) := by rw [← h2]
            _ = 3 * (T17 x + A1 * (y - c)) := by ring
        omega
      rw [Function.iterate_succ_apply, hstep]
      exact hpath y hy hpar

/-- Reverse lap around the `1`-cycle or `5`-cycle multiplies displacement by `18`. -/
private theorem t17_cycle_lap {c : ℕ} (hc : c = 1 ∨ c = 5) {z : ℕ} (hz : c ≤ z) (hodd : Odd z) :
    T17^[3] (c + 18 * (z - c)) = z := by
  obtain ⟨k, hk⟩ : ∃ k, z = c + 2 * k := ⟨(z - c) / 2, by
    obtain ⟨m, rfl⟩ := hodd; rcases hc with rfl | rfl <;> omega⟩
  subst hk
  have hsub : c + 2 * k - c = 2 * k := by omega
  rw [hsub]
  rcases hc with rfl | rfl
  · have h1 : T17 (1 + 18 * (2 * k)) = 12 * k + 6 := by
      have := T17_odd_mul_three (n := 1 + 18 * (2 * k)) (by omega)
      have hmod : (1 + 18 * (2 * k)) % 3 = 1 := by omega
      omega
    have h2 : T17 (12 * k + 6) = 6 * k + 3 := by rw [T17_even (by omega)]; omega
    have h3 : T17 (6 * k + 3) = 1 + 2 * k := by
      have := T17_odd_mul_three (n := 6 * k + 3) (by omega)
      have hmod : (6 * k + 3) % 3 = 0 := by omega
      omega
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2, h3]
  · have h1 : T17 (5 + 18 * (2 * k)) = 12 * k + 13 := by
      have := T17_odd_mul_three (n := 5 + 18 * (2 * k)) (by omega)
      have hmod : (5 + 18 * (2 * k)) % 3 = 2 := by omega
      omega
    have h2 : T17 (12 * k + 13) = 4 * k + 10 := by
      have := T17_odd_mul_three (n := 12 * k + 13) (by omega)
      have hmod : (12 * k + 13) % 3 = 1 := by omega
      omega
    have h3 : T17 (4 * k + 10) = 5 + 2 * k := by rw [T17_even (by omega)]; omega
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2, h3]

private theorem t17_cycle_laps {c : ℕ} (hc : c = 1 ∨ c = 5) (t : ℕ) {z : ℕ}
    (hz : c ≤ z) (hodd : Odd z) :
    T17^[3 * t] (c + 18 ^ t * (z - c)) = z := by
  induction t generalizing z with
  | zero => simp; omega
  | succ t ih =>
    set z1 := c + 18 * (z - c)
    have hz1_ge : c ≤ z1 := by omega
    have hz1_odd : Odd z1 := by
      rcases hc with rfl | rfl
      · exact ⟨9 * (z - 1), by dsimp [z1]; ring⟩
      · exact ⟨2 + 9 * (z - 5), by dsimp [z1]; ring⟩
    have h1 : T17^[3 * t] (c + 18 ^ t * (z1 - c)) = z1 := ih hz1_ge hz1_odd
    have harg : c + 18 ^ (t + 1) * (z - c) = c + 18 ^ t * (z1 - c) := by
      dsimp [z1]; rw [Nat.add_sub_cancel_left, pow_succ]; ring
    rw [harg, show 3 * (t + 1) = 3 + 3 * t by ring, Function.iterate_add_apply, h1]
    exact t17_cycle_lap hc hz hodd

/-- **Theorem 4 of the tweet paper:** If `M ≥ 1`, `x > 0`, and `17 ∤ x`, then the residue
class `x mod M` contains arbitrarily large members of both `ℬ₁` and `ℬ₅`. -/
theorem t17_theorem4 {M x b : ℕ} (hM : 0 < M) (hx : 0 < x) (h17 : ¬ 17 ∣ x)
    (hb : b = 1 ∨ b = 5) (L : ℕ) :
    ∃ n : ℕ, L < n ∧ n ∈ T17Basin b ∧ n ≡ x [MOD M] := by
  -- Follow x to its cycle representative c ∈ {1, 5}
  have hex_c : ∃ c s : ℕ, (c = 1 ∨ c = 5) ∧ T17^[s] x = c := by
    rcases T17_coprime17_hits_1_or_5 hx h17 with ⟨-, s, hs⟩ | ⟨-, s, hs⟩
    · exact ⟨1, s, Or.inl rfl, hs⟩
    · exact ⟨5, s, Or.inr rfl, hs⟩
  obtain ⟨c, s, hc, hxs⟩ := hex_c
  -- Factor M = 2^u * 3^v * Q with gcd(Q, 6) = 1
  obtain ⟨u, M1, hM1_odd, hMu⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  obtain ⟨v, Q, hQ3, hMv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM1_odd.pos.ne' 3 (by norm_num)
  have hQodd : Odd Q := by
    rw [hMv] at hM1_odd
    exact (Nat.odd_mul.mp hM1_odd).2
  have hQ6 : Nat.Coprime Q 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact (Nat.coprime_two_right.mpr hQodd).mul_right
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hQ3).symm
  have hM_eq : M = (2 ^ u * 3 ^ v) * Q := by rw [hMu, hMv]; ring
  -- Apply Lemma 2 to find large odd z ∈ ℬ_b with z ≡ c [MOD Q]
  obtain ⟨z, hzL, hz_odd, hz_mem, hz_modQ⟩ := t17_lemma2 hQ6 hb hc (L + c)
  have hzc : c ≤ z := by omega
  set t := max u v
  set y := c + 18 ^ t * (z - c)
  have hy_ge : c ≤ y := by omega
  have hy_odd : Odd y := by
    have hdiff_even : Even (z - c) := by
      obtain ⟨k, hk⟩ := hz_odd
      rcases hc with rfl | rfl
      · exact ⟨k, by omega⟩
      · exact ⟨k - 2, by omega⟩
    have hmul_even : Even (18 ^ t * (z - c)) := hdiff_even.mul_left (18 ^ t)
    have hc_odd : Odd c := by rcases hc with rfl | rfl <;> decide
    exact hc_odd.add_even hmul_even
  have hy_par : y % 2 = c % 2 := by
    have h1 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    rcases hc with rfl | rfl <;> omega
  have hy_mem : y ∈ T17Basin b := by
    obtain ⟨-, j, hj⟩ := hz_mem
    refine ⟨by rcases hc with rfl | rfl <;> omega, j + 3 * t, ?_⟩
    rw [Function.iterate_add_apply, t17_cycle_laps hc t hzc hz_odd, hj]
  -- Show M ∣ (y - c)
  have hM_dvd : M ∣ (y - c) := by
    rw [show y - c = 18 ^ t * (z - c) by dsimp [y]; omega, hM_eq]
    have h23 : 2 ^ u * 3 ^ v ∣ 18 ^ t := by
      have h18 : 18 ^ t = 2 ^ t * 3 ^ (2 * t) := by
        rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num, mul_pow, ← pow_mul]
      rw [h18]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left u v))
        (Nat.pow_dvd_pow 3 (by omega : v ≤ 2 * t))
    have hQdvd : Q ∣ (z - c) := by
      have := Nat.modEq_iff_dvd.mp hz_modQ.symm
      exact_mod_cast (by
        have hsub : ((z - c : ℕ) : ℤ) = (z : ℤ) - (c : ℤ) := Int.ofNat_sub hzc
        rwa [← hsub] at this : (Q : ℤ) ∣ ((z - c : ℕ) : ℤ))
    exact mul_dvd_mul h23 hQdvd
  -- Lift along the path from x to c via Lemma 3
  obtain ⟨A, hA, hlift⟩ := t17_lemma3 s hxs
  set n := x + A * (y - c)
  have hn_pos : 0 < n := by omega
  have hn_gt : L < n := by
    have h18pos : 1 ≤ 18 ^ t := Nat.one_le_pow t 18 (by norm_num)
    have hdiff_gt : L < z - c := by omega
    have hyc_ge : z - c ≤ y - c := by
      have : z - c ≤ 18 ^ t * (z - c) := Nat.le_mul_of_pos_left _ h18pos
      dsimp [y]; omega
    have hA_ge : y - c ≤ A * (y - c) := Nat.le_mul_of_pos_left _ hA
    dsimp [n]; omega
  have hn_mem : n ∈ T17Basin b := by
    obtain ⟨-, j, hj⟩ := hy_mem
    refine ⟨hn_pos, j + s, ?_⟩
    rw [Function.iterate_add_apply, hlift y hy_ge hy_par, hj]
  have hn_mod : n ≡ x [MOD M] := by
    obtain ⟨q, hq⟩ := hM_dvd
    have : n = x + M * (A * q) := by dsimp [n]; rw [hq]; ring
    rw [this]
    simp [Nat.ModEq]
  exact ⟨n, hn_gt, hn_mem, hn_mod⟩

/-- **Corollary 5 of the tweet paper:** No progression `D * n + r` containing a positive integer
coprime to `17` makes `n ↦ f₁₇ (D * n + r)` ultimately periodic. -/
theorem t17_corollary5 {D r : ℕ} (hD : 0 < D)
    (hcop : ∃ n0 : ℕ, 0 < D * n0 + r ∧ ¬ 17 ∣ (D * n0 + r)) :
    ¬ UltimatelyPeriodic (fun n => f17 (D * n + r)) := by
  intro hper
  obtain ⟨x0, M, hx0, hM, h17, hconst⟩ :=
    const_on_prog_of_ultimatelyPeriodic_coprime hD hper hcop
  obtain ⟨n1, hn1_gt, hn1_mem, hn1_mod⟩ := t17_theorem4 hM hx0 h17 (Or.inl rfl) x0
  obtain ⟨n5, hn5_gt, hn5_mem, hn5_mod⟩ := t17_theorem4 hM hx0 h17 (Or.inr rfl) x0
  have hval : ∀ n, x0 < n → n ≡ x0 [MOD M] → f17 n = f17 x0 := by
    intro n hgt hmod
    have hdvd : M ∣ (n - x0) := by
      have := Nat.modEq_iff_dvd.mp hmod.symm
      exact_mod_cast (by
        have hsub : ((n - x0 : ℕ) : ℤ) = (n : ℤ) - (x0 : ℤ) := Int.ofNat_sub (le_of_lt hgt)
        rwa [← hsub] at this : (M : ℤ) ∣ ((n - x0 : ℕ) : ℤ))
    obtain ⟨j, hj⟩ := hdvd
    have heq : n = x0 + j * M := by rw [mul_comm, ← hj]; omega
    rw [heq]
    exact hconst j
  have hf1 : f17 n1 = false := by
    simp only [f17, decide_eq_false_iff_not]
    exact Set.disjoint_left.mp T17Basin_1_5_disjoint hn1_mem
  have hf5 : f17 n5 = true := by
    simp only [f17, decide_eq_true_eq]
    exact hn5_mem
  have heq1 := hval n1 hn1_gt hn1_mod
  have heq5 := hval n5 hn5_gt hn5_mod
  rw [hf1] at heq1
  rw [hf5] at heq5
  exact Bool.false_ne_true (heq1.trans heq5.symm)

/-- **Theorem 1 of the tweet paper (all integer bases `k ≥ 2`):**
For every integer base `k ≥ 2`, assuming `CobhamTheorem 2 k` (when `k` is not a power of `2`)
or `CobhamTheorem 3 2` (when `k` is a power of `2`), `f₁₇` is NOT `k`-automatic. -/
theorem t17_not_kAutomatic {k : ℕ} (hk : 2 ≤ k)
    (hcob2 : MultIndep 2 k → CobhamTheorem 2 k)
    (hcob32 : CobhamTheorem 3 2) :
    ¬ IsKAutomatic k f17 := by
  intro hauto
  by_cases hpow : ∃ m : ℕ, k = 2 ^ m
  · obtain ⟨m, rfl⟩ := hpow
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega
    have h2 : IsKAutomatic 2 f17 := isKAutomatic_of_pow (by norm_num) hm hauto
    obtain ⟨a, r, -, hper, hcop⟩ :=
      dilation_invariance_periodic_section multIndep_three_two hcob32
        (by decide : Nat.Prime 17) (by decide) h2 f17_three_mul
    exact t17_corollary5 (by positivity) hcop hper
  · have hind : MultIndep 2 k := (multIndep_two_iff hk).mpr hpow
    obtain ⟨a, r, -, hper, hcop⟩ :=
      dilation_invariance_periodic_section hind (hcob2 hind)
        (by decide : Nat.Prime 17) (by decide) hauto f17_two_mul
    exact t17_corollary5 (Nat.pow_pos (by omega)) hcop hper

/-! ## Section 3: Real `Collatz.Conjecture` (`3n + 1`) — ALL Integer Bases `k ≥ 2`! -/

/-- The root basin `Basin(1)` of the frozen Collatz map `Collatz.step`. -/
def collatzBasin1 : Set ℕ :=
  {n | 0 < n ∧ ∃ k : ℕ, Collatz.iter k n = 1}

/-- Boolean indicator of `Basin(1)` on `ℕ` (maps `0 ↦ false`). -/
noncomputable def collatzInd (n : ℕ) : Bool :=
  decide (n ∈ collatzBasin1)

private theorem collatz_iter_eq_iterate (k n : ℕ) : Collatz.iter k n = Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Collatz.iter, Function.iterate_succ_apply, ih]

private theorem collatz_step_two_mul (n : ℕ) : Collatz.step (2 * n) = n := by
  simp [Collatz.step]

private theorem collatz_step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split_ifs <;> omega

private theorem collatzBasin1_step_iff {n : ℕ} (hn : 0 < n) :
    Collatz.step n ∈ collatzBasin1 ↔ n ∈ collatzBasin1 := by
  constructor
  · rintro ⟨-, k, hk⟩
    exact ⟨hn, k + 1, hk⟩
  · rintro ⟨-, k, hk⟩
    cases k with
    | zero =>
      simp only [Collatz.iter] at hk
      subst hk
      exact ⟨by decide, 2, by decide⟩
    | succ k =>
      exact ⟨collatz_step_pos hn, k, hk⟩

private theorem collatzBasin1_iter_iff {k n : ℕ} (hn : 0 < n) :
    Collatz.step^[k] n ∈ collatzBasin1 ↔ n ∈ collatzBasin1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (collatz_step_pos hn), collatzBasin1_step_iff hn]

/-- Exact `2`-dilation invariance of the real Collatz basin indicator for all `n ≥ 0`. -/
theorem collatzInd_two_mul (n : ℕ) : collatzInd (2 * n) = collatzInd n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [collatzInd]
  · simp only [collatzInd, decide_eq_decide]
    rw [← collatzBasin1_step_iff (by omega : 0 < 2 * n), collatz_step_two_mul]

/-- Exact Mersenne trajectory identity for `3n + 1`:
`Collatz.step^[2 * a] (2^a * m - 1) = 3^a * m - 1` for all `a ≥ 0`, `m ≥ 1`. -/
theorem collatz_mersenne_iter (a : ℕ) :
    ∀ m : ℕ, 1 ≤ m → Collatz.step^[2 * a] (2 ^ a * m - 1) = 3 ^ a * m - 1 := by
  induction a with
  | zero => intro m _; simp
  | succ a ih =>
    intro m hm
    have hpow : 1 ≤ 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (by norm_num)) hm
    have hodd : (2 ^ (a + 1) * m - 1) % 2 = 1 := by
      rw [pow_succ', mul_assoc]; omega
    have h1 : Collatz.step (2 ^ (a + 1) * m - 1) = 2 * (3 * (2 ^ a * m) - 1) := by
      have hne : (2 ^ (a + 1) * m - 1) % 2 ≠ 0 := by omega
      simp only [Collatz.step, hne, ↓reduceIte]
      rw [pow_succ', mul_assoc]
      omega
    have h2 : Collatz.step (2 * (3 * (2 ^ a * m) - 1)) = 2 ^ a * (3 * m) - 1 := by
      rw [collatz_step_two_mul]
      congr 1; ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2]
    have h3 := ih (3 * m) (by omega)
    rw [h3]
    congr 1; rw [pow_succ']; ring

/-- Exact `2^a ↔ 3^a` indicator identity on the all-odd Mersenne branch of `3n + 1`. -/
theorem collatz_mersenne_ind {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    collatzInd (2 ^ a * n + (2 ^ a - 1)) = collatzInd (3 ^ a * (n + 1) - 1) := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have harg : 2 ^ a * n + (2 ^ a - 1) = 2 ^ a * (n + 1) - 1 := by
    rw [Nat.mul_add, mul_one]; omega
  rw [harg]
  have hpos : 0 < 2 ^ a * (n + 1) - 1 := by
    have : 2 ≤ 2 ^ a * (n + 1) := le_trans h2a (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    omega
  simp only [collatzInd, decide_eq_decide]
  rw [← collatzBasin1_iter_iff (k := 2 * a) hpos, collatz_mersenne_iter a (n + 1) (Nat.succ_pos n)]

/-- **Cobham-free base-2 reduction for `3n + 1`:**
If `collatzInd` is `2`-automatic, then some `2`-automatic shifted Mersenne section
`g(m) = collatzInd (3^a * m - 1)` (`g(0) = false`) is **exact `3^d`-dilation invariant**
(`d ≥ 1`) and hence **simultaneously `2`-automatic and `3`-automatic** on a `2`-section! -/
theorem collatz_twoAutomatic_implies_bi_automatic (hauto : IsKAutomatic 2 collatzInd) :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      let g : ℕ → Bool := shiftWith false (fun n => collatzInd (3 ^ a * (n + 1) - 1))
      IsKAutomatic 2 g ∧ (∀ m : ℕ, g (3 ^ d * m) = g m) ∧
      ∃ c r : ℕ, r < 2 ^ c ∧
        IsKAutomatic 3 (fun n => g (2 ^ c * n + r)) ∧
        IsKAutomatic 2 (fun n => g (2 ^ c * n + r)) := by
  let f : ℕ → (ℕ → Bool) := fun a n => collatzInd (2 ^ (a + 1) * n + (2 ^ (a + 1) - 1))
  have hf_mem : ∀ a : ℕ, f a ∈ kKernel 2 collatzInd := by
    intro a
    have h2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨a + 1, 2 ^ (a + 1) - 1, by omega, rfl⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hsub : Set.range f ⊆ kKernel 2 collatzInd := by
      rintro _ ⟨a, rfl⟩; exact hf_mem a
    exact hinf (hauto.subset hsub)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨a0, b0, hfab, hne⟩ := hnot_inj
  have hab : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧
      (fun n => collatzInd (2 ^ a * n + (2 ^ a - 1))) =
      (fun n => collatzInd (2 ^ b * n + (2 ^ b - 1))) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a0 + 1, b0 + 1, by omega, by omega, hfab⟩
    · exact ⟨b0 + 1, a0 + 1, by omega, by omega, hfab.symm⟩
  obtain ⟨a, b, ha1, hlt, heq⟩ := hab
  have heq3 : ∀ n : ℕ, collatzInd (3 ^ a * (n + 1) - 1) = collatzInd (3 ^ b * (n + 1) - 1) := by
    intro n
    have h1 := congrFun heq n
    rw [collatz_mersenne_ind ha1 n, collatz_mersenne_ind (by omega) n] at h1
    exact h1
  set d := b - a
  have hd : 1 ≤ d := by omega
  let g : ℕ → Bool := shiftWith false (fun n => collatzInd (3 ^ a * (n + 1) - 1))
  have hfa_auto : IsKAutomatic 2 (fun n => collatzInd (3 ^ a * (n + 1) - 1)) := by
    have hfn_eq : (fun n => collatzInd (3 ^ a * (n + 1) - 1)) =
        (fun n => collatzInd (2 ^ a * n + (2 ^ a - 1))) := by
      ext n; exact (collatz_mersenne_ind ha1 n).symm
    rw [hfn_eq]
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    exact isKAutomatic_of_mem_kKernel hauto ⟨a, 2 ^ a - 1, by omega, rfl⟩
  have hg_auto : IsKAutomatic 2 g := isKAutomatic_shiftWith (by norm_num) false hfa_auto
  have hgdil : ∀ m : ℕ, g (3 ^ d * m) = g m := by
    intro m
    cases m with
    | zero => simp [g, shiftWith]
    | succ n =>
      have hpos : 1 ≤ 3 ^ d * (n + 1) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.succ_pos n)
      obtain ⟨m', hm'⟩ : ∃ m', 3 ^ d * (n + 1) = m' + 1 := ⟨3 ^ d * (n + 1) - 1, by omega⟩
      simp only [g, hm', shiftWith]
      have harg : 3 ^ a * (m' + 1) = 3 ^ b * (n + 1) := by
        rw [← hm', ← mul_assoc, ← pow_add, show a + d = b by omega]
      rw [harg]
      exact (heq3 n).symm
  have h3d : 2 ≤ 3 ^ d := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨c, r, hr, h3d_auto, h2_auto, -⟩ :=
    dilation_invariance_bi_automatic h3d (by norm_num : 2 ≤ 2)
      (by decide : Nat.Prime 2) (by
        intro h2dvd
        have : 2 ∣ 3 := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2dvd
        omega) hg_auto hgdil
  exact ⟨a, d, ha1, hd, hg_auto, hgdil, c, r, hr, isKAutomatic_of_pow (by norm_num) hd h3d_auto,
    h2_auto⟩

/-- Helper: if `collatzInd` is constant on an arithmetic progression `x0 + j * M` (`M > 0`),
then `Collatz.Conjecture` holds! (Uses Wave 10B's `backward_tree_meets_every_class` and
`bad_meets_every_class`.) -/
theorem conjecture_of_const_on_prog {x0 M : ℕ} (hM : 0 < M)
    (hconst : ∀ j : ℕ, collatzInd (x0 + j * M) = collatzInd x0) :
    Collatz.Conjecture := by
  have hval : ∀ n : ℕ, x0 < n → n ≡ x0 [MOD M] → collatzInd n = collatzInd x0 := by
    intro n hgt hmod
    have hdvd : M ∣ (n - x0) := by
      have := Nat.modEq_iff_dvd.mp hmod.symm
      exact_mod_cast (by
        have hsub : ((n - x0 : ℕ) : ℤ) = (n : ℤ) - (x0 : ℤ) := Int.ofNat_sub (le_of_lt hgt)
        rwa [← hsub] at this : (M : ℤ) ∣ ((n - x0 : ℕ) : ℤ))
    obtain ⟨j, hj⟩ := hdvd
    have heq : n = x0 + j * M := by rw [mul_comm, ← hj]; omega
    rw [heq]
    exact hconst j
  cases hx : collatzInd x0 with
  | false =>
    exfalso
    obtain ⟨n, k, hgt, hmod, hk⟩ :=
      Collatz.Wave10.Irreducibility.backward_tree_meets_every_class (t := 1) (by norm_num)
        (by decide) hM x0 x0
    have htrue : collatzInd n = true := by
      simp only [collatzInd, decide_eq_true_eq]
      exact ⟨by omega, k, hk⟩
    have h1 := hval n hgt hmod
    rw [htrue, hx] at h1
    exact Bool.false_ne_true h1.symm
  | true =>
    by_contra fail
    obtain ⟨n, hgt, hmod, hbad⟩ :=
      Collatz.Wave10.ShellDecay.bad_meets_every_class fail hM x0 x0
    have hfalse : collatzInd n = false := by
      simp only [collatzInd, decide_eq_false_iff_not]
      intro ⟨_, k, hk⟩
      have hbad' := (Collatz.Wave10.ShellDecay.bad_iff (n := n)).mp hbad
      exact hbad'.2 k hk
    have h1 := hval n hgt hmod
    rw [hfalse, hx] at h1
    exact Bool.false_ne_true h1

/-- Forward direction: `Collatz.Conjecture` implies `collatzInd` is `k`-automatic for every `k ≥ 1`. -/
theorem isKAutomatic_collatzInd_of_conjecture {k : ℕ} (hk : 1 ≤ k) (hconj : Collatz.Conjecture) :
    IsKAutomatic k collatzInd := by
  have heq : collatzInd = fun n : ℕ => decide (0 < n) := by
    ext n
    by_cases hn : 0 < n
    · simp [collatzInd, collatzBasin1, hn, hconj n hn]
    · simp [collatzInd, collatzBasin1, hn]
  rw [heq]
  exact isKAutomatic_pos_indicator k hk

/-- **Pillar 2A (Non-power-of-2 bases):**
For EVERY integer base `k ≥ 2` that is not a power of `2`, assuming `CobhamTheorem 2 k`:
`Collatz.Conjecture ↔ IsKAutomatic k collatzInd`. -/
theorem conjecture_iff_kAutomatic_non_pow_two {k : ℕ} (hk : 2 ≤ k)
    (hnotpow : ¬ ∃ m : ℕ, k = 2 ^ m) (hcob : CobhamTheorem 2 k) :
    Collatz.Conjecture ↔ IsKAutomatic k collatzInd := by
  constructor
  · exact isKAutomatic_collatzInd_of_conjecture (by omega)
  · intro hauto
    have hind : MultIndep 2 k := (multIndep_two_iff hk).mpr hnotpow
    obtain ⟨a, r, -, hper⟩ :=
      dilation_invariance_periodic_section_unrestricted hind hcob hauto collatzInd_two_mul
    obtain ⟨x0, M, hM, hconst⟩ :=
      const_on_prog_of_ultimatelyPeriodic (Nat.pow_pos (by omega : 0 < k)) hper
    exact conjecture_of_const_on_prog hM hconst

/-- **Pillar 3A (CLOSING THE BASE-2 GAP for `3n + 1`!):**
Assuming `CobhamTheorem 3 2`: `Collatz.Conjecture ↔ IsKAutomatic 2 collatzInd`! -/
theorem conjecture_iff_twoAutomatic (hcob32 : CobhamTheorem 3 2) :
    Collatz.Conjecture ↔ IsKAutomatic 2 collatzInd := by
  constructor
  · exact isKAutomatic_collatzInd_of_conjecture (by norm_num)
  · intro hauto
    obtain ⟨a, d, ha1, hd, _, _, c, r, -, h3_auto, h2_auto⟩ :=
      collatz_twoAutomatic_implies_bi_automatic hauto
    set g : ℕ → Bool := shiftWith false (fun n => collatzInd (3 ^ a * (n + 1) - 1))
    have hper : UltimatelyPeriodic (fun n => g (2 ^ c * n + r)) :=
      hcob32 multIndep_three_two _ h3_auto h2_auto
    obtain ⟨N, P, hP, hstep⟩ := hper
    set N1 := max N 1
    have hge1 : 1 ≤ 2 ^ c * N1 + r := by
      have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
      have : 1 ≤ N1 := le_max_right N 1
      nlinarith
    have hconst_g : ∀ j : ℕ, g (2 ^ c * (N1 + j * P) + r) = g (2 ^ c * N1 + r) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : N ≤ N1 + j * P := le_trans (le_max_left N 1) (Nat.le_add_right N1 _)
        have h2 := hstep (N1 + j * P) h1
        dsimp only at h2
        rw [show N1 + (j + 1) * P = N1 + j * P + P by ring, h2, ih]
    have hg_eq : ∀ m : ℕ, 1 ≤ m → g m = collatzInd (3 ^ a * m - 1) := by
      intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rfl
    set x0 := 3 ^ a * (2 ^ c * N1 + r) - 1
    set M := 3 ^ a * (2 ^ c * P)
    have hM : 0 < M := Nat.mul_pos (Nat.pow_pos (by norm_num))
      (Nat.mul_pos (Nat.pow_pos (by norm_num)) hP)
    refine conjecture_of_const_on_prog (x0 := x0) hM (fun j => ?_)
    have harg : x0 + j * M = 3 ^ a * (2 ^ c * (N1 + j * P) + r) - 1 := by
      have hpos0 : 1 ≤ 3 ^ a * (2 ^ c * N1 + r) :=
        Nat.mul_pos (Nat.pow_pos (by norm_num)) hge1
      dsimp [x0, M]
      have hmul : 3 ^ a * (2 ^ c * (N1 + j * P) + r) =
          3 ^ a * (2 ^ c * N1 + r) + j * (3 ^ a * (2 ^ c * P)) := by ring
      omega
    have hge_j : 1 ≤ 2 ^ c * (N1 + j * P) + r := by
      have : 2 ^ c * N1 + r ≤ 2 ^ c * (N1 + j * P) + r :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right N1 _)) r
      omega
    rw [harg, ← hg_eq _ hge_j, hconst_g j, hg_eq _ hge1]

/-- **ALL INTEGER BASES `k ≥ 2`:**
For EVERY integer base `k ≥ 2` (including `k = 2, 4, 8, ...`!), assuming `CobhamTheorem 2 k`
(when `k` is not a power of `2`) and `CobhamTheorem 3 2` (when `k` is a power of `2`):
`Collatz.Conjecture ↔ IsKAutomatic k collatzInd`. -/
theorem conjecture_iff_kAutomatic_all_bases {k : ℕ} (hk : 2 ≤ k)
    (hcob2 : MultIndep 2 k → CobhamTheorem 2 k)
    (hcob32 : CobhamTheorem 3 2) :
    Collatz.Conjecture ↔ IsKAutomatic k collatzInd := by
  by_cases hpow : ∃ m : ℕ, k = 2 ^ m
  · obtain ⟨m, rfl⟩ := hpow
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega
    constructor
    · exact isKAutomatic_collatzInd_of_conjecture (by omega)
    · intro hauto
      exact (conjecture_iff_twoAutomatic hcob32).mpr (isKAutomatic_of_pow (by norm_num) hm hauto)
  · exact conjecture_iff_kAutomatic_non_pow_two hk hpow (hcob2 ((multIndep_two_iff hk).mpr hpow))

/-! ## Section 4: Real `3n - 1` (`minusControl`) — ALL Integer Bases `k ≥ 2`! -/

open Collatz.Wave1.AdversarialBarriers (minusControl)
open Collatz.Wave12.SignSensitive (minusBasin minus_basin_class_growth
  minus_five_and_seventeen_class_growth)

/-- Boolean indicator of `minusBasin t` on `ℕ`. -/
noncomputable def minusInd (t n : ℕ) : Bool :=
  decide (n ∈ minusBasin t)

private theorem minus_step_two_mul (n : ℕ) : minusControl (2 * n) = n := by
  simp [minusControl]

private theorem minus_step_pos {n : ℕ} (hn : 0 < n) : 0 < minusControl n := by
  unfold minusControl
  split_ifs <;> omega

private theorem minus_cycles_1_5_17 :
    minusControl^[2] 1 = 1 ∧ minusControl^[5] 5 = 5 ∧ minusControl^[18] 17 = 17 := by
  decide

private theorem minusBasin_step_iff {t p : ℕ} (hp : 0 < p) (hcyc : minusControl^[p] t = t)
    {n : ℕ} (hn : 0 < n) :
    minusControl n ∈ minusBasin t ↔ n ∈ minusBasin t := by
  constructor
  · rintro ⟨-, k, hk⟩
    exact ⟨hn, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨-, k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      refine ⟨minus_step_pos hn, p - 1, ?_⟩
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      exact hcyc
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨minus_step_pos hn, k, hk⟩

private theorem minusBasin_iter_iff {t p : ℕ} (hp : 0 < p) (hcyc : minusControl^[p] t = t)
    {k n : ℕ} (hn : 0 < n) :
    minusControl^[k] n ∈ minusBasin t ↔ n ∈ minusBasin t := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (minus_step_pos hn), minusBasin_step_iff hp hcyc hn]

/-- Exact `2`-dilation invariance for every periodic target `t` of `3n - 1`. -/
theorem minusInd_two_mul {t p : ℕ} (hp : 0 < p) (hcyc : minusControl^[p] t = t) (n : ℕ) :
    minusInd t (2 * n) = minusInd t n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [minusInd, minusBasin]
  · simp only [minusInd, decide_eq_decide]
    rw [← minusBasin_step_iff hp hcyc (by omega : 0 < 2 * n), minus_step_two_mul]

/-- Exact all-odd trajectory identity for `3n - 1`:
`minusControl^[2 * a] (2^a * n + 1) = 3^a * n + 1` for all `a, n ≥ 0`. -/
theorem minus_odd_iter (a : ℕ) :
    ∀ n : ℕ, minusControl^[2 * a] (2 ^ a * n + 1) = 3 ^ a * n + 1 := by
  induction a with
  | zero => intro n; simp
  | succ a ih =>
    intro n
    have hodd : (2 ^ (a + 1) * n + 1) % 2 = 1 := by
      rw [pow_succ', mul_assoc]; omega
    have h1 : minusControl (2 ^ (a + 1) * n + 1) = 2 * (3 * (2 ^ a * n) + 1) := by
      have hne : (2 ^ (a + 1) * n + 1) % 2 ≠ 0 := by omega
      simp only [minusControl, hne, ↓reduceIte]
      rw [pow_succ', mul_assoc]
      omega
    have h2 : minusControl (2 * (3 * (2 ^ a * n) + 1)) = 2 ^ a * (3 * n) + 1 := by
      rw [minus_step_two_mul]
      ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2]
    rw [ih (3 * n)]
    rw [pow_succ']; ring

/-- Exact `2^a ↔ 3^a` indicator identity on `2^a * n + 1` for `3n - 1`. -/
theorem minus_odd_ind {t p : ℕ} (hp : 0 < p) (hcyc : minusControl^[p] t = t) (a n : ℕ) :
    minusInd t (2 ^ a * n + 1) = minusInd t (3 ^ a * n + 1) := by
  simp only [minusInd, decide_eq_decide]
  rw [← minusBasin_iter_iff hp hcyc (k := 2 * a) (by omega), minus_odd_iter a n]

/-- **Cobham-free base-2 reduction for `3n - 1`:**
If `minusInd t` is `2`-automatic (for a periodic target `t`), then some `2`-section
`g(n) = minusInd t (3^a * n + 1)` (`a ≥ 1`) is **exact `3^d`-dilation invariant** (`d ≥ 1`)
and yields a `2`-section that is **simultaneously `2`-automatic and `3`-automatic**! -/
theorem minus_twoAutomatic_implies_bi_automatic {t p : ℕ} (hp : 0 < p)
    (hcyc : minusControl^[p] t = t) (hauto : IsKAutomatic 2 (minusInd t)) :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      let g : ℕ → Bool := fun n => minusInd t (3 ^ a * n + 1)
      IsKAutomatic 2 g ∧ (∀ n : ℕ, g (3 ^ d * n) = g n) ∧
      ∃ c r : ℕ, r < 2 ^ c ∧
        IsKAutomatic 3 (fun n => g (2 ^ c * n + r)) ∧
        IsKAutomatic 2 (fun n => g (2 ^ c * n + r)) := by
  let f : ℕ → (ℕ → Bool) := fun a n => minusInd t (2 ^ (a + 1) * n + 1)
  have hf_mem : ∀ a : ℕ, f a ∈ kKernel 2 (minusInd t) := by
    intro a
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨a + 1, 1, by omega, rfl⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hsub : Set.range f ⊆ kKernel 2 (minusInd t) := by
      rintro _ ⟨a, rfl⟩; exact hf_mem a
    exact hinf (hauto.subset hsub)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨a0, b0, hfab, hne⟩ := hnot_inj
  have hab : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧
      (fun n => minusInd t (2 ^ a * n + 1)) = (fun n => minusInd t (2 ^ b * n + 1)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a0 + 1, b0 + 1, by omega, by omega, hfab⟩
    · exact ⟨b0 + 1, a0 + 1, by omega, by omega, hfab.symm⟩
  obtain ⟨a, b, ha1, hlt, heq⟩ := hab
  set d := b - a
  have hd : 1 ≤ d := by omega
  let g : ℕ → Bool := fun n => minusInd t (3 ^ a * n + 1)
  have hg_eq2 : g = fun n => minusInd t (2 ^ a * n + 1) := by
    ext n; exact (minus_odd_ind hp hcyc a n).symm
  have hg_auto : IsKAutomatic 2 g := by
    rw [hg_eq2]
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    exact isKAutomatic_of_mem_kKernel hauto ⟨a, 1, by omega, rfl⟩
  have hgdil : ∀ n : ℕ, g (3 ^ d * n) = g n := by
    intro n
    have h1 := congrFun heq n
    rw [minus_odd_ind hp hcyc a n, minus_odd_ind hp hcyc b n] at h1
    dsimp only [g]
    rw [← mul_assoc, ← pow_add, show a + d = b by omega]
    exact h1.symm
  have h3d : 2 ≤ 3 ^ d := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨c, r, hr, h3d_auto, h2_auto, -⟩ :=
    dilation_invariance_bi_automatic h3d (by norm_num : 2 ≤ 2)
      (by decide : Nat.Prime 2) (by
        intro h2dvd
        have : 2 ∣ 3 := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2dvd
        omega) hg_auto hgdil
  exact ⟨a, d, ha1, hd, hg_auto, hgdil, c, r, hr, isKAutomatic_of_pow (by norm_num) hd h3d_auto,
    h2_auto⟩

/-- From Wave 12B's `minus_basin_class_growth`: every basin `minusBasin a` (`a > 0`, `3 ∤ a`)
meets every residue class `c mod M` above every bound `L`. -/
theorem minusBasin_meets_every_class {a : ℕ} (ha0 : 0 < a) (ha3 : a % 3 ≠ 0)
    {M : ℕ} (hM : 0 < M) (c L : ℕ) :
    ∃ n : ℕ, L < n ∧ n ∈ minusBasin a ∧ n ≡ c [MOD M] := by
  obtain ⟨κ, hκ, Y0, hlow⟩ := minus_basin_class_growth ha0 ha3 hM c
  have htend : Filter.Tendsto (fun Y : ℕ => κ * (Y : ℝ) ^ Collatz.Theory.klHighExponent)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hκ
      ((tendsto_rpow_atTop Collatz.Theory.klHighExponent_pos).comp tendsto_natCast_atTop_atTop)
  have hev := (htend.eventually_gt_atTop (L : ℝ)).and (Filter.eventually_ge_atTop Y0)
  obtain ⟨Y, hgt, hY0⟩ := hev.exists
  have hcount : L < Collatz.Wave10.ShellDecay.classCount (minusBasin a) c M Y := by
    have hle := hlow Y hY0
    have hltR : (L : ℝ) < (Collatz.Wave10.ShellDecay.classCount (minusBasin a) c M Y : ℝ) :=
      lt_of_lt_of_le hgt hle
    exact_mod_cast hltR
  by_contra hnone
  push Not at hnone
  have hle : Collatz.Wave10.ShellDecay.classCount (minusBasin a) c M Y ≤ L := by
    unfold Collatz.Wave10.ShellDecay.classCount
    calc ((Finset.Ioc 0 Y).filter (fun n => n ∈ minusBasin a ∧ n ≡ c [MOD M])).card
        ≤ (Finset.Ioc 0 L).card := Finset.card_le_card fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
          refine ⟨hn.1.1, ?_⟩
          by_contra hgtL
          exact hnone n (by omega) hn.2.1 hn.2.2
      _ = L := by simp
  omega

/-- No progression `x0 + j * M` (`M > 0`) makes `minusInd t` constant for `t ∈ {1, 5, 17}`. -/
private theorem minusInd_not_const_on_prog {t : ℕ} (ht : t = 1 ∨ t = 5 ∨ t = 17)
    {x0 M : ℕ} (hM : 0 < M) :
    ¬ (∀ j : ℕ, minusInd t (x0 + j * M) = minusInd t x0) := by
  intro hconst
  have hval : ∀ n : ℕ, x0 < n → n ≡ x0 [MOD M] → minusInd t n = minusInd t x0 := by
    intro n hgt hmod
    have hdvd : M ∣ (n - x0) := by
      have := Nat.modEq_iff_dvd.mp hmod.symm
      exact_mod_cast (by
        have hsub : ((n - x0 : ℕ) : ℤ) = (n : ℤ) - (x0 : ℤ) := Int.ofNat_sub (le_of_lt hgt)
        rwa [← hsub] at this : (M : ℤ) ∣ ((n - x0 : ℕ) : ℤ))
    obtain ⟨j, hj⟩ := hdvd
    have heq : n = x0 + j * M := by rw [mul_comm, ← hj]; omega
    rw [heq]; exact hconst j
  obtain ⟨_, _, hdisj51, hdisj171, hdisj517⟩ := minus_five_and_seventeen_class_growth hM x0
  have hpair : ∃ t' : ℕ, 0 < t' ∧ t' % 3 ≠ 0 ∧ Disjoint (minusBasin t) (minusBasin t') := by
    rcases ht with rfl | rfl | rfl
    · exact ⟨5, by norm_num, by norm_num, hdisj51.symm⟩
    · exact ⟨1, by norm_num, by norm_num, hdisj51⟩
    · exact ⟨1, by norm_num, by norm_num, hdisj171⟩
  have ht0 : 0 < t := by rcases ht with rfl | rfl | rfl <;> omega
  have ht3 : t % 3 ≠ 0 := by rcases ht with rfl | rfl | rfl <;> omega
  obtain ⟨t', ht'0, ht'3, hdisj⟩ := hpair
  obtain ⟨n1, hgt1, hm1, hmod1⟩ := minusBasin_meets_every_class ht0 ht3 hM x0 x0
  obtain ⟨n2, hgt2, hm2, hmod2⟩ := minusBasin_meets_every_class ht'0 ht'3 hM x0 x0
  have htrue : minusInd t n1 = true := by simp [minusInd, hm1]
  have hfalse : minusInd t n2 = false := by
    simp only [minusInd, decide_eq_false_iff_not]
    exact Set.disjoint_right.mp hdisj hm2
  have e1 := hval n1 hgt1 hmod1
  have e2 := hval n2 hgt2 hmod2
  rw [htrue] at e1; rw [hfalse] at e2
  exact Bool.false_ne_true (e2.trans e1.symm)

private theorem minus_target_period {t : ℕ} (ht : t = 1 ∨ t = 5 ∨ t = 17) :
    ∃ p : ℕ, 0 < p ∧ minusControl^[p] t = t := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, by norm_num, minus_cycles_1_5_17.1⟩
  · exact ⟨5, by norm_num, minus_cycles_1_5_17.2.1⟩
  · exact ⟨18, by norm_num, minus_cycles_1_5_17.2.2⟩

/-- **Pillar 2B (`3n - 1`, non-power-of-2 bases):**
For every `t ∈ {1, 5, 17}` and every non-power-of-2 base `k ≥ 2`, assuming `CobhamTheorem 2 k`,
`minusInd t` is NOT `k`-automatic. -/
theorem minus_basin_not_kAutomatic_non_pow_two {t k : ℕ} (ht : t = 1 ∨ t = 5 ∨ t = 17)
    (hk : 2 ≤ k) (hnotpow : ¬ ∃ m : ℕ, k = 2 ^ m) (hcob : CobhamTheorem 2 k) :
    ¬ IsKAutomatic k (minusInd t) := by
  intro hauto
  obtain ⟨p, hp, hcyc⟩ := minus_target_period ht
  have hind : MultIndep 2 k := (multIndep_two_iff hk).mpr hnotpow
  obtain ⟨a, r, -, hper⟩ :=
    dilation_invariance_periodic_section_unrestricted hind hcob hauto (minusInd_two_mul hp hcyc)
  obtain ⟨x0, M, hM, hconst⟩ :=
    const_on_prog_of_ultimatelyPeriodic (Nat.pow_pos (by omega : 0 < k)) hper
  exact minusInd_not_const_on_prog ht hM hconst

/-- **Pillar 3B (CLOSING THE BASE-2 GAP for `3n - 1`!):**
For every `t ∈ {1, 5, 17}`, assuming `CobhamTheorem 3 2`, `minusInd t` is NOT `2`-automatic! -/
theorem minus_basin_not_twoAutomatic {t : ℕ} (ht : t = 1 ∨ t = 5 ∨ t = 17)
    (hcob32 : CobhamTheorem 3 2) :
    ¬ IsKAutomatic 2 (minusInd t) := by
  intro hauto
  obtain ⟨p, hp, hcyc⟩ := minus_target_period ht
  obtain ⟨a, d, _, _, _, _, c, r, -, h3_auto, h2_auto⟩ :=
    minus_twoAutomatic_implies_bi_automatic hp hcyc hauto
  have hper : UltimatelyPeriodic (fun n => minusInd t (3 ^ a * (2 ^ c * n + r) + 1)) :=
    hcob32 multIndep_three_two _ h3_auto h2_auto
  have hper' : UltimatelyPeriodic (fun n => minusInd t ((3 ^ a * 2 ^ c) * n + (3 ^ a * r + 1))) := by
    convert hper using 1
    ext n; congr 1; ring
  have hDpos : 0 < 3 ^ a * 2 ^ c :=
    Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
  obtain ⟨x0, M, hM, hconst⟩ := const_on_prog_of_ultimatelyPeriodic hDpos hper'
  exact minusInd_not_const_on_prog ht hM hconst

/-- **`3n - 1` across ALL integer bases `k ≥ 2`:**
No deterministic finite automaton in ANY integer base `k ≥ 2` (including `2, 4, 8, ...`)
recognizes `minusBasin 1`, `minusBasin 5`, or `minusBasin 17`. -/
theorem minus_basins_not_kAutomatic_all_bases {t k : ℕ} (ht : t = 1 ∨ t = 5 ∨ t = 17)
    (hk : 2 ≤ k) (hcob2 : MultIndep 2 k → CobhamTheorem 2 k) (hcob32 : CobhamTheorem 3 2) :
    ¬ IsKAutomatic k (minusInd t) := by
  by_cases hpow : ∃ m : ℕ, k = 2 ^ m
  · obtain ⟨m, rfl⟩ := hpow
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega
    intro hauto
    exact minus_basin_not_twoAutomatic ht hcob32 (isKAutomatic_of_pow (by norm_num) hm hauto)
  · exact minus_basin_not_kAutomatic_non_pow_two ht hk hpow
      (hcob2 ((multIndep_two_iff hk).mpr hpow))

/-! ## Section 5: Real `3n + 5` (`stepD 5`) — Full Moduli (incl. `5 ∣ M`) & ALL Bases `k ≥ 2`! -/

open Collatz.Wave12.RedTeam (stepD basinD stepD_two_mul stepD_odd basinD_backClosed
  basinD_disjoint_of_cycles)

/-- Boolean indicator of `basinD 5 t` on `ℕ`. -/
noncomputable def plus5Ind (t n : ℕ) : Bool :=
  decide (n ∈ basinD 5 t)

private theorem stepD5_pos {n : ℕ} (hn : 0 < n) : 0 < stepD 5 n := by
  unfold stepD
  split_ifs <;> omega

private theorem plus5_cycles :
    (stepD 5)^[4] 1 = 1 ∧ (stepD 5)^[8] 19 = 19 ∧ (stepD 5)^[8] 23 = 23 := by
  decide

private theorem basinD5_step_iff {t p : ℕ} (hp : 0 < p) (hcyc : (stepD 5)^[p] t = t)
    {n : ℕ} (hn : 0 < n) :
    stepD 5 n ∈ basinD 5 t ↔ n ∈ basinD 5 t := by
  constructor
  · rintro ⟨-, k, hk⟩
    exact ⟨hn, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨-, k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      refine ⟨stepD5_pos hn, p - 1, ?_⟩
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      exact hcyc
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨stepD5_pos hn, k, hk⟩

private theorem basinD5_iter_iff {t p : ℕ} (hp : 0 < p) (hcyc : (stepD 5)^[p] t = t)
    {k n : ℕ} (hn : 0 < n) :
    (stepD 5)^[k] n ∈ basinD 5 t ↔ n ∈ basinD 5 t := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (stepD5_pos hn), basinD5_step_iff hp hcyc hn]

/-- Exact `2`-dilation invariance for every periodic target `t` of `3n + 5`. -/
theorem plus5Ind_two_mul {t p : ℕ} (hp : 0 < p) (hcyc : (stepD 5)^[p] t = t) (n : ℕ) :
    plus5Ind t (2 * n) = plus5Ind t n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [plus5Ind, basinD]
  · simp only [plus5Ind, decide_eq_decide]
    rw [← basinD5_step_iff hp hcyc (by omega : 0 < 2 * n), stepD_two_mul]

/-- Exact all-odd trajectory identity for `3n + 5`:
`(stepD 5)^[2 * a] (2^a * m - 5) = 3^a * m - 5` whenever `5 < 2^a * m`. -/
theorem plus5_odd_iter (a : ℕ) :
    ∀ m : ℕ, 5 < 2 ^ a * m → (stepD 5)^[2 * a] (2 ^ a * m - 5) = 3 ^ a * m - 5 := by
  induction a with
  | zero => intro m _; simp
  | succ a ih =>
    intro m hm
    have h2m : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ']; ring
    have hpow_ge : 5 < 2 ^ a * (3 * m) := by
      have ha2 : 2 ^ a * (3 * m) = 3 * (2 ^ a * m) := by ring
      omega
    have hodd : (2 ^ (a + 1) * m - 5) % 2 = 1 := by
      rw [h2m] at hm ⊢
      omega
    have h1 : stepD 5 (2 ^ (a + 1) * m - 5) = 2 * (3 * (2 ^ a * m) - 5) := by
      rw [stepD_odd hodd]
      omega
    have h2 : stepD 5 (2 * (3 * (2 ^ a * m) - 5)) = 2 ^ a * (3 * m) - 5 := by
      rw [stepD_two_mul]
      congr 1; ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2]
    rw [ih (3 * m) hpow_ge]
    congr 1; rw [pow_succ']; ring

/-- Exact `2^a ↔ 3^a` indicator identity on `2^a * n + (2^a - 5)` for `a ≥ 3`. -/
theorem plus5_odd_ind {t p : ℕ} (hp : 0 < p) (hcyc : (stepD 5)^[p] t = t)
    {a : ℕ} (ha : 3 ≤ a) (n : ℕ) :
    plus5Ind t (2 ^ a * n + (2 ^ a - 5)) = plus5Ind t (3 ^ a * (n + 1) - 5) := by
  have h2a : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hgt5 : 5 < 2 ^ a * (n + 1) := by
    have : 8 ≤ 2 ^ a * (n + 1) := le_trans h2a (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    omega
  have harg : 2 ^ a * n + (2 ^ a - 5) = 2 ^ a * (n + 1) - 5 := by
    rw [Nat.mul_add, mul_one]; omega
  rw [harg]
  simp only [plus5Ind, decide_eq_decide]
  rw [← basinD5_iter_iff hp hcyc (k := 2 * a) (by omega), plus5_odd_iter a (n + 1) hgt5]

/-- **Full residue-class universality for `3n + 5` (INCLUDING moduli divisible by `5`!):**
For EVERY target `t > 0` with `3 ∤ t` and `5 ∤ t` (in particular `t ∈ {1, 19, 23}`),
EVERY modulus `M > 0` (even when `5 ∣ M`!), EVERY residue `c` with `5 ∤ c`, and EVERY `L`,
there exists `n > L` with `n ∈ basinD 5 t` and `n ≡ c [MOD M]`. -/
theorem plus5_basin_meets_every_coprime_class {t M c : ℕ}
    (ht0 : 0 < t) (ht3 : ¬ 3 ∣ t) (ht5 : ¬ 5 ∣ t)
    (hM : 0 < M) (hc5 : ¬ 5 ∣ c) (L : ℕ) :
    ∃ n : ℕ, L < n ∧ n ∈ basinD 5 t ∧ n ≡ c [MOD M] := by
  by_contra hno
  push Not at hno
  -- P x N means: eventually no n ≡ x [MOD N] belongs to basinD 5 t
  let P : ℕ → ℕ → Prop := fun x N => ∃ L0 : ℕ, ∀ n, L0 < n → n ≡ x [MOD N] → n ∉ basinD 5 t
  have hB := basinD_backClosed 5 t
  have hP_restrict : ∀ {x N x' N'}, P x N →
      (∀ n, n ≡ x' [MOD N'] → n ≡ x [MOD N]) → P x' N' :=
    fun ⟨L0, hL0⟩ h => ⟨L0, fun n hn hmod => hL0 n hn (h n hmod)⟩
  have hP_congr : ∀ {x x' N}, P x N → x' ≡ x [MOD N] → P x' N :=
    fun h hx => hP_restrict h fun _ hn => hn.trans hx
  have hP_refine : ∀ {x N N'}, P x N → N ∣ N' → P x N' :=
    fun h hd => hP_restrict h fun _ hn => hn.of_dvd hd
  have hP_half : ∀ {x N y N'}, P x N →
      (∀ n, n ≡ y [MOD N'] → 2 * n ≡ x [MOD N]) → P y N' := by
    intro x N y N' ⟨L0, hL0⟩ h
    refine ⟨L0, fun n hn hmod hmem => hL0 (2 * n) (by omega) (h n hmod) (hB.1 n hmem)⟩
  have hP_halve : ∀ {x y N}, P x N → 2 * y ≡ x [MOD N] → P y N :=
    fun h hy => hP_half h fun _ hn => (hn.mul_left 2).trans hy
  have hP_odd5 : ∀ {x N y N'}, P x N →
      (∀ n, n ≡ y [MOD N'] → 2 * n ≡ 3 * x + 5 [MOD 3 * N]) → P y N' := by
    intro x N y N' ⟨L0, hL0⟩ h
    refine ⟨2 * L0 + 5, fun n hn hmod hmem => ?_⟩
    have h2n : 2 * n ≡ 3 * x + 5 [MOD 3 * N] := h n hmod
    have h2n3 : 2 * n ≡ 3 * x + 5 [MOD 3] := h2n.of_dvd (dvd_mul_right 3 N)
    have hdiv3 : 3 ∣ (2 * n - 5) := by
      have : (2 * n) % 3 = (3 * x + 5) % 3 := h2n3
      omega
    set m := (2 * n - 5) / 3
    have h3m : 3 * m + 5 = 2 * n := by
      have : 3 * m = 2 * n - 5 := Nat.mul_div_cancel' hdiv3
      omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_gt : L0 < m := by omega
    have hm_mod : m ≡ x [MOD N] := by
      have h1 : 3 * m + 5 ≡ 3 * x + 5 [MOD 3 * N] := h3m.symm ▸ h2n
      have h2 : 3 * m ≡ 3 * x [MOD 3 * N] := Nat.ModEq.add_right_cancel' 5 h1
      exact Nat.ModEq.mul_left_cancel' (by norm_num : 3 ≠ 0) h2
    have h2mem : 3 * m + 5 ∈ basinD 5 t := by rw [h3m]; exact hB.1 n hmem
    exact hL0 m hm_gt hm_mod (hB.2 m hm_odd h2mem)
  -- Odd-modulus helpers: dbl, pow2, three5, three10
  have htwo_tot : ∀ {N : ℕ}, Odd N → 0 < Nat.totient N ∧ 2 ^ Nat.totient N ≡ 1 [MOD N] :=
    fun hN => ⟨Nat.totient_pos.mpr hN.pos, Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hN)⟩
  have hhalf_ex : ∀ {N : ℕ}, Odd N → ∀ z, ∃ y, 2 * y ≡ z [MOD N] := by
    intro N hN z
    obtain ⟨hp, hφ⟩ := htwo_tot hN
    refine ⟨2 ^ (Nat.totient N - 1) * z, ?_⟩
    have e : 2 * (2 ^ (Nat.totient N - 1) * z) = 2 ^ Nat.totient N * z := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
    rw [e]; simpa using hφ.mul_right z
  have hP_dbl : ∀ {x N}, Odd N → P x N → P (2 * x) N := by
    intro x N hN h
    have key : ∀ k y, 2 ^ k * y ≡ x [MOD N] → P y N := by
      intro k
      induction k with
      | zero => intro y hy; exact hP_congr h (by simpa using hy)
      | succ k ih =>
        intro y hy
        exact hP_halve (ih (2 * y) (by rw [show 2 ^ k * (2 * y) = 2 ^ (k + 1) * y by ring]; exact hy))
          (Nat.ModEq.refl _)
    obtain ⟨hp, hφ⟩ := htwo_tot hN
    apply key (Nat.totient N - 1)
    have e : 2 ^ (Nat.totient N - 1) * (2 * x) = 2 ^ Nat.totient N * x := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
    rw [e]; simpa using hφ.mul_right x
  have hP_pow2 : ∀ {x N}, Odd N → P x N → ∀ k, P (2 ^ k * x) N := by
    intro x N hN h k
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ', mul_assoc]; exact hP_dbl hN ih
  have hP_three5 : ∀ {x N}, Odd N → P x N → P (3 * x + 5) (3 * N) := by
    intro x N hN h
    have h3 : Odd (3 * N) := (by decide : Odd 3).mul hN
    obtain ⟨y, hy⟩ := hhalf_ex h3 (3 * x + 5)
    have hPy : P y (3 * N) := hP_odd5 h fun _ hn => (hn.mul_left 2).trans hy
    exact hP_congr (hP_dbl h3 hPy) hy.symm
  have hP_three10 : ∀ {x N}, Odd N → P x N → P (3 * x + 10) (3 * N) := by
    intro x N hN h
    have h3 : Odd (3 * N) := (by decide : Odd 3).mul hN
    obtain ⟨y, hy⟩ := hhalf_ex hN x
    have h1 := hP_dbl h3 (hP_three5 hN (hP_halve h hy))
    apply hP_congr h1
    have h2 := (hy.mul_left' 3).add_right 10
    rw [show 3 * (2 * y) + 10 = 2 * (3 * y + 5) by ring] at h2
    exact h2.symm
  -- Step 1: Strip the binary part 2^e from M while preserving ¬ 5 ∣ c
  have hstrip : ∀ e c0 N0, ¬ 5 ∣ c0 → P c0 (2 ^ e * N0) →
      ∃ c' N', (Odd N0 → Odd N') ∧ ¬ 5 ∣ c' ∧ P c' N' := by
    intro e
    induction e with
    | zero => intro c0 N0 hc0 h; exact ⟨c0, N0, id, hc0, by simpa using h⟩
    | succ e ih =>
      intro c0 N0 hc0 h
      rcases Nat.even_or_odd c0 with hev | hodd
      · have hc2 : 2 * (c0 / 2) = c0 := Nat.mul_div_cancel' hev.two_dvd
        have hndvd5 : ¬ 5 ∣ (c0 / 2) := fun hd => hc0 (hc2 ▸ dvd_mul_of_dvd_right hd 2)
        refine ih (c0 / 2) N0 hndvd5 (hP_half h fun n hn => ?_)
        have := hn.mul_left' 2
        rwa [hc2, show 2 * (2 ^ e * N0) = 2 ^ (e + 1) * N0 by ring] at this
      · have hy : 2 * ((3 * c0 + 5) / 2) = 3 * c0 + 5 := by
          obtain ⟨k, rfl⟩ := hodd; omega
        have hndvd5 : ¬ 5 ∣ ((3 * c0 + 5) / 2) := by
          intro hd
          have h1 : 5 ∣ 2 * ((3 * c0 + 5) / 2) := dvd_mul_of_dvd_right hd 2
          rw [hy] at h1
          have h2 : 5 ∣ 3 * c0 := (Nat.dvd_add_left (dvd_refl 5)).mp h1
          exact hc0 (((by decide : Nat.Prime 5).dvd_mul.mp h2).resolve_left (by decide))
        have h' : P ((3 * c0 + 5) / 2) (2 ^ e * (3 * N0)) := hP_odd5 h fun n hn => by
          have := hn.mul_left' 2
          rwa [hy, show 2 * (2 ^ e * (3 * N0)) = 3 * (2 ^ (e + 1) * N0) by ring] at this
        obtain ⟨c', N', ho, hc'5, hp⟩ := ih _ _ hndvd5 h'
        exact ⟨c', N', fun hN0 => ho ((by decide : Odd 3).mul hN0), hc'5, hp⟩
  obtain ⟨e2, M0, hM0_odd, hMeq⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have hP0 : P c (2 ^ e2 * M0) :=
    ⟨L, fun n hn hmod hmem => hno n hn hmem (hMeq.symm ▸ hmod)⟩
  obtain ⟨c1, N1, hN1_odd_imp, hc1_5, hPc1⟩ := hstrip e2 c M0 hc5 hP0
  have hN1_odd : Odd N1 := hN1_odd_imp hM0_odd
  -- Step 2: Factor N1 = 3^b * Q with gcd(6, Q) = 1 (note Q may be divisible by 5^e!)
  obtain ⟨b, Q, hQ3, hN1eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN1_odd.pos.ne' 3 (by norm_num)
  have hQodd : Odd Q := by rw [hN1eq] at hN1_odd; exact (Nat.odd_mul.mp hN1_odd).2
  have c2Q : Nat.Coprime 2 Q := Nat.coprime_two_left.mpr hQodd
  have c3Q : Nat.Coprime 3 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hQ3
  obtain ⟨hφpos, h2φ⟩ := htwo_tot hQodd
  have h3φ : 3 ^ Nat.totient Q ≡ 1 [MOD Q] := Nat.ModEq.pow_totient c3Q
  set φ := Nat.totient Q
  have hodd_r (r : ℕ) : Odd (3 ^ r * N1) := ((by decide : Odd 3).pow).mul hN1_odd
  -- Iterating x ↦ 3x + 5
  have iter35 : ∀ j r x, P x (3 ^ r * N1) →
      ∃ x', P x' (3 ^ (r + j) * N1) ∧ 2 * x' + 5 = 3 ^ j * (2 * x + 5) := by
    intro j
    induction j with
    | zero => intro r x hx; exact ⟨x, hx, by simp⟩
    | succ j ih =>
      intro r x hx
      obtain ⟨x', hx', e⟩ := ih r x hx
      have hnext := hP_three5 (hodd_r (r + j)) hx'
      rw [show 3 * (3 ^ (r + j) * N1) = 3 ^ (r + (j + 1)) * N1 by ring] at hnext
      exact ⟨3 * x' + 5, hnext, by
        rw [show 2 * (3 * x' + 5) + 5 = 3 * (2 * x' + 5) by ring, e]; ring⟩
  have cancel2 : ∀ u v : ℕ, 2 * u + 5 ≡ 2 * v + 5 [MOD Q] → u ≡ v [MOD Q] := fun u v huv =>
    Nat.ModEq.cancel_left_of_coprime (c := 2) c2Q.symm (Nat.ModEq.add_right_cancel' 5 huv)
  -- Ternary level of 4^φ - 1
  have h4pos : 4 ≤ 4 ^ φ := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ φ := Nat.pow_le_pow_right (by norm_num) hφpos
  have h4mod3 : 4 ^ φ % 3 = 1 := by
    have : 4 ^ φ ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow φ
    exact this
  obtain ⟨s, m, hm3, hsm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 4 ^ φ - 1 ≠ 0 by omega) 3 (by norm_num)
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exfalso; apply hm3; rw [pow_zero, one_mul] at hsm; omega
    · exact hs
  have hwN : 4 ^ φ = 1 + 3 ^ s * m := by omega
  have hwZ : ((4 : ℤ) ^ φ) = 1 + 3 ^ s * (m : ℤ) := by exact_mod_cast hwN
  have hmZ : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm3
  have hθQ : 4 ^ φ ≡ 1 [MOD Q] := by
    have := h2φ.pow 2
    rwa [← pow_mul, mul_comm, pow_mul, one_pow, show 2 ^ 2 = 4 by norm_num] at this
  have h3L : 3 ^ (φ * s) ≡ 1 [MOD Q] := by
    rw [pow_mul]; simpa using h3φ.pow s
  -- Step 3: Pick k1 so 3^s ∣ 2^k1 * 5 + 2 * t
  have htZ : ¬ (3 : ℤ) ∣ (t : ℤ) := by exact_mod_cast ht3
  obtain ⟨k_t, hk_t⟩ := Collatz.Wave10.Irreducibility.pow_two_hits s (-(2 * (t : ℤ))) (by omega)
  obtain ⟨k_5, hk_5⟩ := Collatz.Wave10.Irreducibility.pow_two_hits s 5 (by norm_num)
  set φ3 := Nat.totient (3 ^ s)
  have hφ3_pos : 0 < φ3 := Nat.totient_pos.mpr (Nat.pow_pos (by norm_num))
  have h2φ3 : 2 ^ φ3 ≡ 1 [MOD 3 ^ s] :=
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (by decide : Odd 3).pow)
  set k1 := k_t + k_5 * (φ3 - 1)
  have hk1_dvd : (3 : ℤ) ^ s ∣ (2 : ℤ) ^ k1 * 5 + 2 * (t : ℤ) := by
    have h2φ3Z : (3 : ℤ) ^ s ∣ (2 : ℤ) ^ (k_5 * φ3) - 1 := by
      have hpow : 2 ^ (k_5 * φ3) ≡ 1 [MOD 3 ^ s] := by
        rw [mul_comm, pow_mul]; simpa using h2φ3.pow k_5
      have := Nat.modEq_iff_dvd.mp hpow.symm
      push_cast at this; exact this
    have hinv5 : (3 : ℤ) ^ s ∣ (2 : ℤ) ^ (k_5 * (φ3 - 1)) * 5 - 1 := by
      have hsplit : (2 : ℤ) ^ (k_5 * (φ3 - 1)) * (2 : ℤ) ^ k_5 = (2 : ℤ) ^ (k_5 * φ3) := by
        rw [← pow_add]
        congr 1
        have : k_5 * (φ3 - 1) + k_5 = k_5 * ((φ3 - 1) + 1) := by ring
        rw [this, Nat.sub_add_cancel hφ3_pos]
      have hsub := h2φ3Z.sub (hk_5.mul_left ((2 : ℤ) ^ (k_5 * (φ3 - 1))))
      have heq : ((2 : ℤ) ^ (k_5 * φ3) - 1) - (2 : ℤ) ^ (k_5 * (φ3 - 1)) * ((2 : ℤ) ^ k_5 - 5) =
          (2 : ℤ) ^ (k_5 * (φ3 - 1)) * 5 - 1 := by
        rw [← hsplit]; ring
      rwa [heq] at hsub
    have hmul1 : (3 : ℤ) ^ s ∣ (2 : ℤ) ^ k_t * ((2 : ℤ) ^ (k_5 * (φ3 - 1)) * 5 - 1) :=
      hinv5.mul_left _
    have hcomb := hmul1.add hk_t
    have heq : (2 : ℤ) ^ k_t * ((2 : ℤ) ^ (k_5 * (φ3 - 1)) * 5 - 1) +
        ((2 : ℤ) ^ k_t - -(2 * (t : ℤ))) = (2 : ℤ) ^ k1 * 5 + 2 * (t : ℤ) := by
      dsimp [k1]; rw [pow_add]; ring
    rwa [heq] at hcomb
  -- Step 4: Match residue mod 5 using 2^j * c1 (j ∈ {0, 1, 2, 3})
  set inv := 2 ^ (k1 * (φ - 1))
  have hinvQ : 2 ^ k1 * inv ≡ 1 [MOD Q] := by
    dsimp [inv]
    rw [← pow_add, show k1 + k1 * (φ - 1) = φ * k1 by
      obtain ⟨p, hp⟩ : ∃ p, φ = p + 1 := ⟨φ - 1, by omega⟩
      rw [hp]; simp; ring, pow_mul]
    simpa using h2φ.pow k1
  have hinv5 : ¬ 5 ∣ inv := by
    intro hd
    have : 5 ∣ 2 := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd
    omega
  have htinv5 : ¬ 5 ∣ (t * inv) := fun hd =>
    ((by decide : Nat.Prime 5).dvd_mul.mp hd).elim ht5 hinv5
  have hex_j : ∃ j : ℕ, 2 ^ j * c1 ≡ t * inv [MOD 5] := by
    have hc1m : c1 % 5 = 1 ∨ c1 % 5 = 2 ∨ c1 % 5 = 3 ∨ c1 % 5 = 4 := by omega
    have htm : (t * inv) % 5 = 1 ∨ (t * inv) % 5 = 2 ∨ (t * inv) % 5 = 3 ∨ (t * inv) % 5 = 4 := by
      omega
    rcases hc1m with h1 | h1 | h1 | h1 <;> rcases htm with h2 | h2 | h2 | h2
    · exact ⟨0, by change (1 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨1, by change (2 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨3, by change (8 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨2, by change (4 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨3, by change (8 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨0, by change (1 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨2, by change (4 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨1, by change (2 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨1, by change (2 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨2, by change (4 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨0, by change (1 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨3, by change (8 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨2, by change (4 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨3, by change (8 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨1, by change (2 * c1) % 5 = (t * inv) % 5; omega⟩
    · exact ⟨0, by change (1 * c1) % 5 = (t * inv) % 5; omega⟩
  obtain ⟨j0, hj0⟩ := hex_j
  set x0 := 2 ^ j0 * c1
  have hPx0 : P x0 N1 := hP_pow2 hN1_odd hPc1 j0
  -- Step 5: Translate by +5 mod Q while keeping 3^s ∣ 2 * x' + 5
  have hD3 : ∀ s' : ℕ, ∃ r x', P x' (3 ^ r * N1) ∧ x' ≡ x0 + 5 * s' [MOD Q] ∧
      3 ^ s ∣ 2 * x' + 5 := by
    intro s'
    induction s' with
    | zero =>
      obtain ⟨x1, hx1, e1⟩ := iter35 (φ * s) 0 x0 (by simpa using hPx0)
      refine ⟨_, x1, hx1, cancel2 _ _ ?_, ?_⟩
      · rw [e1]; simpa using h3L.mul_right (2 * x0 + 5)
      · rw [e1]; exact (pow_dvd_pow 3 (Nat.le_mul_of_pos_left s hφpos)).mul_right _
    | succ s' ih =>
      obtain ⟨r, x1, hx1, hmod, -⟩ := ih
      obtain ⟨x2, hx2, e2⟩ := iter35 (φ - 1) r x1 hx1
      have hx3 := hP_three10 (hodd_r _) hx2
      rw [show 3 * (3 ^ (r + (φ - 1)) * N1) = 3 ^ (r + (φ - 1) + 1) * N1 by ring] at hx3
      obtain ⟨x4, hx4, e4⟩ := iter35 (φ * s) _ _ hx3
      have e5 : 2 * x4 + 5 = 3 ^ (φ * s) * (3 ^ φ * (2 * x1 + 5) + 10) := by
        rw [e4]; congr 1
        have : 3 ^ φ = 3 * 3 ^ (φ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hφpos]
        rw [this, mul_assoc, ← e2]; ring
      refine ⟨_, x4, hx4, ?_, ?_⟩
      · have hstep := h3L.mul ((h3φ.mul_right (2 * x1 + 5)).add_right 10)
        rw [← e5, show 1 * (1 * (2 * x1 + 5) + 10) = 2 * (x1 + 5) + 5 by ring] at hstep
        have hstep2 := (cancel2 _ _ hstep).trans (hmod.add_right 5)
        rwa [show x0 + 5 * s' + 5 = x0 + 5 * (s' + 1) by ring] at hstep2
      · rw [e5]; exact (pow_dvd_pow 3 (Nat.le_mul_of_pos_left s hφpos)).mul_right _
  -- Step 6: Solve x0 + 5 * s' ≡ t * inv [MOD Q] via Bézout (since gcd(5, Q) ∣ 5 ∣ t*inv - x0)
  have hg5 : (Nat.gcd 5 Q : ℤ) ∣ ((t * inv : ℕ) : ℤ) - (x0 : ℤ) := by
    have hd5 : (5 : ℤ) ∣ ((t * inv : ℕ) : ℤ) - (x0 : ℤ) := Nat.modEq_iff_dvd.mp hj0
    exact dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left 5 Q)) hd5
  obtain ⟨k5, hk5⟩ := hg5
  have hbez5 : (Nat.gcd 5 Q : ℤ) = 5 * Nat.gcdA 5 Q + Q * Nat.gcdB 5 Q := Nat.gcd_eq_gcd_ab 5 Q
  set sZ : ℤ := (Nat.gcdA 5 Q * k5) % (Q : ℤ)
  have hsZ_nn : 0 ≤ sZ := Int.emod_nonneg _ (by exact_mod_cast hQodd.pos.ne')
  set s' : ℕ := sZ.toNat
  have hs'_cast : (s' : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nn
  have hs'_mod : x0 + 5 * s' ≡ t * inv [MOD Q] := by
    rw [Nat.modEq_iff_dvd]
    have hq_dvd : (Q : ℤ) ∣ (s' : ℤ) - Nat.gcdA 5 Q * k5 := by
      rw [hs'_cast]
      exact ⟨-(Nat.gcdA 5 Q * k5 / Q), by
        have := Int.emod_add_mul_ediv (Nat.gcdA 5 Q * k5) Q
        linarith⟩
    obtain ⟨u, hu⟩ := hq_dvd
    refine ⟨Nat.gcdB 5 Q * k5 - 5 * u, ?_⟩
    push_cast at hk5 ⊢
    linear_combination hk5 + k5 * hbez5 - 5 * hu
  obtain ⟨r, x', hPx', hx'Q, hx'3⟩ := hD3 s'
  have hzq : 2 ^ k1 * x' ≡ t [MOD Q] := by
    have h1 := (hx'Q.trans hs'_mod).mul_left (2 ^ k1)
    rw [show 2 ^ k1 * (t * inv) = t * (2 ^ k1 * inv) by ring] at h1
    exact h1.trans (by simpa using hinvQ.mul_left t)
  have hz3 : (3 : ℤ) ^ s ∣ ((2 ^ k1 * x' : ℕ) : ℤ) - (t : ℤ) := by
    have hd : (3 : ℤ) ^ s ∣ 2 * (x' : ℤ) + 5 := by exact_mod_cast hx'3
    have h2 : (3 : ℤ) ^ s ∣ (((2 ^ k1 * x' : ℕ) : ℤ) - (t : ℤ)) * 2 := by
      have hsub := (hd.mul_left ((2 : ℤ) ^ k1)).sub hk1_dvd
      push_cast
      convert hsub using 1
      ring
    exact (IsCoprime.pow_left (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩)).dvd_of_dvd_mul_right h2
  -- Step 7: Lift modulo 3^(r + b) using Wave 10B's `lift_pow`
  obtain ⟨i, hi⟩ :=
    Collatz.Wave10.Irreducibility.lift_pow ((4 : ℤ) ^ φ) m s hs hwZ hmZ (r + b)
      ((2 ^ k1 * x' : ℕ) : ℤ) t htZ hz3
  have hz_all : (4 ^ φ) ^ i * (2 ^ k1 * x') ≡ t [MOD 3 ^ (r + b) * Q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left _ c3Q)).mp
    constructor
    · apply Nat.ModEq.symm
      apply Nat.modEq_iff_dvd.mpr
      push_cast at hi ⊢
      exact hi
    · simpa using (hθQ.pow i).mul hzq
  have hPfin : P ((4 ^ φ) ^ i * (2 ^ k1 * x')) (3 ^ r * N1) := by
    have e4 : (4 ^ φ) ^ i = 2 ^ (2 * φ * i) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
    have h2pow := hP_pow2 (hodd_r r) hPx' (2 * φ * i + k1)
    rwa [pow_add, mul_assoc, ← e4] at h2pow
  have hPt : P t (3 ^ r * N1) := by
    apply hP_congr hPfin
    rw [hN1eq, show 3 ^ r * (3 ^ b * Q) = 3 ^ (r + b) * Q by rw [← mul_assoc, ← pow_add]]
    exact hz_all.symm
  -- Step 8: Contradict P t (3^r * N1) using 2^((L0+1) * φ(3^r * N1)) * t ∈ basinD 5 t!
  obtain ⟨L0, hL0⟩ := hPt
  set Mbig := 3 ^ r * N1
  have hMbig_odd : Odd Mbig := hodd_r r
  obtain ⟨hφM, h2φM⟩ := htwo_tot hMbig_odd
  set n := 2 ^ ((L0 + 1) * Nat.totient Mbig) * t
  have hn_gt : L0 < n := by
    have hpow : L0 + 1 < 2 ^ (L0 + 1) := Nat.lt_two_pow_self
    have hle1 : L0 + 1 ≤ (L0 + 1) * Nat.totient Mbig := Nat.le_mul_of_pos_right _ hφM
    have hle2 : 2 ^ (L0 + 1) ≤ 2 ^ ((L0 + 1) * Nat.totient Mbig) :=
      Nat.pow_le_pow_right (by norm_num) hle1
    have hle3 : 2 ^ ((L0 + 1) * Nat.totient Mbig) ≤ n := Nat.le_mul_of_pos_right _ ht0
    omega
  have hn_mem : n ∈ basinD 5 t := hB.pow_two_mul ⟨ht0, 0, rfl⟩ _
  have hn_mod : n ≡ t [MOD Mbig] := by
    have h1 : 2 ^ ((L0 + 1) * Nat.totient Mbig) ≡ 1 [MOD Mbig] := by
      rw [mul_comm, pow_mul]; simpa using h2φM.pow (L0 + 1)
    simpa [n] using h1.mul_right t
  exact hL0 n hn_gt hn_mod hn_mem

private theorem plus5_target_period {t : ℕ} (ht : t = 1 ∨ t = 19 ∨ t = 23) :
    ∃ p : ℕ, 0 < p ∧ (stepD 5)^[p] t = t := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨4, by norm_num, plus5_cycles.1⟩
  · exact ⟨8, by norm_num, plus5_cycles.2.1⟩
  · exact ⟨8, by norm_num, plus5_cycles.2.2⟩

private theorem plus5Ind_not_const_on_coprime_prog {t : ℕ} (ht : t = 1 ∨ t = 19 ∨ t = 23)
    {x0 M : ℕ} (hM : 0 < M) (h5x : ¬ 5 ∣ x0) :
    ¬ (∀ j : ℕ, plus5Ind t (x0 + j * M) = plus5Ind t x0) := by
  intro hconst
  have hval : ∀ n : ℕ, x0 < n → n ≡ x0 [MOD M] → plus5Ind t n = plus5Ind t x0 := by
    intro n hgt hmod
    have hdvd : M ∣ (n - x0) := by
      have := Nat.modEq_iff_dvd.mp hmod.symm
      exact_mod_cast (by
        have hsub : ((n - x0 : ℕ) : ℤ) = (n : ℤ) - (x0 : ℤ) := Int.ofNat_sub (le_of_lt hgt)
        rwa [← hsub] at this : (M : ℤ) ∣ ((n - x0 : ℕ) : ℤ))
    obtain ⟨j, hj⟩ := hdvd
    have heq : n = x0 + j * M := by rw [mul_comm, ← hj]; omega
    rw [heq]; exact hconst j
  have hdisj_1_19 : Disjoint (basinD 5 1) (basinD 5 19) :=
    basinD_disjoint_of_cycles [1, 8, 4, 2] [19, 62, 31, 98, 49, 152, 76, 38]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdisj_19_23 : Disjoint (basinD 5 19) (basinD 5 23) :=
    basinD_disjoint_of_cycles [19, 62, 31, 98, 49, 152, 76, 38] [23, 74, 37, 116, 58, 29, 92, 46]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpair : ∃ t' : ℕ, 0 < t' ∧ ¬ 3 ∣ t' ∧ ¬ 5 ∣ t' ∧ Disjoint (basinD 5 t) (basinD 5 t') := by
    rcases ht with rfl | rfl | rfl
    · exact ⟨19, by norm_num, by decide, by decide, hdisj_1_19⟩
    · exact ⟨23, by norm_num, by decide, by decide, hdisj_19_23⟩
    · exact ⟨19, by norm_num, by decide, by decide, hdisj_19_23.symm⟩
  have ht0 : 0 < t := by rcases ht with rfl | rfl | rfl <;> omega
  have ht3 : ¬ 3 ∣ t := by rcases ht with rfl | rfl | rfl <;> decide
  have ht5 : ¬ 5 ∣ t := by rcases ht with rfl | rfl | rfl <;> decide
  obtain ⟨t', ht'0, ht'3, ht'5, hdisj⟩ := hpair
  obtain ⟨n1, hgt1, hm1, hmod1⟩ :=
    plus5_basin_meets_every_coprime_class ht0 ht3 ht5 hM h5x x0
  obtain ⟨n2, hgt2, hm2, hmod2⟩ :=
    plus5_basin_meets_every_coprime_class ht'0 ht'3 ht'5 hM h5x x0
  have htrue : plus5Ind t n1 = true := by simp [plus5Ind, hm1]
  have hfalse : plus5Ind t n2 = false := by
    simp only [plus5Ind, decide_eq_false_iff_not]
    exact Set.disjoint_right.mp hdisj hm2
  have e1 := hval n1 hgt1 hmod1
  have e2 := hval n2 hgt2 hmod2
  rw [htrue] at e1; rw [hfalse] at e2
  exact Bool.false_ne_true (e2.trans e1.symm)

/-- **Cobham-free base-2 reduction for `3n + 5`:**
If `plus5Ind t` is `2`-automatic (for a periodic target `t`), then some shifted `2`-section
`g(m) = plus5Ind t (3^a * m - 5)` (`a ≥ 3`) is **exact `3^d`-dilation invariant** (`d ≥ 1`)
and yields a `2`-section that is **simultaneously `2`-automatic and `3`-automatic** on a
progression containing a positive integer coprime to `5`! -/
theorem plus5_twoAutomatic_implies_bi_automatic {t p : ℕ} (hp : 0 < p)
    (hcyc : (stepD 5)^[p] t = t) (hauto : IsKAutomatic 2 (plus5Ind t)) :
    ∃ a d : ℕ, 3 ≤ a ∧ 1 ≤ d ∧
      let g : ℕ → Bool := shiftWith false (fun n => plus5Ind t (3 ^ a * (n + 1) - 5))
      IsKAutomatic 2 g ∧ (∀ m : ℕ, g (3 ^ d * m) = g m) ∧
      ∃ c r : ℕ, r < 2 ^ c ∧
        IsKAutomatic 3 (fun n => g (2 ^ c * n + r)) ∧
        IsKAutomatic 2 (fun n => g (2 ^ c * n + r)) ∧
        ∃ n : ℕ, 0 < 2 ^ c * n + r ∧ ¬ 5 ∣ (2 ^ c * n + r) := by
  let f : ℕ → (ℕ → Bool) := fun a n => plus5Ind t (2 ^ (a + 3) * n + (2 ^ (a + 3) - 5))
  have hf_mem : ∀ a : ℕ, f a ∈ kKernel 2 (plus5Ind t) := by
    intro a
    have h2 : 8 ≤ 2 ^ (a + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨a + 3, 2 ^ (a + 3) - 5, by omega, rfl⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hsub : Set.range f ⊆ kKernel 2 (plus5Ind t) := by
      rintro _ ⟨a, rfl⟩; exact hf_mem a
    exact hinf (hauto.subset hsub)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨a0, b0, hfab, hne⟩ := hnot_inj
  have hab : ∃ a b : ℕ, 3 ≤ a ∧ a < b ∧
      (fun n => plus5Ind t (2 ^ a * n + (2 ^ a - 5))) =
      (fun n => plus5Ind t (2 ^ b * n + (2 ^ b - 5))) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a0 + 3, b0 + 3, by omega, by omega, hfab⟩
    · exact ⟨b0 + 3, a0 + 3, by omega, by omega, hfab.symm⟩
  obtain ⟨a, b, ha3, hlt, heq⟩ := hab
  have heq3 : ∀ n : ℕ, plus5Ind t (3 ^ a * (n + 1) - 5) = plus5Ind t (3 ^ b * (n + 1) - 5) := by
    intro n
    have h1 := congrFun heq n
    rw [plus5_odd_ind hp hcyc ha3 n, plus5_odd_ind hp hcyc (by omega) n] at h1
    exact h1
  set d := b - a
  have hd : 1 ≤ d := by omega
  let g : ℕ → Bool := shiftWith false (fun n => plus5Ind t (3 ^ a * (n + 1) - 5))
  have hfa_auto : IsKAutomatic 2 (fun n => plus5Ind t (3 ^ a * (n + 1) - 5)) := by
    have hfn_eq : (fun n => plus5Ind t (3 ^ a * (n + 1) - 5)) =
        (fun n => plus5Ind t (2 ^ a * n + (2 ^ a - 5))) := by
      ext n; exact (plus5_odd_ind hp hcyc ha3 n).symm
    rw [hfn_eq]
    have h2 : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    exact isKAutomatic_of_mem_kKernel hauto ⟨a, 2 ^ a - 5, by omega, rfl⟩
  have hg_auto : IsKAutomatic 2 g := isKAutomatic_shiftWith (by norm_num) false hfa_auto
  have hgdil : ∀ m : ℕ, g (3 ^ d * m) = g m := by
    intro m
    cases m with
    | zero => simp [g, shiftWith]
    | succ n =>
      have hpos : 1 ≤ 3 ^ d * (n + 1) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.succ_pos n)
      obtain ⟨m', hm'⟩ : ∃ m', 3 ^ d * (n + 1) = m' + 1 := ⟨3 ^ d * (n + 1) - 1, by omega⟩
      simp only [g, hm', shiftWith]
      have harg : 3 ^ a * (m' + 1) = 3 ^ b * (n + 1) := by
        rw [← hm', ← mul_assoc, ← pow_add, show a + d = b by omega]
      rw [harg]
      exact (heq3 n).symm
  have h3d : 2 ≤ 3 ^ d := by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨c, r, hr, h3d_auto, h2_auto, hcop⟩ :=
    dilation_invariance_bi_automatic h3d (by norm_num : 2 ≤ 2)
      (by decide : Nat.Prime 5) (by
        intro h5dvd
        have : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5dvd
        omega) hg_auto hgdil
  exact ⟨a, d, ha3, hd, hg_auto, hgdil, c, r, hr, isKAutomatic_of_pow (by norm_num) hd h3d_auto,
    h2_auto, hcop⟩

/-- **`3n + 5` (base `2`):** For `t ∈ {1, 19, 23}`, assuming `CobhamTheorem 3 2`, `plus5Ind t`
is NOT `2`-automatic! -/
theorem plus5_basin_not_twoAutomatic {t : ℕ} (ht : t = 1 ∨ t = 19 ∨ t = 23)
    (hcob32 : CobhamTheorem 3 2) :
    ¬ IsKAutomatic 2 (plus5Ind t) := by
  intro hauto
  obtain ⟨p, hp, hcyc⟩ := plus5_target_period ht
  obtain ⟨a, d, ha3, _, _, _, c, r, -, h3_auto, h2_auto, hcop⟩ :=
    plus5_twoAutomatic_implies_bi_automatic hp hcyc hauto
  set g : ℕ → Bool := shiftWith false (fun n => plus5Ind t (3 ^ a * (n + 1) - 5))
  have hper : UltimatelyPeriodic (fun n => g (2 ^ c * n + r)) :=
    hcob32 multIndep_three_two _ h3_auto h2_auto
  obtain ⟨y0, M0, hy0, hM0, h5y0, hconst_g⟩ :=
    const_on_prog_of_ultimatelyPeriodic_coprime (Nat.pow_pos (by norm_num : 0 < 2)) hper hcop
  have hg_eq : ∀ m : ℕ, 1 ≤ m → g m = plus5Ind t (3 ^ a * m - 5) := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rfl
  have h3a_ge : 27 ≤ 3 ^ a := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
  set x0 := 3 ^ a * y0 - 5
  set M := 3 ^ a * M0
  have hM : 0 < M := Nat.mul_pos (Nat.pow_pos (by norm_num)) hM0
  have h3ay0 : 27 ≤ 3 ^ a * y0 := le_trans h3a_ge (Nat.le_mul_of_pos_right _ hy0)
  have h5x0 : ¬ 5 ∣ x0 := by
    intro hd
    have h1 : 5 ∣ x0 + 5 := dvd_add hd (dvd_refl 5)
    have h2 : x0 + 5 = 3 ^ a * y0 := by dsimp [x0]; omega
    rw [h2] at h1
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h1 with h3 | hy
    · have : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3
      omega
    · exact h5y0 hy
  refine plus5Ind_not_const_on_coprime_prog ht hM h5x0 (fun j => ?_)
  have harg : x0 + j * M = 3 ^ a * (y0 + j * M0) - 5 := by
    dsimp [x0, M]
    have hmul : 3 ^ a * (y0 + j * M0) = 3 ^ a * y0 + j * (3 ^ a * M0) := by ring
    omega
  rw [harg, ← hg_eq _ (by omega : 1 ≤ y0 + j * M0), hconst_g j, hg_eq _ hy0]

/-- **`3n + 5` across ALL integer bases `k ≥ 2`:**
For every `t ∈ {1, 19, 23}` and EVERY integer base `k ≥ 2` (including `2, 4, 8, 5, 10, ...`),
`plus5Ind t` is NOT `k`-automatic! -/
theorem plus5_basins_not_kAutomatic_all_bases {t k : ℕ} (ht : t = 1 ∨ t = 19 ∨ t = 23)
    (hk : 2 ≤ k) (hcob2 : MultIndep 2 k → CobhamTheorem 2 k) (hcob32 : CobhamTheorem 3 2) :
    ¬ IsKAutomatic k (plus5Ind t) := by
  by_cases hpow : ∃ m : ℕ, k = 2 ^ m
  · obtain ⟨m, rfl⟩ := hpow
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> omega
    intro hauto
    exact plus5_basin_not_twoAutomatic ht hcob32 (isKAutomatic_of_pow (by norm_num) hm hauto)
  · intro hauto
    obtain ⟨p, hp, hcyc⟩ := plus5_target_period ht
    have hind : MultIndep 2 k := (multIndep_two_iff hk).mpr hpow
    obtain ⟨a, r, -, hper, hcop⟩ :=
      dilation_invariance_periodic_section hind (hcob2 hind)
        (by decide : Nat.Prime 5) (by decide) hauto (plus5Ind_two_mul hp hcyc)
    obtain ⟨x0, M, _, hM, h5x0, hconst⟩ :=
      const_on_prog_of_ultimatelyPeriodic_coprime (Nat.pow_pos (by omega : 0 < k)) hper hcop
    exact plus5Ind_not_const_on_coprime_prog ht hM h5x0 hconst

end Collatz.Wave14.DilationInvariance

/-! ## Section 6: Axiom Audit (`#print axioms` on EVERY public theorem/lemma) -/

#print axioms Collatz.Wave14.DilationInvariance.multIndep_two_iff
#print axioms Collatz.Wave14.DilationInvariance.multIndep_three_pow_two
#print axioms Collatz.Wave14.DilationInvariance.multIndep_three_two
#print axioms Collatz.Wave14.DilationInvariance.finite_range_of_isKAutomatic
#print axioms Collatz.Wave14.DilationInvariance.kKernel_section_subset
#print axioms Collatz.Wave14.DilationInvariance.isKAutomatic_of_mem_kKernel
#print axioms Collatz.Wave14.DilationInvariance.isKAutomatic_of_pow
#print axioms Collatz.Wave14.DilationInvariance.isKAutomatic_shiftWith
#print axioms Collatz.Wave14.DilationInvariance.isKAutomatic_pos_indicator
#print axioms Collatz.Wave14.DilationInvariance.const_on_prog_of_ultimatelyPeriodic
#print axioms Collatz.Wave14.DilationInvariance.const_on_prog_of_ultimatelyPeriodic_coprime
#print axioms Collatz.Wave14.DilationInvariance.dilation_invariance_bi_automatic
#print axioms Collatz.Wave14.DilationInvariance.dilation_invariance_periodic_section
#print axioms Collatz.Wave14.DilationInvariance.dilation_invariance_pow_periodic_section
#print axioms Collatz.Wave14.DilationInvariance.dilation_invariance_periodic_section_unrestricted
#print axioms Collatz.Wave14.DilationInvariance.T17_even
#print axioms Collatz.Wave14.DilationInvariance.T17_two_mul
#print axioms Collatz.Wave14.DilationInvariance.T17_odd_mul_three
#print axioms Collatz.Wave14.DilationInvariance.T17_pos
#print axioms Collatz.Wave14.DilationInvariance.T17_lt_of_gt_17
#print axioms Collatz.Wave14.DilationInvariance.T17_cycles
#print axioms Collatz.Wave14.DilationInvariance.T17_dvd17_iff
#print axioms Collatz.Wave14.DilationInvariance.T17_iter_dvd17_iff
#print axioms Collatz.Wave14.DilationInvariance.T17_every_orbit_hits_cycle
#print axioms Collatz.Wave14.DilationInvariance.T17Basin_1_5_disjoint
#print axioms Collatz.Wave14.DilationInvariance.T17_coprime17_hits_1_or_5
#print axioms Collatz.Wave14.DilationInvariance.T17Basin_step_iff
#print axioms Collatz.Wave14.DilationInvariance.f17_two_mul
#print axioms Collatz.Wave14.DilationInvariance.f17_three_mul
#print axioms Collatz.Wave14.DilationInvariance.t17_lemma2
#print axioms Collatz.Wave14.DilationInvariance.t17_lemma3
#print axioms Collatz.Wave14.DilationInvariance.t17_theorem4
#print axioms Collatz.Wave14.DilationInvariance.t17_corollary5
#print axioms Collatz.Wave14.DilationInvariance.t17_not_kAutomatic
#print axioms Collatz.Wave14.DilationInvariance.collatzInd_two_mul
#print axioms Collatz.Wave14.DilationInvariance.collatz_mersenne_iter
#print axioms Collatz.Wave14.DilationInvariance.collatz_mersenne_ind
#print axioms Collatz.Wave14.DilationInvariance.collatz_twoAutomatic_implies_bi_automatic
#print axioms Collatz.Wave14.DilationInvariance.conjecture_of_const_on_prog
#print axioms Collatz.Wave14.DilationInvariance.isKAutomatic_collatzInd_of_conjecture
#print axioms Collatz.Wave14.DilationInvariance.conjecture_iff_kAutomatic_non_pow_two
#print axioms Collatz.Wave14.DilationInvariance.conjecture_iff_twoAutomatic
#print axioms Collatz.Wave14.DilationInvariance.conjecture_iff_kAutomatic_all_bases
#print axioms Collatz.Wave14.DilationInvariance.minusInd_two_mul
#print axioms Collatz.Wave14.DilationInvariance.minus_odd_iter
#print axioms Collatz.Wave14.DilationInvariance.minus_odd_ind
#print axioms Collatz.Wave14.DilationInvariance.minus_twoAutomatic_implies_bi_automatic
#print axioms Collatz.Wave14.DilationInvariance.minusBasin_meets_every_class
#print axioms Collatz.Wave14.DilationInvariance.minus_basin_not_kAutomatic_non_pow_two
#print axioms Collatz.Wave14.DilationInvariance.minus_basin_not_twoAutomatic
#print axioms Collatz.Wave14.DilationInvariance.minus_basins_not_kAutomatic_all_bases
#print axioms Collatz.Wave14.DilationInvariance.plus5Ind_two_mul
#print axioms Collatz.Wave14.DilationInvariance.plus5_odd_iter
#print axioms Collatz.Wave14.DilationInvariance.plus5_odd_ind
#print axioms Collatz.Wave14.DilationInvariance.plus5_basin_meets_every_coprime_class
#print axioms Collatz.Wave14.DilationInvariance.plus5_twoAutomatic_implies_bi_automatic
#print axioms Collatz.Wave14.DilationInvariance.plus5_basin_not_twoAutomatic
#print axioms Collatz.Wave14.DilationInvariance.plus5_basins_not_kAutomatic_all_bases
