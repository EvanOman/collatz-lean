import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.Multiplicity
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Wave 246 — Unconditional Full-Alphabet `q`-Adic Syracuse IFS Injectivity, Sharpened Typical-Set `ESC`, & LTE Linear-Part Separation

This standalone module (`Collatz/Wave246/QAdicSyracuseESC.lean`) formalizes the **100% unconditional**
(zero external hypotheses, zero Tao/Hochman/Shmerkin black boxes, zero custom axioms) $q$-adic
separation geometry of Tao's countable Syracuse iterated function system
$\mathcal{F}_q = \{ f_b(y) = 2^{-b}(1 + q y) : b \in \mathbb{N}_+ \}$ for EVERY odd integer
$q \ge 3$ (prime or composite):

## Main Kernel-Verified Theorems

1. **`wordNum_odd`:**
   For every odd $q \ge 3$, every $m \ge 1$, and every word $u : \mathrm{Fin}\, m \to \mathbb{N}_+$,
   the integer numerator $N(q, u) = \sum_{i < m} q^i 2^{S_m(u) - S_{i+1}(u)}$ is **odd**.

2. **`syracuse_IFS_point_injective` (& `syracuse_IFS_cross_length_collision`):**
   For every odd $q \ge 3$ and every $m \ge 1$, the endpoint map
   $u \mapsto f_u(0) = N(q, u) / 2^{S_m(u)} \in \mathbb{Q}$ is **100% injective on ALL of
   $\mathrm{Fin}\, m \to \mathbb{N}_+$** (zero exact overlaps at any fixed depth $m$), while
   cross-length collisions exist ($f_{(1, 4)}(0) = f_{(3, 1, 1)}(0) = 19/32$ at $q = 3$).

3. **`syracuse_IFS_exact_qadic_ESC`:**
   For every odd $q \ge 3$, every $m \ge 1$, and every distinct pair $u \neq v : \mathrm{Fin}\, m \to \mathbb{N}_+$
   with $S_{\max} = \max(S_m(u), S_m(v))$, the nonzero integer difference $M(q, u, v)$ of
   $f_u(0) - f_v(0) = M(q, u, v) / 2^{S_{\max}}$ satisfies:
   $$0 < |M(q, u, v)| \quad\text{and}\quad (q - 2) \cdot |M(q, u, v)| < 2^{S_{\max} - m}(q^m - 2^m) < q^m \cdot 2^{S_{\max} - m},$$
   yielding for every $k$ with $q^k \mid M(q, u, v)$ the exact $B$-independent bound
   $(q - 2) q^k < q^m 2^{S_{\max} - m}$ and $k < m + (S_{\max} - m)\log_q 2 - \log_q(q - 2)$.

4. **`syracuse_IFS_typical_set_linear_ESC`:**
   Specializing to the exponentially full-mass typical set $S_m(u), S_m(v) \le (2 + \varepsilon) m$
   ($\varepsilon \ge 0$) gives the exact linear $q$-adic Exponential Separation Condition (`ESC`)
   $k < (1 + (1 + \varepsilon)\log_q 2)\, m - \log_q(q - 2) \le (1 + (1 + \varepsilon)\log_q 2)\, m$,
   independent of any alphabet cutoff $B$.

5. **`syracuse_IFS_linear_part_LTE_separation`:**
   For every odd prime $q$, whenever $S_m(u) \neq S_m(v)$ (distinct linear parts), Lifting the
   Exponent proves the exact polynomial $q$-adic linear-part separation
   $v_q(2^{S_m(u)} - 2^{S_m(v)}) \le e_q + v_q(|S_m(u) - S_m(v)|)$
   (where $d_1 = \operatorname{ord}_q(2)$ and $e_q = v_q(2^{d_1} - 1)$), confining exponential
   similarity proximity exclusively to exact same-linear-part translates $S_m(u) = S_m(v)$.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

namespace Collatz.Wave246.QAdicSyracuseESC

/-! ## Section 1: Syracuse IFS Words, Affine Compositions, & Endpoint Numerator `wordNum` -/

/-- Partial sum `S_k(u) = ∑_{i < k} u_i` of a positive word `u : Fin m → ℕ+`. -/
def wordPrefixSum {m : ℕ} (u : Fin m → ℕ+) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.1 < k then (u i : ℕ) else 0

/-- Total sum `S_m(u) = ∑_{i : Fin m} u_i` of a positive word `u : Fin m → ℕ+`. -/
def wordTotalSum {m : ℕ} (u : Fin m → ℕ+) : ℕ :=
  ∑ i : Fin m, (u i : ℕ)

/-- Exact integer numerator `N(q, u) = ∑_{i < m} q^i 2^{S_m(u) - S_{i+1}(u)}`. -/
def wordNum (q : ℕ) {m : ℕ} (u : Fin m → ℕ+) : ℕ :=
  ∑ i : Fin m, q ^ i.1 * 2 ^ (wordTotalSum u - wordPrefixSum u (i.1 + 1))

/-- Exact rational endpoint `f_u(0) = N(q, u) / 2^{S_m(u)} ∈ ℚ`. -/
def wordEndpoint (q : ℕ) {m : ℕ} (u : Fin m → ℕ+) : ℚ :=
  (wordNum q u : ℚ) / (2 : ℚ) ^ (wordTotalSum u)

/-- Single affine generator `f_b(y) = (1 + q y) / 2^b` of Tao's Syracuse IFS `𝓕_q`. -/
def syrGen (q : ℕ) (b : ℕ+) (y : ℚ) : ℚ :=
  (1 + (q : ℚ) * y) / (2 : ℚ) ^ (b : ℕ)

/-- Exact `m`-fold word composition `f_u = f_{u_0} ∘ ⋯ ∘ f_{u_{m-1}}`. -/
def syrWordMap (q : ℕ) : ∀ {m : ℕ}, (Fin m → ℕ+) → ℚ → ℚ
  | 0, _, y => y
  | _ + 1, u, y => syrGen q (u 0) (syrWordMap q (Fin.tail u) y)

/-- Integer difference `M(q, u, v) = 2^{S_max} (f_u(0) - f_v(0))` for equal-length words. -/
def wordDiffInt (q : ℕ) {m : ℕ} (u v : Fin m → ℕ+) : ℤ :=
  let Smax := max (wordTotalSum u) (wordTotalSum v)
  (2 ^ (Smax - wordTotalSum u) * wordNum q u : ℤ) -
  (2 ^ (Smax - wordTotalSum v) * wordNum q v : ℤ)

lemma wordPrefixSum_le_total {m : ℕ} (u : Fin m → ℕ+) (k : ℕ) :
    wordPrefixSum u k ≤ wordTotalSum u := by
  unfold wordPrefixSum wordTotalSum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> omega

lemma wordPrefixSum_eq_total {m : ℕ} (u : Fin m → ℕ+) {k : ℕ} (hk : m ≤ k) :
    wordPrefixSum u k = wordTotalSum u := by
  unfold wordPrefixSum wordTotalSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (lt_of_lt_of_le i.2 hk)]

lemma wordTotalSum_ge_len {m : ℕ} (u : Fin m → ℕ+) : m ≤ wordTotalSum u := by
  unfold wordTotalSum
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (u i : ℕ) := Finset.sum_le_sum fun i _ => (u i).pos

lemma wordPrefixSum_ge_min {m : ℕ} (u : Fin m → ℕ+) {k : ℕ} (hk : k ≤ m) :
    k ≤ wordPrefixSum u k := by
  unfold wordPrefixSum
  have h1 : k = (Finset.univ.filter (fun i : Fin m => i.1 < k)).card := by
    have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        have hak : a < k := Finset.mem_range.mp ha
        exact ⟨⟨a, lt_of_lt_of_le hak hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak⟩, rfl⟩
    rw [hbij, Finset.card_range]
  calc k = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, ← h1]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (u i : ℕ) :=
        Finset.sum_le_sum fun i _ => (u i).pos
    _ = ∑ i : Fin m, if i.1 < k then (u i : ℕ) else 0 := by rw [Finset.sum_filter]

lemma wordTotalSum_succ {m : ℕ} (u : Fin (m + 1) → ℕ+) :
    wordTotalSum u = wordTotalSum (Fin.init u) + (u (Fin.last m) : ℕ) := by
  unfold wordTotalSum
  rw [Fin.sum_univ_castSucc]
  rfl

lemma wordTotalSum_cons {m : ℕ} (u : Fin (m + 1) → ℕ+) :
    wordTotalSum u = (u 0 : ℕ) + wordTotalSum (Fin.tail u) := by
  unfold wordTotalSum
  rw [Fin.sum_univ_succ]
  rfl

lemma wordPrefixSum_succ_castSucc {m : ℕ} (u : Fin (m + 1) → ℕ+) (i : Fin m) :
    wordPrefixSum u (i.castSucc.1 + 1) = wordPrefixSum (Fin.init u) (i.1 + 1) := by
  unfold wordPrefixSum
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last m).1 < i.castSucc.1 + 1 := by
    simp only [Fin.val_last, Fin.val_castSucc]; omega
  rw [ite_eq_right hlast, add_zero]
  rfl

lemma wordPrefixSum_tail_succ {m : ℕ} (u : Fin (m + 1) → ℕ+) (i : Fin m) :
    wordPrefixSum u (i.succ.1 + 1) = (u 0 : ℕ) + wordPrefixSum (Fin.tail u) (i.1 + 1) := by
  unfold wordPrefixSum
  rw [Fin.sum_univ_succ]
  have h0 : (0 : Fin (m + 1)).1 < i.succ.1 + 1 := by simp
  rw [ite_eq_left h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.tail]

/-- Fundamental peeling recurrence on the last coordinate:
`N(q, u) = 2^{u_{m}} * N(q, Fin.init u) + q^m`. -/
lemma wordNum_succ (q : ℕ) {m : ℕ} (u : Fin (m + 1) → ℕ+) :
    wordNum q u = 2 ^ (u (Fin.last m) : ℕ) * wordNum q (Fin.init u) + q ^ m := by
  unfold wordNum
  rw [Fin.sum_univ_castSucc]
  have hlast : wordTotalSum u - wordPrefixSum u (m + 1) = 0 := by
    rw [wordPrefixSum_eq_total u le_rfl, Nat.sub_self]
  rw [Fin.val_last, hlast, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordTotalSum_succ u, wordPrefixSum_succ_castSucc u i]
  have hle : wordPrefixSum (Fin.init u) (i.1 + 1) ≤ wordTotalSum (Fin.init u) :=
    wordPrefixSum_le_total (Fin.init u) (i.1 + 1)
  have hsub :
      wordTotalSum (Fin.init u) + (u (Fin.last m) : ℕ) - wordPrefixSum (Fin.init u) (i.1 + 1) =
        (wordTotalSum (Fin.init u) - wordPrefixSum (Fin.init u) (i.1 + 1)) +
        (u (Fin.last m) : ℕ) := by omega
  rw [Fin.val_castSucc, hsub, pow_add]
  ring

/-- Head peeling recurrence: `N(q, u) = 2^{S(tail u)} + q * N(q, tail u)`. -/
lemma wordNum_cons (q : ℕ) {m : ℕ} (u : Fin (m + 1) → ℕ+) :
    wordNum q u = 2 ^ (wordTotalSum (Fin.tail u)) + q * wordNum q (Fin.tail u) := by
  unfold wordNum
  rw [Fin.sum_univ_succ]
  have h0_pre : wordPrefixSum u (0 + 1) = (u 0 : ℕ) := by
    unfold wordPrefixSum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, zero_lt_one, ↓reduceIte]
    have hrest : ∑ x : Fin m, (if (x.succ : Fin (m + 1)).1 < 1 then (u x.succ : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right (by simp)]
    rw [hrest, add_zero]
  rw [Fin.val_zero, pow_zero, one_mul, h0_pre, wordTotalSum_cons u, Nat.add_sub_cancel_left]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wordPrefixSum_tail_succ u i, Fin.val_succ, pow_succ', Nat.add_sub_add_left]
  ring

/-- Exact affine formula for the `m`-fold Syracuse IFS composition `syrWordMap q u y`. -/
theorem syrWordMap_eq_affine (q : ℕ) :
    ∀ {m : ℕ} (u : Fin m → ℕ+) (y : ℚ),
      syrWordMap q u y =
        ((q : ℚ) ^ m / (2 : ℚ) ^ (wordTotalSum u)) * y + wordEndpoint q u
  | 0, u, y => by
    simp [syrWordMap, wordEndpoint, wordNum, wordTotalSum]
  | m + 1, u, y => by
    simp only [syrWordMap, syrGen]
    rw [syrWordMap_eq_affine q (Fin.tail u) y]
    unfold wordEndpoint
    rw [wordTotalSum_cons u, wordNum_cons q u]
    push_cast
    rw [pow_add, pow_succ']
    have h2u : (2 : ℚ) ^ (u 0 : ℕ) ≠ 0 := by positivity
    have h2t : (2 : ℚ) ^ (wordTotalSum (Fin.tail u)) ≠ 0 := by positivity
    field_simp [h2u, h2t]
    ring

/-- The endpoint `wordEndpoint q u` equals `syrWordMap q u 0`. -/
theorem syrWordMap_zero (q : ℕ) {m : ℕ} (u : Fin m → ℕ+) :
    syrWordMap q u 0 = wordEndpoint q u := by
  rw [syrWordMap_eq_affine, mul_zero, zero_add]

/-- The endpoint `wordEndpoint q u` equals the explicit series `∑ i, q^i / 2^{S_{i+1}(u)}`. -/
theorem wordEndpoint_eq_sum (q : ℕ) {m : ℕ} (u : Fin m → ℕ+) :
    wordEndpoint q u = ∑ i : Fin m, (q : ℚ) ^ i.1 / (2 : ℚ) ^ (wordPrefixSum u (i.1 + 1)) := by
  unfold wordEndpoint wordNum
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have hle : wordPrefixSum u (i.1 + 1) ≤ wordTotalSum u := wordPrefixSum_le_total u (i.1 + 1)
  have hpow : (2 : ℚ) ^ (wordTotalSum u) =
      (2 : ℚ) ^ (wordTotalSum u - wordPrefixSum u (i.1 + 1)) *
      (2 : ℚ) ^ (wordPrefixSum u (i.1 + 1)) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have h1 : (2 : ℚ) ^ (wordTotalSum u - wordPrefixSum u (i.1 + 1)) ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ (wordPrefixSum u (i.1 + 1)) ≠ 0 := by positivity
  field_simp [h1, h2]

/-! ## Section 2: `wordNum_odd` & 5-Line Full-Alphabet Injectivity (`syracuse_IFS_point_injective`) -/

/-- **Theorem 1 (`wordNum_odd`):**
For every odd `q`, every `m ≥ 1`, and every word `u : Fin m → ℕ+`, `wordNum q u` is **odd**. -/
theorem wordNum_odd {q m : ℕ} (hq_odd : q % 2 = 1) (hm : 1 ≤ m) (u : Fin m → ℕ+) :
    Odd (wordNum q u) := by
  cases m with
  | zero => omega
  | succ n =>
    rw [wordNum_succ q u]
    have hq_pow_odd : Odd (q ^ n) := (Nat.odd_iff.mpr hq_odd).pow
    have h2_even : Even (2 ^ (u (Fin.last n) : ℕ) * wordNum q (Fin.init u)) := by
      have hpos : 1 ≤ (u (Fin.last n) : ℕ) := (u (Fin.last n)).pos
      have h2 : 2 ∣ 2 ^ (u (Fin.last n) : ℕ) := dvd_pow_self 2 (by omega)
      exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left h2 _)
    exact Even.add_odd h2_even hq_pow_odd

private lemma pow_two_mul_odd_eq {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := by obtain ⟨k, rfl⟩ := hx; omega
  have hy0 : y ≠ 0 := by obtain ⟨k, rfl⟩ := hy; omega
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : 2 ∣ x := by
        have hrew : 2 ^ a * x = 2 ^ a * (2 ^ (b - a) * y) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact h
        have hx' : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (by positivity) hrew
        rw [hx']
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y
      obtain ⟨k, rfl⟩ := hx; omega
    · have h2 : 2 ∣ y := by
        have hrew : 2 ^ b * (2 ^ (a - b) * x) = 2 ^ b * y := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact h
        have hy' : y = 2 ^ (a - b) * x := (Nat.eq_of_mul_eq_mul_left (by positivity) hrew).symm
        rw [hy']
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) x
      obtain ⟨k, rfl⟩ := hy; omega
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private lemma wordNum_eq_imp_eq_succ {q : ℕ} (hq_odd : q % 2 = 1) :
    ∀ n : ℕ, ∀ {u v : Fin (n + 1) → ℕ+},
      wordTotalSum u = wordTotalSum v → wordNum q u = wordNum q v → u = v
  | 0, u, v, hS, _ => by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hu : wordTotalSum u = (u 0 : ℕ) := by simp [wordTotalSum]
    have hv : wordTotalSum v = (v 0 : ℕ) := by simp [wordTotalSum]
    rw [hu, hv] at hS
    exact PNat.eq hS
  | k + 1, u, v, hS, hN => by
    rw [wordNum_succ q u, wordNum_succ q v] at hN
    have hmul : 2 ^ (u (Fin.last (k + 1)) : ℕ) * wordNum q (Fin.init u) =
        2 ^ (v (Fin.last (k + 1)) : ℕ) * wordNum q (Fin.init v) := by omega
    have hu_odd : Odd (wordNum q (Fin.init u)) := wordNum_odd hq_odd (by omega) (Fin.init u)
    have hv_odd : Odd (wordNum q (Fin.init v)) := wordNum_odd hq_odd (by omega) (Fin.init v)
    obtain ⟨hlast_nat, hN_init⟩ := pow_two_mul_odd_eq hu_odd hv_odd hmul
    have hlast : u (Fin.last (k + 1)) = v (Fin.last (k + 1)) := PNat.eq hlast_nat
    have hS_init : wordTotalSum (Fin.init u) = wordTotalSum (Fin.init v) := by
      rw [wordTotalSum_succ u, wordTotalSum_succ v, hlast_nat] at hS
      omega
    have hinit : Fin.init u = Fin.init v := wordNum_eq_imp_eq_succ hq_odd k hS_init hN_init
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · exact congrFun hinit j

private lemma wordNum_eq_imp_eq {q : ℕ} (hq_odd : q % 2 = 1) {m : ℕ} (hm : 1 ≤ m)
    {u v : Fin m → ℕ+} (hS : wordTotalSum u = wordTotalSum v)
    (hN : wordNum q u = wordNum q v) : u = v := by
  cases m with
  | zero => omega
  | succ n => exact wordNum_eq_imp_eq_succ hq_odd n hS hN

/-- **Theorem 2 (`syracuse_IFS_point_injective`, 5-Line Full-Alphabet Injectivity):**
For EVERY odd `q ≥ 3` and EVERY depth `m ≥ 1`, the endpoint map `u ↦ f_u(0) = wordEndpoint q u`
is **100% injective on ALL of `Fin m → ℕ+`** (zero exact overlaps at any depth!). -/
theorem syracuse_IFS_point_injective {q m : ℕ} (_hq_ge : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hm : 1 ≤ m) :
    Function.Injective (wordEndpoint q : (Fin m → ℕ+) → ℚ) := by
  intro u v hEq
  unfold wordEndpoint at hEq
  have h2u : (2 : ℚ) ^ (wordTotalSum u) ≠ 0 := by positivity
  have h2v : (2 : ℚ) ^ (wordTotalSum v) ≠ 0 := by positivity
  have hcrossQ : (wordNum q u : ℚ) * (2 : ℚ) ^ (wordTotalSum v) =
      (wordNum q v : ℚ) * (2 : ℚ) ^ (wordTotalSum u) := by
    exact (div_eq_div_iff h2u h2v).mp hEq
  have hcross : 2 ^ (wordTotalSum v) * wordNum q u = 2 ^ (wordTotalSum u) * wordNum q v := by
    have : ((wordNum q u * 2 ^ wordTotalSum v : ℕ) : ℚ) =
        ((wordNum q v * 2 ^ wordTotalSum u : ℕ) : ℚ) := by push_cast; exact hcrossQ
    have hnat : wordNum q u * 2 ^ wordTotalSum v = wordNum q v * 2 ^ wordTotalSum u := by
      exact_mod_cast this
    linarith
  have hu_odd : Odd (wordNum q u) := wordNum_odd hq_odd hm u
  have hv_odd : Odd (wordNum q v) := wordNum_odd hq_odd hm v
  obtain ⟨hS_symm, hN⟩ := pow_two_mul_odd_eq hu_odd hv_odd hcross
  exact wordNum_eq_imp_eq hq_odd hm hS_symm.symm hN

/-- Equal depth is strictly necessary: explicit cross-length collision at `q = 3`,
`f_{(1, 4)}(0) = f_{(3, 1, 1)}(0) = 19/32`. -/
theorem syracuse_IFS_cross_length_collision :
    wordEndpoint 3 ![⟨1, by decide⟩, ⟨4, by decide⟩] =
      wordEndpoint 3 ![⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] ∧
    wordEndpoint 3 ![⟨1, by decide⟩, ⟨4, by decide⟩] = 19 / 32 := by
  constructor
  · simp [wordEndpoint, wordNum, wordTotalSum, wordPrefixSum, Fin.sum_univ_two, Fin.sum_univ_three]
  · simp [wordEndpoint, wordNum, wordTotalSum, wordPrefixSum, Fin.sum_univ_two]
    norm_num

/-! ## Section 3: Exact Sharpened `q`-Adic `ESC` & `B`-Independent Typical-Set Linear `ESC` -/

private lemma geom_two_q_identity {q : ℕ} (hq : 3 ≤ q) :
    ∀ m : ℕ, (q - 2) * ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - 1 - i) = q ^ m - 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift : ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - i) =
        2 * ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hexp : m - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, mul_add, ← mul_assoc, mul_comm (q - 2) 2, mul_assoc, geom_two_q_identity hq m]
    have h2le : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have h2le1 : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    zify [h2le, h2le1, show 2 ≤ q by omega]
    rw [pow_succ, pow_succ]
    ring

lemma wordNum_pos_and_upper_bound {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) (u : Fin m → ℕ+) :
    0 < wordNum q u ∧
    (q - 2) * wordNum q u ≤ 2 ^ (wordTotalSum u - m) * (q ^ m - 2 ^ m) := by
  constructor
  · have hS0 : 0 < m := by omega
    have h0 : 0 < q ^ (⟨0, hS0⟩ : Fin m).1 *
        2 ^ (wordTotalSum u - wordPrefixSum u ((⟨0, hS0⟩ : Fin m).1 + 1)) := by positivity
    unfold wordNum
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun i : Fin m =>
        q ^ i.1 * 2 ^ (wordTotalSum u - wordPrefixSum u (i.1 + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hS0⟩ : Fin m)))
  · have hsum_le : wordNum q u ≤
        2 ^ (wordTotalSum u - m) * ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      unfold wordNum
      rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ (wordTotalSum u - m) * (q ^ i * 2 ^ (m - 1 - i))) m]
      refine Finset.sum_le_sum fun i _ => ?_
      have hpre : i.1 + 1 ≤ wordPrefixSum u (i.1 + 1) := wordPrefixSum_ge_min u (by omega)
      have htot : m ≤ wordTotalSum u := wordTotalSum_ge_len u
      have hexp : wordTotalSum u - wordPrefixSum u (i.1 + 1) ≤
          (wordTotalSum u - m) + (m - 1 - i.1) := by omega
      calc q ^ i.1 * 2 ^ (wordTotalSum u - wordPrefixSum u (i.1 + 1))
          ≤ q ^ i.1 * 2 ^ ((wordTotalSum u - m) + (m - 1 - i.1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
        _ = 2 ^ (wordTotalSum u - m) * (q ^ i.1 * 2 ^ (m - 1 - i.1)) := by
            rw [pow_add]; ring
    calc (q - 2) * wordNum q u
        ≤ (q - 2) * (2 ^ (wordTotalSum u - m) * ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - 1 - i)) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = 2 ^ (wordTotalSum u - m) * ((q - 2) * ∑ i ∈ Finset.range m, q ^ i * 2 ^ (m - 1 - i)) := by
          ring
      _ = 2 ^ (wordTotalSum u - m) * (q ^ m - 2 ^ m) := by rw [geom_two_q_identity hq m]

lemma wordEndpoint_sub_eq_wordDiffInt (q : ℕ) {m : ℕ} (u v : Fin m → ℕ+) :
    wordEndpoint q u - wordEndpoint q v =
      (wordDiffInt q u v : ℚ) / (2 : ℚ) ^ (max (wordTotalSum u) (wordTotalSum v)) := by
  unfold wordEndpoint wordDiffInt
  set Smax := max (wordTotalSum u) (wordTotalSum v)
  have hu_le : wordTotalSum u ≤ Smax := le_max_left _ _
  have hv_le : wordTotalSum v ≤ Smax := le_max_right _ _
  have h2u : (2 : ℚ) ^ (wordTotalSum u) ≠ 0 := by positivity
  have h2v : (2 : ℚ) ^ (wordTotalSum v) ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ Smax ≠ 0 := by positivity
  have hpowu : (2 : ℚ) ^ Smax = (2 : ℚ) ^ (Smax - wordTotalSum u) * (2 : ℚ) ^ (wordTotalSum u) := by
    rw [← pow_add, Nat.sub_add_cancel hu_le]
  have hpowv : (2 : ℚ) ^ Smax = (2 : ℚ) ^ (Smax - wordTotalSum v) * (2 : ℚ) ^ (wordTotalSum v) := by
    rw [← pow_add, Nat.sub_add_cancel hv_le]
  push_cast
  rw [sub_div]
  congr 1
  · rw [hpowu]; field_simp [h2u]
  · rw [hpowv]; field_simp [h2v]

/-- **Theorem 3 (`syracuse_IFS_exact_qadic_ESC`, Exact Sharpened `q`-Adic Separation Bound):**
For EVERY odd `q ≥ 3`, EVERY depth `m ≥ 1`, and EVERY pair of distinct words `u ≠ v : Fin m → ℕ+`:
1. `wordEndpoint q u - wordEndpoint q v = (wordDiffInt q u v : ℚ) / 2 ^ Smax`,
2. `0 < (wordDiffInt q u v).natAbs`,
3. `(q - 2) * (wordDiffInt q u v).natAbs < 2 ^ (Smax - m) * (q ^ m - 2 ^ m) < q ^ m * 2 ^ (Smax - m)`,
4. For every `k : ℕ` with `(q : ℤ) ^ k ∣ wordDiffInt q u v`,
   `(q - 2) * q ^ k < q ^ m * 2 ^ (Smax - m)` AND
   `(k : ℝ) < m + (Smax - m) * log_q(2) - log_q(q - 2)`. -/
theorem syracuse_IFS_exact_qadic_ESC {q m : ℕ} (hq_ge : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hm : 1 ≤ m) {u v : Fin m → ℕ+} (huv : u ≠ v) :
    let Smax := max (wordTotalSum u) (wordTotalSum v)
    let M := wordDiffInt q u v
    wordEndpoint q u - wordEndpoint q v = (M : ℚ) / (2 : ℚ) ^ Smax ∧
    0 < M.natAbs ∧
    (q - 2) * M.natAbs < 2 ^ (Smax - m) * (q ^ m - 2 ^ m) ∧
    (q - 2) * M.natAbs < q ^ m * 2 ^ (Smax - m) ∧
    (∀ k : ℕ, (q : ℤ) ^ k ∣ M →
      (q - 2) * q ^ k < q ^ m * 2 ^ (Smax - m) ∧
      (k : ℝ) < (m : ℝ) + ((Smax - m : ℕ) : ℝ) * Real.logb (q : ℝ) 2 -
        Real.logb (q : ℝ) ((q - 2 : ℕ) : ℝ)) := by
  set Smax := max (wordTotalSum u) (wordTotalSum v)
  set M := wordDiffInt q u v
  have hsub : wordEndpoint q u - wordEndpoint q v = (M : ℚ) / (2 : ℚ) ^ Smax :=
    wordEndpoint_sub_eq_wordDiffInt q u v
  have hM_ne : M ≠ 0 := by
    intro h0
    have heq : wordEndpoint q u = wordEndpoint q v := by
      have : wordEndpoint q u - wordEndpoint q v = 0 := by rw [hsub, h0]; simp
      linarith
    exact huv (syracuse_IFS_point_injective hq_ge hq_odd hm heq)
  have hM_pos : 0 < M.natAbs := Int.natAbs_pos.mpr hM_ne
  obtain ⟨hu_pos, hu_ub⟩ := wordNum_pos_and_upper_bound hq_ge hm u
  obtain ⟨hv_pos, hv_ub⟩ := wordNum_pos_and_upper_bound hq_ge hm v
  set A : ℕ := 2 ^ (Smax - wordTotalSum u) * wordNum q u
  set B : ℕ := 2 ^ (Smax - wordTotalSum v) * wordNum q v
  have hA_pos : 0 < A := Nat.mul_pos (by positivity) hu_pos
  have hB_pos : 0 < B := Nat.mul_pos (by positivity) hv_pos
  have hA_ub : (q - 2) * A ≤ 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by
    have hu_le : wordTotalSum u ≤ Smax := le_max_left _ _
    have hm_le : m ≤ wordTotalSum u := wordTotalSum_ge_len u
    have hexp : (Smax - wordTotalSum u) + (wordTotalSum u - m) = Smax - m := by omega
    calc (q - 2) * A = 2 ^ (Smax - wordTotalSum u) * ((q - 2) * wordNum q u) := by
          dsimp only [A]; ring
      _ ≤ 2 ^ (Smax - wordTotalSum u) * (2 ^ (wordTotalSum u - m) * (q ^ m - 2 ^ m)) :=
          Nat.mul_le_mul_left _ hu_ub
      _ = 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by rw [← mul_assoc, ← pow_add, hexp]
  have hB_ub : (q - 2) * B ≤ 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by
    have hv_le : wordTotalSum v ≤ Smax := le_max_right _ _
    have hm_le : m ≤ wordTotalSum v := wordTotalSum_ge_len v
    have hexp : (Smax - wordTotalSum v) + (wordTotalSum v - m) = Smax - m := by omega
    calc (q - 2) * B = 2 ^ (Smax - wordTotalSum v) * ((q - 2) * wordNum q v) := by
          dsimp only [B]; ring
      _ ≤ 2 ^ (Smax - wordTotalSum v) * (2 ^ (wordTotalSum v - m) * (q ^ m - 2 ^ m)) :=
          Nat.mul_le_mul_left _ hv_ub
      _ = 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by rw [← mul_assoc, ← pow_add, hexp]
  have hM_lt_max : M.natAbs < max A B := by
    have hMeq : M = (A : ℤ) - (B : ℤ) := rfl
    rw [hMeq]
    omega
  have hsharp : (q - 2) * M.natAbs < 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by
    have hq2 : 0 < q - 2 := by omega
    have h1 : (q - 2) * M.natAbs < (q - 2) * max A B := Nat.mul_lt_mul_of_pos_left hM_lt_max hq2
    have h2 : (q - 2) * max A B ≤ 2 ^ (Smax - m) * (q ^ m - 2 ^ m) := by
      rcases le_total A B with hAB | hBA
      · rw [max_eq_right hAB]; exact hB_ub
      · rw [max_eq_left hBA]; exact hA_ub
    exact lt_of_lt_of_le h1 h2
  have hloose : (q - 2) * M.natAbs < q ^ m * 2 ^ (Smax - m) := by
    have hlt : q ^ m - 2 ^ m < q ^ m := Nat.sub_lt (by positivity) (by positivity)
    have hle : 2 ^ (Smax - m) * (q ^ m - 2 ^ m) < 2 ^ (Smax - m) * q ^ m :=
      Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    linarith
  refine ⟨hsub, hM_pos, hsharp, hloose, ?_⟩
  intro k hk
  have hqk_dvd : q ^ k ∣ M.natAbs := by
    have h1 : ((q ^ k : ℕ) : ℤ) ∣ M := by simpa using hk
    exact Int.ofNat_dvd_left.mp h1
  have hqk_le : q ^ k ≤ M.natAbs := Nat.le_of_dvd hM_pos hqk_dvd
  have hnat_bound : (q - 2) * q ^ k < q ^ m * 2 ^ (Smax - m) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hqk_le) hloose
  refine ⟨hnat_bound, ?_⟩
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqR0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq2R0 : (0 : ℝ) < ((q - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 2)
  have hreal : ((q - 2 : ℕ) : ℝ) * (q : ℝ) ^ k < (q : ℝ) ^ m * (2 : ℝ) ^ (Smax - m) := by
    exact_mod_cast hnat_bound
  have hlog : Real.logb (q : ℝ) (((q - 2 : ℕ) : ℝ) * (q : ℝ) ^ k) <
      Real.logb (q : ℝ) ((q : ℝ) ^ m * (2 : ℝ) ^ (Smax - m)) :=
    Real.logb_lt_logb hqR1 (by positivity) hreal
  rw [Real.logb_mul hq2R0.ne' (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hqR1] at hlog
  linarith

/-- **Theorem 4 (`syracuse_IFS_typical_set_linear_ESC`, `B`-Independent Typical-Set Linear `ESC`):**
On the exponentially full-mass full-alphabet typical set
`Ω_m(ε) = { u : Fin m → ℕ+ | S_m(u) ≤ (2 + ε) * m }` (`ε ≥ 0`), EVERY distinct pair `u ≠ v`
obeys the uniform **`B`-independent** linear `q`-adic Exponential Separation bound:
`k < (1 + (1 + ε) * log_q 2) * m - log_q (q - 2) ≤ (1 + (1 + ε) * log_q 2) * m`. -/
theorem syracuse_IFS_typical_set_linear_ESC {q m : ℕ} (hq_ge : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hm : 1 ≤ m) {ε : ℝ} (_hε : 0 ≤ ε)
    {u v : Fin m → ℕ+} (huv : u ≠ v)
    (hu : (wordTotalSum u : ℝ) ≤ (2 + ε) * (m : ℝ))
    (hv : (wordTotalSum v : ℝ) ≤ (2 + ε) * (m : ℝ))
    {k : ℕ} (hk : (q : ℤ) ^ k ∣ wordDiffInt q u v) :
    (k : ℝ) < (1 + (1 + ε) * Real.logb (q : ℝ) 2) * (m : ℝ) -
      Real.logb (q : ℝ) ((q - 2 : ℕ) : ℝ) ∧
    (k : ℝ) < (1 + (1 + ε) * Real.logb (q : ℝ) 2) * (m : ℝ) := by
  have hESC := (syracuse_IFS_exact_qadic_ESC hq_ge hq_odd hm huv).2.2.2.2 k hk
  set Smax := max (wordTotalSum u) (wordTotalSum v)
  have hSmax_le : (Smax : ℝ) ≤ (2 + ε) * (m : ℝ) := by
    dsimp only [Smax]
    rw [Nat.cast_max]
    exact max_le hu hv
  have hm_le_Smax : m ≤ Smax := le_trans (wordTotalSum_ge_len u) (le_max_left _ _)
  have hdiff_le : ((Smax - m : ℕ) : ℝ) ≤ (1 + ε) * (m : ℝ) := by
    rw [Nat.cast_sub hm_le_Smax]
    linarith
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog2_nonneg : 0 ≤ Real.logb (q : ℝ) 2 := Real.logb_nonneg hqR1 (by norm_num)
  have hlogq2_nonneg : 0 ≤ Real.logb (q : ℝ) ((q - 2 : ℕ) : ℝ) :=
    Real.logb_nonneg hqR1 (by exact_mod_cast (by omega : 1 ≤ q - 2))
  have hmul : ((Smax - m : ℕ) : ℝ) * Real.logb (q : ℝ) 2 ≤
      (1 + ε) * (m : ℝ) * Real.logb (q : ℝ) 2 :=
    mul_le_mul_of_nonneg_right hdiff_le hlog2_nonneg
  have h1 : (k : ℝ) < (1 + (1 + ε) * Real.logb (q : ℝ) 2) * (m : ℝ) -
      Real.logb (q : ℝ) ((q - 2 : ℕ) : ℝ) := by linarith [hESC.2]
  exact ⟨h1, by linarith⟩

/-! ## Section 4: Exact Lifting-The-Exponent (LTE) Polynomial Linear-Part Separation -/

private lemma geom_sum_mod_sq {q a : ℕ} (hq : Nat.Prime q) (hq_odd : q % 2 = 1)
    (ha : q ∣ a - 1) (ha1 : 1 ≤ a) :
    q ∣ (∑ i ∈ Finset.range q, a ^ i) ∧ ¬ q ^ 2 ∣ (∑ i ∈ Finset.range q, a ^ i) := by
  obtain ⟨t, ht⟩ := ha
  have ha_eq : a = 1 + q * t := by omega
  have hpow_mod : ∀ i : ℕ, (q : ℤ) ^ 2 ∣ ((a : ℤ) ^ i - (1 + (i : ℤ) * (q : ℤ) * (t : ℤ))) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hrew : (a : ℤ) ^ (i + 1) - (1 + ((i + 1 : ℕ) : ℤ) * (q : ℤ) * (t : ℤ)) =
          (a : ℤ) * ((a : ℤ) ^ i - (1 + (i : ℤ) * (q : ℤ) * (t : ℤ))) +
          (q : ℤ) ^ 2 * ((i : ℤ) * (t : ℤ) ^ 2) := by
        have haZ : (a : ℤ) = 1 + (q : ℤ) * (t : ℤ) := by exact_mod_cast ha_eq
        rw [pow_succ', haZ]
        push_cast
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
  have hsum_mod : (q : ℤ) ^ 2 ∣
      ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) -
      ∑ i ∈ Finset.range q, (1 + (i : ℤ) * (q : ℤ) * (t : ℤ)) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    simpa [Nat.cast_pow] using hpow_mod i
  have hsum_lin : ∑ i ∈ Finset.range q, (1 + (i : ℤ) * (q : ℤ) * (t : ℤ)) =
      (q : ℤ) + (q : ℤ) * (t : ℤ) * ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hq_dvd_tri : q ∣ ∑ i ∈ Finset.range q, i := by
    have h2 : 2 * ∑ i ∈ Finset.range q, i = q * (q - 1) := by
      have := Finset.sum_range_id_mul_two q
      omega
    have hq1_even : 2 ∣ q - 1 := by omega
    obtain ⟨c, hc⟩ := hq1_even
    refine ⟨c, ?_⟩
    have : 2 * ∑ i ∈ Finset.range q, i = 2 * (q * c) := by rw [h2, hc]; ring
    omega
  have hq2_tri : (q : ℤ) ^ 2 ∣ (q : ℤ) * (t : ℤ) * ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by
    obtain ⟨c, hc⟩ := hq_dvd_tri
    refine ⟨(t : ℤ) * (c : ℤ), ?_⟩
    rw [hc]; push_cast; ring
  have hcongr_q : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) - (q : ℤ) := by
    rw [hsum_lin] at hsum_mod
    have hrew : ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) - (q : ℤ) =
        (((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) -
          ((q : ℤ) + (q : ℤ) * (t : ℤ) * ((∑ i ∈ Finset.range q, i : ℕ) : ℤ))) +
        (q : ℤ) * (t : ℤ) * ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by ring
    rw [hrew]
    exact dvd_add hsum_mod hq2_tri
  constructor
  · have h1 : (q : ℤ) ∣ ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) - (q : ℤ) :=
      dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hcongr_q
    have h2 : (q : ℤ) ∣ ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) := by
      simpa using dvd_add h1 (dvd_refl (q : ℤ))
    exact Int.ofNat_dvd.mp h2
  · intro h2
    have h2Z : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, a ^ i : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hq2_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      simpa using dvd_sub h2Z hcongr_q
    have hq2_qN : q ^ 2 ∣ q := by exact_mod_cast hq2_q
    have hle := Nat.le_of_dvd hq.pos hq2_qN
    have := hq.two_le
    nlinarith

private lemma geom_sum_not_dvd_of_not_dvd {q a n : ℕ} (ha : q ∣ a - 1) (ha1 : 1 ≤ a)
    (hn : ¬ q ∣ n) : ¬ q ∣ (∑ i ∈ Finset.range n, a ^ i) := by
  have hmod : ∀ i : ℕ, (q : ℤ) ∣ (a : ℤ) ^ i - 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have haZ : (q : ℤ) ∣ (a : ℤ) - 1 := by
        have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        rw [← this]; exact Int.ofNat_dvd.mpr ha
      have hrew : (a : ℤ) ^ (i + 1) - 1 = (a : ℤ) * ((a : ℤ) ^ i - 1) + ((a : ℤ) - 1) := by
        rw [pow_succ']; ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right ih _) haZ
  have hsum : (q : ℤ) ∣ ((∑ i ∈ Finset.range n, a ^ i : ℕ) : ℤ) - (n : ℤ) := by
    have hn_eq : (n : ℤ) = ∑ _i ∈ Finset.range n, (1 : ℤ) := by simp
    rw [Nat.cast_sum, hn_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => by simpa [Nat.cast_pow] using hmod i
  intro hd
  have hdZ : (q : ℤ) ∣ ((∑ i ∈ Finset.range n, a ^ i : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd
  have hqnZ : (q : ℤ) ∣ (n : ℤ) := by simpa using dvd_sub hdZ hsum
  exact hn (Int.ofNat_dvd.mp hqnZ)

private lemma nat_pow_sub_one_eq_mul_geom_sum {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    a ^ n - 1 = (a - 1) * ∑ i ∈ Finset.range n, a ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have h1 : 1 ≤ a ^ n := Nat.one_le_pow _ _ ha
    have h2 : 1 ≤ a ^ (n + 1) := Nat.one_le_pow _ _ ha
    zify [ha, h1, h2]
    rw [pow_succ]
    ring

private lemma multiplicity_pow_sub_one_lte {q a : ℕ} (hq : Nat.Prime q) (hq_odd : q % 2 = 1)
    (ha2 : 2 ≤ a) (ha : q ∣ a - 1) :
    ∀ n : ℕ, 1 ≤ n →
      multiplicity q (a ^ n - 1) = multiplicity q (a - 1) + multiplicity q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have : Fact (Nat.Prime q) := ⟨hq⟩
    by_cases hqn : q ∣ n
    · obtain ⟨n', rfl⟩ := hqn
      have hn' : 1 ≤ n' := Nat.pos_of_mul_pos_left (by omega : 0 < q * n')
      have hlt : n' < q * n' := by have := hq.two_le; nlinarith
      have ha_pow : 2 ≤ a ^ n' :=
        calc 2 ≤ a := ha2
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ n' := Nat.pow_le_pow_right (by omega) hn'
      have ha_pow_dvd : q ∣ a ^ n' - 1 := by
        rw [nat_pow_sub_one_eq_mul_geom_sum (by omega) n']
        exact dvd_mul_of_dvd_left ha _
      have hfac : a ^ (q * n') - 1 = (a ^ n' - 1) * ∑ i ∈ Finset.range q, (a ^ n') ^ i := by
        rw [mul_comm, pow_mul, nat_pow_sub_one_eq_mul_geom_sum (by omega) q]
      have hne1 : a ^ n' - 1 ≠ 0 := by omega
      have hne2 : ∑ i ∈ Finset.range q, (a ^ n') ^ i ≠ 0 := by
        have hpos : 0 < (a ^ n') ^ 0 := by positivity
        have hle : (a ^ n') ^ 0 ≤ ∑ i ∈ Finset.range q, (a ^ n') ^ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq.pos)
        omega
      obtain ⟨hd1, hnd2⟩ := geom_sum_mod_sq hq hq_odd ha_pow_dvd (by omega)
      have hmult1 : multiplicity q (∑ i ∈ Finset.range q, (a ^ n') ^ i) = 1 := by
        have hge : 1 ≤ multiplicity q (∑ i ∈ Finset.range q, (a ^ n') ^ i) := by
          exact (multiplicity_dvd_iff_le hne2).mp (by simpa using hd1)
        have hlt2 : ¬ 2 ≤ multiplicity q (∑ i ∈ Finset.range q, (a ^ n') ^ i) := fun h =>
          hnd2 ((multiplicity_dvd_iff_le hne2).mpr h)
        omega
      rw [hfac, Nat.multiplicity_mul hne1 hne2, hmult1, ih n' hlt hn',
          Nat.multiplicity_mul hq.ne_zero (by omega), Nat.multiplicity_self hq.one_lt]
      omega
    · have hfac := nat_pow_sub_one_eq_mul_geom_sum (by omega : 1 ≤ a) n
      have hne1 : a - 1 ≠ 0 := by omega
      have hne2 : ∑ i ∈ Finset.range n, a ^ i ≠ 0 := by
        have hpos : 0 < a ^ 0 := by positivity
        have hle : a ^ 0 ≤ ∑ i ∈ Finset.range n, a ^ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        omega
      have hnd := geom_sum_not_dvd_of_not_dvd ha (by omega) hqn
      rw [hfac, Nat.multiplicity_mul hne1 hne2,
          multiplicity_eq_zero_of_not_dvd hnd, multiplicity_eq_zero_of_not_dvd hqn]

/-- **Theorem 5 (`syracuse_IFS_linear_part_LTE_separation`, Exact Polynomial LTE Linear-Part Separation):**
For EVERY odd prime `q`, whenever `S_m(u) ≠ S_m(v)` (distinct linear parts), letting
`D := |S_m(u) - S_m(v)| ≥ 1`, `d₁ := orderOf (2 : ZMod q)`, and `e_q := multiplicity q (2 ^ d₁ - 1)`:
1. `multiplicity q |2^{S_m(u)} - 2^{S_m(v)}| = multiplicity q (2 ^ D - 1)`,
2. if `¬ d₁ ∣ D`, the `q`-adic valuation vanishes identically (`= 0`),
3. if `d₁ ∣ D`, the `q`-adic valuation equals `e_q + multiplicity q D` identically,
4. unconditionally `multiplicity q |2^{S_m(u)} - 2^{S_m(v)}| ≤ e_q + multiplicity q D` and
   `q ^ (multiplicity q |2^{S_m(u)} - 2^{S_m(v)}|) ≤ q ^ e_q * D`! -/
theorem syracuse_IFS_linear_part_LTE_separation {q m : ℕ} (hq : Nat.Prime q)
    (hq_odd : q % 2 = 1) {u v : Fin m → ℕ+}
    (hS_ne : wordTotalSum u ≠ wordTotalSum v) :
    let D : ℕ := ((wordTotalSum u : ℤ) - (wordTotalSum v : ℤ)).natAbs
    let d₁ : ℕ := orderOf (2 : ZMod q)
    let e_q : ℕ := multiplicity q (2 ^ d₁ - 1)
    let diff : ℤ := (2 : ℤ) ^ (wordTotalSum u) - (2 : ℤ) ^ (wordTotalSum v)
    0 < D ∧
    multiplicity q diff.natAbs = multiplicity q (2 ^ D - 1) ∧
    (¬ d₁ ∣ D → multiplicity q diff.natAbs = 0) ∧
    (d₁ ∣ D → multiplicity q diff.natAbs = e_q + multiplicity q D) ∧
    multiplicity q diff.natAbs ≤ e_q + multiplicity q D ∧
    q ^ (multiplicity q diff.natAbs) ≤ q ^ e_q * D := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  set Su := wordTotalSum u
  set Sv := wordTotalSum v
  set D : ℕ := ((Su : ℤ) - (Sv : ℤ)).natAbs
  set d₁ : ℕ := orderOf (2 : ZMod q)
  set e_q : ℕ := multiplicity q (2 ^ d₁ - 1)
  set diff : ℤ := (2 : ℤ) ^ Su - (2 : ℤ) ^ Sv
  have hD_pos : 0 < D := by dsimp only [D]; omega
  -- Factor out 2^(min Su Sv) (which is coprime to odd prime q)
  have hdiff_eq : diff.natAbs = 2 ^ (min Su Sv) * (2 ^ D - 1) := by
    rcases lt_or_gt_of_ne hS_ne with hlt | hgt
    · have hD : D = Sv - Su := by dsimp only [D]; omega
      have hmin : min Su Sv = Su := min_eq_left hlt.le
      have h1 : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
      have hZ : diff = -(((2 ^ Su * (2 ^ D - 1) : ℕ) : ℤ)) := by
        dsimp only [diff]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow]
        push_cast
        rw [mul_sub, mul_one, ← pow_add, hD, Nat.add_sub_cancel' hlt.le]
        ring
      rw [hZ, Int.natAbs_neg, Int.natAbs_natCast, hmin]
    · have hD : D = Su - Sv := by dsimp only [D]; omega
      have hmin : min Su Sv = Sv := min_eq_right hgt.le
      have h1 : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
      have hZ : diff = ((2 ^ Sv * (2 ^ D - 1) : ℕ) : ℤ) := by
        dsimp only [diff]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow]
        push_cast
        rw [mul_sub, mul_one, ← pow_add, hD, Nat.add_sub_cancel' hgt.le]
      rw [hZ, Int.natAbs_natCast, hmin]
  have h2D_ne : 2 ^ D - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hD_pos
    omega
  have hq_not_pow2 : ¬ q ∣ 2 ^ (min Su Sv) := by
    intro h
    have hq2 := hq.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by decide) hq2
    have := hq.two_le
    omega
  have hmult_eq : multiplicity q diff.natAbs = multiplicity q (2 ^ D - 1) := by
    rw [hdiff_eq, Nat.multiplicity_mul (by positivity) h2D_ne,
        multiplicity_eq_zero_of_not_dvd hq_not_pow2, zero_add]
  -- Properties of d₁ = orderOf (2 : ZMod q)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := Nat.le_of_dvd (by decide) hq2
    have := hq.two_le
    omega
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd1_dvd : d₁ ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd1_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd1_dvd (by have := hq.two_le; omega)
  have hq_not_d1 : ¬ q ∣ d₁ := by
    intro h
    have hle1 := Nat.le_of_dvd hd1_pos h
    have hle2 := Nat.le_of_dvd (by have := hq.two_le; omega) hd1_dvd
    omega
  have hd1_iff : ∀ k : ℕ, q ∣ 2 ^ k - 1 ↔ d₁ ∣ k := by
    intro k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  have hnot_dvd : ¬ d₁ ∣ D → multiplicity q diff.natAbs = 0 := by
    intro hnd
    rw [hmult_eq]
    exact multiplicity_eq_zero_of_not_dvd (mt (hd1_iff D).mp hnd)
  have hdvd_eq : d₁ ∣ D → multiplicity q diff.natAbs = e_q + multiplicity q D := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    have hc_pos : 1 ≤ c := Nat.pos_of_mul_pos_left (by omega : 0 < d₁ * c)
    have ha2 : 2 ≤ 2 ^ d₁ :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hd1_pos
    have ha_dvd : q ∣ 2 ^ d₁ - 1 := (hd1_iff d₁).mpr (dvd_refl d₁)
    rw [hmult_eq, hc, pow_mul, multiplicity_pow_sub_one_lte hq hq_odd ha2 ha_dvd c hc_pos,
        Nat.multiplicity_mul (by omega) (by omega),
        multiplicity_eq_zero_of_not_dvd hq_not_d1, zero_add]
  have hle : multiplicity q diff.natAbs ≤ e_q + multiplicity q D := by
    by_cases hd : d₁ ∣ D
    · rw [hdvd_eq hd]
    · rw [hnot_dvd hd]; omega
  have hpow_le : q ^ (multiplicity q diff.natAbs) ≤ q ^ e_q * D := by
    have hqD_le : q ^ (multiplicity q D) ≤ D := Nat.le_of_dvd hD_pos (pow_multiplicity_dvd q D)
    calc q ^ (multiplicity q diff.natAbs)
        ≤ q ^ (e_q + multiplicity q D) := Nat.pow_le_pow_right hq.pos hle
      _ = q ^ e_q * q ^ (multiplicity q D) := pow_add q e_q (multiplicity q D)
      _ ≤ q ^ e_q * D := Nat.mul_le_mul_left _ hqD_le
  exact ⟨hD_pos, hmult_eq, hnot_dvd, hdvd_eq, hle, hpow_le⟩

/-- Typical-set polynomial linear-part separation corollary:
on `Ω_m(ε)`, whenever `S_m(u) ≠ S_m(v)`, `q ^ v_q(2^{S_m(u)} - 2^{S_m(v)}) ≤ q ^ e_q * (1 + ε) * m`. -/
theorem syracuse_IFS_typical_set_linear_part_poly_sep {q m : ℕ} (hq : Nat.Prime q)
    (hq_odd : q % 2 = 1) {ε : ℝ} {u v : Fin m → ℕ+}
    (hS_ne : wordTotalSum u ≠ wordTotalSum v)
    (hu : (wordTotalSum u : ℝ) ≤ (2 + ε) * (m : ℝ))
    (hv : (wordTotalSum v : ℝ) ≤ (2 + ε) * (m : ℝ)) :
    let d₁ : ℕ := orderOf (2 : ZMod q)
    let e_q : ℕ := multiplicity q (2 ^ d₁ - 1)
    let diff : ℤ := (2 : ℤ) ^ (wordTotalSum u) - (2 : ℤ) ^ (wordTotalSum v)
    ((q : ℝ) ^ (multiplicity q diff.natAbs)) ≤
      (q : ℝ) ^ e_q * ((1 + ε) * (m : ℝ)) := by
  have hLTE := syracuse_IFS_linear_part_LTE_separation hq hq_odd hS_ne
  set D : ℕ := ((wordTotalSum u : ℤ) - (wordTotalSum v : ℤ)).natAbs
  set d₁ : ℕ := orderOf (2 : ZMod q)
  set e_q : ℕ := multiplicity q (2 ^ d₁ - 1)
  set diff : ℤ := (2 : ℤ) ^ (wordTotalSum u) - (2 : ℤ) ^ (wordTotalSum v)
  have hu_ge : (m : ℝ) ≤ (wordTotalSum u : ℝ) := by exact_mod_cast wordTotalSum_ge_len u
  have hv_ge : (m : ℝ) ≤ (wordTotalSum v : ℝ) := by exact_mod_cast wordTotalSum_ge_len v
  have hD_le : (D : ℝ) ≤ (1 + ε) * (m : ℝ) := by
    have hD_eq : (D : ℝ) = |(wordTotalSum u : ℝ) - (wordTotalSum v : ℝ)| := by
      dsimp only [D]
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
    rw [hD_eq, abs_le]
    constructor <;> linarith
  have hpowR : ((q : ℝ) ^ (multiplicity q diff.natAbs)) ≤ (q : ℝ) ^ e_q * (D : ℝ) := by
    exact_mod_cast hLTE.2.2.2.2.2
  calc ((q : ℝ) ^ (multiplicity q diff.natAbs))
      ≤ (q : ℝ) ^ e_q * (D : ℝ) := hpowR
    _ ≤ (q : ℝ) ^ e_q * ((1 + ε) * (m : ℝ)) := mul_le_mul_of_nonneg_left hD_le (by positivity)

/-! ## Section 5: Axiom Hygiene Verification -/

#print axioms wordNum_odd
#print axioms syracuse_IFS_point_injective
#print axioms syracuse_IFS_exact_qadic_ESC
#print axioms syracuse_IFS_typical_set_linear_ESC
#print axioms syracuse_IFS_linear_part_LTE_separation
#print axioms syracuse_IFS_typical_set_linear_part_poly_sep

end Collatz.Wave246.QAdicSyracuseESC
