import Collatz.Wave8.Wave8RedTeam
import Collatz.Wave8.InfiniteCoreRewritingAndTiles
import Collatz.Theory.KrasikovLagariasLP

/-! # Wave 9D. Joint Tao and Krasikov–Lagarias countermodels, stalled banks,
scalar overlap envelopes, moving-prime ghosts, lookahead guards and an 8192-bit flight -/

namespace Collatz.Wave9.RedTeam.Joint

open Filter Finset Collatz.Theory Collatz.Wave3.RedTeam.Basins
open Collatz.Wave7.RedTeam.Dynamics
open scoped Topology

/-- The statement of Tao's Theorem 1.3, in the shape proved for the frozen map,
for an arbitrary map on the naturals. -/
def TaoAlmostBounded (T : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ, T^[k] n ≤ f n} 1

open scoped Classical in
/-- The statement of the Krasikov–Lagarias bound, in the shape of T9, for an
arbitrary map, exponent and family of targets. -/
def BackwardGrowth (T : ℕ → ℕ) (γ : ℝ) (F : Set ℕ) : Prop :=
  ∀ a ∈ F, 0 < a → ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
    c * (X : ℝ)^γ ≤ (((Icc 1 X).filter (fun n => ∃ k, T^[k] n = a)).card : ℝ)

theorem iter_eq_iterate (k n : ℕ) : Collatz.iter k n = Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Collatz.iter, ih, Function.iterate_succ_apply]

open scoped Classical in
/-- Both predicates are the kernel-checked theorems when the map is the frozen one. -/
theorem collatz_instance :
    TaoAlmostBounded Collatz.step ∧
    BackwardGrowth Collatz.step klHighExponent {a | a % 3 ≠ 0} ∧
    (UniversalOne Collatz.step ↔ Collatz.Conjecture) := by
  refine ⟨fun f hf => ?_, fun a ha _ => ?_, ?_⟩
  · simpa only [iter_eq_iterate] using Collatz.Wave7.Tao.tao_theorem_1_3 f hf
  · obtain ⟨c, hc, h⟩ := krasikov_lagarias_any_target a ha
    refine ⟨c, hc, fun X hX => ?_⟩
    have e : ((Icc 1 X).filter (fun n => ∃ k, Collatz.step^[k] n = a)) =
        ((Icc 1 X).filter (fun n => ∃ k, Collatz.iter k n = a)) :=
      filter_congr fun n _ => by simp only [iter_eq_iterate]
    rw [e]
    exact h X hX
  · unfold UniversalOne Collatz.Conjecture
    simp only [iter_eq_iterate]

/-! ### The toy map -/

private theorem toy_reach (k b w n : ℕ) (hw : w < 2^k) (h : n + 7*w = 2^k*b) :
    Toy^[k] n = b := by
  induction k generalizing n w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w
    simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [pow_succ] at hw
    have h2 : n + 7*w = 2*(2^k*b) := by rw [h, pow_succ]; ring
    apply ih (w/2) (Toy n) (by omega)
    unfold Toy
    omega

open scoped Classical in
private theorem toy_block (a k : ℕ) (ha : 0 < a) :
    2^k ≤ ((Icc 1 (2^k*(8*a))).filter (fun n => ∃ j, Toy^[j] n = a)).card := by
  let d := 2^k
  have hd : 0 < d := by positivity
  let f : ℕ → ℕ := fun t => d*(8*a) - 7*t
  have ha' : d*8 ≤ d*(8*a) := Nat.mul_le_mul_left d (by omega)
  have hf (t : ℕ) (ht : t < d) : 0 < f t ∧ f t + 7*t = d*(8*a) := by
    dsimp only [f]
    omega
  calc 2^k = (range d).card := by simp [d]
    _ ≤ _ := by
      apply card_le_card_of_injOn f
      · intro t ht
        have ht' : t < d := mem_range.mp ht
        obtain ⟨hp, he⟩ := hf t ht'
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, by change f t ≤ d*(8*a); omega⟩, 3+k, ?_⟩
        rw [Function.iterate_add_apply, toy_reach k (8*a) t (f t) ht' he]
        exact toy_reach 3 a 0 (8*a) (by decide) (by ring)
      · intro t ht u hu h
        have ht' := (hf t (mem_range.mp ht)).2
        have hu' := (hf u (mem_range.mp hu)).2
        have : f t = f u := h
        omega

open scoped Classical in
/-- An explicit linear count at every target and every cutoff from the target on. -/
theorem toy_linear_count (a X : ℕ) (ha : 0 < a) (hX : a ≤ X) :
    (X : ℝ) ≤ 16 * a * (((Icc 1 X).filter (fun n => ∃ k, Toy^[k] n = a)).card : ℝ) := by
  let N := ((Icc 1 X).filter (fun n => ∃ k, Toy^[k] n = a)).card
  change (X : ℝ) ≤ 16 * a * (N : ℝ)
  suffices hn : X ≤ 16 * a * N by exact_mod_cast hn
  by_cases big : 8*a ≤ X
  · let b := 8*a
    have hb : 0 < b := by dsimp only [b]; omega
    let k := Nat.log 2 (X/b)
    have hlo : 2^k*b ≤ X :=
      (Nat.le_div_iff_mul_le hb).mp (Nat.pow_log_le_self 2 (by
        have : 0 < X/b := Nat.div_pos big hb
        omega))
    have hhi : X < (2^k*2)*b := (Nat.div_lt_iff_lt_mul hb).mp (by
      simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X/b))
    have hc : 2^k ≤ N := (toy_block a k ha).trans
      (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hlo)))
    calc X ≤ (2^k*2)*b := hhi.le
      _ = 16*a*2^k := by dsimp only [b]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  · have one : 1 ≤ N := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, hX⟩, 0, rfl⟩⟩
    nlinarith

/-- Every positive target, including multiples of three, has linear backward growth,
hence growth with every exponent at most one. -/
theorem toy_backward_growth (γ : ℝ) (hγ : γ ≤ 1) : BackwardGrowth Toy γ Set.univ := by
  intro a _ ha
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1/(16*a), by positivity, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast ha.trans_le hX
  have hp := Real.rpow_le_rpow_of_exponent_le hX1 hγ
  rw [Real.rpow_one] at hp
  have hc := toy_linear_count a X ha hX
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

theorem toy_tao : TaoAlmostBounded Toy := by
  intro f hf
  have h := toy_separation.2.1 (fun n => (f n : ℝ)) (tendsto_natCast_atTop_atTop.comp hf)
  simpa only [Nat.cast_le] using h

/-- The toy map satisfies both statements at full strength, on the T9 family and
beyond it, with the exact parity and ternary statistics, and has three attractors. -/
theorem toy_joint :
    (∀ n, 0 < n → 0 < Toy n) ∧ TaoAlmostBounded Toy ∧
    BackwardGrowth Toy klHighExponent {a | a % 3 ≠ 0} ∧ BackwardGrowth Toy 1 Set.univ ∧
    (∀ a b k, Function.Bijective (fiberWord a b k)) ∧
    (∀ a b y : ℕ, Tendsto (fun k : ℕ =>
      (((2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b]) : ℕ) : ℝ) / 2^k)
      atTop (𝓝 (1 / (3:ℝ)^b))) ∧
    (Toy 1 = 4 ∧ Toy 4 = 2 ∧ Toy 2 = 1) ∧ (Toy 3 = 5 ∧ Toy 5 = 6 ∧ Toy 6 = 3) ∧ Toy 7 = 7 ∧
    HasNaturalDensity (basin Toy 1)ᶜ (4/7) ∧ ¬ UniversalOne Toy := by
  refine ⟨toy_separation.1, toy_tao, fun a _ ha => ?_, toy_backward_growth 1 le_rfl,
    parity_bijection, ternary_mixing, by decide, by decide, by decide,
    Collatz.Wave8.RedTeam.Toy.root_and_complement_density.2, toy_separation.2.2.2.2.2.2⟩
  exact toy_backward_growth klHighExponent (by norm_num [klHighExponent]) a trivial ha

/-- No argument that uses only positivity, the Tao statement and the Krasikov–Lagarias
statement on the T9 family can conclude universal convergence to one. -/
theorem no_joint_transfer :
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → TaoAlmostBounded T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → UniversalOne T := fun h =>
  toy_joint.2.2.2.2.2.2.2.2.2.2 (h Toy toy_joint.1 toy_joint.2.1 toy_joint.2.2.1)

/-! ### Two interleaved copies of the frozen map -/

/-- The odd numbers `2m-1` and the even numbers `2m` each carry a copy of the frozen map on `m`. -/
def Twin (n : ℕ) : ℕ :=
  if n % 2 = 1 then 2 * Collatz.step ((n+1)/2) - 1 else 2 * Collatz.step (n/2)

/-- A generalized Collatz map of modulus four with two tripling and two halving branches. -/
theorem twin_mod_four (n : ℕ) :
    Twin n = if n % 4 = 0 then n/2 else if n % 4 = 1 then 3*n+4
      else if n % 4 = 2 then 3*n+2 else (n-1)/2 := by
  unfold Twin Collatz.step
  split_ifs <;> omega

private theorem step_pos {m : ℕ} (h : 0 < m) : 0 < Collatz.step m := by
  unfold Collatz.step
  split <;> omega

theorem twin_even (k m : ℕ) : Twin^[k] (2*m) = 2 * Collatz.step^[k] m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    unfold Twin
    rw [ite_eq_right (by omega), Nat.mul_div_cancel_left m (by decide)]

theorem twin_odd (k m : ℕ) (hm : 0 < m) :
    Twin^[k] (2*m-1) = 2 * Collatz.step^[k] m - 1 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih _ (step_pos hm)]
    congr 1
    unfold Twin
    rw [ite_eq_left (by omega), show (2*m-1+1)/2 = m by omega]

private theorem harmonic_log :
    Tendsto (fun X : ℕ => (harmonic X : ℝ) / Real.log X) atTop (𝓝 1) := by
  have huniv : HasNaturalDensity Set.univ 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
    simp [naturalDensityRatio, countingFn, hx.ne']
  apply huniv.hasLogDensity.congr
  intro X
  have e := logSum_add_compl Set.univ X
  have z : logSum (Set.univᶜ) X = 0 := by simp [logSum]
  rw [z, add_zero] at e
  rw [logDensityRatio, e]

private theorem compl_log_zero {A : Set ℕ} (h : HasLogDensity A 1) : HasLogDensity Aᶜ 0 := by
  have lim := harmonic_log.sub h
  rw [sub_self] at lim
  apply lim.congr
  intro X
  rw [logDensityRatio, logDensityRatio, ← sub_div]
  congr 1
  linarith [logSum_add_compl A X]

private theorem logSum_eq (S : Set ℕ) (X : ℕ) [DecidablePred (· ∈ S)] :
    logSum S X = ∑ n ∈ (Ioc 0 X).filter (· ∈ S), (n:ℝ)⁻¹ := by
  unfold logSum
  congr 1
  ext n
  simp

private theorem transfer_sum (B C : Finset ℕ) (φ : ℕ → ℕ)
    (inj : ∀ x ∈ B, ∀ y ∈ B, φ x = φ y → x = y) (maps : ∀ n ∈ B, φ n ∈ C)
    (small : ∀ n ∈ B, 0 < φ n ∧ φ n ≤ n) :
    ∑ n ∈ B, (n:ℝ)⁻¹ ≤ ∑ m ∈ C, (m:ℝ)⁻¹ := by
  calc ∑ n ∈ B, (n:ℝ)⁻¹ ≤ ∑ n ∈ B, ((φ n : ℕ):ℝ)⁻¹ := sum_le_sum fun n hn => by
        obtain ⟨p, le⟩ := small n hn
        exact inv_anti₀ (by exact_mod_cast p) (by exact_mod_cast le)
    _ = ∑ m ∈ B.image φ, (m:ℝ)⁻¹ := (sum_image (f := fun m : ℕ => (m:ℝ)⁻¹) inj).symm
    _ ≤ ∑ m ∈ C, (m:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
        (image_subset_iff.mpr maps) fun _ _ _ => by positivity

/-- Tao's statement for the interleaved map, inherited from the frozen theorem. -/
theorem twin_tao : TaoAlmostBounded Twin := by
  classical
  intro g hg
  let f0 : ℕ → ℕ := fun m => g (2*m) / 2
  let f1 : ℕ → ℕ := fun m => g (2*m-1) / 2
  have hf0 : Tendsto f0 atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hg (2*b)
    exact ⟨N, fun m hm => (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have := hN (2*m) (by omega)
      omega)⟩
  have hf1 : Tendsto f1 atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hg (2*b)
    exact ⟨N+1, fun m hm => (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have := hN (2*m-1) (by omega)
      omega)⟩
  let A0 : Set ℕ := {m | 0 < m ∧ ∃ k, Collatz.step^[k] m ≤ f0 m}
  let A1 : Set ℕ := {m | 0 < m ∧ ∃ k, Collatz.step^[k] m ≤ f1 m}
  have d0 : HasLogDensity A0ᶜ 0 := compl_log_zero (collatz_instance.1 f0 hf0)
  have d1 : HasLogDensity A1ᶜ 0 := compl_log_zero (collatz_instance.1 f1 hf1)
  let S : Set ℕ := {n | 0 < n ∧ ∃ k, Twin^[k] n ≤ g n}
  change HasLogDensity S 1
  have even_bad (m : ℕ) (hm : 0 < m) (bad : 2*m ∉ S) : m ∈ A0ᶜ := by
    rintro ⟨_, k, hk⟩
    refine bad ⟨by omega, k, ?_⟩
    rw [twin_even]
    have := Nat.div_mul_le_self (g (2*m)) 2
    change Collatz.step^[k] m ≤ g (2*m) / 2 at hk
    omega
  have odd_bad (m : ℕ) (hm : 0 < m) (bad : 2*m-1 ∉ S) : m ∈ A1ᶜ := by
    rintro ⟨_, k, hk⟩
    refine bad ⟨by omega, k, ?_⟩
    rw [twin_odd k m hm]
    have := Nat.div_mul_le_self (g (2*m-1)) 2
    change Collatz.step^[k] m ≤ g (2*m-1) / 2 at hk
    omega
  have key (X : ℕ) : logSum Sᶜ X ≤ logSum A0ᶜ X + logSum A1ᶜ X := by
    rw [logSum_eq Sᶜ X, logSum_eq A0ᶜ X, logSum_eq A1ᶜ X]
    rw [← sum_filter_add_sum_filter_not (p := fun n : ℕ => n % 2 = 0)]
    apply add_le_add
    · apply transfer_sum _ _ (fun n => n/2)
      · intro x hx y hy h
        have := (mem_filter.mp hx).2
        have := (mem_filter.mp hy).2
        change x/2 = y/2 at h
        omega
      · intro n hn
        obtain ⟨hn', ev⟩ := mem_filter.mp hn
        obtain ⟨hI, bad⟩ := mem_filter.mp hn'
        obtain ⟨lo, hi⟩ := mem_Ioc.mp hI
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply even_bad (n/2) (by omega)
        rwa [show 2*(n/2) = n by omega]
      · intro n hn
        obtain ⟨hn', ev⟩ := mem_filter.mp hn
        have lo := (mem_Ioc.mp (mem_filter.mp hn').1).1
        change 0 < n/2 ∧ n/2 ≤ n
        omega
    · apply transfer_sum _ _ (fun n => (n+1)/2)
      · intro x hx y hy h
        have := (mem_filter.mp hx).2
        have := (mem_filter.mp hy).2
        change (x+1)/2 = (y+1)/2 at h
        omega
      · intro n hn
        obtain ⟨hn', od⟩ := mem_filter.mp hn
        obtain ⟨hI, bad⟩ := mem_filter.mp hn'
        obtain ⟨lo, hi⟩ := mem_Ioc.mp hI
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply odd_bad ((n+1)/2) (by omega)
        rwa [show 2*((n+1)/2)-1 = n by omega]
      · intro n hn
        obtain ⟨hn', od⟩ := mem_filter.mp hn
        have lo := (mem_Ioc.mp (mem_filter.mp hn').1).1
        change 0 < (n+1)/2 ∧ (n+1)/2 ≤ n
        omega
  have lower : Tendsto (fun X : ℕ => (harmonic X : ℝ) / Real.log X - logDensityRatio A0ᶜ X
      - logDensityRatio A1ᶜ X) atTop (𝓝 1) := by
    simpa using (harmonic_log.sub d0).sub d1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower harmonic_log (fun X => ?_) (fun X => ?_)
  · have split := logSum_add_compl S X
    have lg := Real.log_natCast_nonneg X
    change _ ≤ logSum S X / Real.log X
    rw [logDensityRatio, logDensityRatio, ← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [key X]) lg
  · have split := logSum_add_compl S X
    have nonneg : 0 ≤ logSum Sᶜ X := by
      unfold logSum
      exact sum_nonneg fun _ _ => by positivity
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_natCast_nonneg X)

open scoped Classical in
private theorem twin_count (φ : ℕ → ℕ) (b a X Y : ℕ)
    (inj : ∀ x y, 1 ≤ x → 1 ≤ y → φ x = φ y → x = y)
    (range : ∀ m, 1 ≤ m → m ≤ Y → 1 ≤ φ m ∧ φ m ≤ X)
    (conj : ∀ m k, 1 ≤ m → Collatz.step^[k] m = b → Twin^[k] (φ m) = a) :
    ((Icc 1 Y).filter (fun m => ∃ k, Collatz.step^[k] m = b)).card ≤
      ((Icc 1 X).filter (fun n => ∃ k, Twin^[k] n = a)).card := by
  apply card_le_card_of_injOn φ
  · intro m hm
    obtain ⟨hI, k, hk⟩ := mem_filter.mp hm
    obtain ⟨lo, hi⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr (range m lo hi), k, conj m k lo hk⟩
  · intro x hx y hy h
    exact inj x y (mem_Icc.mp (mem_filter.mp hx).1).1 (mem_Icc.mp (mem_filter.mp hy).1).1 h

open scoped Classical in
/-- The T9 exponent on a full family of residues modulo six, containing the root one. -/
theorem twin_backward_growth :
    BackwardGrowth Twin klHighExponent {a | a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4} := by
  intro a hmem ha
  change a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 at hmem
  have hγ : (0:ℝ) ≤ klHighExponent := klHighExponent_pos.le
  have four : (0:ℝ) < (4:ℝ)^klHighExponent := Real.rpow_pos_of_pos (by norm_num) _
  have finish (c : ℝ) (hc : 0 < c) (X Y N M : ℕ) (cast : X ≤ 4*Y)
      (h1 : c * (Y:ℝ)^klHighExponent ≤ (N:ℝ)) (h2 : N ≤ M) :
      c / (4:ℝ)^klHighExponent * (X:ℝ)^klHighExponent ≤ (M:ℝ) := by
    have cst : (X:ℝ)/4 ≤ (Y:ℝ) := by
      have : (X:ℝ) ≤ 4*(Y:ℝ) := by exact_mod_cast cast
      linarith
    have pw := Real.rpow_le_rpow (by positivity) cst hγ
    rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num)] at pw
    calc c / (4:ℝ)^klHighExponent * (X:ℝ)^klHighExponent
        = c * ((X:ℝ)^klHighExponent / (4:ℝ)^klHighExponent) := by ring
      _ ≤ c * (Y:ℝ)^klHighExponent := mul_le_mul_of_nonneg_left pw hc.le
      _ ≤ N := h1
      _ ≤ M := by exact_mod_cast h2
  by_cases par : a % 2 = 0
  · obtain ⟨c, hc, h⟩ := collatz_instance.2.1 (a/2)
      (by change (a/2) % 3 ≠ 0; omega) (by omega)
    refine ⟨c / (4:ℝ)^klHighExponent, by positivity, fun X hX => ?_⟩
    exact finish c hc X (X/2) _ _ (by omega) (h (X/2) (Nat.div_le_div_right hX))
      (twin_count (fun m => 2*m) (a/2) a X (X/2) (fun x y _ _ e => by change 2*x = 2*y at e; omega)
        (fun m lo hi => ⟨by omega, by omega⟩)
        (fun m k _ e => by rw [twin_even, e]; omega))
  · obtain ⟨c, hc, h⟩ := collatz_instance.2.1 ((a+1)/2)
      (by change ((a+1)/2) % 3 ≠ 0; omega) (by omega)
    refine ⟨c / (4:ℝ)^klHighExponent, by positivity, fun X hX => ?_⟩
    exact finish c hc X ((X+1)/2) _ _ (by omega) (h ((X+1)/2) (Nat.div_le_div_right (by omega)))
      (twin_count (fun m => 2*m-1) ((a+1)/2) a X ((X+1)/2)
        (fun x y _ _ e => by change 2*x-1 = 2*y-1 at e; omega)
        (fun m lo hi => ⟨by omega, by omega⟩)
        (fun m k lo e => by rw [twin_odd k m lo, e]; omega))

/-- A generalized Collatz map with genuine tripling dynamics satisfies both
statements, has two disjoint cycles, and no even start ever reaches one. Its odd
half reaching one is exactly the frozen conjecture. -/
theorem twin_joint :
    (∀ n, 0 < n → 0 < Twin n) ∧ TaoAlmostBounded Twin ∧
    BackwardGrowth Twin klHighExponent {a | a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4} ∧
    (Twin 1 = 7 ∧ Twin 7 = 3 ∧ Twin 3 = 1) ∧ (Twin 2 = 8 ∧ Twin 8 = 4 ∧ Twin 4 = 2) ∧
    (∀ m k, Twin^[k] (2*m) ≠ 1) ∧ ¬ UniversalOne Twin ∧
    (Collatz.Conjecture ↔ ∀ n, n % 2 = 1 → ∃ k, Twin^[k] n = 1) := by
  have even_never (m k : ℕ) : Twin^[k] (2*m) ≠ 1 := by rw [twin_even]; omega
  refine ⟨fun n hn => ?_, twin_tao, twin_backward_growth, by decide, by decide, even_never,
    fun h => ?_, ?_, ?_⟩
  · rw [twin_mod_four]
    split_ifs <;> omega
  · obtain ⟨k, hk⟩ := h 2 (by decide)
    exact even_never 1 k hk
  · intro hc n odd
    obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ n = 2*m-1 := ⟨(n+1)/2, by omega, by omega⟩
    obtain ⟨k, hk⟩ := hc m hm
    exact ⟨k, by rw [twin_odd k m hm, ← iter_eq_iterate, hk]⟩
  · intro h m hm
    obtain ⟨k, hk⟩ := h (2*m-1) (by omega)
    rw [twin_odd k m hm] at hk
    exact ⟨k, by rw [iter_eq_iterate]; omega⟩

end Collatz.Wave9.RedTeam.Joint

namespace Collatz.Wave9.RedTeam.Banks

open Filter Finset Collatz.Theory Collatz.Wave3.RedTeam.Basins Collatz.Wave7.Stopped
open Collatz.Wave7.RedTeam.Dynamics (Toy)
open scoped Topology

/-- One contraction stage removes the starts whose stopped endpoint lies in the bank. -/
def stage (T : ℕ → ℕ) (B : Finset ℕ) (clock : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun n => T^[clock n] n ∉ B

/-- Survivors after any number of stages. Banks and clocks may change at every stage. -/
def survivors (T : ℕ → ℕ) (B : ℕ → Finset ℕ) (clock : ℕ → ℕ → ℕ) (S0 : Finset ℕ) :
    ℕ → Finset ℕ
  | 0 => S0
  | J+1 => stage T (B J) (clock J) (survivors T B clock S0 J)

/-- Root-certified banks never remove a start outside the root basin, at any stage. -/
theorem bad_survives (T : ℕ → ℕ) (Bad : Set ℕ) [DecidablePred (· ∈ Bad)]
    (hd : Disjoint (basin T 1) Bad) (B : ℕ → Finset ℕ) (clock : ℕ → ℕ → ℕ) (S0 : Finset ℕ)
    (hB : ∀ j b, b ∈ B j → b ∈ basin T 1) (hpos : ∀ n ∈ S0, 0 < n) (J : ℕ) :
    S0.filter (· ∈ Bad) ⊆ survivors T B clock S0 J := by
  induction J with
  | zero => exact filter_subset _ _
  | succ J ih =>
    intro n hn
    refine mem_filter.mpr ⟨ih hn, fun hit => ?_⟩
    obtain ⟨hn0, bad⟩ := mem_filter.mp hn
    obtain ⟨_, k, hk⟩ := hB J _ hit
    exact Set.disjoint_left.mp hd
      ⟨hpos n hn0, k + clock J n, by rw [Function.iterate_add_apply]; exact hk⟩ bad

/-- Any stagewise contraction claims `q j` are jointly limited by the bad mass.
Their sum over all stages is at most `log (H(S₀)/H(bad))`, whatever the number of stages. -/
theorem stage_budget (T : ℕ → ℕ) (Bad : Set ℕ) [DecidablePred (· ∈ Bad)]
    (hd : Disjoint (basin T 1) Bad) (B : ℕ → Finset ℕ) (clock : ℕ → ℕ → ℕ) (S0 : Finset ℕ)
    (hB : ∀ j b, b ∈ B j → b ∈ basin T 1) (hpos : ∀ n ∈ S0, 0 < n)
    (q : ℕ → ℝ) (J : ℕ) (hq : ∀ j < J, 0 ≤ q j ∧ q j ≤ 1)
    (contract : ∀ j < J, harmonicWeight (survivors T B clock S0 (j+1)) ≤
      (1 - q j) * harmonicWeight (survivors T B clock S0 j))
    (hbad : 0 < harmonicWeight (S0.filter (· ∈ Bad))) :
    harmonicWeight (S0.filter (· ∈ Bad)) ≤ harmonicWeight (survivors T B clock S0 J) ∧
    harmonicWeight (S0.filter (· ∈ Bad)) ≤ (∏ j ∈ range J, (1 - q j)) * harmonicWeight S0 ∧
    ∑ j ∈ range J, q j ≤
      Real.log (harmonicWeight S0 / harmonicWeight (S0.filter (· ∈ Bad))) := by
  have mono : harmonicWeight (S0.filter (· ∈ Bad)) ≤ harmonicWeight (survivors T B clock S0 J) :=
    sum_le_sum_of_subset_of_nonneg (bad_survives T Bad hd B clock S0 hB hpos J)
      fun _ _ _ => by positivity
  have prodBound : ∀ M ≤ J, harmonicWeight (survivors T B clock S0 M) ≤
      (∏ j ∈ range M, (1 - q j)) * harmonicWeight S0 := by
    intro M
    induction M with
    | zero => intro _; simp [survivors]
    | succ M ih =>
      intro hM
      rw [prod_range_succ]
      calc _ ≤ (1 - q M) * harmonicWeight (survivors T B clock S0 M) := contract M (by omega)
        _ ≤ (1 - q M) * ((∏ j ∈ range M, (1 - q j)) * harmonicWeight S0) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith [(hq M (by omega)).2])
        _ = _ := by ring
  have h0 : 0 ≤ harmonicWeight S0 := sum_nonneg fun _ _ => by positivity
  have expAll : ∀ M ≤ J, (∏ j ∈ range M, (1 - q j)) ≤ Real.exp (-∑ j ∈ range M, q j) ∧
      0 ≤ ∏ j ∈ range M, (1 - q j) := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      obtain ⟨le, nn⟩ := ih (by omega)
      obtain ⟨_, q1⟩ := hq M (by omega)
      rw [prod_range_succ, sum_range_succ, neg_add, Real.exp_add]
      exact ⟨mul_le_mul le (Real.one_sub_le_exp_neg _) (by linarith) (Real.exp_pos _).le,
        mul_nonneg nn (by linarith)⟩
  have expBound := (expAll J le_rfl).1
  have total := mono.trans (prodBound J le_rfl)
  refine ⟨mono, total, ?_⟩
  have chain : harmonicWeight (S0.filter (· ∈ Bad)) ≤
      Real.exp (-∑ j ∈ range J, q j) * harmonicWeight S0 :=
    total.trans (mul_le_mul_of_nonneg_right expBound h0)
  rw [Real.le_log_iff_exp_le (div_pos (hbad.trans_le (chain.trans (by
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun j hj =>
      (hq j (mem_range.mp hj)).1)), Real.exp_pos (-∑ j ∈ range J, q j)]))) hbad),
    le_div_iff₀ hbad]
  rw [Real.exp_neg] at chain
  have ep := Real.exp_pos (∑ j ∈ range J, q j)
  calc _ = Real.exp (∑ j ∈ range J, q j) * harmonicWeight (S0.filter (· ∈ Bad)) := rfl
    _ ≤ Real.exp (∑ j ∈ range J, q j) *
        ((Real.exp (∑ j ∈ range J, q j))⁻¹ * harmonicWeight S0) :=
      mul_le_mul_of_nonneg_left chain ep.le
    _ = harmonicWeight S0 := by field_simp

private theorem full_weight (X : ℕ) : harmonicWeight (Ioc 0 X) = (harmonic X : ℝ) := by
  have h : Ioc 0 X = Icc 1 X := by ext n; simp; omega
  simp [harmonicWeight, h, harmonic_eq_sum_Icc]

private theorem filter_weight (A : Set ℕ) [DecidablePred (· ∈ A)] (X : ℕ) :
    harmonicWeight ((Ioc 0 X).filter (· ∈ A)) = logSum A X := by
  unfold logSum harmonicWeight
  congr 1
  ext n
  simp

private theorem bad_share :
    Tendsto (fun X : ℕ => logSum (basin Toy 1)ᶜ X / (harmonic X : ℝ)) atTop (𝓝 (4/7)) := by
  have num := Collatz.Wave8.RedTeam.Toy.root_and_complement_density.2.hasLogDensity
  have quotient := num.div Joint.harmonic_log (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at quotient
  apply quotient.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
  exact div_div_div_cancel_right₀ (Real.log_pos (by exact_mod_cast hX)).ne' _ _

open scoped Classical in
/-- On the toy system, for every `ρ < 4/7` and every large cutoff, every scheme with
root-certified banks leaves survivor share at least `ρ` after any number of stages,
and its claimed stage contractions sum to at most `log (1/ρ)`. -/
theorem toy_iterated_stall (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 4/7) :
    ∀ᶠ X : ℕ in atTop, ∀ (B : ℕ → Finset ℕ) (clock : ℕ → ℕ → ℕ) (q : ℕ → ℝ) (J : ℕ),
      (∀ j b, b ∈ B j → b ∈ basin Toy 1) → (∀ j < J, 0 ≤ q j ∧ q j ≤ 1) →
      (∀ j < J, harmonicWeight (survivors Toy B clock (Ioc 0 X) (j+1)) ≤
          (1 - q j) * harmonicWeight (survivors Toy B clock (Ioc 0 X) j)) →
      ρ * harmonicWeight (Ioc 0 X) ≤ harmonicWeight (survivors Toy B clock (Ioc 0 X) J) ∧
      ∑ j ∈ range J, q j ≤ Real.log (1/ρ) := by
  filter_upwards [bad_share.eventually_const_lt hρ', eventually_gt_atTop (0 : ℕ)] with X hX hx
    B clock q J hB hq contract
  have hh : (0:ℝ) < harmonic X := by exact_mod_cast harmonic_pos (show X ≠ 0 by omega)
  have share : ρ * harmonicWeight (Ioc 0 X) <
      harmonicWeight ((Ioc 0 X).filter (· ∈ (basin Toy 1)ᶜ)) := by
    rw [full_weight, filter_weight]
    exact (lt_div_iff₀ hh).mp hX
  have h0 : 0 < harmonicWeight (Ioc 0 X) := by rw [full_weight]; exact hh
  have hbad := (mul_pos hρ h0).trans share
  obtain ⟨mono, _, total⟩ := stage_budget Toy (basin Toy 1)ᶜ disjoint_compl_right B clock
    (Ioc 0 X) hB (fun n hn => (mem_Ioc.mp hn).1) q J hq contract hbad
  refine ⟨share.le.trans mono, total.trans (Real.log_le_log (div_pos h0 hbad) ?_)⟩
  rw [div_le_div_iff₀ hbad hρ]
  linarith

/-- The bound is attained by a single stage: bank `{1}` with the first-hit clock leaves
exactly the complement of the root basin, of limiting share `4/7`. -/
theorem toy_stall_attained :
    Tendsto (fun X : ℕ => harmonicWeight (survivors Toy (fun _ => {1})
      (fun _ => Collatz.Wave8.RedTeam.Toy.stop) (Ioc 0 X) 1) / harmonicWeight (Ioc 0 X))
      atTop (𝓝 (4/7)) := by
  classical
  apply bad_share.congr
  intro X
  rw [full_weight, ← filter_weight]
  congr 2
  ext n
  simp only [survivors, stage, mem_filter, mem_singleton, Set.mem_compl_iff]
  apply and_congr_right
  intro hn
  have pos := (mem_Ioc.mp hn).1
  by_cases h : n ∈ basin Toy 1
  · have hit : Toy^[Collatz.Wave8.RedTeam.Toy.stop n] n = 1 := by
      simpa [Collatz.Wave8.RedTeam.Toy.stop, h] using Nat.find_spec h.2
    simp [h, hit]
  · have stay : Toy^[Collatz.Wave8.RedTeam.Toy.stop n] n = n := by
      simp [Collatz.Wave8.RedTeam.Toy.stop, h]
    have ne : n ≠ 1 := by
      rintro rfl
      exact h ⟨by decide, 0, rfl⟩
    simp [h, stay, ne]

end Collatz.Wave9.RedTeam.Banks

namespace Collatz.Wave9.RedTeam.Overlap

open Collatz.Wave3.TwoSidedCycles (delta)
open Filter
open scoped Topology

theorem delta_micro : (1584962/1000000 : ℝ) < delta ∧ delta < (1584963/1000000 : ℝ) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [delta, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- The scalar data seen by every overlap argument on a chain of circuits: rise `k i`,
cofactor height `c i` and fall `f i`, with valley height `k i + c i`. `loss` is the
dyadic loss inequality of a circuit and `window` is the power separation with exponent
`J` and constant `A`, applied to every adjacent pair. -/
structure ScalarChain (A J : ℝ) (k c f : ℕ → ℝ) : Prop where
  rise_nonneg : ∀ i, 0 ≤ k i
  cof_nonneg : ∀ i, 0 ≤ c i
  fall_ge : ∀ i, 1 ≤ f i
  loss : ∀ i, k (i+1) + c (i+1) + (delta - 1) * c i + (f i - 1) ≤ delta * (k i + c i)
  window : ∀ i, delta * k i + c i ≤ A + J * max (f i) (max (c i) (c (i+1)))

/-- The squared sustained base `δ · δJ/(J+δ-1)`. -/
noncomputable def sustained (J : ℝ) : ℝ := delta * (delta * J / (J + delta - 1))

noncomputable def extH (J H0 : ℝ) (i : ℕ) : ℝ :=
  (sustained J)^(i/2) * (if i % 2 = 0 then 1 else delta) * H0

noncomputable def extC (J H0 : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then 0 else delta / (J + delta - 1) * extH J H0 i

noncomputable def extK (J H0 : ℝ) (i : ℕ) : ℝ := extH J H0 i - extC J H0 i

/-- One large cofactor on every second circuit pays for both adjacent windows. The
resulting chain satisfies every scalar inequality with zero additive constant and
unit falls, and its height grows by exactly `sustained J` every two circuits. -/
theorem extremal_chain (J H0 : ℝ) (hJ : 1 ≤ J) (hH : 0 ≤ H0) :
    ScalarChain 0 J (extK J H0) (extC J H0) (fun _ => 1) ∧
    (∀ i, extK J H0 i + extC J H0 i = extH J H0 i) ∧
    (∀ n, extH J H0 (2*n) = (sustained J)^n * H0) ∧
    ∀ n, extH J H0 (2*n+1) = delta * (sustained J)^n * H0 := by
  obtain ⟨dlo, dhi⟩ := delta_micro
  have den : 0 < J + delta - 1 := by linarith
  have spos : 0 ≤ sustained J := by unfold sustained; positivity
  have hpos (i : ℕ) : 0 ≤ extH J H0 i := by
    unfold extH
    split_ifs <;> positivity
  have theta_le : delta / (J + delta - 1) ≤ 1 := (div_le_one den).mpr (by linarith)
  have theta_pos : 0 ≤ delta / (J + delta - 1) := by positivity
  have jtheta : 1 ≤ J * (delta / (J + delta - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ den]
    nlinarith
  have even_next (i : ℕ) (h : i % 2 = 0) :
      extH J H0 (i+1) = delta * extH J H0 i ∧ extC J H0 i = 0 ∧
      extC J H0 (i+1) = delta / (J + delta - 1) * (delta * extH J H0 i) := by
    have e1 : (i+1) % 2 = 1 := by omega
    have e2 : (i+1)/2 = i/2 := by omega
    have hh : extH J H0 (i+1) = delta * extH J H0 i := by
      simp only [extH, e1, e2, h, ite_true, one_ne_zero, ite_false]
      ring
    refine ⟨hh, by simp [extC, h], ?_⟩
    simp only [extC, e1, one_ne_zero, ite_false, hh]
  have odd_next (i : ℕ) (h : i % 2 = 1) :
      extH J H0 (i+1) = delta * J / (J + delta - 1) * extH J H0 i ∧
      extC J H0 i = delta / (J + delta - 1) * extH J H0 i ∧ extC J H0 (i+1) = 0 := by
    have e1 : (i+1) % 2 = 0 := by omega
    have e2 : (i+1)/2 = i/2+1 := by omega
    refine ⟨?_, by simp [extC, h], by simp [extC, e1]⟩
    simp only [extH, e1, e2, h, ite_true, one_ne_zero, ite_false, pow_succ, sustained]
    ring
  refine ⟨⟨fun i => ?_, fun i => ?_, fun _ => le_rfl, fun i => ?_, fun i => ?_⟩,
    fun i => by unfold extK; ring, fun n => ?_, fun n => ?_⟩
  · unfold extK extC
    split_ifs
    · simpa using hpos i
    · nlinarith [hpos i]
  · unfold extC
    split_ifs
    · exact le_rfl
    · exact mul_nonneg theta_pos (hpos i)
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · obtain ⟨hh, c0, c1⟩ := even_next i h
      simp only [extK, hh, c0, c1]
      linarith
    · obtain ⟨hh, c0, c1⟩ := odd_next i h
      simp only [extK, hh, c0, c1]
      have id : delta * J / (J + delta - 1) + (delta - 1) * (delta / (J + delta - 1)) = delta := by
        field_simp
        ring
      nlinarith [hpos i]
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · obtain ⟨hh, c0, c1⟩ := even_next i h
      simp only [extK, c0, c1, zero_add, sub_zero, add_zero]
      calc delta * extH J H0 i ≤ J * (delta / (J + delta - 1)) * (delta * extH J H0 i) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (hpos i)) jtheta
        _ = J * (delta / (J + delta - 1) * (delta * extH J H0 i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)
    · obtain ⟨hh, c0, c1⟩ := odd_next i h
      simp only [extK, c0, c1, zero_add]
      have id : delta * (1 - delta / (J + delta - 1)) + delta / (J + delta - 1) =
          J * (delta / (J + delta - 1)) := by
        field_simp
        ring
      calc delta * (extH J H0 i - delta / (J + delta - 1) * extH J H0 i)
            + delta / (J + delta - 1) * extH J H0 i
          = J * (delta / (J + delta - 1) * extH J H0 i) := by linear_combination extH J H0 i * id
        _ ≤ _ := mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)
  · simp [extH]
  · have e1 : (2*n+1) % 2 = 1 := by omega
    have e2 : (2*n+1)/2 = n := by omega
    simp only [extH, e1, e2, one_ne_zero, ite_false]
    ring

/-- A Lyapunov function for the two alternatives `h (i+1) ≤ a h i` or
`h (i+2) ≤ b h (i+1)`: the growth base is at most `β` once `δ a ≤ β²` and `b ≤ β`. -/
theorem sustained_cap (δ a b β : ℝ) (h : ℕ → ℝ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβδ : β ≤ δ)
    (hsq : δ * a ≤ β^2) (hb : b ≤ β) (nonneg : ∀ i, 0 ≤ h i)
    (edge : ∀ i, h (i+1) ≤ δ * h i)
    (alt : ∀ i, h (i+1) ≤ a * h i ∨ h (i+2) ≤ b * h (i+1)) :
    ∀ n, h (n+1) ≤ δ * β^n * h 0 := by
  suffices both : ∀ n, β * h n ≤ δ * β^n * h 0 ∧ h (n+1) ≤ δ * β^n * h 0 from fun n => (both n).2
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact ⟨mul_le_mul_of_nonneg_right hβδ (nonneg 0), edge 0⟩
  | succ n ih =>
    obtain ⟨low, high⟩ := ih
    have scale : δ * β^(n+1) * h 0 = β * (δ * β^n * h 0) := by ring
    rw [scale]
    refine ⟨mul_le_mul_of_nonneg_left high hβ, ?_⟩
    rcases alt n with e1 | e2
    · calc h (n+1+1) ≤ δ * h (n+1) := edge (n+1)
        _ ≤ δ * (a * h n) := mul_le_mul_of_nonneg_left e1 hδ
        _ = δ * a * h n := by ring
        _ ≤ β^2 * h n := mul_le_mul_of_nonneg_right hsq (nonneg n)
        _ = β * (β * h n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left low hβ
    · calc h (n+1+1) ≤ b * h (n+1) := e2
        _ ≤ β * h (n+1) := mul_le_mul_of_nonneg_right hb (nonneg (n+1))
        _ ≤ _ := mul_le_mul_of_nonneg_left high hβ

/-- For every separation exponent the squared sustained base is at least `δ`. -/
theorem sustained_ge_delta (J : ℝ) (hJ : 1 ≤ J) : delta ≤ sustained J := by
  obtain ⟨dlo, dhi⟩ := delta_micro
  have den : 0 < J + delta - 1 := by linarith
  unfold sustained
  have one : 1 ≤ delta * J / (J + delta - 1) := by
    rw [le_div_iff₀ den]
    nlinarith
  nlinarith

/-- Numerical values at the two exponents used for the effective and the PNT windows. -/
theorem sustained_values :
    (1552852/1000000 : ℝ)^2 < sustained 14 ∧ sustained 14 < (1552854/1000000 : ℝ)^2 ∧
    (1535836/1000000 : ℝ)^2 < sustained 9 ∧ sustained 9 < (1535838/1000000 : ℝ)^2 := by
  obtain ⟨dlo, dhi⟩ := delta_micro
  unfold sustained
  have d14 : (0:ℝ) < 14 + delta - 1 := by linarith
  have d9 : (0:ℝ) < 9 + delta - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀ d14]
    nlinarith [sq_nonneg (delta - 1584962/1000000)]
  · rw [← mul_div_assoc, div_lt_iff₀ d14]
    nlinarith
  · rw [← mul_div_assoc, lt_div_iff₀ d9]
    nlinarith [sq_nonneg (delta - 1584962/1000000)]
  · rw [← mul_div_assoc, div_lt_iff₀ d9]
    nlinarith

/-- The scalar tests remain satisfiable at the sustained base of every exponent:
no number of overlapping circuits removes the exponential budget. -/
theorem overlap_scalar_obstruction (J : ℝ) (hJ : 1 ≤ J) (F : ℕ) (C D μ : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hμ : 0 < μ) :
    ∀ᶠ m : ℕ in atTop, ∃ N K S : ℕ, F < N ∧ m ≤ K ∧ K+m ≤ S ∧
      C * (K:ℝ)^(-μ) ≤ (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 ∧
      (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 < (m:ℝ)/N ∧
      (K:ℝ) ≤ D * m * (Real.log ((N:ℝ)+1) / Real.log 2) * (Real.sqrt (sustained J))^m := by
  apply Collatz.Wave7.RedTeam.scalar_envelope_obstruction F _ C D μ _ hC hD hμ
  rw [Real.lt_sqrt (by norm_num)]
  linarith [sustained_ge_delta J hJ, delta_micro.1]

end Collatz.Wave9.RedTeam.Overlap

namespace Collatz.Wave9.RedTeam.Lookahead

open Collatz.Wave1.AdelicSpectral (T trajectory)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.PrefixGuard Collatz.Wave6.ConeGuard
open Collatz.Wave7.Adaptive Collatz.Wave8.Guards

/-- A value guard has lookahead `L` over the table `A` when every accepted odd core
outside the table has a strictly smaller odd core among its next `L` cores. -/
def BoundedLookahead (L : ℕ) (A : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c, c % 2 = 1 → P c → c ∈ A ∨ ∃ j, 1 ≤ j ∧ j ≤ L ∧ nextCore^[j] c < c

private theorem odd_core {c : ℕ} (odd : c % 2 = 1) : c.divMaxPow 2 = c := by
  have eqn := Nat.divMaxPow_mul_pow_padicValNat 2 c
  cases he : padicValNat 2 c with
  | zero => simpa [he] using eqn
  | succ k => rw [he, pow_succ, ← Nat.mul_assoc] at eqn; omega

private theorem nextCore_run (r v : ℕ) (hv : 0 < v) :
    nextCore (2^(r+2)*v - 1) = 2^(r+1)*(3*v) - 1 := by
  have hp : 0 < 2^r*v := by positivity
  have e1 : 2^(r+2)*v = 4*(2^r*v) := by ring
  have e2 : 2^(r+1)*(3*v) = 6*(2^r*v) := by ring
  rw [e1, e2]
  have step : T (4*(2^r*v) - 1) = 6*(2^r*v) - 1 := by
    unfold T
    split <;> omega
  rw [nextCore, step]
  exact odd_core (by omega)

private theorem nextCore_iter (r : ℕ) : ∀ j v : ℕ, 0 < v →
    nextCore^[j] (2^(r+2+j)*v - 1) = 2^(r+2)*(3^j*v) - 1 := by
  intro j
  induction j with
  | zero => intro v _; simp
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply, show r+2+(j+1) = (r+1+j)+2 by omega, nextCore_run _ _ hv,
      show r+1+j+1 = r+2+j by omega, ih (3*v) (by omega)]
    congr 2
    ring

private theorem traj_next (k n : ℕ) : trajectory (k+1) n = trajectory k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

private theorem traj_add (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

private theorem traj_lower (t x : ℕ) : x ≤ 2^t * trajectory t x := by
  induction t with
  | zero => simp [trajectory]
  | succ t ih =>
    have half : trajectory t x ≤ 2 * T (trajectory t x) := by unfold T; split <;> omega
    calc x ≤ 2^t * trajectory t x := ih
      _ ≤ 2^t * (2 * T (trajectory t x)) := Nat.mul_le_mul_left _ half
      _ = 2^(t+1) * trajectory (t+1) x := by rw [pow_succ]; simp only [trajectory]; ring

private theorem first_none : ∀ k n : ℕ, (∀ j < k, trajectory j n ≠ 1) → first? k n = none := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hall
    have hn : n ≠ 1 := hall 0 (by omega)
    have rest := ih (T n) fun j hj => by rw [← traj_next]; exact hall (j+1) (by omega)
    simp [first?, hn, rest]

private theorem three_gt (s : ℕ) (hs : 2 ≤ s) : 2^s + 1 < 3^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s _ ih => rw [pow_succ, pow_succ]; omega

private theorem no_cone {c : ℕ} (three : c % 4 = 3) : ¬InCone c := by
  rintro ⟨b, k, z, he, hz, cert⟩
  have same := congrArg (fun n : ℕ => n.divMaxPow 2) he
  simp only [Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0), odd_core hz,
    odd_core (by omega : c % 2 = 1)] at same
  subst z
  cases k with
  | zero => norm_num at cert
  | succ k => rw [pow_succ] at cert; omega

/-- For every allowance, every lookahead depth and every finite table there is one odd
core that no such guard accepts. On each dyadic translate of it some leading-zero
firing stays blocked, also when the guard is added to the Wave 8C system. -/
theorem bounded_lookahead_ray (h L : ℕ) (A : Finset ℕ) :
    ∃ c : ℕ, c % 4 = 3 ∧ c % 3 ≠ 0 ∧ (∀ b ∈ A, b < c) ∧
      (∀ j ≤ L, c ≤ nextCore^[j] c) ∧
      ∀ P : ℕ → Prop, BoundedLookahead L A P →
        ¬P c ∧ ∀ a : ℕ, ∃ u v : Word, value u = 2^a*c ∧ TaggedStep 8 u v ∧
          ¬(Guarded h u v ∨ (TaggedStep 8 u v ∧ P ((value u).divMaxPow 2))) := by
  let m := A.sup id
  let t := h + L + m
  let s := 2*t + 7
  let c := 2^s - 1
  have big : s < 2^s := Nat.lt_two_pow_self
  have s4 : 2^s = 4 * 2^(s-2) := by
    have e := pow_add 2 (s-2) 2
    rw [show s-2+2 = s by omega] at e
    rw [e]; ring
  have s128 : 2^s = 128 * 2^(s-7) := by
    have e := pow_add 2 (s-7) 7
    rw [show s-7+7 = s by omega] at e
    rw [e]; ring
  have p2 : 0 < 2^(s-2) := by positivity
  have mod4 : c % 4 = 3 := by dsimp only [c]; omega
  have odd : c % 2 = 1 := by omega
  have mod3 : c % 3 ≠ 0 := by
    have four : ∀ k : ℕ, 4^k % 3 = 1 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have e : 2^s = 4^(t+3) * 2 := by
      rw [show s = 2*(t+3)+1 by omega, pow_succ, pow_mul]
      norm_num
    have := four (t+3)
    dsimp only [c]
    omega
  have above : ∀ b ∈ A, b < c := by
    intro b hb
    have le : b ≤ m := Finset.le_sup (f := id) hb
    dsimp only [c]
    omega
  have iter (j : ℕ) (hj : j + 2 ≤ s) : nextCore^[j] c = 2^(s-j)*3^j - 1 := by
    have e := nextCore_iter (s-2-j) j 1 Nat.one_pos
    rw [show s-2-j+2+j = s by omega, mul_one, mul_one, show s-2-j+2 = s-j by omega] at e
    exact e
  have nodrop : ∀ j, j + 2 ≤ s → c ≤ nextCore^[j] c := by
    intro j hj
    rw [iter j hj]
    have pw : 2^(s-j)*2^j ≤ 2^(s-j)*3^j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
    rw [← pow_add, show s-j+j = s by omega] at pw
    dsimp only [c]
    omega
  have nohit : ∀ j < h + c.log2, trajectory j c ≠ 1 := by
    intro j hj
    have lg : c.log2 < s := (Nat.log2_lt (by omega)).mpr (by dsimp only [c]; omega)
    have three := three_gt s (by omega)
    by_cases le : j ≤ s
    · have sh := (Collatz.Wave1.AdelicSpectral.all_odd_shadow s 0 j le).1
      simp only [zero_add, mul_one] at sh
      have pw : 2^j*2^(s-j) ≤ 3^j*2^(s-j) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
      rw [← pow_add, show j+(s-j) = s by omega] at pw
      change trajectory j c + 1 = _ at sh
      omega
    · have sh := (Collatz.Wave1.AdelicSpectral.all_odd_shadow s 0 s le_rfl).1
      simp only [zero_add, mul_one, Nat.sub_self, pow_zero] at sh
      change trajectory s c + 1 = _ at sh
      have split : trajectory j c = trajectory (j-s) (trajectory s c) := by
        rw [← traj_add]; congr 1; omega
      have low := traj_lower (j-s) (trajectory s c)
      rw [← split] at low
      have cap : 2^(j-s) ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
      intro bad
      rw [bad, mul_one] at low
      omega
  have time : timed h c = none := first_none _ _ nohit
  have notree : tree c = false := by
    have ge := nodrop 1 (by omega)
    rw [Function.iterate_one] at ge
    have p7 : 0 < 2^(s-7) := by positivity
    rw [tree]
    split_ifs with h1 h2
    · dsimp only [c] at h1; omega
    · omega
    · rfl
  refine ⟨c, mod4, mod3, above, fun j hj => nodrop j (by omega), fun P bounded => ?_⟩
  have reject : ¬P c := by
    intro yes
    rcases bounded c odd yes with mem | ⟨j, _, hj, drop⟩
    · exact (lt_irrefl _ (above c mem))
    · exact absurd drop (not_lt.mpr (nodrop j (by omega)))
  refine ⟨reject, fun a => ?_⟩
  have lo : 32 ≤ 2^a*c := by
    have : 1 ≤ 2^a := Nat.one_le_two_pow
    have : 127 ≤ c := by
      have : 2^7 ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [c]; omega
    nlinarith
  obtain ⟨u, v, hu, tag, miss⟩ := (blocked_firing_iff h a c odd lo).mpr
    ⟨mod3, no_cone mod4, time, notree⟩
  refine ⟨u, v, hu, tag, ?_⟩
  rintro (old | ⟨_, yes⟩)
  · exact miss old
  · rw [hu, Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0), odd_core odd] at yes
    exact reject yes

/-- The Wave 9C bounded-delay test, restated here: the first core below the entry
core among the next `D` cores. -/
def firstDrop : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | D+1, entry, z =>
    let d := nextCore z
    if d < entry then some d else firstDrop D entry d

/-- Recursive descent to the three anchors with at most `D` cores between drops. -/
def descend (D : ℕ) : ℕ → ℕ → Bool
  | 0, c => decide (c = 1 ∨ c = 487 ∨ c = 731)
  | fuel+1, c => decide (c = 1 ∨ c = 487 ∨ c = 731) || (firstDrop D c c).any (descend D fuel)

def accepts (D c : ℕ) : Bool := descend D c c

private theorem firstDrop_spec : ∀ D entry z d : ℕ, firstDrop D entry z = some d →
    ∃ j, 1 ≤ j ∧ j ≤ D ∧ nextCore^[j] z = d ∧ d < entry := by
  intro D
  induction D with
  | zero => intro _ _ _ hd; simp [firstDrop] at hd
  | succ D ih =>
    intro entry z d hd
    simp only [firstDrop] at hd
    split_ifs at hd with lt
    · obtain rfl : nextCore z = d := by simpa using hd
      exact ⟨1, le_rfl, by omega, rfl, lt⟩
    · obtain ⟨j, j1, jD, hj, small⟩ := ih entry (nextCore z) d hd
      exact ⟨j+1, by omega, by omega, by rw [Function.iterate_succ_apply]; exact hj, small⟩

/-- The bounded-delay descent guard is a bounded-lookahead guard over its anchors. -/
theorem delay_guard_bounded (D : ℕ) :
    BoundedLookahead D {1, 487, 731} (fun c => accepts D c = true) := by
  intro c _ yes
  have shape : ∀ fuel, descend D fuel c = true →
      c ∈ ({1, 487, 731} : Finset ℕ) ∨ ∃ j, 1 ≤ j ∧ j ≤ D ∧ nextCore^[j] c < c := by
    intro fuel ok
    cases fuel with
    | zero =>
      left
      simpa [descend] using ok
    | succ fuel =>
      simp only [descend, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
      rcases ok with anchor | ⟨d, hd, _⟩
      · left; simpa using anchor
      · obtain ⟨j, j1, jD, hj, small⟩ := firstDrop_spec D c c d hd
        exact Or.inr ⟨j, j1, jD, hj ▸ small⟩
  exact shape c yes

/-- Every delay and every allowance leave an explicit residual ray for the
bounded-delay descent guard. -/
theorem delay_guard_residual (h D : ℕ) :
    ∃ c : ℕ, c % 4 = 3 ∧ c % 3 ≠ 0 ∧ 731 < c ∧ accepts D c = false ∧
      ∀ a : ℕ, ∃ u v : Word, value u = 2^a*c ∧ TaggedStep 8 u v ∧
        ¬(Guarded h u v ∨ (TaggedStep 8 u v ∧ accepts D ((value u).divMaxPow 2) = true)) := by
  obtain ⟨c, m4, m3, above, _, all⟩ := bounded_lookahead_ray h D {1, 487, 731}
  obtain ⟨reject, rays⟩ := all _ (delay_guard_bounded D)
  exact ⟨c, m4, m3, above 731 (by simp), by simpa using reject, rays⟩

private theorem traj_halving (e q i : ℕ) (hi : i ≤ e) : trajectory i (2^e*q) = 2^(e-i)*q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨d, hd⟩ : ∃ d, e - i = d + 1 := ⟨e-i-1, by omega⟩
    rw [trajectory, ih (by omega), hd, show e-(i+1) = d by omega, pow_succ,
      show 2^d*2*q = 2*(2^d*q) by ring]
    unfold T
    split <;> omega

private theorem core_data (c : ℕ) (odd : c % 2 = 1) :
    ∃ e q, T c = 2^e*q ∧ q % 2 = 1 ∧ nextCore c = q := by
  have pos : T c ≠ 0 := by unfold T; split <;> omega
  have eqn := Nat.divMaxPow_mul_pow_padicValNat 2 (T c)
  have nd := Nat.not_dvd_divMaxPow (p := 2) (by decide) pos
  exact ⟨padicValNat 2 (T c), (T c).divMaxPow 2, by rw [mul_comm]; exact eqn.symm, by omega, rfl⟩

private theorem core_reached (c : ℕ) (odd : c % 2 = 1) :
    ∀ j, nextCore^[j] c % 2 = 1 ∧ ∃ k, trajectory k c = nextCore^[j] c := by
  intro j
  induction j with
  | zero => exact ⟨odd, 0, rfl⟩
  | succ j ih =>
    obtain ⟨od, k, hk⟩ := ih
    obtain ⟨e, q, hT, hq, hc⟩ := core_data _ od
    rw [Function.iterate_succ_apply', hc]
    refine ⟨hq, k + (e+1), ?_⟩
    rw [traj_add, hk, traj_next, hT, traj_halving e q e le_rfl]
    simp

private theorem core_hits_one : ∀ k c : ℕ, c % 2 = 1 → trajectory k c = 1 →
    ∃ j, nextCore^[j] c = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c odd hit
    by_cases one : c = 1
    · exact ⟨0, one⟩
    cases k with
    | zero => exact absurd hit one
    | succ k =>
      obtain ⟨e, q, hT, hq, hc⟩ := core_data c odd
      rw [traj_next, hT] at hit
      by_cases lt : k < e
      · rw [traj_halving e q k lt.le] at hit
        obtain ⟨d, hd⟩ : ∃ d, e - k = d + 1 := ⟨e-k-1, by omega⟩
        rw [hd, pow_succ] at hit
        have : 2^d*2*q = 2*(2^d*q) := by ring
        omega
      · have split : trajectory k (2^e*q) = trajectory (k-e) q := by
          rw [show k = e + (k-e) by omega, traj_add, traj_halving e q e le_rfl]
          simp
        rw [split] at hit
        obtain ⟨j, hj⟩ := ih (k-e) (by omega) q hq hit
        exact ⟨j+1, by rw [Function.iterate_succ_apply, hc]; exact hj⟩

/-- With no bound on the lookahead, the same descent test accepts every odd core
above one exactly when the frozen conjecture holds. -/
theorem unbounded_lookahead_iff :
    Collatz.Conjecture ↔ ∀ c, c % 2 = 1 → 1 < c → ∃ j, nextCore^[j] c < c := by
  constructor
  · intro hc c odd big
    obtain ⟨k, hk⟩ := (Collatz.Wave1.AdelicSpectral.reaches_one_iff c).mpr (hc c (by omega))
    obtain ⟨j, hj⟩ := core_hits_one k c odd hk
    exact ⟨j, by omega⟩
  · intro drop n hn
    apply (Collatz.Wave1.AdelicSpectral.reaches_one_iff n).mp
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases one : n = 1
      · exact ⟨0, one⟩
      by_cases even : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih (n/2) (by omega) (by omega)
        refine ⟨k+1, ?_⟩
        rw [traj_next]
        have : T n = n/2 := by unfold T; split <;> omega
        rw [this]
        exact hk
      · have odd : n % 2 = 1 := by omega
        obtain ⟨j, hj⟩ := drop n odd (by omega)
        obtain ⟨od, k, hk⟩ := core_reached n odd j
        obtain ⟨k', hk'⟩ := ih _ hj (by omega)
        exact ⟨k + k', by rw [traj_add, hk]; exact hk'⟩

end Collatz.Wave9.RedTeam.Lookahead

namespace Collatz.Wave9.RedTeam.Ghost

open Collatz.Wave7.FiftyPlusCircuits
open Collatz.Wave8.RedTeam.Ghost (gap pairs edited)

/-- A residue of a rational modulo `m`, witnessed by a clearing denominator that is a
unit modulo `m`. -/
def LocalRep (m : ℕ) (x : ℚ) (r : ZMod m) : Prop :=
  ∃ a d : ℤ, IsUnit (d : ZMod m) ∧ (d : ℚ)*x = a ∧ (d : ZMod m)*r = a

private theorem first_summand (w : List ℕ) (hn : w ≠ []) :
    3^w.length ≤ 3*Collatz.Theory.syrOffset w := by
  cases w with
  | nil => contradiction
  | cons a tail =>
    simp only [List.length_cons, pow_succ, Collatz.Theory.syrOffset]
    exact le_trans (by rw [Nat.mul_comm (3^tail.length) 3])
      (Nat.mul_le_mul_left 3 (Nat.le_add_right ..))

private theorem rational_affine (w : List ℕ) (x : ℚ) :
    2^w.sum * w.foldl (fun v d => gap d v) x = 3^w.length*x + (Collatz.Theory.syrOffset w : ℕ) := by
  induction w generalizing x with
  | nil => simp [Collatz.Theory.syrOffset]
  | cons d w ih =>
    simp only [List.sum_cons, List.length_cons, List.foldl_cons, Collatz.Theory.syrOffset,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_add, pow_succ, mul_assoc, ih]
    unfold gap
    field_simp
    ring

/-- Residues propagate through every gap map whenever two is a unit. -/
theorem gap_rep {m : ℕ} (h2 : IsUnit (2 : ZMod m)) {x : ℚ} {r : ZMod m} (t : ℕ)
    (h : LocalRep m x r) :
    ∃ r', LocalRep m (gap t x) r' ∧ (2 : ZMod m)^t * r' = 3*r+1 := by
  obtain ⟨a, d, hu, hx, hp⟩ := h
  have inv : (2 : ZMod m) * ↑(h2.unit⁻¹) = 1 := h2.mul_val_inv
  have key : (2 : ZMod m)^t * ((↑(h2.unit⁻¹) : ZMod m)^t * (3*r+1)) = 3*r+1 := by
    rw [← mul_assoc, ← mul_pow, inv, one_pow, one_mul]
  refine ⟨(↑(h2.unit⁻¹) : ZMod m)^t * (3*r+1), ⟨3*a+d, 2^t*d, ?_, ?_, ?_⟩, key⟩
  · push_cast
    exact (h2.pow t).mul hu
  · push_cast
    unfold gap
    field_simp
    linear_combination 3*hx
  · push_cast
    linear_combination (d : ZMod m)*key + 3*hp

/-- At a modulus where two is a unit, a residue at one phase gives residues at every
later cut, wherever the cuts are placed. -/
theorem every_prefix_rep {m : ℕ} (h2 : IsUnit (2 : ZMod m)) (word : List ℕ) :
    ∀ (x : ℚ) (r : ZMod m), LocalRep m x r →
      ∃ r', LocalRep m (word.foldl (fun y d => gap d y) x) r' := by
  induction word with
  | nil => exact fun x r h => ⟨r, h⟩
  | cons d ds ih =>
    intro x r h
    obtain ⟨r', h', _⟩ := gap_rep h2 d h
    exact ih _ r' h'

/-- A rational cycle has residues at every modulus prime to its denominator `2^S - 3^K`. -/
theorem fixed_point_rep (m : ℕ) (w : List ℕ) (x : ℚ)
    (fix : w.foldl (fun v d => gap d v) x = x)
    (unit : IsUnit ((((2:ℤ)^w.sum - 3^w.length : ℤ)) : ZMod m)) : ∃ r, LocalRep m x r := by
  have rel := rational_affine w x
  rw [fix] at rel
  refine ⟨↑(unit.unit⁻¹) * ((Collatz.Theory.syrOffset w : ℤ) : ZMod m),
    (Collatz.Theory.syrOffset w : ℤ), (2:ℤ)^w.sum - 3^w.length, unit, ?_, ?_⟩
  · push_cast
    linear_combination rel
  · rw [← mul_assoc, unit.mul_val_inv, one_mul]

/-- Integrality is exactly divisibility of the offset by `2^S - 3^K`. Only the primes
of that denominator can ever witness nonintegrality. -/
theorem integral_iff_dvd (w : List ℕ) (x : ℚ) (fix : w.foldl (fun v d => gap d v) x = x)
    (ne : (2:ℤ)^w.sum ≠ 3^w.length) :
    (∃ z : ℤ, x = z) ↔ ((2:ℤ)^w.sum - 3^w.length) ∣ (Collatz.Theory.syrOffset w : ℤ) := by
  have rel := rational_affine w x
  rw [fix] at rel
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by exact_mod_cast (show ((Collatz.Theory.syrOffset w : ℕ) : ℚ) =
      ((2:ℚ)^w.sum - 3^w.length) * z by linear_combination -rel)⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hq : ((Collatz.Theory.syrOffset w : ℕ) : ℚ) = ((2:ℚ)^w.sum - 3^w.length) * z := by
      exact_mod_cast hz
    have nz : ((2:ℚ)^w.sum - 3^w.length) ≠ 0 := by
      intro h
      apply ne
      exact_mod_cast sub_eq_zero.mp h
    apply mul_left_cancel₀ nz
    linear_combination rel + hq

private theorem rep_unique {m : ℕ} {x : ℚ} {r s : ZMod m}
    (hr : LocalRep m x r) (hs : LocalRep m x s) : r = s := by
  obtain ⟨a1, d1, u1, x1, p1⟩ := hr
  obtain ⟨a2, d2, u2, x2, p2⟩ := hs
  have cross : d2 * a1 = d1 * a2 := by
    exact_mod_cast (show (d2:ℚ) * a1 = d1 * a2 by rw [← x1, ← x2]; ring)
  have cz := congrArg (fun n : ℤ => (n : ZMod m)) cross
  simp only [Int.cast_mul] at cz
  rw [← p1, ← p2] at cz
  apply (u1.mul u2).mul_left_cancel
  linear_combination cz

/-- One coupled cut. If integers at two consecutive phases lie within one of the
rational phases and carry their residues at a modulus above `3 + 2^d`, then the
integers satisfy the exact Syracuse relation. -/
theorem coupled_cut (m d : ℕ) (hm : 3 + 2^d ≤ m) (x : ℚ) (X Y : ℤ)
    (rx : LocalRep m x (X : ZMod m)) (ry : LocalRep m (gap d x) (Y : ZMod m))
    (wx : |(X:ℚ) - x| < 1) (wy : |(Y:ℚ) - gap d x| < 1) : 2^d * Y = 3*X + 1 := by
  obtain ⟨a1, d1, u1, x1, p1⟩ := rx
  obtain ⟨a2, d2, u2, x2, p2⟩ := ry
  have two : (2:ℚ)^d * gap d x = 3*x + 1 := by unfold gap; field_simp
  have ident : 2^d * d1 * a2 = 3 * d2 * a1 + d1 * d2 := by
    exact_mod_cast (show (2:ℚ)^d * d1 * a2 = 3 * d2 * a1 + d1 * d2 by
      rw [← x1, ← x2]; linear_combination (d1:ℚ) * d2 * two)
  have iz := congrArg (fun n : ℤ => (n : ZMod m)) ident
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at iz
  rw [← p1, ← p2] at iz
  have zero : ((3*X + 1 - 2^d*Y : ℤ) : ZMod m) = 0 := by
    apply (u1.mul u2).mul_left_cancel
    push_cast
    linear_combination -iz
  have dvd : (m:ℤ) ∣ 3*X + 1 - 2^d*Y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have real : ((3*X + 1 - 2^d*Y : ℤ) : ℚ) = 3*((X:ℚ) - x) - 2^d*((Y:ℚ) - gap d x) := by
    push_cast
    linear_combination -two
  have small : |((3*X + 1 - 2^d*Y : ℤ) : ℚ)| < (m:ℚ) := by
    rw [real]
    have pw : (0:ℚ) < 2^d := by positivity
    have cap : (3:ℚ) + 2^d ≤ m := by exact_mod_cast hm
    calc |3*((X:ℚ) - x) - 2^d*((Y:ℚ) - gap d x)|
        ≤ |3*((X:ℚ) - x)| + |2^d*((Y:ℚ) - gap d x)| := abs_sub _ _
      _ = 3*|(X:ℚ) - x| + 2^d*|(Y:ℚ) - gap d x| := by
          rw [abs_mul, abs_mul, abs_of_pos pw, abs_of_pos (by norm_num : (0:ℚ) < 3)]
      _ < 3 + 2^d := by nlinarith
      _ ≤ m := cap
  have small' : |3*X + 1 - 2^d*Y| < (m:ℤ) := by exact_mod_cast small
  have := Int.eq_zero_of_abs_lt_dvd dvd small'
  omega

/-- The coupled condition that removes every ghost. Integers within one of every phase
of a rational cycle, carrying the residues of the phases at one modulus above
`3 + 2^d` for every gap `d`, force the cycle to be integral. The hypothesis is
needed at every cut of the full cycle. -/
theorem coupled_cycle_integral (m : ℕ) (w : List ℕ) (x : ℚ)
    (fix : w.foldl (fun v d => gap d v) x = x) (ne : (2:ℤ)^w.sum ≠ 3^w.length)
    (gaps : ∀ d ∈ w, 3 + 2^d ≤ m) (X : ℕ → ℤ)
    (lift : ∀ i ≤ w.length,
      LocalRep m ((w.take i).foldl (fun y d => gap d y) x) (X i : ZMod m) ∧
      |(X i : ℚ) - (w.take i).foldl (fun y d => gap d y) x| < 1) : x = X 0 := by
  have nonempty : w ≠ [] := by
    rintro rfl
    exact ne (by simp)
  obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil w nonempty
  have m4 : 4 ≤ m := by
    have := gaps d0 hd0
    have : 1 ≤ 2^d0 := Nat.one_le_two_pow
    omega
  have chain : ∀ i ≤ w.length, (w.take i).foldl (fun y d => gap d y) (X 0 : ℚ) = X i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have lt : i < w.length := by omega
      rw [← List.take_append_getElem lt, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih lt.le]
      obtain ⟨r1, w1⟩ := lift i lt.le
      obtain ⟨r2, w2⟩ := lift (i+1) hi
      rw [← List.take_append_getElem lt, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at r2 w2
      have exact := coupled_cut m w[i] (gaps _ (List.getElem_mem lt)) _ (X i) (X (i+1))
        r1 r2 w1 w2
      unfold gap
      rw [div_eq_iff (by positivity)]
      have : ((2^w[i] * X (i+1) : ℤ) : ℚ) = ((3 * X i + 1 : ℤ) : ℚ) := by rw [exact]
      push_cast at this
      linarith
  have full := chain w.length le_rfl
  obtain ⟨r0, w0⟩ := lift 0 (Nat.zero_le _)
  obtain ⟨rK, wK⟩ := lift w.length le_rfl
  simp only [List.take_zero, List.foldl_nil] at r0 w0
  rw [List.take_length, fix] at rK wK
  rw [List.take_length] at full
  have same : X w.length = X 0 := by
    have cong : ((X w.length - X 0 : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [rep_unique rK r0, sub_self]
    have dvd : (m:ℤ) ∣ X w.length - X 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cong
    have near : |((X w.length - X 0 : ℤ) : ℚ)| < (m:ℚ) := by
      push_cast
      have m4' : (4:ℚ) ≤ m := by exact_mod_cast m4
      calc |(X w.length : ℚ) - X 0| = |((X w.length : ℚ) - x) - ((X 0 : ℚ) - x)| := by ring_nf
        _ ≤ |(X w.length : ℚ) - x| + |(X 0 : ℚ) - x| := abs_sub _ _
        _ < m := by linarith
    have near' : |X w.length - X 0| < (m:ℤ) := by exact_mod_cast near
    have := Int.eq_zero_of_abs_lt_dvd dvd near'
    omega
  have relX := rational_affine w (X 0 : ℚ)
  have relx := rational_affine w x
  rw [full, same] at relX
  rw [fix] at relx
  have nz : ((2:ℚ)^w.sum - 3^w.length) ≠ 0 := by
    intro h
    apply ne
    exact_mod_cast sub_eq_zero.mp h
  apply mul_left_cancel₀ nz
  linear_combination relx - relX

/-! ### A ghost whose first detecting prime is 47 -/

private abbrev K : ℕ := 102016635811536592363655768585153093701009963678851552684809207935931062711326898418124217874414286051177640059603358726409383278449325488279761751868907653092077327616703727294441773954798754023833593821238465952770219115935813368170001301271
private abbrev S : ℕ := 161692542211012493800785241405109079761794891767039130081791343749338842538349480947211941661143560939455666682961192942812607375027519599852092246391371456437062011641756717833819896580728241864683894587324317427600783142557099562861566091127
private abbrev L := 2*S-3*K

/-- The product of all primes from 5 through 43. -/
abbrev M : ℕ := 2180460221945005

private def scale : ℕ := 10^490
private def logA : ℕ := 1177830356563834545387941094705217050684807125647331411073486387948077205281337869296415286382081149499356150702036742836794477445866479710075914866293269354141428258816484287878262818170468993941150902874983291765738224099832979693136848669769580258286916545347738354011131150489730188026277786153758644082315774770723386217421059216877427448908564344175815587885564542101707086620206975230145194111062330143023536738209472897455305815352480356632883969244753644897876174063964012175529114
private def logB : ℕ := 521160011390140183616307870527840213665482857682947742919684077596775096645128904788278419026890563961617028347761571576441407564124453509973566592442206424300067207100646456255878147693285882502739493389364260361850042126280958641818204103199720051912123388895689591604005337046195725723380294834305541721714572794044742814040575522006272236651323924691819185608819396031769295857671428872829768198647516348127527523090962538829470590432059602716256086713408661578826098808362132299340938

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1600000 in
private theorem closeLogs : 0 < (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 ∧
    (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 < 1/2^800 := by
  have A := Collatz.Theory.EffectiveIrrationality.log_enclose_rational
    (u := 1/9) (n := 530) (lo := (logA : ℚ)/scale) (hi := (logA+1 : ℚ)/scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  have B := Collatz.Theory.EffectiveIrrationality.log_enclose_rational
    (u := 13/256) (n := 393) (lo := (logB : ℚ)/scale) (hi := (logB+1 : ℚ)/scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  rw [show 1-((1/9:ℚ):ℝ) = 2^3/3^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at A
  rw [show 1-((13/256:ℚ):ℝ) = 3^5/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at B
  norm_num [logA, logB, scale] at A B
  unfold K S
  push_cast
  constructor <;> linarith only [A.1,A.2,B.1,B.2]

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
private theorem highFixed (k s l : ℕ) (x : ℚ)
    (small : 0 < (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 ∧
      (s:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3 < 1/2^800)
    (fits : (CutArc.quarter ((3:ℤ)^k) (2^s) (3^l) (4^l) 1 true).Fits x x) :
    (2:ℚ)^792 < x := by
  let r : ℝ := 3^k/2^s
  have hexp : Real.exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2) = r := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hlow : 1-1/2^800 < r := by
    have h := Real.add_one_le_exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2)
    rw [hexp] at h
    linarith only [h, small.2]
  have hhi : r < 1 := by
    rw [← hexp, Real.exp_lt_one_iff]
    linarith only [small.1]
  have he : (1-r)*(x:ℝ) = 1+(47/9:ℝ)*r-6*(3^l/4^l:ℝ) := by
    simp only [CutArc.Fits, CutArc.quarter, pow_one, ite_true, Int.cast_add, Int.cast_pow,
      Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at fits
    have hh : 9*(2:ℝ)^s*4^l*x = 9*(3^k*4^l)*x +
        (9*2^s*4^l+47*(3^k*4^l)-54*3^l*2^s) := by exact_mod_cast fits
    dsimp only [r]
    field_simp
    linear_combination hh
  have ht : (3^l/4^l : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (by norm_num) l)
  have hn : 1/8 < (1-r)*(x:ℝ) := by linarith only [he, hlow, ht]
  have hmul := mul_lt_mul_of_pos_right (show 1-r < (1:ℝ)/2^800 by linarith) (by
    norm_num : (0:ℝ) < 2^792)
  have hb : (1-r)*2^792 < (1-r)*(x:ℝ) := by linarith only [hmul, hn]
  exact_mod_cast (lt_of_mul_lt_mul_left hb (by linarith only [hhi]))

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
/-- This altitude bound applies to every cyclic rotation and every ordering
of the K gaps with total S, whenever that rational itinerary closes. -/
theorem every_rotated_phase (w : List ℕ) (x : ℚ)
    (hk : w.length = K) (hs : w.sum = S)
    (fix : w.foldl (fun v d => gap d v) x = x) : (2:ℚ)^792 < x := by
  obtain ⟨lo, hi⟩ := closeLogs
  generalize hK : K = k at hk lo hi
  generalize hS : S = s at hs lo hi
  have admissible : w ≠ [] := by
    intro e
    have hz : k = 0 := by simpa [e] using hk.symm
    rw [hz] at hK
    exact (by decide : K ≠ 0) hK
  have lowN := first_summand w admissible
  have rel := rational_affine w x
  rw [fix, hk, hs] at rel
  rw [hk] at lowN
  have hrel : (2:ℝ)^s*x = 3^k*x + Collatz.Theory.syrOffset w := by exact_mod_cast rel
  have hn : (3:ℝ)^k ≤ 3*Collatz.Theory.syrOffset w := by exact_mod_cast lowN
  let r : ℝ := 3^k/2^s
  have hexp : Real.exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2) = r := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have hr : 1-1/2^800 < r := by
    have h := Real.add_one_le_exp ((k:ℝ)*Real.log 3 - (s:ℝ)*Real.log 2)
    rw [hexp] at h
    linarith only [hi, h]
  have hpos : 0 < 1-r := by
    have hlt : r < 1 := by rw [← hexp, Real.exp_lt_one_iff]; linarith only [lo]
    linarith
  have mass : r ≤ 3*((1-r)*(x:ℝ)) := by
    dsimp only [r]
    field_simp
    linarith only [hn, hrel]
  have bound := mul_lt_mul_of_pos_right (show 1-r < (1:ℝ)/2^800 by linarith) (by
    norm_num : (0:ℝ) < 2^792)
  have hh : (1-r)*2^792 < (1-r)*(x:ℝ) := by linarith only [mass, hr, bound]
  exact_mod_cast (lt_of_mul_lt_mul_left hh hpos.le)

private theorem pairs_size (a : ℕ) : (pairs a).length = 2*a ∧ (pairs a).sum = 3*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    simp only [pairs, List.length_cons, List.sum_cons, ih.1, ih.2]
    omega

private theorem pairs_eval (a : ℕ) (x : ℚ) :
    (pairs a).foldl (fun v d => gap d v) x = (9/8)^a*(x+5)-5 := by
  induction a generalizing x with
  | zero => simp [pairs]
  | succ a ih =>
    simp only [pairs, List.foldl_cons, ih, pow_succ]
    unfold gap
    ring

private theorem tail_eval (l : ℕ) (x : ℚ) :
    (List.replicate l 2).foldl (fun v d => gap d v) x = 1+(3/4)^l*(x-1) := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih, pow_succ]
    unfold gap
    ring

private theorem edited_closes (k s a l : ℕ) (x : ℚ)
    (hk : 2*(a+1)+l = k) (hs : 3*(a+1)+2*l = s)
    (closed : (CutArc.quarter ((3:ℤ)^k) (2^s) (3^l) (4^l) 1 true).Fits x x) :
    (edited a l).length = k ∧ (edited a l).sum = s ∧
      (edited a l).foldl (fun v d => gap d v) x = x := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [edited, List.length_cons, List.length_append, List.length_replicate, (pairs_size a).1]
    omega
  · simp only [edited, List.sum_cons, List.sum_append_nat, List.sum_replicate_nat, (pairs_size a).2]
    omega
  · have slope : (3/4:ℚ)^l*(9/8)^(a+1) = 3^k/2^s := by
      rw [← hk, ← hs, pow_add (3:ℚ) (2*(a+1)) l, pow_add (2:ℚ) (3*(a+1)) (2*l),
        pow_mul (3:ℚ) 2 (a+1), pow_mul (2:ℚ) 3 (a+1), pow_mul (2:ℚ) 2 l,
        show (3:ℚ)^2 = 9 by norm_num, show (2:ℚ)^3 = 8 by norm_num,
        show (2:ℚ)^2 = 4 by norm_num, div_pow, div_pow]
      ring
    calc
      _ = 1+((3/4:ℚ)^l*(9/8)^(a+1))*(x+47/9)-6*(3/4)^l := by
        simp only [edited, List.foldl_cons, List.foldl_append, pairs_eval, tail_eval, pow_succ]
        unfold gap
        ring
      _ = x := by
        rw [slope, div_pow]
        simp only [CutArc.Fits, CutArc.quarter, pow_one, ite_true, Int.cast_add, Int.cast_pow,
          Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at closed
        field_simp
        linear_combination -closed

/-- The compressed arc of the gap word `(2,1)(1,2)^(2K-S-1) 2^(2S-3K)`. -/
def lap : CutArc ℤ := CutArc.quarter (3^K) (2^S) (3^L) (4^L) 1 true

private theorem pow_period (m b t e : ℕ) (per : b^t % m = 1 % m) :
    b^e % m = b^(e % t) % m := by
  conv_lhs => rw [← Nat.mod_add_div e t, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (b^t), per,
    ← Nat.pow_mod, one_pow, ← Nat.mul_mod, mul_one]

private theorem quarter_cast (m k s l r3 r2 r3l r4 : ℕ)
    (h3 : 3^k % m = r3) (h2 : 2^s % m = r2) (h3l : 3^l % m = r3l) (h4 : 4^l % m = r4) :
    let f := CutArc.quarter ((3:ℤ)^k) (2^s) (3^l) (4^l) 1 true
    ((f.a : ℤ) : ZMod m) = 9 * ((r3 : ZMod m) * r4) ∧
    ((f.b : ℤ) : ZMod m) = 9 * (r2 : ZMod m) * r4 + 47 * ((r3 : ZMod m) * r4) - 54 * r3l * r2 ∧
    ((f.d : ℤ) : ZMod m) = 9 * (r2 : ZMod m) * r4 := by
  have c3 : (3 : ZMod m)^k = (r3 : ZMod m) := by rw [← h3, ZMod.natCast_mod]; push_cast; rfl
  have c2 : (2 : ZMod m)^s = (r2 : ZMod m) := by rw [← h2, ZMod.natCast_mod]; push_cast; rfl
  have c3l : (3 : ZMod m)^l = (r3l : ZMod m) := by rw [← h3l, ZMod.natCast_mod]; push_cast; rfl
  have c4 : (4 : ZMod m)^l = (r4 : ZMod m) := by rw [← h4, ZMod.natCast_mod]; push_cast; rfl
  simp only [CutArc.quarter, pow_one, ite_true, Int.cast_mul, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_ofNat, c3, c2, c3l, c4]
  exact ⟨trivial, trivial, trivial⟩

private theorem residuesM :
    3^K % M = 2172681253434662 ∧ 2^S % M = 1894425246804218 ∧ 3^L % M = 506742819485873 ∧ 4^L % M = 1607041668597479 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_period M 3 55440 K (by decide +kernel)]; decide +kernel
  · rw [pow_period M 2 55440 S (by decide +kernel)]; decide +kernel
  · rw [pow_period M 3 55440 L (by decide +kernel)]; decide +kernel
  · rw [pow_period M 4 55440 L (by decide +kernel)]; decide +kernel

private theorem residues47 :
    3^K % 47 = 7 ∧ 2^S % 47 = 7 ∧ 3^L % 47 = 17 ∧ 4^L % 47 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_period 47 3 46 K (by decide +kernel)]; decide +kernel
  · rw [pow_period 47 2 46 S (by decide +kernel)]; decide +kernel
  · rw [pow_period 47 3 46 L (by decide +kernel)]; decide +kernel
  · rw [pow_period 47 4 46 L (by decide +kernel)]; decide +kernel

private theorem denUnit : IsUnit (((lap.d - lap.a : ℤ)) : ZMod M) := by
  obtain ⟨h3, h2, h3l, h4⟩ := residuesM
  obtain ⟨ha, _, hd⟩ := quarter_cast M K S L _ _ _ _ h3 h2 h3l h4
  rw [Int.cast_sub]
  change IsUnit (((CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).d : ZMod M) -
    ((CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).a : ZMod M))
  rw [ha, hd]
  exact IsUnit.of_mul_eq_one (815761317587976 : ZMod M) (by decide +kernel)

private theorem den47 : ((lap.d - lap.a : ℤ) : ZMod 47) = 0 ∧ ((lap.b : ℤ) : ZMod 47) ≠ 0 := by
  obtain ⟨h3, h2, h3l, h4⟩ := residues47
  obtain ⟨ha, hb, hd⟩ := quarter_cast 47 K S L _ _ _ _ h3 h2 h3l h4
  rw [Int.cast_sub]
  change ((CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).d : ZMod 47) -
    ((CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).a : ZMod 47) = 0 ∧
    ((CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).b : ZMod 47) ≠ 0
  rw [ha, hb, hd]
  decide +kernel

attribute [local irreducible] lap

private theorem nonzeroDen : lap.d - lap.a ≠ 0 := by
  intro h
  have u := denUnit
  rw [h, Int.cast_zero] at u
  exact (by decide : (0 : ZMod M) ≠ 1) (isUnit_zero_iff.mp u)

/-- The rational fixed point of the arc. -/
def entry : ℚ := (lap.b : ℚ) / ((lap.d - lap.a : ℤ) : ℚ)

private theorem cleared : ((lap.d - lap.a : ℤ) : ℚ) * entry = lap.b := by
  unfold entry
  have hn : ((lap.d - lap.a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonzeroDen
  field_simp

private theorem fits : lap.Fits entry entry := by
  have he := cleared
  rw [Int.cast_sub] at he
  unfold CutArc.Fits
  linarith only [he]

private theorem fits' : (CutArc.quarter ((3:ℤ)^K) (2^S) (3^L) (4^L) 1 true).Fits entry entry := by
  have h := fits
  unfold lap at h
  exact h

/-- An explicit closed rational gap word above `2^792` whose phases have residues at every
prime from 5 through 43 at every cut. It is not integral, and the prime 47 shows it. -/
theorem moving_prime_ghost :
    let w := edited (2*K-S-1) L
    w.length = K ∧ w.sum = S ∧ w.foldl (fun v d => gap d v) entry = entry ∧
    (2:ℚ)^792 < entry ∧ (¬ ∃ z : ℤ, entry = z) ∧
    (∀ word : List ℕ, ∃ r : ZMod M, LocalRep M (word.foldl (fun y d => gap d y) entry) r) ∧
    ∀ (u : List ℕ) (x : ℚ), u.length = K → u.sum = S →
      u.foldl (fun v d => gap d v) x = x → (2:ℚ)^792 < x := by
  have closes := edited_closes K S (2*K-S-1) L entry (by decide +kernel) (by decide +kernel) fits'
  refine ⟨closes.1, closes.2.1, closes.2.2, highFixed K S L entry closeLogs fits', ?_, ?_,
    fun u x hk hs fix => every_rotated_phase u x hk hs fix⟩
  · rintro ⟨z, hz⟩
    have he := cleared
    rw [hz] at he
    have hz' : (lap.d - lap.a) * z = lap.b := by exact_mod_cast he
    have h47 := congrArg (fun n : ℤ => (n : ZMod 47)) hz'
    simp only [Int.cast_mul] at h47
    rw [den47.1, zero_mul] at h47
    exact den47.2 h47.symm
  · intro word
    have two : IsUnit (2 : ZMod M) :=
      IsUnit.of_mul_eq_one (1090230110972503 : ZMod M) (by decide +kernel)
    have base : LocalRep M entry (↑(denUnit.unit⁻¹) * ((lap.b : ℤ) : ZMod M)) :=
      ⟨lap.b, lap.d - lap.a, denUnit, cleared, by rw [← mul_assoc, denUnit.mul_val_inv, one_mul]⟩
    exact every_prefix_rep two word entry _ base

end Collatz.Wave9.RedTeam.Ghost

namespace Collatz.Wave9.RedTeam.Escape

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave5.TileHeight
open Collatz.Wave4.RewritingAndTiles.Tiles (rate window_geometry prefix_window_iff)

/-- Arithmetic on the two reported sweep values: the winner of the band
`(2^25, 2^26]` exceeds one and stays below the all-time ratio `R_45(83)`. The masses
themselves come from the external sweep. -/
theorem reported_band_ratio :
    3^199 * 58915199 < 2^199 * 8583803174884093410835448720351780854038528 ∧
    (2^199 * 8583803174884093410835448720351780854038528) * (3^45 * 83) < (2^45 * 42060480512) * (3^199 * 58915199) := by
  decide +kernel

/-- CRT variant 20 in the family with 2720 odd shortcuts, 201 tiles and 20 predecessors. -/
private def liftIndex : ℕ := 861335894408129583857686038095841715944879558200068415954986779847991541862204373983688842005328576565573423674432014511815756064248670359815282090691624622371008853949421367903873604529311683090969350089676591206277958479874583223434977454801510280301902031951273147633557345239011814443679426125620871021498932571710553377432445252817467180864939209490992502577143005108070761883620547548925230624616500178714820083591552309175142098300890865197426401248083450231122830271697521116693016339865199097945619133164921482988552756316886893275719270600599236237475924271919345030723170372778484384441524366560239522620869520438715169806791259923217898083202646529224643761023048063041861250661821870974724866638764659342032690121846702451079708697747977843746727395826832707270672689542408359980651817746741831978481081257375659437941468471056090202361799960940704989433453539191065104371779516769502972442285238457584818953959573541322922303349838080472825661701827789186232069325906210618090470242801142174174593537363669774339980970662183837978643587073945310542058503044363082432945513038786636300130548697698038620461027955634634752648028019303054584365586957749473585585851412162647603259821098286527493942339139382964051505680996128763561767731947004479342799131176665386397465671950811280117292618570931965813560187862215158335384152289293033108518033543481396927560731995055416682482650569976716484454251909966409633902407472792505814505533833723864072671261922111688156221616087840076139199679667750957864530750094981239814822316201302346114333214012740393309476377342655120947573472132775433705014300281359615085406422927563899993168288504

def start : ℕ := 2^2720 * (liftIndex+1) - 1

private def tileEntry : ℕ := 3^2720 * (liftIndex+1) - 1

private def aboveTo (floor target : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == target
  | k+1, n => decide (floor ≤ n) && aboveTo floor target k (Collatz.step n)

private theorem aboveTo_sound {floor target k n : ℕ} (h : aboveTo floor target k n = true) :
    Collatz.iter k n = target ∧ ∀ j < k, floor ≤ Collatz.iter j n := by
  induction k generalizing n with
  | zero => simpa [aboveTo, Collatz.iter] using h
  | succ k ih =>
    obtain ⟨hn,ht⟩ : floor ≤ n ∧ aboveTo floor target k (Collatz.step n) = true := by
      simpa [aboveTo] using h
    obtain ⟨hit,early⟩ := ih ht
    refine ⟨hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact hn
    | succ j => exact early j (by omega)

private theorem iter_join (a b n : ℕ) : Collatz.iter (a+b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)


private theorem chain {floor a b x y z : ℕ}
    (h1 : Collatz.iter a x = y ∧ ∀ j < a, floor ≤ Collatz.iter j x)
    (h2 : Collatz.iter b y = z ∧ ∀ j < b, floor ≤ Collatz.iter j y) :
    Collatz.iter (a+b) x = z ∧ ∀ j < a+b, floor ≤ Collatz.iter j x := by
  refine ⟨by rw [iter_join, h1.1, h2.1], fun j hj => ?_⟩
  by_cases lt : j < a
  · exact h1.2 j lt
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [iter_join, h1.1]
    exact h2.2 i (by omega)

private def mark1 : ℕ := 680735334113639751492032198911167843265895119641482843917809542359483086682590753912476080487254287115309999661637519154780147124336371105918713337234802834068505550624438815926952359896818266393595569160478103545922614057760621742420239833541411877817949112280388861617154147353705066234144582640748887798725879576671026798061135632043240282003743747884100344275627907140827124575058485933895547940915732570347024663994510530806643249604333045706010347210522925960246614987294905878877259123285155177814707110137463604209733250212666555114276523188845137083315423635385323298846933069989524827018467599197583314649729842338570449538376261065802778748711811495515596265645672167714355864775377306446385555828547211858297968400747366066332719694594150275304097565972059692012732294733573968838520750340182682645075238199924302041301176247802031032701402422445341969534239589770345024027732097425125929270467162018864139853127018363983740632830206757574921031166935214613682589939393205687449220741356373427419630420418888043902470123850842209369045623341658164979659851473202296109116318105861943394928169194726210017360843192330595141239912558531948279013509114591780911422967377354450953276770442223971009781357521578561469781923434997003712461080182246292055956920691969445035782633282467884407769164786220635177260567072513994489535124548299713203552206714936652399279008454331673675442973302382381834269847513073517574862640037387477956468252746881818732951139032291777270027361494942390241761217016218430065017744145855858095372987057267938789793905514867378985809137760050278300006757138087732139628233498503751231561534703316776153623028173714550911438612911098746219249877878733413866561668318783242083909026680767993561914898762173130170470161463930497959025468082749597787417770042704409179196105070153536180110691356575311729434164133625011943916715085485446276873180917628650941838855112722938239670714128538151583799148003465488782567707987111269111068639588746950619660505908546922376661286672641251800082120774906658931461604834761103379456708870598136346009901186116202662811707809254211370559852103414458638620725321268400815621083206738263062022432807758484871000438638106306670601476377145196012683637308368850412787432911331470412591845944654338430076040622553028125450954961903816879542686918426380102065727351092332825390272436188590446979833227300026974565701252134316665481669648893209878912215949125091922732449795555590108967540678841588190408716348231530702327853198744095312404114133491402726574375683200622404149453677338047131068834813505246182197982940365462799379749781161059973039152663431183842427449752034525806617046992408837454298503183379986305258269811242903035442517597541863435509986736974083642947169563078557484723908175872659154096985848719946890602059421915769335661006840067773446897182806677774379909237008163308486460172542996613946196220111237290786941203282756437384537382631149594245657955232919200847536485770700538181665802104388576510162090727597125840020401837544328694
private def mark2 : ℕ := 5077869240427203145993207150354178313946289480542323287232685490668491851750508563696835590407834994529727565553041510855982178367989551899633385030972932808165601921037452618041153089636225292895953216984704183050076582525707140751588511512033229491773485850211548453665628710374259624466602712777243287850387379057132402731766277145561443197330270861107708592804741585806338978788741069178858112543966160382634205939034930712584261013098877241567794995264696874513687512683106741438452092699742835302297511259131733828487914316643708890574899900144551975304582615662749737051881116519161495156768771967716561274519998522622002674146355656842834370964433352498060858119223477041451862765413041345260575377628015760392405009186465209184512925796750902377652895203189517613320762235208386828766151132467197103099780447153793807249121465569204805581530252821814121162498938872713884999829292954551882330890875204715199196551441247682153079885948802158857667109116774381345207191194408942605170764707244211792796634772288427868779406179684768769674409545001252495956818390591383763427728864721553242665769220897143160422053824559989522694075462548978930390592856596860243428092342332756638463929138051220409682051930535755417290873182636540885055997168474860933543016270158222987573860022942853819783562789669560664510020817206262349394228562491161807202053986411981860192153070143146965295662697758791122511466374968647108409188588628517834716096341510845430968631502642425773251391372670517878355885782336741939595711634717629031286472619919655131216894453916330525596983516538547959778919944776107283807550864173871105839948971215080769346359878541072243320374390576556110270447270554472661248371416852431010720218030815945716783235466496172972794810022656844065566490126874545494590998280795745984416914003424513034286501994969025130740580742510413003357799134373072293796376749653452054644301381206643404248100234594250430101007467324991603261703412703800869575437960664480547321254192527009399371597154961387201826837457871992035291398214077867765255103830683843021224091033194696234238234879958964988080257491267241009467672083885569488356476891526883768347428640015343549890918880910845103122488452523389500901342567265348312749797027242963039384388358602892675020407151229570870991720839102136546376980723474046837919306263921837764987709158741376835332589169709726735836242979355124167944838517299377559109920645400
private def mark3 : ℕ := 82451723358461525700713589306809950314302255299136183448257170516445188099552396012870889948927570474634157590182534619058895363655996273439338804358695108163818660616365137751321039687162815742787948259986874437390358420921867708936580740957276719537166474253484932707173395363797170357741800156866521945122938650014939455745703092023321123360883465666442052802956048007227282698173407293107901776214326439499280655563744617753547629351511770917324307632330495019666181726392448040184826302625055832413736131481489587138034318284147360541653807011810918936706819871811733481195636011493056604137179951953947308356331934012245591040358090116555116957554326248575321147091494532675469001257522875227377658609509306220808860656375183954376639400362264792576688174802133143370558511341963202772609472749524807375346327876003782141442547983001320204898898135211427852058146531867311216405372860648639778582595543835263553040130375873432490660440310329665787450459983699875574200821983797929012434083346730940482020707357193218027141553544078848195056711360501503934890613490556466478724655526649250186295329649219459462027386262734128466082450647801705607599190002842568035280670254426917846632362584198231797045633891654033675702058223543905677479884065478516983499218038663604133146315097141442315455164767051349559423646011589365728185126616952344210272294843107939894345361171896381028847703971995493609246425707248128150258374834144271103986331437240151112525757998209834551203338400106792826321800265239336802684794167357581425048996862772914549999335126492845443499976409485551193170719946584689330700460888936781158924347252100374591467193257795984448688443261333929429668772951602116934262368263738360753169459140042640034607164672836609793272459693511554771560998864462868414681103944895978080366060529768354987249573791241
private def mark4 : ℕ := 8221536182189865544316879659946972672712667075720860641986395601276072820201121893451430432134049202917633733263627052334049840127396340090612063389135646119038100997954684908054314010214581595795602598377651232613224049327576510408499208208915609239237970216947293674840142258651576559472239303950320774074242099377470194569483352166866468673013134965846475628719815942880575355508496045752118971109961469000561807190596632309456822810815783694097812763265083390973618080753784427804856807769549424871180803405255162979945893939035765731824705574300679361885744256191069735878512381632414693245400636185194755431447491589606253972635186430536848453950514433777023825658992208388504872914853874822697499827583686410886504519248384791450546220066737130709777215324380880159931397948260365482527491467762221027032131423428583289643109405677656730916258171731129626929686173625267540153838061407407396432721339166593790627169648010434630368824189675354368900287214771001939082562156836776457300772967825525555657810997596093868716521953652855152318859583619179344546517914006113693128055067833879978215449966999128165020547642368106667622913406422895333069350537581650536754507910703263945618494277956204746280127846739996436936968488534175962904224764907853314
private def mark5 : ℕ := 10221271909089209358582305356569656475896588087446753229281769038501048054968352343412969024991208344867645041200317989338792252826558581878315370145328411298803403734985072358623113431615588908197704335087416232868633835523809793961875223936069382400173020796993975648469711182570366877823030658410155255448650317797947535764950193841275331511517123491964058783924706050679884080618740132603812155051116500456440630604978127233717173288764448740734792959865075390575533181519458997472067379554730722708561203801963355738750679585691353235571647988081195904924265113010825201101534338477525094691431291269727426828979148736793990505060747081735802421810014

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg0 : Collatz.iter 15000 start = mark1 ∧
    ∀ j < 15000, 2^71 ≤ Collatz.iter j start :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) mark1 15000 start = true)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg1 : Collatz.iter 15000 mark1 = mark2 ∧
    ∀ j < 15000, 2^71 ≤ Collatz.iter j mark1 :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) mark2 15000 mark1 = true)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg2 : Collatz.iter 15000 mark2 = mark3 ∧
    ∀ j < 15000, 2^71 ≤ Collatz.iter j mark2 :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) mark3 15000 mark2 = true)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg3 : Collatz.iter 15000 mark3 = mark4 ∧
    ∀ j < 15000, 2^71 ≤ Collatz.iter j mark3 :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) mark4 15000 mark3 = true)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg4 : Collatz.iter 15000 mark4 = mark5 ∧
    ∀ j < 15000, 2^71 ≤ Collatz.iter j mark4 :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) mark5 15000 mark4 = true)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 16000000 in
private theorem leg5 : Collatz.iter 14560 mark5 = 1397952523832383271393 ∧
    ∀ j < 14560, 2^71 ≤ Collatz.iter j mark5 :=
  aboveTo_sound (by decide +kernel : aboveTo (2^71) 1397952523832383271393 14560 mark5 = true)

/-- Exact first raw passage below `2^71` on the longest of the 175 flights. -/
theorem first_floor :
    Collatz.iter 89560 start = 1397952523832383271393 ∧
    1397952523832383271393 < 2^71 ∧ ∀ j < 89560, 2^71 ≤ Collatz.iter j start := by
  have h := chain (chain (chain (chain (chain (leg0) leg1) leg2) leg3) leg4) leg5
  exact ⟨h.1, by decide, h.2⟩

set_option maxRecDepth 10000 in
/-- First ordinary hit at one, including every raw time before the hit. -/
theorem first_one : Collatz.iter 89933 start = 1 ∧ ∀ j < 89933, Collatz.iter j start ≠ 1 := by
  have h := aboveTo_sound (by decide +kernel : aboveTo 2 1 373 1397952523832383271393 = true)
  have hj (j : ℕ) : Collatz.iter (89560+j) start = Collatz.iter j 1397952523832383271393 :=
    by rw [iter_join, first_floor.1]
  refine ⟨(hj 373).trans h.1, ?_⟩
  intro j hj'
  by_cases lt : j < 89560
  · have := first_floor.2.2 j lt
    omega
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [hj]
    have := h.2 i (by omega)
    omega

private abbrev TileRow (n : ℕ) : Prop :=
  alphabetWord (sourceWord n) = true ∧
    base * trajectory 27 n = gain * n + offset 27 n ∧
    4147566280 ≤ offset 27 n ∧ offset 27 n ≤ 14836183480

/-- Carry the center forward once per row. At the end also test the failed next tile. -/
private def flightRows : ℕ → ℕ → Bool
  | 0, n => !alphabetWord (sourceWord n)
  | k+1, n => decide (TileRow n) && flightRows k (trajectory 27 n)

private theorem traj_sum (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

private theorem shift_tile (n j : ℕ) : tileSource n (j+1) = tileSource (trajectory 27 n) j := by
  simp only [tileSource, Nat.mul_succ, Nat.add_comm (27*j) 27, traj_sum]

private theorem rows_sound {n k : ℕ} (h : flightRows k n = true) :
    (∀ i < k, TileRow (tileSource n i)) ∧ alphabetWord (sourceWord (tileSource n k)) = false := by
  induction k generalizing n with
  | zero => simpa [flightRows, tileSource, trajectory] using h
  | succ k ih =>
    obtain ⟨first, rest⟩ : TileRow n ∧ flightRows k (trajectory 27 n) = true := by
      simpa [flightRows] using h
    obtain ⟨rows, rejected⟩ := ih rest
    refine ⟨?_, by rw [shift_tile n k]; exact rejected⟩
    intro i hi
    cases i with
    | zero => exact first
    | succ i => rw [shift_tile]; exact rows i (by omega)

private theorem rows_survive {n k : ℕ} (rows : ∀ i < k, TileRow (tileSource n i)) : Survives n k := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have eqn (i : ℕ) (hi : i < k) : base*x (i+1) = gain*x i+c i := by
    simpa only [x, c, tileSource, Nat.mul_succ, traj_sum] using (rows i hi).2.1
  refine ⟨fun i hi => (rows i hi).1, fun i hi => ⟨_, (eqn i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lo (i : ℕ) (hi : i < k) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (rows i hi).2.2.1
    have hi (i : ℕ) (hj : i < k) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (rows i hj).2.2.2
    refine ⟨((x k : ℝ)+sharpLo)/rate^k, (prefix_window_iff x c k eqn lo hi).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi k (x k)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 16000000 in
set_option exponentiation.threshold 8200 in
/-- All first 2720 shortcuts are odd. Exactly 201 sharp-window tiles follow. -/
theorem mixed_prefix : 2^8191 ≤ start ∧ start < 2^8192 ∧ oddCount 2720 start = 2720 ∧
    Survives (Collatz.iter 5440 start) 201 ∧ ¬ Survives (Collatz.iter 5440 start) 202 := by
  have ⟨endpoint, odds⟩ := all_odd_shadow 2720 liftIndex 2720 le_rfl
  change oddCount 2720 start = 2720 at odds
  have same : trajectory 2720 start = tileEntry := by
    change trajectory 2720 start + 1 = _ at endpoint
    simp only [Nat.sub_self, pow_zero, mul_one] at endpoint
    unfold tileEntry
    omega
  have raw : Collatz.iter 5440 start = tileEntry := by
    rw [trajectory_eq_iter, odds] at same
    exact same
  have cert := rows_sound (by decide +kernel : flightRows 201 tileEntry = true)
  rw [raw]
  refine ⟨by decide +kernel, by decide +kernel, odds, rows_survive cert.1, ?_⟩
  intro next
  have bad := next.1 201 (by decide)
  simp [cert.2] at bad

end Collatz.Wave9.RedTeam.Escape

-- DEPENDENCY REPORTS
#print axioms Collatz.Wave9.RedTeam.Joint.iter_eq_iterate
#print axioms Collatz.Wave9.RedTeam.Joint.collatz_instance
#print axioms Collatz.Wave9.RedTeam.Joint.toy_linear_count
#print axioms Collatz.Wave9.RedTeam.Joint.toy_backward_growth
#print axioms Collatz.Wave9.RedTeam.Joint.toy_tao
#print axioms Collatz.Wave9.RedTeam.Joint.toy_joint
#print axioms Collatz.Wave9.RedTeam.Joint.no_joint_transfer
#print axioms Collatz.Wave9.RedTeam.Joint.twin_mod_four
#print axioms Collatz.Wave9.RedTeam.Joint.twin_even
#print axioms Collatz.Wave9.RedTeam.Joint.twin_odd
#print axioms Collatz.Wave9.RedTeam.Joint.twin_tao
#print axioms Collatz.Wave9.RedTeam.Joint.twin_backward_growth
#print axioms Collatz.Wave9.RedTeam.Joint.twin_joint
#print axioms Collatz.Wave9.RedTeam.Banks.bad_survives
#print axioms Collatz.Wave9.RedTeam.Banks.stage_budget
#print axioms Collatz.Wave9.RedTeam.Banks.toy_iterated_stall
#print axioms Collatz.Wave9.RedTeam.Banks.toy_stall_attained
#print axioms Collatz.Wave9.RedTeam.Overlap.delta_micro
#print axioms Collatz.Wave9.RedTeam.Overlap.extremal_chain
#print axioms Collatz.Wave9.RedTeam.Overlap.sustained_cap
#print axioms Collatz.Wave9.RedTeam.Overlap.sustained_ge_delta
#print axioms Collatz.Wave9.RedTeam.Overlap.sustained_values
#print axioms Collatz.Wave9.RedTeam.Overlap.overlap_scalar_obstruction
#print axioms Collatz.Wave9.RedTeam.Lookahead.bounded_lookahead_ray
#print axioms Collatz.Wave9.RedTeam.Lookahead.delay_guard_bounded
#print axioms Collatz.Wave9.RedTeam.Lookahead.delay_guard_residual
#print axioms Collatz.Wave9.RedTeam.Lookahead.unbounded_lookahead_iff
#print axioms Collatz.Wave9.RedTeam.Ghost.gap_rep
#print axioms Collatz.Wave9.RedTeam.Ghost.every_prefix_rep
#print axioms Collatz.Wave9.RedTeam.Ghost.fixed_point_rep
#print axioms Collatz.Wave9.RedTeam.Ghost.integral_iff_dvd
#print axioms Collatz.Wave9.RedTeam.Ghost.coupled_cut
#print axioms Collatz.Wave9.RedTeam.Ghost.coupled_cycle_integral
#print axioms Collatz.Wave9.RedTeam.Ghost.every_rotated_phase
#print axioms Collatz.Wave9.RedTeam.Ghost.moving_prime_ghost
#print axioms Collatz.Wave9.RedTeam.Escape.reported_band_ratio
#print axioms Collatz.Wave9.RedTeam.Escape.first_floor
#print axioms Collatz.Wave9.RedTeam.Escape.first_one
#print axioms Collatz.Wave9.RedTeam.Escape.mixed_prefix
