import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic
import Collatz.Theory.ContinuedFractionsAndWords
import Collatz.Wave2.EscapeObstruction
import Collatz.Wave2.DisproofAndMetaBarriers

/-! Density-dependent complexity, disjoint cubes, and arithmetic tests for aligned tile itineraries. -/

namespace Collatz.Wave3.AperiodicEscape

open Collatz.Theory Collatz.Wave1.AdelicSpectral Collatz.Wave2.EscapeObstruction Filter Topology

/-- Odd-input frequency in the first `m` shortcut steps (zero at time zero). -/
noncomputable def oddDensity (n m : ℕ) : ℝ := (oddCount m n : ℝ) / m

noncomputable def criticalDensity : ℝ := Real.log 2 / Real.log 3

/-- The exact number of length-`b` factors occurring anywhere in the infinite word. -/
noncomputable def factorComplexity (w : ℕ → Bool) (b : ℕ) : ℕ :=
  (Set.toFinite (Set.range (factorAt w b))).toFinset.card

private theorem count_le_time (n m : ℕ) : oddCount m n ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold oddCount; split <;> omega

private theorem escape_injective {n : ℕ} (he : Escapes n) :
    Function.Injective (fun i => trajectory i n) := by
  suffices noRep : ∀ i d, 0 < d → trajectory i n ≠ trajectory (i+d) n by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (noRep i (j-i) (by omega) (by simpa [Nat.add_sub_cancel' h'.le] using h))
    · exact h'
    · exact False.elim (noRep j (i-j) (by omega) (by simpa [Nat.add_sub_cancel' h'.le] using h.symm))
  intro i d hd eq
  have shift (s : ℕ) : trajectory (i+s) n = trajectory (i+d+s) n := by
    induction s with
    | zero => simpa using eq
    | succ s ih => exact congrArg T ih
  have rep (k : ℕ) : trajectory (i+d*k) n = trajectory i n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show i+(d*k+d) = i+d+d*k by omega, ← shift, ih]
  obtain ⟨K, hK⟩ := he (trajectory i n)
  have htime : K ≤ i+d*K := by have := Nat.le_mul_of_pos_left K hd; omega
  exact (Nat.ne_of_lt (hK _ htime)) (rep K).symm

private theorem density_bounded (n : ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (oddDensity n) := by
  refine ⟨1, ?_⟩
  change ∀ᶠ m in atTop, oddDensity n m ≤ 1
  apply Eventually.of_forall
  intro m
  change (oddCount m n : ℝ) / m ≤ 1
  by_cases hm : m = 0
  · simp [hm]
  · apply (div_le_iff₀ (by positivity : 0 < (m : ℝ))).2
    simpa using (show (oddCount m n : ℝ) ≤ m by exact_mod_cast count_le_time n m)

private theorem log_height {n m : ℕ} (hn : 0 < n) (hi : Function.Injective (fun i => trajectory i n))
    (hm : 0 < m) (hx : 0 < trajectory m n) :
    Real.log (trajectory m n) ≤ (oddCount m n : ℝ)*Real.log 3 - m*Real.log 2 +
      Real.log n + (Real.log 5 + Real.log m)/3 := by
  have ho := count_le_time n m
  have hb := (distinct_product_bounds hn hi m).2
  have hnat : (2^m * trajectory m n)^3 ≤ (3^oddCount m n * n)^3 * (5*m) := by
    exact (show (2^m * trajectory m n)^3 ≤ (3^oddCount m n*n)^3 * (3*oddCount m n+2)
      by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have hr : ((2:ℝ)^m * trajectory m n)^3 ≤
      ((3:ℝ)^oddCount m n * n)^3 * (5*m) := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity) hr
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at hl
  push_cast at hl
  linarith

/-- The polynomial correction in the injective product estimate has sublinear logarithm. -/
private theorem log_height_eventually {n : ℕ} (hn : 0 < n) (he : Escapes n)
    {p : ℝ} (hp : limsup (oddDensity n) atTop ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Real.log (trajectory m n) < ((p+ε)*Real.log 3 - Real.log 2)*m := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hfreq := eventually_lt_add_pos_of_limsup_le (density_bounded n) hp (half_pos hε)
  have hmTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hmTop
  have hconst : Tendsto (fun m : ℕ => (Real.log n + Real.log 5) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmTop
  have hsmall := (hconst.add hlog).eventually_lt_const (show 0+0 < ε/2*Real.log 3 by rw [zero_add]; positivity)
  obtain ⟨K, hK⟩ := he 0
  filter_upwards [hfreq, hsmall, eventually_gt_atTop 0, eventually_ge_atTop K] with m hfm hsm hm hmK
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change (oddCount m n : ℝ) / m < p+ε/2 at hfm
  have hf := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm').mp hfm) h3
  change (Real.log n + Real.log 5) / m + Real.log m / m < _ at hsm
  rw [← add_div] at hsm
  have hs := (div_lt_iff₀ hm').mp hsm
  have hlnm := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  have hln5 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  have h := log_height hn (escape_injective he) hm (hK _ hmK)
  nlinarith only [h, hf, hs, hlnm, hln5]

/-- Prefix-height spacing converts any strictly positive exponential height rate into
an eventual lower bound for the exact factor count. -/
private theorem complexity_of_log_height {n : ℕ} (he : Escapes n) {s : ℝ} (hs : 0 < s)
    (height : ∀ᶠ i : ℕ in atTop, Real.log (trajectory i n) < s*i) :
    ∀ᶠ b : ℕ in atTop, Real.log 2 / s * b ≤ factorComplexity (fun j => bit j n) b := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.1 height
  filter_upwards [eventually_gt_atTop ((Finset.range M).sup (fun t => trajectory t n))] with b hb
  let N := ⌊Real.log 2 / s * b⌋₊
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : (N : ℝ) ≤ Real.log 2 / s * b := Nat.floor_le (by positivity)
  let F := (Set.toFinite (Set.range (factorAt (fun j => bit j n) b))).toFinset
  have count := factor_dictionary_size (m := b) (N := N) (escape_injective he) (by
    intro i hi
    by_cases hMi : M ≤ i
    · by_cases hx : trajectory i n = 0
      · simp [hx]
      have hlog := (hM i hMi).trans_le
        (mul_le_mul_of_nonneg_left ((show (i : ℝ) ≤ N by exact_mod_cast hi).trans hN) hs.le)
      have hcalc : s * (Real.log 2 / s * b) = b*Real.log 2 := by field_simp
      rw [hcalc, ← Real.log_pow] at hlog
      exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
    · exact (Finset.le_sup (f := fun t => trajectory t n) (Finset.mem_range.mpr (by omega : i < M))).trans_lt
        (hb.trans Nat.lt_two_pow_self)) F.toList (fun i _ => by simp [F])
  change Real.log 2 / s * b ≤ (F.card : ℝ)
  have hcard : N + 1 ≤ F.card := by simpa using count
  exact (Nat.lt_floor_add_one (Real.log 2 / s * b)).le.trans (by exact_mod_cast hcard)

/-- At upper odd density at most `p`, each positive slack `ε` gives the
slope `1/log₂(3^(p+ε)/2)` at all sufficiently large factor lengths. -/
theorem escaping_complexity_density_bound {n : ℕ} (hn : 0 < n) (he : Escapes n)
    {p : ℝ} (hθ : criticalDensity ≤ p) (hp : limsup (oddDensity n) atTop ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, Real.log 2 / ((p+ε)*Real.log 3 - Real.log 2) * b ≤
      factorComplexity (fun j => bit j n) b := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp' := (div_le_iff₀ h3).mp hθ
  apply complexity_of_log_height he _ (log_height_eventually hn he hp hε)
  nlinarith [mul_pos hε h3]

/-- A sharp lower limit in the extended reals, allowing superlinear factor counts. -/
theorem escaping_complexity_liminf {n : ℕ} (hn : 0 < n) (he : Escapes n)
    {p : ℝ} (hθ : criticalDensity < p) (hp : limsup (oddDensity n) atTop ≤ p) :
    (↑(Real.log 2 / (p*Real.log 3 - Real.log 2)) : EReal) ≤
      liminf (fun b : ℕ => (↑((factorComplexity (fun j => bit j n) b : ℝ) / b) : EReal)) atTop := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden : 0 < p*Real.log 3 - Real.log 2 := sub_pos.mpr ((div_lt_iff₀ h3).mp hθ)
  let δ (k : ℕ) : ℝ := 1 / (k+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun k => Real.log 2 / ((p+δ k)*Real.log 3 - Real.log 2))
      atTop (𝓝 (Real.log 2 / (p*Real.log 3 - Real.log 2))) := by
    have hv := ((tendsto_const_nhds (x := p)).add hδ).mul_const (Real.log 3)
    apply tendsto_const_nhds.div _ hden.ne'
    simpa using hv.sub_const (Real.log 2)
  apply le_of_tendsto' (EReal.tendsto_coe.mpr hc)
  intro k
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [escaping_complexity_density_bound hn he hθ.le hp (show 0 < δ k by dsimp [δ]; positivity),
    eventually_gt_atTop 0] with b h hb
  exact EReal.coe_le_coe ((le_div_iff₀ (by positivity)).mpr h)

/-- Even a subsequence of lengths below a strictly smaller linear slope rules out escape. -/
theorem no_escape_of_subthreshold_complexity {n : ℕ} (hn : 0 < n) {p C : ℝ}
    (hθ : criticalDensity < p) (hp : limsup (oddDensity n) atTop ≤ p)
    (hC : C < Real.log 2 / (p*Real.log 3 - Real.log 2))
    (small : ∃ᶠ b : ℕ in atTop, (factorComplexity (fun j => bit j n) b : ℝ) ≤ C*b) :
    ¬ Escapes n := by
  intro he
  have hfreq : ∃ᶠ b : ℕ in atTop, (↑((factorComplexity (fun j => bit j n) b : ℝ) / b) : EReal) ≤
      (C : EReal) := by
    apply (small.and_eventually (eventually_gt_atTop 0)).mono
    rintro b ⟨h, hb⟩
    exact EReal.coe_le_coe ((div_le_iff₀ (by positivity : (0 : ℝ) < b)).mpr h)
  have hle := (escaping_complexity_liminf hn he hθ hp).trans (liminf_le_of_frequently_le' hfreq)
  exact hC.not_ge (EReal.coe_le_coe_iff.mp hle)

/-- At the critical density the eventual complexity slope exceeds each finite constant. -/
theorem critical_escape_superlinear_complexity {n : ℕ} (hn : 0 < n) (he : Escapes n)
    (hc : Tendsto (oddDensity n) atTop (𝓝 criticalDensity)) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ b : ℕ in atTop, C*b ≤ factorComplexity (fun j => bit j n) b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let ε := Real.log 2 / (C * Real.log 3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : Real.log 2 / ((criticalDensity + ε)*Real.log 3 - Real.log 2) = C := by
    unfold criticalDensity
    dsimp [ε]
    field_simp
    ring
  simpa only [heq] using escaping_complexity_density_bound hn he le_rfl hc.limsup_eq.le hε

/-- Filter form of critical superlinearity. -/
theorem critical_escape_complexity_ratio_tendsto {n : ℕ} (hn : 0 < n) (he : Escapes n)
    (hc : Tendsto (oddDensity n) atTop (𝓝 criticalDensity)) :
    Tendsto (fun b : ℕ => (factorComplexity (fun j => bit j n) b : ℝ) / b) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [critical_escape_superlinear_complexity hn he hc (max C 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right ..)), eventually_gt_atTop 0] with b h hb
  exact (le_max_left ..).trans ((le_div_iff₀ (by positivity)).mpr h)

/-- A single Morse–Hedlund dictionary for the actual shortcut itinerary excludes escape. -/
theorem no_escape_morse_hedlund {n b : Nat}
    (h : HasFactorBound (fun i => bit i n) b b) : ¬ Escapes n := by
  obtain ⟨s, p, hp, _, hper⟩ := morse_hedlund h
  apply no_escape_additive_complexity n (s+p)
  intro m
  obtain ⟨D, hsize, hcover⟩ :=
    hasFactorBound_iff_fin_dictionary.mp (hper.hasFactorBound hp m)
  exact ⟨D, by omega, hcover⟩

/-! ## Disjoint short cubes -/

/-- Either `111` or `110110110` occurs in the block. -/
def ContainsShortCube (v : List Bool) : Prop :=
  [true, true, true].IsInfix v ∨
    [true, true, false, true, true, false, true, true, false].IsInfix v

instance (v : List Bool) : Decidable (ContainsShortCube v) := by
  unfold ContainsShortCube
  infer_instance

/-- Process bits from the left. On the first hit, seal the entire current block.
Each sealed block contains one selectable cube disjoint from all earlier blocks. -/
def shortCubeScan (w : ℕ → Bool) : ℕ → List (List Bool) × List Bool
  | 0 => ([], [])
  | m+1 =>
    let (done, tail) := shortCubeScan w m
    let v := tail ++ [w m]
    if ContainsShortCube v then (done ++ [v], []) else (done, v)

private theorem free_score {v : List Bool} (h : ¬ ContainsShortCube v) :
    8*v.count true ≤ 5*v.length + 8 :=
  Collatz.Wave2.DisproofAndMetaBarriers.two_cube_density_bound v
    (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))

private theorem cube_prefix_succ (w : ℕ → Bool) (m : ℕ) :
    factor w 0 (m+1) = factor w 0 m ++ [w m] := by
  simp [factor_eq_range_map, List.range_succ]

/-- The sealed blocks and the final unfinished piece partition the actual prefix
in order. Each sealed block contains a hit; the unfinished piece avoids both cubes. -/
theorem shortCubeScan_spec (w : ℕ → Bool) (m : ℕ) :
    (shortCubeScan w m).1.flatten ++ (shortCubeScan w m).2 = factor w 0 m ∧
    (∀ v ∈ (shortCubeScan w m).1, ContainsShortCube v ∧ 8*v.count true ≤ 5*v.length+11) ∧
    ¬ ContainsShortCube (shortCubeScan w m).2 := by
  induction m with
  | zero => simp [shortCubeScan, factor_eq_range_map, ContainsShortCube]
  | succ m ih =>
    rcases ih with ⟨hword, hall, hfree⟩
    have hs := free_score hfree
    rw [cube_prefix_succ, ← hword]
    simp only [shortCubeScan]
    split
    next h =>
      refine ⟨by simp [List.append_assoc], ?_, (by decide : ¬ ContainsShortCube [])⟩
      intro v hv
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hall _ hv
      · refine ⟨h, ?_⟩
        cases w m <;> simp <;> omega
    next h => exact ⟨by simp [List.append_assoc], hall, h⟩

private theorem prefix_count_eq (w : ℕ → Bool) (m : ℕ) :
    (factor w 0 m).count true = wordOdds w m := by
  induction m with
  | zero => simp [factor_eq_range_map, wordOdds]
  | succ m ih =>
    rw [cube_prefix_succ]
    cases h : w m <;> simp [wordOdds, h, ih]

private theorem sealed_score (d : List (List Bool))
    (h : ∀ v ∈ d, 8*v.count true ≤ 5*v.length+11) :
    8*d.flatten.count true ≤ 5*d.flatten.length + 11*d.length := by
  induction d with
  | nil => simp
  | cons a d ih =>
    have ha := h a (by simp)
    have hd := ih (fun v hv => h v (by simp [hv]))
    simp only [List.flatten_cons, List.count_append, List.length_append, List.length_cons]
    omega

/-- The first-hit scan earns an endpoint error of eight once, and at most
eleven units of excess per disjoint hit. This holds for every finite prefix. -/
theorem disjoint_cube_score (w : ℕ → Bool) (m : ℕ) :
    8 * wordOdds w m ≤ 5*m + 11*(shortCubeScan w m).1.length + 8 := by
  obtain ⟨hw, hall, ht⟩ := shortCubeScan_spec w m
  have ha := sealed_score _ (fun v hv => (hall v hv).2)
  have hb := free_score ht
  have hl := congrArg List.length hw
  have hc := congrArg (List.count true) hw
  simp only [List.length_append, factor_length] at hl
  simp only [List.count_append, prefix_count_eq] at hc
  omega

private theorem density_lower_cut {c : ℕ → ℕ} (ht : MeetsThreshold c)
    {a : ℝ} (ha : a < criticalDensity) :
    ∀ᶠ m : ℕ in atTop, a ≤ (c m : ℝ) / m := by
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ : 0 < criticalDensity := div_pos (Real.log_pos (by norm_num)) h₃
  have hgap : max a 0 < criticalDensity := max_lt ha hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (criticalDensity - max a 0)⁻¹
  have hk' : 0 < (k : ℝ) := (inv_pos.mpr (sub_pos.mpr hgap)).trans hk
  obtain ⟨z, hz, hz'⟩ := exists_div_btwn hgap hk
  have hzpos : 0 ≤ z := by
    have hr : (0 : ℝ) < z := (div_pos_iff_of_pos_right hk').mp ((le_max_right a 0).trans_lt hz)
    exact_mod_cast hr.le
  lift z to ℕ using hzpos
  push_cast at hz hz'
  have hcross := (div_lt_iff₀ hk').mp hz'
  have hpow : (3:ℕ)^z < 2^k := by
    have hp : (3:ℝ)^z < 2^k := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      unfold criticalDensity at hcross
      field_simp at hcross
      nlinarith
    exact_mod_cast hp
  obtain ⟨K, hK⟩ := ht z k hpow
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with m hm hm'
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hval : (z:ℝ)*m ≤ (k:ℝ)*c m := by exact_mod_cast hK m hm
  exact (le_max_left a 0).trans <| hz.le.trans <|
    (div_le_div_iff₀ hk' hmpos).mpr (by linarith)

/-- Density of the single left-to-right packing fixed by `shortCubeScan`. -/
noncomputable def disjointCubeDensity (w : ℕ → Bool) (m : ℕ) : ℝ :=
  ((shortCubeScan w m).1.length : ℝ) / m

private theorem cube_count_le (w : ℕ → Bool) (m : ℕ) : (shortCubeScan w m).1.length ≤ m := by
  induction m with
  | zero => simp [shortCubeScan]
  | succ m ih => simp only [shortCubeScan]; split <;> simp <;> omega

/-- Any lower density bound on a binary word forces hits at the indicated rate.
The same packing, built online, works at every time. -/
theorem cube_density_of_lower_cuts (w : ℕ → Bool) (p : ℝ)
    (hcuts : ∀ a < p, ∀ᶠ m : ℕ in atTop, a ≤ (wordOdds w m : ℝ) / m) :
    (8*p-5)/11 ≤ liminf (disjointCubeDensity w) atTop := by
  have hupper : ∀ᶠ m : ℕ in atTop, disjointCubeDensity w m ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact (div_le_iff₀ hmpos).mpr (by simpa using (show
      ((shortCubeScan w m).1.length : ℝ) ≤ m by exact_mod_cast cube_count_le w m))
  have hb : IsBoundedUnder (· ≤ ·) atTop (disjointCubeDensity w) := ⟨1, hupper⟩
  have hnneg : ∀ᶠ m : ℕ in atTop, 0 ≤ disjointCubeDensity w m :=
    Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hl : IsBoundedUnder (· ≥ ·) atTop (disjointCubeDensity w) := ⟨0, hnneg⟩
  apply (le_liminf_iff' hb.isCoboundedUnder_flip hl).mpr
  intro y hy
  let a := (p + (11*y+5)/8)/2
  have h₁ : a < p := by dsimp [a]; linarith
  have h₂ : 0 < 8*a - (11*y+5) := by dsimp [a]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / (8*a - (11*y+5)))
  filter_upwards [hcuts a h₁,
    eventually_ge_atTop N, eventually_ge_atTop 1] with m hd hm hp
  have hp' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmd : 8 < (m:ℝ) * (8*a-(11*y+5)) :=
    (div_lt_iff₀ h₂).mp (hN.trans_le (by exact_mod_cast hm))
  have hodd := (le_div_iff₀ hp').mp hd
  have hscore : (8:ℝ)*wordOdds w m ≤ 5*m + 11*(shortCubeScan w m).1.length+8 := by
    exact_mod_cast disjoint_cube_score w m
  apply (le_div_iff₀ hp').mpr
  nlinarith

/-- The sharp first-hit cost forces the following lower density on escape. -/
theorem forced_cube_lower_density_sharp {n : ℕ} (hn : 0 < n) (he : Escapes n) :
    (8*criticalDensity-5)/11 ≤ liminf (disjointCubeDensity (fun i => bit i n)) atTop := by
  apply cube_density_of_lower_cuts
  intro a ha
  simpa only [wordOdds_itinerary] using density_lower_cut ((escapes_iff_threshold hn).mp he) ha

private theorem cube_log_cut {a b : ℕ} (h : (3:ℕ)^a < 2^b) :
    (a:ℝ)*Real.log 3 < (b:ℝ)*Real.log 2 := by
  have hr : (3:ℝ)^a < 2^b := by exact_mod_cast h
  simpa only [Real.log_pow] using (Real.log_lt_log (by positivity) hr)

set_option exponentiation.threshold 1600 in
/-- A rational certificate for the quoted decimal and the original cost-17 bound. -/
theorem forced_cube_rate_numeric :
    (279/100000 : ℝ) < (8*criticalDensity-5)/17 ∧
    (8*criticalDensity-5)/17 ≤ (8*criticalDensity-5)/11 := by
  have h₃ := Real.log_pos (show 1 < (3:ℝ) by norm_num)
  have hp : (3:ℕ)^971 < 2^1539 := by decide
  have hl := cube_log_cut hp
  norm_num only [Nat.cast_ofNat] at hl
  have hb : (971:ℝ)/1539 < criticalDensity := by
    apply (lt_div_iff₀ h₃).mpr
    linarith
  constructor <;> linarith

/-- The Wave 2D lower density with its original denominator. -/
theorem forced_cube_lower_density {n : ℕ} (hn : 0 < n) (he : Escapes n) :
    (8*criticalDensity-5)/17 ≤ liminf (disjointCubeDensity (fun i => bit i n)) atTop :=
  forced_cube_rate_numeric.2.trans (forced_cube_lower_density_sharp hn he)

/-! ## Natural lifts of aligned tile words -/

/-- Two different extensions of a common prefix cannot both keep its least lift.
Thus a tile class with two or more choices always admits a positive extension digit. -/
theorem distinct_extensions_force_jump (u v : ℕ → Bool) {s t : ℕ} (hst : s ≤ t)
    (same : ∀ i < s, u i = v i) (diff : ∃ i < t, u i ≠ v i) :
    minimalLift u s < minimalLift u t ∨ minimalLift v s < minimalLift v t := by
  have bits (w : ℕ → Bool) (b : ℕ) : ∀ i < b, bit i (minimalLift w b) = w i :=
    (minimalLift_eq_mod_iff w b _).mp (Nat.mod_eq_of_lt (liftRep w b).isLt)
  have hstart : minimalLift u s = minimalLift v s := by
    have he := (minimalLift_eq_mod_iff v s (minimalLift u s)).mpr
      (fun i hi => (bits u s i hi).trans (same i hi))
    rwa [Nat.mod_eq_of_lt (show minimalLift u s < 2^s from (liftRep u s).isLt)] at he
  have mono (w : ℕ → Bool) : minimalLift w s ≤ minimalLift w t := by
    simpa only [minimalLift_compatible w s t hst] using Nat.mod_le (minimalLift w t) (2^s)
  by_contra! h
  have hend : minimalLift u t = minimalLift v t :=
    (h.1.antisymm (mono u)).trans (hstart.trans ((mono v).antisymm h.2))
  obtain ⟨i, hi, hne⟩ := diff
  exact hne ((bits u t i hi).symm.trans (hend ▸ bits v t i hi))

private theorem jumps_iff_no_natural_lift (w : ℕ → Bool) :
    (∀ K, ∃ m ≥ K, minimalLift w m < minimalLift w (m+1)) ↔
      ¬ ∃ n, ∀ i, bit i n = w i := by
  rw [natural_word_iff_bounded, bounded_lift_iff_eventually_constant]
  constructor
  · intro jumps ⟨K, hK⟩
    obtain ⟨m, hm, hj⟩ := jumps K
    rw [hK m hm, hK (m+1) (by omega)] at hj
    exact (lt_irrefl _ hj)
  · intro h K
    by_contra hnone
    apply h
    refine ⟨K, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rcases minimalLift_next w m with heq | heq
      · exact heq.trans ih
      · exact (hnone ⟨m, hm, by rw [heq]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos m)⟩).elim

/-- Uniform finite-height test for infinite lift jumps. The alphabet may vary
with the tile index (e.g. prescribed Thue–Morse labels). For a fixed alphabet
take `allowed` constant in its first argument. -/
theorem tiled_infinite_jumps_iff_finite_height {L : ℕ}
    (allowed : ℕ → (Fin L → Bool) → Prop) :
    (∀ w : ℕ → Bool, (∀ i, allowed i (factorAt w L (i*L))) →
      ∀ K, ∃ m ≥ K, minimalLift w m < minimalLift w (m+1)) ↔
    ∀ H : ℕ, ∃ J : ℕ, ∀ n ≤ H, ∃ i < J,
      ¬ allowed i (factorAt (fun j => bit j n) L (i*L)) := by
  classical
  constructor
  · intro h
    have fails (n : ℕ) : ∃ i, ¬ allowed i (factorAt (fun j => bit j n) L (i*L)) := by
      by_contra! hall
      exact (jumps_iff_no_natural_lift _).mp (h _ hall) ⟨n, fun _ => rfl⟩
    intro H
    induction H with
    | zero =>
      obtain ⟨i, hi⟩ := fails 0
      refine ⟨i+1, fun n hn => ?_⟩
      obtain rfl : n = 0 := by omega
      exact ⟨i, Nat.lt_succ_self i, hi⟩
    | succ H ih =>
      obtain ⟨J, hJ⟩ := ih
      obtain ⟨i, hi⟩ := fails (H+1)
      refine ⟨max J (i+1), fun n hn => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hn with hn | rfl
      · obtain ⟨j, hj, hj'⟩ := hJ n hn
        exact ⟨j, hj.trans_le (le_max_left ..), hj'⟩
      · exact ⟨i, (Nat.lt_succ_self i).trans_le (le_max_right ..), hi⟩
  · intro h w hw
    apply (jumps_iff_no_natural_lift w).mpr
    rintro ⟨n, hbits⟩
    obtain ⟨J, hJ⟩ := h n
    obtain ⟨i, _, hi⟩ := hJ n le_rfl
    rw [show (fun j => bit j n) = w from funext hbits] at hi
    exact hi (hw i)

/-- A natural lift of any infinite aligned stream of weight-18 27-bit tiles
would really escape. At tile boundaries the homogeneous multiplier more than
doubles per tile, independently of the order of its bits. -/
theorem escapes_of_weight18_tiles {n : ℕ} (hn : 0 < n)
    (ht : ∀ i : ℕ, (factor (fun j => bit j n) (i*27) 27).count true = 18) :
    Escapes n := by
  let w := fun j => bit j n
  have splitAt (a b : ℕ) : factor w 0 (a+b) = factor w 0 a ++ factor w a b := by
    unfold factor
    rw [List.ofFn_add]
    simp only [Fin.val_castLE, Fin.val_natAdd, Nat.zero_add]
  have hc (i : ℕ) : (factor w 0 (i*27)).count true = i*18 := by
    induction i with
    | zero => simp [factor_eq_range_map]
    | succ i ih =>
      rw [Nat.succ_mul, splitAt, List.count_append, ih, ht, Nat.succ_mul]
  apply (escapes_iff_unbounded_multiplier hn).mpr
  intro B
  refine ⟨B*27, ?_⟩
  have hb := hc B
  rw [prefix_count_eq] at hb
  change wordOdds (fun j => bit j n) (B*27) = B*18 at hb
  rw [wordOdds_itinerary] at hb
  rw [hb]
  calc
    B * 2^(B*27) < 2^B * 2^(B*27) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = (2*2^27)^B := by rw [Nat.mul_pow, Nat.mul_comm B 27, Nat.pow_mul]
    _ ≤ (3^18)^B := Nat.pow_le_pow_left (by decide) _
    _ = 3^(B*18) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-! ## Real windows and ternary synchronization -/

/-- For a 27-bit, 18-odd tile, a dyadically admissible source and a candidate
next state in the real shadow window are synchronized by five ternary digits.
The offset interval contains every tile in the Wave 2D alphabet. -/
theorem tile_synchronization_mod_243 {x y c : ℕ} {z : ℝ}
    (hbin : 134217728 ∣ 387420489*x + c)
    (hc₀ : 4147566280 ≤ c) (hc₁ : c ≤ 14836183480)
    (h₀ : 16 ≤ z - x ∧ z - x ≤ 59)
    (h₁ : 16 ≤ (387420489 / 134217728 : ℝ)*z - y ∧
      (387420489 / 134217728 : ℝ)*z - y ≤ 59)
    (htern : Nat.ModEq 243 (134217728*y) c) :
    134217728*y = 387420489*x + c := by
  obtain ⟨u, hu⟩ := hbin
  have hmult : Nat.ModEq 243 (387420489*x) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide : 243 ∣ 387420489) x)
  have han : Nat.ModEq 243 (134217728*u) c := by
    simpa [hu] using hmult.add (Nat.ModEq.refl c)
  have hmod : Nat.ModEq 243 u y :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 243 134217728 = 1) (han.trans htern.symm)
  have he : 387420489*(x : ℝ) + c = 134217728*u := by exact_mod_cast hu
  have hl : 4147566280 ≤ (c : ℝ) := by exact_mod_cast hc₀
  have hh : (c : ℝ) ≤ 14836183480 := by exact_mod_cast hc₁
  obtain ⟨h₀l, h₀u⟩ := h₀
  obtain ⟨h₁l, h₁u⟩ := h₁
  have hreal : |(y : ℝ) - u| < 243 := by
    rw [abs_lt]
    constructor <;> linarith
  have hint : |(y : ℤ) - u| < 243 := by exact_mod_cast hreal
  have hdiff := Int.eq_zero_of_abs_lt_dvd (Nat.modEq_iff_dvd.mp hmod) hint
  have hy : y = u := by omega
  simpa [hy] using hu.symm

/-- Nonempty nested real intervals have a common point when the first is bounded. -/
private theorem nested_tile_windows (lo hi : ℕ → ℝ) (hlo : Monotone lo)
    (hhi : Antitone hi) (ordered : ∀ j, lo j ≤ hi j) :
    ∃ α : ℝ, ∀ j, lo j ≤ α ∧ α ≤ hi j := by
  have cross (j k : ℕ) : lo k ≤ hi j := by
    rcases le_total j k with h | h
    · exact (ordered k).trans (hhi h)
    · exact (hlo h).trans (ordered j)
  have upper (j : ℕ) : hi j ∈ upperBounds (Set.range lo) :=
    fun _ ⟨k,hk⟩ => hk ▸ cross j k
  exact ⟨sSup (Set.range lo), fun j =>
    ⟨le_csSup ⟨hi 0, upper 0⟩ ⟨j,rfl⟩, csSup_le (Set.range_nonempty lo) (upper j)⟩⟩

/-- An integer path with 27-bit tile offsets satisfies the exact affine recursion
iff its sources pass the dyadic test, its next states pass the five-trit test,
and a single real geometric progression shadows every state in a fixed window. -/
theorem tile_path_iff_real_window (x c : ℕ → ℕ)
    (hc : ∀ j, 4147566280 ≤ c j ∧ c j ≤ 14836183480) :
    (∀ j, 134217728*x (j+1) = 387420489*x j + c j) ↔
    (∀ j, 134217728 ∣ 387420489*x j + c j) ∧
    (∀ j, Nat.ModEq 243 (134217728*x (j+1)) (c j)) ∧
    ∃ α : ℝ, ∀ j, 16 ≤ α*(387420489 / 134217728 : ℝ)^j - x j ∧
      α*(387420489 / 134217728 : ℝ)^j - x j ≤ 59 := by
  let r : ℝ := 387420489 / 134217728
  have hr : 0 < r := by norm_num [r]
  constructor
  · intro h
    refine ⟨fun j => ⟨x (j+1), (h j).symm⟩, ?_, ?_⟩
    · intro j
      have hm : Nat.ModEq 243 (387420489*x j) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide : 243 ∣ 387420489) _)
      simpa [h j] using hm.add (Nat.ModEq.refl (c j))
    have step (j : ℕ) : (134217728:ℝ)*x (j+1) = 387420489*x j+c j := by exact_mod_cast h j
    let lo (j : ℕ) := ((x j : ℝ)+16)/r^j
    let hi (j : ℕ) := ((x j : ℝ)+59)/r^j
    have comp (a b : ℝ) (j : ℕ) : a/r^j ≤ b/r^(j+1) ↔ a*r ≤ b := by
      rw [pow_succ, ← div_div, div_right_comm b, div_le_div_iff_of_pos_right (pow_pos hr j),
        le_div_iff₀ hr]
    have hlo : Monotone lo := by
      apply monotone_nat_of_le_succ
      intro j
      apply (comp _ _ j).mpr
      have hbound : 4147566280 ≤ (c j : ℝ) := by exact_mod_cast (hc j).1
      dsimp [r]
      linarith [step j]
    have hhi : Antitone hi := by
      apply antitone_nat_of_succ_le
      intro j
      dsimp [hi]
      rw [pow_succ, ← div_div, div_right_comm ((x (j+1) : ℝ)+59),
        div_le_div_iff_of_pos_right (pow_pos hr j), div_le_iff₀ hr]
      have hbound : (c j : ℝ) ≤ 14836183480 := by exact_mod_cast (hc j).2
      dsimp [r]
      linarith [step j]
    obtain ⟨α, hs⟩ := nested_tile_windows lo hi hlo hhi (fun j =>
      div_le_div_of_nonneg_right (by linarith) (pow_nonneg hr.le j))
    refine ⟨α, fun j => ?_⟩
    obtain ⟨ha, hb⟩ := hs j
    have hlow := (div_le_iff₀ (pow_pos hr j)).mp ha
    have hupp := (le_div_iff₀ (pow_pos hr j)).mp hb
    change 16 ≤ α*r^j - x j ∧ α*r^j-x j ≤ 59
    constructor <;> linarith
  · rintro ⟨hbin, htern, α, hw⟩ j
    apply tile_synchronization_mod_243 (hbin j) (hc j).1 (hc j).2 (hw j) _ (htern j)
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hw (j+1)

end Collatz.Wave3.AperiodicEscape

open Collatz.Wave3.AperiodicEscape
#print axioms escaping_complexity_density_bound
#print axioms escaping_complexity_liminf
#print axioms no_escape_of_subthreshold_complexity
#print axioms critical_escape_superlinear_complexity
#print axioms critical_escape_complexity_ratio_tendsto
#print axioms no_escape_morse_hedlund
#print axioms shortCubeScan_spec
#print axioms disjoint_cube_score
#print axioms cube_density_of_lower_cuts
#print axioms forced_cube_lower_density_sharp
#print axioms forced_cube_rate_numeric
#print axioms forced_cube_lower_density
#print axioms distinct_extensions_force_jump
#print axioms tiled_infinite_jumps_iff_finite_height
#print axioms escapes_of_weight18_tiles
#print axioms tile_synchronization_mod_243
#print axioms tile_path_iff_real_window
