import Collatz.Wave6.HighCircuitExclusions
import Collatz.Theory.PadeSmoothSeparation
import Collatz.Wave6.Wave6RedTeam

namespace Collatz.Wave7.FiftyPlusCircuits

open Collatz.Theory Collatz.Wave6.HighCircuitExclusions

section Growth

open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth Collatz.Theory.PadeSmoothSeparation

private theorem padeWindow {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight x ≤ 10749 + 47 * a.fall ∨
    bitHeight x ≤ 50 * max (cofactorBits a x) (cofactorBits b y) := by
  apply Or.imp id (by simp) (circuitWindow_of_movingShift (A := 10749) (B := 47)
    (F := 0) (C := 50) (by norm_num) ?_ f g)
  intro t D k m d e _ hD _ _ hd he ht hV
  simpa using moving_shift_cofactor_lower_bound hD hd he ht hV

/-- Two adjacent instances of the unconditional Padé row pay for this triple. -/
theorem pade_triple_height {x y z w : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w) :
    bitHeight w ≤ (1581054 / 1000000 : ℝ)^3 * bitHeight x + 319 :=
  three_circuit_t7_parameters f g h (padeWindow f g) (padeWindow g h)

/-- Exact comparison with the unconditional T7 pair base. -/
theorem pade_base_lt_pair : (1581054/1000000:ℝ) < Real.sqrt (5/2) :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- The rational base applies at every length of a positive open path. -/
theorem pade_path_growth {x y : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs y) (hx : 0 < x) :
    let q : ℝ := 1581054 / 1000000
    let bound := delta^2 * (1 + 319/(q^3-1)) * bitHeight x * q^cs.length
    bitHeight y ≤ bound ∧ (circuitOdds cs : ℝ) ≤ cs.length * bound := by
  let q : ℝ := 1581054 / 1000000
  have block {u v : ℕ} {as : List Circuit} (path : CircuitPath u as v) (len : as.length = 3) :
      bitHeight v ≤ q^3 * bitHeight u + 319 := by
    cases path with
    | nil => simp at len
    | cons f r =>
      cases r with
      | nil => simp at len
      | cons g l =>
        cases l with
        | nil => simp at len
        | cons h t =>
          cases t with
          | nil => exact pade_triple_height f g h
          | cons _ _ => simp at len
  have cap := affine_block_chain (r:=3) (by decide) (by norm_num [q] : 1 < q^3)
    (by norm_num : (0:ℝ) ≤ 319) (@block) p hx
  simpa only [show (3:ℕ)-1=2 by decide,
    Real.pow_rpow_inv_natCast (by norm_num [q] : 0 ≤ q) (by decide : (3:ℕ) ≠ 0)] using cap

local elab "growthPrivate% " mod:ident n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes n.getId.eraseMacroScopes)

private def next₁ (u : ℕ) := 1584963*u/1000000 + 1
private def next₂ (u : ℕ) := 5*u/2 + 11
private def next₃ (u : ℕ) := 3952211*u/1000000 + 320

private theorem upperRound (a d u : ℕ) (hd : 0 < d) :
    (a:ℝ)/d * u ≤ ((a*u/d+1 : ℕ):ℝ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd)]
  have h := (Nat.lt_mul_div_succ (a*u) hd).le
  rw [Nat.mul_comm d] at h
  exact_mod_cast h

private theorem oneHeight {x y u : ℕ} {a : Circuit} (f : a.Fits x y)
    (h : bitHeight x ≤ u) : bitHeight y ≤ next₁ u := by
  have ed := (growthPrivate% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.block_edge) f
  have d := (growthPrivate% Collatz.Wave6.HighCircuitExclusions
    Collatz.Wave6.HighCircuitExclusions.delta_microunits)
  exact ed.2.trans ((mul_le_mul d.2.le h
    ((growthPrivate% Collatz.Wave6.HighCircuitExclusions
      Collatz.Wave6.HighCircuitExclusions.block_height_nonneg) x) (by norm_num)).trans
    (upperRound 1584963 1000000 u (by decide)))

private theorem pairHeight {x y z u : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z)
    (h : bitHeight x ≤ u) : bitHeight z ≤ next₂ u := by
  have h₁ := twoCircuit_sub_delta_sq_unconditional f g
  have h₂ := upperRound 5 2 u (by decide)
  simp only [next₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h₂ ⊢
  linarith

private theorem tripleHeight {x y z w u : ℕ} {a b c : Circuit}
    (f : a.Fits x y) (g : b.Fits y z) (h : c.Fits z w)
    (start : bitHeight x ≤ u) : bitHeight w ≤ next₃ u := by
  have rounded := upperRound 3952211 1000000 u (by decide)
  have coeff : (1581054/1000000:ℝ)^3 ≤ 3952211/1000000 := by norm_num
  have estimate := mul_le_mul coeff start
    ((growthPrivate% Collatz.Wave6.HighCircuitExclusions
      Collatz.Wave6.HighCircuitExclusions.block_height_nonneg) x) (by norm_num)
  simp only [next₃, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at rounded ⊢
  linarith only [pade_triple_height f g h, rounded, estimate]

private def riseSum : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, a, b, c => a + riseSum n b c (min (next₁ c) (min (next₂ b) (next₃ a)))

/-- Integer majorant of the sum of rise lengths starting below a bit-height cap. -/
def padeRiseBudget (m bits : ℕ) : ℕ :=
  riseSum m bits (next₁ bits) (min (next₁ (next₁ bits)) (next₂ bits))

private theorem riseSum_bounds {m a b c x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (ha : bitHeight x ≤ a)
    (hb : ∀ {i : Circuit} {y : ℕ} (_ : i.Fits x y), bitHeight y ≤ b)
    (hc : ∀ {i j : Circuit} {y v : ℕ} (_ : i.Fits x y) (_ : j.Fits y v), bitHeight v ≤ c) :
    circuitOdds cs ≤ riseSum m a b c := by
  induction m generalizing a b c x cs with
  | zero => obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
            simp [circuitOdds, riseSum]
  | succ m ih =>
    cases p with
    | nil => simp [circuitOdds]
    | @cons x y z i cs f tail =>
      have h₀ := (growthPrivate% Collatz.Wave6.HighCircuitExclusions
        Collatz.Wave6.HighCircuitExclusions.block_edge) f
      have hr : i.rise ≤ a := by exact_mod_cast h₀.1.trans ha
      apply Nat.add_le_add hr
      apply ih tail (by simpa using sz) (hb f) (fun g => hc f g)
      intro j k v w g h
      rw [Nat.cast_min, Nat.cast_min]
      exact le_min (oneHeight h (hc f g))
        (le_min (pairHeight g h (hb f)) (tripleHeight f g h ha))

theorem open_pade_rise_budget {m bits x z : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs z) (sz : cs.length ≤ m) (base : bitHeight x ≤ bits) :
    circuitOdds cs ≤ padeRiseBudget m bits := by
  apply riseSum_bounds p sz base (fun f => oneHeight f base)
  intro i j y v f g
  rw [Nat.cast_min]
  exact le_min (oneHeight g (oneHeight f base)) (pairHeight f g base)

/-- Rotation converts any violation of the open budget into a common valley floor. -/
theorem pade_rotated_floor {m bits x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (size : cs.length ≤ m) (big : padeRiseBudget m bits < circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^bits ≤ v := by
  intro v hv
  by_contra! small
  obtain ⟨a,b,rfl,pre,post⟩ := (growthPrivate% Collatz.Wave5.UnconditionalCircuits
    Collatz.Wave5A.rotateAt) p hv
  have turn := (growthPrivate% Collatz.Wave5.UnconditionalCircuits Collatz.Wave5A.joinPath) post pre
  have cap : bitHeight v ≤ bits := by
    change Real.logb 2 ((v:ℝ)+1) ≤ bits
    have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (v:ℝ)+1)
      (by exact_mod_cast (show v+1 ≤ 2^bits by omega) : (v:ℝ)+1 ≤ (2:ℝ)^bits)
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] using bound
  have cost := open_pade_rise_budget turn (by simpa [List.length_append, add_comm] using size) cap
  rw [show circuitOdds (b++a) = circuitOdds (a++b) by simp [circuitOdds, add_comm]] at cost
  omega

private theorem t6Budget {m bits x U : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (base : 1 ≤ padeRiseBudget m bits) (cross : m*U^48 ≤ 2^bits) :
    circuitOdds cs ≤ padeRiseBudget m bits := by
  by_contra! big
  have test := t6_valley_test p ne (by omega) (by positivity) (pade_rotated_floor p size big)
  have high := Nat.mul_le_mul size (Nat.pow_le_pow_left old.le 48)
  omega

private theorem finiteBudget {m bits x U P Q : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ m) (old : circuitOdds cs < U)
    (coprime : IsCoprime (Q:ℤ) (P:ℤ)) (qbig : U ≤ Q) (cross : 2*m*Q ≤ 2^bits)
    (res : |(P:ℝ)*Real.log 2-Q*Real.log 3| ≤ 1/(10*(U:ℝ))) :
    circuitOdds cs ≤ padeRiseBudget m bits := by
  by_contra! big
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have hu : (0:ℝ) < U := by exact_mod_cast hk.trans old
  have hq : (0:ℝ) < Q := by exact_mod_cast hk.trans (old.trans_le qbig)
  have gap := EffectiveIrrationality.finite_gap_of_coprime_approximant (S:=(circuitSteps cs:ℤ))
    (K:=(circuitOdds cs:ℤ)) (u:=Real.log 2) (v:=Real.log 3) (G:=1/(2*(Q:ℝ))) coprime
    (by exact_mod_cast hk) (by exact_mod_cast old.trans_le qbig) (Real.log_pos (by norm_num)) (by
      push_cast
      have cal := mul_le_mul (by exact_mod_cast old.le : (circuitOdds cs:ℝ) ≤ U) res
        (abs_nonneg _) hu.le
      have qid : (Q:ℝ)*(1/(2*Q))=1/2 := by field_simp
      have uid : (U:ℝ)*(1/(10*U))=1/10 := by field_simp
      rw [qid]; rw [uid] at cal
      linarith only [cal,Real.log_two_gt_d9])
  push_cast at gap
  obtain ⟨pos,_,hi⟩ := circuit_log_gap p ne (by positivity) (pade_rotated_floor p size big)
  change _ ≤ |logGap _ _| at gap
  rw [abs_of_pos pos] at gap
  have combined := (div_lt_div_iff₀ (by positivity : 0 < 2*(Q:ℝ))
    (by positivity : (0:ℝ) < ((2^bits:ℕ):ℝ))).mp (gap.trans_lt hi)
  have fail : 2^bits < 2*cs.length*Q := by
    rw [one_mul] at combined
    convert (show 2^bits < cs.length*(2*Q) by exact_mod_cast combined) using 1; ring
  exact (not_lt_of_ge cross) (fail.trans_le (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 size)))

/- T5's two rational enclosures imply simultaneous 212-place intervals
for log 2 and log 3 by inverting their unimodular linear system. -/
set_option maxRecDepth 8192 in
private theorem growthLogs :
    ((69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449791:ℕ):ℝ)/10^212 ≤ Real.log 2 ∧
    Real.log 2 ≤ ((69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449798:ℕ):ℝ)/10^212 ∧
    ((109861228866810969139524523692252570464749055782274945173469433363749429321860896687361575481373208878797002906595786574236800422593051982105280187076727741060316276918338136717937369884436095990374257031679591145:ℕ):ℝ)/10^212 ≤ Real.log 3 ∧
    Real.log 3 ≤ ((109861228866810969139524523692252570464749055782274945173469433363749429321860896687361575481373208878797002906595786574236800422593051982105280187076727741060316276918338136717937369884436095990374257031679591156:ℕ):ℝ)/10^212 := by
  obtain ⟨a,b⟩ := (growthPrivate% Collatz.Theory.EffectiveIrrationality
    Collatz.Theory.EffectiveIrrationality.log_nine_eighths_enclosure)
  obtain ⟨c,d⟩ := (growthPrivate% Collatz.Theory.EffectiveIrrationality
    Collatz.Theory.EffectiveIrrationality.log_256_243_enclosure)
  change ((11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414282588164842878782628181704689939411509028749832917:ℕ):ℝ)/((10^212:ℕ):ℝ) ≤ _ at a
  change _ ≤ (((11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414282588164842878782628181704689939411509028749832917:ℕ):ℝ)+1)/((10^212:ℕ):ℝ) at b
  change ((5211600113901401836163078705278402136654828576829477429196840775967750966451289047882784190268905639616170283477615715764414075641244535099735665924422064243000672071006464562558781476932858825027394933893642603:ℕ):ℝ)/((10^212:ℕ):ℝ) ≤ _ at c
  change _ ≤ (((5211600113901401836163078705278402136654828576829477429196840775967750966451289047882784190268905639616170283477615715764414075641244535099735665924422064243000672071006464562558781476932858825027394933893642603:ℕ):ℝ)+1)/((10^212:ℕ):ℝ) at d
  push_cast at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d]

private theorem checkedGrowthRow {m W b g T F P Q x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ m)
    (weight : circuitChainWeight 65 41 m ≤ W*41^m)
    (checks : 0 < W ∧ 68 ≤ b ∧ m*(W*(b+1))^48 < 2^b ∧
      1 ≤ padeRiseBudget m b ∧ padeRiseBudget m b < T ∧ T ≤ Q ∧
      2*m*Q ≤ 2^g ∧ padeRiseBudget m g < F)
    (coprime : IsCoprime (Q:ℤ) (P:ℤ)) (res : |(P:ℝ)*Real.log 2-Q*Real.log 3| ≤ 1/(10*(T:ℝ))) :
    circuitOdds cs < T ∧ circuitOdds cs < F := by
  obtain ⟨hw,hb,cross,base,ct,qbig,cg,cf⟩ := checks
  have first := rotation_odd_ceiling p ne size hw hb weight cross
  have monotone : m*(W*b)^48 ≤ m*(W*(b+1))^48 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left W (by omega)) 48)
  have second := (t6Budget p ne size first base (monotone.trans cross.le)).trans_lt ct
  exact ⟨second,(finiteBudget p ne size second coprime qbig cg res).trans_lt cf⟩

set_option maxRecDepth 8192 in
/-- Unconditional T6 ceilings, followed by determinant refinements using denominators
chosen for each circuit count. Each cap holds also at every smaller positive count. -/
theorem pade_rotation_ceilings {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) :
    (cs.length ≤ 100 → circuitOdds cs < 515341891462992003675682 ∧
      circuitOdds cs < 12488074524767923847225) ∧
    (cs.length ≤ 150 → circuitOdds cs < 6504967079209333648227185981098583 ∧
      circuitOdds cs < 150763267701199122709072540743442) ∧
    (cs.length ≤ 200 → circuitOdds cs < 74730730091361266693159201189002333755681318 ∧
      circuitOdds cs < 1699439880423767065475228600673078013038690) ∧
    (cs.length ≤ 300 → circuitOdds cs < 8540669772989818326422290586266061917905136232713963117050423859 ∧
      circuitOdds cs < 189102489058348730125292992791138981779644600748940661411482775) ∧
    (cs.length ≤ 400 → circuitOdds cs < 879649124977361266788308414710048986965786950114632724522114807203466639082558650929 ∧
      circuitOdds cs < 19317766612693233801413560855806558874220486298657896882065922093960363552660212272) ∧
    (cs.length ≤ 500 → circuitOdds cs < 85439087907182426726014981356467776932623602251343011838037404939767847081930011533319642314125622684911 ∧
      circuitOdds cs < 1861042787476061560948323604135368555889668774134074291211095868906357809617826630051675272634196496643) := by
  obtain ⟨l,h,u,v⟩ := growthLogs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro size
    apply checkedGrowthRow (W:=176004028080358375521) (b:=3806) (g:=90)
      (P:=5504938256213345873657899)
      (Q:=3473229337418774934657366)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]
  · intro size
    apply checkedGrowthRow (W:=1786477716683315076710459730566) (b:=5427) (g:=123)
      (P:=46396708255810652908771924524365171)
      (Q:=29273063706365420044220228429739542)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]
  · intro size
    apply checkedGrowthRow (W:=18133122673470192911619059446531252755444) (b:=7041) (g:=157)
      (P:=400150092122719341414742538102872703744992097)
      (Q:=252466599014583305866715048411999465710443694)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]
  · intro size
    apply checkedGrowthRow (W:=1868196662754749837014860456355887994780462367310634632769258) (b:=10259) (g:=223)
      (P:=22868899919438622240311304257281406527871787259020333314677514097)
      (Q:=14428669390621732765987894999589024530108861468627482673404267980)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]
  · intro size
    apply checkedGrowthRow (W:=192474227058215880832359796303491623258689600250491295249867846818833308933262422) (b:=13469) (g:=291)
      (P:=7482928498630004612433486966007284986894033060088133914680991370532946067423556876317)
      (Q:=4721202233633464790337635387812966785284419327702406267663130631988449401617026482438)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]
  · intro size
    apply checkedGrowthRow (W:=19829993715453366870061397078679430967536439610940592753428929108107905781877761031150372920837315803) (b:=16675) (g:=358)
      (P:=656384596422825092719128623137002920078526520077783020991407812081532836635661436660672990585406840824407)
      (Q:=414132571669153578534876981136621391600727624306911069803422178133177266290177347342579646179271560689961)
      p ne size (by decide +kernel) (by decide +kernel)
      (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
    rw [abs_le]; constructor <;> linarith only [l,h,u,v]

end Growth

section OddStepThresholds

open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability

private theorem weightedFarey {F l d L D x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hF : 0 < F)
    (floor : ∀ v ∈ circuitValleys x cs, F ≤ v)
    (det : L*d = l*D+1) (den : 0 < d) (left : (l:ℝ)/d < delta)
    (pos : 0 ≤ 9*(F:ℝ)*Real.log 2-1)
    (cross : D*(9*(F:ℝ)*Real.log 3+1) < L*(9*(F:ℝ)*Real.log 2-1)) :
    d+D ≤ circuitOdds cs := by
  have kp : (0:ℝ) < circuitOdds cs := by
    exact_mod_cast (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  apply farey_denominator_minimal (A:=circuitSteps cs) det
  · exact_mod_cast (div_lt_div_iff₀ (by exact_mod_cast den) kp).mp
      (left.trans (eliahou_log_ratio p ne hF floor).1)
  by_contra! h
  have c : (L:ℝ)*circuitOdds cs ≤ (circuitSteps cs:ℝ)*D := by exact_mod_cast h
  have w := weighted_odd_gap p hF floor
  have len : (circuitOdds cs:ℝ) + cs.length ≤ circuitSteps cs := by exact_mod_cast p.count_bounds.2
  unfold logGap at w
  have h₁ := mul_le_mul_of_nonneg_right c pos
  have h₂ := mul_lt_mul_of_pos_right cross kp
  have budget : (circuitSteps cs:ℝ)*(9*F*Real.log 2-1) ≤
      circuitOdds cs*(9*F*Real.log 3+1) := by linarith only [w,len]
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg D)]

/-- Exact integral floors sufficient for the next two all-length Farey cutoffs. -/
theorem odd_step_thresholds {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) :
    ((∀ v ∈ circuitValleys x cs, 1247401429 ≤ v) → 79335 ≤ circuitOdds cs) ∧
    ((∀ v ∈ circuitValleys x cs, 6217784782 ≤ v) → 190537 ≤ circuitOdds cs) := by
  obtain ⟨a,b,c,d⟩ := growthLogs
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro f
    apply weightedFarey (l:=50508) (d:=31867) (L:=75235) (D:=47468) p ne
      (by decide) f (by decide) (by decide)
    · rw [delta,div_lt_div_iff₀ (by norm_num) lp]; norm_num; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b]
    · norm_num; linarith only [a,b,c,d]
  · intro f
    apply weightedFarey (l:=176251) (d:=111202) (L:=125743) (D:=79335) p ne
      (by decide) f (by decide) (by decide)
    · rw [delta,div_lt_div_iff₀ (by norm_num) lp]; norm_num; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b]
    · norm_num; linarith only [a,b,c,d]

end OddStepThresholds

section SynchronizedCuts

/-- A denominator-cleared affine arc represents the equation `d*y = a*x+b`. -/
structure CutArc (R : Type*) where
  a : R
  b : R
  d : R
deriving DecidableEq

namespace CutArc

def thenArc {R : Type*} [CommRing R] (f g : CutArc R) : CutArc R :=
  ⟨g.a*f.a, g.a*f.b + g.b*f.d, g.d*f.d⟩

/-- The compressed odd-gap quarter with a possible swap of the leading pair.
The two ratios are r = R₁/R₂ and h = H₁/H₂. -/
def quarter {R : Type*} [CommRing R] (R₁ R₂ H₁ H₂ : R) (q : ℕ) (edit : Bool) : CutArc R :=
  let t := R₁^q * H₂^q
  let d := 9 * R₂^q * H₂^q
  ⟨9*t, d + (if edit then 47 else 45)*t - 54*H₁^q*R₂^q, d⟩

def Fits (f : CutArc ℤ) (x y : ℚ) : Prop := (f.d : ℚ)*y = f.a*x+f.b

theorem fits_then {f g : CutArc ℤ} {x y z : ℚ} (h₁ : f.Fits x y) (h₂ : g.Fits y z) :
    (f.thenArc g).Fits x z := by
  simp only [Fits, thenArc, Int.cast_add, Int.cast_mul] at *
  linear_combination (g.a : ℚ)*h₁ + (f.d : ℚ)*h₂

end CutArc

/-- Two displacements sharing the same first cut differ by 3(w-v).
The forward and return arcs determine that difference even if v and w are fractional. -/
theorem three_boundary_obstruction {p : ℕ} {f g : CutArc ℤ} {u v w : ℚ}
    (forward : f.Fits v w) (back : g.Fits w v)
    (singular : ((f.d*g.d-f.a*g.a : ℤ) : ZMod p) = 0)
    (residue : ((3*((g.d-g.a)*f.b+(f.a-f.d)*g.b) : ℤ) : ZMod p) ≠ 0)
    (sign : ℤ) :
    ¬ ∃ U V W : ℤ, 3*v+sign-4*u = ((3*V+sign-4*U : ℤ) : ℚ) ∧
      3*w+sign-4*u = ((3*W+sign-4*U : ℤ) : ℚ) := by
  rintro ⟨U,V,W,hv,hw⟩
  push_cast at hv hw
  have diff : (W:ℚ)-V = w-v := by linarith
  let D := f.d*g.d-f.a*g.a
  let N := (g.d-g.a)*f.b+(f.a-f.d)*g.b
  have rel : (D:ℚ)*(w-v) = (N:ℚ) := by
    simp only [D,N,Int.cast_mul,Int.cast_sub,Int.cast_add]
    unfold CutArc.Fits at forward back
    linear_combination ((g.d:ℚ)-g.a)*forward + ((f.a:ℚ)-f.d)*back
  have hi : D*(W-V) = N := by exact_mod_cast (diff.symm ▸ rel : (D:ℚ)*((W:ℚ)-V) = (N:ℚ))
  apply residue
  change ((3*N:ℤ) : ZMod p) = 0
  rw [←hi,Int.cast_mul,Int.cast_mul,singular,zero_mul,mul_zero]

private abbrev ghostK : ℕ :=
  1679197375015203809383671105181226286109973630925593948958278644511892431814244194985650574284220958418312203051410413536632246933688350594164433413325467862620676996710096533651919179030003012424000705526489181797381315275031390794774950531
private abbrev ghostS : ℕ :=
  2661464870708498534603373253776923764375997231532634924027555773668230426888852462524308470137441225833585933823065632042640066829027479374839218451534654257617007589700595238255733308701373180828505245994823078921565919524037065905413337009
private abbrev ghostL := 2*ghostS-3*ghostK

/-- The integer coefficients are kept in factored form, including both dyadic denominators. -/
def ghostQuarter (q : ℕ) (edit : Bool) : CutArc ℤ :=
  CutArc.quarter (3^ghostK) (2^ghostS) (3^ghostL) (4^ghostL) q edit

private theorem pow_mod_period {R : Type*} [CommMonoid R] {a : R} {period : ℕ}
    (hp : a^period = 1) (n : ℕ) : a^n = a^(n%period) := by
  calc
    a^n = a^(n%period+period*(n/period)) := congrArg (a^·) (Nat.mod_add_div ..).symm
    _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]

private def reduceArc (p : ℕ) (f : CutArc ℤ) : CutArc (ZMod p) :=
  ⟨f.a,f.b,f.d⟩

private theorem reduce_then (p : ℕ) (f g : CutArc ℤ) :
    reduceArc p (f.thenArc g) = (reduceArc p f).thenArc (reduceArc p g) := by
  simp [reduceArc,CutArc.thenArc]

private theorem reduce_quarter (p q : ℕ) (edit : Bool) :
    reduceArc p (ghostQuarter q edit) =
      CutArc.quarter ((3:ZMod p)^ghostK) (2^ghostS) (3^ghostL) (4^ghostL) q edit := by
  cases edit <;> simp [reduceArc,ghostQuarter,CutArc.quarter]

private def arcResidues (p : ℕ) (f g : CutArc ℤ) : Prop :=
  let F := reduceArc p f
  let G := reduceArc p g
  F.d*G.d-F.a*G.a = 0 ∧ 3*((G.d-G.a)*F.b+(F.a-F.d)*G.b) ≠ 0

private theorem reject_cuts {p : ℕ} {f g : CutArc ℤ} {u v w : ℚ} (hf : f.Fits v w)
    (hg : g.Fits w v) (cert : arcResidues p f g) :
    ¬ ∃ U V W : ℤ, 3*v+1-4*u = ((3*V+1-4*U : ℤ) : ℚ) ∧
      3*w+1-4*u = ((3*W+1-4*U : ℤ) : ℚ) := by
  apply three_boundary_obstruction hf hg (p:=p) (sign:=1)
  · simpa [reduceArc] using cert.1
  · simpa [reduceArc] using cert.2

/-- In the repeated-half word v is the opposite boundary and w is the next
quarter. Even an exact zero at the opposite cut cannot extend to both displacements. -/
theorem repeated_half_third_cut {x u v w y : ℚ}
    (one : (ghostQuarter 1 true).Fits x y) (two : (ghostQuarter 2 false).Fits y v)
    (three : (ghostQuarter 1 true).Fits v w) (four : (ghostQuarter 2 false).Fits w x) :
    ¬ ∃ U V W : ℤ, 3*v+1-4*u = ((3*V+1-4*U : ℤ) : ℚ) ∧
      3*w+1-4*u = ((3*W+1-4*U : ℤ) : ℚ) := by
  apply reject_cuts (p:=19) three (CutArc.fits_then (CutArc.fits_then four one) two)
  unfold arcResidues
  simp only [reduce_then,reduce_quarter]
  rw [pow_mod_period (a:=(3:ZMod 19)) (period:=18) (by decide) ghostK,
      pow_mod_period (a:=(2:ZMod 19)) (period:=18) (by decide) ghostS,
      pow_mod_period (a:=(3:ZMod 19)) (period:=18) (by decide) ghostL,
      pow_mod_period (a:=(4:ZMod 19)) (period:=18) (by decide) ghostL]
  decide +kernel

/-- v and w are the ends of the first two quarters in the primitive (14,1,1,39) word. -/
theorem unequal_quarters_third_cut {x u v w y : ℚ}
    (one : (ghostQuarter 14 true).Fits x v) (two : (ghostQuarter 1 true).Fits v w)
    (three : (ghostQuarter 1 false).Fits w y) (four : (ghostQuarter 39 false).Fits y x) :
    ¬ ∃ U V W : ℤ, 3*v+1-4*u = ((3*V+1-4*U : ℤ) : ℚ) ∧
      3*w+1-4*u = ((3*W+1-4*U : ℤ) : ℚ) := by
  apply reject_cuts (p:=23) two (CutArc.fits_then (CutArc.fits_then three four) one)
  unfold arcResidues
  simp only [reduce_then,reduce_quarter]
  rw [pow_mod_period (a:=(3:ZMod 23)) (period:=22) (by decide) ghostK,
      pow_mod_period (a:=(2:ZMod 23)) (period:=22) (by decide) ghostS,
      pow_mod_period (a:=(3:ZMod 23)) (period:=22) (by decide) ghostL,
      pow_mod_period (a:=(4:ZMod 23)) (period:=22) (by decide) ghostL]
  decide +kernel

/-- For genuine integer endpoints, with the signed update 3n−1, singularity
always forces the obstruction residue to vanish. This includes every rotation. -/
theorem signed_integer_cut_control {p : ℕ} {f g : CutArc ℤ} (U V W : ℤ)
    (forward : f.Fits V W) (back : g.Fits W V)
    (singular : ((f.d*g.d-f.a*g.a : ℤ) : ZMod p) = 0) :
    ((3*((g.d-g.a)*f.b+(f.a-f.d)*g.b) : ℤ) : ZMod p) = 0 := by
  by_contra residue
  exact three_boundary_obstruction (u:=(U:ℚ)) forward back singular residue (-1)
    ⟨U,V,W,by push_cast; ring,by push_cast; ring⟩

private theorem ghost_pos (q : ℕ) (e : Bool) :
    0 < (ghostQuarter q e).a ∧ 0 < (ghostQuarter q e).d := by
  dsimp only [ghostQuarter, CutArc.quarter]
  constructor <;> positivity

/-- On the very same word the old opposite cut agrees exactly, and the joint
integer representation at the additional cut is impossible. -/
theorem zero_opposite_and_third_cut {x u v w y : ℚ}
    (cut : 4*u = 3*x+1)
    (one : (ghostQuarter 1 true).Fits x y) (two : (ghostQuarter 2 false).Fits y v)
    (three : (ghostQuarter 1 true).Fits v w) (four : (ghostQuarter 2 false).Fits w x) :
    3*v+1-4*u = 0 ∧ ¬ ∃ U V W : ℤ, 3*v+1-4*u = ((3*V+1-4*U : ℤ) : ℚ) ∧
      3*w+1-4*u = ((3*W+1-4*U : ℤ) : ℚ) := by
  refine ⟨?_, repeated_half_third_cut one two three four⟩
  let f := (ghostQuarter 1 true).thenArc (ghostQuarter 2 false)
  have h₁ : (f.d:ℚ)*v = f.a*x+f.b := CutArc.fits_then one two
  have h₂ : (f.d:ℚ)*x = f.a*v+f.b := CutArc.fits_then three four
  have posA : 0 < (f.a:ℚ) := by
    exact_mod_cast mul_pos (ghost_pos 2 false).1 (ghost_pos 1 true).1
  have posD : 0 < (f.d:ℚ) := by
    exact_mod_cast mul_pos (ghost_pos 2 false).2 (ghost_pos 1 true).2
  have h := Collatz.Wave6.RedTeam.half_lap_displacement ((f.a:ℚ)/f.d) ((f.b:ℚ)/f.d)
    x v u (div_pos posA posD) (by field_simp; linarith only [h₁])
    (by field_simp; linarith only [h₂]) cut
  exact h.2

private theorem fourArcClosed (f g h k : CutArc ℤ)
    (df : f.d ≠ 0) (dg : g.d ≠ 0) (dh : h.d ≠ 0) (dk : k.d ≠ 0)
    (nondeg : let m := reduceArc 11 (((f.thenArc g).thenArc h).thenArc k)
              m.d ≠ m.a) :
    ∃ x y z w : ℚ, f.Fits x y ∧ g.Fits y z ∧ h.Fits z w ∧ k.Fits w x := by
  let m := ((f.thenArc g).thenArc h).thenArc k
  have different : m.d ≠ m.a := fun eq => nondeg (congrArg (fun a : ℤ => (a:ZMod 11)) eq)
  have den : (m.d:ℚ)-(m.a:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast different)
  let x : ℚ := m.b/((m.d:ℚ)-m.a)
  have fixed : m.Fits x x := by unfold CutArc.Fits x; field_simp; ring
  let eval (f : CutArc ℤ) (u : ℚ) := ((f.a:ℚ)*u+f.b)/f.d
  have edge (f : CutArc ℤ) (u : ℚ) (hf : f.d ≠ 0) : f.Fits u (eval f u) := by
    unfold CutArc.Fits eval
    field_simp
  let y := eval f x
  let z := eval g y
  let w := eval h z
  have A : f.Fits x y := edge f x df
  have B : g.Fits y z := edge g y dg
  have C : h.Fits z w := edge h z dh
  have D := edge k w dk
  have lap : m.Fits x (eval k w) := CutArc.fits_then (CutArc.fits_then (CutArc.fits_then A B) C) D
  have nz : (m.d:ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero dk (mul_ne_zero dh (mul_ne_zero dg df))
  have endeq : eval k w = x := mul_left_cancel₀ nz (lap.trans fixed.symm)
  exact ⟨x,y,z,w,A,B,C,endeq ▸ D⟩

/-- Both specified compressed words have a rational lap. The nonzero
determinant modulo 11 makes each linear fixed-point equation solvable. -/
theorem ghost_laps_exist (primitive : Bool) :
    let f := ghostQuarter (if primitive then 14 else 1) true
    let g := ghostQuarter (if primitive then 1 else 2) primitive
    let h := ghostQuarter 1 (!primitive)
    let k := ghostQuarter (if primitive then 39 else 2) false
    ∃ x y z w : ℚ, f.Fits x y ∧ g.Fits y z ∧ h.Fits z w ∧ k.Fits w x := by
  dsimp only
  apply fourArcClosed _ _ _ _ (ghost_pos _ _).2.ne' (ghost_pos _ _).2.ne'
    (ghost_pos _ _).2.ne' (ghost_pos _ _).2.ne'
  simp only [reduce_then,reduce_quarter]
  rw [pow_mod_period (a:=(3:ZMod 11)) (period:=10) (by decide) ghostK,
      pow_mod_period (a:=(2:ZMod 11)) (period:=10) (by decide) ghostS,
      pow_mod_period (a:=(3:ZMod 11)) (period:=10) (by decide) ghostL,
      pow_mod_period (a:=(4:ZMod 11)) (period:=10) (by decide) ghostL]
  cases primitive <;> decide +kernel

end SynchronizedCuts

section Exclusion
open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability Collatz.Wave5A
set_option quotPrecheck false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
local elab "budget5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "budget6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local notation "Arc₇" => (budget5% OpenBudget)

/- The inverse is only a candidate. Each accepted modular row checks the
inverse equation, the range and the absence of short dyadic windows in the
kernel. Newton lifting supplies these large numerals during elaboration. -/
local elab "groupUnits% " b:num m:num s:num : term => do
  let B := b.getNat
  let M := m.getNat
  let stride := s.getNat
  let units := (List.range (B / stride + 1)).map fun i => Id.run do
    let k := stride*i+1
    let t := stride-1
    if B<k || B+t+2*k<M-t then return 0
    let h := M-t-k
    let a := (3:Nat)^k
    let mut bits := 1
    let mut x := 1
    for _ in List.range (h.log2+1) do
      bits := min h (2*bits)
      let modulus := (1:Nat) <<< bits
      let mask := modulus-1
      let residue := ((a &&& mask)*x) &&& mask
      x := (x*(2+modulus-residue)) &&& mask
    return x
  Lean.Meta.mkListLit (Lean.mkConst `Nat) (units.map Lean.mkNatLit)

private def groupedWith (B M s : ℕ) (units : List ℕ) : Bool :=
  (List.range (B/s+1)).all fun i =>
    let k := s*i+1
    let t := s-1
    decide (B<k) || (budget5% cellCheck) (B+t) (M-t) k (units[i]?.getD 0)

private theorem groupedWith_sound {B M s : ℕ} {units : List ℕ} (hs : 0<s) (slack : B+(s-1)<M-(s-1))
    (pass : groupedWith B M s units) : (budget5% PairCeiling) B M := by
  intro c f x y z a b low
  obtain ⟨d,hk,hf,eq,ey,odd⟩ := a
  have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
  have pow : 2^c.rise ≤ x+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
  have kB := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pow.trans low)
  let i := (c.rise-1)/s
  let k := s*i+1
  let j := (c.rise-1)%s
  have split : k+j=c.rise := by
    have e := Nat.div_add_mod (c.rise-1) s
    dsimp [i,k,j]; omega
  have js : j ≤ s-1 := by have := Nat.mod_lt (c.rise-1) hs; dsimp [j]; omega
  have is : i<B/s+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have kk : k≤B := by omega
  simp only [groupedWith,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at pass
  have checked := (pass i is).resolve_left kk.not_gt
  let d' := 3^j*d
  let x' := 2^k*d'-1
  let c' : Circuit := ⟨k,c.fall⟩
  have ex : x'+1=2^k*d' := by
    have hp : 0 < 2^k*d' := by dsimp [d']; positivity
    dsimp [x']; omega
  have reduced : c'.Fits x' y := by
    refine ⟨d',by dsimp [c',k]; omega,hf,ex,?_,odd⟩
    change 2^c.fall*y+1=3^k*(3^j*d)
    rw [ey,←split,pow_add]; ring
  have low' : x' < 2^(B+(s-1)) := by
    change x'+1 ≤ _
    rw [ex]
    calc
      2^k*d' ≤ 2^k*((2*2)^j*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
      _ = 2^j*(x+1) := by rw [eq,←split,pow_add,Nat.mul_pow]; ring
      _ ≤ 2^(s-1)*2^B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) js) low
      _ = _ := by rw [←pow_add,Nat.add_comm]
  have endBound := (budget5% cell_sound) reduced b low' slack ⟨_,checked⟩
  change k+f.rise ≤ (M-(s-1))-1 at endBound
  omega

/- One grouped table covers the 287,000-bit incoming height. -/
private def units287000 : List ℕ := groupUnits% 287000 332001 22000

private theorem pair287000 : (budget5% PairCeiling) 287000 332001 :=
  groupedWith_sound (s:=22000) (units:=units287000) (by decide) (by decide) (by decide +kernel)

private theorem prepend287000 {m A : ℕ} (tail : Arc₇ 482000 m A) :
    Arc₇ 287000 (m+2) (332000+A) :=
  (budget5% prefixPair) pair287000 (by decide +kernel) (by omega) tail

private theorem prefix84 {m A : ℕ} (tail : Arc₇ 482000 m A) :
    Arc₇ 84 (m+36) (821284+A) := by
  intro x y ds p cap len
  have bound :=
    (budget6% extend84) ((budget6% extend138) (
      (budget6% extend224) ((budget6% extend363) (
      (budget6% extend583) ((budget6% extend942) (
      (budget6% extend1512) ((budget6% extend2417) (
      (budget6% extend3852) ((budget6% extend6128) (
      (budget6% extend9737) ((budget6% extend15458) (
      (budget6% extend24527) ((budget6% extend39398) (
      (budget6% extend63259) ((budget6% extend101543) (
      (budget6% extend171000) (prepend287000 tail))))))))))))))))) p cap len
  simpa only [← Nat.add_assoc] using bound

private def units482000 : List ℕ := groupUnits% 482000 600001 57000

private theorem pair482000 : (budget5% PairCeiling) 482000 600001 :=
  groupedWith_sound (s:=57000) (units:=units482000) (by decide) (by decide) (by decide +kernel)

private theorem prefix482000 {m A : ℕ} (tail : Arc₇ 834000 m A) :
    Arc₇ 482000 (m+2) (600000+A) :=
  (budget5% prefixPair) pair482000 (by decide +kernel) (by omega) tail

private def units834000 : List ℕ := groupUnits% 834000 946001 54000

private theorem pair834000 : (budget5% PairCeiling) 834000 946001 :=
  groupedWith_sound (s:=54000) (units:=units834000) (by decide) (by decide) (by decide +kernel)

private theorem prefix834000 {m A : ℕ} (tail : Arc₇ 1388000 m A) :
    Arc₇ 834000 (m+2) (946000+A) :=
  (budget5% prefixPair) pair834000 (by decide +kernel) (by omega) tail

private def units1388000 : List ℕ := groupUnits% 1388000 1530001 70000

private theorem pair1388000 : (budget5% PairCeiling) 1388000 1530001 :=
  groupedWith_sound (s:=70000) (units:=units1388000) (by decide) (by decide) (by decide +kernel)

private theorem prefix1388000 {m A : ℕ} (tail : Arc₇ 2284000 m A) :
    Arc₇ 1388000 (m+2) (1530000+A) :=
  (budget5% prefixPair) pair1388000 (by decide +kernel) (by omega) tail

private def units2284000 : List ℕ := groupUnits% 2284000 2485001 99000

private theorem pair2284000 : (budget5% PairCeiling) 2284000 2485001 :=
  groupedWith_sound (s:=99000) (units:=units2284000) (by decide) (by decide) (by decide +kernel)

private theorem prefix2284000 {m A : ℕ} (tail : Arc₇ 3738000 m A) :
    Arc₇ 2284000 (m+2) (2485000+A) :=
  (budget5% prefixPair) pair2284000 (by decide +kernel) (by omega) tail

private def units3738000 : List ℕ := groupUnits% 3738000 4110001 185000

private theorem pair3738000 : (budget5% PairCeiling) 3738000 4110001 :=
  groupedWith_sound (s:=185000) (units:=units3738000) (by decide) (by decide) (by decide +kernel)

private theorem prefix3738000 {m A : ℕ} (tail : Arc₇ 6143000 m A) :
    Arc₇ 3738000 (m+2) (4110000+A) :=
  (budget5% prefixPair) pair3738000 (by decide +kernel) (by omega) tail

private theorem fivePairs {m A : ℕ} (tail : Arc₇ 3738000 m A) :
    Arc₇ 84 (m+44) (6382284+A) := by
  intro x y cs p cap len
  have h := prefix84 (prefix482000 (prefix834000 (prefix1388000 (prefix2284000 tail))))
    p cap len
  simpa only [← Nat.add_assoc] using h

/- The Padé suffix rounds after each height update. An integral weight for
the whole suffix would discard the available margin in the excursion cuts. -/
private theorem padeTail (B m : ℕ) : Arc₇ B m (padeRiseBudget m B) :=
  fun p cap len => open_pade_rise_budget p len ((budget5% bits_of_cap) cap)

private theorem five84 (m : ℕ) : Arc₇ 84 (m+44) (6382284+padeRiseBudget m 3738000) :=
  fivePairs (padeTail _ _)

private theorem six84 (m : ℕ) : Arc₇ 84 (m+46) (10492284+padeRiseBudget m 6143000) := by
  intro x y cs p cap len
  have h := fivePairs (prefix3738000 (padeTail _ _)) p cap len
  simpa only [← Nat.add_assoc] using h

/- A short initial rise transfers to the 49-bit chain. For a longer initial
rise the exact three-edge certificate instead transfers to the 84-bit chain. -/
private theorem from36 {m K : ℕ} (h₁ : Arc₇ 49 (m+2) K) (h₂ : Arc₇ 84 m K)
    (hk : 216 ≤ K) : Arc₇ 36 (m+3) (43+K) := by
  intro x w cs p low len
  by_cases short : cs.length ≤ 2
  · have t := (budget5% tail_budget) 36 2 3 (fun _ h => (budget6% weight_at_most) h (by decide +kernel))
      p low short
    omega
  cases p with
  | nil => simp at short
  | @cons x y w a as f rest =>
    simp only [List.length_cons] at len short
    by_cases tiny : a.rise ≤ 23
    · have t := h₁ rest ((budget6% shortRise36) f low tiny) (by omega)
      simp only [circuitOdds,List.map_cons,List.sum_cons] at t ⊢
      omega
    cases rest with
    | nil => simp at short
    | @cons y z w b bs g later =>
      cases later with
      | nil => simp at short
      | @cons z u w c ds h tail =>
        have pref := (budget6% largeRisePrefix36) f g h low (by omega)
        simp only [List.length_cons] at len
        have last := h₂ tail (by have := pref.2; omega) (by omega)
        simp only [circuitOdds,List.map_cons,List.sum_cons] at last ⊢
        have := pref.1
        omega

private theorem via36 {m A : ℕ} (tail : Arc₇ 84 m A) (room : 216 ≤ 61+A) :
    Arc₇ 36 (m+3) (43+(61+A)) :=
  from36 ((budget6% extend49) tail) (fun p cap len => (tail p cap len).trans (by omega)) room

private theorem five36 (m : ℕ) :
    Arc₇ 36 (m+47) (43+(61+(6382284+padeRiseBudget m 3738000))) :=
  via36 (five84 m) (by omega)

private theorem six36 (m : ℕ) :
    Arc₇ 36 (m+49) (43+(61+(10492284+padeRiseBudget m 6143000))) :=
  via36 (six84 m) (by omega)

private theorem six49 (m : ℕ) :
    Arc₇ 49 (m+48) (61+(10492284+padeRiseBudget m 6143000)) :=
  (budget6% extend49) (six84 m)

/- The cyclic rotation sends the marked low valley to the start. Everywhere
else each high valley replaces a reciprocal 1/F by the smaller 1/T. -/
private theorem excursionGap {x F T M B E h : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) (size : cs.length ≤ M)
    (pos : 0 < F) (ord : F ≤ T) (fit : h+1 ≤ M)
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds≠[] → u≠1 →
      ∀ v∈circuitValleys u ds, F≤v)
    (big : M*B+h*E < circuitOdds cs)
    (arc : ∀ {u v : ℕ} {ds : List Circuit}, CircuitPath u ds v → u<T →
      0<ds.length → ds.length≤h+1 → circuitOdds ds ≤ B+(ds.length-1)*E) :
    logGap (circuitSteps cs) (circuitOdds cs) <
      ((M:ℝ)-(h+1:ℕ))/F + ((h+1:ℕ):ℝ)/T := by
  have hp : 0 < T := pos.trans_le ord
  have fp : (0:ℝ) < F := by exact_mod_cast pos
  have ft : (F:ℝ) ≤ T := by exact_mod_cast ord
  by_cases all : ∀ v ∈ circuitValleys x cs, T ≤ v
  · apply (reciprocal_gap_le_of_floor p ne hp all).trans_le
    have sz : (cs.length:ℝ) ≤ M := by exact_mod_cast size
    have d := (budget6% discounted_reciprocals) (m:=(M:ℝ)) (h:=(M:ℝ))
      (t:=((h+1:ℕ):ℝ)) le_rfl (by exact_mod_cast fit) fp ft
    simpa only [sub_self,zero_div,zero_add] using
      (div_le_div_of_nonneg_right sz (Nat.cast_nonneg T)).trans
        (by simpa only [sub_self,zero_div,zero_add] using d)
  push Not at all
  obtain ⟨v, mem, low⟩ := all
  obtain ⟨a,b,rfl,pa,pb⟩ := (budget5% rotateAt) p mem
  have q := (budget5% joinPath) pb pa
  have eo : circuitOdds (a++b) = circuitOdds (b++a) := by simp [circuitOdds,add_comm]
  have es : circuitSteps (a++b) = circuitSteps (b++a) := by simp [circuitSteps,add_comm]
  have sz : (b++a).length ≤ M := by simpa [add_comm] using size
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have vn : v≠1 := by have := certified_valley_floor p ne nx v mem; omega
  have R := (budget5% reciprocal_by_count) (T:=T) pos hp (floor q nz vn)
  rw [(budget5% valley_len)] at R
  have H : h+1 ≤ (budget5% highCount) T (circuitValleys v (b++a)) := by
    by_contra! few
    have e := (budget6% excursion_budget) q low (by omega : (budget5% highCount) T _ ≤ h) arc
    rw [eo] at big
    exact (not_le_of_gt big) (e.trans (Nat.add_le_add (Nat.mul_le_mul_right B sz)
      (Nat.mul_le_mul_right E (by omega))))
  rw [eo,es]
  apply ((individual_reciprocal_gap q nz).trans_le R).trans_le
  exact (budget6% discounted_reciprocals) (by exact_mod_cast sz) (by exact_mod_cast H) fp ft

/- If every excursion starts high, the elementary reciprocal estimate is enough. -/
private theorem commonGap {x F M : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ M) (fp : 0 < F)
    (floor : ∀ v∈circuitValleys x cs, F≤v) :
    logGap (circuitSteps cs) (circuitOdds cs) < (M:ℝ)/F :=
  (reciprocal_gap_le_of_floor p ne fp floor).trans_le
    (div_le_div_of_nonneg_right (by exact_mod_cast size) (Nat.cast_nonneg _))

/- The finite determinant bounds all lengths through 56 once the 49-bit
threshold is global. A second, inexpensive rotation lifts the floor to 84 bits. -/
private theorem finish56 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 56) (floor : ∀ v∈circuitValleys x cs, 2^49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  have high : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) hk pos
      (commonGap p ne size (by decide) floor)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have small84 : 6382284+padeRiseBudget 12 3738000 < 10^12 := by decide +kernel
  have f84 := (budget5% floorOfBudget) p size (small84.trans high) (five84 12)
  have big : 2*10^14 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=83130157078217) (q:=52449289519716) (by decide) hk pos
      (commonGap p ne size (by decide) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have finite := ((explicit_odd_ceilings p ne).1 (by omega)).1
  have upper := finite_rotation_odd_ceiling (m:=56) (W:=276000000000) (b:=373)
    p ne size (by omega) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  omega

/- Rational buffers isolate the directed denominator tests from the
excursion calculations. Each adjacent pair has determinant one. -/

private theorem cut10781274 {S K : ℕ} (hk : 0<K) (pos : 0<logGap S K)
    (gap : logGap S K < 645/10000000000) : 10781274 ≤ K := by
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  apply directed_gap_cutoff (p:=16785921) (q:=10590737) (P:=301994) (Q:=190537)
    (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  exact gap.trans_le (by norm_num [logGap]; linarith only [a,b,c,d])

private theorem cut64497107 {S K : ℕ} (hk : 0<K) (pos : 0<logGap S K)
    (gap : logGap S K < 12/1000000000) : 64497107 ≤ K := by
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  apply directed_gap_cutoff (p:=85137581) (q:=53715833) (P:=17087915) (Q:=10781274)
    (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  exact gap.trans_le (by norm_num [logGap]; linarith only [a,b,c,d])

private theorem cut118212940 {S K : ℕ} (hk : 0<K) (pos : 0<logGap S K)
    (gap : logGap S K < 87/10000000000) : 118212940 ≤ K := by
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  apply directed_gap_cutoff (p:=85137581) (q:=53715833) (P:=102225496) (Q:=64497107)
    (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  exact gap.trans_le (by norm_num [logGap]; linarith only [a,b,c,d])

private theorem cut171928773 {S K : ℕ} (hk : 0<K) (pos : 0<logGap S K)
    (gap : logGap S K < 525/100000000000) : 171928773 ≤ K := by
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  apply directed_gap_cutoff (p:=85137581) (q:=53715833) (P:=187363077) (Q:=118212940)
    (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  exact gap.trans_le (by norm_num [logGap]; linarith only [a,b,c,d])

private theorem cut397573379 {S K : ℕ} (hk : 0<K) (pos : 0<logGap S K)
    (gap : logGap S K < 175/100000000000) : 397573379 ≤ K := by
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  apply directed_gap_cutoff (p:=357638239) (q:=225644606) (P:=272500658) (Q:=171928773)
    (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
  exact gap.trans_le (by norm_num [logGap]; linarith only [a,b,c,d])

private theorem thirtyTwoHigh {F M : ℕ}
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds≠[] → u≠1 →
      ∀ v∈circuitValleys u ds, F≤v) {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) (size : cs.length ≤ M)
    (hF : 0 < F) (hT : F ≤ 2^40) (hm : 32 ≤ M) (h₁ : M ≤ 997)
    (charge : M*40+31*6000 < 190537)
    (window : ((M:ℝ)-32)/F+32/((2:ℕ)^40:ℕ) ≤ 645/10000000000) :
    10781274 ≤ circuitOdds cs := by
  have big := (high_circuit_odd_floors p ne nx).2 (size.trans h₁)
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor_two_pow_twenty_eight p ne nx)).1
  have R := excursionGap (F:=F) (T:=2^40) (h:=31) p ne nx size hF hT hm floor
    (charge.trans_le big) (fun q cap n len => (budget6% excursion40) q cap n len)
  exact cut10781274 hk pos (R.trans_le window)

private theorem oddThrough66 (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u →
    ds≠[] → u≠1 → ∀ v∈circuitValleys u ds, 2^29≤v) {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) (size : cs.length ≤ 66) : 10781274 ≤ circuitOdds cs :=
  thirtyTwoHigh floor p ne nx size (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num)

private theorem excursion36_33 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u < 2^36) (ne : 0 < ds.length) (len : ds.length ≤ 33) :
    circuitOdds ds ≤ 36+(ds.length-1)*5800 := by
  have cap : u<2^49 := by omega
  by_cases one : ds.length ≤ 1
  · have h := (budget5% tail_budget) 36 1 1 (fun _ hj => (budget6% weight_at_most) hj (by decide))
        p low one
    omega
  by_cases a : ds.length ≤ 16
  · have h := (budget6% arc49_len16) p cap a
    omega
  by_cases b : ds.length ≤ 24
  · have h := (budget6% arc49_len24) p cap b
    omega
  by_cases c : ds.length ≤ 30
  · have h := (budget6% arc49_len30) p cap c
    omega
  have zero : Arc₇ 101543 0 0 :=
    (budget5% tail_budget) 101543 0 0 (fun _ hj => (budget6% weight_at_most) hj (by decide))
  have tail : Arc₇ 84 30 173456 :=
    (budget6% extend84) ((budget6% extend138) (
    (budget6% extend224) ((budget6% extend363) (
    (budget6% extend583) ((budget6% extend942) (
    (budget6% extend1512) ((budget6% extend2417) (
    (budget6% extend3852) ((budget6% extend6128) (
    (budget6% extend9737) ((budget6% extend15458) (
    (budget6% extend24527) ((budget6% extend39398) (
    (budget6% extend63259) zero))))))))))))))
  have bound : Arc₇ 36 33 (43+173517) :=
    from36 (fun q cap' len' => (budget6% tail49_32) q cap' len')
      (fun q cap' len' => (tail q cap' len').trans (by omega)) (by decide)
  have h := bound p low len
  omega

/- For a low 36-bit start, the sixth row handles 49 circuits while the
cheaper five-row suffix controls the shorter excursions. -/
private theorem excursion36_49 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^36) (ne : 0<ds.length) (len : ds.length≤49) :
    circuitOdds ds ≤ 36+(ds.length-1)*219000 := by
  by_cases short : ds.length≤33
  · exact (excursion36_33 p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 5800≤219000)) _)
  by_cases mid : ds.length≤47
  · have h : circuitOdds ds ≤ 6382388 := five36 0 p low mid
    omega
  by_cases near : ds.length≤48
  · have h : circuitOdds ds ≤ 10120388 := five36 1 p low near
    omega
  have h : circuitOdds ds ≤ 10492388 := six36 0 p low len
  omega

private theorem excursion36_51 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^36) (ne : 0<ds.length) (len : ds.length≤51) :
    circuitOdds ds ≤ 36+(ds.length-1)*820000 := by
  by_cases short : ds.length≤49
  · exact (excursion36_49 p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 219000≤820000)) _)
  have h : circuitOdds ds ≤ 40163675 := five36 4 p low len
  omega

private theorem excursion36_53 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^36) (ne : 0<ds.length) (len : ds.length≤53) :
    circuitOdds ds ≤ 36+(ds.length-1)*2000000 := by
  by_cases short : ds.length≤51
  · exact (excursion36_51 p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 820000≤2000000)) _)
  have h : circuitOdds ds ≤ 100459988 := five36 6 p low len
  omega

/-- The original 28-bit hitting floor already excludes fifty maximal circuits. -/
theorem fifty_circuit_exclusion_at_floor28 {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤50) : x=1 := by
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor_two_pow_twenty_eight p ne nx)).1
  have base := (high_circuit_odd_floors p ne nx).2 (by omega)
  have early := excursionGap (F:=2^28) (T:=2^36) (h:=32) p ne nx size (by decide)
    (by decide) (by decide) floor_two_pow_twenty_eight (by omega : 50*36+32*5800 < _)
    excursion36_33
  have one := cut10781274 hk pos (early.trans_le (by norm_num))
  have gap := excursionGap (F:=2^28) (T:=2^36) (h:=48) p ne nx size (by decide)
    (by decide) (by decide) floor_two_pow_twenty_eight (by omega : 50*36+48*219000 < _)
    excursion36_49
  have two := cut64497107 hk pos (gap.trans_le (by norm_num))
  apply finish56 p ne (by omega)
  exact (budget5% floorOfBudget) p size (show 26371773 < circuitOdds cs by omega) (six49 2)

/-- Six grouped rows, the 36-bit excursions and the Padé suffix exclude 55
maximal circuits at the verified 29-bit floor. -/
theorem fifty_five_circuit_exclusion_of_floor29
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds≠[] → u≠1 →
      ∀ v∈circuitValleys u ds, 2^29≤v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length≤55) : x=1 := by
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have big := oddThrough66 floor p ne nx (by omega)
  have gap₁ := excursionGap (F:=2^29) (T:=2^36) (h:=48) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 55*36+48*219000 < _) excursion36_49
  have one := cut64497107 hk pos (gap₁.trans_le (by norm_num))
  have gap₂ := excursionGap (F:=2^29) (T:=2^36) (h:=50) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 55*36+50*820000 < _) excursion36_51
  have two := cut118212940 hk pos (gap₂.trans_le (by norm_num))
  have gap₃ := excursionGap (F:=2^29) (T:=2^36) (h:=52) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 55*36+52*2000000 < _) excursion36_53
  have three := cut171928773 hk pos (gap₃.trans_le (by norm_num))
  have all36 := (budget5% floorOfBudget) p size (show 165098310 < circuitOdds cs by omega) (six36 6)
  have four := cut397573379 hk pos ((commonGap p ne size (by decide) all36).trans_le (by norm_num))
  apply finish56 p ne (by omega)
  exact (budget5% floorOfBudget) p size (show 261053337 < circuitOdds cs by omega) (six49 7)


/- High counts are unchanged when the two arcs of a closed path are
exchanged. This permits simultaneous use of two thresholds at one rotation. -/
local notation "high₇" => (budget5% highCount)

private theorem highAppend (T : ℕ) (xs ys : List ℕ) :
    high₇ T (xs++ys) = high₇ T xs + high₇ T ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (if T≤x then 1 else 0) + high₇ T (xs++ys) = _
    rw [ih]
    change _ = ((if T≤x then 1 else 0) + high₇ T xs) + high₇ T ys
    omega

private theorem valleysAppend {x y : ℕ} {a : List Circuit} (p : CircuitPath x a y) (b : List Circuit) :
    circuitValleys x (a++b) = circuitValleys x a ++ circuitValleys y b := by
  induction p with
  | nil => rfl
  | cons f _ ih => simp only [List.cons_append,circuitValleys,f.next_eq,ih]

private theorem countHigh {T B E h x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (long : h+1 ≤ cs.length) (big : cs.length*B+h*E < circuitOdds cs)
    (arc : ∀ {u v : ℕ} {ds : List Circuit}, CircuitPath u ds v → u<T →
      0<ds.length → ds.length≤h+1 → circuitOdds ds ≤ B+(ds.length-1)*E) :
    h+1 ≤ high₇ T (circuitValleys x cs) := by
  by_cases all : ∀ v∈circuitValleys x cs, T≤v
  · have aux (vs : List ℕ) (hv : ∀ v∈vs, T≤v) : high₇ T vs = vs.length := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        change (if T≤v then 1 else 0) + high₇ T vs = vs.length+1
        rw [ite_eq_left (hv v (by simp)),ih (fun w hw => hv w (by simp [hw]))]
        omega
    rw [aux _ all,(budget5% valley_len)]
    exact long
  push Not at all
  obtain ⟨v,mem,low⟩ := all
  obtain ⟨a,b,rfl,pa,pb⟩ := (budget5% rotateAt) p mem
  have q := (budget5% joinPath) pb pa
  have eq : high₇ T (circuitValleys x (a++b)) = high₇ T (circuitValleys v (b++a)) := by
    rw [valleysAppend pa, valleysAppend pb, highAppend, highAppend, Nat.add_comm]
  rw [eq]
  by_contra! few
  have e := (budget6% excursion_budget) q low (show high₇ T _ ≤ h by omega) arc
  have eqOdds : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,add_comm]
  have eqLen : (b++a).length=(a++b).length := by simp [add_comm]
  rw [eqOdds,eqLen] at e
  exact (not_le_of_gt big) (e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right E (by omega)) _))

private theorem twiceDiscounted {F T U : ℕ} (fp : 0<F) (ft : F≤T) (tu : T≤U)
    (vs : List ℕ) (floor : ∀ v∈vs, F≤v) :
    (vs.map (fun (v : ℕ) => 1/(v:ℝ))).sum ≤
      ((vs.length:ℝ)-high₇ T vs)/F + ((high₇ T vs:ℝ)-high₇ U vs)/T + (high₇ U vs:ℝ)/U := by
  have tp := fp.trans_le ft
  have up := tp.trans_le tu
  induction vs with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero]
           change (0:ℝ) ≤ (0-0)/F+(0-0)/T+0/U
           simp
  | cons v vs ih =>
    have tail := ih (fun w hw => floor w (List.mem_cons_of_mem _ hw))
    have ld := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    change 1/(v:ℝ)+_ ≤ ((_+1)-((if T≤v then 1 else 0)+high₇ T vs:ℕ))/F +
      ((((if T≤v then 1 else 0)+high₇ T vs:ℕ):ℝ)-((if U≤v then 1 else 0)+high₇ U vs:ℕ))/T +
      (((if U≤v then 1 else 0)+high₇ U vs:ℕ):ℝ)/U
    by_cases hi : U≤v
    · simp only [ite_eq_left hi,ite_eq_left (tu.trans hi),Nat.cast_add,Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast up : (0:ℝ)<U)
        (by exact_mod_cast hi : (U:ℝ)≤v)
      convert add_le_add head tail using 1
      ring
    by_cases med : T≤v
    · simp only [ite_eq_right hi,ite_eq_left med,zero_add,Nat.cast_add,Nat.cast_one]
      have head := one_div_le_one_div_of_le (by exact_mod_cast tp : (0:ℝ)<T)
        (by exact_mod_cast med : (T:ℝ)≤v)
      convert add_le_add head tail using 1
      ring
    · simp only [ite_eq_right hi,ite_eq_right med,zero_add]
      have head := one_div_le_one_div_of_le (by exact_mod_cast fp : (0:ℝ)<F)
        (by exact_mod_cast ld : (F:ℝ)≤v)
      convert add_le_add head tail using 1
      ring

private theorem excursion36_55 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^36) (ne : 0<ds.length) (len : ds.length≤55) :
    circuitOdds ds ≤ 36+(ds.length-1)*3100000 := by
  by_cases short : ds.length≤53
  · exact (excursion36_53 p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 2000000≤3100000)) _)
  by_cases mid : ds.length≤54
  · have h : circuitOdds ds ≤ 104401867 := six36 5 p low mid
    omega
  have h : circuitOdds ds ≤ 165098310 := six36 6 p low len
  omega

private theorem excursion49_54 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^49) (ne : 0<ds.length) (len : ds.length≤54) :
    circuitOdds ds ≤ 49+(ds.length-1)*3120000 := by
  by_cases short : ds.length≤42
  · exact ((budget6% excursion49) p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 260000≤3120000)) _)
  by_cases mid : ds.length≤53
  · have h : circuitOdds ds ≤ 104401824 := six49 5 p low mid
    omega
  have h : circuitOdds ds ≤ 165098267 := six49 6 p low len
  omega

private theorem excursion49_55 {u v : ℕ} {ds : List Circuit} (p : CircuitPath u ds v)
    (low : u<2^49) (ne : 0<ds.length) (len : ds.length≤55) :
    circuitOdds ds ≤ 49+(ds.length-1)*5000000 := by
  by_cases short : ds.length≤54
  · exact (excursion49_54 p low ne short).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by decide : 3120000≤5000000)) _)
  have h : circuitOdds ds ≤ 261053337 := six49 7 p low len
  omega

/-- At the 5·2^27 floor the two nested counts leave at most one valley
below 36 bits and at most two below 49 bits. -/
theorem fifty_six_circuit_exclusion_of_floor
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds≠[] → u≠1 →
      ∀ v∈circuitValleys u ds, 671088640≤v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length≤56) : x=1 := by
  have weaker {v : ℕ} {ds : List Circuit} (q : CircuitPath v ds v) (nz : ds≠[]) (vn : v≠1) :
      ∀ w∈circuitValleys v ds, 2^29≤w := by
    intro w h
    have := floor q nz vn w h
    omega
  by_cases short : cs.length≤55
  · exact fifty_five_circuit_exclusion_of_floor29 weaker p ne short
  have length : cs.length=56 := by omega
  by_contra nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) (floor p ne nx)).1
  have big := oddThrough66 weaker p ne nx (by omega)
  have g₁ := excursionGap (F:=671088640) (T:=2^36) (h:=48) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 56*36+48*219000 < _) excursion36_49
  have one := cut64497107 hk pos (g₁.trans_le (by norm_num))
  have g₂ := excursionGap (F:=671088640) (T:=2^36) (h:=50) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 56*36+50*820000 < _) excursion36_51
  have two := cut118212940 hk pos (g₂.trans_le (by norm_num))
  have g₃ := excursionGap (F:=671088640) (T:=2^36) (h:=52) p ne nx size (by decide)
    (by decide) (by decide) floor (by omega : 56*36+52*2000000 < _) excursion36_53
  have three := cut171928773 hk pos (g₃.trans_le (by norm_num))
  have hT := countHigh (h:=54) p (by omega) (by omega : cs.length*36+54*3100000 < _)
    excursion36_55
  have hU := countHigh (h:=53) p (by omega) (by omega : cs.length*49+53*3120000 < _)
    excursion49_54
  have rT : (55:ℝ) ≤ high₇ (2^36) (circuitValleys x cs) := by exact_mod_cast hT
  have rU : (54:ℝ) ≤ high₇ (2^49) (circuitValleys x cs) := by exact_mod_cast hU
  have mixed := twiceDiscounted (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    (circuitValleys x cs) (floor p ne nx)
  rw [(budget5% valley_len), length] at mixed
  have four : 397573379 ≤ circuitOdds cs := by
    apply cut397573379 hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mixed.trans ?_)
    norm_num only [Nat.reducePow] at rT rU
    norm_num
    linarith only [rT,rU]
  have all36 := (budget5% floorOfBudget) p size (show 261053380 < circuitOdds cs by omega) (six36 7)
  have hU' := countHigh (h:=54) p (by omega) (by omega : cs.length*49+54*5000000 < _)
    excursion49_55
  have rU' : (55:ℝ) ≤ high₇ (2^49) (circuitValleys x cs) := by exact_mod_cast hU'
  have total := (budget5% reciprocal_by_count) (T:=2^49) (by decide) (by decide) all36
  rw [(budget5% valley_len),length] at total
  obtain ⟨a,b,c,d⟩ := (budget5% narrow_logs)
  have five : 6586818670 ≤ circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply (individual_reciprocal_gap p ne).trans_le (total.trans ?_)
    norm_num only [Nat.reducePow] at rU'
    norm_num [logGap]
    linarith only [a,b,c,d,rU']
  apply finish56 p ne size
  exact (budget5% floorOfBudget) p size (show 412794008 < circuitOdds cs by omega) (six49 8)

end Exclusion

section PackedSieve
open Collatz.Wave1.AdversarialBarriers

set_option quotPrecheck false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

local elab "packedSix% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))

local elab "descentFive% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A.Descent ++ n.getId.eraseMacroScopes))

local notation "U₆" => (packedSix% fastUnits)
local notation "I₆" => (packedSix% fastIndices)
local notation "cell₆" => (packedSix% lane)
local notation "units₆" => (packedSix% ones)
local notation "step₆" => (packedSix% laneStep)

private def packetRound (units half y : ℕ) : ℕ :=
  let odd := y &&& units
  ((y + ((y &&& (18014398509481983*odd)) <<< 1) + odd) >>> 1) &&& half

private theorem packetRound_eq (u y : ℕ) :
    packetRound u ((2^53-1)*u) y = step₆ u y := by
  simp only [packetRound,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_one]
  change ((_ + (_ * 2) + _) / 2 &&& _) = ((_ + (2 * _) + _) / 2 &&& _)
  rw [Nat.mul_comm _ 2]
  rfl

/- A rare lane can grow past the two guard bits. Inspect the current
coordinates individually with Wave 5A's proved eight-step jump in that case. -/
private def scalarTail : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => (descentFive% reachesBelow) (2^28) 128 (y%2^54) && scalarTail n (y >>> 54)

private theorem scalarTail_sound {n i y : ℕ} (ok : scalarTail n y) (hi : i<n) :
    ∃ k, iter k (cell₆ y i) < 2^28 := by
  induction n generalizing y i with
  | zero => omega
  | succ n ih =>
    simp only [scalarTail,Bool.and_eq_true,Nat.shiftRight_eq_div_pow] at ok
    cases i with
    | zero => exact (descentFive% reachesBelow_sound) ok.1
    | succ i => exact ih (i:=i) (y:=y/2^54) ok.2 (by omega)

private def packet (n units half low safe : ℕ) : ℕ → ℕ → Bool
  | 0, y => scalarTail n y
  | k+1, y => y &&& low == y ||
      (if y &&& safe == y then packet n units half low safe k (packetRound units half y)
       else scalarTail n y)

private theorem packet_sound {n k y : ℕ}
    (ok : packet n (units₆ n) ((2^53-1)*units₆ n) ((2^28-1)*units₆ n) ((2^52-1)*units₆ n) k y)
    {i : ℕ} (hi : i < n) : ∃ t, iter t (cell₆ y i) < 2^28 := by
  induction k generalizing y with
  | zero => exact scalarTail_sound ok hi
  | succ k ih =>
    simp only [packet,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with done | gate
    · have bd := (packedSix% lane_bounded) (w:=2^28-1) (by decide) done hi
      exact ⟨0,by change cell₆ y i < 268435456; omega⟩
    · split at gate
      next safe =>
        rw [packetRound_eq] at gate
        obtain ⟨t,ht⟩ := ih gate
        rw [(packedSix% laneStep_spec) safe hi] at ht
        obtain ⟨u,_,_,hu⟩ := shortIter_realized 1 (cell₆ y i)
        exact ⟨u+t,by rw [(descentFive% raw_add),←hu]; exact ht⟩
      next => exact scalarTail_sound gate hi

/- A tabulated row gives an entire affine family of smaller predecessors.
The kernel checks the seed orbit and the gain of its parity word. -/
private structure InverseRow where
  steps : ℕ
  imageStride : ℕ
  residue : ℕ
  seed : ℕ

private def inverseRows : List InverseRow :=
  [⟨6,243,182,47⟩, ⟨8,2187,1640,191⟩, ⟨5,81,20,7⟩, ⟨10,19683,14762,767⟩,
   ⟨7,729,182,31⟩, ⟨5,81,71,27⟩, ⟨12,177147,132860,3071⟩,
   ⟨9,6561,1640,127⟩, ⟨13,531441,132860,2047⟩, ⟨2,9,8,3⟩]

private def validInverse (r : InverseRow) : Bool :=
  decide (0 < r.seed ∧ r.residue < r.imageStride ∧
    r.imageStride*r.seed < 2^r.steps*r.residue ∧
    shortIter r.steps r.seed = r.residue ∧ (descentFive% gain) r.steps r.seed = r.imageStride)

private theorem inverse_calibration : inverseRows.all validInverse := by decide +kernel

private def inverseApplies (a m b s : ℕ) (r : InverseRow) : Bool :=
  decide (b%r.imageStride = r.residue ∧ s%r.imageStride = 0 ∧
    2^r.steps*b ≤ r.imageStride*a ∧ 2^r.steps*s ≤ r.imageStride*m)

private def prune (a m b s : ℕ) : Bool :=
  decide ((b < a ∧ s ≤ m) ∨ (b % 3 = 2 ∧ s % 3 = 0 ∧ 2 * b ≤ 3 * a ∧ 2 * s ≤ 3 * m)) ||
    inverseRows.any (inverseApplies a m b s)

private theorem hit_step {n : ℕ} (hit : ∃ t, iter t n=1) : ∃ t, iter t (step n)=1 := by
  obtain ⟨t,ht⟩ := hit
  cases t with
  | zero => change n=1 at ht; subst n; exact ⟨2,rfl⟩
  | succ t => exact ⟨t,ht⟩

private theorem hit_iter (k : ℕ) {u : ℕ} (hit : ∃ t, iter t u=1) :
    ∃ t, iter t (iter k u)=1 := by
  induction k generalizing u with
  | zero => exact hit
  | succ k ih => exact ih (hit_step hit)

private theorem inverse_hit {a m b s q : ℕ} {r : InverseRow}
    (valid : validInverse r) (cut : inverseApplies a m b s r)
    (smaller : ∀ z < a+m*q, 0<z → ∃ t, iter t z=1) :
    ∃ t, iter t (b+s*q)=1 := by
  rcases of_decide_eq_true valid with ⟨seedPos,resLt,loss,seedVal,seedGain⟩
  rcases of_decide_eq_true cut with ⟨res,stride,init,rate⟩
  let y := b+s*q
  let t := y/r.imageStride
  have rem : y%r.imageStride = r.residue := by
    dsimp only [y]
    rw [Nat.add_mod,Nat.mul_mod,stride,res,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,
      Nat.mod_eq_of_lt resLt]
  have fy : r.residue+r.imageStride*t = y := by
    dsimp [t]; rw [←rem]; exact Nat.mod_add_div _ _
  have budget : 2^r.steps*y ≤ r.imageStride*(a+m*q) := by
    dsimp [y]
    simpa only [Nat.mul_add,←Nat.mul_assoc] using Nat.add_le_add init (Nat.mul_le_mul_right q rate)
  have lt : r.seed+2^r.steps*t < a+m*q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r.imageStride)
    calc
      _ = r.imageStride*r.seed+2^r.steps*(r.imageStride*t) := by ring
      _ < 2^r.steps*r.residue+2^r.steps*(r.imageStride*t) := Nat.add_lt_add_right loss _
      _ = 2^r.steps*y := by rw [←fy,Nat.mul_add]
      _ ≤ _ := budget
  have hit := smaller _ lt (by omega)
  have lift := (descentFive% block_lift) r.steps r.seed t
  rw [seedVal,seedGain,fy] at lift
  obtain ⟨j,_,_,hj⟩ := shortIter_realized r.steps (r.seed+2^r.steps*t)
  have tail := hit_iter j hit
  rw [←hj,lift] at tail
  exact tail

/- When an image y is 2 modulo 3, its odd predecessor (2y−1)/3 reaches y
in two raw steps. A smaller predecessor whose orbit hits one certifies the
whole starting progression, including the case that the predecessor is 1. -/
private theorem prune_sound {a m b s q : ℕ}
    (_ha : 2^28≤a) (ok : prune a m b s) (reach : ∃ j, iter j (a+m*q)=b+s*q)
    (smaller : ∀ u < a+m*q, 0<u → ∃ t, iter t u=1) :
    ∃ j, iter j (a+m*q) < a+m*q := by
  obtain ⟨j,hj⟩ := reach
  simp only [prune,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with basic | extra
  case inr =>
    obtain ⟨r,mem,cut⟩ := List.any_eq_true.mp extra
    obtain ⟨k,hk⟩ := inverse_hit (List.all_eq_true.mp inverse_calibration r mem) cut smaller
    exact ⟨j+k,by rw [(descentFive% raw_add),hj,hk]; omega⟩
  rcases basic with ⟨bb,ss⟩ | ⟨br,sr,bb,ss⟩
  · exact ⟨j,hj ▸ Nat.add_lt_add_of_lt_of_le bb (Nat.mul_le_mul_right _ ss)⟩
  let y := b+s*q
  have hr : y%3=2 := by
    dsimp only [y]
    rw [Nat.add_mod,Nat.mul_mod,sr,br]; simp
  have bd : 2*y ≤ 3*(a+m*q) := by
    dsimp only [y]
    simpa only [Nat.mul_add,←Nat.mul_assoc] using Nat.add_le_add bb (Nat.mul_le_mul_right q ss)
  let u := 2*(y/3)+1
  have back₁ : step u=2*y := by simp only [step,u]; split <;> omega
  have back₂ : step (2*y)=y := by simp only [step]; split <;> omega
  have hu := hit_step (hit_step (smaller u (by dsimp [u]; omega) (by dsimp [u]; omega)))
  rw [back₁,back₂] at hu
  obtain ⟨k,hk⟩ := hu
  exact ⟨j+k,by rw [(descentFive% raw_add),hj]; change iter k y < _; omega⟩

private def scan (slots fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,m,b,s => prune a m b s ||
      (decide (b+s*slots < 2^54) &&
       packet slots (U₆ slots) ((2^53-1)*U₆ slots) ((2^28-1)*U₆ slots) ((2^52-1)*U₆ slots) fuel
         (b*U₆ slots + s*I₆ slots))
  | h+1,a,m,b,s => prune a m b s ||
      (scan slots fuel h a (2*m) (shortStep b) (if b%2=0 then s else 3*s) &&
       scan slots fuel h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s))

private theorem scan_sound {slots fuel h a m b s : ℕ} (ha : 2^28≤a)
    (pass : scan slots fuel h a m b s)
    (reach : ∀ q, ∃ j, iter j (a+m*q) = b+s*q) :
    ∀ q < slots*2^h, (∀ u < a+m*q, 0<u → ∃ t, iter t u=1) → ∃ j, iter j (a+m*q) < a+m*q := by
  induction h generalizing a m b s with
  | zero =>
    intro q hq
    simp only [pow_zero,Nat.mul_one] at hq
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases pass with cut | ⟨cap,pack⟩
    · exact prune_sound ha cut (reach q)
    · intro _
      obtain ⟨j,hj⟩ := reach q
      rw [(packedSix% fastUnits_eq),(packedSix% fastIndices_eq)] at pack
      obtain ⟨t,ht⟩ := packet_sound pack hq
      change iter t (cell₆ ((packedSix% progression) slots b s) q) < 2^28 at ht
      rw [(packedSix% progression_spec) hq cap] at ht
      exact ⟨j+t,by rw [(descentFive% raw_add),hj]; omega⟩
  | succ h ih =>
    intro q hq
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with cut | ⟨p0,p1⟩
    · exact prune_sound ha cut (reach q)
    have child (d : ℕ) : ∀ k, ∃ j, iter j ((a+m*d)+(2*m)*k) =
        shortStep (b+s*d)+(if (b+s*d)%2=0 then s else 3*s)*k := by
      intro k
      obtain ⟨j,hj⟩ := reach (d+2*k)
      obtain ⟨t,_,_,ht⟩ := shortIter_realized 1 (b+s*(d+2*k))
      refine ⟨j+t, ?_⟩
      rw [show a+m*d+2*m*k=a+m*(d+2*k) by ring, (descentFive% raw_add), hj, ← ht]
      change shortStep _ = _
      rw [show b+s*(d+2*k)=(b+s*d)+2*(s*k) by ring, (descentFive% step_lift)]
    have bound : q/2 < slots*2^h := by rw [pow_succ,←Nat.mul_assoc] at hq; omega
    by_cases he : q%2=0
    · have same : a+(2*m)*(q/2)=a+m*q := by rw [mul_comm 2 m,mul_assoc,show 2*(q/2)=q by omega]
      simpa only [same] using ih ha p0 (by simpa using child 0) (q/2) bound
    · have same : a+m+(2*m)*(q/2)=a+m*q := by
        rw [mul_comm 2 m,mul_assoc,add_assoc,Nat.add_comm m,←Nat.mul_succ,show (2*(q/2)).succ=q by omega]
      simpa only [same] using ih (by omega) p1 (by simpa using child 1) (q/2) bound

private theorem scan_join {n t h a m b s : ℕ}
    (l : scan n t h a (2*m) (shortStep b) (if b%2=0 then s else 3*s))
    (r : scan n t h (a+m) (2*m) (shortStep (b+s)) (if (b+s)%2=0 then s else 3*s)) :
    scan n t (h+1) a m b s := by
  simp only [scan,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr ⟨l,r⟩

private theorem hits_band {z slots fuel depth : ℕ} (hz : 0 < z)
    (cap : z < 2^28+3*(slots*2^depth))
    (ok : ∀ r : Fin 3, scan slots fuel depth (2^28+r.val) 3 (2^28+r.val) 3) :
    ∃ t, iter t z = 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases small : z < 2^28
    · exact hits_below_28 hz small
    let r : Fin 3 := ⟨(z-2^28)%3,Nat.mod_lt _ (by decide)⟩
    let q := (z-2^28)/3
    have eq : 2^28+r.val+3*q = z := by dsimp [r,q]; omega
    have qb : q<slots*2^depth := by dsimp [q]; omega
    have descent := scan_sound (by omega : 2^28≤2^28+r.val) (ok r) (fun w => ⟨0,rfl⟩) q qb
    rw [eq] at descent
    obtain ⟨j,hj⟩ := descent (fun u hu hp => ih u hu hp (by omega))
    have pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => apply ih; simp only [step]; split <;> omega
    obtain ⟨k,hk⟩ := ih _ hj (pos j z hz) (by omega)
    exact ⟨j+k,by rw [(descentFive% raw_add),hk]⟩

set_option Elab.async false

/- Split the input modulo three, then take ten parity choices. The middle
class has a uniformly smaller odd predecessor. The remaining leaves take
five more parity decisions before entering the packed iteration. -/
private theorem block_0_9 : scan 8192 420 5 268435483 3072 1719926966 19683 := by decide +kernel
private theorem block_0_265 : scan 8192 420 5 268436251 3072 5159795660 59049 := by decide +kernel
private theorem block_0_777 : scan 8192 420 5 268437787 3072 1719941728 19683 := by decide +kernel
private theorem block_0_393 : scan 8192 420 5 268436635 3072 573311449 6561 := by decide +kernel
private theorem block_0_905 : scan 8192 420 5 268438171 3072 1719944189 19683 := by decide +kernel
private theorem block_0_201 : scan 8192 420 5 268436059 3072 573310219 6561 := by decide +kernel
private theorem block_0_713 : scan 8192 420 5 268437595 3072 1719940499 19683 := by decide +kernel
private theorem block_0_969 : scan 8192 420 5 268438363 3072 573315140 6561 := by decide +kernel
private theorem block_0_681 : scan 8192 420 5 268437499 3072 573313295 6561 := by decide +kernel
private theorem block_0_425 : scan 8192 420 5 268436731 3072 1719934964 19683 := by decide +kernel
private theorem block_0_937 : scan 8192 420 5 268438267 3072 573314935 6561 := by decide +kernel
private theorem block_0_37 : scan 8192 420 5 268435567 3072 1719927503 19683 := by decide +kernel
private theorem block_0_549 : scan 8192 420 5 268437103 3072 573312448 6561 := by decide +kernel
private theorem block_0_165 : scan 8192 420 5 268435951 3072 1719929963 19683 := by decide +kernel
private theorem block_0_677 : scan 8192 420 5 268437487 3072 573313268 6561 := by decide +kernel
private theorem block_0_421 : scan 8192 420 5 268436719 3072 5159804651 59049 := by decide +kernel
private theorem block_0_933 : scan 8192 420 5 268438255 3072 1719944725 19683 := by decide +kernel
private theorem block_0_101 : scan 8192 420 5 268435759 3072 573309578 6561 := by decide +kernel
private theorem block_0_357 : scan 8192 420 5 268436527 3072 573311218 6561 := by decide +kernel
private theorem block_0_869 : scan 8192 420 5 268438063 3072 1719943496 19683 := by decide +kernel
private theorem block_0_149 : scan 8192 420 5 268435903 3072 5159788964 59049 := by decide +kernel
private theorem block_0_661 : scan 8192 420 5 268437439 3072 1719939496 19683 := by decide +kernel
private theorem block_0_405 : scan 8192 420 5 268436671 3072 573311525 6561 := by decide +kernel
private theorem block_0_917 : scan 8192 420 5 268438207 3072 1719944417 19683 := by decide +kernel
private theorem block_0_597 : scan 8192 420 5 268437247 3072 5159814797 59049 := by decide +kernel
private theorem block_0_341 : scan 8192 420 5 268436479 3072 15479400104 177147 := by decide +kernel
private theorem block_0_853 : scan 8192 420 5 268438015 3072 5159829559 59049 := by decide +kernel
private theorem block_0_213 : scan 8192 420 5 268436095 3072 5159792654 59049 := by decide +kernel
private theorem block_0_725 : scan 8192 420 5 268437631 3072 1719940726 19683 := by decide +kernel
private theorem block_0_53 : scan 8192 420 5 268435615 3072 5159783429 59049 := by decide +kernel
private theorem block_0_565 : scan 8192 420 5 268437151 3072 1719937651 19683 := by decide +kernel
private theorem block_0_309 : scan 8192 420 5 268436383 3072 573310910 6561 := by decide +kernel
private theorem block_0_821 : scan 8192 420 5 268437919 3072 1719942572 19683 := by decide +kernel
private theorem block_0_181 : scan 8192 420 5 268435999 3072 573310090 6561 := by decide +kernel
private theorem block_0_693 : scan 8192 420 5 268437535 3072 1719940112 19683 := by decide +kernel
private theorem block_0_653 : scan 8192 420 5 268437415 3072 573313115 6561 := by decide +kernel
private theorem block_0_397 : scan 8192 420 5 268436647 3072 1719934424 19683 := by decide +kernel
private theorem block_0_909 : scan 8192 420 5 268438183 3072 573314755 6561 := by decide +kernel
private theorem block_0_77 : scan 8192 420 5 268435687 3072 573309424 6561 := by decide +kernel
private theorem block_0_589 : scan 8192 420 5 268437223 3072 1719938114 19683 := by decide +kernel
private theorem block_0_717 : scan 8192 420 5 268437607 3072 1719940574 19683 := by decide +kernel
private theorem block_0_461 : scan 8192 420 5 268436839 3072 1719935653 19683 := by decide +kernel
private theorem block_0_973 : scan 8192 420 5 268438375 3072 5159836484 59049 := by decide +kernel
private theorem block_0_109 : scan 8192 420 5 268435783 3072 1719928889 19683 := by decide +kernel
private theorem block_0_621 : scan 8192 420 5 268437319 3072 573312910 6561 := by decide +kernel
private theorem block_0_365 : scan 8192 420 5 268436551 3072 573311270 6561 := by decide +kernel
private theorem block_2_83 : scan 8192 420 5 268435707 3072 1719928403 19683 := by decide +kernel
private theorem block_2_595 : scan 8192 420 5 268437243 3072 573312748 6561 := by decide +kernel
private theorem block_2_339 : scan 8192 420 5 268436475 3072 573311108 6561 := by decide +kernel
private theorem block_2_51 : scan 8192 420 5 268435611 3072 573309262 6561 := by decide +kernel
private theorem block_2_563 : scan 8192 420 5 268437147 3072 1719937628 19683 := by decide +kernel
private theorem block_2_691 : scan 8192 420 5 268437531 3072 1719940088 19683 := by decide +kernel
private theorem block_2_435 : scan 8192 420 5 268436763 3072 1719935167 19683 := by decide +kernel
private theorem block_2_947 : scan 8192 420 5 268438299 3072 5159835026 59049 := by decide +kernel
private theorem block_2_627 : scan 8192 420 5 268437339 3072 573312953 6561 := by decide +kernel
private theorem block_2_371 : scan 8192 420 5 268436571 3072 1719933938 19683 := by decide +kernel
private theorem block_2_883 : scan 8192 420 5 268438107 3072 573314593 6561 := by decide +kernel
private theorem block_2_23 : scan 8192 420 5 268435527 3072 573309083 6561 := by decide +kernel
private theorem block_2_279 : scan 8192 420 5 268436295 3072 573310723 6561 := by decide +kernel
private theorem block_2_791 : scan 8192 420 5 268437831 3072 1719942011 19683 := by decide +kernel
private theorem block_2_55 : scan 8192 420 5 268435623 3072 1719927863 19683 := by decide +kernel
private theorem block_2_567 : scan 8192 420 5 268437159 3072 573312568 6561 := by decide +kernel
private theorem block_2_311 : scan 8192 420 5 268436391 3072 573310928 6561 := by decide +kernel
private theorem block_2_119 : scan 8192 420 5 268435815 3072 1719929092 19683 := by decide +kernel
private theorem block_2_631 : scan 8192 420 5 268437351 3072 5159816801 59049 := by decide +kernel
private theorem block_2_375 : scan 8192 420 5 268436583 3072 1719934013 19683 := by decide +kernel
private theorem block_2_247 : scan 8192 420 5 268436199 3072 1719931553 19683 := by decide +kernel
private theorem block_2_759 : scan 8192 420 5 268437735 3072 573313798 6561 := by decide +kernel
private theorem block_2_15 : scan 8192 420 5 268435503 3072 573309031 6561 := by decide +kernel
private theorem block_2_527 : scan 8192 420 5 268437039 3072 1719936935 19683 := by decide +kernel
private theorem block_2_783 : scan 8192 420 5 268437807 3072 573313952 6561 := by decide +kernel
private theorem block_2_79 : scan 8192 420 5 268435695 3072 5159784968 59049 := by decide +kernel
private theorem block_2_591 : scan 8192 420 5 268437231 3072 1719938164 19683 := by decide +kernel
private theorem block_2_335 : scan 8192 420 5 268436463 3072 573311081 6561 := by decide +kernel
private theorem block_2_847 : scan 8192 420 5 268437999 3072 1719943085 19683 := by decide +kernel
private theorem block_2_207 : scan 8192 420 5 268436079 3072 573310261 6561 := by decide +kernel
private theorem block_2_719 : scan 8192 420 5 268437615 3072 1719940625 19683 := by decide +kernel
private theorem block_2_351 : scan 8192 420 5 268436511 3072 1719933551 19683 := by decide +kernel
private theorem block_2_863 : scan 8192 420 5 268438047 3072 573314464 6561 := by decide +kernel
private theorem block_2_223 : scan 8192 420 5 268436127 3072 1719931090 19683 := by decide +kernel
private theorem block_2_735 : scan 8192 420 5 268437663 3072 5159822795 59049 := by decide +kernel
private theorem block_2_479 : scan 8192 420 5 268436895 3072 1719936011 19683 := by decide +kernel
private theorem block_2_991 : scan 8192 420 5 268438431 3072 573315284 6561 := by decide +kernel
private theorem block_2_63 : scan 8192 420 5 268435647 3072 573309338 6561 := by decide +kernel
private theorem block_2_575 : scan 8192 420 5 268437183 3072 1719937856 19683 := by decide +kernel
private theorem block_2_319 : scan 8192 420 5 268436415 3072 1719932935 19683 := by decide +kernel
private theorem block_2_831 : scan 8192 420 5 268437951 3072 5159828330 59049 := by decide +kernel
private theorem block_2_383 : scan 8192 420 5 268436607 3072 1719934165 19683 := by decide +kernel
private theorem block_2_895 : scan 8192 420 5 268438143 3072 5159832020 59049 := by decide +kernel
private theorem block_2_255 : scan 8192 420 5 268436223 3072 5159795114 59049 := by decide +kernel
private theorem block_2_511 : scan 8192 420 5 268436991 3072 5159809876 59049 := by decide +kernel
private theorem block_2_1023 : scan 8192 420 5 268438527 3072 15479518202 177147 := by decide +kernel

private theorem fullBand : ∀ r : Fin 3, scan 8192 420 15 (2^28+r.val) 3 (2^28+r.val) 3 := by
  intro r
  fin_cases r
  · exact (scan_join
      (by decide +kernel)
      (scan_join
        (scan_join
          (scan_join
            (by decide +kernel)
            (scan_join
              (scan_join
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_0_9 (by decide +kernel))
                      (scan_join block_0_265 block_0_777))
                    (scan_join (by decide +kernel) (scan_join block_0_393 block_0_905)))
                  (scan_join
                    (by decide +kernel)
                    (scan_join
                      (scan_join block_0_201 block_0_713)
                      (scan_join (by decide +kernel) block_0_969))))
                (scan_join
                  (scan_join
                    (by decide +kernel)
                    (scan_join
                      (scan_join (by decide +kernel) block_0_681)
                      (scan_join block_0_425 block_0_937)))
                  (by decide +kernel)))
              (by decide +kernel)))
          (scan_join
            (scan_join
              (scan_join
                (by decide +kernel)
                (scan_join
                  (scan_join
                    (scan_join (scan_join block_0_37 block_0_549) (by decide +kernel))
                    (scan_join
                      (scan_join block_0_165 block_0_677)
                      (scan_join block_0_421 block_0_933)))
                  (scan_join
                    (scan_join
                      (scan_join block_0_101 (by decide +kernel))
                      (scan_join block_0_357 block_0_869))
                    (by decide +kernel))))
              (scan_join
                (scan_join
                  (scan_join
                    (by decide +kernel)
                    (scan_join
                      (scan_join block_0_149 block_0_661)
                      (scan_join block_0_405 block_0_917)))
                  (scan_join
                    (scan_join
                      (scan_join (by decide +kernel) block_0_597)
                      (scan_join block_0_341 block_0_853))
                    (scan_join (scan_join block_0_213 block_0_725) (by decide +kernel))))
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_0_53 block_0_565)
                      (scan_join block_0_309 block_0_821))
                    (scan_join (scan_join block_0_181 block_0_693) (by decide +kernel)))
                  (by decide +kernel))))
            (scan_join
              (scan_join
                (scan_join
                  (scan_join
                    (by decide +kernel)
                    (scan_join
                      (scan_join (by decide +kernel) block_0_653)
                      (scan_join block_0_397 block_0_909)))
                  (scan_join
                    (scan_join (scan_join block_0_77 block_0_589) (by decide +kernel))
                    (scan_join
                      (scan_join (by decide +kernel) block_0_717)
                      (scan_join block_0_461 block_0_973))))
                (scan_join
                  (by decide +kernel)
                  (scan_join
                    (scan_join
                      (scan_join block_0_109 block_0_621)
                      (scan_join block_0_365 (by decide +kernel)))
                    (by decide +kernel))))
              (by decide +kernel))))
        (by decide +kernel)))
  · exact (by decide +kernel)
  · exact (scan_join
      (by decide +kernel)
      (scan_join
        (by decide +kernel)
        (scan_join
          (scan_join
            (scan_join
              (by decide +kernel)
              (scan_join
                (scan_join
                  (by decide +kernel)
                  (scan_join
                    (scan_join
                      (scan_join block_2_83 block_2_595)
                      (scan_join block_2_339 (by decide +kernel)))
                    (by decide +kernel)))
                (scan_join
                  (scan_join
                    (scan_join (scan_join block_2_51 block_2_563) (by decide +kernel))
                    (scan_join
                      (scan_join (by decide +kernel) block_2_691)
                      (scan_join block_2_435 block_2_947)))
                  (scan_join
                    (scan_join
                      (scan_join (by decide +kernel) block_2_627)
                      (scan_join block_2_371 block_2_883))
                    (by decide +kernel)))))
            (by decide +kernel))
          (scan_join
            (scan_join
              (by decide +kernel)
              (scan_join
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_2_23 (by decide +kernel))
                      (scan_join block_2_279 block_2_791))
                    (by decide +kernel))
                  (by decide +kernel))
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_2_55 block_2_567)
                      (scan_join block_2_311 (by decide +kernel)))
                    (by decide +kernel))
                  (scan_join
                    (scan_join
                      (scan_join block_2_119 block_2_631)
                      (scan_join block_2_375 (by decide +kernel)))
                    (scan_join (scan_join block_2_247 block_2_759) (by decide +kernel))))))
            (scan_join
              (scan_join
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_2_15 block_2_527)
                      (scan_join (by decide +kernel) block_2_783))
                    (by decide +kernel))
                  (scan_join
                    (scan_join
                      (scan_join block_2_79 block_2_591)
                      (scan_join block_2_335 block_2_847))
                    (scan_join (scan_join block_2_207 block_2_719) (by decide +kernel))))
                (by decide +kernel))
              (scan_join
                (scan_join
                  (by decide +kernel)
                  (scan_join
                    (scan_join (by decide +kernel) (scan_join block_2_351 block_2_863))
                    (scan_join
                      (scan_join block_2_223 block_2_735)
                      (scan_join block_2_479 block_2_991))))
                (scan_join
                  (scan_join
                    (scan_join
                      (scan_join block_2_63 block_2_575)
                      (scan_join block_2_319 block_2_831))
                    (by decide +kernel))
                  (scan_join
                    (scan_join (by decide +kernel) (scan_join block_2_383 block_2_895))
                    (scan_join
                      (scan_join block_2_255 (by decide +kernel))
                      (scan_join block_2_511 block_2_1023))))))))))

/-- All positive starts in the complete packed band visit one in the raw map. -/
theorem hits_below_packed_limit {z : ℕ} (hz : 0 < z) (cap : z < 1073741824) :
    ∃ t, iter t z = 1 := hits_band hz (by omega) fullBand

/-- All positive raw starts strictly below the 29-bit threshold visit one. -/
theorem hits_below_29 {z : ℕ} (hz : 0 < z) (cap : z < 2^29) : ∃ t, iter t z = 1 :=
  hits_below_packed_limit hz (by omega)

/-- A nontrivial closed circuit path has every valley at least 536,870,912. -/
theorem floor_two_pow_twenty_nine {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hx : x ≠ 1) : ∀ v ∈ circuitValleys x cs, 2^29 ≤ v :=
  (descentFive% floor_of_hits) p ne hx hits_below_29

/-- Every valley on a nontrivial closed maximal-circuit path is at least 2³⁰. -/
theorem floor_two_pow_thirty {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 2^30 ≤ v :=
  (descentFive% floor_of_hits) p ne hx hits_below_packed_limit

/-- The smaller threshold suffices for the 56-circuit contradiction. -/
theorem floor_five_times_two_pow_twenty_seven {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 671088640 ≤ v :=
  fun v mem => (by decide : 671088640 ≤ 2^30).trans (floor_two_pow_thirty p ne hx v mem)

end PackedSieve

open Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability in
/-- At the packed floor the reciprocal window covers 11,735 and
3,934 circuits in the two directed denominator rows. -/
theorem odd_steps_at_packed_limit {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    (cs.length ≤ 11735 → 79335 ≤ circuitOdds cs) ∧
    (cs.length ≤ 3934 → 190537 ≤ circuitOdds cs) := by
  have f := floor_two_pow_thirty p ne nx
  have pos := (circuit_log_gap p ne (by decide) f).1
  have K := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have cap := reciprocal_gap_le_of_floor p ne (by decide) f
  obtain ⟨a,b,c,d⟩ := growthLogs
  constructor
  · intro h
    apply directed_gap_cutoff (p:=50508) (q:=31867) (P:=75235) (Q:=47468)
      (by decide) K (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply cap.trans_le
    have len : (cs.length:ℝ) ≤ 11735 := by exact_mod_cast h
    norm_num [logGap]; linarith only [a,b,c,d,len]
  · intro h
    apply directed_gap_cutoff (p:=176251) (q:=111202) (P:=125743) (Q:=79335)
      (by decide) K (by decide) (by push_cast; linarith only [a,b,c,d]) pos
    apply cap.trans_le
    have len : (cs.length:ℝ) ≤ 3934 := by exact_mod_cast h
    norm_num [logGap]; linarith only [a,b,c,d,len]

/-- Every nonempty closed path through 55 maximal circuits starts at one. -/
theorem fifty_five_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 55) : x = 1 :=
  fifty_five_circuit_exclusion_of_floor29 floor_two_pow_twenty_nine p ne size

/-- The packed floor and 32 high positions force the large directed denominator through 101 circuits. -/
theorem odd_steps_through_one_hundred_one {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) (size : cs.length ≤ 101) : 10781274 ≤ circuitOdds cs :=
  thirtyTwoHigh floor_two_pow_thirty p ne nx size
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)

/-- Every nonempty closed path with at most 56 maximal circuits starts at one. -/
theorem fifty_six_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 56) : x = 1 :=
  fifty_six_circuit_exclusion_of_floor floor_five_times_two_pow_twenty_seven p ne size

-- Public theorem dependency reports.
#print axioms pade_triple_height
#print axioms pade_base_lt_pair
#print axioms pade_path_growth
#print axioms open_pade_rise_budget
#print axioms pade_rotated_floor
#print axioms pade_rotation_ceilings
#print axioms odd_step_thresholds
#print axioms CutArc.fits_then
#print axioms three_boundary_obstruction
#print axioms repeated_half_third_cut
#print axioms unequal_quarters_third_cut
#print axioms signed_integer_cut_control
#print axioms zero_opposite_and_third_cut
#print axioms ghost_laps_exist
#print axioms fifty_circuit_exclusion_at_floor28
#print axioms fifty_five_circuit_exclusion_of_floor29
#print axioms fifty_six_circuit_exclusion_of_floor
#print axioms hits_below_packed_limit
#print axioms hits_below_29
#print axioms floor_two_pow_twenty_nine
#print axioms floor_two_pow_thirty
#print axioms floor_five_times_two_pow_twenty_seven
#print axioms odd_steps_at_packed_limit
#print axioms fifty_five_circuit_exclusion
#print axioms odd_steps_through_one_hundred_one
#print axioms fifty_six_circuit_exclusion

end Collatz.Wave7.FiftyPlusCircuits
