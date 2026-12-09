import Collatz.Wave1.DiophantineCycles
import Collatz.Wave1.AdversarialBarriers

/-! Exact window packing, structured cycle obstructions, and finite cycle bounds. -/

namespace Collatz.Wave2.CycleRigidity

open Collatz.Wave1.DiophantineCycles

/-! ### Odd-window packing on the raw map -/

private theorem rigidity_iter_add (a b n : Nat) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem odd_count_add (a b n : Nat) :
    (offsets (a+b) n).length =
      (offsets a n).length + (offsets b (Collatz.iter a n)).length := by
  induction a generalizing n with
  | zero => simp [Collatz.iter, offsets]
  | succ a ih =>
    have tail := ih (Collatz.step n)
    by_cases h : n % 2 = 0 <;>
      simp only [Nat.succ_add, offsets, Collatz.iter, h, ite_true, ite_false,
        List.length_map, List.length_cons] <;> omega

/-- Number of raw even steps before the odd part of a positive integer. -/
private def peelTime (x : Nat) : Nat :=
  if h : 0 < x ∧ x % 2 = 0 then 1 + peelTime (x / 2) else 0
termination_by x
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem peel_spec (x : Nat) (positive : 0 < x) :
    Collatz.iter (peelTime x) x % 2 = 1 ∧ offsets (peelTime x) x = [] := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [peelTime]
    split
    next h =>
      have e := h.2
      have hs : Collatz.step x = x / 2 := by simp [Collatz.step, e]
      have tail := ih (x/2) (Nat.div_lt_self positive (by decide)) (by omega)
      simpa [Nat.one_add, Collatz.iter, offsets, e, hs] using tail
    next h => simp [Collatz.iter, offsets]; omega

/-- Raw elapsed time for exactly `t` odd jumps from a positive odd start. -/
def oddWindowTime : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n =>
    let a := 1 + peelTime (3*n+1)
    a + oddWindowTime t (Collatz.iter a n)

private theorem odd_window_spec (t n : Nat) (odd : n % 2 = 1) :
    Collatz.iter (oddWindowTime t n) n % 2 = 1 ∧
      (offsets (oddWindowTime t n) n).length = t := by
  induction t generalizing n with
  | zero => simp [oddWindowTime, Collatz.iter, offsets, odd]
  | succ t ih =>
    let a := 1 + peelTime (3*n+1)
    obtain ⟨p,e⟩ := peel_spec (3*n+1) (by omega)
    have hs : Collatz.step n = 3*n+1 := by simp [Collatz.step,odd]
    have endOdd : Collatz.iter a n % 2 = 1 := by simpa [a,Nat.one_add,Collatz.iter,hs] using p
    have one : (offsets a n).length = 1 := by simp [a,Nat.one_add,offsets,odd,hs,e]
    obtain ⟨end',count⟩ := ih (Collatz.iter a n) endOdd
    change Collatz.iter (a + _) n % 2 = 1 ∧ (offsets (a + _) n).length = t+1
    rw [rigidity_iter_add, odd_count_add, one, count, Nat.add_comm 1 t]
    exact ⟨end',rfl⟩

/-- The halving total and odd-step offsets determine the gap word uniquely
from an odd start to the next odd endpoint after exactly `t` odd jumps. -/
def oddWindow (t n : Nat) : Nat × List Nat :=
  let r := oddWindowTime t n
  (halves r n, offsets r n)

/-- Realized length-`t` factors, each included exactly once. -/
def windowClasses (t : Nat) (starts : List Nat) : List (Nat × List Nat) :=
  (starts.map (oddWindow t)).eraseDups

private theorem decode_window {j v w : Nat} (ov : v % 2 = 1) (ow : w % 2 = 1)
    (eqw : oddWindow j v = oddWindow j w) :
    oddWindowTime j v = oddWindowTime j w ∧
    halves (oddWindowTime j v) v = halves (oddWindowTime j v) w ∧
    offsets (oddWindowTime j v) v = offsets (oddWindowTime j v) w := by
  have hs := congrArg Prod.fst eqw
  have hw := congrArg Prod.snd eqw
  change halves (oddWindowTime j v) v = halves (oddWindowTime j w) w at hs
  change offsets (oddWindowTime j v) v = offsets (oddWindowTime j w) w at hw
  have cv := (odd_window_spec j v ov).2
  have cw := (odd_window_spec j w ow).2
  have rv := step_count (oddWindowTime j v) v
  have rw' := step_count (oddWindowTime j w) w
  have time : oddWindowTime j v = oddWindowTime j w := by omega
  rw [← time] at hs hw
  exact ⟨time, hs, hw⟩

private theorem window_separation {t x y : Nat} (ox : x % 2 = 1) (oy : y % 2 = 1)
    (ord : x < y) (same : oddWindow t x = oddWindow t y) :
    2 ^ ((oddWindow t x).1 + 1) ≤ y-x := by
  obtain ⟨time,hs,hw⟩ := decode_window ox oy same
  have px := (odd_window_spec t x ox).1
  have py := (odd_window_spec t y oy).1
  rw [← time] at py
  exact Nat.le_of_dvd (by omega)
    (same_word_spacing (Nat.le_of_lt ord) hs.symm hw.symm (py.trans px.symm))

private theorem packing_by_coordinate {α : Type} [BEq α] [LawfulBEq α]
    (starts : List Nat) (coord : Nat → Nat) (key : Nat → α) (d : α → Nat) (base W : Nat)
    (nd : starts.Nodup) (bound : ∀ x ∈ starts, base ≤ coord x ∧ coord x ≤ base + W)
    (positive : ∀ u, 0 < d u)
    (spacing : ∀ x ∈ starts, ∀ y ∈ starts, x < y → key x = key y → d (key x) ≤ coord y - coord x) :
    starts.length ≤ ((starts.map key).eraseDups.map (fun u => 1 + W / d u)).sum := by
  let tag (x : Nat) := (key x, (coord x-base) / d (key x))
  let slots (u : α) := (List.range (1 + W / d u)).map (Prod.mk u)
  have separate {x y : Nat} (hx : x ∈ starts) (hy : y ∈ starts) (lt : x < y) :
      tag x ≠ tag y := by
    intro equal
    have hkey : key x = key y := congrArg Prod.fst equal
    have hbin : (coord x-base) / d (key x) = (coord y-base) / d (key y) := congrArg Prod.snd equal
    rw [← hkey] at hbin
    have gap := spacing x hx y hy lt hkey
    have hd := positive (key x)
    have bx := bound x hx
    have step : (coord x-base) + d (key x) ≤ coord y-base := by omega
    have step' := Nat.div_le_div_right (c := d (key x)) step
    rw [Nat.add_div_right _ (positive _)] at step'
    omega
  have distinct : (starts.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y hx hy ne
    by_cases lt : x < y
    · exact separate hx hy lt
    · exact Ne.symm (separate hy hx (by omega))
  have sub : starts.map tag ⊆ (starts.map key).eraseDups.flatMap slots := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    refine List.mem_flatMap.mpr ⟨key x,List.mem_eraseDups.mpr (List.mem_map_of_mem hx),?_⟩
    apply List.mem_map.mpr
    refine ⟨(coord x-base)/d (key x),List.mem_range.mpr ?_,rfl⟩
    have h := bound x hx
    have hq := Nat.div_le_div_right (c := d (key x)) (show coord x-base ≤ W by omega)
    omega
  simpa [List.length_flatMap, slots] using distinct.length_le_of_subset sub

private theorem packing_of_separation {α : Type} [BEq α] [LawfulBEq α]
    (starts : List Nat) (key : Nat → α) (d : α → Nat) (base W : Nat)
    (nd : starts.Nodup) (bound : ∀ x ∈ starts, base ≤ x ∧ x ≤ base + W)
    (positive : ∀ u, 0 < d u)
    (spacing : ∀ x ∈ starts, ∀ y ∈ starts, x < y → key x = key y → d (key x) ≤ y-x) :
    starts.length ≤ ((starts.map key).eraseDups.map (fun u => 1 + W / d u)).sum :=
  packing_by_coordinate starts id key d base W nd bound positive spacing

/-- Exact packing bound for the odd phases of a primitive cycle. In fact it applies
to any distinct odd starts in the interval, including segments of different orbits. -/
theorem factor_complexity_span (t base W : Nat) (starts : List Nat) (nd : starts.Nodup)
    (odd : ∀ x ∈ starts, x % 2 = 1)
    (bound : ∀ x ∈ starts, base ≤ x ∧ x ≤ base+W) :
    starts.length ≤ ((windowClasses t starts).map (fun u => 1 + W / 2^(u.1+1))).sum :=
  packing_of_separation starts (oddWindow t) (fun u => 2^(u.1+1)) base W nd bound
    (fun _ => Nat.two_pow_pos _) (fun _ hx _ hy ord same =>
      window_separation (odd _ hx) (odd _ hy) ord same)

/-- A single recurring factor above the span threshold excludes the itinerary. -/
theorem no_tight_repeated_window {t base W x y : Nat}
    (ox : x % 2 = 1) (oy : y % 2 = 1) (left : base ≤ x) (right : y ≤ base+W)
    (distinct : x < y) (tight : W < 2^((oddWindow t x).1+1)) :
    oddWindow t x ≠ oddWindow t y := by
  intro same
  have := window_separation ox oy distinct same
  omega

/-- A lower bound on all length-`t` halving sums converts a discrepancy estimate
into a factor-complexity exclusion whenever that lower bound exceeds the span
in dyadic units. -/
theorem no_low_complexity_tight_span {t base W s : Nat} {starts : List Nat}
    (nd : starts.Nodup) (odd : ∀ x ∈ starts, x % 2 = 1)
    (bound : ∀ x ∈ starts, base ≤ x ∧ x ≤ base+W)
    (lower : ∀ u ∈ windowClasses t starts, s ≤ u.1)
    (tight : W < 2^(s+1)) :
    ¬ (windowClasses t starts).length < starts.length := by
  have h := factor_complexity_span t base W starts nd odd bound
  have unit := List.map_congr_left (l := windowClasses t starts)
    (g := fun _ => 1) (f := fun u => 1 + W / 2^(u.1+1)) (by
      intro u hu
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ (lower u hu))
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le tight pow), Nat.add_zero])
  rw [unit, List.map_const', List.sum_replicate_nat, Nat.mul_one] at h
  omega

/-- All odd states in a displayed raw period, in temporal order. -/
def oddPhases (period start : Nat) : List Nat :=
  ((List.range period).map (fun j => Collatz.iter j start)).filter (fun x => x % 2 == 1)

private theorem phases_count (period start : Nat) :
    (oddPhases period start).length = (offsets period start).length := by
  induction period generalizing start with
  | zero => simp [oddPhases, offsets]
  | succ period ih =>
    have tail := ih (Collatz.step start)
    unfold oddPhases at tail ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons]
    by_cases even : start % 2 = 0
    · simpa [Collatz.iter, Function.comp_def, even, offsets] using tail
    · have odd : start % 2 = 1 := by omega
      simpa [Collatz.iter, Function.comp_def, odd, offsets] using congrArg Nat.succ tail

private theorem phases_distinct {period n : Nat} (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n) :
    (oddPhases period n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ hj lt equal
  have bound := List.mem_range.mp hj
  have same := congrArg (Collatz.iter (period-j)) equal
  change Collatz.iter (period-j) (Collatz.iter i n) =
    Collatz.iter (period-j) (Collatz.iter j n) at same
  rw [← rigidity_iter_add, ← rigidity_iter_add,
    show j + (period-j) = period by omega, closed] at same
  exact primitive (i+(period-j)) (by omega) (by omega) same

/-- The left side is exactly the number of odd steps of the frozen raw cycle.
A least positive return makes its odd starts pairwise distinct. -/
theorem primitive_cycle_factor_complexity {period n : Nat} (t base W : Nat)
    (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (bound : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) :
    (offsets period n).length ≤
      ((windowClasses t (oddPhases period n)).map (fun u => 1 + W / 2^(u.1+1))).sum := by
  rw [← phases_count]
  exact factor_complexity_span t base W _ (phases_distinct closed primitive)
    (fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2) bound

/-- `debt` is measured in units of a halving divided by `k`. For phase
discrepancies `k*A_i-i*S` of oscillation at most `debt`, every length-`t`
factor obeys the displayed one-sided bound by prefix subtraction. The exponent
uses the ceiling of `(t*S-debt)/k`, truncated at zero. -/
theorem discrepancy_cycle_exclusion {period n k S t base W debt : Nat}
    (hk : 0 < k) (kCount : (offsets period n).length = k) (sCount : halves period n = S)
    (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (bound : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W)
    (deficit : ∀ u ∈ windowClasses t (oddPhases period n), t * S ≤ u.1*k + debt)
    (tight : W < 2^(((t*S - debt + k - 1)/k)+1)) :
    ¬ (windowClasses t (oddPhases period n)).length < k := by
  subst S
  rw [← kCount, ← phases_count]
  apply no_low_complexity_tight_span (phases_distinct closed primitive)
    (fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2) bound (s := _) ?_ tight
  intro u hu
  apply (Nat.div_le_iff_le_mul hk).2
  have h := deficit u hu
  omega

/-- A shared past word forces ternary spacing at its endpoints. -/
theorem same_past_spacing {r a b : Nat}
    (halving : halves r a = halves r b) (word : offsets r a = offsets r b) :
    3 ^ (offsets r a).length ∣ Collatz.iter r b - Collatz.iter r a := by
  have ha := trajectory_equation r a
  have hb := trajectory_equation r b
  rw [← halving, ← word] at hb
  have diff : (Collatz.iter r b - Collatz.iter r a) * 2^(halves r a) =
      (b-a) * 3^(offsets r a).length := by
    rw [Nat.sub_mul, Nat.sub_mul, hb, ha]
    omega
  apply (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_right
  rw [diff]
  exact Nat.dvd_mul_left _ _

/-- A common past with `h` odd steps and a common future with `s` halvings
give the product modulus `2^(s+1) * 3^h` at their common cut. -/
theorem two_sided_spacing {r f a b x y : Nat}
    (pastA : Collatz.iter r a = x) (pastB : Collatz.iter r b = y)
    (pastHalves : halves r a = halves r b) (pastWord : offsets r a = offsets r b)
    (order : x ≤ y) (futureHalves : halves f y = halves f x)
    (futureWord : offsets f y = offsets f x)
    (endParity : Collatz.iter f y % 2 = Collatz.iter f x % 2) :
    2^(halves f x + 1) * 3^(offsets r a).length ∣ y-x := by
  have back := same_past_spacing pastHalves pastWord
  rw [pastA, pastB] at back
  exact (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    (same_word_spacing order futureHalves futureWord endParity) back

/-- Distinct past/future classes at odd middle points. -/
def twoSidedClasses (h t : Nat) (past : Nat → Nat) (starts : List Nat) :=
  (starts.map (fun x => (oddWindow h (past x), oddWindow t x))).eraseDups

/-- The two-sided packing sum counts middle points. `past x` is their actual
`h`-jump predecessor, as certified by the raw iterate in `connect`. -/
theorem two_sided_factor_complexity (h t base W : Nat) (past : Nat → Nat)
    (starts : List Nat) (nd : starts.Nodup)
    (odd : ∀ x ∈ starts, x % 2 = 1) (pastOdd : ∀ x ∈ starts, past x % 2 = 1)
    (connect : ∀ x ∈ starts, Collatz.iter (oddWindowTime h (past x)) (past x) = x)
    (bound : ∀ x ∈ starts, base ≤ x ∧ x ≤ base+W) :
    starts.length ≤ ((twoSidedClasses h t past starts).map
      (fun u => 1 + W / (2^(u.2.1+1) * 3^h))).sum := by
  apply packing_of_separation starts (fun x => (oddWindow h (past x), oddWindow t x))
    (fun u => 2^(u.2.1+1) * 3^h) base W nd bound
    (fun _ => Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
  intro x hx y hy lt equal
  obtain ⟨pSame,fSame⟩ := Prod.mk.inj equal
  obtain ⟨ptime,ps,pw⟩ := decode_window (pastOdd x hx) (pastOdd y hy) pSame
  obtain ⟨ftime,fs,fw⟩ := decode_window (odd x hx) (odd y hy) fSame
  have cy := connect y hy
  rw [← ptime] at cy
  have pc := (odd_window_spec h (past x) (pastOdd x hx)).2
  have ey := (odd_window_spec t y (odd y hy)).1
  rw [← ftime] at ey
  have dvd := two_sided_spacing (connect x hx) cy ps pw (Nat.le_of_lt lt)
    fs.symm fw.symm (ey.trans (odd_window_spec t x (odd x hx)).1.symm)
  rw [pc] at dvd
  exact Nat.le_of_dvd (by omega) dvd

/-! ### Optimal internal cut for each factor -/

private theorem window_time_add (h t n : Nat) :
    oddWindowTime (h+t) n = oddWindowTime h n +
      oddWindowTime t (Collatz.iter (oddWindowTime h n) n) := by
  induction h generalizing n with
  | zero => simp [oddWindowTime,Collatz.iter]
  | succ h ih =>
    rw [Nat.succ_add]
    let a := 1 + peelTime (3*n+1)
    let y := Collatz.iter a n
    change a + oddWindowTime (h+t) y = (a+oddWindowTime h y) +
      oddWindowTime t (Collatz.iter (a+oddWindowTime h y) n)
    rw [ih, rigidity_iter_add]
    exact (Nat.add_assoc _ _ _).symm

private theorem halves_append (r s n : Nat) :
    halves (r+s) n = halves r n + halves s (Collatz.iter r n) := by
  induction r generalizing n with
  | zero => simp [halves, Collatz.iter]
  | succ r ih =>
    have tail := ih (Collatz.step n)
    by_cases h : n%2 = 0 <;>
      simp only [Nat.succ_add, halves, h, ite_true, ite_false, Collatz.iter] <;> omega

private theorem offsets_append (r s n : Nat) :
    offsets (r+s) n = offsets r n ++
      (offsets s (Collatz.iter r n)).map (· + halves r n) := by
  induction r generalizing n with
  | zero => simp [Collatz.iter, offsets, halves]
  | succ r ih =>
    have tail := ih (Collatz.step n)
    by_cases h : n%2 = 0 <;>
      simp [Nat.succ_add, offsets, halves, h, Collatz.iter, tail,
        List.map_map, Function.comp_def, Nat.add_assoc]

/-- The cumulative halving count at cut `h`. The terminal cut takes the full sum. -/
def cutHalves (u : Nat × List Nat) (h : Nat) : Nat :=
  u.2[h]?.getD u.1

private theorem cut_matches_clock (t h x : Nat) (odd : x%2 = 1) (le : h ≤ t) :
    cutHalves (oddWindow t x) h = halves (oddWindowTime h x) x ∧
      halves (oddWindowTime h x) x ≤ (oddWindow t x).1 := by
  have cx := (odd_window_spec h x odd).2
  by_cases eq : h = t
  · subst t
    simp [cutHalves, oddWindow, List.getElem?_eq_none (Nat.le_of_eq cx)]
  · let r := oddWindowTime h x
    let y := Collatz.iter r x
    let s := oddWindowTime (t-h) y
    have time : oddWindowTime t x = r+s := by
      simpa only [r,y,s, Nat.add_sub_of_le le] using window_time_add h (t-h) x
    have oy : y%2=1 := (odd_window_spec h x odd).1
    have nonempty : 0 < s := by
      have c := (odd_window_spec (t-h) y oy).2
      have q := step_count s y
      change (offsets s y).length = t-h at c
      omega
    have head : (offsets s y)[0]? = some 0 := by
      cases hs : s with
      | zero => omega
      | succ z => simp [offsets,oy]
    have count : (offsets r x).length = h := cx
    change (offsets (oddWindowTime t x) x)[h]?.getD _ = _ ∧
      halves r x ≤ halves (oddWindowTime t x) x
    rw [time, offsets_append, halves_append, List.getElem?_append_right (Nat.le_of_eq count),
      count, Nat.sub_self, List.getElem?_map]
    change ((offsets s y)[0]?.map (· + halves r x)).getD _ = _ ∧ _
    simp [head,r]

private theorem shift_raw_word (r n m : Nat) :
    Collatz.iter r (n + 2^(halves r n+1)*m) =
      Collatz.iter r n + 2 * 3^(offsets r n).length * m := by
  induction r generalizing n m with
  | zero => simp [Collatz.iter, halves, offsets]
  | succ r ih =>
    by_cases even : n%2 = 0
    · let b := 2^(halves r (Collatz.step n)+1)
      have start : n + 2^(halves (r+1) n+1)*m = n + 2*(b*m) := by
        simp [halves, even, b]
        grind
      have shifted : Collatz.step (n+2*(b*m)) = Collatz.step n + b*m := by
        simp [Collatz.step, Nat.add_mul_mod_self_left, Nat.add_mul_div_left, even]
      rw [start]
      simp only [Collatz.iter, shifted, offsets, even, ite_true, List.length_map]
      exact ih (Collatz.step n) m
    · let b := 2^(halves r (Collatz.step n)+1)
      have shiftParity : (n+b*m)%2 = n%2 := by
        have e : b*m = 2 * (2^(halves r (Collatz.step n))*m) := by
          simp [b, Nat.pow_succ']; ac_rfl
        rw [e, Nat.add_mul_mod_self_left]
      have shifted : Collatz.step (n+b*m) = Collatz.step n + b*(3*m) := by
        simp only [Collatz.step, shiftParity, even, ite_false]
        grind
      simp only [halves, even, ite_false, Collatz.iter, offsets, List.length_cons]
      change Collatz.iter r (Collatz.step (n+b*m)) = _
      rw [shifted]
      have tail := ih (Collatz.step n) (3*m)
      change Collatz.iter r (Collatz.step n+b*(3*m)) = _ at tail
      rw [tail, Nat.pow_succ]
      ac_rfl

/-- Spacing at an internal odd-state cut of a complete gap word. -/
def cutModulus (u : Nat × List Nat) (h : Nat) : Nat :=
  2^(u.1 - cutHalves u h + 1) * 3^h

private def bestThrough (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let old := bestThrough f j
    if f old ≤ f (j+1) then j+1 else old

private theorem best_spec (f : Nat → Nat) (j : Nat) :
    bestThrough f j ≤ j ∧ ∀ h ≤ j, f h ≤ f (bestThrough f j) := by
  induction j with
  | zero => simp [bestThrough]
  | succ j ih =>
    rw [bestThrough]
    split
    · next larger =>
      exact ⟨by omega, fun h hh => by
        by_cases eq : h = j+1
        · simp [eq]
        · exact Nat.le_trans (ih.2 h (by omega)) larger⟩
    · next smaller =>
      exact ⟨by omega, fun h hh => by
        by_cases eq : h = j+1
        · rw [eq]; omega
        · exact ih.2 h (by omega)⟩

/-- The cut attaining the largest spacing, chosen independently for every factor. -/
def bestCut (u : Nat × List Nat) : Nat := bestThrough (cutModulus u) u.2.length

/-- The denominator in the improved packing bound is the largest of all cut moduli. -/
theorem best_cut_spec (u : Nat × List Nat) :
    bestCut u ≤ u.2.length ∧ ∀ h ≤ u.2.length,
      cutModulus u h ≤ cutModulus u (bestCut u) := best_spec _ _

private theorem split_coordinate_spacing {t h x y : Nat} (le : h ≤ t)
    (ox : x%2 = 1) (oy : y%2 = 1) (lt : x < y) (same : oddWindow t x = oddWindow t y) :
    cutModulus (oddWindow t x) h ≤
      Collatz.iter (oddWindowTime h y) y - Collatz.iter (oddWindowTime h x) x := by
  let u := oddWindow t x
  obtain ⟨cx, bound⟩ := cut_matches_clock t h x ox le
  obtain ⟨cy, _⟩ := cut_matches_clock t h y oy le
  rw [← same] at cy
  have count := (odd_window_spec h x ox).2
  have countY := (odd_window_spec h y oy).2
  have rx := step_count (oddWindowTime h x) x
  have ry := step_count (oddWindowTime h y) y
  have time : oddWindowTime h y = oddWindowTime h x := by omega
  obtain ⟨fullTime,hs,hw⟩ := decode_window ox oy same
  have ep := (odd_window_spec t y oy).1
  rw [← fullTime] at ep
  obtain ⟨m,hm⟩ := same_word_spacing (Nat.le_of_lt lt) hs.symm hw.symm
    (ep.trans (odd_window_spec t x ox).1.symm)
  change y-x = 2^(u.1+1)*m at hm
  have positive : 0 < m := by
    cases m with
    | zero => simp only [Nat.mul_zero] at hm; omega
    | succ m => omega
  let r := oddWindowTime h x
  let s := halves r x
  change s ≤ u.1 at bound
  have pow : 2^(u.1+1) = 2^(s+1)*2^(u.1-s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have start : y = x + 2^(s+1)*(2^(u.1-s)*m) := by
    rw [pow, Nat.mul_assoc] at hm
    omega
  have shift := shift_raw_word r x (2^(u.1-s)*m)
  change Collatz.iter r (x+2^(s+1)*(2^(u.1-s)*m)) = _ at shift
  rw [← start, count] at shift
  have scale : 2 * 3^h * (2^(u.1-s)*m) = cutModulus u h * m := by
    change 2 * 3^h * (2^(u.1-s)*m) = 2^(u.1-cutHalves u h+1)*3^h*m
    change cutHalves u h = s at cx
    rw [cx, Nat.pow_succ]
    ac_rfl
  rw [scale] at shift
  rw [time]
  change cutModulus u h ≤ Collatz.iter r y - Collatz.iter r x
  rw [shift, Nat.add_sub_cancel_left]
  exact Nat.le_mul_of_pos_right _ positive

private theorem periodic_phase_mem {period n x f : Nat} (positive : 0 < period)
    (closed : Collatz.iter period n = n) (phase : x ∈ oddPhases period n)
    (odd : Collatz.iter f x % 2 = 1) : Collatz.iter f x ∈ oddPhases period n := by
  obtain ⟨ix,_⟩ := List.mem_filter.mp phase
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ix
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(j+f)%period, List.mem_range.mpr (Nat.mod_lt _ positive), ?_⟩,
    beq_iff_eq.mpr odd⟩
  have multiple (m : Nat) : Collatz.iter (period*m) n = n := by
    induction m with
    | zero => simp [Collatz.iter]
    | succ m ih => rw [Nat.mul_succ, rigidity_iter_add, ih, closed]
  rw [← rigidity_iter_add]
  let v := j+f
  change Collatz.iter (v%period) n = Collatz.iter v n
  calc
    _ = Collatz.iter (period*(v/period) + v%period) n := by rw [rigidity_iter_add, multiple]
    _ = _ := by rw [Nat.div_add_mod]

/-- Packing with the best internal cut selected separately for each full factor.
All cut states lie back in the same odd cycle interval, even across the period boundary. -/
theorem optimal_split_factor_complexity {period n : Nat} (t base W : Nat)
    (positive : 0 < period) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (bound : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) :
    (offsets period n).length ≤ ((windowClasses t (oddPhases period n)).map
      (fun u => 1 + W / cutModulus u (bestCut u))).sum := by
  let cut x := bestCut (oddWindow t x)
  let coord x := Collatz.iter (oddWindowTime (cut x) x) x
  have odd {x : Nat} (hx : x ∈ oddPhases period n) : x%2=1 :=
    beq_iff_eq.mp (List.mem_filter.mp hx).2
  rw [← phases_count]
  apply packing_by_coordinate _ coord (oddWindow t) (fun u => cutModulus u (bestCut u))
    base W (phases_distinct closed primitive)
  · intro x hx
    exact bound _ (periodic_phase_mem positive closed hx ((odd_window_spec _ x (odd hx)).1))
  · exact fun u => Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  · intro x hx y hy lt same
    have le := (best_cut_spec (oddWindow t x)).1
    change cut x ≤ (offsets (oddWindowTime t x) x).length at le
    rw [(odd_window_spec t x (odd hx)).2] at le
    have cutEq : cut y = cut x := congrArg bestCut same.symm
    dsimp only [coord]
    rw [cutEq]
    exact split_coordinate_spacing le (odd hx) (odd hy) lt same

/-! ### Uniform endpoint multiplicity -/

private theorem sum_map_bounded {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (bound : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have front := bound x (List.mem_cons_self ..)
    have tail := ih fun y hy => bound y (List.mem_cons_of_mem x hy)
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add front tail

private theorem terminal_modulus (u : Nat × List Nat) :
    cutModulus u u.2.length = 2 * 3^u.2.length := by
  simp [cutModulus, cutHalves]

/-- Uniform occupancy bound obtained by cutting at the final odd point. Every
realized `t`-word has spacing at least `2 * 3^t` there, regardless of its
halving total or any intermediate swing. -/
theorem uniform_endpoint_packing {period n : Nat} (t base W : Nat)
    (positive : 0 < period) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (bound : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) :
    (offsets period n).length ≤ (windowClasses t (oddPhases period n)).length *
      (1 + W / (2 * 3^t)) := by
  apply Nat.le_trans (optimal_split_factor_complexity t base W positive closed primitive bound)
  apply sum_map_bounded
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hu)
  have odd := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have count : (oddWindow t x).2.length = t := (odd_window_spec t x odd).2
  have lower := (best_cut_spec (oddWindow t x)).2 _ (Nat.le_refl _)
  rw [terminal_modulus, count] at lower
  exact Nat.add_le_add_left (Nat.div_le_div_left lower
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) 1

/-- A particular factor occurs at most once per available slot of width `2*3^t`.
The theorem also applies to distinct odd starts on different orbits when their
`t`-jump endpoints share an interval of width `W`. -/
theorem endpoint_factor_multiplicity {t base W : Nat} (starts : List Nat)
    (nd : starts.Nodup) (odd : ∀ x ∈ starts, x%2 = 1) (u : Nat × List Nat)
    (same : ∀ x ∈ starts, oddWindow t x = u)
    (bound : ∀ x ∈ starts, base ≤ Collatz.iter (oddWindowTime t x) x ∧
      Collatz.iter (oddWindowTime t x) x ≤ base+W) :
    starts.length ≤ 1 + W / (2 * 3^t) := by
  let coord x := Collatz.iter (oddWindowTime t x) x
  have pack := packing_by_coordinate starts coord (fun _ => ()) (fun _ => 2 * 3^t)
    base W nd bound (fun _ => Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by
      intro x hx y hy lt _
      have sep := split_coordinate_spacing (Nat.le_refl t) (odd x hx) (odd y hy) lt
        ((same x hx).trans (same y hy).symm)
      have count : (oddWindow t x).2.length = t := (odd_window_spec t x (odd x hx)).2
      have term := terminal_modulus (oddWindow t x)
      rw [count] at term
      rwa [term] at sep)
  cases starts with
  | nil => simp
  | cons x xs =>
    have erase : xs.filter (fun _ => false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      simp
    simpa [List.eraseDups_cons, List.filter_map, erase] using pack

/-! ### Anchored discrepancy over one period -/

/-- Signed cumulative halving discrepancy at odd phase `i`, scaled by the
number `k` of odd steps per period. -/
def scaledDiscrepancy (n k S i : Nat) : Int :=
  (k : Int) * ((oddWindow i n).1 : Int) - (i : Int) * (S : Int)

private theorem halves_clock_add (i j n : Nat) :
    (oddWindow (i+j) n).1 = (oddWindow i n).1 +
      (oddWindow j (Collatz.iter (oddWindowTime i n) n)).1 := by
  simp only [oddWindow, window_time_add, halves_append]

private theorem strict_odd_count {a b n : Nat} (lt : a < b) (odd : Collatz.iter a n % 2 = 1) :
    (offsets a n).length < (offsets b n).length := by
  let d := b-a
  have splitB : b = a+d := by dsimp [d]; omega
  have pos : 0 < d := by dsimp [d]; omega
  have count : 0 < (offsets d (Collatz.iter a n)).length := by
    cases hd : d with
    | zero => omega
    | succ d => simp [offsets,odd]
  rw [splitB, odd_count_add]
  omega

private theorem phase_clock {n raw i : Nat} (odd : n%2 = 1)
    (atOdd : Collatz.iter raw n % 2 = 1) (count : (offsets raw n).length = i) :
    oddWindowTime i n = raw := by
  obtain ⟨endOdd,clockCount⟩ := odd_window_spec i n odd
  by_cases first : raw < oddWindowTime i n
  · have := strict_odd_count first atOdd
    omega
  · by_cases second : oddWindowTime i n < raw
    · have := strict_odd_count second endOdd
      omega
    · omega

/-- Given the oscillation of a single anchored discrepancy period, every actual
cyclic window obeys the sharp one-sided deficit bound, including windows
longer than one full period. -/
theorem anchored_discrepancy_bound {n period k S debt : Nat} (odd : n%2 = 1)
    (closed : Collatz.iter period n = n) (hk : 0 < k)
    (count : (offsets period n).length = k) (halving : halves period n = S)
    (lo : Int) (osc : ∀ i < k, lo ≤ scaledDiscrepancy n k S i ∧
      scaledDiscrepancy n k S i ≤ lo + (debt : Int)) (t : Nat) :
    ∀ u ∈ windowClasses t (oddPhases period n), t * S ≤ u.1*k + debt := by
  have full := phase_clock odd (show Collatz.iter period n%2=1 by rw [closed, odd]) count
  have base : (oddWindow k n).1 = S := by simp [oddWindow,full,halving]
  have per (i : Nat) : scaledDiscrepancy n k S (k+i) = scaledDiscrepancy n k S i := by
    simp only [scaledDiscrepancy, halves_clock_add, base, full, closed,
      Int.natCast_add, Int.mul_add, Int.add_mul]
    omega
  have all (i : Nat) : lo ≤ scaledDiscrepancy n k S i ∧
      scaledDiscrepancy n k S i ≤ lo + (debt : Int) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases small : i < k
      · exact osc i small
      · have prev := ih (i-k) (by omega)
        have shift := per (i-k)
        rw [show k+(i-k) = i by omega] at shift
        rwa [shift]
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hu)
  obtain ⟨phase, oddPhase⟩ := List.mem_filter.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp phase
  let i := (offsets j n).length
  have time : oddWindowTime i n = j := phase_clock odd (beq_iff_eq.mp oddPhase) rfl
  have lower := (all (i+t)).1
  have upper := (all i).2
  simp only [scaledDiscrepancy, halves_clock_add, time, Int.natCast_add,
    Int.add_mul, Int.mul_add] at lower upper
  change t*S ≤ (oddWindow t (Collatz.iter j n)).1 * k + debt
  rw [Nat.mul_comm _ k]
  omega

/-- Bounded anchored discrepancy, tight span, and fewer factors than odd phases
are incompatible for a primitive raw cycle based at an odd point. -/
theorem anchored_discrepancy_exclusion {period n k S t base W debt : Nat}
    (odd : n%2 = 1) (hk : 0 < k) (count : (offsets period n).length = k)
    (halving : halves period n = S) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (bound : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W)
    (lo : Int) (osc : ∀ i < k, lo ≤ scaledDiscrepancy n k S i ∧
      scaledDiscrepancy n k S i ≤ lo + (debt : Int))
    (tight : W < 2^(((t*S - debt + k - 1)/k)+1)) :
    ¬ (windowClasses t (oddPhases period n)).length < k :=
  discrepancy_cycle_exclusion hk count halving closed primitive bound
    (anchored_discrepancy_bound odd closed hk count halving lo osc t) tight

/-! ### Conservation of window halving totals -/

private theorem odd_phases_append (a b n : Nat) :
    oddPhases (a+b) n = oddPhases a n ++ oddPhases b (Collatz.iter a n) := by
  simp [oddPhases, List.range_add, List.map_append, List.filter_append,
    List.map_map, Function.comp_def, rigidity_iter_add]

private theorem one_jump_phase (n : Nat) (odd : n%2 = 1) :
    oddPhases (oddWindowTime 1 n) n = [n] := by
  have count := (odd_window_spec 1 n odd).2
  have elapsed := step_count (oddWindowTime 1 n) n
  have positive : 0 < oddWindowTime 1 n := by omega
  have length := (phases_count (oddWindowTime 1 n) n).trans count
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp length
  have mem : n ∈ oddPhases (oddWindowTime 1 n) n := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩,beq_iff_eq.mpr odd⟩
  rw [hx] at mem ⊢
  exact congrArg (fun y => [y]) (List.mem_singleton.mp mem).symm

private theorem phases_clock_list (k n : Nat) (odd : n%2 = 1) :
    oddPhases (oddWindowTime k n) n =
      (List.range k).map (fun i => Collatz.iter (oddWindowTime i n) n) := by
  induction k with
  | zero => simp [oddPhases, oddWindowTime]
  | succ k ih =>
    rw [window_time_add k 1 n, odd_phases_append, ih,
      one_jump_phase _ (odd_window_spec k n odd).1, List.range_succ, List.map_append]
    rfl

private theorem shift_range_sum (f : Nat → Nat) (k t : Nat) :
    ((List.range k).map (fun i => f (i+t+1))).sum + f t =
      ((List.range k).map (fun i => f (i+t))).sum + f (k+t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.succ_add, Nat.succ_eq_add_one]
    omega

private theorem range_sum_pair (k : Nat) (f g : Nat → Nat) :
    ((List.range k).map (fun i => f i + g i)).sum =
      ((List.range k).map f).sum + ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    omega

/-- Cyclic conservation of halving counts: summing all length-`t` odd windows,
with multiplicities, counts every halving of the period exactly `t` times.
This holds even for repeated displayed periods and for `t` larger than the period. -/
theorem cyclic_window_halves_sum {period n : Nat} (odd : n%2 = 1)
    (closed : Collatz.iter period n = n) (t : Nat) :
    ((oddPhases period n).map (fun x => (oddWindow t x).1)).sum = t * halves period n := by
  let k := (offsets period n).length
  let A (i : Nat) := (oddWindow i n).1
  let x (i : Nat) := Collatz.iter (oddWindowTime i n) n
  have ret : oddWindowTime k n = period :=
    phase_clock odd (by rw [closed, odd]) rfl
  have cycleShift (i : Nat) : A (k+i) = halves period n + A i := by
    change (oddWindow (k+i) n).1 = halves period n + (oddWindow i n).1
    rw [halves_clock_add, ret, closed]
    change halves (oddWindowTime k n) n + _ = _
    rw [ret]
  have total (j : Nat) : ((List.range k).map (fun i => A (i+j))).sum =
      ((List.range k).map A).sum + j * halves period n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have next := shift_range_sum A k j
      rw [cycleShift j, ih] at next
      rw [Nat.succ_mul]
      change ((List.range k).map (fun i => A (i+j+1))).sum = _
      omega
  have phaseList := phases_clock_list k n odd
  rw [ret] at phaseList
  rw [phaseList, List.map_map]
  have terms : (List.range k).map (fun i => A (i+t)) =
      (List.range k).map (fun i => A i + (oddWindow t (x i)).1) :=
    List.map_congr_left (fun i _ => halves_clock_add i t n)
  have last := total t
  rw [terms, range_sum_pair] at last
  change ((List.range k).map (fun i => (oddWindow t (x i)).1)).sum = t * halves period n
  omega

/-! ### Finite geometric weights for distinct gap words -/

private abbrev WindowKey := Nat × List Nat

private def markedKey (u : WindowKey) : WindowKey := (u.1+1, u.2++[u.1])
private def unmarkedKey (u : WindowKey) : WindowKey := (u.1+1,u.2)

/-- Build the stopping tree backwards from the last halving. At t=0, the
zero-offset success has been reached and the remaining coordinates are free. -/
private def kraftTree : Nat → Nat → List WindowKey
  | _, 0 => [(0,[])]
  | 0, _+1 => []
  | L+1, t+1 => (kraftTree L t).map markedKey ++ (kraftTree L (t+1)).map unmarkedKey

private theorem tree_size {L t : Nat} {u : WindowKey} (h : u ∈ kraftTree L t) : t ≤ u.1 := by
  induction L generalizing t u with
  | zero => cases t <;> simp_all [kraftTree]
  | succ L ih =>
    cases t with
    | zero => omega
    | succ t =>
      simp only [kraftTree, List.mem_append, List.mem_map] at h
      rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · exact Nat.succ_le_succ (ih hv)
      · exact Nat.le_succ_of_le (ih hv)

private theorem tree_covers (L t s : Nat) (xs : List Nat) (cap : s ≤ L)
    (len : xs.length = t) (head : xs.head?.getD s = 0)
    (inc : xs.Pairwise (· < ·)) (inside : ∀ j ∈ xs, j < s) :
    (s,xs) ∈ kraftTree L t := by
  induction L generalizing t s xs with
  | zero =>
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a _ => have := inside a (by simp); omega
    subst xs
    have zs : s = 0 := by omega
    have zt : t = 0 := by simpa using len.symm
    simp [zs,zt,kraftTree]
  | succ L ih =>
    cases t with
    | zero =>
      have empty : xs = [] := List.length_eq_zero_iff.mp len
      subst xs
      simp_all [kraftTree]
    | succ t =>
      have ne : xs ≠ [] := by intro h; simp [h] at len
      obtain ⟨ys,j,ex⟩ : ∃ ys j, xs = ys++[j] :=
        ⟨xs.dropLast, xs.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
      subst xs
      have js := inside j (by simp)
      obtain ⟨inc',_,before⟩ := List.pairwise_append.mp inc
      have ly : ys.length = t := by simpa using len
      have small (v : Nat) (hv : v ∈ ys) : v < j := before v hv j (by simp)
      simp only [kraftTree, List.mem_append, List.mem_map]
      by_cases hit : j+1 = s
      · left
        have hd : ys.head?.getD j = 0 := by cases ys <;> simpa using head
        exact ⟨(j,ys), ih t j ys (by omega) ly hd inc' small, by simp [markedKey,hit]⟩
      · right
        have hd : (ys++[j]).head?.getD (s-1) = 0 := by cases ys <;> simpa using head
        have low (v : Nat) (hv : v ∈ ys ++ [j]) : v < s-1 := by
          rcases List.mem_append.mp hv with hy | hj
          · have := small v hy; omega
          · simp at hj; omega
        exact ⟨(s-1,ys++[j]), ih (t+1) (s-1) _ (by omega) len hd inc low,
          by simp only [unmarkedKey, Prod.mk.injEq, and_true]; omega⟩

private def kraftMass (P Q L t : Nat) (u : WindowKey) : Nat :=
  P^t * (Q-P)^(u.1-t) * Q^(L-u.1)

private theorem kraft_map_scale {α : Type} (f g : α → Nat) (p : Nat)
    (xs : List α) (eq : ∀ x ∈ xs, f x = p*g x) :
    (xs.map f).sum = p*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [eq _ (by simp), ih (by intro y hy; exact eq y (by simp [hy])), Nat.mul_add]

private theorem kraft_tree_sum (P Q L t : Nat) (pq : P ≤ Q) :
    ((kraftTree L t).map (kraftMass P Q L t)).sum ≤ Q^L := by
  induction L generalizing t with
  | zero => cases t <;> simp [kraftTree,kraftMass]
  | succ L ih =>
    cases t with
    | zero => simp [kraftTree,kraftMass]
    | succ t =>
      simp only [kraftTree,List.map_append,List.map_map,List.sum_append]
      rw [kraft_map_scale (kraftMass P Q (L+1) (t+1) ∘ markedKey) (kraftMass P Q L t) P (kraftTree L t) (by
        intro u _
        simp [kraftMass,markedKey,Nat.pow_succ]
        ac_rfl)]
      rw [kraft_map_scale (kraftMass P Q (L+1) (t+1) ∘ unmarkedKey) (kraftMass P Q L (t+1)) (Q-P) (kraftTree L (t+1)) (by
        intro u hu
        have sz := tree_size hu
        have e : u.1+1-(t+1) = (u.1-(t+1))+1 := by omega
        simp only [Function.comp_apply,kraftMass,unmarkedKey,e,Nat.pow_succ (Q-P),
          Nat.add_sub_add_right]
        ac_rfl)]
      have i₁ := Nat.mul_le_mul_left P (ih t)
      have i₂ := Nat.mul_le_mul_left (Q-P) (ih (t+1))
      have eq : P*Q^L + (Q-P)*Q^L = Q^(L+1) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le pq, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem weighted_subset {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat)
    (xs ys : List α) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ha : a ∈ ys := sub (by simp)
    have incl : xs ⊆ ys.erase a := by
      intro x hx
      have ne : x ≠ a := fun eq => fresh (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    have bound := ih (ys.erase a) tail incl
    have per := ((List.perm_cons_erase ha).map w).sum_nat
    simp only [List.map_cons,List.sum_cons] at per ⊢
    omega

private theorem kraft_dedup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_, kraft_dedup _⟩
    intro h
    have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at this
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) xs
  simp; omega

/-- Integer Kraft inequality for the actual deduplicated window classes.
`P/Q` is the geometric gap success probability and `Q^L` is the common
denominator after padding the reverse stopping tree to depth `L`. -/
theorem window_necklace_kraft {t L P Q : Nat} (pq : P ≤ Q) (starts : List Nat)
    (odd : ∀ n ∈ starts, n%2 = 1) (cap : ∀ u ∈ windowClasses t starts, u.1 ≤ L) :
    ((windowClasses t starts).map (fun u => P^t * (Q-P)^(u.1-t) * Q^(L-u.1))).sum ≤ Q^L := by
  apply Nat.le_trans (weighted_subset (kraftMass P Q L t) _ (kraftTree L t)
    (kraft_dedup _) ?_) (kraft_tree_sum P Q L t pq)
  intro u hu
  have limit := cap u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hu)
  let r := oddWindowTime t x
  have spec := odd_window_spec t x (odd x hx)
  have endpoint : Collatz.iter r x % 2 = 1 := spec.1
  have hd : (offsets r x).head?.getD (halves r x) = 0 := by
    cases r with
    | zero => rfl
    | succ j => simp [offsets, odd x hx]
  have next := offsets_increasing (r+1) x
  rw [offsets_append] at next
  simp only [offsets,endpoint, Nat.reduceEqDiff, ite_false, List.map_cons, List.map_nil,
    Nat.zero_add] at next
  exact tree_covers L t _ _ limit spec.2 hd (offsets_increasing r x)
    (fun j hj => (List.pairwise_append.mp next).2.2 j hj _ (by simp [r]))

/-! ### Integer arithmetic–geometric mean inequality -/

private theorem sumBounds (xs : List Nat) (m : Nat) :
    ((∀ x ∈ xs, x ≤ m) → xs.sum ≤ xs.length*m) ∧
    ((∀ x ∈ xs, m ≤ x) → xs.length*m ≤ xs.sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    constructor
    · intro h
      have := ih.1 (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have := h x List.mem_cons_self
      omega
    · intro h
      have := ih.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have := h x List.mem_cons_self
      omega

private theorem smoothPair {a b m : Nat} (lo : a ≤ m) (hi : m ≤ b) :
    a*b ≤ m*(a+b-m) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hi
  have he : a+b-m = a+v := by omega
  rw [he, hv, hu]
  grind

private theorem integralMeanProduct {k m : Nat} (xs : List Nat)
    (len : xs.length = k) (total : xs.sum = k*m) : xs.prod ≤ m^k := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp len
    simp [this]
  | succ k ih =>
    obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at len : xs ≠ [])
    simp only [List.length_cons, Nat.succ.injEq] at len
    simp only [List.sum_cons, Nat.succ_mul] at total
    simp only [List.prod_cons, Nat.pow_succ]
    by_cases same : a = m
    · subst a
      have htail := ih tail len (by omega)
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left m htail
    have other : ∃ b ∈ tail, (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) := by
      apply Classical.byContradiction
      intro neg
      by_cases hl : a ≤ m
      · have bound := (sumBounds tail m).1 (fun b hb => Nat.le_of_not_ge
          (fun h => neg ⟨b,hb,Or.inl ⟨hl,h⟩⟩))
        rw [len] at bound
        omega
      · have bound := (sumBounds tail m).2 (fun b hb => Nat.le_of_not_ge
          (fun h => neg ⟨b,hb,Or.inr ⟨h,by omega⟩⟩))
        rw [len] at bound
        omega
    obtain ⟨b, hb, between⟩ := other
    have hl := (List.perm_cons_erase hb).length_eq
    have hs := (List.perm_cons_erase hb).sum_nat
    have hp := (List.perm_cons_erase hb).prod_nat
    have enough : m ≤ a+b := by rcases between with h | h <;> omega
    have hsum : (a+b-m) + (tail.erase b).sum = k*m := by simp only [List.sum_cons] at hs; omega
    have bound := ih ((a+b-m)::tail.erase b) (hl.symm.trans len) hsum
    have pair : a*b ≤ m*(a+b-m) := by
      rcases between with ⟨l,h⟩ | ⟨l,h⟩
      · exact smoothPair l h
      · simpa only [Nat.add_comm b a, Nat.mul_comm b a] using smoothPair l h
    rw [hp, List.prod_cons, ← Nat.mul_assoc]
    calc
      _ ≤ m*(a+b-m)*(tail.erase b).prod := Nat.mul_le_mul_right _ pair
      _ = m*(((a+b-m)::tail.erase b).prod) := by rw [List.prod_cons, Nat.mul_assoc]
      _ ≤ m*m^k := Nat.mul_le_mul_left _ bound
      _ = m^k*m := Nat.mul_comm _ _

private theorem scaledList (xs : List Nat) (k : Nat) :
    (xs.map (k*·)).sum = k*xs.sum ∧ (xs.map (k*·)).prod = k^xs.length*xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons, Nat.pow_succ, ih]
    grind

/-- AM–GM for every finite list of natural numbers, in denominator-free form. -/
theorem nat_list_amgm (xs : List Nat) : xs.length^xs.length * xs.prod ≤ xs.sum^xs.length := by
  have ⟨hs,hp⟩ := scaledList xs xs.length
  exact hp ▸ integralMeanProduct (m:=xs.sum) (xs.map (xs.length*·)) (by simp) hs

/-! ### Products of integer geometric weights -/

private theorem windowWeightProduct (xs : List Nat) (t L P Q : Nat) :
    (xs.map (fun x => P^t*(Q-P)^(x-t)*Q^(L-x))).prod =
      P^(t*xs.length) * (Q-P)^((xs.map (·-t)).sum) * Q^((xs.map (L-·)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
      Nat.pow_add, ih]
    ac_rfl

private theorem windowExponentSums {xs : List Nat} {t L : Nat}
    (range : ∀ x ∈ xs, t ≤ x ∧ x ≤ L) :
    (xs.map (·-t)).sum + t*xs.length = xs.sum ∧
      (xs.map (L-·)).sum + xs.sum = L*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := range x List.mem_cons_self
    have ⟨low,high⟩ := ih (fun y hy => range y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Clearing the Bernoulli cylinder weights and applying integer AM–GM to
the k windows gives a bound in the total S, without uniform window weights. -/
theorem window_weight_amgm {xs : List Nat} {k t S L P Q B : Nat}
    (len : xs.length = k) (range : ∀ x ∈ xs, t ≤ x ∧ x ≤ L)
    (total : xs.sum = t*S) (qpos : 0 < Q)
    (budget : (xs.map (fun x => P^t*(Q-P)^(x-t)*Q^(L-x))).sum ≤ B*Q^L) :
    k^k * (P^k*(Q-P)^(S-k))^t ≤ B^k * Q^(S*t) := by
  let gap := (xs.map (L-·)).sum
  obtain ⟨low,high⟩ := windowExponentSums range
  rw [len,total] at low high
  have lowExp : (xs.map (·-t)).sum = (S-k)*t := by
    rw [Nat.sub_mul, Nat.mul_comm S t, Nat.mul_comm k t]
    omega
  have highExp : L*k = S*t + gap := by
    change L*k = S*t + (xs.map (L-·)).sum
    rw [Nat.mul_comm S t]
    omega
  have gm := nat_list_amgm (xs.map (fun x => P^t*(Q-P)^(x-t)*Q^(L-x)))
  rw [List.length_map,len,windowWeightProduct,len,lowExp,Nat.mul_comm t k] at gm
  have ub := Nat.le_trans gm (Nat.pow_le_pow_left budget k)
  rw [Nat.mul_pow, ← Nat.pow_mul, highExp, Nat.pow_add Q] at ub
  apply Nat.le_of_mul_le_mul_right (c := Q^gap) _ (Nat.pow_pos qpos)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  simpa only [gap, Nat.mul_assoc] using ub

/-! ### Weighted sums over repeated factors -/

private theorem weight_sum_add {α : Type} (ys : List α) (f g : α → Nat) :
    (ys.map (fun y => f y + g y)).sum = (ys.map f).sum + (ys.map g).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih]; omega

private theorem weight_one_occurrence {α : Type} [DecidableEq α] (ys : List α)
    (x : α) (w : α → Nat) (hx : x ∈ ys) :
    w x ≤ (ys.map (fun y => if x = y then w y else 0)).sum := by
  induction ys with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y; simp
    · have ht := ih (List.mem_cons.mp hx |>.resolve_left eq)
      simp [eq, ht]

private theorem weight_count_sum {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (xs ys : List α)
    (w : α → Nat) (cover : xs ⊆ ys) :
    (xs.map w).sum ≤ (ys.map (fun y => xs.count y * w y)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have add := weight_one_occurrence ys x w (cover (by simp))
    have tail := ih (fun _ z => cover (List.mem_cons_of_mem _ z))
    have h (y : α) : (x :: xs).count y * w y =
        xs.count y * w y + (if x = y then w y else 0) := by
      by_cases eq : x = y <;> simp [eq, Nat.add_mul]
    simp only [List.map_cons, List.sum_cons, h, weight_sum_add]
    omega

private theorem weighted_multiplicity_bound {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (xs ys : List α)
    (w : α → Nat) (cap : Nat) (cover : xs ⊆ ys)
    (counts : ∀ y ∈ ys, xs.count y ≤ cap) :
    (xs.map w).sum ≤ cap * (ys.map w).sum := by
  apply Nat.le_trans (weight_count_sum xs ys w cover)
  clear cover
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have tail := ih (fun z hz => counts z (List.mem_cons_of_mem _ hz))
    have hd := Nat.mul_le_mul_right (w y) (counts y (by simp))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega


private theorem window_counts_le {n period t base W : Nat}
    (pos : 0 < period) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (interval : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) (u : Nat × List Nat) :
    ((oddPhases period n).map (oddWindow t)).count u ≤ 1 + W / (2*3^t) := by
  let phases := oddPhases period n
  let selected := phases.filter (fun x => oddWindow t x == u)
  have mem {x} (h : x ∈ selected) : x ∈ oddPhases period n := (List.mem_filter.mp h).1
  have odd (x) (h : x ∈ selected) : x%2=1 :=
    beq_iff_eq.mp (List.mem_filter.mp (mem h)).2
  have h := endpoint_factor_multiplicity selected
    ((phases_distinct closed primitive).filter _) odd u
    (fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2)
    (fun x hx => interval _ (periodic_phase_mem pos closed (mem hx)
      (odd_window_spec t x (odd x hx)).1))
  simpa [selected, phases, List.count_eq_length_filter, List.filter_map, Function.comp_def] using h

/-! ### The span–entropy inequality -/

private theorem raw_halving_count {r x : Nat} (last : Collatz.iter r x % 2 = 1) :
    (offsets r x).length + (if x%2=0 then 1 else 0) ≤ halves r x := by
  induction r generalizing x with
  | zero => simp [Collatz.iter] at last; simp [offsets, halves, last]
  | succ r ih =>
    have h := ih (x := Collatz.step x) last
    by_cases even : x%2=0
    · simp [offsets, halves, even]; omega
    · have neven : Collatz.step x % 2 = 0 := by simp [Collatz.step, even]; omega
      simpa [offsets, halves, even, neven] using h

private theorem entry_le_total {y : Nat} {xs : List Nat} (h : y ∈ xs) : y ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp; omega

/-- Exact entropy bound for a primitive odd-based raw cycle, at every rational choice P/Q.
Choosing P=k and Q=S gives the optimized geometric law without real logarithms. -/
theorem cycle_geometric_weight_bound {n period k S t base W P Q : Nat}
    (positive : 0 < period) (odd : n%2=1) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (count : (offsets period n).length = k) (halving : halves period n = S)
    (span : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W)
    (qpos : 0 < Q) (pq : P ≤ Q)
    :
    k^k * (P^k*(Q-P)^(S-k))^t ≤ (1 + W/(2*3^t))^k * Q^(S*t) := by
  let starts := oddPhases period n
  let labels := starts.map (oddWindow t)
  let totals := labels.map Prod.fst
  let L := t*S
  let weight (u : Nat × List Nat) := P^t*(Q-P)^(u.1-t)*Q^(L-u.1)
  have total : totals.sum = t*S := by
    simpa [totals, labels, starts, Function.comp_def, halving] using cyclic_window_halves_sum odd closed t
  have size : totals.length = k := by simp [totals, labels, starts, phases_count, count]
  have allOdd (x) (hx : x ∈ starts) : x%2=1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have cap (u) (hu : u ∈ windowClasses t starts) : u.1 ≤ L := by
    have mem := List.mem_eraseDups.mp hu
    change u.1 ≤ t*S
    rw [← total]
    exact entry_le_total (List.mem_map_of_mem (f:=Prod.fst) mem)
  have bud := weighted_multiplicity_bound labels (windowClasses t starts) weight
    (1+W/(2*3^t)) (fun _ h => List.mem_eraseDups.mpr h)
    (fun u _ => window_counts_le positive closed primitive span u)
  have kraft := window_necklace_kraft pq starts allOdd cap
  have sumBound := Nat.le_trans bud (Nat.mul_le_mul_left _ kraft)
  apply window_weight_amgm (xs:=totals) (L:=L) size _ total qpos
  · simpa only [totals, List.map_map, Function.comp_def, weight] using sumBound
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    have ⟨ep,len⟩ := odd_window_spec t x (allOdd x hx)
    have h := raw_halving_count ep
    exact ⟨by change t ≤ halves _ x; omega, cap _ (List.mem_eraseDups.mpr (List.mem_map_of_mem hx))⟩


/-- Optimized, logarithm-free span/entropy inequality on the actual odd phases. -/
theorem cycle_entropy_span {n period k S t base W : Nat}
    (positive : 0 < period) (odd : n%2=1) (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (hk : 0 < k) (count : (offsets period n).length = k) (halving : halves period n = S)
    (span : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) :
    k^k * (k^k*(S-k)^(S-k))^t ≤ (1 + W/(2*3^t))^k * S^(S*t) := by
  have h := raw_halving_count (r:=period) (x:=n) (by rw [closed, odd])
  exact cycle_geometric_weight_bound positive odd closed primitive count halving span
    (by omega) (by omega)

/-! ### Coprime balanced words -/

private theorem residue_inj {k S i j : Nat} (cop : Nat.Coprime k S) (hi : i < k)
    (hj : j < k) (eq : i * S % k = j * S % k) : i = j := by
  have ordered {a b : Nat} (hab : a < b) (hb : b < k)
      (h : b * S % k = a * S % k) : False := by
    have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    rw [← Nat.sub_mul] at dvd
    have := Nat.le_of_dvd (by omega : 0 < b - a) (cop.dvd_of_dvd_mul_right dvd)
    omega
  by_cases h : i < j
  · exact False.elim (ordered h hj eq.symm)
  · by_cases h' : j < i
    · exact False.elim (ordered h' hi eq)
    · omega

private theorem residue_onto {k S : Nat} (cop : Nat.Coprime k S)
    {r : Nat} (hr : r < k) : ∃ j < k, j * S % k = r := by
  let xs := (List.range k).map fun j => j * S % k
  have distinct : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp [xs] at hi hj ⊢
    exact fun e => (Nat.ne_of_lt hij) (residue_inj cop hi hj e)
  by_cases h : r ∈ xs
  · simpa [xs] using h
  · have longer := List.nodup_cons.mpr ⟨h, distinct⟩
    have sub : r :: xs ⊆ List.range k := by
      intro x hx
      simp only [List.mem_range]
      rcases List.mem_cons.mp hx with e | hx
      · simpa [e] using hr
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_lt _ (by omega)
    have impossible := longer.length_le_of_subset sub
    simp [xs] at impossible
    omega

/-- Halving offsets for a floor word with intercept `i/k` at its first odd update. -/
def floorOffsets (k S i : Nat) : List Nat :=
  (List.range k).map fun j => (j * S + i) / k

/-- Horner recurrence for the first `r` terms of the intercept-`i/k` numerator. -/
private def floorSum (k S i : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 3 * floorSum k S i r + 2 ^ ((r * S + i) / k)

private theorem sigma_snoc (xs : List Nat) (a : Nat) :
    sigma (xs ++ [a]) = 3 * sigma xs + 2 ^ a := by
  induction xs with
  | nil => simp [sigma]
  | cons x xs ih =>
    simp [sigma, ih, Nat.pow_succ]
    grind

private theorem floor_sum_sigma (k S i r : Nat) :
    sigma ((List.range r).map fun j => (j * S + i) / k) = floorSum k S i r := by
  induction r with
  | zero => simp [floorSum, sigma]
  | succ r ih =>
    simp [List.range_succ, sigma_snoc, ih, floorSum]

private theorem floor_shift_eq (k S i r : Nat) :
    floorSum k S (i + S) r + 3^r * 2^(i/k) =
    3 * floorSum k S i r + 2^((r*S+i)/k) := by
  induction r with
  | zero => simp [floorSum]
  | succ r ih =>
    have recEq := congrArg (3 * ·) ih
    have idx : (r+1)*S+i = r*S+(i+S) := by grind
    simp only [floorSum, Nat.pow_succ, idx]
    grind

private theorem floor_period (k S i q r : Nat) (hk : k > 0) :
    floorSum k S (i + k*q) r = 2^q * floorSum k S i r := by
  induction r with
  | zero => simp [floorSum]
  | succ r ih =>
    simp only [floorSum, ih, ← Nat.add_assoc, Nat.add_mul_div_left _ _ hk, Nat.pow_add]
    grind

private theorem floor_shift_dvd {k S g : Nat} (hk : 0 < k) (gap : 3^k < 2^S)
    (hg : g ∣ 2^S - 3^k) (h0 : g ∣ floorSum k S 0 k) (m : Nat) :
    g ∣ floorSum k S (m*S) k := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨d, hd⟩ := hg
    have eq := floor_shift_eq k S (m*S) k
    have idx : (k*S + m*S) / k = m*S / k + S := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk]
    rw [idx, Nat.pow_add, hx] at eq
    have sum : 2^S = 3^k + g*d := by omega
    rw [sum] at eq
    refine ⟨3*x + d*2^(m*S/k), ?_⟩
    rw [Nat.succ_mul]
    grind

private theorem floor_unit_difference {k S b : Nat}
    (special : ∀ j < k, k ∣ j*S+1 ↔ j = b) (r : Nat) (hr : r ≤ k) :
    floorSum k S 1 r = floorSum k S 0 r +
      (if b < r then 3^(r - 1 - b) * 2^(b*S/k) else 0) := by
  induction r with
  | zero => simp [floorSum]
  | succ r ih =>
    have hr' : r < k := by omega
    have step := ih (by omega)
    simp only [floorSum, Nat.add_zero, step]
    by_cases hit : r = b
    · subst r
      have h := Nat.succ_div_of_dvd ((special b hr').mpr rfl)
      simp [h, Nat.pow_succ]
      omega
    · have h := Nat.succ_div_of_not_dvd (fun d => hit ((special r hr').mp d))
      rw [h]
      by_cases prev : b < r
      · have prev' : b < r+1 := by omega
        have exp : r+1-1-b = (r-1-b)+1 := by omega
        simp only [ite_eq_left prev, ite_eq_left prev', exp, Nat.pow_succ]
        grind
      · have prev' : ¬ b < r+1 := by omega
        simp [prev, prev']

private theorem floor_gap_coprime {k S : Nat} (hk : 0 < k) (gap : 3^k < 2^S) :
    (2^S-3^k).Coprime 2 ∧ (2^S-3^k).Coprime 3 := by
  have hs : 0 < S := by
    have := Nat.pow_pos (n := k) (by decide : 0 < 3)
    by_cases h : S = 0
    · simp_all
    · omega
  have base := Nat.Coprime.pow S k (by decide : Nat.Coprime 2 3)
  have left : (2^S-3^k).Coprime (2^S) :=
    (Nat.gcd_self_sub_left (Nat.le_of_lt gap)).trans base.symm
  have right : (2^S-3^k).Coprime (3^k) :=
    (Nat.gcd_sub_self_left (Nat.le_of_lt gap)).trans base
  exact ⟨left.coprime_dvd_right (by simpa using Nat.pow_dvd_pow 2 hs),
    right.coprime_dvd_right (by simpa using Nat.pow_dvd_pow 3 hk)⟩

/-- The floor extremizer has full reduced denominator at every contracting coprime pair.
Increasing the intercept by one changes only one term, a product of powers of 2 and 3. -/
theorem floor_numerator_coprime {k S : Nat} (hk : 1 < k) (cop : Nat.Coprime k S)
    (gap : 3^k < 2^S) : Nat.Coprime (2^S-3^k) (sigma (floorOffsets k S 0)) := by
  rw [floorOffsets, floor_sum_sigma]
  let g := Nat.gcd (2^S-3^k) (floorSum k S 0 k)
  have hg : g ∣ 2^S-3^k := Nat.gcd_dvd_left _ _
  have h0 : g ∣ floorSum k S 0 k := Nat.gcd_dvd_right _ _
  obtain ⟨c2,c3⟩ := floor_gap_coprime (by omega) gap
  have g2 := Nat.Coprime.coprime_dvd_left hg c2
  have g3 := Nat.Coprime.coprime_dvd_left hg c3
  obtain ⟨m, _, hm⟩ := residue_onto cop hk
  have decomp : m*S = 1 + k*(m*S/k) := by
    have d := Nat.div_add_mod (m*S) k
    omega
  have hmOrd := floor_shift_dvd (by omega) gap hg h0 m
  rw [decomp, floor_period _ _ _ _ _ (by omega)] at hmOrd
  have h1 := (Nat.Coprime.pow_right _ g2).dvd_of_dvd_mul_left hmOrd
  obtain ⟨b, hb, hres⟩ := residue_onto cop (by omega : k-1 < k)
  have special (j : Nat) (hj : j < k) : k ∣ j*S+1 ↔ j = b := by
    rw [← Nat.mod_eq_sub_iff (by decide : 0 < 1) (by omega)]
    constructor
    · intro h
      exact residue_inj cop hj hb (h.trans hres.symm)
    · rintro rfl
      exact hres
  rw [floor_unit_difference special k (Nat.le_refl _), ite_eq_left hb] at h1
  have monomial := (Nat.dvd_add_iff_right h0).mpr h1
  exact ((Nat.Coprime.pow_right _ g3).mul_right (Nat.Coprime.pow_right _ g2)).eq_one_of_dvd monomial

private theorem three_mod_eight (k : Nat) : 3^k % 8 = 1 ∨ 3^k % 8 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

theorem balanced_gap_gt_one {k S : Nat} (hk : 1 < k) (gap : 3^k < 2^S) :
    1 < 2^S - 3^k := by
  have hs : 3 ≤ S := by
    apply Nat.le_of_not_gt
    intro h
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S ≤ 2)
    have big := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k)
    omega
  have dvd : 8 ∣ 2^S := Nat.pow_dvd_pow 2 hs
  have m := Nat.mod_eq_zero_of_dvd dvd
  have rem := three_mod_eight k
  omega

/-- No raw natural return can have exactly the floor extremizer's halving offsets. -/
theorem floor_word_no_cycle {k S t n : Nat} (hk : 1 < k) (cop : Nat.Coprime k S)
    (gap : 3^k < 2^S) (hs : halves t n = S)
    (hw : offsets t n = floorOffsets k S 0) : Collatz.iter t n ≠ n := by
  intro closed
  have eq := fundamental_cycle_equation closed
  rw [hs, hw] at eq
  have len : (floorOffsets k S 0).length = k := by simp [floorOffsets]
  rw [len] at eq
  have dv : 2^S-3^k ∣ sigma (floorOffsets k S 0) := by
    refine ⟨n, ?_⟩
    rw [Nat.mul_comm, Nat.mul_sub]
    omega
  have defeated := (floor_numerator_coprime hk cop gap).eq_one_of_dvd dv
  have := balanced_gap_gt_one hk gap
  omega

/-! ### Contiguous runs of equal-count blocks -/

private theorem weight_add (a b i j : Nat) :
    blockWeight a b (i+j) = b^j * blockWeight a b i + a^i * blockWeight a b j := by
  induction i with
  | zero => simp [blockWeight]
  | succ i ih =>
    rw [Nat.succ_add, blockWeight, ih, blockWeight, Nat.pow_add, Nat.pow_succ]
    grind

private theorem weight_coprime_base {a b : Nat} (cop : Nat.Coprime a b) (i : Nat) :
    Nat.Coprime a (blockWeight a b (i+1)) := by
  unfold Nat.Coprime
  simpa [blockWeight] using (cop.pow_right i).gcd_eq_one

private theorem weight_gcd_add {a b : Nat} (cop : Nat.Coprime a b) (i j : Nat) (hi : 0 < i) :
    Nat.gcd (blockWeight a b i) (blockWeight a b (i+j)) =
      Nat.gcd (blockWeight a b i) (blockWeight a b j) := by
  rw [weight_add, Nat.gcd_mul_right_add_right]
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact Nat.gcd_mul_right_right_of_gcd_eq_one ((weight_coprime_base cop v).symm.pow_right _)

/-- The homogeneous geometric weights are a strong divisibility sequence. -/
theorem blockWeight_gcd {a b : Nat} (cop : Nat.Coprime a b) (i j : Nat) :
    Nat.gcd (blockWeight a b i) (blockWeight a b j) = blockWeight a b (Nat.gcd i j) := by
  by_cases hi : i = 0
  · simp [hi, blockWeight]
  by_cases hj : j = 0
  · simp [hj, blockWeight]
  by_cases h : i ≤ j
  · let v := j-i
    have eqj : j = i+v := by dsimp [v]; omega
    calc
      _ = Nat.gcd (blockWeight a b i) (blockWeight a b v) := by
        conv => lhs; arg 2; rw [eqj]
        exact weight_gcd_add cop i v (by omega)
      _ = blockWeight a b (Nat.gcd i v) := blockWeight_gcd cop i v
      _ = _ := by conv => rhs; arg 3; arg 2; rw [eqj]
                  simp
  · let v := i-j
    have eqi : i = j+v := by dsimp [v]; omega
    calc
      _ = Nat.gcd (blockWeight a b j) (blockWeight a b (j+v)) := by
        rw [Nat.gcd_comm]; exact congrArg _ (congrArg (blockWeight a b) eqi)
      _ = Nat.gcd (blockWeight a b j) (blockWeight a b v) := weight_gcd_add cop j v (by omega)
      _ = blockWeight a b (Nat.gcd j v) := blockWeight_gcd cop j v
      _ = _ := by conv => rhs; arg 3; arg 1; rw [eqi]
                  simp [Nat.gcd_comm]
termination_by i+j
decreasing_by all_goals omega

/-- The numerator of r baseline blocks followed by l exceptional blocks.
    A baseline block has multiplier b/a and additive numerator c.
    An exceptional block has the same multiplier and additive numerator c+d. -/
def twoRunNumerator (a b c d r l : Nat) : Nat :=
  c * blockWeight a b (r+l) + d * a^r * blockWeight a b l

/-- Exact cyclotomic cancellation for a contiguous mask, including composite block counts. -/
theorem twoRun_cyclotomic_gcd {a b c d r l : Nat} (ab : Nat.Coprime a b)
    (nonempty : 0 < r+l) (ed : Nat.Coprime (blockWeight a b (r+l)) d) :
    Nat.gcd (blockWeight a b (r+l)) (twoRunNumerator a b c d r l) =
      blockWeight a b (Nat.gcd (r+l) l) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonempty)
  have ea : Nat.Coprime (blockWeight a b (r+l)) a := by
    rw [hv]; exact (weight_coprime_base ab v).symm
  rw [twoRunNumerator, Nat.gcd_mul_right_add_right,
    Nat.gcd_mul_right_right_of_gcd_eq_one (ed.mul_right (ea.pow_right r)), blockWeight_gcd ab]


private theorem surviving_factor {e n y : Nat} (epos : 0 < e) (clear : e ∣ y*n) :
    e / Nat.gcd e n ∣ y := by
  let g := Nat.gcd e n
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ epos
  have de : g * (e/g) = e := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)
  have dn : g * (n/g) = n := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime (e/g) (n/g) := Nat.coprime_div_gcd_div_gcd gpos
  apply cop.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left gpos
  rw [de, Nat.mul_left_comm, dn]
  exact clear

/-- Every clearing denominator contains the indicated full quotient of block weights. -/
theorem twoRun_denominator_factor {a b c d r l y : Nat} (ab : Nat.Coprime a b)
    (hb : 0 < b) (nonempty : 0 < r+l) (ed : Nat.Coprime (blockWeight a b (r+l)) d)
    (clear : blockWeight a b (r+l) ∣ y * twoRunNumerator a b c d r l) :
    blockWeight a b (r+l) / blockWeight a b (Nat.gcd (r+l) l) ∣ y := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonempty)
  have ep : 0 < blockWeight a b (r+l) := by
    rw [hv, blockWeight]
    exact Nat.add_pos_left (Nat.pow_pos hb) _
  have h := surviving_factor ep clear
  rwa [twoRun_cyclotomic_gcd ab nonempty ed] at h

/-- Affine numerator for a list of equal-multiplier blocks, in time order. -/
def blockNumerator (a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c * b^cs.length + a * blockNumerator a b cs

private theorem blockNumerator_append (a b : Nat) (xs ys : List Nat) :
    blockNumerator a b (xs++ys) = b^ys.length * blockNumerator a b xs +
      a^xs.length * blockNumerator a b ys := by
  induction xs with
  | nil => simp [blockNumerator]
  | cons x xs ih =>
    simp only [List.cons_append, blockNumerator, List.length_append, Nat.pow_add,
      List.length_cons, Nat.pow_succ, ih]
    grind

private theorem blockNumerator_constant (a b c m : Nat) :
    blockNumerator a b (List.replicate m c) = c * blockWeight a b m := by
  induction m with
  | zero => simp [blockNumerator, blockWeight]
  | succ m ih =>
    rw [List.replicate_succ, blockNumerator, List.length_replicate, ih, blockWeight]
    grind

/-- Connect the two-run formula to composition of the actual additive block numerators. -/
theorem twoRun_numerator_eq (a b c d r l : Nat) :
    blockNumerator a b (List.replicate r c ++ List.replicate l (c+d)) =
      twoRunNumerator a b c d r l := by
  rw [blockNumerator_append, blockNumerator_constant, blockNumerator_constant,
    List.length_replicate, List.length_replicate, twoRunNumerator, weight_add]
  grind

/-! ### Two marked blocks in an odd partition -/

private theorem mark_weight_identity (a b m : Nat) :
    a^m + b * blockWeight a b m = b^m + a * blockWeight a b m := by
  induction m with
  | zero => simp [blockWeight]
  | succ m ih =>
    have h := congrArg (a * ·) ih
    simp only [blockWeight, Nat.pow_succ] at *
    grind

private theorem mark_weight_coprime {a b m : Nat} (ab : Nat.Coprime a b) (hm : 0 < m) :
    (blockWeight a b m).Coprime a ∧ (blockWeight a b m).Coprime b := by
  cases m with
  | zero => omega
  | succ m =>
    have eq : blockWeight a b (m+1) = a^m + b * blockWeight a b m :=
      (mark_weight_identity a b m).symm
    constructor
    · exact (Nat.gcd_add_mul_left_left _ _ _).trans (Nat.Coprime.pow_left m ab.symm)
    · rw [eq, Nat.Coprime, Nat.gcd_add_mul_left_left]
      exact Nat.Coprime.pow_left m ab

private theorem mark_weight_odd {a b m : Nat} (ab : Nat.Coprime a b) (odd : m%2 = 1) :
    (blockWeight a b m).Coprime 2 := by
  obtain ⟨ca, cb⟩ := mark_weight_coprime ab (by omega : 0 < m)
  by_cases ea : 2 ∣ a
  · exact ca.coprime_dvd_right ea
  by_cases eb : 2 ∣ b
  · exact cb.coprime_dvd_right eb
  have a1 : a % 2 = 1 := by have := Nat.dvd_iff_mod_eq_zero (m:=2) (n:=a); omega
  have b1 : b % 2 = 1 := by have := Nat.dvd_iff_mod_eq_zero (m:=2) (n:=b); omega
  have parity (n : Nat) : blockWeight a b n % 2 = n % 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [blockWeight, Nat.add_mod, Nat.pow_mod, Nat.mul_mod, b1, a1, ih]
      simp
      omega
  change Nat.gcd (blockWeight a b m) 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec 2, parity, odd]
  decide

private theorem mark_power_congr {p x y : Int} (h : p ∣ x-y) (k : Nat) :
    p ∣ x^k-y^k := by
  obtain ⟨c, hc⟩ := h
  induction k with
  | zero => simp
  | succ j ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d*x+c*y^j, ?_⟩
    simp only [Int.pow_succ]
    grind

/-- A root of `X^m−1` and `X^h+1` with odd `m` can only coincide modulo
a divisor of 2 when the homogeneous coordinates are units. The block weight
also excludes the factor 2. -/
theorem odd_block_binomial_coprime {a b m : Nat} (ab : Nat.Coprime a b)
    (odd : m%2 = 1) (h : Nat) : Nat.Coprime (blockWeight a b m) (a^h+b^h) := by
  let g := Nat.gcd (blockWeight a b m) (a^h+b^h)
  have gE : g ∣ blockWeight a b m := Nat.gcd_dvd_left _ _
  have gT : g ∣ a^h+b^h := Nat.gcd_dvd_right _ _
  obtain ⟨v, hv⟩ := gE
  obtain ⟨z, hz⟩ := gT
  have mulId := mark_weight_identity a b m
  rw [hv] at mulId
  have imul := congrArg (fun x : Nat => (x : Int)) mulId
  have isum := congrArg (fun x : Nat => (x : Int)) hz
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at imul isum
  have posRoot : (g : Int) ∣ (a:Int)^m - (b:Int)^m := by
    refine ⟨((a:Int)-b)*v, ?_⟩
    grind
  have negRoot : (g : Int) ∣ (a:Int)^h - -((b:Int)^h) :=
    ⟨z, by omega⟩
  have same := mark_power_congr posRoot h
  have opp := mark_power_congr negRoot m
  rw [Int.neg_pow, odd] at opp
  simp only [Int.pow_one, Int.neg_one_mul] at opp
  rw [← Int.pow_mul, ← Int.pow_mul] at same opp
  rw [Nat.mul_comm h m] at opp
  have diff := Int.dvd_sub opp same
  have twice : (g:Int) ∣ ((2 * b^(m*h) : Nat):Int) := by
    simp only [Int.natCast_mul, Int.natCast_pow]
    obtain ⟨w, hw⟩ := diff
    exact ⟨w, by omega⟩
  have gE' : g ∣ blockWeight a b m := ⟨v,hv⟩
  have copB := (mark_weight_coprime ab (by omega : 0 < m)).2
  have gB := Nat.Coprime.pow_right (m*h) (Nat.Coprime.coprime_dvd_left gE' copB)
  have last := gB.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp twice)
  exact (Nat.Coprime.coprime_dvd_left gE' (mark_weight_odd ab odd)).eq_one_of_dvd last

/-- The homogeneous mask weight selecting positions `i,j` among `m` blocks. -/
def twoMarkWeight (a b m i j : Nat) : Nat :=
  a^i*b^(m-1-i) + a^j*b^(m-1-j)

/-- Two marked positions in an odd number of blocks, at any separation. The complement
mask has the same coprimality. No primality assumption on the block count is needed. -/
theorem odd_two_mark_coprime {a b m i j T : Nat} (ab : Nat.Coprime a b)
    (odd : m%2 = 1) (hij : i < j) (hjm : j < m)
    (sel : T = twoMarkWeight a b m i j ∨ T + twoMarkWeight a b m i j = blockWeight a b m) :
    (blockWeight a b m).Coprime T := by
  obtain ⟨ca, cb⟩ := mark_weight_coprime ab (by omega : 0 < m)
  have pair : (blockWeight a b m).Coprime (twoMarkWeight a b m i j) := by
    have ex₁ : m-1-i = (m-1-j) + (j-i) := by omega
    have ex₂ : a^j = a^i * a^(j-i) := by rw [← Nat.pow_add]; congr 1; omega
    have fac : twoMarkWeight a b m i j = (a^i*b^(m-1-j))*(a^(j-i)+b^(j-i)) := by
      unfold twoMarkWeight
      rw [ex₁, Nat.pow_add, ex₂]
      grind
    rw [fac]
    exact ((Nat.Coprime.pow_right _ ca).mul_right (Nat.Coprime.pow_right _ cb)).mul_right
      (odd_block_binomial_coprime ab odd _)
  rcases sel with rfl | comp
  · exact pair
  · have eq : T = blockWeight a b m - twoMarkWeight a b m i j := by omega
    rw [eq, Nat.Coprime, Nat.gcd_self_sub_right (by omega)]
    exact pair

/-- For either mask, the exact weight cancellation in the affine numerator
`C E + δ T` is just `gcd(E,δ)`. -/
theorem odd_two_mark_gcd {a b m i j T : Nat} (ab : Nat.Coprime a b)
    (odd : m%2 = 1) (hij : i < j) (hjm : j < m)
    (sel : T = twoMarkWeight a b m i j ∨ T + twoMarkWeight a b m i j = blockWeight a b m)
    (C δ : Nat) : Nat.gcd (blockWeight a b m) (C * blockWeight a b m + δ*T) =
      Nat.gcd (blockWeight a b m) δ := by
  rw [Nat.add_comm, Nat.gcd_add_mul_right_right]
  exact (odd_two_mark_coprime ab odd hij hjm sel).symm.gcd_mul_right_cancel_right δ

/-- The entire cofactor `E/gcd(E,δ)` divides every denominator of the rational
fixed point, including its reduced denominator. -/
theorem odd_two_mark_denominator {a b m i j T C δ num den : Nat} (ab : Nat.Coprime a b)
    (odd : m%2 = 1) (hij : i < j) (hjm : j < m)
    (sel : T = twoMarkWeight a b m i j ∨ T + twoMarkWeight a b m i j = blockWeight a b m)
    (frac : (a^m - b^m)*num = (C*blockWeight a b m + δ*T)*den) :
    blockWeight a b m / Nat.gcd (blockWeight a b m) δ ∣ den := by
  let E := blockWeight a b m
  have weightEq := mark_weight_identity a b m
  have whole : E ∣ a^m-b^m := by
    refine ⟨a-b, ?_⟩
    rw [Nat.mul_comm, Nat.sub_mul]
    dsimp [E]
    omega
  have dn : E ∣ (C*E + δ*T)*den := frac ▸ Nat.dvd_mul_right_of_dvd whole num
  have lower := Nat.dvd_gcd_mul_iff_dvd_mul.mpr dn
  have gcdEq := odd_two_mark_gcd ab odd hij hjm sel C δ
  change Nat.gcd E _ = Nat.gcd E δ at gcdEq
  rw [gcdEq] at lower
  have pos : 0 < Nat.gcd E δ := by
    by_cases hg : Nat.gcd E δ = 0
    · have ez := (Nat.gcd_eq_zero_iff.mp hg).1
      have c2 := mark_weight_odd ab odd
      change Nat.gcd E 2 = 1 at c2
      simp [ez] at c2
    · omega
  exact (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left E δ) pos).mpr lower

/-! ### Balanced words with a repeated period -/

private theorem floorSum_split (k S i r j : Nat) :
    floorSum k S i (r+j) = 3^j * floorSum k S i r + floorSum k S (r*S+i) j := by
  induction j with
  | zero => simp [floorSum]
  | succ j ih =>
    have ex : (r+j)*S+i = j*S+(r*S+i) := by grind
    simp only [Nat.add_succ, floorSum, Nat.pow_succ]
    grind

private theorem floorSum_scale {d : Nat} (hd : 0 < d) (k S r : Nat) :
    floorSum (k*d) (S*d) 0 r = floorSum k S 0 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : r*(S*d)/(k*d) = r*S/k := by
      rw [← Nat.mul_assoc, Nat.mul_comm (r*S), Nat.mul_comm k d, Nat.mul_div_mul_left _ _ hd]
    simp [floorSum, ih, e]

private theorem floorSum_repeat (k S d : Nat) (hk : 0 < k) :
    floorSum k S 0 (k*d) = floorSum k S 0 k * blockWeight (2^S) (3^k) d := by
  induction d with
  | zero => simp [floorSum, blockWeight]
  | succ d ih =>
    have ex : k*d*S = 0 + k*(S*d) := by grind
    rw [Nat.mul_succ, floorSum_split, ih, Nat.add_zero, ex, floor_period _ _ _ _ _ hk]
    have eq := mark_weight_identity (2^S) (3^k) d
    rw [← Nat.pow_mul] at eq
    have step : blockWeight (2^S) (3^k) (d+1) =
        2^(S*d) + 3^k * blockWeight (2^S) (3^k) d := eq.symm
    rw [step]
    grind

private theorem floor_core_gcd {k S : Nat} (hk : 0 < k) (cop : Nat.Coprime k S)
    (gap : 3^k < 2^S) : Nat.Coprime (2^S-3^k) (floorSum k S 0 k) := by
  by_cases h : k = 1
  · subst k
    simp [floorSum]
  · have H := floor_numerator_coprime (by omega) cop gap
    rwa [floorOffsets, floor_sum_sigma] at H

/-- Repeating the reduced floor word multiplies numerator and denominator by
exactly the same geometric weight, which accounts for their entire gcd. -/
theorem repeated_floor_gcd {k S d : Nat} (hk : 0 < k) (hd : 0 < d)
    (cop : Nat.Coprime k S) (gap : 3^k < 2^S) :
    Nat.gcd (2^(S*d)-3^(k*d)) (sigma (floorOffsets (k*d) (S*d) 0)) =
      blockWeight (2^S) (3^k) d := by
  rw [floorOffsets, floor_sum_sigma, floorSum_scale hd, floorSum_repeat _ _ _ hk]
  let E := blockWeight (2^S) (3^k) d
  have weights := mark_weight_identity (2^S) (3^k) d
  rw [← Nat.pow_mul, ← Nat.pow_mul] at weights
  have factor : 2^(S*d)-3^(k*d) = (2^S-3^k)*E := by
    dsimp [E]
    rw [Nat.sub_mul]
    omega
  rw [factor]
  change Nat.gcd ((2^S-3^k)*E) (floorSum k S 0 k * E) = E
  rw [Nat.gcd_mul_right, (floor_core_gcd hk cop gap).gcd_eq_one, Nat.one_mul]

/-- Full reduced denominator of the floor extremizer, including imprimitive words. -/
theorem floor_reduced_denominator {k S : Nat} (hk : 0 < k) (gap : 3^k < 2^S) :
    (2^S-3^k) / Nat.gcd (2^S-3^k) (sigma (floorOffsets k S 0)) =
      2^(S/Nat.gcd k S) - 3^(k/Nat.gcd k S) := by
  let d := Nat.gcd k S
  let u := k/d
  let v := S/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _)) hd
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have eu : u*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ev : v*d = S := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have gg : (3^u)^d < (2^v)^d := by rwa [← Nat.pow_mul, ← Nat.pow_mul, eu, ev]
  have small := (Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)).mp gg
  have g := repeated_floor_gcd hu hd cop small
  rw [eu,ev] at g
  rw [g]
  have weightEq := mark_weight_identity (2^v) (3^u) d
  rw [← Nat.pow_mul, ← Nat.pow_mul, ev, eu] at weightEq
  let E := blockWeight (2^v) (3^u) d
  have pos : 0 < E := by
    obtain ⟨r, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    dsimp [E]; rw [he, blockWeight]
    exact Nat.add_pos_left (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 3))) _
  have factor : 2^S-3^k = E*(2^v-3^u) := by
    dsimp [E]
    rw [Nat.mul_comm, Nat.sub_mul]
    omega
  rw [factor]
  exact Nat.mul_div_right _ pos


/-- On the frozen raw map every contracting floor-word return, allowing arbitrary
repetitions, starts at 1 and consists of traversals of the (k,S)=(1,2) word. -/
theorem floor_return_trivial {k S t n : Nat} (hk : 0 < k) (gap : 3^k < 2^S)
    (hs : halves t n = S) (hw : offsets t n = floorOffsets k S 0)
    (closed : Collatz.iter t n = n) : n = 1 ∧ S = 2*k := by
  have eq := fundamental_cycle_equation closed
  rw [hs,hw] at eq
  have len : (floorOffsets k S 0).length = k := by simp [floorOffsets]
  rw [len] at eq
  have numEq : sigma (floorOffsets k S 0) = n*(2^S-3^k) := by rw [Nat.mul_sub]; omega
  have reduced := floor_reduced_denominator hk gap
  rw [numEq, Nat.gcd_mul_left_right, Nat.div_self (by omega)] at reduced
  let d := Nat.gcd k S
  let u := k/d
  let v := S/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _)) hd
  have eu : u*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ev : v*d = S := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change 1 = 2^v-3^u at reduced
  have gu : 3^u < 2^v := by omega
  have u1 : u = 1 := by
    by_cases big : 1 < u
    · have := balanced_gap_gt_one big gu
      omega
    · omega
  rw [u1] at reduced eu
  have v2 : v = 2 := (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega : 2^v = 2^2)
  rw [v2] at ev
  simp only [Nat.one_mul] at eu
  have coef := floorSum_repeat 1 2 d (by decide)
  have norm : sigma (floorOffsets k S 0) = blockWeight 4 3 d := by
    have ek : k = 1*d := by omega
    rw [ek, ← ev, floorOffsets, floor_sum_sigma, floorSum_scale hd]
    simpa [floorSum] using coef
  have div := repeated_floor_gcd (k:=1) (S:=2) (by decide) hd (by decide) (by decide)
  rw [Nat.one_mul, ev, eu] at div
  rw [eu] at norm
  rw [numEq, Nat.gcd_mul_left_right] at div
  have eqN : sigma (floorOffsets k S 0) = 2^S-3^k := by simpa using norm.trans div.symm
  have mul : n*(2^S-3^k) = 1*(2^S-3^k) := by rw [←numEq, Nat.one_mul, eqN]
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) mul, by omega⟩

/-! ### Cyclic coefficient certificates -/

private def turnMask : List Nat → List Nat
  | [] => []
  | c :: cs => cs ++ [c]

private theorem turn_length (xs : List Nat) : (turnMask xs).length = xs.length := by
  cases xs <;> simp [turnMask]

private theorem rotation_divides {a b g : Nat} (ab : Nat.Coprime a b) (xs : List Nat)
    (de : g ∣ blockWeight a b xs.length) (dx : g ∣ blockNumerator a b xs) :
    g ∣ blockNumerator a b (turnMask xs) := by
  cases xs with
  | nil => exact dx
  | cons c cs =>
    let E := blockWeight a b (c::cs).length
    have copA := Nat.Coprime.coprime_dvd_left de
      (mark_weight_coprime ab (by simp : 0 < (c::cs).length)).1
    have we := mark_weight_identity a b (c::cs).length
    have rot : a * blockNumerator a b (turnMask (c::cs)) + c*b*E =
        b * blockNumerator a b (c::cs) + c*a*E := by
      simp only [turnMask, blockNumerator_append, blockNumerator, List.length_cons,
        List.length_nil, Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      change a * (b * blockNumerator a b cs + a^cs.length*c) + c*b*E =
        b * (c * b^cs.length + a * blockNumerator a b cs) + c*a*E
      change a^(cs.length+1)+b*E=b^(cs.length+1)+a*E at we
      simp only [Nat.pow_succ] at we
      have scaled := congrArg (c * ·) we
      grind
    have total : g ∣ b * blockNumerator a b (c::cs) + c*a*E :=
      Nat.dvd_add (Nat.dvd_mul_left_of_dvd dx b) (Nat.dvd_mul_left_of_dvd de (c*a))
    rw [← rot] at total
    exact copA.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd de (c*b))).mpr total)

/-- Add the cyclic rotations selected by a binary coefficient vector. -/
def maskCombination (xs : List Nat) : List Nat → List Nat
  | [] => List.replicate xs.length 0
  | bit :: bits =>
    let tail := maskCombination (turnMask xs) bits
    if bit = 0 then tail else List.zipWith (· + ·) xs tail

private theorem combination_length (xs w : List Nat) :
    (maskCombination xs w).length = xs.length := by
  induction w generalizing xs with
  | nil => simp [maskCombination]
  | cons bit bits ih =>
    simp only [maskCombination]
    split <;> simp [ih, turn_length]

private theorem mask_add (a b : Nat) (xs ys : List Nat) (len : xs.length = ys.length) :
    blockNumerator a b (List.zipWith (· + ·) xs ys) =
      blockNumerator a b xs + blockNumerator a b ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [blockNumerator]
  | cons c cs ih =>
    cases ys with
    | nil => simp at len
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp [blockNumerator, ih ds len, len]
      grind

private theorem mask_combo_divides {a b g : Nat} (ab : Nat.Coprime a b) (xs w : List Nat)
    (de : g ∣ blockWeight a b xs.length) (dx : g ∣ blockNumerator a b xs) :
    g ∣ blockNumerator a b (maskCombination xs w) := by
  induction w generalizing xs with
  | nil => simp [maskCombination, blockNumerator_constant]
  | cons c cs ih =>
    have h := ih (turnMask xs) (by rwa [turn_length]) (rotation_divides ab xs de dx)
    simp only [maskCombination]
    split
    · exact h
    · rw [mask_add a b _ _ (by rw [combination_length, turn_length])]
      exact Nat.dvd_add dx h

/-- A polynomial Bézout certificate expressed in the cyclic coefficient ring.
If selected rotations sum to a constant vector with an excess R in its first
entry, the homogeneous mask gcd divides R for every coprime pair of bases. -/
theorem mask_certificate_dvd {a b c R m : Nat} (ab : Nat.Coprime a b)
    (xs w : List Nat) (len : xs.length = m+1)
    (cert : maskCombination xs w = (c+R) :: List.replicate m c) :
    Nat.gcd (blockWeight a b (m+1)) (blockNumerator a b xs) ∣ R := by
  let E := blockWeight a b (m+1)
  let g := Nat.gcd E (blockNumerator a b xs)
  have de : g ∣ E := Nat.gcd_dvd_left _ _
  have dx : g ∣ blockNumerator a b xs := Nat.gcd_dvd_right _ _
  have comb := mask_combo_divides ab xs w (by rwa [len] : g ∣ blockWeight a b xs.length) dx
  rw [cert] at comb
  have shape : blockNumerator a b ((c+R):: List.replicate m c) =
      c * E + R * b^m := by
    simp only [blockNumerator, List.length_replicate, blockNumerator_constant]
    dsimp [E, blockWeight]
    grind
  rw [shape] at comb
  have extra := (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd de c)).mpr comb
  have cb := (mark_weight_coprime ab (by omega : 0 < m+1)).2
  exact (Nat.Coprime.pow_right m (Nat.Coprime.coprime_dvd_left de cb)).dvd_of_dvd_mul_right extra

/-- Length-`m` coefficient vector of a binary mask, low bit first. -/
def binaryBlockMask (m code : Nat) : List Nat :=
  (List.range m).map fun j => code / 2^j % 2

private def biasOneOrTwo (m : Nat) (row : List Nat) : Prop :=
  let c := row[1]?.getD 0
  row = (c+1)::List.replicate m c ∨ row = (c+2)::List.replicate m c

private instance (m : Nat) (row : List Nat) : Decidable (biasOneOrTwo m row) := by
  unfold biasOneOrTwo
  infer_instance

-- Entry u encodes the selected cyclic rotations for the mask with code u.
-- The following finite proofs check the tables entry by entry in the kernel.
private def fiveRotations : Array Nat :=
  #[0, 1, 2, 11, 4, 7, 22, 5, 8, 25, 14, 3, 13, 12, 10, 15,
    16, 21, 19, 18, 28, 17, 6, 23, 26, 9, 24, 27, 20, 29, 30]

private def sevenRotations : Array Nat :=
  #[0, 1, 2, 43, 4, 77, 86, 55, 8, 15, 27, 11, 45, 13, 110, 9,
    16, 113, 30, 87, 54, 31, 22, 23, 90, 61, 26, 10, 93, 29, 18, 21,
    32, 51, 99, 35, 60, 103, 47, 39, 108, 121, 62, 3, 44, 12, 46, 38,
    53, 49, 122, 33, 52, 48, 20, 7, 59, 57, 58, 56, 36, 25, 42, 63,
    64, 85, 102, 91, 71, 69, 70, 68, 120, 107, 79, 75, 94, 5, 78, 74,
    89, 81, 115, 83, 124, 65, 6, 19, 88, 80, 24, 67, 92, 28, 76, 95,
    106, 109, 98, 34, 117, 101, 66, 37, 104, 105, 96, 73, 40, 97, 14, 111,
    118, 17, 114, 82, 116, 100, 112, 119, 72, 41, 50, 123, 84, 125, 126]

private theorem five_complete : ∀ u : Fin 32, 0 < u.val → u.val < 31 →
    biasOneOrTwo 4 (maskCombination (binaryBlockMask 5 u.val)
      (binaryBlockMask 5 fiveRotations[u.val]!)) := by decide

set_option maxRecDepth 4096 in
private theorem seven_complete : ∀ u : Fin 128, 0 < u.val → u.val < 127 →
    biasOneOrTwo 6 (maskCombination (binaryBlockMask 7 u.val)
      (binaryBlockMask 7 sevenRotations[u.val]!)) := by decide

private theorem coprime_of_mask_bias {a b m : Nat} (ab : Nat.Coprime a b)
    (odd : (m+1)%2 = 1) (xs w : List Nat) (len : xs.length = m+1)
    (bias : biasOneOrTwo m (maskCombination xs w)) :
    Nat.Coprime (blockWeight a b (m+1)) (blockNumerator a b xs) := by
  obtain one | two := bias
  · exact Nat.eq_one_of_dvd_one (mask_certificate_dvd ab xs w len one)
  · have de := Nat.gcd_dvd_left (blockWeight a b (m+1)) (blockNumerator a b xs)
    exact (Nat.Coprime.coprime_dvd_left de (mark_weight_odd ab odd)).eq_one_of_dvd
      (mask_certificate_dvd ab xs w len two)

/-- Exact homogeneous coprimality for *all* mixed five-block and seven-block
binary masks, for arbitrary coprime bases, regardless of block ordering. -/
theorem five_seven_mask_coprime {a b m u : Nat} (ab : Nat.Coprime a b)
    (size : m = 5 ∨ m = 7) (mixed₀ : 0 < u) (mixed₁ : u < 2^m - 1) :
    Nat.Coprime (blockWeight a b m) (blockNumerator a b (binaryBlockMask m u)) := by
  rcases size with rfl | rfl
  · exact coprime_of_mask_bias (m:=4) ab (by decide) _ _
      (by simp [binaryBlockMask]) (five_complete ⟨u,by omega⟩ mixed₀ (by omega))
  · exact coprime_of_mask_bias (m:=6) ab (by decide) _ _
      (by simp [binaryBlockMask]) (seven_complete ⟨u,by omega⟩ mixed₀ (by omega))

/-! ### Finite cycle bounds and one-circuits -/

section
open Collatz.Wave1.AdversarialBarriers


/-- Compressed prefix search used to certify a finite interval by strong induction. -/
private def descendsBelow (target : Nat) : Nat → Nat → Bool
  | 0, x => x < target
  | t + 1, x => x < target || descendsBelow target t (shortStep x)

private theorem descendsBelow_sound {target t x : Nat} (h : descendsBelow target t x = true) :
    ∃ j, shortIter j x < target := by
  induction t generalizing x with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ t ih =>
    simp only [descendsBelow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih h
      exact ⟨j+1, hj⟩

private theorem intervalCheck : (List.range 32768).all (fun x => x ≤ 1 || descendsBelow x 135 x) = true := by
 set_option maxRecDepth 4096 in decide +kernel

private theorem rationalSlopeBounds {k S a b c d B T : Nat} (hk : 0 < k)
    (hlo : 3 ^ k ≤ 2 ^ S) (hhi : 2 ^ S * B ^ k ≤ T ^ k)
    (left : 2 ^ a < 3 ^ b) (right : T ^ d < 2 ^ c * B ^ d) :
    a*k < b*S ∧ d*S < c*k := by
  have hl := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left left (Nat.ne_of_gt hk))
    (show (3^b)^k ≤ (2^S)^b from by
      rw [← Nat.pow_mul, Nat.mul_comm b k, Nat.pow_mul]
      exact Nat.pow_le_pow_left hlo _)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hl
  have h₁ := Nat.pow_le_pow_left hhi d
  have h₂ := Nat.pow_lt_pow_left right (Nat.ne_of_gt hk)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k d] at h₁
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h₂
  have hu := Nat.lt_of_le_of_lt h₁ h₂
  have hu₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hu)
  exact ⟨by simpa [Nat.mul_comm] using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl,
    by simpa [Nat.mul_comm] using hu₂⟩

/-- A fraction between two Farey neighbors has denominator at least the sum of theirs. -/
private theorem fareyDenominator {a b c d k S : Nat} (neighbors : b*c = a*d + 1)
    (l : a*k < b*S) (r : d*S < c*k) : b+d ≤ k := by
  have hx := Nat.mul_le_mul_left d (show a*k+1 ≤ b*S from l)
  have hy := Nat.mul_le_mul_left b (show d*S+1 ≤ c*k from r)
  have hz := congrArg (· * k) neighbors
  grind

private theorem circuitIterAdd (i j n : Nat) :
    Collatz.iter (i+j) n = Collatz.iter j (Collatz.iter i n) := by
  induction i generalizing n with
  | zero => simp [Collatz.iter]
  | succ i ih => simp [Nat.succ_add, Collatz.iter, ih]

private theorem belowBaseHits {n : Nat} (hn : 0 < n) (bound : n < 32768) :
    ∃ j, Collatz.iter j n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : n = 1
    · exact ⟨0, eq⟩
    have hc := List.all_eq_true.mp intervalCheck n (List.mem_range.mpr bound)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨j, hj⟩ := descendsBelow_sound (hc.resolve_left (by omega))
    obtain ⟨s, _, _, hs⟩ := shortIter_realized j n
    rw [hs] at hj
    have hp (s x : Nat) (hx : 0 < x) : 0 < Collatz.iter s x := by
      induction s generalizing x with
      | zero => exact hx
      | succ s ihs =>
        apply ihs
        simp only [Collatz.step]
        split <;> omega
    obtain ⟨r, hr⟩ := ih _ hj (hp _ _ hn) (by omega)
    exact ⟨s+r, by rw [circuitIterAdd, hr]⟩

private theorem periodicMeetsOne {n t : Nat} (period : 0 < t)
    (closed : Collatz.iter t n = n) {j : Nat} (h : Collatz.iter j n = 1) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  have lap (q : Nat) : Collatz.iter (t*q) n = n := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, circuitIterAdd, ih, closed]
  have stay (s x : Nat) (hx : x = 1 ∨ x = 2 ∨ x = 4) :
      Collatz.iter s x = 1 ∨ Collatz.iter s x = 2 ∨ Collatz.iter s x = 4 := by
    induction s generalizing x with
    | zero => exact hx
    | succ s ih =>
      apply ih
      rcases hx with rfl | rfl | rfl <;> decide
  have enough : j ≤ t*j := by simpa using Nat.mul_le_mul_right j (show 1 ≤ t from period)
  have hs := stay (t*j-j) 1 (Or.inl rfl)
  rw [← h, ← circuitIterAdd, Nat.add_sub_of_le enough, lap, h] at hs
  exact hs

set_option exponentiation.threshold 512 in
/-- With 1 through 305 odd updates in its displayed raw period, every positive
periodic point belongs to the cycle of 1. The Farey endpoints are 84/53 and 401/253. -/
theorem short_cycle_305 {n t : Nat} (pos : 0 < n) (closed : Collatz.iter t n = n)
    (hasOdd : 0 < (offsets t n).length) (short : (offsets t n).length ≤ 305) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  by_cases small : ∃ j < t, Collatz.iter j n % 2 = 1 ∧ Collatz.iter j n < 32768
  · obtain ⟨j, _, odd, bound⟩ := small
    obtain ⟨r, hr⟩ := belowBaseHits (by omega : 0 < Collatz.iter j n) bound
    apply periodicMeetsOne (by have := step_count t n; omega) closed
    exact (show Collatz.iter (j+r) n = 1 by rw [circuitIterAdd, hr])
  · have lower : ∀ j < t, Collatz.iter j n % 2 = 1 → 32768 ≤ Collatz.iter j n := by
      intro j hj ho
      exact Nat.le_of_not_gt (fun h => small ⟨j, hj, ho, h⟩)
    obtain ⟨hl,hu⟩ := cycle_envelope pos closed hasOdd _ lower
    obtain ⟨l,r⟩ := rationalSlopeBounds (a:=84) (b:=53) (c:=401) (d:=253)
      hasOdd (Nat.le_of_lt hl) hu (by decide) (by decide)
    have := fareyDenominator (by decide : 53*401 = 84*253+1) l r
    omega

private theorem sigmaMapSucc (as : List Nat) : sigma (as.map Nat.succ) = 2 * sigma as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [sigma, ih, Nat.pow_succ]; grind

private theorem oneCircuitSigma (k : Nat) : sigma (List.range k) + 2^k = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, sigma, sigmaMapSucc]
    simp only [List.length_map, List.length_range, Nat.pow_zero, Nat.mul_one, Nat.pow_succ]
    omega

/-- At the start of the odd run the offsets are 0,...,k−1, including the
last odd update before the long falling run. -/
theorem oneCircuit_equation {n t k : Nat} (closed : Collatz.iter t n = n)
    (word : offsets t n = List.range k) :
    n * (2 ^ halves t n - 3^k) = 3^k - 2^k := by
  have h := fundamental_cycle_equation closed
  rw [word, List.length_range] at h
  rw [Nat.mul_sub]
  have := oneCircuitSigma k
  omega

/-- For S=k+e and D=2^S−3^k, every one-circuit gives a positive u with
n+1=2^k u and D u+1=2^e, thus also D<2^e. -/
theorem oneCircuit_parameters {n t k e : Nat} (hk : 0 < k) (pos : 0 < n)
    (closed : Collatz.iter t n = n) (word : offsets t n = List.range k)
    (weight : halves t n = k+e) :
    ∃ u, 0 < u ∧ n+1 = 2^k*u ∧ (2^(k+e)-3^k)*u+1 = 2^e := by
  have hc := fundamental_cycle_equation closed
  rw [word, List.length_range, weight, Nat.pow_add] at hc
  have hs := oneCircuitSigma k
  have eq : 3^k*(n+1) = 2^k*(2^e*n+1) := by grind
  have hcop := Nat.Coprime.pow k k (by decide : Nat.Coprime 2 3)
  have hdiv : 2^k ∣ 3^k*(n+1) := ⟨_, eq⟩
  obtain ⟨u,hu⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have huPos : 0 < u := by
    cases u with
    | zero => simp at hu
    | succ u => omega
  have hpos := Nat.two_pow_pos k
  have cancel : 3^k*u = 2^e*n+1 := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← eq, hu]; ac_rfl
  have less : 3^k ≤ 2^(k+e) := by
    have eg := (cycle_envelope pos closed (by simpa [word] using hk) 0
      (fun _ _ _ => Nat.zero_le _)).1
    simpa [word, weight] using Nat.le_of_lt eg
  have hdiff := Nat.sub_add_cancel less
  refine ⟨u,huPos,hu,?_⟩
  have h₁ := congrArg (2^e * ·) hu
  have h₂ := congrArg (· * u) hdiff
  rw [Nat.pow_add] at h₂
  grind

private theorem circuitCoefficients (k e : Nat) :
    let w := List.replicate k true ++ List.replicate e false
    ghostMul w = 3^k ∧ ghostSum w + 2^k = 3^k := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.pow_zero]
    induction e with
    | zero => decide
    | succ e ih =>
      simp only [List.replicate_succ, ghostMul, ghostSum]
      omega
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ghostMul, ghostSum, Nat.pow_succ] at *
    grind

/-- Exact one-circuit criterion for the compressed parity word 1^k 0^e.
The odd block already includes its k compulsory halvings, so S=k+e. -/
theorem oneCircuit_iff_dvd {k e : Nat} (contract : 3^k < 2^(k+e)) :
    (∃ n, ghostTrace 1 (List.replicate k true ++ List.replicate e false) n n) ↔
      (2^(k+e)-3^k) ∣ (2^e-1) := by
  let w := List.replicate k true ++ List.replicate e false
  let D := 2^(k+e)-3^k
  have ⟨hm,hs⟩ := circuitCoefficients k e
  have hl : w.length = k+e := by simp [w]
  change ghostMul w = _ at hm
  change ghostSum w + _ = _ at hs
  change (∃ n, ghostTrace 1 w n n) ↔ D ∣ _
  rw [integralCycle_iff_dvd w (by rw [hm, hl]; exact contract), hm, hl]
  change D ∣ ghostSum w ↔ D ∣ 2^e-1
  have hsum : D + 3^k = 2^k*2^e := by
    dsimp [D]
    rw [Nat.sub_add_cancel (Nat.le_of_lt contract), Nat.pow_add]
  have balance : D + ghostSum w = 2^k*(2^e-1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hcop : D.Coprime (2^k) := by
    have h := (Nat.Coprime.pow k k (by decide : Nat.Coprime 3 2))
    let d := D.gcd (2^k)
    have hD : d ∣ D := Nat.gcd_dvd_left _ _
    have h₂ : d ∣ 2^k := Nat.gcd_dvd_right _ _
    have hdSum : d ∣ D + 3^k := hsum ▸ Nat.dvd_trans h₂ (Nat.dvd_mul_right _ _)
    have hd3 := (Nat.dvd_add_iff_right hD).mpr hdSum
    have hh := Nat.dvd_gcd hd3 h₂
    rw [h.gcd_eq_one] at hh
    exact Nat.eq_one_of_dvd_one hh
  constructor
  · intro h
    apply hcop.dvd_of_dvd_mul_left
    rw [← balance]
    exact Nat.dvd_add (Nat.dvd_refl D) h
  · intro h
    apply (Nat.dvd_add_iff_right (Nat.dvd_refl D)).mpr
    rw [balance]
    exact Nat.dvd_mul_left_of_dvd h _

private theorem circuitBernoulli (x d : Nat) :
    (x+1)^d * (x+1) ≤ x^d * (x+1) + d*(x+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.mul_le_mul_right x ih
    simp only [Nat.pow_succ]
    grind

private theorem upperPowerCertificate {x d c : Nat}
    (h : 3^d * (x+1) < 2^c * (x+1-d)) :
    (3*(x+1))^d < 2^c*x^d := by
  have h₁ := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega : 0 < x+1) (n := d))
  have h₂ := circuitBernoulli x d
  have h₃ : (x+1-d)*(x+1)^d ≤ x^d*(x+1) := by
    rw [Nat.sub_mul]
    grind
  have h₄ := Nat.mul_le_mul_left (2^c) h₃
  rw [Nat.mul_pow]
  apply Nat.lt_of_mul_lt_mul_right (a := x+1)
  grind

private theorem concentratedEnvelope {k e x : Nat} (hk : 0 < k) (hx : x+1 ≤ 2^k)
    (contract : 3^k < 2^(k+e)) (gap : 2^(k+e)-3^k < 2^e) :
    2^(k+e)*x^k ≤ (3*(x+1))^k := by
  have hD := Nat.sub_add_cancel (Nat.le_of_lt contract)
  have h := Nat.mul_le_mul (Nat.le_of_lt gap) hx
  have coarse : 2^(k+e)*x ≤ 3^k*(x+1) := by
    rw [← Nat.pow_add, Nat.add_comm e k] at h
    have eq := congrArg (· * (x+1)) hD
    grind
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have lift := Nat.mul_le_mul coarse (Nat.pow_le_pow_left (by omega : x ≤ x+1) j)
  rw [Nat.mul_pow]
  conv => lhs; arg 2; rw [hj, Nat.pow_succ]
  conv => rhs; arg 2; rw [hj, Nat.pow_succ]
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using lift

private theorem smallCircuitCheck : (List.range 65).all (fun k =>
    let f := k * 301994 / 190537
    k ≤ 1 || (2^f ≤ 3^k && 3^k * 2^k ≤ (2^k-1)*2^(f+1))) = true := by decide +kernel

/-- The exponential gap demanded by one circuit cannot occur up to the sum
of the denominators of the indicated Farey neighbors, less one. -/
theorem oneCircuit_gap_bound {k e : Nat} (hk : 1 < k)
    (contract : 3^k < 2^(k+e)) (gap : 2^(k+e)-3^k < 2^e) :
    10590737 ≤ k := by
  by_cases small : k < 65
  · have hx := List.all_eq_true.mp smallCircuitCheck k (List.mem_range.mpr small)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hbase, hx⟩ := hx.resolve_left (by omega)
    have hs := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt hbase contract)
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show k*301994/190537+1 ≤ k+e from hs)
    have hb := Nat.le_trans hx (Nat.mul_le_mul_left (2^k-1) he)
    have hh := Nat.mul_lt_mul_of_pos_right gap (Nat.two_pow_pos k)
    have hd := Nat.sub_add_cancel (Nat.le_of_lt contract)
    have hu := congrArg (· * 2^k) hd
    rw [Nat.sub_mul, Nat.one_mul] at hb
    have hp : 2^e*2^k = 2^(k+e) := by rw [Nat.pow_add]; ac_rfl
    rw [Nat.add_mul] at hu
    rw [Nat.mul_comm (2^k) (2^(k+e))] at hb
    have := Nat.le_mul_of_pos_right (2^(k+e)) (Nat.two_pow_pos k)
    omega
  · let x := 2^64-1
    have h64 : x+1 = 2^64 := by decide +kernel
    have hx : x+1 ≤ 2^k := h64 ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have he := concentratedEnvelope (k:=k) (e:=e) (x:=x) (by omega) hx contract gap
    have right := upperPowerCertificate (x:=x) (d:=190537) (c:=301994) (by decide +kernel)
    obtain ⟨l,r⟩ := rationalSlopeBounds (k:=k) (S:=k+e) (B:=x) (T:=3*(x+1))
      (a:=16483927) (b:=10400200) (c:=301994) (d:=190537)
      (by omega) (Nat.le_of_lt contract) he (by decide +kernel) right
    exact fareyDenominator (by decide : 10400200*301994 = 16483927*190537+1) l r

private theorem circuitPowerMargin (k : Nat) : 3^(k+2) ≤ (2^(k+2)-1)*2^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let p := 2^(k+2)
    have hp : 1 ≤ p := Nat.two_pow_pos _
    have h := Nat.mul_le_mul_right 3 ih
    change 3^(k+2+1) ≤ (2^(k+2+1)-1)*2^(k+2+1)
    rw [Nat.pow_succ, Nat.pow_succ 2]
    change 3^(k+2)*3 ≤ (p*2-1)*(p*2)
    change 3^(k+2)*3 ≤ ((p-1)*p)*3 at h
    apply Nat.le_trans h
    have v : (p-1)*3 ≤ (p*2-1)*2 := by omega
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right p v

/-- A nontrivial one-circuit that meets the exact gap test has relatively prime
odd and halving counts. A common divisor would force a larger difference of perfect powers. -/
theorem oneCircuit_gap_coprime {k e : Nat} (hk : 1 < k)
    (contract : 3^k < 2^(k+e)) (gap : 2^(k+e)-3^k < 2^e) :
    Nat.Coprime k (k+e) := by
  have smallFall : e < k := by
    apply Nat.lt_of_not_ge
    intro hle
    have hm := circuitPowerMargin (k-2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at hm
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have h₂ := Nat.le_trans hm (Nat.mul_le_mul_left (2^k-1) h₁)
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add] at h₂
    have hp := Nat.pow_pos (by decide : 0 < 3) (n := k)
    omega
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdk hdS
  by_cases hd : 1 < d
  · obtain ⟨r,hr⟩ := hdk
    obtain ⟨s,hs⟩ := hdS
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hsBound : s ≤ k := by
      have hu := Nat.mul_le_mul_right s (by omega : 2 ≤ d)
      omega
    have he : e ≤ j*s := by rw [hj,Nat.succ_mul] at hs; omega
    have hstar : (3^r)^d < (2^s)^d := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r d, Nat.mul_comm s d, ← hr, ← hs]
      exact contract
    have hab := (Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)).mp hstar
    have diff : (3^r)^d + (2^s)^j ≤ (2^s)^d := by
      rw [hj, Nat.pow_succ, Nat.pow_succ]
      have v := Nat.mul_le_mul_right (3^r) (Nat.pow_le_pow_left (Nat.le_of_lt hab) j)
      have w := Nat.mul_le_mul_left ((2^s)^j) (show 3^r+1 ≤ 2^s from hab)
      grind
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r d, Nat.mul_comm s d,
      Nat.mul_comm s j, ← hr, ← hs] at diff
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  · have hp : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      simp [hd0] at hdk
      omega
    omega

/-- A nontrivial closed raw one-circuit must have at least 10,590,737 odd
updates and coprime counts. -/
theorem oneCircuit_lower_bounds {n t k e : Nat} (hk : 1 < k) (pos : 0 < n)
    (closed : Collatz.iter t n = n) (word : offsets t n = List.range k)
    (weight : halves t n = k+e) :
    10590737 ≤ k ∧ Nat.Coprime k (k+e) ∧ 2^k ≤ n+1 := by
  have hk' : 0 < k := by omega
  obtain ⟨u,hu,hn,he⟩ := oneCircuit_parameters hk' pos closed word weight
  have hcontract := (cycle_envelope pos closed (by simpa [word] using hk') 0
    (fun _ _ _ => Nat.zero_le _)).1
  rw [word, List.length_range, weight] at hcontract
  have hgap : 2^(k+e)-3^k < 2^e :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu) (by omega)
  exact ⟨oneCircuit_gap_bound hk hcontract hgap, oneCircuit_gap_coprime hk hcontract hgap,
    hn ▸ Nat.le_mul_of_pos_right _ hu⟩

private theorem circuitExpDominates (j : Nat) :
    500 * (306+j)^14 + 1 < 2^(306+j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    let k := 306+j
    have hratio : 306*(k+1) ≤ 307*k := by dsimp [k]; omega
    have v := Nat.pow_le_pow_left hratio 14
    rw [Nat.mul_pow, Nat.mul_pow] at v
    have w := Nat.mul_le_mul_right (k^14) (show 307^14 ≤ 306^14*2 by decide)
    have hu : (k+1)^14 ≤ 2*k^14 := by
      apply Nat.le_of_mul_le_mul_left (c:=306^14) _ (by decide)
      rw [← Nat.mul_assoc]; exact Nat.le_trans v w
    change 500*(k+1)^14+1 < 2^(k+1)
    change 500*k^14+1 < 2^k at ih
    rw [Nat.pow_succ 2 k]
    omega

/-- The integer form of a two-logarithm height estimate suffices for full
one-circuit exclusion. The estimate itself is an explicit hypothesis. -/
theorem oneCircuit_excluded_of_height {n t k e : Nat} (hk : 1 < k) (pos : 0 < n)
    (word : offsets t n = List.range k) (weight : halves t n = k+e)
    (height : 306 ≤ k → 3^k ≤ (2^(k+e)-3^k)*(500*k^14)) :
    Collatz.iter t n ≠ n := by
  intro closed
  obtain ⟨hbig, _, hn⟩ := oneCircuit_lower_bounds hk pos closed word weight
  have h306 : 306 ≤ k := by omega
  have hpow := circuitExpDominates (k-306)
  rw [Nat.add_sub_of_le h306] at hpow
  have eq := oneCircuit_equation closed word
  rw [weight] at eq
  have hp := height h306
  have hN := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have he := Nat.sub_add_cancel hN
  have hD : 0 < 2^(k+e)-3^k := by
    have hk' : 0 < k := by omega
    have hc := (cycle_envelope pos closed (by simpa [word] using hk') 0
      (fun _ _ _ => Nat.zero_le _)).1
    rw [word, List.length_range, weight] at hc
    omega
  have hsmall : n ≤ 500*k^14 := by
    apply Nat.le_of_mul_le_mul_right (c:=2^(k+e)-3^k) _ hD
    rw [eq, Nat.mul_comm]
    omega
  omega

end


private theorem ternary_threshold (m : Nat) :
    ∃ t : Nat, m+2 < 2*3^t ∧ 2*3^t ≤ 3*(m+2) := by
  induction m with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨t,low,high⟩ := ih
    by_cases enough : m+1+2 < 2*3^t
    · exact ⟨t,enough,by omega⟩
    · have hit : 2*3^t = m+1+2 := by omega
      refine ⟨t+1, ?_, ?_⟩ <;> rw [Nat.pow_succ, ← Nat.mul_assoc, hit] <;> omega

/-- Remove the integer window length from the discrete threshold bound. The
factor of three accounts exactly for rounding up to the next power of three. -/
theorem span_power_of_ternary_threshold {k W : Nat} (width : 2 ≤ W)
    (threshold : ∀ t : Nat, W < 2*3^t → k^20 ≤ 3^(19*t)) :
    2^19 * k^20 ≤ (3*W)^19 := by
  obtain ⟨t,low,high⟩ := ternary_threshold (W-2)
  rw [show W-2+2 = W by omega] at low high
  calc
    _ ≤ 2^19 * 3^(19*t) := Nat.mul_le_mul_left _ (threshold t low)
    _ = (2*3^t)^19 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t 19]
    _ ≤ _ := Nat.pow_le_pow_left high 19


/-- Eliminate the common positive geometric weight and the period power to
convert the entropy comparison into an integer lower bound on the window length. -/
theorem entropy_power_cut {k S t : Nat} (hk : 0 < k)
    (mass : k^k * (12^k * 7^(S-k))^t ≤ 19^(S*t))
    (calibration : 19^(20*S) ≤ (3^19)^k * (12^k * 7^(S-k))^20) :
    k^20 ≤ 3^(19*t) := by
  let w := 12^k * 7^(S-k)
  have first := Nat.pow_le_pow_left mass 20
  have second := Nat.pow_le_pow_left calibration t
  change (k^k * w^t)^20 ≤ (19^(S*t))^20 at first
  change (19^(20*S))^t ≤ ((3^19)^k * w^20)^t at second
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at first
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at second
  have e : S*t*20 = 20*S*t := by ac_rfl
  rw [e, Nat.mul_comm t 20, Nat.mul_comm k 20] at first
  have bound := Nat.le_trans first second
  have pos : 0 < w^(20*t) := Nat.pow_pos
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 12)) (Nat.pow_pos (by decide : 0 < 7)))
  have bare := Nat.le_of_mul_le_mul_right bound pos
  have e' : 19*(k*t) = (19*t)*k := by ac_rfl
  rw [e', Nat.pow_mul k 20 k, Nat.pow_mul 3 (19*t) k] at bare
  exact (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp bare


set_option maxRecDepth 2048 in
set_option exponentiation.threshold 512 in
/-- The rational density 12/19 gives a uniform exponent 19/20 throughout the
Farey envelope S/k ≤ 401/253. The endpoint certificate uses only integer powers. -/
theorem geometric_weight_calibration {k S : Nat} (low : k ≤ S) (high : 253*S ≤ 401*k) :
    19^(20*S) ≤ (3^19)^k * (12^k * 7^(S-k))^20 := by
  let z := 19^20
  let u := 7^20
  let a := 3^19*12^20
  let r := 401*k-253*S
  have cert : z^401 ≤ a^253 * u^148 := by decide +kernel
  have cmp : u^r ≤ z^r := Nat.pow_le_pow_left (by decide : u ≤ z) r
  have expZ : S*253 + r = 401*k := by dsimp [r]; omega
  have expU : (S-k)*253 + r = 148*k := by dsimp [r]; omega
  have hc := Nat.pow_le_pow_left cert k
  rw [← Nat.pow_mul z 401 k, Nat.mul_pow, ← Nat.pow_mul a 253 k, ← Nat.pow_mul u 148 k] at hc
  have hz : z^(S*253)*z^r ≤ (a^(k*253)*u^((S-k)*253))*z^r := by
    calc
      _ = z^(401*k) := by rw [← Nat.pow_add, expZ]
      _ ≤ a^(253*k)*u^(148*k) := hc
      _ = (a^(k*253)*u^((S-k)*253))*u^r := by
        rw [← expU,Nat.pow_add,Nat.mul_comm 253 k,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ cmp
  have base := Nat.le_of_mul_le_mul_right hz (Nat.pow_pos (by decide : 0 < z))
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow] at base
  have result := (Nat.pow_le_pow_iff_left (by decide : 253 ≠ 0)).mp base
  dsimp only [z,a,u] at result
  rw [← Nat.pow_mul, Nat.mul_pow] at result
  simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using result


open Collatz.Wave1.DiophantineCycles

set_option exponentiation.threshold 512 in
/-- Uniform superlinear lower bound on the span of a nontrivial primitive odd cycle,
in integer powers. Equivalently W ≥ (2/3) k^(20/19). -/
theorem cycle_span_power_twenty {n period k S base W : Nat}
    (positive : 0 < period) (odd : n%2=1) (nontrivial : 1 < n)
    (closed : Collatz.iter period n = n)
    (primitive : ∀ j, 0 < j → j < period → Collatz.iter j n ≠ n)
    (count : (offsets period n).length = k) (halving : halves period n = S)
    (span : ∀ x ∈ oddPhases period n, base ≤ x ∧ x ≤ base+W) :
    2^19*k^20 ≤ (3*W)^19 := by
  have hk : 0 < k := by
    cases period with
    | zero => omega
    | succ period => rw [← count]; simp [offsets, odd]
  have lower : ∀ j < period, Collatz.iter j n % 2 = 1 → 32768 ≤ Collatz.iter j n := by
    intro j _ oj
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨r, hit⟩ := belowBaseHits (by omega : 0 < Collatz.iter j n) (by omega)
    have tri := periodicMeetsOne positive closed
      (show Collatz.iter (j+r) n = 1 by rw [circuitIterAdd, hit])
    omega
  obtain ⟨lo,hi⟩ := cycle_envelope (by omega) closed (by omega) 32768 lower
  rw [count,halving] at lo hi
  obtain ⟨_,upper⟩ := rationalSlopeBounds (a:=84) (b:=53) (c:=401) (d:=253)
    hk (Nat.le_of_lt lo) hi (by decide) (by decide)
  have hs : k ≤ S := by
    have := raw_halving_count (r:=period) (x:=n) (by rw [closed, odd])
    omega
  have big : 1 < k := by
    apply Nat.lt_of_not_ge
    intro sm
    have tri := short_cycle_305 (by omega) closed (by omega) (by omega)
    omega
  have wbig : 2 ≤ W := by
    have h := endpoint_factor_multiplicity (t:=0) (base:=base) (W:=W) (oddPhases period n)
      (phases_distinct closed primitive) (fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2)
      (0,[]) (fun _ _ => rfl) (fun x hx => by simpa [oddWindowTime, Collatz.iter] using span x hx)
    rw [phases_count, count] at h
    simp only [Nat.pow_zero, Nat.mul_one] at h
    omega
  apply span_power_of_ternary_threshold wbig
  intro t tight
  have pack := cycle_geometric_weight_bound (t:=t) (P:=12) (Q:=19)
    positive odd closed primitive count halving span (by decide) (by decide)
  rw [Nat.div_eq_of_lt tight] at pack
  simp only [Nat.add_zero, Nat.one_pow, Nat.one_mul] at pack
  exact entropy_power_cut hk pack (geometric_weight_calibration hs (Nat.le_of_lt upper))

end Collatz.Wave2.CycleRigidity

open Collatz.Wave2.CycleRigidity

#print axioms factor_complexity_span
#print axioms no_tight_repeated_window
#print axioms no_low_complexity_tight_span
#print axioms primitive_cycle_factor_complexity
#print axioms discrepancy_cycle_exclusion
#print axioms same_past_spacing
#print axioms two_sided_spacing
#print axioms two_sided_factor_complexity
#print axioms best_cut_spec
#print axioms optimal_split_factor_complexity
#print axioms uniform_endpoint_packing
#print axioms endpoint_factor_multiplicity
#print axioms anchored_discrepancy_bound
#print axioms anchored_discrepancy_exclusion
#print axioms cyclic_window_halves_sum
#print axioms window_necklace_kraft
#print axioms nat_list_amgm
#print axioms window_weight_amgm
#print axioms cycle_geometric_weight_bound
#print axioms cycle_entropy_span
#print axioms floor_numerator_coprime
#print axioms balanced_gap_gt_one
#print axioms floor_word_no_cycle
#print axioms blockWeight_gcd
#print axioms twoRun_cyclotomic_gcd
#print axioms twoRun_denominator_factor
#print axioms twoRun_numerator_eq
#print axioms odd_block_binomial_coprime
#print axioms odd_two_mark_coprime
#print axioms odd_two_mark_gcd
#print axioms odd_two_mark_denominator
#print axioms repeated_floor_gcd
#print axioms floor_reduced_denominator
#print axioms floor_return_trivial
#print axioms mask_certificate_dvd
#print axioms five_seven_mask_coprime
#print axioms short_cycle_305
#print axioms oneCircuit_equation
#print axioms oneCircuit_parameters
#print axioms oneCircuit_iff_dvd
#print axioms oneCircuit_gap_bound
#print axioms oneCircuit_gap_coprime
#print axioms oneCircuit_lower_bounds
#print axioms oneCircuit_excluded_of_height
#print axioms span_power_of_ternary_threshold
#print axioms entropy_power_cut
#print axioms geometric_weight_calibration
#print axioms cycle_span_power_twenty
