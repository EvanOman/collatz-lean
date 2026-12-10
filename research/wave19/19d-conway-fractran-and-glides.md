# Wave 19D — Conway (1972) Universal Generalized-Collatz Simulation & Exact Frozen-`Collatz.iter` Stopping-Time / Mersenne-Glide Laws

## Summary

Wave 19D delivers **17 kernel-verified public theorems** in `Collatz/Wave19/ConwayFractranAndStoppingBounds.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **9.63 s** wall time, **1.85 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 17/17 public theorems audited via `#print axioms` as subsets of `[propext, Classical.choice, Quot.sound]`), backed by exact `int` verification in `scripts/wave19_19d.py` (**0.07 s** wall time, **15.0 MiB** peak RSS).

Built directly on frozen `Collatz.Statement` (`Collatz.step`, `Collatz.iter`) with only four lightweight Mathlib imports (`Mathlib.Data.Nat.GCD.Basic`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring` — pure elementary `ℕ` arithmetic), Wave 19D establishes two completely orthogonal classical pillars:

1. **Pillar 1 — Conway (1972) Universal Generalized-Collatz Simulation (`CounterMachine → FRACTRAN → GenCollatz`):**
   - Frozen `Collatz.step` / `Collatz.iter` is an exact `GenCollatz` map of modulus `P = 2` with `(a₀, b₀) = (1, 0)` and `(a₁, b₁) = (6, 2)`.
   - Every FRACTRAN program `prog` (with positive denominators) is identically equal at every `n : ℕ` to a **homogeneous** (`b = 0`) `GenCollatz` map of modulus `P = lcm_{r ∈ prog} r.den`.
   - Using a 4-prime pairwise-incomparable tag encoding (`tag S s = 5^(s+1) · 7^(S-s)` for `s < S`, `cleanTag S = 5^(S+1)`), every well-formed Minsky 2-counter machine `M` compiles to a FRACTRAN program `compileCM M` and homogeneous `GenCollatz` map `conwayCollatz M` simulating `M` in exact 1-to-1 lockstep and reducing every halted configuration `(pc, a, b)` to the fixed point `1` in `a + b + 2` cleanup steps.
   - **Main Universality Theorem (`conway_universal_collatz_reach_one`):** For every well-formed 2-counter machine `M` and every input `(a, b : ℕ)`,
     $$\mathrm{cmHalts}\ M\ a\ b \;\Longleftrightarrow\; \exists k \in \mathbb{N},\; \mathrm{genCollatzIter}\ (\mathrm{conwayCollatz}\ M)\ k\ (\mathrm{enc}\ |M|\ 0\ a\ b) = 1.$$
   - Concrete certified `GenCollatz` instances (`addMachine`, `toggleMachine`, `divergeMachine`) exhibit all three orbit behaviors: reaching `1`, nontrivial periodic cycles (`{245, 175}`), and strict monotonic divergence (`2^k · enc → ∞`).

2. **Pillar 2 — Exact Frozen-`Collatz.iter` Total-Stopping-Time Lower Bounds, Mersenne Glides & Unbounded Excursion Ratios:**
   - Along any frozen `Collatz.iter` trajectory, `3^(oddSteps k n) · n ≤ 2^(evenSteps k n) · Collatz.iter k n` (strictly `<` whenever `oddSteps k n > 0`), yielding `n ≤ 2^k`, `3^(oddSteps k n) · n ≤ 2^(k - oddSteps k n)`, and `6^(oddSteps k n) · n ≤ 2^k` whenever `Collatz.iter k n = 1` (strictly `<` for every odd `n > 1`).
   - **Exact 2-Adic Congruence & Mersenne Glides:** For every `m ≥ 1` and `t : ℕ`, `n = t · 2^m + (2^m - 1)` satisfies `Collatz.iter (2j) n = 3^j (t + 1) 2^(m - j) - 1` for all `j ≤ m`, peaks at `Collatz.iter (2m) n = 3^m (t + 1) - 1` with `oddSteps (2m) n = m`, and stays strictly above `n` for every `1 ≤ u ≤ 2m`.
   - **Unbounded Excursion Ratios & Stopping Times:** For every `C : ℕ`, `m = 2(C + 1)` yields odd `n = 2^m - 1` with `C · n < Collatz.iter (2m) n`. For every `B : ℕ`, odd `n = 2^(B + 2) - 1` satisfies `n ≤ Collatz.iter k n` and `Collatz.iter k n ≠ 1` for all `k ≤ 2B`.
   - **Sharper Mersenne Total-Stopping-Time Lower Bound:** For every `m ≥ 2` and `Collatz.iter k (2^m - 1) = 1`, `2m < k`, `m ≤ oddSteps k (2^m - 1)`, `3^m (2^m - 1) < 2^(k - m)`, `6^m (2^m - 1) < 2^k` (asymptotically `k > (2 + log₂ 3) m ≈ 3.585 · log₂ n`), `7m ≤ 2k` (tight at `m = 2, n = 3, k = 7`), and `7m < 2k` for all `m ≥ 3`.

---

## Pillar 1 — Conway (1972) Universal Generalized-Collatz Simulation

### Architecture & Proof Highlights

1. **Exact Homogeneous FRACTRAN-to-`GenCollatz` Compilation (`fractran_is_generalized_collatz`):**
   Given `prog : FractranProg` with positive denominators `r.den > 0`, let `P = prog.foldl (fun acc r => Nat.lcm acc r.den) 1`. Since `r.den ∣ P` for every rule `r ∈ prog`, divisibility depends purely on `n % P` (`r.den ∣ n % P ↔ r.den ∣ n`). Defining `a(rem)` as `r.num * (P / r.den)` for the first matching rule (else `P`) and `b(rem) = 0`, an elementary list induction proves the exact multiplicative identity
   $$a(n \bmod P) \cdot n = P \cdot \mathrm{fractranStep}\ \mathrm{prog}\ n$$
   for all `n : ℕ`. This simultaneously proves exact divisibility `P ∣ a(n % P) * n + 0` and exact step equality `genCollatzStep (ofFractran prog) n = fractranStep prog n`.

2. **4-Prime Pairwise-Incomparable State Tags (`conway_tag_incomparability`):**
   For an `S`-state machine, setting `tag S s = 5^(s+1) · 7^(S-s)` (`s < S`) and `cleanTag S = 5^(S+1)` ensures:
   - Every tag is coprime to `2` and `3`, separating control state cleanly from register exponents `2^a · 3^b`.
   - For `s₁, s₂ < S`, `tag S s₁ ∣ tag S s₂ ↔ s₁ = s₂` (opposite monotonicity of the `5`- and `7`-exponents).
   - Every running tag has `7 ∣ tag S s` (`S - s ≥ 1`), whereas `7 ∤ cleanTag S`; conversely `5^(S+1) ∣ cleanTag S`, whereas `5^(S+1) ∤ tag S s`. Thus running rules never fire on `cleanEnc S a b`, cleanup rules never fire on `enc S s a b`, and every rule denominator is divisible by `5`, making `1` an automatic fixed point.

3. **Exact Lockstep Simulation & Halting-to-Reach-1 Reduction (`conway_counter_machine_to_fractran`, `conway_universal_collatz_reach_one`):**
   - On any non-halted state `(pc, a, b)` (`pc < S`), `compileCM M` skips all rules for `s' ≠ pc` and executes the 1 or 2 rules for `pc` in exact 1-to-1 lockstep with `cmStep M`.
   - On any halted state `(pc, a, b)`, one step maps `enc S pc a b ↦ cleanEnc S a b`, followed by `a` applications of `(cleanTag S, 2 · cleanTag S)`, `b` applications of `(cleanTag S, 3 · cleanTag S)`, and one application of `(1, cleanTag S)` to reach `1` in exactly `a + b + 2` steps.
   - Conversely, if `¬ cmHalts M a b`, lockstep simulation holds for all `k : ℕ`, so every iterate has the form `enc S pc_k a_k b_k` (divisible by `5`, hence `≠ 1`).

4. **Certified Concrete `GenCollatz` Instances & Meta-Barrier (`conway_concrete_programs_and_behaviors`):**

| Machine | Definition | Rules / Modulus `P` | Certified Behavior |
| :--- | :--- | :--- | :--- |
| `standardCollatz` | `P = 2`, `(a₀,b₀)=(1,0)`, `(a₁,b₁)=(6,2)` | `P = 2` | Identical to frozen `Collatz.step` / `Collatz.iter` |
| `addMachine` | `[decJump a 2 1, inc b 0, halt]` | 7 rules, `P = 1,286,250` | Halts at `(2, 0, a + b)` in `2a + 1` steps; reaches `1` in `3a + b + 3` steps for all `a, b` |
| `toggleMachine` | `[decJump a 1 1, decJump a 0 0]` | 7 rules, `P = 36,750` | Exact nontrivial 2-cycle `{245, 175}`; never reaches `1` |
| `divergeMachine` | `[inc a 0]` | 4 rules, `P = 1,050` | Strict monotonic divergence `2^k · enc 1 0 a b → ∞`; never reaches `1` |

This establishes a formal meta-barrier: any proof of `Collatz.Conjecture` cannot treat `Collatz.step` merely as an opaque `GenCollatz` map (whose reach-1 problem is universally as hard as Minsky 2-counter-machine halting and admits both nontrivial cycles and diverging orbits); it must exploit rigid arithmetic structure specific to `P = 2`, `(a₀, b₀) = (1, 0)`, `(a₁, b₁) = (6, 2)`.

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `standard_collatz_is_gen_collatz` | `standardCollatz` (`P = 2`, `(1,0)`, `(6,2)`) satisfies `genCollatzStep standardCollatz n = Collatz.step n` and `genCollatzIter standardCollatz k n = Collatz.iter k n`. |
| `fractran_is_generalized_collatz` | For every `prog : FractranProg`, `ofFractran prog` has `P = progLcm prog`, `b = 0`, `genCollatzStep = fractranStep`, and `genCollatzIter = fractranIter`. |
| `conway_tag_incomparability` | Coprimality of `tag S s` and `cleanTag S` to `2` and `3`, `tag S s₁ ∣ tag S s₂ ↔ s₁ = s₂`, and `¬ tag S s ∣ cleanTag S ∧ ¬ cleanTag S ∣ tag S s`. |
| `conway_counter_machine_to_fractran` | Exact 1-to-1 single-step & prefix lockstep simulation for `CMWellFormed M`, exact `a + b + 2`-step cleanup from halted states to `1`, and `1`-fixpoint invariance. |
| `conway_universal_collatz_reach_one` | For every `CMWellFormed M` and `a b : ℕ`, `cmHalts M a b ↔ ∃ k, genCollatzIter (conwayCollatz M) k (enc M.length 0 a b) = 1` (and equivalently for `fractranIter`). |
| `conway_adder_reaches_one` | `CMWellFormed addMachine`, `cmRun addMachine (2*a+1) ⟨0,a,b⟩ = ⟨2,0,a+b⟩`, `cmHalts addMachine a b`, and `genCollatzIter (conwayCollatz addMachine) (3*a+b+3) (enc 3 0 a b) = 1`. |
| `conway_diverger_unbounded` | `CMWellFormed divergeMachine`, `¬ cmHalts`, exact `2^k · enc 1 0 a b` growth, strict monotonicity, unboundedness, and `∀ k, iter ≠ 1`. |
| `conway_toggle_nontrivial_cycle` | `CMWellFormed toggleMachine`, `¬ cmHalts toggleMachine 0 0`, exact period-2 cycle `245 ↔ 175`, and `∀ k, iter ≠ 1`. |
| `conway_concrete_programs_and_behaviors` | Combined trichotomy & contrast theorem packaging `standardCollatz`, universal Minsky simulation, and certified reach-1, 2-cycle, and diverging `GenCollatz` maps. |

---

## Pillar 2 — Exact Frozen-`Collatz.iter` Stopping-Time Bounds & Mersenne Glides

### Proof Highlights & Numerical Verification

1. **Exact Step-Balance Product Inequality (`collatz_iter_step_balance`, `total_stopping_time_exact_lower_bound`):**
   Tracking `oddSteps k n` and `evenSteps k n = k - oddSteps k n` directly on frozen `Collatz.iter`, each even step multiplies the `2`-power by `2` with exact equality `2(n/2) = n`, while each odd step replaces `n` by `3n + 1 > 3n`, producing a strict inequality whenever `oddSteps k n > 0`:
   $$3^{\mathrm{oddSteps}(k, n)} \cdot n \;\le\; 2^{\mathrm{evenSteps}(k, n)} \cdot \mathrm{Collatz.iter}\ k\ n \qquad (<\text{ whenever }\mathrm{oddSteps}(k, n) > 0).$$
   At `Collatz.iter k n = 1`, multiplying by `2^(oddSteps k n)` immediately gives `6^(oddSteps k n) · n ≤ 2^k` (strictly `<` for every odd `n > 1`), showing every odd step adds strictly more than `1 + log₂ 3 ≈ 2.585` to the total stopping time.

2. **Exact Mersenne & 2-Adic Congruence Glides (`mersenne_congruence_glide`, `mersenne_exact_rise`):**
   Every two steps map `a · 2^(r+1) - 1 ↦ 2(3a · 2^r - 1) ↦ 3a · 2^r - 1` (1 odd step + 1 even step). Inducting on `j ≤ m` yields the exact closed form for the entire congruence class `n = t · 2^m + (2^m - 1) ≡ 2^m - 1 (mod 2^m)`:
   $$\mathrm{Collatz.iter}\ (2j)\ n = 3^j (t + 1) 2^{m - j} - 1, \qquad \mathrm{Collatz.iter}\ (2m)\ n = 3^m (t + 1) - 1, \qquad \mathrm{oddSteps}\ (2m)\ n = m,$$
   staying strictly above `n` for every `1 ≤ u ≤ 2m`.

3. **Unbounded Excursions & Sharper Mersenne Stopping-Time Lower Bounds (`unbounded_collatz_glide_ratio`, `unbounded_terras_stopping_time`, `mersenne_total_stopping_time_lower`):**
   - For any `C : ℕ`, choosing `m = 2(C + 1)` gives `C · 2^m < 2^(C+1) · 4^(C+1) = 8^(C+1) < 9^(C+1) = 3^m`, so `n = 2^m - 1` achieves `C · n < 3^m - 1 = Collatz.iter (2m) n`.
   - For any `m ≥ 2` with `Collatz.iter k (2^m - 1) = 1`, staying above `2^m - 1 > 1` for all `u ≤ 2m` forces `k > 2m`, hence `oddSteps k (2^m - 1) ≥ m` and therefore `6^m (2^m - 1) < 2^k`. For `m ≥ 3`, `7 · 2^m ≤ 8(2^m - 1)` and `64 · 8^m < 49 · 9^m` yield `2^(7m) = 128^m < (6^m (2^m - 1))^2 < 2^(2k)`, proving `7m < 2k` (and `7m ≤ 2k` for all `m ≥ 2`, sharp at `m = 2, n = 3, k = 7`):

| `m` | `n = 2^m - 1` | True `k(n)` | `oddSteps(k, n)` | Bound `⌈log₂(6^m · n)⌉` | `2k` vs `7m` | `k / m` |
| ---: | ---: | ---: | ---: | ---: | :---: | ---: |
| 2 | 3 | 7 | 2 | 7 | `14 ≥ 14` | 3.500 |
| 3 | 7 | 16 | 5 | 11 | `32 > 21` | 5.333 |
| 4 | 15 | 17 | 5 | 15 | `34 > 28` | 4.250 |
| 5 | 31 | 106 | 39 | 18 | `212 > 35` | 21.200 |
| 8 | 255 | 47 | 15 | 29 | `94 > 56` | 5.875 |
| 12 | 4,095 | 157 | 56 | 44 | `314 > 84` | 13.083 |
| 15 | 32,767 | 129 | 44 | 54 | `258 > 105` | 8.600 |

### Pillar 2 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `collatz_iter_step_balance` | `oddSteps k n + evenSteps k n = k` and `3^(oddSteps k n) · n ≤ 2^(evenSteps k n) · Collatz.iter k n` (strictly `<` when `0 < oddSteps k n`). |
| `total_stopping_time_exact_lower_bound` | For `n ≥ 1` with `Collatz.iter k n = 1`: `n ≤ 2^k`, `3^(oddSteps k n) · n ≤ 2^(k - oddSteps k n)`, `6^(oddSteps k n) · n ≤ 2^k` (strict `<` when `0 < oddSteps k n`, and whenever `n > 1` is odd). |
| `mersenne_congruence_glide` | For `m ≥ 1`, `t : ℕ`, `n = t · 2^m + (2^m - 1)`: exact `Collatz.iter (2j) n = 3^j (t+1) 2^(m-j) - 1`, `Collatz.iter (2m) n = 3^m (t+1) - 1`, `oddSteps (2m) n = m`, and `n < Collatz.iter u n` for all `1 ≤ u ≤ 2m`. |
| `mersenne_exact_rise` | `t = 0` specialization for `n = 2^m - 1`: exact `3^j · 2^(m-j) - 1`, peak `3^m - 1`, `oddSteps (2m) = m`, and strict stay-above for `1 ≤ u ≤ 2m`. |
| `unbounded_collatz_glide_ratio` | `∀ C, ∃ n k, 1 ≤ n ∧ n % 2 = 1 ∧ C * n < Collatz.iter k n`. |
| `unbounded_terras_stopping_time` | `∀ B, ∃ n, 1 < n ∧ n % 2 = 1 ∧ ∀ k ≤ 2 * B, n ≤ Collatz.iter k n ∧ Collatz.iter k n ≠ 1`. |
| `mersenne_total_stopping_time_lower_pos_step` | For `m ≥ 1`, `k ≥ 1`, `Collatz.iter k (2^m - 1) = 1`: `2m < k`, `m ≤ oddSteps`, `3^m(2^m - 1) < 2^(k - m)`, and `6^m(2^m - 1) < 2^k`. |
| `mersenne_total_stopping_time_lower` | For `m ≥ 2`, `Collatz.iter k (2^m - 1) = 1`: `2m < k`, `m ≤ oddSteps`, `3^m(2^m - 1) < 2^(k - m)`, `6^m(2^m - 1) < 2^k`, `7m ≤ 2k`, and `m ≥ 3 → 7m < 2k`. |

---

## Verification & Hygiene Audit

- **Lean kernel check:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave19/ConwayFractranAndStoppingBounds.lean` → **exit 0**, **9.63 s** wall time, **1.85 GiB** peak RSS (`1,936,012 KiB`), **0 errors**, **0 warnings**.
- **Axiom audit (`#print axioms` on all 17/17 public theorems):**
  - `[propext, Quot.sound]`: `standard_collatz_is_gen_collatz`, `fractran_is_generalized_collatz`, `collatz_iter_step_balance`.
  - `[propext, Classical.choice, Quot.sound]`: all remaining 14 public theorems.
  - Zero `sorryAx`, zero `native_decide`, zero custom axioms.
- **Python verification:** `timeout 30 /usr/bin/time -v python3 scripts/wave19_19d.py` → **exit 0**, **0.07 s** wall time, **15.0 MiB** peak RSS (`15,360 KiB`).
- **Frozen-file integrity:** Zero edits outside the three owned Wave 19D files.
