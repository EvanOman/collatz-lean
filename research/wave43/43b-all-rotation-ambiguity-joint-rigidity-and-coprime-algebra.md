# Wave 43B: All-Rotation Proper-Conductor Ambiguity (Test 29), Exact Joint-Vector Rigidity Phase Transition (Test 30), Coprime Sparse-Lag / Unequal-Power Algebra, & `9/8` Innovation / `o(T)`-Run Symbolic Survivor

- **Lean module:** `Collatz/Wave43/AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean` (`29` public theorems/lemmas, `46` public definitions, `50` private helper lemmas/theorems, `3` private definitions, `5,164` lines, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, targeted imports only, all `29/29` EOF `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`, build time `3:03.15`, peak RSS `9,383,332 KiB` (`8.95 GiB`) under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave43_43b.py` (`601` lines, exact arbitrary-precision verification of Test 29 `K = 68` across all `32 × 68` rotations, Test 29 coprime ceiling lift `K = 54248609478615175433, S = 85982011739871325053`, Test 29 binary `{1, 2}` semiprimes `M = 5 · 409` and `M = 5 · 6553`, Test 30 `K = 514, S = 815, M = 7 · 17 · 41 = 4879` across all `8 × 514` joint vectors mod `7, 17, 41`, coprime sparse-lag and unequal-power algebraic identities, `9/8` innovation `2`-adic valuation `v_2 = 3T`, explicit `survWord` run counts / max runs / max repeated substrings up to `T = 3500`, frozen `Statement.lean` SHA-256 check, and automated zero-leak hygiene audit, exit code `0`)
- **Frozen Statement Anchor:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

`Collatz.Conjecture` remains **OPEN** — neither proved nor disproved.

---

## 1. Executive Summary

Building directly on Wave 41B (`CyclotomicResultantPrimorialAndOrderedReflection.lean`), Wave 42B (`RotationInvariantsGrowingBlockAndRedTeam.lean`), Wave 39B (`AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean`), and `ContinuedFractionsAndWords.lean`, Wave 43B formalizes **three brand-new unconditional global pillars** with zero custom axioms:

1. **Pillar 1 — Test 29: Global All-Rotation Proper-Conductor Marginal Ambiguity:**
   - **Part 1A (`K = 68, S = 108, M = 1015513 = 71 · 14303` Seed):** Establishes that **marginal proper-conductor distributions across ALL rotations `j : Fin K` simultaneously** STILL cannot detect `0 mod M` — even in the high-order regime where every letter is strictly below `ord_p(2)` (`max letter = 8 < 35 = ord_{71}(2) < 7151 = ord_{14303}(2)`)! Across two `16`-word primitive strict Raney ensembles `test29A` (even parity) and `test29B` (odd parity), ONLY `e = allFalse ∈ A` hits `0 mod M`, `Q(B) ≡ 682513 - Q(A) (mod M)` at rotation `0`, YET **`test29A.map (fun w => rotProjLen 3 p 68 w j) = test29B.map (fun w => rotProjLen 3 p 68 w j)` for EVERY `j : Fin 68` and BOTH `p ∈ {71, 14303}`** (`test29_orders_and_seed_properties`, `test29_all_68_rotations_marginal_ambiguity`).
   - **Part 1B (Infinitely Many Coprime Ceiling Signatures at `M = 71 · 14303`):** Using Stern-Brocot / continued-fraction unimodular convergents of `log₂ 3` (`stern_brocot_log23_unimodular`, `coprime_shift_exists`, `coprime_ceiling_corridor_prepend_lift`) modulo `L₀ = lcm(ord_M(2), ord_M(3)) = 250285`, lifts the `K = 68` seed by prepending `1^A ++ 2^B` to **infinitely many coprime ceiling-corridor signatures `(K, S)`** (`Nat.Coprime K S`, `3^K < 2^S < 2 · 3^K`, `(K, S) ≡ (68, 108) (mod 250285)`) with identical mod-`71` and mod-`14303` marginals at **every rotation `j : Fin K`**, while `0 ∈ Q(A) mod M` and `0 ∉ Q(B) mod M` (`test29_infinite_coprime_ceiling_ambiguity`).
   - **Part 1C (Unbounded Semiprime Targets `M = 5 q` Using Binary `{1, 2}` Letters Alone):** Proves unconditionally that for every `Q₀`, there exists a prime `q > Q₀` with `5 ∥ 2^s - 3`, `q ∣ 2^s - 3` (`exists_prime_dvd_two_pow_sub_three_exact_five`), a coprime ceiling signature `(K, S)` with `5q ∣ 2^S - 3^K`, and two `16`-word primitive strict Raney ensembles using **ONLY binary letters `{1, 2}`** (`2 < ord_5(2) = 4` and `2 < ord_q(2)`) whose mod-`5` and mod-`q` marginals match at **every rotation `j : Fin K`**, while `0 ∈ Q(A) mod (5q)` and `0 ∉ Q(B) mod (5q)` (`test29_unbounded_binary_semiprime_ambiguity`).

2. **Pillar 2 — Test 30: Exact Joint Rotation-Vector Rigidity Phase Transition:**
   - **Part 2A (POSITIVE GLOBAL THEOREM — High-Order Joint Rigidity):** Upgrades Test 29's marginal barrier to the exact sharp dichotomy! For **any** odd multiplier `q ≥ 3`, **any** length `K ≥ 1`, and **any** squarefree composite modulus `M = ∏_{p ∈ P} p` (`M ∣ |cycD q w|`), if every letter of every word in `A ∪ B` satisfies **`v < orderOf (2 : ZMod p)` for every `p ∈ P`**, and `A, B` have identical **joint rotation-vector multisets** `A.map (rotProjLen q p K) = B.map (rotProjLen q p K)` at every `p ∈ P`, then **`A` and `B` have identical non-`0`-mod-`M` submultisets AND the EXACT SAME count of words divisible by `M`**: `(A.filter (M ∣ |cycQ q ·|)).card = (B.filter (M ∣ |cycQ q ·|)).card` (`high_order_joint_rotation_rigidity`).
   - **Part 2B (NEGATIVE BARRIER — Sharpness of the `v < ord_p(2)` Threshold at Coprime `(K, S, M) = (514, 815, 7 · 17 · 41)`):** Proves that the `v < ord_p(2)` hypothesis of Part 2A is **strictly necessary**! Constructs the explicit `8`-word switch family `test30Word` (`4` even-parity words `test30A` vs `4` odd-parity words `test30B`) at coprime ceiling signature `K = 514, S = 815`, `M = 4879 = 7 · 17 · 41` (`ord_7(2) = 3`, `ord_{17}(2) = 8`, `ord_{41}(2) = 20`), with all `8` words primitive and strict Raney, unique `0 mod 4879` witness `(false, false, false) ∈ A` (`1` vs `0`), **YET `test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514)` IDENTICALLY across all `514` rotations jointly at EVERY prime `p ∈ {7, 17, 41}`** (`rotProjLen_eq_of_eq_zero_and_two_pow_eq`, `test30_coprime_514_joint_vector_counterexample`).

3. **Pillar 3 — Coprime Sparse-Lag & Unequal-Power Exact Algebra + `9/8` Innovation & Explicit `o(T)`-Run Symbolic Survivor:**
   - **Part 3A.1 (Coprime Sparse-Lag Identity & Unconditional Nonvanishing):** Proves the exact cleared integer sparse-lag identity for arbitrary lag `1 ≤ r < K` and shift `u` (`sparse_lag_exact_identity`, both `ℕ` and `ℤ` forms) AND proves **unconditional nonvanishing `sparseLagSum a r u ≠ 0`** whenever there is at least one mismatch `Δ_r(i) ≠ u` via unique lowest `2`-adic valuation at the first mismatch (`sparse_lag_unconditional_nonvanishing`).
   - **Part 3A.2 (Coprime Unequal-Power Telescoping & Nonzero Internal-Boundary Sum):** For any unequal-power word `a = B_0^{n_0} ++ ... ++ B_{J-1}^{n_{J-1}}`, proves the exact cleared geometric-series Abel telescoping identity `Π · C(a) = D(a) · F_0 + internalBdrySum` (`unequal_power_telescoping_identity`) AND proves **`internalBdrySum ≠ 0` unconditionally** whenever `Nat.Coprime a.length a.sum` and `(B 0).length < a.length` (`unequal_power_internal_boundary_nonzero`).
   - **Part 3B.1 (`9/8` Innovation Identity & Exact `v_2 = 3T`):** Proves the cleared integer innovation identity `9^T (u_0 + b_0) + ∑_{r=1}^{T-1} 9^{T-r} 8^r (b_r - b_{r-1}) = 8^T (u_T + b_{T-1})` (`nine_eighths_innovation_cleared_sum_identity`) AND exact `2`-adic valuation **`multiplicity 2 |LHS| = 3 T`** (together with `2^{3T} ∣ LHS`, `¬ 2^{3T+1} ∣ LHS`, and `Odd (u_T + b_{T-1})`) at every innovation transition `b_T ≠ b_{T-1}` (`nine_eighths_innovation_exact_two_adic_val`).
   - **Part 3B.2 (Explicit Marker-Delimited Binary-Integer Survivor `survWord : ℕ → Bool`):** Constructs the explicit alternating-run word `survWord` with block runs `1, 3 + ℓ_k + d_0, ..., 3 + ℓ_k + d_{ℓ_k - 1}` for `k = 1, 2, 3, ...`, and proves all three symbolic-survivor bounds unconditionally:
     1. `runCount survWord T = o(T)` (`Tendsto (fun T => (runCount survWord T : ℝ) / T) atTop (nhds 0)`, `survWord_runCount_little_o`),
     2. `maxRunLen survWord T = O(log T)` (`survWord_maxRunLen_O_log`, explicit constant `12 / log 2`),
     3. `maxRepeatedSubstrLen survWord T = O((log T)^2)` (`survWord_maxRepeatedSubstrLen_O_log_sq`, explicit constant `180 / (log 2)^2`, via marker-delimited block uniqueness).

---

## 2. Pillar 1 — Test 29: All-Rotation Proper-Conductor Marginal Ambiguity

### 2.1 Structural Mechanism (`intact_switch_rotProj_eq`)

In Wave 42B's Test 27 analysis, a single switch per prime collapsed at rotation `j = 2` because rotating inside a switch broke its prefix-sum alignment mod `ord_p(2)`. Test 29 defeats **every rotation simultaneously** by placing **3 independent mod-`p_1` switches** and **2 independent mod-`p_2` switches** at disjoint intervals:

- Any cyclic cut `j ∈ Fin K` cuts through **at most one** of the 5 switch blocks (since the 5 switch intervals are pairwise disjoint!).
- Therefore, for each prime `p ∈ {p_1, p_2}`, at least one of its own switch blocks stays **completely intact** (uncut) inside `a.rotate j`!
- By `intact_switch_rotProj_eq`, flipping an intact switch whose `cycQ` difference is `0 mod p` and whose length and sum are invariant leaves `(cycQ 3 (w.rotate j) : ZMod p)` **strictly invariant**!
- Because flipping a single bit of `e : Fin 5 → Bool` is a parity-reversing involution (`evenMask5 ↔ oddMask5`), the mod-`p` residue multisets of `A` and `B` coincide at **every rotation `j : Fin K`**!

### 2.2 Part 1A Exact Seed Parameters (`K = 68, S = 108, M = 1015513 = 71 · 14303`)

- **Word family:** `w(e) = 1^{27} ++ sw1(e 0) ++ sw1(e 1) ++ sw1(e 2) ++ sw2(e 3) ++ sw2(e 4) ++ [1,1,1,1,1,1,1,1, 2, 1,1,1,1, 2,1,8,4,4]`
- **Switches:**
  - `sw1 false = [1, 1, 6]`, `sw1 true = [3, 4, 1]` (`len = 3, sum = 8`, `Q(true) - Q(false) = 142 = 2 · 71`)
  - `sw2 false = [1, 1, 1, 1, 1, 5, 2]`, `sw2 true = [4, 3, 1, 1, 1, 1, 1]` (`len = 7, sum = 12`, `Q(true) - Q(false) = 28606 = 2 · 14303`)
- **Verified algebraic data (`test29_orders_and_seed_properties`, `test29_all_68_rotations_marginal_ambiguity`):**
  - `71` and `14303` are prime, `M = 1015513 = 71 · 14303`, `ord_{71}(2) = 35`, `ord_{14303}(2) = 7151`, `ord_M(2) = ord_M(3) = L₀ = 250285`.
  - Every `w(e)` has `length = 68`, `sum = 108`, `3^{68} < 2^{108} < 2 · 3^{68}`, `M ∣ 2^{108} - 3^{68}`, `max letter = 8 < 35 < 7151`, is strictly Raney, and is primitive (unique occurrence of `8` at index `65`).
  - Exact residue formula: `cycQ 3 (w e) ≡ 698072·e₀ + 224786·e₁ + 589229·e₂ + 128727·e₃ + 57212·e₄ (mod 1015513)`.
  - Unique `0 mod M` word: `e = allFalse ∈ A`; reflection `Q(w (not e)) ≡ 682513 - Q(w e) (mod M)` (`698072 + 224786 + 589229 + 128727 + 57212 ≡ 682513 (mod 1015513)`).
  - **All `68` rotations match mod `71` and mod `14303`**, whereas (per Pillar 2A and confirmed by `scripts/wave43_43b.py`) the full **joint 68-rotation vectors** strictly separate `A` and `B` mod `71` and mod `14303`!

### 2.3 Part 1B Coprime Ceiling Corridor Lift & Part 1C Unbounded Binary `{1, 2}` Semiprimes

- **Part 1B (`test29_infinite_coprime_ceiling_ambiguity`):** For every `N`, there exist `(K, S)` with `K ≥ N`, `Nat.Coprime K S`, `3^K < 2^S < 2 · 3^K`, `K ≡ 68 [MOD 250285]`, `S ≡ 108 [MOD 250285]`, and `A, B` (`16` vs `16` primitive strict Raney ceiling-corridor words formed by prepending `1^{A₀} ++ 2^{B₀}` with `L₀ ∣ A₀, B₀`, so `cycQ 3 (1^{A₀} ++ 2^{B₀}) ≡ 0 (mod M)`) preserving `0 ∈ Q(A) mod M`, `0 ∉ Q(B) mod M`, and matching marginals at **every `j : Fin K`** for both `p = 71` and `p = 14303`. Concrete verified witness in `scripts/wave43_43b.py`:
  - `K = 54248609478615175433`, `S = 85982011739871325053`, `gcd(K, S) = 1`, `S - K · log₂ 3 ≈ 0.000510 ∈ (0, 1)`, `M ∣ 2^S - 3^K`.
- **Part 1C (`exists_prime_dvd_two_pow_sub_three_exact_five`, `test29_unbounded_binary_semiprime_ambiguity`):**
  - Choosing `s = 4t + 3` (`s ≡ 3 (mod 4)`) with `2^{4t + 3} ≡ 8 ≡ 3 (mod 5)` and `v_5(2^s - 3) = 1` (by taking `t ≡ 2 (mod 5)`, i.e., `s = 20m + 11`, where `2^{11} - 3 = 2045 = 5 · 409`, so `2^{20m + 11} - 3 ≡ 2045 ≡ 20 (mod 25)`), choosing `m` coprime to `∏_{p ≤ Q₀} (p - 1)` guarantees every prime divisor `q ∣ (2^s - 3)/5` satisfies `q > Q₀` (and `q ≥ 7`, `ord_q(2) ≥ 3 > 2`).
  - Pure binary `{1, 2}` switches:
    - Mod-`5` switch (`len = 3, sum = 4`): `binSw5 false = [1, 1, 2]`, `binSw5 true = [2, 1, 1]`, `ΔQ = 5` (`5 ∣ ΔQ`, `q ∤ ΔQ`).
    - Mod-`q` switch (`len = q(2q - 2), sum = q(3q - 3)`): `binSwQ q false = ([1, 2] ++ 1^{q-2} ++ 2^{q-2})^q`, `binSwQ q true = ([2, 1] ++ 1^{q-2} ++ 2^{q-2})^q`, `ΔQ ≡ q · 1 ≡ 0 (mod q)` and `ΔQ ≢ 0 (mod 5)`.
  - Appending `M` universal binary `{1, 2}` tuning blocks (`U_0, U_1` with `gcd(ΔQ(U), 5q) = 1`) and wrapping with `1^{pad1} ++ ... ++ 2^{pad2}` hits `0 mod 5q` uniquely at `e = allFalse`, achieves strict Raney with `5S > 8K`, and lifts via `coprime_ceiling_corridor_prepend_lift` into infinitely many coprime ceiling signatures using **exclusively `{1, 2}` letters**! Verified concretely in `scripts/wave43_43b.py` at `s = 11` (`q = 409, M = 2045`) and `s = 15` (`q = 6553, M = 32765`).

---

## 3. Pillar 2 — Test 30: Exact Joint Rotation-Vector Rigidity Phase Transition

| Regime | Hypothesis on Letters vs `ord_p(2)` | Observable Matched Across `p ∈ P` | Can `0 mod M` Counts Differ? | Formalized Result |
|---|---|---|---|---|
| **Marginal all-rotations** | `max a_j < ord_p(2)` (high order) | `∀ p ∈ P, ∀ j : Fin K`, marginal multiset at `j` | **YES** (`1` vs `0`) | Pillar 1 (`test29_*`, even with binary `{1, 2}` letters!) |
| **Joint full-vector, high order** | **`∀ w ∈ A ∪ B, ∀ v ∈ w, v < ord_p(2)`** | `∀ p ∈ P`, full vector multiset `map (rotProjLen q p K)` | **NO (RIGID!)** | **Part 2A (`high_order_joint_rotation_rigidity`)** |
| **Joint full-vector, low order** | `max a_j ≥ ord_p(2)` (`41, 61, 25 > 3, 8, 20`) | `∀ p ∈ {7, 17, 41}`, full 514-vector multiset | **YES** (`1` vs `0`) | **Part 2B (`test30_coprime_514_joint_vector_counterexample`)** |

### 3.1 Part 2A Proof Sketch (`high_order_joint_rotation_rigidity`)

For each prime `p ∈ P`, filter `A` and `B` to words with `p ∤ |cycQ q w|` (equivalently `rotProjLen q p K w ≠ 0`). Because `A.map (rotProjLen q p K) = B.map (rotProjLen q p K)`, the nonzero filtered projections match:
`(A.filter (¬ p ∣ |Q|)).map (rotProjLen q p K) = (B.filter (¬ p ∣ |Q|)).map (rotProjLen q p K)`.
By Wave 42B's `rotProj_prime_word_recovery`, the map `rotProjLen q p K` is **injective** on all words in `(A + B).filter (¬ p ∣ |Q|)` (since every letter is `< ord_p(2)`!). Therefore:
`A.filter (¬ p ∣ |Q|) = B.filter (¬ p ∣ |Q|)` for **every** `p ∈ P`!
Since `M = ∏_{p ∈ P} p` is squarefree, `¬ M ∣ |Q| ↔ ∃ p ∈ P, ¬ p ∣ |Q|`; hence for every word `w` with `¬ M ∣ |Q|`, picking a witness `p ∈ P` with `¬ p ∣ |Q(w)|` yields `A.count w = B.count w`. Thus `A.filter (¬ M ∣ |Q|) = B.filter (¬ M ∣ |Q|)`, and subtracting from `A.card = B.card` forces **`(A.filter (M ∣ |Q|)).card = (B.filter (M ∣ |Q|)).card`**!

### 3.2 Part 2B Sharp Counterexample (`K = 514, S = 815, M = 7 · 17 · 41 = 4879`)

- **Word family (`8` words, `e : Fin 3 → Bool`):**
  `test30Word e = 1^{301} ++ swA(e 0) ++ swB(e 1) ++ swC(e 2) ++ 1^{204} ++ [69, 27, 84]`
  with `swA = ([1, 41], [41, 1])`, `swB = ([1, 61], [61, 1])`, `swC = ([1, 25], [25, 1])`.
- **Exact residue formula mod `4879`:**
  `cycQ 3 (test30Word e) ≡ 2091·e₀ + 861·e₁ + 238·e₂ (mod 4879)`, where:
  - `2091 = 51 · 41` (`≡ 0 mod 41`, `41 - 1 = 40 = 2 · ord_{41}(2)`),
  - `861 = 123 · 7` (`≡ 0 mod 7`, `61 - 1 = 60 = 20 · ord_7(2)`),
  - `238 = 14 · 17` (`≡ 0 mod 17`, `25 - 1 = 24 = 3 · ord_{17}(2)`).
- **Zero-brute-force kernel proof (`rotProjLen_eq_of_eq_zero_and_two_pow_eq`):** Flipping `swB` (`e 1`) preserves BOTH `cycQ 3 (w e) mod 7` AND `(2 : ZMod 7) ^ w[j]` at **every** `j : Fin 514`, so by the step law `(2)^w[j] · rotProj (j + 1) = 3 · rotProj j`, the **entire 514-coordinate vector `rotProjLen 3 7 514 (w e)` is invariant under `flipBit3 1`**! Symmetrically `flipBit3 2` leaves `rotProjLen 3 17 514` invariant, and `flipBit3 0` leaves `rotProjLen 3 41 514` invariant! Since each bit flip swaps `evenMask3 ↔ oddMask3`, `test30A` and `test30B` have **identical 514-rotation joint vector multisets at all three primes `7, 17, 41`**, while `test30A` has `1` word hitting `0 mod 4879` and `test30B` has `0`.

---

## 4. Pillar 3 — Coprime Sparse-Lag / Unequal-Power Algebra & `9/8` Innovation / `survWord`

### 4.1 Part 3A — Coprime Sparse-Lag & Unequal-Power Exact Algebraic Core

- **Sparse-Lag Cleared Congruence (`sparse_lag_exact_identity`):** For every word `a`, lag `1 ≤ r < K`, and shift `u : ℕ` (resp. `uz : ℤ`), defining `Δ_r(i) = ((a.rotate i).take r).sum` and `sparseLagSum a r u = ∑_{i < K} 3^{K-1-i} 2^{P_i} (2^{Δ_r(i)} - 2^u)`:
  $$\mathrm{sparseLagSum}\;a\;r\;u \;=\; (3^r - 2^u)\, C(a) + D(a)\, C(a.\mathrm{take}\;r),$$
  with the matching cleared integer-`uz` version `sparseLagSumInt`.
- **Unconditional Nonvanishing (`sparse_lag_unconditional_nonvanishing`):** Whenever `a` is positive and `∃ i < K, Δ_r(i) ≠ u`, both `f(i) = P_i + Δ_r(i)` and `g(i) = P_i + u` are strictly increasing on `[0, K)`, so `h(i) = min(f(i), g(i))` is strictly increasing. At the **first mismatch `i₀`**, `2^{h(i₀) + 1}` divides every term `i ≠ i₀` (zero for `i < i₀`, strictly larger `2`-adic exponent for `i > i₀`) while `2^{h(i₀) + 1} ∤ term(i₀)`, proving **`sparseLagSum a r u ≠ 0` unconditionally**!
- **Unequal-Power Geometric Telescoping (`unequal_power_telescoping_identity`):** For any `a = B_0^{n_0} ++ ... ++ B_{J-1}^{n_{J-1}}` (`J ≥ 1`), with `Π = ∏_{j < J} D(B_j)`, `F_k = C(B_k) ∏_{j ≠ k} D(B_j)`, and `X_k = 3^{K_{\ge k}} 2^{S_{< k}}`:
  $$\Pi \cdot C(a) \;=\; D(a) \cdot F_0 + \sum_{k=1}^{J} X_k (F_{k-1} - F_{k \bmod J}).$$
- **Unconditional Nonvanishing of Internal Boundaries (`unequal_power_internal_boundary_nonzero`):** When `Nat.Coprime a.length a.sum`, `B_0 ≠ []`, `(B_0).length < a.length`, `∀ j < J, D(B_j) ≠ 0`, and `a` is positive, vanishing of `internalBdrySum` forces `D(B_0) · C(a) = D(a) · C(B_0)` (equal rational fixed point `C(a)/D(a) = C(B_0)/D(B_0)`). Equating the rational cycle equations of `a` and `B_0` forces `(B_0).length` and `(B_0).sum` to match the slope of `a` (`(B_0).length * a.sum = a.length * (B_0).sum`), contradicting `Nat.Coprime a.length a.sum` and `(B_0).length < a.length`!

### 4.2 Part 3B — `9/8` Innovation Identity & Explicit Symbolic Survivor `survWord`

- **`9/8` Innovation Identity (`nine_eighths_innovation_cleared_sum_identity`, `nine_eighths_innovation_exact_two_adic_val`):** For any integer sequences `u, b : ℕ → ℤ` satisfying `8 u_{n+1} = 9 u_n + b_n`:
  $$9^T (u_0 + b_0) + \sum_{r=1}^{T-1} 9^{T - r} 8^r (b_r - b_{r-1}) \;=\; 8^T (u_T + b_{T-1}) \qquad (T \ge 1).$$
  When `b_n ∈ {0, 1}` and `b_T ≠ b_{T-1}`, reducing `8 u_{T+1} = 9 u_T + b_T` mod `2` gives `u_T ≡ b_T ≢ b_{T-1} (mod 2)`, so `u_T + b_{T-1}` is **odd**, certifying `2^{3T} ∣ LHS`, `¬ 2^{3T+1} ∣ LHS`, and **`multiplicity 2 |LHS| = 3 T`**!
- **Explicit Symbolic Survivor `survWord : ℕ → Bool` (`survWord_runCount_little_o`, `survWord_maxRunLen_O_log`, `survWord_maxRepeatedSubstrLen_O_log_sq`):**
  Block `m` encodes the positive integer `k = m + 1` of binary bit-length `ℓ_k = ⌊log₂ k⌋ + 1` via `1 + ℓ_k` alternating runs of lengths `1, 3 + ℓ_k + d_0, ..., 3 + ℓ_k + d_{ℓ_k - 1}`. Because the unique length-`1` runs occur exclusively at block boundaries (`survWord_isolated_iff`) and the payload run lengths uniquely decode `k` (`survBlockRuns_injective`), every repeated substring of length `> 3 B` (`B = 6 (⌊log₂(T+2)⌋ + 1)^2`) contains an entire marker-delimited interior block `m` and must match itself (`p_1 = p_2`).

| Prefix Length `T` | `runCount / T` | `maxRunLen` (Formal Bound `12/log 2 · log T`) | `maxRepeatedSubstrLen` (Formal Bound `180/(log 2)^2 · (log T)^2`) |
|---:|---:|---:|---:|
| `100` | `0.2200` | `7` (`≤ 79.7`) | `26` (`≤ 7,945.3`) |
| `500` | `0.1680` | `9` (`≤ 107.6`) | `50` (`≤ 14,469.4`) |
| `1,500` | `0.1420` | `10` (`≤ 126.6`) | `91` (`≤ 20,037.3`) |
| `3,500` | `0.1271` | `11` (`≤ 141.3`) | `91` (`≤ 24,949.2`) |

---

## 5. Complete Public Declaration & Axiom Audit (`29 / 29` Verified)

Every public `theorem` and `lemma` in `Collatz/Wave43/AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean` has an explicit `#print axioms` command at EOF; all `29/29` compile with exit code `0`, `0` warnings, and strictly standard Lean axioms (`⊆ [propext, Classical.choice, Quot.sound]`):

| Section | Public Theorem / Lemma | Axioms |
|---|---|---|
| **0 (Core)** | `rotProjLen_eq_rotProj` | `[propext, Quot.sound]` |
| **0 (Core)** | `cycQ_append` | `[propext]` |
| **0 (Core)** | `cycQ_replicate_one` | `[propext, Quot.sound]` |
| **0 (Core)** | `cycQ_replicate_two` | `[propext, Quot.sound]` |
| **0 (Core)** | `cycQ_ones_twos_mod_eq` | `[propext, Quot.sound]` |
| **0 (Core)** | `intact_switch_rotProj_eq` | `[propext, Quot.sound]` |
| **0 (Core)** | `isPrimitiveWord_of_unique_letter` | `[propext, Classical.choice, Quot.sound]` |
| **0 (Core)** | `isPrimitiveWord_of_coprime_length_sum` | `[propext, Classical.choice, Quot.sound]` |
| **0 (Core)** | `isStrictRaney_prepend_ones_twos` | `[propext, Classical.choice, Quot.sound]` |
| **0 (Core)** | `stern_brocot_log23_unimodular` | `[propext, Classical.choice, Quot.sound]` |
| **0 (Core)** | `coprime_shift_exists` | `[propext, Classical.choice, Quot.sound]` |
| **0 (Core)** | `coprime_ceiling_corridor_prepend_lift` | `[propext, Classical.choice, Quot.sound]` |
| **1A (Test 29)** | `test29_orders_and_seed_properties` | `[propext, Classical.choice, Quot.sound]` |
| **1A (Test 29)** | `test29_all_68_rotations_marginal_ambiguity` | `[propext, Classical.choice, Quot.sound]` |
| **1B (Test 29)** | `test29_infinite_coprime_ceiling_ambiguity` | `[propext, Classical.choice, Quot.sound]` |
| **1C (Test 29)** | `exists_prime_dvd_two_pow_sub_three_exact_five` | `[propext, Classical.choice, Quot.sound]` |
| **1C (Test 29)** | `test29_unbounded_binary_semiprime_ambiguity` | `[propext, Classical.choice, Quot.sound]` |
| **2A (Test 30)** | `high_order_joint_rotation_rigidity` | `[propext, Classical.choice, Quot.sound]` |
| **2B (Test 30)** | `rotProjLen_eq_of_eq_zero_and_two_pow_eq` | `[propext, Classical.choice, Quot.sound]` |
| **2B (Test 30)** | `test30_coprime_514_joint_vector_counterexample` | `[propext, Classical.choice, Quot.sound]` |
| **3A (Coprime)** | `sparse_lag_exact_identity` | `[propext, Classical.choice, Quot.sound]` |
| **3A (Coprime)** | `sparse_lag_unconditional_nonvanishing` | `[propext, Classical.choice, Quot.sound]` |
| **3A (Coprime)** | `unequal_power_telescoping_identity` | `[propext, Classical.choice, Quot.sound]` |
| **3A (Coprime)** | `unequal_power_internal_boundary_nonzero` | `[propext, Classical.choice, Quot.sound]` |
| **3B (`9/8`)** | `nine_eighths_innovation_cleared_sum_identity` | `[propext, Classical.choice, Quot.sound]` |
| **3B (`9/8`)** | `nine_eighths_innovation_exact_two_adic_val` | `[propext, Classical.choice, Quot.sound]` |
| **3B (`survWord`)** | `survWord_runCount_little_o` | `[propext, Classical.choice, Quot.sound]` |
| **3B (`survWord`)** | `survWord_maxRunLen_O_log` | `[propext, Classical.choice, Quot.sound]` |
| **3B (`survWord`)** | `survWord_maxRepeatedSubstrLen_O_log_sq` | `[propext, Classical.choice, Quot.sound]` |

---

## 6. Honest Scope & Engineering Notes

- **Scope:** Pillar 1 proves that marginal proper-conductor projections across all rotations cannot obstruct `0 mod M`, even with binary `{1, 2}` words at unbounded semiprimes `M = 5q`. Pillar 2 establishes the exact rigidity phase transition for **joint** rotation vectors at `max a_j < ord_p(2)` vs `max a_j ≥ ord_p(2)`, without resolving whether any primitive corridor word actually realizes a nontrivial Collatz cycle (`M = D` rather than a proper factor `M ∣ D`). Pillar 3 establishes exact coprime algebraic nonvanishing (`T ≠ 0`, `internalBdrySum ≠ 0`), exact `9/8` innovation `2`-adic valuation `3T`, and the explicit symbolic survivor `survWord` proving that `o(T)` runs + `O(log T)` max run + `O((log T)^2)` max repeated substring are simultaneously compatible on an explicit aperiodic Boolean word (ruling out purely combinatorial sublinear-run contradiction shortcuts without arithmetic `9/8` coupling).
- **Reproducibility:**
  - Lean check: `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave43/AllRotationAmbiguityJointRigidityAndCoprimeAlgebra.lean` (`0` errors, `0` warnings, `3:03.15`, `9,383,332 KiB` peak RSS).
  - Python verification: `python3 scripts/wave43_43b.py` (exit `0`).
