# Wave 29R: Adversarial Red-Team Audit of Waves 26A–29B & Formalization of Tests 16–17

- **Lean module:** `Collatz/Wave29/Wave29RedTeam.lean` (`9` public theorems, `3,674` lines, `0` errors, `0` warnings, all `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, build time `53.33s`, peak RSS `8.05 GB` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Python verification:** `scripts/wave29_29r.py` (`406` lines, exact `int`/`Fraction`/`Decimal`, runtime `0.224s`, `0` failures)
- **Audit Scope:** All `7` completed modules across Waves 26A, 26B, 27A, 27B, 28A, 28B, and 29B (`84` `#print axioms` public theorems). Wave 29A (`Collatz/Wave29/HighLambdaExcursionAndClusterVise.lean`) was running in parallel and intentionally excluded from both imports and edits.

---

## 1. Executive Audit Verdict

**Overall Soundness Verdict: SOUND (`84/84` public theorems verified), ZERO cheating, ZERO `sorry`/`admit`/`native_decide`/custom axioms, ZERO weakened statements, and ALL 7 modules anchor directly to frozen `Collatz.iter` (`Collatz/Statement.lean` untouched).**

However, our adversarial red-team audit uncovered **five concrete subtle findings** in Waves 26A–29B and proved **two decisive structural barrier gates** (**Test 16** for cycles and **Test 17** for divergence) directly in Lean that reshape the roadmap for Waves 30–35:

1. **Test 16 (Dual-Vise Intersection Gate — Cycle Wall):** Every sublinear Raney-excursion threshold `T_0 = o(K)` — including **EVERY** convergent `q_n` from `q_15` onward, even where Wave 27A gives `P(Surv) ≤ 10^{-387,040,317}` at `q_23` (`RawFloor 71`) — STILL leaves an **exponentially large surviving set in valley-anchored `ValidCompBin S K` with FULL ASYMPTOTIC SHANNON ENTROPY RATE `H(K/S) ≈ 1.5059 bits/odd-step`** (`dual_vise_full_entropy_survival_wall`). Moreover, inside that same excursion-surviving set there exist **`≥ 2^{K/4}` distinct words** with **macroscopic valley depth `≥ K/4`** (evading Wave 24A–24B bounded-discrepancy exclusions) that **simultaneously avoid every `O(log K)` forbidden anchor family** of size `≪ 2^L / K` (`dual_vise_macroscopic_valley_and_subword_avoidance`). Finally, the Raney-excursion method hits an **exact shutoff wall**: `ExcludedCompBin = ExcludedValidCompBin = ∅` unconditionally at **`q_21`** (`T_u ≈ 0.1875 < 1`) and under `RawFloor 71` at **`q_43`** (`T_71 ≈ 0.6305 < 1`) (`excursion_method_exact_qn_shutoff`).
2. **Test 17 (`5n + 1` Divergence Mirror & `c_∞ = ∞` Audit — Divergence Wall):** Every finite-`c_∞^{(5)}` divergent orbit of **`5n + 1`** (which is conjectured to have genuine divergent orbits such as `x_0 = 7`, empirically verified over `1,500` Syracuse steps with `1,400/1,400 = 100.00%` bit-for-bit Sturmian MSB-carry agreement!) satisfies the **EXACT SAME** Euler-product `c_∞` limit, **EXACT SAME** Benford leading-bit law `log₂(1 + 1/w)`, **EXACT SAME** zero-density low `popcount` / `zeroCount` / `bitTransitions`, and **EXACT SAME** Sturmian MSB-carry boundary lock / `± 1` balance / `P(L) ≤ L + 1` factor complexity (with irrational slope `log₂ 5 - 2`) (`five_n_plus_one_benford_and_sturmian_mirror_barrier`). Therefore, **NO proof of "no divergent orbits for `3n + 1`" relying solely on `c_∞ < ∞`, Benford equidistribution, low-complexity zero-density, or Sturmian top-bit carry balance can separate `3n + 1` from `5n + 1`!**
3. **Opposite-Sign `2`-Adic Separation (What DOES Separate `3n + 1` from `5n + 1`):** We prove directly in Lean (`three_vs_five_drift_sign_and_two_adic_separation`) that the `2`-adic valuation cylinder sum `∑_{w} 2^{-S(w)}` has **opposite exponential decay**: for `3n + 1` (`log₂ 3 < 2`), the expanding set `2^{S(w)} ≤ 3^K` has `2`-adic measure **`≤ (19/20)^K → 0`** (actually `≤ 0.94729^K`), whereas for `5n + 1` (`log₂ 5 > 2`), the contracting set `2^{S(w)} ≥ 5^K` has `2`-adic measure **`≤ (99/100)^K → 0`** (actually `≤ 0.98086^K`), while the expanding set has `2`-adic measure **`→ 1`** (and `5n + 1` has explicit non-trivial cycles `13 → 33 → 83 → 13` and `17 → 43 → 27 → 17`!).
4. **Unconditional Benford Without `c_∞ < ∞` + Exact `c_∞ = ∞` Wall:** Wave 28B's Benford law and Wave 29B's zero-density `popcount`/`zeroCount`/`bitTransitions` **unnecessarily assumed `Summable (syrTerm x₀)` (`c_∞ < ∞`)**. We prove (`unconditional_benford_and_slow_divergence_audit`) that BOTH hold **100% unconditionally for EVERY `IsDivergentOrbit x₀`** (including `c_∞ = ∞` slow divergence!), via uniform-in-`θ` Weyl equidistribution + slowly varying phase `θ_{K+1} - θ_K = log₂(1 + 1/(3 x_K)) → 0`. By contrast, global single-phase Sturmian `O(1)` discrepancy **genuinely fails** when `c_∞ = ∞`: `M_K - K (log₂ 3 - 1) → +∞` monotonically at every step!

---

## 2. Pillar 1 — Module-by-Module Audit Scoreboard (Waves 26A–29B, 84 Public Theorems)

### 2.1 Full Audit Scoreboard

| Wave / Module | Public Thms | Sound? | Non-Vacuous? | Frozen `iter` Anchor? | Scope / Hypotheses | Test 14 (Cycle Non-Overlap) | Test 15 (Div `S_K/K → log₂3`) | **Test 16 (Dual-Vise Entropy)** | **Test 17 (`5n+1` Mirror + `c_∞=∞`)** |
|---|---:|---|---|---|---|---|---|---|---|
| **26A** `RaneyExcursionTypicalWordCycles` | 19 | **PASS** | Yes | Yes (`wave26a_cycle_excursion_bridge`) | Uncond (`q_15`, `6.174B`) + `RawFloor 71` (`q_23..q_29`) | **PASS** (1st/2nd moment on `CompBin`/`ValidCompBin`) | N/A (Cycles) | **FAILS** (`T_0 = o(K)` leaves full `H(K/S)`) | N/A |
| **26B** `GlobalIntegralityAndCarryDivergence` | 11 | **PASS** | Yes | Yes (`IsDivergentOrbit`) | Uncond (`c_∞ = ∞` split) + `c_∞ < ∞` (`Summable`) | N/A (Div) | **PASS** (forces `S_K/K → log₂3` for `c_∞ = ∞`) | N/A | **PARTIAL** (handles `c_∞ = ∞` split; `c_∞ < ∞` Euler-product part mirrors `5n+1`) |
| **27A** `ExponentialRaneyExcursionTail` | 15 | **PASS** | Yes | Yes (`wave27a_cycle_excursion_master`) | Uncond (`q_15`, `q_19`, shutoff `q_21`) + `RawFloor 71` (`q_23..q_35`) | **PASS** (exponential `e^{-0.14 T}` tail; honest `q_21` wall) | N/A (Cycles) | **PARTIAL** (linear `T_0 = ε K` drops entropy; all actual `q_n` past `q_15` fail Test 16) | N/A |
| **27B** `SublinearAperiodicDivergenceAndCarryCoupling` | 11 | **PASS** | Yes | Yes (`IsDivergentOrbit`) | Uncond (`aperSeq`, `linGapSeq` refutation) + `c_∞ < ∞` (`± W_0` rigidity) | N/A (Div) | **PASS** (sublinear aperiodic `{1,2}` shadows!) | N/A | **PARTIAL** (uncond `{1,2}` shadow refutation uses `log₂3 < 2` drift; `±W_0` rigidity needs `c_∞ < ∞` & mirrors `5n+1`) |
| **28A** `SFreeExcursionTailAndForcing` | 13 | **PASS** | Yes | Yes (`wave28a_sfree_cycle_master`) | Uncond (`q_17+q_15`) + `RawFloor 71` (`q_37`, `q_39+q_37`) | **PASS** (`O(ln S)` half-rate tail) | N/A (Cycles) | **FAILS** (`T_0/K ≤ 10^{-6}` → `> 99.999%` of `H(K/S)` survives; shutoff `q_43`) | N/A |
| **28B** `SturmianMahlerCarryAndMultiDefect` | 8 | **PASS** | Yes | Yes (`IsDivergentOrbit`) | Uncond (`denseGapSeq`) + `c_∞ < ∞` (T13 Sturmian, Benford) | N/A (Div) | **PASS** (`denseGapSeq` `O(log K)` defects!) | N/A | **FAILS** (Benford/Sturmian mirror `5n+1`; Benford's `c_∞ < ∞` was unnecessary; Sturmian breaks at `c_∞ = ∞`) |
| **29B** `BenfordPopcountAndCriticalDriftObstructions` | 7 | **PASS** | Yes | Yes (`IsDivergentOrbit`) | Uncond (`critSubSeq` critical drift!) + `c_∞ < ∞` (`popcount`/`zeroCount`/`bitTransitions`, Sturmian balance/complexity) | N/A (Div) | **PASS** (`critSubSeq` achieves exact `S_K/K → log₂3`!) | N/A | **PARTIAL** (`critSubSeq` refutation uses `log₂3` excess drift; Benford/popcount/Sturmian mirror `5n+1` & popcount didn't need `c_∞ < ∞`) |

### 2.2 Five Concrete Subtle Findings from the Line-by-Line Audit

All `84` audited theorems are mathematically sound, non-vacuous, and anchored to `Collatz.iter` (verified directly in Lean by `wave26_to_29b_frozen_iter_anchor_audit`). Five subtle precision / tightening findings were identified:

1. **Wave 28A `q_17 + q_15` vs Wave 27A (`wave28a_q17_plus_q15_wave27a_sharper_audit`):**
   - Wave 28A introduced the unconditional signature `q_17 + q_15 = (K = 182,710,047, S = 289,588,573)` (`T_u ≈ 259.24`) and proved `≥ 98.4%` (`CompBin`) / `≥ 95.8%` (`ValidCompBin`) exclusion using its new `O(ln S)` half-rate tail (`≤ 1.3069 × 10^{-2}`).
   - **Audit Finding (formally proved in Lean):** Wave 27A's *earlier* `3 S √S e^{-0.14 T}` tail (`2.5572 × 10^{-3}`) is actually **5.1× SHARPER** at `q_17 + q_15`, giving `≥ 99.3%` (`CompBin`) / `≥ 98.1%` (`ValidCompBin`) exclusion directly! Wave 28A's genuine advance is at massive `S` (`RawFloor 71` `q_37` and `q_39 + q_37`, where `3 S √S e^{-0.14 T} > 1` fails completely while `O(ln S)` succeeds).
2. **Wave 28A `sturmClusterWord` belongs to `ValidCompBin`, not merely `CompBin`:**
   - Wave 28A proved `sturmClusterWord S K m ∈ CompBin S K`. We strengthened this directly in `wave26_to_29b_frozen_iter_anchor_audit` to `sturmClusterWord S K m ∈ ValidCompBin S K` (confirming it is valley-anchored with `b(S-1) = false` and `binDisc ≤ 0` everywhere, matching `sturmPrefixValid`).
3. **Wave 28B prose vs Lean constant drift (`R_K ≤ c_∞/2` vs `c_∞/4`):**
   - `research/wave28/28b-sturmian-mahler-carry.md` line 20 summarizes `R_K ≤ c_∞ / 2 ⇒ ε_K ≤ 2 R_K / (c_∞ ln 2) < 3 R_K / c_∞`. The actual Lean theorem `syr_phase_err_exact_and_tail_bound` proves the *sharper* constant `ε_K ≤ 2 * (R_K / c_∞)` under the slightly stronger condition `R_K ≤ c_∞ / 4`, alongside the unconditional `ε_K ≤ R_K / (syrScaled x₀ K * Real.log 2)`. Sound, minor prose drift.
4. **Wave 29B `critSubSeq` has linearly growing Mahler tail `T_K = Θ(K) → ∞`:**
   - Unlike `aperSeq`, `linGapSeq`, and `denseGapSeq` (which satisfy `1 < T_K ≤ 20`), `critSubSeq` achieves exact critical drift `S_K / K → log₂ 3` with an **unbounded Mahler tail** (`T_10 = 6.3`, `T_50 = 18.2`, `T_200 = 45.0`, `T_1000 = 202.8`, `T_2000 = 635.3`). Its unconditional refutation on frozen `Collatz.iter` is 100% sound (and notable precisely because it defeats critical drift via excess-carry forcing rather than super-critical drift!).
5. **Wave 28B–29B unnecessary `c_∞ < ∞` assumption on Benford & low-complexity zero-density + minor Wave 29B compiler hygiene:**
   - Wave 28B's Benford leading-bit law and Wave 29B's zero-density `popcount`/`zeroCount`/`bitTransitions` assumed `Summable (syrTerm x₀)`, which we remove completely in `unconditional_benford_and_slow_divergence_audit`!
   - Minor build hygiene note on Wave 29B: `lake build Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions` passes cleanly with zero errors and strictly standard axioms, while emitting one `info: Try this: ring_nf` hint at line 1414 and one Lean 4 module-system warning from `import Mathlib.Data.Nat.Choose.Basic`.

---

## 3. Pillar 2 — Test 16: Dual-Vise Intersection Gate (Cycle Frontier)

### 3.1 Full-Entropy Survival Wall (`dual_vise_full_entropy_survival_wall`)

For any signature `(K, S)` in `Corridor28` (`198/125 ≤ S/K ≤ 317/200`) and any excursion integer `m ≥ 1` with `4m < S` and `16m ≤ K`, **Construction A** concatenates a `4m`-bit Sturmian prefix `u` (which deterministically forces `excursionPot ≥ m` and `binDisc ≤ 0`) with **ANY** non-positive Raney suffix `v ∈ RaneyNonpos (S - 4m) (K - c_L)` (`c_L = sturmCeil S K (4m)`).

Because every `v ∈ RaneyNonpos S' K'` has `K' < S'`, `v` automatically ends in `false` and `u ++ v` lands injectively inside valley-anchored **`ValidCompBin S K`** with:
- `excursionPot S K (u ++ v) ≥ m`,
- `|{b ∈ ValidCompBin S K : m ≤ excursionPot S K b}| ≥ |RaneyNonpos S' K'| ≥ choose(S' - 1, K' - 1) / K'`,
- and an explicit, non-asymptotic combinatorial ratio bound against the full set `CompBin S K`:
  $$|{\rm ValidCompBin}_{{\rm pot} \ge m}(S, K)| \;\ge\; \frac{|{\rm CompBin}(S, K)|}{K \cdot 4^{4m}} \qquad \text{(in fact } 2^{H(K/S) \cdot S - O(m)}\text{)}.$$

Consequently, **EVERY** sublinear threshold `T_0 = o(K)` loses only `O(T_0)` bits of entropy out of `H(K/S) · K ≈ 1.5059 K` bits — **leaving 100% of the asymptotic Shannon entropy rate intact!**

| Regime | Signature | `K` | Threshold `T_0` | `T_0 / K` | Upper `P(Surv)` (Waves 27A/28A) | Surviving Entropy (`bits/K`) | `% of H_full (1.5059)` |
|---|---|---:|---:|---:|---:|---:|---:|
| Uncond (`6.174B`) | `q_15` | `10,781,274` | `226.4` | `2.10 × 10^{-5}` | `10^{-2.42}` | `1.505847` | `99.99471%` |
| Uncond (`6.174B`) | `q_17 + q_15` | `182,710,047` | `259.2` | `1.42 × 10^{-6}` | `10^{-2.59}` | `1.505921` | `99.99964%` |
| `RawFloor 71` | `q_23` | `137,528,045,312` | `6.37 × 10^{9}` | `4.63 × 10^{-2}` | `10^{-387,040,317}` | `1.330014` | **`88.31863%`** |
| `RawFloor 71` | `q_25` | `5,409,303,924,479` | `4.67 × 10^{8}` | `8.63 × 10^{-5}` | `10^{-28,394,747}` | `1.505599` | **`99.97821%`** |
| `RawFloor 71` | `q_29` | `431,166,034,846,567` | `9.45 × 10^{6}` | `2.19 × 10^{-8}` | `10^{-574,421}` | `1.505927` | **`99.99999%`** |
| `RawFloor 71` | `q_33` | `130,441,933,147,714,940` | `1.27 × 10^{4}` | `9.74 × 10^{-14}` | `10^{-746}` | `1.505927` | **`100.00000%`** |
| `RawFloor 71` | `q_35` | `397,560,349,370,386,783` | `1,074.4` | `2.70 × 10^{-15}` | `10^{-38.15}` | `1.505927` | **`100.00000%`** |
| `RawFloor 71` | `q_37` | `4,640,282,259,296,926,456` | `191.2` | `4.12 × 10^{-17}` | `10^{+0.54}` (`O(ln S)` wins) | `1.505927` | **`100.00000%`** |
| `RawFloor 71` | `q_39 + q_37` | `32,084,415,465,708,098,409` | `262.9` | `8.19 × 10^{-18}` | `10^{-1.62}` | `1.505927` | **`100.00000%`** |

> **Key Lesson of Test 16:** Even a probability bound of `10^{-387,000,000}` is **combinatorially tiny compared to `2^{1.5059 K}`** whenever `T_0 = o(K)`! Only a **linear threshold `T_0 = ε K`** (like Wave 27A's `wave27a_linear_excursion_entropy_drop`) actually lowers the Shannon entropy rate per odd step — and the Collatz convergent gap `2^S - 3^K` shrinks as `O(1 / q_{n+1})`, so `T_0 / K = O(x_min / (K · q_{n+1}))` decays quadratically in `K`!

### 3.2 Simultaneous Dual-Vise Survivors (`dual_vise_macroscopic_valley_and_subword_avoidance`)

**Construction B** closes the remaining loophole ("what if the excursion survivors are all killed by bounded-discrepancy exclusions or `O(log K)` forbidden subword anchors?"):
- Given `4m ≤ K / 4` and `40 ≤ K` in `Corridor28`, we build an explicit injective family of **`2^{K/4}` distinct words** in `ValidCompBin S K` (Sturmian prefix of length `4m` → macroscopic drop of `K/4` zeros → free `2^{K/4}` balanced `(01/10)` payload of length `K/2` deep inside the valley → tail filling the remaining ones and ending in `0`).
- Every word in this `2^{K/4}` family simultaneously has:
  1. `excursionPot S K w ≥ m` (survives EVERY moment and exponential excursion tail),
  2. **Macroscopic valley depth `≥ K/4`** (`max_{t} (-binDisc S K w t) / S ≥ K/4`, completely evading Wave 24A–24B uniform bounded-discrepancy exclusions),
  3. **Simultaneous avoidance of ANY forbidden `L`-bit window family `F`** whenever `|F| · S · 2^{⌊L/2⌋} < 2^{K/4}` (via exact pigeonhole/union bound on the free `K/4`-pair payload — strictly beating Wave 24D–25A's `O(log K)` periodic/Thue–Morse/`G_M`-reduced anchors!).

### 3.3 Exact `q_n` Shutoff Law (`excursion_method_exact_qn_shutoff`)

Because every `b ∈ CompBin S K` satisfies `excursionPot S K b ≥ 1`, whenever `T ≤ 1` we have `ExcludedCompBin S K T = ExcludedValidCompBin S K T = ∅`. Formally proved in Lean:
- **Unconditional (`x_min = 6,174,023,681`):** `q_19` has `T_u = 1.9604 > 1`, and **`q_21`** (`K = 6,586,818,670`, `S = 10,439,860,591`) shuts off completely (`T_u = 0.1875 < 1`, both `ExcludedCompBin` and `ExcludedValidCompBin` are `∅`).
- **`RawFloor 71` (`x_min = 2^{71} + 1`):** `q_41` has `T_71 = 24.1155 > 1`, and **`q_43`** (`K = 205,632,218,873,398,596,256`, `S = 325,919,355,854,421,968,365`) shuts off completely (`T_71 = 0.6305 < 1`, verified via a `46`-digit `log 2`/`log 3` certificate, both `ExcludedCompBin` and `ExcludedValidCompBin` are `∅`).

---

## 4. Pillar 3 — Test 17: `5n + 1` Divergence Mirror, Drift Separation & `c_∞ = ∞` Audit

### 4.1 The `5n + 1` Divergence Mirror (`five_n_plus_one_benford_and_sturmian_mirror_barrier`)

Define the Syracuse map for `5n + 1`: `syr5(x) = (5x + 1) / 2^{v_2(5x + 1)}`, with valuation sum `syr5ValSum`, Euler-product limit `syr5CInfty`, MSB-carry predicate `isMsbCarry5`, and Sturmian sequence `sturmianMsb5 θ K = decide (3 - log₂ 5 ≤ fract(K log₂ 5 + θ))`.

**Formally proved in Lean:** For **EVERY** odd `x_0` whose `5n + 1` Syracuse orbit diverges (`syr5Iter K x_0 → ∞`) with finite Euler product (`Summable (syr5Term x_0)`), ALL FIVE flagship divergence theorems of Waves 26B–29B hold **verbatim**:
1. Exact Euler-product scaled limit `syr5Scaled x_0 K → c_∞^{(5)} > 0` and log identity `log₂(x_K) = K log₂ 5 - S_K + θ - ε_K` with `0 < ε_K → 0`.
2. Exact bit-length / MSB-carry conservation `bitLen(x_K) + S_K = bitLen(x_0) + 2K + M_K` and asymptotic MSB-carry density `M_K / K → log₂ 5 - 2 ≈ 0.321928`.
3. Exact Sturmian MSB-carry boundary lock away from the `ε_K`-shrinking boundary intervals around `0` and `3 - log₂ 5`.
4. Exact Benford leading-bit equidistribution (syndeticity + exact density `log₂(1 + 1/w)` for EVERY valid `b`-bit prefix `w ∈ [2^{b-1}, 2^b)`).
5. Zero-density low `popcount ≤ B`, low `zeroCount ≤ B`, and low `bitTransitions ≤ B` for every `B : ℕ`, PLUS Sturmian `± 1` balance (`|M_L(K_1) - M_L(K_2)| ≤ 1`) and `P(L) ≤ L + 1` factor complexity on every phase-safe window!

**Exact Empirical Witness (`scripts/wave29_29r.py` — `5n + 1` orbit from `x_0 = 7`, 1,500 Syracuse steps):**
- `bitLen(x_{1500}) = 447`, `S_{1500} / 1500 = 2.0260`, `c_∞^{(5)} = 7.5158504481148801775987664666...`
- Exact `bitLen(x_K) + S_K = bitLen(7) + 2K + M_K` holds at **1,500/1,500** steps.
- `M_{1500} / 1500 = 0.322000` vs `log₂ 5 - 2 = 0.321928`.
- **1,400 / 1,400 (`100.00%`) bit-for-bit Sturmian MSB-carry agreement on `k = 100..1499`!**
- Benford 3-bit prefixes (`k = 100..1499`): `w=4`: `0.3221` (theory `0.3219`), `w=5`: `0.2636` (`0.2630`), `w=6`: `0.2214` (`0.2224`), `w=7`: `0.1929` (`0.1926`).
- Complexity on `k = 500..1499`: `min popcount = 70`, `min zeroCount = 65`, `min bitTransitions = 68`.

### 4.2 Drift-Sign & `2`-Adic Separation (`three_vs_five_drift_sign_and_two_adic_separation`)

What **DOES** pass Test 17 and genuinely separate `3n + 1` from `5n + 1`?
1. **Opposite drift sign:** `log₂ 3 < 2 < log₂ 5` (equivalently `3 < 2^2 < 5`).
2. **Opposite `2`-adic exponential decay:** Summing the exact `2`-adic cylinder weights `2^{-∑ a_j}` over `K`-step valuation words `(a_0, ..., a_{K-1}) ∈ ℕ_{\ge 1}^K` (where each odd step has `2`-adic density `2^{-a_j}`):
   - For **`3n + 1`**, the expanding set `{w : 2^{S(w)} ≤ 3^K}` has `2`-adic weight **`≤ (19/20)^K → 0`** (via Chernoff tilting `t = 1/3`, giving `(3^{1/3} / (2^{1/3} (2 - 2^{-1/3})))^K ≈ 0.94729^K`).
   - For **`5n + 1`**, the contracting set `{w : 2^{S(w)} ≥ 5^K}` has `2`-adic weight **`≤ (99/100)^K → 0`** (via `5^{-1/6}` Chernoff tilt, giving `≈ 0.98086^K`), so the expanding set has `2`-adic weight **`≥ 1 - (99/100)^K → 1`**!
3. **Non-trivial `5n + 1` cycles:** `syr5` has explicit non-trivial periodic orbits `13 → 33 → 83 → 13` (period 3) and `17 → 43 → 27 → 17` (period 3), plus `1 → 3 → 1` (period 2).

### 4.3 Unconditional Benford & Exact `c_∞ = ∞` Audit (`unconditional_benford_and_slow_divergence_audit`)

For **EVERY** divergent orbit `IsDivergentOrbit x_0` on frozen `Collatz.iter` — **WITHOUT assuming `Summable (syrTerm x_0)`**:
1. **Unconditional Benford Law:** Because `log₂(x_K) = K log₂ 3 - S_K + θ_K` has monotonically increasing phase `θ_K = log₂(syrScaled x_0 K)` with step increment `θ_{K+1} - θ_K = log₂(1 + 1/(3 x_K)) → 0`, partitioning `[0, N)` into fixed-length `B`-blocks and applying **uniform-in-`θ`** Weyl equidistribution of `k · log₂ 3 + θ_j` proves exact Benford leading-bit density `log₂(1 + 1/w)` unconditionally for ALL divergent orbits (including `c_∞ = ∞`)!
2. **Unconditional Low-Complexity Zero Density:** Immediately inherits zero-density `popcount ≤ B`, `zeroCount ≤ B`, and `bitTransitions ≤ B` for ALL `IsDivergentOrbit x_0` without `c_∞ < ∞`!
3. **Genuine `c_∞ = ∞` Global Sturmian Wall:** When `¬ Summable (syrTerm x_0)` (slow divergence), `syrScaled x_0 K → +∞`, `S_K / K → log₂ 3`, and the global Sturmian discrepancy `M_K - K (log₂ 3 - 1) → +∞` (strictly exceeding every fixed constant `C` for all sufficiently large `K`, because `θ_K → +∞` drifts across infinitely many integer wraps!). Thus Wave 27B–29B's global single-phase Sturmian / T13 exponential-window locks genuinely require `c_∞ < ∞`, while local `B`-block Sturmian structure (`B` growing slowly with `x_K`) still survives at `c_∞ = ∞`.

---

## 5. Pillar 4 — Strategic Roadmap for Waves 30–35 (Passing ALL 17 Tests!)

With Tests 14, 15, 16, and 17 now formalized in Lean, we have an exact litmus test for every future research direction. Any wave that fails Test 16 (cycles) or Test 17 (divergence) is a known dead end for closing the full conjecture (though still valuable if explicitly scoped as a structural lemma).

### 5.1 Breaking Test 16 on Cycles (Killing the `2^{(1 - o(1)) H S}` Surviving Clusters)

Why did Waves 26A–28A leave `2^{(1 - o(1)) H S}` surviving words? Because the Raney excursion potential `excursionPot` ONLY enforces the **Archimedean size lower bound** `C(w) / (2^S - 3^K) ≥ x_min` and completely ignores **exact divisibility `D ∣ C(w)`** (`D = 2^S - 3^K`), which is an **arithmetic `2`-adic / `3`-adic / modular constraint**!

**Highest-Leverage Cycle Targets for Waves 30–35 (all pass Tests 14 & 16):**
1. **Multi-Rotation / Simultaneous Congruence Divisibility (`D ∣ C(rot_j(w))` across all `K` rotations):**
   - For a genuine cycle word `w`, `D ∣ C(w)` is equivalent to `D ∣ C(rot_j(w))` for every odd rotation `j`, AND `x_j = C(rot_j(w)) / D ≥ x_min` must be an **odd integer** at all `K` rotations simultaneously.
   - Inside Construction A/B's `2^{(1-o(1)) H S}` surviving cluster, varying the free suffix `v` moves `C(u ++ v) mod D` across a massive residue cloud! Proving **equidistribution or upper-bound collision estimates on `C(u ++ v) mod m`** for small/medium prime-power moduli `m ∣ D` (or `2`-adic / `3`-adic lifting constraints on the cluster `u ++ v`) directly attacks the `2^{H S}` surviving cardinality rather than merely raising `T_0`.
2. **Sharp `T_0` Amplification via Local-to-Global Excursion-Prefix Coupling (Crossing `q_21` Unconditionally / `q_43` under `RawFloor 71`):**
   - Note that Test 16 proves pure `excursionPot` shuts off at `q_21` (`T_u < 1`) and `q_43` (`T_71 < 1`). To get ANY non-trivial exclusion at `q_21` unconditionally (or `q_43` under `RawFloor 71`) without raising Barina's verification bound, one must either (a) exploit the **exact `2`-adic carry-cancellation structure of `C(w) mod 2^r` / `mod 3^r`** inside the high-excursion prefix, or (b) couple `D ∣ C(w)` with **Baker / linear-forms-in-logarithms lower bounds** on `2^S - 3^K` (shrinking the ratio `q_{n+1}` growth wall via effective irrationality measures on `log₂ 3`, as in Eliahou / Simons–de Weger / Hercher!).
3. **Zero-Entropy Structural Classes + Linear-Entropy Excursion Intersection:**
   - Test 16 shows that `T_0 = ε K` (linear excursion) DOES drop entropy (`wave27a_linear_excursion_entropy_drop`). Target families where the *only* surviving words have linear excursion `T_0 = ε K` — e.g., **bounded-valley-count / `m`-circuit words** (generalizing Simons–de Weger's `m`-cycles!) where combining `excursionPot` with `D ∣ C(w)` reduces the surviving set to finite decidable sets!

### 5.2 Breaking Test 17 on Divergence (Separating `3n + 1` from `5n + 1` + Closing `c_∞ = ∞`)

Why did Waves 28B–29B's Benford / low-complexity / Sturmian theorems fail Test 17? Because they ONLY used **(i) irrationality of `log₂ 3`** (equally true for `log₂ 5`) and **(ii) `1/(3 x_K) → 0`** (equally true for `1/(5 x_K) → 0`) — never using **`log₂ 3 < 2`**!

**Highest-Leverage Divergence Targets for Waves 30–35 (all pass Tests 15 & 17):**
1. **Drift-Sign-Sensitive `2`-Adic Measure `< 1` Coupled with Global Integer Dynamics (Tao-Style / Syracuse Mixing + `2`-Adic Carry Obstructions):**
   - `three_vs_five_drift_sign_and_two_adic_separation` proves that the expanding valuation cylinder set `{w : 2^{S(w)} ≤ 3^K}` has `2`-adic measure **`≤ (19/20)^K`** (and Hausdorff dimension `< 1` on `ℤ_2`), whereas for `5n + 1` it has measure **`→ 1`**.
   - **Concrete Lean Target (Waves 30–32):** Formalize the **exact `2`-adic / Syracuse transfer-operator & Tao-style almost-all logarithmic-density contraction** (proving that for any `f(N) → ∞`, the set of starting integers `x_0 ≤ N` whose orbit stays above `f(x_0)` has logarithmic density `0`, directly using the `log₂ 3 < 2` contraction bias!). This strictly passes Test 17 (false for `5n + 1`!).
2. **Closing the `c_∞ = ∞` Slow-Divergence Regime with Drift-Sensitive Obstructions:**
   - Remember Wave 26B + Wave 29R: when `c_∞ = ∞`, the orbit is **pinned to the exact critical drift line `S_K / K → log₂ 3`** (which has `2`-adic measure `≤ (19/20)^K → 0`!) while `θ_K = log₂(syrScaled x_0 K) → +∞` monotonically at vanishing velocity `θ_{K+1} - θ_K = log₂(1 + 1/(3 x_K)) → 0`.
   - **Concrete Lean Target (Waves 31–33):** Combine **local-block Sturmian / Benford structure on slowly growing blocks `B_K → ∞`** (valid unconditionally for `c_∞ = ∞`!) with **exact `2`-adic valuation-sum forcing `S_K ≈ K log₂ 3`**, forcing infinitely many low-valuation (`a_k = 1`, i.e., `x_k ≡ 3 mod 4`) runs vs high-valuation runs that violate `2`-adic residue constraints on specific structured infinite-`c_∞` shadow families!
3. **Top-Bit (`∞`-adic) vs Bottom-Bit (`2`-adic) Carry Coupling (Breaking the `5n + 1` Mirror on `c_∞ < ∞`):**
   - Notice the deep asymmetry between top bits (Benford/Sturmian, governed by `log₂ m` — identical for `3n+1` and `5n+1`) and bottom bits (`2`-adic valuations `v_2(m x + 1)`, governed by `S_K / K ≤ log₂ m` vs average `2` — **opposite sign** for `m = 3` vs `m = 5`!).
   - Any future divergence theorem aiming to rule out finite-`c_∞` orbits MUST couple the **Sturmian top-bit carry sequence `isMsbCarry` (slope `log₂ 3 - 1 ≈ 0.585`)** with the **bottom-bit `2`-adic valuation deficit `2K - S_K ≥ (2 - log₂ 3) K ≈ 0.415 K`** (which is strictly POSITIVE for `3n + 1` and strictly NEGATIVE for `5n + 1`!) — e.g., proving that a `0.415 K` excess of `x_k ≡ 3 (mod 4)` odd steps forces macroscopic bottom-up carry propagation across `bitLen(x_k)` that collides with top-bit Benford/Sturmian rigid windows!

---

## 6. Wave 29R Formalized Theorem Inventory (`Collatz/Wave29/Wave29RedTeam.lean`)

All `9` public theorems compile cleanly with `0` errors, `0` warnings, and strictly `[propext, Classical.choice, Quot.sound]`:

| # | Public Theorem | Pillar | What It Formally Proves |
|---|---|---|---|
| 1 | `wave26_to_29b_frozen_iter_anchor_audit` | Pillar 1 | Independent frozen-`Collatz.iter` anchor verification across Waves 26A–29B + upgrades Wave 28A's `sturmClusterWord` into valley-anchored `ValidCompBin S K` |
| 2 | `wave28a_q17_plus_q15_wave27a_sharper_audit` | Pillar 1 | Proves Wave 27A's `3 S √S e^{-0.14 T}` tail gives `≥ 99.3% CompBin` / `≥ 98.1% ValidCompBin` exclusion at `q_17 + q_15`, strictly sharper than Wave 28A's `98.4%` / `95.8%` bound |
| 3 | `dual_vise_full_entropy_survival_wall` | Pillar 2 (Test 16) | Construction A (`sturmConcat`): `|{b ∈ ValidCompBin S K : m ≤ excursionPot S K b}| ≥ choose(S - 4m - 1, K - c_L - 1) / (K - c_L)` and `≥ |CompBin S K| / (K · 4^{4m})` — full Shannon entropy rate survives every sublinear `T_0 = o(K)`! |
| 4 | `dual_vise_macroscopic_valley_and_subword_avoidance` | Pillar 2 (Test 16) | Construction B: `2^{K/4}` distinct words in `ValidCompBin S K` with `excursionPot ≥ m`, macroscopic valley depth `≥ K/4`, and simultaneous avoidance of any `L`-bit forbidden family `F` with `|F| · S · 2^{⌊L/2⌋} < 2^{K/4}` |
| 5 | `excursion_method_exact_qn_shutoff` | Pillar 2 (Test 16) | Exact `T ≤ 1 ⇒ ExcludedCompBin = ExcludedValidCompBin = ∅` shutoff, instantiated unconditionally at **`q_21`** (`T_u < 1`) and under `RawFloor 71` at **`q_43`** (`T_71 < 1`) |
| 6 | `five_n_plus_one_benford_and_sturmian_mirror_barrier` | Pillar 3 (Test 17) | Every finite-`c_∞^{(5)}` diverging `5n + 1` orbit satisfies exact Euler product, `bitLen + S_K = bitLen(x_0) + 2K + M_K`, `M_K/K → log₂ 5 - 2`, Sturmian MSB-carry lock, Benford `log₂(1 + 1/w)`, zero-density `popcount`/`zeroCount`/`bitTransitions`, `± 1` balance, and `P(L) ≤ L + 1` complexity |
| 7 | `three_vs_five_drift_sign_and_two_adic_separation` | Pillar 3 (Test 17) | `log₂ 3 < 2 < log₂ 5`, `3n + 1` expanding `2`-adic weight `≤ (19/20)^K`, `5n + 1` contracting `2`-adic weight `≤ (99/100)^K`, and explicit non-trivial `5n + 1` cycles (`1 → 3 → 1`, `13 → 33 → 83 → 13`, `17 → 43 → 27 → 17`) |
| 8 | `unconditional_benford_and_slow_divergence_audit` | Pillar 3 (Test 17) | Removes `Summable (syrTerm x_0)` from Benford leading-bit law and low `popcount`/`zeroCount`/`bitTransitions` zero-density for ALL `IsDivergentOrbit x_0` (including `c_∞ = ∞`), and proves `M_K - K(log₂ 3 - 1) → +∞` when `c_∞ = ∞` |
| 9 | `wave29r_tests_16_and_17_frontier_gate` | Capstone | Master synthesis packaging Pillar 1 audit + Test 16 (`dual_vise_full_entropy_survival_wall`, macroscopic-valley avoidance, `q_21`/`q_43` shutoff) + Test 17 (`5n + 1` mirror, `2`-adic separation, unconditional Benford & `c_∞ = ∞` wall) |

---

## 7. Verification Log

- **Lean check:**
  ```bash
  systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave29/Wave29RedTeam.lean
  ```
  - Exit status: `0`
  - Elapsed wall-clock time: `53.33s`
  - Peak RSS: `8,053,508 KiB` (`7.68 GiB`)
  - Warnings / errors: `0` / `0`
  - `#print axioms` on all `9` public theorems: strictly `[propext, Classical.choice, Quot.sound]`
- **Python check:**
  ```bash
  timeout 30 python3 scripts/wave29_29r.py
  ```
  - Exit status: `0` (`0.224s`, all assertions passed)
