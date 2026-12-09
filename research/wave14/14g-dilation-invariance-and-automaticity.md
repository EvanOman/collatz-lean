# Wave 14G Report: Dilation Invariance, Integer-Base Automaticity, and Closing the Base-`2^m` Gap

**Files owned & verified:**
- Lean 4 module: [`Collatz/Wave14/DilationInvarianceAndAutomaticity.lean`](../../Collatz/Wave14/DilationInvarianceAndAutomaticity.lean) (**58 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings, `13.86s` compile time, `7.02 GiB` peak RSS under `MemoryMax=14G`).
- Exact verification script: [`scripts/wave14_14g.py`](../../scripts/wave14_14g.py) (`0.98s`, `55 MiB` peak RSS).
- Frozen target check: `Collatz/Statement.lean` SHA-256 unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## 1. Executive Verdict on the Tweet Paper

The 5-page paper *"Two cycle basins that no integer-base automaton can distinguish"* (`x.com/slimer48484/status/2125561656340259261`) is **mathematically sound, genuinely elegant, and completely formalizable without hidden gaps**. We audited and kernel-verified every single lemma and theorem in Lean 4 (catching only one minor quantitative shift when formalizing Theorem 4: ensuring `n = x + A(y - c) > L` when `x < c` requires choosing `z > L + c` rather than merely `z > L`).

Its centerpiece — **Theorem 6 (Dilation Invariance → Periodic Section via Cobham)** — cleanly separates automata theory from arithmetic dynamics:
1. Any `k`-automatic sequence `h` with a single multiplicative dilation symmetry `h(p n) = h(n)` (`p ≥ 2`) unconditionally produces a section `g(n) = h(k^a n + r)` that is **simultaneously `p`-automatic and `k`-automatic** (and hits a positive integer coprime to any prime `ℓ ∤ p`).
2. When `p` and `k` are multiplicatively independent, Cobham's theorem forces `g` to be ultimately periodic, contradicting any residue-class mixing theorem.

**Does this open a proof path to `Collatz.Conjecture`?** **No — it seals a barrier and establishes an exact all-bases equivalence:**
- Under Cobham's theorem, for **every** integer base `k ≥ 2` (including powers of `2` once we close the base-`2^m` gap below!),
  $$\texttt{Collatz.Conjecture} \iff \texttt{IsKAutomatic } k\ (\mathbf{1}_{\mathrm{Basin}(1)}).$$
- This is a sharp rigidity dichotomy, not a proof lever: the forward direction is trivial (`0 ↦ false`, `n ≥ 1 ↦ true` has `k`-kernel size 2), while the reverse direction proves that **no non-trivial proper basin of `3n + 1` can be `k`-automatic in any base `k ≥ 2`**. To prove `Collatz.Conjecture` via this route, one would have to construct a finite base-`k` automaton for `Basin(1)` — which can only exist if `Basin(1) = ℕ_{>0}` already.
- Conversely, for `3n - 1` and `3n + 5` (which have multiple genuine cycles), the exact same machinery proves that **no deterministic finite automaton in any integer base `k ≥ 2` can recognize any of their basins**.

---

## 2. How We Closed the Base-`2^m` Gap (Pillar 3 Breakthrough)

Because real `3n + 1`, `3n - 1`, and `3n + 5` satisfy `h(2n) = h(n)` but **not** `h(3n) = h(n)`, Theorem 6 applied directly with `p = 2` leaves power-of-2 bases `k = 2, 4, 8, ...` completely open.

We **completely closed the base-`2^m` gap** for all three systems (`3n + 1`, `3n - 1`, and `3n + 5`) via an exact **Mersenne / all-odd `2^a ↔ 3^a` kernel-compression trick**:

1. **Power-base reduction (`isKAutomatic_of_pow`):** Any `2^m`-automatic sequence (`m ≥ 1`) is `2`-automatic.
2. **Exact all-odd `2^a ↔ 3^a` branch identities:**
   - `3n + 1`: `Collatz.step^[2a](2^a m - 1) = 3^a m - 1` (`m ≥ 1`), so `collatzInd (2^a n + (2^a - 1)) = collatzInd (3^a (n + 1) - 1)` for all `a ≥ 1`.
   - `3n - 1`: `minusControl^[2a](2^a n + 1) = 3^a n + 1`, so `minusInd t (2^a n + 1) = minusInd t (3^a n + 1)` for all `a ≥ 1`.
   - `3n + 5`: `(stepD 5)^[2a](2^a m - 5) = 3^a m - 5` (`5 < 2^a m`), so `plus5Ind t (2^a n + (2^a - 5)) = plus5Ind t (3^a (n + 1) - 5)` for all `a ≥ 3`.
3. **Finite `2`-kernel pigeonhole → emergent `3^d`-dilation invariance:**
   - Every function `f_a` above lies in `kKernel 2 h`. If `IsKAutomatic 2 h`, pigeonhole produces `a < b` with `f_a = f_b`.
   - Setting `d = b - a ≥ 1`:
     - For `3n - 1`, `g(n) := f_a(n) = h(3^a n + 1)` already satisfies `IsKAutomatic 2 g` and **`g(3^d n) = g(n)` for all `n ≥ 0`**!
     - For `3n + 1` and `3n + 5`, right-shifting by 1 (`g := shiftWith false f_a`, where `g(0) = false`, `g(m) = f_a(m - 1)` for `m ≥ 1`) preserves `2`-automaticity (`isKAutomatic_shiftWith`, since `kKernel 2 (shiftWith c0 f) ⊆ kKernel 2 f ∪ shiftWith c0 '' kKernel 2 f`) and gives exact **`g(3^d m) = g(m)` for all `m ≥ 0`**!
4. **Unconditional bi-automaticity + single-pair Cobham `(3, 2)`:**
   - Applying the unconditional core of Theorem 6 (`dilation_invariance_bi_automatic`) to `g` with `p = 3^d, k = 2` yields a `2`-section of `g` that is both `3^d`-automatic and `2`-automatic.
   - By `isKAutomatic_of_pow`, `3^d`-automaticity implies `3`-automaticity — so **only `CobhamTheorem 3 2`** (independent of `d`!) is needed to force ultimate periodicity on a progression of `h`, contradicting residue-class universality!

### Bonus Obstruction Resolved for `3n + 5`: Moduli Divisible by `5`

Wave 12D's `plus5_two_basins` proved exponential class growth only for moduli `M` with `Nat.Coprime 5 M`. However, for base `k = 5` or `k = 10` (or when Cobham's period `P` is divisible by `5`), the progression modulus `M = k^a P` is **divisible by `5`**!

We proved **`plus5_basin_meets_every_coprime_class`** unconditionally in Lean 4: for **every** target `t > 0` with `3 ∤ t` and `5 ∤ t` (in particular `t ∈ {1, 19, 23}`), **every** modulus `M > 0` (even when `5 ∣ M`), and **every** residue `c` with `5 ∤ c`, `basinD 5 t` contains arbitrarily large elements congruent to `c [MOD M]`. The proof strips `2^e`, lifts `c mod 5` via powers of `2`, uses `3x + 5` vs `3x + 10` to generate `+5` translations modulo `Q`, solves `x0 + 5 s' ≡ t · inv [MOD Q]` via Bézout, and lifts modulo `3^(r + b)` via Wave 10B's `lift_pow`.

---

## 3. Lean 4 Theorem Inventory (58 Public Theorems)

All 58 public theorems compile with `#print axioms` showing only subsets of `[propext, Classical.choice, Quot.sound]`. `CobhamTheorem p k` is always an explicit parameter, never a global axiom.

| Section | Key Public Theorems | Cobham Needed? |
|---|---|---|
| **1. Automaticity & Theorem 6** | `multIndep_two_iff`, `multIndep_three_two`, `finite_range_of_isKAutomatic`, `kKernel_section_subset`, `isKAutomatic_of_pow`, `isKAutomatic_shiftWith`, `isKAutomatic_pos_indicator`, `const_on_prog_of_ultimatelyPeriodic`, `const_on_prog_of_ultimatelyPeriodic_coprime` | **No** |
| | `dilation_invariance_bi_automatic` (Theorem 6 unconditional core) | **No** |
| | `dilation_invariance_periodic_section` (**Theorem 6**), `dilation_invariance_pow_periodic_section`, `dilation_invariance_periodic_section_unrestricted` | `CobhamTheorem p k` (or `q k`) |
| **2. Tweet Paper `T₁₇`** | `T17_cycles`, `T17_dvd17_iff`, `T17_every_orbit_hits_cycle`, `T17Basin_1_5_disjoint`, `f17_two_mul`, `f17_three_mul`, `t17_lemma2`, `t17_lemma3`, `t17_theorem4`, `t17_corollary5` | **No** |
| | `t17_not_kAutomatic` (**Theorem 1**, all `k ≥ 2`) | `CobhamTheorem 2 k` / `3 2` |
| **3. Real `3n + 1`** | `collatzInd_two_mul`, `collatz_mersenne_iter`, `collatz_mersenne_ind`, `collatz_twoAutomatic_implies_bi_automatic`, `conjecture_of_const_on_prog`, `isKAutomatic_collatzInd_of_conjecture` | **No** |
| | `conjecture_iff_kAutomatic_non_pow_two`, `conjecture_iff_twoAutomatic`, `conjecture_iff_kAutomatic_all_bases` | `CobhamTheorem 2 k` / `3 2` |
| **4. Real `3n - 1`** | `minusInd_two_mul`, `minus_odd_iter`, `minus_odd_ind`, `minus_twoAutomatic_implies_bi_automatic`, `minusBasin_meets_every_class` | **No** |
| | `minus_basin_not_kAutomatic_non_pow_two`, `minus_basin_not_twoAutomatic`, `minus_basins_not_kAutomatic_all_bases` (`t ∈ {1, 5, 17}`) | `CobhamTheorem 2 k` / `3 2` |
| **5. Real `3n + 5`** | `plus5Ind_two_mul`, `plus5_odd_iter`, `plus5_odd_ind`, `plus5_basin_meets_every_coprime_class` (incl. `5 ∣ M`!), `plus5_twoAutomatic_implies_bi_automatic` | **No** |
| | `plus5_basin_not_twoAutomatic`, `plus5_basins_not_kAutomatic_all_bases` (`t ∈ {1, 19, 23}`) | `CobhamTheorem 2 k` / `3 2` |

---

## 4. Numerical & Computational Evidence (`scripts/wave14_14g.py`)

Running `python3 scripts/wave14_14g.py` (`0.98s`, `55 MiB` RSS) verified:
1. **`T₁₇` exact checks:** Value table on `1..17` matches the paper; cycles `1 → 6 → 3 → 1`, `5 → 13 → 10 → 5`, `17 → 17`; `B₁₇ = 17ℕ` and `f(2n) = f(3n) = f(n)` on `1..20000` (basin counts `{1: 12538, 5: 6286, 17: 1176}`); Theorem 4 example `73 → 30 → 15 → 5`; Theorem 6 section identity for `k=10, p=2, ℓ=17, e=3, d=5, D=100, r=4`.
2. **`3n + 5` coverage modulo multiples of `5`:** Across `M ∈ {5, 10, 15, 25, 30, 50, 75}`, every single coprime-to-5 residue class is hit by all three basins `B₁, B₁₉, B₂₃` within `n < 200000` (`miss = 0` everywhere).
3. **Exponential `2`-kernel / Myhill–Nerode state growth lower bounds** (probed on `n = 0..47`):

| Level `a` (`2^a`) | `3n - 1` (`B₁` & `B₅`) cum. `2`-kernel LB | `3n + 5` (`B₁₉`) cum. `2`-kernel LB | `T₁₇` (`B₅`) cum. `2`-kernel LB |
|---:|---:|---:|---:|
| 0 (1) | 1 | 1 | 1 |
| 2 (4) | 4 | 4 | 4 |
| 4 (16) | 12 | 14 | 16 |
| 6 (64) | 38 | 42 | 64 |
| 8 (256) | 127 | 133 | 256 |
| 9 (512) | 235 | 242 | 511 |
| 10 (1024) | 438 | — | — |

   Notice that for `3n - 1`, `B₁` and `B₅` have the **exact same** distinct-section counts (`1, 2, 4, 7, 12, 21, 38, 69, 127, 235, 438`): the small drop below `2^(a-1)` odd sections starting at `a = 7` (`63/64`, `121/128`, `229/256`, `432/512`) reflects exact affine coalescence of distinct odd residues mod `2^a` to the same `(3^K, c)` image, while non-coalesced sections grow exponentially (`~ 1.85^a`).
4. **Direct `3^a`-section distinctness witnesses:**
   - For `3n - 1`, all 12 sections `g_a(n) = 1_{3^a n + 1 ∈ B₁}` (`a = 1..12`) are pairwise distinct on `n = 1..39`, and across all 45 pairs `1 ≤ a < b ≤ 10`, the maximum smallest distinguishing witness is `n = 23`.
   - For `3n + 5`, all 10 sections `f_a(n) = 1_{3^a(n + 1) - 5 ∈ B₁₉}` (`a = 3..12`) are pairwise distinct on `n = 0..59`.

---

## 5. Honest Remaining Question: Can Base-2 Non-Automaticity Bypass Cobham?

Our Lean 4 proofs completely remove the base-`2^m` gap modulo `CobhamTheorem 3 2`, and establish the **unconditional** reduction (`collatz_twoAutomatic_implies_bi_automatic`, `minus_twoAutomatic_implies_bi_automatic`, `plus5_twoAutomatic_implies_bi_automatic`) that any `2`-automatic basin indicator forces a `2`-section to be simultaneously `2`-automatic and `3`-automatic.

Removing `CobhamTheorem 3 2` altogether would require either:
1. **Formalizing Cobham's 1969 theorem for `(2, 3)` in Lean 4** (a worthwhile standalone formalization project, completely independent of Collatz), OR
2. **Directly proving `g_a ≠ g_b` for all `1 ≤ a < b` on `3n - 1`** (e.g., finding for every unknown `a < b` an explicit `n` where `3^a n + 1` and `3^b n + 1` lie in different basins of `3n - 1`). That is a coupled two-point orbit-separation problem (`x` vs `3^d(x - 1) + 1`) that resists elementary residue-class arguments precisely because the two orbits are rigidly linked by an unknown dilation `3^d`. Cobham's theorem bypasses this coupling cleanly via `3^d`-vs-`2` multiplicative independence.
