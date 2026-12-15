# Wave 100B Synthesis & Autopsy — Haar-Table Natural-Density Descent & Exact Mazur Criterion (`Theorems A & B`), Breaking `F10`, Continent 69 (Johnson/Delsarte LP), & Continent 70 (Torus-Winding Crossings) (`Test 95`)

> **Epistemic Status:** **Major Stage-2 CERTIFIED permanent-theory theorems (`Theorems A & B` on ALL finite `ℤ_2`-Haar-preserving `2^a`-periodic `{1/2, 3/2}` tables, cross-model refereed in Wave 101 with errata `E1–E6` absorbed and published as Permanent-Theory Dossier #7 in [`research/theorems/haar-table-natural-density-mazur.md`](../theorems/haar-table-natural-density-mazur.md)); Meta-Barrier `F10` broken on `Theorem IV`'s family via a two-probe sibling ratio decoder; Continent 69 (Johnson-scheme / Delsarte–Schrijver coding bounds) `KILLED` (`Test 95`); and Continent 70 (Torus-winding moving-phase intersection numbers) banked (non-coprime `3n + 1` cycles force `R > 8`) & killed on the coprime convergent frontier (`Test 95`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 95** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Stage-1 Permanent Theory (`Theorems A & B` — Candidate Permanent-Theory Dossier #7)

For any finite `ℤ_2`-Haar-preserving `2^a`-periodic `{1/2, 3/2}` table `T_r` (`M = 2^a = 2N`, signed odd `r_i`, `τ` bijective on `ℤ/Nℤ`), let `i_* := τ^{-1}(0)`, `r_* := r_{i_*}`, and `v := v_3(r_*)`.

1. **Marked Fourier Lemma & Superpolynomial Digit Removal (`[P][C][R]`):**
   - Replacing Tao's short pairs by reset pairs `(a, a + 1) ↔ (a + 1, a)` at `i_*` (which reset twice, preserve future state and `A_k`, and shift `F_n` by `r_* 3^{2j-2} 2^{-A_{2j-2}-a-1}`), Tao (2019, Prop. 7.3) gives `|\mathbb{E}_t h(A_k) e^{2\pi i \xi F_n / 3^n}| ≪_{L, r} n^{-L}` uniformly in `t, k, |h| ≤ 1, 3 \nmid \xi`, hence **`max_t ‖D_n(t, ·) - D_{n-1}(t, ·)‖_1 ≪_{L, r} n^{-L}`** (verified across `65,000` inverse words on `50` tables including signed lifts).
2. **`Theorem A` (Universal Natural-Density Tao Descent for All Finite Haar Tables, `[P][R]`):**
   - For **every** fixed finite Haar table `T_r` and every `f(n) → +∞`, a **natural-density-one** set of positive starts visits a positive integer `≤ f(n)` within `O_r(\log n)` shortcut steps (generalizing Tao 2019 & Gonçalves–Greenfeld–Madrid 2021 to arbitrary `2^a`-periodic Haar tables in natural density).
3. **`Theorem B` (Exact Mazur Predecessor-Density Classification for All Finite Haar Tables, `[P][C][R]`):**
   - A fixed positive target `y` has **positive lower natural density of positive predecessors IFF some positive odd ancestor `u` of `y` (depth `≥ 0`) has `v_3(u) = v := v_3(r_*)`**; otherwise its predecessor density is **zero**.
   - *Sharp counterexample to unrestricted Mazur (`[P][C]`):* Mod `16`, `r = (45, 9, 39, 3, 15, 19, 5, 33)` (`v = 2`) has an odd `2`-cycle `{11, 13}` of `3`-units whose full positive predecessors are only the dyadic towers `{2^k · 11, 2^k · 13}` (density `0`). When `3 \nmid r_*` (`v = 0`), every `3`-unit qualifies, recovering Mazur's Collatz theorem.
4. **Aperiodic Escape Obstructions & Targeted `1.08M`-Run Haar Scan (`[P][C]`):**
   - Proves **no literal `x_t ~ c γ^t` (`γ > 1`) escape**, **no Sturmian escape through `a = 3`**, and **every fixed period `a` excludes all Sturmian slopes with unbounded partial quotients** (while signed escape reduces to positive escape for uniformly expanding clocks, and one-slot `r_*` programming shadows any `0^{a-1}`-avoiding finite parity word, verified for `4,096` steps on slope `√3/2` and automatic schedules).
   - Across `1,080,180` targeted runs (`a = 4, 5, 6`, `43.1M` updates, `T_8`/`W8` Hamming-minimal Haar projections + maximal odd rings + signed & steered lifts): **`0` divergences**, record positive cycle length **`848,597`** (`424,523` odd steps, `a = 4`, `r = (3, 1, 15, 15, 1, 7, 90685924105, 5)`, peak `2.68 × 10^{15}`). Fixed-table Haar divergence (`F9-div`) remains **OPEN `[H]`**.

---

## 2. Breaking Meta-Barrier `F10` via Sibling Ratio Decoding (`[P][C]`)

- **Tail Rigidity (`[P]`):** For odd `d(x) = o(x)` with positive numerators, `V_d(4x + b) = V_d(x)` (`b = ±1`) for all large odd `x` forces `d ≡ b` on the tail.
- **Two-Probe `F10` Decoder (`[P][C]`):** Normalizing `V_d(16x + 5)/V_d(x)` by the unique power of `2` placing it in `(12, 24)` gives `R(x) = (48x + 15 + d(16x + 5))/(3x + d(x))`, which uniquely recovers `d(x)` on `Theorem IV`'s alphabet `{1, 7, …, 43}` without valuations (`R ≡ 16` for `3n + 1`; `R = 16 + 30/(3x - 1)` for `3n - 1`; `R < 16` at every junction `B_j`). Counting `J(X) := #{109 ≤ x ≤ X : x ∈ L, x ≡ 5 mod 6, R(x) < (48x + 16)/(3x + 7)}` equals the exact count of switched junctions (`lim J = #` non-root cycles, unbounded iff `ND`, bounded iff `FC`), **cleanly breaking `F10` on its specified family** (label-sensitive; `3n - 1` still defeats unsigned `NC`).

---

## 3. Continent 69 (Johnson-Scheme / Delsarte–Schrijver Coding Bounds): **`KILLED` (`Test 95`)**

1. **Exact One-Swap Formula (`[P][C]`):** Rotating `w = 1u0v`, `w' = 0u1v` (`l = |u|, j = |u|_1, h = |v|_1`) gives `Q(w') - Q(w) = 3^h G(u)` with `G(u) := 2^{l+1} + 4 Q(u) - 3^j` (odd, nonzero; gap-order test fails when `j > 0`, counterexample `(2, 6, M = 5)`), forbidding `d_J = 1` whenever `M^2 > 16 · 2^{S-K-1} 3^{K-1}`.
2. **Exact Rational Delsarte LPs (`[C]`):** Only `(3, 5, M = 5)` (`LP(1) = 5/2 < 5`) beats `S`; all larger rows fail (`(5, 8): 28/3`, `(7, 11-, M = 139): 165/4`, `(10, 16, M = 499): 728` — all `56` codewords are period-`8` doubles of `(5, 8)` since `499 = 2^8 + 3^5` — `(12, 19-): 3,876`, `(17, 27, M = 1015513): 937,365/2`).
3. **Asymptotic Kill (`[P]`):** For `K/S → 1/\log_2 3`, forbidding **any** set of Johnson distances `≤ r = o(S)` (even requiring a union of primitive rotation orbits!) still admits greedy codes of exponential size `2^{(H_2(1/\log_2 3) - o(1)) S}` (`H_2(1/\log_2 3) ≈ 0.950 > 1/2`), so **every** distance-only Delsarte LP or Schrijver SDP stays exponentially above `S` (`Test 95`).

---

## 4. Continent 70 (Torus-Winding Moving-Phase Crossings): **Banked & Killed (`Test 95`)**

1. **Banked Topological-Arithmetic Theorem (`[P][C]`):** Embedding a primitive odd cycle as `K` strands `(s mod 1, \log_2 x_i + s \log_2(u_i/x_i) mod 1)` on the torus of winding `(K, S)` forces at least **`g - 1`** (`g := \gcd(K, S)`) self-intersections (`I(i, j) = ⌊\log_2(x_i/x_j)⌋ - ⌊\log_2(u_i/u_j)⌋`; exact attained on `(58025, 6487)` with `1` crossing and `(14316139, 2428309)` with `2`). For `3n + 1`, each crossing requires **`0 < 3(x - 2^k y) < 2^k - 1`** with `k ≥ 3` (`x ≥ 8y + 1`), proving **every non-coprime (`g > 1`) primitive `3n + 1` cycle has at least `g - 1` such pairs and span ratio `x_{\max}/x_{\min} > 8`**!
2. **Coprime Frontier Kill (`[P][C]`):** Whenever `\gcd(K, S) = 1` and `0 < S - K \log_2 3 < 1/K` (infinitely many upper convergents), every positive constant-offset loop has **identically `0` crossings** (`0` across all `35` words at `(5, 8)` and `1,000` at `(17, 27)`), leaving zero lower margin on the coprime cycle frontier.
