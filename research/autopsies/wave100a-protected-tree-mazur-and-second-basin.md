# Wave 100A Synthesis & Autopsy — Weighted Protected Inverse-Tree Theorem (Candidate Dossier #8), Proof of `Conjecture W` (`M_∞ > 0`), Exact `c_* (\ln X)^2` Zero-Density Edit Cost, & High Finite-Edit Second-Basin Barrier (`Test 96`)

> **Epistemic Status:** **Wave 99A §7's Protected Inverse-Tree Gap Lemma `PROVED` in stronger uniform weighted first-landing form and cross-model `STAGE-2 CERTIFIED` in Wave 102 (errata `E1–E8` absorbed) as Permanent-Theory Dossier #8 in [`research/theorems/weighted-protected-inverse-tree.md`](../theorems/weighted-protected-inverse-tree.md), closing `c_* = 1/(6 \ln 2 \ln(3/2))` as the exact sharp leading `(\ln X)^2` edit cost of ANY zero-density escaping component; Dossier #5's open benchmark `Conjecture W` (`M_∞ > 0`) `STAGE-2 RESOLVED` using Tao Prop. 1.14 alone (activating `Theorem P3` unconditionally); and the post-Mazur pure density/coalescence/verified-floor route to `δ(Basin(1)) = 1` `KILLED` by a single finite-cycle edit arbitrarily high above any verified prefix (`Test 96`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 96** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Candidate Permanent-Theory Dossier #8 — Weighted First-Landing Protection Theorem (`[P][C][R]`)

> **Theorem (Weighted First-Landing Protection, Stage-1 `[P][R]`):**
> Fix `0 < θ < 1` and odd `d ≥ -1` with `3 \nmid d`. There exist constants `c, η > 0` depending only on `(d, θ)` such that for **every** integer floor `L ≥ 1`, **every** odd `3`-unit `y ≤ L`, and **every** set `D` of odd marks satisfying
> $$\sum_{v \in D} \left(\frac{L}{v}\right)^\theta \;\le\; \eta,$$
> the odd sources whose **first odd state `≤ L` is `y`**, avoiding `D` up to and including that visit, have **lower natural density at least `c / L`** (constants uniform in `L` and `D`).

### Proof Architecture (Two Explicit Analytic Inputs Only: Tao 2019 Prop. 1.14 & Petojević–Tamura 2026 Thm 13.19)
1. **Moving-block transfer with uniform histogram (`(1)–(3)`):** Geometric central blocks `b_{i+1} = b_i + ⌊b_i/J⌋` (`|A_{b_i} - 2b_i| ≤ b_i^{2/3}`) give weight `≤ 2^{-0.3 b_i}`, uniform histogram bound `max_r 3^q H_q(r) ≪ b` (`q ≤ 3b`), and a single nonperiodic odd seed `M = (2^e y - d)/3 ∈ [16^{b_0}(|d|+1)L, C_1 L]` with `Z_N(M) ≥ 0.99`.
2. **Unique-depth charging without unrestricted basin upper bounds (`(4)`):** Each mark `v ∈ D` fixes its unique inverse prefix from `M` (hence its depth and block), with prefix weight `≤ 2M/v` and full suffix + endpoint density cost `≤ C (M/v) 2^{5b} ≤ C' (M/v)^θ`, telescoping across blocks so surviving terminal mass remains `≥ 1/2` for all large `X`.
3. **Shortening & Petojević–Tamura residue equidistribution (`(5)`):** Shortening the terminal exponent by `2j` (`Ψ_j(x) = 4^j x + d(4^j - 1)/3`) puts reduced sources in `[X, 32X)`; Petojević–Tamura (`arXiv:2611.39424`, Thm 13.19) gives `1_A(x) = 1_A(x + 2|d|)` off `o(X)` inputs, equalizing `A` across `ℤ/3^m ℤ` and yielding `3/8 ≤ (8M/(3X)) #(A ∩ [X, 32X)) + o(1)` (`c = 1/(512 C_1)`).
4. **Sharp Corollaries (`[P]`):**
   - **Wave 99A §7 Gap Lemma Closed:** Even `D(t) ≤ B \ln^2 t` above `Z = y (\ln y)^{2 + ε}` (far sharper than `\exp(y^{1/12})`) has `θ`-sum `→ 0`, upgrading Wave 99A `Theorem III`'s power-law branch to positive lower natural density and proving **`c_* = \frac{1}{6 \ln 2 \ln(3/2)}`** is the **exact sharp leading `(\ln X)^2` edit cost of ANY zero-density escaping component** (attained at `h = 109`).
   - **Natural Density Existence (`[P][R]`):** On `3n + 1`, combining Leen's natural-density theorem with geometric-window embedding proves the protected first-landing set has an actual natural density for every zero-density `D`.
   - **Proof of Dossier #5's `Conjecture W` (`M_∞ > 0`, `[P][R]`):** Since `D_k = L_{\mathrm{acc}}^k 1 = \rho_k` at `d = 1`, restricting the exact transfer to the first `n` central blocks replaces `\rho_{k - s_n}` by `\rho_{b_n}` at cost `O(b_n^{-5})`, yielding a uniform positive lower bound on the favorable class and — via one bounded-exponent inverse step — on every `3`-unit (`M_∞ > 0`, confirming El Jaouhari Thm A(1) independently) and activating Dossier #5 `Theorem P3` unconditionally (`\underline{\delta}_{\log}(\mathrm{Basin}(1)) ≥ M_∞/(20 \ln 2) > 0`).

---

## 2. Exact Coalescence Boundary Law, Altitude Battle, & Single-Vertex Envelopes (`[P][C][R]`)

1. **Monochromatic Basin Boundaries on `3n - 1` (`[P][C]`):** From Petojević–Tamura's `O(\sqrt{(1 + \ln(2 + |h|))/(t + 1)})` nonmeeting bound, shift-1 mismatches obey **`P_N(3n - 1) = O((\ln N)^{-1/2})`** (verified to `N = 10^7`: `3,604,591 / 10^7 = 0.3605`, basin sizes `3.274M, 3.245M, 3.481M`, max monochromatic runs `148, 111, 121`; on `3n + 5`, `5`-divisibility keeps `P_N ≥ 2/5` while shift-`5` drops to `0.2464`).
2. **Disjoint Amplification & Exact `\epsilon(B)` Threshold (`[P][C]`):** Putting `H_B := \{n : \min_t T^t n ≥ B\}` and `\epsilon(B) := \delta^*(H_B)`, every cycle or simple odd ray `≥ B` forces **`\epsilon(B) ≥ c' ∑_u 1/u`** (reproving `∑ 1/u < ∞` on divergent rays!), and **`\epsilon(B) = o(1/B) ⟺ \mathrm{NoDivergence} ∧ \mathrm{FiniteCycles}`**! At the first `> 2^{71}` signature `(72057431991, 114208327604)` (Wave 99B: `0.41 < f < 0.81` in `[B, 2B)`), the bottom-octave reciprocal sum is `6.25 × 10^{-12}..2.48 × 10^{-11}` versus `B^{-g} ≈ 0.074` (`g = 1 - H_2(\log_3 2) + 1/351`), leaving a `10^{10}×` gap.
3. **Single-Vertex Predecessor Envelopes & Exact Equivalence (`[P][C]`):**
   - `a = 2^{k+1} - 1 → v = 2 · 3^k - 1` forces `\delta_*(P(v)) ≫ v^{-\log_3 2}`, **refuting uniform `Θ(1/v)` scaling**!
   - With `m(v) := \min P(v)`, the sharp envelope is `c_3 / m(v) ≤ \delta_*(P(v)) ≤ \delta^*(P(v)) ≪_α m(v)^{-α}` (`0 < α < g`).
   - **Exact equivalences (`[P]`):** `\sup_{v ≥ t, \text{ odd}} \delta^*(P(v)) → 0 ⟺ \mathrm{NoDivergence}`; uniform power saving `\delta^*(P(v)) ≪ v^{-β} ⟺` polynomial peak bound `\sup_j U^j(n) ≪ n^A`.
4. **Exact Finite Cut-Optimization Gauntlet (`216` exact optima to `X = 2^{20}`, `[C]`):** Exact branch-and-bound (`cut_opt.c`, verified by exhaustive subset enumeration on `144` smaller cases) confirms finite bottleneck concentrations (e.g., `v = 325` removes `214,580 / 227,683` at `y = 23, t_0 = 256`; `v = 3,077` removes `206,700 / 524,288` at `y = 1`) while no tested admissible cut eliminates `Basin(y)`.

---

## 3. Kill of Pure Density / Coalescence / Verified-Floor Route to `δ(Basin(1)) = 1` (`Test 96`, `[P][C]`)

1. **Exact Macroscopic-Scale Identity (`[P]`):** For `G = P(1)` and `g_N = #(G ∩ [1, N])`,
   $$\sum_{h=1}^{N-1} \sum_{n \le N - h} |1_G(n + h) - 1_G(n)| \;=\; g_N (N - g_N).$$
   Proving `δ(G) = 1` requires an `o(N^2)` bound across **macroscopic separations `h = Θ(N)`**, whereas Petojević–Tamura controls only `h = N^{o(1)}` (`o(N^2)` pairs).
2. **Stronger High Finite-Edit Control (`Test 96`, `[P][C]`):** Placing just **one** Wave 99A `Theorem IV` finite cycle (`A_i → B_{j-1}`, verified at `h = 109, 1009, 3001` with lengths `3, 17, 41`) above **any** verified interval `[1, B]` yields a **finite-edit** map that simultaneously preserves: (i) the entire verified prefix `[1, B] ⊂ Basin(1)`, (ii) positive lower natural density of `Basin(1)` AND of the high second cycle `Basin(h)`, (iii) fixed-time Petojević–Tamura coalescence off finitely many affected starts, (iv) Mazur's `436 \ln n` growing-threshold descent, and (v) the exact asymptotic minimum tail above the largest edit. Thus no argument using only these five inputs can rule out a second macroscopic basin.
