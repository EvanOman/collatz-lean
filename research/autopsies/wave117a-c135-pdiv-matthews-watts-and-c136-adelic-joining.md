# Wave 117A Autopsy: `p`-Dividing Matthews–Watts Systems (Continent 135) & Adelic Natural Extension / Real Law `Y_p, Z_p` (Continent 136)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #33 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 135 (`Test 162`):** General `p`-dividing integer Collatz / Matthews–Watts maps `T_{p,m}` across `p = 3, 5, 7` and all negative-drift multipliers `p < m < p^{p/(p-1)}` (`(3,4), (3,5), (5,6), (5,7), (7,8), (7,9)`) — universal `m = p+1` Pareto-`1` (`\theta = 1`) law vs. heavy-tail `0 < \theta < 1` super-quadratic regime, exact `p`-adic Haar coalescence (`p_{\mathrm{cong}}(h) = 1` with signed `(3,5)` parity exception), exact tail–integrability identity `q_c = 1 + \theta` on `\mathbb{Z}_m`, exact pointwise inverse-tree growth `|T^{-n}(y)|^{1/n} \to 1 + (p-1)/m`, and `26`-million-start exact cycle & peak census.
- **Continent 136 (`Test 163`):** Adelic natural extension `(\mathbb{R} \times \mathbb{Z}_2 \times \mathbb{Z}_3)` of Collatz Bernoulli(`p`) shift measures and real rational-cycle laws `Y_p` (`p < p_0 = \log_2 2 / \log_2 3`) & `Z_p` (`p > p_0`) — exact Kesten–Goldie tail `\kappa(p)` and lower tail `\gamma`, universal super-logarithmic Rajchman Fourier decay on both chambers, unconditional `L^q` (`\forall 1 \le q < \infty`) smoothness of fair `Y_{1/2}`, exact 10-row regularity phase ledger, exact 3-place adelic coupling flip with/without `(Q, |D|) = 1` sieving, measurable-graph classification, and exact joint Hausdorff dimension.

---

## 1. Continent 135 — `p`-Dividing Matthews–Watts Collatz Systems `T_{p, m}`

### Verified Theorems & Certified Computations
1. **Universal `m = p + 1` Pareto-`1` Law vs. Heavy-Tail `0 < \theta < 1` Regime (`Theorem 1.1`, `§1–2`, `[P][C]`):**
   - Exact negative-drift condition `m^{p-1} < p^p` yields `(3,4), (3,5); (5,6), (5,7); (7,8), (7,9)` for `p = 3, 5, 7`, with isometric full `p`-shift coding on `\mathbb{Z}_p` iff `p \nmid m`.
   - The unique positive root `\theta` of `1 + (p-1) m^\theta = p^{\theta+1}` satisfies **`\theta = 1 \iff m = p + 1`** universally (with exact variational climb optimizer `r_* = 1 - p^{-2}`), whereas every `p + 1 < m < p^{p/(p-1)}` satisfies `0 < \theta < 1`, predicting independent-model peak exponent `E = 1 + 1/\theta`:
     - `(3, 5)`: `\theta \in (0.0906546876172646, 0.0906546876172647)`, `E \approx 12.0309`, `1/g \approx 1812.41`!
     - `(5, 7)`: `\theta \approx 0.187529`, `E \approx 6.3325`; `(7, 9)`: `\theta \approx 0.240267`, `E \approx 5.1620`.
2. **Exact `\mathbb{Z}_p` Coalescence & Parity Exception (`Theorem 3.1`, `[P]`):**
   - For all `p \ge 3` negative-drift pairs and both minimal tables (positive `P` and signed `S`), `p_{\mathrm{cong}}(h) = 1` with `\Pr(B > n) \asymp_h n^{-1/2}` for every integer `h \ne 0`, **except** signed `(3, 5)` where every nonzero branch flips parity, forcing **`p_{\mathrm{cong}}(h) = \mathbf{1}_{2 \mid h}`** (extending to `h \in \mathbb{Z}[1/m]` vs. `2\mathbb{Z}[1/5]` on `\mathbb{Z}_p`).
3. **Exact Tail–Integrability Identity, `Div-Sing`, & Pointwise Inverse-Tree Growth (`Theorems 4.1–4.2 & 5.1`, `[P][C][R: GGM Prop. 4.1]`):**
   - **`Theorem 4.1`:** For every minimal table (including composite `m = 4, 6, 8, 9`), the multiplier-adic density `W_n` on `\mathbb{Z}_m` satisfies `n^{-1}\log \int W_n^q \to (\log R_q)_+` (`R_q = (p-1)m^{q-1}/(p^q - 1)`), whose critical integrability index `R_q = 1` is **identically `1 + \theta`**! Under `[R: GGM Prop. 4.1]`, the limiting density lies in `L^q` iff `1 \le q < 1 + \theta` (so `34` has `D_2 = 1` with no `L^2` density, while `35` has `D_2 = \log 4/\log 5`).
   - **`Theorem 4.2` (`Div-Sing`):** Every divergent integer orbit has `\mathbb{Z}_m`-cluster singular mass strictly exceeding `\delta = (\alpha - c)/(1 - c)`.
   - **`Theorem 5.1`:** For `34, 35, 57, 78, 79` (both minimal tables) and every live target `y \bmod m \in \mathcal{B}`, proves exact pointwise inverse-tree growth `|T^{-n}(y)|^{1/n} \to 1 + (p-1)/m` (`3/2, 7/5, 11/7, 7/4, 5/3` at `y = 1`, despite the `4 \mid y` low-digit trap on positive `34`!) and stopping-time record lower bound `\liminf \max \tau_y(x)/\log X \ge 1/g`.
4. **26-Million-Start Exact Cycle & Peak Census (`§6, Appendix A`, `[C]`):**
   - All `26,000,000` tested signed starts (`1 \le |n| \le 10^6` across all pairs/tables + `23P\pm`) terminate in finite cycles.
   - **Massive empirical confirmation of `\theta < 1`:** Positive `(3, 5)` hits a **60-digit peak** (`> 85925^{11}`) from `n = 85,925`, with `38,543` starts beating `n^3` and `494` beating `n^6`; by contrast, across all three positive `m = p+1` twins (`34P+, 56P+, 78P+`), only `n = 1` beats `n^3`!
   - **Cycle-uniqueness refutation for `m = p + 1`:** Positive `(3, 4)` hosts TWO positive cycles (`{1, 2, 3}` with basin `33,210` and `{7, \dots, 21}` with basin `966,790`), **fast-killing** any deduction of cycle uniqueness from `{m = p+1, \theta = 1, \text{Haar isometry}, (2,3)\text{ log bases}}`. Positive `(7, 9)` hosts a period-`306` cycle (`K = 271`).

---

## 2. Continent 136 — Adelic Natural Extension `(\mathbb{R} \times \mathbb{Z}_2 \times \mathbb{Z}_3)` & Real Laws `Y_p, Z_p`

### Verified Theorems & Certified Computations
1. **Exact Tails, Moments, & Dimension Transitions (`Theorem 7.1`, `§7–8`, `[P][C][R: Kittle–Kogler Thm 1.2]`):**
   - Proves `\operatorname{supp}(Y_p) = [0, \infty)` (`p < p_0 = \log_2 2/\log_2 3 \approx 0.63093`), `\operatorname{supp}(Z_p) = (-\infty, -1]` (`p > p_0`), atomlessness, exact lower tails `F(t) \asymp t^\gamma` (`\gamma_Y = -\log_2(1-p)`, `\gamma_U = -\log_{3/2} p`), exact Pareto tails `\Pr(X > x) \sim C_X x^{-\kappa}` (closed-form triangular moments for `k < \kappa`; `C_Y = 1/\log(27/16)` at `p = 1/2`), and exact Hausdorff dimension `\min(1, H(p)/a)` (`[R: Kittle–Kogler Thm 1.2]`) with certified critical points `p_1 \approx 0.189290`, `p_2 \approx 0.908810`.
   - Proves **pure singularity at BOTH full-dimension endpoints** `p = p_1, p_2` (**fast-killing** full dimension `\implies` AC), proves necessary `L^q` condition `(8.2)` ruling out `L^2` on `p \le (3-\sqrt3)/4 \approx 0.31699` and `p \ge (1+\sqrt5)/4 \approx 0.80902`, and proves `H^s` requires `s < \gamma - 1/2` (ruling out `H^{1/2}` at fair bias `p = 1/2`).
2. **Universal Super-Logarithmic Rajchman Decay & Fair `L^q` Smoothness (`Theorems 9.1–9.2`, `[P]`, zero `[R]`):**
   - **`Theorem 9.1`:** On **both** open chambers `(0, p_0)` and `(p_0, 1)` (even in the singular dimension-deficient regimes!), `|\phi(\xi)| \ll_{p, A} (1 + \log(2 + |\xi|))^{-A}` for every `A > 0` (proved via paired-block divisibility-loss mixing).
   - **`Theorem 9.2`:** Fair `Y_{1/2}` is **absolutely continuous with density in EVERY finite `L^q`, `1 \le q < \infty`**, and satisfies `\int_{\mathbb{R}} (1 + \log(2 + |\xi|))^A |\phi_Y(\xi)|^2\,d\xi < \infty` for all `A > 0`.
3. **Exact 3-Place Adelic Coupling Flip, Graph Classification, & Joint Dimension (`Theorems 10.1, 11.1, 12.1`, `[P][C]`):**
   - **`Theorem 10.1`:** With or without coprimality sieving `(Q, |D|) = 1`, the 3-place diagonal `(Q/D)_{\mathbb{R}, 2, 3}` converges in distribution to **`\mu_p^{(2)} \otimes \mathcal{J}_p^{(\mathbb{R}, 3)}`** for `p < p_0` and flips to **`\mathcal{J}_p^{(\mathbb{R}, 2)} \otimes \mu_p^{(3)}`** for `p > p_0` (escaping to `\pm\infty` at `p = p_0`), with paired factors **never** independent (**fast-killing** the naive 3-way product law; verified across all `2 \le S \le 24` word slices with exact mutual-information enclosures).
   - **`Theorem 11.1`:** Each coupled pair recovers the full source a.s.; below `p_0`, `\mathcal{J}_p^{(\mathbb{R}, 3)}` is a measurable graph over `\mathbb{R}` iff `p \le p_1` and over `\mathbb{Z}_3` iff `p \ge c_{2,3}` — so at fair `p = 1/2`, **neither coordinate determines the other** (residual bit entropies `\frac12\log 3` and `\log 2 - \frac12\log 3`).
   - **`Theorem 12.1`:** Exact joint Hausdorff dimension `\dim_H \mathcal{J} = (h + (f - c_0)d)/f` (giving dimension **`2`** for fair `(\mathbb{R}, \mathbb{Z}_3)` and **`3`** for full fair `(\mathbb{R}, \mathbb{Z}_2, \mathbb{Z}_3)` despite non-independence).

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 162–163`):**
  1. `{m = p+1, \theta = 1, \text{Haar isometry}, (2,3)\text{ log bases}}` forces cycle uniqueness (`[P][C]` rejected by positive `34` hosting `{7, \dots, 21}`).
  2. Full Hausdorff dimension `d_R = 1` implies absolute continuity of `Y_p` (`[P]` rejected at `p = p_1, p_2`).
  3. Three-place adelic limit of `(Q/D)_{\mathbb{R}, 2, 3}` is a 3-way product, or the coupled pair is always a graph over one marginal (`[P][C]` rejected by `Theorems 10.1 & 11.1`).
  4. Adelic joining or coprime sieve excludes integer cycles (`[P]` rejected: long primitive integer cycles lie in a shrinking `O(\log S)` critical window where `D \mid Q` is disjoint from `(Q, |D|) = 1` for `|D| > 1`).
- **Remaining Open Gaps:**
  1. Full AC vs. singular classification of `Y_p, Z_p` away from `p = 1/2`, power Fourier decay, and positive Sobolev regularity `H^s` (`0 < s < 1/2`) of `Y_{1/2}`.
  2. Pointwise inverse growth for composite non-prime-power `m = 6` (`56`) and worst-case upper record laws for `T_{p,m}`.
