# Wave 23C — General `p n + 1` Krasikov–Lagarias `p = 3` Uniqueness, Transfer-Operator Spectral Characterization & Explicit All-`k` Gap Law

## Summary

Wave 23C delivers **34 kernel-verified public theorems** in `Collatz/Wave23/AsymptoticKrasikovAndTransferSpectrum.lean` (verified under `MemoryMax=12G` in **45.08 s** wall time, **3.57 GiB** peak RSS, exit status `0`, **zero** warnings, **zero** `sorry` / `admit` / `native_decide` / custom `axiom`, strictly targeted imports with zero monolithic `import Mathlib`, and **34/34** public theorems audited via EOF `#print axioms` as strictly a subset of `[propext, Classical.choice, Quot.sound]`), backed by pure-Python exact verification and live spectral diagnostics in `scripts/wave23_23c.py` (**3.56 s** wall time, zero third-party dependencies).

Attacking **Open PR Target #3** (the Krasikov–Lagarias 2003 asymptotic question: does `lim_{k → ∞} α*(k) = 1` or `< β < 1`?), Wave 23C establishes three coordinated pillars:

1. **Pillar 1 — General Odd-Multiplier `p n + 1` Krasikov–Lagarias LP & Uniqueness of `p = 3` (`18` public theorems):**
   Generalizes the `p^k` difference-inequality LP (`HasKrasikovPDualCert p k α`), exact even-doubling and odd-`p`-tuple identities, and zero-floor-loss discrete Abel soundness (`g(u) = (2u + p - 2)/p = (2u - 1)/p < (2/p)u`) to **every odd integer `p ≥ 3`**, proves exact equivalences with Wave 21A (`p = 3`) and Wave 22A (`p = 5`), proves the universal characteristic ceiling `charFuncP p α = (1 + p^{α - 1}) / 2^α ≤ 1 → ¬ HasKrasikovPDualCert p k α`, certifies sharp all-`k` ceilings for `p = 5` (`< 163/250`), `p = 7` (`< 3/8`), `p = 9` (`< 13/50`), `p = 11` (`< 1/5`), `p = 13` (`< 4/25`), proves the monotone uniform ceiling `< 163/250` for all odd `p ≥ 5` plus the closed-form asymptotic ceilings **`4 / p`** and **`2 / log₂ p`** (`→ 0` as `p → ∞`), and proves **`p = 3` is the UNIQUE odd multiplier `p ≥ 3` whose characteristic function stays strictly above `1` on `(-∞, 1)`** (`krasikovP_three_unique_unit_ceiling`).
2. **Pillar 2 — Exact Transfer-Operator Spectral Characterization, Policy Minimax & Structural Rigidity (`12` public theorems):**
   Proves the exact equivalence `HasKrasikovDualCert k α ↔ ∃ Q ≥ 0, ∀ a ∈ R_k, Q a < transferOp k α Q a`, establishes the randomized policy upper envelope `transferOp k α Q ≤ policyOp k α s Q` (with exact deterministic argmin attainment, Collatz–Wielandt policy weak duality, and Tao's `3`-adic linear Syracuse operator `taoAvgOp k` as the exact mass-conserving `avg`-linearization of `T_k(1)`), proves exact Hölder/subadditivity downward closure on `(0, ∞)` yielding **`HasKrasikovDualCert k α ↔ α < alphaStar k`** and monotone convergence **`alphaStar k → L ∈ [43/50, 1]`**, proves that NO `×2`-invariant (in particular constant) weight and NO reflection-symmetric weight `Q(3^k - a) = Q(a)` can certify any `α ≥ 0`, proves every maximizer `a*` is active (`a* % 9 ∈ {2, 8}`) with strict reflection asymmetry `Q(3^k - a*) < 2^{-α} Q(a*)`, proves the universal 3-step inactive chain lower bound `2^{3α} Q(7) < Q(56 % 3^k)` (attained with equality on `Q_k*`), and proves exact `3^j`-periodicity collapse (`krasikov_periodic_dual_cert_iff` — so no `mod 3^8`-periodic weight can ever reach `0.81` at any level `k ≥ 8`).
3. **Pillar 3 — Exact `L^1` Conservation Identity, Top-Digit Flatness & Explicit All-`k` Gap Law (`4` public theorems):**
   Proves the exact `L^1` conservation identity
   $$\sum_{a \in R_k} \bigl(T_k(\alpha) Q(a) - Q(a)\bigr) + \frac{(3/2)^\alpha}{3} \sum_{r \in R_{k-1}} \sum_{j=0}^{2} \bigl(Q(r + j \cdot 3^{k-1}) - \mathrm{dualMin}_k(Q, r)\bigr) = \bigl(\mathrm{charFuncP}\ 3\ \alpha - 1\bigr) \sum_{a \in R_k} Q(a),$$
   deduces the sharp top-digit `L^1` oscillation bound **`topDigitOsc k Q < 1 - (2^α - 1) / 3^{α - 1}`** (attained with exact ratio `1.00000` on `Q_k*` across all `k = 2..9`), and propagates the `L^1` `3`-adic shift seminorm `Ω_m(Q) = ∑_{x ∈ R_k} |Q((x + 3^m) % 3^k) - Q(x)|` from `m = k - 1` down to `m = 1` (contrasting active `a ≡ 2 (mod 9)` against inactive `a + 3 ≡ 5 (mod 9)`) to prove the **explicit all-`k` finite-level gap law**:
   $$\forall k \ge 2,\quad \alpha^*(k) \le 1 - \frac{1}{32 \cdot 7^{k - 2}}.$$

---

## Pillar 1 — General Odd-Multiplier `p n + 1` Ceilings & Uniqueness of `p = 3`

For every odd integer `p ≥ 3`, evaluating the uniform primal witness `v ≡ 1, s ≡ 1/p` in `krasikovP_weak_duality` produces the characteristic function
$$\mathrm{charFuncP}(p, \alpha) = \frac{1 + p^{\alpha - 1}}{2^\alpha} = \frac{1}{p}\left(\frac{p}{2}\right)^\alpha + 2^{-\alpha},$$
which satisfies `charFuncP(p, 1) = 1` and derivative `∂_α charFuncP(p, 1) = (1/2) ln(p / 4)`:
- At **`p = 3`**, `ln(3/4) < 0` and convexity gives `charFuncP(3, α) ≥ 1 + ((1 - α)/2) ln(4/3) > 1` for every `α < 1`.
- For **every odd `p ≥ 5`**, `ln(p/4) > 0`, yielding a unique root `β_p ∈ (0, 1)` strictly decreasing in `p` at rate `β_p ~ 1 / (p ln 2) = O(1/p)`.

| Multiplier `p` | Exact Root `β_p` | Certified Rational Ceiling (All `k ≥ 2`) | Exact Integer Witness `(D, A, B)` | Closed-Form `4 / p` | Closed-Form `2 / log₂ p` |
|---:|---:|---:|---|---:|---:|
| **3** | **`1.0000000`** | **`< 1` (reaches `43/50 = 0.86` at `k = 13`)** | Unique escape (`charFuncP 3 α > 1` on `(-∞, 1)`) | — | — |
| 5 | `0.6509186` | `163 / 250 = 0.6520` | `(5000, 9088, 3182)`, `24998 ≤ 25000` | `0.8000` | `0.8614` |
| 7 | `0.3735010` | `3 / 8 = 0.3750` | `(5000, 7999, 3856)`, `34991 ≤ 35000` | `0.5714` | `0.7124` |
| 9 | `0.2581080` | `13 / 50 = 0.2600` | `(5000, 7393, 4176)`, `44977 ≤ 45000` | `0.4444` | `0.6309` |
| 11 | `0.1958524` | `1 / 5 = 0.2000` | `(500, 704, 436)`, `5500 ≤ 5500` | `0.3636` | `0.5781` |
| 13 | `0.1572082` | `4 / 25 = 0.1600` | `(500, 675, 448)`, `6499 ≤ 6500` | `0.3077` | `0.5405` |
| All odd `p ≥ 5` | `~ 1 / (p ln 2)` | `min(163 / 250, 4 / p) ≤ 2 / log₂ p → 0` | `p^(4/p) ≤ e < 4 ln 2` (`p ≥ 11`) | `4 / p` | `2 / log₂ p` |

---

## Pillars 2 & 3 — Spectral Diagnostics, Rigidity Tension & Honest Frontier Assessment

### Live Spectral Table (`k = 2..9`, `scripts/wave23_23c.py`)

| Level `k` | `\|R_k\|` | Exact `α*(k)` | `1 - α*(k)` | `Qmax / Qmin` | `Q(56)/Q(7)` (`= 2^{3α*}`) | `Osc_k(Q_k*)` | `Osc_k / Bound` | `\|cons_err\|` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | `0.4365884` | `0.5634116` | `2.48` | `2.479` | `0.34373` | `1.00000` | `1.0e-16` |
| 3 | 18 | `0.6112622` | `0.3887378` | `5.33` | `3.565` | `0.19132` | `1.00000` | `7.4e-17` |
| 4 | 54 | `0.6891089` | `0.3108911` | `8.86` | `4.191` | `0.13843` | `1.00000` | `1.7e-16` |
| 5 | 162 | `0.7335799` | `0.2664201` | `15.09` | `4.597` | `0.11188` | `1.00000` | `2.7e-17` |
| 6 | 486 | `0.7608188` | `0.2391812` | `21.82` | `4.865` | `0.09685` | `1.00000` | `1.1e-16` |
| 7 | 1,458 | `0.7825687` | `0.2174313` | `34.74` | `5.090` | `0.08549` | `1.00000` | `3.2e-17` |
| 8 | 4,374 | `0.8031969` | `0.1968031` | `50.83` | `5.313` | `0.07523` | `1.00000` | `5.8e-17` |
| 9 | 13,122 | `0.8168311` | `0.1831689` | `76.34` | `5.466` | `0.06872` | `1.00000` | `1.5e-17` |

### Structural Mechanism & Honest Open-Problem Assessment

Wave 23C clarifies the exact mechanism governing `L = lim_{k → ∞} α*(k) ∈ [0.86, 1]`:

- **Why `L = 1` vs `L < 1` remains OPEN:** On `k = 5..13`, both a power-law convergence model (`1 - α*(k) ~ 0.827 · k^{-0.692}`, `L = 1`, RMSE `0.00249`) and a shifted exponential model (`1 - α*(k) ~ 0.086 + 0.390 · 0.857^k`, `L ≈ 0.914`, RMSE `0.00112`) fit the finite data closely. Neither finite `k ≤ 13` numerics nor our `L^1` digit-descent bound `1 - α*(k) ≥ 1 / (32 · 7^{k-2})` resolves whether `L = 1` or `L < 1`.
- **Exact Structural Criterion Discovered:** By `krasikov_dual_conservation_identity` and `krasikov_dual_top_digit_oscillation_bound`,
  $$\lim_{k \to \infty} \alpha^*(k) = 1 \iff \lim_{k \to \infty} \mathrm{Osc}_k(Q_k^*) = 0.$$
  Any dual family pushing `α*(k) → 1` must simultaneously satisfy three competing laws proved in Lean:
  1. **Macroscopic `×2`-orbit oscillation & asymmetry:** `Q(56 % 3^k) > 2^{3α} Q(7)` and `Q(3^k - a*) < 2^{-α} Q(a*)` (no constant, `×2`-invariant, or reflection-symmetric weights work at any `α ≥ 0`).
  2. **Genuine higher-digit dependence:** No `3^j`-periodic weight at any level `k ≥ j` can exceed `α*(j)` (`krasikov_periodic_dual_cert_iff`).
  3. **Vanishing top-digit `L^1` oscillation:** `Osc_k(Q) < 1 - (2^α - 1)/3^{α - 1} ~ (2 ln 2 - ln 3)(1 - α) → 0`.
- **Why Tao's linear fixed point `taoMu` (`L_k μ = μ`) alone does not directly certify `α → 1`:** Although `taoAvgOp k` is the exact `avg`-linearization of `transferOp k 1` (`transferOp_one_le_taoAvgOp`) and correlates at `+0.84` to `+0.92` with `Q_k*`, its worst-case triple ratio `min_j μ(r + j · 3^{k-1}) / avg_j μ(r + j · 3^{k-1})` stays bounded near `0.378` (`k = 2..9`) due to multifractal spikes, so `Q = taoMu` fails pointwise (`α(taoMu) < 0`) even though its average ratio increases steadily toward `1`.

---

## Complete Index of Public Theorems & Axiom Audit (34 / 34)

Every public theorem in `Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum` is audited at EOF via `#print axioms` and depends strictly on `[propext, Classical.choice, Quot.sound]`:

| # | Pillar | Theorem | Summary |
|---:|---|---|---|
| 1 | 1 | `krasikovP_three_iff_standard` | `HasKrasikovPDualCert 3 k α ↔ HasKrasikovDualCert k α` |
| 2 | 1 | `krasikovP_five_iff_five` | `HasKrasikovPDualCert 5 k α ↔ HasKrasikov5DualCert k α` |
| 3 | 1 | `krasikovP_even_doubling_eq` | Exact `p^k` even-doubling identity for all odd `p ≥ 3` |
| 4 | 1 | `krasikovP_odd_tuple_sum_le` | Unconditional `p^k` odd-`p`-tuple inequality for all odd `p ≥ 3` |
| 5 | 1 | `krasikovP_odd_tuple_sum_eq` | Exact `p^k` odd-`p`-tuple equality whenever `ReachesOneP p (p + 1)` |
| 6 | 1 | `krasikovP_power_lower_bound_of_dual_cert` | Zero-floor-loss discrete Abel soundness for all odd `p ≥ 3` |
| 7 | 1 | `krasikovP_weak_duality` | General `p^k` primal weak-duality obstruction theorem |
| 8 | 1 | `krasikovP_universal_primal_ceiling` | `charFuncP p α ≤ 1 → ¬ HasKrasikovPDualCert p k α` (all odd `p ≥ 3, k ≥ 2`) |
| 9 | 1 | `krasikovP_all_k_ceiling_ge` | Ray ceiling `α ≥ α₀` from single point `α₀ ≤ 1` with `charFuncP p α₀ ≤ 1` |
| 10 | 1 | `krasikovP_ceiling_p5` | All-`k` universal ceiling `< 163/250 = 0.652` for `p = 5` |
| 11 | 1 | `krasikovP_ceiling_p7` | All-`k` universal ceiling `< 3/8 = 0.375` for `p = 7` |
| 12 | 1 | `krasikovP_ceiling_p9` | All-`k` universal ceiling `< 13/50 = 0.26` for `p = 9` |
| 13 | 1 | `krasikovP_ceiling_p11` | All-`k` universal ceiling `< 1/5 = 0.20` for `p = 11` |
| 14 | 1 | `krasikovP_ceiling_p13` | All-`k` universal ceiling `< 4/25 = 0.16` for `p = 13` |
| 15 | 1 | `krasikovP_all_p_ge5_uniform_ceiling` | Monotone uniform ceiling `< 163/250` for all odd `p ≥ 5, k ≥ 2` |
| 16 | 1 | `krasikovP_asymptotic_inv_p_ceiling` | Closed-form `O(1/p)` ceiling `α < 4 / p` for all odd `p ≥ 5, k ≥ 2` |
| 17 | 1 | `krasikovP_asymptotic_log_ceiling` | Closed-form `2 / log₂ p` ceiling and `β_p → 0` as `p → ∞` |
| 18 | 1 | `krasikovP_three_unique_unit_ceiling` | Uniqueness of `p = 3` (`(∀ α < 1, 1 < charFuncP p α) ↔ p = 3`) + `0.86` vs `0.652` separation |
| 19 | 2 | `krasikov_dual_cert_iff_transferOp` | Exact `HasKrasikovDualCert k α ↔ ∃ Q ≥ 0, Q < transferOp k α Q` |
| 20 | 2 | `transferOp_le_policyOp` | Randomized policy upper envelope + deterministic argmin attainment |
| 21 | 2 | `transferOp_one_le_taoAvgOp` | Tao's `taoAvgOp k` as exact mass-conserving `avg`-linearization of `T_k(1)` |
| 22 | 2 | `collatz_wielandt_policy_weak_duality` | Collatz–Wielandt policy weak duality `(M_{k,s}(α))^T v ≤ v → ¬ HasKrasikovDualCert k α` |
| 23 | 2 | `krasikov_dual_cert_downward_closed` | Exact Hölder/subadditivity downward closure on `(0, ∞)` |
| 24 | 2 | `krasikov_dual_cert_iff_lt_alphaStar` | Open-interval threshold `HasKrasikovDualCert k α ↔ α < alphaStar k`, monotonicity, `alphaStar k → L ∈ [43/50, 1]` |
| 25 | 2 | `krasikov_no_x2_invariant_dual_cert` | No `×2`-invariant (or constant) weight certifies any `α ≥ 0` |
| 26 | 2 | `krasikov_dual_max_active_and_asymmetry` | Every maximizer `a*` is active (`a* % 9 ∈ {2, 8}`) with `Q(3^k - a*) < 2^{-α} Q(a*)` |
| 27 | 2 | `krasikov_no_symmetric_dual_cert` | No reflection-symmetric weight `Q(3^k - a) = Q(a)` certifies any `α ≥ 0` |
| 28 | 2 | `krasikov_dual_three_step_oscillation` | Universal 3-step inactive chain lower bound `2^{3α} Q(7) < Q(56 % 3^k)` |
| 29 | 2 | `krasikov_periodic_dual_cert_iff` | Exact `3^j`-periodicity collapse (`k ≥ j` cert iff level-`j` cert) |
| 30 | 2 | `krasikov_periodic_weight_ceiling` | No `3^j`-periodic weight exceeds `alphaStar j` (no mod-`3^8` weight reaches `81/100`) |
| 31 | 3 | `krasikov_dual_conservation_identity` | Exact `L^1` conservation identity for `transferOp k α` |
| 32 | 3 | `krasikov_dual_top_digit_oscillation_bound` | Sharp top-digit `L^1` flatness bound `topDigitOsc k Q < 1 - (2^α - 1)/3^{α - 1}` |
| 33 | 3 | `krasikov_lp_all_k_explicit_gap_below_one` | Explicit all-`k` gap law `∀ k ≥ 2, ∀ α ≥ 1 - 1/(32 · 7^{k-2}), ¬ HasKrasikovDualCert k α` |
| 34 | 3 | `alphaStar_explicit_gap_and_frontier_synthesis` | Master Wave 23C synthesis across all three pillars |
