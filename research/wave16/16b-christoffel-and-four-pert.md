# Wave 16B — Universal Two-Block Christoffel Cocycle Algebra, All-`K` Two-Circuit Alphabet Exclusions & `r = 4` Non-Alternating Closure

## Executive Summary

Wave 16B combines three formally verified breakthroughs in `Collatz/Wave16/ChristoffelCocycleAndFourPert.lean` (36 public theorems, 51 private helper lemmas, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero warnings, importing only `Collatz.Wave15.MultiPerturbationExclusion` and `Collatz.Wave15.FlatWordCorridorAndBoundedRise`):

1. **Pillar 1 — Universal Two-Block Christoffel Cocycle Determinant Algebra & All-`K` Two-Circuit Exclusions:**
   - Generalized Wave 15D's `{2, 3}`-smooth determinant invariant on `{(1,1), (2,1)}` to **all** pairs of arbitrary circuit words `{u₀, v₀}` (`StandardPair u₀ v₀ u v`).
   - Proved **complete fixed-point uniqueness** (`cocycleDet_zero_iff`): for ALL valid circuits `c₁, c₂` (`1 ≤ rise`, `1 ≤ fall`), `cocycleDet [c₁] [c₂] = 0 ↔ c₁ = c₂`. Zero off-diagonal collisions exist anywhere in `ℕ₊² × ℕ₊²`.
   - Proved **zero-floor, zero-Baker all-`K` exclusion** (`christoffel_smooth_pair_no_cycle`) whenever `oddCoprime3 |cocycleDet u₀ v₀| = 1`, instantiated on **four infinite all-`k` / all-`l` families** (`{(k,1),(k+1,1)}`, `{(k,2),(k+1,2)}`, `{(1,l),(1,l+1)}`, `{(1,l),(1,l+2)}`) plus 12 explicit smooth pairs including the mixed-sign `log₂ 3`-straddling non-`(1,1)` pair `{(3,2), (4,2)}` (`det = -648`).
   - Proved the **unconditional global denominator floor** `unconditional_cycle_cutDen_gt_pow` (`3^79200 < cutDen w` and `2^125000 < cutDen w` for EVERY nontrivial positive Collatz cycle via Wave 8A's `K ≥ 79,335` + T13's all-height Padé bound `3^K ≤ K^9 · D`), yielding **`christoffel_bounded_det_no_cycle`** (all `u₀, v₀` with `0 < oddCoprime3 |Δ| ≤ 3^79200` excluded for ALL `K` to `∞`) and **`christoffel_all_circuit_pairs_le_30000_no_cycle`** (EVERY pair of distinct valid circuits with `k₁, l₁, k₂, l₂ ≤ 30,000` excluded for ALL `K` to `∞` — 100% unconditionally!), plus general effective finiteness `christoffel_any_pair_K_bound`.

2. **Pillar 2 — Exact Adjacent-Swap Cocycle Jump & 1-Swap Almost-Christoffel S-Unit Reduction:**
   - Proved the exact block-swap and adjacent-swap cocycle jump laws (`defectZ_block_swap`, `defectZ_adjacent_swap`):
     $$\mathrm{defectZ}(a \mathbin{+\!\!+} [c_2, c_1] \mathbin{+\!\!+} b) - \mathrm{defectZ}(a \mathbin{+\!\!+} [c_1, c_2] \mathbin{+\!\!+} b) = 2^{S(a)} 3^{K(b)} \, \mathrm{cocycleDet}([c_1], [c_2]).$$
   - Proved the exact if-and-only-if S-unit congruence reduction (`one_swap_christoffel_sunit_congruence`): on any 1-swap neighbor `w₁` of a positive-sign Christoffel flat word `w₀ = u ++ v` over `{(1,1), (2,1)}`,
     $$D \mid \mathrm{defectZ}(w_1) \iff D \mid \bigl(2^{S(a)} 3^{K(b)} D_Z(u) \pm 2^X 3^Y\bigr).$$
   - Verified `one_swap_breaks_coprimality`: a single adjacent swap on the Christoffel word `[(1,1),(2,1),(1,1),(2,1),(2,1)]` at `(K, S) = (8, 13)` (`D = 1631 = 7 · 233`) produces a rotation of Wave 15D's `3n + 233` Strip-Flat witness `[(1,1),(2,1),(2,1),(2,1),(1,1)]` with `gcd(W, D) = 7`.

3. **Pillar 3 — Closing the 2 Remaining Non-Alternating `r = 4` Multi-Perturbation Sign Classes (`14/16` Unconditional):**
   - Proved `four_perturbation_two_neg_two_pos_no_cycle` (`(-, -, +, +)`, with `K ≤ (57337/3375) L + 28043/750`, giving `154 A + B ≈ 2653.7 < 79,335` via `master_all_height_contradiction`).
   - Proved `four_perturbation_one_neg_three_pos_no_cycle` (`(-, +, +, +)`, with `K ≤ (2736013/115875) L + 1402208/23175`, giving `154 A + B ≈ 3696.7 < 79,335` via `master_all_height_contradiction`).
   - Synthesized **`four_perturbation_non_alternating_no_cycle`** and **`four_perturbation_complete_classification`**: **14 of the 16 sign classes** of `r = 4` multi-perturbation words are 100% unconditionally excluded for ALL trivial block lengths and ALL rises/falls, leaving ONLY the two strictly alternating patterns `(-, +, -, +)` and `(+, -, +, -)` where the Method-B Perron spectral barrier `2 lg(3/2) > 1` (eigenvalue `lg(3/2)(1 + √2) > 1.41`) bites.

---

## Pillar 1 — Universal Two-Block Christoffel Cocycle Algebra & All-`K` Exclusions

### Core Algebraic Identities

Define for arbitrary circuit words `u, v : List Circuit`:
$$\mathrm{cocycleDet}(u, v) := \mathrm{defectZ}(u) \cdot D_Z(v) - \mathrm{defectZ}(v) \cdot D_Z(u), \qquad D_Z(w) := 2^{S(w)} - 3^{K(w)}.$$

Because $\mathrm{defectZ}(w) = F(w) - 2 D_Z(w)$, the `2 D_Z` term cancels identically (`cocycleDet_eq_fallSum_det`):
$$\mathrm{cocycleDet}(u, v) = F(u) D_Z(v) - F(v) D_Z(u).$$

Under the two elementary Nielsen moves generating the universal Stern–Brocot tree `StandardPair u₀ v₀ u v`:
- `cocycleDet_append_left`: $\mathrm{cocycleDet}(u \mathbin{+\!\!+} v, v) = 3^{K(v)} \mathrm{cocycleDet}(u, v)$,
- `cocycleDet_append_right`: $\mathrm{cocycleDet}(u, u \mathbin{+\!\!+} v) = 2^{S(u)} \mathrm{cocycleDet}(u, v)$.

By structural induction on `StandardPair u₀ v₀ u v` (`standardPair_det_smooth` and `standardPair_mod_D_identity`):
$$\exists X, Y \in \mathbb{N},\quad \mathrm{defectZ}(u) D_Z(u \mathbin{+\!\!+} v) - \mathrm{defectZ}(u \mathbin{+\!\!+} v) D_Z(u) = 2^X 3^Y \, \mathrm{cocycleDet}(u_0, v_0).$$

Combined with the exact rotation law `defectZ_rotate_identity`
$$2^{S(b)} \mathrm{defectZ}(a \mathbin{+\!\!+} b) = 3^{K(b)} \mathrm{defectZ}(b \mathbin{+\!\!+} a) + D_Z(a \mathbin{+\!\!+} b) \mathrm{defectZ}(b)$$
and periodic-power descent `power_cycle_descends`, any positive-sign cycle on any rotation or periodic power `wordPow (b ++ a) r` (`r ≥ 1`) of a Christoffel word `a ++ b = u ++ v` over `{u₀, v₀}` satisfies (`standardPair_gcd_divides_det`):
$$\mathrm{cutDen}(a \mathbin{+\!\!+} b) \;\Big|\; \mathrm{oddCoprime3}\bigl|\mathrm{cocycleDet}(u_0, v_0)\bigr|.$$

### Complete Fixed-Point Uniqueness (2-Adic Proof)

For two valid singleton circuits $c_1 = (k_1, l_1)$ and $c_2 = (k_2, l_2)$ ($k_i, l_i \ge 1$):
$$F([c_i]) = 2^{k_i}(2^{l_i} - 1), \qquad D_Z([c_i]) = 2^{k_i + l_i} - 3^{k_i}.$$
Both $2^{l_i} - 1$ and $D_Z([c_i])$ are odd, so $v_2(F([c_1]) D_Z([c_2])) = k_1$ and $v_2(F([c_2]) D_Z([c_1])) = k_2$. Hence $\mathrm{cocycleDet}([c_1], [c_2]) = 0$ immediately forces $k_1 = k_2 = k$, after which cancellation of $2^k$ yields
$$(2^k - 3^k)(2^{l_1} - 2^{l_2}) = 0.$$
Since $2^k < 3^k$ for $k \ge 1$, this forces $l_1 = l_2$ (`cocycleDet_zero_iff`).

### Smooth Families & Explicit Census (`scripts/wave16_16b.py`)

In the `[1..8]^2 × [1..8]^2` census (4,096 circuit pairs):
- **0** off-diagonal zeros (confirming `cocycleDet_zero_iff`).
- **7** `{2,3}`-smooth pairs containing `(1,1)`:
  `{(1,1),(1,2)}` (`det = 4`), `{(1,1),(1,3)}` (`det = 12`), `{(1,1),(2,1)}` (`det = -6`), `{(1,1),(2,2)}` (`det = 2`), `{(1,1),(2,3)}` (`det = 18`), `{(1,1),(3,3)}` (`det = 18`), `{(1,1),(4,3)}` (`det = -18`).
- **29** `{2,3}`-smooth pairs NOT containing `(1,1)`, revealing **four infinite zero-floor, zero-Baker smooth families** (`christoffel_smooth_singleton_families_no_cycle`):
  - `{(k, 1), (k+1, 1)}`: $\mathrm{cocycleDet} = -2^k 3^k$ (all $k \ge 1$);
  - `{(k, 2), (k+1, 2)}`: $\mathrm{cocycleDet} = -2^k 3^{k+1}$ (all $k \ge 1$ — notably at $k = 3$, `{(3,2), (4,2)}` has $D_Z(3,2) = +5 > 0$ and $D_Z(4,2) = -17 < 0$, straddling $\log_2 3$ with arbitrarily close positive-sign convergents!);
  - `{(1, l), (1, l+1)}`: $\mathrm{cocycleDet} = 2^{l+1}$ (all $l \ge 1$);
  - `{(1, l), (1, l+2)}`: $\mathrm{cocycleDet} = 3 \cdot 2^{l+1}$ (all $l \ge 1$).

### Unconditional Bounded-Det All-`K` Exclusion (`3^79200` / `2^125000` Threshold)

Using Wave 8A's unconditional `odd_floor_all_lengths_79335` ($K \ge 79{,}335$) and T13's all-height Padé bound $3^K \le K^9 \cdot \mathrm{cutDen}(w)$ (`three_pow_le_pow9_mul_cutDen`), a pure-$\mathbb{N}$ induction (`pow9_lt_three_pow_from_79335`, using $79335 < 2^{17}$, $(2^3)^{51} < (3^2)^{51} \le 3^{135}$, and $11^9 < 3 \cdot 10^9$) proves for all $K \ge 79{,}335$:
$$K^9 \cdot 3^{79200} < 3^K \le K^9 \cdot \mathrm{cutDen}(w) \implies 3^{79200} < \mathrm{cutDen}(w),$$
and via $2^{19} < 3^{12}$ raised to the $6600$th power, $2^{125000} < 2^{125400} < 3^{79200} < \mathrm{cutDen}(w)$ (`unconditional_cycle_cutDen_gt_pow`).

Consequently:
- `christoffel_bounded_det_no_cycle`: EVERY pair of nonempty valid seed words `{u₀, v₀}` with $0 < \mathrm{oddCoprime3}|\mathrm{cocycleDet}(u_0, v_0)| \le 3^{79200}$ admits NO positive Collatz cycle on ANY Christoffel word, rotation, or periodic power for ALL $K \to \infty$.
- `christoffel_all_circuit_pairs_le_30000_no_cycle`: For EVERY distinct pair of valid circuits with $k_1, l_1, k_2, l_2 \le 30{,}000$, $|F(c_i)| \le 2^{60000}$ and $|D_Z(c_i)| \le 2^{60000}$, so $|\mathrm{cocycleDet}([c_1],[c_2])| \le 2^{120001} < 3^{79200}$, unconditionally excluding ALL such two-circuit Christoffel alphabets for ALL $K \to \infty$.
- `christoffel_any_pair_K_bound`: For arbitrary non-colliding valid words `{u₀, v₀}`, $3^K \le K^9 \cdot \mathrm{oddCoprime3}|\Delta|$ (and $3^K \le 82 K \cdot \mathrm{oddCoprime3}|\Delta|$ for $K \le 10^{105}$).

---

## Pillar 2 — Adjacent-Swap Jump & 1-Swap Almost-Christoffel S-Unit Scan

- **Exact algebraic laws:** `defectZ_block_swap`, `defectZ_adjacent_swap`, and `one_swap_christoffel_sunit_congruence` reduce divisibility $D \mid \mathrm{defectZ}(w_1)$ on any 1-swap flat neighbor $w_1$ of a Christoffel flat word $w_0 = u \mathbin{+\!\!+} v$ to a 3-term `{2, 3}` S-unit congruence modulo $D$:
  $$D \mid \bigl(2^{S(a)} 3^{K(b)} D_Z(u) \pm 2^X 3^Y\bigr),$$
  using the proved coprimality $\gcd(D_Z(u), D) = 1$ (from dividing the Christoffel determinant identity by $6$).
- **Modular scan (`scripts/wave16_16b.py`, $K \le 100$):**
  - Scanned all **1,264** coprime positive-sign flat signatures `(a, b)` with $K = a + 2b \le 100$ (**25** inside `StripSig`).
  - Verified the S-unit equivalence on all **29,684** 1-swap almost-Christoffel words in `O(1)` modular arithmetic (`0.14s` total runtime, `12.9 MiB` RSS):
    - **0** exact $D \mid \mathrm{defectZ}(w_1)$ hits (`3n + 1` solutions);
    - **2,306** nontrivial $\gcd(W_1, D) > 1$ hits (`3n + d` reductions), starting right at `(a, b) = (2, 3)` (`K = 8, S = 13, D = 1631 = 7 · 233`, `gcd = 7`), formalized in `one_swap_breaks_coprimality`.

---

## Pillar 3 — `r = 4` Non-Alternating Closure (`14/16` Sign Classes Unconditional)

Factoring each cut into clean standalone private helper lemmas (`four_pert_cut_ppnn_methodA`, `four_pert_cut_pnnp_mixed`, `four_pert_cut_nnpp_methodB`, `four_pert_cut_nppn_methodB`, `four_pert_cut_pppn_methodA`, `four_pert_cut_ppnp_mixed`, `four_pert_cut_pnpp_mixed`, `four_pert_cut_nppp_methodB`) closes both remaining non-alternating `r = 4` classes directly through `master_all_height_contradiction` (zero `10^105` case split needed!):

| `r = 4` Sign Class (up to cyclic rotation) | Count of 16 | Linear-Log Bound $K \le A L + B$ | $154 A + B$ vs $79{,}335$ | Lean Theorem |
|---|---:|---|---:|---|
| `(-,-,-,-)` & `(-,-,-,+)` | 5 | Wave 15C single-pos ($r \le 15$) | $< 79{,}335$ | `single_pos_defect_no_cycle_le_fifteen` |
| `(+,+,+,+)` | 1 | $31 L + 128$ | $4{,}902.0$ | `four_perturbation_all_pos_no_cycle` |
| `(-,-,+,+)` | 4 | $\frac{57337}{3375} L + \frac{28043}{750}$ | $2{,}653.7$ | `four_perturbation_two_neg_two_pos_no_cycle` |
| `(-,+,+,+)` | 4 | $\frac{2736013}{115875} L + \frac{1402208}{23175}$ | $3{,}696.7$ | `four_perturbation_one_neg_three_pos_no_cycle` |
| `(-,+,-,+)` & `(+,-,+,-)` | 2 | Perron barrier $\alpha(1+\sqrt{2}) > 1.41$ | Open (closed for $k_2+k_4 \le 11{,}500$) | `four_perturbation_alternating_barrier` |

Together these yield `four_perturbation_non_alternating_no_cycle` (**14/16 sign classes unconditionally closed**) and `four_perturbation_complete_classification`.

---

## Verification & Proof-Audit Summary

- **Python verification (`scripts/wave16_16b.py`):**
  - Command: `timeout 30 /usr/bin/time -f "wall=%es rss=%MKB" python3 scripts/wave16_16b.py`
  - Result: **EXIT 0**, `wall=0.14s`, `rss=12,928 KB` (`12.6 MiB`).
- **Lean single-file verification (`Collatz/Wave16/ChristoffelCocycleAndFourPert.lean`):**
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave16/ChristoffelCocycleAndFourPert.lean`
  - Result: **EXIT 0**, `wall=1:43.45` (`103.45s`), `peak RSS = 7,625,816 KB` (`7.27 GiB`).
  - Public theorems: **36** (all 36 checked by `#print axioms` at EOF; every axiom set is a subset of `[propext, Classical.choice, Quot.sound]`).
  - Private helper lemmas: **51**.
  - Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero warnings, zero monolithic `import Mathlib`.
