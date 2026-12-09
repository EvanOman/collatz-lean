# Wave 12D (Red-Team Wave 12): Multi-Circuit Ideal Waring, General `3n+d` Residue Blindness, and Shadow/Multi-Switch Barriers

## Status & Verification
- **Lean module:** [`Collatz/Wave12/Wave12RedTeam.lean`](../../Collatz/Wave12/Wave12RedTeam.lean) — **97 public theorems**, independently audited via `lake env lean` (`AUDIT_12D_EXIT=0`, **22.2s** wall time, peak RSS **6.91 GiB**, zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide` / monolithic `import Mathlib`). All 97 EOF `#print axioms` lines depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact verification script:** [`scripts/wave12_12d.py`](../../scripts/wave12_12d.py) — `PY_12D_EXIT=0` in **23.4s**, peak RSS **21 MB**, **5,247,398 exact integer checks passed**.
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Strike 1 — Multi-Circuit Ideal Waring & Fixed-Base Circuit-Ceiling Scaling Wall

1. **Wave 12A's multi-circuit Waring valley ceiling holds unconditionally without Ideal Waring:**
   - `pow_gap_ge_two_pow`: for every $K \notin \{0,1,3,5\}$ with $3^K < 2^S$, we already have $3^K + 2^K \le 2^S$ (kernel table below $256$ + T8's two-log bound above).
   - `idealWaring_denominator_unconditional`: $2^S - 3^K \ge \lfloor (3/2)^K \rfloor$ holds unconditionally for every $K \ge 1$.
   - `multi_circuit_waring_valley_ceiling_unconditional`, `strong_valley_ceiling`, `carry_gap_ge_two`: Wave 12A's multi-circuit valley ceiling holds with **no Ideal Waring hypothesis**, and outside $K \in \{1,3,5\}$ the carry gap is $\ge 2$.
2. **Where Ideal Waring genuinely breaks at $m \ge 2$ circuits:**
   - `one_circuit_cofactor_le` proves that for $m = 1$ circuit, Ideal Waring caps the cofactor by $d$ for every $d > 0$ (explaining Wave 11A's sign-breaking at $m = 1$).
   - `two_circuit_cofactor_exceeds`, `waring_blind_countermodels`, `two_circuit_sign_shared`: for $m \ge 2$ circuits, that cap fails completely. Explicit kernel-verified cycles of `3n+5` (2-circuit `23`, 6-circuit) and `3n+13` (two 2-circuit cycles `251`, `341`, and 3-circuit `283`) satisfy Ideal Waring with every fractional part $\{(3/2)^{k_i}\} \le 19/32$. Across 71 replayed `3n+d` cycles, multi-circuit cofactor ratios reach `175,237 / 29 ≈ 6,042.66`.
3. **Fixed-base circuit-ceiling scaling wall (`Closes`, `circuit_ceiling_finite`, `scalar_pseudo_cycle`):**
   - For ANY two-log exponent $\nu > 0$, base $B > 1$, constant $c > 0$, and floor $X \ge 2$, the closing inequality $m (B^m \log_2 X)^\nu < c X$ fails for all $m \ge \log(cX)/(\nu \log B)$.
   - At the Bařina floor $X = 2^{71}$ (unit constant, $B = 1.54812$): Roth ($\nu = 1$) caps at `m_max = 92` (`roth_wall_at_two_pow_71`), T12 ($\nu = 8.84$) caps at `m_max = 2` (`t12_wall_at_two_pow_71`), and T12's actual prefactor $e^{-3\cdot 10^{12}}$ closes **zero** circuits (`t12_actual_constant_closes_nothing`). Closing $m = 1{,}000$ circuits at $B = 1.54812$ would require floor $2^{650}$ even under Roth ($\nu = 1$) and $2^{5695}$ under $\nu = 8.84$.

---

## Strike 2 — General `3n+d` Multi-Basin Growth & Local-Sieve Blindness

- **Exact gcd & residue-graph transfer:** `stepD_gcd`, `basinD_gcd`, `resEdge_stepD_iff`, `stepD_closed_contains` prove that for every odd $d$ with $3 \nmid d$ and every modulus $M$ with $\gcd(d, M) = 1$, the residue graph of `3n+d` mod $M$ is isomorphic to the frozen `3n+1` residue graph relabeled by $r \mapsto dr$.
- **Universal multi-basin class growth:** `plusD_tree_growth` and `plusD_basin_class_growth` prove that every `3n+d` basin of an odd target $t$ prime to $3$ populates **every** residue class of **every** modulus $M$ prime to $d$ with exponential tree growth ($2^k \le N(\text{count} + C)$ below $C (2^{\log_2 d + 6})^k t$).
- **Concrete multi-basin obstructions:** `plus5_two_basins`, `plus13_two_basins`, `plus11_two_basins`, `plus7_basin`, `plus5_plus13_filter_blind`, `multi_basin_family`, `plus5_three_properties_not_universal` prove no union of residue classes mod $M$ (prime to $d$) can separate basins (verified up to $10^6$ on `3n+5`, `3n+13`, `3n+11`, `3n+7` across $M \in \{5,7,8,9,12,16,27\}$: zero empty cells!).
- **Exact sharpness of $\gcd(d, M) = 1$ (`d = 23`):** `stepD23_square_invariant`, `basinD23_square`, `plus23_filter_separates` prove that quadratic residues mod 23 are invariant under `3n+23`, cleanly separating the `41`-basin (nonzero squares mod 23) from the `5`- and `7`-basins (non-squares).

---

## Strike 3 — Shadow-Chaining Bit-Cost Wall & Multi-Switch Collisions

- **Exact shadow bit-cost & polynomial cap:** `shadow_class`, `shadow_lift`, `post_horizon_fair`, `periodic_shadow_law`, `periodic_shadow_bit_cost`, `periodic_shadow_horizon`, `no_infinite_periodic_shadow`, and `periodic_shadow_poly_cap` prove that shadowing $j$ periods of a climbing word $w$ forces $2^{jL} \mid Q(n)$ (where $Q(n) = (3^K - 2^L)n + q C(w)$), multiplies $Q$ by exactly $3^{jK}/2^{jL}$, caps post-horizon growth by $Q(y)^5 \le Q(n)^8$ (attained asymptotically at $\log_2 3 \approx 1.5850$ on $2^N - 1$, $2^{3j} - 5$, $2^{11j} - 17$), and makes the first unforced post-horizon parity alternate over lifts.
- **Multi-switch collapse of single-switch rigidity:** `ghostSum_injective`, `general_rigidity`, `two_site_identity`, `two_site_collision_iff`, `double_switch_collision`, `switching_rigidity_fails_for_two`, and `two_switch_witness_reduced` prove that while single-switch perturbations never collide modulo $D$ (0 collisions for $S \le 12$), **two-switch perturbations DO collide** (1,892 ordered collisions / 1,650 non-rotations for $S \le 12$, $M \ge 5$).

---

## Wave 13 Elimination Filter

| Approach / Mechanism | Status After Wave 12 | Kernel Evidence |
|---|---|---|
| Ergodic / Fourier / Tao 1.3 + KL `21/25` + modular irreducibility | **PERMANENTLY SEALED** | `12B`: `tao_theorem_1_3_minus`, `four_property_route_sealed`, `no_sign_sensitive_tao_gap` |
| Finite-modulus residue filters & sign-blind thin-class bounds | **KILLED** | `12B`: `minus_no_thin_class`; `12D`: `no_residue_filter_separates`, `plus5_plus13_filter_blind` |
| Fixed-base / scalar two-log $m$-circuit exclusions (even with Roth $\nu = 1$) | **FINITE-CEILING WALL** | `12D`: `circuit_ceiling_finite`, `roth_wall_at_two_pow_71`, `t12_actual_constant_closes_nothing` |
| Multi-circuit ($m \ge 2$) Ideal Waring cofactor ceiling alone | **BROKEN AT $m \ge 2$** | `12D`: `two_circuit_cofactor_exceeds`, `waring_blind_countermodels` |
| Balanced-block & `(2,4)`/`(3,5)` all-words $Q_g$ CRT cancellation | **KILLED** | `12E`: `full_Q_wall_2_4_all_words`, `full_Q_wall_3_5_all_words`, `exists_balanced_rotation_two` |
| Deterministic $2$-adic shadow chaining for unbounded divergence | **HORIZON-CAPPED** | `12F`: `mersenne_dominates`, `chain_free_continuation`; `12D`: `periodic_shadow_poly_cap`, `no_infinite_periodic_shadow` |
| **Surviving Corridor for Wave 13** | **OPEN / HIGH-LEVERAGE** | (1) Cross-circuit **non-scalar** coupling / $p$-adic + Archimedean global integrality on all $K$ cyclic cuts; (2) **Mersenne-core affine coalescence** & exact post-horizon carry renewal (`12F`); (3) **Two-switch / multi-switch algebraic collisions** (`12D` + `12E`); (4) Sharp quantitative **two-log prefactor + moving-shift Padé** (`T12 → T13`) for record unconditional $70+$ circuits |
