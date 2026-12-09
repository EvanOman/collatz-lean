# Wave 14E (Post-Pivot Cycle Forcing XIX): $g$-Fold Cyclotomic Descent, Kernel-Certified SLP Aperiodicity & High-Spread `3n+d` Forcing

## Status & Verification
- **Counterexample to `Collatz.Conjecture` found: NO.** All **350** newly replayed exact positive integer lifts $\ge 2^{71}$ (`30` from `progN23G6` + `320` high-spread square-window-escaping excursions with climbs $A \in [122, 200]$) dropped below $2^{71}$ (crossing steps `650–1,951`), and all **15,726** high-spread 2- and 3-circuit `3n+1` words tested had $D = 2^S - 3^K \nmid C(w)$.
- **New `d < 439` integer square-window-escaping cycle (`min > d`, `max > min²`) found: NO.** Across all odd $d < 3{,}000$ prime to $3$ (`4,334` primitive multi-circuit cycles scanned, including a deep search up to starting valley `200,000` for every $d < 440$, plus an exploratory scan up to $d < 10{,}000$), Wave 13D's `d = 439` (`48` circuits, `(K,S) = (126, 200)`, valleys `4,513 .. 48,355,007 > 4,513²`) remains the **unique** integer square-window escape with `min > d`.
- **Lean module:** [`Collatz/Wave14/HalfPeriodDescentAndSpreadForcing.lean`](../../Collatz/Wave14/HalfPeriodDescentAndSpreadForcing.lean) — **53 public theorems** (`1,592` lines), compiled cleanly via `systemd-run --user --scope -p MemoryMax=14G lake env lean` (**39.65 s** wall, peak RSS **7.33 GiB** [`7,689,912 KiB`], exit `0`, zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide`, NO monolithic `import Mathlib`). All 53 EOF `#print axioms` lines depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact verification script:** [`scripts/wave14_14e.py`](../../scripts/wave14_14e.py) — 100% exact arbitrary-precision `int`/`Fraction` arithmetic (**90,148 exact assertions**, **26.3 s** wall, peak RSS **26.4 MiB** `< 1 GiB`).
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`). Only the three owned Wave 14E files were created/edited.

---

## Pillar 1 — $g$-Fold Cyclotomic Descent & Exact Primitivity Classification (Lean 4)

### Generalizing `half_period_collision_iff` to Arbitrary $g$
Wave 13D proved that switching a block at two sites a half-period `(s, k)` apart multiplies the numerator change by $2^s + 3^k$ and collapses full-$D$ collision to $(2^s - 3^k) \mid \Delta$. Wave 14E generalizes this to **arbitrary $g$-fold cyclotomic switches** across heterogeneous separator blocks `ms = [m_0, ..., m_{g-2}]` of uniform signature `(k_m, s_m)`:
- **`geomSum`** ($Q_g(x, y) = \sum_{r=0}^{g-1} x^r y^{g-1-r}$), `geomSum_mul_sub` ($(x - y)\,Q_g(x, y) = x^g - y^g$), and `ghostSum_replicate` ($C(b^g) = Q_g(2^{|b|}, 3^{k(b)})\,C(b)$).
- **`gfold_cyclotomic_switch`:** Replacing `a` by `a'` at all $g = |\text{ms}| + 1$ sites equally spaced by `(k, s)` moves $C(w)$ by exactly $2^{|p|}\,3^{k_t}\,Q_g(2^s, 3^k)\,(C(a') - C(a))$ (specializing to Wave 13D's `half_period_double_switch` at `ms = [m]`).
- **`gfold_cyclotomic_collision_iff`:** For $k > 0$, $3^k < 2^s$, and $D_g = 2^{gs} - 3^{gk} \mid C(w)$,
  $$D_g \mid C(w') \iff (2^s - 3^k) \mid \bigl(C(a') - C(a)\bigr).$$
- **`gfold_cyclotomic_divisor_descent`:** Sub-period descent on any $(dhk, dhs)$ word: switching across $h$ sites spaced by $(dk, ds)$ collapses full-$D_{dh}$ collision to $(2^{ds} - 3^{dk}) \mid (C(a') - C(a))$.
- **`masked_cyclotomic_switch_diff`:** Exact formula for switching a **subset** of sites given by `mask : List Bool`, breaking the $Q_g$ factor and yielding arbitrary linear combinations $\sum_{r : \text{mask}[r]=1} (2^s)^r (3^k)^{g-1-r}$ (the exact mechanism behind multi-site knapsack cancellation).

### Exact Classification of Primitivity under Multi-Site Cyclotomic Switches
We first establish the **coprime-base period theorem** (`period_of_coprime_base`, `isPrimitive_of_coprime_base_iff`): for any word `w` of signature `(g k, g s)` with `Nat.Coprime k s`, every divisor period $t \mid gs$ is a multiple of $s$, so `IsPrimitive w` holds iff $w.\text{rotate}((g/p)s) \ne w$ for every prime $p \mid g$. This yields a complete dichotomy:
1. **Uniform $g$-fold switch preserves block periods (`uniform_switch_block_period_iff`) and forces periodicity on $b^g$ (`uniform_switch_forces_periodicity`):** applying the same switch $a \mapsto a'$ across all $g \ge 2$ copies of a periodic base NEVER breaks periodicity.
2. **Exact preservation on coprime bases (`uniform_switch_primitivity_iff_of_coprime`):** when `Nat.Coprime k s`, a uniform $g$-fold switch satisfies `IsPrimitive w' ↔ IsPrimitive w`.
3. **Sharpness of `Nat.Coprime k s` (`uniform_switch_destroys_primitivity_noncoprime`):** when $\gcd(k, s) > 1$, a uniform $g$-fold switch CAN destroy primitivity! Concrete kernel-proved witness at `g = 3, s = 8, k = 4` (length `24`): `cyclotomicBlocks [1,0] [m₀, m₁, m₂]` is **primitive**, while the uniform 3-fold switch `cyclotomicBlocks [0,1] [m₀, m₁, m₂]` has **period 12** (`¬ IsPrimitive`).
4. **Exact masked-switch classification (`masked_switch_primitivity_iff_of_coprime`):** on a periodic coprime base `b^g` with $a \ne a'$, switching at sites selected by `mask` yields **`IsPrimitive w' ↔ IsPrimitive mask`**. In particular, a **single-site switch** always produces a primitive word (`single_site_switch_primitive`), while any **periodic mask** forces periodicity (`periodic_mask_forces_periodicity`).

---

## Pillar 2 — Kernel-Certified SLP Aperiodicity (`slpGet` & Bařina `g > 1` Witnesses)

Closing Wave 13E's Priority #1, we extend the straight-line program evaluators of Waves 12E/13E with an exact $O(|p|)$ random-access bit extractor `slpGet` (zero word expansion, structurally fuel-recursive for fast kernel reduction):
- **Exactness:** `slpGet_eq : slpGet p pos = (slpWord p)[pos]?` proved via `EnvSound` (`EnvSound.runLenIns`, `getAtFuel_eq`).
- **Kernel shift refuters & primitivity certifiers:** `getElem?_rotate`, `not_rotate_of_getElem?_ne`, `slp_not_rotate_of_witness`, `slp_primitive_g2`, `slp_primitive_g4`, `slp_primitive_g6`, plus the bonus algebraic `Q_d` non-periodicity obstruction `not_rotate_of_Q_non_dvd`.
- **Simultaneous kernel certification (Aperiodicity + Bařina Floor $\ge 2^{71}$ + Prime Cancellation):**

| Lean theorem | Witness SLP | $g$ | Word length $S$ | Cancelled $M$ | Floor | Kernel mismatch witness(es) |
|---|---|---|---|---|---|---|
| `barina_n23_g4_certified_aperiodic` | `progN23G4` (12E) | `4` | `871,907,178,468` | `6` primes (51-bit) | $\ge 2^{74} \ge 2^{71}$ | `p = 2`: `pos = 548` (`1 ≠ 0`) |
| `barina_n27_g4_certified_aperiodic` | `progN27G4` (12E) | `4` | `73,362,960,762,816` | `9` primes (75-bit) | $\ge 2^{87} \ge 2^{71}$ | `p = 2`: `pos = 231` (`1 ≠ 0`) |
| `barina_n23_g6_certified_aperiodic` | `progN23G6` (new, 505 ins) | `6 = 2·3` | `1,307,860,767,702` | `7·67·73·425857` (every $p < 2^{25}$) | $\ge 2^{74} \ge 2^{71}$ | `p = 2` (`t = 3S₁`) & `p = 3` (`t = 2S₁`): `pos = 9` (`1 ≠ 0`) |

All `30` exact positive integer lifts $\ge 2^{71}$ of `progN23G6` dropped below $2^{71}$ (crossing steps `650..1002`). Unlike modular `Q_p` refutation, `slpGet` does **not** depend on $Q_p \nmid C(w)$ and therefore certifies aperiodicity even for hypothetical genuine cycle words.

---

## Pillar 3 — High-Spread Multi-Circuit Forcing & Exact `3n+d` Spread Census

### Universal Exact Arc Bounds & Sharp Bařina Escape Thresholds (Lean 4)
- **`arc_growth_bound`:** Along any trace `w` of `3n + d` (`d` odd) from `x` to `y`, $2^{k}(y + d) \le 3^{k}(x + d)$.
- **`arc_fall_bound`:** Along any trace `w` of `3n + d` (`d` odd) from `x` to `y`, $3^{k} x \le 2^{s} y$.
- **`square_escape_climb_lower` & `square_escape_fall_lower` & `square_escape_cycle_min_length`:** Any `3n + 1` cycle with minimum valley $x \ge 2^{71}$ escaping the square window ($y \ge x^2$) MUST have:
  - climbing arc odd count $k_{\text{climb}} \ge \mathbf{122}$ (**sharp**: $3^{121}(2^{71}+1) < 2^{121}(2^{142}+1)$),
  - return arc length $s_{\text{fall}} \ge \mathbf{72}$ (when $k_{\text{fall}} > 0$; **sharp**),
  - total cycle length $S \ge \mathbf{194}$ and $K \ge \mathbf{122}$.

### Exact `3n+d` Spread Census (`scripts/wave14_14e.py`) & Small-`d` Champions (Lean 4)
Scanning all odd $d < 3{,}000$ prime to $3$ (`d < 440` deep up to starting valley `200,000`; `439 ≤ d < 3,000` up to `max(25,000, 12d)`; `4,334` primitive multi-circuit cycles; plus exploratory scan up to $d < 10{,}000$):

| Regime | Exact minimum $d$ found | Witness `(m, K, S)` | Valleys `(min, max)` | Count in $d < 3{,}000$ | Lean theorem |
|---|---|---|---|---|---|
| Integer escape (`min > d`, `max > min²`) | **`d = 439`** | `(48, 126, 200)` | `(4513, 48,355,007)` | **`1` (UNIQUE!)** | `Wave13D.plus439_escapes_square_window` |
| Closest runner-up below `439` (`min > d`) | **`d = 307`** | `(17, 48, 78)` | `(353, 93,523)` (`93523/353² ≈ 0.7505`) | — | `plus307_closest_below_439` |
| Integer escape (`min > 1`, `max > min²`) | **`d = 19`** | `(3, 5, 11)` | `(5, 31)` (`31 > 5²`) | `1,650` | `plus19_escapes_integer_square_window_below_d` |
| Rational escape (`min > d`, `max·d > min²`) | **`d = 11`** | `(4, 8, 14)` | `(13, 35)` (`35·11 = 385 > 13²`) | `386` | `plus11_escapes_rational_square_window` |

Why is `min > d` + `max > min²` so rare as $d$ grows? By `arc_growth_bound`, any integer escape with `min > d` forces $(3/2)^{k_{\text{climb}}} > \min / 2 > d / 2$, requiring an increasingly long unbalanced climbing arc without coalescing into a lower cycle — making `d = 439` a genuinely rare arithmetic fluke (unique up to $d < 10{,}000$).

### High-Spread `3n+1` Forcing (`d = 1`)
- **Unbalanced 2- and 3-circuit sweep:** Tested **15,726** high-spread words (`1^{k_1} 0 1^{k_2} 0^l` and `1^{k_1} 0 1^{k_2} 0 1^{k_3} 0^l`, $K \le 194$) for exact divisibility $D = 2^S - 3^K \mid C(w)$: **0 hits**.
- **Bařina-scale high-spread square-window-escaping lifts ($\ge 2^{71}$):** At convergent `n = 27` (rational floor $\sim 2^{87}$), replacing a balanced prefix by `1^{160} 0^{94}` preserves `(K, S)` and pushes the rational peak past $2^{87} \cdot (3/2)^{160} > 2^{180} > (2^{87})^2$ (escaping the square window at the Bařina scale!). Replaying **320** exact positive integer lifts $\ge 2^{71}$ across climbs $A \in \{122, 140, 160, 180, 200\}$ and falls $B \in \{72, 82, 94, 106, 117\}$: **all 320 dropped below $2^{71}$** (crossing steps `712..1,951`), **0 cycles found**.

---

## Honest Limits & Wave 15 Priorities
- **Honest limits:** (1) Nothing here proves or refutes `Collatz.Conjecture`. (2) Our $3n+d$ census is exhaustive only up to the per-$d$ starting-valley ceiling (`200,000` for $d < 440$; `300,000` in our exploratory pass), not all of $\mathbb{N}$ (a giant convergent divisor $d \mid 2^S - 3^K$ could in principle host an unsearched high-valley cycle, though `arc_growth_bound` makes integer square-escape exponentially harder at large `min`). (3) `gfold_cyclotomic_collision_iff` constrains $g$-fold symmetric perturbations, which (by `uniform_switch_forces_periodicity`) preserve periodicity on $b^g$; breaking periodicity requires non-uniform masks (`masked_cyclotomic_switch_diff`).
- **Wave 15 priorities:**
  1. Combine `slpGet` + `Itv` into a kernel-certified **high-spread Bařina SLP witness** that simultaneously certifies `IsPrimitive`, rational floor $\ge 2^{71}$, rational **square-window escape** ($\max_{\text{rat}} > \min_{\text{rat}}^2$), AND prime cancellation at `n = 27`.
  2. Attack Wave 13D's core surviving obstruction: derive an effective lower bound on $F(w) \bmod (2^S - 3^K)$ or a 3-circuit-coupled sub-exponential budget $K \le o(B^m) \log_2 X$ that breaks the $B > 1$ exponential wall while failing on `3n+439` and the rational family.
