# Wave 13E (Post-Pivot Cycle Forcing XVII): Kernel-Certified Bařina Floors, Non-Consecutive / Two-Switch Forcing & `g = 2` All-Words Wall

## Status & Verification
- **Counterexample found: NO.** All **3,256** integer-lift replays at the Bařina scale dropped below $2^{71}$ (crossing steps 565–1002); no `3n+1` cycle word was found.
- **Lean module:** [`Collatz/Wave13/TwoSwitchCollisionsAndValleyForcing.lean`](../../Collatz/Wave13/TwoSwitchCollisionsAndValleyForcing.lean) — **44 public theorems** (`1,572` lines), independently audited via `lake env lean` (`AUDIT_13E_EXIT=0`, **50.7s** wall time, peak RSS **7.24 GiB**, zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide` / monolithic `import Mathlib`). All 44 EOF `#print axioms` lines depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact verification script:** [`scripts/wave13_13e.py`](../../scripts/wave13_13e.py) — exact arbitrary-precision `int` arithmetic only (`unsolved: []`, 15 Bařina-scale switched words cancelling every prime $< 2^{26}$ of $D$ up to **130-bit $M$**, 3,256 exact lifts replayed).
- **Frozen target:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Pillar 1 — Kernel-Certified Bařina $2^{71}$ Floor Evaluator in Lean 4
- **Exact SLP interval evaluator:** `Itv`, `itvNil_sound`, `itvBit_sound`, `itvCat_sound`, `runItv_sound`, `slpItv_sound` compute directed-rounding fixed-point enclosures ($2^{-P}$ units) for $3^K/2^S$, $C(w)/2^S$, and the minimum prefix drift $\min_j 3^{k_j}/2^j$ directly over straight-line programs without ever expanding the $10^{11}\text{–}10^{14}$-letter word.
- **Kernel floor theorems:** `floor_of_sound`, `cycle_floor_of_sound`, `integer_cycle_floor_of_sound`, `slp_floor`, **`slp_floor_ge_two_pow_71`**, **`slp_integer_cycle_ge_two_pow_71`**, `slp_denominator_enclosure`.
- **Kernel-certified Bařina-scale witnesses (all rational states $\ge 2^{71}$ proved in Lean's kernel!):**
  - `barina_wave12_witness_floors` & `barina_standard_word_floors` & `barina_denominator_enclosures` (promoting Wave 12E's Python-only floor checks to Lean theorems!)
  - `barina_n27_multi_switch_witness` (certified $\ge 2^{87}$, 39-bit $M$, multi-switch `DBA`)
  - `barina_n27_nonconsecutive_witness` (certified $\ge 2^{87}$, 39-bit $M$, non-consecutive `DB` only!)
  - `barina_n25_g2_multi_switch_witness` (certified $\ge 2^{83}$, 71-bit $M$)
  - `barina_n27_g2_multi_switch_witness` (certified $\ge 2^{87}$, 87-bit $M$)

---

## Pillar 2 — Non-Consecutive Switches, Multi-Switch Rigidity & Deeper Prime Sieving ($< 2^{26}$)
- **Non-consecutive standard-word commutators (`scripts/wave13_13e.py`):** Computed exact commutators $\kappa = C(vu) - C(uv)$ for all pairs $(W_j, W_i)$ through $W_8 = (665, 1054)$ — e.g. type `D` (`W_1, W_3`, $\kappa = -408$), type `B` (`W_2, W_4`, $\kappa = 2{,}299{,}392$, non-power-of-two!), alongside consecutive type `A` (`W_3, W_4`, $\kappa = 2^{25}$).
- **Bařina-scale multi-switch cancellation (`15` switched words, `unsolved: []`):** Cancelled **every prime $< 2^{26}$** dividing $D = 2^S - 3^K$ across `n = 23, 25, 27` ($g \in \{1,2,3,4,6\}$, including non-consecutive-only `DB` words!) up to **121-bit** (`n=27, g=4`, including prime `48,105,653`) and **130-bit $M$** (`n=27, g=6`, 13 primes). All **3,256** positive integer lifts dropped below $2^{71}$.
- **Multi-switch rigidity theorems in Lean 4:** `window_identity`, `ghostSum_diff_width`, **`window_rigidity`**, `SwitchPath.diff_bound`, **`switch_count_lower_bound`**, `window_span_lower`, **`denominator_rigidity_of_gap`**, and **`barina_n27_switch_rigidity`** — establishing explicit lower bounds on the window span and number of bounded-commutator switches $r$ required to separate two distinct cycle words (confirmed across all 28,444 unordered common-modulus pairs for $S \le 12$: 0 at $r=1$, 1,244 at $r=2$, max window-rigidity ratio $73/144$).

---

## Pillar 3 — Closing Wave 12E's `g = 2` All-Words Wall & Valley-Forced $Q_g$ Classification
- **Closed `g = 2` all-words theorem in Lean 4:** **`g2_all_words_wall`** proves that for every word $w$ of signature `(2k, 2s)` with $W(k,s) = (2^{s-k}-1)(3^k-2^k) < 2^s + 3^k$, `(2^s + 3^k) ∣ C(w)` forces period $s$ (`g2_wall_one`, `g2_wall_succ`, `g2_wall_sporadic_widths`), AND **`g2_wall_fails_2_6`** gives the sharp minimal counterexample at `(k, s) = (2, 6)` ($w = \text{111010000000}$, $C(w) = 73$, primitive!).
- **Valley-forced all-`g` classifications in Lean 4:** `trace_of_dvd`, `valley_wall_q13_slope_8_5`, **`full_Q_classification_5_8`**, `valley_wall_q47_slope_7_4`, and **`full_Q_classification_4_7`** completely classify $Q_g \mid C(w)$ for `(5,8)` and `(4,7)` across every $g \ge 1$.
- **Extended exact census (`scripts/wave13_13e.py`):** Extended valley-forced classification up to `(13, 21)` ($q = 502{,}829$, $n^* = 7{,}864{,}971$, `11,321` cycles, `1,631` non-periodic $g \ge 2$ solutions) — **zero** cycles across all bases had $q \mid \text{state}$ (except the trivial `(2,4)` $q=7$ cycle).

## Wave 14 Priorities
1. Extend the kernel SLP interval evaluator to also certify **aperiodicity** (`minimalPeriod = S`) of switched $g > 1$ words directly in Lean 4.
2. Connect `denominator_rigidity_of_gap` with Theory T13's `two_log_window_sharp` (`1/(82 K)` up to `10^{105}`) for an explicit all-signature switch-distance lower bound on Bařina-scale words.
