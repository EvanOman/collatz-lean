# Wave 20B — Cycle-Equation Obstructions on One-Swap Neighbours of Christoffel Words (All `K`) and a Linear-Density Window Class

## Status & Verification

- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes it. Both flagships exclude explicit classes of circuit words; the classes are exponentially large and have zero density among all words of their signature.
- **Lean:** `Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean` — 38 public theorems, 6 public definitions. Single-file `lake env lean` under a 12 GiB cap, `LEAN_NUM_THREADS=2`: **52.7 s** wall, **7.04 GiB** peak RSS (`7,382,236` KiB), 0 errors, 0 warnings. Zero `sorry` / `admit` / `native_decide` / custom `axiom`. EOF `#print axioms` on all 38: every one within `[propext, Classical.choice, Quot.sound]` (36 use all three, one uses `propext, Quot.sound`, one uses `propext`).
- **Imports:** `Collatz.Wave17.GlobalSixPertAndStripSwaps` only (already built; brings 16D and the T13/Padé two-log bounds transitively). No monolithic `import Mathlib`. `Collatz/Wave17/Wave17RedTeam.lean` was read, not imported; five of its private helpers are re-proved locally.
- **Script:** `scripts/wave20_20b.py` — stdlib, `int` / `Fraction` only; 61,816 exact assertions in 3.8 s, 22 MiB.
- **Integration step not done here:** the module is not registered in `Collatz.lean` (outside this track's files). `scripts/ci_audit.py` will report it as unregistered until `import Collatz.Wave20.ConvergentSwapAndDensityObstruction` is added.

## Headline

1. **Pillar 1 — the one-swap class on the path of `log₂ 3` is closed for every `K`.** For a `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` with `D(v) < 0` (together with the positive sign forced by a cycle, these are the pairs straddling `log₂ 3`: the upper principal and intermediate convergents), no word obtained from `u ++ v` by one adjacent swap is the circuit word of a Collatz cycle — any swap position, any `K`, no strip, band or prefix hypothesis (`christoffel_one_swap_no_cycle`). This is the object 17F named as open ("Top Attack #2").
2. **Pillar 2 — a class with a linear-size hypothesis.** On the same pairs, replace the prefix window `X` of `u ++ v` carrying at most half of the odd steps of `v` (`2·K(X) ≤ K(v)`) by any flat word of the same signature. No such word carries a Collatz cycle (`christoffel_half_window_no_cycle`). At `q_13`, `q_19`, `q_21` the window holds `29%`, `28%`, `47%` of all odd steps and the class has at least `2^9447`, `2^19171329`, `2^525853757` words, all of positive sign (`half_window_class_sign_nonvacuous`).
3. **The proof uses the cycle equation, not the sign.** A common divisor of `D` and the defect divides a non-zero integer that is smaller than `D`. Beyond `K = 79,334` no floor is used; the valley floor could not do the job there (script, section 3).

## Mechanism

Write `w₀ = u ++ v = a ++ X ++ b` and `w₁ = a ++ X' ++ b` with `X'` of the same `(K, S)` as `X`, `Δ = defectZ X' − defectZ X`, `D = 2^S − 3^K`. From 17C's exact determinant `defectZ w₀ · D(u) − defectZ u · D = 6·2^(S−3)·3^(K(u)−1)` and the jump `defectZ w₁ − defectZ w₀ = 2^S(a)·3^K(b)·Δ`:

```
defectZ w₁ · D(u) − defectZ u · D = 6·2^(S−3)·3^(K(u)−1) + 2^S(a)·3^K(b)·D(u)·Δ      (christoffel_window_exact_identity)
```

Any `g` dividing `D` and `t·defectZ w₁` is prime to 6, so units cancel and `2^S ≡ 3^K (mod g)` moves powers across. Three reduced residues result (`window_reduced_dvd`):

| residue | definition | available when |
|---|---|---|
| `redA` | `6·2^(S(X)+S(b)−3)·3^(K(u)−1−K(b)) + D(u)·Δ` | `K(b) + 1 ≤ K(u)` |
| `redB` | `6·3^(K(a)+K(X)+K(u)−1) + 2^(S(a)+3)·D(u)·Δ` | always |
| `redC` | `6·2^(S(X)+S(b)−3) + 3^(K(b)+1−K(u))·D(u)·Δ` | `K(u) ≤ K(b) + 1` |

`g ∣ t·red`. The residues are non-zero by parity (`redB_ne_zero`). Their size is controlled by a Stern–Brocot invariant proved here: every prefix `p` of a Christoffel word has `0 ≤ S(p)·K − K(p)·S ≤ K − 1` (`christoffel_prefix_height`), hence `2^S(p)·3^K(r) ≤ 2·2^S`, `2^S(r)·3^K(p) ≤ 2^S` on every split and `|D(u)|·3^K(v) ≤ 2·2^S`. For one swap (`Δ = ±6`):

```
|g|·3^K(v)        ≤ 20·|t|·2^S     if K(v) ≤ K(a) + 2
|g|·3^(K(v)−K(a)) ≤ 150·|t|·2^S    if K(a) ≤ K(v)                 (one_swap_common_divisor_cap)
|g|·3^(K(a)+3)    ≤ 60·|t|·2^S     if K(a) + 2 ≤ K(v)
```

A Collatz cycle is `g = D`, `t = 1`; a cycle of `3n + d` is `g = D`, `t = d`. So `150·2^S < D·3^L` with `2L ≤ K(v)` excludes every swap position (`one_swap_no_cycle_of_gap`).

**All `K`.** On straddling pairs unimodularity gives `K·(K(v)·log 3 − S(v)·log 2) < log 2`, so `K < 82·K(v)` for `K(v) ≤ 10^105` (T13) and `K < K(v)^9` always (Padé) (`straddling_pair_balance`). The Padé bound also gives `2^S ≤ (K^9 + 1)·D` (`pos_sign_gap_bound`). For `K ≥ 79,335` these combine to `2^S ≤ 2^(K(v)/3)·D` and `150·2^(K(v)/3) < 3^(K(v)/2)` (`straddling_pair_swap_size`). For `K ≤ 79,334` the flat-word floor of 15D/17C applies.

## Flagship signatures

```lean
theorem christoffel_one_swap_no_cycle {u v a b : List Circuit} {c₁ c₂ : Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    ¬ CircuitPath x (a ++ [c₂, c₁] ++ b) x

theorem christoffel_half_window_no_cycle {u v X X' b : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ b) (hX' : FlatWord X')
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hwin : 2 * circuitOdds X ≤ circuitOdds v) :
    ¬ CircuitPath x (X' ++ b) x

theorem one_swap_common_divisor_cap {u v a b : List Circuit} {c₁ c₂ : Circuit} {g t : ℤ}
    (huv) (heq : u ++ v = a ++ [c₁, c₂] ++ b) (hswap)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (ht : t ≠ 0) (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (a ++ [c₂, c₁] ++ b)) :
    (circuitOdds v ≤ circuitOdds a + 2 → |g| * 3 ^ circuitOdds v ≤ |t| * (20 * 2 ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a ≤ circuitOdds v →
      |g| * 3 ^ (circuitOdds v - circuitOdds a) ≤ |t| * (150 * 2 ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a + 2 ≤ circuitOdds v →
      |g| * 3 ^ (circuitOdds a + 3) ≤ |t| * (60 * 2 ^ circuitSteps (u ++ v)))
```

`OneSwapClass w` and `HalfWindowClass w` package the hypotheses; `one_swap_class_no_cycle_rotations` and `half_window_class_no_cycle_rotations` extend both results to every rotation of a class word and every power of a rotation.

## Theorem inventory (38 public)

| Group | Theorems |
|---|---|
| Exact identity and reduction | `window_defectZ_jump`, `christoffel_window_exact_identity`, `window_reduced_dvd`, `redB_ne_zero` |
| Stern–Brocot prefix bounds | `christoffel_prefix_height`, `christoffel_split_pow_le`, `christoffel_cutDenZ_u_le`, `christoffel_prefix_cutDenZ_u_le` |
| General window (any `X'`, any `t`) | `redB_size`, `window_common_divisor_cap`, `window_no_cycle_of_size`, `window_dcycle_offset_bound` |
| One swap | `one_swap_common_divisor_cap`, `one_swap_no_cycle_of_size`, `one_swap_no_cycle_of_gap`, `one_swap_dcycle_offset_bound` |
| Linear forms, all `K` | `pos_sign_gap_bound`, `straddling_pair_balance`, `straddling_pair_gap`, `straddling_pair_swap_size`, **`christoffel_one_swap_no_cycle`** |
| Flat windows | `flatDefectWeight_add_le`, `flat_window_defect_diff_le`, `flat_window_no_cycle_of_size`, **`christoffel_half_window_no_cycle`** |
| Classes | `one_swap_class_no_cycle`, `half_window_class_no_cycle`, `no_cycle_rotation_power_closed`, `one_swap_class_no_cycle_rotations`, `half_window_class_no_cycle_rotations`, `half_window_class_exponential`, `half_window_class_large` |
| Tests | `convergent_one_swap_witnesses`, `one_swap_class_sign_nonvacuous`, `convergent_size_criterion_holds`, `half_window_class_sign_nonvacuous`, `one_swap_control_cycle_3n_plus_1015513`, `christoffel_anchor_deletion_witness` |

## Acceptance tests (16D tests 1–7, 17F tests 8–13)

| # | Test | Result |
|---|---|---|
| 1 | Density (`q ≥ 0.4146·K` positive-defect circuits) | **Pass.** Every class word is flat with signature `(K, S)` of a Christoffel word: `2K − S ≈ 0.415·K` circuits `(2,1)`, all of positive defect. No bounded-`r`/`q` hypothesis. |
| 2 | `d`-specificity | **Pass, named step.** The caps hold for every `3n + d` as `D·3^J ≤ c·d·2^S`; only `d = 1` turns them into an exclusion. `one_swap_control_cycle_3n_plus_1015513`: a word of `OneSwapClass` (signature `(17, 27)`) carries a cycle of `3n + 1015513` through `165495313`, coprime to the offset. |
| 3 | Sparsity | **Reported.** One-swap class: 13 words at `(41, 65)`, 103 at `(306, 485)` — linear in `m`. Half-window class (longest window): `C(4,2) = 2^2.6` of `2^18.4` at `(41, 65)`, `C(15,10) = 2^11.6` of `2^151.7` at `(306, 485)`, `C(32525, 23076) ≈ 2^28269` at `q_13` (`log₂/m = 0.25`). Exponential in `m` wherever `K(v)/K` is bounded below; still zero density. |
| 4 | Common factor | **Pass.** Not a `gcd` filter: `one_swap_common_divisor_cap` bounds every common divisor. Script: 142 one-swap neighbours with `gcd(D, defect) > 1` for `K ≤ 40` (e.g. `g = 29` at `(41, 65)`), all inside the caps, each realised as a cycle of `3n + D/g`. |
| 5, 6 | Linear-forms accounting | Two logarithms only: T13 window `1/(82K)` up to `10^105`, Padé exponent `9` at all heights. No three-log bound. |
| 7 | Barrier | No theorem is named a barrier. Both negative witnesses are `DPath` cycles. |
| 8 | Sign-only | **Pass.** `one_swap_class_sign_nonvacuous`: `∃ w, 3^K < 2^S ∧ OneSwapClass w ∧ 79335 ≤ K`. `half_window_class_sign_nonvacuous`: `≥ 2^9447` such words at `q_13`, `≥ 2^19171329` at `q_19`, `≥ 2^525853757` at `q_21`. |
| 9 | Hypothesis deletion | **Pass on the quantitative statement; see the limit below.** `christoffel_anchor_deletion_witness`: with `StandardPair` weakened to flatness, `((1,1)(2,1))^4` carries a cycle of `3n + 5` through `29` and violates the offset bound (`517135·3^10 > 750·2^20`). Size comparison: the control cycle of test 2 lives where `c·d·2^S < D·3^J` fails. |
| 10 | Convergents | **Pass.** `convergent_one_swap_witnesses`: a positive-sign class word with no cycle at each of `(41, 65)`, `(190537, 301994)`, `(397573379, 630138897)`, `(6586818670, 10439860591)`. `convergent_size_criterion_holds`: at `q_13`, `q_19`, `q_21` the residue is smaller than `D` (`150·2^S < D·3^(K(v)/2)`), so the cycle equation excludes there. The free bounds `K < 82·K(v)` are inputs, not the conclusion. |
| 11 | Ceiling | Reach in `K` is unbounded. Reach in perturbation size: one swap (Pillar 1); a window of `K`-length `≤ K(v)/2` (Pillar 2), i.e. a fraction between `1/164` (T13 range) and `1/2` of the odd steps. |
| 12 | Control families | `3n + d`: test 2. `3n − 1`: the cycles at `5` and `17` have signatures `(2, 3)`, `(7, 11)` with `2^S < 3^K`; the sign hypothesis `3^K ≤ 2^S` of every cap fails. `5n + 1`: not addressed (the identity is specific to multiplier 3). |
| 13 | Corridor cost | Not applicable: no compute corridor. |

**Limit on test 9.** The conclusion "no Collatz cycle" cannot be shown to fail on any word without exhibiting a Collatz cycle. Deletion is therefore tested on the statements that carry the same hypotheses and a falsifiable conclusion (the common-divisor cap and the `3n + d` offset bound). `hlt_v` (`D(v) < 0`) is a scope restriction: `one_swap_no_cycle_of_size` does not use it.

## Script findings (`scripts/wave20_20b.py`)

- **Identity and reduction.** All 270 positive-sign standard pairs with `K ≤ 46`, 2,804 one-swap neighbours: identity, `g ∣ red`, `red ≠ 0` hold on all; `min |red| < D` on 2,801. The three exceptions have `K ≤ 8`. `D ∣ defect` never occurs.
- **Odd convergents `q_3 … q_27`.** Continued fraction of `log₂ 3` certified to 29 terms from 110-digit enclosures. Uniform criterion `150·2^S < D·3^(K(v)/2)`: fails at `q_3`, `q_5` (below the floor), holds exactly at `q_7 … q_13` and by enclosure at `q_15 … q_27`. Exact scan of every swap position at `q_5` (13), `q_7` (103), `q_9` (5,301): the position-explicit Lean criterion holds on all of them.
- **Mechanism (a), valley pinning.** Pseudo-valleys `1 + defect/D` of swap neighbours over all rotations, rigorous interval arithmetic:

  | convergent | min valley | max valley | floor `6,174,023,680` |
  |---|---|---|---|
  | `q_5` | 853 | 1,419 | excludes |
  | `q_7` | 67,946 | 121,080 | excludes |
  | `q_9` | 2.06e8 | 3.48e8 | excludes |
  | `q_11` | 5.21e9 | 8.78e9 | straddles |
  | `q_13` | 7.10e11 | 1.20e12 | **silent** |

  Valleys are pinned within a factor 1.7 but scale as `K/(3Λ)` (`≥ 2.9e14` at `q_15`, `≥ 2.2e20` at `q_21`). From `q_13` on only integrality excludes.
- **Mechanism (b), the `S`-unit congruence.** This is the reduction above; the largest residue has 24,199 bits against 24,712 for `D` at `q_9`.
- **Pillar 2.** 10 positive-sign path pairs with `K ≤ 700`, 79 windows, 2,768 rewritten words: `|redB| < D` on all, `D ∣ defect` on none.
- **Two swaps anywhere** (evidence only): 562 words on path pairs with `K ≤ 110`, `D ∣ defect` on none. Two distant swaps give two unit terms and no small residue; the method does not cover them.

## Pillar 2 candidates

- **Candidate A (density of `(1,1)` circuits).** No signature-level bound below `log₂ 3 − 1 = 58.4963%` exists: `(1,1)^α ++ [(K − α, 1)]` with `α = S − K − 1` has the signature of the convergent, positive sign and density `0.584957` at `q_13`. Those words have one non-trivial circuit and fall to the bounded-`r` theorems. Nothing new claimed.
- **Candidate B (density of steep circuits).** `(1,2)^9 ++ [(23,1)]` has 90% steep circuits and `1 < 2^S/3^K < 2`; every density `c < 1` passes the sign test. No theorem claimed.
- **Candidate C (linear perturbation density).** Delivered in window-confined form by `christoffel_half_window_no_cycle`.

## Limits

- Both flagships need `D(v) < 0`. For positive-sign pairs with `D(v) > 0` the exact residue is still smaller than `D` in every case computed, but the crude Lean constants fail at some `K ≤ 43`; not formalised.
- Pillar 2 needs the rewriting confined to one prefix window with `2·K(X) ≤ K(v)`. `K(v)/K` is not bounded below along the whole path: `K < 82·K(v)` holds for `K(v) ≤ 10^105`, beyond that only `K < K(v)^9`. `flat_window_no_cycle_of_size` covers windows starting at `K(a) ≤ K(v)` under an explicit size hypothesis.
- Scattered multi-swap neighbours (the corridor class of 17E) are untouched.
- For `K ≤ 79,334` the exclusion is the earlier flat-word floor, not this mechanism.

## Elimination Filter notes for the next wave

| Route | Status |
|---|---|
| One-swap neighbours of Christoffel words on the path of `log₂ 3` | **Closed for all `K`** (`christoffel_one_swap_no_cycle`) |
| Valley floor as the tool for swap neighbours beyond `q_13` | Dead: pseudo-valleys `≥ 7.1e11` at `q_13`, growing as `K/(3Λ)` |
| Signature-level density bounds for `(1,1)` or steep circuits | Dead: sharp witnesses at every convergent |
| Single-window residue for scattered multi-swaps | Dead as stated: two unit terms, residue not small |
| Pairs with `D(v) > 0`; windows not anchored at the prefix; windows longer than `K(v)/2` | Alive: same identity, sharper size bookkeeping needed |
| Two or more windows | Alive, open: needs a second relation beyond the determinant against `u` (the determinant against `v`, `standardFlatPair_det_v_exact`, is the natural candidate) |
