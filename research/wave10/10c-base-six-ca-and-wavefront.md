# Wave 10C — Base-6 cellular automaton, exact light cones, and periodic-wavefront obstructions

**Bottom line.** Base 6 really does make the Collatz map a carry-free local rule, and that
is now machine-checked. It does **not** make the problem easier: the light cone it gives is
exact but contains no dynamics, the binary Mersenne core survives unchanged as the all-fives
block, and the entire locality package holds verbatim for `3n−1` and `5n+1`, where the
conjecture's analogue is false. No divergent wavefront was found; none can be periodic.

No progress toward proving or refuting `Collatz.Conjecture` itself.

Files:
- `Collatz/Wave10/BaseSixCAAndWavefrontForcing.lean` — 85 public theorems, 0 `sorry`/`admit`/
  custom `axiom`/`native_decide`, 0 warnings, `lake env lean` ≈ 10 s. `#print axioms` on every
  public theorem: all within `[propext, Classical.choice, Quot.sound]`.
- `scripts/wave10_10c.py` — exact-integer experiments (sections A–F).
- `Collatz/Statement.lean` untouched (SHA-256 `9932b904…c74f` re-checked).

Notation: `T n = n/2` (even), `3⌊n/2⌋+2 = (3n+1)/2` (odd); `K` = number of odd steps among
the first `t`; `dig n i` = `i`-th base-6 digit. `Tg p c` is the family "odd `n ↦ p⌊n/2⌋+c`":
`(3,2)` = `3n+1`, `(3,1)` = `3n−1`, `(5,3)` = `5n+1`, `(3,4)` = `3n+5`.

## 1. Corrections to the brief

The brief's "miracle" is true in its core and wrong or overstated in four places.

| Claim in the brief | Verdict |
|---|---|
| `3m+2` never carries in base 6 | **True.** `zero_carry`, `mul_add_mod_two_mul`. |
| Every output digit depends only on `(d_{i+1}, d_i)` | **False for the odd shortcut step.** It needs three cells `(d_{i+1}, d_i, d_{i−1})`: it is halving (looks left) composed with tripling (looks right). Exact rule in `base6_step_exact`. The even step and the unshortened frozen step `3n+1` are 2-cell (`frozen_step_base6`). |
| "Zero nonlocality" | **Overstated.** The rule applied at every cell is selected by the parity of the lowest digit. That broadcast is the whole problem, relocated. |
| Light cone: top `L` digits depend on top `L+t` digits and the parity sequence | **True, and much stronger — which is the bad news.** The part above position `K` is exactly `⌊n/2^(t+K)⌋`; it depends on the parity sequence only through the count `K`. |
| Periodic signal with `K/P > log₃2` cannot occur | **True, and the density hypothesis is unnecessary.** Any eventually periodic parity signal forces a cycle; on positive integers it then has `3^K < 2^P`. |
| `3n−1` zero-carry, `3n+5` carries | **Both true** (`threeNplusFive_carry_ripple`: the carry runs through arbitrarily long blocks). The first is a barrier, not a feature — see §4. |
| Base 6 might crush the Mersenne core | **False.** `T^j(2^(2j) − 1) = 6^j − 1`: the all-fives block is the Mersenne core's midpoint. |

## 2. Pillar 1 — the automaton (Lean)

**Local rules.**
- `dig_half`: `dig (n/2) i = 3·(dig n (i+1) mod 2) + ⌊dig n i / 2⌋`.
- `dig_triple_succ`: `dig (3m) (i+1) = 3·(dig m (i+1) mod 2) + ⌊dig m i / 2⌋`. The carry out of
  a cell is `⌊d/2⌋`, independent of the carry in — this is the precise sense of "no ripple".
- `base6_step_exact` (odd `n`): `dig (T n) 0 = 3·((d₁ + ⌊d₀/2⌋) mod 2) + 2 ∈ {2,5}` and
  `dig (T n) (i+1) = 3·((d_{i+2} + ⌊d_{i+1}/2⌋) mod 2) + ⌊(3·(d_{i+1} mod 2) + ⌊d_i/2⌋)/2⌋`.

**Executable automaton.** `caStep : List ℕ → List ℕ` (`halfL`, `tripleL`) works on
little-endian digit lists with no normalisation pass.
- `base6_CA_exact`: `ofDigits 6 (caStep (digits 6 n)) = T n`; `base6_CA_iterate` for `t` steps.
- `caStep_lt`: cells stay in `{0..5}`. `caStep_length`: tape grows by 0 or 1 cell.
- `conjecture_iff_base6_CA`: the frozen `Collatz.Conjecture` is equivalent to "every positive
  `n`'s digit list reaches value 1 under `caStep`" (via `conjecture_iff_shortcut`,
  `shortcut_iterate_eq_iter : T^[t] n = Collatz.iter (t + K) n`).

**Digit length.** `digit_length_change`: an even step changes `⌊log₆⌋` by −1 or 0, an odd step
by 0 or +1 (`digits_length_change` for `Nat.digits`).

**Light cone.**
- `lightcone_exact`: `⌊T^t(n) / 6^K⌋ = ⌊n / 2^(t+K)⌋`.
- `lightcone_decomposition`: `T^t(n) = 6^K·⌊n/2^(t+K)⌋ + T^t(n mod 2^(t+K))`, and the second
  term is `< 6^K`.
- `lightcone_depends_only_on_top`, `lightcone_digit`, `lightcone_high_digits`: cut-level and
  digit-level forms. `injected_block_lt`: once `n < 2^(t+K)` everything is injected digits.

What this means: at time `t` the tape is *(the input shifted right by `t+K` bits, re-read in
base 6)* followed by *`K` injected digits*. The left part is the linear map `n ↦ n·3^K/2^t`
and nothing else. A divergent orbit's left edge is not driven by any front dynamics; it is
`log₆ n + K·log₆3 − t·log₆2` up to one digit. Every hard question lives in the `K` injected
digits, i.e. in `T^t(n mod 2^(t+K))` — the original problem.

## 3. Pillar 2 — wavefront obstructions (Lean)

**Periodic signals.**
- `parity_affine`: equal parity signals for `t` steps ⇒ `2^t·(T^t x − T^t y) = p^K·(x − y)`.
- `parity_vector_determines_residue`: hence `2^m | x − y` (the signal is the 2-adic expansion);
  converse `congr_same_parity`; `shadow`: `T^t(2^t q + s) = 3^K q + T^t(s)`.
- `eventually_periodic_parity_forces_cycle`: if the signal has period `P` from time `a`, then
  `T^(a+P) n = T^a n`. Proof: `T^a n − T^(a+P) n` is divisible by every power of 2.
- `no_periodic_base6_divergent_wavefront`: so the orbit is bounded; stated on the lowest
  base-6 digit's parity. `no_periodic_divergent_frozen`: same for `Collatz.iter`.
- `periodic_parity_density_bound`: for `n > 0`, a periodic signal has `3^K < 2^P`.

All of this is proved for every odd `p` and every `c`, so it applies to `5n+1` too: a
divergent `5n+1` orbit, if one exists, also has an aperiodic signal. The result is classical
(Lagarias 1985; Bernstein–Lagarias 1996); the contribution here is the formalisation.

**Necessary flux.** `wavefront_flux_bound`: if the orbit of `n > 0` stays `≥ m` for `t` steps
and ends `≥ n`, then `m^K·2^t ≤ (3m+1)^K`, i.e. `K/t ≥ log 2 / log(3 + 1/m)`. This is the
exact form of the brief's "odd flux above 63.09%".

**Finite-lifetime wavefronts.** The only self-sustaining periodic structures are cycles of
the map on ℤ, and a positive integer can shadow one only while its supply of factors of two
lasts:
- `allFives_run`: `T^j(q·6^j − 1) = q·9^j − 1` (shadow of the fixed point −1; ×3/2 per step).
- `negFive_wavefront`: `T^(3k)(q·8^k − 5) = q·9^k − 5` (×9/8 per 3 steps).
- `negSeventeen_wavefront`: `T^(11k)(q·2048^k − 17) = q·2187^k − 17` (×2187/2048 per 11).
- `allFives_no_descent`: with `j` trailing fives the orbit stays above its start for `j`
  steps whatever lies to the left, so no guard reading fewer than `j+1` low base-6 digits can
  certify descent. Same failure as the binary guards of Waves 6–9, same family
  (`mersenne_hits_allFives`).

## 4. Pillar 3 — the locality barrier (Lean)

`locality_barrier`: for every `p` and `c < p` the map `Tg p c` satisfies the exact light cone
in base `2p`; this family contains
- `3n−1` in base 6, with the cycle `5 → 7 → 10 → 5` that never reaches 1
  (`threeNminusOne_cycle`), and
- `5n+1` in base 10, with the cycle through 13 that never reaches 1 (`fiveNplusOne_cycle`).

So any argument that uses only "carry-free radius-1 rule + exact light cone + digit-length
bound" proves nothing about `3n+1` specifically. A base-6 proof would have to use the value
of the injected digit (`2`/`5` versus `1`/`4`), and that information enters only through the
parity broadcast. This is the base-6 counterpart of the sign-invariance barrier from Wave 5.

`3n+5` is the opposite case: `c = 4 ≥ p` and the carry is unbounded
(`threeNplusFive_carry_ripple`, witness `n = 2·6^j − 1`). Since `3n+5` on multiples of 5 is
`3n+1` in disguise, carry-freeness is a property of the representation, not of the dynamics.

## 5. Computations (`scripts/wave10_10c.py`, exact integers throughout)

`python3 scripts/wave10_10c.py` runs sections A–F in about 72 s on 12 cores and ends with all
exact assertions passing; a second run reproduced the output line for line. Floats occur only
in printed decimals. The exhaustive scan uses the C helper `scripts/wave10_10c_scan.c`
(`unsigned __int128`, abort-on-overflow guards, none tripped); every record it reports is
re-verified in Python integers. Every reported start `≥ 2^71` is replayed to 1.

**A/B — automaton and light cone.** Digit automaton equals the integer map for all
`n < 6^7` (`3n+1`, `3n−1`) and `n < 10^5` (`5n+1`, base 10), plus 2000 random 200-digit
inputs each. Brute-force dependency sets: odd step `{j−1, j, j+1}`, even step `{j, j+1}`.
Light-cone identities: 0 failures in 45,000 `(n, t)` pairs per map; the `3n+5` control fails
164 times, as it should.

Carry census for the injected constant:

| map, base | max ripple found | worst input |
|---|---|---|
| `3n+1`, `3n−1` base 6; `5n+1` base 10 | 0 | — |
| `3n+5` base 6 | 7 for `m < 6^7`, unbounded | `m = 6^j − 1` |
| `5n+1` base 6 | 7 for `m < 6^7`, unbounded | `m = 11…1₆` |
| `3n+1` base 2 | 17 for `m < 2^16`, unbounded | `m = (4^j − 1)/3` |

**C — Mersenne versus all-fives at equal size** (σ = first step below start, ΔL = peak
base-6 digit gain):

| digits | start | σ | ΔL | first below 2^71 | steps to 1 |
|---|---|---|---|---|---|
| 60 | `2^155 − 1` | 660 | 36 | 1029 | 1298 |
| 60 | `6^60 − 1` | 203 | 14 | 565 | 897 |
| 200 | `2^516 − 1` | 1982 | 117 | 4118 | 4458 |
| 200 | `6^200 − 1` | 688 | 46 | 2696 | 2977 |

The base-6-native core is strictly weaker than the binary one: `6^j − 1` has only `j`
trailing binary ones in `2.585·j` bits.

**D — periodic backgrounds.** A bulk pattern `W` of period `p` is the 2-adic rational
`−W/(6^p − 1)`. For `p ≤ 7` and all `6^p` words every orbit resolves into a cycle, and exactly
one word per `p` reaches a growing cycle: `W = 5…5` (the fixed point −1). This is forced:
every point of a growing rational cycle is `≤ −1`, while `(−1, ∞)` is forward-invariant
(pen-and-paper argument, not in the Lean file). The truncation `W^j` follows its rational for
exactly `p·j + v₂(W)` steps (1125 checks). Best non-fives truncation above `2^71`:
`(053251)^6`, σ = 53, ΔL = 3.

Allowing a finite defect at the right edge (negative rationals of any size) gives the integer
cycles −1, −5, −17, and for denominator `6^4 − 1 = 1295` three further primitive growing
cycles, all with `(P, K) = (44, 28)` and the same 1.006/step rate as −17. Their 32- and
60-digit shadows have σ ≤ 105, ΔL ≤ 3.

**E — adversarial search.**
- *Exhaustive, `2 ≤ n < 6^13 ≈ 1.3·10^10`.* 24 stopping-time records, ending at
  `12235060455 = 5342023450223₆` with σ = 547 (16.1 steps per bit). Largest digit gain:
  `319804831 = 51422305531₆`, ΔL = 12. All-fives strings are nowhere near extremal:
  σ(`6^13 − 1`) = 92 against 547. Record holders show no visible base-6 pattern.
- *Evolutionary search above `2^71`* (heuristic; ~43k evaluations per objective and length).
  Best stopping times: 30 digits σ = 349, 40 digits σ = 474, 60 digits σ = 722 (4.7 steps per
  bit; the 60-digit champion is `2140001504…0351503₆`, below `2^71` at step 1104, reaches 1
  after 1357). Longest time above `2^71`: 1218 steps (60 digits). For peak digit gain the
  search never beat the binary Mersenne seed at any length.
- *Fate of 200 random 30-digit starts.* `3n+1`: 200 reach `{1, 2}`. `3n−1`: cycles 17 / 1 / 5
  with 74 / 67 / 59. `3n+5`: six cycles. `5n+1`: 200 of 200 exceed `start·10^300` (median at
  step 6092) — numerical growth, not a proof of divergence.
- *Prescribed quasi-periodic signals* (Sturmian slopes above and at `log₃2`, 3000 bits). The
  unique residue realising each signal never stabilises: bit density ≈ 1/2, longest zero run
  10–15, a forced 1-bit within the last three positions. None is the signal of a natural
  number below `2^3000`. Control: the signal of 27 stabilises at 27.

**F — drift and entropy.** Measured drift, digits per step: `3n+1` −0.0790, `3n−1` −0.0829,
`3n+5` −0.0763 (theory −0.0803); `5n+1` in base 6 +0.0611 (theory +0.0623). Bulk digit
statistics are indistinguishable across all four maps: `H₁ = 2.585` bits, `H₂ = 5.170`, both
maximal. There is no entropy decay to exploit, and bulk statistics do not separate the map
that is conjectured to converge from the one that visibly grows. The only map-specific
signature is at the boundary: an odd `3n+1` step lands on `d₀ ∈ {2, 5}`, an odd `3n−1` step
on `{1, 4}`.

Digit-weight potentials: a weight with `w(5)` above about 1.3× the mean of the others does
decrease along the whole all-fives run, so that family is *not* an obstruction (the brief
suggested it would be). Nonnegative single-digit weights are instead killed by explicit
witnesses for every `k = 1..12` (e.g. `51₆ → 115₆`, `21₆ → 12₆`).

**Not done.** The pair-weight LP feasibility test; a Lean proof of the "only all-fives is
growing" statement in D; periods `p ≥ 8`; defect scans beyond denominator 1295.

## 6. What base 6 does and does not unlock

For a proof:
- It gives a clean, executable, verified model with a two-line light-cone identity. Useful as
  infrastructure and for stating things; `lightcone_decomposition` is the sharpest form of
  "the top of the number is irrelevant".
- It gives no new invariant. Bulk entropy is maximal and invariant; every local fact is
  shared with `3n−1` and `5n+1`. The hard core (all-fives) is the Mersenne core.

For divergence:
- Periodic and eventually periodic boundary signals are excluded outright (Lean).
- Every periodic bulk is a shadow of a rational cycle and lives exactly `p·j + v₂(W)` steps.
- Searches to `6^13` exhaustively and heuristically to 60 digits found nothing beyond the
  known record statistics. This is evidence about the search, not about the conjecture.

## 7. Wave 11 priorities

1. **Stop looking for bulk invariants in base 6.** §4 and section F say they cannot exist in
   a form that distinguishes `3n+1`. Anything further must be a statement about the injected
   block `T^t(n mod 2^(t+K))`, i.e. about the map from `t+K` bits to `K` base-6 digits.
2. **Aperiodic signals of low complexity.** The periodic case is closed. The next rung is
   Sturmian or automatic parity signals: prove that no natural number has one. This is a
   2-adic transcendence-type question (the residue for a Sturmian signal is a specific 2-adic
   number) and is where the periodic argument visibly stops working.
3. **Injected-digit asymmetry `{2,5}` versus `{1,4}`.** It is the only local difference
   between `3n+1` and `3n−1`. A concrete test: enumerate the cycles of the finite transducer
   on low-`k`-digit windows for both maps and check whether the `3n−1` cycles `5`, `17` are
   visible at some finite `k` where `3n+1` shows only `{1, 2}`.
4. **Prove the D statement in Lean** (growing rational cycles lie in `(−∞, −1]`), which turns
   "pure periodic bulk never grows except all-fives" into a theorem for all periods.
