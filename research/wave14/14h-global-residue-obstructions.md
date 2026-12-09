# Wave 14H — Global Three-Ingredient Obstructions on `F(w) mod (2^S - 3^K)` Across All `m ≥ 3` Circuits

## Status & Verification

- **Collatz Conjecture status:** Remains **OPEN**. Nothing here proves or refutes `Collatz.Conjecture`.
- **Lean module:** [`Collatz/Wave14/GlobalResidueObstructions.lean`](../../Collatz/Wave14/GlobalResidueObstructions.lean) — **55 public theorems** (2,075 lines, SHA-256 `b63281a23b48ba3d478f333655fe77e82381a1852ce7e15ae09ed8fe5c2d8ff9`).
- **Verification command:** `systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v lake env lean Collatz/Wave14/GlobalResidueObstructions.lean`
  - **Exit code:** `0` — **0 errors, 0 warnings**
  - **Wall time:** **32.06 s** (`29.41 s` user + `2.75 s` sys)
  - **Peak RSS:** **6.84 GiB** (`7,169,920 KiB`, well under the 8 GiB target; single import `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry`, zero `import Mathlib`)
  - **Proof-audit hygiene:** ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`; all **55** public theorems verified by EOF `#print axioms` as subsets of `[propext, Classical.choice, Quot.sound]` (6 use `[propext]`, 18 use `[propext, Quot.sound]`, 31 use `[propext, Classical.choice, Quot.sound]`).
- **Exact integer script:** [`scripts/wave14_14h.py`](../../scripts/wave14_14h.py) (SHA-256 `9e0e466ff476dfb8742b809ad1de412ccf87419039a252b9789f53a1718acaef`) — `ALL EXACT CHECKS PASSED (2,647,224 checks) in 12.12s, peak RSS (VmHWM) 13.6 MiB`.
- **Frozen target & isolation:** `Collatz/Statement.lean` unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`); only the three owned Wave 14H files were created.

---

## Pillar 1 — All-`m` Archimedean Quotient-Gap & CRT Lattice Engine (`d = 1`)

### Exact `2`-adic, `3`-adic, and CRT Lattice Locking

For every valid nonempty `m`-circuit word `w = c₀ :: rest = p ++ [c_last]` with `K = circuitOdds w`, `S = circuitSteps w`, `D = cutDen w = 2^S - 3^K > 0`, and `F(w) = circuitFallSum w`:

- **`cutDen_coprime_six`** (`cutDen_not_dvd_three`, `cutDen_odd`): `gcd(D, 6) = 1` ALWAYS (`D % 2 = 1`, `D % 3 = 2^S % 3 ≠ 0`).
- **`fallSum_two_adic_exact`**: `v_2(F(w)) = c₀.rise` ALWAYS, independent of `m` and all other circuits.
- **`fallSum_append_singleton_mod_three_pow`**, **`fallSum_three_adic_parity`**, **`fallSum_three_adic_exact_one`**: `F(p ++ [c]) ≡ 2^{S_p + k}(2^l - 1) (mod 3^k)`, hence `v_3(F(w)) = 0` iff `c_last.fall` is odd, `v_3(F(w)) ≥ 1` iff `c_last.fall` is even, and `v_3(F(w)) = 1` when `2 ≤ k_last`, `2 ∣ l_last`, `3 ∤ l_last`.
- **`circuit_valley_crt` & `circuit_quotient_on_crt_lattice`**: In ANY positive `d = 1` cycle `CircuitPath x w x`, `2`-adic rise locking at `c₀` and `3`-adic fall locking at `c_last` (`circuit_valley_mod_three`) force `q = x + 1` onto a **single residue class modulo `6 · 2^{k₀}`**:
  $$q = x + 1 = \mathrm{crtMinQ}(k_0, l_{\text{last}}) + t \cdot (6 \cdot 2^{k_0}), \qquad \mathrm{crtMinQ}(k_0, l_{\text{last}}) = \begin{cases} 3 \cdot 2^{k_0} & l_{\text{last}} \text{ even}, \\ 2^{k_0} & l_{\text{last}} \text{ odd},\ k_0 \text{ odd}, \\ 5 \cdot 2^{k_0} & l_{\text{last}} \text{ odd},\ k_0 \text{ even}, \end{cases}$$
  with nontrivial floor `q ≥ 14` when `k_0 = 1, l_last` odd (`circuit_nontrivial_quotient_lower`, `circuitPath_one_eq_trivial`).
- **Key structural clarification (`cut_dvd_implies_quotient_crt`):** Algebraically, once `D ∣ F(w)` holds for a valid positive-sign word, `q = F(w)/D` **automatically** satisfies `v_2(q) = k₀` and `q % 3 ≠ 1`. Thus the modular constraints add **zero** new divisibility conditions on top of `D ∣ F(w)`, **precisely why** they amplify Archimedean quotient-gap exclusions by a factor `≥ 3 · 2^{k₀ - 1}` (and up to `7 · 2^{k₀ - 1}` for nontrivial cycles) without needing to factor `D`.
- **All-`m` exclusion engine:** `no_cycle_of_quotient_gap`, `no_cycle_of_valley_mod_gap`, `no_cycle_of_nontrivial_crt_gap`, and `no_cycle_of_rotated` exclude `w` unconditionally for all `m ≥ 1` whenever ANY cyclic rotation `σw` satisfies `F(σw) < crtMinQ · D` or falls strictly inside an open CRT interval `((crtMinQ + t·crtStep)·D, (crtMinQ + (t+1)·crtStep)·D)`.

### Exact Infinite All-`m` Non-Cycle Families (`m ≥ 3` Arbitrary, Zero Baker Bounds)

| Family / Theorem | Scope (`m`) | Key Mechanism | `3n + d` (`d > 1`) cycles? |
|---|---|---|---|
| `circuitOffset_le_two_pow_falls` + `fall_surplus_all_m_exclusion` | **All `m ≥ 1`** | Any single circuit `c` with `2^(S - K - c.fall) (3^K - 2^K) < D` kills all rotations | Yes (`3n + D` for every valid word with `3^K < 2^S`) |
| `fall_surplus_two_pow_exclusion` | **All `m ≥ 1`** | Sharp closed criterion: ANY single circuit with `2 * 3^K ≤ 2^(K + c.fall)` kills `w` regardless of the other `m - 1` circuits | Yes (`3n + D`) |
| `fallSum_contraction_le/lt` + `no_cycle_of_all_fall_ge_rise` | **All `m ≥ 1`** | Every circuit `l_i ≥ k_i` with any `c ≠ (1, 1)` forces `F(w) < 2 D` | Yes (`3n + 5` on `[(1,2)]^3`, `[(1,2)]^5`, etc.) |
| `single_spike_all_m_exclusion`, `single_spike_k2_all_m` | **All `m ≥ 2`**, arbitrary expansive `k ≥ 2` | `spikeWord k m = (k,1) :: [(1,1)]^(m-1)`: exact `F = 2^k(4^m - 3^m) < 2^k D` whenever `(3^(k-1)-1) 3^m < (2^(k-1)-1) 4^m` | **Yes** (`3n + D` proved in theorem; `m = 2, k = 2` is `3n + 5`'s `23`-cycle!) |
| `rotated_spike_open_gap_all_m` | **All `m ≥ 2`** | `rotSpikeWord m = [(1,1)]^(m-1) ++ [(2,1)]`: strictly trapped inside the **open** CRT gap `2 D < F < 14 D` | **Yes** (rotation of `spikeWord 2 m`) |

---

## Pillar 2 — Transposition Formula, Quadratic Reciprocity & Permutation-Invariant `F(w) mod M`

### Exact Adjacent-Circuit Transposition Formula (`fallSum_swap_circuits`)

Define `circuitDetZ c = 2^(k+l) - 3^k` and the `2×2` determinant `swapCommutator a b = F([a])·D_ℤ(b) - F([b])·D_ℤ(a)`. For ALL `p, q : List Circuit` and `a, b : Circuit`:
$$F(p \mathbin{+\!\!+} [b, a] \mathbin{+\!\!+} q) - F(p \mathbin{+\!\!+} [a, b] \mathbin{+\!\!+} q) = 2^{S_p} \cdot 3^{K_q} \cdot \big( F([a]) D_{\mathbb{Z}}(b) - F([b]) D_{\mathbb{Z}}(a) \big).$$

- **`swapCommutator_eq_zero_iff` & `fallSum_swap_eq_iff`:** Distinct valid adjacent circuits **never** commute (`Δ(a, b) = 0 ↔ a = b`, proved via `2`-adic matching `k_a = k_b` then `(3^k - 2^k)(2^{l_a} - 2^{l_b}) = 0`).
- **`cut_dvd_swap_iff`:** Because `gcd(2^{S_p} 3^{K_q}, D) = 1`, divisibility `D ∣ (F(w') - F(w))` is **completely independent of `p` and `q`** — equivalent to `D ∣ swapCommutator a b`.
- **`at_most_one_swap_cycle`:** Whenever `a ≠ b` and `|swapCommutator a b| < D`, at most one of `p ++ [a, b] ++ q` and `p ++ [b, a] ++ q` can carry a `d = 1` cycle.

### Quadratic Reciprocity & Permutation-Invariant Prime Obstructions

- **Subgroup / QR constraints on `p ∣ (2^S - 3^K)`:**
  - `dvd_cutDen_five_iff`: `5 ∣ D ↔ 4 ∣ (S + K)`.
  - `dvd_cutDen_seven_iff`: `7 ∣ D ↔ 2 ∣ K ∧ 3 ∣ (S + K)` (`(2/7) = +1, (3/7) = -1`).
  - `dvd_cutDen_thirteen_iff`: `13 ∣ D ↔ 12 ∣ (S + 8K)`.
  - `dvd_cutDen_eleven_even_steps` (`11 ∣ D → 2 ∣ S`), `dvd_cutDen_seventeen_even_odds` (`17 ∣ D → 2 ∣ K`), `dvd_cutDen_nineteen_parity` (`19 ∣ D → 2 ∣ (S + K)`). *(Audit note: Lean's kernel caught that `3` is a quadratic residue mod `23` since `23 ≡ -1 (mod 12)`, so `23` imposes no parity constraint on `K`; `p = 17` is the true `(2/p)=+1, (3/p)=-1` prime.)*
- **`single_nondiv_fall_mod_p_obstruction`:** For ANY prime `p ≥ 5` with `p ∣ D`, if every circuit except one has `p ∣ (2^{l_i} - 1)` while `p ∤ (2^{l_j} - 1)`, then `p ∤ F(w)` across ALL `m` and ALL circuit orders.
- **Master Local-Determinant Homomorphism (`fallSum_mod_of_local_det_dvd`, `fallSum_mod_perm_invariant`):** For ANY modulus `M` with `M ∣ circuitDetZ c` for every `c ∈ w`, `M ∣ D` and `F(w) ≡ linFallSum K w = ∑ 3^{K - k_i} F([c_i]) (mod M)`, which is **completely permutation-invariant**.
- **All-`m` convergent-immune prime families (`mod_five_all_m_obstruction`, `mod_seven_all_m_obstruction`):**
  - If `4 ∣ (2 k_i + l_i)` for all `i` and `5 ∤ #{i : k_i odd}`, then `5 ∣ D` and `5 ∤ F(w)` in ANY order — works even when `3^K` is arbitrarily close to `2^S` (where Archimedean below-`crtMinQ` bounds fail!).
  - If `2 ∣ k_i`, `3 ∣ (k_i/2 + l_i)` for all `i`, and `7 ∤ ∑ mod7Weight c_i`, then `7 ∣ D` and `7 ∤ F(w)` in ANY order — blocking `d = 1`, `3n + 5`, `3n + 13`, and `3n + 439` simultaneously!

### Exact All-Word Census (`scripts/wave14_14h.py`: 881,266 valid words, 710,607 positive nontrivial)

| Metric | `m = 3, S ≤ 28` | `m = 4, S ≤ 22` | `m = 5, S ≤ 20` |
|---|---:|---:|---:|
| Total valid words (`pos_sign` / `neg_sign`) | 376,740 (289,251 / 87,489) | 319,770 (260,675 / 59,095) | 184,756 (160,684 / 24,072) |
| Positive nontrivial words | 289,250 | 260,674 | 160,683 |
| **`d = 1` cycles** (`D ∣ F`) | **0** | **0** | **0** |
| `3n - 1` / `3n + 5` / `3n + 13` / `3n + 439` cycles | 1 / 2 / 8 / 0 | 3 / 4 / 9 / 16 | 1 / 1 / 1 / 0 |
| Cut-0 `F < crtMinQ · D` | 273,725 (94.63%) | 251,110 (96.33%) | 157,006 (97.71%) |
| **Any-rotation `F(σw) < crtMinQ · D`** | **289,241 (99.997%)** | **260,628 (99.982%)** | **160,523 (99.900%)** |
| Remaining in open CRT gaps `(q_n D, q_{n+1} D)` | **9** (0.003%) | **46** (0.018%) | **160** (0.100%) |
| Any-rotation `F(σw) < 2^{k₀} · D` | 289,145 (99.96%) | 260,280 (99.85%) | 160,108 (99.64%) |
| Global `l_max` ceiling (`fall_surplus_all_m_exclusion`) | 177,348 (61.31%) | 108,180 (41.50%) | 33,601 (20.91%) |
| `l_i ≥ k_i` everywhere (`no_cycle_of_all_fall_ge_rise`) | 65,428 (22.62%) | 42,899 (16.46%) | 22,373 (13.92%) |
| Small-prime fail (`p ∈ {5,7,11,13,17,19,23}`) | 161,356 (55.78%) | 135,661 (52.04%) | 95,982 (59.73%) |
| `gcd(F, D) > 1` | 31,148 (10.77%) | 26,422 (10.14%) | 19,603 (12.20%) |
| Nearest-int CRT pass (`v_2` / `mod 3 ≠ 1` / both) | 6.27% / 35.80% / **5.10%** | 12.70% / 45.76% / **11.00%** | 20.04% / 54.03% / **18.01%** |
| Fractional near-misses `< 1%` / `< 0.1%` | 13.44% / 4.15% | 3.26% / 0.27% | 1.44% / 0.11% |
| Closest `F/D` miss (`dist / D`) | `37 / 268,435,429` (`1.38e-7`) | `6 / 1,920,005` (`3.13e-6`) | `1 / 517,135` (`1.93e-6`) |
| `(K, S, D)` classes of ALL `below_qmin` survivors | `(5,8,13)`: 6; `(17,27,5077565)`: 3 | `(8,13,1631)`: 4; `(10,16,6487)`: 42 | `(10,16,6487)`: 160 |

**Headline empirical discovery:** Across all **710,607** nontrivial positive-sign `m = 3, 4, 5` words, the single inequality `F(σw) < crtMinQ · D` at the best rotation eliminates **710,392 words (99.970%)**. Every single one of the **215 survivors** sits at just **four** `(K, S)` classes — `(5, 8)`, `(8, 13)`, `(10, 16)`, and `(17, 27)` — all exact continued-fraction convergents (or doubles of convergents) of `log_2 3`!

---

## Pillar 3 — Honest Boundary Audit Against Wave 13D's 5 Countermodels

| Wave 13D Countermodel | Lean Theorem | How Wave 14H Separates `d = 1` | Honest Boundary / What Reopens |
|---|---|---|---|
| **CM1:** `3n - 1` (`5`, `17`) | `countermodel_1_minus_sign_flip` | Opposite sign `2^S < 3^K` while `|D| ∣ F(w)` | Sign condition `3^K < 2^S` is essential |
| **CM2:** `3n + 5` (`23`, `187`, `347`) | `countermodel_2_plus5_crt_exclusions` | `23` (`5.6 < 20`) & `187` (`38.4 < 192`) killed by `F < crtMinQ · D`; `347` (`70.4 ∈ (32, 224)`) killed by open CRT gap + `5 ∤ F` | **`347` (`K=17, S=27`) has `F ≥ crtMinQ · D` at all 7 cuts!** Below-`crtMinQ` alone fails at convergents |
| **CM2b:** `3n + 13` (`251`, `283`) | `countermodel_plus13_crt_exclusions` | `251` (`20.3 < 24`) killed by `F < crtMinQ · D`; `283` (`22.8 ∈ (8, 56)`) killed by open CRT gap | **`283` (`K=5, S=8`) has `F ≥ crtMinQ · D` at all 3 cuts** |
| **CM3:** `3n + 439` (`4513`, `m=48`) | `countermodel_3_plus439_crt_exclusion` | At `rot = 1` (`k₀ = 7`), `F/D = 19.535 < crtMinQ = 128` (4 of 48 cuts sit below `crtMinQ`) | Succeeds because `d = 439` scales `F/D = (x+d)/d` down by `439×` relative to `d = 1` |
| **CM4:** Rational `[(40,1),(1,23)]` | `countermodel_4_rational_family_crt_separation` | `F/D = 87.74` sits `6 × 10^10` below `crtMinQ = 5 · 2^40` | Succeeds because `d = D` removes `2^{k₀}` divisibility of `F/D` |
| **CM5:** Switch collisions `(10·mid)²`, `(01·mid)²` | `fallSum_swap_circuits`, `at_most_one_swap_cycle` | Single adjacent circuit swaps have nonzero commutator `Δ(a,b) ≠ 0`, and `|Δ| < D` forces at most one cycle | Non-primitive / multi-site symmetric switches (`Wave 14E` cyclotomic descent) still cancel `2^s + 3^k` |

**Explicit Lean Boundary Theorems:**
1. **`boundary_reopening_convergent_close`:** On `w₀ = [(5, 1), (7, 4), (5, 5)]` (`K = 17, S = 27, D = 5,077,565`), `crtMinQ · D ≤ F(σw)` holds at **all three cuts** (`34.84 ≥ 32`, `142.72 ≥ 128`, `132.77 ≥ 96`). Thus Archimedean below-`crtMinQ` bounds **cannot** close convergent-close words with bounded `k_i` (`2^S - 3^K ≪ 2^S / 2^{k_max}`); closing them requires genuine modulo-`D` cancellation bounds (here `5 ∣ D, 5 ∤ F` and open CRT gap `(32D, 224D)`).
2. **`boundary_mod_p_blindness`:** For every `t ≥ 1`, `[(1, 2)]^(5t)` has `5 ∣ D` AND `5 ∣ F(w)`, and `[(2, 2)]^(7t)` has `7 ∣ D` AND `7 ∣ F(w)`. No fixed prime `p` (nor finite set of primes) closes all words alone without coupling across the full composite modulus `D = 2^S - 3^K`.

---

## Wave 15 Priorities

1. **Attack the convergent-close narrow band `(2^S - 3^K) / 2^S < 2^{-k_max}`:** Our census proves 99.97% of `m = 3, 4, 5` words are already dead via `F(σw) < crtMinQ · D`; the **only** surviving regime is convergent-close `(K, S)` with small `k_max` (e.g., `(5, 8)`, `(17, 27)`, `(41, 65)`, ...).
2. **Combine `fallSum_swap_circuits` with `F(w) mod D` orbit bounds:** Since swapping adjacent circuits shifts `F(w) mod D` by `2^{S_p} 3^{K_q} Δ(a, b)`, and `2^S ≡ 3^K (mod D)`, study how the subgroup generated by `{2, 3}` in `(ℤ/Dℤ)^×` constrains the reachable set of `F(π(w)) mod D` across permutations `π` at convergent denominators `D = 2^{q_n} - 3^{p_n}`.
3. **Couple CRT valley floors with Wave 14A's pair-ceiling / 3-log bounds:** At convergent denominators where `F(σw) ≥ crtMinQ · D`, `crtMinQ` still forces `x + 1 ≥ 3 · 2^{k_max}` (for even `l_prev`) or `5 · 2^{k_max}` (for even `k_max`, odd `l_prev`), tightening the valley-to-rise ratio by `3×–5×` at every circuit cut.
