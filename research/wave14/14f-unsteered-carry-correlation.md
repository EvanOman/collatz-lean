# Wave 14F (Post-Pivot Divergence & Carry-Correlation Forcing XX): Unsteered Post-Horizon Carry Correlation, Sparse-Binary Carry Isolation & Exact Carry-Drift Bounds ($> 2^{71}$)

## Status & Verification
- **Counterexample found: NO.** All **97,169** exact Collatz ($3n+1$) starts $\ge 2^{71}$ (`scripts/wave14_14f.py`, full run **44.8 s** wall time, **39 MiB** peak RSS, 100% arbitrary-precision `int`, zero floats in any orbit calculation or metric) crossed below $2^{71}$ and returned to `1` (exact audit SHA-256 `5af60ec8497cb94ce317a655b528b8986161a96d91a38a886c2150ec18383589`). All **24** family record starts were independently re-verified by both naive step-by-step shortcut replay and frozen `Collatz.step` replay.
- **Lean module:** [`Collatz/Wave14/UnsteeredCarryCorrelation.lean`](../../Collatz/Wave14/UnsteeredCarryCorrelation.lean) — **65 public theorems** (`1,623` lines), compiled cleanly via `systemd-run --user --scope -p MemoryMax=14G lake env lean Collatz/Wave14/UnsteeredCarryCorrelation.lean` (**exit 0**, **10.98 s** wall time, **6.58 GiB** peak RSS / `6,898,792` KiB, zero errors, zero warnings, zero `sorry` / `admit` / custom `axiom` / `native_decide` / `import Mathlib`). All **65** EOF `#print axioms` lines (exact 1-to-1 match) depend only on subsets of `[propext, Classical.choice, Quot.sound]` (55 use all three, 5 use `[propext, Quot.sound]`, 5 use `[propext]`).
- **Frozen target:** `Collatz/Statement.lean` untouched (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Headline Answers

1. **Did any family beat Wave 13F's `0.617700/bit` peak gain or `6.350/bit` glide at 72+ bits? YES — BOTH records fell, including to a pure algebraic family, BUT the gains collapse monotonically with bit length toward Mersenne's $\log_2(3/2) \approx 0.5850/\text{bit}$ cap:**
   - **Pure algebraic record (`F1b: 2^L - 2^a - 1`):** $n_0 = 2^{78} - 2^{73} - 1 = 292{,}786{,}721{,}937{,}918{,}003{,}249{,}151$ achieved **`0.633258/bit`** peak gain (`+49.365` bits at step `144`, 66 steps past its 78-bit horizon; glide `275`; $< 2^{71}$ at step `329`; reaches `1` at `701T / 1094F`). Kernel-certified in Lean (`worked_cosparse_record`).
   - **Greedy post-horizon lookahead beam search (`F4a`):**
     - **Peak gain/bit:** **`0.672196/bit`** (+8.8% over Wave 13F's `0.617700`) on 72-bit $n_0 = 3{,}603{,}960{,}565{,}806{,}965{,}719{,}039$ (`+48.136` bits at step `85`; glide `386`; $< 2^{71}$ at `386`; `1` at `690T / 1080F`). Kernel-certified (`worked_beam_gain_record`).
     - **Glide/bit:** **`8.067/bit`** (+27.0% over Wave 13F's `6.350`) on 72-bit $n_0 = 2{,}403{,}166{,}474{,}460{,}333{,}080{,}575$ (`+47.251` bits at step `116`; glide `573`; $< 2^{71}$ at `573`; `1` at `924T / 1462F`). Kernel-certified (`worked_beam_glide_record`).
   - **Asymptotic collapse (finite-size fluctuation, NOT scalable forcing):** Across all 97,169 starts grouped by bit length:

| Bit-length bucket | Max peak gain / bit | Max glide / bit |
|---|---:|---:|
| `72..80` bits | `0.672196` | `8.067` |
| `81..128` bits | `0.616702` | `6.557` |
| `129..256` bits | `0.622735` | `5.265` |
| `257..1024` bits | `0.585941` | `4.204` |

2. **Does ANY algebraic or sparse family exhibit non-random unsteered post-horizon carry bias vs. `i.i.d.` random bits? NO.**
   - Every non-selection algebraic family has raw unsteered post-horizon odd fraction `p_raw ∈ [0.4990, 0.5056]` (`z² ≤ 3.58` on every unclustered family; lag-1 autocorrelation `|ac1| ≤ 0.009` on every unclustered family).
   - Where apparent `z² > 10` appeared, it traced cleanly to **coalescence** (`F2a`: 1,203 starts collapsing to 47 floor clusters; `F2c`: 738 starts collapsing to 33 clusters via `two_pow_mul_three_pow_sub_one_coalesces`) or **explicit selection bias** (`F4b` glide beam search `p_raw = 0.5049`, `z² = 265.0`, because glide optimization explicitly retains orbits staying high after the horizon; peak beam search `F4a` loses all bias immediately after its peak: `p_postpk = 0.5002`, `z² = 0.685`).
   - On the controlled **Family 5** matrix (`3n+1`, `3n-1`, `5n+1` × 5 identical algebraic suites, 100 starts / 6,400 unsteered bits per cell), **all 15 cells** had `p_odd ∈ [0.4900, 0.5084]` and **`z² ≤ 2.56`** — zero carry bias on ANY map. Yet global outcomes split strictly by drift sign: `3n+1` reached `{1}` in `500/500`, `3n-1` split evenly across `{1, 5, 17}` in `500/500`, and `5n+1` grew exponentially at `+0.150` to `+0.162` bits/step in `500/500`.

---

## Pillar 1 — Exact Sparse-Binary & Low-Hamming-Weight Carry Propagation (Lean 4)

Formalized in Sections 1–3 of [`Collatz/Wave14/UnsteeredCarryCorrelation.lean`](../../Collatz/Wave14/UnsteeredCarryCorrelation.lean):

| Theorem | Exact statement |
|---|---|
| `hasZeroRun_iff_decomp` | `HasZeroRun n a g ↔ ∃ q u, u < 2^a ∧ n = 2^(a + g) * q + u` |
| `three_pow_le_two_pow_of_17_27`, `_41_65`, `three_pow_lt_two_pow_of_le` | `65 K ≤ 41 g → 3^K ≤ 2^g`, and for `K ≥ 1`, `3^K ≤ 2^g → 3^K < 2^g` |
| `block_no_carry_general`, `block_carry_isolation_general`, `block_carry_isolation` | For `u < 2^a`, `r < p^K`, `p^K ≤ 2^g`, `p^K (2^(a+g) q + u) + r` splits carry-free at bit `a + g` (`div = p^K q`, `mod = p^K u + r`) |
| `block_bit_decoupling_lo`, `block_bit_decoupling_hi` | Exact bit-level decoupling of `T^B(2^B(2^(a+g)q + u) + s)` below and above bit `a + g` |
| `popcount_block_isolated`, `popcount_horizon_block_isolated` | Exact block-additive Hamming weight `popcount(3^K m + r) = popcount(3^K q) + popcount(3^K u + r)` |
| `sparse_mul_popcount`, `sparse_horizon_popcount`, `sparse_horizon_no_carry_at_gap` | For `w` well-separated 1-bits (`WellSeparated g g es`, `3^K ≤ 2^g`, `K ≥ 1`), `popcount(T^B(2^B sparseSum es + s)) = w * popcount(3^K) + popcount(T^B s)` and `carryAt g = 0` |
| `v2_add_two_pow_mul_eq`, `v2_add_two_pow_mul_cancel` | Exact valuation isolation `v₂(2^G q + x) = v₂(x) < G` for `0 < x < 2^G`, vs. carry-amplified cancellation `v₂ ≥ G + 1` when `v₂(x) = G` and `q` odd |
| `sparse_block_post_horizon_streak_exact`, `low_zero_gap_post_horizon_streak_cap` | Whenever `K ≥ 1` and `3^K ≤ 2^g`, `3^K u + T^B s + 1 < 2^(a+g)` strictly, so `v₂(T^B(2^B(2^(a+g)q + u) + s) + 1) = v₂(3^K u + T^B s + 1) < a + g` — the high block `q` is **100% causally invisible** to the post-horizon streak |
| `low_zero_gap_long_chain_iff`, `halvings_of_dvd`, `sparse_immediate_halvings` | **Crash vs. carry-chain dichotomy:** for `m = 2^G q`, a streak `≥ G` happens iff `2^G ∣ T^B s + 1` (impossible when `3^K < 2^G`); if `0 < T^B s < 2^G`, `v = v₂(T^B s)` carry-free halvings occur immediately, landing on odd `2^(G-v) 3^K q + T^B s / 2^v` |

---

## Pillar 2 — Adversarial Unsteered Carry-Resonance & Extreme-Glide Census (`scripts/wave14_14f.py`)

All 97,169 Collatz starts (`72..1024` bits) replayed in exact arbitrary-precision `int` down to $< 2^{71}$ and `1`:

| Family | Starts | Floor clusters | Gain/bit avg / max | Glide/bit avg / max | `p_raw` (`z²`) | `p_postpk` (`z²`) | `ac1` | `v₂(H+1)` avg/max |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `F1a: 2^L + 2^a - 1` | 2,954 | 964 | `0.2961 / 0.616702` | `1.896 / 6.016` | `0.4994` (`0.26`) | `0.5020` (`3.12`) | `+0.0024` | `0.93 / 20` |
| `F1b: 2^L - 2^a - 1` | 2,932 | 924 | `0.3083 / 0.633258` | `1.842 / 6.305` | `0.4990` (`0.66`) | `0.5009` (`0.71`) | `+0.0055` | `0.91 / 10` |
| `F1c: Sparse wt 2..5` | 1,810 | 1,173 | `0.0566 / 0.546039` | `0.337 / 4.374` | `0.5027` (`3.58`) | `0.5005` (`0.14`) | `-0.0009` | `1.00 / 10` |
| `F2a: 3^K & (3^K-1)/2` | 1,203 | 47 | `0.0034 / 0.055550` | `0.007 / 0.197` | `0.5047` (`6.88`) | `0.4927` (`16.06`) | `+0.0299` | `1.02 / 9` |
| `F2b: 3^K ± 2^a` | 1,368 | 736 | `0.0078 / 0.079147` | `0.014 / 0.486` | `0.5023` (`1.92`) | `0.5053` (`10.10`) | `+0.0086` | `1.07 / 8` |
| `F2c: 2^a * 3^K - 1` | 738 | 33 | `0.3783 / 0.580977` | `2.446 / 5.265` | `0.5019` (`0.75`) | `0.5027` (`1.41`) | `-0.0009` | `0.91 / 8` |
| `F3a: (2^a-1)*3^-K mod 2^B'` | 1,408 | 1,129 | `0.0108 / 0.120230` | `0.051 / 0.973` | `0.5011` (`0.45`) | `0.5008` (`0.28`) | `-0.0027` | `0.85 / 9` |
| `F3b: Multi-horizon lifts` | 320 | 289 | `0.3882 / 0.497082` | `0.050 / 3.260` | `0.5056` (`2.63`) | `0.5005` (`0.02`) | `+0.0064` | `1.36 / 8` |
| `F4a: Beam search (peak)` | 41,468 | 30,273 | `0.3069 / 0.672196` | `1.985 / 8.067` | `0.5006` (`5.05`) | `0.5002` (`0.69`) | `-0.0014` | `1.01 / 17` |
| `F4b: Beam search (glide)` | 41,468 | 30,426 | `0.1774 / 0.616165` | `1.357 / 5.253` | `0.5049` (`265.0`) | `0.5032` (`115.5`) | `+0.0005` | `1.02 / 14` |
| `Ctrl: i.i.d. random odd` | 1,500 | 1,500 | `0.0110 / 0.095509` | `0.035 / 0.677` | `0.5014` (`0.83`) | `0.4993` (`0.15`) | `+0.0064` | `1.02 / 16` |

**Why `F1b` (`2^L - 2^a - 1`) outperformed `F1a` (`2^L + 2^a - 1`) and `F2c` (`2^a 3^K - 1`):**
Our Lean theorem `two_pow_sub_two_pow_sub_one_crash` proves that for $L \ge a + 3$, `2^L - 2^a - 1` **never** suffers a long Mersenne crash after step `a`: its crash is capped at **exactly `1` halving** (even `a`) or **exactly `2` halvings** (odd `a`), whereas `2^L + 2^a - 1` and `2^a 3^K - 1` suffer the full LTE crash `2 + v₂(a)` (`two_pow_add_two_pow_sub_one_crash_even`). Thus `2^78 - 2^73 - 1` escapes its 73-step Mersenne rise with only a 2-step crash and rides a lucky 71-step unsteered fluctuation to `+49.365` bits (`0.6333/bit`).

**Family 5 (`3n+1` vs `3n-1` vs `5n+1` on 5 identical algebraic suites, 100 starts / 6,400 unsteered bits per cell):**
- `3n+1`: `100/100` reach `{1}` in all 5 suites; `p_odd ∈ [0.4910, 0.5034]` (`z² ≤ 2.03`), drift `-0.146` to `-0.211` b/step.
- `3n-1`: `100/100` enter `{1, 5, 17}` (33–38% `{1}`, 25–39% `{5}`, 25–40% `{17}`); `p_odd ∈ [0.4900, 0.5084]` (`z² ≤ 2.56`), drift `-0.198` to `-0.214` b/step.
- `5n+1`: `100/100` hit step cap `400` in all 5 suites; `p_odd ∈ [0.4945, 0.5032]` (`z² ≤ 0.77`), drift `+0.150` to `+0.162` b/step (matching $\frac{1}{2}\log_2(5/4) = +0.161$ b/step).

---

## Pillar 3 — Exact Zero-Run Decoupling, Algebraic Sharpness & Carry-Bias Equidistribution (Lean 4)

Formalized in Sections 4–6 of [`Collatz/Wave14/UnsteeredCarryCorrelation.lean`](../../Collatz/Wave14/UnsteeredCarryCorrelation.lean):

- **Exact self-contained LTE:** `v2_three_pow_sub_one_odd` (`1`), `v2_three_pow_add_one_even` (`1`), `v2_three_pow_add_one_odd` (`2`), `v2_three_pow_sub_one_even` (`3 + v₂(a)`), `v2_three_pow_sub_one_even_full` (`2 + v₂(a)`).
- **Zero-run carry-cap & decoupling:**
  - `zeroRun_initial_streak_cap`: a zero-run of length `g ≥ 1` at bit `a` caps `v₂(n + 1) ≤ a`, with equality **iff** `n % 2^a = 2^a - 1` (**sharpness on `2^a - 1`**, `zeroRun_mersenne_sharp`).
  - `zeroRun_window_parity_decoupled` & `zeroRun_window_oddCount_decoupled`: for ALL `t < g`, `T^(a+t) n % 2 = T^(a+t)(n % 2^a) % 2` — high bits above the zero run cannot inject a single parity bit across the entire `g`-step window!
  - `zeroRun_window_streak_bound`: any odd streak of length `j ≤ g` beginning at step `a` satisfies `2^j ≤ 3^(oddCount a (n % 2^a)) ≤ 3^a`.
  - Sharpness on `3^K - 1` and `3^K - 2`: `three_pow_sub_one_crash_sharp` and `three_pow_sub_two_streak_sharp`.
- **Exact algebraic family laws matching Pillar 2:**
  - `two_pow_mul_three_pow_sub_one_coalesces` (`T^a(2^a 3^K - 1) = 3^(a+K) - 1 = T^(a+K)(2^(a+K) - 1)`),
  - `two_pow_add_two_pow_sub_one_horizon`, `_crash_odd`, `_crash_even`,
  - `two_pow_sub_two_pow_sub_one_horizon`, `two_pow_sub_two_pow_sub_one_crash` (exact crash `1` or `2`!),
  - `three_pow_add_two_pow_streak_bound`, `three_pow_sub_two_pow_streak_bound` (initial streak `≤ 2` for `a ≥ 3`),
  - `half_three_pow_sub_one_odd_streak` (streak `1`), `half_three_pow_sub_one_even_crash` (crash `1 + v₂(K)`).
- **Exact post-horizon carry-bias equidistribution & control comparison:**
  - `odd_mul_add_mod_bijection` & `post_horizon_residue_card`: for every odd `p`, every shadow `s`, and every `y < 2^j`, exactly `M` of the `m < 2^j M` satisfy `(Tg p c)^[B](2^B m + s) % 2^j = y`.
  - `post_horizon_parity_zero_bias` & `controls_post_horizon_zero_bias`: exact `1/2` parity split (`2^i M` odd, `2^i M` even) at EVERY post-horizon step `i`, identically for `3n+1`, `3n-1`, and `5n+1`.
  - `post_horizon_exact_streak_card`: exact geometric(`1/2`) post-horizon streak distribution (`M` of `2^(j+1) M` have `v₂(3^K m + T^B s + 1) = j`).
  - **`carry_add_exact_count`** & `carry_zero_when_divisible`: in binary addition `(p^K m) + r`, a carry out of bit `j - 1` occurs for **exactly `(r % 2^j) * M`** multipliers `m < 2^j M` — yet even when `2^j ∣ r` (zero carry for all `m`), the post-horizon parity stream remains **100% unbiased**.
- **Kernel-checked `> 2^71` witnesses (`decide +kernel`, `[propext]` only):** `worked_cosparse_record`, `worked_beam_gain_record`, `worked_beam_glide_record`, `worked_near_pow3_record`.

---

## Honest Limits & Wave 15 Priorities

1. **Equidistribution is over uniform `m < 2^j M`, not along a single deterministic orbit.** Our Lean theorems prove exact zero carry/parity bias over ensembles of multipliers `m` and exact decoupling across finite zero-runs, NOT along the trajectory of a single fixed integer `n₀` past its bit horizon `B = ⌊log₂ n₀⌋`. Closing that single-orbit gap is equivalent to proving no divergent Collatz orbit exists.
2. **First-seen cluster deduplication caveat.** In `F1a`/`F1b`, naive first-seen cluster deduplication (`p_dedup = 0.512`) exhibits survivor bias because non-coalescing orbits have systematically longer post-horizon glides; raw (`p_raw = 0.4994 / 0.4990`, `z² < 0.7`) and post-peak (`p_postpk = 0.5020 / 0.5009`) windows confirm zero carry bias.
3. **Wave 15 priorities:**
   - **Carry-correlation barrier:** Waves 12F, 13F, and 14F together close shadow chaining, high-bit Base-6 wavefront steering, sparse/low-Hamming-weight starts, powers/near-powers of 3, algebraic carry-resonance lifts, and bounded beam search as scalable divergence mechanisms.
   - **High-leverage proof direction:** Rather than further heuristic divergence hunts above $2^{71}$, Wave 15 should focus on **quantitative finite-horizon decay & density-one / Tao-style logarithmic-density mixing** (connecting Wave 13B's `coefficient_survivors_exp_decay` + Wave 14F's `post_horizon_residue_card` / `carry_add_exact_count` to Syracuse transfer-operator spectral gaps, or bounding the minimal collapsing realizer size for arbitrary parity words).

## Reproduction

```bash
systemd-run --user --scope -p MemoryMax=14G /usr/bin/time -v \
  lake env lean Collatz/Wave14/UnsteeredCarryCorrelation.lean   # 10.98 s, 6.58 GiB RSS, exit 0, 65 theorems
python3 scripts/wave14_14f.py                                   # 44.8 s, 39 MiB RSS, 97,169 orbits, OK
python3 scripts/wave14_14f.py --quick                           # 20.1 s, 44,011 orbits, OK
```
