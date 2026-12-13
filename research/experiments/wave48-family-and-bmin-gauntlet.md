# Wave 48 Track 2 — Family-Wide `ℤ[1/d]` & `b_min(K, S)` Cycle-Denominator Gauntlet

> **Epistemic Legend:** **`[P]`** = elementary algebraic/combinatorial proof (verified on all witnesses; zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` reproducible via [`scripts/gauntlet_wave48_family_and_bmin.py`](../../scripts/gauntlet_wave48_family_and_bmin.py) (stdlib Python, exit code `0`, `11.18s`); **`[H]`** = heuristic scaling model / `OPEN_GAP`.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0 fast-kill discipline). Directly tests Wave 47 Track 1's proposed family-wide `ℤ[1/d]` control and evaluates whether `b_min(K, S) → ∞` or prime-order rigidity yields a viable Stage-0 engine for `Finiteness of Nontrivial Cycles`.

---

## Executive Verdict

1. **Decisive Question 1 (Family-wide `K_{8/9} ∩ (1/d)ℤ` outside `[-1, 0]`, `d ≤ 10,000`, `gcd(d, 6) = 1`) — `NO ANOMALIES` (`[C]`):**
   - Exact involution symmetry `w ↔ -d - w` (`u ↔ -1 - u`, `b ↔ 1 - b`, `λ ↔ -λ`) proves that `u_0 > 0` (`λ > 0`) and `u_0 < -1` (`λ < 0`) have **identical** survival-time spectra for every odd `d` (`[P]`).
   - Inside `(-1, 0)`, an exhaustive all-period sweep over all `3,333` denominators `d ≤ 10,000` finds **exactly `7` primitive periodic rational cycles** (`254` total cycles across `232` denominators), all at periods `p ∈ {2, 3, 4, 6}` and `d ∈ {17, 145, 217, 1241, 2465}` (`[C]`).
   - Outside `[-1, 0]`, an exact census of all **`3.579 × 10^{12}`** pairs `(d, w_0)` (`d ≤ 10,000`, `1 ≤ w_0 < 8^{10}`) obeys universal `4^{-m}` decay to four significant figures (`ratio = 0.985–1.003` across `m = 10..17`; max `τ = 20` vs `3.25` expected; zero survivors at `m = 21` vs `0.81` expected), with **zero excess** on the `232` cycle-supporting denominators (`[C]`). High-depth MITM at `m = 28` across `15` key denominators gives mean `log₂(w_min)/28 = 1.9935` (range `[1.8325, 2.0794]`, theory `2.0000`) (`[C]`).
   - **Stage-0 Verdict for `ℤ[1/d]` Family Lift:** **`NON-VIABLE` (`KILLED` as an isolated Stage-0 lever).** Lifting `d = 1` to `ℤ[1/d]` exposes zero denominator-specific rigidity outside `[-1, 0]`: multiplication by odd `d` is a bijection on `ℤ/8^m ℤ`, so `d · S_m^{(2)} mod 8^m` has the exact same `4^{-m}` Mahler-window barrier on every fiber `d`.

2. **Decisive Question 2 (Exact `b_min(K, S)` spectrum & prime-order rigidity) — `ENTROPY-FLOOR CONTROLLED, PRIME-ORDER RIGIDITY KILLED` (`[C]`/`[P]`):**
   - **Prime-order rigidity (`ord_p(2) > K`) is FALSIFIED (`[C]`):** Giant prime factors `p ∣ D = 2^S - 3^K` with `ord_p(2) ≫ K` divide `Q(a)` for primitive strict Raney words at the **exact Poisson rate `N(K, S) / p`** — verified up to `p = 44,835,377,399` (`ord_p(2) = 22,417,688,699 ≈ 5.5 × 10^8 K`) at `(41, 65)` (`b = 29`) and across `K = 12, 17, 18, 19, 24, 27, 29, 31`. The sole miss (`K = 22, p = 425,525,537`, exhaustively verified across all `42,181,080` words) occurs simply because `N(22, 35) / p = 0.099 < 1`.
   - **Run count `r(a)` is bulk-generic (`[C]`):** Record-low `b(a)` witnesses (`3n + 5` at `(17, 27)` with `r = 6`, bulk mean `6.5`; Wave 45B `(41, 65)` with `r = 13`, bulk mean `15.4`) sit squarely in the combinatorial bulk, not at Simons–de Weger few-wave corners.
   - **Exact governing law (`[P]`/`[H]`/`[C]`):** What drives `b_min(K, S)` is purely the **divisor structure of `D`** relative to the exact Stirling entropy threshold
     $$b_{\mathrm{thresh}}(K, S) := \frac{D(K, S)}{N(K, S)} \;\asymp\; 2^{(1 - H_2(\log_3 2)) S} \;\approx\; 2^{0.07932 K} \;\approx\; D^{0.05004}.$$
     Thus `log b_min(K, S) / log D` does **not** stabilize at a large constant: it oscillates between `1.000` (when `D` is prime or lacks small factors, e.g. `K = 13, 22`) and a lower envelope **`~0.050`** realized whenever a convergent-close `D` has a small factor `b ≈ D / N(K, S)` (`K = 17: b = 5, D/N = 16.25, log b / log D = 0.1042`; `K = 41: b = 29, D/N = 68.78, log b / log D = 0.0830`).
   - **Carry-free `𝔽_2[t]` contrast (`[P]`/`[C]`):** In `𝔽_2[t]` `5n + 1`, Freshman's Dream gives `D(2^{m-1}, 2^m) = t^{2^m} + (t^2 + 1)^{2^{m-1}} = 1`, yielding primitive `b = 1` (`deg b = 0`) cycles at all `K = 2^{m-1}` (verified `K = 1..64`), breaking `b_min → ∞`. In `𝔽_2[t]` `3n + b`, absence of carries makes `deg` non-increasing for `deg x ≥ deg b`, forcing `b = 1` to have zero nontrivial cycles while `K ≤ 2^{deg b - 1}` (so `b_min ~ O(K)`, not exponential `2^{c K}`).
   - **Stage-0 Verdict for `b_min(K) → ∞`:** **`PASSES 5-CONTROL SEPARATION IN PRINCIPLE, BUT BLOCKED BY THE `0.050` ENTROPY / SQUARE-ROOT WALL` (`[H]`/`[C]`).** Because the true lower envelope is only `D^{0.05004}` (and `D_5^{0.01391}` for `5n + d`) with zero local prime-order or run-count obstruction, proving `b_min(K, S) → ∞` requires controlling `Q(a) mod M` past `M > N(K, S)` (beyond `L^2`/character-sum square-root cancellation) and still needs an arithmetic carry mechanism strong enough to beat `𝔽_2[t]`.

---

## 1. Probe 1 — Family-Wide `K_{8/9} ∩ (1/d)ℤ` Outside `[-1, 0]` (`d ≤ 10,000`)

### 1.1 Exact Involution & Periodic Rational Cycles in `(-1, 0)` (`[P]`/`[C]`)

For odd `d` with `gcd(d, 6) = 1`, `u_n = w_n / d` obeys `8 w_{n+1} = 9 w_n + d b_n` (`b_n ∈ {0, 1}`). Setting `w̃_n = -d - w_n` (`ũ_n = -1 - u_n`) and `b̃_n = 1 - b_n` yields `8 w̃_{n+1} = 9 w̃_n + d b̃_n` (`[P]`), establishing an exact survival-time bijection between `u_0 > 0` (`w_0 ≥ 1`, `λ > 0`) and `u_0 < -1` (`w_0 ≤ -d - 1`, `λ < 0`). Moreover, since `gcd(d, 3) = 1`, the map is injective on `ℤ`, so an orbit stays in `[-d, 0]` forever iff `λ = 0` iff it is strictly periodic (`[P]`).

Exhaustive traversal of `(-d, 0)` across all `3,333` denominators `d ≤ 10,000` (`gcd(d, 6) = 1`, **unbounded period `p`**) finds **254 total cycles** across **232 denominators**, generated by **exactly 7 primitive cycles** (`[C]`):

| Period `p` | Primitive `d` | Factorization of `d` | `min \|w\|` | Binary word `b` | Dual under `-1 - u` | `3n - d` cycle start `n = 5d - 2w` |
|---:|---:|---|---:|---|---|---:|
| 2 | `17` | `17` | `8` | `01` | self-dual (`m=1`) | `101` (`101→143→103→73`) |
| 3 | `217` | `7 · 31` | `64` | `001` | paired with `011` | `1213` |
| 3 | `217` | `7 · 31` | `136` | `011` | paired with `001` | `1357` |
| 4 | `145` | `5 · 29` | `64` | `0011` | self-dual (`m=2`) | `853` |
| 4 | `2465` | `5 · 17 · 29` | `512` | `0001` | paired with `0111` | `13349` |
| 4 | `2465` | `5 · 17 · 29` | `1736` | `0111` | paired with `0001` | `15797` |
| 6 | `1241` | `17 · 73` | `512` | `000111` | self-dual (`m=3`) | `7229` |

The three self-dual cycles belong to the exact infinite family `u_0 = -8^m / (9^m + 8^m)` of period `2m` (`b = 0^m 1^m`, `[P]`, verified `m = 1..5`; next denominator `9^4 + 8^4 = 10,657 > 10,000`). The deepest non-periodic escape starting inside `(-d, 0)` has only `τ = 11` (`d = 8297, w_0 = -5320`).

### 1.2 Full `3.58 × 10^{12}`-Pair Positive Census (`1 ≤ w_0 < 8^{10}`, ALL `3,333` `d ≤ 10,000`) (`[C]`)

Because `S_{10}^{(2)}(d) = (d · S_{10}^{(2)}) mod 8^{10}` has exactly `1,023` nonzero elements per `d`, iterating `(d · s) mod 8^{10}` with the exact 10-step jump `w_{10} = (9^{10} w_0 + d B_s) / 8^{10}` exhaustively certifies **all `3,578,782,561,997` positive pairs** `(d, w_0)` (`1 ≤ d ≤ 10,000`, `gcd(d, 6) = 1`, `1 ≤ w_0 < 8^{10}`) for arbitrary depth `τ ≥ 10` (and by exact involution, all `-8^{10} - d < w_0 ≤ -d - 1`):

| Depth `m` | Observed `τ ≥ m` | `4^{-m}` Theory | Obs / Exp | `232` Cycle-`d` Rate | `3,101` Non-Cycle-`d` Rate |
|---:|---:|---:|---:|---:|---:|
| 10 | `3,409,659` | `3,412,992.00` | `0.9990` | `0.9990` | `0.9990` |
| 11 | `852,713` | `853,248.00` | `0.9994` | `0.9962` | `0.9996` |
| 12 | `213,103` | `213,312.00` | `0.9990` | `1.0023` | `0.9988` |
| 13 | `53,095` | `53,328.00` | `0.9956` | `1.0291` | `0.9931` |
| 14 | `13,375` | `13,332.00` | `1.0032` | `1.1121` | `0.9951` |
| 15 | `3,302` | `3,333.00` | `0.9907` | `1.1422` | `0.9794` |
| 16 | `821` | `833.25` | `0.9853` | `0.9655` | `0.9868` |
| 17 | `206` | `208.31` | `0.9889` | `0.8276` | `1.0010` |
| 18 | `42` | `52.08` | `0.8065` | `0.0000` | `0.8668` |
| 19 | `6` | `13.02` | `0.4608` | `0.0000` | `0.4953` |
| 20 | `1` | `3.25` | `0.3072` | `0.0000` | `0.3302` |
| 21 | `0` | `0.81` | `0.0000` | `0.0000` | `0.0000` |

- **Box A (`1 ≤ w_0 < 8^{10}`, `3.58 × 10^{12}` pairs):** Max `τ = 20` at `(d = 7567, w_0 = 859,236,913)` (and `4` distinct orbits at `τ = 19`, vs `13.02` expected).
- **Box B (`0 < u_0 ≤ 10`, `1 ≤ w_0 ≤ 10 d`, `1.67 × 10^8` pairs):** Max `τ = 15` at `(d = 5123, w_0 = 12,629)` (expected `0.155`; the next entries `τ = 14, 13, 12` are successive steps of that same orbit).
- **Box C (`0 < u_0 ≤ 1`, `1 ≤ w_0 ≤ d`, `1.67 × 10^7` pairs):** Max `τ = 12` at `(d = 9359, w_0 = 4,913)` (expected `0.993`).
- **Cycle-denominator control:** The `232` denominators supporting periodic rational cycles in `(-1, 0)` have **zero** survivors at `τ ≥ 18` (`0` vs `3.62` expected) and match the `3,101` non-cycle denominators at every depth `m = 10..17`.

### 1.3 High-Depth Exact MITM (`m = 20, 24, 28`) on `d · S_m^{(2)} mod 8^m` (`[C]`)

| `d` | Role | `log₂(w_20)/20` | `log₂(w_24)/24` | `log₂(w_28)/28` | Exact `w_min(d, 28)` | `τ` |
|---:|---|---:|---:|---:|---:|---:|
| `1` | `3n + 1` baseline | `1.9588` | `2.0302` | `2.0607` | `234,106,054,991,260,735` | `28` |
| `5` | `3n + 5` control | `1.9909` | `2.0730` | `1.8743` | `6,288,953,605,331,451` | `28` |
| `17` | prim cyc `p = 2` | `2.0578` | `2.0018` | `1.9753` | `44,575,649,637,208,055` | `29` |
| `145` | prim cyc `p = 4` (self-dual) | `2.0472` | `2.0476` | `2.0238` | `114,388,852,806,746,048` | `28` |
| `217` | prim cyc `p = 3` | `1.9877` | `1.9764` | `1.8325` | `2,792,233,827,504,056` | `30` |
| `1241` | prim cyc `p = 6` (self-dual) | `1.9366` | `1.9382` | `2.0568` | `216,868,357,361,721,208` | `28` |
| `2465` | prim cyc `p = 4` | `1.9792` | `2.0264` | `1.9287` | `18,055,790,416,300,839` | `29` |
| `73` | prime factor of `1241` | `1.7322` | `1.7678` | `1.9831` | `51,910,597,530,972,160` | `29` |
| `5123` | Box B record `d` | `1.9040` | `2.0333` | `1.9414` | `23,120,762,142,220,136` | `28` |
| `7567` | Box A record `d` (`τ=20`) | `1.4839` | `2.0535` | `2.0682` | `270,590,531,956,732,680` | `29` |
| `9359` | Box C record `d` | `2.0481` | `1.9548` | `2.0107` | `88,646,066,031,501,417` | `29` |
| `9997` | largest `d ≤ 10,000` | `2.0149` | `2.0253` | `1.9968` | `67,662,727,142,585,075` | `30` |

Across all `15` tested denominators (including `7, 29, 31`), `m = 28` gives mean `log₂(w_min)/28 = 1.9935` (range `[1.8325, 2.0794]`, matching the `Exp(1)` order-statistic median `2.000 - log₂(15 / ln 2)/28 = 1.841`), and Box A's `m = 20` outlier `d = 7567` (`1.4839`) immediately regresses to `2.0535` (`m = 24`) and `2.0682` (`m = 28`).

---

## 2. Probe 2 — Exact `b_min(K, S)` Spectrum, Prime-Order Rigidity & `𝔽_2[t]` Contrast

### 2.1 Exact Stirling Entropy Floor (`[P]`/`[H]`)

For `S = ⌈K log₂ q⌉ ≈ α_q K` (`α_q = log₂ q`), the number of primitive strict Raney words is `N(K, S) = (1/K) C(S - 1, K - 1) ≍ 2^{S H_2(1/α_q)}`, while `D_q(K, S) = |2^S - q^K| ≲ 2^S`. Hence the exact Poisson threshold for hitting a divisor `M = D / b ∣ D` is
$$b_{\mathrm{thresh}}(K, S) := \frac{D_q(K, S)}{N(K, S)} \;\asymp\; 2^{c_q K} \;\approx\; D_q^{\theta_q}, \qquad \theta_q = 1 - H_2(\log_q 2), \quad c_q = \alpha_q \theta_q.$$
- **`3n ± d`:** `θ_3 = 1 - H_2(log_3 2) = 0.050044`, `c_3 = 0.079319` (`D/N ≍ 2^{0.07932 K} ≈ D^{0.05004}`).
- **`5n + d`:** `θ_5 = 1 - H_2(log_5 2) = 0.013911`, `c_5 = 0.032301` (`D_5/N ≍ 2^{0.03230 K} ≈ D_5^{0.01391}`, **`3.6×` tighter** than `3n ± d`).

### 2.2 Exhaustive Exact `b_min(K, S)` for `3n + d` (`K = 2..19` & `K = 22`, `S = ⌈K log₂ 3⌉`) (`[C]`)

All `K = 2..17` are exhaustively enumerated by DFS (`0.76s`; weak-Raney primitive check for `gcd(K, S) > 1` at `K ∈ {6, 9, 10, 12, 15}` finds zero smaller `b(a)`). `K = 18, 19, 22` are solved **100% exhaustively** by MITM mod `p_max ∣ D` (`1.1s` combined):

| `K` | `S` | `N(K, S)` | `D = 2^S - 3^K` | `D / N` | Exact `b_min` | `log b_min / log D` | `r` (`𝔼[r]`) | `gcd(D, Q)` · `b_min` factorization |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 4 | 1 | 7 | 7.00 | 7 | 1.0000 | 1 (1.3) | `g=1; b=7` |
| 3 | 5 | 2 | 5 | 2.50 | 5 | 1.0000 | 1 (1.5) | `g=1; b=5` |
| 4 | 7 | 5 | 47 | 9.40 | 47 | 1.0000 | 1 (2.0) | `g=1; b=47` |
| 5 | 8 | 7 | 13 | 1.86 | 13 | 1.0000 | 1 (2.1) | `g=1; b=13` |
| 6 | 10 | 19 | 295 | 15.53 | 59 | 0.7170 | 1 (2.7) | `g=5; b=59` |
| 7 | 12 | 66 | 1,909 | 28.92 | 83 | 0.5849 | 2 (3.2) | `g=23; b=83` |
| 8 | 13 | 99 | 1,631 | 16.47 | 233 | 0.7369 | 2 (3.3) | `g=7; b=233` |
| 9 | 15 | 293 | 13,085 | 44.66 | 2,617 | 0.8302 | 3 (3.9) | `g=5; b=2617` |
| 10 | 16 | 476 | 6,487 | 13.63 | 499 | 0.7078 | 2 (4.0) | `g=13; b=499` |
| 11 | 18 | 1,768 | 84,997 | 48.08 | 7,727 | 0.7887 | 2 (4.5) | `g=11; b=7727` |
| 12 | 20 | 5,452 | 517,135 | 94.85 | 295 | 0.4323 | 3 (5.1) | `g=1753; b=5·59` |
| 13 | 21 | 9,690 | 502,829 | 51.89 | 502,829 | 1.0000 | 1 (5.2) | `g=1; b=502829` (prime) |
| 14 | 23 | 35,530 | 3,605,639 | 101.48 | 79 | 0.2894 | 6 (5.7) | `g=45641; b=79` |
| 15 | 24 | 51,033 | 2,428,309 | 47.58 | 13 | 0.1745 | 5 (5.9) | `g=186793; b=13` |
| 16 | 26 | 199,397 | 24,062,143 | 120.67 | 233 | 0.3207 | 5 (6.4) | `g=7·14753; b=233` |
| **17** | **27** | **312,455** | **5,077,565** | **16.25** | **5** | **0.1042** | **6 (6.5)** | `g=71·14303; b=5` (`187`, `347`) |
| 18 | 29 | 1,193,010 | 149,450,423 | 125.27 | 137 | 0.2614 | 4 (7.1) | `g=1090879; b=137` (`3` hits, exp `1.09`) |
| 19 | 31 | 4,552,275 | 985,222,181 | 216.42 | 437 | 0.2936 | 4 (7.6) | `g=2254513; b=19·23` (`1` hit, exp `2.02`) |
| **22** | **35** | **42,181,080** | **2,978,678,759** | **70.62** | **425,525,537** | **0.9108** | **3 (8.4)** | `g=7; b=425525537` (`0` hits mod `p_max`, exp `0.10`) |

For `S = ⌈K log₂ 3⌉ + 1` (`K = 2..14`), the identical divisor-vs-threshold pattern holds (e.g., `K = 8, S = 14: D = 9823 = 11 · 19 · 47, b_min = 11`; `K = 14, S = 24: b_min = 83`, while prime `D` at `K = 2, 3, 5, 6, 9, 11, 13` gives `b_min = D`).

### 2.3 Control Maps (`3n - d` and `5n + d`) (`[C]`)

- **`3n - d` (`S = ⌊K log₂ 3⌋`, `K = 2..17`):** Hits `b_min = 1` at `K = 2` (`D^- = 1`, `D^-/N = 1.00`, cycle `5`) and `K = 7` (`D^- = 139`, `D^-/N = 4.63`, cycle `17`), then tracks `D^-/N` identically to `3n + d` (`K = 11: b_min = 19`; `K = 12: D^- = 7153, D^-/N = 2.70, b_min = 23`; `K = 14: b_min = 77`; `K = 15: b_min = 431`; prime `D^-` at `K = 13, 16` gives `log b_min / log D^- = 1.0000`).
- **`5n + d` (`S = ⌈K log₂ 5⌉`, `K = 2..10`):** Hits `b_min = 1` at `K = 2` (`D_5 = 7, D_5/N = 3.50`, `1↔3`) and `K = 3` (`D_5 = 3, D_5/N = 0.60`, cycles `13, 17`), then tracks the tighter `D_5/N` threshold (`K = 6: b_min = 11`; `K = 9: D_5/N = 11.13, b_min = 9, log b / log D_5 = 0.1850`; `K = 10: b_min = 87`).

### 2.4 High-`K` Prime-Order Rigidity Probe (`K = 12..41`) (`[C]`)

Testing whether the **largest prime factor `p_max ∣ D`** (always satisfying `ord_p(2) ≫ K`) divides `Q(a)` for primitive strict Raney words:

| `K` | `S` | `D / N` | `p_max ∣ D` | `ord_{p_max}(2)` | `p_max ∣ Q(a)`? | Best `b(a)` found | `log b / log D` | `r` (`𝔼[r]`) |
|---:|---:|---:|---:|---:|---|---:|---:|---:|
| 12 | 20 | 82.11 | `1,753` | `146` | **YES** (exact) | `295` | `0.4323` | 3 (5.1) |
| 17 | 27 | 16.25 | `14,303` | `7,151` | **YES** (exact) | `5` | `0.1042` | 6 (6.5) |
| 19 | 31 | 216.42 | `2,254,513` | `1,127,256` | **YES** (exact) | `437` | `0.2936` | 4 (7.6) |
| 22 | 35 | 70.62 | `425,525,537` | `212,762,768` | NO (`N/p = 0.10`) | `425,525,537` | `0.9108` | 3 (8.4) |
| 24 | 39 | 414.69 | `77,569` | `4,848` | **YES** (MITM) | `1,631` | `0.2811` | 10 (9.5) |
| 27 | 43 | 189.80 | `513,600,499` | `57,066,722` | **YES** (MITM) | `2,279` | `0.2782` | 13 (10.3) |
| 29 | 46 | 45.70 | `44,110,909` | `44,110,908` | **YES** (MITM) | `39,409` | `0.3755` | 9 (11.0) |
| 31 | 50 | 835.74 | `5,581,410,661` | `113,906,340` | **YES** (MITM) | `91,057` | `0.3372` | 10 (12.0) |
| **41** | **65** | **68.78** | **`44,835,377,399`** | **`22,417,688,699`** | **YES** (W45B) | **`29`** | **`0.0830`** | **13 (15.4)** |

**Conclusion:** Prime-order rigidity (`ord_p(2) > K`) imposes **zero** obstruction to `p ∣ Q(a)`. Record-low `b(a)` witnesses (`K = 17: b = 5`, `K = 41: b = 29`) occur purely because convergent-close `D = 2^S - 3^K` has a small `D / N` ratio AND happens to possess a small prime factor `b` near `D / N`, allowing the complementary cofactor `D / b` (including 11-digit primes with `ord_p(2) > 2 × 10^{10}`) to be hit by random-residue coincidence.

### 2.5 Carry-Free `𝔽_2[t]` Contrast (`5n + 1` vs `3n + b`) (`[P]`/`[C]`)

- **`𝔽_2[t]` `5n + 1` (`(t^2 + 1) P + 1`):** By Freshman's Dream, `D(2^{m-1}, 2^m) = t^{2^m} + (t^2 + 1)^{2^{m-1}} = 1` for every `m ≥ 1` (`[P]`). Consequently `b_min(2^{m-1}, 2^m) = 1` (`deg b = 0`) forever — verified directly on primitive balanced cycles for `K = 1, 2, 4, 8, 16, 32, 64` (`S = 2, 4, 8, 16, 32, 64, 128`, `deg x_0 = 2K - 2`) (`[C]`). Removing carries collapses the entropy margin `D_5 / N` to `1` and destroys `b_min → ∞`.
- **`𝔽_2[t]` `3n + b` (`(t + 1) P + b`):** Because there are no carries, `deg((t+1)x + b) - v_t ≤ deg x` whenever `deg x ≥ deg b` (strict drop whenever `a_j ≥ 2`), so `b = 1` has **zero** nontrivial cycles (`[P]`) and any cycle with `S > K` stays in `deg x < deg b`, giving `K ≤ 2^{deg b - 1}` (`[P]`). Exhaustive census over `deg b ≤ 7` confirms `max K` grows exponentially in `deg b` (`deg b = 2..7 ⇒ max K = 1, 2, 3, 5, 10, 17` at `b = 7, 13, 25, 41, 109, 167`), so polynomial `b_min` grows only linearly `O(K)` rather than exponentially `2^{0.0793 K}` (`[C]`).

---

## 3. Strategic Implications for Stage-0 Engine Selection

1. **Do NOT pursue a `ℤ[1/d]` family lift of Engine #2 (`K_{8/9}`):** Across all `3,333` odd fibers `d ≤ 10,000`, `K_{8/9} ∩ (1/d)ℤ` outside `[-1, 0]` is indistinguishable from `d = 1` (`4^{-m}` decay with zero denominator-dependent anomalies). The `7` primitive cycles in `(-1, 0)` are completely isolated at `λ = 0` and do not couple to `λ ≠ 0`.
2. **Do NOT pursue `ord_p(2) > K` prime-order rigidity or few-wave `r(a)` heuristics for `b_min(K) → ∞`:** Both are cleanly falsified up to `K = 41` (`ord_p(2) = 2.24 × 10^{10}`, bulk `r(a)`).
3. **Exact requirements for any future `Finiteness of Nontrivial Cycles` (`b_min(K) → ∞`) engine:**
   - The true positive target `b_min(K, S) → ∞` **does** cleanly separate `ℤ` (`3n ± d` and `5n + d`, where `D / N ≍ 2^{c K} → ∞`) from carry-free `𝔽_2[t]` (`5n + 1`, where `b_min = 1` infinitely often).
   - However, because `b_min(K, S)` actually reaches down to `D^{0.05004}` (e.g. `b = 5` at `K = 17`, `b = 29` at `K = 41`), any proof must operate in the **post-square-root regime `M = D / b > N(K, S)`** (ruling out `L^2`/character-sum equidistribution) and must explicitly use **integer carries** breaking `𝔽_2[t]` Freshman's-Dream cancellation.
