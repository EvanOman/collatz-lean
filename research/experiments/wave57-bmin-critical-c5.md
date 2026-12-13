# Wave 57 Track 2 — Critical-`S` `b_min(K, S)` Exhaustive MITM Census Through `K = 30` & Test-25/26 Regime Audit (Constraint `C5`)

> **Epistemic Legend:** **`[LEAN_CHECKED]`** = kernel-verified Lean theorem statements read directly from repository source (zero new Lean code written or built); **`[COMPUTATIONAL_EVIDENCE]`** = 100% exhaustive exact-integer verification reproducible via [`scripts/gauntlet_wave57_bmin_critical_c5.py`](../../scripts/gauntlet_wave57_bmin_critical_c5.py) (pure stdlib Python, `py_compile` clean, exit code `0`, `25.30s`); **`[CONJECTURAL / OPEN_GAP]`** = open empirical/asymptotic regime boundary.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0/1 discipline). Resolves Wave 56's Constraint **`C5`** question ([`wave56-bhv-unlock-and-rate-barrier.md`](../autopsies/wave56-bhv-unlock-and-rate-barrier.md) §1): whether `Test 25` (`Wave 39B`) and `Test 26` (`Wave 41B`) truly achieve $b(A) = |D|^{o(1)}$ at **exact critical** $S \in \{\lfloor K \log_2 3 \rfloor, \lceil K \log_2 3 \rceil\}$ or drift off-critical, paired with a **100% exhaustive exact `b_min(K, S)` census** across all 58 critical $(K, S)$ pairs for $K = 2\ldots 30$ (both signs $3n + d$ and $3n - d$, up to `152.3 billion` primitive necklaces at $K = 30^+$).

---

## Executive Verdict: **Uniform `C5` STANDS UNRELAXED (`Test 25 & 26` Live Strictly On-Critical `S = ⌈K log₂ 3⌉`!), While Refined `C5*` (`gcd(K, S) = 1`) Survives Cleanly Through `K = 30` (`≥ 2.08× δ₀` Globally, `≥ 4.37× δ₀` Coprime)**

| Audit Part | Decisive Question | Exact Verified Finding | Verdict on `C5` |
|---|---|---|---|
| **Part 1** (`[LEAN_CHECKED]` + `[COMPUTATIONAL_EVIDENCE]`) | Do `Test 25` (`Wave 39B`) and `Test 26` (`Wave 41B`) satisfy exact $S = \lceil K \log_2 3 \rceil$ ($2^{S-1} < 3^K < 2^S$), or does $S - \lceil K \log_2 3 \rceil$ drift linearly with $r$? | **BOTH satisfy $S - \lceil K \log_2 3 \rceil = 0$ EXACTLY.** Neither holds $(\ell, s)$ fixed as $r \to \infty$; both fix $r(\varepsilon)$ first, then invoke Dirichlet/continued-fraction upper convergents with $0 < s - \ell \log_2 3 < 1/r$, so $0 < rs - r\ell \log_2 3 < 1$. Verified in Lean (`IsCorridorWord K a`) and explicitly in exact integer arithmetic on both $S_+$ (`K = 246, 492, 1230`; `Test 26` `r = 105, K = 32,130`) and $S_-$ (`3n - d` floor twin, `K = 72, 144, 360`). First crossing below $\delta_0 = 0.050044$ occurs at $K = 25{,}585{,}640$ ($S_+$) and $K = 1{,}090{,}600$ ($S_-$) with $r = 1640 \mid \gcd(K, S)$. | **Uniform `C5` NOT RELAXED** (unconditional $b \ge |D|^c$ is **false** even at exact critical $S$) |
| **Part 2** (`[COMPUTATIONAL_EVIDENCE]`) | What is the exact $b_{\min}(K, S)$ spectrum across ALL critical $S \in \{\lfloor K \log_2 3\rfloor, \lceil K \log_2 3\rceil\}$ for $K = 2\ldots 30$ (both signs)? | **100% exhaustive exact `b_min(K, S)` solved and Syracuse-cycle-replayed for all 58 critical pairs ($K = 2\ldots 30$, both signs)** via single-pass weakly-Raney MITM (`25.30s`). Excluding $\{5\}$ ($K=2^-$) and $\{17\}$ ($K=7^-$), the empirical floor of $\log_{|D|} b_{\min}$ is **`0.10424`** ($K=17^+$, $b=5$, **`2.08× δ₀`**), **`0.13770`** on $K=19\ldots 30$ ($K=22^-$, $b=25$, $g=2$, **`2.75× δ₀`**), and **`0.21860`** on coprime $\gcd(K,S)=1$ for $K=19\ldots 30$ ($K=28^+$, $b=727$, **`4.37× δ₀`**). Wave 45B $K=41^+$ ($g=1$, $b=29$) gives `0.08298` (`1.66× δ₀`). | **Refined `C5*` OPEN** ($b_{\min} \ge |D|^{\delta_0 - o(1)}$ remains empirically unrefuted when $\gcd(K, S) = 1$) |

---

## 1. Part 1 — Exact Lean & Arithmetic Regime Audit of `Test 25` & `Test 26` (`[LEAN_CHECKED]` + `[COMPUTATIONAL_EVIDENCE]`)

### 1.1 Exact Corridor Definition in Lean (`[LEAN_CHECKED]`)

In [`Collatz/Wave36/CycleFinitenessBarriersAndConwayBoundary.lean`](../../Collatz/Wave36/CycleFinitenessBarriersAndConwayBoundary.lean) (`L367–L405`), the corridor predicate is exact:
- `def ceilS (K : ℕ) : ℕ := Nat.clog 2 (3 ^ K)` with `ceilS_spec : 3 ^ K < 2 ^ ceilS K ∧ 2 ^ ceilS K < 2 * 3 ^ K`.
- `def IsCorridorWord (K : ℕ) (a : List ℕ) : Prop := a.length = K ∧ (∀ v ∈ a, 1 ≤ v) ∧ a.sum = ceilS K`.

Thus `IsCorridorWord K a` asserts **`S = a.sum = ⌈K log₂ 3⌉` with `S - ⌈K log₂ 3⌉ = 0`**, NOT an off-critical corridor.

### 1.2 Why Neither `Test 25` Nor `Test 26` Drifts Off-Critical (`[LEAN_CHECKED]`)

The naive objection — that repeating a fixed base block $(\ell, s)$ $r$ times produces linear drift $S - K \log_2 3 = r(s - \ell \log_2 3) \to +\infty$ — **does not apply**, because both Lean proofs select $(\ell, s)$ **after** $r(\varepsilon)$ is fixed:

1. **`Test 25` (`infinite_strict_raney_subexponential_denom_family`):** [`Collatz/Wave39/AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean`](../../Collatz/Wave39/AllWordNineEighthsGapAndCycleFourierHeightBarriers.lean) (`L4370–L4546`).
   - Fixes $p > 3/\varepsilon$, $h = p + 1$, $r = ph$, so $(p + h) \le \varepsilon (r - 1)$.
   - Calls `exists_large_upper_convergent r` (`L4405`), producing $(\ell, s)$ with $3^\ell < 2^s$ AND $2^{rs} < 2 \cdot 3^{r\ell}$, i.e. $0 < s - \ell \log_2 3 < 1/r$.
   - Deduces `ceilS (r * ell) = r * s` (`L4441–L4445`) and `IsCorridorWord K a` (`L4449`), `IsStrictRaney a`, `IsPrimitiveWord a`, and `redDenom 3 a ≤ (cycD 3 a)^ε` (`L4516`) via `redDenom 3 a ∣ (U - V) * lucasQuot U V p * lucasQuot U V h ≤ U^{p+h}` (`L4486`).
2. **`Test 26` (`strictRaneyPrimorial_defeats_all_proper_period_decompositions` & `test26_infinite_primorial_strict_raney_family`):** [`Collatz/Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean`](../../Collatz/Wave41/CyclotomicResultantPrimorialAndOrderedReflection.lean) (`L3827`, `L4559–L4791`).
   - Fixes odd primorial $r = \prod_{3 \le p \le N} p$ so $\varphi(r)/r < \varepsilon/8$ and $2\varphi(r) + 1 \le \varepsilon(r - 1)$ (`L4580–L4674`).
   - Calls `exists_reduced_upper_convergent r` (`L4534`, `L4676`), producing coprime $(\ell, s)$ with $3^\ell < 2^s$ AND $2^{rs} < 2 \cdot 3^{r\ell}$.
   - Deduces `IsStrictRaney a`, `IsCorridorWord K a` (`S = r s = ceilS(r \ell)` exactly), `IsPrimitiveWord a`, exact denominator formula
     $$b(a) = \Phi_r(2^s, 3^\ell) \cdot \frac{2^s - 3^\ell}{\gcd(q_0, 2^s - 3^\ell)} \le D^\varepsilon,$$
     and defeat of every proper-period additive decomposition at every rotation and homogeneous reblocking (`L3827`, `L4789`).

### 1.3 Continued-Fraction Corridor Capacities & Concrete Exact-Integer Witnesses (`[COMPUTATIONAL_EVIDENCE]`)

Every continued-fraction convergent $(\ell, s)$ of $\log_2 3$ supports exact-corridor multiplicity up to $r_{\max} = \lfloor 1 / |s - \ell \log_2 3| \rfloor$ on the upper corridor ($S_+ = \lceil K \log_2 3 \rceil$, $3n + d$) or lower corridor ($S_- = \lfloor K \log_2 3 \rfloor$, $3n - d$):

| $n$ | $a_n$ | $\ell$ | $s$ | $s - \ell \log_2 3$ | $r_{\max}$ (exact $S$) | Side |
|---:|---:|---:|---:|---:|---:|---|
| `3` | `2` | `5` | `8` | `+7.519e-2` | `13` | `UPPER (3n+d)` |
| `4` | `2` | `12` | `19` | `-1.955e-2` | `51` | `LOWER (3n-d)` |
| `5` | `3` | `41` | `65` | `+1.654e-2` | `60` | `UPPER (3n+d)` |
| `6` | `1` | `53` | `84` | `-3.013e-3` | `331` | `LOWER (3n-d)` |
| `7` | `5` | `306` | `485` | `+1.475e-3` | `678` | `UPPER (3n+d)` |
| `8` | `2` | `665` | `1054` | `-6.298e-5` | `15,878` | `LOWER (3n-d)` |
| `9` | `23` | `15,601` | `24,727` | `+2.625e-5` | `38,096` | `UPPER (3n+d)` |
| `13` | `1` | `190,537` | `301,994` | `+9.306e-8` | `10,745,218` | `UPPER (3n+d)` |

Direct exact-integer instantiations verified in [`scripts/gauntlet_wave57_bmin_critical_c5.py`](../../scripts/gauntlet_wave57_bmin_critical_c5.py) (`0.04s`):

| Construction | Corridor | $(\ell, s)$ | Multiplicity $r$ | $K = r\ell$ | $S = rs$ | $S - S_{\text{crit}}$ | Exact $\log_{|D|} b(a)$ | Asymptotic / UB |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `Test 25` (`strictRaneyInterlaced`) | `3n+d` (`ceilS`) | `(41, 65)` | `6` (`2·3`) | `246` | `390` | **`0`** | `0.66333` | `ub 1.00000` |
| `Test 25` (`strictRaneyInterlaced`) | `3n+d` (`ceilS`) | `(41, 65)` | `12` (`3·4`) | `492` | `780` | **`0`** | `0.49816` | `ub 0.63636` |
| `Test 25` (`strictRaneyInterlaced`) | `3n+d` (`ceilS`) | `(41, 65)` | `30` (`5·6`) | `1,230` | `1,950` | **`0`** | `0.33281` | `ub 0.37931` |
| `Test 25` floor twin | `3n-d` (`floorS`) | `(12, 19)` | `6` (`2·3`) | `72` | `114` | **`0`** | `0.65574` | `ub 1.00000` |
| `Test 25` floor twin | `3n-d` (`floorS`) | `(12, 19)` | `12` (`3·4`) | `144` | `228` | **`0`** | `0.49419` | `ub 0.63636` |
| `Test 25` floor twin | `3n-d` (`floorS`) | `(12, 19)` | `30` (`5·6`) | `360` | `570` | **`0`** | `0.32386` | `ub 0.37931` |
| `Test 26` (`strictRaneyPrimorial`) | `3n+d` (`ceilS`) | `(306, 485)` | `105` (`3·5·7`) | `32,130` | `50,925` | **`0`** | `0.46650` | `φ(105)/105 = 0.45714` |
| **First `< δ₀` crossing (`Test 25`)** | `3n+d` (`ceilS`) | `(15601, 24727)` | `1,640` (`40·41`) | **`25,585,640`** | `40,552,280` | **`0`** | `≤ 0.04942` | `< δ₀ = 0.05004` |
| **First `< δ₀` crossing (`Test 25`)** | `3n-d` (`floorS`) | `(665, 1054)` | `1,640` (`40·41`) | **`1,090,600`** | `1,728,560` | **`0`** | `≤ 0.04942` | `< δ₀ = 0.05004` |

**Structural takeaway (`[LEAN_CHECKED]` + `[COMPUTATIONAL_EVIDENCE]`):** Both `Test 25` and `Test 26` genuinely collapse $b(a) = |D|^{o(1)}$ on exact critical $S$, **so uniform `C5` cannot be relaxed**. However, **100% of their cancellation comes from cyclotomic factorization of $U^r - V^r$ at large $\gcd(K, S) \ge r$**, kicking in below $\delta_0$ only past $K \ge 1.09 \times 10^6$ ($S_-$) and $K \ge 2.56 \times 10^7$ ($S_+$). Neither construction touches **$\gcd(K, S) = 1$** (in particular prime $K$).

---

## 2. Part 2 — 100% Exhaustive Exact `b_min(K, S)` Census at Critical `S` (`K = 2..30`, Both Signs) (`[COMPUTATIONAL_EVIDENCE]`)

### 2.1 Method: Single-Pass Weakly-Raney MITM & Lossless `2`-Adic Decoding

Every primitive parity composition of $(K, S)$ — including non-strictly-Raney primitive necklaces when $g = \gcd(K, S) > 1$ — has at least one **weakly-Raney** rotation satisfying $K \cdot P_j \le j \cdot S$ for all $1 \le j < K$ (attained by rotating to a global maximum of $K P_j - j S$), and $b(A)$ is rotation-invariant. Splitting at the DP-optimal index $K_1 \approx 0.64 K$ (balancing the Raney-pinched left half against the unconstrained right half):
- A single forward pass generates all unique left prefixes $Q_L = \sum_{j=0}^{K_1-1} 3^{K_1-1-j} 2^{P_j}$ indexed by $P_{K_1 - 1}$; a single backward pass generates all unique right suffixes $Q_R = \sum_{m=K_1}^{K-1} 3^{K-1-m} 2^{P_m}$ indexed by $P_{K_1}$. Because $0 = P_0 < P_1 < \cdots < P_{K-1} < S$, both $Q_L$ and $Q_R$ are **losslessly `O(K)`-invertible via iterative `2`-adic valuation** (`v_2`), requiring zero word-mask storage.
- For each $|D|$, the solver automatically forms a base modulus $M_0$ from the largest prime powers of $|D|$ (with smallest prime $p_{\text{cut}}$), exhaustively scans all hits $M_0 \mid Q(A)$ in one pass (covering every divisor $b < p_{\text{cut}}$ simultaneously), and then exhaustively tests any remaining divisors $b < b_{\text{best}}$ with $\gcd(b, M_0) > 1$ in increasing order.
- Every resulting $b_{\min}(K, S)$ witness is verified by full $3n \pm b$ Syracuse cycle replay ($x_0 = Q(A)/\gcd(|D|, Q(A))$, asserting $x_j > 0$ odd, $v_2(3x_j \pm b) = a_j$, $T^K(x_0) = x_0$, and $K$ distinct iterates).

### 2.2 Complete Exact Critical-`S` Table for `K = 19..30` (Both Signs — All 24 Cases Certified Exact!)

Theoretical Stirling–Poisson threshold: $\delta_0 = 1 - H_2(\log_3 2) = \mathbf{0.050044}$, with expected Poisson minimum scaling as $|D| / N_{\text{prim}}(K, S) \asymp |D|^{\delta_0} K^{1/2}$.

| `K` | Sign | `S` | `g` | Exact $N_{\text{prim}}(K, S)$ | $|D| = |2^S - 3^K|$ | $|D|/N$ | $|D|^{\delta_0}$ | **EXACT $b_{\min}$** | $\log_{|D|} b_{\min}$ | Status | $|D|$ Factorization |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `19` | `+` | `31` | `1` | `4,552,275` | `985,222,181` | `216.42` | `2.82` | **`437`** | `0.29360` | `EXACT` | `19 * 23 * 2254513` |
| `19` | `-` | `30` | `1` | `1,820,910` | `88,519,643` | `48.61` | `2.50` | **`193`** | `0.28760` | `EXACT` | `193 * 458651` |
| `20` | `+` | `32` | `4` | `7,055,776` | `808,182,895` | `114.54` | `2.79` | **`499`** | `0.30290` | `EXACT` | `5 * 13 * 499 * 24917` |
| `20` | `-` | `31` | `1` | `2,731,365` | `1,339,300,753` | `490.34` | `2.86` | **`191,328,679`** | `0.90741` | `EXACT` | `7 * 191328679` |
| `21` | `+` | `34` | `1` | `27,293,640` | `6,719,515,981` | `246.19` | `3.10` | **`33,587`** | `0.46057` | `EXACT` | `33587 * 200063` |
| `21` | `-` | `33` | `3` | `10,752,030` | `1,870,418,611` | `173.96` | `2.91` | **`139`** | `0.23113` | `EXACT` | `139 * 13456249` |
| `22` | `+` | `35` | `1` | `42,181,080` | `2,978,678,759` | `70.62` | `2.98` | **`425,525,537`** | `0.91080` | `EXACT` | `7 * 425525537` |
| `22` | `-` | `34` | `2` | `16,127,696` | `14,201,190,425` | `880.55` | `3.22` | **`25`** | **`0.13770`** | `EXACT` | `5^2 * 19 * 97 * 308219` |
| `23` | `+` | `37` | `1` | `165,056,400` | `43,295,774,645` | `262.31` | `3.41` | **`31,727`** | `0.42321` | `EXACT` | `5 * 31727 * 272927` |
| `23` | `-` | `36` | `1` | `64,188,600` | `25,423,702,091` | `396.08` | `3.32` | **`73,267,153`** | `0.75586` | `EXACT` | `347 * 73267153` |
| `24` | `+` | `39` | `3` | `644,636,907` | `267,326,277,407` | `414.69` | `3.73` | **`1,631`** | `0.28113` | `EXACT` | `7 * 233 * 2113 * 77569` |
| `24` | `-` | `38` | `2` | `254,460,624` | `7,551,629,537` | `29.68` | `3.12` | **`131`** | `0.21434` | `EXACT` | `23 * 131 * 311 * 8059` |
| `25` | `+` | `40` | `5` | `1,005,633,625` | `252,223,018,333` | `250.81` | `3.72` | **`191`** | `0.20006` | `EXACT` | `11 * 13 * 191 * 251 * 36791` |
| `25` | `-` | `39` | `1` | `386,782,164` | `297,532,795,555` | `769.25` | `3.75` | **`3,529`** | `0.30920` | `EXACT` | `5 * 3529 * 16862159` |
| `26` | `+` | `42` | `2` | `3,964,512,336` | `1,856,180,682,775` | `468.20` | `4.11` | **`149`** | `0.17713` | `EXACT` | `5^2 * 149 * 991 * 502829` |
| `26` | `-` | `41` | `1` | `1,547,128,656` | `342,842,572,777` | `221.60` | `3.78` | **`313,249`** | `0.47645` | `EXACT` | `313249 * 1094473` |
| `27` | `+` | `43` | `1` | `6,167,026,726` | `1,170,495,537,221` | `189.80` | `4.02` | **`2,279`** | `0.27823` | `EXACT` | `43 * 53 * 513600499` |
| `27` | `-` | `42` | `3` | `2,349,343,467` | `3,227,550,973,883` | `1373.81` | `4.23` | **`3,037`** | `0.27840` | `EXACT` | `61 * 3037 * 3299 * 5281` |
| `28` | `+` | `45` | `1` | `24,512,635,642` | `12,307,579,633,871` | `502.09` | `4.52` | **`727`** | **`0.21860`** | `EXACT` | `727 * 16929270473` |
| `28` | `-` | `44` | `4` | `9,470,783,776` | `5,284,606,410,545` | `557.99` | `4.33` | **`121`** | **`0.16370`** | `EXACT` | `5 * 7 * 11^2 * 37 * 139 * 242629` |
| `29` | `+` | `46` | `1` | `38,036,848,410` | `1,738,366,812,781` | `45.70` | `4.10` | **`39,409`** | `0.37545` | `EXACT` | `39409 * 44110909` |
| `29` | `-` | `45` | `1` | `14,369,476,066` | `33,446,005,276,051` | `2327.57` | `4.75` | **`7,061`** | `0.28459` | `EXACT` | `23 * 47 * 307 * 3191 * 31583` |
| `30` | `+` | `48` | `6` | `152,288,243,451` | `75,583,844,616,007` | `496.32` | `4.95` | **`499`** | `0.19441` | `EXACT` | `7^2 * 13 * 19 * 67 * 499 * 186793` |
| `30` | `-` | `47` | `1` | `58,323,167,562` | `65,153,643,739,321` | `1117.11` | `4.91` | **`11,329`** | `0.29349` | `EXACT` | `11329 * 5751049849` |

*(The full `K = 2..18` both-signs exact table — 34 additional cases, including `K = 2-` `b = 1` `{5}`, `K = 7-` `b = 1` `{17}`, `K = 15+` `b = 13`, and `K = 17+` `b = 5` `{187}` — is printed and replayed in `0.02s` by the same script.)*

### 2.3 Global Record-Low Leaderboard (`K = 2..30`, Excluding `{5}` and `{17}`) & `gcd(K, S)` Separation

| Rank | $(K, S)$ | `g = gcd(K, S)` | Exact $b_{\min}$ | $|D|$ | $\log_{|D|} b_{\min}$ | Multiple of $\delta_0$ | Verified Cycle $x_{\min}$ |
|---:|---|---:|---:|---:|---:|---:|---:|
| `#1` | `17+, S=27` | `1` | `5` | `5,077,565` | **`0.10424`** | `2.08× δ₀` | `187` (`3n+5`) |
| `#2` | `22-, S=34` | **`2`** | `25` | `14,201,190,425` | **`0.13770`** | `2.75× δ₀` | `113` (`3n-25`) |
| `#3` | `28-, S=44` | **`4`** | `121` | `5,284,606,410,545` | **`0.16370`** | `3.27× δ₀` | `1,085` (`3n-121`) |
| `#4` | `15+, S=24` | **`3`** | `13` | `2,428,309` | `0.17445` | `3.49× δ₀` | `131` (`3n+13`) |
| `#5` | `26+, S=42` | **`2`** | `149` | `1,856,180,682,775` | `0.17713` | `3.54× δ₀` | `667` (`3n+149`) |
| `#6` | `30+, S=48` | **`6`** | `499` | `75,583,844,616,007` | `0.19441` | `3.88× δ₀` | `2,381` (`3n+499`) |
| `#7` | `25+, S=40` | **`5`** | `191` | `252,223,018,333` | `0.20006` | `4.00× δ₀` | `961` (`3n+191`) |
| `#8` | `24-, S=38` | **`2`** | `131` | `7,551,629,537` | `0.21434` | `4.28× δ₀` | `7,471` (`3n-131`) |
| `#9` | `28+, S=45` | `1` | `727` | `12,307,579,633,871` | `0.21860` | `4.37× δ₀` | `1,577` (`3n+727`) |
| *(Ref)* | `41+, S=65` (W45B) | `1` | `≤ 29` | `420,491,770,248,316,829` | `0.08298` | `1.66× δ₀` | `3,811` (`3n+29`) |

**Why composite `g > 1` dominates `7/8` of the lowest `K ≥ 15` exponents even before Test 25/26 kicks in:** Auditing primitive vs. periodic hits at `K = 22-, 25+, 26+, 28-` shows `prim_necklaces ∈ {1, 2}` (consistent with Poisson expectation $N / M \in [0.028, 0.76]$). Composite $g = \gcd(K, S) > 1$ wins in the $K \le 30$ Poisson regime simply because $|D| = |U^g - V^g| = \prod_{d \mid g} |\Phi_d(U, V)|$ supplies far more medium-sized divisors near the Poisson sweet spot $|D|/N$ (`96` divisors at `K = 28-` and `30+`, versus `4` divisors at coprime `K = 28+, 29+, 30-`).

---

## 3. Decisive Conclusion for Wave 57 Constraint `C5`

1. **Uniform `C5` (`[LEAN_CHECKED]` + `[COMPUTATIONAL_EVIDENCE]`): NOT RELAXED.** Any sign-symmetric $K \ge K_0$ cycle-finiteness engine that claims a uniform power-law lower bound $b(A) \ge |D|^c$ ($c > 0$) across all primitive critical-corridor words is **still unconditionally killed by `Test 25` and `Test 26`**, which live strictly at $S = \lceil K \log_2 3 \rceil$ ($S - \lceil K \log_2 3 \rceil = 0$) and symmetrically at $S = \lfloor K \log_2 3 \rfloor$.
2. **Refined `C5*` (`[CONJECTURAL / OPEN_GAP]`): Coprime `gcd(K, S) = 1` Remains Open.** All algebraic $b = |D|^{o(1)}$ countermodels rely on $\gcd(K, S) \ge r \to \infty$, first crossing $\delta_0$ only past $K \ge 1.09 \times 10^6$ ($S_-$) / $2.56 \times 10^7$ ($S_+$). Across all 58 exact critical cases through $K = 30$ (and the $K = 41^+$ benchmark), zero non-trivial cases fall below $\delta_0 = 0.050044$ (minimum `2.08× δ₀` globally, `4.37× δ₀` for coprime $K \in [19, 30]$).
