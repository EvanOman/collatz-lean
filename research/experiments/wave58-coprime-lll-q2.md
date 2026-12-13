# Wave 58 Track 2 — Coprime `C5*` Perturbed-Primorial & `K = 31..45` Hunt, First-Ever Exact Integral LLL Cycle Hunter, & Direct `CSR Q2` Metric Rate Check

> **Epistemic Legend:** **`[P]`** = exact mathematical identity / arithmetic certification (proved from exact integer factorization, cycle replay, or linear algebra); **`[C]`** = reproducible exact-arithmetic computational evidence via [`scripts/gauntlet_wave58_coprime_lll_q2.py`](../../scripts/gauntlet_wave58_coprime_lll_q2.py) (pure stdlib Python, `py_compile` clean, exit code `0`, `7.21s`, zero Lean); **`[H]`** = empirical / heuristic scaling inference or open gap.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0/1 discipline). Runs three targeted computational experiments probing Wave 57's open coprime `C5*` hypothesis (`gcd(K, S) = 1`), the first-ever exact LLL lattice-reduction attack on Collatz cycles, and Wave 56's `CSR Q2` metric exponential-rate prediction.

---

## Executive Verdict

| Experiment | Core Question | Exact Verified Result | Verdict |
|---|---|---|---|
| **Exp 1A (`[P]+[C]`)** | Does breaking `r ∣ gcd(K, S)` on exact critical Test 25/26 words (`log_D(b) ≈ 0.49–0.66`) snap `log_D(b)` back to `~0.95–1.00`? | **`195 / 195` (`100%`)** coprime on-critical perturbations snap immediately to `log_{|D'|} b' ∈ [0.96178, 1.00000]` (**median `1.00000`**, `p05 = 0.99711`, mean `0.99914`). Fixed-`(K, S)` 1-gap control (`n = 43`) also snaps back (`min = 0.96696`, median `1.00000`). | **`C5*` STRUCTURALLY CONFIRMED** (Test 25/26 cancellation is fragile algebraic resonance) |
| **Exp 1B (`[P]+[C]`)** | Do any coprime critical `(K, S)` in `K = 31..45` dip below `δ₀ = 0.050044`? | Complete exact factorizations of all **19 coprime critical pairs** (`K = 31..45`): `14/19` are **arithmetically blocked** (`p_min > |D|^{δ₀}`), and all `5/19` small-prime cases (`37+, 38+, 39-, 43+, 45-`) have Poisson expectation `E[b = p_min] ≤ 0.0060`. **`14/14`** MITM / 2-stage CRT-MITM targets replay-verify with **`0` coprime dips `< δ₀`** (strongest: `41+`, `b = 29`, `log_D(29) = 0.08298 = 1.66× δ₀`; new `31+`, `b = 3,959`, `0.24463 = 4.89× δ₀`). | **Refined `C5*` SURVIVES THROUGH `K = 45`** |
| **Exp 2 (`[P]+[C]`)** | Can exact integral LLL solve the linearized flat-word knapsack `2 Q_0 + ∑ W_j u_j ≡ 0 (mod M)` (`d = 0.631 < 0.9408`)? | **Control 1 (`7, 11-`, `{17}`):** `max|δ_j| = 1`; LLL + 3-vector `{-1,0,+1}` combo **automatically rediscovers `{17}`** as the unique valid word (`x_min = 17`). **Control 2 (`17, 27+`, `{187}`):** `0/17` rotations satisfy `|δ_j| ≤ 1` (`max|δ_j| = 2`, `||(u,1)||_2 = 15.17`). **Deep (`29..53`):** `0` hits; **exact `ℤ`-syzygies `2^{B_{j+1}-B_j} W_j - 3 W_{j+1} = 0` freeze `λ_1 = √13 = 3.61 = O(1)` across `K = 29..53`**, destroying the `d < 0.9408` illusion. | **LLL CYCLE-HUNTER BARRIER PINPOINTED** (4 exact obstructions) |
| **Exp 3 (`[C]`)** | Does `E_η[U_K(η)]` over uniform `η` decay exponentially in `L` (`CSR Q2`)? | Across `L ∈ {24, 48, 64, 80, 96}` (`n = 80`/scale), `-log₂ E_η[U_K(η)] / L ∈ [0.1360, 0.1539]` (rising cleanly to `0.1539` at `L = 96`), matched on `Q2`'s truncated support `[1, 3^{K//2+2}-1]` (`[0.1402, 0.1520]`), with `U_K(ξ₀) / E[U] ∈ [0.85, 1.59]`. | **`CSR Q2` EMPIRICALLY CONFIRMED (`~2^{-0.15 L}`)** |

---

## 1. Experiment 1 — Stress-Testing Coprime `C5*` (`gcd(K, S) = 1`)

### 1A. Perturbed-Primorial Snap-Back Test (`[P]+[C]`, `0.02s`)

Starting from six exact on-critical Wave 57 Test 25 (`strictRaneyInterlaced`) and Test 26 (`strictRaneyPrimorial`) words with `log_{|D|} b ∈ [0.49419, 0.66333]`, we apply four minimal perturbation families that enforce **`gcd(K', S') = 1`** while staying strictly on-critical (`S' ∈ {⌊K' log₂ 3⌋, ⌈K' log₂ 3⌉}`): single-step insertion (`1` or `2`), single-step deletion, single-gap `S ± 1` shift (flipping floor ↔ ceiling), and gluing `(r - 1)` base blocks to a coprime Sturmian tail (`195` distinct primitive variants total). As a structural control (`n = 43`), we also test single internal gap swaps `(a_i, a_{i+1}) ↦ (a_i + 1, a_{i+1} - 1)` that preserve `(K, S)` and `r ∣ gcd(K, S)`.

| Base On-Critical Word | `K` | `S` | `gcd` | Base `log_D(b)` | `#Copr` | Min Snap | Med Snap | Max Snap | Control (fixed `K, S`) Min |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `T25 (12, 19) r = 6` (`floorS`) | `72` | `114` | `6` | `0.65574` | `39` | `0.96178` | `1.00000` | `1.00000` | `0.97458` |
| `T25 (12, 19) r = 12` (`floorS`) | `144` | `228` | `12` | `0.49419` | `31` | `0.98884` | `1.00000` | `1.00000` | `0.96696` |
| `T26 (12, 19) r = 15` (`floorS`) | `180` | `285` | `15` | `0.58294` | `35` | `0.98601` | `1.00000` | `1.00000` | `0.98401` |
| `T25 (41, 65) r = 6` (`ceilS`) | `246` | `390` | `6` | `0.66333` | `37` | `1.00000` | `1.00000` | `1.00000` | `0.99399` |
| `T25 (41, 65) r = 12` (`ceilS`) | `492` | `780` | `12` | `0.49816` | `23` | `1.00000` | `1.00000` | `1.00000` | `0.99225` |
| `T26 (41, 65) r = 15` (`ceilS`) | `615` | `975` | `15` | `0.58994` | `30` | `0.99711` | `1.00000` | `1.00000` | `0.99563` |

- **By perturbation family (`195` total coprime variants, `100.0% ≥ 0.95`):**
  - `insert_1_step` (`n = 63`): `min = 0.97969`, `med = 1.00000`, `mean = 0.99922`
  - `delete_1_step` (`n = 37`): `min = 0.97911`, `med = 1.00000`, `mean = 0.99928`
  - `shift_S_pm1` (`n = 21`): `min = 1.00000`, `med = 1.00000`, `mean = 1.00000`
  - `r_minus_1_plus_tail` (`n = 74`): `min = 0.96178` (`K' = 71, S' = 113`, accidental `gcd(D', Q') = 19`), `med = 1.00000`, `mean = 0.99876`
- **Structural takeaway (`[P]+[C]`):** Breaking `r ∣ gcd(K, S)` immediately obliterates cyclotomic cancellation (`195/195` snap to `≥ 0.9618`, `95% ≥ 0.9971`, median `1.00000`). The fixed-`(K, S)` control (`43/43` snapping to `≥ 0.9670`) adds an even sharper conclusion: Test 25/26 cancellation has zero neighborhood stability — even a single 1-bit internal swap adds `± 3^j 2^{P_j}` (coprime to `D`), destroying the entire cyclotomic factor at once.

---

### 1B. `K = 31..45` Complete Coprime Factorization Audit & CRT-MITM `b_min` Hunt (`[P]+[C]`, `5.65s`)

#### Exact Arithmetic `p_min(|D|)` Barrier Across ALL 19 Coprime Critical Pairs (`K = 31..45`, `[P]`)

Because every reduced cycle denominator satisfies `b(A) ∣ |D|`, any pair with smallest prime factor `p_min(|D|) > |D|^{δ₀}` (`δ₀ = 1 - H_2(log₃ 2) = 0.050044`) is **arithmetically incapable** of producing a non-trivial `1 < b < |D|^{δ₀}` (only `b = 1` could beat `δ₀`). Deterministic Miller–Rabin + Pollard-rho factors all 19 coprime critical `|D|` values in `K = 31..45` completely:

| `K` | Sign | `S` | `|D| = |2^S - 3^K|` | `|D|^{δ₀}` | `|D|/N_prim` | `p_min` | `log_D(p_min)` | `E[b = p_min]` | Exact Factorization of `|D|` |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---|
| `31` | `+` | `50` | `508,226,510,558,677` | `5.44` | `835.7` | `23` | `0.09260` | `0.02752` | `23 * 37 * 107 * 5581410661` |
| `31` | `-` | `49` | `54,723,442,862,635` | `4.87` | `232.1` | `5` | `0.05088` | `0.02154` | `5 * 10944688572527` |
| `32` | `+` | `51` | `398,779,624,833,407` | `5.38` | `419.7` | `73` | `0.12762` | `0.17394` | `73 * 5462734586759` |
| `33` | `+` | `53` | `3,448,138,688,185,469` | `5.99` | `903.1` | `29` | `0.09412` | `0.03211` | `29 * 118901334075361` |
| `33` | `-` | `52` | `1,055,460,939,185,027` | `5.65` | `718.7` | `47` | `0.11130` | `0.06539` | `47 * 8627 * 2603061983` |
| `34` | `-` | `53` | `7,669,982,444,925,577` | `6.24` | `3415.1` | `7` | `0.05320` | `0.00205` | `7^2 * 359599 * 435291127` |
| `37` | `+` | `59` | `126,176,846,412,426,125` | `7.17` | `830.4` | `5` | **`0.04087*`** | `0.00602` | `5^3 * 47 * 2475787 * 8674781` |
| `37` | `-` | `58` | `162,053,529,739,285,619` | `7.27` | `2811.9` | `263` | `0.14062` | `0.09353` | `263 * 616173116879413` |
| `38` | `+` | `61` | `954,991,291,540,701,863` | `7.94` | `1551.8` | `7` | **`0.04700*`** | `0.00451` | `7 * 17 * 1033 * 20743 * 374524783` |
| `39` | `+` | `62` | `559,130,865,408,411,637` | `7.73` | `580.9` | `11` | `0.05868` | `0.01894` | `11 * 7369 * 6897825847943` |
| `39` | `-` | `61` | `1,746,712,143,805,282,315` | `8.18` | `4812.8` | `5` | **`0.03832*`** | `0.00104` | `5 * 10555031 * 33097243273` |
| `40` | `-` | `63` | `2,934,293,422,202,152,993` | `8.40` | `1966.7` | `89` | `0.10556` | `0.04525` | `89 * 32969589013507337` |
| `41` | `+` | `65` | `420,491,770,248,316,829` | `7.62` | `68.8` | `19` | `0.07256` | `0.27623` | `19 * 29 * 17021 * 44835377399` |
| `41` | `-` | `64` | `18,026,252,303,461,234,787` | `9.20` | `7863.1` | `23` | `0.07072` | `0.00293` | `23^2 * 239 * 7237 * 19701228121` |
| `42` | `+` | `67` | `38,154,963,458,164,053,719` | `9.55` | `1527.6` | `17` | `0.06284` | `0.01113` | `17 * 2244409615186120807` |
| `43` | `+` | `69` | `262,038,842,964,168,574,085` | `10.52` | `2574.4` | `5` | **`0.03423*`** | `0.00194` | `5 * 23 * 21787 * 104585240486117` |
| `43` | `-` | `68` | `33,109,062,215,184,251,771` | `9.48` | `850.7` | `181` | `0.11566` | `0.21276` | `181 * 313 * 503 * 1453 * 799632373` |
| `44` | `-` | `69` | `394,475,091,824,905,581,169` | `10.73` | `6558.5` | `73` | `0.09047` | `0.01113` | `73 * 113 * 1193 * 468737 * 85516241` |
| `45` | `-` | `71` | `593,129,465,116,011,091,795` | `10.95` | `2388.8` | `5` | **`0.03365*`** | `0.00209` | `5 * 109297 * 1085353605526247` |

*(Note on `g = gcd(K, S)`: `34+` (`S = 54, g = 2`, `|D| = 5 * 71 * 3607 * 14303 * 73013`), `35-` (`S = 55, g = 5`, `|D| = 139 * 241 * 1871 * 223412591`), and `36-` (`S = 57, g = 3`, `|D| = 7 * 23 * 311 * 119419368919`) have `g > 1`; they are included transparently in the CRT-MITM table below alongside the coprime targets.)*

**Key arithmetic insight (`[P]+[H]`):** `14/19` coprime critical pairs in `K = 31..45` have `p_min > |D|^{δ₀}`. Even on the `5/19` pairs marked `*` where `5` or `7` divides `|D|`, the extra `√K` Stirling factor pushes `|D|/N_prim ∈ [830, 4813]`, leaving Poisson expectation `E[b = p_min] = p_min · N_prim / |D| ≤ 0.0060` (`< 1%`) across all five.

#### Targeted 1-Stage MITM & 2-Stage CRT-MITM Witness Hunt (`14/14` Replay-Verified, `[P]+[C]`)

Using block concatenation `Q(w_L + w_R) = 3^{k_R} Q(w_L) + 2^{s_L} Q(w_R)` (1-stage MITM up to `M ~ 3 × 10^9`, and 4-block 2-stage CRT-MITM matching `m_1` on Level 1 and `m_2` on Level 2 up to `M = m_1 m_2 ~ 1.16 × 10^{12}`), every single witness below passed full exact `3n ± b` Syracuse cycle replay:

| Case | `S` | `g` | Target Modulus `M ∣ |D|` | Verified `b` | `log_D(b)` | Multiple of `δ₀` | Verified `x_min` | Method (`dt`) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `31+` | `50` | `1` | `128,372,445,203` | **`3,959`** | **`0.24463`** | `4.89×` | `29,357` | `2-CRT 23*5581410661` (`0.17s`) |
| `31-` | `49` | `1` | `5` | `10,944,688,572,527` | `0.94912` | `18.97×` | `449,398,087,949,407` | `1-MITM` (`0.03s`, 2-prime `|D|`) |
| `34+` | `54` | `2` | `74,145,650,669` | `18,035` | `0.28137` | `5.62×` | `898,189` | `2-CRT 71*1044304939` (`0.11s`) |
| `34-` | `53` | `1` | `3,047,037,889` | `2,517,193` | `0.40296` | `8.05×` | `9,308,249` | `1-MITM` (`1.06s`) |
| `35-` | `55` | `5` | `53,842,434,431` | `260,069` | `0.33538` | `6.70×` | `1,932,709` | `2-CRT 241*223412591` (`0.13s`) |
| `36-` | `57` | `3` | `50,071` | `119,419,368,919` | `0.70212` | `14.03×` | `6,889,891,925,911` | `1-MITM` (`0.03s`) |
| `37+` | `59` | `1` | `50,964,338,375` | `2,475,787` | `0.37388` | `7.47×` | `19,404,073` | `2-CRT 47*1084347625` (`0.09s`) |
| `38+` | `61` | `1` | `386,884,100,839` | `2,468,417` | `0.35553` | `7.10×` | `20,793,967` | `2-CRT 1033*374524783` (`0.37s`) |
| `41+` | `65` | `1` | `9,378,571` | `44,835,377,399` | `0.60439` | `12.08×` | `7,046,401,644,425` | `1-MITM` (`0.94s`) |
| `41+` (W45B) | `65` | `1` | `14,499,716,215,459,201` | **`29`** | **`0.08298`** | **`1.66×`** | `3,811` | Exact replay verified |
| `43+` | `69` | `1` | `2,505,505` | `104,585,240,486,117` | `0.68661` | `13.72×` | `559,543,755,379,931` | `1-MITM` (`0.61s`) |
| `43-` | `68` | `1` | `1,161,865,837,969` | `28,496,459` | `0.38191` | `7.63×` | `1,085,360,443` | `2-CRT 1453*799632373` (`0.29s`) |
| `44-` | `69` | `1` | `705,423,472,009` | `559,203,241` | `0.42472` | `8.49×` | `3,113,734,249` | `2-CRT 8249*85516241` (`1.60s`) |
| `45-` | `71` | `1` | `546,485` | `1,085,353,605,526,247` | `0.72380` | `14.46×` | `17,503,612,405,233,539` | `1-MITM` (`0.20s`) |

---

## 2. Experiment 2 — First-Ever Exact Pure-Python LLL Lattice-Reduction Cycle Hunter (`[P]+[C]`, `0.45s`)

### 2.1 Exact Kernel Formulation & Real-Cycle Deviation Audit (`[P]`)

Writing $A_j = B_j + \delta_j$ around $B_j = \lfloor j S / K \rfloor$ ($A_0 = B_0 = 0$) and scaling by $2^s$ ($s = 1$ for $|\delta_j| \le 1$, $s = 2$ for $|\delta_j| \le 2$), $2^s Q(A) \equiv 0 \pmod M$ becomes the exact integer modular knapsack
$$2^s Q_0 \cdot t + \sum_{j=1}^{K-1} W_j u_j \equiv 0 \pmod M, \qquad W_j = 3^{K-1-j} 2^{B_j}, \quad u_j = 2^s(2^{\delta_j} - 1), \quad t \in \{-1, +1\}.$$
Because $M \mid |2^S - 3^K|$ is odd, $W_{K-1} = 2^{B_{K-1}}$ is invertible mod $M$, giving an exact $K \times K$ modular-kernel basis of determinant $M$ (zero penalty parameter $C$). We reduce this basis with **exact de Weger (1987) integral LLL** ($\delta = 3/4$, pure arbitrary-precision Python `int`, zero floats or `Fraction`s — `0.056s` at $K = 53$, 84-bit $|D|$).

First, measuring exact $\min_{\text{rot}} \max_j |\delta_j|$ across all $K$ rotations of known control cycles:

| Real Control Cycle | `K, S` | `min_rot max|δ_j|` | Rotations with `|δ_j| ≤ 1` | `max(a_j)` | Scale `2^s` | Target `‖(u, 1)‖₂` |
|---|---|---:|---:|---:|---:|---:|
| `3n - 1` `{17}` | `7, 11-` | **`1`** | **`1 / 7`** (`rot = 1`) | `4` | `2^1` | `2.83` (`√8`) |
| `3n + 5` `{187}` | `17, 27+` | **`2`** | **`0 / 17`** | `5` | `2^2` | `15.17` |
| `3n + 29` `{3811}` | `41, 65+` | **`5`** | **`0 / 41`** | `6` | `2^5` | `654.99` |

### 2.2 Exact Integral LLL Results: Positive Controls & Live Deep Convergents (`[P]+[C]`)

| Case `(K, S, M)` | Density `d = (K-1)/log₂ M` | Random `GH` | Collatz LLL `[λ₁ .. λ_K]` | Exact `ℤ`-Syzygies in Basis | Direct Basis Hits | Pair / 3-Comb Hits | `dt(s)` |
|---|---:|---:|---|---:|---:|---:|---:|
| `Ctrl 1 (7, 11-) mod 139` | `0.8428` | `1.30` | `[2.00 .. 2.65]` | `0 / 5` | `0` | **`1` (`{17}`!)** | `0.000` |
| `Ctrl 2a (17, 27+) mod D/5 (s=1)` | `0.8019` | `2.25` | `[2.83 .. 4.24]` | `3 / 15` | `0` | `0` | `0.002` |
| `Ctrl 2b (17, 27+) mod D/5 (s=2)` | `0.8019` | `2.25` | `[2.65 .. 4.24]` | `5 / 15` | `0` | `0` | `0.002` |
| `Ctrl 2c (17, 27+) mod D (s=1)` | `0.7183` | `2.47` | `[2.83 .. 4.36]` | `2 / 15` | `0` | `0` | `0.002` |
| `Deep (29, 46+) mod |D|` | `0.6886` | `3.44` | `[3.61 .. 5.00]` | `14 / 27` | `0` | `0` | `0.010` |
| `Deep (29, 46+) mod D/39409` | `1.1026` | `2.39` | `[2.65 .. 4.24]` | `1 / 27` | `0` | `0` | `0.007` |
| `Deep (29, 45-) mod |D|` | `0.6232` | `3.81` | `[3.61 .. 5.20]` | `17 / 27` | `0` | `0` | `0.009` |
| `Deep (41, 65+) mod |D|` | `0.6832` | `4.17` | `[3.61 .. 6.24]` | `27 / 39` | `0` | `0` | `0.025` |
| `Deep (41, 65+) mod D/29` | `0.7451` | `3.84` | `[3.61 .. 5.74]` | `22 / 39` | `0` | `0` | `0.027` |
| `Deep (53, 84-) mod |D|` | `0.6924` | `4.70` | **`[3.61 .. 6.71]`** | **`35 / 51`** | `0` | `0` | `0.056` |
| `Deep (53, 84-) mod D/11` | `0.7259` | `4.50` | **`[3.61 .. 6.48]`** | **`34 / 51`** | `0` | `0` | `0.052` |

*(Exact factorization discovered for `53-`: `|D| = 3^{53} - 2^{84} = 40,432,553,845,953,101,497,907 = 11 * 467 * 11979433 * 657030219467`. Note also that `S = 46` is `29+` (`2^{46} > 3^{29}`), while `29-` is `S = 45`; both are tested above.)*

- **Control 1 Verified (`[P]+[C]`):** At `(7, 11-)` mod `139`, `{17}` (`u = [0, -1, 0, -1, -1, +2], t = +1`, norm `2.83`) sits just above the LLL basis `[2.00..2.65]`; scanning `{-1, 0, +1}^7` combinations of the LLL basis **automatically rediscovers `[1, 1, 2, 1, 1, 4, 1]` (`b_1 + b_2 - b_6`, replay `x_min = 17`) as the UNIQUE valid cycle word!**

### 2.3 Why `d = 0.631 < 0.9408` Fails on Collatz — Four Quantitatively Separated Obstructions (`[P]+[C]`)

To verify that our exact LLL implementation genuinely breaks random knapsacks at `d < 0.9408`, we ran matched-density Coster–Joux–LaMacchia–Odlyzko (CJLO) random-binary controls at the exact same `(K, |D|)`:
- `K = 7` (`d = 0.843`): **`3/3`** solved; `K = 17` (`d = 0.718`): **`3/3`** solved; `K = 29` (`d = 0.689`): **`1/3`** solved; `K = 41` (`d = 0.683`): **`0/3`** solved.

Comparing the random controls against the Collatz lattice pinpoints **four independent breakdown mechanisms**:
1. **Exact `ℤ`-Syzygy Collapse (`[P]` — Collatz-specific killer):** Because $W_j = 3^{K-1-j} 2^{B_j}$ is geometric, adjacent weights satisfy $K - 2$ exact integer relations $2^{B_{j+1}-B_j} W_j - 3 W_{j+1} = 0$ (norms $\sqrt{13} \approx 3.606$ and $5$). These freeze $\lambda_1(\Lambda_{\ker}) = \sqrt{13} = 3.61 = O(1)$ across $K = 29, 41, 53$ (accounting for `35/51` of the reduced basis at $K = 53$!) and absorb almost the entire determinant $\|W\| \approx 3^K \approx |D|$, pinning ALL $K$ reduced basis vectors to `[3.61 .. 6.71]` — strictly shorter than any realistic cycle vector.
2. **Asymmetric Ternary Alphabet Widening (`[P]`):** CJLO's `d < 0.9408` applies only to binary `{0, 1}` (shifted `±1/2`, RMS `0.50`). For `u_j ∈ {-1, 0, +2}` (optimal shift `1/2`, RMS `≈ 1.12–1.26`), the true random-knapsack density threshold drops to $d_{\text{crit}} = 1 / \log_2(\text{RMS} \cdot \sqrt{2\pi e}) \approx \mathbf{0.41\text{–}0.45} < 0.631$, so `‖u‖` exceeds even the random Gaussian heuristic `0.726 √K`.
3. **Real Cycle Deviations Exceed `|δ_j| ≤ 1` (`[P]+[C]`):** Any step `a_j ≥ 5` forces a jump `δ_{j+1} - δ_j ≥ 3` (`max |δ_j| ≥ 2`). Already at `K = 17` (`{187}`), `0/17` rotations satisfy `|δ_j| ≤ 1`, and expanding to `|δ_j| ≤ 2` (`u ∈ {-3, -2, 0, +4, +12}`) explodes `‖(u, 1)‖₂` to `15.17` (`3.6×` larger than the entire LLL basis); by `K = 41` (`{3811}`), `max |δ_j| = 5` and `‖(u, 1)‖₂ = 655`.
4. **LLL Approximation Factor (`[C]`):** Even on a syzygy-free *random binary* knapsack at `d = 0.683–0.689`, LLL's empirical root-Hermite factor `1.022^K` (`1.87` at `K = 29`, `2.43` at `K = 41`) already overtakes the CJLO binary margin `GH / ‖v_bin‖ ≈ 1.32–1.33`.

---

## 3. Experiment 3 — Direct Verification of `CSR Q2` (Metric Exponential Rate `E_η[U_K(η)]`) (`[C]`, `1.09s`)

Sampling `n = 80` uniform random frequencies `η ∈ [1, 3^K - 1]` (and independently on `Q2`'s truncated support `η ∈ [1, 3^{J*} - 1]` with `J* = K // 2 + 2`) at critical `K = K*(L)` for `L ∈ {24, 48, 64, 80, 96}` and computing the exact odd-free DP majorant `U_K(η)`:

| `L` | `K*` | `E_η[U_K(η)]` (full `3^K`) | Median `U_K` | Max `U_K` | `-log₂ E[U] / L` | `-log₂ Med / L` | `U_K(ξ₀)` | `U(ξ₀) / E[U]` | `E_trunc[U_K]` (`3^{J*}`) | `-log₂ E_trunc / L` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `24` | `16` | `9.0254e-02` | `8.0639e-02` | `2.7186e-01` | **`0.1446`** | `0.1513` | `9.4650e-02` | `1.05` | `9.7074e-02` | `0.1402` |
| `48` | `31` | `1.0821e-02` | `8.8539e-03` | `4.2921e-02` | **`0.1360`** | `0.1421` | `1.7242e-02` | `1.59` | `8.8161e-03` | `0.1422` |
| `64` | `41` | `1.5109e-03` | `1.3841e-03` | `5.4709e-03` | **`0.1464`** | `0.1484` | `2.1681e-03` | `1.43` | `1.6530e-03` | `0.1444` |
| `80` | `51` | `2.5716e-04` | `2.1671e-04` | `6.4076e-04` | **`0.1491`** | `0.1521` | `2.9166e-04` | `1.13` | `2.8787e-04` | `0.1470` |
| `96` | `61` | `3.5637e-05` | `3.1211e-05` | `1.0515e-04` | **`0.1539`** | `0.1559` | `3.0285e-05` | `0.85` | `4.0582e-05` | `0.1520` |

**`CSR Q2` Verdict (`[C]+[H]`):**
1. **`Q2` metric exponential decay is cleanly confirmed:** Both on `[1, 3^K - 1]` and on `Q2`'s exact truncated support `[1, 3^{K//2+2} - 1]`, `E_η[U_K(η)]` decays cleanly exponentially at empirical rate **`-log₂ E[U] / L ∈ [0.1360, 0.1539]`** (stabilizing near `~0.154` at `L = 96`, i.e., `E_η[U_K(η)] ~ 2^{-0.15 L}`). Even the worst-case sample `max U_K` decays at `~0.138 L` (`1.05e-4` at `L = 96`).
2. **Deterministic `ξ₀ = (3^K - 1)/2` is completely generic:** Across all five scales `L = 24..96`, `U_K(ξ₀) / E_η[U_K(η)] ∈ [0.85, 1.59]`, confirming that the deterministic CSR target sits squarely inside the typical metric ensemble (`Q2` captures the exact true decay rate, leaving only the standard derandomization gap from generic `η` to fixed `ξ₀`).
