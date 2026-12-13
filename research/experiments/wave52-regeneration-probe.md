# Wave 52 Track 2 — Gate-0 Seal of Disproof Mechanism `M6`: `2`-Adic Regeneration Budget (Rank `≤ 4`), Aperiodic Complexity & Shadowing Lifetime

> **Epistemic Legend:** **`[P]`** = elementary algebraic / `2`-adic proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` (exact integer Collatz orbits, exact `v_2`, exact LZ76, exact bit-packed autocorrelation) reproducible via [`scripts/gauntlet_wave52_regeneration_probe.py`](../../scripts/gauntlet_wave52_regeneration_probe.py) (pure stdlib Python, exit code `0`, `11.97s`); **`[H]`** = heuristic / higher-rank extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Gate-0 fast-kill discipline). Resolves the sole residual disproof probe from [`research/autopsies/wave51-continents-6-to-9-and-disproof-anatomy.md`](../autopsies/wave51-continents-6-to-9-and-disproof-anatomy.md) §4 (`M6`: `2`-adic regeneration conspiracy past Pass 1).

---

## Executive Verdict: **`SEAL M6` (Recommended Elimination Filter `Test 43` — `0 / 5,100` Anomalies)**

Disproof mechanism **`M6`** (linear-rate periodic or low-complexity aperiodic regeneration of rising parity runs past Pass 1 `i ≥ L` across low-complexity algebraic seed families) is **cleanly sealed** across all three pre-registered probes:

| Probe | Target Mechanism & Scope | Exact Result | Verdict |
|---|---|---|---|
| **Stage 0** | Self-checks & positive controls (`skip = 0` on `2^{200}-1`, `3n+1` & `3n-1` rational-cycle truncations, unfiltered `3n-1` cycle `5`) | `7/7` positive controls fire at `R = 200` (and `500` on cycle `5`); detector matches naive `O(pN)` reference on `60/60` vectors `[C]` | **`PASS`** |
| **Probe R1** | Rising periodic parity runs `R(w)` (`p ≤ 16`, `3^o > 2^p ⇔ o/p ≥ 0.631`) past Pass 1 (`[L, 4L)` & `[L, 6L)`) on **`5,100`** Rank `≤ 2, 3, 4` algebraic seeds (`L = 64..512`) | **`0 / 5,100`** hits at alarm `R ≥ 40`; global structured `max R_full = 32` (`<` matched random `max R_full = 35`); passes `2..6` (`L = 256`): `max = 31` vs random `33` `[C]` | **`M6 SEALED`** |
| **Probe R2** | Aperiodic / Sturmian / low-complexity regeneration (`LZ76`, `zlib`, `max_{1≤τ≤L} |Corr|`, odd density, `σ_post`, normalized glide) on deduplicated `T^L(x)` at `L ∈ {128, 256, 400}` | Every structured family sits inside `z ∈ [-2.00, +1.68]` of matched random (`min LZ76 ≥ 0.9984`, `odd ∈ [0.4999, 0.5077]`, `glide ∈ [4.724, 4.866]` vs theory `4.819`); positive control **Sparse Test 28b** triggers **`z_LZ = -24.3σ` to `-51.8σ`** and **`z_Corr = +21.2σ` to `+64.9σ`** `[C]` | **`M6 SEALED`** |
| **Probe R3** | Exact `2`-adic shadowing supply bound `v_2(c·3^n - r) ≤ ⌊log₂ N⌋ + 2` (`n ≠ n*`) & periodic-block transition-zone growth rate `Z(t)/o_t` | `0 / 269` second-best LTE violations (`n ≤ 2048`, exact equality on all `12/12` powers of two for `c=r=1`); `Z(L)/o_L ∈ [1.5767, 1.5880]` (`→ log₂ 3 = 1.5850`), `Z(L)/L ∈ [1.055, 1.585] > 1`; two-zone intact width obeys `L_2 - o_t log₂ 3` to `≤ 1.1` bits `[P]+[C]` | **`CONFIRMED`** |

**Conclusion (`[P]+[C]+[H]`):** All six structural disproof mechanisms `M1–M6` identified in Wave 51 are now closed (`M1–M5` rigorously in Wave 51; `M6` sealed up to Rank `≤ 4` periodic and aperiodic regeneration in Wave 52). Known `2`-adic supply produces at most `O(log n)` accidental alignment per algebraic term (`R3a`), while every odd step grows the scrambled transition zone by `log₂ 3 ≈ 1.585` bits — strictly consuming `> 1:1` of any rising periodic supply (`R3b`).

---

## 0. Stage 0 — Exact Self-Checks & Positive Controls (`[P]`/`[C]`)

All pre-registered calibration assertions pass before running Probes R1–R3:
1. **Exact rising threshold equivalence (`[P]`/`[C]`):** For all `1 ≤ p ≤ 16`, the exact integer condition `3^o > 2^p` (`o > p log₃ 2`) equals `⌈0.631 p⌉` identically: `o_min[1..16] = [1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11]`.
2. **Detector & metric cross-checks (`[C]`):** The bit-tricked `R(w)` scanner (`R_full` requiring `r ≥ 2p`, `R_ext` requiring `r ≥ p + 1`, and matched excess `M_exc = r - p`; note `R_full ≡ R_ext` identically for all `r ≥ 32`) matches the naive `O(p N)` reference on `60/60` test vectors. Exact bit-packed Pearson autocorrelation matches naive float calculation to `< 10^{-12}` on `15/15` vectors. Exact LZ76 normalized complexity gives `0.0823` on `(110)^{100}` vs `1.1520` on random length `300`.
3. **Positive controls (`skip = 0` fires at full Pass 1 length; `skip = L` collapses immediately to noise):**

| Positive Control Seed | Map | `skip = 0` `R_full` (`p`) | `skip = L` `R_full` (`p`) | Status |
|---|---|---:|---:|---|
| `2^{200} - 1` | `3n + 1` | **`200`** (`p = 1`) | `15` (`p = 6`) | **`PASS`** |
| `(-Q/D) mod 2^{200}`, `w = 110` | `3n + 1` | **`200`** (`p = 3`) | `13` (`p = 3`) | **`PASS`** |
| `(-Q/D) mod 2^{200}`, `w = 11101` | `3n + 1` | **`200`** (`p = 5`) | `18` (`p = 9`) | **`PASS`** |
| `(-Q/D) mod 2^{200}`, `w = 11110111000` | `3n + 1` | **`200`** (`p = 11`) | `12` (`p = 5`) | **`PASS`** |
| `5 + 2^{200}` (cycle `5`, `w = 110`) | `3n - 1` | **`200`** (`p = 3`) | `13` (`p = 5`) | **`PASS`** |
| `17 + 2^{200}` (cycle `17`, `w = 11110111000`) | `3n - 1` | **`200`** (`p = 11`) | `18` (`p = 7`) | **`PASS`** |
| Real cycle `5` (unfiltered, `skip = 100`) | `3n - 1` | **`500`** (`p = 3`) | **`500`** (`p = 3`) | **`PASS`** |

---

## 1. Probe R1 — Exact `M6` Periodic Regeneration Budget (`p ≤ 16`, Rank `≤ 2, 3, 4`) (`[C]`)

We evaluated **`5,100`** deep odd `3n + 1` algebraic seeds (exact bit-length `L ∈ {64, 128, 256, 400, 512}`, `1,700` per rank class) plus **`1,700`** matched-size random odd seeds across passes `2..4` (`i ∈ [L, 4L)`, stopping before the trivial cycle `x ≤ 4`):
- **Rank `≤ 2` (`1,700`):** `(c_1 · 2^a · 3^b + c_2) / c_3` with `c_3 ∈ {1, 3, 5, 7, 9, 15, 17, 31, 63, 127, 255, 4095}` (`c_3 ∣ 2^π - 1`, `π ≤ 12`), Mersenne/ternary shifts, and `25` primitive rising rational-cycle `2`-adic truncations (`p ≤ 12`).
- **Rank `3` (`1,700`):** `(c_1 · 2^a · 3^b + c_2 · 2^c · 3^d + c_4) / c_3` across comparable and hierarchical scales, explicitly including scaled/shifted `log₂ 3` near-convergents `2^S ± 3^K` (`(K, S) ∈ {(1,2), (2,3), (5,8), (12,19), (41,65), (53,84), (306,485)}` and multiples).
- **Rank `4` (`1,700`):** 4-term `{2, 3}`-S-unit sums (`50%`) plus planted rational-cycle superpositions `(α_1 (-Q_1/D_1) + α_2 (-Q_2/D_2)) mod 2^L` and shifted superpositions `2^m (-Q_1/D_1) + (-Q_2/D_2)` / `3^m (-Q_1/D_1) + (-Q_2/D_2)` (`50%`).

| `L` | Family | `N` | Alive `@4L` | Mean `R_full` | P95 `R_full` | Max `R_full` | Max `R_ext` | Max `M_exc` | Guide `log₂(48L)+8` | Hits `≥ 40` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `64` | `Rank<=2` / `Rank3` / `Rank4` | `400` ea | `288 / 319 / 327` | `12.02 / 12.60 / 12.41` | `18 / 19 / 19` | `20 / 24 / 24` | `29 / 29 / 29` | `13 / 15 / 16` | `19.6` | **`0`** |
| `64` | `Random_3n+1` | `400` | `324` | `12.53` | `19` | `26` | `27` | `14` | `19.6` | `0` |
| `128` | `Rank<=2` / `Rank3` / `Rank4` | `400` ea | `331 / 348 / 366` | `14.26 / 14.34 / 14.45` | `19 / 22 / 22` | `24 / 28 / 29` | `27 / 29 / 30` | `17 / 17 / 18` | `20.6` | **`0`** |
| `128` | `Random_3n+1` | `400` | `353` | `14.49` | `21` | `25` | `29` | `16` | `20.6` | `0` |
| `256` | `Rank<=2` / `Rank3` / `Rank4` | `400` ea | `351 / 382 / 387` | `16.46 / 16.23 / 16.38` | `24 / 23 / 22` | `26 / 28 / 31` | `30 / 29 / 31` | `18 / 18 / 18` | `21.6` | **`0`** |
| `256` | `Random_3n+1` | `400` | `379` | `16.78` | `24` | `33` | `33` | `20` | `21.6` | `0` |
| `400` | `Rank<=2` / `Rank3` / `Rank4` | `400` ea | `353 / 397 / 391` | `18.68 / 18.05 / 17.84` | `28 / 25 / 24` | `31 / 32 / 32` | `31 / 32 / 32` | `17 / 18 / 21` | `22.2` | **`0`** |
| `400` | `Random_3n+1` | `400` | `392` | `18.09` | `24` | `35` | `35` | `21` | `22.2` | `0` |
| `512` | `Rank<=2` / `Rank3` / `Rank4` | `100` ea | `100 / 99 / 100` | `19.40 / 18.60 / 19.26` | `28 / 25 / 29` | `31 / 28 / 31` | `31 / 29 / 31` | `17 / 17 / 20` | `22.6` | **`0`** |
| `512` | `Random_3n+1` | `100` | `98` | `18.50` | `24` | `27` | `28` | `19` | `22.6` | `0` |

- **Deep Passes `2..6` check (`[L, 6L)` at `L = 256`, `400` seeds/family):** `Rank ≤ 2` (`mean 17.23, max 29`), `Rank 3` (`16.93, max 28`), `Rank 4` (`17.01, max 31`) vs `Random_3n+1` (`17.20, max 33`) — **`0` hits `≥ 40`**.
- **Global worst structured witness across all `5,100` seeds:** `R_full = R_ext = 32` (`Rank 3`, `L = 400`, `2 · 3^{145} · |2^{168} + 3^{106}| - 1`, `p = 14`), strictly below the matched random maximum `35`. Mean `R_full` grows strictly logarithmically (`~ +2.1` bits per doubling of `L`, matching `O(log L)` extreme-value scaling).

### Negative & Divergent Control Taxonomy (`L = 256`, `[256, 1024)`, `N = 300` mixed seeds/control) (`[C]`)

| Control Map | Alive `@4L` | Mean `R` | Max `R` | `≥ 40` | Odd Dens | `LZ76` | `zlib` | `max\|Corr\|` | Divergence Mechanism Diagnosed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `3n - 1` (excl. cycles `1, 5, 17`) | `284/300` | `16.48` | `30` | `0` | `0.5014` | `1.0711` | `0.2192` | `0.1224` | Identical to `3n + 1` before attractor entry |
| `3n + 5` (excl. `x ≤ 5000`) | `202/300` | `16.49` | `30` | `0` | `0.5044` | `1.0712` | `0.2189` | `0.1220` | Identical to `3n + 1` before attractor entry |
| **`5n + 1` (divergent)** | **`300/300`** | `16.22` | `30` | `0` | `0.5000` | `1.0675` | `0.2188` | `0.1232` | **No periodic spikes** (`R_{5n+1}` mean `20.0`, max `34`); escapes purely via `0.50 > log₅ 2 = 0.431` |
| **Myopic `m = 4` steered (`d ∈ {1, 7}`)** | **`300/300`** | `24.12` | `39` | `0` | **`0.6666`** | `0.9386` | `0.2009` | `0.1382` | **No periodic lock**; escapes via valuation cap `v_2 ≤ 3` (`odd = 2/3 > log₃ 2`, entropy `h_2(2/3) = 0.918`) |
| **Sparse Test 28b (`H = 84b` ray)** | **`1/1` (ray)** | **`229`** (`p=3`) | **`229`** | **`1`** | **`0.6680`** | **`0.2122`** | **`0.0573`** | **`0.8821`** | **Aperiodic/Sturmian orbitwise steering** — lights up ALL detectors (`-39.9σ` LZ76, `+46.2σ` Corr) |

This sharply settles the `5n + 1` / steered-map diagnostic: `5n + 1` diverges with random `0.50` parity and zero regeneration; myopic `m = 4` diverges via elevated i.i.d.-like odd density `2/3` without periodic lock; and Sparse Test 28b diverges via deterministic Sturmian steering that explodes both `R` and all Probe R2 metrics. Real `3n + 1` displays **none** of these signatures.

---

## 2. Probe R2 — Non-Periodic Structured Regeneration & Continuation Survival (`[C]`)

To rule out **aperiodic** low-complexity regeneration (Sturmian, quasi-periodic, or hidden periods up to lag `L`), we measured exact `LZ76`, `zlib` (level 9 on ASCII bitstrings to preserve non-byte-aligned periods), exact all-lag `max_{1≤τ≤L} |Corr(w_i, w_{i+τ})|`, continuation odd density `mean(w[L:4L])`, post-Pass-1 stopping time `σ_post(x) = σ(T^L(x))`, and normalized post-Pass-1 total glide `τ_1(T^L(x)) / bitlen(T^L(x))` (theoretical random mean `(-1/2 log₂(3/4))^{-1} = 4.819`).

**Methodological control (Pass-1 coalescence deduplication):** Small-offset algebraic siblings such as `2^a M + c_4` (`c_4 ∈ {+1, +3, +5, +7}`) can coalesce synchronously inside Pass 1 to the **exact same** post-Pass-1 integer `T^L(x)`. Without deduplication, such duplicate `T^L(x)` states artificially inflate two-sample z-scores (`~ -3.1σ` pseudo-replication artifact). Probe R2 therefore deduplicates on exact `T^L(x)` (reporting exact unique counts `uniq`) and restricts `w[L:4L]` compression/correlation strictly to trajectories alive through `4L` (`x > 4`, eliminating trivial `1→2→1` tail contamination). A separate height-matched random control (`L_init = 320`, `400/400` alive, window `768`) confirms zero post-Pass-1 height bias (`LZ76 = 1.0715`, `zlib = 0.2192`, `max|Corr| = 0.1229`, `odd = 0.4996`).

| `L` (`3L`) | Family | `uniq` / Alive | `LZ76` (`z`) | `min LZ` | `zlib` | `max\|Corr\|` (`z`) | Extreme `\|C\|` | Odd Mean (`max`) | `P(σ_post>20)` (`MW_σ`) | Glide (`z` / `MW`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `128` (`384`) | `Rank<=2` | `370` / `306` | `1.0943` (`-1.25`) | `1.0061` | `0.2576` | `0.1632` (`+1.08`) | `0.2459` | `0.5027` (`0.5755`) | `0.014` (`-1.00`) | `4.724` (`-0.75 / -0.34`) |
| `128` (`384`) | `Rank3` | `387` / `338` | `1.0975` (`+0.09`) | `1.0061` | `0.2577` | `0.1591` (`-1.17`) | `0.2509` | `0.5042` (`0.5703`) | `0.023` (`-1.48`) | `4.767` (`-0.02 / +0.05`) |
| `128` (`384`) | `Rank4` | `400` / `366` | `1.0960` (`-0.53`) | `1.0061` | `0.2581` | `0.1609` (`-0.18`) | `0.2522` | `0.5077` (`0.5755`) | `0.037` (`+0.48`) | `4.866` (`+1.68 / +1.48`) |
| `128` (`384`) | `Random_3n+1` | `400` / `353` | `1.0973` (`0.00`) | `1.0061` | `0.2580` | `0.1612` (`0.00`) | `0.2413` | `0.5046` (`0.5651`) | `0.030` (`0.00`) | `4.768` (`0.00 / 0.00`) |
| `128` (`384`) | **Sparse 28b\*** | `1` (ray) | **`0.3354` (`-24.3σ`)** | `0.3354` | **`0.0990`** | **`0.6685` (`+21.2σ`)** | `0.6685` | **`0.6901`** | *(escapes)* | *(diverges)* |
| `256` (`768`) | `Rank<=2` | `380` / `333` | `1.0693` (`-0.68`) | `1.0109` | `0.2189` | `0.1204` (`-2.00`) | `0.1820` | `0.5024` (`0.5443`) | `0.039` (`-1.72`) | `4.805` (`-0.22 / +0.72`) |
| `256` (`768`) | `Rank3` | `377` / `359` | `1.0699` (`-0.31`) | `0.9984` | `0.2191` | `0.1209` (`-1.60`) | `0.2100` | `0.5021` (`0.5547`) | `0.021` (`-1.11`) | `4.819` (`+0.11 / +0.40`) |
| `256` (`768`) | `Rank4` | `400` / `387` | `1.0717` (`+0.84`) | `1.0109` | `0.2188` | `0.1222` (`-0.54`) | `0.1812` | `0.5020` (`0.5612`) | `0.013` (`-2.71`) | `4.855` (`+0.95 / +0.84`) |
| `256` (`768`) | `Random_3n+1` | `400` / `379` | `1.0704` (`0.00`) | `0.9735` | `0.2190` | `0.1229` (`0.00`) | `0.1813` | `0.5018` (`0.5599`) | `0.040` (`0.00`) | `4.814` (`0.00 / 0.00`) |
| `256` (`768`) | **Sparse 28b\*** | `1` (ray) | **`0.2122` (`-39.9σ`)** | `0.2122` | **`0.0573`** | **`0.8821` (`+46.2σ`)** | `0.8821` | **`0.6680`** | *(escapes)* | *(diverges)* |
| `400` (`1200`) | `Rank<=2` | `376` / `331` | `1.0588` (`-0.36`) | `1.0144` | `0.2037` | `0.1022` (`+0.39`) | `0.1523` | `0.5000` (`0.5392`) | `0.029` (`-1.15`) | `4.788` (`-0.93 / -0.85`) |
| `400` (`1200`) | `Rank3` | `386` / `383` | `1.0574` (`-1.58`) | `1.0144` | `0.2037` | `0.1023` (`+0.56`) | `0.1524` | `0.4999` (`0.5367`) | `0.021` (`-0.99`) | `4.807` (`-0.41 / -0.38`) |
| `400` (`1200`) | `Rank4` | `400` / `391` | `1.0580` (`-1.06`) | `1.0058` | `0.2038` | `0.1026` (`+0.89`) | `0.1390` | `0.5009` (`0.5425`) | `0.022` (`+0.57`) | `4.791` (`-0.89 / -0.88`) |
| `400` (`1200`) | `Random_3n+1` | `400` / `392` | `1.0593` (`0.00`) | `1.0144` | `0.2038` | `0.1018` (`0.00`) | `0.1454` | `0.5010` (`0.5458`) | `0.030` (`0.00`) | `4.820` (`0.00 / 0.00`) |
| `400` (`1200`) | **Sparse 28b\*** | `1` (ray) | **`0.1620` (`-51.8σ`)** | `0.1620` | **`0.0400`** | **`0.8481` (`+64.9σ`)** | `0.8481` | **`0.6567`** | *(escapes)* | *(diverges)* |

**Key findings (`[C]`):**
- Across all `9` `(Rank, L)` cells, **zero** compression, spectral/autocorrelation, odd-density, or survival excess appears (`z_LZ ∈ [-1.58, +0.84]`, `z_Corr ∈ [-2.00, +1.08]`, `z_Glide ∈ [-0.93, +1.68]`). The only `|MW| > 2` value (`Rank 4` `σ_post` at `L = 256`: `MW = -2.71`, `P(σ_post > 20) = 0.013` vs random `0.040`) has the **opposite** sign (shorter stopping times, not longer!).
- Even the single most compressible structured orbit across all `3,188` alive continuation windows (`min LZ = 0.9984` at `L = 256`, `1.0058` at `L = 400`) is **less** compressible than the matched random minimum (`0.9735` at `L = 256`) and stands `> 40σ` away from the genuine aperiodic positive control (Sparse Test 28b).

---

## 3. Probe R3 — Exact `2`-Adic Shadowing Supply Bound & Transition-Zone Growth (`[P]`/`[C]`)

### R3a. Ultrametric LTE Second-Best Supply Bound (`[P]`/`[C]`)

**Proposition (`[P]`):** For any odd integers `c, r` and any `N ≥ 2`, there is **at most one** index `n* ∈ [1, N]` satisfying `v_2(c · 3^n - r) > ⌊log₂ N⌋ + 2`. For every other `n ∈ [1, N] \ {n*}`,
$$v_2(c \cdot 3^n - r) \;\le\; v_2(|n - n^*|) + 2 \;\le\; \lfloor \log_2 N \rfloor + 2.$$
*Proof:* If two distinct `n_1 < n_2` both satisfy `2^V ∣ (c · 3^{n_i} - r)`, subtracting gives `2^V ∣ c · 3^{n_1}(3^{n_2 - n_1} - 1)`, so by Lifting-the-Exponent (`p = 2`) `V ≤ v_2(3^{n_2 - n_1} - 1) ≤ v_2(n_2 - n_1) + 2 ≤ ⌊log₂ N⌋ + 2`. ∎

- **Exact tightness (`c = r = 1`, `n = 1..4096` `[C]`):** `0` violations of `v_2(3^n - 1) ≤ ⌊log₂ n⌋ + 2`; **exact equality** on all `12/12` powers of two (`n = 2^k`, `v_2(3^{4096} - 1) = 14`); mean `v_2 = 2.4998`.
- **General odd `(c, r)` sweep (`269` pairs, `n = 1..2048` `[C]`):** Covering `144` small odd pairs, `25` rational-cycle `(D, Q)` pairs, and `100` adversarial `2`-adically aligned pairs `r = (c · 3^{n_0}) mod 2^{48}`: adversarial `1`st alignments reach `64` bits, yet the **2nd-best valuation** never exceeds `12 ≤ ⌊log₂ 2048⌋ + 2 = 13` (**`0 / 269` violations**).

### R3b. Exact Periodic Bit-Consumption vs. Transition-Zone Growth Rate (`[P]`/`[C]`)

For any rising rational `T`-periodic point `x_∞ = -Q / (3^K - 2^p) ∈ ℤ_2` truncated to `x = x_∞ mod 2^L`, `T^t(x) ≡ T^t(x_∞) (mod 2^{L - t})` for `0 ≤ t ≤ L`, so the intact `2`-adic periodic supply shrinks strictly as `I(t) = L - t`, while the scrambled upper transition zone above bit `L - t` has exact width
$$Z(t) \;=\; \operatorname{bitlen}(T^t(x)) - (L - t) \;=\; o_t \log_2 3 + O(1) \quad\Longrightarrow\quad \frac{Z(t)}{o_t} \to \log_2 3 \approx 1.5850, \qquad \frac{Z(L)}{L} = \frac{o_L}{L} \log_2 3 > 1.$$

Verified across all `11` primitive rising periods `p ∈ {1, 3, 4, ..., 12}` at `L = 400` (`[C]`):

| Period `p` | Cycle Word | `o_L / L` | `o_L` | `Z(L)` | `Z / o` (mid) | `Z(L) / o_L` | `Z(L) / L` | Extra match `@L` | `R_post` `[L, 4L)` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `1` | `1.0000` | `400` | `634` | `1.5850` | **`1.5850`** | **`1.5850`** | `0` bits | `15` |
| `3` | `110` | `0.6675` | `267` | `424` | `1.5896` | **`1.5880`** | **`1.0600`** | `0` bits | `16` |
| `4` | `1110` | `0.7500` | `300` | `476` | `1.5867` | **`1.5867`** | **`1.1900`** | `3` bits | `20` |
| `5` | `11101` | `0.8000` | `320` | `506` | `1.5750` | **`1.5813`** | **`1.2650`** | `2` bits | `18` |
| `6` | `111010` | `0.6675` | `267` | `422` | `1.5746` | **`1.5805`** | **`1.0550`** | `0` bits | `14` |
| `7` | `1110110` | `0.7150` | `286` | `453` | `1.5804` | **`1.5839`** | **`1.1325`** | `1` bit | `17` |
| `8` | `11110110` | `0.7500` | `300` | `475` | `1.5867` | **`1.5833`** | **`1.1875`** | `1` bit | `13` |
| `9` | `111011010` | `0.6675` | `267` | `424` | `1.5896` | **`1.5880`** | **`1.0600`** | `0` bits | `21` |
| `10` | `1110111010` | `0.7000` | `280` | `442` | `1.5714` | **`1.5786`** | **`1.1050`** | `0` bits | `20` |
| `11` | `11101101101` | `0.7275` | `291` | `462` | `1.5890` | **`1.5876`** | **`1.1550`** | `0` bits | `16` |
| `12` | `111011101101` | `0.7500` | `300` | `473` | `1.5667` | **`1.5767`** | **`1.1825`** | `0` bits | `21` |

- **Two-zone planted upper-block destruction law (`[P]`/`[C]`):** On `x = 2^{400} - 2^{100} + r_low` (`L_1 = 100`, upper all-`1`s block `L_2 = 300`), `T^t(x) = 3^{o_t} 2^{400 - t} - M_t` has intact upper `1`-block width `max(0, L_2 - o_t log₂ 3) + O(1)`, strictly consumed at `1.585` bits per odd step:
  - `(t, o_t) = (50, 28)`: empirical **`256`** vs theory `255.6`; `(100, 52)`: **`218`** vs `217.6`; `(150, 75)`: **`182`** vs `181.1`; `(200, 101)`: **`141`** vs `139.9`; `(300, 152)`: **`60`** vs `59.1`; `(400, 192)`: **`0`** vs `0.0`.

---

## 4. Recommended Status Entry (`Test 43` — For Coordinator Reconciliation)

- **Seal `M6` as Elimination Filter `Test 43`:** No periodic (`p ≤ 16`) or aperiodic (`LZ76`, `zlib`, lag `1..L` autocorrelation, continuation survival) `2`-adic regeneration occurs past Pass 1 across `5,100` deep Rank `≤ 2, 3, 4` algebraic seeds (`L = 64..512`, `0 / 5,100` hits at `R ≥ 40`, global max `32 <` random max `35`; all R2 metrics within `[-2.00σ, +1.68σ]` vs Sparse Test 28b at `-51.8σ / +64.9σ`). Together with the ultrametric LTE `⌊log₂ N⌋ + 2` second-best supply ceiling and `1.585`-bit/odd-step transition-zone consumption (`Z(L)/L > 1`), all six Wave 51 disproof mechanisms `M1–M6` are now closed.
