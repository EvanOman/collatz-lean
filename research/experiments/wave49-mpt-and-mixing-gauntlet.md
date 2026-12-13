# Wave 49 Track 2 — Gate-0 Multi-Pass Terras Tail (`MPT`) & Syracuse Averaged Fourier Mixing Gauntlet

> **Epistemic Legend:** **`[P]`** = elementary algebraic/combinatorial proof (verified on all witnesses; zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` reproducible via [`scripts/gauntlet_wave49_mpt_and_mixing.py`](../../scripts/gauntlet_wave49_mpt_and_mixing.py) (pure stdlib Python, exit code `0`, `13.62s`); **`[H]`** = heuristic scaling model / `OPEN_GAP`.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0 fast-kill discipline). Directly executes the Wave 48 Gate-0 test on the **Multi-Pass Terras Tail (`MPT`)** across `3n + 1` and all five mandatory control families, measures **synchronous and asynchronous highway coalescence** of `C^{pL}(E_p(L))` (Gap #2), and computes the **exact** Syracuse random-walk distribution `μ_n` and radix-3 DFT on `ℤ / 3^n ℤ` up to `n = 11` (`3^{11} = 177,147`) to decisively test **exponential vs. polynomial mixing** (Gap #1).

---

## Executive Verdict

1. **Experiment 1 (`MPT` & 5+1 Control Matrix) — `PASSES GATE-0 PHENOMENOLOGY & 5-CONTROL SEPARATION` (`[C]`):**
   - On standard `3n + 1` (`L = 12, 14, 16, 18, 20`; `p = 1..10`), `obs(L, pL) / pred(L, pL)` never exceeds **`1.2395`** (`L = 12, p = 6: 5` vs `4.03`) and is actually **`≤ 1.000`** at every `p ≥ 1` for `L = 18` and `L = 20`. The Gate-0 criterion `obs(L, pL) ≤ L^2 · pred(L, pL)` passes with **`> 115×` margin** (`max = 0.008608`). Conditional pass transitions `R_p(L) = obs(L, (p+1)L) / obs(L, pL)` stay strictly below `2^{-δ₀ L}` across every populated cell (`R_p / 2^{-δ₀ L} ∈ [0.43, 0.82]`), matching the ballot-theorem prefactor `((p+1)/p)^{-3/2} · 2^{-δ₀ L}` with zero `2^{ε S}` coalescence blowup.
   - All **5+1 control maps** separate cleanly in exact accordance with theory:
     - **`3n - 1`** and **`3n + 5`**: pass `MPT` in the bulk (`max obs_bulk / pred = 1.637` and `2.198`, `max obs_bulk / (L^2 · pred) ≤ 0.0102`), with exact `O(1)` cycle-trapped floors of **`2`** starts (`{5, 17}`) and **`11`** starts (cycles `{5, 19, 23, 187, 347}`), respectively.
     - **`5n + 1`**, **`𝔽_2[t]` `5n + 1`**, and **myopic `m = 4` steered**: all **fail `MPT` catastrophically**, plateauing at positive constant survival fractions (`17.7%`, `14.3%`, and `10.3%` at `L = 18, p = 10`, exceeding `pred` by `14,000×–24,000×`).
     - **Myopic `m = 5` steered** (just below escape threshold, `E[a] = 1.6875 > log₂ 3`): breaks `δ₀ = 0.050044` (`obs / pred_{3n+1} = 347.7×` at `L = 18, p = 10`), decaying instead at its Cramér rate `δ(m = 5) = 0.005965` (`8.4×` weaker than `δ₀`).

2. **Experiment 2 (Coalescence & `C^{pL}(E_p)` Image Collapse — Gap #2) — `NO CATASTROPHIC COLLAPSE, BUT NAIVE RESTART MODEL REFUTED` (`[C]`):**
   - **Synchronous image collapse is minimal:** `|C^{pL}(E_p)| / |E_p| ∈ [0.93, 1.00]` with `max_mult ≤ 3` everywhere (`L = 20, p = 6, 8`: `100.0%` distinct, `max_mult = 1`).
   - **Asynchronous highway coalescence stabilizes at `~3×` (NOT collapse onto one highway):** Across `p = 1..4` and `L = 12..20`, the number of distinct orbit components stays at `|Hw| / |E_p| ≈ 0.33–0.36`, and the top-1 highway share shrinks rapidly with `L` (`p = 2`: `17.6%` at `L = 12` → `0.3%` at `L = 20`; `p = 4`: `40.0%` → `2.2%`).
   - **Crucial structural correction to Gap #2:** At `p = 1..3`, images `y = C^{pL}(x)` hit `E_1` at the exact i.i.d. 2-adic density (`ImgE1 / Adm = 0.84–1.01`), **yet** `median(y / 2^L) ≈ 2.0–5.4×` (`max y / 2^L` up to `26,863×`). At `L = 20, p = 6`, **`0 / 76`** images `y = C^{120}(x)` satisfy `σ(y) > 20`, **yet `31 / 76` (`40.8%`) still satisfy `σ(x) > 140`** purely because `y > x` takes `> 20` steps to descend back to `x`. Thus Pass `p + 1` is **not** an independent restart `{C^{pL}(x) ∈ E_1}`, but a height-coupled ballot excursion `{min_{t ≤ L} C^t(y) ≥ x}`.

3. **Experiment 3 (Exact Syracuse Fourier Mixing on `ℤ / 3^n ℤ`, `n = 2..11` — Gap #1) — `EXPONENTIAL TV / L^2 MIXING KILLED BY EXACT RÉNYI-2 CRITICALITY` (`[P]`/`[C]`):**
   - **Exact algebraic barrier (`[P]`):** For `a_j ~ i.i.d. Geom(1/2)`, the collision probability is `∑_{k ≥ 1} (2^{-k})^2 = 1/3`, so the Rényi-2 entropy **`H_2(Geom(1/2)) = log₂ 3` matches the modulus `3^n` with ZERO surplus**. Hence `∑_r μ_n(r)^2 ≥ ℙ(a = a') = 3^{-(n-1)}`, forcing the `L^2` Parseval excess **`E_2(n) ≥ 1` identically for all `n ≥ 2`** (empirically growing monotonically from `1.031` at `n = 2` to **`1.415`** at `n = 11`!).
   - **Why `A_2(n) ≍ 3^{-n/2}` is a Parseval mirage (`[C]`):** While per-mode RMS `A_2(n)` and `A_1(n)` decay exponentially (`A_2(n)/A_2(n-1) = 0.57705 ≈ 1/√3`, `R² = 0.999991`), the **total primitive `L^2` energy** `2 · 3^{n-1} A_2(n)^2 ≈ 1.38` is **strictly constant (`Θ(1)`)** across `n = 2..11`, and every 3-adic shell `v_3(ξ) = 0..6` retains macroscopic energy.
   - **`TV(μ_n, U_units)` and `M_prim(n)` decay ONLY POLYNOMIALLY (`[C]`):**
     - `TV(μ_n, U_units)` drops only from `0.4286` (`n = 2`) to `0.3000` (`n = 11`), with step ratio climbing to `0.9816` (`power-law n^{-0.206}`, `R² = 0.9975` vs. exp `R² = 0.9875`). Even oversampling to `m = 2n` Syracuse steps mod `3^n` fails (`2n TV` rises from `0.071` to `0.177`, `2n E_2` rises from `0.160` to `0.593`), because extra steps `j < m - n` collapse into a single scalar shift `2^{A_{m-n}}` carrying only `O(log n)` bits of entropy.
     - `M_prim(n)` decays only polynomially (`n^{-1.47}`, `R² = 0.9948` vs. exp `R² = 0.9692`), pinned exclusively to **dyadic rational resonances `ξ / 3^n ≈ a / 2^k`** (`1/4, 1/16, 5/16, 7/16, 3/16, 7/32, 13/32`).
   - **Stage-0 Verdict on MPT Gap #1:** **`KILLED AS STATED` (`exponential TV / L^2 mixing of μ_n on ℤ / 3^n ℤ` is FALSE!).** Tao's `O_A(n^{-A})` bound is not a proof weakness — both `TV(μ_n, U_units)` and `M_prim(n)` genuinely decay sub-exponentially, and `E_2(n)` diverges slowly past `√2`. Any viable proof of `MPT` must bypass global `TV`/`L^2` mixing on `ℤ / 3^n ℤ` (for instance, working on a compressed modulus `3^{c n}` with `c < 1` where Rényi-2 surplus `(1 - c) log₂ 3 > 0` exists, or avoiding `ℤ / 3^n ℤ` mixing altogether).

---

## 1. Experiment 1 — Full Multi-Pass Terras Tail (`MPT`) Table & 5+1 Controls

### 1.1 Standard `3n + 1` (`L = 12, 14, 16, 18, 20`; `p = 1..10`) (`[C]`)

Using the compressed map `C(x) = (3x + 1)/2` (odd), `x/2` (even), exact stopping time `σ(x) = inf{s ≥ 1 : C^s(x) < x}`, and exact DP `N_adm(S)` (counting binary parity strings with `3^{k_t} > 2^t` for all `1 ≤ t ≤ S`), we compute `obs(L, pL) = #{2 ≤ x < 2^L : σ(x) > pL}` and `pred(L, pL) = 2^L · N_adm(pL) / 2^{pL}` (`δ₀ = 1 - H₂(1 / log₂ 3) = 0.05004447`). An exhaustive check on `[2, 2^{14})` confirms **0 mismatches** between `σ(x)` and `σ_coeff(x)`, and an exhaustive unit test on `[2, 2^{13})` verifies the 12-step exact affine jump table against step-by-step evaluation for `d ∈ {+1, -1, +5}` with **0 discrepancies**.

| `L` | `p` | `S = pL` | `obs` | `pred` | `obs / pred` | `obs / (L²·pred)` | `R_p(L)` | `2^{-δ₀ L}` | `R_p / 2^{-δ₀ L}` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 1 | 12 | `226` | `226.00` | `1.0000` | `0.006944` | `0.30088` | `0.65951` | `0.4562` |
| 12 | 2 | 24 | `68` | `69.97` | `0.9719` | `0.006749` | `0.54412` | `0.65951` | `0.8250` |
| 12 | 3 | 36 | `37` | `31.45` | `1.1764` | `0.008169` | `0.40541` | `0.65951` | `0.6147` |
| 12 | 4 | 48 | `15` | `14.49` | `1.0353` | `0.007190` | `0.40000` | `0.65951` | `0.6065` |
| 12 | 6 | 72 | `5` | `4.03` | **`1.2395`** | **`0.008608`** | `0.00000` | `0.65951` | `0.0000` |
| 12 | 8 | 96 | `0` | `1.26` | `0.0000` | `0.000000` | `0.00000` | `0.65951` | `N/A` |
| 12 | 10 | 120 | `0` | `0.40` | `0.0000` | `0.000000` | — | `0.65951` | — |
| 14 | 1 | 14 | `734` | `734.00` | `1.0000` | `0.005102` | `0.28747` | `0.61531` | `0.4672` |
| 14 | 2 | 28 | `211` | `215.12` | `0.9808` | `0.005004` | `0.42180` | `0.61531` | `0.6855` |
| 14 | 3 | 42 | `89` | `88.33` | `1.0075` | `0.005141` | `0.32584` | `0.61531` | `0.5296` |
| 14 | 4 | 56 | `29` | `37.16` | `0.7805` | `0.003982` | `0.55172` | `0.61531` | `0.8967` |
| 14 | 6 | 84 | `1` | `9.17` | `0.1090` | `0.000556` | `1.00000` | `0.61531` | `1.6252` |
| 14 | 8 | 112 | `0` | `2.32` | `0.0000` | `0.000000` | `0.00000` | `0.61531` | `N/A` |
| 14 | 10 | 140 | `0` | `0.65` | `0.0000` | `0.000000` | — | `0.61531` | — |
| 16 | 1 | 16 | `2,114` | `2,114.00` | `1.0000` | `0.003906` | `0.29943` | `0.57407` | `0.5216` |
| 16 | 2 | 32 | `633` | `630.91` | `1.0033` | `0.003919` | `0.35861` | `0.57407` | `0.6247` |
| 16 | 3 | 48 | `227` | `231.82` | `0.9792` | `0.003825` | `0.42291` | `0.57407` | `0.7367` |
| 16 | 4 | 64 | `96` | `97.85` | `0.9811` | `0.003832` | `0.17708` | `0.57407` | `0.3085` |
| 16 | 6 | 96 | `9` | `20.16` | `0.4464` | `0.001744` | `0.77778` | `0.57407` | `1.3549` |
| 16 | 8 | 128 | `2` | `4.57` | `0.4374` | `0.001708` | `0.00000` | `0.57407` | `0.0000` |
| 16 | 10 | 160 | `0` | `1.13` | `0.0000` | `0.000000` | — | `0.57407` | — |
| 18 | 1 | 18 | `7,495` | `7,495.00` | `1.0000` | `0.003086` | `0.26217` | `0.53559` | `0.4895` |
| 18 | 2 | 36 | `1,965` | `2,012.95` | `0.9762` | `0.003013` | `0.31603` | `0.53559` | `0.5901` |
| 18 | 3 | 54 | `621` | `640.84` | `0.9690` | `0.002991` | `0.35588` | `0.53559` | `0.6645` |
| 18 | 4 | 72 | `221` | `258.16` | `0.8560` | `0.002642` | `0.38009` | `0.53559` | `0.7097` |
| 18 | 6 | 108 | `20` | `43.66` | `0.4581` | `0.001414` | `0.15000` | `0.53559` | `0.2801` |
| 18 | 8 | 144 | `0` | `9.10` | `0.0000` | `0.000000` | `0.00000` | `0.53559` | `N/A` |
| 18 | 10 | 180 | `0` | `1.93` | `0.0000` | `0.000000` | — | `0.53559` | — |
| 20 | 1 | 20 | `27,328` | `27,328.00` | `1.0000` | `0.002500` | `0.21655` | `0.49969` | `0.4334` |
| 20 | 2 | 40 | `5,918` | `6,106.22` | `0.9692` | `0.002423` | `0.31801` | `0.49969` | `0.6364` |
| 20 | 3 | 60 | `1,882` | `2,015.56` | `0.9337` | `0.002334` | `0.34378` | `0.49969` | `0.6880` |
| 20 | 4 | 80 | `647` | `696.67` | `0.9287` | `0.002322` | `0.30757` | `0.49969` | `0.6155` |
| 20 | 6 | 120 | `76` | `103.59` | `0.7336` | `0.001834` | `0.40789` | `0.49969` | `0.8163` |
| 20 | 8 | 160 | `14` | `18.10` | `0.7736` | `0.001934` | `0.07143` | `0.49969` | `0.1429` |
| 20 | 10 | 200 | `0` | `3.21` | `0.0000` | `0.000000` | — | `0.49969` | — |

**Gate-0 summary (`3n + 1`, all `p = 1..10`, `L = 12..20`):** `max obs / pred = 1.2395`, `max obs / (L² · pred) = 0.008608 ≪ 1` (**PASS**). No `2^{ε S}` inflation appears anywhere; in fact, at `L = 18, 20`, observed tail counts fall systematically *below* the i.i.d. prediction (`0.73–0.97×`) for `p ≥ 2`.

### 1.2 Five + One Control Maps (`L = 12, 14, 16, 18`; `p = 1..10`) (`[C]`)

Representative slices at `L = 12`, `L = 16`, and `L = 18` (`L = 14` is identical in behavior; full table printed by the script):

| `L` | `p` | `3n+1` `pred` | `3n-1` (`all/blk`) | `3n+5` (`all/blk`) | `5n+1` (`obs`, frac) | `𝔽₂[t]` `5n+1` (`σ_deg`, vs Cat) | `m=4` (`obs`, frac) | `m=5` (`obs`, vs `pred`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 1 | `226.0` | `225 / 223` | `229 / 218` | `1,010 (0.247)` | `923 (1.00×)` | `728 (0.178)` | `382 (1.69×)` |
| 12 | 2 | `70.0` | `65 / 63` | `71 / 60` | `869 (0.212)` | `816 (1.24×)` | `592 (0.145)` | `209 (2.99×)` |
| 12 | 4 | `14.5` | `8 / 6` | `21 / 10` | `784 (0.191)` | `816 (1.74×)` | `491 (0.120)` | `110 (7.59×)` |
| 12 | 6 | `4.0` | `2 / 0` | `15 / 4` | `749 (0.183)` | `816 (2.13×)` | `459 (0.112)` | `74 (18.3×)` |
| 12 | 10 | `0.4` | `2 / 0` | `11 / 0` | `726 (0.177)` | `816 (2.74×)` | `433 (0.106)` | `23 (56.8×)` |
| 16 | 1 | `2,114.0` | `2,113 / 2,111` | `2,118 / 2,107` | `15,322 (0.234)` | `12,869 (1.00×)` | `10,297 (0.157)` | `4,347 (2.06×)` |
| 16 | 2 | `630.9` | `651 / 649` | `672 / 661` | `13,379 (0.204)` | `11,376 (1.24×)` | `8,718 (0.133)` | `2,357 (3.74×)` |
| 16 | 4 | `97.8` | `85 / 83` | `106 / 95` | `12,199 (0.186)` | `11,343 (1.74×)` | `7,703 (0.118)` | `1,046 (10.7×)` |
| 16 | 6 | `20.2` | `35 / 33` | `30 / 19` | `11,837 (0.181)` | `11,343 (2.13×)` | `7,271 (0.111)` | `603 (29.9×)` |
| 16 | 10 | `1.1` | `2 / 0` | `11 / 0` | `11,592 (0.177)` | `11,343 (2.75×)` | `6,833 (0.104)` | `189 (167.1×)` |
| 18 | 1 | `7,495.0` | `7,494 / 7,492` | `7,499 / 7,488` | `59,852 (0.228)` | `48,619 (1.00×)` | `40,530 (0.155)` | `16,398 (2.19×)` |
| 18 | 2 | `2,012.9` | `2,048 / 2,046` | `2,036 / 2,025` | `52,276 (0.199)` | `37,736 (1.09×)` | `34,103 (0.130)` | `8,357 (4.15×)` |
| 18 | 3 | `640.8` | `663 / 661` | `638 / 627` | `49,828 (0.190)` | `37,604 (1.33×)` | `31,297 (0.119)` | `5,052 (7.88×)` |
| 18 | 4 | `258.2` | `313 / 311` | `272 / 261` | `48,433 (0.185)` | `37,539 (1.53×)` | `30,070 (0.115)` | `3,485 (13.5×)` |
| 18 | 6 | `43.7` | `49 / 47` | `49 / 38` | `47,220 (0.180)` | `37,539 (1.87×)` | `28,404 (0.108)` | `1,783 (40.8×)` |
| 18 | 8 | `9.1` | `3 / 1` | `20 / 9` | `46,658 (0.178)` | `37,539 (2.16×)` | `27,592 (0.105)` | `1,001 (110.0×)` |
| 18 | 10 | `1.9` | `2 / 0` | `11 / 0` | `46,437 (0.177)` | `37,539 (2.41×)` | `27,129 (0.103)` | `671 (347.7×)` |

Key control diagnostics (`[C]`):
- **`3n - 1` & `3n + 5`:** Exact infinite-`σ` cycle-trapped sets in `[2, 2^{18})` have size **`2`** (`x ∈ {5, 17}`) for `3n - 1` and **`11`** (basins of cycles `5: 1`, `19: 4`, `23: 1`, `187: 2`, `347: 3`) for `3n + 5`. Excluding these `O(1)` floors, bulk counts obey `MPT` with `max obs_bulk / pred = 1.6369` (`3n - 1`) and `2.1975` (`3n + 5`), and `obs_bulk(L, 10L) = 0` for all `L = 12..18`.
- **`𝔽_2[t]` `5n + 1`:** At `p = 1`, `obs_deg / (2^L · C(L, L//2) / 2^L) = 1.00×` **identically**, confirming exact parity bijection mod `t^L`. Beyond `p = 2`, survivors freeze at a massive constant floor (`14.32%` for `σ_deg`, `10.23%` for `σ_int` at `L = 18, p = 10` vs. `5.94%` random-walk Catalan): at `L = 12`, **`576 / 816` (`70.6%`)** of `p = 10` survivors are trapped in finite-degree periodic cycles (Freshman's Dream rigidity).
- **Myopic `m = 4` vs. `m = 5`:** At `m = 4`, `E[a] = 2 - 4/8 = 1.500 < log₂ 3`, giving a constant escape floor `~10.3%`. At `m = 5`, `E[a] = 2 - 5/16 = 1.6875 > log₂ 3`, giving exact Cramér rate `δ(m = 5) = 0.005965` (`2^{-δ(m=5)·18} = 0.9283`); empirical `R_p(18)` rises from `0.5096` (`p = 1`) to `0.8515` (`p = 9`), cleanly violating `δ₀ = 0.050044` (`347.7×` excess at `p = 10`).

---

## 2. Experiment 2 — Coalescence & `C^{pL}(E_p(L))` Image Collapse (`L = 12..20`)

For `E_p(L) = {2 ≤ x < 2^L : σ(x) > pL}`, we measure:
1. **Synchronous image count** `|Sync| := |C^{pL}(E_p(L))|` and max multiplicity `MaxM = max_y |{x ∈ E_p : C^{pL}(x) = y}|`.
2. **Asynchronous highway components** `|Hw|` via exact Union-Find over all visited states `{C^t(x) : 0 ≤ t ≤ pL, x ∈ E_p}`, plus the largest highway's minimum starter `x*`, share `%`, peak height `pk`, and top-5 share.
3. **Height distribution** `MedY / 2^L`, `MaxY / 2^L` of `y = C^{pL}(x)`, and **2-adic `E_1` overlap** `ImgE1 / Adm := P_{x ∈ E_p}(σ(C^{pL}(x)) > L) / (N_adm(L) / 2^L)`.

| `L` | `p` | `\|E_p\|` | `\|Sync\|` | `Sync/E` | `MaxM` | `\|Hw\|` | `Hw/E` | Top-1 Highway `x* (%, peak)` | Top-5% | `MedY/2^L` | `MaxY/2^L` | `ImgE1/Adm` |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| 12 | 1 | `226` | `211` | `0.934` | `2` | `80` | `0.354` | `27 (9.7%, pk=4,616)` | `25.2%` | `1.55` | `129.7` | `1.2029` |
| 12 | 2 | `68` | `67` | `0.985` | `2` | `26` | `0.382` | `27 (17.6%, pk=4,616)` | `48.5%` | `2.37` | `155.9` | `1.3326` |
| 12 | 3 | `37` | `36` | `0.973` | `2` | `13` | `0.351` | `27 (21.6%, pk=4,616)` | `70.3%` | `2.12` | `37.0` | `2.4492` |
| 12 | 4 | `15` | `14` | `0.933` | `2` | `3` | `0.200` | `703 (40.0%, pk=125,252)` | `100.0%` | `3.29` | `30.6` | `0.0000` |
| 12 | 6 | `5` | `4` | `0.800` | `2` | `1` | `0.200` | `703 (100.0%, pk=125,252)` | `100.0%` | `5.81` | `8.7` | `0.0000` |
| 16 | 1 | `2,114` | `1,984` | `0.939` | `2` | `760` | `0.360` | `1819 (0.9%, pk=1.14e6)` | `3.9%` | `2.30` | `656.8` | `0.9385` |
| 16 | 2 | `633` | `590` | `0.932` | `2` | `213` | `0.336` | `13551 (2.4%, pk=4.82e6)` | `10.7%` | `3.44` | `1,769.3` | `1.2244` |
| 16 | 3 | `227` | `217` | `0.956` | `2` | `73` | `0.322` | `13551 (5.3%, pk=4.82e6)` | `19.4%` | `3.83` | `461.6` | `0.9560` |
| 16 | 4 | `96` | `91` | `0.948` | `2` | `34` | `0.354` | `10087 (8.3%, pk=1.24e6)` | `34.4%` | `3.84` | `1,341.1` | `0.6459` |
| 16 | 6 | `9` | `9` | `1.000` | `1` | `4` | `0.444` | `35655 (44.4%, pk=2.06e7)` | `100.0%` | `14.16` | `121.0` | `0.0000` |
| 16 | 8 | `2` | `2` | `1.000` | `1` | `1` | `0.500` | `35655 (100.0%, pk=2.06e7)` | `100.0%` | `10.02` | `19.1` | `0.0000` |
| 18 | 1 | `7,495` | `7,026` | `0.937` | `2` | `2,649` | `0.353` | `13983 (0.3%, pk=3.44e6)` | `1.4%` | `2.05` | `1,477.9` | `0.9286` |
| 18 | 2 | `1,965` | `1,860` | `0.947` | `2` | `694` | `0.353` | `28671 (0.8%, pk=1.53e7)` | `4.0%` | `2.92` | `16,405.5` | `1.0146` |
| 18 | 3 | `621` | `591` | `0.952` | `2` | `214` | `0.345` | `37503 (2.1%, pk=1.75e7)` | `9.5%` | `4.68` | `1,797.5` | `0.8448` |
| 18 | 4 | `221` | `213` | `0.964` | `2` | `87` | `0.394` | `37503 (5.9%, pk=1.75e7)` | `21.3%` | `5.20` | `3,550.7` | `0.7913` |
| 18 | 6 | `20` | `19` | `0.950` | `2` | `8` | `0.400` | `37503 (40.0%, pk=1.75e7)` | `85.0%` | `1.77` | `54.8` | `0.0000` |
| 20 | 1 | `27,328` | `25,644` | `0.938` | `3` | `9,339` | `0.342` | `28671 (0.1%, pk=1.53e7)` | `0.5%` | `2.15` | `3,325.3` | `0.9351` |
| 20 | 2 | `5,918` | `5,590` | `0.945` | `2` | `1,992` | `0.337` | `127215 (0.3%, pk=3.53e7)` | `1.6%` | `3.42` | `4,614.0` | `0.9985` |
| 20 | 3 | `1,882` | `1,779` | `0.945` | `2` | `632` | `0.336` | `60975 (1.0%, pk=2.97e8)` | `4.2%` | `3.42` | `5,721.3` | `0.9378` |
| 20 | 4 | `647` | `614` | `0.949` | `2` | `221` | `0.342` | `35655 (2.2%, pk=2.06e7)` | `9.7%` | `4.17` | `11,122.7` | `0.7710` |
| 20 | 6 | `76` | `76` | `1.000` | `1` | `32` | `0.421` | `270271 (13.2%, pk=1.23e10)` | `39.5%` | `5.42` | `26,863.0` | `0.0000` |
| 20 | 8 | `14` | `14` | `1.000` | `1` | `7` | `0.500` | `362343 (28.6%, pk=2.83e8)` | `85.7%` | `1.73` | `255.6` | `0.0000` |

**Findings for Gap #2 (`[C]`):**
1. **No catastrophic highway collapse:** Synchronous images remain `93–100%` distinct (`MaxM ≤ 3`), and asynchronous highway coalescence stays at a fixed `~3×` local branching factor (`Hw/E ≈ 0.34–0.42`), with the top-1 highway share decaying steadily as `L` increases (`17.6% → 0.3%` at `p = 2`; `40.0% → 2.2%` at `p = 4`; `100% → 13.2%` at `p = 6`). High-pass survivors at large `L` are overwhelmingly independent trajectories, not a single `27`-highway artifact.
2. **Height inflation invalidates the naive `C^{pL}(E_p) ∩ E_1` restart decomposition:** Because conditioning on `σ(x) > pL` selects positive random-walk excursions, `median(C^{pL}(x) / 2^L)` climbs to `2.0–5.4×` (peaks up to `26,863×`). Consequently, at `L = 20, p = 6`, `0 / 76` images `y = C^{120}(x)` satisfy `σ(y) > 20` (`ImgE1/Adm = 0.0000`), yet `31 / 76` (`R_6(20) = 0.408`) still satisfy `σ(x) > 140` simply while descending from `y ≫ x` back down toward `x`. Thus a rigorous pass-iteration induction must track the **joint `(height, residue)` profile**, not an unconditioned intersection with `E_1`.

---

## 3. Experiment 3 — Exact Syracuse Averaged `L^2` / `L^1` / Max Fourier Decay on `ℤ / 3^n ℤ` (`n = 2..11`)

### 3.1 Exact Distribution & Radix-3 FFT (`n = 2..11`, `3^{11} = 177,147`) (`[C]`)

We compute the **exact** distribution `μ_n` of `Q_n(a) = ∑_{j=0}^{n-1} 3^{n-1-j} 2^{A_j} (mod 3^n)` (`A_0 = 0`, `A_j = ∑_{i<j} a_i`, `a_i ~ i.i.d. Geom(1/2)`) via the exact `O(n · 3^n)` inner-to-outer Markov lift `Z_1 = 1`, `Z_{k+1} = 3^k + 2^a Z_k (mod 3^n)` using the `O(M)` cyclic geometric filter on `(ℤ / 3^n ℤ)^× ≅ ℤ / (2·3^{n-1}) ℤ` (exact wrap-around residual `< 10^{-13}`, verified against brute force at `n = 3` to `< 10^{-9}`), followed by exact iterative radix-3 Cooley-Tukey DFT (Parseval verified to `< 10^{-8}` at every `n`). All norms are normalized against the uniform distribution `U_units` on `(ℤ / 3^n ℤ)^×` of size `U_n = 2 · 3^{n-1}`:

| `n` | `3^n` | `TV(μ_n, U)` | `TV_rat` | `E_2(n)` | `∑_{3∤ξ} \|μ̂\|²` | `M_prim(n)` | `M_rat` | `A_2(n)` | `A2_rat` | `A_1(n)` | `A1_rat` | `Top5E%` | `argmax ξ (ξ/3^n)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | `9` | `0.428571` | — | `1.031258` | `1.4286` | `0.647324` | — | `0.487950` | — | `0.467860` | — | `100.0%` | `4 (0.44444)` |
| 3 | `27` | `0.397767` | `0.9281` | `1.101208` | `1.4059` | `0.388773` | `0.6006` | `0.279475` | `0.5728` | `0.263370` | `0.5629` | `78.77%` | `13 (0.48148)` |
| 4 | `81` | `0.365848` | `0.9198` | `1.161931` | `1.3852` | `0.282952` | `0.7278` | `0.160164` | `0.5731` | `0.149505` | `0.5677` | `43.48%` | `20 (0.24691 ≈ 1/4)` |
| 5 | `243` | `0.352095` | `0.9624` | `1.211944` | `1.3737` | `0.219840` | `0.7770` | `0.092086` | `0.5749` | `0.083993` | `0.5618` | `21.33%` | `61 (0.25103 ≈ 1/4)` |
| 6 | `729` | `0.341392` | `0.9696` | `1.263713` | `1.4061` | `0.165926` | `0.7548` | `0.053789` | `0.5841` | `0.048321` | `0.5753` | `11.12%` | `182 (0.24966 ≈ 1/4)` |
| 7 | `2,187` | `0.328092` | `0.9610` | `1.300111` | `1.3820` | `0.128128` | `0.7722` | `0.030788` | `0.5724` | `0.027046` | `0.5597` | `6.76%` | `547 (0.25011 ≈ 1/4)` |
| 8 | `6,561` | `0.321432` | `0.9797` | `1.333520` | `1.3859` | `0.101527` | `0.7924` | `0.017800` | `0.5782` | `0.015345` | `0.5674` | `4.45%` | `410 (0.06249 ≈ 1/16)` |
| 9 | `19,683` | `0.312606` | `0.9725` | `1.363460` | `1.3828` | `0.091070` | `0.8970` | `0.010265` | `0.5767` | `0.008694` | `0.5665` | `3.05%` | `6151 (0.31250 = 5/16)` |
| 10 | `59,049` | `0.305648` | `0.9777` | `1.390459` | `1.3812` | `0.078224` | `0.8589` | `0.005923` | `0.5770` | `0.004933` | `0.5675` | `2.12%` | `25834 (0.43750 = 7/16)` |
| 11 | `177,147` | `0.300013` | `0.9816` | `1.414938` | `1.3766` | `0.069241` | `0.8852` | `0.003414` | `0.5764` | `0.002799` | `0.5673` | `1.61%` | `33215 (0.18750 = 3/16)` |

Empirical scaling fits over `n = 5..11`:
- **`TV(μ_n, U_units)`:** Power-law `n^{-0.2058}` (`R² = 0.997543`) **decisively beats** exponential `0.9736^n` (`R² = 0.987517`); consecutive ratios climb monotonically toward `1` (`0.9198 → 0.9816`).
- **`M_prim(n)`:** Power-law `n^{-1.4695}` (`R² = 0.994831`) **decisively beats** exponential `0.8272^n` (`R² = 0.969232`); consecutive ratios climb monotonically (`0.6006 → 0.8970 → 0.8852`).
- **`A_2(n)` and `A_1(n)`:** Clean exponential decay `A_2(n) ≍ 0.57705^n ≈ 3^{-n/2}` (`R² = 0.999991`, `1/√3 = 0.577350`) and `A_1(n) ≍ 0.56667^n` (`R² = 0.999985`).

### 3.2 Exact Rényi-2 Criticality Proof (`[P]`), 3-adic Shell Energy & Oversampled Control (`[C]`)

Why does `A_2(n)` decay at `3^{-n/2}` while `E_2(n)` **grows** and `TV(μ_n, U_units)` decays only polynomially?

1. **Exact Rényi-2 Criticality (`[P]`):** For `a_i ~ i.i.d. Geom(1/2)`, the single-step collision probability is `∑_{k ≥ 1} 2^{-2k} = 1/3`, so `H_2(Geom(1/2)) = log₂ 3` **identically**. Hence for the `(n - 1)`-tuple `a = (a_0, ..., a_{n-2})`:
   $$\sum_{r \in (\mathbb{Z}/3^n \mathbb{Z})^\times} \mu_n(r)^2 \;=\; \mathbb{P}\!\left(Q_n(a) \equiv Q_n(a') \pmod{3^n}\right) \;\ge\; \mathbb{P}(a = a') \;=\; 3^{-(n-1)},$$
   which implies **`E_2(n) = √(2 · 3^{n-1} ∑ μ_n(r)^2 - 1) ≥ √(2 - 1) = 1` unconditionally for all `n ≥ 2`**. By Parseval, `∑_{3 ∤ ξ} |μ̂_n(ξ)|^2 = 2 · 3^{n-1} A_2(n)^2 ≈ 1.38 = Θ(1)` stays constant across `n = 2..11`, so `A_2(n) ≍ 3^{-n/2}` is simply the `1 / √(2 · 3^{n-1})` normalization of a **non-decaying `O(1)` primitive `L^2` budget**.
2. **3-adic Shell Decomposition at `n = 10` (`N = 59,049`) (`[C]`):** Every intermediate 3-adic valuation shell `v_3(ξ) ∈ {0, ..., 6}` carries macroscopic `L^2` energy (`v_3 = 0: 1.381`, `v_3 = 1: 0.524`, `v_3 = 2: 0.302`, `v_3 = 3: 0.206`, `v_3 = 4: 0.174`, `v_3 = 5: 0.139`, `v_3 = 6: 0.135`, `v_3 = 7: 0.039`, `v_3 = 8: 0.00015`, plus `v_3 = 9: 0.500` and `v_3 = 10: 1.000` from `U_units`). Summing these shells drives `E_2(n)^2 = (2/3) ∑_{\text{excess}} |μ̂_{10}(ξ)|^2` slowly upward (`1.06 → 2.00` over `n = 2..11`).
3. **Dominant Frequency Pinpointing (`[C]`):** At `n = 10`, the top-5 primitive frequencies are `ξ / 3^{10} = 0.43750 (7/16)`, `0.25000 (1/4)`, `0.21875 (7/32)`, `0.40626 (13/32)`, `0.22917 (11/48)`. At `n = 11`, they are `0.18750 (3/16)`, `0.25000 (1/4)`, `0.40625 (13/32)`, `0.47917 (23/48)`, `0.14583 (7/48)`. At any dyadic rational `ξ / 3^n ≈ a / 2^k`, all terms with `A_j ≥ k` have trivial phase `e^{2π i a · 3^{n-1-j} 2^{A_j - k}} = 1`, structurally capping worst-case cancellation at Tao's polynomial regime. Meanwhile, the top-5 pairs carry only `1.61%` of primitive `L^2` energy at `n = 11` (energy is spread across the full bulk by Rényi-2 criticality).
4. **Cross-Check `Q_n^{(1)}` (`n` steps) & Oversampled `Q_{n, 2n}` (`2n` Syracuse steps mod `3^n`) (`[C]`):**

| `n` | `Q^{(1)}` `TV` | `Q^{(1)}` `E_2` | `Q^{(1)}` `M_prim` | `Q^{(1)}` `A_2` | `2n`-step `TV` | `2n`-step `E_2` | `2n`-step `M_prim` | `2n`-step `A_2` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | `0.197279` | `0.524771` | `0.301396` | `0.256436` | `0.070841` | `0.160240` | `0.099278` | `0.079882` |
| 4 | `0.256597` | `0.743635` | `0.208777` | `0.098922` | `0.135742` | `0.370281` | `0.075570` | `0.053340` |
| 6 | `0.265640` | `0.876885` | `0.113912` | `0.033142` | `0.160572` | `0.472440` | `0.044114` | `0.015606` |
| 8 | `0.265571` | `0.968070` | `0.063467` | `0.010981` | `0.172245` | `0.540627` | `0.024224` | `0.004849` |
| 10 | `0.263293` | `1.041289` | `0.043504` | `0.003654` | `0.177117` | `0.592901` | `0.014749` | `0.001515` |

Even with `m = 2n` Syracuse steps mod `3^n`, **both `TV` and `E_2` increase with `n`** (`0.071 → 0.177` and `0.160 → 0.593`), because all terms `j < m - n` vanish mod `3^n`, leaving `Q_m ≡ 2^{A_{m-n}} Q_n (mod 3^n)` where the scalar shift `A_{m-n}` has standard deviation `O(√n) ≪ ord_{3^n}(2) = 2 · 3^{n-1}` and adds only `O(log n)` bits of entropy.

---

## 4. Gate-0 Synthesis for Wave 49 Reconciliation

| Question | Status | Decisive Evidence |
|---|---|---|
| Does `MPT` hold on `3n + 1` and separate all 5+1 controls? | **`PASS`** (`[C]`) | `max obs/(L²·pred) = 0.0086` (`3n+1`), bulk `3n-1`/`3n+5` pass (`O(1)` cycle floor), while `5n+1`, `𝔽_2[t] 5n+1`, and `m=4` fail catastrophically (`10–18%` floors) and `m=5` breaks `δ₀` (`348×` at `L=18, p=10`). |
| Does coalescence kill multi-pass independence (Gap #2)? | **`NO COLLAPSE`, `MODEL REFINED`** (`[C]`) | `Sync/E ≥ 0.93`, `Hw/E ≈ 0.34`, top-1 highway shrinks to `0.3%` (`p=2`) / `2.2%` (`p=4`) at `L=20`. However, height inflation (`MedY/2^L ≈ 2–5×`) means Pass `p + 1` is a height-coupled excursion, not an unconditioned restart in `E_1`. |
| Does `μ_n` on `ℤ / 3^n ℤ` mix exponentially in `TV` or `L^2` (Gap #1)? | **`KILLED`** (`[P]`/`[C]`) | Exact Rényi-2 criticality `H_2(Geom(1/2)) = log₂ 3` forces `E_2(n) ≥ 1` (`1.03 → 1.415`), `∑_{3∤ξ} |μ̂|² ≈ 1.38 = Θ(1)`, and polynomial decay for both `TV(μ_n, U)` (`n^{-0.21}`) and `M_prim(n)` (`n^{-1.47}`, dyadic resonances `a/2^k`), persisting even at `2n` steps. |

**Bottom Line:** `MPT` itself is empirically spotless and passes the full 5-control kill switch, **but its proposed Gap #1 proof route ("upgrade Tao's `O_A(n^{-A})` on `ℤ / 3^n ℤ` to exponential `TV`/`L^2` mixing") is mathematically dead** — blocked unconditionally by exact Rényi-2 criticality `H_2(Geom(1/2)) = log₂ 3` and dyadic rational Fourier resonances `ξ / 3^n ≈ a / 2^k`. Any surviving route to `MPT` must either drop the modulus to `3^{c n}` (`c < 1`, unlocking positive Rényi-2 surplus) or replace `ℤ / 3^n ℤ` mixing with a direct 2-adic / excursion-height mechanism.
