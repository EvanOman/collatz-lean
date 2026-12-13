# Wave 53 Track 2 — Executable Gate-0 Gauntlet for `CSR` (Critical-Slope Renewal + Ridout)

> **Epistemic Legend:** **`[P]`** = elementary algebraic / modular proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` (exact integer modular arithmetic, exact DP over admissible compositions `E_K`, exact brute-force cross-checks) reproducible via [`scripts/gauntlet_wave53_csr.py`](../../scripts/gauntlet_wave53_csr.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `7.82s`); **`[H]`** = asymptotic / analytic extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0 Gate-0 discipline). Independently audits the surviving Wave 52 Permanent-Theory lead (`CSR`, [`research/autopsies/wave52-continents-10-to-13-and-csr-lead.md`](../autopsies/wave52-continents-10-to-13-and-csr-lead.md) §3) across all five pre-registered Gate-0 criteria, Gap `G1`/`G2`/`G3` stress tests, and control maps (`3n - 1`, `3n + 5`, `5n + 1`).

---

## Executive Verdict: **`ALL 5 GATE-0 CRITERIA PASS` (`7.82s`, Exit `0`)**

`CSR` clears every pre-registered Gate-0 check with wide margin and yields three sharp structural simplifications for the analytical proof effort (`G1`, `G2`, `G3`), while control maps cleanly confirm that `CSR` is a universal `p = 1` wall-crossing theorem for `qn + d` maps (failing global closure Axioms `A1` and `A8`).

| Gate | Pre-Registered Criterion | Exact Measured Result | Status |
|---|---|---|---|
| **Gate 1** | Exact congruence `ξ y_0(w)/3^K ≡ ∑ ξ 2^{-(L-i_j)}/3^{j+1} (mod 1)` + DP exactness for `|E_K|`, `Φ_K`, `U_K` at `L = 16 (K=11)` & `L = 18 (K=12)` | `0` exact `mod 3^K` failures across all `961 + 2,652` words; `|E_K|` exact; `phase_err ≤ 2.66e-15`; normalized `Φ_K` err `≤ 1.15e-15` (raw `≤ 1.10e-12`); `U_K` err `≤ 1.22e-15` `[P]+[C]` | **`PASS`** |
| **Gate 2** | Exponential decay `-log₂ U_K(ξ_0 + t) / L ≥ 0.10` for all `|t| ≤ 8` at `L ≥ 48` (`K = K*(L)`) | Minimum rate across all `L ∈ {48, 64, 80, 96}` and `t ∈ [-8, 8]` is **`0.1112`** (at `L=48, t=7`), rising monotonically to **`0.1431`** at `L=96` (and `0.1558` at `L=128, t=0`) `[C]` | **`PASS`** |
| **Gate 3** | Theorem C dyadic resonance preserved: `U_K(2^{L-2}) > 0.90` at every `L` | `U_K(2^{L-2}) ∈ [0.97615, 0.98525]` across `L = 24..96` (and `0.97440` at `L = 128`) `[P]+[C]` | **`PASS`** |
| **Gate 4** | Exact modular black-segment depth `s_max(K, c_0) ≤ 3 log₂ K` for `K = 32..512`, `c_0 ∈ {1, 3, ..., 15}`, `ε ∈ {1/12, 1/24}` | Both `s_horiz` and slope-`log₂ 3` `s_slope` grow only from **`5` (`K=32`, bound `15.0`)** to **`10` (`K=512`, bound `27.0`)** — `< 0.38 × (3 log₂ K)` `[C]` | **`PASS`** |
| **Gate 5** | 1-Column (`≥ 1/3 - ε/3`) & 2-Column (`≥ 1/9 - ε/9`) White-Wall Lemmas on every maximal black segment | **`0 / 553,411`** fixed-`n` violations (`ε = 1/12, 1/24`, sharp to 5 decimals) AND **`0 / 1,106,804`** shifted-step violations (`Δ ∈ {1, 2}` at `J+1`, `Δ ∈ {2, 3}` at `J+2`) `[P]+[C]` | **`PASS`** |

---

## 1. Gate 1 — Exact Congruence & DP Factorization Verification (`[P]`/`[C]`)

For any admissible parity word `w ∈ E_K` of length `L` and weight `K` (`3^{k_s} > 2^s` for `1 ≤ s ≤ L`, equivalently `3^K > 2^L` and `i_j ≤ B(j) := max{n ≥ 0 : 2^n < 3^j}` for `0 ≤ j < K` with `i_0 = 0, i_1 = 1`), iterating `T(x) = (3^{w_s} x + d w_s)/2` yields `2^L y_0(w) = 3^K x_0(w) + d ∑_{j=0}^{K-1} 2^{i_j} 3^{K-1-j}` (`[P]`). Reducing modulo `3^K` and multiplying by `2^{-L} (mod 3^K)` gives the exact modular identity:
$$y_0(w) \;\equiv\; d \sum_{j=0}^{K-1} \left(2^{-(L - i_j)} \bmod 3^{j+1}\right) 3^{K-1-j} \pmod{3^K} \quad \Longrightarrow \quad \frac{\xi y_0(w)}{3^K} \;\equiv\; d \sum_{j=0}^{K-1} \frac{\xi \cdot \mathrm{inv}(2^{L - i_j}, 3^{j+1})}{3^{j+1}} \pmod{1}.$$
Freeing odd indices `i_1, i_3, ...` while fixing even indices `i_0, i_2, ...` yields independent windows `W_m = [i_{2m} + 1, min(i_{2m+2} - 1, B(2m+1))]` (and `[i_{K-2} + 1, min(L - 1, B(K-1))]` when `K` is even), giving exact `O(K L^2)` DP formulas for `|E_K|`, `Φ_K(ξ)`, and `U_K(ξ) = |E_K|^{-1} ∑_{fixed} ∏_m |G_m|`.

Brute-force verification against literal `L`-step iteration `y_0(w) = T^L(x_0(w))` across **all** admissible words (and tested at `ξ ∈ {1, ξ_0, ξ_0 + 1, ξ_0 - 3, 2^{L-2}}`):

| Map | `L` | `K` | `|E_K|` (BF = DP) | `mod 3^K` Fail | Max Phase Err | Max `Φ_K` Err (Norm) | Max `U_K` Err | `S_+ / S_-` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `3n + 1` | `16` | `11` | `961` | `0 / 961` | `1.78e-15` | `1.10e-12` (`1.15e-15`) | `1.11e-15` | `-13 / +13` | **`PASS`** |
| `3n + 1` | `18` | `12` | `2,652` | `0 / 2,652` | `2.66e-15` | `5.08e-13` (`1.92e-16`) | `1.22e-15` | `+60 / -60` | **`PASS`** |
| `5n + 1` | `16` | `7` | `715` | `0 / 715` | — | `3.32e-14` (`4.64e-17`) | — | — | **`PASS`** |
| `5n + 1` | `18` | `8` | `3,244` | `0 / 3,244` | — | `2.56e-13` (`7.89e-17`) | — | — | **`PASS`** |

*(Exact `3n - 1` duality `y_0^-(w) = 3^K - y_0^+(w)` and `3n + 5` congruence `y_0^{(3n+5)}(w) ≡ 5 y_0^+(w) (mod 3^K)` pass with `0` exceptions on all `961 + 2,652` words.)*

---

## 2. Gate 2, Gate 3 & Gap `G2` — Decay of `U_K(ξ_0 + t)`, Non-Primitive `t`, Shifted `K`, & Dyadic Resonance (`[P]`/`[C]`)

### 2.1 Critical `K = K*(L)` Scaling & Dyadic Resonance (`t ∈ [-8, 8]`)

| `L` | `K*` | `U(ξ_0)` | `|Φ(ξ_0)|/N` | `max_{|t|≤8} U(ξ_0+t)` | Worst `t` | `min rate` (`-log₂ U / L`) | `U(2^{L-2})` | `max_{1≤t≤8} U(t)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `24` | `16` | `9.465e-02` | `7.034e-03` | `1.815e-01` | `8` | `0.1026` | `0.98525` | `1.217e-01` |
| `36` | `23` | `2.964e-02` | `2.981e-05` | `6.531e-02` | `2` | `0.1094` | `0.98288` | `4.222e-02` |
| `48` | `31` | `1.724e-02` | `7.245e-07` | `2.471e-02` | `7` | **`0.1112`** | **`0.98366`** | `1.117e-02` |
| `64` | `41` | `2.168e-03` | `5.774e-09` | `2.168e-03` | `1` | **`0.1383`** | **`0.98080`** | `2.050e-03` |
| `80` | `51` | `2.917e-04` | `1.378e-11` | `3.719e-04` | `-1` | **`0.1424`** | **`0.97867`** | `2.070e-04` |
| `96` | `61` | `3.029e-05` | `4.807e-15` | `7.333e-05` | `-7` | **`0.1431`** | **`0.97615`** | `6.002e-05` |
| `128` | `81` | `9.898e-07` | `1.954e-19` | — | — | `0.1558` (`t=0`) | `0.97440` | — |

- **Boundary-excision frequencies `U(t)` (`1 ≤ t ≤ 8`):** Decay at virtually the same exponential rate (`6.00e-5` at `L = 96`, rate `0.1461`), confirming the smoothed cutoff error in Wave 52 §3 decays exponentially alongside `U(ξ_0 + t)` `[C]`.
- **Free-set parity cross-check with Wave 52 §3:** At even `K` (`L = 24, K = 16`), freeing odd indices (`j = 1, 3, ...`) matches Wave 52 §3 identically (`9.465e-2` vs `9.5e-2`). At odd `K` (`L = 48, 96, 128`), freeing even indices (`j = 2, 4, ..., K-1`, keeping `i_0 = 0, i_1 = 1` fixed) replaces the forced singleton `i_1 = 1` with the unconstrained right endpoint `i_{K-1}`, yielding `U_even_free = 5.368e-3` (`L=48`, rate `0.1571`), `9.670e-6` (`L=96`, rate `0.1735`), and `6.129e-7` (`L=128`, rate `0.1612`) — reproducing every Wave 52 §3 benchmark to full precision `[C]`.
- **Why Gate 3 (`U(2^{L-2}) > 0.97`) holds structurally (`[P]`):** For `ξ = 2^{L-2}` and every `j ≥ 2`, `i_j ≥ 2` and `2^{i_j} < 3^j`, so `ξ · 2^{-(L - i_j)} / 3^{j+1} = 2^{i_j - 2} / 3^{j+1} ∈ (0, 1/12)`. Every term inside every active free window `W_m` points inside a `< 30°` arc, preventing cancellation (Theorem C dyadic resonance).

### 2.2 Gap `G2` Stress Tests — Non-Primitive `3^r ∣ (ξ_0 + t)` & Shifted `K = K*(L) + dK`

1. **Exact conjugate symmetry (`[P]`):** `ξ_0 + (1 - t) = 3^K - (ξ_0 + t) ≡ -(ξ_0 + t) (mod 3^K)`, so `U_K(ξ_0 + t) = U_K(ξ_0 + 1 - t)` identically (verified across all `t ∈ [-8, 8]`: e.g. `t = 0, 1` give `3.029e-5`; `t = -4, 5` with `v_3 = 2` give `4.582e-5`; `t = -7, 8` with `v_3 = 1` give `7.333e-5` at `L = 96`).
2. **Deep non-primitive `3^r ∣ (ξ_0 + t)` (`t = (3^r + 1)/2`, `r = 0..5`):** Zero rate degradation — losing the first `r` columns out of `K` shifts the primitive problem by `r`:
   - `L = 64`: `r = 0..5` rates are `0.138, 0.144, 0.145, 0.140, 0.137, 0.148` (`U ∈ [1.42e-3, 2.31e-3]`) `[C]`.
   - `L = 96`: `r = 0..5` rates are `0.156, 0.156, 0.150, 0.164, 0.154, 0.156` (`U ∈ [1.80e-5, 4.58e-5]`) `[C]`.
3. **Shifted `K = K*(L) + dK` and Exact Exponential Pinning of `K - K*` on `E_1` (`[P]+[C]`):**

| `L` | `dK = 0` (`|E_K|/|E_1|`, min rate) | `dK = 1` | `dK = 2` | `dK = 4` | `dK = max(6, ⌊0.1 L⌋)` |
|---:|---|---|---|---|---|
| `48` | `24.95%`, `0.1112` | `29.95%`, `0.1201` | `21.84%`, `0.1006` | `6.32%`, `0.0995` | `dK=6`: `1.02%`, `0.0947` |
| `64` | `22.20%`, `0.1383` | `27.76%`, `0.1437` | `21.75%`, `0.1407` | `7.76%`, `0.1273` | `dK=6`: `1.70%`, `0.1088` |
| `80` | `19.98%`, `0.1424` | `26.05%`, `0.1391` | `21.64%`, `0.1331` | `8.79%`, `0.1369` | `dK=8`: `0.44%`, `0.1215` |
| `96` | `17.76%`, `0.1431` | `24.75%`, `0.1508` | `21.76%`, `0.1441` | `9.59%`, `0.1335` | `dK=9`: `0.27%`, `0.1247` |

**Key Gap `G2` Simplification (`[P]+[C]`):** Because the critical slope `q = 1 / log₂ 3 ≈ 0.6309 > 1/2` gives a fair walk negative drift relative to the admissibility barrier, conditioning on `E_1` pins `dK = K - K*(L)` to an **`O(1)` exponential tail** (`~ ((1-q)/q)^{dK} = 0.585^{dK}`, with `> 99.7%` of `|E_1|` inside `dK ≤ 9` at `L = 96`). Thus Gap `G2` does **not** need linear-range uniformity `K ∈ [K*, K* + κ L]`; `dK ≤ O(log L)` suffices, where the worst-case decay rate at `L = 96` stays `≥ 0.1247`!

---

## 3. Gate 4, Gate 5 & Gap `G3` — Exact Modular Black Segments, 2-Column White-Wall, & `j`-Bit Scaling (`[P]`/`[C]`)

### 3.1 Exact Lattice Scan (`K = 32..512`, `c_0 ∈ {1, 3, ..., 15}`, `n ∈ [1, ⌊K log₂ 3⌋]`)

*(Note on `n = 0`: In Collatz, `i_j ≤ L - 1`, so `n = L - i_j ≥ 1` — and `n = L - i_j + 1 ≥ 2` for `ξ_0 + t` — strictly excluding the degenerate pole `v(0, J) = c_0 / 3^J → 0` `[P]`.)*

| `ε` | `K` | `3 log₂ K` | `max_{c_0} s_horiz` | `max_{c_0} s_slope` (`Δn ∈ {1,2}`) | `max_{c_0} s_any` (`n' < n`) | Corridor Black Frac (`|n - J log₂ 3| ≤ 3√L`) | Random `2ε` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `1/12` | `32` | `15.00` | **`5`** | **`5`** | `30` | `0.1673` | `0.1667` |
| `1/12` | `64` | `18.00` | **`7`** | **`7`** | `62` | `0.1609` | `0.1667` |
| `1/12` | `128` | `21.00` | **`8`** | **`8`** | `118` | `0.1618` | `0.1667` |
| `1/12` | `256` | `24.00` | **`9`** | **`9`** | `130` | `0.1639` | `0.1667` |
| `1/12` | `512` | `27.00` | **`10`** | **`10`** | `130` | `0.1651` | `0.1667` |
| `1/24` | `32` | `15.00` | **`5`** | **`5`** | `30` | `0.0892` | `0.0833` |
| `1/24` | `64` | `18.00` | **`6`** | **`6`** | `60` | `0.0789` | `0.0833` |
| `1/24` | `128` | `21.00` | **`7`** | **`7`** | `75` | `0.0786` | `0.0833` |
| `1/24` | `256` | `24.00` | **`8`** | **`8`** | `75` | `0.0802` | `0.0833` |
| `1/24` | `512` | `27.00` | **`10`** | **`10`** | `77` | `0.0817` | `0.0833` |

- **Critical distinction for Gap `G1`:** Single black triangles (`s_horiz`) and slope-`log₂ 3` chains (`s_slope`, `Δi ∈ {1, 2}`) are **identical** (`5, 7, 8, 9, 10` vs `1.262 log₂ K` pigeonhole scale), never exceeding `10` up to `K = 512`. By contrast, unconstrained arbitrary jumps (`s_any`, ignoring the admissibility budget `∑ Δi < L`) can cherry-pick one black site per column by jumping `~1/(2ε) ≈ 6` (or `12`) rows per step (`811/6 ≈ 135`, matching `130`; `811/12 ≈ 68`, matching `77`). This confirms that any Gap `G1` exit argument must use the path's finite `Δi` budget (average step `log₂ 3 ≈ 1.585`) rather than arbitrary monotone chains `[C]`.

### 3.2 Gate 5 — Exact 1-Column, 2-Column, & Shifted White-Wall Lemma (`[P]`/`[C]`)

**Elementary Proof of the Shifted 2-Column White-Wall Lemma (`[P]`):**
Because `v(n, J + 1) = (v(n, J) + d_J) / 3` (`d_J ∈ {0, 1, 2}`) and `v(n - Δ, J) = {2^Δ v(n, J)}`, if `(n, J)` ends a maximal black segment (`‖v(n, J)‖ < ε`, `‖v(n, J + 1)‖ ≥ ε`), then `v(n, J + 1) = a/3 + δ` (`a ∈ {1, 2}`, `|δ| < ε/3`) and `v(n, J + 2) = b/9 + δ/3` (`b = a + 3 d_{J+1} ∈ {1, 2, 4, 5, 7, 8}`, `3 ∤ b`). Since `gcd(2, 9) = 1`, for every shift `Δ ≥ 0` with `2^Δ ε < 1`:
$$\|v(n - \Delta, J + 1)\| \;\ge\; \frac{1}{3} - \frac{2^\Delta \varepsilon}{3}, \qquad \|v(n - \Delta, J + 2)\| \;\ge\; \frac{1}{9} - \frac{2^\Delta \varepsilon}{9}.$$
In particular, at `ε = 1/12` (or `1/24`), the white wall has **thickness `≥ 2` columns** even under typical Collatz steps `Δ ∈ {1, 2}` at `J+1` and `Δ ∈ {2, 3}` at `J+2`, **automatically guaranteeing that at least one of `{J+1, J+2}` is a FREE odd index `2m + 1` with strictly non-zero phase** (`‖v‖ ≥ 1/27` at `ε = 1/12, Δ = 3`; `‖v‖ ≥ 2/27` at `ε = 1/24, Δ = 3`)!

| `ε` | Fixed-`n` Col `+1` Viol (Min `‖v‖` vs Bound) | Fixed-`n` Col `+2` Viol (Min `‖v‖` vs Bound) | Shifted Col `+1` (`Δ ∈ {1,2}`) | Shifted Col `+2` (`Δ ∈ {2,3}`) |
|---|---|---|---|---|
| `1/12` | **`0 / 368,717`** (`0.30556` vs `11/36 = 0.30556`) | **`0 / 368,717`** (`0.10185` vs `11/108 = 0.10185`) | **`0 / 737,425`** | **`0 / 737,418`** |
| `1/24` | **`0 / 184,694`** (`0.31944` vs `23/72 = 0.31944`) | **`0 / 184,694`** (`0.10648` vs `23/216 = 0.10648`) | **`0 / 369,379`** | **`0 / 369,373`** |

### 3.3 Gap `G3` Scaling Probe — `j`-Bit Continuation (`c_0 = 2^j r ± 1`, `U_K(ξ_j)`) (`[C]`)

Testing `c_0 ∈ {2^j + 1, 2^j - 1, 3·2^j + 1}` across `j = 1..20` (`ε = 1/12`) and exact DP `U_K(ξ_j)` at `ξ_j = round(3^K · a / 2^j)` across `j = 1..16`:

| `j` | `K=128` `s_h / s_slp` | `K=128` `corr / anti` | `K=256` `s_h / s_slp` | `K=256` `corr / anti` | `U_{48}(ξ_j)` (`a=1`, rate) | `U_{64}(ξ_j)` (`a=1`, rate) | `U_{80}(ξ_j)` (`a=1`, rate) | `|Φ_{80}|/N` |
|---:|---:|---:|---:|---:|---|---|---|---:|
| `1` | `7 / 7` | `0.1623 / 0.1673` | `9 / 9` | `0.1628 / 0.1694` | `1.724e-2` (`0.1220`) | `2.168e-3` (`0.1383`) | `2.917e-4` (`0.1468`) | `1.38e-11` |
| `2` | `8 / 8` | `0.1626 / 0.1658` | `9 / 9` | `0.1658 / 0.1664` | `8.817e-3` (`0.1422`) | `1.419e-3` (`0.1478`) | `2.822e-4` (`0.1474`) | `8.65e-11` |
| `4` | `8 / 8` | `0.1653 / 0.1608` | `9 / 9` | `0.1659 / 0.1638` | `1.049e-2` (`0.1370`) | `2.005e-3` (`0.1400`) | `1.037e-4` (`0.1654`) | `3.61e-12` |
| `8` | `8 / 8` | `0.1670 / 0.1690` | `11 / 11` | `0.1657 / 0.1674` | `1.962e-2` (`0.1182`) | `1.800e-3` (`0.1425`) | `2.564e-4` (`0.1491`) | `3.42e-11` |
| `12` | `9 / 9` | `0.1656 / 0.1646` | `10 / 10` | `0.1654 / 0.1671` | `3.970e-3` (`0.1662`) | `1.673e-3` (`0.1441`) | `2.707e-4` (`0.1481`) | `1.67e-11` |
| `16` | `8 / 8` | `0.1658 / 0.1638` | `8 / 8` | `0.1616 / 0.1646` | `7.284e-3` (`0.1479`) | `1.266e-3` (`0.1504`) | `1.654e-4` (`0.1570`) | `7.63e-12` |
| `20` | `7 / 7` | `0.1567 / 0.1667` | `9 / 9` | `0.1629 / 0.1636` | — | — | — | — |

*(High-numerator `a = 2^{j-1} - 1` behaves identically: e.g. `j = 16, a = 32767` gives `U_{80} = 1.575e-4`, rate `0.1579`, `|Φ_{80}|/N = 1.19e-12`.)*
**Gap `G3` Verdict (`[C]+[H]`):** Neither `s_max` nor corridor black density nor the exponential decay rate of `U_K(ξ_j)` shows **any** visible degradation from `j = 1` all the way to `j = 16..20` (`j ≈ L/3` at `L = 48`). Empirically, CSR clears fixed-`j` continuation effortlessly and appears capable of supporting `j(L) → ∞` (pushing past `p = 1`) once Ridout is replaced by an effective bound (`G3`).

---

## 4. Gap `G1` Exact Diagnostics & Control Maps (`[P]`/`[C]`)

### 4.1 Exact Ballot Height `h_s = k_s - s / log₂ 3` & Free-Window Cancelling Distribution on `E_{K*}`

Computed by exact DP (zero sampling noise) over all `|E_{K*}|` paths (`C90 := #{free m : |G_m|/|W_m| ≤ 0.90}` at `ξ_0`):

| `L` | `K*` | `h_L(E_K)` | `E[h_L \| E_1]` (`sd`) | `E[h_{L/2} \| E_K]` (`P10/50/90`) | `untrunc` | `|W_m| ≥ 2` | `E|W_m|` | `E[C90]` (`sd`) | `P01/05/50/95` | `P(C90 ≤ n_fr/4)` | `E[gain]/L` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `48` | `31` | `0.715` | `2.317` (`1.435`) | `2.514` (`0.86/2.86/3.86`) | `93.43%` | `56.18%` | `1.988` | `6.26` (`1.34`) | `3/4/6/8` | `1.63e-2` | `0.1567` |
| `64` | `41` | `0.620` | `2.434` (`1.588`) | `2.912` (`1.81/2.81/4.81`) | `95.11%` | `57.39%` | `2.039` | `9.19` (`1.55`) | `6/7/9/12` | `7.29e-3` | `0.1824` |
| `96` | `61` | `0.431` | `2.593` (`1.803`) | `3.592` (`1.72/3.72/5.72`) | `97.15%` | `58.68%` | `2.092` | `14.20` (`1.96`) | `10/11/14/17` | **`2.08e-4`** | `0.2071` |

- **Brownian-excursion clearance (`[C]+[H]`):** Midpoint height `E[h_{L/2} | E_{K*}]` grows as `~0.37 √L`, pushing the interior path away from the admissibility ceiling so `untrunc → 100%` (`97.15%` by `L = 96`), while `|W_m| ≥ 2` (`58.68%`) and `E|W_m|` (`2.092`) converge cleanly to their unconstrained geometric limits `1 - (1/log₂ 3)^2 = 60.19%` and `2 log₂ 3 - 1 = 2.170`.
- **Large-deviation tail (`[C]`):** The fraction of paths with `≤ n_free / 4` cancelling windows collapses by `78×` from `L = 48` (`1.63e-2`) to `L = 96` (`2.08e-4`), and the Jensen gap `E[-log₂(|G|/|W|)]/L - (-log₂ U)/L = 0.2071 - 0.1564 = 0.0507` at `L = 96` quantifies the exact variance cost.

### 4.2 Controls: `3n - 1`, `3n + 5`, and `5n + 1` (Critical Slope `log₂ 5`) (`[P]`/`[C]`)

| `L` | `3n + 1` `U(ξ_0)` | `3n - 1` Diff (`|Φ|/N + U`) | `3n + 5` `U(ξ_0)` (rate) | `5n + 1` `K_5*` | `5n + 1` `U(ξ_0)` (rate) | `5n + 1` `U(2^{L-2})` | `5n + 1` `U(2^{L-1})` |
|---:|---:|---:|---|---:|---|---:|---:|
| `24` | `9.465e-02` | `4.34e-18` | `1.275e-01` (`0.1238`) | `11` | `3.851e-02` (`0.1958`) | `0.43488` | `0.98147` |
| `36` | `2.964e-02` | `1.05e-17` | `2.308e-02` (`0.1510`) | `16` | `1.632e-02` (`0.1649`) | `0.45059` | `0.97240` |
| `48` | `1.724e-02` | `6.94e-18` | `6.046e-03` (`0.1535`) | `21` | `2.014e-03` (`0.1866`) | `0.45853` | `0.97065` |
| `64` | `2.168e-03` | `8.67e-19` | `5.887e-04` (`0.1677`) | `28` | `2.209e-04` (`0.1898`) | `0.46440` | `0.96484` |
| `80` | `2.917e-04` | `1.63e-19` | `6.876e-05` (`0.1729`) | `35` | `4.881e-05` (`0.1790`) | `0.46918` | `0.97178` |
| `96` | `3.029e-05` | `3.39e-21` | `5.148e-05` (`0.1484`) | `42` | `3.838e-06` (`0.1874`) | `0.47005` | `0.95800` |

- **`3n - 1` (`[P]+[C]`):** Exact sign-blindness `|Φ_-| = |Φ_+|`, `U_- = U_+` to machine precision (`≤ 4.3e-18`), and `S_-(L) = -S_+(L)`.
- **`3n + 5` (`[P]+[C]`):** Satisfies `5 ξ_0 ≡ ξ_0 - 2 (mod 3^K)` identically, so `U^{(3n+5)}(ξ_0) = U^{(3n+1)}(ξ_0 - 2)` decays exponentially at `0.124–0.173` bits/step.
- **`5n + 1` (`[P]+[C]`):** Decays even faster (`rate ≈ 0.187`) because lower critical odd density `1/log₂ 5 ≈ 0.431` yields wider free windows. Its exact dyadic resonance sits at `ξ = 2^{L-1}` (`U ∈ [0.958, 0.981]`) rather than `2^{L-2}` (`~0.46`), because `B_5(1) = ⌊log₂ 5⌋ = 2` makes `i_1 ∈ {1, 2}` a non-singleton cancelling window at `2^{L-2}` (`2^{-1}/25 = 13/25` vs `1/25`) whereas `B_3(1) = 1` pins `i_1 = 1` in `3n + 1`.

**Epistemic Boundary (`[P]+[C]`):** All five Gate-0 criteria **PASS**, establishing `CSR` as a verified Stage-1 Permanent-Theory benchmark lead for proving `S(L) = o(|E_1|)` and fixed-`j` continuation equidistribution past Terras's `p = 1` ceiling across `qn + d` maps — while simultaneously confirming via controls (`3n - 1`, `3n + 5`, `5n + 1`) that `CSR` is **not** a global `Collatz.Conjecture` closure engine.
