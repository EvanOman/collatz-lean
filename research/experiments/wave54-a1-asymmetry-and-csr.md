# Wave 54 Track 2 — `CSR` Stage-2 Numerical Support Checks & Wild Axiom-`A1` Asymmetry Hunt

> **Epistemic Legend:** **`[P]`** = elementary exact algebraic / modular proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` reproducible via [`scripts/gauntlet_wave54_a1_asymmetry_and_csr.py`](../../scripts/gauntlet_wave54_a1_asymmetry_and_csr.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `6.69s`); **`[H]`** = asymptotic / structural extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-2 discipline). Combines (A) exact Stage-2 numerical support checks for the `CSR` wall-crossing engine ([`research/engines/csr-p1-wall-crossing.md`](../engines/csr-p1-wall-crossing.md)) with (B) an exhaustive five-observable hunt for genuine Axiom-`A1` asymmetries breaking both `n ↦ -n` and Wave 52's `L8` particle–hole duality (`~(3n + 1) = 3(~n) + 1`).

---

## Executive Verdict (`6.69s`, Exit `0`)

1. **Part A (`CSR` Stage-2 Support) — `ALL CHECKS PASS` + Two Sharp Referee Upgrades:**
   - **Stronger Edge Theorem (`[P]+[C]`):** Not only does $Q(w)/3^K \le K/3$ hold universally (empirical max $\approx 0.74\,K/3$ across `L = 10..18`), we obtain a **1-line exact proof** that **$1 \le y_0(w) \le 3^K - 1$ for EVERY word $w \in \{0,1\}^L \setminus \{0^L\}$** — so `#{w ∈ E_K : y_0(w) ≥ 3^K} = 0` **identically** (`0 / 16,651` across all `E_1(L)`, `L = 10..18`), eliminating the `y_0 ≥ 3^K` edge-excision case altogether!
   - **Free-Index Convention Reconciled (`[P]+[C]`):** Wave 52's numbers (`9.5e-2, 5.4e-3, 9.7e-6, 6.1e-7`) correspond exactly to freeing `K-1, K-3, ...` from the right (`U_odd` at even `K`, `U_even` at odd `K`), gaining `1` extra active free window at odd `K` (`1.6–3.2×` tighter constant, identical exponential decay rate `0.156–0.174`).
   - **Lemmas `D1`, `D2`, & Gap Floor Confirmed (`[P]+[C]`):** Across `N = 500` exact-DP-sampled uniform `E_{K*}` paths at `L ∈ {128, 256, 512}`, `ε = 2^{-6}`, `c ∈ {-1, 3, 7}`: **`0 / 14,491`** violations of Lemma `D1`; actual black-landing unclean-exit rate is **`17 / 12,742 = 0.00133`** (`36×` below $\epsilon_J(M=5) = 0.04793$); and exact `min_state P(G_m ≥ 3 | past)` stays strictly **`≥ 0.1610`** globally across the entire DP state space (`≥ 0.1660` across visited bulk states). **Referee indexing note:** for the conservative `κ ≠ 0 ∧ G > 5` envelope (`G ≥ 2 + 4`, measured `0.0427–0.0676`, matching `P_iid(G ≥ 6) = 0.06538`), the sharp index in $\epsilon_J = (M+2)q^M$ is **`M = 4`** (`0.11132`), not `M = 5` (`0.04793`).
2. **Part B (Wild Axiom-`A1` Asymmetry Hunt) — `NULL IN THE BULK; PURE O(1) BOUNDARY PHYSICS`:**
   Across all five genuinely `A1`-breaking observables (`L = 12..20`, `x < 2^{20}`, `K = 2..16`, `d = 1..28`), **`3n + 1` and `3n - 1` are quantitatively indistinguishable in the bulk**. Every measured difference reduces completely to `O(1)` boundary-layer effects:
   - **Obs 1 (Stopping Time):** **`0 / 1,048,574`** Archimedean shift (`arch_+ = arch_- = 0` at every `(L, p)`!); `|z| = 3–8` swings at `p ≥ 2` are 100% 2-adic finite-window variance of sign-symmetric `σ_coeff`.
   - **Obs 2 (Carries / Popcount / Runs under `L8`):** Identical bulk slopes (`E[Δpop] = -1/3`, `E[Δruns] = 0`, `2/3` carries/bit), separated only by exact `O(1)` LSB carry-in polarity (`c_0 = 1 vs 0`: `Var_- - Var_+ = +2/3`, `cTot+ - cTot- = +2`, and opposite-sign `E_1` 1-step popcount relaxation `-0.31` vs `+0.64`).
   - **Obs 3 (Peak Excursions):** Identical bulk tails (`P(>2x) = 0.4250 vs 0.4238`, `P(>10x) = 0.0793 vs 0.0800`); `Q99` / `P(>100x)` excess on `3n - 1` is accounted for `100%` by two coalesced trajectory peaks in `basin 5`.
   - **Obs 4 (`Q(a)/|D|` Spectrum):** Zero new primitive cycles on either side (`K = 2..16`), identical mod-`|D|` uniformity at convergents (`TV = 0.176 vs 0.185`), and only convexity (`D_+ + 2 D_- = 3^K`) plus small-convergent accidents (`{5, 17}` at `K = 2, 7`).
   - **Obs 5 (Preimage Tree):** Identical Perron–Frobenius branching eigenvalue **`4/3`** (`1.334 vs 1.333`); the `9.16×` strict-tree prefactor gap (`0.898 vs 8.227`) is purely cycle-root multiplicity (`1` vs `11` exits at `d = 1`) and `0 mod 3` early dead ends, while natural basin densities split almost evenly (`32.8% : 32.3% : 34.8%`).

---

## Part A — `CSR` Stage-2 Numerical Support Checks (`[P]`/`[C]`)

### A1. Exact `Q(w)/3^K ≤ K/3` & Exact `y_0(w) < 3^K` Theorem (`L = 10..18`)

- **Exact 2-line proof of `Q(w)/3^K ≤ K/3` (`[P]`):** For every admissible $w \in E_K$, $i_0 = 0$ and $2^{i_j} < 3^j$ for $1 \le j \le K-1$, hence
  $$\frac{Q(w)}{3^K} \;=\; \frac{1}{3} \sum_{j=0}^{K-1} \frac{2^{i_j}}{3^j} \;<\; \frac{K}{3} \qquad (K \ge 2).$$
  The greedy boundary word $i_j = \lfloor j \log_2 3 \rfloor$ averages $2^{-\{j \log_2 3\}} \approx \frac{1}{2\ln 2} = 0.7213$, placing $\max_{w \in E_K} (Q(w)/3^K) / (K/3) \approx 0.738\text{–}0.763$.
- **Stronger 1-line proof that `#{w ∈ E_K : y_0(w) ≥ 3^K} = 0` identically (`[P]`):** For every $x_0 \in [1, 2^L - 1]$, setting $m = 2^L - x_0 \in [1, 2^L - 1]$ yields the exact identity $y_0^+(x_0) + y_0^-(m) = 3^K$ (same $L$-step parity word $w$). Since $T_-(\mathbb{Z}_{\ge 1}) \subseteq \mathbb{Z}_{\ge 1}$ (`(3·1 - 1)/2 = 1`), we have $y_0^-(m) \ge 1$ unconditionally, hence **$1 \le y_0^+(x_0) \le 3^K - 1$ for every $w \in E_K$ and every $L \ge 1$**. No `y_0 ≥ 3^K` edge excision is needed at all for `3n + 1`!

| `L` | `K*` | `|E_{K*}|` | `max Q / 3^{K*}` | `K* / 3` | Ratio | `#{E_{K*}: y_0 ≥ 3^{K*}}` | `|E_1(L)|` | `#{E_1: y_0 ≥ 3^K}` | `max_{E_1} (Q/3^K)/(K/3)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `10` | `7` | `30` | `1.722451` | `2.3333` | `0.7382` | **`0`** | `64` | **`0`** | `0.738193` |
| `12` | `8` | `85` | `2.034598` | `2.6667` | `0.7630` | **`0`** | `226` | **`0`** | `0.762974` |
| `14` | `9` | `173` | `2.242697` | `3.0000` | `0.7476` | **`0`** | `734` | **`0`** | `0.747566` |
| `16` | `11` | `961` | `2.705138` | `3.6667` | `0.7378` | **`0`** | `2,114` | **`0`** | `0.737765` |
| `18` | `12` | `2,652` | `2.951773` | `4.0000` | `0.7379` | **`0`** | `7,495` | **`0`** | `0.737943` |

*(Verified identically across all `L = 10, 11, ..., 18`; `0 / 16,651` exceptions in `E_1(L)`.)*

### A2. Exact Reconciliation of `U_K(ξ_0)` — Odd-Free vs Even-Free (`L = 24, 48, 96, 128`)

Because `i_0 = 0` and `i_1 = 1` are both forced (`B(1) = 1`), odd-free (`j = 1, 3, 5, ...`) has `⌊(K - 2)/2⌋` active non-singleton windows (`j = 1` is a singleton), while even-free (`j = 2, 4, 6, ...`) has `⌊(K - 1)/2⌋` active windows — **one extra active window** (specifically the right-unbounded endpoint `i_{K-1}`) whenever `K` is odd. Wave 52 §3 freed `K - 1, K - 3, ...` from the right, matching `U_odd` at even `K` (`L = 24`) and `U_even` at odd `K` (`L = 48, 96, 128`) to full precision:

| `L` | `K*` (parity) | Active Odd / Even | `|Φ_K(ξ_0)| / |E_K|` | `U_odd(ξ_0)` (rate) | `U_even(ξ_0)` (rate) | `U_odd / U_even` | Wave 52 §3 Match |
|---:|---|---:|---:|---|---|---:|---|
| `24` | `16` (even) | `7 / 7` | `7.034e-03` | `9.465e-02` (`0.1417`) | `9.895e-02` (`0.1390`) | `0.957` | `U_odd` (`9.5e-2`) |
| `48` | `31` (odd) | `14 / 15` | `7.245e-07` | `1.724e-02` (`0.1220`) | `5.368e-03` (`0.1571`) | `3.212` | `U_even` (`5.4e-3`) |
| `96` | `61` (odd) | `29 / 30` | `4.807e-15` | `3.029e-05` (`0.1564`) | `9.670e-06` (`0.1735`) | `3.132` | `U_even` (`9.7e-6`) |
| `128` | `81` (odd) | `39 / 40` | `1.954e-19` | `9.898e-07` (`0.1558`) | `6.129e-07` (`0.1612`) | `1.615` | `U_even` (`6.1e-7`) |

### A3. Exact-DP Sampling Verification of Lemmas `D1` & `D2` and `min_state P(G_m ≥ 3 | past)` (`[C]`)

Using `O(K L)` exact backward DP over the even-indexed skeleton of `E_{K*}`, we drew `N = 500` exact uniform paths at `L ∈ {128, 256, 512}`, `ε = 2^{-6}`, `c ∈ {-1, 3, 7}`. Reference constants: $\alpha = 1/\log_2 3 = 0.63093$, $q = 1 - \alpha = 0.36907$, $P_{\mathrm{iid}}(G \ge 3) = 0.60193$, $P_{\mathrm{iid}}(G \ge 6) = 0.06538$, $\epsilon_J(M=4) = 6 q^4 = 0.11132$, $\epsilon_J(M=5) = 7 q^5 = 0.04793$.

| `L` (`K*`) | `c` | Black Visits | Exits (`κ≠0 / κ=0`) | `D1` Viol | Actual Unclean (`A_{m+1}` black) | Envelope `κ≠0 ∧ G > 5` | Bulk `P(G≥3)` mean / vis min / DP min (all `m≥1`) |
|---|---:|---:|---:|---:|---:|---:|---|
| `128` (`81`) | `-1` | `630` | `627` (`622 / 5`) | **`0 / 630`** | `0 / 627` (`0.00000`) | `36 / 622` (`0.05788`) | `0.5812` / **`0.1669`** / **`0.1669`** (`0.1656`) |
| `128` (`81`) | `+3` | `266` | `266` (`266 / 0`) | **`0 / 266`** | `0 / 266` (`0.00000`) | `14 / 266` (`0.05263`) | — |
| `128` (`81`) | `+7` | `1,003` | `891` (`867 / 24`) | **`0 / 1,003`** | `4 / 891` (`0.00449`) | `37 / 867` (`0.04268`) | — |
| `256` (`162`) | `-1` | `756` | `680` (`660 / 20`) | **`0 / 756`** | `0 / 680` (`0.00000`) | `32 / 660` (`0.04848`) | `0.5862` / **`0.1678`** / **`0.1678`** (`0.1624`) |
| `256` (`162`) | `+3` | `401` | `388` (`387 / 1`) | **`0 / 401`** | `0 / 388` (`0.00000`) | `20 / 387` (`0.05168`) | — |
| `256` (`162`) | `+7` | `1,376` | `1,272` (`1,243 / 29`) | **`0 / 1,376`** | `1 / 1,272` (`0.00079`) | `84 / 1,243` (`0.06758`) | — |
| `512` (`324`) | `-1` | `3,680` | `3,078` (`2,952 / 126`) | **`0 / 3,680`** | `6 / 3,078` (`0.00195`) | `151 / 2,952` (`0.05115`) | `0.5908` / **`0.1660`** / **`0.1615`** (`0.1610`) |
| `512` (`324`) | `+3` | `2,962` | `2,538` (`2,447 / 91`) | **`0 / 2,962`** | `6 / 2,538` (`0.00236`) | `137 / 2,447` (`0.05599`) | — |
| `512` (`324`) | `+7` | `3,417` | `3,002` (`2,941 / 61`) | **`0 / 3,417`** | `0 / 3,002` (`0.00000`) | `141 / 2,941` (`0.04794`) | — |

- **Takeaways (`[P]+[C]`):** (1) Lemma `D1` has **`0 / 14,491`** violations. (2) Pooled actual unclean-exit rate is **`17 / 12,742 = 0.001334`**, `36×` below $\epsilon_J(M=5) = 0.04793$. (3) **Stage-2 indexing flag:** under $P(G = g) = (g - 1)\alpha^2 q^{g-2}$ ($g \ge 2$), $P(G \ge g_0 + M \mid G \ge g_0) \le (1 + M\alpha) q^M < (M + 2) q^M$; for $\kappa \neq 0$ ($g_0 = 2$) at $\varepsilon = 2^{-6}$, $G \ge 6 = 2 + 4$ corresponds to **`M = 4`** ($\epsilon_J = 0.11132$), which rigorously dominates both $P_{\mathrm{iid}}(G \ge 6) = 0.06538$ and every measured envelope rate (`0.0427–0.0676`). (4) Exact `min_state P(G_m ≥ 3 | past)` stays **`≥ 0.1610`** across every reachable interior state (`m ≥ 1`), confirming the `≥ 0.16` floor globally!

---

## Part B — Wild Axiom-`A1` Asymmetry Hunt (`3n + 1` vs `3n - 1` + Controls)

### B1. Observable 1 — True Archimedean Stopping-Time Excess `Δ_σ(L, p)` (`[P]`/`[C]`)

Comparing `obs_+ := #{2 ≤ x < 2^L : σ_+(x) > pL}` vs `obs_-` (with and without `{5, 17}`) AND directly decomposing each against the sign-symmetric coefficient stopping time `coeff_± := #{2 ≤ x < 2^L : σ_coeff^±(x) > pL}` (`arch_± := obs_± - coeff_±`):

| `L` | `p` | `thr` | `obs_+` | `obs_-` (`-{5,17}`) | `Δ(exc)` | `z(exc)` | `coeff_+` / `coeff_-` | `arch_+` / `arch_-` | Controls `3n+5` / `5n+1` / `𝔽_2[t](b=1,13)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `12` | `1` | `12` | `226` | `225` (`223`) | `+3` | `+0.200` | `226 / 225` | **`0 / 0`** | `229 / 1,010 / (0, 1)` |
| `12` | `4` | `48` | `15` | `8` (`6`) | `+9` | `+2.324` | `15 / 8` | **`0 / 0`** | `21 / 784 / (0, 1)` |
| `14` | `3` | `42` | `89` | `69` (`67`) | `+22` | `+2.332` | `89 / 69` | **`0 / 0`** | `97 / 3,193 / (0, 1)` |
| `14` | `4` | `56` | `29` | `12` (`10`) | `+19` | `+3.528` | `29 / 12` | **`0 / 0`** | `45 / 3,091 / (0, 1)` |
| `16` | `1` | `16` | `2,114` | `2,113` (`2,111`) | `+3` | `+0.065` | `2,114 / 2,113` | **`0 / 0`** | `2,118 / 15,322 / (0, 1)` |
| `16` | `6` | `96` | `9` | `35` (`33`) | `-24` | `-8.000` | `9 / 35` | **`0 / 0`** | `30 / 11,837 / (0, 1)` |
| `18` | `4` | `72` | `221` | `313` (`311`) | `-90` | `-6.054` | `221 / 313` | **`0 / 0`** | — |
| `20` | `1` | `20` | `27,328` | `27,327` (`27,325`) | `+3` | `+0.018` | `27,328 / 27,327` | **`0 / 0`** | — |
| `20` | `2` | `40` | `5,918` | `6,166` (`6,164`) | `-246` | `-3.198` | `5,918 / 6,166` | **`0 / 0`** | — |
| `20` | `3` | `60` | `1,882` | `2,108` (`2,106`) | `-224` | `-5.163` | `1,882 / 2,108` | **`0 / 0`** | — |
| `20` | `4` | `80` | `647` | `785` (`783`) | `-136` | `-5.347` | `647 / 785` | **`0 / 0`** | — |
| `20` | `6` | `120` | `76` | `83` (`81`) | `-5` | `-0.574` | `76 / 83` | **`0 / 0`** | — |

**Verdict (Obs 1 — `NULL`):** Across **all `25` `(L, p)` pairs** and all `1,048,574` integers `2 ≤ x < 2^{20}`, **`arch_+ = arch_- = 0` identically**! At `p = 1`, `obs_+ = |E_1(L)|` and `obs_-(exc) = |E_1(L)| - 3` (solely `x = 1, 5, 17`). At `p ≥ 2`, the eye-catching `z = +3.5` (`L=14`) and `z = -5.3` (`L=20`) swings are **100% present already in the sign-symmetric coefficient stopping time `σ_coeff`** — finite-window 2-adic sampling variance between `[2, 2^L)` and `[-2^L+1, -2]` of a `2^{pL}`-periodic clustered indicator (`0.000%` Archimedean `+Q` vs `-Q` effect).

### B2. Observable 2 — Bit-Carry Avalanche, Popcount & Run-Count Asymmetry under `L8` (`[P]`/`[C]`)

| Domain | Observable | `3n + 1` | `3n - 1` | Exact Diff / Interpretation | Controls (`3n+5` / `5n+1` / `𝔽_2[t]`) |
|---|---|---:|---:|---|---|
| All odd `< 2^{18}` (`N=131,072`) | `Syr` `Δpop` mean (var) | `-0.33333` (`5.0000`) | `-0.33334` (`5.6667`) | Mean `0`, **`Var_- - Var_+ = +2/3`** (`c_0` LSB coupling) | `-0.3333 / +0.0000 / -0.5000` |
| All odd `< 2^{18}` | `Syr` / `1-step T` `Δruns` | `+0.00002` / `+0.50002` | `+0.00000` / `+0.50000` | Identical (`0` and `+1/2`) | `+0.0000 / +0.2000 / -0.5000` |
| All odd `< 2^{18}` | Carries `tot` / `max` (`glob`) | `10.8333` / `7.4957` (`19`) | `8.8333` / `6.5697` (`18`) | **`Δtot = +2.0000` exact** (`[P]`: `c_0 = 1 vs 0`) | — |
| MSB `[2^{17}, 2^{18})` (`N=65,536`) | `Syr` `Δpop` mean (var) | `-0.33333` (`5.3333`) | `-0.33334` (`6.0000`) | Mean `0`, **`Var_- - Var_+ = +2/3`** | — |
| MSB ovf `≥ 2^{19}` (`n=43,691`) | Carries `max` / `top` (`glob`) | `8.1352` / `5.9999` (`19`) | `7.3732` / `5.8677` (`18`) | Constant `O(1)` shift from LSB carry-in | — |
| `E_1(12)` (`226` words) | `E[pop_x]` / `dPop_S` / `dRun_S` | `7.841 / -0.279 / +1.097` | `5.159 / +0.597 / +0.752` | `E[pop_x+] + E[pop_x-] = L + 1` (`L8`) | `cTot: 9.12 vs 3.56` |
| `E_1(16)` (`2,114` words) | `E[pop_x]` / `dPop_S` / `dRun_S` | `9.928 / -0.301 / +1.120` | `7.072 / +0.631 / +0.747` | Opposite-sign 1-step relaxation (`O(1)` LSB bias) | `cTot: 11.23 vs 5.44` |
| `E_1(18)` (`7,495` words) | `E[pop_x]` / `dPop_S` / `dRun_S` | `10.950 / -0.306 / +1.120` | `8.050 / +0.638 / +0.751` | Same `0.500` bit-density slope; `cTot: 12.26 vs 6.41` | `cMax: 8.93 vs 5.28` |

**Verdict (Obs 2 — `O(1)` LSB POLARITY ONLY):** By the exact binary-addition identity $\mathrm{tot\_carries}(a + b + c_0) = \mathrm{pop}(a) + \mathrm{pop}(b) + c_0 - \mathrm{pop}(a + b + c_0)$, `3x + 1 = (2x) + x + 1` and `3x - 1 = (2x) + (x - 1) + 0` differ in total carries by **exactly `+2`** (`[P]`), and in `Δpop` variance by **exactly `+2/3`**. Along `E_1(L)`, `L8` (`x_- = 2^L - x_+`) flips the `O(1)` LSB `1`-bit excess (`E[pop_x+] - (L+1)/2 ≈ +1.45` saturating vs `-1.45`), producing opposite-sign 1-step Syracuse relaxation (`-0.306` vs `+0.638`), while all bulk per-bit slopes (`Δpop`, `Δruns`, carries/bit) remain identical.

### B3. Observable 3 — Peak-Excursion & First-Passage Barrier Asymmetry (`x < 2^{18}`, `[C]`)

| Subset | Map / Basin (`n`) | `P(> 2x)` | `P(> 10x)` | `P(> 100x)` | `P(> 1000x)` | `Q99` | `Q99.9` | `max` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `2 ≤ x < 2^{18}` | `3n + 1` (`262,142`) | `0.42681` | `0.07974` | `0.00703` | `0.000587` | `71.18` | `561.79` | `53,930.3` |
| `2 ≤ x < 2^{18}` | `3n - 1` excl `{5,17}` cyc (`262,128`) | `0.42350` | `0.07918` | `0.00816` | `0.000748` | `82.10` | `810.76` | `32,394.3` |
| `[2^{16}, 2^{18})` | `3n + 1` (`196,608`) | `0.42496` | `0.07930` | `0.00716` | `0.000707` | `70.22` | `623.49` | `53,930.3` |
| `[2^{16}, 2^{18})` | `3n - 1` excl `{5,17}` cyc (`196,608`) | `0.42375` | `0.07999` | `0.00904` | `0.000814` | `88.87` | `854.14` | `32,394.3` |
| `[2^{16}, 2^{18})` | `3n - 1` basin `1` (`64,893`) | `0.42935` | `0.07220` | `0.00509` | `0.001063` | `58.45` | `1,052.13` | `32,394.3` |
| `[2^{16}, 2^{18})` | `3n - 1` basin `5` (`63,261`) | `0.41713` | `0.08911` | `0.01431` | `0.000869` | `187.24` | `924.53` | `7,583.9` |
| `[2^{16}, 2^{18})` | `3n - 1` basin `17` (`68,454`) | `0.42455` | `0.07896` | `0.00793` | `0.000526` | `77.93` | `499.35` | `17,976.6` |
| `[2^{16}, 2^{18})` | `𝔽_2[t]` (`b=1`, `196,608`) | **`0.00000`** | **`0.00000`** | **`0.00000`** | **`0.000000`** | `1.82` | `1.87` | `2.00` |

**Verdict (Obs 3 — `NULL IN BULK`):** `P(> 2x)` and `P(> 10x)` match to `~0.1%`. On `[2^{16}, 2^{18})`, the entire `3n - 1` excess in `#{>100x}` (`1,778` vs `1,407`, diff `+371`) comes from **two coalesced trajectory highways** (`40,219,750` hit `194×` and `44,442,028` hit `176×` = `370` hits, `35.9%` of basin `5`'s top-3 peaks!). By contrast, carry-free `𝔽_2[t]` (`b=1`) has `P(>2x) = 0` identically (`max = 2.00`), showcasing pure `A2` carry-driven excursions shared equally by `3n + 1` and `3n - 1`.

### B4. Observable 4 — Exact `Q(a) / |D|` Rational-Cycle Spectrum (`K = 2..16`, `[P]`/`[C]`)

Exact enumeration for `K = 2..12` and exact meet-in-the-middle for `K = 13..16` across all $\binom{S-1}{K-1}$ words ($a_0 = 0$) at opposite-sign pairs $(K, S_-)$ (`3n - 1`, $D_- = 3^K - 2^{S_-}$) vs $(K, S_+ = S_- + 1)$ (`3n + 1`, $D_+ = 2^{S_+} - 3^K$):

| `K` | `S_- / D_-` (`3n-1`) | `Q_min/D_-` | `D_- ∣ Q` (`exp`) | `TV_-` | `S_+ / D_+` (`3n+1`) | `Q_min/D_+` | `D_+ ∣ Q` (`exp`) | `TV_+` |
|---:|---|---:|---:|---:|---|---:|---:|---:|
| `2` | `3 / 1` | `5.00` | `2` (`2.00`) `{5}` | `0.000` | `4 / 7` | `0.71` | `1` (`0.43`) `{1}×2` | `0.571` |
| `3` | `4 / 11` | `1.73` | `0` (`0.27`) | `0.727` | `5 / 5` | `3.80` | `0` (`1.20`) | `0.300` |
| `5` | `7 / 115` | `1.83` | `0` (`0.13`) | `0.870` | **`8 / 13`** | **`16.23`** | `0` (`2.69`) | **`0.176`** |
| `7` | **`11 / 139`** | **`14.81`** | `7` (`1.51`) `{17}` | **`0.309`** | `12 / 1,909` | `1.08` | `0` (`0.24`) | `0.781` |
| `8` | `12 / 2,465` | `2.56` | `2` (`0.13`) `{5}×4` | `0.869` | `13 / 1,631` | `3.87` | `0` (`0.49`) | `0.601` |
| `10` | `15 / 26,281` | `2.21` | `2` (`0.08`) `{5}×5` | `0.925` | `16 / 6,487` | `8.94` | `0` (`0.77`) | `0.465` |
| `12` | **`19 / 7,153`** | **`73.72`** | `0` (`4.45`) | **`0.185`** | `20 / 517,135` | `1.02` | `0` (`0.15`) | `0.862` |
| `14` | `22 / 588,665` | `8.10` | `7` (`0.35`) `{17}×2` | `MITM` | `23 / 3,605,639` | `1.32` | `0` (`0.14`) | `MITM` |
| `16` | `25 / 9,492,289` | `4.53` | `0` (`0.14`) | `MITM` | `26 / 24,062,143` | `1.79` | `0` (`0.14`) | `MITM` |
| **Sum `2..16`** | — | — | **`24`** (`10.61`) | — | — | — | **`1`** (`8.14`) | — |

**Verdict (Obs 4 — `NULL MOD-|D| BIAS`):** Every single divisibility across `K = 2..16` (`24` on `3n - 1`, `1` on `3n + 1`) is a known small cycle (`{1}`, `{5}`, `{17}`) or its periodic repeat — **zero** new primitive solutions on either side. At matched convergent densities (`N/D ≈ 3–4`), `Q(a) mod |D|` shows identical equidistribution (`TV = 0.1758` at `3n+1 (5,8, D=13)` vs `0.1850` at `3n-1 (12,19, D=7153)`). The only structural asymmetry is elementary convexity (`D_+ + 2 D_- = 3^K`, so `E[D_-/3^K] = 0.2787` vs `E[D_+/3^K] = 0.4427`, offset by `S_+ = S_- + 1` giving `~2.71×` more words on `3n + 1`), leaving small-convergent arithmetic coincidence as the sole separator.

### B5. Observable 5 — Signed Preimage-Tree Branching Asymmetry (`d = 1..28`, `[P]`/`[C]`)

| Depth `d` | `3n+1(1)` strict | `3n-1(1)` | `3n-1(5)` | `3n-1(17)` | `∑ 3n-1` strict | `c_+ / (4/3)^d` | `c_-(∑) / (4/3)^d` | Literal `|T_+^{-d}(1)|` / `∑|T_-^{-d}|` | Controls `3n+5 / 5n+1 / 𝔽_2[t]` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `1` | `1` | `1` | `2` | `8` | `11` | `0.7500` | `8.2500` | — | `1 / 2 / 1` |
| `8` | `8` | `6` | `15` | `58` | `79` | `0.8009` | `7.9089` | `14 / 56` (`0.250`) | `6 / 5 / 26` |
| `16` | `91` | `57` | `164` | `603` | `824` | `0.9121` | `8.2586` | `157 / 580` (`0.271`) | `63 / 26 / 666` |
| `24` | `885` | `572` | `1,663` | `5,947` | `8,182` | `0.8880` | `8.2097` | `1,534 / 5,788` (`0.265`) | `615 / 108 / 17,052` |
| `28` | `2,829` | `1,838` | `5,238` | `18,837` | `25,913` | **`0.8981`** | **`8.2268`** | `4,843 / 18,325` (`0.264`) | `1,951 / 219 / 86,313` |
| **Rate `20→28`** | **`1.33405`** | **`1.33154`** | **`1.33442`** | **`1.33305`** | **`1.33322`** | — | — | Theory **`4/3 = 1.33333`** | `3n+5: 4/3`, `5n+1: 1.1998 (6/5)`, `𝔽_2[t]: 1.4999 (3/2)` |

**Verdict (Obs 5 — `IDENTICAL 4/3 RATE; O(1) CYCLE-ROOT PREFACTOR`):** Every `3n ± 1` tree grows at the **exact same Perron–Frobenius rate `4/3`** (sharply separated from `5n+1` at `6/5` and `𝔽_2[t]` at `3/2`). The `9.16×` strict prefactor ratio (`0.8981` vs `8.2268`) and `3.78×` literal ratio (`1.5376` vs `5.8178`) are 100% determined by cycle-exit multiplicity (`1` vs `1 + 2 + 8 = 11` exits at `d = 1`), cycle periods (`(3/4)·(16/7)·0.8981 = 1.5396` vs measured `1.5376`; `4·0.5835 = 2.334` vs measured `2.330`), and early `0 mod 3` dead ends (`4 → 3` on `3n - 1(1)`). Meanwhile, on `[2, 2^{20})`, the three `3n - 1` basins have nearly equal natural densities (`32.84%`, `32.33%`, `34.82%`) despite their `1 : 2.85 : 10.25` depth-`d` tree-size ratios, because larger cycle roots shift depth-`d` preimages to proportionally larger integers.

---

## Overall Conclusion for Wave 54

1. **`CSR` Stage-2 numerical foundations are solid (`0` violations across every check)**, and Part A1 removes the `y_0 ≥ 3^K` edge-excision gap entirely via the 1-line identity $y_0^+(x_0) + y_0^-(2^L - x_0) = 3^K \implies y_0^+(x_0) \le 3^K - 1$.
2. **Axiom-`A1` sharpening:** Across all five genuinely `A1`-breaking observables, **`3n + 1` and `3n - 1` are quantitatively indistinguishable in the bulk** outside `O(1)` boundary-layer constants (`c_0 = 1 vs 0` LSB carry-in, small cycles `{5, 17}`, coalesced trajectory highways, and cycle-root prefactors). Any global theorem satisfying `A1` cannot rely on a bulk statistical drift between `3n + 1` and `3n - 1`; it must exploit an **exact arithmetic/Diophantine obstruction** forbidding small positive integer solutions to $D_+ \mid Q(a)$ (or proving global convergence through exact positivity coupled to exact divisibility).
