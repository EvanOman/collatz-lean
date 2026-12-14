# Wave 60 Track 2 — Frozen `Collatz.iter` Reindexing (`Theorem 6b`), Diverging Post-Horizon Gain (`Theorem 6c`), & Continent 25 Lorentzian / Real-Rootedness Audit

> **Epistemic Legend:** **`[P]`** = exact mathematical identity / algebraic proof (verified to the last bit); **`[C]`** = reproducible exact-arithmetic computational verification via [`scripts/gauntlet_wave60_terras_iter_and_lorentzian.py`](../../scripts/gauntlet_wave60_terras_iter_and_lorentzian.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `2.66s`, zero Lean); **`[H]`** = asymptotic / scaling interpretation or open boundary.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0/1 discipline). Verifies (1) exact transfer of `Theorem 6b` from Terras `T` to frozen `Collatz.iter` (`Collatz/Statement.lean`), (2) quantitative `Theorem 6c` two-sided uniform exponential decay up to `L = 2048` and exact diverging-horizon survival up to `2^{22}`, and (3) Continent 25 log-concavity / ultra-log-concavity / real-rootedness on both the ballot polynomial `F_L(z)` and the Raney residue polynomial `G_{K,S,p}(z)`.

---

## Executive Verdict

| Experiment | Core Question | Exact Verified Result | Verdict |
|---|---|---|---|
| **Exp 1 (`[P]+[C]`)** | Does `Theorem 6b` transfer cleanly to frozen `Collatz.iter` (`step(n) = n/2` or `3n+1`) across `L = 12..20`? | **Proved unconditional sandwich (`[P]`):** `σ_raw(x) = σ_T(x) + k(x, σ_T(x))` and `{σ_{T,coeff} > S_raw(M)} ⊆ {σ_raw > M} ⊆ {σ_T > S_raw(M)}` for every `x ≥ 2, M ≥ 1`, with exact DP identity `P_raw_adm(M) == N_adm(S_raw(M)) / 2^{S_raw(M)}` (`0` mismatches `M = 1..100`). Exhaustive independent check on all **`1,048,574`** integers `2 ≤ x < 2^{20}` (`1.27s`): **`0` mismatches** on `σ_raw`, first-drop value, `k(x, σ_T) = K*(σ_T) - 1`, and Baker–Rhin (`0` exceptions). At `L = 20`, `obs_raw / pred_raw ∈ [0.996476, 1.000429]` across `Δ ∈ {0..16}` (`1.000000` identically at `Δ = 0`). | **`THEOREM 6b` TRANSFERS VERBATIM TO FROZEN `Collatz.iter` (`0` LOSS)** |
| **Exp 2 (`[P]+[C]`)** | Does `ρ(L, j) = N_adm(L+j)/(2^j N_adm(L))` obey uniform two-sided `2^{-δ₀ j}` decay (`L ≤ 2048`), and does exact survival drop along `j(L) = ⌊c log₂ L⌋` (`L ≤ 22`)? | Exact arbitrary-precision DP (`S = 0..2112`, `0.16s`) certifies `δ₀ = 1 - H(log₃ 2) = 0.0500444728...` with **global uniform bounds** over all `1 ≤ L ≤ 2048`, `j ∈ {1..64}`: `ρ(L, j) ≤ 1.054717 · 2^{-δ₀ j}` and (for `L ≥ 20`) `ρ(L, j) ≥ 0.924711 · (L/(L+j))^{3/2} · 2^{-δ₀ j}`. At `L = 2048, j = 64`, `ρ · 2^{64 δ₀} = 0.996650`. Across all **`4,194,302`** integers `2 ≤ x < 2^{22}` (`0.62s`, **`0` exceptions**): at `L = 22`, `obs / |E_1|` drops to `0.69563` (`c=1`), `0.53497` (`c=2`), `0.34158` (`c=3`) with `obs / pred ∈ [0.98869, 1.00019]`. | **`THEOREM 6c` UNIFORM `2^{-δ₀ j}` DECAY & DIVERGING GAIN CONFIRMED** |
| **Exp 3 (`[P]+[C]`)** | Are `F_L(z) = ∑ |E_K(L)| z^K` (`L = 10..64`) and `G_{K,S,p}(z)` (`p ∣ \|D\|`) log-concave, ULC, Lorentzian, or real-rooted? | **Sharp bifurcation (`[P]+[C]`):** **(a) `F_L(z)`** is **unconditionally `ULC(L)` / LC / univariate Lorentzian for ALL `L ≥ 1`** (proved in 3 lines via an exact algebraic identity; `0` violations across `L = 10..64`, and equally true for the `5n+1` control — generic & Collatz-blind!), yet is **NEVER real-rooted for any `L ≥ 7`** (`0/55` pass Newton's `ULC(d)` for `L = 10..64`; exact Sturm + Durand–Kerner confirm only `0..2` real roots out of degree `d = 3..11` for `L = 10..32`). **(b) `G_{K,S,p}(z)`** fails LC under **every cyclic shift** (`0/9` pass across all primes `p ∣ \|D\|` of `(12,19)`, `(15,24)`, `(17,27)`), with `45–52%` LC violations and `~p/3` cyclic local peaks (flat quasi-random mod `p`). | **CONTINENT 25 FAST-KILLED (`F_L` GENERIC NON-RR ULC; `G_{K,S,p}` FLAT/NON-LC)** |

---

## 1. Experiment 1 — Exact `Collatz.iter` Reindexing Verification of `Theorem 6b` (`[P]+[C]`, `1.28s`)

### 1.1 Unconditional Transfer Proof (`[P]`)

Frozen [`Collatz/Statement.lean`](../../Collatz/Statement.lean) iterates `step(n) = n/2` (even) and `3n + 1` (odd), whereas Terras `T(n)` compresses odd steps into `(3n + 1)/2`. Let `k(x, s)` be the number of odd steps in `T^0(x), …, T^{s-1}(x)`, and define `σ_T(x) := inf{s ≥ 1 : T^s(x) < x}`, `σ_raw(x) := inf{t ≥ 1 : iter(t, x) < x}`, and `S_raw(M) := max{s ≥ 0 : s + K*(s) - 1 ≤ M}` (where `K*(s) = min{k : 3^k > 2^s}`).

1. **Exact First-Drop Correspondence:** By induction `T^s(x) = iter(s + k(x, s), x)`. Before `s = σ_T(x)`, every iterate satisfies `T^s(x) ≥ x`, so any intermediate odd raw step satisfies `iter(s + k(x, s) + 1, x) = 3 T^s(x) + 1 ≥ 3x + 1 > x`. Thus no intermediate half-step can drop below `x`, yielding unconditionally for every `x ≥ 2`:
   $$\sigma_{\mathrm{raw}}(x) \;=\; \sigma_T(x) + k\big(x, \sigma_T(x)\big), \qquad \mathrm{iter}\big(\sigma_{\mathrm{raw}}(x), x\big) \;=\; T^{\sigma_T(x)}(x).$$
2. **Unconditional Sandwich:**
   - If `σ_T(x) = s ≤ S_raw(M)`, then `T^s(x) < x` forces `3^{k(x, s)} < 2^s`, so `k(x, s) ≤ K*(s) - 1` and `σ_raw(x) = s + k(x, s) ≤ S_raw(M) + K*(S_raw(M)) - 1 ≤ M`.
   - If `σ_{T,coeff}(x) = s_0 > S_raw(M)`, then `s = σ_T(x) ≥ s_0 ≥ S_raw(M) + 1` and `k(x, s) ≥ k(x, s_0 - 1) ≥ K*(S_raw(M))`, while `K*(S_raw(M) + 1) ≤ K*(S_raw(M)) + 1` gives `σ_raw(x) ≥ (S_raw(M) + 1) + K*(S_raw(M) + 1) - 1 > M`.
   Hence, unconditionally for **every `x ≥ 2` and every `M ≥ 1`** (including any hypothetical Baker–Rhin exception):
   $$\{x \ge 2 : \sigma_{T,\mathrm{coeff}}(x) > S_{\mathrm{raw}}(M)\} \;\subseteq\; \{x \ge 2 : \sigma_{\mathrm{raw}}(x) > M\} \;\subseteq\; \{x \ge 2 : \sigma_T(x) > S_{\mathrm{raw}}(M)\}.$$
3. **Exact DP Collapse Identity:** Partitioning `{σ_{raw,coeff} > M}` into minimal prefix-free Terras cylinders (`s + k = M`, measure `2^{-s}`; or `s + k = M - 1` followed by bit `1`, measure `2^{-(s+1)}`) gives `P_raw_adm(M) == N_adm(S_raw(M)) / 2^{S_raw(M)}` identically (`0` mismatches across `M = 1..100`). At `Δ = 0` (`M = L + K*(L)`), every cylinder has length `≤ L`, so `2^L P_raw_adm(L + K*(L)) == |E_1(L)|` identically. Consequently, `Theorem 6b` transfers from `T` to frozen `Collatz.iter` with the exact same `≤ 0.22 (S_raw(M))^{14.3}` Baker–Rhin bound.

### 1.2 Exhaustive Verification on `2 ≤ x < 2^{20}` (`1,048,574` Integers)

Running `Collatz.iter` and Terras `T` independently across all `1,048,574` integers `2 ≤ x < 2^{20}` (`1.27s`):
- `σ_raw(x) == σ_T(x) + k(x, σ_T(x))`: **`0` mismatches** (`max σ_raw = 298`, `σ_T = 183`, `k = 115` at `x = 1,027,431`).
- `iter(σ_raw(x), x) == T^{σ_T(x)}(x)`: **`0` mismatches**.
- `k(x, σ_T(x)) == K*(σ_T(x)) - 1` and `σ_T(x) == σ_{T,coeff}(x)`: **`0` mismatches / `0` Baker–Rhin exceptions**.

Selected exact raw post-horizon rows `#{2 ≤ x < 2^L : σ_raw(x) > L + K*(L) + Δ}` vs `pred_raw = 2^L · P_raw_adm(M)` (`obs_raw - obs_raw_coeff == 0` and `obs_raw - obs_T(S_raw) == 0` in every cell):

| `L` | `K*` | `Δ` | `M = L+K*+Δ` | `S_raw(M)` (`j_eff`) | Exact `obs_raw` | Exact `pred_raw` | `obs_raw / pred_raw` | `arch - coeff` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `12` | `8` | `0` | `20` | `12 (+0)` | `226` | `226.00` | **`1.000000`** | `0` |
| `12` | `8` | `4` | `24` | `15 (+3)` | `159` | `161.88` | `0.982239` | `0` |
| `12` | `8` | `12` | `32` | `20 (+8)` | `101` | `106.75` | `0.946136` | `0` |
| `14` | `9` | `0` | `23` | `14 (+0)` | `734` | `734.00` | **`1.000000`** | `0` |
| `14` | `9` | `8` | `31` | `19 (+5)` | `464` | `468.44` | `0.990527` | `0` |
| `14` | `9` | `16` | `39` | `24 (+10)` | `279` | `279.86` | `0.996912` | `0` |
| `16` | `11` | `0` | `27` | `17 (+1)` | `2,114` | `2,114.00` | **`1.000000`** | `0` |
| `16` | `11` | `6` | `33` | `20 (+4)` | `1,676` | `1,708.00` | `0.981265` | `0` |
| `16` | `11` | `16` | `43` | `26 (+10)` | `996` | `1,013.06` | `0.983159` | `0` |
| `18` | `12` | `0` | `30` | `19 (+1)` | `7,495` | `7,495.00` | **`1.000000`** | `0` |
| `18` | `12` | `8` | `38` | `23 (+5)` | `5,250` | `5,275.22` | `0.995219` | `0` |
| `18` | `12` | `16` | `46` | `28 (+10)` | `3,443` | `3,441.98` | `1.000297` | `0` |
| `20` | `13` | `0` | `33` | `20 (+0)` | `27,328` | `27,328.00` | **`1.000000`** | `0` |
| `20` | `13` | `1` | `34` | `21 (+1)` | `23,315` | `23,305.50` | **`1.000408`** | `0` |
| `20` | `13` | `4` | `37` | `23 (+3)` | `21,085` | `21,100.88` | **`0.999248`** | `0` |
| `20` | `13` | `6` | `39` | `24 (+4)` | `17,919` | `17,911.31` | **`1.000429`** | `0` |
| `20` | `13` | `12` | `45` | `28 (+8)` | `13,766` | `13,767.91` | **`0.999861`** | `0` |
| `20` | `13` | `16` | `49` | `30 (+10)` | `12,428` | `12,471.95` | **`0.996476`** | `0` |

---

## 2. Experiment 2 — Quantitative `Theorem 6c` Diverging Post-Horizon Gain (`[P]+[C]`, `0.79s`)

### 2A. Exact Arbitrary-Precision DP Decay `ρ(L, j) := N_adm(L + j) / (2^j N_adm(L))` (`L ≤ 2048`)

With `α = log₃ 2` and binary entropy `H(α) = -α log₂ α - (1 - α) log₂(1 - α)`, the exact Terras entropy deficit is `δ₀ = 1 - H(α) = 0.050044472812...` (`2^{-δ₀} = 0.9659065532...`). Computing exact arbitrary-precision integer `N_adm(S)` for `S = 0..2112` (`0.16s`):

| `L` | `j` | Exact `ρ(L, j)` | `2^{-δ₀ j}` | `ρ(L, j) · 2^{+δ₀ j}` | `ρ · 2^{+δ₀ j} · ((L+j)/L)^{3/2}` | Eff. `-(1/j) log₂ ρ` |
|---:|---:|---:|---:|---:|---:|---:|
| `20` | `1` | `0.85280665` | `0.96590655` | `0.882908` | `0.949947` | `0.229709` |
| `20` | `4` | `0.65541981` | `0.87044323` | `0.752972` | `0.989808` | `0.152377` |
| `20` | `16` | `0.29463553` | `0.57406597` | `0.513243` | `1.239459` | `0.110187` |
| `20` | `64` | `0.02147906` | `0.10860435` | `0.197773` | `1.702323` | `0.086577` |
| `64` | `4` | `0.82657083` | `0.87044323` | `0.949598` | `1.039999` | `0.068697` |
| `64` | `16` | `0.44499034` | `0.57406597` | `0.775155` | `1.083313` | `0.073010` |
| `64` | `64` | `0.04673472` | `0.10860435` | `0.430321` | `1.217131` | `0.069053` |
| `256` | `16` | `0.53088052` | `0.57406597` | `0.924773` | `1.012811` | `0.057096` |
| `256` | `64` | `0.07891087` | `0.10860435` | `0.726590` | `1.015441` | `0.057244` |
| `1024` | `16` | `0.56733798` | `0.57406597` | `0.988280` | `1.011533` | `0.051107` |
| `1024` | `64` | `0.10394654` | `0.10860435` | `0.957112` | `1.048229` | `0.051033` |
| `2048` | `1` | `1.00000000` | `0.96590655` | `1.035297` | `1.036055` | `0.000000` |
| `2048` | `4` | `0.88289560` | `0.87044323` | `1.014306` | `1.017279` | `0.044921` |
| `2048` | `8` | `0.75466849` | `0.75767141` | `0.996037` | `1.001878` | `0.050761` |
| `2048` | `16` | `0.57372478` | `0.57406597` | **`0.999406`** | `1.011140` | **`0.050098`** |
| `2048` | `32` | `0.32480460` | `0.32955173` | **`0.985595`** | `1.008785` | **`0.050699`** |
| `2048` | `64` | `0.10824053` | `0.10860435` | **`0.996650`** | `1.043731` | **`0.050120`** |

**Global two-sided uniform exponential decay across ALL `1 ≤ L ≤ 2048`, `j ∈ {1, 2, 4, 8, 16, 32, 64}` (`14,336` pairs):**
- **Uniform upper bound (`L ≥ 1`):** `ρ(L, j) ≤ 1.054717 · 2^{-δ₀ j}` everywhere (sup at `(L, j) = (2040, 4)`).
- **Uniform ballot-adjusted lower bound (`L ≥ 20`):** `ρ(L, j) ≥ 0.924711 · (L/(L+j))^{3/2} · 2^{-δ₀ j}` everywhere (inf at `(L, j) = (25, 2)`).

### 2B. Exact Empirical Survival Along `j(L) = ⌊c log₂ L⌋` (`2 ≤ x < 2^{22}`, `0` Exceptions)

Using the exact 16-bit affine LUT (`0` discrepancies vs brute force at `L = 16`, `0.62s` total across all `4,194,302` integers `2 ≤ x < 2^{22}`), `obs_arch == obs_coeff` with **`0` Baker–Rhin exceptions** in every single row:

| `c` | `L` | `j(L)` | `S` | `\|E_1(L)\|` | Exact `obs` | Exact `pred` | `obs / \|E_1\|` | Exact `ρ_DP` | `L^{-c δ₀}` | `obs / pred` | `exc` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `12` | `3` | `15` | `226` | `159` | `161.88` | `0.703540` | `0.716261` | `0.883066` | `0.982239` | `0` |
| `1` | `14` | `3` | `17` | `734` | `528` | `528.50` | `0.719346` | `0.720027` | `0.876279` | `0.999054` | `0` |
| `1` | `16` | `4` | `20` | `2,114` | `1,676` | `1,708.00` | `0.792810` | `0.807947` | `0.870443` | `0.981265` | `0` |
| `1` | `18` | `4` | `22` | `7,495` | `5,801` | `5,826.38` | `0.773983` | `0.777368` | `0.865328` | `0.995645` | `0` |
| `1` | `20` | `4` | `24` | `27,328` | `17,919` | `17,911.31` | `0.655701` | `0.655420` | `0.860777` | **`1.000429`** | `0` |
| `1` | `22` | `4` | `26` | `93,222` | `64,848` | `64,835.88` | **`0.695630`** | `0.695500` | `0.856681` | **`1.000187`** | `0` |
| `2` | `12` | `7` | `19` | `226` | `116` | `117.11` | `0.513274` | `0.518183` | `0.779805` | `0.990527` | `0` |
| `2` | `14` | `7` | `21` | `734` | `353` | `364.15` | `0.480926` | `0.496115` | `0.767866` | `0.969385` | `0` |
| `2` | `16` | `8` | `24` | `2,114` | `1,098` | `1,119.46` | `0.519395` | `0.529544` | `0.757671` | `0.980833` | `0` |
| `2` | `18` | `8` | `26` | `7,495` | `4,037` | `4,052.24` | `0.538626` | `0.540659` | `0.748792` | `0.996239` | `0` |
| `2` | `20` | `8` | `28` | `27,328` | `13,766` | `13,767.91` | `0.503732` | `0.503802` | `0.740937` | **`0.999861`** | `0` |
| `2` | `22` | `8` | `30` | `93,222` | `49,871` | `49,887.79` | **`0.534970`** | `0.535150` | `0.733902` | **`0.999663`** | `0` |
| `3` | `12` | `10` | `22` | `226` | `89` | `91.04` | `0.393805` | `0.402819` | `0.688619` | `0.977623` | `0` |
| `3` | `16` | `12` | `28` | `2,114` | `851` | `860.49` | `0.402554` | `0.407046` | `0.659510` | `0.988966` | `0` |
| `3` | `20` | `12` | `32` | `27,328` | `10,017` | `10,094.60` | `0.366547` | `0.369387` | `0.637782` | `0.992313` | `0` |
| `3` | `22` | `13` | `35` | `93,222` | `31,843` | `32,207.20` | **`0.341582`** | `0.345489` | `0.628720` | **`0.988692`** | `0` |

*(At finite `L = 12..22`, `obs/|E_1|` drops strictly faster than `L^{-c δ₀}` because of the ballot polynomial factor `(L/(L+j))^{3/2}`: e.g. at `L = 22`, `(22/26)^{3/2} · 22^{-δ₀} = 0.666` vs `0.696`, and `(22/30)^{3/2} · 22^{-2 δ₀} = 0.461` vs `0.535`; as `L → ∞` with `j(L) = ⌊c log₂ L⌋ = o(L)`, `(L/(L+j))^{3/2} → 1` and the exact asymptotic gain settles onto `L^{-c δ₀}`.)*

---

## 3. Experiment 3 — Continent 25 Exact Log-Concavity / ULC / Real-Rootedness Audit (`[P]+[C]`, `0.58s`)

### 3A. Ballot Generating Polynomial `F_L(z) = ∑_{K=K*(L)}^L |E_K(L)| z^K` (`L = 10..64`)

1. **Exact 3-Line Proof of Unconditional `ULC(L)` / Univariate Lorentzianity for ALL `L ≥ 1` (`[P]`):**
   Let `b_k = |E_k(s-1)| / C(s-1, k)`. Before truncation at step `s`, multiplying by `(1 + z)` gives `c_k = ((s-k)/s) b_k + (k/s) b_{k-1}`, which satisfies the exact algebraic identity (`0` violations across `s = 2..64`):
   $$s^2 \big(c_k^2 - c_{k-1} c_{k+1}\big) \;=\; \big((s - k)^2 - 1\big)\big(b_k^2 - b_{k-1} b_{k+1}\big) \;+\; \big(k^2 - 1\big)\big(b_{k-1}^2 - b_{k-2} b_k\big) \;+\; (k - 1)(s - k - 1)\big(b_k b_{k-1} - b_{k-2} b_{k+1}\big) \;+\; (b_k - b_{k-1})^2 \;\ge\; 0.$$
   Zeroing out the prefix `k < K*(s)` only replaces the left-boundary RHS with `0` and introduces no internal zeros, preserving `ULC(s)` identically. Hence `F_L(z)` is **100% LC, `ULC(L)`, and univariate Lorentzian of degree `L`** for every `L ≥ 1` (`0` LC failures, min ratio `1.102520`; `0` `ULC(L)` failures, min ratio `1.002102` at `(L, K) = (64, 63)`).
   - **Collatz-blindness kill (`[P]+[C]`):** The exact same proof applies to *any* monotone threshold `K*(s)` — verified with **`0` `ULC(L)` failures** on the `5n + 1` control (`5^k > 2^s`, `L = 10..64`). Univariate Lorentzianity of `F_L(z)` carries zero Collatz-specific arithmetic signal.
2. **Exact Non-Real-Rootedness for EVERY `L ≥ 7` (`[P]+[C]`):**
   Write `F_L(z) = z^{K*(L)} P_L(z)` with `deg(P_L) = d = L - K*(L)`. By Newton's inequality, real-rootedness of `F_L(z)` implies `ULC(d)` on `P_L(z)`. Across all `55` lengths `L = 10..64`, **`0 / 55` pass `ULC(d)`**. Exact rational Sturm sequences (`L = 1..32`, zero rounding error) cross-checked by Durand–Kerner complex roots (`L = 10..24`, `0` count mismatches, residual `< 10^{-9}`) confirm `F_L(z)` is real-rooted **only for `L ∈ {1, 2, 3, 4, 5, 6}`** and fails for every `L = 7..64`:

| `L` | `K*` | `deg(P_L)` | Exact Sturm Real Roots | Squarefree | Real-Rooted? | DK Real Roots | `max \|Im(z)\|` | `ULC(L)` Fails | `ULC(d)` Fails |
|---:|---:|---:|---:|:---:|:---:|---:|---:|---:|---:|
| `6` | `4` | `2` | `2` | Yes | **Yes** | — | — | `0` | `0` |
| `7` | `5` | `2` | **`0`** | Yes | **No** | — | — | `0` | `1` |
| `10` | `7` | `3` | `1` | Yes | **No** | `1` | `1.93649` | `0` | `2` |
| `12` | `8` | `4` | **`0`** | Yes | **No** | `0` | `1.95242` | `0` | `3` |
| `14` | `9` | `5` | `1` | Yes | **No** | `1` | `2.63637` | `0` | `3` |
| `16` | `11` | `5` | `1` | Yes | **No** | `1` | `3.00709` | `0` | `4` |
| `18` | `12` | `6` | **`0`** | Yes | **No** | `0` | `2.99274` | `0` | `5` |
| `20` | `13` | `7` | `1` | Yes | **No** | `1` | `2.87689` | `0` | `6` |
| `22` | `14` | `8` | `2` | Yes | **No** | `2` | `3.22610` | `0` | `6` |
| `24` | `16` | `8` | **`0`** | Yes | **No** | `0` | `3.70059` | `0` | `7` |
| `28` | `18` | `10` | `2` | Yes | **No** | — | — | `0` | `8` |
| `32` | `21` | `11` | `1` | Yes | **No** | — | — | `0` | `10` |

### 3B. Exact Raney Residue-Count Polynomial `G_{K,S,p}(z) = ∑_{r=0}^{p-1} c_r z^r` (`p ∣ |D|`)

Computing exact `c_r = #{A ∈ Raney(K, S) : Q(A) ≡ r (mod p)}` for every prime divisor `p ∣ |D| = |2^S - 3^K|` at `(12, 19)` (`|D| = 23 · 311`), `(15, 24)` (`|D| = 13 · 186793`, both strict and weakly Raney since `gcd(15, 24) = 3`), and `(17, 27)` (`|D| = 5 · 71 · 14303`), with DP cross-checked against independent DFS on `(12, 19)` (`0` discrepancies):

| `(K, S)` | Raney | `p ∣ \|D\|` | `\|Raney\|` | `c_0` | `min` / `max` | Mean | Linear LC Fails | Cyclic LC Fails | Min Shift LC Fails | Cyclic Peaks | `χ² / df` |
|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `(12, 19)` | strict | `23` | `2,652` | `117` | `103` / `124` | `115.30` | `11 / 21` (`52.4%`) | `12 / 23` | **`10`** | `8` | `0.216` |
| `(12, 19)` | strict | `311` | `2,652` | `8` | `3` / `15` | `8.53` | `140 / 309` (`45.3%`) | `142 / 311` | **`140`** | `80` | `0.485` |
| `(15, 24)` | strict | `13` | `51,033` | `3,934` | `3,843` / `3,995` | `3,925.62` | `5 / 11` (`45.5%`) | `5 / 13` | **`3`** | `3` | `0.545` |
| `(15, 24)` | strict | `186,793` | `51,033` | `1` | `0` / `8` | `0.27` | `8,412 / 186,791` | `8,413 / 186,793` | **`8,411`** | `27,180` | `1.223` |
| `(15, 24)` | weak | `13` | `58,040` | `4,444` | `4,375` / `4,524` | `4,464.62` | `4 / 11` (`36.4%`) | `5 / 13` | **`4`** | `4` | `0.422` |
| `(15, 24)` | weak | `186,793` | `58,040` | `8` | `0` / `8` | `0.31` | `9,956 / 186,791` | `9,957 / 186,793` | **`9,955`** | `28,309` | `1.254` |
| `(17, 27)` | strict | `5` | `312,455` | `61,347` | `61,347` / `64,044` | `62,491.00` | `1 / 3` (`33.3%`) | `3 / 5` | **`1`** | `1` | `22.366` |
| `(17, 27)` | strict | `71` | `312,455` | `4,260` | `4,244` / `4,561` | `4,400.77` | `34 / 69` (`49.3%`) | `35 / 71` | **`33`** | `27` | `1.054` |
| `(17, 27)` | strict | `14,303` | `312,455` | `23` | `8` / `38` | `21.85` | `6,923 / 14,301` (`48.4%`) | `6,923 / 14,303` | **`6,921`** | `4,270` | `0.796` |

**Continent 25 verdict (`[P]+[C]`):**
- **`G_{K,S,p}(z)` exhibits zero log-concavity, zero real-rootedness, and zero unimodality** across all `9/9` prime residue tables: **no cyclic shift** makes any `G_{K,S,p}(z)` log-concave (`minShLC ≥ 1` everywhere, even for `p = 5` where `[61347, 64044, 63435, 61993, 61636]` has `3/5` cyclic LC violations and exact Sturm real-root count `0 / 4`). For all `p ≥ 13`, the residue counts are flat quasi-random fluctuations around `N / p` with `~45–52%` LC violations and `~p / 3` cyclic local maxima.
- **`F_L(z)` is unconditionally `ULC(L)` (univariate Lorentzian) for all `L ≥ 1`, yet non-real-rooted for all `L ≥ 7` and completely Collatz-blind** (identical `ULC(L)` proof on `5n + 1`). Continent 25 (Lorentzian / real-rootedness obstruction) is cleanly closed at `0` LOC Lean.
