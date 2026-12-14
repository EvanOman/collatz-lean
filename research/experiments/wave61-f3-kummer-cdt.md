# Wave 61 Track 2 — Unconditional All-`K` `F3` Planted Cycles (`[P]`), Kummer Algebraic-Integer House/Mahler-Measure Scan (`Continent 27`), & Schubert Matroid `Theorem 25A` + `CSR 6c` Audit

> **Epistemic Legend:** **`[P]`** = exact mathematical identity / unconditional proof; **`[C]`** = reproducible exact-arithmetic computational verification via [`scripts/gauntlet_wave61_f3_kummer_cdt.py`](../../scripts/gauntlet_wave61_f3_kummer_cdt.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `4.60s`, zero Lean); **`[H]`** = conditional / asymptotic interpretation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0/1 discipline). Delivers: (1) an unconditional all-$K \ge 2$ `[P]` proof upgrading `Theorem M` row `F3` (bounded-offset finite edits $d(x) \in \{1, 7, 13, 19, 25, 31, 37, 43\}$) from `[H]` to `100% PROVED [P]`, verified by exact replay across all `K = 2..500`, (2) the first high-precision Dimitrov / Kummer algebraic-integer house, Mahler-measure, and angular-equidistribution scan on $\beta = Q_A(\theta, 3)/(2 - \theta) \in \mathbb{Q}(3^{K/S})$ across all 6 landmark cycles vs. Sturmian/Raney non-cycle controls and critical `K = 2..22`, and (3) independent verification of `Theorem 25A` (Schubert matroid $M_{K^*}(L)$ spanning sets & exhaustive strong basis exchange through `L = 16`) plus 50-digit verification of `Theorem 6c` shared-cutoff `CSR` constants and Parseval bounds.

---

## Executive Verdict

| Experiment | Core Question | Exact Verified Result | Verdict |
|---|---|---|---|
| **Exp 1 (`[P]+[C]`)** | Does bounded-offset `U_d` (`d(x) ∈ {1, 7, …, 43}`, `d(x) = 1` outside a finite set) admit an explicit simple primitive cycle of **EVERY** length `K ≥ 2` unconditionally? | **Proved unconditionally `[P]` for ALL `K ≥ 2`** via mod-`3` disjoint ascent (`a = 1`, `≡ 2 mod 3`) / descent (`a = 2`, `≡ 1 mod 3`, contraction step `r(u_{m+1}) - r(u_m) ∈ {1, 2}`) + 9-landing finite connector table (`27` paths of lengths `{5, 6, 7}` in `Z_conn`, covering all `K ≥ 6`) + four `e = 1` base cycles (`K = 2..5`). Exact cycle replay across all **`499/499`** lengths `K = 2..500` (`0.19s`): **`0` failures, `0` self-intersections**, median `e(K)/K = 0.6474` (`e(500) = 318`). Separately, `Basin(1)` BFS sharpens `K = 2..40` to **`39/39` with `e(K) ≤ 4`**, while the Edit-Count Dichotomy (`[P]`) proves `e(K) = O(1)` is impossible on any bounded-`x_min` family under Collatz. | **`THEOREM M` ROW `F3` UPGRADED FROM `[H]` TO `100% PROVED [P]` FOR ALL `K ≥ 2`** |
| **Exp 2 (`[P]+[C]`)** | Does `β = Q_A(θ)/(2 - θ) ∈ ℤ[3^{K/S}]` (or `β / x_0` or `b(A)β`) sit near Dimitrov's small-height regime `|ᾱ| ≈ 1 + c/S` or separate real cycles from non-cycles? | **Exact algebraic & empirical kill of raw `β` (`[P]+[C]`):** Exact identity `c_r = 3^{K-k(r+1)} T^{r+1}(x_A)` (`0` mismatches) proves all coefficients share one sign, forcing `|β̄| = |β(θ)| > S · 3^{K-1}` (even after primitive GCD reduction!) and `|β̄| / |x_A| = (1 + O(S|2-θ|)) S · 2^{S-1}` — **100% cycle-blind**. Across all 6 landmarks (`60`-digit decimal error `≤ 7.1e-15`) and critical `K = 2..22`: `|β̄|/|β(θ)| = 1.000000` identically (`max_{m>0}/|β(θ)| ≤ 1.2e-2`), **every conjugate `|β_m| > 1` for `K ≥ 3`**, Weil height grows linearly `h(bβ) ≈ (K-1) ln 3 + ln b` (`46.69` vs Dimitrov `0.0027` at `41+`, **`17,000×` too large!**), and `W45B (41, 65+)` (`b=29`) matches Sturmian non-cycle (`b=4.2e17`) to `0.003` (`h_∞ = 43.323` vs `43.326`). | **RAW `β = Q_A(θ)/(2-θ)` KILLED FOR DIMITROV / CONTINENT 27 (EXPONENTIAL HEIGHT, CYCLE-BLIND)** |
| **Exp 3 (`[P]+[C]`)** | Does `Theorem 25A` (`E_1(L) = Spanning(M_{K*}(L))`) hold independently through `L = 16`, and do the Wave 60 `Theorem 6c` constants & Parseval bounds check out? | **Exact bit-for-bit equality `E_1(L) == Spanning(M_{K*}(L)) == DualIndep(M*)`** for all `L = 6..16` (`|E_1(16)| = 2,114`, `|B(16)| = 961`), with **`3,620,332` exhaustive ordered strong basis-exchange checks** (`2,818,830` at `L = 16`) passing with **`0` weak, `0` strong, `0` dual, `0` `ULC(L)` failures** (`9/9` identical on `5n+1` control, confirming Collatz-blindness). Exact 50-digit `Theorem 6c` caps: `κ = 0.050044472811669...`, `c_0 < 1/(2(1+κ)) = 0.4761703...` (`0.4762` 4-sig-fig), `c_1 < 0.0238297...` (`0.02383`), and `0/30` Parseval violations on `R_j(K, L)` (`max ratio = 0.4032 ≤ 0.5`). | **`THEOREM 25A` & `CSR 6c` CONSTANTS INDEPENDENTLY CERTIFIED (`0` FAILURES)** |

---

## 1. Experiment 1 — Unconditional All-`K ≥ 2` `[P]` Proof for `Theorem M` Class `F3` (`0.19s`)

### 1.1 Unconditional Construction & Proof for Every `K ≥ 2` (`[P]`)

Let $D_{\mathrm{F3}} := \{1, 7, 13, 19, 25, 31, 37, 43\} \equiv 1 \pmod 6$ and $U_d(x) := (3x + d(x))/2^{v_2(3x + d(x))}$ on odd positive integers. Since $3x + d \equiv 1 \pmod 3$, every step satisfies $U_d(x) \equiv (-1)^{v_2(3x + d)} \pmod 3$: odd $2$-adic valuations land in $2 \pmod 3$, and even valuations land in $1 \pmod 3$.

1. **Base cases $K \in \{2, 3, 4, 5\}$ (each with a single edited point, `e(K) = 1`):**
   - `K = 2`: `1 → 5 → 1` (`d(1) = 7`),
   - `K = 3`: `5 → 17 → 13 → 5` (`d(5) = 19`),
   - `K = 4`: `1 → 17 → 13 → 5 → 1` (`d(1) = 31`),
   - `K = 5`: `1 → 11 → 17 → 13 → 5 → 1` (`d(1) = 19`).
2. **Upward leg ($m \ge 0$ steps, `a = 1`, strictly increasing, $\ge 251$, all $\equiv 2 \pmod 3$):**
   Start at $u_0 = 251 \equiv 2 \pmod 3$. For each $j = 0, \dots, m - 1$, pick $d_\uparrow(u_j) := 1$ if $u_j \equiv 3 \pmod 4$ and $d_\uparrow(u_j) := 7$ if $u_j \equiv 1 \pmod 4$. Then $3 u_j + d_\uparrow(u_j) \equiv 2 \pmod 4$, so $u_{j+1} = (3 u_j + d_\uparrow(u_j))/2$ satisfies $\frac{3}{2} u_j + \frac{1}{2} \le u_{j+1} \le \frac{3}{2} u_j + \frac{7}{2}$, $u_0 < u_1 < \dots < u_m$, and $u_j \equiv 2 \pmod 3$ for all $j \ge 0$.
3. **Downward leg ($r(u_m) \ge 1$ steps, `a = 2`, strictly decreasing, all $\equiv 1 \pmod 3$):**
   From $w_0 = u_m$, while $w_t > 199$, pick the unique $d_\downarrow(w_t) \in \{1, 7, 13, 19\}$ with $3 w_t + d_\downarrow(w_t) \equiv 4 \pmod 8$ (explicitly $1, 19, 13, 7$ for $w_t \equiv 1, 3, 5, 7 \pmod 8$). Then $v_2(3 w_t + d_\downarrow(w_t)) = 2$, $w_{t+1} = (3 w_t + d_\downarrow(w_t))/4 \equiv 1 \pmod 3$, and $w_t \ge 201 > 19 \implies w_{t+1} < w_t$. Stopping at the first $r = r(u_m) \ge 1$ with $w_r \le 199$ forces $w_{r-1} \ge 201$, hence $w_r \ge (3 \cdot 201 + 1)/4 = 151$, so $w_r$ always lands in the **9-element set**
   $$S_{\mathrm{land}} \;=\; \{151, 157, 163, 169, 175, 181, 187, 193, 199\}.$$
4. **Lemma 1 — Exact Contraction Sandwich & Step Bound (`[P]`):**
   Since $1 \le d_\downarrow(w) \le 19$, induction gives $1 + (3/4)^t (u_m - 1) \le w_t \le 19 + (3/4)^t (u_m - 19)$ for $0 \le t \le r(u_m)$. Evaluating at $t = r - 1$ ($w_{r-1} \ge 201$) and $t = r$ ($w_r \le 199$) yields
   $$\log_{4/3}\!\left(\frac{u_m - 1}{198}\right) \;\le\; r(u_m) \;\le\; \log_{4/3}\!\left(\frac{u_m - 19}{182}\right) + 1.$$
   Because $u_m \ge 251$, we have $\frac{u_{m+1} - 19}{u_m - 1} < \frac{3}{2} < \frac{u_{m+1} - 1}{u_m - 19}$ for every $m \ge 0$, forcing
   $$0.1169 \;<\; \log_{4/3}\!\left(\frac{273}{198}\right) - 1 \;<\; r(u_{m+1}) - r(u_m) \;<\; \log_{4/3}\!\left(\frac{297}{182}\right) + 1 \;<\; 2.7022.$$
   Since $r(u_{m+1}) - r(u_m) \in \mathbb{Z}$, we obtain $r(u_{m+1}) - r(u_m) \in \{1, 2\}$ and $L_{\mathrm{leg}}(m) := m + r(u_m)$ satisfies $L_{\mathrm{leg}}(0) = 1$ ($251 \xrightarrow{19} 193$) and $L_{\mathrm{leg}}(m+1) - L_{\mathrm{leg}}(m) \in \{2, 3\}$ for **every $m \ge 0$**.
5. **Finite 9-Landing Connector Table (`27` verified paths of lengths `{5, 6, 7}`):**
   Define the connector zone $Z_{\mathrm{conn}} := \{x \text{ odd} : 1 \le x \le 149\} \cup \{x \text{ odd} : 151 \le x \le 249,\; x \equiv 2 \pmod 3\}$. Every vertex of $Z_{\mathrm{conn}}$ is $< 251$ (disjoint from the upward leg $\{u_0, \dots, u_m\} \ge 251$) and either $< 151$ or $\equiv 2 \pmod 3$ (disjoint from the entire downward leg $\{w_1, \dots, w_r\} \equiv 1 \pmod 3$ with $w_j \ge 151$). Exhaustive verification finds explicit simple paths $w = c_0 \to c_1 \to \dots \to c_\ell = 251$ with $c_1, \dots, c_{\ell-1} \in Z_{\mathrm{conn}}$ for **all 9** $w \in S_{\mathrm{land}}$ and **all 3** lengths $\ell \in \{5, 6, 7\}$ (`27 / 27` verified, `max d = 43`).
6. **Completeness & Simplicity for ALL $K \ge 6$ (`[P]`):**
   Setting $a_m := L_{\mathrm{leg}}(m) + 5$, we have $a_0 = 6$ and $a_{m+1} - a_m \in \{2, 3\}$ for all $m \ge 0$, so $\bigcup_{m \ge 0} \{a_m, a_m + 1, a_m + 2\} = \mathbb{Z}_{\ge 6}$. Every constructed cycle has pairwise distinct vertices (upward $\ge 251, \equiv 2 \pmod 3$; downward interior $\ge 201, \equiv 1 \pmod 3$; landing $\in [151, 199], \equiv 1 \pmod 3$; connector interior $\in Z_{\mathrm{conn}}$), hence is a **simple primitive cycle of exact length $K$** with $d(x) = 1$ outside a finite edited set of size $e(K) < K$. $\square$

### 1.2 Exact Cycle Replay Across ALL `K = 2..500` & Edit-Count Dichotomy (`[P]+[C]`)

Replaying every single constructed cycle across `K = 2..500` (`499/499` lengths, `0.19s`): **`0` failures, `0` self-intersections, `0` non-primitive periods**. On `K = 6..500`, `e(K)/K` has `min = 0.2727`, `median = 0.6474`, `max = 0.8372` (exact asymptotic expectation `≈ 0.50 · 0.415 + 0.75 · 0.585 = 0.646` since `d = 1` is free on `50%` of upward steps and `25%` of downward steps).

| `K` | `e(K)` | `e(K) / K` | `(m, r, ℓ)` | `max_x` bit-length | Replay Status |
|---:|---:|---:|---|---:|:---:|
| `2` | `1` | `0.500` | base `[1, 5]`, `d(1)=7` | `3` | **PASS** |
| `3` | `1` | `0.333` | base `[5, 17, 13]`, `d(5)=19` | `5` | **PASS** |
| `4` | `1` | `0.250` | base `[1, 17, 13, 5]`, `d(1)=31` | `5` | **PASS** |
| `5` | `1` | `0.200` | base `[1, 11, 17, 13, 5]`, `d(1)=19` | `5` | **PASS** |
| `6` | `4` | `0.667` | `(0, 1, 5)` | `8` | **PASS** |
| `10` | `3` | `0.300` | `(1, 3, 6)` | `9` | **PASS** |
| `20` | `13` | `0.650` | `(5, 9, 6)` | `11` | **PASS** |
| `40` | `21` | `0.525` | `(13, 20, 7)` | `16` | **PASS** |
| `100` | `62` | `0.620` | `(38, 55, 7)` | `31` | **PASS** |
| `200` | `130` | `0.650` | `(80, 114, 6)` | `55` | **PASS** |
| `300` | `186` | `0.620` | `(122, 173, 5)` | `80` | **PASS** |
| `400` | `252` | `0.630` | `(163, 231, 6)` | `104` | **PASS** |
| `500` | `318` | `0.636` | `(205, 290, 5)` | `128` | **PASS** |

- **Sharpened Small-Edit Audit on `K = 2..40` (`[C]`):** BFS from anchors `{1, 5}` followed by pure `3n + 1` return covers **all `39/39` lengths `K = 2..40` with `e(K) ≤ 4` edited points** (`e=1`: 5 lengths, `e=2`: 9, `e=3`: 21, `e=4`: 4), strictly tightening Wave 60's `e(K) ≤ 8`.
- **Edit-Count Dichotomy (`[P]` / `[H]`):** Why does an unconditional all-$K$ construction require growing $e(K)$ rather than $e(K) = O(1)$?
  1. **Bounded-`x_min` Obstruction (`[P]` conditional on Collatz):** If every pure `3n + 1` orbit reaches `1`, then starting from any bounded `x_min ≤ B` with at most $e_0$ edited transitions (`≤ 7` choices per edit) and deterministic finite pure-`3n + 1` segments generates a **finite** reachable tree, capping cycle length at $K \le K_{\max}(B, e_0) < \infty$. Thus **no bounded-`x_min` family can achieve `e(K) = O(1)`** as $K \to \infty$.
  2. **Unbounded-`x_min` Telescoping Bound (`[P]`):** For any `U_d`-cycle ($d_j \le 43$), multiplying $2^{a_j} \le (x_j / x_{j+1})(3 + 43/x_{\min})$ over the cycle gives $2^S \le (3 + 43/x_{\min})^K$, forcing $x_{\min} \le C \cdot K^{14.3}$ via Rhin's bound — leaving any $e(K) = O(1)$ all-$K$ family equivalent to solving the perturbed global Diophantine cycle equation $(2^S - 3^K) x_0 = Q(A) + \sum_{r=1}^e (d_{j_r} - 1) 3^{K-1-j_r} 2^{s_{j_r}}$.
  3. Because `Theorem M` class `F3` (and the joint finite-edit block `F2 ∪ F3 ∪ F4`) requires only a **finite** edited set for each $K$, the unconditional mod-`3` ascent-descent family upgrades `F3` all-$K$ cycles from **`[H]` to `100% PROVED [P]`**.

---

## 2. Experiment 2 — Dimitrov / Kummer Algebraic-Integer House & Mahler-Measure Scan on `β = Q_A(θ)/(2 - θ)` (`0.93s`)

### 2.1 Exact Algebraic Identities & Exponential-House Lower Bound (`[P]`)

For any cycle word $A = (a_0, \dots, a_{K-1})$ with $S = \sum a_j$, partial sums $s_j = \sum_{i < j} a_i$, $D = 2^S - 3^K$, and $Q_A(X) = \sum_{j=0}^{K-1} 3^{K-1-j} X^{s_j}$, let $\theta = 3^{K/S}$ (minimal polynomial $X^{S'} - 3^{K'}$ where $g = \gcd(K, S)$, $S' = S/g$, $K' = K/g$). Using $(2 - \theta) \sum_{r=0}^{S-1} 2^{S-1-r} \theta^r = D$, the expansion $\beta(\theta) := Q_A(\theta)/(2 - \theta) = \sum_{r=0}^{S-1} c_r \theta^r$ satisfies **exact Terras-orbit identification** (`0` mismatches across all verified words):
$$c_r \;=\; 3^{K - k(r+1)} \cdot T^{r+1}(x_A) \qquad (r = 0, \dots, S - 1), \qquad c_{S-1} = x_A = \frac{Q(A)}{D}.$$
Three immediate consequences hold unconditionally (`[P]`):
1. **Integrality Equivalence:** $D \mid Q(A) \iff \beta(\theta) \in \mathbb{Z}[\theta]$, and in general $b(A)\beta(\theta) \in \mathbb{Z}[\theta]$ is an exact algebraic integer (with monic minimal polynomial, leading coefficient $a_0 = 1$). On `{5}` `(2, 3-)`, exact arithmetic gives $\beta(\theta) = -21 - 10\theta - 5\theta^2$, $\operatorname{Tr}(\beta) = -63$, $\operatorname{Norm}(\beta) = -36$ (`|∏ β_m| = 36.0000000000`).
2. **Unconditional Exponential House Floor (Zero Cancellation at Real Embedding):** Because all $c_r = 3^{K - k(r+1)} T^{r+1}(x_A)$ carry the **same sign** on every positive cycle ($x_0 = x_{\min}$), even after dividing out any rational integer $g_{\mathrm{prim}} := \gcd(c_0, \dots, c_{S-1}) \mid x_0$ (which cannot touch $3^{K-1}$ since $\gcd(x_0, 3) = 1$), the primitive algebraic integer $\beta_{\mathrm{prim}} = \beta / g_{\mathrm{prim}} \in \mathbb{Z}[\theta]$ satisfies
   $$|\overline{\beta_{\mathrm{prim}}}| \;\ge\; |\beta_{\mathrm{prim}}(\theta)| \;=\; \frac{1}{g_{\mathrm{prim}}} \sum_{r=0}^{S-1} |c_r| \theta^r \;>\; 3^{K-1} \qquad (\text{growing as } S \cdot 3^{K-1}).$$
3. **Cycle-Blind Normalized House Identity:** At every critical $(K, S)$ where $|\overline{\beta}| = |\beta(\theta)|$,
   $$\frac{|\overline{\beta}|}{|x_A|} \;=\; \frac{Q_A(\theta)}{Q_A(2)} \sum_{r=0}^{S-1} 2^{S-1-r} \theta^r \;=\; \big(1 + O(S|2 - \theta|)\big)\, S \cdot 2^{S-1},$$
   which depends solely on $(K, S)$ and word balance — completely independent of $D \mid Q(A)$.

### 2.2 Six Landmark Cycles vs. Sturmian-Balanced & Random Raney Controls (`60`-Digit Decimal Cross-Checked)

Every conjugate $\beta(\zeta_{S'}^m \theta)$ ($m = 0, \dots, S' - 1$) was evaluated with cancellation-free $2 - \theta = D / \sum 2^{S-1-r}\theta^r$ and cross-checked against 60-digit `Decimal` trig (`max error ≤ 7.1e-15`). We compare each real cycle against (a) the Sturmian non-cycle word at the exact same $(K, S)$ and (b) the mean of `50` random Raney-balanced non-cycle words at $(K, S)$, alongside Dimitrov's Schinzel–Zassenhaus threshold $\mathrm{Dim}_h := \frac{\ln 2}{4 S'}$ (`h(bβ) = (1/S') log M(bβ)`, `h_∞ = (1/S') ∑ max(0, log|β_m|)`):

| Witness / Control | `S'` | `b` | `\|β̄\|/\|β(θ)\|` | `max_{m>0}/\|β(θ)\|` | `h(bβ)` | `h_∞(β)` | `h_∞(β/x_0)` | `Dim_h` | `ln(\|β̄\|/\|x_A\|)` | `ln(S 2^{S-1})` | `>1` | `R_1` | `D_KS` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`{5}` `(2, 3-)`** | `3` | `1` | `1.000000` | `1.19e-02` | `1.3833` | `1.383` | `0.847` | `0.0578` | `2.541` | `2.48` | `1/3` | `0.288` | `0.297` |
| *Sturm / Raney ctrl* | `3` | `1` / — | `1.000000` | — | — | `1.383` / `1.561` | — | `0.0578` | `2.541` / `2.570` | `2.48` | — | `0.288` / `0.685` | `0.297` / `0.370` |
| **`{17}` `(7, 11-)`** | `11` | `1` | `1.000000` | `4.35e-03` | `6.1318` | `6.132` | `3.299` | `0.0158` | `9.373` | `9.33` | `11/11` | `0.211` | `0.166` |
| *Sturm / Raney ctrl* | `11` | `139` / — | `1.000000` | — | — | `6.180` / `7.623` | — | `0.0158` | `9.383` / `9.395` | `9.33` | — | `0.194` / `0.149` | `0.118` / `0.149` |
| **`{187}` `(17, 27+)`** | `27` | `5` | `1.000000` | `2.73e-03` | `18.5917` | `16.982` | `11.751` | `0.0064` | `21.289` | `21.32` | `27/27` | `0.228` | `0.147` |
| *Sturm / Raney ctrl* | `27` | `5.1e6` / — | `1.000000` | — | — | `17.021` / `19.620` | — | `0.0064` | `21.282` / `21.279` | `21.32` | — | `0.255` / `0.083` | `0.115` / `0.097` |
| **`W57` `(22, 34-)`** (`g=2`) | `17` | `25` | `1.000000` | `7.31e-03` | `25.6147` | `22.396` | `17.668` | `0.0102` | `26.850` | `26.40` | `17/17` | `0.095` | `0.119` |
| *Sturm / Raney ctrl* | `17` | `4.6e4` / — | `1.000000` | — | — | `23.156` / `25.587` | — | `0.0102` | `26.964` / `27.016` | `26.40` | — | `0.157` / `0.184` | `0.095` / `0.139` |
| **`W57` `(28, 44-)`** (`g=4`) | `11` | `121` | `1.000000` | `2.69e-03` | `34.4085` | `29.613` | `22.623` | `0.0158` | `33.797` | `33.59` | `11/11` | `0.168` | `0.160` |
| *Sturm / Raney ctrl* | `11` | `139` / — | `1.000000` | — | — | `30.637` / `33.157` | — | `0.0158` | `33.840` / `33.856` | `33.59` | — | `0.194` / `0.274` | `0.118` / `0.174` |
| **`W45B` `(41, 65+)`** | `65` | `29` | `1.000000` | `1.42e-03` | `46.6898` | **`43.323`** | `35.077` | `0.0027` | **`48.528`** | `48.54` | `65/65` | `0.221` | `0.137` |
| *Sturm / Raney ctrl* | `65` | `4.2e17` / — | `1.000000` | — | — | **`43.326`** / `48.288` | — | `0.0027` | **`48.525`** / `48.524` | `48.54` | — | `0.231` / `0.034` | `0.091` / `0.055` |

### 2.3 Full Critical Scan Across `K = 2..22` (`S = round(K log₂ 3)`)

Across all `21` critical lengths `K = 2..22` (Sturmian word + `20` random Raney controls per `(K, S)`): `|β̄| / |β(θ)| = 1.000000` on **`100%`** of tested words (`441/441`), **every** Galois conjugate satisfies `|β_m| > 1` for every `K ≥ 3`, `min_m |β_m|` grows exponentially as `~3^{K-1}/S` (`2.21` at `K=3` → `2.05e9` at `K=22`), and `h_∞(β) / ((K - 1) ln 3)` locks tightly to `0.94..1.05`:

| `K` | `S` | `g` | `S'` | `\|D\|` | Sturm `h_∞` | Raney `h_∞` | `(K-1) ln 3` | Ratio | `min_m \|β_m\|` | `>1` | `ln(\|β̄\|/\|x_A\|)` | `Dim_h` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `3` | `1` | `3` | `1` | `1.3833` | `1.5607` | `1.099` | `1.259` | `7.53e-01` | `1/3` | `2.541` | `0.0578` |
| `3` | `5` | `1` | `5` | `5` | `1.9489` | `2.6218` | `2.197` | `0.887` | `2.21e+00` | `5/5` | `4.272` | `0.0347` |
| `5` | `8` | `1` | `8` | `13` | `4.1240` | `5.3529` | `4.394` | `0.938` | `1.63e+01` | `8/8` | `6.892` | `0.0217` |
| `7` | `11` | `1` | `11` | `139` | `6.1799` | `7.4660` | `6.592` | `0.938` | `1.57e+02` | `11/11` | `9.383` | `0.0158` |
| `9` | `14` | `1` | `14` | `3,299` | `8.2392` | `9.8696` | `8.789` | `0.937` | `1.26e+03` | `14/14` | `11.806` | `0.0124` |
| `12` | `19` | `1` | `19` | `7,153` | `11.6390` | `13.8026` | `12.085` | `0.963` | `3.51e+04` | `19/19` | `15.433` | `0.0091` |
| `15` | `24` | `3` | `8` | `2,428,309` | `16.2087` | `17.4883` | `15.381` | `1.054` | `2.89e+06` | `8/8` | `18.976` | `0.0217` |
| `17` | `27` | `1` | `27` | `5,077,565` | `17.0209` | `19.6372` | `17.578` | `0.968` | `8.39e+06` | `27/27` | `21.282` | `0.0064` |
| `19` | `30` | `1` | `30` | `88,519,643` | `19.1786` | `21.7552` | `19.775` | `0.970` | `7.38e+07` | `30/30` | `23.576` | `0.0058` |
| `22` | `35` | `1` | `35` | `2,978,678,759` | `22.4592` | `26.1419` | `23.071` | `0.973` | `2.05e+09` | `35/35` | `27.036` | `0.0050` |

**Decisive Verdict for Continent 27 (`[P]+[C]`):**
- The raw Kummer encoder $\beta = Q_A(\theta)/(2 - \theta) \in \mathbb{Z}[3^{K/S}]$ is **exponentially outside** Dimitrov's small-height regime ($h(b\beta) \sim K \ln 3$ vs. $\mathrm{Dim}_h = \frac{\ln 2}{4 S'}$, a `17,000×` gap by `K = 41`), exhibits **zero Bilu unit-circle concentration** (`100%` of conjugates exceed `1` and grow as `~3^{K-1}` for all `K ≥ 3`, while the real conjugate `m = 0` spikes another `10^2–10^3×` above all non-real conjugates), and is **completely cycle-blind** at the Archimedean places (`W45B (41, 65+)` with `b = 29` and Sturmian `(41, 65)` with `b = 4.2e17` agree to `0.003` on `h_∞` and `ln(|β̄|/|x_A|)`).
- Any viable Continent 27 arithmetic-capacity / holonomy attack **cannot** apply Dimitrov/Bilu directly to $\beta = Q_A(\theta)/(2 - \theta)$ or $\beta/x_0$; it would require a genuinely **unit-scale** (bounded-height, $h \to 0$) integer power-series or cyclotomic/holonomic encoder whose integrality still encodes $D \mid Q(A)$ uniformly in $K$.

---

## 3. Experiment 3 — Independent Verification of `Theorem 25A` (`L = 6..16`) & Shared-Cutoff `CSR 6c` Audit (`3.48s`)

### 3.1 Independent Verification of `Theorem 25A` (Schubert Matroid `M_{K*}(L)` Dual Bases, `L = 6..16`)

Generating $E_1(L)$ directly from the raw Terras inequality $3^{k_s(w)} > 2^s$ (`1 ≤ s ≤ L`), independently generating the Schubert bases $\mathcal{B}(M_{K^*}(L)) = \{\{i_0 < \dots < i_{K^*-1}\} \subset [0, L) : i_j \le \lfloor j \log_2 3 \rfloor\}$, taking the direct upward closure (`Spanning(M)`) and dual downward closure (`Indep(M*)`), and exhaustively testing **weak + strong basis exchange** on every ordered pair $(B_1, B_2) \in \mathcal{B}^2$ (`B_1 ≠ B_2`) and every $x \in B_1 \setminus B_2$:

| `L` | `K*(L)` | `\|E_1(L)\|` | `\|B\| = \|B*\|` | Ordered Exchange Checks | Weak Fails | Strong Fails | Dual Fails | `ULC(L)` Fails | Time |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `6` | `4` | `8` | `3` | `6` | `0` | `0` | `0` | `0` | `0.000s` |
| `7` | `5` | `13` | `7` | `54` | `0` | `0` | `0` | `0` | `0.000s` |
| `8` | `6` | `19` | `12` | `186` | `0` | `0` | `0` | `0` | `0.000s` |
| `9` | `6` | `38` | `12` | `186` | `0` | `0` | `0` | `0` | `0.000s` |
| `10` | `7` | `64` | `30` | `1,542` | `0` | `0` | `0` | `0` | `0.002s` |
| `11` | `7` | `128` | `30` | `1,542` | `0` | `0` | `0` | `0` | `0.002s` |
| `12` | `8` | `226` | `85` | `15,546` | `0` | `0` | `0` | `0` | `0.015s` |
| `13` | `9` | `367` | `173` | `71,750` | `0` | `0` | `0` | `0` | `0.065s` |
| `14` | `9` | `734` | `173` | `71,750` | `0` | `0` | `0` | `0` | `0.070s` |
| `15` | `10` | `1,295` | `476` | `638,940` | `0` | `0` | `0` | `0` | `0.609s` |
| `16` | `11` | **`2,114`** | **`961`** | **`2,818,830`** | `0` | `0` | `0` | `0` | `2.648s` |

- **Totals (`L = 6..16`):** `11/11` exact bit-for-bit set equalities `E_1(L) == Spanning(M_{K*}(L)) == DualIndep(M*)`, exact per-slice `|E_K(L)| == I_{L-K}(M*)`, **`3,620,332` exhaustive ordered strong basis-exchange checks with `0` failures**, and `0` `ULC(L)` violations.
- **Collatz-Blindness Control (`5n + 1`, `L = 6..14`):** `9/9` exact set equalities (`7,917` words, `0` mismatches) under `5^k > 2^s`, independently confirming `Theorem 25A` is a pure support-level fact.

### 3.2 Shared-Cutoff `CSR Theorem 6c` Exact 50-Digit Constants & Parseval Audit (`[P]+[C]`)

With 60-digit `Decimal` arithmetic:
- $\alpha = \log_3 2 = 0.630929753571457\dots$,
- $H_2(\alpha) = 0.949955527188331\dots$,
- $\kappa = 1 - H_2(\alpha) = 0.050044472811669\dots$.

For `j(L) = ⌊c_0 log₂ log₂ L⌋`, balancing the shared-cutoff frequency budget $2^j T(\eta) \sim 2^{(1 + \kappa) j}$ against $|\mathcal{B} \cap [1, k]| \le C k^\theta$ yields the exact strict upper caps:

| Bad-Scale Budget `θ` | Exact `c_0 < θ / (1 + κ)` | Wave 60 4-Sig-Fig | Safe Strict `c_0` | Exact `c_1 = κ c_0 < θκ / (1 + κ)` | Wave 60 4-Sig-Fig |
|---|---:|---:|---:|---:|---:|
| **`θ = 1/2`** (`O(√k)`) | **`0.476170307969115`** | `0.4762` *(rounded up `+3.0e-5`)* | `≤ 0.47617` | **`0.023829692030885`** | `0.02383` *(rounded up `+3.1e-7`)* |
| **`θ = 1`** (density-`0`) | **`0.952340615938231`** | `0.9523` *(rounded down)* | `≤ 0.95234` | **`0.047659384061769`** | `0.04766` *(rounded up `+6.2e-7`)* |

- **Exact Parseval Bound Verification on `R_j(K, L)` (`30` slices across `L ∈ {16, 20}`, `j ∈ {2, 4, 6, 8, 10}`, `K ∈ [K*, K* + 2]`):** Using exact radix-2 FFT on $\mathbb{Z}/2^j\mathbb{Z}$, Parseval's identity $\sum_{a \neq 0} |\widehat{\mathbf{1}_{R_j}}(a)|^2 = p(1 - p)$ holds to `< 1e-11` on all `30/30` slices, and $\sum_{a \neq 0} |\widehat{\mathbf{1}_{R_j}}(a)| \le 2^{j/2}$ holds with **`0` failures** and `max ratio = 0.4032` (`L = 16, K = 11, j = 4`, strictly below the unconditional Cauchy–Schwarz cap `0.5000`).
