# Wave 149B — Continent 263 (Möbius $\mu$, Liouville $\lambda$, Collatz–Chowla, Pólya Sign-Flips & Kempner $S(x_t)$ Rigidity, Test 290) & Continent 264 (Kloosterman Sums $K(x_t,x_{t+1};p)$, Salié Sums, Ramanujan Sums $c_q(x_t)$ & Katz Sato–Tate Moments, Test 291)

> **Wave:** 149B (Continents `263–264`, Elimination Filter Tests `290–291`, **Candidate Dossier `#98`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 263 (Test 290): Möbius $\mu(x_t)$, Liouville $\lambda(x_t)$, Collatz–Chowla Correlations, Pólya $s=1/2$ Sign-Flips, & Kempner Function $S(x_t)$ Rigidity

# Wave 149B-A — Continent 263 (`Test 290`): Möbius $\mu(x_t)$, Liouville $\lambda(x_t)$, Collatz–Chowla Correlations, Pólya Sign-Bias Forensics, Sarnak Disjointness, $k$-Free & Cubeful Automata, and Kempner $S(x_t)$ / Golomb–Dickman $P^+(x_t)$ Rigidity

**Scope:** Stage-1 fast-kill, exact proof, and certified computational census of multiplicative-sign functions ($\mu, \lambda$), $k$-free ($k \ge 2$) and fixed-$\Omega$ confinement, pure non-cubefree ($p^3 \mid x_t$) automata, and Kempner / Smarandache $S(x_t)$ & Golomb–Dickman $P^+(x_t)$ rigidity on the accelerated odd Collatz map $T(x) = (3x+1)/2^{a(x)}$ ($a(x) = v_2(3x+1)$), calibrated against Gate-0 controls ($3x-1$, $3x+5$, $5x+1$, and the complete catalog of **404** nontrivial primitive positive $3x \pm d$ cycles with odd $1 \le |d| \le 299$, $3 \nmid d$, totaling **5,943** nodes).

**Prior-Art Credit:** Continent 241 (`C241`) previously proved the $k = 2$ squarefree lag-1 survival identity $\mathbb{E}[\mu^2(x_0)\mu^2(x_1)] = \prod_{p \ge 5}(1 - 2/p^2) = 0.829631$ on $\mathbb{Z}_{(6)}^\times$ and pure-squareful ($p^2 \mid x_t$) finite-prime automaton kills ($\{p,q\}$ universally, $\{5,7,11\}$ with $\mu^* = 41/3$, and $\{5,7,11,13\}$ with $\mu^* > 4.0$). Continent 263 credits `C241` and explores strictly new territory: sign cancellation of $\lambda$ and $\mu$ (Collatz–Chowla bridge, Pólya $s=1/2$ Perron sign flips, Sarnak mod-8 real-character constructive interference), $k$-free ($k \ge 3$) Euler laws, pure non-cubefree ($p^3 \mid x_t$) automata, fixed-$\Omega$ and pure-sign confinement, and Kempner $S(x_t)$ & Golomb–Dickman $P^+(x_t)$ rigidity.

**Epistemic Legend:** `[P]` Proved mathematically (exact proof below) · `[C]` Certified exact computation (C11/Python replay verified with zero warnings under `ulimit -v 240000` and `timeout 12s`) · `[R]` Refuted / disproved hypothesis · `[H]` Heuristic / structural barrier analysis.

---

## Executive Summary

1. **Pillar 1 — Exact Collatz–Chowla Bridge, Zero Sign Correlation, & Pólya $s=1/2$ Sign-Flip Forensics (`[P][C][H]`):**
   - **Exact Collatz–Chowla Identity (`[P][C]`):** For every odd prime slope $q$, odd $d$ with $q \nmid d$, and every odd $x_t \ge 1$ with $qx_t + d > 0$,
     $$\lambda(x_t)\lambda(x_{t+1}) = -(-1)^{a_t}\,\lambda(qx_t)\lambda(qx_t+d),$$
     with the exact $K$-step cycle-parity corollary $\prod_{t=0}^{K-1} \lambda(qx_t)\lambda(qx_t+d) = (-1)^{K+S}$ ($S = \sum a_t$) and the exact upward Möbius companion $\mu(x_t)\mu(x_{t+1}) = \mu(qx_t)\mu(qx_t+d)$ whenever $a_t = 1$ and $q \nmid x_t$ (whereas $\mu(qx_t+d) = 0$ identically for $a_t \ge 2$). Verified with **`0` errors across `3,000,000` transitions** (`10^6` each on `3x+1`, `3x-1`, `5x+1`) and **`0 / 404`** errors across all primitive cycles.
   - **Zero Chowla Sign Correlation (`[C]`):** Across zero-truncation linear-sieve domains up to $x \le 4{,}000{,}000$, lag-1 through lag-4 correlations of $\lambda(x_t)$ and $\mu(x_t)$ — both unconditional and stratified by $a_t \in \{1, 2, 3, 4\}$ — are consistent with zero ($|z| \le 1.89$ across all 24 lag-1 tests on `3x+1`, `3x-1`, `5x+1`; e.g. `3x+1` lag-1 $\lambda$: $r = +0.000579, z = +0.82$; $\mu$: $r = +0.000676, z = +0.96$).
   - **Exact Pólya $s = 1/2$ Perron Amplification & Sign-Flip Theorem (`[P][C]`):** Decomposing $L_{\mathrm{out}}(M) = \sum_{x \le M\text{ odd}} \lambda(T(x))$ and $L_{qx+d}(M) = \sum_{x \le M\text{ odd}} \lambda(qx+d)$ over preimage slices $2^a y \equiv d \pmod q$ via Dirichlet characters yields exact $s = 1/2$ Perron main-term coefficients matching all `4M`-scale observations:
     - Classical odd Pólya $L_{\mathrm{odd}}(M)/\sqrt{M}$: theory **`-1.1690`**, observed (`4M`) **`-1.1660`**.
     - Accelerated `3x+1` output $L_{\mathrm{out}}(M)/\sqrt{M}$: theory **`-4.0008`** (**$3.42\times$ amplification** of negative Pólya bias), observed **`-3.8800`** (`1M`: `-4.0120`).
     - Unaccelerated `3x+1` raw $L_{3x+1}(M)/\sqrt{M}$: theory **`+1.5104`** (**sign flips positive!**), observed **`+1.5770`**.
     - **Gate-0 sign separation:** on `3x-1`, $\chi_3$ reverses sign, keeping $L_{3x-1}(M)/\sqrt{M}$ **negative** (theory **`-0.1876`**, observed **`-0.2140`**), while `5x+1` flips positive (theory **`+1.7562`**, observed **`+2.2345`** at `2M`).
   - **Sarnak Disjointness & Constructive Mod-8 Real-Character Interference (`[P][C]`):** Asymptotically $\mathbb{E}[\lambda(x)(-1)^{a(x)}] = 0$ (and all five canonical glides `27, 703, 9663, 77031, 63728127` satisfy $|z| \le 0.78$). At finite $M = 2\times 10^6$, the apparent `z = +2.41` offset on `3x+1` is **forensically unmasked** as the exact $O(M^{-1/2})$ constructive interference of all four real Dirichlet characters modulo $8$ ($\chi_0, \chi_{-4}, \chi_8, \chi_{-8}$ all enter with positive sign, summing to **`+1.4863`** $\sqrt{M}$ vs observed **`+1.7170`** $\sqrt{M}$ at `4M`), whereas on `3x-1` and `5x+1`, $\chi_{-4}$ and $\chi_{-8}$ flip sign and cancel $87.6\%$ of the shift down to **`+0.1850`** $\sqrt{M}$ (observed `4M`: **`+0.0740`** on `3x-1`, `2M`: **`+0.2461`** on `5x+1`).

2. **Pillar 2 — $k$-Free Coprime Euler Laws, Pure-Sign/Fixed-$\Omega$ Confinement, & Exact Cubeful Automata (`[P][C]`):**
   - **Unconditional $k$-Free Lag-1 Euler Theorem (`[P][C]`):** For every $k \ge 2$, odd prime $q$, and odd $d$ with $q \nmid d$, the exact asymptotic joint $k$-free survival density on $\gcd(x, 2q) = 1$ is $S_{k\text{-free}}(1; q) = \prod_{p \nmid 2q}(1 - 2/p^k)$ (crediting `C241` for $k = 2$). Confirmed to **5–6 decimal places** across all `9` $(q, k)$ entries on `3x+1`, `3x-1` (`N = 4M`), and `5x+1` (`N = 2M`): e.g. `3x+1` $k=3$: theory `0.974726` vs empirical `0.974720`; $k=4$: `0.995709` vs `0.995708`; `5x+1` $k=2$: `0.701378` vs `0.701429`; $k=3$: `0.917199` vs `0.917195`; $k=4$: `0.974241` vs `0.974243`.
   - **Unconditional Pure Non-Cubefree ($p^3 \mid x_t$) Automaton Kills (`[P][C]`):**
     - *Universal 2-Prime Kill:* For every pair of primes $5 \le p < q$, any pure $\{p,q\}$-cubeful orbit forces $2^{a_t} \equiv -3 \pmod{p^3}$ or $\pmod{q^3}$, hence $a_t \ge 7$ universally. Among all $44$ primes $5 \le p \le 199$, **`17/44` (`38.6%`) are DAG-killed** ($-3 \notin \langle 2 \rangle \pmod{p^3}$, starting at $p = 17, 23, 31, 41, 43, 47$), and all surviving primes have $a_{\min}(p^3) \ge 33$ (min at $p = 11$).
     - *Exact `P = {5, 7}` Kill:* $|V| = 2$, $a_0 \equiv 57 \pmod{100}$, $a_1 \equiv 122 \pmod{147}$, certifying the exact unbounded minimum cycle mean **$\mu^*_3(\{5, 7\}) = 89.5000 \gg \log_2 3$** ($56.5\times$ margin).
     - *Exact `P = {5, 7, 11}` Kill (`M = 57,066,625`, `|V| = 3,592`):* Auxiliary-hub Bellman–Ford certifies the exact unbounded minimum cycle mean **$\mu^*_3(\{5, 7, 11\}) = 194/5 = 38.8000 \gg \log_2 3$** ($2.84\times$ stronger than `C241`'s squareful $41/3 = 13.6667$, identically on `3x-1` by $x \mapsto -x \pmod M$; and `5x+1` on `{3, 7, 11}` is unconditionally killed with $\mu^*_3 = 425/36 = 11.8056 \gg \log_2 5$).
   - **Untruncated Longest Confinement Chains (`x0 <= 2,000,000`, `[C]`):** Pure $\lambda = +1$: `17` nodes (`16` steps, `x0 = 1,139,439`); Pure $\lambda = -1$: `20` nodes (`1,567,979`); Pure $\mu = +1$: `16` (`1,010,991`); Pure $\mu = -1$: `16` (`1,853,231`); Pure squarefree: `90` (`1,404,331`); Pure cubefree: `198` (`1,993,215`); Pure $\Omega = 1, 2, 3, 4$: `12, 15, 10, 5` nodes. All empirical retention rates match theoretical Haar densities (`~0.500` for $\lambda = \pm 1$, `~0.455` for $\mu = \pm 1$).

3. **Pillar 3 — Kempner $S(x_t)$ Non-Coincidence, Exact Iso-Kempner Floor, & Golomb–Dickman Coprimality Unmasking (`[P][R][C]`):**
   - **Refutation of Naive $P^+(x) \mid S(x)$ & Exact Theorem 3A (`[R][P][C]`):** The naive lemma "$P^+(x) \mid S(x)$ for all odd $x > 1$" is **refuted** at $x = 45 = 3^2 \cdot 5$ ($P^+(45) = 5 \nmid 6 = S(45)$, with `4,481` odd counterexamples $\le 4\times 10^6$). Using the dominant prime $p^*(x) \mid \gcd(x, S(x))$ instead yields an airtight unconditional proof (`[P]`) that for **every odd $x > 1$**, **$S(x) \nmid T(x)$**, **$S(x) \ne T(x)$**, and **$P^+(x) \nmid T(x)$** (`0` exceptions across all `1,999,999` odd $3 \le x \le 4\times 10^6$).
   - **Theorem 3B & Unconditional Iso-Kempner Lower Bound (`[P][C]`):** $S(x_t) = S(x_{t+1}) = S$ ($x_t > 1$) holds **only** if $p_1 p_2 \mid S$ for distinct odd primes $p_1 \mid x_t$ and $p_2 \mid x_{t+1}$ ($p_2 \ge 5$) — note $S$ may be even (e.g. $30 = 2\cdot 3\cdot 5$) — forcing **both** $x_t$ and $x_{t+1}$ to be strictly Kempner-anomalous ($S > P^+$) and $S$-smooth. Exhaustive elimination of all `23,084` smooth candidates for $S \in \{15, 21, 30, 33, 35\}$ (`0` hits) plus Legendre valuation algebra proves unconditionally that **every nontrivial iso-Kempner `3x+1` transition satisfies $S \ge 39$ and $\max(x_t, x_{t+1}) \ge 3^{18} = 387{,}420{,}489$**. Also `0` hits for $T(x) \mid S(x)$ ($T(x) > 1$) across all $x \le 4\times 10^6$ and all preimages $(y \cdot 2^a - 1)/3$ with odd $y \le 101, 3 \nmid y, a \le 60$.
   - **Unmasking the `−20.74σ` Golomb–Dickman Lag-1 Anticorrelation (`[C][H]`):** On $\gcd(x,6)=1$ ($x \le 1.5\times 10^6$), $\frac{\log P^+(x_t)}{\log x_t}$ exhibits a massive lag-1 anticorrelation **`r_1 = -0.029328` (`z = -20.74σ`)** and positive lag-2 bounce **`r_2 = +0.010453` (`z = +7.39σ`)** (sharpening to **`r_1 = -0.042376`, `z = -18.95σ`** on `5x+1`). We unmask this completely via small-prime pairwise coprimality $\mathrm{Cov}(\mathbf{1}_{p \mid x_0}, \mathbf{1}_{p \mid x_1}) = -1/p^2$: primes $5 \le p \le 31$ predict `r_1 = -0.0347` on `3x+1`, and adding $p = 3$ for `5x+1` predicts `r_1 = -0.0458` — a pure finite-$x$ $O(1/\log^2 x)$ coprimality artifact that vanishes as $x \to \infty$.

4. **Pillar 4 — Complete `404`-Cycle Audit & `6|d|` Primitivity Unmasking (`[C]`):**
   - Across all **404** nontrivial primitive `3x ± d` cycles (`5,943` nodes): `29` (`7.18%`) are pure $\lambda = -1$ (`27` pure prime + `2` non-prime at $d = 161, 281$ containing $125 = 5^3$), `27` (`6.68%`) pure $\mu = -1$, `168` (`41.58%`) pure squarefree, `337` (`83.42%`) pure cubefree, `395` (`97.77%`) pure 4-free, and `0` pure Kempner-anomalous.
   - Although `0/404` cycles in $|d| \le 299$ are pure $\lambda = +1$ or pure $\Omega = 2$ (due to small-integer prime excess at median $x = 835$), **Gate-0 falsification succeeds immediately** just above $|d| = 299$: `3x + 997` has the primitive cycle **`{49, 143, 713}`** (pure $\lambda = +1$, pure $\Omega = 2$), and `3x + 32759` has the primitive cycle **`{35, 1027}`** (`35 = 5\cdot 7, 1027 = 13\cdot 79$: simultaneously **pure $\mu = +1$, pure $\lambda = +1$, pure squarefree, pure cubefree, and pure $\Omega = 2$**)! On `5x+1`, `{17, 43, 27}` is pure $\lambda = -1$ (non-squarefree) and `{13, 33, 83}` is pure squarefree/cubefree.
   - An apparent prime-richness excess on the 404 cycles ($\mathbb{E}[\Omega] = 1.6138$ vs `1.7014` for size-matched odd coprime-to-6 integers) is **100% unmasked** by matching cycle primitivity $\gcd(m, 6|d|) = 1$, which shifts the baseline to $\mathbb{E}[\Omega] = 1.6254$, $P(\text{sqf}) = 0.9210$ (vs `0.9221`), and $\mathbb{E}[\log P^+/\log x] = 0.8036$ (vs `0.8012`).

5. **Pillar 5 — Honest Verdict (`[H]`):** Multiplicative sign functions ($\mu, \lambda$), $k$-free sets, and Kempner/Golomb–Dickman statistics hit the **Chowla–Sarnak–Haar Mixing Wall**: every pure sign/squarefree/semiprime confinement class admits genuine primitive $3x \pm d$ cycles, lag-1 sign correlations vanish, and the only nontrivial global structures are finite-modulus coprimality/cubeful automata and unconditional pairwise-coprimality/Kempner exclusions that do not obstruct bulk cycles or divergent orbits.

---

## Pillar 1 — Collatz–Chowla Identity, Correlations, Pólya Forensics, & Sarnak Disjointness

### 1.1 Exact Collatz–Chowla Bridge & Cycle-Parity Theorem (`[P][C]`)

**Theorem 1.1 (Collatz–Chowla Multiplicative Sign Bridge) `[P]`:**
Let $q$ be an odd prime, $d$ an odd integer with $q \nmid d$, and $T_{q,d}(x) = (qx + d)/2^{a(x)}$ where $a(x) = v_2(qx+d)$ for odd $x \ge 1$ with $qx + d > 0$. Then:
1. *(Liouville exact bridge)* For every $t \ge 0$,
   $$\lambda(x_t)\lambda(x_{t+1}) \;=\; -(-1)^{a_t}\,\lambda(qx_t)\lambda(qx_t+d).$$
   In particular, for `3x+1`, `3x-1`, and `5x+1`:
   $$\lambda(x_t)\lambda(x_{t+1}) = -(-1)^{a_t}\lambda(3x_t)\lambda(3x_t\pm 1), \qquad \lambda(x_t)\lambda(x_{t+1}) = -(-1)^{a_t}\lambda(5x_t)\lambda(5x_t+1).$$
2. *(Telescoping & Cycle-Parity Law)* For any $K$-step cycle $(x_0, \dots, x_{K-1})$ with total $2$-adic valuation $S = \sum_{t=0}^{K-1} a_t$,
   $$\prod_{t=0}^{K-1} \lambda(qx_t)\lambda(qx_t+d) \;=\; (-1)^{K+S}, \qquad \prod_{t=0}^{K-1} \lambda(qx_t+d) \;=\; (-1)^S \prod_{t=0}^{K-1} \lambda(x_t).$$
3. *(Upward Möbius bridge)* Since $\mu(2^{a_t} x_{t+1}) = 0$ for all $a_t \ge 2$ and $\mu(2 x_{t+1}) = -\mu(x_{t+1})$ for $a_t = 1$,
   $$\mu(x_t)\mu(x_{t+1}) \;=\; \mu(qx_t)\mu(qx_t+d) \qquad \text{whenever } a_t = 1 \text{ and } q \nmid x_t,$$
   whereas $\mu(qx_t+d) = 0$ identically whenever $a_t \ge 2$.

*Proof.* Complete multiplicativity of $\lambda$ gives $\lambda(qx_t) = \lambda(q)\lambda(x_t) = -\lambda(x_t)$ and $\lambda(qx_t+d) = \lambda(2^{a_t})\lambda(x_{t+1}) = (-1)^{a_t}\lambda(x_{t+1})$. Multiplying yields $\lambda(qx_t)\lambda(qx_t+d) = -(-1)^{a_t}\lambda(x_t)\lambda(x_{t+1})$; multiplying both sides by $-(-1)^{a_t}$ gives (1). Multiplying (1) over $t = 0, \dots, K-1$ along a cycle gives $\prod \lambda(x_t)^2 = 1 = (-1)^{K+S} \prod \lambda(qx_t)\lambda(qx_t+d)$, proving (2). For (3), $q \nmid x_t$ gives $\mu(qx_t) = -\mu(x_t)$ and $a_t = 1$ gives $\mu(qx_t+d) = \mu(2)\mu(x_{t+1}) = -\mu(x_{t+1})$, whose product is $+\mu(x_t)\mu(x_{t+1})$. $\square$

**Certification (`[C]`, `p1_sieve_dynamics.c`):** Verified across all $1{,}000{,}000$ odd $x \le 2{,}000{,}000$ on each of `3x+1`, `3x-1`, and `5x+1` (`0` Liouville errors out of `3,000,000`; `0` upward Möbius errors out of `1,066,667` transitions with $a_t = 1, q \nmid x_t$) and `0 / 404` cycle-parity errors across all primitive $3x \pm d$ cycles.

### 1.2 Zero-Truncation Lag-1..4 Correlations of $\lambda$ and $\mu$ (`[C]`)

Using a compact linear sieve over all odd integers up to `7,999,999` (`539,776` odd primes), every correlation below has **exactly zero truncations**:

| Map & Domain | Lag / Slice | $N$ | $\mathbb{E}[\lambda_0\lambda_k]$ | $r(\lambda)$ | $z(\lambda)$ | $\mathbb{E}[\mu_0\mu_k]$ | $r(\mu)$ | $z(\mu)$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` ($x \le 4\text{M}$) | lag-1 (all odd) | `2,000,000` | `+0.000584` | `+0.000579` | `+0.82` | `+0.000581` | `+0.000676` | `+0.96` |
| `3x+1` ($x \le 4\text{M}$) | lag-1 ($3 \nmid x$) | `1,333,333` | `+0.000604` | `+0.000593` | `+0.68` | `+0.000482` | `+0.000528` | `+0.61` |
| `3x+1` ($x \le 4\text{M}$) | lag-1 ($a=1$) | `1,000,000` | `+0.000758` | `+0.000753` | `+0.75` | `+0.000196` | `+0.000228` | `+0.23` |
| `3x+1` ($x \le 4\text{M}$) | lag-1 ($a=2$) | `500,000` | `+0.000252` | `+0.000255` | `+0.18` | `+0.000268` | `+0.000312` | `+0.22` |
| `3x+1` ($x \le 4\text{M}$) | lag-1 ($a=3$) | `250,000` | `+0.000648` | `+0.000630` | `+0.32` | `+0.001196` | `+0.001390` | `+0.70` |
| `3x+1` ($x \le 4\text{M}$) | lag-1 ($a=4$) | `125,000` | `+0.003856` | `+0.003858` | `+1.36` | `+0.004592` | `+0.005341` | `+1.89` |
| `3x+1` ($x \le 1.5\text{M}$) | lag-2 | `750,000` | `+0.002744` | `+0.002725` | `+2.36` | `+0.002507` | `+0.002915` | `+2.52` |
| `3x+1` ($x \le 1.5\text{M}$) | lag-3 | `750,000` | `+0.001347` | `+0.001323` | `+1.15` | `+0.000887` | `+0.001030` | `+0.89` |
| `3x+1` ($x \le 1.5\text{M}$) | lag-4 | `750,000` | `+0.003280` | `+0.003246` | `+2.81` | `+0.002797` | `+0.003251` | `+2.82` |
| `3x-1` ($x \le 4\text{M}$) | lag-1 (all odd) | `2,000,000` | `+0.000876` | `+0.000872` | `+1.23` | `+0.000760` | `+0.000885` | `+1.25` |
| `3x-1` ($x \le 4\text{M}$) | lag-1 ($3 \nmid x$) | `1,333,333` | `+0.001570` | `+0.001559` | `+1.80` | `+0.001147` | `+0.001257` | `+1.45` |
| `5x+1` ($x \le 2\text{M}$) | lag-1 (all odd) | `1,000,000` | `+0.000060` | `+0.000054` | `+0.05` | `+0.000111` | `+0.000134` | `+0.13` |
| `5x+1` ($x \le 2\text{M}$) | lag-1 ($5 \nmid x$) | `800,000` | `-0.000013` | `-0.000024` | `-0.02` | `+0.000346` | `+0.000410` | `+0.37` |

All lag-1 correlations sit squarely inside Gaussian noise ($|r| < 0.0016$ on all full-domain runs), matching the binary Chowla conjecture $\frac{1}{M}\sum_{x \le M} \lambda(qx)\lambda(qx+d) \to 0$. (The mild $+2.36\sigma/+2.81\sigma$ fluctuations at lag-2 and lag-4 on `3x+1` have $|r| \approx 0.003$, vanish on `3x-1` [$+0.35\sigma, -1.71\sigma$] and `5x+1` [$-0.34\sigma, -1.21\sigma$], and reflect ordinary finite-$M$ look-elsewhere noise across 48 tested lags.)

### 1.3 Pólya Sign-Bias Forensics & Exact Perron $s = 1/2$ Residue Theorem (`[P][C]`)

**Theorem 1.2 (Preimage-Slice Decomposition & Exact $s = 1/2$ Perron Pólya Coefficients) `[P]`:**
For `3x ± 1`, grouping odd $x \le M$ by $a = v_2(3x \pm 1)$ yields the exact identities
$$L_{\mathrm{out}}^{(3x\pm 1)}(M) = \sum_{\substack{x \le M \\ x\text{ odd}}} \lambda(T_\pm(x)) = \sum_{a \ge 1} \sum_{\substack{y \le (3M\pm 1)/2^a \\ y\text{ odd},\; 2^a y \equiv \pm 1 \pmod 3}} \lambda(y), \qquad L_{3x\pm 1}(M) = \sum_{a \ge 1} (-1)^a \sum_{\substack{y \le (3M\pm 1)/2^a \\ y\text{ odd},\; 2^a y \equiv \pm 1 \pmod 3}} \lambda(y).$$
Expanding $\mathbf{1}_{y \equiv r \pmod 3} = \frac{1}{2}(\chi_0(y) + \chi_3(r)\chi_3(y))$, the Dirichlet series for odd $y$ are
$$F_0(s) = \sum_{\substack{y\text{ odd}\\ 3 \nmid y}} \frac{\lambda(y)}{y^s} = (1 + 2^{-s})(1 + 3^{-s})\frac{\zeta(2s)}{\zeta(s)}, \qquad F_3(s) = \sum_{y\text{ odd}} \frac{\lambda(y)\chi_3(y)}{y^s} = (1 - 2^{-s})(1 - 3^{-2s})\frac{\zeta(2s)}{L(s, \chi_3)}.$$
Both $F_0(s)$ and $F_3(s)$ have simple poles at $s = 1/2$ with Perron $\sqrt{X}$ main-term coefficients
$$c_0 = \frac{(1+2^{-1/2})(1+3^{-1/2})}{\zeta(1/2)} = -1.84387\ldots, \qquad c_3 = \frac{(1-2^{-1/2})(2/3)}{L(1/2, \chi_3)} = +0.40606\ldots$$
(where $\zeta(1/2) = -1.4603545088\ldots$ and $L(1/2, \chi_3) = +0.4808675577\ldots$). Summing $\sum_{a \ge 1} 2^{-a/2} = \sqrt{2}+1$ and $\sum_{a \ge 1} (-1)^a 2^{-a/2} = -(\sqrt{2}-1)$ yields the exact $s = 1/2$ Perron bias coefficients of $\sqrt{M}$:
$$c_{\mathrm{odd}} = \frac{1+2^{-1/2}}{\zeta(1/2)} = -1.1690,$$
$$c_{\mathrm{out}}^{(3x+1)} = \frac{\sqrt{3}}{2}\bigl[c_0(\sqrt{2}+1) - c_3(\sqrt{2}-1)\bigr] = \mathbf{-4.0008} \;\; (3.42\times\text{ classical odd Pólya!}),$$
$$c_{3x+1} = \frac{\sqrt{3}}{2}\bigl[-c_0(\sqrt{2}-1) + c_3(\sqrt{2}+1)\bigr] = \mathbf{+1.5104} \;\; (\text{SIGN FLIPS POSITIVE!}),$$
$$c_{\mathrm{out}}^{(3x-1)} = \frac{\sqrt{3}}{2}\bigl[c_0(\sqrt{2}+1) + c_3(\sqrt{2}-1)\bigr] = \mathbf{-3.7094}, \qquad c_{3x-1} = \frac{\sqrt{3}}{2}\bigl[-c_0(\sqrt{2}-1) - c_3(\sqrt{2}+1)\bigr] = \mathbf{-0.1876} \;\; (\text{STAYS NEGATIVE!}).$$
For `5x+1`, only the two real characters $\chi_0, \chi_5 = (\cdot/5)$ modulo $5$ contribute poles at $s = 1/2$ ($L(1/2, \chi_5) = +0.2317509475\ldots$), giving $c_{\mathrm{out}}^{(5x+1)} = \mathbf{-2.5173}$ and $c_{5x+1} = \mathbf{+1.7562}$. By contrast, $\sum \mu(n) n^{-s} = 1/\zeta(s)$ has **no pole at $s = 1/2$**, so $M_{\mathrm{out}}(M)/\sqrt{M}$ has zero deterministic drift and decays/oscillates purely as Mertens noise.

**Empirical Confirmation (`[C]`, `p1_sieve_dynamics.c` & `p4_theory_kempner_polya.py`):**

| Observable / $\sqrt{M}$ | Exact $s=1/2$ Theory | $M = 10^5$ | $M = 5\times 10^5$ | $M = 10^6$ | $M = 2\times 10^6$ | $M = 4\times 10^6$ |
|---|---:|---:|---:|---:|---:|---:|
| Classical $L_{\mathrm{odd}}/\sqrt{M}$ | `-1.1690` | `-1.1890` | `-1.1964` | `-0.9160` | `-1.2473` | **`-1.1660`** |
| `3x+1` $L_{\mathrm{out}}/\sqrt{M}$ | **`-4.0008`** | `-3.9845` | `-3.8778` | `-4.0120` | `-3.9075` | **`-3.8800`** |
| `3x+1` $L_{3x+1}/\sqrt{M}$ | **`+1.5104`** | `+1.5685` | `+1.5641` | `+1.8620` | `+1.4892` | **`+1.5770`** |
| `3x-1` $L_{\mathrm{out}}/\sqrt{M}$ | **`-3.7094`** | `-3.6493` | `-3.4875` | `-3.6340` | `-3.7052` | **`-3.6020`** |
| `3x-1` $L_{3x-1}/\sqrt{M}$ | **`-0.1876`** | `-0.1202` | `-0.4469` | `-0.2140` | `-0.4483` | **`-0.2140`** |
| `5x+1` $L_{\mathrm{out}}/\sqrt{M}$ | **`-2.5173`** | `-2.4350` | `-2.2939` | `-2.7360` | **`-2.5286`** | — |
| `5x+1` $L_{5x+1}/\sqrt{M}$ | **`+1.7562`** | `+2.1883` | `+1.7055` | `+1.4540` | **`+2.2345`** | — |
| `3x+1` $M_{\mathrm{out}}/\sqrt{M}$ | `0` (oscillatory) | `-1.5084` | `-0.9093` | `-0.8570` | `-0.5699` | **`-0.4515`** |

### 1.4 Sarnak Disjointness & Mod-8 Real-Character Constructive Interference (`[P][C]`)

Across $10^6$ odd starts ($x \le 2{,}000{,}000$) on `3x+1`:
- $\mathbb{E}[\lambda(x)(-1)^{a_0}] = +0.002864$ ($\mathrm{cov} = +0.002276, r = +0.002414, z = +2.41$),
- $\mathbb{E}[\mu(x)(-1)^{a_0}] = +0.000867$ ($r = +0.000979, z = +0.98$),
- $\mathbb{E}[\lambda(x)\,a_0] = -0.005082$ ($r = -0.001099, z = -1.10$),
- $\mathbb{E}[\lambda(x)(-1)^{a_0+a_1}] = -0.001154$ ($r = -0.000964, z = -0.96$).

**Forensic Unmasking of the `z = +2.41` Parity Offset (`[P][C]`):**
Because $(-1)^{a(x)}$ depends purely on $x \bmod 2^k$, only the four **real** Dirichlet characters modulo $8$ ($\chi_0, \chi_{-4}, \chi_8, \chi_{-8}$) have $s = 1/2$ poles in $\sum_{x\text{ odd}} \lambda(x)\chi(x)x^{-s}$ (with $L(1/2, \chi_{-4}) = 0.667691$, $L(1/2, \chi_8) = 0.373692$, $L(1/2, \chi_{-8}) = 1.100421$). On $\{1, 3, 5, 7\} \bmod 8$, the conditional mean vector of $(-1)^{a(x)}$ is $(+1, -1, -1/3, -1)$ for `3x+1` versus $(-1, -1/3, -1, +1)$ for both `3x-1` and `5x+1`. Projecting onto the four real characters gives the exact $s = 1/2$ Perron coefficient of $\sum_{x \le M\text{ odd}} \lambda(x)(-1)^{a(x)} / \sqrt{M}$:
- **`3x+1`:** $+0.390_{\chi_0} + 0.499_{\chi_{-4}} + 0.446_{\chi_8} + 0.151_{\chi_{-8}} = \mathbf{+1.4863}$ (**all four constructively add!** Observed: `+1.66` to `+2.03`; at `4M`: **`+1.7170`**).
- **`3x-1` & `5x+1`:** $+0.390_{\chi_0} - 0.499_{\chi_{-4}} + 0.446_{\chi_8} - 0.151_{\chi_{-8}} = \mathbf{+0.1850}$ ($87.6\%$ cancellation! Observed `4M` on `3x-1`: **`+0.0740`**; `2M` on `5x+1`: **`+0.2461`**).

This proves the finite-$M$ `+2.41σ` excess is a $O(M^{-1/2})$ real-character Chebyshev–Pólya shift, not an $O(1)$ failure of Sarnak disjointness. Along the five canonical long glides (exact factorization, zero truncation), Sarnak parity disjointness holds uniformly:

| Canonical Glide $x_0$ | Odd Steps | $\mathbb{E}[\lambda]$ | $\mathbb{E}[\mu]$ | $\mathbb{E}[\lambda(-1)^a]$ ($z$) | $\mathbb{E}[\mu(-1)^a]$ | $\mathbb{E}[\lambda(-1)^{a_0+a_1}]$ | $\mathbb{E}[\lambda_t\lambda_{t+1}]$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `27` | `41` | `-0.3659` | `-0.2927` | `+0.1220` (`+0.78`) | `+0.0976` | `-0.1220` | `+0.0000` |
| `703` | `62` | `-0.1613` | `-0.1774` | `+0.0323` (`+0.25`) | `+0.0484` | `+0.0000` | `+0.1803` |
| `9663` | `66` | `+0.0303` | `+0.0000` | `+0.0909` (`+0.74`) | `+0.1212` | `+0.0000` | `-0.2000` |
| `77031` | `129` | `-0.1473` | `-0.1473` | `+0.0233` (`+0.26`) | `-0.0078` | `-0.0388` | `-0.0469` |
| `63728127` | `357` | `+0.0084` | `+0.0252` | `+0.0084` (`+0.16`) | `+0.0084` | `-0.0196` | `+0.0281` |

---

## Pillar 2 — $k$-Free Coprime Euler Laws, Pure Confinement, & Cubeful Automata

### 2.1 Unconditional $k$-Free Lag-1 Coprime Survival Law (`[P][C]`)

**Theorem 2.1 (Exact $k$-Free Coprime Euler Product) `[P]`:**
Let $q$ be an odd prime, $d$ an odd integer with $\gcd(q, d) = 1$, and $k \ge 2$. Then the exact asymptotic joint $k$-free density of $(x, T_{q,d}(x))$ over odd integers $x$ coprime to $q$ is
$$S_{k\text{-free}}(1; q) \;=\; \prod_{p \nmid 2q}\left(1 - \frac{2}{p^k}\right),$$
while over all odd $x$ (including $q \mid x$) it is $(1 - q^{-k}) S_{k\text{-free}}(1; q)$, and conditional step retention on $\gcd(x, 2q) = 1$ is $\prod_{p \nmid 2q} \frac{1 - 2/p^k}{1 - 1/p^k}$ (extending `C241`'s $k = 2$ squarefree theorem).

*Proof.* Since $x$ and $T_{q,d}(x)$ are both odd and $q \nmid T_{q,d}(x)$, the primes $p = 2$ and $p = q$ have local survival factor $1$ on $\gcd(x, 2q) = 1$. For any prime $p \nmid 2q$, $p^k \mid T_{q,d}(x) \iff p^k \mid (qx+d) \iff x \equiv -d q^{-1} \pmod{p^k}$. Because $p \nmid d$, the two bad residue classes $\{0, -d q^{-1}\} \bmod p^k$ are disjoint, leaving exactly $p^k - 2$ surviving classes modulo $p^k$. Taking cutoff $Y = \frac{1}{4k}\log M$, the CRT modulus $Q = \prod_{p \le Y, p \nmid 2q} p^k \le M^{1/2}$ yields exact density $\prod_{p \le Y, p \nmid 2q}(1 - 2/p^k) + O(M^{-1/2})$. The tail of integers $x \le M$ divisible (or having $qx+d$ divisible) by $p^k$ for some $p > Y$ is bounded by $\sum_{p > Y} \bigl(\frac{(q+1)M + |d|}{p^k} + 2\bigr) = O\bigl(M / (Y^{k-1}\log Y) + M^{1/k}\bigr) = o(M)$ for every $k \ge 2$. $\square$

**5–6 Decimal Certification (`[C]`, `p2_confinement_kfree.c` & `p4_theory_kempner_polya.py`):**

| Map ($N$) | $k$ | Exact Euler $S_k(1;q)$ | Empirical Joint ($q \nmid x$) | Exact All-Odd | Empirical All-Odd | Exact Cond. Ret. | Empirical Cond. Ret. |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` (`4M`) | `2` (`C241`) | `0.829631` | **`0.829631`** | `0.737449` | `0.737452` | `0.909792` | `0.909785` |
| `3x+1` (`4M`) | `3` | `0.974726` | **`0.974720`** | `0.938625` | `0.938621` | `0.987245` | `0.987240` |
| `3x+1` (`4M`) | `4` | `0.995709` | **`0.995708`** | `0.983416` | `0.983417` | `0.997851` | `0.997850` |
| `3x-1` (`4M`) | `2` | `0.829631` | **`0.829633`** | `0.737449` | `0.737448` | `0.909792` | `0.909788` |
| `3x-1` (`4M`) | `3` | `0.974726` | **`0.974723`** | `0.938625` | `0.938625` | `0.987245` | `0.987243` |
| `3x-1` (`4M`) | `4` | `0.995709` | **`0.995708`** | `0.983416` | `0.983415` | `0.997851` | `0.997850` |
| `5x+1` (`2M`) | `2` | `0.701378` | **`0.701429`** | `0.673323` | `0.673349` | `0.830679` | `0.830710` |
| `5x+1` (`2M`) | `3` | `0.917199` | **`0.917195`** | `0.909861` | `0.909862` | `0.956992` | `0.956989` |
| `5x+1` (`2M`) | `4` | `0.974241` | **`0.974243`** | `0.972682` | `0.972684` | `0.986959` | `0.986961` |

### 2.2 Pure Non-Cubefree ($p^3 \mid x_t$) Exact Automaton Kills (`[P][C]`)

Extending `C241`'s pure-squareful ($p^2 \mid x_t$) kills to pure non-cubefree orbits $\mathcal{N}_3(P) = \{x\text{ odd} : \exists p \in P,\; p^3 \mid x\}$:

**Theorem 2.2 (Universal 2-Prime Cubeful Kill & Exact Mod-$p^3$ Automaton Kills) `[P][C]`:**
1. *(Universal 2-Prime Kill `[P]`)* For any two odd primes $5 \le p < q$, $\gcd(x_t, x_{t+1}) = 1$ forces any `3x+1` (or `3x-1`) orbit inside $\mathcal{N}_3(\{p, q\})$ to strictly alternate $p^3 \mid x_t \to q^3 \mid x_{t+1} \to p^3 \mid x_{t+2}$. Since $x_{t+1} \equiv \pm 2^{-a_t} \pmod{p^3}$, the return condition $p^3 \mid (3x_{t+1} \pm 1)$ becomes $2^{a_t} \equiv -3 \pmod{p^3}$ (identically for $d = +1$ and $d = -1$, as $d$ cancels). Thus $2^{a_t} \ge p^3 - 3 \ge 122 \implies a_t \ge 7 \gg \log_2 3$ on **every** step, unconditionally killing all nontrivial cycles and all divergent orbits. Moreover, whenever $-3 \notin \langle 2 \rangle \pmod{p^3}$, no 2-step return $p^3 \to q^3 \to p^3$ exists at all (**DAG-killed**).
   - Across all $44$ primes $5 \le p \le 199$: **`17/44` (`38.6%`) are DAG-killed** (smallest: $p = 17, 23, 31, 41, 43, 47$), and every surviving prime satisfies $a_{\min}(p^3) \ge 33$ (minimum at $p = 11$, $\mathrm{ord}_{11^3}(2) = 1210$).
   - For **`P = {5, 7}`** ($M = 42{,}875$, pruned $|V| = 2$): $a_0 \equiv 57 \pmod{100}$ and $a_1 \equiv 122 \pmod{147}$, yielding the exact unbounded minimum cycle mean
     $$\mu^*_3(\{5, 7\}) = \frac{57 + 122}{2} = \mathbf{89.5000} \gg \log_2 3 = 1.584963.$$
2. *(Exact 3-Prime Cubeful Automaton Kills `[P][C]`)* Prune residues modulo $M = \prod_{p \in P} p^3$ to the exact 1-step-surviving set $V = \{x \bmod M : \exists i \ne j,\; p_i^3 \mid x \wedge p_j^3 \mid (qx+d)\}$. For any cutoff $A$, form the auxiliary-hub lower-bound graph $G^{\mathrm{lb}}_A = G_{\le A} \cup \{H\}$ with edges $v \to H$ of weight $A+1$ and $H \to v$ of weight $0$; every cycle in the full unbounded graph $G$ maps to a closed walk in $G^{\mathrm{lb}}_A$ of the same $V$-length and no larger weight, certifying $\mu^*(G) \ge \mu^*_V(G^{\mathrm{lb}}_A)$.
   - **`3x+1` (and `3x-1` by $x \mapsto -x \bmod M$), `P = {5, 7, 11}`** ($M = 57{,}066{,}625$, $|V| = 3{,}592$, $A = 200$, $6{,}441$ edges): $\mu^*(G_{\le 200}) = \mu^*_V(G^{\mathrm{lb}}_{200}) = \mathbf{194/5 = 38.8000} \gg \log_2 3$ ($2.84\times$ stronger than `C241`'s squareful $\mu^*_2 = 41/3 = 13.6667$). Unconditionally kills all cycles and divergent orbits.
   - **`5x+1`, `P = {3, 7, 11}`** ($M = 12{,}326{,}391$, $|V| = 3{,}396$, $A = 80$, $8{,}488$ edges): $\mu^*(G_{\le 80}) = \mu^*_V(G^{\mathrm{lb}}_{80}) = \mathbf{425/36 = 11.8056} \gg \log_2 5 = 2.3219$. Unconditionally killed.

### 2.3 Pure-Sign, $k$-Free, & Fixed-$\Omega$ Confinement Census (`[C]`)

Exact empirical step retention (on $q \nmid x$, $x \le 4\text{M}$ for `3x±1`, $2\text{M}$ for `5x+1`) and exact untruncated longest nontrivial chains (excluding the trivial `1 -> 1` fixed point on `3x+1`, starting at odd $3 \le x_0 \le 2{,}000{,}000$ for `3x+1` and $\le 500{,}000$ for `3x-1`, `5x+1`):

| Confinement Class | `3x+1` Haar Dens. ($3 \nmid x$) | `3x+1` Emp. Ret. | `3x+1` Max Nodes (`x0`) | `3x-1` Gate-0 | `5x+1` Gate-0 |
|---|---:|---:|---|---|---|
| Pure $\lambda = +1$ | `0.500000` (`0.498623` emp.) | `0.498300` | **`17`** (`1,139,439`) | `16` (`205,317`) | `15` (`486,077`) |
| Pure $\lambda = -1$ | `0.500000` (`0.501377` emp.) | `0.502292` | **`20`** (`1,567,979`) | **$\infty$ (`{5, 7}`)** | **$\infty$ (`{17, 43, 27}`)** |
| Pure $\mu = +1$ | `0.455945` (`0.455888` emp.) | `0.454801` | **`16`** (`1,010,991`) | `14` (`205,601`) | `13` (`283,623`) |
| Pure $\mu = -1$ | `0.455945` (`0.456010` emp.) | `0.455512` | **`16`** (`1,853,231`) | **$\infty$ (`{5, 7}`)** | `13` (`410,663`) |
| Pure squarefree ($\mu^2 = 1$) | `0.911891` | `0.909785` | **`90`** (`1,404,331`) | **$\infty$ (`{5, 7}`)** | **$\infty$ (`{13, 33, 83}`)** |
| Pure cubefree | `0.987319` | `0.987240` | **`198`** (`1,993,215`) | **$\infty$ (`{5, 7}`)** | **$\infty$ (`{13, 33, 83}`)** |
| Pure prime ($\Omega = 1$) | `0.212358` (at $4\text{M}$) | `0.194428` | **`12`** (`13,397`) | **$\infty$ (`{5, 7}`)** | `6` (`16,703`) |
| Pure semiprime ($\Omega = 2$) | `0.404753` (at $4\text{M}$) | `0.400805` | **`15`** (`105,351`) | `12` (`205,601`) | `11` (`253,027`) |
| Pure $3$-almost-prime ($\Omega = 3$) | `0.269272` (at $4\text{M}$) | `0.255542` | **`10`** (`1,241,193`) | `9` (`397,059`) | `9` (`177,199`) |
| Pure $4$-almost-prime ($\Omega = 4$) | `0.090824` (at $4\text{M}$) | `0.059084` | **`5`** (`1,206,235`) | `5` (`167,745`) | `5` (`399,879`) |
| Pure Kempner ($S > P^+$) | `0.005398` (at $4\text{M}$) | `0.005002` | **`2`** (`225 -> 169`) | `3` (`29,155`) | `3` (`31,213`) |

Notice the textbook geometric tail scaling: with $10^6$ starts and step retention $\hat{\lambda} \approx 0.500$, the expected longest pure $\lambda = \pm 1$ run is $\log_2(10^6) \approx 19.9$ nodes — matching observed maxima `17` and `20`! Likewise $\log_{1/0.455}(10^6) \approx 17.5$ matches observed pure $\mu = \pm 1$ maxima `16` and `16`.

---

## Pillar 3 — Kempner $S(x_t)$ & Golomb–Dickman $P^+(x_t)$ Rigidity

### 3.1 Refutation of Naive $P^+(x) \mid S(x)$ & Exact Kempner Non-Coincidence Theorems (`[R][P][C]`)

Recall the Kempner / Smarandache function $S(n) = \min\{m \ge 1 : n \mid m!\}$, which satisfies $S(\prod p_i^{e_i}) = \max_i S(p_i^{e_i})$ and $p \mid S(p^e)$ for every prime power $p^e$ (since $v_p(m!)$ jumps only at multiples of $p$).

- **Refutation (`[R][C]`):** The naive claim "$P^+(x) \mid S(x)$ for every odd $x > 1$" is **FALSE**. The smallest odd counterexample is **$x = 45 = 3^2 \cdot 5$**, where $P^+(45) = 5$ but $S(45) = \max(S(3^2), S(5)) = \max(6, 5) = 6$, and $5 \nmid 6$. There are exactly **`4,481` odd counterexamples** $3 \le x \le 4{,}000{,}000$.

**Theorem 3A (Unconditional Kempner–Collatz Non-Divisibility & Non-Coincidence) `[P]`:**
For every odd integer $x > 1$ and every odd-prime-slope map $T(x) = (qx \pm 1)/2^{a(x)}$:
$$S(x) \nmid T(x), \qquad S(x) \ne T(x), \qquad P^+(x) \nmid T(x), \qquad P^+(x) \ne T(x).$$

*Proof.* Let $p^* = p^*(x) \mid x$ be a dominant prime power achieving $S(x) = S((p^*)^{v_{p^*}(x)})$. Then $p^* \mid S(x)$ and $p^* \mid x$, so $\gcd(x, S(x)) \ge p^* \ge 3 > 1$. Meanwhile $qx \pm 1 = 2^a T(x)$ implies $\gcd(x, T(x)) = 1$. If $S(x) \mid T(x)$, then $p^* \mid S(x) \mid T(x)$ and $p^* \mid x$, contradicting $\gcd(x, T(x)) = 1$. The remaining assertions follow immediately since $P^+(x) \mid x$. $\square$

*Remark on the converse $T(x) \mid S(x)$ ($T(x) > 1$):* This is NOT algebraically excluded by $\gcd(x, T(x)) = 1$, because $S(x) = k \cdot p^*$ allows $T(x) \mid k$ whenever $x$ is $S(x)$-smooth with $v_{p^*}(x) \ge v_{p^*}((T(x) p^*)!)$. However, since $T(x) \ge 5$ (as $3 \nmid T(x)$), it requires $v_{p^*}(x) \ge 5$ AND full $S(x)$-smoothness of $x = (T(x) 2^a - 1)/3$. Exhaustive search finds **`0` solutions** across all odd $3 \le x \le 4{,}000{,}000$ (`3x+1`, `3x-1`; `2M` on `5x+1`) and `0` solutions across all preimages with odd $5 \le T(x) \le 101$ ($3 \nmid T(x)$) and $a \le 60$.

**Theorem 3B (Exact Iso-Kempner Classification & Unconditional $387\text{M}$ Floor) `[P][C]`:**
Suppose a `3x+1` step satisfies $S(x_t) = S(x_{t+1}) = S$ with $x_t > 1$. Then:
1. *(Exact Structure `[P]`)* Let $p_1 = p^*(x_t) \mid x_t$ and $p_2 = p^*(x_{t+1}) \mid x_{t+1}$ be dominant primes. Because $\gcd(x_t, x_{t+1}) = 1$ and $3 \nmid x_{t+1}$, we have $p_1 \ne p_2$ (distinct odd primes) with $p_2 \ge 5$, and **$p_1 p_2 \mid S$** (note $S$ may be even, e.g. $S = 30 = 2 \cdot 3 \cdot 5$). Because $S$ is composite while $P^+(x_t), P^+(x_{t+1})$ are prime, **both $x_t$ and $x_{t+1}$ are strictly Kempner-anomalous ($S > P^+$) and $S$-smooth**.
2. *(Unconditional Lower Bound `[P][C]`)* Exhaustive enumeration of **all** $S$-smooth odd integers $x_t$ with $p_2 \nmid x_t$ and $S(x_t) = S$ across every composite multiple of two distinct odd primes $S \le 38$ — namely $S = 15$ (`12` candidates), $S = 21$ (`80`), $S = 30$ (`720`), $S = 33$ (`3,840`), and $S = 35$ (`18,432`; **`23,084` total**) — yields **`0` hits**. Hence every nontrivial iso-Kempner `3x+1` transition satisfies **$S \ge 39$**. By Legendre's formula, for every $S \ge 39$ with $p_1 p_2 \mid S$:
   - If $p_1 = 3$ (forced to divide $x_t$ since $3 \nmid x_{t+1}$), $v_3(x_t) \ge v_3(38!) + 1 = 18$, so $x_t \ge 3^{18} = \mathbf{387{,}420{,}489}$.
   - If $p_1, p_2 \ge 5$, since $S = 35$ is eliminated we have $S \ge 5 \cdot 11 = 55$, forcing $\max(x_t, x_{t+1}) \ge 5^{v_5(54!)+1} = 5^{13} = 1{,}220{,}703{,}125$.
   Therefore, **unconditionally, every nontrivial iso-Kempner `3x+1` transition satisfies $S \ge 39$ and $\max(x_t, x_{t+1}) \ge 3^{18} = 387{,}420{,}489$** (`0` hits also found in targeted CRT scan for $S \le 120$ on `3x+1` and $S \le 75$ on `3x-1`, `5x+1`).

### 3.2 Kempner Anomaly Census & Golomb–Dickman Coprimality Unmasking (`[C][H]`)

Recall the Golomb–Dickman constant $\lambda_{\mathrm{GD}} = 0.6243299885\ldots = \lim_{N \to \infty} \frac{1}{N} \sum_{n \le N} \frac{\log P^+(n)}{\log n}$ (finite-$N$ odd coprime-to-6 integers converge slowly from above: $\approx 0.7087$ at $N = 1.5\times 10^6$ because removing $p = 2, 3$ boosts $P^+(x)/x$).

| Map ($N_{\mathrm{GD}}$) | Kempner Anom. Rate ($q \nmid x$) | $\mathbb{E}[\frac{\log P^+}{\log x}]$ (all / cop) | $\mathbb{E}[\frac{\log S}{\log x}]$ (all / cop) | Lag-1 $r(P^+)$ ($z$) | Lag-1 $r(S)$ ($z$) | Lag-2 $r(P^+)$ ($z$) | Lag-2 $r(S)$ ($z$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` (`1.5M`) | `0.5398%` | `0.6823 / 0.7087` | `0.6827 / 0.7091` | **`-0.029328` (`-20.74σ`)** | `-0.029378` (`-20.77σ`) | **`+0.010453` (`+7.39σ`)** | `+0.010634` (`+7.52σ`) |
| `3x-1` (`1.5M`) | `0.5398%` | `0.6823 / 0.7087` | `0.6827 / 0.7091` | **`-0.031237` (`-22.09σ`)** | `-0.030939` (`-21.88σ`) | **`+0.010152` (`+7.18σ`)** | `+0.010131` (`+7.16σ`) |
| `5x+1` (`500k`) | `0.6885%` | `0.6869 / 0.7082` | `0.6876 / 0.7087` | **`-0.042376` (`-18.95σ`)** | `-0.042358` (`-18.94σ`) | **`+0.010380` (`+4.64σ`)** | `+0.010838` (`+4.85σ`) |

**Forensic Unmasking (`[C][H]`):**
Why does $\frac{\log P^+(x_t)}{\log x_t}$ show a `−20.7σ` lag-1 anticorrelation and `+7.4σ` lag-2 bounce, strengthening by `+44%` on `5x+1`? Because $\gcd(x_t, x_{t+1}) = 1$ gives exact pairwise indicator covariance $\mathrm{Cov}(\mathbf{1}_{p \mid x_t}, \mathbf{1}_{p \mid x_{t+1}}) = -1/p^2$ for every coprimality prime $p \nmid 2q$. Each prime $p \mid x$ depresses $r(x) = \log P^+(x)/\log x$ by $\delta_p = \mathbb{E}[r \mid p \mid x] - \mathbb{E}[r] = -\Theta(\log p / \log x)$, contributing $-\delta_p^2 / (p-1)^2$ to $\mathrm{Cov}(r(x_t), r(x_{t+1}))$. Summing over just $5 \le p \le 31$ at $N = 200\text{k}$ ($\delta_5 = -0.0922, \delta_7 = -0.1116, \delta_{11} = -0.1373, \mathrm{Var}(r) = 0.04478$) directly predicts **`r_1 = -0.0347`** for `3x+1` (scaling as $O(1/\log^2 N)$ to `-0.0293` at `1.5M`); adding $p = 3$ ($\delta_3 = -0.0630$, covariance `-0.000991`) for `5x+1` predicts **`r_1 = -0.0458`** (matching `-0.0424` at `500k`). At lag-2, $p \mid x_0 \implies p \nmid x_1 \implies P(p \mid x_2) = 1/(p-1) > 1/p$, producing the positive bounce. Thus the signal is **100% small-prime coprimality** and decays to `0` as $O(1/\log^2 x)$ in the asymptotic limit (pure Haar decoupling).

---

## Pillar 4 — Complete `404`-Cycle Audit & Gate-0 Falsification (`[C]`)

Auditing all **404** nontrivial ($K \ge 2$) primitive positive $3x \pm d$ cycles (`1 <= |d| <= 299`, odd, $3 \nmid d$, totaling **5,943** nodes; range `1` to `2,277,097`, median `835`), plus `3` `5x+1` cycles and `3x-1`/`3x+5` controls (`p5_404_cycles_audit.py`):

### 4.1 Pure Confinement Counts Across the `404` Cycles & Larger-$|d|$ Witnesses

| Confinement Class | `404` Cycles (`|d|<=299`) | Fraction | Representative Real Primitive Cycles |
|---|---:|---:|---|
| Pure $\lambda = +1$ | `0 / 404` | `0.00%` | **Exists at `d = +997`:** `{49, 143, 713}` (`3x+997`, $K=3$) & **`d = +32759`:** `{35, 1027}` |
| Pure $\lambda = -1$ | **`29 / 404`** | `7.18%` | `3x-1: {5, 7}`, `3x+5: {23, 37, 29}`, `3x+7: {5, 11}`, non-prime `3x+161: {11,97,113,125,67,181}`, `3x+281: {41,101,73,125}`; `5x+1: {17, 43, 27}` |
| Pure $\mu = +1$ | `0 / 404` | `0.00%` | **Exists at `d = +32759`:** `{35, 1027}` ($35 = 5\cdot 7, 1027 = 13\cdot 79$, verified primitive 2-cycle!) |
| Pure $\mu = -1$ | **`27 / 404`** | `6.68%` | `3x-1: {5, 7}`, `3x+5: {23, 37, 29}`, `3x+7: {5, 11}`, `3x-11: {19, 23, 29}` |
| Pure squarefree ($\mu^2 = 1$) | **`168 / 404`** | `41.58%` | `3x-1: {5, 7}`, `3x+5: {187, ..., K=17}`, `5x+1: {1, 3}`, `{13, 33, 83}` |
| Pure cubefree | **`337 / 404`** | `83.42%` | `3x-1: {5, 7}`, `{17, 25, 37, 55, 41, 61, 91}`, `3x+5: {19, 31, 49}` |
| Pure 4-free | **`395 / 404`** | `97.77%` | Nearly universal across catalog |
| Pure prime ($\Omega = 1$) | **`27 / 404`** | `6.68%` | Identical to pure $\mu = -1$ inside $|d| \le 299$ |
| Pure semiprime ($\Omega = 2$) | `0 / 404` | `0.00%` | **Exists at `d = +997`:** `{49, 143, 713}` ($7^2, 11\cdot 13, 23\cdot 31$) & **`d = +32759`:** `{35, 1027}` |
| Pure Kempner-anomalous ($S > P^+$) | `0 / 404` | `0.00%` | Zero pure cycles (density $\sim 0.047$ at median $835$); `0` iso-Kempner & `0` $T \mid S$ edges |

### 4.2 Node-Level Statistics & the `6|d|` Primitivity Unmasking (`[C]`)

Comparing all `5,943` cycle nodes against two deterministic size-matched baselines — (a) nearest odd integers coprime to `6`, and (b) nearest odd integers coprime to `6|d|` (matching cycle primitivity $\gcd(x, 6|d|) = 1$):

| Node-Level Metric | `404` Cycles (`5,943` nodes) | Size-Matched `(6)` Baseline | Size-Matched `(6|d|)` Baseline | Diagnosis |
|---|---:|---:|---:|---|
| $\mathbb{E}[\lambda(x)]$ | `-0.17079` | `-0.14875` | `-0.20209` | Small-integer prime excess (median `835`) |
| $\mathbb{E}[\mu(x)]$ | `-0.16490` | `-0.13398` | `-0.19275` | Matches prime excess |
| $\mathbb{E}[\Omega(x)]$ | **`+1.61383`** | `+1.70141` (`-0.088` gap) | **`+1.62544`** (`-0.012`!) | **Unmasked by $\gcd(x, 6|d|) = 1$** |
| $P(\text{squarefree})$ | **`+0.92209`** | `+0.90893` | **`+0.92100`** (`+0.0011`!) | **Unmasked by $\gcd(x, 6|d|) = 1$** |
| $P(\text{cubefree})$ | **`+0.98788`** | `+0.98591` | **`+0.98831`** (`-0.0004`!) | Exact match |
| $P(\text{Kempner } S > P^+)$ | **`+0.04711`** | `+0.05220` | **`+0.04581`** (`+0.0013`!) | Exact match |
| $\mathbb{E}[\log P^+(x)/\log x]$ | **`+0.80120`** | `+0.78364` | **`+0.80361`** (`-0.0024`!) | **Unmasked by $\gcd(x, 6|d|) = 1$** |
| $\mathbb{E}[\log S(x)/\log x]$ | **`+0.80740`** | `+0.79034` | **`+0.80950`** (`-0.0021`!) | Exact match |
| Lag-1 $\mathbb{E}[\lambda_t\lambda_{t+1}]$ | `+0.01060` (`z = +0.82`) | `0` | `0` | Zero Chowla correlation on real cycles |

---

## Pillar 5 — Honest Barrier Diagnosis & Global Synthesis (`[P][C][H]`)

**Verdict: FAST-KILLED AS A GLOBAL COLLATZ ENGINE (`[H]`); CLEAN UNCONDITIONAL SUB-THEOREMS CERTIFIED (`[P][C]`).**

Continent 263 cleanly separates what multiplicative-sign and Kempner observables **can** prove unconditionally from why they **cannot** obstruct a general nontrivial `3x+1` cycle or divergent orbit:

1. **The Chowla–Sarnak–Haar Mixing Wall (`[H]`):**
   - **Zero Sign Rigidity:** By Theorem 1.1, $\lambda(x_t)\lambda(x_{t+1})$ reduces directly to the binary Chowla product $\lambda(3x_t)\lambda(3x_t+1)$ twisted by $(-1)^{a_t}$. Both our $4\times 10^6$ zero-truncation census ($|z| \le 1.89$) and our `5,943`-node cycle census ($z = +0.82$) confirm complete sign decorrelation. Every apparent deviation (the `3.42×` Pólya amplification, the positive sign flip of $L_{3x+1}$, the `+2.41σ` Sarnak parity bias, the `−20.7σ` Golomb–Dickman anticorrelation, and the `404`-cycle prime richness) has been **100% forensically unmasked** as either an exact $O(M^{-1/2})$ real-character Perron residue, an $O(1/\log^2 x)$ small-prime coprimality effect, or $\gcd(x, 6|d|) = 1$ primitivity.
   - **Complete Gate-0 Realizability:** Real primitive $3x \pm d$ and $5x+1$ cycles exist inside **every** major multiplicative-sign and $k$-free confinement class: pure $\lambda = -1$ (`3x-1 {5,7}`, `5x+1 {17,43,27}`, `29/404` cycles), pure $\mu = -1$ (`27/404`), pure $\lambda = +1$ and pure $\Omega = 2$ (`3x+997 {49,143,713}`), pure $\mu = +1$ (`3x+32759 {35,1027}`), pure squarefree (`168/404`, `5x+1 {13,33,83}`), and pure cubefree (`337/404`). Consequently, no global obstruction to `Collatz.Statement` can pass through $\mu(x_t)$, $\lambda(x_t)$, $k$-freeness, or Golomb–Dickman smoothness.
   - **Exact Scope of Proved Unconditional Results (`[P][C]`):** What *does* hold unconditionally — with zero conjecture and zero Lean bloat — are: (i) the exact Collatz–Chowla bridge and cycle-parity identity (Theorem 1.1), (ii) the exact $s = 1/2$ Perron Pólya amplification, sign-flip, and mod-8 real-character Sarnak formulas (Theorem 1.2 & §1.4), (iii) the exact $k$-free lag-1 coprime Euler law for all $k \ge 2$ (Theorem 2.1), (iv) universal 2-prime ($a_t \ge 7$, `17/44` DAG-killed) and exact 3-prime ($\mu^*_3(\{5,7\}) = 89.5$, $\mu^*_3(\{5,7,11\}) = 194/5 = 38.8$) pure non-cubefree automaton kills (Theorem 2.2), and (v) the exact Kempner non-divisibility theorem $S(x) \nmid T(x)$ (Theorem 3A, repairing the false $P^+(x) \mid S(x)$ claim) plus the unconditional iso-Kempner floor $S \ge 39, \max(x_t, x_{t+1}) \ge 3^{18} = 387{,}420{,}489$ (Theorem 3B).

---

## Reproducible Verification Manifest (`[C]`)

All five programs compile with `gcc -O2 -Wall -Wextra -Werror -std=c11` (zero warnings) and pass sequentially via `replay.sh` (total wall time **`9.17s`**), with **every individual binary and Python script** strictly verified under `ulimit -v 240000` and `timeout 12s` (exit code `0`):

| File | Role | Limits & Status |
|---|---|---|
| `p1_sieve_dynamics.c` | Odd linear sieve ($< 8\text{M}$), Chowla bridge (`3M` checks), lag-1..4 $\lambda/\mu$ correlations, Pólya forensics, Sarnak $10^6$ + 5 canonical glides | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p2_confinement_kfree.c` | $k$-free ($k=2,3,4$) survival, 11-class retention & untruncated longest chains ($x_0 \le 2\text{M}$), Theorem 3A/3B & Golomb–Dickman census | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p3_cubeful_automaton.c` | Exact mod-$p^3$ discrete-log 2-prime classifier ($p \le 199$) & auxiliary-hub Bellman–Ford 3-prime cubeful automata (`{5,7}`, `{5,7,11}`, `{3,7,11}`) | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p4_theory_kempner_polya.py` | High-precision $k$-free Euler products, Hurwitz-zeta $L(1/2,\chi)$ Pólya/Sarnak predictions, exhaustive $S \le 35$ iso-Kempner elimination (`23,084` cases), GD coprimality model | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p5_404_cycles_audit.py` | Complete `404`-cycle (`5,943`-node) audit, `(6)` vs `(6|d|)` matched baselines, Gate-0 `3x-1`/`3x+5`/`5x+1` cycles, and explicit `3x+997` & `3x+32759` witnesses | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `replay.sh` | End-to-end compile & verified execution of all 5 stages | **EXIT `0` (`9.17s` total)** |

---

## Part II — Continent 264 (Test 291): Kloosterman Sums $K(x_t, x_{t+1}; p)$, Salié Sums $S(x_t, x_{t+1}; p)$, Ramanujan Sums $c_q(x_t)$, & Exact Katz Sato–Tate Moments Along Collatz Orbits

# Wave 149B-B — Continent 264 (Test 291): Kloosterman Sums $K(x_t, x_{t+1}; p)$, Salié Sums $S(x_t, x_{t+1}; p)$, Ramanujan Sums $c_q(x_t)$, and Exact Katz Sato–Tate Laws Along Collatz Orbits

> **Wave:** 149B-B (Continent `264`, Elimination Filter Test `291`)  
> **Scope:** Classical exponential sums along odd Syracuse trajectories $x_{t+1} = (m x_t + d) / 2^{a_t}$ ($a_t = v_2(m x_t + d) \ge 1$, unrestricted) across four algebraic families strictly distinct from `C239` (constant-sign $\mathrm{QR}_p/\mathrm{QNR}_p$ cosets) and `C255` (quadratic field class numbers): (i) Kloosterman sums $K(x_t, x_{t+1}; p)$, (ii) Salié sums $S(x_t, x_{t+1}; p)$ and pure alternating-Legendre automata ($\chi_p(x_{t+1}) = -\chi_p(x_t)$), (iii) Katz Sato–Tate semicircle convergence, exact finite-$p$ quadratic-fiber pushforward deformation, and pure-sign Kloosterman automata ($K \gtrless 0$), and (iv) multiplicative Ramanujan-sum correlations $c_q(x_t)$, Ramanujan–Fourier spectra, and a complete audit of all `404` real primitive $3x \pm d$ cycles (`5,943` odd nodes).  
> **Methodology:** Stage-1 exact proof construction + exact-arithmetic C11 & Python certification + mandatory Gate-0 calibration (`3x-1`, `3x+5`, `5x+1`, and all `404` primitive $3x \pm d$ cycles with $|d| \le 299$); `0` LOC Lean.  
> **Epistemic Tags:** `[P]` rigorously proved; `[C]` certified exact computation or high-precision numerical verification; `[R]` refuted / barrier established; `[H]` heuristic / conjectural.  
> **Verification Status:** All `5` self-contained modules (`p1_kloosterman_salie.c`, `p2_automata_kills.c`, `p3_sato_tate_moments.c`, `p4_ramanujan_and_404.c`, `p5_exact_python_verify.py`) compile cleanly (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) and pass `replay.sh` (`EXIT 0`, `8.98s` total) with every binary/script individually verified under `ulimit -v 240000` and `timeout 12s`.

---

## Executive Summary & Theorem Ledger

We prove **exact closed-form exponential-sum resonance, orthogonality, and pushforward laws** for Kloosterman, Salié, and Ramanujan sums along Syracuse orbits, establish **12 new unconditional single-prime Karp/Bellman–Ford automaton kills** (`9` pure-$S=0$ primes up to $p = 281$, plus `3` pure-sign Kloosterman primes $p \in \{17, 71, 149\}$ — all zero-Baker, zero-Rhin, zero-Barina), and isolate the **exact Katz Sato–Tate mixing and `{-1}`/`{-5,-7}` pinning barriers** preventing exponential-sum signs from obstructing general Collatz orbits.

| ID | Result | Status | Gate-0 Sharpness / Calibration Witness |
|---|---|---|---|
| **Theorem 264.1** | **Exact Collatz–Kloosterman Resonance & Mod-24/Mod-40 Vanishing Laws:** For every odd prime $p \nmid 2m$ and fixed $a \ge 1$, $\frac{1}{p}\sum_{x \bmod p} K(x, 2^{-a}(mx+d); p)$ equals $0$ if $\left(\frac{-m \cdot 2^{-a}}{p}\right) = -1$ and $2\cos(2\pi \cdot 2^{-a} d u_0^{-1} / p)$ if $u_0^2 \equiv -m \cdot 2^{-a} \pmod p$. Averaging over $a \ge 1$ gives an exact finite trigonometric sum over $a \bmod \operatorname{ord}_p(2)$ that **vanishes identically** for every $p \equiv 17, 23 \pmod{24}$ on $3x \pm 1, 3x + 5$ and for every $p \equiv 17, 31, 33, 39 \pmod{40}$ on $5x + 1$. | **`[P][C]`** | `3,328` full residue sweeps: max error `3.28e-13`; `500k` real steps across `4` maps (`16` primes): `max |z_K| <= 2.59`; `p=23` vanishes on `3x±1` (`0`) vs nonzero on `5x+1` (`+0.2577`, obs `+0.2623`) |
| **Theorem 264.2** | **Exact Collatz–Salié Vanishing, Gauss-Sum Mean, & Sign-Conjugacy Duality:** For $p \nmid 2md$, $P_{\mathrm{Haar}}(S(x_t, x_{t+1}; p) = 0) = \frac{p - 2 + \eta_2(p)(m/p)}{2p}$ ($\eta_2 = +1$ for $p \equiv \pm 1 \bmod 8$, $-1/3$ for $p \equiv \pm 3 \bmod 8$, coupling to `C255`'s Jacobsthal sum). The normalized real mean $\mathbb{E}_{\mathrm{Haar}}[\varepsilon_p^{-1} S(x_t, x_{t+1}; p)]$ vanishes identically on $p \equiv 17, 23 \pmod{24}$ and satisfies exact sign-conjugacy duality between `3x+1` and `3x-1`: **identical** for $p \equiv 1 \pmod 4$, **exact negative** for $p \equiv 3 \pmod 4$ (`p=7`: `+1.3267` vs `-1.3267`). | **`[P][C]`** | `3,328` sweeps: `max |err E[S~]| = 6.00e-15`, `P(S=0)` error `0.00e+00`; `500k` real steps: `max |z_S| <= 2.77`, `max |z_P0| <= 2.51` |
| **Theorem 264.3** | **Unconditional Pure-Zero Salié (`S=0` / Alternating-Legendre) Atlas (`5 <= p <= 1009`):** Pure $S(x_t, x_{t+1}; p) = 0$ is equivalent to $\chi_p(x_{t+1}) = -\chi_p(x_t)$ (orthogonal to `C239`'s constant $\chi_p$ and **completely free of the `-1` fixed-point barrier**). Exact Howard + integer Bellman–Ford potential certification across all `167` primes $5 \le p \le 1009$ establishes **`9` unconditional single-prime kills** of all nontrivial `3x+1` (and `3x-1`) cycles and all divergent orbits: $p \in \{7, 13, 19, 23, 31, 73, 97, 199, 281\}$ (`4` with $\mu^* \ge 7/4$, $X_0 = 1$, zero finite search; all `9` with $X_{\max} \le 11$). | **`[P][C]`** | `5x+1`: `0/166` kills ($\log_2 5 > 2$); `87/167` primes with $\left(\frac{35}{p}\right) = -1$ pinned by `{-5,-7}` (`0/87` kills); `404` cycles: `0` violations of $x_{\min} \le |d|/(2^{\mu^*}-3)$ (`d=281 {25,89,137,173}` sharp witness at $p=7$) |
| **Theorem 264.4** | **Exact Finite-$p$ Kloosterman Second-Moment & Quadratic-Fiber Pushforward Law:** For every $p \nmid 2md$ and $a \ge 1$, $\frac{1}{p}\sum_x K(x, 2^{-a}(mx+d); p)^2 = p - 2 - \left(\frac{m \cdot 2^{-a}}{p}\right) + K(1, -d^2 m^{-1} 2^{-a}; p)$, producing an exact $O(p^{-1/2})$ second-moment shift away from $M_2 = 1$. Moreover, $c = x_t x_{t+1} \bmod p$ obeys the exact quadratic-fiber density $P_{\mathrm{Haar}}(c \mid c \ne 0) = \frac{1}{p-2}\bigl(1 + \sum_{a \ge 1} 2^{-a}\left(\frac{d^2 + 4m \cdot 2^a c}{p}\right)\bigr)$, which explains **100%** of the `16.5σ` (`p=1009`) finite-$p$ KS offset against flat $\mathrm{Unif}(\mathbb{F}_p^\times)$ while converging to Katz's Sato–Tate semicircle law ($M_{2k} = C_k$) at rate $O(p^{-1/2})$. | **`[P][C]`** | `3,328` sweeps: `max |err E[K^2]| = 6.55e-11`; across `p = 1009, 4001, 10007` and all `4` maps (`500k` steps): `sqrt(N)*KS_Haar` collapses from `18.32` down to `0.67–1.30` (pure sampling noise) |
| **Theorem 264.5** | **Non-Vanishing of $K(a, b; p)$ & Pure-Sign Kloosterman Automaton Atlas (`5 <= p <= 251`):** In $\mathbb{Z}[\zeta_p]$, $K(a, b; p) \equiv -1 \pmod{1 - \zeta_p}$, so $K(a, b; p) \ne 0$ for every prime $p$ and all $a, b$. Exact BF-certified Karp automata across all `52` primes $5 \le p \le 251$ (`104` sign-automata) yield **`3` unconditional single-prime kills** for `3x+1` ($\cong$ `3x-1` identically on `52/52` primes): **`p=17, K>0`** ($\mu^*=5/3, X_{\max}=5$), **`p=71, K<0`** ($\mu^*=7/4, X_0=1$, zero search), and **`p=149, K>0`** ($\mu^*=5/3, X_{\max}=5$). | **`[P][C]`** | `3x+5`: `3` kills on completely disjoint primes (`7 K>0, 43 K>0, 163 K<0`); `5x+1`: `0/102` kills; `404` cycles: `0` survivors with $d \equiv \pm 1 \pmod p$ at $p = 17$ (`K>0`), $71$ (`K<0`), $149$ (`K>0`) |
| **Theorem 264.6** | **Exact Multiplicative Ramanujan-Sum Correlation & Ramanujan–Fourier Support Laws:** For EVERY $q \ge 1$ with $\gcd(q, 2m) = 1$, $\mathbb{E}_{\mathrm{Haar}}[c_q(x_t) c_q(x_{t+1})] = c_q(d)$ and $\operatorname{Corr}(c_q(x_t), c_q(x_{t+1})) = c_q(d)/\varphi(q)$ (equaling $\mu(q)/\varphi(q) = \prod_{p \mid q}(-\frac{1}{p-1})$ for squarefree $\gcd(q, d) = 1$, alternating in sign by $\mu(q)$, and $0$ for non-squarefree $q$ coprime to $d$). For prime $p \nmid 2md$, lag-2 correlation equals $(p q_p - 1)/(p - 1)$ where $q_p = P_{\mathrm{Haar}}(2^a \equiv -m \bmod p)$. Pointwise, $v_2(3x+1) = 2 + \sum_{k \ge 2} 2^{1-k} c_{2^k}(3x+1)$ (`0` errors / `100k`), with empirical projection onto $c_q(3x+1)$ supported strictly on $\{2^k, 3 \cdot 2^k\}$ (`3 \nmid 3x+1`), whereas detrended Syracuse stopping times show zero odd-$q$ signal (`max |z| = 2.54` across `q <= 59`). | **`[P][C]`** | `31/31` exact `Fraction` proofs; `500k` real steps match to 4 decimals across `3x+1, 3x-1, 3x+5, 5x+1` (incl. `3x+5` sign flips at `q=5, 25, 35, 55, 385` and `5x+1` lag-2 `+0.500` spike at `p=7`) |
| **Barrier 264.7** | **Katz Sato–Tate Mixing Wall & `{-1}` / `{-5,-7}` Pinning Wall:** For general orbits, Kloosterman angles equidistribute to Katz's $\mathrm{SU}(2)$ semicircle law with $O(p^{-1/2})$ lag-1 mixing (`|r_1| < 0.006` at $p = 10007$). In pure-sign Kloosterman automata, $K(-1,-1;p) = K(1,1;p)$ pins one sign at $\mu^* = 1$ for every prime $p$, and $K(-5,-7;p) = K(1,35;p)$ pins a second sign whenever $\operatorname{sgn} K(1,1) = -\operatorname{sgn} K(1,35)$ (`27/52` primes); in pure-$S=0$ automata, $\left(\frac{35}{p}\right) = -1$ pins `87/167` primes at $\mu^* \le 3/2$. | **`[R][C]`** | `0/87` pure-$S=0$ kills when $(35/p)=-1$; `0` Kloosterman sign kills on any sign containing `{-1}` or `{-5,-7}` across all `52` primes |

---

## Pillar 1 — Exact Collatz–Kloosterman Resonance Law & Mod-24 / Mod-40 Vanishing (`[P][C]`)

### 1.1 Exact Resonance & Vanishing Theorems (`[P]`)

For an odd prime $p \ge 5$, let $e_p(z) := e^{2\pi i z / p}$ and define the classical Kloosterman sum
$$K(a, b; p) := \sum_{u = 1}^{p-1} e_p(a u + b u^{-1}) \in \mathbb{R},$$
which satisfies $K(0, 0; p) = p - 1$, $K(a, 0; p) = K(0, b; p) = -1$ for $a, b \not\equiv 0 \pmod p$, $K(a, b; p) = K(1, ab; p)$ for $a, b \not\equiv 0 \pmod p$, $K(-a, -b; p) = K(a, b; p)$, and Weil's bound $|K(a, b; p)| \le 2\sqrt{p}$ (`[R: Weil 1948]`).

**Theorem 264.1 (Exact Collatz–Kloosterman Resonance & Mod-24/Mod-40 Vanishing, `[P]`).** *Let $m \ge 1$ be odd, $d$ odd, and $p$ an odd prime with $p \nmid m$. For each fixed $a \ge 1$ and $c_a := 2^{-a} \bmod p$, the full residue average along $x' \equiv c_a(m x + d) \pmod p$ satisfies*
$$f_{p, m, d}(a) := \frac{1}{p} \sum_{x \bmod p} K\!\bigl(x, 2^{-a}(mx + d); p\bigr) = \begin{cases} 0 & \text{if } \left(\frac{-m \cdot 2^{-a}}{p}\right) = -1, \\ 2\cos\!\left(\frac{2\pi \cdot 2^{-a} d u_0^{-1}}{p}\right) & \text{if } u_0^2 \equiv -m \cdot 2^{-a} \pmod p. \end{cases}$$
*Moreover, under Haar measure on $\mathbb{Z}_2^\times$ (where $a_t = v_2(mx_t + d)$ has $P(a_t = a) = 2^{-a}$ independently of $x_t \bmod p$ by CRT, and $x \mapsto 2^{-a}(mx+d) \bmod p$ preserves $\mathrm{Unif}(\mathbb{Z}/p\mathbb{Z})$), letting $L := \operatorname{ord}_p(2)$:*
1. *(Exact finite closed form)* Since $f_{p, m, d}(a + L) = f_{p, m, d}(a)$ is strictly $L$-periodic,
   $$\mathbb{E}_{\mathrm{Haar}}\!\bigl[K(x_t, x_{t+1}; p)\bigr] = \sum_{a=1}^\infty 2^{-a} f_{p, m, d}(a) = \frac{1}{2^L - 1} \sum_{r=1}^{L} 2^{L - r} f_{p, m, d}(r).$$
2. *(Exact Mod-24 Vanishing for $3x \pm 1, 3x + 5$)* For $m = 3$, $\left(\frac{-3 \cdot 2^{-a}}{p}\right) = \left(\frac{-3}{p}\right)\left(\frac{2}{p}\right)^a = -1$ for **all** $a \ge 1$ if and only if $\left(\frac{-3}{p}\right) = -1$ and $\left(\frac{2}{p}\right) = +1$, i.e., **$p \equiv 17, 23 \pmod{24}$**. For every such prime and every odd $d$, $\mathbb{E}_{\mathrm{Haar}}[K(x_t, x_{t+1}; p)] = \mathbf{0}$ identically. On $p \equiv 1, 7 \pmod{24}$ every $a \ge 1$ contributes; on $p \equiv 13, 19 \pmod{24}$ even $a$ contribute; on $p \equiv 5, 11 \pmod{24}$ odd $a$ contribute.
3. *(Exact Mod-40 Vanishing for $5x + 1$)* For $m = 5$, $\left(\frac{-5}{p}\right) = -1 \iff p \equiv 11, 13, 17, 19 \pmod{20}$ and $\left(\frac{2}{p}\right) = +1 \iff p \equiv 1, 7 \pmod 8$, so $\mathbb{E}_{\mathrm{Haar}}[K(x_t, x_{t+1}; p)] = \mathbf{0}$ identically for every **$p \equiv 17, 31, 33, 39 \pmod{40}$** (note the Gate-0 separation: $p = 23$ vanishes for $3x \pm 1$ yet is nonzero for $5x + 1$, whereas $p = 31$ vanishes for $5x + 1$ yet is nonzero for $3x \pm 1$).
4. *(Sign-conjugacy invariance)* Since $\cos(-\theta) = \cos(\theta)$, $f_{p, 3, -1}(a) = f_{p, 3, +1}(a)$ identically for all $p \ge 5$ and $a \ge 1$: `3x+1` and `3x-1` share the exact same Kloosterman expectation, whereas `3x+5` shifts the argument by $5\times$ inside the cosine.

*Proof.* Swapping summation order gives
$$\frac{1}{p}\sum_{x \bmod p} K(x, c_a(mx+d); p) = \sum_{u=1}^{p-1} e_p(c_a d u^{-1}) \cdot \frac{1}{p}\sum_{x \bmod p} e_p\!\bigl(x(u + c_a m u^{-1})\bigr).$$
The inner sum is the indicator $\mathbf{1}[u^2 \equiv -c_a m \pmod p]$. Because $p \nmid 2m$, this congruence has zero solutions when $\left(\frac{-m \cdot 2^{-a}}{p}\right) = -1$, and exactly two solutions $u = \pm u_0$ when $\left(\frac{-m \cdot 2^{-a}}{p}\right) = +1$, summing to $e_p(c_a d u_0^{-1}) + e_p(-c_a d u_0^{-1}) = 2\cos(2\pi c_a d u_0^{-1} / p)$. Periodicity mod $L = \operatorname{ord}_p(2)$ reduces the geometric series $\sum_{a \ge 1} 2^{-a} f(a)$ to $(1 - 2^{-L})^{-1}\sum_{r=1}^L 2^{-r} f(r)$. $\square$

### 1.2 High-Precision C11 & Python Verification (`[C]`, `p1_kloosterman_salie.c`, `p5_exact_python_verify.py`)

- **Full residue sweeps (`3,328` `(map, p, a)` pairs across all `16` primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 97, 101, 1009, 10007\}$ and all `4` maps):** `max |obs - th|` for $\mathbb{E}[K]$ is **`3.280e-13`** (independently confirmed in Python across `388` pairs to `2.887e-15`).
- **Real orbit verification (`500,000` non-coalescing Syracuse steps per map from `splitmix64`-spaced starts $x_0 \in [2^{48}, 2^{49})$, `50` steps/orbit on `3x±1, 3x+5` and `25` steps/orbit on `5x+1`):** across all `62` non-degenerate `(map, p)` pairs, every observed mean matches Theorem 264.1 within sampling noise (`max |z_K| = 2.59` on `3x+1`, `1.63` on `3x-1`, `2.15` on `3x+5`, `2.05` on `5x+1`). *(Note: using consecutive odd starts running down to $x \le 1000$ would coalesce into shared trajectory tails and artificially inflate naive $z$-scores; well-spaced high-altitude starts eliminate coalescence completely.)*

| $p$ | $p \bmod 24$ | $\operatorname{ord}_p(2)$ | `3x+1` $\mathbb{E}_{\mathrm{th}}[K]$ | `3x+1` obs ($z_K$) | `3x-1` obs ($z_K$) | `3x+5` $\mathbb{E}_{\mathrm{th}}[K]$ / obs ($z_K$) | `5x+1` $\mathbb{E}_{\mathrm{th}}[K]$ / obs ($z_K$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `5` | `4` | `-0.780547` | `-0.775579` (`+2.13`) | `-0.780314` (`+0.10`) | *`p\|d` (`+1.323`)* | *`p\|m` (`+0.155`)* |
| `7` | `7` | `3` | `+0.327985` | `+0.332965` (`+1.44`) | `+0.327709` (`-0.08`) | `-0.591009` / `-0.590840` (`+0.06`) | `-0.736976` / `-0.735599` (`+0.47`) |
| `11` | `11` | `10` | `-0.270935` | `-0.275785` (`-1.02`) | `-0.272717` (`-0.38`) | `-0.514479` / `-0.522418` (`-1.97`) | `+0.584447` / `+0.592171` (`+2.05`) |
| `13` | `13` | `12` | `+0.318942` | `+0.310191` (`-1.75`) | `+0.314385` (`-0.91`) | `-0.395845` / `-0.385067` (`+2.15`) | `-0.077386` / `-0.069672` (`+1.49`) |
| **`17`** | **`17`** | `8` | **`0.000000`** | `-0.003848` (`-0.69`) | `+0.002066` (`+0.37`) | **`0.000000`** / `-0.006071` (`-1.09`) | **`0.000000`** / `+0.007561` (`+1.24`) |
| `19` | `19` | `18` | `-0.377683` | `-0.371869` (`+0.92`) | `-0.387960` (`-1.63`) | `+0.178709` / `+0.173747` (`-0.88`) | `-0.312341` / `-0.319326` (`-1.14`) |
| **`23`** | **`23`** | `11` | **`0.000000`** | `+0.007445` (`+1.08`) | `+0.001595` (`+0.23`) | **`0.000000`** / `+0.007297` (`+1.03`) | **`+0.257741`** / `+0.262252` (`+0.67`) |
| `29` | `5` | `28` | `-0.930651` | `-0.936355` (`-0.81`) | `-0.938540` (`-1.12`) | `-0.158169` / `-0.147282` (`+1.48`) | `-0.245629` / `-0.234778` (`+1.49`) |
| `31` | `7` | `5` | `+0.489013` | `+0.483948` (`-0.74`) | `+0.487677` (`-0.20`) | `+1.225291` / `+1.239697` (`+1.90`) | **`0.000000`** / `+0.008492` (`+1.17`) |
| `37` | `13` | `36` | `-0.471625` | `-0.490810` (`-2.45`) | `-0.480969` (`-1.19`) | `+0.364212` / `+0.370607` (`+0.73`) | `-0.687695` / `-0.691895` (`-0.54`) |
| **`41`** | **`17`** | `20` | **`0.000000`** | `+0.000322` (`+0.03`) | `+0.004226` (`+0.46`) | **`0.000000`** / `-0.003390` (`-0.41`) | **`+0.701649`** / `+0.694679` (`-0.79`) |
| `43` | `19` | `14` | `+0.256276` | `+0.231942` (`-2.59`) | `+0.260421` (`+0.44`) | `-0.432987` / `-0.418374` (`+1.52`) | `+0.010274` / `+0.015955` (`+0.61`) |
| `97` | `1` | `48` | `+1.239546` | `+1.253742` (`+1.06`) | `+1.246100` (`+0.49`) | `-0.000739` / `-0.008514` (`-0.54`) | **`0.000000`** / `+0.003263` (`+0.24`) |
| `101` | `5` | `100` | `-0.473419` | `-0.454098` (`+1.37`) | `-0.474387` (`-0.07`) | `+0.336130` / `+0.340590` (`+0.31`) | `-0.467133` / `-0.440866` (`+1.82`) |
| `1009` | `1` | `504` | `-1.139243` | `-1.136430` (`+0.06`) | `-1.075096` (`+1.45`) | `-1.197670` / `-1.190909` (`+0.15`) | `-0.255611` / `-0.307126` (`-1.16`) |
| **`10007`** | **`23`** | `5003` | **`0.000000`** | `-0.022397` (`-0.16`) | `+0.025212` (`+0.18`) | **`0.000000`** / `+0.081260` (`+0.57`) | `+0.070724` / `-0.132620` (`-1.44`) |

---

## Pillar 2 — Exact Salié Sums $S(x_t, x_{t+1}; p)$ & Pure-Zero Alternating-Legendre Automaton Kills (`[P][C]`)

### 2.1 Exact Collatz–Salié Vanishing & Mean Law (`[P]`)

For an odd prime $p \ge 5$, define the Salié sum $S(a, b; p) := \sum_{u=1}^{p-1} \left(\frac{u}{p}\right) e_p(a u + b u^{-1})$ and its real normalized form $\widetilde{S}(a, b; p) := \varepsilon_p^{-1} S(a, b; p) \in \mathbb{R}$, where $\varepsilon_p = 1$ for $p \equiv 1 \pmod 4$ and $\varepsilon_p = i$ for $p \equiv 3 \pmod 4$. Recall Salié's exact evaluation (`[R: Salié 1931]`, verified directly on all residues for $p \le 1009$ to `< 10^{-9}`):
- $S(0, 0; p) = 0$; $S(a, 0; p) = \left(\frac{a}{p}\right) \varepsilon_p \sqrt{p}$ and $S(0, b; p) = \left(\frac{b}{p}\right) \varepsilon_p \sqrt{p}$ for $a, b \not\equiv 0$;
- For $a, b \not\equiv 0$: $S(a, b; p) = 0$ if $\left(\frac{ab}{p}\right) = -1$, and $S(a, b; p) = \left(\frac{a}{p}\right) \varepsilon_p \sqrt{p} \cdot 2\cos(4\pi v / p)$ if $v^2 \equiv ab \pmod p$ (the $\left(\frac{a}{p}\right)$ prefactor arises from substituting $w = au$ into $S(a, b; p) = \left(\frac{a}{p}\right) S(1, ab; p)$).

**Theorem 264.2 (Exact Collatz–Salié Vanishing, Mean, & Sign-Conjugacy Duality, `[P]`).** *Let $p \nmid 2md$.*
1. *(Exact Vanishing Fraction via `C255` Jacobsthal Coupling)* Since $p \nmid d$, the two boundary cases $x \equiv 0$ and $mx+d \equiv 0$ both have $\widetilde{S} \ne 0$, and for the remaining $p - 2$ residues $\widetilde{S}(x, 2^{-a}(mx+d); p) = 0 \iff \left(\frac{2^{-a} x(mx+d)}{p}\right) = -1$ (as $4v/p \notin \mathbb{Z} + \frac{1}{2}$). By the Jacobsthal identity $\sum_{x \bmod p} \left(\frac{x(mx+d)}{p}\right) = -\left(\frac{m}{p}\right)$ (credited to `C239`/`C255`), the exact Haar fraction of vanishing Salié steps is
   $$P_{\mathrm{Haar}}\!\bigl(S(x_t, x_{t+1}; p) = 0\bigr) = \frac{p - 2 + \eta_2(p)\left(\frac{m}{p}\right)}{2p}, \qquad \eta_2(p) := \mathbb{E}_{\mathrm{Haar}}\!\left[\left(\frac{2}{p}\right)^a\right] = \begin{cases} +1 & p \equiv 1, 7 \pmod 8, \\ -\frac{1}{3} & p \equiv 3, 5 \pmod 8. \end{cases}$$
   For `3x±1` ($m = 3$), this splits cleanly by $p \bmod 24$: $\frac{p-1}{2p}$ ($1, 23 \bmod 24$), $\frac{p-3}{2p}$ ($7, 17 \bmod 24$), $\frac{3p-7}{6p}$ ($11, 13 \bmod 24$), and $\frac{3p-5}{6p}$ ($5, 19 \bmod 24$).
2. *(Exact Closed-Form Mean & Sign-Conjugacy Duality)* Swapping sums yields, for each fixed $a \ge 1$,
   $$\frac{1}{p}\sum_{x \bmod p} \widetilde{S}\!\bigl(x, 2^{-a}(mx+d); p\bigr) = \begin{cases} 0 & \text{if } \left(\frac{-m \cdot 2^{-a}}{p}\right) = -1, \\ 2\left(\frac{u_0}{p}\right) \cos\!\left(\frac{2\pi \cdot 2^{-a} d u_0^{-1}}{p}\right) & \text{if } p \equiv 1 \pmod 4,\; u_0^2 \equiv -m \cdot 2^{-a} \pmod p, \\ 2\left(\frac{u_0}{p}\right) \sin\!\left(\frac{2\pi \cdot 2^{-a} d u_0^{-1}}{p}\right) & \text{if } p \equiv 3 \pmod 4,\; u_0^2 \equiv -m \cdot 2^{-a} \pmod p. \end{cases}$$
   Consequently: (i) $\mathbb{E}_{\mathrm{Haar}}[\widetilde{S}]$ obeys the **exact same Mod-24 (`3x±1, 3x+5`) and Mod-40 (`5x+1`) vanishing laws** as Theorem 264.1; (ii) for $p \equiv 1 \pmod 4$, each fixed-$a$ Salié mean equals $\left(\frac{-m\cdot 2^{-a}}{p}\right)_4$ (quartic residue symbol) times the Kloosterman mean, and is **identical** on `3x+1` and `3x-1`; (iii) for $p \equiv 3 \pmod 4$, $\sin(-\theta) = -\sin(\theta)$ forces $\mathbb{E}_{\mathrm{Haar}}[\widetilde{S}]_{3x-1} = -\mathbb{E}_{\mathrm{Haar}}[\widetilde{S}]_{3x+1}$ (**exact sign-flip duality**, reflecting $S(-a, -b; p) = \left(\frac{-1}{p}\right) S(a, b; p)$). $\square$

**High-Precision Verification (`[C]`, `p1_kloosterman_salie.c`):** Across all `3,328` full residue sweeps, `max |obs - th|` is **`5.995e-15`** for $\mathbb{E}[\widetilde{S}]$ and **`0.000e+00`** for $P(S=0)$. Across `500,000` real orbit steps per map, `max |z_S| <= 2.77` and `max |z_P0| <= 2.51`. Selected sign-conjugacy witnesses ($p \equiv 3 \bmod 4$):
- `p = 7`: `3x+1` th `+1.326657` / obs `+1.319280` (`z=-2.55`) vs `3x-1` th **`-1.326657`** / obs `-1.323472` (`z=+1.10`); $P(S=0) = 2/7 = 0.28571$ (obs `0.28656` / `0.28699`).
- `p = 11`: `3x+1` th `-1.132561` / obs `-1.131620` (`z=+0.24`) vs `3x-1` th **`+1.132561`** / obs `+1.135121` (`z=+0.66`); $P(S=0) = 13/33 = 0.39394$ (obs `0.39437` / `0.39355`).
- `p = 10007` (`23 mod 24`): `3x±1` th `0.000000` (obs `-0.1424` / `+0.1758`) vs `5x+1` th **`+1.405473`** / obs `+1.427061` (`z=+0.15`).

### 2.2 Pure-Zero Salié (`S(x_t, x_{t+1}; p) = 0`) Automaton Kills Across All `167` Primes `5 <= p <= 1009` (`[P][C]`)

On $3x + 1$ (and any $3x + d$ with $p \nmid d$ on primitive orbits), $\gcd(x_t, x_{t+1}) = 1$ rules out $x_t \equiv x_{t+1} \equiv 0 \pmod p$, so:
- **Pure $S(x_t, x_{t+1}; p) \ne 0$** (on $p \nmid x_t$) is $\chi_p(x_{t+1}) = +\chi_p(x_t)$, i.e., constant Legendre coset ($\mathrm{QR}_p$ or $\mathrm{QNR}_p$), completely classified in `C239` (`15` single-prime kills for $5 \le p \le 1009$).
- **Pure $S(x_t, x_{t+1}; p) = 0$** is the **exact orthogonal condition**: $x_t \not\equiv 0 \pmod p$ and **strictly alternating Legendre sign** $\chi_p(x_{t+1}) = -\chi_p(x_t)$ at every step! Crucially:
  1. **Zero `-1` Self-Loop Barrier (`[P]`):** Every fixed point ($-1 \to -1$ and $+1 \to +1$) and **every odd-length cycle** has $\prod \chi_p(x_t)\chi_p(x_{t+1}) = +1 \ne (-1)^K$, so all fixed points and odd cycles are automatically excluded!
  2. **The `{-5, -7}` 2-Cycle Barrier (`[P]`):** The negative $2$-cycle `{-5, -7}` of `3x+1` (mean valuation $3/2 < \log_2 3$) has $\chi_p((-5)(-7)) = \left(\frac{35}{p}\right)$, so it sits inside the pure-$S=0$ automaton $G_p^{(S=0)}$ whenever $\left(\frac{35}{p}\right) = -1$ (`87/167` primes $\le 1009$), permanently locking $\mu^* \le 3/2$.
  3. **Exact $3x + d$ Isomorphism (`[P]`):** For any $d$ with $p \nmid d$, scaling $u \mapsto du \bmod p$ conjugates $G_p^{(S=0)}(3x+1)$ to $G_p^{(S=0)}(3x+d)$ identically (since $\chi_p((du)(dv)) = \chi_p(uv)$), preserving $\mu^*$ verbatim while scaling the cycle exclusion threshold to $x_{\min} \le \lfloor d / (2^{\mu^*} - 3) \rfloor$ (for $d > 0$; for $d < 0$ every positive cycle is killed whenever $\mu^* > \log_2 3$).

**Theorem 264.3 (Unconditional Pure-$S=0$ Kills, `[P][C]`, `p2_automata_kills.c`, `p5_exact_python_verify.py`).**
1. *(3-Line Elementary Kill at $p = 7$, `[P]`)* Since $\left(\frac{2}{7}\right) = +1$, $\chi_7(x_{t+1}) = \chi_7(3x_t+1)$ is independent of $a_t$. Direct evaluation on $\mathbb{F}_7^\times$ shows $\chi_7(u(3u+1)) = -1$ holds **only** at $u \in \{4, 5\}$: from $u = 4$, $3(4)+1 \equiv 6$, and $6 \cdot 2^{-a} \equiv 5 \iff a \equiv 2 \pmod 3$; from $u = 5$, $3(5)+1 \equiv 2$, and $2 \cdot 2^{-a} \equiv 4 \iff a \equiv 2 \pmod 3$. Thus $\operatorname{Core}(G_7^{(S=0)})$ is the single $2$-cycle $4 \xrightarrow{2} 5 \xrightarrow{2} 4$ with $\mu^* = 2/1$ ($\Phi \equiv 0$). Every pure-$S=0$ step forces $a_t \ge 2$, hence $x_{t+1} \le (3x_t + 1)/4 < x_t$ for all $x_t > 1$, unconditionally eliminating **all** cycles (even trivial) and **all** divergent orbits of `3x+1` and `3x-1` with zero finite search ($X_0 = 1$). $\square$
2. *(Complete `5 <= p <= 1009` Atlas, `[P][C]`)* Across all `167` odd primes $5 \le p \le 1009$, exact Howard policy iteration certified by **exact integer Bellman–Ford potentials** ($Q w(u,v) + \Phi(v) - \Phi(u) \ge P$ on every core edge, zero floating-point trust) proves **exactly `9` unconditional single-prime kills** of all nontrivial `3x+1` (and `3x-1`) cycles and all divergent orbits (zero Baker, zero Rhin, zero Barina; all `9` have $X_{\max} \le 11$, trivially verified to $1$; **`4/9` require zero finite search** since $X_{\max} \le 2$ and $x_{\min} \ge 3$ is odd):

| $p$ | $p \bmod 8$ | $\operatorname{ord}_p(2)$ | $\left(\frac{2}{p}\right)$ | $\left(\frac{35}{p}\right)$ | $|\mathrm{Core}|$ | Certified $\mu^* = P/Q$ | Decimal | $X_{\max}$ (`3x+1`) | $\operatorname{span}(\Phi)$ | `5x+1` $\mu^*$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`7`** | `7` | `3` | `+1` | `0` | `2` | **`2/1`** | `2.0000` | **`1`** *(0 search)* | `0` | `1/1` |
| **`13`** | `5` | `12` | `-1` | `+1` | `11` | **`7/4`** | `1.7500` | **`2`** *(0 search)* | `6` | `3/2` |
| **`19`** | `3` | `18` | `-1` | `+1` | `17` | **`17/10`** | `1.7000` | `4` | `25` | `3/2` |
| **`23`** | `7` | `11` | `+1` | `+1` | `11` | **`7/4`** | `1.7500` | **`2`** *(0 search)* | `9` | `3/2` |
| **`31`** | `7` | `5` | `+1` | `+1` | `14` | **`7/4`** | `1.7500` | **`2`** *(0 search)* | `12` | `7/4` |
| **`73`** | `1` | `9` | `+1` | `+1` | `36` | **`5/3`** | `1.6667` | `5` | `6` | `3/2` |
| **`97`** | `1` | `48` | `+1` | `+1` | `48` | **`5/3`** | `1.6667` | `5` | `14` | `7/5` |
| **`199`** | `7` | `99` | `+1` | `+1` | `98` | **`13/8`** | `1.6250` | `11` | `32` | `5/4` |
| **`281`** | `1` | `70` | `+1` | `+1` | `139` | **`23/14`** | `1.6429` | `8` | `66` | `35/24` |

- **Explicit hand-checkable certificate at $p = 13$ (`11` vertices, `60` edges, $4 w + \Phi(v) - \Phi(u) \ge 7$):** $\Phi = \{1:0,\; 2:3,\; 3:3,\; 5:6,\; 6:0,\; 7:0,\; 8:0,\; 9:0,\; 10:6,\; 11:5,\; 12:0\}$ (independently verified in `p5_exact_python_verify.py`).
- **Gate-0 calibration:** **`0 / 87`** kills among primes with $\left(\frac{35}{p}\right) = -1$ (exact `{-5,-7}` barrier); **`0 / 166`** kills on `5x+1` (because $\log_2 5 = 2.3219 > 2$ sits above the unconstrained mean valuation `2`, so half-edge modular graphs always admit cycles of mean $\le 2$).

---

## Pillar 3 — Katz Sato–Tate Semicircle Law, Exact Quadratic-Fiber Deformation, & Pure-Sign Kloosterman Kills (`[P][C]`)

### 3.1 Exact Finite-$p$ Second-Moment & Quadratic-Fiber Pushforward Law (`[P][C]`)

Define the normalized Kloosterman value $y(a, b; p) := K(a, b; p) / \sqrt{p} = 2\cos\theta(a, b; p) \in [-2, 2]$ ($\theta \in [0, \pi]$). Under Katz's Sato–Tate semicircle law (`[R: Katz 1988]`), $d\mu_{\mathrm{ST}}(\theta) = \frac{2}{\pi}\sin^2\theta\,d\theta$ with CDF $F_{\mathrm{ST}}(\theta) = \frac{1}{\pi}(\theta - \frac{1}{2}\sin 2\theta)$, odd moments $M_{2k+1} = 0$, and even Catalan moments $M_{2k} = C_k = \frac{1}{k+1}\binom{2k}{k}$ (`1, 2, 5, 14`).

**Theorem 264.4 (Exact Finite-$p$ Second-Moment & Quadratic-Fiber Pushforward Law, `[P]`).** *Let $p \nmid 2md$.*
1. *(Exact Second Moment)* For every fixed $a \ge 1$ ($c_a = 2^{-a} \bmod p$),
   $$\frac{1}{p}\sum_{x \bmod p} K\!\bigl(x, 2^{-a}(mx+d); p\bigr)^2 = p - 2 - \left(\frac{m \cdot 2^{-a}}{p}\right) + K\!\bigl(1, -d^2 m^{-1} 2^{-a}; p\bigr).$$
   Dividing by $p$ and Haar-averaging over $a \ge 1$ yields an **exact $O(p^{-1/2})$ Collatz second-moment shift** away from $M_2 = 1$:
   $$M_2^{\mathrm{Haar}}(p) = 1 - \frac{2 + \eta_2(p)\left(\frac{m}{p}\right)}{p} + \frac{1}{p}\sum_{a=1}^\infty 2^{-a} K\!\bigl(1, -d^2 m^{-1} 2^{-a}; p\bigr).$$
   *Proof.* Expanding $K^2$ and summing over $x \bmod p$ selects $(u, v) \in (\mathbb{F}_p^\times)^2$ satisfying $u + v + c_a m(u^{-1} + v^{-1}) = (u + v)(1 + c_a m u^{-1} v^{-1}) \equiv 0 \pmod p$. The branch $v = -u$ contributes $p - 1$; the branch $uv = -c_a m$ gives $\sum_{u \ne 0} e_p(-dm^{-1}u + c_a d u^{-1}) = K(1, -c_a d^2 m^{-1}; p)$; and their intersection $u^2 = c_a m$ has $1 + \left(\frac{m \cdot 2^{-a}}{p}\right) \in \{0, 2\}$ points, each contributing $1$, subtracted by inclusion-exclusion. $\square$
2. *(Exact Quadratic-Fiber Pushforward Density)* For fixed $a \ge 1$, the number of $x \in \mathbb{F}_p$ with $2^{-a} x(mx+d) \equiv c \pmod p$ ($c \not\equiv 0$) is $1 + \left(\frac{d^2 + 4 m \cdot 2^a c}{p}\right) \in \{0, 1, 2\}$. Haar-averaging over $a \ge 1$ and conditioning on $x_t x_{t+1} \not\equiv 0 \pmod p$ (probability $(p-2)/p$) yields the **exact non-uniform finite-$p$ pushforward distribution** on $c \in \mathbb{F}_p^\times$:
   $$P_{\mathrm{Haar}}\!\bigl(x_t x_{t+1} \equiv c \pmod p \;\big|\; c \ne 0\bigr) = \frac{1}{p - 2}\left(1 + \sum_{a=1}^\infty 2^{-a} \left(\frac{d^2 + 4 m \cdot 2^a c}{p}\right)\right).$$

**Resolution of the Finite-$p$ Sato–Tate Shift (`[C]`, `p3_sato_tate_moments.c`):** Comparing `500,000` real orbit steps (`x_0 ~ 2^{48}`) at $p \in \{1009, 4001, 10007\}$ against (i) continuous Sato–Tate $F_{\mathrm{ST}}$, (ii) discrete flat uniform $F_p^{\mathrm{unif}}$, and (iii) our exact quadratic-fiber pushforward CDF $F_{p, m, d}^{\mathrm{Haar}}$:

| $p$ | Source | $M_1$ | $M_2$ | $M_3$ | $M_4$ | $M_5$ | $M_6$ | $\mathrm{KS}_{\mathrm{ST}}$ | $\mathrm{KS}_{F_p}$ | $\mathrm{KS}_{\mathrm{Haar}}$ | $\sqrt{N}\,\mathrm{KS}_{\mathrm{Haar}}$ | $\mathrm{lag}_1\,r$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1009` | `Unif_Fp*` | `+0.00003` | `1.00000` | `+0.03158` | `1.99900` | `+0.06930` | `4.98271` | `0.01732` | `0.00000` | — | — | — |
| `1009` | `3x+1` | `-0.03588` | `0.96945` | `-0.04276` | `1.90889` | `-0.11774` | `4.74234` | `0.03194` | `0.02331` | **`0.00124`** | **`0.877`** | `+0.00608` |
| `1009` | `3x-1` | `-0.03825` | `0.97227` | `-0.04721` | `1.91854` | `-0.12590` | `4.77217` | `0.03293` | `0.02366` | **`0.00153`** | **`1.081`** | `+0.00401` |
| `1009` | `3x+5` | `-0.03755` | `1.01297` | `-0.04519` | `2.01267` | `-0.15051` | `4.98683` | `0.03385` | `0.02594` | **`0.00123`** | **`0.866`** | `+0.00640` |
| `1009` | `5x+1` | `-0.00981` | `0.98423` | `+0.01514` | `1.94647` | `+0.02899` | `4.79724` | `0.02614` | `0.01331` | **`0.00141`** | **`0.993`** | `+0.01898` |
| `4001` | `Unif_Fp*` | `+0.00000` | `1.00000` | `-0.01581` | `1.99975` | `-0.06323` | `4.99931` | `0.00843` | `0.00000` | — | — | — |
| `4001` | `3x+1` | `-0.00160` | `1.00096` | `-0.00485` | `1.99382` | `-0.00432` | `4.96828` | `0.00779` | `0.00639` | **`0.00162`** | **`1.146`** | `+0.00337` |
| `4001` | `3x-1` | `+0.00030` | `0.99900` | `-0.00231` | `1.99012` | `+0.00016` | `4.95955` | `0.00775` | `0.00461` | **`0.00121`** | **`0.857`** | `+0.00723` |
| `4001` | `3x+5` | `+0.00045` | `0.98783` | `-0.02777` | `1.96463` | `-0.09924` | `4.87959` | `0.01169` | `0.00700` | **`0.00101`** | **`0.711`** | `-0.01119` |
| `4001` | `5x+1` | `+0.02692` | `0.99442` | `+0.02948` | `1.99168` | `+0.04220` | `4.99348` | `0.02453` | `0.01775` | **`0.00184`** | **`1.302`** | `-0.00456` |
| `10007` | `Unif_Fp*` | `+0.00000` | `1.00000` | `-0.01000` | `1.99990` | `-0.04647` | `5.00198` | `0.00427` | `0.00000` | — | — | — |
| `10007` | `3x+1` | `-0.00279` | `1.00622` | `-0.02400` | `2.02524` | `-0.09552` | `5.09253` | `0.00641` | `0.00482` | **`0.00181`** | **`1.280`** | `+0.00223` |
| `10007` | `3x-1` | `-0.00032` | `1.00541` | `-0.02286` | `2.02013` | `-0.09908` | `5.07312` | `0.00634` | `0.00442` | **`0.00095`** | **`0.669`** | `+0.00525` |
| `10007` | `3x+5` | `+0.00093` | `1.00643` | `-0.01057` | `2.01456` | `-0.05360` | `5.04065` | `0.00669` | `0.00437` | **`0.00116`** | **`0.822`** | `-0.00908` |
| `10007` | `5x+1` | `-0.00078` | `1.00207` | `-0.00999` | `1.99942` | `-0.04701` | `4.98373` | `0.00546` | `0.00401` | **`0.00166`** | **`1.171`** | `-0.00076` |

- Against flat `Unif_Fp*`, `3x+1` at `p = 1009` exhibits an apparent `16.47σ` KS shift (`0.02331`, and `18.32σ` on `3x+5`; `12.55σ` on `5x+1` at `p = 4001`), driven completely by Theorem 264.4's non-uniform quadratic fiber $c = 2^{-a} x(mx+d)$. Against our exact pushforward CDF $F_{p,m,d}^{\mathrm{Haar}}$, **every single one of the `12` `(prime, map)` cells collapses to pure Kolmogorov sampling noise (`sqrt(N) * KS_Haar in [0.669, 1.302]`)**, while $F_{p,m,d}^{\mathrm{Haar}} \to F_{\mathrm{ST}}$ at rate $O(p^{-1/2})$ (reaching `KS_ST = 0.00641` and moments `M2 = 1.006, M4 = 2.025, M6 = 5.093` at $p = 10007$).

### 3.2 Non-Vanishing Lemma & Pure-Sign Kloosterman Automaton Kills (`5 <= p <= 251`, `[P][C]`)

**Lemma 264.5a (Universal Non-Vanishing of $K(a, b; p)$, `[P]`).** *For every prime $p \ge 2$ and all $a, b \in \mathbb{F}_p$, $K(a, b; p) \ne 0$.*
- *Proof.* In $\mathbb{Z}[\zeta_p]$, let $\mathfrak{p} = (1 - \zeta_p)$ be the unique prime ideal above $p$. Since $\zeta_p \equiv 1 \pmod{\mathfrak{p}}$, every term $e_p(au + bu^{-1}) \equiv 1 \pmod{\mathfrak{p}}$, so $K(a, b; p) \equiv p - 1 \equiv -1 \pmod{\mathfrak{p}}$. Since $-1 \notin \mathfrak{p}$, $K(a, b; p) \ne 0$. $\square$

Thus $\{K(u, v; p) > 0\}$ and $\{K(u, v; p) < 0\}$ partition every edge of the mod-$p$ Collatz transition graph $G_p$ on $\mathbb{Z}/p\mathbb{Z}$ (`0` near-zero values across all `52` primes $5 \le p \le 251$). Because $K(-u, -v; p) = K(u, v; p)$ and $u \mapsto -u$ conjugates `3x+1` to `3x-1`, the sign automata $G_p^{(K, \pm)}$ for `3x+1` and `3x-1` are **strictly isomorphic** (verified `52/52`). At the fixed point $-1 \xrightarrow{1} -1$, $K(-1, -1; p) = K(1, 1; p)$ pins the sign $\operatorname{sgn} K(1, 1; p)$ at $\mu^* = 1$; and `{-5, -7}` ($K(-5, -7; p) = K(1, 35; p)$) pins $\operatorname{sgn} K(1, 35; p)$ at $\mu^* \le 3/2$. Only on the `25/52` primes where $\operatorname{sgn} K(1, 1; p) = \operatorname{sgn} K(1, 35; p)$ is the opposite sign free of both barriers.

**Theorem 264.5 (Pure-Sign Kloosterman Automaton Kills, `[P][C]`, `p2_automata_kills.c`, `p5_exact_python_verify.py`).** *Across all `52` odd primes $5 \le p \le 251$ (`104` pure-sign automata), exact BF-certified Karp automata establish **exactly `3` unconditional single-prime kills** of all nontrivial `3x+1` (and `3x-1`) cycles and all divergent orbits (zero Baker/Rhin/Barina):*

| Map | Prime $p$ | $p \bmod 24$ | Killed Sign | $\operatorname{sgn} K(1,1),\,\operatorname{sgn} K(1,35)$ | $|\mathrm{Core}|$ / Edges | Certified $\mu^*$ | $X_{\max}$ | $\operatorname{span}(\Phi)$ |
|---|---:|---:|---|---|---:|---:|---:|---:|
| **`3x+1` ($\cong$ `3x-1`)** | **`17`** | `17` | **$K > 0$** | `-1, -1` | `15` / `64` | **`5/3`** (`1.6667`) | `5` | `6` |
| **`3x+1` ($\cong$ `3x-1`)** | **`71`** | `23` | **$K < 0$** | `+1, +1` | `71` / `1,069` | **`7/4`** (`1.7500`) | **`2`** *(0 search)* | `14` |
| **`3x+1` ($\cong$ `3x-1`)** | **`149`** | `5` | **$K > 0$** | `-1, -1` | `147` / `11,097` | **`5/3`** (`1.6667`) | `5` | `12` |
| `3x+5` *(Gate-0)* | `7, 43, 163` | `7, 19, 19` | `K>0, K>0, K<0` | *(shifted by $25\times$)* | — | `3/1, 2/1, 5/3` | `1, 5, 28` | — |
| `5x+1` *(Gate-0)* | *none* | — | `0/102` kills | *(max $\mu^* = 13/6$ at `p=41, K<0`)* | — | $< \log_2 5$ | — | — |

- **Explicit hand-checkable 15-vertex integer certificate for `3x+1` Pure $K > 0$ mod $17$ ($3w + \Phi(v) - \Phi(u) \ge 5$, `64` edges):**
  $\Phi = \{1:0,\; 2:2,\; 3:3,\; 4:2,\; 5:5,\; 6:6,\; 7:2,\; 8:0,\; 9:0,\; 10:0,\; 12:0,\; 13:0,\; 14:1,\; 15:4,\; 16:1\}$ (vertices $0$ and $11 \equiv -3^{-1}$ have zero outgoing $K > 0$ edges). All odd $3 \le x \le 5$ reach $1$, completing the unconditional proof.

---

## Pillar 4 — Exact Ramanujan-Sum Coprimality Law, Ramanujan–Fourier Spectrum, & Complete `404`-Cycle Audit (`[P][C]`)

### 4.1 Exact Multiplicative Ramanujan-Sum Correlation Law (`[P][C]`)

Recall $c_q(n) := \sum_{\gcd(a,q)=1} e_q(an) = \mu(q/g)\varphi(q)/\varphi(q/g)$ ($g = \gcd(q, n)$).

**Theorem 264.6 (Exact Ramanujan-Sum Lag-1 & Lag-2 Laws, `[P]`).** *Let $q \ge 1$ satisfy $\gcd(q, 2m) = 1$. Because $\gcd(2, q) = 1$, $c_q(x_{t+1}) = c_q(2^{-a_t}(m x_t + d)) = c_q(m x_t + d)$ is 100% independent of $a_t$. Under Haar measure:*
1. *(Exact Lag-1 Expectation & Correlation for ALL $q$, Squarefree or Not)*
   $$\mathbb{E}_{\mathrm{Haar}}\!\bigl[c_q(x_t) c_q(x_{t+1})\bigr] = \frac{1}{q}\sum_{x \bmod q} c_q(x) c_q(m x + d) = \mathbf{c_q(d)}, \qquad \operatorname{Corr}_{\mathrm{Haar}}\!\bigl(c_q(x_t), c_q(x_{t+1})\bigr) = \frac{c_q(d)}{\varphi(q)}.$$
   *Proof.* Expanding both sums gives $\sum_{\gcd(r,q)=1}\sum_{\gcd(s,q)=1} e_q(sd) \cdot \mathbf{1}[r \equiv -ms \pmod q]$. Since $\gcd(m, q) = 1$, $-ms \bmod q$ is always a unit when $s$ is a unit, collapsing the double sum to $\sum_{\gcd(s,q)=1} e_q(sd) = c_q(d)$, while $\mathbb{E}[c_q(x_t)^2] = c_q(0) = \varphi(q)$ and $\mathbb{E}[c_q(x_t)] = 0$ for $q > 1$. $\square$
   - **Corollaries:** When $\gcd(q, d) = 1$ (e.g. `3x±1` for all $\gcd(q, 6) = 1$), $\mathbb{E}[c_q(x_t)c_q(x_{t+1})] = \mu(q)$ (NOT $\prod_{p \mid q}(-(p-1)/p)$, which omits the factor $p/(p-1)$ per prime!) and $\operatorname{Corr}(c_q(x_t), c_q(x_{t+1})) = \frac{\mu(q)}{\varphi(q)} = \prod_{p \mid q}\left(-\frac{1}{p-1}\right)$ for squarefree $q$ (**alternating in sign by $\mu(q)$**) and **$0$** for non-squarefree $q$ (e.g., $q = 25$). On `3x+5`, $5 \mid d$ flips $c_q(5)$ dramatically: $c_5(5) = +4$ ($\mathrm{Corr} = +1$), $c_{25}(5) = -5$ ($\mathrm{Corr} = -1/4$), $c_{35}(5) = -4$ ($\mathrm{Corr} = -1/6$), $c_{385}(5) = +4$ ($\mathrm{Corr} = +1/60$).
2. *(Exact Lag-2 Law for Primes $p \nmid 2md$)* Letting $q_p := P_{\mathrm{Haar}}(2^{a_t} \equiv -m \pmod p)$, $p \mid x_t$ and $p \mid x_{t+2}$ coincide iff $2^{a_t} \equiv -m \pmod p$ (yielding $p - 1$) and are mutually exclusive otherwise (yielding $-1$), giving
   $$\operatorname{Corr}_{\mathrm{Haar}}\!\bigl(c_p(x_t), c_p(x_{t+2})\bigr) = \frac{p \, q_p - 1}{p - 1}.$$

**Verification (`[C]`, `p4_ramanujan_and_404.c`, `p5_exact_python_verify.py`):** Exact `Fraction` residue sweeps pass `31/31` with `0` discrepancies; `500,000` real orbit steps match to 4 decimals across all `4` maps:

| $q$ | $\varphi(q)$ | `3x+1` $\mathrm{th}\,\mathrm{Corr}_1$ / obs | `3x-1` obs | `3x+5` $\mathrm{th}$ / obs | `5x+1` $\mathrm{th}$ / obs | Lag-2 `3x+1` $\mathrm{th}$ / obs | Lag-2 `5x+1` $\mathrm{th}$ / obs |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `4` | `-0.25000` / `-0.25152` | `-0.24978` | **`+1.00000`** / **`+1.00000`** | *`5\|m`* | **`+0.41667`** / `+0.41934` | — |
| `7` | `6` | `-0.16667` / `-0.16636` | `-0.16632` | `-0.16667` / `-0.16724` | `-0.16667` / `-0.16698` | `+0.16667` / `+0.16741` | **`+0.50000`** / `+0.50192` |
| `11` | `10` | `-0.10000` / `-0.10019` | `-0.09984` | `-0.10000` / `-0.10061` | `-0.10000` / `-0.09984` | `+0.03763` / `+0.03438` | `-0.09785` / `-0.09745` |
| `13` | `12` | `-0.08333` / `-0.08332` | `-0.08315` | `-0.08333` / `-0.08336` | `-0.08333` / `-0.08285` | `-0.08228` / `-0.08217` | `+0.05212` / `+0.04927` |
| **`25`** | `20` | **`0.00000`** / `0.00000` | `-0.00000` | **`-0.25000`** / `-0.24830` | *`5\|m`* | — | — |
| **`35`** | `24` | **`+0.04167`** / `+0.04116` | `+0.04141` | **`-0.16667`** / `-0.16726` | *`5\|m`* | — | — |
| `55` | `40` | `+0.02500` / `+0.02543` | `+0.02497` | **`-0.10000`** / `-0.10172` | *`5\|m`* | — | — |
| `77` | `60` | `+0.01667` / `+0.01660` | `+0.01671` | `+0.01667` / `+0.01704` | `+0.01667` / `+0.01688` | — | — |
| **`385`** | `240` | **`-0.00417`** / `-0.00422` | `-0.00449` | **`+0.01667`** / `+0.01745` | *`5\|m`* | — | — |

### 4.2 Exact Ramanujan–Fourier Spectrum of $a(x) = v_2(3x+1)$ vs. Stopping Time $\sigma(x)$ (`q <= 60`, `[P][C]`)

- **Pointwise $2^k$-expansion of $v_2$ (`[P][C]`):** For every integer $m \ge 1$, $v_2(m) = 1 + \sum_{k=1}^\infty 2^{1-k} c_{2^k}(m)$, supported **purely** on $q = 2^k$. On odd $x$, $3x+1$ is always even ($c_2(3x+1) = +1$), yielding $v_2(3x+1) = 2 + \sum_{k \ge 2} 2^{1-k} c_{2^k}(3x+1)$ (verified on `100,000` odd $x$ with `max_err = 0.000e+00`). Because $3 \nmid (3x+1)$ forces $c_3(3x+1) = -1$ identically, the empirical Ramanujan–Fourier projection $\hat{a}_{3x+1}(q) := \frac{1}{\varphi(q) N}\sum_{x\text{ odd}} v_2(3x+1) c_q(3x+1)$ is supported strictly on $\{2^k, 3\cdot 2^k\}$ (`max |coeff|` outside $\{2^k, 3\cdot 2^k\}$ is `0.00004` across $q \le 60$). Indexed by $n = (x-1)/2$, $\hat{a}_n(q)$ is supported strictly on $\{1, 2, 4\}$ (`2, 1, -1/2`; max outside is `0.00008`) because $c_{2^k}(n)$ ($k \ge 3$) cannot see the shifted $2$-adic pole $3(2n+1)+1 \equiv 0$.
- **Detrended stopping times (`q <= 60`, `N = 100,000` odd $x$ / `200,000` integers $n$, `[C]`):**
  - **Syracuse stopping time** $\sigma_{\mathrm{Syr}}(x) - (1.768 + 3.4484\log x)$ against $c_q(x)$: **zero odd-$q$ spectral signal** across all `29` odd $q \in [3, 59]$ (`max |z| = 2.54` at $q = 29$; e.g., $q = 3$: `z = +0.02`, $q = 5$: `+0.03`, $q = 7$: `+0.56`).
  - **Standard Collatz stopping time** $\tau(n) - (0.121 + 10.2240\log n)$ against $c_q(n)$: massive exact $2^k$-supported halving-valuation spectrum matching $-(b_{\mathrm{std}}\log 2 - 1)\cdot 2^{1-k} = -6.0868 \cdot 2^{1-k}$ (`q = 2`: `-6.155 [z=-52.94]`; `q = 4`: `-3.018 [z=-36.72]`; `q = 8`: `-1.434 [z=-24.67]`; `q = 16`: `-0.718 [z=-17.47]`; `q = 32`: `-0.388 [z=-13.36]`), while odd $q$ collapse to noise (`q = 3: +0.60, 5: -0.23, 7: +0.15`).

### 4.3 Complete `404`-Cycle Audit (`5,943` Odd Nodes) + `3` `5x+1` Cycles (`[C]`, `p4_ramanujan_and_404.c`)

Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$) reproduces the exact catalog of **`404` cycles (`5,943` odd nodes, max node `2,277,097`)** plus the **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`).

| $p$ | $p \bmod 24$ | `3x+1` Kill Status | `404` Pure $K>0$ (`d=±1`) | `404` Pure $K<0$ (`d=±1`) | `404` Pure $S=0$ (`d=±1`) | `5x+1` ($K>0, K<0, S=0$) | `5,943`-Edge $\overline{K}_{\mathrm{all}}$ | `d≡±1` Edges ($n$): obs vs Pillar 1 th ($z$) |
|---:|---:|---|---:|---:|---:|---:|---:|---|
| `5` | `5` | Open | `28` (`6`) | `36` (`17`) | `9` (`3`) | `3, 0, 1` | `-0.1663` | `2511`: `-0.8469` vs `-0.7805` (`-2.00`) |
| **`7`** | `7` | **KILL $S=0$ (`2/1`)** | `8` (`3`) | `34` (`7`) | `61` (`1`*) | `0, 1, 1` | `-0.0444` | `2010`: `+0.4750` vs `+0.3280` (`+2.72`) |
| `11` | `11` | Open | `9` (`2`) | `23` (`1`) | `8` (`2`) | `1, 2, 0` | `-0.0592` | `876`: `-0.2034` vs `-0.2709` (`+0.58`) |
| **`13`** | `13` | **KILL $S=0$ (`7/4`)** | `9` (`1`) | `35` (`4`) | `6` (`0`) | `0, 1, 0` | `+0.0153` | `1009`: `+0.4990` vs `+0.3189` (`+1.60`) |
| **`17`** | **`17`** | **KILL $K>0$ (`5/3`)** | `18` (**`0`**) | `14` (`3`) | `24` (`0`) | `0, 1, 1` | `-0.0918` | `406`: `-0.1956` vs **`0.0000`** (`-0.97`) |
| **`19`** | `19` | **KILL $S=0$ (`17/10`)** | `8` (`1`) | `25` (`3`) | `8` (`0`) | `1, 0, 1` | `+0.0198` | `427`: `-0.4344` vs `-0.3777` (`-0.26`) |
| **`23`** | **`23`** | **KILL $S=0$ (`7/4`)** | `6` (`0`) | `11` (`1`) | `9` (`1`) | `3, 0, 0` | `-0.0995` | `765`: `-0.1643` vs **`0.0000`** (`-0.93`) |
| `29` | `5` | Open | `10` (`1`) | `22` (`4`) | `11` (`2`) | `0, 1, 1` | `+0.0268` | `407`: `-0.9479` vs `-0.9307` (`-0.07`) |
| **`31`** | `7` | **KILL $S=0$ (`7/4`)** | `11` (`4`) | `15` (`0`) | `21` (`1`) | `1, 0, 1` | `+0.0234` | `324`: `+0.6821` vs `+0.4890` (`+0.74`) |
| **`71`** | **`23`** | **KILL $K<0$ (`7/4`)** | `19` (`1`) | `6` (**`0`**) | `13` (`1`) | `0, 1, 0` | `-0.0470` | `205`: `-0.6206` vs **`0.0000`** (`-1.04`) |

- **Zero contraction-bound violations (`[C]`):** Across **all `404` cycles**, **all `9` pure-$S=0$ killed primes** ($p \nmid d$), and **all `3` pure-sign Kloosterman killed primes** ($d \equiv \pm 1 \bmod p$), there are **`0` violations** of $x_{\min} \le |d| / (2^{\mu^*} - 3)$ (and `0` negative-$d$ survivors)!
- **Sharpness witnesses explaining every nonzero count:**
  - At $p = 7$ (`61` pure $S=0$ cycles), `60` have $7 \mid d$ (e.g. $d = -217 = -7\cdot 31$, where $3x_t+d \equiv 3x_t \pmod 7$ and $\left(\frac{3}{7}\right) = -1, \left(\frac{2}{7}\right) = +1$ force $S = 0$ identically on every primitive cycle!), and the **unique** $d \equiv \pm 1 \pmod 7$ survivor (`*`) is **`d = +281`, cycle `{25, 89, 137, 173}`** ($\equiv 4, 5, 4, 5 \pmod 7$, valuations `(2, 2, 2, 5)`, $x_{\min} = 25 \le 281 = d$), riding our exact $4 \xrightarrow{2} 5 \xrightarrow{2} 4$ core!
  - At $p = 13$ ($\mu^* = 7/4$, bound $x_{\min} \le 2.749 d$), the unique $x_{\min} > d$ survivor is `d = +47, K = 4, xmin = 73` ($73/47 = 1.553 < 2.749$).
  - At $p = 17$ (`K > 0`, `18` total) and $p = 71$ (`K < 0`, `6` total), **`0 / 404`** cycles with $d \equiv \pm 1 \pmod p$ survive; every survivor has $d \not\equiv \pm 1 \pmod p$, shifting the Kloosterman argument away from `3x±1`'s killed sign graph!
  - Restricting all `5,943` directed cycle edges to $d \equiv \pm 1 \pmod p$ reproduces Pillar 1's exact Mod-24 Resonance Law across all `10` primes (`|z| <= 2.72`, and `|z| <= 1.04` on all three Mod-24 vanishing primes `p = 17, 23, 71`).

---

## Pillar 5 — Honest Barrier Analysis & Global Synthesis (`[P][C][R][H]`)

### What We Proved Unconditionally (`[P][C]`)
1. **Exact closed-form Collatz exponential-sum transport:** We established zero-error closed forms for the Haar expectation of Kloosterman sums $K(x_t, x_{t+1}; p)$ (Theorem 264.1, with exact Mod-24 and Mod-40 vanishing), Salié sums $S(x_t, x_{t+1}; p)$ (Theorem 264.2, with Jacobsthal vanishing and `3x+1`/`3x-1` mod-4 sign-conjugacy duality), Kloosterman second moments and quadratic-fiber pushforward densities (Theorem 264.4), and Ramanujan-sum lag-1/lag-2 correlations $c_q(d)$ and $(p q_p - 1)/(p - 1)$ (Theorem 264.6).
2. **Twelve new unconditional zero-Baker/Rhin/Barina confinement kills:** Using exact integer Bellman–Ford potential certificates, we eliminated all nontrivial `3x+1` (and `3x-1`) cycles and all divergent orbits confined to pure $S(x_t, x_{t+1}; p) = 0$ (`9` primes: $p \in \{7, 13, 19, 23, 31, 73, 97, 199, 281\}$, completely escaping `C239`'s `-1` fixed-point wall) or pure-sign Kloosterman sums (`3` primes: $p = 17$ with $K > 0$, $p = 71$ with $K < 0$, $p = 149$ with $K > 0$).

### Why Exponential Sums Do Not Obstruct General Collatz Orbits (`Barrier 264.7`, `[P][C][R]`)
1. **Rational-Cycle Pinning Wall (`{-1}` and `{-5, -7}`):** Every single-prime Kloosterman sign automaton is permanently half-blocked by the $2$-adic fixed point $-1 \xrightarrow{1} -1$ ($K(-1,-1;p) = K(1,1;p)$, locking $\mu^* = 1$), and on `27/52` primes $\le 251$ the remaining sign is simultaneously blocked by `{-5, -7}` ($K(1, 35; p)$ of opposite sign, locking $\mu^* \le 3/2$). Even though pure $S = 0$ kills `-1` automatically, `{-5, -7}` still pins `87/167` primes $\le 1009$ ($\left(\frac{35}{p}\right) = -1$), and for large $p$ any finite-modulus sign automaton of edge density $\approx 1/2$ generically contains short rational cycles of mean $< \log_2 3$.
2. **Katz Sato–Tate & $p$-Adic Mixing Barrier (`[C][R][H]`):** On unconstrained orbits, once our exact finite-$p$ quadratic-fiber pushforward (Theorem 264.4) is factored out, Kloosterman angles exhibit **zero residual structure** (`sqrt(N) * KS_Haar in [0.67, 1.30]` across all `12` `(prime, map)` cells), converge to Katz's $\mathrm{SU}(2)$ semicircle law at rate $O(p^{-1/2})$, and mix across steps with `|lag1_r| <= 0.006` at $p = 10007$. Likewise, Syracuse stopping times show zero odd-$q$ Ramanujan–Fourier signal (`max |z| = 2.54` for $3 \le q \le 59$). Exponential-sum obstructions therefore yield sharp, certifiable **structured-confinement kills** (`Test 291`), but cannot alone bypass the profinite rational-cycle and Haar-mixing barrier on general Collatz trajectories.

---

## Reproducibility & Verification Summary (`[C]`)

All `5` modules compile with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and pass `replay.sh` (`EXIT 0`, `8.98s` total wall time, each module individually bounded by `ulimit -v 240000` and `timeout 12s`):
1. `p1_kloosterman_salie.c` — Exact `K(1,c;p)` & `S_tilde(1,c;p)` tables for `16` primes up to `10007`, `3,328` full residue sweeps (`max |err| <= 6.55e-11`), and `500,000` real orbit steps across `4` maps (`max |z| <= 2.77`).
2. `p2_automata_kills.c` — Exact Howard + integer Bellman–Ford potential certification across `167` primes (`5 <= p <= 1009`) for pure $S = 0$ (`9` kills) and `52` primes (`5 <= p <= 251`) for pure $K \gtrless 0$ (`3` kills for `3x+1 == 3x-1`, `3` for `3x+5`, `0` for `5x+1`).
3. `p3_sato_tate_moments.c` — Exact Katz Sato–Tate moments $M_1 \dots M_6$, lag-1 autocorrelation, and exact KS distances vs. $F_{\mathrm{ST}}$, $F_p^{\mathrm{unif}}$, and exact quadratic-fiber $F_{p, m, d}^{\mathrm{Haar}}$ across $p \in \{1009, 4001, 10007\}$ and `4` maps (`500,000` steps each).
4. `p4_ramanujan_and_404.c` — Multiplicative Ramanujan-sum lag-1/lag-2 laws (`500,000` steps, `4` maps), Ramanujan–Fourier spectra ($q \le 60$) for $v_2(3x+1)$ vs. stopping times, and complete `404`-cycle (`5,943` nodes) + `3` `5x+1`-cycle audit (`0` contraction violations).
5. `p5_exact_python_verify.py` — Independent zero-shared-code Python cross-verification (`388` residue sweeps to `10^{-14}`, `31/31` exact `Fraction` Ramanujan proofs, explicit Bellman–Ford potential prints for $p = 7, 13, 17, 71$, and sharp `d = 281` cycle witness verification).
